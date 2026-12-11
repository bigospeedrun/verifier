import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.Defs
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic
import Submission.M17
import Submission.M26
import Submission.M28
import Submission.M33
import Submission.M36
import Submission.M4
import Submission.M6

set_option autoImplicit true
set_option maxHeartbeats 800000

/-! ### merged from `CertificateReflectionMirror` -/

section

/-!
Exact `F`-arithmetic mirror of `ActionReplay.coefficientsWith logInterval`
and of the mixture rows used by the price checker. Data that depends only on
an action (owner entropies, binomial terms, `omega`) is prepared once per
leaf in `Prep`, so the kernel shares it across all reference profiles.
-/

noncomputable section

namespace APSP.PriceCertificate.CertificateReflection

open APSP.PriceCertificate ActionReplay PriceTreeReplay

open private pt sub logTwo dot dotI omega groupCoefficients readAtom shellAtom readCoefficients
  tableCoefficients replicationAtom replicationIntervals startupBaseCoefficients from Submission.M5
open private zeroRows from Submission.M6

/-- Tangent lookup through the checked global table. -/
def fTan (n k : F) : FI × FI := fTangentWith tanTab n k

theorem fTan_val (n k : F) :
    ((fTan n k).1.val, (fTan n k).2.val) = tangentWith logInterval n.val k.val := by
  rw [fTan, fTangentWith_eq tanTab tanTab_ok]
  exact fTangent_val n k

/-- Owner entropies through the checked global table. -/
def fBinaryT (u : F) : FI := etab.eval fBinary u

theorem fBinaryT_eq (u : F) : fBinaryT u = fBinary u := ETree.eval_eq etab fBinary etab_ok u

@[simp] theorem val_fBinaryT (u : F) : (fBinaryT u).val = binaryWith logInterval u.val := by
  rw [fBinaryT_eq]; exact val_fBinary u

/-- Prefix binomial terms through the checked table of the concrete geometry. -/
def fBinT (c v d : F) : FI :=
  if F.eqb c binC && F.eqb v binV then btab.eval (fBin binC binV) d else fBin c v d

theorem fBinT_eq (c v d : F) : fBinT c v d = fBin c v d := by
  unfold fBinT
  split
  next h =>
    simp only [Bool.and_eq_true] at h
    rw [F.eq_of_eqb h.1, F.eq_of_eqb h.2]
    exact ETree.eval_eq btab _ btab_ok d
  next => rfl

/-- `g + s * q`, skipping the product when `q` is the grid zero and `g` is on the grid. -/
def FI.addMulPt (g : FI) (s : F) (q : FI) : FI :=
  if FI.onGrid g && FI.onGrid q && q.lo.num == 0 && q.hi.num == 0 then g else FI.add g (FI.mulPt s q)

theorem grid_round (n : Int) :
    roundDown ActionReplay.scale (⟨n, scaleDen⟩ : F).val = (⟨n, scaleDen⟩ : F).val ∧
      roundUp ActionReplay.scale (⟨n, scaleDen⟩ : F).val = (⟨n, scaleDen⟩ : F).val := by
  have h1 := F.val_down ⟨n, scaleDen⟩
  have h2 := F.val_up ⟨n, scaleDen⟩
  have hd : F.down ⟨n, scaleDen⟩ = ⟨n, scaleDen⟩ := by simp [F.down]
  have hu : F.up ⟨n, scaleDen⟩ = ⟨n, scaleDen⟩ := by simp [F.up, F.down, F.neg]
  rw [hd] at h1
  rw [hu] at h2
  exact ⟨h1.symm, h2.symm⟩

@[simp] theorem FI.val_addMulPt (g : FI) (s : F) (q : FI) :
    (FI.addMulPt g s q).val =
      Interval.add ActionReplay.scale g.val (Interval.mul ActionReplay.scale (Interval.point s.val) q.val) := by
  unfold FI.addMulPt
  split
  next h =>
    simp only [FI.onGrid, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨h1, h2⟩, h3, h4⟩, h5⟩, h6⟩ := h
    obtain ⟨⟨a, b⟩, ⟨c, d⟩⟩ := g
    obtain ⟨⟨e, f⟩, ⟨i, j⟩⟩ := q
    simp only at h1 h2 h3 h4 h5 h6
    rw [Nat.eq_of_beq_eq_true h1, Nat.eq_of_beq_eq_true h2, Nat.eq_of_beq_eq_true h3,
      Nat.eq_of_beq_eq_true h4] at *
    subst h5 h6
    have hz : (⟨0, scaleDen⟩ : F).val = 0 := by simp [F.val]
    simp only [FI.val, hz, Interval.mul, Interval.point, Interval.add, Interval.enclose, mul_zero,
      min_self, max_self]
    have z1 : roundDown ActionReplay.scale 0 = 0 := by simp [roundDown]
    have z2 : roundUp ActionReplay.scale 0 = 0 := by simp [roundUp, roundDown]
    rw [z1, z2, add_zero, add_zero, (grid_round a).1, (grid_round c).2]
  next => simp


/-! ### Generic list homomorphisms -/

theorem foldl_hom {α β γ δ : Type} (v : α → γ) (w : β → δ) (f : α → β → α) (g : γ → δ → γ)
    (h : ∀ a b, v (f a b) = g (v a) (w b)) :
    ∀ (xs : List β) (s : α), v (xs.foldl f s) = (xs.map w).foldl g (v s)
  | [], _ => rfl
  | x :: xs, s => by simp only [List.foldl_cons, List.map_cons]; rw [foldl_hom v w f g h xs, h]

theorem zip_self_map {α β : Type} (f : α → β) :
    ∀ xs : List α, xs.zip (xs.map f) = xs.map fun x => (x, f x)
  | [] => rfl
  | x :: xs => by simp [zip_self_map f xs]

theorem zip_map_both {α β γ δ : Type} (f : α → γ) (g : β → δ) :
    ∀ (xs : List α) (ys : List β), (xs.map f).zip (ys.map g) = (xs.zip ys).map fun p => (f p.1, g p.2)
  | [], _ => rfl
  | _ :: _, [] => rfl
  | x :: xs, y :: ys => by simp [zip_map_both f g xs ys]

theorem zip_map_r {α β δ : Type} (g : β → δ) :
    ∀ (xs : List α) (ys : List β), xs.zip (ys.map g) = (xs.zip ys).map fun p => (p.1, g p.2)
  | [], _ => rfl
  | _ :: _, [] => rfl
  | x :: xs, y :: ys => by simp [zip_map_r g xs ys]

theorem zip_map_l {α β γ : Type} (f : α → γ) :
    ∀ (xs : List α) (ys : List β), (xs.map f).zip ys = (xs.zip ys).map fun p => (f p.1, p.2)
  | [], _ => rfl
  | _ :: _, [] => rfl
  | x :: xs, y :: ys => by simp [zip_map_l f xs ys]

/-- Interval multiplication by the point zero. -/
theorem mul_point_zero (b : Interval) :
    Interval.mul scale (Interval.point 0) b = ⟨0, 0⟩ := by
  simp [Interval.mul, Interval.point, Interval.enclose, roundDown, roundUp]

/-- Zero, stored on the rounding grid so that the grid fast paths apply. -/
def zeroI : FI := ⟨⟨0, scaleDen⟩, ⟨0, scaleDen⟩⟩

@[simp] theorem val_zeroI : zeroI.val = ⟨0, 0⟩ := by simp [zeroI, FI.val, F.val]

/-- Two, on the rounding grid. -/
def twoG : F := ⟨2 * 2^96, scaleDen⟩

@[simp] theorem val_twoG : twoG.val = 2 := by norm_num [twoG, F.val, scaleDen]

/-! ### Scalars -/

def fdot : List F → List F → F
  | x :: xs, y :: ys => F.norm (F.add (F.mul x y) (fdot xs ys))
  | _, _ => F.zero

theorem val_fdot : ∀ xs ys : List F, (fdot xs ys).val = dot (xs.map F.val) (ys.map F.val)
  | [], _ => by simp [fdot, dot]
  | _ :: _, [] => by simp [fdot, dot]
  | x :: xs, y :: ys => by
    simp only [fdot, F.val_norm, F.val_add, F.val_mul, val_fdot xs ys, dot, List.map_cons, List.zip_cons_cons,
      List.sum_cons]

def fOmega (a k : F) : F :=
  let large := F.max a (F.max F.one k)
  let small := F.min a (F.min F.one k)
  let middle := F.sub (F.sub (F.add (F.add a F.one) k) large) small
  F.add (F.add large middle)
    (F.div (F.pow (F.max F.zero (F.sub (F.mul (F.add large middle) small) (F.mul large middle))) 2)
      (F.mul (F.mul (F.mul ⟨4, 0⟩ large) middle) small))

theorem val_fOmega (a k : F) : (fOmega a k).val = omega a.val k.val := by
  have h4 : (⟨4, 0⟩ : F).val = 4 := by norm_num [F.val]
  simp [fOmega, omega, h4]

/-! ### Entropy tangents in the coefficient rows -/

def fGroup (c rp rs s0 : F) (mask u : List F) : List FI :=
  let t := fTan rp rs
  FI.add (FI.mulPt (F.sub c F.one) t.1) (FI.mulPt s0 (FI.add t.1 t.2)) ::
    (mask.zip u).map fun (m, ui) =>
      if m.num == 0 && ui.num == 0 then zeroI
      else FI.sub (FI.mulPt m t.1) (FI.mulPt ui (FI.add t.1 t.2))

theorem val_fGroup (c rp rs s0 : F) (mask u : List F) :
    (fGroup c rp rs s0 mask u).map FI.val =
      groupCoefficients logInterval c.val rp.val rs.val s0.val (mask.map F.val) (u.map F.val) := by
  have ht := fTan_val rp rs
  simp only [fGroup, groupCoefficients, ← ht, List.map_cons, List.zip_map, List.map_map]
  congr 1
  · simp [pt]
  · apply List.map_congr_left
    rintro ⟨m, ui⟩ _
    simp only [Function.comp_apply, Prod.map]
    split
    next h =>
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      have hm : m.val = 0 := (F.val_eq_zero m).mpr h.1
      have hu : ui.val = 0 := (F.val_eq_zero ui).mpr h.2
      simp [hm, hu, pt, sub, mul_point_zero, Interval.add, Interval.neg, Interval.enclose,
        roundDown, roundUp]
    next => simp [pt, sub]

def fReadAtom (n ref u mask : F) (h : FI) : FI × FI :=
  if mask.num == 0 then (zeroI, zeroI)
  else
    let t := fTan n (F.add ref (F.mul u (F.sub n ref)))
    (FI.mulPt (F.mul mask n) (FI.sub (FI.add t.1 (FI.mulPt u t.2)) h),
      FI.mulPt mask (FI.add (FI.add (FI.mulPt (F.sub F.one u) t.2) h) (FI.point twoG)))

theorem val_fReadAtom (n ref u mask : F) :
    ((fReadAtom n ref u mask (fBinaryT u)).1.val, (fReadAtom n ref u mask (fBinaryT u)).2.val) =
      readAtom logInterval n.val ref.val u.val mask.val (binaryWith logInterval u.val) := by
  unfold fReadAtom readAtom
  split
  next h =>
    have hm : mask.val = 0 := (F.val_eq_zero mask).mpr (beq_iff_eq.mp h)
    simp [hm, pt, mul_point_zero]
  next =>
    have ht := fTan_val n (F.add ref (F.mul u (F.sub n ref)))
    simp only [F.val_add, F.val_mul, F.val_sub] at ht
    rw [← ht]
    simp [pt, sub, val_fBinaryT]

def fReadAtoms (sizes ref u mask : List F) : List (FI × FI) :=
  ((sizes.zip ref).zip ((u.zip (u.map fBinaryT)).zip mask)).map
    fun ((n, r), ((ui, h), m)) => fReadAtom n r ui m h

/-- The read row from shells `(n, ref)` and `((u, h), mask)`. -/
def fRead (sizes ref u mask : List F) : List FI :=
  let atoms := fReadAtoms sizes ref u mask
  (atoms.foldl (fun acc atom => FI.add acc atom.1) zeroI) :: atoms.map Prod.snd

theorem val_fReadAtoms : ∀ (sizes ref u mask : List F),
    (fReadAtoms sizes ref u mask).map (fun p => (p.1.val, p.2.val)) =
      (((sizes.map F.val).zip (ref.map F.val)).zip ((u.map F.val).zip (mask.map F.val))).map
        (shellAtom logInterval)
  | [], _, _, _ => by simp [fReadAtoms]
  | _ :: _, [], _, _ => by simp [fReadAtoms]
  | _ :: _, _ :: _, [], _ => by simp [fReadAtoms]
  | _ :: _, _ :: _, _ :: _, [] => by simp [fReadAtoms]
  | n :: ns, r :: rs, ui :: us, m :: ms => by
    have ih := val_fReadAtoms ns rs us ms
    simp only [fReadAtoms, List.map_cons, List.zip_cons_cons] at ih ⊢
    rw [ih]
    congr 1
    exact val_fReadAtom n r ui m

theorem val_fRead (sizes ref u mask : List F) :
    (fRead sizes ref u mask).map FI.val = readCoefficients logInterval
      (((sizes.map F.val).zip (ref.map F.val)).zip ((u.map F.val).zip (mask.map F.val))) := by
  simp only [fRead, readCoefficients, List.map_cons]
  rw [← val_fReadAtoms]
  congr 1
  · rw [foldl_hom FI.val (fun p : FI × FI => (p.1.val, p.2.val)) _
      (fun acc (atom : Interval × Interval) => Interval.add scale acc atom.1)
      (fun a b => FI.val_add a b.1)]
    rw [val_zeroI]
    rfl
  · simp only [List.map_map]
    rfl

def fTable (c v d p : F) (depth : Nat) (bin : FI) (mask : List F) : FI × List FI :=
  if Nat.beq depth 0 then (zeroI, mask.map fun _ => zeroI)
  else
    let t := fTan (F.sub c d) p
    (FI.sub (FI.add (FI.add bin (FI.mulPt (F.sub c d) t.1)) (FI.mulPt (F.sub F.one d) t.2))
        (FI.point (F.mul F.two v)),
      mask.map fun m => if m.num == 0 then zeroI else FI.mulPt m (FI.sub (FI.point twoG) t.2))

theorem val_fTable (c v d p : F) (depth : Nat) (mask : List F) :
    let r := fTable c v d p depth (fBin c v d) mask
    (r.1.val, r.2.map FI.val) =
      tableCoefficients logInterval c.val v.val d.val p.val depth (mask.map F.val) := by
  intro r
  unfold r fTable tableCoefficients
  cases depth with
  | zero =>
    simp only [Nat.beq, ite_true]
    simp [pt, Interval.point, List.map_map, Function.comp_def]
  | succ n =>
    have hb : Nat.beq (n+1) 0 = false := rfl
    have hd : ¬ (n+1 = 0) := by omega
    rw [hb, if_neg Bool.false_ne_true, if_neg hd]
    have ht := fTan_val (F.sub c d) p
    simp only [F.val_sub] at ht
    rw [← ht]
    dsimp only
    rw [Prod.mk.injEq]
    constructor
    · simp [fBin, val_fBinomial, pt, sub, F.val_one]
    · simp only [List.map_map]
      apply List.map_congr_left
      intro m _
      simp only [Function.comp_apply]
      split
      next h =>
        have hm : m.val = 0 := (F.val_eq_zero m).mpr (beq_iff_eq.mp h)
        simp [hm, pt, mul_point_zero]
      next => simp [pt, sub]

def fRepl (t : FI × FI) (m ui : F) (h : FI) : FI :=
  if m.num == 0 && ui.num == 0 then zeroI
  else FI.sub (FI.add (FI.mulPt m t.1) (FI.mulPt ui t.2)) h

def fDotI (a : List F) (b : List FI) : FI :=
  (a.zip b).foldl (fun s (x, y) => FI.addMulPt s x y) zeroI

theorem val_fDotI (a : List F) (b : List FI) :
    (fDotI a b).val = dotI (a.map F.val) (b.map FI.val) := by
  unfold fDotI dotI
  rw [foldl_hom FI.val (fun p : F × FI => (p.1.val, p.2.val)) _
    (fun s (xy : ℚ × Interval) => Interval.add scale s (Interval.mul scale (pt xy.1) xy.2))
    (fun s xy => by simp [pt])]
  simp only [zip_map_both, List.map_map, val_zeroI]
  rfl

def fStartup (c v d p w : F) (depth : Nat) (sizes mask u : List F) (bin : FI) (allEq : Bool) :
    List FI :=
  let tb := fTable c v d p depth bin mask
  if allEq then tb.1 :: tb.2
  else
    let t := fTan p w
    let extra := (mask.zip (u.zip (u.map fBinaryT))).map fun (m, (ui, h)) => fRepl t m ui h
    FI.add tb.1 (fDotI sizes extra) :: List.zipWith FI.sub tb.2 extra

theorem val_fReplList (p w : F) : ∀ (mask u : List F),
    ((mask.zip (u.zip (u.map fBinaryT))).map fun (m, (ui, h)) =>
        fRepl (fTan p w) m ui h).map FI.val =
      replicationIntervals logInterval p.val w.val (mask.map F.val) (u.map F.val)
  | [], _ => by simp [replicationIntervals]
  | _ :: _, [] => by simp [replicationIntervals]
  | m :: ms, ui :: us => by
    have ih := val_fReplList p w ms us
    have ht := fTan_val p w
    unfold replicationIntervals at ih ⊢
    simp only [List.map_cons, List.zip_cons_cons]
    rw [ih]
    congr 1
    simp only [fRepl, replicationAtom, ← ht]
    split
    next h =>
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      have hm : m.val = 0 := (F.val_eq_zero m).mpr h.1
      have hu : ui.val = 0 := (F.val_eq_zero ui).mpr h.2
      simp [hm, hu, pt, sub, mul_point_zero, val_fBinaryT, binaryWith, entropyInterval,
        Interval.div, Interval.add, Interval.neg, Interval.enclose, roundDown, roundUp]
    next => simp [pt, sub, val_fBinaryT]

theorem val_fStartup (c v d p w : F) (depth : Nat) (sizes mask u : List F) (owners : List ℚ) :
    (fStartup c v d p w depth sizes mask u (fBin c v d)
        (owners.all (· == owners.headD 0))).map FI.val =
      startupBaseCoefficients logInterval c.val v.val d.val p.val w.val depth (sizes.map F.val)
        (mask.map F.val) (u.map F.val) owners := by
  have htab := val_fTable c v d p depth mask
  unfold fStartup startupBaseCoefficients
  dsimp only at htab
  rw [← htab]
  split
  next h => simp [h]
  next h =>
    simp only [h, Bool.false_eq_true, ite_false]
    have ht := fTan_val p w
    have hextra := val_fReplList p w mask u
    simp only [List.map_cons, FI.val_add, val_fDotI, hextra, List.map_zipWith]
    congr 1
    rw [← hextra, List.zipWith_map]
    simp [sub]

/-! ### Actions -/

structure Prep where
  depth : Nat
  u : List F
  mask : List F
  d : F
  bin : FI
  allEq : Bool
  W : F
  a : F
  k : F
  weight : F

def mkPrep (sizes : List F) (c v xi : F) (act : Action) : Prep :=
  let owners := act.owners.map F.ofRat
  let d := F.norm (fsum (sizes.take act.depth))
  { depth := act.depth
    u := List.replicate act.depth F.zero ++ owners
    mask := List.replicate act.depth F.zero ++ List.replicate owners.length F.one
    d := d
    bin := fBinT c v d
    allEq := act.owners.all (· == act.owners.headD 0)
    W := F.norm (F.add (F.norm (fOmega (F.ofRat act.a) (F.ofRat act.k))) xi)
    a := F.ofRat act.a
    k := F.ofRat act.k
    weight := F.ofRat act.weight }

def fZipAdd (s : F) (xs ys : List FI) : List FI :=
  List.zipWith (fun g q => FI.addMulPt g s q) xs ys

theorem val_fZipAdd (s : F) (xs ys : List FI) :
    (fZipAdd s xs ys).map FI.val =
      List.zipWith (fun g q => Interval.add scale g (Interval.mul scale (pt s.val) q))
        (xs.map FI.val) (ys.map FI.val) := by
  simp [fZipAdd, List.map_zipWith, List.zipWith_map, pt]

def fCoeffs (sizes ref : List F) (c v : F) (P : Prep) : List (List FI) :=
  let privateMass := List.zipWith F.sub sizes ref
  let p := fdot P.mask privateMass
  let x := fdot P.mask ref
  let w := fdot P.u privateMass
  let startupBase := fStartup c v P.d p w P.depth sizes P.mask P.u P.bin P.allEq
  let z := fGroup c (F.norm (F.add (F.add (F.sub c F.one) x) w)) w (fdot sizes P.u) P.mask P.u
  [fZipAdd (F.norm (F.sub (F.sub P.W P.k) F.one)) startupBase z,
   fZipAdd (F.norm (F.sub (F.sub P.W P.k) P.a)) (fRead sizes ref P.u P.mask) z,
   z.map (FI.mulPt P.k)]

theorem map_mulPt_val (k : F) (z : List FI) :
    (z.map (FI.mulPt k)).map FI.val = (z.map FI.val).map (fun q => Interval.mul scale (pt k.val) q) := by
  simp [List.map_map, Function.comp_def, pt]

theorem val_fCoeffs (sizes ref : List F) (c v xi : F) (act : Action) :
    (fCoeffs sizes ref c v (mkPrep sizes c v xi act)).map (·.map FI.val) =
      coefficientsWith logInterval (sizes.map F.val) (ref.map F.val) c.val v.val act.depth
        act.owners act.a act.k xi.val := by
  have hu : (mkPrep sizes c v xi act).u.map F.val = List.replicate act.depth 0 ++ act.owners := by
    simp [mkPrep, List.map_map, Function.comp_def]
  have hmask : (mkPrep sizes c v xi act).mask.map F.val =
      List.replicate act.depth (0 : ℚ) ++ List.replicate act.owners.length 1 := by
    simp [mkPrep]
  have hd : (mkPrep sizes c v xi act).d.val = ((sizes.map F.val).take act.depth).sum := by
    simp [mkPrep, List.map_take]
  have hW : (mkPrep sizes c v xi act).W.val = omega act.a act.k + xi.val := by
    simp [mkPrep, val_fOmega]
  have hk : (mkPrep sizes c v xi act).k.val = act.k := by simp [mkPrep]
  have ha : (mkPrep sizes c v xi act).a.val = act.a := by simp [mkPrep]
  have hdepth : (mkPrep sizes c v xi act).depth = act.depth := rfl
  have hbin : (mkPrep sizes c v xi act).bin = fBin c v (mkPrep sizes c v xi act).d :=
    fBinT_eq c v _
  have hall : (mkPrep sizes c v xi act).allEq = act.owners.all (· == act.owners.headD 0) := rfl
  have hpm : (List.zipWith F.sub sizes ref).map F.val =
      List.zipWith (· - ·) (sizes.map F.val) (ref.map F.val) := by
    rw [List.map_zipWith, List.zipWith_map]
    simp
  unfold fCoeffs coefficientsWith
  simp only [List.map_cons, List.map_nil]
  rw [val_fZipAdd, val_fZipAdd, hbin, hall, val_fStartup, val_fGroup, val_fRead, map_mulPt_val,
    val_fGroup]
  simp only [val_fdot, hu, hmask, hpm, hd, hW, hk, ha, hdepth, F.val_add, F.val_sub, F.val_one,
    F.val_norm]

/-! ### Mixture rows -/

def fZeroRows (n : Nat) : List (List FI) := List.replicate 3 (List.replicate (n+1) zeroI)

def fAddWeightedRows (weight : F) (acc atom : List (List FI)) : List (List FI) :=
  List.zipWith (fun l r => List.zipWith (fun x y => FI.addMulPt x weight y) l r) acc atom

def fMixRows (n : Nat) (atoms : List (F × List (List FI))) : List (List FI) :=
  atoms.foldl (fun acc (weight, atom) => fAddWeightedRows weight acc atom) (fZeroRows n)

def rowsVal (rows : List (List FI)) : List (List Interval) := rows.map (·.map FI.val)

theorem val_fAddWeightedRows (weight : F) (acc atom : List (List FI)) :
    rowsVal (fAddWeightedRows weight acc atom) =
      addWeightedRows weight.val (rowsVal acc) (rowsVal atom) := by
  simp [rowsVal, fAddWeightedRows, addWeightedRows, addWeightedRow, List.map_zipWith,
    List.zipWith_map, pt]

theorem val_fMixRows (n : Nat) (atoms : List (F × List (List FI))) :
    rowsVal (fMixRows n atoms) =
      mixRows n (atoms.map fun (w, rows) => (w.val, rowsVal rows)) := by
  unfold fMixRows mixRows
  rw [foldl_hom rowsVal (fun (p : F × List (List FI)) => (p.1.val, rowsVal p.2)) _
    (fun acc (p : ℚ × List (List Interval)) => addWeightedRows p.1 acc p.2)
    (fun acc p => val_fAddWeightedRows p.1 acc p.2)]
  congr 1
  simp [rowsVal, fZeroRows, zeroRows, Interval.point]

/-- Per-leaf context computed once: converted geometry and per-action preparations. -/
structure LeafCtx where
  sizes : List F
  c : F
  v : F
  preps : List Prep

def mkLeafCtx (g : Geometry) (actions : List Action) : LeafCtx :=
  let sizes := g.sizes.map F.ofRat
  let c := F.ofRat g.c
  let v := F.ofRat g.v
  ⟨sizes, c, v, actions.map (mkPrep sizes c v (F.ofRat g.xi))⟩

def fLeafRows (ctx : LeafCtx) (reference : List ℚ) : List (List FI) :=
  let ref := reference.map F.ofRat
  fMixRows ctx.sizes.length (ctx.preps.map fun P => (P.weight, fCoeffs ctx.sizes ref ctx.c ctx.v P))

theorem val_fLeafRows (g : Geometry) (actions : List Action) (reference : List ℚ) :
    rowsVal (fLeafRows (mkLeafCtx g actions) reference) =
      mixRows g.sizes.length (actions.map (actionAtomWith logInterval g reference)) := by
  have hs : (g.sizes.map F.ofRat).map F.val = g.sizes := by
    simp [List.map_map, Function.comp_def]
  have hr : (reference.map F.ofRat).map F.val = reference := by
    simp [List.map_map, Function.comp_def]
  simp only [fLeafRows, mkLeafCtx, val_fMixRows, List.map_map, List.length_map]
  congr 1
  apply List.map_congr_left
  intro act _
  simp only [Function.comp_apply, actionAtomWith, mkPrep, F.val_ofRat]
  congr 1
  have := val_fCoeffs (g.sizes.map F.ofRat) (reference.map F.ofRat) (F.ofRat g.c) (F.ofRat g.v)
    (F.ofRat g.xi) act
  rw [hs, hr, F.val_ofRat, F.val_ofRat, F.val_ofRat] at this
  exact this

end APSP.PriceCertificate.CertificateReflection

end
end

/-! ### merged from `CertificateReflection` -/

section

/-!
Kernel-reflection checker for the concrete dual price certificate.

`fastAt` walks the price partition like `checkDecodedAt`, recomputing every
clip, but checks each leaf vertex with the sorting-free dual threshold test
(`checkVertexThreshold`).  Its only extra input is a hint tree giving one
rational threshold per polygon vertex.  Acceptance implies acceptance of the
original `checkDecodedAt`, so a kernel evaluation of `fastAt` on concrete
data proves `checkDecoded`.
-/

noncomputable section

namespace APSP.PriceCertificate.CertificateReflection

open APSP.PriceCertificate PriceTreeReplay ActionReplay

open private leafActions referenceAt from Submission.M6

/-- Per-vertex threshold hints, shaped like the price partition. -/
inductive Hints where
  | leaf (thresholds : List ℚ)
  | cut (inside outside : Hints)
  | skip

/-- Interval rows of a leaf mixture at one reference profile. -/
def leafRows (g : Geometry) (actions : List Action) (reference : List ℚ) : List (List Interval) :=
  mixRows g.sizes.length (actions.map (actionAtomWith logInterval g reference))

theorem fLeafRows_eq (g : Geometry) (actions : List Action) (reference : List ℚ) :
    rowsVal (fLeafRows (mkLeafCtx g actions) reference) = leafRows g actions reference :=
  val_fLeafRows g actions reference

def fastVertex (ctx : LeafCtx) (g : Geometry) (node : ReplayLeaf)
    (actions : List Action) (price : List ℚ) (threshold : ℚ) : Bool :=
  match referenceAt node price with
  | .ok r => checkVertexThreshold g actions price r (rowsVal (fLeafRows ctx r)) threshold
  | .error _ => false

def fastVertices (ctx : LeafCtx) (g : Geometry) (node : ReplayLeaf)
    (actions : List Action) : List (List ℚ) → List ℚ → Bool
  | [], _ => true
  | p :: ps, t :: ts => fastVertex ctx g node actions p t && fastVertices ctx g node actions ps ts
  | _ :: _, [] => false

def fastLeaf (g : Geometry) (node : ReplayLeaf)
    (polygon : List (List ℚ)) (thresholds : List ℚ) : Bool :=
  match leafActions g node with
  | .ok actions => fastVertices (mkLeafCtx g actions) g node actions polygon thresholds
  | .error _ => false

def fastAt (g : Geometry) : ReplayTree → Hints → List (List ℚ) → Bool
  | _, _, [] => true
  | .leaf node, .leaf ts, polygon => fastLeaf g node polygon ts
  | .cut normal inside outside, .cut hi ho, polygon =>
    match checkedClip polygon normal (-1), checkedClip polygon normal 1 with
    | .ok left, .ok right => fastAt g inside hi left && fastAt g outside ho right
    | _, _ => false
  | _, _, _ => false

theorem fastVertex_sound (g : Geometry) (node : ReplayLeaf) (actions : List Action)
    (hact : leafActions g node = .ok actions) (price : List ℚ) (t : ℚ)
    (h : fastVertex (mkLeafCtx g actions) g node actions price t = true) :
    checkLeafVertex g node price = true := by
  unfold fastVertex at h
  split at h
  next r href =>
    rw [fLeafRows_eq] at h
    exact checkLeafVertexFromAtoms_sound g node price r actions _ hact href rfl
      (checkVertexAtoms_of_mixed _ _ _ _ _ _ rfl (checkVertexThreshold_sound _ _ _ _ _ _ h))
  next => contradiction

theorem fastVertices_sound (g : Geometry) (node : ReplayLeaf) (actions : List Action)
    (hact : leafActions g node = .ok actions) :
    ∀ (polygon : List (List ℚ)) (ts : List ℚ),
      fastVertices (mkLeafCtx g actions) g node actions polygon ts = true →
      ∀ p ∈ polygon, checkLeafVertex g node p = true
  | [], _, _ => by simp
  | p :: ps, t :: ts, h => by
    simp only [fastVertices, Bool.and_eq_true] at h
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact fastVertex_sound g node actions hact q t h.1
    · exact fastVertices_sound g node actions hact ps ts h.2 q hq
  | _ :: _, [], h => by simp [fastVertices] at h

theorem fastLeaf_sound (g : Geometry) (node : ReplayLeaf) (polygon : List (List ℚ))
    (ts : List ℚ) (h : fastLeaf g node polygon ts = true) :
    checkDecodedAt g (.leaf node) polygon = true := by
  apply checkDecodedAt_leaf
  unfold fastLeaf at h
  split at h
  next actions hact => exact fastVertices_sound g node actions hact polygon ts h
  next => contradiction

theorem fastAt_sound (g : Geometry) :
    ∀ (tree : ReplayTree) (hints : Hints) (polygon : List (List ℚ)),
      fastAt g tree hints polygon = true → checkDecodedAt g tree polygon = true
  | tree, hints, [], _ => by cases tree <;> rfl
  | .leaf node, .leaf ts, p :: ps, h => fastLeaf_sound g node (p :: ps) ts h
  | .cut normal inside outside, .cut hi ho, p :: ps, h => by
    simp only [fastAt] at h
    split at h
    next left right hl hr =>
      simp only [Bool.and_eq_true] at h
      exact checkDecodedAt_cut g normal inside outside _ left right hl hr
        (fastAt_sound g inside hi left h.1) (fastAt_sound g outside ho right h.2)
    next => contradiction
  | .leaf _, .cut _ _, _ :: _, h => by simp [fastAt] at h
  | .leaf _, .skip, _ :: _, h => by simp [fastAt] at h
  | .cut _ _ _, .leaf _, _ :: _, h => by simp [fastAt] at h
  | .cut _ _ _, .skip, _ :: _, h => by simp [fastAt] at h


/-! ### Per-group composition

Kernel checks slow down superlinearly with the amount of work in one
declaration, so each reference group of a leaf is checked in its own theorem
and the groups are reassembled here. -/

theorem fastLeaf_vertices (g : Geometry) (node : ReplayLeaf) (polygon : List (List ℚ))
    (ts : List ℚ) (h : fastLeaf g node polygon ts = true) :
    ∀ p ∈ polygon, checkLeafVertex g node p = true := by
  unfold fastLeaf at h
  split at h
  next actions hact => exact fastVertices_sound g node actions hact polygon ts h
  next => contradiction

theorem forall_append {C : List ℚ → Prop} {P Q : List (List ℚ)}
    (hP : ∀ p ∈ P, C p) (hQ : ∀ p ∈ Q, C p) : ∀ p ∈ P ++ Q, C p := by
  intro p hp
  rcases List.mem_append.mp hp with h | h
  · exact hP p h
  · exact hQ p h

theorem leaf_cover (g : Geometry) (node : ReplayLeaf) (polygon S : List (List ℚ))
    (hS : ∀ p ∈ S, checkLeafVertex g node p = true)
    (hsub : polygon.all (fun p => S.contains p) = true) :
    checkDecodedAt g (.leaf node) polygon = true := by
  apply checkDecodedAt_leaf
  intro p hp
  have := List.all_eq_true.mp hsub p hp
  exact hS p (List.elem_iff.mp this)


end APSP.PriceCertificate.CertificateReflection

end
end

/-! ### merged from `CertificateReflectionKLook` -/

section

/-!
Kernel-friendly table lookups (tangent trie, entropy and binomial tables)
and list fusions used by the row mirror.
-/

noncomputable section

namespace APSP.PriceCertificate.CertificateReflection.K

open APSP.PriceCertificate CertificateReflection

/-! ### Grid multiply-accumulate -/

def iaddMulPt (g : FI) (s : F) (q : FI) : FI :=
  (kif kand (kand (kand (ionGrid g) (ionGrid q)) (iz q.lo.num)) (iz q.hi.num) then g else (iaddI g (imulPt s q)))

@[simp] theorem iaddMulPt_eq (g : FI) (s : F) (q : FI) : iaddMulPt g s q = FI.addMulPt g s q := by
  unfold iaddMulPt FI.addMulPt
  simp only [kif_eq, kand_eq, kcond_and, kite_and]
  simp only [ionGrid_eq, iz_eq, iaddI_eq, imulPt_eq]
  cases FI.onGrid g && FI.onGrid q && q.lo.num == 0 && q.hi.num == 0 <;> simp

/-! ### Fused list traversals -/

def lzw4 {α β γ δ ε : Type} (f : α → β → γ → δ → ε) (a : List α) :
    List β → List γ → List δ → List ε :=
  List.rec (fun _ _ _ => []) (fun x _ r bs cs ds =>
    List.rec (motive := fun _ => List ε) [] (fun b bs _ =>
      List.rec (motive := fun _ => List ε) [] (fun c cs _ =>
        List.rec (motive := fun _ => List ε) [] (fun d ds _ => f x b c d :: r bs cs ds) ds) cs) bs) a

def lfold2 {α β γ : Type} (f : α → β → γ → α) (a : List β) : List γ → α → α :=
  List.rec (fun _ s => s) (fun x _ r ys s => List.rec (motive := fun _ => α) s (fun y ys _ => r ys (f s x y)) ys) a

theorem zip_map_pair {α β γ : Type} (f : α → β → γ) (l : List α) (m : List β) :
    ((l.zip m).map fun (p : α × β) => f p.1 p.2) = List.zipWith f l m := by
  induction l generalizing m with
  | nil => rfl
  | cons x xs ih => cases m <;> simp_all

theorem zip3_map {α β γ ε : Type} (g : β → γ) (f : α → β → γ → ε) (a : List α) (c : List β) :
    ((a.zip (c.zip (c.map g))).map fun (p : α × β × γ) => f p.1 p.2.1 p.2.2) =
      List.zipWith (fun x y => f x y (g y)) a c := by
  induction a generalizing c with
  | nil => rfl
  | cons x xs ih => cases c <;> simp_all

theorem zip4_map {α β γ δ ε ζ : Type} (g : γ → δ)
    (F : α → β → γ → ε → δ → ζ) (a : List α) (b : List β) (c : List γ) (d : List ε) :
    (((a.zip b).zip ((c.zip (c.map g)).zip d)).map
        fun (p : (α × β) × ((γ × δ) × ε)) => F p.1.1 p.1.2 p.2.1.1 p.2.2 p.2.1.2) =
      lzw4 (fun x y z w => F x y z w (g z)) a b c d := by
  induction a generalizing b c d with
  | nil => rfl
  | cons x xs ih =>
    cases b with
    | nil => rfl
    | cons y ys =>
      cases c with
      | nil => rfl
      | cons z zs =>
        cases d with
        | nil => rfl
        | cons w ws =>
          simp only [List.zip_cons_cons, List.map_cons]
          rw [ih]; rfl

theorem lfold2_eq {α β γ : Type} (f : α → β → γ → α) (a : List β) (b : List γ) (s : α) :
    ((a.zip b).foldl (fun s (p : β × γ) => f s p.1 p.2) s) = lfold2 f a b s := by
  induction a generalizing b s with
  | nil => rfl
  | cons x xs ih => cases b <;> simp_all [lfold2]

/-! ### Tangent trie -/

noncomputable def kOGet (t : OTrie) : Nat → Option (FI × FI) :=
  OTrie.rec (motive := fun _ => Nat → Option (FI × FI)) (fun _ => Option.none)
    (fun v i => (kif Nat.beq i 0 then (some v) else Option.none))
    (fun _ _ gl gr i => (kif Nat.beq (Nat.mod i 2) 0 then (gl (Nat.div i 2)) else (gr (Nat.div i 2)))) t

theorem kOGet_eq (t : OTrie) (i : Nat) : kOGet t i = t.get i := by
  induction t generalizing i with
  | none => rfl
  | leaf v => show (kif _ then _ else _) = _; simp [OTrie.get, kif_eq, Bool.cond_eq_ite]
  | node l r ihl ihr =>
    show (kif _ then kOGet l _ else kOGet r _) = _
    rw [ihl, ihr]; simp only [kif_eq, OTrie.get, kif_eq, kand_eq, kcond_and, kite_and, Bool.cond_eq_ite, Nat.beq_eq]; rfl

def kclamp : Int → Nat
  | .ofNat m => (kif Nat.ble m 0 then 1 else ((kif Nat.ble 65535 m then 65535 else m)))
  | .negSucc _ => 1

theorem kclamp_eq (z : Int) : kclamp z = (max 1 (min 65535 z)).toNat := by
  cases z with
  | ofNat m =>
    simp only [kclamp, kif_eq, kand_eq, kcond_and, kite_and, Bool.cond_eq_ite]
    split <;> rename_i h1
    · simp at h1; subst h1; rfl
    · split <;> rename_i h2
      · simp [Int.ofNat_eq_natCast] at h1 h2 ⊢; omega
      · simp [Int.ofNat_eq_natCast] at h1 h2 ⊢; omega
  | negSucc m => simp only [kclamp]; omega

def kTanIdx (n k : F) : Nat :=
  (kif iz n.num then 32768 else (kclamp (ffloor (fadd (fdiv (fmul ⟨65536, 0⟩ k) n) ⟨1, 1⟩))))

theorem kTanIdx_eq (n k : F) : kTanIdx n k = (fTangentIdx n k).toNat := by
  unfold kTanIdx fTangentIdx
  rw [iz_eq]
  cases n.num == 0
  · simp [kclamp_eq]
  · rfl

noncomputable def kTan (n k : F) : FI × FI :=
  match kOGet tanTab (kTanIdx n k) with
  | some v => v
  | Option.none => fTangent n k

@[simp] theorem kTan_eq (n k : F) : kTan n k = fTan n k := by
  unfold kTan fTan fTangentWith
  rw [kOGet_eq, kTanIdx_eq]
  generalize tanTab.get _ = o; cases o <;> rfl

/-! ### Entropy and binomial tables -/

def kEFind (k : Nat) (q : F) (es : List (Nat × F × FI)) : Option FI :=
  List.rec Option.none (fun e _ r => (kif kand (Nat.beq e.1 k) (feqb e.2.1 q) then (some e.2.2) else r)) es

theorem kEFind_eq (k : Nat) (q : F) (es : List (Nat × F × FI)) :
    kEFind k q es = ETree.find k q es := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    show (kif _ then _ else kEFind k q es) = _
    rw [ih, feqb_eq]; simp [kif_eq, kcond_and, kite_and, ETree.find, kif_eq, kand_eq, kcond_and, kite_and, Bool.cond_eq_ite]

noncomputable def kEGet (t : ETree) : Nat → F → Option FI :=
  ETree.rec (motive := fun _ => Nat → F → Option FI) (fun _ _ => Option.none)
    (fun key _ _ gl gr k q => (kif Nat.blt k key then (gl k q) else (gr k q)))
    (fun es k q => kEFind k q es) t

theorem kEGet_eq (t : ETree) (k : Nat) (q : F) : kEGet t k q = t.get k q := by
  induction t with
  | none => rfl
  | branch key l r ihl ihr =>
    show (kif _ then kEGet l k q else kEGet r k q) = _
    rw [ihl, ihr]; simp [kif_eq, ETree.get, kif_eq, kand_eq, kcond_and, kite_and, Bool.cond_eq_ite]
  | chunk es => exact kEFind_eq k q es

def kekey (x : F) : Nat := Nat.add (Nat.mul x.den 18446744073709551616) (Int.toNat x.num)

theorem kekey_eq (x : F) : kekey x = ekey x := by
  simp [kekey, ekey]

noncomputable def kEEval (t : ETree) (f : F → FI) (q : F) : FI :=
  match kEGet t (kekey q) q with
  | some v => v
  | Option.none => f q

@[simp] theorem kEEval_eq (t : ETree) (f : F → FI) (q : F) : kEEval t f q = t.eval f q := by
  unfold kEEval ETree.eval; rw [kEGet_eq, kekey_eq]
  generalize t.get _ _ = o; cases o <;> rfl

noncomputable def kBinaryT (u : F) : FI := kEEval etab fBinary u

@[simp] theorem kBinaryT_eq (u : F) : kBinaryT u = fBinaryT u := by simp [kBinaryT, fBinaryT]

noncomputable def kBinT (c v d : F) : FI :=
  (kif kand (feqb c binC) (feqb v binV) then (kEEval btab (fBin binC binV) d) else (fBin c v d))

@[simp] theorem kBinT_eq (c v d : F) : kBinT c v d = fBinT c v d := by
  unfold kBinT fBinT; simp [kif_eq, kand_eq, kcond_and, kite_and, Bool.cond_eq_ite]

end APSP.PriceCertificate.CertificateReflection.K

end
end

/-! ### merged from `CertificateReflectionKMirror` -/

section

/-!
Kernel-friendly mirror of the coefficient rows (`fCoeffs`) and the leaf
mixture (`fLeafRows`), proved equal to the originals.
-/

noncomputable section

namespace APSP.PriceCertificate.CertificateReflection.K

open APSP.PriceCertificate CertificateReflection ActionReplay PriceTreeReplay

theorem isubI_fun : isubI = FI.sub := by funext a b; exact isubI_eq a b

def kzeroI : FI := ⟨⟨.ofNat 0, SD⟩, ⟨.ofNat 0, SD⟩⟩

@[simp] theorem kzeroI_eq : kzeroI = zeroI := by simp [kzeroI, zeroI, SD_eq]

def ktwoG : F := ⟨.ofNat 158456325028528675187087900672, SD⟩

@[simp] theorem ktwoG_eq : ktwoG = twoG := by simp [ktwoG, twoG, SD_eq]

def kdot (xs : List F) : List F → F :=
  List.rec (fun _ => kzero)
    (fun x _ r ys => List.rec (motive := fun _ => F) kzero (fun y ys _ => fnorm (fadd (fmul x y) (r ys))) ys) xs

@[simp] theorem kdot_eq (xs ys : List F) : kdot xs ys = fdot xs ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> rfl
  | cons x xs ih =>
    cases ys with
    | nil => rfl
    | cons y ys => show fnorm (fadd (fmul x y) (kdot xs ys)) = _; rw [ih]; simp [fdot]

def kfsum (xs : List F) : F := List.rec kzero (fun x _ r => fadd x r) xs

@[simp] theorem kfsum_eq (xs : List F) : kfsum xs = fsum xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => show fadd x (kfsum xs) = _; rw [ih]; simp [fsum]

noncomputable def kGroup (c rp rs s0 : F) (mask u : List F) : List FI :=
  let t := kTan rp rs
  let t12 := iaddI t.1 t.2
  iaddI (imulPt (fsub c kone) t.1) (imulPt s0 t12) ::
    lzw (fun m ui => (kif kand (iz m.num) (iz ui.num) then kzeroI else (isubI (imulPt m t.1) (imulPt ui t12))))
      mask u

attribute [local simp] kif_eq kand_eq kcond_and kite_and Bool.cond_eq_ite

@[simp] theorem kGroup_eq (c rp rs s0 : F) (mask u : List F) :
    kGroup c rp rs s0 mask u = fGroup c rp rs s0 mask u := by
  have h := zip_map_pair (fun m ui => if (m.num == 0 && ui.num == 0) = true then zeroI
    else (FI.mulPt m (fTan rp rs).1).sub (FI.mulPt ui ((fTan rp rs).1.add (fTan rp rs).2))) mask u
  beta_reduce at h
  simp only [kGroup, fGroup, kTan_eq, iaddI_eq, imulPt_eq, fsub_eq, kone_eq, lzw_eq, iz_eq,
    isubI_eq, kzeroI_eq, kif_eq, kand_eq, kcond_and, kite_and, Bool.cond_eq_ite]
  rw [h]

noncomputable def kReadAtom (n ref u mask : F) (h : FI) : FI × FI :=
  (kif iz mask.num then (kzeroI, kzeroI) else (let t := kTan n (fadd ref (fmul u (fsub n ref)))
     (imulPt (fmul mask n) (isubI (iaddI t.1 (imulPt u t.2)) h),
      imulPt mask (iaddI (iaddI (imulPt (fsub kone u) t.2) h) (FI.point ktwoG)))))

@[simp] theorem kReadAtom_eq (n ref u mask : F) (h : FI) :
    kReadAtom n ref u mask h = fReadAtom n ref u mask h := by
  simp only [kReadAtom, fReadAtom, kTan_eq, iaddI_eq, imulPt_eq, fsub_eq, kone_eq, iz_eq,
    isubI_eq, kzeroI_eq, fadd_eq, fmul_eq, ktwoG_eq, kif_eq, kand_eq, kcond_and, kite_and, Bool.cond_eq_ite]

noncomputable def kRead (sizes ref u mask : List F) : List FI :=
  let atoms := lzw4 (fun n r ui m => kReadAtom n r ui m (kBinaryT ui)) sizes ref u mask
  lfoldl (fun acc atom => iaddI acc atom.1) atoms kzeroI :: lmap Prod.snd atoms

@[simp] theorem kRead_eq (sizes ref u mask : List F) : kRead sizes ref u mask = fRead sizes ref u mask := by
  have h := zip4_map fBinaryT (fun n r ui m h => fReadAtom n r ui m h) sizes ref u mask
  simp only [kRead, fRead, fReadAtoms, kReadAtom_eq, kBinaryT_eq, lfoldl_eq, lmap_eq,
    iaddI_eq, kzeroI_eq]
  rw [← h]

noncomputable def kTable (c v d p : F) (depth : Nat) (bin : FI) (mask : List F) : FI × List FI :=
  (kif Nat.beq depth 0 then (kzeroI, lmap (fun _ => kzeroI) mask) else (let t := kTan (fsub c d) p
     (isubI (iaddI (iaddI bin (imulPt (fsub c d) t.1)) (imulPt (fsub kone d) t.2))
        (FI.point (fmul F.two v)),
      lmap (fun m => (kif iz m.num then kzeroI else (imulPt m (isubI (FI.point ktwoG) t.2)))) mask)))

@[simp] theorem kTable_eq (c v d p : F) (depth : Nat) (bin : FI) (mask : List F) :
    kTable c v d p depth bin mask = fTable c v d p depth bin mask := by
  simp only [kTable, fTable, kTan_eq, iaddI_eq, imulPt_eq, fsub_eq, kone_eq, iz_eq,
    isubI_eq, kzeroI_eq, fmul_eq, ktwoG_eq, lmap_eq, kif_eq, kand_eq, kcond_and, kite_and, Bool.cond_eq_ite]

def kRepl (t : FI × FI) (m ui : F) (h : FI) : FI :=
  (kif kand (iz m.num) (iz ui.num) then kzeroI else (isubI (iaddI (imulPt m t.1) (imulPt ui t.2)) h))

@[simp] theorem kRepl_eq (t : FI × FI) (m ui : F) (h : FI) : kRepl t m ui h = fRepl t m ui h := by
  simp only [kRepl, fRepl, iz_eq, kzeroI_eq, isubI_eq, iaddI_eq, imulPt_eq, kif_eq, kand_eq, kcond_and, kite_and, Bool.cond_eq_ite]

def kDotI (a : List F) (b : List FI) : FI := lfold2 (fun s x y => iaddMulPt s x y) a b kzeroI

@[simp] theorem kDotI_eq (a : List F) (b : List FI) : kDotI a b = fDotI a b := by
  simp only [kDotI, fDotI, ← lfold2_eq, iaddMulPt_eq, kzeroI_eq]

noncomputable def kStartup (c v d p w : F) (depth : Nat) (sizes mask u : List F) (bin : FI)
    (allEq : Bool) : List FI :=
  let tb := kTable c v d p depth bin mask
  (kif allEq then (tb.1 :: tb.2) else (let t := kTan p w
     let extra := lzw (fun m ui => kRepl t m ui (kBinaryT ui)) mask u
     iaddI tb.1 (kDotI sizes extra) :: lzw isubI tb.2 extra))

@[simp] theorem kStartup_eq (c v d p w : F) (depth : Nat) (sizes mask u : List F) (bin : FI)
    (allEq : Bool) :
    kStartup c v d p w depth sizes mask u bin allEq = fStartup c v d p w depth sizes mask u bin allEq := by
  have h := zip3_map fBinaryT (fun m ui h => fRepl (fTan p w) m ui h) mask u
  simp only [kStartup, fStartup, kTable_eq, kTan_eq, kRepl_eq, kBinaryT_eq, kDotI_eq, lzw_eq,
    iaddI_eq, isubI_eq, isubI_fun, kif_eq, kand_eq, kcond_and, kite_and, Bool.cond_eq_ite]
  rw [h]

end APSP.PriceCertificate.CertificateReflection.K

end
end

/-! ### merged from `CertificateReflectionKThr` -/

section

/-!
`F`-arithmetic version of the per-vertex dual threshold test
`checkVertexThreshold` and of the action validity guard `leafActions`,
so the kernel never normalises rationals on the hot path.
-/

noncomputable section

namespace APSP.PriceCertificate.CertificateReflection.K

open APSP.PriceCertificate CertificateReflection ActionReplay PriceTreeReplay

open private leafActions validAction priceRows budgetRows addPricedRow thresholdPriceCheck
  supportPenalty from Submission.M6

/-! ### Values of `F` lists -/

def vals (xs : List F) : List ℚ := xs.map F.val

def kBudgetRow (row : List FI) (budget : F) : List F :=
  (iaddI (row.headD ⟨⟨0, 0⟩, ⟨0, 0⟩⟩) (FI.point (fneg budget))).hi :: lmap FI.hi row.tail

theorem kBudgetRow_val (row : List FI) (budget : F) :
    vals (kBudgetRow row budget) = budgetUpperRow (row.map FI.val) budget.val := by
  have hpt : (FI.point (fneg budget)).val = Interval.point (-budget.val) := by
    simp [FI.val, FI.point, Interval.point, fneg_eq]
  cases row with
  | nil =>
    have h0 : (⟨⟨0, 0⟩, ⟨0, 0⟩⟩ : FI).val = Interval.point 0 := by simp [FI.val, F.val, Interval.point]
    simp only [kBudgetRow, budgetUpperRow, vals, List.map_nil, List.headD_nil, List.tail_nil,
      lmap_eq, List.map_cons, iaddI_eq]
    rw [← h0, ← hpt, ← FI.val_add]; rfl
  | cons r rs =>
    simp only [kBudgetRow, budgetUpperRow, vals, List.map_cons, List.headD_cons, List.tail_cons,
      lmap_eq, iaddI_eq, List.map_map]
    rw [← hpt, ← FI.val_add]; rfl

def kBudgetRows (weight : F) (rows : List (List FI)) (budgets : List F) : List (List F) :=
  lzw (fun row b => kBudgetRow row (fmul weight b)) rows budgets

theorem kBudgetRows_val (weight : F) (rows : List (List FI)) (budgets : List F) :
    (kBudgetRows weight rows budgets).map vals =
      budgetRows weight.val (rowsVal rows) (vals budgets) := by
  unfold kBudgetRows budgetRows rowsVal vals
  rw [lzw_eq]
  induction rows generalizing budgets with
  | nil => rfl
  | cons r rs ih =>
    cases budgets with
    | nil => rfl
    | cons b bs =>
      simp only [List.zipWith_cons_cons, List.map_cons, List.zip_cons_cons]
      rw [ih bs]
      congr 1
      have := kBudgetRow_val r (fmul weight b)
      simp only [vals, fmul_eq, F.val_mul] at this ⊢
      exact this

def kPriceRows (n : Nat) (rows : List (List F)) (prices : List F) : List F :=
  lfold2 (fun acc row p => lzw (fun a b => fadd a (fmul p b)) acc row) rows prices
    (lrep (Nat.succ n) kzero)

theorem kPriceRows_val (n : Nat) (rows : List (List F)) (prices : List F) :
    vals (kPriceRows n rows prices) = priceRows n (rows.map vals) (vals prices) := by
  unfold kPriceRows priceRows
  rw [← lfold2_eq]
  have h := foldl_hom vals (fun (p : List F × F) => (vals p.1, p.2.val))
    (fun s (p : List F × F) => lzw (fun a b => fadd a (fmul p.2 b)) s p.1)
    (fun acc (rp : List ℚ × ℚ) => addPricedRow acc rp.1 rp.2)
    (fun a b => by
      simp only [vals, lzw_eq, addPricedRow, List.map_zipWith, List.zipWith_map, fadd_eq, fmul_eq,
        F.val_add, F.val_mul])
    (rows.zip prices) (lrep (Nat.succ n) kzero)
  rw [h, show vals prices = prices.map F.val from rfl, zip_map_both]
  have hi : vals (lrep (Nat.succ n) kzero) = List.replicate (n+1) 0 := by simp [vals, kzero, F.val]
  rw [hi]

def kTPC (coeff caps : List F) (mass threshold : F) : Bool :=
  let shells := coeff.tail.zip caps
  kand (kand (kand (fle kzero mass) (shells.all fun sc => fle kzero sc.2))
      (fle mass (kfsum (lmap Prod.snd shells))))
    (flt (fadd (fadd (coeff.headD kzero) (fmul threshold mass))
      (kfsum (lmap (fun sc => fmul (fmax kzero (fsub sc.1 threshold)) sc.2) shells))) kzero)

theorem kTPC_eq (coeff caps : List F) (mass threshold : F) :
    kTPC coeff caps mass threshold =
      thresholdPriceCheck (vals coeff) (vals caps) mass.val threshold.val := by
  have hz : kzero.val = 0 := by simp [kzero, F.val]
  have hhead : (coeff.headD kzero).val = (vals coeff).headD 0 := by
    cases coeff <;> simp [vals, hz]
  have hshell : (vals coeff).tail.zip (vals caps) =
      (coeff.tail.zip caps).map fun sc => (sc.1.val, sc.2.val) := by
    cases coeff <;> simp [vals, zip_map_both]
  unfold kTPC thresholdPriceCheck supportPenalty
  simp only [kand_eq, kcond_and, kif_eq, fle_eq, flt_eq, F.le_iff, F.lt_iff, lmap_eq, kfsum_eq,
    val_fsum, fadd_eq, fmul_eq, fmax_eq, fsub_eq, F.val_add, F.val_mul, F.val_max, F.val_sub, hz,
    hhead, hshell, List.map_map, List.all_map, Function.comp_def]

/-! ### The vertex test -/

def kPriceF (price : List ℚ) : List F :=
  lzw fmul (lmap F.ofRat price) [kone, kone, ⟨.ofNat 1, 999⟩]

theorem kPriceF_val (price : List ℚ) :
    vals (kPriceF price) = List.zipWith (· * ·) price [1, 1, 1/1000] := by
  have h3 : (⟨.ofNat 1, 999⟩ : F).val = 1/1000 := by norm_num [F.val]
  have h1 : kone.val = 1 := by simp [kone, F.val]
  rcases price with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩ <;>
    simp [kPriceF, vals, h1] <;> norm_num [F.val]

def kWeight (actions : List Action) : F := kfsum (lmap (fun a => F.ofRat a.weight) actions)

theorem kWeight_val (actions : List Action) : (kWeight actions).val = (actions.map Action.weight).sum := by
  simp [kWeight, List.map_map, Function.comp_def]

def kCheckThr (g : Geometry) (actions : List Action) (price reference : List ℚ)
    (rows : List (List FI)) (threshold : ℚ) : Bool :=
  !(price.length ≠ 3 || !(price.all (· ≥ 0))) &&
    !(reference.length ≠ g.sizes.length || !(reference.zip g.sizes).all (fun (x,n) => 0 ≤ x ∧ x ≤ n)) &&
    kTPC (kPriceRows (llen g.sizes) (kBudgetRows (kWeight actions) rows (lmap F.ofRat g.budgets))
      (kPriceF price)) (lmap F.ofRat g.sizes) (F.ofRat g.v) (F.ofRat threshold)

theorem vals_ofRat (xs : List ℚ) : vals (lmap F.ofRat xs) = xs := by
  simp [vals, List.map_map, Function.comp_def]

theorem kCheckThr_eq (g : Geometry) (actions : List Action) (price reference : List ℚ)
    (rows : List (List FI)) (threshold : ℚ) :
    kCheckThr g actions price reference rows threshold =
      checkVertexThreshold g actions price reference (rowsVal rows) threshold := by
  unfold kCheckThr checkVertexThreshold
  rw [kTPC_eq, kPriceRows_val, kBudgetRows_val, kPriceF_val, kWeight_val, vals_ofRat, vals_ofRat,
    F.val_ofRat, F.val_ofRat, llen_eq]

/-! ### Action validity -/

def kValid (n : Nat) (a : Action) : Bool :=
  kand (kand (kand (kand (kand (Nat.blt a.depth n) (Nat.beq (Nat.add a.depth (llen a.owners)) n))
    (ilt (Int.ofNat 0) a.weight.num)) (ilt (Int.ofNat 0) a.a.num))
    (ilt (Int.ofNat a.k.den) a.k.num))
    (a.owners.all fun u => kand (ilt (Int.ofNat 0) u.num) (ilt u.num (Int.ofNat u.den)))

theorem rat_one_lt (q : ℚ) : 1 < q ↔ (q.den : Int) < q.num := by
  rw [← Rat.num_div_den q]
  have hd : (0 : ℚ) < q.den := by exact_mod_cast q.den_pos
  rw [one_lt_div hd, Rat.num_div_den q]
  exact_mod_cast Iff.rfl

theorem rat_lt_one (q : ℚ) : q < 1 ↔ q.num < (q.den : Int) := by
  rw [← Rat.num_div_den q]
  have hd : (0 : ℚ) < q.den := by exact_mod_cast q.den_pos
  rw [div_lt_one hd, Rat.num_div_den q]
  exact_mod_cast Iff.rfl

theorem kValid_eq (g : Geometry) (a : Action) :
    kValid g.sizes.length a = decide (validAction g a) := by
  rw [Bool.eq_iff_iff, decide_eq_true_iff]
  unfold kValid validAction
  simp only [kand_eq, kcond_and, kif_eq, ilt_eq, llen_eq, Bool.and_eq_true, decide_eq_true_eq,
    Nat.blt_eq, Nat.beq_eq, Nat.add_eq, List.all_eq_true, gt_iff_lt]
  simp only [Int.ofNat_eq_natCast, Nat.cast_zero, Rat.num_pos, ← rat_one_lt, ← rat_lt_one]
  tauto

def kLeafActions (g : Geometry) (node : ReplayLeaf) : Except String (List Action) :=
  let actions := node.actions
  kif kor actions.isEmpty (!actions.all (kValid (llen g.sizes))) then .error "invalid action mixture"
  else .ok actions
where kor (a b : Bool) : Bool := Bool.rec (motive := fun _ => Bool) b true a

theorem kLeafActions_eq (g : Geometry) (node : ReplayLeaf) : kLeafActions g node = leafActions g node := by
  have h : (fun a => kValid (llen g.sizes) a) = fun a => decide (validAction g a) := by
    funext a; rw [llen_eq]; exact kValid_eq g a
  have hor (a b : Bool) : kLeafActions.kor a b = (a || b) := by cases a <;> rfl
  unfold kLeafActions leafActions
  simp only [kif_eq, hor, h]
  cases node.actions.isEmpty || !node.actions.all (fun a => decide (validAction g a)) <;> rfl

end APSP.PriceCertificate.CertificateReflection.K

end
end

/-! ### merged from `CertificateReflectionKLeaf` -/

section

/-!
Kernel-friendly leaf check `kLeaf`, equal to `fastLeaf`. Shards state
`kLeaf … = true` and are consumed through `kLeaf_vertices`.

Status (2026-12-10): modules `CertificateReflectionK{Arith,Int,F,Log,Look,Mirror,Thr,Leaf}`.
Every `k*` function is proved equal to its original, so the generated
shards, tables and `Main` keep the same downstream statements. Measured
sequentially (one `lean` process): Shard00 182 s -> 47 s, Main 124 s -> 48 s,
Tan0 47 s / 35 MB -> 7 s / 3.0 MB, Ent0 40 s / 24 MB -> 6 s / 2.5 MB,
Data 75 s / 159 MB -> 59 s / 15 MB. Still on the `Rat` side: `allEq` in
`kPrep`, `referenceAt` and `Main`'s `checkedClip` theorems.
-/

noncomputable section

namespace APSP.PriceCertificate.CertificateReflection.K

open APSP.PriceCertificate CertificateReflection ActionReplay PriceTreeReplay

open private leafActions referenceAt from Submission.M6

attribute [local simp] Bool.cond_eq_ite

def kOmega (a k : F) : F :=
  let large := fmax a (fmax kone k)
  let small := fmin a (fmin kone k)
  let middle := fsub (fsub (fadd (fadd a kone) k) large) small
  fadd (fadd large middle)
    (fdiv (F.pow (fmax kzero (fsub (fmul (fadd large middle) small) (fmul large middle))) 2)
      (fmul (fmul (fmul ⟨4, 0⟩ large) middle) small))

@[simp] theorem kOmega_eq (a k : F) : kOmega a k = fOmega a k := by
  simp only [kOmega, fOmega, fmax_eq, fmin_eq, fsub_eq, fadd_eq, fdiv_eq, fmul_eq, kone_eq, kzero_eq]

noncomputable def kPrep (sizes : List F) (c v xi : F) (act : Action) : Prep :=
  let owners := lmap F.ofRat act.owners
  let d := fnorm (kfsum (ltake sizes act.depth))
  { depth := act.depth
    u := lapp (lrep act.depth kzero) owners
    mask := lapp (lrep act.depth kzero) (lrep (llen owners) kone)
    d := d
    bin := kBinT c v d
    allEq := act.owners.all (· == act.owners.headD 0)
    W := fnorm (fadd (fnorm (kOmega (F.ofRat act.a) (F.ofRat act.k))) xi)
    a := F.ofRat act.a
    k := F.ofRat act.k
    weight := F.ofRat act.weight }

@[simp] theorem kPrep_eq (sizes : List F) (c v xi : F) (act : Action) :
    kPrep sizes c v xi act = mkPrep sizes c v xi act := by
  simp only [kPrep, mkPrep, lmap_eq, fnorm_eq, kfsum_eq, ltake_eq, lapp_eq, lrep_eq, llen_eq,
    kzero_eq, kone_eq, kBinT_eq, fadd_eq, kOmega_eq]

def kZipAdd (s : F) (xs ys : List FI) : List FI := lzw (fun g q => iaddMulPt g s q) xs ys

@[simp] theorem kZipAdd_eq (s : F) (xs ys : List FI) : kZipAdd s xs ys = fZipAdd s xs ys := by
  simp [kZipAdd, fZipAdd]

noncomputable def kCoeffs (sizes ref : List F) (c v : F) (P : Prep) : List (List FI) :=
  let privateMass := lzw fsub sizes ref
  let p := kdot P.mask privateMass
  let x := kdot P.mask ref
  let w := kdot P.u privateMass
  let startupBase := kStartup c v P.d p w P.depth sizes P.mask P.u P.bin P.allEq
  let z := kGroup c (fnorm (fadd (fadd (fsub c kone) x) w)) w (kdot sizes P.u) P.mask P.u
  [kZipAdd (fnorm (fsub (fsub P.W P.k) kone)) startupBase z,
   kZipAdd (fnorm (fsub (fsub P.W P.k) P.a)) (kRead sizes ref P.u P.mask) z,
   lmap (imulPt P.k) z]

theorem fsub_fun : fsub = F.sub := by funext a b; exact fsub_eq a b

theorem imulPt_fun (k : F) : imulPt k = FI.mulPt k := by funext b; exact imulPt_eq k b

@[simp] theorem kCoeffs_eq (sizes ref : List F) (c v : F) (P : Prep) :
    kCoeffs sizes ref c v P = fCoeffs sizes ref c v P := by
  simp only [kCoeffs, fCoeffs, lzw_eq, fsub_fun, kdot_eq, kStartup_eq, kGroup_eq, fnorm_eq,
    fadd_eq, kone_eq, kZipAdd_eq, kRead_eq, lmap_eq, imulPt_fun, F.sub]

def kAddW (weight : F) (acc atom : List (List FI)) : List (List FI) :=
  lzw (fun l r => lzw (fun x y => iaddMulPt x weight y) l r) acc atom

def kMix (n : Nat) (atoms : List (F × List (List FI))) : List (List FI) :=
  lfoldl (fun acc wa => kAddW wa.1 acc wa.2) atoms (lrep 3 (lrep (Nat.succ n) kzeroI))

@[simp] theorem kMix_eq (n : Nat) (atoms : List (F × List (List FI))) :
    kMix n atoms = fMixRows n atoms := by
  simp [kMix, fMixRows, kAddW, fAddWeightedRows, fZeroRows]

noncomputable def kLeafCtx (g : Geometry) (actions : List Action) : LeafCtx :=
  let sizes := lmap F.ofRat g.sizes
  let c := F.ofRat g.c
  let v := F.ofRat g.v
  ⟨sizes, c, v, lmap (kPrep sizes c v (F.ofRat g.xi)) actions⟩

theorem kPrep_fun (sizes : List F) (c v xi : F) : kPrep sizes c v xi = mkPrep sizes c v xi := by
  funext a; exact kPrep_eq sizes c v xi a

@[simp] theorem kLeafCtx_eq (g : Geometry) (actions : List Action) :
    kLeafCtx g actions = mkLeafCtx g actions := by
  simp only [kLeafCtx, mkLeafCtx, lmap_eq, kPrep_fun]

noncomputable def kLeafRows (ctx : LeafCtx) (reference : List ℚ) : List (List FI) :=
  let ref := lmap F.ofRat reference
  kMix (llen ctx.sizes) (lmap (fun P => (P.weight, kCoeffs ctx.sizes ref ctx.c ctx.v P)) ctx.preps)

@[simp] theorem kLeafRows_eq (ctx : LeafCtx) (reference : List ℚ) :
    kLeafRows ctx reference = fLeafRows ctx reference := by
  simp only [kLeafRows, fLeafRows, lmap_eq, llen_eq, kMix_eq, kCoeffs_eq]

noncomputable def kVertex (ctx : LeafCtx) (g : Geometry) (node : ReplayLeaf)
    (actions : List Action) (price : List ℚ) (threshold : ℚ) : Bool :=
  match referenceAt node price with
  | .ok r => kCheckThr g actions price r (kLeafRows ctx r) threshold
  | .error _ => false

theorem kVertex_eq (ctx : LeafCtx) (g : Geometry) (node : ReplayLeaf)
    (actions : List Action) (price : List ℚ) (threshold : ℚ) :
    kVertex ctx g node actions price threshold = fastVertex ctx g node actions price threshold := by
  unfold kVertex fastVertex
  generalize referenceAt node price = o
  cases o <;> simp [kCheckThr_eq]

noncomputable def kVertices (ctx : LeafCtx) (g : Geometry) (node : ReplayLeaf)
    (actions : List Action) : List (List ℚ) → List ℚ → Bool
  | [], _ => true
  | p :: ps, t :: ts => kVertex ctx g node actions p t && kVertices ctx g node actions ps ts
  | _ :: _, [] => false

theorem kVertices_eq (ctx : LeafCtx) (g : Geometry) (node : ReplayLeaf) (actions : List Action) :
    ∀ ps ts, kVertices ctx g node actions ps ts = fastVertices ctx g node actions ps ts
  | [], _ => rfl
  | p :: ps, t :: ts => by
    simp only [kVertices, fastVertices, kVertex_eq, kVertices_eq ctx g node actions ps ts]
  | _ :: _, [] => rfl

/-- The kernel-friendly leaf check. -/
noncomputable def kLeaf (g : Geometry) (node : ReplayLeaf)
    (polygon : List (List ℚ)) (thresholds : List ℚ) : Bool :=
  match kLeafActions g node with
  | .ok actions => kVertices (kLeafCtx g actions) g node actions polygon thresholds
  | .error _ => false

theorem kLeaf_eq (g : Geometry) (node : ReplayLeaf) (polygon : List (List ℚ)) (ts : List ℚ) :
    kLeaf g node polygon ts = fastLeaf g node polygon ts := by
  unfold kLeaf fastLeaf
  rw [kLeafActions_eq]
  generalize leafActions g node = o
  cases o <;> simp [kVertices_eq]

theorem kLeaf_vertices (g : Geometry) (node : ReplayLeaf) (polygon : List (List ℚ))
    (ts : List ℚ) (h : kLeaf g node polygon ts = true) :
    ∀ p ∈ polygon, checkLeafVertex g node p = true :=
  fastLeaf_vertices g node polygon ts (by rw [← kLeaf_eq]; exact h)

end APSP.PriceCertificate.CertificateReflection.K

end
end

/-! ### merged from `FoldedCount` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open scoped BigOperators Matrix

/-- Each folded middle index contributes one exactly when its two selectors agree. -/
theorem folded_middle_selector {D : Type*} [Fintype D] [DecidableEq D] (a b : D) :
    (∑ s : D, (if s = a then (1 : ℕ) else 0) * (if s = b then 1 else 0)) =
      (if a = b then 1 else 0) := by
  calc
    _ = ∑ s : D, if s = a then (if s = b then (1 : ℕ) else 0) else 0 := by
      apply Finset.sum_congr rfl
      intro s _
      by_cases h : s = a <;> simp [h]
    _ = _ := by simp

private theorem folded_agreement (d : ℕ) (a b T left right : ℤ)
    (digits : (left + right : ZMod d) = (-T : ℤ)) :
    ((a : ZMod d) + (left : ZMod d) = -(b : ZMod d) - (right : ZMod d)) ↔
      (d : ℤ) ∣ a+b-T := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast at digits ⊢
  constructor <;> intro h
  · linear_combination h - digits
  · linear_combination h + digits

/-- In the fully folded algorithm the selected entry counts modular witnesses
in the middle block, with signed input weights and an arbitrary signed target. -/
theorem fullFold_count {K : Type*} [Fintype K]
    (d : ℕ) [NeZero d] (A B : K → ℤ) (T left right : ℤ)
    (digits : (left + right : ZMod d) = (-T : ℤ)) :
    (∑ k : K, ∑ s : ZMod d,
      (if s = (A k : ZMod d) + (left : ZMod d) then (1 : ℕ) else 0) *
      (if s = -(B k : ZMod d) - (right : ZMod d) then 1 else 0)) =
      ∑ k : K, if (d : ℤ) ∣ A k + B k - T then 1 else 0 := by
  classical
  apply Finset.sum_congr rfl
  intro k _
  rw [folded_middle_selector]
  simp only [folded_agreement d (A k) (B k) T left right digits]

/-- Euclidean digits for the folded request fit any padded rectangle whose
area covers the modulus. The row and column digits depend only on the target. -/
theorem fullFold_digits (d : ℕ) [NeZero d] (T width height : ℤ)
    (hw : 0 < width) (harea : (d : ℤ) ≤ height * width) :
    let r := (-T) % (d : ℤ)
    let row := r % width
    let col := r / width
    (0 ≤ row ∧ row < width) ∧ (0 ≤ col ∧ col < height) ∧
      (row : ZMod d) + (width * col : ℤ) = (-T : ℤ) := by
  have hd : 0 < (d : ℤ) := by exact_mod_cast (Nat.pos_of_ne_zero (NeZero.ne d))
  dsimp
  refine ⟨⟨Int.emod_nonneg _ hw.ne', Int.emod_lt_of_pos _ hw⟩,
    ⟨Int.ediv_nonneg (Int.emod_nonneg _ hd.ne') hw.le,
      (Int.ediv_lt_iff_lt_mul hw).2 ((Int.emod_lt_of_pos _ hd).trans_le harea)⟩, ?_⟩
  rw [← Int.cast_add, mul_comm width, Int.emod_add_ediv_mul]
  exact (ZMod.intCast_eq_intCast_iff' _ _ _).mpr (Int.emod_emod _ _)

/-- Block-major specification matching `Light.Filter2.cntOf` in the
verified APSP submission. The addresses are the flattened triangle matrices. -/
def blockMajorModularCount (n blockSize modulus : ℕ)
    (ab bc ac : List ℤ) (index : ℕ) : ℕ :=
  let block := index / (n*n)
  let pair := index % (n*n)
  ((Finset.range n).filter fun k =>
    block*blockSize ≤ k ∧ k < (block+1)*blockSize ∧ k < n ∧
      (modulus : ℤ) ∣ ab.getD pair 0 + bc.getD (pair % n*n+k) 0 +
        ac.getD (pair / n*n+k) 0).card

/-- A middle vertex has a unique block, including in the truncated final
block. The constructed incidence lies inside the oracle payload. -/
theorem blockMajorWitnessIndex (n blockSize pair k : ℕ)
    (hs : 0 < blockSize) (hp : pair < n*n) (hk : k < n) :
    let index := pair + (k/blockSize)*(n*n)
    index < (n + blockSize - 1) / blockSize * (n*n) ∧
      index % (n*n) = pair ∧
      index / (n*n) * blockSize ≤ k ∧
      k < (index / (n*n)+1)*blockSize := by
  dsimp only
  have hn2 : 0 < n*n := by omega
  have hlo := Nat.div_mul_le_self k blockSize
  have hhi : k < (k/blockSize+1)*blockSize := (Nat.div_lt_iff_lt_mul hs).1 (Nat.lt_succ_self _)
  have hblocks : k/blockSize+1 ≤ (n+blockSize-1)/blockSize := by
    apply (Nat.le_div_iff_mul_le hs).2
    rw [Nat.add_mul, Nat.one_mul]
    omega
  have hid : (pair + (k/blockSize)*(n*n))/(n*n) = k/blockSize := by
    rw [Nat.add_mul_div_right _ _ hn2, Nat.div_eq_of_lt hp, zero_add]
  refine ⟨?_, by rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hp], ?_, ?_⟩
  · calc
      _ < n*n + (k/blockSize)*(n*n) := Nat.add_lt_add_right hp _
      _ = (k/blockSize+1)*(n*n) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ hblocks
  · rwa [hid]
  · rwa [hid]

/-- Existential zero-gap witnesses in the block-major array are exactly
the witnesses for the original pair's triangle test. -/
theorem blockMajorZeroWitness_iff (n blockSize pair : ℕ) (hs : 0 < blockSize)
    (hp : pair < n*n) (ab bc ac : List ℤ) :
    (∃ index < (n+blockSize-1)/blockSize*(n*n), index % (n*n) = pair ∧
      ∃ k ∈ (Finset.range n).filter
        (fun k => index/(n*n)*blockSize ≤ k ∧ k < (index/(n*n)+1)*blockSize),
      ab.getD (index % (n*n)) 0 + bc.getD (index % (n*n) % n*n+k) 0 +
        ac.getD (index % (n*n) / n*n+k) 0 = 0) ↔
    ∃ k < n, ab.getD pair 0 + bc.getD (pair%n*n+k) 0 +
      ac.getD (pair/n*n+k) 0 = 0 := by
  constructor
  · rintro ⟨index, _, hpair, k, hk, hz⟩
    exact ⟨k, Finset.mem_range.mp (Finset.mem_filter.mp hk).1, by simpa only [hpair] using hz⟩
  · rintro ⟨k, hk, hz⟩
    obtain ⟨hi, hpair, hlo, hhi⟩ := blockMajorWitnessIndex n blockSize pair k hs hp hk
    exact ⟨_, hi, hpair, k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk,hlo,hhi⟩,
      by simpa only [hpair] using hz⟩

/-- A count fits within both the input vertex bound and the block size,
including when the last block is shorter than the others. -/
theorem blockMajorModularCount_bounds (n blockSize modulus : ℕ)
    (ab bc ac : List ℤ) (index : ℕ) :
    blockMajorModularCount n blockSize modulus ab bc ac index ≤ n ∧
      blockMajorModularCount n blockSize modulus ab bc ac index ≤ blockSize := by
  let block := index / (n*n)
  let pair := index % (n*n)
  let hits := (Finset.range n).filter fun k =>
    block*blockSize ≤ k ∧ k < (block+1)*blockSize ∧ k < n ∧
      (modulus : ℤ) ∣ ab.getD pair 0 + bc.getD (pair % n*n+k) 0 +
        ac.getD (pair / n*n+k) 0
  change hits.card ≤ n ∧ hits.card ≤ blockSize
  constructor
  · exact (Finset.card_filter_le _ _).trans_eq (Finset.card_range n)
  · have h : hits ⊆ Finset.Ico (block*blockSize) ((block+1)*blockSize) := by
      intro k hk
      have hk' := (Finset.mem_filter.mp hk).2
      exact Finset.mem_Ico.mpr ⟨hk'.1, hk'.2.1⟩
    calc
      hits.card ≤ (Finset.Ico (block*blockSize) ((block+1)*blockSize)).card :=
        Finset.card_le_card h
      _ = blockSize := by simp [Nat.card_Ico, Nat.add_mul]

/-- One full-fold selected entry implements the block-major count, including
the truncated last block and signed triangle weights. -/
theorem fullFold_blockMajorCount (n blockSize modulus : ℕ) [NeZero modulus]
    (ab bc ac : List ℤ) (index : ℕ) (left right : ℤ)
    (digits : (left + right : ZMod modulus) = (ab.getD (index % (n*n)) 0 : ℤ)) :
    let block := index / (n*n)
    let pair := index % (n*n)
    (∑ k ∈ (Finset.range n).filter (fun k => block*blockSize ≤ k ∧ k < (block+1)*blockSize),
      ∑ x : ZMod modulus,
        (if x = (bc.getD (pair % n*n+k) 0 : ℤ) + (left : ZMod modulus) then (1 : ℕ) else 0) *
        (if x = -(ac.getD (pair / n*n+k) 0 : ZMod modulus) - (right : ZMod modulus) then 1 else 0)) =
      blockMajorModularCount n blockSize modulus ab bc ac index := by
  classical
  dsimp only
  let pair := index % (n*n)
  let block := index / (n*n)
  let inside (k : ℕ) := block*blockSize ≤ k ∧ k < (block+1)*blockSize
  let a (k : ℕ) := bc.getD (pair % n*n+k) 0
  let b (k : ℕ) := ac.getD (pair / n*n+k) 0
  let t := -(ab.getD pair 0)
  have hd : (left + right : ZMod modulus) = (-t : ℤ) := by simpa [t, pair] using digits
  change (∑ k ∈ (Finset.range n).filter inside, ∑ x : ZMod modulus,
      (if x = (a k : ℤ) + (left : ZMod modulus) then (1 : ℕ) else 0) *
      (if x = -(b k : ZMod modulus) - (right : ZMod modulus) then 1 else 0)) = _
  simp_rw [folded_middle_selector, folded_agreement modulus _ _ t left right hd]
  rw [← Finset.card_filter]
  congr 1
  ext k
  simp only [Finset.mem_filter, Finset.mem_range]
  dsimp [inside, block, a, b, t, pair]
  rw [show bc.getD (index % (n*n) % n*n+k) 0 + ac.getD (index % (n*n) / n*n+k) 0 -
      -ab.getD (index % (n*n)) 0 =
      ab.getD (index % (n*n)) 0 + bc.getD (index % (n*n) % n*n+k) 0 +
        ac.getD (index % (n*n) / n*n+k) 0 by ring]
  tauto

/-- Derive the folded selector offsets from the signed entry of the AB
matrix at the pair address of a block-major request. -/
theorem blockMajor_requestDigits (n modulus : ℕ) [NeZero modulus]
    (ab : List ℤ) (index : ℕ) (width height : ℤ)
    (hw : 0 < width) (harea : (modulus : ℤ) ≤ height * width) :
    let residue := ab.getD (index % (n*n)) 0 % (modulus : ℤ)
    let row := residue % width
    let col := residue / width
    (0 ≤ row ∧ row < width) ∧ (0 ≤ col ∧ col < height) ∧
      (row : ZMod modulus) + (width * col : ℤ) = (ab.getD (index % (n*n)) 0 : ℤ) := by
  simpa using fullFold_digits modulus (-(ab.getD (index % (n*n)) 0)) width height hw harea

/-- Read the prescribed selector entries in the caller's block-major order.
The callback takes a block, a pair, and the two selector coordinates. -/
def readBlockMajorFoldedCounts (n blockSize modulus : ℕ)
    (ab : List ℤ) (width : ℤ) (read : ℕ → ℕ → ℤ → ℤ → ℤ) : List ℤ :=
  (List.range ((n + blockSize - 1) / blockSize * (n*n))).map fun index =>
    let pair := index % (n*n)
    let residue := ab.getD pair 0 % (modulus : ℤ)
    read (index / (n*n)) pair (residue % width) (residue / width)

theorem readBlockMajorFoldedCounts_length (n blockSize modulus : ℕ)
    (ab : List ℤ) (width : ℤ) (read : ℕ → ℕ → ℤ → ℤ → ℤ) :
    (readBlockMajorFoldedCounts n blockSize modulus ab width read).length =
      (n + blockSize - 1) / blockSize * (n*n) := by
  simp [readBlockMajorFoldedCounts]

/-- A selected-entry evaluator on the padded rectangle returns the complete
modular-count payload with the exact layout used by the filtering host. -/
theorem readBlockMajorFoldedCounts_correct (n blockSize modulus : ℕ) [NeZero modulus]
    (ab bc ac : List ℤ) (width height : ℤ)
    (hw : 0 < width) (harea : (modulus : ℤ) ≤ height * width)
    (read : ℕ → ℕ → ℤ → ℤ → ℤ)
    (hread : ∀ block pair row col,
      0 ≤ row → row < width → 0 ≤ col → col < height →
      read block pair row col =
        ↑(∑ k ∈ (Finset.range n).filter (fun k => block*blockSize ≤ k ∧ k < (block+1)*blockSize),
          ∑ x : ZMod modulus,
            (if x = (bc.getD (pair % n*n+k) 0 : ℤ) + (row : ZMod modulus) then (1 : ℕ) else 0) *
            (if x = -(ac.getD (pair / n*n+k) 0 : ZMod modulus) -
              (width * col : ℤ) then 1 else 0))) :
    readBlockMajorFoldedCounts n blockSize modulus ab width read =
      (List.range ((n + blockSize - 1) / blockSize * (n*n))).map
        (fun index => (blockMajorModularCount n blockSize modulus ab bc ac index : ℤ)) := by
  unfold readBlockMajorFoldedCounts
  apply List.map_congr_left
  intro index _
  obtain ⟨⟨hr0, hr⟩, ⟨hc0, hc⟩, hd⟩ :=
    blockMajor_requestDigits n modulus ab index width height hw harea
  dsimp only
  rw [hread _ _ _ _ hr0 hr hc0 hc]
  exact congrArg (fun value : ℕ => (value : ℤ))
    (fullFold_blockMajorCount n blockSize modulus ab bc ac index _ _ hd)

/-- The low and high selectors return signed numerators in the same
Walsh normalization. Decode after adding the two numerators. -/
def normalizeFoldedSelectors (depth : ℕ)
    (low high : ℕ → ℕ → ℤ → ℤ → ℤ) (block pair : ℕ) (row col : ℤ) : ℤ :=
  (low block pair row col + high block pair row col) / (4 : ℤ)^depth

theorem normalizeFoldedSelectors_exact (depth : ℕ)
    (low high : ℕ → ℕ → ℤ → ℤ → ℤ) (block pair : ℕ) (row col value : ℤ)
    (scaled : low block pair row col + high block pair row col = (4 : ℤ)^depth * value) :
    normalizeFoldedSelectors depth low high block pair row col = value := by
  unfold normalizeFoldedSelectors
  rw [scaled, mul_comm]
  exact Int.mul_ediv_cancel _ (by positivity : (0 : ℤ) < (4 : ℤ)^depth).ne'

/-- A common signed normalization of low and high entries suffices for
the exact block-major payload, including the case of cancellation. -/
theorem readBlockMajorFoldedSelectors_correct (n blockSize modulus depth : ℕ) [NeZero modulus]
    (ab bc ac : List ℤ) (width height : ℤ)
    (hw : 0 < width) (harea : (modulus : ℤ) ≤ height * width)
    (low high : ℕ → ℕ → ℤ → ℤ → ℤ)
    (scaled : ∀ block pair row col,
      0 ≤ row → row < width → 0 ≤ col → col < height →
      low block pair row col + high block pair row col =
        (4 : ℤ)^depth *
        ↑(∑ k ∈ (Finset.range n).filter (fun k => block*blockSize ≤ k ∧ k < (block+1)*blockSize),
          ∑ x : ZMod modulus,
            (if x = (bc.getD (pair % n*n+k) 0 : ℤ) + (row : ZMod modulus) then (1 : ℕ) else 0) *
            (if x = -(ac.getD (pair / n*n+k) 0 : ZMod modulus) -
              (width * col : ℤ) then 1 else 0))) :
    readBlockMajorFoldedCounts n blockSize modulus ab width
      (normalizeFoldedSelectors depth low high) =
      (List.range ((n + blockSize - 1) / blockSize * (n*n))).map
        (fun index => (blockMajorModularCount n blockSize modulus ab bc ac index : ℤ)) := by
  apply readBlockMajorFoldedCounts_correct n blockSize modulus ab bc ac width height hw harea
  intro block pair row col hr0 hr hc0 hc
  exact normalizeFoldedSelectors_exact depth low high block pair row col _
    (scaled block pair row col hr0 hr hc0 hc)

/-- Materialize a natural-count payload by reading only the requested
entries of the signed selectors. The zero-modulus branch keeps the
reference interface total. Scheduled prime products are positive. -/
def foldedSelectorPayload (n blockSize modulus depth : ℕ) (ab bc ac : List ℤ)
    (width : ℤ) (low high : ℕ → ℕ → ℤ → ℤ → ℤ) : Array ℕ :=
  if modulus = 0 then
    (Array.range ((n+blockSize-1)/blockSize*(n*n))).map
      (blockMajorModularCount n blockSize modulus ab bc ac)
  else
    (readBlockMajorFoldedCounts n blockSize modulus ab width
      (normalizeFoldedSelectors depth low high)).toArray.map Int.toNat

/-- The fast selector need only establish the normalization identity at
the actual in-bounds requests. Its signed result converts to the host's
natural count without truncation. -/
theorem foldedSelectorPayload_get (n blockSize modulus depth : ℕ) (ab bc ac : List ℤ)
    (width : ℤ) (low high : ℕ → ℕ → ℤ → ℤ → ℤ) (index : ℕ)
    (hi : index < (n+blockSize-1)/blockSize*(n*n))
    (scaled : modulus ≠ 0 →
      let pair := index % (n*n)
      let residue := ab.getD pair 0 % (modulus : ℤ)
      let row := residue % width
      let col := residue / width
      low (index/(n*n)) pair row col + high (index/(n*n)) pair row col =
        (4 : ℤ)^depth * (blockMajorModularCount n blockSize modulus ab bc ac index : ℤ)) :
    (foldedSelectorPayload n blockSize modulus depth ab bc ac width low high)[index]?.getD 0 =
      blockMajorModularCount n blockSize modulus ab bc ac index := by
  by_cases hz : modulus = 0
  · simp [foldedSelectorPayload, hz, hi]
  · simp only [foldedSelectorPayload, if_neg hz, Array.getElem?_map, List.getElem?_toArray,
      readBlockMajorFoldedCounts, List.getElem?_map, List.getElem?_range hi, Option.map_some,
      Option.getD_some]
    rw [normalizeFoldedSelectors_exact depth low high _ _ _ _
      (blockMajorModularCount n blockSize modulus ab bc ac index : ℤ) (scaled hz)]
    exact Int.toNat_natCast _

/-- Reading coefficient `target` of the cyclic product of two unit monomials
tests whether the two exponents add to `target`. -/
theorem cyclic_monomial_coefficient (q : ℕ) [NeZero q] (a b target : ZMod q) :
    (∑ u : ZMod q, (if u = a then (1 : ℕ) else 0) *
      (if target-u = b then 1 else 0)) = if a+b = target then 1 else 0 := by
  have he : target-a = b ↔ a+b = target := by
    constructor <;> intro h <;> linear_combination -h
  calc
    _ = ∑ u : ZMod q, if u = a then (if target-u = b then (1 : ℕ) else 0) else 0 := by
      apply Finset.sum_congr rfl
      intro u _
      by_cases hu : u = a <;> simp [hu]
    _ = _ := by simp [he]

/-- The selected coefficient of a folded/cyclic product counts precisely the
witnesses modulo the product of the two coprime factors. -/
theorem cyclicFold_count {K : Type*} (block : Finset K)
    (d q : ℕ) [NeZero d] [NeZero q] (coprime : Nat.Coprime d q)
    (A B : K → ℤ) (T left right : ℤ)
    (digits : (left + right : ZMod d) = (-T : ℤ)) :
    (∑ k ∈ block, ∑ s : ZMod d,
      ((if s = (A k : ZMod d) + (left : ZMod d) then (1 : ℕ) else 0) *
       (if s = -(B k : ZMod d) - (right : ZMod d) then 1 else 0)) *
      (∑ u : ZMod q, (if u = (A k : ZMod q) then (1 : ℕ) else 0) *
        (if (T : ZMod q)-u = (B k : ZMod q) then 1 else 0))) =
      ∑ k ∈ block, if ((d*q : ℕ) : ℤ) ∣ A k+B k-T then 1 else 0 := by
  apply Finset.sum_congr rfl
  intro k _
  rw [← Finset.sum_mul, folded_middle_selector, cyclic_monomial_coefficient]
  have hd := folded_agreement d (A k) (B k) T left right digits
  have hq : (A k : ZMod q) + (B k : ZMod q) = (T : ZMod q) ↔
      (q : ℤ) ∣ A k + B k - T := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    exact sub_eq_zero.symm
  have hsplit : ((d*q : ℕ) : ℤ) ∣ A k+B k-T ↔
      (d : ℤ) ∣ A k+B k-T ∧ (q : ℤ) ∣ A k+B k-T := by
    push_cast
    constructor
    · intro h
      exact ⟨(dvd_mul_right _ _).trans h, (dvd_mul_left _ _).trans h⟩
    · rintro ⟨h₁,h₂⟩
      exact (Nat.isCoprime_iff_coprime.mpr coprime).mul_dvd h₁ h₂
  simp only [hd, hq, hsplit]
  by_cases h₁ : (d : ℤ) ∣ A k+B k-T <;> by_cases h₂ : (q : ℤ) ∣ A k+B k-T <;> simp [h₁,h₂]

/-- Walsh characters as products of coordinate signs. -/
def binaryWalsh {R : Type*} [CommRing R] {n : ℕ} (x p : Fin n → Bool) : R :=
  ∏ i, if x i && p i then -1 else 1

theorem binaryWalsh_intCast {R : Type*} [CommRing R] {n : ℕ}
    (x p : Fin n → Bool) :
    ((binaryWalsh x p : ℤ) : R) = binaryWalsh x p := by
  simp [binaryWalsh, Int.cast_prod, apply_ite]

theorem binaryWalsh_orthogonality {R : Type*} [CommRing R] {n : ℕ}
    (a b : Fin n → Bool) :
    (∑ p : Fin n → Bool, binaryWalsh a p * (binaryWalsh b p : R)) =
      if a = b then (2 : R)^n else 0 := by
  classical
  let localSign (x p : Bool) : R := if x && p then -1 else 1
  have hlocal (x y : Bool) :
      ∑ p : Bool, localSign x p * localSign y p = if x = y then 2 else 0 := by
    cases x <;> cases y <;> simp [localSign]; ring
  calc
    _ = ∑ p : Fin n → Bool, ∏ i, localSign (a i) (p i) * localSign (b i) (p i) := by
      simp only [binaryWalsh, localSign, Finset.prod_mul_distrib]
    _ = ∏ i, ∑ p : Bool, localSign (a i) p * localSign (b i) p :=
      (Fintype.prod_sum (fun (i : Fin n) (p : Bool) => localSign (a i) p * localSign (b i) p)).symm
    _ = _ := by
      simp only [hlocal]
      by_cases h : a = b
      · subst b
        simp
      · have hex : ∃ i, a i ≠ b i := by
          by_contra! he
          exact h (funext he)
        obtain ⟨i, hi⟩ := hex
        rw [if_neg h]
        exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

/-- Inverting the Walsh transform contributes a factor of (2^n), without
needing to divide in the coefficient ring. -/
theorem binaryWalsh_inversion {R : Type*} [CommRing R] {n : ℕ}
    (f : (Fin n → Bool) → R) (a : Fin n → Bool) :
    (∑ p : Fin n → Bool, binaryWalsh a p * ∑ b : Fin n → Bool, binaryWalsh b p * f b) =
      (2 : R)^n * f a := by
  classical
  simp only [Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, binaryWalsh_orthogonality]
  simp [ite_mul]

/-- The normal forms, indexed by the private label or two ordinary bits.
The raw coordinates are ordered as (x_1,x_2,p_1,p_2). -/
def alignedNormalForm {R : Type*} [Ring R] (label : Option (Bool × Bool)) (x : Fin 4 → R) : R :=
  match label with
  | none => -x 0 - x 1 + x 2
  | some (false, false) => x 0 + x 3
  | some (false, true) => x 0
  | some (true, false) => x 1 - x 3
  | some (true, true) => x 1

/-- The opposite forms, on raw coordinates (s_o,v_o,w_o). -/
def alignedOppositeForm {R : Type*} [Ring R] (label : Option (Bool × Bool)) (y : Fin 3 → R) : R :=
  match label with
  | none => 2*y 0
  | some (false, false) => y 0 + y 1
  | some (false, true) => y 0 - y 1
  | some (true, false) => y 0 + y 1 - y 2
  | some (true, true) => y 0 - y 1 + y 2

def alignedInnerKernel {R : Type*} [Ring R] (x : Fin 4 → R) (y : Fin 3 → R) : R :=
  2*x 2*y 0 + x 3*y 2

theorem alignedFiveTerm {R : Type*} [CommRing R] (x : Fin 4 → R) (y : Fin 3 → R) :
    (∑ label : Option (Bool × Bool), alignedNormalForm label x * alignedOppositeForm label y) =
      alignedInnerKernel x y := by
  rw [Fintype.sum_option, Fintype.sum_prod_type]
  simp [alignedNormalForm, alignedOppositeForm, alignedInnerKernel]
  ring

/-- Expanding all inner levels with the five aligned forms preserves the tensor kernel. -/
theorem alignedFiveTerm_tensor {R I : Type*} [CommRing R] [Fintype I] [DecidableEq I]
    (x : I → Fin 4 → R) (y : I → Fin 3 → R) :
    (∑ labels : I → Option (Bool × Bool),
      ∏ i, alignedNormalForm (labels i) (x i) * alignedOppositeForm (labels i) (y i)) =
      ∏ i, alignedInnerKernel (x i) (y i) := by
  rw [← Fintype.prod_sum (fun i label => alignedNormalForm label (x i) * alignedOppositeForm label (y i))]
  simp only [alignedFiveTerm]

/-- Equal run indices rule out extra opposite rare letters on both sides. -/
theorem alignedRun_no_extraRare (normalL normalR outsideL outsideR : ℕ)
    (h : (normalR : ℤ) + outsideL - normalL = (normalR : ℤ) - normalL - outsideR) :
    outsideL = 0 ∧ outsideR = 0 := by
  omega

/-- Coefficient of a raw normal/opposite letter pair in the inner kernel. -/
def alignedInnerCoefficient (a : Fin 4) (b : Fin 3) : ℤ :=
  alignedInnerKernel (fun i => if i = a then 1 else 0) (fun j => if j = b then 1 else 0)

theorem alignedInnerCoefficient_ne_zero (a : Fin 4) (b : Fin 3) :
    alignedInnerCoefficient a b ≠ 0 ↔ (a = 2 ∧ b = 0) ∨ (a = 3 ∧ b = 2) := by
  fin_cases a <;> fin_cases b <;> decide

def alignedNormalPrivate {I : Type*} [Fintype I] (normal : I → Fin 4) : Finset I :=
  Finset.univ.filter fun i => normal i = 2 ∨ normal i = 3

def alignedNormalRare {I : Type*} [Fintype I] (normal : I → Fin 4) : Finset I :=
  Finset.univ.filter fun i => normal i = 3

def alignedOppositeRare {I : Type*} [Fintype I] (opposite : I → Fin 3) : Finset I :=
  Finset.univ.filter fun i => opposite i = 2

/-- On a surviving half-word, the inner positions are exactly the private
normal positions, and their opposite rare letters match the normal rare sites. -/
theorem alignedHalf_support {I : Type*} [Fintype I] [DecidableEq I] (inner : Finset I)
    (normal : I → Fin 4) (opposite : I → Fin 3)
    (hcard : (alignedNormalPrivate normal).card = inner.card)
    (hnz : ∀ i ∈ inner, alignedInnerCoefficient (normal i) (opposite i) ≠ 0) :
    alignedNormalPrivate normal = inner ∧
      inner ∩ alignedOppositeRare opposite = alignedNormalRare normal := by
  have hsub : inner ⊆ alignedNormalPrivate normal := by
    intro i hi
    rcases (alignedInnerCoefficient_ne_zero _ _).mp (hnz i hi) with h | h
    · simp [alignedNormalPrivate, h.1]
    · simp [alignedNormalPrivate, h.1]
  have heq := (Finset.eq_of_subset_of_card_le hsub hcard.le).symm
  refine ⟨heq, ?_⟩
  ext i
  simp only [Finset.mem_inter, alignedOppositeRare, alignedNormalRare, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hi, hw⟩
    rcases (alignedInnerCoefficient_ne_zero _ _).mp (hnz i hi) with h | h
    · exact (by omega : False).elim
    · exact h.1
  · intro hr
    have hi : i ∈ inner := by rw [← heq]; simp [alignedNormalPrivate, hr]
    refine ⟨hi, ?_⟩
    rcases (alignedInnerCoefficient_ne_zero _ _).mp (hnz i hi) with h | h
    · exact (by omega : False).elim
    · exact h.2

/-- A term supported by both inner kernels and one common run has opposite
rare supports exactly equal to the matching normal rare supports. -/
theorem alignedWordPair_support {I : Type*} [Fintype I] [DecidableEq I]
    (innerL innerR : Finset I) (normalL normalR : I → Fin 4) (oppositeL oppositeR : I → Fin 3)
    (hsizeL : (alignedNormalPrivate normalL).card = innerL.card)
    (hsizeR : (alignedNormalPrivate normalR).card = innerR.card)
    (hnzL : ∀ i ∈ innerL, alignedInnerCoefficient (normalL i) (oppositeR i) ≠ 0)
    (hnzR : ∀ i ∈ innerR, alignedInnerCoefficient (normalR i) (oppositeL i) ≠ 0)
    (hrun : ((alignedOppositeRare oppositeL).card : ℤ) - (alignedNormalRare normalL).card =
      ((alignedNormalRare normalR).card : ℤ) - (alignedOppositeRare oppositeR).card) :
    alignedNormalPrivate normalL = innerL ∧ alignedNormalPrivate normalR = innerR ∧
      alignedOppositeRare oppositeL = alignedNormalRare normalR ∧
      alignedOppositeRare oppositeR = alignedNormalRare normalL := by
  obtain ⟨hpL, hmatchL⟩ := alignedHalf_support innerL normalL oppositeR hsizeL hnzL
  obtain ⟨hpR, hmatchR⟩ := alignedHalf_support innerR normalR oppositeL hsizeR hnzR
  have hcL := Finset.card_sdiff_add_card_inter (alignedOppositeRare oppositeL) innerR
  have hcR := Finset.card_sdiff_add_card_inter (alignedOppositeRare oppositeR) innerL
  rw [Finset.inter_comm, hmatchR] at hcL
  rw [Finset.inter_comm, hmatchL] at hcR
  obtain ⟨hzL, hzR⟩ := alignedRun_no_extraRare (alignedNormalRare normalL).card
    (alignedNormalRare normalR).card ((alignedOppositeRare oppositeL) \ innerR).card
    ((alignedOppositeRare oppositeR) \ innerL).card (by omega)
  refine ⟨hpL, hpR, ?_, ?_⟩
  · rw [← hmatchR]
    exact (Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [hmatchR]; omega)).symm
  · rw [← hmatchL]
    exact (Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [hmatchL]; omega)).symm

/-- Reconstruct the two half-words from the free inner rare bits, the
free outer frequency bits, and the fixed outer normal bits. -/
def alignedHalfWords {M k : ℕ} (normalBits : Fin k → Bool)
    (bits : (Fin M → Bool) × (Fin k → Bool)) :
    (Fin M ⊕ Fin k → Fin 4) × (Fin M ⊕ Fin k → Fin 3) :=
  (Sum.elim (fun i => if bits.1 i then 3 else 2) (fun j => if normalBits j then 1 else 0),
   Sum.elim (fun i => if bits.1 i then 2 else 0) (fun j => if bits.2 j then 1 else 0))

def alignedHalfWordSupported {M k : ℕ} (normalBits : Fin k → Bool)
    (words : (Fin M ⊕ Fin k → Fin 4) × (Fin M ⊕ Fin k → Fin 3)) : Prop :=
  (∀ i, alignedInnerCoefficient (words.1 (.inl i)) (words.2 (.inl i)) ≠ 0) ∧
  (∀ j, words.1 (.inr j) = if normalBits j then 1 else 0) ∧
  (∀ j, words.2 (.inr j) = 0 ∨ words.2 (.inr j) = 1)

/-- The surviving raw half-words have exactly the two independent bit indices
used by the contraction after the run constraint. -/
def alignedHalfWordEquiv {M k : ℕ} (normalBits : Fin k → Bool) :
    ((Fin M → Bool) × (Fin k → Bool)) ≃
      {words // alignedHalfWordSupported (M := M) normalBits words} where
  toFun bits := ⟨alignedHalfWords normalBits bits, by
    refine ⟨?_ , fun _ => rfl, ?_⟩
    · intro i
      rw [alignedInnerCoefficient_ne_zero]
      cases bits.1 i <;> simp [alignedHalfWords, *]
    · intro j
      cases bits.2 j <;> simp [alignedHalfWords, *]⟩
  invFun words := (fun i => decide (words.val.1 (.inl i) = 3),
    fun j => decide (words.val.2 (.inr j) = 1))
  left_inv bits := by
    apply Prod.ext <;> funext i
    · cases hb : bits.1 i <;> simp [alignedHalfWords, hb]
    · cases hb : bits.2 i <;> simp [alignedHalfWords, hb]
  right_inv words := by
    apply Subtype.ext
    apply Prod.ext <;> funext i <;> cases i with
    | inl i =>
      rcases (alignedInnerCoefficient_ne_zero _ _).mp (words.property.1 i) with h | h <;>
        simp [alignedHalfWords, h.1, h.2]
    | inr j => first
      | exact (words.property.2.1 j).symm
      | rcases words.property.2.2 j with h | h <;> simp [alignedHalfWords, h]

def alignedOuterCoefficient (label : Bool × Bool) (a : Fin 4) (b : Fin 3) : ℤ :=
  alignedNormalForm (some label) (fun i => if i = a then 1 else 0) *
    alignedOppositeForm (some label) (fun j => if j = b then 1 else 0)

theorem alignedOuterCoefficient_normal (i j : Bool) (a : Fin 4) (b : Fin 3) :
    a ≠ 2 → a ≠ 3 → alignedOuterCoefficient (i,j) a b ≠ 0 →
      a = if i then 1 else 0 := by
  cases i <;> cases j <;> fin_cases a <;> fin_cases b <;> decide

private def alignedInnerSites (M k : ℕ) : Finset (Fin M ⊕ Fin k) :=
  (Finset.univ : Finset (Fin M)).map ⟨Sum.inl, Sum.inl_injective⟩

theorem alignedWordPair_supported {M k : ℕ} (normalBitsL normalBitsR signsL signsR : Fin k → Bool)
    (normalL normalR : Fin M ⊕ Fin k → Fin 4) (oppositeL oppositeR : Fin M ⊕ Fin k → Fin 3)
    (hsizeL : (alignedNormalPrivate normalL).card = M)
    (hsizeR : (alignedNormalPrivate normalR).card = M)
    (hinL : ∀ i, alignedInnerCoefficient (normalL (.inl i)) (oppositeR (.inl i)) ≠ 0)
    (hinR : ∀ i, alignedInnerCoefficient (normalR (.inl i)) (oppositeL (.inl i)) ≠ 0)
    (houtL : ∀ j, alignedOuterCoefficient (normalBitsL j, signsL j)
      (normalL (.inr j)) (oppositeR (.inr j)) ≠ 0)
    (houtR : ∀ j, alignedOuterCoefficient (normalBitsR j, signsR j)
      (normalR (.inr j)) (oppositeL (.inr j)) ≠ 0)
    (hrun : ((alignedOppositeRare oppositeL).card : ℤ) - (alignedNormalRare normalL).card =
      ((alignedNormalRare normalR).card : ℤ) - (alignedOppositeRare oppositeR).card) :
    alignedHalfWordSupported normalBitsL (normalL, oppositeR) ∧
      alignedHalfWordSupported normalBitsR (normalR, oppositeL) := by
  let inner := alignedInnerSites M k
  have hcard : inner.card = M := by simp [inner, alignedInnerSites]
  have liftInner (u : Fin M ⊕ Fin k → Fin 4) (v : Fin M ⊕ Fin k → Fin 3)
      (h : ∀ i, alignedInnerCoefficient (u (.inl i)) (v (.inl i)) ≠ 0) :
      ∀ i ∈ inner, alignedInnerCoefficient (u i) (v i) ≠ 0 := by
    intro i hi
    cases i with
    | inl i => exact h i
    | inr j => simp [inner, alignedInnerSites] at hi
  obtain ⟨hPL, hPR, hWL, hWR⟩ := alignedWordPair_support inner inner
    normalL normalR oppositeL oppositeR (hsizeL.trans hcard.symm) (hsizeR.trans hcard.symm)
    (liftInner _ _ hinL) (liftInner _ _ hinR) hrun
  have finish (bits signs : Fin k → Bool) (u : Fin M ⊕ Fin k → Fin 4)
      (v : Fin M ⊕ Fin k → Fin 3) (hp : alignedNormalPrivate u = inner)
      (hw : alignedOppositeRare v = alignedNormalRare u)
      (hi : ∀ i, alignedInnerCoefficient (u (.inl i)) (v (.inl i)) ≠ 0)
      (ho : ∀ j, alignedOuterCoefficient (bits j, signs j) (u (.inr j)) (v (.inr j)) ≠ 0) :
      alignedHalfWordSupported bits (u,v) := by
    have hnormal (j : Fin k) : ¬(u (.inr j) = 2 ∨ u (.inr j) = 3) := by
      intro h
      have hm : Sum.inr j ∈ alignedNormalPrivate u := by simp [alignedNormalPrivate, h]
      simp [hp, inner, alignedInnerSites] at hm
    refine ⟨hi, fun j => alignedOuterCoefficient_normal (bits j) (signs j) _ _
      (fun h => hnormal j (Or.inl h)) (fun h => hnormal j (Or.inr h)) (ho j), ?_⟩
    intro j
    have hn : v (.inr j) ≠ 2 := by
      intro h
      have hm : Sum.inr j ∈ alignedOppositeRare v := by simp [alignedOppositeRare, h]
      rw [hw] at hm
      exact hnormal j (Or.inr (by simpa [alignedNormalRare] using hm))
    change v (.inr j) = 0 ∨ v (.inr j) = 1
    generalize v (.inr j) = z at hn ⊢
    fin_cases z
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact (hn rfl).elim
  exact ⟨finish _ _ _ _ hPL hWR hinL houtL, finish _ _ _ _ hPR hWL hinR houtR⟩

theorem alignedHalfWords_outerWeight {M k : ℕ} (normalBits signs : Fin k → Bool)
    (bits : (Fin M → Bool) × (Fin k → Bool)) :
    let words := alignedHalfWords normalBits bits
    (∏ i : Fin k, alignedOuterCoefficient (normalBits i, signs i)
      (words.1 (.inr i)) (words.2 (.inr i))) = binaryWalsh signs bits.2 := by
  apply Finset.prod_congr rfl
  intro i _
  dsimp only [alignedHalfWords, Sum.elim_inr]
  cases normalBits i <;> cases signs i <;> cases bits.2 i <;> decide

theorem alignedHalfWords_innerWeight {M k : ℕ} (normalBits : Fin k → Bool)
    (bits : (Fin M → Bool) × (Fin k → Bool)) :
    let words := alignedHalfWords normalBits bits
    (∏ i : Fin M, alignedInnerCoefficient (words.1 (.inl i)) (words.2 (.inl i))) =
      (2 : ℤ)^((Finset.univ.filter fun i => bits.1 i = false).card) := by
  have h (i : Fin M) : alignedInnerCoefficient
      ((alignedHalfWords normalBits bits).1 (.inl i))
      ((alignedHalfWords normalBits bits).2 (.inl i)) = if bits.1 i = false then 2 else 1 := by
    dsimp only [alignedHalfWords, Sum.elim_inl]
    cases bits.1 i <;> decide
  simp only [h, Finset.prod_ite, Finset.prod_const, one_pow, mul_one]

/-- The array multiplier supplies one factor of two at each normal rare site. -/
def alignedHalfWordWeight {M k : ℕ} (normalBits signs : Fin k → Bool)
    (words : (Fin M ⊕ Fin k → Fin 4) × (Fin M ⊕ Fin k → Fin 3)) : ℤ :=
  (2 : ℤ)^((Finset.univ.filter fun i : Fin M => words.1 (.inl i) = 3).card) *
    (∏ i : Fin M, alignedInnerCoefficient (words.1 (.inl i)) (words.2 (.inl i))) *
    (∏ j : Fin k, alignedOuterCoefficient (normalBits j, signs j)
      (words.1 (.inr j)) (words.2 (.inr j)))

theorem alignedHalfWordWeight_reindex {M k : ℕ} (normalBits signs : Fin k → Bool)
    (bits : (Fin M → Bool) × (Fin k → Bool)) :
    alignedHalfWordWeight normalBits signs (alignedHalfWords normalBits bits) =
      (2 : ℤ)^M * binaryWalsh signs bits.2 := by
  have hrare : (Finset.univ.filter fun i : Fin M =>
      (alignedHalfWords normalBits bits).1 (.inl i) = 3) =
      Finset.univ.filter fun i : Fin M => bits.1 i = true := by
    ext i
    cases hb : bits.1 i <;> simp [alignedHalfWords, hb]
  have hcard := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin M)))
    (p := fun i => bits.1 i = true)
  simp only [Bool.not_eq_true, Finset.card_univ, Fintype.card_fin] at hcard
  unfold alignedHalfWordWeight
  rw [hrare, alignedHalfWords_innerWeight, alignedHalfWords_outerWeight, ← pow_add, hcard]

instance alignedHalfWordFintype {M k : ℕ} (normalBits : Fin k → Bool) :
    Fintype {w // alignedHalfWordSupported (M := M) normalBits w} :=
  Fintype.ofEquiv _ (alignedHalfWordEquiv normalBits)

/-- The two-half contraction can be summed over the rare and frequency bits
instead of the supported raw words. -/
theorem alignedSupportedPair_sum {R : Type*} [AddCommMonoid R] {M k : ℕ}
    (normalL normalR : Fin k → Bool)
    (f : {w // alignedHalfWordSupported (M := M) normalL w} →
      {w // alignedHalfWordSupported (M := M) normalR w} → R) :
    (∑ l, ∑ r, f l r) =
      ∑ a : (Fin M → Bool) × (Fin k → Bool),
        ∑ b : (Fin M → Bool) × (Fin k → Bool),
          f (alignedHalfWordEquiv normalL a) (alignedHalfWordEquiv normalR b) := by
  classical
  symm
  apply Fintype.sum_equiv (alignedHalfWordEquiv normalL)
  intro a
  exact Fintype.sum_equiv (alignedHalfWordEquiv normalR) _ _ (fun _ => rfl)

abbrev AlignedRawHalf (M k : ℕ) :=
  (Fin M ⊕ Fin k → Fin 4) × (Fin M ⊕ Fin k → Fin 3)

/-- The two raw halves are written in kernel order: the opposite word
paired with the left normal word comes from the right operand. -/
def alignedRawPairAllowed {M k : ℕ} (l r : AlignedRawHalf M k) : Prop :=
  (alignedNormalPrivate l.1).card = M ∧ (alignedNormalPrivate r.1).card = M ∧
    ((alignedOppositeRare r.2).card : ℤ) - (alignedNormalRare l.1).card =
      ((alignedNormalRare r.1).card : ℤ) - (alignedOppositeRare l.2).card

instance alignedRawPairAllowedDecidable {M k : ℕ} (l r : AlignedRawHalf M k) :
    Decidable (alignedRawPairAllowed l r) := by
  unfold alignedRawPairAllowed
  infer_instance

def alignedRawPairTerm {R : Type*} [CommRing R] {M k : ℕ} (normalL normalR signsL signsR : Fin k → Bool)
    (payload : AlignedRawHalf M k → AlignedRawHalf M k → R) (l r : AlignedRawHalf M k) : R :=
  if alignedRawPairAllowed l r then
    (↑(alignedHalfWordWeight normalL signsL l * alignedHalfWordWeight normalR signsR r) : R) * payload l r
  else 0

theorem alignedRawPairTerm_supported {R : Type*} [CommRing R] {M k : ℕ} (normalL normalR signsL signsR : Fin k → Bool)
    (payload : AlignedRawHalf M k → AlignedRawHalf M k → R) (l r : AlignedRawHalf M k)
    (h : alignedRawPairTerm normalL normalR signsL signsR payload l r ≠ 0) :
    alignedHalfWordSupported normalL l ∧ alignedHalfWordSupported normalR r := by
  unfold alignedRawPairTerm at h
  split at h
  · rename_i ha
    obtain ⟨hL, hR, hr⟩ := ha
    have hweight : alignedHalfWordWeight normalL signsL l * alignedHalfWordWeight normalR signsR r ≠ 0 := by
      intro hz
      exact h (by rw [hz, Int.cast_zero, zero_mul])
    simp only [alignedHalfWordWeight, mul_ne_zero_iff, Finset.prod_ne_zero_iff] at hweight
    exact alignedWordPair_supported normalL normalR signsL signsR l.1 r.1 r.2 l.2 hL hR
      (fun i => hweight.1.1.2 i (Finset.mem_univ _)) (fun i => hweight.2.1.2 i (Finset.mem_univ _))
      (fun i => hweight.1.2 i (Finset.mem_univ _)) (fun i => hweight.2.2 i (Finset.mem_univ _)) hr
  · exact (h rfl).elim

theorem alignedRawPair_sum_supported {R : Type*} [CommRing R] {M k : ℕ} (normalL normalR signsL signsR : Fin k → Bool)
    (payload : AlignedRawHalf M k → AlignedRawHalf M k → R) :
    (∑ l, ∑ r, alignedRawPairTerm normalL normalR signsL signsR payload l r) =
      ∑ l : {w // alignedHalfWordSupported (M := M) normalL w},
        ∑ r : {w // alignedHalfWordSupported (M := M) normalR w},
          alignedRawPairTerm normalL normalR signsL signsR payload l.val r.val := by
  classical
  let term := alignedRawPairTerm normalL normalR signsL signsR payload
  let L := Finset.univ.filter (alignedHalfWordSupported (M := M) normalL)
  let R := Finset.univ.filter (alignedHalfWordSupported (M := M) normalR)
  calc
    _ = ∑ l ∈ L, ∑ r, term l r := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro l _ hl
      apply Finset.sum_eq_zero
      intro r _
      by_contra h
      exact hl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (alignedRawPairTerm_supported _ _ _ _ _ _ _ h).1⟩)
    _ = ∑ l ∈ L, ∑ r ∈ R, term l r := by
      apply Finset.sum_congr rfl
      intro l _
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro r _ hr
      by_contra h
      exact hr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (alignedRawPairTerm_supported _ _ _ _ _ _ _ h).2⟩)
    _ = _ := by
      rw [Finset.sum_subtype (p := alignedHalfWordSupported normalL) L (by simp [L])]
      apply Finset.sum_congr rfl
      intro l _
      exact Finset.sum_subtype (p := alignedHalfWordSupported normalR) R (by simp [R]) _

theorem alignedRawPair_sum_reindex {R : Type*} [CommRing R] {M k : ℕ} (normalL normalR signsL signsR : Fin k → Bool)
    (payload : AlignedRawHalf M k → AlignedRawHalf M k → R) :
    (∑ l, ∑ r, alignedRawPairTerm normalL normalR signsL signsR payload l r) =
      ∑ a : (Fin M → Bool) × (Fin k → Bool), ∑ b : (Fin M → Bool) × (Fin k → Bool),
        alignedRawPairTerm normalL normalR signsL signsR payload
          (alignedHalfWords normalL a) (alignedHalfWords normalR b) := by
  rw [alignedRawPair_sum_supported]
  exact alignedSupportedPair_sum normalL normalR
    (fun l r => alignedRawPairTerm normalL normalR signsL signsR payload l.val r.val)

private theorem alignedHalfWords_counts {M k : ℕ} (normalBits : Fin k → Bool)
    (bits : (Fin M → Bool) × (Fin k → Bool)) :
    let words := alignedHalfWords normalBits bits
    (alignedNormalPrivate words.1).card = M ∧
      (alignedNormalRare words.1).card = (alignedOppositeRare words.2).card := by
  let words := alignedHalfWords normalBits bits
  have hpriv : alignedNormalPrivate words.1 = alignedInnerSites M k := by
    ext j
    cases j with
    | inl i => cases hb : bits.1 i <;> simp [words, alignedHalfWords, alignedNormalPrivate, alignedInnerSites, hb]
    | inr i => cases hb : normalBits i <;> simp [words, alignedHalfWords, alignedNormalPrivate, alignedInnerSites, hb]
  have hrare : alignedNormalRare words.1 = alignedOppositeRare words.2 := by
    ext j
    cases j with
    | inl i => cases hb : bits.1 i <;> simp [words, alignedHalfWords, alignedNormalRare, alignedOppositeRare, hb]
    | inr i =>
      cases hl : normalBits i <;> cases hr : bits.2 i <;>
        simp [words, alignedHalfWords, alignedNormalRare, alignedOppositeRare, hl, hr]
  exact ⟨(congrArg Finset.card hpriv).trans (by simp [alignedInnerSites]), congrArg Finset.card hrare⟩

theorem alignedHalfWords_pairAllowed {M k : ℕ} (normalL normalR : Fin k → Bool)
    (a b : (Fin M → Bool) × (Fin k → Bool)) :
    alignedRawPairAllowed (alignedHalfWords normalL a) (alignedHalfWords normalR b) := by
  obtain ⟨ha, hra⟩ := alignedHalfWords_counts normalL a
  obtain ⟨hb, hrb⟩ := alignedHalfWords_counts normalR b
  exact ⟨ha, hb, by rw [← hra, ← hrb]⟩

theorem alignedRawPair_sum_weights {R : Type*} [CommRing R] {M k : ℕ} (normalL normalR signsL signsR : Fin k → Bool)
    (payload : AlignedRawHalf M k → AlignedRawHalf M k → R) :
    (∑ l, ∑ r, alignedRawPairTerm normalL normalR signsL signsR payload l r) =
      ∑ a : (Fin M → Bool) × (Fin k → Bool), ∑ b : (Fin M → Bool) × (Fin k → Bool),
        (2 : R)^(2*M) * binaryWalsh signsL a.2 * binaryWalsh signsR b.2 *
          payload (alignedHalfWords normalL a) (alignedHalfWords normalR b) := by
  rw [alignedRawPair_sum_reindex]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  rw [alignedRawPairTerm, if_pos (alignedHalfWords_pairAllowed normalL normalR a b),
    alignedHalfWordWeight_reindex, alignedHalfWordWeight_reindex,
    show 2*M = M+M by omega, pow_add]
  simp only [Int.cast_mul, Int.cast_pow, Int.cast_ofNat, binaryWalsh_intCast]
  ring

def alignedRareBits {M k : ℕ} (w : AlignedRawHalf M k) : Fin M → Bool :=
  fun i => decide (w.1 (.inl i) = 3)

def alignedFrequencyBits {M k : ℕ} (w : AlignedRawHalf M k) : Fin k → Bool :=
  fun j => decide (w.2 (.inr j) = 1)

@[simp] theorem alignedRareBits_halfWords {M k : ℕ} (normal : Fin k → Bool)
    (bits : (Fin M → Bool) × (Fin k → Bool)) :
    alignedRareBits (alignedHalfWords normal bits) = bits.1 := by
  funext i
  cases hb : bits.1 i <;> simp [alignedRareBits, alignedHalfWords, hb]

@[simp] theorem alignedFrequencyBits_halfWords {M k : ℕ} (normal : Fin k → Bool)
    (bits : (Fin M → Bool) × (Fin k → Bool)) :
    alignedFrequencyBits (alignedHalfWords normal bits) = bits.2 := by
  funext i
  cases hb : bits.2 i <;> simp [alignedFrequencyBits, alignedHalfWords, hb]

/-- The array weights and the surviving inner factors multiply to (2^{2M}). -/
theorem alignedInnerWeights {R : Type*} [CommRing R] (M a b : ℕ) (ha : a ≤ M) (hb : b ≤ M) :
    (2 : R)^a * 2^b * 2^(2*M-a-b) = 2^(2*M) := by
  rw [← pow_add, ← pow_add, show a+b+(2*M-a-b) = 2*M by omega]

/-- Walsh inversion is unchanged by enumerating the frequencies through
an invertible coordinate map. -/
theorem binaryWalsh_inversion_reindex {R : Type*} [CommRing R] {n : ℕ}
    (freq : (Fin n → Bool) ≃ (Fin n → Bool))
    (f : (Fin n → Bool) → R) (a : Fin n → Bool) :
    (∑ p : Fin n → Bool, binaryWalsh a (freq p) *
      ∑ b : Fin n → Bool, binaryWalsh b (freq p) * f b) = (2 : R)^n * f a := by
  rw [← binaryWalsh_inversion f a]
  exact Fintype.sum_equiv freq _ _ (fun _ => rfl)

/-- Once the run constraints have identified the surviving terms, the
reindexed double Walsh contraction has the required component normalization. -/
theorem alignedSurvivingContraction {R : Type*} [CommRing R] (M k : ℕ)
    (middle : (Fin M → Bool) × (Fin M → Bool) ≃ (Fin M → Bool) × (Fin M → Bool))
    (freqL freqR : (Fin k → Bool) ≃ (Fin k → Bool))
    (left right : ((Fin M → Bool) × (Fin M → Bool)) → (Fin k → Bool) → R)
    (aL aR : Fin k → Bool) :
    (∑ j : (Fin M → Bool) × (Fin M → Bool),
      (2 : R)^(2*M) *
        (∑ p : Fin k → Bool, binaryWalsh aL (freqL p) *
          ∑ b : Fin k → Bool, binaryWalsh b (freqL p) * left (middle j) b) *
        (∑ p : Fin k → Bool, binaryWalsh aR (freqR p) *
          ∑ b : Fin k → Bool, binaryWalsh b (freqR p) * right (middle j) b)) =
      (4 : R)^(M+k) * ∑ h : (Fin M → Bool) × (Fin M → Bool), left h aL * right h aR := by
  simp only [binaryWalsh_inversion_reindex]
  rw [Finset.mul_sum]
  apply Fintype.sum_equiv middle
  intro j
  have hpow : (4 : R)^(M+k) = 2^(2*M) * 2^k * 2^k := by
    rw [show (4 : R) = 2^2 by norm_num, ← pow_mul, Nat.mul_add, pow_add,
      show 2*k = k+k by omega, pow_add]
    ring
  rw [hpow]
  ring

/-- The raw contraction with the Walsh-transformed operand reads recovers
the component product, given the character identity for the locator signs. -/
theorem alignedRawWalshContraction {R : Type*} [CommRing R] {M k : ℕ} (normalL normalR signsL signsR : Fin k → Bool)
    (middle : (Fin M → Bool) × (Fin M → Bool) ≃ (Fin M → Bool) × (Fin M → Bool))
    (freqL freqR : (Fin k → Bool) ≃ (Fin k → Bool))
    (left right : ((Fin M → Bool) × (Fin M → Bool)) → (Fin k → Bool) → R)
    (aL aR : Fin k → Bool)
    (hL : ∀ p, binaryWalsh signsL p = (binaryWalsh aR (freqR p) : R))
    (hR : ∀ p, binaryWalsh signsR p = (binaryWalsh aL (freqL p) : R)) :
    (∑ l, ∑ r, alignedRawPairTerm normalL normalR signsL signsR (fun l r =>
      let h := middle (alignedRareBits l, alignedRareBits r)
      (∑ b, binaryWalsh b (freqL (alignedFrequencyBits r)) * left h b) *
      (∑ b, binaryWalsh b (freqR (alignedFrequencyBits l)) * right h b)) l r) =
      4^(M+k) * ∑ h : (Fin M → Bool) × (Fin M → Bool), left h aL * right h aR := by
  rw [alignedRawPair_sum_weights, ← alignedSurvivingContraction M k middle freqL freqR left right aL aR]
  simp only [alignedRareBits_halfWords, alignedFrequencyBits_halfWords, hL, hR,
    Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin k → Bool)))
    (t := (Finset.univ : Finset (Fin M → Bool)))]
  apply Finset.sum_congr rfl
  intro j _
  let lf (p : Fin k → Bool) := ∑ b, binaryWalsh b (freqL p) * left (middle (i,j)) b
  let rf (p : Fin k → Bool) := ∑ b, binaryWalsh b (freqR p) * right (middle (i,j)) b
  let sl (p : Fin k → Bool) : R := binaryWalsh aL (freqL p)
  let sr (p : Fin k → Bool) : R := binaryWalsh aR (freqR p)
  change (∑ p, ∑ q, (2 : R)^(2*M) * sr p * sl q * (lf q * rf p)) =
    (2 : R)^(2*M) * (∑ q, sl q * lf q) * ∑ p, sr p * rf p
  rw [Finset.mul_sum Finset.univ (fun p => sr p * rf p) ((2 : R)^(2*M) * ∑ q, sl q * lf q)]
  apply Finset.sum_congr rfl
  intro p _
  rw [Finset.mul_sum Finset.univ (fun q => sl q * lf q) ((2 : R)^(2*M)), Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro q _
  ring

def walshBitEquiv : Bool ≃ ZMod 2 where
  toFun b := if b then 1 else 0
  invFun z := decide (z = 1)
  left_inv b := by cases b <;> decide
  right_inv z := by
    have h : z = 0 ∨ z = 1 := by
      fin_cases z
      · exact Or.inl rfl
      · exact Or.inr rfl
    rcases h with rfl | rfl <;> rfl

def walshVectorEquiv (n : ℕ) : (Fin n → Bool) ≃ (Fin n → ZMod 2) :=
  Equiv.piCongrRight fun _ => walshBitEquiv

def binaryParitySign (z : ZMod 2) : ℤ :=
  if z = 0 then 1 else -1

theorem binaryParitySign_add (x y : ZMod 2) :
    binaryParitySign (x+y) = binaryParitySign x * binaryParitySign y := by
  fin_cases x <;> fin_cases y <;> decide

theorem binaryWalsh_eq_paritySign {n : ℕ} (a p : Fin n → Bool) :
    (binaryWalsh a p : ℤ) = binaryParitySign (walshVectorEquiv n a ⬝ᵥ walshVectorEquiv n p) := by
  have hsign (s : Finset (Fin n)) (f : Fin n → ZMod 2) :
      binaryParitySign (∑ i ∈ s, f i) = ∏ i ∈ s, binaryParitySign (f i) := by
    induction s using Finset.induction_on with
    | empty => simp [binaryParitySign]
    | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.prod_insert hi, binaryParitySign_add, ih]
  rw [dotProduct, hsign]
  apply Finset.prod_congr rfl
  intro i _
  change (if a i && p i then -1 else 1) = binaryParitySign (walshBitEquiv (a i) * walshBitEquiv (p i))
  cases a i <;> cases p i <;> decide

/-- Transposing a locator matrix transfers the matrix from the frequency
argument of a Walsh character to the sign argument. -/
theorem binaryWalsh_transpose {n : ℕ} (A : Matrix (Fin n) (Fin n) (ZMod 2))
    (a p : Fin n → Bool) :
    (binaryWalsh ((walshVectorEquiv n).symm (Aᵀ *ᵥ walshVectorEquiv n a)) p : ℤ) =
      binaryWalsh a ((walshVectorEquiv n).symm (A *ᵥ walshVectorEquiv n p)) := by
  simp only [binaryWalsh_eq_paritySign, Equiv.apply_symm_apply]
  congr 1
  rw [dotProduct_comm, Matrix.dotProduct_transpose_mulVec]

noncomputable def binaryWalshMatrixEquiv {n : ℕ} (A : Matrix (Fin n) (Fin n) (ZMod 2))
    (h : IsUnit A) : (Fin n → Bool) ≃ (Fin n → Bool) :=
  (walshVectorEquiv n).trans ((Equiv.ofBijective (fun x => A *ᵥ x)
    ⟨Matrix.mulVec_injective_of_isUnit h, Finite.injective_iff_surjective.mp
      (Matrix.mulVec_injective_of_isUnit h)⟩).trans (walshVectorEquiv n).symm)

theorem binaryWalsh_matrixLocator {n : ℕ} (A : Matrix (Fin n) (Fin n) (ZMod 2))
    (h : IsUnit A) (a p : Fin n → Bool) :
    (binaryWalsh ((walshVectorEquiv n).symm (Aᵀ *ᵥ walshVectorEquiv n a)) p : ℤ) =
      binaryWalsh a (binaryWalshMatrixEquiv A h p) :=
  binaryWalsh_transpose A a p

theorem alignedRawMatrixContraction {R : Type*} [CommRing R] {M k : ℕ} (normalL normalR aL aR : Fin k → Bool)
    (ΓL ΓR : Matrix (Fin M) (Fin M) (ZMod 2)) (ΞL ΞR : Matrix (Fin k) (Fin k) (ZMod 2))
    (hΓL : IsUnit ΓL) (hΓR : IsUnit ΓR) (hΞL : IsUnit ΞL) (hΞR : IsUnit ΞR)
    (left right : ((Fin M → Bool) × (Fin M → Bool)) → (Fin k → Bool) → R) :
    let middle := Equiv.prodCongr (binaryWalshMatrixEquiv ΓL hΓL) (binaryWalshMatrixEquiv ΓR hΓR)
    let freqL := binaryWalshMatrixEquiv ΞR hΞR
    let freqR := binaryWalshMatrixEquiv ΞL hΞL
    let signsL := (walshVectorEquiv k).symm (ΞLᵀ *ᵥ walshVectorEquiv k aR)
    let signsR := (walshVectorEquiv k).symm (ΞRᵀ *ᵥ walshVectorEquiv k aL)
    (∑ l, ∑ r, alignedRawPairTerm normalL normalR signsL signsR (fun l r =>
      let h := middle (alignedRareBits l, alignedRareBits r)
      (∑ b, binaryWalsh b (freqL (alignedFrequencyBits r)) * left h b) *
      (∑ b, binaryWalsh b (freqR (alignedFrequencyBits l)) * right h b)) l r) =
      4^(M+k) * ∑ h : (Fin M → Bool) × (Fin M → Bool), left h aL * right h aR :=
  alignedRawWalshContraction _ _ _ _ _ _ _ _ _ _ _
    (fun p => by
      simpa only [binaryWalsh_intCast] using
        congrArg (fun z : ℤ => (z : R)) (binaryWalsh_matrixLocator ΞL hΞL aR p))
    (fun p => by
      simpa only [binaryWalsh_intCast] using
        congrArg (fun z : ℤ => (z : R)) (binaryWalsh_matrixLocator ΞR hΞR aL p))

/-- The signed prefix sum over the subsets of the remaining inner sites.
This is the coefficient multiplying a fixed set of inner kernels. -/
theorem alignedResidual_alternating {I : Type*} [DecidableEq I]
    (remaining : Finset I) (cutoff : ℕ) (hne : remaining.Nonempty) (ht : 0 < cutoff) :
    (∑ s ∈ remaining.powerset.filter (fun s => s.card < cutoff), (-1 : ℤ)^s.card) =
      (-1 : ℤ)^(cutoff-1) * (remaining.card-1).choose (cutoff-1) := by
  let small := remaining.powerset.filter (fun s => s.card < cutoff)
  have hsum : (∑ s ∈ small, (-1 : ℤ)^s.card) =
      ∑ j ∈ Finset.range cutoff, (-1 : ℤ)^j * remaining.card.choose j := by
    have hmap : ∀ s ∈ small, s.card ∈ Finset.range cutoff := fun _ hs =>
      Finset.mem_range.mpr (Finset.mem_filter.mp hs).2
    rw [← Finset.sum_fiberwise_of_maps_to hmap (fun s => (-1 : ℤ)^s.card)]
    apply Finset.sum_congr rfl
    intro j hj
    have hlt := Finset.mem_range.mp hj
    have he : small.filter (fun s => s.card = j) = remaining.powersetCard j := by
      ext s
      simp only [small, Finset.mem_filter, Finset.mem_powerset, Finset.mem_powersetCard]
      exact ⟨fun ⟨⟨hs, _⟩, he⟩ => ⟨hs, he⟩, fun ⟨hs, he⟩ => ⟨⟨hs, he ▸ hlt⟩, he⟩⟩
    rw [he]
    calc
      _ = ∑ _s ∈ remaining.powersetCard j, (-1 : ℤ)^j := by
        apply Finset.sum_congr rfl
        intro s hs
        rw [(Finset.mem_powersetCard.mp hs).2]
      _ = _ := by simp [Finset.card_powersetCard, mul_comm]
  obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht.ne'
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_pos.mpr hne).ne'
  rw [hsum, hn]
  simp only [Nat.succ_sub_one]
  exact Int.alternating_sum_range_choose_eq_choose

/-- The coefficient of the term using the inner kernel on the selected
sites and the private kernel elsewhere. -/
theorem alignedResidual_coefficient {I : Type*} [DecidableEq I]
    (sites selected : Finset I) (cutoff : ℕ) (hsub : selected ⊆ sites)
    (hsel : selected.card < cutoff) (hcut : cutoff ≤ sites.card) :
    (∑ u ∈ sites.powerset.filter (fun u => selected ⊆ u ∧ u.card < cutoff),
      (-1 : ℤ)^(u.card-selected.card)) =
      (-1 : ℤ)^(cutoff-selected.card-1) *
        (sites.card-selected.card-1).choose (cutoff-selected.card-1) := by
  let small := sites.powerset.filter (fun u => selected ⊆ u ∧ u.card < cutoff)
  let extra := (sites \ selected).powerset.filter (fun s => s.card < cutoff-selected.card)
  have hsum : (∑ u ∈ small, (-1 : ℤ)^(u.card-selected.card)) =
      ∑ s ∈ extra, (-1 : ℤ)^s.card := by
    apply Finset.sum_bij (fun u _ => u \ selected)
    · intro u hu
      obtain ⟨hu, hsu, hcard⟩ := Finset.mem_filter.mp hu
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_powerset.mpr (Finset.sdiff_subset_sdiff (Finset.mem_powerset.mp hu) (by rfl)), ?_⟩
      rw [Finset.card_sdiff_of_subset hsu]
      omega
    · intro u hu v hv he
      have hus := (Finset.mem_filter.mp hu).2.1
      have hvs := (Finset.mem_filter.mp hv).2.1
      rw [← Finset.sdiff_union_of_subset hus, ← Finset.sdiff_union_of_subset hvs, he]
    · intro s hs
      obtain ⟨hs, hcard⟩ := Finset.mem_filter.mp hs
      have hss := Finset.mem_powerset.mp hs
      have hd := Finset.disjoint_of_subset_left hss disjoint_sdiff_self_left
      refine ⟨s ∪ selected, Finset.mem_filter.mpr ⟨?_, ?_, ?_⟩,
        Finset.union_sdiff_cancel_right hd⟩
      · exact Finset.mem_powerset.mpr (Finset.union_subset (hss.trans Finset.sdiff_subset) hsub)
      · exact Finset.subset_union_right
      · rw [Finset.card_union_of_disjoint hd]
        omega
    · intro u hu
      rw [Finset.card_sdiff_of_subset (Finset.mem_filter.mp hu).2.1]
  have hn : (sites \ selected).Nonempty := by
    apply Finset.card_pos.mp
    rw [Finset.card_sdiff_of_subset hsub]
    omega
  rw [hsum, alignedResidual_alternating (sites \ selected) _ hn (by omega),
    Finset.card_sdiff_of_subset hsub]

/-- Expand the low residual and collect the identical inner/private tensors. -/
theorem alignedResidual_tensor {I : Type*} [DecidableEq I]
    (sites : Finset I) (cutoff : ℕ) (hcut : cutoff ≤ sites.card) (inner privateKernel : I → ℤ) :
    (∑ u ∈ sites.powerset.filter (fun u => u.card < cutoff),
      (∏ i ∈ u, (inner i - privateKernel i)) * ∏ i ∈ sites \ u, privateKernel i) =
    ∑ selected ∈ sites.powerset.filter (fun s => s.card < cutoff),
      ((-1 : ℤ)^(cutoff-selected.card-1) *
        (sites.card-selected.card-1).choose (cutoff-selected.card-1)) *
      ((∏ i ∈ selected, inner i) * ∏ i ∈ sites \ selected, privateKernel i) := by
  let small := sites.powerset.filter (fun u => u.card < cutoff)
  let tensor (s : Finset I) := (∏ i ∈ s, inner i) * ∏ i ∈ sites \ s, privateKernel i
  calc
    _ = ∑ u ∈ small, ∑ s ∈ small,
        if s ⊆ u then (-1 : ℤ)^(u.card-s.card) * tensor s else 0 := by
      apply Finset.sum_congr rfl
      intro u hu
      obtain ⟨hus, huc⟩ := Finset.mem_filter.mp hu
      have hus := Finset.mem_powerset.mp hus
      have he : small.filter (· ⊆ u) = u.powerset := by
        ext s
        simp only [small, Finset.mem_powerset, Finset.mem_filter]
        exact ⟨fun h => h.2, fun hs => ⟨⟨hs.trans hus, (Finset.card_le_card hs).trans_lt huc⟩, hs⟩⟩
      rw [← Finset.sum_filter, he]
      simp only [sub_eq_add_neg, Finset.prod_add, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro s hs
      have hsu := Finset.mem_powerset.mp hs
      have hd : Disjoint (sites \ u) (u \ s) :=
        Finset.disjoint_of_subset_right Finset.sdiff_subset disjoint_sdiff_self_left
      have hp : (∏ i ∈ u \ s, privateKernel i) * (∏ i ∈ sites \ u, privateKernel i) =
          ∏ i ∈ sites \ s, privateKernel i := by
        rw [mul_comm, ← Finset.prod_union hd, Finset.sdiff_union_sdiff_cancel hus hsu]
      rw [Finset.prod_neg, Finset.card_sdiff_of_subset hsu]
      unfold tensor
      rw [← hp]
      ring
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro s hs
      obtain ⟨hss, hsc⟩ := Finset.mem_filter.mp hs
      rw [← Finset.sum_filter, ← Finset.sum_mul]
      have he : small.filter (fun u => s ⊆ u) =
          sites.powerset.filter (fun u => s ⊆ u ∧ u.card < cutoff) := by
        ext u
        simp only [small, Finset.mem_filter]
        tauto
      rw [he, alignedResidual_coefficient sites s cutoff (Finset.mem_powerset.mp hss) hsc hcut]

open Polynomial in
/-- Degree records the number of sites using the inner kernel. -/
theorem alignedResidualPolynomial_coeff {I R : Type*} [DecidableEq I] [CommSemiring R]
    (sites : Finset I) (inner privateKernel : I → R) (degree : ℕ) :
    (∏ i ∈ sites, (X * C (inner i) + C (privateKernel i))).coeff degree =
      ∑ s ∈ sites.powersetCard degree,
        (∏ i ∈ s, inner i) * ∏ i ∈ sites \ s, privateKernel i := by
  have he :
      (∏ i ∈ sites, (X * C (inner i) + C (privateKernel i))) =
        ∑ s ∈ sites.powerset,
          C ((∏ i ∈ s, inner i) * ∏ i ∈ sites \ s, privateKernel i) * X^s.card := by
    rw [Finset.prod_add]
    apply Finset.sum_congr rfl
    intro s _
    rw [Finset.prod_mul_distrib, Finset.prod_const, ← map_prod, ← map_prod, map_mul]
    ring
  rw [he, Polynomial.finsetSum_coeff]
  simp only [Polynomial.C_mul_X_pow_eq_monomial, Polynomial.coeff_monomial]
  rw [← Finset.sum_filter, ← Finset.powersetCard_eq_filter]

open Polynomial in
/-- Evaluate the low residual by reading only polynomial degrees below the cutoff. -/
theorem alignedResidualPolynomial_eval {I : Type*} [DecidableEq I]
    (sites : Finset I) (cutoff : ℕ) (hcut : cutoff ≤ sites.card) (inner privateKernel : I → ℤ) :
    (∑ u ∈ sites.powerset.filter (fun u => u.card < cutoff),
      (∏ i ∈ u, (inner i - privateKernel i)) * ∏ i ∈ sites \ u, privateKernel i) =
    ∑ j ∈ Finset.range cutoff, ((-1 : ℤ)^(cutoff-j-1) *
      (sites.card-j-1).choose (cutoff-j-1)) *
      (∏ i ∈ sites, (X * C (inner i) + C (privateKernel i))).coeff j := by
  rw [alignedResidual_tensor sites cutoff hcut]
  let small := sites.powerset.filter (fun s => s.card < cutoff)
  have hmap : ∀ s ∈ small, s.card ∈ Finset.range cutoff := fun _ hs =>
    Finset.mem_range.mpr (Finset.mem_filter.mp hs).2
  rw [← Finset.sum_fiberwise_of_maps_to hmap]
  apply Finset.sum_congr rfl
  intro j hj
  have hlt := Finset.mem_range.mp hj
  have he : small.filter (fun s => s.card = j) = sites.powersetCard j := by
    ext s
    simp only [small, Finset.mem_filter, Finset.mem_powerset, Finset.mem_powersetCard]
    exact ⟨fun ⟨⟨hs, _⟩, h⟩ => ⟨hs, h⟩, fun ⟨hs,h⟩ => ⟨⟨hs, h ▸ hlt⟩, h⟩⟩
  rw [he, alignedResidualPolynomial_coeff, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s hs
  rw [(Finset.mem_powersetCard.mp hs).2]

open Polynomial in
/-- The two operand forms for a local channel, in the order of the operands. -/
noncomputable def alignedChannelForms {R : Type*} [CommRing R] (swap rare : Bool)
    (normal : Fin 4 → R) (opposite : Fin 3 → R) : R[X] × R[X] :=
  let normalForm := if rare then C (normal 3)
    else C (alignedNormalForm none normal) + X * C (normal 2)
  let oppositeForm := if rare then C (opposite 2) else C (alignedOppositeForm none opposite)
  if swap then (oppositeForm, normalForm) else (normalForm, oppositeForm)

open Polynomial in
theorem alignedChannelForms_local {R : Type*} [CommRing R] (swap : Bool)
    (normal : Fin 4 → R) (opposite : Fin 3 → R) :
    let common := alignedChannelForms swap false normal opposite
    let rare := alignedChannelForms swap true normal opposite
    X * (rare.1*rare.2) + common.1*common.2 =
      X * C (alignedInnerKernel normal opposite) +
        C (alignedNormalForm none normal * alignedOppositeForm none opposite) := by
  cases swap <;> simp [alignedChannelForms, alignedInnerKernel, alignedOppositeForm] <;> ring

open Polynomial in
/-- Expand the residual polynomial into products of the left and right
channel values. A rare channel at one site contributes one power of X. -/
theorem alignedChannelPolynomial {I R : Type*} [DecidableEq I] [CommRing R]
    (sites : Finset I) (swap : I → Bool) (normal : I → Fin 4 → R) (opposite : I → Fin 3 → R) :
    let forms := fun (s : Finset I) (i : I) => alignedChannelForms (swap i)
      (decide (i ∈ s)) (normal i) (opposite i)
    (∏ i ∈ sites, (X * C (alignedInnerKernel (normal i) (opposite i)) +
        C (alignedNormalForm none (normal i) * alignedOppositeForm none (opposite i)))) =
      ∑ s ∈ sites.powerset, X^s.card *
        ((∏ i ∈ sites, (forms s i).1) * ∏ i ∈ sites, (forms s i).2) := by
  let f := fun i => alignedChannelForms (swap i) true (normal i) (opposite i)
  let g := fun i => alignedChannelForms (swap i) false (normal i) (opposite i)
  have hpoint (i : I) := alignedChannelForms_local (swap i) (normal i) (opposite i)
  dsimp only at hpoint ⊢
  simp_rw [← hpoint]
  rw [Finset.prod_add]
  apply Finset.sum_congr rfl
  intro s hs
  have hsu := Finset.mem_powerset.mp hs
  have hpart (read : R[X] × R[X] → R[X]) :
      (∏ i ∈ sites, read (alignedChannelForms (swap i) (decide (i ∈ s)) (normal i) (opposite i))) =
      (∏ i ∈ s, read (f i)) * ∏ i ∈ sites \ s, read (g i) := by
    have hp (i : I) : read (alignedChannelForms (swap i) (decide (i ∈ s)) (normal i) (opposite i)) =
        if i ∈ s then read (f i) else read (g i) := by
      by_cases hi : i ∈ s <;> simp [hi, f, g]
    have hf : sites.filter (· ∈ s) = s := by
      ext i
      simp [hsu]
    have hg : sites.filter (· ∉ s) = sites \ s := by ext i; simp [Finset.mem_sdiff]
    simp only [hp, Finset.prod_ite, hf, hg]
  rw [hpart Prod.fst, hpart Prod.snd]
  simp only [Finset.prod_mul_distrib, Finset.prod_const]
  ring

open Polynomial in
theorem alignedChannelPolynomial_truncated {I R : Type*} [DecidableEq I] [CommRing R]
    (sites : Finset I) (swap : I → Bool) (normal : I → Fin 4 → R) (opposite : I → Fin 3 → R)
    (degree cutoff : ℕ) (hd : degree < cutoff) :
    let forms := fun (s : Finset I) (i : I) => alignedChannelForms (swap i)
      (decide (i ∈ s)) (normal i) (opposite i)
    let term := fun s : Finset I =>
      X^s.card * ((∏ i ∈ sites, (forms s i).1) * ∏ i ∈ sites, (forms s i).2)
    (∏ i ∈ sites, (X * C (alignedInnerKernel (normal i) (opposite i)) +
        C (alignedNormalForm none (normal i) * alignedOppositeForm none (opposite i)))).coeff degree =
      (∑ s ∈ sites.powerset.filter (fun s => s.card < cutoff), term s).coeff degree := by
  dsimp only
  rw [alignedChannelPolynomial]
  simp only [Polynomial.finsetSum_coeff]
  symm
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro s hs hnot
  have hbig : cutoff ≤ s.card :=
    Nat.le_of_not_gt (fun hlt => hnot (Finset.mem_filter.mpr ⟨hs, hlt⟩))
  rw [Polynomial.coeff_X_pow_mul', if_neg (by omega)]

open Polynomial in
/-- Evaluate a normal operand form at one channel position. -/
noncomputable def alignedChannelNormal {R : Type*} [CommRing R] (rare : Bool)
    (x : Fin 4 → R) : R[X] :=
  (alignedChannelForms false rare x (fun _ => 0)).1

open Polynomial in
/-- Evaluate an opposite operand form at one channel position. -/
noncomputable def alignedChannelOpposite {R : Type*} [CommRing R] (rare : Bool)
    (y : Fin 3 → R) : R[X] :=
  (alignedChannelForms false rare (fun _ => 0) y).2

open Polynomial in
/-- The bilinear tensor at a fixed channel can be evaluated by two
independent operand contractions, even when normal sides vary by site. -/
theorem alignedChannel_operandProduct {I A B R : Type*}
    [DecidableEq I] [Fintype A] [Fintype B] [CommRing R]
    (sites channel : Finset I) (swap : I → Bool)
    (left : A → R) (right : B → R)
    (normalL : I → A → Fin 4 → R) (normalR : I → B → Fin 4 → R)
    (oppositeL : I → A → Fin 3 → R) (oppositeR : I → B → Fin 3 → R) :
    let localForms (i : I) (a : A) (b : B) :=
      alignedChannelForms (swap i) (decide (i ∈ channel))
        (if swap i then normalR i b else normalL i a)
        (if swap i then oppositeL i a else oppositeR i b)
    let L (i : I) (a : A) := if swap i then
      alignedChannelOpposite (decide (i ∈ channel)) (oppositeL i a)
      else alignedChannelNormal (decide (i ∈ channel)) (normalL i a)
    let R' (i : I) (b : B) := if swap i then
      alignedChannelNormal (decide (i ∈ channel)) (normalR i b)
      else alignedChannelOpposite (decide (i ∈ channel)) (oppositeR i b)
    (∑ a, ∑ b, C (left a * right b) * ∏ i ∈ sites, (localForms i a b).1 * (localForms i a b).2) =
      (∑ a, C (left a) * ∏ i ∈ sites, L i a) *
        ∑ b, C (right b) * ∏ i ∈ sites, R' i b := by
  let localForms (i : I) (a : A) (b : B) :=
    alignedChannelForms (swap i) (decide (i ∈ channel))
      (if swap i then normalR i b else normalL i a)
      (if swap i then oppositeL i a else oppositeR i b)
  let L (i : I) (a : A) := if swap i then
    alignedChannelOpposite (decide (i ∈ channel)) (oppositeL i a)
    else alignedChannelNormal (decide (i ∈ channel)) (normalL i a)
  let R' (i : I) (b : B) := if swap i then
    alignedChannelNormal (decide (i ∈ channel)) (normalR i b)
    else alignedChannelOpposite (decide (i ∈ channel)) (oppositeR i b)
  have hf (i : I) (a : A) (b : B) :
      (localForms i a b).1 * (localForms i a b).2 = L i a * R' i b := by
    cases hs : swap i <;>
      simp [localForms, L, R', hs, alignedChannelForms, alignedChannelNormal, alignedChannelOpposite]
  change (∑ a, ∑ b, C (left a * right b) * ∏ i ∈ sites, (localForms i a b).1 * (localForms i a b).2) =
    (∑ a, C (left a) * ∏ i ∈ sites, L i a) * ∑ b, C (right b) * ∏ i ∈ sites, R' i b
  simp only [hf, Finset.prod_mul_distrib, map_mul]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  ring

open Polynomial in
/-- The low-query coefficient is obtained by multiplying the separate
operand reads and shifting by the size of the channel. -/
theorem alignedChannel_bilinearCoeff {I A B R : Type*}
    [DecidableEq I] [Fintype A] [Fintype B] [CommRing R]
    (sites : Finset I) (swap : I → Bool) (left : A → R) (right : B → R)
    (normalL : I → A → Fin 4 → R) (normalR : I → B → Fin 4 → R)
    (oppositeL : I → A → Fin 3 → R) (oppositeR : I → B → Fin 3 → R)
    (degree cutoff : ℕ) (hd : degree < cutoff) :
    let normal := fun i a b => if swap i then normalR i b else normalL i a
    let opposite := fun i a b => if swap i then oppositeL i a else oppositeR i b
    let residual := fun a b => ∏ i ∈ sites,
      (X * C (alignedInnerKernel (normal i a b) (opposite i a b)) +
        C (alignedNormalForm none (normal i a b) * alignedOppositeForm none (opposite i a b)))
    let L := fun (s : Finset I) i a => if swap i then
      alignedChannelOpposite (decide (i ∈ s)) (oppositeL i a)
      else alignedChannelNormal (decide (i ∈ s)) (normalL i a)
    let R' := fun (s : Finset I) i b => if swap i then
      alignedChannelNormal (decide (i ∈ s)) (normalR i b)
      else alignedChannelOpposite (decide (i ∈ s)) (oppositeR i b)
    (∑ a, ∑ b, C (left a * right b) * residual a b).coeff degree =
      (∑ s ∈ sites.powerset.filter (fun (s : Finset I) => s.card < cutoff),
        X^s.card * ((∑ a, C (left a) * ∏ i ∈ sites, L s i a) *
          ∑ b, C (right b) * ∏ i ∈ sites, R' s i b)).coeff degree := by
  let normal := fun i a b => if swap i then normalR i b else normalL i a
  let opposite := fun i a b => if swap i then oppositeL i a else oppositeR i b
  let residual := fun a b => ∏ i ∈ sites,
    (X * C (alignedInnerKernel (normal i a b) (opposite i a b)) +
      C (alignedNormalForm none (normal i a b) * alignedOppositeForm none (opposite i a b)))
  let forms (s : Finset I) (i : I) (a : A) (b : B) :=
    alignedChannelForms (swap i) (decide (i ∈ s)) (normal i a b) (opposite i a b)
  let tensor (s : Finset I) (a : A) (b : B) :=
    (∏ i ∈ sites, (forms s i a b).1) * ∏ i ∈ sites, (forms s i a b).2
  let small := sites.powerset.filter (fun s => s.card < cutoff)
  have hcoeff (a : A) (b : B) : (residual a b).coeff degree =
      (∑ s ∈ small, X^s.card * tensor s a b).coeff degree :=
    alignedChannelPolynomial_truncated sites swap (fun i => normal i a b) (fun i => opposite i a b)
      degree cutoff hd
  have hfactor (s : Finset I) := alignedChannel_operandProduct sites s swap left right
    normalL normalR oppositeL oppositeR
  change (∑ a, ∑ b, C (left a * right b) * residual a b).coeff degree = _
  have hread (a : A) (b : B) : (left a * right b) * (residual a b).coeff degree =
      ∑ s ∈ small, (left a * right b) * (X^s.card * tensor s a b).coeff degree := by
    rw [hcoeff, Polynomial.finsetSum_coeff, Finset.mul_sum]
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, hread]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset B)) (t := small)]
  rw [Finset.sum_comm (s := (Finset.univ : Finset A)) (t := small)]
  apply Finset.sum_congr rfl
  intro s _
  have htensor (a : A) (b : B) : tensor s a b =
      ∏ i ∈ sites, (forms s i a b).1 * (forms s i a b).2 :=
    (Finset.prod_mul_distrib).symm
  dsimp only at hfactor
  rw [← hfactor s]
  change (∑ a, ∑ b, (left a * right b) * (X^s.card * tensor s a b).coeff degree) = _
  simp only [Finset.mul_sum, Polynomial.finsetSum_coeff, htensor]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  rw [mul_left_comm (X^s.card), Polynomial.coeff_C_mul]

/-- The anchors are a suffix of the ordinary sites in the fixed level order. -/
def IsLastOrdinarySites {I : Type*} [LinearOrder I] (ordinary anchors : Finset I) (t : ℕ) : Prop :=
  anchors ⊆ ordinary ∧ anchors.card = t ∧
    ∀ i ∈ ordinary, i ∉ anchors → ∀ j ∈ anchors, i < j

theorem lastOrdinarySites_unique {I : Type*} [LinearOrder I] {ordinary a b : Finset I} {t : ℕ}
    (ha : IsLastOrdinarySites ordinary a t) (hb : IsLastOrdinarySites ordinary b t) : a = b := by
  apply Finset.eq_of_subset_of_card_le _ (ha.2.1.trans hb.2.1.symm).ge
  intro i hi
  by_contra hn
  have hpos : 0 < (a \ b).card := Finset.card_pos.mpr ⟨i, Finset.mem_sdiff.mpr ⟨hi, hn⟩⟩
  have hcards : (a \ b).card = (b \ a).card :=
    Finset.card_sdiff_eq_card_sdiff_iff.mpr (ha.2.1.trans hb.2.1.symm)
  rw [hcards] at hpos
  obtain ⟨j, hj⟩ := Finset.card_pos.mp hpos
  obtain ⟨hjb, hjna⟩ := Finset.mem_sdiff.mp hj
  exact (ha.2.2 j (hb.1 hjb) hjna i hi).not_gt (hb.2.2 i (ha.1 hi) hn j hjb)

/-- Construct the last sites by repeatedly removing the largest remaining site. -/
def lastOrdinarySites {I : Type*} [LinearOrder I] : ℕ → Finset I → Finset I
  | 0, _ => ∅
  | t+1, ordinary =>
    if h : ordinary.Nonempty then
      let top := ordinary.max' h
      insert top (lastOrdinarySites t (ordinary.erase top))
    else ∅

theorem lastOrdinarySites_spec {I : Type*} [LinearOrder I] (t : ℕ) (ordinary : Finset I)
    (ht : t ≤ ordinary.card) : IsLastOrdinarySites ordinary (lastOrdinarySites t ordinary) t := by
  induction t generalizing ordinary with
  | zero => simp [lastOrdinarySites, IsLastOrdinarySites]
  | succ t ih =>
    have hn : ordinary.Nonempty := Finset.card_pos.mp ((Nat.succ_pos _).trans_le ht)
    let top := ordinary.max' hn
    have htop : top ∈ ordinary := Finset.max'_mem _ _
    have hsmall : t ≤ (ordinary.erase top).card := by
      have hc := Finset.card_erase_add_one htop
      omega
    obtain ⟨hs, hc, ho⟩ := ih (ordinary.erase top) hsmall
    let rest := lastOrdinarySites t (ordinary.erase top)
    have htopnot : top ∉ rest := fun h => (Finset.mem_erase.mp (hs h)).1 rfl
    rw [lastOrdinarySites, dif_pos hn]
    change IsLastOrdinarySites ordinary (insert top rest) (t+1)
    refine ⟨Finset.insert_subset htop (hs.trans (Finset.erase_subset _ _)), ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem htopnot, hc]
    · intro i hi hnot j hj
      have hne : i ≠ top := fun he => hnot (Finset.mem_insert.mpr (Or.inl he))
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact lt_of_le_of_ne (Finset.le_max' _ _ hi) hne
      · exact ho i (Finset.mem_erase.mpr ⟨hne, hi⟩)
          (fun hm => hnot (Finset.mem_insert_of_mem hm)) j hj

def ordinaryLeafSites {I : Type*} [Fintype I] (leaf : I → Option (Bool × Bool)) : Finset I :=
  Finset.univ.filter fun i => (leaf i).isSome

/-- A high box fixes its anchor sites and the ordinary label at each anchor. -/
abbrev AlignedHighBoxKey (I : Type*) (t : ℕ) :=
  Σ anchors : {s : Finset I // s.card = t}, ((anchors.val : Type _) : Type _) → Bool × Bool

theorem alignedHighBoxKey_card (I : Type*) [Fintype I] [DecidableEq I] (t : ℕ) :
    Fintype.card (AlignedHighBoxKey I t) = (Fintype.card I).choose t * 4^t := by
  unfold AlignedHighBoxKey
  rw [Fintype.card_sigma]
  have hc (s : {s : Finset I // s.card = t}) : Fintype.card (s.val → Bool × Bool) = 4^t := by
    rw [Fintype.card_fun, Fintype.card_coe, s.property]
    simp
  simp [hc, Fintype.card_finset_len]

/-- Map a high leaf to the unique box given by its last ordinary labels. -/
def alignedHighBoxKey {I : Type*} [Fintype I] [LinearOrder I] (t : ℕ)
    (leaf : I → Option (Bool × Bool)) (h : t ≤ (ordinaryLeafSites leaf).card) :
    AlignedHighBoxKey I t :=
  let anchors := lastOrdinarySites t (ordinaryLeafSites leaf)
  ⟨⟨anchors, (lastOrdinarySites_spec t _ h).2.1⟩,
    fun j => (leaf j.val).getD (false,false)⟩

theorem alignedHighBoxKey_spec {I : Type*} [Fintype I] [LinearOrder I] (t : ℕ)
    (leaf : I → Option (Bool × Bool)) (h : t ≤ (ordinaryLeafSites leaf).card) :
    let box := alignedHighBoxKey t leaf h
    IsLastOrdinarySites (ordinaryLeafSites leaf) box.1.val t ∧
      ∀ j : (box.1.val : Type _), leaf j.val = some (box.2 j) := by
  let box := alignedHighBoxKey t leaf h
  have hs : IsLastOrdinarySites (ordinaryLeafSites leaf) box.1.val t := lastOrdinarySites_spec t _ h
  refine ⟨hs, ?_⟩
  intro j
  have hj := (Finset.mem_filter.mp (hs.1 j.property)).2
  change leaf j.val = some ((leaf j.val).getD (false,false))
  cases he : leaf j.val <;> simp_all

open Classical in
theorem alignedHighBox_partition_sum {I R : Type*} [Fintype I] [LinearOrder I] [AddCommMonoid R]
    (t : ℕ) (value : (I → Option (Bool × Bool)) → R) :
    (∑ leaf : {leaf : I → Option (Bool × Bool) // t ≤ (ordinaryLeafSites leaf).card}, value leaf.val) =
      ∑ box : AlignedHighBoxKey I t,
        ∑ leaf ∈ (Finset.univ.filter fun leaf :
          {leaf : I → Option (Bool × Bool) // t ≤ (ordinaryLeafSites leaf).card} =>
            alignedHighBoxKey t leaf.val leaf.property = box), value leaf.val := by
  classical
  exact (Finset.sum_fiberwise Finset.univ (fun leaf :
    {leaf : I → Option (Bool × Bool) // t ≤ (ordinaryLeafSites leaf).card} =>
      alignedHighBoxKey t leaf.val leaf.property) (fun leaf => value leaf.val)).symm

/-- The stars admit any labels before the first anchor. All other
nonanchor positions are private. -/
def AlignedBoxExpansion {I : Type*} [LinearOrder I] {t : ℕ}
    (box : AlignedHighBoxKey I t) (leaf : I → Option (Bool × Bool)) : Prop :=
  (∀ j : (box.1.val : Type _), leaf j.val = some (box.2 j)) ∧
    ∀ i, i ∉ box.1.val → (∃ j ∈ box.1.val, j ≤ i) → leaf i = none

theorem alignedHighBoxKey_eq_iff_expansion {I : Type*} [Fintype I] [LinearOrder I] {t : ℕ}
    (leaf : I → Option (Bool × Bool)) (h : t ≤ (ordinaryLeafSites leaf).card)
    (box : AlignedHighBoxKey I t) :
    alignedHighBoxKey t leaf h = box ↔ AlignedBoxExpansion box leaf := by
  let actual := alignedHighBoxKey t leaf h
  have ⟨hactual, hlabels⟩ := alignedHighBoxKey_spec t leaf h
  constructor
  · intro he
    subst box
    refine ⟨hlabels, ?_⟩
    intro i hi ⟨j, hj, hji⟩
    cases hl : leaf i with
    | none => rfl
    | some b =>
      have hm : i ∈ ordinaryLeafSites leaf := by simp [ordinaryLeafSites, hl]
      exact ((hactual.2.2 i hm hi j hj).not_ge hji).elim
  · intro he
    have hbox : IsLastOrdinarySites (ordinaryLeafSites leaf) box.1.val t := by
      refine ⟨?_, box.1.property, ?_⟩
      · intro j hj
        have hl := he.1 ⟨j,hj⟩
        simp [ordinaryLeafSites, hl]
      · intro i hi hn j hj
        by_contra hi'
        have hl := he.2 i hn ⟨j, hj, le_of_not_gt hi'⟩
        simp [ordinaryLeafSites, hl] at hi
    have hs : actual.1 = box.1 := Subtype.ext (lastOrdinarySites_unique hactual hbox)
    change (alignedHighBoxKey t leaf h).1 = box.1 at hs
    generalize alignedHighBoxKey t leaf h = key at hlabels hs ⊢
    rcases key with ⟨a, labelsA⟩
    rcases box with ⟨b, labelsB⟩
    change a = b at hs
    subst b
    congr 1
    funext j
    exact Option.some.inj ((hlabels j).symm.trans (he.1 j))

/-- The outer option represents a star; the inner option distinguishes
private and ordinary labels. -/
abbrev AlignedStarWord (I : Type*) := I → Option (Option (Bool × Bool))

def AlignedStarExpansion {I : Type*} (word : AlignedStarWord I)
    (leaf : I → Option (Bool × Bool)) : Prop :=
  ∀ i label, word i = some label → leaf i = label

def alignedBoxStarWord {I : Type*} [LinearOrder I] {t : ℕ}
    (box : AlignedHighBoxKey I t) : AlignedStarWord I :=
  fun i => if h : i ∈ box.1.val then some (some (box.2 ⟨i,h⟩))
    else if (box.1.val.filter (· ≤ i)).Nonempty then some none else none

theorem alignedBoxStarWord_expansion {I : Type*} [LinearOrder I] {t : ℕ}
    (box : AlignedHighBoxKey I t) (leaf : I → Option (Bool × Bool)) :
    AlignedStarExpansion (alignedBoxStarWord box) leaf ↔ AlignedBoxExpansion box leaf := by
  constructor
  · intro h
    refine ⟨fun j => h j.val _ (by simp [alignedBoxStarWord, j.property]), ?_⟩
    intro i hi hj
    exact h i none (by simp [alignedBoxStarWord, hi, Finset.filter_nonempty_iff.mpr hj])
  · intro h i label hi
    by_cases hm : i ∈ box.1.val
    · have he : some (box.2 ⟨i,hm⟩) = label := by simpa [alignedBoxStarWord, hm] using hi
      exact (h.1 ⟨i,hm⟩).trans he
    · by_cases hb : (box.1.val.filter (· ≤ i)).Nonempty
      · have he : none = label := by simpa [alignedBoxStarWord, hm, hb] using hi
        exact (h.2 i hm (Finset.filter_nonempty_iff.mp hb)).trans he
      · simp [alignedBoxStarWord, hm, hb] at hi

open Classical in
noncomputable def alignedStarValue {I R : Type*} [Fintype I] [DecidableEq I] [AddCommMonoid R]
    (word : AlignedStarWord I) (value : (I → Option (Bool × Bool)) → R) : R :=
  ∑ leaf ∈ Finset.univ.filter (AlignedStarExpansion word), value leaf

/-- Replacing a star partitions its value among the private label and the
four ordinary labels. This applies in particular to the last star. -/
theorem alignedStarValue_recurrence {I R : Type*} [Fintype I] [DecidableEq I] [AddCommMonoid R]
    (word : AlignedStarWord I) (value : (I → Option (Bool × Bool)) → R)
    (i : I) (hi : word i = none) :
    alignedStarValue word value =
      alignedStarValue (Function.update word i (some none)) value +
        ∑ label : Bool × Bool, alignedStarValue (Function.update word i (some (some label))) value := by
  classical
  have hf (label : Option (Bool × Bool)) :
      ((Finset.univ.filter (AlignedStarExpansion word)).filter (fun leaf => leaf i = label)) =
      Finset.univ.filter (AlignedStarExpansion (Function.update word i (some label))) := by
    ext leaf
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hw, hlabel⟩ j l hj
      by_cases he : j = i
      · subst j
        simp at hj
        simpa [← hj] using hlabel
      · exact hw j l (by simpa [Function.update_of_ne he] using hj)
    · intro hw
      refine ⟨?_, hw i label (by simp)⟩
      intro j l hj
      by_cases he : j = i
      · subst j
        simp [hi] at hj
      · exact hw j l (by simpa [Function.update_of_ne he] using hj)
  unfold alignedStarValue
  rw [← Finset.sum_fiberwise (Finset.univ.filter (AlignedStarExpansion word)) (fun leaf => leaf i) value]
  simp_rw [hf]
  rw [Fintype.sum_option]

theorem alignedBoxExpansion_hasEnoughOrdinary {I : Type*} [Fintype I] [LinearOrder I] {t : ℕ}
    (box : AlignedHighBoxKey I t) (leaf : I → Option (Bool × Bool))
    (h : AlignedBoxExpansion box leaf) : t ≤ (ordinaryLeafSites leaf).card := by
  rw [← box.1.property]
  apply Finset.card_le_card
  intro i hi
  have hl := h.1 ⟨i,hi⟩
  simp [ordinaryLeafSites, hl]

open Classical in
theorem alignedHighBox_sum_values {I R : Type*} [Fintype I] [LinearOrder I] [AddCommMonoid R]
    (t : ℕ) (value : (I → Option (Bool × Bool)) → R) :
    (∑ leaf : {leaf : I → Option (Bool × Bool) // t ≤ (ordinaryLeafSites leaf).card}, value leaf.val) =
      ∑ box : AlignedHighBoxKey I t, alignedStarValue (alignedBoxStarWord box) value := by
  rw [alignedHighBox_partition_sum]
  apply Finset.sum_congr rfl
  intro box _
  unfold alignedStarValue
  apply Finset.sum_bij (fun leaf _ => leaf.val)
  · intro leaf hleaf
    have he := (Finset.mem_filter.mp hleaf).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (alignedBoxStarWord_expansion box _).mpr
        ((alignedHighBoxKey_eq_iff_expansion _ leaf.property box).mp he)⟩
  · intro a _ b _ he
    exact Subtype.ext he
  · intro leaf hleaf
    have hbox := (alignedBoxStarWord_expansion box leaf).mp (Finset.mem_filter.mp hleaf).2
    have hhigh := alignedBoxExpansion_hasEnoughOrdinary box leaf hbox
    exact ⟨⟨leaf,hhigh⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (alignedHighBoxKey_eq_iff_expansion leaf hhigh box).mpr hbox⟩, rfl⟩
  · intro leaf _
    rfl

open Classical in
/-- The threshold partitions the full contraction into the low leaf sum
and the high sum of box values. -/
theorem alignedLowHigh_split {I R : Type*} [Fintype I] [LinearOrder I] [AddCommMonoid R]
    (t : ℕ) (value : (I → Option (Bool × Bool)) → R) :
    (∑ leaf, value leaf) =
      (∑ leaf ∈ Finset.univ.filter (fun leaf => (ordinaryLeafSites leaf).card < t), value leaf) +
        ∑ box : AlignedHighBoxKey I t, alignedStarValue (alignedBoxStarWord box) value := by
  rw [← alignedHighBox_sum_values]
  rw [← Finset.sum_subtype (p := fun leaf => t ≤ (ordinaryLeafSites leaf).card)
    (Finset.univ.filter (fun leaf => t ≤ (ordinaryLeafSites leaf).card)) (by simp) value]
  exact (Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun leaf => (ordinaryLeafSites leaf).card < t) value).symm.trans (by simp [not_lt])

/-- A base replaces every star by the private label. -/
def alignedStarBase {I : Type*} (word : AlignedStarWord I) (i : I) : Option (Bool × Bool) :=
  (word i).getD none

def alignedStarSites {I : Type*} [Fintype I] (word : AlignedStarWord I) : Finset I :=
  Finset.univ.filter fun i => word i = none

def AlignedStarsBeforePrivate {I : Type*} [LinearOrder I] (word : AlignedStarWord I) : Prop :=
  ∀ i j, word i = none → word j = some none → i < j

def alignedBasePrivateSites {I : Type*} [Fintype I] (base : I → Option (Bool × Bool)) :
    Finset I :=
  Finset.univ.filter fun i => base i = none

private theorem mem_alignedBasePrivateSites {I : Type*} [Fintype I]
    (base : I → Option (Bool × Bool)) (i : I) :
    i ∈ alignedBasePrivateSites base ↔ base i = none := by
  simp only [alignedBasePrivateSites, Finset.mem_filter, Finset.mem_univ, true_and]

private theorem mem_alignedStarSites {I : Type*} [Fintype I] (word : AlignedStarWord I) (i : I) :
    i ∈ alignedStarSites word ↔ word i = none := by
  simp only [alignedStarSites, Finset.mem_filter, Finset.mem_univ, true_and]

/-- The stars form an initial segment of the private positions in the base. -/
theorem alignedStarSites_prefix {I : Type*} [Fintype I] [LinearOrder I]
    (word : AlignedStarWord I) (h : AlignedStarsBeforePrivate word) :
    IsLastOrdinarySites (I := Iᵒᵈ) (alignedBasePrivateSites (I := I) (alignedStarBase word))
      (alignedStarSites word) (alignedStarSites word).card := by
  refine ⟨?_, rfl, ?_⟩
  · intro i hi
    have hstar := (mem_alignedStarSites word i).mp hi
    exact (mem_alignedBasePrivateSites (alignedStarBase word) i).mpr
      (by unfold alignedStarBase; rw [hstar]; rfl)
  · intro i hi hnot j hj
    have hbase := (mem_alignedBasePrivateSites (alignedStarBase word) i).mp hi
    have hstar := (mem_alignedStarSites word j).mp hj
    have hn : word i ≠ none := fun he => hnot ((mem_alignedStarSites word i).mpr he)
    have hp : word i = some none := by
      cases hw : word i with
      | none => exact (hn hw).elim
      | some label => simpa [alignedStarBase, hw] using congrArg some hbase
    exact h j i hstar hp

theorem alignedStarBase_count_injective {I : Type*} [Fintype I] [LinearOrder I]
    {a b : AlignedStarWord I} (ha : AlignedStarsBeforePrivate a) (hb : AlignedStarsBeforePrivate b)
    (hbase : alignedStarBase a = alignedStarBase b)
    (hcount : (alignedStarSites a).card = (alignedStarSites b).card) : a = b := by
  have hprefix := alignedStarSites_prefix b hb
  rw [← hbase, ← hcount] at hprefix
  have hsites : alignedStarSites a = alignedStarSites b :=
    lastOrdinarySites_unique (I := Iᵒᵈ) (alignedStarSites_prefix a ha) hprefix
  funext i
  have hmem : a i = none ↔ b i = none := by
    rw [← mem_alignedStarSites a i, ← mem_alignedStarSites b i, hsites]
  have hl := congrFun hbase i
  cases ha' : a i <;> cases hb' : b i <;> simp_all [alignedStarBase]

/-- Each base admits at most one ordered starred state for each star count. -/
theorem alignedStarStates_card_le {I : Type*} [Fintype I] [LinearOrder I]
    (base : I → Option (Bool × Bool)) :
    Nat.card {word : AlignedStarWord I // AlignedStarsBeforePrivate word ∧ alignedStarBase word = base} ≤
      Fintype.card I + 1 := by
  classical
  let f (w : {word : AlignedStarWord I // AlignedStarsBeforePrivate word ∧ alignedStarBase word = base}) :
      Fin (Fintype.card I + 1) := ⟨(alignedStarSites w.val).card,
        Nat.lt_succ_of_le (Finset.card_le_univ _)⟩
  have hf : Function.Injective f := by
    intro a b hab
    apply Subtype.ext
    exact alignedStarBase_count_injective a.property.1 b.property.1
      (a.property.2.trans b.property.2.symm) (congrArg Fin.val hab)
  simpa using Nat.card_le_card_of_injective f hf

theorem alignedBoxStarWord_ordered {I : Type*} [LinearOrder I] {t : ℕ}
    (box : AlignedHighBoxKey I t) :
    AlignedStarsBeforePrivate (alignedBoxStarWord box) := by
  intro i j hi hj
  have h_before : ∀ a ∈ box.1.val, i < a := by
    intro a ha
    by_contra h
    have he : (box.1.val.filter (· ≤ i)).Nonempty :=
      Finset.filter_nonempty_iff.mpr ⟨a, ha, le_of_not_gt h⟩
    by_cases hm : i ∈ box.1.val <;> simp [alignedBoxStarWord, hm, he] at hi
  have h_after : ∃ a ∈ box.1.val, a ≤ j := by
    by_contra h
    have hn : ¬(box.1.val.filter (· ≤ j)).Nonempty := fun h' => h (Finset.filter_nonempty_iff.mp h')
    by_cases hm : j ∈ box.1.val <;> simp [alignedBoxStarWord, hm, hn] at hj
  obtain ⟨a, ha, haj⟩ := h_after
  exact (h_before a ha).trans_le haj

/-- Updating a star removes exactly one element from the star set. -/
theorem alignedStarSites_update {I : Type*} [Fintype I] [DecidableEq I]
    (word : AlignedStarWord I) (i : I) (label : Option (Bool × Bool)) :
    alignedStarSites (Function.update word i (some label)) = (alignedStarSites word).erase i := by
  ext j
  by_cases h : j = i
  · subst j
    simp [mem_alignedStarSites]
  · simp [mem_alignedStarSites, h, Function.update_of_ne]

theorem alignedLastStar_child_ordered {I : Type*} [Fintype I] [LinearOrder I]
    (word : AlignedStarWord I) (hw : AlignedStarsBeforePrivate word)
    (hs : (alignedStarSites word).Nonempty) (label : Option (Bool × Bool)) :
    let i := (alignedStarSites word).max' hs
    AlignedStarsBeforePrivate (Function.update word i (some label)) := by
  let i := (alignedStarSites word).max' hs
  change AlignedStarsBeforePrivate (Function.update word i (some label))
  intro a b ha hb
  have hne : a ≠ i := by
    intro h
    subst a
    simp at ha
  have ha' : word a = none := by simpa [Function.update_of_ne hne] using ha
  by_cases he : b = i
  · subst b
    exact lt_of_le_of_ne (Finset.le_max' _ _ ((mem_alignedStarSites word a).mpr ha')) hne
  · exact hw a b ha' (by simpa [Function.update_of_ne he] using hb)

theorem alignedLastStar_child_decreases {I : Type*} [Fintype I] [LinearOrder I]
    (word : AlignedStarWord I) (hs : (alignedStarSites word).Nonempty) (label : Option (Bool × Bool)) :
    let i := (alignedStarSites word).max' hs
    (alignedStarSites (Function.update word i (some label))).card + 1 = (alignedStarSites word).card := by
  dsimp only
  rw [alignedStarSites_update, Finset.card_erase_add_one (Finset.max'_mem _ _)]

/-- Updating any star cannot increase the number of private-or-star
positions in any group of sites. -/
theorem alignedStarChild_privateCap {I : Type*} [Fintype I] [DecidableEq I]
    (word : AlignedStarWord I) (sites : Finset I) (i : I) (hi : word i = none)
    (label : Option (Bool × Bool)) :
    (sites.filter (fun j => alignedStarBase (Function.update word i (some label)) j = none)).card ≤
      (sites.filter (fun j => alignedStarBase word j = none)).card := by
  apply Finset.card_le_card
  intro j hj
  obtain ⟨hm, hp⟩ := Finset.mem_filter.mp hj
  refine Finset.mem_filter.mpr ⟨hm, ?_⟩
  by_cases he : j = i
  · subst j
    simp [alignedStarBase, hi]
  · simpa [alignedStarBase, Function.update_of_ne he] using hp

theorem alignedStarValue_base {I R : Type*} [Fintype I] [DecidableEq I] [AddCommMonoid R]
    (word : AlignedStarWord I) (value : (I → Option (Bool × Bool)) → R)
    (h : (alignedStarSites word).card = 0) :
    alignedStarValue word value = value (alignedStarBase word) := by
  classical
  have hn (i : I) : word i ≠ none := by
    intro he
    have hm := (mem_alignedStarSites word i).mpr he
    rw [Finset.card_eq_zero.mp h] at hm
    exact Finset.notMem_empty _ hm
  have he : Finset.univ.filter (AlignedStarExpansion word) = {alignedStarBase word} := by
    ext leaf
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hl
      funext i
      cases hi : word i with
      | none => exact (hn i hi).elim
      | some label => simpa [alignedStarBase, hi] using hl i label hi
    · rintro rfl i label hi
      simp [alignedStarBase, hi]
  unfold alignedStarValue
  rw [he, Finset.sum_singleton]

theorem alignedVector_get_ofFn {A : Type*} {n : ℕ} (f : Fin n → A) (i : Fin n) :
    (Vector.ofFn f).get i = f i := by
  simp [Vector.get]
  rfl

/-- Evaluate indexed star states with a materialized vector per layer.
The address function identifies every child reached by the recurrence. -/
def alignedStarTable {I R : Type*} [Fintype I] [LinearOrder I] [AddCommMonoid R]
    {S : ℕ} (state : Fin S → AlignedStarWord I) (addr : AlignedStarWord I → Fin S)
    (baseValue : (I → Option (Bool × Bool)) → R) : ℕ → Vector R S
  | 0 => Vector.ofFn fun j => if (alignedStarSites (state j)).card = 0
      then baseValue (alignedStarBase (state j)) else 0
  | n+1 =>
    let prev := alignedStarTable state addr baseValue n
    Vector.ofFn fun j =>
      let word := state j
      if hs : (alignedStarSites word).Nonempty then
        if (alignedStarSites word).card = n+1 then
          let i := (alignedStarSites word).max' hs
          ∑ label : Option (Bool × Bool), prev.get (addr (Function.update word i (some label)))
        else prev.get j
      else prev.get j

theorem alignedStarTable_correct {I R : Type*} [Fintype I] [LinearOrder I] [AddCommMonoid R]
    {S : ℕ} (state : Fin S → AlignedStarWord I) (addr : AlignedStarWord I → Fin S)
    (baseValue : (I → Option (Bool × Bool)) → R)
    (haddr : ∀ j (hs : (alignedStarSites (state j)).Nonempty) (label : Option (Bool × Bool)),
      let child := Function.update (state j) ((alignedStarSites (state j)).max' hs) (some label)
      state (addr child) = child)
    (n : ℕ) (j : Fin S) (hj : (alignedStarSites (state j)).card ≤ n) :
    (alignedStarTable state addr baseValue n).get j = alignedStarValue (state j) baseValue := by
  induction n generalizing j with
  | zero =>
    have hz := Nat.eq_zero_of_le_zero hj
    rw [alignedStarTable, alignedVector_get_ofFn, if_pos hz, alignedStarValue_base _ _ hz]
  | succ n ih =>
    rw [alignedStarTable, alignedVector_get_ofFn]
    dsimp only
    split
    · rename_i hs
      split
      · rename_i hc
        let i := (alignedStarSites (state j)).max' hs
        have hi := (mem_alignedStarSites (state j) i).mp (Finset.max'_mem _ _)
        rw [alignedStarValue_recurrence _ _ i hi, ← Fintype.sum_option
          (fun label => alignedStarValue (Function.update (state j) i (some label)) baseValue)]
        apply Finset.sum_congr rfl
        intro label _
        have ha := haddr j hs label
        have hchild := alignedLastStar_child_decreases (state j) hs label
        dsimp only at ha hchild
        have hle : (alignedStarSites (state (addr (Function.update (state j) i (some label))))).card ≤ n := by
          rw [ha]
          omega
        exact (ih _ hle).trans (congrArg (fun w => alignedStarValue w baseValue) ha)
      · exact ih j (by omega)
    · rename_i hs
      exact ih j (by simp [Finset.not_nonempty_iff_eq_empty.mp hs])

/-- Reconstruct a state by starring the first requested number of private
sites of its base. Excess counts are capped by the number of private sites. -/
def alignedStarRestore {I : Type*} [Fintype I] [LinearOrder I]
    (base : I → Option (Bool × Bool)) (count : ℕ) : AlignedStarWord I :=
  let privateSites := alignedBasePrivateSites base
  let stars : Finset I := lastOrdinarySites (I := Iᵒᵈ) (min count privateSites.card) privateSites
  fun i => if i ∈ stars then none else some (base i)

theorem alignedStarRestore_spec {I : Type*} [Fintype I] [LinearOrder I]
    (base : I → Option (Bool × Bool)) (count : ℕ) :
    let word := alignedStarRestore base count
    AlignedStarsBeforePrivate word ∧ alignedStarBase word = base ∧
      (alignedStarSites word).card = min count (alignedBasePrivateSites base).card := by
  let privateSites := alignedBasePrivateSites base
  let stars : Finset I := lastOrdinarySites (I := Iᵒᵈ) (min count privateSites.card) privateSites
  let word := alignedStarRestore base count
  have ⟨hsub, hcard, horder⟩ := lastOrdinarySites_spec (I := Iᵒᵈ)
    (min count privateSites.card) privateSites (min_le_right _ _)
  have hm (i : I) : word i = none ↔ i ∈ stars := by
    change (if i ∈ stars then none else some (base i)) = none ↔ _
    by_cases h : i ∈ stars <;> simp [h]
  have hst : alignedStarSites word = stars :=
    Finset.ext fun i => (mem_alignedStarSites word i).trans (hm i)
  refine ⟨?_, ?_, hst ▸ hcard⟩
  · intro i j hi hj
    change word j = some none at hj
    have hjn : j ∉ stars := by
      intro hs
      rw [(hm j).mpr hs] at hj
      contradiction
    have hbase : base j = none := by
      change (if j ∈ stars then none else some (base j)) = some none at hj
      simpa [hjn] using hj
    exact horder j ((mem_alignedBasePrivateSites base j).mpr hbase) hjn i ((hm i).mp hi)
  · funext i
    change (if i ∈ stars then none else some (base i)).getD none = base i
    by_cases hi : i ∈ stars
    · rw [if_pos hi]
      exact ((mem_alignedBasePrivateSites base i).mp (hsub hi)).symm
    · simp [hi]

theorem alignedStarRestore_roundTrip {I : Type*} [Fintype I] [LinearOrder I]
    (word : AlignedStarWord I) (h : AlignedStarsBeforePrivate word) :
    alignedStarRestore (alignedStarBase word) (alignedStarSites word).card = word := by
  have hw := alignedStarSites_prefix word h
  have ⟨ho, hb, hc⟩ := alignedStarRestore_spec (alignedStarBase word) (alignedStarSites word).card
  have hle : (alignedStarSites word).card ≤ (alignedBasePrivateSites (alignedStarBase word)).card :=
    Finset.card_le_card hw.1
  exact alignedStarBase_count_injective ho h hb (hc.trans (min_eq_left hle))


/-- Decode a slot in the rectangular array of base indices and star counts. -/
def alignedStarSlotState {I : Type*} [Fintype I] [LinearOrder I] {S : ℕ}
    (bases : Fin S → I → Option (Bool × Bool))
    (j : Fin (S * (Fintype.card I + 1))) : AlignedStarWord I :=
  let slot := finProdFinEquiv.symm j
  alignedStarRestore (bases slot.1) slot.2.val

/-- Address a word by its base index and the number of starred sites. -/
def alignedStarSlotAddr {I : Type*} [Fintype I] {S : ℕ}
    (lookup : (I → Option (Bool × Bool)) → Fin S)
    (word : AlignedStarWord I) : Fin (S * (Fintype.card I + 1)) :=
  finProdFinEquiv (lookup (alignedStarBase word),
    ⟨(alignedStarSites word).card, Nat.lt_succ_of_le (Finset.card_le_univ _)⟩)

theorem alignedStarSlot_roundTrip {I : Type*} [Fintype I] [LinearOrder I] {S : ℕ}
    (bases : Fin S → I → Option (Bool × Bool))
    (lookup : (I → Option (Bool × Bool)) → Fin S)
    (word : AlignedStarWord I) (h : AlignedStarsBeforePrivate word)
    (hb : bases (lookup (alignedStarBase word)) = alignedStarBase word) :
    alignedStarSlotState bases (alignedStarSlotAddr lookup word) = word := by
  simp only [alignedStarSlotState, alignedStarSlotAddr, Equiv.symm_apply_apply, hb]
  exact alignedStarRestore_roundTrip word h

/-- The compressed table evaluates every slot when the base lookup is exact
on the decoded children. -/
theorem alignedStarSlotTable_correct {I R : Type*} [Fintype I] [LinearOrder I]
    [AddCommMonoid R] {S : ℕ}
    (bases : Fin S → I → Option (Bool × Bool))
    (lookup : (I → Option (Bool × Bool)) → Fin S)
    (baseValue : (I → Option (Bool × Bool)) → R)
    (hlookup : ∀ j (hs : (alignedStarSites (alignedStarSlotState bases j)).Nonempty)
      (label : Option (Bool × Bool)),
      let child := Function.update (alignedStarSlotState bases j)
        ((alignedStarSites (alignedStarSlotState bases j)).max' hs) (some label)
      bases (lookup (alignedStarBase child)) = alignedStarBase child)
    (j : Fin (S * (Fintype.card I + 1))) :
    (alignedStarTable (alignedStarSlotState bases) (alignedStarSlotAddr lookup)
      baseValue (Fintype.card I)).get j = alignedStarValue (alignedStarSlotState bases j) baseValue := by
  apply alignedStarTable_correct
  · intro k hs label
    have ho : AlignedStarsBeforePrivate (alignedStarSlotState bases k) :=
      (alignedStarRestore_spec _ _).1
    exact alignedStarSlot_roundTrip bases lookup _
      (alignedLastStar_child_ordered _ ho hs label) (hlookup k hs label)
  · exact Finset.card_le_univ _

/-- A base is admitted when each prescribed set of sites meets its private-site cap. -/
def AlignedBaseWithinCaps {I G : Type*} [DecidableEq I]
    (sites : G → Finset I) (cap : G → ℕ) (base : I → Option (Bool × Bool)) : Prop :=
  ∀ group, ((sites group).filter (fun i => base i = none)).card ≤ cap group

theorem alignedStarSlotTable_correct_of_caps
    {I G R : Type*} [Fintype I] [LinearOrder I] [AddCommMonoid R] {S : ℕ}
    (sites : G → Finset I) (cap : G → ℕ)
    (bases : Fin S → I → Option (Bool × Bool))
    (lookup : (I → Option (Bool × Bool)) → Fin S)
    (hbases : ∀ k, AlignedBaseWithinCaps sites cap (bases k))
    (hlookup : ∀ base, AlignedBaseWithinCaps sites cap base → bases (lookup base) = base)
    (baseValue : (I → Option (Bool × Bool)) → R)
    (j : Fin (S * (Fintype.card I + 1))) :
    (alignedStarTable (alignedStarSlotState bases) (alignedStarSlotAddr lookup)
      baseValue (Fintype.card I)).get j = alignedStarValue (alignedStarSlotState bases j) baseValue := by
  apply alignedStarSlotTable_correct
  intro k hs label
  let word := alignedStarSlotState bases k
  let i := (alignedStarSites word).max' hs
  have hi : word i = none := (mem_alignedStarSites word i).mp (Finset.max'_mem _ _)
  have hbase : alignedStarBase word = bases (finProdFinEquiv.symm k).1 :=
    (alignedStarRestore_spec _ _).2.1
  apply hlookup
  intro group
  exact (alignedStarChild_privateCap word (sites group) i hi label).trans
    (by rw [hbase]; exact hbases _ group)

/-- A ranking equivalence for capped bases suffices to address the entire
compressed table. The fallback is used only on inputs outside the caps. -/
theorem alignedStarSlotTable_correct_of_ranking
    {I G R : Type*} [Fintype I] [LinearOrder I] [AddCommMonoid R] {S : ℕ}
    (sites : G → Finset I) (cap : G → ℕ)
    [DecidablePred (AlignedBaseWithinCaps sites cap)]
    (ranking : {base // AlignedBaseWithinCaps sites cap base} ≃ Fin S)
    (baseValue : (I → Option (Bool × Bool)) → R)
    (j : Fin (S * (Fintype.card I + 1))) :
    let bases := fun k => (ranking.symm k).val
    let fallback : {base // AlignedBaseWithinCaps sites cap base} :=
      ⟨fun _ => some (false, false), by intro group; simp⟩
    let lookup := fun base =>
      if h : AlignedBaseWithinCaps sites cap base then ranking ⟨base, h⟩ else ranking fallback
    (alignedStarTable (alignedStarSlotState bases) (alignedStarSlotAddr lookup)
      baseValue (Fintype.card I)).get j = alignedStarValue (alignedStarSlotState bases j) baseValue := by
  dsimp only
  apply alignedStarSlotTable_correct_of_caps sites cap
  · exact fun k => (ranking.symm k).property
  · intro base h
    simp [h]

/-- The private mask determines admissibility, and the ordinary sites carry
one of four labels each. -/
def alignedCappedBaseKeyEquiv {I G : Type*} [Fintype I] [DecidableEq I]
    (sites : G → Finset I) (cap : G → ℕ) :
    {base // AlignedBaseWithinCaps sites cap base} ≃
      Σ mask : {mask : Finset I // ∀ group, ((sites group).filter (· ∈ mask)).card ≤ cap group},
        {i : I // i ∉ mask.val} → Bool × Bool where
  toFun base :=
    ⟨⟨alignedBasePrivateSites base.val, by
        intro group
        simpa only [mem_alignedBasePrivateSites] using base.property group⟩,
      fun i => (base.val i.val).getD (false, false)⟩
  invFun key :=
    ⟨fun i => if hi : i ∈ key.1.val then none else some (key.2 ⟨i, hi⟩), by
      intro group
      convert key.1.property group using 2
      ext i
      by_cases hi : i ∈ key.1.val <;> simp [hi]⟩
  left_inv base := by
    apply Subtype.ext
    funext i
    cases hi : base.val i <;> simp [mem_alignedBasePrivateSites, hi]
  right_inv key := by
    have hm : alignedBasePrivateSites
        (fun i => if hi : i ∈ key.1.val then none else some (key.2 ⟨i, hi⟩)) = key.1.val := by
      ext i
      rw [mem_alignedBasePrivateSites]
      by_cases hi : i ∈ key.1.val <;> simp [hi]
    apply Sigma.ext (Subtype.ext hm)
    have hval (a b : Finset I) (hab : a = b)
        (i : {i : I // i ∉ a}) (j : {i : I // i ∉ b}) (h : HEq i j) :
        i.val = j.val := by
      subst b
      exact congrArg Subtype.val (eq_of_heq h)
    apply Function.hfunext
    · exact congrArg (fun mask : Finset I => {i : I // i ∉ mask}) hm
    · intro i j hij
      have he := hval _ _ hm i j hij
      have hn : i.val ∉ key.1.val := fun h => j.property (he ▸ h)
      simpa only [dif_neg hn, Option.getD_some, heq_eq_eq] using
        congrArg key.2 (Subtype.ext he : (⟨i.val, hn⟩ : {i : I // i ∉ key.1.val}) = j)

theorem alignedCappedBase_card {I G : Type*} [Fintype I] [DecidableEq I]
    (sites : G → Finset I) (cap : G → ℕ)
    [DecidablePred (fun mask : Finset I =>
      ∀ group, ((sites group).filter (· ∈ mask)).card ≤ cap group)] :
    Nat.card {base // AlignedBaseWithinCaps sites cap base} =
      ∑ mask : {mask : Finset I // ∀ group, ((sites group).filter (· ∈ mask)).card ≤ cap group},
        4 ^ (Fintype.card I - mask.val.card) := by
  rw [Nat.card_congr (alignedCappedBaseKeyEquiv sites cap), Nat.card_sigma]
  apply Finset.sum_congr rfl
  intro mask _
  rw [Nat.card_fun, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_subtype_compl]
  simp

/-- Put the labels of each admissible private mask in one consecutive block.
The mask order and the order of labels within each block are supplied by
their respective rankings. -/
def alignedCappedBaseBlockRank {I G : Type*} [Fintype I] [DecidableEq I] {M : ℕ}
    (sites : G → Finset I) (cap : G → ℕ)
    (masks : {mask : Finset I // ∀ group, ((sites group).filter (· ∈ mask)).card ≤ cap group}
      ≃ Fin M)
    (labels : ∀ j : Fin M,
      ({i : I // i ∉ (masks.symm j).val} → Bool × Bool) ≃
        Fin (4 ^ (Fintype.card I - (masks.symm j).val.card))) :
    {base // AlignedBaseWithinCaps sites cap base} ≃
      Fin (∑ j : Fin M, 4 ^ (Fintype.card I - (masks.symm j).val.card)) :=
  (alignedCappedBaseKeyEquiv sites cap).trans <|
    (Equiv.sigmaCongrLeft' masks).trans <|
      (Equiv.sigmaCongrRight labels).trans finSigmaFinEquiv

/-- Positional ranking of words on an ordered list of sites. -/
def alignedWordRank {A : Type*} {q : ℕ} (digit : A ≃ Fin q) :
    (n : ℕ) → (Fin n → A) ≃ Fin (q ^ n)
  | 0 => (Equiv.ofUnique (Fin 0 → A) (Fin 1)).trans (finCongr (by simp))
  | n + 1 =>
    (Fin.consEquiv (fun _ : Fin (n + 1) => A)).symm.trans <|
      (Equiv.prodComm _ _).trans <|
        ((alignedWordRank digit n).prodCongr digit).trans <|
          finProdFinEquiv.trans (finCongr (Nat.pow_succ q n).symm)

/-- Base-four ranking of ordinary labels on an ordered list of sites. -/
def alignedLabelRank (n : ℕ) : (Fin n → Bool × Bool) ≃ Fin (4 ^ n) :=
  alignedWordRank ((finTwoEquiv.symm.prodCongr finTwoEquiv.symm).trans finProdFinEquiv) n

/-- Rank capped bases from a ranked mask family and an ordering of the
ordinary sites of each mask. Label ranks use base four. -/
def alignedCappedBaseRank {I G : Type*} [Fintype I] [DecidableEq I] {M : ℕ}
    (sites : G → Finset I) (cap : G → ℕ)
    (masks : {mask : Finset I // ∀ group, ((sites group).filter (· ∈ mask)).card ≤ cap group}
      ≃ Fin M)
    (ordinary : ∀ j : Fin M, {i : I // i ∉ (masks.symm j).val} ≃
      Fin (Fintype.card I - (masks.symm j).val.card)) :
    {base // AlignedBaseWithinCaps sites cap base} ≃
      Fin (∑ j : Fin M, 4 ^ (Fintype.card I - (masks.symm j).val.card)) :=
  alignedCappedBaseBlockRank sites cap masks fun j =>
    (Equiv.arrowCongr (ordinary j) (Equiv.refl _)).trans (alignedLabelRank _)

/-- Number the ordinary sites of a private mask in their ambient order. -/
def alignedOrdinarySiteRank {I : Type*} [Fintype I] [LinearOrder I] (mask : Finset I) :
    {i : I // i ∉ mask} ≃ Fin (Fintype.card I - mask.card) :=
  (Equiv.subtypeEquivRight (fun i => (Finset.mem_compl : i ∈ maskᶜ ↔ i ∉ mask).symm)).trans
    ((maskᶜ).orderIsoOfFin (Finset.card_compl mask)).symm.toEquiv

/-- Rank the labels in the ambient order of the sites, leaving only the mask
ranking as input. -/
def alignedOrderedCappedBaseRank {I G : Type*} [Fintype I] [LinearOrder I] {M : ℕ}
    (sites : G → Finset I) (cap : G → ℕ)
    (masks : {mask : Finset I // ∀ group, ((sites group).filter (· ∈ mask)).card ≤ cap group}
      ≃ Fin M) :
    {base // AlignedBaseWithinCaps sites cap base} ≃
      Fin (∑ j : Fin M, 4 ^ (Fintype.card I - (masks.symm j).val.card)) :=
  alignedCappedBaseRank sites cap masks fun j => alignedOrdinarySiteRank (masks.symm j).val

/-- Mask codes are the binary membership words in ambient site order. -/
def alignedMaskCode {I : Type*} [Fintype I] [LinearOrder I] :
    Finset I ≃ Fin (2 ^ Fintype.card I) :=
  let membership : Finset I ≃ (I → Bool) :=
    { toFun := fun mask i => decide (i ∈ mask)
      invFun := fun bits => Finset.univ.filter (fun i => bits i = true)
      left_inv := by intro mask; ext i; simp
      right_inv := by intro bits; funext i; cases h : bits i <;> simp [h] }
  let ordered : I ≃ Fin (Fintype.card I) :=
    (Equiv.subtypeUnivEquiv (p := fun i : I => i ∈ (Finset.univ : Finset I))
      (fun _ => Finset.mem_univ _)).symm.trans
      ((Finset.univ.orderIsoOfFin Finset.card_univ).symm.toEquiv)
  membership.trans <|
    (Equiv.arrowCongr ordered (Equiv.refl Bool)).trans
      (alignedWordRank finTwoEquiv.symm _)

/-- The valid binary mask codes, in the order used to assign base blocks. -/
def alignedCappedMaskCodes {I G : Type*} [Fintype I] [LinearOrder I]
    (sites : G → Finset I) (cap : G → ℕ)
    [DecidablePred (fun mask : Finset I =>
      ∀ group, ((sites group).filter (· ∈ mask)).card ≤ cap group)] :
    Finset (Fin (2 ^ Fintype.card I)) :=
  Finset.univ.filter fun code =>
    ∀ group, ((sites group).filter (· ∈ alignedMaskCode.symm code)).card ≤ cap group

def alignedCappedMaskRank {I G : Type*} [Fintype I] [LinearOrder I]
    (sites : G → Finset I) (cap : G → ℕ)
    [DecidablePred (fun mask : Finset I =>
      ∀ group, ((sites group).filter (· ∈ mask)).card ≤ cap group)] :
    {mask : Finset I // ∀ group, ((sites group).filter (· ∈ mask)).card ≤ cap group} ≃
      Fin (alignedCappedMaskCodes sites cap).card :=
  (alignedMaskCode.subtypeEquiv (by
    intro mask
    simp [alignedCappedMaskCodes])).trans
    (((alignedCappedMaskCodes sites cap).orderIsoOfFin rfl).symm.toEquiv)

/-- The number of bases owned by a code. Rejected codes own an empty block. -/
def alignedMaskBlockSize {I G : Type*} [Fintype I] [LinearOrder I]
    (sites : G → Finset I) (cap : G → ℕ)
    [DecidablePred (fun mask : Finset I =>
      ∀ group, ((sites group).filter (· ∈ mask)).card ≤ cap group)]
    (code : Fin (2 ^ Fintype.card I)) : ℕ :=
  let mask := alignedMaskCode.symm code
  if ∀ group, ((sites group).filter (· ∈ mask)).card ≤ cap group then
    4 ^ (Fintype.card I - mask.card)
  else 0

/-- Scan the block sizes once and store the offsets for indexed access. -/
def alignedBlockOffsets {m : ℕ} (size : Fin m → ℕ) : Vector ℕ (m + 1) :=
  ⟨((List.ofFn size).scanl (· + ·) 0).toArray, by simp⟩

@[simp] theorem alignedBlockOffsets_zero {m : ℕ} (size : Fin m → ℕ) :
    (alignedBlockOffsets size).get 0 = 0 := by
  change ((List.ofFn size).scanl (· + ·) 0)[0]'(by simp) = 0
  exact List.getElem_scanl_zero

theorem alignedBlockOffsets_succ {m : ℕ} (size : Fin m → ℕ) (i : Fin m) :
    (alignedBlockOffsets size).get i.succ =
      (alignedBlockOffsets size).get i.castSucc + size i := by
  change ((List.ofFn size).scanl (· + ·) 0)[i.val + 1]'(by simp) =
    ((List.ofFn size).scanl (· + ·) 0)[i.val]'(by simp) + size i
  simpa using
    (List.getElem_succ_scanl (f := (· + ·)) (b := 0) (l := List.ofFn size)
      (i := i.val) (by simp))

theorem alignedBlockOffsets_eq_sum {m : ℕ} (size : Fin m → ℕ) (i : Fin (m + 1)) :
    (alignedBlockOffsets size).get i =
      ∑ j : Fin i.val, size (Fin.castLE (Nat.le_of_lt_succ i.isLt) j) := by
  induction i using Fin.induction with
  | zero =>
    rw [alignedBlockOffsets_zero]
    change 0 = ∑ j : Fin 0, size (Fin.castLE (Nat.zero_le m) j)
    simp
  | succ i ih =>
    rw [alignedBlockOffsets_succ, ih]
    change _ = ∑ j : Fin (i.val + 1), size (Fin.castLE _ j)
    rw [Fin.sum_univ_castSucc]
    rfl

theorem alignedBlockOffsets_address {m : ℕ} {size : Fin m → ℕ}
    (slot : Σ i : Fin m, Fin (size i)) :
    (finSigmaFinEquiv slot).val =
      (alignedBlockOffsets size).get slot.1.castSucc + slot.2.val := by
  rw [finSigmaFinEquiv_apply, alignedBlockOffsets_eq_sum]
  rfl

/-- Scanning every binary mask uses at most as many entries as the base
blocks themselves, since the empty private mask contributes all ordinary words. -/
theorem alignedMaskScan_le_blocks {I G : Type*} [Fintype I] [LinearOrder I]
    (sites : G → Finset I) (cap : G → ℕ)
    [DecidablePred (fun mask : Finset I =>
      ∀ group, ((sites group).filter (· ∈ mask)).card ≤ cap group)] :
    2 ^ Fintype.card I ≤ ∑ code, alignedMaskBlockSize sites cap code := by
  let emptyCode := alignedMaskCode (∅ : Finset I)
  have hsize : alignedMaskBlockSize sites cap emptyCode = 4 ^ Fintype.card I := by
    simp [alignedMaskBlockSize, emptyCode]
  calc
    _ ≤ 4 ^ Fintype.card I := Nat.pow_le_pow_left (by decide) _
    _ = alignedMaskBlockSize sites cap emptyCode := hsize.symm
    _ ≤ _ := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ emptyCode)

/-- Represent a capped base as a binary mask code and a position within its
block. An invalid mask has an empty block, so decoding always gives a valid base. -/
def alignedCappedBaseOffsetKey {I G : Type*} [Fintype I] [LinearOrder I]
    (sites : G → Finset I) (cap : G → ℕ)
    [DecidablePred (fun mask : Finset I =>
      ∀ group, ((sites group).filter (· ∈ mask)).card ≤ cap group)] :
    {base // AlignedBaseWithinCaps sites cap base} ≃
      Σ code : Fin (2 ^ Fintype.card I), Fin (alignedMaskBlockSize sites cap code) :=
  let valid := fun code : Fin (2 ^ Fintype.card I) =>
    ∀ group, ((sites group).filter (· ∈ alignedMaskCode.symm code)).card ≤ cap group
  let maskEquiv :
      {mask : Finset I // ∀ group, ((sites group).filter (· ∈ mask)).card ≤ cap group} ≃
        Subtype valid :=
    alignedMaskCode.subtypeEquiv (by intro mask; simp)
  (alignedCappedBaseKeyEquiv sites cap).trans <|
    (Equiv.sigmaCongrLeft' maskEquiv).trans <|
      (Equiv.sigmaCongrRight fun code : Subtype valid =>
        ((Equiv.arrowCongr (alignedOrdinarySiteRank (alignedMaskCode.symm code.val))
          (Equiv.refl _)).trans (alignedLabelRank _)).trans
          (finCongr (m := alignedMaskBlockSize sites cap code.val) (by
            exact (if_pos code.property).symm))).trans <|
        Equiv.sigmaSubtypeEquivOfSubset (fun code => Fin (alignedMaskBlockSize sites cap code))
          valid (by
          intro code pos
          by_contra h
          have hsize : alignedMaskBlockSize sites cap code = 0 := by
            exact if_neg h
          exact (Fin.cast hsize pos).elim0)

/-- Forward dense addressing using a cached offset array. -/
def alignedBlockAddress {m : ℕ} (offsets : Vector ℕ (m + 1)) {size : Fin m → ℕ}
    (slot : Σ i : Fin m, Fin (size i))
    (h : offsets = alignedBlockOffsets size) : Fin (∑ i, size i) :=
  ⟨offsets.get slot.1.castSucc + slot.2.val, by
    rw [h, ← alignedBlockOffsets_address slot]
    exact (finSigmaFinEquiv slot).isLt⟩

theorem alignedBlockAddress_roundTrip {m : ℕ} {size : Fin m → ℕ}
    (offsets : Vector ℕ (m + 1)) (h : offsets = alignedBlockOffsets size)
    (slot : Σ i : Fin m, Fin (size i)) :
    finSigmaFinEquiv.symm (alignedBlockAddress offsets slot h) = slot := by
  have he : alignedBlockAddress offsets slot h = finSigmaFinEquiv slot :=
    Fin.ext (h.symm ▸ (alignedBlockOffsets_address slot).symm)
  rw [he, Equiv.symm_apply_apply]

private theorem alignedBlockProbe_step {width subwidth reads : ℕ}
    (hwide : 1 < width) (hhalf : subwidth ≤ (width + 1) / 2)
    (hreads : ∀ bits : ℕ, subwidth ≤ 2 ^ bits → reads ≤ bits) :
    ∀ bits : ℕ, width ≤ 2 ^ bits → reads + 1 ≤ bits := by
  intro bits hb
  cases bits with
  | zero => simp at hb; omega
  | succ bits =>
    rw [Nat.pow_succ] at hb
    have hs : subwidth ≤ 2 ^ bits := by omega
    exact Nat.succ_le_succ (hreads bits hs)

/-- Binary search for the half-open offset interval containing an address,
with the number of midpoint reads. On equality the search goes right. -/
def alignedFindBlockCounted {m : ℕ} (offsets : Vector ℕ (m + 1)) (address : ℕ)
    (lo hi : Fin (m + 1)) (hlo : offsets.get lo ≤ address)
    (hhi : address < offsets.get hi) (horder : lo.val < hi.val) :
    {result : Fin m × ℕ // (offsets.get result.1.castSucc ≤ address ∧
      address < offsets.get result.1.succ) ∧
      ∀ bits : ℕ, hi.val - lo.val ≤ 2 ^ bits → result.2 ≤ bits} :=
  if hadj : lo.val + 1 = hi.val then
    let code : Fin m := ⟨lo.val, by omega⟩
    have he : code.succ = hi := Fin.ext hadj
    ⟨(code, 0), ⟨hlo, he ▸ hhi⟩, fun _ _ => Nat.zero_le _⟩
  else
    let mid : Fin (m + 1) := ⟨(lo.val + hi.val) / 2, by omega⟩
    if hm : offsets.get mid ≤ address then
      let found := alignedFindBlockCounted offsets address mid hi hm hhi (by dsimp [mid]; omega)
      ⟨(found.val.1, found.val.2 + 1), found.property.1,
        alignedBlockProbe_step (by omega) (by dsimp [mid]; omega) found.property.2⟩
    else
      let found := alignedFindBlockCounted offsets address lo mid hlo
        (Nat.lt_of_not_ge hm) (by dsimp [mid]; omega)
      ⟨(found.val.1, found.val.2 + 1), found.property.1,
        alignedBlockProbe_step (by omega) (by dsimp [mid]; omega) found.property.2⟩
termination_by hi.val - lo.val
decreasing_by all_goals omega

/-- A decoder for binary masks over `N` sites reads at most `N` midpoints. -/
theorem alignedFindBlockCounted_mask_bound (N : ℕ)
    (offsets : Vector ℕ (2 ^ N + 1)) (address : ℕ)
    (hlo : offsets.get 0 ≤ address) (hhi : address < offsets.get (Fin.last (2 ^ N)))
    (horder : (0 : Fin (2 ^ N + 1)).val < (Fin.last (2 ^ N)).val) :
    (alignedFindBlockCounted offsets address 0 (Fin.last (2 ^ N)) hlo hhi horder).val.2 ≤ N := by
  apply (alignedFindBlockCounted offsets address 0 (Fin.last (2 ^ N)) hlo hhi horder).property.2
  change 2 ^ N - 0 ≤ 2 ^ N
  omega

def alignedFindBlock {m : ℕ} (offsets : Vector ℕ (m + 1)) (address : ℕ)
    (lo hi : Fin (m + 1)) (hlo : offsets.get lo ≤ address)
    (hhi : address < offsets.get hi) (horder : lo.val < hi.val) :
    {code : Fin m // offsets.get code.castSucc ≤ address ∧ address < offsets.get code.succ} :=
  let found := alignedFindBlockCounted offsets address lo hi hlo hhi horder
  ⟨found.val.1, found.property.1⟩

theorem alignedBlockOffsets_last {m : ℕ} (size : Fin m → ℕ) :
    (alignedBlockOffsets size).get (Fin.last m) = ∑ i, size i := by
  rw [alignedBlockOffsets_eq_sum]
  rfl

def alignedBlockDecode {m : ℕ} {size : Fin m → ℕ} (offsets : Vector ℕ (m + 1))
    (h : offsets = alignedBlockOffsets size) (address : Fin (∑ i, size i)) :
    Σ i : Fin m, Fin (size i) :=
  have hlo : offsets.get 0 ≤ address.val := by rw [h, alignedBlockOffsets_zero]; omega
  have hhi : address.val < offsets.get (Fin.last m) := by
    rw [h, alignedBlockOffsets_last]
    exact address.isLt
  have hm : 0 < m := by
    by_contra hn
    have he : (0 : Fin (m + 1)) = Fin.last m := Fin.ext (by simp; omega)
    rw [he] at hlo
    omega
  let code := alignedFindBlock offsets address.val 0 (Fin.last m) hlo hhi hm
  ⟨code.val, ⟨address.val - offsets.get code.val.castSucc, by
    have he : offsets.get code.val.succ = offsets.get code.val.castSucc + size code.val := by
      exact congrArg (fun v : Vector ℕ (m + 1) => v.get code.val.succ) h |>.trans
        ((alignedBlockOffsets_succ size code.val).trans
          (congrArg (fun v : Vector ℕ (m + 1) => v.get code.val.castSucc + size code.val) h).symm)
    have hl := code.property.1
    have hh := code.property.2
    omega⟩⟩

theorem alignedBlockDecode_eq {m : ℕ} {size : Fin m → ℕ} (offsets : Vector ℕ (m + 1))
    (h : offsets = alignedBlockOffsets size) (address : Fin (∑ i, size i)) :
    alignedBlockDecode offsets h address = finSigmaFinEquiv.symm address := by
  apply finSigmaFinEquiv.injective
  rw [Equiv.apply_symm_apply]
  apply Fin.ext
  rw [alignedBlockOffsets_address, ← h]
  unfold alignedBlockDecode
  dsimp only
  exact Nat.add_sub_of_le (alignedFindBlock _ _ _ _ _ _ _).property.1

/-- Rank capped bases through the cached mask offsets and decode through the
same dense block partition. -/
def alignedCappedBaseOffsetRank {I G : Type*} [Fintype I] [LinearOrder I]
    (sites : G → Finset I) (cap : G → ℕ)
    [DecidablePred (fun mask : Finset I =>
      ∀ group, ((sites group).filter (· ∈ mask)).card ≤ cap group)]
    (offsets : Vector ℕ (2 ^ Fintype.card I + 1))
    (h : offsets = alignedBlockOffsets (alignedMaskBlockSize sites cap)) :
    {base // AlignedBaseWithinCaps sites cap base} ≃ Fin (∑ code, alignedMaskBlockSize sites cap code) :=
  let slots := alignedCappedBaseOffsetKey sites cap
  let dense : (Σ code, Fin (alignedMaskBlockSize sites cap code)) ≃
      Fin (∑ code, alignedMaskBlockSize sites cap code) :=
    { toFun := fun slot => alignedBlockAddress offsets slot h
      invFun := alignedBlockDecode offsets h
      left_inv := by
        intro slot
        rw [alignedBlockDecode_eq]
        exact alignedBlockAddress_roundTrip offsets h slot
      right_inv := by
        intro address
        rw [alignedBlockDecode_eq]
        apply finSigmaFinEquiv.symm.injective
        exact alignedBlockAddress_roundTrip offsets h (finSigmaFinEquiv.symm address) }
  slots.trans dense

/-- The concrete offset rank discharges the address assumptions of the
compressed table. -/
theorem alignedCappedStarTable_correct {I G R : Type*} [Fintype I] [LinearOrder I]
    [AddCommMonoid R] (sites : G → Finset I) (cap : G → ℕ)
    [DecidablePred (fun mask : Finset I =>
      ∀ group, ((sites group).filter (· ∈ mask)).card ≤ cap group)]
    [DecidablePred (AlignedBaseWithinCaps sites cap)]
    (baseValue : (I → Option (Bool × Bool)) → R)
    (j : Fin ((∑ code, alignedMaskBlockSize sites cap code) * (Fintype.card I + 1))) :
    let offsets := alignedBlockOffsets (alignedMaskBlockSize sites cap)
    let ranking := alignedCappedBaseOffsetRank sites cap offsets rfl
    let bases := fun k => (ranking.symm k).val
    let fallback : {base // AlignedBaseWithinCaps sites cap base} :=
      ⟨fun _ => some (false, false), by intro group; simp⟩
    let lookup := fun base =>
      if h : AlignedBaseWithinCaps sites cap base then ranking ⟨base, h⟩ else ranking fallback
    (alignedStarTable (alignedStarSlotState bases) (alignedStarSlotAddr lookup)
      baseValue (Fintype.card I)).get j = alignedStarValue (alignedStarSlotState bases j) baseValue :=
  alignedStarSlotTable_correct_of_ranking sites cap
    (alignedCappedBaseOffsetRank sites cap (alignedBlockOffsets _) rfl) baseValue j

/-- The total number of blocks' slots is bounded by the full five-letter
base alphabet, since the rank is a bijection on the capped subtype. -/
theorem alignedMaskBlocks_le_five_pow {I G : Type*} [Fintype I] [LinearOrder I]
    (sites : G → Finset I) (cap : G → ℕ)
    [DecidablePred (fun mask : Finset I =>
      ∀ group, ((sites group).filter (· ∈ mask)).card ≤ cap group)] :
    (∑ code, alignedMaskBlockSize sites cap code) ≤ 5 ^ Fintype.card I := by
  let ranking := alignedCappedBaseOffsetRank sites cap (alignedBlockOffsets _) rfl
  have hc := Nat.card_le_card_of_injective
    (fun base : {base // AlignedBaseWithinCaps sites cap base} => base.val) Subtype.val_injective
  rw [Nat.card_congr ranking, Nat.card_fin] at hc
  simpa [Nat.card_eq_fintype_card, Fintype.card_fun] using hc

theorem alignedBlockOffsets_le_total {m : ℕ} (size : Fin m → ℕ) (i : Fin (m + 1)) :
    (alignedBlockOffsets size).get i ≤ ∑ code, size code := by
  have hm : Monotone (alignedBlockOffsets size).get := Fin.monotone_iff_le_succ.mpr (by
    intro code
    rw [alignedBlockOffsets_succ]
    exact Nat.le_add_right _ _)
  rw [← alignedBlockOffsets_last]
  exact hm (Fin.le_last i)

/-- Every flattened high-box slot address fits within four bits per site. -/
theorem alignedCappedStarSlot_word_bound {I G : Type*} [Fintype I] [LinearOrder I]
    (sites : G → Finset I) (cap : G → ℕ)
    [DecidablePred (fun mask : Finset I =>
      ∀ group, ((sites group).filter (· ∈ mask)).card ≤ cap group)]
    (slot : Fin ((∑ code, alignedMaskBlockSize sites cap code) * (Fintype.card I + 1))) :
    slot.val < 2 ^ (4 * Fintype.card I) := by
  have hsites (n : ℕ) : n + 1 ≤ 2 ^ n := by
    induction n with
    | zero => decide
    | succ n ih =>
      rw [Nat.pow_succ]
      omega
  apply slot.isLt.trans_le
  calc
    _ ≤ 5 ^ Fintype.card I * 2 ^ Fintype.card I :=
      Nat.mul_le_mul (alignedMaskBlocks_le_five_pow sites cap) (hsites _)
    _ = 10 ^ Fintype.card I := (Nat.mul_pow 5 2 _).symm
    _ ≤ 16 ^ Fintype.card I := Nat.pow_le_pow_left (by decide) _
    _ = 2 ^ (4 * Fintype.card I) := (Nat.pow_mul 2 4 _).symm

/-- Prefix totals include the terminal offset, so allow one bit beyond the
three bits per site that bound the five-letter base count. -/
theorem alignedCappedMaskOffset_word_bound {I G : Type*} [Fintype I] [LinearOrder I]
    (sites : G → Finset I) (cap : G → ℕ)
    [DecidablePred (fun mask : Finset I =>
      ∀ group, ((sites group).filter (· ∈ mask)).card ≤ cap group)]
    (i : Fin (2 ^ Fintype.card I + 1)) :
    (alignedBlockOffsets (alignedMaskBlockSize sites cap)).get i < 2 ^ (3 * Fintype.card I + 1) := by
  calc
    _ ≤ _ := alignedBlockOffsets_le_total _ _
    _ ≤ 5 ^ Fintype.card I := alignedMaskBlocks_le_five_pow sites cap
    _ ≤ 8 ^ Fintype.card I := Nat.pow_le_pow_left (by decide) _
    _ = 2 ^ (3 * Fintype.card I) := (Nat.pow_mul 2 3 _).symm
    _ < _ := by rw [Nat.pow_succ]; have hp := Nat.two_pow_pos (3 * Fintype.card I); omega

/-- A layer contains one slot per base. When a count exceeds the private
site count, the state is unchanged and its value is read from the previous layer. -/
def alignedStarBaseLayerStep {I R : Type*} [Fintype I] [LinearOrder I] [AddCommMonoid R]
    {S : ℕ} (bases : Fin S → I → Option (Bool × Bool))
    (lookup : (I → Option (Bool × Bool)) → Fin S)
    (n : ℕ) (prev : Vector R S) : Vector R S :=
    Vector.ofFn fun j =>
      if hn : n + 1 ≤ (alignedBasePrivateSites (bases j)).card then
        let word := alignedStarRestore (bases j) (n+1)
        have hs : (alignedStarSites word).Nonempty := Finset.card_pos.mp (by
          rw [(alignedStarRestore_spec (bases j) (n+1)).2.2, min_eq_left hn]
          omega)
        let i := (alignedStarSites word).max' hs
        ∑ label : Option (Bool × Bool),
          prev.get (lookup (alignedStarBase (Function.update word i (some label))))
      else prev.get j

def alignedStarBaseLayer {I R : Type*} [Fintype I] [LinearOrder I] [AddCommMonoid R]
    {S : ℕ} (bases : Fin S → I → Option (Bool × Bool))
    (lookup : (I → Option (Bool × Bool)) → Fin S)
    (baseValue : (I → Option (Bool × Bool)) → R) : ℕ → Vector R S
  | 0 => Vector.ofFn fun j => baseValue (bases j)
  | n+1 => alignedStarBaseLayerStep bases lookup n (alignedStarBaseLayer bases lookup baseValue n)

theorem alignedStarBaseLayer_correct {I R : Type*} [Fintype I] [LinearOrder I] [AddCommMonoid R]
    {S : ℕ} (bases : Fin S → I → Option (Bool × Bool))
    (lookup : (I → Option (Bool × Bool)) → Fin S)
    (baseValue : (I → Option (Bool × Bool)) → R)
    (hlookup : ∀ j n (hs : (alignedStarSites (alignedStarRestore (bases j) (n+1))).Nonempty)
      (label : Option (Bool × Bool)),
      let word := alignedStarRestore (bases j) (n+1)
      let child := Function.update word ((alignedStarSites word).max' hs) (some label)
      bases (lookup (alignedStarBase child)) = alignedStarBase child)
    (n : ℕ) (j : Fin S) :
    (alignedStarBaseLayer bases lookup baseValue n).get j =
      alignedStarValue (alignedStarRestore (bases j) n) baseValue := by
  induction n generalizing j with
  | zero =>
    rw [alignedStarBaseLayer, alignedVector_get_ofFn,
      alignedStarValue_base _ _ (by simp [(alignedStarRestore_spec (bases j) 0).2.2]),
      (alignedStarRestore_spec (bases j) 0).2.1]
  | succ n ih =>
    rw [alignedStarBaseLayer, alignedStarBaseLayerStep, alignedVector_get_ofFn]
    dsimp only
    split
    · rename_i hn
      let word := alignedStarRestore (bases j) (n+1)
      have hw := alignedStarRestore_spec (bases j) (n+1)
      have hr : (alignedStarSites word).card = n+1 := hw.2.2.trans (min_eq_left hn)
      have hs : (alignedStarSites word).Nonempty := Finset.card_pos.mp (by omega)
      let i := (alignedStarSites word).max' hs
      have hi := (mem_alignedStarSites word i).mp (Finset.max'_mem _ _)
      rw [alignedStarValue_recurrence _ _ i hi, ← Fintype.sum_option
        (fun label => alignedStarValue (Function.update word i (some label)) baseValue)]
      apply Finset.sum_congr rfl
      intro label _
      let child := Function.update word i (some label)
      have hc : (alignedStarSites child).card = n := by
        have hd := alignedLastStar_child_decreases word hs label
        dsimp only at hd
        change (alignedStarSites child).card + 1 = _ at hd
        omega
      have he : alignedStarRestore (bases (lookup (alignedStarBase child))) n = child := by
        have hb : bases (lookup (alignedStarBase child)) = alignedStarBase child :=
          hlookup j n hs label
        exact (congrArg (fun base => alignedStarRestore base n) hb).trans <|
          (congrArg (alignedStarRestore (alignedStarBase child)) hc.symm).trans <|
            alignedStarRestore_roundTrip child (alignedLastStar_child_ordered word hw.1 hs label)
      exact (ih _).trans (congrArg (fun w => alignedStarValue w baseValue) he)
    · rename_i hn
      rw [ih]
      congr 1
      apply alignedStarBase_count_injective
        (alignedStarRestore_spec (bases j) n).1 (alignedStarRestore_spec (bases j) (n+1)).1
      · rw [(alignedStarRestore_spec (bases j) n).2.1, (alignedStarRestore_spec (bases j) (n+1)).2.1]
      · rw [(alignedStarRestore_spec (bases j) n).2.2, (alignedStarRestore_spec (bases j) (n+1)).2.2]
        omega

theorem alignedStarBaseLayer_correct_of_caps
    {I G R : Type*} [Fintype I] [LinearOrder I] [AddCommMonoid R] {S : ℕ}
    (sites : G → Finset I) (cap : G → ℕ)
    (bases : Fin S → I → Option (Bool × Bool))
    (lookup : (I → Option (Bool × Bool)) → Fin S)
    (hbases : ∀ k, AlignedBaseWithinCaps sites cap (bases k))
    (hlookup : ∀ base, AlignedBaseWithinCaps sites cap base → bases (lookup base) = base)
    (baseValue : (I → Option (Bool × Bool)) → R) (n : ℕ) (j : Fin S) :
    (alignedStarBaseLayer bases lookup baseValue n).get j =
      alignedStarValue (alignedStarRestore (bases j) n) baseValue := by
  apply alignedStarBaseLayer_correct
  intro k level hs label
  let word := alignedStarRestore (bases k) (level+1)
  let i := (alignedStarSites word).max' hs
  have hi : word i = none := (mem_alignedStarSites word i).mp (Finset.max'_mem _ _)
  have hbase : alignedStarBase word = bases k := (alignedStarRestore_spec _ _).2.1
  apply hlookup
  intro group
  exact (alignedStarChild_privateCap word (sites group) i hi label).trans
    (by rw [hbase]; exact hbases _ group)

/-- Materialize each layer once and keep it available by its star count. -/
def alignedStarBaseLayers {I R : Type*} [Fintype I] [LinearOrder I] [AddCommMonoid R]
    {S : ℕ} (bases : Fin S → I → Option (Bool × Bool))
    (lookup : (I → Option (Bool × Bool)) → Fin S)
    (baseValue : (I → Option (Bool × Bool)) → R) :
    (n : ℕ) → Vector (Vector R S) (n + 1)
  | 0 => Vector.singleton (alignedStarBaseLayer bases lookup baseValue 0)
  | n+1 =>
    let layers := alignedStarBaseLayers bases lookup baseValue n
    let prev := layers.get (Fin.last n)
    layers.push (alignedStarBaseLayerStep bases lookup n prev)

theorem alignedStarBaseLayers_get {I R : Type*} [Fintype I] [LinearOrder I] [AddCommMonoid R]
    {S : ℕ} (bases : Fin S → I → Option (Bool × Bool))
    (lookup : (I → Option (Bool × Bool)) → Fin S)
    (baseValue : (I → Option (Bool × Bool)) → R)
    (n : ℕ) (k : Fin (n + 1)) :
    (alignedStarBaseLayers bases lookup baseValue n).get k =
      alignedStarBaseLayer bases lookup baseValue k.val := by
  induction n with
  | zero =>
    have hk : k = 0 := Fin.ext (by simp)
    subst k
    rfl
  | succ n ih =>
    refine Fin.lastCases ?_ (fun j => ?_) k
    · rw [alignedStarBaseLayers]
      change ((alignedStarBaseLayers bases lookup baseValue n).push _)[n + 1] = _
      rw [Vector.getElem_push_eq, ih]
      rfl
    · rw [alignedStarBaseLayers]
      change ((alignedStarBaseLayers bases lookup baseValue n).push _)[j.val] = _
      rw [Vector.getElem_push_lt j.isLt]
      exact ih j

/-- Query a saved layer by the actual number of stars, then by the base index. -/
theorem alignedStarBaseLayers_query {I G R : Type*} [Fintype I] [LinearOrder I]
    [AddCommMonoid R] {S : ℕ}
    (sites : G → Finset I) (cap : G → ℕ)
    (bases : Fin S → I → Option (Bool × Bool))
    (lookup : (I → Option (Bool × Bool)) → Fin S)
    (hbases : ∀ k, AlignedBaseWithinCaps sites cap (bases k))
    (hlookup : ∀ base, AlignedBaseWithinCaps sites cap base → bases (lookup base) = base)
    (baseValue : (I → Option (Bool × Bool)) → R)
    (word : AlignedStarWord I) (hordered : AlignedStarsBeforePrivate word)
    (hcaps : AlignedBaseWithinCaps sites cap (alignedStarBase word)) :
    let layer : Fin (Fintype.card I + 1) :=
      ⟨(alignedStarSites word).card, Nat.lt_succ_of_le (Finset.card_le_univ _)⟩
    ((alignedStarBaseLayers bases lookup baseValue (Fintype.card I)).get layer).get
      (lookup (alignedStarBase word)) = alignedStarValue word baseValue := by
  dsimp only
  rw [alignedStarBaseLayers_get,
    alignedStarBaseLayer_correct_of_caps sites cap bases lookup hbases hlookup,
    hlookup _ hcaps, alignedStarRestore_roundTrip word hordered]

/-- The saved-layer query uses the concrete cached offset rank for both
building the layers and locating the requested base. -/
theorem alignedCappedStarBaseLayers_query {I G R : Type*} [Fintype I] [LinearOrder I]
    [AddCommMonoid R] (sites : G → Finset I) (cap : G → ℕ)
    [DecidablePred (fun mask : Finset I =>
      ∀ group, ((sites group).filter (· ∈ mask)).card ≤ cap group)]
    [DecidablePred (AlignedBaseWithinCaps sites cap)]
    (baseValue : (I → Option (Bool × Bool)) → R)
    (word : AlignedStarWord I) (hordered : AlignedStarsBeforePrivate word)
    (hcaps : AlignedBaseWithinCaps sites cap (alignedStarBase word)) :
    let offsets := alignedBlockOffsets (alignedMaskBlockSize sites cap)
    let ranking := alignedCappedBaseOffsetRank sites cap offsets rfl
    let bases := fun k => (ranking.symm k).val
    let fallback : {base // AlignedBaseWithinCaps sites cap base} :=
      ⟨fun _ => some (false, false), by intro group; simp⟩
    let lookup := fun base =>
      if h : AlignedBaseWithinCaps sites cap base then ranking ⟨base, h⟩ else ranking fallback
    let layer : Fin (Fintype.card I + 1) :=
      ⟨(alignedStarSites word).card, Nat.lt_succ_of_le (Finset.card_le_univ _)⟩
    ((alignedStarBaseLayers bases lookup baseValue (Fintype.card I)).get layer).get
      (ranking ⟨alignedStarBase word, hcaps⟩) = alignedStarValue word baseValue := by
  dsimp only
  let ranking := alignedCappedBaseOffsetRank sites cap (alignedBlockOffsets _) rfl
  let fallback : {base // AlignedBaseWithinCaps sites cap base} :=
    ⟨fun _ => some (false, false), by intro group; simp⟩
  let lookup := fun base =>
    if h : AlignedBaseWithinCaps sites cap base then ranking ⟨base, h⟩ else ranking fallback
  have hlookup (base) (h : AlignedBaseWithinCaps sites cap base) :
      (ranking.symm (lookup base)).val = base := by simp [lookup, h]
  have hquery := alignedStarBaseLayers_query sites cap (fun k => (ranking.symm k).val) lookup
    (fun k => (ranking.symm k).property) hlookup baseValue word hordered hcaps
  simpa only [lookup, dif_pos hcaps] using hquery

/-- Upper bound on previous-layer reads in the saved-layer evaluator.
Every nonzero layer reads five children or copies one previous slot. -/
theorem alignedStarBaseLayers_reads_le {I : Type*} [Fintype I] {S : ℕ}
    (bases : Fin S → I → Option (Bool × Bool)) (n : ℕ) :
    (∑ level : Fin n, ∑ j : Fin S,
      (if level.val + 1 ≤ (alignedBasePrivateSites (bases j)).card then
        Fintype.card (Option (Bool × Bool)) else 1)) ≤ 5 * (n * S) := by
  calc
    _ ≤ ∑ _ : Fin n, ∑ _ : Fin S, 5 := by
      apply Finset.sum_le_sum
      intro level _
      apply Finset.sum_le_sum
      intro j _
      split <;> simp
    _ = _ := by simp [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]

/-- The base of a high box has ordinary labels exactly on the anchors.
Every other site is initially private or starred. -/
theorem alignedBoxStarBase_ordinarySites {I : Type*} [Fintype I] [LinearOrder I] {t : ℕ}
    (box : AlignedHighBoxKey I t) :
    ordinaryLeafSites (alignedStarBase (alignedBoxStarWord box)) = box.1.val := by
  ext i
  simp only [ordinaryLeafSites, Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases hi : i ∈ box.1.val
  · simp [alignedStarBase, alignedBoxStarWord, hi]
  · by_cases hbefore : (box.1.val.filter (· ≤ i)).Nonempty <;>
      simp [alignedStarBase, alignedBoxStarWord, hi, hbefore]

theorem alignedBoxStarBase_privateCard {I : Type*} [Fintype I] [LinearOrder I] {t : ℕ}
    (box : AlignedHighBoxKey I t) :
    (alignedBasePrivateSites (alignedStarBase (alignedBoxStarWord box))).card = Fintype.card I - t := by
  have he : alignedBasePrivateSites (alignedStarBase (alignedBoxStarWord box)) = box.1.valᶜ := by
    ext i
    rw [mem_alignedBasePrivateSites, Finset.mem_compl, ← alignedBoxStarBase_ordinarySites box]
    cases h : alignedStarBase (alignedBoxStarWord box) i <;> simp [ordinaryLeafSites, h]
  rw [he, Finset.card_compl, box.1.property]

/-- All high boxes can query the saved table for the global private-site
cap induced by the threshold. -/
theorem alignedHighBox_sum_savedLayers {I R : Type*} [Fintype I] [LinearOrder I]
    [AddCommMonoid R] (t : ℕ) (value : (I → Option (Bool × Bool)) → R)
    {S : ℕ} (bases : Fin S → I → Option (Bool × Bool))
    (lookup : (I → Option (Bool × Bool)) → Fin S)
    (hbases : ∀ k, (alignedBasePrivateSites (bases k)).card ≤ Fintype.card I - t)
    (hlookup : ∀ base, (alignedBasePrivateSites base).card ≤ Fintype.card I - t →
      bases (lookup base) = base) :
    let layers := alignedStarBaseLayers bases lookup value (Fintype.card I)
    (∑ leaf : {leaf : I → Option (Bool × Bool) // t ≤ (ordinaryLeafSites leaf).card}, value leaf.val) =
      ∑ box : AlignedHighBoxKey I t,
        let word := alignedBoxStarWord box
        let layer : Fin (Fintype.card I + 1) :=
          ⟨(alignedStarSites word).card, Nat.lt_succ_of_le (Finset.card_le_univ _)⟩
        (layers.get layer).get (lookup (alignedStarBase word)) := by
  dsimp only
  rw [alignedHighBox_sum_values]
  apply Finset.sum_congr rfl
  intro box _
  exact (alignedStarBaseLayers_query
    (fun _ : Unit => (Finset.univ : Finset I)) (fun _ => Fintype.card I - t)
    bases lookup (fun k _ => hbases k) (fun base h => hlookup base (h ()))
    value (alignedBoxStarWord box) (alignedBoxStarWord_ordered box)
    (fun _ => (alignedBoxStarBase_privateCard box).le)).symm

/-- Evaluate the high part with the global private cap, using the same
cached base ranking during table construction and all box queries. -/
def alignedHighSavedSum {I R : Type*} [Fintype I] [LinearOrder I] [AddCommMonoid R]
    (t : ℕ) (value : (I → Option (Bool × Bool)) → R) : R :=
  let sites := fun _ : Unit => (Finset.univ : Finset I)
  let cap := fun _ : Unit => Fintype.card I - t
  let offsets := alignedBlockOffsets (alignedMaskBlockSize sites cap)
  let ranking := alignedCappedBaseOffsetRank sites cap offsets rfl
  let bases := fun j => (ranking.symm j).val
  let fallback : {base // AlignedBaseWithinCaps sites cap base} :=
    ⟨fun _ => some (false, false), by intro group; simp [sites]⟩
  let lookup := fun base =>
    if h : (alignedBasePrivateSites base).card ≤ Fintype.card I - t then
      ranking ⟨base, fun _ => h⟩ else ranking fallback
  let layers := alignedStarBaseLayers bases lookup value (Fintype.card I)
  ∑ box : AlignedHighBoxKey I t,
    let word := alignedBoxStarWord box
    let layer : Fin (Fintype.card I + 1) :=
      ⟨(alignedStarSites word).card, Nat.lt_succ_of_le (Finset.card_le_univ _)⟩
    (layers.get layer).get (lookup (alignedStarBase word))

theorem alignedHighSavedSum_correct {I R : Type*} [Fintype I] [LinearOrder I] [AddCommMonoid R]
    (t : ℕ) (value : (I → Option (Bool × Bool)) → R) :
    alignedHighSavedSum t value =
      ∑ leaf : {leaf : I → Option (Bool × Bool) // t ≤ (ordinaryLeafSites leaf).card}, value leaf.val := by
  unfold alignedHighSavedSum
  dsimp only
  symm
  apply alignedHighBox_sum_savedLayers
  · intro k
    exact ((alignedCappedBaseOffsetRank _ _ _ rfl).symm k).property ()
  · intro base hb
    rw [dif_pos hb, Equiv.symm_apply_apply]

theorem alignedLowHighSaved_split {I R : Type*} [Fintype I] [LinearOrder I] [AddCommMonoid R]
    (t : ℕ) (value : (I → Option (Bool × Bool)) → R) :
    (∑ leaf, value leaf) =
      (∑ leaf ∈ Finset.univ.filter (fun leaf => (ordinaryLeafSites leaf).card < t), value leaf) +
        alignedHighSavedSum t value := by
  rw [alignedHighSavedSum_correct, alignedHighBox_sum_values]
  exact alignedLowHigh_split t value

/-- Exact number of base slots under a single global private-site cap. -/
theorem alignedGlobalMaskBlocks_eq_choose {I : Type*} [Fintype I] [LinearOrder I]
    (p : ℕ) :
    (∑ code, alignedMaskBlockSize (fun _ : Unit => (Finset.univ : Finset I)) (fun _ => p) code) =
      ∑ j ∈ Finset.range (p + 1), (Fintype.card I).choose j * 4 ^ (Fintype.card I - j) := by
  let small := (Finset.univ : Finset (Finset I)).filter (fun mask => mask.card ≤ p)
  have hreindex :
      (∑ code, alignedMaskBlockSize (fun _ : Unit => (Finset.univ : Finset I)) (fun _ => p) code) =
        ∑ mask ∈ small, 4 ^ (Fintype.card I - mask.card) := by
    rw [show (∑ code, alignedMaskBlockSize (fun _ : Unit => (Finset.univ : Finset I)) (fun _ => p) code) =
        ∑ mask : Finset I, alignedMaskBlockSize (fun _ : Unit => (Finset.univ : Finset I))
          (fun _ => p) (alignedMaskCode mask) from
      (Fintype.sum_equiv alignedMaskCode _ _ (fun _ => rfl)).symm]
    dsimp only [small]
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro mask _
    simp [alignedMaskBlockSize]
  rw [hreindex]
  have hmap : ∀ mask ∈ small, mask.card ∈ Finset.range (p + 1) := fun _ h =>
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp h).2)
  rw [← Finset.sum_fiberwise_of_maps_to hmap]
  apply Finset.sum_congr rfl
  intro j hj
  have hjp := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  have he : small.filter (fun mask => mask.card = j) =
      (Finset.univ : Finset I).powersetCard j := by
    ext mask
    simp only [small, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powersetCard,
      Finset.subset_univ]
    exact ⟨And.right, fun h => ⟨h.symm ▸ hjp, h⟩⟩
  rw [he]
  calc
    _ = ∑ _ ∈ (Finset.univ : Finset I).powersetCard j, 4 ^ (Fintype.card I - j) := by
      apply Finset.sum_congr rfl
      intro mask hm
      rw [(Finset.mem_powersetCard.mp hm).2]
    _ = _ := by simp [Finset.card_powersetCard]

/-- In the increasing part of the weighted binomial row, the last
admissible mask size bounds every summand in the global cap count. -/
theorem alignedWeightedChoose_mono {N j p : ℕ} (hjp : j ≤ p) (hp : 5 * p ≤ N + 1) :
    N.choose j * 4 ^ (N - j) ≤ N.choose p * 4 ^ (N - p) := by
  have hstep (k : ℕ) (hk : 5 * (k + 1) ≤ N + 1) :
      N.choose k * 4 ^ (N - k) ≤ N.choose (k+1) * 4 ^ (N - (k+1)) := by
    have hn : k + 1 ≤ N := by omega
    have hexp : N - k = (N - (k + 1)) + 1 := by omega
    rw [hexp, Nat.pow_succ]
    rw [show N.choose k * (4 ^ (N - (k+1)) * 4) =
      (N.choose k * 4) * 4 ^ (N - (k+1)) by ac_rfl]
    apply Nat.mul_le_mul_right
    apply Nat.le_of_mul_le_mul_right (c := k + 1)
    · calc
        (N.choose k * 4) * (k+1) = N.choose k * (4 * (k+1)) := by ac_rfl
        _ ≤ N.choose k * (N-k) := Nat.mul_le_mul_left _ (by omega)
        _ = N.choose (k+1) * (k+1) := (Nat.choose_succ_right_eq N k).symm
    · omega
  induction p with
  | zero =>
    have hj : j = 0 := by omega
    subst j
    exact le_rfl
  | succ p ih =>
    by_cases hj : j ≤ p
    · exact (ih hj (by omega)).trans (hstep p hp)
    · have he : j = p + 1 := by omega
      subst j
      exact le_rfl

theorem alignedGlobalMaskBlocks_le_cutoff {I : Type*} [Fintype I] [LinearOrder I]
    (p : ℕ) (hp : 5 * p ≤ Fintype.card I + 1) :
    (∑ code, alignedMaskBlockSize (fun _ : Unit => (Finset.univ : Finset I)) (fun _ => p) code) ≤
      (p + 1) * ((Fintype.card I).choose p * 4 ^ (Fintype.card I - p)) := by
  rw [alignedGlobalMaskBlocks_eq_choose]
  calc
    _ ≤ ∑ _ ∈ Finset.range (p + 1), (Fintype.card I).choose p * 4 ^ (Fintype.card I - p) := by
      apply Finset.sum_le_sum
      intro j hj
      exact alignedWeightedChoose_mono (Nat.le_of_lt_succ (Finset.mem_range.mp hj)) hp
    _ = _ := by simp

theorem alignedGlobalMaskBlocks_ge_cutoff {I : Type*} [Fintype I] [LinearOrder I]
    (p : ℕ) :
    (Fintype.card I).choose p * 4 ^ (Fintype.card I - p) ≤
      ∑ code, alignedMaskBlockSize (fun _ : Unit => (Finset.univ : Finset I)) (fun _ => p) code := by
  rw [alignedGlobalMaskBlocks_eq_choose]
  exact Finset.single_le_sum (f := fun j => (Fintype.card I).choose j * 4 ^ (Fintype.card I - j))
    (fun _ _ => Nat.zero_le _)
    (Finset.mem_range.mpr (Nat.lt_succ_self p))

/-- Strengthening the cap tests can only shrink the allocation. -/
theorem alignedMaskBlockSize_le_of_imp {I G H : Type*} [Fintype I] [LinearOrder I]
    (sites : G → Finset I) (cap : G → ℕ) (otherSites : H → Finset I) (otherCap : H → ℕ)
    [DecidablePred (fun mask : Finset I =>
      ∀ group, ((sites group).filter (· ∈ mask)).card ≤ cap group)]
    [DecidablePred (fun mask : Finset I =>
      ∀ group, ((otherSites group).filter (· ∈ mask)).card ≤ otherCap group)]
    (himp : ∀ mask : Finset I, (∀ group, ((sites group).filter (· ∈ mask)).card ≤ cap group) →
      ∀ group, ((otherSites group).filter (· ∈ mask)).card ≤ otherCap group)
    (code : Fin (2 ^ Fintype.card I)) :
    alignedMaskBlockSize sites cap code ≤ alignedMaskBlockSize otherSites otherCap code := by
  unfold alignedMaskBlockSize
  dsimp only
  split
  · rename_i hv
    rw [if_pos (himp _ hv)]
  · exact Nat.zero_le _

/-- Regional caps over a cover of the sites imply the sum of those caps
as a global cap, including when some regions overlap. -/
theorem alignedMask_card_le_sum_caps {I G : Type*} [DecidableEq I] [Fintype G]
    (sites : G → Finset I) (cap : G → ℕ) (mask : Finset I)
    (hcover : ∀ i ∈ mask, ∃ group, i ∈ sites group)
    (hcap : ∀ group, ((sites group).filter (· ∈ mask)).card ≤ cap group) :
    mask.card ≤ ∑ group, cap group := by
  have hsub : mask ⊆ Finset.univ.biUnion (fun group => (sites group).filter (· ∈ mask)) := by
    intro i hi
    obtain ⟨group, hg⟩ := hcover i hi
    exact Finset.mem_biUnion.mpr ⟨group, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hg, hi⟩⟩
  exact (Finset.card_le_card hsub).trans
    (Finset.card_biUnion_le.trans (Finset.sum_le_sum (fun group _ => hcap group)))

/-- Bound the regional allocation by a single weighted binomial term
whenever the combined cap lies on the increasing part of the row. -/
theorem alignedRegionalMaskBlocks_le_cutoff {I G : Type*} [Fintype I] [LinearOrder I] [Fintype G]
    (sites : G → Finset I) (cap : G → ℕ)
    [DecidablePred (fun mask : Finset I =>
      ∀ group, ((sites group).filter (· ∈ mask)).card ≤ cap group)]
    (hcover : ∀ i, ∃ group, i ∈ sites group)
    (hp : 5 * (∑ group, cap group) ≤ Fintype.card I + 1) :
    let p := ∑ group, cap group
    (∑ code, alignedMaskBlockSize sites cap code) ≤
      (p + 1) * ((Fintype.card I).choose p * 4 ^ (Fintype.card I - p)) := by
  dsimp only
  apply le_trans _ (alignedGlobalMaskBlocks_le_cutoff (I := I) _ hp)
  apply Finset.sum_le_sum
  intro code _
  apply alignedMaskBlockSize_le_of_imp
  intro mask hm _
  have hcard := alignedMask_card_le_sum_caps sites cap mask (fun i _ => hcover i) hm
  simpa using hcard

/-- A global cap can be imposed alongside any regional caps. The additional
constraints preserve the global upper bound even when the regional caps
alone would give a weaker bound. -/
theorem alignedRegionalAndGlobalMaskBlocks_le_cutoff
    {I G : Type*} [Fintype I] [LinearOrder I]
    (sites : G → Finset I) (cap : G → ℕ) (p : ℕ)
    [DecidablePred (fun mask : Finset I => ∀ group : Option G,
      ((group.elim Finset.univ sites).filter (· ∈ mask)).card ≤ group.elim p cap)]
    (hp : 5 * p ≤ Fintype.card I + 1) :
    (∑ code, alignedMaskBlockSize (fun group : Option G => group.elim Finset.univ sites)
      (fun group => group.elim p cap) code) ≤
        (p + 1) * ((Fintype.card I).choose p * 4 ^ (Fintype.card I - p)) := by
  apply le_trans _ (alignedGlobalMaskBlocks_le_cutoff (I := I) p hp)
  apply Finset.sum_le_sum
  intro code _
  apply alignedMaskBlockSize_le_of_imp
  intro mask hm _
  exact hm none

/-- The integer redistribution weight has no rounding error. -/
theorem alignedRedistribution_weight_exact {a d H : ℕ} (ha : a ≤ d) (hd : d ≤ H) :
    H.factorial / d.choose a * d.choose a = H.factorial := by
  apply Nat.div_mul_cancel
  have hdiv : d.choose a ∣ d.factorial :=
    ⟨a.factorial * (d-a).factorial, by
      rw [← Nat.mul_assoc, Nat.choose_mul_factorial_mul_factorial ha]⟩
  exact hdiv.trans (Nat.factorial_dvd_factorial hd)

/-- Redistributing to order `a` and summing all intermediate descendants
recovers the high contributions multiplied by the common factorial.
For one fixed terminal word, subsets record the sites already resolved by
each compatible intermediate word. -/
theorem alignedRedistribution_sum {I : Type*} [DecidableEq I] (privateSites : Finset I)
    (a t : ℕ) (hat : a ≤ t) (value : Finset I → ℤ) :
    (∑ b ∈ privateSites.powersetCard a,
      ∑ u ∈ privateSites.powerset.filter (fun u => t ≤ u.card),
        if b ⊆ u then ((privateSites.card.factorial / u.card.choose a : ℕ) : ℤ) * value u else 0) =
      (privateSites.card.factorial : ℤ) *
        ∑ u ∈ privateSites.powerset.filter (fun u => t ≤ u.card), value u := by
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u hu
  have hus := Finset.mem_powerset.mp (Finset.mem_filter.mp hu).1
  have htu := (Finset.mem_filter.mp hu).2
  have hf : (privateSites.powersetCard a).filter (· ⊆ u) = u.powersetCard a := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_powersetCard]
    exact ⟨fun ⟨hb, hsub⟩ => ⟨hsub, hb.2⟩,
      fun ⟨hsub, hb⟩ => ⟨⟨hsub.trans hus, hb⟩, hsub⟩⟩
  rw [← Finset.sum_filter, hf, Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul]
  have hweight := alignedRedistribution_weight_exact (hat.trans htu) (Finset.card_le_card hus)
  have hcast : (u.card.choose a : ℤ) *
      ((privateSites.card.factorial / u.card.choose a : ℕ) : ℤ) =
        (privateSites.card.factorial : ℤ) := by
    exact_mod_cast (Nat.mul_comm _ _).trans hweight
  rw [← mul_assoc, hcast]

/-- Descendants retain every ordinary label already fixed by their ancestor. -/
def AlignedDescends {I : Type*} (base terminal : I → Option (Bool × Bool)) : Prop :=
  ∀ i label, base i = some label → terminal i = some label

/-- Within one terminal descendant, the resolved sites determine all labels
of a compatible intermediate descendant. -/
def alignedIntermediateDescendantEquiv {I : Type*} [Fintype I] [DecidableEq I]
    (terminal : I → Option (Bool × Bool)) (a : ℕ) :
    {base // (ordinaryLeafSites base).card = a ∧ AlignedDescends base terminal} ≃
      ↥((ordinaryLeafSites terminal).powersetCard a) where
  toFun base := ⟨ordinaryLeafSites base.val, Finset.mem_powersetCard.mpr ⟨by
    intro i hi
    cases h : base.val i with
    | none => simp [ordinaryLeafSites, h] at hi
    | some label => simp [ordinaryLeafSites, base.property.2 i label h],
    base.property.1⟩⟩
  invFun mask :=
    let base := fun i => if i ∈ mask.val then terminal i else none
    have h := Finset.mem_powersetCard.mp mask.property
    have hsites : ordinaryLeafSites base = mask.val := by
      ext i
      by_cases hi : i ∈ mask.val
      · have ht := h.1 hi
        simpa [ordinaryLeafSites, base, hi] using ht
      · simp [ordinaryLeafSites, base, hi]
    ⟨base, hsites ▸ h.2, by
      intro i label hi
      by_cases hm : i ∈ mask.val
      · simpa [base, hm] using hi
      · simp [base, hm] at hi⟩
  left_inv base := by
    apply Subtype.ext
    funext i
    cases h : base.val i with
    | none => simp [ordinaryLeafSites, h]
    | some label => simp [ordinaryLeafSites, h, base.property.2 i label h]
  right_inv mask := by
    apply Subtype.ext
    ext i
    have h := Finset.mem_powersetCard.mp mask.property
    by_cases hi : i ∈ mask.val
    · have ht := h.1 hi
      simpa [ordinaryLeafSites, hi] using ht
    · simp [ordinaryLeafSites, hi]

theorem alignedIntermediateDescendant_card {I : Type*} [Fintype I] [DecidableEq I]
    (terminal : I → Option (Bool × Bool)) (a : ℕ) :
    Nat.card {base // (ordinaryLeafSites base).card = a ∧ AlignedDescends base terminal} =
      (ordinaryLeafSites terminal).card.choose a := by
  rw [Nat.card_congr (alignedIntermediateDescendantEquiv terminal a),
    Nat.card_eq_fintype_card, Fintype.card_coe, Finset.card_powersetCard]

open Classical in
/-- Exact redistribution on labeled descendants, with the query's private
sites as the coordinate type. The query's fixed labels are implicit. -/
theorem alignedLabeledRedistribution_sum {I : Type*} [Fintype I] [DecidableEq I]
    (a t : ℕ) (hat : a ≤ t) (value : (I → Option (Bool × Bool)) → ℤ) :
    (∑ b : I → Option (Bool × Bool),
      ∑ u ∈ Finset.univ.filter (fun u => t ≤ (ordinaryLeafSites u).card),
        if (ordinaryLeafSites b).card = a ∧ AlignedDescends b u then
          (( (Fintype.card I).factorial / (ordinaryLeafSites u).card.choose a : ℕ) : ℤ) * value u
        else 0) =
      ((Fintype.card I).factorial : ℤ) *
        ∑ u ∈ Finset.univ.filter (fun u => t ≤ (ordinaryLeafSites u).card), value u := by
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u hu
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hcard := alignedIntermediateDescendant_card u a
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at hcard
  rw [hcard]
  have hweight := alignedRedistribution_weight_exact (hat.trans (Finset.mem_filter.mp hu).2)
    (Finset.card_le_univ (ordinaryLeafSites u))
  have hcast : ((ordinaryLeafSites u).card.choose a : ℤ) *
      (((Fintype.card I).factorial / (ordinaryLeafSites u).card.choose a : ℕ) : ℤ) =
        ((Fintype.card I).factorial : ℤ) := by
    exact_mod_cast (Nat.mul_comm _ _).trans hweight
  rw [← mul_assoc, hcast]

/-- Star only the private positions in the processed set. -/
def alignedZetaWord {I : Type*} [DecidableEq I] (processed : Finset I)
    (base : I → Option (Bool × Bool)) : AlignedStarWord I :=
  fun i => if i ∈ processed ∧ base i = none then none else some (base i)

/-- The coordinate update retains the private contribution and adds its four
ordinary children. Ordinary entries are copied. -/
def alignedZetaStep {I R : Type*} [DecidableEq I] [AddCommMonoid R]
    (i : I) (values : (I → Option (Bool × Bool)) → R) (base : I → Option (Bool × Bool)) : R :=
  if base i = none then
    values base + ∑ label : Bool × Bool, values (Function.update base i (some label))
  else values base

private theorem alignedZetaWord_insert_update {I : Type*} [DecidableEq I]
    (processed : Finset I) (i : I) (hi : i ∉ processed)
    (base : I → Option (Bool × Bool))
    (label : Option (Bool × Bool)) :
    Function.update (alignedZetaWord (insert i processed) base) i (some label) =
      alignedZetaWord processed (Function.update base i label) := by
  funext j
  by_cases hj : j = i
  · subst j
    simp [alignedZetaWord, hi]
  · simp [alignedZetaWord, Finset.mem_insert, hj]

theorem alignedZetaStep_spec {I R : Type*} [Fintype I] [DecidableEq I] [AddCommMonoid R]
    (processed : Finset I) (i : I) (hi : i ∉ processed)
    (value : (I → Option (Bool × Bool)) → R) (base : I → Option (Bool × Bool)) :
    alignedZetaStep i (fun b => alignedStarValue (alignedZetaWord processed b) value) base =
      alignedStarValue (alignedZetaWord (insert i processed) base) value := by
  by_cases hb : base i = none
  · have hs : alignedZetaWord (insert i processed) base i = none := by
      simp [alignedZetaWord, hb]
    rw [alignedStarValue_recurrence _ _ i hs]
    simp only [alignedZetaStep, if_pos hb]
    have he : Function.update base i none = base := by
      rw [← hb, Function.update_eq_self]
    rw [alignedZetaWord_insert_update processed i hi base none, he]
    congr 1
    apply Finset.sum_congr rfl
    intro label _
    rw [alignedZetaWord_insert_update processed i hi base]
  · rw [alignedZetaStep, if_neg hb]
    congr 1
    funext j
    by_cases hj : j = i
    · subst j
      simp [alignedZetaWord, hb]
    · simp [alignedZetaWord, Finset.mem_insert, hj]

/-- Perform one materialized table pass for each coordinate in the schedule. -/
def alignedZetaTable {I R : Type*} [DecidableEq I] [AddCommMonoid R] {S : ℕ}
    (bases : Fin S → I → Option (Bool × Bool))
    (lookup : (I → Option (Bool × Bool)) → Fin S)
    (value : (I → Option (Bool × Bool)) → R) : List I → Vector R S
  | [] => Vector.ofFn fun j => value (bases j)
  | i :: rest =>
    let previous := alignedZetaTable bases lookup value rest
    Vector.ofFn fun j => alignedZetaStep i (fun b => previous.get (lookup b)) (bases j)

theorem alignedZetaTable_correct {I R : Type*} [Fintype I] [DecidableEq I] [AddCommMonoid R]
    {S : ℕ} (bases : Fin S → I → Option (Bool × Bool))
    (lookup : (I → Option (Bool × Bool)) → Fin S)
    (hbase : ∀ j, bases (lookup (bases j)) = bases j)
    (hchild : ∀ j i (label : Bool × Bool),
      let child := Function.update (bases j) i (some label)
      bases (lookup child) = child)
    (value : (I → Option (Bool × Bool)) → R) (schedule : List I) (hs : schedule.Nodup)
    (j : Fin S) :
    (alignedZetaTable bases lookup value schedule).get j =
      alignedStarValue (alignedZetaWord schedule.toFinset (bases j)) value := by
  induction schedule generalizing j with
  | nil =>
    rw [alignedZetaTable, alignedVector_get_ofFn]
    have hz : (alignedStarSites (alignedZetaWord ([] : List I).toFinset (bases j))).card = 0 := by
      simp [alignedStarSites, alignedZetaWord]
    rw [alignedStarValue_base _ _ hz]
    rfl
  | cons i rest ih =>
    have hn := List.nodup_cons.mp hs
    rw [alignedZetaTable, alignedVector_get_ofFn, List.toFinset_cons,
      ← alignedZetaStep_spec rest.toFinset i (by simpa using hn.1)]
    have he := ih hn.2
    unfold alignedZetaStep
    simp only [he, hbase, hchild]

theorem alignedZetaWord_univ_expansion {I : Type*} [Fintype I] [DecidableEq I]
    (base terminal : I → Option (Bool × Bool)) :
    AlignedStarExpansion (alignedZetaWord Finset.univ base) terminal ↔
      AlignedDescends base terminal := by
  constructor
  · intro h i label hi
    exact h i (some label) (by simp [alignedZetaWord, hi])
  · intro h i label hi
    cases hb : base i with
    | none => simp [alignedZetaWord, hb] at hi
    | some v =>
      have he : some v = label := by simpa [alignedZetaWord, hb] using hi
      exact (h i v hb).trans he

open Classical in
/-- After all coordinates have been processed, each table entry sums the
input values on the descendants of its base. -/
theorem alignedZetaTable_descendant_sum
    {I R : Type*} [Fintype I] [DecidableEq I] [AddCommMonoid R] {S : ℕ}
    (bases : Fin S → I → Option (Bool × Bool))
    (lookup : (I → Option (Bool × Bool)) → Fin S)
    (hbase : ∀ j, bases (lookup (bases j)) = bases j)
    (hchild : ∀ j i (label : Bool × Bool),
      let child := Function.update (bases j) i (some label)
      bases (lookup child) = child)
    (value : (I → Option (Bool × Bool)) → R)
    (schedule : List I) (hs : schedule.Nodup) (hall : schedule.toFinset = Finset.univ)
    (j : Fin S) :
    (alignedZetaTable bases lookup value schedule).get j =
      ∑ u ∈ Finset.univ.filter (AlignedDescends (bases j)), value u := by
  rw [alignedZetaTable_correct bases lookup hbase hchild value schedule hs, hall]
  unfold alignedStarValue
  congr 1
  ext u
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, alignedZetaWord_univ_expansion]

/-- Ordinary updates can only remove private positions from any region. -/
theorem alignedBaseWithinCaps_update {I G : Type*} [DecidableEq I]
    (sites : G → Finset I) (cap : G → ℕ) (base : I → Option (Bool × Bool))
    (h : AlignedBaseWithinCaps sites cap base) (i : I) (label : Bool × Bool) :
    AlignedBaseWithinCaps sites cap (Function.update base i (some label)) := by
  intro group
  refine (Finset.card_le_card ?_).trans (h group)
  intro k hk
  obtain ⟨hsite, hprivate⟩ := Finset.mem_filter.mp hk
  have hne : k ≠ i := by
    intro he
    subst k
    simp at hprivate
  exact Finset.mem_filter.mpr ⟨hsite, by simpa [Function.update_of_ne hne] using hprivate⟩

/-- Run all coordinate passes on the ranked capped base table. -/
def alignedCappedZetaTable {I G R : Type*} [Fintype I] [LinearOrder I] [AddCommMonoid R]
    (sites : G → Finset I) (cap : G → ℕ)
    [DecidablePred (fun mask : Finset I =>
      ∀ group, ((sites group).filter (· ∈ mask)).card ≤ cap group)]
    [DecidablePred (AlignedBaseWithinCaps sites cap)]
    (value : (I → Option (Bool × Bool)) → R) :
    Vector R (∑ code, alignedMaskBlockSize sites cap code) :=
  let offsets := alignedBlockOffsets (alignedMaskBlockSize sites cap)
  let ranking := alignedCappedBaseOffsetRank sites cap offsets rfl
  let fallback : {base // AlignedBaseWithinCaps sites cap base} :=
    ⟨fun _ => some (false, false), by intro group; simp⟩
  let lookup := fun base =>
    if h : AlignedBaseWithinCaps sites cap base then ranking ⟨base, h⟩ else ranking fallback
  alignedZetaTable (fun k => (ranking.symm k).val) lookup value Finset.univ.sort

open Classical in
theorem alignedCappedZetaTable_correct
    {I G R : Type*} [Fintype I] [LinearOrder I] [AddCommMonoid R]
    (sites : G → Finset I) (cap : G → ℕ)
    [DecidablePred (fun mask : Finset I =>
      ∀ group, ((sites group).filter (· ∈ mask)).card ≤ cap group)]
    [DecidablePred (AlignedBaseWithinCaps sites cap)]
    (value : (I → Option (Bool × Bool)) → R)
    (j : Fin (∑ code, alignedMaskBlockSize sites cap code)) :
    let ranking := alignedCappedBaseOffsetRank sites cap (alignedBlockOffsets _) rfl
    let base := (ranking.symm j).val
    (alignedCappedZetaTable sites cap value).get j =
      ∑ u ∈ Finset.univ.filter (AlignedDescends base), value u := by
  unfold alignedCappedZetaTable
  dsimp only
  apply alignedZetaTable_descendant_sum
  · intro k
    rw [dif_pos ((alignedCappedBaseOffsetRank sites cap _ rfl).symm k).property,
      Equiv.symm_apply_apply]
  · intro k i label
    have hc := alignedBaseWithinCaps_update sites cap _
      ((alignedCappedBaseOffsetRank sites cap _ rfl).symm k).property i label
    dsimp only
    rw [dif_pos hc, Equiv.symm_apply_apply]
  · exact Finset.sort_nodup _ (· ≤ ·)
  · simp

/-- Seed only terminal orders at or above the cutoff and apply the exact
integer redistribution weight before the coordinate passes. -/
def alignedRedistributionSeed {I : Type*} [Fintype I]
    (a t : ℕ) (value : (I → Option (Bool × Bool)) → ℤ) (word : I → Option (Bool × Bool)) : ℤ :=
  let d := (ordinaryLeafSites word).card
  if t ≤ d then (((Fintype.card I).factorial / d.choose a : ℕ) : ℤ) * value word else 0

open Classical in
theorem alignedCappedRedistribution_entry
    {I G : Type*} [Fintype I] [LinearOrder I]
    (sites : G → Finset I) (cap : G → ℕ)
    [DecidablePred (fun mask : Finset I =>
      ∀ group, ((sites group).filter (· ∈ mask)).card ≤ cap group)]
    [DecidablePred (AlignedBaseWithinCaps sites cap)]
    (a t : ℕ) (value : (I → Option (Bool × Bool)) → ℤ)
    (j : Fin (∑ code, alignedMaskBlockSize sites cap code)) :
    let ranking := alignedCappedBaseOffsetRank sites cap (alignedBlockOffsets _) rfl
    let base := (ranking.symm j).val
    (alignedCappedZetaTable sites cap (alignedRedistributionSeed a t value)).get j =
      ∑ u ∈ Finset.univ.filter (fun u => AlignedDescends base u ∧ t ≤ (ordinaryLeafSites u).card),
        (((Fintype.card I).factorial / (ordinaryLeafSites u).card.choose a : ℕ) : ℤ) * value u := by
  dsimp only
  rw [alignedCappedZetaTable_correct]
  unfold alignedRedistributionSeed
  rw [← Finset.sum_filter, Finset.filter_filter]

open Classical in
/-- Aggregating the concrete redistribution table at the target order
recovers the factorial-scaled high total. The cap hypothesis is needed
only for the bases that this query actually reads. -/
theorem alignedCappedRedistribution_sum
    {I G : Type*} [Fintype I] [LinearOrder I]
    (sites : G → Finset I) (cap : G → ℕ)
    [DecidablePred (fun mask : Finset I =>
      ∀ group, ((sites group).filter (· ∈ mask)).card ≤ cap group)]
    [DecidablePred (AlignedBaseWithinCaps sites cap)]
    (a t : ℕ) (hat : a ≤ t) (value : (I → Option (Bool × Bool)) → ℤ)
    (hcaps : ∀ base, (ordinaryLeafSites base).card = a → AlignedBaseWithinCaps sites cap base) :
    let ranking := alignedCappedBaseOffsetRank sites cap (alignedBlockOffsets _) rfl
    let table := alignedCappedZetaTable sites cap (alignedRedistributionSeed a t value)
    (∑ b : I → Option (Bool × Bool),
      if hb : (ordinaryLeafSites b).card = a then table.get (ranking ⟨b, hcaps b hb⟩) else 0) =
      ((Fintype.card I).factorial : ℤ) *
        ∑ u ∈ Finset.univ.filter (fun u => t ≤ (ordinaryLeafSites u).card), value u := by
  dsimp only
  rw [← alignedLabeledRedistribution_sum a t hat value]
  apply Finset.sum_congr rfl
  intro b _
  split
  · rename_i hb
    rw [alignedCappedRedistribution_entry]
    simp only [Equiv.symm_apply_apply, hb, true_and]
    rw [← Finset.sum_filter, Finset.filter_filter]
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_comm]
  · rename_i hb
    simp [hb]

/-- The target-order bases on a query's private coordinates meet the
global cap given by the number of unresolved positions. -/
theorem alignedTargetOrder_withinGlobalCap {I : Type*} [Fintype I] [DecidableEq I]
    (base : I → Option (Bool × Bool)) (a : ℕ) (h : (ordinaryLeafSites base).card = a) :
    AlignedBaseWithinCaps (fun _ : Unit => (Finset.univ : Finset I))
      (fun _ => Fintype.card I - a) base := by
  have he : alignedBasePrivateSites base = (ordinaryLeafSites base)ᶜ := by
    ext i
    rw [mem_alignedBasePrivateSites, Finset.mem_compl]
    cases hi : base i <;> simp [ordinaryLeafSites, hi]
  have hc : (alignedBasePrivateSites base).card = Fintype.card I - a := by
    rw [he, Finset.card_compl, h]
  exact fun _ => hc.le

/-- Enumerate exactly the words of order `a` by their resolved sites and
their four-way labels, using the same key type as the high boxes. -/
def alignedTargetOrderEquiv {I : Type*} [Fintype I] [DecidableEq I] (a : ℕ) :
    {word : I → Option (Bool × Bool) // (ordinaryLeafSites word).card = a} ≃ AlignedHighBoxKey I a where
  toFun word := ⟨⟨ordinaryLeafSites word.val, word.property⟩,
    fun i => (word.val i.val).getD (false, false)⟩
  invFun key :=
    ⟨fun i => if hi : i ∈ key.1.val then some (key.2 ⟨i, hi⟩) else none, by
      have he : ordinaryLeafSites
          (fun i => if hi : i ∈ key.1.val then some (key.2 ⟨i, hi⟩) else none) = key.1.val := by
        ext i
        by_cases hi : i ∈ key.1.val <;> simp [ordinaryLeafSites, hi]
      exact (congrArg Finset.card he).trans key.1.property⟩
  left_inv word := by
    apply Subtype.ext
    funext i
    cases h : word.val i <;> simp [ordinaryLeafSites, h]
  right_inv key := by
    have hm : ordinaryLeafSites
        (fun i => if hi : i ∈ key.1.val then some (key.2 ⟨i, hi⟩) else none) = key.1.val := by
      ext i
      by_cases hi : i ∈ key.1.val <;> simp [ordinaryLeafSites, hi]
    apply Sigma.ext (Subtype.ext hm)
    have hval (a b : Finset I) (hab : a = b)
        (i : {i : I // i ∈ a}) (j : {i : I // i ∈ b}) (h : HEq i j) :
        i.val = j.val := by
      subst b
      exact congrArg Subtype.val (eq_of_heq h)
    apply Function.hfunext
    · exact congrArg (fun mask : Finset I => {i : I // i ∈ mask}) hm
    · intro i j hij
      have he := hval _ _ hm i j hij
      have hj : i.val ∈ key.1.val := he.symm ▸ j.property
      simpa only [dif_pos hj, Option.getD_some, heq_eq_eq] using
        congrArg key.2 (Subtype.ext he : (⟨i.val, hj⟩ : (key.1.val : Type _)) = j)

open Classical in
theorem alignedTargetOrder_sum {I R : Type*} [Fintype I] [DecidableEq I] [AddCommMonoid R]
    (a : ℕ) (value : {word : I → Option (Bool × Bool) // (ordinaryLeafSites word).card = a} → R) :
    (∑ word, value word) = ∑ key, value ((alignedTargetOrderEquiv a).symm key) :=
  Fintype.sum_equiv (alignedTargetOrderEquiv a) _ _ (fun word => by simp)

open Classical in
/-- The redistribution query needs exactly the target-order keys. Each key
supplies a resolved-site set and its labels to the concrete table lookup. -/
theorem alignedCappedRedistribution_keySum
    {I G : Type*} [Fintype I] [LinearOrder I]
    (sites : G → Finset I) (cap : G → ℕ)
    [DecidablePred (fun mask : Finset I =>
      ∀ group, ((sites group).filter (· ∈ mask)).card ≤ cap group)]
    [DecidablePred (AlignedBaseWithinCaps sites cap)]
    (a t : ℕ) (hat : a ≤ t) (value : (I → Option (Bool × Bool)) → ℤ)
    (hcaps : ∀ base, (ordinaryLeafSites base).card = a → AlignedBaseWithinCaps sites cap base) :
    let ranking := alignedCappedBaseOffsetRank sites cap (alignedBlockOffsets _) rfl
    let table := alignedCappedZetaTable sites cap (alignedRedistributionSeed a t value)
    (∑ key : AlignedHighBoxKey I a,
      let base := (alignedTargetOrderEquiv a).symm key
      table.get (ranking ⟨base.val, hcaps base.val base.property⟩)) =
      ((Fintype.card I).factorial : ℤ) *
        ∑ u ∈ Finset.univ.filter (fun u => t ≤ (ordinaryLeafSites u).card), value u := by
  dsimp only
  rw [← alignedTargetOrder_sum a (fun base =>
    (alignedCappedZetaTable sites cap (alignedRedistributionSeed a t value)).get
      (alignedCappedBaseOffsetRank sites cap (alignedBlockOffsets _) rfl
        ⟨base.val, hcaps base.val base.property⟩))]
  have hs := alignedCappedRedistribution_sum sites cap a t hat value hcaps
  dsimp only at hs
  rw [← hs]
  let f := fun b : I → Option (Bool × Bool) =>
    if hb : (ordinaryLeafSites b).card = a then
      (alignedCappedZetaTable sites cap (alignedRedistributionSeed a t value)).get
        (alignedCappedBaseOffsetRank sites cap (alignedBlockOffsets _) rfl
          ⟨b, hcaps b hb⟩)
    else 0
  calc
    _ = ∑ b : {b : I → Option (Bool × Bool) // (ordinaryLeafSites b).card = a}, f b.val := by
      apply Finset.sum_congr rfl
      intro b _
      simp [f, b.property]
    _ = ∑ b ∈ Finset.univ.filter (fun b => (ordinaryLeafSites b).card = a), f b :=
      (Finset.sum_subtype _ (by simp) f).symm
    _ = ∑ b, f b := by
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro b _ hb
      have hn : (ordinaryLeafSites b).card ≠ a := by simpa using hb
      simp [f, hn]

/-- A full descendant is determined by its values on the private sites of
the query. The other coordinates retain the query's ordinary labels. -/
def alignedDescendantEquiv {I : Type*} [Fintype I] [DecidableEq I]
    (query : I → Option (Bool × Bool)) :
    {word // AlignedDescends query word} ≃
      (alignedBasePrivateSites query → Option (Bool × Bool)) where
  toFun word i := word.val i.val
  invFun localWord :=
    ⟨fun i => if h : i ∈ alignedBasePrivateSites query then localWord ⟨i, h⟩ else query i, by
      intro i label hi
      have hn : i ∉ alignedBasePrivateSites query := by
        rw [mem_alignedBasePrivateSites, hi]
        simp
      simp [hn, hi]⟩
  left_inv word := by
    apply Subtype.ext
    funext i
    by_cases h : i ∈ alignedBasePrivateSites query
    · simp [h]
    · have hn := fun hn => h ((mem_alignedBasePrivateSites query i).mpr hn)
      cases hi : query i with
      | none => exact (hn hi).elim
      | some label => simpa only [dif_neg h, hi] using (word.property i label hi).symm
  right_inv localWord := by
    funext i
    simp [i.property]

theorem alignedDescendantEquiv_rel {I : Type*} [Fintype I] [DecidableEq I]
    (query : I → Option (Bool × Bool)) (b u : {word // AlignedDescends query word}) :
    AlignedDescends b.val u.val ↔
      AlignedDescends (alignedDescendantEquiv query b) (alignedDescendantEquiv query u) := by
  constructor
  · intro h i label hi
    exact h i.val label hi
  · intro h i label hi
    by_cases hm : i ∈ alignedBasePrivateSites query
    · exact h ⟨i, hm⟩ label hi
    · have hn := fun hn => hm ((mem_alignedBasePrivateSites query i).mpr hn)
      cases hq : query i with
      | none => exact (hn hq).elim
      | some v => exact (u.property i v hq).trans ((b.property i v hq).symm.trans hi)

/-- The order measured on the private-coordinate word equals the number of
new ordinary sites in the full descendant. -/
theorem alignedDescendantEquiv_order {I : Type*} [Fintype I] [DecidableEq I]
    (query : I → Option (Bool × Bool)) (word : {w // AlignedDescends query w}) :
    (ordinaryLeafSites (alignedDescendantEquiv query word)).card =
      (ordinaryLeafSites word.val).card - (ordinaryLeafSites query).card := by
  let embed : alignedBasePrivateSites query ↪ I := ⟨Subtype.val, Subtype.val_injective⟩
  have he : (ordinaryLeafSites (alignedDescendantEquiv query word)).map embed =
      ordinaryLeafSites word.val \ ordinaryLeafSites query := by
    ext i
    rw [Finset.mem_map, Finset.mem_sdiff]
    have hprivate : i ∈ alignedBasePrivateSites query ↔ i ∉ ordinaryLeafSites query := by
      rw [mem_alignedBasePrivateSites]
      cases h : query i <;> simp [ordinaryLeafSites, h]
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩,
        hprivate.mp j.property⟩
    · rintro ⟨hw, hq⟩
      exact ⟨⟨i, hprivate.mpr hq⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hw).2⟩, rfl⟩
  have hsub : ordinaryLeafSites query ⊆ ordinaryLeafSites word.val := by
    intro i hi
    cases h : query i with
    | none => simp [ordinaryLeafSites, h] at hi
    | some label => simp [ordinaryLeafSites, word.property i label h]
  rw [← Finset.card_map (f := embed), he, Finset.card_sdiff_of_subset hsub]

/-- Queries with the same private-site count and baseline order share this
seed on full words. Its threshold is measured in newly resolved sites. -/
def alignedSharedRedistributionSeed {I : Type*} [Fintype I]
    (privateCount baseline a t : ℕ) (value : (I → Option (Bool × Bool)) → ℤ)
    (word : I → Option (Bool × Bool)) : ℤ :=
  let d := (ordinaryLeafSites word).card - baseline
  if t ≤ d then ((privateCount.factorial / d.choose a : ℕ) : ℤ) * value word else 0

theorem alignedSharedRedistributionSeed_restrict {I : Type*} [Fintype I] [DecidableEq I]
    (query : I → Option (Bool × Bool)) (a t : ℕ) (value : (I → Option (Bool × Bool)) → ℤ)
    (u : {word // AlignedDescends query word}) :
    alignedSharedRedistributionSeed (Fintype.card (alignedBasePrivateSites query))
      (ordinaryLeafSites query).card a t value u.val =
    alignedRedistributionSeed a t (fun localWord =>
      value ((alignedDescendantEquiv query).symm localWord).val) (alignedDescendantEquiv query u) := by
  unfold alignedSharedRedistributionSeed alignedRedistributionSeed
  simp only [alignedDescendantEquiv_order, Equiv.symm_apply_apply]

open Classical in
/-- An entry of the full-word transform agrees with the descendant sum on
the query's private coordinates. -/
theorem alignedSharedRedistribution_descendant_sum {I : Type*}
    [Fintype I] [DecidableEq I]
    (query : I → Option (Bool × Bool)) (a t : ℕ)
    (value : (I → Option (Bool × Bool)) → ℤ) (base : {word // AlignedDescends query word}) :
    (∑ u ∈ Finset.univ.filter (AlignedDescends base.val),
      alignedSharedRedistributionSeed (Fintype.card (alignedBasePrivateSites query))
        (ordinaryLeafSites query).card a t value u) =
    ∑ u ∈ Finset.univ.filter (AlignedDescends (alignedDescendantEquiv query base)),
      alignedRedistributionSeed a t
        (fun localWord => value ((alignedDescendantEquiv query).symm localWord).val) u := by
  let seed := alignedSharedRedistributionSeed (Fintype.card (alignedBasePrivateSites query))
    (ordinaryLeafSites query).card a t value
  let restricted := alignedRedistributionSeed a t
    (fun localWord => value ((alignedDescendantEquiv query).symm localWord).val)
  have hsub : Finset.univ.filter (AlignedDescends base.val) ⊆
      Finset.univ.filter (AlignedDescends query) := by
    intro u hu
    have hb := (Finset.mem_filter.mp hu).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i label hi =>
      hb i label (base.property i label hi)⟩
  change (∑ u ∈ Finset.univ.filter (AlignedDescends base.val), seed u) = _
  calc
    _ = ∑ u ∈ Finset.univ.filter (AlignedDescends query),
        if AlignedDescends base.val u then seed u else 0 := by
      rw [← Finset.sum_filter, Finset.filter_filter]
      apply Finset.sum_congr _ (fun _ _ => rfl)
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun hu => ⟨(Finset.mem_filter.mp (hsub (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hu⟩))).2, hu⟩, And.right⟩
    _ = ∑ u : {u // AlignedDescends query u},
        if AlignedDescends base.val u.val then seed u.val else 0 :=
      Finset.sum_subtype _ (by simp) _
    _ = ∑ u, if AlignedDescends (alignedDescendantEquiv query base) u then restricted u else 0 := by
      apply Fintype.sum_equiv (alignedDescendantEquiv query)
      intro u
      rw [← alignedDescendantEquiv_rel query base u]
      simp only [alignedSharedRedistributionSeed_restrict query a t value u, seed, restricted]
    _ = _ := by rw [Finset.sum_filter]

open Classical in
theorem alignedSharedRedistribution_table_entry {I G : Type*} [Fintype I] [LinearOrder I]
    (sites : G → Finset I) (cap : G → ℕ)
    [DecidablePred (fun mask : Finset I =>
      ∀ group, ((sites group).filter (· ∈ mask)).card ≤ cap group)]
    [DecidablePred (AlignedBaseWithinCaps sites cap)]
    (query : I → Option (Bool × Bool)) (a t : ℕ) (value : (I → Option (Bool × Bool)) → ℤ)
    (base : {word // AlignedDescends query word}) (hc : AlignedBaseWithinCaps sites cap base.val) :
    let ranking := alignedCappedBaseOffsetRank sites cap (alignedBlockOffsets _) rfl
    let seed := alignedSharedRedistributionSeed (Fintype.card (alignedBasePrivateSites query))
      (ordinaryLeafSites query).card a t value
    (alignedCappedZetaTable sites cap seed).get (ranking ⟨base.val, hc⟩) =
      ∑ u ∈ Finset.univ.filter (AlignedDescends (alignedDescendantEquiv query base)),
        alignedRedistributionSeed a t
          (fun localWord => value ((alignedDescendantEquiv query).symm localWord).val) u := by
  dsimp only
  rw [alignedCappedZetaTable_correct, Equiv.symm_apply_apply]
  exact alignedSharedRedistribution_descendant_sum query a t value base

open Classical in
/-- A query reads the shared table at its compatible target-order bases.
The weights depend only on the private count and baseline used to seed
the table. -/
theorem alignedSharedRedistribution_keySum {I G : Type*} [Fintype I] [LinearOrder I]
    (sites : G → Finset I) (cap : G → ℕ)
    [DecidablePred (fun mask : Finset I =>
      ∀ group, ((sites group).filter (· ∈ mask)).card ≤ cap group)]
    [DecidablePred (AlignedBaseWithinCaps sites cap)]
    (query : I → Option (Bool × Bool)) (a t : ℕ) (hat : a ≤ t)
    (value : (I → Option (Bool × Bool)) → ℤ)
    (hc : ∀ key : AlignedHighBoxKey (alignedBasePrivateSites query) a,
      AlignedBaseWithinCaps sites cap
        ((alignedDescendantEquiv query).symm ((alignedTargetOrderEquiv a).symm key).val).val) :
    let ranking := alignedCappedBaseOffsetRank sites cap (alignedBlockOffsets _) rfl
    let H := Fintype.card (alignedBasePrivateSites query)
    let seed := alignedSharedRedistributionSeed H (ordinaryLeafSites query).card a t value
    let table := alignedCappedZetaTable sites cap seed
    (∑ key : AlignedHighBoxKey (alignedBasePrivateSites query) a,
      let base := (alignedDescendantEquiv query).symm ((alignedTargetOrderEquiv a).symm key).val
      table.get (ranking ⟨base.val, hc key⟩)) =
      (H.factorial : ℤ) *
        ∑ u ∈ Finset.univ.filter
          (fun u : alignedBasePrivateSites query → Option (Bool × Bool) =>
            t ≤ (ordinaryLeafSites u).card), value ((alignedDescendantEquiv query).symm u).val := by
  let J := ↥(alignedBasePrivateSites query)
  let localSites := fun _ : Unit => (Finset.univ : Finset J)
  let localCap := fun _ : Unit => Fintype.card J - a
  let localValue := fun word : J → Option (Bool × Bool) =>
    value ((alignedDescendantEquiv query).symm word).val
  have hlocal := alignedCappedRedistribution_keySum localSites localCap a t hat localValue
    (fun b hb => alignedTargetOrder_withinGlobalCap b a hb)
  dsimp only at hlocal ⊢
  refine Eq.trans ?_ hlocal
  apply Finset.sum_congr rfl
  intro key _
  rw [alignedSharedRedistribution_table_entry, alignedCappedRedistribution_entry]
  simp only [Equiv.apply_symm_apply, Equiv.symm_apply_apply]
  unfold alignedRedistributionSeed
  rw [← Finset.sum_filter, Finset.filter_filter]
  rfl

/-- A descendant cannot introduce a private site in any region. -/
theorem alignedDescends_withinCaps {I G : Type*} [DecidableEq I]
    (sites : G → Finset I) (cap : G → ℕ) {query word : I → Option (Bool × Bool)}
    (hq : AlignedBaseWithinCaps sites cap query) (hw : AlignedDescends query word) :
    AlignedBaseWithinCaps sites cap word := by
  intro group
  apply le_trans (Finset.card_le_card _) (hq group)
  intro i hi
  obtain ⟨hs, hp⟩ := Finset.mem_filter.mp hi
  refine Finset.mem_filter.mpr ⟨hs, ?_⟩
  cases he : query i with
  | none => rfl
  | some label => rw [hw i label he] at hp; contradiction

theorem alignedPrivateOrdinary_card_add {I : Type*} [Fintype I] [DecidableEq I]
    (word : I → Option (Bool × Bool)) :
    (alignedBasePrivateSites word).card + (ordinaryLeafSites word).card = Fintype.card I := by
  have he : alignedBasePrivateSites word = (ordinaryLeafSites word)ᶜ := by
    ext i
    rw [mem_alignedBasePrivateSites, Finset.mem_compl]
    cases hi : word i <;> simp [ordinaryLeafSites, hi]
  rw [he, Finset.card_compl, Nat.sub_add_cancel (Finset.card_le_univ _)]

/-- A target-order key fits the shared table with the original regional
caps and a global cap of the query's private count minus the target order. -/
theorem alignedSharedTargetOrder_withinCaps {I G : Type*} [Fintype I] [DecidableEq I]
    (sites : G → Finset I) (cap : G → ℕ)
    (query : I → Option (Bool × Bool)) (hq : AlignedBaseWithinCaps sites cap query)
    (a : ℕ) (key : AlignedHighBoxKey (alignedBasePrivateSites query) a) :
    let p := (alignedBasePrivateSites query).card - a
    let base := (alignedDescendantEquiv query).symm ((alignedTargetOrderEquiv a).symm key).val
    AlignedBaseWithinCaps (fun group : Option G => group.elim Finset.univ sites)
      (fun group => group.elim p cap) base.val := by
  dsimp only
  let localWord := (alignedTargetOrderEquiv a).symm key
  let base := (alignedDescendantEquiv query).symm localWord.val
  have hregional := alignedDescends_withinCaps sites cap hq base.property
  intro group
  cases group with
  | some group => exact hregional group
  | none =>
    have hord := alignedDescendantEquiv_order query base
    rw [show alignedDescendantEquiv query base = localWord.val from
      Equiv.apply_symm_apply _ _, localWord.property] at hord
    have hqa := alignedPrivateOrdinary_card_add query
    have hba := alignedPrivateOrdinary_card_add base.val
    have hpriv : (alignedBasePrivateSites base.val).card ≤ (alignedBasePrivateSites query).card :=
      alignedDescends_withinCaps (fun _ : Unit => Finset.univ)
        (fun _ => (alignedBasePrivateSites query).card) (fun _ => le_rfl) base.property ()
    change (alignedBasePrivateSites base.val).card ≤ (alignedBasePrivateSites query).card - a
    omega

open Classical in
/-- Sum every copied value into the compressed key for its owner group. -/
noncomputable def alignedCompressedOwnerValue {B G R : Type*} {K : G → Type*} [Fintype B]
    [AddCommMonoid R] (copied : G → B → Prop) (key : ∀ g, B → K g) (value : B → R)
    (group : G) (k : K group) : R :=
  ∑ b ∈ Finset.univ.filter (fun b => copied group b ∧ key group b = k), value b

open Classical in
/-- A single selector bit per compressed key suffices whenever it agrees
with canonical ownership on the copied entries. Each incident base has
one owner, and that owner has a copy. -/
theorem alignedCompressedOwner_sum
    {B G R : Type*} {K : G → Type*} [Fintype B] [Fintype G] [∀ g, Fintype (K g)] [AddCommMonoid R]
    (copied : G → B → Prop) (key : ∀ g, B → K g)
    (incident : B → Prop) (owner : B → G) (select : ∀ g, K g → Prop) (value : B → R)
    (hcopy : ∀ b, incident b → copied (owner b) b)
    (hselect : ∀ group b, copied group b →
      (select group (key group b) ↔ incident b ∧ owner b = group)) :
    (∑ group, ∑ k, if select group k then
      alignedCompressedOwnerValue copied key value group k else 0) =
      ∑ b, if incident b then value b else 0 := by
  have hgroup (group : G) :
      (∑ k, if select group k then alignedCompressedOwnerValue copied key value group k else 0) =
        ∑ b, if incident b ∧ owner b = group then value b else 0 := by
    let entries := Finset.univ.filter (copied group)
    have hf (k : K group) : entries.filter (fun b => key group b = k) =
        Finset.univ.filter (fun b => copied group b ∧ key group b = k) := by
      ext b
      simp [entries]
    calc
      _ = ∑ k, ∑ b ∈ entries.filter (fun b => key group b = k),
          if select group (key group b) then value b else 0 := by
        apply Finset.sum_congr rfl
        intro k _
        unfold alignedCompressedOwnerValue
        rw [← hf]
        by_cases hs : select group k
        · rw [if_pos hs]
          apply Finset.sum_congr rfl
          intro b hb
          rw [(Finset.mem_filter.mp hb).2, if_pos hs]
        · rw [if_neg hs]
          symm
          apply Finset.sum_eq_zero
          intro b hb
          rw [(Finset.mem_filter.mp hb).2, if_neg hs]
      _ = ∑ b ∈ entries, if select group (key group b) then value b else 0 :=
        Finset.sum_fiberwise entries (key group) _
      _ = _ := by
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro b _
        by_cases hb : copied group b
        · simp [hb, hselect group b hb]
        · have hn : ¬ (incident b ∧ owner b = group) :=
            fun h => hb (h.2 ▸ hcopy b h.1)
          simp [hb, hn]
  simp_rw [hgroup]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  by_cases hb : incident b <;> simp [hb, eq_comm]

/-- The compressed key retains the base's private mask and its labels on
sites that are ordinary in the owner. -/
def alignedOwnerCompressionKey {I : Type*} [Fintype I]
    (owner base : I → Option (Bool × Bool)) :
    Finset I × (I → Option (Bool × Bool)) :=
  (alignedBasePrivateSites base, fun i => if owner i = none then none else base i)

/-- A selector must reject a group key if it hides a base-ordinary label
on a query-ordinary site. This test depends only on the private mask. -/
def AlignedOwnerHiddenSafe {I : Type*} (query owner base : I → Option (Bool × Bool)) : Prop :=
  ∀ i, owner i = none → base i ≠ none → query i = none

theorem alignedOwnerHiddenSafe_iff_of_key {I : Type*} [Fintype I]
    (query owner b c : I → Option (Bool × Bool))
    (he : alignedOwnerCompressionKey owner b = alignedOwnerCompressionKey owner c) :
    AlignedOwnerHiddenSafe query owner b ↔ AlignedOwnerHiddenSafe query owner c := by
  have hm := congrArg Prod.fst he
  have hp (i : I) : b i = none ↔ c i = none := by
    rw [← mem_alignedBasePrivateSites, ← mem_alignedBasePrivateSites]
    exact Finset.ext_iff.mp hm i
  constructor
  · intro h i hi hc
    exact h i hi (fun hb => hc ((hp i).mp hb))
  · intro h i hi hb
    exact h i hi (fun hc => hb ((hp i).mpr hc))

theorem alignedOwnerDescends_iff_of_key {I : Type*} [Fintype I]
    (query owner b c : I → Option (Bool × Bool))
    (he : alignedOwnerCompressionKey owner b = alignedOwnerCompressionKey owner c)
    (hs : AlignedOwnerHiddenSafe query owner b) :
    AlignedDescends query b ↔ AlignedDescends query c := by
  have hm := congrArg Prod.fst he
  have hv := congrArg Prod.snd he
  have hagree : ∀ i label, query i = some label → b i = c i := by
    intro i label hq
    by_cases ho : owner i = none
    · have hb : b i = none := by
        by_contra hn
        have hh := hs i ho hn
        rw [hq] at hh
        contradiction
      have hmemb := (mem_alignedBasePrivateSites b i).mpr hb
      have hc := (mem_alignedBasePrivateSites c i).mp (Finset.ext_iff.mp hm i |>.mp hmemb)
      exact hb.trans hc.symm
    · have hi := congrFun hv i
      simpa [alignedOwnerCompressionKey, ho] using hi
  exact ⟨fun h i l hi => (hagree i l hi).symm.trans (h i l hi),
    fun h i l hi => (hagree i l hi).trans (h i l hi)⟩

/-- With zero ordinary-to-private edits, the owner's private mask is
contained in the query's private mask, so no hidden label is queried. -/
theorem alignedOwnerHiddenSafe_of_private_subset {I : Type*} [Fintype I]
    (query owner base : I → Option (Bool × Bool))
    (h : alignedBasePrivateSites owner ⊆ alignedBasePrivateSites query) :
    AlignedOwnerHiddenSafe query owner base := by
  intro i hi _
  exact (mem_alignedBasePrivateSites query i).mp
    (h ((mem_alignedBasePrivateSites owner i).mpr hi))

/-- The safe descent selector factors through the compressed key, including
the rejection of keys with a hidden query-ordinary site. -/
theorem alignedOwnerSafeDescends_iff_of_key {I : Type*} [Fintype I]
    (query owner b c : I → Option (Bool × Bool))
    (he : alignedOwnerCompressionKey owner b = alignedOwnerCompressionKey owner c) :
    (AlignedOwnerHiddenSafe query owner b ∧ AlignedDescends query b) ↔
      (AlignedOwnerHiddenSafe query owner c ∧ AlignedDescends query c) := by
  have hs := alignedOwnerHiddenSafe_iff_of_key query owner b c he
  exact ⟨fun h => ⟨hs.mp h.1, (alignedOwnerDescends_iff_of_key query owner b c he h.1).mp h.2⟩,
    fun h => ⟨hs.mpr h.1, (alignedOwnerDescends_iff_of_key query owner b c he (hs.mpr h.1)).mpr h.2⟩⟩

/-- Choose the least sampled eligible mask, then the least eligible owner
label within that mask. -/
def alignedCanonicalOwner {M L : Type*} [LinearOrder M] [LinearOrder L]
    (masks : Finset M) (labels : M → Finset L) : Option (M × L) :=
  if hm : masks.Nonempty then
    let m := masks.min' hm
    if hl : (labels m).Nonempty then some (m, (labels m).min' hl) else none
  else none

theorem alignedCanonicalOwner_exists {M L : Type*} [LinearOrder M] [LinearOrder L]
    (masks : Finset M) (labels : M → Finset L)
    (hm : masks.Nonempty) (hl : ∀ m ∈ masks, (labels m).Nonempty) :
    ∃ m ∈ masks, ∃ l ∈ labels m, alignedCanonicalOwner masks labels = some (m, l) := by
  let m := masks.min' hm
  have hmem : m ∈ masks := Finset.min'_mem _ _
  let l := (labels m).min' (hl m hmem)
  exact ⟨m, hmem, l, Finset.min'_mem _ _, by
    unfold alignedCanonicalOwner
    rw [dif_pos hm]
    exact dif_pos (hl m hmem)⟩

/-- Testing whether a particular group is canonical only uses the common
mask list and the label candidates for that group's mask. -/
theorem alignedCanonicalOwner_eq_iff {M L : Type*} [LinearOrder M] [LinearOrder L]
    (masks : Finset M) (labels : M → Finset L) (m : M) (l : L) :
    alignedCanonicalOwner masks labels = some (m, l) ↔
      (m ∈ masks ∧ ∀ m' ∈ masks, m ≤ m') ∧
        (l ∈ labels m ∧ ∀ l' ∈ labels m, l ≤ l') := by
  unfold alignedCanonicalOwner
  split
  · rename_i hm
    dsimp only
    split
    · rename_i hl
      constructor
      · intro h
        have he := Option.some.inj h
        have hem : masks.min' hm = m := congrArg Prod.fst he
        have hmem : m ∈ masks := hem ▸ Finset.min'_mem _ _
        refine ⟨⟨hmem, fun m' hm' => hem ▸ Finset.min'_le _ _ hm'⟩, ?_⟩
        subst m
        have hel : (labels (masks.min' hm)).min' hl = l := congrArg Prod.snd he
        exact ⟨hel ▸ Finset.min'_mem _ _, fun l' hl' => hel ▸ Finset.min'_le _ _ hl'⟩
      · rintro ⟨⟨hmem, hleast⟩, hlabel⟩
        have he : masks.min' hm = m :=
          le_antisymm (Finset.min'_le _ _ hmem) (hleast _ (Finset.min'_mem _ _))
        subst m
        exact congrArg (fun x => some (masks.min' hm, x))
          (le_antisymm (Finset.min'_le _ _ hlabel.1)
            (hlabel.2 _ (Finset.min'_mem _ _)))
    · rename_i hn
      constructor
      · simp
      · rintro ⟨⟨hmem, hleast⟩, hlabel⟩
        have he : masks.min' hm = m :=
          le_antisymm (Finset.min'_le _ _ hmem) (hleast _ (Finset.min'_mem _ _))
        exact (hn ⟨l, he.symm ▸ hlabel.1⟩).elim
  · rename_i hn
    constructor
    · simp
    · exact fun h => (hn ⟨m, h.1.1⟩).elim

theorem alignedCanonicalOwner_eq_of_candidates {M L : Type*} [LinearOrder M] [LinearOrder L]
    (masks₁ masks₂ : Finset M) (labels₁ labels₂ : M → Finset L) (m : M) (l : L)
    (hm : masks₁ = masks₂) (hl : labels₁ m = labels₂ m) :
    alignedCanonicalOwner masks₁ labels₁ = some (m,l) ↔
      alignedCanonicalOwner masks₂ labels₂ = some (m,l) := by
  rw [alignedCanonicalOwner_eq_iff, alignedCanonicalOwner_eq_iff, hm, hl]

/-- Once the copied key fixes the candidate masks and the labels at the
group's mask, the complete selector agrees across its hidden labelings. -/
theorem alignedOwnerSelector_iff_of_key
    {I M L : Type*} [Fintype I] [LinearOrder M] [LinearOrder L]
    (query owner b c : I → Option (Bool × Bool))
    (masks₁ masks₂ : Finset M) (labels₁ labels₂ : M → Finset L) (m : M) (l : L)
    (he : alignedOwnerCompressionKey owner b = alignedOwnerCompressionKey owner c)
    (hm : masks₁ = masks₂) (hl : labels₁ m = labels₂ m) :
    ((AlignedOwnerHiddenSafe query owner b ∧ AlignedDescends query b) ∧
      alignedCanonicalOwner masks₁ labels₁ = some (m,l)) ↔
    ((AlignedOwnerHiddenSafe query owner c ∧ AlignedDescends query c) ∧
      alignedCanonicalOwner masks₂ labels₂ = some (m,l)) :=
  and_congr (alignedOwnerSafeDescends_iff_of_key query owner b c he)
    (alignedCanonicalOwner_eq_of_candidates masks₁ masks₂ labels₁ labels₂ m l hm hl)

/-- Candidate owner masks resolve `l` base-private sites and hide `d`
base-ordinary sites. With zero ordinary-to-private query edits, the
owner's private mask must be contained in the query's private mask. -/
def AlignedOwnerMaskEligible {I : Type*} [DecidableEq I]
    (queryPrivate basePrivate ownerPrivate : Finset I) (l d : ℕ) : Prop :=
  ownerPrivate ⊆ queryPrivate ∧
    (basePrivate \ ownerPrivate).card = l ∧ (ownerPrivate \ basePrivate).card = d

/-- Relabeling is measured only on ordinary sites retained by both words,
split according to whether the query had resolved the site. -/
def alignedOwnerRelabelSites {I : Type*} [Fintype I] [DecidableEq I]
    (query owner base : I → Option (Bool × Bool)) (queryPrivate : Bool) : Finset I :=
  Finset.univ.filter fun i =>
    owner i ≠ none ∧ base i ≠ none ∧ base i ≠ owner i ∧
      decide (query i = none) = queryPrivate

theorem alignedOwnerRelabelSites_eq_of_key {I : Type*} [Fintype I] [DecidableEq I]
    (query owner b c : I → Option (Bool × Bool)) (queryPrivate : Bool)
    (he : alignedOwnerCompressionKey owner b = alignedOwnerCompressionKey owner c) :
    alignedOwnerRelabelSites query owner b queryPrivate =
      alignedOwnerRelabelSites query owner c queryPrivate := by
  have hvalues := congrArg Prod.snd he
  ext i
  by_cases hi : owner i = none
  · simp [alignedOwnerRelabelSites, hi]
  · have heq : b i = c i := by
      simpa [alignedOwnerCompressionKey, hi] using congrFun hvalues i
    simp [alignedOwnerRelabelSites, hi, heq]

open Classical in
/-- Sampling restricts the same candidate sets for every labeling of a
compressed key. Owner labelings are drawn from a sample for a fixed mask. -/
theorem alignedOwnerSampledCandidates_eq_of_key {I : Type*} [Fintype I] [DecidableEq I]
    (query owner b c : I → Option (Bool × Bool))
    (sampleMasks : Finset (Finset I))
    (sampleLabels : Finset (I → Option (Bool × Bool)))
    (l d j₀ j₁ : ℕ)
    (he : alignedOwnerCompressionKey owner b = alignedOwnerCompressionKey owner c) :
    (sampleMasks.filter (fun m =>
      AlignedOwnerMaskEligible (alignedBasePrivateSites query) (alignedBasePrivateSites b) m l d)) =
    (sampleMasks.filter (fun m =>
      AlignedOwnerMaskEligible (alignedBasePrivateSites query) (alignedBasePrivateSites c) m l d)) ∧
    (sampleLabels.filter (fun w => alignedBasePrivateSites w = alignedBasePrivateSites owner ∧
      (alignedOwnerRelabelSites query w b true).card = j₀ ∧
      (alignedOwnerRelabelSites query w b false).card = j₁)) =
    (sampleLabels.filter (fun w => alignedBasePrivateSites w = alignedBasePrivateSites owner ∧
      (alignedOwnerRelabelSites query w c true).card = j₀ ∧
      (alignedOwnerRelabelSites query w c false).card = j₁)) := by
  have hm : alignedBasePrivateSites b = alignedBasePrivateSites c := congrArg Prod.fst he
  refine ⟨by rw [hm], ?_⟩
  ext w
  simp only [Finset.mem_filter]
  by_cases hw : alignedBasePrivateSites w = alignedBasePrivateSites owner
  · have hew : alignedOwnerCompressionKey w b = alignedOwnerCompressionKey w c := by
      apply Prod.ext hm
      funext i
      have hprivate : w i = none ↔ owner i = none := by
        rw [← mem_alignedBasePrivateSites, hw, mem_alignedBasePrivateSites]
      change (if w i = none then none else b i) = (if w i = none then none else c i)
      simp only [hprivate]
      exact congrFun (congrArg Prod.snd he) i
    rw [alignedOwnerRelabelSites_eq_of_key query w b c true hew,
      alignedOwnerRelabelSites_eq_of_key query w b c false hew]
  · simp [hw]

/-- A nonempty compressed fiber has one free four-way label at each
owner-private, base-ordinary site. -/
def alignedOwnerCompressionFiberEquiv {I : Type*} [Fintype I] [DecidableEq I]
    (owner base : I → Option (Bool × Bool)) :
    {word // alignedOwnerCompressionKey owner word = alignedOwnerCompressionKey owner base} ≃
      ((alignedBasePrivateSites owner \ alignedBasePrivateSites base : Finset I) → Bool × Bool) := by
  let hidden := alignedBasePrivateSites owner \ alignedBasePrivateSites base
  have hhidden (i : I) : i ∈ hidden ↔ owner i = none ∧ base i ≠ none := by
    simp only [hidden, Finset.mem_sdiff, mem_alignedBasePrivateSites]
  let fill := fun (labels : hidden → Bool × Bool) i =>
    if hi : i ∈ hidden then some (labels ⟨i, hi⟩) else base i
  have hfill (labels : hidden → Bool × Bool) :
      alignedOwnerCompressionKey owner (fill labels) = alignedOwnerCompressionKey owner base := by
    apply Prod.ext
    · ext i
      change i ∈ alignedBasePrivateSites (fill labels) ↔ i ∈ alignedBasePrivateSites base
      rw [mem_alignedBasePrivateSites, mem_alignedBasePrivateSites]
      by_cases hi : i ∈ hidden
      · simp [fill, hi, ((hhidden i).mp hi).2]
      · simp [fill, hi]
    · funext i
      change (if owner i = none then none else fill labels i) =
        (if owner i = none then none else base i)
      by_cases hi : i ∈ hidden
      · simp [((hhidden i).mp hi).1]
      · simp [fill, hi]
  refine
    { toFun := fun word i => (word.val i.val).getD (false, false)
      invFun := fun labels => ⟨fill labels, hfill labels⟩
      left_inv := ?_
      right_inv := ?_ }
  · intro word
    apply Subtype.ext
    funext i
    have hm : alignedBasePrivateSites word.val = alignedBasePrivateSites base :=
      congrArg Prod.fst word.property
    have hnone : word.val i = none ↔ base i = none := by
      rw [← mem_alignedBasePrivateSites, hm, mem_alignedBasePrivateSites]
    change (if hi : i ∈ hidden then some ((word.val i).getD (false, false)) else base i) = word.val i
    by_cases hi : i ∈ hidden
    · have hn : word.val i ≠ none := fun hn => ((hhidden i).mp hi).2 (hnone.mp hn)
      cases hw : word.val i with
      | none => exact (hn hw).elim
      | some v => simp [hi]
    · rw [dif_neg hi]
      by_cases ho : owner i = none
      · have hb : base i = none := by
          by_contra hn
          exact hi ((hhidden i).mpr ⟨ho, hn⟩)
        exact hb.trans (hnone.mpr hb).symm
      · have hv := congrFun (congrArg Prod.snd word.property) i
        simpa [alignedOwnerCompressionKey, ho] using hv.symm
  · intro labels
    funext i
    change (fill labels i.val).getD _ = labels i
    simp [fill]

theorem alignedOwnerCompressionFiber_card {I : Type*} [Fintype I] [DecidableEq I]
    (owner base : I → Option (Bool × Bool)) :
    Nat.card {word // alignedOwnerCompressionKey owner word = alignedOwnerCompressionKey owner base} =
      4 ^ (alignedBasePrivateSites owner \ alignedBasePrivateSites base).card := by
  rw [Nat.card_congr (alignedOwnerCompressionFiberEquiv owner base),
    Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_coe]
  simp

open Classical in
/-- A copy list closed under the hidden labels shrinks by exactly `4^d`
when all of its words hide `d` ordinary sites. -/
theorem alignedOwnerCompression_image_card {I : Type*} [Fintype I] [DecidableEq I]
    (owner : I → Option (Bool × Bool)) (copies : Finset (I → Option (Bool × Bool))) (d : ℕ)
    (hclosed : ∀ b ∈ copies, ∀ w, alignedOwnerCompressionKey owner w =
      alignedOwnerCompressionKey owner b → w ∈ copies)
    (hd : ∀ b ∈ copies, (alignedBasePrivateSites owner \ alignedBasePrivateSites b).card = d) :
    copies.card = (copies.image (alignedOwnerCompressionKey owner)).card * 4 ^ d := by
  rw [Finset.card_eq_sum_card_image (alignedOwnerCompressionKey owner) copies]
  calc
    _ = ∑ _k ∈ copies.image (alignedOwnerCompressionKey owner), 4 ^ d := by
      apply Finset.sum_congr rfl
      intro k hk
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hk
      let fiber := copies.filter (fun w =>
        alignedOwnerCompressionKey owner w = alignedOwnerCompressionKey owner b)
      have he : ↥fiber ≃
          {w // alignedOwnerCompressionKey owner w = alignedOwnerCompressionKey owner b} :=
        Equiv.subtypeEquivRight (fun w => by
          simp only [fiber, Finset.mem_filter]
          exact ⟨And.right, fun h => ⟨hclosed b hb w h, h⟩⟩)
      change fiber.card = 4 ^ d
      rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card, Nat.card_congr he,
        alignedOwnerCompressionFiber_card, hd b hb]
    _ = _ := by simp

/-- Copies are assigned by a base-mask admission test and the three local
edit counts. Relabeling counts are measured on jointly ordinary sites. -/
def AlignedOwnerCopyProfile {I : Type*} [Fintype I] [DecidableEq I]
    (admit : Finset I → Prop) (owner base : I → Option (Bool × Bool))
    (l d changes : ℕ) : Prop :=
  admit (alignedBasePrivateSites base) ∧
    (alignedBasePrivateSites base \ alignedBasePrivateSites owner).card = l ∧
    (alignedBasePrivateSites owner \ alignedBasePrivateSites base).card = d ∧
    (alignedOwnerRelabelSites (fun _ => none) owner base true).card = changes

theorem alignedOwnerCopyProfile_iff_of_key {I : Type*} [Fintype I] [DecidableEq I]
    (admit : Finset I → Prop) (owner b c : I → Option (Bool × Bool)) (l d changes : ℕ)
    (he : alignedOwnerCompressionKey owner b = alignedOwnerCompressionKey owner c) :
    AlignedOwnerCopyProfile admit owner b l d changes ↔
      AlignedOwnerCopyProfile admit owner c l d changes := by
  have hm : alignedBasePrivateSites b = alignedBasePrivateSites c := congrArg Prod.fst he
  unfold AlignedOwnerCopyProfile
  rw [hm, alignedOwnerRelabelSites_eq_of_key (fun _ => none) owner b c true he]

open Classical in
/-- The compressed copy-list bound applies to the concrete edit profile:
the mask test and relabeling count are invariant over the entire fiber. -/
theorem alignedOwnerCopyProfile_image_card {I : Type*} [Fintype I] [DecidableEq I]
    (admit : Finset I → Prop) (owner : I → Option (Bool × Bool)) (l d changes : ℕ) :
    let copies := Finset.univ.filter (fun b => AlignedOwnerCopyProfile admit owner b l d changes)
    copies.card = (copies.image (alignedOwnerCompressionKey owner)).card * 4 ^ d := by
  dsimp only
  apply alignedOwnerCompression_image_card
  · intro b hb w he
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (alignedOwnerCopyProfile_iff_of_key admit owner w b l d changes he).mpr
        (Finset.mem_filter.mp hb).2⟩
  · intro b hb
    exact (Finset.mem_filter.mp hb).2.2.2.1

theorem alignedOwnerRelabelSites_card_add {I : Type*} [Fintype I] [DecidableEq I]
    (query owner base : I → Option (Bool × Bool)) :
    (alignedOwnerRelabelSites query owner base true).card +
      (alignedOwnerRelabelSites query owner base false).card =
      (alignedOwnerRelabelSites (fun _ => none) owner base true).card := by
  let all := alignedOwnerRelabelSites (fun _ => none) owner base true
  have ht : alignedOwnerRelabelSites query owner base true = all.filter (fun i => query i = none) := by
    ext i
    by_cases hi : query i = none <;> simp [all, alignedOwnerRelabelSites, hi]
  have hf : alignedOwnerRelabelSites query owner base false = all.filter (fun i => query i ≠ none) := by
    ext i
    by_cases hi : query i = none <;> simp [all, alignedOwnerRelabelSites, hi]
  rw [ht, hf, Finset.card_filter_add_card_filter_not]

/-- The mask-first candidate tests put the chosen owner in the copy list
for the combined relabeling count. -/
theorem alignedOwnerCopyProfile_of_eligible {I : Type*} [Fintype I] [DecidableEq I]
    (admit : Finset I → Prop) (query owner base : I → Option (Bool × Bool))
    (l d j₀ j₁ : ℕ) (ha : admit (alignedBasePrivateSites base))
    (hm : AlignedOwnerMaskEligible (alignedBasePrivateSites query)
      (alignedBasePrivateSites base) (alignedBasePrivateSites owner) l d)
    (h₀ : (alignedOwnerRelabelSites query owner base true).card = j₀)
    (h₁ : (alignedOwnerRelabelSites query owner base false).card = j₁) :
    AlignedOwnerCopyProfile admit owner base l d (j₀ + j₁) := by
  refine ⟨ha, hm.2.1, hm.2.2, ?_⟩
  rw [← alignedOwnerRelabelSites_card_add query owner base, h₀, h₁]

/-- An eligible owner mask independently chooses the base-private sites to
resolve and the newly resolved sites to hide. -/
def alignedOwnerMaskEligibleEquiv {I : Type*} [DecidableEq I]
    (queryPrivate basePrivate : Finset I) (hsub : basePrivate ⊆ queryPrivate) (l d : ℕ) :
    {owner // AlignedOwnerMaskEligible queryPrivate basePrivate owner l d} ≃
      (↥(basePrivate.powersetCard l) × ↥((queryPrivate \ basePrivate).powersetCard d)) := by
  let ownerMask := fun (resolved hidden : Finset I) => (basePrivate \ resolved) ∪ hidden
  have hresolved (resolved hidden : Finset I) (hr : resolved ⊆ basePrivate)
      (hh : hidden ⊆ queryPrivate \ basePrivate) :
      basePrivate \ ownerMask resolved hidden = resolved := by
    ext i
    specialize @hr i
    specialize @hh i
    simp only [ownerMask, Finset.mem_sdiff, Finset.mem_union] at *
    tauto
  have hhidden (resolved hidden : Finset I) (hh : hidden ⊆ queryPrivate \ basePrivate) :
      ownerMask resolved hidden \ basePrivate = hidden := by
    ext i
    specialize @hh i
    simp only [ownerMask, Finset.mem_sdiff, Finset.mem_union] at *
    tauto
  refine
    { toFun := fun owner =>
        (⟨basePrivate \ owner.val,
          Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset, owner.property.2.1⟩⟩,
          ⟨owner.val \ basePrivate, Finset.mem_powersetCard.mpr ⟨by
            intro i hi
            obtain ⟨ho, hb⟩ := Finset.mem_sdiff.mp hi
            exact Finset.mem_sdiff.mpr ⟨owner.property.1 ho, hb⟩,
            owner.property.2.2⟩⟩)
      invFun := fun pair =>
        let hr := Finset.mem_powersetCard.mp pair.1.property
        let hh := Finset.mem_powersetCard.mp pair.2.property
        ⟨ownerMask pair.1.val pair.2.val,
          (Finset.union_subset (Finset.sdiff_subset.trans hsub) (hh.1.trans Finset.sdiff_subset)),
          (congrArg Finset.card (hresolved _ _ hr.1 hh.1)).trans hr.2,
          (congrArg Finset.card (hhidden _ _ hh.1)).trans hh.2⟩
      left_inv := ?_
      right_inv := ?_ }
  · intro owner
    apply Subtype.ext
    ext i
    simp only [ownerMask, Finset.mem_sdiff, Finset.mem_union]
    tauto
  · intro pair
    have hr := Finset.mem_powersetCard.mp pair.1.property
    have hh := Finset.mem_powersetCard.mp pair.2.property
    exact Prod.ext (Subtype.ext (hresolved _ _ hr.1 hh.1)) (Subtype.ext (hhidden _ _ hh.1))

theorem alignedOwnerMaskEligible_card {I : Type*} [DecidableEq I]
    (queryPrivate basePrivate : Finset I) (hsub : basePrivate ⊆ queryPrivate) (l d : ℕ) :
    Nat.card {owner // AlignedOwnerMaskEligible queryPrivate basePrivate owner l d} =
      basePrivate.card.choose l * (queryPrivate.card - basePrivate.card).choose d := by
  rw [Nat.card_congr (alignedOwnerMaskEligibleEquiv queryPrivate basePrivate hsub l d),
    Nat.card_prod, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_coe, Fintype.card_coe, Finset.card_powersetCard, Finset.card_powersetCard,
    Finset.card_sdiff_of_subset hsub]

theorem alignedDescends_private_subset {I : Type*} [Fintype I]
    {query base : I → Option (Bool × Bool)} (h : AlignedDescends query base) :
    alignedBasePrivateSites base ⊆ alignedBasePrivateSites query := by
  intro i hi
  have hb := (mem_alignedBasePrivateSites base i).mp hi
  apply (mem_alignedBasePrivateSites query i).mpr
  cases hq : query i with
  | none => rfl
  | some label => rw [h i label hq] at hb; contradiction

theorem alignedOwnerMaskEligible_card_of_descends {I : Type*} [Fintype I] [DecidableEq I]
    {query base : I → Option (Bool × Bool)} (h : AlignedDescends query base) (l d : ℕ) :
    Nat.card {mask // AlignedOwnerMaskEligible (alignedBasePrivateSites query)
      (alignedBasePrivateSites base) mask l d} =
      (alignedBasePrivateSites base).card.choose l *
        ((ordinaryLeafSites base).card - (ordinaryLeafSites query).card).choose d := by
  rw [alignedOwnerMaskEligible_card _ _ (alignedDescends_private_subset h)]
  have hq := alignedPrivateOrdinary_card_add query
  have hb := alignedPrivateOrdinary_card_add base
  have he : (alignedBasePrivateSites query).card - (alignedBasePrivateSites base).card =
      (ordinaryLeafSites base).card - (ordinaryLeafSites query).card := by omega
  rw [he]

/-- Support of the labels changed relative to a reference word. -/
def alignedLabelChanges {I A : Type*} [Fintype I] [DecidableEq A]
    (reference word : I → A) : Finset I :=
  Finset.univ.filter fun i => word i ≠ reference i

/-- Extend the labels on a chosen edit set by the reference labels
elsewhere. This map is injective on the chosen labels. -/
def alignedExtendChangedLabels {I A : Type*} [DecidableEq I]
    (reference : I → A) (changed : Finset I) : (changed → A) ↪ (I → A) where
  toFun labels i := if h : i ∈ changed then labels ⟨i,h⟩ else reference i
  inj' := by
    intro a b h
    funext i
    simpa [i.property] using congrFun h i.val

@[simp] theorem alignedExtendChangedLabels_apply {I A : Type*} [DecidableEq I]
    (reference : I → A) (changed : Finset I) (labels : changed → A) (i : I) :
    alignedExtendChangedLabels reference changed labels i =
      if h : i ∈ changed then labels ⟨i,h⟩ else reference i := rfl

/-- Enumerate the relabelings for one fixed edit set. The product uses only
edited sites and omits the original label at each one. -/
def alignedFixedLabelEdits {I A : Type*} [Fintype A] [DecidableEq A] [DecidableEq I]
    (reference : I → A) (changed : Finset I) : Finset (I → A) :=
  (Fintype.piFinset (fun i : changed => Finset.univ.filter (· ≠ reference i.val))).map
    (alignedExtendChangedLabels reference changed)

theorem alignedFixedLabelEdits_spec {I A : Type*} [Fintype I] [Fintype A]
    [DecidableEq A] [DecidableEq I] (reference word : I → A) (changed : Finset I) :
    word ∈ alignedFixedLabelEdits reference changed ↔ alignedLabelChanges reference word = changed := by
  unfold alignedFixedLabelEdits
  rw [Finset.mem_map]
  constructor
  · rintro ⟨labels,hl,rfl⟩
    ext i
    rw [alignedLabelChanges, Finset.mem_filter]
    have hl' := Fintype.mem_piFinset.mp hl
    by_cases hi : i ∈ changed
    · have hn := (Finset.mem_filter.mp (hl' ⟨i,hi⟩)).2
      simp [hi, hn]
    · simp [hi]
  · intro hm
    have he (i : I) : word i ≠ reference i ↔ i ∈ changed := by
      rw [← hm]
      simp [alignedLabelChanges]
    refine ⟨fun i => word i.val, Fintype.mem_piFinset.mpr (fun i =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (he i.val).mpr i.property⟩), ?_⟩
    funext i
    by_cases hi : i ∈ changed
    · simp [hi]
    · have hw : word i = reference i := not_ne_iff.mp (mt (he i).mp hi)
      simp [hi, hw]

/-- Generate exactly the words with the prescribed number of relabelings. -/
def alignedLabelEditWords {I A : Type*} [Fintype I] [Fintype A] [DecidableEq I] [DecidableEq A]
    (reference : I → A) (count : ℕ) : Finset (I → A) :=
  (Finset.univ.powersetCard count).disjiUnion (alignedFixedLabelEdits reference) (by
    intro a _ b _ hne
    apply Finset.disjoint_left.mpr
    intro word ha hb
    exact hne (((alignedFixedLabelEdits_spec reference word a).mp ha).symm.trans
      ((alignedFixedLabelEdits_spec reference word b).mp hb)))

theorem alignedLabelEditWords_spec {I A : Type*} [Fintype I] [Fintype A] [DecidableEq I]
    [DecidableEq A] (reference word : I → A) (count : ℕ) :
    word ∈ alignedLabelEditWords reference count ↔
      (alignedLabelChanges reference word).card = count := by
  unfold alignedLabelEditWords
  refine Finset.mem_disjiUnion.trans ?_
  simp [Finset.mem_powersetCard, alignedFixedLabelEdits_spec]

open Classical in
theorem alignedLabelChanges_fiber_card {I A : Type*} [Fintype I] [DecidableEq I]
    [Fintype A] [DecidableEq A] (reference : I → A) (changed : Finset I) :
    Nat.card {word // alignedLabelChanges reference word = changed} =
      (Fintype.card A - 1) ^ changed.card := by
  let p := fun (i : I) (x : A) => x ≠ reference i ↔ i ∈ changed
  let e : {word // alignedLabelChanges reference word = changed} ≃ ∀ i, {x // p i x} :=
    (Equiv.subtypeEquivRight (fun word => by
      rw [Finset.ext_iff]
      simp [alignedLabelChanges, p])).trans Equiv.subtypePiEquivPi
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_pi]
  have hc (i : I) : Fintype.card {x // p i x} =
      (if i ∈ changed then Fintype.card A - 1 else 1) := by
    by_cases hi : i ∈ changed
    · rw [if_pos hi]
      let ei : {x // p i x} ≃ {x : A // x ≠ reference i} :=
        Equiv.subtypeEquivRight (fun x => by simp [p, hi])
      rw [Fintype.card_congr ei, Fintype.card_subtype_compl, Fintype.card_subtype_eq]
    · rw [if_neg hi]
      let ei : {x // p i x} ≃ {x : A // x = reference i} :=
        Equiv.subtypeEquivRight (fun x => by simp [p, hi])
      rw [Fintype.card_congr ei, Fintype.card_subtype_eq]
  simp_rw [hc]
  rw [← Finset.prod_filter]
  simp

open Classical in
/-- Choose the changed sites and independently choose a different label
at each selected site. -/
theorem alignedLabelChanges_card {I A : Type*} [Fintype I] [DecidableEq I]
    [Fintype A] [DecidableEq A] (reference : I → A) (j : ℕ) :
    Nat.card {word // (alignedLabelChanges reference word).card = j} =
      (Fintype.card I).choose j * (Fintype.card A - 1) ^ j := by
  let e : {word // (alignedLabelChanges reference word).card = j} ≃
      Σ mask : {s : Finset I // s.card = j}, {word // alignedLabelChanges reference word = mask.val} :=
    { toFun := fun word => ⟨⟨alignedLabelChanges reference word.val, word.property⟩, ⟨word.val, rfl⟩⟩
      invFun := fun key => ⟨key.2.val, (congrArg Finset.card key.2.property).trans key.1.property⟩
      left_inv := fun _ => rfl
      right_inv := by
        rintro ⟨⟨mask, hm⟩, ⟨word, hw⟩⟩
        change alignedLabelChanges reference word = mask at hw
        subst mask
        rfl }
  rw [Nat.card_congr e, Nat.card_sigma]
  simp_rw [alignedLabelChanges_fiber_card]
  calc
    _ = ∑ _mask : {s : Finset I // s.card = j}, (Fintype.card A - 1) ^ j := by
      apply Finset.sum_congr rfl
      intro mask _
      rw [mask.property]
    _ = _ := by simp [Fintype.card_finset_len]

/-- Label choices on the newly resolved sites are free. The other two
regions each have a prescribed number of relabelings. -/
theorem alignedSplitOwnerLabel_card {F P Q : Type*} [Fintype F] [Fintype P] [Fintype Q]
    [DecidableEq P] [DecidableEq Q]
    (referenceP : P → Bool × Bool) (referenceQ : Q → Bool × Bool) (j₀ j₁ : ℕ) :
    Nat.card ((F → Bool × Bool) ×
      {w // (alignedLabelChanges referenceP w).card = j₀} ×
      {w // (alignedLabelChanges referenceQ w).card = j₁}) =
      4 ^ Fintype.card F * ((Fintype.card P).choose j₀ * (Fintype.card Q).choose j₁) *
        3 ^ (j₀ + j₁) := by
  rw [Nat.card_prod, Nat.card_prod, alignedLabelChanges_card, alignedLabelChanges_card,
    Nat.card_fun, Nat.card_eq_fintype_card (α := F), Nat.card_eq_fintype_card (α := Bool × Bool)]
  simp only [Fintype.card_prod, Fintype.card_bool]
  rw [Nat.pow_add]
  norm_num
  ring

/-- The labeling regions for an incident owner mask partition its ordinary
sites. They contain the newly resolved base-private sites, the retained
query-private ordinary sites, and the query-ordinary sites. -/
theorem alignedOwnerLabelRegions {I : Type*} [Fintype I] [DecidableEq I]
    (queryPrivate basePrivate ownerPrivate : Finset I) (l d : ℕ)
    (hbase : basePrivate ⊆ queryPrivate)
    (howner : AlignedOwnerMaskEligible queryPrivate basePrivate ownerPrivate l d) :
    let free := basePrivate \ ownerPrivate
    let newly := (queryPrivate \ basePrivate) \ ownerPrivate
    let ordinary := queryPrivateᶜ
    free.card = l ∧ newly.card = queryPrivate.card - basePrivate.card - d ∧
      ordinary.card = Fintype.card I - queryPrivate.card ∧
      Disjoint free newly ∧ Disjoint (free ∪ newly) ordinary ∧
      (free ∪ newly) ∪ ordinary = ownerPrivateᶜ := by
  dsimp only
  have hor := howner.1
  refine ⟨howner.2.1, ?_, Finset.card_compl _, ?_, ?_, ?_⟩
  · have he : (queryPrivate \ basePrivate) \ ownerPrivate =
        (queryPrivate \ basePrivate) \ (ownerPrivate \ basePrivate) := by
      ext i
      simp only [Finset.mem_sdiff]
      tauto
    have hs : ownerPrivate \ basePrivate ⊆ queryPrivate \ basePrivate := by
      intro i hi
      obtain ⟨ho, hb⟩ := Finset.mem_sdiff.mp hi
      exact Finset.mem_sdiff.mpr ⟨hor ho, hb⟩
    rw [he, Finset.card_sdiff_of_subset hs, Finset.card_sdiff_of_subset hbase, howner.2.2]
  · rw [Finset.disjoint_left]
    intro i hi hj
    simp only [Finset.mem_sdiff] at hi hj
    exact hj.1.2 hi.1
  · rw [Finset.disjoint_left]
    intro i hi hj
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_compl] at hi hj
    exact hj (hi.elim (fun h => hbase h.1) (fun h => h.1.1))
  · ext i
    have hh := @hor i
    have hb := @hbase i
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_compl]
    tauto

/-- Glue the three disjoint labeling regions onto the ordinary sites of
the owner mask. -/
def alignedOwnerLabelSplitEquiv {I A : Type*} [Fintype I] [DecidableEq I]
    (queryPrivate basePrivate ownerPrivate : Finset I) (l d : ℕ)
    (hbase : basePrivate ⊆ queryPrivate)
    (howner : AlignedOwnerMaskEligible queryPrivate basePrivate ownerPrivate l d) :
    ((basePrivate \ ownerPrivate : Finset I) → A) ×
      (((queryPrivate \ basePrivate) \ ownerPrivate : Finset I) → A) ×
      ((queryPrivateᶜ : Finset I) → A) ≃ ((ownerPrivateᶜ : Finset I) → A) := by
  have h := alignedOwnerLabelRegions queryPrivate basePrivate ownerPrivate l d hbase howner
  exact (Equiv.prodAssoc _ _ _).symm.trans <|
    ((Equiv.piFinsetUnion (fun _ => A) h.2.2.2.1).prodCongr (Equiv.refl _)).trans <|
      (Equiv.piFinsetUnion (fun _ => A) h.2.2.2.2.1).trans <|
        Equiv.arrowCongr (Equiv.subtypeEquivRight (fun i => by rw [h.2.2.2.2.2])) (Equiv.refl A)

/-- Relabeling tests on full words count exactly the label mismatches on
the corresponding region of jointly ordinary sites. -/
theorem alignedOwnerRelabelSites_card_eq_changes {I : Type*} [Fintype I] [DecidableEq I]
    (query owner base : I → Option (Bool × Bool)) (side : Bool) (region : Finset I)
    (hr : ∀ i, i ∈ region ↔ owner i ≠ none ∧ base i ≠ none ∧
      decide (query i = none) = side) :
    (alignedOwnerRelabelSites query owner base side).card =
      (alignedLabelChanges (fun i : region => (base i.val).getD (false,false))
        (fun i => (owner i.val).getD (false,false))).card := by
  let embed : region ↪ I := ⟨Subtype.val, Subtype.val_injective⟩
  let changes := alignedLabelChanges
    (fun i : region => (base i.val).getD (false,false))
    (fun i => (owner i.val).getD (false,false))
  have he : changes.map embed = alignedOwnerRelabelSites query owner base side := by
    ext i
    rw [Finset.mem_map]
    simp only [alignedOwnerRelabelSites, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨k, hk, rfl⟩
      obtain ⟨ho, hb, hs⟩ := (hr k.val).mp k.property
      have hd := (Finset.mem_filter.mp hk).2
      exact ⟨ho, hb, fun h => hd (congrArg (fun x : Option (Bool × Bool) =>
        x.getD (false,false)) h.symm), hs⟩
    · rintro ⟨ho, hb, hd, hs⟩
      refine ⟨⟨i, (hr i).mpr ⟨ho,hb,hs⟩⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
      change (owner i).getD (false,false) ≠ (base i).getD (false,false)
      cases h₁ : owner i with
      | none => exact (ho h₁).elim
      | some x =>
        cases h₂ : base i with
        | none => exact (hb h₂).elim
        | some y =>
          intro h
          have hh : x = y := by simpa [h₁, h₂] using h
          exact hd (h₂.trans (congrArg some hh.symm) |>.trans h₁.symm)
  rw [← he, Finset.card_map]

theorem alignedOwnerRelabelSites_concrete_regions {I : Type*} [Fintype I] [DecidableEq I]
    (query owner base : I → Option (Bool × Bool))
    (hq : AlignedDescends query base)
    (ho : alignedBasePrivateSites owner ⊆ alignedBasePrivateSites query) :
    let newly := (alignedBasePrivateSites query \ alignedBasePrivateSites base) \
      alignedBasePrivateSites owner
    let ordinary := (alignedBasePrivateSites query)ᶜ
    (alignedOwnerRelabelSites query owner base true).card =
      (alignedLabelChanges (fun i : newly => (base i.val).getD (false,false))
        (fun i => (owner i.val).getD (false,false))).card ∧
    (alignedOwnerRelabelSites query owner base false).card =
      (alignedLabelChanges (fun i : ordinary => (base i.val).getD (false,false))
        (fun i => (owner i.val).getD (false,false))).card := by
  dsimp only
  constructor <;> apply alignedOwnerRelabelSites_card_eq_changes
  · intro i
    simp only [Finset.mem_sdiff, mem_alignedBasePrivateSites, decide_eq_true_eq]
    tauto
  · intro i
    have hob := @ho i
    have hqb : i ∈ alignedBasePrivateSites base → i ∈ alignedBasePrivateSites query :=
      fun hi => alignedDescends_private_subset hq hi
    simp only [mem_alignedBasePrivateSites] at hob hqb
    simp only [Finset.mem_compl, mem_alignedBasePrivateSites, decide_eq_false_iff_not]
    tauto

/-- At a fixed private mask, owner words are exactly the ordinary
labelings of its complement. -/
def alignedOwnerFixedMaskEquiv {I : Type*} [Fintype I] [DecidableEq I] (mask : Finset I) :
    {owner // alignedBasePrivateSites owner = mask} ≃
      ((maskᶜ : Finset I) → Bool × Bool) where
  toFun owner i := (owner.val i.val).getD (false,false)
  invFun labels :=
    ⟨fun i => if hi : i ∈ (maskᶜ : Finset I) then some (labels ⟨i,hi⟩) else none, by
      ext i
      rw [mem_alignedBasePrivateSites]
      by_cases hi : i ∈ mask <;> simp [hi]⟩
  left_inv owner := by
    apply Subtype.ext
    funext i
    have hm : i ∈ mask ↔ owner.val i = none := by
      exact (Finset.ext_iff.mp owner.property i).symm.trans (mem_alignedBasePrivateSites owner.val i)
    cases hi : owner.val i <;> simp [hi, hm]
  right_inv labels := by
    funext i
    simp [i.property]

theorem alignedOwnerLabelSplitEquiv_eval {I A : Type*} [Fintype I] [DecidableEq I]
    (Q B O : Finset I) (l d : ℕ) (hB : B ⊆ Q)
    (hO : AlignedOwnerMaskEligible Q B O l d)
    (f : (B \ O : Finset I) → A) (p : ((Q \ B) \ O : Finset I) → A)
    (q : (Qᶜ : Finset I) → A) :
    let labels := alignedOwnerLabelSplitEquiv (A := A) Q B O l d hB hO (f,p,q)
    (∀ (i : ((Q \ B) \ O : Finset I)) (hi : i.val ∈ (Oᶜ : Finset I)), labels ⟨i.val, hi⟩ = p i) ∧
      (∀ (i : (Qᶜ : Finset I)) (hi : i.val ∈ (Oᶜ : Finset I)), labels ⟨i.val, hi⟩ = q i) := by
  unfold alignedOwnerLabelSplitEquiv
  simp only [Equiv.trans_apply, Equiv.arrowCongr_apply, Function.comp_apply]
  constructor
  · intro i hi
    change Equiv.piFinsetUnion (fun _ => A) _
      (Equiv.piFinsetUnion (fun _ => A) _ (f,p), q) ⟨i.val, _⟩ = p i
    exact (Equiv.piFinsetUnion_left (fun _ => A) _
      (Finset.mem_union_right (B \ O) i.property) _).trans
        (Equiv.piFinsetUnion_right (fun _ => A) _ i.property _)
  · intro i hi
    change Equiv.piFinsetUnion (fun _ => A) _
      (Equiv.piFinsetUnion (fun _ => A) _ (f,p), q) ⟨i.val, _⟩ = q i
    exact Equiv.piFinsetUnion_right (fun _ => A) _ i.property _

/-- Exact second-layer sample denominator for a fixed eligible owner mask. -/
theorem alignedOwnerEligibleLabels_card {I : Type*} [Fintype I] [DecidableEq I]
    (query base : I → Option (Bool × Bool)) (O : Finset I) (l d j₀ j₁ : ℕ)
    (hq : AlignedDescends query base)
    (ho : AlignedOwnerMaskEligible (alignedBasePrivateSites query) (alignedBasePrivateSites base) O l d) :
    Nat.card {owner // alignedBasePrivateSites owner = O ∧
      (alignedOwnerRelabelSites query owner base true).card = j₀ ∧
      (alignedOwnerRelabelSites query owner base false).card = j₁} =
      4 ^ l *
        (((alignedBasePrivateSites query).card - (alignedBasePrivateSites base).card - d).choose j₀ *
          (Fintype.card I - (alignedBasePrivateSites query).card).choose j₁) * 3 ^ (j₀ + j₁) := by
  let Q := alignedBasePrivateSites query
  let B := alignedBasePrivateSites base
  let F := B \ O
  let P := (Q \ B) \ O
  let U := Qᶜ
  let A := Bool × Bool
  let refP := fun i : P => (base i.val).getD (false,false)
  let refU := fun i : U => (base i.val).getD (false,false)
  let join := (alignedOwnerLabelSplitEquiv (A := A) Q B O l d
    (alignedDescends_private_subset hq) ho).trans (alignedOwnerFixedMaskEquiv O).symm
  let eligible := fun (ow : I → Option A) =>
    (alignedOwnerRelabelSites query ow base true).card = j₀ ∧
      (alignedOwnerRelabelSites query ow base false).card = j₁
  have hsplit (x : (F → A) × (P → A) × (U → A)) :
      (alignedLabelChanges refP x.2.1).card = j₀ ∧ (alignedLabelChanges refU x.2.2).card = j₁ ↔
        eligible (join x).val := by
    let ow := join x
    have hO : alignedBasePrivateSites ow.val = O := ow.property
    have hr := alignedOwnerRelabelSites_concrete_regions query ow.val base hq
      (fun i hi => ho.1 ((Finset.ext_iff.mp hO _).mp hi))
    dsimp only at hr
    rw [hO] at hr
    have he := alignedOwnerLabelSplitEquiv_eval (A := A) Q B O l d
      (alignedDescends_private_subset hq) ho x.1 x.2.1 x.2.2
    have hp : (fun i : P => (ow.val i.val).getD (false,false)) = x.2.1 := by
      funext i
      have hi : i.val ∈ Oᶜ := Finset.mem_compl.mpr (Finset.mem_sdiff.mp i.property).2
      simpa [ow, join, alignedOwnerFixedMaskEquiv, Finset.mem_compl.mp hi] using he.1 i hi
    have hu : (fun i : U => (ow.val i.val).getD (false,false)) = x.2.2 := by
      funext i
      have hi : i.val ∈ Oᶜ :=
        Finset.mem_compl.mpr (fun h => Finset.mem_compl.mp i.property (ho.1 h))
      simpa [ow, join, alignedOwnerFixedMaskEquiv, Finset.mem_compl.mp hi] using he.2 i hi
    change _ ↔ eligible ow.val
    unfold eligible
    rw [hr.1, hr.2, hp, hu]
  let e := (Equiv.subtypeSubtypeEquivSubtypeInter (fun ow => alignedBasePrivateSites ow = O)
    eligible).symm.trans (join.subtypeEquiv hsplit).symm
  let pack : {x : (F → A) × (P → A) × (U → A) //
      (alignedLabelChanges refP x.2.1).card = j₀ ∧ (alignedLabelChanges refU x.2.2).card = j₁} ≃
      (F → A) × {p // (alignedLabelChanges refP p).card = j₀} ×
        {u // (alignedLabelChanges refU u).card = j₁} :=
    { toFun := fun x => ⟨x.val.1, ⟨x.val.2.1, x.property.1⟩, ⟨x.val.2.2, x.property.2⟩⟩
      invFun := fun x => ⟨⟨x.1, x.2.1.val, x.2.2.val⟩, x.2.1.property, x.2.2.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hcard := alignedSplitOwnerLabel_card (F := ↥F) refP refU j₀ j₁
  have hregions := alignedOwnerLabelRegions Q B O l d (alignedDescends_private_subset hq) ho
  dsimp only at hregions
  simp only [Fintype.card_coe] at hcard
  rw [show F.card = l from hregions.1,
    show P.card = Q.card - B.card - d from hregions.2.1,
    show U.card = Fintype.card I - Q.card from hregions.2.2.1] at hcard
  exact (Nat.card_congr (e.trans pack)).trans hcard

/-- Enumerate labelings of a prescribed owner mask by listing the free
labels and the two independent prescribed-edit lists. -/
def alignedOwnerEditedLabelings {I : Type*} [Fintype I] [DecidableEq I]
    (query base : I → Option (Bool × Bool)) (O : Finset I) (l d j₀ j₁ : ℕ)
    (hq : AlignedDescends query base)
    (ho : AlignedOwnerMaskEligible (alignedBasePrivateSites query) (alignedBasePrivateSites base) O l d) :
    Finset (I → Option (Bool × Bool)) :=
  let Q := alignedBasePrivateSites query
  let B := alignedBasePrivateSites base
  let F := B \ O
  let P := (Q \ B) \ O
  let U := Qᶜ
  let A := Bool × Bool
  let refP := fun i : P => (base i.val).getD (false,false)
  let refU := fun i : U => (base i.val).getD (false,false)
  let join := (alignedOwnerLabelSplitEquiv (A := A) Q B O l d
    (alignedDescends_private_subset hq) ho).trans (alignedOwnerFixedMaskEquiv O).symm
  ((Finset.univ : Finset (F → A)) ×ˢ (alignedLabelEditWords refP j₀ ×ˢ
    alignedLabelEditWords refU j₁)).map (join.toEmbedding.trans (Function.Embedding.subtype _))

theorem alignedOwnerEditedLabelings_spec {I : Type*} [Fintype I] [DecidableEq I]
    (query base : I → Option (Bool × Bool)) (O : Finset I) (l d j₀ j₁ : ℕ)
    (hq : AlignedDescends query base)
    (ho : AlignedOwnerMaskEligible (alignedBasePrivateSites query) (alignedBasePrivateSites base) O l d)
    (word : I → Option (Bool × Bool)) :
    word ∈ alignedOwnerEditedLabelings query base O l d j₀ j₁ hq ho ↔
      alignedBasePrivateSites word = O ∧
      (alignedOwnerRelabelSites query word base true).card = j₀ ∧
      (alignedOwnerRelabelSites query word base false).card = j₁ := by
  let Q := alignedBasePrivateSites query
  let B := alignedBasePrivateSites base
  let F := B \ O
  let P := (Q \ B) \ O
  let U := Qᶜ
  let A := Bool × Bool
  let refP := fun i : P => (base i.val).getD (false,false)
  let refU := fun i : U => (base i.val).getD (false,false)
  let join := (alignedOwnerLabelSplitEquiv (A := A) Q B O l d
    (alignedDescends_private_subset hq) ho).trans (alignedOwnerFixedMaskEquiv O).symm
  let eligible := fun (ow : I → Option A) =>
    (alignedOwnerRelabelSites query ow base true).card = j₀ ∧
      (alignedOwnerRelabelSites query ow base false).card = j₁
  have hsplit (x : (F → A) × (P → A) × (U → A)) :
      (alignedLabelChanges refP x.2.1).card = j₀ ∧ (alignedLabelChanges refU x.2.2).card = j₁ ↔
        eligible (join x).val := by
    let ow := join x
    have hO : alignedBasePrivateSites ow.val = O := ow.property
    have hr := alignedOwnerRelabelSites_concrete_regions query ow.val base hq
      (fun i hi => ho.1 ((Finset.ext_iff.mp hO _).mp hi))
    dsimp only at hr
    rw [hO] at hr
    have he := alignedOwnerLabelSplitEquiv_eval (A := A) Q B O l d
      (alignedDescends_private_subset hq) ho x.1 x.2.1 x.2.2
    have hp : (fun i : P => (ow.val i.val).getD (false,false)) = x.2.1 := by
      funext i
      have hi : i.val ∈ Oᶜ := Finset.mem_compl.mpr (Finset.mem_sdiff.mp i.property).2
      simpa [ow, join, alignedOwnerFixedMaskEquiv, Finset.mem_compl.mp hi] using he.1 i hi
    have hu : (fun i : U => (ow.val i.val).getD (false,false)) = x.2.2 := by
      funext i
      have hi : i.val ∈ Oᶜ :=
        Finset.mem_compl.mpr (fun h => Finset.mem_compl.mp i.property (ho.1 h))
      simpa [ow, join, alignedOwnerFixedMaskEquiv, Finset.mem_compl.mp hi] using he.2 i hi
    change _ ↔ eligible ow.val
    unfold eligible
    rw [hr.1, hr.2, hp, hu]
  unfold alignedOwnerEditedLabelings
  rw [Finset.mem_map]
  constructor
  · rintro ⟨x,hx,rfl⟩
    have he := (Finset.mem_product.mp (Finset.mem_product.mp hx).2)
    exact ⟨(join x).property, (hsplit x).mp
      ⟨(alignedLabelEditWords_spec _ _ _).mp he.1, (alignedLabelEditWords_spec _ _ _).mp he.2⟩⟩
  · rintro ⟨hm,he⟩
    let w : {word // alignedBasePrivateSites word = O} := ⟨word,hm⟩
    obtain ⟨x,hx⟩ := join.surjective w
    have he' := (hsplit x).mpr (show eligible (join x).val by rw [hx]; exact he)
    exact ⟨x, Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_product.mpr
      ⟨(alignedLabelEditWords_spec _ _ _).mpr he'.1, (alignedLabelEditWords_spec _ _ _).mpr he'.2⟩⟩,
      congrArg Subtype.val hx⟩

/-- The integer numerator of a conditional potential term when the
Bernoulli rate is `takeRate / denominator` and skipped factors are one. -/
def alignedSamplingIntegerTerm {C : Type*} (remaining : Finset C)
    (denominator takeRate cap bound priorWeight : ℕ) (take : C → ℕ) : ℕ :=
  2 ^ (cap - bound) * priorWeight *
    ∏ c ∈ remaining, (denominator - takeRate + takeRate * take c)

theorem alignedSamplingIntegerTerm_correct {C : Type*} (remaining : Finset C)
    (denominator takeRate cap bound priorWeight : ℕ) (take : C → ℕ)
    (positive : 0 < denominator) (rate : takeRate ≤ denominator) (hbound : bound ≤ cap) :
    ((priorWeight : ℚ) / 2 ^ bound) *
      (∏ c ∈ remaining, ((1 - (takeRate : ℚ) / denominator) + (takeRate : ℚ) / denominator * take c)) =
      (alignedSamplingIntegerTerm remaining denominator takeRate cap bound priorWeight take : ℚ) /
        (2 ^ cap * (denominator : ℚ) ^ remaining.card) := by
  have hd : (denominator : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt positive
  have hf (c : C) :
      1 - (takeRate : ℚ) / denominator + (takeRate : ℚ) / denominator * take c =
        ((denominator - takeRate + takeRate * take c : ℕ) : ℚ) / denominator := by
    rw [Nat.cast_add, Nat.cast_sub rate, Nat.cast_mul]
    field_simp
  simp only [hf, Finset.prod_div_distrib, Finset.prod_const, alignedSamplingIntegerTerm,
    Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_prod]
  have hp : (2 : ℚ) ^ (cap - bound) * 2 ^ bound = 2 ^ cap := by
    rw [← pow_add, Nat.sub_add_cancel hbound]
  field_simp
  linear_combination -((priorWeight : ℚ) *
    ∏ c ∈ remaining, ((denominator - takeRate + takeRate * take c : ℕ) : ℚ)) * hp

/-- A bit-width bound for one scaled term. The prior weight accounts for the
previous decisions, and the denominator bound controls each remaining
Bernoulli factor. -/
theorem alignedSamplingIntegerTerm_le_pow {C : Type*} (remaining : Finset C)
    (denominator takeRate cap bound priorWeight decisions bits : ℕ) (take : C → ℕ)
    (rate : takeRate ≤ denominator) (denBound : denominator ≤ 2 ^ bits)
    (prefixBound : priorWeight ≤ 2 ^ decisions) (takeBound : ∀ c ∈ remaining, take c ≤ 2) :
    alignedSamplingIntegerTerm remaining denominator takeRate cap bound priorWeight take ≤
      2 ^ (cap + decisions + (bits + 1) * remaining.card) := by
  have hprod : (∏ c ∈ remaining, (denominator - takeRate + takeRate * take c)) ≤
      (2 ^ (bits + 1)) ^ remaining.card := by
    rw [← Finset.prod_const]
    apply Finset.prod_le_prod'
    intro c hc
    have ht := Nat.mul_le_mul_left takeRate (takeBound c hc)
    rw [Nat.pow_succ]
    omega
  rw [alignedSamplingIntegerTerm, pow_add, pow_add, pow_mul]
  exact Nat.mul_le_mul
    (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)) prefixBound) hprod

/-- A conditional potential with one multiplicative factor for each
unassigned choice and a current weight for each bad event. -/
def alignedSamplingPotential {C E : Type*} (remaining : Finset C) (events : Finset E)
    (p : ℚ) (skip take : E → C → ℚ) (weight : E → ℚ) : ℚ :=
  ∑ e ∈ events, weight e * ∏ c ∈ remaining, ((1-p) * skip e c + p * take e c)

theorem alignedSamplingPotential_insert {C E : Type*} [DecidableEq C]
    (remaining : Finset C) (events : Finset E) (c : C) (hc : c ∉ remaining)
    (p : ℚ) (skip take : E → C → ℚ) (weight : E → ℚ) :
    alignedSamplingPotential (insert c remaining) events p skip take weight =
      (1-p) * alignedSamplingPotential remaining events p skip take (fun e => weight e * skip e c) +
        p * alignedSamplingPotential remaining events p skip take (fun e => weight e * take e c) := by
  unfold alignedSamplingPotential
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  rw [Finset.prod_insert hc]
  ring

/-- Both branch potentials share one positive denominator, so comparing
the integer sums preserves the sampler's choice, including ties. -/
theorem alignedSamplingPotential_le_iff_integer {C E : Type*}
    (remaining : Finset C) (events : Finset E) (denominator takeRate cap : ℕ)
    (bound left right : E → ℕ) (take : E → C → ℕ)
    (positive : 0 < denominator) (rate : takeRate ≤ denominator)
    (hbound : ∀ e ∈ events, bound e ≤ cap) :
    alignedSamplingPotential remaining events ((takeRate : ℚ) / denominator)
      (fun _ _ => 1) (fun e c => (take e c : ℚ)) (fun e => (left e : ℚ) / 2 ^ bound e) ≤
    alignedSamplingPotential remaining events ((takeRate : ℚ) / denominator)
      (fun _ _ => 1) (fun e c => (take e c : ℚ)) (fun e => (right e : ℚ) / 2 ^ bound e) ↔
    (∑ e ∈ events, alignedSamplingIntegerTerm remaining denominator takeRate cap (bound e)
      (left e) (take e)) ≤
    (∑ e ∈ events, alignedSamplingIntegerTerm remaining denominator takeRate cap (bound e)
      (right e) (take e)) := by
  let scale : ℚ := 2 ^ cap * (denominator : ℚ) ^ remaining.card
  have hscale : 0 < scale := by
    have hd : (0 : ℚ) < denominator := by exact_mod_cast positive
    dsimp [scale]
    positivity
  have scaleSum (weight : E → ℕ) :
      alignedSamplingPotential remaining events ((takeRate : ℚ) / denominator)
        (fun _ _ => 1) (fun e c => (take e c : ℚ)) (fun e => (weight e : ℚ) / 2 ^ bound e) =
      ((∑ e ∈ events, alignedSamplingIntegerTerm remaining denominator takeRate cap (bound e)
        (weight e) (take e) : ℕ) : ℚ) / scale := by
    unfold alignedSamplingPotential
    simp only [mul_one, Nat.cast_sum, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro e he
    exact alignedSamplingIntegerTerm_correct remaining denominator takeRate cap (bound e)
      (weight e) (take e) positive rate (hbound e he)
  rw [scaleSum left, scaleSum right, div_le_div_iff_of_pos_right hscale]
  exact_mod_cast Iff.rfl

/-- Assign each candidate to the branch with smaller conditional
potential. Choosing the skip branch resolves ties deterministically. -/
def alignedSampleChoices {C E : Type*} [DecidableEq C]
    (events : Finset E) (p : ℚ) (skip take : E → C → ℚ) :
    List C → (E → ℚ) → Finset C
  | [], _ => ∅
  | c :: rest, weight =>
    let wSkip := fun e => weight e * skip e c
    let wTake := fun e => weight e * take e c
    if alignedSamplingPotential rest.toFinset events p skip take wSkip ≤
        alignedSamplingPotential rest.toFinset events p skip take wTake then
      alignedSampleChoices events p skip take rest wSkip
    else insert c (alignedSampleChoices events p skip take rest wTake)

theorem alignedSampleChoices_subset {C E : Type*} [DecidableEq C]
    (events : Finset E) (p : ℚ) (skip take : E → C → ℚ)
    (schedule : List C) (weight : E → ℚ) :
    alignedSampleChoices events p skip take schedule weight ⊆ schedule.toFinset := by
  induction schedule generalizing weight with
  | nil => simp [alignedSampleChoices]
  | cons c rest ih =>
    simp only [alignedSampleChoices, List.toFinset_cons]
    split
    · exact (ih _).trans (Finset.subset_insert _ _)
    · exact Finset.insert_subset_insert c (ih _)

/-- Count event terms and candidate factors visited when evaluating both
potentials at each decision. Weight evaluation and rational arithmetic
are charged separately. -/
def alignedSampleChoicesCounted {C E : Type*} [DecidableEq C]
    (events : Finset E) (p : ℚ) (skip take : E → C → ℚ) :
    List C → (E → ℚ) → Finset C × ℕ
  | [], _ => (∅, 0)
  | c :: rest, weight =>
    let wSkip := fun e => weight e * skip e c
    let wTake := fun e => weight e * take e c
    let work := 2 * events.card * (rest.toFinset.card + 1)
    if alignedSamplingPotential rest.toFinset events p skip take wSkip ≤
        alignedSamplingPotential rest.toFinset events p skip take wTake then
      let result := alignedSampleChoicesCounted events p skip take rest wSkip
      (result.1, work + result.2)
    else
      let result := alignedSampleChoicesCounted events p skip take rest wTake
      (insert c result.1, work + result.2)

theorem alignedSampleChoicesCounted_correct {C E : Type*} [DecidableEq C]
    (events : Finset E) (p : ℚ) (skip take : E → C → ℚ)
    (schedule : List C) (weight : E → ℚ) :
    (alignedSampleChoicesCounted events p skip take schedule weight).1 =
      alignedSampleChoices events p skip take schedule weight ∧
    (alignedSampleChoicesCounted events p skip take schedule weight).2 ≤
      2 * events.card * schedule.length ^ 2 := by
  induction schedule generalizing weight with
  | nil => simp [alignedSampleChoicesCounted, alignedSampleChoices]
  | cons c rest ih =>
    have extend (steps : ℕ) (hsteps : steps ≤ 2 * events.card * rest.length ^ 2) :
        2 * events.card * (rest.toFinset.card + 1) + steps ≤
          2 * events.card * (c :: rest).length ^ 2 := by
      have hc : rest.toFinset.card ≤ rest.length := List.toFinset_card_le _
      have hlen : rest.length + 1 + rest.length ^ 2 ≤ (rest.length + 1)^2 := by nlinarith
      calc
        _ ≤ 2 * events.card * (rest.length + 1) + 2 * events.card * rest.length ^ 2 :=
          Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.succ_le_succ hc)) hsteps
        _ = 2 * events.card * (rest.length + 1 + rest.length ^ 2) :=
          (Nat.mul_add (2 * events.card) (rest.length + 1) (rest.length ^ 2)).symm
        _ ≤ _ := Nat.mul_le_mul_left _ hlen
    simp only [alignedSampleChoicesCounted, alignedSampleChoices]
    split
    · exact ⟨(ih _).1, extend _ (ih _).2⟩
    · exact ⟨congrArg (insert c) (ih _).1, extend _ (ih _).2⟩

private theorem samplingVectorGetOfFn {α : Type*} {n : ℕ} (f : Fin n → α) (i : Fin n) :
    (Vector.ofFn f).get i = f i := by
  change (Vector.ofFn f)[i.val] = _
  rw [Vector.getElem_ofFn]

private theorem samplingVectorSum {A : Type*} [AddCommMonoid A] {n : ℕ} (vector : Vector A n) :
    vector.toList.sum = ∑ i : Fin n, vector.get i := by
  have h : vector.toList = List.ofFn vector.get := by
    apply List.ext_getElem
    · simp
    · intro i h₁ h₂
      simp [Vector.get]
  rw [h, List.sum_ofFn]

/-- Cache each event's contribution including the factors for all
remaining choices. A decision removes the current factor by division,
then applies the two possible event updates. -/
def alignedSampleChoicesCachedWork {C : Type*} [DecidableEq C] {n : ℕ}
    (p : ℚ) (skip take : Fin n → C → ℚ) : List C → Vector ℚ n → Finset C × ℕ
  | [], _ => (∅, 0)
  | c :: rest, current =>
    let tail := Vector.ofFn fun e => current.get e / ((1-p) * skip e c + p * take e c)
    let wSkip := Vector.ofFn fun e => tail.get e * skip e c
    let wTake := Vector.ofFn fun e => tail.get e * take e c
    let stepWork := 5 * n + 1
    if wSkip.toList.sum ≤ wTake.toList.sum then
      let result := alignedSampleChoicesCachedWork p skip take rest wSkip
      (result.1, stepWork + result.2)
    else
      let result := alignedSampleChoicesCachedWork p skip take rest wTake
      (insert c result.1, stepWork + result.2)

/-- Charge one division, two branch-weight multiplications, and two sum
additions per event, plus one comparison per decision. Computing the
current factor and evaluating the input predicates are separate charges. -/
theorem alignedSampleChoicesCachedWork_steps {C : Type*} [DecidableEq C] {n : ℕ}
    (p : ℚ) (skip take : Fin n → C → ℚ) (schedule : List C) (current : Vector ℚ n) :
    (alignedSampleChoicesCachedWork p skip take schedule current).2 =
      (5 * n + 1) * schedule.length := by
  induction schedule generalizing current with
  | nil => simp [alignedSampleChoicesCachedWork]
  | cons c rest ih =>
    simp only [alignedSampleChoicesCachedWork, List.length_cons]
    split <;> rw [ih, Nat.mul_succ, Nat.add_comm]

def alignedSampleChoicesCached {C : Type*} [DecidableEq C] {n : ℕ}
    (p : ℚ) (skip take : Fin n → C → ℚ) (schedule : List C) (current : Vector ℚ n) : Finset C :=
  (alignedSampleChoicesCachedWork p skip take schedule current).1

private theorem alignedSampleChoicesCached_cons {C : Type*} [DecidableEq C] {n : ℕ}
    (p : ℚ) (skip take : Fin n → C → ℚ) (c : C) (rest : List C) (current : Vector ℚ n) :
    alignedSampleChoicesCached p skip take (c :: rest) current =
      let tail := Vector.ofFn fun e => current.get e / ((1-p) * skip e c + p * take e c)
      let wSkip := Vector.ofFn fun e => tail.get e * skip e c
      let wTake := Vector.ofFn fun e => tail.get e * take e c
      if wSkip.toList.sum ≤ wTake.toList.sum then
        alignedSampleChoicesCached p skip take rest wSkip
      else insert c (alignedSampleChoicesCached p skip take rest wTake) := by
  simp only [alignedSampleChoicesCached, alignedSampleChoicesCachedWork]
  split <;> simp_all

theorem alignedSampleChoicesCached_correct {C : Type*} [DecidableEq C] {n : ℕ}
    (p : ℚ) (skip take : Fin n → C → ℚ)
    (factor : ∀ e c, (1-p) * skip e c + p * take e c ≠ 0)
    (schedule : List C) (unique : schedule.Nodup) (weight : Fin n → ℚ)
    (current : Vector ℚ n)
    (stored : ∀ e, current.get e =
      weight e * ∏ c ∈ schedule.toFinset, ((1-p) * skip e c + p * take e c)) :
    alignedSampleChoicesCached p skip take schedule current =
      alignedSampleChoices Finset.univ p skip take schedule weight := by
  induction schedule generalizing weight current with
  | nil => rfl
  | cons c rest ih =>
    have fresh : c ∉ rest.toFinset := by simpa using (List.nodup_cons.mp unique).1
    have htail (e : Fin n) : current.get e / ((1-p) * skip e c + p * take e c) =
        weight e * ∏ x ∈ rest.toFinset, ((1-p) * skip e x + p * take e x) := by
      rw [stored, List.toFinset_cons, Finset.prod_insert fresh,
        ← mul_assoc, mul_comm (weight e), mul_assoc, mul_div_cancel_left₀ _ (factor e c)]
    let tail := Vector.ofFn fun e => current.get e / ((1-p) * skip e c + p * take e c)
    let s := Vector.ofFn fun e => tail.get e * skip e c
    let t := Vector.ofFn fun e => tail.get e * take e c
    have cache (f : Fin n → C → ℚ) (e : Fin n) :
        (Vector.ofFn fun e => tail.get e * f e c).get e =
          (weight e * f e c) * ∏ x ∈ rest.toFinset, ((1-p) * skip e x + p * take e x) := by
      simp only [tail, samplingVectorGetOfFn, htail]
      ac_rfl
    have hs : s.toList.sum = alignedSamplingPotential rest.toFinset Finset.univ p skip take
        (fun e => weight e * skip e c) := by
      rw [samplingVectorSum]
      exact Finset.sum_congr rfl (fun e _ => cache skip e)
    have ht : t.toList.sum = alignedSamplingPotential rest.toFinset Finset.univ p skip take
        (fun e => weight e * take e c) := by
      rw [samplingVectorSum]
      exact Finset.sum_congr rfl (fun e _ => cache take e)
    rw [alignedSampleChoicesCached_cons]
    unfold alignedSampleChoices
    change (if s.toList.sum ≤ t.toList.sum then alignedSampleChoicesCached p skip take rest s
      else insert c (alignedSampleChoicesCached p skip take rest t)) = _
    rw [hs, ht]
    split
    · rename_i h
      simp only [if_pos h]
      exact ih (List.nodup_cons.mp unique).2 _ s (cache skip)
    · rename_i h
      simp only [if_neg h]
      exact congrArg (insert c) (ih (List.nodup_cons.mp unique).2 _ t (cache take))

/-- Construct the initial event terms once, then update the cached terms
throughout the sampler. -/
def alignedSampleChoicesIndexedWork {C : Type*} [DecidableEq C] {n : ℕ}
    (p : ℚ) (skip take : Fin n → C → ℚ) (schedule : List C) (weight : Fin n → ℚ) :
    Finset C × ℕ :=
  let candidates := schedule.toFinset
  let initial := Vector.ofFn fun e =>
    weight e * ∏ c ∈ candidates, ((1-p) * skip e c + p * take e c)
  alignedSampleChoicesCachedWork p skip take schedule initial

theorem alignedSampleChoicesIndexedWork_steps {C : Type*} [DecidableEq C] {n : ℕ}
    (p : ℚ) (skip take : Fin n → C → ℚ) (schedule : List C) (weight : Fin n → ℚ) :
    (alignedSampleChoicesIndexedWork p skip take schedule weight).2 =
      (5 * n + 1) * schedule.length :=
  alignedSampleChoicesCachedWork_steps p skip take schedule _

def alignedSampleChoicesIndexed {C : Type*} [DecidableEq C] {n : ℕ}
    (p : ℚ) (skip take : Fin n → C → ℚ) (schedule : List C) (weight : Fin n → ℚ) : Finset C :=
  (alignedSampleChoicesIndexedWork p skip take schedule weight).1

theorem alignedSampleChoicesIndexed_correct {C : Type*} [DecidableEq C] {n : ℕ}
    (p : ℚ) (skip take : Fin n → C → ℚ)
    (factor : ∀ e c, (1-p) * skip e c + p * take e c ≠ 0)
    (schedule : List C) (unique : schedule.Nodup) (weight : Fin n → ℚ) :
    alignedSampleChoicesIndexed p skip take schedule weight =
      alignedSampleChoices Finset.univ p skip take schedule weight := by
  unfold alignedSampleChoicesIndexed
  exact alignedSampleChoicesCached_correct p skip take factor schedule unique weight _
    (fun e => samplingVectorGetOfFn _ e)

/-- The integer cache removes the current Bernoulli factor exactly, then
compares the two candidate sums at their common scale. -/
def alignedSampleChoicesIntegerWork {C : Type*} [DecidableEq C] {n : ℕ}
    (denominator takeRate : ℕ) (take : Fin n → C → ℕ) :
    List C → Vector ℕ n → List C × ℕ
  | [], _ => ([], 0)
  | c :: rest, current =>
    let skip := Vector.ofFn fun e =>
      current.get e / (denominator - takeRate + takeRate * take e c)
    let chosen := Vector.ofFn fun e => skip.get e * take e c
    let work := 7 * n + 1
    if skip.toList.sum ≤ chosen.toList.sum then
      let result := alignedSampleChoicesIntegerWork denominator takeRate take rest skip
      (result.1, work + result.2)
    else
      let result := alignedSampleChoicesIntegerWork denominator takeRate take rest chosen
      (c :: result.1, work + result.2)

theorem alignedSampleChoicesIntegerWork_sublist {C : Type*} [DecidableEq C] {n : ℕ}
    (denominator takeRate : ℕ) (take : Fin n → C → ℕ)
    (schedule : List C) (current : Vector ℕ n) :
    (alignedSampleChoicesIntegerWork denominator takeRate take schedule current).1.Sublist
      schedule := by
  induction schedule generalizing current with
  | nil => exact List.Sublist.slnil
  | cons c rest ih =>
    simp only [alignedSampleChoicesIntegerWork]
    split
    · exact (ih _).cons c
    · exact (ih _).cons_cons c

def alignedSampleChoicesIntegerLoop {C : Type*} [DecidableEq C] {n : ℕ}
    (denominator takeRate : ℕ) (take : Fin n → C → ℕ)
    (schedule : List C) (current : Vector ℕ n) : Finset C :=
  (alignedSampleChoicesIntegerWork denominator takeRate take schedule current).1.toFinset

/-- Charge three operations for the Bernoulli factor, one division, one
branch multiplication and two sum additions per event, plus one
comparison per candidate. Access and construction costs are separate. -/
theorem alignedSampleChoicesIntegerWork_steps {C : Type*} [DecidableEq C] {n : ℕ}
    (denominator takeRate : ℕ) (take : Fin n → C → ℕ)
    (schedule : List C) (current : Vector ℕ n) :
    (alignedSampleChoicesIntegerWork denominator takeRate take schedule current).2 =
      (7 * n + 1) * schedule.length := by
  induction schedule generalizing current with
  | nil => simp [alignedSampleChoicesIntegerWork]
  | cons c rest ih =>
    simp only [alignedSampleChoicesIntegerWork, List.length_cons]
    split <;> rw [ih, Nat.mul_succ, Nat.add_comm]

/-- The chosen branch has no more total cache mass than the input.
Both sums used in the comparison are at most twice that input mass. -/
theorem alignedSamplingIntegerStep_sum_bounds {C : Type*} {n : ℕ}
    (denominator takeRate : ℕ) (take : Fin n → C → ℕ) (c : C)
    (current : Vector ℕ n) (htake : ∀ e, take e c ≤ 2) :
    let skip := Vector.ofFn fun e =>
      current.get e / (denominator - takeRate + takeRate * take e c)
    let chosen := Vector.ofFn fun e => skip.get e * take e c
    skip.toList.sum ≤ current.toList.sum ∧
      chosen.toList.sum ≤ 2 * current.toList.sum ∧
      (if skip.toList.sum ≤ chosen.toList.sum then skip else chosen).toList.sum ≤
        current.toList.sum := by
  dsimp only
  let skip := Vector.ofFn fun e =>
    current.get e / (denominator - takeRate + takeRate * take e c)
  let chosen := Vector.ofFn fun e => skip.get e * take e c
  change skip.toList.sum ≤ current.toList.sum ∧
    chosen.toList.sum ≤ 2 * current.toList.sum ∧
    (if skip.toList.sum ≤ chosen.toList.sum then skip else chosen).toList.sum ≤
      current.toList.sum
  have hs : skip.toList.sum ≤ current.toList.sum := by
    rw [samplingVectorSum, samplingVectorSum]
    apply Finset.sum_le_sum
    intro e _
    rw [samplingVectorGetOfFn]
    exact Nat.div_le_self _ _
  have ht : chosen.toList.sum ≤ 2 * skip.toList.sum := by
    rw [samplingVectorSum, samplingVectorSum, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro e _
    rw [samplingVectorGetOfFn, Nat.mul_comm 2]
    exact Nat.mul_le_mul_left _ (htake e)
  refine ⟨hs, ht.trans (Nat.mul_le_mul_left _ hs), ?_⟩
  split
  · exact hs
  · rename_i h
    exact (Nat.le_of_lt (Nat.lt_of_not_ge h)).trans hs

private theorem alignedSampleChoicesIntegerLoop_cons {C : Type*} [DecidableEq C] {n : ℕ}
    (denominator takeRate : ℕ) (take : Fin n → C → ℕ)
    (c : C) (rest : List C) (current : Vector ℕ n) :
    alignedSampleChoicesIntegerLoop denominator takeRate take (c :: rest) current =
      let skip := Vector.ofFn fun e =>
        current.get e / (denominator - takeRate + takeRate * take e c)
      let chosen := Vector.ofFn fun e => skip.get e * take e c
      if skip.toList.sum ≤ chosen.toList.sum then
        alignedSampleChoicesIntegerLoop denominator takeRate take rest skip
      else insert c (alignedSampleChoicesIntegerLoop denominator takeRate take rest chosen) := by
  simp only [alignedSampleChoicesIntegerLoop, alignedSampleChoicesIntegerWork]
  split <;> simp_all

theorem alignedSampleChoicesIntegerLoop_correct {C : Type*} [DecidableEq C] {n : ℕ}
    (denominator takeRate cap : ℕ) (take : Fin n → C → ℕ)
    (rate : takeRate < denominator) (bound : Fin n → ℕ) (hbound : ∀ e, bound e ≤ cap)
    (schedule : List C) (unique : schedule.Nodup) (weight : Fin n → ℕ)
    (current : Vector ℕ n)
    (stored : ∀ e, current.get e = alignedSamplingIntegerTerm schedule.toFinset
      denominator takeRate cap (bound e) (weight e) (take e)) :
    alignedSampleChoicesIntegerLoop denominator takeRate take schedule current =
      alignedSampleChoices Finset.univ ((takeRate : ℚ) / denominator) (fun _ _ => 1)
        (fun e c => (take e c : ℚ)) schedule (fun e => (weight e : ℚ) / 2 ^ bound e) := by
  induction schedule generalizing weight current with
  | nil => rfl
  | cons c rest ih =>
    have fresh : c ∉ rest.toFinset := by simpa using (List.nodup_cons.mp unique).1
    let skip := Vector.ofFn fun e =>
      current.get e / (denominator - takeRate + takeRate * take e c)
    let chosen := Vector.ofFn fun e => skip.get e * take e c
    have hs (e : Fin n) : skip.get e = alignedSamplingIntegerTerm rest.toFinset
        denominator takeRate cap (bound e) (weight e) (take e) := by
      simp only [skip, samplingVectorGetOfFn, stored, alignedSamplingIntegerTerm,
        List.toFinset_cons, Finset.prod_insert fresh]
      let f := denominator - takeRate + takeRate * take e c
      have hf : 0 < f := Nat.add_pos_left (Nat.sub_pos_of_lt rate) _
      let z := 2 ^ (cap - bound e) * weight e
      let product := ∏ x ∈ rest.toFinset, (denominator - takeRate + takeRate * take e x)
      change z * (f * product) / f = z * product
      rw [← mul_assoc, mul_comm z f, mul_assoc, Nat.mul_div_cancel_left _ hf]
    have ht (e : Fin n) : chosen.get e = alignedSamplingIntegerTerm rest.toFinset
        denominator takeRate cap (bound e) (weight e * take e c) (take e) := by
      simp only [chosen, samplingVectorGetOfFn, hs, alignedSamplingIntegerTerm]
      ac_rfl
    have compare : skip.toList.sum ≤ chosen.toList.sum ↔
        alignedSamplingPotential rest.toFinset Finset.univ ((takeRate : ℚ) / denominator)
          (fun _ _ => 1) (fun e c => (take e c : ℚ)) (fun e => (weight e : ℚ) / 2 ^ bound e) ≤
        alignedSamplingPotential rest.toFinset Finset.univ ((takeRate : ℚ) / denominator)
          (fun _ _ => 1) (fun e c => (take e c : ℚ))
          (fun e => ((weight e * take e c : ℕ) : ℚ) / 2 ^ bound e) := by
      simp only [samplingVectorSum, hs, ht]
      exact (alignedSamplingPotential_le_iff_integer rest.toFinset Finset.univ denominator
        takeRate cap bound weight (fun e => weight e * take e c) take
        (by omega) rate.le (fun e _ => hbound e)).symm
    simp only [alignedSampleChoicesIntegerLoop_cons, alignedSampleChoices, mul_one]
    change (if skip.toList.sum ≤ chosen.toList.sum then
      alignedSampleChoicesIntegerLoop denominator takeRate take rest skip else
        insert c (alignedSampleChoicesIntegerLoop denominator takeRate take rest chosen)) = _
    by_cases h : skip.toList.sum ≤ chosen.toList.sum
    · have hr := compare.mp h
      simp only [Nat.cast_mul, mul_div_right_comm] at hr
      simp only [if_pos h, if_pos hr]
      exact ih (List.nodup_cons.mp unique).2 weight skip hs
    · have hn := fun h' => h (compare.mpr h')
      simp only [if_neg h, Nat.cast_mul, mul_div_right_comm] at hn ⊢
      simp only [if_neg hn]
      congr 1
      simpa only [Nat.cast_mul, mul_div_right_comm] using
        ih (List.nodup_cons.mp unique).2 (fun e => weight e * take e c) chosen ht

private theorem alignedSampling_foldl_mul {C : Type*} (factor : C → ℕ)
    (schedule : List C) (start : ℕ) :
    schedule.foldl (fun product c => product * factor c) start =
      start * (schedule.map factor).prod := by
  induction schedule generalizing start with
  | nil => simp
  | cons c rest ih => simp [ih, Nat.mul_assoc]

/-- Initialize the cache in one pass per event over a duplicate-free schedule. -/
def alignedSamplingIntegerInitial {C : Type*} {n : ℕ}
    (denominator takeRate cap : ℕ) (take : Fin n → C → ℕ) (schedule : List C)
    (bound weight : Fin n → ℕ) : Vector ℕ n :=
  let skipRate := denominator - takeRate
  Vector.ofFn fun e =>
    schedule.foldl (fun product c => product * (skipRate + takeRate * take e c))
      (2 ^ (cap - bound e) * weight e)

theorem alignedSamplingIntegerInitial_get {C : Type*} [DecidableEq C] {n : ℕ}
    (denominator takeRate cap : ℕ) (take : Fin n → C → ℕ) (schedule : List C)
    (unique : schedule.Nodup) (bound weight : Fin n → ℕ) (e : Fin n) :
    (alignedSamplingIntegerInitial denominator takeRate cap take schedule bound weight).get e =
      alignedSamplingIntegerTerm schedule.toFinset denominator takeRate cap
        (bound e) (weight e) (take e) := by
  simp only [alignedSamplingIntegerInitial, samplingVectorGetOfFn, alignedSampling_foldl_mul,
    alignedSamplingIntegerTerm, List.prod_toFinset _ unique]

/-- Initialize and run the integer sampler on a duplicate-free schedule. -/
def alignedSampleChoicesInteger {C : Type*} [DecidableEq C] {n : ℕ}
    (denominator takeRate cap : ℕ) (take : Fin n → C → ℕ) (schedule : List C)
    (unique : schedule.Nodup) (bound weight : Fin n → ℕ) : Finset C :=
  let initial := alignedSamplingIntegerInitial denominator takeRate cap take schedule bound weight
  let result := alignedSampleChoicesIntegerWork denominator takeRate take schedule initial
  ⟨result.1, (alignedSampleChoicesIntegerWork_sublist denominator takeRate take schedule initial).nodup unique⟩

/-- Bound the initial total mass, which bounds every selected cache's
total mass by `alignedSamplingIntegerStep_sum_bounds`. -/
theorem alignedSamplingInteger_initial_sum_le {C : Type*} {n : ℕ}
    (candidates : Finset C) (denominator takeRate cap bits : ℕ)
    (take : Fin n → C → ℕ) (bound : Fin n → ℕ)
    (rate : takeRate ≤ denominator) (hdenominator : denominator ≤ 2 ^ bits)
    (htake : ∀ e c, c ∈ candidates → take e c ≤ 2) :
    (Vector.ofFn fun e => alignedSamplingIntegerTerm candidates denominator takeRate cap
      (bound e) 1 (take e)).toList.sum ≤ n * 2 ^ (cap + (bits + 1) * candidates.card) := by
  rw [samplingVectorSum]
  calc
    _ ≤ ∑ _e : Fin n, 2 ^ (cap + (bits + 1) * candidates.card) := by
      apply Finset.sum_le_sum
      intro e _
      rw [samplingVectorGetOfFn]
      simpa using alignedSamplingIntegerTerm_le_pow candidates denominator takeRate cap
        (bound e) 1 0 bits (take e) rate hdenominator (by decide) (htake e)
    _ = _ := by simp

theorem alignedSampleChoicesInteger_correct {C : Type*} [DecidableEq C] {n : ℕ}
    (denominator takeRate cap : ℕ) (take : Fin n → C → ℕ)
    (rate : takeRate < denominator) (schedule : List C) (unique : schedule.Nodup)
    (bound weight : Fin n → ℕ) (hbound : ∀ e, bound e ≤ cap) :
    alignedSampleChoicesInteger denominator takeRate cap take schedule unique bound weight =
      alignedSampleChoices Finset.univ ((takeRate : ℚ) / denominator) (fun _ _ => 1)
        (fun e c => (take e c : ℚ)) schedule (fun e => (weight e : ℚ) / 2 ^ bound e) := by
  unfold alignedSampleChoicesInteger
  rw [List.toFinset_eq]
  change alignedSampleChoicesIntegerLoop denominator takeRate take schedule _ = _
  exact alignedSampleChoicesIntegerLoop_correct denominator takeRate cap take rate bound hbound
    schedule unique weight _
    (alignedSamplingIntegerInitial_get denominator takeRate cap take schedule unique bound weight)

/-- Numbering events changes neither potential sum nor the selected sample. -/
theorem alignedSampleChoices_reindex {C E : Type*} [DecidableEq C] {n : ℕ}
    (events : Finset E) (index : Fin n ≃ ↥events) (p : ℚ)
    (skip take : E → C → ℚ) (schedule : List C) (weight : E → ℚ) :
    alignedSampleChoices Finset.univ p (fun i => skip (index i).val)
      (fun i => take (index i).val) schedule (fun i => weight (index i).val) =
      alignedSampleChoices events p skip take schedule weight := by
  have pot (remaining : Finset C) (w : E → ℚ) :
      alignedSamplingPotential remaining Finset.univ p (fun i => skip (index i).val)
        (fun i => take (index i).val) (fun i => w (index i).val) =
      alignedSamplingPotential remaining events p skip take w := by
    unfold alignedSamplingPotential
    let term := fun e => w e * ∏ c ∈ remaining, ((1-p) * skip e c + p * take e c)
    calc
      _ = ∑ e : ↥events, term e.val := Fintype.sum_equiv index _ _ (fun _ => rfl)
      _ = _ := (Finset.sum_subtype events (fun _ => Iff.rfl) term).symm
  induction schedule generalizing weight with
  | nil => rfl
  | cons c rest ih =>
    simp only [alignedSampleChoices]
    rw [pot rest.toFinset (fun e => weight e * skip e c),
      pot rest.toFinset (fun e => weight e * take e c),
      ih (fun e => weight e * skip e c), ih (fun e => weight e * take e c)]

private theorem alignedSampling_left_le {p x y : ℚ} (hp : 0 ≤ p) (h : x ≤ y) :
    x ≤ (1-p)*x + p*y := by
  nlinarith [mul_nonneg hp (sub_nonneg.mpr h)]

private theorem alignedSampling_right_le {p x y : ℚ} (hp : p ≤ 1) (h : y ≤ x) :
    y ≤ (1-p)*x + p*y := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr h)]

/-- The deterministic sample has terminal potential no larger than the
initial Bernoulli potential. -/
theorem alignedSampleChoices_potential_le {C E : Type*} [DecidableEq C]
    (events : Finset E) (p : ℚ) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (skip take : E → C → ℚ)
    (schedule : List C) (hs : schedule.Nodup) (weight : E → ℚ) :
    let sampled := alignedSampleChoices events p skip take schedule weight
    (∑ e ∈ events, weight e * ∏ c ∈ schedule.toFinset,
      if c ∈ sampled then take e c else skip e c) ≤
        alignedSamplingPotential schedule.toFinset events p skip take weight := by
  dsimp only
  induction schedule generalizing weight with
  | nil => simp [alignedSamplingPotential]
  | cons c rest ih =>
    obtain ⟨hc, hr⟩ := List.nodup_cons.mp hs
    have hn : c ∉ rest.toFinset := by simpa using hc
    rw [List.toFinset_cons, alignedSamplingPotential_insert _ _ _ hn]
    simp only [alignedSampleChoices]
    split
    · rename_i hbranch
      let ws := fun e => weight e * skip e c
      have hsub := alignedSampleChoices_subset events p skip take rest ws
      have hnot : c ∉ alignedSampleChoices events p skip take rest ws := fun hm => hn (hsub hm)
      have hterm :
          (∑ e ∈ events, weight e * ∏ k ∈ insert c rest.toFinset,
            if k ∈ alignedSampleChoices events p skip take rest ws then take e k else skip e k) =
          ∑ e ∈ events, ws e * ∏ k ∈ rest.toFinset,
            if k ∈ alignedSampleChoices events p skip take rest ws then take e k else skip e k := by
        apply Finset.sum_congr rfl
        intro e _
        rw [Finset.prod_insert hn, if_neg hnot]
        simp only [ws, mul_assoc]
      rw [hterm]
      apply (ih hr ws).trans
      exact alignedSampling_left_le hp₀ hbranch
    · rename_i hbranch
      let wt := fun e => weight e * take e c
      let chosen := alignedSampleChoices events p skip take rest wt
      have hterm :
          (∑ e ∈ events, weight e * ∏ k ∈ insert c rest.toFinset,
            if k ∈ insert c chosen then take e k else skip e k) =
          ∑ e ∈ events, wt e * ∏ k ∈ rest.toFinset,
            if k ∈ chosen then take e k else skip e k := by
        apply Finset.sum_congr rfl
        intro e _
        rw [Finset.prod_insert hn, if_pos (Finset.mem_insert_self _ _), ← mul_assoc]
        congr 1
        apply Finset.prod_congr rfl
        intro k hk
        have hkc : k ≠ c := fun h => hn (h ▸ hk)
        simp [Finset.mem_insert, hkc]
      rw [hterm]
      apply (ih hr wt).trans
      exact alignedSampling_right_le hp₁ (le_of_lt (lt_of_not_ge hbranch))

/-- A coverage event has weight one until hit. A list-cap event starts at
`2^(-bound)` and doubles for each selected member. -/
def alignedCoverCapWeight {E : Type*} (cover : E → Bool) (bound : E → ℕ) (e : E) : ℚ :=
  if cover e then 1 else 1 / (2 : ℚ) ^ bound e

def alignedCoverCapTake {C E : Type*} [DecidableEq C]
    (cover : E → Bool) (members : E → Finset C) (e : E) (c : C) : ℚ :=
  if c ∈ members e then (if cover e then 0 else 2) else 1

theorem alignedCoverCap_terminal_cover {C E : Type*} [DecidableEq C]
    (cover : E → Bool) (members : E → Finset C) (bound : E → ℕ)
    (e : E) (he : cover e = true) (candidates sample : Finset C)
    (hmiss : Disjoint sample (members e)) :
    alignedCoverCapWeight cover bound e *
      ∏ c ∈ candidates, (if c ∈ sample then alignedCoverCapTake cover members e c else 1) = 1 := by
  rw [alignedCoverCapWeight, if_pos he, one_mul]
  apply Finset.prod_eq_one
  intro c _
  by_cases hc : c ∈ sample
  · have hn : c ∉ members e := fun hm => Finset.disjoint_left.mp hmiss hc hm
    simp [alignedCoverCapTake, hc, hn]
  · simp [hc]

theorem alignedCoverCap_terminal_list {C E : Type*} [DecidableEq C]
    (cover : E → Bool) (members : E → Finset C) (bound : E → ℕ)
    (e : E) (he : cover e = false) (candidates sample : Finset C)
    (hsub : sample ⊆ candidates) :
    alignedCoverCapWeight cover bound e *
      ∏ c ∈ candidates, (if c ∈ sample then alignedCoverCapTake cover members e c else 1) =
        (2 : ℚ) ^ (sample ∩ members e).card / (2 : ℚ) ^ bound e := by
  have hf : candidates.filter (fun c => c ∈ sample ∧ c ∈ members e) = sample ∩ members e := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_inter]
    exact ⟨And.right, fun h => ⟨hsub h.1, h⟩⟩
  rw [alignedCoverCapWeight, he]
  change (1 / (2 : ℚ) ^ bound e) *
      (∏ c ∈ candidates, if c ∈ sample then alignedCoverCapTake cover members e c else 1) = _
  have hp :
      (∏ c ∈ candidates, if c ∈ sample then alignedCoverCapTake cover members e c else 1) =
        ∏ _c ∈ sample ∩ members e, (2 : ℚ) := by
    rw [← hf, Finset.prod_filter]
    apply Finset.prod_congr rfl
    intro c _
    by_cases hc : c ∈ sample <;> simp [alignedCoverCapTake, he, hc]
  rw [hp, Finset.prod_const]
  ring

/-- An initial potential below one certifies every hit and every list
bound for the deterministic sample. -/
theorem alignedCoverCap_sample_correct {C E : Type*} [DecidableEq C]
    (events : Finset E) (cover : E → Bool) (members : E → Finset C) (bound : E → ℕ)
    (p : ℚ) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (schedule : List C) (hs : schedule.Nodup)
    (hpot : alignedSamplingPotential schedule.toFinset events p (fun _ _ => 1)
      (alignedCoverCapTake cover members) (alignedCoverCapWeight cover bound) < 1) :
    let sample := alignedSampleChoices events p (fun _ _ => 1)
      (alignedCoverCapTake cover members) schedule (alignedCoverCapWeight cover bound)
    ∀ e ∈ events, (cover e = true → (sample ∩ members e).Nonempty) ∧
      (cover e = false → (sample ∩ members e).card < bound e) := by
  let sample := alignedSampleChoices events p (fun _ _ => 1)
    (alignedCoverCapTake cover members) schedule (alignedCoverCapWeight cover bound)
  let terminal := fun e => alignedCoverCapWeight cover bound e *
    ∏ c ∈ schedule.toFinset, (if c ∈ sample then alignedCoverCapTake cover members e c else 1)
  have htotal : ∑ e ∈ events, terminal e < 1 :=
    (alignedSampleChoices_potential_le events p hp₀ hp₁ _ _ schedule hs _).trans_lt hpot
  have hnn (e) : 0 ≤ terminal e := by
    apply mul_nonneg
    · unfold alignedCoverCapWeight
      split <;> positivity
    · apply Finset.prod_nonneg
      intro c _
      by_cases hc : c ∈ sample
      · rw [if_pos hc]
        unfold alignedCoverCapTake
        split
        · split <;> norm_num
        · norm_num
      · rw [if_neg hc]
        norm_num
  dsimp only
  intro e hem
  have ht := (Finset.single_le_sum (fun j _ => hnn j) hem).trans_lt htotal
  constructor
  · intro he
    by_contra hn
    have hd : Disjoint sample (members e) :=
      Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp hn)
    have hone : terminal e = 1 :=
      alignedCoverCap_terminal_cover cover members bound e he _ _ hd
    rw [hone] at ht
    exact (lt_irrefl 1) ht
  · intro he
    have hsub : sample ⊆ schedule.toFinset := alignedSampleChoices_subset _ _ _ _ _ _
    have hratio : terminal e = (2 : ℚ) ^ (sample ∩ members e).card / (2 : ℚ) ^ bound e :=
      alignedCoverCap_terminal_list cover members bound e he _ _ hsub
    rw [hratio, div_lt_iff₀ (by positivity), one_mul] at ht
    exact (pow_lt_pow_iff_right₀ (by norm_num : (1 : ℚ) < 2)).mp ht

/-- Before sampling, the two bad-event terms depend only on how many
candidates belong to each event's list. -/
theorem alignedCoverCap_initial_eq {C E : Type*} [DecidableEq C]
    (candidates : Finset C) (events : Finset E)
    (cover : E → Bool) (members : E → Finset C) (bound : E → ℕ) (p : ℚ) :
    alignedSamplingPotential candidates events p (fun _ _ => 1)
      (alignedCoverCapTake cover members) (alignedCoverCapWeight cover bound) =
    ∑ e ∈ events, if cover e then (1-p) ^ (candidates ∩ members e).card
      else (1+p) ^ (candidates ∩ members e).card / (2 : ℚ) ^ bound e := by
  unfold alignedSamplingPotential
  apply Finset.sum_congr rfl
  intro e _
  have hf : candidates.filter (fun c => c ∈ members e) = candidates ∩ members e := by
    ext c
    simp
  have hp :
      (∏ c ∈ candidates, ((1-p) * 1 + p * alignedCoverCapTake cover members e c)) =
        (if cover e then 1-p else 1+p) ^ (candidates ∩ members e).card := by
    rw [← hf, ← Finset.prod_const, Finset.prod_filter]
    apply Finset.prod_congr rfl
    intro c _
    by_cases hc : c ∈ members e
    · cases he : cover e <;> simp [alignedCoverCapTake, hc, he]
      ring
    · simp [alignedCoverCapTake, hc]
  rw [hp]
  cases he : cover e <;> simp [alignedCoverCapWeight, he, div_eq_mul_inv, mul_comm]

/-- The two samples cover an incidence if some eligible sampled mask exists
and every eligible sampled mask has an eligible sampled label. -/
theorem alignedSampledOwner_exists {M L : Type*} [LinearOrder M] [LinearOrder L]
    (sampleMasks eligibleMasks : Finset M) (sampleLabels eligibleLabels : M → Finset L)
    (hm : (sampleMasks ∩ eligibleMasks).Nonempty)
    (hl : ∀ m ∈ sampleMasks ∩ eligibleMasks, (sampleLabels m ∩ eligibleLabels m).Nonempty) :
    ∃ m ∈ sampleMasks ∩ eligibleMasks, ∃ l ∈ sampleLabels m ∩ eligibleLabels m,
      alignedCanonicalOwner (sampleMasks ∩ eligibleMasks)
        (fun m => sampleLabels m ∩ eligibleLabels m) = some (m,l) :=
  alignedCanonicalOwner_exists _ _ hm hl

/-- If each sampled mask has at most `labelBound` routed labels, the
combined routed list has at most the product of the two list bounds. -/
theorem alignedTwoStageRoute_card_le {M L : Type*} [DecidableEq M] [DecidableEq L]
    (sampleMasks routeMasks : Finset M) (sampleLabels routeLabels : M → Finset L)
    (maskBound labelBound : ℕ)
    (hm : (sampleMasks ∩ routeMasks).card ≤ maskBound)
    (hl : ∀ m ∈ sampleMasks ∩ routeMasks, (sampleLabels m ∩ routeLabels m).card ≤ labelBound) :
    ((sampleMasks ∩ routeMasks).sigma (fun m => sampleLabels m ∩ routeLabels m)).card ≤
      maskBound * labelBound := by
  rw [Finset.card_sigma]
  calc
    _ ≤ ∑ _m ∈ sampleMasks ∩ routeMasks, labelBound := Finset.sum_le_sum hl
    _ = (sampleMasks ∩ routeMasks).card * labelBound := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ hm

/-- The canonical owner can be looked up in the bounded routed list
whenever the route contains the eligible selected mask and label. -/
theorem alignedSampledOwner_mem_route {M L : Type*} [LinearOrder M] [LinearOrder L]
    (sampleMasks eligibleMasks routeMasks : Finset M)
    (sampleLabels eligibleLabels routeLabels : M → Finset L)
    (hm : eligibleMasks ⊆ routeMasks)
    (hl : ∀ m ∈ eligibleMasks, eligibleLabels m ⊆ routeLabels m)
    (m : M) (l : L)
    (howner : alignedCanonicalOwner (sampleMasks ∩ eligibleMasks)
      (fun m => sampleLabels m ∩ eligibleLabels m) = some (m,l)) :
    (⟨m,l⟩ : Σ _ : M, L) ∈
      (sampleMasks ∩ routeMasks).sigma (fun m => sampleLabels m ∩ routeLabels m) := by
  have h := (alignedCanonicalOwner_eq_iff _ _ m l).mp howner
  obtain ⟨hms, hme⟩ := Finset.mem_inter.mp h.1.1
  obtain ⟨hls, hle⟩ := Finset.mem_inter.mp h.2.1
  exact Finset.mem_sigma.mpr
    ⟨Finset.mem_inter.mpr ⟨hms, hm hme⟩, Finset.mem_inter.mpr ⟨hls, hl m hme hle⟩⟩

/-- Independent block routes form a Cartesian product. Every tuple of
locally covered owners is present, with the product of local list bounds. -/
theorem alignedBlockOwnerRoute_card_le {B : Type*} [Fintype B] [DecidableEq B]
    {G : B → Type*} [∀ b, DecidableEq (G b)]
    (routes : ∀ b, Finset (G b)) (bound : B → ℕ)
    (h : ∀ b, (routes b).card ≤ bound b) :
    (Fintype.piFinset routes).card ≤ ∏ b, bound b := by
  rw [Fintype.card_piFinset]
  exact Finset.prod_le_prod' (fun b _ => h b)

theorem alignedBlockOwnerRoute_mem {B : Type*} [Fintype B] [DecidableEq B]
    {G : B → Type*} [∀ b, DecidableEq (G b)]
    (routes : ∀ b, Finset (G b)) (owner : ∀ b, G b) (h : ∀ b, owner b ∈ routes b) :
    owner ∈ Fintype.piFinset routes :=
  Fintype.mem_piFinset.mpr h

/-- Generate masks with prescribed deletion and insertion counts by
enumerating only subsets of the two required sizes. -/
def alignedOwnerEditMasks {I : Type*} [Fintype I] [DecidableEq I]
    (original : Finset I) (remove add : ℕ) : Finset (Finset I) :=
  let e := alignedOwnerMaskEligibleEquiv Finset.univ original (Finset.subset_univ _) remove add
  ((original.powersetCard remove).attach ×ˢ ((Finset.univ \ original).powersetCard add).attach).map
    (e.symm.toEmbedding.trans (Function.Embedding.subtype _))

theorem alignedOwnerEditMasks_spec {I : Type*} [Fintype I] [DecidableEq I]
    (original : Finset I) (remove add : ℕ) (mask : Finset I) :
    mask ∈ alignedOwnerEditMasks original remove add ↔
      (original \ mask).card = remove ∧ (mask \ original).card = add := by
  let e := alignedOwnerMaskEligibleEquiv Finset.univ original (Finset.subset_univ _) remove add
  rw [alignedOwnerEditMasks, Finset.mem_map]
  constructor
  · rintro ⟨edits,_,rfl⟩
    exact (e.symm edits).property.2
  · intro hm
    let target : {m // AlignedOwnerMaskEligible Finset.univ original m remove add} :=
      ⟨mask, Finset.subset_univ mask, hm⟩
    refine ⟨e target, Finset.mem_product.mpr ⟨by simp, by simp⟩, ?_⟩
    exact congrArg Subtype.val (e.symm_apply_apply target)

theorem alignedOwnerEditMasks_card {I : Type*} [Fintype I] [DecidableEq I]
    (original : Finset I) (remove add : ℕ) :
    (alignedOwnerEditMasks original remove add).card =
      original.card.choose remove * (Fintype.card I - original.card).choose add := by
  simp [alignedOwnerEditMasks, Finset.card_powersetCard, Finset.card_sdiff_of_subset]

/-- The first-layer list of a base keeps both edit counts and allows the
hidden sites to be any of its ordinary sites. -/
theorem alignedOwnerBaseMaskList_card {I : Type*} [Fintype I] [DecidableEq I]
    (basePrivate : Finset I) (l d : ℕ) :
    Nat.card {m : Finset I // (basePrivate \ m).card = l ∧ (m \ basePrivate).card = d} =
      basePrivate.card.choose l * (Fintype.card I - basePrivate.card).choose d := by
  let e : {m : Finset I // (basePrivate \ m).card = l ∧ (m \ basePrivate).card = d} ≃
      {m // AlignedOwnerMaskEligible (Finset.univ : Finset I) basePrivate m l d} :=
    Equiv.subtypeEquivRight (fun _ => ⟨fun h => ⟨Finset.subset_univ _, h⟩, And.right⟩)
  rw [Nat.card_congr e, alignedOwnerMaskEligible_card _ _ (Finset.subset_univ _)]
  simp

/-- The first-layer query list keeps only masks of the required size
contained in its private set. -/
theorem alignedOwnerQueryMaskList_card {I : Type*} [DecidableEq I]
    (queryPrivate : Finset I) (resolved : ℕ) :
    Nat.card {m : Finset I // m ⊆ queryPrivate ∧ m.card = queryPrivate.card - resolved} =
      queryPrivate.card.choose (queryPrivate.card - resolved) := by
  let e : {m : Finset I // m ⊆ queryPrivate ∧ m.card = queryPrivate.card - resolved} ≃
      ↥(queryPrivate.powersetCard (queryPrivate.card - resolved)) :=
    Equiv.subtypeEquivRight (fun _ => Finset.mem_powersetCard.symm)
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe, Finset.card_powersetCard]

/-- The base's two edit counts fix the owner's size, so every eligible
mask belongs to the query's unsampled route list. -/
theorem alignedOwnerMaskEligible_querySize {I : Type*} [DecidableEq I]
    (queryPrivate basePrivate ownerPrivate : Finset I) (l d : ℕ)
    (hbase : basePrivate ⊆ queryPrivate)
    (h : AlignedOwnerMaskEligible queryPrivate basePrivate ownerPrivate l d) :
    ownerPrivate.card = queryPrivate.card - (queryPrivate.card - basePrivate.card + l - d) := by
  have hb := Finset.card_sdiff_add_card_inter basePrivate ownerPrivate
  have ho := Finset.card_sdiff_add_card_inter ownerPrivate basePrivate
  rw [Finset.inter_comm ownerPrivate basePrivate] at ho
  have hbo := Finset.card_le_card hbase
  have hqo := Finset.card_le_card h.1
  rw [h.2.1] at hb
  rw [h.2.2] at ho
  omega

theorem alignedOwnerQueryMaskList_card_resolved {I : Type*} [DecidableEq I]
    (queryPrivate : Finset I) (resolved : ℕ) (hr : resolved ≤ queryPrivate.card) :
    Nat.card {m : Finset I // m ⊆ queryPrivate ∧ m.card = queryPrivate.card - resolved} =
      queryPrivate.card.choose resolved := by
  rw [alignedOwnerQueryMaskList_card, Nat.choose_symm hr]

/-- For a fixed candidate mask, the base list constrains the total number
of relabelings on ordinary sites retained by the owner. -/
theorem alignedOwnerBaseLabelList_card {I : Type*} [Fintype I] [DecidableEq I]
    (base : I → Option (Bool × Bool)) (mask : Finset I) (l d j : ℕ)
    (hl : (alignedBasePrivateSites base \ mask).card = l)
    (hd : (mask \ alignedBasePrivateSites base).card = d) :
    Nat.card {owner // alignedBasePrivateSites owner = mask ∧
      (alignedOwnerRelabelSites (fun _ => none) owner base true).card = j} =
      4 ^ l * (Fintype.card I - (alignedBasePrivateSites base).card - d).choose j * 3 ^ j := by
  let query : I → Option (Bool × Bool) := fun _ => none
  have hq : alignedBasePrivateSites query = Finset.univ := by
    ext i
    rw [mem_alignedBasePrivateSites]
    simp [query]
  have hdesc : AlignedDescends query base := by intro i label h; simp [query] at h
  have he : AlignedOwnerMaskEligible (alignedBasePrivateSites query)
      (alignedBasePrivateSites base) mask l d :=
    ⟨by rw [hq]; exact Finset.subset_univ _, hl, hd⟩
  have hnone (owner) : alignedOwnerRelabelSites query owner base false = ∅ := by
    ext i
    simp [alignedOwnerRelabelSites, query]
  let equiv : {owner // alignedBasePrivateSites owner = mask ∧
      (alignedOwnerRelabelSites query owner base true).card = j} ≃
      {owner // alignedBasePrivateSites owner = mask ∧
      (alignedOwnerRelabelSites query owner base true).card = j ∧
      (alignedOwnerRelabelSites query owner base false).card = 0} :=
    Equiv.subtypeEquivRight (fun owner => by rw [hnone]; simp)
  rw [Nat.card_congr equiv, alignedOwnerEligibleLabels_card query base mask l d j 0 hdesc he,
    hq]
  simp

/-- For a fixed mask in the query route, only the query's ordinary sites
constrain the owner's labels. Its newly resolved positions carry free labels. -/
theorem alignedOwnerQueryLabelList_card {I : Type*} [Fintype I] [DecidableEq I]
    (query : I → Option (Bool × Bool)) (mask : Finset I) (resolved j : ℕ)
    (hm : mask ⊆ alignedBasePrivateSites query)
    (hr : (alignedBasePrivateSites query \ mask).card = resolved) :
    Nat.card {owner // alignedBasePrivateSites owner = mask ∧
      (alignedOwnerRelabelSites query owner query false).card = j} =
      4 ^ resolved * (Fintype.card I - (alignedBasePrivateSites query).card).choose j * 3 ^ j := by
  have he : AlignedOwnerMaskEligible (alignedBasePrivateSites query)
      (alignedBasePrivateSites query) mask resolved 0 :=
    ⟨hm, hr, by rw [Finset.sdiff_eq_empty_iff_subset.mpr hm]; rfl⟩
  have hnone (owner) : alignedOwnerRelabelSites query owner query true = ∅ := by
    ext i
    by_cases hi : query i = none <;> simp [alignedOwnerRelabelSites, hi]
  let equiv : {owner // alignedBasePrivateSites owner = mask ∧
      (alignedOwnerRelabelSites query owner query false).card = j} ≃
      {owner // alignedBasePrivateSites owner = mask ∧
      (alignedOwnerRelabelSites query owner query true).card = 0 ∧
      (alignedOwnerRelabelSites query owner query false).card = j} :=
    Equiv.subtypeEquivRight (fun owner => by rw [hnone]; simp)
  rw [Nat.card_congr equiv, alignedOwnerEligibleLabels_card query query mask resolved 0 0 j
    (fun _ _ h => h) he]
  simp

/-- The incident base and the query are interchangeable as references
when counting changed query-ordinary labels. -/
theorem alignedOwnerQueryRelabelSites_eq {I : Type*} [Fintype I] [DecidableEq I]
    (query owner base : I → Option (Bool × Bool)) (hq : AlignedDescends query base) :
    alignedOwnerRelabelSites query owner base false =
      alignedOwnerRelabelSites query owner query false := by
  ext i
  cases hi : query i with
  | none => simp [alignedOwnerRelabelSites, hi]
  | some label => simp [alignedOwnerRelabelSites, hi, hq i label hi]

theorem alignedOwnerTotalRelabelSites_comm {I : Type*} [Fintype I] [DecidableEq I]
    (owner base : I → Option (Bool × Bool)) :
    alignedOwnerRelabelSites (fun _ => none) owner base true =
      alignedOwnerRelabelSites (fun _ => none) base owner true := by
  ext i
  simp only [alignedOwnerRelabelSites, Finset.mem_filter, Finset.mem_univ, true_and,
    decide_true, and_true]
  tauto

open Classical in
/-- The exact size of the unrestricted copy group of a fixed owner.
Regional base admission tests can only reduce this size. -/
theorem alignedOwnerCopyGroup_card {I : Type*} [Fintype I] [DecidableEq I]
    (owner : I → Option (Bool × Bool)) (l d j : ℕ) :
    let o := (alignedBasePrivateSites owner).card
    Nat.card {base // AlignedOwnerCopyProfile (fun _ => True) owner base l d j} =
      o.choose d * (Fintype.card I-o).choose l *
        (4 ^ d * (Fintype.card I-o-l).choose j * 3 ^ j) := by
  dsimp only
  let O := alignedBasePrivateSites owner
  let Mask := {m : Finset I // (O \ m).card = d ∧ (m \ O).card = l}
  let Labels := fun m : Mask => {base // alignedBasePrivateSites base = m.val ∧
    (alignedOwnerRelabelSites (fun _ => none) base owner true).card = j}
  let e : {base // AlignedOwnerCopyProfile (fun _ => True) owner base l d j} ≃ Σ m : Mask, Labels m :=
    { toFun := fun b => ⟨⟨alignedBasePrivateSites b.val, b.property.2.2.1, b.property.2.1⟩,
        b.val, rfl, (congrArg Finset.card (alignedOwnerTotalRelabelSites_comm owner b.val)).symm.trans
          b.property.2.2.2⟩
      invFun := fun key => ⟨key.2.val, trivial, by
          rw [key.2.property.1]; exact key.1.property.2,
        by rw [key.2.property.1]; exact key.1.property.1,
        (congrArg Finset.card (alignedOwnerTotalRelabelSites_comm owner key.2.val)).trans key.2.property.2⟩
      left_inv := fun _ => rfl
      right_inv := by
        rintro ⟨⟨m, hm⟩, ⟨b, hb, hj⟩⟩
        change alignedBasePrivateSites b = m at hb
        subst m
        rfl }
  have hlabels (m : Mask) : Nat.card (Labels m) = 4 ^ d * (Fintype.card I-O.card-l).choose j * 3 ^ j :=
    alignedOwnerBaseLabelList_card owner m.val d l j m.property.1 m.property.2
  rw [Nat.card_congr e, Nat.card_sigma]
  simp_rw [hlabels]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card]
  exact congrArg (fun n => n * (4 ^ d * (Fintype.card I-O.card-l).choose j * 3 ^ j))
    (alignedOwnerBaseMaskList_card O d l)

private theorem alignedAllPrivateSites {I : Type*} [Fintype I] :
    alignedBasePrivateSites (fun _ : I => none) = Finset.univ := by
  ext i
  simp [alignedBasePrivateSites]

/-- Enumerate the copied bases of one sampled owner. Reject disallowed
regional masks before enumerating their labels. -/
def alignedOwnerCopies {I : Type*} [Fintype I] [DecidableEq I]
    (admit : Finset I → Prop) [DecidablePred admit]
    (owner : I → Option (Bool × Bool)) (l d j : ℕ) : Finset (I → Option (Bool × Bool)) :=
  let masks := (alignedOwnerEditMasks (alignedBasePrivateSites owner) d l).filter admit
  let labels (mask : masks) :=
    alignedOwnerEditedLabelings (fun _ => none) owner mask.val d l j 0
      (by intro i label h; simp at h)
      ⟨by rw [alignedAllPrivateSites]; exact Finset.subset_univ _,
        (alignedOwnerEditMasks_spec _ _ _ _).mp (Finset.mem_filter.mp mask.property).1⟩
  Finset.univ.disjiUnion labels (by
    intro m _ n _ hne
    apply Finset.disjoint_left.mpr
    intro w hm hn
    have hw₁ := (alignedOwnerEditedLabelings_spec _ _ _ _ _ _ _ _ _ _).mp hm
    have hw₂ := (alignedOwnerEditedLabelings_spec _ _ _ _ _ _ _ _ _ _).mp hn
    exact hne (Subtype.ext (hw₁.1.symm.trans hw₂.1)))

theorem alignedOwnerCopies_spec {I : Type*} [Fintype I] [DecidableEq I]
    (admit : Finset I → Prop) [DecidablePred admit]
    (owner word : I → Option (Bool × Bool)) (l d j : ℕ) :
    word ∈ alignedOwnerCopies admit owner l d j ↔ AlignedOwnerCopyProfile admit owner word l d j := by
  unfold alignedOwnerCopies
  refine Finset.mem_disjiUnion.trans ?_
  constructor
  · rintro ⟨mask,_,hw⟩
    obtain ⟨hm,hj,_⟩ := (alignedOwnerEditedLabelings_spec _ _ _ _ _ _ _ _ _ _).mp hw
    obtain ⟨he,ha⟩ := Finset.mem_filter.mp mask.property
    obtain ⟨hd,hl⟩ := (alignedOwnerEditMasks_spec _ _ _ _).mp he
    refine ⟨hm ▸ ha, hm ▸ hl, hm ▸ hd, ?_⟩
    rw [alignedOwnerTotalRelabelSites_comm]
    exact hj
  · rintro ⟨ha,hl,hd,hj⟩
    let mask := alignedBasePrivateSites word
    have hm : mask ∈ (alignedOwnerEditMasks (alignedBasePrivateSites owner) d l).filter admit :=
      Finset.mem_filter.mpr ⟨(alignedOwnerEditMasks_spec _ _ _ _).mpr ⟨hd,hl⟩,ha⟩
    refine ⟨⟨mask,hm⟩,Finset.mem_univ _,(alignedOwnerEditedLabelings_spec _ _ _ _ _ _ _ _ _ _).mpr
      ⟨rfl, ?_, ?_⟩⟩
    · rw [alignedOwnerTotalRelabelSites_comm]
      exact hj
    · have he : alignedOwnerRelabelSites (fun _ => none) word owner false = ∅ := by
        ext i
        simp [alignedOwnerRelabelSites]
      simp [he]

open Classical in
/-- Regional admission cannot increase the size of the enumerated copy set. -/
theorem alignedOwnerCopies_card_le {I : Type*} [Fintype I] [DecidableEq I]
    (admit : Finset I → Prop) [DecidablePred admit]
    (owner : I → Option (Bool × Bool)) (l d j : ℕ) :
    let o := (alignedBasePrivateSites owner).card
    (alignedOwnerCopies admit owner l d j).card ≤
      o.choose d * (Fintype.card I-o).choose l *
        (4 ^ d * (Fintype.card I-o-l).choose j * 3 ^ j) := by
  dsimp only
  let copies := Finset.univ.filter
    (fun word => AlignedOwnerCopyProfile (fun _ => True) owner word l d j)
  have h : alignedOwnerCopies admit owner l d j ⊆ copies := by
    intro w hw
    have he := (alignedOwnerCopies_spec admit owner w l d j).mp hw
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, trivial, he.2⟩
  have hc := alignedOwnerCopyGroup_card owner l d j
  dsimp only at hc
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at hc
  exact (Finset.card_le_card h).trans_eq hc

open Classical in
/-- The compressed group bound removes the free labels on the hidden
sites, even if the base masks have extra regional admission constraints. -/
theorem alignedOwnerCopyGroup_compressed_le {I : Type*} [Fintype I] [DecidableEq I]
    (admit : Finset I → Prop) (owner : I → Option (Bool × Bool)) (l d j : ℕ) :
    let o := (alignedBasePrivateSites owner).card
    let copies := Finset.univ.filter (fun b => AlignedOwnerCopyProfile admit owner b l d j)
    (copies.image (alignedOwnerCompressionKey owner)).card ≤
      o.choose d * (Fintype.card I-o).choose l * (Fintype.card I-o-l).choose j * 3 ^ j := by
  dsimp only
  let copies := Finset.univ.filter (fun b => AlignedOwnerCopyProfile admit owner b l d j)
  let allCopies := Finset.univ.filter (fun b => AlignedOwnerCopyProfile (fun _ => True) owner b l d j)
  have hs : copies ⊆ allCopies := by
    intro b hb
    obtain ⟨_, hp⟩ := Finset.mem_filter.mp hb
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, trivial, hp.2⟩
  have he := alignedOwnerCopyGroup_card owner l d j
  dsimp only at he
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at he
  have hz := alignedOwnerCopyProfile_image_card admit owner l d j
  dsimp only at hz
  apply Nat.le_of_mul_le_mul_right (c := 4 ^ d)
  · rw [← hz]
    refine (Finset.card_le_card hs).trans ?_
    change (Finset.univ.filter _).card ≤ _
    rw [he]
    exact le_of_eq (by ac_rfl)
  · positivity

end APSPResearch

end

/-! ### merged from `FrontierH2_MixSys` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# Mixture sub-skeleton, layer 0: abstract owner systems

An *owner system* for queries `Q` and bases `B` is the data that Plan2's anchor certificate
(`H2AnchorCert`) consumes: owner groups with compressed keys, the copy relation, the owner of
an incidence, the selector predicate and the routed groups of a query. `MixSys.Correct inc`
is exactly the three owner facts `hCopy`, `hSelect` and `hRoute` of `H2AOwnerAt` for the
incidence relation `inc`. With them `alignedCompressedOwner_sum` recovers the signed sum.

The mixture construction is assembled from local systems by three combinators. All three
preserve correctness, and their counts are explicit. Everything here is proved.

* `MixSys.pi`: the Cartesian product over the units of a site partition. Groups, keys and
  routes multiply.
* `MixSys.sigma`: the disjoint union over incidence classes (numerical profiles). The class
  of an incidence must be decided by the selector, which is why the local selectors test the
  class (the key-determines property).
* `MixSys.comap`: transport along maps of queries and bases (site equivalences and the
  capped-base subtype).
-/

namespace APSPResearch.Mix

open scoped BigOperators

universe u v

/-- An owner system for queries `Q` and bases `B`. -/
structure MixSys (Q : Type u) (B : Type v) where
  G : Type
  fG : Fintype G
  dG : DecidableEq G
  K : G → Type
  fK : ∀ g, Fintype (K g)
  copied : G → B → Prop
  key : ∀ g, B → K g
  owner : Q → B → G
  select : Q → ∀ g, K g → Prop
  route : Q → Finset G

attribute [instance] MixSys.fG MixSys.dG MixSys.fK

namespace MixSys

variable {Q : Type u} {B : Type v}

/-- The owner facts of `H2AOwnerAt` (`hCopy`, `hSelect`, `hRoute`) for the incidence `inc`. -/
def Correct (S : MixSys Q B) (inc : Q → B → Prop) : Prop :=
  (∀ q b, inc q b → S.copied (S.owner q b) b) ∧
  (∀ q g b, S.copied g b → (S.select q g (S.key g b) ↔ inc q b ∧ S.owner q b = g)) ∧
  (∀ q g k, S.select q g k → g ∈ S.route q)

/-- Number of compressed keys of group `g` (the inner dimension of its tiles). -/
def keys (S : MixSys Q B) (g : S.G) : ℕ := Fintype.card (S.K g)

/-! ## Product over units -/

/-- The Cartesian product of owner systems over a finite index type of units. -/
def pi {ι : Type} [Fintype ι] [DecidableEq ι] {Qi : ι → Type u} {Bi : ι → Type v}
    (S : ∀ i, MixSys (Qi i) (Bi i)) : MixSys (∀ i, Qi i) (∀ i, Bi i) where
  G := ∀ i, (S i).G
  fG := inferInstance
  dG := inferInstance
  K g := ∀ i, (S i).K (g i)
  fK _ := inferInstance
  copied g b := ∀ i, (S i).copied (g i) (b i)
  key g b i := (S i).key (g i) (b i)
  owner q b i := (S i).owner (q i) (b i)
  select q g k := ∀ i, (S i).select (q i) (g i) (k i)
  route q := Fintype.piFinset fun i => (S i).route (q i)

theorem pi_correct {ι : Type} [Fintype ι] [DecidableEq ι] {Qi : ι → Type u} {Bi : ι → Type v}
    (S : ∀ i, MixSys (Qi i) (Bi i)) (inc : ∀ i, Qi i → Bi i → Prop)
    (h : ∀ i, (S i).Correct (inc i)) :
    (pi S).Correct (fun q b => ∀ i, inc i (q i) (b i)) := by
  refine ⟨fun q b hb i => (h i).1 _ _ (hb i), fun q g b hc => ?_, fun q g k hs => ?_⟩
  · change (∀ i, (S i).select (q i) (g i) ((S i).key (g i) (b i))) ↔
      (∀ i, inc i (q i) (b i)) ∧ (fun i => (S i).owner (q i) (b i)) = g
    constructor
    · intro hs
      have hh := fun i => ((h i).2.1 (q i) (g i) (b i) (hc i)).1 (hs i)
      exact ⟨fun i => (hh i).1, funext fun i => (hh i).2⟩
    · rintro ⟨hi, rfl⟩ i
      exact ((h i).2.1 (q i) _ (b i) (hc i)).2 ⟨hi i, rfl⟩
  · exact Fintype.mem_piFinset.mpr fun i => (h i).2.2 (q i) (g i) (k i) (hs i)

theorem pi_keys {ι : Type} [Fintype ι] [DecidableEq ι] {Qi : ι → Type u} {Bi : ι → Type v}
    (S : ∀ i, MixSys (Qi i) (Bi i)) (g : ∀ i, (S i).G) :
    (pi S).keys g = ∏ i, (S i).keys (g i) :=
  Fintype.card_pi

theorem pi_route_card {ι : Type} [Fintype ι] [DecidableEq ι] {Qi : ι → Type u}
    {Bi : ι → Type v} (S : ∀ i, MixSys (Qi i) (Bi i)) (q : ∀ i, Qi i) :
    ((pi S).route q).card = ∏ i, ((S i).route (q i)).card := by
  simp only [pi, Fintype.card_piFinset]

/-! ## Disjoint union over classes -/

/-- The disjoint union of owner systems over incidence classes `C`. The owner of an
incidence lives in the system of its class `cls q b`. -/
def sigma {C : Type} [Fintype C] [DecidableEq C] (S : C → MixSys Q B) (cls : Q → B → C) :
    MixSys Q B where
  G := Σ c, (S c).G
  fG := inferInstance
  dG := inferInstance
  K g := (S g.1).K g.2
  fK _ := inferInstance
  copied g b := (S g.1).copied g.2 b
  key g b := (S g.1).key g.2 b
  owner q b := ⟨cls q b, (S (cls q b)).owner q b⟩
  select q g k := (S g.1).select q g.2 k
  route q := Finset.univ.sigma fun c => (S c).route q

theorem sigma_correct {C : Type} [Fintype C] [DecidableEq C] (S : C → MixSys Q B)
    (cls : Q → B → C) (inc : Q → B → Prop)
    (h : ∀ c, (S c).Correct (fun q b => inc q b ∧ cls q b = c)) :
    (sigma S cls).Correct inc := by
  refine ⟨fun q b hb => (h (cls q b)).1 q b ⟨hb, rfl⟩, ?_, fun q g k hs => ?_⟩
  · rintro q ⟨c, g⟩ b hc
    change (S c).select q g ((S c).key g b) ↔
      inc q b ∧ (⟨cls q b, (S (cls q b)).owner q b⟩ : Σ c, (S c).G) = ⟨c, g⟩
    rw [(h c).2.1 q g b hc]
    constructor
    · rintro ⟨⟨hi, rfl⟩, rfl⟩
      exact ⟨hi, rfl⟩
    · rintro ⟨hi, he⟩
      cases he
      exact ⟨⟨hi, rfl⟩, rfl⟩
  · exact Finset.mem_sigma.mpr ⟨Finset.mem_univ _, (h g.1).2.2 q g.2 k hs⟩

theorem sigma_route_card {C : Type} [Fintype C] [DecidableEq C] (S : C → MixSys Q B)
    (cls : Q → B → C) (q : Q) :
    ((sigma S cls).route q).card = ∑ c, ((S c).route q).card := by
  simp only [sigma, Finset.card_sigma]

/-! ## Transport -/

/-- Pull an owner system back along maps of queries and bases. -/
def comap {Q' : Type u} {B' : Type v} (S : MixSys Q B) (fq : Q' → Q) (fb : B' → B) :
    MixSys Q' B' where
  G := S.G
  fG := S.fG
  dG := S.dG
  K := S.K
  fK := S.fK
  copied g b := S.copied g (fb b)
  key g b := S.key g (fb b)
  owner q b := S.owner (fq q) (fb b)
  select q := S.select (fq q)
  route q := S.route (fq q)

theorem comap_correct {Q' : Type u} {B' : Type v} (S : MixSys Q B) (fq : Q' → Q)
    (fb : B' → B) (inc : Q → B → Prop) (inc' : Q' → B' → Prop)
    (hinc : ∀ q b, inc' q b ↔ inc (fq q) (fb b)) (h : S.Correct inc) :
    (S.comap fq fb).Correct inc' := by
  refine ⟨fun q b hb => h.1 _ _ ((hinc q b).1 hb), fun q g b hc => ?_,
    fun q g k hs => h.2.2 _ g k hs⟩
  change S.select (fq q) g (S.key g (fb b)) ↔ inc' q b ∧ S.owner (fq q) (fb b) = g
  rw [h.2.1 _ g _ hc, hinc]

/-- Correctness is monotone in the incidence relation only through equivalence. -/
theorem Correct.congr {S : MixSys Q B} {inc inc' : Q → B → Prop}
    (h : S.Correct inc) (he : ∀ q b, inc q b ↔ inc' q b) : S.Correct inc' := by
  have : inc = inc' := funext fun q => funext fun b => propext (he q b)
  exact this ▸ h

end MixSys
end APSPResearch.Mix

#print axioms APSPResearch.Mix.MixSys.pi_correct
#print axioms APSPResearch.Mix.MixSys.sigma_correct
#print axioms APSPResearch.Mix.MixSys.comap_correct

end

/-! ### merged from `FrontierH2_MixLocal` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# Mixture sub-skeleton, layer 2: the local owner system of one unit

A *unit* is one small block of sites `Fin n` inside one geometric part. Every request query
has exactly `h` private sites in it (`UnitSpec`). This file fixes the combinatorial objects
that realize one menu action on one unit for one numerical profile. They are the paper's
nested catalog, marginal table, per-shell ("biased") owner and sampled cover
(docs/balanced_query_masks.md, docs/dual_price_masks.md).

* **Nested catalog.** `UnitSpec.catalog t` is the proved greedy catalog
  `buildNestedMaskCatalog` of `MaskCatalog`, with full histories. A query takes the first
  full-depth history inside its private set (`fullPath`). Its shells are the differences of
  successive levels, and the last shell is the rest of the private set.
* **Marginal table.** An action of depth `j` erases level `j` (`erased`). A base's key in the
  table of prefix `p` (`rawKey`) keeps the base outside the erased mask, plus the number of
  resolved sites in every erased shell. Every base with that key accepts the same queries
  (`KeyInc`). This is the key-determines property.
* **Per-shell owners.** An owner word `ω` refines a key by resolving exactly `w d` more sites
  in every visible shell `d ≥ j` (`Eligible`). The rates `w` come from the action's owner
  vector and the profile. The group of `(p,ω)` holds the keys below `ω` (`KeyFits`).
* **Sampled cover.** `S p` is a list of owner words. The owner of an incidence is the first
  eligible word (`firstOwner`), and the route of a query is every sampled word compatible with
  it (`RouteOK`).

`unitSys` packages this as a `MixSys`.

Brute force (scratch `mix/local.py`, `local2.py`, 2-letter alphabet, `n ≤ 6`): with any
covering sample, all three owner facts hold (`unitSys_correct`). The key bound of
`unitSys_keys_le` holds. The eligible, copy and route counts are exactly the products of
binomials used in `unitSample_exists`.

Parts in this file (sizes in docstrings):
`UnitSpec.catalog_length_le` (S), `unitSys_correct` (M), `unitSys_keys_le` (S),
`unitSys_volume_le` (M; statement corrected, see its docstring), `unitSample_exists` (L).
-/

namespace APSPResearch.Mix

open APSP.PriceCertificate
open scoped BigOperators
open Classical

noncomputable section

abbrev Ltr := Option (Bool × Bool)
abbrev Word (n : ℕ) := Fin n → Ltr

/-- Private sites of a word (`none`). -/
def privSet {n : ℕ} (w : Word n) : Finset (Fin n) := Finset.univ.filter fun i => w i = none

/-- Ordinary sites of a word. -/
def ordSet {n : ℕ} (w : Word n) : Finset (Fin n) := Finset.univ.filter fun i => w i ≠ none

/-- `AlignedDescends` on a unit: `b` keeps every ordinary label of `q`. -/
def MixDescends {n : ℕ} (q b : Word n) : Prop := ∀ i l, q i = some l → b i = some l

/-- Number of sites of `s` resolved (ordinary) in `b`. -/
def resolvedIn {n : ℕ} (s : Finset (Fin n)) (b : Word n) : ℕ := (s.filter fun i => b i ≠ none).card

theorem resolvedIn_le {n : ℕ} (s : Finset (Fin n)) (b : Word n) : resolvedIn s b ≤ n :=
  (Finset.card_le_univ _).trans (by simp)

/-- A mask history in the `MaskCatalog` convention: current mask and ancestors. -/
abbrev Hist (n : ℕ) := Finset (Fin n) × List (Finset (Fin n))

/-- Level `t` of a history of depth `depth` (level `depth` is the current mask). -/
def histLevel {n : ℕ} (depth : ℕ) (p : Hist n) (t : ℕ) : Finset (Fin n) :=
  if t = depth then p.1 else p.2.getD (depth-1-t) ∅

/-- The depth-`j` prefix of a depth-`depth` history. -/
def histTrunc {n : ℕ} (depth j : ℕ) (p : Hist n) : Hist n :=
  (histLevel depth p j, p.2.drop (depth-j))

/-- One unit: `n` sites, `h` query-private sites, `L` nested prefixes with cumulative mask
sizes `sizes` (`sizes t = ⌊m_t h⌋` for the witness prefixes `m_t`). -/
structure UnitSpec where
  n : ℕ
  h : ℕ
  L : ℕ
  sizes : ℕ → ℕ
  hzero : sizes 0 = 0
  hmono : Monotone sizes
  hsize : sizes L ≤ h
  hh : h ≤ n

namespace UnitSpec

variable (U : UnitSpec)

/-- The nested catalog of depth `t`, with histories. -/
def catalog (t : ℕ) : List (Hist U.n) :=
  buildNestedMaskCatalog (List.finRange U.n) U.h U.sizes t

/-- The query's full-depth history: the first one inside its private set. -/
def fullPath (q : Word U.n) : Option (Hist U.n) := findMaskHistory (privSet q) (U.catalog U.L)

/-- Size of shell `d` (`d < L`: between levels `d` and `d+1`; `d = L`: the rest). -/
def shellSize (d : Fin (U.L+1)) : ℕ :=
  if d.val < U.L then U.sizes (d.val+1) - U.sizes d.val else U.h - U.sizes U.L

/-- Shell `d` of a query (empty if the query has no history). -/
def shell (q : Word U.n) (d : Fin (U.L+1)) : Finset (Fin U.n) :=
  match U.fullPath q with
  | none => ∅
  | some p => if d.val < U.L then histLevel U.L p (d.val+1) \ histLevel U.L p d.val
      else privSet q \ p.1

/-- Resolved sites of `b` in every shell of `q`: the local numerical profile. -/
def profileOf (q b : Word U.n) : Fin (U.L+1) → ℕ := fun d => resolvedIn (U.shell q d) b

/-- Local incidences of profile `ρ`. -/
def Inc (ρ : Fin (U.L+1) → ℕ) (q b : Word U.n) : Prop :=
  (privSet q).card = U.h ∧ (U.fullPath q).isSome ∧ MixDescends q b ∧ U.profileOf q b = ρ

/-- (S) Catalog size, from `buildNestedMaskCatalog_spec`:
`|catalog t| ≤ (n+2)^t · C(n, sizes t) / C(h, sizes t)`. -/
theorem catalog_length_le (t : ℕ) (ht : U.sizes t ≤ U.h) :
    ((U.catalog t).length : ℝ) ≤
      ((U.n : ℝ)+2)^t * ((U.n.choose (U.sizes t) : ℝ) / U.h.choose (U.sizes t)) := by
  sorry

end UnitSpec

/-- An action on a unit: depth `j` and the owner additions `w d` per shell (zero on erased
shells). `w d = ⌊u_d (s_d - ρ_d)⌋` for the action's owner rate `u_d`. -/
structure UnitAct (U : UnitSpec) where
  j : ℕ
  hj : j ≤ U.L
  w : Fin (U.L+1) → ℕ
  hw : ∀ d : Fin (U.L+1), d.val < j → w d = 0

namespace UnitAct

variable {U : UnitSpec} (A : UnitAct U)

/-- Depth-`j` prefixes (the marginal tables). -/
abbrev Pre : Type := Fin (U.catalog A.j).length

def pre (p : A.Pre) : Hist U.n := (U.catalog A.j).get p

/-- The erased mask of a prefix. -/
def erased (p : A.Pre) : Finset (Fin U.n) := (A.pre p).1

/-- Erased shell `d < j` of a prefix, from its history. -/
def pshell (p : A.Pre) (d : Fin (U.L+1)) : Finset (Fin U.n) :=
  histLevel A.j (A.pre p) (d.val+1) \ histLevel A.j (A.pre p) d.val

/-- The query's prefix: the depth-`j` truncation of its full history. -/
def prefixIdx (q : Word U.n) : Option A.Pre :=
  (U.fullPath q).bind fun p => (U.catalog A.j).finIdxOf? (histTrunc U.L A.j p)

/-- Raw marginal keys: the outside word and the erased-shell counts. -/
abbrev RawKey (U : UnitSpec) : Type := Word U.n × (Fin (U.L+1) → Fin (U.n+1))

/-- The marginal key of a base in the table of prefix `p`. -/
def rawKey (p : A.Pre) (b : Word U.n) : RawKey U :=
  (fun i => if i ∈ A.erased p then none else b i,
    fun d => if d.val < A.j then ⟨resolvedIn (A.pshell p d) b, Nat.lt_succ_of_le (resolvedIn_le _ _)⟩
      else 0)

/-- The key `κ` lies below the owner word `ω` with exactly `Σ w` unresolved sites, and has the
erased counts of profile `ρ`. -/
def KeyFits (ρ : Fin (U.L+1) → ℕ) (p : A.Pre) (ω : Word U.n) (κ : RawKey U) : Prop :=
  (∀ i ∈ A.erased p, κ.1 i = none ∧ ω i = none) ∧ (∀ i l, κ.1 i = some l → ω i = some l) ∧
  (Finset.univ.filter fun i => κ.1 i = none ∧ ω i ≠ none).card = ∑ d, A.w d ∧
  (∀ d : Fin (U.L+1), d.val < A.j → (κ.2 d : ℕ) = ρ d) ∧ (∀ d : Fin (U.L+1), A.j ≤ d.val → κ.2 d = 0)

/-- `ω` is an eligible owner of the outside word `γ` for the query `q`: it resolves exactly
`w d` of `γ`'s private sites in every visible shell `d ≥ j`. -/
def Eligible (p : A.Pre) (q : Word U.n) (γ ω : Word U.n) : Prop :=
  (∀ i ∈ A.erased p, ω i = none) ∧ (∀ i l, γ i = some l → ω i = some l) ∧
  ∀ d : Fin (U.L+1), A.j ≤ d.val →
    ((U.shell q d).filter fun i => γ i = none ∧ ω i ≠ none).card = A.w d

/-- The key `κ` (of prefix `p`) is an incidence of profile `ρ` for `q`, decided from `κ`. -/
def KeyInc (ρ : Fin (U.L+1) → ℕ) (p : A.Pre) (q : Word U.n) (κ : RawKey U) : Prop :=
  (privSet q).card = U.h ∧ (U.fullPath q).isSome ∧
  (∀ i ∉ A.erased p, ∀ l, q i = some l → κ.1 i = some l) ∧ (∀ i ∈ A.erased p, κ.1 i = none) ∧
  (∀ d : Fin (U.L+1), d.val < A.j → (κ.2 d : ℕ) = ρ d) ∧
  (∀ d : Fin (U.L+1), A.j ≤ d.val → resolvedIn (U.shell q d) κ.1 = ρ d)

/-- `ω` is routed for `q`: compatible with `q` and with `ρ d + w d` resolved sites in every
visible shell. -/
def RouteOK (ρ : Fin (U.L+1) → ℕ) (p : A.Pre) (q ω : Word U.n) : Prop :=
  (∀ i ∈ A.erased p, ω i = none) ∧ MixDescends q ω ∧
  ∀ d : Fin (U.L+1), A.j ≤ d.val → resolvedIn (U.shell q d) ω = ρ d + A.w d

/-- Samples: one list of owner words per prefix. -/
abbrev Sample : Type := A.Pre → List (Word U.n)

/-- The first sampled eligible owner. -/
def firstOwner (S : A.Sample) (p : A.Pre) (q γ : Word U.n) : Option (Word U.n) :=
  (S p).find? fun ω => decide (A.Eligible p q γ ω)

/-- Sampled owner words of prefix `p`. -/
abbrev Smp (S : A.Sample) (p : A.Pre) : Type := {ω : Word U.n // ω ∈ (S p).toFinset}

/-- Groups: a sampled `(prefix, owner word)`, or the single junk group `none` (never
copied). Only sampled words are groups, so the group count is the sample size. -/
abbrev Grp (S : A.Sample) : Type := Option (Σ p : A.Pre, A.Smp S p)

def FitsG (ρ : Fin (U.L+1) → ℕ) (S : A.Sample) : A.Grp S → RawKey U → Prop
  | none, _ => False
  | some ⟨p, ω⟩, κ => A.KeyFits ρ p ω.1 κ

def rawKeyG (S : A.Sample) : A.Grp S → Word U.n → RawKey U
  | none, _ => (fun _ => none, fun _ => 0)
  | some ⟨p, _⟩, b => A.rawKey p b

/-- The owner group of an incidence: the first eligible sampled word of its prefix. -/
def ownerG (S : A.Sample) (q b : Word U.n) : A.Grp S :=
  match A.prefixIdx q with
  | none => none
  | some p => match h : A.firstOwner S p q (A.rawKey p b).1 with
    | none => none
    | some ω => some ⟨p, ω, List.mem_toFinset.mpr (List.mem_of_find?_eq_some h)⟩

/-- The local owner system of action `A` at profile `ρ` with samples `S`. -/
def unitSys (ρ : Fin (U.L+1) → ℕ) (S : A.Sample) : MixSys (Word U.n) (Word U.n) where
  G := A.Grp S
  fG := inferInstance
  dG := inferInstance
  K g := Option {κ : RawKey U // A.FitsG ρ S g κ}
  fK _ := inferInstance
  copied g b := A.FitsG ρ S g (A.rawKeyG S g b)
  key g b := if h : A.FitsG ρ S g (A.rawKeyG S g b) then some ⟨_, h⟩ else none
  owner q b := A.ownerG S q b
  select q g k := match k with
    | none => False
    | some κ => ∃ p ω, g = some ⟨p, ω⟩ ∧ A.prefixIdx q = some p ∧ A.KeyInc ρ p q κ.1 ∧
        A.firstOwner S p q κ.1.1 = some ω.1
  route q := match A.prefixIdx q with
    | none => ∅
    | some p => (Finset.univ.filter fun ω : A.Smp S p => A.RouteOK ρ p q ω.1).image
        fun ω => some ⟨p, ω⟩

/-- The sample covers profile `ρ`: every incidence has an eligible sampled owner. -/
def Covers (ρ : Fin (U.L+1) → ℕ) (S : A.Sample) : Prop :=
  ∀ q b, U.Inc ρ q b → ∃ p, A.prefixIdx q = some p ∧ ∃ ω ∈ S p, A.Eligible p q (A.rawKey p b).1 ω

/-- Shape of the sampled words: private on the erased mask, with the ordinary count of a
routed word, `(n-h) + Σ_{d ≥ j} (ρ d + w d)`. -/
def Shaped (ρ : Fin (U.L+1) → ℕ) (S : A.Sample) : Prop :=
  ∀ p, ∀ ω ∈ S p, (∀ i ∈ A.erased p, ω i = none) ∧
    (ordSet ω).card = (U.n-U.h) + ∑ d : Fin (U.L+1), if A.j ≤ d.val then ρ d + A.w d else 0

/-- Copies of a key in the sample of prefix `p`. -/
def copyCount (ρ : Fin (U.L+1) → ℕ) (S : A.Sample) (p : A.Pre) (κ : RawKey U) : ℕ :=
  ((S p).toFinset.filter fun ω => A.KeyFits ρ p ω κ).card

/-- Sampled owners routed for `q` under prefix `p`. -/
def routeCount (ρ : Fin (U.L+1) → ℕ) (S : A.Sample) (p : A.Pre) (q : Word U.n) : ℕ :=
  (Finset.univ.filter fun ω : A.Smp S p => A.RouteOK ρ p q ω.1).card

/-- Visible base-private mass `pout = Σ_{d ≥ j} (s_d - ρ_d)`. -/
def pout (ρ : Fin (U.L+1) → ℕ) : ℕ :=
  ∑ d : Fin (U.L+1), if A.j ≤ d.val then U.shellSize d - ρ d else 0

/-- Total owner additions. -/
def wsum : ℕ := ∑ d, A.w d

/-- Eligible owners of one incidence: `Π_{d ≥ j} C(s_d-ρ_d, w_d) · 4^{Σ w}`. -/
def eligCount (ρ : Fin (U.L+1) → ℕ) : ℕ :=
  (∏ d : Fin (U.L+1), if A.j ≤ d.val then (U.shellSize d - ρ d).choose (A.w d) else 1) * 4^A.wsum

/-- Owner words above one key: `C(pout, Σ w) · 4^{Σ w}`. -/
def aboveCount (ρ : Fin (U.L+1) → ℕ) : ℕ := (A.pout ρ).choose A.wsum * 4^A.wsum

/-- Owner words compatible with one query: `Π_{d ≥ j} C(s_d, ρ_d+w_d) · 4^{Σ_{d≥j}(ρ_d+w_d)}`. -/
def compatCount (ρ : Fin (U.L+1) → ℕ) : ℕ :=
  (∏ d : Fin (U.L+1), if A.j ≤ d.val then (U.shellSize d).choose (ρ d + A.w d) else 1) *
    4^(∑ d : Fin (U.L+1), if A.j ≤ d.val then ρ d + A.w d else 0)

/-- The sampler's polynomial list factor. -/
def listFactor (V : UnitSpec) : ℕ := (V.n+2)^(V.L+8)

/-! ## Parts -/

/-- (M) Correctness of the local system: with a covering, shaped sample the owner facts hold
for the local incidences of profile `ρ`. Content: the key determines incidence and owner
(`KeyInc`, `firstOwner` read only the key and the query); the erased shells of the prefix are
the query's first `j` shells (`histTrunc` of a nested history, `buildNestedMaskCatalog_spec`);
an eligible owner fits the key (private sites of a descendant lie in the shells). Checked by
brute force (`mix/local.py`). -/
theorem unitSys_correct (ρ : Fin (U.L+1) → ℕ) (S : A.Sample)
    (hcov : A.Covers ρ S) (hshape : A.Shaped ρ S) :
    (A.unitSys ρ S).Correct (U.Inc ρ) := by
  sorry

/-- (S) Keys of a sampled group: a key below `ω` is fixed by which `Σ w` ordinary sites of `ω`
it unresolves, so `keys ≤ 1 + C(|ord ω|, Σ w)` (the `1` is the junk key `none`). -/
theorem unitSys_keys_le (ρ : Fin (U.L+1) → ℕ) (S : A.Sample) (hshape : A.Shaped ρ S)
    (p : A.Pre) (ω : Word U.n) (hω : ω ∈ S p) :
    (A.unitSys ρ S).keys (some ⟨p, ⟨ω, List.mem_toFinset.mpr hω⟩⟩ : A.Grp S) ≤
      1 + ((U.n-U.h) + ∑ d : Fin (U.L+1), if A.j ≤ d.val then ρ d + A.w d else 0).choose A.wsum := by
  sorry

/-- (M) Table volume by double counting: summed over all groups, keys are at most
`2 · |prefixes| · (outside words) · (copies per key) + 1`. Outside words have `pout` private
sites among the `n - sizes j` unerased sites and a letter elsewhere, and the `+1` is the junk
group. Proved as `unitSys_volume_le_fixed` (FrontierH2_MixLocal_Proofs2). The earlier statement
had no `hρ` and no `+1`, and was false (`unitSys_volume_le_false`). -/
theorem unitSys_volume_le (ρ : Fin (U.L+1) → ℕ) (S : A.Sample) (hshape : A.Shaped ρ S)
    (hρ : ∀ d, ρ d ≤ U.shellSize d) (Cmax : ℕ) (hcopy : ∀ p κ, A.copyCount ρ S p κ ≤ Cmax) :
    (∑ g : A.Grp S, (A.unitSys ρ S).keys g) ≤
      2 * (U.catalog A.j).length *
        (((U.n-U.sizes A.j).choose (A.pout ρ)) * 4^(U.n-U.sizes A.j-A.pout ρ)) * Cmax + 1 := by
  sorry

/-- (L) The deterministic sampled cover, with list bounds. For every action and profile there
are shaped samples such that every local incidence of profile `ρ` has an eligible sampled
owner; every key has at most `Λ·(above/elig + 1)` sampled owners; and every query has at most
`Λ·(compat/elig + 1)` routed owners, with `Λ = (n+2)^(L+8)`. Proof: bounded-block
conditional expectations, as `alignedProfileMaskSample` (FoldedTrial) and the two-stage
sampler (`AlignedLocalOwnerProfile`). The construction must be an explicit computable
function, because the native b2 stage evaluates it. Random sampling at density
`~ n log 5 / elig` meets all three with room to spare. The route bound is only for queries of
prefix `p`; for all `p q` it is false (`unitSample_exists_false`, FrontierH2_MixLocal_Sample). -/
theorem unitSample_exists (ρ : Fin (U.L+1) → ℕ)
    (hρ : ∀ d, A.j ≤ d.val → ρ d + A.w d ≤ U.shellSize d) :
    ∃ S : A.Sample, A.Covers ρ S ∧ A.Shaped ρ S ∧
      (∀ p κ, (A.copyCount ρ S p κ : ℝ) ≤
        listFactor U * ((A.aboveCount ρ : ℝ) / A.eligCount ρ + 1)) ∧
      (∀ p q, A.prefixIdx q = some p → (A.routeCount ρ S p q : ℝ) ≤
        listFactor U * ((A.compatCount ρ : ℝ) / A.eligCount ρ + 1)) := by
  sorry

/-- (proved) The route of a query is the routed sample of its prefix. -/
theorem unitSys_route_card (ρ : Fin (U.L+1) → ℕ) (S : A.Sample) (q : Word U.n) (p : A.Pre)
    (hp : A.prefixIdx q = some p) :
    ((A.unitSys ρ S).route q).card ≤ A.routeCount ρ S p q := by
  change (match A.prefixIdx q with
    | none => ∅
    | some p => (Finset.univ.filter fun ω : A.Smp S p => A.RouteOK ρ p q ω.1).image
        fun ω => (some ⟨p, ω⟩ : A.Grp S)).card ≤ _
  rw [hp]
  exact Finset.card_image_le

end UnitAct

end
end APSPResearch.Mix

#print axioms APSPResearch.Mix.UnitAct.unitSys_route_card
#print axioms APSPResearch.Mix.UnitAct.unitSys_correct

end

/-! ### merged from `UpstreamPrimeErase` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

/-- Replace the chosen prime by the last live entry and return the new length.
The order of the remaining pool is immaterial to the argmin specification. -/
def primeEraseBody : Stmt :=
  .store (v 0 +' v 1) (M (v 0 +' v 2)) ;;
  .set 0 (v 2)

theorem primeErase_meets {lim : Limits} {P : Program} {d entry base chosen last : ℕ}
    {μ : ℕ → ℤ} {pool : ℕ → ℕ}
    (hentry : P[entry]? = some primeEraseBody)
    (hpool : ∀ i ≤ last, μ (base+i) = (pool i : ℤ))
    (hchosen : chosen ≤ last) (hspace : base+last < lim.space)
    (hword : (lim.space : ℤ) ≤ lim.word) (hvalue : (pool last : ℤ) ≤ lim.word) :
    Meets lim P entry d [base, chosen, last] μ 20 fun ret μ' =>
      ret = (last : ℤ) ∧
      (∀ i < last, μ' (base+i) = if i = chosen then (pool last : ℤ) else pool i) ∧
      SameOutside μ μ' base (last+1) := by
  apply Meets.of_body hentry
  have hlast := hpool last (by omega)
  unfold primeEraseBody
  refine Ends.storeToThen (base+chosen) (pool last : ℤ) ?_ ?_ ?_
  · refine Ends.setTo (last : ℤ) ⟨by simp, ?_, ?_⟩ ?_ ?_
    · intro i hi
      change Function.update μ (base+chosen) (pool last : ℤ) (base+i) = _
      by_cases heq : i = chosen
      · subst i
        simp
      · rw [Function.update_of_ne (by omega), if_neg heq]
        exact hpool i (by omega)
    · intro i hi
      change Function.update μ (base+chosen) (pool last : ℤ) i = μ i
      unfold Outside at hi
      rw [Function.update_of_ne (by omega)]
    · light_side
    · light_time
  · light_side [hlast]
  · light_time

/-- Swapping into the deleted slot removes exactly the chosen value from
a pool with distinct entries. -/
theorem primeErase_mem {pool : ℕ → ℕ} {chosen last p : ℕ}
    (hchosen : chosen ≤ last)
    (hdistinct : ∀ i ≤ last, ∀ j ≤ last, pool i = pool j → i = j) :
    (∃ i < last, (if i = chosen then pool last else pool i) = p) ↔
      (∃ i ≤ last, pool i = p) ∧ p ≠ pool chosen := by
  constructor
  · rintro ⟨i, hi, hp⟩
    split at hp
    · refine ⟨⟨last, le_rfl, hp⟩, fun heq => ?_⟩
      have := hdistinct last le_rfl chosen hchosen (hp.trans heq)
      omega
    · rename_i hne
      exact ⟨⟨i, hi.le, hp⟩, fun heq => hne (hdistinct i hi.le chosen hchosen (hp.trans heq))⟩
  · rintro ⟨⟨i, hi, hp⟩, hne⟩
    have hic : i ≠ chosen := fun h => hne (hp.symm.trans (congrArg pool h))
    by_cases hilast : i = last
    · subst i
      exact ⟨chosen, by omega, by simpa using hp⟩
    · exact ⟨i, by omega, by simpa [hic] using hp⟩

/-- Deletion preserves the distinctness invariant for the next host round. -/
theorem primeErase_distinct {pool : ℕ → ℕ} {chosen last : ℕ}
    (hdistinct : ∀ i ≤ last, ∀ j ≤ last, pool i = pool j → i = j) :
    ∀ i < last, ∀ j < last,
      (if i = chosen then pool last else pool i) =
        (if j = chosen then pool last else pool j) → i = j := by
  intro i hi j hj h
  by_cases hic : i = chosen <;> by_cases hjc : j = chosen
  · exact hic.trans hjc.symm
  · simp only [hic, hjc, ite_true, ite_false] at h
    have := hdistinct last le_rfl j hj.le h
    omega
  · simp only [hic, hjc, ite_true, ite_false] at h
    have := hdistinct i hi.le last le_rfl h
    omega
  · simp only [hic, hjc, ite_false] at h
    exact hdistinct i hi.le j hj.le h

/-- The machine procedure realizes removal on the live set and supplies
the invariant for a subsequent call. Stale cells outside the new live
prefix are excluded by its returned length. -/
theorem primeErase_livePool_meets {lim : Limits} {P : Program} {d entry base chosen last : ℕ}
    {μ : ℕ → ℤ} {pool : ℕ → ℕ}
    (hentry : P[entry]? = some primeEraseBody)
    (hpool : ∀ i ≤ last, μ (base+i) = (pool i : ℤ))
    (hdistinct : ∀ i ≤ last, ∀ j ≤ last, pool i = pool j → i = j)
    (hchosen : chosen ≤ last) (hspace : base+last < lim.space)
    (hword : (lim.space : ℤ) ≤ lim.word) (hvalue : (pool last : ℤ) ≤ lim.word) :
    Meets lim P entry d [base, chosen, last] μ 20 fun ret μ' =>
      ret = (last : ℤ) ∧ SameOutside μ μ' base (last+1) ∧
      ∃ live : ℕ → ℕ,
        (∀ i < last, μ' (base+i) = (live i : ℤ)) ∧
        (∀ i < last, ∀ j < last, live i = live j → i = j) ∧
        ∀ p : ℕ, (∃ i < last, live i = p) ↔ (∃ i ≤ last, pool i = p) ∧ p ≠ pool chosen := by
  refine (primeErase_meets hentry hpool hchosen hspace hword hvalue).mono le_rfl ?_
  rintro ret μ' ⟨hret, hread, hframe⟩
  refine ⟨hret, hframe, (fun i => if i = chosen then pool last else pool i), ?_, ?_, ?_⟩
  · intro i hi
    by_cases h : i = chosen <;> simpa [h] using hread i hi
  · exact primeErase_distinct hdistinct
  · intro p
    exact primeErase_mem hchosen hdistinct

/-- Save the selected prime's contribution before its slot is overwritten.
The caller tracks the shortened pool length. -/
def primeSelectBody (pErase : ℕ) : Stmt :=
  .set 4 (v 3 *' M (v 0 +' v 1)) ;;
  .call pErase [v 0, v 1, v 2] 5 ;;
  .set 0 (v 4)

theorem primeSelect_meets {lim : Limits} {P : Program}
    {d entry pErase base chosen last modulus : ℕ}
    {μ : ℕ → ℤ} {pool : ℕ → ℕ}
    (hentry : P[entry]? = some (primeSelectBody pErase))
    (herase : P[pErase]? = some primeEraseBody)
    (hpool : ∀ i ≤ last, μ (base+i) = (pool i : ℤ))
    (hdistinct : ∀ i ≤ last, ∀ j ≤ last, pool i = pool j → i = j)
    (hchosen : chosen ≤ last) (hspace : base+last < lim.space)
    (hword : (lim.space : ℤ) ≤ lim.word) (hvalue : (pool last : ℤ) ≤ lim.word)
    (hmod : (modulus : ℤ) ≤ lim.word) (hprime : (pool chosen : ℤ) ≤ lim.word)
    (hprod : (modulus : ℤ) * pool chosen ≤ lim.word) (hdepth : d < lim.depth) :
    Meets lim P entry d [base, chosen, last, modulus] μ 60 fun ret μ' =>
      ret = (modulus : ℤ) * pool chosen ∧ SameOutside μ μ' base (last+1) ∧
      ∃ live : ℕ → ℕ,
        (∀ i < last, μ' (base+i) = (live i : ℤ)) ∧
        (∀ i < last, ∀ j < last, live i = live j → i = j) ∧
        ∀ p : ℕ, (∃ i < last, live i = p) ↔ (∃ i ≤ last, pool i = p) ∧ p ≠ pool chosen := by
  apply Meets.of_body hentry
  unfold primeSelectBody
  have hchosenval := hpool chosen hchosen
  have hnonneg : (0 : ℤ) ≤ (modulus : ℤ) * pool chosen := by positivity
  refine Ends.setToThen ((modulus : ℤ) * pool chosen) ?_ ?_ ?_
  · refine Ends.callToThen
      (primeErase_livePool_meets (d := d+1) herase hpool hdistinct hchosen hspace hword hvalue)
      ?_ ?_ hdepth ?_
    · rintro ret μ' ⟨rfl, hframe, hlive⟩
      exact Ends.setTo (x := 0) ((modulus : ℤ) * pool chosen)
        ⟨by simp, hframe, hlive⟩ (by light_side) (by light_time)
    · light_side
    · light_time
  · light_side [hchosenval]
  · light_time

end APSPResearch

end

/-! ### merged from `OracleWalshSparseSchedule` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

/-- The scan starts at the least nonnegative solution and advances by the
modulus. Its length can be computed without inspecting candidate digits. -/
def oracleSparseDigitCount (side p seed : ℕ) : ℕ :=
  if seed < side then (side-1-seed)/p+1 else 0

def oracleSparseDigit (p seed j : ℕ) : ℕ := seed+p*j

theorem oracleSparseDigit_lt_iff {side p seed j : ℕ} (hp : 0 < p) :
    oracleSparseDigit p seed j < side ↔ j < oracleSparseDigitCount side p seed := by
  unfold oracleSparseDigit oracleSparseDigitCount
  split_ifs with hs
  · have h : seed+p*j < side ↔ p*j ≤ side-1-seed := by omega
    rw [h,Nat.mul_comm,← Nat.le_div_iff_mul_le hp]
    omega
  · omega

/-- An exact parametrization of the row's support, including the case
where the digit side is larger than the modulus. -/
theorem oracleSparseDigit_support {side p seed digit : ℕ} (hp : 0 < p) (hseed : seed < p) :
    digit < side ∧ digit % p = seed ↔
      ∃ j < oracleSparseDigitCount side p seed, oracleSparseDigit p seed j = digit := by
  constructor
  · rintro ⟨hd,hr⟩
    have e : oracleSparseDigit p seed (digit/p) = digit := by
      rw [← hr]
      exact Nat.mod_add_div digit p
    exact ⟨digit/p,(oracleSparseDigit_lt_iff hp).1 (by simpa only [e] using hd),e⟩
  · rintro ⟨j,hj,rfl⟩
    refine ⟨(oracleSparseDigit_lt_iff hp).2 hj,?_⟩
    unfold oracleSparseDigit
    rw [Nat.add_comm,Nat.mul_add_mod,Nat.mod_eq_of_lt hseed]

theorem oracleSparseDigit_injective {p seed : ℕ} (hp : 0 < p) :
    Function.Injective (oracleSparseDigit p seed) := by
  intro a b h
  exact Nat.eq_of_mul_eq_mul_left hp (Nat.add_left_cancel h)

/-- Sparse support for BC: solve the digit congruence before enumeration. -/
theorem oracleSparseLeft_support {p side digit : ℕ} [NeZero p]
    (target residue : ZMod p) :
    digit < side ∧ target = residue+(digit : ZMod p) ↔
      ∃ j < oracleSparseDigitCount side p (target-residue).val,
        oracleSparseDigit p (target-residue).val j = digit := by
  have hp : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  have hmod : target = residue+(digit : ZMod p) ↔ digit % p = (target-residue).val := by
    rw [add_comm,← sub_eq_iff_eq_add]
    constructor
    · intro h
      rw [h,ZMod.val_natCast]
    · intro h
      rw [← ZMod.natCast_zmod_val (target-residue),← ZMod.natCast_zmod_val (digit : ZMod p),
        ZMod.val_natCast,h]
  rw [hmod]
  exact oracleSparseDigit_support hp (ZMod.val_lt _)

/-- Sparse support for AC when the side is invertible modulo the trial.
The supplied unit is the cached multiplicative inverse certificate. -/
theorem oracleSparseRight_support {p side digit : ℕ} [NeZero p]
    (target residue : ZMod p) (unit : (ZMod p)ˣ) (hunit : (unit : ZMod p) = side) :
    digit < side ∧ target = residue-(side : ZMod p)*(digit : ZMod p) ↔
      ∃ j < oracleSparseDigitCount side p (0-((unit⁻¹ : (ZMod p)ˣ) : ZMod p)*(target-residue)).val,
        oracleSparseDigit p (0-((unit⁻¹ : (ZMod p)ˣ) : ZMod p)*(target-residue)).val j = digit := by
  let inverse := ((unit⁻¹ : (ZMod p)ˣ) : ZMod p)
  have he : inverse*(side : ZMod p) = 1 := by rw [← hunit]; exact Units.inv_mul unit
  have he' : (side : ZMod p)*inverse = 1 := by rw [mul_comm,he]
  have support := oracleSparseLeft_support (side := side) (digit := digit)
    (target := 0-inverse*(target-residue)) (residue := 0)
  simp only [sub_zero, zero_add] at support
  rw [← support]
  simp only [zero_sub]
  apply and_congr_right
  intro _
  constructor
  · intro h
    rw [h]
    rw [show residue-(side : ZMod p)*(digit : ZMod p)-residue = -((side : ZMod p)*(digit : ZMod p)) by ring]
    rw [mul_neg,← mul_assoc,he,one_mul,neg_neg]
  · intro h
    rw [← h, mul_neg,← mul_assoc,he',one_mul]
    ring

/-- Generate the first BC support digit directly from a physical cached
residue. Both inputs are reduced, so one conditional addition suffices. -/
def oracleSparseLeftSeedBody : Stmt :=
  .set 3 (v 1 -' M (v 0)) ;;
  .ite (v 3 <' k 0) (.set 0 (v 3 +' v 2)) (.set 0 (v 3))

theorem oracleSparseLeftSeed_meets
    {lim : Limits} {P : Program} {d entry address p : ℕ}
    {μ : ℕ → ℤ} (target : ℤ)
    (hentry : P[entry]? = some oracleSparseLeftSeedBody)
    (haddr : address < lim.space) (hpword : (p : ℤ) ≤ lim.word)
    (hwords : (lim.space : ℤ) ≤ lim.word)
    (htarget : 0 ≤ target ∧ target < (p : ℤ))
    (hresidue : 0 ≤ μ address ∧ μ address < (p : ℤ)) :
    Meets lim P entry d [address,target,p] μ 25 (fun ret mem =>
        ret = (target-μ address) % (p : ℤ) ∧ mem = μ) := by
  apply Meets.of_body hentry
  let rest := target-μ address
  have hrest : -(p : ℤ) < rest ∧ rest < (p : ℤ) := by dsimp [rest]; omega
  unfold oracleSparseLeftSeedBody
  light_set rest using rest
  light_if hn hp : rest < 0
  · have hkey : rest % (p : ℤ) = rest+(p : ℤ) := by
      have hh := Int.emod_eq_of_lt (a := rest+(p : ℤ)) (b := (p : ℤ)) (by omega) (by omega)
      simpa using hh
    light_set (rest+(p : ℤ))
    exact ⟨hkey.symm,rfl⟩
  · have hkey := Int.emod_eq_of_lt (a := rest) (b := (p : ℤ)) (by omega) hrest.2
    light_set rest
    exact ⟨hkey.symm,rfl⟩

/-- Emit only actual support positions, in increasing order. The loop needs
neither a precomputed length nor a table indexed by rejected digits. -/
def oracleSparseDigitEmitStep : Stmt :=
  .store (v 0 +' v 6) (v 1 +' v 5) ;;
  .set 5 (v 5 +' v 3) ;;
  .set 6 (v 6 +' k 1)

def oracleSparseDigitEmitBody : Stmt :=
  .set 5 (v 2) ;;
  .set 6 (k 0) ;;
  .while (v 5 <' v 4) oracleSparseDigitEmitStep ;;
  .set 0 (v 6)

def oracleSparseDigitEmitTime (side p seed : ℕ) : ℕ :=
  40*oracleSparseDigitCount side p seed+30

theorem oracleSparseDigitEmit_meets
    {lim : Limits} {P : Program} {d entry dst rowOffset side p seed : ℕ} {μ : ℕ → ℤ}
    (hentry : P[entry]? = some oracleSparseDigitEmitBody)
    (hp : 0 < p) (hseed : seed < p)
    (hregion : dst+oracleSparseDigitCount side p seed ≤ lim.space)
    (hspace : (lim.space : ℤ) ≤ lim.word)
    (hword : ((rowOffset+side+p : ℕ) : ℤ) ≤ lim.word) :
    Meets lim P entry d [dst,rowOffset,seed,p,side] μ (oracleSparseDigitEmitTime side p seed)
      (fun ret mem =>
        ret = (oracleSparseDigitCount side p seed : ℤ) ∧
        (∀ j < oracleSparseDigitCount side p seed,
          mem (dst+j) = ((rowOffset+oracleSparseDigit p seed j : ℕ) : ℤ)) ∧
        SameOutside μ mem dst (oracleSparseDigitCount side p seed)) := by
  apply Meets.of_body hentry
  let len := oracleSparseDigitCount side p seed
  let digit (j : ℕ) := oracleSparseDigit p seed j
  let f (j : ℕ) : ℤ := rowOffset+digit j
  let Inv (j : ℕ) (σ : State) : Prop :=
    σ = ⟨frame [dst,rowOffset,seed,p,side,digit j,j],wrote μ dst f j⟩
  have hnext (j : ℕ) : digit (j+1) = digit j+p := by simp [digit,oracleSparseDigit,Nat.mul_add,Nat.add_assoc]
  have hlen : (len : ℤ) ≤ lim.word := by omega
  have hLive (j : ℕ) (hj : j < len) : digit j < side := (oracleSparseDigit_lt_iff hp).2 hj
  have hFinish : side ≤ digit len := by
    exact Nat.le_of_not_gt (fun ht => (Nat.lt_irrefl len) ((oracleSparseDigit_lt_iff hp).1 ht))
  have hLast : digit len < side+p := by
    by_cases hz : len=0
    · simpa [hz,digit,oracleSparseDigit] using (show seed < side+p by omega)
    · have hprev : digit (len-1) < side := hLive _ (by omega)
      have hf := hnext (len-1)
      rw [Nat.sub_add_cancel (by omega : 1 ≤ len)] at hf
      omega
  have hLastW : (digit len : ℤ) ≤ lim.word := by omega
  unfold oracleSparseDigitEmitBody oracleSparseDigitEmitTime
  light_set (seed : ℤ) using len
  light_set (0 : ℤ) using len
  have hloop : Ends lim P d (.while (v 5 <' v 4) oracleSparseDigitEmitStep)
      ⟨frame [dst,rowOffset,seed,p,side,seed,0],μ⟩ (40*len+6) (Inv len) := by
    refine Ends.whileConst Inv len 30 ?_ ?_ ?_ ?_
    · simp [Inv,digit,oracleSparseDigit,wrote_zero]
    · intro j σ hj hInv
      change σ = _ at hInv
      subst σ
      have hlt := hLive j hj
      have hNextW : (digit (j+1) : ℤ) ≤ lim.word := by
        rw [hnext]
        omega
      have hf : f j ≤ lim.word := by
        dsimp [f]
        omega
      refine ⟨by light_side,by light_side,?_⟩
      unfold oracleSparseDigitEmitStep
      light_store (dst+j) (f j) using f,Nat.cast_add
      have he : (digit (j+1) : ℤ) = (digit j : ℤ)+p := by exact_mod_cast hnext j
      light_set (digit (j+1) : ℤ) using he
      light_set ((j+1 : ℕ) : ℤ)
      simp [Inv,setLocal,Nat.cast_add,wrote_succ]
    · intro σ hInv
      change σ = _ at hInv
      subst σ
      exact ⟨by light_side,by light_side,rfl⟩
    · simp [Cond.cost,Expr.cost]
      omega
  refine Ends.pieceThen hloop ?_ (by light_time [len])
  intro σ hσ
  change σ = _ at hσ
  subst σ
  light_set (len : ℤ) using len
  refine ⟨rfl,?_,?_⟩
  · intro j hj
    change wrote μ dst f len (dst+j) = _
    simpa only [f,digit,Nat.cast_add] using (wrote_done (μ := μ) (dst := dst) (f := f) hj)
  · intro k hk
    change wrote μ dst f len k = μ k
    exact wrote_rest hk

/-- Materialize one BC row support directly from the cached matrix cell.
The output consists of the packed outer ranks of its nonzero entries. -/
def oracleSparseLeftSupportBody (pSeed pEmit : ℕ) : Stmt :=
  .call pSeed [v 0,v 1,v 2] 6 ;;
  .call pEmit [v 3,v 4,v 6,v 2,v 5] 0

theorem oracleSparseLeftSupport_meets
    {lim : Limits} {P : Program} {d entry pSeed pEmit address p dst rowOffset side : ℕ}
    {μ : ℕ → ℤ} (target : ℤ)
    (hentry : P[entry]? = some (oracleSparseLeftSupportBody pSeed pEmit))
    (hseedEntry : P[pSeed]? = some oracleSparseLeftSeedBody)
    (hemitEntry : P[pEmit]? = some oracleSparseDigitEmitBody)
    (hdepth : d < lim.depth)
    (haddr : address < lim.space) (hspace : (lim.space : ℤ) ≤ lim.word)
    (hword : ((rowOffset+side+p : ℕ) : ℤ) ≤ lim.word)
    (htarget : 0 ≤ target ∧ target < (p : ℤ))
    (hresidue : 0 ≤ μ address ∧ μ address < (p : ℤ))
    (hregion : dst+oracleSparseDigitCount side p ((target-μ address) % (p : ℤ)).toNat ≤ lim.space) :
    let seed := ((target-μ address) % (p : ℤ)).toNat
    let len := oracleSparseDigitCount side p seed
    Meets lim P entry d [address,target,p,dst,rowOffset,side] μ
      (oracleSparseDigitEmitTime side p seed+50) (fun ret mem =>
        ret = (len : ℤ) ∧
        (∀ j < len, mem (dst+j) = ((rowOffset+oracleSparseDigit p seed j : ℕ) : ℤ)) ∧
        SameOutside μ mem dst len) := by
  dsimp only
  apply Meets.of_body hentry
  let seed := ((target-μ address) % (p : ℤ)).toNat
  have hp : 0 < p := by omega
  have hpWord : (p : ℤ) ≤ lim.word := by omega
  have hseedCast : (seed : ℤ) = (target-μ address) % (p : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
  have hseed : seed < p := by
    have h := Int.emod_lt_of_pos (target-μ address) (by omega : (0 : ℤ) < p)
    omega
  have hStart := oracleSparseLeftSeed_meets (d := d+1) target hseedEntry haddr hpWord hspace htarget hresidue
  unfold oracleSparseLeftSupportBody
  light_call hStart using seed,oracleSparseDigitEmitTime with ret mem hpost
  obtain ⟨hret,hmem⟩ := hpost
  subst mem
  have he := oracleSparseDigitEmit_meets (d := d+1) (μ := μ) hemitEntry hp hseed hregion hspace hword
  refine Ends.callTo he (fun _ _ post => post) ?_ hdepth ?_
  · light_side [hret,hseedCast]
  · light_time [seed,oracleSparseDigitEmitTime]

end APSPResearch

end

/-! ### merged from `OracleWalshRightSparseSchedule` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

/-- Invert the AC digit shift using the cached inverse of the side.
The coordinates are reduced, so the signed product has magnitude below p². -/
def oracleSparseRightSeedBody (pMod : ℕ) : Stmt :=
  .call pMod [v 2 *' (M (v 0) -' v 1),v 3,v 4] 0

def oracleSparseRightSeedTime (p : ℕ) : ℕ :=
  43*(Nat.log 2 (p*p+1)+1)+60

theorem oracleSparseRightSeed_meets
    {lim : Limits} {P : Program} {d entry pMod address p fr : ℕ}
    {μ : ℕ → ℤ} (target inverse : ℤ)
    (hentry : P[entry]? = some (oracleSparseRightSeedBody pMod))
    (hmod : P[pMod]? = some emodBody)
    (hdepth : d < lim.depth) (hmodPre : Emod.Pre lim p (p*p) fr)
    (haddr : address < fr)
    (htarget : 0 ≤ target ∧ target < (p : ℤ))
    (hinverse : 0 ≤ inverse ∧ inverse < (p : ℤ))
    (hresidue : 0 ≤ μ address ∧ μ address < (p : ℤ)) :
    Meets lim P entry d [address,target,inverse,p,fr] μ (oracleSparseRightSeedTime p)
      (fun ret mem => ret = (inverse*(μ address-target)) % (p : ℤ) ∧ Kept μ mem fr) := by
  apply Meets.of_body hentry
  have hp := hmodPre.mod_pos
  have hw := hmodPre.word
  have hs := hmodPre.space
  have hfree := hmodPre.free
  have hdiff : |μ address-target| ≤ (p : ℤ) := by apply abs_le.mpr; omega
  have hinv : |inverse| ≤ (p : ℤ) := by apply abs_le.mpr; omega
  have habs : |inverse*(μ address-target)| ≤ ((p*p : ℕ) : ℤ) := by
    rw [abs_mul,Nat.cast_mul]
    exact mul_le_mul hinv hdiff (abs_nonneg _) (by positivity)
  have hdw := abs_le.mp hdiff
  have haw := abs_le.mp habs
  have hsize : (inverse*(μ address-target)).natAbs ≤ p*p := by
    exact_mod_cast (Int.natCast_natAbs _).trans_le habs
  have ht := emodRounds_le (M := p) hsize
  have htime : emodTime (inverse*(μ address-target)).natAbs p ≤ 43*(Nat.log 2 (p*p+1)+1)+34 := by
    simp only [emodTime]
    omega
  have h := emod_meets (μ := μ) (d := d+1) hmod hmodPre habs
  unfold oracleSparseRightSeedBody oracleSparseRightSeedTime
  exact Ends.callTo h (fun _ _ post => post) (by light_side) hdepth (by light_time)

/-- Materialize the packed outer ranks for the negated AC residue.
Arguments are address, target, inverse, modulus, remainder scratch,
destination, packed row offset, and digit side. -/
def oracleSparseRightSupportBody (pSeed pEmit : ℕ) : Stmt :=
  .call pSeed [v 0,v 1,v 2,v 3,v 4] 8 ;;
  .call pEmit [v 5,v 6,v 8,v 3,v 7] 0

theorem oracleSparseRightSupport_meets
    {lim : Limits} {P : Program} {d entry pSeed pEmit pMod address p fr dst rowOffset side : ℕ}
    {μ : ℕ → ℤ} (target inverse : ℤ)
    (hentry : P[entry]? = some (oracleSparseRightSupportBody pSeed pEmit))
    (hseedEntry : P[pSeed]? = some (oracleSparseRightSeedBody pMod))
    (hemitEntry : P[pEmit]? = some oracleSparseDigitEmitBody)
    (hmod : P[pMod]? = some emodBody) (hdepth : d+1 < lim.depth)
    (hmodPre : Emod.Pre lim p (p*p) fr)
    (haddr : address < fr)
    (hword : ((rowOffset+side+p : ℕ) : ℤ) ≤ lim.word)
    (htarget : 0 ≤ target ∧ target < (p : ℤ))
    (hinverse : 0 ≤ inverse ∧ inverse < (p : ℤ))
    (hresidue : 0 ≤ μ address ∧ μ address < (p : ℤ))
    (hregion : dst+oracleSparseDigitCount side p ((inverse*(μ address-target)) % (p : ℤ)).toNat ≤ fr) :
    let seed := ((inverse*(μ address-target)) % (p : ℤ)).toNat
    let len := oracleSparseDigitCount side p seed
    Meets lim P entry d [address,target,inverse,p,fr,dst,rowOffset,side] μ
      (oracleSparseRightSeedTime p+oracleSparseDigitEmitTime side p seed+50) (fun ret mem =>
        ret = (len : ℤ) ∧
        (∀ j < len, mem (dst+j) = ((rowOffset+oracleSparseDigit p seed j : ℕ) : ℤ)) ∧
        KeptBut μ mem fr dst len) := by
  dsimp only
  apply Meets.of_body hentry
  let seed := ((inverse*(μ address-target)) % (p : ℤ)).toNat
  have hp := hmodPre.mod_pos
  have hfree := hmodPre.free
  have hspace := hmodPre.space
  have hseedCast : (seed : ℤ) = (inverse*(μ address-target)) % (p : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
  have hseed : seed < p := by
    have h := Int.emod_lt_of_pos (inverse*(μ address-target)) (by omega : (0 : ℤ) < p)
    omega
  have hStart := oracleSparseRightSeed_meets (d := d+1) target inverse hseedEntry hmod hdepth
    hmodPre haddr htarget hinverse hresidue
  unfold oracleSparseRightSupportBody
  light_call hStart with ret mem hpost
  obtain ⟨hret,hkeep⟩ := hpost
  change dst+oracleSparseDigitCount side p seed ≤ fr at hregion
  have he := oracleSparseDigitEmit_meets (d := d+1) (μ := mem) hemitEntry
    (show 0 < p by omega) hseed (by omega : dst+oracleSparseDigitCount side p seed ≤ lim.space) hspace hword
  refine Ends.callTo he ?_ (by light_side [hret,hseedCast]) (by omega) (by light_time [seed])
  intro result mem' post
  exact ⟨post.1,post.2.1,fun k hk => (post.2.2 k hk.2).trans (hkeep k hk.1)⟩

/-- The executable seed is the canonical representative in the support
theorem whenever the physical inverse word represents the cached unit. -/
theorem oracleSparseRightSeed_eq_val {p : ℕ} [NeZero p] (target residue inverse : ℤ)
    (unit : (ZMod p)ˣ) (hinverse : (inverse : ZMod p) = ((unit⁻¹ : (ZMod p)ˣ) : ZMod p)) :
    ((inverse*(residue-target)) % (p : ℤ)).toNat =
      (0-((unit⁻¹ : (ZMod p)ˣ) : ZMod p)*((target : ZMod p)-(residue : ZMod p))).val := by
  have hv := ZMod.val_intCast (n := p) (inverse*(residue-target))
  rw [← hv, Int.toNat_natCast]
  congr 1
  push_cast
  rw [hinverse]
  ring

end APSPResearch

end

-- ported by pkg/scripts/port.py

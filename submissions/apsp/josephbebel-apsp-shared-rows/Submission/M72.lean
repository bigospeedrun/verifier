module

public import Mathlib
public import Submission.M20
public meta import Submission.M3
public import Submission.M39
public import Submission.M40
public import Submission.M57
public import Submission.M62
public meta import Submission.M8
set_option autoImplicit true
set_option maxHeartbeats 800000


section

@[expose] public section


/-!
# Stage 1 Primary Contact-Geometry Checker Definitions (ModSrContactCheck)

- Exact primary parameters and `Ck.E` polynomial expressions (`srJ2E`..`srU2DE`).
- Fast `O(log n)` bias construction (`srBias16`..`srBias289`), Kronecker point builders,
  shared integer evaluators (`srEvalDeg3`, `srEvalDeg7`, `srEvalDeg10`, `srEvalSlackMult`),
  and outward 8-digit ratio/slack checkers (`srCheckRat8`, `srCheckSlack8`, `srFastPlainOK`).
- Contact-geometry cell checker (`srHinge`, `srPlanes`, `srDual`, `srSeparates`, `srCheckGroup`,
  `srCheckHorizontal`, `srCheckContactCellWit`) and tree leaf collector (`srCollectLeaves`).
-/

namespace APSPResearch
namespace Modular

open SrIval Ck SrPriceFan

/-! ## §1. Exact Primary Parameters and Polynomial Expressions (`Ck.E`) -/

def srPL : ℤ := 116717735204802
def srPW : ℤ := 75424823599644
def srPR : ℤ := 116314953353391
def srPM : ℤ := 43181933448344
def srPD : ℤ := 25972480737044
def srPP : ℤ := 219293899436002
def srPC : ℤ := 100000000000000

def srTau0 : ℤ := 1368751541
def srTau1 : ℤ := 1816642943
def srTau2 : ℤ := 387368836

def srPrimPar : Par where
  c := 2 * srPC
  w := 2 * srPW
  l := 2 * srPL
  t := srPR + srPM - srPD
  p := srPM
  q := srPR + srPD
  price := 2 * srPP

theorem srPrimaryAxes_eq :
    srPrimaryAxes.l = srPL / srPC ∧ srPrimaryAxes.w = srPW / srPC ∧
    srPrimaryAxes.r = srPR / srPC ∧ srPrimaryAxes.m = srPM / srPC ∧
    srPrimaryAxes.d = srPD / srPC ∧ srPrimaryAxes.price = srPP / srPC := by
  decide +kernel

def srJ2E : E := jE srPrimPar
def srSlackE : E := massFanE srPrimPar srTau0 srTau1 srTau2

def srM0E : E := E.mul (E.const srTau0) (Ck.z 0)
def srM1E : E := E.mul (E.const srTau1) (Ck.z 1)
def srM2E : E := E.mul (E.const srTau2) (Ck.z 2)
def srMsumE : E := E.add (E.add srM0E srM1E) srM2E

def srFactorE : E :=
  E.add (E.add (E.mul (E.const (srPrimPar.t ^ 2)) (E.mul srM1E srM2E))
               (E.mul (E.const (srPrimPar.q ^ 2)) (E.mul srM2E srM0E)))
        (E.mul (E.const (srPrimPar.p ^ 2)) (E.mul srM0E srM1E))

def srMultE : E :=
  E.mul (E.mul (E.mul (E.mul (E.const 4) (Ck.sq srMsumE)) r3) (Ck.sq delta)) srFactorE

def srBDenE : E := E.mul (E.const 4) (E.mul srMsumE r3)
def srU12E : E := E.mul (rI 1) (rI 2)
def srU20E : E := E.mul (rI 2) (rI 0)
def srU01E : E := E.mul (rI 0) (rI 1)

def srB0E : E := E.mul (E.sub (E.add (E.mul (E.const srTau1) srU20E) (E.mul (E.const srTau2) srU01E))
                   (E.mul (E.const srTau0) srU12E)) delta
def srB1E : E := E.mul (E.sub (E.add (E.mul (E.const srTau2) srU01E) (E.mul (E.const srTau0) srU12E))
                   (E.mul (E.const srTau1) srU20E)) delta
def srB2E : E := E.mul (E.sub (E.add (E.mul (E.const srTau0) srU12E) (E.mul (E.const srTau1) srU20E))
                   (E.mul (E.const srTau2) srU01E)) delta

def srU0NE : E := E.sub (E.mul (Ck.sq (S 0)) srU12E)
  (E.mul (E.mul (Ck.sq (Ck.z 0)) (rI 0)) (Ck.sq (E.sub (E.mul (E.const 2) delta) (S 0))))
def srU0DE : E := E.mul (Ck.sq delta) srU12E
def srU1NE : E := E.sub (E.mul (Ck.sq (S 1)) srU20E)
  (E.mul (E.mul (Ck.sq (Ck.z 1)) (rI 1)) (Ck.sq (E.sub (E.mul (E.const 2) delta) (S 1))))
def srU1DE : E := E.mul (Ck.sq delta) srU20E
def srU2NE : E := E.sub (E.mul (Ck.sq (S 2)) srU01E)
  (E.mul (E.mul (Ck.sq (Ck.z 2)) (rI 2)) (Ck.sq (E.sub (E.mul (E.const 2) delta) (S 2))))
def srU2DE : E := E.mul (Ck.sq delta) srU01E

/-- Concrete 3×3 integer cone matrix (avoids nested-closure blowup at depth 24). -/
structure SrCone where
  v00 : ℕ
  v01 : ℕ
  v02 : ℕ
  v10 : ℕ
  v11 : ℕ
  v12 : ℕ
  v20 : ℕ
  v21 : ℕ
  v22 : ℕ

def SrCone.toCone (C : SrCone) : Cone
  | 0, 0 => C.v00 | 0, 1 => C.v01 | 0, 2 => C.v02
  | 1, 0 => C.v10 | 1, 1 => C.v11 | 1, 2 => C.v12
  | 2, 0 => C.v20 | 2, 1 => C.v21 | 2, 2 => C.v22
  | _, _ => 0

def srIdSrCone : SrCone := ⟨1, 0, 0, 0, 1, 0, 0, 0, 1⟩

theorem srPrimary_j2_ok : leafOK16 srJ2E srIdSrCone.toCone = true := by decide +kernel

/-! ## §2. Fast Kronecker Ratio Extraction + Certified `leaf_coeff_nonneg16` Verification -/

/-- Fast O(log n) `biasN W n` for `n ∈ {16, 64, 121, 289}` using kernel-primitive `Nat.pow`. -/
def srBias16 (W : ℕ) : ℕ :=
  let b1 := 2 ^ (W - 1)
  let b2 := b1 + b1 * 2 ^ W
  let b4 := b2 + b2 * 2 ^ (2 * W)
  let b8 := b4 + b4 * 2 ^ (4 * W)
  b8 + b8 * 2 ^ (8 * W)

def srBias64 (W : ℕ) : ℕ :=
  let b16 := srBias16 W
  let b32 := b16 + b16 * 2 ^ (16 * W)
  b32 + b32 * 2 ^ (32 * W)

def srBias121 (W : ℕ) : ℕ :=
  let b1 := 2 ^ (W - 1)
  let b8 := let b2 := b1 + b1 * 2 ^ W; let b4 := b2 + b2 * 2 ^ (2 * W); b4 + b4 * 2 ^ (4 * W)
  let b16 := b8 + b8 * 2 ^ (8 * W)
  let b32 := b16 + b16 * 2 ^ (16 * W)
  let b64 := b32 + b32 * 2 ^ (32 * W)
  let b96 := b64 + b32 * 2 ^ (64 * W)
  let b112 := b96 + b16 * 2 ^ (96 * W)
  let b120 := b112 + b8 * 2 ^ (112 * W)
  b120 + b1 * 2 ^ (120 * W)

def srBias289 (W : ℕ) : ℕ :=
  let b1 := 2 ^ (W - 1)
  let b2 := b1 + b1 * 2 ^ W
  let b4 := b2 + b2 * 2 ^ (2 * W)
  let b8 := b4 + b4 * 2 ^ (4 * W)
  let b16 := b8 + b8 * 2 ^ (8 * W)
  let b32 := b16 + b16 * 2 ^ (16 * W)
  let b64 := b32 + b32 * 2 ^ (32 * W)
  let b128 := b64 + b64 * 2 ^ (64 * W)
  let b256 := b128 + b128 * 2 ^ (128 * W)
  let b288 := b256 + b32 * 2 ^ (256 * W)
  b288 + b1 * 2 ^ (288 * W)

/-- Build the Kronecker point `V^T (2^(B*W), 2^W, 1)` for base `B` (`B = d + 1`). -/
def srKronXsB (B W : ℕ) (V : Cone) : ℕ → ℤ :=
  let p1 : ℤ := 2 ^ W
  let p0 : ℤ := 2 ^ (B * W)
  let x0 : ℤ := (V 0 0 : ℤ) * p0 + (V 1 0 : ℤ) * p1 + (V 2 0 : ℤ)
  let x1 : ℤ := (V 0 1 : ℤ) * p0 + (V 1 1 : ℤ) * p1 + (V 2 1 : ℤ)
  let x2 : ℤ := (V 0 2 : ℤ) * p0 + (V 1 2 : ℤ) * p1 + (V 2 2 : ℤ)
  fun k => match k with | 0 => x0 | 1 => x1 | 2 => x2 | n => (V 0 n : ℤ) * p0 + (V 1 n : ℤ) * p1 + (V 2 n : ℤ)

def srKronXs (W : ℕ) (V : Cone) : ℕ → ℤ := srKronXsB 17 W V

/-- Direct shared integer evaluators (algebraically identical to `Ck.E.evalZ`, 20× faster). -/
def srEvalDeg3 (x0 x1 x2 : ℤ) : ℤ × ℤ × ℤ × ℤ × ℤ :=
  let Z := x0 + x1 + x2
  let yz := x1 + x2; let zx := x2 + x0; let xy := x0 + x1
  (yz * zx * xy, Z * x0 * yz, Z * x1 * zx, Z * x2 * xy, 2 * x0 * x1 * x2)

def srEvalDeg7 (x0 x1 x2 : ℤ) : ℤ × ℤ × ℤ × ℤ :=
  let Z := x0 + x1 + x2
  let yz := x1 + x2; let zx := x2 + x0; let xy := x0 + x1
  let del := yz * zx * xy
  let u0 := Z * yz - x1 * x2; let u1 := Z * zx - x2 * x0; let u2 := Z * xy - x0 * x1
  let u12 := u1 * u2; let u20 := u2 * u0; let u01 := u0 * u1
  let mSum := srTau0 * x0 + srTau1 * x1 + srTau2 * x2
  (4 * mSum * (u01 * u2),
   (srTau1 * u20 + srTau2 * u01 - srTau0 * u12) * del,
   (srTau2 * u01 + srTau0 * u12 - srTau1 * u20) * del,
   (srTau0 * u12 + srTau1 * u20 - srTau2 * u01) * del)

def srEvalDeg10 (x0 x1 x2 : ℤ) : ℤ × ℤ × ℤ × ℤ × ℤ × ℤ :=
  let Z := x0 + x1 + x2
  let yz := x1 + x2; let zx := x2 + x0; let xy := x0 + x1
  let del := yz * zx * xy; let d2 := del * del
  let s0 := Z * x0 * yz; let s1 := Z * x1 * zx; let s2 := Z * x2 * xy
  let u0 := Z * yz - x1 * x2; let u1 := Z * zx - x2 * x0; let u2 := Z * xy - x0 * x1
  let u12 := u1 * u2; let u20 := u2 * u0; let u01 := u0 * u1
  let ds0 := 2 * del - s0; let ds1 := 2 * del - s1; let ds2 := 2 * del - s2
  (s0 * s0 * u12 - x0 * x0 * u0 * (ds0 * ds0), d2 * u12,
   s1 * s1 * u20 - x1 * x1 * u1 * (ds1 * ds1), d2 * u20,
   s2 * s2 * u01 - x2 * x2 * u2 * (ds2 * ds2), d2 * u01)

def srEvalSlackMult (x0 x1 x2 : ℤ) : ℤ × ℤ :=
  let Z := x0 + x1 + x2
  let yz := x1 + x2; let zx := x2 + x0; let xy := x0 + x1
  let del := yz * zx * xy
  let s0 := Z * x0 * yz; let s1 := Z * x1 * zx; let s2 := Z * x2 * xy
  let e := 2 * x0 * x1 * x2
  let t0 := 2 * s0 - e; let t1 := 2 * s1 - e; let t2 := 2 * s2 - e
  let u0 := Z * yz - x1 * x2; let u1 := Z * zx - x2 * x0; let u2 := Z * xy - x0 * x1
  let u12 := u1 * u2; let u20 := u2 * u0; let u01 := u0 * u1
  let uAll := u01 * u2
  let j2 := srPrimPar.price * del - srPrimPar.c * s0 -
            (srPrimPar.w - srPrimPar.p) * s1 - (srPrimPar.l - srPrimPar.q) * s2
  let m0 := srTau0 * x0; let m1 := srTau1 * x1; let m2 := srTau2 * x2
  let m01 := m0 * m1; let m12 := m1 * m2; let m20 := m2 * m0
  let mSum := m0 + m1 + m2
  let fac := (srPrimPar.t ^ 2) * m12 + (srPrimPar.q ^ 2) * m20 + (srPrimPar.p ^ 2) * m01
  let ee := e * e
  let right :=
    m12 * uAll * (t0 * t0 + ee) + m20 * uAll * (t1 * t1 + ee) + m01 * uAll * (t2 * t2 + ee) +
    m0 * m0 * (x1 * x2 * t1 * t2 * u12) +
    m1 * m1 * (x2 * x0 * t2 * t0 * u20) +
    m2 * m2 * (x0 * x1 * t0 * t1 * u01)
  let slack := mSum * (m01 * m2) * (4 * uAll * (j2 * j2)) - fac * right
  let mult := 4 * (mSum * mSum) * uAll * (del * del) * fac
  (slack, mult)

/-- Fast certified `leafOK16` for `srSlackE` using `srBias289` and `srEvalSlackMult`. -/
def srFastPlainOK (V : Cone) : Bool :=
  let bd := srSlackE.bnd (fun k => V 0 k + V 1 k + V 2 k)
  let W := Nat.log2 bd + 2
  let b := srBias289 W
  let xs := srKronXs W V
  let sl := (srEvalSlackMult (xs 0) (xs 1) (xs 2)).1
  ((sl + (b : ℤ)).toNat &&& b == b)

def srUnit8Nat : ℕ := 100000000
def srUnit8 : ℤ := 100000000
def srScale6 : ℤ := 1000000
def srIval8 (lo8 hi8 : ℤ) : SrIval := ⟨lo8 * srScale6, hi8 * srScale6⟩

/-- Certified ratio check for 8-digit outward witness `(lo8, hi8)` (`lo8 / 10^8 ≤ num/den ≤ hi8 / 10^8`). -/
def srCheckRat8 (b halfW bNum bDen : ℕ) (N D lo8 hi8 : ℤ) : Bool :=
  decide (srUnit8Nat * bNum + lo8.natAbs * bDen < halfW) &&
  decide (srUnit8Nat * bNum + hi8.natAbs * bDen < halfW) &&
  (((srUnit8 * N - lo8 * D + (b : ℤ)).toNat &&& b) == b) &&
  (((hi8 * D - srUnit8 * N + (b : ℤ)).toNat &&& b) == b)

/-- Certified upper bound on `-slack / mult` for 8-digit outward witness `cHi8`. -/
def srCheckSlack8 (b halfW bSl bMu : ℕ) (N D cHi8 : ℤ) : Bool :=
  decide (srUnit8Nat * bSl + cHi8.natAbs * bMu < halfW) &&
  (((srUnit8 * N + cHi8 * D + (b : ℤ)).toNat &&& b) == b)

def srBetaI (x0 x1 x2 t0 t1 t2 : SrIval) : Option (SrIval × SrIval × SrIval) := do
  let r0 ← SrIval.div x0 t0; let r1 ← SrIval.div x1 t1; let r2 ← SrIval.div x2 t2
  let b0 ← SrIval.divInt (SrIval.sub (SrIval.add r1 r2) r0) 2
  let b1 ← SrIval.divInt (SrIval.sub (SrIval.add r2 r0) r1) 2
  let b2 ← SrIval.divInt (SrIval.sub (SrIval.add r0 r1) r2) 2
  return (b0, b1, b2)

def srHingeAxis (si e ti r : SrIval) : Option SrIval :=
  if r.lo < 0 || (SrIval.sub (SrIval.sub si e) r).lo < 0 then none
  else do
    let u ← SrIval.div (SrIval.mul r (SrIval.sub (SrIval.sub ti e) r)) (SrIval.mul e ti)
    let q ← SrIval.div u (SrIval.add SrIval.one u)
    return q.lower

def srHingeMixed (t0 ti v vc first : SrIval) : Option SrIval := do
  let it0 ← SrIval.div SrIval.one t0; let iti ← SrIval.div SrIval.one ti; let ivc ← SrIval.div SrIval.one vc
  let num := SrIval.mul v (SrIval.sub (SrIval.add it0 iti) (SrIval.mul first (SrIval.add ivc it0)))
  let vti ← SrIval.div v ti
  let q ← SrIval.div num (SrIval.add SrIval.one vti)
  return q.lower

def srHinge (s0 s1 s2 e t0 t1 t2 low ratio off : SrIval) (plus : Bool) :
    Option (SrIval × SrIval × SrIval) := do
  let D ← if plus then some off else SrIval.div off ratio
  let T := SrIval.add (SrIval.sub s0 s2) D
  let b ← SrIval.div D s1
  if (SrIval.sub e T).lo ≤ 0 || (SrIval.sub T (SrIval.mul b e)).lo ≤ 0 ||
      D.lo ≤ 0 || (SrIval.sub s1 D).lo ≤ 0 then none
  else do
    let omb := SrIval.sub SrIval.one b
    let p ← SrIval.div (SrIval.sub T (SrIval.mul b e)) omb
    let pc ← SrIval.div (SrIval.sub e T) omb
    let q ← SrIval.divInt (SrIval.add T e) 2
    let qc ← SrIval.divInt (SrIval.sub e T) 2
    let (w0, w1, w2) ← (if plus then do
      let r0 ← SrIval.div (SrIval.mul low (SrIval.sub e T)) (SrIval.sub SrIval.one low)
      let A ← srHingeAxis s0 e t0 r0
      let m1 ← srHingeMixed t0 t1 p pc A; let m2 ← srHingeMixed t0 t2 q qc A
      return (A, SrIval.minLo2 SrIval.zero m1, SrIval.minLo2 SrIval.zero m2)
    else do
      let r1 ← SrIval.div (SrIval.mul low (SrIval.sub T (SrIval.mul b e))) (SrIval.add SrIval.one (SrIval.mul low b))
      let r2 ← SrIval.div (SrIval.mul low (SrIval.add e T)) (SrIval.sub SrIval.one low)
      let A ← srHingeAxis s1 e t1 r1; let D2 ← srHingeAxis s2 e t2 r2
      let m1 ← srHingeMixed t0 t1 p pc SrIval.zero; let m2 ← srHingeMixed t0 t2 q qc SrIval.zero
      return (SrIval.zero, SrIval.minLo2 A m1, SrIval.minLo2 D2 m2) : Option (SrIval × SrIval × SrIval))
    if w0.hi ≥ srTick || w1.hi ≥ srTick || w2.hi ≥ srTick then none
    else
      let clip0 := SrIval.sub (SrIval.mul (SrIval.mul (SrIval.sub SrIval.one w0) SrIval.cut)
                     (SrIval.sub (SrIval.mulInt 2 s0) SrIval.cut)) (SrIval.mul e t0)
      let clip2 := SrIval.sub (SrIval.mul (SrIval.mul (SrIval.sub SrIval.one w2) SrIval.cut)
                     (SrIval.sub (SrIval.mulInt 2 s2) SrIval.cut)) (SrIval.mul e t2)
      if clip0.lo < 0 || clip2.lo < 0 then none else some (w0, w1, w2)

def srPlanes (n0 n1 n2 prod w0 w1 w2 : SrIval) :
    Option (ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ) := do
  let x0 := SrIval.add (SrIval.mul (SrIval.sub w1 w0) n2) (SrIval.mul (SrIval.sub w2 w0) n1)
  let q0 ← SrIval.div x0 n0
  let m00 := max (SrIval.sub (SrIval.sub (SrIval.ofInt 2) w1) w2).hi q0.hi
  let m01 := (SrIval.sub w2 w1).hi; let m02 := (SrIval.sub w1 w2).hi
  let r0 := (SrIval.mul prod (SrIval.add (SrIval.mul w1 n2) (SrIval.mul w2 n1))).lo
  let x1 := SrIval.add (SrIval.mul (SrIval.sub w2 w1) n0) (SrIval.mul (SrIval.sub w0 w1) n2)
  let q1 ← SrIval.div x1 n1
  let m10 := (SrIval.sub w2 w0).hi
  let m11 := max (SrIval.sub (SrIval.sub (SrIval.ofInt 2) w2) w0).hi q1.hi
  let m12 := (SrIval.sub w0 w2).hi
  let r1 := (SrIval.mul prod (SrIval.add (SrIval.mul w2 n0) (SrIval.mul w0 n2))).lo
  let x2 := SrIval.add (SrIval.mul (SrIval.sub w0 w2) n1) (SrIval.mul (SrIval.sub w1 w2) n0)
  let q2 ← SrIval.div x2 n2
  let m20 := (SrIval.sub w1 w0).hi; let m21 := (SrIval.sub w0 w1).hi
  let m22 := max (SrIval.sub (SrIval.sub (SrIval.ofInt 2) w0) w1).hi q2.hi
  let r2 := (SrIval.mul prod (SrIval.add (SrIval.mul w0 n1) (SrIval.mul w1 n0))).lo
  return (m00, m01, m02, m10, m11, m12, m20, m21, m22, r0, r1, r2)

def srCheckDualVec (b0 b1 b2 chi m00 m01 m02 m10 m11 m12 m20 m21 m22 r0 r1 r2 v0 v1 v2 : ℤ) : Bool :=
  if v0 < 0 || v1 < 0 || v2 < 0 then false
  else
    let z := v0 * r0 + v1 * r1 + v2 * r2
    if z ≤ 0 then false
    else
      decide (z * b0 > chi * (v0 * m00 + v1 * m10 + v2 * m20)) &&
      decide (z * b1 > chi * (v0 * m01 + v1 * m11 + v2 * m21)) &&
      decide (z * b2 > chi * (v0 * m02 + v1 * m12 + v2 * m22))

def srDual (B0 B1 B2 cost : SrIval) (m00 m01 m02 m10 m11 m12 m20 m21 m22 r0 r1 r2 : ℤ) : Bool :=
  if cost.hi < 0 then true
  else
    let y0 := B0.lo; let y1 := B1.lo; let y2 := B2.lo; let chi := cost.hi
    let chk := srCheckDualVec y0 y1 y2 chi m00 m01 m02 m10 m11 m12 m20 m21 m22 r0 r1 r2
    let v30 := y0 * (m11 * m22 - m12 * m21) + y1 * (m12 * m20 - m10 * m22) + y2 * (m10 * m21 - m11 * m20)
    let v31 := m00 * (y1 * m22 - y2 * m21) + m01 * (y2 * m20 - y0 * m22) + m02 * (y0 * m21 - y1 * m20)
    let v32 := m00 * (m11 * y2 - m12 * y1) + m01 * (m12 * y0 - m10 * y2) + m02 * (m10 * y1 - m11 * y0)
    chk v30 v31 v32 ||
    chk 0 (y1 * m22 - y2 * m21) (m11 * y2 - m12 * y1) ||
    chk (y0 * m22 - y2 * m20) 0 (m00 * y2 - m02 * y0) ||
    chk (y0 * m11 - y1 * m10) (m00 * y1 - m01 * y0) 0

def srSeparates (B0 B1 B2 n0 n1 n2 prod w0 w1 w2 cost : SrIval) : Bool :=
  match srPlanes n0 n1 n2 prod w0 w1 w2 with
  | none => false
  | some (m00, m01, m02, m10, m11, m12, m20, m21, m22, r0, r1, r2) =>
    srDual B0 B1 B2 cost m00 m01 m02 m10 m11 m12 m20 m21 m22 r0 r1 r2

def srOffOfNat : ℕ → SrIval
  | 0 => SrIval.ofDiv 57 1000
  | 1 => SrIval.ofDiv 64 1000
  | 2 => SrIval.ofDiv 50 1000
  | 3 => SrIval.ofDiv 72 1000
  | 4 => SrIval.ofDiv 41 1000
  | _ => SrIval.ofDiv 80 1000

def srStep100 : SrIval := SrIval.ofDiv 100 1000

def srSqrtLo (I : SrIval) : Option SrIval :=
  if 0 ≤ I.lo then
    let r : ℤ := (Nat.sqrt (I.lo.toNat * srTickNat) : ℤ)
    some ⟨r, r⟩
  else none

def srCheckGroup (s0 s1 s2 e t0 t1 t2 B0 B1 B2 pdir0 pdir1 pdir2 hdir0 hdir1 hdir2
    ps0 ps1 ps2 hs0 hs1 hs2 C low ratio prod v off : SrIval) : Bool :=
  let n0 := SrIval.add (SrIval.add B0 (SrIval.mul srStep100 pdir0)) (SrIval.mul v hdir0)
  let n1 := SrIval.add (SrIval.add B1 (SrIval.mul srStep100 pdir1)) (SrIval.mul v hdir1)
  let n2 := SrIval.add (SrIval.add B2 (SrIval.mul srStep100 pdir2)) (SrIval.mul v hdir2)
  if n0.lo ≤ 0 || n1.lo ≤ 0 || n2.lo ≤ 0 then false
  else
    let cost := SrIval.mul C (SrIval.add SrIval.one (SrIval.posMax3
      (SrIval.add (SrIval.mul srStep100 ps0) (SrIval.mul v hs0))
      (SrIval.add (SrIval.mul srStep100 ps1) (SrIval.mul v hs1))
      (SrIval.add (SrIval.mul srStep100 ps2) (SrIval.mul v hs2))))
    match srHinge s0 s1 s2 e t0 t1 t2 low ratio off false,
          srHinge s0 s1 s2 e t0 t1 t2 low ratio off true with
    | some (wm0, wm1, wm2), some (wp0, wp1, wp2) =>
      srSeparates B0 B1 B2 n0 n1 n2 prod wm0 wm1 wm2 cost &&
      srSeparates B0 B1 B2 n0 n1 n2 prod wp0 wp1 wp2 cost
    | _, _ => false

def srCheckHorizontal (t0 t1 t2 s0 s1 s2 e u0 u1 u2 B0 B1 B2 C off0 off1 : SrIval) : Bool :=
  let res : Option Bool := do
    let u02 ← SrIval.divInt (SrIval.add u0 u2) 2
    let u14 ← SrIval.divInt u1 4
    let h := SrIval.sub u02 u14
    let g ← SrIval.divInt (SrIval.sub u2 u0) 2
    let a ← SrIval.div g h; let a2 ← SrIval.divInt a 2
    let P0 := SrIval.add (SrIval.ofInt (-1)) a2; let P1 := SrIval.neg a; let P2 := SrIval.add SrIval.one a2
    let g2h ← SrIval.div (SrIval.sq g) h; let R := SrIval.sub u1 g2h
    let (hdir0, hdir1, hdir2) ← srBetaI (SrIval.neg SrIval.half) SrIval.one (SrIval.neg SrIval.half) t0 t1 t2
    let (pdir0, pdir1, pdir2) ← srBetaI P0 P1 P2 t0 t1 t2
    let hs0 ← SrIval.div hdir0 B0; let hs1 ← SrIval.div hdir1 B1; let hs2 ← SrIval.div hdir2 B2
    let ps0 ← SrIval.div pdir0 B0; let ps1 ← SrIval.div pdir1 B1; let ps2 ← SrIval.div pdir2 B2
    let M := SrIval.posMax3 hs0 hs1 hs2
    let r := SrIval.posMax3 (SrIval.neg hs0) (SrIval.neg hs1) (SrIval.neg hs2)
    let A := SrIval.posMax3 ps0 ps1 ps2
    let b := SrIval.posMax3 (SrIval.neg ps0) (SrIval.neg ps1) (SrIval.neg ps2)
    let q := SrIval.add SrIval.one (SrIval.mul srStep100 A)
    let den := SrIval.sub h (SrIval.mul (SrIval.mul C r) M)
    let vl ← SrIval.div (SrIval.mul (SrIval.neg C) (SrIval.add r (SrIval.mul M q))) den
    let vh ← SrIval.div (SrIval.mul C (SrIval.add M (SrIval.mul r q))) den
    let cap := SrIval.mul C (SrIval.add q (SrIval.posMax2 (SrIval.mul (SrIval.neg r) vl) (SrIval.mul M vh)))
    let z2sub ← SrIval.div (SrIval.add (SrIval.mul A C) (SrIval.mul b cap)) srStep100
    let z2 := SrIval.sub R z2sub
    if z2.lo ≤ 0 then return false
    let z ← srSqrtLo z2
    let ell := SrIval.sub (SrIval.minLo2 s0 s2) SrIval.cut
    if (SrIval.sub (SrIval.mulInt 2 ell) s1).lo ≤ 0 then return false
    let s1q ← SrIval.div (SrIval.sq s1) (SrIval.mulInt 4 (SrIval.sq ell))
    let cos ← srSqrtLo (SrIval.sub SrIval.one s1q)
    let low1 ← SrIval.div (SrIval.mul (SrIval.mulInt 2 z) cos) SrIval.piHi
    let low2 ← SrIval.div low1 s1; let low := low2.lower
    let rat1 ← SrIval.div SrIval.piHi (SrIval.mulInt 2 (SrIval.sq cos)); let ratio := rat1.upper
    if low.lo ≤ 0 || low.hi ≥ srTick then return false
    let prod := SrIval.mul (SrIval.mul (SrIval.mul e t0) t1) t2
    let vmid ← SrIval.divInt (SrIval.add vl vh) 2
    let v0 := SrIval.span vl vmid; let v1 := SrIval.span vmid vh
    return srCheckGroup s0 s1 s2 e t0 t1 t2 B0 B1 B2 pdir0 pdir1 pdir2 hdir0 hdir1 hdir2
             ps0 ps1 ps2 hs0 hs1 hs2 C low ratio prod v0 off0 &&
           srCheckGroup s0 s1 s2 e t0 t1 t2 B0 B1 B2 pdir0 pdir1 pdir2 hdir0 hdir1 hdir2
             ps0 ps1 ps2 hs0 hs1 hs2 C low ratio prod v1 off1
  res.getD false

def srCheckContactCellWit (V : Cone) (w : ℕ) : Bool :=
  let B := srUnit8Nat
  let cHi8 : ℤ := (w % B : ℕ); let w := w / B
  let s0l : ℤ := (w % B : ℕ); let w := w / B; let s0h : ℤ := (w % B : ℕ); let w := w / B
  let s1l : ℤ := (w % B : ℕ); let w := w / B; let s1h : ℤ := (w % B : ℕ); let w := w / B
  let s2l : ℤ := (w % B : ℕ); let w := w / B; let s2h : ℤ := (w % B : ℕ); let w := w / B
  let el : ℤ := (w % B : ℕ); let w := w / B; let eh : ℤ := (w % B : ℕ); let w := w / B
  let b0l : ℤ := (w % B : ℕ); let w := w / B; let b0h : ℤ := (w % B : ℕ); let w := w / B
  let b1l : ℤ := (w % B : ℕ); let w := w / B; let b1h : ℤ := (w % B : ℕ); let w := w / B
  let b2l : ℤ := (w % B : ℕ); let w := w / B; let b2h : ℤ := (w % B : ℕ); let w := w / B
  let u0l : ℤ := (w % B : ℕ); let w := w / B; let u0h : ℤ := (w % B : ℕ); let w := w / B
  let u1l : ℤ := (w % B : ℕ); let w := w / B; let u1h : ℤ := (w % B : ℕ); let w := w / B
  let u2l : ℤ := (w % B : ℕ); let w := w / B; let u2h : ℤ := (w % B : ℕ); let w := w / B
  let o0 : ℕ := w % B; let o1 : ℕ := w / B
    let s : ℕ → ℕ := fun k => V 0 k + V 1 k + V 2 k
    -- Degree 3 (base 4, 16 slots!)
    let bDel := delta.bnd s; let bS0 := (S 0).bnd s; let bS1 := (S 1).bnd s
    let bS2 := (S 2).bnd s; let bE2 := e2.bnd s
    let W3 := Nat.log2 (max bDel (max bS0 (max bS1 (max bS2 bE2)))) + 35
    let b3 := srBias16 W3; let h3 := 2 ^ (W3 - 1)
    let xs3 := srKronXsB 4 W3 V
    let (d3, vs0, vs1, vs2, ve2) := srEvalDeg3 (xs3 0) (xs3 1) (xs3 2)
    if !(srCheckRat8 b3 h3 bS0 bDel vs0 d3 s0l s0h &&
         srCheckRat8 b3 h3 bS1 bDel vs1 d3 s1l s1h &&
         srCheckRat8 b3 h3 bS2 bDel vs2 d3 s2l s2h &&
         srCheckRat8 b3 h3 bE2 bDel ve2 d3 el eh) then false
    else
    let s0 := srIval8 s0l s0h; let s1 := srIval8 s1l s1h; let s2 := srIval8 s2l s2h; let e := srIval8 el eh
    if e.lo ≤ 0 || (SrIval.sub s0 e).lo ≤ 0 || (SrIval.sub s1 e).lo ≤ 0 ||
        (SrIval.sub s2 e).lo ≤ 0 then false
    else
    let t0 := SrIval.sub (SrIval.mulInt 2 s0) e
    let t1 := SrIval.sub (SrIval.mulInt 2 s1) e
    let t2 := SrIval.sub (SrIval.mulInt 2 s2) e
    -- Degree 7 (base 8, 64 slots!)
    let bBD := srBDenE.bnd s; let bB0 := srB0E.bnd s; let bB1 := srB1E.bnd s; let bB2 := srB2E.bnd s
    let W7 := Nat.log2 (max bBD (max bB0 (max bB1 bB2))) + 35
    let b7 := srBias64 W7; let h7 := 2 ^ (W7 - 1)
    let xs7 := srKronXsB 8 W7 V
    let (d7, vb0, vb1, vb2) := srEvalDeg7 (xs7 0) (xs7 1) (xs7 2)
    if !(srCheckRat8 b7 h7 bB0 bBD vb0 d7 b0l b0h &&
         srCheckRat8 b7 h7 bB1 bBD vb1 d7 b1l b1h &&
         srCheckRat8 b7 h7 bB2 bBD vb2 d7 b2l b2h) then false
    else
    let B0 := srIval8 b0l b0h; let B1 := srIval8 b1l b1h; let B2 := srIval8 b2l b2h
    if B0.lo ≤ 0 || B1.lo ≤ 0 || B2.lo ≤ 0 then false
    else
    -- Degree 10 (base 11, 121 slots!)
    let bU0N := srU0NE.bnd s; let bU0D := srU0DE.bnd s
    let bU1N := srU1NE.bnd s; let bU1D := srU1DE.bnd s
    let bU2N := srU2NE.bnd s; let bU2D := srU2DE.bnd s
    let W10 := Nat.log2 (max (max bU0N bU0D) (max (max bU1N bU1D) (max bU2N bU2D))) + 35
    let b10 := srBias121 W10; let h10 := 2 ^ (W10 - 1)
    let xs10 := srKronXsB 11 W10 V
    let (vu0n, vu0d, vu1n, vu1d, vu2n, vu2d) := srEvalDeg10 (xs10 0) (xs10 1) (xs10 2)
    if !(srCheckRat8 b10 h10 bU0N bU0D vu0n vu0d u0l u0h &&
         srCheckRat8 b10 h10 bU1N bU1D vu1n vu1d u1l u1h &&
         srCheckRat8 b10 h10 bU2N bU2D vu2n vu2d u2l u2h) then false
    else
    let u0 := srIval8 u0l u0h; let u1 := srIval8 u1l u1h; let u2 := srIval8 u2l u2h
    -- Degree 16 (base 17, 289 slots!)
    let bSl := srSlackE.bnd s; let bMu := srMultE.bnd s
    let W16 := Nat.log2 (max bSl bMu) + 35
    let b16 := srBias289 W16; let h16 := 2 ^ (W16 - 1); let xs16 := srKronXs W16 V
    let (vsl, vmu) := srEvalSlackMult (xs16 0) (xs16 1) (xs16 2)
    if !(srCheckSlack8 b16 h16 bSl bMu vsl vmu cHi8) then false
    else
    let C := srIval8 cHi8 cHi8
    srCheckHorizontal t0 t1 t2 s0 s1 s2 e u0 u1 u2 B0 B1 B2 C (srOffOfNat o0) (srOffOfNat o1)

def srConeSplit01 (C : SrCone) : SrCone :=
  ⟨2 * C.v00, 2 * C.v01, 2 * C.v02, C.v00 + C.v10, C.v01 + C.v11, C.v02 + C.v12, 2 * C.v20, 2 * C.v21, 2 * C.v22⟩
def srConeSplit10 (C : SrCone) : SrCone :=
  ⟨C.v10 + C.v00, C.v11 + C.v01, C.v12 + C.v02, 2 * C.v10, 2 * C.v11, 2 * C.v12, 2 * C.v20, 2 * C.v21, 2 * C.v22⟩
def srConeSplit12 (C : SrCone) : SrCone :=
  ⟨2 * C.v00, 2 * C.v01, 2 * C.v02, 2 * C.v10, 2 * C.v11, 2 * C.v12, C.v10 + C.v20, C.v11 + C.v21, C.v12 + C.v22⟩
def srConeSplit21 (C : SrCone) : SrCone :=
  ⟨2 * C.v00, 2 * C.v01, 2 * C.v02, C.v20 + C.v10, C.v21 + C.v11, C.v22 + C.v12, 2 * C.v20, 2 * C.v21, 2 * C.v22⟩
def srConeSplit20 (C : SrCone) : SrCone :=
  ⟨C.v20 + C.v00, C.v21 + C.v01, C.v22 + C.v02, 2 * C.v10, 2 * C.v11, 2 * C.v12, 2 * C.v20, 2 * C.v21, 2 * C.v22⟩
def srConeSplit02 (C : SrCone) : SrCone :=
  ⟨2 * C.v00, 2 * C.v01, 2 * C.v02, 2 * C.v10, 2 * C.v11, 2 * C.v12, C.v00 + C.v20, C.v01 + C.v21, C.v02 + C.v22⟩

/-- A leaf of the certificate tree: either a plain variance leaf (`none`) or a packed contact witness (`some w`). -/
abbrev SrLeaf := SrCone × Option ℕ

def srCheckLeaf : SrLeaf → Bool
  | (C, none) => srFastPlainOK C.toCone
  | (C, some w) => srCheckContactCellWit C.toCone w

/-- Parse the certificate tree (`0/1/2` split, `3` plain, `≥ 4` contact) into its flat list of leaves. -/
def srCollectLeaves : ℕ → List ℕ → List ℕ → SrCone → Option (List SrLeaf × List ℕ × List ℕ)
  | 0, _, _, _ => none
  | _ + 1, [], _, _ => none
  | fuel + 1, 0 :: rest, ws, C => do
      let (l1, r1, w1) ← srCollectLeaves fuel rest ws (srConeSplit01 C)
      let (l2, r2, w2) ← srCollectLeaves fuel r1 w1 (srConeSplit10 C)
      some (l1 ++ l2, r2, w2)
  | fuel + 1, 1 :: rest, ws, C => do
      let (l1, r1, w1) ← srCollectLeaves fuel rest ws (srConeSplit12 C)
      let (l2, r2, w2) ← srCollectLeaves fuel r1 w1 (srConeSplit21 C)
      some (l1 ++ l2, r2, w2)
  | fuel + 1, 2 :: rest, ws, C => do
      let (l1, r1, w1) ← srCollectLeaves fuel rest ws (srConeSplit20 C)
      let (l2, r2, w2) ← srCollectLeaves fuel r1 w1 (srConeSplit02 C)
      some (l1 ++ l2, r2, w2)
  | _ + 1, 3 :: rest, ws, C => some ([(C, none)], rest, ws)
  | _ + 1, _ :: rest, w :: ws, C => some ([(C, some w)], rest, ws)
  | _ + 1, _, [], _ => none

/-! ## §4. Fast Bias Identities, Base-`B` Kronecker Ratio Soundness, and `fJ ≥ 0` -/

private lemma srSdig_add (W a b : ℕ) :
    Sdig W (fun _ => 2 ^ (W - 1)) (a + b) =
      Sdig W (fun _ => 2 ^ (W - 1)) a + Sdig W (fun _ => 2 ^ (W - 1)) b * 2 ^ (a * W) := by
  unfold Sdig; rw [Finset.sum_range_add, Finset.sum_mul]; congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_assoc, ← pow_add (2 : ℕ) (W * k) (a * W), show W * (a + k) = W * k + a * W by ring]

lemma srBias16_eq (W : ℕ) (hW : 1 ≤ W) : srBias16 W = biasN W 16 := by
  rw [biasN_eq W 16 hW]; unfold srBias16; dsimp only
  set g := Sdig W (fun _ => 2 ^ (W - 1))
  have h1 : 2 ^ (W - 1) = g 1 := by simp [g, Sdig]
  have ha : ∀ a b, g a + g b * 2 ^ (a * W) = g (a + b) := fun a b => (srSdig_add W a b).symm
  rw [h1, show (2 : ℕ) ^ W = 2 ^ (1 * W) by simp, ha, ha, ha, ha]

lemma srBias64_eq (W : ℕ) (hW : 1 ≤ W) : srBias64 W = biasN W 64 := by
  rw [biasN_eq W 64 hW]; unfold srBias64; dsimp only; rw [srBias16_eq W hW, biasN_eq W 16 hW]
  set g := Sdig W (fun _ => 2 ^ (W - 1))
  have ha : ∀ a b, g a + g b * 2 ^ (a * W) = g (a + b) := fun a b => (srSdig_add W a b).symm
  rw [ha, ha]

lemma srBias121_eq (W : ℕ) (hW : 1 ≤ W) : srBias121 W = biasN W 121 := by
  rw [biasN_eq W 121 hW]; unfold srBias121; dsimp only
  set g := Sdig W (fun _ => 2 ^ (W - 1))
  have h1 : 2 ^ (W - 1) = g 1 := by simp [g, Sdig]
  have ha : ∀ a b, g a + g b * 2 ^ (a * W) = g (a + b) := fun a b => (srSdig_add W a b).symm
  rw [h1, show (2 : ℕ) ^ W = 2 ^ (1 * W) by simp, ha, ha, ha, ha, ha, ha, ha, ha, ha, ha]

lemma srBias289_eq (W : ℕ) (hW : 1 ≤ W) : srBias289 W = biasN W 289 := by
  rw [biasN_eq W 289 hW]; unfold srBias289; dsimp only
  set g := Sdig W (fun _ => 2 ^ (W - 1))
  have h1 : 2 ^ (W - 1) = g 1 := by simp [g, Sdig]
  have ha : ∀ a b, g a + g b * 2 ^ (a * W) = g (a + b) := fun a b => (srSdig_add W a b).symm
  rw [h1, show (2 : ℕ) ^ W = 2 ^ (1 * W) by simp, ha, ha, ha, ha, ha, ha, ha, ha, ha, ha]

def srKptB (B W : ℕ) : Fin 3 → ℤ := ![2 ^ (B * W), 2 ^ W, 1]

lemma srLeafCoeffNonnegB (B W d : ℕ) (hW : 1 ≤ W) (hd : d < B) (G : P3)
    (hG : G.IsHomogeneous d) (hl : l1 G < 2 ^ (W - 1))
    (h : ((MvPolynomial.eval (srKptB B W) G + (biasN W (B * B) : ℤ)).toNat &&& biasN W (B * B)) =
      biasN W (B * B)) : ∀ α, 0 ≤ G.coeff α := by
  classical
  let alphaB : ℕ → Fin 3 →₀ ℕ := fun f =>
    Finsupp.single 0 (f / B) + Finsupp.single 1 (f % B) + Finsupp.single 2 (d - f / B - f % B)
  let gcB : ℕ → ℤ := fun f => if f / B + f % B ≤ d then G.coeff (alphaB f) else 0
  have hdeg : ∀ α ∈ G.support, α 0 + α 1 + α 2 = d := fun α hα => by
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_three] using
      hG (MvPolynomial.mem_support_iff.mp hα)
  have heqA : ∀ {α : Fin 3 →₀ ℕ}, α 0 + α 1 + α 2 = d → α = alphaB (B * α 0 + α 1) := by
    intro α hα; have h1 : α 1 < B := by omega
    have e0 : (B * α 0 + α 1) / B = α 0 := by rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt h1, add_zero]
    have e1 : (B * α 0 + α 1) % B = α 1 := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt h1]
    ext i; fin_cases i <;> simp [alphaB, e0, e1]; omega
  have heval : MvPolynomial.eval (srKptB B W) G = ∑ f ∈ Finset.range (B * B), gcB f * 2 ^ (W * f) := by
    rw [MvPolynomial.eval_eq']
    have hprod : ∀ α ∈ G.support, ∏ i, srKptB B W i ^ α i = (2 : ℤ) ^ (W * (B * α 0 + α 1)) := fun α _ => by
      simp [Fin.prod_univ_three, srKptB, ← pow_mul, ← pow_add]; ring
    rw [Finset.sum_congr rfl (fun α hα => by rw [hprod α hα])]
    have hmaps : ∀ α ∈ G.support, B * α 0 + α 1 ∈ Finset.range (B * B) := fun α hα => by
      have := hdeg α hα; simp only [Finset.mem_range]; nlinarith
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun f _ => ?_
    have key : ∀ α ∈ G.support, B * α 0 + α 1 = f → α = alphaB f ∧ f / B + f % B ≤ d := by
      intro α hα hφ; have h := hdeg α hα; subst hφ; have h1 : α 1 < B := by omega
      have e0 : (B * α 0 + α 1) / B = α 0 := by rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt h1, add_zero]
      have e1 : (B * α 0 + α 1) % B = α 1 := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt h1]
      exact ⟨heqA h, by omega⟩
    by_cases hc : f / B + f % B ≤ d
    · have hφ : B * (alphaB f) 0 + (alphaB f) 1 = f := by simp [alphaB]; exact Nat.div_add_mod f B
      rw [Finset.sum_eq_single (alphaB f)]
      · simp [gcB, hc, hφ]
      · intro b hb hne; exact absurd (key b (Finset.mem_filter.mp hb).1 (Finset.mem_filter.mp hb).2).1 hne
      · intro hn; by_cases h0 : G.coeff (alphaB f) = 0
        · simp [h0]
        · exact absurd (Finset.mem_filter.mpr ⟨MvPolynomial.mem_support_iff.mpr h0, hφ⟩) hn
    · have : (G.support.filter fun α : Fin 3 →₀ ℕ => B * α 0 + α 1 = f) = ∅ := by
        ext α; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        intro h1 h2; exact absurd (key α h1 h2).2 hc
      rw [this]; simp [gcB, hc]
  have hlt : ∀ f, |gcB f| < 2 ^ (W - 1) := fun f => by
    have hle : (gcB f).natAbs ≤ l1 G := by
      dsimp only [gcB]; split_ifs
      · by_cases h0 : G.coeff (alphaB f) = 0
        · simp [h0]
        · exact Finset.single_le_sum (f := fun m => (G.coeff m).natAbs) (fun _ _ => Nat.zero_le _)
            (MvPolynomial.mem_support_iff.mpr h0)
      · simp
    rw [Int.abs_eq_natAbs]; exact_mod_cast lt_of_le_of_lt hle hl
  let y : ℕ → ℕ := fun f => (gcB f + 2 ^ (W - 1)).toNat
  have hy : ∀ f, (y f : ℤ) = gcB f + 2 ^ (W - 1) := fun f =>
    Int.toNat_of_nonneg (by linarith [(abs_lt.mp (hlt f)).1])
  have hyW : ∀ f, y f < 2 ^ W := fun f => by
    have h2 : (2 : ℤ) ^ W = 2 * 2 ^ (W - 1) := by rw [← pow_succ']; congr 1; omega
    exact_mod_cast (show (y f : ℤ) < 2 ^ W by rw [hy, h2]; linarith [(abs_lt.mp (hlt f)).2])
  have hsum : MvPolynomial.eval (srKptB B W) G + (biasN W (B * B) : ℤ) = (Sdig W y (B * B) : ℤ) := by
    rw [heval, biasN_eq W (B * B) hW]; unfold Sdig; push_cast
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun f _ => ?_; rw [hy]; ring
  have hY : (MvPolynomial.eval (srKptB B W) G + (biasN W (B * B) : ℤ)).toNat = Sdig W y (B * B) := by
    rw [hsum]; exact Int.toNat_natCast _
  have hd2 := digits_top W (B * B) hW y hyW _ rfl (by rwa [← hY])
  intro α; by_cases hα : G.coeff α = 0; · simp [hα]
  have hαd := hdeg α (MvPolynomial.mem_support_iff.mpr hα)
  have hf : B * α 0 + α 1 < B * B := by nlinarith
  have h3 : (2 : ℤ) ^ (W - 1) ≤ y (B * α 0 + α 1) := by exact_mod_cast hd2 _ hf
  have h4 : 0 ≤ gcB (B * α 0 + α 1) := by rw [hy] at h3; linarith
  have h1 : α 1 < B := by omega
  have e0 : (B * α 0 + α 1) / B = α 0 := by rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt h1, add_zero]
  have e1 : (B * α 0 + α 1) % B = α 1 := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt h1]
  have hc : (B * α 0 + α 1) / B + (B * α 0 + α 1) % B ≤ d := by omega
  have h5 : gcB (B * α 0 + α 1) = G.coeff (alphaB (B * α 0 + α 1)) := by
    dsimp only [gcB]; exact ite_eq_left_iff.mpr (fun h' => absurd hc h')
  rw [h5, ← heqA hαd] at h4; exact h4

lemma srEvalB_nonneg (B W d : ℕ) (hW : 1 ≤ W) (hd : d < B) (V : Cone) (e : E)
    (hdeg : e.hdeg = some d) (hl : l1 (e.eval (sig V)) < 2 ^ (W - 1))
    (hbit : ((e.evalZ (srKronXsB B W V) + (biasN W (B * B) : ℤ)).toNat &&& biasN W (B * B)) =
      biasN W (B * B))
    (u : ℕ → ℝ) (hu : ∀ k, 0 ≤ u k) : 0 ≤ e.eval (zr u V) := by
  have hkron : MvPolynomial.eval (srKptB B W) (e.eval (sig V)) = e.evalZ (srKronXsB B W V) := by
    rw [eval_ringHom (MvPolynomial.eval (srKptB B W)) (sig V) e, E.eval_int]
    congr 1; funext k; rcases k with _ | _ | _ | k <;> simp [sig, srKptB, srKronXsB]
  have hcoeff := srLeafCoeffNonnegB B W d hW hd _ (eval_homog (sig V) (sig_homog V) e d hdeg) hl (by rwa [hkron])
  have hsig : ∀ k, (MvPolynomial.aeval (fun j : Fin 3 => u j)) (sig V k) = zr u V k := fun k => by
    simp [sig, zr]; ring
  have hmap := eval_ringHom (MvPolynomial.aeval (fun j : Fin 3 => u j)).toRingHom (sig V) e
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hsig] at hmap
  rw [← hmap]; exact nonneg_eval _ hcoeff (fun j : Fin 3 => u j) (fun j => hu j)

private lemma srLinComb_l1 (V : Cone) (a b : ℤ) (e1 e2 : E) :
    l1 ((a : P3) * e1.eval (sig V) + (b : P3) * e2.eval (sig V)) ≤
      a.natAbs * e1.bnd (fun k => V 0 k + V 1 k + V 2 k) +
      b.natAbs * e2.bnd (fun k => V 0 k + V 1 k + V 2 k) := by
  have h1 := Nat.mul_le_mul (l1_intCast_le a) (eval_l1_le (sig V) (fun k => V 0 k + V 1 k + V 2 k) (l1_sig_le V) e1)
  have h2 := Nat.mul_le_mul (l1_intCast_le b) (eval_l1_le (sig V) (fun k => V 0 k + V 1 k + V 2 k) (l1_sig_le V) e2)
  have h3 := l1_add_le ((a : P3) * e1.eval (sig V)) ((b : P3) * e2.eval (sig V))
  have h4 := l1_mul_le (a : P3) (e1.eval (sig V))
  have h5 := l1_mul_le (b : P3) (e2.eval (sig V))
  omega

lemma srCheckRat8_sound (B W d : ℕ) (hW : 1 ≤ W) (hd : d < B) (V : Cone) (num den : E)
    (hN : num.hdeg = some d) (hD : den.hdeg = some d) (lo8 hi8 : ℤ)
    (hchk : srCheckRat8 (biasN W (B * B)) (2 ^ (W - 1))
      (num.bnd (fun k => V 0 k + V 1 k + V 2 k)) (den.bnd (fun k => V 0 k + V 1 k + V 2 k))
      (num.evalZ (srKronXsB B W V)) (den.evalZ (srKronXsB B W V)) lo8 hi8 = true)
    (u : ℕ → ℝ) (hu : ∀ k, 0 ≤ u k) (hden : 0 < den.eval (zr u V)) :
    (srIval8 lo8 hi8).mem (num.eval (zr u V) / den.eval (zr u V)) := by
  simp only [srCheckRat8, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hchk
  obtain ⟨⟨⟨hl1, hl2⟩, hlo⟩, hhi⟩ := hchk
  let eLo := E.add (E.mul (E.const srUnit8) num) (E.mul (E.const (-lo8)) den)
  let eHi := E.add (E.mul (E.const hi8) den) (E.mul (E.const (-srUnit8)) num)
  have h1 : 0 ≤ eLo.eval (zr u V) := srEvalB_nonneg B W d hW hd V eLo (by simp [eLo, E.hdeg, hN, hD])
    (lt_of_le_of_lt (by simpa [eLo, E.eval, srUnit8, srUnit8Nat] using srLinComb_l1 V srUnit8 (-lo8) num den) hl1)
    (by simpa [eLo, E.evalZ, sub_eq_add_neg] using hlo) u hu
  have h2 : 0 ≤ eHi.eval (zr u V) := srEvalB_nonneg B W d hW hd V eHi (by simp [eHi, E.hdeg, hN, hD])
    (lt_of_le_of_lt (by simpa [eHi, E.eval, srUnit8, srUnit8Nat, add_comm] using srLinComb_l1 V hi8 (-srUnit8) den num) hl2)
    (by simpa [eHi, E.evalZ, sub_eq_add_neg] using hhi) u hu
  simp only [eLo, eHi, E.eval, SrIval.mem, srIval8, srScale6, srTick, srUnit8] at h1 h2 ⊢
  push_cast at h1 h2 ⊢
  exact ⟨by rw [div_mul_eq_mul_div, le_div_iff₀ hden]; linarith,
         by rw [div_mul_eq_mul_div, div_le_iff₀ hden]; linarith⟩

lemma srCheckSlack8_sound (W : ℕ) (hW : 1 ≤ W) (V : Cone) (cHi8 : ℤ)
    (hchk : srCheckSlack8 (biasN W 289) (2 ^ (W - 1))
      (srSlackE.bnd (fun k => V 0 k + V 1 k + V 2 k)) (srMultE.bnd (fun k => V 0 k + V 1 k + V 2 k))
      (srSlackE.evalZ (srKronXsB 17 W V)) (srMultE.evalZ (srKronXsB 17 W V)) cHi8 = true)
    (u : ℕ → ℝ) (hu : ∀ k, 0 ≤ u k) (hmu : 0 < srMultE.eval (zr u V)) :
    -srSlackE.eval (zr u V) / srMultE.eval (zr u V) ≤ (srIval8 cHi8 cHi8).loVal := by
  simp only [srCheckSlack8, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hchk
  obtain ⟨hl, hbit⟩ := hchk
  let eC := E.add (E.mul (E.const srUnit8) srSlackE) (E.mul (E.const cHi8) srMultE)
  have hdS : srSlackE.hdeg = some 16 := hdeg_massFanE _ _ _ _
  have hdM : srMultE.hdeg = some 16 := by
    simp [srMultE, srMsumE, srM0E, srM1E, srM2E, srFactorE, r3, Rr, Ck.sq, delta, Zs, z, E.hdeg]
  have h1 : 0 ≤ eC.eval (zr u V) := srEvalB_nonneg 17 W 16 hW (by decide) V eC
    (by simp [eC, E.hdeg, hdS, hdM])
    (lt_of_le_of_lt (by simpa [eC, E.eval, srUnit8, srUnit8Nat] using srLinComb_l1 V srUnit8 cHi8 srSlackE srMultE) hl)
    hbit u hu
  simp only [eC, E.eval, SrIval.loVal, srIval8, srScale6, srTick, srUnit8] at h1 ⊢
  push_cast at h1 ⊢; rw [div_le_iff₀ hmu]; linarith

lemma srEvalDeg3_eq (xs : ℕ → ℤ) :
    srEvalDeg3 (xs 0) (xs 1) (xs 2) =
      (delta.evalZ xs, (S 0).evalZ xs, (S 1).evalZ xs, (S 2).evalZ xs, e2.evalZ xs) := by
  dsimp only [srEvalDeg3]
  simp only [delta, S, e2, Zs, z, E.evalZ, Prod.mk.injEq]
  exact ⟨by ring, by ring, by ring, by ring, trivial⟩

lemma srEvalDeg7_eq (xs : ℕ → ℤ) :
    srEvalDeg7 (xs 0) (xs 1) (xs 2) =
      (srBDenE.evalZ xs, srB0E.evalZ xs, srB1E.evalZ xs, srB2E.evalZ xs) := by
  simp only [srEvalDeg7, srBDenE, srB0E, srB1E, srB2E, srU12E, srU20E, srU01E, srMsumE,
    srM0E, srM1E, srM2E, r3, rI, Rr, delta, Zs, z, E.evalZ, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

lemma srEvalDeg10_eq (xs : ℕ → ℤ) :
    srEvalDeg10 (xs 0) (xs 1) (xs 2) =
      (srU0NE.evalZ xs, srU0DE.evalZ xs, srU1NE.evalZ xs, srU1DE.evalZ xs, srU2NE.evalZ xs, srU2DE.evalZ xs) := by
  simp only [srEvalDeg10, srU0NE, srU0DE, srU1NE, srU1DE, srU2NE, srU2DE, srU12E, srU20E, srU01E,
    rI, Rr, Ck.sq, delta, S, Zs, z, E.evalZ, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

lemma srEvalSlackMult_eq (xs : ℕ → ℤ) :
    srEvalSlackMult (xs 0) (xs 1) (xs 2) = (srSlackE.evalZ xs, srMultE.evalZ xs) := by
  have hd : (xs 1 + xs 2) * (xs 2 + xs 0) * (xs 0 + xs 1) = delta.evalZ xs := by simp only [delta, Zs, z, E.evalZ]; ring
  have hs0 : (xs 0 + xs 1 + xs 2) * xs 0 * (xs 1 + xs 2) = (S 0).evalZ xs := by simp only [S, Zs, z, E.evalZ]; ring
  have hs1 : (xs 0 + xs 1 + xs 2) * xs 1 * (xs 2 + xs 0) = (S 1).evalZ xs := by simp only [S, Zs, z, E.evalZ]; ring
  have hs2 : (xs 0 + xs 1 + xs 2) * xs 2 * (xs 0 + xs 1) = (S 2).evalZ xs := by simp only [S, Zs, z, E.evalZ]; ring
  have he : 2 * xs 0 * xs 1 * xs 2 = e2.evalZ xs := by simp only [e2, z, E.evalZ]
  have hu0 : (xs 0 + xs 1 + xs 2) * (xs 1 + xs 2) - xs 1 * xs 2 = (rI 0).evalZ xs := by simp only [rI, Rr, Zs, z, E.evalZ]; ring
  have hu1 : (xs 0 + xs 1 + xs 2) * (xs 2 + xs 0) - xs 2 * xs 0 = (rI 1).evalZ xs := by simp only [rI, Rr, Zs, z, E.evalZ]; ring
  have hu2 : (xs 0 + xs 1 + xs 2) * (xs 0 + xs 1) - xs 0 * xs 1 = (rI 2).evalZ xs := by simp only [rI, Rr, Zs, z, E.evalZ]; ring
  have hr3 : r3.evalZ xs = (rI 0).evalZ xs * (rI 1).evalZ xs * (rI 2).evalZ xs := by simp only [r3, rI, E.evalZ]
  dsimp only [srEvalSlackMult]
  rw [hd, hs0, hs1, hs2, he, hu0, hu1, hu2]
  simp only [srSlackE, srMultE, massFanE, jE, pairE, diagE, srFactorE,
    srMsumE, srM0E, srM1E, srM2E, Ck.sq, T, E.evalZ, hr3, z, Prod.mk.injEq]
  exact ⟨by ring, by first | trivial | ring⟩

theorem srFastPlainOK_sound (V : Cone) (h : srFastPlainOK V = true)
    (u : ℕ → ℝ) (hu : ∀ k, 0 ≤ u k) : 0 ≤ srSlackE.eval (zr u V) := by
  unfold srFastPlainOK at h; simp only [beq_iff_eq] at h
  set bd := srSlackE.bnd (fun k => V 0 k + V 1 k + V 2 k); set W := Nat.log2 bd + 2
  have hW : 1 ≤ W := by omega
  have hl : l1 (srSlackE.eval (sig V)) < 2 ^ (W - 1) := by
    have h1 := eval_l1_le (sig V) (fun k => V 0 k + V 1 k + V 2 k) (l1_sig_le V) srSlackE
    have h2 : bd < 2 ^ (Nat.log2 bd + 1) := Nat.lt_log2_self
    rw [show W - 1 = Nat.log2 bd + 1 by omega]; exact lt_of_le_of_lt h1 h2
  rw [srBias289_eq W hW, srEvalSlackMult_eq] at h
  exact srEvalB_nonneg 17 W 16 hW (by decide) V srSlackE (hdeg_massFanE _ _ _ _) hl h u hu

theorem srPrimPar_matches : srPrimPar.Matches srPrimaryAxes (2 * srPC) := by
  obtain ⟨hl, hw, hr, hm, hd, hp⟩ := srPrimaryAxes_eq
  refine { c := rfl, price := ?_, w := ?_, l := ?_, p := ?_, q := ?_, t := ?_ } <;>
    simp only [srPrimPar, IncAxes.p, IncAxes.q, IncAxes.t, hl, hw, hr, hm, hd, hp, srPC] <;>
    push_cast <;> ring

/-- Initial square-root sign (`fJ ≥ 0`) on the entire open simplex for `srPrimaryAxes`. -/
theorem srPrimary_fJ_nonneg (z0 z1 z2 : ℝ) (h0 : 0 < z0) (h1 : 0 < z1) (h2 : 0 < z2) :
    0 ≤ fJ z0 z1 z2 srPrimaryAxes := by
  let u : ℕ → ℝ := fun k => match k with | 0 => z0 | 1 => z1 | 2 => z2 | _ => 0
  have hu : ∀ j : Fin 3, 0 ≤ u j := fun j => by fin_cases j <;> simp [u, h0.le, h1.le, h2.le]
  have hcoeff := leafOK16_coeff_nonneg srJ2E srIdSrCone.toCone srPrimary_j2_ok
  have hsig : ∀ k, (MvPolynomial.aeval (fun j : Fin 3 => u j)) (sig srIdSrCone.toCone k) =
      zr u srIdSrCone.toCone k := fun k => by simp [sig, zr]; ring
  have hmap := eval_ringHom (MvPolynomial.aeval (fun j : Fin 3 => u j)).toRingHom
    (sig srIdSrCone.toCone) srJ2E
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hsig] at hmap
  have hnn : 0 ≤ srJ2E.eval (zr u srIdSrCone.toCone) := by
    rw [← hmap]; exact nonneg_eval _ hcoeff (fun j : Fin 3 => u j) hu
  have hzr : zr u srIdSrCone.toCone 0 = z0 ∧ zr u srIdSrCone.toCone 1 = z1 ∧
      zr u srIdSrCone.toCone 2 = z2 := by simp [zr, srIdSrCone, SrCone.toCone, u]
  rw [srJ2E, jE_real srPrimPar_matches, hzr.1, hzr.2.1, hzr.2.2] at hnn
  exact (mul_nonneg_iff_of_pos_left (by norm_num [srPC] : (0 : ℝ) < (2 * srPC : ℤ))).mp hnn

end Modular
end APSPResearch

end
end

section

@[expose] public section


/-!
# Contact-Geometry Cell Soundness & Tree Cover (ModSrContactSound)

Connects the computable contact-geometry cell checker in `ModSrContactCheck` directly to the
real-number hypotheses of `ModSrContactGeom`, `ModSrContactCorner`, and `ModSrContactGeom2`:
- `SrHingeOK`: exact real-number hinge/corner/clipping obligations (`sr_hinge_axis`,
  `sr_hinge_mixed`, `sr_hinge_clipped`, `sr_corner_plus`, `sr_corner_minus`).
- `SrFarkasOK`: exact real-number Farkas separation obligations (`sr_farkas_contradiction`,
  `sr_contact_cell_contradiction`).
- `SrContactCellOK`: full real-number contact-geometry cell certificate at `(z0, z1, z2)`.
- `srCheckContactCellWit_sound`, `srCollectLeaves_cover`, and `srCheckLeaf_sound`.
-/

namespace APSPResearch
namespace Modular

open SrIval Ck SrPriceFan

/-! ## §1. Real-Number Contact-Geometry Obligations -/

/-- Exact real-number hinge/corner/clipping obligations of `ModSrContactCorner` (`sr_hinge_axis`,
`sr_hinge_mixed`, `sr_hinge_clipped`, `sr_corner_plus`, `sr_corner_minus`). -/
def SrHingeOK (s t : Fin 3 → ℝ) (e a_ Uhi off : ℝ) (plus : Bool) (W : Fin 3 → ℝ) : Prop :=
  let D := if plus then off else off / Uhi
  let T := s 0 - s 2 + D
  let b := D / s 1
  let p := (T - b * e) / (1 - b); let pc := (e - T) / (1 - b)
  let q := (T + e) / 2; let qc := (e - T) / 2
  0 < D ∧ D < s 1 ∧ b * e < T ∧ T < e ∧ (∀ i, W i < 1) ∧
  e * t 0 ≤ (1 - W 0) * ((245 : ℝ) / 1000) * (2 * s 0 - (245 : ℝ) / 1000) ∧
  e * t 2 ≤ (1 - W 2) * ((245 : ℝ) / 1000) * (2 * s 2 - (245 : ℝ) / 1000) ∧
  (if plus then
    let r0 := a_ * (e - T) / (1 - a_)
    0 ≤ r0 ∧ e + r0 ≤ s 0 ∧
    W 0 ≤ (r0 * (t 0 - e - r0) / (e * t 0)) / (1 + r0 * (t 0 - e - r0) / (e * t 0)) ∧
    W 1 ≤ 0 ∧ W 1 ≤ p * (1 / t 0 + 1 / t 1 - W 0 * (1 / pc + 1 / t 0)) / (1 + p / t 1) ∧
    W 2 ≤ 0 ∧ W 2 ≤ q * (1 / t 0 + 1 / t 2 - W 0 * (1 / qc + 1 / t 0)) / (1 + q / t 2)
  else
    let r1 := a_ * (T - b * e) / (1 + a_ * b); let r2 := a_ * (e + T) / (1 - a_)
    W 0 = 0 ∧
    0 ≤ r1 ∧ e + r1 ≤ s 1 ∧
    W 1 ≤ (r1 * (t 1 - e - r1) / (e * t 1)) / (1 + r1 * (t 1 - e - r1) / (e * t 1)) ∧
    W 1 ≤ p * (1 / t 0 + 1 / t 1 - W 0 * (1 / pc + 1 / t 0)) / (1 + p / t 1) ∧
    0 ≤ r2 ∧ e + r2 ≤ s 2 ∧
    W 2 ≤ (r2 * (t 2 - e - r2) / (e * t 2)) / (1 + r2 * (t 2 - e - r2) / (e * t 2)) ∧
    W 2 ≤ q * (1 / t 0 + 1 / t 2 - W 0 * (1 / qc + 1 / t 0)) / (1 + q / t 2))

/-- Exact real-number Farkas separation obligations of `sr_farkas_contradiction` and
`sr_contact_cell_contradiction`. -/
def SrFarkasOK (t B N : Fin 3 → ℝ) (e : ℝ) (W : Fin 3 → ℝ) (C' : ℝ) (d : Fin 3 → ℝ) : Prop :=
  let G := e * t 0 * t 1 * t 2
  let b : Fin 3 → ℝ := fun k => match k with
    | 0 => G * (W 1 * N 2 + W 2 * N 1)
    | 1 => G * (W 2 * N 0 + W 0 * N 2)
    | 2 => G * (W 0 * N 1 + W 1 * N 0)
  let M : Fin 3 → Fin 3 → ℝ := fun k a => match k, a with
    | 0, 0 => max (2 - W 1 - W 2) (((W 1 - W 0) * N 2 + (W 2 - W 0) * N 1) / N 0)
    | 0, 1 => W 2 - W 1 | 0, 2 => W 1 - W 2
    | 1, 0 => W 2 - W 0
    | 1, 1 => max (2 - W 2 - W 0) (((W 2 - W 1) * N 0 + (W 0 - W 1) * N 2) / N 1)
    | 1, 2 => W 0 - W 2
    | 2, 0 => W 1 - W 0 | 2, 1 => W 0 - W 1
    | 2, 2 => max (2 - W 0 - W 1) (((W 0 - W 2) * N 1 + (W 1 - W 2) * N 0) / N 2)
  (∀ k, 0 ≤ d k) ∧ 0 < ∑ k, d k * b k ∧ ∀ a, C' * (∑ k, d k * M k a) < (∑ k, d k * b k) * B a

/-- Full real-number contact-geometry cell certificate at `(z0, z1, z2)`, directly discharging the
real-number hypotheses of `ModSrContactGeom`, `ModSrContactCorner`, and `ModSrContactGeom2`. -/
def SrContactCellOK (z0 z1 z2 : ℝ) : Prop :=
  let σ : ℕ → ℝ := fun k => match k with | 0 => z0 | 1 => z1 | 2 => z2 | _ => 0
  let s : Fin 3 → ℝ := fun a => (S a).eval σ / delta.eval σ
  let e : ℝ := e2.eval σ / delta.eval σ
  let t : Fin 3 → ℝ := fun a => 2 * s a - e
  let B : Fin 3 → ℝ := ![srB0E.eval σ / srBDenE.eval σ, srB1E.eval σ / srBDenE.eval σ, srB2E.eval σ / srBDenE.eval σ]
  let u : Fin 3 → ℝ := ![srU0NE.eval σ / srU0DE.eval σ, srU1NE.eval σ / srU1DE.eval σ, srU2NE.eval σ / srU2DE.eval σ]
  let h := (u 0 + u 2) / 2 - u 1 / 4; let g := (u 2 - u 0) / 2; let a := g / h
  let P : Fin 3 → ℝ := ![-1 + a / 2, -a, 1 + a / 2]; let R := u 1 - g ^ 2 / h
  let hdir := srBeta t ![-1 / 2, 1, -1 / 2]; let pdir := srBeta t P
  let hs : Fin 3 → ℝ := fun i => hdir i / B i; let ps : Fin 3 → ℝ := fun i => pdir i / B i
  0 < e ∧ (∀ i, e < s i) ∧ (∀ i, 0 < B i) ∧
  ∃ C_hi M r A b vl vh z_lo cos_lo a_ Uhi : ℝ,
    0 ≤ C_hi ∧ -srSlackE.eval σ / srMultE.eval σ ≤ C_hi ∧
    0 ≤ M ∧ (∀ i, hs i ≤ M) ∧ 0 ≤ r ∧ (∀ i, -hs i ≤ r) ∧
    0 ≤ A ∧ (∀ i, ps i ≤ A) ∧ 0 ≤ b ∧ (∀ i, -ps i ≤ b) ∧
    let q := 1 + (1 / 10 : ℝ) * A; let den := h - C_hi * r * M
    let cap := C_hi * (q + max 0 (max (-r * vl) (M * vh)))
    0 < den ∧ vl = -C_hi * (r + M * q) / den ∧ vh = C_hi * (M + r * q) / den ∧
    0 < z_lo ∧ z_lo ^ 2 ≤ R - (A * C_hi + b * cap) / (1 / 10 : ℝ) ∧
    let ell := min (s 0) (s 2) - 245 / 1000
    s 1 < 2 * ell ∧ 0 < cos_lo ∧ cos_lo ^ 2 ≤ 1 - s 1 ^ 2 / (4 * ell ^ 2) ∧
    0 < a_ ∧ a_ < 1 ∧ a_ ≤ 2 * z_lo * cos_lo / (Real.pi * s 1) ∧
    Real.pi / (2 * cos_lo ^ 2) ≤ Uhi ∧
    ∀ v ∈ Set.Icc vl vh, ∃ off : ℝ,
      let N : Fin 3 → ℝ := fun i => B i + (1 / 10 : ℝ) * pdir i + v * hdir i
      let C' := C_hi * (1 + max 0 (max ((1 / 10 : ℝ) * ps 0 + v * hs 0)
        (max ((1 / 10 : ℝ) * ps 1 + v * hs 1) ((1 / 10 : ℝ) * ps 2 + v * hs 2))))
      (∀ i, 0 < N i) ∧
      ∀ plus : Bool, ∃ W d : Fin 3 → ℝ,
        SrHingeOK s t e a_ Uhi off plus W ∧ SrFarkasOK t B N e W C' d

/-! ## §2. Soundness of Interval Subroutines -/

private lemma srSqrtLo_sound {I K : SrIval} {x : ℝ} (hx : I.mem x) (h : srSqrtLo I = some K) :
    K.mem K.loVal ∧ 0 ≤ K.loVal ∧ K.loVal ^ 2 ≤ x := by
  unfold srSqrtLo at h
  by_cases h0 : 0 ≤ I.lo
  · simp only [h0, ↓reduceIte, Option.some.injEq] at h; subst h
    refine ⟨by simp [SrIval.mem, SrIval.loVal, srTick_real_pos.ne'],
      div_nonneg (by positivity) srTick_real_pos.le, ?_⟩
    have h1 : ((Nat.sqrt (I.lo.toNat * srTickNat) : ℤ) : ℝ) ^ 2 ≤ (I.lo : ℝ) * srTick := by
      have hsq : (Nat.sqrt (I.lo.toNat * srTickNat) : ℝ) ^ 2 ≤ (I.lo.toNat * srTickNat : ℕ) := by
        rw [_root_.sq]; exact_mod_cast Nat.sqrt_le (I.lo.toNat * srTickNat)
      have h2 : (I.lo.toNat : ℝ) = (I.lo : ℝ) := by exact_mod_cast Int.toNat_of_nonneg h0
      have h3 : (srTickNat : ℝ) = (srTick : ℝ) := by norm_num [srTickNat, srTick]
      push_cast at hsq ⊢; rw [h2, h3] at hsq; exact hsq
    simp only [SrIval.loVal]; rw [div_pow, div_le_iff₀ (sq_pos_of_pos srTick_real_pos)]
    have h4 : (I.lo : ℝ) ≤ x * (srTick : ℝ) := hx.1
    nlinarith [srTick_real_pos]
  · simp [h0] at h

private lemma optBind_some {α β : Type*} {o : Option α} {f : α → Option β} {y : β}
    (h : o.bind f = some y) : ∃ x, o = some x ∧ f x = some y :=
  Option.bind_eq_some_iff.mp h

private lemma srBetaI_sound {x0I x1I x2I t0I t1I t2I b0I b1I b2I : SrIval} {x t : Fin 3 → ℝ}
    (hx0 : x0I.mem (x 0)) (hx1 : x1I.mem (x 1)) (hx2 : x2I.mem (x 2))
    (ht0 : t0I.mem (t 0)) (ht1 : t1I.mem (t 1)) (ht2 : t2I.mem (t 2))
    (h : srBetaI x0I x1I x2I t0I t1I t2I = some (b0I, b1I, b2I)) :
    b0I.mem (srBeta t x 0) ∧ b1I.mem (srBeta t x 1) ∧ b2I.mem (srBeta t x 2) := by
  unfold srBetaI at h
  obtain ⟨r0, hr0, h⟩ := optBind_some h; obtain ⟨r1, hr1, h⟩ := optBind_some h
  obtain ⟨r2, hr2, h⟩ := optBind_some h; obtain ⟨b0, hb0, h⟩ := optBind_some h
  obtain ⟨b1, hb1, h⟩ := optBind_some h; obtain ⟨b2, hb2, h⟩ := optBind_some h
  simp only [pure, Option.some.injEq, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩
  have m0 := (SrIval.mem_div hx0 ht0 hr0).2; have m1 := (SrIval.mem_div hx1 ht1 hr1).2
  have m2 := (SrIval.mem_div hx2 ht2 hr2).2
  have e0 : srBeta t x 0 = (x 1 / t 1 + x 2 / t 2 - x 0 / t 0) / 2 := by simp [srBeta]; ring
  have e1 : srBeta t x 1 = (x 2 / t 2 + x 0 / t 0 - x 1 / t 1) / 2 := by simp [srBeta]; ring
  have e2 : srBeta t x 2 = (x 0 / t 0 + x 1 / t 1 - x 2 / t 2) / 2 := by simp [srBeta]; ring
  exact ⟨e0 ▸ (SrIval.mem_divInt (SrIval.mem_sub (SrIval.mem_add m1 m2) m0) hb0).2,
         e1 ▸ (SrIval.mem_divInt (SrIval.mem_sub (SrIval.mem_add m2 m0) m1) hb1).2,
         e2 ▸ (SrIval.mem_divInt (SrIval.mem_sub (SrIval.mem_add m0 m1) m2) hb2).2⟩

private lemma srHingeAxis_sound {siI eI tiI rI wI : SrIval} {si e ti r : ℝ}
    (hs : siI.mem si) (he : eI.mem e) (ht : tiI.mem ti) (hr : rI.mem r)
    (h : srHingeAxis siI eI tiI rI = some wI) :
    wI.mem wI.loVal ∧ 0 ≤ r ∧ e + r ≤ si ∧
    wI.loVal ≤ (r * (ti - e - r) / (e * ti)) / (1 + r * (ti - e - r) / (e * ti)) := by
  unfold srHingeAxis at h
  by_cases hbad : (decide (rI.lo < 0) || decide (((siI.sub eI).sub rI).lo < 0)) = true
  · simp [hbad] at h
  · simp only [hbad, Bool.false_eq_true, ↓reduceIte] at h
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_lt] at hbad
    obtain ⟨u, hu, h⟩ := optBind_some h; obtain ⟨q, hq, h⟩ := optBind_some h
    simp only [pure, Option.some.injEq] at h; subst h
    have mu := (SrIval.mem_div (SrIval.mem_mul hr (SrIval.mem_sub (SrIval.mem_sub ht he) hr)) (SrIval.mem_mul he ht) hu).2
    have mq := (SrIval.mem_div mu (SrIval.mem_add SrIval.mem_one mu) hq).2
    exact ⟨SrIval.mem_lower, SrIval.nonneg_of_lo_nonneg hr hbad.1,
      by linarith [SrIval.nonneg_of_lo_nonneg (SrIval.mem_sub (SrIval.mem_sub hs he) hr) hbad.2],
      by simpa [SrIval.lower, SrIval.loVal] using SrIval.mem_loVal_le mq⟩

private lemma srHingeMixed_sound {t0I tiI vI vcI fI wI : SrIval} {t0 ti v vc f : ℝ}
    (ht0 : t0I.mem t0) (hti : tiI.mem ti) (hv : vI.mem v) (hvc : vcI.mem vc) (hf : fI.mem f)
    (h : srHingeMixed t0I tiI vI vcI fI = some wI) :
    wI.mem wI.loVal ∧ wI.loVal ≤ v * (1 / t0 + 1 / ti - f * (1 / vc + 1 / t0)) / (1 + v / ti) := by
  unfold srHingeMixed at h
  obtain ⟨it0, h1, h⟩ := optBind_some h; obtain ⟨iti, h2, h⟩ := optBind_some h
  obtain ⟨ivc, h3, h⟩ := optBind_some h; obtain ⟨vti, h4, h⟩ := optBind_some h
  obtain ⟨q, h5, h⟩ := optBind_some h
  simp only [pure, Option.some.injEq] at h; subst h
  have m1 := (SrIval.mem_div SrIval.mem_one ht0 h1).2; have m2 := (SrIval.mem_div SrIval.mem_one hti h2).2
  have m3 := (SrIval.mem_div SrIval.mem_one hvc h3).2; have m4 := (SrIval.mem_div hv hti h4).2
  have mn := SrIval.mem_mul hv (SrIval.mem_sub (SrIval.mem_add m1 m2) (SrIval.mem_mul hf (SrIval.mem_add m3 m1)))
  exact ⟨SrIval.mem_lower, by simpa [SrIval.lower, SrIval.loVal] using SrIval.mem_loVal_le (SrIval.mem_div mn (SrIval.mem_add SrIval.mem_one m4) h5).2⟩

private lemma srHinge_sound {s0I s1I s2I eI t0I t1I t2I lowI ratI offI w0I w1I w2I : SrIval}
    {s t : Fin 3 → ℝ} {e a_ Uhi off : ℝ} {plus : Bool}
    (hs0 : s0I.mem (s 0)) (hs1 : s1I.mem (s 1)) (hs2 : s2I.mem (s 2)) (he : eI.mem e)
    (ht0 : t0I.mem (t 0)) (ht1 : t1I.mem (t 1)) (ht2 : t2I.mem (t 2))
    (hlow : lowI.mem a_) (hrat : ratI.mem Uhi) (hoff : offI.mem off)
    (h : srHinge s0I s1I s2I eI t0I t1I t2I lowI ratI offI plus = some (w0I, w1I, w2I)) :
    w0I.mem w0I.loVal ∧ w1I.mem w1I.loVal ∧ w2I.mem w2I.loVal ∧
    SrHingeOK s t e a_ Uhi off plus ![w0I.loVal, w1I.loVal, w2I.loVal] := by
  unfold srHinge at h
  have hD_ex : ∃ DI, (if plus then some offI else SrIval.div offI ratI) = some DI ∧
      (DI.div s1I).bind (fun b =>
        if (decide ((eI.sub ((s0I.sub s2I).add DI)).lo ≤ 0) ||
            decide ((((s0I.sub s2I).add DI).sub (b.mul eI)).lo ≤ 0) ||
            decide (DI.lo ≤ 0) || decide ((s1I.sub DI).lo ≤ 0)) = true then none
        else
          let T := (s0I.sub s2I).add DI; let omb := SrIval.one.sub b
          ((T.sub (b.mul eI)).div omb).bind fun p =>
          ((eI.sub T).div omb).bind fun pc =>
          ((T.add eI).divInt 2).bind fun q =>
          ((eI.sub T).divInt 2).bind fun qc =>
          ((if plus then do
              let r0 ← (lowI.mul (eI.sub T)).div (SrIval.one.sub lowI)
              let A ← srHingeAxis s0I eI t0I r0
              let m1 ← srHingeMixed t0I t1I p pc A; let m2 ← srHingeMixed t0I t2I q qc A
              pure (A, SrIval.zero.minLo2 m1, SrIval.zero.minLo2 m2)
            else do
              let r1 ← (lowI.mul (T.sub (b.mul eI))).div (SrIval.one.add (lowI.mul b))
              let r2 ← (lowI.mul (eI.add T)).div (SrIval.one.sub lowI)
              let A ← srHingeAxis s1I eI t1I r1; let D2 ← srHingeAxis s2I eI t2I r2
              let m1 ← srHingeMixed t0I t1I p pc SrIval.zero; let m2 ← srHingeMixed t0I t2I q qc SrIval.zero
              pure (SrIval.zero, A.minLo2 m1, D2.minLo2 m2)) : Option (SrIval × SrIval × SrIval)).bind fun (w0, w1, w2) =>
          if (decide (w0.hi ≥ srTick) || decide (w1.hi ≥ srTick) || decide (w2.hi ≥ srTick)) = true then none
          else
            let clip0 := (((SrIval.one.sub w0).mul SrIval.cut).mul ((SrIval.mulInt 2 s0I).sub SrIval.cut)).sub (eI.mul t0I)
            let clip2 := (((SrIval.one.sub w2).mul SrIval.cut).mul ((SrIval.mulInt 2 s2I).sub SrIval.cut)).sub (eI.mul t2I)
            if (decide (clip0.lo < 0) || decide (clip2.lo < 0)) = true then none else some (w0, w1, w2)) =
      some (w0I, w1I, w2I) := by
    cases plus
    · simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢; exact optBind_some h
    · simp only [↓reduceIte] at h ⊢; exact ⟨offI, rfl, h⟩
  obtain ⟨DI, hD, h⟩ := hD_ex; obtain ⟨bI, hb, h⟩ := optBind_some h
  by_cases hbad : (decide ((eI.sub ((s0I.sub s2I).add DI)).lo ≤ 0) ||
      decide ((((s0I.sub s2I).add DI).sub (bI.mul eI)).lo ≤ 0) ||
      decide (DI.lo ≤ 0) || decide ((s1I.sub DI).lo ≤ 0)) = true
  · simp [hbad] at h
  simp only [hbad, Bool.false_eq_true, ↓reduceIte] at h
  simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_le] at hbad
  obtain ⟨pI, hp, h⟩ := optBind_some h; obtain ⟨pcI, hpc, h⟩ := optBind_some h
  obtain ⟨qI, hq, h⟩ := optBind_some h; obtain ⟨qcI, hqc, h⟩ := optBind_some h
  obtain ⟨⟨w0', w1', w2'⟩, hw, h⟩ := optBind_some h
  have mD : DI.mem (if plus then off else off / Uhi) := by
    cases plus
    · simp only [Bool.false_eq_true, ↓reduceIte] at hD ⊢; exact (SrIval.mem_div hoff hrat hD).2
    · simp only [↓reduceIte, Option.some.injEq] at hD ⊢; subst hD; exact hoff
  set D := if plus then off else off / Uhi; set T := s 0 - s 2 + D; set b := D / s 1
  have mT := SrIval.mem_add (SrIval.mem_sub hs0 hs2) mD; have mb := (SrIval.mem_div mD hs1 hb).2
  have heT : T < e := by linarith [SrIval.pos_of_lo_pos (SrIval.mem_sub he mT) hbad.1.1.1]
  have hTbe : b * e < T := by linarith [SrIval.pos_of_lo_pos (SrIval.mem_sub mT (SrIval.mem_mul mb he)) hbad.1.1.2]
  have hD0 : 0 < D := SrIval.pos_of_lo_pos mD hbad.1.2
  have hDs1 : D < s 1 := by linarith [SrIval.pos_of_lo_pos (SrIval.mem_sub hs1 mD) hbad.2]
  have mp := (SrIval.mem_div (SrIval.mem_sub mT (SrIval.mem_mul mb he)) (SrIval.mem_sub SrIval.mem_one mb) hp).2
  have mpc := (SrIval.mem_div (SrIval.mem_sub he mT) (SrIval.mem_sub SrIval.mem_one mb) hpc).2
  have mq := (SrIval.mem_divInt (SrIval.mem_add mT he) hq).2
  have mqc := (SrIval.mem_divInt (SrIval.mem_sub he mT) hqc).2
  by_cases hhi : (decide (w0'.hi ≥ srTick) || decide (w1'.hi ≥ srTick) || decide (w2'.hi ≥ srTick)) = true
  · simp only [hhi, ↓reduceIte, reduceCtorEq, Option.pure_def, Option.some.injEq, Bool.false_eq_true] at h
  simp only [hhi, Bool.false_eq_true, ↓reduceIte] at h
  by_cases hcl : (decide (((((SrIval.one.sub w0').mul SrIval.cut).mul ((SrIval.mulInt 2 s0I).sub SrIval.cut)).sub (eI.mul t0I)).lo < 0) ||
      decide (((((SrIval.one.sub w2').mul SrIval.cut).mul ((SrIval.mulInt 2 s2I).sub SrIval.cut)).sub (eI.mul t2I)).lo < 0)) = true
  · simp [hcl] at h
  simp only [hcl, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl, rfl⟩
  simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_le, not_lt] at hhi hcl
  cases plus
  · simp only [Bool.false_eq_true, ↓reduceIte] at hw
    obtain ⟨r1I, hr1, hw⟩ := optBind_some hw; obtain ⟨r2I, hr2, hw⟩ := optBind_some hw
    obtain ⟨AI, hA, hw⟩ := optBind_some hw; obtain ⟨D2I, hD2, hw⟩ := optBind_some hw
    obtain ⟨m1I, hm1, hw⟩ := optBind_some hw; obtain ⟨m2I, hm2, hw⟩ := optBind_some hw
    simp only [pure, Option.some.injEq, Prod.mk.injEq] at hw
    rcases hw with ⟨rfl, rfl, rfl⟩
    have mr1 := (SrIval.mem_div (SrIval.mem_mul hlow (SrIval.mem_sub mT (SrIval.mem_mul mb he)))
      (SrIval.mem_add SrIval.mem_one (SrIval.mem_mul hlow mb)) hr1).2
    have mr2 := (SrIval.mem_div (SrIval.mem_mul hlow (SrIval.mem_add he mT)) (SrIval.mem_sub SrIval.mem_one hlow) hr2).2
    have sA := srHingeAxis_sound hs1 he ht1 mr1 hA; have sD2 := srHingeAxis_sound hs2 he ht2 mr2 hD2
    have sm1 := srHingeMixed_sound ht0 ht1 mp mpc SrIval.mem_zero hm1
    have sm2 := srHingeMixed_sound ht0 ht2 mq mqc SrIval.mem_zero hm2
    have mw0 : SrIval.zero.mem SrIval.zero.loVal := by simp [SrIval.mem, SrIval.zero, SrIval.loVal]
    have mw1 : (SrIval.minLo2 AI m1I).mem (SrIval.minLo2 AI m1I).loVal := by
      simp [SrIval.mem, SrIval.minLo2, SrIval.loVal, srTick_real_pos.ne']
    have mw2 : (SrIval.minLo2 D2I m2I).mem (SrIval.minLo2 D2I m2I).loVal := by
      simp [SrIval.mem, SrIval.minLo2, SrIval.loVal, srTick_real_pos.ne']
    have hcl0 := SrIval.nonneg_of_lo_nonneg (SrIval.mem_sub (SrIval.mem_mul (SrIval.mem_mul
      (SrIval.mem_sub SrIval.mem_one mw0) SrIval.mem_cut) (SrIval.mem_sub (SrIval.mem_mulInt hs0) SrIval.mem_cut))
      (SrIval.mem_mul he ht0)) hcl.1
    have hcl2 := SrIval.nonneg_of_lo_nonneg (SrIval.mem_sub (SrIval.mem_mul (SrIval.mem_mul
      (SrIval.mem_sub SrIval.mem_one mw2) SrIval.mem_cut) (SrIval.mem_sub (SrIval.mem_mulInt hs2) SrIval.mem_cut))
      (SrIval.mem_mul he ht2)) hcl.2
    refine ⟨mw0, mw1, mw2, hD0, hDs1, hTbe, heT, ?_,
      by simp only [Matrix.cons_val_zero]; push_cast at hcl0; linarith,
      by simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; push_cast at hcl2; linarith,
      by simp [SrIval.zero, SrIval.loVal], sA.2.1, sA.2.2.1,
      (SrIval.minLo2_le_left sA.1).trans sA.2.2.2,
      (SrIval.minLo2_le_right sm1.1).trans (by simpa [D, SrIval.zero, SrIval.loVal] using sm1.2),
      sD2.2.1, sD2.2.2.1, (SrIval.minLo2_le_left sD2.1).trans sD2.2.2.2,
      (SrIval.minLo2_le_right sm2.1).trans (by simpa [D, SrIval.zero, SrIval.loVal] using sm2.2)⟩
    intro i; fin_cases i
    · exact SrIval.lt_one_of_hi_lt mw0 hhi.1.1
    · exact SrIval.lt_one_of_hi_lt mw1 hhi.1.2
    · exact SrIval.lt_one_of_hi_lt mw2 hhi.2
  · simp only [↓reduceIte] at hw
    obtain ⟨r0I, hr0, hw⟩ := optBind_some hw; obtain ⟨AI, hA, hw⟩ := optBind_some hw
    obtain ⟨m1I, hm1, hw⟩ := optBind_some hw; obtain ⟨m2I, hm2, hw⟩ := optBind_some hw
    simp only [pure, Option.some.injEq, Prod.mk.injEq] at hw
    rcases hw with ⟨rfl, rfl, rfl⟩
    have mr0 := (SrIval.mem_div (SrIval.mem_mul hlow (SrIval.mem_sub he mT)) (SrIval.mem_sub SrIval.mem_one hlow) hr0).2
    have sA := srHingeAxis_sound hs0 he ht0 mr0 hA
    have sm1 := srHingeMixed_sound ht0 ht1 mp mpc sA.1 hm1
    have sm2 := srHingeMixed_sound ht0 ht2 mq mqc sA.1 hm2
    have mw1 : (SrIval.minLo2 SrIval.zero m1I).mem (SrIval.minLo2 SrIval.zero m1I).loVal := by
      simp [SrIval.mem, SrIval.minLo2, SrIval.loVal, srTick_real_pos.ne']
    have mw2 : (SrIval.minLo2 SrIval.zero m2I).mem (SrIval.minLo2 SrIval.zero m2I).loVal := by
      simp [SrIval.mem, SrIval.minLo2, SrIval.loVal, srTick_real_pos.ne']
    have hcl0 := SrIval.nonneg_of_lo_nonneg (SrIval.mem_sub (SrIval.mem_mul (SrIval.mem_mul
      (SrIval.mem_sub SrIval.mem_one sA.1) SrIval.mem_cut) (SrIval.mem_sub (SrIval.mem_mulInt hs0) SrIval.mem_cut))
      (SrIval.mem_mul he ht0)) hcl.1
    have hcl2 := SrIval.nonneg_of_lo_nonneg (SrIval.mem_sub (SrIval.mem_mul (SrIval.mem_mul
      (SrIval.mem_sub SrIval.mem_one mw2) SrIval.mem_cut) (SrIval.mem_sub (SrIval.mem_mulInt hs2) SrIval.mem_cut))
      (SrIval.mem_mul he ht2)) hcl.2
    refine ⟨sA.1, mw1, mw2, hD0, hDs1, hTbe, heT, ?_,
      by simp only [Matrix.cons_val_zero]; push_cast at hcl0; linarith,
      by simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; push_cast at hcl2; linarith,
      sA.2.1, sA.2.2.1, sA.2.2.2,
      SrIval.minLo2_le_left SrIval.mem_zero, (SrIval.minLo2_le_right sm1.1).trans sm1.2,
      SrIval.minLo2_le_left SrIval.mem_zero, (SrIval.minLo2_le_right sm2.1).trans sm2.2⟩
    intro i; fin_cases i
    · exact SrIval.lt_one_of_hi_lt sA.1 hhi.1.1
    · exact SrIval.lt_one_of_hi_lt mw1 hhi.1.2
    · exact SrIval.lt_one_of_hi_lt mw2 hhi.2

private lemma srCheckDualVec_sound {B0I B1I B2I costI : SrIval} {t B N W : Fin 3 → ℝ} {e C' : ℝ}
    {m00 m01 m02 m10 m11 m12 m20 m21 m22 r0 r1 r2 v0 v1 v2 : ℤ}
    (hB0 : B0I.mem (B 0)) (hB1 : B1I.mem (B 1)) (hB2 : B2I.mem (B 2))
    (hC : costI.mem C') (hC0 : 0 ≤ C') (hB0p : 0 < B 0) (hB1p : 0 < B 1) (hB2p : 0 < B 2)
    (hm : ∀ k a : Fin 3, (match k, a with
      | 0, 0 => max (2 - W 1 - W 2) (((W 1 - W 0) * N 2 + (W 2 - W 0) * N 1) / N 0)
      | 0, 1 => W 2 - W 1 | 0, 2 => W 1 - W 2 | 1, 0 => W 2 - W 0
      | 1, 1 => max (2 - W 2 - W 0) (((W 2 - W 1) * N 0 + (W 0 - W 1) * N 2) / N 1)
      | 1, 2 => W 0 - W 2 | 2, 0 => W 1 - W 0 | 2, 1 => W 0 - W 1
      | 2, 2 => max (2 - W 0 - W 1) (((W 0 - W 2) * N 1 + (W 1 - W 2) * N 0) / N 2)) * (srTick : ℝ) ≤
      (match k, a with
      | 0, 0 => m00 | 0, 1 => m01 | 0, 2 => m02 | 1, 0 => m10 | 1, 1 => m11 | 1, 2 => m12
      | 2, 0 => m20 | 2, 1 => m21 | 2, 2 => m22 : ℤ))
    (hr : (r0 : ℝ) ≤ e * t 0 * t 1 * t 2 * (W 1 * N 2 + W 2 * N 1) * srTick ∧
          (r1 : ℝ) ≤ e * t 0 * t 1 * t 2 * (W 2 * N 0 + W 0 * N 2) * srTick ∧
          (r2 : ℝ) ≤ e * t 0 * t 1 * t 2 * (W 0 * N 1 + W 1 * N 0) * srTick)
    (h : srCheckDualVec B0I.lo B1I.lo B2I.lo costI.hi m00 m01 m02 m10 m11 m12 m20 m21 m22 r0 r1 r2 v0 v1 v2 = true) :
    SrFarkasOK t B N e W C' ![(v0 : ℝ), (v1 : ℝ), (v2 : ℝ)] := by
  unfold srCheckDualVec at h
  by_cases hv : (decide (v0 < 0) || decide (v1 < 0) || decide (v2 < 0)) = true
  · simp [hv] at h
  simp only [hv, Bool.false_eq_true, ↓reduceIte] at h
  by_cases hz : v0 * r0 + v1 * r1 + v2 * r2 ≤ 0
  · simp [hz] at h
  simp only [hz, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at h
  simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_lt, not_le] at hv hz
  have hv0 : (0 : ℝ) ≤ v0 := by exact_mod_cast hv.1.1
  have hv1 : (0 : ℝ) ≤ v1 := by exact_mod_cast hv.1.2
  have hv2 : (0 : ℝ) ≤ v2 := by exact_mod_cast hv.2
  have hzR : (0 : ℝ) < v0 * r0 + v1 * r1 + v2 * r2 := by exact_mod_cast hz
  have hT := srTick_real_pos
  set db := (v0 : ℝ) * (e * t 0 * t 1 * t 2 * (W 1 * N 2 + W 2 * N 1)) +
            (v1 : ℝ) * (e * t 0 * t 1 * t 2 * (W 2 * N 0 + W 0 * N 2)) +
            (v2 : ℝ) * (e * t 0 * t 1 * t 2 * (W 0 * N 1 + W 1 * N 0))
  have hdb : (v0 * r0 + v1 * r1 + v2 * r2 : ℝ) ≤ db * srTick := by nlinarith [hr.1, hr.2.1, hr.2.2]
  have hdb_pos : 0 < db := by nlinarith
  refine ⟨fun k => by fin_cases k <;> simp [hv0, hv1, hv2],
    by simpa [Fin.sum_univ_three, db] using hdb_pos, fun a => ?_⟩
  have hC_hi : C' * srTick ≤ costI.hi := hC.2; have hchi0 : (0 : ℝ) ≤ costI.hi := by nlinarith
  have hstep : ∀ (baI : SrIval) (ba : ℝ) (hba : baI.mem ba) (hbap : 0 < ba) (m0a m1a m2a : ℤ)
      (M0a M1a M2a : ℝ), M0a * srTick ≤ m0a → M1a * srTick ≤ m1a → M2a * srTick ≤ m2a →
      (v0 * r0 + v1 * r1 + v2 * r2) * baI.lo > costI.hi * (v0 * m0a + v1 * m1a + v2 * m2a) →
      C' * (v0 * M0a + v1 * M1a + v2 * M2a) < db * ba := by
    intro baI ba hba hbap m0a m1a m2a M0a M1a M2a h0 h1 h2 hineq
    have hM_le : (v0 * M0a + v1 * M1a + v2 * M2a) * srTick ≤ v0 * m0a + v1 * m1a + v2 * m2a := by nlinarith
    have hineqR : (costI.hi : ℝ) * (v0 * m0a + v1 * m1a + v2 * m2a) < (v0 * r0 + v1 * r1 + v2 * r2) * baI.lo := by
      exact_mod_cast hineq
    rcases le_or_gt (v0 * M0a + v1 * M1a + v2 * M2a) 0 with hneg | hpos
    · linarith [mul_nonpos_of_nonneg_of_nonpos hC0 hneg, mul_pos hdb_pos hbap]
    · have hL : C' * (v0 * M0a + v1 * M1a + v2 * M2a) * (srTick : ℝ) ^ 2 ≤
          (costI.hi : ℝ) * (v0 * m0a + v1 * m1a + v2 * m2a) := by
        have h1' := mul_le_mul hC_hi hM_le (mul_nonneg hpos.le hT.le) hchi0
        nlinarith only [h1']
      have hR : (v0 * r0 + v1 * r1 + v2 * r2 : ℝ) * baI.lo ≤ db * ba * (srTick : ℝ) ^ 2 := by
        have hba' : (baI.lo : ℝ) ≤ ba * srTick := hba.1
        have h1' := mul_le_mul_of_nonneg_left hba' hzR.le
        have h2' := mul_le_mul_of_nonneg_right hdb (mul_pos hbap hT).le
        nlinarith only [h1', h2']
      have hT2 : (0 : ℝ) < (srTick : ℝ) ^ 2 := sq_pos_of_pos hT
      nlinarith only [hL, hineqR, hR, hT2]
  fin_cases a <;> simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  · exact hstep B0I (B 0) hB0 hB0p m00 m10 m20 _ _ _ (hm 0 0) (hm 1 0) (hm 2 0) h.1.1
  · exact hstep B1I (B 1) hB1 hB1p m01 m11 m21 _ _ _ (hm 0 1) (hm 1 1) (hm 2 1) h.1.2
  · exact hstep B2I (B 2) hB2 hB2p m02 m12 m22 _ _ _ (hm 0 2) (hm 1 2) (hm 2 2) h.2

private lemma srSeparates_sound {B0I B1I B2I n0I n1I n2I prodI w0I w1I w2I costI : SrIval}
    {t B N W : Fin 3 → ℝ} {e C' : ℝ}
    (hB0 : B0I.mem (B 0)) (hB1 : B1I.mem (B 1)) (hB2 : B2I.mem (B 2))
    (hn0 : n0I.mem (N 0)) (hn1 : n1I.mem (N 1)) (hn2 : n2I.mem (N 2))
    (hpr : prodI.mem (e * t 0 * t 1 * t 2))
    (hw0 : w0I.mem (W 0)) (hw1 : w1I.mem (W 1)) (hw2 : w2I.mem (W 2))
    (hC : costI.mem C') (hC0 : 0 ≤ C') (hB0p : 0 < B 0) (hB1p : 0 < B 1) (hB2p : 0 < B 2)
    (h : srSeparates B0I B1I B2I n0I n1I n2I prodI w0I w1I w2I costI = true) :
    ∃ d : Fin 3 → ℝ, SrFarkasOK t B N e W C' d := by
  unfold srSeparates at h
  rcases hpl : srPlanes n0I n1I n2I prodI w0I w1I w2I with _ | ⟨m00, m01, m02, m10, m11, m12, m20, m21, m22, r0, r1, r2⟩
  · simp [hpl] at h
  simp only [hpl] at h
  unfold srPlanes at hpl
  obtain ⟨q0, hq0, hpl⟩ := optBind_some hpl; obtain ⟨q1, hq1, hpl⟩ := optBind_some hpl
  obtain ⟨q2, hq2, hpl⟩ := optBind_some hpl
  simp only [pure, Option.some.injEq, Prod.mk.injEq] at hpl
  obtain ⟨hm00, hm01, hm02, hm10, hm11, hm12, hm20, hm21, hm22, hr0, hr1, hr2⟩ := hpl
  have mq0 := (SrIval.mem_div (SrIval.mem_add (SrIval.mem_mul (SrIval.mem_sub hw1 hw0) hn2)
    (SrIval.mem_mul (SrIval.mem_sub hw2 hw0) hn1)) hn0 hq0).2
  have mq1 := (SrIval.mem_div (SrIval.mem_add (SrIval.mem_mul (SrIval.mem_sub hw2 hw1) hn0)
    (SrIval.mem_mul (SrIval.mem_sub hw0 hw1) hn2)) hn1 hq1).2
  have mq2 := (SrIval.mem_div (SrIval.mem_add (SrIval.mem_mul (SrIval.mem_sub hw0 hw2) hn1)
    (SrIval.mem_mul (SrIval.mem_sub hw1 hw2) hn0)) hn2 hq2).2
  have hm : ∀ k a : Fin 3, (match k, a with
      | 0, 0 => max (2 - W 1 - W 2) (((W 1 - W 0) * N 2 + (W 2 - W 0) * N 1) / N 0)
      | 0, 1 => W 2 - W 1 | 0, 2 => W 1 - W 2 | 1, 0 => W 2 - W 0
      | 1, 1 => max (2 - W 2 - W 0) (((W 2 - W 1) * N 0 + (W 0 - W 1) * N 2) / N 1)
      | 1, 2 => W 0 - W 2 | 2, 0 => W 1 - W 0 | 2, 1 => W 0 - W 1
      | 2, 2 => max (2 - W 0 - W 1) (((W 0 - W 2) * N 1 + (W 1 - W 2) * N 0) / N 2)) * (srTick : ℝ) ≤
      (match k, a with
      | 0, 0 => m00 | 0, 1 => m01 | 0, 2 => m02 | 1, 0 => m10 | 1, 1 => m11 | 1, 2 => m12
      | 2, 0 => m20 | 2, 1 => m21 | 2, 2 => m22 : ℤ) := by
    intro k a; fin_cases k <;> fin_cases a
    · rw [← hm00, max_mul_of_nonneg _ _ srTick_real_pos.le, Int.cast_max]
      exact max_le_max (SrIval.mem_sub (SrIval.mem_sub (SrIval.mem_ofInt 2) hw1) hw2).2 mq0.2
    · rw [← hm01]; exact (SrIval.mem_sub hw2 hw1).2
    · rw [← hm02]; exact (SrIval.mem_sub hw1 hw2).2
    · rw [← hm10]; exact (SrIval.mem_sub hw2 hw0).2
    · rw [← hm11, max_mul_of_nonneg _ _ srTick_real_pos.le, Int.cast_max]
      exact max_le_max (SrIval.mem_sub (SrIval.mem_sub (SrIval.mem_ofInt 2) hw2) hw0).2 mq1.2
    · rw [← hm12]; exact (SrIval.mem_sub hw0 hw2).2
    · rw [← hm20]; exact (SrIval.mem_sub hw1 hw0).2
    · rw [← hm21]; exact (SrIval.mem_sub hw0 hw1).2
    · rw [← hm22, max_mul_of_nonneg _ _ srTick_real_pos.le, Int.cast_max]
      exact max_le_max (SrIval.mem_sub (SrIval.mem_sub (SrIval.mem_ofInt 2) hw0) hw1).2 mq2.2
  have hr : (r0 : ℝ) ≤ e * t 0 * t 1 * t 2 * (W 1 * N 2 + W 2 * N 1) * srTick ∧
      (r1 : ℝ) ≤ e * t 0 * t 1 * t 2 * (W 2 * N 0 + W 0 * N 2) * srTick ∧
      (r2 : ℝ) ≤ e * t 0 * t 1 * t 2 * (W 0 * N 1 + W 1 * N 0) * srTick := by
    rw [← hr0, ← hr1, ← hr2]
    exact ⟨(SrIval.mem_mul hpr (SrIval.mem_add (SrIval.mem_mul hw1 hn2) (SrIval.mem_mul hw2 hn1))).1,
           (SrIval.mem_mul hpr (SrIval.mem_add (SrIval.mem_mul hw2 hn0) (SrIval.mem_mul hw0 hn2))).1,
           (SrIval.mem_mul hpr (SrIval.mem_add (SrIval.mem_mul hw0 hn1) (SrIval.mem_mul hw1 hn0))).1⟩
  unfold srDual at h; split_ifs at h with hcn
  · exfalso; linarith [SrIval.neg_of_hi_neg hC hcn]
  · simp only [Bool.or_eq_true] at h
    rcases h with ((h1 | h2) | h3) | h4
    · exact ⟨_, srCheckDualVec_sound hB0 hB1 hB2 hC hC0 hB0p hB1p hB2p hm hr h1⟩
    · exact ⟨_, srCheckDualVec_sound hB0 hB1 hB2 hC hC0 hB0p hB1p hB2p hm hr h2⟩
    · exact ⟨_, srCheckDualVec_sound hB0 hB1 hB2 hC hC0 hB0p hB1p hB2p hm hr h3⟩
    · exact ⟨_, srCheckDualVec_sound hB0 hB1 hB2 hC hC0 hB0p hB1p hB2p hm hr h4⟩

private lemma srFarkas_mono {t B N W d : Fin 3 → ℝ} {e C1 C2 : ℝ}
    (hB : ∀ i, 0 < B i) (hC1 : 0 ≤ C1) (hC : C1 ≤ C2) (h : SrFarkasOK t B N e W C2 d) :
    SrFarkasOK t B N e W C1 d := by
  refine ⟨h.1, h.2.1, fun a => ?_⟩
  let M : Fin 3 → Fin 3 → ℝ := fun k a => match k, a with
    | 0, 0 => max (2 - W 1 - W 2) (((W 1 - W 0) * N 2 + (W 2 - W 0) * N 1) / N 0)
    | 0, 1 => W 2 - W 1 | 0, 2 => W 1 - W 2 | 1, 0 => W 2 - W 0
    | 1, 1 => max (2 - W 2 - W 0) (((W 2 - W 1) * N 0 + (W 0 - W 1) * N 2) / N 1)
    | 1, 2 => W 0 - W 2 | 2, 0 => W 1 - W 0 | 2, 1 => W 0 - W 1
    | 2, 2 => max (2 - W 0 - W 1) (((W 0 - W 2) * N 1 + (W 1 - W 2) * N 0) / N 2)
  rcases le_or_gt (∑ k, d k * M k a) 0 with hneg | hpos
  · exact lt_of_le_of_lt (mul_nonpos_of_nonneg_of_nonpos hC1 hneg) (mul_pos h.2.1 (hB a))
  · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hC hpos.le) (h.2.2 a)

private lemma srStep100_mem : srStep100.mem (1 / 10 : ℝ) := by
  simpa [srStep100, show (100 : ℝ) / 1000 = 1 / 10 by norm_num] using SrIval.mem_ofDiv (a := 100) (b := 1000) (by decide)

private lemma srCheckGroup_sound {s0I s1I s2I eI t0I t1I t2I B0I B1I B2I p0I p1I p2I h0I h1I h2I
    ps0I ps1I ps2I hs0I hs1I hs2I CI lowI ratI prodI vI offI : SrIval}
    {s t B pdir hdir ps hs : Fin 3 → ℝ} {e C_hi a_ Uhi v off : ℝ}
    (hs0 : s0I.mem (s 0)) (hs1 : s1I.mem (s 1)) (hs2 : s2I.mem (s 2)) (he : eI.mem e)
    (ht0 : t0I.mem (t 0)) (ht1 : t1I.mem (t 1)) (ht2 : t2I.mem (t 2))
    (hB0 : B0I.mem (B 0)) (hB1 : B1I.mem (B 1)) (hB2 : B2I.mem (B 2)) (hBp : ∀ i, 0 < B i)
    (hp0 : p0I.mem (pdir 0)) (hp1 : p1I.mem (pdir 1)) (hp2 : p2I.mem (pdir 2))
    (hh0 : h0I.mem (hdir 0)) (hh1 : h1I.mem (hdir 1)) (hh2 : h2I.mem (hdir 2))
    (hps0 : ps0I.mem (ps 0)) (hps1 : ps1I.mem (ps 1)) (hps2 : ps2I.mem (ps 2))
    (hhs0 : hs0I.mem (hs 0)) (hhs1 : hs1I.mem (hs 1)) (hhs2 : hs2I.mem (hs 2))
    (hC : CI.mem C_hi) (hC0 : 0 ≤ C_hi) (hlow : lowI.mem a_) (hrat : ratI.mem Uhi)
    (hpr : prodI.mem (e * t 0 * t 1 * t 2)) (hv : vI.mem v) (hoff : offI.mem off)
    (h : srCheckGroup s0I s1I s2I eI t0I t1I t2I B0I B1I B2I p0I p1I p2I h0I h1I h2I
      ps0I ps1I ps2I hs0I hs1I hs2I CI lowI ratI prodI vI offI = true) :
    let N : Fin 3 → ℝ := fun i => B i + (1 / 10 : ℝ) * pdir i + v * hdir i
    let C' := C_hi * (1 + max 0 (max ((1 / 10 : ℝ) * ps 0 + v * hs 0)
      (max ((1 / 10 : ℝ) * ps 1 + v * hs 1) ((1 / 10 : ℝ) * ps 2 + v * hs 2))))
    (∀ i, 0 < N i) ∧
    ∀ plus : Bool, ∃ W d : Fin 3 → ℝ,
      SrHingeOK s t e a_ Uhi off plus W ∧ SrFarkasOK t B N e W C' d := by
  unfold srCheckGroup at h; dsimp only at h
  by_cases hn : (decide (((B0I.add (srStep100.mul p0I)).add (vI.mul h0I)).lo ≤ 0) ||
      decide (((B1I.add (srStep100.mul p1I)).add (vI.mul h1I)).lo ≤ 0) ||
      decide (((B2I.add (srStep100.mul p2I)).add (vI.mul h2I)).lo ≤ 0)) = true
  · simp [hn] at h
  simp only [hn, Bool.false_eq_true, ↓reduceIte] at h
  simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_le] at hn
  rcases hhm : srHinge s0I s1I s2I eI t0I t1I t2I lowI ratI offI false with _ | ⟨wm0, wm1, wm2⟩ <;> simp [hhm] at h
  rcases hhp : srHinge s0I s1I s2I eI t0I t1I t2I lowI ratI offI true with _ | ⟨wp0, wp1, wp2⟩ <;> simp [hhp] at h
  have mn0 := SrIval.mem_add (SrIval.mem_add hB0 (SrIval.mem_mul srStep100_mem hp0)) (SrIval.mem_mul hv hh0)
  have mn1 := SrIval.mem_add (SrIval.mem_add hB1 (SrIval.mem_mul srStep100_mem hp1)) (SrIval.mem_mul hv hh1)
  have mn2 := SrIval.mem_add (SrIval.mem_add hB2 (SrIval.mem_mul srStep100_mem hp2)) (SrIval.mem_mul hv hh2)
  have mc0 := SrIval.mem_add (SrIval.mem_mul srStep100_mem hps0) (SrIval.mem_mul hv hhs0)
  have mc1 := SrIval.mem_add (SrIval.mem_mul srStep100_mem hps1) (SrIval.mem_mul hv hhs1)
  have mc2 := SrIval.mem_add (SrIval.mem_mul srStep100_mem hps2) (SrIval.mem_mul hv hhs2)
  set pmI := SrIval.posMax3 (SrIval.add (SrIval.mul srStep100 ps0I) (SrIval.mul vI hs0I))
    (SrIval.add (SrIval.mul srStep100 ps1I) (SrIval.mul vI hs1I))
    (SrIval.add (SrIval.mul srStep100 ps2I) (SrIval.mul vI hs2I))
  have mpm : pmI.mem pmI.loVal := by simp [SrIval.mem, pmI, SrIval.posMax3, SrIval.loVal, srTick_real_pos.ne']
  have hC'0 : 0 ≤ C_hi * (1 + max 0 (max ((1 / 10 : ℝ) * ps 0 + v * hs 0)
    (max ((1 / 10 : ℝ) * ps 1 + v * hs 1) ((1 / 10 : ℝ) * ps 2 + v * hs 2)))) :=
    mul_nonneg hC0 (by linarith [le_max_left (0 : ℝ) (max ((1 / 10 : ℝ) * ps 0 + v * hs 0)
      (max ((1 / 10 : ℝ) * ps 1 + v * hs 1) ((1 / 10 : ℝ) * ps 2 + v * hs 2)))])
  have hC'_le : C_hi * (1 + max 0 (max ((1 / 10 : ℝ) * ps 0 + v * hs 0)
      (max ((1 / 10 : ℝ) * ps 1 + v * hs 1) ((1 / 10 : ℝ) * ps 2 + v * hs 2)))) ≤ C_hi * (1 + pmI.loVal) :=
    mul_le_mul_of_nonneg_left (by linarith [max_le (SrIval.posMax3_nonneg _ _ _) (max_le (SrIval.posMax3_ge_0 mc0)
      (max_le (SrIval.posMax3_ge_1 mc1) (SrIval.posMax3_ge_2 mc2)))]) hC0
  have mCost := SrIval.mem_mul hC (SrIval.mem_add SrIval.mem_one mpm)
  have hCost0 : 0 ≤ C_hi * (1 + pmI.loVal) :=
    mul_nonneg hC0 (by linarith [SrIval.posMax3_nonneg (SrIval.add (SrIval.mul srStep100 ps0I) (SrIval.mul vI hs0I)) (SrIval.add (SrIval.mul srStep100 ps1I) (SrIval.mul vI hs1I)) (SrIval.add (SrIval.mul srStep100 ps2I) (SrIval.mul vI hs2I))])
  have hNpos : ∀ i : Fin 3, 0 < B i + (1 / 10 : ℝ) * pdir i + v * hdir i := fun i => by
    fin_cases i
    · exact SrIval.pos_of_lo_pos mn0 hn.1.1
    · exact SrIval.pos_of_lo_pos mn1 hn.1.2
    · exact SrIval.pos_of_lo_pos mn2 hn.2
  refine ⟨hNpos, fun plus => ?_⟩
  cases plus
  · obtain ⟨mw0, mw1, mw2, hh⟩ := srHinge_sound hs0 hs1 hs2 he ht0 ht1 ht2 hlow hrat hoff hhm
    obtain ⟨d, hd⟩ := srSeparates_sound (N := fun i => B i + (1 / 10 : ℝ) * pdir i + v * hdir i)
      (W := ![wm0.loVal, wm1.loVal, wm2.loVal]) hB0 hB1 hB2 mn0 mn1 mn2 hpr mw0 mw1 mw2 mCost hCost0 (hBp 0) (hBp 1) (hBp 2) h.1
    exact ⟨_, d, hh, srFarkas_mono hBp hC'0 hC'_le hd⟩
  · obtain ⟨mw0, mw1, mw2, hh⟩ := srHinge_sound hs0 hs1 hs2 he ht0 ht1 ht2 hlow hrat hoff hhp
    obtain ⟨d, hd⟩ := srSeparates_sound (N := fun i => B i + (1 / 10 : ℝ) * pdir i + v * hdir i)
      (W := ![wp0.loVal, wp1.loVal, wp2.loVal]) hB0 hB1 hB2 mn0 mn1 mn2 hpr mw0 mw1 mw2 mCost hCost0 (hBp 0) (hBp 1) (hBp 2) h.2
    exact ⟨_, d, hh, srFarkas_mono hBp hC'0 hC'_le hd⟩

private lemma srCheckHorizontal_sound {t0I t1I t2I s0I s1I s2I eI u0I u1I u2I B0I B1I B2I CI off0I off1I : SrIval}
    {s t B u : Fin 3 → ℝ} {e C_hi off0 off1 : ℝ}
    (hs0 : s0I.mem (s 0)) (hs1 : s1I.mem (s 1)) (hs2 : s2I.mem (s 2)) (he : eI.mem e)
    (ht0 : t0I.mem (t 0)) (ht1 : t1I.mem (t 1)) (ht2 : t2I.mem (t 2))
    (hu0 : u0I.mem (u 0)) (hu1 : u1I.mem (u 1)) (hu2 : u2I.mem (u 2))
    (hB0 : B0I.mem (B 0)) (hB1 : B1I.mem (B 1)) (hB2 : B2I.mem (B 2)) (hBp : ∀ i, 0 < B i)
    (hC : CI.mem C_hi) (hC0 : 0 ≤ C_hi) (hs1p : 0 < s 1)
    (ho0 : off0I.mem off0) (ho1 : off1I.mem off1)
    (hchk : srCheckHorizontal t0I t1I t2I s0I s1I s2I eI u0I u1I u2I B0I B1I B2I CI off0I off1I = true) :
    let h := (u 0 + u 2) / 2 - u 1 / 4; let g := (u 2 - u 0) / 2; let a := g / h
    let P : Fin 3 → ℝ := ![-1 + a / 2, -a, 1 + a / 2]; let R := u 1 - g ^ 2 / h
    let hdir := srBeta t ![-1 / 2, 1, -1 / 2]; let pdir := srBeta t P
    let hs : Fin 3 → ℝ := fun i => hdir i / B i; let ps : Fin 3 → ℝ := fun i => pdir i / B i
    ∃ M r A b vl vh z_lo cos_lo a_ Uhi : ℝ,
      0 ≤ M ∧ (∀ i, hs i ≤ M) ∧ 0 ≤ r ∧ (∀ i, -hs i ≤ r) ∧
      0 ≤ A ∧ (∀ i, ps i ≤ A) ∧ 0 ≤ b ∧ (∀ i, -ps i ≤ b) ∧
      let q := 1 + (1 / 10 : ℝ) * A; let den := h - C_hi * r * M
      let cap := C_hi * (q + max 0 (max (-r * vl) (M * vh)))
      0 < den ∧ vl = -C_hi * (r + M * q) / den ∧ vh = C_hi * (M + r * q) / den ∧
      0 < z_lo ∧ z_lo ^ 2 ≤ R - (A * C_hi + b * cap) / (1 / 10 : ℝ) ∧
      let ell := min (s 0) (s 2) - 245 / 1000
      s 1 < 2 * ell ∧ 0 < cos_lo ∧ cos_lo ^ 2 ≤ 1 - s 1 ^ 2 / (4 * ell ^ 2) ∧
      0 < a_ ∧ a_ < 1 ∧ a_ ≤ 2 * z_lo * cos_lo / (Real.pi * s 1) ∧
      Real.pi / (2 * cos_lo ^ 2) ≤ Uhi ∧
      ∀ v ∈ Set.Icc vl vh, ∃ off : ℝ,
        let N : Fin 3 → ℝ := fun i => B i + (1 / 10 : ℝ) * pdir i + v * hdir i
        let C' := C_hi * (1 + max 0 (max ((1 / 10 : ℝ) * ps 0 + v * hs 0)
          (max ((1 / 10 : ℝ) * ps 1 + v * hs 1) ((1 / 10 : ℝ) * ps 2 + v * hs 2))))
        (∀ i, 0 < N i) ∧
        ∀ plus : Bool, ∃ W d : Fin 3 → ℝ,
          SrHingeOK s t e a_ Uhi off plus W ∧ SrFarkasOK t B N e W C' d := by
  unfold srCheckHorizontal at hchk
  have hget : ∀ {o : Option Bool}, o.getD false = true → o = some true := by
    rintro (_ | (_ | _)) hb <;> [cases hb; cases hb; rfl]
  have hsome := hget hchk
  obtain ⟨u02, h1, hsome⟩ := optBind_some hsome; obtain ⟨u14, h2, hsome⟩ := optBind_some hsome
  obtain ⟨gI, h3, hsome⟩ := optBind_some hsome; obtain ⟨aI, h4, hsome⟩ := optBind_some hsome
  obtain ⟨a2I, h5, hsome⟩ := optBind_some hsome; obtain ⟨g2hI, h6, hsome⟩ := optBind_some hsome
  obtain ⟨⟨hd0I, hd1I, hd2I⟩, h7, hsome⟩ := optBind_some hsome
  obtain ⟨⟨pd0I, pd1I, pd2I⟩, h8, hsome⟩ := optBind_some hsome
  obtain ⟨hs0I, h9, hsome⟩ := optBind_some hsome; obtain ⟨hs1I, h10, hsome⟩ := optBind_some hsome
  obtain ⟨hs2I, h11, hsome⟩ := optBind_some hsome; obtain ⟨ps0I, h12, hsome⟩ := optBind_some hsome
  obtain ⟨ps1I, h13, hsome⟩ := optBind_some hsome; obtain ⟨ps2I, h14, hsome⟩ := optBind_some hsome
  set MI := SrIval.posMax3 hs0I hs1I hs2I
  set rI := SrIval.posMax3 (SrIval.neg hs0I) (SrIval.neg hs1I) (SrIval.neg hs2I)
  set AI := SrIval.posMax3 ps0I ps1I ps2I
  set bI := SrIval.posMax3 (SrIval.neg ps0I) (SrIval.neg ps1I) (SrIval.neg ps2I)
  set qI := SrIval.add SrIval.one (SrIval.mul srStep100 AI)
  set denI := SrIval.sub (SrIval.sub u02 u14) (SrIval.mul (SrIval.mul CI rI) MI)
  obtain ⟨vlI, h15, hsome⟩ := optBind_some hsome; obtain ⟨vhI, h16, hsome⟩ := optBind_some hsome
  set capI := SrIval.mul CI (SrIval.add qI (SrIval.posMax2 (SrIval.mul (SrIval.neg rI) vlI) (SrIval.mul MI vhI)))
  obtain ⟨z2sI, h17, hsome⟩ := optBind_some hsome
  set z2I := SrIval.sub (SrIval.sub u1I g2hI) z2sI
  by_cases hz2 : z2I.lo ≤ 0; · simp [hz2] at hsome
  simp only [hz2, ↓reduceIte] at hsome
  obtain ⟨zI, h18, hsome⟩ := optBind_some hsome
  set ellI := SrIval.sub (SrIval.minLo2 s0I s2I) SrIval.cut
  by_cases hell : (SrIval.sub (SrIval.mulInt 2 ellI) s1I).lo ≤ 0; · simp [hell] at hsome
  simp only [hell, ↓reduceIte] at hsome
  obtain ⟨s1qI, h19, hsome⟩ := optBind_some hsome; obtain ⟨cosI, h20, hsome⟩ := optBind_some hsome
  obtain ⟨low1I, h21, hsome⟩ := optBind_some hsome; obtain ⟨low2I, h22, hsome⟩ := optBind_some hsome
  obtain ⟨rat1I, h23, hsome⟩ := optBind_some hsome
  by_cases hlowb : (decide (low2I.lower.lo ≤ 0) || decide (low2I.lower.hi ≥ srTick)) = true
  · simp only [hlowb, ↓reduceIte, reduceCtorEq, Option.pure_def, Option.some.injEq, Bool.false_eq_true] at hsome
  simp only [hlowb, Bool.false_eq_true, ↓reduceIte] at hsome
  obtain ⟨vmidI, h24, hsome⟩ := optBind_some hsome
  simp only [pure, Option.pure_def, Option.some.injEq, Bool.and_eq_true] at hsome
  have hchk := hsome
  simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_le] at hz2 hell hlowb
  set h := (u 0 + u 2) / 2 - u 1 / 4; set g := (u 2 - u 0) / 2; set a := g / h
  set P : Fin 3 → ℝ := ![-1 + a / 2, -a, 1 + a / 2]; set R := u 1 - g ^ 2 / h
  set hdir := srBeta t ![-1 / 2, 1, -1 / 2]; set pdir := srBeta t P
  set hs : Fin 3 → ℝ := fun i => hdir i / B i; set ps : Fin 3 → ℝ := fun i => pdir i / B i
  have mu02 := (SrIval.mem_divInt (SrIval.mem_add hu0 hu2) h1).2
  have mu14 := (SrIval.mem_divInt hu1 h2).2
  have mh : (SrIval.sub u02 u14).mem h := by simpa [h] using SrIval.mem_sub mu02 mu14
  have mg : gI.mem g := by simpa [g] using (SrIval.mem_divInt (SrIval.mem_sub hu2 hu0) h3).2
  have ma : aI.mem a := (SrIval.mem_div mg mh h4).2
  have ma2 := (SrIval.mem_divInt ma h5).2
  have mR : (SrIval.sub u1I g2hI).mem R := SrIval.mem_sub hu1 (SrIval.mem_div (SrIval.mem_sq mg) mh h6).2
  have mhd := srBetaI_sound (x := ![-1 / 2, 1, -1 / 2]) (by simpa [neg_div] using SrIval.mem_neg SrIval.mem_half)
    SrIval.mem_one (by simpa [neg_div] using SrIval.mem_neg SrIval.mem_half) ht0 ht1 ht2 h7
  have mpd := srBetaI_sound (x := P) (by simpa [P] using SrIval.mem_add (SrIval.mem_ofInt (-1)) ma2)
    (by simpa [P] using SrIval.mem_neg ma) (by simpa [P] using SrIval.mem_add SrIval.mem_one ma2) ht0 ht1 ht2 h8
  have mhs0 := (SrIval.mem_div mhd.1 hB0 h9).2; have mhs1 := (SrIval.mem_div mhd.2.1 hB1 h10).2; have mhs2 := (SrIval.mem_div mhd.2.2 hB2 h11).2
  have mps0 := (SrIval.mem_div mpd.1 hB0 h12).2; have mps1 := (SrIval.mem_div mpd.2.1 hB1 h13).2; have mps2 := (SrIval.mem_div mpd.2.2 hB2 h14).2
  have mM : MI.mem MI.loVal := by simp [SrIval.mem, MI, SrIval.posMax3, SrIval.loVal, srTick_real_pos.ne']
  have mr : rI.mem rI.loVal := by simp [SrIval.mem, rI, SrIval.posMax3, SrIval.loVal, srTick_real_pos.ne']
  have mA : AI.mem AI.loVal := by simp [SrIval.mem, AI, SrIval.posMax3, SrIval.loVal, srTick_real_pos.ne']
  have mb : bI.mem bI.loVal := by simp [SrIval.mem, bI, SrIval.posMax3, SrIval.loVal, srTick_real_pos.ne']
  set M := MI.loVal; set r := rI.loVal; set A := AI.loVal; set b := bI.loVal
  set q := 1 + (1 / 10 : ℝ) * A; set den := h - C_hi * r * M
  set vl := -C_hi * (r + M * q) / den; set vh := C_hi * (M + r * q) / den
  have mq : qI.mem q := SrIval.mem_add SrIval.mem_one (SrIval.mem_mul srStep100_mem mA)
  have mden : denI.mem den := SrIval.mem_sub mh (SrIval.mem_mul (SrIval.mem_mul hC mr) mM)
  have hvl := SrIval.mem_div (SrIval.mem_mul (SrIval.mem_neg hC) (SrIval.mem_add mr (SrIval.mem_mul mM mq))) mden h15
  have hden_pos : 0 < den := hvl.1
  have mvl : vlI.mem vl := by simpa [vl] using hvl.2
  have mvh : vhI.mem vh := (SrIval.mem_div (SrIval.mem_mul hC (SrIval.mem_add mM (SrIval.mem_mul mr mq))) mden h16).2
  set pm2I := SrIval.posMax2 (SrIval.mul (SrIval.neg rI) vlI) (SrIval.mul MI vhI)
  have mpm2 : pm2I.mem pm2I.loVal := by simp [SrIval.mem, pm2I, SrIval.posMax2, SrIval.loVal, srTick_real_pos.ne']
  set cap_hi := C_hi * (q + pm2I.loVal)
  have hcap_le : C_hi * (q + max 0 (max (-r * vl) (M * vh))) ≤ cap_hi :=
    mul_le_mul_of_nonneg_left (by
      have h1' := max_le (SrIval.posMax2_nonneg (SrIval.mul (SrIval.neg rI) vlI) (SrIval.mul MI vhI))
        (max_le (SrIval.posMax2_ge_left (SrIval.mem_mul (SrIval.mem_neg mr) mvl))
                (SrIval.posMax2_ge_right (SrIval.mem_mul mM mvh)))
      linarith) hC0
  have mcap : capI.mem cap_hi := SrIval.mem_mul hC (SrIval.mem_add mq mpm2)
  have mz2 : z2I.mem (R - (A * C_hi + b * cap_hi) / (1 / 10 : ℝ)) :=
    SrIval.mem_sub mR (SrIval.mem_div (SrIval.mem_add (SrIval.mem_mul mA hC) (SrIval.mem_mul mb mcap)) srStep100_mem h17).2
  have sz := srSqrtLo_sound mz2 h18
  have hb0 : 0 ≤ b := SrIval.posMax3_nonneg _ _ _
  have hz2_le : zI.loVal ^ 2 ≤ R - (A * C_hi + b * (C_hi * (q + max 0 (max (-r * vl) (M * vh))))) / (1 / 10 : ℝ) := by
    have : (A * C_hi + b * (C_hi * (q + max 0 (max (-r * vl) (M * vh))))) / (1 / 10 : ℝ) ≤
        (A * C_hi + b * cap_hi) / (1 / 10 : ℝ) := by
      apply div_le_div_of_nonneg_right _ (by norm_num); nlinarith
    linarith [sz.2.2]
  have mell_min : (SrIval.minLo2 s0I s2I).mem (SrIval.minLo2 s0I s2I).loVal := by
    simp [SrIval.mem, SrIval.minLo2, SrIval.loVal, srTick_real_pos.ne']
  set ell_lo := (SrIval.minLo2 s0I s2I).loVal - (245 : ℝ) / 1000
  have hell_le : ell_lo ≤ min (s 0) (s 2) - 245 / 1000 :=
    sub_le_sub_right (le_min (SrIval.minLo2_le_left hs0) (SrIval.minLo2_le_right hs2)) _
  have mell : ellI.mem ell_lo := SrIval.mem_sub mell_min SrIval.mem_cut
  have hs1_lt_ell : s 1 < 2 * ell_lo := by
    have := SrIval.pos_of_lo_pos (SrIval.mem_sub (SrIval.mem_mulInt mell) hs1) hell; push_cast at this; linarith
  have hell_pos : 0 < ell_lo := by linarith
  have ms1q : s1qI.mem (s 1 ^ 2 / (4 * ell_lo ^ 2)) := by
    simpa [Int.cast_ofNat] using (SrIval.mem_div (SrIval.mem_sq hs1) (SrIval.mem_mulInt (n := 4) (SrIval.mem_sq mell)) h19).2
  have scos := srSqrtLo_sound (SrIval.mem_sub SrIval.mem_one ms1q) h20
  have hcos_le : cosI.loVal ^ 2 ≤ 1 - s 1 ^ 2 / (4 * (min (s 0) (s 2) - 245 / 1000) ^ 2) := by
    have hsq : 4 * ell_lo ^ 2 ≤ 4 * (min (s 0) (s 2) - 245 / 1000) ^ 2 := by nlinarith
    have := div_le_div_of_nonneg_left (sq_nonneg (s 1)) (by positivity) hsq
    linarith [scos.2.2]
  have mlow1 := (SrIval.mem_div (SrIval.mem_mul (by simpa using SrIval.mem_mulInt (n := 2) sz.1) scos.1) SrIval.mem_piHi h21).2
  have mlow2 := (SrIval.mem_div mlow1 hs1 h22).2
  have ha_0 : 0 < low2I.lower.loVal := SrIval.pos_of_lo_pos SrIval.mem_lower hlowb.1
  have ha_1 : low2I.lower.loVal < 1 := SrIval.lt_one_of_hi_lt SrIval.mem_lower hlowb.2
  have ha_le22 : low2I.lower.loVal ≤ 2 * zI.loVal * cosI.loVal / ((22 : ℝ) / 7) / s 1 := by
    simpa [SrIval.lower, SrIval.loVal] using SrIval.mem_loVal_le mlow2
  have hz_pos : 0 < zI.loVal := by
    by_contra hle; push_neg at hle
    have : zI.loVal = 0 := le_antisymm hle sz.2.1; rw [this] at ha_le22; simp at ha_le22; linarith
  have hcos_pos : 0 < cosI.loVal := by
    by_contra hle; push_neg at hle
    have : cosI.loVal = 0 := le_antisymm hle scos.2.1; rw [this] at ha_le22; simp at ha_le22; linarith
  have ha_lepi : low2I.lower.loVal ≤ 2 * zI.loVal * cosI.loVal / (Real.pi * s 1) := by
    have h1' : 2 * zI.loVal * cosI.loVal / ((22 : ℝ) / 7) / s 1 = 2 * zI.loVal * cosI.loVal / ((22 : ℝ) / 7 * s 1) := by rw [div_div]
    have h2' : 2 * zI.loVal * cosI.loVal / ((22 : ℝ) / 7 * s 1) ≤ 2 * zI.loVal * cosI.loVal / (Real.pi * s 1) :=
      div_le_div_of_nonneg_left (by positivity) (mul_pos Real.pi_pos hs1p) (by nlinarith [SrIval.pi_lt_22_div_7])
    linarith
  have mrat1 := (SrIval.mem_div SrIval.mem_piHi (by simpa using SrIval.mem_mulInt (n := 2) (SrIval.mem_sq scos.1)) h23).2
  have hU_ge : Real.pi / (2 * cosI.loVal ^ 2) ≤ rat1I.upper.loVal := by
    have h1' : Real.pi / (2 * cosI.loVal ^ 2) ≤ (22 : ℝ) / 7 / (2 * cosI.loVal ^ 2) :=
      div_le_div_of_nonneg_right SrIval.pi_lt_22_div_7.le (by positivity)
    have h2' : (22 : ℝ) / 7 / (2 * cosI.loVal ^ 2) ≤ rat1I.hiVal := SrIval.mem_le_hiVal mrat1
    simpa [SrIval.upper, SrIval.loVal, SrIval.hiVal] using h1'.trans h2'
  have mprod : (SrIval.mul (SrIval.mul (SrIval.mul eI t0I) t1I) t2I).mem (e * t 0 * t 1 * t 2) :=
    SrIval.mem_mul (SrIval.mem_mul (SrIval.mem_mul he ht0) ht1) ht2
  have mvmid : vmidI.mem ((vl + vh) / 2) := (SrIval.mem_divInt (SrIval.mem_add mvl mvh) h24).2
  have hhs_le : ∀ i : Fin 3, hs i ≤ M := fun i => by
    fin_cases i; exact SrIval.posMax3_ge_0 mhs0; exact SrIval.posMax3_ge_1 mhs1; exact SrIval.posMax3_ge_2 mhs2
  have hnhs_le : ∀ i : Fin 3, -hs i ≤ r := fun i => by
    fin_cases i; exact SrIval.posMax3_ge_0 (SrIval.mem_neg mhs0); exact SrIval.posMax3_ge_1 (SrIval.mem_neg mhs1); exact SrIval.posMax3_ge_2 (SrIval.mem_neg mhs2)
  have hps_le : ∀ i : Fin 3, ps i ≤ A := fun i => by
    fin_cases i; exact SrIval.posMax3_ge_0 mps0; exact SrIval.posMax3_ge_1 mps1; exact SrIval.posMax3_ge_2 mps2
  have hnps_le : ∀ i : Fin 3, -ps i ≤ b := fun i => by
    fin_cases i; exact SrIval.posMax3_ge_0 (SrIval.mem_neg mps0); exact SrIval.posMax3_ge_1 (SrIval.mem_neg mps1); exact SrIval.posMax3_ge_2 (SrIval.mem_neg mps2)
  refine ⟨M, r, A, b, vl, vh, zI.loVal, cosI.loVal, low2I.lower.loVal, rat1I.upper.loVal,
    SrIval.posMax3_nonneg _ _ _, hhs_le, SrIval.posMax3_nonneg _ _ _, hnhs_le,
    SrIval.posMax3_nonneg _ _ _, hps_le, hb0, hnps_le,
    hden_pos, rfl, rfl, hz_pos, hz2_le, by linarith, hcos_pos, hcos_le, ha_0, ha_1, ha_lepi, hU_ge,
    fun v hv => ?_⟩
  rcases le_total v ((vl + vh) / 2) with hv0 | hv1
  · exact ⟨off0, srCheckGroup_sound (s := s) (t := t) (B := B) (pdir := pdir) (hdir := hdir) (ps := ps) (hs := hs)
      hs0 hs1 hs2 he ht0 ht1 ht2 hB0 hB1 hB2 hBp mpd.1 mpd.2.1 mpd.2.2
      mhd.1 mhd.2.1 mhd.2.2 mps0 mps1 mps2 mhs0 mhs1 mhs2 hC hC0 SrIval.mem_lower
      (by simpa [SrIval.upper, SrIval.loVal, SrIval.hiVal] using SrIval.mem_upper (I := rat1I))
      mprod (SrIval.mem_span_Icc mvl mvmid ⟨hv.1, hv0⟩) ho0 hchk.1⟩
  · exact ⟨off1, srCheckGroup_sound (s := s) (t := t) (B := B) (pdir := pdir) (hdir := hdir) (ps := ps) (hs := hs)
      hs0 hs1 hs2 he ht0 ht1 ht2 hB0 hB1 hB2 hBp mpd.1 mpd.2.1 mpd.2.2
      mhd.1 mhd.2.1 mhd.2.2 mps0 mps1 mps2 mhs0 mhs1 mhs2 hC hC0 SrIval.mem_lower
      (by simpa [SrIval.upper, SrIval.loVal, SrIval.hiVal] using SrIval.mem_upper (I := rat1I))
      mprod (SrIval.mem_span_Icc mvmid mvh ⟨hv1, hv.2⟩) ho1 hchk.2⟩

private def srUses012 : E → Bool
  | E.const _ => true | E.var k => decide (k < 3)
  | E.add a b | E.sub a b | E.mul a b => srUses012 a && srUses012 b

private lemma srEval_congr3 (e : E) (he : srUses012 e = true) {f g : ℕ → ℝ}
    (h0 : f 0 = g 0) (h1 : f 1 = g 1) (h2 : f 2 = g 2) : e.eval f = e.eval g := by
  induction e with
  | const c => rfl
  | var k => simp only [srUses012, decide_eq_true_eq] at he; rcases k with _ | _ | _ | k <;> [exact h0; exact h1; exact h2; omega]
  | add a b ha hb => simp only [srUses012, Bool.and_eq_true] at he; simp [E.eval, ha he.1, hb he.2]
  | sub a b ha hb => simp only [srUses012, Bool.and_eq_true] at he; simp [E.eval, ha he.1, hb he.2]
  | mul a b ha hb => simp only [srUses012, Bool.and_eq_true] at he; simp [E.eval, ha he.1, hb he.2]

private lemma srOffOfNat_mem (n : ℕ) : ∃ off : ℝ, (srOffOfNat n).mem off := by
  unfold srOffOfNat; split <;> exact ⟨_, SrIval.mem_ofDiv (by decide)⟩

theorem srCheckContactCellWit_sound (V : Cone) (w : ℕ)
    (h : srCheckContactCellWit V w = true) (u : ℕ → ℝ) (hu : ∀ k, 0 ≤ u k)
    (hz0 : 0 < zr u V 0) (hz1 : 0 < zr u V 1) (hz2 : 0 < zr u V 2) :
    SrContactCellOK (zr u V 0) (zr u V 1) (zr u V 2) := by
  set z0 := zr u V 0; set z1 := zr u V 1; set z2 := zr u V 2
  let σ : ℕ → ℝ := fun k => match k with | 0 => z0 | 1 => z1 | 2 => z2 | _ => 0
  have hc : ∀ e : E, srUses012 e = true → e.eval (zr u V) = e.eval σ := fun e he => srEval_congr3 e he rfl rfl rfl
  have hdel : 0 < delta.eval (zr u V) := by
    have : delta.eval (zr u V) = (z1 + z2) * (z2 + z0) * (z0 + z1) := by simp only [delta, Zs, z, E.eval, z0, z1, z2]; ring
    rw [this]; positivity
  have hrI0 : 0 < (rI 0).eval (zr u V) := by simp [rI, Rr, Zs, z, E.eval]; nlinarith
  have hrI1 : 0 < (rI 1).eval (zr u V) := by simp [rI, Rr, Zs, z, E.eval]; nlinarith
  have hrI2 : 0 < (rI 2).eval (zr u V) := by simp [rI, Rr, Zs, z, E.eval]; nlinarith
  have hr3 : 0 < r3.eval (zr u V) := by simp [r3, E.eval]; positivity
  have hmSum : 0 < srMsumE.eval (zr u V) := by simp [srMsumE, srM0E, srM1E, srM2E, z, E.eval, srTau0, srTau1, srTau2]; positivity
  have hBDen : 0 < srBDenE.eval (zr u V) := by simp [srBDenE, E.eval]; positivity
  have hU0D : 0 < srU0DE.eval (zr u V) := by simp [srU0DE, srU12E, Ck.sq, E.eval]; positivity
  have hU1D : 0 < srU1DE.eval (zr u V) := by simp [srU1DE, srU20E, Ck.sq, E.eval]; positivity
  have hU2D : 0 < srU2DE.eval (zr u V) := by simp [srU2DE, srU01E, Ck.sq, E.eval]; positivity
  have hFac : 0 < srFactorE.eval (zr u V) := by
    have ht : (0 : ℝ) < (srPrimPar.t : ℝ) := by norm_num [srPrimPar, srPR, srPM, srPD]
    have hq : (0 : ℝ) < (srPrimPar.q : ℝ) := by norm_num [srPrimPar, srPR, srPD]
    have hp : (0 : ℝ) < (srPrimPar.p : ℝ) := by norm_num [srPrimPar, srPM]
    have hm0 : (0 : ℝ) < srM0E.eval (zr u V) := by simp [srM0E, z, E.eval, srTau0]; positivity
    have hm1 : (0 : ℝ) < srM1E.eval (zr u V) := by simp [srM1E, z, E.eval, srTau1]; positivity
    have hm2 : (0 : ℝ) < srM2E.eval (zr u V) := by simp [srM2E, z, E.eval, srTau2]; positivity
    simp only [srFactorE, E.eval]; push_cast; positivity
  have hMult : 0 < srMultE.eval (zr u V) := by simp [srMultE, Ck.sq, E.eval]; positivity
  unfold srCheckContactCellWit at h; dsimp only at h
  simp only [srEvalDeg3_eq, srEvalDeg7_eq, srEvalDeg10_eq, srEvalSlackMult_eq] at h
  split_ifs at h with h3 hse h7 hB h10 h16 <;> try exact absurd h (by decide)
  simp only [Bool.not_eq_true', Bool.and_eq_false_iff, Bool.or_eq_true, decide_eq_true_eq, not_or, not_and, not_le, Bool.not_eq_false] at h3 hse h7 hB h10 h16
  set s : Fin 3 → ℝ := fun a => (S a).eval σ / delta.eval σ
  set e : ℝ := e2.eval σ / delta.eval σ; set t : Fin 3 → ℝ := fun a => 2 * s a - e
  set B : Fin 3 → ℝ := ![srB0E.eval σ / srBDenE.eval σ, srB1E.eval σ / srBDenE.eval σ, srB2E.eval σ / srBDenE.eval σ]
  set uv : Fin 3 → ℝ := ![srU0NE.eval σ / srU0DE.eval σ, srU1NE.eval σ / srU1DE.eval σ, srU2NE.eval σ / srU2DE.eval σ]
  rw [srBias16_eq _ (by omega)] at h3; rw [srBias64_eq _ (by omega)] at h7
  rw [srBias121_eq _ (by omega)] at h10; rw [srBias289_eq _ (by omega)] at h16
  have ms0 := srCheckRat8_sound 4 _ 3 (by omega) (by decide) V (S 0) delta (by decide) (by decide) _ _ h3.1.1.1 u hu hdel
  have ms1 := srCheckRat8_sound 4 _ 3 (by omega) (by decide) V (S 1) delta (by decide) (by decide) _ _ h3.1.1.2 u hu hdel
  have ms2 := srCheckRat8_sound 4 _ 3 (by omega) (by decide) V (S 2) delta (by decide) (by decide) _ _ h3.1.2 u hu hdel
  have me := srCheckRat8_sound 4 _ 3 (by omega) (by decide) V e2 delta (by decide) (by decide) _ _ h3.2 u hu hdel
  rw [hc (S 0) (by decide), hc delta (by decide)] at ms0; rw [hc (S 1) (by decide), hc delta (by decide)] at ms1
  rw [hc (S 2) (by decide), hc delta (by decide)] at ms2; rw [hc e2 (by decide), hc delta (by decide)] at me
  have mB0 := srCheckRat8_sound 8 _ 7 (by omega) (by decide) V srB0E srBDenE (by decide) (by decide) _ _ h7.1.1 u hu hBDen
  have mB1 := srCheckRat8_sound 8 _ 7 (by omega) (by decide) V srB1E srBDenE (by decide) (by decide) _ _ h7.1.2 u hu hBDen
  have mB2 := srCheckRat8_sound 8 _ 7 (by omega) (by decide) V srB2E srBDenE (by decide) (by decide) _ _ h7.2 u hu hBDen
  rw [hc srB0E (by decide), hc srBDenE (by decide)] at mB0; rw [hc srB1E (by decide), hc srBDenE (by decide)] at mB1
  rw [hc srB2E (by decide), hc srBDenE (by decide)] at mB2
  have mu0 := srCheckRat8_sound 11 _ 10 (by omega) (by decide) V srU0NE srU0DE (by decide) (by decide) _ _ h10.1.1 u hu hU0D
  have mu1 := srCheckRat8_sound 11 _ 10 (by omega) (by decide) V srU1NE srU1DE (by decide) (by decide) _ _ h10.1.2 u hu hU1D
  have mu2 := srCheckRat8_sound 11 _ 10 (by omega) (by decide) V srU2NE srU2DE (by decide) (by decide) _ _ h10.2 u hu hU2D
  rw [hc srU0NE (by decide), hc srU0DE (by decide)] at mu0; rw [hc srU1NE (by decide), hc srU1DE (by decide)] at mu1
  rw [hc srU2NE (by decide), hc srU2DE (by decide)] at mu2
  have hSl := srCheckSlack8_sound _ (by omega) V _ h16 u hu hMult
  rw [hc srSlackE (by decide), hc srMultE (by decide)] at hSl
  have he_pos : 0 < e := SrIval.pos_of_lo_pos me hse.1.1.1
  have hes : ∀ i : Fin 3, e < s i := fun i => by
    fin_cases i
    · linarith [SrIval.pos_of_lo_pos (SrIval.mem_sub ms0 me) hse.1.1.2]
    · linarith [SrIval.pos_of_lo_pos (SrIval.mem_sub ms1 me) hse.1.2]
    · linarith [SrIval.pos_of_lo_pos (SrIval.mem_sub ms2 me) hse.2]
  have hBp : ∀ i : Fin 3, 0 < B i := fun i => by
    fin_cases i
    · exact SrIval.pos_of_lo_pos mB0 hB.1.1
    · exact SrIval.pos_of_lo_pos mB1 hB.1.2
    · exact SrIval.pos_of_lo_pos mB2 hB.2
  have mt0 := SrIval.mem_sub (by simpa [Int.cast_ofNat] using SrIval.mem_mulInt (n := 2) ms0) me
  have mt1 := SrIval.mem_sub (by simpa [Int.cast_ofNat] using SrIval.mem_mulInt (n := 2) ms1) me
  have mt2 := SrIval.mem_sub (by simpa [Int.cast_ofNat] using SrIval.mem_mulInt (n := 2) ms2) me
  set cHi8 : ℤ := ((w % srUnit8Nat : ℕ) : ℤ)
  have mC : (srIval8 cHi8 cHi8).mem (srIval8 cHi8 cHi8).loVal := by simp [SrIval.mem, srIval8, SrIval.loVal, srTick_real_pos.ne']
  have hC0 : 0 ≤ (srIval8 cHi8 cHi8).loVal := by
    simp only [SrIval.loVal, srIval8, srScale6, cHi8]; exact div_nonneg (by push_cast; exact mul_nonneg (Nat.cast_nonneg _) (by norm_num)) srTick_real_pos.le
  obtain ⟨off0, ho0⟩ := srOffOfNat_mem _; obtain ⟨off1, ho1⟩ := srOffOfNat_mem _
  obtain ⟨M, r, A, b, vl, vh, z_lo, cos_lo, a_, Uhi, rest⟩ :=
    srCheckHorizontal_sound (s := s) (t := t) (B := B) (u := uv) ms0 ms1 ms2 me mt0 mt1 mt2 mu0 mu1 mu2 mB0 mB1 mB2 hBp mC hC0 (lt_trans he_pos (hes 1)) ho0 ho1 h
  exact ⟨he_pos, hes, hBp, (srIval8 cHi8 cHi8).loVal, M, r, A, b, vl, vh, z_lo, cos_lo, a_, Uhi, hC0, hSl, rest⟩

/-! ## §3. Cone-Bisection Tree Cover and Leaf Soundness -/

/-- Membership of `(z0, z1, z2)` in the simplicial cone generated by `C : SrCone`. -/
def SrInCone (C : SrCone) (z0 z1 z2 : ℝ) : Prop :=
  ∃ u : ℕ → ℝ, (∀ k, 0 ≤ u k) ∧ zr u C.toCone 0 = z0 ∧ zr u C.toCone 1 = z1 ∧ zr u C.toCone 2 = z2

lemma srConeSplit01_cover {C : SrCone} {z0 z1 z2 : ℝ} (h : SrInCone C z0 z1 z2) :
    SrInCone (srConeSplit01 C) z0 z1 z2 ∨ SrInCone (srConeSplit10 C) z0 z1 z2 := by
  obtain ⟨u, hu, h0, h1, h2⟩ := h
  rcases le_total (u 1) (u 0) with hle | hle
  · left; refine ⟨fun k => match k with | 0 => (u 0 - u 1) / 2 | 1 => u 1 | 2 => u 2 / 2 | _ => 0,
      fun k => by rcases k with _ | _ | _ | k <;> simp <;> linarith [hu 0, hu 1, hu 2], ?_, ?_, ?_⟩ <;>
      · simp [zr, SrCone.toCone, srConeSplit01] at h0 h1 h2 ⊢; push_cast; linarith
  · right; refine ⟨fun k => match k with | 0 => u 0 | 1 => (u 1 - u 0) / 2 | 2 => u 2 / 2 | _ => 0,
      fun k => by rcases k with _ | _ | _ | k <;> simp <;> linarith [hu 0, hu 1, hu 2], ?_, ?_, ?_⟩ <;>
      · simp [zr, SrCone.toCone, srConeSplit10] at h0 h1 h2 ⊢; push_cast; linarith

private lemma srConeSplit12_cover {C : SrCone} {z0 z1 z2 : ℝ} (h : SrInCone C z0 z1 z2) :
    SrInCone (srConeSplit12 C) z0 z1 z2 ∨ SrInCone (srConeSplit21 C) z0 z1 z2 := by
  obtain ⟨u, hu, h0, h1, h2⟩ := h
  rcases le_total (u 2) (u 1) with hle | hle
  · left; refine ⟨fun k => match k with | 0 => u 0 / 2 | 1 => (u 1 - u 2) / 2 | 2 => u 2 | _ => 0,
      fun k => by rcases k with _ | _ | _ | k <;> simp <;> linarith [hu 0, hu 1, hu 2], ?_, ?_, ?_⟩ <;>
      · simp [zr, SrCone.toCone, srConeSplit12] at h0 h1 h2 ⊢; push_cast; linarith
  · right; refine ⟨fun k => match k with | 0 => u 0 / 2 | 1 => u 1 | 2 => (u 2 - u 1) / 2 | _ => 0,
      fun k => by rcases k with _ | _ | _ | k <;> simp <;> linarith [hu 0, hu 1, hu 2], ?_, ?_, ?_⟩ <;>
      · simp [zr, SrCone.toCone, srConeSplit21] at h0 h1 h2 ⊢; push_cast; linarith

private lemma srConeSplit20_cover {C : SrCone} {z0 z1 z2 : ℝ} (h : SrInCone C z0 z1 z2) :
    SrInCone (srConeSplit20 C) z0 z1 z2 ∨ SrInCone (srConeSplit02 C) z0 z1 z2 := by
  obtain ⟨u, hu, h0, h1, h2⟩ := h
  rcases le_total (u 0) (u 2) with hle | hle
  · left; refine ⟨fun k => match k with | 0 => u 0 | 1 => u 1 / 2 | 2 => (u 2 - u 0) / 2 | _ => 0,
      fun k => by rcases k with _ | _ | _ | k <;> simp <;> linarith [hu 0, hu 1, hu 2], ?_, ?_, ?_⟩ <;>
      · simp [zr, SrCone.toCone, srConeSplit20] at h0 h1 h2 ⊢; push_cast; linarith
  · right; refine ⟨fun k => match k with | 0 => (u 0 - u 2) / 2 | 1 => u 1 / 2 | 2 => u 2 | _ => 0,
      fun k => by rcases k with _ | _ | _ | k <;> simp <;> linarith [hu 0, hu 1, hu 2], ?_, ?_, ?_⟩ <;>
      · simp [zr, SrCone.toCone, srConeSplit02] at h0 h1 h2 ⊢; push_cast; linarith

theorem srCollectLeaves_cover : ∀ (fuel : ℕ) (ops ws : List ℕ) (C : SrCone)
    (ls : List SrLeaf) (r w' : List ℕ),
    srCollectLeaves fuel ops ws C = some (ls, r, w') →
    ∀ z0 z1 z2 : ℝ, SrInCone C z0 z1 z2 → ∃ l ∈ ls, SrInCone l.1 z0 z1 z2
  | 0, _, _, _, _, _, _, h => by simp [srCollectLeaves] at h
  | _ + 1, [], _, _, _, _, _, h => by simp [srCollectLeaves] at h
  | fuel + 1, 0 :: rest, ws, C, ls, r, w', h => by
      simp only [srCollectLeaves, bind, Option.bind] at h
      rcases h1 : srCollectLeaves fuel rest ws (srConeSplit01 C) with _ | ⟨l1, r1, w1⟩ <;> simp [h1] at h
      rcases h2 : srCollectLeaves fuel r1 w1 (srConeSplit10 C) with _ | ⟨l2, r2, w2⟩ <;> simp [h2] at h
      rcases h with ⟨rfl, rfl, rfl⟩; intro z0 z1 z2 hz
      rcases srConeSplit01_cover hz with hz1 | hz2
      · exact let ⟨l, hl, hc⟩ := srCollectLeaves_cover fuel rest ws _ l1 r1 w1 h1 z0 z1 z2 hz1; ⟨l, List.mem_append_left _ hl, hc⟩
      · exact let ⟨l, hl, hc⟩ := srCollectLeaves_cover fuel r1 w1 _ l2 r2 w2 h2 z0 z1 z2 hz2; ⟨l, List.mem_append_right _ hl, hc⟩
  | fuel + 1, 1 :: rest, ws, C, ls, r, w', h => by
      simp only [srCollectLeaves, bind, Option.bind] at h
      rcases h1 : srCollectLeaves fuel rest ws (srConeSplit12 C) with _ | ⟨l1, r1, w1⟩ <;> simp [h1] at h
      rcases h2 : srCollectLeaves fuel r1 w1 (srConeSplit21 C) with _ | ⟨l2, r2, w2⟩ <;> simp [h2] at h
      rcases h with ⟨rfl, rfl, rfl⟩; intro z0 z1 z2 hz
      rcases srConeSplit12_cover hz with hz1 | hz2
      · exact let ⟨l, hl, hc⟩ := srCollectLeaves_cover fuel rest ws _ l1 r1 w1 h1 z0 z1 z2 hz1; ⟨l, List.mem_append_left _ hl, hc⟩
      · exact let ⟨l, hl, hc⟩ := srCollectLeaves_cover fuel r1 w1 _ l2 r2 w2 h2 z0 z1 z2 hz2; ⟨l, List.mem_append_right _ hl, hc⟩
  | fuel + 1, 2 :: rest, ws, C, ls, r, w', h => by
      simp only [srCollectLeaves, bind, Option.bind] at h
      rcases h1 : srCollectLeaves fuel rest ws (srConeSplit20 C) with _ | ⟨l1, r1, w1⟩ <;> simp [h1] at h
      rcases h2 : srCollectLeaves fuel r1 w1 (srConeSplit02 C) with _ | ⟨l2, r2, w2⟩ <;> simp [h2] at h
      rcases h with ⟨rfl, rfl, rfl⟩; intro z0 z1 z2 hz
      rcases srConeSplit20_cover hz with hz1 | hz2
      · exact let ⟨l, hl, hc⟩ := srCollectLeaves_cover fuel rest ws _ l1 r1 w1 h1 z0 z1 z2 hz1; ⟨l, List.mem_append_left _ hl, hc⟩
      · exact let ⟨l, hl, hc⟩ := srCollectLeaves_cover fuel r1 w1 _ l2 r2 w2 h2 z0 z1 z2 hz2; ⟨l, List.mem_append_right _ hl, hc⟩
  | _ + 1, 3 :: rest, ws, C, ls, r, w', h => by
      simp only [srCollectLeaves, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl⟩; exact fun z0 z1 z2 hz => ⟨(C, none), by simp, hz⟩
  | _ + 1, (_ + 4) :: rest, w :: ws, C, ls, r, w', h => by
      simp only [srCollectLeaves, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl⟩; exact fun z0 z1 z2 hz => ⟨(C, some w), by simp, hz⟩
  | _ + 1, (_ + 4) :: _, [], _, _, _, _, h => by simp [srCollectLeaves] at h

theorem srCheckLeaf_sound (l : SrLeaf) (hl : srCheckLeaf l = true)
    {z0 z1 z2 : ℝ} (h0 : 0 < z0) (h1 : 0 < z1) (h2 : 0 < z2) (hc : SrInCone l.1 z0 z1 z2) :
    0 ≤ fMass z0 z1 z2 srPrimaryAxes (srTau0 * z0) (srTau1 * z1) (srTau2 * z2) ∨
    SrContactCellOK z0 z1 z2 := by
  obtain ⟨u, hu, hz0, hz1, hz2⟩ := hc
  rcases l with ⟨C, _ | w⟩
  · left
    have hnn := srFastPlainOK_sound C.toCone hl u hu
    have hden : ((2 * srPC : ℤ) : ℝ) ≠ 0 := by norm_num [srPC]
    rw [srSlackE, massFanE_real srPrimPar_matches hden, hz0, hz1, hz2] at hnn
    exact (mul_nonneg_iff_of_pos_left (by positivity : (0 : ℝ) < ((2 * srPC : ℤ) : ℝ) ^ 2)).mp hnn
  · right
    have hok := srCheckContactCellWit_sound C.toCone w hl u hu (by linarith) (by linarith) (by linarith)
    simpa [hz0, hz1, hz2] using hok

end Modular
end APSPResearch

end
end

section

@[expose] public section


/-!
# Stage 1 Primary Contact-Geometry Certificate Replay (ModSrContactCert)

- `srPrimary_fJ_nonneg` (from `ModSrContactCheck`): `0 ≤ fJ z0 z1 z2 srPrimaryAxes` on the open simplex.
- `srPrimary_leaves_ok`: every leaf of the 420-leaf bisection tree passes `srCheckLeaf`.
- `srPrimary_contact_cert_ok`: for every positive triple `(z0, z1, z2)`, both
  `0 ≤ fJ z0 z1 z2 srPrimaryAxes` AND either the ordinary variance test
  `0 ≤ fMass z0 z1 z2 srPrimaryAxes (srTau0 * z0) (srTau1 * z1) (srTau2 * z2)` holds OR
  `SrContactCellOK z0 z1 z2` holds (discharging all real-number hypotheses of
  `ModSrContactGeom`, `ModSrContactCorner`, and `ModSrContactGeom2`).
-/

namespace APSPResearch
namespace Modular

open SrIval Ck SrPriceFan

/-! ## §1. Stage 1 Primary Certificate Tree & Packed 8-Digit Outward Witnesses -/

def srPrimaryTreeOps : List ℕ := [
  2,1,0,2,3,0,2,3,0,2,3,0,3,3,3,3,3,2,3,0,3,3,0,2,1,3,2,1,3,2,1,0,3,1,3,3,3,3,3,3,1,3,2,1,3,
  2,1,3,2,1,0,3,1,0,4,3,3,3,2,1,0,2,2,1,0,2,2,6,0,4,6,0,6,1,0,4,6,4,1,0,2,4,6,4,2,4,0,4,4,2,
  1,0,4,4,4,0,4,1,4,4,0,2,1,0,2,6,0,4,6,1,0,2,6,0,6,6,1,0,2,6,0,6,6,1,0,6,6,6,2,6,0,6,6,2,1,
  0,6,6,6,0,6,1,6,6,2,1,0,4,4,4,0,4,1,4,4,0,2,1,0,4,6,4,0,4,1,6,4,1,0,2,1,0,6,1,0,6,6,6,6,0,
  6,1,0,6,1,6,6,6,1,0,2,1,0,6,6,6,0,6,1,6,6,1,0,6,1,6,6,2,1,6,6,6,2,1,0,6,6,6,2,1,6,6,6,2,1,
  6,4,6,1,0,2,1,0,6,4,6,0,2,1,6,6,0,6,1,6,6,1,4,6,1,4,2,1,4,4,4,2,1,0,2,6,6,1,6,6,2,4,4,2,1,
  0,6,6,2,6,6,0,2,1,6,6,0,2,6,6,6,1,6,2,6,6,0,2,2,1,0,2,6,6,1,0,8,6,8,2,1,0,4,6,4,0,4,1,6,4,
  0,6,1,0,6,1,6,6,6,0,4,1,0,4,1,6,6,6,1,0,2,2,1,0,2,6,0,2,6,0,6,6,6,6,2,1,0,2,6,6,6,2,6,0,6,
  6,0,2,1,0,6,6,6,0,6,1,6,6,1,6,2,6,6,0,2,1,0,8,6,2,1,8,6,0,6,8,0,2,8,8,1,6,8,1,6,2,1,6,2,1,
  6,6,6,6,0,2,2,1,8,8,8,8,1,6,2,1,6,8,6,1,4,2,1,6,2,1,6,6,6,6,2,1,0,2,2,1,0,6,1,0,6,6,6,6,0,
  6,1,0,6,1,6,6,6,0,6,1,0,6,1,8,6,6,1,0,2,2,1,0,6,6,6,0,2,6,0,6,6,1,0,6,6,6,0,2,2,6,0,6,6,0,
  6,1,6,6,1,0,6,1,6,6,2,1,6,6,6,1,0,2,6,0,6,6,1,6,6,2,1,0,6,6,6,0,2,6,6,1,6,6,2,1,0,6,1,6,6,
  6,0,2,1,0,6,6,6,0,6,1,6,6,1,0,6,6,2,6,6,2,1,0,4,6,4,0,8,1,6,6,0,2,1,0,8,1,0,6,8,2,1,8,6,8,
  2,1,8,6,8,0,2,1,6,6,8,1,0,8,1,8,8,2,8,6,1,0,2,1,0,2,2,8,8,0,6,8,1,0,6,6,2,1,6,6,6,2,1,0,6,
  1,6,6,2,8,6,0,8,1,6,8,0,2,1,8,8,8,1,0,8,1,6,8,2,1,6,8,8,1,0,2,1,0,6,6,2,1,6,6,6,0,2,6,6,1,
  6,6,1,6,2,1,6,2,6,6,6,2,1,0,2,1,6,6,6,1,6,2,6,6,2,1,6,8,2,6,0,6,6,2,1,0,2,6,6,6,2,6,0,6,6,
  0,2,6,6,1,6,6,2,1,0,2,1,6,6,8,1,8,2,6,6,2,6,8,2,1,0,2,8,6,8,2,6,8,0,2,8,0,6,8,1,0,8,8,2,6,
  8,1,4,2,1,0,4,4,2,4,4,0,2,4,4,1,4,4,2,3,0,2,1,6,3,20,1,4,2,3,4,0,2,1,3,32,3,1,4,2,1,0,2,1,4,
  8,4,1,4,2,1,6,2,8,6,6,2,1,0,4,1,8,4,4,2,1,8,4,0,4,8,4,3,3
]

def srWits0 : List ℕ := [
  490620504619202603891458029387754997068747184607319817453182539806541274060587010453175303765661158284611419878291428572898245613555555631346938919540239044834300001491,200000000469634124647961703426885033020724940543949061836320616693203422906538625064575770370453803511308150299551482473190161770898679543353993532998028916649349148302500006650,472271794685295503306025031870704974966849405438320504923203659506580380065190470362268003525821148247321461670490299824900843573300720632470826918460549166493300006102,200000000469634124647961703426885033020724952812549310285320616693203659506559643065190470362268003511308150257541482270090161770898679543353993532998028917311389161786400006650,200000000477678254711868903191068029620515043996549749667320524463203873006702621065803790354069503376358146167051419214790581575902235313248030331404620922059529184605300005428,471186904679790403308137031910674987111349528124320571733205049106621275065596420352582203443469148227011461465390223532900454363301210932480302919108209173113700006323,200000000468529564647961703426885033060244958970249310285320616693205049106580113065386240352582203477297150257541482161590084358898679543353993533007205917640729161786400006650,472271794685295503306025031870704987111349528124320524463203873006621275065596420354069503443469148227011461465390299824900843573300720632470826919108209173113700006102,462205604585047003669340035450384896975248629844320699723205696506476414064140670367612503579871154280061522825389731408895148163458377734058789914380579125746300006181,200000000464796184585047003669340034268844931028648757391320699723205943006538625064546760359378103511308154256601502575389867955895148163458377733539934916178659132706600006654,
  459657394523111103918274036647904875739248212342320773623205696506454677063694390367612503579871158145771542565989596713891640863561208334573829913270679103840600005544,467039384596573803664791034187194918575448629844320569663203422906497871064140670370453803608049154280061502795090025576895967123457383033521353915506769125746300006170,465915444622055903545039034226134931028648969751320616693204830406538625064764130360805003511308152282541502575389947056897314073405879033530219916178659143805600006650,465915444596573803664791034226134918575448629844320594313204830406497871064140670367612503593780154280061502795089947056895967123457383033530219915506769125746300006259,479782354733615103183425029549205020404349508664320243033200915606621013064999770373438703571517146202691419579890727970903755533246218131386973920808579171518100004239,474456164670393703418720031801294962885449061836320342303200915606539946064575770373438703637668150299551461857590450726900255753352135432454361917808439148302500005477,481906784744561503180130029490985020404349508664320134613198174406621013064999770376566203571517146202691419579890872211904507253245436231372549920808579171518100003359,479782354722717803187071029549205043996549749667320422983201346006702621065803790357151803376358146167051419214790727970902998233247082731386973922059529184605300004928,473361524670393703418720031834244974966849061836320387313202430206580380064575770370453803540694150299551461670490375554900255753352135432462180918460549148302500005590,479782354722717803187071029549205020404349628853320387313201346006621013065399450363766903540694146185761419579890727970902998233247082731386973920808579178084200004928,
  200000000472827914690312503200124030821335033554949993193320777533206545106724422066626290334599403248268146124231440154490288867900692313250174631960049921526289197514500005864,475593794722996003084450029705005067849150335548320731403206699006786071067244210326315603180202144015451418782790432979902507913196565031425502923293469215262700004448,200000000472827914690312503200124030821335039621250115914320777533206699006745419067044380326315603214142146100121440035990288867900692313250174631960049921839209203903400005864,200000000467677354657885403317500032573694994557349775377320821323207615506673341066422060333135203282579148180831471439689998279898882963303382632765404919507149186220000006725,200000000469031264674067003258600032001235011591549945572320799713207698306704439066733400328982603248268147143971461001190069232899786863276828632501745920390359195071300006365,200000000467677354657885403317500032573694997650649837586320821323207698306683827066631310328982603265400148168111471376689998279898882963303382632765404919667959189468900006725,200000000465118784641767503376820033464734975269749667843320842333208128806647515066318880332416803299803149198021486839289853095897980613329836933164760918505389180633800006943,200000000465788554649818503347108033174994983758749752696320831903208171706663132066475140330337703282579148683931481681089888297898431593316622233033825918946909185053700006852,200000000465118784641767503376820033464734976831249699158320842333208171706652755066423560330337703291185149191491486806889853095897980613329836933164760918586889182271800006943,200000000464176764633732403406637033768194969915949614417320852633208380006642357066267020332060903299803149703851491914889798062897530023343026933298368918227199177855900006998,
  200000000463511244625713103436559034059934963012849561218320862773208380006631938066214980332060903308432150207841497005389763027897079813356192133428798917867849175088100007017,200000000464451744635112303405994033755484969915949614417320842333208128806642357066267020332416803299803149703851491914889818011897630263342879933295451918227199177855900006998,200000000466334474644517303375549033150214980646349667843320812893207615506652656066318880333135203306973149198021481745289927802898180103329545233028079918784599180633800006938,200000000466061374651187703346474033162484983758749752696320821323207916406663132066475140330697403282579148683931481681089908068898530943316476133030926918946909185053700006850,200000000466061374644517303375549033162484980646349667843320817183207916406652656066318880332416803303376149198021481745289908068898180103329545233030926918784599180633800006938,200000000469568434679482603256163031977265005447449883825320739523207087506683478066524530333862803297161147156241461123990108023900178343276257732496072920071449191846900006331,200000000468219474663344603315022032549774991467949775377320761563207087506662883066422060333862803314233148180831471501590037354899278013302808032759800919346059186220000006697,200000000470106754682194603254978031954185005447449883825320716903206545106683478066524530334599403297161147156241461123990146670900373533275980132490608920071449191846900006297,200000000469568434676773403257370031977265011591549945572320777533207168906704439066733400329716203248268147143971461001190108023899982783276540532496072920390359195071300006354,200000000467948274663344603315022032561624994557349775377320769843207395106673341066422060333135203289825148180831471439690017835899278013302808032762576919507149186220000006697,
  200000000469568434676773403257370031977265005447449914678320769843207168906683478066628820331423403289825147150161461123990108023899982783276540532496072920071449193460400006354,476633614733573803079904029661105055890050214707320606673205416506744118066827660336099603278404144037851419007190507556903268003195465731414656922678609208972400004303,473888054701067403195419030777585027504749993193320654523205416506703537066626290336099603312106146124231440268690364592901466693249060931949467921212309197514500005739,477678254738880403077759029620515055890050214707320556483204229706744118066827660337635903278404144037851419007190581575903645913194946831404620922678609208972400004163,476633614728279003082134029661105067849150335548320682923205564706786071067244210327840503180202144015451418782790507556902888663196005031414656923293469215262700004398,473357394701067403195419030799035033554949993193320669913206066606724422066626290334599403263155146124231440154490326801901466693249060931954656921526289197514500005739,476633614728279003082134029661105055890050275046320669913205564706744118067035360331210703263155144026871419007190507556902888663196005031414656922678609212122900004398,474558714712464703089341029752225079874250457038320849113207911206828478067665290316506903081755143991311418541590357840901742093197746531437160923904159221510400004453,200000000471772474679603203205184030868525051803050239280320893533207911206787754067467000316506903115933146074211439785890212573899912113251371731971454922461849210249200005803,475593794717724603086853029705005079874250457038320802333206829106828478067665290318020303081755143991311418541590432979902125723197145531425502923904159221510400004453,
  474558714707216103091916029752225091965850579184320914773208023206871336068090890308175602983065143965431418283490357840901357023198368231437160924510729227715800004330,200000000471246484679603203205184030893405057918550239280320905363208491006809090067467000315029903066737146074211439654290174210899912113251371731977464922771599210249200005803,474558714707216103091916029752225079874250518029320905363208023206828478067877530311593403066737143978591418541590357840901357023198368231437160923904159224618300004414,200000000468495234668662703261128032026085017751750007478320858163208291406725514066943400324096203199314147131251460873890030295899393913277420532507626920708179198284800006364,200000000466866284660542103290546032611275003849249953602320868823208544106704883066892640323734203216506147644021471247089939392898939973290711832774204919988769195490700006554,200000000466189774652437503320070032899004996916349899955320879333208544106694537066841690323734203225119148154941476407089903881898486433303978232905613919629559192706800006705,200000000467136354661897603289901032598525003849249953602320858163208291406704883066892640324096203216506147644021471247089959058899038803290561432771218919988769195490700006554,200000000469031264671363403259853032001235017751750007478320836403207775206725514066943400324826903199314147131251460873890069232899590573277121932501745920708179198284800006364,200000000468495234665964803262426032026085023928150069544320893533208363906746701067154530319931503150298147118071460742090030295899196883277724332507626921024939201487500006327,200000000466866284659187303291198032611275006954549984731320886733208581506715454066998150321650703192036147637371471180689939392898841063290863532774204920148769197099500006534,
  200000000466054224652437503320070032905454998473249899955320883103208688106699816066841690323374503212894148154941476373689893998898486433303978232907117919709969192706800006705,200000000466866284659187303291198032611275003849249969162320883103208581506704883066945360322512003212894147640711471247089939392898841063290863532774204919988769196295400006546,200000000468495234665964803262426032026085017751750038491320886733208363906725514067048820321650703192036147124711460873890030295899196883277724332507626920708179199887500006351,200000000465516024647082303348392033187724986875149783936320861013208465006673637066580000327899103258169148677411481615789868489898232623316918333036776919108939186682900006851,200000000464845024639020503378115033477464979957149730512320871343208465006663255066528510327899103266790149184851486740989833216897780753330133933167694918749659183907000006936,200000000465788554648450103347747033174994986875149783936320850543208213106673637066580000328258003258169148677411481615789888297898332153316769533033825919108939186682900006851,200000000465516024645715303349043033187724989995649815215320879333208505306684170066685150325817003233744148670761481549389868489898133003317068333036776919270699188309300006839,200000000464708244639020503378115033483914981521649730512320875413208610006668516066528510327542403254587149184851486707589823263897780753330133933169182918830949183907000006936,200000000465516024645715303349043033187724986875149799570320875413208505306673637066632540326679103254587148674101481615789868489898133003317068333036776919108939187496400006846,200000000464176764632353203407287033768194973051349645846320871343208423206652852066371790329980403275423149697211491848489798062897429693343175233298368918390719179499900006995,
  200000000463373254625713103436559034066364964584749561218320867133208526206637180066214980331707403296252150207841496972089753003897079813356192133430268917950009175088100007017,200000000464176764632353203407287033768194969915949630127320867133208423206642357066319370330843303296252149700541491914889798062897429693343175233298368918227199178678300006998,200000000464981864641767503376820033471074978393749699158320846513208318906658001066423560329980403278990149191491486774089843160897980613329836933166221918668309182271800006943,200000000465788554648450103347747033174994983758749768311320846513208213106663132066527540329118603278990148680691481681089888297898332153316769533033825918946909185868700006852,200000000464845024639020503378115033477464978393749699158320871343208423206658001066423560329980403275423149191491486774089833216897780753330133933167694918668309182271800006943,200000000467406714664610603288626032585995000747949922514320829153207997006694341066787400326540103240961147650551471312489978687899236173290264532768285919828499193879200006563,200000000467406714657885403317500032585994997650649837586320825313207997006683827066631310328258003261773148168111471376689978687898882963303382632768285919667959189468900006725,200000000469031264671363403259853032001235011591549976505320829153207775206704439066838260326540103240961147137671461001190069232899590573277121932501745920390359196679400006366,200000000466461074657885403317500032886254995360349837586320854423208213106689265066631310328258003237341148168111476440189923618898882963303382632902644919549089189468900006725,200000000467136354661897603289901032598525000747949922514320854423208253006694341066787400326177403237341147650551471312489959058899038803290561432771218919828499193879200006563,
  200000000466189774652437503320070032899004995360349837586320879333208213106689265066631310328258003233744148168111476440189903881898486433303978232905613919549089189468900006725,200000000472299614690312503200124030844495045703950115914320791133207313906766530067044380324826903165068146100121439913090250792900692313250174631965649922151059203903400005864,475593794717724603086853029705005067849150396211320791133206829106786071067454180321414303165068144003601418782790432979902125723197145531425502923293469218391900004457,200000000471772474679603203205184030868525045703950115914320893533207775206766530067044380324826903150298146100121439913090212573899912113251371731971454922151059203903400005868,200000000463681504605065303552091034315324943543949096107320784143207226106579835065173240349715703414315152258841502336589788266896099853407450733550500916845999150622200006935,461071774573564503674290035496424915951648885546320822723207226106537950064957410349715703448749154231091522462389650610894323143459459534069052915401329139619900006664,200000000464796184610717603549643034268844943543949096107320743243206166806579835065173240351130903414315152258841502336589867955896506093406905333539934916845999150622200006933,200000000463125854599424003554637034339974949825049223078320843893207942906600611065586880340725403365725152233151502209889748199895692103408017733556103917177969157392600007001,200000000463681504618108003492846034315324949825049328806320803883207432306600611065692970341431603365725151237051502209889788266896788573381578733550500917177969162906000007000,200000000463125854612514503495400034339974956121949392073320862773208038706621499065901100336572603317073151223931502078389748199896383603382153233556103917508829166250000007018,
  200000000461531004599424003554637034941104939207449223078320853623208241706590111065586880340028203358692152233151512239289658628895692103408017733818632916625019157392600006946,200000000463125854612514503495400034339974949825049360420320853623208038706600611065796890338298103358692151230551502209889748199896383603382153233556103917177969164579400007003,460506544573564503674290035520904922307948885546320843893207841306558689064957410348336603400281154231091522331489609986894323143459459534074506915739279139619900006721,200000000463681504599424003554637034315324943543949159515320843893207432306579835065379490344875003400281152246241502336589788266895692103408017733550500916845999154013100006947,458504714523111103918274036693394888554748212342320822723206997106495742063694390364915303483365158145771542310889514817891640863561208334583776913962009103840600005800,461638124585047003669340035472914909610848757391320722623206593406517325064546760357987203497156154256601522588389691083895148163458377734063813915062239132706600006555,464796184610717603549643034268844931028649032852320722623206166806538625064968120354550003497156152270941502575389867955896506093406905333539934916178659147219700006695,461071774573564503674290035496424909610848757391320822723206997106517325064546760357987203483365154256601522588389650610894323143459459534069052915062239132706600006555,200000000471186904674296903310340031910674993207449651435320636773205244506641895066006960344347003394762148204851461356090223532900063703301722232480302919430389179689200006496,200000000470646244674296903310340031931984999319449651435320654523205903606662630066006960342871203345993148204851461242290185172900063703301722232485351919751469179689200006496,
  200000000467979054647961703426885033081364965143649310285320636773205717206600697065386240351130903428711150257541482048490045437898679543353993533012108917968939161786400006673,200000000471186904674296903310340031910674987111349589701320636773205244506621275065801120347729803428711148216161461465390223532900063703301722232480302919108209176407100006496,477678254711868903191068029620515043996549871112320541663204229706702621066212740344347003360995146146541419214790581575902235313248030331404620922059529191081900005428,473888054701067403195419030777585021470849871112320654523205244506682767066212740344347003345993146146541440378490364592901466693249060931949467920897259191081900005739,200000000467429704655544603370697033103394977537849542980320761563206367606642207065903010342871203331351149222931481808290006371898974363328431533017221918622019174054100006797,200000000467429704647961703426885033103394965143649310285320690733206166806600697065386240351130903421468150257541482048490006371898679543353993533017221917968939161786400006795,200000000470106754674296903310340031954184999319449651435320708763206367606662630066006960342871203338627148204851461242290146670900063703301722232490608919751469179689200006496,200000000468219474663344603315022032549774988382649651435320761563206367606652454066006960342871203331351148204851471562390037354899278013302808032759800919184709179689200006697,200000000465002544636814903431533033730754966784449435438320812893207432306631889065798340341431603324167150233661491980189857798897882653355050133289776918063399168459800006968,200000000466334474644517303375549033150214977537849605333320812893207526806642207066110380337284903324167149210711481808289927802898180103329545233028079918622019177349600006938,
  200000000464451744631258403433998033755484966784449498249320838013208038706631889066006100336572603320608150220991491980189818011897481983355610433295451918063399171779500007007,200000000463511244625713103436559034059934961441849498249320862773208038706626703066006100336572603317073150220991497038489763027897079813356192133428798917785609171779500007018,200000000464451744631258403433998033755484966784449435438320812893207432306631889065798340341431603324167150233661491980189818011897481983355610433295451918063399168459800007001,200000000465554474636814903431533033706964954298149310285320743243206166806590302065386240351130903414315150257541492229289897437897882653355050133284314917405429161786400006933,200000000466334474650025303373076033150214977537849542980320761563206907206642207065903010342146903331351149222931481808289927802898577973328977733028079918622019174054100006891,200000000465554474636814903431533033706964960533449435438320752693206907206611039065798340342146903372848150233661492107089897437897882653355050133284314917734979168459800006938,200000000468633374647739803222519031030825082545750487964321199963211046906895550068325660295363002854935146016961439084189980209897535923255465032010615924000189222812900005130,200000000471480954647739803222519029913975116350150613291321199963211130106958388068761640286935202784966145985611417716790128982897535923255465031477022925711659229031800004520,400000000464773994614606003340656032225185061329250277543321236883211909606876165068127420293946102854935148066031459856089753593895668603308740432554649922903199211906600005587,200000000461997894581737103460484033374355034104350070683321271423211909606834559067926230293946102890203150085201480495689607573893807643361616233079963921506939201159400005602,
  400000000465831794619978803337436032163795061329250277543321199963211046906876165068127420295363002854935148066031459856089833399896075723307996432540166922903199211906600005587,472502394691537803100160029856695104124350701989321063693210126306914640068520970296816502884135143937801418008590205848900193033200357231462918925113219233879400004029,200000000469675294658317803216380030973245076364050487964321104703210126306873769068325660296816502918787146016961439233290058250898333983254016731996735923694589222812900005130,473528284696752803097325029802785104124350701989321020283209147606914640068520970298306602884135143937801418008590282132900582493199673631449631925113219233879400004029,472502394686333603103083029856695116350150825456321118903210202706958388068955490288413602784966143908421417716790205848899802083201061631462918925711659240001700003553,200000000469153794658317803216380031001595082545750487964321113023210636806895550068325660295363002869351146016961439084190019304898333983254016732003571924000189222812900005130,472502394686333603103083029856695104124350763639321113023210202706914640068737680291878802869351143923331418008590205848899802083201061631462918925113219236945700003813,200000000471480954637203603229021029913975141005150739280321295653211188907047201069202000278496702585925145952441417082290128982896731763256997531477022926896569235209200003730,200000000464773994609243503343971032225185073928150404705321288383211999506920201068564830285493602756004148032631459524389753593895259933309505832554649923520939218221200004838,200000000461460614581737103460484033406555040470650070683321281103212368706856484067926230292566002840886150085201480326289566861893807643361616233087403921822139201159400005402,
  200000000464773994609243503343971032225185061329250341042321281103211999506876165068345580289020402840886148049571459856089753593895259933309505832554649922903199215069200005235,200000000471480954637203603229021029913975116350150613291321288383211188906958388068761640285493602756004145985611417716790128982896731763256997531477022925711659229031800004520,469451064616252903243122030038715191138850993257321568433212956407229997070095730258592602185089145880611415607989973475895104893260315931507692929219619247441300001613,463720374598548803350882032290205099325850532524321444923212883707009574069006590275600502557442147997351458806089673177894437913311100532569974924744149224493900003926,200000000460924364581737103460484033439705053252550070683321364433212714106900660067926230292566002742076150085201479973489525994893807643361616233095057922449409201159400005381,200000000463720374598548803350882032290205073928150404705321364433212810906920201068564830284088702742076148032631459524389673177894437913311100532569974923520939218221200004837,200000000469451064616252903243122030038715141005150739280321444923212883707047201069202000275600502557442145952441417082289973475895104893260315931507692926896569235209200003730,200000000460136054582565403562862035007964951907649350671321012683209581506632076066005040330315903254504152205461511961989556914894459713409848533833663917290439164117500006868,200000000460799434598578603502207034713314960333449519075320994293209670106647849066320750326138703237021151196201506889989591946895364563383683233704050917729049172904200006904,200000000461465554606609003472034034419644968762849603333320984873209712306663614066478480324049003219584150689001501800889627097895817573370563633574193918167189177290300006908,
  200000000460799434598578603502207034713314961921649550924320994293209712306653136066426370324049003228297151188961506853989591946895364563383683233704050917811479174560700006904,200000000460136054582565403562862035007964955092549414702321012683209670106642638066215800326138703237021152190871511889589556914894459713409848533833663917456089167463000006868,200000000458817434550729103685402035600214941470349143697321047733209581506621581065792220330315903254504154173891521908689487205892654633461885334092165916746319153307300006682,200000000461354194604144803499411034685824953990249455495320939333209111806626773066110370331007103285735151210311507031189632605895773323383055033697841917398669169582700006977,200000000462017894604144803499411034392134962434449487266320939333209156106642500066215420328921903268359151203321501941989667615895773323383055033567950917838569171244800006986,200000000460693214588174203560022034980494948726749350671320958163209111806621543066005040331007103285735152205461512033189597714894872043409216633827489917124499164117500006932,200000000462571324606932003498050034365584959276249455495320911193208627606631986066110370331707403292724151210311502010789707982895977133382749033561920917673839169582700007017,200000000462294474613541803468583034378744962434449539901320919913208915506642500066267720329272503268359150703121501941989687818896326043369784233564908917838569173986500007007,200000000462294474606932003498050034378744959276249455495320915623208915506631986066110370331007103289218151210311502010789687818895977133382749033564908917673839169582700007007,200000000461741584609380103470636034405774965596649571597320957503209436406653043066372960326486203243979150696121501872089647375896021243370247833571045918003019175639800006953,
  200000000461076674601360403500797034699444958746149519075320967023209436406642570066320750326486203252677151196201506925789612295895569133383366433700918917646559172904200006947,200000000462017894610766603469945034392134965596649571597320947833209199006653043066372960326836003243979150696121501872089667615896122943370091933567950918003019175639800006984,200000000461741584607994203471332034405774968762849603333320975313209478206663614066478480324398003219584150689001501800889647375895919453370405133571045918167189177290300006949,200000000460938024601360403500797034706354960333449519075320971243209574906647849066320750326138703240489151196201506889989602125895569133383366433702477917729049172904200006927,200000000461741584607994203471332034405774965596649587460320971243209478206653043066425690325267803240489150692581501872089647375895919453370405133571045918003019176465400006949,200000000460414494588174203560022034994104951907649350671320967023209393206632076066005040330315903261386152205461511961989577333894872043409216633830549917290439164117500006906,200000000462017894604144803499411034392134962434449487266320943653209199006642500066215420328573603264861151203321501941989667615895773323383055033567950917838569171244800006984,200000000461076674601360403500797034699444957159849487266320967023209393206637297066215420328573603261386151203321506961189612295895569133383366433700918917563999171244800006947,400000000460914284593023003505099034448114975107149582812321047513210211106684839066532260321264103170748151181601501654889586427894954273384332933580651918494719176214500006783,200000000459579964576967303565800035036404961474149478890321065473210211106663844066427670321264103188245152175781511741189515962894045843410502033840052917786569170797300006754,
  400000000461189784595799503503641034433764971933049582812321021123209983806674212066532260321610203195173151181601501728489606781895159613384005333577396918331089176214500006851,200000000461465554605224503472743034419644971933049635108321002363209753006674212066584280321958503195173150681771501728489627097895715593370723633574193918331089178938100006902,200000000461189784602457403474177034433764975107149666923321028973210023506684839066690360319517403170748150674401501654889606781895511343371047433577396918494719180583100006843,400000000461189784595799503503641034433764971933049582812321025123210023506674212066532260321264103191698151181601501728489606781895159613384005333577396918331089176214500006843,400000000460914284590249203506582034448114978285249646708321073483210289606695493066744880317074903146307151166511501580089586427894748553384665833580651918658069179513700006771,400000000460639054590249203506582034462704981467349646708321080903210551406706175066744880316383503121850151166511501503989566034894748553384665833583961918821139179513700006687,200000000459302314576967303565800035050984964670949478890321073483210475006674489066427670320578903163834152175781511665089495428894045843410502033843328917951389170797300006678,400000000460914284590249203506582034448114975107149614740321073483210289606684839066638430318824603163834151174121501654889586427894748553384665833580651918494719177865500006771,200000000458256554550729103685402035628614947889149143697321065473210126706642768065792220328960803205788154173891521757789445972892654633461885334098484917079749153307300006585,200000000459857874582565403562862035022064958281349414702321021123209942806653227066215800325450503212640152190871511815989536457894459713409848533836831917621469167463000006817,
  200000000460660914598578603502207034720334963510949550924320998393209848606658429066426370323702203216101151188961506817689581758895364563383683233705635917893829174560700006878,200000000461465554605224503472743034419644968762849619215320998393209753006663614066531350322829803216101150685401501800889627097895715593370723633574193918167189178114600006902,200000000460522464595799503503641034727424963510949550924321021123209942806658429066426370323702203212640151188961506817689571560895159613384005333707235917893829174560700006849,200000000459579964576967303565800035036404958281349414702321065473210126706653227066215800325450503205788152190871511815989515962894045843410502033840052917621469167463000006754,400000000459814944565802203571974034507914987843549607739321165863211241006727622066854740311496803072893152144091501348289504627893213423411874233594210919146469177432300006389,400000000460364084584709403509620034477534987843549710762321131113210808906727622066958610312185103072893151150931501348289545604894335943385347833587324919146469182801900006590,400000000459814944565802203571974034507914994235749607739321179593211311006749179066854740310817603023875152144091501187789504627893213423411874233594210919470709177432300006361,400000000459266844565802203571974034539255007068449607739321271423211658506792624066854740310817602925659152144091500851989463495893213423411874233601312920115959177432300006123,200000000457696744550729103685402035657994960774049143697321165863210477206685475065792220328960803108175154173891521440889404585892654633461885334105019917743249153307300006438,200000000459024934576967303565800035065814971076349478890321124113210654606695862066427670320578903114967152175781511509289474856894045843410502033846657918280209170797300006590,
  400000000460364084584709403509620034477534981467349646708321124113210734706706175066744880316383503114967151166511501503989545604894335943385347833587324918821139179513700006610,200000000458470954565802203571974035096194971076349478890321165863210654606695862066427670320578903108175152175781511509289433595893213423411874233853477918280209170797300006446,457356464523111103918274036742894914369848212342321047733207736106579223063694390364915303289607158145771541738889432315891640863561208334594594915330749103840600005859,200000000459942414573564503674290035546364935067248885546320958163208227106600505064957410348336603303158154231091522054589569211894323143459459534080176916411769139619900006732,200000000461251464599424003554637034953994945549649223078320911193208438806611038065586880340028203310070152233151512103089638361895692103408017733821531916958289157392600006948,200000000462571324606932003498050034365584956121949392073320911193208536106621499065901100335869303310070151223931502078389707982895977133382749033561920917508829166250000007017,200000000460693214588174203560022034980494945549649223078320958163208438806611038065586880340028203303158152233151512103089597714894872043409216633827489916958289157392600006932,200000000458817434550729103685402035600214935067248885546321047733208227106600505064957410348336603289607154231091522054589487205892654633461885334092165916411769139619900006682,200000000467426544657887603266456032078485030120750131772320969823209425406768001067366770314305003101221147104421460605789951982898603573278667332520015921340619204679300006242,200000000465788774649723103295919032664555016294850078359320980043209665106747333067316390313946003118533147616731470974289860358898146043291962532786672920627139201909500006402,
  200000000465107324641574803325488032952265009400050025172320990123209665106736968067265820313946003127207148127181476131889824562897688903305232832918015920270899199149800006522,200000000466057744651073103295227032650895016294850078359320969823209425406747333067316390314305003118533147616731470974289880172898245613291801632783476920627139201909500006402,200000000467960334660577303265090032051835030120750131772320948923208935206768001067366770315029903101221147104421460605789991212898801713278347732513716921340619204679300006242
]
def srWits1 : List ℕ := [
  200000000467426544655200803267845032078485036329650194162321002583209489106789412067580140310122203052084147090321460464889951982898405063278992132520015921655239207860400006112,200000000465788774648373803296617032664555019416350109649320996653209698106758015067423030311853403094002147609621470903189860358898046383292124832786672920786059203507500006335,200000000464972324641574803325488032959185010965050025172320993463209800306742304067265820313589303114950148127181476096189814605897688903305232832919624920350769199149800006522,200000000465788774648373803296617032664555016294850093999320993463209698106747333067369670312720803114950147613191470974289860358898046383292124832786672920627139202708800006370,200000000467426544655200803267845032078485030120750162947320996653209489106768001067473320311853403094002147097431460605789951982898405063278992132520015921340619206271200006183,200000000466893874649835203270691032106025048796550256714321104703210025706832567067794620305208502953629147075761460169589912604898006903279657632526523922281309211030800005934,200000000465520094645677303298029032678445025671550140979321049013209966406779463067529940309400303044894147602391470757589840507897846773292453332789920921103099205102700006255,400000000464837394641574803325488032966165014098050025172321019963209901106752995067265820313589303090427148127181476023889804639897688903305232832921247920510289199149800006522,200000000465520094645677303298029032678445019416350109649321019963209934506758015067423030311495103090427147609621470903189840507897846773292453332789920920786059203507500006335,200000000466893874649835203270691032106025036329650194162321049013209966406789412067580140309400303044894147090321460464889912604898006903279657632526523921655239207860400006112,
  200000000464971784641618203351030033213894993120049846534320917933209038606694732066790570323017103209304148664001481481689828762897833563317526333042838919432179189932900006815,200000000464298334633534703380775033503614986220949793340320928043209038606684340066739270323017103217955149171211486605689793348897379903330743933173722919074389187169100006885,200000000465243764642983203350362033200694993120049846534320907683208793206694732066790570323374503209304148664001481481689848644897933473317372333039781919432179189932900006815,200000000464971784640253903351704033213894994683749877893320931893209076706700023066896280320930503197078148657121481447389828762897733563317681733042838919512819191553800006780,200000000464835894643623803337206033220574996248449920183320935593209216806705321066974750319707903184848148399421481412889818807897910843311141433044387919593389193744300006713,200000000464835894640253903351704033220574994683749877893320933763209216806700023066896280320573803195294148657121481447389818807897733563317681733044387919512819191553800006780,200000000464161834636890903366227033510294987789449835612320931893209179206689629066817790321795603205737148914381486571189783357897556583324215833175262919155399189362000006837,200000000464161834633534703380775033510294986220949793340320929993209179206684340066739270322661903216179149171211486605689783357897379903330743933175262919074389187169100006885,200000000464971784640253903351704033213894993120049862208320931893209076706694732066843390321795603205737148660571481481689828762897733563317681733042838919432179190743700006799,200000000464700084637527303353069033227324997814149909292320959483209355806710626067002260318484903172615148650121481377989808843897533283317996333045948919673889193172000006732,
  200000000464564334640903403338572033234124999380849951545320963083209493806715938067080830317261603160378148392421481342889798869897710913311456833047523919754329195358100006663,200000000464564334637527303353069033234124997814149909292320961303209493806710626067002260318129003170834148650121481377989798869897533283317996333047523919673889193172000006732,200000000464428654639544203339263033240985002517349967241320990123209630706726583067133970316037903135892148388881481271789788886897610813311616633049111919914999196164000006634,200000000464090354637527303353069033385714996724249909292320974903209594706713398067002260318129003158599148650121483888789771092897533283317996333114567919616419193172000006732,200000000464428654639544203339263033240984999380849951545320974903209612906715938067080830317083503158599148392421481342889788886897610813311616633049111919754329195358100006663,200000000464025404635524203366907033517034990929349851325320959483209318806700227066870700320573803181289148910891486501189773357897456313324372133176816919317219190173700006816,200000000463689104633534703380775033662264985132649793340320943863209280306687071066739270322661903203962149171211489108889755659897379903330743933242157919017389187169100006885,200000000464025404635524203366907033517034987789449835612320943863209299806689629066817790321618003203962148914381486571189773357897456313324372133176816919155399189362000006837,200000000464362394640253903351704033372054993586049877893320947583209318806702776066896280320573803183066148657121483959289791085897733563317681733111413919455179191553800006780,200000000464700084642263303337886033227324996248449920183320947583209337506705321066974750319529503183066148399421481412889808843897810923311298433045948919593389193744300006713,
  200000000464226344637527303353069033378854993586049877893320959483209318806702776066896280320573803181289148657121483959289781093897533283317996333112983919455179191553800006780,200000000463902064629596703408604033781144976190749677315320899913208713306663376066476840327542403251029149690451491780889778076897228753343475733301338918553959181141200006980,200000000463627644631558903394674033794324979334149735336320928043208999006673928066607990325103003226618149431061491712089758052897304043337111833304361918716929184158300006940,200000000463627644629596703408604033794324976190749677315320912033208958006663376066476840327188103249258149690451491780889758052897228753343475733304361918553959181141200006980,200000000463235334625713103436559034072864967731649561218320895813208627606647685066214980331707403271880150207841496904489742970897079813356192133431751918114139175088100007017,200000000463902064629596703408604033781144973051349645846320895813208671206652852066371790329625303271880149697211491848489778076897228753343475733301338918390719179499900006995,200000000464571544640995003364223033490424984653549788532320903873208754006679058066659470325458803230170148924661486639989813301897856833323755133170682918993309186923100006883,200000000464571544639020503378115033490424981521649730512320887703208713306668516066528510327542403252805149184851486707589813301897780753330133933170682918830949183907000006936,200000000465243764642983203350362033200694989995649815215320903873208754006684170066685150325458803230170148670761481549389848644897933473317372333039781919270699188309300006839,200000000464298334636276303379433033503614984653549761906320916003208999006679058066633750325103003228391149178091486639989793348897580513330436233173722918993309185539400006917,
  200000000463825834633534703380775033655524981991049761906320928043208999006676495066633750325103003226618149178091489178289765677897379903330743933240608918854989185539400006917,200000000464099514636276303379433033642224978853349730512320899913208713306665948066528510327542403251029149184851489246589785684897580513330436233237550918692329183907000006936,200000000464298334636276303379433033503614984653549761906320903873208876906679058066633750325280603230170149178091486639989793348897580513330436233173722918993309185539400006917,200000000466596494656479803292518032624255013177350015900320942553208867206736678067103950319203703143049147630611471044189919689898642953291171032777242920467949198705500006502,200000000465918744652437503320070032911975001590149899955320911343208793206710396066841690323374503188431148154941476306089884107898486433303978232908634919870569192706800006705,200000000466596494656479803292518032624255006954549984731320911343208830906715454066998150321289503188431147637371471180689919689898642953291171032777242920148769197099500006534,200000000467960334660577303265090032051835023928150069544320942553208867206746701067154530319203703143049147118071460742089991212898801713278347732513716921024939201487500006327,200000000465377524649030003308965032938605007836050020430320966523209391406731640067184720316395303139459147879241476167289844447898166733298200332914835920190969198924700006527,200000000465377524647000703322733032938605004711049962483320951163209355806721004067053200318484903162162148141291476237289844447898088423304594932914835920030909195933700006637,200000000466057744651073103295227032650895013177350047109320966523209391406736678067210030316395303139459147623731471044189880172898245613291801632783476920467949200308900006458,
  200000000465107324641574803325488032952265007836049993807320990123209630706731640067159370316037903135892148134291476167289824562897688903305232832918015920190969197543100006585,200000000464903014644286403324099033089645002043149962483320963083209355806718473067053200318484903160378148141291478792389816674897888853304911232982002919892489195933700006637,200000000465107324644286403324099032952265007836049993807320966523209511506731640067159370316216303139459148134291476167289824562897888853304911232918015920190969197543100006585,200000000465647994647000703322733032925175001590149931199320935593209076706710396066947310320930503184848148148171476306089864296898088423304594932911709919870569194321600006677,200000000465647994649717703321390032925175001590149899955320911343208793206710396066841690323374503188431148154941476306089864296898287613304283932911709919870569192706800006705,200000000466057744653775103293861032650895013177350015900320942553209113306736678067103950318843203143049147630611471044189880172898444463291483632783476920467949198705500006502,200000000465647994647000703322733032925175004711049962483320939153209113306721004067053200318843203163952148141291476237289864296898088423304594932911709920030909195933700006637,470721624688065603151010030919155070199050470784321012643209053506852098067992860306673802968164145009721439377990135703900242733225556131983681923387959222113800005022,200000000470721624679603203205184030919155057918550239280320954693208935206809090067467000315029903059365146074211439654290135703899912113251371731983681922771599210249200005803,473528284696752803097325029802785091965850579184321012643209053506871336068090890306673802968164143965431418283490282132900582493199673631449631924510729227715800004330,
  400000000469675294658317803216380030973245070199050363295321104703210025706852098067894110305208502953629146046491439377990058250898333983254016731996735923387959216552200005558,200000000468806574668938603210603031510095047078550239280321002583208935206799287067467000315029903052084146074211450097190024274899126033252652432255560922211399210249200005803,200000000469675294668938603210603030973245070199050363295321012643209546806852098067894110305936602968164146046491439377990058250899126033252652431996735923387959216552200005558,400000000463075564611699903392354033312755027754450046249321190973210939806812743067593460303779702939460149111871480660289688536895761373333396633065721921190679200108300006203,200000000461714274607642903419993033893175004625049930496321137523210877306759347067327320307983903030790149632051491118689616830895607583346072533327013920010849194172200006443,400000000461714274603640703447754033893174998278249814672321109603210808906737826067061740312185103076354150150401491274189616830895456033358732533327013919688999188211200006590,400000000462393524617142603389318033602465009853049982781321115933210877306764404067378250307983903034282149127421486056389652623896168293332701433196490920282419196889800006443,200000000463075564621224703361753033312755015103450066889321115933210909306769442067536370305882203034282148613351480975389688536896323673319995633065721920554979201222100006314,400000000462122484611699903392354033617525009853049982781321137523210877306764404067378250307983903030790149127421486056389632368895761373333396633199955920282419196889800006443,400000000464448044630755503331276032736285038230750151033321148563210939806822692067694410303779702946499148097541470452389760726896885353306572232803440921733999205549600006148,
  200000000465831794639136203276659032163795048796550319428321148563210996306832567068010210299572802946499147060731460169589833399897206083281051832540166922281309214190600005710,400000000463913634619978803337436032766585038230750151033321190973210939806822692067694410303779702939460148097541470452389720609896075723307996432810517921733999205549600006148,200000000460626774592668303453926033954845017367149942356321231923211795806802721067491780302387602932514150118781490793389535292894634943360131333341130920651339194706900006083,200000000461997894600845703398711033374355027754450109878321231923211855606812743067809780298168302932514149095851480660289607573894942913334851133079963921190679203316100005907,400000000460084584581737103460484033987105017367149942356321271423211795806802721067491780302387602925659150118781490793389494292893807643361616233348510920651339194706900006083,400000000461170004592668303453926033923535004625049878434321179593211311006759347067276210307289403023875150134831491118689576138894634943360131333333965920010849191464500006361,400000000460764304598149303450792034199924993049749814672321131113210808906732733067061740312185103072893150150401496320489560759895046263359421133460724919417239188211200006590,400000000461170004598149303450792033923535004625049878434321137523211095906759347067276210307635503030790150134831491118689576138895046263359421133333965920010849191464500006423,400000000461997894606267603395485033374355027754450046249321190973211375106812743067593460303079102939460149111871480660289607573895352913334113133079963921190679200108300006199,200000000461170004592668303453926033923535010987949942356321185573211375106780979067491780303079102981682150118781490958489576138894634943360131333333965920331629194706900006199,
  400000000462806004618598403414109033835274987209949803586321006173209830006700430066899850317775303165526149662211491534789697755896421203344731433313750919123149187678600006800,400000000462669304618598403414109033842304988788149803586321009843209964706705752066899850317424003153296149662211491498489687673896421203344731433315361919204189187678600006799,200000000462532674620590303400227033849394991947449861539321036243210098306716415067031930315329703128825149402581491424889677581896497163338381533316986919366069190672700006726,400000000462532674618598403414109033849394988788149803586321021303210061606705752066899850317424003151540149662211491498489677581896421203344731433316986919204189187678600006799,200000000462134404616620103428022034126964980358749745616321006173209792206689986066767920319867303174239149921381496622089662367896345803351077433444094918767879184678300006863,200000000462134404614655403441965034126964977196049687627320990843209753006679369066636130321958503196920150180091496694489662367896270963357419433444094918604859181671700006902,200000000462469864621343903412697033980994982992949771959320994643209792206692553066793680319867303175993149669451494098789680046896623663344409533378952918904839186048400006863,200000000462806004623328403398803033835274985632849814138320994643209811306695116066872430318821403175993149413491491570889697755896699453338056033313750919042049188234900006829,200000000462332854618598403414109033988024982992949771959321006173209792206692553066793680319867303174239149669451494098789669946896421203344731433380559918904839186048400006863,200000000463480364630064303369684033544574997221149914277321013363209866306721508067083040315682703132347148896661486357589733264897054293325010333183161919640029193413300006700,
  200000000463142844628059903383528033689804991427849856327320998293209830006708305066951150317775303155058149157091488966589715495896977543331375133248486919341349190420300006786,200000000463480364630064303369684033544574994073249898524320998293209848306710854067029850316729103155058148900261486429989733264897054293325010333183161919478759192604400006734,400000000464157494634803503354458033254875002517349940731321001793209866306726583067108530315682703134117148643001481271789768891897332633318316233052327919914999194787400006672,200000000463682804632082403355870033406634999866449940731321013363209866306724048067108530315682703132347148643001483816989741033897131593318641533119399919777389194787400006672,400000000463208254622595903386376033558694997221149887880321036243210098306721508067057510315329703128825149149851486357589713160896573683332027633186414919640029192041700006718,200000000463006444625326603384940033696834991427849856327321009843209830006708305066951150317775303153296149157091488966589705430896775803331698733250102919341349190420300006786,400000000463208254625326603384940033558694997221149887880321013363209982806721508067057510315505903132347149149851486357589713160896775803331698733186414919640029192041700006718,400000000461585564609142703444812034155434986696249751070321058753210289606711304066848380317074903125326150165491496473689621838895864263358065233450585919093099184947000006771,400000000462259604613115303417004033863754991947449835253321058753210326706716415067006300314979103125326149654851491424889657369896015163345391233320275919366069189306100006723,400000000461311544603640703447754034170034986696249751070321080903210289606711304066848380317074903121850150165491496473689601517895456033358732533453911919093099184947000006771,
  400000000461859854609142703444812034141084980358749719329321028973210023506689986066742110319517403170748150172851496622089642121895864263358065233447313918767879183310700006843,200000000461662024611897703443377034280214974561749687627321002363209753006676793066636130321958503195173150180091499213789634581896067803357739733510773918467849181671700006902,400000000461859854611897703443377034141084980358749719329321006173209908306689986066742110319692103174239150172851496622089642121896067803357739733447313918767879183310700006858,200000000462059044615855503415544034002264986154049803586321032683210061606703194066899850317424003149790149662211494025789649717896218373345058633383814919067289187678600006799,400000000462259604615855503415544033863754991947449835253321036243210212906716415067006300315154103128825149654851491424889657369896218373345058633320275919366069189306100006726,400000000461859854609142703444812034141084983525449751070321032683210061606700631066848380317424003149790150165491496548489642121895864263358065233447313918930629184947000006799,200000000462684324622128703425246034099444974037249682366320951863209240406668780066556320324749303223090149935621496765689702744896750663350445933437815918441559181403600006957,200000000462684324620178803439214034099444970882449624343320935983209199006658219066424990326836003245733150194201496835689702744896676143356795133437815918277989178385500006984,200000000463018564626843103409945033953464976682849708823320940003209240406671356066582180324749303224851149683571494241189720352897027433343781633372657918579119182779700006953,200000000463353484628812703396027033807744979334149751077320940003209260606673928066660730323705703224851149427601491712089737991897102893337421233307438918716929184975000006924,
  200000000462881284624092103411309033960264976682849708823320951863209240406671356066582180324749303223090149683571494241189710290896825733344092933374211918579119182779700006953,200000000462409224617415703440578034113084974037249655965320963633209478206668780066530420324398003221334150187211496765689682574896473743357104633440928918441559180030000006949,200000000461937314614655403441965034266214971397249655965320975313209478206666199066530420324398003219584150187211499285589654843896270963357419433507589918304249180030000006949,200000000462212884617415703440578034252454968236749624343320947833209199006655633066424990326836003243979150194201499356189675067896473743357104633504458918140379178385500006984,200000000462409224617415703440578034113084974037249655965320951863209359706668780066530420324573403223090150187211496765689682574896473743357104633440928918441559180030000006957,200000000462959684620178803439214034086034967731649561218320919913208627606647685066214980331707403268359150207841496904489722876896676143356795133434756918114139175088100007017,200000000463155904626843103409945033946734973533749677315320924053208958006660800066476840327188103247492149690451494310589730405897027433343781633371117918415849181141200006980,200000000463353484630185503395347033807744979334149735336320928043209120206673928066607990324925903226618149431061491712089737991897203513337265833307438918716929184158300006940,200000000463155904626843103409945033946734975107849708823320926073209120206666074066582180324925903237056149683571494275989730405897027433343781633371117918497519182779700006953,200000000462959684620178803439214034086034970882449624343320924053208958006658219066424990327188103247492150194201496835689722876896676143356795133434756918277989178385500006988,
  200000000463415834630796003382140033675914988278249824813320971293209557306697674066845070320219403179518149164211489038289735596897178913331056833245295919179509188796100006842,200000000463752744632792903368284033530684990929349867048320971293209576206700227066923680319174303179518148907381486501189753329897255493324688533179962919317219190984600006791,200000000463279304628059903383528033682834988278249824813320983013209557306697674066845070320219403177752149164211489038289725550896977543331375133246884919179509188796100006842,200000000463552434630796003382140033669064985132649793340320955743209280306687071066739270322661903202193149171211489108889745632897178913331056833243720919017389187169100006885,200000000463752744634158203367592033530684990929349851325320959483209438506700227066870700320396303181289148910891486501189753329897355953324529633179962919317219190173700006816,200000000463552434630796003382140033669064986704949824813320957633209438506692369066845070320396303191742149164211489073789745632897178913331056833243720919098479188796100006842,200000000463954434634803503354458033392624996724249909292320986643209594706713398067002260318129003156826148650121483888789761082897332633318316233116165919616419193172000006732,400000000464157494634803503354458033254875002517349940731320990123209748906726583067108530315860003135892148643001481271789768891897332633318316233052327919914999194787400006672,200000000463752744631428303368981033530684994073249898524320986643209594706710854067002260318129003156826148900261486429989753329897154943324848733179962919478759192604400006735,200000000463279304628059903383528033682834989852549856327320984843209712806702986066951150317951903167290149157091489002589725550896977543331375133246884919260459190420300006786,
  200000000463752744631428303368981033530684990929349882781320984843209594706702986066976730318129003167290148903831486501189753329897154943324848733179962919317219191794900006764,200000000463079614626069203397403033821394982481449782587320967533209538106684508066766440321264303200430149420601491642089717892896901363337736033310567918879629186606300006883,200000000462744074621343903412697033967114979835949771959320979233209538106681941066766440321264303198672149669451494170589700218896623663344409533375778918742119186048400006883,200000000463353484627440603396712033807744982481449782587320955743209280306684508066739270322661903202193149420601491642089737991897002173337577933307438918879629186606300006886,200000000463079614624698503398100033821394985632849814138320983013209557306695116066845070320219403177752149413491491570889717892896800453337895333310567919042049188234900006842,200000000462606934621343903412697033974024981413949771959320981143209675206687244066793680320043103188213149669451494134889690137896623663344409533377359918823509186048400006863,200000000463079614624698503398100033821394982481449798358320981143209557306687244066819400320219403188213149417061491642089717892896800453337895333310567918879629187421000006857,200000000462409224617996203427319034113084977196049729788320979233209518506679369066687790322309103198672149924991496694489682574896447163350917533440928918604859183860700006914,200000000462409224614655403441965034113084974037249687627320977293209518506671492066636130322309103209129150180091496765689682574896270963357419433440928918441559181671700006915,200000000463353484624092103411309033807744979334149740371320953823209280306676645066687790322661903212642149676571491712089737991896825733344092933307438918716929184415400006914,
  200000000462744074621343903412697033967114978258849740371320979233209518506679369066687790322309103198672149676571494205989700218896623663344409533375778918660649184415400006914,200000000464298364636159803328335032994635020376250088022321071683210429106774462067479560308687503041334148112591475875789764680897287893305891932927870920828539202355100006359,200000000464983534640292403300922032706905025671550172350321071683210460306779463067637140306588903041334147595041470757589800691897446433293126232796575921103099206695300006164,400000000464029254630755503331276033009215020376250088022321093993210429106774462067479560308687503037796148112591475875789744644896885353306572232931261920828539202355100006359,400000000464567744636159803328335032980285014098050025172321042923209901106752995067265820313589303086874148127181476023889784678897287893305891932924532920510289199149800006522,200000000464983534642983503299464032706905025671550140979321049013210199506779463067529940309042803044894147602391470757589800691897646793292787132796575921103099205102700006255,200000000464567744636159803328335032980285017235150088022321046043210199506763715067479560309042803065888148112591475950389784678897287893305891932924532920669549202355100006359,200000000465831794644480303273629032163795048796550256714321104703210490006832567067794620304489502953629147075761460169589833399897607253280344132540166922281309211030800005934,400000000464983534630755503331276032706905031942950151033321099643210490006801022067694410304489502995727148097541470607289800691896885353306572232796575921419079205549600006148,400000000463615994626648203358765033283345008802350003729321065513210396406747957067321890310785403083345148628411481125889728790896728393319307933058918920235529198010100006517,
  200000000462936414617142603389318033573055003529049982781321087743210396406742900067321890310785403079838149127421486209389693019896168293332701433189719919961759196889800006517,400000000464157494629364003357306033254875008802350003729321042923209901106747957067265820313589303086874148628411481125889768891896930183318972033052327920235529198010100006529,200000000463615994623935103360247033283345015103450066889321093993210429106769442067479560308687503037796148613351480975389728790896526223319649133058918920554979201222100006359,400000000463615994617142603389318033283345008802349982781321090943210429106753638067378250308687503058821149127421481125889728790896168293332701433058918920235529196889800006443,400000000462259604610377803418487033863754998278249898708321087743210362306737826067164140312882603079838149639771491274189657369895811563345729233320275919688999192552900006638,200000000461311544603640703447754034170034989870949814672321084393210587406722005067061740312532703100848150150401496397689601517895456033358732533453911919255309188211200006635,400000000462259604610377803418487033863754991947449866961321084393210362306722005067113030312882603100848149647371491424889657369895811563345729233320275919366069190930800006642,400000000463208254622595903386376033558695000373049919473321039653210133506732190067164140313234803107853149142491486284089713160896573683332027633186414919801029193660500006638,400000000464157494629364003357306033254875002517349972210321039653209901106732190067215070313589303107853148635761481271789768891896930183318972033052327919914999196400100006600,200000000462936414617142603389318033573055000373049951107321087743210396406737826067271060310785403079838149135021486284089693019896168293332701433189719919801029195276500006546,
  400000000462936414619867903387835033573055000373049919473321062203210362306732190067164140312882603104339149142491486284089693019896371173332361833189719919801029193660500006638,461920274444444404938272038914574821234344444444320773623191692606369440055677790504072603649152172839511581457689824562888888883950617335555555910384078888888800002021,471583544643142503650587034068754906183748125625320342303197072506457578062562470408791103704537154353401502995490333964899183593454272933494363914830269097425000005477,471583544619202603891458034068754857223047184607319977973195613506301073060587010440795704058568158284611503605690333964898245613555555633494363912077309044834300001196,481906784715835303406876029490984997068748572229320091573197072506541274063010720408791103734386150360571419878290872211903339633349436431372549919540239120772900003359,474456164670393703418720031801294950866548572229320342303197072506499978063010720408791103704537150360571462026890450726900255753352135432454361917151829120772900005477,467039384570785503901493034187194906183747693888320569663202251706457578062103390403065203676124158232591502995490025576894991103557673333521353914830269074741600005649,459657394523111103918274036647904862984547693888320773623202251706414068062103390403065203649152158232591542800589596713891640863561208334573829912574649074741600005074,464314264570785503901493036505864812562647184607320225183195613506256248060587010440795704030651158284611543533989918360894991103557673334542728909742519044834300001013,467039384570785503901493034187194906183747693888320342303199779606457578062103390405856903704537158232591502995490025576894991103557673333521353914830269074741600005477,
  200000000485221194735282702980279025503625275781250919657321280113209147607299423068713350298306602244598141828351328774990887574902821313144963229272349933561269245107100002305,400000002481485704654402803032953025730325275781250919657321568433209147607299423068713350298306602185089141828351328774990598291896551723157894829333333933561269245107100002305,489032494735282702980279025323665182764149970686320914773198174406945378065412730376566202983065141987831330835591168092902821313144963229223744929165219195402200002566,489032494735282702980279025323665228705150919657320928813204653407118853068713350304630602647323141828351329921691168092902821313144963229223744931392949245107100002305,400000004465440294338684004055040030329525191138849278064321867773215351507229997067091850287414902084161157866761415607989655173877192983589743631578947929219619159741400001077,452311124233014305005078039182734821234344444444321355573191692606369440055677790504072603555802172839511581457689164087873949573962848335612082910384078888888800002021,452806054476125103941883036981404966748848740302321414913212093606751499065357930326360202899163158023921540346389096103888190623566169234646616918013839132163700004709,400000000458173724505550703712524034604835007068449404332321414913212450006792624066644830309486802899163154108421500851989380765889241763467790533616161920115959166812200005451,450555084429768403972439037125234966748848740302321535163212093606751499065357930326360202874148158023921540346388924177884635833572567834677904918013839132163700002971,455072924476125103941883036854014914369848212342321209373207736106579223063694390364915303263601158145771541738889265464888190623566169234618852915330749103840600005675,
  200000000456580234528060403698141035719734960774049143697321245013210477206685475065792220328960803094867154173891521440889321343890961023464661734118741917743249153307300006010,400000000458173724554678103578545034604835007068449607739321271423211658506792624066854740310817602925659152144091500851989380765892374723413333433616161920115959177432300005992,200000000456580234528060403698141035719734973722349404332321259383211658506728624066644830310817603010320154108421521103889321343890961023464661734118741918402339166812200005992,200000000455072924476125103941883036854014940433348740302321245013210477206664484065357930328960803094867158023921541084189265464888190623566169234618852916681239132163700005675,461625304538404603490615032431215099325850329283321571033214346707009574068808190272851902530447150012201458806089510490890434783368421132603158924744149213936000003400,400000000459854894559994403474765033508815053252550070683321434683212714106900660067926230292566002728518150085201479973489443792892134083364845133111004922449409201159400005381,461625304559994403474765032431215099325850329283321444923213644207009574068808190274207702557442150012201458806089510490892134083364845132603158924744149213936000003902,465440294538404603490615030329525191138850590503321575543214449107229997069707340255744302185089149931361415607989655173890434783368421131578947929219619226544600001655,400000000458173724483192003728567034604835032928449933193321557783212714106880820067926230292566002702517153952511500121989380765887496243471273733616161921393619193288800005381,455999454483192003728567034747645059050449933193321571033214346706970735068402390272851902530447153952511499313589213409887496243471273733648450922654479193288800003400,
  450555084429768403972439037125234993319449278064321557783214149006840240067091850289916402702517157866761539525088924177884635833572567834677904919328899159741400002915,400000000458173724483192003728567034604835007068449667487321557783212714106840240067514980292566002702517154034641500851989380765887496243471273733616161920115959180138200005381,452311124233014305005078039182734927806546680786321535163207736106709186061796380364915302874148172490051578667589164087873949573962848335612082915974159022556300002354
]
def srPrimaryWits : List ℕ := srWits0 ++ srWits1

def srPrimaryParsed : Option (List SrLeaf × List ℕ × List ℕ) :=
  srCollectLeaves 30 srPrimaryTreeOps srPrimaryWits srIdSrCone

def srPrimaryLeaves : List SrLeaf :=
  match srPrimaryParsed with
  | some (ls, _, _) => ls
  | none => []

def srCheckSlice (start count : ℕ) : Bool :=
  ((srPrimaryLeaves.drop start).take count).all srCheckLeaf

private theorem srPrimaryParsed_ok :
    (match srPrimaryParsed with | some (ls, [], []) => ls.length == 420 | _ => false) = true := by
  decide +kernel

private theorem srChunk0 : srCheckSlice 0 50 = true := by decide +kernel
private theorem srChunk1 : srCheckSlice 50 50 = true := by decide +kernel
private theorem srChunk2 : srCheckSlice 100 50 = true := by decide +kernel
private theorem srChunk3 : srCheckSlice 150 50 = true := by decide +kernel
private theorem srChunk4 : srCheckSlice 200 50 = true := by decide +kernel
private theorem srChunk5 : srCheckSlice 250 50 = true := by decide +kernel
private theorem srChunk6 : srCheckSlice 300 50 = true := by decide +kernel
private theorem srChunk7 : srCheckSlice 350 50 = true := by decide +kernel
private theorem srChunk8 : srCheckSlice 400 20 = true := by decide +kernel

/-! ## §2. Final Stage 1 Primary Certificate Assembly -/

private lemma srCheckSlice_getElem {start count i : ℕ} (h : srCheckSlice start count = true)
    (hi : i < srPrimaryLeaves.length) (hlo : start ≤ i) (hhi : i < start + count) :
    srCheckLeaf srPrimaryLeaves[i] = true := by
  unfold srCheckSlice at h
  rw [List.all_eq_true] at h
  have hmem : srPrimaryLeaves[i] ∈ (srPrimaryLeaves.drop start).take count := by
    have hk : i - start < ((srPrimaryLeaves.drop start).take count).length := by
      simp only [List.length_take, List.length_drop]; omega
    have heq : ((srPrimaryLeaves.drop start).take count)[i - start] = srPrimaryLeaves[i] := by
      simp only [List.getElem_take, List.getElem_drop, show start + (i - start) = i by omega]
    rw [← heq]; exact List.getElem_mem hk
  exact h _ hmem

/-- Every one of the 420 leaves (34 ordinary + 386 contact cells) of `srPrimaryLeaves`
passes `srCheckLeaf`. -/
theorem srPrimary_leaves_ok : ∀ l ∈ srPrimaryLeaves, srCheckLeaf l = true := by
  have hlen : srPrimaryLeaves.length = 420 := by
    have hp := srPrimaryParsed_ok
    unfold srPrimaryLeaves
    rcases h : srPrimaryParsed with _ | ⟨ls, r, ws⟩ <;> simp [h] at hp ⊢
    rcases r with _ | _ <;> [skip; simp at hp]
    rcases ws with _ | _ <;> [skip; simp at hp]
    simpa using hp
  intro l hl
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hl
  have hi420 : i < 420 := hlen ▸ hi
  by_cases h0 : i < 50
  · exact srCheckSlice_getElem srChunk0 hi (by omega) (by omega)
  by_cases h1 : i < 100
  · exact srCheckSlice_getElem srChunk1 hi (by omega) (by omega)
  by_cases h2 : i < 150
  · exact srCheckSlice_getElem srChunk2 hi (by omega) (by omega)
  by_cases h3 : i < 200
  · exact srCheckSlice_getElem srChunk3 hi (by omega) (by omega)
  by_cases h4 : i < 250
  · exact srCheckSlice_getElem srChunk4 hi (by omega) (by omega)
  by_cases h5 : i < 300
  · exact srCheckSlice_getElem srChunk5 hi (by omega) (by omega)
  by_cases h6 : i < 350
  · exact srCheckSlice_getElem srChunk6 hi (by omega) (by omega)
  by_cases h7 : i < 400
  · exact srCheckSlice_getElem srChunk7 hi (by omega) (by omega)
  exact srCheckSlice_getElem srChunk8 hi (by omega) (by omega)

/-- **Stage 1 Primary Contact-Geometry Certificate Theorem**:
For every positive triple `(z0, z1, z2)` in the open simplex for `srPrimaryAxes`:
1. The initial square-root sign holds: `0 ≤ fJ z0 z1 z2 srPrimaryAxes`.
2. Either the ordinary variance test holds
   (`0 ≤ fMass z0 z1 z2 srPrimaryAxes (srTau0 * z0) (srTau1 * z1) (srTau2 * z2)`),
   or `(z0, z1, z2)` lies in a verified contact cell satisfying `SrContactCellOK z0 z1 z2`
   (all real-number hypotheses of `ModSrContactGeom`, `ModSrContactCorner`, and `ModSrContactGeom2`). -/
theorem srPrimary_contact_cert_ok (z0 z1 z2 : ℝ) (h0 : 0 < z0) (h1 : 0 < z1) (h2 : 0 < z2) :
    0 ≤ fJ z0 z1 z2 srPrimaryAxes ∧
    (0 ≤ fMass z0 z1 z2 srPrimaryAxes (srTau0 * z0) (srTau1 * z1) (srTau2 * z2) ∨
     SrContactCellOK z0 z1 z2) := by
  refine ⟨srPrimary_fJ_nonneg z0 z1 z2 h0 h1 h2, ?_⟩
  have hparse : srPrimaryParsed = some (srPrimaryLeaves, [], []) := by
    have hp := srPrimaryParsed_ok
    unfold srPrimaryLeaves
    rcases h : srPrimaryParsed with _ | ⟨ls, r, ws⟩ <;> simp [h] at hp ⊢
    rcases r with _ | _ <;> [skip; simp at hp]
    rcases ws with _ | _ <;> [skip; simp at hp]
    exact ⟨rfl, rfl⟩
  have hid : SrInCone srIdSrCone z0 z1 z2 :=
    ⟨fun k => match k with | 0 => z0 | 1 => z1 | 2 => z2 | _ => 0,
     fun k => by rcases k with _ | _ | _ | k <;> simp [h0.le, h1.le, h2.le],
     by simp [zr, srIdSrCone, SrCone.toCone],
     by simp [zr, srIdSrCone, SrCone.toCone],
     by simp [zr, srIdSrCone, SrCone.toCone]⟩
  obtain ⟨l, hl, hc⟩ := srCollectLeaves_cover 30 srPrimaryTreeOps srPrimaryWits srIdSrCone
    srPrimaryLeaves [] [] hparse z0 z1 z2 hid
  exact srCheckLeaf_sound l (srPrimary_leaves_ok l hl) h0 h1 h2 hc

end Modular
end APSPResearch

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
# Contact-Geometry Price Bound — Parallel-Set Shifts, 3D Chart, & Barycenter Helpers (ModSrContactChart)
-/

namespace APSPResearch
namespace Modular

open Classical Filter Topology MeasureTheory ProbabilityTheory Set
open OAI OAI.HyperbolicObstruction OAI.LinearAlgebra.SpectralBooks
open scoped RealInnerProductSpace

section ParallelChart

theorem sr_zt_logPrices_scale {K : Type*} [Field K] {X : Type} [MetricSpace X]
    (H : SpectralPlacementPrices K X) (hX : CATZero X) (o : X) :
    ∃ H' : SpectralPlacementPrices K (TangentCone hX o),
      (∀ {ι : Type} [Fintype ι] [Nonempty ι] (x : ι → X),
        H'.diagonal (Finset.univ.image fun a => TangentCone.log hX o (x a)) ≤
          H.diagonal (Finset.univ.image x)) ∧
      (∀ {ι : Type} [Fintype ι] [Nonempty ι] (x : ι → X),
        H'.diagonal (Finset.univ.image fun a =>
          (TangentCone.coneData hX o).scale 2 (TangentCone.log hX o (x a))) ≤
          2 * H.diagonal (Finset.univ.image x)) := by
  let I := Finset (TangentCone hX o) × ℕ
  have hx (i : I) : ∃ k : ℕ, i.2 ≤ k ∧ ∀ p ∈ i.1, ∀ q ∈ i.1,
      dist (TangentCone.approxDist hX o (ztRep hX o p i.2) (ztRep hX o q i.2) k)
        (dist (ztRep hX o p i.2) (ztRep hX o q i.2)) < TangentCone.shrink i.2 / 2 := by
    have hev (p q : TangentCone hX o) : ∀ᶠ k : ℕ in atTop,
        dist (TangentCone.approxDist hX o (ztRep hX o p i.2) (ztRep hX o q i.2) k)
          (dist (ztRep hX o p i.2) (ztRep hX o q i.2)) < TangentCone.shrink i.2 / 2 :=
      (Metric.tendsto_nhds.mp (TangentCone.approxDist_tendsto hX o _ _)) _
        (by have := TangentCone.shrink_pos i.2; positivity)
    exact ((eventually_ge_atTop i.2).and ((i.1.eventually_all).2
      (fun p _ => (i.1.eventually_all).2 (fun q _ => hev p q)))).exists
  choose k hk hdist using hx
  have hsnd : Tendsto (fun i : I => i.2) atTop atTop :=
    tendsto_atTop.2 fun n => (eventually_ge_atTop ((∅, n) : I)).mono fun _ hi => hi.2
  have hkt : Tendsto k atTop atTop := tendsto_atTop_mono hk hsnd
  let s : I → ℝ := fun i => TangentCone.shrink (k i)
  let f : I → TangentCone hX o → X := fun i p => TangentCone.atScale hX o (s i) (ztRep hX o p i.2)
  have hs : ∀ i, 0 < s i := fun i => TangentCone.shrink_pos _
  have hs0 : Tendsto s atTop (𝓝[>] 0) := TangentCone.shrink_tendsto.comp hkt
  have hd : ∀ p q, Tendsto (fun i => dist (f i p) (f i q) / s i) atTop (𝓝 (dist p q)) := by
    intro p q; apply Metric.tendsto_nhds.2; intro ε hε
    have hsmall := ((tendsto_nhds_of_tendsto_nhdsWithin TangentCone.shrink_tendsto).comp
      hsnd).eventually (gt_mem_nhds hε)
    filter_upwards [eventually_ge_atTop (({p, q}, 0) : I), hsmall] with i hi he
    have h1 := hdist i p (hi.1 (by simp)) q (hi.1 (by simp))
    have hnear := dist_dist_dist_le p q (ztRep hX o p i.2 : TangentCone hX o)
      (ztRep hX o q i.2 : TangentCone hX o)
    rw [UniformSpace.Completion.dist_eq] at hnear
    have h2 : dist (dist (ztRep hX o p i.2) (ztRep hX o q i.2)) (dist p q) <
        TangentCone.shrink i.2 / 2 := by
      rw [dist_comm]; linarith [ztRep_dist hX o p i.2, ztRep_dist hX o q i.2]
    calc dist (dist (f i p) (f i q) / s i) (dist p q)
        ≤ dist (TangentCone.approxDist hX o (ztRep hX o p i.2) (ztRep hX o q i.2) (k i))
            (dist (ztRep hX o p i.2) (ztRep hX o q i.2)) +
          dist (dist (ztRep hX o p i.2) (ztRep hX o q i.2)) (dist p q) := dist_triangle _ _ _
      _ < TangentCone.shrink i.2 / 2 + TangentCone.shrink i.2 / 2 := add_lt_add h1 h2
      _ = TangentCone.shrink i.2 := by ring
      _ < ε := he
  let u := Ultrafilter.of (atTop : Filter I)
  have hu : (u : Filter I) ≤ atTop := Ultrafilter.of_le atTop
  have hd' : ∀ p q, Tendsto (fun i => dist (f i p) (f i q) / s i) (u : Filter _) (𝓝 (dist p q)) :=
    fun p q => (hd p q).mono_left hu
  have hbound : ∀ (α : NNReal) (hα : 0 < (α : ℝ)),
      ∀ {ι : Type} [Fintype ι] [Nonempty ι] (x : ι → X),
        (H.blowup u s hs f (TangentCone.vertex hX o) hd').diagonal
          (Finset.univ.image fun a => (TangentCone.coneData hX o).scale α (TangentCone.log hX o (x a))) ≤
        (α : ℝ) * H.diagonal (Finset.univ.image x) := by
    intro α hα ι _ _ x
    set D := SiteTensor.Raw.diagonal ι K (Fin 2)
    rw [← SpectralPlacementPrices.price_binaryDiagonal_eq,
      ← SpectralPlacementPrices.price_binaryDiagonal_eq]
    have hlim := SpectralPlacementPrices.tendsto_blowupFamily_price (fun _ => H) u s hs f
      (TangentCone.vertex hX o) hd' D (fun a =>
        (TangentCone.coneData hX o).scale α (TangentCone.log hX o (x a)))
    have hlogα : ∀ y : X, Tendsto (fun i =>
        dist (f i ((TangentCone.coneData hX o).scale α (TangentCone.log hX o y)))
          (CATZero.segment hX o y ((α : ℝ) * s i)) / s i) atTop (𝓝 0) := by
      intro y
      let ry : TangentRay hX o := TangentRay.scale hX o α (TangentRay.log hX o y)
      have hry : (ry : TangentCone hX o) = (TangentCone.coneData hX o).scale α (TangentCone.log hX o y) := by
        change ((TangentRay.scale hX o α (TangentRay.log hX o y) : TangentRay hX o) : TangentCone hX o) =
          TangentCone.scaleN hX o ((α : ℝ).toNNReal) (TangentCone.log hX o y)
        rw [Real.toNNReal_coe, TangentCone.log, TangentCone.scaleN_coe]
      have hrep : ∀ n, ztRep hX o ((TangentCone.coneData hX o).scale α (TangentCone.log hX o y)) n =
          (⟨ry, hry⟩ : ∃ r : TangentRay hX o, (r : TangentCone hX o) = _).choose := fun n => by
        unfold ztRep; split_ifs with hp
        · rfl
        · exact absurd ⟨ry, hry⟩ hp
      set R := (⟨ry, hry⟩ : ∃ r : TangentRay hX o, (r : TangentCone hX o) = _).choose
      have hRs : (R : TangentCone hX o) = (ry : TangentCone hX o) :=
        (⟨ry, hry⟩ : ∃ r : TangentRay hX o, (r : TangentCone hX o) = _).choose_spec.trans hry.symm
      have hlim0 := (TangentCone.approxDist_tendsto hX o R ry).comp hkt
      have h0 : dist R ry = 0 := by rw [← UniformSpace.Completion.dist_eq, hRs]; exact dist_self _
      rw [h0] at hlim0
      refine hlim0.congr' ?_
      have hev : ∀ᶠ i in (atTop : Filter I), (α : ℝ) * s i ≤ 1 := by
        have h1 : Tendsto (fun i => (α : ℝ) * s i) atTop (𝓝 0) := by
          simpa using (tendsto_nhds_of_tendsto_nhdsWithin hs0).const_mul (α : ℝ)
        exact h1.eventually (ge_mem_nhds zero_lt_one)
      filter_upwards [hev] with i hi
      simp only [Function.comp_apply, TangentCone.approxDist, f, s, hrep, TangentCone.atScale,
        ry, TangentRay.scale, TangentRay.log, mul_one]
      rw [mul_comm (TangentCone.shrink (k i)) (α : ℝ)]
    have hg : Tendsto (fun i => (α : ℝ) * H.price D x + ∑ a,
        dist (f i ((TangentCone.coneData hX o).scale α (TangentCone.log hX o (x a))))
          (CATZero.segment hX o (x a) ((α : ℝ) * s i)) / s i) (u : Filter _)
        (𝓝 ((α : ℝ) * H.price D x + 0)) := by
      apply tendsto_const_nhds.add
      rw [show (0 : ℝ) = ∑ _a : ι, (0 : ℝ) by simp]
      exact tendsto_finsetSum _ fun a _ => (hlogα (x a)).mono_left hu
    rw [add_zero] at hg
    refine le_of_tendsto_of_tendsto hlim hg ?_
    have hev : ∀ᶠ i in (atTop : Filter I), (α : ℝ) * s i ≤ 1 := by
      have h1 : Tendsto (fun i => (α : ℝ) * s i) atTop (𝓝 0) := by
        simpa using (tendsto_nhds_of_tendsto_nhdsWithin hs0).const_mul (α : ℝ)
      exact h1.eventually (ge_mem_nhds zero_lt_one)
    filter_upwards [hu hev] with i hi
    have hsi := hs i
    set seg := fun a => CATZero.segment hX o (x a) ((α : ℝ) * s i)
    have hst : (α : ℝ) * s i ∈ Icc (0 : ℝ) 1 := ⟨by positivity, hi⟩
    have hconv := SpectralPlacementPrices.price_binaryDiagonal_le_of_fraction H
      (SiteTensor.rawDiagonalJointConvexity K) (fun _ => o) seg x ((α : ℝ) * s i) hst
      (fun a => by simp only [seg]; rw [dist_comm]; exact CATZero.segment_left hX o (x a) hst)
      (fun a => CATZero.segment_right hX o (x a) hst)
    rw [H.collapsed, mul_zero, zero_add] at hconv
    have htr := H.diagonal_transport (fun a =>
      f i ((TangentCone.coneData hX o).scale α (TangentCone.log hX o (x a)))) seg
    rw [← H.price_binaryDiagonal_eq, ← H.price_binaryDiagonal_eq, Real.dist_eq] at htr
    have htr' := (le_abs_self _).trans htr
    change H.price D (fun a => f i ((TangentCone.coneData hX o).scale α (TangentCone.log hX o (x a)))) / s i ≤ _
    rw [div_le_iff₀ hsi, add_mul, Finset.sum_mul]
    have hsum : ∑ a, dist (f i ((TangentCone.coneData hX o).scale α (TangentCone.log hX o (x a))))
        (seg a) / s i * s i =
        ∑ a, dist (f i ((TangentCone.coneData hX o).scale α (TangentCone.log hX o (x a)))) (seg a) :=
      Finset.sum_congr rfl fun a _ => div_mul_cancel₀ _ hsi.ne'
    rw [hsum]; nlinarith
  refine ⟨H.blowup u s hs f (TangentCone.vertex hX o) hd', ?_, ?_⟩
  · intro ι _ _ x
    have h := hbound 1 (by norm_num) x
    simpa [(TangentCone.coneData hX o).scale_one] using h
  · intro ι _ _ x
    simpa using hbound 2 (by norm_num) x

/-- Shift along a unit opposite axis `(up, um)` in a CAT(0) cone. -/
noncomputable def srShift {W : Type*} [MetricSpace W] (T : ConeData W) (hW : CATZero W)
    (up um : W) (σ : ℝ) (x : W) : W :=
  ztHP T hW up um x σ 1

theorem sr_parallel_add {W : Type*} [MetricSpace W] {T : ConeData W} {hW : CATZero W}
    {up um x y : W} (hop : T.Opposite up um) (hx : T.Parallel up um x) (hy : T.Parallel up um y) :
    T.Parallel up um (T.add hW x y) ∧
      T.pairing up (T.add hW x y) = T.pairing up x + T.pairing up y := by
  have h1 := T.pairing_add hW up x y
  have h2 := T.pairing_add hW um x y
  have h3 := T.opposite_pairing hW hop (T.add hW x y)
  unfold ConeData.Parallel at hx hy ⊢
  exact ⟨by linarith, by linarith⟩

theorem sr_parallel_segment {W : Type*} [MetricSpace W] {T : ConeData W} {hW : CATZero W}
    {up um x y : W} (hop : T.Opposite up um) (hx : T.Parallel up um x) (hy : T.Parallel up um y)
    {l : ℝ} (hl : l ∈ Icc (0 : ℝ) 1) :
    T.Parallel up um (CATZero.segment hW x y l) ∧
      T.pairing up (CATZero.segment hW x y l) = (1 - l) * T.pairing up x + l * T.pairing up y := by
  rw [T.segment_eq_add_scale hW x y hl]
  have h1 := sr_parallel_add (hW := hW) hop (T.parallel_scale hx (sub_nonneg.mpr hl.2))
    (T.parallel_scale hy hl.1)
  rw [T.pairing_scale_right (sub_nonneg.mpr hl.2), T.pairing_scale_right hl.1] at h1
  exact h1

theorem sr_shift_zero {W : Type*} [MetricSpace W] (T : ConeData W) (hW : CATZero W)
    (up um x : W) : srShift T hW up um 0 x = x := by
  unfold srShift ztHP ConeData.translate
  rw [ite_eq_left_iff.mpr (fun h => absurd le_rfl h), T.scale_zero, T.scale_one]
  exact T.add_vertex hW x

theorem sr_parallel_shift {W : Type*} [MetricSpace W] {T : ConeData W} {hW : CATZero W}
    {up um x : W} (hop : T.Opposite up um) (hu1 : T.normSq up = 1) (hx : T.Parallel up um x)
    (σ : ℝ) :
    T.Parallel up um (srShift T hW up um σ x) ∧
      T.pairing up (srShift T hW up um σ x) = T.pairing up x + σ := by
  unfold srShift ztHP
  rw [T.scale_one]
  split_ifs with hσ
  · refine ⟨T.parallel_translate hW hop hx hσ, ?_⟩
    rw [T.pairing_translate_axis hW up x hσ, hu1]; ring
  · have hσ' : 0 ≤ -σ := by linarith
    refine ⟨(T.parallel_translate hW hop.symm hx.symm hσ').symm, ?_⟩
    have hpar := (T.parallel_translate hW hop.symm hx.symm hσ').symm
    have hdm := T.pairing_translate_axis hW um x hσ'
    rw [← hop.1, hu1] at hdm
    unfold ConeData.Parallel at hx hpar
    linarith [T.pairing_comm (T.translate hW um (-σ) x) um, T.pairing_comm x um]

theorem sr_shift_dist_sq {W : Type*} [MetricSpace W] {T : ConeData W} {hW : CATZero W}
    {up um x y : W} (hop : T.Opposite up um) (hu1 : T.normSq up = 1)
    (hx : T.Parallel up um x) (hy : T.Parallel up um y) (σ σ' : ℝ) :
    dist (srShift T hW up um σ x) (srShift T hW up um σ' y) ^ 2 =
      dist x y ^ 2 + 2 * (σ - σ') * (T.pairing up x - T.pairing up y) + (σ - σ') ^ 2 := by
  have hp : ∀ {a b : W}, T.Parallel up um a → T.Parallel up um b → ∀ s s',
      T.pairing (srShift T hW up um s a) (srShift T hW up um s' b) =
        T.pairing a b + s * T.pairing up b + s' * T.pairing up a + s * s' := by
    intro a b ha hb s s'
    unfold srShift ztHP; rw [T.scale_one, T.scale_one]
    have hnd : T.normSq um = 1 := by rw [← hop.1, hu1]
    have hda : T.pairing um a = -T.pairing up a := by unfold ConeData.Parallel at ha; linarith
    have hdb : T.pairing um b = -T.pairing up b := by unfold ConeData.Parallel at hb; linarith
    rcases le_or_gt 0 s with hs | hs <;> rcases le_or_gt 0 s' with hs' | hs'
    · rw [ite_eq_left_iff.mpr (fun h => absurd hs h), ite_eq_left_iff.mpr (fun h => absurd hs' h),
        T.pairing_translates_same hW hop ha hb hs hs', hu1]; ring
    · rw [ite_eq_left_iff.mpr (fun h => absurd hs h), ite_eq_right_iff.mpr (fun h => absurd h (not_le.mpr hs')),
        T.pairing_translates_opposite hW hop ha hb hs (by linarith), hu1]; ring
    · rw [ite_eq_right_iff.mpr (fun h => absurd h (not_le.mpr hs)), ite_eq_left_iff.mpr (fun h => absurd hs' h),
        T.pairing_comm, T.pairing_translates_opposite hW hop hb ha hs' (by linarith),
        T.pairing_comm b a, hu1]; ring
    · rw [ite_eq_right_iff.mpr (fun h => absurd h (not_le.mpr hs)),
        ite_eq_right_iff.mpr (fun h => absurd h (not_le.mpr hs')),
        T.pairing_translates_same hW hop.symm ha.symm hb.symm (by linarith) (by linarith),
        hnd, hda, hdb]; ring
  rw [T.dist_sq, ← T.pairing_self, ← T.pairing_self, hp hx hy σ σ', hp hx hx σ σ, hp hy hy σ' σ',
    T.pairing_self, T.pairing_self, T.dist_sq]; ring

theorem sr_shift_add {W : Type*} [MetricSpace W] {T : ConeData W} {hW : CATZero W}
    {up um x : W} (hop : T.Opposite up um) (hu1 : T.normSq up = 1) (hx : T.Parallel up um x)
    (σ τ : ℝ) :
    srShift T hW up um σ (srShift T hW up um τ x) = srShift T hW up um (σ + τ) x := by
  have h1 := sr_parallel_shift (hW := hW) hop hu1 hx τ
  have h2 := sr_shift_dist_sq (hW := hW) hop hu1 h1.1 hx σ (σ + τ)
  have h3 := sr_shift_dist_sq (hW := hW) hop hu1 hx hx τ 0
  rw [sr_shift_zero, dist_self] at h3
  rw [h1.2] at h2
  have hzero : dist (srShift T hW up um σ (srShift T hW up um τ x)) (srShift T hW up um (σ + τ) x) ^ 2 = 0 := by
    nlinarith [h2, h3]
  have hnn : 0 ≤ dist (srShift T hW up um σ (srShift T hW up um τ x)) (srShift T hW up um (σ + τ) x) := dist_nonneg
  exact dist_eq_zero.mp (by nlinarith)

/-- Taking `log` at `p ∈ Parallel up um` preserves the radial line and commutes with `srShift`. -/
theorem sr_log_shift {W : Type*} [MetricSpace W] {T : ConeData W} {hW : CATZero W}
    {up um p q : W} (hop : T.Opposite up um) (hu1 : T.normSq up = 1)
    (hp : T.Parallel up um p) (hq : T.Parallel up um q) :
    let Tp := TangentCone.coneData hW p
    let hWp := TangentCone.catZero hW p
    let ep := TangentCone.log hW p (srShift T hW up um 1 p)
    let em := TangentCone.log hW p (srShift T hW up um (-1) p)
    Tp.Opposite ep em ∧ Tp.normSq ep = 1 ∧
    Tp.Parallel ep em (TangentCone.log hW p q) ∧
    Tp.pairing ep (TangentCone.log hW p q) = T.pairing up q - T.pairing up p ∧
    ∀ σ : ℝ, TangentCone.log hW p (srShift T hW up um σ q) =
      srShift Tp hWp ep em σ (TangentCone.log hW p q) := by
  intro Tp hWp ep em
  set p1 := srShift T hW up um 1 p
  set pm1 := srShift T hW up um (-1) p
  have h0 : srShift T hW up um 0 p = p := sr_shift_zero T hW up um p
  have hd1 : dist p1 p = 1 := by
    have h := sr_shift_dist_sq (hW := hW) hop hu1 hp hp 1 0; rw [h0, dist_self] at h
    nlinarith [dist_nonneg (x := p1) (y := p)]
  have hdm1 : dist pm1 p = 1 := by
    have h := sr_shift_dist_sq (hW := hW) hop hu1 hp hp (-1) 0; rw [h0, dist_self] at h
    nlinarith [dist_nonneg (x := pm1) (y := p)]
  have hd12 : dist p1 pm1 = 2 := by
    have h := sr_shift_dist_sq (hW := hW) hop hu1 hp hp 1 (-1); rw [dist_self] at h
    nlinarith [dist_nonneg (x := p1) (y := pm1)]
  have hmid : CATZero.mid hW p1 pm1 = p := by
    symm; exact CATZero.eq_segment_of_dist hW (by norm_num : (1 / 2 : ℝ) ∈ Icc 0 1)
      (by rw [hd1, hd12]; norm_num) (by rw [dist_comm, hdm1, hd12]; norm_num)
  have hop' : Tp.Opposite ep em := by
    have := TangentCone.opposite_mid_logs hW p1 pm1; rwa [hmid] at this
  have hne : Tp.normSq ep = 1 := by rw [TangentCone.normSq_log, dist_comm, hd1]; norm_num
  have hmid_eq : ∀ x : W, T.Parallel up um x →
      dist x (CATZero.mid hW p1 pm1) ^ 2 = (dist x p1 ^ 2 + dist x pm1 ^ 2) / 2 - dist p1 pm1 ^ 2 / 4 := by
    intro x hx; rw [hmid, hd12]
    have ha := sr_shift_dist_sq (hW := hW) hop hu1 hx hp 0 1; rw [sr_shift_zero] at ha
    have hb := sr_shift_dist_sq (hW := hW) hop hu1 hx hp 0 (-1); rw [sr_shift_zero] at hb
    linarith
  have hpar_all : ∀ x : W, T.Parallel up um x →
      Tp.Parallel ep em (TangentCone.log hW p x) ∧
      Tp.pairing ep (TangentCone.log hW p x) = T.pairing up x - T.pairing up p := by
    intro x hx
    have hm := TangentCone.midpoint_equality_parallel hW x p1 pm1 (hmid_eq x hx)
    rw [hmid] at hm
    refine ⟨hm.1, ?_⟩
    have ha := sr_shift_dist_sq (hW := hW) hop hu1 hx hp 0 1; rw [sr_shift_zero] at ha
    change (Tp.normSq ep + Tp.normSq (TangentCone.log hW p x) - dist ep (TangentCone.log hW p x) ^ 2) / 2 = _
    rw [hne, TangentCone.normSq_log, dist_comm ep, hm.2.1, dist_comm p x]
    linarith
  have ⟨hparq, hpairq⟩ := hpar_all q hq
  refine ⟨hop', hne, hparq, hpairq, fun σ => ?_⟩
  have hlog_ray : ∀ s : ℝ, 0 ≤ s →
      TangentCone.log hW p (srShift T hW up um s p) = Tp.scale s ep ∧
      TangentCone.log hW p (srShift T hW up um (-s) p) = Tp.scale s em := by
    intro s hs
    have hcase : ∀ (u v : W) (hopuv : T.Opposite u v) (hu : T.normSq u = 1)
        (hpuv : T.Parallel u v p),
        TangentCone.log hW p (srShift T hW u v s p) =
          Tp.scale s (TangentCone.log hW p (srShift T hW u v 1 p)) := by
      intro u v hopuv hu hpuv
      have hp0 : srShift T hW u v 0 p = p := sr_shift_zero T hW u v p
      have hds : ∀ a b : ℝ, dist (srShift T hW u v a p) (srShift T hW u v b p) = |a - b| := fun a b => by
        have h := sr_shift_dist_sq (hW := hW) hopuv hu hpuv hpuv a b; rw [dist_self] at h
        have hsq : dist (srShift T hW u v a p) (srShift T hW u v b p) ^ 2 = |a - b| ^ 2 := by
          rw [sq_abs]; linarith
        exact (pow_left_inj₀ dist_nonneg (abs_nonneg _) (by norm_num : 2 ≠ 0)).mp hsq
      have hd0 : ∀ a : ℝ, dist p (srShift T hW u v a p) = |a| := fun a => by
        simpa [hp0] using hds 0 a
      rcases le_or_gt s 1 with hs1 | hs1
      · have hseg : srShift T hW u v s p = CATZero.segment hW p (srShift T hW u v 1 p) s :=
          CATZero.eq_segment_of_dist hW (x := p) (y := srShift T hW u v 1 p) ⟨hs, hs1⟩
            (by rw [hd0 s, hd0 1, abs_of_nonneg hs, abs_one, mul_one])
            (by rw [hds s 1, hd0 1, abs_one, mul_one, abs_of_nonpos (by linarith)]; ring)
        rw [hseg, TangentCone.log_radial hW p _ ⟨hs, hs1⟩]
      · have hseg : srShift T hW u v 1 p = CATZero.segment hW p (srShift T hW u v s p) (1 / s) := by
          have hs0 : 0 < s := by linarith
          exact CATZero.eq_segment_of_dist hW (x := p) (y := srShift T hW u v s p)
            ⟨by positivity, (div_le_one hs0).mpr hs1.le⟩
            (by rw [hd0 1, hd0 s, abs_of_pos hs0, abs_one]; field_simp)
            (by rw [hds 1 s, hd0 s, abs_of_pos hs0, abs_of_nonpos (by linarith)]; field_simp; ring)
        have hl := TangentCone.log_radial hW p (srShift T hW u v s p)
          ⟨by positivity, (div_le_one (by linarith : 0 < s)).mpr hs1.le⟩
        rw [← hseg] at hl
        rw [hl, Tp.scale_mul hs (by positivity), show s * (1 / s) = 1 by field_simp [show s ≠ 0 by linarith],
          Tp.scale_one]
    refine ⟨hcase up um hop hu1 hp, ?_⟩
    have h1 := hcase um up hop.symm (by rw [← hop.1, hu1]) hp.symm
    have hsym : ∀ r : ℝ, 0 ≤ r → srShift T hW um up r p = srShift T hW up um (-r) p := fun r hr => by
      rcases eq_or_lt_of_le hr with rfl | hr0
      · rw [neg_zero, sr_shift_zero, sr_shift_zero]
      · unfold srShift ztHP
        rw [ite_eq_left_iff.mpr (fun h => absurd hr h),
          ite_eq_right_iff.mpr (fun h => absurd h (show ¬ 0 ≤ -r by linarith)), neg_neg]
    rw [hsym s hs, hsym 1 zero_le_one] at h1; exact h1
  -- Now prove `log p (shift σ q) = shift_p σ (log p q)` via `Tp.pairing_add`.
  have hmain : ∀ (s : ℝ) (hs : 0 ≤ s) (a b : W) (ha : T.Parallel up um a) (hb : T.Parallel up um b)
      (ea : TangentCone hW p),
      ea = TangentCone.log hW p (srShift T hW up um 1 p) ∨ ea = TangentCone.log hW p (srShift T hW up um (-1) p) →
      (ea = ep → a = srShift T hW up um s q ∧ b = srShift T hW up um s p) →
      (ea = em → a = srShift T hW up um (-s) q ∧ b = srShift T hW up um (-s) p) →
      TangentCone.log hW p a = Tp.translate hWp ea s (TangentCone.log hW p q) := by
    intro s hs a b _ _ ea hea he1 he2
    have hq0 : srShift T hW up um 0 q = q := sr_shift_zero T hW up um q
    set X := TangentCone.log hW p a
    set A := Tp.scale s ea
    set B := TangentCone.log hW p q
    set Y := Tp.translate hWp ea s B
    have hpar_pair : ∀ (sgn : ℝ), (sgn = 1 ∧ ea = ep ∧ a = srShift T hW up um s q ∧ b = srShift T hW up um s p) ∨
        (sgn = -1 ∧ ea = em ∧ a = srShift T hW up um (-s) q ∧ b = srShift T hW up um (-s) p) →
        X = Y := by
      intro sgn hcase
      have hA_eq : A = TangentCone.log hW p b := by
        rcases hcase with ⟨_, rfl, _, rfl⟩ | ⟨_, rfl, _, rfl⟩
        · exact (hlog_ray s hs).1.symm
        · exact (hlog_ray s hs).2.symm
      have hne_ea : Tp.normSq ea = 1 := by
        rcases hcase with ⟨_, rfl, _, _⟩ | ⟨_, rfl, _, _⟩
        · exact hne
        · rw [← hop'.1, hne]
      have hpair_eaB : Tp.pairing ea B = sgn * (T.pairing up q - T.pairing up p) := by
        rcases hcase with ⟨rfl, rfl, _, _⟩ | ⟨rfl, rfl, _, _⟩
        · rw [one_mul]; exact hpairq
        · unfold ConeData.Parallel at hparq; linarith
      have hnX : Tp.normSq X = dist p q ^ 2 + 2 * (sgn * s) * (T.pairing up q - T.pairing up p) + s ^ 2 := by
        rw [TangentCone.normSq_log]
        rcases hcase with ⟨rfl, _, rfl, _⟩ | ⟨rfl, _, rfl, _⟩
        · have h := sr_shift_dist_sq (hW := hW) hop hu1 hp hq 0 s; rw [h0] at h; linarith
        · have h := sr_shift_dist_sq (hW := hW) hop hu1 hp hq 0 (-s); rw [h0] at h; linarith
      have hnY : Tp.normSq Y = Tp.normSq X := by
        rw [Tp.normSq_translate hWp ea B hs, TangentCone.normSq_log, hne_ea, hpair_eaB, hnX]; ring
      have hdXA : dist X A ≤ dist p q := by
        rw [hA_eq]; refine (TangentCone.dist_log_le hW p a b).trans_eq ?_
        rcases hcase with ⟨_, _, rfl, rfl⟩ | ⟨_, _, rfl, rfl⟩
        · have h := sr_shift_dist_sq (hW := hW) hop hu1 hq hp s s
          have hsq : dist (srShift T hW up um s q) (srShift T hW up um s p) ^ 2 = dist p q ^ 2 := by
            rw [dist_comm p q]; linarith
          exact (pow_left_inj₀ dist_nonneg dist_nonneg (by norm_num : 2 ≠ 0)).mp hsq
        · have h := sr_shift_dist_sq (hW := hW) hop hu1 hq hp (-s) (-s)
          have hsq : dist (srShift T hW up um (-s) q) (srShift T hW up um (-s) p) ^ 2 = dist p q ^ 2 := by
            rw [dist_comm p q]; linarith
          exact (pow_left_inj₀ dist_nonneg dist_nonneg (by norm_num : 2 ≠ 0)).mp hsq
      have hdXB : dist X B ≤ s := by
        refine (TangentCone.dist_log_le hW p a q).trans_eq ?_
        rcases hcase with ⟨_, _, rfl, _⟩ | ⟨_, _, rfl, _⟩
        · have h := sr_shift_dist_sq (hW := hW) hop hu1 hq hq s 0; rw [hq0, dist_self] at h
          have hsq : dist (srShift T hW up um s q) q ^ 2 = s ^ 2 := by linarith
          exact (pow_left_inj₀ dist_nonneg hs (by norm_num : 2 ≠ 0)).mp hsq
        · have h := sr_shift_dist_sq (hW := hW) hop hu1 hq hq (-s) 0; rw [hq0, dist_self] at h
          have hsq : dist (srShift T hW up um (-s) q) q ^ 2 = s ^ 2 := by linarith
          exact (pow_left_inj₀ dist_nonneg hs (by norm_num : 2 ≠ 0)).mp hsq
      have hnA : Tp.normSq A = s ^ 2 := by rw [Tp.normSq_scale hs, hne_ea, mul_one]
      have hnB : Tp.normSq B = dist p q ^ 2 := TangentCone.normSq_log hW p q
      have hpXA : s ^ 2 + (sgn * s) * (T.pairing up q - T.pairing up p) ≤ Tp.pairing X A := by
        change _ ≤ (Tp.normSq X + Tp.normSq A - dist X A ^ 2) / 2; rw [hnX, hnA]
        have hsq : dist X A ^ 2 ≤ dist p q ^ 2 := sq_le_sq' (by linarith [dist_nonneg (x := X) (y := A), dist_nonneg (x := p) (y := q)]) hdXA
        linarith
      have hpXB : dist p q ^ 2 + (sgn * s) * (T.pairing up q - T.pairing up p) ≤ Tp.pairing X B := by
        change _ ≤ (Tp.normSq X + Tp.normSq B - dist X B ^ 2) / 2; rw [hnX, hnB]
        have hsq : dist X B ^ 2 ≤ s ^ 2 := sq_le_sq' (by linarith [dist_nonneg (x := X) (y := B)]) hdXB
        linarith
      have hpXY : Tp.normSq X ≤ Tp.pairing X Y := by
        have hadd := Tp.pairing_add hWp X B A
        change Tp.pairing X B + Tp.pairing X A ≤ Tp.pairing X Y at hadd
        linarith
      have hdist0 : dist X Y ^ 2 ≤ 0 := by rw [Tp.dist_sq, hnY]; linarith
      exact dist_eq_zero.mp (by nlinarith [dist_nonneg (x := X) (y := Y)])
    rcases hea with rfl | rfl
    · exact hpar_pair 1 (Or.inl ⟨rfl, rfl, he1 rfl⟩)
    · exact hpar_pair (-1) (Or.inr ⟨rfl, rfl, he2 rfl⟩)
  change TangentCone.log hW p (srShift T hW up um σ q) =
    if 0 ≤ σ then Tp.translate hWp ep σ (Tp.scale 1 (TangentCone.log hW p q))
    else Tp.translate hWp em (-σ) (Tp.scale 1 (TangentCone.log hW p q))
  rw [Tp.scale_one]
  split_ifs with hσ
  · exact hmain σ hσ _ _ (sr_parallel_shift (hW := hW) hop hu1 hq σ).1 (sr_parallel_shift (hW := hW) hop hu1 hp σ).1
      ep (Or.inl rfl) (fun _ => ⟨rfl, rfl⟩) (fun h => by
        exfalso; have := congrArg (Tp.pairing ep) h
        rw [Tp.pairing_self, hop'.2, hne] at this; linarith)
  · exact hmain (-σ) (by linarith) _ _ (sr_parallel_shift (hW := hW) hop hu1 hq σ).1 (sr_parallel_shift (hW := hW) hop hu1 hp σ).1
      em (Or.inr rfl) (fun h => by
        exfalso; have := congrArg (Tp.pairing ep) h.symm
        rw [Tp.pairing_self, hop'.2, hne] at this; linarith) (fun _ => ⟨by simp, by simp⟩)

/-- Explicit 3D Euclidean chart coordinates for `sr_chart3D`. -/
noncomputable def srChartL (pc px nc' pxc' nx' σ τ r : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![σ + τ * pc + r * px, (ztL nc' pxc' nx' τ r).re, (ztL nc' pxc' nx' τ r).im]

/-- **3D Euclidean chart** for a parallel flat half-plane shifted along a unit opposite axis
`(ep, em)`: maps `(σ, τ, r) ↦ srShift ep em σ (ztHP c d x τ r)` isometrically from a convex
subset of `ℝ³`, with explicit coordinates `srChartL`. -/
theorem sr_chart3D {W : Type} [MetricSpace W] {T : ConeData W} {hW : CATZero W}
    {ep em c d x : W} (hopE : T.Opposite ep em) (he1 : T.normSq ep = 1)
    (hopC : T.Opposite c d) (hparX : T.Parallel c d x)
    (hcE : T.Parallel ep em c) (hdE : T.Parallel ep em d) (hxE : T.Parallel ep em x) :
    let pc := T.pairing ep c
    let px := T.pairing ep x
    let nc' := T.normSq c - pc ^ 2
    let nx' := T.normSq x - px ^ 2
    let pxc' := T.pairing c x - pc * px
    let L := srChartL pc px nc' pxc' nx'
    ∃ (C : Set (EuclideanSpace ℝ (Fin 3))) (e : EuclideanSpace ℝ (Fin 3) → W),
      Convex ℝ C ∧
      (∀ u ∈ C, ∀ v ∈ C, dist (e u) (e v) = dist u v) ∧
      ∀ σ τ r : ℝ, 0 ≤ r →
        L σ τ r ∈ C ∧
        e (L σ τ r) = srShift T hW ep em σ (ztHP T hW c d x τ r) ∧
        (L σ τ r) 0 = σ + τ * pc + r * px ∧
        L σ τ r = L 0 τ r + σ • EuclideanSpace.single 0 1 := by
  intro pc px nc' nx' pxc' L
  have hparHP : ∀ τ r, 0 ≤ r →
      T.Parallel ep em (ztHP T hW c d x τ r) ∧
      T.pairing ep (ztHP T hW c d x τ r) = τ * pc + r * px := by
    intro τ r hr
    unfold ztHP ConeData.translate
    split_ifs with hτ
    · have h := sr_parallel_add (hW := hW) hopE (T.parallel_scale hxE hr) (T.parallel_scale hcE hτ)
      rw [T.pairing_scale_right hr, T.pairing_scale_right hτ] at h
      exact ⟨h.1, by linarith [h.2]⟩
    · have hτ' : 0 ≤ -τ := by linarith
      have h := sr_parallel_add (hW := hW) hopE (T.parallel_scale hxE hr) (T.parallel_scale hdE hτ')
      rw [T.pairing_scale_right hr, T.pairing_scale_right hτ'] at h
      have hdp : T.pairing ep d = -pc := by
        have h0 := sr_parallel_add (hW := hW) hopE hcE hdE
        have hcd0 : T.add hW c d = T.vertex := by
          apply dist_eq_zero.mp; rw [dist_comm]
          have hns := T.normSq_add hW c d
          rw [hopC.2, ← hopC.1] at hns
          unfold ConeData.normSq at hns
          nlinarith [dist_nonneg (x := T.vertex) (y := T.add hW c d)]
        have hpv : T.pairing ep T.vertex = 0 := by
          unfold ConeData.pairing ConeData.normSq; simp [dist_self, dist_comm]
        rw [hcd0, hpv] at h0; linarith
      rw [hdp] at h; exact ⟨h.1, by linarith [h.2]⟩
  have hdist_all : ∀ σ τ r σ' τ' r', 0 ≤ r → 0 ≤ r' →
      dist (srShift T hW ep em σ (ztHP T hW c d x τ r))
        (srShift T hW ep em σ' (ztHP T hW c d x τ' r')) ^ 2 =
      ((σ - σ') + (τ - τ') * pc + (r - r') * px) ^ 2 +
        (r - r') ^ 2 * nx' + 2 * (τ - τ') * (r - r') * pxc' + (τ - τ') ^ 2 * nc' := by
    intro σ τ r σ' τ' r' hr hr'
    have h1 := hparHP τ r hr; have h2 := hparHP τ' r' hr'
    rw [sr_shift_dist_sq hopE he1 h1.1 h2.1, h1.2, h2.2, zt_dist_HP hopC hparX hr hr']
    simp only [nc', nx', pxc']; ring
  have hnc' : 0 ≤ nc' := by
    have := zt_pairing_sq_le (T := T) ep c; rw [he1, one_mul] at this; linarith
  have hnx' : 0 ≤ nx' := by
    have := zt_pairing_sq_le (T := T) ep x; rw [he1, one_mul] at this; linarith
  have hcs' : pxc' ^ 2 ≤ nc' * nx' := by
    have hq : ∀ a b : ℝ, 0 ≤ b → 0 ≤ b ^ 2 * nx' + 2 * a * b * pxc' + a ^ 2 * nc' := fun a b hb => by
      have h := hdist_all (-(a * pc + b * px)) a b 0 0 0 hb le_rfl
      have hnn : 0 ≤ dist (srShift T hW ep em (-(a * pc + b * px)) (ztHP T hW c d x a b))
          (srShift T hW ep em 0 (ztHP T hW c d x 0 0)) ^ 2 := sq_nonneg _
      linarith
    rcases eq_or_lt_of_le hnc' with h0 | hpos
    · have hq1 := hq (-pxc') 1 zero_le_one
      have hq2 := hq pxc' 1 zero_le_one
      have hq3 : ∀ k : ℝ, 0 ≤ nx' + 2 * k * pxc' := fun k => by
        have := hq k 1 zero_le_one; rw [← h0] at this; linarith
      by_contra hne
      have hp0 : pxc' ≠ 0 := fun hp => hne (by rw [hp, ← h0]; norm_num)
      have := hq3 (-(nx' + 1) / (2 * pxc'))
      have : 2 * (-(nx' + 1) / (2 * pxc')) * pxc' = -(nx' + 1) := by field_simp [hp0]
      linarith
    · have := hq (-pxc') nc' hnc'
      nlinarith
  let C : Set (EuclideanSpace ℝ (Fin 3)) := {u | ∃ σ τ r, 0 ≤ r ∧ L σ τ r = u}
  let e : EuclideanSpace ℝ (Fin 3) → W := fun u =>
    if hu : ∃ σ τ r, 0 ≤ r ∧ L σ τ r = u then
      srShift T hW ep em hu.choose (ztHP T hW c d x hu.choose_spec.choose hu.choose_spec.choose_spec.choose)
    else T.vertex
  have hLdist : ∀ σ τ r σ' τ' r', 0 ≤ r → 0 ≤ r' →
      dist (srShift T hW ep em σ (ztHP T hW c d x τ r))
        (srShift T hW ep em σ' (ztHP T hW c d x τ' r')) = dist (L σ τ r) (L σ' τ' r') := by
    intro σ τ r σ' τ' r' hr hr'
    have hsq : dist (srShift T hW ep em σ (ztHP T hW c d x τ r))
        (srShift T hW ep em σ' (ztHP T hW c d x τ' r')) ^ 2 = dist (L σ τ r) (L σ' τ' r') ^ 2 := by
      rw [hdist_all σ τ r σ' τ' r' hr hr', dist_eq_norm, EuclideanSpace.norm_sq_eq]
      simp only [Fin.sum_univ_three, PiLp.sub_apply, L, srChartL, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Real.norm_eq_abs, sq_abs]
      have hz2 := ztL_norm_sq hnc' hnx' hcs' (τ - τ') (r - r')
      rw [← ztL_sub, Complex.sq_norm, Complex.normSq_apply] at hz2
      simp only [Complex.sub_re, Complex.sub_im] at hz2
      linarith
    exact (pow_left_inj₀ dist_nonneg dist_nonneg (by norm_num : 2 ≠ 0)).mp hsq
  have he_eq : ∀ σ τ r, 0 ≤ r → e (L σ τ r) = srShift T hW ep em σ (ztHP T hW c d x τ r) := by
    intro σ τ r hr
    have hu : ∃ σ' τ' r', 0 ≤ r' ∧ L σ' τ' r' = L σ τ r := ⟨σ, τ, r, hr, rfl⟩
    have hev : e (L σ τ r) = srShift T hW ep em hu.choose
        (ztHP T hW c d x hu.choose_spec.choose hu.choose_spec.choose_spec.choose) := by
      simp only [e, dite_cond_eq_true (eq_true hu)]
    rw [hev]
    apply dist_eq_zero.mp
    rw [hLdist _ _ _ _ _ _ hu.choose_spec.choose_spec.choose_spec.1 hr,
      hu.choose_spec.choose_spec.choose_spec.2, dist_self]
  refine ⟨C, e, ?_, ?_, fun σ τ r hr => ⟨⟨σ, τ, r, hr, rfl⟩, he_eq σ τ r hr, by simp [L, srChartL], by
    ext i; fin_cases i <;> simp [L, srChartL] <;> ring⟩⟩
  · rintro u ⟨σ, τ, r, hr, rfl⟩ v ⟨σ', τ', r', hr', rfl⟩ a b ha hb _
    refine ⟨a * σ + b * σ', a * τ + b * τ', a * r + b * r', by positivity, ?_⟩
    have hc := ztL_comb nc' pxc' nx' τ r τ' r' a b
    ext i; fin_cases i <;> simp [L, srChartL]
    · ring
    · have := congrArg Complex.re hc; simp at this; linarith
    · have := congrArg Complex.im hc; simp at this; linarith
  · rintro u ⟨σ, τ, r, hr, rfl⟩ v ⟨σ', τ', r', hr', rfl⟩
    rw [he_eq σ τ r hr, he_eq σ' τ' r' hr', hLdist _ _ _ _ _ _ hr hr']

/-- `srShift σ` is an isometry of `Parallel up um` that commutes with segments and preserves
`dist (log P x) (log P y)`. -/
theorem sr_shift_segment {W : Type*} [MetricSpace W] {T : ConeData W} {hW : CATZero W}
    {up um x y : W} (hop : T.Opposite up um) (hu1 : T.normSq up = 1)
    (hx : T.Parallel up um x) (hy : T.Parallel up um y) (σ : ℝ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    srShift T hW up um σ (CATZero.segment hW x y t) =
      CATZero.segment hW (srShift T hW up um σ x) (srShift T hW up um σ y) t := by
  have hdiso : ∀ {a b : W}, T.Parallel up um a → T.Parallel up um b →
      dist (srShift T hW up um σ a) (srShift T hW up um σ b) = dist a b := fun {a b} ha hb => by
    have h := sr_shift_dist_sq (hW := hW) hop hu1 ha hb σ σ
    have hsq : dist (srShift T hW up um σ a) (srShift T hW up um σ b) ^ 2 = dist a b ^ 2 := by linarith
    exact (pow_left_inj₀ dist_nonneg dist_nonneg (by norm_num : 2 ≠ 0)).mp hsq
  have hseg : T.Parallel up um (CATZero.segment hW x y t) := (sr_parallel_segment (hW := hW) hop hx hy ht).1
  exact CATZero.eq_segment_of_dist hW ht
    (by rw [hdiso hx hseg, hdiso hx hy]; exact CATZero.segment_left hW x y ht)
    (by rw [hdiso hseg hy, hdiso hx hy]; exact CATZero.segment_right hW x y ht)

theorem sr_dist_log_shift {W : Type*} [MetricSpace W] {T : ConeData W} {hW : CATZero W}
    {up um p x y : W} (hop : T.Opposite up um) (hu1 : T.normSq up = 1)
    (hp : T.Parallel up um p) (hx : T.Parallel up um x) (hy : T.Parallel up um y) (σ : ℝ) :
    dist (TangentCone.log hW (srShift T hW up um σ p) (srShift T hW up um σ x))
         (TangentCone.log hW (srShift T hW up um σ p) (srShift T hW up um σ y)) =
      dist (TangentCone.log hW p x) (TangentCone.log hW p y) := by
  have h1 := TangentCone.approxDist_tendsto hW p (TangentRay.log hW p x) (TangentRay.log hW p y)
  have h2 := TangentCone.approxDist_tendsto hW (srShift T hW up um σ p)
    (TangentRay.log hW (srShift T hW up um σ p) (srShift T hW up um σ x))
    (TangentRay.log hW (srShift T hW up um σ p) (srShift T hW up um σ y))
  have hev : ∀ᶠ n : ℕ in atTop,
      TangentCone.approxDist hW (srShift T hW up um σ p)
        (TangentRay.log hW (srShift T hW up um σ p) (srShift T hW up um σ x))
        (TangentRay.log hW (srShift T hW up um σ p) (srShift T hW up um σ y)) n =
      TangentCone.approxDist hW p (TangentRay.log hW p x) (TangentRay.log hW p y) n := by
    filter_upwards [(tendsto_nhds_of_tendsto_nhdsWithin TangentCone.shrink_tendsto).eventually (ge_mem_nhds zero_lt_one)] with n hn
    simp only [TangentCone.approxDist, TangentCone.atScale, TangentRay.log, NNReal.coe_one, mul_one]
    have ht : TangentCone.shrink n ∈ Icc (0 : ℝ) 1 := ⟨(TangentCone.shrink_pos n).le, hn⟩
    rw [← sr_shift_segment hop hu1 hp hx σ ht, ← sr_shift_segment hop hu1 hp hy σ ht]
    have hsx := (sr_parallel_segment (hW := hW) hop hp hx ht).1
    have hsy := (sr_parallel_segment (hW := hW) hop hp hy ht).1
    have hsq : dist (srShift T hW up um σ (CATZero.segment hW p x (TangentCone.shrink n)))
        (srShift T hW up um σ (CATZero.segment hW p y (TangentCone.shrink n))) ^ 2 =
        dist (CATZero.segment hW p x (TangentCone.shrink n))
        (CATZero.segment hW p y (TangentCone.shrink n)) ^ 2 := by
      have h := sr_shift_dist_sq (hW := hW) hop hu1 hsx hsy σ σ; linarith
    rw [(pow_left_inj₀ dist_nonneg dist_nonneg (by norm_num : 2 ≠ 0)).mp hsq]
  have h2' := h2.congr' hev
  have hlim := tendsto_nhds_unique h2' h1
  change dist (UniformSpace.Completion.coe' _) (UniformSpace.Completion.coe' _) =
    dist (UniformSpace.Completion.coe' _) (UniformSpace.Completion.coe' _)
  rw [UniformSpace.Completion.dist_eq, UniformSpace.Completion.dist_eq]
  exact hlim

set_option maxHeartbeats 600000 in
/-- Lower bound on `H.diagonal (insert (shift (σ + δ) (w 1)) (shift σ '' {w 0, w 1, w 2}))`
at a differentiability contact `P = [w i, w j](l)`, in terms of `meanWidth` in `ℝ³`. -/

theorem sr_cat0_barycenter {Y : Type} [MetricSpace Y] [CompleteSpace Y] (hY : CATZero Y)
    {k : ℕ} (hk : 0 < k) (x : Fin k → Y) (m : Fin k → ℝ) (hm : ∀ i, 0 < m i) :
    ∃! p : Y, ∀ y : Y, ∑ i, m i * dist p (x i) ^ 2 ≤ ∑ i, m i * dist y (x i) ^ 2 := by
  haveI : Nonempty Y := ⟨x ⟨0, hk⟩⟩
  set W := ∑ i, m i
  have hW : 0 < W := Finset.sum_pos (fun i _ => hm i) ⟨⟨0, hk⟩, Finset.mem_univ _⟩
  let F : Y → ℝ := fun z => (∑ i, m i * dist z (x i) ^ 2) / W
  have hF : Continuous F := by dsimp only [F]; fun_prop
  have hb : BddBelow (Set.range F) := ⟨0, by
    rintro _ ⟨z, rfl⟩
    exact div_nonneg (Finset.sum_nonneg fun i _ => mul_nonneg (hm i).le (sq_nonneg _)) hW.le⟩
  have hc : ∀ a b, F (CATZero.mid hY a b) ≤ (F a + F b) / 2 - dist a b ^ 2 / 4 := by
    intro a b
    dsimp only [F]
    rw [div_le_iff₀ hW]
    have hsum : ∑ i, m i * dist (CATZero.mid hY a b) (x i) ^ 2 ≤
        (∑ i, m i * dist a (x i) ^ 2 + ∑ i, m i * dist b (x i) ^ 2) / 2 - W * dist a b ^ 2 / 4 := by
      have hterm : ∀ i, m i * dist (CATZero.mid hY a b) (x i) ^ 2 ≤
          (m i * dist a (x i) ^ 2 + m i * dist b (x i) ^ 2) / 2 - m i * dist a b ^ 2 / 4 := fun i => by
        have hcn := CATZero.mid_cn hY a b (x i)
        rw [dist_comm (x i), dist_comm (x i), dist_comm (x i)] at hcn
        nlinarith [hm i]
      calc _ ≤ ∑ i, ((m i * dist a (x i) ^ 2 + m i * dist b (x i) ^ 2) / 2 - m i * dist a b ^ 2 / 4) :=
            Finset.sum_le_sum fun i _ => hterm i
        _ = _ := by
            rw [Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.sum_div, Finset.sum_add_distrib,
              ← Finset.sum_mul]
    have hmul : ((∑ i, m i * dist a (x i) ^ 2) / W + (∑ i, m i * dist b (x i) ^ 2) / W) / 2 * W =
        (∑ i, m i * dist a (x i) ^ 2 + ∑ i, m i * dist b (x i) ^ 2) / 2 := by field_simp [hW.ne']
    rw [sub_mul, hmul]; linarith
  obtain ⟨p, hp⟩ := HyperbolicObstruction.strongly_convex_minimum (CATZero.mid hY) F hF hb hc
  have hv := HyperbolicObstruction.strongly_convex_variance (CATZero.mid hY)
    (fun a b => CATZero.dist_left_mid hY a b) F hc p hp
  have hpF : ∀ y, ∑ i, m i * dist p (x i) ^ 2 ≤ ∑ i, m i * dist y (x i) ^ 2 := fun y =>
    (div_le_div_iff_of_pos_right hW).1 (hp y)
  refine ⟨p, hpF, fun q hq => ?_⟩
  have h1 := hv q
  have h2 : F q ≤ F p := div_le_div_of_nonneg_right (hq p) hW.le
  exact (dist_eq_zero.1 (by nlinarith [dist_nonneg (x := p) (y := q)])).symm

/-- Differentiability points of `ν ↦ dist vk ([vi, vj](ν))²` accumulate at every interior `l ∈ (0,1)`. -/
theorem sr_diff_seq {Y : Type} [MetricSpace Y] (hY : CATZero Y) (vi vj vk : Y)
    {l : ℝ} (hl0 : 0 < l) (hl1 : l < 1) :
    ∃ (μ f' : ℕ → ℝ),
      (∀ n, 0 < μ n ∧ μ n < 1) ∧
      Tendsto μ atTop (𝓝 l) ∧
      ∀ n, HasDerivAt (fun ν => dist vk (CATZero.segment hY vi vj ν) ^ 2) (f' n) (μ n) := by
  set seg := CATZero.segment hY vi vj
  set D := dist vi vj
  have hsd : ∀ μ ∈ Icc (0 : ℝ) 1, ∀ ν ∈ Icc (0 : ℝ) 1, dist (seg μ) (seg ν) = |μ - ν| * D :=
    (CATZero.segment_spec hY vi vj).2.2
  let pr : ℝ → ℝ := fun μ => (Set.projIcc (0 : ℝ) 1 zero_le_one μ : ℝ)
  have hpr : ∀ μ, pr μ ∈ Icc (0 : ℝ) 1 := fun μ => (Set.projIcc (0 : ℝ) 1 zero_le_one μ).2
  set R := dist vk vi + D
  let g : ℝ → ℝ := fun μ => dist vk (seg (pr μ)) ^ 2
  have hbd : ∀ μ, dist vk (seg (pr μ)) ≤ R := fun μ => by
    have h0 := hsd (pr μ) (hpr μ) 0 ⟨le_rfl, zero_le_one⟩
    have h00 : seg 0 = vi := (CATZero.segment_spec hY vi vj).1
    rw [h00] at h0
    have ht := dist_triangle vk vi (seg (pr μ))
    have : |pr μ - 0| * D ≤ D := by
      rw [sub_zero, abs_of_nonneg (hpr μ).1]
      exact mul_le_of_le_one_left dist_nonneg (hpr μ).2
    rw [dist_comm vi] at ht; simp only [R]; linarith
  have hlip : LipschitzWith (2 * R * D).toNNReal g := by
    apply LipschitzWith.of_dist_le'
    intro μ ν
    have hd := hsd (pr μ) (hpr μ) (pr ν) (hpr ν)
    have hp' := Set.abs_projIcc_sub_projIcc (a := (0 : ℝ)) (b := 1) (c := μ) (d := ν) zero_le_one
    have htri := abs_dist_sub_le (seg (pr μ)) (seg (pr ν)) vk
    rw [dist_comm (seg (pr μ)) vk, dist_comm (seg (pr ν)) vk, hd] at htri
    rw [Real.dist_eq, Real.dist_eq]; simp only [g]
    have hb1 := hbd μ; have hb2 := hbd ν; have hD := dist_nonneg (x := vi) (y := vj)
    rw [sq_sub_sq, abs_mul]
    have hsum : |dist vk (seg (pr μ)) + dist vk (seg (pr ν))| ≤ 2 * R := by
      rw [abs_of_nonneg (by positivity)]; linarith
    have hdiff : |dist vk (seg (pr μ)) - dist vk (seg (pr ν))| ≤ D * |μ - ν| := by
      calc _ ≤ |pr μ - pr ν| * D := htri
        _ ≤ |μ - ν| * D := mul_le_mul_of_nonneg_right hp' hD
        _ = D * |μ - ν| := mul_comm _ _
    calc _ ≤ (2 * R) * (D * |μ - ν|) := mul_le_mul hsum hdiff (abs_nonneg _) (by positivity)
      _ = 2 * R * D * |μ - ν| := by ring
  have hae := hlip.ae_differentiableAt (μ := (volume : Measure ℝ))
  have hpt : ∀ n : ℕ, ∃ μ, 0 < μ ∧ μ < 1 ∧ |μ - l| < 1 / ((n : ℝ) + 1) ∧ DifferentiableAt ℝ g μ := by
    intro n
    set δ := min (1 / ((n : ℝ) + 1)) (min l (1 - l))
    have hδ : 0 < δ := lt_min (by positivity) (lt_min hl0 (by linarith))
    have hvol : (volume : Measure ℝ) (Ioo (l - δ) (l + δ)) ≠ 0 := by
      rw [Real.volume_Ioo]; simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le]; linarith
    obtain ⟨μ, hμ, hdμ⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hvol (ae_restrict_of_ae hae)
    have h1 : δ ≤ 1 / ((n : ℝ) + 1) := min_le_left _ _
    have h2 : δ ≤ l := (min_le_right _ _).trans (min_le_left _ _)
    have h3 : δ ≤ 1 - l := (min_le_right _ _).trans (min_le_right _ _)
    refine ⟨μ, by linarith [hμ.1], by linarith [hμ.2], ?_, hdμ⟩
    rw [abs_lt]; constructor <;> linarith [hμ.1, hμ.2]
  choose μ hμ0 hμ1 hμl hμd using hpt
  refine ⟨μ, fun n => deriv g (μ n), fun n => ⟨hμ0 n, hμ1 n⟩, ?_, fun n => ?_⟩
  · rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨N, fun n hn => ?_⟩
    rw [Real.dist_eq]
    have h1 : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)
    linarith [hμl n]
  · apply (hμd n).hasDerivAt.congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds (hμ0 n) (hμ1 n)] with ν hν
    simp only [g, pr, Set.projIcc_of_mem zero_le_one ⟨hν.1.le, hν.2.le⟩]

/-- Positivity and upper-side identities for `(s, e, t)` on the open simplex `(z₀, z₁, z₂) > 0`. -/
theorem sr_simplex_facts (z₀ z₁ z₂ : ℝ) (hz₀ : 0 < z₀) (hz₁ : 0 < z₁) (hz₂ : 0 < z₂) :
    let s : Fin 3 → ℝ := ![fs z₀ z₁ z₂ z₀, fs z₀ z₁ z₂ z₁, fs z₀ z₁ z₂ z₂]
    let e : ℝ := s 0 + s 1 + s 2 - 2
    let t : Fin 3 → ℝ := fun k => 2 * s k - e
    0 < e ∧ (∀ k, 0 < s k ∧ s k < 1 ∧ 0 < t k) := by
  intro s e t
  have hΔ : 0 < fDelta z₀ z₁ z₂ := zb_fDelta_pos z₀ z₁ z₂ hz₀ hz₁ hz₂
  have he_eq : e = 2 * z₀ * z₁ * z₂ / fDelta z₀ z₁ z₂ := by
    simp only [e, s, fs, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    rw [← add_div, ← add_div, eq_div_iff hΔ.ne', sub_mul, div_mul_cancel₀ _ hΔ.ne']
    unfold fS fDelta fZ; ring
  have hs0_pos : 0 < s 0 := by
    simp only [s, fs, Matrix.cons_val_zero]
    refine div_pos ?_ hΔ; unfold fS fZ; nlinarith [mul_pos hz₁ hz₂, mul_pos hz₀ hz₁, mul_pos hz₀ hz₂]
  have hs1_pos : 0 < s 1 := by
    simp only [s, fs, Matrix.cons_val_one, Matrix.cons_val_zero]
    refine div_pos ?_ hΔ; unfold fS fZ; nlinarith [mul_pos hz₁ hz₂, mul_pos hz₀ hz₁, mul_pos hz₀ hz₂]
  have hs2_pos : 0 < s 2 := by
    simp only [s, fs, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    refine div_pos ?_ hΔ; unfold fS fZ; nlinarith [mul_pos hz₁ hz₂, mul_pos hz₀ hz₁, mul_pos hz₀ hz₂]
  have hs0_lt : s 0 < 1 := by
    simp only [s, fs, Matrix.cons_val_zero]
    rw [div_lt_one hΔ]
    have hdiff : fDelta z₀ z₁ z₂ - fS z₀ z₁ z₂ z₀ = (z₁ + z₂) * (z₁ * z₂) := by unfold fDelta fS fZ; ring
    have : 0 < (z₁ + z₂) * (z₁ * z₂) := by positivity
    linarith
  have hs1_lt : s 1 < 1 := by
    simp only [s, fs, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [div_lt_one hΔ]
    have hdiff : fDelta z₀ z₁ z₂ - fS z₀ z₁ z₂ z₁ = (z₀ + z₂) * (z₀ * z₂) := by unfold fDelta fS fZ; ring
    have : 0 < (z₀ + z₂) * (z₀ * z₂) := by positivity
    linarith
  have hs2_lt : s 2 < 1 := by
    simp only [s, fs, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    rw [div_lt_one hΔ]
    have hdiff : fDelta z₀ z₁ z₂ - fS z₀ z₁ z₂ z₂ = (z₀ + z₁) * (z₀ * z₁) := by unfold fDelta fS fZ; ring
    have : 0 < (z₀ + z₁) * (z₀ * z₁) := by positivity
    linarith
  have ht_pos : ∀ k : Fin 3, 0 < t k := fun k => by
    have hR0 : 0 < fR z₀ z₁ z₂ z₁ z₂ := by unfold fR fZ; nlinarith [mul_pos hz₁ hz₂, mul_pos hz₀ hz₁, mul_pos hz₀ hz₂]
    have hR1 : 0 < fR z₀ z₁ z₂ z₂ z₀ := by unfold fR fZ; nlinarith [mul_pos hz₁ hz₂, mul_pos hz₀ hz₁, mul_pos hz₀ hz₂]
    have hR2 : 0 < fR z₀ z₁ z₂ z₀ z₁ := by unfold fR fZ; nlinarith [mul_pos hz₁ hz₂, mul_pos hz₀ hz₁, mul_pos hz₀ hz₂]
    fin_cases k <;> simp only [t, Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk]
    · have : 2 * s 0 - e = 2 * z₀ * fR z₀ z₁ z₂ z₁ z₂ / fDelta z₀ z₁ z₂ := by
        rw [he_eq]; simp only [s, fs, Matrix.cons_val_zero]
        rw [mul_div_assoc', ← sub_div]; congr 1; unfold fS fR fZ; ring
      rw [this]; positivity
    · have : 2 * s 1 - e = 2 * z₁ * fR z₀ z₁ z₂ z₂ z₀ / fDelta z₀ z₁ z₂ := by
        rw [he_eq]; simp only [s, fs, Matrix.cons_val_one, Matrix.cons_val_zero]
        rw [mul_div_assoc', ← sub_div]; congr 1; unfold fS fR fZ; ring
      rw [this]; positivity
    · have : 2 * s 2 - e = 2 * z₂ * fR z₀ z₁ z₂ z₀ z₁ / fDelta z₀ z₁ z₂ := by
        rw [he_eq]; simp only [s, fs, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
        rw [mul_div_assoc', ← sub_div]; congr 1; unfold fS fR fZ; ring
      rw [this]; positivity
  refine ⟨by rw [he_eq]; positivity, fun k => ?_⟩
  fin_cases k
  · exact ⟨hs0_pos, hs0_lt, ht_pos 0⟩
  · exact ⟨hs1_pos, hs1_lt, ht_pos 1⟩
  · exact ⟨hs2_pos, hs2_lt, ht_pos 2⟩

/-- From a chord-triangle bound at the `wj/(wi+wj)`-point of `[w i, w j]` in `T_p Y` (where `p`
is the `m`-barycenter of `v`), deduce the (B.1) inequality via `zb_sector` and `zb_B1_alg`. -/
theorem sr_B1_from_chord
    {Y : Type} [MetricSpace Y] (hY : CATZero Y) (v : Fin 3 → Y)
    (p : Y) (m : Fin 3 → ℝ) (hm0 : ∀ a, 0 < m a)
    (hmin : ∀ y : Y, ∑ a, m a * dist p (v a) ^ 2 ≤ ∑ a, m a * dist y (v a) ^ 2)
    {k i j : Fin 3} (hki : k ≠ i) (hkj : k ≠ j) (hij : i ≠ j)
    {wi wj p0 q0 : ℝ} (hwi : 0 < wi) (hwj : 0 < wj)
    (hineq :
      let w : Fin 3 → TangentCone hY p := fun a => TangentCone.log hY p (v a)
      let P := CATZero.segment (TangentCone.catZero hY p) (w i) (w j) (wj / (wi + wj))
      (1 - wj / (wi + wj)) * dist P (w i) ^ 2 + (wj / (wi + wj)) * dist P (w j) ^ 2 +
        dist P (w k) ^ 2 ≤ (1 - wj / (wi + wj)) * p0 ^ 2 + (wj / (wi + wj)) * q0 ^ 2) :
    let r : Fin 3 → ℝ := fun a => dist p (v a)
    let d : Fin 3 → ℝ := ![dist (TangentCone.log hY p (v 1)) (TangentCone.log hY p (v 2)),
                           dist (TangentCone.log hY p (v 0)) (TangentCone.log hY p (v 2)),
                           dist (TangentCone.log hY p (v 0)) (TangentCone.log hY p (v 1))]
    let D := zbD m r d
    wi * (d j ^ 2 - 2 * D i / m k) + wj * (d i ^ 2 - 2 * D j / m k) ≤ wi * p0 ^ 2 + wj * q0 ^ 2 := by
  intro r d D
  have hY2 := TangentCone.catZero hY p
  set T2 := TangentCone.coneData hY p
  set w : Fin 3 → TangentCone hY p := fun a => TangentCone.log hY p (v a)
  have hk_eq : zbThird i j = k := by
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all [zbThird]
  have hW : 0 < wi + wj := by linarith
  set l := wj / (wi + wj)
  have hl0 : 0 < l := div_pos hwj hW
  have hl1 : l < 1 := (div_lt_one hW).mpr (by linarith)
  set P := CATZero.segment hY2 (w i) (w j) l
  have hpair_G : ∀ a b : Fin 3, T2.pairing (w a) (w b) = zbG r d a b := fun a b => by
    by_cases hab : a = b
    · subst hab; rw [T2.pairing_self, TangentCone.normSq_log, zbG_self]
    · rw [zbG_ne r d hab]; unfold ConeData.pairing
      rw [TangentCone.normSq_log, TangentCone.normSq_log]
      have hd_eq : dist (w a) (w b) = d (zbThird a b) := by
        fin_cases a <;> fin_cases b <;> simp only [ne_eq, not_true_eq_false] at hab <;>
          simp only [d, zbThird, w, Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
            Matrix.tail_cons] <;> first | rfl | exact dist_comm _ _
      rw [hd_eq]
  obtain ⟨hs1, hs2, hs3⟩ := zb_sector T2 hY2 (w i) (w j) l hl0.le hl1.le
  rw [TangentCone.normSq_log, hpair_G i j] at hs1
  rw [TangentCone.normSq_log, hpair_G i j] at hs2
  rw [TangentCone.normSq_log, TangentCone.normSq_log, hpair_G i j] at hs3
  have e1 : (wi + wj) * (1 - l) = wi := by simp only [l]; field_simp [hW.ne']; ring
  have e2 : (wi + wj) * l = wj := by simp only [l]; field_simp [hW.ne']
  have h1 : (wi + wj) * T2.pairing P (w i) = wi * r i ^ 2 + wj * zbG r d i j := by
    rw [hs1]; linear_combination e1 * r i ^ 2 + e2 * zbG r d i j
  have h2 : (wi + wj) * T2.pairing P (w j) = wi * zbG r d i j + wj * r j ^ 2 := by
    rw [hs2]; linear_combination e1 * zbG r d i j + e2 * r j ^ 2
  have h3 : (wi + wj) ^ 2 * T2.normSq P =
      wi ^ 2 * r i ^ 2 + 2 * wi * wj * zbG r d i j + wj ^ 2 * r j ^ 2 := by
    rw [hs3]
    calc (wi + wj) ^ 2 * ((1 - l) ^ 2 * r i ^ 2 + 2 * l * (1 - l) * zbG r d i j + l ^ 2 * r j ^ 2)
        = ((wi + wj) * (1 - l)) ^ 2 * r i ^ 2 + 2 * ((wi + wj) * (1 - l)) * ((wi + wj) * l) * zbG r d i j +
            ((wi + wj) * l) ^ 2 * r j ^ 2 := by ring
      _ = wi ^ 2 * r i ^ 2 + 2 * wi * wj * zbG r d i j + wj ^ 2 * r j ^ 2 := by rw [e1, e2]
  have hc : wi * (T2.normSq P + r i ^ 2 - 2 * T2.pairing P (w i)) +
      wj * (T2.normSq P + r j ^ 2 - 2 * T2.pairing P (w j)) +
      (wi + wj) * (T2.normSq P + r k ^ 2 - 2 * T2.pairing P (w k)) ≤ wi * p0 ^ 2 + wj * q0 ^ 2 := by
    have hdP : ∀ a : Fin 3, dist P (w a) ^ 2 = T2.normSq P + r a ^ 2 - 2 * T2.pairing P (w a) := fun a => by
      rw [T2.dist_sq, TangentCone.normSq_log]
    rw [← hdP i, ← hdP j, ← hdP k]
    have hmul := mul_le_mul_of_nonneg_left hineq hW.le
    calc wi * dist P (w i) ^ 2 + wj * dist P (w j) ^ 2 + (wi + wj) * dist P (w k) ^ 2
        = ((wi + wj) * (1 - l)) * dist P (w i) ^ 2 + ((wi + wj) * l) * dist P (w j) ^ 2 +
            (wi + wj) * dist P (w k) ^ 2 := by rw [e1, e2]
      _ = (wi + wj) * ((1 - l) * dist P (w i) ^ 2 + l * dist P (w j) ^ 2 + dist P (w k) ^ 2) := by ring
      _ ≤ (wi + wj) * ((1 - l) * p0 ^ 2 + l * q0 ^ 2) := hmul
      _ = ((wi + wj) * (1 - l)) * p0 ^ 2 + ((wi + wj) * l) * q0 ^ 2 := by ring
      _ = wi * p0 ^ 2 + wj * q0 ^ 2 := by rw [e1, e2]
  have hfv := zb_wpairing_cone hY p v m (fun a => (hm0 a).le) hmin P
  rw [zb_sum_three i j hij, hk_eq] at hfv
  have halg := zb_B1_alg wi wj (m i) (m j) (m k) (r i) (r j) (r k) (d i) (d j) (zbG r d i j)
    (T2.pairing P (w i)) (T2.pairing P (w j)) (T2.pairing P (w k)) (T2.normSq P) p0 q0
    hwi hwj (hm0 k) h1 h2 h3 hc hfv
  have hDi : D i = -(m i * r i ^ 2 + m j * zbG r d i j + m k * ((r i ^ 2 + r k ^ 2 - d j ^ 2) / 2)) := by
    simp only [D, zbD, zb_sum_three i j hij, hk_eq, zbG_self, zbG_ne r d hki.symm,
      zbThird_left i j hij]
    rw [show zbThird i k = j by fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all [zbThird]]
    ring
  have hDj : D j = -(m i * zbG r d i j + m j * r j ^ 2 + m k * ((r j ^ 2 + r k ^ 2 - d i ^ 2) / 2)) := by
    simp only [D, zbD, zb_sum_three i j hij, hk_eq, zbG_self, zbG_comm r d j i, zbG_ne r d hkj.symm]
    rw [show zbThird j k = i by fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all [zbThird]]
    ring
  rw [hDi, hDj]; exact halg

end ParallelChart

end Modular
end APSPResearch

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
# Contact-Geometry Price Bound — Geometric Hemisphere Pair Bound (ModSrContactHemi)
-/

namespace APSPResearch
namespace Modular

open Classical Filter Topology MeasureTheory ProbabilityTheory Set
open OAI OAI.HyperbolicObstruction OAI.LinearAlgebra.SpectralBooks
open scoped RealInnerProductSpace

section HemispherePairBound

set_option maxHeartbeats 600000 in
theorem sr_contact_shifted_meanWidth
    {W : Type} [MetricSpace W] {T : ConeData W} {hW : CATZero W}
    (H : SpectralPlacementPrices ℂ W)
    {up um : W} (hop : T.Opposite up um) (hu1 : T.normSq up = 1)
    (w : Fin 3 → W) (hw : ∀ a, T.Parallel up um (w a))
    {z : ℝ} (hcoord : T.pairing up (w 0) - T.pairing up (w 1) = -z / 2 ∧
      T.pairing up (w 2) - T.pairing up (w 1) = z / 2)
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    {l f' : ℝ} (hl0 : 0 < l) (hl1 : l < 1)
    (hf : HasDerivAt (fun μ => dist (w k) (CATZero.segment hW (w i) (w j) μ) ^ 2) f' l) :
    ∃ p0 p1 p2 : EuclideanSpace ℝ (Fin 3),
      p0 0 = -z / 2 ∧ p1 = 0 ∧ p2 0 = z / 2 ∧
      dist p1 p2 = dist (TangentCone.log hW (CATZero.segment hW (w i) (w j) l) (w 1))
                        (TangentCone.log hW (CATZero.segment hW (w i) (w j) l) (w 2)) ∧
      dist p0 p2 = dist (TangentCone.log hW (CATZero.segment hW (w i) (w j) l) (w 0))
                        (TangentCone.log hW (CATZero.segment hW (w i) (w j) l) (w 2)) ∧
      dist p0 p1 = dist (TangentCone.log hW (CATZero.segment hW (w i) (w j) l) (w 0))
                        (TangentCone.log hW (CATZero.segment hW (w i) (w j) l) (w 1)) ∧
      ∀ σ δ : ℝ,
        meanWidth (insert (δ • EuclideanSpace.single 0 1) ({p0, p1, p2} : Finset _))
            (Finset.insert_nonempty _ _) ≤
          H.diagonal {srShift T hW up um σ (w 0), srShift T hW up um σ (w 1),
            srShift T hW up um σ (w 2), srShift T hW up um (σ + δ) (w 1)} := by
  have hl : l ∈ Icc (0 : ℝ) 1 := ⟨hl0.le, hl1.le⟩
  have h1l : 0 ≤ 1 - l := by linarith
  set P := CATZero.segment hW (w i) (w j) l
  have hPpar : T.Parallel up um P := (sr_parallel_segment (hW := hW) hop (hw i) (hw j) hl).1
  -- Build a fixed Euclidean triangle `{p0, p1, p2}` from `sr_chart3D` at `P` (independent of `σ, δ`).
  have hub0 := zt_parallel_bound hW (w i) (w j) (w k) hl0 hl1 hf
  have hWp0 := TangentCone.catZero hW P
  set Tp0 := TangentCone.coneData hW P
  have hls0 : ∀ {x : W}, T.Parallel up um x → _ := fun hx => sr_log_shift (hW := hW) hop hu1 hPpar hx
  set ep0 := TangentCone.log hW P (srShift T hW up um 1 P)
  set em0 := TangentCone.log hW P (srShift T hW up um (-1) P)
  have hopE0 : Tp0.Opposite ep0 em0 := (hls0 (hw 0)).1
  have he10 : Tp0.normSq ep0 = 1 := (hls0 (hw 0)).2.1
  set li0 := TangentCone.log hW P (w i)
  set lj0 := TangentCone.log hW P (w j)
  set lk0 := TangentCone.log hW P (w k)
  set c0 := Tp0.scale (1 - l) li0
  set d0 := Tp0.scale l lj0
  have hopC0 : Tp0.Opposite c0 d0 := by
    have hPi : dist P (w i) = l * dist (w i) (w j) := by rw [dist_comm]; exact CATZero.segment_left hW (w i) (w j) hl
    have hPj : dist P (w j) = (1 - l) * dist (w i) (w j) := CATZero.segment_right hW (w i) (w j) hl
    have hij_d : dist li0 lj0 = dist (w i) (w j) := by
      have e := TangentCone.log_dist_on_segment hW (w i) (w j) (v := l) (s := 0) (u := 1) hl
        ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
      rw [(CATZero.segment_spec hW (w i) (w j)).1, (CATZero.segment_spec hW (w i) (w j)).2.1] at e; exact e
    have hni : Tp0.normSq li0 = (l * dist (w i) (w j)) ^ 2 := by rw [TangentCone.normSq_log, hPi]
    have hnj : Tp0.normSq lj0 = ((1 - l) * dist (w i) (w j)) ^ 2 := by rw [TangentCone.normSq_log, hPj]
    have hpij : Tp0.pairing li0 lj0 = -(l * (1 - l) * dist (w i) (w j) ^ 2) := by
      unfold ConeData.pairing; rw [hni, hnj, hij_d]; ring
    exact ⟨by rw [Tp0.normSq_scale h1l, Tp0.normSq_scale hl0.le, hni, hnj]; ring,
           by rw [Tp0.pairing_scale h1l hl0.le, hpij, Tp0.normSq_scale h1l, hni]; ring⟩
  have hparC0 : Tp0.Parallel c0 d0 lk0 := by
    have hPi : dist P (w i) = l * dist (w i) (w j) := by rw [dist_comm]; exact CATZero.segment_left hW (w i) (w j) hl
    have hPj : dist P (w j) = (1 - l) * dist (w i) (w j) := CATZero.segment_right hW (w i) (w j) hl
    have hlo := Tp0.opposite_pairing hWp0 hopC0 lk0
    rw [Tp0.pairing_scale_left h1l, Tp0.pairing_scale_left hl0.le] at hlo
    unfold ConeData.Parallel
    rw [Tp0.pairing_scale_left h1l, Tp0.pairing_scale_left hl0.le]
    unfold ConeData.pairing at hlo ⊢
    rw [TangentCone.normSq_log, TangentCone.normSq_log, TangentCone.normSq_log, hPi, hPj] at hlo ⊢
    nlinarith
  obtain ⟨C0, e0, _, he0, hL0⟩ := sr_chart3D (T := Tp0) (hW := hWp0) hopE0 he10 hopC0 hparC0
    (Tp0.parallel_scale (hls0 (hw i)).2.2.1 h1l) (Tp0.parallel_scale (hls0 (hw j)).2.2.1 hl0.le)
    (hls0 (hw k)).2.2.1
  let L0 := srChartL (Tp0.pairing ep0 c0) (Tp0.pairing ep0 lk0)
    (Tp0.normSq c0 - Tp0.pairing ep0 c0 ^ 2)
    (Tp0.pairing c0 lk0 - Tp0.pairing ep0 c0 * Tp0.pairing ep0 lk0)
    (Tp0.normSq lk0 - Tp0.pairing ep0 lk0 ^ 2)
  -- Parameter `(τ_a, r_a)` representing `log P (w a)` in the half-plane `(c0, d0, lk0)`.
  let τp : Fin 3 → ℝ := fun a => if a = i then 1 / (1 - l) else if a = j then -(1 / l) else 0
  let rp : Fin 3 → ℝ := fun a => if a = i then 0 else if a = j then 0 else 1
  have hrp : ∀ a, 0 ≤ rp a := fun a => by dsimp [rp]; split_ifs <;> norm_num
  have hHP_eq : ∀ {W' : Type} [MetricSpace W'] {T' : ConeData W'} {hW' : CATZero W'}
      {ui uj uk : W'} (h1 : T'.scale (1 / (1 - l)) (T'.scale (1 - l) ui) = ui)
      (h2 : T'.scale (1 / l) (T'.scale l uj) = uj) (a : Fin 3),
      ztHP T' hW' (T'.scale (1 - l) ui) (T'.scale l uj) uk (τp a) (rp a) =
        if a = i then ui else if a = j then uj else uk := by
    intro W' _ T' hW' ui uj uk h1 h2 a
    dsimp [τp, rp, ztHP, ConeData.translate]
    have hve : ∀ y : W', T'.add hW' T'.vertex y = y := fun y => by
      have hp0 : T'.pairing T'.vertex y = 0 := by
        unfold ConeData.pairing ConeData.normSq; simp [dist_self]
      have hn0 : T'.normSq T'.vertex = 0 := by unfold ConeData.normSq; simp [dist_self]
      have hns := T'.normSq_add hW' T'.vertex y
      rw [hn0, hp0] at hns
      have hpa := T'.pairing_add hW' y T'.vertex y
      rw [T'.pairing_comm y T'.vertex, hp0, T'.pairing_self] at hpa
      have hd : dist y (T'.add hW' T'.vertex y) ^ 2 ≤ 0 := by rw [T'.dist_sq]; linarith
      exact (dist_eq_zero.mp (by nlinarith [dist_nonneg (x := y) (y := T'.add hW' T'.vertex y)])).symm
    by_cases hai : a = i
    · rw [ite_eq_left_iff.mpr (fun h => absurd hai h), ite_eq_left_iff.mpr (fun h => absurd hai h),
        ite_eq_left_iff.mpr (fun h => absurd hai h),
        ite_eq_left_iff.mpr (fun h => absurd (by positivity : 0 ≤ 1 / (1 - l)) h),
        T'.scale_zero, h1, hve]
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hai), ite_eq_right_iff.mpr (fun h => absurd h hai),
        ite_eq_right_iff.mpr (fun h => absurd h hai)]
      by_cases haj : a = j
      · rw [ite_eq_left_iff.mpr (fun h => absurd haj h), ite_eq_left_iff.mpr (fun h => absurd haj h),
          ite_eq_left_iff.mpr (fun h => absurd haj h),
          ite_eq_right_iff.mpr (fun h => absurd h (by linarith [show (0 : ℝ) < 1 / l by positivity])),
          neg_neg, T'.scale_zero, h2, hve]
      · rw [ite_eq_right_iff.mpr (fun h => absurd h haj), ite_eq_right_iff.mpr (fun h => absurd h haj),
          ite_eq_right_iff.mpr (fun h => absurd h haj),
          ite_eq_left_iff.mpr (fun h => absurd le_rfl h), T'.scale_zero, T'.scale_one, T'.add_vertex]
  have hfin3 : ∀ a : Fin 3, a = i ∨ a = j ∨ a = k := fun a => by
    by_cases h1 : a = i
    · exact Or.inl h1
    · by_cases h2 : a = j
      · exact Or.inr (Or.inl h2)
      · right; right; ext
        have := Fin.val_ne_of_ne hij; have := Fin.val_ne_of_ne hik; have := Fin.val_ne_of_ne hjk
        have := Fin.val_ne_of_ne h1; have := Fin.val_ne_of_ne h2
        omega
  have hlog_eq : ∀ a : Fin 3, e0 (L0 0 (τp a) (rp a)) = TangentCone.log hW P (w a) := by
    intro a
    rw [(hL0 0 (τp a) (rp a) (hrp a)).2.1, sr_shift_zero]
    have h1 : Tp0.scale (1 / (1 - l)) c0 = li0 := by
      rw [Tp0.scale_mul (by positivity) h1l, show 1 / (1 - l) * (1 - l) = 1 by field_simp [show 1 - l ≠ 0 by linarith], Tp0.scale_one]
    have h2 : Tp0.scale (1 / l) d0 = lj0 := by
      rw [Tp0.scale_mul (by positivity) hl0.le, show 1 / l * l = 1 by field_simp, Tp0.scale_one]
    rw [hHP_eq h1 h2 a]
    rcases hfin3 a with rfl | rfl | rfl
    · simp [li0]
    · simp [hij.symm, lj0]
    · simp [hik.symm, hjk.symm, lk0]
  set u0 : Fin 3 → EuclideanSpace ℝ (Fin 3) := fun a => L0 0 (τp a) (rp a)
  set p0 := u0 0 - u0 1
  set p1 := u0 1 - u0 1
  set p2 := u0 2 - u0 1
  have hu0_coord : ∀ a : Fin 3, (u0 a) 0 = T.pairing up (w a) - T.pairing up P := by
    intro a
    have hpair := (hls0 (hw a)).2.2.2.1
    rw [← hlog_eq a] at hpair
    have hL := (hL0 0 (τp a) (rp a) (hrp a))
    have hpar_eq : Tp0.pairing ep0 (ztHP Tp0 hWp0 c0 d0 lk0 (τp a) (rp a)) =
        τp a * Tp0.pairing ep0 c0 + rp a * Tp0.pairing ep0 lk0 := by
      have h1s : Tp0.scale (1 / (1 - l)) c0 = li0 := by
        rw [Tp0.scale_mul (by positivity) h1l, show 1 / (1 - l) * (1 - l) = 1 by field_simp [show 1 - l ≠ 0 by linarith], Tp0.scale_one]
      have h2s : Tp0.scale (1 / l) d0 = lj0 := by
        rw [Tp0.scale_mul (by positivity) hl0.le, show 1 / l * l = 1 by field_simp, Tp0.scale_one]
      have hdp : Tp0.pairing ep0 d0 = -Tp0.pairing ep0 c0 := by
        have h0 := sr_parallel_add (hW := hWp0) hopE0 (Tp0.parallel_scale (hls0 (hw i)).2.2.1 h1l)
          (Tp0.parallel_scale (hls0 (hw j)).2.2.1 hl0.le)
        have hcd0 : Tp0.add hWp0 c0 d0 = Tp0.vertex := by
          apply dist_eq_zero.mp; rw [dist_comm]
          have hns := Tp0.normSq_add hWp0 c0 d0
          rw [hopC0.2, ← hopC0.1] at hns; unfold ConeData.normSq at hns
          nlinarith [dist_nonneg (x := Tp0.vertex) (y := Tp0.add hWp0 c0 d0)]
        have hpv : Tp0.pairing ep0 Tp0.vertex = 0 := by
          unfold ConeData.pairing ConeData.normSq; simp [dist_self, dist_comm]
        rw [hcd0, hpv] at h0; linarith
      rw [hHP_eq h1s h2s a]
      rcases hfin3 a with rfl | rfl | rfl
      · simp only [↓reduceIte, τp, rp, zero_mul, add_zero, c0, Tp0.pairing_scale_right h1l]
        field_simp [show 1 - l ≠ 0 by linarith]
      · simp only [hij.symm, ↓reduceIte, τp, rp, zero_mul, add_zero, d0]
        rw [Tp0.pairing_scale_right hl0.le] at hdp
        have : -(1 / l) * Tp0.pairing ep0 c0 = Tp0.pairing ep0 lj0 := by
          rw [show Tp0.pairing ep0 c0 = -(l * Tp0.pairing ep0 lj0) by linarith]; field_simp
        exact this.symm
      · simp only [hik.symm, hjk.symm, ↓reduceIte, τp, rp, zero_mul, one_mul, zero_add]
    rw [hL.2.2.1, zero_add, ← hpar_eq, ← sr_shift_zero Tp0 hWp0 ep0 em0 (ztHP Tp0 hWp0 c0 d0 lk0 (τp a) (rp a)),
      ← hL.2.1, hpair]
  have hp0_0 : p0 0 = -z / 2 := by simp [p0, hu0_coord, hcoord.1]
  have hp1_0 : p1 = 0 := sub_self (u0 1)
  have hp2_0 : p2 0 = z / 2 := by simp [p2, hu0_coord, hcoord.2]
  have hdp : ∀ a b : Fin 3, dist (u0 a - u0 1) (u0 b - u0 1) =
      dist (TangentCone.log hW P (w a)) (TangentCone.log hW P (w b)) := fun a b => by
    rw [dist_sub_right, ← he0 (u0 a) (hL0 0 (τp a) (rp a) (hrp a)).1
      (u0 b) (hL0 0 (τp b) (rp b) (hrp b)).1, hlog_eq a, hlog_eq b]
  refine ⟨p0, p1, p2, hp0_0, hp1_0, hp2_0, hdp 1 2, hdp 0 2, hdp 0 1, fun σ δ => ?_⟩
  -- For arbitrary `σ, δ`, work at `q := srShift σ P` and use `zt_logPrices` + `sr_chart3D` + `flatDiagonalLaw_chart`.
  set q := srShift T hW up um σ P
  set w' : Fin 3 → W := fun a => srShift T hW up um σ (w a)
  have hw' : ∀ a, T.Parallel up um (w' a) := fun a => (sr_parallel_shift (hW := hW) hop hu1 (hw a) σ).1
  have hqpar : T.Parallel up um q := (sr_parallel_shift (hW := hW) hop hu1 hPpar σ).1
  have hqseg : q = CATZero.segment hW (w' i) (w' j) l := sr_shift_segment hop hu1 (hw i) (hw j) σ hl
  have hf' : HasDerivAt (fun μ => dist (w' k) (CATZero.segment hW (w' i) (w' j) μ) ^ 2) f' l := by
    refine hf.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds hl0 hl1] with μ hμ
    have hμ' : μ ∈ Icc (0 : ℝ) 1 := ⟨hμ.1.le, hμ.2.le⟩
    rw [← sr_shift_segment hop hu1 (hw i) (hw j) σ hμ']
    have hsp := (sr_parallel_segment (hW := hW) hop (hw i) (hw j) hμ').1
    have h := sr_shift_dist_sq (hW := hW) hop hu1 (hw k) hsp σ σ
    linarith
  obtain ⟨Hq, hHq⟩ := zt_logPrices H hW q
  have hWq := TangentCone.catZero hW q
  set Tq := TangentCone.coneData hW q
  have hlsq : ∀ {x : W}, T.Parallel up um x → _ := fun hx => sr_log_shift (hW := hW) hop hu1 hqpar hx
  set ep := TangentCone.log hW q (srShift T hW up um 1 q)
  set em := TangentCone.log hW q (srShift T hW up um (-1) q)
  set li := TangentCone.log hW q (w' i)
  set lj := TangentCone.log hW q (w' j)
  set lk := TangentCone.log hW q (w' k)
  set c := Tq.scale (1 - l) li
  set d := Tq.scale l lj
  have hubq := zt_parallel_bound hW (w' i) (w' j) (w' k) hl0 hl1 hf'
  have hopC : Tq.Opposite c d := by
    have hqi : dist q (w' i) = l * dist (w' i) (w' j) := by
      rw [hqseg, dist_comm]; exact CATZero.segment_left hW (w' i) (w' j) hl
    have hqj : dist q (w' j) = (1 - l) * dist (w' i) (w' j) := by
      rw [hqseg]; exact CATZero.segment_right hW (w' i) (w' j) hl
    have hij_d : dist li lj = dist (w' i) (w' j) := by
      have e := TangentCone.log_dist_on_segment hW (w' i) (w' j) (v := l) (s := 0) (u := 1) hl
        ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
      rw [(CATZero.segment_spec hW (w' i) (w' j)).1, (CATZero.segment_spec hW (w' i) (w' j)).2.1, ← hqseg] at e
      exact e
    have hni : Tq.normSq li = (l * dist (w' i) (w' j)) ^ 2 := by rw [TangentCone.normSq_log, hqi]
    have hnj : Tq.normSq lj = ((1 - l) * dist (w' i) (w' j)) ^ 2 := by rw [TangentCone.normSq_log, hqj]
    have hpij : Tq.pairing li lj = -(l * (1 - l) * dist (w' i) (w' j) ^ 2) := by
      unfold ConeData.pairing; rw [hni, hnj, hij_d]; ring
    exact ⟨by rw [Tq.normSq_scale h1l, Tq.normSq_scale hl0.le, hni, hnj]; ring,
           by rw [Tq.pairing_scale h1l hl0.le, hpij, Tq.normSq_scale h1l, hni]; ring⟩
  have hparC : Tq.Parallel c d lk := by
    have hqi : dist q (w' i) = l * dist (w' i) (w' j) := by
      rw [hqseg, dist_comm]; exact CATZero.segment_left hW (w' i) (w' j) hl
    have hqj : dist q (w' j) = (1 - l) * dist (w' i) (w' j) := by
      rw [hqseg]; exact CATZero.segment_right hW (w' i) (w' j) hl
    have hlo := Tq.opposite_pairing hWq hopC lk
    rw [Tq.pairing_scale_left h1l, Tq.pairing_scale_left hl0.le] at hlo
    unfold ConeData.Parallel
    rw [Tq.pairing_scale_left h1l, Tq.pairing_scale_left hl0.le]
    unfold ConeData.pairing at hlo ⊢
    rw [TangentCone.normSq_log, TangentCone.normSq_log, TangentCone.normSq_log, hqi, hqj] at hlo ⊢
    have hubq' : (1 - l) * dist li lk ^ 2 + l * dist lj lk ^ 2 ≤
        l * (1 - l) * dist (w' i) (w' j) ^ 2 + dist q (w' k) ^ 2 := by
      have hcast : ∀ (x y : W) (hxy : x = y),
          (1 - l) * dist (TangentCone.log hW x (w' i)) (TangentCone.log hW x (w' k)) ^ 2 +
            l * dist (TangentCone.log hW x (w' j)) (TangentCone.log hW x (w' k)) ^ 2 ≤
          l * (1 - l) * dist (w' i) (w' j) ^ 2 + dist x (w' k) ^ 2 →
          (1 - l) * dist (TangentCone.log hW y (w' i)) (TangentCone.log hW y (w' k)) ^ 2 +
            l * dist (TangentCone.log hW y (w' j)) (TangentCone.log hW y (w' k)) ^ 2 ≤
          l * (1 - l) * dist (w' i) (w' j) ^ 2 + dist y (w' k) ^ 2 := by
        rintro x _ rfl h; exact h
      exact hcast _ _ hqseg.symm hubq
    nlinarith
  obtain ⟨Cq, eq_, hCq, heq_, hLq⟩ := sr_chart3D (T := Tq) (hW := hWq)
    (hlsq (hw' 0)).1 (hlsq (hw' 0)).2.1 hopC hparC
    (Tq.parallel_scale (hlsq (hw' i)).2.2.1 h1l) (Tq.parallel_scale (hlsq (hw' j)).2.2.1 hl0.le)
    (hlsq (hw' k)).2.2.1
  let Lq := srChartL (Tq.pairing ep c) (Tq.pairing ep lk)
    (Tq.normSq c - Tq.pairing ep c ^ 2)
    (Tq.pairing c lk - Tq.pairing ep c * Tq.pairing ep lk)
    (Tq.normSq lk - Tq.pairing ep lk ^ 2)
  have hlog_eq_q : ∀ a : Fin 3, eq_ (Lq 0 (τp a) (rp a)) = TangentCone.log hW q (w' a) := by
    intro a
    rw [(hLq 0 (τp a) (rp a) (hrp a)).2.1, sr_shift_zero]
    have h1 : Tq.scale (1 / (1 - l)) c = li := by
      rw [Tq.scale_mul (by positivity) h1l, show 1 / (1 - l) * (1 - l) = 1 by field_simp [show 1 - l ≠ 0 by linarith], Tq.scale_one]
    have h2 : Tq.scale (1 / l) d = lj := by
      rw [Tq.scale_mul (by positivity) hl0.le, show 1 / l * l = 1 by field_simp, Tq.scale_one]
    rw [hHP_eq h1 h2 a]
    rcases hfin3 a with rfl | rfl | rfl
    · simp [li]
    · simp [hij.symm, lj]
    · simp [hik.symm, hjk.symm, lk]
  have hlog_shift_q : eq_ (Lq δ (τp 1) (rp 1)) =
      TangentCone.log hW q (srShift T hW up um (σ + δ) (w 1)) := by
    rw [(hLq δ (τp 1) (rp 1) (hrp 1)).2.1]
    have h1 : ztHP Tq hWq c d lk (τp 1) (rp 1) = TangentCone.log hW q (w' 1) := by
      rw [← sr_shift_zero Tq hWq ep em (ztHP Tq hWq c d lk (τp 1) (rp 1)),
        ← (hLq 0 (τp 1) (rp 1) (hrp 1)).2.1, hlog_eq_q 1]
    rw [h1, ← (hlsq (hw' 1)).2.2.2.2 δ, sr_shift_add (hW := hW) hop hu1 (hw 1) δ σ, add_comm δ σ]
  set uq : Fin 3 → EuclideanSpace ℝ (Fin 3) := fun a => Lq 0 (τp a) (rp a)
  set vδ : EuclideanSpace ℝ (Fin 3) := Lq δ (τp 1) (rp 1)
  have hvδ : vδ = uq 1 + δ • EuclideanSpace.single 0 1 := (hLq δ (τp 1) (rp 1) (hrp 1)).2.2.2
  -- By `flatDiagonalLaw_chart`, `meanWidth {uq 0, uq 1, uq 2, vδ} = Hq.diagonal (log q '' S) ≤ H.diagonal S`.
  set S : Finset (EuclideanSpace ℝ (Fin 3)) := {uq 0, uq 1, uq 2, vδ}
  have hSC : (S : Set _) ⊆ Cq := by
    intro x hx
    simp only [S, Finset.coe_insert, Finset.coe_singleton, mem_insert_iff, mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact (hLq 0 (τp 0) (rp 0) (hrp 0)).1
    · exact (hLq 0 (τp 1) (rp 1) (hrp 1)).1
    · exact (hLq 0 (τp 2) (rp 2) (hrp 2)).1
    · exact (hLq δ (τp 1) (rp 1) (hrp 1)).1
  have hjoint_q : Hq.JointlyConvexDiagonal hWq := fun p1 p2 t ht =>
    SpectralPlacementPrices.price_binaryDiagonal_le_of_fraction Hq
      (SiteTensor.rawDiagonalJointConvexity ℂ) p1 (fun a => CATZero.segment hWq (p1 a) (p2 a) t) p2 t ht
      (fun a => by rw [dist_comm]; exact CATZero.segment_left hWq (p1 a) (p2 a) ht)
      (fun a => CATZero.segment_right hWq (p1 a) (p2 a) ht)
  have hflat := Hq.flatDiagonalLaw_chart hWq hjoint_q hCq heq_ S (Finset.insert_nonempty _ _) hSC
  have himg : S.image eq_ = {TangentCone.log hW q (w' 0), TangentCone.log hW q (w' 1),
      TangentCone.log hW q (w' 2), TangentCone.log hW q (srShift T hW up um (σ + δ) (w 1))} := by
    simp only [S, uq, vδ, Finset.image_insert, Finset.image_singleton, hlog_eq_q, hlog_shift_q]
  have hle_H : Hq.diagonal (S.image eq_) ≤
      H.diagonal {w' 0, w' 1, w' 2, srShift T hW up um (σ + δ) (w 1)} := by
    have h4 := hHq ![w' 0, w' 1, w' 2, srShift T hW up um (σ + δ) (w 1)]
    have hfin4 : ∀ {α : Type} (g : Fin 4 → α), Finset.univ.image g = {g 0, g 1, g 2, g 3} := fun g => by
      ext b; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨a, rfl⟩; fin_cases a <;> simp
      · rintro (rfl | rfl | rfl | rfl) <;> exact ⟨_, rfl⟩
    rw [hfin4 (fun a => TangentCone.log hW q (![w' 0, w' 1, w' 2, srShift T hW up um (σ + δ) (w 1)] a)),
      hfin4 ![w' 0, w' 1, w' 2, srShift T hW up um (σ + δ) (w 1)]] at h4
    simpa [himg] using h4
  -- `Lq = L0` because all five Gram/pairing parameters are shift-invariant!
  have hLq_eq : Lq = L0 := by
    have hpc : Tq.pairing ep c = Tp0.pairing ep0 c0 := by
      simp only [c, c0, Tq.pairing_scale_right h1l, Tp0.pairing_scale_right h1l, li, li0]
      rw [(hlsq (hw' i)).2.2.2.1, (hls0 (hw i)).2.2.2.1,
        (sr_parallel_shift (hW := hW) hop hu1 (hw i) σ).2,
        (sr_parallel_shift (hW := hW) hop hu1 hPpar σ).2]; ring
    have hpx : Tq.pairing ep lk = Tp0.pairing ep0 lk0 := by
      simp only [lk, lk0]
      rw [(hlsq (hw' k)).2.2.2.1, (hls0 (hw k)).2.2.2.1,
        (sr_parallel_shift (hW := hW) hop hu1 (hw k) σ).2,
        (sr_parallel_shift (hW := hW) hop hu1 hPpar σ).2]; ring
    have hnc : Tq.normSq c = Tp0.normSq c0 := by
      rw [Tq.normSq_scale h1l, Tp0.normSq_scale h1l, TangentCone.normSq_log, TangentCone.normSq_log]
      have h := sr_shift_dist_sq (hW := hW) hop hu1 hPpar (hw i) σ σ
      have hsq : dist q (w' i) ^ 2 = dist P (w i) ^ 2 := by linarith
      rw [hsq]
    have hnx : Tq.normSq lk = Tp0.normSq lk0 := by
      rw [TangentCone.normSq_log, TangentCone.normSq_log]
      have h := sr_shift_dist_sq (hW := hW) hop hu1 hPpar (hw k) σ σ; linarith
    have hpxc : Tq.pairing c lk = Tp0.pairing c0 lk0 := by
      rw [Tq.pairing_scale_left h1l, Tp0.pairing_scale_left h1l]
      unfold ConeData.pairing
      rw [TangentCone.normSq_log, TangentCone.normSq_log, TangentCone.normSq_log, TangentCone.normSq_log]
      have h1 := sr_shift_dist_sq (hW := hW) hop hu1 hPpar (hw i) σ σ
      have h2 := sr_shift_dist_sq (hW := hW) hop hu1 hPpar (hw k) σ σ
      have h3 := sr_dist_log_shift (hW := hW) hop hu1 hPpar (hw i) (hw k) σ
      have hd1 : dist q (w' i) ^ 2 = dist P (w i) ^ 2 := by linarith
      have hd2 : dist q (w' k) ^ 2 = dist P (w k) ^ 2 := by linarith
      rw [hd1, hd2, show dist li lk = dist li0 lk0 from h3]
    simp only [Lq, L0, hpc, hpx, hnc, hnx, hpxc]
  have hmw_tr : meanWidth (insert (δ • EuclideanSpace.single 0 1) ({p0, p1, p2} : Finset _))
      (Finset.insert_nonempty _ _) = meanWidth S (Finset.insert_nonempty _ _) := by
    have hS_eq : insert (δ • EuclideanSpace.single 0 1) ({p0, p1, p2} : Finset _) =
        S.image (fun v => v - u0 1) := by
      have huq_eq : ∀ a, uq a = u0 a := fun a => by simp only [uq, u0, hLq_eq]
      have hvδ_eq : vδ - u0 1 = δ • EuclideanSpace.single 0 1 := by
        rw [hvδ, huq_eq 1, add_sub_cancel_left]
      have hS_im : S.image (fun v => v - u0 1) = {p0, p1, p2, δ • EuclideanSpace.single 0 1} := by
        simp only [S, Finset.image_insert, Finset.image_singleton, huq_eq, hvδ_eq, p0, p1, p2]
      rw [hS_im]
      ext x
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun h => by rcases h with rfl | rfl | rfl | rfl <;> simp,
             fun h => by rcases h with rfl | rfl | rfl | rfl <;> simp⟩
    have hmw_eq : meanWidth (insert (δ • EuclideanSpace.single 0 1) ({p0, p1, p2} : Finset _))
        (Finset.insert_nonempty _ _) =
        meanWidth (S.image (fun v => v - u0 1)) (Finset.Nonempty.image (Finset.insert_nonempty _ _) _) := by
      congr 1
    rw [hmw_eq]
    unfold meanWidth
    congr 1
    have hsup_tr : ∀ u : EuclideanSpace ℝ (Fin 3),
        support (S.image (fun v => v - u0 1)) (Finset.Nonempty.image (Finset.insert_nonempty _ _) _) u =
          support S (Finset.insert_nonempty _ _) u - ⟪u, u0 1⟫ := by
      intro u
      unfold support
      rw [Finset.sup'_image]
      have hcomp : ((fun x => ⟪u, x⟫) ∘ (fun v => v - u0 1)) = fun v => ⟪u, v⟫ - ⟪u, u0 1⟫ := by
        ext v; simp [inner_sub_right]
      rw [hcomp]
      exact (Finset.apply_sup'_eq_sup'_comp (Finset.insert_nonempty _ _) (· - ⟪u, u0 1⟫)
        (fun a b => by simp [max_sub_sub_right])).symm
    have hmean0 : ∫ u : EuclideanSpace ℝ (Fin 3), ⟪u, u0 1⟫ ∂stdGaussian _ = 0 := by
      have hneg : Measure.map (fun u : EuclideanSpace ℝ (Fin 3) => -u) (stdGaussian _) = stdGaussian _ := by
        apply Measure.ext_of_charFun
        ext v
        rw [charFun_apply, integral_map measurable_neg.aemeasurable (by fun_prop)]
        have heq : (fun x : EuclideanSpace ℝ (Fin 3) => Complex.exp ((⟪-x, v⟫ : ℂ) * Complex.I)) =
            (fun x : EuclideanSpace ℝ (Fin 3) => Complex.exp ((⟪x, -v⟫ : ℂ) * Complex.I)) := by
          ext x; simp [inner_neg_left, inner_neg_right]
        rw [heq, ← charFun_apply, charFun_stdGaussian, charFun_stdGaussian, norm_neg]
      have h1 : ∫ u : EuclideanSpace ℝ (Fin 3), ⟪u, u0 1⟫ ∂stdGaussian _ =
          ∫ u : EuclideanSpace ℝ (Fin 3), -⟪u, u0 1⟫ ∂stdGaussian _ := by
        conv_lhs => rw [← hneg]
        rw [integral_map measurable_neg.aemeasurable (by fun_prop)]
        simp [inner_neg_left]
      rw [integral_neg] at h1; linarith
    simp_rw [hsup_tr]
    rw [integral_sub (integrable_support S _) ((IsGaussian.integrable_fun_id (μ := stdGaussian _)).inner_const _),
      hmean0, sub_zero]
  rw [hmw_tr, ← hflat]
  exact hle_H



theorem sr_barycenter_divLoss_nonneg
    {Y : Type} [MetricSpace Y] (hY : CATZero Y)
    (H : SpectralPlacementPrices ℂ Y)
    (v : Fin 3 → Y) (hdiag : H.diagonal {v 0, v 1, v 2} ≤ 1)
    (p : Y) (m : Fin 3 → ℝ) (hm0 : ∀ i, 0 < m i) (hm1 : m 0 + m 1 + m 2 = 1)
    (hmin : ∀ y : Y, ∑ i, m i * dist p (v i) ^ 2 ≤ ∑ i, m i * dist y (v i) ^ 2)
    (s t : Fin 3 → ℝ) (e : ℝ) (he : e = s 0 + s 1 + s 2 - 2) (he0 : 0 < e)
    (hs0 : ∀ a, 0 < s a) (hs1 : ∀ a, s a ≤ 1) (ht : ∀ a, t a = 2 * s a - e) (ht0 : ∀ a, 0 < t a)
    (hB0 : ∀ a, 0 < srBeta t m a)
    (hd_le_s : dist (TangentCone.log hY p (v 1)) (TangentCone.log hY p (v 2)) ≤ s 0 ∧
               dist (TangentCone.log hY p (v 0)) (TangentCone.log hY p (v 2)) ≤ s 1 ∧
               dist (TangentCone.log hY p (v 0)) (TangentCone.log hY p (v 1)) ≤ s 2) :
    let r : Fin 3 → ℝ := fun a => dist p (v a)
    let d : Fin 3 → ℝ := ![dist (TangentCone.log hY p (v 1)) (TangentCone.log hY p (v 2)),
                           dist (TangentCone.log hY p (v 0)) (TangentCone.log hY p (v 2)),
                           dist (TangentCone.log hY p (v 0)) (TangentCone.log hY p (v 1))]
    let D := zbD m r d
    let E := fun a => s a ^ 2 - d a ^ 2
    (∀ a, 0 ≤ D a) ∧
    (∀ k i j : Fin 3, k ≠ i → k ≠ j → i ≠ j →
      0 ≤ srDivLoss t m D E e k - t i * t j * srBeta t m k * E k) ∧
    (∀ k, 0 ≤ srDivLoss t m D E e k) := by
  intro r d D E
  have hY2 := TangentCone.catZero hY p
  set T2 := TangentCone.coneData hY p
  set w : Fin 3 → TangentCone hY p := fun a => TangentCone.log hY p (v a)
  obtain ⟨H2, hH2⟩ := zt_logPrices H hY p
  have hdiag2 : H2.diagonal {w 0, w 1, w 2} ≤ 1 := by
    have h := hH2 v; rw [zt_image_fin3, zt_image_fin3] at h; exact h.trans hdiag
  have hpair_G : ∀ a b : Fin 3, T2.pairing (w a) (w b) = zbG r d a b := fun a b => by
    by_cases hab : a = b
    · subst hab; rw [T2.pairing_self, TangentCone.normSq_log, zbG_self]
    · rw [zbG_ne r d hab]; unfold ConeData.pairing
      rw [TangentCone.normSq_log, TangentCone.normSq_log]
      have hd_eq : dist (w a) (w b) = d (zbThird a b) := by
        fin_cases a <;> fin_cases b <;> simp only [ne_eq, not_true_eq_false] at hab <;>
          simp only [d, zbThird, w, Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
            Matrix.tail_cons] <;> first | rfl | exact dist_comm _ _
      rw [hd_eq]
  have hD_nonneg : ∀ a : Fin 3, 0 ≤ D a := fun a => by
    have hfv := zb_wpairing_cone hY p v m (fun i => (hm0 i).le) hmin (w a)
    have hEq : ∑ j, m j * T2.pairing (w a) (w j) = -D a := by
      simp only [D, zbD, neg_neg]
      exact Finset.sum_congr rfl fun j _ => by rw [hpair_G a j]; ring
    linarith
  have hB1 : ∀ (k i j : Fin 3), k ≠ i → k ≠ j → i ≠ j → ∀ wi wj : ℝ, 0 < wi → 0 < wj →
      ∃ p0 q0 : ℝ, 0 ≤ p0 ∧ p0 ≤ d j ∧ 0 ≤ q0 ∧ q0 ≤ d i ∧ p0 + q0 + d k ≤ 2 ∧
        wi * (d j ^ 2 - 2 * D i / m k) + wj * (d i ^ 2 - 2 * D j / m k) ≤
          wi * p0 ^ 2 + wj * q0 ^ 2 := by
    intro k i j hki hkj hij wi wj hwi hwj
    have hW : 0 < wi + wj := by linarith
    set l := wj / (wi + wj)
    have hl0 : 0 < l := div_pos hwj hW
    have hl1 : l < 1 := (div_lt_one hW).mpr (by linarith)
    have hdiag_ijk : H2.diagonal {w i, w j, w k} ≤ 1 := by
      have hset : ({w i, w j, w k} : Finset _) = {w 0, w 1, w 2} := by
        ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro (rfl | rfl | rfl) <;> [fin_cases i; fin_cases j; fin_cases k] <;> simp
        · have hmem : ∀ a : Fin 3, a = i ∨ a = j ∨ a = k := fun a => by
            by_cases h1 : a = i; · exact Or.inl h1
            · by_cases h2 : a = j; · exact Or.inr (Or.inl h2)
              · right; right; ext
                have := Fin.val_ne_of_ne hij; have := Fin.val_ne_of_ne hki; have := Fin.val_ne_of_ne hkj
                have := Fin.val_ne_of_ne h1; have := Fin.val_ne_of_ne h2; omega
          rintro (rfl | rfl | rfl)
          · rcases hmem 0 with h | h | h <;> simp [h]
          · rcases hmem 1 with h | h | h <;> simp [h]
          · rcases hmem 2 with h | h | h <;> simp [h]
      rw [hset]; exact hdiag2
    obtain ⟨p0, q0, hp0, hp1, hq0, hq1, hpq2, hineq⟩ :=
      zt_tri_all hY2 H2 (w i) (w j) (w k) hdiag_ijk hl0 hl1
    have hd_pair : ∀ a b c : Fin 3, a ≠ b → a ≠ c → b ≠ c → dist (w a) (w b) = d c := by
      intro a b c hab hac hbc
      fin_cases a <;> fin_cases b <;> fin_cases c <;>
        simp only [ne_eq, not_true_eq_false] at hab hac hbc <;>
        (try contradiction) <;>
        simp only [d, w, Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
          Matrix.tail_cons] <;> first | rfl | exact dist_comm _ _
    have hd_ik : dist (w i) (w k) = d j := hd_pair i k j hki.symm hij hkj
    have hd_jk : dist (w j) (w k) = d i := hd_pair j k i hkj.symm hij.symm hki
    have hd_ij : dist (w i) (w j) = d k := hd_pair i j k hij hki.symm hkj.symm
    rw [hd_ik] at hp1; rw [hd_jk] at hq1; rw [hd_ij] at hpq2
    exact ⟨p0, q0, hp0, hp1, hq0, hq1, hpq2,
      sr_B1_from_chord hY v p m hm0 hmin hki hkj hij hwi hwj hineq⟩
  have hlam : ∀ k i j : Fin 3, k ≠ i → k ≠ j → i ≠ j →
      0 ≤ srDivLoss t m D E e k - t i * t j * srBeta t m k * E k := by
    intro k i j hki hkj hij
    obtain ⟨p0, q0, hp0, hp1, hq0, hq1, hpq2, hineq⟩ :=
      hB1 k i j hki hkj hij (t i) (t j) (ht0 i) (ht0 j)
    have hlam0 := zb_lambda (s i) (s j) (s k) e (t i) (t j) (t k) (d i) (d j) (d k) (D i) (D j) (m k)
      p0 q0 (hs0 i) (hs0 j) (hs0 k) (hs1 i) (hs1 j) (hs1 k)
      (by fin_cases i <;> fin_cases j <;> fin_cases k <;>
          simp only [ne_eq, not_true_eq_false] at hki hkj hij <;> (try contradiction) <;>
          simp only [Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk] <;> linarith) he0
      (ht i) (ht j) (ht k) (hm0 k)
      (by fin_cases i <;> simp [d, hd_le_s.1, hd_le_s.2.1, hd_le_s.2.2])
      (by fin_cases j <;> simp [d, hd_le_s.1, hd_le_s.2.1, hd_le_s.2.2])
      (by fin_cases k <;> simp [d, dist_nonneg])
      (by fin_cases k <;> simp [d, hd_le_s.1, hd_le_s.2.1, hd_le_s.2.2])
      hp0 hp1 hq0 hq1 hpq2 hineq
    fin_cases k <;> fin_cases i <;> fin_cases j <;>
      simp only [ne_eq, not_true_eq_false] at hki hkj hij <;> (try contradiction) <;>
      simp only [Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk, srDivLoss, zbLam, zbSig, E] at hlam0 ⊢ <;> linarith
  refine ⟨hD_nonneg, hlam, fun k => ?_⟩
  have hE0 : ∀ a, 0 ≤ E a := fun a => by
    fin_cases a <;> simp only [E, d, Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons] <;>
      nlinarith [hd_le_s.1, hd_le_s.2.1, hd_le_s.2.2,
        dist_nonneg (x := w 1) (y := w 2), dist_nonneg (x := w 0) (y := w 2), dist_nonneg (x := w 0) (y := w 1)]
  fin_cases k <;> simp only [Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk]
  · have h := hlam 0 1 2 (by decide) (by decide) (by decide)
    have : 0 ≤ t 1 * t 2 * srBeta t m 0 * E 0 := mul_nonneg (mul_nonneg (mul_nonneg (ht0 1).le (ht0 2).le) (hB0 0).le) (hE0 0)
    linarith
  · have h := hlam 1 0 2 (by decide) (by decide) (by decide)
    have : 0 ≤ t 0 * t 2 * srBeta t m 1 * E 1 := mul_nonneg (mul_nonneg (mul_nonneg (ht0 0).le (ht0 2).le) (hB0 1).le) (hE0 1)
    linarith
  · have h := hlam 2 0 1 (by decide) (by decide) (by decide)
    have : 0 ≤ t 0 * t 1 * srBeta t m 2 * E 2 := mul_nonneg (mul_nonneg (mul_nonneg (ht0 0).le (ht0 1).le) (hB0 2).le) (hE0 2)
    linarith

/-- Package of all differentiability contacts in a radially split tangent cone `(W, hW, w)`. -/
structure SrDiffContact {W : Type} [MetricSpace W] (hW : CATZero W) (w : Fin 3 → W) where
  i : Fin 3
  j : Fin 3
  k : Fin 3
  hij : i ≠ j
  hik : i ≠ k
  hjk : j ≠ k
  l : ℝ
  f' : ℝ
  hl0 : 0 < l
  hl1 : l < 1
  hf : HasDerivAt (fun μ => dist (w k) (CATZero.segment hW (w i) (w j) μ) ^ 2) f' l

/-- Chord-triangle inequality at a differentiability contact `P = [wi, wj](μ)` via opposite pairing. -/
theorem sr_contact_chord_le {W : Type} [MetricSpace W] (hW : CATZero W) (wi wj wk : W)
    {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1) :
    let P := CATZero.segment hW wi wj μ
    (1 - μ) * dist P wi ^ 2 + μ * dist P wj ^ 2 + dist P wk ^ 2 ≤
      (1 - μ) * dist (TangentCone.log hW P wi) (TangentCone.log hW P wk) ^ 2 +
      μ * dist (TangentCone.log hW P wj) (TangentCone.log hW P wk) ^ 2 := by
  intro P
  have hPi : dist P wi = μ * dist wi wj := by
    rw [dist_comm]; exact CATZero.segment_left hW wi wj ⟨hμ0.le, hμ1.le⟩
  have hPj : dist P wj = (1 - μ) * dist wi wj :=
    CATZero.segment_right hW wi wj ⟨hμ0.le, hμ1.le⟩
  set Tp := TangentCone.coneData hW P
  have hWp := TangentCone.catZero hW P
  set li := TangentCone.log hW P wi
  set lj := TangentCone.log hW P wj
  set lk := TangentCone.log hW P wk
  have hij_d : dist li lj = dist wi wj := by
    have e := TangentCone.log_dist_on_segment hW wi wj (v := μ) (s := 0) (u := 1)
      ⟨hμ0.le, hμ1.le⟩ ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
    rw [(CATZero.segment_spec hW wi wj).1, (CATZero.segment_spec hW wi wj).2.1] at e; exact e
  have hop_ij : Tp.Opposite (Tp.scale (1 - μ) li) (Tp.scale μ lj) := by
    have hni : Tp.normSq li = (μ * dist wi wj) ^ 2 := by rw [TangentCone.normSq_log, hPi]
    have hnj : Tp.normSq lj = ((1 - μ) * dist wi wj) ^ 2 := by rw [TangentCone.normSq_log, hPj]
    have hpij : Tp.pairing li lj = -(μ * (1 - μ) * dist wi wj ^ 2) := by
      unfold ConeData.pairing; rw [hni, hnj, hij_d]; ring
    exact ⟨by rw [Tp.normSq_scale (by linarith), Tp.normSq_scale hμ0.le, hni, hnj]; ring,
           by rw [Tp.pairing_scale (by linarith) hμ0.le, hpij, Tp.normSq_scale (by linarith), hni]; ring⟩
  have hlo := Tp.opposite_pairing hWp hop_ij lk
  rw [Tp.pairing_scale_left (by linarith), Tp.pairing_scale_left hμ0.le] at hlo
  unfold ConeData.pairing at hlo
  rw [TangentCone.normSq_log, TangentCone.normSq_log, TangentCone.normSq_log, hPi, hPj] at hlo
  rw [hPi, hPj]; linarith


end HemispherePairBound

end Modular
end APSPResearch

end
end

section

@[expose] public section


/-!
# Shared-rows ledger at 2.8532298: computable checker (W1, `ModSr2LedgerCheck`)

Instead of raising, every step emits a list of `Sr2Entry` (a log):

`sr2LCheck C = (sr2LLog C).all (sr2LEntryOk C.target)`. The price proofs themselves
(`geometric`: six-cone and cap/edges) are *not* run here; the sparse products are listed by
`sr2LPriceCalls` for W19/W24.

Numerics: masks are evaluated with `srEvalMaskSection` (F at `u` only, O at `u, v`: change row C4).
-/

namespace APSPResearch
namespace Modular

/-! ## Log entries -/

inductive Sr2Tag where
  | model | order | state | setup | productIdentity | axes | dense | missingPrice | sparse
  | sparseOutput | field | masks | affine | columns | tiltPower | visible | fullSection | menu
  | visibleReturn | terminalAxes | loss | fixedGrid | fixed | horizontal | shape | branch
  | innerGrid | innerPowers | innerReturn | turnReturn | turnGrid | turnTail | turn | nestedCap
  | highGrid | directPlateau | ordinaryWire | familyType | innerChunk | outerChunk | envelope
  | anchor | coverage | allExchanges | rootExtension | emptySchedule
deriving DecidableEq, Repr

/-- Bill tags. -/
inductive Sr2Bill where
  | visits | filter | listingOutput | primary | corrections | tail
deriving DecidableEq, Repr

inductive Sr2Stat where
  | menus | formulaLayouts | repeatedLayouts | highKnots
deriving DecidableEq, Repr

/-- A list state visited by `Proof.state(s, parent, w, d, k, t)`. -/
structure Sr2StateRec where
  /-- The state. -/
  s : Sr2Lists
  /-- Parent order. -/
  parent : ℚ
  /-- Order `w`. -/
  w : ℚ
  /-- Saving `d`. -/
  d : ℚ
  /-- Key rate `k`. -/
  k : ℚ
  /-- Tag rate `t` (affine states only, else `0`). -/
  t : ℚ
deriving DecidableEq, Repr

/-- A sparse gate `(r, middle, loss, fan)`. -/
structure Sr2Gate where
  /-- Row axis `r` (`≤ l`). -/
  r : ℚ
  /-- Middle axis `m_U`. -/
  middle : ℚ
  /-- Loss axis `d_U`. -/
  loss : ℚ
  /-- Price witness. -/
  fan : Sr2Fan
deriving DecidableEq, Repr

/-- A product `Proof.product(s, w, d, k, m, o, t, z, gate, price)`. -/
structure Sr2ProductRec where
  /-- State. -/
  s : Sr2Lists
  /-- Order. -/
  w : ℚ
  /-- Saving. -/
  d : ℚ
  /-- Key rate. -/
  k : ℚ
  /-- Section (target) rate `m`. -/
  m : ℚ
  /-- Output (source) rate `o`. -/
  o : ℚ
  /-- Tag rate `t`. -/
  t : ℚ
  /-- Kernel rate `z`. -/
  z : ℚ
  /-- Optional sparse gate. -/
  gate : Option Sr2Gate
  /-- Explicit price (primary only). -/
  price : Option ℚ
deriving DecidableEq, Repr

namespace Sr2ProductRec

/-- `b = B − w − k + z + t + m − o`. -/
def b (p : Sr2ProductRec) : ℚ := p.s.B - p.w - p.k + p.z + p.t + p.m - p.o
/-- Axis `l = R − t + o − m − z`. -/
def l (p : Sr2ProductRec) : ℚ := p.s.R - p.t + p.o - p.m - p.z
/-- Axis `u = w − G + o + k − z − t` (the product's middle width). -/
def u (p : Sr2ProductRec) : ℚ := p.w - p.s.G + p.o + p.k - p.z - p.t
/-- Axis `c = A − X`. -/
def c (p : Sr2ProductRec) : ℚ := p.s.A - p.s.X
/-- Allowed exponent `bound = l + c + X + k − d`. -/
def bound (p : Sr2ProductRec) : ℚ := p.l + p.c + p.s.X + p.k - p.d
/-- Dense price `l + c + max(0, u(l+c) − lc)² / (4luc)` (= `srDense`). -/
def dense (p : Sr2ProductRec) : ℚ := p.l + p.c + srDense p.l p.u p.c
/-- The product passes the dense test (no explicit price and `dense < bound`). -/
def isDense (p : Sr2ProductRec) : Bool := p.price.isNone && decide (p.dense < p.bound)
/-- Sparse allowance `a`: `bound − EPS`, or the explicit price. -/
def alloc (p : Sr2ProductRec) : ℚ :=
  match p.price with
  | none => p.bound - sr2Eps
  | some a => a
def axes (p : Sr2ProductRec) (g : Sr2Gate) : IncAxes :=
  { l := p.l / p.c, w := p.u / p.c, r := g.r / p.c, m := g.middle / p.c, d := g.loss / p.c,
    price := p.alloc / p.c }

end Sr2ProductRec

structure Sr2AffineRec where
  /-- The layout. -/
  aff : Sr2Affine
  /-- `(u, v)`. -/
  powers : ℚ × ℚ
  /-- `(main gain − k, pure gain − z − t)`. -/
  gains : ℚ × ℚ
deriving DecidableEq, Repr

/-- One log entry. -/
inductive Sr2Entry where
  /-- `0 < val`. -/
  | guard (tag : Sr2Tag) (val : ℚ)
  /-- `ok = true`. -/
  | req (tag : Sr2Tag) (ok : Bool)
  /-- `rate < target`. -/
  | bill (tag : Sr2Bill) (rate : ℚ)
  /-- Preconditions of `srChi m f t sh`. -/
  | chi (m f t sh : ℚ)
  /-- A visited list state. -/
  | state (rec : Sr2StateRec)
  /-- A product (dense or sparse). -/
  | product (rec : Sr2ProductRec)
  /-- An affine layout with its two moment gains. -/
  | affine (rec : Sr2AffineRec)
  /-- A root endpoint comparison at exchange `x` with interpolated saving `d`, power `u` and
  gain. -/
  | comparison (x d u gain : ℚ)
  /-- A statistics counter. -/
  | note (stat : Sr2Stat)
deriving DecidableEq, Repr

/-- The tilt `z` of `srChi` (same body as `srChiZ` of `ModSrLedgerEntropy`). -/
def sr2LChiZ (m f t : ℚ) (shared : ℚ := 0) : ℚ :=
  let b := srFactor t
  let u := m + shared
  let r := b * (m - f) + shared
  let disc := r * r + 4 * b * u * f
  let radNat := Nat.sqrt ((srScale * srScale * disc.num.toNat) / disc.den)
  let denom := (radNat : ℚ) / (srScale : ℚ) + r
  let zRaw := (srScale : ℚ) * (2 * f) / denom
  ((zRaw.num.toNat / zRaw.den : ℕ) : ℚ) / (srScale : ℚ)

/-- The claim of one entry. -/
def sr2LEntryOk (target : ℚ) : Sr2Entry → Bool
  | .guard _ v => decide (0 < v)
  | .req _ b => b
  | .bill _ r => decide (r < target)
  | .chi m f t sh =>
      decide (0 < m) && decide (0 < f) && decide (0 ≤ sh) &&
        (t == 0 || decide (0 < sr2LChiZ m f t sh))
  | _ => true

def sr2LSlack : ℚ := 1 / 1000000000

/-- The largest bill of the certificate: the primary bill `2.853208380000000000000000`. -/
def sr2LBillCap : ℚ := 142660419 / 50000000

/-- Quantitative form of `sr2LEntryOk`: every guard is at least `slack` and every bill at most
`cap`. The shards certify this with `slack = sr2LSlack`, `cap = sr2LBillCap`. -/
def sr2LEntryOkM (slack cap : ℚ) : Sr2Entry → Bool
  | .guard _ v => decide (slack ≤ v)
  | .req _ b => b
  | .bill _ r => decide (r ≤ cap)
  | .chi m f t sh =>
      decide (0 < m) && decide (0 < f) && decide (0 ≤ sh) &&
        (t == 0 || decide (0 < sr2LChiZ m f t sh))
  | _ => true

/-- The quantitative claims imply the plain ones. -/
theorem sr2LEntryOk_of_M {slack cap target : ℚ} (hs : 0 < slack) (hc : cap < target)
    {e : Sr2Entry} (h : sr2LEntryOkM slack cap e = true) : sr2LEntryOk target e = true := by
  cases e with
  | guard _ v =>
    simp only [sr2LEntryOkM, decide_eq_true_eq] at h
    simp only [sr2LEntryOk, decide_eq_true_eq]
    exact lt_of_lt_of_le hs h
  | bill _ r =>
    simp only [sr2LEntryOkM, decide_eq_true_eq] at h
    simp only [sr2LEntryOk, decide_eq_true_eq]
    exact lt_of_le_of_lt h hc
  | req _ b => simpa [sr2LEntryOkM, sr2LEntryOk] using h
  | chi m f t sh => simpa [sr2LEntryOkM, sr2LEntryOk] using h
  | state _ => rfl
  | product _ => rfl
  | affine _ => rfl
  | comparison _ _ _ _ => rfl
  | note _ => rfl

/-! ## `Proof.state` and `Proof.product` -/

/-- `Proof.state(s, parent, w, d, k, t)`. -/
def sr2LStateLog (s : Sr2Lists) (parent w d k : ℚ) (t : ℚ := 0) : List Sr2Entry :=
  [ .req .order (decide (0 ≤ s.X) && decide (s.X ≤ w) && decide (w ≤ parent) &&
      decide (0 ≤ s.G) && decide (s.G < w)),
    .guard .state (w - d - k), .guard .state k, .guard .state d,
    .guard .setup (1 / 3 - w), .guard .setup (min s.A s.B - 3 / 4),
    .guard .setup (s.R + s.G - t - 2 / 3),
    .guard .setup (min (min (s.R + s.X + s.G) (s.A + s.G)) (s.B + s.X) - 9 / 10),
    .state ⟨s, parent, w, d, k, t⟩ ]

/-- `Proof.product(...)`: guards, the dense/sparse decision, the sparse gate guards and the primary
bill. The price proof is only recorded (`.product`). -/
def sr2LProductLog (p : Sr2ProductRec) : List Sr2Entry :=
  [ .req .productIdentity (decide (p.b + p.w + p.l + p.c = p.s.R + p.s.A + p.s.B - p.s.X - p.k)),
    .guard .axes p.b, .guard .axes p.u, .guard .axes (p.l - p.u), .guard .axes (p.c - p.u),
    .guard .axes (p.s.X + p.k - p.d) ] ++
  if p.isDense then [.guard .dense (p.bound - p.dense), .product p]
  else
    match p.gate with
    | none => [.req .missingPrice false]
    | some g =>
      [ .guard .sparse (g.r - g.loss), .guard .sparse (g.middle - g.loss), .guard .sparse g.loss,
        .guard .sparse (p.u - g.middle), .guard .sparse (p.bound - p.alloc),
        .req .sparseOutput (decide (g.r ≤ p.l) && decide (p.l + p.c ≤ p.alloc)),
        .req .missingPrice (g.fan != .absent),
        .product p ] ++
      match p.price with
      | some a => [.bill .primary (p.b + p.w + a)]
      | none => []

/-! ## Two moments (`intercepts`) and `Proof.affine` -/

/-- F section evaluated at the main power only (C4). -/
def sr2LEvalF (a : Sr2Affine) (u : ℚ) : SrMaskEval :=
  srEvalMaskSection 17 a.F.sites a.F.weights [u]

/-- O section evaluated at both powers. -/
def sr2LEvalO (a : Sr2Affine) (u v : ℚ) : SrMaskEval :=
  srEvalMaskSection 17 a.O.sites a.O.weights [u, v]

/-- Distinct entries (a `Bool` `Nodup` for the kernel replay). -/
def sr2LNodupB : List ℕ → Bool
  | [] => true
  | x :: l => !l.contains x && sr2LNodupB l

/-- The section weights at power `t` (as in `srEvalMaskSection`). -/
def sr2LZ (scales : List (ℚ × List ℚ)) (t : ℚ) : List ℚ :=
  match scales.find? fun (p, _) => p == t with
  | some (_, z) => z
  | none => []

/-- Shared F/O masks carry equal weights: for all site pairs `(i1, i2)` with equal masks,
`Z1[i1] = Z2[i2]`. -/
def sr2LConsB (S1 : List (ℕ × ℚ)) (Z1 : List ℚ) (S2 : List (ℕ × ℚ)) (Z2 : List ℚ) : Bool :=
  (List.range S1.length).all fun i1 => (List.range S2.length).all fun i2 =>
    !((S1.getD i1 (0, 0)).1 == (S2.getD i2 (0, 0)).1) || Z1.getD i1 0 == Z2.getD i2 0

def sr2LMaskOK (a : Sr2Affine) (u : ℚ) : Bool :=
  sr2LNodupB (a.F.sites.map Prod.fst) && sr2LNodupB (a.O.sites.map Prod.fst) &&
    sr2LConsB a.F.sites (sr2LZ a.F.weights u) a.O.sites (sr2LZ a.O.weights u)

def sr2LMain (a : Sr2Affine) (Fe Oe : SrMaskEval) (u : ℚ) : ℚ :=
  let common := srLookupQ Fe.jointVals u + a.y
  let distinct := srLookupQ Fe.sepVals u
  let zo := min (srLookupQ Oe.jointVals u) (a.rho + a.xf)
  min (srLookupQ Oe.sepVals u + min distinct common) (a.vt + zo + min (distinct + a.vy) common)

def sr2LPure (a : Sr2Affine) (Oe : SrMaskEval) (v : ℚ) : ℚ :=
  min (srLookupQ Oe.sepVals v) (a.vt + min (srLookupQ Oe.jointVals v) a.rho)

/-- The two gains `(main − k, pure − z − t)` of an affine layout at powers `(u, v)`. -/
def sr2LGains (a : Sr2Affine) (powers : ℚ × ℚ) : ℚ × ℚ :=
  let Fe := sr2LEvalF a powers.1
  let Oe := sr2LEvalO a powers.1 powers.2
  (sr2LMain a Fe Oe powers.1 - a.k, sr2LPure a Oe powers.2 - a.z - a.t)

/-- `Proof.affine(s, parent, w, d, v, powers, root)`; `price` is the root's explicit price. -/
def sr2LAffineLog (s : Sr2Lists) (parent w d : ℚ) (a : Sr2Affine) (powers : ℚ × ℚ)
    (price : Option ℚ) : List Sr2Entry :=
  let Fe := sr2LEvalF a powers.1
  let Oe := sr2LEvalO a powers.1 powers.2
  let f := a.k - a.y - a.t - a.z
  sr2LStateLog s parent w d a.k a.t ++
  [ .req .field (a.prime == 17), .req .masks (Fe.valid && Oe.valid),
    .req .masks (sr2LMaskOK a powers.1),
    .guard .affine a.k, .guard .affine a.y, .guard .affine a.t, .guard .affine a.z,
    .guard .affine a.xf, .guard .affine a.vy, .guard .affine a.vt, .guard .affine f,
    .guard .affine (s.R - a.t - Fe.target - Oe.target),
    .guard .affine (s.B - w - a.y - Fe.source - Oe.source),
    .guard .columns (Fe.free - f), .guard .columns (Fe.source - f),
    .guard .columns (Oe.free - a.rho), .guard .columns (a.rho - a.z),
    .guard .columns (Oe.source - a.rho - a.vt), .guard .columns (a.y - a.vy),
    .guard .columns (a.t - a.vt), .guard .columns (a.y + f - a.vy - a.xf) ] ++
  sr2LProductLog ⟨s, w, d, a.k, Fe.target, Oe.source, a.t, a.z,
    some ⟨Oe.target + Oe.source - a.rho, Oe.source + a.xf + a.vy, Oe.source - a.rho - a.vt, a.fan⟩,
    price⟩ ++
  [ .req .tiltPower (decide (0 < powers.1) && decide (powers.1 ≤ 1) && decide (0 < powers.2) &&
      decide (powers.2 ≤ 1)),
    .affine ⟨a, powers, sr2LGains a powers⟩ ]

/-! ## `Proof.visible` and `Proof.finish` -/

def sr2LVisibleLog (s : Sr2Lists) (parent w d : ℚ) (v : Sr2Word) (loss : Option ℚ) :
    List Sr2Entry :=
  let u : ℚ := if loss.isNone then 1 else 1 / 2
  let n := s.R - v.m
  let om := srChi n v.o u
  let score := srChi v.m v.f u + om
  let line := match loss with
    | none => s.G
    | some ell => (w + s.G) / 2 - ell
  sr2LStateLog s parent w d v.k ++
  [ .guard .visible v.m, .guard .visible v.f, .guard .visible v.o, .guard .visible n,
    .guard .visible (s.B - w - v.k - v.f - v.o), .guard .visible (s.R - v.m - v.o),
    .chi n v.o u 0, .chi v.m v.f u 0 ] ++
  (match v.proj with
    | none => sr2LProductLog ⟨s, w, d, v.k, v.m, v.o, 0, 0, none, none⟩
    | some b =>
      [ .req .fullSection (b.r == 1),
        .guard .menu b.y, .guard .menu b.extra, .guard .menu (v.o - b.extra),
        .guard .menu (v.k - b.y), .guard .menu (b.y + b.extra - om),
        .guard .menu (11 / 10 - (s.A - s.X)),
        .guard .menu (2 * Sr2ProductRec.alloc ⟨s, w, d, v.k, v.m, v.o, 0, 0,
          some ⟨n + v.o, v.o + b.y, v.o - b.extra, b.fan⟩, none⟩ - 33 / 10 * n),
        .guard .menu om, .note .menus ] ++
      sr2LProductLog ⟨s, w, d, v.k, v.m, v.o, 0, 0,
        some ⟨n + v.o, v.o + b.y, v.o - b.extra, b.fan⟩, none⟩) ++
  [ .guard .visibleReturn (line + score - v.k - d) ]

def sr2LFormulaWord (s : Sr2Lists) (w ell g : ℚ) : Sr2Word :=
  let k := (w - g + ell) / 2
  let m := 22 / 100 + (w - g) / 16
  let o : ℚ := 4 / 100
  { k := k, m := m, f := s.A - w - k - o - 1 / 1000, o := o }

/-- The `terminal axes` value `l·c − u·(l+c)` of the formula layout at `g`. -/
def sr2LFormulaAxes (s : Sr2Lists) (w ell g : ℚ) : ℚ :=
  let v := sr2LFormulaWord s w ell g
  let child := s.child 0 0 g
  let l := child.R + v.o - v.m
  let u := w - child.G + v.o + v.k
  let c := child.A - child.X
  l * c - u * (l + c)

/-- The two terminal words of `Proof.finish`. -/
def sr2LTerminalWords (s : Sr2Lists) (w ell : ℚ) : Sr2Terminal → Sr2Word × Sr2Word
  | .formula => (sr2LFormulaWord s w ell s.G, sr2LFormulaWord s w ell w)
  | .list a b => (a, b)

/-- `Proof.finish(s, w, ell, terminal)`. -/
def sr2LFinishLog (s : Sr2Lists) (w ell : ℚ) (term : Sr2Terminal) : List Sr2Entry :=
  let pre : List Sr2Entry := match term with
    | .formula =>
      [ .guard .terminalAxes (sr2LFormulaAxes s w ell s.G),
        .guard .terminalAxes (sr2LFormulaAxes s w ell w),
        .note .formulaLayouts, .note .formulaLayouts ]
    | .list _ _ => []
  let ws := sr2LTerminalWords s w ell term
  pre ++
  sr2LVisibleLog (s.child 0 0 s.G) w w ((w + s.G) / 2 - ell) ws.1 none ++
  sr2LVisibleLog (s.child 0 0 w) w w ((w + w) / 2 - ell) ws.2 none

/-! ## `Proof.segment` and `Proof.turn` -/

/-- The fee of a fixed word at grid point `g`: `d + k + u(g − G) − χ(m, f, u)`. -/
def sr2LFixedFee (s : Sr2Lists) (d : ℚ) (fw : Sr2FixedWord) (g : ℚ) : ℚ :=
  d + fw.k + fw.tilt * (g - s.G) - srChi fw.m fw.f fw.tilt

/-- The three words of a fixed grid after expanding `"repeat"`. -/
def sr2LFixedWords (fw : Sr2FixedWord) : List Sr2Word :=
  if fw.rep then fw.last ++ fw.last.getLast?.toList else fw.last

/-- The horizontal-reuse requirement on a repeated word: no projection and `m < 1/3`. -/
def sr2LHorizontalOk (v : Sr2Word) : Bool :=
  v.proj.isNone && decide (v.m < 1 / 3)

/-- Visible logs over `(g, goal, word)` triples. -/
def sr2LPointsLog (s : Sr2Lists) (k w : ℚ) : List (ℚ × ℚ × Sr2Word) → List Sr2Entry
  | [] => []
  | (g, b, v) :: rest =>
    sr2LVisibleLog (s.child k 0 g false) w w b v none ++ sr2LPointsLog s k w rest

/-- `Proof.segment(s, parent, d, term, word, inner)`. -/
def sr2LSegmentLog (s : Sr2Lists) (parent d : ℚ) (term : Sr2Term) (word : Sr2SegWord)
    (inner : Sr2Inner) : List Sr2Entry :=
  match term, word with
  | .last, .last w v => sr2LVisibleLog s parent w d v none
  | .visible, .visible w v ell terminal =>
    [.guard .loss ell] ++ sr2LVisibleLog s parent w d v (some ell) ++
      sr2LFinishLog (s.child v.k 0 s.G false) w ell terminal
  | .fixed, .fixed fw =>
    -- The dues carry the slack `ε` (as the high-family grids' `b_u + 10⁻⁹`), so the fixed step
    -- keeps the `3σ/4` return of the step contract (main-approved 2026-12-22).
    let due := [sr2LFixedFee s d fw s.G + sr2Eps,
      max (sr2LFixedFee s d fw fw.mid) (d + fw.k) + sr2Eps, d + fw.k + sr2Eps]
    let words := sr2LFixedWords fw
    sr2LStateLog s parent fw.w d fw.k ++
    [ .req .fixedGrid (decide (0 < fw.tilt) && decide (fw.tilt ≤ 1) && decide (s.G < fw.mid) &&
        decide (fw.mid < fw.top) && decide (fw.top < fw.w)),
      .guard .fixed fw.m, .guard .fixed fw.f, .guard .fixed (s.R - fw.m),
      .guard .fixed (s.B - fw.w - fw.k - fw.f), .guard .fixed (fw.top - d - fw.k),
      .chi fw.m fw.f fw.tilt 0 ] ++
    sr2LProductLog ⟨s, fw.w, d, fw.k, fw.m, 0, 0, 0, none, none⟩ ++
    (if fw.rep then
      [ .req .horizontal (match fw.last.getLast? with
          | some v => sr2LHorizontalOk v
          | none => false),
        .note .repeatedLayouts ]
    else []) ++
    [ .req .shape (words.length == 3) ] ++
    sr2LPointsLog s fw.k fw.w (List.zip [s.G, fw.mid, fw.top] (List.zip due words))
  | .masked, .masked mw =>
    let a := inner.slope
    let gains := sr2LGains mw.aff inner.powers
    let pw := inner.powers
    [ .req .field (inner.prime == 17),
      .req .innerGrid (decide (s.G < 2 * mw.b) && decide (2 * mw.b < mw.top) &&
        decide (mw.top ≤ mw.w)) ] ++
    sr2LAffineLog s parent mw.w d mw.aff pw none ++
    [ .req .innerPowers (decide (0 < a) && decide (a ≤ pw.1) && decide (pw.1 ≤ 1)),
      .guard .innerReturn (2 * (1 - pw.1) * mw.b + pw.1 * s.G + gains.1 - d),
      .req .innerPowers (decide (0 < a) && decide (a ≤ pw.2) && decide (pw.2 ≤ 1)),
      .guard .innerReturn (2 * (1 - pw.2) * mw.b + pw.2 * s.G + gains.2 - d) ] ++
    sr2LVisibleLog (s.child mw.aff.y mw.aff.t s.G) mw.w
      (mw.terminal.1.order.getD mw.terminalOrder) (2 * (1 - a) * mw.b + a * s.G)
      mw.terminal.1 none ++
    sr2LVisibleLog (s.child mw.aff.y mw.aff.t mw.top) mw.w
      (mw.terminal.2.order.getD mw.terminalOrder) (2 * (1 - a) * mw.b + a * mw.top)
      mw.terminal.2 none
  | _, _ => [.req .branch false]

/-- Turn fee `max(b_main + g·u, b_pure + g·v)`. -/
def sr2LTurnFee (base powers : ℚ × ℚ) (g : ℚ) : ℚ :=
  max (base.1 + g * powers.1) (base.2 + g * powers.2)

/-- The segments of a turn anchor: `(l, r, mode, (left word, right word))`. -/
def sr2LTurnSegs (row : Sr2TurnAnchor) (branches : List Sr2Mode) :
    List (ℚ × ℚ × Sr2Mode × (Sr2SegWord × Sr2SegWord)) :=
  List.zip row.knots (List.zip row.knots.tail (List.zip branches row.steps))

/-- Logs of the turn segments. -/
def sr2LSegsLog (s : Sr2Lists) (row : Sr2TurnAnchor) (powers : ℚ × ℚ) (inner : Sr2Inner) :
    List (ℚ × ℚ × Sr2Mode × (Sr2SegWord × Sr2SegWord)) → List Sr2Entry
  | [] => []
  | (l, r, mode, (w0, w1)) :: rest =>
    [.req .turn (decide (l < r))] ++
    sr2LSegmentLog (s.child row.aff.y row.aff.t l mode.swap) row.w
      (sr2LTurnFee row.base powers l) mode.term w0 inner ++
    sr2LSegmentLog (s.child row.aff.y row.aff.t r mode.swap) row.w
      (sr2LTurnFee row.base powers r) mode.term w1 inner ++
    sr2LSegsLog s row powers inner rest

/-- `Proof.turn(s, w, d, row, family)` (the anchor parent order is `p / c`). -/
def sr2LTurnLog (pc : ℚ) (s : Sr2Lists) (row : Sr2TurnAnchor) (powers : ℚ × ℚ)
    (branches : List Sr2Mode) (inner : Sr2Inner) : List Sr2Entry :=
  let gains := sr2LGains row.aff powers
  let top := row.knots.getLastD 0
  sr2LAffineLog s pc row.w row.d row.aff powers none ++
  [ .guard .turnReturn (row.base.1 + gains.1 - row.d),
    .guard .turnReturn (row.base.2 + gains.2 - row.d),
    .req .turnGrid (decide (row.knots.head? = some 0) && decide (top ≤ row.w)),
    .guard .turnTail (top - sr2LTurnFee row.base powers top),
    .req .shape (row.knots.length == branches.length + 1 &&
      branches.length == row.steps.length) ] ++
  sr2LSegsLog s row powers inner (sr2LTurnSegs row branches)

/-! ## `Proof.grid` and `Proof.high` -/

structure Sr2Score where
  /-- First chi word `m`. -/
  m : ℚ
  /-- First chi word `f`. -/
  f : ℚ
  /-- First chi shared part. -/
  sh : ℚ
  /-- Second chi word `n`. -/
  n : ℚ
  /-- Second chi word `o`. -/
  o : ℚ
  /-- Second chi shared part. -/
  osh : ℚ
  /-- Cap on the second term. -/
  cap : ℚ
  /-- Whether the second term is present (`oi ≠ 0` / `of ≠ 0`). -/
  hasO : Bool
deriving DecidableEq, Repr

/-- Value of a nested score at slope `u`. -/
def Sr2Score.eval (sc : Sr2Score) (u : ℚ) : ℚ :=
  srChi sc.m sc.f u sc.sh + (if sc.hasO then min sc.cap (srChi sc.n sc.o u sc.osh) else 0)

/-- Chi preconditions of a nested score at slope `u`. -/
def Sr2Score.log (sc : Sr2Score) (u : ℚ) : List Sr2Entry :=
  [.chi sc.m sc.f u sc.sh] ++ (if sc.hasO then [.chi sc.n sc.o u sc.osh] else [])

/-- The expanded grid rows (with `"repeat"` turned into a copy of the last row at `g = top`). -/
def sr2LGridRows (br : Sr2Branch) (top : ℚ) : List Sr2Vertex :=
  if br.rep then
    br.vertices ++ (br.vertices.getLast?.map fun v => { v with g := top }).toList
  else br.vertices

/-- Strictly increasing list. -/
def sr2LStrictInc : List ℚ → Bool
  | a :: b :: rest => decide (a < b) && sr2LStrictInc (b :: rest)
  | _ => true

/-- The grid goal at a vertex from the previous and current lines `(intercept, slope)`. -/
def sr2LGridGoal (g : ℚ) : Option (ℚ × ℚ) → Option (ℚ × ℚ) → ℚ
  | some p, some c => max (p.1 + g * p.2) (c.1 + g * c.2)
  | some p, none => p.1 + g * p.2
  | none, some c => c.1 + g * c.2
  | none, none => 0

/-- Logs of the grid vertices: `prev` is line `i − 1`, `lines` starts at line `i`. -/
def sr2LGridRowsLog (s : Sr2Lists) (w k share cut ell cap : ℚ) :
    Option (ℚ × ℚ) → List Sr2Vertex → List (ℚ × ℚ) → List Sr2Entry
  | _, [], _ => []
  | prev, v :: vs, lines =>
    let cur := lines.head?
    sr2LVisibleLog (s.child k 0 v.g false share cut) w w (sr2LGridGoal v.g prev cur) v.word
      (some ell) ++
    [ .guard .ordinaryWire (cap - k - v.word.k), .note .highKnots ] ++
    sr2LGridRowsLog s w k share cut ell cap cur vs lines.tail

/-- `Proof.grid(s, w, d, branch, k, share, cut, penalty, score)`. -/
def sr2LGridLog (s : Sr2Lists) (w d : ℚ) (br : Sr2Branch) (k share cut penalty : ℚ)
    (score : Sr2Score) : List Sr2Entry :=
  let top := (w + s.X + share) / 2
  let rows := sr2LGridRows br top
  let gs := rows.map (·.g)
  let slopes := rows.dropLast.map (·.t)
  let intercept := slopes.map fun u => d + penalty - score.eval u + sr2Eps
  [ .guard .nestedCap br.ell, .guard .nestedCap (br.bound - k),
    .guard .nestedCap (w - s.X - share) ] ++
  sr2LFinishLog (s.child br.bound 0 0 false share cut) w br.ell br.terminal ++
  (if br.rep then
    [ .req .horizontal (match br.vertices.getLast? with
        | some v => sr2LHorizontalOk v.word
        | none => false),
      .note .repeatedLayouts ]
  else []) ++
  [ .req .highGrid (decide (2 ≤ rows.length) && decide (gs.head? = some 0) &&
      decide (gs.getLast? = some top) && decide (slopes.getLast? = some 0) && sr2LStrictInc gs &&
      slopes.all fun u => decide (0 ≤ u) && decide (u ≤ 1)) ] ++
  slopes.flatMap score.log ++
  [ .guard .directPlateau (top - intercept.getLastD 0) ] ++
  sr2LGridRowsLog s w k share cut br.ell br.bound none rows (List.zip intercept slopes)

/-- Chunks `(oi, of, yi, yf)` of a high anchor (zeros without a section). -/
def Sr2HighAnchor.chunks (row : Sr2HighAnchor) : ℚ × ℚ × ℚ × ℚ :=
  match row.sec with
  | some sc => (sc.oi, sc.of, sc.yi, sc.yf)
  | none => (0, 0, 0, 0)

/-- `inside(u) = χ(m, b, u) + [oi ≠ 0] min(yi, χ(n, oi, u))`. -/
def Sr2HighAnchor.insideScore (row : Sr2HighAnchor) (s : Sr2Lists) : Sr2Score :=
  let (oi, _, yi, _) := row.chunks
  ⟨row.m, row.S - oi, 0, s.R - row.m, oi, 0, yi, oi != 0⟩

/-- `outside(u) = χ(m, f, u, b) + [of ≠ 0] min(yf, χ(n, of, u, oi))`. -/
def Sr2HighAnchor.outsideScore (row : Sr2HighAnchor) (s : Sr2Lists) : Sr2Score :=
  let (oi, of, _, yf) := row.chunks
  ⟨row.m, row.f, row.S - oi, s.R - row.m, of, oi, yf, of != 0⟩

/-- `Proof.high(s, w, d, row, grouped)`. -/
def sr2LHighLog (pc : ℚ) (s : Sr2Lists) (row : Sr2HighAnchor) (grouped : Bool) :
    List Sr2Entry :=
  let (oi, of, yi, yf) := row.chunks
  let b := row.S - oi
  let o := oi + of
  let n := s.R - row.m
  let gate : Option Sr2Gate := match row.sec with
    | some sc => if o = 0 then none else some ⟨n + o, o + yi + yf, o, sc.fan⟩
    | none => none
  sr2LStateLog s pc row.w row.d row.k ++
  [ .req .familyType (if grouped then decide (0 < row.h) && decide (0 < row.S)
      else decide (row.h = 0) && decide (row.S = 0)),
    .req .innerChunk ((decide (oi = 0) && decide (yi = 0)) ||
      (decide (0 < oi) && decide (oi < row.S) && decide (0 < yi) && decide (yi < row.h))),
    .req .outerChunk ((decide (of = 0) && decide (yf = 0)) ||
      (decide (0 < of) && decide (0 < yf) && decide (yf < row.k - row.h))),
    .req .outerChunk ((!(Sr2ProductRec.isDense ⟨s, row.w, row.d, row.k, row.m, o, 0, 0, gate, none⟩)
        && gate.isSome) || (decide (yi = 0) && decide (yf = 0))),
    .guard .envelope (row.k - row.h), .guard .envelope row.m, .guard .envelope row.f,
    .guard .envelope n, .guard .envelope (s.B - row.w - row.k - b - row.f - o),
    .guard .envelope (n - o) ] ++
  sr2LProductLog ⟨s, row.w, row.d, row.k, row.m, o, 0, 0, gate, none⟩ ++
  (if grouped then
    match row.inside with
    | some br => sr2LGridLog s row.w row.d br row.k 0 0 row.h (row.insideScore s)
    | none => [.req .shape false]
  else []) ++
  sr2LGridLog s row.w row.d row.outside row.k row.h row.S row.k (row.outsideScore s)

/-! ## Families, root and `Proof.check` -/

/-- The anchor state `(1 − x, 1 − ν, 1/c, x, 0)`. -/
def SrCert2.anchorState (C : SrCert2) (x : ℚ) : Sr2Lists := ⟨1 - x, 1 - C.nu, 1 / C.c, x, 0⟩

/-- The anchor header requirement `0 ≤ x < 1 ∧ c·w < p`. -/
def sr2LAnchorHdr (C : SrCert2) (x w : ℚ) : List Sr2Entry :=
  [ .req .anchor (decide (0 ≤ x) && decide (x < 1) && decide (C.c * w < C.p)) ]

/-- One turn anchor. -/
def sr2LTurnAnchorLog (C : SrCert2) (powers : ℚ × ℚ) (branches : List Sr2Mode)
    (inner : Sr2Inner) (a : Sr2TurnAnchor) : List Sr2Entry :=
  sr2LAnchorHdr C a.x a.w ++
  sr2LTurnLog (C.p / C.c) (C.anchorState a.x) a powers branches inner

/-- One grouped/individual anchor. -/
def sr2LHighAnchorLog (C : SrCert2) (grouped : Bool) (a : Sr2HighAnchor) : List Sr2Entry :=
  sr2LAnchorHdr C a.x a.w ++ sr2LHighLog (C.p / C.c) (C.anchorState a.x) a grouped

/-- The log of anchor `side` (`0` or `1`) of a family. -/
def sr2LAnchorLog (C : SrCert2) (k : Sr2FamilyKind) (side : Bool) : List Sr2Entry :=
  match k with
  | .turn powers branches inner a0 a1 =>
    sr2LTurnAnchorLog C powers branches inner (if side then a1 else a0)
  | .grouped a0 a1 => sr2LHighAnchorLog C true (if side then a1 else a0)
  | .individual a0 a1 => sr2LHighAnchorLog C false (if side then a1 else a0)

/-- Interval coverage `a ≤ lo < hi ≤ b` of a family. -/
def sr2LCoverLog (lo : ℚ) (fam : Sr2Family) : List Sr2Entry :=
  let e := fam.kind.ends
  [ .req .coverage (decide (e.1.1 ≤ lo) && decide (lo < fam.stop) && decide (fam.stop ≤ e.2.1)) ]

/-- One family started at `lo`. -/
def sr2LFamilyLog (C : SrCert2) (lo : ℚ) (fam : Sr2Family) : List Sr2Entry :=
  sr2LAnchorLog C fam.kind false ++ sr2LAnchorLog C fam.kind true ++ sr2LCoverLog lo fam

/-- All families, threading the charged left end. -/
def sr2LFamiliesLog (C : SrCert2) : ℚ → List Sr2Family → List Sr2Entry
  | _, [] => []
  | lo, fam :: rest => sr2LFamilyLog C lo fam ++ sr2LFamiliesLog C fam.stop rest

/-- Interpolated saving at `x` between the anchors `(a, u)` and `(b, q)`. -/
def sr2LInterp (e : (ℚ × ℚ) × (ℚ × ℚ)) (x : ℚ) : ℚ :=
  e.1.2 + (e.2.2 - e.1.2) * (x - e.1.1) / (e.2.1 - e.1.1)

/-- The schedule endpoint list `checks`: per family `(lo, d(lo))` and `(hi, d(hi))`. -/
def sr2LChecks : ℚ → List Sr2Family → List (ℚ × ℚ)
  | _, [] => []
  | lo, fam :: rest =>
    (lo, sr2LInterp fam.kind.ends lo) :: (fam.stop, sr2LInterp fam.kind.ends fam.stop) ::
      sr2LChecks fam.stop rest

/-- The final charged end (`lo` after the loop; the tail threshold). -/
def sr2LLastStop : ℚ → List Sr2Family → ℚ
  | lo, [] => lo
  | _, fam :: rest => sr2LLastStop fam.stop rest

/-- The root state `(1, 1, 1, 0, 0)`. -/
def sr2LRootState : Sr2Lists := ⟨1, 1, 1, 0, 0⟩

/-- The model guards and the three global bills. -/
def sr2LModelLog (C : SrCert2) : List Sr2Entry :=
  [ .guard .model C.cut, .guard .model C.c, .guard .model C.p, .guard .model C.nu,
    .guard .model (1 - C.nu), .guard .model (3 - C.target),
    .bill .visits (3 - C.p + C.primary.aff.k),
    .bill .filter (9 / 4 + 3 * C.p / 2),
    .bill .listingOutput (3 - C.p),
    .req .allExchanges (decide (C.start = 0)) ]

/-- The root comparisons for one moment `(u, gain)`: one `corrections` bill per endpoint, then the
`tail` bill. -/
def sr2LMomentLog (C : SrCert2) (checks : List (ℚ × ℚ)) (lo u gain : ℚ) : List Sr2Entry :=
  checks.flatMap (fun xd =>
    [ .bill .corrections (3 - gain - C.c * (xd.2 - u * xd.1)), .comparison xd.1 xd.2 u gain ]) ++
  [ .bill .tail (3 - gain - C.c * lo * (1 - u)) ]

/-- The root: root extension guards, the primary affine product and the 24 comparisons. -/
def sr2LRootLog (C : SrCert2) : List Sr2Entry :=
  let P := C.primary
  let checks := sr2LChecks C.start C.families
  let lo := sr2LLastStop C.start C.families
  let gains := sr2LGains P.aff P.powers
  [ .guard .rootExtension (C.cut - P.s), .guard .rootExtension (C.c * C.nu + C.cut - P.v),
    .req .emptySchedule (!checks.isEmpty) ] ++
  sr2LAffineLog sr2LRootState C.p C.p (3 - C.target) P.aff P.powers (some P.price) ++
  sr2LMomentLog C checks lo P.powers.1 gains.1 ++
  sr2LMomentLog C checks lo P.powers.2 gains.2

def sr2LLog (C : SrCert2) : List Sr2Entry :=
  sr2LModelLog C ++ sr2LFamiliesLog C C.start C.families ++ sr2LRootLog C


/-! ## Extraction for consumers -/

/-- The visited list states. -/
def sr2LStates (log : List Sr2Entry) : List Sr2StateRec :=
  log.filterMap fun | .state r => some r | _ => none

/-- The products. -/
def sr2LProducts (log : List Sr2Entry) : List Sr2ProductRec :=
  log.filterMap fun | .product r => some r | _ => none

/-- The affine layouts with their gains. -/
def sr2LAffines (log : List Sr2Entry) : List Sr2AffineRec :=
  log.filterMap fun | .affine r => some r | _ => none


/-- The sparse price calls `(IncAxes, witness)` (W19: six-cone; W24: cap). -/
def sr2LPriceCalls (log : List Sr2Entry) : List (IncAxes × Sr2Fan) :=
  (sr2LProducts log).filterMap fun p =>
    if p.isDense then none else p.gate.map fun g => (p.axes g, g.fan)

/-- Six-cone calls only: `(IncAxes, center, tau)`. -/
def sr2LSixConeCalls (log : List Sr2Entry) : List (IncAxes × (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)) :=
  (sr2LPriceCalls log).filterMap fun
    | (a, .sixCone v t) => some (a, v, t)
    | _ => none


/-- The witness is an angular cap/edges tree. -/
def Sr2Fan.isCap : Sr2Fan → Bool
  | .capPrimary => true
  | .capAnchor _ _ => true
  | _ => false




/-! ## Decomposition into shards -/

/-- The interval-coverage requirements alone (cheap; decided separately from the anchors). -/
def sr2LCoversLog : ℚ → List Sr2Family → List Sr2Entry
  | _, [] => []
  | lo, fam :: rest => sr2LCoverLog lo fam ++ sr2LCoversLog fam.stop rest

/-- Assemble the families' log from per-anchor shards and the coverage log. -/
theorem sr2LFamiliesLog_all (C : SrCert2) (ok : Sr2Entry → Bool) :
    ∀ (lo : ℚ) (fams : List Sr2Family),
      (∀ f ∈ fams, (sr2LAnchorLog C f.kind false).all ok = true ∧
        (sr2LAnchorLog C f.kind true).all ok = true) →
      (sr2LCoversLog lo fams).all ok = true →
      (sr2LFamiliesLog C lo fams).all ok = true
  | _, [], _, _ => rfl
  | lo, f :: rest, ha, hc => by
    simp only [sr2LCoversLog, List.all_append, Bool.and_eq_true] at hc
    have h0 := ha f (List.mem_cons_self ..)
    have hr := sr2LFamiliesLog_all C ok f.stop rest
      (fun g hg => ha g (List.mem_cons_of_mem _ hg)) hc.2
    simp only [sr2LFamiliesLog, sr2LFamilyLog, List.all_append, Bool.and_eq_true]
    exact ⟨⟨⟨h0.1, h0.2⟩, hc.1⟩, hr⟩



/-- The quantitative checker (`slack ≤` every guard, every bill `≤ cap`). -/
def sr2LCheckM (C : SrCert2) (slack cap : ℚ) : Bool :=
  (sr2LLog C).all (sr2LEntryOkM slack cap)

/-- The quantitative checker is the conjunction of the model, families and root shards. -/
theorem sr2LCheckM_iff (C : SrCert2) (slack cap : ℚ) :
    sr2LCheckM C slack cap = true ↔
      (sr2LModelLog C).all (sr2LEntryOkM slack cap) = true ∧
      (sr2LFamiliesLog C C.start C.families).all (sr2LEntryOkM slack cap) = true ∧
      (sr2LRootLog C).all (sr2LEntryOkM slack cap) = true := by
  simp only [sr2LCheckM, sr2LLog, List.all_append, Bool.and_eq_true, and_assoc]



end Modular
end APSPResearch

end
end

section

@[expose] public section


/-!
# Shared-rows ledger at 2.8532298: data (W2, `ModSr2LedgerData`)

Do not edit by hand.

Exact rational transcription in the schema of `ModSr2LedgerDef`. The seven angular cap/edges price
trees are not transcribed (W24); the gates that use them name them:

* `.capPrimary`: 21575941 bytes of JSON
* `(.capAnchor 1 0)`: 1609080 bytes of JSON
* `(.capAnchor 1 1)`: 1617496 bytes of JSON
* `(.capAnchor 2 0)`: 1203846 bytes of JSON
* `(.capAnchor 2 1)`: 1191825 bytes of JSON
* `(.capAnchor 3 0)`: 95442 bytes of JSON
* `(.capAnchor 4 1)`: 1154991 bytes of JSON
-/

namespace APSPResearch
namespace Modular

/-- Root product of the witness (its cap tree `primary.fan` is not transcribed). -/
def srCert2Primary : Sr2Primary :=
  {
    aff := {
      k := (432668837 / 2500000000),
      y := (20647941 / 2500000000),
      t := (2994981 / 1000000000),
      z := (4582833848477009139 / 40000000000000000000),
      xf := (493137955047803 / 10000000000000000),
      vy := (58882172111723 / 10000000000000000),
      vt := (149749 / 50000000),
      rho := (290466440515159 / 2500000000000000),
      prime := 17,
      F := {
        sites := [
          (2973, (1091124180119 / 10000000000000000)), (12271, (37038143996823 / 10000000000000000)),
          (14079, (8022525283219 / 2000000000000000)), (24063, (1573714112873 / 250000000000000)),
          (24543, (10531526825889 / 2000000000000000)), (28671, (1193998336951 / 400000000000000))],
        weights := [((340689183881 / 500000000000), [10000000, 16217771, 16217772, 18405284, 18405267, 20956353])] },
      O := {
        sites := [
          (339, (379777009666697 / 10000000000000000)), (295, (14327365341513 / 625000000000000)),
          (355, (19657284252867 / 2500000000000000)), (1175, (8401696012601 / 1250000000000000)),
          (1239, (3142438556819 / 10000000000000000))],
        weights := [
          ((4569599801 / 10000000000), [10000000, 9999982, 9999884, 12440086, 15495655]),
          ((340689183881 / 500000000000), [10000000, 10000003, 10000022, 13819897, 19154330])] },
      fan := .capPrimary },
    powers := ((340689183881 / 500000000000), (4569599801 / 10000000000)),
    price := (88012202702242990861 / 40000000000000000000) }

/-- Family 1 (turn), anchor 0 (x = 0). -/
def srCert2Fam1A0 : Sr2TurnAnchor :=
  {
    x := 0,
    w := (64043 / 200000),
    d := (1456120170241 / 10000000000000),
    aff := {
      k := (1746029789759 / 10000000000000),
      y := (277161345147 / 25000000000000),
      t := (464156762369 / 100000000000000),
      z := (172461534177 / 1562500000000),
      xf := (5187049318111 / 100000000000000),
      vy := (385776614891 / 50000000000000),
      vt := (464156362369 / 100000000000000),
      rho := (11559471084543 / 100000000000000),
      prime := 17,
      F := {
        sites := [
          (1335, (27285162289 / 100000000000000)), (8863, (9951246831 / 100000000000000)),
          (128944, (56344548439 / 100000000000000)), (126952, (130334837709 / 25000000000000)),
          (130776, (34573344067 / 6250000000000)), (130932, (59902699791 / 10000000000000)),
          (129012, (10318802493 / 2000000000000)), (131068, (62475512897 / 100000000000000))],
        weights := [((179003 / 250000), [10000, 11456, 17337, 19944, 19944, 22982, 22982, 30675])] },
      O := {
        sites := [
          (139, (2347046930989 / 100000000000000)), (295, (2118413395013 / 100000000000000)),
          (2127, (1192512612351 / 100000000000000)), (663, (90126224219 / 5000000000000))],
        weights := [
          ((58631 / 125000), [10000, 12525, 15703, 15703]),
          ((179003 / 250000), [10000, 14059, 19809, 19809])] },
      fan := (.capAnchor 1 0) },
    base := ((1092427382807 / 12500000000000), (2807853921039 / 20000000000000)),
    knots := [
      0, (4915278079819 / 50000000000000), (21640178062793 / 100000000000000),
      (3156725132197 / 10000000000000)],
    steps := [
      (
        (.masked
          {
            w := (30508873199687 / 100000000000000),
            aff := {
              k := (16469594194101 / 100000000000000),
              y := (1249642731269 / 100000000000000),
              t := (379351702189 / 100000000000000),
              z := (10181128634993 / 100000000000000),
              xf := (1271378434259 / 25000000000000),
              vy := (816467404859 / 100000000000000),
              vt := (5894705881 / 1562500000000),
              rho := (12172478375223 / 100000000000000),
              prime := 17,
              F := {
                sites := [
                  (126952, (1227422085001 / 100000000000000)),
                  (130776, (438183723977 / 50000000000000)),
                  (130932, (137040652949 / 25000000000000))],
                weights := [((98841 / 125000), [10000, 10000, 11665])] },
              O := {
                sites := [
                  (139, (58511091803 / 50000000000000)), (4119, (893668105453 / 20000000000000)),
                  (295, (1179893869471 / 50000000000000)), (395, (134107469681 / 100000000000000))],
                weights := [
                  ((248937 / 500000), [10000, 12687, 12687, 12687]),
                  ((98841 / 125000), [10000, 14104, 14104, 14104])] },
              fan := (.sixCone
                (48315366648, 9899314683, 41785318668)
                (39216077749, 49604307378, 11179614873)) },
            b := (3152995878801 / 25000000000000),
            top := (3152995928801 / 12500000000000),
            terminalOrder := (3266173797127 / 12500000000000),
            terminal := (
              {
                k := (3457249118689 / 25000000000000), m := (16397366777169 / 50000000000000),
                f := (6060518020461 / 12500000000000), o := (10380393791247 / 100000000000000),
                order := (some (5298939630171 / 20000000000000)) },
              {
                k := (878958477703 / 100000000000000), m := (16400371994457 / 50000000000000),
                f := (2582126769613 / 4000000000000), o := (3813357242751 / 50000000000000) }) }),
        (.masked
          {
            w := (30192257147031 / 100000000000000),
            aff := {
              k := (1154198443627 / 10000000000000),
              y := (280889189719 / 50000000000000),
              t := (56728309161 / 5000000000000),
              z := (5046773803109 / 100000000000000),
              xf := (5360643649941 / 100000000000000),
              vy := (1 / 250000000),
              vt := (56728289161 / 5000000000000),
              rho := (8604627038231 / 100000000000000),
              prime := 17,
              F := {
                sites := [
                  (126952, (1110597267313 / 50000000000000)),
                  (130776, (571539141289 / 50000000000000)), (130932, (1 / 5000000))],
                weights := [((98841 / 125000), [10000, 10000, 11740])] },
              O := {
                sites := [
                  (139, (1318938397859 / 50000000000000)), (295, (730666638533 / 50000000000000)),
                  (395, (244379338243 / 100000000000000)), (2127, (1261417091581 / 100000000000000)),
                  (663, (28297624303 / 10000000000000))],
                weights := [
                  ((248937 / 500000), [10000, 12652, 12652, 16028, 16028]),
                  ((98841 / 125000), [10000, 14053, 14053, 19798, 19798])] },
              fan := (.sixCone
                (48711468776, 11211928280, 40076602944)
                (39041682826, 49999726503, 10958590671)) },
            b := (1502851861449 / 10000000000000),
            top := (1502851881449 / 5000000000000),
            terminalOrder := (15090898638247 / 50000000000000),
            terminal := (
              {
                k := (943739803837 / 6250000000000), m := (3214144976173 / 12500000000000),
                f := (24196401046127 / 50000000000000), o := (1375834122467 / 25000000000000),
                order := (some (30192257137031 / 100000000000000)) },
              {
                k := (10707879867 / 50000000000000), m := (5037050976361 / 20000000000000),
                f := (6423650489253 / 10000000000000), o := (4748514651787 / 100000000000000) }) })),
      (
        (.visible
          (14304187978931 / 50000000000000)
          {
            k := (9958103247101 / 100000000000000),
            m := (15537649796949 / 100000000000000),
            f := (35686010589201 / 100000000000000),
            o := (6304877351459 / 25000000000000),
            proj := (some
              {
                r := 1,
                y := (9093228956659 / 100000000000000),
                extra := (3 / 1000000000),
                fan := (.sixCone
                  (50622149865, 7313838519, 42064011616)
                  (34769244582, 55123342234, 10107413184)) }) }
          (1 / 10000000)
          .formula),
        (.visible
          (3582504855651 / 12500000000000)
          {
            k := (553249025957 / 12500000000000),
            m := (6114065099571 / 25000000000000),
            f := (48299574423477 / 100000000000000),
            o := (18086393723659 / 100000000000000),
            proj := (some
              {
                r := 1,
                y := (553248975957 / 12500000000000),
                extra := (525877556751 / 25000000000000),
                fan := (.sixCone
                  (52754037223, 10431516966, 36814445811)
                  (34648951439, 55709128923, 9641919638)) }) }
          (1 / 10000000)
          .formula)),
      (
        (.fixed
          {
            w := (3202149999 / 10000000000),
            k := (519270865071 / 20000000000000),
            m := (8153640825657 / 50000000000000),
            f := (12970828976929 / 20000000000000),
            tilt := (9985293552467 / 25000000000000),
            mid := (6365948906653 / 50000000000000),
            top := (73247839393 / 250000000000),
            last := [
              {
                k := (1377182619081 / 50000000000000), m := (5856521489119 / 20000000000000),
                f := (10645750097583 / 20000000000000), o := (1108878644821 / 12500000000000) },
              {
                k := (5191099027093 / 100000000000000), m := (23315316406333 / 100000000000000),
                f := (438882868891 / 800000000000), o := (4802687246177 / 100000000000000) }],
            rep := true }),
        (.fixed
          {
            w := (159 / 500),
            k := (66705570437 / 50000000000000),
            m := (37574342229 / 250000000000),
            f := (33769294029563 / 50000000000000),
            tilt := (111295523369 / 250000000000),
            mid := (3 / 25),
            top := (79092879669 / 250000000000),
            last := [
              {
                k := (1 / 1000000), m := (61120074161 / 200000000000),
                f := (28108435653913 / 50000000000000), o := (113216167513 / 1000000000000) },
              {
                k := (1247289341 / 1000000000000), m := (116384518921 / 500000000000),
                f := (31277121299513 / 50000000000000), o := (2429808263 / 50000000000) }],
            rep := true }))] }

/-- Family 1 (turn), anchor 1 (x = 621/20000). -/
def srCert2Fam1A1 : Sr2TurnAnchor :=
  {
    x := (621 / 20000),
    w := (158573 / 500000),
    d := (99875378953 / 625000000000),
    aff := {
      k := (7867269483757 / 50000000000000),
      y := (1131604783733 / 100000000000000),
      t := (85691966437 / 20000000000000),
      z := (1953811407029 / 20000000000000),
      xf := (4830134592649 / 100000000000000),
      vy := (353443553767 / 50000000000000),
      vt := (85691886437 / 20000000000000),
      rho := (10739431649047 / 100000000000000),
      prime := 17,
      F := {
        sites := [
          (1335, (9040971797 / 25000000000000)), (8863, (17097492571 / 25000000000000)),
          (128944, (4406287549 / 50000000000000)), (126952, (452333111771 / 50000000000000)),
          (130776, (698586166893 / 100000000000000)), (130932, (560116852197 / 100000000000000)),
          (129012, (190958432449 / 50000000000000)), (131068, (1907064073 / 100000000000000))],
        weights := [((179003 / 250000), [10000, 11562, 18009, 20922, 20922, 24356, 24356, 33204])] },
      O := {
        sites := [
          (139, (97288231591 / 4000000000000)), (295, (397193921413 / 20000000000000)),
          (2127, (1155317982221 / 100000000000000)), (663, (1408136037073 / 100000000000000))],
        weights := [
          ((58631 / 125000), [10000, 12537, 15734, 15734]),
          ((179003 / 250000), [10000, 14080, 19869, 19869])] },
      fan := (.capAnchor 1 1) },
    base := ((4392636918027 / 50000000000000), (1876210852323 / 12500000000000)),
    knots := [0, (6113270616551 / 50000000000000), (25203725978403 / 100000000000000), (783 / 2500)],
    steps := [
      (
        (.masked
          {
            w := (3171459999 / 10000000000),
            aff := {
              k := (2088114096427 / 12500000000000),
              y := (62478863121 / 5000000000000),
              t := (161681833247 / 50000000000000),
              z := (10175429964429 / 100000000000000),
              xf := (5417745503607 / 100000000000000),
              vy := (394186618443 / 50000000000000),
              vt := (161681633247 / 50000000000000),
              rho := (10952541206613 / 100000000000000),
              prime := 17,
              F := {
                sites := [
                  (29719, (1746798187 / 5000000000000)), (128944, (56557023379 / 50000000000000)),
                  (126952, (386111294797 / 100000000000000)),
                  (130776, (252018487287 / 50000000000000)),
                  (130932, (208221353939 / 25000000000000)),
                  (129012, (499118344709 / 100000000000000)),
                  (131052, (311720382473 / 100000000000000)), (131068, (1 / 5000000))],
                weights := [((98841 / 125000), [11293, 16444, 18699, 18699, 21324, 21324, 24395, 27970])] },
              O := {
                sites := [
                  (139, (1806950191319 / 100000000000000)), (4119, (1414095820107 / 50000000000000)),
                  (295, (562655384193 / 25000000000000))],
                weights := [
                  ((248937 / 500000), [10000, 12722, 12722]),
                  ((98841 / 125000), [10000, 14164, 14164])] },
              fan := (.sixCone
                (50052067482, 8343759832, 41604172686)
                (38945625235, 50147571062, 10906803703)) },
            b := (12632962250909 / 100000000000000),
            top := (25265924901819 / 100000000000000),
            terminalOrder := (13066274345819 / 50000000000000),
            terminal := (
              {
                k := (12232845448719 / 100000000000000), m := (16851803553167 / 50000000000000),
                f := (25491736492791 / 50000000000000), o := (4741762941539 / 50000000000000),
                order := (some (1323271443001 / 5000000000000)) },
              {
                k := (86662359067 / 10000000000000), m := (410883074487 / 1250000000000),
                f := (12921914217051 / 20000000000000), o := (3778264904919 / 50000000000000) }) }),
        (.masked
          {
            w := (15855511824913 / 50000000000000),
            aff := {
              k := (5483228444487 / 50000000000000),
              y := (30298105977 / 2500000000000),
              t := (52430396759 / 12500000000000),
              z := (1093382211681 / 20000000000000),
              xf := (274988611139 / 6250000000000),
              vy := (170070295459 / 25000000000000),
              vt := (419430188923 / 100000000000000),
              rho := (2201618320107 / 25000000000000),
              prime := 17,
              F := {
                sites := [
                  (126952, (607193821739 / 50000000000000)), (130776, (88359100089 / 6250000000000)),
                  (130932, (229517762649 / 100000000000000)), (129012, (250551029 / 62500000000))],
                weights := [((98841 / 125000), [10000, 10000, 11490, 11490])] },
              O := {
                sites := [
                  (139, (701368971117 / 25000000000000)), (295, (218645384293 / 20000000000000)),
                  (2127, (482567094359 / 50000000000000)), (663, (722899691427 / 100000000000000))],
                weights := [
                  ((248937 / 500000), [10000, 12718, 16192, 16192]),
                  ((98841 / 125000), [10000, 14162, 20099, 20099])] },
              fan := (.sixCone
                (49709631126, 10854280541, 39436088333)
                (38732668734, 50196002568, 11071328698)) },
            b := (987001253973 / 6250000000000),
            top := (31584040527137 / 100000000000000),
            terminalOrder := (31668681127989 / 100000000000000),
            terminal := (
              {
                k := (1430595448723 / 10000000000000), m := (23355074444273 / 100000000000000),
                f := (23715123935179 / 50000000000000), o := (2859024709921 / 50000000000000),
                order := (some (3171102139997 / 10000000000000)) },
              {
                k := (4203152167 / 5000000000000), m := (1573518536723 / 6250000000000),
                f := (62674746592367 / 100000000000000), o := (4737782413703 / 100000000000000) }) })),
      (
        (.visible
          (30782457011197 / 100000000000000)
          {
            k := (2509475193171 / 25000000000000),
            m := (2866379393871 / 20000000000000),
            f := (16138429524519 / 50000000000000),
            o := (26374782367081 / 100000000000000),
            proj := (some
              {
                r := 1,
                y := (4618935733027 / 50000000000000),
                extra := (150003 / 50000000000000),
                fan := (.sixCone
                  (50615810084, 8561790867, 40822399050)
                  (34199643814, 55067860109, 10732496076)) }) }
          (1 / 10000000)
          .formula),
        (.visible
          (15108432184851 / 50000000000000)
          {
            k := (8463549721 / 250000000000),
            m := (22791228420927 / 100000000000000),
            f := (2442895883439 / 5000000000000),
            o := (17011797273119 / 100000000000000),
            proj := (some
              {
                r := 1,
                y := (8463548721 / 250000000000),
                extra := (336972629553 / 12500000000000),
                fan := (.sixCone
                  (53585698484, 10547166788, 35867134727)
                  (34522699933, 55843449403, 9633850664)) }) }
          (1 / 10000000)
          .formula)),
      (
        (.fixed
          {
            w := (3171459999 / 10000000000),
            k := (1627718502899 / 100000000000000),
            m := (79569973097 / 500000000000),
            f := (66129680707101 / 100000000000000),
            tilt := (31071678833 / 100000000000),
            mid := (6210185488843 / 50000000000000),
            top := (601210538201 / 2000000000000),
            last := [
              {
                k := (7675222717 / 500000000000), m := (47463519031 / 200000000000),
                f := (54389081822401 / 100000000000000), o := (102055543413 / 1000000000000) },
              {
                k := (1627718502899 / 50000000000000), m := (21986268200279 / 100000000000000),
                f := (57405933669039 / 100000000000000), o := (683538754033 / 12500000000000) }],
            rep := true }),
        (.fixed
          {
            w := (631 / 2000),
            k := (2299 / 4000000),
            m := (9844654493 / 62500000000),
            f := (339322621 / 500000000),
            tilt := (157555205781 / 500000000000),
            mid := (3 / 25),
            top := (628187487101 / 2000000000000),
            last := [
              {
                k := (524229 / 100000000000), m := (251230338559 / 1000000000000),
                f := (559895241027 / 1000000000000), o := (118744758683 / 1000000000000) },
              {
                k := (115050000001 / 100000000000000), m := (217228394497 / 1000000000000),
                f := (62184890373499 / 100000000000000), o := (11129167653 / 200000000000) }],
            rep := true }))] }

/-- Family 1 (turn), charged stop 621/20000. -/
def srCert2Fam1 : Sr2Family :=
  {
    stop := (621 / 20000),
    kind := (.turn
      ((179003 / 250000), (58631 / 125000))
      [⟨true, .masked⟩, ⟨true, .visible⟩, ⟨true, .fixed⟩]
      { prime := 17, slope := (248937 / 500000), powers := ((98841 / 125000), (248937 / 500000)) }
      srCert2Fam1A0
      srCert2Fam1A1) }

/-- Family 2 (turn), anchor 0 (x = 621/20000). -/
def srCert2Fam2A0 : Sr2TurnAnchor :=
  {
    x := (621 / 20000),
    w := (39441 / 125000),
    d := (799005588551 / 5000000000000),
    aff := {
      k := (622907513159 / 4000000000000),
      y := (846444815159 / 100000000000000),
      t := (369840284607 / 100000000000000),
      z := (2081214849959 / 20000000000000),
      xf := (169949089681 / 4000000000000),
      vy := (137011413137 / 25000000000000),
      vt := (369839884607 / 100000000000000),
      rho := (2843866094423 / 25000000000000),
      prime := 17,
      F := {
        sites := [
          (1335, (2575723699 / 10000000000000)), (8863, (1 / 5000000)),
          (128944, (5302246691 / 25000000000000)), (126952, (301342288777 / 50000000000000)),
          (130776, (299313686843 / 50000000000000)), (130932, (36967518961 / 6250000000000)),
          (129012, (97605742093 / 20000000000000)), (131068, (29052465771 / 25000000000000))],
        weights := [((336337 / 500000), [10000, 11388, 16924, 19349, 19349, 22157, 22157, 29191])] },
      O := {
        sites := [
          (139, (176804260831 / 25000000000000)), (295, (56373190921 / 2500000000000)),
          (395, (481348884901 / 20000000000000)), (2127, (371800567051 / 20000000000000)),
          (663, (1 / 5000000))],
        weights := [
          ((469499 / 1000000), [10000, 12515, 12515, 15678, 15678]),
          ((336337 / 500000), [10000, 13788, 13788, 19049, 19049])] },
      fan := (.capAnchor 2 0) },
    base := ((1970334563413 / 20000000000000), (15010722443129 / 100000000000000)),
    knots := [0, (5888024723863 / 50000000000000), (5078429556849 / 20000000000000), (1249 / 4000)],
    steps := [
      (
        (.masked
          {
            w := (3155279999 / 10000000000),
            aff := {
              k := (16542077146871 / 100000000000000),
              y := (648675670499 / 50000000000000),
              t := (79000709903 / 25000000000000),
              z := (2464392140277 / 25000000000000),
              xf := (1390168961117 / 25000000000000),
              vy := (201957375421 / 25000000000000),
              vt := (79000609903 / 25000000000000),
              rho := (10624437947001 / 100000000000000),
              prime := 17,
              F := {
                sites := [
                  (29719, (28931869413 / 100000000000000)), (128944, (29619961321 / 25000000000000)),
                  (126952, (362748189241 / 100000000000000)),
                  (130776, (515471217419 / 100000000000000)),
                  (130932, (109861551171 / 12500000000000)),
                  (129012, (605639046167 / 100000000000000)),
                  (131052, (139538996603 / 50000000000000)), (131068, (1 / 5000000))],
                weights := [((40367 / 50000), [11283, 16381, 18608, 18608, 21197, 21197, 24224, 27743])] },
              O := {
                sites := [
                  (139, (520597564889 / 20000000000000)), (4119, (400936717483 / 20000000000000)),
                  (295, (436272482959 / 20000000000000))],
                weights := [
                  ((497563 / 1000000), [10000, 12731, 12731]),
                  ((40367 / 50000), [10000, 14180, 14180])] },
              fan := (.sixCone
                (50482263604, 7946220935, 41571515461)
                (39074817288, 50136947416, 10788235296)) },
            b := (12637326413297 / 100000000000000),
            top := (12637326613297 / 50000000000000),
            terminalOrder := (26155761098381 / 100000000000000),
            terminal := (
              {
                k := (12248595606417 / 100000000000000), m := (16880811508243 / 50000000000000),
                f := (51277942585977 / 100000000000000), o := (1178930636241 / 12500000000000),
                order := (some (6623112465913 / 25000000000000)) },
              {
                k := (871478961833 / 100000000000000), m := (16442903124931 / 50000000000000),
                f := (32445117803961 / 50000000000000), o := (3766478738919 / 50000000000000) }) }),
        (.masked
          {
            w := (3155279999 / 10000000000),
            aff := {
              k := (5506616853607 / 50000000000000),
              y := (580344117961 / 100000000000000),
              t := (1347577699 / 125000000000),
              z := (4698635815931 / 100000000000000),
              xf := (5236534932083 / 100000000000000),
              vy := (1 / 250000000),
              vt := (1347577199 / 125000000000),
              rho := (316752925333 / 4000000000000),
              prime := 17,
              F := {
                sites := [
                  (126952, (751857314499 / 50000000000000)), (130776, (42210091387 / 4000000000000)),
                  (130932, (674039403793 / 100000000000000)),
                  (129012, (144357049177 / 100000000000000))],
                weights := [((40367 / 50000), [10000, 10000, 11473, 11473])] },
              O := {
                sites := [
                  (139, (696469131993 / 25000000000000)), (295, (1469580999143 / 100000000000000)),
                  (2127, (273444750039 / 25000000000000)), (663, (156335588469 / 100000000000000))],
                weights := [
                  ((497563 / 1000000), [10000, 12723, 16205, 16205]),
                  ((40367 / 50000), [10000, 14171, 20124, 20124])] },
              fan := (.sixCone
                (50196371355, 10395094350, 39408534295)
                (38806771389, 50230425351, 10962803261)) },
            b := (7848967258777 / 50000000000000),
            top := (7848967358777 / 25000000000000),
            terminalOrder := (31533518390229 / 100000000000000),
            terminal := (
              {
                k := (14233420214607 / 100000000000000), m := (4876525329041 / 20000000000000),
                f := (48182222364707 / 100000000000000), o := (5481990586659 / 100000000000000),
                order := (some (1577639999 / 5000000000)) },
              {
                k := (92056339173 / 100000000000000), m := (5006576290499 / 20000000000000),
                f := (63258031157691 / 100000000000000), o := (4566827258881 / 100000000000000) }) })),
      (
        (.visible
          (6081987024089 / 20000000000000)
          {
            k := (9870368837659 / 100000000000000),
            m := (3580739843447 / 25000000000000),
            f := (6948095984733 / 20000000000000),
            o := (24451215318231 / 100000000000000),
            proj := (some
              {
                r := 1,
                y := (2191632522697 / 25000000000000),
                extra := (3 / 1000000000),
                fan := (.sixCone
                  (51337661297, 7325551169, 41336787534)
                  (34442480897, 55281449275, 10276069828)) }) }
          (1 / 10000000)
          .formula),
        (.visible
          (30227336736429 / 100000000000000)
          {
            k := (659005180149 / 20000000000000),
            m := (5693731236463 / 25000000000000),
            f := (1528000709017 / 3125000000000),
            o := (8526806937141 / 50000000000000),
            proj := (some
              {
                r := 1,
                y := (659005100149 / 20000000000000),
                extra := (43641578523 / 1562500000000),
                fan := (.sixCone
                  (53636823657, 10535992518, 35827183825)
                  (34529782099, 55841797855, 9628420046)) }) }
          (1 / 10000000)
          .formula)),
      (
        (.fixed
          {
            w := (3155279999 / 10000000000),
            k := (1540163051439 / 100000000000000),
            m := (31783566193 / 200000000000),
            f := (66379036158561 / 100000000000000),
            tilt := (155288352957 / 500000000000),
            mid := (6059840060389 / 50000000000000),
            top := (600257669571 / 2000000000000),
            last := [
              {
                k := (3911072799 / 250000000000), m := (59217452833 / 250000000000),
                f := (54668664226261 / 100000000000000), o := (101459428127 / 1000000000000) },
              {
                k := (3080326102877 / 100000000000000), m := (10610626423261 / 50000000000000),
                f := (28532099081631 / 50000000000000), o := (3117255946211 / 50000000000000) }],
            rep := true }),
        (.fixed
          {
            w := (6291 / 20000),
            k := (2299 / 4000000),
            m := (8282687897 / 50000000000),
            f := (339797621 / 500000000),
            tilt := (12593483409 / 40000000000),
            mid := (3 / 25),
            top := (624291851771 / 2000000000000),
            last := [
              {
                k := (253849 / 250000000000), m := (50088549483 / 200000000000),
                f := (56179229717 / 100000000000), o := (58900964717 / 500000000000) },
              {
                k := (2301 / 2000000), m := (105276024477 / 500000000000),
                f := (61589099589 / 100000000000), o := (6255374611 / 100000000000) }],
            rep := true }))] }

/-- Family 2 (turn), anchor 1 (x = 891/20000). -/
def srCert2Fam2A1 : Sr2TurnAnchor :=
  {
    x := (891 / 20000),
    w := (19733 / 62500),
    d := (207462591359 / 1250000000000),
    aff := {
      k := (14975792291273 / 100000000000000),
      y := (873754641691 / 100000000000000),
      t := (373684966853 / 100000000000000),
      z := (395401588513 / 4000000000000),
      xf := (260674365221 / 6250000000000),
      vy := (546277368059 / 100000000000000),
      vt := (373684566853 / 100000000000000),
      rho := (11176406134397 / 100000000000000),
      prime := 17,
      F := {
        sites := [
          (1335, (28581265273 / 100000000000000)), (8863, (19194156541 / 100000000000000)),
          (128944, (13053213939 / 100000000000000)), (126952, (143572798933 / 20000000000000)),
          (130776, (157722785551 / 25000000000000)), (130932, (3481824363 / 625000000000)),
          (129012, (416047375981 / 100000000000000)), (131068, (117837355833 / 100000000000000))],
        weights := [((336337 / 500000), [10000, 11426, 17158, 19686, 19686, 22626, 22626, 30035])] },
      O := {
        sites := [
          (139, (5904723291 / 781250000000)), (295, (1988062191577 / 100000000000000)),
          (395, (2284331346997 / 100000000000000)), (2127, (2060729616049 / 100000000000000)),
          (663, (1 / 5000000))],
        weights := [
          ((469499 / 1000000), [10000, 12506, 12506, 15657, 15657]),
          ((336337 / 500000), [10000, 13774, 13774, 19011, 19011])] },
      fan := (.capAnchor 2 1) },
    base := ((1992969179619 / 20000000000000), (7652820843577 / 50000000000000)),
    knots := [0, (12973391678543 / 100000000000000), (13395535140803 / 50000000000000), (313 / 1000)],
    steps := [
      (
        (.masked
          {
            w := (3157279999 / 10000000000),
            aff := {
              k := (8133578951423 / 50000000000000),
              y := (241059946239 / 20000000000000),
              t := (297248829693 / 100000000000000),
              z := (4920243179549 / 50000000000000),
              xf := (5390545762781 / 100000000000000),
              vy := (369438275637 / 50000000000000),
              vt := (297248429693 / 100000000000000),
              rho := (2044355271359 / 20000000000000),
              prime := 17,
              F := {
                sites := [
                  (29719, (1910837343 / 12500000000000)), (128944, (124648866379 / 100000000000000)),
                  (126952, (198095972407 / 100000000000000)),
                  (130776, (123394521151 / 50000000000000)),
                  (130932, (795349851649 / 100000000000000)),
                  (129012, (422077049739 / 100000000000000)),
                  (131052, (934503958529 / 100000000000000)), (131068, (419226529 / 500000000000))],
                weights := [((40367 / 50000), [10000, 14205, 16017, 16017, 18109, 18109, 20535, 23335])] },
              O := {
                sites := [
                  (139, (1861221160543 / 50000000000000)), (4119, (175613835251 / 20000000000000)),
                  (295, (2082889738419 / 100000000000000))],
                weights := [
                  ((497563 / 1000000), [10000, 12780, 12780]),
                  ((40367 / 50000), [10000, 14263, 14263])] },
              fan := (.sixCone
                (51532655067, 6322510222, 42144834710)
                (39098110902, 50412233359, 10489655738)) },
            b := (12646072367737 / 100000000000000),
            top := (12646072567737 / 50000000000000),
            terminalOrder := (5232237269049 / 20000000000000),
            terminal := (
              {
                k := (5784026010449 / 50000000000000), m := (16875313857617 / 50000000000000),
                f := (6506635175147 / 12500000000000), o := (9309584987011 / 100000000000000),
                order := (some (6623101227589 / 25000000000000)) },
              {
                k := (173808202149 / 20000000000000), m := (32901686000619 / 100000000000000),
                f := (32426930290163 / 50000000000000), o := (3769517691563 / 50000000000000) }) }),
        (.masked
          {
            w := (31541282980059 / 100000000000000),
            aff := {
              k := (633124630087 / 6250000000000),
              y := (13328708147 / 1000000000000),
              t := (232915004731 / 50000000000000),
              z := (2499538748543 / 50000000000000),
              xf := (997179958673 / 25000000000000),
              vy := (334521543559 / 50000000000000),
              vt := (222937191089 / 50000000000000),
              rho := (1805670166757 / 20000000000000),
              prime := 17,
              F := {
                sites := [
                  (29719, (79360794291 / 100000000000000)),
                  (128944, (169145517233 / 100000000000000)),
                  (126952, (344612422777 / 100000000000000)),
                  (130776, (16417215283 / 4000000000000)), (130932, (217850960989 / 25000000000000)),
                  (129012, (671415264023 / 100000000000000)),
                  (131052, (339530411501 / 50000000000000))],
                weights := [((40367 / 50000), [10000, 14389, 16304, 16304, 18536, 18536, 21150])] },
              O := {
                sites := [
                  (139, (3187238647559 / 100000000000000)), (295, (1143992973509 / 100000000000000)),
                  (2127, (1081013915183 / 100000000000000)), (663, (21625315451 / 25000000000000))],
                weights := [
                  ((497563 / 1000000), [10000, 12773, 16332, 16332]),
                  ((40367 / 50000), [10000, 14255, 20360, 20360])] },
              fan := (.sixCone
                (50413494605, 9081241175, 40505264220)
                (39209671271, 50033654024, 10756674705)) },
            b := (15691941415061 / 100000000000000),
            top := (31383883230123 / 100000000000000),
            terminalOrder := (39373023817 / 125000000000),
            terminal := (
              {
                k := (3382566553199 / 25000000000000), m := (58552033159 / 250000000000),
                f := (12129126332863 / 25000000000000), o := (11701189911 / 200000000000),
                order := (some (31525756819693 / 100000000000000)) },
              {
                k := (170818463 / 500000000000), m := (251886675141 / 1000000000000),
                f := (31568726715821 / 50000000000000), o := (5941358927 / 125000000000) }) })),
      (
        (.visible
          (15743198744431 / 50000000000000)
          {
            k := (4936130023171 / 50000000000000),
            m := (14543882190367 / 100000000000000),
            f := (16919215700951 / 50000000000000),
            o := (12137455131447 / 50000000000000),
            proj := (some
              {
                r := 1,
                y := (8619382662599 / 100000000000000),
                extra := (6124222399 / 100000000000000),
                fan := (.sixCone
                  (51506315737, 8106046739, 40387637524)
                  (34169834393, 55331909433, 10498256174)) }) }
          (1 / 10000000)
          .formula),
        (.visible
          (3090320943913 / 10000000000000)
          {
            k := (116668269217 / 4000000000000),
            m := (22011289966971 / 100000000000000),
            f := (48996611124017 / 100000000000000),
            o := (16655471906427 / 100000000000000),
            proj := (some
              {
                r := 1,
                y := (116668253217 / 4000000000000),
                extra := (749737699641 / 25000000000000),
                fan := (.sixCone
                  (54023516814, 10571742125, 35404741061)
                  (34441529248, 55910108549, 9648362203)) }) }
          (1 / 10000000)
          .formula)),
      (
        (.fixed
          {
            w := (3157279999 / 10000000000),
            k := (597716213549 / 50000000000000),
            m := (79 / 500),
            f := (33351883391451 / 50000000000000),
            tilt := (31 / 100),
            mid := (12128905459477 / 100000000000000),
            top := (37946164787 / 125000000000),
            last := [
              {
                k := (1697709 / 100000000), m := (47 / 200), f := (27553028891451 / 50000000000000),
                o := (99 / 1000) },
              {
                k := (2390864854197 / 100000000000000), m := (846564216123 / 4000000000000),
                f := (58116960481893 / 100000000000000), o := (1548985361703 / 25000000000000) }],
            rep := true }),
        (.fixed
          {
            w := (31529999985561 / 100000000000000),
            k := (2299 / 4000000),
            m := (158209462367 / 1000000000000),
            f := (67884524214439 / 100000000000000),
            tilt := (310130975683 / 1000000000000),
            mid := (3 / 25),
            top := (78312844139 / 250000000000),
            last := [
              {
                k := (100050601 / 100000000000000), m := (4708630466181 / 20000000000000),
                f := (28965955534821 / 50000000000000), o := (2488128273549 / 25000000000000) },
              {
                k := (23010000001 / 20000000000000), m := (1310080331681 / 6250000000000),
                f := (30818666542017 / 50000000000000), o := (7665176413 / 125000000000) }],
            rep := true }))] }

/-- Family 2 (turn), charged stop 891/20000. -/
def srCert2Fam2 : Sr2Family :=
  {
    stop := (891 / 20000),
    kind := (.turn
      ((336337 / 500000), (469499 / 1000000))
      [⟨true, .masked⟩, ⟨true, .visible⟩, ⟨true, .fixed⟩]
      { prime := 17, slope := (497563 / 1000000), powers := ((40367 / 50000), (497563 / 1000000)) }
      srCert2Fam2A0
      srCert2Fam2A1) }

/-- Family 3 (turn), anchor 0 (x = 891/20000). -/
def srCert2Fam3A0 : Sr2TurnAnchor :=
  {
    x := (891 / 20000),
    w := (1547 / 5000),
    d := (1659722760627 / 10000000000000),
    aff := {
      k := (7171385996861 / 50000000000000),
      y := (8367653213 / 2500000000000),
      t := (204770051033 / 50000000000000),
      z := (10089428870493 / 100000000000000),
      xf := (167926005613 / 10000000000000),
      vy := (44635037721 / 25000000000000),
      vt := (204769851033 / 50000000000000),
      rho := (143414689659 / 1250000000000),
      prime := 17,
      F := {
        sites := [
          (1335, (1 / 5000000)), (29719, (1 / 5000000)), (126952, (1 / 5000000)),
          (130776, (682773864317 / 100000000000000)), (130932, (1616011722863 / 100000000000000)),
          (131068, (170921177411 / 100000000000000))],
        weights := [((111 / 200), [10000, 11022, 16369, 16369, 18102, 22194])] },
      O := {
        sites := [
          (139, (1052815169313 / 100000000000000)), (295, (3757380941013 / 100000000000000)),
          (2127, (130642988163 / 20000000000000)), (663, (344630692507 / 20000000000000))],
        weights := [((298 / 625), [10000, 12522, 15696, 15696]), ((111 / 200), [10000, 12971, 16848, 16848])] },
      fan := (.capAnchor 3 0) },
    base := ((13072862294343 / 100000000000000), (15213482104051 / 100000000000000)),
    knots := [
      0, (2211153490019 / 50000000000000), (324607935931 / 2500000000000),
      (27373654855603 / 100000000000000), (307 / 1000)],
    steps := [
      (
        (.masked
          {
            w := (74868403657 / 250000000000),
            aff := {
              k := (136028839567 / 1000000000000),
              y := (114481079013 / 100000000000000),
              t := (321797401593 / 100000000000000),
              z := (46051092227 / 500000000000),
              xf := (9 / 5000000),
              vy := (9 / 5000000),
              vt := (321793635661 / 100000000000000),
              rho := (115533619117 / 1000000000000),
              prime := 17,
              F := {
                sites := [
                  (126952, (1815434901 / 1000000000000)), (130776, (4181995453 / 1000000000000)),
                  (130932, (526447797 / 62500000000)), (129012, (2530253849 / 250000000000)),
                  (131052, (2383788891 / 1000000000000))],
                weights := [((1 / 2), [10000, 10000, 10936, 10936, 11981])] },
              O := {
                sites := [
                  (4119, (22471242451 / 500000000000)), (295, (902193863 / 40000000000)),
                  (663, (459650753 / 200000000000))],
                weights := [((1 / 2), [10000, 10000, 12707])] },
              fan := (.sixCone
                (48182376045, 8686223056, 43131400899)
                (37315916815, 53009051568, 9675031618)) },
            b := (2754657642061 / 20000000000000),
            top := (27546576820611 / 100000000000000),
            terminalOrder := (28817280338013 / 100000000000000),
            terminal := (
              {
                k := (7449788402163 / 50000000000000), m := (22402476871387 / 100000000000000),
                f := (20626692027877 / 50000000000000), o := (1779361383493 / 12500000000000),
                order := (some (3635518408997 / 12500000000000)) },
              {
                k := (101323447179 / 12500000000000), m := (29016131578367 / 100000000000000),
                f := (62100412249253 / 100000000000000), o := (7743719035301 / 100000000000000) }) }),
        (.masked
          {
            w := (30875182956481 / 100000000000000),
            aff := {
              k := (13549328787747 / 100000000000000),
              y := (50688722397 / 50000000000000),
              t := (311539301459 / 100000000000000),
              z := (2395015699427 / 25000000000000),
              xf := (4800721103 / 12500000000000),
              vy := (1989733593 / 20000000000000),
              vt := (155498534039 / 50000000000000),
              rho := (2151225691391 / 20000000000000),
              prime := 17,
              F := {
                sites := [
                  (130932, (96342291013 / 12500000000000)), (129012, (74335129203 / 12500000000000)),
                  (131052, (1345184848109 / 100000000000000))],
                weights := [((1 / 2), [10787, 10787, 11655])] },
              O := {
                sites := [
                  (139, (221596975913 / 20000000000000)), (4119, (666948733503 / 20000000000000)),
                  (295, (2202332019133 / 100000000000000))],
                weights := [((1 / 2), [10000, 12740, 12740])] },
              fan := (.sixCone
                (50988954625, 5483709517, 43527335858)
                (37033936789, 53519084563, 9446978648)) },
            b := (13954298352181 / 100000000000000),
            top := (13954298552181 / 50000000000000),
            terminalOrder := (14383646323291 / 50000000000000),
            terminal := (
              {
                k := (6559347502893 / 50000000000000), m := (11271408902287 / 50000000000000),
                f := (42255784582921 / 100000000000000), o := (14697014643477 / 100000000000000),
                order := (some (3675063120977 / 12500000000000)) },
              {
                k := (101105946743 / 12500000000000), m := (362970875813 / 1250000000000),
                f := (62125403914941 / 100000000000000), o := (7770455064533 / 100000000000000) }) })),
      (
        (.masked
          {
            w := (30899197984893 / 100000000000000),
            aff := {
              k := (13566108316103 / 100000000000000),
              y := (100290756877 / 100000000000000),
              t := (79905769059 / 25000000000000),
              z := (4804561110061 / 50000000000000),
              xf := (10781959211 / 100000000000000),
              vy := (1631586223 / 100000000000000),
              vt := (78199883831 / 25000000000000),
              rho := (537979377831 / 5000000000000),
              prime := 17,
              F := {
                sites := [
                  (130932, (731042590499 / 100000000000000)),
                  (129012, (326702687707 / 50000000000000)),
                  (131052, (1304404873919 / 100000000000000))],
                weights := [((1 / 2), [10792, 10792, 11665])] },
              O := {
                sites := [
                  (139, (1053318650359 / 100000000000000)), (4119, (1693672910121 / 50000000000000)),
                  (295, (2212212322159 / 100000000000000))],
                weights := [((1 / 2), [10000, 12737, 12737])] },
              fan := (.sixCone
                (51160764612, 5375219603, 43464015785)
                (36951236338, 53590460067, 9458303596)) },
            b := (13954544490131 / 100000000000000),
            top := (27909089380261 / 100000000000000),
            terminalOrder := (288319631629 / 1000000000000),
            terminal := (
              {
                k := (1645126244223 / 12500000000000), m := (281561893153 / 1250000000000),
                f := (42872501968447 / 100000000000000), o := (14566882621809 / 100000000000000),
                order := (some (29361777288571 / 100000000000000)) },
              {
                k := (4157429493 / 500000000000), m := (72645655073 / 250000000000),
                f := (15668388662503 / 25000000000000), o := (76251681211 / 1000000000000) }) }),
        (.masked
          {
            w := (30939408347921 / 100000000000000),
            aff := {
              k := (1878415787379 / 20000000000000),
              y := (13381725559 / 6250000000000),
              t := (16396845857 / 4000000000000),
              z := (5689283966193 / 100000000000000),
              xf := (570175689 / 20000000000000),
              vy := (478313557 / 100000000000000),
              vt := (20495335211 / 5000000000000),
              rho := (1191529589419 / 12500000000000),
              prime := 17,
              F := {
                sites := [
                  (126952, (448752091663 / 100000000000000)),
                  (130776, (28196546911 / 10000000000000)),
                  (130932, (165769496213 / 100000000000000)),
                  (131068, (955580316319 / 50000000000000))],
                weights := [((1 / 2), [10000, 10000, 10664, 12138])] },
              O := {
                sites := [
                  (139, (1574248050241 / 50000000000000)), (295, (1085056092347 / 100000000000000)),
                  (2127, (155467628849 / 12500000000000)), (663, (540949927619 / 100000000000000))],
                weights := [((1 / 2), [10000, 12760, 16296, 16296])] },
              fan := (.sixCone
                (49765175753, 6425636923, 43809187324)
                (37404313270, 53336304971, 9259381759)) },
            b := (767972905439 / 5000000000000),
            top := (767972915439 / 2500000000000),
            terminalOrder := (6187870127969 / 20000000000000),
            terminal := (
              {
                k := (13343446119931 / 100000000000000), m := (238810084593 / 1000000000000),
                f := (4900892559039 / 10000000000000), o := (66704497857 / 1000000000000),
                order := (some (30939350336591 / 100000000000000)) },
              {
                k := (3 / 2000000), m := (125946929591 / 500000000000),
                f := (2008397547149 / 3125000000000), o := (1188487421 / 25000000000) }) })),
      (
        (.visible
          (154699 / 500000)
          {
            k := (47133415299 / 500000000000),
            m := (15475655681017 / 100000000000000),
            f := (9319094290949 / 25000000000000),
            o := (5457284744101 / 25000000000000),
            proj := (some
              {
                r := 1,
                y := (7954185541187 / 100000000000000),
                extra := (8331736887 / 100000000000000),
                fan := (.sixCone
                  (52733485827, 6766402847, 40500111325)
                  (34264809540, 55703597578, 10031592883)) }) }
          (1 / 10000000)
          .formula),
        (.visible
          (30867312474703 / 100000000000000)
          {
            k := (2602071335501 / 100000000000000),
            m := (21966768983659 / 100000000000000),
            f := (6170859388957 / 12500000000000),
            o := (831787013907 / 5000000000000),
            proj := (some
              {
                r := 1,
                y := (2602070935501 / 100000000000000),
                extra := (1643958843529 / 50000000000000),
                fan := (.sixCone
                  (54184655124, 10558712836, 35256632040)
                  (34483827726, 55913130946, 9603041328)) }) }
          (1 / 10000000)
          .formula)),
      (
        (.fixed
          {
            w := (3093999999 / 10000000000),
            k := (891586283599 / 100000000000000),
            m := (79 / 500),
            f := (67640412926401 / 100000000000000),
            tilt := (31 / 100),
            mid := (3031625438951 / 25000000000000),
            top := (601045467733 / 2000000000000),
            last := [
              {
                k := (2254261 / 200000000), m := (47 / 200), f := (56613282426401 / 100000000000000),
                o := (99 / 1000) },
              {
                k := (1783172567199 / 100000000000000), m := (2724080661527 / 12500000000000),
                f := (29344001921103 / 50000000000000), o := (1792309129249 / 25000000000000) }],
            rep := true }),
        (.fixed
          {
            w := (7734999977477 / 25000000000000),
            k := (2399 / 4000000),
            m := (79 / 500),
            f := (17118006072523 / 25000000000000),
            tilt := (31 / 100),
            mid := (3 / 25),
            top := (611142861783 / 2000000000000),
            last := [
              {
                k := (1 / 100000), m := (47 / 200), f := (14642756072523 / 25000000000000),
                o := (99 / 1000) },
              {
                k := (2401 / 2000000), m := (217436113539 / 1000000000000),
                f := (15282188581223 / 25000000000000), o := (18058049913 / 250000000000) }],
            rep := true }))] }

/-- Family 3 (turn), anchor 1 (x = 3783/40000). -/
def srCert2Fam3A1 : Sr2TurnAnchor :=
  {
    x := (3783 / 40000),
    w := (633 / 2000),
    d := (1888944859551 / 10000000000000),
    aff := {
      k := (12760551004481 / 100000000000000),
      y := (209689872281 / 50000000000000),
      t := (386462108299 / 100000000000000),
      z := (530871968527 / 6250000000000),
      xf := (206292407257 / 12500000000000),
      vy := (181534737081 / 100000000000000),
      vt := (386461708299 / 100000000000000),
      rho := (1417384338467 / 12500000000000),
      prime := 17,
      F := {
        sites := [
          (1335, (4601252197 / 50000000000000)), (29719, (178939279 / 625000000000)),
          (126952, (593089070031 / 100000000000000)), (130776, (6564316029 / 1000000000000)),
          (130932, (46316125747 / 6250000000000)), (131068, (189078231171 / 50000000000000))],
        weights := [((111 / 200), [10000, 11059, 16655, 16655, 18486, 22833])] },
      O := {
        sites := [
          (139, (16975186001 / 100000000000000)), (295, (346885524987 / 25000000000000)),
          (395, (2405481835107 / 100000000000000)), (2127, (561227824967 / 25000000000000)),
          (663, (855200237421 / 100000000000000))],
        weights := [
          ((298 / 625), [10000, 12457, 12457, 15535, 15535]),
          ((111 / 200), [10000, 12893, 12893, 16647, 16647])] },
      fan := (.sixCone (46066, 12065, 41868) (133558, 185826, 38344)) },
    base := ((279469561523 / 2000000000000), (2005540773027 / 12500000000000)),
    knots := [
      0, (4728581072639 / 50000000000000), (1677199215627 / 12500000000000),
      (6216388183231 / 20000000000000), (31422089196409 / 100000000000000)],
    steps := [
      (
        (.masked
          {
            w := (308287588533 / 1000000000000),
            aff := {
              k := (120115971297 / 1000000000000),
              y := (43644067 / 25000000000),
              t := (372536541707 / 100000000000000),
              z := (78368549217 / 1000000000000),
              xf := (9 / 5000000),
              vy := (9 / 5000000),
              vt := (372504854193 / 100000000000000),
              rho := (56705615781 / 500000000000),
              prime := 17,
              F := {
                sites := [
                  (29719, (46557601 / 50000000000000)), (126952, (511548343001 / 100000000000000)),
                  (130776, (450477715901 / 100000000000000)),
                  (130932, (555792876601 / 100000000000000)),
                  (129012, (399054013601 / 100000000000000)),
                  (131052, (259702710001 / 100000000000000)), (131068, (1968797067 / 500000000000))],
                weights := [((1 / 2), [10000, 13995, 13995, 15256, 15256, 16650, 18188])] },
              O := {
                sites := [
                  (4119, (2778747481803 / 100000000000000)),
                  (295, (1745047503003 / 100000000000000)), (395, (744669587503 / 100000000000000)),
                  (2127, (339074342951 / 50000000000000)), (663, (389253412951 / 50000000000000))],
                weights := [((1 / 2), [10000, 10000, 10000, 12657, 12657])] },
              fan := (.sixCone (46631, 10776, 42593) (136659, 192802, 36387)) },
            b := (153129084891 / 1000000000000),
            top := (153129086891 / 500000000000),
            terminalOrder := (308286988533 / 1000000000000),
            terminal := (
              {
                k := (77495682253 / 500000000000), m := (246862021987 / 1000000000000),
                f := (225774314639 / 500000000000), o := (16005478489 / 200000000000),
                order := (some (308152605771 / 1000000000000)) },
              {
                k := (2027318751 / 1000000000000), m := (6261346383 / 25000000000),
                f := (124846585601 / 200000000000), o := (60172756711 / 1000000000000) }) }),
        (.masked
          {
            w := (3164999999 / 10000000000),
            aff := {
              k := (2774124623729 / 25000000000000),
              y := (207377470579 / 100000000000000),
              t := (201041320387 / 100000000000000),
              z := (8017463786033 / 100000000000000),
              xf := (1 / 250000000),
              vy := (1 / 250000000),
              vt := (201040920387 / 100000000000000),
              rho := (83919058489 / 1000000000000),
              prime := 17,
              F := {
                sites := [
                  (4399, (93054917207 / 100000000000000)),
                  (131068, (1462533477007 / 50000000000000))],
                weights := [((1 / 2), [10000, 14053])] },
              O := {
                sites := [
                  (139, (2549204871343 / 50000000000000)), (4119, (619798690919 / 100000000000000)),
                  (295, (1 / 5000000))],
                weights := [((1 / 2), [10000, 12763, 12763])] },
              fan := (.sixCone (53384, 652, 45964) (151656, 220456, 38296)) },
            b := (7725239379789 / 50000000000000),
            top := (30900957919157 / 100000000000000),
            terminalOrder := (1582499999 / 5000000000),
            terminal := (
              {
                k := (1142603679713 / 10000000000000), m := (250910199937 / 1000000000000),
                f := (47640143217659 / 100000000000000), o := (4385491819 / 50000000000),
                order := (some (31634835547211 / 100000000000000)) },
              {
                k := (749041860843 / 100000000000000), m := (3145348307493 / 12500000000000),
                f := (59529085341389 / 100000000000000), o := (942984002221 / 12500000000000) }) })),
      (
        (.masked
          {
            w := (3164999999 / 10000000000),
            aff := {
              k := (2774124623729 / 25000000000000),
              y := (237265177483 / 100000000000000),
              t := (24953356507 / 12500000000000),
              z := (7980794367101 / 100000000000000),
              xf := (1 / 250000000),
              vy := (1 / 250000000),
              vt := (24953306507 / 12500000000000),
              rho := (1044895024449 / 12500000000000),
              prime := 17,
              F := {
                sites := [(4399, (1381847403 / 1250000000000)), (131068, (723933729219 / 25000000000000))],
                weights := [((1 / 2), [10000, 14053])] },
              O := {
                sites := [
                  (139, (128695573657 / 2500000000000)), (4119, (1 / 5000000)),
                  (295, (278348434857 / 50000000000000))],
                weights := [((1 / 2), [10000, 12761, 12761])] },
              fan := (.sixCone (53493, 591, 45916) (151554, 220618, 38387)) },
            b := (15446386066593 / 100000000000000),
            top := (15446386266593 / 50000000000000),
            terminalOrder := (1582499999 / 5000000000),
            terminal := (
              {
                k := (114636549961 / 1000000000000), m := (125309541701 / 500000000000),
                f := (48054670787271 / 100000000000000), o := (17431750617 / 200000000000),
                order := (some (316432971247 / 1000000000000)) },
              {
                k := (378613623407 / 50000000000000), m := (25301668495707 / 100000000000000),
                f := (60102224854251 / 100000000000000), o := (3684023067753 / 50000000000000) }) }),
        (.masked
          {
            w := (15824678558659 / 50000000000000),
            aff := {
              k := (913613764391 / 10000000000000),
              y := (224922257 / 1000000000000),
              t := (442505377911 / 100000000000000),
              z := (7913496305443 / 100000000000000),
              xf := (9 / 5000000),
              vy := (9 / 5000000),
              vt := (442503654821 / 100000000000000),
              rho := (99052836121 / 1000000000000),
              prime := 17,
              F := {
                sites := [(4399, (2316077191 / 100000000000000)), (131068, (89531060047 / 10000000000000))],
                weights := [((1 / 2), [10000, 14053])] },
              O := {
                sites := [
                  (139, (709281218547 / 25000000000000)), (295, (1024417232413 / 100000000000000)),
                  (2127, (549669359707 / 50000000000000)), (663, (597751683223 / 50000000000000))],
                weights := [((1 / 2), [10000, 12723, 16203, 16203])] },
              fan := (.sixCone (52493, 1510, 45998) (150209, 217546, 38844)) },
            b := (15749142834587 / 100000000000000),
            top := (15749143034587 / 50000000000000),
            terminalOrder := (1265969141997 / 4000000000000),
            terminal := (
              {
                k := (11042657581433 / 100000000000000), m := (29504633001 / 125000000000),
                f := (12747566038203 / 25000000000000), o := (15488369831 / 250000000000) },
              {
                k := (3 / 2000000), m := (244958289623 / 1000000000000),
                f := (12858096837669 / 20000000000000), o := (39376354783 / 1000000000000) }) })),
      (
        (.visible
          (158249 / 500000)
          {
            k := (11427065529 / 125000000000),
            m := (2184693162531 / 12500000000000),
            f := (46239749633277 / 100000000000000),
            o := (12440797143523 / 100000000000000),
            proj := (some
              {
                r := 1, y := (39125883069 / 781250000000), extra := (317903483 / 25000000000000),
                fan := (.sixCone (58116, 1762, 40122) (142211, 241249, 32654)) }) }
          (1 / 10000000)
          .formula),
        (.visible
          (3164999999 / 10000000000)
          {
            k := (426044305383 / 100000000000000),
            m := (2065285251941 / 10000000000000),
            f := (28859820629703 / 50000000000000),
            o := (967631364521 / 10000000000000),
            proj := (some
              {
                r := 1, y := (53255488173 / 12500000000000), extra := (166344073267 / 5000000000000),
                fan := (.sixCone (59977, 4772, 35250) (132470, 224494, 27898)) }) }
          (1 / 10000000)
          .formula)),
      (
        (.fixed
          {
            w := (3164999999 / 10000000000),
            k := (142014768461 / 100000000000000),
            m := (79 / 500),
            f := (67679984441539 / 100000000000000),
            tilt := (31 / 100),
            mid := (1618862927943 / 12500000000000),
            top := (314961158329 / 1000000000000),
            last := [
              {
                k := (14181 / 200000000), m := (47 / 200), f := (57772893941539 / 100000000000000),
                o := (99 / 1000) },
              {
                k := (142014768461 / 50000000000000), m := (1410020915437 / 6250000000000),
                f := (63674689602981 / 100000000000000), o := (744253060327 / 20000000000000) }],
            rep := true }),
        (.fixed
          {
            w := (31649999941933 / 100000000000000),
            k := (45321174199 / 100000000000000),
            m := (79 / 500),
            f := (16944169520967 / 25000000000000),
            tilt := (31 / 100),
            mid := (3 / 25),
            top := (315531719777 / 1000000000000),
            last := [
              {
                k := (1 / 100000), m := (47 / 200), f := (14468919520967 / 25000000000000),
                o := (99 / 1000) },
              {
                k := (1206136651 / 1000000000000), m := (231996023507 / 1000000000000),
                f := (7876391502021 / 12500000000000), o := (23224662013 / 500000000000) }],
            rep := true }))] }

/-- Family 3 (turn), charged stop 3783/40000. -/
def srCert2Fam3 : Sr2Family :=
  {
    stop := (3783 / 40000),
    kind := (.turn
      ((111 / 200), (298 / 625))
      [⟨false, .masked⟩, ⟨true, .masked⟩, ⟨true, .visible⟩, ⟨true, .fixed⟩]
      { prime := 17, slope := (1 / 2), powers := ((1 / 2), (1 / 2)) }
      srCert2Fam3A0
      srCert2Fam3A1) }

/-- Family 4 (turn), anchor 0 (x = 3783/40000). -/
def srCert2Fam4A0 : Sr2TurnAnchor :=
  {
    x := (3783 / 40000),
    w := (2447 / 8000),
    d := (1888324928119 / 10000000000000),
    aff := {
      k := (2340850063761 / 20000000000000),
      y := (61062653337 / 10000000000000),
      t := (4935549883 / 20000000000000),
      z := (232361537029 / 12500000000000),
      xf := (1941307483629 / 25000000000000),
      vy := (175150801561 / 50000000000000),
      vt := (4935469883 / 20000000000000),
      rho := (374730008361 / 20000000000000),
      prime := 17,
      F := {
        sites := [
          (8783, (17657670117 / 100000000000000)), (8863, (6800803717 / 10000000000000)),
          (126952, (252389909619 / 20000000000000)), (130776, (91297092279 / 10000000000000)),
          (130932, (14582564731 / 2000000000000)), (131068, (68913984149 / 25000000000000))],
        weights := [((24999999 / 50000000), [10000, 11072, 16654, 16654, 18449, 22647])] },
      O := {
        sites := [
          (139, (1555422853059 / 50000000000000)), (295, (225351964153 / 12500000000000)),
          (2127, (239676173121 / 20000000000000)), (663, (2949395027 / 25000000000000))],
        weights := [
          ((919 / 10000), [10000, 10539, 11107, 11107]),
          ((24999999 / 50000000), [10000, 12780, 16338, 16338])] },
      fan := (.sixCone (48923982807, 10241811357, 40834205836) (35019485338, 54513818816, 10466695847)) },
    base := ((3053698472253 / 20000000000000), (9434246167811 / 50000000000000)),
    knots := [0, (4679680381367 / 50000000000000), (610739686021 / 2000000000000)],
    steps := [
      (
        (.masked
          {
            w := (3058749999 / 10000000000),
            aff := {
              k := (5859503627189 / 50000000000000),
              y := (104036764563 / 50000000000000),
              t := (6467994987 / 2000000000000),
              z := (3733267979799 / 50000000000000),
              xf := (1 / 250000000),
              vy := (1 / 250000000),
              vt := (6467986987 / 2000000000000),
              rho := (11075016627027 / 100000000000000),
              prime := 17,
              F := {
                sites := [
                  (29719, (16202619087 / 100000000000000)),
                  (126952, (572896772699 / 100000000000000)),
                  (130776, (268453407531 / 50000000000000)),
                  (130932, (353991465219 / 50000000000000)),
                  (131052, (336275819339 / 100000000000000)),
                  (131068, (257767642411 / 50000000000000))],
                weights := [((1 / 2), [10000, 13981, 13981, 15234, 16616, 18138])] },
              O := {
                sites := [
                  (4119, (3810091825327 / 100000000000000)),
                  (295, (2081588773797 / 100000000000000)), (395, (342454985763 / 100000000000000)),
                  (2127, (239827856809 / 100000000000000)), (663, (19818339979 / 10000000000000))],
                weights := [((1 / 2), [10000, 10000, 10000, 12680, 12680])] },
              fan := (.sixCone
                (46887833207, 10196517268, 42915649525)
                (37542830219, 52764942870, 9692226911)) },
            b := (7630006234097 / 50000000000000),
            top := (30520025336387 / 100000000000000),
            terminalOrder := (1529374999 / 5000000000),
            terminal := (
              {
                k := (3065448603611 / 20000000000000), m := (25342134738923 / 100000000000000),
                f := (23321328224417 / 50000000000000), o := (1728683953803 / 25000000000000),
                order := (some (30587363917899 / 100000000000000)) },
              {
                k := (67474443613 / 100000000000000), m := (2522221586653 / 10000000000000),
                f := (7938208118749 / 12500000000000), o := (1062271965279 / 20000000000000) }) }),
        (.masked
          {
            w := (30578067873963 / 100000000000000),
            aff := {
              k := (5309034571301 / 50000000000000),
              y := (4096789373 / 1000000000000),
              t := (769799223 / 250000000000),
              z := (50648234679 / 1000000000000),
              xf := (9 / 5000000),
              vy := (9 / 5000000),
              vt := (137780793 / 100000000000),
              rho := (453284197 / 5000000000),
              prime := 17,
              F := {
                sites := [
                  (4399, (473121051 / 500000000000)), (130776, (7203096269 / 1000000000000)),
                  (130932, (5675620583 / 400000000000)), (131068, (6852326929 / 400000000000))],
                weights := [((1 / 2), [10000, 14630, 15785, 18391])] },
              O := {
                sites := [(139, (6032312603 / 200000000000)), (295, (2853178473 / 500000000000))],
                weights := [((1 / 2), [10000, 12925])] },
              fan := .absent },
            b := (3044893472537 / 20000000000000),
            top := (3044893512537 / 10000000000000),
            terminalOrder := (15282785510847 / 50000000000000),
            terminal := (
              {
                k := (10659900341439 / 100000000000000), m := (60832231427 / 250000000000),
                f := (50785536105767 / 100000000000000), o := (74609917311 / 1000000000000) },
              {
                k := (116621980029 / 100000000000000), m := (255908387499 / 1000000000000),
                f := (63438842244377 / 100000000000000), o := (53509639539 / 1000000000000) }) })),
      (
        (.last
          (30585276200819 / 100000000000000)
          {
            k := (5318163483027 / 50000000000000), m := (26406704744951 / 100000000000000),
            f := (52489452367003 / 100000000000000), o := (46087549329 / 800000000000) }),
        (.last
          (3058749999 / 10000000000)
          {
            k := (1010313779 / 2000000000000), m := (25337792378597 / 100000000000000),
            f := (24850575163 / 39062500000), o := (521651110377 / 10000000000000) }))] }

/-- Family 4 (turn), anchor 1 (x = 102723/500000). -/
def srCert2Fam4A1 : Sr2TurnAnchor :=
  {
    x := (102723 / 500000),
    w := (29797 / 100000),
    d := (598731455273 / 2500000000000),
    aff := {
      k := (730967673633 / 12500000000000),
      y := (9479878461 / 2500000000000),
      t := (315098287147 / 100000000000000),
      z := (485725228971 / 100000000000000),
      xf := (1009383414589 / 20000000000000),
      vy := (1 / 250000000),
      vt := (315097887147 / 100000000000000),
      rho := (2377610850013 / 100000000000000),
      prime := 17,
      F := {
        sites := [
          (1335, (29342431757 / 50000000000000)), (8863, (313086646789 / 100000000000000)),
          (126952, (2252838311401 / 100000000000000)), (130776, (280267910703 / 25000000000000)),
          (130932, (42368405483 / 12500000000000))],
        weights := [((24999999 / 50000000), [10000, 11152, 17394, 17394, 19485])] },
      O := {
        sites := [
          (139, (622533688697 / 25000000000000)), (295, (440171670141 / 50000000000000)),
          (2127, (493012541293 / 50000000000000)), (663, (16946301391 / 5000000000000))],
        weights := [
          ((919 / 10000), [10000, 10536, 11102, 11102]),
          ((24999999 / 50000000), [10000, 12761, 16300, 16300])] },
      fan := (.capAnchor 4 1) },
    base := ((744924999547 / 5000000000000), (4656550171 / 20000000000)),
    knots := [0, (102723 / 500000), (2979699959 / 10000000000)],
    steps := [
      (
        (.masked
          {
            w := (7447118365707 / 25000000000000),
            aff := {
              k := (3251429714231 / 50000000000000),
              y := (2554921403 / 1000000000000),
              t := (108545279917 / 25000000000000),
              z := (477038220559 / 25000000000000),
              xf := (9 / 5000000),
              vy := (9 / 5000000),
              vt := (8683614389 / 2000000000000),
              rho := (3218614871 / 31250000000),
              prime := 17,
              F := {
                sites := [
                  (1335, (3058637271 / 25000000000000)), (29719, (12433997337 / 50000000000000)),
                  (126952, (705781517841 / 100000000000000)),
                  (130776, (310531546573 / 50000000000000)),
                  (130932, (703451774697 / 100000000000000)),
                  (131068, (147031440797 / 20000000000000))],
                weights := [((1 / 2), [10000, 10885, 15357, 15357, 16760, 19999])] },
              O := {
                sites := [
                  (139, (16834785217 / 3125000000000)), (295, (354819790687 / 100000000000000)),
                  (395, (350647687883 / 50000000000000)), (2127, (72887550749 / 6250000000000)),
                  (663, (1588028270707 / 50000000000000))],
                weights := [((1 / 2), [10000, 12527, 12527, 15715, 15715])] },
              fan := (.sixCone
                (44072266775, 13644333970, 42283399255)
                (37244575908, 52189389750, 10566034342)) },
            b := (14894209590323 / 100000000000000),
            top := (5957683916129 / 20000000000000),
            terminalOrder := (29788473451929 / 100000000000000),
            terminal := (
              {
                k := (7447104996633 / 50000000000000), m := (238810084593 / 1000000000000),
                f := (9623783887237 / 20000000000000), o := (66704497857 / 1000000000000),
                order := (some (29788419984849 / 100000000000000)) },
              {
                k := (53669043 / 100000000000000), m := (125946929591 / 500000000000),
                f := (16232380598757 / 25000000000000), o := (1188487421 / 25000000000) }) }),
        (.masked
          {
            w := (2979699999 / 10000000000),
            aff := {
              k := (925239999 / 20000000000),
              y := (622430243479 / 50000000000000),
              t := (186447676833 / 100000000000000),
              z := (3194889983089 / 100000000000000),
              xf := (402693 / 100000000000000),
              vy := (1244860086739 / 100000000000000),
              vt := (186447271563 / 100000000000000),
              rho := (4180193257607 / 100000000000000),
              prime := 17,
              F := {
                sites := [(4399, (1 / 5000000)), (131068, (29129 / 40000000000))],
                weights := [((1 / 2), [10000, 14641])] },
              O := {
                sites := [(139, (228276823 / 250000000000)), (2127, (50420276563 / 1000000000000))],
                weights := [((1 / 2), [10000, 15493])] },
              fan := .absent },
            b := (13913197595381 / 100000000000000),
            top := (27826395590763 / 100000000000000),
            terminalOrder := (297916373741 / 1000000000000),
            terminal := (
              {
                k := (224391864031 / 4000000000000), m := (238810084593 / 1000000000000),
                f := (573964561533 / 1000000000000), o := (66704497857 / 1000000000000),
                order := (some (14897648330113 / 50000000000000)) },
              {
                k := (1 / 10000), m := (125946929591 / 500000000000),
                f := (649164121419 / 1000000000000), o := (1188487421 / 25000000000) }) })),
      (
        (.last
          (2979699999 / 10000000000)
          {
            k := (925239999 / 20000000000), m := (11 / 40), f := (10509759843 / 20000000000),
            o := (1 / 8) }),
        (.last
          (2979699999 / 10000000000)
          { k := (1 / 250000000), m := (11 / 40), f := (5717499881 / 10000000000), o := (1 / 8) }))] }

/-- Family 4 (turn), charged stop 204899697/1000000000. -/
def srCert2Fam4 : Sr2Family :=
  {
    stop := (204899697 / 1000000000),
    kind := (.turn
      ((24999999 / 50000000), (919 / 10000))
      [⟨false, .masked⟩, ⟨true, .last⟩]
      { prime := 17, slope := (1 / 2), powers := ((1 / 2), (1 / 2)) }
      srCert2Fam4A0
      srCert2Fam4A1) }

/-- Family 5 (grouped), anchor 0 (x = 102439/500000). -/
def srCert2Fam5A0 : Sr2HighAnchor :=
  {
    x := (102439 / 500000),
    w := (16041 / 50000),
    d := (2392281765401 / 10000000000000),
    k := (175181246601 / 5000000000000),
    m := (315481737839 / 2000000000000),
    f := (4619757355721 / 10000000000000),
    h := (45951091309 / 2000000000000),
    S := (1691308811607 / 10000000000000),
    sec := (some
      {
        oi := (208296948611 / 10000000000000), of := (5001847987 / 312500000000),
        yi := (1699489889 / 625000000000), yf := (7607840001 / 5000000000000),
        fan := (.sixCone (54122859770, 2152223418, 43724916812) (36126929110, 61826580215, 2046490675)) }),
    inside := (some
      {
        ell := (1 / 10000000),
        bound := (484624766243 / 5000000000000),
        terminal := .formula,
        vertices := [
          {
            word := {
              k := (401049421767 / 10000000000000), m := (1325610715621 / 5000000000000),
              f := (5548058507899 / 10000000000000), o := (261008686623 / 5000000000000) },
            g := 0,
            t := (4011857640011 / 10000000000000) },
          {
            word := {
              k := (123726012599 / 2000000000000),
              m := (469467502187 / 2500000000000),
              f := (4171949026187 / 10000000000000),
              o := (1680546213729 / 10000000000000),
              proj := (some
                {
                  r := 1,
                  y := (123726004599 / 2000000000000),
                  extra := (1 / 250000000),
                  fan := (.sixCone
                    (55624837008, 6776720809, 37598442183)
                    (33309539888, 56678701888, 10011758223)) }) },
            g := (5797616463 / 80000000000),
            t := (497488472653 / 2500000000000) },
          {
            word := {
              k := (307757647801 / 5000000000000),
              m := (1853722245427 / 10000000000000),
              f := (4187304980469 / 10000000000000),
              o := (1668305026841 / 10000000000000),
              proj := (some
                {
                  r := 1,
                  y := (307757627801 / 5000000000000),
                  extra := (1 / 250000000),
                  fan := (.sixCone
                    (55729323363, 6500259779, 37770416857)
                    (33333313210, 56705699664, 9960987127)) }) },
            g := (370177259003 / 5000000000000),
            t := (205219994613 / 1250000000000) },
          {
            word := {
              k := (299289110869 / 5000000000000),
              m := (1702920586323 / 10000000000000),
              f := (10705822133 / 25000000000),
              o := (795109113987 / 5000000000000),
              proj := (some
                {
                  r := 1,
                  y := (74380717151 / 1250000000000),
                  extra := (1 / 250000000),
                  fan := (.sixCone
                    (56433488910, 4720597076, 38845914013)
                    (33478908964, 56878190400, 9642900635)) }) },
            g := (52719915539 / 625000000000),
            t := (538880954459 / 5000000000000) },
          {
            word := {
              k := (23469852197 / 400000000000),
              m := (377450936171 / 2500000000000),
              f := (2165413695297 / 5000000000000),
              o := (48548487731 / 312500000000),
              proj := (some
                {
                  r := 1,
                  y := (23469850597 / 400000000000),
                  extra := (1 / 250000000),
                  fan := (.sixCone
                    (57006025225, 2875003063, 40118971712)
                    (33644105045, 56934430983, 9421463973)) }) },
            g := (119162617061 / 1250000000000),
            t := (197952160593 / 2500000000000) },
          {
            word := {
              k := (586577713171 / 10000000000000),
              m := (150624430013 / 1000000000000),
              f := (2165853286139 / 5000000000000),
              o := (776420508731 / 5000000000000),
              proj := (some
                {
                  r := 1,
                  y := (586577673171 / 10000000000000),
                  extra := (1 / 250000000),
                  fan := (.sixCone
                    (57017535311, 2840213627, 40142251062)
                    (33647092234, 56935457488, 9417450277)) }) },
            g := (238857533671 / 2500000000000),
            t := (383267195853 / 5000000000000) },
          {
            word := {
              k := (586250044699 / 10000000000000),
              m := (1506530064327 / 10000000000000),
              f := (4340315975123 / 10000000000000),
              o := (154455928309 / 1000000000000),
              proj := (some
                {
                  r := 1,
                  y := (292036384359 / 5000000000000),
                  extra := (1 / 250000000),
                  fan := (.sixCone
                    (57073274097, 2772762193, 40153963710)
                    (33648972008, 56956373421, 9394654571)) }) },
            g := (191940961761 / 2000000000000),
            t := (10416555233 / 625000000000) },
          {
            word := {
              k := (578623810113 / 10000000000000), m := (2275677027689 / 10000000000000),
              f := (5361681038443 / 10000000000000), o := (106164090871 / 2000000000000) },
            g := (1197558210157 / 10000000000000),
            t := 0 }],
        rep := true }),
    outside := {
      ell := (1 / 10000000),
      bound := (838003869703 / 10000000000000),
      terminal := .formula,
      vertices := [
        {
          word := {
            k := (116778351613 / 5000000000000), m := (503327904117 / 2000000000000),
            f := (482806971711 / 1250000000000), o := (683804014391 / 10000000000000) },
          g := 0,
          t := (112705340109 / 312500000000) },
        {
          word := {
            k := (121910333909 / 2500000000000),
            m := (100877547213 / 625000000000),
            f := (2300326586001 / 10000000000000),
            o := (497962142417 / 2500000000000),
            proj := (some
              {
                r := 1,
                y := (121910323909 / 2500000000000),
                extra := (216204737027 / 10000000000000),
                fan := (.sixCone
                  (55178298870, 5099708487, 39721992643)
                  (33970139577, 55908919482, 10120940941)) }) },
          g := (445955131459 / 5000000000000),
          t := (1806433462031 / 10000000000000) },
        {
          word := {
            k := (483941173119 / 10000000000000),
            m := (810041653393 / 5000000000000),
            f := (73908369121 / 312500000000),
            o := (1930807506313 / 10000000000000),
            proj := (some
              {
                r := 1,
                y := (483941133119 / 10000000000000),
                extra := (203377451429 / 10000000000000),
                fan := (.sixCone
                  (55561601936, 4680256928, 39758141137)
                  (33944885034, 56037907133, 10017207833)) }) },
          g := (456196755617 / 5000000000000),
          t := (334131288873 / 2000000000000) },
        {
          word := {
            k := (96424971367 / 2000000000000),
            m := (1639362427067 / 10000000000000),
            f := (75327060701 / 312500000000),
            o := (943612846019 / 5000000000000),
            proj := (some
              {
                r := 1,
                y := (96424963367 / 2000000000000),
                extra := (48222973199 / 2500000000000),
                fan := (.sixCone
                  (55843431543, 4462418653, 39694149804)
                  (33899252849, 56141726645, 9959020505)) }) },
          g := (115408172891 / 1250000000000),
          t := (996976621187 / 10000000000000) },
        {
          word := {
            k := (465955613341 / 10000000000000),
            m := (1710276498579 / 10000000000000),
            f := (2866830675493 / 10000000000000),
            o := (144703020247 / 1000000000000),
            proj := (some
              {
                r := 1,
                y := (465955573341 / 10000000000000),
                extra := (81659405223 / 10000000000000),
                fan := (.sixCone
                  (58990616306, 1160881799, 39848501895)
                  (33474487324, 57347092306, 9178420370)) }) },
          g := (1085448158027 / 10000000000000),
          t := (373576425883 / 10000000000000) },
        {
          word := {
            k := (465689891487 / 10000000000000),
            m := (214192407989 / 1250000000000),
            f := (288480759951 / 1000000000000),
            o := (1429319000307 / 10000000000000),
            proj := (some
              {
                r := 1,
                y := (465689851487 / 10000000000000),
                extra := (76531586361 / 10000000000000),
                fan := (.sixCone
                  (59130028519, 1015195075, 39854776406)
                  (33449192468, 57405545645, 9145261887)) }) },
          g := (1092561076193 / 10000000000000),
          t := (167612697473 / 5000000000000) },
        {
          word := {
            k := (465566844367 / 10000000000000),
            m := (1712668677967 / 10000000000000),
            f := (1446085889897 / 5000000000000),
            o := (1422077867143 / 10000000000000),
            proj := (some
              {
                r := 1,
                y := (465566804367 / 10000000000000),
                extra := (14895797233 / 2000000000000),
                fan := (.sixCone
                  (59188479567, 939822092, 39871698341)
                  (33442001684, 57428380173, 9129618143)) }) },
          g := (2141077451 / 19531250000),
          t := (31080162289 / 10000000000000) },
        {
          word := {
            k := (464849039157 / 10000000000000), m := (1119470073987 / 5000000000000),
            f := (3523831116593 / 10000000000000), o := (395568167777 / 5000000000000) },
          g := (165898063259 / 1250000000000),
          t := 0 }],
      rep := true } }

/-- Family 5 (grouped), anchor 1 (x = 285937/1000000). -/
def srCert2Fam5A1 : Sr2HighAnchor :=
  {
    x := (285937 / 1000000),
    w := (16041 / 50000),
    d := (117784010261 / 400000000000),
    k := (115922976331 / 10000000000000),
    m := (1549391276763 / 10000000000000),
    f := (1209922940857 / 2500000000000),
    h := (61993287937 / 10000000000000),
    S := (206689484999 / 1250000000000),
    sec := (some
      {
        oi := (139263678873 / 10000000000000), of := (106178588181 / 5000000000000),
        yi := (15641712251 / 5000000000000), yf := (34559202037 / 10000000000000),
        fan := (.sixCone (53524467225, 4801452080, 41674080695) (36411335967, 61215046061, 2373617971)) }),
    inside := (some
      {
        ell := (1 / 10000000),
        bound := (89294124939 / 2500000000000),
        terminal := .formula,
        vertices := [
          {
            word := {
              k := (545606577 / 1000000000000), m := (521077273711 / 2000000000000),
              f := (3102589481719 / 5000000000000), o := (247464895287 / 5000000000000) },
            g := 0,
            t := (3690945569927 / 10000000000000) },
          {
            word := {
              k := (119805360841 / 5000000000000),
              m := (2072100905087 / 10000000000000),
              f := (620948121261 / 1250000000000),
              o := (1498369128013 / 10000000000000),
              proj := (some
                {
                  r := 1,
                  y := (119805340841 / 5000000000000),
                  extra := (149303446587 / 5000000000000),
                  fan := (.sixCone
                    (55534388573, 9412172893, 35053438534)
                    (34211755450, 56403871589, 9384372961)) }) },
            g := (723130309541 / 10000000000000),
            t := (549784205843 / 2000000000000) },
          {
            word := {
              k := (237672131897 / 10000000000000),
              m := (129444827963 / 625000000000),
              f := (1246015800057 / 2500000000000),
              o := (1483829487657 / 10000000000000),
              proj := (some
                {
                  r := 1,
                  y := (237672091897 / 10000000000000),
                  extra := (37066480021 / 1250000000000),
                  fan := (.sixCone
                    (55648634801, 9278470577, 35072894622)
                    (34206642839, 56451441205, 9341915956)) }) },
            g := (365091246943 / 5000000000000),
            t := (525011978633 / 2000000000000) },
          {
            word := {
              k := (22845892809 / 1000000000000),
              m := (520273811507 / 2500000000000),
              f := (5077905138573 / 10000000000000),
              o := (1399200753119 / 10000000000000),
              proj := (some
                {
                  r := 1,
                  y := (22845888809 / 1000000000000),
                  extra := (281789735453 / 10000000000000),
                  fan := (.sixCone
                    (56318635381, 8618990902, 35062373716)
                    (34141354616, 56746564889, 9112080495)) }) },
            g := (765279612359 / 10000000000000),
            t := (3453509391 / 15625000000) },
          {
            word := {
              k := (40884877209 / 2000000000000),
              m := (2052861401323 / 10000000000000),
              f := (16554132989 / 31250000000),
              o := (1203817877257 / 10000000000000),
              proj := (some
                {
                  r := 1,
                  y := (40884869209 / 2000000000000),
                  extra := (62310572763 / 2500000000000),
                  fan := (.sixCone
                    (58024716429, 6490299442, 35484984129)
                    (34018024158, 57512892852, 8469082989)) }) },
            g := (874021091513 / 10000000000000),
            t := (1888298031843 / 10000000000000) },
          {
            word := {
              k := (203977367789 / 10000000000000),
              m := (2051995875977 / 10000000000000),
              f := (2650804351819 / 5000000000000),
              o := (239995749671 / 2000000000000),
              proj := (some
                {
                  r := 1,
                  y := (203977327789 / 10000000000000),
                  extra := (248548425333 / 10000000000000),
                  fan := (.sixCone
                    (58060478330, 6443071657, 35496450013)
                    (34015106318, 57529378926, 8455514757)) }) },
            g := (438194199629 / 5000000000000),
            t := (1859689023531 / 10000000000000) },
          {
            word := {
              k := (202791253541 / 10000000000000),
              m := (1031496349593 / 5000000000000),
              f := (5324888401669 / 10000000000000),
              o := (294471291143 / 2500000000000),
              proj := (some
                {
                  r := 1,
                  y := (202791213541 / 10000000000000),
                  extra := (3036569117 / 125000000000),
                  fan := (.sixCone
                    (58248669447, 6322405174, 35428925380)
                    (33971088987, 57631287182, 8397623831)) }) },
            g := (6896612687 / 78125000000),
            t := (943770877877 / 10000000000000) },
          {
            word := {
              k := (45002726749 / 2500000000000), m := (1164014350259 / 5000000000000),
              f := (1193019280249 / 2000000000000), o := (280228755771 / 5000000000000) },
            g := (17461429131 / 156250000000),
            t := 0 }],
        rep := true }),
    outside := {
      ell := (1 / 10000000),
      bound := (154283177643 / 5000000000000),
      terminal := .formula,
      vertices := [
        {
          word := {
            k := (30428263 / 2000000000000), m := (640711010599 / 2500000000000),
            f := (854815764273 / 2000000000000), o := (77781797711 / 1000000000000) },
          g := 0,
          t := (3608476131931 / 10000000000000) },
        {
          word := {
            k := (38494585573 / 2000000000000),
            m := (177642888753 / 1000000000000),
            f := (3033499925707 / 10000000000000),
            o := (913038043109 / 5000000000000),
            proj := (some
              {
                r := 1,
                y := (38494577573 / 2000000000000),
                extra := (5408395789 / 125000000000),
                fan := (.sixCone
                  (54751800206, 7999634689, 37248565105)
                  (34478497385, 55641427260, 9880075354)) }) },
          g := (883065775499 / 10000000000000),
          t := (6805697167 / 25000000000) },
        {
          word := {
            k := (189622777543 / 10000000000000),
            m := (356667773189 / 2000000000000),
            f := (23993096709 / 78125000000),
            o := (223913722937 / 1250000000000),
            proj := (some
              {
                r := 1,
                y := (189622737543 / 10000000000000),
                extra := (213235286177 / 5000000000000),
                fan := (.sixCone
                  (54989680483, 7778150476, 37232169041)
                  (34468559927, 55724967530, 9806472543)) }) },
          g := (446767748801 / 5000000000000),
          t := (326197977539 / 1250000000000) },
        {
          word := {
            k := (92798883127 / 5000000000000),
            m := (1791402214283 / 10000000000000),
            f := (312371430981 / 1000000000000),
            o := (871368431863 / 5000000000000),
            proj := (some
              {
                r := 1,
                y := (92798863127 / 5000000000000),
                extra := (417780647487 / 10000000000000),
                fan := (.sixCone
                  (55328074361, 7450684265, 37221241374)
                  (34455160779, 55845487560, 9699351661)) }) },
          g := (908959456231 / 10000000000000),
          t := (428452121293 / 2500000000000) },
        {
          word := {
            k := (18664380567 / 1250000000000),
            m := (452914257673 / 2500000000000),
            f := (1837060071257 / 5000000000000),
            o := (1228613752739 / 10000000000000),
            proj := (some
              {
                r := 1,
                y := (18664375567 / 1250000000000),
                extra := (62257827909 / 2000000000000),
                fan := (.sixCone
                  (59459125136, 2859628469, 37681246395)
                  (34188073612, 57491565941, 8320360448)) }) },
          g := (560333801169 / 5000000000000),
          t := (55623207249 / 625000000000) },
        {
          word := {
            k := (148470244707 / 10000000000000),
            m := (1814363256493 / 10000000000000),
            f := (3696821300041 / 10000000000000),
            o := (1206757395041 / 10000000000000),
            proj := (some
              {
                r := 1,
                y := (148470204707 / 10000000000000),
                extra := (305583370891 / 10000000000000),
                fan := (.sixCone
                  (59657986134, 2650036267, 37691977598)
                  (34160498802, 57582833267, 8256667931)) }) },
          g := (565080020591 / 5000000000000),
          t := (832585213969 / 10000000000000) },
        {
          word := {
            k := (147942308703 / 10000000000000),
            m := (1815855892761 / 10000000000000),
            f := (3711586994911 / 10000000000000),
            o := (74532477261 / 625000000000),
            proj := (some
              {
                r := 1,
                y := (147942268703 / 10000000000000),
                extra := (150913544959 / 5000000000000),
                fan := (.sixCone
                  (59788898787, 2509688372, 37701412841)
                  (34142298438, 57643203168, 8214498394)) }) },
          g := (1136500965761 / 10000000000000),
          t := (29849615047 / 1000000000000) },
        {
          word := {
            k := (143885784171 / 10000000000000), m := (2259855869169 / 10000000000000),
            f := (4292625924271 / 10000000000000), o := (615537231349 / 10000000000000) },
          g := (636199843797 / 5000000000000),
          t := 0 }],
      rep := true } }

/-- Family 5 (grouped), charged stop 285937/1000000. -/
def srCert2Fam5 : Sr2Family :=
  { stop := (285937 / 1000000), kind := (.grouped srCert2Fam5A0 srCert2Fam5A1) }

/-- Family 6 (individual), anchor 0 (x = 285937/1000000). -/
def srCert2Fam6A0 : Sr2HighAnchor :=
  {
    x := (285937 / 1000000),
    w := (16041 / 50000),
    d := (92018821987 / 312500000000),
    k := (88772941399 / 10000000000000),
    m := (267425147259 / 2500000000000),
    f := (3246822276099 / 5000000000000),
    h := 0,
    S := 0,
    sec := (some
      {
        oi := 0, of := (59767575629 / 2500000000000), yi := 0, yf := (4531924001 / 2000000000000),
        fan := (.sixCone (52952974451, 1620628604, 45426396945) (37164900050, 61443535386, 1391564564)) }),
    outside := {
      ell := (1 / 10000000),
      bound := (14485734839 / 500000000000),
      terminal := .formula,
      vertices := [
        {
          word := {
            k := (2793 / 250000000000), m := (2609104731711 / 10000000000000),
            f := (24945985587 / 40000000000), o := (124054586561 / 2500000000000) },
          g := 0,
          t := (936164669111 / 2500000000000) },
        {
          word := {
            k := (200140347367 / 10000000000000),
            m := (256648171877 / 1250000000000),
            f := (134402790597 / 250000000000),
            o := (1156462883467 / 10000000000000),
            proj := (some
              {
                r := 1,
                y := (200140307367 / 10000000000000),
                extra := (119632861177 / 5000000000000),
                fan := (.sixCone
                  (58438236839, 6025654125, 35536109037)
                  (33967873292, 57720858887, 8311267821)) }) },
          g := (224050760083 / 2500000000000),
          t := (4309182401 / 25000000000) },
        {
          word := {
            k := (49540649871 / 2500000000000),
            m := (82067824281 / 400000000000),
            f := (2699293463201 / 5000000000000),
            o := (283991332207 / 2500000000000),
            proj := (some
              {
                r := 1,
                y := (49540639871 / 2500000000000),
                extra := (58751431609 / 2500000000000),
                fan := (.sixCone
                  (58631018169, 5796144432, 35572837400)
                  (33943753374, 57815247174, 8240999451)) }) },
          g := (907677072403 / 10000000000000),
          t := (61650041939 / 625000000000) },
        {
          word := {
            k := (174927988817 / 10000000000000),
            m := (1022140547269 / 5000000000000),
            f := (5824802923767 / 10000000000000),
            o := (732983942131 / 10000000000000),
            proj := (some
              {
                r := 1,
                y := (174927948817 / 10000000000000),
                extra := (31697465887 / 2500000000000),
                fan := (.sixCone
                  (62840006121, 873285654, 36286708225)
                  (33103893116, 60173259934, 6722846950)) }) },
          g := (142903311643 / 1250000000000),
          t := (248154225077 / 10000000000000) },
        {
          word := {
            k := (43712258433 / 2500000000000),
            m := (1020317008309 / 5000000000000),
            f := (2913508722051 / 5000000000000),
            o := (9135604711 / 125000000000),
            proj := (some
              {
                r := 1,
                y := (43712248433 / 2500000000000),
                extra := (15768371061 / 1250000000000),
                fan := (.sixCone
                  (62872231326, 803292051, 36324476623)
                  (33102540245, 60186290700, 6711169056)) }) },
          g := (1146408187333 / 10000000000000),
          t := (117255010903 / 5000000000000) },
        {
          word := {
            k := (174825238581 / 10000000000000),
            m := (31884206967 / 156250000000),
            f := (1457154687137 / 2500000000000),
            o := (145854173517 / 2000000000000),
            proj := (some
              {
                r := 1,
                y := (174825198581 / 10000000000000),
                extra := (1256199129 / 100000000000),
                fan := (.sixCone
                  (62890616116, 781043070, 36328340815)
                  (33097658621, 60197802745, 6704538634)) }) },
          g := (1147422862527 / 10000000000000),
          t := (682345549 / 1250000000000) },
        {
          word := {
            k := (87209332009 / 5000000000000), m := (655270248499 / 2500000000000),
            f := (2857495075007 / 5000000000000), o := (421653020341 / 5000000000000) },
          g := (1892233471659 / 10000000000000),
          t := 0 }],
      rep := true } }

/-- Family 6 (individual), anchor 1 (x = 79/250). -/
def srCert2Fam6A1 : Sr2HighAnchor :=
  {
    x := (79 / 250),
    w := (16041 / 50000),
    d := (3164177172389 / 10000000000000),
    k := (4417526943 / 2500000000000),
    m := (350950944243 / 2500000000000),
    f := (3401908844171 / 5000000000000),
    h := 0,
    S := 0,
    outside := {
      ell := (1 / 10000000),
      bound := (47091197659 / 10000000000000),
      terminal := .formula,
      vertices := [
        {
          word := {
            k := (1 / 250000000), m := (1371882461527 / 5000000000000),
            f := (755489401023 / 1250000000000), o := (759902440157 / 10000000000000) },
          g := 0,
          t := (623489860263 / 2000000000000) },
        {
          word := {
            k := (27703548871 / 10000000000000), m := (1173862996427 / 5000000000000),
            f := (3143749483523 / 5000000000000), o := (61076896553 / 1250000000000) },
          g := (228198859369 / 2000000000000),
          t := (365057563897 / 5000000000000) },
        {
          word := {
            k := (26352669839 / 10000000000000), m := (2335060307691 / 10000000000000),
            f := (3153592061749 / 5000000000000), o := (117570223751 / 2500000000000) },
          g := (289874142771 / 2500000000000),
          t := 0 }],
      rep := true } }

/-- Family 6 (individual), charged stop 79/250. -/
def srCert2Fam6 : Sr2Family :=
  { stop := (79 / 250), kind := (.individual srCert2Fam6A0 srCert2Fam6A1) }

/-- The certificate the witness (SHA-256 `d80293f0a04db3edb47db9ce9a2bcb40ace04679f2fd21f47b9c7754ff822989`) without its cap trees. -/
def srCert2 : SrCert2 :=
  {
    cut := (599 / 200000), nu := (33 / 6250), p := (799647887 / 2500000000),
    target := (14266149 / 5000000), start := 0, primary := srCert2Primary,
    families := [srCert2Fam1, srCert2Fam2, srCert2Fam3, srCert2Fam4, srCert2Fam5, srCert2Fam6] }

end Modular
end APSPResearch

end
end

section

@[expose] public section


/-!
# Shared-rows ledger at 2.8532298: root shard (W2, `ModSr2LedgerRoot`)

Kernel replay (`decide +kernel`) of the model guards and global bills, the interval coverage of
the six families, and the root: the primary affine product (prime 17, both moments) and the
24 endpoint comparisons plus the two tail bills. Calibration: about 5 s of kernel time.
-/

namespace APSPResearch
namespace Modular





/-- Model guards and the visits/filter/listing-output bills. -/
theorem srCert2_model_ok :
    (sr2LModelLog srCert2).all
      (sr2LEntryOkM sr2LSlack sr2LBillCap) = true := by
  decide +kernel

/-- Interval coverage `a ≤ lo < hi ≤ b` for all six families. -/
theorem srCert2_covers_ok :
    (sr2LCoversLog srCert2.start srCert2.families).all
      (sr2LEntryOkM sr2LSlack sr2LBillCap) = true := by
  decide +kernel

/-- The root shard: root extension, primary product and bill, both moments, 24 corrections and
the tail bills. -/
theorem srCert2_root_ok :
    (sr2LRootLog srCert2).all
      (sr2LEntryOkM sr2LSlack sr2LBillCap) = true := by
  decide +kernel

end Modular
end APSPResearch

end
end

section

@[expose] public section


/-!
# Shared-rows ledger at 2.8532298: family 1 shard (W2, `ModSr2LedgerFam1`)
-/

namespace APSPResearch
namespace Modular

/-- Family 1, left anchor. -/
theorem srCert2_fam1_a0_ok :
    (sr2LAnchorLog srCert2 srCert2Fam1.kind false).all
      (sr2LEntryOkM sr2LSlack sr2LBillCap) = true := by
  decide +kernel

/-- Family 1, right anchor. -/
theorem srCert2_fam1_a1_ok :
    (sr2LAnchorLog srCert2 srCert2Fam1.kind true).all
      (sr2LEntryOkM sr2LSlack sr2LBillCap) = true := by
  decide +kernel

end Modular
end APSPResearch

end
end

section

@[expose] public section


/-!
# Shared-rows ledger at 2.8532298: family 2 shard (W2, `ModSr2LedgerFam2`)
-/

namespace APSPResearch
namespace Modular

/-- Family 2, left anchor. -/
theorem srCert2_fam2_a0_ok :
    (sr2LAnchorLog srCert2 srCert2Fam2.kind false).all
      (sr2LEntryOkM sr2LSlack sr2LBillCap) = true := by
  decide +kernel

/-- Family 2, right anchor. -/
theorem srCert2_fam2_a1_ok :
    (sr2LAnchorLog srCert2 srCert2Fam2.kind true).all
      (sr2LEntryOkM sr2LSlack sr2LBillCap) = true := by
  decide +kernel

end Modular
end APSPResearch

end
end

section

@[expose] public section


/-!
# Shared-rows ledger at 2.8532298: family 3 shard (W2, `ModSr2LedgerFam3`)
-/

namespace APSPResearch
namespace Modular

/-- Family 3, left anchor. -/
theorem srCert2_fam3_a0_ok :
    (sr2LAnchorLog srCert2 srCert2Fam3.kind false).all
      (sr2LEntryOkM sr2LSlack sr2LBillCap) = true := by
  decide +kernel

/-- Family 3, right anchor. -/
theorem srCert2_fam3_a1_ok :
    (sr2LAnchorLog srCert2 srCert2Fam3.kind true).all
      (sr2LEntryOkM sr2LSlack sr2LBillCap) = true := by
  decide +kernel

end Modular
end APSPResearch

end
end

section

@[expose] public section


/-!
# Shared-rows ledger at 2.8532298: family 4 shard (W2, `ModSr2LedgerFam4`)
-/

namespace APSPResearch
namespace Modular

/-- Family 4, left anchor. -/
theorem srCert2_fam4_a0_ok :
    (sr2LAnchorLog srCert2 srCert2Fam4.kind false).all
      (sr2LEntryOkM sr2LSlack sr2LBillCap) = true := by
  decide +kernel

/-- Family 4, right anchor. -/
theorem srCert2_fam4_a1_ok :
    (sr2LAnchorLog srCert2 srCert2Fam4.kind true).all
      (sr2LEntryOkM sr2LSlack sr2LBillCap) = true := by
  decide +kernel

end Modular
end APSPResearch

end
end

section

@[expose] public section


/-!
# Shared-rows ledger at 2.8532298: family 5 shard (W2, `ModSr2LedgerFam5`)
-/

namespace APSPResearch
namespace Modular

/-- Family 5, left anchor. -/
theorem srCert2_fam5_a0_ok :
    (sr2LAnchorLog srCert2 srCert2Fam5.kind false).all
      (sr2LEntryOkM sr2LSlack sr2LBillCap) = true := by
  decide +kernel

/-- Family 5, right anchor. -/
theorem srCert2_fam5_a1_ok :
    (sr2LAnchorLog srCert2 srCert2Fam5.kind true).all
      (sr2LEntryOkM sr2LSlack sr2LBillCap) = true := by
  decide +kernel

end Modular
end APSPResearch

end
end

section

@[expose] public section


/-!
# Shared-rows ledger at 2.8532298: family 6 shard (W2, `ModSr2LedgerFam6`)
-/

namespace APSPResearch
namespace Modular

/-- Family 6, left anchor. -/
theorem srCert2_fam6_a0_ok :
    (sr2LAnchorLog srCert2 srCert2Fam6.kind false).all
      (sr2LEntryOkM sr2LSlack sr2LBillCap) = true := by
  decide +kernel

/-- Family 6, right anchor. -/
theorem srCert2_fam6_a1_ok :
    (sr2LAnchorLog srCert2 srCert2Fam6.kind true).all
      (sr2LEntryOkM sr2LSlack sr2LBillCap) = true := by
  decide +kernel

end Modular
end APSPResearch

end
end

section

@[expose] public section


/-!
# Shared-rows ledger at 2.8532298: the certified ledger (W1/W2 entry point, `ModSr2Ledger`)

It is assembled from the kernel shards `ModSr2LedgerRoot` (model, coverage, root) and
`ModSr2LedgerFam1..6` (one theorem per anchor), about 2 minutes of kernel time in total.

Also: agreement of the transcription with the constants of `ModSr2Params` (W4), and the
replay statistics (221 list states = 150 dense + 71 sparse products, 64 six-cone + 7 cap price
calls, 29 affine layouts, 24 comparisons, …).

Consumers: W3 (ledger soundness) uses `sr2LCheckM_iff`, `sr2LFamiliesLog_anchor` and the per-step
logs of `ModSr2LedgerCheck`; W17 reads `sr2LAffines`; W19 reads `sr2LSixConeCalls`; W24 reads the
`capPrimary` / `capAnchor` gates of `sr2LPriceCalls`.
-/

namespace APSPResearch
namespace Modular

/-- All anchors of all families pass (from the 12 anchor shards). -/
theorem srCert2_anchors_ok :
    ∀ f ∈ srCert2.families,
      (sr2LAnchorLog srCert2 f.kind false).all (sr2LEntryOkM sr2LSlack sr2LBillCap) = true ∧
      (sr2LAnchorLog srCert2 f.kind true).all (sr2LEntryOkM sr2LSlack sr2LBillCap) = true := by
  intro f hf
  simp only [srCert2, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨srCert2_fam1_a0_ok, srCert2_fam1_a1_ok⟩
  · exact ⟨srCert2_fam2_a0_ok, srCert2_fam2_a1_ok⟩
  · exact ⟨srCert2_fam3_a0_ok, srCert2_fam3_a1_ok⟩
  · exact ⟨srCert2_fam4_a0_ok, srCert2_fam4_a1_ok⟩
  · exact ⟨srCert2_fam5_a0_ok, srCert2_fam5_a1_ok⟩
  · exact ⟨srCert2_fam6_a0_ok, srCert2_fam6_a1_ok⟩

theorem srCert2_checkM : sr2LCheckM srCert2 sr2LSlack sr2LBillCap = true :=
  (sr2LCheckM_iff srCert2 sr2LSlack sr2LBillCap).2
    ⟨srCert2_model_ok,
     sr2LFamiliesLog_all srCert2 _ srCert2.start srCert2.families srCert2_anchors_ok
       srCert2_covers_ok,
     srCert2_root_ok⟩


/-! ## Agreement with `ModSr2Params` -/

/-- Family `f` of the certificate (`Fin 6`). -/
def srCert2Fam (f : Fin 6) : Sr2Family := srCert2.families.getD f.val srCert2Fam1

/-- Global constants agree with `ModSr2Params`. -/
theorem srCert2_params :
    srCert2.target = SharedRows.srTarget2 ∧ srCert2.p = SharedRows.srP2 ∧
    srCert2.cut = SharedRows.srCut2 ∧ srCert2.c = SharedRows.srC2 ∧
    srCert2.nu = SharedRows.srNu2 ∧ srCert2.J = SharedRows.srJ2 ∧
    srCert2.H = SharedRows.srH2 ∧
    srCert2.primary.powers = (SharedRows.srPowMain2, SharedRows.srPowPure2) ∧
    srCert2.primary.price = SharedRows.srPrimaryPrice2 ∧
    sr2LBillCap = SharedRows.srPrimaryBill2 ∧ sr2LSlack = SharedRows.srLocalSlack ∧
    sr2LLastStop srCert2.start srCert2.families = SharedRows.srTail2 := by
  decide +kernel

/-- Family stops, anchors, orders and savings agree with `ModSr2Params`. -/
theorem srCert2_fam_params : ∀ f : Fin 6,
    (srCert2Fam f).stop = SharedRows.srFamStop2 f ∧
    (srCert2Fam f).kind.ends.1.1 = SharedRows.srFamAnchorL2 f ∧
    (srCert2Fam f).kind.ends.2.1 = SharedRows.srFamAnchorR2 f ∧
    (srCert2Fam f).kind.orders.1.2 = SharedRows.srFamAnchorW0_2 f ∧
    (srCert2Fam f).kind.orders.2.2 = SharedRows.srFamAnchorW1_2 f ∧
    (srCert2Fam f).kind.ends.1.2 = SharedRows.srFamAnchorD0_2 f ∧
    (srCert2Fam f).kind.ends.2.2 = SharedRows.srFamAnchorD1_2 f := by
  decide +kernel


/-- The certificate has six families. -/
theorem srCert2_families_length : srCert2.families.length = 6 := by decide +kernel

end Modular
end APSPResearch

end
end

section

@[expose] public section


/-!
# Knob spec: the ledger slack `σ = sr2LSlack` and the brief epsilon `ε = sr2Eps`

The definitions live in `ModSr2LedgerCheck` (`sr2LSlack`) and `ModSr2LedgerDef` (`sr2Eps`).
Consumers cite only this block: `sr2LSlack_pos`, `sr2LSlack_le_milli`, `sr2Eps_eq_slack` and the
tactic `sr2_slack`, which closes goals that follow from `0 < σ ≤ 1/1000` (over `ℚ` or `ℝ`).
Retuning `σ` or `ε` edits only the definitions and this block. `sr2LSlack_eq` is the one
value lemma; its users (the `hσv` facts of the `ModSr2LayVisKindProjRest*` files) are the
remaining value-coupled proofs.
-/

namespace APSPResearch.Modular.SharedRows

theorem sr2LSlack_pos : (0 : ℚ) < sr2LSlack := by norm_num [sr2LSlack]

theorem sr2LSlack_le_milli : sr2LSlack ≤ 1 / 1000 := by norm_num [sr2LSlack]

theorem sr2LSlack_pos_real : (0 : ℝ) < (sr2LSlack : ℝ) := by exact_mod_cast sr2LSlack_pos

theorem sr2LSlack_le_milli_real : (sr2LSlack : ℝ) ≤ 1 / 1000 := by
  have h := sr2LSlack_le_milli
  have e : ((1 / 1000 : ℚ) : ℝ) = 1 / 1000 := by norm_num
  rw [← e]; exact_mod_cast h

/-- The brief epsilon equals the ledger slack. -/
theorem sr2Eps_eq_slack : sr2Eps = sr2LSlack := by norm_num [sr2Eps, sr2LSlack]

/-- The value of `σ` (only for the value-coupled `hσv` proofs). -/
theorem sr2LSlack_eq : sr2LSlack = 1 / 10 ^ 9 := by norm_num [sr2LSlack]

/-- Closes goals that follow linearly (or by a product) from `0 < σ ≤ 1/1000` and `ε = σ`. -/
macro "sr2_slack" : tactic => `(tactic| (
  have := APSPResearch.Modular.SharedRows.sr2LSlack_pos
  have := APSPResearch.Modular.SharedRows.sr2LSlack_le_milli
  have := APSPResearch.Modular.SharedRows.sr2LSlack_pos_real
  have := APSPResearch.Modular.SharedRows.sr2LSlack_le_milli_real
  have := APSPResearch.Modular.SharedRows.sr2Eps_eq_slack
  first | linarith | positivity | nlinarith))

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Shared-rows 2.8532298: the 64 six-cone price calls (W19 data, `ModSr2PriceFanData`)

Do not edit by hand.

Each call is `(axes, center, tau)` in the format of `sr2LSixConeCalls` (ModSr2LedgerCheck): the
`IncAxes` of a sparse product of the ledger and its six-cone witness. the witness has 66 list-form
fans: these 64 (a bijection, checked by the generator) and two empty ones, `fan: []` (ledger
`Sr2Fan.absent`), on products that pass the dense test:
* `/families/3/anchors/0/steps/0/1/fan`
* `/families/3/anchors/1/steps/0/1/fan`
-/

namespace APSPResearch
namespace Modular

/-- A six-cone price call `(axes, center, tau)` (the element type of `sr2LSixConeCalls`). -/
abbrev Sr2pfCall := IncAxes × (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)

/-- Six-cone calls 0..6. -/
def sr2pfBatch0 : List Sr2pfCall := [
  (⟨11120896082090794977 / 9889467501232686106, 7148252119333094235 / 9889467501232686106, 21570184482387551175 / 19778935002465372212,
    8211582143266900359 / 19778935002465372212, 4532290585261908057 / 19778935002465372212, 10626334075014826868 / 4944733750616343053⟩,
   (48315366648, 9899314683, 41785318668), (39216077749, 49604307378, 11179614873)),
  (⟨2707550334787862361 / 2545530324811056482, 12741590673024431055 / 17818712273677395374, 2606201824402866945 / 2545530324811056482,
    197683068408497136 / 524079772755217511, 1855150876948233216 / 8909356136838697687, 2332149225973684490880611 / 1113669517104837210875000⟩,
   (48711468776, 11211928280, 40076602944), (39041682826, 49999726503, 10958590671)),
  (⟨9908948218255279440 / 8909356136838697687, 1816998559283133057 / 2545530324811056482, 9908948218255279440 / 8909356136838697687,
    6841994342219865495 / 17818712273677395374, 2514397667606402118 / 8909356136838697687, 2366475263473311652380611 / 1113669517104837210875000⟩,
   (50622149865, 7313838519, 42064011616), (34769244582, 55123342234, 10107413184)),
  (⟨14262315746740972413 / 15463861856566385219, 10203832672863462723 / 15463861856566385219, 14262315746740972413 / 15463861856566385219,
    4488992187329742315 / 15463861856566385219, 3187002952116503655 / 15463861856566385219, 7522876236912711087542021 / 3865965464141596304750000⟩,
   (52754037223, 10431516966, 36814445811), (34648951439, 55709128923, 9641919638)),
  (⟨21312486893280843156 / 19774356874518856067, 13447122042257161299 / 19774356874518856067, 21157530054717711372 / 19774356874518856067,
    7742339114890771299 / 19774356874518856067, 4256406204075717699 / 19774356874518856067, 41424873498080252855 / 19774356874518856067⟩,
   (50052067482, 8343759832, 41604172686), (38945625235, 50147571062, 10906803703)),
  (⟨17847909387781109397 / 17336372326097084165, 2412846525641259678 / 3467274465219416833, 17181995414400244098 / 17336372326097084165,
    6360162169334109927 / 17336372326097084165, 3507530978907127116 / 17336372326097084165, 2229531898418597911681919 / 1083523270381067760312500⟩,
   (49709631126, 10854280541, 39436088333), (38732668734, 50196002568, 11071328698)),
  (⟨19198903418772669039 / 17336372326097084165, 12779638036241973762 / 17336372326097084165, 19198903418772669039 / 17336372326097084165,
    1420239757396190427 / 3467274465219416833, 1051831583791364415 / 3467274465219416833, 2302396836721548996181919 / 1083523270381067760312500⟩,
   (50615810084, 8561790867, 40822399050), (34199643814, 55067860109, 10732496076))
]

/-- Six-cone calls 7..13. -/
def sr2pfBatch1 : List Sr2pfCall := [
  (⟨3264363015469719801 / 3687177177674829866, 9473358366406998621 / 14748708710699319464, 3264363015469719801 / 3687177177674829866,
    4067225419463650119 / 14748708710699319464, 2854627953613219695 / 14748708710699319464, 7039162061592181493703191 / 3687177177674829866000000⟩,
   (53585698484, 10547166788, 35867134727), (34522699933, 55843449403, 9633850664)),
  (⟨21047973330276477624 / 19831218057412480241, 13192068475256256381 / 19831218057412480241, 20895058728100225734 / 19831218057412480241,
    7519548629690065782 / 19831218057412480241, 4068127541630992017 / 19831218057412480241, 41184545027029716407 / 19831218057412480241⟩,
   (50482263604, 7946220935, 41571515461), (39074817288, 50136947416, 10788235296)),
  (⟨17725969352088365244 / 17483062021486468115, 11899540688104699836 / 17483062021486468115, 3416772140210656251 / 3496612404297293623,
    6227020842538309836 / 17483062021486468115, 3388862616331250028 / 17483062021486468115, 17828813613709665901427563 / 8741531010743234057500000⟩,
   (50196371355, 10395094350, 39408534295), (38806771389, 50230425351, 10962803261)),
  (⟨3783728340012189222 / 3496612404297293623, 2457677914044095067 / 3496612404297293623, 3783728340012189222 / 3496612404297293623,
    6623651652303797619 / 17483062021486468115, 4875596725850279631 / 17483062021486468115, 18311205588768888056927563 / 8741531010743234057500000⟩,
   (51337661297, 7325551169, 41336787534), (34442480897, 55281449275, 10276069828)),
  (⟨6521579281550356389 / 7383999198543121498, 2366440046840209464 / 3691999599271560749, 6521579281550356389 / 7383999198543121498,
    4057539040019758827 / 14767998397086242996, 1421784249302781405 / 7383999198543121498, 5632215685404334594941949 / 2953599679417248599200000⟩,
   (53636823657, 10535992518, 35827183825), (34529782099, 55841797855, 9628420046)),
  (⟨20693304386068959216 / 19825772450692172909, 12550655182203300369 / 19825772450692172909, 20617274699478976125 / 19825772450692172909,
    7143338666636910369 / 19825772450692172909, 3823621666341535626 / 19825772450692172909, 40710804111746232617 / 19825772450692172909⟩,
   (51532655067, 6322510222, 42144834710), (39098110902, 50412233359, 10489655738)),
  (⟨8822919296215427280 / 8619432588299510083, 5705399006128255503 / 8619432588299510083, 8419741595067421575 / 8619432588299510083,
    6008305756011133713 / 17238865176599020166, 1595186594675529870 / 8619432588299510083, 35225031336666917787314243 / 17238865176599020166000000⟩,
   (50413494605, 9081241175, 40505264220), (39209671271, 50033654024, 10756674705))
]

/-- Six-cone calls 14..20. -/
def sr2pfBatch2 : List Sr2pfCall := [
  (⟨18330724843521348531 / 17238865176599020166, 6099533798754269649 / 8619432588299510083, 18330724843521348531 / 17238865176599020166,
    6559154903636229693 / 17238865176599020166, 4839220205260743495 / 17238865176599020166, 35858525163434406708314243 / 17238865176599020166000000⟩,
   (51506315737, 8106046739, 40387637524), (34169834393, 55331909433, 10498256174)),
  (⟨12567133706611492797 / 14483606245469654903, 9176511402738886782 / 14483606245469654903, 12567133706611492797 / 14483606245469654903,
    3902711912606525652 / 14483606245469654903, 2723123965428990063 / 14483606245469654903, 6848490957314786989707989 / 3620901561367413725750000⟩,
   (54023516814, 10571742125, 35404741061), (34441529248, 55910108549, 9648362203)),
  (⟨8430733703457 / 7309000000000, 5318911351539 / 7309000000000, 1070991329997 / 950170000000,
    14051191199 / 38006800000, 1788650957703 / 7309000000000, 20746093989759 / 9501700000000⟩,
   (48182376045, 8686223056, 43131400899), (37315916815, 53009051568, 9675031618)),
  (⟨10344163677899 / 9501700000000, 62227920616523 / 95017000000000, 51104950584333 / 47508500000000,
    32165672388289 / 95017000000000, 21050192426467 / 95017000000000, 62231539810813713 / 29692812500000000⟩,
   (50988954625, 5483709517, 43527335858), (37033936789, 53519084563, 9446978648)),
  (⟨10323435077255353785 / 9525723414570213121, 12421211980451270679 / 19051446829140426242, 10203281166312870150 / 9525723414570213121,
    6425393907938533875 / 19051446829140426242, 4215073576044723297 / 19051446829140426242, 170510245070870845081 / 81555851152142235625⟩,
   (51160764612, 5375219603, 43464015785), (36951236338, 53590460067, 9458303596)),
  (⟨4817546151364595253 / 4336043345490972560, 11665894246286390127 / 17344173381963890240, 1156250338183063683 / 1084010836372743140,
    5728938248082327531 / 17344173381963890240, 3745801063861860357 / 17344173381963890240, 575127720119466813737 / 271002709093185785000⟩,
   (49765175753, 6425636923, 43809187324), (37404313270, 53336304971, 9259381759)),
  (⟨17647910880388307481 / 17344173381963890240, 2878384443660278451 / 4336043345490972560, 17647910880388307481 / 17344173381963890240,
    5938824692132162991 / 17344173381963890240, 4351090784366929317 / 17344173381963890240, 2199550028705448903323 / 1084010836372743140000⟩,
   (52733485827, 6766402847, 40500111325), (34264809540, 55703597578, 10031592883))
]

/-- Six-cone calls 21..27. -/
def sr2pfBatch3 : List Sr2pfCall := [
  (⟨957596864025896124 / 1113455777800376129, 9102680393339881944 / 14474925111404889677, 957596864025896124 / 1113455777800376129,
    3836038793811229041 / 14474925111404889677, 380224167497763126 / 2067846444486412811, 778993052382743353981 / 413569288897282562200⟩,
   (54184655124, 10558712836, 35256632040), (34483827726, 55913130946, 9603041328)),
  (⟨21795586019087 / 18002900000000, 73163827042763 / 90014500000000, 106132806484129 / 90014500000000,
    789311272763 / 1800290000000, 193344427067 / 671750000000, 101160516202203 / 45007250000000⟩,
   (46066, 12065, 41868), (133558, 185826, 38344)),
  (⟨26707979877931 / 22503625000000, 34856610225981 / 45007250000000, 102985918273721 / 90014500000000,
    35082615932369 / 90014500000000, 2921078490247 / 11251812500000, 25283898794651 / 11251812500000⟩,
   (46631, 10776, 42593), (136659, 192802, 36387)),
  (⟨22298104996311 / 22503625000000, 48563563658557 / 90014500000000, 17763595504477 / 18002900000000,
    23492733225339 / 90014500000000, 3724946414013 / 22503625000000, 28001158950793039 / 14064765625000000⟩,
   (53384, 652, 45964), (151656, 220456, 38296)),
  (⟨4436491936900205601 / 4507651917656003540, 9667649091303530049 / 18030607670624014160, 131869560770687259 / 134556773661373240,
    466097383545471969 / 1803060767062401416, 1477171529803130421 / 9015303835312007080, 11180189753668470601153 / 5634564897070004425000⟩,
   (53493, 591, 45916), (151554, 220618, 38387)),
  (⟨9651835782989804829 / 8620446826596338611, 10610452483250341251 / 17240893653192677222, 994415386136800923 / 907415455431193538,
    6029885875889187777 / 17240893653192677222, 104380393755733512 / 453707727715596769, 11427149210173495099891 / 5387779266622711631875⟩,
   (52493, 1510, 45998), (150209, 217546, 38844)),
  (⟨7148694943041016980 / 8620446826596338611, 8728728838354132923 / 17240893653192677222, 7148694943041016980 / 8620446826596338611,
    3479330138075363355 / 17240893653192677222, 2480453830125974991 / 17240893653192677222, 9863029826613379347391 / 5387779266622711631875⟩,
   (58116, 1762, 40122), (142211, 241249, 32654))
]

/-- Six-cone calls 28..34. -/
def sr2pfBatch4 : List Sr2pfCall := [
  (⟨9590701182966493746 / 13718605158932369483, 6439626968212184793 / 13718605158932369483, 9590701182966493746 / 13718605158932369483,
    2014420197945994194 / 13718605158932369483, 1266083126098257870 / 13718605158932369483, 934637687016437678639 / 548744206357294779320⟩,
   (59977, 4772, 35250), (132470, 224494, 27898)),
  (⟨51123192904853 / 45007250000000, 17281678084507 / 22503625000000, 10223162766413 / 9001450000000,
    9208515900627 / 22503625000000, 536404093473 / 1800290000000, 194539386747321 / 90014500000000⟩,
   (48923982807, 10241811357, 40834205836), (35019485338, 54513818816, 10466695847)),
  (⟨21191992149133 / 18002900000000, 68315316999459 / 90014500000000, 20470295935647 / 18002900000000,
    33798746264029 / 90014500000000, 5600082371913 / 22503625000000, 198282475564421 / 90014500000000⟩,
   (46887833207, 10196517268, 42915649525), (37542830219, 52764942870, 9692226911)),
  (⟨99022438166779 / 78927400000000, 13487594269963 / 15785480000000, 18126177681663 / 15785480000000,
    33489332460429 / 78927400000000, 22755224153779 / 78927400000000, 181714546640241 / 78927400000000⟩,
   (44072266775, 13644333970, 42283399255), (37244575908, 52189389750, 10566034342)),
  (⟨1348433479 / 1579684000, 3926918577397 / 7898420000000, 1348433479 / 1579684000,
    410763602421 / 7898420000000, 73671216839 / 1579684000000, 14647448112801 / 7898420000000⟩,
   (54122859770, 2152223418, 43724916812), (36126929110, 61826580215, 2046490675)),
  (⟨3514597073553 / 3949210000000, 4782674218849 / 7898420000000, 3514597073553 / 3949210000000,
    574794059181 / 1974605000000, 1680546173729 / 7898420000000, 708612544611735400031093204525156126696553653 / 372992338756272631487607603200000000000000000⟩,
   (55624837008, 6776720809, 37598442183), (33309539888, 56678701888, 10011758223)),
  (⟨439090516463 / 493651250000, 4751665804437 / 7898420000000, 439090516463 / 493651250000,
    2283820282443 / 7898420000000, 1668304986841 / 7898420000000, 11064710449885870102819764319966181761638817889 / 5828005293066759866993868800000000000000000000⟩,
   (55729323363, 6500259779, 37770416857), (33333313210, 56705699664, 9960987127))
]

/-- Six-cone calls 35..41. -/
def sr2pfBatch5 : List Sr2pfCall := [
  (⟨6994998993027 / 7898420000000, 35574045321 / 61706406250, 6994998993027 / 7898420000000,
    1092631982591 / 3949210000000, 795109093987 / 3949210000000, 11017248144613941035984066360113942857452970081 / 5828005293066759866993868800000000000000000000⟩,
   (56433488910, 4720597076, 38845914013), (33478908964, 56878190400, 9642900635)),
  (⟨352083346311 / 394921000000, 4395196975829 / 7898420000000, 352083346311 / 394921000000,
    2140297872317 / 7898420000000, 48548486481 / 246825625000, 88273777392865874101982909071636718910467405517 / 46624042344534078935950950400000000000000000000⟩,
   (57006025225, 2875003063, 40118971712), (33644105045, 56934430983, 9421463973)),
  (⟨880298322831 / 987302500000, 4392188595949 / 7898420000000, 880298322831 / 987302500000,
    2139418690633 / 7898420000000, 776420488731 / 3949210000000, 88276035114492692183109760693476946745931194899 / 46624042344534078935950950400000000000000000000⟩,
   (57017535311, 2840213627, 40142251062), (33647092234, 56935457488, 9417450277)),
  (⟨3514772204979 / 3949210000000, 547413064873 / 987302500000, 3514772204979 / 3949210000000,
    66519751619 / 246825625000, 154455924309 / 789842000000, 17639271976123325344127474589780953777521458179 / 9324808468906815787190190080000000000000000000⟩,
   (57073274097, 2772762193, 40153963710), (33648972008, 56956373421, 9394654571)),
  (⟨47070364249 / 49990000000, 2397889821193 / 3949210000000, 47070364249 / 49990000000,
    309936233163 / 987302500000, 1775643832641 / 7898420000000, 90794317735914412103431431609382880959212317017 / 46624042344534078935950950400000000000000000000⟩,
   (55178298870, 5099708487, 39721992643), (33970139577, 55908919482, 10120940941)),
  (⟨7349550688293 / 7898420000000, 2355277584099 / 3949210000000, 7349550688293 / 7898420000000,
    301843579929 / 987302500000, 431857513721 / 1974605000000, 70495101877691164417106752385915779765904411 / 36425033081667249168711680000000000000000000⟩,
   (55561601936, 4680256928, 39758141137), (33944885034, 56037907133, 10017207833)),
  (⟨7275817881843 / 7898420000000, 930857033149 / 1579684000000, 7275817881843 / 7898420000000,
    2369350508873 / 7898420000000, 847166899621 / 3949210000000, 70138316764261424714896799260395314803778587 / 36425033081667249168711680000000000000000000⟩,
   (55843431543, 4462418653, 39694149804), (33899252849, 56141726645, 9959020505))
]

/-- Six-cone calls 42..48. -/
def sr2pfBatch6 : List Sr2pfCall := [
  (⟨825315693233 / 987302500000, 504467207223 / 987302500000, 825315693233 / 987302500000,
    1912985775811 / 7898420000000, 1365370797247 / 7898420000000, 85611736273688750766238917756465089212682853237 / 46624042344534078935950950400000000000000000000⟩,
   (58990616306, 1160881799, 39848501895), (33474487324, 57347092306, 9178420370)),
  (⟨3287219330101 / 3949210000000, 4010647815601 / 7898420000000, 3287219330101 / 3949210000000,
    947504425897 / 3949210000000, 676393706973 / 3949210000000, 85442803474418206723974966176229266483200698589 / 46624042344534078935950950400000000000000000000⟩,
   (59130028519, 1015195075, 39854776406), (33449192468, 57405545645, 9145261887)),
  (⟨820549691783 / 987302500000, 1999806528299 / 3949210000000, 820549691783 / 987302500000,
    188764467151 / 789842000000, 673799440489 / 3949210000000, 85382078444704650394942353390805306704242452701 / 46624042344534078935950950400000000000000000000⟩,
   (59188479567, 939822092, 39871698341), (33442001684, 57428380173, 9129618143)),
  (⟨247619149103 / 295326250000, 1837871915783 / 3543915000000, 247619149103 / 295326250000,
    208731740887 / 3543915000000, 23441390349 / 472522000000, 6530691144139 / 3543915000000⟩,
   (53524467225, 4801452080, 41674080695), (36411335967, 61215046061, 2373617971)),
  (⟨389584527559 / 472522000000, 2111524770077 / 3543915000000, 389584527559 / 472522000000,
    347595961939 / 1417566000000, 1199762234839 / 7087830000000, 38552188049737996199502567256463980837443024883 / 20919581767673723396869324800000000000000000000⟩,
   (55534388573, 9412172893, 35053438534), (34211755450, 56403871589, 9384372961)),
  (⟨5823159746363 / 7087830000000, 349959927139 / 590652500000, 5823159746363 / 7087830000000,
    860750789777 / 3543915000000, 1187297647489 / 7087830000000, 15391968024878627572921925534969703322297211969 / 8367832707069489358747729920000000000000000000⟩,
   (55648634801, 9278470577, 35072894622), (34206642839, 56451441205, 9341915956)),
  (⟨1423363973683 / 1771957500000, 27137200459 / 47252200000, 1423363973683 / 1771957500000,
    1627659641209 / 7087830000000, 186235169611 / 1181305000000, 15217086682038960163928208780216484917653092691 / 8367832707069489358747729920000000000000000000⟩,
   (56318635381, 8618990902, 35062373716), (34141354616, 56746564889, 9112080495))
]

/-- Six-cone calls 49..55. -/
def sr2pfBatch7 : List Sr2pfCall := [
  (⟨5417565384421 / 7087830000000, 3742421171789 / 7087830000000, 5417565384421 / 7087830000000,
    234707037217 / 1181305000000, 190915117241 / 1417566000000, 3090546395716306671349351036564991077899627633 / 1743298480639476949739110400000000000000000000⟩,
   (58024716429, 6490299442, 35484984129), (34018024158, 57512892852, 8469082989)),
  (⟨33826402957 / 44298937500, 1867883858443 / 3543915000000, 33826402957 / 44298937500,
    87747254759 / 442989375000, 475715161511 / 3543915000000, 9267038607684467130150927609118846866014520659 / 5229895441918430849217331200000000000000000000⟩,
   (58060478330, 6443071657, 35496450013), (34015106318, 57529378926, 8455514757)),
  (⟨107455120829 / 141756600000, 1235369998059 / 2362610000000, 107455120829 / 141756600000,
    460225459371 / 2362610000000, 233739908803 / 1771957500000, 9236165649685788260094542317669915616608805201 / 5229895441918430849217331200000000000000000000⟩,
   (58248669447, 6322405174, 35428925380), (33971088987, 57631287182, 8397623831)),
  (⟨6307211423189 / 7087830000000, 542960404823 / 885978750000, 6307211423189 / 7087830000000,
    2018548974083 / 7087830000000, 696702211549 / 3543915000000, 9956187832328461998946822195103486752460144359 / 5229895441918430849217331200000000000000000000⟩,
   (54751800206, 7999634689, 37248565105), (34478497385, 55641427260, 9880075354)),
  (⟨6255065419949 / 7087830000000, 4295597063437 / 7087830000000, 6255065419949 / 7087830000000,
    1980932521039 / 7087830000000, 227473201857 / 1181305000000, 3172321534014078814318400977019077672766882297 / 1673566541413897871749545984000000000000000000⟩,
   (54989680483, 7778150476, 37232169041), (34468559927, 55724967530, 9806472543)),
  (⟨1545751298303 / 1771957500000, 1409191724583 / 2362610000000, 1545751298303 / 1771957500000,
    32138909833 / 118130500000, 1324956216239 / 7087830000000, 78835150904982828902194668063658982412388999361 / 41839163535347446793738649600000000000000000000⟩,
   (55328074361, 7450684265, 37221241374), (34455160779, 55845487560, 9699351661)),
  (⟨5436919119709 / 7087830000000, 3465461194937 / 7087830000000, 5436919119709 / 7087830000000,
    55117150291 / 283513200000, 458662306597 / 3543915000000, 9250335662381961372605126400661751608437502687 / 5229895441918430849217331200000000000000000000⟩,
   (59459125136, 2859628469, 37681246395), (34188073612, 57491565941, 8320360448))
]

/-- Six-cone calls 56..62. -/
def sr2pfBatch8 : List Sr2pfCall := [
  (⟨900477349561 / 1181305000000, 1716633799283 / 3543915000000, 900477349561 / 1181305000000,
    338806899937 / 1771957500000, 18023480483 / 141756600000, 18447921573238779827417568564491839206242811901 / 10459790883836861698434662400000000000000000000⟩,
   (59657986134, 2650036267, 37691977598), (34160498802, 57582833267, 8256667931)),
  (⟨2690396388827 / 3543915000000, 1706080489559 / 3543915000000, 2690396388827 / 3543915000000,
    1340461904879 / 7087830000000, 445346273129 / 3543915000000, 14731033489834762157827312053218659085321725667 / 8367832707069489358747729920000000000000000000⟩,
   (59788898787, 2509688372, 37701412841), (34142298438, 57643203168, 8214498394)),
  (⟨157749992837 / 177195750000, 235736216261 / 472522000000, 157749992837 / 177195750000,
    87243307507 / 2362610000000, 59767575629 / 1771957500000, 2680274068259 / 1417566000000⟩,
   (52952974451, 1620628604, 45426396945), (37164900050, 61443535386, 1391564564)),
  (⟨5347704468119 / 7087830000000, 1834300095251 / 3543915000000, 5347704468119 / 7087830000000,
    678301595417 / 3543915000000, 917197161113 / 7087830000000, 36855075216763014798675337136687174614711476127 / 20919581767673723396869324800000000000000000000⟩,
   (58438236839, 6025654125, 35536109037), (33967873292, 57720858887, 8311267821)),
  (⟨8862037749 / 11813050000, 1211550285303 / 2362610000000, 8862037749 / 11813050000,
    55588662013 / 295326250000, 37539983433 / 295326250000, 36753434204462491046699334225674610328038827893 / 20919581767673723396869324800000000000000000000⟩,
   (58631018169, 5796144432, 35572837400), (33943753374, 57815247174, 8240999451)),
  (⟨1562035451483 / 2362610000000, 743221359451 / 1771957500000, 1562035451483 / 2362610000000,
    226977972737 / 1771957500000, 202064692861 / 2362610000000, 34753554747345744884641578233637153321895283297 / 20919581767673723396869324800000000000000000000⟩,
   (62840006121, 873285654, 36286708225), (33103893116, 60173259934, 6722846950)),
  (⟨4684436172929 / 7087830000000, 2967489223279 / 7087830000000, 4684436172929 / 7087830000000,
    226424342653 / 1771957500000, 75587676049 / 885978750000, 34748159173016209712660931394734319614393272929 / 20919581767673723396869324800000000000000000000⟩,
   (62872231326, 803292051, 36324476623), (33102540245, 60186290700, 6711169056))
]

/-- Six-cone calls 63..63. -/
def sr2pfBatch9 : List Sr2pfCall := [
  (⟨156062958639 / 236261000000, 988291081213 / 2362610000000, 156062958639 / 236261000000,
    452048033083 / 3543915000000, 40243396979 / 472522000000, 1447520836370556033129254892128880444471431129 / 871649240319738474869555200000000000000000000⟩,
   (62890616116, 781043070, 36328340815), (33097658621, 60197802745, 6704538634))
]

/-- All 64 six-cone calls, in ledger order. -/
def sr2pfCalls : List Sr2pfCall :=
  sr2pfBatch0 ++ sr2pfBatch1 ++ sr2pfBatch2 ++ sr2pfBatch3 ++ sr2pfBatch4 ++ sr2pfBatch5 ++ sr2pfBatch6 ++ sr2pfBatch7 ++ sr2pfBatch8 ++ sr2pfBatch9

end Modular
end APSPResearch

end
end

section

@[expose] public section


/-!
# Hub redesign, root moment: the final real estimate (`ModSr2Hub2RootMomNum`)

Prefix `sr2h2mu`. Pure real arithmetic. With `m = log₂ n`, `L ≤ c·m` (`c = 199401/200000`),
`G = 2^{L H}`, `ta = 2^{L(1−ν)}`, `tL = 2^L` (`H = 3 + J − ν`, `c(1 + J) = 1`), the root widths
`Λ = B·bw ≤ m + M`, `SL ≤ 2^{m p}`, `nSub ≤ 64·2^{m κ}`, `srcW ≤ 2^{Λ(1−p)}`, `tgtW ≤ 2^Λ`,
`labS ≤ 2^{Λ y}`, `labT ≤ 2^{Λ t}`, `CJ0·labS ≤ (SL+1)(nSub+srcW)`, `CR0·labT ≤ n + tgtW`,
`μ ≤ n²` and `Bq ≤ 3·2^{ε(m+M)}·2^{−θ g m}` (`ε = 7·10⁻¹⁰`, `θ = 1 − 10⁻⁸`, `0 ≤ g ≤ 1/20`):

`(G·(2CJ0/ta + 1)(1 + 2CR0/tL)·labS·labT + 4G/(tL·ta)·μ)·Bq ≤ 2^{13+3M}·2^{m(3 − g + 10⁻⁸)}`
(**`sr2h2mu_tot`**). The binding term is `4·G/(ta·tL)·CJ0·labS·CR0·labT`, exponent
`2 + p + κ = 3 + 8.8·10⁻⁹`.
-/

namespace APSPResearch.Modular.SharedRows

theorem sr2h2mu_mul (a b : ℝ) : (2 : ℝ) ^ a * (2 : ℝ) ^ b = (2 : ℝ) ^ (a + b) :=
  (Real.rpow_add (by norm_num) a b).symm

theorem sr2h2mu_div (a b : ℝ) : (2 : ℝ) ^ a / (2 : ℝ) ^ b = (2 : ℝ) ^ (a - b) :=
  (Real.rpow_sub (by norm_num) a b).symm

theorem sr2h2mu_mono {a b : ℝ} (h : a ≤ b) : (2 : ℝ) ^ a ≤ (2 : ℝ) ^ b :=
  Real.rpow_le_rpow_of_exponent_le (by norm_num) h

theorem sr2h2mu_one_le {a : ℝ} (h : 0 ≤ a) : (1 : ℝ) ≤ (2 : ℝ) ^ a :=
  Real.one_le_rpow (by norm_num) h

theorem sr2h2mu_Lexp {Lr : ℝ} {m : ℕ} (hL0 : 0 ≤ Lr) (hL : Lr ≤ (199401 / 200000 : ℝ) * m) :
    Lr * (1 + 599 / 199401) ≤ (m : ℝ) * 1 ∧
    Lr * (2 + 599 / 199401) ≤ (m : ℝ) * (1 + 199401 / 200000) ∧
    Lr * (2 + 599 / 199401 - 33 / 6250) ≤ (m : ℝ) * (1 + 199401 / 200000 - 199401 / 200000 * (33 / 6250)) ∧
    Lr * (3 + 599 / 199401 - 33 / 6250) ≤
      (m : ℝ) * (1 + 2 * (199401 / 200000) - 199401 / 200000 * (33 / 6250)) := by
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith

theorem sr2h2mu_Wexp {Λ : ℝ} {m M : ℕ} (hΛ : Λ ≤ m + M) {r : ℝ} (hr : 0 ≤ r) :
    Λ * r ≤ (M : ℝ) * r + (m : ℝ) * r := by nlinarith

theorem sr2h2mu_Bexp {m M : ℕ} {g : ℝ} :
    (7 / 10 ^ 93 : ℝ) * (m + M) + -((1 - 1 / 10 ^ 92 : ℝ) * g * m) ≤
      (M : ℝ) + (m : ℝ) * (7 / 10 ^ 93 - (1 - 1 / 10 ^ 92) * g) := by
  have hM : (0 : ℝ) ≤ M := Nat.cast_nonneg _
  nlinarith

theorem sr2h2mu_fexp {g : ℝ} (hg1 : g ≤ 1 / 20) :
    (3 + 1 / 10 ^ 98 : ℝ) + (7 / 10 ^ 93 - (1 - 1 / 10 ^ 92) * g) ≤ 3 - g + 1200001 / 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
  linarith

theorem sr2h2mu_tot {m M : ℕ} {Lr Λ n SL nSub srcW tgtW labS labT CJ0 CR0 μ Bq g : ℝ}
    (hL0 : 0 ≤ Lr) (hL : Lr ≤ (199401 / 200000 : ℝ) * m) (hΛ : Λ ≤ m + M) (hΛ0 : 0 ≤ Λ)
    (hn : n ≤ 2 * (2 : ℝ) ^ (m : ℝ))
    (hSL : SL ≤ (2 : ℝ) ^ ((m : ℝ) * (799647887 / 2500000000)))
    (hSub : nSub ≤ 64 * (2 : ℝ) ^ ((m : ℝ) * (68014084520000000000000000000000000000000000000000000000000000000000000000000000000000000000000001 / 10 ^ 98)))
    (hsrc : srcW ≤ (2 : ℝ) ^ (Λ * (1 - 799647887 / 2500000000)))
    (htgt : tgtW ≤ (2 : ℝ) ^ Λ)
    (hlS : labS ≤ (2 : ℝ) ^ (Λ * (20647941 / 2500000000)))
    (hlT : labT ≤ (2 : ℝ) ^ (Λ * (2994981 / 1000000000)))
    (hJ : CJ0 * labS ≤ (SL + 1) * (nSub + srcW)) (hR : CR0 * labT ≤ n + tgtW)
    (hμ : μ ≤ n ^ 2) (hSL0 : 0 ≤ SL) (hSub0 : 0 ≤ nSub) (hsrc0 : 0 ≤ srcW) (htgt0 : 0 ≤ tgtW)
    (hlS0 : 0 ≤ labS) (hlT0 : 0 ≤ labT) (hCJ0 : 0 ≤ CJ0) (hCR0 : 0 ≤ CR0) (hμ0 : 0 ≤ μ)
    (hn0 : 0 ≤ n) (hg0 : 0 ≤ g) (hg1 : g ≤ 1 / 20)
    (hBq : Bq ≤ 3 * (2 : ℝ) ^ ((7 / 10 ^ 93 : ℝ) * (m + M)) *
      (2 : ℝ) ^ (-((1 - 1 / 10 ^ 92 : ℝ) * g * m))) (hBq0 : 0 ≤ Bq) :
    ((2 : ℝ) ^ (Lr * (3 + 599 / 199401 - 33 / 6250)) *
        (2 * CJ0 / (2 : ℝ) ^ (Lr * (1 - 33 / 6250)) + 1) * (1 + 2 * CR0 / (2 : ℝ) ^ Lr) *
          (labS * labT) +
        4 * (2 : ℝ) ^ (Lr * (3 + 599 / 199401 - 33 / 6250)) /
          ((2 : ℝ) ^ Lr * (2 : ℝ) ^ (Lr * (1 - 33 / 6250))) * μ) * Bq ≤
      (2 : ℝ) ^ ((13 + 3 * M : ℕ) : ℝ) * (2 : ℝ) ^ ((m : ℝ) * (3 - g + 1200001 / 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)) := by
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg _
  set G := (2 : ℝ) ^ (Lr * (3 + 599 / 199401 - 33 / 6250))
  set ta := (2 : ℝ) ^ (Lr * (1 - 33 / 6250))
  set tL := (2 : ℝ) ^ Lr
  set P : ℝ → ℝ := fun r => (2 : ℝ) ^ ((m : ℝ) * r) with hP
  have hP0 : ∀ r, 0 < P r := fun r => by simp only [hP]; positivity
  have hPmul : ∀ a b, P a * P b = P (a + b) := fun a b => by
    simp only [hP]; rw [sr2h2mu_mul]; ring_nf
  have hPmono : ∀ {a b}, a ≤ b → P a ≤ P b := fun h =>
    sr2h2mu_mono (mul_le_mul_of_nonneg_left h hm0)
  have h2M : (1 : ℝ) ≤ (2 : ℝ) ^ (M : ℝ) := sr2h2mu_one_le hM0
  have hta : 0 < ta := by positivity
  have htL : 0 < tL := by positivity
  -- the ratios of `G`
  have eG1 : G / (ta * tL) = (2 : ℝ) ^ (Lr * (1 + 599 / 199401)) := by
    simp only [G, ta, tL]; rw [sr2h2mu_mul, sr2h2mu_div]; congr 1; ring
  have eG2 : G / ta = (2 : ℝ) ^ (Lr * (2 + 599 / 199401)) := by
    simp only [G, ta]; rw [sr2h2mu_div]; congr 1; ring
  have eG3 : G / tL = (2 : ℝ) ^ (Lr * (2 + 599 / 199401 - 33 / 6250)) := by
    simp only [G, tL]; rw [sr2h2mu_div]; congr 1; ring
  obtain ⟨l1, l2, l3, l4⟩ := sr2h2mu_Lexp hL0 hL
  have hG1 : G / (ta * tL) ≤ P 1 := by rw [eG1]; exact sr2h2mu_mono l1
  have hG2 : G / ta ≤ P (1 + 199401 / 200000) := by rw [eG2]; exact sr2h2mu_mono l2
  have hG3 : G / tL ≤ P (1 + 199401 / 200000 - 199401 / 200000 * (33 / 6250)) := by
    rw [eG3]; exact sr2h2mu_mono l3
  have hG4 : G ≤ P (1 + 2 * (199401 / 200000) - 199401 / 200000 * (33 / 6250)) := sr2h2mu_mono l4
  -- the widths
  have hΛP : ∀ r : ℝ, 0 ≤ r → (2 : ℝ) ^ (Λ * r) ≤ (2 : ℝ) ^ ((M : ℝ) * r) * P r := by
    intro r hr
    simp only [hP]; rw [sr2h2mu_mul]; exact sr2h2mu_mono (sr2h2mu_Wexp hΛ hr)
  have hMr : ∀ r : ℝ, 0 ≤ r → r ≤ 1 → (2 : ℝ) ^ ((M : ℝ) * r) ≤ (2 : ℝ) ^ (M : ℝ) := by
    intro r h0 h1; apply sr2h2mu_mono
    calc (M : ℝ) * r ≤ M * 1 := mul_le_mul_of_nonneg_left h1 hM0
      _ = M := mul_one _
  have hlS' : labS ≤ (2 : ℝ) ^ (M : ℝ) * P (20647941 / 2500000000) :=
    hlS.trans ((hΛP _ (by norm_num)).trans
      (mul_le_mul_of_nonneg_right (hMr _ (by norm_num) (by norm_num)) (hP0 _).le))
  have hlT' : labT ≤ (2 : ℝ) ^ (M : ℝ) * P (2994981 / 1000000000) :=
    hlT.trans ((hΛP _ (by norm_num)).trans
      (mul_le_mul_of_nonneg_right (hMr _ (by norm_num) (by norm_num)) (hP0 _).le))
  have hsrc' : srcW ≤ (2 : ℝ) ^ (M : ℝ) * P (68014084520000000000000000000000000000000000000000000000000000000000000000000000000000000000000001 / 10 ^ 98) := by
    refine hsrc.trans ((hΛP _ (by norm_num)).trans ?_)
    exact mul_le_mul (hMr _ (by norm_num) (by norm_num)) (hPmono (by norm_num)) (hP0 _).le
      (by positivity)
  have htgt' : tgtW ≤ (2 : ℝ) ^ (M : ℝ) * P 1 := by
    refine htgt.trans ?_
    have := hΛP 1 (by norm_num); simp only [mul_one] at this; exact this
  have hn' : n ≤ 2 * P 1 := by simp only [hP, mul_one]; exact hn
  -- the tuple factors
  have hX1 : CJ0 * labS ≤ 130 * (2 : ℝ) ^ (M : ℝ) * P (799647887 / 2500000000 + 68014084520000000000000000000000000000000000000000000000000000000000000000000000000000000000000001 / 10 ^ 98) := by
    refine hJ.trans ?_
    have a1 : SL + 1 ≤ 2 * P (799647887 / 2500000000) := by
      have : 1 ≤ P (799647887 / 2500000000) := sr2h2mu_one_le (by positivity)
      linarith only [this, hSL]
    have a2 : nSub + srcW ≤ 65 * (2 : ℝ) ^ (M : ℝ) * P (68014084520000000000000000000000000000000000000000000000000000000000000000000000000000000000000001 / 10 ^ 98) := by
      have h1 := mul_le_mul_of_nonneg_right h2M (hP0 (68014084520000000000000000000000000000000000000000000000000000000000000000000000000000000000000001 / 10 ^ 98)).le
      rw [one_mul] at h1
      linarith only [h1, hSub, hsrc']
    calc (SL + 1) * (nSub + srcW) ≤ (2 * P (799647887 / 2500000000)) *
          (65 * (2 : ℝ) ^ (M : ℝ) * P (68014084520000000000000000000000000000000000000000000000000000000000000000000000000000000000000001 / 10 ^ 98)) :=
          mul_le_mul a1 a2 (by positivity) (by positivity)
      _ = _ := by rw [← hPmul]; ring
  have hX2 : CR0 * labT ≤ 3 * (2 : ℝ) ^ (M : ℝ) * P 1 := by
    refine hR.trans ?_
    have h1 := mul_le_mul_of_nonneg_right h2M (hP0 1).le
    rw [one_mul] at h1
    linarith only [h1, hn', htgt']
  have hX10 : 0 ≤ CJ0 * labS := by positivity
  have hX20 : 0 ≤ CR0 * labT := by positivity
  -- the expansion
  set Y := G / (ta * tL)
  have e : (G * (2 * CJ0 / ta + 1) * (1 + 2 * CR0 / tL) * (labS * labT) +
      4 * G / (tL * ta) * μ) =
      4 * Y * (CJ0 * labS) * (CR0 * labT) + 2 * (G / ta) * (CJ0 * labS) * labT +
        2 * (G / tL) * labS * (CR0 * labT) + G * labS * labT + 4 * Y * μ := by
    simp only [Y]; field_simp; ring
  rw [e]
  set R : ℝ := 3 + 1 / 10 ^ 98
  set K : ℝ := (2 : ℝ) ^ (M : ℝ)
  have hK0 : 0 ≤ K := by positivity
  have hG10 : 0 ≤ Y := by positivity
  have hG20 : 0 ≤ G / ta := by positivity
  have hG30 : 0 ≤ G / tL := by positivity
  have hG40 : 0 ≤ G := by positivity
  have t1 : 4 * Y * (CJ0 * labS) * (CR0 * labT) ≤ 1560 * (K * K) * P R := by
    calc 4 * Y * (CJ0 * labS) * (CR0 * labT) ≤ 4 * P 1 *
          (130 * K * P (799647887 / 2500000000 + 68014084520000000000000000000000000000000000000000000000000000000000000000000000000000000000000001 / 10 ^ 98)) * (3 * K * P 1) := by
          gcongr
      _ = 1560 * (K * K) * (P 1 * P (799647887 / 2500000000 + 68014084520000000000000000000000000000000000000000000000000000000000000000000000000000000000000001 / 10 ^ 98) * P 1) := by ring
      _ ≤ _ := by
          rw [hPmul, hPmul]
          gcongr
          · exact hPmono (by norm_num)
  have t2 : 2 * (G / ta) * (CJ0 * labS) * labT ≤ 260 * (K * K) * P R := by
    calc 2 * (G / ta) * (CJ0 * labS) * labT ≤ 2 * P (1 + 199401 / 200000) *
          (130 * K * P (799647887 / 2500000000 + 68014084520000000000000000000000000000000000000000000000000000000000000000000000000000000000000001 / 10 ^ 98)) *
            (K * P (2994981 / 1000000000)) := by gcongr
      _ = 260 * (K * K) * (P (1 + 199401 / 200000) * P (799647887 / 2500000000 + 68014084520000000000000000000000000000000000000000000000000000000000000000000000000000000000000001 / 10 ^ 98) *
            P (2994981 / 1000000000)) := by ring
      _ ≤ _ := by
          rw [hPmul, hPmul]
          gcongr
          · exact hPmono (by norm_num)
  have t3 : 2 * (G / tL) * labS * (CR0 * labT) ≤ 6 * (K * K) * P R := by
    calc 2 * (G / tL) * labS * (CR0 * labT) ≤
          2 * P (1 + 199401 / 200000 - 199401 / 200000 * (33 / 6250)) *
            (K * P (20647941 / 2500000000)) * (3 * K * P 1) := by gcongr
      _ = 6 * (K * K) * (P (1 + 199401 / 200000 - 199401 / 200000 * (33 / 6250)) *
            P (20647941 / 2500000000) * P 1) := by ring
      _ ≤ _ := by
          rw [hPmul, hPmul]
          gcongr
          · exact hPmono (by norm_num)
  have t4 : G * labS * labT ≤ 1 * (K * K) * P R := by
    calc G * labS * labT ≤ P (1 + 2 * (199401 / 200000) - 199401 / 200000 * (33 / 6250)) *
          (K * P (20647941 / 2500000000)) * (K * P (2994981 / 1000000000)) := by gcongr
      _ = 1 * (K * K) * (P (1 + 2 * (199401 / 200000) - 199401 / 200000 * (33 / 6250)) *
            P (20647941 / 2500000000) * P (2994981 / 1000000000)) := by ring
      _ ≤ _ := by
          rw [hPmul, hPmul]
          gcongr
          · exact hPmono (by norm_num)
  have t5 : 4 * Y * μ ≤ 16 * (K * K) * P R := by
    have hμ' : μ ≤ 4 * P 2 := by
      refine hμ.trans ?_
      have : n ^ 2 ≤ (2 * P 1) ^ 2 := pow_le_pow_left₀ hn0 hn' 2
      refine this.trans (le_of_eq ?_)
      rw [mul_pow, sq (P 1), hPmul]; norm_num
    have hKK : 1 ≤ K * K := one_le_mul_of_one_le_of_one_le h2M h2M
    calc 4 * Y * μ ≤ 4 * P 1 * (4 * P 2) := by gcongr
      _ = 16 * P 3 := by rw [mul_mul_mul_comm, hPmul]; norm_num
      _ ≤ 16 * (K * K) * P R := by
          have h3 : P 3 ≤ P R := hPmono (by norm_num)
          have h4 : P R ≤ (K * K) * P R := le_mul_of_one_le_left (hP0 R).le hKK
          linarith only [h3, h4]
  -- the factor `Bq`
  have hBq' : Bq ≤ 3 * K * P (7 / 10 ^ 93 - (1 - 1 / 10 ^ 92) * g) := by
    refine hBq.trans ?_
    calc 3 * (2 : ℝ) ^ ((7 / 10 ^ 93 : ℝ) * (m + M)) * (2 : ℝ) ^ (-((1 - 1 / 10 ^ 92 : ℝ) * g * m))
        = 3 * (2 : ℝ) ^ ((7 / 10 ^ 93 : ℝ) * (m + M) + -((1 - 1 / 10 ^ 92 : ℝ) * g * m)) := by
          rw [mul_assoc, sr2h2mu_mul]
      _ ≤ 3 * (2 : ℝ) ^ ((M : ℝ) + (m : ℝ) * (7 / 10 ^ 93 - (1 - 1 / 10 ^ 92) * g)) :=
          mul_le_mul_of_nonneg_left (sr2h2mu_mono sr2h2mu_Bexp) (by norm_num)
      _ = 3 * K * P (7 / 10 ^ 93 - (1 - 1 / 10 ^ 92) * g) := by
          simp only [K, hP]; rw [mul_assoc, sr2h2mu_mul]
  have hsum := add_le_add (add_le_add (add_le_add (add_le_add t1 t2) t3) t4) t5
  have hS0 : 0 ≤ 4 * Y * (CJ0 * labS) * (CR0 * labT) + 2 * (G / ta) * (CJ0 * labS) * labT +
      2 * (G / tL) * labS * (CR0 * labT) + G * labS * labT + 4 * Y * μ := by positivity
  have hfin : P (R + (7 / 10 ^ 93 - (1 - 1 / 10 ^ 92) * g)) ≤ P (3 - g + 1200001 / 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) :=
    hPmono (sr2h2mu_fexp hg1)
  have eK : (2 : ℝ) ^ ((13 + 3 * M : ℕ) : ℝ) = 8192 * (K * K * K) := by
    simp only [K]; rw [Real.rpow_natCast, Real.rpow_natCast]; ring
  calc _ ≤ (1560 * (K * K) * P R + 260 * (K * K) * P R + 6 * (K * K) * P R + 1 * (K * K) * P R +
        16 * (K * K) * P R) * (3 * K * P (7 / 10 ^ 93 - (1 - 1 / 10 ^ 92) * g)) :=
        mul_le_mul hsum hBq' hBq0 (by positivity)
    _ = 5529 * (K * K * K) * (P R * P (7 / 10 ^ 93 - (1 - 1 / 10 ^ 92) * g)) := by ring
    _ = 5529 * (K * K * K) * P (R + (7 / 10 ^ 93 - (1 - 1 / 10 ^ 92) * g)) := by rw [hPmul]
    _ ≤ 8192 * (K * K * K) * P (3 - g + 1200001 / 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) := by
        have := hP0 (R + (7 / 10 ^ 93 - (1 - 1 / 10 ^ 92) * g))
        have hK3 : 0 ≤ K * K * K := by positivity
        gcongr
        norm_num
    _ = _ := by rw [eK]

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Hub redesign, root local steps: the real estimates (`ModSr2Hub2RootLocNum`)

Prefix `sr2h2ln`. Pure real arithmetic in `P r = 2^{m r}` (`m = log₂ n`) and `K = 2^M`, at the
root widths of `sr2h2mu_tot` plus `D ≤ 2^{Λ k}` and the window `2^{m p − 1} ≤ q ≤ 16·2^{m p}`:
* `sr2h2ln_base`: `CJ0·labS ≤ 130 K P(p+κ)`, `(tL + CR0)·labT ≤ 4 K P(1)`, `labS ≤ K P(y)`,
  `D ≤ K P(k)`, `Q ≤ 19 P(1)`, `1/ta ≤ 2 P(−c(1−ν))`, `μ ≤ 4 P(2)`, `n/q ≤ 4 P(1−p)`;
* `sr2h2ln_an`, `sr2h2ln_at`, `sr2h2ln_mu`, `sr2h2ln_iw`: the four non-moment terms of the local
  steps bound, each `≤ C·K^a·P(r)` with `r ≤ bill + δ`. The binding ones are the tail probes
  (`r = 3 + 9.5·10⁻⁹ − c(1−u)·79/250 − θ g`, margin `1.1·10⁻³`) and the tail `Iw`
  (`r = 3 + k − p`, margin `2.3·10⁻⁸`).
-/

namespace APSPResearch.Modular.SharedRows

/-- `P r = 2^{m r}`. -/
noncomputable def sr2h2lnP (m : ℕ) (r : ℝ) : ℝ := (2 : ℝ) ^ ((m : ℝ) * r)

theorem sr2h2ln_P_pos (m : ℕ) (r : ℝ) : 0 < sr2h2lnP m r := by unfold sr2h2lnP; positivity

theorem sr2h2ln_P_mul (m : ℕ) (a b : ℝ) : sr2h2lnP m a * sr2h2lnP m b = sr2h2lnP m (a + b) := by
  unfold sr2h2lnP; rw [sr2h2mu_mul]; ring_nf

theorem sr2h2ln_P_mono (m : ℕ) {a b : ℝ} (h : a ≤ b) : sr2h2lnP m a ≤ sr2h2lnP m b :=
  sr2h2mu_mono (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _))

theorem sr2h2ln_P_le (m : ℕ) {n : ℝ} (hn : (2 : ℝ) ^ (m : ℝ) ≤ n) {r : ℝ} (hr : 0 ≤ r) :
    sr2h2lnP m r ≤ n ^ r := by
  unfold sr2h2lnP
  rw [Real.rpow_mul (by norm_num)]
  exact Real.rpow_le_rpow (by positivity) hn hr

/-- The width bounds in `P`-form. -/
theorem sr2h2ln_base {m M : ℕ} {Lr Λ n q SL nSub srcW tgtW labS labT CJ0 CR0 μ D : ℝ}
    (_hL0 : 0 ≤ Lr) (hL : Lr ≤ (199401 / 200000 : ℝ) * m) (hLlo : (199401 / 200000 : ℝ) * m - 1 ≤ Lr)
    (hΛ : Λ ≤ m + M) (hn : n ≤ 2 * (2 : ℝ) ^ (m : ℝ))
    (hqlo : (2 : ℝ) ^ ((m : ℝ) * (799647887 / 2500000000) - 1) ≤ q)
    (hqhi : q ≤ 16 * (2 : ℝ) ^ ((m : ℝ) * (799647887 / 2500000000)))
    (hSL : SL ≤ (2 : ℝ) ^ ((m : ℝ) * (799647887 / 2500000000)))
    (hSub : nSub ≤ 64 * (2 : ℝ) ^ ((m : ℝ) * (68014084520000000000000000000000000000000000000000000000000000000000000000000000000000000000000001 / 10 ^ 98)))
    (hsrc : srcW ≤ (2 : ℝ) ^ (Λ * (1 - 799647887 / 2500000000)))
    (htgt : tgtW ≤ (2 : ℝ) ^ Λ)
    (hlS : labS ≤ (2 : ℝ) ^ (Λ * (20647941 / 2500000000)))
    (hlT : labT ≤ (2 : ℝ) ^ (Λ * (2994981 / 1000000000)))
    (hD : D ≤ (2 : ℝ) ^ (Λ * (432668837 / 2500000000)))
    (hJ : CJ0 * labS ≤ (SL + 1) * (nSub + srcW)) (hR : CR0 * labT ≤ n + tgtW)
    (hμ : μ ≤ n ^ 2) (_hSL0 : 0 ≤ SL) (hSub0 : 0 ≤ nSub) (hsrc0 : 0 ≤ srcW) (_htgt0 : 0 ≤ tgtW)
    (hlT0 : 0 ≤ labT) (hn0 : 0 ≤ n) :
    CJ0 * labS ≤ 130 * (2 : ℝ) ^ (M : ℝ) * sr2h2lnP m (799647887 / 2500000000 + 68014084520000000000000000000000000000000000000000000000000000000000000000000000000000000000000001 / 10 ^ 98) ∧
    ((2 : ℝ) ^ Lr + CR0) * labT ≤ 4 * (2 : ℝ) ^ (M : ℝ) * sr2h2lnP m 1 ∧
    labS ≤ (2 : ℝ) ^ (M : ℝ) * sr2h2lnP m (20647941 / 2500000000) ∧
    D ≤ (2 : ℝ) ^ (M : ℝ) * sr2h2lnP m (432668837 / 2500000000) ∧
    n + q + 1 ≤ 19 * sr2h2lnP m 1 ∧
    1 / (2 : ℝ) ^ (Lr * (1 - 33 / 6250)) ≤ 2 * sr2h2lnP m (-(199401 / 200000 * (1 - 33 / 6250))) ∧
    μ ≤ 4 * sr2h2lnP m 2 ∧
    n / q ≤ 4 * sr2h2lnP m (1 - 799647887 / 2500000000) := by
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg _
  set P := sr2h2lnP m
  have hP0 : ∀ r, 0 < P r := sr2h2ln_P_pos m
  have hPmul : ∀ a b, P a * P b = P (a + b) := sr2h2ln_P_mul m
  have h2M : (1 : ℝ) ≤ (2 : ℝ) ^ (M : ℝ) := sr2h2mu_one_le hM0
  set K := (2 : ℝ) ^ (M : ℝ)
  have hΛP : ∀ r : ℝ, 0 ≤ r → r ≤ 1 → (2 : ℝ) ^ (Λ * r) ≤ K * P r := by
    intro r hr hr1
    have h1 : (2 : ℝ) ^ (Λ * r) ≤ (2 : ℝ) ^ ((M : ℝ) * r) * P r := by
      simp only [P, sr2h2lnP]; rw [sr2h2mu_mul]; exact sr2h2mu_mono (sr2h2mu_Wexp hΛ hr)
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ (hP0 r).le)
    apply sr2h2mu_mono
    calc (M : ℝ) * r ≤ M * 1 := mul_le_mul_of_nonneg_left hr1 hM0
      _ = M := mul_one _
  have hP1 : (2 : ℝ) ^ (m : ℝ) = P 1 := by simp only [P, sr2h2lnP, mul_one]
  have hn' : n ≤ 2 * P 1 := by rw [← hP1]; exact hn
  have hlT' : labT ≤ K * P (2994981 / 1000000000) := hlT.trans (hΛP _ (by norm_num) (by norm_num))
  have htgt' : tgtW ≤ K * P 1 := by
    refine htgt.trans ?_
    have := hΛP 1 (by norm_num) le_rfl; simp only [mul_one] at this; exact this
  have hsrc' : srcW ≤ K * P (68014084520000000000000000000000000000000000000000000000000000000000000000000000000000000000000001 / 10 ^ 98) := by
    refine hsrc.trans ((hΛP _ (by norm_num) (by norm_num)).trans ?_)
    exact mul_le_mul_of_nonneg_left (sr2h2ln_P_mono m (by norm_num)) (by positivity)
  have hSL' : SL ≤ P (799647887 / 2500000000) := hSL
  have hSub' : nSub ≤ 64 * P (68014084520000000000000000000000000000000000000000000000000000000000000000000000000000000000000001 / 10 ^ 98) := hSub
  refine ⟨?_, ?_, hlS.trans (hΛP _ (by norm_num) (by norm_num)),
    hD.trans (hΛP _ (by norm_num) (by norm_num)), ?_, ?_, ?_, ?_⟩
  · refine hJ.trans ?_
    have a1 : SL + 1 ≤ 2 * P (799647887 / 2500000000) := by
      have : 1 ≤ P (799647887 / 2500000000) := sr2h2mu_one_le (by positivity)
      linarith only [this, hSL']
    have a2 : nSub + srcW ≤ 65 * K * P (68014084520000000000000000000000000000000000000000000000000000000000000000000000000000000000000001 / 10 ^ 98) := by
      have h1 := mul_le_mul_of_nonneg_right h2M (hP0 (68014084520000000000000000000000000000000000000000000000000000000000000000000000000000000000000001 / 10 ^ 98)).le
      rw [one_mul] at h1
      linarith only [h1, hSub', hsrc']
    calc (SL + 1) * (nSub + srcW) ≤ (2 * P (799647887 / 2500000000)) *
          (65 * K * P (68014084520000000000000000000000000000000000000000000000000000000000000000000000000000000000000001 / 10 ^ 98)) :=
          mul_le_mul a1 a2 (by positivity) (mul_nonneg zero_le_two (hP0 _).le)
      _ = _ := by rw [← hPmul]; ring
  · have hR2 : CR0 * labT ≤ 3 * K * P 1 := by
      refine hR.trans ?_
      have h1 := mul_le_mul_of_nonneg_right h2M (hP0 1).le
      rw [one_mul] at h1
      linarith only [h1, hn', htgt']
    have htL : (2 : ℝ) ^ Lr * labT ≤ K * P 1 := by
      have a : (2 : ℝ) ^ Lr ≤ P (199401 / 200000) := by
        simp only [P, sr2h2lnP]; apply sr2h2mu_mono; linarith
      calc (2 : ℝ) ^ Lr * labT ≤ P (199401 / 200000) * (K * P (2994981 / 1000000000)) :=
            mul_le_mul a hlT' hlT0 (hP0 _).le
        _ = K * P (199401 / 200000 + 2994981 / 1000000000) := by rw [← hPmul]; ring
        _ ≤ K * P 1 := mul_le_mul_of_nonneg_left (sr2h2ln_P_mono m (by norm_num)) (by positivity)
    rw [add_mul]; linarith
  · have hq : q ≤ 16 * P 1 := hqhi.trans (mul_le_mul_of_nonneg_left
      (sr2h2ln_P_mono m (by norm_num)) (by norm_num))
    have : (1 : ℝ) ≤ P 1 := sr2h2mu_one_le (by positivity)
    linarith
  · rw [div_le_iff₀ (by positivity)]
    have e : 2 * P (-(199401 / 200000 * (1 - 33 / 6250))) * (2 : ℝ) ^ (Lr * (1 - 33 / 6250)) =
        (2 : ℝ) ^ (1 + ((m : ℝ) * (-(199401 / 200000 * (1 - 33 / 6250))) + Lr * (1 - 33 / 6250))) := by
      simp only [P, sr2h2lnP]
      rw [← sr2h2mu_mul, ← sr2h2mu_mul, Real.rpow_one]; ring
    rw [e]
    apply sr2h2mu_one_le
    nlinarith
  · refine hμ.trans ?_
    have : n ^ 2 ≤ (2 * P 1) ^ 2 := pow_le_pow_left₀ hn0 hn' 2
    refine this.trans (le_of_eq ?_)
    rw [mul_pow, sq (P 1), hPmul]; norm_num
  · have hq0 : 0 < q := lt_of_lt_of_le (by positivity) hqlo
    rw [div_le_iff₀ hq0]
    have hq' : P (799647887 / 2500000000) / 2 ≤ q := by
      refine le_trans (le_of_eq ?_) hqlo
      simp only [P, sr2h2lnP]; rw [Real.rpow_sub (by norm_num), Real.rpow_one]
    calc n ≤ 2 * P 1 := hn'
      _ = 4 * P (1 - 799647887 / 2500000000) * (P (799647887 / 2500000000) / 2) := by
          rw [show 4 * P (1 - 799647887 / 2500000000) * (P (799647887 / 2500000000) / 2) =
            2 * (P (1 - 799647887 / 2500000000) * P (799647887 / 2500000000)) by ring, hPmul]
          norm_num
      _ ≤ 4 * P (1 - 799647887 / 2500000000) * q :=
          mul_le_mul_of_nonneg_left hq' (mul_nonneg (by norm_num) (hP0 _).le)

section Terms

variable {m M : ℕ} {Lr labS labT CJ0 CR0 μ D Qn nq : ℝ}

/-- Term (a): non-tail probes, `Q·An·2·ST·D`. -/
theorem sr2h2ln_an
    (h1 : CJ0 * labS ≤ 130 * (2 : ℝ) ^ (M : ℝ) * sr2h2lnP m (799647887 / 2500000000 + 68014084520000000000000000000000000000000000000000000000000000000000000000000000000000000000000001 / 10 ^ 98))
    (h2 : ((2 : ℝ) ^ Lr + CR0) * labT ≤ 4 * (2 : ℝ) ^ (M : ℝ) * sr2h2lnP m 1)
    (h3 : labS ≤ (2 : ℝ) ^ (M : ℝ) * sr2h2lnP m (20647941 / 2500000000))
    (h4 : D ≤ (2 : ℝ) ^ (M : ℝ) * sr2h2lnP m (432668837 / 2500000000))
    (h5 : Qn ≤ 19 * sr2h2lnP m 1)
    (h6 : 1 / (2 : ℝ) ^ (Lr * (1 - 33 / 6250)) ≤ 2 * sr2h2lnP m (-(199401 / 200000 * (1 - 33 / 6250))))
    (hS0 : 0 ≤ labS) (hT0 : 0 ≤ labT) (hJ0 : 0 ≤ CJ0) (hR0 : 0 ≤ CR0) (hD0 : 0 ≤ D) (hQ0 : 0 ≤ Qn) :
    Qn * (2 * (2 * CJ0 / (2 : ℝ) ^ (Lr * (1 - 33 / 6250)) + 1) * ((2 : ℝ) ^ Lr + CR0) *
        (2 * (labS * labT) * D)) ≤
      158384 * ((2 : ℝ) ^ (M : ℝ)) ^ 3 * sr2h2lnP m (11 / 5) := by
  set P := sr2h2lnP m
  set K := (2 : ℝ) ^ (M : ℝ)
  have hK : 0 ≤ K := by positivity
  have hP0 : ∀ r, 0 ≤ P r := fun r => (sr2h2ln_P_pos m r).le
  set ita := 1 / (2 : ℝ) ^ (Lr * (1 - 33 / 6250))
  have hita : 0 ≤ ita := by positivity
  set W := ((2 : ℝ) ^ Lr + CR0) * labT
  have hW0 : 0 ≤ W := by positivity
  have e : Qn * (2 * (2 * CJ0 / (2 : ℝ) ^ (Lr * (1 - 33 / 6250)) + 1) * ((2 : ℝ) ^ Lr + CR0) *
      (2 * (labS * labT) * D)) = 4 * Qn * D * (2 * (CJ0 * labS) * W * ita + W * labS) := by
    simp only [W, ita]; field_simp; ring
  rw [e]
  have t1 : 2 * (CJ0 * labS) * W * ita ≤ 2 * (130 * K * P (799647887 / 2500000000 + 68014084520000000000000000000000000000000000000000000000000000000000000000000000000000000000000001 / 10 ^ 98)) *
      (4 * K * P 1) * (2 * P (-(199401 / 200000 * (1 - 33 / 6250)))) := by
    gcongr <;> (simp only [P, K, sr2h2lnP]; positivity)
  have t2 : W * labS ≤ (4 * K * P 1) * (K * P (20647941 / 2500000000)) := by
    gcongr <;> (simp only [P, K, sr2h2lnP]; positivity)
  have hin : 2 * (CJ0 * labS) * W * ita + W * labS ≤ 2084 * (K * K) * P (51 / 50) := by
    have a : 2 * (130 * K * P (799647887 / 2500000000 + 68014084520000000000000000000000000000000000000000000000000000000000000000000000000000000000000001 / 10 ^ 98)) * (4 * K * P 1) *
        (2 * P (-(199401 / 200000 * (1 - 33 / 6250)))) ≤ 2080 * (K * K) * P (51 / 50) := by
      have : P (799647887 / 2500000000 + 68014084520000000000000000000000000000000000000000000000000000000000000000000000000000000000000001 / 10 ^ 98) * P 1 *
          P (-(199401 / 200000 * (1 - 33 / 6250))) ≤ P (51 / 50) := by
        rw [sr2h2ln_P_mul, sr2h2ln_P_mul]; exact sr2h2ln_P_mono m (by norm_num)
      nlinarith [mul_nonneg hK hK]
    have b : (4 * K * P 1) * (K * P (20647941 / 2500000000)) ≤ 4 * (K * K) * P (51 / 50) := by
      have : P 1 * P (20647941 / 2500000000) ≤ P (51 / 50) := by
        rw [sr2h2ln_P_mul]; exact sr2h2ln_P_mono m (by norm_num)
      nlinarith [mul_nonneg hK hK]
    linarith
  have hin0 : 0 ≤ 2 * (CJ0 * labS) * W * ita + W * labS := by positivity
  calc 4 * Qn * D * (2 * (CJ0 * labS) * W * ita + W * labS)
      ≤ 4 * (19 * P 1) * (K * P (432668837 / 2500000000)) * (2084 * (K * K) * P (51 / 50)) := by
        gcongr <;> (simp only [P, K, sr2h2lnP]; positivity)
    _ = 158384 * K ^ 3 * (P 1 * P (432668837 / 2500000000) * P (51 / 50)) := by ring
    _ ≤ 158384 * K ^ 3 * P (11 / 5) := by
        rw [sr2h2ln_P_mul, sr2h2ln_P_mul]
        exact mul_le_mul_of_nonneg_left (sr2h2ln_P_mono m (by norm_num))
          (mul_nonneg (by norm_num) (pow_nonneg hK 3))

/-- Term (b): tail probes of one class, `Q·At·28·ST·Bq`. -/
theorem sr2h2ln_at {u g Bq : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hL0 : 0 ≤ Lr) (hLm : Lr ≤ m)
    (hLlo : (199401 / 200000 : ℝ) * m - 1 ≤ Lr)
    (h1 : CJ0 * labS ≤ 130 * (2 : ℝ) ^ (M : ℝ) * sr2h2lnP m (799647887 / 2500000000 + 68014084520000000000000000000000000000000000000000000000000000000000000000000000000000000000000001 / 10 ^ 98))
    (h2 : ((2 : ℝ) ^ Lr + CR0) * labT ≤ 4 * (2 : ℝ) ^ (M : ℝ) * sr2h2lnP m 1)
    (h5 : Qn ≤ 19 * sr2h2lnP m 1)
    (hBq : Bq ≤ 3 * (2 : ℝ) ^ ((7 / 10 ^ 93 : ℝ) * (m + M)) *
      (2 : ℝ) ^ (-((1 - 1 / 10 ^ 92 : ℝ) * g * m)))
    (hS0 : 0 ≤ labS) (hT0 : 0 ≤ labT) (hJ0 : 0 ≤ CJ0) (hR0 : 0 ≤ CR0) (hQ0 : 0 ≤ Qn)
    (hBq0 : 0 ≤ Bq) :
    Qn * (2 * CJ0 * ((2 : ℝ) ^ (Lr * (1 + 1 / 10 ^ 7)) + CR0) *
        (2 : ℝ) ^ (-((1 - u) * Lr * (79 / 250)))) *
        (28 * (labS * labT) * Bq) ≤
      3319680 * ((2 : ℝ) ^ (M : ℝ)) ^ 3 * sr2h2lnP m (2 + (799647887 / 2500000000 + 68014084520000000000000000000000000000000000000000000000000000000000000000000000000000000000000001 / 10 ^ 98) -
        199401 / 200000 * (1 - u) * (79 / 250) + (7 / 10 ^ 93 - (1 - 1 / 10 ^ 92) * g) +
        1 / 10 ^ 7) := by
  set P := sr2h2lnP m
  set K := (2 : ℝ) ^ (M : ℝ)
  have hK : 0 ≤ K := by positivity
  have hP0 : ∀ r, 0 ≤ P r := fun r => (sr2h2ln_P_pos m r).le
  have hc : (2 : ℝ) ^ (-((1 - u) * Lr * (79 / 250))) ≤ 2 * P (-(199401 / 200000 * (1 - u) * (79 / 250))) := by
    have e : 2 * P (-(199401 / 200000 * (1 - u) * (79 / 250))) =
        (2 : ℝ) ^ (1 + (m : ℝ) * (-(199401 / 200000 * (1 - u) * (79 / 250)))) := by
      simp only [P, sr2h2lnP]; rw [← sr2h2mu_mul, Real.rpow_one]
    rw [e]; apply sr2h2mu_mono
    have : (1 - u) * ((199401 / 200000 : ℝ) * m - 1) ≤ (1 - u) * Lr :=
      mul_le_mul_of_nonneg_left hLlo (by linarith)
    nlinarith
  have hBq' : Bq ≤ 3 * K * P (7 / 10 ^ 93 - (1 - 1 / 10 ^ 92) * g) := by
    refine hBq.trans ?_
    calc 3 * (2 : ℝ) ^ ((7 / 10 ^ 93 : ℝ) * (m + M)) * (2 : ℝ) ^ (-((1 - 1 / 10 ^ 92 : ℝ) * g * m))
        = 3 * (2 : ℝ) ^ ((7 / 10 ^ 93 : ℝ) * (m + M) + -((1 - 1 / 10 ^ 92 : ℝ) * g * m)) := by
          rw [mul_assoc, sr2h2mu_mul]
      _ ≤ 3 * (2 : ℝ) ^ ((M : ℝ) + (m : ℝ) * (7 / 10 ^ 93 - (1 - 1 / 10 ^ 92) * g)) :=
          mul_le_mul_of_nonneg_left (sr2h2mu_mono sr2h2mu_Bexp) (by norm_num)
      _ = 3 * K * P (7 / 10 ^ 93 - (1 - 1 / 10 ^ 92) * g) := by
          simp only [K, P, sr2h2lnP]; rw [mul_assoc, sr2h2mu_mul]
  set c := (2 : ℝ) ^ (-((1 - u) * Lr * (79 / 250)))
  have hc0 : 0 ≤ c := by positivity
  have hεP : (2 : ℝ) ^ (Lr * (1 / 10 ^ 7)) ≤ P (1 / 10 ^ 7) := by
    simp only [P, sr2h2lnP]; apply sr2h2mu_mono; nlinarith
  have hε1 : (1 : ℝ) ≤ (2 : ℝ) ^ (Lr * (1 / 10 ^ 7)) := sr2h2mu_one_le (by positivity)
  have hW2 : ((2 : ℝ) ^ (Lr * (1 + 1 / 10 ^ 7)) + CR0) * labT ≤ 4 * K * P (1 + 1 / 10 ^ 7) := by
    have e1 : (2 : ℝ) ^ (Lr * (1 + 1 / 10 ^ 7)) = (2 : ℝ) ^ Lr * (2 : ℝ) ^ (Lr * (1 / 10 ^ 7)) := by
      rw [mul_add, mul_one, Real.rpow_add (by norm_num)]
    set B := (2 : ℝ) ^ (Lr * (1 / 10 ^ 7))
    set A := (2 : ℝ) ^ Lr
    have hA0 : 0 ≤ A := by positivity
    have h1 : (A * B + CR0) * labT ≤ B * ((A + CR0) * labT) := by
      have : A * B + CR0 ≤ B * (A + CR0) := by nlinarith
      calc (A * B + CR0) * labT ≤ (B * (A + CR0)) * labT := mul_le_mul_of_nonneg_right this hT0
        _ = _ := by ring
    have h4 : (0 : ℝ) ≤ (A + CR0) * labT := by positivity
    rw [e1]
    calc (A * B + CR0) * labT ≤ B * ((A + CR0) * labT) := h1
      _ ≤ P (1 / 10 ^ 7) * (4 * K * P 1) := mul_le_mul hεP h2 h4 (hP0 _)
      _ = 4 * K * P (1 + 1 / 10 ^ 7) := by
        have h : P (1 / 10 ^ 7) * P 1 = P (1 / 10 ^ 7 + 1) := sr2h2ln_P_mul m _ _
        rw [show (1 : ℝ) + 1 / 10 ^ 7 = 1 / 10 ^ 7 + 1 by ring, ← h]; ring
  set W := ((2 : ℝ) ^ (Lr * (1 + 1 / 10 ^ 7)) + CR0) * labT
  have e : Qn * (2 * CJ0 * ((2 : ℝ) ^ (Lr * (1 + 1 / 10 ^ 7)) + CR0) * c) * (28 * (labS * labT) * Bq) =
      56 * Qn * (CJ0 * labS) * W * c * Bq := by simp only [W]; ring
  rw [e]
  calc 56 * Qn * (CJ0 * labS) * W * c * Bq
      ≤ 56 * (19 * P 1) * (130 * K * P (799647887 / 2500000000 + 68014084520000000000000000000000000000000000000000000000000000000000000000000000000000000000000001 / 10 ^ 98)) *
          (4 * K * P (1 + 1 / 10 ^ 7)) * (2 * P (-(199401 / 200000 * (1 - u) * (79 / 250)))) *
          (3 * K * P (7 / 10 ^ 93 - (1 - 1 / 10 ^ 92) * g)) := by
        gcongr <;> (simp only [P, K, sr2h2lnP]; positivity)
    _ = 3319680 * K ^ 3 * (P 1 * P (799647887 / 2500000000 + 68014084520000000000000000000000000000000000000000000000000000000000000000000000000000000000000001 / 10 ^ 98) * P (1 + 1 / 10 ^ 7) *
          P (-(199401 / 200000 * (1 - u) * (79 / 250))) * P (7 / 10 ^ 93 - (1 - 1 / 10 ^ 92) * g)) := by
        ring
    _ = _ := by
        rw [sr2h2ln_P_mul, sr2h2ln_P_mul, sr2h2ln_P_mul, sr2h2ln_P_mul]
        congr 2; ring

/-- Term (c): masses over the row-chunk cap, `Q·8·μ·D/ta`. -/
theorem sr2h2ln_mu
    (h4 : D ≤ (2 : ℝ) ^ (M : ℝ) * sr2h2lnP m (432668837 / 2500000000))
    (h5 : Qn ≤ 19 * sr2h2lnP m 1)
    (h6 : 1 / (2 : ℝ) ^ (Lr * (1 - 33 / 6250)) ≤ 2 * sr2h2lnP m (-(199401 / 200000 * (1 - 33 / 6250))))
    (h7 : μ ≤ 4 * sr2h2lnP m 2) (hμ0 : 0 ≤ μ) (hD0 : 0 ≤ D) (hQ0 : 0 ≤ Qn) :
    Qn * (8 * μ * D / (2 : ℝ) ^ (Lr * (1 - 33 / 6250))) ≤
      1216 * (2 : ℝ) ^ (M : ℝ) * sr2h2lnP m (11 / 5) := by
  set P := sr2h2lnP m
  set K := (2 : ℝ) ^ (M : ℝ)
  have hK : 0 ≤ K := by positivity
  have hP0 : ∀ r, 0 ≤ P r := fun r => (sr2h2ln_P_pos m r).le
  have e : Qn * (8 * μ * D / (2 : ℝ) ^ (Lr * (1 - 33 / 6250))) =
      8 * Qn * μ * D * (1 / (2 : ℝ) ^ (Lr * (1 - 33 / 6250))) := by ring
  rw [e]
  calc 8 * Qn * μ * D * (1 / (2 : ℝ) ^ (Lr * (1 - 33 / 6250)))
      ≤ 8 * (19 * P 1) * (4 * P 2) * (K * P (432668837 / 2500000000)) *
          (2 * P (-(199401 / 200000 * (1 - 33 / 6250)))) := by
        gcongr <;> (simp only [P, K, sr2h2lnP]; positivity)
    _ = 1216 * K * (P 1 * P 2 * P (432668837 / 2500000000) * P (-(199401 / 200000 * (1 - 33 / 6250)))) := by
        ring
    _ ≤ 1216 * K * P (11 / 5) := by
        rw [sr2h2ln_P_mul, sr2h2ln_P_mul, sr2h2ln_P_mul]
        exact mul_le_mul_of_nonneg_left (sr2h2ln_P_mono m (by norm_num)) (mul_nonneg (by norm_num) hK)

/-- Term (d): the piece masses and the tail `Iw`, `(1 + n/q)·μ·D`. -/
theorem sr2h2ln_iw
    (h4 : D ≤ (2 : ℝ) ^ (M : ℝ) * sr2h2lnP m (432668837 / 2500000000))
    (h7 : μ ≤ 4 * sr2h2lnP m 2) (h8 : nq ≤ 4 * sr2h2lnP m (1 - 799647887 / 2500000000))
    (hμ0 : 0 ≤ μ) (hD0 : 0 ≤ D) (hnq0 : 0 ≤ nq) :
    (1 + nq) * (μ * D) ≤
      20 * (2 : ℝ) ^ (M : ℝ) * sr2h2lnP m (3 - 799647887 / 2500000000 + 432668837 / 2500000000) := by
  set P := sr2h2lnP m
  set K := (2 : ℝ) ^ (M : ℝ)
  have hK : 0 ≤ K := by positivity
  have hP0 : ∀ r, 0 ≤ P r := fun r => (sr2h2ln_P_pos m r).le
  have h1 : (1 : ℝ) ≤ P (1 - 799647887 / 2500000000) := sr2h2mu_one_le (by
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg _; positivity)
  calc (1 + nq) * (μ * D) ≤ (5 * P (1 - 799647887 / 2500000000)) *
        ((4 * P 2) * (K * P (432668837 / 2500000000))) := by
        apply mul_le_mul (by linarith) (mul_le_mul h7 h4 hD0 (mul_nonneg (by norm_num) (hP0 _)))
          (mul_nonneg hμ0 hD0) (mul_nonneg (by norm_num) (hP0 _))
    _ = 20 * K * (P (1 - 799647887 / 2500000000) * P 2 * P (432668837 / 2500000000)) := by ring
    _ = _ := by rw [sr2h2ln_P_mul, sr2h2ln_P_mul]; congr 2; ring

end Terms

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
# W21 box ↔ geometry identities, part 1 (ModSr2CapGeomId)

* `sr2GI_form`, `sr2GI_gRat`: for `gs = attachB (formGroups ax τ₀ τ₁ τ₂) bs` with
  `groupsWF gs`, the ratio `gRat (gs.getD i (0, [])) C u k` is the quotient of the actual forms
  of `formGroups` at `z = C.zpt u`.
* Atoms at a point `z : ℕ → ℝ`: `sr2GI_S z i = S_i(z)`, `sr2GI_T z i = T_i(z)`, `sr2GI_E z = E(z)`,
  `sr2GI_D z = δ(z)` (the checker's forms evaluated at `z`).
* `Sr2GIAt s t e S T E δ`: the abstract relation `s = S/δ`, `t = T/δ`, `e = E/δ`, `T = 2S − E`,
  `ΣS − E = 2δ` (all atoms positive), and `sr2GI_at`: it holds at every `z > 0` for the
  contact-era `s_i = fs z₀ z₁ z₂ z_i`, `e = Σ s − 2`, `t_i = 2 s_i − e`.
* Identities of groups 1, 2, 4 (scales `B_i`, upper sides, `e`, `t`, `X`, `L`) and the mass
  facts for `μ_k ∝ t_k (τ_i + τ_j)`.
-/

namespace APSPResearch
namespace Modular

open Classical

section Sr2GI

/-! ## §1. Extracting the forms of a group -/

theorem sr2GI_zip_getD_fst {α β : Type} (l : List α) (m : List β)
    (h : (l.zip m).length = l.length) (k : ℕ) (d : α) (b : β) :
    ((l.zip m).getD k (d, b)).1 = l.getD k d := by
  induction l generalizing m k with
  | nil => simp
  | cons a l ih =>
    cases m with
    | nil => simp at h
    | cons b' m =>
      cases k with
      | zero => simp
      | succ k =>
        simp only [List.zip_cons_cons, List.getD_cons_succ]
        exact ih m (by simpa using h) k

theorem sr2GI_attach_getD (gs0 : List (ℕ × List Ck.E)) (bs : List (List ℕ)) (i : ℕ)
    (h : i < (Sr2Cap.attachB gs0 bs).length) :
    (Sr2Cap.attachB gs0 bs).getD i (0, []) =
      ((gs0.getD i (0, [])).1, List.zip (gs0.getD i (0, [])).2 (bs.getD i [])) := by
  unfold Sr2Cap.attachB at *
  induction gs0 generalizing bs i with
  | nil => simp at h
  | cons g gs ih =>
    cases bs with
    | nil => simp at h
    | cons b bs =>
      cases i with
      | zero => simp
      | succ i =>
        simp only [List.zipWith_cons_cons, List.getD_cons_succ]
        exact ih bs i (by simpa using h)

/-- The `k`-th form of group `i` of `formGroups`. -/
def sr2GI_fg (ax : Sr2Cap.Axes) (τ0 τ1 τ2 : ℤ) (i k : ℕ) : Ck.E :=
  ((Sr2Cap.formGroups ax τ0 τ1 τ2).getD i (0, [])).2.getD k (Ck.E.const 0)

theorem sr2GI_fg_len (ax : Sr2Cap.Axes) (τ0 τ1 τ2 : ℤ) :
    (Sr2Cap.formGroups ax τ0 τ1 τ2).map (fun g => g.2.length) = [2, 4, 9, 6, 2, 2, 2, 2] := rfl

theorem sr2GI_form {ax : Sr2Cap.Axes} {τ0 τ1 τ2 : ℤ} {gs : List (ℕ × List Sr2Cap.FT)}
    {bs : List (List ℕ)} (hwf : Sr2Cap.groupsWF gs = true)
    (hgs : gs = Sr2Cap.attachB (Sr2Cap.formGroups ax τ0 τ1 τ2) bs) (i k : ℕ) (hi : i < 8) :
    ((gs.getD i (0, [])).2.getD k (Ck.E.const 0, 0)).1 = sr2GI_fg ax τ0 τ1 τ2 i k := by
  simp only [Sr2Cap.groupsWF, Bool.and_eq_true, beq_iff_eq] at hwf
  obtain ⟨⟨hl, hm⟩, -⟩ := hwf
  have hil : i < gs.length := by rw [hl]; exact hi
  have hg := sr2GI_attach_getD (Sr2Cap.formGroups ax τ0 τ1 τ2) bs i (hgs ▸ hil)
  rw [← hgs] at hg
  rw [hg]
  have hlen : (List.zip ((Sr2Cap.formGroups ax τ0 τ1 τ2).getD i (0, [])).2 (bs.getD i [])).length =
      ((Sr2Cap.formGroups ax τ0 τ1 τ2).getD i (0, [])).2.length := by
    have e1 : (gs.map (fun g => g.2.length)).getD i 0 = (gs.getD i (0, [])).2.length := by
      rw [List.getD_eq_getElem _ _ (by simpa using hil), List.getD_eq_getElem _ _ hil]
      simp
    have e2 : ((Sr2Cap.formGroups ax τ0 τ1 τ2).map (fun g => g.2.length)).getD i 0 =
        ((Sr2Cap.formGroups ax τ0 τ1 τ2).getD i (0, [])).2.length := by
      have hi' : i < (Sr2Cap.formGroups ax τ0 τ1 τ2).length := hi
      rw [List.getD_eq_getElem _ _ (by simpa using hi'), List.getD_eq_getElem _ _ hi']
      simp
    rw [hm, hg] at e1
    rw [sr2GI_fg_len] at e2
    rw [← e1, ← e2]
  exact sr2GI_zip_getD_fst _ _ hlen k _ _

/-- `gRat` of a group of `gs` is the quotient of the forms of `formGroups` at `z = C.zpt u`. -/
theorem sr2GI_gRat {ax : Sr2Cap.Axes} {τ0 τ1 τ2 : ℤ} {gs : List (ℕ × List Sr2Cap.FT)}
    {bs : List (List ℕ)} (hwf : Sr2Cap.groupsWF gs = true)
    (hgs : gs = Sr2Cap.attachB (Sr2Cap.formGroups ax τ0 τ1 τ2) bs) (i k : ℕ) (hi : i < 8)
    (C : Sr2Cap.Cone3) (u : ℕ → ℝ) :
    Sr2Cap.gRat (gs.getD i (0, [])) C u k =
      (sr2GI_fg ax τ0 τ1 τ2 i (k + 1)).eval (C.zpt u) /
        (sr2GI_fg ax τ0 τ1 τ2 i 0).eval (C.zpt u) := by
  unfold Sr2Cap.gRat Sr2Cap.gDen
  rw [sr2GI_form hwf hgs i (k + 1) hi, sr2GI_form hwf hgs i 0 hi]

/-! ## §2. Atoms at a point -/

/-- `S_i(z) = tot·z_i·(tot − z_i)`. -/
noncomputable def sr2GI_S (z : ℕ → ℝ) (i : Fin 3) : ℝ := (Sr2Cap.fS (i : ℕ)).eval z
/-- `T_i(z) = 2S_i − E`. -/
noncomputable def sr2GI_T (z : ℕ → ℝ) (i : Fin 3) : ℝ := (Sr2Cap.fT (i : ℕ)).eval z
/-- `E(z) = 2 z₀ z₁ z₂`. -/
noncomputable def sr2GI_E (z : ℕ → ℝ) : ℝ := Sr2Cap.fE.eval z
/-- `δ(z) = (tot − z₀)(tot − z₁)(tot − z₂)`. -/
noncomputable def sr2GI_D (z : ℕ → ℝ) : ℝ := Sr2Cap.fDelta.eval z

theorem sr2GI_S_eq (z : ℕ → ℝ) (i : Fin 3) :
    sr2GI_S z i = (z 0 + z 1 + z 2) * z i * (z 0 + z 1 + z 2 - z i) := by
  simp [sr2GI_S, Sr2Cap.fS, Sr2Cap.fTot, Sr2Cap.eMul, Sr2Cap.eSub, Sr2Cap.eSum3, Sr2Cap.eZ,
    Ck.E.eval]

theorem sr2GI_E_eq (z : ℕ → ℝ) : sr2GI_E z = 2 * z 0 * z 1 * z 2 := by
  simp [sr2GI_E, Sr2Cap.fE, Sr2Cap.eMul, Sr2Cap.eSc, Sr2Cap.eZ, Ck.E.eval]

theorem sr2GI_D_eq (z : ℕ → ℝ) :
    sr2GI_D z = (z 1 + z 2) * (z 0 + z 2) * (z 0 + z 1) := by
  simp only [sr2GI_D, Sr2Cap.fDelta, Sr2Cap.fTot, Sr2Cap.eMul, Sr2Cap.eSub, Sr2Cap.eSum3,
    Sr2Cap.eZ, Ck.E.eval]
  ring

theorem sr2GI_T_eq (z : ℕ → ℝ) (i : Fin 3) :
    sr2GI_T z i = 2 * sr2GI_S z i - sr2GI_E z := by
  simp [sr2GI_T, sr2GI_S, sr2GI_E, Sr2Cap.fT, Sr2Cap.eSub, Sr2Cap.eSc, Ck.E.eval]

theorem sr2GI_sum (z : ℕ → ℝ) :
    sr2GI_S z 0 + sr2GI_S z 1 + sr2GI_S z 2 - sr2GI_E z = 2 * sr2GI_D z := by
  simp only [sr2GI_S_eq, sr2GI_E_eq, sr2GI_D_eq]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two]
  ring

/-! ## §3. The abstract relation -/

/-- `s = S/δ`, `t = T/δ`, `e = E/δ` with `T = 2S − E`, `ΣS − E = 2δ` and positive atoms. -/
structure Sr2GIAt (s t : Fin 3 → ℝ) (e : ℝ) (S T : Fin 3 → ℝ) (E δ : ℝ) : Prop where
  δpos : 0 < δ
  Epos : 0 < E
  Spos : ∀ i, 0 < S i
  Tpos : ∀ i, 0 < T i
  hs : ∀ i, s i = S i / δ
  ht : ∀ i, t i = T i / δ
  he : e = E / δ
  hT : ∀ i, T i = 2 * S i - E
  hsum : S 0 + S 1 + S 2 - E = 2 * δ

/-- The contact-era upper sides at `z` (`sr_simplex_facts`). -/
noncomputable def sr2GI_s (z : ℕ → ℝ) : Fin 3 → ℝ :=
  ![fs (z 0) (z 1) (z 2) (z 0), fs (z 0) (z 1) (z 2) (z 1), fs (z 0) (z 1) (z 2) (z 2)]
noncomputable def sr2GI_e (z : ℕ → ℝ) : ℝ := sr2GI_s z 0 + sr2GI_s z 1 + sr2GI_s z 2 - 2
noncomputable def sr2GI_t (z : ℕ → ℝ) : Fin 3 → ℝ := fun k => 2 * sr2GI_s z k - sr2GI_e z

theorem sr2GI_s_eq (z : ℕ → ℝ) (i : Fin 3) : sr2GI_s z i = sr2GI_S z i / sr2GI_D z := by
  have hD : fDelta (z 0) (z 1) (z 2) = sr2GI_D z := by
    rw [sr2GI_D_eq]; unfold fDelta fZ; ring
  fin_cases i <;>
  · simp only [sr2GI_s, fs, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, hD]
    congr 1
    rw [sr2GI_S_eq]; unfold Modular.fS fZ
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Fin.isValue]
    ring

/-- **The relation holds at every positive point.** -/
theorem sr2GI_at (z : ℕ → ℝ) (hz0 : 0 < z 0) (hz1 : 0 < z 1) (hz2 : 0 < z 2) :
    Sr2GIAt (sr2GI_s z) (sr2GI_t z) (sr2GI_e z) (sr2GI_S z) (sr2GI_T z) (sr2GI_E z)
      (sr2GI_D z) := by
  have hD : 0 < sr2GI_D z := by rw [sr2GI_D_eq]; positivity
  have hE : 0 < sr2GI_E z := by rw [sr2GI_E_eq]; positivity
  have hS : ∀ i, 0 < sr2GI_S z i := by
    intro i; rw [sr2GI_S_eq]
    fin_cases i <;> simp <;> nlinarith [mul_pos hz0 hz1, mul_pos hz1 hz2, mul_pos hz0 hz2,
      mul_pos (mul_pos hz0 hz1) hz2]
  have hsum := sr2GI_sum z
  have he : sr2GI_e z = sr2GI_E z / sr2GI_D z := by
    unfold sr2GI_e; rw [sr2GI_s_eq, sr2GI_s_eq, sr2GI_s_eq]
    field_simp; linarith
  have hT : ∀ i, sr2GI_T z i = 2 * sr2GI_S z i - sr2GI_E z := sr2GI_T_eq z
  refine ⟨hD, hE, hS, ?_, sr2GI_s_eq z, ?_, he, hT, hsum⟩
  · intro i; rw [hT, sr2GI_S_eq, sr2GI_E_eq]
    fin_cases i <;> simp <;> nlinarith [mul_pos hz0 hz1, mul_pos hz1 hz2, mul_pos hz0 hz2,
      mul_pos (mul_pos hz0 hz1) hz2, mul_pos (mul_pos hz0 hz0) hz1, mul_pos (mul_pos hz0 hz0) hz2,
      mul_pos (mul_pos hz1 hz1) hz0, mul_pos (mul_pos hz1 hz1) hz2,
      mul_pos (mul_pos hz2 hz2) hz0, mul_pos (mul_pos hz2 hz2) hz1]
  · intro i; unfold sr2GI_t; rw [sr2GI_s_eq, he, hT]; field_simp

end Sr2GI

end Modular
end APSPResearch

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
# Part W (binary-search variant): the lower bound of a sorted list (`ModSr2Hub2PlanQCoreFRamWBsLbw`)

Prefix `sr2h2qcfwbs`. `sr2h2qcfwbsLbw l x` = the number of leading entries `< x`; for a sorted list this is the count of all entries `< x`.
-/

namespace APSPResearch.Modular.SharedRows

/-- The length of the longest prefix of entries `< x`. -/
def sr2h2qcfwbsLbw : List ℕ → ℕ → ℕ
  | [], _ => 0
  | a :: l, x => if a < x then sr2h2qcfwbsLbw l x + 1 else 0

theorem sr2h2qcfwbsLbw_le (l : List ℕ) (x : ℕ) : sr2h2qcfwbsLbw l x ≤ l.length := by
  induction l with
  | nil => simp [sr2h2qcfwbsLbw]
  | cons a l ih =>
    unfold sr2h2qcfwbsLbw
    split_ifs <;> simp <;> omega

theorem sr2h2qcfwbsLbw_lt (l : List ℕ) (x : ℕ) {u : ℕ} (hu : u < sr2h2qcfwbsLbw l x) :
    l.getD u 0 < x := by
  induction l generalizing u with
  | nil => simp [sr2h2qcfwbsLbw] at hu
  | cons a l ih =>
    unfold sr2h2qcfwbsLbw at hu
    split_ifs at hu with h
    · cases u with
      | zero => simpa using h
      | succ u => simpa using ih (by omega)
    · omega

theorem sr2h2qcfwbsLbw_ge {l : List ℕ} (hs : l.Pairwise (· ≤ ·)) (x : ℕ) {u : ℕ}
    (hu : sr2h2qcfwbsLbw l x ≤ u) (hul : u < l.length) : x ≤ l.getD u 0 := by
  induction l generalizing u with
  | nil => simp at hul
  | cons a l ih =>
    rw [List.pairwise_cons] at hs
    unfold sr2h2qcfwbsLbw at hu
    split_ifs at hu with h
    · cases u with
      | zero => omega
      | succ u =>
        simp only [List.getD_cons_succ]
        exact ih hs.2 (by omega) (by simpa using hul)
    · have hxa : x ≤ a := by omega
      cases u with
      | zero => simpa using hxa
      | succ u =>
        have hmem : l.getD u 0 ∈ l := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using hul)]
          exact List.getElem_mem _
        have := hs.1 _ hmem
        simp only [List.getD_cons_succ]
        omega

theorem sr2h2qcfwbsLbw_mono (l : List ℕ) {x y : ℕ} (hxy : x ≤ y) :
    sr2h2qcfwbsLbw l x ≤ sr2h2qcfwbsLbw l y := by
  induction l with
  | nil => simp [sr2h2qcfwbsLbw]
  | cons a l ih =>
    unfold sr2h2qcfwbsLbw
    split_ifs <;> omega

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Hub planner core, stage F RAM, part W: pure list facts (`ModSr2Hub2PlanQCoreFRamWMath`)

Prefix `sr2h2qcfw2`. The incidences of a row in column order (`j' < J`, `en (cs[j'])`) are a permutation of the incidences in
name order (`j < n`, `en j`, `j ∈ cs`, `j' = cs.idxOf j`): this is the swap between the spec (`sr2h2rIncM`, per column) and
the procedure (per layer, along the cell run of names).
-/

namespace APSPResearch.Modular.SharedRows

theorem sr2h2qcfw2_perm_idx (cs : List ℕ) (hnd : cs.Nodup) (n : ℕ)
    (hlt : ∀ j ∈ cs, j < n) (en : ℕ → Bool) :
    List.Perm ((List.range cs.length).filter (fun j' => en (cs.getD j' 0)))
      (((List.range n).filter (fun j => en j && decide (j ∈ cs))).map cs.idxOf) := by
  have n1 : ((List.range cs.length).filter (fun j' => en (cs.getD j' 0))).Nodup :=
    (List.nodup_range).filter _
  have n2 : (((List.range n).filter (fun j => en j && decide (j ∈ cs))).map cs.idxOf).Nodup := by
    refine List.Nodup.map_on ?_ ((List.nodup_range).filter _)
    intro a ha b hb hab
    simp only [List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at ha hb
    have := congrArg (fun i => cs.getD i 0) hab
    rwa [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_idxOf ha.2.2, List.getElem?_idxOf hb.2.2] at this
  refine (List.perm_ext_iff_of_nodup n1 n2).2 fun j' => ?_
  · simp only [List.mem_filter, List.mem_map, List.mem_range, Bool.and_eq_true,
      decide_eq_true_eq]
    constructor
    · rintro ⟨hj', hen⟩
      refine ⟨cs.getD j' 0, ⟨?_, ?_, ?_⟩, ?_⟩
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj']; exact hlt _ (List.getElem_mem _)
      · exact hen
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj']; exact List.getElem_mem _
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj']
        exact List.Nodup.idxOf_getElem hnd _ hj'
    · rintro ⟨j, ⟨hjn, hen, hjc⟩, rfl⟩
      have hl : cs.idxOf j < cs.length := List.idxOf_lt_length_of_mem hjc
      refine ⟨hl, ?_⟩
      rw [List.getD_eq_getElem?_getD, List.getElem?_idxOf hjc]
      simpa using hen

theorem sr2h2qcfw2_perm_core {X : Type*} (cs : List ℕ) (hnd : cs.Nodup) (n : ℕ)
    (hlt : ∀ j ∈ cs, j < n) (en : ℕ → Bool) (f : ℕ → X) :
    List.Perm (((List.range cs.length).filter (fun j' => en (cs.getD j' 0))).map f)
      (((List.range n).filter (fun j => en j && decide (j ∈ cs))).map (fun j => f (cs.idxOf j))) := by
  have := (sr2h2qcfw2_perm_idx cs hnd n hlt en).map f
  rwa [List.map_map] at this

end APSPResearch.Modular.SharedRows

end
end

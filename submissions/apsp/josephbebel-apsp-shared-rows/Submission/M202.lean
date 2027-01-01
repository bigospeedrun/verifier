module

public import Submission.M20
public import Submission.M25
public meta import Submission.M8
set_option autoImplicit true
set_option maxHeartbeats 800000


section

@[expose] public section


/-!
# W20 (part 1): spectral forms and the box enclosure of the cap checker (ModSr2CapForms)

* An interval `I : SrIval` encloses a real `x` iff `I.lo ≤ x·10^14 ≤ I.hi` (`SrIval.mem`).
  `need` failures (Python `Refine`) become `none`/`false`.
* Coefficients on a subtriangle are computed by Kronecker substitution (`kNum`), not by
  iterated `split_ij` (whose lazy kernel evaluation doubles in cost with every level). The
  coefficient multiset, hence every ratio bound, is exactly Python's.

## What `boxAt` certifies (for W21)

Let `C` be the cone of a node (`Cone3.root` refined by `Cone3.child`) and `boxAt gs C = some B`
with `gs = formGroups ax s0 s1 s2`. For every `u ≥ 0, u ≠ 0` put `z = Σ_v u_v V_v` (a point of the
subtriangle). Every group of `gs` is `(d, den :: values)`, all coefficients of `den(z(u))` (as a
polynomial in `u`) are positive and each value `v` has `ratioHull v den d C = some I`,
so `den(z) > 0` and `I.mem (v(z)/den(z))`.

| field | ratio at `z` |
|---|---|
| `C`   | point `-(lo of slack/den)`, an upper bound for `−slack/den` |
| `B i` | `scales i / scales 0` |
| `s i` | `S_i / S_1` (`S_1/S_1 = 1` is checked exactly) |
| `e`   | `E/S_1`, `t i = T_i / S_1`, `X = (S_0 − S_2)/S_1` |
| `hd`  | `(a0+2a1−a2, −(a0+2a1+a2), a2+2a1−a0)/(4 a1)` |
| `pd`  | `p − a·hd` with `p = (2δ(T2+T0), 2δ(T0−T2), −2δ(T2+T0))/(4a1)` and `a ∈ g2 δ/(hform T1)` |
| `L`   | `E·T0T1T2 / (δ² S_1²)` |
| `h`   | `hform / (16 E a1²)` |
| `R`   | `u − a²·h` with `u ∈ δ² A1 / (4 E T0T1T2 a1)` |

and `enclose` checks `C, e, L, h, R, B_i > 0`, `S_1/S_1 = 1` exactly and `s_i > e` (lower ends).
-/

namespace APSPResearch
namespace Modular
namespace Sr2Cap

open SrIval

/-! ## §1. Interval helpers (Python class `I`) -/

/-- The point interval `[x, x]` (raw ticks). -/
def pt (x : ℤ) : SrIval := ⟨x, x⟩

/-- Python `I(n)` for an integer `n`. -/
def ofI (n : ℤ) : SrIval := ⟨n * srTick, n * srTick⟩

/-- Python `I(a)/b` for integers `a` and `b > 0` (`= I(Q(a,b))`). -/
def ofQ (a b : ℤ) : SrIval := ⟨srFloorDiv (a * srTick) b, srCeilDiv (a * srTick) b⟩

/-- Python `I + int`. -/
def addI (I : SrIval) (n : ℤ) : SrIval := ⟨I.lo + n * srTick, I.hi + n * srTick⟩

/-- Python `int - I`. -/
def isub (n : ℤ) (I : SrIval) : SrIval := ⟨n * srTick - I.hi, n * srTick - I.lo⟩

/-- Python `I / int` for a positive integer literal. -/
def divN (I : SrIval) (b : ℤ) : SrIval := ⟨srFloorDiv I.lo b, srCeilDiv I.hi b⟩

/-- Python `positive_max(a, b, …)`: the point `max(0, max his)`. -/
def posMaxL (l : List SrIval) : SrIval := pt (l.foldl (fun m I => max m I.hi) 0)

/-- Python `min_lo(a, b, …)`. -/
def minLo (a : SrIval) (l : List SrIval) : SrIval := pt (l.foldl (fun m I => min m I.lo) a.lo)

/-- `π < 22/7` as an interval (`PI_HI`). -/
def piHi : SrIval := ofQ 22 7

/-- The clipping cut `.724` (`CUT`). -/
def cutI : SrIval := ofQ 724 1000

/-! ## §2. The spectral forms as expressions (`forms(axes, scales)`)

The forms are `Ck.E` trees in the variables `var 0, var 1, var 2` = `z0, z1, z2`; `E.eval` gives
their meaning in any commutative ring. -/

open Ck

def eK (c : ℤ) : E := .const c
def eZ (i : ℕ) : E := .var i
def eAdd (a b : E) : E := .add a b
def eSub (a b : E) : E := .sub a b
def eMul (a b : E) : E := .mul a b
def eSq (a : E) : E := .mul a a
/-- `k · a`. -/
def eSc (k : ℤ) (a : E) : E := .mul (.const k) a
def eSum3 (a b c : E) : E := .add (.add a b) c

/-- Primitive integer axes `(l, w, r, m, d, p, c)` (Python `primitive([*axes, 1])`, so the
original rational axes are these divided by `c`). -/
structure Axes where
  l : ℤ
  w : ℤ
  r : ℤ
  m : ℤ
  d : ℤ
  p : ℤ
  c : ℤ
  deriving Repr, DecidableEq

/-- Support and array checks of `forms`. -/
def Axes.ok (a : Axes) : Bool :=
  decide (0 < a.d) && decide (a.d < min a.r a.m) && decide (a.r ≤ a.l) && decide (a.m ≤ a.w) &&
  decide (a.w ≤ min a.l a.c) && decide (max (a.l + a.w) (max (a.w + a.c) (a.l + a.c)) ≤ a.p)

/-- `tot = z0+z1+z2`. -/
def fTot : E := eSum3 (eZ 0) (eZ 1) (eZ 2)
/-- `δ = (tot−z0)(tot−z1)(tot−z2)`. -/
def fDelta : E := eMul (eMul (eSub fTot (eZ 0)) (eSub fTot (eZ 1))) (eSub fTot (eZ 2))
/-- `S_i = tot·z_i·(tot − z_i)`. -/
def fS (i : ℕ) : E := eMul (eMul fTot (eZ i)) (eSub fTot (eZ i))
/-- `E = 2 z0 z1 z2`. -/
def fE : E := eMul (eMul (eSc 2 (eZ 0)) (eZ 1)) (eZ 2)
/-- `T_i = 2S_i − E`. -/
def fT (i : ℕ) : E := eSub (eSc 2 (fS i)) fE
/-- `T0T1T2`. -/
def fTriples : E := eMul (eMul (fT 0) (fT 1)) (fT 2)
/-- `A_k = 4S_k²T_iT_j − E T_k (T_i+T_j)²` for cyclic `(k,i,j)`. -/
def fA (k i j : ℕ) : E :=
  eSub (eMul (eMul (eSc 4 (eSq (fS k))) (fT i)) (fT j)) (eMul (eMul fE (fT k)) (eSq (eAdd (fT i) (fT j))))
def fA0 : E := fA 0 1 2
def fA1 : E := fA 1 2 0
def fA2 : E := fA 2 0 1
/-- `hform = 2T0A0 + 2T2A2 − T1A1`. -/
def fH : E := eSub (eAdd (eMul (eSc 2 (fT 0)) fA0) (eMul (eSc 2 (fT 2)) fA2)) (eMul (fT 1) fA1)
/-- `g2 = 2(T2A2 − T0A0)`. -/
def fG2 : E := eSc 2 (eSub (eMul (fT 2) fA2) (eMul (fT 0) fA0))
def fa0 : E := eMul (fT 1) (fT 2)
def fa1 : E := eMul (fT 0) (fT 2)
def fa2 : E := eMul (fT 0) (fT 1)

/-- `J = 2pδ − Σ b_i S_i` with `b = (2c, 2w−m, 2l−r−d)`. -/
def fJ (ax : Axes) : E :=
  eSub (eSc (2 * ax.p) fDelta)
    (eSum3 (eSc (2 * ax.c) (fS 0)) (eSc (2 * ax.w - ax.m) (fS 1)) (eSc (2 * ax.l - ax.r - ax.d) (fS 2)))

/-- `[den, slack]` of group 0: `slack = J²H·T0T1T2·m0m1m2 − V·G`, `den = G·E·T0T1T2·s0²`. -/
def fSlackDen (ax : Axes) (s0 s1 s2 : ℤ) : E × E :=
  let m0 := s1 + s2; let m1 := s2 + s0; let m2 := s0 + s1
  let g0 := ax.r + ax.m - ax.d; let g1 := ax.r + ax.d; let g2 := ax.m
  let H := eSum3 (eSc m0 (fT 0)) (eSc m1 (fT 1)) (eSc m2 (fT 2))
  -- CYCLIC (k,i,j) = (0,1,2), (1,2,0), (2,0,1)
  let G := eSum3 (eSc (g0 ^ 2 * m1 * m2) (eMul (fT 1) (fT 2)))
    (eSc (g1 ^ 2 * m2 * m0) (eMul (fT 2) (fT 0))) (eSc (g2 ^ 2 * m0 * m1) (eMul (fT 0) (fT 1)))
  let q := s0 * s1 + s1 * s2 + s2 * s0
  let V := eSub (eSum3 (eSc (m1 * m2) (eMul (eMul (fT 1) (fT 2)) (eSq (fS 0))))
      (eSc (m2 * m0) (eMul (eMul (fT 2) (fT 0)) (eSq (fS 1))))
      (eSc (m0 * m1) (eMul (eMul (fT 0) (fT 1)) (eSq (fS 2)))))
    (eSc q (eMul fE fTriples))
  let lhs := eMul (eMul (eSq (fJ ax)) H) (eSc (m0 * m1 * m2) fTriples)
  (eMul G (eSc (s0 ^ 2) (eMul fE fTriples)), eSub lhs (eMul V G))

/-- The eight groups of `forms(axes, scales)` as `(degree, den :: values)`:

0. `[den, slack]` (18; Python stores `(slack, den)` and calls `bound(slack, den)`);
1. `[s0, s0, s1, s2]` (0);
2. `[S1, S0, S1, S2, E, T0, T1, T2, S0−S2]` (3);
3. `[4a1, a0+2a1−a2, −(a0+2a1+a2), a2+2a1−a0, 2δ(T2+T0), 2δ(T0−T2)]` (6);
4. `[δ²S1², E·T0T1T2]` (12);
5. `[16E a1², hform]` (15);
6. `[4E·T0T1T2·a1, δ²A1]` (18);
7. `[hform·T1, g2·δ]` (18).

Here `mass k = s_i + s_j` for cyclic `(k,i,j)`, `g = (r+m−d, r+d, m)`, `H = Σ mass_i T_i`,
`G = Σ_cyc g_k² mass_i mass_j T_i T_j`, `q = Σ_cyc s_i s_j`,
`V = Σ_cyc mass_i mass_j T_i T_j S_k² − q·E·T0T1T2`, `a0 = T1T2, a1 = T0T2, a2 = T0T1`. -/
def formGroups (ax : Axes) (s0 s1 s2 : ℤ) : List (ℕ × List E) :=
  let sd := fSlackDen ax s0 s1 s2
  [ (18, [sd.1, sd.2]),
    (0, [eK s0, eK s0, eK s1, eK s2]),
    (3, [fS 1, fS 0, fS 1, fS 2, fE, fT 0, fT 1, fT 2, eSub (fS 0) (fS 2)]),
    (6, [eSc 4 fa1, eSub (eAdd fa0 (eSc 2 fa1)) fa2, eSc (-1) (eAdd (eAdd fa0 (eSc 2 fa1)) fa2),
         eSub (eAdd fa2 (eSc 2 fa1)) fa0,
         eMul (eSc 2 fDelta) (eAdd (fT 2) (fT 0)), eMul (eSc 2 fDelta) (eSub (fT 0) (fT 2))]),
    (12, [eMul (eSq fDelta) (eSq (fS 1)), eMul fE fTriples]),
    (15, [eMul (eSc 16 fE) (eSq fa1), fH]),
    (18, [eMul (eSc 4 (eMul fE fTriples)) fa1, eMul (eSq fDelta) fA1]),
    (18, [eMul fH (fT 1), eMul fG2 fDelta]) ]

/-! ## §3. Cones and Kronecker coefficients

A cone is the triple of its vertices in the original coordinates (natural numbers).

`kNum (e, b1) d V` encodes the coefficients of the homogeneous degree-`d` polynomial
`u ↦ e(Σ_v u_v V_v)`, listed by the monomials `u0^a u1^b u2^(d−a−b)` with `a` outer, `b` inner and
`a + b ≤ d` (Python `keys(d)` order), by evaluating at the Kronecker point
`u = (K^(d+1), K, 1)`, `K = 2^W`, `2^(W−1) > ℓ¹`-bound, and reading balanced base-`K` digits (`ratioHull`, `nonnegAt`). -/

/-- A point with natural coordinates. -/
structure Vx where
  x : ℕ
  y : ℕ
  z : ℕ
  deriving Repr, DecidableEq

def Vx.get (v : Vx) : ℕ → ℕ
  | 0 => v.x
  | 1 => v.y
  | _ => v.z

def Vx.add (v w : Vx) : Vx := ⟨v.x + w.x, v.y + w.y, v.z + w.z⟩
def Vx.dbl (v : Vx) : Vx := ⟨2 * v.x, 2 * v.y, 2 * v.z⟩

/-- A cone `(V_0, V_1, V_2)`. -/
structure Cone3 where
  v0 : Vx
  v1 : Vx
  v2 : Vx
  deriving Repr, DecidableEq

def Cone3.root : Cone3 := ⟨⟨1, 0, 0⟩, ⟨0, 1, 0⟩, ⟨0, 0, 1⟩⟩

def Cone3.vert (C : Cone3) : ℕ → Vx
  | 0 => C.v0
  | 1 => C.v1
  | _ => C.v2

/-- Python `restrict(·, i, j)`: vertex `j` becomes `V_i + V_j`, the others are doubled. -/
def Cone3.child (C : Cone3) (i j : ℕ) : Cone3 :=
  let w (k : ℕ) : Vx := if k = j then (C.vert i).add (C.vert j) else (C.vert k).dbl
  ⟨w 0, w 1, w 2⟩

/-- `ℓ¹` norm of the coordinate `z_k = Σ_v u_v V_{v,k}`. -/
def Cone3.colSum (C : Cone3) (k : ℕ) : ℕ := C.v0.get k + C.v1.get k + C.v2.get k

/-- The Kronecker point `z_k = V_{0,k} K^(d+1) + V_{1,k} K + V_{2,k}`. -/
def Cone3.kpt (C : Cone3) (K d : ℕ) (k : ℕ) : ℤ :=
  ((C.v0.get k * K ^ (d + 1) + C.v1.get k * K + C.v2.get k : ℕ) : ℤ)

/-! ## §4. The box (`enclose`) -/

structure Box where
  C : SrIval
  B0 : SrIval
  B1 : SrIval
  B2 : SrIval
  s0 : SrIval
  s1 : SrIval
  s2 : SrIval
  t0 : SrIval
  t1 : SrIval
  t2 : SrIval
  e : SrIval
  X : SrIval
  h : SrIval
  R : SrIval
  hd0 : SrIval
  hd1 : SrIval
  hd2 : SrIval
  pd0 : SrIval
  pd1 : SrIval
  pd2 : SrIval
  L : SrIval
  deriving Repr, DecidableEq

/-- A form with its precomputed `ℓ¹`-bound base `b1 = e.bnd (fun _ => 1)` (checked once per
tree by `groupsWF`). -/
abbrev FT := E × ℕ

/-- The largest column sum of the cone (`ℓ¹` bound of every `z_k`). -/
def Cone3.maxCol (C : Cone3) : ℕ := max (C.colSum 0) (max (C.colSum 1) (C.colSum 2))

/-- The Kronecker number of `e` (degree `d`, bound base `b1`) on the cone `C`: `(W, M)` with
`K = 2^W`, `2^(W−1) > b1·m^d ≥ ℓ¹` of the coefficients (`m = C.maxCol`), and
`M = e(kpt) + Σ_{p < (d+1)²} 2^(W−1) K^p ≥ 0`, so that the coefficient of `u0^a u1^b u2^(d−a−b)`
is the base-`K` digit of `M` at position `a(d+1)+b` minus `2^(W−1)`. -/
def kNum (f : FT) (d : ℕ) (C : Cone3) : ℕ × ℕ :=
  let W := Nat.log2 (f.2 * C.maxCol ^ d) + 2
  let K := 2 ^ W
  let bias : ℕ := 2 ^ (W - 1) * ((K ^ ((d + 1) * (d + 1)) - 1) / (K - 1))
  (W, (f.1.evalZ (C.kpt K d) + bias).toNat)

/-- `⌊T·(x−hx)/(y−hy)⌋, ⌈T·(x−hx)/(y−hy)⌉` for raw digits with `y > hy` (`T = 10^14`), using
only natural-number operations (Python `TICK*a//b`, `-((-TICK*a)//b)`). -/
def ratTick (hx hy x y : ℕ) : ℤ × ℤ :=
  let b := Nat.sub y hy
  if Nat.ble hx x then
    let n := Nat.mul 100000000000000 (Nat.sub x hx)
    (Int.ofNat (Nat.div n b), Int.ofNat (Nat.div (Nat.add n (Nat.sub b 1)) b))
  else
    let n := Nat.mul 100000000000000 (Nat.sub hx x)
    (Int.negOfNat (Nat.div (Nat.add n (Nat.sub b 1)) b), Int.negOfNat (Nat.div n b))

/-- The valid digit positions `f = a(d+1) + b` (`a + b ≤ d`) of a degree-`d` form. -/
def validPos (d : ℕ) : List ℕ :=
  (List.range ((d + 1) * (d + 1))).filter (fun f => f / (d + 1) + f % (d + 1) ≤ d)

/-- The base-`2^W` digit of `M` at position `f` (`m = 2^W − 1`). -/
def digit (W m M f : ℕ) : ℕ := Nat.land (Nat.shiftRight M (W * f)) m

/-- The hull of the digit-ratio enclosures over the positions `fs`; `none` if `fs` is empty or
some denominator digit is `≤ hd` (a nonpositive coefficient). -/
def hullList (Wn Wd mn md hn hd Mn Md : ℕ) : List ℕ → Option (ℤ × ℤ)
  | [] => none
  | f :: fs =>
    let y := digit Wd md Md f
    if Nat.blt hd y then
      let r := ratTick hn hd (digit Wn mn Mn f) y
      match fs with
      | [] => some r
      | _ :: _ =>
        match hullList Wn Wd mn md hn hd Mn Md fs with
        | some (lo, hi) => some (min r.1 lo, max r.2 hi)
        | none => none
    else none

/-- Python `bound(num, den)` on the cone `C`: the hull of the ratios of corresponding
coefficients of `num(z(u))` and `den(z(u))` (degree `d`), all `den` coefficients positive. -/
def ratioHull (num den : FT) (d : ℕ) (C : Cone3) : Option SrIval :=
  let (Wn, Mn) := kNum num d C
  let (Wd, Md) := kNum den d C
  match hullList Wn Wd (2 ^ Wn - 1) (2 ^ Wd - 1) (2 ^ (Wn - 1)) (2 ^ (Wd - 1)) Mn Md
    (validPos d) with
  | some (lo, hi) => some ⟨lo, hi⟩
  | none => none

/-- Every coefficient of `e(z(u))` (degree `d`) on the cone `C` is `≥ 0`. -/
def nonnegAt (e : FT) (d : ℕ) (C : Cone3) : Bool :=
  let (W, M) := kNum e d C
  (validPos d).all fun f => Nat.ble (2 ^ (W - 1)) (digit W (2 ^ W - 1) M f)

/-- Ratio enclosures of one group `(d, den :: values)` on the cone `C`. -/
def rowB (C : Cone3) : ℕ × List FT → Option (List SrIval)
  | (_, []) => none
  | (d, den :: vals) => vals.mapM (fun v => ratioHull v den d C)

/-- Python `enclose(restrict(…))`: the box on the cone `C`. -/
def boxAt (gs : List (ℕ × List FT)) (C : Cone3) : Option Box :=
  match gs with
  | [g0, g1, g2, g3, g4, g5, g6, g7] =>
    match rowB C g0, rowB C g1, rowB C g2, rowB C g3, rowB C g4, rowB C g5, rowB C g6, rowB C g7 with
    | some [sl], some [B0, B1, B2], some [s0, S, s2, e, t0, t1, t2, X],
      some [h0, h1, h2, p0, p1], some [L], some [h], some [u], some [a] =>
      let C := pt (-sl.lo)
      let pd0 := sub p0 (mul a h0)
      let pd1 := sub p1 (mul a h1)
      let pd2 := sub (neg p0) (mul a h2)
      let R := sub u (mul (sq a) h)
      if 0 < C.lo && 0 < e.lo && 0 < L.lo && 0 < h.lo && 0 < R.lo &&
          0 < B0.lo && 0 < B1.lo && 0 < B2.lo &&
          S.lo == srTick && S.hi == srTick && e.hi < min s0.lo (min S.lo s2.lo) then
        some ⟨C, B0, B1, B2, s0, S, s2, t0, t1, t2, e, X, h, R, h0, h1, h2, pd0, pd1, pd2, L⟩
      else none
    | _, _, _, _, _, _, _, _ => none
  | _ => none

/-- Python's ordinary-triangle test on the cone `C`: every coefficient of `slack` is `≥ 0`. -/
def ordinaryAt (gs : List (ℕ × List FT)) (C : Cone3) : Bool :=
  match gs with
  | (d, [_, slack]) :: _ => nonnegAt slack d C
  | _ => false

/-- Python `forms(axes, scales)` checks: positive scales, axes support and `J ≥ 0`
coefficientwise on the whole triangle. -/
def formsOK (ax : Axes) (s0 s1 s2 : ℤ) : Bool :=
  ax.ok && decide (0 < s0) && decide (0 < s1) && decide (0 < s2) &&
  (fJ ax).hdeg == some 3 && nonnegAt (fJ ax, (fJ ax).bnd (fun _ => 1)) 3 Cone3.root


/-- Attach the bound bases `bs` to the forms. -/
def attachB (gs : List (ℕ × List E)) (bs : List (List ℕ)) : List (ℕ × List FT) :=
  List.zipWith (fun g b => (g.1, List.zip g.2 b)) gs bs

/-- Once per tree: every form of `gs` is homogeneous of its group degree and carries its exact
bound base, and the shape (group and form counts) is that of `formGroups`. -/
def groupsWF (gs : List (ℕ × List FT)) : Bool :=
  gs.length == 8 && (gs.map (·.2.length)) == [2, 4, 9, 6, 2, 2, 2, 2] &&
  gs.all fun g => g.2.all fun f => f.1.hdeg == some g.1 && f.1.bnd (fun _ => 1) == f.2

end Sr2Cap
end Modular
end APSPResearch

end
end

section

@[expose] public section


/-!
# W20 (part 2): displacement, angular tests, corners and the dual rows (ModSr2CapMove)

The non-`edges` short-axis lift is intentionally **not** ported;
the checker fails (`none`) rather than silently accepting.
-/

namespace APSPResearch
namespace Modular
namespace Sr2Cap

open SrIval

/-- Python `UNIT`. -/
def unitZ : ℤ := 1000000000

/-- Three intervals (a Python list of length 3). -/
structure V3 where
  i0 : SrIval
  i1 : SrIval
  i2 : SrIval
  deriving Repr, DecidableEq

def V3.get (v : V3) : ℕ → SrIval
  | 0 => v.i0
  | 1 => v.i1
  | _ => v.i2

def V3.allPos (v : V3) : Bool := decide (0 < v.i0.lo) && decide (0 < v.i1.lo) && decide (0 < v.i2.lo)

/-- Python `dot(x, p)` (starting from the integer `0`). -/
def dot3 (x p : V3) : SrIval := add (add (mul x.i0 p.i0) (mul x.i1 p.i1)) (mul x.i2 p.i2)

/-- Python `sum(x, IZERO)`. -/
def sum3 (x : V3) : SrIval := add (add x.i0 x.i1) x.i2

def inv (y : SrIval) : Option SrIval := div (ofI 1) y

def Box.B (b : Box) : V3 := ⟨b.B0, b.B1, b.B2⟩
def Box.hd (b : Box) : V3 := ⟨b.hd0, b.hd1, b.hd2⟩
def Box.pd (b : Box) : V3 := ⟨b.pd0, b.pd1, b.pd2⟩
def Box.s (b : Box) : V3 := ⟨b.s0, b.s1, b.s2⟩
def Box.t (b : Box) : V3 := ⟨b.t0, b.t1, b.t2⟩

/-! ## §1. `tangent` -/

/-- Python `tangent(box, delta, points)` with `delta = [du, dv]` (thousandths). -/
def tangent (box : Box) (du dv : ℤ) (pts : List V3) : Option (Box × List V3) := do
  let u := ofQ du 1000
  let v := ofQ dv 1000
  let d0 := add (mul u box.pd0) (mul v box.hd0)
  let d1 := add (mul u box.pd1) (mul v box.hd1)
  let d2 := add (mul u box.pd2) (mul v box.hd2)
  let B0 := add box.B0 d0
  let B1 := add box.B1 d1
  let B2 := add box.B2 d2
  let w0 ← div (sub box.B0 d0) B0
  let w1 ← div (sub box.B1 d1) B1
  let w2 ← div (sub box.B2 d2) B2
  if !(decide (0 < B0.lo) && decide (0 < B1.lo) && decide (0 < B2.lo) &&
       decide (0 < w0.lo) && decide (0 < w1.lo) && decide (0 < w2.lo)) then none else
  let cap := upper (add (add box.C (mul (sq u) box.R)) (mul (sq v) box.h))
  let pts' ← pts.mapM (fun x => do
    let a ← div x.i0 w0
    let b ← div x.i1 w1
    let c ← div x.i2 w2
    pure (⟨a, b, c⟩ : V3))
  pure ({ box with B0 := B0, B1 := B1, B2 := B2, C := cap }, pts')

/-! ## §2. Affine paths (`AffinePath`, `Cap`, `Radial`, `Auxiliary`) -/

/-- Per-vertex data of an affine path. -/
structure Vert where
  U : SrIval
  T : SrIval
  A : SrIval
  Z : SrIval
  deriving Repr

/-- An `AffinePath` (with the `Cap.set_angles` constants). `aux = some limit` marks an
`Auxiliary` guide path. -/
structure Path where
  box : Box
  sign : ℤ
  step : SrIval
  slope : SrIval
  H : V3
  P : V3
  verts : List Vert
  base : V3
  left : SrIval
  right : SrIval
  factor : SrIval
  lowerB : SrIval
  alpha : SrIval
  aux : Option SrIval
  deriving Repr

/-- Python `AffinePath.rate(v) = step + v·slope`. -/
def Path.rate (p : Path) (v : SrIval) : SrIval := add p.step (mul v p.slope)

/-- Python `AffinePath.weights(v)` (the scaled masses `N(v)`). -/
def weightsOf (base hd pd : V3) (sign : ℤ) (slope v : SrIval) : V3 :=
  let k := mulInt sign slope
  ⟨add base.i0 (mul v (add hd.i0 (mul k pd.i0))),
   add base.i1 (mul v (add hd.i1 (mul k pd.i1))),
   add base.i2 (mul v (add hd.i2 (mul k pd.i2)))⟩

def Path.weights (p : Path) (v : SrIval) : V3 := weightsOf p.base p.box.hd p.box.pd p.sign p.slope v

/-- Python `AffinePath.cost(v, theta)` (without the radial credit). -/
def Path.cost (p : Path) (v theta : SrIval) : SrIval :=
  let support := posMaxL (p.verts.map fun x => add (add x.A (mul v x.Z)) (mul theta x.T))
  sub (mul p.box.C support) (mul (mul theta p.box.h) v)

/-- `Cap.set_angles` (no `sum_clip`): returns `(factor, lower, alpha)`. -/
def setAngles (box : Box) : Option (SrIval × SrIval × SrIval) := do
  let a := sub (minLo box.s0 [box.s2]) cutI
  if !(decide (srTick < 2 * a.lo)) then none else
  let q ← inv (mulInt 4 (sq a))
  let r ← sqrt (isub 1 q)
  let j := lower r
  let factor := upper (← inv j)
  let lowerB := lower (← div (mulInt 2 j) piHi)
  let alpha := lower (divN (sq j) 6)
  pure (factor, lowerB, alpha)

def setAnglesClip (box : Box) : Option (SrIval × SrIval × SrIval) := do
  let (factor, _, _) ← setAngles box
  let span := sub (add box.s0 box.s2) cutI
  if !(decide (srTick < span.lo)) then none else
  let q ← inv (sq span)
  let r ← sqrt (isub 1 q)
  let j := lower r
  let lowerB := lower (← div (mulInt 2 j) piHi)
  let alpha := lower (divN (sq j) 6)
  pure (factor, lowerB, alpha)

/-- `set_angles` with the `sum_clip` flag of the tree. -/
def setAnglesK (clip : Bool) (box : Box) : Option (SrIval × SrIval × SrIval) :=
  if clip then setAnglesClip box else setAngles box

/-- Python `AffinePath.__init__` followed by `set_angles` (`clip`: the `sum_clip` flag). -/
def mkPath (box : Box) (pts : List V3) (sign : ℤ) (step slope : SrIval) (aux : Option SrIval)
    (clip : Bool) : Option Path := do
  let H0 ← div box.hd0 box.B0
  let H1 ← div box.hd1 box.B1
  let H2 ← div box.hd2 box.B2
  let P0 ← div (mulInt sign box.pd0) box.B0
  let P1 ← div (mulInt sign box.pd1) box.B1
  let P2 ← div (mulInt sign box.pd2) box.B2
  let H : V3 := ⟨H0, H1, H2⟩
  let P : V3 := ⟨P0, P1, P2⟩
  let verts := pts.map fun x =>
    let U := dot3 x P
    let T := dot3 x H
    ({ U := U, T := T, A := add (sum3 x) (mul step U), Z := add T (mul slope U) } : Vert)
  let ss := mulInt sign step
  let base : V3 := ⟨add box.B0 (mul ss box.pd0), add box.B1 (mul ss box.pd1),
    add box.B2 (mul ss box.pd2)⟩
  let M := posMaxL [H0, H1, H2]
  let r := posMaxL [neg H0, neg H1, neg H2]
  let ends ← verts.mapM fun x => do
    let w := add box.h (mul (mul box.C M) x.Z)
    let w0 := sub box.h (mul (mul box.C r) x.Z)
    if !(decide (0 < w.lo) && decide (0 < w0.lo)) then none else
    let lo ← div (mul box.C (sub x.T (mul M x.A))) w
    let hi ← div (mul box.C (add x.T (mul r x.A))) w0
    pure (lo.lo, hi.hi)
  let low := ends.foldl (fun m e => min m e.1) 0
  let high := ends.foldl (fun m e => max m e.2) 0
  let left := pt low
  let right := pt high
  let okEnd (v : SrIval) : Bool :=
    (weightsOf base box.hd box.pd sign slope v).allPos && decide (0 < (add step (mul v slope)).lo)
  if !(okEnd left && okEnd right) then none else
  let (factor, lowerB, alpha) ← setAnglesK clip box
  pure ⟨box, sign, step, slope, H, P, verts, base, left, right, factor, lowerB, alpha, aux⟩

/-- Python `AffinePath.horizontal(ends, gamma)` for the main path; `Auxiliary.horizontal`
(`limit².lower()`) for a guide path. -/
def Path.horizontal (p : Path) (ends : List SrIval) (gamma : SrIval) : Option SrIval :=
  match p.aux with
  | some limit => some (lower (sq limit))
  | none => do
    let b := posMaxL [neg (sub p.P.i0 (mul gamma p.H.i0)), neg (sub p.P.i1 (mul gamma p.H.i1)),
      neg (sub p.P.i2 (mul gamma p.H.i2))]
    let loss (v : SrIval) : Option SrIval :=
      let support := posMaxL (p.verts.map fun x =>
        add (sub x.U (mul gamma x.T)) (mul b (add x.A (mul v x.Z))))
      div (add (mul p.box.C support) (mul (mul gamma p.box.h) v)) (p.rate v)
    let ls ← ends.mapM loss
    let d := ls.foldl (fun m I => max m I.hi) (ls.headD (pt 0)).hi
    pure (lower (mul (sub p.box.R (pt d)) p.box.L))

/-- Python `Cap.angles(f)` with `edges = True`: `(c, ratio)`. -/
def Path.angles (p : Path) (f : SrIval) : Option (SrIval × SrIval) := do
  if !(decide (0 < f.lo) && decide (f.lo ≤ srTick)) then none else
  let b := lower (mul p.lowerB (addI (divN f 6) 1))
  let limit := if 13 * srTick / 100 < p.box.X.lo then ofQ 210 1000 else ofQ 291 1000
  let rf ← sqrt f
  let c := minLo (mul rf b) [limit]
  let ratio := upper (← div p.factor b)
  pure (c, ratio)

/-- Python `Radial.boosted(guide, ends, gamma)`: `(f, credit)`; `p` is the main path and
`g` the guide (`g.aux = some limit`). -/
def Path.boosted (p g : Path) (ends : List SrIval) (gamma : SrIval) :
    Option (SrIval × SrIval) := do
  let limit ← g.aux
  let f ← p.horizontal ends gamma
  if f.lo ≤ (sq limit).hi || srTick < f.lo then pure (f, ofI 0) else
  let root := lower (← sqrt f)
  let u0 := g.step
  let Z := limit
  let rates := ends.map p.rate
  let lo := rates.foldl (fun m I => min m I.lo) (rates.headD (pt 0)).lo
  let hi := rates.foldl (fun m I => max m I.hi) (rates.headD (pt 0)).hi
  let B := mul u0 (posMaxL [sub (mul gamma p.H.i0) p.P.i0, sub (mul gamma p.H.i1) p.P.i1,
    sub (mul gamma p.H.i2) p.P.i2])
  let b := lower (divN (add B (← div u0 (pt hi))) 2)
  if srTick ≤ b.lo then pure (ofI 2, ofI 0) else
  let z := lower (add Z (← div (sub root Z) (isub 1 b)))
  if srTick < z.lo then pure (ofI 2, ofI 0) else
  let ratio := lower (isub 1 (← div Z z))
  if (isub 1 (mul (lower B) ratio)).hi ≤ 0 then pure (ofI 2, ofI 0) else
  let den0 := isub 1 (mul (lower B) ratio)
  let den := if den0.lo ≤ 0 then ofI 1 else den0
  let credit ← div (mul (mul (mul u0 ratio) (pt lo)) f) (mul p.box.L den)
  pure (lower (sq z), lower credit)

/-! ## §3. The plane and the corners (`tangent_line`, `corners(edges=True)`) -/

/-- One step of the `tangent_line` search for `plus` (`t = h + 1/den`, `den = 2^i`;
`h ← t` if the test passes). -/
def tlStep (alpha d U h : SrIval) (den : ℤ) : Option SrIval := do
  let t := add h (divN (ofI 1) den)
  let q ← div (mul (addI (mul (mulInt 3 alpha) (sq t)) 1) d) U
  let v := sub (add d (mul (mul (mulInt 2 alpha) (sq t)) t)) q
  pure (if v.hi ≤ 0 then t else h)

def tlLoop (alpha d U : SrIval) : SrIval → List ℤ → Option SrIval
  | h, [] => some h
  | h, i :: is => do tlLoop alpha d U (← tlStep alpha d U h i) is

/-- Python `tangent_line(c, U, d, gap, alpha, plus)`: `(C, D)`. -/
def tangentLine (c U d gap alpha : SrIval) (plus : Bool) : Option (SrIval × SrIval) := do
  let h ← if 0 ≤ d.lo then do
      let q ← div (mulInt 3 (sub gap (mul c d))) (isub 1 c)
      let h1 := minLo (divN (add (mulInt 4 d) q) 7) [ofQ 75 100]
      pure (pt (max 0 h1.lo))
    else if plus then tlLoop alpha d U (ofI 0) [1, 2, 4, 8, 16, 32, 64, 128]
    else pure (ofI 0)
  let a := lower (addI (mul (mulInt 3 alpha) (sq h)) 1)
  let b := upper (mul (mul (mulInt 2 alpha) (sq h)) h)
  let dU ← div d U
  let D := max (← div (add d b) a).hi dU.hi
  pure (lower (mul c a), if d.hi < 0 && !plus then dU else pt D)

/-- `F_i(x) = x(2s_i − x)/(e t_i)` of (7), with the domain check. -/
def cornerF (box : Box) (i : ℕ) (x : SrIval) : Option SrIval :=
  if 0 ≤ x.lo && 0 < (sub (box.s.get i) x).lo then
    div (mul x (sub (mulInt 2 (box.s.get i)) x)) (mul box.e (box.t.get i))
  else none

/-- The largest permitted coefficient on axis `i` at `e + z`. -/
def cornerAxis (box : Box) (i : ℕ) (z : SrIval) : Option SrIval := do
  if !(decide (0 ≤ z.lo) && decide (0 < (sub (sub (box.s.get i) box.e) z).lo)) then none else
  let q ← div (mul z (sub (sub (box.t.get i) box.e) z)) (mul box.e (box.t.get i))
  pure (lower (← div q (addI q 1)))

/-- The permitted `W_j` at the mixed point `x_i = x, x_j = e − x`, given `W_i = Wi`. -/
def cornerEdge (box : Box) (i j : ℕ) (Wi x : SrIval) : Option SrIval := do
  let e := box.e
  if !(decide (0 < x.lo) && decide (0 < (sub e x).lo)) then none else
  let ti := box.t.get i
  let tj := box.t.get j
  let a ← inv ti
  let b ← inv tj
  let c ← inv (sub e x)
  let num := sub (mul x (add a b)) (mul (mul Wi x) (add c a))
  pure (lower (← div num (addI (← div x tj) 1)))

def edgeIter (e C H0 shift : SrIval) : ℕ → SrIval → Option SrIval
  | 0, V => some V
  | n + 1, V => do edgeIter e C H0 shift n (add e (mul C (sub (← div H0 (isub 1 V)) shift)))

def cornerEdges (box : Box) (c U d C D T X p : SrIval) : Option SrIval := do
  let e := box.e
  let W1 ← cornerEdge box 0 1 (ofI 0) p
  if 0 ≤ X.hi then
    let z ← div (mul C (sub (mul D e) T)) (isub 1 (mul C D))
    pure (minLo W1 [← cornerAxis box 1 z])
  else
    let H0 := neg X
    let split := decide (0 < d.lo)
    if split && !(C.lo == c.lo && decide (D.hi < 0) && decide (srTick ≤ U.lo)) then none else
    let shift := if split then neg d else D
    let V ← edgeIter e C H0 shift 6 e
    let q := isub 1 V
    let r ← div (mul C H0) (sq q)
    if !(decide (0 < (sub q C).lo) && decide (0 < (isub 1 r).lo) && decide (0 < (sub V e).lo)) then
      none else
    if !(decide (0 ≤ (sub (sub (add (isub 1 e) (mul C shift)) C) H0).lo)) then none else
    let W1 := minLo W1 [← cornerAxis box 1 (sub V e)]
    let b0 := if split then H0 else p
    let t0 := sub V (← div (mul b0 (addI (← div C q) 1)) (isub 1 r))
    let t0 ← if split then do
        pure (minLo t0 [← div (sub (sub e H0) (mul c shift)) (isub 1 (mul c shift))])
      else pure t0
    if !(decide (0 < t0.lo) && decide (0 < (isub 1 t0).lo)) then none else
    let F0 ← cornerF box 0 b0
    let F1 ← cornerF box 1 t0
    pure (minLo W1 [isub 1 (← div (isub 1 F0) F1)])

/-- Python `corners(box, c, U, d, plus, alpha, edges=True)`: the coefficients `W`. -/
def corners (box : Box) (c U d : SrIval) (plus : Bool) (alpha : SrIval) : Option V3 := do
  let e := box.e
  let sign : ℤ := if plus then 1 else -1
  let X := mulInt sign box.X
  let (C, D) ← tangentLine c U (mulInt sign d) (sub e X) alpha plus
  let T := add X D
  if !(decide (0 < e.lo) && decide (0 < C.lo) && decide (0 < (isub 1 C).lo) &&
       decide (0 < (isub 1 D).lo) && decide (0 < (addI D 1).lo) && decide (0 < (sub e T).lo) &&
       decide (0 < (add e T).lo)) then none else
  let za ← div (mul C (sub e T)) (isub 1 C)
  let Wa ← cornerAxis box (if plus then 0 else 2) za
  let W0 := if plus then Wa else ofI 0
  let W2a := if plus then ofI 0 else Wa
  let W2b := minLo W2a [← cornerEdge box 0 2 W0 (divN (add e (mulInt sign T)) 2)]
  let BT := sub T (mul D e)
  let (W1, W2) ← if 0 < BT.lo then do
      let p ← div BT (isub 1 D)
      if plus then
        pure (minLo (ofI 0) [← cornerEdge box 0 1 W0 p], W2b)
      else
        pure (ofI 0, minLo W2b [← cornerEdge box 1 2 (ofI 0) (sub e p)])
    else do
      let p ← div (sub (mul D e) T) (addI D 1)
      if !(decide (0 < p.lo)) then none else
      if plus then
        let z ← div (mul C (sub (mul D e) T)) (isub 1 (mul C D))
        let W1 ← cornerAxis box 1 z
        pure (W1, minLo W2b [← cornerEdge box 1 2 W1 (sub e p)])
      else
        pure (← cornerEdges box c U d C D T X p, W2b)
  if !(decide (W0.hi < srTick) && decide (W1.hi < srTick) && decide (W2.hi < srTick)) then none else
  let Fc0 ← cornerF box 0 cutI
  let Fc2 ← cornerF box 2 cutI
  if !(decide (srTick ≤ (mul (isub 1 W0) Fc0).lo) && decide (srTick ≤ (mul (isub 1 W2) Fc2).lo)) then
    none else
  pure ⟨W0, W1, W2⟩

/-! ## §4. The final three rows (`planes`, `valid`, `dual`) -/

/-- Integer 3×3 matrix rows and right side (ticks). -/
structure Rows where
  m0 : ℤ × ℤ × ℤ
  m1 : ℤ × ℤ × ℤ
  m2 : ℤ × ℤ × ℤ
  r0 : ℤ
  r1 : ℤ
  r2 : ℤ
  deriving Repr

/-- One cyclic row `(k, i, j)` of `planes`: `(v_k, v_i, v_j, rhs_k)`. -/
def planeRow (Wk Wi Wj nk ni nj : SrIval) : Option (ℤ × ℤ × ℤ × ℤ) := do
  let x := add (mul (sub Wi Wk) nj) (mul (sub Wj Wk) ni)
  let vk := max (sub (isub 2 Wi) Wj).hi (← div x nk).hi
  let vj := (sub Wi Wj).hi
  let vi := (sub Wj Wi).hi
  pure (vk, vi, vj, (add (mul Wi nj) (mul Wj ni)).lo)

/-- Python `planes(n, W)`: row `k` has entries `(M_k0, M_k1, M_k2)`. -/
def planes (n W : V3) : Option Rows := do
  -- (k,i,j) = (0,1,2)
  let (a0, a1, a2, r0) ← planeRow W.i0 W.i1 W.i2 n.i0 n.i1 n.i2
  -- (k,i,j) = (1,2,0): entries (v1, v2, v0)
  let (b1, b2, b0, r1) ← planeRow W.i1 W.i2 W.i0 n.i1 n.i2 n.i0
  -- (k,i,j) = (2,0,1): entries (v2, v0, v1)
  let (c2, c0, c1, r2) ← planeRow W.i2 W.i0 W.i1 n.i2 n.i0 n.i1
  pure ⟨(a0, a1, a2), (b0, b1, b2), (c0, c1, c2), r0, r1, r2⟩

/-- Python `valid(y, M, rhs, cap, v)`: `Σ_r v_r M_rc ≤ UNIT·y_c.lo` for each column `c`,
and `Σ v_r rhs_r > UNIT·cap.hi`, for a nonnegative integer multiplier `v`. -/
def valid (y : V3) (M : Rows) (cap : SrIval) (v0 v1 v2 : ℤ) : Bool :=
  decide (0 ≤ v0) && decide (0 ≤ v1) && decide (0 ≤ v2) &&
  decide (v0 * M.m0.1 + v1 * M.m1.1 + v2 * M.m2.1 ≤ unitZ * y.i0.lo) &&
  decide (v0 * M.m0.2.1 + v1 * M.m1.2.1 + v2 * M.m2.2.1 ≤ unitZ * y.i1.lo) &&
  decide (v0 * M.m0.2.2 + v1 * M.m1.2.2 + v2 * M.m2.2.2 ≤ unitZ * y.i2.lo) &&
  decide (unitZ * cap.hi < v0 * M.r0 + v1 * M.r1 + v2 * M.r2)

/-- A dual certificate: `direct θ v` (`len 2`) or `inter θ u u'` (`len 3`). -/
inductive Spec
  | direct (theta v0 v1 v2 : ℤ)
  | inter (theta u0 u1 u2 w0 w1 w2 : ℤ)
  deriving Repr

def Spec.theta : Spec → ℤ
  | .direct t .. => t
  | .inter t .. => t

/-- Python `dual(move, ends, W, data)` for the two ends `lo, hi`, with radial `credit`
subtracted from the cost. -/
def dual (p : Path) (credit lo hi : SrIval) (W : V3) (s : Spec) : Bool :=
  let theta := ofQ s.theta unitZ
  let y : V3 := ⟨add p.box.B0 (mul theta p.box.hd0), add p.box.B1 (mul theta p.box.hd1),
    add p.box.B2 (mul theta p.box.hd2)⟩
  y.allPos &&
  let nLo := p.weights lo
  let nHi := p.weights hi
  let cLo := sub (p.cost lo theta) credit
  let cHi := sub (p.cost hi theta) credit
  match s with
  | .direct _ v0 v1 v2 =>
    (match planes nLo W with
     | some M => valid y M cLo v0 v1 v2
     | none => false) &&
    (match planes nHi W with
     | some M => valid y M cHi v0 v1 v2
     | none => false)
  | .inter _ u0 u1 u2 w0 w1 w2 =>
    match planes y W with
    | some M => valid nLo M cLo u0 u1 u2 && valid nHi M cHi w0 w1 w2
    | none => false

end Sr2Cap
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
# W20 (part 3): interval traces, sector groups and the tree walk (ModSr2CapCheck)

## Leaf semantics (what W21 must prove sound)

* plain group (`GTrace.plain t`): `checkInterval p none p.left p.right t 0`;
* radial group (`GTrace.radial gu gz side main`): with the guide
  `g = mkPath … (gu/1000) 0 (some (gz/1000))` (`0 < gu`, `0 < gz < 1000`),
  `checkInterval g none g.left g.right side 0` and
  `checkInterval p (some g) p.left p.right main 0`.

`checkInterval q guide lo hi t depth` (Python `interval`) covers the closed `v`-interval
`[lo, hi]` (enclosures of the endpoints): `split` bisects at `(lo+hi)/2`, and a leaf
`leaf4 γ thr s₋ s₊` asserts that with `f` = `q.horizontal [lo,hi] γ` (or `boosted` against
the guide, which also yields the radial credit) and `(c, ratio) = q.angles f`,
`d = thr/1000` (`thr > −325`), for **both** signs (`plus = false` uses `s₋`, `plus = true` uses
`s₊`) the corner coefficients `W = corners q.box c ratio d plus q.alpha` exist and
`dual q credit lo hi W s` holds.
`leaf1 γ` asserts `f > 1`.
-/

namespace APSPResearch
namespace Modular
namespace Sr2Cap

open SrIval Ck

/-! ## §1. Traces -/

/-- An angular interval trace (Python `interval` data). -/
inductive Trace
  | split (l r : Trace)
  | leaf1 (gamma : ℤ)
  | leaf4 (gamma thr : ℤ) (minus plus : Spec)
  /-- free split point (CERTOPT SPLIT_SPEC): split `[lo, hi]` at `cutPt lo hi k` -/
  | cut (k : ℕ) (l r : Trace)
  deriving Repr

/-- The split point of `cut k`: `lo.hi + ⌊(hi.lo − lo.hi)·k / 1024⌋` (raw ticks, a point). -/
def cutPt (lo hi : SrIval) (k : ℕ) : SrIval := pt (lo.hi + (hi.lo - lo.hi) * (k : ℤ) / 1024)

/-- A sector-group trace (Python `replay` data). -/
inductive GTrace
  | plain (t : Trace)
  | radial (gu gz : ℤ) (side main : Trace)
  deriving Repr

/-- Python `threshold_floor`. -/
def thresholdFloor : ℤ := -325

/-- The leaf test of `interval` (both signs, after `f` and the credit are known). -/
def leafOK (q : Path) (credit lo hi f : SrIval) (thr : ℤ) (sm sp : Spec) : Bool :=
  match q.angles f with
  | none => false
  | some (c, ratio) =>
    decide (thresholdFloor < thr) &&
    let d := ofQ thr 1000
    (match corners q.box c ratio d false q.alpha with
     | some W => dual q credit lo hi W sm
     | none => false) &&
    (match corners q.box c ratio d true q.alpha with
     | some W => dual q credit lo hi W sp
     | none => false)

def checkInterval (q : Path) (guide : Option Path) : SrIval → SrIval → Trace → ℕ → Bool
  | lo, hi, .split l r, depth =>
    decide (depth ≤ 16) &&
    let mid := divN (add lo hi) 2
    checkInterval q guide lo mid l (depth + 1) && checkInterval q guide mid hi r (depth + 1)
  | lo, hi, .cut k l r, depth =>
    decide (depth ≤ 16) &&
    ((decide (0 < k) && decide (k < 1024) && decide (lo.hi ≤ hi.lo)) &&
    (checkInterval q guide lo (cutPt lo hi k) l (depth + 1) &&
      checkInterval q guide (cutPt lo hi k) hi r (depth + 1)))
  | lo, hi, .leaf1 gamma, depth =>
    decide (depth ≤ 16) &&
    let fc := match guide with
      | none => (q.horizontal [lo, hi] (ofQ gamma unitZ)).map (fun f => (f, ofI 0))
      | some g => q.boosted g [lo, hi] (ofQ gamma unitZ)
    match fc with
    | some (f, _) => decide (srTick < f.lo)
    | none => false
  | lo, hi, .leaf4 gamma thr sm sp, depth =>
    decide (depth ≤ 16) &&
    let fc := match guide with
      | none => (q.horizontal [lo, hi] (ofQ gamma unitZ)).map (fun f => (f, ofI 0))
      | some g => q.boosted g [lo, hi] (ofQ gamma unitZ)
    match fc with
    | some (f, credit) => leafOK q credit lo hi f thr sm sp
    | none => false

/-! ## §2. Sector groups -/

/-- Python `region(cuts, sign, a, b)`: the cut vertices `j = a..b` and the ends. -/
def region (cuts : List ℤ) (sign : ℤ) (a b : ℕ) : List V3 :=
  let n : ℤ := cuts.length - 1
  let vertex (j : ℕ) (p : SrIval) : V3 :=
    let t := ofQ j n
    ⟨p, mul (isub 1 p) t, mul (isub 1 p) (isub 1 t)⟩
  let boundary := (List.range (b + 1 - a)).map fun k =>
    vertex (a + k) (ofQ (cuts.getD (a + k) 0) 1000)
  let ends := if sign = 1 then [vertex a (ofI 0), vertex b (ofI 0)]
    else [⟨ofI 1, ofI 0, ofI 0⟩]
  boundary ++ ends

/-- The cap parameters of one tree (`edges` settings). -/
structure Settings where
  cuts : List ℤ
  du : ℤ
  dv : ℤ
  slope0 : ℤ
  slope1 : ℤ
  sumClip : Bool
  deriving Repr

/-- Python `replay` on one sector group (`make_move` then `replay`). -/
def checkGroup (st : Settings) (box : Box) (side a b u : ℕ) (g : GTrace) : Bool :=
  let sign : ℤ := 1 - 2 * (side : ℤ)
  let slope := if side = 0 then st.slope0 else st.slope1
  match tangent box st.du st.dv (region st.cuts sign a b) with
  | none => false
  | some (sbox, pts) =>
    match mkPath sbox pts sign (ofQ u 1000) (ofQ slope 1000) none st.sumClip with
    | none => false
    | some p =>
      match g with
      | .plain t => checkInterval p none p.left p.right t 0
      | .radial gu gz side main =>
        decide (0 < gu) && decide (0 < gz) && decide (gz < 1000) &&
        match mkPath sbox pts sign (ofQ gu 1000) (ofI 0) (some (ofQ gz 1000)) st.sumClip with
        | none => false
        | some gp => checkInterval gp none gp.left gp.right side 0 &&
            checkInterval p (some gp) p.left p.right main 0

/-! ## §3. The bisection tree of the spectral triangle (`verify.walk`) -/

/-- One sector group at a node: sectors `[a, b)` with step `u` and its payload. -/
structure Item (α : Type) where
  a : ℕ
  b : ℕ
  u : ℕ
  data : α
  deriving Repr, DecidableEq

/-- A node of the price tree: `ord` (ordinary triangle), `leaf s0 s1` (the groups of both sides,
no split; Python `len(data) == 2`) or `split s0 s1 i j left right` (Python `len(data) == 6`). -/
inductive Node (α : Type)
  | ord
  | leaf (s0 s1 : List (Item α))
  | split (s0 s1 : List (Item α)) (i j : ℕ) (l r : Node α)
  deriving Repr

/-- Python `consume(todo, a, b, step)` on a list of pending sectors. -/
def consume (todo : List ℕ) (a b u : ℕ) : Option (List ℕ) :=
  if a < b && 0 < u && (List.range (b - a)).all (fun k => todo.contains (a + k)) then
    some (todo.filter fun j => !(a ≤ j && j < b))
  else none

def consumeAll (todo : List ℕ) : List (Item α) → Option (List ℕ)
  | [] => some todo
  | it :: rest => do consumeAll (← consume todo it.a it.b it.u) rest

/-- Python `verify.walk`, parameterized by the group check `gc box side item`; the forms on a
node are those of `gs` on the cone `C` (Python's iterated `restrict`). -/
def walk {α : Type} (gs : List (ℕ × List FT)) (gc : Box → ℕ → Item α → Bool) :
    Cone3 → Node α → List ℕ × List ℕ → ℕ → Bool
  | C, .ord, _, depth => decide (depth ≤ 36) && ordinaryAt gs C
  | C, .leaf s0 s1, (p0, p1), depth =>
    decide (depth ≤ 36) &&
    (match consumeAll p0 s0, consumeAll p1 s1 with
     | some t0, some t1 =>
       (if s0.isEmpty && s1.isEmpty then true else
         match boxAt gs C with
         | some box => s0.all (gc box 0) && s1.all (gc box 1)
         | none => false) &&
       t0.isEmpty && t1.isEmpty
     | _, _ => false)
  | C, .split s0 s1 i j l r, (p0, p1), depth =>
    decide (depth ≤ 36) &&
    (match consumeAll p0 s0, consumeAll p1 s1 with
     | some t0, some t1 =>
       (if s0.isEmpty && s1.isEmpty then true else
         match boxAt gs C with
         | some box => s0.all (gc box 0) && s1.all (gc box 1)
         | none => false) &&
       !(t0.isEmpty && t1.isEmpty) && decide (i < 3) && decide (j < 3) && decide (i ≠ j) &&
       walk gs gc (C.child i j) l (t0, t1) (depth + 1) &&
       walk gs gc (C.child j i) r (t0, t1) (depth + 1)
     | _, _ => false)

/-- Python `verify(axes, proof)`: cuts in `(0, 1000)`, at least two, the `forms` checks, and the
walk from the root cone with all sectors pending on both sides. -/
def verify {α : Type} (gc : Box → ℕ → Item α → Bool) (ax : Axes) (s0 s1 s2 : ℤ)
    (bs : List (List ℕ)) (cuts : List ℤ) (root : Node α) : Bool :=
  decide (2 ≤ cuts.length) && cuts.all (fun x => decide (0 < x) && decide (x < 1000)) &&
  formsOK ax s0 s1 s2 && groupsWF (attachB (formGroups ax s0 s1 s2) bs) &&
  walk (attachB (formGroups ax s0 s1 s2) bs) gc Cone3.root root
    (List.range (cuts.length - 1), List.range (cuts.length - 1)) 0


/-! ## §4. Packed streams (`List ℕ`, zigzag integers)

Grammar (all entries natural numbers; `⟨z⟩` is the zigzag code `2z` / `−2z−1`):
* spec  := `0 ⟨θ⟩ ⟨v0⟩ ⟨v1⟩ ⟨v2⟩` | `1 ⟨θ⟩ ⟨u0⟩ ⟨u1⟩ ⟨u2⟩ ⟨w0⟩ ⟨w1⟩ ⟨w2⟩`
* trace := `0 trace trace` | `1 ⟨γ⟩` | `2 ⟨γ⟩ ⟨thr⟩ spec spec` | `3 k trace trace` (`k` plain)
* group := `a b u 0 trace` | `a b u 1 gu gz trace trace`
-/

def unzz (n : ℕ) : ℤ := if n % 2 = 0 then ((n / 2 : ℕ) : ℤ) else -(((n + 1) / 2 : ℕ) : ℤ)

def parseSpec : List ℕ → Option (Spec × List ℕ)
  | 0 :: t :: v0 :: v1 :: v2 :: rest => some (.direct (unzz t) (unzz v0) (unzz v1) (unzz v2), rest)
  | 1 :: t :: u0 :: u1 :: u2 :: w0 :: w1 :: w2 :: rest =>
    some (.inter (unzz t) (unzz u0) (unzz u1) (unzz u2) (unzz w0) (unzz w1) (unzz w2), rest)
  | _ => none

def parseTrace : ℕ → List ℕ → Option (Trace × List ℕ)
  | 0, _ => none
  | _ + 1, 1 :: g :: rest => some (.leaf1 (unzz g), rest)
  | _ + 1, 2 :: g :: thr :: rest => do
    let (sm, rest) ← parseSpec rest
    let (sp, rest) ← parseSpec rest
    pure (.leaf4 (unzz g) (unzz thr) sm sp, rest)
  | fuel + 1, 0 :: rest => do
    let (l, rest) ← parseTrace fuel rest
    let (r, rest) ← parseTrace fuel rest
    pure (.split l r, rest)
  | fuel + 1, 3 :: k :: rest => do
    let (l, rest) ← parseTrace fuel rest
    let (r, rest) ← parseTrace fuel rest
    pure (.cut k l r, rest)
  | _ + 1, _ => none

/-- Parse one group `a b u kind …`. -/
def parseGroup (s : List ℕ) : Option (Item GTrace × List ℕ) :=
  match s with
  | a :: b :: u :: 0 :: rest => do
    let (t, rest) ← parseTrace 40 rest
    pure (⟨a, b, u, .plain t⟩, rest)
  | a :: b :: u :: 1 :: gu :: gz :: rest => do
    let (t1, rest) ← parseTrace 40 rest
    let (t2, rest) ← parseTrace 40 rest
    pure (⟨a, b, u, .radial gu gz t1 t2⟩, rest)
  | _ => none

/-- Parse a list of consecutive groups (until the stream is exhausted). -/
def parseGroups : ℕ → List ℕ → Option (List (Item GTrace))
  | _, [] => some []
  | 0, _ => none
  | fuel + 1, s => do
    let (g, rest) ← parseGroup s
    let gs ← parseGroups fuel rest
    pure (g :: gs)

/-- Parse `n` consecutive groups. -/
def parseGroupsN : ℕ → List ℕ → Option (List (Item GTrace) × List ℕ)
  | 0, s => some ([], s)
  | n + 1, s => do
    let (g, rest) ← parseGroup s
    let (gs, rest) ← parseGroupsN n rest
    pure (g :: gs, rest)

/-- Parse a tree: `node := 0 | 1 n0 group* n1 group* (0 | 1 i j node node)`. -/
def parseNode : ℕ → List ℕ → Option (Node GTrace × List ℕ)
  | 0, _ => none
  | _ + 1, 0 :: rest => some (.ord, rest)
  | fuel + 1, 1 :: n0 :: rest => do
    let (s0, rest) ← parseGroupsN n0 rest
    match rest with
    | n1 :: rest =>
      let (s1, rest) ← parseGroupsN n1 rest
      match rest with
      | 0 :: rest => pure (.leaf s0 s1, rest)
      | 1 :: i :: j :: rest =>
        let (l, rest) ← parseNode fuel rest
        let (r, rest) ← parseNode fuel rest
        pure (.split s0 s1 i j l r, rest)
      | _ => none
    | [] => none
  | _ + 1, _ => none

/-! ## §5. The sharded interface (skeleton + node records + group shards)

1. one **skeleton** check per tree: `skelOK gs Cone3.root skel pending0 0 = true` (structure,
   sector consumption, ordinary leaves) and `collect Cone3.root skel = recs.map NodeRec.strip`;
2. **box** checks: `NodeRec.boxOK gs r = true` for every node record `r ∈ recs`;
3. **group** checks: `GroupRec.ok st g = true` for every group record `g`, where the group
   records, stripped of their traces, list exactly the items of the node records in order
   (`recs.flatMap NodeRec.flat = grps.map GroupRec.strip`).

`walkP_of_shards` turns these into `walkP gs (GroupCertified st) Cone3.root skel pending0 0`. -/

/-- Python `verify.walk` as a proposition, with the group obligations `P box side item`. -/
def walkP (gs : List (ℕ × List FT)) (P : Box → ℕ → Item Unit → Prop) :
    Cone3 → Node Unit → List ℕ × List ℕ → ℕ → Prop
  | C, .ord, _, depth => depth ≤ 36 ∧ ordinaryAt gs C = true
  | C, .leaf s0 s1, (p0, p1), depth =>
    depth ≤ 36 ∧ ∃ t0 t1, consumeAll p0 s0 = some t0 ∧ consumeAll p1 s1 = some t1 ∧
      ((s0 ≠ [] ∨ s1 ≠ []) → ∃ box, boxAt gs C = some box ∧ (∀ it ∈ s0, P box 0 it) ∧
        (∀ it ∈ s1, P box 1 it)) ∧ t0 = [] ∧ t1 = []
  | C, .split s0 s1 i j l r, (p0, p1), depth =>
    depth ≤ 36 ∧ ∃ t0 t1, consumeAll p0 s0 = some t0 ∧ consumeAll p1 s1 = some t1 ∧
      ((s0 ≠ [] ∨ s1 ≠ []) → ∃ box, boxAt gs C = some box ∧ (∀ it ∈ s0, P box 0 it) ∧
        (∀ it ∈ s1, P box 1 it)) ∧
      ¬(t0 = [] ∧ t1 = []) ∧ i < 3 ∧ j < 3 ∧ i ≠ j ∧
      walkP gs P (C.child i j) l (t0, t1) (depth + 1) ∧
      walkP gs P (C.child j i) r (t0, t1) (depth + 1)

/-- A group is certified against `box` if some trace passes `checkGroup`. -/
def GroupCertified (st : Settings) (box : Box) (side : ℕ) (it : Item Unit) : Prop :=
  ∃ g, checkGroup st box side it.a it.b it.u g = true

/-- The skeleton check: everything of `walk` except the boxes and the groups. -/
def skelOK (gs : List (ℕ × List FT)) : Cone3 → Node Unit → List ℕ × List ℕ → ℕ → Bool
  | C, .ord, _, depth => decide (depth ≤ 36) && ordinaryAt gs C
  | _, .leaf s0 s1, (p0, p1), depth =>
    decide (depth ≤ 36) &&
    (match consumeAll p0 s0, consumeAll p1 s1 with
     | some t0, some t1 => t0.isEmpty && t1.isEmpty
     | _, _ => false)
  | C, .split s0 s1 i j l r, (p0, p1), depth =>
    decide (depth ≤ 36) &&
    (match consumeAll p0 s0, consumeAll p1 s1 with
     | some t0, some t1 =>
       !(t0.isEmpty && t1.isEmpty) && decide (i < 3) && decide (j < 3) && decide (i ≠ j) &&
       skelOK gs (C.child i j) l (t0, t1) (depth + 1) &&
       skelOK gs (C.child j i) r (t0, t1) (depth + 1)
     | _, _ => false)

/-- The node itself, if it has groups. -/
def collectHere (C : Cone3) (s0 s1 : List (Item Unit)) :
    List (Cone3 × List (Item Unit) × List (Item Unit)) :=
  if s0.isEmpty && s1.isEmpty then [] else [(C, s0, s1)]

/-- The nodes with groups, in depth-first order (node, left subtree, right subtree). -/
def collect : Cone3 → Node Unit → List (Cone3 × List (Item Unit) × List (Item Unit))
  | _, .ord => []
  | C, .leaf s0 s1 => collectHere C s0 s1
  | C, .split s0 s1 i j l r =>
    collectHere C s0 s1 ++ (collect (C.child i j) l ++ collect (C.child j i) r)

/-- A node record: its cone, its box literal and the headers of its groups. -/
structure NodeRec where
  cone : Cone3
  box : Box
  s0 : List (Item Unit)
  s1 : List (Item Unit)

def NodeRec.strip (r : NodeRec) : Cone3 × List (Item Unit) × List (Item Unit) := (r.cone, r.s0, r.s1)

/-- The box check of one node record. -/
def NodeRec.boxOK (gs : List (ℕ × List FT)) (r : NodeRec) : Bool := boxAt gs r.cone == some r.box

/-- The group headers of a node record, each with its box and side. -/
def NodeRec.flat (r : NodeRec) : List (Box × ℕ × Item Unit) :=
  r.s0.map (fun it => (r.box, 0, it)) ++ r.s1.map (fun it => (r.box, 1, it))

/-- A group record: box, side, and the group with its packed trace (`GTrace` stream:
`0 trace` or `1 gu gz trace trace`, see §4). -/
structure GroupRec where
  box : Box
  side : ℕ
  it : Item (List ℕ)

def GroupRec.strip (g : GroupRec) : Box × ℕ × Item Unit := (g.box, g.side, ⟨g.it.a, g.it.b, g.it.u, ()⟩)

/-- Parse a whole `GTrace` stream (`kind …`, nothing left over). -/
def parseGT (s : List ℕ) : Option GTrace :=
  match s with
  | 0 :: rest =>
    match parseTrace 40 rest with
    | some (t, []) => some (.plain t)
    | _ => none
  | 1 :: gu :: gz :: rest =>
    match parseTrace 40 rest with
    | some (t1, rest) =>
      match parseTrace 40 rest with
      | some (t2, []) => some (.radial gu gz t1 t2)
      | _ => none
    | none => none
  | _ => none

/-- The check of one group record. -/
def GroupRec.ok (st : Settings) (g : GroupRec) : Bool :=
  match parseGT g.it.data with
  | some t => checkGroup st g.box g.side g.it.a g.it.b g.it.u t
  | none => false

private lemma collectHere_mem {C : Cone3} {s0 s1 : List (Item Unit)} (hne : s0 ≠ [] ∨ s1 ≠ []) :
    (C, s0, s1) ∈ collectHere C s0 s1 := by
  have hb : (s0.isEmpty && s1.isEmpty) = false := by
    rcases hne with h' | h' <;> cases s0 <;> cases s1 <;> simp_all
  simp [collectHere, hb]

private lemma consumePair_cases {α : Type} {p0 p1 : List ℕ} {s0 s1 : List (Item α)} {k : List ℕ → List ℕ → Bool}
    (h : (match consumeAll p0 s0, consumeAll p1 s1 with
      | some t0, some t1 => k t0 t1
      | _, _ => false) = true) :
    ∃ t0 t1, consumeAll p0 s0 = some t0 ∧ consumeAll p1 s1 = some t1 ∧ k t0 t1 = true := by
  cases h0 : consumeAll p0 s0 with
  | none => rw [h0] at h; simp at h
  | some t0 =>
    cases h1 : consumeAll p1 s1 with
    | none => rw [h0, h1] at h; simp at h
    | some t1 => rw [h0, h1] at h; exact ⟨t0, t1, rfl, rfl, h⟩

/-- Skeleton plus node-level facts give `walkP`. -/
theorem walkP_of_skel (gs : List (ℕ × List FT)) (P : Box → ℕ → Item Unit → Prop)
    (t : Node Unit) : ∀ (C : Cone3) (p : List ℕ × List ℕ) (depth : ℕ),
    skelOK gs C t p depth = true →
    (∀ x ∈ collect C t, ∃ box, boxAt gs x.1 = some box ∧ (∀ it ∈ x.2.1, P box 0 it) ∧
      (∀ it ∈ x.2.2, P box 1 it)) →
    walkP gs P C t p depth := by
  induction t with
  | ord =>
    intro C p depth h _
    simp only [skelOK, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [walkP]
    exact h
  | leaf s0 s1 =>
    intro C p depth h hx
    obtain ⟨p0, p1⟩ := p
    simp only [skelOK, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hd, h⟩ := h
    obtain ⟨t0, t1, h0, h1, h⟩ := consumePair_cases h
    simp only [Bool.and_eq_true, List.isEmpty_iff] at h
    simp only [walkP]
    exact ⟨hd, t0, t1, h0, h1, fun hne => hx (C, s0, s1) (collectHere_mem hne), h⟩
  | split s0 s1 i j l r ihl ihr =>
    intro C p depth h hx
    obtain ⟨p0, p1⟩ := p
    simp only [skelOK, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hd, h⟩ := h
    obtain ⟨t0, t1, h0, h1, h⟩ := consumePair_cases h
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨hne, hi⟩, hj⟩, hij⟩, hl⟩, hr⟩ := h
    simp only [walkP]
    refine ⟨hd, t0, t1, h0, h1, fun hn => hx (C, s0, s1) (List.mem_append_left _ (collectHere_mem hn)),
      ?_, hi, hj, hij, ?_, ?_⟩
    · intro ⟨e0, e1⟩; subst e0; subst e1; simp at hne
    · refine ihl _ _ _ hl (fun x hxm => hx x ?_)
      exact List.mem_append_right _ (List.mem_append_left _ hxm)
    · refine ihr _ _ _ hr (fun x hxm => hx x ?_)
      exact List.mem_append_right _ (List.mem_append_right _ hxm)

/-- The sharded facts give `walkP` with certified groups. -/
theorem walkP_of_shards (st : Settings) (gs : List (ℕ × List FT)) (C : Cone3) (t : Node Unit)
    (p : List ℕ × List ℕ) (recs : List NodeRec) (grps : List GroupRec)
    (hskel : skelOK gs C t p 0 = true)
    (hcol : collect C t = recs.map NodeRec.strip)
    (hbox : ∀ r ∈ recs, r.boxOK gs = true)
    (hlink : recs.flatMap NodeRec.flat = grps.map GroupRec.strip)
    (hgrp : ∀ g ∈ grps, g.ok st = true) :
    walkP gs (GroupCertified st) C t p 0 := by
  have hcert : ∀ r ∈ recs, ∀ side it, (r.box, side, it) ∈ r.flat → GroupCertified st r.box side it := by
    intro r hr side it hmem
    have h1 : (r.box, side, it) ∈ grps.map GroupRec.strip := by
      rw [← hlink]; exact List.mem_flatMap.mpr ⟨r, hr, hmem⟩
    obtain ⟨g, hg, hgs⟩ := List.mem_map.mp h1
    have hok := hgrp g hg
    unfold GroupRec.ok at hok
    simp only [GroupRec.strip, Prod.mk.injEq] at hgs
    obtain ⟨hb, hs, hi⟩ := hgs
    cases hp : parseGT g.it.data with
    | none => rw [hp] at hok; cases hok
    | some tr =>
      rw [hp] at hok
      refine ⟨tr, ?_⟩
      rw [← hb, ← hs, ← hi]
      exact hok
  refine walkP_of_skel gs _ t C p 0 hskel (fun x hx => ?_)
  rw [hcol] at hx
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
  refine ⟨r.box, ?_, ?_, ?_⟩
  · have := hbox r hr
    simp only [NodeRec.boxOK, beq_iff_eq] at this
    exact this
  · intro it hit
    exact hcert r hr 0 it (List.mem_append_left _ (List.mem_map.mpr ⟨it, hit, rfl⟩))
  · intro it hit
    exact hcert r hr 1 it (List.mem_append_right _ (List.mem_map.mpr ⟨it, hit, rfl⟩))


/-- Everything certified for one tree: Python `verify(axes, proof)` with the groups certified
by `checkGroup`. -/
structure TreeCert (st : Settings) (ax : Axes) (s0 s1 s2 : ℤ) (bs : List (List ℕ))
    (skel : Node Unit) : Prop where
  cuts_len : 2 ≤ st.cuts.length
  cuts_range : ∀ x ∈ st.cuts, 0 < x ∧ x < 1000
  forms : formsOK ax s0 s1 s2 = true
  wf : groupsWF (attachB (formGroups ax s0 s1 s2) bs) = true
  walk : walkP (attachB (formGroups ax s0 s1 s2) bs) (GroupCertified st) Cone3.root skel
    (List.range (st.cuts.length - 1), List.range (st.cuts.length - 1)) 0


end Sr2Cap
end Modular
end APSPResearch

end
end

section

@[expose] public section


/-! # CapK (part 1): kernel-friendly signed integers and intervals

A signed integer is a pair of naturals `⟨p, n⟩` denoting `p - n` (`Zp.dec`). Every operation is
built from the GMP-accelerated kernel primitives `Nat.add/sub/mul/div/ble/blt/beq` and bare
recursors (`Bool.rec`, `Option.rec`, `List.rec`), so `decide +kernel` evaluates them without
the instance chains and `Int` constructor matches of the reference checker. Every operation is
exact: `Zp.dec` commutes with all of them, with no range conditions. -/

namespace APSPResearch.Modular.Sr2Cap.CapK

open SrIval

/-- `cond` as a bare recursor (one iota step in the kernel). -/
noncomputable def bsel {α : Sort _} (c : Bool) (t e : α) : α := @Bool.rec (fun _ => α) e t c
/-- `&&` as a bare recursor. -/
noncomputable def band (a b : Bool) : Bool := @Bool.rec (fun _ => Bool) false b a
/-- `||` as a bare recursor. -/
noncomputable def bor (a b : Bool) : Bool := @Bool.rec (fun _ => Bool) b true a
/-- `Option.bind` as a bare recursor. -/
noncomputable def obind {α β : Type} (o : Option α) (k : α → Option β) : Option β :=
  @Option.rec α (fun _ => Option β) none k o
/-- `match o with | some a => k a | none => false` as a bare recursor. -/
noncomputable def oall {α : Type} (o : Option α) (k : α → Bool) : Bool :=
  @Option.rec α (fun _ => Bool) false k o

structure Zp where
  p : ℕ
  n : ℕ

def Zp.dec (a : Zp) : ℤ := (a.p : ℤ) - (a.n : ℤ)

/-- The encoding of an integer (used once per input value). -/
def encZ (z : ℤ) : Zp := ⟨z.toNat, (-z).toNat⟩

def z0 : Zp := ⟨0, 0⟩
def zadd (a b : Zp) : Zp := ⟨Nat.add a.p b.p, Nat.add a.n b.n⟩
def zsub (a b : Zp) : Zp := ⟨Nat.add a.p b.n, Nat.add a.n b.p⟩
def zneg (a : Zp) : Zp := ⟨a.n, a.p⟩
def zmul (a b : Zp) : Zp :=
  ⟨Nat.add (Nat.mul a.p b.p) (Nat.mul a.n b.n), Nat.add (Nat.mul a.p b.n) (Nat.mul a.n b.p)⟩
/-- `k · a` for a natural `k`. -/
def zmulN (k : ℕ) (a : Zp) : Zp := ⟨Nat.mul k a.p, Nat.mul k a.n⟩
def zle (a b : Zp) : Bool := Nat.ble (Nat.add a.p b.n) (Nat.add b.p a.n)
def zlt (a b : Zp) : Bool := Nat.blt (Nat.add a.p b.n) (Nat.add b.p a.n)
def zeq (a b : Zp) : Bool := Nat.beq (Nat.add a.p b.n) (Nat.add b.p a.n)
/-- `0 ≤ a` -/
def znn (a : Zp) : Bool := Nat.ble a.n a.p
/-- `0 < a` -/
def zpos (a : Zp) : Bool := Nat.blt a.n a.p
noncomputable def zmin (a b : Zp) : Zp := bsel (zle a b) a b
noncomputable def zmax (a b : Zp) : Zp := bsel (zle a b) b a
/-- `a / m` (`Int.ediv`, i.e. floor division) by a natural `m`. -/
noncomputable def zfdivN (a : Zp) (m : ℕ) : Zp :=
  bsel (Nat.ble a.n a.p) ⟨Nat.div (Nat.sub a.p a.n) m, 0⟩
    ⟨0, Nat.div (Nat.add (Nat.sub a.n a.p) (Nat.sub m 1)) m⟩
/-- `-((-a) / m)` (`srCeilDiv` by a natural). -/
noncomputable def zcdivN (a : Zp) (m : ℕ) : Zp :=
  bsel (Nat.ble a.p a.n) ⟨0, Nat.div (Nat.sub a.n a.p) m⟩
    ⟨Nat.div (Nat.add (Nat.sub a.p a.n) (Nat.sub m 1)) m, 0⟩
/-- `Int.ediv a b` for any `b`. -/
noncomputable def zediv (a b : Zp) : Zp :=
  bsel (Nat.ble b.p b.n) (zneg (zfdivN a (Nat.sub b.n b.p))) (zfdivN a (Nat.sub b.p b.n))
/-- `-((-a) / b)` for any `b`. -/
noncomputable def zcdiv (a b : Zp) : Zp := zneg (zediv (zneg a) b)
/-- `a.toNat` -/
def ztoNat (a : Zp) : ℕ := Nat.sub a.p a.n

/-! ## Intervals -/

structure IvP where
  lo : Zp
  hi : Zp

def IvP.dec (I : IvP) : SrIval := ⟨I.lo.dec, I.hi.dec⟩
def encI (I : SrIval) : IvP := ⟨encZ I.lo, encZ I.hi⟩

def ipt (x : Zp) : IvP := ⟨x, x⟩
/-- `ofI k` for a natural `k`. -/
def iofN (k : ℕ) : IvP := ⟨⟨Nat.mul k 100000000000000, 0⟩, ⟨Nat.mul k 100000000000000, 0⟩⟩
/-- `ofQ a b`. -/
noncomputable def iofQ (a b : Zp) : IvP :=
  ⟨zediv (zmulN 100000000000000 a) b, zcdiv (zmulN 100000000000000 a) b⟩
/-- `ofQ a b` for a natural `b`. -/
noncomputable def iofQN (a : Zp) (b : ℕ) : IvP :=
  ⟨zfdivN (zmulN 100000000000000 a) b, zcdivN (zmulN 100000000000000 a) b⟩
def iaddI (I : IvP) (n : Zp) : IvP :=
  ⟨zadd I.lo (zmulN 100000000000000 n), zadd I.hi (zmulN 100000000000000 n)⟩
def isubI (n : Zp) (I : IvP) : IvP :=
  ⟨zsub (zmulN 100000000000000 n) I.hi, zsub (zmulN 100000000000000 n) I.lo⟩
noncomputable def idivN (I : IvP) (b : ℕ) : IvP := ⟨zfdivN I.lo b, zcdivN I.hi b⟩
def ineg (I : IvP) : IvP := ⟨zneg I.hi, zneg I.lo⟩
def iadd (I J : IvP) : IvP := ⟨zadd I.lo J.lo, zadd I.hi J.hi⟩
def isub (I J : IvP) : IvP := ⟨zsub I.lo J.hi, zsub I.hi J.lo⟩
def ilower (I : IvP) : IvP := ⟨I.lo, I.lo⟩
def iupper (I : IvP) : IvP := ⟨I.hi, I.hi⟩
noncomputable def imulInt (n : Zp) (I : IvP) : IvP :=
  bsel (znn n) ⟨zmul n I.lo, zmul n I.hi⟩ ⟨zmul n I.hi, zmul n I.lo⟩
/-- the general branch of `mul` -/
noncomputable def imulG (I J : IvP) : IvP :=
  ⟨zfdivN (zmin (zmin (zmul I.lo J.lo) (zmul I.lo J.hi)) (zmin (zmul I.hi J.lo) (zmul I.hi J.hi)))
      100000000000000,
   zcdivN (zmax (zmax (zmul I.lo J.lo) (zmul I.lo J.hi)) (zmax (zmul I.hi J.lo) (zmul I.hi J.hi)))
      100000000000000⟩
noncomputable def imul (I J : IvP) : IvP :=
  bsel (band (znn I.lo) (znn J.lo))
    ⟨zfdivN (zmul I.lo J.lo) 100000000000000, zcdivN (zmul I.hi J.hi) 100000000000000⟩
    (imulG I J)
noncomputable def isq (I : IvP) : IvP :=
  bsel (znn I.lo) (imul I I)
    (bsel (zlt I.hi z0) (imul (ineg I) (ineg I))
      ⟨z0, zcdivN (zmul (zmax (zneg I.lo) I.hi) (zmax (zneg I.lo) I.hi)) 100000000000000⟩)
noncomputable def idiv (I J : IvP) : Option IvP :=
  bsel (zpos J.lo)
    (some ⟨zediv (zmulN 100000000000000 I.lo) (bsel (znn I.lo) J.hi J.lo),
      zcdiv (zmulN 100000000000000 I.hi) (bsel (znn I.hi) J.lo J.hi)⟩)
    none
/-- Binary-search guess for `Nat.log2 n` (exact below `2 ^ 4096`; only a guess, checked by `klog2`). -/
noncomputable def klog2g (n : ℕ) : ℕ :=
  @Nat.rec (fun _ => ℕ → ℕ) (fun lo => lo)
    (fun b ih lo => ih (bsel (Nat.ble (Nat.pow 2 (Nat.add lo (Nat.pow 2 b))) n)
      (Nat.add lo (Nat.pow 2 b)) lo)) 12 0

/-- `Nat.log2` (which the kernel evaluates bit by bit) via a checked guess. -/
noncomputable def klog2 (n : ℕ) : ℕ :=
  bsel (band (Nat.ble (Nat.pow 2 (klog2g n)) n) (Nat.blt n (Nat.pow 2 (Nat.add (klog2g n) 1))))
    (klog2g n) (Nat.log2 n)

/-- Newton guess for `Nat.sqrt n` from above (only a guess, checked by `ksqrt`). -/
noncomputable def ksqrtg (n : ℕ) : ℕ :=
  @Nat.rec (fun _ => ℕ → ℕ) (fun g => g)
    (fun _ ih g => ih (bsel (Nat.blt (Nat.div (Nat.add g (Nat.div n g)) 2) g)
      (Nat.div (Nat.add g (Nat.div n g)) 2) g)) 10
    (Nat.pow 2 (Nat.add (Nat.div (klog2 n) 2) 1))

/-- `Nat.sqrt` (well-founded Newton iteration in the kernel) via a checked guess. -/
noncomputable def ksqrt (n : ℕ) : ℕ :=
  bsel (band (Nat.ble (Nat.mul (ksqrtg n) (ksqrtg n)) n)
      (Nat.blt n (Nat.mul (Nat.add (ksqrtg n) 1) (Nat.add (ksqrtg n) 1))))
    (ksqrtg n) (Nat.sqrt n)

noncomputable def isqrt (I : IvP) : Option IvP :=
  bsel (band (znn I.lo) (zle I.lo I.hi))
    (some ⟨⟨ksqrt (Nat.mul (ztoNat I.lo) 100000000000000), 0⟩,
      ⟨Nat.add (ksqrt (Nat.mul (ztoNat I.hi) 100000000000000)) 1, 0⟩⟩)
    none
noncomputable def ifoldMaxHi (l : List IvP) : Zp → Zp :=
  @List.rec IvP (fun _ => Zp → Zp) (fun m => m) (fun I _ ih m => ih (zmax m I.hi)) l
noncomputable def ifoldMinLo (l : List IvP) : Zp → Zp :=
  @List.rec IvP (fun _ => Zp → Zp) (fun m => m) (fun I _ ih m => ih (zmin m I.lo)) l
/-- `posMaxL` -/
noncomputable def iposMaxL (l : List IvP) : IvP := ipt (ifoldMaxHi l z0)
/-- `minLo` -/
noncomputable def iminLo (a : IvP) (l : List IvP) : IvP := ipt (ifoldMinLo l a.lo)
noncomputable def ipiHi : IvP := iofQN ⟨22, 0⟩ 7
noncomputable def icutI : IvP := iofQN ⟨724, 0⟩ 1000
noncomputable def iinv (y : IvP) : Option IvP := idiv (iofN 1) y

end APSPResearch.Modular.Sr2Cap.CapK

end
end

section

@[expose] public section


/-! # CapK (part 2): the fast leaf checker

Transcriptions of `Path.horizontal`, `Path.boosted`, `Path.angles`, `tangentLine`, `corners`,
`dual`, `leafOK` and `checkInterval` (ModSr2CapMove / ModSr2CapCheck) on the pair encoding of
CapK.Z, with bare recursors for every branch. Each `bind` source that is not a single function
call in the reference is a named function here (so the equivalence proof is one `simp` per
function). The group setup (`tangent`, `mkPath`) stays the reference code and is encoded once
per group. -/

namespace APSPResearch.Modular.Sr2Cap.CapK

open SrIval

/-- the tick `10^14` as a pair -/
abbrev kT : Zp := ⟨100000000000000, 0⟩

structure V3P where
  i0 : IvP
  i1 : IvP
  i2 : IvP

def V3P.dec (v : V3P) : V3 := ⟨v.i0.dec, v.i1.dec, v.i2.dec⟩
def encV3 (v : V3) : V3P := ⟨encI v.i0, encI v.i1, encI v.i2⟩
def V3P.get (v : V3P) : ℕ → IvP
  | 0 => v.i0
  | 1 => v.i1
  | _ => v.i2
noncomputable def V3P.allPos (v : V3P) : Bool :=
  band (band (zpos v.i0.lo) (zpos v.i1.lo)) (zpos v.i2.lo)

structure BoxP where
  C : IvP
  B0 : IvP
  B1 : IvP
  B2 : IvP
  s0 : IvP
  s1 : IvP
  s2 : IvP
  t0 : IvP
  t1 : IvP
  t2 : IvP
  e : IvP
  X : IvP
  h : IvP
  R : IvP
  hd0 : IvP
  hd1 : IvP
  hd2 : IvP
  pd0 : IvP
  pd1 : IvP
  pd2 : IvP
  L : IvP

def BoxP.dec (b : BoxP) : Box :=
  ⟨b.C.dec, b.B0.dec, b.B1.dec, b.B2.dec, b.s0.dec, b.s1.dec, b.s2.dec, b.t0.dec, b.t1.dec,
   b.t2.dec, b.e.dec, b.X.dec, b.h.dec, b.R.dec, b.hd0.dec, b.hd1.dec, b.hd2.dec, b.pd0.dec,
   b.pd1.dec, b.pd2.dec, b.L.dec⟩
def encBox (b : Box) : BoxP :=
  ⟨encI b.C, encI b.B0, encI b.B1, encI b.B2, encI b.s0, encI b.s1, encI b.s2, encI b.t0,
   encI b.t1, encI b.t2, encI b.e, encI b.X, encI b.h, encI b.R, encI b.hd0, encI b.hd1,
   encI b.hd2, encI b.pd0, encI b.pd1, encI b.pd2, encI b.L⟩
def BoxP.hd (b : BoxP) : V3P := ⟨b.hd0, b.hd1, b.hd2⟩
def BoxP.pd (b : BoxP) : V3P := ⟨b.pd0, b.pd1, b.pd2⟩
def BoxP.s (b : BoxP) : V3P := ⟨b.s0, b.s1, b.s2⟩
def BoxP.t (b : BoxP) : V3P := ⟨b.t0, b.t1, b.t2⟩

structure VertP where
  U : IvP
  T : IvP
  A : IvP
  Z : IvP

def VertP.dec (x : VertP) : Vert := ⟨x.U.dec, x.T.dec, x.A.dec, x.Z.dec⟩
def encVert (x : Vert) : VertP := ⟨encI x.U, encI x.T, encI x.A, encI x.Z⟩

structure PathP where
  box : BoxP
  sign : Zp
  step : IvP
  slope : IvP
  H : V3P
  P : V3P
  verts : List VertP
  base : V3P
  left : IvP
  right : IvP
  factor : IvP
  lowerB : IvP
  alpha : IvP
  aux : Option IvP

def PathP.dec (p : PathP) : Path :=
  ⟨p.box.dec, p.sign.dec, p.step.dec, p.slope.dec, p.H.dec, p.P.dec, p.verts.map VertP.dec,
   p.base.dec, p.left.dec, p.right.dec, p.factor.dec, p.lowerB.dec, p.alpha.dec,
   p.aux.map IvP.dec⟩
def encPath (p : Path) : PathP :=
  ⟨encBox p.box, encZ p.sign, encI p.step, encI p.slope, encV3 p.H, encV3 p.P,
   p.verts.map encVert, encV3 p.base, encI p.left, encI p.right, encI p.factor, encI p.lowerB,
   encI p.alpha, p.aux.map encI⟩

def decP (x : IvP × IvP) : SrIval × SrIval := (x.1.dec, x.2.dec)

/-! ## §1. Path functions -/

noncomputable def PathP.rate (p : PathP) (v : IvP) : IvP := iadd p.step (imul v p.slope)

noncomputable def kweightsOf (base hd pd : V3P) (sign : Zp) (slope v : IvP) : V3P :=
  let k := imulInt sign slope
  ⟨iadd base.i0 (imul v (iadd hd.i0 (imul k pd.i0))),
   iadd base.i1 (imul v (iadd hd.i1 (imul k pd.i1))),
   iadd base.i2 (imul v (iadd hd.i2 (imul k pd.i2)))⟩

noncomputable def PathP.weights (p : PathP) (v : IvP) : V3P :=
  kweightsOf p.base p.box.hd p.box.pd p.sign p.slope v

/-- `(l.map F).foldl (max · ·.hi) m` -/
noncomputable def kmaxHi (F : VertP → IvP) (l : List VertP) : Zp → Zp :=
  @List.rec VertP (fun _ => Zp → Zp) (fun m => m) (fun x _ ih m => ih (zmax m (F x).hi)) l

noncomputable def PathP.cost (p : PathP) (v theta : IvP) : IvP :=
  isub (imul p.box.C (ipt (kmaxHi (fun x => iadd (iadd x.A (imul v x.Z)) (imul theta x.T))
    p.verts z0))) (imul (imul theta p.box.h) v)

noncomputable def kloss (p : PathP) (gamma b v : IvP) : Option IvP :=
  idiv (iadd (imul p.box.C (ipt (kmaxHi (fun x => iadd (isub x.U (imul gamma x.T))
      (imul b (iadd x.A (imul v x.Z)))) p.verts z0))) (imul (imul gamma p.box.h) v))
    (p.rate v)

/-- `Path.horizontal` on the two ends `[lo, hi]`. -/
noncomputable def PathP.horizontal (p : PathP) (lo hi gamma : IvP) : Option IvP :=
  @Option.rec IvP (fun _ => Option IvP)
    (let b := iposMaxL [ineg (isub p.P.i0 (imul gamma p.H.i0)), ineg (isub p.P.i1 (imul gamma p.H.i1)),
      ineg (isub p.P.i2 (imul gamma p.H.i2))]
     obind (kloss p gamma b lo) fun L1 => obind (kloss p gamma b hi) fun L2 =>
       some (ilower (imul (isub p.box.R (ipt (zmax (zmax L1.hi L1.hi) L2.hi))) p.box.L)))
    (fun limit => some (ilower (isq limit))) p.aux

noncomputable def PathP.angles (p : PathP) (f : IvP) : Option (IvP × IvP) :=
  bsel (band (zpos f.lo) (zle f.lo kT))
    (let b := ilower (imul p.lowerB (iaddI (idivN f 6) ⟨1, 0⟩))
     obind (isqrt f) fun rf =>
     obind (idiv p.factor b) fun q =>
       some (iminLo (imul rf b)
         [bsel (zlt ⟨13000000000000, 0⟩ p.box.X.lo) (iofQ ⟨210, 0⟩ ⟨1000, 0⟩)
           (iofQ ⟨291, 0⟩ ⟨1000, 0⟩)], iupper q))
    none

/-- `Path.boosted` on the two ends `[lo, hi]` (`g` the guide). -/
noncomputable def PathP.boosted (p g : PathP) (lo hi gamma : IvP) : Option (IvP × IvP) :=
  obind g.aux fun limit =>
  obind (p.horizontal lo hi gamma) fun f =>
  bsel (bor (zle f.lo (isq limit).hi) (zlt kT f.lo)) (some (f, iofN 0))
  (obind (isqrt f) fun rf =>
   let B := imul g.step (iposMaxL [isub (imul gamma p.H.i0) p.P.i0, isub (imul gamma p.H.i1) p.P.i1,
     isub (imul gamma p.H.i2) p.P.i2])
   let r1 := p.rate lo
   let r2 := p.rate hi
   obind (idiv g.step (ipt (zmax (zmax r1.hi r1.hi) r2.hi))) fun q1 =>
   let b := ilower (idivN (iadd B q1) 2)
   bsel (zle kT b.lo) (some (iofN 2, iofN 0))
   (obind (idiv (isub (ilower rf) limit) (isubI ⟨1, 0⟩ b)) fun q2 =>
    let z := ilower (iadd limit q2)
    bsel (zlt kT z.lo) (some (iofN 2, iofN 0))
    (obind (idiv limit z) fun q3 =>
     let ratio := ilower (isubI ⟨1, 0⟩ q3)
     let den0 := isubI ⟨1, 0⟩ (imul (ilower B) ratio)
     bsel (znn (zneg den0.hi)) (some (iofN 2, iofN 0))
     (obind (idiv (imul (imul (imul g.step ratio)
         (ipt (zmin (zmin r1.lo r1.lo) r2.lo))) f)
       (imul p.box.L (bsel (znn (zneg den0.lo)) (iofN 1) den0))) fun credit =>
      some (ilower (isq z), ilower credit)))))

/-! ## §2. Tangent line and corners -/

noncomputable def ktlStep (alpha d U h : IvP) (den : ℕ) : Option IvP :=
  let t := iadd h (idivN (iofN 1) den)
  obind (idiv (imul (iaddI (imul (imulInt ⟨3, 0⟩ alpha) (isq t)) ⟨1, 0⟩) d) U) fun q =>
  some (bsel (znn (zneg (isub (iadd d (imul (imul (imulInt ⟨2, 0⟩ alpha) (isq t)) t)) q).hi)) t h)

noncomputable def ktlLoop (alpha d U : IvP) (l : List ℕ) : IvP → Option IvP :=
  @List.rec ℕ (fun _ => IvP → Option IvP) (fun h => some h)
    (fun i _ ih h => obind (ktlStep alpha d U h i) ih) l

/-- the `h` of `tangentLine` -/
noncomputable def ktlH (c U d gap alpha : IvP) (plus : Bool) : Option IvP :=
  bsel (znn d.lo)
    (obind (idiv (imulInt ⟨3, 0⟩ (isub gap (imul c d))) (isubI ⟨1, 0⟩ c)) fun q =>
      some (ipt (zmax z0 (iminLo (idivN (iadd (imulInt ⟨4, 0⟩ d) q) 7)
        [iofQ ⟨75, 0⟩ ⟨100, 0⟩]).lo)))
    (bsel plus (ktlLoop alpha d U [1, 2, 4, 8, 16, 32, 64, 128] (iofN 0)) (some (iofN 0)))

noncomputable def ktangentLine (c U d gap alpha : IvP) (plus : Bool) : Option (IvP × IvP) :=
  obind (ktlH c U d gap alpha plus) fun h =>
  let a := ilower (iaddI (imul (imulInt ⟨3, 0⟩ alpha) (isq h)) ⟨1, 0⟩)
  obind (idiv d U) fun dU =>
  obind (idiv (iadd d (iupper (imul (imul (imulInt ⟨2, 0⟩ alpha) (isq h)) h))) a) fun q =>
  some (ilower (imul c a),
    bsel (band (zlt d.hi z0) (not plus)) dU (ipt (zmax q.hi dU.hi)))

noncomputable def kcornerF (box : BoxP) (i : ℕ) (x : IvP) : Option IvP :=
  bsel (band (znn x.lo) (zpos (isub (box.s.get i) x).lo))
    (idiv (imul x (isub (imulInt ⟨2, 0⟩ (box.s.get i)) x)) (imul box.e (box.t.get i)))
    none

noncomputable def kcornerAxis (box : BoxP) (i : ℕ) (z : IvP) : Option IvP :=
  bsel (band (znn z.lo) (zpos (isub (isub (box.s.get i) box.e) z).lo))
    (obind (idiv (imul z (isub (isub (box.t.get i) box.e) z)) (imul box.e (box.t.get i))) fun q =>
     obind (idiv q (iaddI q ⟨1, 0⟩)) fun r => some (ilower r))
    none

noncomputable def kcornerEdge (box : BoxP) (i j : ℕ) (Wi x : IvP) : Option IvP :=
  bsel (band (zpos x.lo) (zpos (isub box.e x).lo))
    (obind (iinv (box.t.get i)) fun a =>
     obind (iinv (box.t.get j)) fun b =>
     obind (iinv (isub box.e x)) fun c =>
     obind (idiv x (box.t.get j)) fun q =>
     obind (idiv (isub (imul x (iadd a b)) (imul (imul Wi x) (iadd c a))) (iaddI q ⟨1, 0⟩)) fun r =>
       some (ilower r))
    none

noncomputable def kedgeIter (e C H0 shift : IvP) (n : ℕ) : IvP → Option IvP :=
  @Nat.rec (fun _ => IvP → Option IvP) (fun V => some V)
    (fun _ ih V => obind (idiv H0 (isubI ⟨1, 0⟩ V)) fun q => ih (iadd e (imul C (isub q shift)))) n

/-- the second `t0` of `cornerEdges` -/
noncomputable def kceT0 (e c H0 shift t0 : IvP) (split : Bool) : Option IvP :=
  bsel split
    (obind (idiv (isub (isub e H0) (imul c shift)) (isubI ⟨1, 0⟩ (imul c shift))) fun q3 =>
      some (iminLo t0 [q3]))
    (some t0)

noncomputable def kcornerEdges (box : BoxP) (c U d C D T X p : IvP) : Option IvP :=
  let H0 := ineg X
  let split := zpos d.lo
  let shift := bsel split (ineg d) D
  obind (kcornerEdge box 0 1 (iofN 0) p) fun W1 =>
  bsel (znn X.hi)
    (obind (idiv (imul C (isub (imul D box.e) T)) (isubI ⟨1, 0⟩ (imul C D))) fun z =>
     obind (kcornerAxis box 1 z) fun A => some (iminLo W1 [A]))
    (bsel (band split (not (band (band (zeq C.lo c.lo) (zlt D.hi z0)) (zle kT U.lo)))) none
     (obind (kedgeIter box.e C H0 shift 6 box.e) fun V =>
      let q := isubI ⟨1, 0⟩ V
      obind (idiv (imul C H0) (isq q)) fun r =>
      bsel (not (band (band (zpos (isub q C).lo) (zpos (isubI ⟨1, 0⟩ r).lo))
          (zpos (isub V box.e).lo))) none
      (bsel (not (znn (isub (isub (iadd (isubI ⟨1, 0⟩ box.e) (imul C shift)) C) H0).lo)) none
       (obind (kcornerAxis box 1 (isub V box.e)) fun A1 =>
        let b0 := bsel split H0 p
        obind (idiv C q) fun q1 =>
        obind (idiv (imul b0 (iaddI q1 ⟨1, 0⟩)) (isubI ⟨1, 0⟩ r)) fun q2 =>
        obind (kceT0 box.e c H0 shift (isub V q2) split) fun t0 =>
        bsel (not (band (zpos t0.lo) (zpos (isubI ⟨1, 0⟩ t0).lo))) none
        (obind (kcornerF box 0 b0) fun F0 =>
         obind (kcornerF box 1 t0) fun F1 =>
         obind (idiv (isubI ⟨1, 0⟩ F0) F1) fun q4 =>
         some (iminLo (iminLo W1 [A1]) [isubI ⟨1, 0⟩ q4]))))))

/-- the `(W1, W2)` of `corners` -/
noncomputable def kcW12 (box : BoxP) (c U d : IvP) (plus : Bool) (C D T X W0 W2b : IvP) :
    Option (IvP × IvP) :=
  let BT := isub T (imul D box.e)
  bsel (zpos BT.lo)
    (obind (idiv BT (isubI ⟨1, 0⟩ D)) fun p =>
     bsel plus
       (obind (kcornerEdge box 0 1 W0 p) fun E => some (iminLo (iofN 0) [E], W2b))
       (obind (kcornerEdge box 1 2 (iofN 0) (isub box.e p)) fun E => some (iofN 0, iminLo W2b [E])))
    (obind (idiv (isub (imul D box.e) T) (iaddI D ⟨1, 0⟩)) fun p =>
     bsel (not (zpos p.lo)) none
     (bsel plus
       (obind (idiv (imul C (isub (imul D box.e) T)) (isubI ⟨1, 0⟩ (imul C D))) fun z =>
        obind (kcornerAxis box 1 z) fun W1 =>
        obind (kcornerEdge box 1 2 W1 (isub box.e p)) fun E => some (W1, iminLo W2b [E]))
       (obind (kcornerEdges box c U d C D T X p) fun W1 => some (W1, W2b))))

noncomputable def kcorners (box : BoxP) (c U d : IvP) (plus : Bool) (alpha : IvP) : Option V3P :=
  let sign : Zp := bsel plus ⟨1, 0⟩ ⟨0, 1⟩
  let X := imulInt sign box.X
  obind (ktangentLine c U (imulInt sign d) (isub box.e X) alpha plus) fun CD =>
  let T := iadd X CD.2
  bsel (not (band (band (band (band (band (band (zpos box.e.lo) (zpos CD.1.lo))
      (zpos (isubI ⟨1, 0⟩ CD.1).lo)) (zpos (isubI ⟨1, 0⟩ CD.2).lo)) (zpos (iaddI CD.2 ⟨1, 0⟩).lo))
      (zpos (isub box.e T).lo)) (zpos (iadd box.e T).lo))) none
  (obind (idiv (imul CD.1 (isub box.e T)) (isubI ⟨1, 0⟩ CD.1)) fun za =>
   obind (kcornerAxis box (bsel plus 0 2) za) fun Wa =>
   let W0 := bsel plus Wa (iofN 0)
   obind (kcornerEdge box 0 2 W0 (idivN (iadd box.e (imulInt sign T)) 2)) fun E02 =>
   obind (kcW12 box c U d plus CD.1 CD.2 T X W0 (iminLo (bsel plus (iofN 0) Wa) [E02])) fun W12 =>
   bsel (not (band (band (zlt W0.hi kT) (zlt W12.1.hi kT)) (zlt W12.2.hi kT))) none
   (obind (kcornerF box 0 icutI) fun Fc0 =>
    obind (kcornerF box 2 icutI) fun Fc2 =>
    bsel (not (band (zle kT (imul (isubI ⟨1, 0⟩ W0) Fc0).lo)
        (zle kT (imul (isubI ⟨1, 0⟩ W12.2) Fc2).lo))) none
    (some ⟨W0, W12.1, W12.2⟩)))

/-! ## §3. Planes and the dual check -/

structure RowsP where
  m00 : Zp
  m01 : Zp
  m02 : Zp
  m10 : Zp
  m11 : Zp
  m12 : Zp
  m20 : Zp
  m21 : Zp
  m22 : Zp
  r0 : Zp
  r1 : Zp
  r2 : Zp

def RowsP.dec (M : RowsP) : Rows :=
  ⟨(M.m00.dec, M.m01.dec, M.m02.dec), (M.m10.dec, M.m11.dec, M.m12.dec),
   (M.m20.dec, M.m21.dec, M.m22.dec), M.r0.dec, M.r1.dec, M.r2.dec⟩

def dec4 (x : Zp × Zp × Zp × Zp) : ℤ × ℤ × ℤ × ℤ := (x.1.dec, x.2.1.dec, x.2.2.1.dec, x.2.2.2.dec)

/-- `planeRow`: `(vk, vi, vj, rhs)` -/
noncomputable def kplaneRow (Wk Wi Wj nk ni nj : IvP) : Option (Zp × Zp × Zp × Zp) :=
  obind (idiv (iadd (imul (isub Wi Wk) nj) (imul (isub Wj Wk) ni)) nk) fun q =>
  some (zmax (isub (isubI ⟨2, 0⟩ Wi) Wj).hi q.hi, (isub Wj Wi).hi, (isub Wi Wj).hi,
    (iadd (imul Wi nj) (imul Wj ni)).lo)

noncomputable def kplanes (n W : V3P) : Option RowsP :=
  obind (kplaneRow W.i0 W.i1 W.i2 n.i0 n.i1 n.i2) fun A =>
  obind (kplaneRow W.i1 W.i2 W.i0 n.i1 n.i2 n.i0) fun B =>
  obind (kplaneRow W.i2 W.i0 W.i1 n.i2 n.i0 n.i1) fun C =>
  some ⟨A.1, A.2.1, A.2.2.1, B.2.2.1, B.1, B.2.1, C.2.1, C.2.2.1, C.1, A.2.2.2, B.2.2.2, C.2.2.2⟩

noncomputable def kvalid (y : V3P) (M : RowsP) (cap : IvP) (v0 v1 v2 : Zp) : Bool :=
  band (band (band (band (band (band (znn v0) (znn v1)) (znn v2))
  (zle (zadd (zadd (zmul v0 M.m00) (zmul v1 M.m10)) (zmul v2 M.m20)) (zmulN 1000000000 y.i0.lo)))
  (zle (zadd (zadd (zmul v0 M.m01) (zmul v1 M.m11)) (zmul v2 M.m21)) (zmulN 1000000000 y.i1.lo)))
  (zle (zadd (zadd (zmul v0 M.m02) (zmul v1 M.m12)) (zmul v2 M.m22)) (zmulN 1000000000 y.i2.lo)))
  (zlt (zmulN 1000000000 cap.hi) (zadd (zadd (zmul v0 M.r0) (zmul v1 M.r1)) (zmul v2 M.r2)))

noncomputable def kdual (p : PathP) (credit lo hi : IvP) (W : V3P) (s : Spec) : Bool :=
  let theta := iofQ (encZ s.theta) ⟨1000000000, 0⟩
  let y : V3P := ⟨iadd p.box.B0 (imul theta p.box.hd0), iadd p.box.B1 (imul theta p.box.hd1),
    iadd p.box.B2 (imul theta p.box.hd2)⟩
  band y.allPos
  (let nLo := p.weights lo
   let nHi := p.weights hi
   let cLo := isub (p.cost lo theta) credit
   let cHi := isub (p.cost hi theta) credit
   @Spec.rec (fun _ => Bool)
    (fun _ v0 v1 v2 =>
      band (oall (kplanes nLo W) fun M =>
              kvalid y M cLo (encZ v0) (encZ v1) (encZ v2))
           (oall (kplanes nHi W) fun M =>
              kvalid y M cHi (encZ v0) (encZ v1) (encZ v2)))
    (fun _ u0 u1 u2 w0 w1 w2 =>
      oall (kplanes y W) fun M =>
        band (kvalid nLo M cLo (encZ u0) (encZ u1) (encZ u2))
             (kvalid nHi M cHi (encZ w0) (encZ w1) (encZ w2)))
    s)

/-! ## §4. Leaves and interval traces -/

noncomputable def kleafOK (q : PathP) (credit lo hi f : IvP) (thr : ℤ) (sm sp : Spec) : Bool :=
  oall (q.angles f) fun cr =>
    let d := iofQ (encZ thr) ⟨1000, 0⟩
    band (band (zlt ⟨0, 325⟩ (encZ thr))
      (oall (kcorners q.box cr.1 cr.2 d false q.alpha) fun W =>
        kdual q credit lo hi W sm))
      (oall (kcorners q.box cr.1 cr.2 d true q.alpha) fun W =>
        kdual q credit lo hi W sp)

/-- `(f, credit)` of a leaf. -/
noncomputable def kleafF (q : PathP) (guide : Option PathP) (lo hi gamma : IvP) : Option (IvP × IvP) :=
  @Option.rec PathP (fun _ => Option (IvP × IvP))
    (obind (q.horizontal lo hi gamma) fun f => some (f, iofN 0))
    (fun g => q.boosted g lo hi gamma) guide

/-- `cutPt` on the pair encoding. -/
noncomputable def icutPt (lo hi : IvP) (k : ℕ) : IvP :=
  ipt (zadd lo.hi (zfdivN (zmulN k (zsub hi.lo lo.hi)) 1024))

noncomputable def kcheckInterval (q : PathP) (guide : Option PathP) (t : Trace) :
    IvP → IvP → ℕ → Bool :=
  @Trace.rec (fun _ => IvP → IvP → ℕ → Bool)
    (fun _ _ ihl ihr lo hi depth =>
      band (Nat.ble depth 16)
        (let mid := idivN (iadd lo hi) 2
         band (ihl lo mid (Nat.succ depth)) (ihr mid hi (Nat.succ depth))))
    (fun gamma lo hi depth =>
      band (Nat.ble depth 16)
        (oall (kleafF q guide lo hi (iofQ (encZ gamma) ⟨1000000000, 0⟩)) fun fc =>
          zlt kT fc.1.lo))
    (fun gamma thr sm sp lo hi depth =>
      band (Nat.ble depth 16)
        (oall (kleafF q guide lo hi (iofQ (encZ gamma) ⟨1000000000, 0⟩)) fun fc =>
          kleafOK q fc.2 lo hi fc.1 thr sm sp))
    (fun k _ _ ihl ihr lo hi depth =>
      band (Nat.ble depth 16)
        (band (band (band (Nat.blt 0 k) (Nat.blt k 1024)) (zle lo.hi hi.lo))
          (band (ihl lo (icutPt lo hi k) (Nat.succ depth))
            (ihr (icutPt lo hi k) hi (Nat.succ depth)))))
    t




end APSPResearch.Modular.Sr2Cap.CapK

end
end

section

@[expose] public section


/-! # CapK (part 5): the fast box check (`NodeRec.boxOK`)

`kNum` is kept (it is cheap: one big-number evaluation per form). The digit scan `hullList`, its
position list `validPos`, `ratTick` and the row map `rowB` are replaced by bare-recursor versions over
`Zp`; `boxAtR` is `boxAt` with the row function abstracted. -/

namespace APSPResearch.Modular.Sr2Cap.CapK

open SrIval

/-- The `validPos` test. -/
def kvpTest (d f : ℕ) : Bool := Nat.ble (Nat.add (Nat.div f (Nat.add d 1)) (Nat.mod f (Nat.add d 1))) d

/-- `kvpLoop d k acc`: the positions `< k` passing the test, ascending, followed by `acc`. -/
noncomputable def kvpLoop (d : ℕ) (k : ℕ) : List ℕ → List ℕ :=
  @Nat.rec (fun _ => List ℕ → List ℕ) (fun acc => acc)
    (fun j ih acc => ih (bsel (kvpTest d j) (j :: acc) acc)) k

noncomputable def kValidPos (d : ℕ) : List ℕ := kvpLoop d (Nat.mul (Nat.add d 1) (Nat.add d 1)) []

/-- Normalize a pair (one side zero), so products cost one big multiplication. -/
def znorm (a : Zp) : Zp := ⟨Nat.sub a.p a.n, Nat.sub a.n a.p⟩

/-- `E.evalZ` over normalized `Zp`, with the bare recursor. -/
noncomputable def kevalZ (σ : ℕ → Zp) (e : Ck.E) : Zp :=
  @Ck.E.rec (fun _ => Zp) (fun i => σ i) (fun c => encZ c)
    (fun _ _ x y => znorm (zadd x y)) (fun _ _ x y => znorm (zsub x y))
    (fun _ _ x y => znorm (zmul x y)) e

/-- `Cone3.kpt` as a natural pair. -/
def kkpt (C : Cone3) (K d : ℕ) (k : ℕ) : Zp :=
  ⟨C.v0.get k * K ^ (d + 1) + C.v1.get k * K + C.v2.get k, 0⟩

/-- `kNum` with the fast evaluator. -/
noncomputable def kNumF (f : FT) (d : ℕ) (C : Cone3) : ℕ × ℕ :=
  let W := klog2 (f.2 * C.maxCol ^ d) + 2
  let K := 2 ^ W
  let bias : ℕ := 2 ^ (W - 1) * ((K ^ ((d + 1) * (d + 1)) - 1) / (K - 1))
  (W, ztoNat (zadd (kevalZ (kkpt C K d) f.1) ⟨bias, 0⟩))

/-- `ratTick` over `Zp`. -/
noncomputable def kratTick (hx hy x y : ℕ) : Zp × Zp :=
  bsel (Nat.ble hx x)
    ((⟨Nat.div (Nat.mul 100000000000000 (Nat.sub x hx)) (Nat.sub y hy), 0⟩ : Zp),
     (⟨Nat.div (Nat.add (Nat.mul 100000000000000 (Nat.sub x hx)) (Nat.sub (Nat.sub y hy) 1))
        (Nat.sub y hy), 0⟩ : Zp))
    ((⟨0, Nat.div (Nat.add (Nat.mul 100000000000000 (Nat.sub hx x)) (Nat.sub (Nat.sub y hy) 1))
        (Nat.sub y hy)⟩ : Zp),
     (⟨0, Nat.div (Nat.mul 100000000000000 (Nat.sub hx x)) (Nat.sub y hy)⟩ : Zp))

/-- The hull scan as a strict left fold: the accumulator is always a constructor pair (the
comparisons are in control flow, not in lazy `zmin`/`zmax` thunks). -/
noncomputable def khullS (Wn Wd mn md hn hd Mn Md : ℕ) (l : List ℕ) :
    Option (Zp × Zp) → Option (Zp × Zp) :=
  @List.rec ℕ (fun _ => Option (Zp × Zp) → Option (Zp × Zp)) (fun acc => acc)
    (fun f _ ih acc =>
      bsel (Nat.blt hd (digit Wd md Md f))
        (@Option.rec (Zp × Zp) (fun _ => Option (Zp × Zp))
          (ih (some (kratTick hn hd (digit Wn mn Mn f) (digit Wd md Md f))))
          (fun q => bsel (zle (kratTick hn hd (digit Wn mn Mn f) (digit Wd md Md f)).1 q.1)
            (bsel (zle q.2 (kratTick hn hd (digit Wn mn Mn f) (digit Wd md Md f)).2)
              (ih (some (kratTick hn hd (digit Wn mn Mn f) (digit Wd md Md f))))
              (ih (some ((kratTick hn hd (digit Wn mn Mn f) (digit Wd md Md f)).1, q.2))))
            (bsel (zle q.2 (kratTick hn hd (digit Wn mn Mn f) (digit Wd md Md f)).2)
              (ih (some (q.1, (kratTick hn hd (digit Wn mn Mn f) (digit Wd md Md f)).2)))
              (ih (some q)))) acc)
        none) l

/-- `hullList` (pairs; `none` on an empty list or a nonpositive denominator digit). -/
noncomputable def khull (Wn Wd mn md hn hd Mn Md : ℕ) (l : List ℕ) : Option (Zp × Zp) :=
  khullS Wn Wd mn md hn hd Mn Md l none

noncomputable def kratioHull (num den : FT) (d : ℕ) (C : Cone3) : Option IvP :=
  @Option.rec (Zp × Zp) (fun _ => Option IvP) none (fun q => some ⟨q.1, q.2⟩)
    (khull (kNumF num d C).1 (kNumF den d C).1 (2 ^ (kNumF num d C).1 - 1)
      (2 ^ (kNumF den d C).1 - 1) (2 ^ ((kNumF num d C).1 - 1)) (2 ^ ((kNumF den d C).1 - 1))
      (kNumF num d C).2 (kNumF den d C).2 (kValidPos d))

/-- `List.mapM` for `Option` with bare recursors. -/
noncomputable def kmapM {α β : Type} (f : α → Option β) (l : List α) : Option (List β) :=
  @List.rec α (fun _ => Option (List β)) (some [])
    (fun a _ ih => @Option.rec β (fun _ => Option (List β)) none
      (fun b => @Option.rec (List β) (fun _ => Option (List β)) none (fun bs => some (b :: bs)) ih)
      (f a)) l

noncomputable def krowB (C : Cone3) (g : ℕ × List FT) : Option (List IvP) :=
  @List.rec FT (fun _ => Option (List IvP)) none
    (fun den vals _ => kmapM (fun v => kratioHull v den g.1 C) vals) g.2

/-- The body of `boxAt` on its eight rows. -/
def boxBody (r0 r1 r2 r3 r4 r5 r6 r7 : Option (List SrIval)) : Option Box :=
    match r0, r1, r2, r3, r4, r5, r6, r7 with
    | some [sl], some [B0, B1, B2], some [s0, S, s2, e, t0, t1, t2, X],
      some [h0, h1, h2, p0, p1], some [L], some [h], some [u], some [a] =>
      let C := pt (-sl.lo)
      let pd0 := sub p0 (mul a h0)
      let pd1 := sub p1 (mul a h1)
      let pd2 := sub (neg p0) (mul a h2)
      let R := sub u (mul (sq a) h)
      if 0 < C.lo && 0 < e.lo && 0 < L.lo && 0 < h.lo && 0 < R.lo &&
          0 < B0.lo && 0 < B1.lo && 0 < B2.lo &&
          S.lo == srTick && S.hi == srTick && e.hi < min s0.lo (min S.lo s2.lo) then
        some ⟨C, B0, B1, B2, s0, S, s2, t0, t1, t2, e, X, h, R, h0, h1, h2, pd0, pd1, pd2, L⟩
      else none
    | _, _, _, _, _, _, _, _ => none

/-- `boxAt` with the row function abstracted (`boxAtR rowB = boxAt` by `rfl`). -/
def boxAtR (rb : Cone3 → ℕ × List FT → Option (List SrIval)) (gs : List (ℕ × List FT))
    (C : Cone3) : Option Box :=
  match gs with
  | [g0, g1, g2, g3, g4, g5, g6, g7] =>
    boxBody (rb C g0) (rb C g1) (rb C g2) (rb C g3) (rb C g4) (rb C g5) (rb C g6) (rb C g7)
  | _ => none

theorem boxAtR_rowB : boxAtR rowB = boxAt := rfl

/-- `boxBody` over `IvP`. -/
noncomputable def kboxBody (r0 r1 r2 r3 r4 r5 r6 r7 : Option (List IvP)) : Option BoxP :=
    match r0, r1, r2, r3, r4, r5, r6, r7 with
    | some [sl], some [B0, B1, B2], some [s0, S, s2, e, t0, t1, t2, X],
      some [h0, h1, h2, p0, p1], some [L], some [h], some [u], some [a] =>
      bsel (band (band (band (band (band (band (band (band (band (band
          (zpos (zneg sl.lo)) (zpos e.lo)) (zpos L.lo)) (zpos h.lo))
          (zpos (isub u (imul (isq a) h)).lo)) (zpos B0.lo)) (zpos B1.lo)) (zpos B2.lo))
          (zeq S.lo kT)) (zeq S.hi kT)) (zlt e.hi (zmin s0.lo (zmin S.lo s2.lo))))
        (some ⟨ipt (zneg sl.lo), B0, B1, B2, s0, S, s2, t0, t1, t2, e, X, h,
          isub u (imul (isq a) h), h0, h1, h2, isub p0 (imul a h0), isub p1 (imul a h1),
          isub (ineg p0) (imul a h2), L⟩) none
    | _, _, _, _, _, _, _, _ => none

noncomputable def kboxAt (gs : List (ℕ × List FT)) (C : Cone3) : Option BoxP :=
  match gs with
  | [g0, g1, g2, g3, g4, g5, g6, g7] =>
    kboxBody (krowB C g0) (krowB C g1) (krowB C g2) (krowB C g3) (krowB C g4) (krowB C g5)
      (krowB C g6) (krowB C g7)
  | _ => none

/-- Field-wise comparison of a fast box with a box. -/
noncomputable def kivEq (I : IvP) (J : SrIval) : Bool := band (zeq I.lo (encZ J.lo)) (zeq I.hi (encZ J.hi))

noncomputable def kboxEq (B : BoxP) (X : Box) : Bool :=
  band (band (band (band (band (band (band (band (band (band (band (band (band (band (band (band
    (band (band (band (band (kivEq B.C X.C) (kivEq B.B0 X.B0)) (kivEq B.B1 X.B1)) (kivEq B.B2 X.B2))
    (kivEq B.s0 X.s0)) (kivEq B.s1 X.s1)) (kivEq B.s2 X.s2)) (kivEq B.t0 X.t0)) (kivEq B.t1 X.t1))
    (kivEq B.t2 X.t2)) (kivEq B.e X.e)) (kivEq B.X X.X)) (kivEq B.h X.h)) (kivEq B.R X.R))
    (kivEq B.hd0 X.hd0)) (kivEq B.hd1 X.hd1)) (kivEq B.hd2 X.hd2)) (kivEq B.pd0 X.pd0))
    (kivEq B.pd1 X.pd1)) (kivEq B.pd2 X.pd2)) (kivEq B.L X.L)

noncomputable def NodeRec.boxOKH (gs : List (ℕ × List FT)) (r : NodeRec) : Bool :=
  @Option.rec BoxP (fun _ => Bool) false (fun B => kboxEq B r.box) (kboxAt gs r.cone)

noncomputable def NodeRec.boxOKG (gs : List (ℕ × List FT)) (r : NodeRec) : Bool :=
  (kboxAt gs r.cone).map BoxP.dec == some r.box

noncomputable def krowD (C : Cone3) (g : ℕ × List FT) : Option (List SrIval) :=
  (krowB C g).map (List.map IvP.dec)


end APSPResearch.Modular.Sr2Cap.CapK

end
end

section

@[expose] public section


/-! # CapK (part 4): the fast group setup

`mkPath` / `setAngles` (ModSr2CapMove §2) on the pair encoding of CapK.Z, with bare recursors for
the vertex lists, and `checkGroupK`: `checkGroup` with the fast setup feeding `kcheckInterval`
directly (no `encPath` round trip). `tangent` and `region` stay the reference code (cheap). -/

namespace APSPResearch.Modular.Sr2Cap.CapK

open SrIval

noncomputable def kdot3 (x p : V3P) : IvP :=
  iadd (iadd (imul x.i0 p.i0) (imul x.i1 p.i1)) (imul x.i2 p.i2)
noncomputable def ksum3 (x : V3P) : IvP := iadd (iadd x.i0 x.i1) x.i2

/-- `Cap.set_angles`. -/
noncomputable def ksetAngles (b : BoxP) : Option (IvP × IvP × IvP) :=
  ksetAngles2 (isub (iminLo b.s0 [b.s2]) icutI)
where
  ksetAngles2 (a : IvP) : Option (IvP × IvP × IvP) :=
    bsel (zlt kT (zmulN 2 a.lo))
      (obind (iinv (imulInt ⟨4, 0⟩ (isq a))) fun q =>
       obind (isqrt (isubI ⟨1, 0⟩ q)) fun r =>
       obind (iinv (ilower r)) fun fi =>
       obind (idiv (imulInt ⟨2, 0⟩ (ilower r)) ipiHi) fun lb =>
       some (iupper fi, ilower lb, ilower (idivN (isq (ilower r)) 6)))
      none

/-- `Cap.set_angles` with `sum_clip` (`setAnglesClip`). -/
noncomputable def ksetAnglesClip (b : BoxP) : Option (IvP × IvP × IvP) :=
  obind (ksetAngles b) fun fla => ksetAnglesClip2 fla.1 (isub (iadd b.s0 b.s2) icutI)
where
  ksetAnglesClip2 (factor a : IvP) : Option (IvP × IvP × IvP) :=
    bsel (zlt kT a.lo)
      (obind (iinv (isq a)) fun q =>
       obind (isqrt (isubI ⟨1, 0⟩ q)) fun r =>
       obind (idiv (imulInt ⟨2, 0⟩ (ilower r)) ipiHi) fun lb =>
       some (factor, ilower lb, ilower (idivN (isq (ilower r)) 6)))
      none

/-- `setAnglesK`. -/
noncomputable def ksetAnglesK (clip : Bool) (b : BoxP) : Option (IvP × IvP × IvP) :=
  bsel clip (ksetAnglesClip b) (ksetAngles b)

/-- one vertex record from its `U = x·P`, `T = x·H` -/
noncomputable def kvert2 (step slope : IvP) (x : V3P) (U T : IvP) : VertP :=
  ⟨U, T, iadd (ksum3 x) (imul step U), iadd T (imul slope U)⟩

noncomputable def kverts (P H : V3P) (step slope : IvP) (l : List V3P) : List VertP :=
  @List.rec V3P (fun _ => List VertP) []
    (fun x _ ih => kvert2 step slope x (kdot3 x P) (kdot3 x H) :: ih) l

/-- the end interval `(lo.lo, hi.hi)` of one vertex -/
noncomputable def kend2 (b : BoxP) (M r : IvP) (x : VertP) (w w0 : IvP) : Option (Zp × Zp) :=
  bsel (band (zpos w.lo) (zpos w0.lo))
    (obind (idiv (imul b.C (isub x.T (imul M x.A))) w) fun lo =>
     obind (idiv (imul b.C (iadd x.T (imul r x.A))) w0) fun hi => some (lo.lo, hi.hi))
    none

noncomputable def kend (b : BoxP) (M r : IvP) (x : VertP) : Option (Zp × Zp) :=
  kend2 b M r x (iadd b.h (imul (imul b.C M) x.Z)) (isub b.h (imul (imul b.C r) x.Z))

/-- `(min over ends of lo, max over ends of hi)`, starting from `(lo, hi)` -/
noncomputable def kends (b : BoxP) (M r : IvP) (l : List VertP) : Zp → Zp → Option (Zp × Zp) :=
  @List.rec VertP (fun _ => Zp → Zp → Option (Zp × Zp)) (fun lo hi => some (lo, hi))
    (fun x _ ih lo hi => obind (kend b M r x) fun e => ih (zmin lo e.1) (zmax hi e.2)) l

noncomputable def kokEnd (b : BoxP) (base : V3P) (sign : Zp) (step slope v : IvP) : Bool :=
  band (kweightsOf base b.hd b.pd sign slope v).allPos (zpos (iadd step (imul v slope)).lo)

noncomputable def kbase (b : BoxP) (ss : IvP) : V3P :=
  ⟨iadd b.B0 (imul ss b.pd0), iadd b.B1 (imul ss b.pd1), iadd b.B2 (imul ss b.pd2)⟩

noncomputable def kmkPath3 (b : BoxP) (sign : Zp) (step slope : IvP) (aux : Option IvP)
    (clip : Bool) (H P : V3P) (verts : List VertP) (base : V3P) (left right : IvP) :
    Option PathP :=
  bsel (band (kokEnd b base sign step slope left) (kokEnd b base sign step slope right))
    (obind (ksetAnglesK clip b) fun fla =>
      some ⟨b, sign, step, slope, H, P, verts, base, left, right, fla.1, fla.2.1, fla.2.2, aux⟩)
    none

noncomputable def kmkPath2 (b : BoxP) (sign : Zp) (step slope : IvP)
    (aux : Option IvP) (clip : Bool) (H P : V3P) (verts : List VertP) : Option PathP :=
  obind (kends b (iposMaxL [H.i0, H.i1, H.i2]) (iposMaxL [ineg H.i0, ineg H.i1, ineg H.i2])
      verts z0 z0) fun lh =>
    kmkPath3 b sign step slope aux clip H P verts (kbase b (imulInt sign step)) (ipt lh.1)
      (ipt lh.2)

/-- `AffinePath.__init__` + `set_angles`. -/
noncomputable def kmkPath (b : BoxP) (pts : List V3P) (sign : Zp) (step slope : IvP)
    (aux : Option IvP) (clip : Bool) : Option PathP :=
  obind (idiv b.hd0 b.B0) fun H0 => obind (idiv b.hd1 b.B1) fun H1 =>
  obind (idiv b.hd2 b.B2) fun H2 =>
  obind (idiv (imulInt sign b.pd0) b.B0) fun P0 => obind (idiv (imulInt sign b.pd1) b.B1) fun P1 =>
  obind (idiv (imulInt sign b.pd2) b.B2) fun P2 =>
  kmkPath2 b sign step slope aux clip ⟨H0, H1, H2⟩ ⟨P0, P1, P2⟩
    (kverts ⟨P0, P1, P2⟩ ⟨H0, H1, H2⟩ step slope pts)

/-- The interval checks of a group, on fast paths. -/
noncomputable def kgroupBody (B : BoxP) (Q : List V3P) (sg : Zp) (u : ℕ) (slope : ℤ)
    (clip : Bool) (g : GTrace) : Bool :=
  @Option.rec PathP (fun _ => Bool) false (fun p =>
    @GTrace.rec (fun _ => Bool)
      (fun t => kcheckInterval p none t p.left p.right 0)
      (fun gu gz side main =>
        band (band (band (zpos (encZ gu)) (zpos (encZ gz))) (zlt (encZ gz) ⟨1000, 0⟩))
          (@Option.rec PathP (fun _ => Bool) false (fun gp =>
              band (kcheckInterval gp none side gp.left gp.right 0)
                (kcheckInterval p (some gp) main p.left p.right 0))
            (kmkPath B Q sg (iofQ (encZ gu) ⟨1000, 0⟩) (iofN 0)
              (some (iofQ (encZ gz) ⟨1000, 0⟩)) clip))) g)
    (kmkPath B Q sg (iofQ (encZ (u : ℤ)) ⟨1000, 0⟩) (iofQ (encZ slope) ⟨1000, 0⟩) none clip)

/-- `checkGroup` with the fast setup. -/
noncomputable def checkGroupK (st : Settings) (box : Box) (side a b u : ℕ) (g : GTrace) : Bool :=
  let sign : ℤ := 1 - 2 * (side : ℤ)
  let slope := if side = 0 then st.slope0 else st.slope1
  match tangent box st.du st.dv (region st.cuts sign a b) with
  | none => false
  | some (sbox, pts) => kgroupBody (encBox sbox) (pts.map encV3) (encZ sign) u slope st.sumClip g

noncomputable def GroupRec.okK (st : Settings) (g : GroupRec) : Bool :=
  match parseGT g.it.data with
  | some t => checkGroupK st g.box g.side g.it.a g.it.b g.it.u t
  | none => false

end APSPResearch.Modular.Sr2Cap.CapK

end
end

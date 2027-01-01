module

public import Mathlib
public import Submission.M13
public meta import Submission.M3
public import Submission.M30
public import Submission.M37
public import Submission.M5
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
# Modular route, top layer: APSP from an all-edges Exact Triangle solver at a rate

The integer route of Liu v1 (§integer) is used through the *upstream* reduction
`Light.Filter2.apsp_of_ae` (all-edges Exact Triangle ⇒ min-plus ⇒ APSP, verified upstream).
All-edges Exact Triangle asks for each pair `(a,b)` whether some `c` has
`w(a,b)+w(b,c)+w(a,c)=0`; this is exactly the *count* of integer solutions of
`X_{ac}+Y_{cb}=Z_{ab}` being positive, which Liu's filter + listing computes (Lemma filter,
packing, carry witnesses; no prefix-minimum loop is needed).

`AERate a` is the rate-level native interface: for every `ε>0` a Light solver of `aeTask` whose
fuel is `O(n^{a+ε})` along polynomial magnitude windows. Everything here is proved.
-/

namespace APSPResearch
namespace Modular

open Filter ThreeSumApsp Light

/-- **Native all-edges rate.** For every `ε > 0` there is a Light solver of all-edges Exact
Triangle with polynomial need whose fuel is `O(n^{a+ε})` for weights bounded by `n^degree`. -/
def AERate (a : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (P : Program) (entry : ℕ) (fuel : ℕ → ℕ → ℕ) (need : ℕ → ℕ → Need),
    Solves Light.Sec3.aeTask P entry fuel need ∧ PolyNeed need ∧
    ∀ degree : ℕ, ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, ∀ U : ℕ, 1 ≤ U → U ≤ n ^ degree →
      (fuel n U : ℝ) ≤ C * (n : ℝ) ^ (a + ε)


/-- `fullFoldAPSP_of_ae` for an arbitrary rational exponent `r`. -/
theorem apsp_of_ae_rat {T : ℕ → ℝ → ℝ} {a : ℝ} {r : ℚ}
    (ha : 2 ≤ a) (ha' : a < (r : ℝ)) (hr : 0 ≤ r)
    (hT : SolvedIn Light.Sec3.aeTask T)
    (hcost : ∀ c κ : ℝ, 1 ≤ c → 0 ≤ κ → ∃ C : ℝ,
      ∀ᶠ n : ℕ in atTop, T n (c * (n : ℝ) ^ (κ + 1)) ≤ C * (n : ℝ) ^ a) :
    EndStatement.APSP.SolvedInTime r := by
  let padded (n : ℕ) (u : ℝ) := max ((n : ℝ) ^ 2) (T n u)
  have hPadded : SolvedIn Light.Sec3.aeTask padded := hT.mono fun n u _ _ => le_max_right _ _
  have hGrowth (c κ : ℝ) (hc : 1 ≤ c) (hκ : 0 ≤ κ) :
      IsPowPolylog (fun n : ℕ => padded n (c * (n : ℝ) ^ (κ + 1))) a := by
    obtain ⟨C, hC⟩ := hcost c κ hc hκ
    apply Light.Filter2.isPowPolylog_of_eventually_le (C := max 1 C)
    filter_upwards [hC, eventually_ge_atTop 1] with n hn hOne
    have hBase : (1 : ℝ) ≤ n := by exact_mod_cast hOne
    have hSq : (n : ℝ)^2 ≤ (n : ℝ)^a := by
      have h := Real.rpow_le_rpow_of_exponent_le hBase ha
      simpa only [Real.rpow_two] using h
    refine ⟨(sq_nonneg _).trans (le_max_left _ _), max_le ?_ ?_⟩
    · calc
        (n : ℝ)^2 ≤ (n : ℝ)^a := hSq
        _ ≤ max 1 C * (n : ℝ)^a := by
          simpa only [one_mul] using
            mul_le_mul_of_nonneg_right (le_max_left (1 : ℝ) C) (Real.rpow_nonneg (by positivity) _)
    · exact hn.trans <|
        mul_le_mul_of_nonneg_right (le_max_right (1 : ℝ) C) (Real.rpow_nonneg (by positivity) _)
  have hAPSP := Light.Filter2.apsp_of_ae ha hPadded (fun _ _ _ => le_max_left _ _) hGrowth
  exact (hAPSP.solvedInTime ha').endStatement rfl hr

/-- **APSP from a native all-edges rate.** If `AERate a` with `2 ≤ a < r`, then APSP is solved
in `O(n^r)` on the end-statement word RAM. -/
theorem apsp_of_AERate {a : ℝ} {r : ℚ} (ha : 2 ≤ a) (har : a < (r : ℝ)) (hr : 0 ≤ r)
    (hAE : AERate a) : EndStatement.APSP.SolvedInTime r := by
  set ε : ℝ := ((r : ℝ) - a) / 2 with hεdef
  have hε : 0 < ε := by rw [hεdef]; linarith
  obtain ⟨P, entry, fuel, need, hSolve, hNeed, hFuel⟩ := hAE ε hε
  let positiveFuel (n U : ℕ) := if U = 0 then 0 else fuel n U
  have hSolve' : SolvedIn Light.Sec3.aeTask (timeUpTo positiveFuel) := by
    refine ⟨P, entry, fuel, need, hNeed, hSolve, ?_⟩
    intro n U u _ hU hu
    simpa only [positiveFuel, if_neg (by omega : U ≠ 0)] using le_timeUpTo positiveFuel n hu
  refine apsp_of_ae_rat (a := a + ε) (by linarith) (by rw [hεdef]; linarith) hr hSolve' ?_
  intro c κ hc hκ
  obtain ⟨degree, hDegree⟩ := exists_nat_ge (κ + 1)
  obtain ⟨C, hC⟩ := hFuel (degree + 1)
  have hLarge := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop c)
  refine ⟨max 0 C, ?_⟩
  filter_upwards [hC, hLarge, eventually_ge_atTop (1 : ℕ)] with n hn hlarge hn1
  have hPow : 0 ≤ (n : ℝ) ^ (a + ε) := Real.rpow_nonneg (by positivity) _
  have hMag : 0 ≤ c * (n : ℝ) ^ (κ + 1) :=
    mul_nonneg (by linarith) (Real.rpow_nonneg (by positivity) _)
  apply timeUpTo_le
  intro U hu
  rw [max_eq_left hMag] at hu
  by_cases hU : U = 0
  · simp only [positiveFuel, if_pos hU, Nat.cast_zero]
    exact mul_nonneg (le_max_left _ _) hPow
  · simp only [positiveFuel, if_neg hU]
    have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    have hP := Real.rpow_le_rpow_of_exponent_le hnR hDegree
    rw [Real.rpow_natCast] at hP
    have hBound : (U : ℝ) ≤ (n : ℝ) ^ (degree + 1) := by
      calc (U : ℝ) ≤ c * (n : ℝ) ^ (κ + 1) := hu
        _ ≤ (n : ℝ) * (n : ℝ) ^ degree :=
          mul_le_mul hlarge hP (Real.rpow_nonneg (by positivity) _) (by positivity)
        _ = _ := by rw [pow_succ']
    have hU' : U ≤ n ^ (degree + 1) := by exact_mod_cast hBound
    exact (hn U (by omega) hU').trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hPow)

end Modular
end APSPResearch

end
end

section

@[expose] public section


/-!
# Modular route: the single-chart listing task and the cyclic count task (native interfaces)

`listTask` is Liu v1 Theorem `listing` with one chart (`a = 0`): given residues
`X_{ik}, Y_{kj}, Z_{ij}` modulo a power of two `q = Θ(n^p)`, 0/1 masks `EX, EY` on the two input
arrays, a 0/1 request mask `RQ` on the outputs, and a cap `K` that bounds the number of solutions
at every requested pair, write every triple `(i,j,k)` with
`RQ i j = 1, EX i k = 1, EY k j = 1, X_{ik}+Y_{kj} ≡ Z_{ij} (mod q)`, each exactly once
(in some order), and return their number.

`countTask` is the complete cyclic count (Liu Lemma `impl` with cyclic coefficients): for an
arbitrary modulus `q ≥ 1`, write `#{k | EX i k = 1 ∧ EY k j = 1 ∧ X_{ik}+Y_{kj} ≡ Z_{ij} (mod q)}`
at cell `i*n+j`.

Layout conventions (memory pitfalls, see memory note *native spec pitfalls*):
* every array is given by an absolute Light address below the free pointer `fr` (Light words are
  unbounded integers limited only by `lim.word`; there are no narrow raw words here);
* no choice: the output order is existential (`∃ L`), never a `Finset.toList`.
-/

namespace APSPResearch
namespace Modular

open Filter Light

/-! ## Instances -/

/-- A single-chart listing instance. All matrices are `n × n`, row-major, cell `i*n+j`. -/
structure ListInst : Type where
  n : ℕ
  /-- Power-of-two modulus. -/
  q : ℕ
  /-- Cap on the number of solutions at each requested pair. -/
  K : ℕ
  x : ℕ
  y : ℕ
  z : ℕ
  ex : ℕ
  ey : ℕ
  rq : ℕ
  out : ℕ
  outLen : ℕ
  X : List ℤ
  Y : List ℤ
  Z : List ℤ
  EX : List ℤ
  EY : List ℤ
  RQ : List ℤ

/-- Matrix entry `(i,j)` of a row-major list. -/
def mget (L : List ℤ) (n i j : ℕ) : ℤ := L.getD (i * n + j) 0

/-- The solution triples `(i,j,k)` of a listing instance. -/
def listSols (x : ListInst) : Finset (ℕ × ℕ × ℕ) :=
  ((Finset.range x.n) ×ˢ (Finset.range x.n) ×ˢ (Finset.range x.n)).filter fun t =>
    mget x.RQ x.n t.1 t.2.1 = 1 ∧ mget x.EX x.n t.1 t.2.2 = 1 ∧ mget x.EY x.n t.2.2 t.2.1 = 1 ∧
      (mget x.X x.n t.1 t.2.2 + mget x.Y x.n t.2.2 t.2.1 - mget x.Z x.n t.1 t.2.1) % (x.q : ℤ) = 0

/-- Three words per triple. -/
def encTriples (L : List (ℕ × ℕ × ℕ)) : List ℤ :=
  L.flatMap fun t => [(t.1 : ℤ), (t.2.1 : ℤ), (t.2.2 : ℤ)]

/-- Entries lie in `[0,m)`. -/
def AllIn (L : List ℤ) (m : ℕ) : Prop := ∀ v ∈ L, 0 ≤ v ∧ v < (m : ℤ)

/-- 0/1 entries. -/
def AllBit (L : List ℤ) : Prop := ∀ v ∈ L, v = 0 ∨ v = 1

/-- Valid listing instance lying below the free pointer. -/
structure ListInst.Pre (x : ListInst) (μ : ℕ → ℤ) (fr : ℕ) : Prop where
  n_pos : 1 ≤ x.n
  q_pow : ∃ e : ℕ, x.q = 2 ^ e
  lenX : x.X.length = x.n * x.n
  lenY : x.Y.length = x.n * x.n
  lenZ : x.Z.length = x.n * x.n
  lenEX : x.EX.length = x.n * x.n
  lenEY : x.EY.length = x.n * x.n
  lenRQ : x.RQ.length = x.n * x.n
  segX : Seg μ x.x x.X
  segY : Seg μ x.y x.Y
  segZ : Seg μ x.z x.Z
  segEX : Seg μ x.ex x.EX
  segEY : Seg μ x.ey x.EY
  segRQ : Seg μ x.rq x.RQ
  inX : AllIn x.X x.q
  inY : AllIn x.Y x.q
  inZ : AllIn x.Z x.q
  bitEX : AllBit x.EX
  bitEY : AllBit x.EY
  bitRQ : AllBit x.RQ
  belowX : x.x + x.n * x.n ≤ x.out
  belowY : x.y + x.n * x.n ≤ x.out
  belowZ : x.z + x.n * x.n ≤ x.out
  belowEX : x.ex + x.n * x.n ≤ x.out
  belowEY : x.ey + x.n * x.n ≤ x.out
  belowRQ : x.rq + x.n * x.n ≤ x.out
  belowOut : x.out + x.outLen ≤ fr
  /-- The sparse output cap at every requested pair. -/
  cap : ∀ i < x.n, ∀ j < x.n, mget x.RQ x.n i j = 1 →
    ((listSols x).filter fun t => t.1 = i ∧ t.2.1 = j).card ≤ x.K
  /-- Room for the output. -/
  room : 3 * (listSols x).card ≤ x.outLen

/-- **Single-chart listing** `list(n,q,K,x,y,z,ex,ey,rq,out,outLen,fr)`: writes every solution
triple once, returns their number, and changes no other cell below `fr`. -/
def listTask : TaskN where
  Inst := ListInst
  pars x := [x.n, x.q, x.K]
  args x := [x.n, x.q, x.K, x.x, x.y, x.z, x.ex, x.ey, x.rq, x.out, x.outLen]
  Pre := ListInst.Pre
  Post x μ fr res μ' := ∃ L : List (ℕ × ℕ × ℕ), L.Nodup ∧ (∀ t, t ∈ L ↔ t ∈ listSols x) ∧
    res = L.length ∧ Seg μ' x.out (encTriples L) ∧ KeptBut μ μ' fr x.out x.outLen

/-- A complete cyclic count instance: same arrays as a listing instance without requests,
cap or output list; `cnt` receives `n²` counts. The modulus `q ≥ 1` is arbitrary (CRT products
of a power of two and a prime occur in the filter search). -/
structure CountInst : Type where
  n : ℕ
  q : ℕ
  x : ℕ
  y : ℕ
  z : ℕ
  ex : ℕ
  ey : ℕ
  cnt : ℕ
  X : List ℤ
  Y : List ℤ
  Z : List ℤ
  EX : List ℤ
  EY : List ℤ

/-- The count at output `(i,j)`. -/
def countAt (x : CountInst) (i j : ℕ) : ℕ :=
  ((Finset.range x.n).filter fun k =>
    mget x.EX x.n i k = 1 ∧ mget x.EY x.n k j = 1 ∧
      (mget x.X x.n i k + mget x.Y x.n k j - mget x.Z x.n i j) % (x.q : ℤ) = 0).card

/-- All counts, row-major. -/
def countList (x : CountInst) : List ℤ :=
  (List.range (x.n * x.n)).map fun c => (countAt x (c / x.n) (c % x.n) : ℤ)

structure CountInst.Pre (x : CountInst) (μ : ℕ → ℤ) (fr : ℕ) : Prop where
  n_pos : 1 ≤ x.n
  q_pos : 1 ≤ x.q
  lenX : x.X.length = x.n * x.n
  lenY : x.Y.length = x.n * x.n
  lenZ : x.Z.length = x.n * x.n
  lenEX : x.EX.length = x.n * x.n
  lenEY : x.EY.length = x.n * x.n
  segX : Seg μ x.x x.X
  segY : Seg μ x.y x.Y
  segZ : Seg μ x.z x.Z
  segEX : Seg μ x.ex x.EX
  segEY : Seg μ x.ey x.EY
  inX : AllIn x.X x.q
  inY : AllIn x.Y x.q
  inZ : AllIn x.Z x.q
  bitEX : AllBit x.EX
  bitEY : AllBit x.EY
  belowX : x.x + x.n * x.n ≤ x.cnt
  belowY : x.y + x.n * x.n ≤ x.cnt
  belowZ : x.z + x.n * x.n ≤ x.cnt
  belowEX : x.ex + x.n * x.n ≤ x.cnt
  belowEY : x.ey + x.n * x.n ≤ x.cnt
  belowCnt : x.cnt + x.n * x.n ≤ fr

/-- **Complete cyclic count** `count(n,q,x,y,z,ex,ey,cnt,fr)`. -/
def countTask : TaskN where
  Inst := CountInst
  pars x := [x.n, x.q]
  args x := [x.n, x.q, x.x, x.y, x.z, x.ex, x.ey, x.cnt]
  Pre := CountInst.Pre
  Post x μ fr _ μ' := Seg μ' x.cnt (countList x) ∧ KeptBut μ μ' fr x.cnt (x.n * x.n)

/-! ## Rate predicates -/


/-- **Complete cyclic counts** (Liu Lemma impl): time `O(n^{9/4+ε} q^{1+ε})` for every `ε > 0`,
for every modulus `q ≤ n^κ`. (`9/4 = M(1,1,1)` on Uznański's curve.) -/
def CountRate : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (P : Program) (entry : ℕ) (T : List ℕ → ℕ) (need : List ℕ → Need),
    SolvesN countTask P entry T need ∧ PolyNeedN need ∧
    ∀ κ : ℕ, ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, ∀ q : ℕ, 1 ≤ q → q ≤ n ^ κ →
      (T [n, q] : ℝ) ≤ C * (n : ℝ) ^ ((9 : ℝ) / 4 + ε) * (q : ℝ) ^ (1 + ε)

end Modular
end APSPResearch

end
end

section

@[expose] public section


/-!
# R6: buckets and recovery from three moments (Liu Lemma `bucket`)

Interfaces:
* `UniqueNbr n K S pool`: for every nonempty set `T ⊆ [n]` of at most `K` names, some seed
  `σ < S` has a pool containing exactly one element of `T`. This is what peeling needs
  (Liu: "every nonempty remaining set has a singleton").
* `bucketTask`: write `S` pool tables (GUV construction: polynomials over `F_{2^e}`, an
  irreducible `E`, seeds `α`, buckets `(f^{h^j} mod E)(α)`, long buckets split).
* `peelTask`: from the three moments `Σ (k+1)^e`, `e = 0,1,2`, of every (requested pair, seed,
  pool), recover the solution sets (singleton test `M₀M₂ = M₁²`, queue of changed buckets).
* `momTask`: the moments themselves for one seed — the interface of Appendix A
  (`ModMoments`).
-/

namespace APSPResearch
namespace Modular

open Filter Light


/-- Pool sizes and ranges. -/
def PoolShape (n S Pn w : ℕ) (pool : ℕ → ℕ → ℕ) : Prop :=
  (∀ σ < S, ∀ k < n, pool σ k < Pn) ∧
    ∀ σ < S, ∀ P < Pn, ((Finset.range n).filter fun k => pool σ k = P).card ≤ w




/-! ## Native tasks -/

/-- Pool tables: `S` tables of `n` words at `pt`, table `σ` at `pt + σ*n`. -/
structure BucketInst : Type where
  n : ℕ
  K : ℕ
  pt : ℕ




/-! ## The moment task (interface of Appendix A) -/

/-- One-seed moment instance: a listing instance plus one pool table (`n` words at `pt`, values
`< Pn`, pool sizes `≤ w`). Output: for every requested `(i,j)` and pool `P < Pn` the three
moments, at `out + ((i*n+j)*Pn + P)*3 + e`; unrequested cells hold `0`. -/
structure MomInst : Type where
  L : ListInst
  Pn : ℕ
  w : ℕ
  pt : ℕ
  pool : ℕ → ℕ


structure MomInst.Pre (x : MomInst) (μ : ℕ → ℤ) (fr : ℕ) : Prop where
  list : ListInst.Pre { x.L with outLen := x.L.n * x.L.n * x.Pn * 3 } μ x.pt
  segPool : Seg μ x.pt ((List.range x.L.n).map fun k => (x.pool k : ℤ))
  poolShape : PoolShape x.L.n 1 x.Pn x.w (fun _ => x.pool)
  belowPt : x.pt + x.L.n ≤ fr
  outLen : x.L.outLen = x.L.n * x.L.n * x.Pn * 3




end Modular
end APSPResearch

end
end

section

@[expose] public section


/-!
# R6-N1 bucket preparation (prefix `ModBk`): the program

The native preparation of the GUV pool tables `rcG Md n K` (ModRcGuv) for a fixed digit count
`Md` (`Md = rcMofEps (ε/4)` in the final theorem).

Procedures of `bkProg Md` (indices fixed):
* 0 `main(n, K, pt, fr)`: locals `4 h, 5 L, 6 R, 7 w, 8 P, 9 V, 10 FT, 11 BB, 12 CN, 13 RK,
  14 ES, 15 σ, 16 dummy`;
* 1 `hp(K) = rcH Md K` (linear search `h^Md < K`);
* 2 `lg(n) = Nat.log 2 n + 2`;
* 3 `wd(n, K) = ⌈n/K⌉`;
* 4 upstream `sieve(2n, fr, fr + 2n)`, 5 `first(n, out)`: the first listed prime `≥ n`;
* 6 upstream `emod`;
* 7 `pow(xa, h, P, dst, ES)`: `mem[dst] := mem[xa]^h mod P`;
* 8 `col(k, P, h, FT, n, ES)`: column `k` of the table `F[j][k] = rcF P h j k` at `FT + j n + k`;
* 9 `ftab(n, P, h, FT, ES)`;
* 10 `dig(σ, k, n, R, FT, ES, dst)`: `mem[dst] := Σ_j (F[j][k] mod (σ+1)) R^j`;
* 11 `digs(σ, n, R, FT, BB, ES)`: the buckets `BB[k]`;
* 12 `clear(a, len)`;
* 13 `cnt(n, w, BB, CN, RK)`: chunk counts `CN[v] = ⌈c_v/w⌉`, `RK[v] = c_v mod w`;
* 14 `pre(V, CN)`: prefix sums (`CN[v] = rcStart`);
* 15 `spl(n, w, BB, CN, RK, OUT)`: `OUT[k] = rcSplit`;
* 16 `seed(σ, n, R, w, V, FT, BB, CN, RK, ES, OUT)`.

Memory from `fr`: the sieve list (`2n` cells) and table (`2n+1`), `F` (`Md n`), `BB` (`n`), `CN`
and `RK` (`V = R^Md` each), the emod scratch `ES`.
-/

namespace APSPResearch
namespace Modular

open Light

/-- `e^j` as an expression. -/
def bkPowE (e : Expr) : ℕ → Expr
  | 0 => k 1
  | j + 1 => bkPowE e j *' e

/-! ## Procedure indices -/

abbrev bkIH : ℕ := 1
abbrev bkILg : ℕ := 2
abbrev bkIW : ℕ := 3
abbrev bkISv : ℕ := 4
abbrev bkIFi : ℕ := 5
abbrev bkIEm : ℕ := 6
abbrev bkIPw : ℕ := 7
abbrev bkICol : ℕ := 8
abbrev bkIFt : ℕ := 9
abbrev bkIDig : ℕ := 10
abbrev bkIDigs : ℕ := 11
abbrev bkICl : ℕ := 12
abbrev bkICnt : ℕ := 13
abbrev bkIPre : ℕ := 14
abbrev bkISpl : ℕ := 15
abbrev bkISeed : ℕ := 16

/-! ## Bodies -/












/-- The bucket of name `k` (local 5), read from `BB` (local 2). -/
abbrev bkX : Expr := M (v 2 +' v 5)





/-- The bucket of name `k` (local 6), read from `BB` (local 2). -/
abbrev bkY : Expr := M (v 2 +' v 6)







end Modular
end APSPResearch

end
end

section

@[expose] public section


/-!
# R4 math: short tests, packing, carry witnesses, exact counts (Liu §integer)

Pure mathematics of the integer reduction, independent of the Light layer.

* `modFh` is Liu's multiplier hash `h(x) = ⌊g (b x mod r) / r⌋`.
* A *stage* `(r,b,g)` passes `(x,y,z)` when `h(x)+h(y)-h(z) ∈ {0,-1} (mod g)`.
* With two stages, offsets `o ∈ {0,1}²` and lifts `l ∈ {0,1}²` the mixed-radix packing turns
  "both stages pass with these offsets/lifts" into one congruence modulo `q = 4 g₁ g₂`.
* `modCarryBad` is the two-bit carry pattern test (Liu eq. (carry)).
-/

namespace APSPResearch
namespace Modular

/-- One hash stage: prime-ish modulus `r ≥ 1`, multiplier `b`, target range `g ≥ 1`. -/
structure HStage where
  r : ℕ
  b : ℕ
  g : ℕ
  deriving DecidableEq

/-- Liu's hash `h(x) = ⌊g·(b x mod r)/r⌋ ∈ [0,g)`. -/
def modFh (s : HStage) (x : ℤ) : ℤ := (s.g : ℤ) * ((s.b * x) % s.r) / s.r

/-- The stage passes `(x,y,z)` with offset `o ∈ {0,1}`: `h x + h y ≡ h z - o (mod g)`. -/
def HStage.passO (s : HStage) (o : ℕ) (x y z : ℤ) : Prop :=
  (modFh s x + modFh s y - modFh s z + o) % s.g = 0

/-- The stage passes with some offset. -/
def HStage.pass (s : HStage) (x y z : ℤ) : Prop := s.passO 0 x y z ∨ s.passO 1 x y z

instance (s : HStage) (o : ℕ) (x y z : ℤ) : Decidable (s.passO o x y z) := by
  unfold HStage.passO; infer_instance

instance (s : HStage) (x y z : ℤ) : Decidable (s.pass x y z) := by
  unfold HStage.pass; infer_instance


/-- The packed left/right value of a pair of stages: `h₁(x) + 2g₁·h₂(x)`. -/
def modPk (s₁ s₂ : HStage) (x : ℤ) : ℤ := modFh s₁ x + 2 * s₁.g * modFh s₂ x

/-- Target digit in one coordinate: `((h(z) - o) mod g) + l·g`. -/
def modTgtDigit (s : HStage) (o l : ℕ) (z : ℤ) : ℤ := (modFh s z - o) % s.g + l * s.g

/-- Packed target for offsets `(o₁,o₂)` and lifts `(l₁,l₂)`. -/
def modPkTarget (s₁ s₂ : HStage) (o₁ o₂ l₁ l₂ : ℕ) (z : ℤ) : ℤ :=
  modTgtDigit s₁ o₁ l₁ z + 2 * s₁.g * modTgtDigit s₂ o₂ l₂ z

/-- The packed modulus `q = 4 g₁ g₂`. -/
def modPkMod (s₁ s₂ : HStage) : ℕ := 4 * s₁.g * s₂.g

/-- Combos: offsets and lifts, `ol = (o₁,o₂,l₁,l₂) ∈ {0,1}⁴`, encoded as `c < 16`. -/
def modCombo (c : ℕ) : ℕ × ℕ × ℕ × ℕ := (c % 2, c / 2 % 2, c / 4 % 2, c / 8 % 2)




/-! ## Carry witnesses -/

/-- Two bits of `v` at positions `pos, pos+1`, as a number `< 4`. -/
def modBit2 (v : ℕ) (pos : ℕ) : ℕ := v / 2 ^ pos % 4



/-! ## Short-test counting lemmas (Liu Lemma filter, proof) -/

set_option linter.unusedVariables false in
/-- Many primes in `(g, 2Q]`: at least `Q/(C log Q) - g`. (Reuse
`Nat.exists_forall_mul_div_log_le_card_primes`.) -/
def modPrimes_window.stmt (_ : ∃ c : ℝ, 0 < c ∧ ∀ Q g : ℕ, 4 ≤ Q →
    c * (Q / Real.log Q) - g ≤
      (((Finset.Ioc g (2 * Q)).filter Nat.Prime).card : ℝ)) :
    Prop := True

set_option linter.unusedVariables false in
/-- A nonzero integer of absolute value below `3·2^H` has at most `H+2` distinct prime
divisors. -/
def modPrimeDivisors_le.stmt (H : ℕ) (v : ℤ) (hv : v ≠ 0) (hlt : |v| < 3 * 2 ^ H) (_ :
    (v.natAbs.primeFactors).card ≤ H + 2) :
    Prop := True


end Modular
end APSPResearch

end
end

section

@[expose] public section


/-!
# R4 native: all-edges Exact Triangle from single-chart listing (Liu §integer)

Data flow of the driver (all inside one Light program, `n×n` arrays row-major):
1. shift: `X_{ik} = AC(i,k)+U`, `Y_{kj} = BC(j,k)+U`, `Z_{ij} = 2U-AB(i,j)`, all in `[0,2^H)`
   with `H = bits(4U)`; then `w(a,b)+w(b,c)+w(a,c)=0 ⟺ X_{ac}+Y_{cb}=Z_{ab}`;
2. `filterTask`: classes of outputs and per class two hash stages (Liu Lemma filter, `t = 2`);
3. for each class `c` and combo `o < 16`: `prepTask` (packed arrays, all-ones masks) and
   `countTask` modulo `q = 4g₁g₂` — the pass counts;
4. for each class, combo, position `pos < H` and carry-bad pattern: `prepTask` with the pattern
   masks and `listTask` with cap `Kf` — every listed triple is a false pass;
5. `tallyTask`: number of distinct false triples per output; flag = `[Σ counts − tally > 0]`.
-/

namespace APSPResearch
namespace Modular

open Filter Light

/-! ## Filter data -/

/-- The two stages of class `c`, from per-class words `(r₁,b₁,r₂,b₂)` and global `g₁,g₂`. -/
def modStages (g₁ g₂ : ℕ) (rb : ℕ × ℕ × ℕ × ℕ) : HStage × HStage :=
  (⟨rb.1, rb.2.1, g₁⟩, ⟨rb.2.2.1, rb.2.2.2, g₂⟩)

/-- `k` is a false pass at output `(i,j)` for class data. -/
def modFalsePass (n : ℕ) (X Y Z : List ℤ) (g₁ g₂ : ℕ) (cls : ℕ → ℕ) (rb : ℕ → ℕ × ℕ × ℕ × ℕ)
    (i j k : ℕ) : Prop :=
  let s := modStages g₁ g₂ (rb (cls (i * n + j)))
  s.1.pass (mget X n i k) (mget Y n k j) (mget Z n i j) ∧
    s.2.pass (mget X n i k) (mget Y n k j) (mget Z n i j) ∧
    mget X n i k + mget Y n k j ≠ mget Z n i j

instance (n : ℕ) (X Y Z : List ℤ) (g₁ g₂ : ℕ) (cls : ℕ → ℕ) (rb : ℕ → ℕ × ℕ × ℕ × ℕ)
    (i j k : ℕ) : Decidable (modFalsePass n X Y Z g₁ g₂ cls rb i j k) := by
  unfold modFalsePass; infer_instance

/-- Memory words of filter data: header `[g₁,g₂,m,Kf]`, then `cls` (`n²` words), then four
words per class. Addresses inside are relative to the region start. -/
def modFilterWords (n g₁ g₂ m Kf : ℕ) (cls : ℕ → ℕ) (rb : ℕ → ℕ × ℕ × ℕ × ℕ) : List ℤ :=
  [(g₁ : ℤ), g₂, m, Kf] ++ (List.range (n * n)).map (fun c => (cls c : ℤ)) ++
    (List.range m).flatMap fun c => [((rb c).1 : ℤ), (rb c).2.1, (rb c).2.2.1, (rb c).2.2.2]

/-- Bound on the hash moduli `r` (statement fix: covers Liu's `r ≤ 2⌈H g log³(2n)⌉`, `g ≤ 4n`). -/
def modRBound (n H : ℕ) : ℕ := 64 * (H + 1) * (n + 1) ^ 4

/-- Properties of filter data consumed by the driver. -/
structure ModFilterGood (n H : ℕ) (X Y Z : List ℤ) (capFn clsFn : List ℕ → ℕ)
    (g₁ g₂ m Kf : ℕ) (cls : ℕ → ℕ) (rb : ℕ → ℕ × ℕ × ℕ × ℕ) : Prop where
  g₁_pow : ∃ e, g₁ = 2 ^ e
  g₂_pow : ∃ e, g₂ = 2 ^ e
  two_le_g₁ : 2 ≤ g₁
  two_le_g₂ : 2 ≤ g₂
  g_lo : (n : ℝ) ^ (modP : ℝ) ≤ (g₁ * g₂ : ℕ)
  g_hi : ((g₁ * g₂ : ℕ) : ℝ) ≤ 4 * (n : ℝ) ^ (modP : ℝ)
  m_le : m ≤ clsFn [n, H]
  Kf_le : Kf ≤ capFn [n, H]
  cls_lt : ∀ c < n * n, cls c < m
  r_pos : ∀ c < m, 1 ≤ (rb c).1 ∧ 1 ≤ (rb c).2.2.1
  rb_le : ∀ c < m, (rb c).2.1 < (rb c).1 ∧ (rb c).1 ≤ modRBound n H ∧
    (rb c).2.2.2 < (rb c).2.2.1 ∧ (rb c).2.2.1 ≤ modRBound n H
  false_le : ∀ i < n, ∀ j < n,
    ((Finset.range n).filter fun k => modFalsePass n X Y Z g₁ g₂ cls rb i j k).card ≤ Kf

/-- Filter search instance: nonnegative `H`-bit arrays and an output region. -/
structure FilterInst : Type where
  n : ℕ
  H : ℕ
  x : ℕ
  y : ℕ
  z : ℕ
  fd : ℕ
  fdLen : ℕ
  X : List ℤ
  Y : List ℤ
  Z : List ℤ

structure FilterInst.Pre (clsFn : List ℕ → ℕ) (x : FilterInst) (μ : ℕ → ℤ) (fr : ℕ) : Prop where
  n_pos : 1 ≤ x.n
  H_pos : 1 ≤ x.H
  lenX : x.X.length = x.n * x.n
  lenY : x.Y.length = x.n * x.n
  lenZ : x.Z.length = x.n * x.n
  segX : Seg μ x.x x.X
  segY : Seg μ x.y x.Y
  segZ : Seg μ x.z x.Z
  inX : AllIn x.X (2 ^ x.H)
  inY : AllIn x.Y (2 ^ x.H)
  inZ : AllIn x.Z (2 ^ x.H)
  belowX : x.x + x.n * x.n ≤ x.fd
  belowY : x.y + x.n * x.n ≤ x.fd
  belowZ : x.z + x.n * x.n ≤ x.fd
  room : 4 + x.n * x.n + 4 * clsFn [x.n, x.H] ≤ x.fdLen
  belowFd : x.fd + x.fdLen ≤ fr



/-! ## Preparing one listing / count call -/

/-- A carry pattern: position and the three two-bit values; `none` means all-ones masks. -/
abbrev ModPattern := Option (ℕ × ℕ × ℕ × ℕ)

/-- Prep instance: filter data (ghost, with its memory image at `fd`), a class, a combo, an
optional pattern, the shifted arrays and six output arrays. -/
structure PrepInst : Type where
  n : ℕ
  H : ℕ
  fd : ℕ
  g₁ : ℕ
  g₂ : ℕ
  m : ℕ
  Kf : ℕ
  cls : ℕ → ℕ
  rb : ℕ → ℕ × ℕ × ℕ × ℕ
  c : ℕ
  combo : ℕ
  pat : ModPattern
  x : ℕ
  y : ℕ
  z : ℕ
  X : List ℤ
  Y : List ℤ
  Z : List ℤ
  /-- Output base: six consecutive `n²` arrays `X̃,Ỹ,Z̃,EX,EY,RQ`. -/
  o : ℕ

/-- The six arrays written by `prepTask`. -/
def prepArrays (x : PrepInst) : List ℤ :=
  let s := modStages x.g₁ x.g₂ (x.rb x.c)
  let co := modCombo x.combo
  let cell (f : ℕ → ℕ → ℤ) : List ℤ := (List.range (x.n * x.n)).map fun e => f (e / x.n) (e % x.n)
  let bitOk (v : ℤ) (pos b : ℕ) : Bool := modBit2 v.toNat pos == b
  cell (fun i k => modPk s.1 s.2 (mget x.X x.n i k)) ++
  cell (fun k j => modPk s.1 s.2 (mget x.Y x.n k j)) ++
  cell (fun i j => modPkTarget s.1 s.2 co.1 co.2.1 co.2.2.1 co.2.2.2 (mget x.Z x.n i j)) ++
  cell (fun i k => match x.pat with
    | none => 1 | some (pos, xb, _, _) => if bitOk (mget x.X x.n i k) pos xb then 1 else 0) ++
  cell (fun k j => match x.pat with
    | none => 1 | some (pos, _, yb, _) => if bitOk (mget x.Y x.n k j) pos yb then 1 else 0) ++
  cell (fun i j => if x.cls (i * x.n + j) = x.c ∧ (match x.pat with
    | none => true | some (pos, _, _, zb) => bitOk (mget x.Z x.n i j) pos zb) = true then 1 else 0)

structure PrepInst.Pre (x : PrepInst) (μ : ℕ → ℤ) (fr : ℕ) : Prop where
  n_pos : 1 ≤ x.n
  segFd : Seg μ x.fd (modFilterWords x.n x.g₁ x.g₂ x.m x.Kf x.cls x.rb)
  c_lt : x.c < x.m
  combo_lt : x.combo < 16
  r_pos : 1 ≤ (x.rb x.c).1 ∧ 1 ≤ (x.rb x.c).2.2.1
  g_pos : 1 ≤ x.g₁ ∧ 1 ≤ x.g₂
  g_le : x.g₁ * x.g₂ ≤ 4 * x.n
  rb_le : (x.rb x.c).2.1 < (x.rb x.c).1 ∧ (x.rb x.c).1 ≤ modRBound x.n x.H ∧
    (x.rb x.c).2.2.2 < (x.rb x.c).2.2.1 ∧ (x.rb x.c).2.2.1 ≤ modRBound x.n x.H
  pat_ok : ∀ pos xb yb zb, x.pat = some (pos, xb, yb, zb) → pos < x.H ∧ xb < 4 ∧ yb < 4 ∧ zb < 4
  lenX : x.X.length = x.n * x.n
  lenY : x.Y.length = x.n * x.n
  lenZ : x.Z.length = x.n * x.n
  segX : Seg μ x.x x.X
  segY : Seg μ x.y x.Y
  segZ : Seg μ x.z x.Z
  inX : AllIn x.X (2 ^ x.H)
  inY : AllIn x.Y (2 ^ x.H)
  inZ : AllIn x.Z (2 ^ x.H)
  belowFd : x.fd + (4 + x.n * x.n + 4 * x.m) ≤ x.o
  belowX : x.x + x.n * x.n ≤ x.o
  belowY : x.y + x.n * x.n ≤ x.o
  belowZ : x.z + x.n * x.n ≤ x.o
  belowO : x.o + 6 * (x.n * x.n) ≤ fr




/-! ## Tally of distinct false triples -/

/-- `N` triples at `tr` (three words each, coordinates `< n`), a tally array at `out`. -/
structure TallyInst : Type where
  n : ℕ
  N : ℕ
  tr : ℕ
  out : ℕ
  L : List (ℕ × ℕ × ℕ)

/-- Distinct `k` listed at `(i,j)`. -/
def tallyAt (x : TallyInst) (i j : ℕ) : ℕ :=
  ((x.L.toFinset).filter fun t => t.1 = i ∧ t.2.1 = j).card

structure TallyInst.Pre (x : TallyInst) (μ : ℕ → ℤ) (fr : ℕ) : Prop where
  n_pos : 1 ≤ x.n
  len : x.L.length = x.N
  seg : Seg μ x.tr (encTriples x.L)
  lt : ∀ t ∈ x.L, t.1 < x.n ∧ t.2.1 < x.n ∧ t.2.2 < x.n
  below : x.tr + 3 * x.N ≤ x.out
  belowOut : x.out + x.n * x.n ≤ fr

/-- **Tally** (Liu: "Sort by (i,j,k) to remove duplicates"). -/
def tallyTask : TaskN where
  Inst := TallyInst
  pars x := [x.n, x.N]
  args x := [x.n, x.N, x.tr, x.out]
  Pre := TallyInst.Pre
  Post x μ fr _ μ' :=
    Seg μ' x.out ((List.range (x.n * x.n)).map fun e => (tallyAt x (e / x.n) (e % x.n) : ℤ)) ∧
      KeptBut μ μ' fr x.out (x.n * x.n)

/-- Sorting time `O((N+n²) log(N+n²))`. -/
def TallyRate : Prop :=
  ∃ (P : Program) (entry : ℕ) (T : List ℕ → ℕ) (need : List ℕ → Need),
    SolvesN tallyTask P entry T need ∧ PolyNeedN need ∧
    ∃ C : ℕ, ∀ n N : ℕ, T [n, N] ≤ C * ((N + n * n + 1) * (Nat.log 2 (N + n * n) + 1))

/-! ## Stubs -/



set_option linter.unusedVariables false in
/-- **R4-N3 tally** (native; sort triples, count distinct per output). -/
def modTally_rate.stmt (_ : TallyRate) :
    Prop := True


end Modular
end APSPResearch

end
end

section

@[expose] public section


/-!
# ModHk: proof of the short-test prime-divisor bound (`modPrimeDivisors_le`)

The product of the distinct prime divisors of `n = |v|` divides `n`, so `2^k ≤ n < 3·2^H`
where `k` is their number. Hence `k < H+3`.
-/

namespace APSPResearch
namespace Modular

theorem modPrimeDivisors_le_done : stub_pi% @modPrimeDivisors_le.stmt := by
  intro H v hv hlt
  have hn0 : v.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hv
  have hn : v.natAbs < 3 * 2 ^ H := by
    have h := hlt
    rw [Int.abs_eq_natAbs] at h
    exact_mod_cast h
  have hprod : ∏ p ∈ v.natAbs.primeFactors, p ≤ v.natAbs :=
    Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) (Nat.prod_primeFactors_dvd _)
  have hpow : 2 ^ v.natAbs.primeFactors.card ≤ ∏ p ∈ v.natAbs.primeFactors, p :=
    Finset.pow_card_le_prod _ _ _ (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
  have hk : 2 ^ v.natAbs.primeFactors.card < 2 ^ (H + 3) := by
    have := le_trans hpow (le_trans hprod hn.le)
    have h3 : 2 ^ H * 8 = 2 ^ (H + 3) := by ring
    have hpos : 0 < 2 ^ H := by positivity
    omega
  have := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp hk
  omega

end Modular
end APSPResearch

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


namespace APSPResearch
namespace Modular

theorem modPrimes_window_done : stub_pi% @modPrimes_window.stmt := by
  obtain ⟨c, hc, density⟩ := Nat.exists_forall_mul_div_log_le_card_primes
  refine ⟨c, hc, ?_⟩
  intro Q g hQ
  have hQ' : (4 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hlog : 0 < Real.log (Q : ℝ) := Real.log_pos (by linarith)
  have hlog₂ : Real.log (2 * (Q : ℝ)) ≤ 2 * Real.log Q := by
    rw [Real.log_mul (by norm_num) (by positivity)]
    linarith [Real.log_le_log (by norm_num : (0 : ℝ) < 2) (by linarith : (2 : ℝ) ≤ Q)]
  set P := ((Finset.Ioc g (2 * Q)).filter Nat.Prime) with hP
  set L := (Finset.range (g + 1)).filter Nat.Prime with hL
  have hLc : L.card ≤ g := by
    have : L ⊆ Finset.Icc 1 g := by
      intro p hp
      simp only [hL, Finset.mem_filter, Finset.mem_range] at hp
      simp only [Finset.mem_Icc]
      exact ⟨hp.2.one_lt.le, by omega⟩
    simpa using Finset.card_le_card this
  have full := density (2 * (Q : ℝ)) (by linarith) (P ∪ L) (by
    intro p hp hlo hhi
    have hhi' : p < 2 * Q := by exact_mod_cast hhi
    by_cases hg : g < p
    · apply Finset.mem_union_left
      simp only [hP, Finset.mem_filter, Finset.mem_Ioc]
      exact ⟨⟨hg, hhi'.le⟩, hp⟩
    · apply Finset.mem_union_right
      simp only [hL, Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, hp⟩)
  have hcard : ((P ∪ L).card : ℝ) ≤ (P.card : ℝ) + g := by
    have h1 : (P ∪ L).card ≤ P.card + L.card := Finset.card_union_le _ _
    have : (P ∪ L).card ≤ P.card + g := h1.trans (by omega)
    exact_mod_cast this
  have hratio : (Q : ℝ) / Real.log Q ≤ (2 * (Q : ℝ)) / Real.log (2 * (Q : ℝ)) := by
    apply (div_le_div_iff₀ hlog (Real.log_pos (by linarith))).2
    nlinarith [mul_le_mul_of_nonneg_left hlog₂ (show (0 : ℝ) ≤ Q by positivity)]
  have := mul_le_mul_of_nonneg_left hratio hc.le
  linarith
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
# Shared-Rows Outer Reduction: Mathematical & Asymptotic Foundations

1. `SrModListRate p a` and `SrModListSolved p α`: the unweighted modular-listing Light-RAM contract
   (`SolvesN listTask` + `PolyNeedN`) at power-of-two cyclic order `q ∈ [n^p, 4 n^p]`
   (covering `2^⌈p log₂ n⌉`) and per-read support cap `Õ(n^{1 - p})`.
2. Prime-divisor bound and Markov half-good / greedy halving lemmas for the 2-pass prime filter.
3. Quotient-listing exactness: lifting `(X mod M) + (Y mod M) ≡ ((Z + b P) mod M) + l M (mod q)`
   for `M = s P` with `2 M ≤ q`, and exact coverage of all false passes.
4. Parameter sizing (`srQ`, `srG`, `srQS`, `srQp`, `srF1`, `srF2`) and asymptotic bounds.
-/

namespace APSPResearch
namespace Modular

open Filter Finset Light

/-! ## Contract definitions -/

/-- The modular-listing exponent `p = 0.31840987` of the shared-rows schedule. -/
def srP : ℚ := 31840987 / 100000000


/-- **Unweighted modular listing at exponent `p` and rate `a`**:
for every `ε > 0`, a Light-RAM solver (`SolvesN listTask` + `PolyNeedN`) running in time
`O(n^{a + ε})` whenever the power-of-two cyclic order satisfies `n^p ≤ q ≤ 4 n^p`
(in particular `q = 2^⌈p log₂ n⌉`) and the per-requested-read support cap satisfies
`K ≤ (κ + 1) n^{1 - p} (log n + 1)^κ`. -/
def SrModListRate (p : ℚ) (a : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (P : Program) (entry : ℕ) (T : List ℕ → ℕ) (need : List ℕ → Need),
    SolvesN listTask P entry T need ∧ PolyNeedN need ∧
    ∀ κ : ℕ, ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, ∀ q K : ℕ,
      (n : ℝ) ^ (p : ℝ) ≤ (q : ℝ) → (q : ℝ) ≤ 4 * (n : ℝ) ^ (p : ℝ) →
      (K : ℝ) ≤ (κ + 1) * (n : ℝ) ^ (1 - (p : ℝ)) * (Real.log n + 1) ^ κ →
      (T [n, q, K] : ℝ) ≤ C * (n : ℝ) ^ (a + ε)


/-! ## Arithmetic checks for `srP` and `srAlpha` -/


/-! ## Concrete computable parameters -/

/-- Bit-length proxy `B = ⌊log₂ n⌋ + 1`. -/
def srB (n : ℕ) : ℕ := Nat.log 2 n + 1



/-- Polylogarithmic divisor `D = 256 (C₀+1)² (H+3)² B²` ensuring `2 s P ≤ q`. -/
def srD (C0 n H : ℕ) : ℕ := 256 * (C0 + 1) ^ 2 * (H + 3) ^ 2 * srB n ^ 2


/-- Upper bound half-window for the `H + 3` small quotient primes `S`. -/
def srQS (C0 n H : ℕ) : ℕ := 16 * (C0 + 1) * (H + 3) * srB n


/-- Number of greedy halving rounds per pass (`2 B`, since `n² < 2^{2 B}`). -/
def srR (n : ℕ) : ℕ := 2 * srB n



theorem srB_pos (n : ℕ) : 1 ≤ srB n := Nat.succ_le_succ (Nat.zero_le _)

/-- Congruence pass modulo `P`: `(x + y - z) % P = 0`. -/
def srPass (P : ℕ) (x y z : ℤ) : Prop := (x + y - z) % (P : ℤ) = 0

/-- False pass modulo `P`: `P ∣ (x + y - z)` and `x + y ≠ z`. -/
def srFalse (P : ℕ) (x y z : ℤ) : Prop := srPass P x y z ∧ x + y ≠ z

instance (P : ℕ) (x y z : ℤ) : Decidable (srPass P x y z) := by unfold srPass; infer_instance
instance (P : ℕ) (x y z : ℤ) : Decidable (srFalse P x y z) := by unfold srFalse; infer_instance

theorem srPass_of_eq (P : ℕ) {x y z : ℤ} (h : x + y = z) : srPass P x y z := by
  unfold srPass; rw [show x + y - z = 0 by omega]; simp

private theorem emod_zero_iff {a b : ℤ} : a % b = 0 ↔ b ∣ a :=
  Int.dvd_iff_emod_eq_zero.symm

theorem srPass_mul_left {P r : ℕ} {x y z : ℤ} (h : srPass (P * r) x y z) : srPass P x y z := by
  unfold srPass at h ⊢
  rw [emod_zero_iff] at h ⊢
  exact dvd_trans (by exact_mod_cast dvd_mul_right P r) h

theorem srFalse_mul_left {P r : ℕ} {x y z : ℤ} (h : srFalse (P * r) x y z) : srFalse P x y z :=
  ⟨srPass_mul_left h.1, h.2⟩

/-- If `P ≥ 1`, `srFalse P x y z`, and `|x + y - z| < 3 · 2^H`, then at most `H + 2` primes `r`
in any finite set `Ps` satisfy `srPass (P * r) x y z` (coprimality is unnecessary). -/
theorem srPrimeDivisors_le {P H : ℕ} (hP : 1 ≤ P) {x y z : ℤ} (hf : srFalse P x y z)
    (hbnd : |x + y - z| < 3 * (2 : ℤ) ^ H) (Ps : Finset ℕ) (hPs : ∀ r ∈ Ps, r.Prime) :
    (Ps.filter fun r => srPass (P * r) x y z).card ≤ H + 2 := by
  set D : ℤ := x + y - z with hD
  have hDne : D ≠ 0 := by intro h0; exact hf.2 (by omega)
  have hPdvd : (P : ℤ) ∣ D := emod_zero_iff.mp hf.1
  set Q : ℤ := D / (P : ℤ) with hQ
  have hPQ : (P : ℤ) * Q = D := Int.mul_ediv_cancel' hPdvd
  have hQne : Q ≠ 0 := by intro h0; rw [h0, mul_zero] at hPQ; exact hDne hPQ.symm
  have hQabs : |Q| < 3 * (2 : ℤ) ^ H := by
    have hP1 : (1 : ℤ) ≤ P := by exact_mod_cast hP
    have h1 : |Q| ≤ |(P : ℤ)| * |Q| := by
      have : |Q| * 1 ≤ |Q| * |(P : ℤ)| :=
        mul_le_mul_of_nonneg_left (by rw [abs_of_nonneg (by omega)]; exact hP1) (abs_nonneg Q)
      linarith
    rw [← abs_mul, hPQ] at h1
    exact lt_of_le_of_lt h1 hbnd
  have hsub : (Ps.filter fun r => srPass (P * r) x y z) ⊆ Q.natAbs.primeFactors := by
    intro r hr
    simp only [mem_filter] at hr
    have hrp : r.Prime := hPs r hr.1
    have hPr : ((P * r : ℕ) : ℤ) ∣ D := emod_zero_iff.mp hr.2
    have hrQ : (r : ℤ) ∣ Q := by
      rw [Nat.cast_mul, ← hPQ] at hPr
      exact (mul_dvd_mul_iff_left (by exact_mod_cast (show P ≠ 0 by omega))).mp hPr
    have hrQn : r ∣ Q.natAbs := Int.natCast_dvd.mp hrQ
    exact Nat.mem_primeFactors.mpr ⟨hrp, hrQn, Int.natAbs_ne_zero.mpr hQne⟩
  exact (Finset.card_le_card hsub).trans (modPrimeDivisors_le_done H Q hQne hQabs)

/-- Split passing `k`'s into exact solutions and false passes. -/
theorem srPass_card_split (n P : ℕ) (xs ys : ℕ → ℤ) (z : ℤ) :
    ((range n).filter fun k => srPass P (xs k) (ys k) z).card =
      ((range n).filter fun k => xs k + ys k = z).card +
      ((range n).filter fun k => srFalse P (xs k) (ys k) z).card := by
  rw [← Finset.card_union_of_disjoint]
  · congr 1; ext k
    simp only [mem_union, mem_filter, mem_range]
    simp only [srFalse]
    by_cases he : xs k + ys k = z
    · exact ⟨fun ⟨hk, _⟩ => Or.inl ⟨hk, he⟩, fun h => ⟨h.elim And.left And.left, srPass_of_eq P he⟩⟩
    · exact ⟨fun ⟨hk, hp⟩ => Or.inr ⟨hk, hp, he⟩, fun h => h.elim (fun ⟨_, h'⟩ => (he h').elim) fun ⟨hk, hp, _⟩ => ⟨hk, hp⟩⟩
  · rw [Finset.disjoint_filter]
    intro k _ he hne; exact hne.2 he

/-- **Markov half-good lemma** for one output `(i, j)` in a prime-filter pass. -/
theorem srHalfGood_of_primes {n P H g F : ℕ} (hP : 1 ≤ P) (hg : 1 ≤ g)
    {xs ys : ℕ → ℤ} {z : ℤ}
    (hbnd : ∀ k < n, |xs k + ys k - z| < 3 * (2 : ℤ) ^ H)
    (hF : ((range n).filter fun k => srFalse P (xs k) (ys k) z).card ≤ F)
    {Ps : Finset ℕ} (hPs : ∀ r ∈ Ps, r.Prime) (hCard : 2 * (H + 2) * g ≤ Ps.card)
    {mn : ℕ} (hmn : ∀ r ∈ Ps, mn ≤ ((range n).filter fun k => srPass (P * r) (xs k) (ys k) z).card)
    (hmn_ex : ∃ r ∈ Ps, mn = ((range n).filter fun k => srPass (P * r) (xs k) (ys k) z).card) :
    (2 * (Ps.filter fun r =>
        ((range n).filter fun k => srPass (P * r) (xs k) (ys k) z).card ≤ mn + (F / g + 1)).card ≥
      Ps.card) ∧
    (∀ r ∈ Ps,
      ((range n).filter fun k => srPass (P * r) (xs k) (ys k) z).card ≤ mn + (F / g + 1) →
      ((range n).filter fun k => srFalse (P * r) (xs k) (ys k) z).card ≤ 2 * (F / g + 1)) := by
  let T := ((range n).filter fun k => xs k + ys k = z).card
  let fc : ℕ → ℕ := fun r => ((range n).filter fun k => srFalse (P * r) (xs k) (ys k) z).card
  let ct : ℕ → ℕ := fun r => ((range n).filter fun k => srPass (P * r) (xs k) (ys k) z).card
  have hsplit : ∀ r, ct r = T + fc r := fun r => srPass_card_split n (P * r) xs ys z
  -- Sum of false counts over Ps is at most F * (H + 2)
  have hsum : ∑ r ∈ Ps, fc r ≤ F * (H + 2) := by
    have hswap : ∑ r ∈ Ps, fc r =
        ∑ k ∈ (range n).filter (fun k => srFalse P (xs k) (ys k) z),
          (Ps.filter fun r => srPass (P * r) (xs k) (ys k) z).card := by
      simp only [fc, Finset.card_filter]
      rw [Finset.sum_comm, Finset.sum_filter]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hkF : srFalse P (xs k) (ys k) z
      · simp only [hkF, ↓reduceIte]
        refine Finset.sum_congr rfl fun r _ => ?_
        simp [srFalse, hkF.2]
      · simp only [hkF, ↓reduceIte]
        refine Finset.sum_eq_zero fun r _ => ?_
        have hnot : ¬ srFalse (P * r) (xs k) (ys k) z := fun hf => hkF (srFalse_mul_left hf)
        simp only [hnot, ↓reduceIte]
    rw [hswap]
    calc ∑ k ∈ (range n).filter (fun k => srFalse P (xs k) (ys k) z),
            (Ps.filter fun r => srPass (P * r) (xs k) (ys k) z).card
        ≤ ∑ _k ∈ (range n).filter (fun k => srFalse P (xs k) (ys k) z), (H + 2) :=
          Finset.sum_le_sum fun k hk =>
            srPrimeDivisors_le hP (mem_filter.mp hk).2 (hbnd k (mem_range.mp (mem_filter.mp hk).1)) Ps hPs
      _ = ((range n).filter fun k => srFalse P (xs k) (ys k) z).card * (H + 2) := by
          rw [Finset.sum_const, smul_eq_mul]
      _ ≤ F * (H + 2) := Nat.mul_le_mul_right _ hF
  -- Number of r ∈ Ps with fc r ≥ F / g + 1 is < Ps.card / 2 (in fact 2 * bad < Ps.card)
  let bad := Ps.filter fun r => F / g + 1 ≤ fc r
  have hbad : 2 * bad.card ≤ Ps.card := by
    have hlb : bad.card * (F / g + 1) ≤ ∑ r ∈ Ps, fc r := by
      calc bad.card * (F / g + 1) = ∑ _r ∈ bad, (F / g + 1) := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ r ∈ bad, fc r := Finset.sum_le_sum fun r hr => (mem_filter.mp hr).2
        _ ≤ ∑ r ∈ Ps, fc r := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    have h1 : bad.card * (F / g + 1) ≤ F * (H + 2) := hlb.trans hsum
    have h2 : F < (F / g + 1) * g := by
      have := Nat.lt_div_mul_add (a := F) (b := g) hg
      rw [Nat.add_mul, Nat.one_mul]; omega
    by_contra hlt
    push Not at hlt
    have h3 : 2 * ((H + 2) * g) < 2 * bad.card := by
      have : 2 * (H + 2) * g = 2 * ((H + 2) * g) := by ring
      omega
    have h4 : (H + 2) * g < bad.card := by omega
    have h5 : (H + 2) * g * (F / g + 1) < bad.card * (F / g + 1) :=
      Nat.mul_lt_mul_of_pos_right h4 (Nat.succ_pos _)
    have h6 : F * (H + 2) < (H + 2) * g * (F / g + 1) := by
      have := Nat.mul_lt_mul_of_pos_left h2 (show 0 < H + 2 by omega)
      linarith
    omega
  -- Hence at least half of Ps have fc r ≤ F / g
  let good0 := Ps.filter fun r => fc r ≤ F / g
  have hcompl : good0.card + bad.card = Ps.card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext r; simp only [good0, bad, mem_union, mem_filter]
      exact ⟨fun h => h.elim And.left And.left, fun hr =>
        if h : fc r ≤ F / g then Or.inl ⟨hr, h⟩ else Or.inr ⟨hr, by omega⟩⟩
    · rw [Finset.disjoint_filter]; intro r _ h1 h2; omega
  have hgood0 : 2 * good0.card ≥ Ps.card := by omega
  have hPs_pos : 0 < Ps.card := by
    have : 0 < 2 * (H + 2) * g := by positivity
    omega
  have hgood0_ne : good0.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨r0, hr0⟩ := hgood0_ne
  have hr0_mem : r0 ∈ Ps := (mem_filter.mp hr0).1
  have hr0_fc : fc r0 ≤ F / g := (mem_filter.mp hr0).2
  have hmn_le : mn ≤ T + F / g := by
    have h1 : mn ≤ ct r0 := hmn r0 hr0_mem
    rw [hsplit r0] at h1; omega
  have hT_le_mn : T ≤ mn := by
    obtain ⟨rm, hrm, heq⟩ := hmn_ex
    have h1 : mn = ct rm := heq
    rw [h1, hsplit rm]; omega
  constructor
  · have hsub : good0 ⊆ Ps.filter fun r => ct r ≤ mn + (F / g + 1) := by
      intro r hr
      simp only [good0, mem_filter] at hr ⊢
      refine ⟨hr.1, ?_⟩
      rw [hsplit r]; omega
    have hle := Finset.card_le_card hsub
    show 2 * (Ps.filter fun r => ct r ≤ mn + (F / g + 1)).card ≥ Ps.card
    omega
  · intro r _ hle
    change ct r ≤ mn + (F / g + 1) at hle
    rw [hsplit r] at hle
    change fc r ≤ 2 * (F / g + 1)
    omega

/-- **Double-counting greedy lemma**: if each `o ∈ Act` is covered by at least half of `Ps`,
then some `r ∈ Ps` covers at least half of `Act`. -/
theorem srGreedy_exists_half {α β : Type*} [DecidableEq α] [DecidableEq β]
    {Ps : Finset α} {Act : Finset β} (hPs : Ps.Nonempty) (good : α → β → Prop)
    [∀ r o, Decidable (good r o)]
    (hhalf : ∀ o ∈ Act, Ps.card ≤ 2 * (Ps.filter fun r => good r o).card) :
    ∃ r ∈ Ps, Act.card ≤ 2 * (Act.filter fun o => good r o).card := by
  by_contra hno
  push Not at hno
  have h1 : Act.card * Ps.card ≤ ∑ o ∈ Act, 2 * (Ps.filter fun r => good r o).card := by
    calc Act.card * Ps.card = ∑ _o ∈ Act, Ps.card := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ o ∈ Act, 2 * (Ps.filter fun r => good r o).card := Finset.sum_le_sum hhalf
  have h2 : ∑ r ∈ Ps, 2 * (Act.filter fun o => good r o).card < Ps.card * Act.card := by
    calc ∑ r ∈ Ps, 2 * (Act.filter fun o => good r o).card
        < ∑ _r ∈ Ps, Act.card := Finset.sum_lt_sum_of_nonempty hPs hno
      _ = Ps.card * Act.card := by rw [Finset.sum_const, smul_eq_mul]
  have hswap : ∑ o ∈ Act, 2 * (Ps.filter fun r => good r o).card =
      ∑ r ∈ Ps, 2 * (Act.filter fun o => good r o).card := by
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    congr 1
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  rw [Nat.mul_comm] at h1
  omega


/-- **Two-lift equivalence**: for `0 ≤ x, y, z`, `M ≥ 1`, and `2 * M ≤ q`, congruence modulo `M`
is equivalent to congruence modulo `q` with lift `l = 0` or `l = 1`. -/
theorem srQuotient_lift_iff {M q : ℕ} (hM : 1 ≤ M) (hq : 2 * M ≤ q) {x y z : ℤ} :
    (x + y - z) % (M : ℤ) = 0 ↔
      ∃ l : ℕ, l < 2 ∧ (x % (M : ℤ) + y % (M : ℤ) - (z % (M : ℤ) + (l : ℤ) * M)) % (q : ℤ) = 0 := by
  have hM0 : (0 : ℤ) < M := by exact_mod_cast hM
  have hq0 : (0 : ℤ) < q := by omega
  have hxm := Int.emod_nonneg x hM0.ne'
  have hxm' := Int.emod_lt_of_pos x hM0
  have hym := Int.emod_nonneg y hM0.ne'
  have hym' := Int.emod_lt_of_pos y hM0
  have hzm := Int.emod_nonneg z hM0.ne'
  have hzm' := Int.emod_lt_of_pos z hM0
  have hcong : (x + y - z) % (M : ℤ) = 0 ↔ (x % (M : ℤ) + y % (M : ℤ) - z % (M : ℤ)) % (M : ℤ) = 0 := by
    rw [emod_zero_iff, emod_zero_iff]
    have hdiff : (x + y - z) - (x % (M : ℤ) + y % (M : ℤ) - z % (M : ℤ)) =
        (M : ℤ) * (x / M + y / M - z / M) := by
      have hx := Int.mul_ediv_add_emod x M
      have hy := Int.mul_ediv_add_emod y M
      have hz := Int.mul_ediv_add_emod z M
      linarith
    constructor <;> intro hd
    · have : (M : ℤ) ∣ (x + y - z) - (M : ℤ) * (x / M + y / M - z / M) :=
        dvd_sub hd (dvd_mul_right _ _)
      rwa [show (x + y - z) - (M : ℤ) * (x / M + y / M - z / M) =
          x % (M : ℤ) + y % (M : ℤ) - z % (M : ℤ) by linarith] at this
    · have : (M : ℤ) ∣ (x % (M : ℤ) + y % (M : ℤ) - z % (M : ℤ)) +
          (M : ℤ) * (x / M + y / M - z / M) := dvd_add hd (dvd_mul_right _ _)
      rwa [show x % (M : ℤ) + y % (M : ℤ) - z % (M : ℤ) +
          (M : ℤ) * (x / M + y / M - z / M) = x + y - z by linarith] at this
  rw [hcong]
  constructor
  · intro h
    obtain ⟨k, hk⟩ := emod_zero_iff.mp h
    have hk_range : k = 0 ∨ k = 1 := by
      have hlo : -(M : ℤ) < (M : ℤ) * k := by linarith
      have hhi : (M : ℤ) * k < 2 * (M : ℤ) := by linarith
      have hklo : -1 < k := by nlinarith
      have hkhi : k < 2 := by nlinarith
      omega
    rcases hk_range with rfl | rfl
    · refine ⟨0, by omega, ?_⟩
      rw [show x % (M : ℤ) + y % (M : ℤ) - (z % (M : ℤ) + ((0 : ℕ) : ℤ) * M) = 0 by
        simp; linarith]
      simp
    · refine ⟨1, by omega, ?_⟩
      rw [show x % (M : ℤ) + y % (M : ℤ) - (z % (M : ℤ) + ((1 : ℕ) : ℤ) * M) = 0 by
        simp; linarith]
      simp
  · rintro ⟨l, hl, hmod⟩
    obtain ⟨t, ht⟩ := emod_zero_iff.mp hmod
    have hl' : l = 0 ∨ l = 1 := by omega
    have hqZ : 2 * (M : ℤ) ≤ q := by exact_mod_cast hq
    have ht0 : t = 0 := by
      rcases hl' with rfl | rfl
      · have hlo : -(q : ℤ) < (q : ℤ) * t := by simp at ht; linarith
        have hhi : (q : ℤ) * t < (q : ℤ) := by simp at ht; linarith
        nlinarith
      · have hlo : -(q : ℤ) < (q : ℤ) * t := by simp at ht; linarith
        have hhi : (q : ℤ) * t < (q : ℤ) := by simp at ht; linarith
        nlinarith
    rw [ht0, mul_zero] at ht
    rw [emod_zero_iff]
    refine ⟨l, ?_⟩
    linarith

theorem srFalse_iff_quotient {P H q : ℕ} (hP : 1 ≤ P) {S : Finset ℕ}
    (hSp : ∀ s ∈ S, s.Prime) (hScard : H + 3 ≤ S.card)
    (hq : ∀ s ∈ S, 2 * (s * P) ≤ q) {x y z : ℤ} (hbnd : |x + y - z| < 3 * (2 : ℤ) ^ H) :
    srFalse P x y z ↔
      ∃ s ∈ S, ∃ b : ℕ, 1 ≤ b ∧ b < s ∧ ∃ l : ℕ, l < 2 ∧
        (x % ((s * P : ℕ) : ℤ) + y % ((s * P : ℕ) : ℤ) -
          (((z + (b : ℤ) * P) % ((s * P : ℕ) : ℤ)) + (l : ℤ) * (s * P : ℕ))) % (q : ℤ) = 0 := by
  constructor
  · intro hf
    set D : ℤ := x + y - z with hD
    have hDne : D ≠ 0 := by intro h0; exact hf.2 (by omega)
    have hPdvd : (P : ℤ) ∣ D := emod_zero_iff.mp hf.1
    set Q : ℤ := D / (P : ℤ) with hQ
    have hPQ : (P : ℤ) * Q = D := Int.mul_ediv_cancel' hPdvd
    have hQne : Q ≠ 0 := by intro h0; rw [h0, mul_zero] at hPQ; exact hDne hPQ.symm
    have hQabs : |Q| < 3 * (2 : ℤ) ^ H := by
      have hP1 : (1 : ℤ) ≤ P := by exact_mod_cast hP
      have h1 : |Q| ≤ |(P : ℤ)| * |Q| := by
        have : |Q| * 1 ≤ |Q| * |(P : ℤ)| :=
          mul_le_mul_of_nonneg_left (by rw [abs_of_nonneg (by omega)]; exact hP1) (abs_nonneg Q)
        linarith
      rw [← abs_mul, hPQ] at h1
      exact lt_of_le_of_lt h1 hbnd
    have hpf := modPrimeDivisors_le_done H Q hQne hQabs
    have hex : ∃ s ∈ S, s ∉ Q.natAbs.primeFactors := by
      by_contra hall
      push Not at hall
      have hle : S.card ≤ Q.natAbs.primeFactors.card := Finset.card_le_card hall
      omega
    obtain ⟨s, hsS, hsnot⟩ := hex
    have hsp : s.Prime := hSp s hsS
    have hs0 : 0 < s := hsp.pos
    have hsdvd : ¬ (s : ℤ) ∣ Q := by
      intro hd
      apply hsnot
      exact Nat.mem_primeFactors.mpr ⟨hsp, Int.natCast_dvd.mp hd, Int.natAbs_ne_zero.mpr hQne⟩
    have hmod_ne : Q % (s : ℤ) ≠ 0 := by
      intro h0; exact hsdvd (emod_zero_iff.mp h0)
    have hmod_nn : 0 ≤ Q % (s : ℤ) := Int.emod_nonneg Q (by exact_mod_cast hs0.ne')
    have hmod_lt : Q % (s : ℤ) < (s : ℤ) := Int.emod_lt_of_pos Q (by exact_mod_cast hs0)
    set b : ℕ := (Q % (s : ℤ)).toNat with hb_def
    have hbZ : (b : ℤ) = Q % (s : ℤ) := Int.toNat_of_nonneg hmod_nn
    have hb1 : 1 ≤ b := by omega
    have hbs : b < s := by omega
    have hsP_pos : 1 ≤ s * P := Nat.mul_pos hs0 hP
    have hcong : (x + y - (z + (b : ℤ) * P)) % ((s * P : ℕ) : ℤ) = 0 := by
      rw [emod_zero_iff]
      refine ⟨Q / (s : ℤ), ?_⟩
      have hQs := Int.mul_ediv_add_emod Q s
      push_cast
      have : x + y - (z + (b : ℤ) * P) = (P : ℤ) * (Q - (b : ℤ)) := by
        rw [mul_sub, hPQ, hD]; ring
      rw [this, hbZ]
      have : Q - Q % (s : ℤ) = (s : ℤ) * (Q / (s : ℤ)) := by linarith
      rw [this]; ring
    obtain ⟨l, hl, hlift⟩ := (srQuotient_lift_iff hsP_pos (hq s hsS)).mp hcong
    exact ⟨s, hsS, b, hb1, hbs, l, hl, hlift⟩
  · rintro ⟨s, hsS, b, hb1, hbs, l, hl, hlift⟩
    have hs0 : 0 < s := (hSp s hsS).pos
    have hsP_pos : 1 ≤ s * P := Nat.mul_pos hs0 hP
    have hcong := (srQuotient_lift_iff hsP_pos (hq s hsS)).mpr ⟨l, hl, hlift⟩
    obtain ⟨t, ht⟩ := emod_zero_iff.mp hcong
    constructor
    · unfold srPass
      rw [emod_zero_iff]
      refine ⟨(s : ℤ) * t + b, ?_⟩
      push_cast at ht
      linarith
    · intro heq
      have h1 : (-(b : ℤ)) * P = (s : ℤ) * P * t := by push_cast at ht; linarith
      have h2 : (P : ℤ) * (-(b : ℤ)) = (P : ℤ) * ((s : ℤ) * t) := by linarith
      have h3 : -(b : ℤ) = (s : ℤ) * t :=
        mul_left_cancel₀ (by exact_mod_cast (show P ≠ 0 by omega)) h2
      have h4 : (s : ℤ) ∣ (b : ℤ) := ⟨-t, by linarith⟩
      have h5 : s ∣ b := Int.natCast_dvd_natCast.mp h4
      have h6 : s ≤ b := Nat.le_of_dvd (by omega) h5
      omega

/-! ## Parameter sizing & asymptotic bounds -/

private theorem sr_log2_le_logb {n : ℕ} (hn : 1 ≤ n) :
    (Nat.log 2 n : ℝ) ≤ Real.logb 2 (n : ℝ) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  rw [Real.le_logb_iff_rpow_le (by norm_num) hn0]
  have h1 : (2 : ℝ) ^ (Nat.log 2 n : ℝ) = ((2 ^ Nat.log 2 n : ℕ) : ℝ) := by
    rw [Real.rpow_natCast]; push_cast; rfl
  rw [h1]; exact_mod_cast Nat.pow_log_le_self 2 (by omega)

private theorem sr_logb_lt_srB {n : ℕ} (hn : 1 ≤ n) :
    Real.logb 2 (n : ℝ) < (srB n : ℝ) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  rw [Real.logb_lt_iff_lt_rpow (by norm_num) hn0]
  have h1 : (2 : ℝ) ^ (srB n : ℝ) = ((2 ^ srB n : ℕ) : ℝ) := by
    rw [Real.rpow_natCast]; push_cast; rfl
  rw [h1]; exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num) n



theorem srB_le_two_log {n : ℕ} (hn : 1 ≤ n) :
    (srB n : ℝ) ≤ 2 * (Real.log (n : ℝ) + 1) := by
  have h1 := sr_log2_le_logb hn
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have h2 : Real.logb 2 (n : ℝ) ≤ 2 * Real.log (n : ℝ) := by
    rw [Real.logb, div_le_iff₀ (Real.log_pos (by norm_num))]
    have hnn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
    nlinarith
  unfold srB; push_cast; linarith

theorem sr_log_le_srB {n : ℕ} (hn : 1 ≤ n) : Real.log (n : ℝ) ≤ (srB n : ℝ) := by
  have h1 := sr_logb_lt_srB hn
  have hlog2 : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
  have h2 : Real.log (n : ℝ) = Real.logb 2 (n : ℝ) * Real.log 2 := by
    rw [Real.logb, div_mul_cancel₀ _ (Real.log_pos (by norm_num)).ne']
  have hnn : 0 ≤ Real.logb 2 (n : ℝ) :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast hn)
  nlinarith

/-- Polylogarithm dominated by any positive power of `n`. -/
theorem sr_eventually_log_pow_le (κ : ℕ) (c : ℝ) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ n : ℕ in atTop, c * (Real.log (n : ℝ) + 1) ^ κ ≤ (n : ℝ) ^ r := by
  by_cases hκ0 : κ = 0
  · subst hκ0
    have ht : Tendsto (fun n : ℕ => (n : ℝ) ^ r) atTop atTop :=
      (tendsto_rpow_atTop hr).comp tendsto_natCast_atTop_atTop
    filter_upwards [ht.eventually_ge_atTop c] with n hn; simpa using hn
  have h1 : (fun x : ℝ => (Real.log x + 1) ^ κ) =o[atTop] (fun x : ℝ => x ^ r) := by
    have hlo := isLittleO_log_rpow_atTop (show (0 : ℝ) < r / (κ + 1 : ℕ) by positivity)
    have h2 : (fun x : ℝ => Real.log x + 1) =o[atTop] (fun x : ℝ => x ^ (r / (κ + 1 : ℕ))) := by
      refine hlo.add ?_
      have hrp : Tendsto (fun x : ℝ => ‖x ^ (r / (κ + 1 : ℕ))‖) atTop atTop :=
        tendsto_norm_atTop_atTop.comp (tendsto_rpow_atTop (by positivity))
      exact Asymptotics.isLittleO_const_left.2 (Or.inr hrp)
    have hpow := h2.pow (Nat.pos_of_ne_zero hκ0)
    have hle : ∀ᶠ x : ℝ in atTop, (x ^ (r / (κ + 1 : ℕ))) ^ κ ≤ x ^ r := by
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
      apply Real.rpow_le_rpow_of_exponent_le hx
      have hκ : (κ : ℝ) ≤ (κ + 1 : ℕ) := by push_cast; linarith
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith
    refine hpow.trans_isBigO (Asymptotics.IsBigO.of_bound 1 ?_)
    filter_upwards [hle, eventually_ge_atTop (1 : ℝ)] with x hx hx1
    rw [one_mul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    exact hx
  have hev := tendsto_natCast_atTop_atTop.eventually
    (h1.bound (show (0 : ℝ) < 1 / (max |c| 1) by positivity))
  filter_upwards [hev, eventually_ge_atTop 1] with n hn hn1
  simp only [
    Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (Real.log (n : ℝ) + 1) ^ κ),
    Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ r)] at hn
  have hc : c ≤ max |c| 1 := le_trans (le_abs_self c) (le_max_left _ _)
  have hmc : 0 < max |c| 1 := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  calc c * (Real.log (n : ℝ) + 1) ^ κ
      ≤ max |c| 1 * (Real.log (n : ℝ) + 1) ^ κ :=
        mul_le_mul_of_nonneg_right hc (by positivity)
    _ ≤ max |c| 1 * (1 / max |c| 1 * (n : ℝ) ^ r) := mul_le_mul_of_nonneg_left hn hmc.le
    _ = (n : ℝ) ^ r := by field_simp



end Modular
end APSPResearch

end
end

module

public import Submission.M10
public import Submission.M11
public import Submission.M19
public import Submission.M22
public import Submission.M29
public import Submission.M5
public import Submission.M9
set_option autoImplicit true
set_option maxHeartbeats 800000


/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/

section

/-!
# Theorem 5 in the light language: the map

One file that fixes everything on which two routines have to agree, besides the sizes and the places
of the arrays: the numbers of the procedures, and for every procedure its arguments, what it needs,
what it leaves behind, which cells it may change, and the shape of its running time. A routine is
proved against its own entry; a caller assumes the entries of the routines it calls. So the proof of
a routine does not depend on the proofs of the routines that it calls.

* Routines never contain an address.  They receive scalars and base addresses as arguments.  Only
  the two main routines (Theorem 5 here, the data structure of Section 4) know the places.
* The stages up to the encodings of all bands are shared with Section 4: procedure pShared fills the
  shared block, which starts at an address b0 above the input and the output of the program that
  calls it (the free pointer).
* An entry XSpec lim P c says: in the program P, within the limits lim, procedure number pX does its
  job within c times the shape of its running time (Meets).  The theorem on a routine proves its
  entry for every c from the constant of the routine on, so a caller can assume several entries at
  one constant.
* The entries of encStep, encodeBands, countSort, copy, runTiles and report stand with these
  routines.
* Strings are numbers: a string over an alphabet of b symbols is its code in base b, level 1 most
  significant (namespace Spec).
-/

@[expose] public section

namespace Light.Sec2

open ThreeSumApsp

/-! ## Vocabulary -/

/-- The cells from a on hold a list of bits, as 1 and 0. -/
def SegB (μ : ℕ → ℤ) (a : ℕ) (l : List Bool) : Prop :=
  Seg μ a (l.map fun b : Bool => if b then (1 : ℤ) else 0)

/-- A cell of a segment of bits. -/
theorem SegB.get {μ : ℕ → ℤ} {a : ℕ} {l : List Bool} (h : SegB μ a l) {q : ℕ} (hq : q < l.length) :
    μ (a + q) = if l.getD q false then 1 else 0 :=
  (Seg.getD h (by rwa [List.length_map]) 0).trans (List.getD_map_of_lt _ hq false 0)

/-! ## The numbers of the procedures

Number 0 is empty.  1 to 25: the shared routines and those of Theorem 5.  26 to 28: the test of the
regime, the brute force, and the solver for all instances.  29 to 39 are not used.  From 40 on:
Section 4. -/

/-- The number of shared. -/
def pShared : ℕ := 1
/-- The number of pow. -/
def pPow : ℕ := 2
/-- The number of binom. -/
def pBinom : ℕ := 3
/-- The number of sqrt. -/
def pSqrt : ℕ := 4
/-- The number of subsets. -/
def pSubsets : ℕ := 5
/-- The number of counters. -/
def pCounters : ℕ := 6
/-- The number of digits. -/
def pDigits : ℕ := 7
/-- The number of coef. -/
def pCoef : ℕ := 8
/-- The number of bandArray. -/
def pBandArray : ℕ := 9
/-- The number of encStep. -/
def pEncStep : ℕ := 10
/-- The number of encode. -/
def pEncode : ℕ := 11
/-- The number of encodeBands. -/
def pEncodeBands : ℕ := 12
/-- The number of wanted. -/
def pWanted : ℕ := 13
/-- The number of countSort. -/
def pCountSort : ℕ := 14
/-- The number of sortWanted. -/
def pSortWanted : ℕ := 15
/-- The number of segBounds. -/
def pSegBounds : ℕ := 16
/-- The number of union. -/
def pUnion : ℕ := 17
/-- The number of pick. -/
def pPick : ℕ := 18
/-- The number of pruned. -/
def pPruned : ℕ := 19
/-- The number of runTiles. -/
def pRunTiles : ℕ := 20
/-- The number of report. -/
def pReport : ℕ := 21
/-- The number of fill. -/
def pFill : ℕ := 22
/-- The number of copy. -/
def pCopy : ℕ := 23
/-- The number of gather. -/
def pGather : ℕ := 24
/-- The number of the solver of Theorem 5. -/
def pThm5 : ℕ := 25
/-- The number of the test of the regime. -/
def pRegime : ℕ := 26
/-- The number of the brute force. -/
def pThinBrute : ℕ := 27
/-- The number of the solver for all instances. -/
def pThin : ℕ := 28

/-! ## The entries of the shared routines -/

section Entries

variable (lim : Limits) (P : Program) (c : ℕ)

/-- pow(b, n, dst): writes b^0, …, b^n to dst. -/
def PowSpec : Prop :=
  ∀ (b n dst : ℕ) (μ : ℕ → ℤ),
    1 ≤ dst → dst + (n + 1) ≤ lim.space → 1 ≤ b →
    ((b ^ (n + 1) : ℕ) : ℤ) ≤ lim.word →
    ∀ d, d ≤ lim.depth → Meets lim P pPow d [b, n, dst] μ (c * (n + 1)) fun _ μ' =>
      Seg μ' dst (powList b (n + 1)) ∧ SameOutside μ μ' dst (n + 1)

/-- binom(L, m, pas): returns binom(L, m), by Pascal's triangle in the L + 2 cells from pas. -/
def BinomSpec : Prop :=
  ∀ (L m pas : ℕ) (μ : ℕ → ℤ),
    pas + (L + 2) ≤ lim.space → m ≤ L → ((2 ^ L : ℕ) : ℤ) ≤ lim.word →
    ∀ d, d ≤ lim.depth → Meets lim P pBinom d [L, m, pas] μ (c * (L + 1) ^ 2) fun r μ' =>
      r = (L.choose m : ℕ) ∧ SameOutside μ μ' pas (L + 2)

/-- sqrt(K): returns ⌊√K⌋, by counting up.  Changes no cell. -/
def SqrtSpec : Prop :=
  ∀ (K : ℕ) (μ : ℕ → ℤ),
    ((4 * K + 4 : ℕ) : ℤ) ≤ lim.word →
    ∀ d, d ≤ lim.depth → Meets lim P pSqrt d [K] μ (c * (Nat.sqrt K + 1)) fun r μ' =>
      r = (Nat.sqrt K : ℕ) ∧ μ' = μ

/-- subsets(L, m, KK, mask): writes the first KK subsets of size m of the L levels, as rows of L
bits, in the order of Spec.unrank. -/
def SubsetsSpec : Prop :=
  ∀ (L m KK mask : ℕ) (μ : ℕ → ℤ),
    mask + KK * L ≤ lim.space → m ≤ L → KK ≤ L.choose m →
    ((KK + L : ℕ) : ℤ) ≤ lim.word →
    ∀ d, d ≤ lim.depth →
    Meets lim P pSubsets d [L, m, KK, mask] μ (c * ((KK + 1) * (L + 1))) fun _ μ' =>
      (∀ s < KK, SegB μ' (mask + s * L) (Spec.unrank L m s)) ∧ SameOutside μ μ' mask (KK * L)

/-- counters(N, K0, N0, band): for every row I < N writes its band I / (K0 N0) to band + I and its
block I / N0 % K0 to band + N + I, by counting. -/
def CountersSpec : Prop :=
  ∀ (N K0 N0 band : ℕ) (μ : ℕ → ℤ),
    band + 2 * N ≤ lim.space → 0 < K0 → 0 < N0 →
    ((K0 + N0 : ℕ) : ℤ) ≤ lim.word →
    ∀ d, d ≤ lim.depth → Meets lim P pCounters d [N, K0, N0, band] μ (c * (N + 1)) fun _ μ' =>
      (∀ I < N, μ' (band + I) = (I / (K0 * N0) : ℕ) ∧ μ' (band + N + I) = (I / N0 % K0 : ℕ))
      ∧ SameOutside μ μ' band (2 * N)

/-- digits(n, b, len, dst): for every x < n writes the len digits of x % b^len in base b, most
significant first, to dst + x len, by an odometer. -/
def DigitsSpec : Prop :=
  ∀ (n b len dst : ℕ) (μ : ℕ → ℤ),
    dst + n * len ≤ lim.space → 2 ≤ b → (b : ℤ) ≤ lim.word →
    (n : ℤ) ≤ lim.word →
    ∀ d, d ≤ lim.depth →
    Meets lim P pDigits d [n, b, len, dst] μ (c * ((n + 1) * (len + 1))) fun _ μ' =>
      (∀ x < n, SegN μ' (dst + x * len) (ThreeSumApsp.digitList b len (x % b ^ len)))
      ∧ SameOutside μ μ' dst (n * len)

/-- coef(phi): writes the 70 coefficients φ_λ(s) to phi and the 70 coefficients ψ_λ(t) to phi + 70.
-/
def CoefSpec : Prop :=
  ∀ (phi : ℕ) (μ : ℕ → ℤ),
    phi + 140 ≤ lim.space →
    ∀ d, d ≤ lim.depth → Meets lim P pCoef d [phi] μ c fun _ μ' =>
      Seg μ' phi Spec.phiFlat ∧ Seg μ' (phi + 70) Spec.psiFlat
      ∧ SameOutside μ μ' phi 140

/-- What bandArray reads, apart from the matrix: the table of subsets and the two tables of digits,
all below the array it writes. -/
structure BandTables (p : Par) (μ : ℕ → ℤ) (mask dig3 dig4 arr : ℕ) : Prop where
  hmask : ∀ s < p.KK, SegB μ (mask + s * p.L) (Spec.unrank p.L p.m s)
  hdig3 : ∀ I < p.N, SegN μ (dig3 + I * p.Lo) (ThreeSumApsp.digitList 3 p.Lo (I % p.N0))
  hdig4 : ∀ x < p.D, SegN μ (dig4 + x * p.m) (ThreeSumApsp.digitList 4 p.m x)
  mask_le : mask + p.KK * p.L ≤ arr
  dig3_le : dig3 + p.N * p.Lo ≤ arr
  dig4_le : dig4 + p.D * p.m ≤ arr

/-- The shape of the running time of bandArray: clear 7^L cells, then one entry in O(L) steps for
each subset of the table, each row of a block and each column. -/
def bandArrayShape (p : Par) : ℕ := p.S7 + (p.KK * p.N0 * p.D + 1) * (p.L + 1)

/-- bandArray(L, m, N, D, K0, N0, S7, β, side, aA, sI, sK, mask, dig3, dig4, arr), for the left
side: side = 0, aA the address of X, sI = D, sK = 1 (sI and sK are the strides of the index I of the
band and of the inner index k: the entry is at aA + I sI + k sK).  Writes the input array of the row
band β (Section 2.3.4), in the order of the codes, to arr. -/
def BandArrayLSpec : Prop :=
  ∀ (p : Par) (hmL : p.m ≤ p.L) (β aX mask dig3 dig4 arr : ℕ) (μ : ℕ → ℤ)
    (X : Matrix (Fin p.N) (Fin (ThreeSumApsp.D p.m)) ℤ),
    arr + p.S7 ≤ lim.space → MatAt μ aX X → aX + p.N * p.D ≤ arr →
    BandTables p μ mask dig3 dig4 arr → β < p.nB →
    ∀ d, d ≤ lim.depth → Meets lim P pBandArray d
      [p.L, p.m, p.N, p.D, p.K0, p.N0, p.S7, β, 0, aX, p.D, 1, mask, dig3, dig4, arr] μ
      (c * bandArrayShape p) fun _ μ' =>
      Seg μ' arr (Spec.arrL (bandArrayL (Spec.stdLayout hmL) X β)) ∧ SameOutside μ μ' arr p.S7

/-- The same procedure for the right side: side = 1, aA the address of Y, sI = 1, sK = N. Writes the
input array of the column band β. -/
def BandArrayRSpec : Prop :=
  ∀ (p : Par) (hmL : p.m ≤ p.L) (β aY mask dig3 dig4 arr : ℕ) (μ : ℕ → ℤ)
    (Y : Matrix (Fin (ThreeSumApsp.D p.m)) (Fin p.N) ℤ),
    arr + p.S7 ≤ lim.space → MatAt μ aY Y → aY + p.D * p.N ≤ arr →
    BandTables p μ mask dig3 dig4 arr → β < p.nB →
    ∀ d, d ≤ lim.depth → Meets lim P pBandArray d
      [p.L, p.m, p.N, p.D, p.K0, p.N0, p.S7, β, 1, aY, 1, p.N, mask, dig3, dig4, arr] μ
      (c * bandArrayShape p) fun _ μ' =>
      Seg μ' arr (Spec.arrR (bandArrayR (Spec.stdLayout hmL) Y β)) ∧ SameOutside μ μ' arr p.S7

/-- Where encode finds its tables and its areas: the tables lie below dst, the 10^n cells of dst
below src, the 7^n cells of src below scr, and scr has 7^n cells. -/
structure EncodePlaces (n Lmax src dst scr tab p7 p10 : ℕ) (μ : ℕ → ℤ) : Prop where
  n_le : n ≤ Lmax
  hp7 : Seg μ p7 (powList 7 (Lmax + 1))
  hp10 : Seg μ p10 (powList 10 (Lmax + 1))
  tab_le : tab + 70 ≤ dst
  p7_le : p7 + (Lmax + 1) ≤ dst
  p10_le : p10 + (Lmax + 1) ≤ dst
  dst_le : dst + 10 ^ n ≤ src
  src_le : src + 7 ^ n ≤ scr
  scr_le : scr + 7 ^ n ≤ lim.space

/-- encode(n, src, dst, scr, tab, p7, p10), the procedure of Section 2.4.1, recursive as
printed, with the coefficients φ: from the array a at src it computes the encoding of a at dst. -/
def EncodeLSpec : Prop :=
  ∀ (n Lmax src dst scr tab p7 p10 : ℕ) (μ : ℕ → ℤ) (a : LeftStr n → ℤ) (V : ℤ),
    EncodePlaces lim n Lmax src dst scr tab p7 p10 μ →
    Seg μ tab Spec.phiFlat → Seg μ src (Spec.arrL a) → (∀ u, |a u| ≤ V) →
    7 ^ (n + 1) * V ≤ lim.word →
    ∀ d, d + (n + 1) ≤ lim.depth →
    Meets lim P pEncode d [n, src, dst, scr, tab, p7, p10] μ (c * 10 ^ n) fun _ μ' =>
      Seg μ' dst (Spec.arrT (encodingL a)) ∧ SameOutside2 μ μ' dst (10 ^ n) scr (7 ^ n)

/-- The same procedure with the coefficients ψ. -/
def EncodeRSpec : Prop :=
  ∀ (n Lmax src dst scr tab p7 p10 : ℕ) (μ : ℕ → ℤ) (b : RightStr n → ℤ) (V : ℤ),
    EncodePlaces lim n Lmax src dst scr tab p7 p10 μ →
    Seg μ tab Spec.psiFlat → Seg μ src (Spec.arrR b) → (∀ v, |b v| ≤ V) →
    7 ^ (n + 1) * V ≤ lim.word →
    ∀ d, d + (n + 1) ≤ lim.depth →
    Meets lim P pEncode d [n, src, dst, scr, tab, p7, p10] μ (c * 10 ^ n) fun _ μ' =>
      Seg μ' dst (Spec.arrT (encodingR b)) ∧ SameOutside2 μ μ' dst (10 ^ n) scr (7 ^ n)

/-! ## The shared stage -/

/-- The tables of the powers of 3, 4, 7 and 10 in the shared block. -/
structure PowTables (p : Par) (b0 : ℕ) (μ : ℕ → ℤ) : Prop where
  p3 : Seg μ (p.aP3 b0) (powList 3 (p.L + 1))
  p4 : Seg μ (p.aP4 b0) (powList 4 (p.L + 1))
  p7 : Seg μ (p.aP7 b0) (powList 7 (p.L + 1))
  p10 : Seg μ (p.aP10 b0) (powList 10 (p.L + 1))

/-- The other tables of the shared block: the coefficients, the subsets, the band and the block of
every row, and the digits of the offsets and of the inner indices. -/
structure RowTables (p : Par) (b0 : ℕ) (μ : ℕ → ℤ) : Prop where
  phi : Seg μ (p.aPHI b0) Spec.phiFlat
  psi : Seg μ (p.aPSI b0) Spec.psiFlat
  mask : ∀ s < p.KK, SegB μ (p.aMASK b0 + s * p.L) (Spec.unrank p.L p.m s)
  band : ∀ I < p.N, μ (p.aBAND b0 + I) = (I / (p.K0 * p.N0) : ℕ)
  block : ∀ I < p.N, μ (p.aBLOCK b0 + I) = (I / p.N0 % p.K0 : ℕ)
  dig3 : ∀ I < p.N, SegN μ (p.aDIG3 b0 + I * p.Lo) (ThreeSumApsp.digitList 3 p.Lo (I % p.N0))
  dig4 : ∀ x < p.D, SegN μ (p.aDIG4 b0 + x * p.m) (ThreeSumApsp.digitList 4 p.m x)

/-- The tables of the shared block, all in one memory. -/
structure SharedTables (p : Par) (b0 : ℕ) (μ : ℕ → ℤ) : Prop
  extends PowTables p b0 μ, RowTables p b0 μ

/-- What the shared stage leaves behind: the tables, the directory, and the encodings of all bands.
(Cell 31 of the directory is not used by it.) -/
structure SharedReady (p : Par) (hmL : p.m ≤ p.L) (aX aY b0 : ℕ)
    (X : Matrix (Fin p.N) (Fin (ThreeSumApsp.D p.m)) ℤ)
    (Y : Matrix (Fin (ThreeSumApsp.D p.m)) (Fin p.N) ℤ) (μ : ℕ → ℤ) : Prop
  extends SharedTables p b0 μ where
  dir : SegN μ (p.aDIR b0) (dirList p aX aY b0)
  encA : ∀ β < p.nB, Seg μ (p.aENCA b0 + β * p.T)
    (Spec.arrT (encodingL (bandArrayL (Spec.stdLayout hmL) X β)))
  encB : ∀ β < p.nB, Seg μ (p.aENCB b0 + β * p.T)
    (Spec.arrT (encodingR (bandArrayR (Spec.stdLayout hmL) Y β)))

/-- The shape of the running time of the shared stage. -/
def sharedShape (p : Par) : ℕ :=
  (p.L + 1) ^ 2 + (Nat.sqrt p.K + 1) + (p.KK + 1) * (p.L + 1) + (p.N + 1) * (p.Lo + 1)
    + (p.D + 1) * (p.m + 1)
    + p.nB * (p.T + bandArrayShape p)

/-- What the shared stage assumes: the shared block fits in the memory, X and Y stand below it, V
bounds their entries, and the encoded numbers and the powers of ten fit in a word. -/
structure SharedPre (p : Par) (aX aY b0 : ℕ) (X : Matrix (Fin p.N) (Fin (ThreeSumApsp.D p.m)) ℤ)
    (Y : Matrix (Fin (ThreeSumApsp.D p.m)) (Fin p.N) ℤ) (V : ℤ) (μ : ℕ → ℤ) : Prop where
  space : p.sharedEnd b0 ≤ lim.space
  matX : MatAt μ aX X
  matY : MatAt μ aY Y
  belowX : aX + p.N * p.D ≤ b0
  belowY : aY + p.D * p.N ≤ b0
  absX : ∀ i j, |X i j| ≤ V
  absY : ∀ i j, |Y i j| ≤ V
  seven : 7 ^ (p.L + 1) * V ≤ lim.word
  ten : ((10 ^ (p.L + 1) : ℕ) : ℤ) ≤ lim.word

/-- shared(L, m, N, D, aX, aY, b0): fills the shared block. -/
def SharedSpec : Prop :=
  ∀ (p : Par) (hmL : p.m ≤ p.L) (aX aY b0 : ℕ) (μ : ℕ → ℤ)
    (X : Matrix (Fin p.N) (Fin (ThreeSumApsp.D p.m)) ℤ)
    (Y : Matrix (Fin (ThreeSumApsp.D p.m)) (Fin p.N) ℤ) (V : ℤ),
    SharedPre lim p aX aY b0 X Y V μ →
    ∀ d, d + (p.L + 3) ≤ lim.depth →
    Meets lim P pShared d [p.L, p.m, p.N, p.D, aX, aY, b0] μ (c * sharedShape p) fun _ μ' =>
      SharedReady p hmL aX aY b0 X Y μ' ∧ SameOutside μ μ' b0 (p.sharedEnd b0 - b0)

/-! ## Theorem 5 -/

/-- What wanted reads, apart from the positions: all of it lies below the area it writes. -/
structure WantedTables (p : Par) (μ : ℕ → ℤ) (band dig3 mask tid : ℕ) : Prop where
  hband : ∀ I < p.N, μ (band + I) = (I / (p.K0 * p.N0) : ℕ)
  hblock : ∀ I < p.N, μ (band + p.N + I) = (I / p.N0 % p.K0 : ℕ)
  hdig3 : ∀ I < p.N, SegN μ (dig3 + I * p.Lo) (ThreeSumApsp.digitList 3 p.Lo (I % p.N0))
  hmask : ∀ s < p.KK, SegB μ (mask + s * p.L) (Spec.unrank p.L p.m s)
  band_le : band + 2 * p.N ≤ tid
  dig3_le : dig3 + p.N * p.Lo ≤ tid
  mask_le : mask + p.KK * p.L ≤ tid

/-- What wanted assumes. -/
structure Wanted.WantedPre (p : Par) (w aWI aWJ band dig3 mask tid : ℕ) (I J : ℕ → ℕ)
    (μ : ℕ → ℤ) : Prop where
  hmL : p.m ≤ p.L
  tab : WantedTables p μ band dig3 mask tid
  hI : ∀ i < w, μ (aWI + i) = I i ∧ I i < p.N
  hJ : ∀ i < w, μ (aWJ + i) = J i ∧ J i < p.N
  hpow : ((10 ^ (p.L + 1) : ℕ) : ℤ) ≤ lim.word
  hnB : (((p.nB + 1) * (p.nB + 1) : ℕ) : ℤ) ≤ lim.word
  room : tid + (2 * w + w * p.L) ≤ lim.space := by light_arith
  hWI : aWI + w ≤ tid := by light_arith
  hWJ : aWJ + w ≤ tid := by light_arith

/-- wanted(w, L, Lo, N, K0, nB, aWI, aWJ, band, dig3, mask, tid): "locate the output strings"
(Section 2.4.4). For the i-th wanted position (I, J) it writes the number of its tile to tid + i,
the code of its output string to tid + w + i, and the L digits of that code to tid + 2 w + i L. -/
def WantedSpec : Prop :=
  ∀ (p : Par) (w aWI aWJ band dig3 mask tid : ℕ) (μ : ℕ → ℤ) (I J : ℕ → ℕ),
    Wanted.WantedPre lim p w aWI aWJ band dig3 mask tid I J μ →
    ∀ d, d ≤ lim.depth →
    Meets lim P pWanted d [w, p.L, p.Lo, p.N, p.K0, p.nB, aWI, aWJ, band, dig3, mask, tid] μ
      (c * ((w + 1) * (p.L + 1))) fun _ μ' =>
      (∀ i < w, μ' (tid + i) = (I i / (p.K0 * p.N0) * p.nB + J i / (p.K0 * p.N0) : ℕ)
        ∧ μ' (tid + w + i) = (Spec.outCodeOfPos p.L p.m (I i) (J i) : ℕ)
        ∧ SegN μ' (tid + 2 * w + i * p.L)
          (ThreeSumApsp.digitList 10 p.L (Spec.outCodeOfPos p.L p.m (I i) (J i))))
      ∧ SameOutside μ μ' tid (2 * w + w * p.L)

namespace SortWanted

/-- The arguments of sortWanted. -/
structure Args where
  /-- the number of positions -/
  w : ℕ
  /-- the number of digits of a code -/
  L : ℕ
  /-- the number of tiles -/
  nT : ℕ
  /-- where the numbers of the tiles stand -/
  tid : ℕ
  /-- where the digits of the codes stand -/
  dgt : ℕ
  /-- where the sorted list goes -/
  perm : ℕ

/-- The number of cells from perm on that may change. -/
def Args.room (A : Args) : ℕ := 2 * A.w + (A.nT + 11) + (A.nT + 1)

/-- The number of cells, written out. -/
theorem Args.room_eq (A : Args) : A.room = 2 * A.w + (A.nT + 11) + (A.nT + 1) := rfl

end SortWanted

/-- What sortWanted assumes: t i and x i are the tile and the code of position i, and they stand
before the cells that may change. -/
structure SwPre (μ : ℕ → ℤ) (A : SortWanted.Args) (t x : ℕ → ℕ) : Prop where
  space : A.perm + A.room ≤ lim.space
  tidBefore : A.tid + A.w ≤ A.perm
  dgtBefore : A.dgt + A.w * A.L ≤ A.perm
  tiles : ∀ i < A.w, μ (A.tid + i) = t i
  tileLt : ∀ i < A.w, t i < A.nT
  codes : ∀ i < A.w, SegN μ (A.dgt + i * A.L) (ThreeSumApsp.digitList 10 A.L (x i))
  codeLt : ∀ i < A.w, x i < 10 ^ A.L

/-- sortWanted(w, L, nT, tid, dgt, perm): "sort the sets W_T" (Section 2.4.4), by a radix sort: L
stable counting sorts on the digits of the codes, the last digit first, then one on the numbers of
the tiles. t i and x i are the tile and the code of position i. It writes the sorting permutation to
perm and, for every s ≤ nT, the number of positions in tiles below s to perm + 2 w + nT + 11 + s.
The cells from perm + w to perm + 2 w + nT + 11 are scratch. -/
def SortWantedSpec : Prop :=
  ∀ (A : SortWanted.Args) (μ : ℕ → ℤ) (t x : ℕ → ℕ), SwPre lim μ A t x →
    ∀ d, d + 1 ≤ lim.depth →
    Meets lim P pSortWanted d [A.w, A.L, A.nT, A.tid, A.dgt, A.perm] μ
      (c * ((A.L + 1) * (A.w + 10) + A.nT + 1)) fun _ μ' =>
      (∃ π : List ℕ, π.Perm (List.range A.w) ∧ SegN μ' A.perm π
        ∧ (π.map fun i => t i * 10 ^ A.L + x i).Pairwise (· ≤ ·))
      ∧ (∀ s ≤ A.nT, μ' (A.perm + 2 * A.w + (A.nT + 11) + s)
        = (((List.range A.w).filter fun i => t i < s).length : ℕ))
      ∧ SameOutside μ μ' A.perm A.room

/-- fill(dst, n, x): dst[i] := x for i < n. -/
def FillSpec : Prop :=
  ∀ (dst n : ℕ) (x : ℤ) (μ : ℕ → ℤ),
    dst + n ≤ lim.space → n < lim.space →
    ∀ d, d ≤ lim.depth → Meets lim P pFill d [dst, n, x] μ (c * (n + 1)) fun _ μ' =>
      Seg μ' dst (List.replicate n x) ∧ SameOutside μ μ' dst n

/-- The number of codes of an increasing list whose first digit (of n + 1) is below z. -/
def segStart (n : ℕ) (codes : List ℕ) (z : ℕ) : ℕ :=
  ((List.range z).map fun t => (Spec.sliceList n t codes).length).sum

/-- segBounds(l, len, pw, bnd), with pw = 10^n: one pass over an increasing list of codes of n + 1
digits. For z ≤ 10 it writes the number of codes with first digit below z to bnd + z, and it writes
the codes without their first digits to the len cells from bnd + 11. So the slice at z (Section
2.4.2), Spec.sliceList n z codes, is the segment that starts at bnd + 11 + segStart n codes z. -/
def SegBoundsSpec : Prop :=
  ∀ (n l bnd : ℕ) (codes : List ℕ) (μ : ℕ → ℤ),
    SegN μ l codes → codes.Pairwise (· < ·) → (∀ x ∈ codes, x < 10 ^ (n + 1)) →
    l + codes.length ≤ bnd → bnd + (11 + codes.length) ≤ lim.space →
    ((10 ^ (n + 2) : ℕ) : ℤ) ≤ lim.word →
    ∀ d, d ≤ lim.depth → Meets lim P pSegBounds d [l, codes.length, (10 ^ n : ℕ), bnd] μ
      (c * (codes.length + 11)) fun _ μ' =>
      (∀ z ≤ 10, μ' (bnd + z) = segStart n codes z)
      ∧ (∀ z < 10, SegN μ' (bnd + 11 + segStart n codes z) (Spec.sliceList n z codes))
      ∧ SameOutside μ μ' bnd (11 + codes.length)

/-- union(pa, na, pb, nb, pc): writes the merge of two lists, a number that heads both being taken
once, to pc, and returns its length. -/
def UnionSpec : Prop :=
  ∀ (pa pb pc : ℕ) (la lb : List ℕ) (μ : ℕ → ℤ),
    SegN μ pa la → SegN μ pb lb → pa + la.length ≤ pc → pb + lb.length ≤ pc →
    pc + (la.length + lb.length) ≤ lim.space →
    ∀ d, d ≤ lim.depth → Meets lim P pUnion d [pa, la.length, pb, lb.length, pc] μ
      (c * (la.length + lb.length + 1)) fun r μ' =>
      r = ((Spec.mergeUnion la lb).length : ℕ) ∧ SegN μ' pc (Spec.mergeUnion la lb)
      ∧ SameOutside μ μ' pc (la.length + lb.length)

/-- The arguments of pick but for the mode, with the data behind them: the list small stands at
pSub, the list big at pU, the list values at pVal, and pDst is the destination. -/
structure PickArgs : Type where
  (pSub pU pVal pDst : ℕ)
  (small big : List ℕ) (values : List ℤ)

/-- The values of the arguments of pick. -/
abbrev PickArgs.vals (x : PickArgs) (add : ℕ) : List ℤ :=
  [x.pSub, x.small.length, x.pU, x.big.length, x.pVal, x.pDst, add]

/-- What pick assumes: big is an increasing list, values has a value for each of its numbers, and
small is an increasing list of numbers of big; all of it lies above the cells that pick writes. -/
structure PickPre (μ : ℕ → ℤ) (x : PickArgs) : Prop where
  small : SegN μ x.pSub x.small
  big : SegN μ x.pU x.big
  values : Seg μ x.pVal x.values
  len : x.values.length = x.big.length
  big_sorted : x.big.Pairwise (· < ·)
  small_sorted : x.small.Pairwise (· < ·)
  sub : ∀ c ∈ x.small, c ∈ x.big
  dst_sub : x.pDst + x.small.length ≤ x.pSub := by light_arith
  dst_big : x.pDst + x.small.length ≤ x.pU := by light_arith
  dst_val : x.pDst + x.small.length ≤ x.pVal := by light_arith
  sub_le : x.pSub + x.small.length ≤ lim.space := by light_arith
  big_le : x.pU + x.big.length ≤ lim.space := by light_arith
  val_le : x.pVal + x.big.length ≤ lim.space := by light_arith

/-- pick(pSub, nSub, pU, nU, pVal, pDst, 0): restriction of an array on a set to a subset (step (4)
of Pruned), in one walk through both lists: writes the values of the numbers of small to pDst. -/
def PickSetSpec : Prop :=
  ∀ (x : PickArgs) (μ : ℕ → ℤ), PickPre lim μ x →
    ∀ d, d ≤ lim.depth →
    Meets lim P pPick d (x.vals 0) μ (c * (x.small.length + x.big.length + 1)) fun _ μ' =>
      Seg μ' x.pDst (Spec.restrictList x.big x.values x.small) ∧
        SameOutside μ μ' x.pDst x.small.length

/-- pick(pSub, nSub, pU, nU, pVal, pDst, 1): the same, but the values are added to the cells from
pDst on, which hold the list acc. -/
def PickAddSpec : Prop :=
  ∀ (x : PickArgs) (acc : List ℤ) (μ : ℕ → ℤ), PickPre lim μ x → Seg μ x.pDst acc →
    acc.length = x.small.length →
    (∀ y ∈ List.zipWith (· + ·) acc (Spec.restrictList x.big x.values x.small), |y| ≤ lim.word) →
    ∀ d, d ≤ lim.depth →
    Meets lim P pPick d (x.vals 1) μ (c * (x.small.length + x.big.length + 1)) fun _ μ' =>
      Seg μ' x.pDst (List.zipWith (· + ·) acc (Spec.restrictList x.big x.values x.small))
      ∧ SameOutside μ μ' x.pDst x.small.length

/-- The arguments of pruned but for the number n of levels that are left, with the data behind them.
The two encodings are the lists EA at aEA and EB at aEB, and the parts of them below the current
vertex begin at the position base.  The list codes stands at l, the values are written to out, the
stack begins at sp, and the powers of ten up to 10^Lmax stand at p10.  A and B bound the numbers in
the two encodings. -/
structure PrunedArgs : Type where
  (aEA aEB base l out sp p10 : ℕ)
  (Lmax : ℕ) (EA EB : List ℤ) (codes : List ℕ) (A B : ℤ)

/-- The values of the arguments of pruned. -/
abbrev PrunedArgs.vals (x : PrunedArgs) (n : ℕ) : List ℤ :=
  [n, (x.aEA + x.base : ℕ), (x.aEB + x.base : ℕ), x.l, x.codes.length, x.out, x.sp, x.p10]

/-- What a call of pruned with n levels left assumes.  The list codes is an increasing list of
output strings, as numbers below 10^n.  The two encodings and the powers of ten lie below that list;
then come the cells of out, one for each code; then, from sp on, the stack, n frames of 3 len + 11
cells.  Sums of 10^n products of a number of EA and a number of EB fit in a word. -/
structure PrunedPre (μ : ℕ → ℤ) (n : ℕ) (x : PrunedArgs) : Prop where
  powers : Seg μ x.p10 (powList 10 (x.Lmax + 1))
  encA : Seg μ x.aEA x.EA
  encB : Seg μ x.aEB x.EB
  list : SegN μ x.l x.codes
  sorted : x.codes.Pairwise (· < ·)
  lt : ∀ c ∈ x.codes, c < 10 ^ n
  boundA : AbsLe x.EA x.A
  boundB : AbsLe x.EB x.B
  word : 10 ^ n * (x.A * x.B) ≤ lim.word
  pow : ((10 ^ (n + 1) : ℕ) : ℤ) ≤ lim.word
  levels : n ≤ x.Lmax := by light_arith
  partA : x.base + 10 ^ n ≤ x.EA.length := by light_arith
  partB : x.base + 10 ^ n ≤ x.EB.length := by light_arith
  belowPowers : x.p10 + (x.Lmax + 1) ≤ x.l := by light_arith
  belowA : x.aEA + x.EA.length ≤ x.l := by light_arith
  belowB : x.aEB + x.EB.length ≤ x.l := by light_arith
  belowOut : x.l + x.codes.length ≤ x.out := by light_arith
  belowStack : x.out + x.codes.length ≤ x.sp := by light_arith
  space : x.sp + n * (3 * x.codes.length + 11) ≤ lim.space := by light_arith

/-- pruned(n, ea, eb, l, len, out, sp, p10), the procedure Pruned of Section 2.4.2, recursive as
printed, on increasing lists of codes: a slice is a segment and a union of slices is a merge
(Section 2.4.4). ea = aEA + base and eb = aEB + base are the addresses at which the parts of the two
encodings below the current vertex begin. It writes the values, in the order of the list, to out,
and changes no other cell but those of its stack.
Time: c for each call and for each code passed to a call. -/
def PrunedSpec : Prop :=
  ∀ (n : ℕ) (x : PrunedArgs) (μ : ℕ → ℤ), PrunedPre lim μ n x →
    ∀ d, d + (n + 1) ≤ lim.depth →
    Meets lim P pPruned d (x.vals n) μ (c * Spec.prunedWork n x.codes) fun _ μ' =>
      Seg μ' x.out (Spec.prunedList x.EA x.EB n x.base x.codes) ∧
        SameOutside2 μ μ' x.out x.codes.length x.sp (n * (3 * x.codes.length + 11))

/-- gather(w, perm, src, dst): dst[i] := src[perm[i]] for i < w. -/
def GatherSpec : Prop :=
  ∀ (w perm src dst : ℕ) (μ : ℕ → ℤ) (π : List ℕ),
    dst + w ≤ lim.space → π.length = w → SegN μ perm π → (∀ i ∈ π, i < w) →
    perm + w ≤ dst → src + w ≤ dst →
    ∀ d, d ≤ lim.depth → Meets lim P pGather d [w, perm, src, dst] μ (c * (w + 1)) fun _ μ' =>
      (∀ i (h : i < π.length), μ' (dst + i) = μ (src + π[i])) ∧ SameOutside μ μ' dst w

/-- The shape of the running time of Theorem 5's program; work is the sum over the tiles of the work
of the pruned recursions. -/
def thm5Shape (p : Par) (w work : ℕ) : ℕ :=
  sharedShape p + (w + 1) * (p.L + 1) + ((p.L + 1) * (w + 10) + p.nT + 1) + (work + p.nT + 1)
    + (w + 1) + (p.m + 1)

end Entries

end Light.Sec2

end
end

section

/-!
# Theorem 30 in the light language: procedure numbers, time functions, specifications

This file contains no program, and its only proof is a short remark on the trie area when other
cells change. It states the specifications of the procedures 40 to 53 (`nineFirst` to `queryCore`).
The proof of a routine uses only the specifications of the routines that it calls.

* A routine takes its scalars and the base addresses of its arrays as arguments; no routine but
  `preCore` and `queryAt` knows the memory map. The routines for a tile assume the order in which
  their areas lie (`TileCtx.layout`).
* The specification of a routine is a proposition XSpec lim P: "procedure number Proc.x of the
  program P, started on these arguments in a memory that satisfies this, ends within tX steps with
  this result in a memory that satisfies that". The file of x proves XSpec for every program P that
  holds the body of x at the number Proc.x and meets the specifications of the routines that x
  calls. A caller assumes XSpec and feeds it to the rule for calls. XSpec holds at every depth d of
  calls that leaves the levels which x needs below itself.
* Conventions of the programs: the result of a procedure is what it leaves in its local 0; locals
  that are not arguments start at 0. In the proofs, lines such as "have hw := C.std.space_le" or
  "obtain ⟨⟩ := areas p t b0" state the facts on the limits and on the map that the later steps use.
* The larger routines have two records: XArgs holds the arguments and the data behind them, and
  XPre lim μ x says what the routine assumes about the limits and the memory.
* The pure models are those of the specifications of Section 4 (strings are lists of digits, level 1
  first: P_ij is 3(i - 1) + (j - 1), P₀ is 9, the star is 10).
* Time functions are definitions. The time function of a caller is written in terms of the time
  functions of its callees. Their constants are upper bounds, some with room to spare; only the
  shape matters. The lemmas `within8_tAllTiles` and `exists_tQueryCore_le` compare `tAllTiles` and
  `tQueryCore` with the expressions (8) and L ∑ α_d of the paper.
* Tries use addresses relative to the base tr of the trie area: the cell tr + a of the memory is the
  cell a of the trie array T. The area has cap cells, of which the first T.length are in use;
  nothing is assumed about the others (a new vertex clears its eleven cells); the number T.length
  is kept in the cell fp outside the area.

The routines, the pure functions that model them, and the lemmas that say what the models compute:

| number | routine | model | what is proved about the model |
|---|---|---|---|
| 40 | `nineFirst` | `nineFirst` | `head?_nineStrs`: it is the first string of `nineStrs` |
| 41 | `nineNext` | `nineNext` | `nineNext_getElem`: from string i of `nineStrs` to string i + 1 |
| 42 | `scatter` | `scatter`, `starRunIf` | `lowList` and `boxesOf` are built from them |
| 43 | `starFirst` | `starFirst`, `lastStar` | `starBoxes` is `nineStrs` mapped by `starFirst` |
| 44 | `horner` | `ofDigitList 10` | `ofDigitList_digitsT`: the code of a leaf |
| 45 | `lookup` | `trieLookup` | `TrieRep.lookup`, `TrieRep.walkOK` |
| 46 | `insert` | `trieInsert` | `TrieRep.insert`, `TrieRep.insertOK` |
| 47 | `newRoot` | `trieNew` | `TrieRep.new` |
| 48 | `sumTen` | sum of `tenValues` | `exists_lastStar_of_mem_starBoxes`, `abs_dp_partial_sum_le` |
| 49 | `fillList` | `fillTrie` | `fillTrie_rep`, `length_fillTrie_le` |
| 50 | `tile` | `tileTrie` | `fillUpTo_rep`, `length_tileTrie_le` |
| 51 | `allTiles` | `allTries` | `allTries_rep`, `length_allTries_le`, `lookup_allTries` |
| 52 | `outDigits` | `OutDigitsArgs.digits` | `digitsO_outStrOfPos`: the string of a position |
| 53 | `queryCore` | `trieQuery`, `queryTerms` | `trieQuery_allTries`, `abs_query_partial_sum_le` |

The last line of the table continues with `Theorem30.correct`. The model `boxValue` is computed by a
part of `fillList`, which calls `sumTen` for a box with stars.
-/

@[expose] public section

open ThreeSumApsp

namespace Light.Sec4

open ThreeSumApsp.Spec

/-! ## Vocabulary -/

/-- The trie area of cap cells from tr: its first cells hold the array T, and the cell fp holds the
length of T. Nothing is assumed about the rest of the area. -/
structure TrieMem (μ : ℕ → ℤ) (tr cap fp : ℕ) (T : List ℤ) : Prop where
  seg : Seg μ tr T
  free : μ fp = T.length
  le_cap : T.length ≤ cap
  fp_out : fp < tr ∨ tr + cap ≤ fp

/-- The trie area stays as it is if its cells and the cell fp do not change. -/
theorem TrieMem.keep {μ μ' : ℕ → ℤ} {tr cap fp : ℕ} {T : List ℤ} (h : TrieMem μ tr cap fp T)
    (hs : SameOn (fun b => Inside tr cap b ∨ b = fp) μ μ' := by light_keep) :
    TrieMem μ' tr cap fp T :=
  have hle := h.le_cap
  ⟨h.seg.keep, (hs fp (.inr rfl)).trans h.free, hle, h.fp_out⟩

/-- The memory μ' agrees with μ outside the trie area and the cell fp. -/
abbrev SameOutsideTrie (μ μ' : ℕ → ℤ) (tr cap fp : ℕ) : Prop :=
  SameOn (fun b => Outside tr cap b ∧ b ≠ fp) μ μ'

/-! ## Procedure numbers

The numbers 0 to 39 belong to Section 2, the numbers from 40 on to Section 4. This file fixes 40 to
53; the files of the other routines of Section 4 fix theirs. -/

namespace Proc
/-- The numbers of the fourteen routines, in the order in which they call each other. -/
abbrev nineFirst : ℕ := 40
@[inherit_doc nineFirst] abbrev nineNext : ℕ := 41
@[inherit_doc nineFirst] abbrev scatter : ℕ := 42
@[inherit_doc nineFirst] abbrev starFirst : ℕ := 43
@[inherit_doc nineFirst] abbrev horner : ℕ := 44
@[inherit_doc nineFirst] abbrev lookup : ℕ := 45
@[inherit_doc nineFirst] abbrev insert : ℕ := 46
@[inherit_doc nineFirst] abbrev newRoot : ℕ := 47
@[inherit_doc nineFirst] abbrev sumTen : ℕ := 48
@[inherit_doc nineFirst] abbrev fillList : ℕ := 49
@[inherit_doc nineFirst] abbrev tile : ℕ := 50
@[inherit_doc nineFirst] abbrev allTiles : ℕ := 51
@[inherit_doc nineFirst] abbrev outDigits : ℕ := 52
@[inherit_doc nineFirst] abbrev queryCore : ℕ := 53
end Proc

/-! ## Time functions -/

/-- The routines with one loop over a string of n or L digits: a constant number of steps for each
digit. -/
def tNineFirst (n : ℕ) : ℕ := 30 * n + 30
@[inherit_doc tNineFirst] def tNineNext (n : ℕ) : ℕ := 90 * n + 60
@[inherit_doc tNineFirst] def tScatter (L : ℕ) : ℕ := 60 * L + 30
@[inherit_doc tNineFirst] def tStarFirst (L : ℕ) : ℕ := 50 * L + 30
@[inherit_doc tNineFirst] def tHorner (L : ℕ) : ℕ := 20 * L + 10
@[inherit_doc tNineFirst] def tLookup (L : ℕ) : ℕ := 20 * L + 12
@[inherit_doc tNineFirst] def tInsert (L : ℕ) : ℕ := 220 * L + 20
/-- Eleven cells are cleared. -/
def tNewRoot : ℕ := 160
/-- Ten times: write a digit, look up, add. -/
def tSumTen (L : ℕ) : ℕ := 10 * (tLookup L + 40) + 30
/-- A round for one box: stars, value (both branches are paid for), insertion, next leaf. -/
def tFillRound (L : ℕ) : ℕ :=
  tStarFirst L + tHorner L + tSumTen L + tInsert L + tNineNext L + 116
/-- One box: the test of the loop and a round. -/
def tFillStep (L : ℕ) : ℕ := tFillRound L + 4
/-- The boxes with a given number of stars, cnt of them. -/
def tFillList (L cnt : ℕ) : ℕ := tNineFirst L + cnt * tFillStep L + 60
/-- The trie of a tile: its root, then the boxes with 0, …, m - t stars. -/
def tTile (L m t : ℕ) : ℕ :=
  tNewRoot + ((List.range (m - t + 1)).map fun e => tFillList L (starBoxes L m t e).length + 60).sum
    + 60
/-- All tiles. -/
def tAllTiles (L m t nB : ℕ) : ℕ := nB * (nB * (tTile L m t + 80) + 40) + 30
@[inherit_doc tNineFirst] def tOutDigits (L : ℕ) : ℕ := 70 * L + 40
/-- A query, once the digits of its output string are known. -/
def tQueryCore (L m t : ℕ) : ℕ :=
  2 * tNineFirst m + (lowList m t []).length * (tScatter L + tHorner L + tNineNext m + 90)
    + (boxesOf m t []).length * (tScatter L + tLookup L + tNineNext m + 90) + 120

/-! ## The enumeration of the strings with a bounded number of nines -/

/-- nineFirst(a, n, lo) writes the least string of n digits with lo nines. -/
def NineFirstSpec (lim : Limits) (P : Program) : Prop :=
  ∀ (a n lo : ℕ) (μ : ℕ → ℤ), lo ≤ n → a + n < lim.space →
    ∀ d, d ≤ lim.depth → Meets lim P Proc.nineFirst d [a, n, lo] μ (tNineFirst n) fun _ μ' =>
      SegN μ' a (nineFirst n lo) ∧ SameOutside μ μ' a n

/-- nineNext(a, n, lo, hi) replaces the string at a by the next one and returns 1, or leaves it and
returns 0 if it is the last one. -/
def NineNextSpec (lim : Limits) (P : Program) : Prop :=
  ∀ (a n lo hi : ℕ) (l : List ℕ) (μ : ℕ → ℤ), SegN μ a l → l ∈ nineStrs n lo hi →
    a + n < lim.space →
    ∀ d, d ≤ lim.depth → Meets lim P Proc.nineNext d [a, n, lo, hi] μ (tNineNext n) fun r μ' =>
      SegN μ' a ((nineNext lo hi l).getD l) ∧ r = (if (nineNext lo hi l).isSome then 1 else 0) ∧
        SameOutside μ μ' a n

/-! ## Strings -/

/-- scatter(w, s, out, L, star) writes at out the string at w with its nines replaced by the digits
of the string at s, whose leading nines are first turned into stars if star = 1. -/
def ScatterSpec (lim : Limits) (P : Program) : Prop :=
  ∀ (w s out L : ℕ) (star : Bool) (wl sl : List ℕ) (μ : ℕ → ℤ), SegN μ w wl → SegN μ s sl →
    wl.length = L → sl.length = wl.count 9 → Apart out L w L → Apart out L s sl.length →
    w + L < lim.space → s + sl.length < lim.space → out + L < lim.space →
    ∀ d, d ≤ lim.depth →
    Meets lim P Proc.scatter d [w, s, out, L, if star then 1 else 0] μ (tScatter L) fun _ μ' =>
      SegN μ' out (scatter wl (starRunIf star sl)) ∧ SameOutside μ μ' out L

/-- starFirst(cur, box, L, e) writes at box the string at cur with its first e nines turned into
stars; it returns the position of the last star (0 if e = 0). -/
def StarFirstSpec (lim : Limits) (P : Program) : Prop :=
  ∀ (cur box L e : ℕ) (l : List ℕ) (μ : ℕ → ℤ), SegN μ cur l → l.length = L → Apart box L cur L →
    cur + L < lim.space → box + L < lim.space →
    ∀ d, d ≤ lim.depth → Meets lim P Proc.starFirst d [cur, box, L, e] μ (tStarFirst L) fun r μ' =>
      SegN μ' box (starFirst e l) ∧ r = ((lastStar (starFirst e l)).getD 0 : ℕ) ∧
        SameOutside μ μ' box L

/-- horner(a, L) returns the number with the L decimal digits at a, most significant first. -/
def HornerSpec (lim : Limits) (P : Program) : Prop :=
  ∀ (a L : ℕ) (l : List ℕ) (μ : ℕ → ℤ), SegN μ a l → l.length = L → (∀ d ∈ l, d < 10) →
    a + L < lim.space →
    (10 : ℤ) ^ L ≤ lim.word →
    ∀ d, d ≤ lim.depth →
    Meets lim P Proc.horner d [a, L] μ (tHorner L) fun r μ' => r = (ofDigitList 10 l : ℕ) ∧
      μ' = μ

/-! ## Tries -/

/-- lookup(tr, root, key, L) returns the value stored for the string at key in the trie with the
given root. -/
def LookupSpec (lim : Limits) (P : Program) : Prop :=
  ∀ (tr root key L : ℕ) (T : List ℤ) (kl : List ℕ) (μ : ℕ → ℤ), Seg μ tr T → SegN μ key kl →
    kl.length = L →
    (∀ d ∈ kl, d < 11) → WalkOK T root kl → tr + T.length < lim.space → key + L < lim.space →
    ∀ d, d ≤ lim.depth → Meets lim P Proc.lookup d [tr, root, key, L] μ (tLookup L) fun r μ' =>
      r = trieLookup T root kl ∧ μ' = μ

/-- The arguments of insert(tr, root, key, L, val, fp), and the data behind them: the trie area of
cap cells at tr holds the array T, the cell fp holds its length, and the string kl is at key. -/
structure InsertArgs where
  (tr root key L : ℕ) (val : ℤ) (fp : ℕ)
  (cap : ℕ) (T : List ℤ) (kl : List ℕ)

/-- The values of the arguments of `insert`. -/
abbrev InsertArgs.vals (x : InsertArgs) : List ℤ := [x.tr, x.root, x.key, x.L, x.val, x.fp]

/-- What `insert` assumes: the tries and the string are in the memory, the walk down the string is
safe, there is room for one new vertex at each level, the string lies apart from the trie area and
from the free pointer, and everything lies within the memory. -/
structure InsertPre (lim : Limits) (μ : ℕ → ℤ) (x : InsertArgs) : Prop where
  trie : TrieMem μ x.tr x.cap x.fp x.T
  seg : SegN μ x.key x.kl
  len : x.kl.length = x.L
  digits : ∀ d ∈ x.kl, d < 11
  walk : InsertOK x.T x.root x.kl
  room : x.T.length + 11 * x.kl.length ≤ x.cap
  apart : Apart x.key x.kl.length x.tr x.cap := by light_arith
  free_out : Outside x.key x.kl.length x.fp := by light_arith
  area_in : x.tr + x.cap < lim.space := by light_arith
  key_in : x.key + x.kl.length < lim.space := by light_arith
  free_in : x.fp < lim.space := by light_arith

/-- insert(tr, root, key, L, val, fp) stores val for the string at key in the trie with the given
root. A new vertex is taken from the free part of the trie area, and its eleven cells are
cleared. -/
def InsertSpec (lim : Limits) (P : Program) : Prop :=
  ∀ (x : InsertArgs) (μ : ℕ → ℤ), InsertPre lim μ x →
    ∀ d, d ≤ lim.depth → Meets lim P Proc.insert d x.vals μ (tInsert x.L) fun _ μ' =>
      TrieMem μ' x.tr x.cap x.fp (trieInsert x.T x.root x.kl x.val) ∧
        SameOutsideTrie μ μ' x.tr x.cap x.fp

/-- newRoot(tr, fp) takes a new vertex from the free part of the trie area, clears its eleven cells,
and returns its address. -/
def NewRootSpec (lim : Limits) (P : Program) : Prop :=
  ∀ (tr cap fp : ℕ) (T : List ℤ) (μ : ℕ → ℤ), TrieMem μ tr cap fp T → T.length + 11 ≤ cap →
    tr + cap < lim.space →
    fp < lim.space →
    ∀ d, d ≤ lim.depth → Meets lim P Proc.newRoot d [tr, fp] μ tNewRoot fun r μ' =>
      r = T.length ∧ TrieMem μ' tr cap fp (trieNew T) ∧ SameOutsideTrie μ μ' tr cap fp

/-! ## The dynamic program of Lemma 29 -/

/-- The arguments of sumTen(tr, root, box, L, p), and the data behind them: the array T of the tries
is at tr, and the string l, which has a star at the position p, is at box. -/
structure SumTenArgs where
  (tr root box L p : ℕ)
  (T : List ℤ) (l : List ℕ)

/-- The values of the arguments of `sumTen`. -/
abbrev SumTenArgs.vals (x : SumTenArgs) : List ℤ := [x.tr, x.root, x.box, x.L, x.p]

/-- The ten values that `sumTen` adds up. -/
abbrev SumTenArgs.values (x : SumTenArgs) : List ℤ := tenValues (trieLookup x.T x.root) x.l x.p

/-- What `sumTen` assumes: the array of the tries and the box, which do not meet and lie within the
memory, the position of the star, that the ten strings are stored, and that the partial sums of
their values fit in a word. -/
structure SumTenPre (lim : Limits) (μ : ℕ → ℤ) (x : SumTenArgs) : Prop where
  area : Seg μ x.tr x.T
  seg : SegN μ x.box x.l
  len : x.l.length = x.L
  star : x.p < x.l.length
  digits : ∀ d ∈ x.l, d < 11
  walk : ∀ d < 10, WalkOK x.T x.root (x.l.set x.p d)
  sums : ∀ j ≤ 10, |(x.values.take j).sum| ≤ lim.word
  apart : Apart x.box x.l.length x.tr x.T.length := by light_arith
  area_in : x.tr + x.T.length < lim.space := by light_arith
  box_in : x.box + x.l.length < lim.space := by light_arith

/-- sumTen(tr, root, box, L, p) returns the sum of the ten values, looked up in the trie with the
given root, of the strings obtained from the string at box by writing 0, …, 9 at the position p; it
leaves the memory as it was. -/
def SumTenSpec (lim : Limits) (P : Program) : Prop :=
  ∀ (x : SumTenArgs) (μ : ℕ → ℤ), SumTenPre lim μ x →
    ∀ d, d + 1 ≤ lim.depth → Meets lim P Proc.sumTen d x.vals μ (tSumTen x.L) fun r μ' =>
      r = x.values.sum ∧ μ' = μ

/-- What the routines for a tile assume about their surroundings: the parameters, the two encodings
of the tile and where they are, the trie area, two scratch strings, and the limits. -/
structure TileCtx (lim : Limits) (L m t : ℕ) (encA encB : Leaf L → ℤ)
    (aA aB tr cap fp cur box : ℕ) : Prop where
  std : Std lim
  ht : t ≤ m
  hmL : m ≤ L
  /-- Every value and every partial sum fits in a word: A and B bound the encodings at the leaves
  with at most m symbols P₀, the only ones that are read. -/
  value_le : ∃ A B : ℤ, (∀ τ, (digitsT τ).count 9 ≤ m → |encA τ| ≤ A) ∧
    (∀ τ, (digitsT τ).count 9 ≤ m → |encB τ| ≤ B) ∧ 10 ^ m * (A * B) ≤ lim.word
  pow_le : (10 : ℤ) ^ L ≤ lim.word
  /-- The two encodings, the two scratch strings, the cell fp and the trie area lie in this order,
  and the last cell of the memory lies behind them. -/
  layout : InOrder (lim.space - 1)
    [(aA, 10 ^ L), (aB, 10 ^ L), (cur, L), (box, L), (fp, 1), (tr, cap)]

/-- The memory μ' agrees with μ outside the trie area, the cell fp, and the two scratch strings. -/
abbrev SameOutsideTile (μ μ' : ℕ → ℤ) (L tr cap fp cur box : ℕ) : Prop :=
  SameOn (fun b => Outside tr cap b ∧ b ≠ fp ∧ Outside cur L b ∧ Outside box L b) μ μ'

/-- The arguments of fillList(e, root, aA, aB, tr, fp, cur, box, L, mt), with mt = m - t, and the
data behind them: the encodings encA and encB of the tile are at aA and aB; the trie area of cap
cells at tr holds the array T, and fp holds its length; cur and box (L cells each) are scratch. The
array is described as in `fillTrie_rep`: tile is the number of the trie (the number of the tile),
roots tile its root, old what the other tries hold, and lo the address from which the tries stand
in the array. -/
structure FillListArgs where
  (L m t : ℕ)
  (encA encB : Leaf L → ℤ)
  (aA aB tr cap fp cur box e tile lo : ℕ)
  roots : ℕ → ℕ
  old : ℕ × List ℕ → Option ℤ
  T : List ℤ

namespace FillListArgs

variable (x : FillListArgs)

/-- The root of the trie of the tile. -/
abbrev root : ℕ := x.roots x.tile

/-- The values of the arguments of `fillList`. -/
abbrev vals : List ℤ :=
  [x.e, x.root, x.aA, x.aB, x.tr, x.fp, x.cur, x.box, x.L, (x.m - x.t : ℕ)]

/-- The boxes that `fillList` inserts. -/
abbrev boxes : List (List ℕ) := starBoxes x.L x.m x.t x.e

/-- What the tries hold when the boxes in pre have been inserted. -/
abbrev stored (pre : List (List ℕ)) : ℕ × List ℕ → Option ℤ :=
  storedUpTo x.old x.tile (arrT x.encA) (arrT x.encB) x.L x.m x.t x.e pre

end FillListArgs

/-- What `fillList` assumes: the surroundings of a tile, a trie that holds the boxes with fewer
stars, the tries and the two encodings in the memory, and room for L vertices for each box. -/
structure FillListPre (lim : Limits) (μ : ℕ → ℤ) (x : FillListArgs) : Prop where
  ctx : TileCtx lim x.L x.m x.t x.encA x.encB x.aA x.aB x.tr x.cap x.fp x.cur x.box
  stars_le : x.e ≤ x.m - x.t
  root_ne : x.root ≠ 0
  rep : TrieRep x.L x.lo x.T x.roots (x.stored [])
  trie : TrieMem μ x.tr x.cap x.fp x.T
  segA : Seg μ x.aA (arrT x.encA)
  segB : Seg μ x.aB (arrT x.encB)
  room : x.T.length + 11 * x.L * x.boxes.length ≤ x.cap

/-- fillList(e, root, aA, aB, tr, fp, cur, box, L, mt), with mt = m - t, inserts the boxes with e
stars, with their values, into the trie of the tile, which has the given root and holds the boxes
with fewer stars; for e ≥ 1 the values are sums of ten values looked up in it. -/
def FillListSpec (lim : Limits) (P : Program) : Prop :=
  ∀ (x : FillListArgs) (μ : ℕ → ℤ), FillListPre lim μ x →
    ∀ d, d + 2 ≤ lim.depth →
    Meets lim P Proc.fillList d x.vals μ (tFillList x.L x.boxes.length) fun _ μ' =>
      TrieMem μ' x.tr x.cap x.fp (fillTrie (arrT x.encA) (arrT x.encB) x.root x.e x.boxes x.T) ∧
        SameOutsideTile μ μ' x.L x.tr x.cap x.fp x.cur x.box

/-- The arguments of tile(aA, aB, ra, tr, fp, cur, box, L, mt), with mt = m - t, and the data behind
them: the encodings encA and encB of the tile are at aA and aB; the trie area of cap cells at tr
holds the tries s.cells of the earlier tiles, in which the values old are stored, and fp holds their
length; their roots s.roots, one for each tile, are in the cells from aR, and ra is the address of
the cell behind them; cur and box (L cells each) are scratch; the tries stand in the trie array from
the address lo on. -/
structure TileArgs where
  (L m t : ℕ)
  (encA encB : Leaf L → ℤ)
  (aA aB tr cap fp cur box aR : ℕ)
  s : TrieStore
  old : ℕ × List ℕ → Option ℤ
  lo : ℕ

/-- The trie array and the roots after the trie of the tile has been built. -/
def TileArgs.tries (x : TileArgs) : TrieStore :=
  tileTrie (arrT x.encA) (arrT x.encB) x.L x.m x.t x.s

/-- The number of cells for the roots, the older ones and the new one. -/
def TileArgs.cells (x : TileArgs) : ℕ := x.s.roots.length + 1

/-- The cells that `tile` keeps: those outside the trie area, the cell fp, the two scratch strings
and the cell of the new root. -/
abbrev TileArgs.Kept (x : TileArgs) (b : ℕ) : Prop :=
  Outside x.tr x.cap b ∧ b ≠ x.fp ∧ Outside x.cur x.L b ∧ Outside x.box x.L b ∧
    b ≠ x.aR + x.s.roots.length

/-- What `tile` assumes: the surroundings of a tile, the older tries and roots and the two encodings
in the memory, room for the new trie, and the place of the cells of the roots. -/
structure TilePre (lim : Limits) (μ : ℕ → ℤ) (x : TileArgs) : Prop where
  ctx : TileCtx lim x.L x.m x.t x.encA x.encB x.aA x.aB x.tr x.cap x.fp x.cur x.box
  rep : x.s.Holds x.L x.lo x.old
  trie : TrieMem μ x.tr x.cap x.fp x.s.cells
  roots : SegN μ x.aR x.s.roots
  segA : Seg μ x.aA (arrT x.encA)
  segB : Seg μ x.aB (arrT x.encB)
  room : x.s.cells.length + 11 * (1 + x.L * (boxes x.L x.m x.t).card) ≤ x.cap
  /-- The cells of the roots lie between the cell fp and the trie area. -/
  rootsPlace : x.fp < x.aR ∧ x.aR + x.cells ≤ x.tr

/-- `tile` builds the trie of one tile, with the values of all its boxes, on top of the older tries,
and writes its root into the cell behind the older roots. It changes only the trie area, the cell
fp, the two scratch strings and this cell. -/
def TileSpec (lim : Limits) (P : Program) : Prop :=
  ∀ (x : TileArgs) (μ : ℕ → ℤ), TilePre lim μ x →
    ∀ d, d + 3 ≤ lim.depth → Meets lim P Proc.tile d
      [x.aA, x.aB, (x.aR + x.s.roots.length : ℕ), x.tr, x.fp, x.cur, x.box, x.L, (x.m - x.t : ℕ)] μ
      (tTile x.L x.m x.t) fun _ μ' =>
        TrieMem μ' x.tr x.cap x.fp x.tries.cells ∧ SegN μ' x.aR x.tries.roots ∧ SameOn x.Kept μ μ'

/-- The arguments of allTiles(aENCA, aENCB, nB, T, aR, tr, fp, cur, box, L, mt), with T = 10^L and
mt = m - t, and the data behind them: the encodings of the nB row bands from aENCA and of the nB
column bands from aENCB (band β at the offset β 10^L), the cells of the roots from aR (one for each
tile), the trie area of cap cells from tr, the cell fp for its length, and two scratch strings cur
and box. -/
structure AllTilesArgs where
  (L m t nB : ℕ)
  (encA encB : ℕ → Leaf L → ℤ)
  (aENCA aENCB aR tr cap fp cur box : ℕ)

/-- The tries of all tiles, and their roots. -/
def AllTilesArgs.tries (x : AllTilesArgs) : TrieStore :=
  allTries x.L x.m x.t (tileList x.nB x.encA x.encB)

/-- The cells that `allTiles` keeps: those below cur and those behind the trie area. -/
abbrev AllTilesArgs.Kept (x : AllTilesArgs) (b : ℕ) : Prop := b < x.cur ∨ x.tr + x.cap ≤ b

/-- What `allTiles` assumes: the limits, room in the trie area for the tries of all tiles, the order
of the areas, the encodings in the memory, and the trie array [0]. -/
structure AllTilesPre (lim : Limits) (μ : ℕ → ℤ) (x : AllTilesArgs) : Prop where
  std : Std lim
  t_le : x.t ≤ x.m
  m_le : x.m ≤ x.L
  /-- Every value and every partial sum fits in a word: A and B bound the encodings of the bands at
  the leaves with at most m symbols P₀, the only ones that are read. -/
  value_le : ∃ A B : ℤ, (∀ β < x.nB, ∀ τ, (digitsT τ).count 9 ≤ x.m → |x.encA β τ| ≤ A) ∧
    (∀ β < x.nB, ∀ τ, (digitsT τ).count 9 ≤ x.m → |x.encB β τ| ≤ B) ∧
    10 ^ x.m * (A * B) ≤ lim.word
  pow_le : (10 : ℤ) ^ x.L ≤ lim.word
  cap_ge : 1 + x.nB * x.nB * (11 * (1 + x.L * (boxes x.L x.m x.t).card)) ≤ x.cap
  /-- The areas lie in this order, without overlap, below the end of the memory. -/
  order : x.aENCA + x.nB * 10 ^ x.L ≤ x.aENCB ∧ x.aENCB + x.nB * 10 ^ x.L ≤ x.cur ∧
    x.cur + x.L ≤ x.box ∧ x.box + x.L ≤ x.fp ∧ x.fp < x.aR ∧
    x.aR + x.nB * x.nB ≤ x.tr ∧ x.tr + x.cap < lim.space
  segA : ∀ β < x.nB, Seg μ (x.aENCA + β * 10 ^ x.L) (arrT (x.encA β))
  segB : ∀ β < x.nB, Seg μ (x.aENCB + β * 10 ^ x.L) (arrT (x.encB β))
  trie : TrieMem μ x.tr x.cap x.fp [0]

/-- `allTiles` builds the tries of all tiles, starting from the trie array [0], and changes nothing
below cur or behind the trie area. -/
def AllTilesSpec (lim : Limits) (P : Program) : Prop :=
  ∀ (x : AllTilesArgs) (μ : ℕ → ℤ), AllTilesPre lim μ x →
    ∀ d, d + 4 ≤ lim.depth →
    Meets lim P Proc.allTiles d [x.aENCA, x.aENCB, x.nB, (10 ^ x.L : ℕ), x.aR, x.tr, x.fp,
      x.cur, x.box, x.L, (x.m - x.t : ℕ)] μ (tAllTiles x.L x.m x.t x.nB) fun _ μ' =>
        TrieMem μ' x.tr x.cap x.fp x.tries.cells ∧ SegN μ' x.aR x.tries.roots ∧ SameOn x.Kept μ μ'

/-! ## A query -/

/-- The arguments of outDigits(gI, gJ, dI, dJ, aMASK, K0, L, wd) and the data behind them: gI and gJ
are the numbers of the blocks of I and J within their bands, dI and dJ the addresses of the base-3
digits rI and rJ of their offsets, aMASK the address of the list of the subsets (a mask of L cells
for each), k0 the number of blocks of a band, L the number of levels, m of which belong to a subset,
and wd the address of the result. -/
structure OutDigitsArgs where
  (gI gJ dI dJ aMASK k0 L wd m : ℕ)
  (rI rJ : List ℕ)

namespace OutDigitsArgs

variable (x : OutDigitsArgs)

/-- The mask of the subset of the block product (gI, gJ). -/
def mask : List Bool := unrank x.L x.m (x.gI * x.k0 + x.gJ)

/-- The address of that mask in the list of the subsets. -/
def base : ℕ := x.aMASK + (x.gI * x.k0 + x.gJ) * x.L

/-- The digits of the output string: 9 at the levels of the subset, and elsewhere 3 a + b for the
next digits a of rI and b of rJ. -/
def digits : List ℕ := outDigits x.m x.mask x.rI x.rJ

end OutDigitsArgs

/-- What `outDigits` assumes: the mask of the subset and the digits of the two offsets stand in the
memory, and the L cells from wd are apart from all three. -/
structure OutDigitsPre (lim : Limits) (μ : ℕ → ℤ) (x : OutDigitsArgs) : Prop where
  std : Std lim
  m_le : x.m ≤ x.L
  gI_lt : x.gI < x.k0
  gJ_lt : x.gJ < x.k0
  index_lt : x.gI * x.k0 + x.gJ < x.L.choose x.m
  segMask : SegN μ x.base (x.mask.map fun b => if b then 1 else 0)
  segI : SegN μ x.dI x.rI
  segJ : SegN μ x.dJ x.rJ
  lenI : x.rI.length = x.L - x.m
  lenJ : x.rJ.length = x.L - x.m
  ltI : ∀ a ∈ x.rI, a < 3
  ltJ : ∀ a ∈ x.rJ, a < 3
  apartMask : Apart x.wd x.L x.base x.L
  apartI : Apart x.wd x.L x.dI (x.L - x.m)
  apartJ : Apart x.wd x.L x.dJ (x.L - x.m)
  spaceMasks : x.aMASK + x.k0 * x.k0 * x.L < lim.space
  spaceI : x.dI + x.L < lim.space
  spaceJ : x.dJ + x.L < lim.space
  spaceDest : x.wd + x.L < lim.space

/-- `outDigits` writes the digits of the output string at wd and changes nothing else. -/
def OutDigitsSpec (lim : Limits) (P : Program) : Prop :=
  ∀ (x : OutDigitsArgs) (μ : ℕ → ℤ), OutDigitsPre lim μ x →
    ∀ d, d ≤ lim.depth →
    Meets lim P Proc.outDigits d [x.gI, x.gJ, x.dI, x.dJ, x.aMASK, x.k0, x.L, x.wd] μ
      (tOutDigits x.L) fun _ μ' => SegN μ' x.wd x.digits ∧ SameOutside μ μ' x.wd x.L

/-- The arguments of queryCore(aA, aB, tr, root, wd, ss, box, L, m, t) and the data behind them: the
encodings encA and encB of the tile are at aA and aB, the trie array T at tr, root is the root of
the trie of the tile, the digits of the output string η are at wd; ss (m cells) and box (L cells)
are scratch. -/
structure QueryCoreArgs where
  (L m t : ℕ)
  (encA encB : Leaf L → ℤ)
  η : OutStr L
  (aA aB tr root wd ss box : ℕ)
  T : List ℤ

/-- The numbers that the query adds up, in the order in which it adds them. -/
def QueryCoreArgs.terms (x : QueryCoreArgs) : List ℤ :=
  queryTerms x.m x.t (arrT x.encA) (arrT x.encB) (trieLookup x.T x.root) (digitsO x.η)

/-- What `queryCore` assumes: the data stand in the memory, every box of the query is found in the
trie of the tile, all partial sums fit in a word, and the two scratch strings are apart from each
other and from the data. -/
structure QueryCorePre (lim : Limits) (μ : ℕ → ℤ) (x : QueryCoreArgs) : Prop where
  std : Std lim
  t_le : x.t ≤ x.m
  card : (innerSetO x.η).card = x.m
  segA : Seg μ x.aA (arrT x.encA)
  segB : Seg μ x.aB (arrT x.encB)
  segT : Seg μ x.tr x.T
  segDigits : SegN μ x.wd (digitsO x.η)
  walk : ∀ l ∈ boxesOf x.m x.t (digitsO x.η), WalkOK x.T x.root l
  sums : ∀ j, |(x.terms.take j).sum| ≤ lim.word
  /-- The products at the leaves with at most m symbols P₀, the only ones that are read. -/
  prod : ∀ τ, (digitsT τ).count 9 ≤ x.m → |x.encA τ * x.encB τ| ≤ lim.word
  pow : (10 : ℤ) ^ x.L ≤ lim.word
  ss_wd : Apart x.ss x.m x.wd x.L
  box_wd : Apart x.box x.L x.wd x.L
  ss_box : Apart x.ss x.m x.box x.L
  ss_aA : Apart x.ss x.m x.aA (10 ^ x.L)
  ss_aB : Apart x.ss x.m x.aB (10 ^ x.L)
  box_aA : Apart x.box x.L x.aA (10 ^ x.L)
  box_aB : Apart x.box x.L x.aB (10 ^ x.L)
  ss_tr : Apart x.ss x.m x.tr x.T.length
  box_tr : Apart x.box x.L x.tr x.T.length
  aA_lt : x.aA + 10 ^ x.L < lim.space
  aB_lt : x.aB + 10 ^ x.L < lim.space
  tr_lt : x.tr + x.T.length < lim.space
  wd_lt : x.wd + x.L < lim.space
  ss_lt : x.ss + x.m < lim.space
  box_lt : x.box + x.L < lim.space

/-- `queryCore` returns the sum `trieQuery` for the output string whose digits are at wd: the
products at its leaves of order below t, read from the two encodings, and what the trie with the
given root holds for its boxes. This is the sum of Lemma 28 if the trie holds the values of the
boxes (`trieQuery_allTries`). The routine changes only the two scratch strings. -/
def QueryCoreSpec (lim : Limits) (P : Program) : Prop :=
  ∀ (x : QueryCoreArgs) (μ : ℕ → ℤ), QueryCorePre lim μ x →
    ∀ d, d + 1 ≤ lim.depth →
    Meets lim P Proc.queryCore d [x.aA, x.aB, x.tr, x.root, x.wd, x.ss, x.box, x.L, x.m, x.t] μ
      (tQueryCore x.L x.m x.t) fun r μ' =>
        r = trieQuery x.m x.t (arrT x.encA) (arrT x.encB) x.T x.root (digitsO x.η) ∧
          SameOutside2 μ μ' x.ss x.m x.box x.L

end Light.Sec4

end
end

section

/-!
# Corollaries 26 and 31 in the light language: procedure numbers, time functions and interfaces

Proof of Corollary 26: "Setting up. Let m := ⌈log₄ D⌉, and pad the inner dimension to 4^m < 4D with
zero columns of X and zero rows of Y." Proof of Corollary 31: "We repeat the proof of Corollary 26
with L := ⌈cm⌉ and t := ⌈θm⌉"; "for smaller m the corollary again holds trivially". Here a query
then computes an inner product, which takes a bounded number of steps since D is bounded.

The routines are relocatable: they receive the addresses of X and Y and a free pointer fr. From fr
on they use

    flag (1) | b0 (1) | 4^m (1) | X' (N 4^m) | Y' (4^m N) | the block of Theorem 30 from b0 on

flag = 1 says that the data structure of Theorem 30 has been built for the padded matrices X', Y';
flag = 0 that m is below the threshold m₀ (a constant of the program text) and that queries compute
inner products. Nothing is assumed about the cells from fr on.
-/

@[expose] public section

namespace Light.Sec4

open ThreeSumApsp ThreeSumApsp.Spec

namespace Proc
abbrev copy : ℕ := 58
abbrev fill : ℕ := 59
abbrev log4 : ℕ := 60
abbrev padX : ℕ := 62
abbrev ipAt : ℕ := 63
abbrev pre31 : ℕ := 64
abbrev query31 : ℕ := 65
abbrev preMain31 : ℕ := 66
abbrev queryMain31 : ℕ := 67
abbrev offline32 : ℕ := 68
abbrev offlineMain32 : ℕ := 69
abbrev allInstances26 : ℕ := 70
abbrev regimeTest26 : ℕ := 71
abbrev levels31 : ℕ := 72
abbrev switch31 : ℕ := 73
end Proc

/-! ## Time functions -/

def tCopy (n : ℕ) : ℕ := 16 * n + 6
def tFill (n : ℕ) : ℕ := 13 * n + 6
def tLog4 (m : ℕ) : ℕ := 20 * m + 20
/-- For each row: a copy, a fill, and the arithmetic of the addresses. -/
def tPadX (N D' : ℕ) : ℕ := N * (16 * D' + 80) + 10
def tIpAt (D : ℕ) : ℕ := 40 * D + 20

/-! ## The small routines -/

/-- copy(src, dst, n). -/
def CopySpec (lim : Limits) (P : Program) : Prop :=
  ∀ (src dst n : ℕ) (μ : ℕ → ℤ), src + n ≤ lim.space → dst + n ≤ lim.space → n < lim.space →
      (src + n ≤ dst ∨ dst + n ≤ src) →
    ∀ d, d ≤ lim.depth → Meets lim P Proc.copy d [src, dst, n] μ (tCopy n) fun _ μ' =>
        (∀ i < n, μ' (dst + i) = μ (src + i)) ∧ SameOutside μ μ' dst n

/-- fill(dst, n, x). -/
def FillSpec (lim : Limits) (P : Program) : Prop :=
  ∀ (dst n : ℕ) (x : ℤ) (μ : ℕ → ℤ), dst + n ≤ lim.space → n < lim.space →
    ∀ d, d ≤ lim.depth → Meets lim P Proc.fill d [dst, n, x] μ (tFill n) fun _ μ' =>
        (∀ i < n, μ' (dst + i) = x) ∧ SameOutside μ μ' dst n

/-- log4(D, a) returns m = ⌈log₄ D⌉ and writes 4^m to the cell a. -/
def Log4Spec (lim : Limits) (P : Program) : Prop :=
  ∀ (D₀ a : ℕ) (μ : ℕ → ℤ), a < lim.space → ((4 ^ Nat.clog 4 D₀ : ℕ) : ℤ) ≤ lim.word →
      (Nat.clog 4 D₀ : ℤ) ≤ lim.word →
    ∀ d, d ≤ lim.depth → Meets lim P Proc.log4 d [D₀, a] μ (tLog4 (Nat.clog 4 D₀)) fun r μ' =>
      r = Nat.clog 4 D₀ ∧ μ' = Function.update μ a ((4 ^ Nat.clog 4 D₀ : ℕ) : ℤ)

/-- padX(N, D, D', aX, aX') writes X, padded with zero columns to D' columns, to aX'. -/
def PadXSpec (lim : Limits) (P : Program) : Prop :=
  ∀ (N D₀ D' aX aX' : ℕ) (X : Matrix (Fin N) (Fin D₀) ℤ) (μ : ℕ → ℤ), D₀ ≤ D' → 1 ≤ D' →
      MatAt μ aX X → aX + N * D₀ ≤ aX' →
    aX' + N * D' < lim.space →
    ∀ d, d + 1 ≤ lim.depth → Meets lim P Proc.padX d [N, D₀, D', aX, aX'] μ (tPadX N D') fun _ μ' =>
      MatAt μ' aX' (padInnerCols D' X) ∧ SameOutside μ μ' aX' (N * D')

/-- ipAt(I, J, N, D, aX, aY) returns (XY)[I, J] as an inner product. -/
def IpAtSpec (lim : Limits) (P : Program) : Prop :=
  ∀ (N D₀ aX aY : ℕ) (X : Matrix (Fin N) (Fin D₀) ℤ) (Y : Matrix (Fin D₀) (Fin N) ℤ) (U : ℤ)
      (μ : ℕ → ℤ) (I J : Fin N),
    1 ≤ D₀ → MatAt μ aX X → MatAt μ aY Y → (∀ i j, |X i j| ≤ U) →
        (∀ i j, |Y i j| ≤ U) → aX + N * D₀ < lim.space →
    aY + D₀ * N < lim.space → (D₀ : ℤ) * (U * U) ≤ lim.word →
    ∀ d, d ≤ lim.depth →
    Meets lim P Proc.ipAt d [(I : ℕ), (J : ℕ), N, D₀, aX, aY] μ (tIpAt D₀) fun r μ' =>
        r = (X * Y) I J ∧ μ' = μ

/-! ### copy and fill are those of the library -/

theorem copy_ok {lim : Limits} {P : Program} (hP : P[Proc.copy]? = some copyBody)
    (hstd : Std lim) : CopySpec lim P := by
  intro src dst n μ h1 h2 _ h4 d _
  exact copy_meets hP hstd.space_le h1 h2 h4

theorem fill_ok {lim : Limits} {P : Program} (hP : P[Proc.fill]? = some fillBody)
    (hstd : Std lim) : FillSpec lim P := by
  intro dst n x μ h1 _ d _
  refine (fill_meets hP hstd.space_le h1).mono le_rfl fun _ μ' h => ⟨fun i hi => ?_, h.2⟩
  have := h.1 i (by simpa using hi)
  simpa using this

/-! ### ⌈log₄ D⌉ -/

namespace Log4

/-- The locals of log4: the argument D, which the result replaces; the address a; the power of 4;
and its exponent. -/
abbrev Dim : ℕ := 0
@[inherit_doc Dim] abbrev Cell : ℕ := 1
@[inherit_doc Dim] abbrev Power : ℕ := 2
@[inherit_doc Dim] abbrev Exp : ℕ := 3

end Log4

open Log4 in
/-- log4(D, a): multiply by 4 until D is reached; store the power at a and return the exponent. -/
def log4Body : Stmt :=
  .set Power (k 1) ;; .set Exp (k 0) ;;
  .while (v Power <' v Dim) (.set Power (v Power *' k 4) ;; .set Exp (v Exp +' k 1)) ;;
  .store (v Cell) (v Power) ;; .set Dim (v Exp)

theorem log4_meets {lim : Limits} {P : Program} (hP : P[Proc.log4]? = some log4Body)
    (hstd : Std lim) : Log4Spec lim P := by
  intro D₀ a μ ha hw hmw
  refine fun d _ => ⟨log4Body, hP, ?_⟩
  have h100 := hstd.const_le
  obtain ⟨F, hF⟩ : ∃ F, F = 4 ^ Nat.clog 4 D₀ := ⟨_, rfl⟩
  have hge : D₀ ≤ F := hF ▸ Nat.le_pow_clog (by norm_num) D₀
  rw [← hF] at hw ⊢
  unfold log4Body tLog4
  -- pow := 1 ; exp := 0
  light_set 1
  light_set 0
  -- while pow < D: pow := pow * 4 ; exp := exp + 1.  Before round i, pow = 4^i and exp = i.
  refine Ends.next _ (Ends.whileBlock (fun i σ => σ = ⟨frame [D₀, a, ((4 ^ i : ℕ) : ℤ), i], μ⟩)
    (Nat.clog 4 D₀) rfl ?round ?done (hT := le_rfl))
  case round =>
    rintro i _ hi rfl
    have hlt := (Nat.lt_clog_iff_pow_lt (by norm_num)).1 hi
    have hpow : 4 ^ i * 4 ≤ F := by
      rw [hF, ← pow_succ]
      exact Nat.pow_le_pow_right (by norm_num) hi
    rw [pow_succ]
    generalize 4 ^ i = p at hlt hpow ⊢
    exact ⟨by light_side, by simp; omega, by light_side, by simp [update_frame_setLocal]⟩
  case done =>
    rintro _ rfl
    rw [← hF]
    refine ⟨by light_side, by simp; omega, ?_⟩
    -- mem[a] := pow ; return exp
    light_store a F
    light_set (Nat.clog 4 D₀ : ℤ)
    exact ⟨rfl, rfl⟩

end Light.Sec4

end
end

section

/-!
# Pruned encodings: the contracts

The data structure of Section 4 reads the encoding of a band only at the leaves whose code has at
most m digits 9 (the boxes with no star and the strings of the low lists).  The pruned encoder
computes only these leaves: below the term number 9 (the term P₀) it recurses with one 9 fewer
allowed, and with none left it skips that term.  The other cells of the output keep what was there.

* `ninesIdx L i`: the number of digits 9 among the L decimal digits of i (most significant first).
* `retW L r`: the number of leaves with at most r nines, `∑_{j ≤ r} C(L, j) 9^{L-j}`, by its
  recursion; the pruned encoder takes `O(retW L r)` steps.
* `RetSeg L r μ a l`: the cells from a hold l at the positions with at most r nines.
* `EncodePLSpec`, `EncodePRSpec`: the entries of the pruned encoder (procedure `pEncodeP`, arguments
  `[n, src, dst, scr, tab, p7, p10, r]`).
* `SharedReadyP`, `sharedShapeP`, `SharedSpecP`: the shared stage with pruned encodings (procedure
  `pSharedP`, the same arguments as `pShared`, budget `m`).
-/

@[expose] public section

namespace Light.Sec2

open ThreeSumApsp

/-- The number of digits 9 among the `L` decimal digits of `i`, most significant first. -/
def ninesIdx : ℕ → ℕ → ℕ
  | 0, _ => 0
  | L + 1, i => (if i / 10 ^ L = 9 then 1 else 0) + ninesIdx L (i % 10 ^ L)

/-- The number of strings of `L` decimal digits with at most `r` nines. -/
def retW : ℕ → ℕ → ℕ
  | 0, _ => 1
  | L + 1, 0 => 9 * retW L 0
  | L + 1, r + 1 => 9 * retW L (r + 1) + retW L r

/-- The cells from `a` hold the list `l` at the positions whose `L` digits have at most `r`
nines. -/
def RetSeg (L r : ℕ) (μ : ℕ → ℤ) (a : ℕ) (l : List ℤ) : Prop :=
  ∀ i < l.length, ninesIdx L i ≤ r → μ (a + i) = l.getD i 0

/-! ## The numbers of the procedures (unused numbers of Section 2) -/

/-- The number of the pruned encoder. -/
def pEncodeP : ℕ := 29
/-- The number of the pruned encodeBands. -/
def pEncodeBandsP : ℕ := 30
/-- The number of the shared stage with pruned encodings. -/
def pSharedP : ℕ := 31

section Entries

variable (lim : Limits) (P : Program) (c : ℕ)

/-- encodeP(n, src, dst, scr, tab, p7, p10, r), with the coefficients φ: the encoding of the array a
at src, at the leaves with at most r nines, within c · retW n r steps. -/
def EncodePLSpec : Prop :=
  ∀ (n Lmax src dst scr tab p7 p10 r : ℕ) (μ : ℕ → ℤ) (a : LeftStr n → ℤ) (V : ℤ),
    EncodePlaces lim n Lmax src dst scr tab p7 p10 μ →
    Seg μ tab Spec.phiFlat → Seg μ src (Spec.arrL a) → (∀ u, |a u| ≤ V) →
    7 ^ (n + 1) * V ≤ lim.word →
    ∀ d, d + (n + 1) ≤ lim.depth →
    Meets lim P pEncodeP d [n, src, dst, scr, tab, p7, p10, r] μ (c * retW n r) fun _ μ' =>
      RetSeg n r μ' dst (Spec.arrT (encodingL a)) ∧ SameOutside2 μ μ' dst (10 ^ n) scr (7 ^ n)

/-- The same procedure with the coefficients ψ. -/
def EncodePRSpec : Prop :=
  ∀ (n Lmax src dst scr tab p7 p10 r : ℕ) (μ : ℕ → ℤ) (b : RightStr n → ℤ) (V : ℤ),
    EncodePlaces lim n Lmax src dst scr tab p7 p10 μ →
    Seg μ tab Spec.psiFlat → Seg μ src (Spec.arrR b) → (∀ v, |b v| ≤ V) →
    7 ^ (n + 1) * V ≤ lim.word →
    ∀ d, d + (n + 1) ≤ lim.depth →
    Meets lim P pEncodeP d [n, src, dst, scr, tab, p7, p10, r] μ (c * retW n r) fun _ μ' =>
      RetSeg n r μ' dst (Spec.arrT (encodingR b)) ∧ SameOutside2 μ μ' dst (10 ^ n) scr (7 ^ n)

end Entries

/-! ## The shared stage with pruned encodings -/

/-- What the shared stage with pruned encodings leaves behind: the tables, the directory, and the
encodings of all bands at the leaves with at most m nines. -/
structure SharedReadyP (p : Par) (hmL : p.m ≤ p.L) (aX aY b0 : ℕ)
    (X : Matrix (Fin p.N) (Fin (ThreeSumApsp.D p.m)) ℤ)
    (Y : Matrix (Fin (ThreeSumApsp.D p.m)) (Fin p.N) ℤ) (μ : ℕ → ℤ) : Prop
  extends SharedTables p b0 μ where
  dir : SegN μ (p.aDIR b0) (dirList p aX aY b0)
  encA : ∀ β < p.nB, RetSeg p.L p.m μ (p.aENCA b0 + β * p.T)
    (Spec.arrT (encodingL (bandArrayL (Spec.stdLayout hmL) X β)))
  encB : ∀ β < p.nB, RetSeg p.L p.m μ (p.aENCB b0 + β * p.T)
    (Spec.arrT (encodingR (bandArrayR (Spec.stdLayout hmL) Y β)))

/-- The shape of the running time of the shared stage with pruned encodings. -/
def sharedShapeP (p : Par) : ℕ :=
  (p.L + 1) ^ 2 + (Nat.sqrt p.K + 1) + (p.KK + 1) * (p.L + 1) + (p.N + 1) * (p.Lo + 1)
    + (p.D + 1) * (p.m + 1)
    + p.nB * (retW p.L p.m + bandArrayShape p)

variable (lim : Limits) (P : Program) (c : ℕ) in
/-- sharedP(L, m, N, D, aX, aY, b0): fills the shared block, with pruned encodings. -/
def SharedSpecP : Prop :=
  ∀ (p : Par) (hmL : p.m ≤ p.L) (aX aY b0 : ℕ) (μ : ℕ → ℤ)
    (X : Matrix (Fin p.N) (Fin (ThreeSumApsp.D p.m)) ℤ)
    (Y : Matrix (Fin (ThreeSumApsp.D p.m)) (Fin p.N) ℤ) (V : ℤ),
    SharedPre lim p aX aY b0 X Y V μ →
    ∀ d, d + (p.L + 3) ≤ lim.depth →
    Meets lim P pSharedP d [p.L, p.m, p.N, p.D, aX, aY, b0] μ (c * sharedShapeP p) fun _ μ' =>
      SharedReadyP p hmL aX aY b0 X Y μ' ∧ SameOutside μ μ' b0 (p.sharedEnd b0 - b0)

/-! ## Basic facts -/

/-- A full segment is a pruned one. -/
theorem Seg.retSeg {L r : ℕ} {μ : ℕ → ℤ} {a : ℕ} {l : List ℤ} (h : Seg μ a l) :
    RetSeg L r μ a l := fun _ hi _ => h.getD hi 0

/-- With a budget of at least `L` nines nothing is pruned. -/
theorem ninesIdx_le (L i : ℕ) : ninesIdx L i ≤ L := by
  induction L generalizing i with
  | zero => simp [ninesIdx]
  | succ L ih =>
    have := ih (i % 10 ^ L)
    simp only [ninesIdx]
    split_ifs <;> omega

/-- `9^L ≤ retW L r`. -/
theorem nine_pow_le_retW (L r : ℕ) : 9 ^ L ≤ retW L r := by
  induction L generalizing r with
  | zero => simp [retW]
  | succ L ih =>
    cases r with
    | zero => simp only [retW, pow_succ]; have := ih 0; omega
    | succ r => simp only [retW, pow_succ]; have := ih (r + 1); omega

/-- `retW L r ≤ 10^L`. -/
theorem retW_le (L r : ℕ) : retW L r ≤ 10 ^ L := by
  induction L generalizing r with
  | zero => simp [retW]
  | succ L ih =>
    cases r with
    | zero => simp only [retW, pow_succ]; have := ih 0; omega
    | succ r => simp only [retW, pow_succ]; have := ih (r + 1); have := ih r; omega

end Light.Sec2

end
end

section

/-!
# The memory map of Theorem 5: what depends on which cells

SharedReady.dirs lists the cells of the directory that the solver reads. SharedTables are the tables
of the shared block without the directory and the encodings; they depend only on the cells between
these two (SharedTables.congr), and all that the shared stage leaves behind depends only on the
cells of the shared block, without the last of the 32 cells of the directory, which the shared stage
does not use (SharedReady.congr, SharedReady.of_agree).
-/

public section

namespace Light.Sec2

open ThreeSumApsp

/-! ## The directory -/

variable {p : Par} {hmL : p.m ≤ p.L} {aX aY b0 : ℕ}
  {X : Matrix (Fin p.N) (Fin (ThreeSumApsp.D p.m)) ℤ}
  {Y : Matrix (Fin (ThreeSumApsp.D p.m)) (Fin p.N) ℤ} {μ μ' : ℕ → ℤ}

/-- Cell j of the directory, with the address in the form in which the evaluation of mem[b0 + j]
meets it. -/
theorem SharedReady.dir_read (h : SharedReady p hmL aX aY b0 X Y μ) {j : ℕ} (hj : j < 31) :
    μ ((b0 : ℤ) + j).toNat = ((dirList p aX aY b0).getD j 0 : ℕ) := by
  rw [toNat_natCast_add_natCast]
  exact h.dir.read (by simpa [dirList] using hj)

/-- The cells of the directory that the solver reads, one equation for each. -/
theorem SharedReady.dirs (h : SharedReady p hmL aX aY b0 X Y μ) :
    μ ((b0 : ℤ) + 4).toNat = (p.Lo : ℕ) ∧ μ ((b0 : ℤ) + 7).toNat = (p.K0 : ℕ)
      ∧ μ ((b0 : ℤ) + 9).toNat = (p.nB : ℕ) ∧ μ ((b0 : ℤ) + 10).toNat = (p.T : ℕ)
      ∧ μ ((b0 : ℤ) + 17).toNat = (p.aP10 b0 : ℕ) ∧ μ ((b0 : ℤ) + 21).toNat = (p.aMASK b0 : ℕ)
      ∧ μ ((b0 : ℤ) + 22).toNat = (p.aBAND b0 : ℕ) ∧ μ ((b0 : ℤ) + 24).toNat = (p.aDIG3 b0 : ℕ)
      ∧ μ ((b0 : ℤ) + 26).toNat = (p.aENCA b0 : ℕ) ∧ μ ((b0 : ℤ) + 27).toNat = (p.aENCB b0 : ℕ)
      ∧ μ ((b0 : ℤ) + 30).toNat = (p.sharedEnd b0 : ℕ) :=
  ⟨h.dir_read (j := 4) (by omega), h.dir_read (j := 7) (by omega),
    h.dir_read (j := 9) (by omega), h.dir_read (j := 10) (by omega),
    h.dir_read (j := 17) (by omega), h.dir_read (j := 21) (by omega),
    h.dir_read (j := 22) (by omega), h.dir_read (j := 24) (by omega),
    h.dir_read (j := 26) (by omega), h.dir_read (j := 27) (by omega),
    h.dir_read (j := 30) (by omega)⟩

/-! ## Only the shared block matters -/

/-- The tables lie between the directory and the encodings: they are still there in a memory that
agrees on these cells. -/
theorem SharedTables.congr {p : Par} {b0 : ℕ} {μ μ' : ℕ → ℤ} (h : SharedTables p b0 μ)
    (he : ∀ x, p.aP3 b0 ≤ x → x < p.aENCA b0 → μ' x = μ x) : SharedTables p b0 μ' := by
  have hplaces := p.places b0
  have lp : ∀ b, (powList b (p.L + 1)).length = p.L + 1 := fun b => length_powList b _
  have lphi := Spec.length_phiFlat
  have lpsi := Spec.length_psiFlat
  refine
    { p3 := h.p3.congr fun i hi => he _ (by omega) (by rw [lp] at hi; omega)
      p4 := h.p4.congr fun i hi => he _ (by omega) (by rw [lp] at hi; omega)
      p7 := h.p7.congr fun i hi => he _ (by omega) (by rw [lp] at hi; omega)
      p10 := h.p10.congr fun i hi => he _ (by omega) (by rw [lp] at hi; omega)
      phi := h.phi.congr fun i hi => he _ (by omega) (by omega)
      psi := h.psi.congr fun i hi => he _ (by omega) (by omega)
      mask := fun s hs => (h.mask s hs).congr fun i hi => he _ (by omega) ?_
      band := fun I hI => (he _ (by omega) (by omega)).trans (h.band I hI)
      block := fun I hI => (he _ (by omega) (by omega)).trans (h.block I hI)
      dig3 := fun I hI => (h.dig3 I hI).congr fun i hi => he _ (by omega) ?_
      dig4 := fun x hx => (h.dig4 x hx).congr fun i hi => he _ (by omega) ?_ }
  · rw [List.length_map, Spec.length_unrank] at hi
    have := Nat.mul_add_lt_mul hs hi
    omega
  · have := Nat.mul_add_lt_mul hI (show i < p.Lo by simpa [ThreeSumApsp.digitList] using hi)
    omega
  · have := Nat.mul_add_lt_mul hx (show i < p.m by simpa [ThreeSumApsp.digitList] using hi)
    omega

/-- What the shared stage leaves behind is kept by a memory that agrees on the cells of the shared
block, but for cell 31 of the directory, which the shared stage does not use. -/
theorem SharedReady.congr (h : SharedReady p hmL aX aY b0 X Y μ)
    (hag : ∀ a, b0 ≤ a → a < p.sharedEnd b0 → a ≠ b0 + 31 → μ' a = μ a) :
    SharedReady p hmL aX aY b0 X Y μ' := by
  have hplaces := p.places b0
  have tb : SharedTables p b0 μ' :=
    h.toSharedTables.congr fun x hlo hx => hag x (by omega) (by omega) (by omega)
  have henc : ∀ {a β i : ℕ}, p.aENCA b0 ≤ a → a + p.nB * p.T ≤ p.sharedEnd b0 → β < p.nB →
      i < p.T → μ' (a + β * p.T + i) = μ (a + β * p.T + i) := fun ha hend hβ hi => by
    have := Nat.mul_add_lt_mul hβ hi
    exact hag _ (by omega) (by omega) (by omega)
  refine
    { tb with
      dir := h.dir.congr fun i hi => ?_
      encA := fun β hβ => (h.encA β hβ).congr fun i hi =>
        henc le_rfl (by omega) hβ (by rwa [Spec.length_arrT] at hi)
      encB := fun β hβ => (h.encB β hβ).congr fun i hi =>
        henc (by omega) (by omega) hβ (by rwa [Spec.length_arrT] at hi) }
  simp only [dirList, List.length_map, List.length_cons, List.length_nil] at hi
  simp only [Par.aDIR]
  exact hag _ (by omega) (by omega) (by omega)

/-- What the shared stage leaves behind is kept by a memory that agrees on all cells below the end
of the shared block, but for cell 31 of the directory. -/
theorem SharedReady.of_agree (h : SharedReady p hmL aX aY b0 X Y μ)
    (hag : ∀ a, a < p.sharedEnd b0 → a ≠ b0 + 31 → μ' a = μ a) :
    SharedReady p hmL aX aY b0 X Y μ' :=
  h.congr fun a _ => hag a

end Light.Sec2

end
end

section

/-!
# An entry of the product as an inner product

Proof of Corollary 26: "(For m < 60, D is bounded by a constant, and the corollary holds
trivially.)"; proof of Corollary 31: "for smaller m the corollary again holds trivially". In the
programs a query then computes an inner product, of a bounded number D of summands. The routine adds
the D products X[I, s] Y[s, J]. `ipPart` is the sum of the first s of them, with its recursion
(`ipPart_succ`), its bound (`abs_ipPart_le`) and its last value (`ipPart_full`); `ipAt_meets` is the
specification.
-/

@[expose] public section

namespace Light.Sec4

open ThreeSumApsp ThreeSumApsp.Spec Finset

namespace IpAt

/-- The locals of ipAt. The first six are its arguments I, J, N, D, aX, aY; the answer replaces I.
Then come the index s of the summand, the sum, the address of row I of X, and the address of Y[0,
J]. -/
abbrev Row : ℕ := 0
@[inherit_doc Row] abbrev Col : ℕ := 1
@[inherit_doc Row] abbrev Size : ℕ := 2
@[inherit_doc Row] abbrev Dim : ℕ := 3
@[inherit_doc Row] abbrev MatX : ℕ := 4
@[inherit_doc Row] abbrev MatY : ℕ := 5
@[inherit_doc Row] abbrev Pos : ℕ := 6
@[inherit_doc Row] abbrev Sum : ℕ := 7
@[inherit_doc Row] abbrev RowAt : ℕ := 8
@[inherit_doc Row] abbrev ColAt : ℕ := 9

end IpAt

open IpAt in
/-- ipAt(I, J, N, D, aX, aY): the inner product of row I of X and column J of Y. -/
def ipAtBody : Stmt :=
  .set Pos (k 0) ;; .set Sum (k 0) ;;
  .set RowAt (v MatX +' v Row *' v Dim) ;; .set ColAt (v MatY +' v Col) ;;
  .while (v Pos <' v Dim)
    (.set Sum (v Sum +' M (v RowAt +' v Pos) *' M (v ColAt +' v Pos *' v Size)) ;;
      .set Pos (v Pos +' k 1)) ;;
  .set Row (v Sum)

section
variable {N D₀ : ℕ} (X : Matrix (Fin N) (Fin D₀) ℤ) (Y : Matrix (Fin D₀) (Fin N) ℤ) (I J : Fin N)

/-- The first s summands of the inner product. -/
def ipPart (s : ℕ) : ℤ := ∑ i ∈ range s, if h : i < D₀ then X I ⟨i, h⟩ * Y ⟨i, h⟩ J else 0

theorem ipPart_full : ipPart X Y I J D₀ = (X * Y) I J := by
  rw [Matrix.mul_apply, ipPart, Finset.sum_range]
  exact Finset.sum_congr rfl fun i _ => by simp

theorem ipPart_succ {s : ℕ} (hs : s < D₀) :
    ipPart X Y I J (s + 1) = ipPart X Y I J s + X I ⟨s, hs⟩ * Y ⟨s, hs⟩ J := by
  rw [ipPart, Finset.sum_range_succ, dif_pos hs]
  rfl

variable {X Y}

theorem abs_mul_entry_le {U : ℤ} (hX : ∀ i j, |X i j| ≤ U) (hY : ∀ i j, |Y i j| ≤ U) (s : Fin D₀) :
    |X I s * Y s J| ≤ U * U := by
  rw [abs_mul]
  exact mul_le_mul (hX _ _) (hY _ _) (abs_nonneg _) (le_trans (abs_nonneg _) (hX I s))

theorem abs_ipPart_le {U : ℤ} (hX : ∀ i j, |X i j| ≤ U) (hY : ∀ i j, |Y i j| ≤ U) :
    ∀ s ≤ D₀, |ipPart X Y I J s| ≤ s * (U * U)
  | 0, _ => by simp [ipPart]
  | s + 1, hs => by
    rw [ipPart_succ X Y I J hs]
    refine (abs_add_le _ _).trans ?_
    have := abs_ipPart_le hX hY s (by omega)
    have := abs_mul_entry_le I J hX hY ⟨s, hs⟩
    push_cast
    linarith

end

theorem ipAt_meets {lim : Limits} {P : Program} (hP : P[Proc.ipAt]? = some ipAtBody)
    (hstd : Std lim) : IpAtSpec lim P := by
  intro N D₀ aX aY X Y U μ I J hD hmX hmY hX hY sX sY hU
  refine fun d _ => ⟨ipAtBody, hP, ?_⟩
  have hw := hstd.space_le
  have h100 := hstd.const_le
  have hrow : (I : ℕ) * D₀ + D₀ ≤ N * D₀ := Nat.mul_add_le_mul I.isLt le_rfl
  have hcol : (J : ℕ) < N := J.isLt
  have hN : N ≤ D₀ * N := Nat.le_mul_of_pos_left _ hD
  -- every partial sum and every product fits in a word
  have hfits : ∀ s ≤ D₀, |ipPart X Y I J s| ≤ lim.word := fun s hs =>
    (abs_ipPart_le I J hX hY s hs).trans (le_trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hs)
        (le_trans (abs_nonneg _) (abs_mul_entry_le I J hX hY ⟨0, hD⟩))) hU)
  have hprod : ∀ s : Fin D₀, |X I s * Y s J| ≤ lim.word := fun s =>
    (abs_mul_entry_le I J hX hY s).trans (le_trans (le_mul_of_one_le_left
      (le_trans (abs_nonneg _) (abs_mul_entry_le I J hX hY s)) (by exact_mod_cast hD)) hU)
  unfold ipAtBody tIpAt
  -- s := 0 ; sum := 0 ; row := aX + I * D ; col := aY + J
  light_set 0
  light_set 0
  light_set (aX + (I : ℕ) * D₀ : ℕ)
  light_set (aY + (J : ℕ) : ℕ)
  -- while s < D: sum := sum + mem[row + s] * mem[col + s * N] ; s := s + 1
  refine Ends.next _ (Ends.whileBlock (fun s σ => σ = ⟨frame [(I : ℕ), (J : ℕ), N, D₀, aX, aY, s,
      ipPart X Y I J s, ((aX + (I : ℕ) * D₀ : ℕ) : ℤ), ((aY + (J : ℕ) : ℕ) : ℤ)], μ⟩) D₀
    (by simp [ipPart]) ?round ?done (hT := le_rfl))
  case round =>
    rintro s _ hs rfl
    have hcell : s * N + N ≤ D₀ * N := Nat.mul_add_le_mul hs le_rfl
    have hx : μ (aX + (I : ℕ) * D₀ + s) = X I ⟨s, hs⟩ := hmX I ⟨s, hs⟩
    have hy : μ (aY + (J : ℕ) + s * N) = Y ⟨s, hs⟩ J := by
      rw [← hmY ⟨s, hs⟩ J]
      congr 1
      change aY + (J : ℕ) + s * N = aY + s * N + (J : ℕ)
      omega
    have haddrX : ((aX : ℤ) + (I : ℕ) * D₀ + s).toNat = aX + (I : ℕ) * D₀ + s := by
      rw [← Int.toNat_natCast (aX + (I : ℕ) * D₀ + s)]; push_cast; rfl
    have haddrY : ((aY : ℤ) + (J : ℕ) + s * N).toNat = aY + (J : ℕ) + s * N := by
      rw [← Int.toNat_natCast (aY + (J : ℕ) + s * N)]; push_cast; rfl
    have hsum := abs_le.1 (hfits (s + 1) hs)
    have hxy := abs_le.1 (hprod ⟨s, hs⟩)
    rw [ipPart_succ X Y I J hs] at hsum ⊢
    generalize ipPart X Y I J s = S at hsum ⊢
    generalize X I ⟨s, hs⟩ = x at hx hsum hxy ⊢
    generalize Y ⟨s, hs⟩ J = y at hy hsum hxy ⊢
    exact ⟨by light_side, by simp; omega, by light_side [haddrX, haddrY, hx, hy],
      by simp [update_frame_setLocal, haddrX, haddrY, hx, hy]⟩
  case done =>
    rintro _ rfl
    -- return sum
    exact ⟨by light_side, by simp, Ends.setTo (ipPart X Y I J D₀) ⟨ipPart_full X Y I J, rfl⟩⟩

end Light.Sec4

end
end

section

/-!
# Padding X with zero columns

Proof of Corollary 26: "pad the inner dimension to 4^m < 4D with zero columns of X". Row by row: a
copy of the row and a fill with zeros. The invariant `PadX.Rows` says that the first i rows of the
padded matrix have been written; `PadX.Rows.succ` is what a round does to the memory, and
`padX_meets` the specification.
-/

@[expose] public section

namespace Light.Sec4

open ThreeSumApsp ThreeSumApsp.Spec

namespace PadX

/-- The local variables of padX: the arguments N, D, D', aX, aX', the row, and a result that is not
used. -/
abbrev Height : ℕ := 0
@[inherit_doc Height] abbrev Width : ℕ := 1
@[inherit_doc Height] abbrev Padded : ℕ := 2
@[inherit_doc Height] abbrev Source : ℕ := 3
@[inherit_doc Height] abbrev Dest : ℕ := 4
@[inherit_doc Height] abbrev Row : ℕ := 5
@[inherit_doc Height] abbrev Unused : ℕ := 6

end PadX

open PadX in
/-- padX(N, D, D', aX, aX'): for each row i, copy its D entries from aX + i D to aX' + i D', and
fill the D' - D cells behind them with zeros. -/
def padXBody : Stmt :=
  .for Row (v Height) (
    .call Proc.copy [v Source +' v Row *' v Width, v Dest +' v Row *' v Padded, v Width] Unused ;;
    .call Proc.fill [v Dest +' v Row *' v Padded +' v Width, v Padded -' v Width, k 0] Unused)

namespace PadX

variable {N D₀ D' aX aX' i : ℕ} {X : Matrix (Fin N) (Fin D₀) ℤ} {μ μ' μ₁ μ₂ : ℕ → ℤ}

/-- The memory before row i: the first i rows of the padded matrix stand at aX', and no cell outside
them has changed. -/
def Rows (μ : ℕ → ℤ) (aX' D' : ℕ) (X : Matrix (Fin N) (Fin D₀) ℤ) (i : ℕ) (μ' : ℕ → ℤ) : Prop :=
  (∀ (r : Fin N) (j : Fin D'), (r : ℕ) < i → μ' (aX' + r * D' + j) = padInnerCols D' X r j) ∧
    SameOutside μ μ' aX' (i * D')

/-- A round: row i of X has been copied, and zeros have been written behind it. -/
theorem Rows.succ (h : Rows μ aX' D' X i μ') (hX : MatAt μ aX X) (hsep : aX + N * D₀ ≤ aX')
    (hi : i < N) (hcopy : ∀ j < D₀, μ₁ (aX' + i * D' + j) = μ' (aX + i * D₀ + j))
    (hout₁ : SameOutside μ' μ₁ (aX' + i * D') D₀)
    (hfill : ∀ j < D' - D₀, μ₂ (aX' + i * D' + D₀ + j) = 0)
    (hout₂ : SameOutside μ₁ μ₂ (aX' + i * D' + D₀) (D' - D₀)) (hDD : D₀ ≤ D') :
    Rows μ aX' D' X (i + 1) μ₂ := by
  have hrow : i * D₀ + D₀ ≤ N * D₀ := Nat.mul_add_le_mul hi le_rfl
  refine ⟨fun r j hr => ?_, fun b hb => ?_⟩
  · rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hlt | heq
    · -- an earlier row lies below the cells that the round has written
      have := Nat.mul_add_lt_mul hlt j.isLt
      rw [hout₂ _ (.inl (by omega)), hout₁ _ (.inl (by omega))]
      exact h.1 r j hlt
    · by_cases hj : (j : ℕ) < D₀
      · -- an entry of X, which is as at the start
        rw [heq, hout₂ _ (.inl (by omega)), hcopy _ hj, h.2 _ (.inl (by omega)), padInnerCols,
          dif_pos hj, ← heq]
        exact hX r ⟨j, hj⟩
      · -- a zero
        have hcell : aX' + (r : ℕ) * D' + (j : ℕ) = aX' + i * D' + D₀ + ((j : ℕ) - D₀) := by
          rw [heq]; omega
        rw [hcell, hfill _ (by have := j.isLt; omega), padInnerCols, dif_neg hj]
  · rw [Nat.succ_mul] at hb
    rw [hout₂ b (by omega), hout₁ b (by omega), h.2 b (by omega)]

end PadX

open PadX in
theorem padX_meets {lim : Limits} {P : Program} (hP : P[Proc.padX]? = some padXBody)
    (hcopy : CopySpec lim P) (hfill : FillSpec lim P) (hstd : Std lim) : PadXSpec lim P := by
  intro N D₀ D' aX aX' X μ hDD hD1 hX hsep hsp
  refine fun d hd => ⟨padXBody, hP, ?_⟩
  have hw := hstd.space_le
  have h100 := hstd.const_le
  have hN : N ≤ N * D' := Nat.le_mul_of_pos_right _ hD1
  have hsub : (D' : ℤ) - D₀ = ((D' - D₀ : ℕ) : ℤ) := (Nat.cast_sub hDD).symm
  unfold padXBody tPadX
  -- for i < N
  refine Ends.for (fun i σ => ∃ (r : ℤ) (μ' : ℕ → ℤ),
      σ = ⟨frame [N, D₀, D', aX, aX', i, r], μ'⟩ ∧ Rows μ aX' D' X i μ') N (16 * D' + 60)
    ?start ?round ?done ?bound
  case start =>
    exact ⟨0, μ, by rw [update_frame_setLocal, ← frame_append_zeros _ 1]; rfl,
      fun r j hr => absurd hr (Nat.not_lt_zero _), fun _ _ => rfl⟩
  case bound =>
    rintro i _ - - ⟨r, μ', rfl, -⟩
    simp
  case done =>
    rintro _ - ⟨r, μ', rfl, hrows, hout⟩
    exact ⟨fun r j => hrows r j r.isLt, hout⟩
  case round =>
    rintro i _ hi - ⟨r, μ', rfl, hrows⟩
    -- row i of X and row i of the padded matrix lie within their arrays
    have hsrc : i * D₀ + D₀ ≤ N * D₀ := Nat.mul_add_le_mul hi le_rfl
    have hdst : i * D' + D' ≤ N * D' := Nat.mul_add_le_mul hi le_rfl
    -- copy(aX + i D, aX' + i D', D)
    refine Ends.callToThen (hcopy (aX + i * D₀) (aX' + i * D') D₀ μ' (by omega) (by omega)
      (by omega) (.inl (by omega)) _ (by omega)) ?_ (hT := by simp [tCopy]; omega)
    rintro - μ₁ ⟨hc, hout₁⟩
    -- fill(aX' + i D' + D, D' - D, 0)
    refine Ends.callTo (hfill (aX' + i * D' + D₀) (D' - D₀) 0 μ₁ (by omega) (by omega) _
      (by omega)) ?_ (by light_side [hsub]) (hT := by simp [tCopy, tFill]; omega)
    rintro r' μ₂ ⟨hf, hout₂⟩
    exact ⟨by simp, r', μ₂, by rw [update_frame_setLocal]; rfl,
      hrows.succ hX hsep hi hc hout₁ hf hout₂ hDD⟩

end Light.Sec4

end
end

section

/-!
# After the sort: the codes of a tile are a segment (pure)

Section 2.4.4: "locate the output strings, and sort the sets W_T".  The wanted positions are (I i, J
i) for i < w.  Routine wanted gives each of them the number of its tile and the code of its output
string; routine sortWanted gives a permutation π of the numbers 0, …, w - 1 that sorts them by tile
and, within a tile, by code, and the table START of the numbers of positions in earlier tiles.  This
file shows what the rest of the program uses: the codes of tile number z stand, in the order of π,
in the places START[z], …, START[z+1] - 1; they are the strictly increasing list Spec.codesOf W_T;
and the value that the pruned recursion finds at such a place is the wanted entry of X Y.  No
program occurs here.
-/

@[expose] public section

namespace Light.Sec2

open ThreeSumApsp ThreeSumApsp.Spec

/-! ## A list that is sorted by a key -/

namespace Sorted

/-- A list sorted by t is the entries with t < z followed by the others. -/
theorem eq_filter_append (t : ℕ → ℕ) (z : ℕ) : ∀ (l : List ℕ), (l.Pairwise fun a b => t a ≤ t b) →
    l = (l.filter fun a => t a < z) ++ l.filter fun a => ¬ t a < z
  | [], _ => rfl
  | a :: l, h => by
    obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp h
    by_cases ha : t a < z
    · rw [List.filter_cons_of_pos (by simpa using ha), List.filter_cons_of_neg (by simpa using ha),
        List.cons_append, ← eq_filter_append t z l htail]
    · have hall : ∀ b ∈ l, ¬ t b < z := fun b hb => by have := hhead b hb; omega
      rw [List.filter_cons_of_neg (by simpa using ha), List.filter_cons_of_pos (by simpa using ha),
        List.filter_eq_nil_iff.mpr (fun b hb => by simpa using hall b hb),
        List.filter_eq_self.mpr (fun b hb => by simpa using hall b hb), List.nil_append]

/-- In a list sorted by t, the entries with t = z are a segment. -/
theorem segment_eq_filter (t : ℕ → ℕ) (z : ℕ) (l : List ℕ) (h : l.Pairwise fun a b => t a ≤ t b) :
    (l.drop (l.filter fun a => t a < z).length).take
        ((l.filter fun a => t a < z + 1).length - (l.filter fun a => t a < z).length)
      = l.filter fun a => t a = z := by
  have hbelow := eq_filter_append t z l h
  have hsorted : (l.filter fun a => ¬ t a < z).Pairwise fun a b => t a ≤ t b :=
    h.sublist List.filter_sublist
  have hrest := eq_filter_append t (z + 1) _ hsorted
  have hequal : ((l.filter fun a => ¬ t a < z).filter fun a => t a < z + 1)
      = l.filter fun a => t a = z := by
    rw [List.filter_filter]
    refine List.filter_congr fun a _ => ?_
    rw [Bool.eq_iff_iff]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    omega
  rw [hequal] at hrest
  rw [List.length_filter_lt_succ, Nat.add_sub_cancel_left]
  have key : ∀ A E G : List ℕ, ((A ++ (E ++ G)).drop A.length).take E.length = E := by
    intro A E G
    rw [List.drop_left, List.take_left]
  have hl : l = (l.filter fun a => t a < z) ++ ((l.filter fun a => t a = z) ++
      (l.filter fun a => ¬ t a < z).filter fun a => ¬ t a < z + 1) := by
    rw [← hrest]
    exact hbelow
  have hmiddle := key (l.filter fun a => t a < z) (l.filter fun a => t a = z)
    ((l.filter fun a => ¬ t a < z).filter fun a => ¬ t a < z + 1)
  rw [← hl] at hmiddle
  exact hmiddle

end Sorted

/-! ## The setting -/

/-- The number of the tile of position number i. -/
def tileNo (p : Par) (I J : ℕ → ℕ) (i : ℕ) : ℕ := I i / (p.K0 * p.N0) * p.nB + J i / (p.K0 * p.N0)

/-- The code of the output string of position number i. -/
def codeNo (p : Par) (I J : ℕ → ℕ) (i : ℕ) : ℕ := outCodeOfPos p.L p.m (I i) (J i)

/-- START[z]: the number of positions in tiles with a number below z. -/
def startNo (p : Par) (w : ℕ) (I J : ℕ → ℕ) (z : ℕ) : ℕ :=
  ((List.range w).filter fun i => tileNo p I J i < z).length

/-- The codes in the places START[z], …, START[z+1] - 1 of the sorted order. -/
def tileCodes (p : Par) (w : ℕ) (I J : ℕ → ℕ) (π : List ℕ) (z : ℕ) : List ℕ :=
  ((π.drop (startNo p w I J z)).take (startNo p w I J (z + 1) - startNo p w I J z)).map
    (codeNo p I J)

/-- The set W of the wanted positions. -/
def wantedSet (N w : ℕ) (I J : ℕ → ℕ) : Finset (Fin N × Fin N) :=
  Finset.univ.filter fun q => ∃ i < w, I i = q.1 ∧ J i = q.2

/-- What is known after wanted and sortWanted: w different positions, and a permutation that sorts
them by tile and code. -/
structure SortedPre (p : Par) (w : ℕ) (I J : ℕ → ℕ) (π : List ℕ) : Prop where
  hmL : p.m ≤ p.L
  hI : ∀ i < w, I i < p.N
  hJ : ∀ i < w, J i < p.N
  inj : ∀ i < w, ∀ j < w, I i = I j → J i = J j → i = j
  perm : π.Perm (List.range w)
  sorted : (π.map fun i => tileNo p I J i * 10 ^ p.L + codeNo p I J i).Pairwise (· ≤ ·)

variable {p : Par} {w : ℕ} {I J : ℕ → ℕ} {π : List ℕ}

/-- The number of a tile is below nT. -/
theorem tileNo_lt_nT (hmL : p.m ≤ p.L) {i : ℕ} (hI : I i < p.N) (hJ : J i < p.N) :
    tileNo p I J i < p.nT :=
  Nat.mul_add_lt_mul (bandOf_lt_numBands hmL p.N _ hI) (bandOf_lt_numBands hmL p.N _ hJ)

/-- A code is below 10^L. -/
theorem codeNo_lt_pow (hmL : p.m ≤ p.L) (i : ℕ) : codeNo p I J i < 10 ^ p.L := by
  rw [codeNo, ← codeO_outStrOfPos hmL]
  exact codeO_lt _

/-- No position lies in a tile with a number below 0. -/
theorem startNo_zero (p : Par) (w : ℕ) (I J : ℕ → ℕ) : startNo p w I J 0 = 0 := by
  simp [startNo]

/-- START[z + 1] counts the positions of tile z as well. -/
theorem startNo_succ (p : Par) (w : ℕ) (I J : ℕ → ℕ) (z : ℕ) :
    startNo p w I J (z + 1)
      = startNo p w I J z + ((List.range w).filter fun i => tileNo p I J i = z).length :=
  List.length_filter_lt_succ _ z _

/-- The table START increases. -/
theorem startNo_mono (p : Par) (w : ℕ) (I J : ℕ → ℕ) (z : ℕ) :
    startNo p w I J z ≤ startNo p w I J (z + 1) := by
  rw [startNo_succ]
  omega

namespace SortedPre

/-! ## Tiles and codes -/

/-- The number of a band is below nB. -/
theorem band_lt (h : SortedPre p w I J π) {x : ℕ} (hx : x < p.N) : x / (p.K0 * p.N0) < p.nB :=
  bandOf_lt_numBands h.hmL p.N x hx

/-- The number of a tile is below nT. -/
theorem tileNo_lt (h : SortedPre p w I J π) {i : ℕ} (hi : i < w) : tileNo p I J i < p.nT :=
  tileNo_lt_nT h.hmL (h.hI i hi) (h.hJ i hi)

/-- The code of a position is the code of its output string. -/
theorem decodeO_codeNo (h : SortedPre p w I J π) (i : ℕ) :
    decodeO p.L (codeNo p I J i) = outStrOfPos (stdLayout h.hmL) (I i) (J i) := by
  rw [codeNo, ← codeO_outStrOfPos h.hmL, decodeO_codeO]

/-- A code is below 10^L. -/
theorem codeNo_lt (h : SortedPre p w I J π) (i : ℕ) : codeNo p I J i < 10 ^ p.L :=
  codeNo_lt_pow h.hmL i

/-- Two positions of the same tile with the same code have the same number. -/
theorem index_eq (h : SortedPre p w I J π) {i j : ℕ} (hi : i < w) (hj : j < w)
    (ht : tileNo p I J i = tileNo p I J j)
    (hc : codeNo p I J i = codeNo p I J j) : i = j := by
  obtain ⟨hbandI, hbandJ⟩ :=
    Nat.mul_add_inj_of_lt (h.band_lt (h.hJ i hi)) (h.band_lt (h.hJ j hj)) ht
  have hstring : outStrOfPos (stdLayout h.hmL) (I i) (J i)
      = outStrOfPos (stdLayout h.hmL) (I j) (J j) := by
    rw [← h.decodeO_codeNo, ← h.decodeO_codeNo, hc]
  obtain ⟨hrow, hcol⟩ := outStrOfPos_injective (stdLayout h.hmL) _ _ _ _ hbandI hbandJ hstring
  exact h.inj i hi j hj hrow hcol

/-- π lists the numbers below w. -/
theorem mem_iff (h : SortedPre p w I J π) {i : ℕ} : i ∈ π ↔ i < w := by
  rw [h.perm.mem_iff, List.mem_range]

/-- π has w entries. -/
theorem length_eq (h : SortedPre p w I J π) : π.length = w := by
  rw [h.perm.length_eq, List.length_range]

/-- No number occurs twice in π. -/
theorem nodup (h : SortedPre p w I J π) : π.Nodup := h.perm.symm.nodup List.nodup_range

/-- π is sorted by tile. -/
theorem sorted_tile (h : SortedPre p w I J π) :
    π.Pairwise fun a b => tileNo p I J a ≤ tileNo p I J b := by
  refine (List.pairwise_map.mp h.sorted).imp fun {a b} hab => ?_
  by_contra hlt
  have htiles : (tileNo p I J b + 1) * 10 ^ p.L ≤ tileNo p I J a * 10 ^ p.L :=
    Nat.mul_le_mul_right _ (by omega)
  rw [Nat.succ_mul] at htiles
  have hcode := h.codeNo_lt b
  omega

/-- START[z] is also the number of entries of π in tiles with a number below z. -/
theorem length_filter_lt (h : SortedPre p w I J π) (z : ℕ) :
    (π.filter fun i => tileNo p I J i < z).length = startNo p w I J z :=
  (h.perm.filter _).length_eq

/-- The numbers of the positions of tile z, in the sorted order, are a segment of π. -/
theorem segment (h : SortedPre p w I J π) (z : ℕ) :
    (π.drop (startNo p w I J z)).take (startNo p w I J (z + 1) - startNo p w I J z)
      = π.filter fun i => tileNo p I J i = z := by
  rw [← h.length_filter_lt, ← h.length_filter_lt]
  exact Sorted.segment_eq_filter _ z π h.sorted_tile

/-- The codes of tile z are the codes of the entries of π in tile z. -/
theorem tileCodes_eq (h : SortedPre p w I J π) (z : ℕ) :
    tileCodes p w I J π z = (π.filter fun i => tileNo p I J i = z).map (codeNo p I J) := by
  rw [tileCodes, h.segment]

/-- The codes of tile z are the codes of the positions in tile z. -/
theorem mem_tileCodes (h : SortedPre p w I J π) {z c : ℕ} :
    c ∈ tileCodes p w I J π z ↔ ∃ i < w, tileNo p I J i = z ∧ codeNo p I J i = c := by
  simp only [h.tileCodes_eq, List.mem_map, List.mem_filter, h.mem_iff, decide_eq_true_eq]
  exact ⟨fun ⟨i, ⟨hi, ht⟩, hc⟩ => ⟨i, hi, ht, hc⟩, fun ⟨i, hi, ht, hc⟩ => ⟨i, ⟨hi, ht⟩, hc⟩⟩

/-! ## The table START -/

/-- All w positions lie in tiles with a number below nT. -/
theorem startNo_last (h : SortedPre p w I J π) : startNo p w I J p.nT = w := by
  rw [startNo, List.filter_eq_self.mpr, List.length_range]
  intro i hi
  simpa using h.tileNo_lt (List.mem_range.mp hi)

/-! ## The codes of a tile -/

/-- Tile z has START[z + 1] - START[z] codes. -/
theorem length_tileCodes (h : SortedPre p w I J π) (z : ℕ) :
    (tileCodes p w I J π z).length = startNo p w I J (z + 1) - startNo p w I J z := by
  rw [h.tileCodes_eq, List.length_map, startNo_succ, Nat.add_sub_cancel_left]
  exact (h.perm.filter _).length_eq

/-- The codes of a tile are below 10^L. -/
theorem tileCodes_lt (h : SortedPre p w I J π) (z : ℕ) :
    ∀ x ∈ tileCodes p w I J π z, x < 10 ^ p.L := by
  intro x hx
  obtain ⟨i, -, -, rfl⟩ := h.mem_tileCodes.mp hx
  exact h.codeNo_lt i

/-- The codes of a tile are strictly increasing. -/
theorem tileCodes_sorted (h : SortedPre p w I J π) (z : ℕ) :
    (tileCodes p w I J π z).Pairwise (· < ·) := by
  rw [h.tileCodes_eq, List.pairwise_map]
  have hpairs : (π.filter fun i => tileNo p I J i = z).Pairwise fun a b =>
      tileNo p I J a * 10 ^ p.L + codeNo p I J a ≤ tileNo p I J b * 10 ^ p.L + codeNo p I J b
        ∧ a ≠ b :=
    ((List.pairwise_map.mp h.sorted).and h.nodup).sublist List.filter_sublist
  refine hpairs.imp_of_mem fun {a b} ha hb hab => ?_
  obtain ⟨haπ, haz⟩ := List.mem_filter.mp ha
  obtain ⟨hbπ, hbz⟩ := List.mem_filter.mp hb
  have htileA : tileNo p I J a = z := by simpa using haz
  have htileB : tileNo p I J b = z := by simpa using hbz
  obtain ⟨hle, hne⟩ := hab
  rw [htileA, htileB] at hle
  have hne' : codeNo p I J a ≠ codeNo p I J b := fun hc =>
    hne (h.index_eq (h.mem_iff.mp haπ) (h.mem_iff.mp hbπ) (htileA.trans htileB.symm) hc)
  omega

/-- The codes of the tile (β, β') are the increasing list of the codes of the set W_T. -/
theorem tileCodes_eq_codesOf (h : SortedPre p w I J π) {β β' : ℕ} (hβ' : β' < p.nB) :
    tileCodes p w I J π (β * p.nB + β')
      = codesOf (wantedStrings (stdLayout h.hmL) (wantedSet p.N w I J) β β') := by
  refine (h.tileCodes_sorted _).eq_of_mem_iff (pairwise_codesOf _) fun c => ?_
  rw [h.mem_tileCodes, mem_codesOf]
  simp only [wantedStrings, Finset.mem_image, Finset.mem_filter, wantedSet, Finset.mem_univ,
    true_and]
  constructor
  · rintro ⟨i, hi, ht, rfl⟩
    obtain ⟨hbandI, hbandJ⟩ := Nat.mul_add_inj_of_lt (h.band_lt (h.hJ i hi)) hβ' ht
    refine ⟨_, ⟨(⟨I i, h.hI i hi⟩, ⟨J i, h.hJ i hi⟩), ⟨⟨i, hi, rfl, rfl⟩, hbandI, hbandJ⟩, rfl⟩, ?_⟩
    exact codeO_outStrOfPos h.hmL (I i) (J i)
  · rintro ⟨s, ⟨⟨I', J'⟩, ⟨⟨i, hi, hrow, hcol⟩, hbandI, hbandJ⟩, rfl⟩, rfl⟩
    simp only at hrow hcol hbandI hbandJ
    refine ⟨i, hi, ?_, ?_⟩
    · rw [tileNo, hrow, hcol]
      change bandOf p.L p.m I' * p.nB + bandOf p.L p.m J' = _
      rw [hbandI, hbandJ]
    · rw [codeNo, hrow, hcol]
      exact (codeO_outStrOfPos h.hmL I' J').symm

/-- The place START[z] + k of the sorted order holds the position whose code is the k-th code of
tile z. -/
theorem getElem_tileCodes (h : SortedPre p w I J π) (z : ℕ) {k : ℕ}
    (hk : k < (tileCodes p w I J π z).length) :
    ∃ hlt : startNo p w I J z + k < π.length,
      (tileCodes p w I J π z)[k] = codeNo p I J π[startNo p w I J z + k] ∧
        tileNo p I J π[startNo p w I J z + k] = z := by
  have hk' : k < ((π.drop (startNo p w I J z)).take
      (startNo p w I J (z + 1) - startNo p w I J z)).length := by
    simpa [tileCodes] using hk
  have hlt : startNo p w I J z + k < π.length := by
    rw [List.length_take, List.length_drop] at hk'
    omega
  have hentry : ((π.drop (startNo p w I J z)).take (startNo p w I J (z + 1) - startNo p w I J z))[k]
      = π[startNo p w I J z + k] := by
    rw [List.getElem_take, List.getElem_drop]
  refine ⟨hlt, ?_, ?_⟩
  · simp only [tileCodes, List.getElem_map, hentry]
  · have hmem : π[startNo p w I J z + k] ∈ π.filter fun i => tileNo p I J i = z := by
      rw [← h.segment, ← hentry]
      exact List.getElem_mem _
    simpa using (List.mem_filter.mp hmem).2

/-! ## The value -/

/-- The value that the pruned recursion on the tile (β, β') finds at the k-th code of the tile is
the entry of X Y at the position whose number stands at the place START[z] + k of the sorted order,
where z = β nB + β' is the number of the tile (β, β'). -/
theorem tile_value (h : SortedPre p w I J π) (X : Matrix (Fin p.N) (Fin (D p.m)) ℤ)
    (Y : Matrix (Fin (D p.m)) (Fin p.N) ℤ) {β β' : ℕ} (hβ' : β' < p.nB) {k i : ℕ}
    (hk : k < (tileCodes p w I J π (β * p.nB + β')).length)
    (hi : π[startNo p w I J (β * p.nB + β') + k]? = some i) (hiw : i < w) :
    (prunedList (arrT (encodingL (bandArrayL (stdLayout h.hmL) X β)))
        (arrT (encodingR (bandArrayR (stdLayout h.hmL) Y β'))) p.L 0
        (tileCodes p w I J π (β * p.nB + β'))).getD k 0
      = (X * Y) ⟨I i, h.hI i hiw⟩ ⟨J i, h.hJ i hiw⟩ := by
  obtain ⟨hlt, hcode, htile⟩ := h.getElem_tileCodes _ hk
  rw [List.getElem?_eq_getElem hlt, Option.some.injEq] at hi
  rw [hi] at hcode htile
  obtain ⟨hbandI, hbandJ⟩ := Nat.mul_add_inj_of_lt (h.band_lt (h.hJ i hiw)) hβ' htile
  have hW : ((⟨I i, h.hI i hiw⟩, ⟨J i, h.hJ i hiw⟩) : Fin p.N × Fin p.N) ∈ wantedSet p.N w I J := by
    simp only [wantedSet, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨i, hiw, rfl, rfl⟩
  have hvalue := Theorem5.correctness (stdLayout h.hmL) X Y (wantedSet p.N w I J) ⟨I i, h.hI i hiw⟩
    ⟨J i, h.hJ i hiw⟩ hW
  have hbandI' : bandOf p.L p.m (I i) = β := hbandI
  have hbandJ' : bandOf p.L p.m (J i) = β' := hbandJ
  simp only [hbandI', hbandJ'] at hvalue
  have hk' : k < (codesOf (wantedStrings (stdLayout h.hmL) (wantedSet p.N w I J) β β')).length := by
    rw [← h.tileCodes_eq_codesOf hβ']
    exact hk
  have hcode' : (codesOf (wantedStrings (stdLayout h.hmL) (wantedSet p.N w I J) β β'))[k]
      = codeNo p I J i := by
    rw [← hcode]
    congr 1
    exact (h.tileCodes_eq_codesOf hβ').symm
  rw [h.tileCodes_eq_codesOf hβ', prunedList_root, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_eq_getElem hk', Option.map_some, Option.getD_some, hcode', h.decodeO_codeNo]
  exact hvalue

/-- The pruned recursion on a tile returns one value for each code. -/
theorem length_prunedList (h : SortedPre p w I J π) (EA EB : Leaf p.L → ℤ) {β β' : ℕ}
    (hβ' : β' < p.nB) :
    (prunedList (arrT EA) (arrT EB) p.L 0 (tileCodes p w I J π (β * p.nB + β'))).length
      = (tileCodes p w I J π (β * p.nB + β')).length := by
  rw [h.tileCodes_eq_codesOf hβ', prunedList_root, List.length_map]

/-- Every place of the sorted order lies in the segment of one tile. -/
theorem exists_place (h : SortedPre p w I J π) {i : ℕ} (hi : i < w) :
    ∃ β < p.nB, ∃ β' < p.nB, ∃ k < (tileCodes p w I J π (β * p.nB + β')).length,
      i = startNo p w I J (β * p.nB + β') + k := by
  -- START increases from 0 to w, so i lies between two consecutive entries.
  have key : ∀ n, i < startNo p w I J n →
      ∃ z < n, startNo p w I J z ≤ i ∧ i < startNo p w I J (z + 1) := by
    intro n
    induction n with
    | zero =>
      intro hzero
      rw [startNo_zero] at hzero
      omega
    | succ n ih =>
      intro hlt
      by_cases hearlier : i < startNo p w I J n
      · obtain ⟨z, hz, hz'⟩ := ih hearlier
        exact ⟨z, by omega, hz'⟩
      · exact ⟨n, by omega, by omega, hlt⟩
  obtain ⟨z, hz, hfrom, hto⟩ := key p.nT (by rw [h.startNo_last]; exact hi)
  have hz' : z < p.nB * p.nB := hz
  have hnB : 0 < p.nB := by
    rcases Nat.eq_zero_or_pos p.nB with hzero | hzero
    · rw [hzero] at hz'
      omega
    · exact hzero
  have hdec : z / p.nB * p.nB + z % p.nB = z := Nat.div_add_mod' z p.nB
  refine ⟨z / p.nB, Nat.div_lt_of_lt_mul hz', z % p.nB, Nat.mod_lt _ hnB, i - startNo p w I J z, ?_,
    ?_⟩
  · rw [hdec, h.length_tileCodes]
    omega
  · rw [hdec]
    omega

end SortedPre

end Light.Sec2

end
end

section

/-!
# Theorem 5 as a program: the report

Section 2.4.4: "and report, for each (I, J) ∈ W, the value at its output string."

The pruned recursions leave the values in the sorted order of the wanted positions.  report puts
them back in the order in which the positions were given: OUT[PERM[i]] := SV[i].  It is the
counterpart of gather, which reads through the permutation.  `report_entry` is one loop with the
invariant `ReportInv`; the places PERM[i] are different, so no value is overwritten
(`ReportInv.write`).
-/

@[expose] public section

namespace Light.Sec2

open ThreeSumApsp

/-- report(w, perm, sv, out): OUT[PERM[i]] := SV[i] for all i < w.  π is the list in PERM, a list of
w different indices below w; the output lies below PERM and SV. -/
def ReportSpec (lim : Limits) (P : Program) (c : ℕ) : Prop :=
  ∀ (w perm sv out : ℕ) (π : List ℕ) (vals : List ℤ) (μ : ℕ → ℤ),
    SegN μ perm π → Seg μ sv vals → π.length = w → vals.length = w → π.Nodup →
    (∀ i ∈ π, i < w) → out + w ≤ perm → out + w ≤ sv → perm + w ≤ lim.space →
    sv + w ≤ lim.space →
    ∀ d, d ≤ lim.depth → Meets lim P pReport d [w, perm, sv, out] μ (c * (w + 1)) fun _ μ' =>
      (∀ i < w, μ' (out + π.getD i 0) = vals.getD i 0) ∧ SameOutside μ μ' out w

namespace ReportLocal

/-- The number w of wanted positions. -/
abbrev LEN : ℕ := 0
/-- The permutation, sorted order to given order. -/
abbrev PERM : ℕ := 1
/-- The values, in sorted order. -/
abbrev VALS : ℕ := 2
/-- The output. -/
abbrev OUT : ℕ := 3
/-- The place i in the sorted order. -/
abbrev POS : ℕ := 4

end ReportLocal

open ReportLocal in
/-- report(w, perm, sv, out): OUT[PERM[i]] := VALS[i] for i < w, where VALS is the array at sv. -/
def reportBody : Stmt :=
  .for POS (v LEN) (.store (v OUT +' M (v PERM +' v POS)) (M (v VALS +' v POS)))

variable {lim : Limits} {P : Program} {c i : ℕ} {μ μ' : ℕ → ℤ}

/-! ## The report -/

/-- The first i values have been put in their places, and only the output has changed. -/
structure ReportInv (w out : ℕ) (π : List ℕ) (vals : List ℤ) (μ : ℕ → ℤ) (i : ℕ) (μ' : ℕ → ℤ) :
    Prop where
  done : ∀ j < i, μ' (out + π.getD j 0) = vals.getD j 0
  rest : SameOutside μ μ' out w

/-- One more value is put in its place; the places are different, so no earlier value is lost. -/
theorem ReportInv.write {w out : ℕ} {π : List ℕ} {vals : List ℤ}
    (inv : ReportInv w out π vals μ i μ') (hlen : π.length = w) (hnodup : π.Nodup)
    (hlt : ∀ x ∈ π, x < w) (hi : i < w) :
    ReportInv w out π vals μ (i + 1)
      (Function.update μ' (out + π.getD i 0) (vals.getD i 0)) := by
  have hplace : π.getD i 0 < w := by
    rw [List.getD_eq_getElem _ _ (by omega)]
    exact hlt _ (List.getElem_mem _)
  refine ⟨fun j hj => ?_, inv.rest.update ⟨by omega, by omega⟩ _⟩
  rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hlt' | rfl
  · have hne : π.getD j 0 ≠ π.getD i 0 := by
      rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]
      exact fun h => by have := (List.Nodup.getElem_inj_iff hnodup).1 h; omega
    rw [Function.update_of_ne (by omega)]
    exact inv.done j hlt'
  · exact Function.update_self _ _ _

/-- **report** does what `ReportSpec` says: OUT[π[i]] = SV[i] for i < w, and no cell outside the
output has changed, in at most 20 (w + 1) steps. -/
theorem report_entry (std : Std lim) (hP : P[pReport]? = some reportBody) (hc : 20 ≤ c) :
    ReportSpec lim P c := by
  intro w perm sv out π vals μ hπ hvals hlenπ hlenv hnodup hlt hperm hsv hpermle hsvle d _
  have hw := std.space_le
  have h100 := std.const_le
  refine .mono_const (.of_body hP ?_) hc
  -- for i < w
  refine Ends.forFrame (ReportInv w out π vals μ) w ?start ?round ?done
  case start => exact ⟨fun _ h => absurd h (by omega), .refl⟩
  case round =>
    intro i μ' hi inv
    have hplace : π.getD i 0 < w := by
      rw [List.getD_eq_getElem _ _ (by omega)]
      exact hlt _ (List.getElem_mem _)
    have hreadP : μ' (perm + i) = (π.getD i 0 : ℕ) := by
      rw [inv.rest _ (by omega), hπ i (by simpa [hlenπ] using hi), List.getElem_map,
        List.getD_eq_getElem _ _ (by omega)]
    have hreadV : μ' (sv + i) = vals.getD i 0 := by
      rw [inv.rest _ (by omega), hvals.getD (by omega) 0]
    simp only [List.getD_eq_getElem?_getD] at hplace hreadP
    -- mem[out + mem[perm + i]] := mem[sv + i]
    light_store (out + π.getD i 0) (vals.getD i 0) using hreadP, hreadV
    exact ⟨rfl, inv.write hlenπ hnodup hlt hi⟩
  case done => exact fun μ' inv => ⟨inv.done, inv.rest⟩

end Light.Sec2

end
end

section

/-!
# Theorem 5 in the light language: the limits

Section 2.4.4, "Word size": all numbers that the algorithm forms have polynomially many values, so
they fit in a word; the same holds for the addresses.  This file has no program in it.  For L = 19m,
D = 4^m with m ≥ 1, N ≥ D^18 and w wanted positions with w · 2^m ≤ N² it shows:

* the input, the output and the work area together have at most N^4 cells (`cells_le_pow_four`);
* the powers b^{L+1} with b ≤ 10 are at most N³, and the square of the number of bands is at most
  N^4 (`pow_succ_le_cube`, `numBands_succ_sq_le`).
-/

@[expose] public section

namespace Light.Sec2

open ThreeSumApsp

/-- The parameters of Theorem 5: L = 19m. -/
def thm5Par (m N : ℕ) : Par := ⟨19 * m, m, N⟩

section facts

variable {m N : ℕ}

/-- N ≥ 4^18. -/
theorem four_pow_eighteen_le (hm : 1 ≤ m) (hN : D m ^ 18 ≤ N) : 4 ^ 18 ≤ N :=
  (Nat.pow_le_pow_left (show 4 ≤ D m from by
    unfold D
    calc 4 = 4 ^ 1 := rfl
      _ ≤ 4 ^ m := Nat.pow_le_pow_right (by norm_num) hm) 18).trans hN

/-- N ≥ 1. -/
theorem one_le_of_D_pow_le (hN : D m ^ 18 ≤ N) : 1 ≤ N :=
  (Nat.one_le_pow _ _ (Nat.pow_pos (by norm_num))).trans hN

/-- L + 2 ≤ N. -/
theorem levels_add_two_le (hm : 1 ≤ m) (hN : D m ^ 18 ≤ N) : 19 * m + 2 ≤ N := by
  have h1 : 19 * m + 1 < 2 ^ (19 * m + 1) := Nat.lt_two_pow_self
  have h2 : 2 ^ (19 * m + 1) ≤ 2 ^ (36 * m) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h3 : 2 ^ (36 * m) = D m ^ 18 := by
    unfold D
    rw [show (4 : ℕ) = 2 ^ 2 from rfl, ← pow_mul, ← pow_mul]
    congr 1
    ring
  omega

/-- D ≤ N. -/
theorem D_le_of_D_pow_le (hN : D m ^ 18 ≤ N) : D m ≤ N :=
  (Nat.le_self_pow (by norm_num) _).trans hN

/-- 10^L ≤ N². -/
theorem ten_pow_levels_le_sq (hN : D m ^ 18 ≤ N) : 10 ^ (19 * m) ≤ N ^ 2 :=
  ten_pow_le_sq m N hN

/-- 7^L ≤ N². -/
theorem seven_pow_levels_le_sq (hN : D m ^ 18 ≤ N) : 7 ^ (19 * m) ≤ N ^ 2 :=
  (Nat.pow_le_pow_left (by norm_num) _).trans (ten_pow_levels_le_sq hN)

/-- K ≤ N. -/
theorem K_levels_le (hN : D m ^ 18 ≤ N) : K (19 * m) m ≤ N := K_le_of_D_pow_le m N hN

/-- K₀² ≤ N. -/
theorem K0_sq_levels_le (hN : D m ^ 18 ≤ N) : K0 (19 * m) m * K0 (19 * m) m ≤ N :=
  (Nat.sqrt_le _).trans (K_levels_le hN)

/-- D^{-1/18} ≤ 1. -/
theorem D_rpow_neg_le_one (m : ℕ) : (D m : ℝ) ^ (-(1 / 18 : ℝ)) ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast Nat.one_le_pow _ _ (by norm_num))
    (by norm_num)

/-- The encodings of all the row bands have at most 2 N² cells. -/
theorem numBands_mul_ten_pow_le (hN : D m ^ 18 ≤ N) : numBands (19 * m) m N * 10 ^ (19 * m) ≤ 2 * N
    ^ 2 := by
  have h := encodings_total_le m N hN
  have h2 : 4 * (D m : ℝ) ^ (-(1 / 18 : ℝ)) * (N : ℝ) ^ 2 ≤ 4 * (N : ℝ) ^ 2 := by
    have := mul_le_mul_of_nonneg_right (D_rpow_neg_le_one m)
      (show (0 : ℝ) ≤ 4 * (N : ℝ) ^ 2 by positivity)
    linarith
  have h3 : ((2 * numBands (19 * m) m N * 10 ^ (19 * m) : ℕ) : ℝ) ≤ ((4 * N ^ 2 : ℕ) : ℝ) := by
    push_cast at h ⊢
    linarith
  have h4 : 2 * numBands (19 * m) m N * 10 ^ (19 * m) ≤ 4 * N ^ 2 := by exact_mod_cast h3
  rw [Nat.mul_assoc] at h4
  omega

/-- There are at most 16 N² tiles. -/
theorem numBands_sq_le (hN : D m ^ 18 ≤ N) :
    numBands (19 * m) m N * numBands (19 * m) m N ≤ 16 * N ^ 2 := by
  have h := card_tiles_mul_N0_le (show m ≤ 19 * m by omega) N
  have hc : (tiles (19 * m) m N).card = numBands (19 * m) m N * numBands (19 * m) m N := by
    simp [tiles]
  have hp := padN_le_two_mul_of_D_pow_le m N hN
  have hp2 : padN (19 * m) m N ^ 2 ≤ (2 * N) ^ 2 := Nat.pow_le_pow_left hp 2
  have h0 : (tiles (19 * m) m N).card ≤ (tiles (19 * m) m N).card * N0 (19 * m) m :=
    Nat.le_mul_of_pos_right _ (N0_pos _ _)
  rw [hc] at h0 h
  have e : (2 * N) ^ 2 = 4 * N ^ 2 := by ring
  omega

/-- There are at most 2N bands. -/
theorem numBands_le_two_mul (hN : D m ^ 18 ≤ N) : numBands (19 * m) m N ≤ 2 * N := by
  have hp := padN_le_two_mul_of_D_pow_le m N hN
  have hb : 0 < bandSize (19 * m) m := Nat.mul_pos (K0_pos (by omega)) (N0_pos _ _)
  exact (Nat.le_mul_of_pos_right _ hb).trans hp

/-- w ≤ N². -/
theorem le_sq_of_mul_two_pow_le {w : ℕ} (hw : w * 2 ^ m ≤ N ^ 2) : w ≤ N ^ 2 :=
  (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by norm_num))).trans hw

end facts

/-! ## The number of cells -/

/-- The work area, written out. -/
theorem cells5_eq (p : Par) (w : ℕ) :
    p.cells5 w = 32 + 4 * (p.L + 1) + (p.L + 2) + 140 + p.KK * p.L + 2 * p.N + p.N * p.Lo
      + p.D * p.m + 2 * (p.nB * p.T) + 2 * p.S7 + (6 * w + w * p.L + 2 * p.nT + 12)
      + p.L * (3 * w + 11) := by
  simp only [Par.cells5, Par.end5, Par.aSTK, Par.aSV, Par.aSC, Par.aSTART, Par.aCNT, Par.aPERM2,
    Par.aPERM, Par.aDGT, Par.aCODE, Par.aTID, Par.sharedEnd, Par.aZS, Par.aARR, Par.aENCB,
    Par.aENCA, Par.aDIG4, Par.aDIG3, Par.aBLOCK, Par.aBAND, Par.aMASK, Par.aPSI, Par.aPHI, Par.aPAS,
    Par.aP10, Par.aP7, Par.aP4, Par.aP3]
  ring

/-- The work area starts at the free pointer. -/
theorem end5_eq (p : Par) (fr w : ℕ) : p.end5 fr w = fr + p.cells5 w := by
  simp only [Par.cells5, Par.end5, Par.aSTK, Par.aSV, Par.aSC, Par.aSTART, Par.aCNT, Par.aPERM2,
    Par.aPERM, Par.aDGT, Par.aCODE, Par.aTID, Par.sharedEnd, Par.aZS, Par.aARR, Par.aENCB,
    Par.aENCA, Par.aDIG4, Par.aDIG3, Par.aBLOCK, Par.aBAND, Par.aMASK, Par.aPSI, Par.aPHI, Par.aPAS,
    Par.aP10, Par.aP7, Par.aP4, Par.aP3]
  ring

/-- **The space**: the input (3 + 2 N D + 2 w cells), the output (w cells) and the work area have at
most N^4 cells together. -/
theorem cells_le_pow_four {m N w : ℕ} (hm : 1 ≤ m) (hN : D m ^ 18 ≤ N) (hw : w * 2 ^ m ≤ N ^ 2) :
    3 + 2 * (N * D m) + 3 * w + (thm5Par m N).cells5 w ≤ N ^ 4 := by
  have h300 : 300 ≤ N := le_trans (by norm_num) (four_pow_eighteen_le hm hN)
  have hL := levels_add_two_le hm hN
  have hsq : 300 * N ≤ N * N := Nat.mul_le_mul_right N h300
  have hcube : 300 * (N * N) ≤ N * (N * N) := Nat.mul_le_mul_right (N * N) h300
  have hfourth : 300 * (N * (N * N)) ≤ N ^ 4 := by
    have e : N ^ 4 = N * (N * (N * N)) := by ring
    rw [e]
    exact Nat.mul_le_mul_right _ h300
  have hsqN : N ^ 2 = N * N := sq N
  have hinput : N * D m ≤ N * N := Nat.mul_le_mul_left N (D_le_of_D_pow_le hN)
  have hmask : K0 (19 * m) m * K0 (19 * m) m * (19 * m) ≤ N * N :=
    Nat.mul_le_mul (K0_sq_levels_le hN) (by omega)
  have hdig3 : N * (19 * m - m) ≤ N * N := Nat.mul_le_mul_left N (by omega)
  have hdig4 : D m * m ≤ N * N := Nat.mul_le_mul (D_le_of_D_pow_le hN) (by omega)
  have henc := numBands_mul_ten_pow_le hN
  have harr := seven_pow_levels_le_sq hN
  have htiles := numBands_sq_le hN
  have hwanted := le_sq_of_mul_two_pow_le hw
  have hdigits : w * (19 * m) ≤ N * (N * N) := by
    calc w * (19 * m) ≤ N * N * N := Nat.mul_le_mul (by omega) (by omega)
      _ = N * (N * N) := by ring
  have hstack : 19 * m * (3 * w + 11) ≤ 3 * (N * (N * N)) + 11 * N := by
    calc 19 * m * (3 * w + 11) ≤ N * (3 * (N * N) + 11) := Nat.mul_le_mul (by omega) (by omega)
      _ = 3 * (N * (N * N)) + 11 * N := by ring
  -- Each area has at most a few N³ cells, and 300 N³ ≤ N⁴.
  rw [cells5_eq]
  simp only [thm5Par, Par.KK, Par.K0, Par.Lo, Par.D, Par.nB, Par.T, Par.S7, Par.nT]
  omega

/-! ## The word -/

section word

variable {m N : ℕ}

/-- The powers of N increase. -/
theorem pow_le_pow_of_D_pow_le (hN : D m ^ 18 ≤ N) {a b : ℕ} (hab : a ≤ b) : N ^ a ≤ N ^ b :=
  Nat.pow_le_pow_right (one_le_of_D_pow_le hN) hab

/-- 10^{L+1} ≤ N³. -/
theorem ten_pow_succ_le_cube (hm : 1 ≤ m) (hN : D m ^ 18 ≤ N) : 10 ^ (19 * m + 1) ≤ N ^ 3 := by
  have h10 : 10 ≤ N := le_trans (by norm_num) (four_pow_eighteen_le hm hN)
  calc 10 ^ (19 * m + 1) = 10 ^ (19 * m) * 10 := pow_succ _ _
    _ ≤ N ^ 2 * N := Nat.mul_le_mul (ten_pow_levels_le_sq hN) h10
    _ = N ^ 3 := by ring

/-- b^{L+1} ≤ N³ for every base b ≤ 10. -/
theorem pow_succ_le_cube (hm : 1 ≤ m) (hN : D m ^ 18 ≤ N) {b : ℕ} (hb : b ≤ 10) :
    b ^ (19 * m + 1) ≤ N ^ 3 :=
  (Nat.pow_le_pow_left hb _).trans (ten_pow_succ_le_cube hm hN)

/-- (nB + 1)² ≤ N^4. -/
theorem numBands_succ_sq_le (hm : 1 ≤ m) (hN : D m ^ 18 ≤ N) :
    (numBands (19 * m) m N + 1) * (numBands (19 * m) m N + 1) ≤ N ^ 4 := by
  have h3 : 3 ≤ N := le_trans (by norm_num) (four_pow_eighteen_le hm hN)
  have h1 : numBands (19 * m) m N + 1 ≤ N * N := by
    have := numBands_le_two_mul hN
    have : 3 * N ≤ N * N := Nat.mul_le_mul_right N h3
    omega
  calc (numBands (19 * m) m N + 1) * (numBands (19 * m) m N + 1)
      ≤ N * N * (N * N) := Nat.mul_le_mul h1 h1
    _ = N ^ 4 := by ring

end word

end Light.Sec2

end
end

section

/-!
# The input array of a band: what the loops compute

The input array of a band (Sections 2.3.3 and 2.3.4) holds entries of the matrix at the codes of
certain strings and 0 elsewhere.  The table of subsets lists subsets of size m of the L levels:
`Spec.unrank L m s` is the mask of subset number s, and the block product (g, h) of a tile uses
subset number g K₀ + h.  No program text occurs here.  `BandArgs` collects the arguments of
bandArray: the number of a row, the address of a mask and the code of a string are functions of
them.

* The code of a left or right string is computed level by level: `codeUpTo` is the code of the first
  l levels.  One more level appends the next outer digit, or 3 plus the next inner digit
  (`codeUpTo_succ`), and after all levels the code is `Spec.gluedCode` (`codeUpTo_unrank`).
* The numbers that occur are small (`BandArgs.rowNo_lt`, `subsetIndex_lt`, `BandArgs.code_lt`).
* The array is filled in the order of the tuples (g, h, r, k), not of the codes.  `OverwrittenWith`
  says of two memories that cells of the array were overwritten only with the entries of the target
  list, so that a cell that is right stays right.
-/

@[expose] public section

open ThreeSumApsp

namespace Light.Sec2

/-! ## The code of a string, level by level -/

section code
variable {bs : List Bool} {o i : List ℕ} {l : ℕ}

/-- The code of the first l levels: Horner's rule in base 7 on the outer digits o and 3 plus the
inner digits i, interleaved along the mask bs. -/
def codeUpTo (bs : List Bool) (o i : List ℕ) (l : ℕ) : ℕ :=
  ThreeSumApsp.ofDigitList 7 ((Spec.gluedDigits bs o i).take l)

/-- One more level. -/
theorem codeUpTo_succ (hl : l < bs.length) :
    codeUpTo bs o i (l + 1) = codeUpTo bs o i l * 7 +
      if bs.getD l false then (i.map (3 + ·)).getD ((bs.take l).count true) 0
      else o.getD ((bs.take l).count false) 0 := by
  rw [codeUpTo, ThreeSumApsp.ofDigitList_take_succ 7 _ (by rwa [Spec.length_gluedDigits]),
    Spec.gluedDigits, ThreeSumApsp.getD_weaveList, if_pos hl]
  rfl

/-- The code of l levels is below 7^l. -/
theorem codeUpTo_lt (ho : ∀ x ∈ o, x < 3) (hi : ∀ x ∈ i, x < 4) (hl : l ≤ bs.length) :
    codeUpTo bs o i l < 7 ^ l := by
  have hlt := ThreeSumApsp.ofDigitList_lt ((Spec.gluedDigits bs o i).take l) fun d hd =>
    Spec.lt_of_mem_gluedDigits ho hi d (List.mem_of_mem_take hd)
  rwa [List.length_take, Spec.length_gluedDigits, Nat.min_eq_left hl] at hlt

end code

/-- On the mask of a subset of the table and the digits of a row and a column, the code of all
levels is `Spec.gluedCode`. -/
theorem codeUpTo_unrank (L m s r k : ℕ) :
    codeUpTo (Spec.unrank L m s) (ThreeSumApsp.digitList 3 (L - m) r) (ThreeSumApsp.digitList 4 m k)
        L
      = Spec.gluedCode L m (Spec.unrank L m s) r k := by
  rw [codeUpTo, List.take_of_length_le (by simp [Spec.length_unrank]), Spec.gluedCode]

/-! ## Sizes -/

/-- A band has at most 7^L rows. -/
private theorem bandSize_le (L m : ℕ) : bandSize L m ≤ 7 ^ L := by
  have hK0 : ThreeSumApsp.K0 L m ≤ 2 ^ L := (Nat.sqrt_le_self _).trans (Nat.choose_le_two_pow _ _)
  have hN0 : ThreeSumApsp.N0 L m ≤ 3 ^ L := Nat.pow_le_pow_right (by omega) (Nat.sub_le _ _)
  calc bandSize L m ≤ 2 ^ L * 3 ^ L := Nat.mul_le_mul hK0 hN0
    _ = 6 ^ L := by rw [← Nat.mul_pow]
    _ ≤ 7 ^ L := Nat.pow_le_pow_left (by omega) _

/-- The arguments of bandArray. -/
structure BandArgs where
  /-- The parameters L, m, N. -/
  p : Par
  /-- The number of the band. -/
  β : ℕ
  /-- 0 for a row band of X, 1 for a column band of Y. -/
  side : ℕ
  /-- The address of the matrix. -/
  aA : ℕ
  /-- The step from a row (of X, or column of Y) to the next. -/
  sI : ℕ
  /-- The step from a column of X (or row of Y) to the next. -/
  sK : ℕ
  /-- The address of the table of subsets. -/
  mask : ℕ
  /-- The address of the table of digits in base 3. -/
  dig3 : ℕ
  /-- The address of the table of digits in base 4. -/
  dig4 : ℕ
  /-- The address of the array. -/
  arr : ℕ

namespace BandArgs
variable (A : BandArgs)

/-- The number of the block of rows of the matrix `X` (`side = 0`), or of columns of the matrix `Y`
(any other side), for the block product `(g, h)`. -/
def blockNo (g h : ℕ) : ℕ := A.β * A.p.K0 + if A.side = 0 then g else h

/-- The number of the row of `X` (or column of `Y`) for the block product `(g, h)` and the row `r`
of the block. -/
def rowNo (g h r : ℕ) : ℕ := A.blockNo g h * A.p.N0 + r

/-- The address of the mask of the subset of the block product `(g, h)`. -/
def maskRow (g h : ℕ) : ℕ := A.mask + (g * A.p.K0 + h) * A.p.L

/-- The code of the string for the block product `(g, h)`, the row `r` and the column `k`. -/
def code (g h r k : ℕ) : ℕ :=
  Spec.gluedCode A.p.L A.p.m (Spec.unrank A.p.L A.p.m (g * A.p.K0 + h)) r k

/-- A code is below `7^L`. -/
theorem code_lt (g h r k : ℕ) : A.code g h r k < A.p.S7 :=
  Spec.gluedCode_lt A.p.m (Spec.length_unrank ..) r k

variable {A}

/-- The numbers of the rows, and of the blocks, of the padded matrix stay small. -/
theorem rowNo_lt {g h r : ℕ} (hβ : A.β < A.p.nB) (hg : g < A.p.K0) (hh : h < A.p.K0)
    (hr : r < A.p.N0) :
    A.rowNo g h r < A.p.N + A.p.S7 ∧ A.blockNo g h * A.p.N0 < A.p.N + A.p.S7 ∧
      A.blockNo g h < A.p.N + A.p.S7 ∧ A.β * A.p.K0 < A.p.N + A.p.S7 := by
  -- row < nB K₀ N₀ ≤ N + K₀ N₀ - 1 < N + 7^L, and the other three numbers are at most the row.
  have hposition : (if A.side = 0 then g else h) < A.p.K0 := by split <;> assumption
  have hblock : A.β * A.p.K0 + A.p.K0 ≤ A.p.nB * A.p.K0 := Nat.mul_add_le_mul hβ le_rfl
  have hrow : A.blockNo g h * A.p.N0 + A.p.N0 ≤ A.p.nB * A.p.K0 * A.p.N0 :=
    Nat.mul_add_le_mul (show A.blockNo g h < A.p.nB * A.p.K0 by unfold blockNo; omega) le_rfl
  have hbands : A.p.nB * A.p.K0 * A.p.N0 = numBands A.p.L A.p.m A.p.N * bandSize A.p.L A.p.m := by
    rw [Nat.mul_assoc]
    rfl
  have hpad : numBands A.p.L A.p.m A.p.N * bandSize A.p.L A.p.m
      ≤ A.p.N + bandSize A.p.L A.p.m - 1 := Nat.div_mul_le_self _ _
  have hsize := bandSize_le A.p.L A.p.m
  have hsize_pos : 0 < bandSize A.p.L A.p.m :=
    Nat.mul_pos (by change 0 < A.p.K0; omega) (N0_pos _ _)
  have hle : A.blockNo g h ≤ A.blockNo g h * A.p.N0 := Nat.le_mul_of_pos_right _ (by omega)
  have hS7 : A.p.S7 = 7 ^ A.p.L := rfl
  have hfirst : A.β * A.p.K0 ≤ A.blockNo g h := Nat.le_add_right ..
  unfold rowNo
  omega

/-- The offset of a row in its block. -/
theorem rowNo_mod (g h : ℕ) {r : ℕ} (hr : r < A.p.N0) : A.rowNo g h r % A.p.N0 = r := by
  unfold rowNo
  rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hr]

end BandArgs

/-- g K₀ + h is the number of a subset of the table. -/
theorem subsetIndex_lt (p : Par) {g h : ℕ} (hg : g < p.K0) (hh : h < p.K0) :
    g * p.K0 + h < p.KK ∧ g * p.K0 + h < p.L.choose p.m :=
  ⟨Nat.mul_add_lt_mul hg hh, Spec.tableIndex_lt p.L p.m (⟨g, hg⟩, ⟨h, hh⟩)⟩

/-- `binom(L, m)`, `K₀`, `N₀` and `L` are at most `7^L`. -/
theorem Par.sizes_le_S7 (p : Par) :
    p.L.choose p.m ≤ p.S7 ∧ p.K0 ≤ p.S7 ∧ p.N0 ≤ p.S7 ∧ p.L < p.S7 := by
  have hchoose : p.L.choose p.m ≤ 2 ^ p.L := Nat.choose_le_two_pow _ _
  have hpow : 2 ^ p.L ≤ 7 ^ p.L := Nat.pow_le_pow_left (by omega) _
  have hK0 : p.K0 ≤ p.L.choose p.m := Nat.sqrt_le_self _
  have hN0 : p.N0 ≤ 7 ^ p.L :=
    (Nat.pow_le_pow_right (by omega) (Nat.sub_le _ _)).trans (Nat.pow_le_pow_left (by omega) _)
  have hL : p.L < 7 ^ p.L := Nat.lt_pow_self (by omega)
  have hS7 : p.S7 = 7 ^ p.L := rfl
  omega

/-! ## Overwriting with the entries of a target list -/

section ext
variable {T : List ℤ} {arr n : ℕ} {μ μ' μ'' : ℕ → ℤ}

/-- The memory μ' agrees with μ outside the n cells from arr, and each of these cells holds what it
held in μ or the entry of the target T. -/
def OverwrittenWith (T : List ℤ) (arr n : ℕ) (μ μ' : ℕ → ℤ) : Prop :=
  SameOutside μ μ' arr n ∧ ∀ c < n, μ' (arr + c) = μ (arr + c) ∨ μ' (arr + c) = T.getD c 0

/-- Nothing has been written. -/
theorem OverwrittenWith.refl : OverwrittenWith T arr n μ μ := ⟨.refl, fun _ _ => Or.inl rfl⟩

/-- First some writes, then more. -/
theorem OverwrittenWith.trans (h₁ : OverwrittenWith T arr n μ μ')
    (h₂ : OverwrittenWith T arr n μ' μ'') : OverwrittenWith T arr n μ μ'' := by
  refine ⟨h₁.1.trans h₂.1, fun c hc => ?_⟩
  rcases h₂.2 c hc with h | h
  · exact (h₁.2 c hc).imp h.trans h.trans
  · exact Or.inr h

/-- One write of an entry of the target. -/
theorem OverwrittenWith.write {c : ℕ} (hc : c < n) :
    OverwrittenWith T arr n μ (Function.update μ (arr + c) (T.getD c 0)) := by
  refine ⟨SameOutside.refl.update ⟨by omega, by omega⟩ _, fun x _ => ?_⟩
  by_cases hx : x = c
  · exact Or.inr (hx ▸ Function.update_self ..)
  · exact Or.inl (Function.update_of_ne (by omega) _ _)

/-- A cell that is right stays right. -/
theorem OverwrittenWith.keep (h : OverwrittenWith T arr n μ μ') {c : ℕ} (hc : c < n)
    (hr : μ (arr + c) = T.getD c 0) :
    μ' (arr + c) = T.getD c 0 :=
  (h.2 c hc).elim (·.trans hr) id

end ext

end Light.Sec2

end
end

section

/-!
# The input array of a band (Section 2.3.4)

Section 2.3.3: "a[u] := X_Q[u], b[v] := Y_Q[v] for all the left strings u and the right strings v
whose inner set Q has exactly m elements, and a[u] := 0, b[v] := 0 at every other string"; in
Section 2.3.4, X_Q and Y_Q are the row block and the column block of the block product with subset
Q.  bandArray writes this input array for a row band of X or a column band of Y.  The array is
laid out by the codes of the left (right) strings and filled in the order of the tuples: the
procedure clears the array, and then, for every block product (g, h) of a tile, every row r of the
block and every column k, it computes the code of the string digit by digit and copies one entry of
the matrix.

The proof goes from the inside to the outside, one lemma for the body of each loop and one for the
loop: a level of the code (`bandLevel_spec`, `bandCodeLoop_spec`), an entry (`bandCell_spec`,
`bandColLoop_spec`), a row of a block (`bandRow_spec`, `bandRowLoop_spec`), a block product
(`bandRows_spec`, `bandBlock_spec`, `bandHLoop_spec`, `bandGLoop_spec`), and the whole procedure
(`bandArray_spec`, within the time `bandArray_time`).  The four outer loops keep the same fact about
the memory: cells of the array are overwritten only with entries of the target list
(`OverwrittenWith`), and the cells of the tuples handled so far are right (`Covered`).  So they are
four cases of one lemma, `coverLoop`.  `bandArrayL_entry` and `bandArrayR_entry`, the cases of X and
of Y, are the specifications that the callers of the procedure assume.
-/

@[expose] public section

open ThreeSumApsp

namespace Light.Sec2

/-! ## The program -/

namespace Band

/-- The local variables of bandArray.  The arguments: `Levels` = L, `Size` = m, `Rows` = N, `Cols` =
D, `NumBlocks` = K0, `Width` = N0, `Cells` = S7, `BandNo` = β, `Side` = side; `Source` is the
address of the matrix, `StepRow` and `StepCol` the steps from row to row and from column to column;
`MaskTable`, `Digits3`, `Digits4` and `Dest` are the addresses of the table of subsets, of the two
tables of digits and of the array.  Then, by the depth of the loop that uses them: `PosG` = g (also
the counter of the clearing loop); `PosH` = h, `BlockIdx` the number of the block, `MaskRow` the
address of the mask of the subset; `Offset` = r, `Row` the number of the row of the matrix; `Col` =
k, `CodeAcc` the code, `Outer` and `Inner` the addresses of the next outer and of the next inner
digit, `CurLevel` the level. -/
abbrev Levels : ℕ := 0
@[inherit_doc Levels] abbrev Size : ℕ := 1
@[inherit_doc Levels] abbrev Rows : ℕ := 2
@[inherit_doc Levels] abbrev Cols : ℕ := 3
@[inherit_doc Levels] abbrev NumBlocks : ℕ := 4
@[inherit_doc Levels] abbrev Width : ℕ := 5
@[inherit_doc Levels] abbrev Cells : ℕ := 6
@[inherit_doc Levels] abbrev BandNo : ℕ := 7
@[inherit_doc Levels] abbrev Side : ℕ := 8
@[inherit_doc Levels] abbrev Source : ℕ := 9
@[inherit_doc Levels] abbrev StepRow : ℕ := 10
@[inherit_doc Levels] abbrev StepCol : ℕ := 11
@[inherit_doc Levels] abbrev MaskTable : ℕ := 12
@[inherit_doc Levels] abbrev Digits3 : ℕ := 13
@[inherit_doc Levels] abbrev Digits4 : ℕ := 14
@[inherit_doc Levels] abbrev Dest : ℕ := 15
@[inherit_doc Levels] abbrev PosG : ℕ := 16
@[inherit_doc Levels] abbrev PosH : ℕ := 17
@[inherit_doc Levels] abbrev BlockIdx : ℕ := 18
@[inherit_doc Levels] abbrev MaskRow : ℕ := 19
@[inherit_doc Levels] abbrev Offset : ℕ := 20
@[inherit_doc Levels] abbrev Row : ℕ := 21
@[inherit_doc Levels] abbrev Col : ℕ := 22
@[inherit_doc Levels] abbrev CodeAcc : ℕ := 23
@[inherit_doc Levels] abbrev Outer : ℕ := 24
@[inherit_doc Levels] abbrev Inner : ℕ := 25
@[inherit_doc Levels] abbrev CurLevel : ℕ := 26

end Band

open Band

/-- One level: Horner's rule in base 7, with the next outer digit, or 3 plus the next inner
digit. -/
def bandLevel : Stmt :=
  .ite (M (v MaskRow +' v CurLevel) =' k 0)
    (.set CodeAcc (v CodeAcc *' k 7 +' M (v Outer)) ;; .set Outer (v Outer +' k 1))
    (.set CodeAcc (v CodeAcc *' k 7 +' k 3 +' M (v Inner)) ;; .set Inner (v Inner +' k 1))

/-- The loop over the levels. -/
def bandCodeLoop : Stmt := .for CurLevel (v Levels) bandLevel

/-- One entry: the code of the string, and the entry copied. -/
def bandCell : Stmt :=
  .set CodeAcc (k 0) ;;
  .set Outer (v Digits3 +' v Row *' (v Levels -' v Size)) ;;
  .set Inner (v Digits4 +' v Col *' v Size) ;;
  bandCodeLoop ;;
  .store (v Dest +' v CodeAcc) (M (v Source +' v Row *' v StepRow +' v Col *' v StepCol))

/-- The loop over the columns k. -/
def bandColLoop : Stmt := .for Col (v Cols) bandCell

/-- One row r of a block; rows beyond the matrix are skipped. -/
def bandRow : Stmt :=
  .set Row (v BlockIdx *' v Width +' v Offset) ;;
  .ite (v Row <' v Rows) bandColLoop .skip

/-- The loop over the rows r of a block. -/
def bandRowLoop : Stmt := .for Offset (v Width) bandRow

/-- The address of the mask of the subset of the block product (g, h), and the rows of the block. -/
def bandRows : Stmt :=
  .set MaskRow (v MaskTable +' (v PosG *' v NumBlocks +' v PosH) *' v Levels) ;; bandRowLoop

/-- One block product (g, h): the number of the block, which depends on the side, and the rest. -/
def bandBlock : Stmt :=
  .ite (v Side =' k 0) (.set BlockIdx (v BandNo *' v NumBlocks +' v PosG))
    (.set BlockIdx (v BandNo *' v NumBlocks +' v PosH)) ;;
  bandRows

/-- The loop over h. -/
def bandHLoop : Stmt := .for PosH (v NumBlocks) bandBlock

/-- The loop over g. -/
def bandGLoop : Stmt := .for PosG (v NumBlocks) bandHLoop

/-- The clearing loop. -/
def bandZeroLoop : Stmt := pass PosG (v Cells) (v Dest) (k 0)

/-- bandArray(L, m, N, D, K0, N0, S7, β, side, aA, sI, sK, mask, dig3, dig4, arr). -/
def bandArrayBody : Stmt := bandZeroLoop ;; bandGLoop

/-- The constant of the running time. -/
def cBandArray : ℕ := 120

/-! ## The local variables as a list -/

/-- The local variables of the loop over h. -/
structure BlockTmp where
  /-- h. -/
  h : ℤ
  /-- The number of the block. -/
  blk : ℤ
  /-- The address of the mask of the subset. -/
  mrow : ℤ

/-- The local variables of the loop over the rows of a block. -/
structure RowTmp where
  /-- r. -/
  r : ℤ
  /-- The number of the row of the matrix. -/
  row : ℤ

/-- The local variables of the loop over the columns. -/
structure CellTmp where
  /-- k. -/
  k : ℤ
  /-- The code. -/
  code : ℤ
  /-- The address of the next outer digit. -/
  outer : ℤ
  /-- The address of the next inner digit. -/
  inner : ℤ
  /-- The level. -/
  lev : ℤ

/-- The local variables of the three inner loops together. -/
structure InnerTmp where
  /-- Those of the loop over `h`. -/
  block : BlockTmp
  /-- Those of the loop over the rows of a block. -/
  row : RowTmp
  /-- Those of the loop over the columns. -/
  cell : CellTmp

/-- The list of the local variables. -/
abbrev Band.locals (A : BandArgs) (g : ℤ) (H : BlockTmp) (R : RowTmp) (c : CellTmp) : List ℤ :=
  [A.p.L, A.p.m, A.p.N, A.p.D, A.p.K0, A.p.N0, A.p.S7, A.β, A.side, A.aA, A.sI, A.sK, A.mask,
    A.dig3, A.dig4, A.arr, g, H.h, H.blk, H.mrow, R.r, R.row, c.k, c.code, c.outer, c.inner, c.lev]

/-- The local variables of the loop over `h` for the block product `(g, h)`. -/
abbrev Band.blockTmp (A : BandArgs) (g h : ℕ) : BlockTmp :=
  ⟨h, (A.blockNo g h : ℕ), (A.maskRow g h : ℕ)⟩

/-- The local variables of the loop over the rows for the row `r` of the block product `(g, h)`. -/
abbrev Band.rowTmp (A : BandArgs) (g h r : ℕ) : RowTmp := ⟨r, (A.rowNo g h r : ℕ)⟩

variable {lim : Limits} {P : Program} {d : ℕ} {A : BandArgs} {μ₀ μ : ℕ → ℤ} {T : List ℤ}

/-! ## The loop over the levels -/

/-- What the loop over the levels reads: the mask bs at mrow, the outer digits o at d3 and the inner
digits i at d4. -/
structure CodeCtx (lim : Limits) (μ : ℕ → ℤ) (L mrow d3 d4 : ℕ) (bs : List Bool) (o i : List ℕ) :
    Prop where
  std : Std lim
  length : bs.length = L
  outer : bs.count false = o.length
  inner : bs.count true = i.length
  outer_lt : ∀ x ∈ o, x < 3
  inner_lt : ∀ x ∈ i, x < 4
  segB : SegB μ mrow bs
  segO : SegN μ d3 o
  segI : SegN μ d4 i
  spaceB : mrow + L ≤ lim.space
  spaceO : d3 + o.length ≤ lim.space
  spaceI : d4 + i.length ≤ lim.space
  space7 : 7 ^ L ≤ lim.space

/-- The local variables of the loop over the columns after l levels. -/
abbrev Band.codeTmp (k : ℤ) (bs : List Bool) (o i : List ℕ) (d3 d4 l : ℕ) (lev : ℤ) : CellTmp :=
  ⟨k, (codeUpTo bs o i l : ℕ), (d3 + (bs.take l).count false : ℕ),
    (d4 + (bs.take l).count true : ℕ), lev⟩

section levels
variable {mrow d3 d4 : ℕ} {bs : List Bool} {o i : List ℕ} {g h blk k : ℤ} {R : RowTmp}

/-- **One level** leads from the state after `l` levels to the state after `l + 1` levels.  No cell
changes. -/
theorem bandLevel_spec (ctx : CodeCtx lim μ A.p.L mrow d3 d4 bs o i) {l : ℕ} (hl : l < A.p.L) :
    Ends lim P d bandLevel ⟨frame (locals A g ⟨h, blk, mrow⟩ R (codeTmp k bs o i d3 d4 l l)), μ⟩
      bandLevel.blockCost fun σ' =>
        σ' = ⟨frame (locals A g ⟨h, blk, mrow⟩ R (codeTmp k bs o i d3 d4 (l + 1) l)), μ⟩ := by
  light_facts ctx.std
  have hplaces := And.intro ctx.spaceB <| And.intro ctx.spaceO <| And.intro ctx.spaceI <|
    And.intro ctx.space7 <| And.intro ctx.outer ctx.inner
  have hlen : l < bs.length := ctx.length ▸ hl
  have hbit := ctx.segB.get hlen
  have hcode := codeUpTo_succ (o := o) (i := i) hlen
  have hlt := codeUpTo_lt ctx.outer_lt ctx.inner_lt (show l + 1 ≤ bs.length from hlen)
  have hpow : 7 ^ (l + 1) ≤ 7 ^ A.p.L := Nat.pow_le_pow_right (by omega) hl
  have hfalse := List.count_take_succ_getD bs false hlen false
  have htrue := List.count_take_succ_getD bs true hlen false
  unfold bandLevel
  cases hb : bs.getD l false
  · -- A level outside the set: the next outer digit.
    have hroom := List.count_take_lt hlen false hb
    have hcell := ctx.segO.read (ctx.outer ▸ hroom)
    rw [hb] at hbit hcode hfalse htrue
    simp only [Bool.false_eq_true, if_false, if_true] at hbit hcode hfalse htrue
    rw [hcode] at hlt
    generalize o.getD ((bs.take l).count false) 0 = digit at hcell hcode hlt
    refine Ends.iteLast (fun _ => ?_) (fun hc => absurd (by simp [hbit]) hc)
    -- CodeAcc := CodeAcc * 7 + mem[Outer]; Outer := Outer + 1
    light_set (codeUpTo bs o i (l + 1) : ℕ) using hcell, hcode
    light_set (d3 + (bs.take (l + 1)).count false : ℕ) using hfalse
    simp only [locals, setLocal, htrue, Nat.add_zero]
  · -- A level of the set: 3 plus the next inner digit.
    have hroom := List.count_take_lt hlen false hb
    have hcell := ctx.segI.read (ctx.inner ▸ hroom)
    rw [hb] at hbit hcode hfalse htrue
    simp only [if_true, reduceCtorEq, if_false,
      List.getD_map_of_lt (3 + ·) (ctx.inner ▸ hroom) 0 0] at hbit hcode hfalse htrue
    rw [hcode] at hlt
    generalize i.getD ((bs.take l).count true) 0 = digit at hcell hcode hlt
    refine Ends.iteLast (fun hc => absurd hc (by simp [hbit])) (fun _ => ?_)
    -- CodeAcc := CodeAcc * 7 + 3 + mem[Inner]; Inner := Inner + 1
    light_set (codeUpTo bs o i (l + 1) : ℕ) using hcell, hcode
    light_set (d4 + (bs.take (l + 1)).count true : ℕ) using htrue
    simp only [locals, setLocal, hfalse, Nat.add_zero]

/-- **The loop over the levels** leaves the code of the string in the local `CodeAcc` and changes no
cell. -/
theorem bandCodeLoop_spec (ctx : CodeCtx lim μ A.p.L mrow d3 d4 bs o i) {lev₀ : ℤ} {T' : ℕ}
    {Q : State → Prop}
    (done : ∀ c : CellTmp, c.k = k → c.code = (codeUpTo bs o i A.p.L : ℕ) →
      Q ⟨frame (locals A g ⟨h, blk, mrow⟩ R c), μ⟩)
    (hT : 28 * A.p.L + 6 ≤ T') :
    Ends lim P d bandCodeLoop ⟨frame (locals A g ⟨h, blk, mrow⟩ R ⟨k, 0, d3, d4, lev₀⟩), μ⟩ T'
      Q := by
  light_facts ctx ctx.std
  -- for CurLevel < L
  refine Ends.for (fun l σ =>
      σ = ⟨frame (locals A g ⟨h, blk, mrow⟩ R (codeTmp k bs o i d3 d4 l l)), μ⟩) A.p.L
    bandLevel.blockCost ?start ?round ?done ?bound (by omega) (by simp [bandLevel]; omega)
  case start => simp [update_frame_setLocal, locals, codeUpTo, ThreeSumApsp.ofDigitList]
  case done => exact fun _ _ hσ => hσ ▸ done _ rfl rfl
  case bound => exact fun l _ _ _ hσ => hσ ▸ by light_side
  case round =>
    rintro l _ hl - rfl
    refine (bandLevel_spec ctx hl).mono le_rfl ?_
    rintro _ rfl
    exact ⟨by simp, by simp [update_frame_setLocal, locals]⟩

end levels

/-! ## The surroundings -/

/-- Everything that the loops assume: the limits, the places of the tables and of the matrix in the
memory μ₀ at the start, and what is known about the list T that has to be produced. -/
structure BandCtx (lim : Limits) (A : BandArgs) (μ₀ : ℕ → ℤ) (T : List ℤ) : Prop where
  std : Std lim
  hmL : A.p.m ≤ A.p.L
  space : A.arr + A.p.S7 ≤ lim.space
  aA_le : A.aA + A.p.N * A.p.D ≤ A.arr
  tabs : BandTables A.p μ₀ A.mask A.dig3 A.dig4 A.arr
  β_lt : A.β < A.p.nB
  idx : ∀ row < A.p.N, ∀ k < A.p.D, row * A.sI + k * A.sK < A.p.N * A.p.D
  T_len : T.length = A.p.S7
  entry : ∀ g < A.p.K0, ∀ h < A.p.K0, ∀ r < A.p.N0, ∀ k < A.p.D, T.getD (A.code g h r k) 0
    = if A.rowNo g h r < A.p.N
      then μ₀ (A.aA + (A.rowNo g h r * A.sI + k * A.sK)) else 0
  zero : ∀ c : ℕ, (∀ g < A.p.K0, ∀ h < A.p.K0, ∀ r < A.p.N0, ∀ k < A.p.D,
    c ≠ A.code g h r k) → T.getD c 0 = 0

/-- The cell of the tuple (g, h, r, k) is right. -/
def Covered (A : BandArgs) (T : List ℤ) (μ : ℕ → ℤ) (g h r k : ℕ) : Prop :=
  μ (A.arr + A.code g h r k) = T.getD (A.code g h r k) 0

/-- A cell that is right stays right. -/
theorem Covered.keep {μ' : ℕ → ℤ} {g h r k : ℕ} (hc : Covered A T μ g h r k)
    (hext : OverwrittenWith T A.arr A.p.S7 μ μ') : Covered A T μ' g h r k :=
  hext.keep (BandArgs.code_lt ..) hc

namespace BandCtx

/-- Inequalities between the numbers: where the tables, the matrix and the array lie, and bounds on
the sizes. -/
theorem places (C : BandCtx lim A μ₀ T) :
    (lim.space : ℤ) ≤ lim.word ∧ 100 ≤ lim.word ∧ A.p.m ≤ A.p.L ∧ A.arr + A.p.S7 ≤ lim.space ∧
      A.aA + A.p.N * A.p.D ≤ A.arr ∧ A.mask + A.p.KK * A.p.L ≤ A.arr ∧
      A.dig3 + A.p.N * A.p.Lo ≤ A.arr ∧ A.dig4 + A.p.D * A.p.m ≤ A.arr ∧
      A.p.N ≤ A.p.N * A.p.D ∧ A.p.L.choose A.p.m ≤ A.p.S7 ∧ A.p.K0 ≤ A.p.S7 ∧ A.p.N0 ≤ A.p.S7 ∧
      A.p.L < A.p.S7 :=
  ⟨C.std.space_le, C.std.const_le, C.hmL, C.space, C.aA_le, C.tabs.mask_le, C.tabs.dig3_le,
    C.tabs.dig4_le, Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega)), A.p.sizes_le_S7⟩

/-- What the loop over the levels reads for the tuple (g, h, r, k), in a memory in which only cells
of the array have changed. -/
private theorem codeCtx (C : BandCtx lim A μ₀ T) (same : SameOutside μ₀ μ A.arr A.p.S7)
    {g h r k : ℕ} (hg : g < A.p.K0) (hh : h < A.p.K0) (hr : r < A.p.N0)
    (hrow : A.rowNo g h r < A.p.N) (hk : k < A.p.D) :
    CodeCtx lim μ A.p.L (A.maskRow g h)
      (A.dig3 + A.rowNo g h r * A.p.Lo) (A.dig4 + k * A.p.m)
      (Spec.unrank A.p.L A.p.m (g * A.p.K0 + h)) (ThreeSumApsp.digitList 3 (A.p.L - A.p.m) r)
      (ThreeSumApsp.digitList 4 A.p.m k) := by
  have hplaces := C.places
  obtain ⟨hKK, hchoose⟩ := subsetIndex_lt A.p hg hh
  have hmask := Nat.mul_add_le_mul hKK (le_refl A.p.L)
  have hdig3 := Nat.mul_add_le_mul hrow (le_refl A.p.Lo)
  have hdig4 := Nat.mul_add_le_mul hk (le_refl A.p.m)
  have hLo : A.p.Lo = A.p.L - A.p.m := rfl
  have hS7 : A.p.S7 = 7 ^ A.p.L := rfl
  have hmaskRow : A.maskRow g h = A.mask + (g * A.p.K0 + h) * A.p.L := rfl
  -- The table of digits in base 3 is indexed by the row of the matrix and holds the digits of the
  -- offset of the row in its block, which is r.
  have hdigits := C.tabs.hdig3 _ hrow
  rw [BandArgs.rowNo_mod g h hr] at hdigits
  exact
    { std := C.std
      length := Spec.length_unrank ..
      outer := by rw [Spec.count_false_unrank hchoose, ThreeSumApsp.length_digitList]
      inner := by rw [Spec.count_unrank hchoose, ThreeSumApsp.length_digitList]
      outer_lt := fun _ => ThreeSumApsp.lt_of_mem_digitList (by omega)
      inner_lt := fun _ => ThreeSumApsp.lt_of_mem_digitList (by omega)
      segB := (C.tabs.hmask _ hKK).keep
      segO := hdigits.keep
      segI := (C.tabs.hdig4 k hk).keep
      spaceB := by omega
      spaceO := by rw [ThreeSumApsp.length_digitList]; omega
      spaceI := by rw [ThreeSumApsp.length_digitList]; omega
      space7 := by omega }

end BandCtx

/-! ## A loop that fills cells -/

/-- **The four loops at once.**  shape z x is the list of the local variables, with z in the counter
and the local variables x of the loops inside.  If round j overwrites cells only with entries of the
target and establishes fact j, which such writes keep, then the loop establishes fact j for all
j < rounds. -/
theorem coverLoop {X : Type} {arr n rounds b cnt T' : ℕ} {hi : Expr} {body : Stmt}
    (shape : ℤ → X → List ℤ) (fact : ℕ → (ℕ → ℤ) → Prop)
    (keep : ∀ j μ' μ'', fact j μ' → OverwrittenWith T arr n μ' μ'' → fact j μ'')
    (round : ∀ j < rounds, ∀ x μ', OverwrittenWith T arr n μ μ' →
      Ends lim P d body ⟨frame (shape j x), μ'⟩ b fun σ' => ∃ x' μ'',
        σ' = ⟨frame (shape j x'), μ''⟩ ∧ OverwrittenWith T arr n μ' μ'' ∧ fact j μ'')
    (z₀ : ℤ) (x₀ : X)
    (hset : ∀ z x z', setLocal (shape z x) cnt z' = shape z' x := by intros; rfl)
    (hat : ∀ z x, frame (shape z x) cnt = z := by intros; rfl)
    (hbound : ∀ z x μ', hi.Gives lim ⟨frame (shape z x), μ'⟩ rounds := by intros; light_side)
    (hrounds : (rounds : ℤ) ≤ lim.word := by omega)
    (hT : rounds * (hi.cost + b + 7) + hi.cost + 5 ≤ T' := by light_time) :
    Ends lim P d (.for cnt hi body) ⟨frame (shape z₀ x₀), μ⟩ T' fun σ' => ∃ x μ',
      σ' = ⟨frame (shape rounds x), μ'⟩ ∧ OverwrittenWith T arr n μ μ' ∧
        ∀ j < rounds, fact j μ' := by
  refine Ends.forShape (fun j x μ' => ⟨frame (shape j x), μ'⟩)
    (fun j μ' => OverwrittenWith T arr n μ μ' ∧ ∀ j' < j, fact j' μ') rounds b x₀
    ⟨.refl, fun j' hj' => absurd hj' (by omega)⟩ ?round (fun x μ' h => ⟨x, μ', rfl, h⟩)
    (by simp only [update_frame_setLocal, hset, Nat.cast_zero]) (fun _ _ _ _ _ => hbound _ _ _)
    (fun _ _ _ => hat _ _)
    (fun _ _ _ => by simp only [update_frame_setLocal, hset, Nat.cast_add, Nat.cast_one]) hrounds hT
  rintro j x μ' hj ⟨hext, hcov⟩
  refine (round j hj x μ' hext).mono le_rfl ?_
  rintro _ ⟨x', μ'', rfl, hext', hnew⟩
  refine ⟨x', μ'', rfl, hext.trans hext', fun j' hj' => ?_⟩
  rcases Nat.lt_succ_iff_lt_or_eq.1 hj' with hj' | rfl
  · exact keep j' _ _ (hcov j' hj') hext'
  · exact hnew

/-! ## The loop over the columns -/

/-- The time of one entry. -/
def tBandCell (p : Par) : ℕ := 28 * p.L + 36

section cell
variable {g h r k : ℕ}

/-- **One entry**: the code of the string is computed, and the entry of the matrix is copied to its
cell. -/
theorem bandCell_spec (C : BandCtx lim A μ₀ T) (same : SameOutside μ₀ μ A.arr A.p.S7)
    (hg : g < A.p.K0) (hh : h < A.p.K0) (hr : r < A.p.N0)
    (hrow : A.rowNo g h r < A.p.N) (hk : k < A.p.D) (c : CellTmp) :
    Ends lim P d bandCell
      ⟨frame (locals A g (blockTmp A g h) (rowTmp A g h r) { c with k := k }), μ⟩ (tBandCell A.p)
      fun σ' => ∃ c' : CellTmp, σ' =
        ⟨frame (locals A g (blockTmp A g h) (rowTmp A g h r) { c' with k := k }),
          Function.update μ (A.arr + A.code g h r k) (T.getD (A.code g h r k) 0)⟩ := by
  have hplaces := C.places
  have hdig3 := Nat.mul_add_le_mul hrow (le_refl A.p.Lo)
  have hdig4 := Nat.mul_add_le_mul hk (le_refl A.p.m)
  have hidx := C.idx _ hrow k hk
  have hcode := A.code_lt g h r k
  have hval : μ (A.aA + (A.rowNo g h r * A.sI + k * A.sK))
      = T.getD (A.code g h r k) 0 := by
    rw [C.entry g hg h hh r hr k hk, if_pos hrow]
    exact same _ (Or.inl (by omega))
  have ctx := C.codeCtx same hg hh hr hrow hk
  unfold rowTmp
  generalize A.rowNo g h r = row at *
  have houter : (row : ℤ) * ((A.p.L : ℤ) - A.p.m) = ((row * A.p.Lo : ℕ) : ℤ) := by
    rw [Nat.cast_mul, show A.p.Lo = A.p.L - A.p.m from rfl, Nat.cast_sub C.hmL]
  have haddr : ((A.aA : ℤ) + row * A.sI + k * A.sK).toNat = A.aA + (row * A.sI + k * A.sK) := by
    rw [← Nat.cast_mul, ← Nat.cast_mul, ← Nat.cast_add, ← Nat.cast_add, Int.toNat_natCast,
      Nat.add_assoc]
  unfold bandCell tBandCell
  -- CodeAcc := 0; Outer := dig3 + Row (L - m); Inner := dig4 + Col m
  light_set 0
  light_set (A.dig3 + row * A.p.Lo : ℕ) using houter
  light_set (A.dig4 + k * A.p.m : ℕ)
  -- The code.
  refine Ends.next _ (bandCodeLoop_spec ctx ?_ le_rfl)
  rintro ⟨_, _, outer, inner, lev⟩ rfl rfl
  rw [show codeUpTo _ _ _ A.p.L = A.code g h r k from codeUpTo_unrank ..]
  -- mem[arr + CodeAcc] := mem[aA + Row sI + Col sK]
  light_store (A.arr + A.code g h r k) (T.getD (A.code g h r k) 0) using haddr, hval
  exact ⟨⟨k, (A.code g h r k : ℕ), outer, inner, lev⟩, rfl⟩

/-- The time of the loop over the columns. -/
def tBandCol (p : Par) : ℕ := p.D * (tBandCell p + 8) + 6

/-- **The loop over the columns** fills the cells of the tuples (g, h, r, k), k < D. -/
theorem bandColLoop_spec (C : BandCtx lim A μ₀ T) (same : SameOutside μ₀ μ A.arr A.p.S7)
    (hg : g < A.p.K0) (hh : h < A.p.K0) (hr : r < A.p.N0)
    (hrow : A.rowNo g h r < A.p.N) (c : CellTmp) :
    Ends lim P d bandColLoop ⟨frame (locals A g (blockTmp A g h) (rowTmp A g h r) c), μ⟩
      (tBandCol A.p) fun σ' => ∃ (c' : CellTmp) (μ' : ℕ → ℤ),
        σ' = ⟨frame (locals A g (blockTmp A g h) (rowTmp A g h r) c'), μ'⟩ ∧
        OverwrittenWith T A.arr A.p.S7 μ μ' ∧ ∀ k < A.p.D, Covered A T μ' g h r k := by
  have hplaces := C.places
  have hD : A.p.D ≤ A.p.N * A.p.D := Nat.le_mul_of_pos_left _ (by omega)
  -- for Col < D
  refine (coverLoop (b := tBandCell A.p) (rounds := A.p.D)
    (shape := fun z (c : CellTmp) => locals A g (blockTmp A g h) (rowTmp A g h r) { c with k := z })
    (fact := fun k μ' => Covered A T μ' g h r k) (keep := fun _ _ _ hc => hc.keep) (round := ?_)
    c.k c (hT := by simp [tBandCol]; ring_nf; omega)).mono le_rfl
    fun σ' ⟨c', μ', hσ, hfacts⟩ => ⟨_, μ', hσ, hfacts⟩
  intro k hk c' μ' hext
  refine (bandCell_spec C (same.trans hext.1) hg hh hr hrow hk c').mono le_rfl ?_
  rintro _ ⟨c'', rfl⟩
  exact ⟨c'', _, rfl, .write (BandArgs.code_lt ..), Function.update_self ..⟩

end cell

/-! ## The loop over the rows of a block -/

/-- The cells of the row r of the block product (g, h) are right, if the row lies in the matrix. -/
def CoveredRow (A : BandArgs) (T : List ℤ) (μ : ℕ → ℤ) (g h r : ℕ) : Prop :=
  A.rowNo g h r < A.p.N → ∀ k < A.p.D, Covered A T μ g h r k

/-- The time of one row of a block. -/
def tBandRow (p : Par) : ℕ := tBandCol p + 10

/-- The time of the loop over the rows of a block. -/
def tBandRows (p : Par) : ℕ := p.N0 * (tBandRow p + 8) + 6

section rows
variable {g h r : ℕ}

/-- **One row of a block**: if the row lies in the matrix, the cells of the tuples `(g, h, r, k)`,
`k < D`, are filled. -/
theorem bandRow_spec (C : BandCtx lim A μ₀ T) (same : SameOutside μ₀ μ A.arr A.p.S7)
    (hg : g < A.p.K0) (hh : h < A.p.K0) (hr : r < A.p.N0) (R : RowTmp) (c : CellTmp) :
    Ends lim P d bandRow ⟨frame (locals A g (blockTmp A g h) { R with r := r } c), μ⟩
      (tBandRow A.p) fun σ' => ∃ (x : RowTmp × CellTmp) (μ' : ℕ → ℤ),
        σ' = ⟨frame (locals A g (blockTmp A g h) { x.1 with r := r } x.2), μ'⟩ ∧
        OverwrittenWith T A.arr A.p.S7 μ μ' ∧ CoveredRow A T μ' g h r := by
  have hplaces := C.places
  have hsmall := BandArgs.rowNo_lt C.β_lt hg hh hr
  have hrowNo : A.rowNo g h r = A.blockNo g h * A.p.N0 + r := rfl
  unfold bandRow tBandRow
  -- Row := BlockIdx N0 + Offset
  light_set (A.rowNo g h r : ℕ) using hrowNo
  -- if Row < N
  refine Ends.iteLast (fun hc => ?_) fun hc => Ends.skip ?_
  · have hrow : A.rowNo g h r < A.p.N := by simp at hc; omega
    refine (bandColLoop_spec C same hg hh hr hrow c).mono (by simp) ?_
    rintro _ ⟨c', μ', rfl, hext, hcov⟩
    exact ⟨(rowTmp A g h r, c'), μ', rfl, hext, fun _ => hcov⟩
  · exact ⟨(rowTmp A g h r, c), μ, rfl, .refl,
      fun hrow => absurd hrow (by simp at hc; omega)⟩

/-- **The loop over the rows of a block** fills the cells of the tuples `(g, h, r, k)`, `r < N₀`,
whose row lies in the matrix. -/
theorem bandRowLoop_spec (C : BandCtx lim A μ₀ T) (same : SameOutside μ₀ μ A.arr A.p.S7)
    (hg : g < A.p.K0) (hh : h < A.p.K0) (R : RowTmp) (c : CellTmp) :
    Ends lim P d bandRowLoop ⟨frame (locals A g (blockTmp A g h) R c), μ⟩ (tBandRows A.p)
      fun σ' => ∃ (x : RowTmp × CellTmp) (μ' : ℕ → ℤ),
        σ' = ⟨frame (locals A g (blockTmp A g h) x.1 x.2), μ'⟩ ∧
        OverwrittenWith T A.arr A.p.S7 μ μ' ∧ ∀ r < A.p.N0, CoveredRow A T μ' g h r := by
  have hplaces := C.places
  -- for Offset < N0
  exact (coverLoop (b := tBandRow A.p) (rounds := A.p.N0)
    (shape := fun z (x : RowTmp × CellTmp) =>
      locals A g (blockTmp A g h) { x.1 with r := z } x.2)
    (fact := fun r μ' => CoveredRow A T μ' g h r)
    (keep := fun _ _ _ hc hext hrow k hk => (hc hrow k hk).keep hext)
    (round := fun r hr x μ' hext => bandRow_spec C (same.trans hext.1) hg hh hr x.1 x.2)
    R.r (R, c) (hT := by simp [tBandRows]; ring_nf; omega)).mono le_rfl
    fun σ' ⟨x, μ', hσ, hfacts⟩ => ⟨(_, x.2), μ', hσ, hfacts⟩

end rows

/-! ## The loops over h and g -/

/-- The time of one block product. -/
def tBandBlock (p : Par) : ℕ := tBandRows p + 20

/-- The time of the loop over h. -/
def tBandH (p : Par) : ℕ := p.K0 * (tBandBlock p + 8) + 6

/-- The time of the loop over g. -/
def tBandG (p : Par) : ℕ := p.K0 * (tBandH p + 8) + 6

section blocks
variable {g h : ℕ}

/-- **The rows of the block product (g, h)**, once the number of the block is known. -/
theorem bandRows_spec (C : BandCtx lim A μ₀ T) (same : SameOutside μ₀ μ A.arr A.p.S7)
    (hg : g < A.p.K0) (hh : h < A.p.K0) (mrow : ℤ) (R : RowTmp) (c : CellTmp) {T' : ℕ}
    (hT : tBandRows A.p + 10 ≤ T') :
    Ends lim P d bandRows
      ⟨frame (locals A g ⟨h, (A.blockNo g h : ℕ), mrow⟩ R c), μ⟩ T'
      fun σ' => ∃ (x : InnerTmp) (μ' : ℕ → ℤ),
        σ' = ⟨frame (locals A g { x.block with h := h } x.row x.cell), μ'⟩ ∧
        OverwrittenWith T A.arr A.p.S7 μ μ' ∧ ∀ r < A.p.N0, CoveredRow A T μ' g h r := by
  have hplaces := C.places
  -- The address of the mask fits in a word.
  obtain ⟨hKK, hchoose⟩ := subsetIndex_lt A.p hg hh
  have hmask := Nat.mul_add_le_mul hKK (le_refl A.p.L)
  have hprod : (((g * A.p.K0 + h) * A.p.L : ℕ) : ℤ) = ((g : ℤ) * A.p.K0 + h) * A.p.L := by
    push_cast
    rfl
  -- MaskRow := mask + (g K0 + h) L
  light_set (A.maskRow g h : ℕ) using BandArgs.maskRow
  refine (bandRowLoop_spec C same hg hh R c).mono (by simp; omega) ?_
  rintro _ ⟨x, μ', rfl, hfacts⟩
  exact ⟨⟨blockTmp A g h, x.1, x.2⟩, μ', rfl, hfacts⟩

/-- **One block product**: the number of the block is formed, and the cells of the tuples
`(g, h, r, k)` whose row lies in the matrix are filled. -/
theorem bandBlock_spec (C : BandCtx lim A μ₀ T) (same : SameOutside μ₀ μ A.arr A.p.S7)
    (hg : g < A.p.K0) (hh : h < A.p.K0) (H : BlockTmp) (R : RowTmp) (c : CellTmp) :
    Ends lim P d bandBlock ⟨frame (locals A g { H with h := h } R c), μ⟩ (tBandBlock A.p)
      fun σ' => ∃ (x : InnerTmp) (μ' : ℕ → ℤ),
        σ' = ⟨frame (locals A g { x.block with h := h } x.row x.cell), μ'⟩ ∧
        OverwrittenWith T A.arr A.p.S7 μ μ' ∧ ∀ r < A.p.N0, CoveredRow A T μ' g h r := by
  have hplaces := C.places
  have hsmall := BandArgs.rowNo_lt C.β_lt hg hh (N0_pos A.p.L A.p.m)
  have hrows := fun T' hT' => bandRows_spec (P := P) (d := d) (T' := T') C same hg hh H.mrow R c hT'
  unfold bandBlock tBandBlock
  -- if side = 0 then BlockIdx := β K0 + g else BlockIdx := β K0 + h
  refine Ends.iteThen (fun hc => ?_) fun hc => ?_
  · have hside : A.side = 0 := by simpa using hc
    exact Ends.setToThen _ (hrows _ (by simp))
      (by simp [abs_le, BandArgs.blockNo, hside] at hsmall ⊢; omega)
  · have hside : ¬ A.side = 0 := by simpa using hc
    exact Ends.setToThen _ (hrows _ (by simp))
      (by simp [abs_le, BandArgs.blockNo, hside] at hsmall ⊢; omega)

/-- **The loop over `h`** fills the cells of the tuples `(g, h, r, k)`, `h < K₀`, whose row lies in
the matrix. -/
theorem bandHLoop_spec (C : BandCtx lim A μ₀ T) (same : SameOutside μ₀ μ A.arr A.p.S7)
    (hg : g < A.p.K0) (x : InnerTmp) :
    Ends lim P d bandHLoop ⟨frame (locals A g x.block x.row x.cell), μ⟩ (tBandH A.p)
      fun σ' => ∃ (x' : InnerTmp) (μ' : ℕ → ℤ),
        σ' = ⟨frame (locals A g x'.block x'.row x'.cell), μ'⟩ ∧
        OverwrittenWith T A.arr A.p.S7 μ μ' ∧
        ∀ h < A.p.K0, ∀ r < A.p.N0, CoveredRow A T μ' g h r := by
  have hplaces := C.places
  -- for PosH < K0
  exact (coverLoop (b := tBandBlock A.p) (rounds := A.p.K0)
    (shape := fun z (x : InnerTmp) =>
      locals A g { x.block with h := z } x.row x.cell)
    (fact := fun h μ' => ∀ r < A.p.N0, CoveredRow A T μ' g h r)
    (keep := fun _ _ _ hc hext r hr hrow k hk => (hc r hr hrow k hk).keep hext)
    (round := fun h hh x μ' hext => bandBlock_spec C (same.trans hext.1) hg hh x.block x.row x.cell)
    x.block.h x (hT := by simp [tBandH]; ring_nf; omega)).mono le_rfl
    fun σ' ⟨x', μ', hσ, hfacts⟩ => ⟨⟨_, x'.row, x'.cell⟩, μ', hσ, hfacts⟩

/-- **The loop over `g`** fills the cells of all tuples `(g, h, r, k)` whose row lies in the
matrix. -/
theorem bandGLoop_spec (C : BandCtx lim A μ₀ T) (same : SameOutside μ₀ μ A.arr A.p.S7) (g₀ : ℤ)
    (x : InnerTmp) :
    Ends lim P d bandGLoop ⟨frame (locals A g₀ x.block x.row x.cell), μ⟩ (tBandG A.p)
      fun σ' => OverwrittenWith T A.arr A.p.S7 μ σ'.mem ∧
        ∀ g < A.p.K0, ∀ h < A.p.K0, ∀ r < A.p.N0, CoveredRow A T σ'.mem g h r := by
  have hplaces := C.places
  -- for PosG < K0
  refine (coverLoop (b := tBandH A.p) (rounds := A.p.K0)
    (shape := fun z (x : InnerTmp) => locals A z x.block x.row x.cell)
    (fact := fun g μ' => ∀ h < A.p.K0, ∀ r < A.p.N0, CoveredRow A T μ' g h r)
    (keep := fun _ _ _ hc hext h hh r hr hrow k hk => (hc h hh r hr hrow k hk).keep hext)
    (round := fun g hg x μ' hext => bandHLoop_spec C (same.trans hext.1) hg x)
    g₀ x (hT := by simp [tBandG]; ring_nf; omega)).mono le_rfl ?_
  rintro _ ⟨x', μ', rfl, hfacts⟩
  exact hfacts

end blocks

/-! ## The whole procedure -/

/-- The time of the whole procedure is within the bound that its callers assume. -/
private theorem bandArray_time (p : Par) :
    p.S7 * 13 + 6 + tBandG p ≤ cBandArray * bandArrayShape p := by
  have hD : 1 ≤ p.D := Nat.pow_pos (by omega)
  have hN0 : 1 ≤ p.N0 := N0_pos _ _
  have hK0 : p.K0 ≤ p.K0 * p.K0 := Nat.le_mul_self _
  have hKK : p.K0 * p.K0 ≤ p.K0 * p.K0 * p.N0 := Nat.le_mul_of_pos_right _ hN0
  have hrows : p.K0 * p.K0 * p.N0 ≤ p.K0 * p.K0 * p.N0 * p.D := Nat.le_mul_of_pos_right _ hD
  have htime : tBandG p = 28 * (p.K0 * p.K0 * p.N0 * p.D * p.L) + 44 * (p.K0 * p.K0 * p.N0 * p.D)
      + 24 * (p.K0 * p.K0 * p.N0) + 34 * (p.K0 * p.K0) + 14 * p.K0 + 6 := by
    unfold tBandG tBandH tBandBlock tBandRows tBandRow tBandCol tBandCell
    ring
  have hshape : cBandArray * bandArrayShape p = 120 * p.S7
      + 120 * (p.K0 * p.K0 * p.N0 * p.D * p.L) + 120 * (p.K0 * p.K0 * p.N0 * p.D) + 120 * p.L
      + 120 := by
    unfold cBandArray bandArrayShape Par.KK
    ring
  omega

/-- The arguments of bandArray as a list. -/
abbrev Band.args (A : BandArgs) : List ℤ :=
  [A.p.L, A.p.m, A.p.N, A.p.D, A.p.K0, A.p.N0, A.p.S7, A.β, A.side, A.aA, A.sI, A.sK, A.mask,
    A.dig3, A.dig4, A.arr]

/-- **bandArray** writes the list T to the array and changes nothing else. -/
theorem bandArray_spec (C : BandCtx lim A μ₀ T) :
    Ends lim P d bandArrayBody ⟨frame (args A), μ₀⟩ (cBandArray * bandArrayShape A.p) fun σ' =>
      Seg σ'.mem A.arr T ∧ SameOutside μ₀ σ'.mem A.arr A.p.S7 := by
  have hplaces := C.places
  have htime := bandArray_time A.p
  have hcleared : SameOutside μ₀ (wrote μ₀ A.arr (fun _ => 0) A.p.S7) A.arr A.p.S7 :=
    sameOutside_wrote le_rfl
  -- The array is cleared.
  refine Ends.next _ (Ends.pass (x := Cells) (y := Dest) (dst := A.arr) (n := A.p.S7) (fun _ => 0)
    (fun j _ => by light_side) ?_ C.std.space_le C.space rfl rfl (hT := le_rfl)) (by simp; omega)
  -- The loops over the tuples (g, h, r, k); the ten local variables of the inner loops start at 0.
  rw [update_frame_setLocal, ← frame_append_zeros _ 10]
  refine (bandGLoop_spec C hcleared A.p.S7 ⟨⟨0, 0, 0⟩, ⟨0, 0⟩, ⟨0, 0, 0, 0, 0⟩⟩).mono
    (by simp; omega) ?_
  rintro ⟨_, μ'⟩ ⟨hext, hcov⟩
  dsimp only at hext hcov ⊢
  refine ⟨fun c hc => ?_, hcleared.trans hext.1⟩
  have hc7 : c < A.p.S7 := C.T_len ▸ hc
  rw [← List.getD_eq_getElem T 0 hc]
  -- A cell whose entry is 0 is right, whether it has been overwritten or not.
  have hzero : T.getD c 0 = 0 → μ' (A.arr + c) = T.getD c 0 := fun h0 =>
    (hext.2 c hc7).elim (fun h => by rw [h, wrote_done hc7, h0]) id
  by_cases hx : ∃ g < A.p.K0, ∃ h < A.p.K0, ∃ r < A.p.N0, ∃ k < A.p.D, c = A.code g h r k
  · obtain ⟨g, hg, h, hh, r, hr, k, hk, rfl⟩ := hx
    by_cases hrow : A.rowNo g h r < A.p.N
    · exact hcov g hg h hh r hr hrow k hk
    · exact hzero (by rw [C.entry g hg h hh r hr k hk, if_neg hrow])
  · exact hzero (C.zero c fun g hg h hh r hr k hk hce => hx ⟨g, hg, h, hh, r, hr, k, hk, hce⟩)

/-! ## What the callers assume -/

/-- The arguments of `bandArray` for the row band `β` of `X`, which stands at `aX` row by row. -/
abbrev BandArgs.ofX (p : Par) (β aX mask dig3 dig4 arr : ℕ) : BandArgs :=
  { p := p, β := β, side := 0, aA := aX, sI := p.D, sK := 1, mask := mask, dig3 := dig3,
    dig4 := dig4, arr := arr }

/-- The arguments of `bandArray` for the column band `β` of `Y`, which stands at `aY` row by row. -/
abbrev BandArgs.ofY (p : Par) (β aY mask dig3 dig4 arr : ℕ) : BandArgs :=
  { p := p, β := β, side := 1, aA := aY, sI := 1, sK := p.N, mask := mask, dig3 := dig3,
    dig4 := dig4, arr := arr }

/-- **The specification that the callers of bandArray assume, for a row band of X.** -/
theorem bandArrayL_entry (std : Std lim) (hP : P[pBandArray]? = some bandArrayBody) :
    BandArrayLSpec lim P cBandArray := by
  intro p hmL β aX mask dig3 dig4 arr μ X hsp hX hXle htab hβ d _
  refine ⟨bandArrayBody, hP, bandArray_spec (A := .ofX p β aX mask dig3 dig4 arr)
    { std := std, hmL := hmL, space := hsp, aA_le := hXle, tabs := htab, β_lt := hβ
      T_len := Spec.length_arrL _
      idx := fun row hrow k hk => ?_
      entry := fun g hg h hh r hr k hk => ?_
      zero := fun c hc =>
        Spec.bandArrayL_eq_zero hmL X β c fun g h r k => hc g g.2 h h.2 r r.2 k k.2 }⟩
  · -- The entry (row, k) of X stands at row D + k.
    dsimp only at hrow hk ⊢
    have hroom := Nat.mul_add_le_mul hrow (le_refl p.D)
    omega
  · refine (Spec.bandArrayL_at hmL X β ⟨g, hg⟩ ⟨h, hh⟩ ⟨r, hr⟩ ⟨k, hk⟩).trans ?_
    change padRows X ((BandArgs.ofX p β aX mask dig3 dig4 arr).rowNo g h r) ⟨k, hk⟩ = _
    generalize (BandArgs.ofX p β aX mask dig3 dig4 arr).rowNo g h r = row
    unfold padRows
    by_cases hrow : row < p.N
    · rw [dif_pos hrow, if_pos hrow, ← hX ⟨_, hrow⟩ ⟨k, hk⟩]
      refine congrArg μ ?_
      change aX + row * p.D + k = aX + (row * p.D + k * 1)
      omega
    · rw [dif_neg hrow, if_neg hrow]

/-- **The specification that the callers of bandArray assume, for a column band of Y.** -/
theorem bandArrayR_entry (std : Std lim) (hP : P[pBandArray]? = some bandArrayBody) :
    BandArrayRSpec lim P cBandArray := by
  intro p hmL β aY mask dig3 dig4 arr μ Y hsp hY hYle htab hβ d _
  refine ⟨bandArrayBody, hP, bandArray_spec (A := .ofY p β aY mask dig3 dig4 arr)
    { std := std, hmL := hmL, space := hsp, aA_le := by rwa [Nat.mul_comm], tabs := htab
      β_lt := hβ, T_len := Spec.length_arrR _
      idx := fun row hrow k hk => ?_
      entry := fun g hg h hh r hr k hk => ?_
      zero := fun c hc =>
        Spec.bandArrayR_eq_zero hmL Y β c fun g h r k => hc g g.2 h h.2 r r.2 k k.2 }⟩
  · -- The entry (k, row) of Y stands at k N + row.
    dsimp only at hrow hk ⊢
    have hroom := Nat.mul_add_le_mul hk (le_refl p.N)
    rw [Nat.mul_comm p.N p.D]
    omega
  · refine (Spec.bandArrayR_at hmL Y β ⟨g, hg⟩ ⟨h, hh⟩ ⟨r, hr⟩ ⟨k, hk⟩).trans ?_
    change padCols Y ⟨k, hk⟩ ((BandArgs.ofY p β aY mask dig3 dig4 arr).rowNo g h r) = _
    generalize (BandArgs.ofY p β aY mask dig3 dig4 arr).rowNo g h r = row
    unfold padCols
    by_cases hrow : row < p.N
    · rw [dif_pos hrow, if_pos hrow, ← hY ⟨k, hk⟩ ⟨_, hrow⟩]
      refine congrArg μ ?_
      change aY + k * p.N + row = aY + (row * 1 + k * p.N)
      omega
    · rw [dif_neg hrow, if_neg hrow]

end Light.Sec2

end
end

section

/-!
# Three routines of the library, as their callers see them

The programs for Theorem 5 call their procedures by number, and a caller assumes a specification of
the procedure that does not name its body: PowSpec for the tables of powers, FillSpec for filling a
segment, SqrtSpec for the square root.  Each follows from the specification of the routine in the
library; pow first puts its arguments in the order of the library's routine.
-/

@[expose] public section

namespace Light.Sec2

variable {lim : Limits} {P : Program} {c : ℕ}

/-! ## The tables of powers -/

/-- pow(b, n, dst): the arguments are put in the order of powTable(dst, n + 1, b), whose body
follows.  Local 5 is a temporary. -/
def powBody : Stmt :=
  .set 5 (v 0) ;;
  .set 0 (v 2) ;;
  .set 2 (v 5) ;;
  .set 1 (v 1 +' k 1) ;;
  powTableBody

/-- **pow(b, n, dst)** writes the powers b^0, …, b^n to the cells from dst, within 35 (n + 1) steps.
-/
theorem pow_entry (std : Std lim) (hP : P[pPow]? = some powBody) (hc : 35 ≤ c) :
    PowSpec lim P c := by
  intro b n dst μ hdst1 hdst hb hpow d _
  have hw := std.space_le
  have h100 := std.const_le
  refine .mono_const (.of_body hP ?_) hc
  -- The arguments b, n, dst become dst, n + 1, b.
  light_set b
  light_set dst
  light_set b
  light_set (n + 1 : ℕ)
  refine (powTable_ends (dst := dst) (L := n + 1) (b := b) 0 0 [b] hw hdst fun j hj => ?_).mono
    (by simp [powTableTime]; omega) fun _ h => h
  exact le_trans (by exact_mod_cast Nat.pow_le_pow_right hb hj) hpow

/-! ## Filling a segment -/

/-- **fill(dst, n, x)** writes x to the n cells from dst, within 13 (n + 1) steps. -/
theorem fill_entry (std : Std lim) (hP : P[pFill]? = some fillBody) (hc : 13 ≤ c) :
    FillSpec lim P c :=
  fun _ _ _ _ hdst _ _ _ =>
    ((fill_meets hP std.space_le hdst).mono_time (by simp; omega)).mono_const hc

/-! ## The square root -/

/-- **sqrt(K)** returns ⌊√K⌋, within 18 (⌊√K⌋ + 1) steps. -/
theorem sqrt_entry (hP : P[pSqrt]? = some sqrtBody) (hc : 18 ≤ c) : SqrtSpec lim P c :=
  fun _ μ hw _ _ =>
    ((sqrt_meets hP μ (by push_cast at hw ⊢; omega)).mono_time (by simp; omega)).mono_const hc

end Light.Sec2

end
end

section

/-!
# Restricting an array on a set of codes to a subset (step (4) of Pruned, Section 2.4.2)

pick walks once through an increasing list of codes (big), which has a value for each of its codes,
and through an increasing list of some of these codes (small).  It writes the values of the codes of
the second list, or adds them to what is there.

* The lists.  `PickInv` says where the walk stands.  If the two heads agree, the value is taken and
  both lists advance (`PickInv.hit`); if not, the head of the large list is skipped
  (`PickInv.miss`).
* The memory.  `PickMem` says which cells of the destination are finished; `PickMem.write` finishes
  one more.
* The program.  `pickTake_ends` treats the round in which a value is taken, `pickBody_ends` the
  loop, for both modes.  `pickSet_entry` and `pickAdd_entry` are the results for the callers: a call
  of procedure `pPick` does what `PickSetSpec` (writing) or `PickAddSpec` (adding) says, in at most
  `cPick` steps for each entry of the two lists.
-/

@[expose] public section

namespace Light.Sec2

open ThreeSumApsp

/-! ## The program -/

namespace PickLocal

/-- The small list. -/
abbrev PSUB : ℕ := 0
/-- The length of the small list. -/
abbrev NSUB : ℕ := 1
/-- The large list. -/
abbrev PU : ℕ := 2
/-- The values of the codes of the large list. -/
abbrev PVAL : ℕ := 4
/-- The destination. -/
abbrev PDST : ℕ := 5
/-- The mode: 0 for writing, otherwise adding. -/
abbrev ADD : ℕ := 6
/-- The position i in the small list. -/
abbrev CI : ℕ := 7
/-- The position j in the large list. -/
abbrev CJ : ℕ := 8

end PickLocal

open PickLocal

/-- The two heads agree: the value is written or added, and both lists advance. -/
def pickTake : Stmt :=
  .ite (v ADD =' k 0)
    (.store (v PDST +' v CI) (M (v PVAL +' v CJ)))
    (.store (v PDST +' v CI) (M (v PDST +' v CI) +' M (v PVAL +' v CJ))) ;;
  .set CI (v CI +' k 1) ;;
  .set CJ (v CJ +' k 1)

/-- pick(pSub, nSub, pU, nU, pVal, pDst, add).  The length nU of the large list, local 3, is not
read: the large list cannot end before the small one. -/
def pickBody : Stmt :=
  .set CI (k 0) ;;
  .set CJ (k 0) ;;
  .while (v CI <' v NSUB) (
    .ite (M (v PU +' v CJ) =' M (v PSUB +' v CI)) pickTake (.set CJ (v CJ +' k 1)))

/-- The constant of the running time. -/
def cPick : ℕ := 40

/-! ## The lists -/

section Lists

variable {big small : List ℕ} {vals : List ℤ} {i j : ℕ}

/-- The state of the walk: position i in the small list, position j in the large one. -/
structure PickInv (big : List ℕ) (vals : List ℤ) (small : List ℕ) (i j : ℕ) : Prop where
  i_le : i ≤ small.length
  j_le : j ≤ big.length
  sub : ∀ x ∈ small.drop i, x ∈ big.drop j
  eq : Spec.restrictList (big.drop j) (vals.drop j) (small.drop i)
    = (Spec.restrictList big vals small).drop i

/-- Before the walk. -/
theorem PickInv.zero (h : ∀ x ∈ small, x ∈ big) : PickInv big vals small 0 0 :=
  ⟨Nat.zero_le _, Nat.zero_le _, by simpa using h, by simp⟩

/-- As long as the small list is not exhausted, neither is the large one. -/
theorem PickInv.lt (h : PickInv big vals small i j) (hi : i < small.length) : j < big.length := by
  have hmem := h.sub small[i] (by rw [List.drop_eq_getElem_cons hi]; exact List.mem_cons_self)
  by_contra hj
  rw [List.drop_eq_nil_of_le (by omega)] at hmem
  simp at hmem

/-- The two heads agree: the value is taken. -/
theorem PickInv.hit (h : PickInv big vals small i j) (hlen : vals.length = big.length)
    (hs : small.Pairwise (· < ·)) (hi : i < small.length) (hj : j < big.length)
    (hb : big[j] = small[i]) :
    PickInv big vals small (i + 1) (j + 1) ∧ i < (Spec.restrictList big vals small).length ∧
      (Spec.restrictList big vals small).getD i 0 = vals.getD j 0 := by
  have hjv : j < vals.length := by omega
  have hsmall := List.drop_eq_getElem_cons hi
  have hbig := List.drop_eq_getElem_cons hj
  have heq := h.eq
  rw [hsmall, hbig, List.drop_eq_getElem_cons hjv, Spec.restrictList, if_pos hb] at heq
  have hip : i < (Spec.restrictList big vals small).length := by
    by_contra hc
    rw [List.drop_eq_nil_of_le (show (Spec.restrictList big vals small).length ≤ i by omega)]
      at heq
    simp at heq
  rw [List.drop_eq_getElem_cons hip] at heq
  obtain ⟨hhead, htail⟩ := List.cons.inj heq
  refine ⟨⟨hi, hj, fun x hx => ?_, htail⟩, hip, ?_⟩
  · -- A later number of the small list is larger than the common head.
    have hx' : x ∈ big.drop j := h.sub x (by rw [hsmall]; exact List.mem_cons_of_mem _ hx)
    have hsorted : (small.drop i).Pairwise (· < ·) := hs.sublist (List.drop_sublist _ _)
    rw [hsmall] at hsorted
    have hlt := (List.pairwise_cons.1 hsorted).1 x hx
    rw [hbig] at hx'
    exact (List.mem_cons.1 hx').resolve_left (by omega)
  · rw [List.getD_eq_getElem _ _ hip, List.getD_eq_getElem _ _ hjv, hhead]

/-- The two heads differ: the head of the large list is skipped. -/
theorem PickInv.miss (h : PickInv big vals small i j) (hlen : vals.length = big.length)
    (hbs : big.Pairwise (· < ·)) (hs : small.Pairwise (· < ·)) (hi : i < small.length)
    (hj : j < big.length) (hb : big[j] ≠ small[i]) : PickInv big vals small i (j + 1) := by
  have hjv : j < vals.length := by omega
  have hsmall := List.drop_eq_getElem_cons hi
  have hbig := List.drop_eq_getElem_cons hj
  have heq := h.eq
  rw [hsmall, hbig, List.drop_eq_getElem_cons hjv, Spec.restrictList, if_neg hb, ← hsmall] at heq
  have hbsorted : (big.drop j).Pairwise (· < ·) := hbs.sublist (List.drop_sublist _ _)
  have hssorted : (small.drop i).Pairwise (· < ·) := hs.sublist (List.drop_sublist _ _)
  rw [hbig] at hbsorted
  rw [hsmall] at hssorted
  -- The head of the small list comes later in the large list, so it is larger than the head there.
  have hhead : small[i] ∈ big.drop (j + 1) := by
    have hmem := h.sub small[i] (by rw [hsmall]; exact List.mem_cons_self)
    rw [hbig] at hmem
    exact (List.mem_cons.1 hmem).resolve_left fun hx => hb hx.symm
  have hlt : big[j] < small[i] := (List.pairwise_cons.1 hbsorted).1 _ hhead
  refine ⟨h.i_le, hj, fun x hx => ?_, heq⟩
  have hx' := h.sub x hx
  rw [hbig] at hx'
  refine (List.mem_cons.1 hx').resolve_left fun hxb => ?_
  rw [hsmall] at hx
  rcases List.mem_cons.1 hx with hxs | hxs
  · omega
  · have := (List.pairwise_cons.1 hssorted).1 x hxs
    omega

/-- pick gives at most one value for each number of the small list. -/
theorem length_restrictList_le : ∀ (big : List ℕ) (vals : List ℤ) (small : List ℕ),
    (Spec.restrictList big vals small).length ≤ small.length
  | [], _, _ => by simp [Spec.restrictList]
  | _ :: _, [], _ => by simp [Spec.restrictList]
  | _ :: _, _ :: _, [] => by simp [Spec.restrictList]
  | b :: bs, a :: as, s :: ss => by
    rw [Spec.restrictList]
    split_ifs
    · have := length_restrictList_le bs as ss
      simp only [List.length_cons]
      omega
    · exact length_restrictList_le bs as (s :: ss)

end Lists

/-! ## The memory -/

variable {lim : Limits} {P : Program} {d pDst add i j n : ℕ} {res : List ℤ} {μ μ' : ℕ → ℤ}
  {x : PickArgs}

/-- What cell i of the destination holds in the end: entry i of the list res, added to what the cell
held if add is not 0. -/
def pickTarget (add : ℕ) (μ : ℕ → ℤ) (pDst : ℕ) (res : List ℤ) (i : ℕ) : ℤ :=
  (if add = 0 then 0 else μ (pDst + i)) + res.getD i 0

/-- The first i of the n cells of the destination are finished, and nothing else has changed. -/
structure PickMem (add : ℕ) (μ μ' : ℕ → ℤ) (pDst n : ℕ) (res : List ℤ) (i : ℕ) : Prop where
  done : ∀ i' < i, μ' (pDst + i') = pickTarget add μ pDst res i'
  todo : ∀ i', i ≤ i' → μ' (pDst + i') = μ (pDst + i')
  rest : SameOutside μ μ' pDst n

/-- One more cell is finished. -/
theorem PickMem.write (h : PickMem add μ μ' pDst n res i) (hi : i < n) :
    PickMem add μ (Function.update μ' (pDst + i) (pickTarget add μ pDst res i)) pDst n res
      (i + 1) := by
  refine ⟨fun i' hi' => ?_, fun i' hi' => ?_, h.rest.update ⟨by omega, by omega⟩ _⟩
  · rcases Nat.lt_succ_iff_lt_or_eq.1 hi' with hlt | rfl
    · rw [Function.update_of_ne (by omega)]
      exact h.done i' hlt
    · exact Function.update_self _ _ _
  · rw [Function.update_of_ne (by omega)]
    exact h.todo i' (by omega)

/-- The small list lies above the destination, so it can be read at any time. -/
theorem PickPre.readSub (pl : PickPre lim μ x)
    (mem : PickMem add μ μ' x.pDst x.small.length res i) (hi : i < x.small.length) :
    μ' (x.pSub + i) = (x.small[i] : ℕ) := by
  have := pl.dst_sub
  exact (mem.rest _ (Or.inr (by omega))).trans (pl.small.getElem hi)

/-- The large list lies above the destination, so it can be read at any time. -/
theorem PickPre.readBig (pl : PickPre lim μ x)
    (mem : PickMem add μ μ' x.pDst x.small.length res i) (hj : j < x.big.length) :
    μ' (x.pU + j) = (x.big[j] : ℕ) := by
  have := pl.dst_big
  exact (mem.rest _ (Or.inr (by omega))).trans (pl.big.getElem hj)

/-- The values lie above the destination, so they can be read at any time. -/
theorem PickPre.readVal (pl : PickPre lim μ x)
    (mem : PickMem add μ μ' x.pDst x.small.length res i) (hj : j < x.big.length) :
    μ' (x.pVal + j) = x.values.getD j 0 := by
  have := pl.dst_val
  have hjv : j < x.values.length := pl.len ▸ hj
  rw [mem.rest _ (Or.inr (by omega)), pl.values j hjv, List.getD_eq_getElem _ _ hjv]

/-! ## The walk -/

/-- The state of the loop. -/
abbrev pickState (x : PickArgs) (add i j : ℕ) (μ' : ℕ → ℤ) : State :=
  ⟨frame (x.vals add ++ [(i : ℤ), (j : ℤ)]), μ'⟩

/-- The invariant of the loop. -/
def PickLoop (x : PickArgs) (add : ℕ) (μ : ℕ → ℤ) (σ : State) : Prop :=
  ∃ (i j : ℕ) (μ' : ℕ → ℤ), σ = pickState x add i j μ' ∧
    PickInv x.big x.values x.small i j ∧
    PickMem add μ μ' x.pDst x.small.length (Spec.restrictList x.big x.values x.small) i

/-- What is left of the large list. -/
def pickRest (big : List ℕ) (σ : State) : ℕ := big.length - (σ.loc CJ).toNat

/-- What a round that starts in σ achieves: the invariant holds again, and less is left. -/
def PickNext (x : PickArgs) (add : ℕ) (μ : ℕ → ℤ) (σ σ' : State) : Prop :=
  PickLoop x add μ σ' ∧ pickRest x.big σ' < pickRest x.big σ

/-- The sums that are formed in the mode that adds fit in a word. -/
def PickFits (lim : Limits) (add : ℕ) (μ : ℕ → ℤ) (pDst : ℕ) (res : List ℤ) : Prop :=
  add ≠ 0 → ∀ i < res.length, |μ (pDst + i) + res.getD i 0| ≤ lim.word

/-- The round in which the two heads agree. -/
theorem pickTake_ends (std : Std lim) (pl : PickPre lim μ x)
    (hfits : PickFits lim add μ x.pDst (Spec.restrictList x.big x.values x.small))
    (inv : PickInv x.big x.values x.small i j)
    (mem : PickMem add μ μ' x.pDst x.small.length (Spec.restrictList x.big x.values x.small) i)
    (hi : i < x.small.length) (hb : x.big[j]'(inv.lt hi) = x.small[i]) :
    Ends lim P d pickTake (pickState x add i j μ') 25
      (PickNext x add μ
        (pickState x add i j μ')) := by
  light_facts std pl
  have hj := inv.lt hi
  have hreadV := pl.readVal mem hj
  have hreadD : μ' (x.pDst + i) = μ (x.pDst + i) := mem.todo i le_rfl
  obtain ⟨inv', hip, hval⟩ := inv.hit pl.len pl.small_sorted hi hj hb
  -- i := i + 1; j := j + 1
  have htail : Ends lim P d (.set CI (v CI +' k 1) ;; .set CJ (v CJ +' k 1))
      (pickState x add i j (Function.update μ' (x.pDst + i)
        (pickTarget add μ x.pDst (Spec.restrictList x.big x.values x.small) i))) 8
      (PickNext x add μ
        (pickState x add i j μ')) := by
    refine Ends.setToThen (i + 1 : ℕ) ?_
    refine Ends.setTo (j + 1 : ℕ) ?_
    exact ⟨⟨i + 1, j + 1, _, rfl, inv', mem.write hi⟩, by simp [pickRest]; omega⟩
  unfold pickTake
  -- if add = 0
  refine Ends.iteThen (fun h0 => ?_) (fun h0 => ?_)
  · replace h0 : add = 0 := by simpa using h0
    rw [pickTarget, if_pos h0, zero_add, hval] at htail
    -- dst[i] := val[j]
    light_store (x.pDst + i) (x.values.getD j 0) using hreadV
    exact htail.mono (by light_time) fun _ h => h
  · replace h0 : add ≠ 0 := by simpa using h0
    obtain ⟨hlow, hhigh⟩ := abs_le.mp (hfits h0 i hip)
    rw [pickTarget, if_neg h0, hval] at htail
    simp only [hval, List.getD_eq_getElem?_getD] at hlow hhigh
    -- dst[i] := dst[i] + val[j]
    light_store (x.pDst + i) (μ (x.pDst + i) + x.values.getD j 0) using hreadV, hreadD
    exact htail.mono (by light_time) fun _ h => h

/-- **The walk**, for both modes. -/
theorem pickBody_ends (std : Std lim) (pl : PickPre lim μ x)
    (add : ℕ) (hfits : PickFits lim add μ x.pDst (Spec.restrictList x.big x.values x.small)) :
    Ends lim P d pickBody ⟨frame (x.vals add), μ⟩
      (39 * x.big.length + 8) fun σ' =>
        (∀ i < x.small.length, σ'.mem (x.pDst + i)
          = pickTarget add μ x.pDst (Spec.restrictList x.big x.values x.small) i) ∧
        SameOutside μ σ'.mem x.pDst x.small.length := by
  light_facts std pl
  unfold pickBody
  -- i := 0; j := 0
  light_set (0 : ℕ)
  light_set (0 : ℕ)
  -- while i < nSub
  refine Ends.whileVariant (PickLoop x add μ) (pickRest x.big) 35
    ?start (fun _ _ => ⟨trivial, trivial⟩) ?round ?done (by simp [pickRest]; omega)
  case start =>
    exact ⟨0, 0, μ, rfl, PickInv.zero pl.sub, fun _ h => absurd h (by omega), fun _ _ => rfl,
      .refl⟩
  case round =>
    rintro _ ⟨i, j, μ', rfl, inv, mem⟩ hi
    replace hi : i < x.small.length := by simpa using hi
    have hj := inv.lt hi
    have hreadS := pl.readSub mem hi
    have hreadU := pl.readBig mem hj
    -- if big[j] = small[i]
    refine Ends.iteLast (fun hb => ?_) (fun hb => ?_) (by light_side)
    · exact pickTake_ends std pl hfits inv mem hi (by simpa [hreadS, hreadU] using hb)
    · replace hb : x.big[j] ≠ x.small[i] := by simpa [hreadS, hreadU] using hb
      -- j := j + 1
      light_set (j + 1 : ℕ)
      exact ⟨⟨i, j + 1, μ', rfl,
        inv.miss pl.len pl.big_sorted pl.small_sorted hi hj hb, mem⟩, by simp [pickRest]; omega⟩
  case done =>
    rintro _ ⟨i, j, μ', rfl, inv, mem⟩ hi
    replace hi : ¬ i < x.small.length := by simpa using hi
    exact ⟨fun i' hi' => mem.done i' (by omega), mem.rest⟩

/-! ## The two results for the callers -/

/-- **pick, writing**: a call with add = 0 writes the values of the codes of the small list to pDst
and changes no other cell, in at most cPick (small.length + big.length + 1) steps. -/
theorem pickSet_entry (std : Std lim) (hP : P[pPick]? = some pickBody) {c : ℕ} (hc : cPick ≤ c) :
    PickSetSpec lim P c := by
  intro x μ pl d _
  refine .mono_const (.of_body hP
    ((pickBody_ends std pl 0 fun h => absurd rfl h).mono (by unfold cPick; omega) ?_)) hc
  rintro σ' ⟨hcells, hrest⟩
  refine ⟨fun i hi => ?_, hrest⟩
  rw [hcells i (lt_of_lt_of_le hi (length_restrictList_le _ _ _)), pickTarget, if_pos rfl, zero_add,
    List.getD_eq_getElem _ _ hi]

/-- **pick, adding**: a call with add = 1 adds the values of the codes of the small list to the
cells from pDst on and changes no other cell, in at most cPick (small.length + big.length + 1)
steps. -/
theorem pickAdd_entry (std : Std lim) (hP : P[pPick]? = some pickBody) {c : ℕ} (hc : cPick ≤ c) :
    PickAddSpec lim P c := by
  intro x acc μ pl hacc hlen hword d _
  have hle := length_restrictList_le x.big x.values x.small
  refine .mono_const (.of_body hP
    ((pickBody_ends std pl 1 fun _ i hi => ?_).mono (by unfold cPick; omega) ?_)) hc
  · have hia : i < acc.length := by omega
    have hsum := hword _ (List.getElem_mem (l := List.zipWith (· + ·) acc _) (n := i)
      (by simp; omega))
    rwa [List.getElem_zipWith, ← hacc i hia, ← List.getD_eq_getElem _ 0 hi] at hsum
  · rintro σ' ⟨hcells, hrest⟩
    refine ⟨fun i hi => ?_, hrest⟩
    have hi' : i < acc.length ∧ i < (Spec.restrictList x.big x.values x.small).length := by
      simpa using hi
    rw [hcells i (by omega), pickTarget, if_neg (by omega), List.getElem_zipWith, hacc i hi'.1,
      List.getD_eq_getElem _ _ hi'.2]

end Light.Sec2

end
end

section

/-!
# Cutting an increasing list of codes into its ten slices (step (2) of Pruned, Section 2.4.2)

segBounds goes once through an increasing list of codes of n + 1 digits.  The codes with first digit
z are consecutive; it notes where they start, and writes every code without its first digit.

* The list.  `SegInv` says where the pass stands: i codes are copied, z is the current first digit,
  and lo = z 10^n.  A code below lo + 10^n is copied (`SegInv.copy`); otherwise the pass goes on to
  the next first digit (`SegInv.advance`), and the position reached is the start of the next slice
  (`SegInv.segStart_succ`).
* The memory.  `SegMem` says what has been written, `SegMem.copy` and `SegMem.advance` what a round
  adds, and `SegMem.slices` that in the end the ten slices stand in the memory.
* The program.  `segCopy_ends` and `segAdvance_ends` treat the two kinds of rounds, and
  `segBounds_entry` the loop.  The result: a call takes at most `cSegBounds` steps for each code and
  each of the eleven bounds; afterwards the cells bnd to bnd + 10 hold the starts of the slices, the
  slice at z stands at bnd + 11 + segStart n codes z, and no other cell has changed.
-/

@[expose] public section

namespace Light.Sec2

open ThreeSumApsp

/-! ## The program -/

namespace SegLocal

/-- The list of the codes. -/
abbrev PL : ℕ := 0
/-- The length of the list. -/
abbrev LEN : ℕ := 1
/-- 10^n. -/
abbrev PW : ℕ := 2
/-- Where the bounds are written; the codes without first digits follow 11 cells later. -/
abbrev BND : ℕ := 3
/-- The position i in the list. -/
abbrev CI : ℕ := 4
/-- The first digit z. -/
abbrev CZ : ℕ := 5
/-- z 10^n. -/
abbrev LO : ℕ := 6
/-- (z + 1) 10^n. -/
abbrev HI : ℕ := 7

end SegLocal

open SegLocal

/-- The code at position i has first digit z: it is written without that digit. -/
def segCopy : Stmt :=
  .store (v BND +' k 11 +' v CI) (M (v PL +' v CI) -' v LO) ;; .set CI (v CI +' k 1)

/-- The next first digit: z := z + 1, the position reached is noted at bnd + z, and the two
thresholds move up. -/
def segAdvance : Stmt :=
  .set CZ (v CZ +' k 1) ;;
  .store (v BND +' v CZ) (v CI) ;;
  .set LO (v HI) ;;
  .set HI (v HI +' v PW)

/-- segBounds(l, len, pw, bnd). -/
def segBoundsBody : Stmt :=
  .set CI (k 0) ;;
  .set CZ (k 0) ;;
  .set LO (k 0) ;;
  .set HI (v PW) ;;
  .store (v BND) (k 0) ;;
  .while (v CZ <' k 10) (
    .ite (v CI <' v LEN)
      (.ite (M (v PL +' v CI) <' v HI) segCopy segAdvance)
      segAdvance)

/-- The constant of the running time: a call takes at most cSegBounds (codes.length + 11) steps. -/
def cSegBounds : ℕ := 32

/-! ## The list -/

/-- The number of codes below a, for a list in which the codes below a come first. -/
theorem length_takeWhile_lt_eq {l : List ℕ} {a i : ℕ} (hi : i ≤ l.length)
    (hbelow : ∀ i' < i, l.getD i' 0 < a) (habove : ∀ i', i ≤ i' → i' < l.length → a ≤ l.getD i' 0) :
    (l.takeWhile fun c => c < a).length = i := by
  have htake : ∀ x ∈ l.take i, (decide (x < a)) = true := by
    intro x hx
    obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hx
    have ht' : t < i := by simp at ht; omega
    have hlt := hbelow t ht'
    rw [List.getD_eq_getElem _ _ (by omega)] at hlt
    simpa [List.getElem_take] using hlt
  have hdrop : (l.drop i).takeWhile (fun c => decide (c < a)) = [] := by
    rcases Nat.lt_or_ge i l.length with hlt | hge
    · have hle := habove i le_rfl hlt
      rw [List.getD_eq_getElem _ _ hlt] at hle
      rw [List.drop_eq_getElem_cons hlt, List.takeWhile_cons_of_neg (by simpa using hle)]
    · rw [List.drop_eq_nil_of_le hge]
      rfl
  rw [← List.take_append_drop i l, List.takeWhile_append_of_pos htake, hdrop, List.append_nil,
    List.length_take]
  omega

/-- The start of the slice at z is the number of codes below z 10^n. -/
theorem segStart_eq_length_takeWhile {n : ℕ} {l : List ℕ} (h : l.Pairwise (· < ·)) (z : ℕ) :
    segStart n l z = (l.takeWhile fun c => c < z * 10 ^ n).length := by
  rw [← Spec.flatMap_sliceList_eq_takeWhile h z, List.length_flatMap, segStart]
  congr 1
  exact List.map_congr_left fun t _ => by simp

/-- The codes of the slice at z, in the list. -/
theorem getD_segStart_add {n : ℕ} {l : List ℕ} (h : l.Pairwise (· < ·)) (z t : ℕ)
    (ht : t < (Spec.sliceList n z l).length) :
    segStart n l z + t < l.length ∧
      l.getD (segStart n l z + t) 0 = z * 10 ^ n + (Spec.sliceList n z l).getD t 0 ∧
      (Spec.sliceList n z l).getD t 0 < 10 ^ n := by
  -- The codes below (z + 1) 10^n are those below z 10^n, followed by the slice at z.
  have hsplit := Spec.flatMap_sliceList_eq_takeWhile (n := n) h (z + 1)
  rw [List.range_succ, List.flatMap_append, Spec.flatMap_sliceList_eq_takeWhile h z] at hsplit
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at hsplit
  have hstart := segStart_eq_length_takeWhile (n := n) h z
  have hprefix : (l.takeWhile fun c => c < (z + 1) * 10 ^ n) <+: l := List.takeWhile_prefix _
  have hpos : segStart n l z + t < (l.takeWhile fun c => c < (z + 1) * 10 ^ n).length := by
    rw [← hsplit, List.length_append, List.length_map, ← hstart]
    omega
  have hl : segStart n l z + t < l.length := hpos.trans_le hprefix.length_le
  have hmem : (Spec.sliceList n z l).getD t 0 ∈ Spec.sliceList n z l := by
    rw [List.getD_eq_getElem _ _ ht]
    exact List.getElem_mem ht
  refine ⟨hl, ?_, ((Spec.mem_sliceList h).1 hmem).1⟩
  rw [List.getD_eq_getElem _ _ hl, List.getD_eq_getElem _ _ ht, ← hprefix.getElem hpos]
  simp only [← hsplit]
  rw [List.getElem_append_right (by rw [← hstart]; omega)]
  simp [← hstart]

/-- A code between z pw and (z + 1) pw, without its first digit. -/
theorem mod_eq_sub_mul_of_lt {c z pw : ℕ} (hge : z * pw ≤ c) (hlt : c < (z + 1) * pw) :
    c % pw = c - z * pw := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hge
  rw [Nat.add_mul, Nat.one_mul] at hlt
  rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega), Nat.add_sub_cancel_left]

variable {n pw l bnd i z lo : ℕ} {codes : List ℕ} {μ μ' : ℕ → ℤ}

/-- Where the pass stands: the first i codes are below lo + pw, the others are at least
lo = z pw. -/
structure SegInv (pw : ℕ) (codes : List ℕ) (i z lo : ℕ) : Prop where
  i_le : i ≤ codes.length
  hz : z ≤ 10
  lo_eq : lo = z * pw
  below : ∀ i' < i, codes.getD i' 0 < lo + pw
  above : ∀ i', i ≤ i' → i' < codes.length → lo ≤ codes.getD i' 0

/-- The code at position i has first digit z. -/
theorem SegInv.copy (h : SegInv pw codes i z lo) (hi : i < codes.length)
    (hlt : codes.getD i 0 < lo + pw) : SegInv pw codes (i + 1) z lo := by
  refine ⟨hi, h.hz, h.lo_eq, fun i' hi' => ?_, fun i' h₁ h₂ => h.above i' (by omega) h₂⟩
  rcases Nat.lt_succ_iff_lt_or_eq.1 hi' with hlt' | rfl
  · exact h.below i' hlt'
  · exact hlt

/-- No code that is left has first digit z. -/
theorem SegInv.advance (h : SegInv pw codes i z lo) (hz : z < 10)
    (hge : ∀ i', i ≤ i' → i' < codes.length → lo + pw ≤ codes.getD i' 0) :
    SegInv pw codes i (z + 1) (lo + pw) :=
  ⟨h.i_le, hz, by rw [h.lo_eq, Nat.succ_mul], fun i' hi' => by have := h.below i' hi'; omega, hge⟩

/-- Then the position reached is the start of the slice at z + 1. -/
theorem SegInv.segStart_succ (h : SegInv (10 ^ n) codes i z lo) (hsort : codes.Pairwise (· < ·))
    (hge : ∀ i', i ≤ i' → i' < codes.length → lo + 10 ^ n ≤ codes.getD i' 0) :
    segStart n codes (z + 1) = i := by
  rw [segStart_eq_length_takeWhile hsort, Nat.succ_mul, ← h.lo_eq]
  exact length_takeWhile_lt_eq h.i_le h.below hge

/-- The code at position i without its first digit. -/
theorem SegInv.mod_eq (h : SegInv pw codes i z lo) (hi : i < codes.length)
    (hlt : codes.getD i 0 < lo + pw) : codes.getD i 0 % pw + lo = codes.getD i 0 := by
  have hge := h.above i le_rfl hi
  rw [mod_eq_sub_mul_of_lt (z := z) (by rw [← h.lo_eq]; exact hge)
    (by rw [Nat.succ_mul, ← h.lo_eq]; exact hlt), ← h.lo_eq]
  omega

/-! ## The memory -/

/-- What has been written: the starts of the slices up to z, and the first i codes without their
first digits. -/
structure SegMem (n bnd : ℕ) (codes : List ℕ) (μ μ' : ℕ → ℤ) (i z : ℕ) : Prop where
  bounds : ∀ t ≤ z, μ' (bnd + t) = segStart n codes t
  copied : ∀ i' < i, μ' (bnd + 11 + i') = ((codes.getD i' 0 % 10 ^ n : ℕ) : ℤ)
  rest : SameOutside μ μ' bnd (11 + codes.length)

/-- One more code is copied. -/
theorem SegMem.copy (m : SegMem n bnd codes μ μ' i z) (hi : i < codes.length) (hz : z ≤ 10) :
    SegMem n bnd codes μ
      (Function.update μ' (bnd + 11 + i) ((codes.getD i 0 % 10 ^ n : ℕ) : ℤ)) (i + 1) z := by
  refine ⟨fun t ht => ?_, fun i' hi' => ?_, m.rest.update ⟨by omega, by omega⟩ _⟩
  · rw [Function.update_of_ne (by omega)]
    exact m.bounds t ht
  · rcases Nat.lt_succ_iff_lt_or_eq.1 hi' with hlt | rfl
    · rw [Function.update_of_ne (by omega)]
      exact m.copied i' hlt
    · exact Function.update_self _ _ _

/-- The start of the next slice is noted. -/
theorem SegMem.advance (m : SegMem n bnd codes μ μ' i z) (hz : z < 10)
    (hstart : segStart n codes (z + 1) = i) :
    SegMem n bnd codes μ (Function.update μ' (bnd + (z + 1)) (i : ℤ)) i (z + 1) := by
  refine ⟨fun t ht => ?_, fun i' hi' => ?_, m.rest.update ⟨by omega, by omega⟩ _⟩
  · rcases Nat.lt_succ_iff_lt_or_eq.1 (Nat.lt_succ_of_le ht) with hlt | rfl
    · rw [Function.update_of_ne (by omega)]
      exact m.bounds t (by omega)
    · rw [Function.update_self, hstart]
  · rw [Function.update_of_ne (by omega)]
    exact m.copied i' hi'

/-- When all codes are copied, the slice at z stands at the start of that slice. -/
theorem SegMem.slices (m : SegMem n bnd codes μ μ' codes.length 10)
    (hsort : codes.Pairwise (· < ·)) (z : ℕ) :
    SegN μ' (bnd + 11 + segStart n codes z) (Spec.sliceList n z codes) := by
  intro t ht
  have ht' : t < (Spec.sliceList n z codes).length := by simpa using ht
  obtain ⟨hpos, hcode, hlt⟩ := getD_segStart_add hsort z t ht'
  have hcell := m.copied _ hpos
  rw [hcode, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hlt, ← Nat.add_assoc] at hcell
  rw [hcell, List.getElem_map, List.getD_eq_getElem _ _ ht']

/-! ## The pass -/

variable {lim : Limits} {P : Program} {d : ℕ}

/-- What segBounds assumes. -/
structure SegPre (lim : Limits) (n l bnd : ℕ) (codes : List ℕ) (μ : ℕ → ℤ) : Prop where
  list : SegN μ l codes
  sorted : codes.Pairwise (· < ·)
  lt : ∀ x ∈ codes, x < 10 ^ (n + 1)
  below : l + codes.length ≤ bnd
  room : bnd + (11 + codes.length) ≤ lim.space
  word : ((100 * 10 ^ n : ℕ) : ℤ) ≤ lim.word

/-- The state of the loop. -/
abbrev segState (n l bnd : ℕ) (codes : List ℕ) (i z lo : ℕ) (μ' : ℕ → ℤ) : State :=
  ⟨frame [l, codes.length, (10 ^ n : ℕ), bnd, i, z, lo, (lo + 10 ^ n : ℕ)], μ'⟩

/-- The invariant of the loop. -/
def SegLoop (n l bnd : ℕ) (codes : List ℕ) (μ : ℕ → ℤ) (σ : State) : Prop :=
  ∃ (i z lo : ℕ) (μ' : ℕ → ℤ), σ = segState n l bnd codes i z lo μ' ∧
    SegInv (10 ^ n) codes i z lo ∧ SegMem n bnd codes μ μ' i z

/-- The codes and the first digits that are left. -/
def segRest (codes : List ℕ) (σ : State) : ℕ :=
  (codes.length - (σ.loc CI).toNat) + (10 - (σ.loc CZ).toNat)

/-- What a round that starts in σ achieves: the invariant holds again, and less is left. -/
def SegNext (n l bnd : ℕ) (codes : List ℕ) (μ : ℕ → ℤ) (σ σ' : State) : Prop :=
  SegLoop n l bnd codes μ σ' ∧ segRest codes σ' < segRest codes σ

/-- The list lies below what is written, so it can be read at any time. -/
theorem SegPre.read (pre : SegPre lim n l bnd codes μ) (m : SegMem n bnd codes μ μ' i z)
    (hi : i < codes.length) : μ' (l + i) = (codes.getD i 0 : ℕ) := by
  have := pre.below
  exact (m.rest _ (Or.inl (by omega))).trans (pre.list.read hi)

/-- The list increases. -/
theorem SegPre.mono (pre : SegPre lim n l bnd codes μ) {i i' : ℕ} (h₁ : i ≤ i')
    (h₂ : i' < codes.length) : codes.getD i 0 ≤ codes.getD i' 0 := by
  rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ h₂]
  rcases Nat.eq_or_lt_of_le h₁ with rfl | hlt
  · exact le_rfl
  · exact (List.pairwise_iff_getElem.1 pre.sorted i i' (by omega) h₂ hlt).le

/-- No code has first digit 10, so at z = 10 all codes are copied. -/
theorem SegPre.all_copied (pre : SegPre lim n l bnd codes μ)
    (inv : SegInv (10 ^ n) codes i 10 lo) : i = codes.length := by
  by_contra hne
  have hi : i < codes.length := lt_of_le_of_ne inv.i_le hne
  have hge := inv.above i le_rfl hi
  have hlt := pre.lt _ (List.getElem_mem hi)
  rw [List.getD_eq_getElem _ _ hi, inv.lo_eq] at hge
  rw [pow_succ'] at hlt
  omega

/-- lo = z 10^n is at most 10 · 10^n. -/
theorem SegInv.lo_le (h : SegInv pw codes i z lo) : lo ≤ 10 * pw :=
  h.lo_eq ▸ Nat.mul_le_mul_right _ h.hz

/-- The round in which a code is copied. -/
theorem segCopy_ends (std : Std lim) (pre : SegPre lim n l bnd codes μ)
    (inv : SegInv (10 ^ n) codes i z lo) (m : SegMem n bnd codes μ μ' i z) (hi : i < codes.length)
    (hlt : codes.getD i 0 < lo + 10 ^ n) :
    Ends lim P d segCopy (segState n l bnd codes i z lo μ') 16
      (SegNext n l bnd codes μ (segState n l bnd codes i z lo μ')) := by
  light_facts std pre
  have hread := pre.read m hi
  have hmod := inv.mod_eq hi hlt
  have hlo := inv.lo_le
  have hmodlt : codes.getD i 0 % 10 ^ n < 10 ^ n := Nat.mod_lt _ (by positivity)
  simp only [List.getD_eq_getElem?_getD] at hread hmod hmodlt
  unfold segCopy
  -- mem[bnd + 11 + i] := mem[l + i] - lo
  refine Ends.storeToThen (bnd + 11 + i) ((codes.getD i 0 % 10 ^ n : ℕ) : ℤ) ?_
    (by generalize 10 ^ n = pw at *; simp [Limits.Addr, abs_le, hread]; omega)
  -- i := i + 1
  light_set (i + 1 : ℕ)
  exact ⟨⟨i + 1, z, lo, _, rfl, inv.copy hi hlt, m.copy hi inv.hz⟩, by simp [segRest]; omega⟩

/-- The round in which the pass goes on to the next first digit. -/
theorem segAdvance_ends (std : Std lim) (pre : SegPre lim n l bnd codes μ)
    (inv : SegInv (10 ^ n) codes i z lo) (m : SegMem n bnd codes μ μ' i z) (hz : z < 10)
    (hge : ∀ i', i ≤ i' → i' < codes.length → lo + 10 ^ n ≤ codes.getD i' 0) :
    Ends lim P d segAdvance (segState n l bnd codes i z lo μ') 15
      (SegNext n l bnd codes μ (segState n l bnd codes i z lo μ')) := by
  light_facts std pre
  have hile := inv.i_le
  have hlo := inv.lo_le
  unfold segAdvance
  -- z := z + 1
  light_set (z + 1 : ℕ)
  -- mem[bnd + z] := i
  light_store (bnd + (z + 1)) i
  -- lo := hi
  light_set (lo + 10 ^ n : ℕ)
  -- hi := hi + pw
  refine Ends.setTo (lo + 10 ^ n + 10 ^ n : ℕ) ?_
    (by generalize 10 ^ n = pw at *; simp [abs_le]; omega)
  exact ⟨⟨i, z + 1, lo + 10 ^ n, _, rfl, inv.advance hz hge,
    m.advance hz (inv.segStart_succ pre.sorted hge)⟩, by simp [segRest]; omega⟩

/-- **segBounds**: a call takes at most cSegBounds (codes.length + 11) steps.  Afterwards the cells
bnd to bnd + 10 hold the starts of the ten slices and the end of the last one, the slice at z stands
at bnd + 11 + segStart n codes z, and no other cell has changed. -/
theorem segBounds_entry (std : Std lim) (hP : P[pSegBounds]? = some segBoundsBody) {c : ℕ}
    (hc : cSegBounds ≤ c) : SegBoundsSpec lim P c := by
  intro n l bnd codes μ hseg hsort hlt hlb hsp hword d _
  have pre : SegPre lim n l bnd codes μ :=
    ⟨hseg, hsort, hlt, hlb, hsp, by rwa [pow_add, mul_comm] at hword⟩
  light_facts std pre
  refine .mono_const (.of_body hP ?_) hc
  unfold segBoundsBody cSegBounds
  -- i := 0; z := 0; lo := 0; hi := pw
  light_set (0 : ℕ)
  light_set (0 : ℕ)
  light_set (0 : ℕ)
  light_set (0 + 10 ^ n : ℕ)
  -- mem[bnd] := 0
  light_store bnd 0
  -- while z < 10
  refine Ends.whileVariant (SegLoop n l bnd codes μ) (segRest codes) 27 ?start
    (fun _ _ => ⟨trivial, by simp; omega⟩) ?round ?done (by simp [segRest]; omega)
  case start =>
    refine ⟨0, 0, 0, _, rfl, ⟨Nat.zero_le _, Nat.zero_le _, by simp, fun _ h => absurd h (by omega),
      fun _ _ _ => Nat.zero_le _⟩, fun t ht => ?_, fun _ h => absurd h (by omega),
      SameOutside.refl.update ⟨by omega, by omega⟩ _⟩
    obtain rfl : t = 0 := by omega
    simp [segStart]
  case round =>
    rintro _ ⟨i, z, lo, μ', rfl, inv, m⟩ hz
    replace hz : z < 10 := by simpa using hz
    -- if i < len
    refine Ends.iteLast (fun hmore => ?_) (fun hmore => ?_)
    · replace hmore : i < codes.length := by simpa using hmore
      have hread := pre.read m hmore
      -- if mem[l + i] < hi
      refine Ends.iteLast (fun hc => ?_) (fun hc => ?_) (by light_side)
      · replace hc : ((codes.getD i 0 : ℕ) : ℤ) < (lo + 10 ^ n : ℕ) := by simpa [hread] using hc
        exact segCopy_ends std pre inv m hmore (by exact_mod_cast hc)
      · replace hc : ((lo + 10 ^ n : ℕ) : ℤ) ≤ (codes.getD i 0 : ℕ) := by simpa [hread] using hc
        replace hc : lo + 10 ^ n ≤ codes.getD i 0 := by exact_mod_cast hc
        exact (segAdvance_ends std pre inv m hz fun i' h₁ h₂ =>
          hc.trans (pre.mono h₁ h₂)).mono (by light_time) fun _ h => h
    · replace hmore : ¬ i < codes.length := by simpa using hmore
      exact (segAdvance_ends std pre inv m hz fun i' h₁ h₂ => absurd h₂ (by omega)).mono
        (by light_time) fun _ h => h
  case done =>
    rintro _ ⟨i, z, lo, μ', rfl, inv, m⟩ hz
    obtain rfl : z = 10 := le_antisymm inv.hz (by simpa using hz)
    obtain rfl : i = codes.length := pre.all_copied inv
    exact ⟨m.bounds, fun z _ => m.slices hsort z, m.rest⟩

end Light.Sec2

end
end

section

/-!
# The merge of two lists (Section 2.4.4: "a union of slices is a merge")

union(pa, na, pb, nb, pc) writes the merge of the list of na numbers at pa and the list of nb
numbers at pb to pc, a number that heads both lists being taken once, and returns its length.  The
program follows Spec.mergeUnion step by step.

union_entry shows that a call does this in at most 70 (na + nb + 1) steps and changes no cell
outside the output.  Both loops keep UnionInv.  What writing one number does to the data is
union_emit.  The three bodies are unionBoth_ends, unionLeft_ends and unionRight_ends, and
union_entry treats the two loops.
-/

@[expose] public section

namespace Light.Sec2

open ThreeSumApsp

variable {lim : Limits} {P : Program} {d : ℕ}

/-! ## The program -/

namespace UnionLocal

/-- The first list, A in the comments of the proofs. -/
abbrev ListA : ℕ := 0
/-- The length na of the first list. -/
abbrev LenA : ℕ := 1
/-- The second list, B in the comments of the proofs. -/
abbrev ListB : ℕ := 2
/-- The length nb of the second list. -/
abbrev LenB : ℕ := 3
/-- Where the merge is written, C in the comments of the proofs. -/
abbrev Dest : ℕ := 4
/-- The number i of entries taken from the first list. -/
abbrev TakenA : ℕ := 5
/-- The number j of entries taken from the second list. -/
abbrev TakenB : ℕ := 6
/-- The number len of entries written. -/
abbrev Written : ℕ := 7
/-- The head a of what is left of the first list. -/
abbrev HeadA : ℕ := 8
/-- The head b of what is left of the second list. -/
abbrev HeadB : ℕ := 9

end UnionLocal

open UnionLocal

/-- Both lists have a head: the smaller one is written and its list advances; if they are equal, the
number is written once and both lists advance. -/
def unionBoth : Stmt :=
  .set HeadA (M (v ListA +' v TakenA)) ;;
  .set HeadB (M (v ListB +' v TakenB)) ;;
  .ite (v HeadA <' v HeadB) (
    .store (v Dest +' v Written) (v HeadA) ;; .set TakenA (v TakenA +' k 1) ;;
      .set Written (v Written +' k 1)) (
    .ite (v HeadB <' v HeadA) (
      .store (v Dest +' v Written) (v HeadB) ;; .set TakenB (v TakenB +' k 1) ;;
        .set Written (v Written +' k 1)) (
      .store (v Dest +' v Written) (v HeadA) ;; .set TakenA (v TakenA +' k 1) ;;
        .set TakenB (v TakenB +' k 1) ;; .set Written (v Written +' k 1)))

/-- The head of the first list is written. -/
def unionLeft : Stmt :=
  .store (v Dest +' v Written) (M (v ListA +' v TakenA)) ;; .set TakenA (v TakenA +' k 1) ;;
    .set Written (v Written +' k 1)

/-- The head of the second list is written. -/
def unionRight : Stmt :=
  .store (v Dest +' v Written) (M (v ListB +' v TakenB)) ;; .set TakenB (v TakenB +' k 1) ;;
    .set Written (v Written +' k 1)

/-- union(pa, na, pb, nb, pc); it returns len. -/
def unionBody : Stmt :=
  .while (v TakenA <' v LenA) (.ite (v TakenB <' v LenB) unionBoth unionLeft) ;;
  .while (v TakenB <' v LenB) unionRight ;;
  .set 0 (v Written)

/-! ## The invariant -/

/-- What union assumes: the two lists lie below the output, and the output fits in the memory. -/
structure UnionPre (lim : Limits) (μ : ℕ → ℤ) (pa pb pc : ℕ) (la lb : List ℕ) : Prop where
  listA : SegN μ pa la
  listB : SegN μ pb lb
  belowA : pa + la.length ≤ pc
  belowB : pb + lb.length ≤ pc
  room : pc + (la.length + lb.length) ≤ lim.space

/-- What both loops keep: i and j numbers of the two lists have been taken; the list done has been
written to pc; together with the merge of what is left it is the merge of the two lists; no cell
outside the output has changed. -/
structure UnionInv (μ μ' : ℕ → ℤ) (pc : ℕ) (la lb : List ℕ) (i j : ℕ) (done : List ℕ) : Prop where
  hi : i ≤ la.length
  hj : j ≤ lb.length
  len_le : done.length ≤ i + j
  merged : done ++ Spec.mergeUnion (la.drop i) (lb.drop j) = Spec.mergeUnion la lb
  written : SegN μ' pc done
  rest : SameOutside μ μ' pc (la.length + lb.length)

/-- The state of the two loops. -/
abbrev unionState (pa pb pc : ℕ) (la lb : List ℕ) (i j len : ℕ) (a b : ℤ) (μ' : ℕ → ℤ) : State :=
  ⟨frame [pa, la.length, pb, lb.length, pc, i, j, len, a, b], μ'⟩

/-- The invariant of both loops.  In the second loop the first list is used up: i₀ = la.length. -/
def UnionLoop (μ : ℕ → ℤ) (pa pb pc : ℕ) (la lb : List ℕ) (i₀ : ℕ) (σ : State) : Prop :=
  ∃ (i j : ℕ) (done : List ℕ) (a b : ℤ) (μ' : ℕ → ℤ), i₀ ≤ i ∧
    σ = unionState pa pb pc la lb i j done.length a b μ' ∧ UnionInv μ μ' pc la lb i j done

/-- What is still to be taken. -/
def unionRest (la lb : List ℕ) (σ : State) : ℕ :=
  (la.length - (σ.loc TakenA).toNat) + (lb.length - (σ.loc TakenB).toNat)

/-- What a round that starts in σ achieves: the invariant holds again, and less is left. -/
def UnionNext (μ : ℕ → ℤ) (pa pb pc : ℕ) (la lb : List ℕ) (i₀ : ℕ) (σ σ' : State) : Prop :=
  UnionLoop μ pa pb pc la lb i₀ σ' ∧ unionRest la lb σ' < unionRest la lb σ

variable {μ μ' : ℕ → ℤ} {pa pb pc : ℕ} {la lb : List ℕ} {i j : ℕ} {done : List ℕ}

/-- The merge with the empty list. -/
theorem mergeUnion_nil_right (l : List ℕ) : Spec.mergeUnion l [] = l := by
  cases l <;> simp [Spec.mergeUnion]

/-- The first list lies outside the output, so it can be read at any time. -/
theorem UnionPre.readA (pre : UnionPre lim μ pa pb pc la lb) (inv : UnionInv μ μ' pc la lb i j done)
    (h : i < la.length) : μ' (pa + i) = (la[i] : ℕ) := by
  have := pre.belowA
  exact (inv.rest _ (Or.inl (by omega))).trans (pre.listA.getElem h)

/-- The second list lies outside the output, so it can be read at any time. -/
theorem UnionPre.readB (pre : UnionPre lim μ pa pb pc la lb) (inv : UnionInv μ μ' pc la lb i j done)
    (h : j < lb.length) : μ' (pb + j) = (lb[j] : ℕ) := by
  have := pre.belowB
  exact (inv.rest _ (Or.inl (by omega))).trans (pre.listB.getElem h)

/-- **One number is written.**  If x heads the merge of what is left, and what is left afterwards
starts at i' and j', then after writing x the invariant holds again, and less is left. -/
theorem union_emit (inv : UnionInv μ μ' pc la lb i j done) (a b a' b' : ℤ) {i₀ i' j' x : ℕ}
    (h₀ : i₀ ≤ i') (hi' : i' ≤ la.length) (hj' : j' ≤ lb.length) (hsum : i + j < i' + j')
    (hu : Spec.mergeUnion (la.drop i) (lb.drop j)
      = x :: Spec.mergeUnion (la.drop i') (lb.drop j')) :
    UnionNext μ pa pb pc la lb i₀ (unionState pa pb pc la lb i j done.length a b μ')
      (unionState pa pb pc la lb i' j' (done ++ [x]).length a' b'
        (Function.update μ' (pc + done.length) x)) := by
  light_facts inv
  refine ⟨⟨i', j', done ++ [x], a', b', _, h₀, rfl, hi', hj', by simp; omega, ?_,
    inv.written.snoc x, inv.rest.update ⟨by omega, by omega⟩ _⟩, ?_⟩
  · rw [← inv.merged, hu]
    simp
  · simp [unionRest]
    omega

/-! ## The three bodies -/

/-- Both lists have a head. -/
theorem unionBoth_ends (std : Std lim) (pre : UnionPre lim μ pa pb pc la lb)
    (inv : UnionInv μ μ' pc la lb i j done) (hi : i < la.length) (hj : j < lb.length) (a b : ℤ) :
    Ends lim P d unionBoth (unionState pa pb pc la lb i j done.length a b μ') 36
      (UnionNext μ pa pb pc la lb 0 (unionState pa pb pc la lb i j done.length a b μ')) := by
  light_facts std pre inv
  have hA := pre.readA inv hi
  have hB := pre.readB inv hj
  have da := List.drop_eq_getElem_cons hi
  have db := List.drop_eq_getElem_cons hj
  -- a := A[i]; b := B[j]
  light_set (la[i] : ℕ) using hA
  light_set (lb[j] : ℕ) using hB
  -- if a < b
  refine Ends.iteLast (fun hab => ?_) (fun hab => ?_)
  · replace hab : la[i] < lb[j] := by simpa using hab
    -- C[len] := a; i := i + 1; len := len + 1
    light_store (pc + done.length) (la[i] : ℕ)
    light_set (i + 1 : ℕ)
    light_set ((done ++ [la[i]]).length : ℕ)
    exact union_emit inv _ _ _ _ (Nat.zero_le _) (by omega) hj.le (by omega)
      (by rw [da, db, Spec.mergeUnion, if_pos hab])
  replace hab : ¬ la[i] < lb[j] := by simpa using hab
  -- else if b < a
  refine Ends.iteLast (fun hba => ?_) (fun hba => ?_)
  · replace hba : lb[j] < la[i] := by simpa using hba
    -- C[len] := b; j := j + 1; len := len + 1
    light_store (pc + done.length) (lb[j] : ℕ)
    light_set (j + 1 : ℕ)
    light_set ((done ++ [lb[j]]).length : ℕ)
    exact union_emit inv _ _ _ _ (Nat.zero_le _) hi.le (by omega) (by omega)
      (by rw [db, da, Spec.mergeUnion, if_neg hab, if_pos hba, ← da])
  · replace hba : ¬ lb[j] < la[i] := by simpa using hba
    -- else C[len] := a; i := i + 1; j := j + 1; len := len + 1
    light_store (pc + done.length) (la[i] : ℕ)
    light_set (i + 1 : ℕ)
    light_set (j + 1 : ℕ)
    light_set ((done ++ [la[i]]).length : ℕ)
    exact union_emit inv _ _ _ _ (Nat.zero_le _) (by omega) (by omega) (by omega)
      (by rw [da, db, Spec.mergeUnion, if_neg hab, if_neg hba])

/-- The second list is used up. -/
theorem unionLeft_ends (std : Std lim) (pre : UnionPre lim μ pa pb pc la lb)
    (inv : UnionInv μ μ' pc la lb i lb.length done) (hi : i < la.length) (a b : ℤ) :
    Ends lim P d unionLeft (unionState pa pb pc la lb i lb.length done.length a b μ') 36
      (UnionNext μ pa pb pc la lb 0
        (unionState pa pb pc la lb i lb.length done.length a b μ')) := by
  light_facts std pre inv
  have hA := pre.readA inv hi
  -- C[len] := A[i]; i := i + 1; len := len + 1
  light_store (pc + done.length) (la[i] : ℕ) using hA
  light_set (i + 1 : ℕ)
  light_set ((done ++ [la[i]]).length : ℕ)
  exact union_emit inv _ _ _ _ (Nat.zero_le _) (by omega) le_rfl (by omega)
    (by rw [List.drop_length, mergeUnion_nil_right, mergeUnion_nil_right,
      List.drop_eq_getElem_cons hi])

/-- The first list is used up. -/
theorem unionRight_ends (std : Std lim) (pre : UnionPre lim μ pa pb pc la lb)
    (inv : UnionInv μ μ' pc la lb la.length j done) (hj : j < lb.length) (a b : ℤ) :
    Ends lim P d unionRight (unionState pa pb pc la lb la.length j done.length a b μ') 16
      (UnionNext μ pa pb pc la lb la.length
        (unionState pa pb pc la lb la.length j done.length a b μ')) := by
  light_facts std pre inv
  have hB := pre.readB inv hj
  -- C[len] := B[j]; j := j + 1; len := len + 1
  light_store (pc + done.length) (lb[j] : ℕ) using hB
  light_set (j + 1 : ℕ)
  light_set ((done ++ [lb[j]]).length : ℕ)
  exact union_emit inv _ _ _ _ le_rfl le_rfl (by omega) (by omega)
    (by rw [List.drop_length, List.drop_eq_getElem_cons hj]; simp [Spec.mergeUnion])

/-! ## The procedure -/

/-- **union**: a call writes the merge of the two lists to pc, returns its length and changes no
cell outside the output, in at most 70 (na + nb + 1) steps. -/
theorem union_entry (std : Std lim) (hP : P[pUnion]? = some unionBody) {c : ℕ} (hc : 70 ≤ c) :
    UnionSpec lim P c := by
  intro pa pb pc la lb μ hsa hsb hpa hpb hsp d hd
  have pre : UnionPre lim μ pa pb pc la lb := ⟨hsa, hsb, hpa, hpb, hsp⟩
  refine .mono_const (.of_body hP ?_) hc
  refine Ends.seq ((la.length + lb.length) * 44 + 4) (lb.length * 20 + 6) ?_ (by omega)
  -- while i < na
  refine Ends.whileVariant (UnionLoop μ pa pb pc la lb 0) (unionRest la lb) 40 ?start
    (fun _ _ => ⟨trivial, trivial⟩) ?round ?next (by simp [unionRest])
  case start =>
    exact ⟨0, 0, [], 0, 0, μ, le_rfl, by rw [unionState, ← frame_append_zeros _ 5]; rfl, by omega,
      by omega, by simp, by simp, by simp [SegN], .refl⟩
  case round =>
    rintro _ ⟨i, j, done, a, b, μ', -, rfl, inv⟩ hi
    replace hi : i < la.length := by simpa using hi
    -- if j < nb
    refine Ends.iteLast (fun hj => ?_) (fun hj => ?_)
    · exact unionBoth_ends std pre inv hi (by simpa using hj) a b
    · obtain rfl : j = lb.length := le_antisymm inv.hj (by simpa using hj)
      exact unionLeft_ends std pre inv hi a b
  case next =>
    rintro _ ⟨i, j, done, a, b, μ', -, rfl, inv⟩ hi
    obtain rfl : i = la.length := le_antisymm inv.hi (by simpa using hi)
    -- while j < nb
    refine Ends.seq (lb.length * 20 + 4) 2 ?_ (by omega)
    refine Ends.whileVariant (UnionLoop μ pa pb pc la lb la.length) (unionRest la lb) 16
      ⟨_, j, done, a, b, μ', le_rfl, rfl, inv⟩ (fun _ _ => ⟨trivial, trivial⟩) ?round ?done
      (by simp [unionRest])
    case round =>
      rintro _ ⟨i, j, done, a, b, μ', hi, rfl, inv⟩ hj
      obtain rfl : i = la.length := le_antisymm inv.hi hi
      exact unionRight_ends std pre inv (by simpa using hj) a b
    case done =>
      rintro _ ⟨i, j, done, a, b, μ', hi, rfl, inv⟩ hj
      obtain rfl : i = la.length := le_antisymm inv.hi hi
      obtain rfl : j = lb.length := le_antisymm inv.hj (by simpa using hj)
      obtain rfl : done = Spec.mergeUnion la lb := by simpa [Spec.mergeUnion] using inv.merged
      -- return len
      light_set ((Spec.mergeUnion la lb).length : ℕ)
      exact ⟨by simp, inv.written, inv.rest⟩

end Light.Sec2

end
end

section

/-!
# The encodings of all bands of one matrix (Section 2.4.1)

Section 2.4.1: "We compute the encodings of the input arrays of all row bands and all column bands
[...], and every tile reads its two encodings from these."  encodeBands does this for one of the two
matrices: for each band β it calls bandArray, which forms the input array of the band at arr, and
encode, which leaves its encoding in the T = 10^L cells from enc + β T.

The loop is treated once, for callees that are described by what they do here (`encodeBands_proc`).
The two entries, for the row bands of X and for the column bands of Y, put in the specifications of
bandArray and encode for their side.
-/

@[expose] public section

namespace Light.Sec2

open ThreeSumApsp

variable {lim : Limits} {P : Program}

namespace Bands

/-- The local variables of `encodeBands`.  The arguments: `Levels` = L, `Size` = m, `Rows` = N,
`Cols` = D, `NumBlocks` = K0, `Width` = N0, `Cells` = S7 = 7^L, `Leaves` = T = 10^L and `NumBands` =
nB are the sizes of the layout; `Side` says which of the two matrices stands at `Source`, with the
steps `StepRow` and `StepCol`; `MaskTable`, `Digits3` and `Digits4` are the tables that
`bandArray` reads, `Table`, `Pow7` and `Pow10` those that `encode` reads; `Arr` and `Scratch` are
scratch areas, and the encodings are written from `Enc` on.  Then `BandNo` = β, and `Res` takes the
results of the calls. -/
abbrev Levels : ℕ := 0
@[inherit_doc Levels] abbrev Size : ℕ := 1
@[inherit_doc Levels] abbrev Rows : ℕ := 2
@[inherit_doc Levels] abbrev Cols : ℕ := 3
@[inherit_doc Levels] abbrev NumBlocks : ℕ := 4
@[inherit_doc Levels] abbrev Width : ℕ := 5
@[inherit_doc Levels] abbrev Cells : ℕ := 6
@[inherit_doc Levels] abbrev Leaves : ℕ := 7
@[inherit_doc Levels] abbrev NumBands : ℕ := 8
@[inherit_doc Levels] abbrev Side : ℕ := 9
@[inherit_doc Levels] abbrev Source : ℕ := 10
@[inherit_doc Levels] abbrev StepRow : ℕ := 11
@[inherit_doc Levels] abbrev StepCol : ℕ := 12
@[inherit_doc Levels] abbrev MaskTable : ℕ := 13
@[inherit_doc Levels] abbrev Digits3 : ℕ := 14
@[inherit_doc Levels] abbrev Digits4 : ℕ := 15
@[inherit_doc Levels] abbrev Arr : ℕ := 16
@[inherit_doc Levels] abbrev Scratch : ℕ := 17
@[inherit_doc Levels] abbrev Table : ℕ := 18
@[inherit_doc Levels] abbrev Pow7 : ℕ := 19
@[inherit_doc Levels] abbrev Pow10 : ℕ := 20
@[inherit_doc Levels] abbrev Enc : ℕ := 21
@[inherit_doc Levels] abbrev BandNo : ℕ := 22
@[inherit_doc Levels] abbrev Res : ℕ := 23

end Bands

open Bands in
/-- encodeBands(L, m, N, D, K0, N0, S7, T, nB, side, aA, sI, sK, mask, dig3, dig4, arr, zs, tab, p7,
p10, enc): for each band, the input array is formed at arr and encoded into the T cells from
enc + β T. -/
def encodeBandsBody : Stmt :=
  .for BandNo (v NumBands) (
    .call pBandArray [v Levels, v Size, v Rows, v Cols, v NumBlocks, v Width, v Cells, v BandNo,
      v Side, v Source, v StepRow, v StepCol, v MaskTable, v Digits3, v Digits4, v Arr] Res ;;
    .call pEncode [v Levels, v Arr, v Enc +' v BandNo *' v Leaves, v Scratch, v Table, v Pow7,
      v Pow10] Res)

/-- The time of the loop is at most the constant cB + cE + 50 times the shape of the entries. -/
theorem encodeBands_time (p : Par) (cB cE : ℕ) :
    p.nB * (cB * bandArrayShape p + cE * 10 ^ p.L + 50) + 6
      ≤ (cB + cE + 50) * (p.nB * (p.T + bandArrayShape p) + 1) := by
  have hT : 1 ≤ p.T := Nat.one_le_pow _ _ (by norm_num)
  have hfifty : p.nB * 50 ≤ p.nB * (50 * p.T) := Nat.mul_le_mul_left _ (by omega)
  change p.nB * (cB * bandArrayShape p + cE * p.T + 50) + 6 ≤ _
  calc p.nB * (cB * bandArrayShape p + cE * p.T + 50) + 6
      = p.nB * (cB * bandArrayShape p) + p.nB * (cE * p.T) + p.nB * 50 + 6 := by ring
    _ ≤ p.nB * (cB * bandArrayShape p) + p.nB * (cE * p.T) + p.nB * (50 * p.T) + 6
        + (p.nB * (cB * p.T) + p.nB * ((cE + 50) * bandArrayShape p) + (cB + cE + 44)) := by omega
    _ = (cB + cE + 50) * (p.nB * (p.T + bandArrayShape p) + 1) := by ring

/-! ## The arguments, and what is assumed about them -/

/-- The addresses that encodeBands gets besides that of the matrix.  mask, dig3 and dig4 are the
tables that bandArray reads, tab, p7 and p10 those that encode reads.  arr and zs are scratch, and
the encodings are written from enc on. -/
structure BandsArgs where
  (mask dig3 dig4 arr zs tab p7 p10 enc : ℕ)

/-- The arguments of encodeBands at the sizes of p, for the matrix at aA with the strides sI and
sK. -/
@[simp] def BandsArgs.vals (x : BandsArgs) (p : Par) (side aA sI sK : ℕ) : List ℤ :=
  [p.L, p.m, p.N, p.D, p.K0, p.N0, p.S7, p.T, p.nB, side, aA, sI, sK, x.mask, x.dig3, x.dig4,
    x.arr, x.zs, x.tab, x.p7, x.p10, x.enc]

/-- What encodeBands assumes besides the matrix.  Everything that is read lies below enc: the tables
of bandArray, the 70 coefficients coefs of the side, and the powers of 7 and of 10.  From enc on
follow the encodings and the two scratch areas.  V bounds the entries of the matrix. -/
structure BandsPre (lim : Limits) (p : Par) (μ : ℕ → ℤ) (x : BandsArgs) (coefs : List ℤ) (V : ℤ) :
    Prop where
  tables : BandTables p μ x.mask x.dig3 x.dig4 x.enc
  coef : Seg μ x.tab coefs
  coef_le : x.tab + 70 ≤ x.enc
  p7 : Seg μ x.p7 (powList 7 (p.L + 1))
  p7_le : x.p7 + (p.L + 1) ≤ x.enc
  p10 : Seg μ x.p10 (powList 10 (p.L + 1))
  p10_le : x.p10 + (p.L + 1) ≤ x.enc
  enc_le : x.enc + p.nB * p.T ≤ x.arr
  arr_le : x.arr + p.S7 ≤ x.zs
  zs_le : x.zs + p.S7 ≤ lim.space
  V_nonneg : 0 ≤ V
  word : 7 ^ (p.L + 1) * V ≤ lim.word

variable {p : Par} {x : BandsArgs} {coefs : List ℤ} {V : ℤ} {μ μ' : ℕ → ℤ}

/-- **encodeBands**, at the sizes of `p`, for callees described by what they do here: `HB` says that
`bandArray` leaves the list `A β` at `arr`, within `cB bandArrayShape` steps, `HE` that `encode`
turns it into the list `E β` at `enc + β T`, within `cE 10^L` steps; both in any memory that agrees
with `μ` below `enc`.  Then the lists `E β` stand from `enc` on. -/
theorem encodeBands_proc (std : Std lim) (hP : P[pEncodeBands]? = some encodeBandsBody)
    {d side aA sI sK cB cE : ℕ} {A E : ℕ → List ℤ} (pre : BandsPre lim p μ x coefs V)
    (hd : d < lim.depth) (hE : ∀ β, (E β).length = p.T)
    (HB : ∀ β < p.nB, ∀ μ' : ℕ → ℤ, Kept μ μ' x.enc →
      Meets lim P pBandArray (d + 1)
        [p.L, p.m, p.N, p.D, p.K0, p.N0, p.S7, β, side, aA, sI, sK, x.mask, x.dig3, x.dig4, x.arr]
        μ' (cB * bandArrayShape p) fun _ μ'' =>
          Seg μ'' x.arr (A β) ∧ SameOutside μ' μ'' x.arr p.S7)
    (HE : ∀ β < p.nB, ∀ μ' : ℕ → ℤ, Kept μ μ' x.enc → Seg μ' x.arr (A β) →
      Meets lim P pEncode (d + 1) [p.L, x.arr, (x.enc + β * p.T : ℕ), x.zs, x.tab, x.p7, x.p10] μ'
        (cE * 10 ^ p.L) fun _ μ'' => Seg μ'' (x.enc + β * p.T) (E β) ∧
          SameOutside2 μ' μ'' (x.enc + β * p.T) (10 ^ p.L) x.zs (7 ^ p.L)) :
    Meets lim P pEncodeBands d (x.vals p side aA sI sK) μ
      ((cB + cE + 50) * (p.nB * (p.T + bandArrayShape p) + 1)) fun _ μ' =>
        (∀ β < p.nB, Seg μ' (x.enc + β * p.T) (E β)) ∧
          SameOutside μ μ' x.enc (x.zs + p.S7 - x.enc) := by
  refine .of_body hP (Ends.mono (T := p.nB * (cB * bandArrayShape p + cE * 10 ^ p.L + 50) + 6) ?_
    (encodeBands_time p cB cE) fun _ h => h)
  light_facts pre std
  have hT : p.T = 10 ^ p.L := rfl
  have hS7 : p.S7 = 7 ^ p.L := rfl
  have hnB : p.nB ≤ p.nB * p.T := Nat.le_mul_of_pos_right _ p.one_le_T
  -- for β < nB: the encodings of the bands below β are in place
  refine Ends.forShape
    (fun β r μ' => ⟨frame [p.L, p.m, p.N, p.D, p.K0, p.N0, p.S7, p.T, p.nB, side, aA, sI, sK,
      x.mask, x.dig3, x.dig4, x.arr, x.zs, x.tab, x.p7, x.p10, x.enc, β, r], μ'⟩)
    (fun β μ' => (∀ β' < β, Seg μ' (x.enc + β' * p.T) (E β')) ∧
      SameOutside μ μ' x.enc (x.zs + p.S7 - x.enc))
    p.nB (cB * bandArrayShape p + cE * 10 ^ p.L + 42) 0 ⟨fun β' h => absurd h (by omega), .refl⟩
    ?round (fun _ _ h => h) (by rw [update_frame_setLocal, ← frame_append_zeros _ 1]; rfl)
  rintro β r μ' hβ ⟨hdone, same⟩
  have hβT : β * p.T + p.T ≤ p.nB * p.T := Nat.mul_add_le_mul hβ le_rfl
  -- bandArray(L, m, N, D, K0, N0, S7, β, side, aA, sI, sK, mask, dig3, dig4, arr)
  light_call (HB β hβ μ' (by light_keep)) with r₁ μ₁ ⟨hA, same₁⟩
  -- encode(L, arr, enc + β T, zs, tab, p7, p10)
  light_call (HE β hβ μ₁ (by light_keep) hA) with r₂ μ₂ ⟨hEβ, same₂⟩
  refine ⟨r₂, μ₂, rfl, fun β' hβ' => ?_, by light_keep⟩
  rcases Nat.lt_or_ge β' β with h | h
  · -- The encodings of the earlier bands lie below enc + β T and have not been touched.
    have hβ'T : β' * p.T + p.T ≤ β * p.T := Nat.mul_add_le_mul h le_rfl
    have hlen := hE β'
    exact (hdone β' h).keep
  · obtain rfl : β' = β := by omega
    exact hEβ

/-! ## What is read does not change -/

/-- The tables that bandArray reads, in a memory that agrees below their bound. -/
theorem BandTables.congr_below {p : Par} {μ μ' : ℕ → ℤ} {mask dig3 dig4 e : ℕ}
    (h : BandTables p μ mask dig3 dig4 e) (hlow : ∀ x < e, μ' x = μ x) :
    BandTables p μ' mask dig3 dig4 e where
  hmask := fun s hs => (h.hmask s hs).congr fun i hi => hlow _ (by
    have hrow : s * p.L + p.L ≤ p.KK * p.L := Nat.mul_add_le_mul hs le_rfl
    have hend := h.mask_le
    simp at hi
    omega)
  hdig3 := fun I hI => (h.hdig3 I hI).congr fun i hi => hlow _ (by
    have hrow : I * p.Lo + p.Lo ≤ p.N * p.Lo := Nat.mul_add_le_mul hI le_rfl
    have hend := h.dig3_le
    simp at hi
    omega)
  hdig4 := fun x hx => (h.hdig4 x hx).congr fun i hi => hlow _ (by
    have hrow : x * p.m + p.m ≤ p.D * p.m := Nat.mul_add_le_mul hx le_rfl
    have hend := h.dig4_le
    simp at hi
    omega)
  mask_le := h.mask_le
  dig3_le := h.dig3_le
  dig4_le := h.dig4_le

/-- The tables also lie below every larger bound. -/
theorem BandTables.mono {p : Par} {μ : ℕ → ℤ} {mask dig3 dig4 e e' : ℕ}
    (h : BandTables p μ mask dig3 dig4 e) (hle : e ≤ e') : BandTables p μ mask dig3 dig4 e' :=
  { h with
    mask_le := h.mask_le.trans hle
    dig3_le := h.dig3_le.trans hle
    dig4_le := h.dig4_le.trans hle }

/-- The places of the call of encode for the band β, in a memory that agrees with μ below enc. -/
theorem BandsPre.encodePlaces (pre : BandsPre lim p μ x coefs V) {β : ℕ} (hβ : β < p.nB)
    (hlow : ∀ b < x.enc, μ' b = μ b) :
    EncodePlaces lim p.L p.L x.arr (x.enc + β * p.T) x.zs x.tab x.p7 x.p10 μ' := by
  light_facts pre
  exact
    { n_le := le_rfl
      hp7 := pre.p7.congr fun i hi => hlow _ (by simp at hi; omega)
      hp10 := pre.p10.congr fun i hi => hlow _ (by simp at hi; omega)
      tab_le := by omega
      p7_le := by omega
      p10_le := by omega
      dst_le := by
        have hβT : β * p.T + p.T ≤ p.nB * p.T := Nat.mul_add_le_mul hβ le_rfl
        change x.enc + β * p.T + p.T ≤ x.arr
        omega
      src_le := pre.arr_le
      scr_le := pre.zs_le }

/-! ## The two entries -/

/-- encodeBands for the row bands of X: side = 0, the coefficients φ at tab. -/
def EncodeBandsLSpec (lim : Limits) (P : Program) (c : ℕ) : Prop :=
  ∀ (p : Par) (hmL : p.m ≤ p.L) (x : BandsArgs) (aX : ℕ) (μ : ℕ → ℤ)
    (X : Matrix (Fin p.N) (Fin (ThreeSumApsp.D p.m)) ℤ) (V : ℤ),
    BandsPre lim p μ x Spec.phiFlat V → MatAt μ aX X → aX + p.N * p.D ≤ x.enc →
    (∀ i j, |X i j| ≤ V) →
    ∀ d, d + (p.L + 2) ≤ lim.depth → Meets lim P pEncodeBands d (x.vals p 0 aX p.D 1) μ
      (c * (p.nB * (p.T + bandArrayShape p) + 1)) fun _ μ' =>
        (∀ β < p.nB, Seg μ' (x.enc + β * p.T)
          (Spec.arrT (encodingL (bandArrayL (Spec.stdLayout hmL) X β)))) ∧
          SameOutside μ μ' x.enc (x.zs + p.S7 - x.enc)

/-- **encodeBands** meets this entry, with every constant from cB + cE + 50 on. -/
theorem encodeBandsL_entry (std : Std lim) (hP : P[pEncodeBands]? = some encodeBandsBody)
    {cB cE c : ℕ} (hB : BandArrayLSpec lim P cB) (hE : EncodeLSpec lim P cE)
    (hc : cB + cE + 50 ≤ c) : EncodeBandsLSpec lim P c := by
  intro p hmL x aX μ X V pre hM hMle hV d hd
  light_facts pre
  refine .mono_const ?_ hc
  refine encodeBands_proc std hP pre (by omega) (fun β => Spec.length_arrT _)
    (A := fun β => Spec.arrL (bandArrayL (Spec.stdLayout hmL) X β))
    (fun β hβ μ' hlow => ?_) fun β hβ μ' hlow hA => ?_
  · simpa using hB p hmL β aX x.mask x.dig3 x.dig4 x.arr μ' X (by omega)
      (hM.congr_below hlow hMle) (by omega) ((pre.tables.congr_below hlow).mono (by omega)) hβ
      _ (by omega)
  · exact hE p.L p.L x.arr (x.enc + β * p.T) x.zs x.tab x.p7 x.p10 μ' _ V
      (pre.encodePlaces hβ hlow)
      (pre.coef.congr fun i hi => hlow _ (by
        have := Spec.length_phiFlat
        omega))
      hA (abs_bandArrayL_le (Spec.stdLayout hmL) pre.V_nonneg hV β) pre.word _ (by omega)

/-- encodeBands for the column bands of Y: side = 1, the coefficients ψ at tab. -/
def EncodeBandsRSpec (lim : Limits) (P : Program) (c : ℕ) : Prop :=
  ∀ (p : Par) (hmL : p.m ≤ p.L) (x : BandsArgs) (aY : ℕ) (μ : ℕ → ℤ)
    (Y : Matrix (Fin (ThreeSumApsp.D p.m)) (Fin p.N) ℤ) (V : ℤ),
    BandsPre lim p μ x Spec.psiFlat V → MatAt μ aY Y → aY + p.D * p.N ≤ x.enc →
    (∀ i j, |Y i j| ≤ V) →
    ∀ d, d + (p.L + 2) ≤ lim.depth → Meets lim P pEncodeBands d (x.vals p 1 aY 1 p.N) μ
      (c * (p.nB * (p.T + bandArrayShape p) + 1)) fun _ μ' =>
        (∀ β < p.nB, Seg μ' (x.enc + β * p.T)
          (Spec.arrT (encodingR (bandArrayR (Spec.stdLayout hmL) Y β)))) ∧
          SameOutside μ μ' x.enc (x.zs + p.S7 - x.enc)

/-- **encodeBands** meets this entry, with every constant from cB + cE + 50 on. -/
theorem encodeBandsR_entry (std : Std lim) (hP : P[pEncodeBands]? = some encodeBandsBody)
    {cB cE c : ℕ} (hB : BandArrayRSpec lim P cB) (hE : EncodeRSpec lim P cE)
    (hc : cB + cE + 50 ≤ c) : EncodeBandsRSpec lim P c := by
  intro p hmL x aY μ Y V pre hM hMle hV d hd
  light_facts pre
  refine .mono_const ?_ hc
  refine encodeBands_proc std hP pre (by omega) (fun β => Spec.length_arrT _)
    (A := fun β => Spec.arrR (bandArrayR (Spec.stdLayout hmL) Y β))
    (fun β hβ μ' hlow => ?_) fun β hβ μ' hlow hA => ?_
  · simpa using hB p hmL β aY x.mask x.dig3 x.dig4 x.arr μ' Y (by omega)
      (hM.congr_below hlow hMle) (by omega) ((pre.tables.congr_below hlow).mono (by omega)) hβ
      _ (by omega)
  · exact hE p.L p.L x.arr (x.enc + β * p.T) x.zs x.tab x.p7 x.p10 μ' _ V
      (pre.encodePlaces hβ hlow)
      (pre.coef.congr fun i hi => hlow _ (by
        have := Spec.length_psiFlat
        omega))
      hA (abs_bandArrayR_le (Spec.stdLayout hmL) pre.V_nonneg hV β) pre.word _ (by omega)

end Light.Sec2

end
end

section

/-!
# The shared stage: everything up to the encodings of all bands

shared(L, m, N, D, aX, aY, b0) fills the shared block of the memory map: the tables of powers, the
coefficients φ and ψ of Schönhage's identity (Section 2.2), the table of the K₀² subsets (Section
2.3.4), band, block and digits of every row, the digits of every column, the encodings of all row
bands of X and of all column bands of Y (Section 2.4.1), and the directory. Theorem 5 and the data
structure of Section 4 both start with it.

The body is a straight line of 36 statements and the 31 stores of the directory. It is cut into
three parts (sharedA, sharedB, sharedC). For each part there are two lemmas: one runs the text
(sharedA_spec, sharedB_spec, sharedC_spec), and one, about memories only, says that what the calls
have written is all there at the end, because each call writes above the areas of the calls before
it (SharedA.of_calls, SharedB.of_calls, SharedReady.of_calls). shared_entry puts the parts together:
if every callee meets its entry with the constant c, then shared runs within 12 c + 600 times
sharedShape (sharedTime_le). The places of the areas are those of Par.places, and their sizes those
of Par.sizes.
-/

@[expose] public section

namespace Light.Sec2

open ThreeSumApsp

variable {lim : Limits} {P : Program}

/-! ## The local variables -/

namespace Shared

/-- Local 0 of shared: L. -/
abbrev Levels : ℕ := 0
/-- Local 1 of shared: m. -/
abbrev Inner : ℕ := 1
/-- Local 2 of shared: N. -/
abbrev Rows : ℕ := 2
/-- Local 3 of shared: D. -/
abbrev Cols : ℕ := 3
/-- Local 4 of shared: the address of X. -/
abbrev AdrX : ℕ := 4
/-- Local 5 of shared: the address of Y. -/
abbrev AdrY : ℕ := 5
/-- Local 6 of shared: the base address b0 of the block. -/
abbrev Base : ℕ := 6
/-- Local 7 of shared: the address of the powers of 3. -/
abbrev AdrP3 : ℕ := 7
/-- Local 8 of shared: the address of the powers of 4. -/
abbrev AdrP4 : ℕ := 8
/-- Local 9 of shared: the address of the powers of 7. -/
abbrev AdrP7 : ℕ := 9
/-- Local 10 of shared: the address of the powers of 10. -/
abbrev AdrP10 : ℕ := 10
/-- Local 11 of shared: the address of the scratch row of Pascal's triangle. -/
abbrev AdrPas : ℕ := 11
/-- Local 12 of shared: the address of the coefficients φ. -/
abbrev AdrPhi : ℕ := 12
/-- Local 13 of shared: the address of the coefficients ψ. -/
abbrev AdrPsi : ℕ := 13
/-- Local 14 of shared: the address of the table of subsets. -/
abbrev AdrMask : ℕ := 14
/-- Local 15 of shared: the address of the bands of the rows. -/
abbrev AdrBand : ℕ := 15
/-- Local 16 of shared: the address of the blocks of the rows. -/
abbrev AdrBlock : ℕ := 16
/-- Local 17 of shared: the address of the base-3 digits. -/
abbrev AdrDig3 : ℕ := 17
/-- Local 18 of shared: the address of the base-4 digits. -/
abbrev AdrDig4 : ℕ := 18
/-- Local 19 of shared: the address of the encodings of the row bands. -/
abbrev AdrEncA : ℕ := 19
/-- Local 20 of shared: the address of the encodings of the column bands. -/
abbrev AdrEncB : ℕ := 20
/-- Local 21 of shared: the address of the input array of a band. -/
abbrev AdrArr : ℕ := 21
/-- Local 22 of shared: the address of the scratch array of encode. -/
abbrev AdrZs : ℕ := 22
/-- Local 23 of shared: the end of the block. -/
abbrev AdrEnd : ℕ := 23
/-- Local 24 of shared: L - m. -/
abbrev Outer : ℕ := 24
/-- Local 25 of shared: N₀. -/
abbrev BlockRows : ℕ := 25
/-- Local 26 of shared: K. -/
abbrev Subsets : ℕ := 26
/-- Local 27 of shared: K₀. -/
abbrev Root : ℕ := 27
/-- Local 28 of shared: K₀². -/
abbrev Table : ℕ := 28
/-- Local 29 of shared: the number of bands. -/
abbrev Bands : ℕ := 29
/-- Local 30 of shared: 10^L. -/
abbrev Leaves : ℕ := 30
/-- Local 31 of shared: 7^L. -/
abbrev Strings : ℕ := 31
/-- Local 32 of shared: takes the results of calls that return nothing. -/
abbrev Void : ℕ := 32

end Shared

open Shared

/-! ## The text -/

/-- Stores the locals of the list xs into the cells from b0 + i on. -/
def storeLocals : ℕ → List ℕ → Stmt
  | _, [] => .skip
  | i, x :: xs => .store (v Base +' k i) (v x) ;; storeLocals (i + 1) xs

/-- **storeLocals** writes the values of the locals to the cells from base + i on, changes nothing
else, and takes 5 steps for each. -/
theorem storeLocals_spec {d : ℕ} (hw : (lim.space : ℤ) ≤ lim.word) {base : ℕ} (loc : ℕ → ℤ)
    (hbase : loc Base = base) (xs : List ℕ) :
    ∀ (i : ℕ) (μ : ℕ → ℤ), base + i + xs.length ≤ lim.space →
      Ends lim P d (storeLocals i xs) ⟨loc, μ⟩ (5 * xs.length) fun σ' =>
        Seg σ'.mem (base + i) (xs.map loc) ∧ SameOutside μ σ'.mem (base + i) xs.length := by
  induction xs with
  | nil => exact fun i μ _ => Ends.skip ⟨Seg.nil, SameOutside.refl⟩
  | cons x xs ih =>
    intro i μ hsp
    rw [List.length_cons] at hsp ⊢
    have haddr : ((v Base +' k i).val ⟨loc, μ⟩).toNat = base + i := by simp [hbase]
    -- mem[base + i] := x
    refine Ends.storeThen ?_ (by light_side [hbase])
    rw [haddr]
    refine (ih (i + 1) _ (by omega)).mono (by simp; omega) ?_
    rintro σ' ⟨hs, hf⟩
    refine ⟨seg_cons.2 ⟨?_, by rw [Nat.add_assoc]; exact hs⟩, fun b hb => ?_⟩
    · rw [hf (base + i) (Or.inl (by omega)), Function.update_self]
      rfl
    · rw [hf b (by omega), Function.update_of_ne (by omega)]

/-- The first part of shared: the addresses of the first areas, the four tables of powers, and
L - m, N₀, 10^L, 7^L. -/
def sharedA : Stmt :=
  .set AdrP3 (v Base +' k 32) ;;
  .set AdrP4 (v AdrP3 +' (v Levels +' k 1)) ;;
  .set AdrP7 (v AdrP4 +' (v Levels +' k 1)) ;;
  .set AdrP10 (v AdrP7 +' (v Levels +' k 1)) ;;
  .set AdrPas (v AdrP10 +' (v Levels +' k 1)) ;;
  .set AdrPhi (v AdrPas +' (v Levels +' k 2)) ;;
  .set AdrPsi (v AdrPhi +' k 70) ;;
  .set AdrMask (v AdrPsi +' k 70) ;;
  .call pPow [k 3, v Levels, v AdrP3] Void ;;
  .call pPow [k 4, v Levels, v AdrP4] Void ;;
  .call pPow [k 7, v Levels, v AdrP7] Void ;;
  .call pPow [k 10, v Levels, v AdrP10] Void ;;
  .set Outer (v Levels -' v Inner) ;;
  .set BlockRows (M (v AdrP3 +' v Outer)) ;;
  .set Leaves (M (v AdrP10 +' v Levels)) ;;
  .set Strings (M (v AdrP7 +' v Levels)) ;;
  .skip

/-- The second part of shared: K, K₀, K₀², the coefficients, the table of subsets, band, block and
digits of every row, the digits of every column. -/
def sharedB : Stmt :=
  .call pBinom [v Levels, v Inner, v AdrPas] Subsets ;;
  .call pSqrt [v Subsets] Root ;;
  .set Table (v Root *' v Root) ;;
  .call pCoef [v AdrPhi] Void ;;
  .call pSubsets [v Levels, v Inner, v Table, v AdrMask] Void ;;
  .set AdrBand (v AdrMask +' v Table *' v Levels) ;;
  .set AdrBlock (v AdrBand +' v Rows) ;;
  .set AdrDig3 (v AdrBlock +' v Rows) ;;
  .call pCounters [v Rows, v Root, v BlockRows, v AdrBand] Void ;;
  .call pDigits [v Rows, k 3, v Outer, v AdrDig3] Void ;;
  .set AdrDig4 (v AdrDig3 +' v Rows *' v Outer) ;;
  .call pDigits [v Cols, k 4, v Inner, v AdrDig4] Void ;;
  .set AdrEncA (v AdrDig4 +' v Cols *' v Inner) ;;
  .skip

/-- The number of bands: 0 if there is no row, and else one more than the band of the last row. -/
def sharedBands : Stmt :=
  .ite (v Rows =' k 0) (.set Bands (k 0)) (.set Bands (M (v AdrBand +' (v Rows -' k 1)) +' k 1))

/-- The third part of shared: the number of bands, the last addresses, the encodings of all bands,
and the directory. -/
def sharedC : Stmt :=
  sharedBands ;;
  .set AdrEncB (v AdrEncA +' v Bands *' v Leaves) ;;
  .set AdrArr (v AdrEncB +' v Bands *' v Leaves) ;;
  .set AdrZs (v AdrArr +' v Strings) ;;
  .set AdrEnd (v AdrZs +' v Strings) ;;
  .call pEncodeBands [v Levels, v Inner, v Rows, v Cols, v Root, v BlockRows, v Strings, v Leaves,
    v Bands, k 0, v AdrX, v Cols, k 1, v AdrMask, v AdrDig3, v AdrDig4, v AdrArr, v AdrZs, v AdrPhi,
    v AdrP7, v AdrP10, v AdrEncA] Void ;;
  .call pEncodeBands [v Levels, v Inner, v Rows, v Cols, v Root, v BlockRows, v Strings, v Leaves,
    v Bands, k 1, v AdrY, k 1, v Rows, v AdrMask, v AdrDig3, v AdrDig4, v AdrArr, v AdrZs, v AdrPsi,
    v AdrP7, v AdrP10, v AdrEncB] Void ;;
  storeLocals 0 [Levels, Inner, Rows, Cols, Outer, BlockRows, Subsets, Root, Table, Bands, Leaves,
    Strings, AdrX, AdrY, AdrP3, AdrP4, AdrP7, AdrP10, AdrPas, AdrPhi, AdrPsi, AdrMask, AdrBand,
    AdrBlock, AdrDig3, AdrDig4, AdrEncA, AdrEncB, AdrArr, AdrZs, AdrEnd]

/-- shared(L, m, N, D, aX, aY, b0). -/
def sharedBody : Stmt := sharedA ;; sharedB ;; sharedC

/-- The time of the first part, if every callee meets its entry with the constant c. -/
def sharedTimeA (c : ℕ) (p : Par) : ℕ := 4 * (c * (p.L + 1)) + 81

/-- The time of the second part. -/
def sharedTimeB (c : ℕ) (p : Par) : ℕ :=
  c * (p.L + 1) ^ 2 + c * (Nat.sqrt p.K + 1) + c + c * ((p.KK + 1) * (p.L + 1)) + c * (p.N + 1)
    + c * ((p.N + 1) * (p.Lo + 1)) + c * ((p.D + 1) * (p.m + 1)) + 65

/-- The time of the third part. -/
def sharedTimeC (c : ℕ) (p : Par) : ℕ := 2 * (c * (p.nB * (p.T + bandArrayShape p) + 1)) + 236

/-- The locals at the start: the arguments, then zeros. -/
def sharedLoc0 (p : Par) (aX aY b0 : ℕ) : List ℤ :=
  [(p.L : ℤ), (p.m : ℤ), (p.N : ℤ), (p.D : ℤ), (aX : ℤ), (aY : ℤ), (b0 : ℤ), 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

/-- The locals after the first part; r is what the last call left in local 32. -/
def sharedLocA (p : Par) (aX aY b0 : ℕ) (r : ℤ) : List ℤ :=
  [(p.L : ℤ), (p.m : ℤ), (p.N : ℤ), (p.D : ℤ), (aX : ℤ), (aY : ℤ), (b0 : ℤ), (p.aP3 b0 : ℤ),
    (p.aP4 b0 : ℤ), (p.aP7 b0 : ℤ), (p.aP10 b0 : ℤ), (p.aPAS b0 : ℤ), (p.aPHI b0 : ℤ),
    (p.aPSI b0 : ℤ), (p.aMASK b0 : ℤ), 0, 0, 0, 0, 0, 0, 0, 0, 0, (p.Lo : ℤ), (p.N0 : ℤ), 0, 0, 0,
    0, (p.T : ℤ), (p.S7 : ℤ), r]

/-- The locals after the second part. -/
def sharedLocB (p : Par) (aX aY b0 : ℕ) (r : ℤ) : List ℤ :=
  [(p.L : ℤ), (p.m : ℤ), (p.N : ℤ), (p.D : ℤ), (aX : ℤ), (aY : ℤ), (b0 : ℤ), (p.aP3 b0 : ℤ),
    (p.aP4 b0 : ℤ), (p.aP7 b0 : ℤ), (p.aP10 b0 : ℤ), (p.aPAS b0 : ℤ), (p.aPHI b0 : ℤ),
    (p.aPSI b0 : ℤ), (p.aMASK b0 : ℤ), (p.aBAND b0 : ℤ), (p.aBLOCK b0 : ℤ), (p.aDIG3 b0 : ℤ),
    (p.aDIG4 b0 : ℤ), (p.aENCA b0 : ℤ), 0, 0, 0, 0, (p.Lo : ℤ), (p.N0 : ℤ), (p.K : ℤ), (p.K0 : ℤ),
    (p.KK : ℤ), 0, (p.T : ℤ), (p.S7 : ℤ), r]

/-- What the first part leaves in the memory. -/
structure SharedA (p : Par) (b0 : ℕ) (μ μ' : ℕ → ℤ) : Prop extends PowTables p b0 μ' where
  same : SameOutside μ μ' (p.aP3 b0) (p.aPAS b0 - p.aP3 b0)

/-- What the second part leaves in the memory. -/
structure SharedB (p : Par) (b0 : ℕ) (μ μ' : ℕ → ℤ) : Prop extends RowTables p b0 μ' where
  same : SameOutside μ μ' (p.aPAS b0) (p.aENCA b0 - p.aPAS b0)

/-- The entries of the routines that the shared stage calls, with their constants. -/
structure SharedCallees (lim : Limits) (P : Program) (c : ℕ) : Prop where
  pow : PowSpec lim P c
  binom : BinomSpec lim P c
  sqrt : SqrtSpec lim P c
  coef : CoefSpec lim P c
  subsets : SubsetsSpec lim P c
  counters : CountersSpec lim P c
  digits : DigitsSpec lim P c
  bandsL : EncodeBandsLSpec lim P c
  bandsR : EncodeBandsRSpec lim P c

/-- The assumption on the word size, in terms of `T = 10^L`. -/
theorem Par.ten_T_le {p : Par} (h10 : ((10 ^ (p.L + 1) : ℕ) : ℤ) ≤ lim.word) :
    10 * (p.T : ℤ) ≤ lim.word := by
  rw [pow_succ, Nat.mul_comm] at h10
  exact_mod_cast h10

/-- What the four calls of the first part leave in the memory: each writes its own area, above the
areas of the calls before it. -/
theorem SharedA.of_calls {p : Par} {b0 : ℕ} {μ μP3 μP4 μP7 μP10 : ℕ → ℤ}
    (sP3 : Seg μP3 (p.aP3 b0) (powList 3 (p.L + 1))) (fP3 : SameOutside μ μP3 (p.aP3 b0) (p.L + 1))
    (sP4 : Seg μP4 (p.aP4 b0) (powList 4 (p.L + 1)))
    (fP4 : SameOutside μP3 μP4 (p.aP4 b0) (p.L + 1))
    (sP7 : Seg μP7 (p.aP7 b0) (powList 7 (p.L + 1)))
    (fP7 : SameOutside μP4 μP7 (p.aP7 b0) (p.L + 1))
    (sP10 : Seg μP10 (p.aP10 b0) (powList 10 (p.L + 1)))
    (fP10 : SameOutside μP7 μP10 (p.aP10 b0) (p.L + 1)) : SharedA p b0 μ μP10 := by
  have hplaces := p.places b0
  have lp : ∀ b, (powList b (p.L + 1)).length = p.L + 1 := fun b => length_powList b _
  refine
    { p3 := sP3.keep (by light_keep [lp])
      p4 := sP4.keep (by light_keep [lp])
      p7 := sP7.keep (by light_keep [lp])
      p10 := sP10
      same := fun x hx => ?_ }
  rw [fP10 x (by omega), fP7 x (by omega), fP4 x (by omega), fP3 x (by omega)]

/-- The entry of pow, for a table of the powers b^0, …, b^L of a base b ≤ 10. -/
theorem SharedCallees.powTable {c : ℕ} (C : SharedCallees lim P c) {p : Par}
    (h10 : ((10 ^ (p.L + 1) : ℕ) : ℤ) ≤ lim.word) (b dst : ℕ) (μ : ℕ → ℤ)
    (one_le : 1 ≤ b := by omega) (le_ten : b ≤ 10 := by omega) (dst_pos : 1 ≤ dst := by omega)
    (dst_le : dst + (p.L + 1) ≤ lim.space := by omega) :
    ∀ d, d ≤ lim.depth → Meets lim P pPow d [b, p.L, dst] μ (c * (p.L + 1)) fun _ μ' =>
      Seg μ' dst (powList b (p.L + 1)) ∧ SameOutside μ μ' dst (p.L + 1) :=
  C.pow b p.L dst μ dst_pos dst_le one_le
    (le_trans (by exact_mod_cast Nat.pow_le_pow_left le_ten _) h10)

/-- **The first part of shared.** -/
theorem sharedA_spec (std : Std lim) {c : ℕ} (C : SharedCallees lim P c) {d : ℕ} {p : Par}
    (hmL : p.m ≤ p.L) {aX aY b0 : ℕ} (hd : d + (p.L + 3) ≤ lim.depth)
    (hsp : p.sharedEnd b0 ≤ lim.space) (h10 : ((10 ^ (p.L + 1) : ℕ) : ℤ) ≤ lim.word)
    (μ : ℕ → ℤ) :
    Ends lim P d sharedA ⟨frame (sharedLoc0 p aX aY b0), μ⟩ (sharedTimeA c p) fun σ' =>
      (∃ r, σ'.loc = frame (sharedLocA p aX aY b0 r)) ∧ SharedA p b0 μ σ'.mem := by
  have hw := std.space_le
  have h100 := std.const_le
  have hplaces := p.places b0
  have hsizes := p.sizes hmL
  have hTw := Par.ten_T_le h10
  unfold sharedA sharedTimeA sharedLoc0
  -- the addresses of the first eight areas
  light_set (p.aP3 b0 : ℕ)
  light_set (p.aP4 b0 : ℕ)
  light_set (p.aP7 b0 : ℕ)
  light_set (p.aP10 b0 : ℕ)
  light_set (p.aPAS b0 : ℕ)
  light_set (p.aPHI b0 : ℕ)
  light_set (p.aPSI b0 : ℕ)
  light_set (p.aMASK b0 : ℕ)
  -- the powers of 3, 4, 7 and 10
  light_call (C.powTable h10 3 (p.aP3 b0) μ) with rP3 μP3 ⟨sP3, fP3⟩
  light_call (C.powTable h10 4 (p.aP4 b0) μP3) with rP4 μP4 ⟨sP4, fP4⟩
  light_call (C.powTable h10 7 (p.aP7 b0) μP4) with rP7 μP7 ⟨sP7, fP7⟩
  light_call (C.powTable h10 10 (p.aP10 b0) μP7) with rP10 μP10 ⟨sP10, fP10⟩
  have hA := SharedA.of_calls sP3 fP3 sP4 fP4 sP7 fP7 sP10 fP10
  -- L - m, and then N₀ = 3^{L-m}, 10^L and 7^L from the tables
  have read : ∀ {b a i : ℕ}, Seg μP10 a (powList b (p.L + 1)) → i ≤ p.L →
      μP10 (a + i) = (b ^ i : ℕ) :=
    fun h hi => by rw [h.get (by rw [length_powList]; omega), getElem_powList]
  have hN0 : μP10 (p.aP3 b0 + p.Lo) = (p.N0 : ℕ) := read hA.p3 (by omega)
  have hT : μP10 (p.aP10 b0 + p.L) = (p.T : ℕ) := read hA.p10 le_rfl
  have hS7 : μP10 (p.aP7 b0 + p.L) = (p.S7 : ℕ) := read hA.p7 le_rfl
  light_set (p.Lo : ℕ)
  light_set (p.N0 : ℕ) using hN0
  light_set (p.T : ℕ) using hT
  light_set (p.S7 : ℕ) using hS7
  exact ⟨⟨rP10, rfl⟩, hA⟩

/-- What the six calls of the second part that write to the memory leave in it (the square root
writes nothing): each writes its own area, above the areas of the calls before it, so that all the
tables are there at the end. -/
theorem SharedB.of_calls {p : Par} {b0 : ℕ} {μ μPas μPhi μMask μBand μDig3 μDig4 : ℕ → ℤ}
    (fPas : SameOutside μ μPas (p.aPAS b0) (p.L + 2))
    (sphi : Seg μPhi (p.aPHI b0) Spec.phiFlat)
    (spsi : Seg μPhi (p.aPHI b0 + 70) Spec.psiFlat)
    (fPhi : SameOutside μPas μPhi (p.aPHI b0) 140)
    (smask : ∀ s < p.KK, SegB μMask (p.aMASK b0 + s * p.L) (Spec.unrank p.L p.m s))
    (fMask : SameOutside μPhi μMask (p.aMASK b0) (p.KK * p.L))
    (sband : ∀ I < p.N, μBand (p.aBAND b0 + I) = (I / (p.K0 * p.N0) : ℕ)
      ∧ μBand (p.aBAND b0 + p.N + I) = (I / p.N0 % p.K0 : ℕ))
    (fBand : SameOutside μMask μBand (p.aBAND b0) (2 * p.N))
    (sdig3 : ∀ I < p.N, SegN μDig3 (p.aDIG3 b0 + I * p.Lo) (ThreeSumApsp.digitList 3 p.Lo (I % 3 ^
        p.Lo)))
    (fDig3 : SameOutside μBand μDig3 (p.aDIG3 b0) (p.N * p.Lo))
    (sdig4 : ∀ x < p.D, SegN μDig4 (p.aDIG4 b0 + x * p.m) (ThreeSumApsp.digitList 4 p.m (x % 4 ^
        p.m)))
    (fDig4 : SameOutside μDig3 μDig4 (p.aDIG4 b0) (p.D * p.m)) : SharedB p b0 μ μDig4 := by
  have hplaces := p.places b0
  have lphi := Spec.length_phiFlat
  have lpsi := Spec.length_psiFlat
  -- The last memory agrees with each earlier one below the area that was written next.
  have lowDig3 : ∀ x < p.aDIG4 b0, μDig4 x = μDig3 x := fun x hx => fDig4 x (Or.inl hx)
  have lowBand : ∀ x < p.aDIG3 b0, μDig4 x = μBand x := fun x hx => by
    rw [lowDig3 x (by omega), fDig3 x (Or.inl hx)]
  have lowMask : ∀ x < p.aBAND b0, μDig4 x = μMask x := fun x hx => by
    rw [lowBand x (by omega), fBand x (Or.inl hx)]
  have lowPhi : ∀ x < p.aMASK b0, μDig4 x = μPhi x := fun x hx => by
    rw [lowMask x (by omega), fMask x (Or.inl hx)]
  refine
    { phi := sphi.congr fun i hi => lowPhi _ (by omega)
      psi := spsi.congr fun i hi => lowPhi _ (by omega)
      mask := fun s hs => (smask s hs).congr fun i hi => lowMask _ ?_
      band := fun I hI => (lowBand _ (by omega)).trans (sband I hI).1
      block := fun I hI => (lowBand _ (by omega)).trans (sband I hI).2
      dig3 := fun I hI => (sdig3 I hI).congr fun i hi => lowDig3 _ ?_
      dig4 := fun x hx => ?_
      same := fun x hx => ?_ }
  · rw [List.length_map, Spec.length_unrank] at hi
    have := Nat.mul_add_lt_mul hs hi
    omega
  · have hi' : i < p.Lo := by simpa [ThreeSumApsp.digitList] using hi
    have := Nat.mul_add_lt_mul hI hi'
    omega
  · have h := sdig4 x hx
    rwa [Nat.mod_eq_of_lt (show x < 4 ^ p.m from hx)] at h
  · show μDig4 x = μ x
    rw [fDig4 x (by omega), fDig3 x (by omega), fBand x (by omega), fMask x (by omega),
      fPhi x (by omega), fPas x (by omega)]

/-- **The second part of shared.** -/
theorem sharedB_spec (std : Std lim) {c : ℕ} (C : SharedCallees lim P c) {d : ℕ} {p : Par}
    (hmL : p.m ≤ p.L) {aX aY b0 : ℕ} (hd : d + (p.L + 3) ≤ lim.depth)
    (hsp : p.sharedEnd b0 ≤ lim.space) (h10 : ((10 ^ (p.L + 1) : ℕ) : ℤ) ≤ lim.word)
    (μ : ℕ → ℤ) (r0 : ℤ) :
    Ends lim P d sharedB ⟨frame (sharedLocA p aX aY b0 r0), μ⟩ (sharedTimeB c p) fun σ' =>
      (∃ r, σ'.loc = frame (sharedLocB p aX aY b0 r)) ∧ SharedB p b0 μ σ'.mem := by
  have hw := std.space_le
  have h100 := std.const_le
  have hplaces := p.places b0
  have hsizes := p.sizes hmL
  have eKK : p.KK = p.K0 * p.K0 := rfl
  have hTw := Par.ten_T_le h10
  unfold sharedB sharedTimeB sharedLocA
  -- K := binom(L, m)
  light_call (C.binom p.L p.m (p.aPAS b0) μ (by omega) hmL
    (le_trans (by exact_mod_cast p.two_pow_le_T) (by omega : (p.T : ℤ) ≤ lim.word)))
    with r μPas ⟨hr, fPas⟩
  obtain rfl : r = (p.K : ℕ) := hr
  -- K₀ := ⌊√K⌋ and K₀²
  light_call (C.sqrt p.K μPas (by push_cast; omega)) with r μPas' ⟨hr, hμ⟩
  obtain rfl : r = (p.K0 : ℕ) := hr
  obtain rfl : μPas = μPas' := hμ.symm
  light_set (p.KK : ℕ)
  -- the coefficients and the table of subsets
  light_call (C.coef (p.aPHI b0) μPas (by omega)) with rPhi μPhi ⟨sphi, spsi, fPhi⟩
  light_call (C.subsets p.L p.m p.KK (p.aMASK b0) μPhi (by omega) hmL p.KK_le_K
    (by push_cast; omega)) with rMask μMask ⟨smask, fMask⟩
  -- band and block of every row
  light_set (p.aBAND b0 : ℕ)
  light_set (p.aBLOCK b0 : ℕ)
  light_set (p.aDIG3 b0 : ℕ)
  light_call (C.counters p.N p.K0 p.N0 (p.aBAND b0) μMask (by omega) (by omega)
    (by omega) (by push_cast; omega)) with rBand μBand ⟨sband, fBand⟩
  -- the digits of every row and of every column
  light_call (C.digits p.N 3 p.Lo (p.aDIG3 b0) μBand (by omega) (by norm_num)
    (by push_cast; omega) (by omega)) with rDig3 μDig3 ⟨sdig3, fDig3⟩
  light_set (p.aDIG4 b0 : ℕ)
  light_call (C.digits p.D 4 p.m (p.aDIG4 b0) μDig3 (by omega) (by norm_num)
    (by push_cast; omega) (by omega)) with rDig4 μDig4 ⟨sdig4, fDig4⟩
  light_set (p.aENCA b0 : ℕ)
  exact ⟨⟨rDig4, rfl⟩,
    .of_calls fPas sphi spsi fPhi smask fMask sband fBand sdig3 fDig3 sdig4 fDig4⟩

/-- What bandArray reads of the tables. -/
theorem SharedTables.bandTables {p : Par} {b0 : ℕ} {μ : ℕ → ℤ} (h : SharedTables p b0 μ) :
    BandTables p μ (p.aMASK b0) (p.aDIG3 b0) (p.aDIG4 b0) (p.aENCA b0) := by
  have hplaces := p.places b0
  exact ⟨h.mask, h.dig3, h.dig4, by omega, by omega, by omega⟩

/-- The addresses that the shared stage hands to encodeBands: the coefficients stand at tab, and the
encodings are written from enc on. -/
@[simp] def Par.bandsArgs (p : Par) (b0 tab enc : ℕ) : BandsArgs where
  mask := p.aMASK b0
  dig3 := p.aDIG3 b0
  dig4 := p.aDIG4 b0
  arr := p.aARR b0
  zs := p.aZS b0
  tab := tab
  p7 := p.aP7 b0
  p10 := p.aP10 b0
  enc := enc

/-- What encodeBands assumes holds once the tables are there, for either of the two areas enc of
encodings. -/
theorem SharedTables.bandsPre {p : Par} {b0 tab enc : ℕ} {μ : ℕ → ℤ} {coefs : List ℤ} {V : ℤ}
    (h : SharedTables p b0 μ) (hsp : p.sharedEnd b0 ≤ lim.space) (hV0 : 0 ≤ V)
    (hVB : 7 ^ (p.L + 1) * V ≤ lim.word) (coef : Seg μ tab coefs) (coef_le : tab + 70 ≤ enc)
    (le_enc : p.aENCA b0 ≤ enc) (enc_le : enc + p.nB * p.T ≤ p.aARR b0) :
    BandsPre lim p μ (p.bandsArgs b0 tab enc) coefs V := by
  have hplaces := p.places b0
  exact
    { tables := h.bandTables.mono le_enc
      coef := coef
      coef_le := coef_le
      p7 := h.p7
      p7_le := show p.aP7 b0 + (p.L + 1) ≤ enc by omega
      p10 := h.p10
      p10_le := show p.aP10 b0 + (p.L + 1) ≤ enc by omega
      enc_le := enc_le
      arr_le := show p.aARR b0 + p.S7 ≤ p.aZS b0 by omega
      zs_le := show p.aZS b0 + p.S7 ≤ lim.space by omega
      V_nonneg := hV0
      word := hVB }

/-- The number of bands, from the band of the last row. -/
theorem nB_eq (p : Par) (hmL : p.m ≤ p.L) :
    (p.N = 0 → p.nB = 0) ∧ (0 < p.N → p.nB = (p.N - 1) / (p.K0 * p.N0) + 1) := by
  have hb : 0 < p.K0 * p.N0 := Nat.mul_pos (K0_pos hmL) (N0_pos _ _)
  have e : p.nB = (p.N + p.K0 * p.N0 - 1) / (p.K0 * p.N0) := rfl
  constructor
  · intro h
    rw [e, h, Nat.zero_add]
    exact Nat.div_eq_of_lt (by omega)
  · intro h
    rw [e, ← Nat.add_div_right _ hb]
    congr 1
    omega

/-- **The number of bands**: 0 if there is no row, and else one more than the band of the last
row. -/
theorem sharedBands_spec (std : Std lim) {d : ℕ} {p : Par} (hmL : p.m ≤ p.L) {aX aY b0 : ℕ}
    (hsp : p.sharedEnd b0 ≤ lim.space) (μ : ℕ → ℤ) (r0 : ℤ) (tb : SharedTables p b0 μ) :
    Ends lim P d sharedBands ⟨frame (sharedLocB p aX aY b0 r0), μ⟩ 13 fun σ' =>
      σ' = ⟨frame (setLocal (sharedLocB p aX aY b0 r0) Bands (p.nB : ℕ)), μ⟩ := by
  have hw := std.space_le
  have h100 := std.const_le
  have hplaces := p.places b0
  obtain ⟨hnB0, hnB1⟩ := nB_eq p hmL
  unfold sharedBands sharedLocB
  refine Ends.iteLast (fun hN => ?_) (fun hN => ?_)
  · -- nB := 0
    have hNzero : p.N = 0 := by simpa using hN
    exact Ends.setTo (p.nB : ℕ) rfl (by simp [hnB0 hNzero]; omega)
  · -- nB := mem[BAND + (N - 1)] + 1
    have hNpos : 0 < p.N := Nat.pos_of_ne_zero (by simpa using hN)
    have hlast := tb.band (p.N - 1) (by omega)
    have haddr : ((p.aBAND b0 : ℤ) + ((p.N : ℤ) - 1)).toNat = p.aBAND b0 + (p.N - 1) := by omega
    have hle : (p.N - 1) / (p.K0 * p.N0) ≤ p.N := (Nat.div_le_self _ _).trans (Nat.sub_le _ _)
    have hnB := hnB1 hNpos
    generalize (p.N - 1) / (p.K0 * p.N0) = q at hlast hle hnB
    exact Ends.setTo (p.nB : ℕ) rfl (by light_side [haddr, hlast, hnB])

/-- What the two calls of encodeBands and the stores of the directory leave in the memory. -/
theorem SharedReady.of_calls {p : Par} (hmL : p.m ≤ p.L) {aX aY b0 : ℕ}
    {X : Matrix (Fin p.N) (Fin (ThreeSumApsp.D p.m)) ℤ}
    {Y : Matrix (Fin (ThreeSumApsp.D p.m)) (Fin p.N) ℤ} {μ μEncA μEncB μDir : ℕ → ℤ}
    (tb : SharedTables p b0 μ)
    (sA : ∀ β < p.nB, Seg μEncA (p.aENCA b0 + β * p.T)
      (Spec.arrT (encodingL (bandArrayL (Spec.stdLayout hmL) X β))))
    (fEncA : SameOutside μ μEncA (p.aENCA b0) (p.sharedEnd b0 - p.aENCA b0))
    (sB : ∀ β < p.nB, Seg μEncB (p.aENCB b0 + β * p.T)
      (Spec.arrT (encodingR (bandArrayR (Spec.stdLayout hmL) Y β))))
    (fEncB : SameOutside μEncA μEncB (p.aENCB b0) (p.sharedEnd b0 - p.aENCB b0))
    (sdir : SegN μDir b0 (dirList p aX aY b0)) (fDir : SameOutside μEncB μDir b0 31) :
    SharedReady p hmL aX aY b0 X Y μDir ∧ SameOutside μ μDir b0 (p.sharedEnd b0 - b0) := by
  have hplaces := p.places b0
  have above : ∀ x, p.aP3 b0 ≤ x → μDir x = μEncB x := fun x hx => fDir x (Or.inr (by omega))
  have tbDir : SharedTables p b0 μDir := tb.congr fun x h1 h2 => by
    rw [above x h1, fEncB x (Or.inl (by omega)), fEncA x (Or.inl h2)]
  refine ⟨{ tbDir with
    dir := sdir
    encA := fun β hβ => (sA β hβ).congr fun i hi => ?_
    encB := fun β hβ => (sB β hβ).congr fun i hi => above _ (by omega) }, fun x hx => ?_⟩
  · rw [Spec.length_arrT] at hi
    have := Nat.mul_add_lt_mul hβ (show i < p.T from hi)
    rw [above _ (by omega), fEncB _ (Or.inl (by omega))]
  · show μDir x = μ x
    rw [fDir x (by omega), fEncB x (by omega), fEncA x (by omega)]

/-- **The third part of shared.** -/
theorem sharedC_spec (std : Std lim) {c : ℕ} (C : SharedCallees lim P c) {d : ℕ} {p : Par}
    (hmL : p.m ≤ p.L) {aX aY b0 : ℕ} (hd : d + (p.L + 3) ≤ lim.depth)
    (hsp : p.sharedEnd b0 ≤ lim.space) (h10 : ((10 ^ (p.L + 1) : ℕ) : ℤ) ≤ lim.word)
    (μ : ℕ → ℤ) (r0 : ℤ) {X : Matrix (Fin p.N) (Fin (ThreeSumApsp.D p.m)) ℤ}
    {Y : Matrix (Fin (ThreeSumApsp.D p.m)) (Fin p.N) ℤ} {V : ℤ} (hX : MatAt μ aX X)
    (hY : MatAt μ aY Y) (hXle : aX + p.N * p.D ≤ b0) (hYle : aY + p.D * p.N ≤ b0) (hV0 : 0 ≤ V)
    (hVX : ∀ i j, |X i j| ≤ V) (hVY : ∀ i j, |Y i j| ≤ V) (hVB : 7 ^ (p.L + 1) * V ≤ lim.word)
    (tb : SharedTables p b0 μ) :
    Ends lim P d sharedC ⟨frame (sharedLocB p aX aY b0 r0), μ⟩ (sharedTimeC c p) fun σ' =>
      SharedReady p hmL aX aY b0 X Y σ'.mem ∧ SameOutside μ σ'.mem b0 (p.sharedEnd b0 - b0) := by
  have hw := std.space_le
  have h100 := std.const_le
  have hplaces := p.places b0
  have hsizes := p.sizes hmL
  have hTw := Par.ten_T_le h10
  unfold sharedC sharedTimeC
  -- the number of bands
  refine Ends.next 13 ((sharedBands_spec std hmL hsp μ r0 tb).mono le_rfl ?_)
  rintro _ rfl
  unfold sharedLocB
  -- the last four addresses
  light_set (p.aENCB b0 : ℕ)
  light_set (p.aARR b0 : ℕ)
  light_set (p.aZS b0 : ℕ)
  light_set (p.sharedEnd b0 : ℕ)
  -- the encodings of the row bands of X
  have preA : BandsPre lim p μ (p.bandsArgs b0 (p.aPHI b0) (p.aENCA b0)) Spec.phiFlat V :=
    tb.bandsPre hsp hV0 hVB tb.phi (coef_le := by omega) (le_enc := le_rfl) (enc_le := by omega)
  light_call (C.bandsL p hmL _ aX μ X V preA hX
    (hXle.trans (show b0 ≤ p.aENCA b0 by omega)) hVX) with rEncA μEncA ⟨sA, fEncA⟩
  -- the encodings of the column bands of Y
  have lowEncA : ∀ x < p.aENCA b0, μEncA x = μ x := fun x hx => fEncA x (Or.inl hx)
  have tbEncA : SharedTables p b0 μEncA := tb.congr fun x _ hx => lowEncA x hx
  have hYle' : aY + ThreeSumApsp.D p.m * p.N ≤ p.aENCA b0 := le_trans hYle (by omega)
  have preB : BandsPre lim p μEncA (p.bandsArgs b0 (p.aPSI b0) (p.aENCB b0)) Spec.psiFlat V :=
    tbEncA.bandsPre hsp hV0 hVB tbEncA.psi (coef_le := by omega) (le_enc := by omega)
      (enc_le := by omega)
  light_call (C.bandsR p hmL _ aY μEncA Y V preB (hY.congr_below lowEncA hYle')
    (hYle.trans (show b0 ≤ p.aENCB b0 by omega)) hVY) with rEncB μEncB ⟨sB, fEncB⟩
  -- the directory
  refine (storeLocals_spec hw (base := b0) _ (by simp) _ 0 μEncB (by simp; omega)).mono
    (by simp; omega) ?_
  rintro ⟨_, μDir⟩ ⟨sdir, fDir⟩
  exact SharedReady.of_calls hmL tb sA fEncA sB fEncB (by simpa [SegN, dirList] using sdir)
    (by simpa using fDir)

/-- The time of the shared stage has the shape of its entry. -/
theorem sharedTime_le (c : ℕ) (p : Par) :
    sharedTimeA c p + (sharedTimeB c p + sharedTimeC c p) ≤ (12 * c + 600) * sharedShape p := by
  unfold sharedTimeA sharedTimeB sharedTimeC sharedShape
  -- The terms that are not in the shape: L + 1 ≤ (L + 1)², N + 1 ≤ (N + 1) (L - m + 1), 1 ≤ (L +
  -- 1)².
  have hL : p.L + 1 ≤ (p.L + 1) ^ 2 := Nat.le_self_pow (by omega) _
  have hN : p.N + 1 ≤ (p.N + 1) * (p.Lo + 1) := Nat.le_mul_of_pos_right _ (by omega)
  generalize (p.L + 1) ^ 2 = s, Nat.sqrt p.K + 1 = q, (p.KK + 1) * (p.L + 1) = u,
    (p.N + 1) * (p.Lo + 1) = w, (p.D + 1) * (p.m + 1) = x,
    p.nB * (p.T + bandArrayShape p) = y at hL hN ⊢
  have hcL := Nat.mul_le_mul_left c hL
  have hcN := Nat.mul_le_mul_left c hN
  have hc1 := Nat.mul_le_mul_left c (show 1 ≤ s by omega)
  have hy : c * (y + 1) = c * y + c := Nat.mul_succ c y
  have hright : (12 * c + 600) * (s + q + u + w + x + y) = 12 * (c * s) + 12 * (c * q)
      + 12 * (c * u) + 12 * (c * w) + 12 * (c * x) + 12 * (c * y)
      + 600 * (s + q + u + w + x + y) := by ring
  omega

/-- The tables of the first part are still there after the second part. -/
theorem SharedTables.of_parts {p : Par} {b0 : ℕ} {μ μA μB : ℕ → ℤ} (hA : SharedA p b0 μ μA)
    (hB : SharedB p b0 μA μB) : SharedTables p b0 μB := by
  have hplaces := p.places b0
  have lp : ∀ b, (powList b (p.L + 1)).length = p.L + 1 := fun b => length_powList b _
  exact
    { hB.toRowTables with
      p3 := hA.p3.keep (by light_keep [hB.same, lp])
      p4 := hA.p4.keep (by light_keep [hB.same, lp])
      p7 := hA.p7.keep (by light_keep [hB.same, lp])
      p10 := hA.p10.keep (by light_keep [hB.same, lp]) }

/-- **shared** meets its entry of the map: if every callee meets its entry with the constant c, then
shared does with the constant 12 c + 600. -/
theorem shared_entry (std : Std lim) (hP : P[pShared]? = some sharedBody) {c : ℕ}
    (C : SharedCallees lim P c) {c' : ℕ} (hc : 12 * c + 600 ≤ c') : SharedSpec lim P c' := by
  intro p hmL aX aY b0 μ X Y V pre d hd
  have hplaces := p.places b0
  refine .mono_const (.of_body hP (Ends.mono ?_ (sharedTime_le c p) fun _ h => h)) hc
  rw [← frame_append_zeros [(p.L : ℤ), p.m, p.N, p.D, aX, aY, b0] 26]
  unfold sharedBody
  -- the first part
  light_piece (sharedA_spec std C hmL hd pre.space pre.ten μ) with ⟨locA, μA⟩ ⟨⟨rA, hlocA⟩, hA⟩
  obtain rfl : locA = _ := hlocA
  dsimp only at hA
  -- the second part
  light_piece (sharedB_spec std C hmL hd pre.space pre.ten μA rA) with ⟨locB, μB⟩ ⟨⟨rB, hlocB⟩, hB⟩
  obtain rfl : locB = _ := hlocB
  dsimp only at hB
  -- the third part; the matrices lie below the block, and max V 0 bounds their entries as well
  have low : ∀ x < b0, μB x = μ x := fun x hx => by
    rw [hB.same x (Or.inl (by omega)), hA.same x (Or.inl (by omega))]
  have hVB' : 7 ^ (p.L + 1) * max V 0 ≤ lim.word := by
    rcases le_total V 0 with h | h
    · rw [max_eq_right h, mul_zero]
      exact le_trans (by norm_num) std.const_le
    · rw [max_eq_left h]
      exact pre.seven
  refine (sharedC_spec std C hmL hd pre.space pre.ten μB rB (pre.matX.congr_below low pre.belowX)
    (pre.matY.congr_below low pre.belowY) pre.belowX pre.belowY (le_max_right V 0)
    (fun i j => (pre.absX i j).trans (le_max_left _ _))
    (fun i j => (pre.absY i j).trans (le_max_left _ _)) hVB' (.of_parts hA hB)).mono (by omega) ?_
  rintro σ' ⟨hR, hf⟩
  exact ⟨hR, fun x hx => by rw [hf x hx, hB.same x (by omega), hA.same x (by omega)]⟩

end Light.Sec2

end
end

section

/-!
# A binomial coefficient, by Pascal's triangle

Section 2.3.4 needs the number K = (L choose m) of subsets of size m.  binom(L, m, pas) returns this
binomial coefficient.  The cells pas, …, pas + L hold a row of Pascal's triangle.  Row 0 is 1
followed by zeros (`binomFirst_spec`), and the next row is formed in place, from right to left, so
that the two entries that are added are still those of the old row.  `binomPlace_spec` treats one
entry, by Pascal's rule, `binomInner_spec` one row, and `binom_spec` runs through the rows;
`binom_entry` is the specification that the callers of the procedure assume.
-/

@[expose] public section

namespace Light.Sec2

variable {lim : Limits} {P : Program} {d : ℕ}

namespace Binom

/-- The local variables of binom: Levels = L, Size = m, Addr = pas (the arguments); Row is the
number of the row, and Place the place in it. -/
abbrev Levels : ℕ := 0
@[inherit_doc Levels] abbrev Size : ℕ := 1
@[inherit_doc Levels] abbrev Addr : ℕ := 2
@[inherit_doc Levels] abbrev Row : ℕ := 3
@[inherit_doc Levels] abbrev Place : ℕ := 4

end Binom

open Binom

/-- One entry of the next row: the entry above it plus the entry to the left of that. -/
def binomPlace : Stmt :=
  .store (v Addr +' v Place) (M (v Addr +' v Place) +' M (v Addr +' v Place -' k 1)) ;;
  .set Place (v Place -' k 1)

/-- The loop that turns row i of the triangle into row i + 1, from right to left. -/
def binomInner : Stmt := .while (k 0 <' v Place) binomPlace

/-- One round of the loop over the rows. -/
def binomRow : Stmt := .set Place (v Levels) ;; binomInner ;; .set Row (v Row +' k 1)

/-- Row 0 of the triangle: 1 followed by L zeros. -/
def binomFirst : Stmt :=
  .store (v Addr) (k 1) ;;
  .set Place (k 1) ;;
  .while (v Place <' v Levels +' k 1) (
    .store (v Addr +' v Place) (k 0) ;;
    .set Place (v Place +' k 1))

/-- binom(L, m, pas).  The number of the row is not set at the beginning: local variables that are
not arguments start at 0.  The result of a procedure is what it leaves in local variable 0. -/
def binomBody : Stmt :=
  binomFirst ;;
  .while (v Row <' v Levels) binomRow ;;
  .set Levels (M (v Addr +' v Size))

namespace Binom

/-! ## One row from the row before it -/

/-- The memory while row i is turned into row i + 1: the entries to the right of place p are those
of row i + 1, the others still those of row i; no cell outside the L + 2 cells that the procedure
may use has changed. -/
def Mixed (μ : ℕ → ℤ) (L pas i p : ℕ) (μ' : ℕ → ℤ) : Prop :=
  (∀ j ≤ L, μ' (pas + j) = if p < j then (((i + 1).choose j : ℕ) : ℤ) else (i.choose j : ℕ)) ∧
    SameOutside μ μ' pas (L + 2)

/-- One more entry has been replaced. -/
theorem Mixed.step {μ μ' : ℕ → ℤ} {L pas i p : ℕ} (h : Mixed μ L pas i (p + 1) μ')
    (hp : p + 1 ≤ L) :
    Mixed μ L pas i p (Function.update μ' (pas + (p + 1)) ((i + 1).choose (p + 1) : ℕ)) := by
  refine ⟨fun j hj => ?_, h.2.update ⟨by omega, by omega⟩ _⟩
  by_cases hjp : j = p + 1
  · rw [hjp, Function.update_self, if_pos (by omega)]
  · rw [Function.update_of_ne (by omega), h.1 j hj]
    exact if_congr (by omega) rfl rfl

variable {μ : ℕ → ℤ} {L m pas i : ℕ} {T : ℕ} {Q : State → Prop}

/-- The state after r entries have been replaced: the place is L - r. -/
def Inv (μ : ℕ → ℤ) (L m pas i r : ℕ) (σ : State) : Prop :=
  ∃ μ' : ℕ → ℤ, σ = ⟨frame [L, m, pas, i, (L - r : ℕ)], μ'⟩ ∧ Mixed μ L pas i (L - r) μ'

/-- **One entry**, by Pascal's rule. -/
theorem binomPlace_spec (std : Std lim) (hsp : pas + (L + 2) ≤ lim.space) (hi : i < L)
    (hw : ((2 ^ L : ℕ) : ℤ) ≤ lim.word) {r : ℕ} (hr : r < L) {σ : State}
    (h : Inv μ L m pas i r σ) :
    Ends lim P d binomPlace σ binomPlace.blockCost (Inv μ L m pas i (r + 1)) := by
  obtain ⟨μ', rfl, hI⟩ := h
  light_facts std
  obtain ⟨p, hp⟩ : ∃ p, L - r = p + 1 := ⟨L - r - 1, by omega⟩
  unfold Inv
  rw [hp] at hI ⊢
  rw [show L - (r + 1) = p by omega]
  -- The two entries that are added are still those of row i, and their sum fits in a word.
  have habove : μ' (pas + (p + 1)) = (i.choose (p + 1) : ℕ) := by
    rw [hI.1 (p + 1) (by omega), if_neg (by omega)]
  have hleft : μ' (pas + p) = (i.choose p : ℕ) := by rw [hI.1 p (by omega), if_neg (by omega)]
  have hsum : (i + 1).choose (p + 1) = i.choose p + i.choose (p + 1) := Nat.choose_succ_succ' i p
  have hfits : (i + 1).choose (p + 1) ≤ 2 ^ L :=
    (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by norm_num) hi)
  have haddr : ((pas : ℤ) + ((p : ℤ) + 1) - 1).toNat = pas + p := by omega
  have haddr' : ((pas : ℤ) + ((p : ℤ) + 1)).toNat = pas + (p + 1) := by omega
  unfold binomPlace
  -- mem[pas + Place] := mem[pas + Place] + mem[pas + Place - 1]; Place := Place - 1
  light_store (pas + (p + 1)) ((i + 1).choose (p + 1) : ℕ) using habove, hleft, haddr, haddr', hsum
  light_set p
  exact ⟨_, rfl, hI.step (by omega)⟩

/-- **One row**: the loop over the places turns row i of the triangle into row i + 1. -/
theorem binomInner_spec (std : Std lim) (hsp : pas + (L + 2) ≤ lim.space) (hi : i < L)
    (hw : ((2 ^ L : ℕ) : ℤ) ≤ lim.word) (hrow : ∀ j ≤ L, μ (pas + j) = (i.choose j : ℕ))
    (done : ∀ μ' : ℕ → ℤ, (∀ j ≤ L, μ' (pas + j) = ((i + 1).choose j : ℕ)) →
      SameOutside μ μ' pas (L + 2) → Q ⟨frame [L, m, pas, i, 0], μ'⟩)
    (hT : 23 * L + 4 ≤ T) :
    Ends lim P d binomInner ⟨frame [L, m, pas, i, L], μ⟩ T Q := by
  have h100 := std.const_le
  -- while 0 < Place
  refine Ends.whileConst (Inv μ L m pas i) L binomPlace.blockCost ?start ?round ?done
    (by simp [binomPlace]; omega)
  case start => exact ⟨μ, rfl, fun j hj => by rw [if_neg (by omega), hrow j hj], .refl⟩
  case round =>
    intro r σ hr h
    have hplace := binomPlace_spec (P := P) (d := d) std hsp hi hw hr h
    obtain ⟨μ', rfl, -⟩ := h
    exact ⟨by light_side, by light_side, hplace⟩
  case done =>
    rintro _ ⟨μ', rfl, hcells, same⟩
    refine ⟨by light_side, by light_side, ?_⟩
    have hdone := done μ' (fun j hj => ?_) same
    · simpa using hdone
    · -- Entry 0 is 1 in every row.
      rw [hcells j hj, Nat.sub_self]
      split_ifs with hj0
      · rfl
      · rw [show j = 0 by omega, Nat.choose_zero_right, Nat.choose_zero_right]

/-! ## The loop over the rows -/

/-- The state before round i: the cells hold row i of the triangle. -/
def RowAt (μ : ℕ → ℤ) (L m pas i : ℕ) (σ : State) : Prop :=
  ∃ (p : ℤ) (μ' : ℕ → ℤ), σ = ⟨frame [L, m, pas, i, p], μ'⟩ ∧
    (∀ j ≤ L, μ' (pas + j) = (i.choose j : ℕ)) ∧ SameOutside μ μ' pas (L + 2)

/-- The time of one round of the loop over the rows. -/
def tRow (L : ℕ) : ℕ := 23 * L + 10

/-- **One round of the loop over the rows** turns row `i` of the triangle into row `i + 1`. -/
theorem binomRow_spec (std : Std lim) (hsp : pas + (L + 2) ≤ lim.space) (hi : i < L)
    (hw : ((2 ^ L : ℕ) : ℤ) ≤ lim.word) {σ : State} (h : RowAt μ L m pas i σ) :
    Ends lim P d binomRow σ (tRow L) (RowAt μ L m pas (i + 1)) := by
  obtain ⟨p, μ', rfl, hrow, same⟩ := h
  light_facts std
  unfold binomRow tRow
  -- Place := L
  light_set L
  refine Ends.next _ (binomInner_spec std hsp hi hw hrow ?_ le_rfl)
  intro μ'' hnew same'
  -- Row := Row + 1
  light_set (i + 1 : ℕ)
  exact ⟨_, _, rfl, hnew, same.trans same'⟩

/-- **Row 0** of the triangle is written: 1 followed by `L` zeros. -/
theorem binomFirst_spec (std : Std lim) (hsp : pas + (L + 2) ≤ lim.space)
    (done : ∀ σ, RowAt μ L m pas 0 σ → Q σ) (hT : 15 * L + 11 ≤ T) :
    Ends lim P d binomFirst ⟨frame [L, m, pas], μ⟩ T Q := by
  light_facts std
  -- mem[pas] := 1; Place := 1; while Place < L + 1
  light_store pas 1
  light_set (0 + 1 : ℕ)
  refine Ends.whileBlock
    (fun q σ => σ = ⟨frame [L, m, pas, 0, (q + 1 : ℕ)],
      wrote (Function.update μ pas 1) (pas + 1) (fun _ => 0) q⟩) L ?start ?round ?done
  case start =>
    rw [wrote_zero]
    rfl
  case round =>
    rintro q _ hq rfl
    have haddr : ((pas : ℤ) + ((q : ℤ) + 1)).toNat = pas + 1 + q := by omega
    -- mem[pas + Place] := 0; Place := Place + 1
    exact ⟨by light_side, by light_side, by light_side,
      by simp [update_frame_setLocal, ← wrote_succ, haddr]⟩
  case done =>
    rintro _ rfl
    refine ⟨by light_side, by light_side, done _ ⟨_, _, rfl, fun j hj => ?_,
      (SameOutside.refl.update ⟨by omega, by omega⟩ 1).trans
        ((sameOutside_wrote le_rfl).mono (by omega) (by omega))⟩⟩
    -- (0 choose 0) = 1, and (0 choose j + 1) = 0.
    cases j with
    | zero => rw [wrote_rest (Or.inl (by omega)), Nat.add_zero, Function.update_self]; rfl
    | succ j => rw [← Nat.add_assoc, Nat.add_right_comm, wrote_done (by omega)]; rfl

end Binom

variable {μ : ℕ → ℤ} {L m pas : ℕ}

/-- **binom** returns (L choose m) and changes no cell outside the L + 2 cells from pas. -/
theorem binom_spec (std : Std lim) (hsp : pas + (L + 2) ≤ lim.space) (hm : m ≤ L)
    (hw : ((2 ^ L : ℕ) : ℤ) ≤ lim.word) :
    Ends lim P d binomBody ⟨frame [L, m, pas], μ⟩ (30 * (L + 1) ^ 2) fun σ' =>
      σ'.loc 0 = (L.choose m : ℕ) ∧ SameOutside μ σ'.mem pas (L + 2) := by
  light_facts std
  -- Row 0.
  refine Ends.next _ (binomFirst_spec std hsp ?_ le_rfl) (by ring_nf; omega)
  intro σ hfirst
  -- while Row < L; the L rounds take L (23 L + 14) steps
  refine Ends.next _ (Ends.whileConst (RowAt μ L m pas) L (tRow L) hfirst ?round ?done le_rfl)
    (by simp [tRow]; ring_nf; omega)
  case round =>
    intro i σ hi h
    have hrow := binomRow_spec (P := P) (d := d) std hsp hi hw h
    obtain ⟨p, μ', rfl, -⟩ := h
    exact ⟨by light_side, by light_side, hrow⟩
  case done =>
    rintro _ ⟨p, μ', rfl, hrow, same⟩
    refine ⟨by light_side, by light_side, ?_⟩
    -- The result: local 0 := mem[pas + m]
    exact Ends.setTo (L.choose m : ℕ) ⟨by simp, same⟩
      (by light_side [hrow m hm]) (by simp [tRow]; ring_nf; omega)

/-- **The specification that the callers of binom assume.** -/
theorem binom_entry (std : Std lim) (hP : P[pBinom]? = some binomBody) {c : ℕ} (hc : 30 ≤ c) :
    BinomSpec lim P c :=
  fun _ _ _ _ hsp hm hw _ _ => .mono_const (.of_body hP (binom_spec std hsp hm hw)) hc

end Light.Sec2

end
end

section

/-!
# The tables of the coefficients of Schönhage's identity

Section 2.2 defines, for each of the ten terms λ of Schönhage's identity, two linear forms φ_λ and
ψ_λ in seven variables each; step (2) of the recursion applies them.  coef(phi) writes the
coefficient φ_λ(s) of the variable number s < 7 in the form of the term number λ < 10 to the cell
phi + 7 λ + s, and ψ_λ(t) to the cell phi + 70 + 7 λ + t.  The body is a straight line of 140
stores, made from the two tables `Spec.phiTable` and `Spec.psiTable`.  `storeSigns_spec` treats
such a line of stores by induction on the list, and `coef_entry`, the specification that the callers
of the procedure assume, applies it to the two tables.
-/

@[expose] public section

namespace Light.Sec2

open ThreeSumApsp

variable {lim : Limits} {P : Program} {d : ℕ}

/-- A coefficient as an expression: 1, 0, or 0 - 1. -/
def signExpr (x : ℤ) : Expr := if x = 1 then k 1 else if x = 0 then k 0 else k 0 -' k 1

/-- The only local variable of coef: its argument phi. -/
abbrev Coef.Dest : ℕ := 0

open Coef in
/-- Stores the numbers of the list l, each of them 1, 0 or -1, into the cells from phi + i on. -/
def storeSigns : ℕ → List ℤ → Stmt
  | _, [] => .skip
  | i, x :: l => .store (v Dest +' k i) (signExpr x) ;; storeSigns (i + 1) l

/-- coef(phi). -/
def coefBody : Stmt := storeSigns 0 (Spec.phiFlat ++ Spec.psiFlat)

/-- A coefficient's expression stays within the limits and gives the coefficient. -/
private theorem signExpr_gives (h1 : (1 : ℤ) ≤ lim.word) {x : ℤ} (hx : x = 1 ∨ x = 0 ∨ x = -1)
    (σ : State) : (signExpr x).Gives lim σ x := by
  rcases hx with rfl | rfl | rfl <;> simp [signExpr] <;> omega

/-- A coefficient's expression costs at most 3 steps. -/
private theorem signExpr_cost (x : ℤ) : (signExpr x).cost ≤ 3 := by
  unfold signExpr
  split_ifs <;> simp

/-- **storeSigns** writes the list to the cells from base + i on, changes nothing else, and takes
at most 7 steps for each number. -/
theorem storeSigns_spec (std : Std lim) {base : ℕ} (l : List ℤ) (i : ℕ) (μ : ℕ → ℤ)
    (hl : ∀ x ∈ l, x = 1 ∨ x = 0 ∨ x = -1) (hsp : base + i + l.length ≤ lim.space) :
    Ends lim P d (storeSigns i l) ⟨frame [base], μ⟩ (7 * l.length) fun σ' =>
      Seg σ'.mem (base + i) l ∧ SameOutside μ σ'.mem (base + i) l.length := by
  light_facts std
  induction l generalizing i μ with
  | nil => exact Ends.skip ⟨Seg.nil, .refl⟩
  | cons x l ih =>
    rw [List.length_cons] at hsp ⊢
    have hcost := signExpr_cost x
    -- mem[phi + i] := x, in at most 7 steps, and then the rest of the list
    refine Ends.storeToThen (base + i) x
      ((ih (i + 1) _ (fun y hy => hl y (List.mem_cons_of_mem _ hy)) (by omega)).mono
        (by simp; omega) ?_)
      (he := ⟨by light_side, signExpr_gives (by omega) (hl x List.mem_cons_self) _, by omega⟩)
      (hT := by simp; omega)
    rintro σ' ⟨hrest, same⟩
    refine ⟨seg_cons.2 ⟨?_, by rwa [Nat.add_assoc]⟩, fun b hb => ?_⟩
    · rw [same (base + i) (Or.inl (by omega)), Function.update_self]
    · rw [same b (by omega), Function.update_of_ne (by omega)]

/-- All coefficients are 1, 0 or -1. -/
private theorem coef_signs :
    ∀ x ∈ Spec.phiFlat ++ Spec.psiFlat, x = 1 ∨ x = 0 ∨ x = -1 := by
  simp [Spec.phiFlat, Spec.psiFlat, Spec.phiTable, Spec.psiTable]

/-- **coef** writes the two tables and changes nothing else, in 7 · 140 steps: the specification
that its callers assume. -/
theorem coef_entry (std : Std lim) (hP : P[pCoef]? = some coefBody) {c : ℕ} (hc : 980 ≤ c) :
    CoefSpec lim P c := by
  intro phi μ hsp d _
  have hlen : (Spec.phiFlat ++ Spec.psiFlat).length = 140 := by simp
  have hphi := Spec.length_phiFlat
  refine ⟨coefBody, hP, (storeSigns_spec std _ 0 μ coef_signs (by omega)).mono (by omega) ?_⟩
  rintro σ' ⟨hcells, same⟩
  rw [Nat.add_zero] at hcells same
  obtain ⟨hphiCells, hpsiCells⟩ := seg_append.1 hcells
  exact ⟨hphiCells, hphi ▸ hpsiCells, hlen ▸ same⟩

end Light.Sec2

end
end

section

/-!
# Tables of digits, by an odometer

The programs for Theorem 5 turn the number of a row or of a column into a string ("locate the output
strings", in the proof of Theorem 5), so they need the digits of these numbers in base 3 and in
base 4. digits(n, b, len, dst) writes, for every x < n, the len digits of x % b^len in base b, most
significant first, to the len cells from dst + x * len.  There is no division: row 0 is zero, and
row x + 1 is row x plus one, formed from the least significant digit on with a carry.

* The pure side: `carryInto b j x` is the carry into the place of weight b^j when 1 is added to x,
  defined as the routine computes it, and `placeDigit_succ` says that a place of x plus its carry,
  reduced if it reaches b, is the place of x + 1.
* `digitsPlace_spec` treats one place, `digitsInner_spec` one row, `digitsZero_spec` row 0, and
  `digits_spec` runs through the rows; `digits_entry` is the specification that the callers of the
  procedure assume.
-/

@[expose] public section

open ThreeSumApsp

namespace Light.Sec2

namespace Digits

/-! ## Adding 1 to a number, place by place -/

/-- The digit of weight b^j of x. -/
def placeDigit (b j x : ℕ) : ℕ := x / b ^ j % b

/-- The carry into the digit of weight b^j when 1 is added to x: 1 into the last place, and then 1
as long as the digit plus the carry reaches b. -/
def carryInto (b : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | j + 1, x => if placeDigit b j x + carryInto b j x < b then 0 else 1

/-- A digit is less than the base. -/
private theorem placeDigit_lt {b : ℕ} (hb : 0 < b) (j x : ℕ) : placeDigit b j x < b :=
  Nat.mod_lt _ hb

/-- A carry is 0 or 1. -/
private theorem carryInto_le_one (b j x : ℕ) : carryInto b j x ≤ 1 := by
  cases j with
  | zero => exact le_rfl
  | succ j =>
    rw [carryInto]
    split_ifs <;> omega

/-- Adding a carry c to q: the last digit of q grows by c, or becomes 0 and gives a carry. -/
private theorem add_carry {b : ℕ} (hb : 0 < b) (q : ℕ) {c : ℕ} (hc : c ≤ 1) :
    (q + c) / b = q / b + (if q % b + c < b then 0 else 1) ∧
      (q + c) % b = if q % b + c < b then q % b + c else 0 := by
  have hlt : q % b < b := Nat.mod_lt q hb
  obtain rfl | rfl : c = 0 ∨ c = 1 := by omega
  · simp [hlt]
  · split_ifs with h
    · exact Nat.succ_div_mod_of_lt h
    · exact Nat.succ_div_mod_of_eq (by omega)

/-- The digits of x + 1 from the place of weight b^j on are those of x plus the carry. -/
private theorem succ_div_pow {b : ℕ} (hb : 0 < b) (j x : ℕ) :
    (x + 1) / b ^ j = x / b ^ j + carryInto b j x := by
  induction j with
  | zero => simp [carryInto]
  | succ j ih =>
    rw [pow_succ, ← Nat.div_div_eq_div_mul, ih, (add_carry hb _ (carryInto_le_one b j x)).1,
      Nat.div_div_eq_div_mul]
    rfl

/-- **One place of the odometer.**  The digit of x + 1 is the digit of x plus the carry, or 0 if
this reaches b. -/
theorem placeDigit_succ {b : ℕ} (hb : 0 < b) (j x : ℕ) :
    placeDigit b j (x + 1) =
      if placeDigit b j x + carryInto b j x < b then placeDigit b j x + carryInto b j x else 0 := by
  rw [placeDigit, succ_div_pow hb, (add_carry hb _ (carryInto_le_one b j x)).2]
  rfl

/-- The digits below place len do not change when the number is reduced modulo b^len. -/
private theorem mod_pow_div_mod (b c : ℕ) {j len : ℕ} (hj : j < len) :
    c % b ^ len / b ^ j % b = c / b ^ j % b := by
  obtain ⟨e, rfl⟩ : ∃ e, len = j + (e + 1) := ⟨len - j - 1, by omega⟩
  rw [Nat.pow_add, Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ (dvd_pow_self b e.succ_ne_zero)]

/-- The entry number q of the row of x. -/
private theorem getElem_digitList {b len x q : ℕ} (hq : q < len)
    (h : q < (ThreeSumApsp.digitList b len (x % b ^ len)).length) :
    (ThreeSumApsp.digitList b len (x % b ^ len))[q] = placeDigit b (len - 1 - q) x := by
  simp [ThreeSumApsp.digitList, ThreeSumApsp.digit, placeDigit,
    mod_pow_div_mod b x (show len - 1 - q < len by omega)]

/-! ## The program -/

/-- The local variables of digits: Total = n, Base = b, Len = len, Dest = dst (the arguments); Row
is the number of the row being written, Cur its address and Prev the address of the row before it;
Place is the place, Carry the carry into it, and Digit the new digit. -/
abbrev Total : ℕ := 0
@[inherit_doc Total] abbrev Base : ℕ := 1
@[inherit_doc Total] abbrev Len : ℕ := 2
@[inherit_doc Total] abbrev Dest : ℕ := 3
@[inherit_doc Total] abbrev Row : ℕ := 4
@[inherit_doc Total] abbrev Cur : ℕ := 5
@[inherit_doc Total] abbrev Prev : ℕ := 6
@[inherit_doc Total] abbrev Place : ℕ := 7
@[inherit_doc Total] abbrev Carry : ℕ := 8
@[inherit_doc Total] abbrev Digit : ℕ := 9

end Digits

open Digits

variable {lim : Limits} {P : Program} {d : ℕ}

/-- One place of the new row: the digit of the row before it plus the carry, or 0 if this reaches
b; in the second case the carry stays 1. -/
def digitsPlace : Stmt :=
  .set Place (v Place -' k 1) ;;
  .set Digit (M (v Prev +' v Place) +' v Carry) ;;
  .ite (v Digit <' v Base) (
    .store (v Cur +' v Place) (v Digit) ;;
    .set Carry (k 0)) (
    .store (v Cur +' v Place) (k 0))

/-- The loop that forms one row from the row before it, from the last place on. -/
def digitsInner : Stmt := .while (k 0 <' v Place) digitsPlace

/-- One round of the loop over the rows. -/
def digitsRow : Stmt :=
  .set Place (v Len) ;;
  .set Carry (k 1) ;;
  digitsInner ;;
  .set Row (v Row +' k 1) ;;
  .set Prev (v Cur) ;;
  .set Cur (v Cur +' v Len)

/-- Row 0 is zero.  The place is not set at the beginning: local variables that are not arguments
start at 0. -/
def digitsZero : Stmt :=
  .while (v Place <' v Len) (
    .store (v Dest +' v Place) (k 0) ;;
    .set Place (v Place +' k 1))

/-- digits(n, b, len, dst). -/
def digitsBody : Stmt :=
  .ite (k 0 <' v Total) (
    digitsZero ;;
    .set Row (k 1) ;;
    .set Prev (v Dest) ;;
    .set Cur (v Dest +' v Len) ;;
    .while (v Row <' v Total) digitsRow) .skip

namespace Digits

/-! ## One row from the row before it -/

/-- The memory after r places of the row of y + 1 have been written to the len cells from cur, from
the last place on; no other cell has changed. -/
def Placed (μ : ℕ → ℤ) (b len cur y r : ℕ) (μ' : ℕ → ℤ) : Prop :=
  (∀ j < r, μ' (cur + (len - 1 - j)) = (placeDigit b j (y + 1) : ℕ)) ∧ SameOutside μ μ' cur len

/-- One more place. -/
theorem Placed.step {μ μ' : ℕ → ℤ} {b len cur y r : ℕ} (h : Placed μ b len cur y r μ')
    (hr : r < len) :
    Placed μ b len cur y (r + 1)
      (Function.update μ' (cur + (len - 1 - r)) (placeDigit b r (y + 1) : ℕ)) := by
  refine ⟨fun j hj => ?_, h.2.update ⟨by omega, by omega⟩ _⟩
  rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
  · rw [Function.update_of_ne (by omega)]
    exact h.1 j hj
  · exact Function.update_self ..

/-- The state after r places: the place is len - r, and the carry is the carry into place r. -/
def Inv (μ : ℕ → ℤ) (n b len dst row cur prev y r : ℕ) (σ : State) : Prop :=
  ∃ (x : ℤ) (μ' : ℕ → ℤ),
    σ = ⟨frame [n, b, len, dst, row, cur, prev, (len - r : ℕ), carryInto b r y, x], μ'⟩ ∧
      Placed μ b len cur y r μ'

variable {μ : ℕ → ℤ} {n b len dst row cur prev y : ℕ} {T : ℕ} {Q : State → Prop}

/-- **One place** of the new row is written, and the carry into the next place is formed. -/
theorem digitsPlace_spec (std : Std lim) (hb : 2 ≤ b) (hbw : (b : ℤ) ≤ lim.word)
    (hcur : cur + len ≤ lim.space) (hprev : prev + len ≤ cur)
    (hrow : ∀ q < len, μ (prev + q) = (placeDigit b (len - 1 - q) y : ℕ)) {r : ℕ} (hr : r < len)
    {σ : State} (h : Inv μ n b len dst row cur prev y r σ) :
    Ends lim P d digitsPlace σ digitsPlace.blockCost
      (Inv μ n b len dst row cur prev y (r + 1)) := by
  obtain ⟨x, μ', rfl, hI⟩ := h
  light_facts std
  have hdigit := placeDigit_lt (show 0 < b by omega) r y
  have hcarry := carryInto_le_one b r y
  have hnew := placeDigit_succ (show 0 < b by omega) r y
  have hstep := hI.step hr
  rw [show len - 1 - r = len - (r + 1) by omega, hnew] at hstep
  -- The digit of the row before has not been overwritten.
  have hread : μ' (prev + (len - (r + 1))) = (placeDigit b r y : ℕ) := by
    rw [hI.2 _ (Or.inl (by omega)), hrow _ (by omega), show len - 1 - (len - (r + 1)) = r by omega]
  unfold digitsPlace
  -- Place := Place - 1; Digit := mem[Prev + Place] + Carry
  light_set (len - (r + 1) : ℕ)
  light_set (placeDigit b r y + carryInto b r y : ℕ) using hread
  -- if Digit < b
  refine Ends.iteLast (fun hc => ?_) fun hc => ?_
  · -- No carry out of this place: mem[Cur + Place] := Digit; Carry := 0
    have hlt : placeDigit b r y + carryInto b r y < b := by simp at hc; omega
    rw [if_pos hlt] at hstep
    refine Ends.storeToThen (cur + (len - (r + 1))) ((placeDigit b r y + carryInto b r y : ℕ) : ℤ)
      (Ends.setTo ((0 : ℕ) : ℤ) ⟨((placeDigit b r y + carryInto b r y : ℕ) : ℤ), _, ?_, hstep⟩)
    rw [carryInto, if_pos hlt]
    rfl
  · -- A carry out of this place, so the carry into it was 1 and stays: mem[Cur + Place] := 0
    have hlt : ¬ placeDigit b r y + carryInto b r y < b := by simp at hc; omega
    rw [if_neg hlt] at hstep
    refine Ends.storeTo (cur + (len - (r + 1))) ((0 : ℕ) : ℤ)
      ⟨((placeDigit b r y + carryInto b r y : ℕ) : ℤ), _, ?_, hstep⟩
    rw [carryInto, if_neg hlt, show carryInto b r y = 1 by omega]
    rfl

/-- **One row**: the loop over the places writes the row of y + 1 to the len cells from cur, from
the row of y in the len cells from prev. -/
theorem digitsInner_spec (std : Std lim) (hb : 2 ≤ b) (hbw : (b : ℤ) ≤ lim.word)
    (hcur : cur + len ≤ lim.space) (hprev : prev + len ≤ cur)
    (hrow : ∀ q < len, μ (prev + q) = (placeDigit b (len - 1 - q) y : ℕ)) {x₀ : ℤ}
    (done : ∀ (c x : ℤ) (μ' : ℕ → ℤ),
      (∀ q < len, μ' (cur + q) = (placeDigit b (len - 1 - q) (y + 1) : ℕ)) →
      SameOutside μ μ' cur len → Q ⟨frame [n, b, len, dst, row, cur, prev, 0, c, x], μ'⟩)
    (hT : 26 * len + 4 ≤ T) :
    Ends lim P d digitsInner ⟨frame [n, b, len, dst, row, cur, prev, len, 1, x₀], μ⟩ T Q := by
  have h100 := std.const_le
  -- while 0 < Place
  refine Ends.whileConst (Inv μ n b len dst row cur prev y) len digitsPlace.blockCost ?start ?round
    ?done
    (by simp [digitsPlace]; omega)
  case start => exact ⟨x₀, μ, rfl, fun j hj => absurd hj (by omega), .refl⟩
  case round =>
    intro r σ hr h
    have hplace := digitsPlace_spec (P := P) (d := d) std hb hbw hcur hprev hrow hr h
    obtain ⟨x, μ', rfl, -⟩ := h
    exact ⟨by light_side, by light_side, hplace⟩
  case done =>
    rintro _ ⟨x, μ', rfl, hcells, same⟩
    refine ⟨by light_side, by light_side, ?_⟩
    have hdone := done (carryInto b len y) x μ' (fun q hq => ?_) same
    · simpa using hdone
    · rw [← hcells (len - 1 - q) (by omega), show len - 1 - (len - 1 - q) = q by omega]

/-! ## The loop over the rows -/

/-- The state after the rows 0, …, i have been written: they stand in the table, and no cell outside
the table has changed. -/
def RowsDone (μ : ℕ → ℤ) (n b len dst i : ℕ) (σ : State) : Prop :=
  ∃ (p c x : ℤ) (μ' : ℕ → ℤ), σ = ⟨frame [n, b, len, dst, (i + 1 : ℕ), (dst + (i + 1) * len : ℕ),
      (dst + i * len : ℕ), p, c, x], μ'⟩ ∧
    (∀ y < i + 1, ∀ q < len, μ' (dst + y * len + q) = (placeDigit b (len - 1 - q) y : ℕ)) ∧
    SameOutside μ μ' dst (n * len)

/-- The time of one round of the loop over the rows. -/
def tRow (len : ℕ) : ℕ := 26 * len + 18

/-- **One round of the loop over the rows** writes row `i + 1`, the digits of `i + 1`, from row
`i`. -/
theorem digitsRow_spec (std : Std lim) (hb : 2 ≤ b) (hbw : (b : ℤ) ≤ lim.word)
    (hsp : dst + n * len ≤ lim.space) (hnw : (n : ℤ) ≤ lim.word) {i : ℕ} (hi : i + 1 < n)
    {σ : State} (h : RowsDone μ n b len dst i σ) :
    Ends lim P d digitsRow σ (tRow len) (RowsDone μ n b len dst (i + 1)) := by
  obtain ⟨p, c, x, μ', rfl, hrows, same⟩ := h
  light_facts std
  have hroom : (i + 1) * len + len ≤ n * len := Nat.mul_add_le_mul hi le_rfl
  have hsucc : (i + 1) * len = i * len + len := Nat.succ_mul i len
  unfold digitsRow tRow
  -- Place := len; Carry := 1
  light_set len
  light_set 1
  -- while 0 < Place
  refine Ends.next _ (digitsInner_spec (y := i) std hb hbw (by omega) (by omega)
    (fun q hq => hrows i (by omega) q hq) ?_ le_rfl)
  intro c' x' μ'' hnew same'
  -- Row := Row + 1; Prev := Cur; Cur := Cur + len
  light_set (i + 1 + 1 : ℕ)
  light_set (dst + (i + 1) * len : ℕ)
  light_set (dst + (i + 1 + 1) * len : ℕ) using Nat.succ_mul
  refine ⟨_, _, _, _, rfl, fun y hy q hq => ?_,
      same.trans (same'.mono (by omega) (by omega))⟩
  rcases Nat.lt_succ_iff_lt_or_eq.1 hy with hy | rfl
  · -- An earlier row lies before the cells that were written.
    have hbefore : y * len + len ≤ (i + 1) * len := Nat.mul_add_le_mul hy le_rfl
    rw [same' _ (Or.inl (by omega))]
    exact hrows y hy q hq
  · exact hnew q hq

/-- **Row 0** is zero. -/
theorem digitsZero_spec (std : Std lim) (hsp : dst + len ≤ lim.space)
    (done : Q ⟨frame [n, b, len, dst, 0, 0, 0, len], wrote μ dst (fun _ => 0) len⟩)
    (hT : 13 * len + 4 ≤ T) :
    Ends lim P d digitsZero ⟨frame [n, b, len, dst], μ⟩ T Q := by
  light_facts std
  -- while Place < len
  refine Ends.whileBlock (fun q σ => σ =
    ⟨frame [n, b, len, dst, 0, 0, 0, q], wrote μ dst (fun _ => 0) q⟩) len ?start ?round ?done
  case start =>
    -- The place starts at 0.
    rw [wrote_zero, ← frame_append_zeros _ 4]
    rfl
  case round =>
    rintro q _ hq rfl
    -- mem[dst + Place] := 0; Place := Place + 1
    exact ⟨by light_side, by light_side, by light_side,
      by simp [update_frame_setLocal, ← wrote_succ]⟩
  case done =>
    rintro _ rfl
    exact ⟨by light_side, by light_side, done⟩

end Digits

variable {μ : ℕ → ℤ} {n b len dst : ℕ}

/-- **digits** writes the table of digits and changes nothing else. -/
theorem digits_spec (std : Std lim) (hsp : dst + n * len ≤ lim.space) (hb : 2 ≤ b)
    (hbw : (b : ℤ) ≤ lim.word) (hnw : (n : ℤ) ≤ lim.word) :
    Ends lim P d digitsBody ⟨frame [n, b, len, dst], μ⟩ (60 * ((n + 1) * (len + 1))) fun σ' =>
      (∀ x < n, SegN σ'.mem (dst + x * len) (ThreeSumApsp.digitList b len (x % b ^ len))) ∧
        SameOutside μ σ'.mem dst (n * len) := by
  light_facts std
  -- if 0 < n
  refine Ends.iteLast (fun hpos => ?_) fun hzero => Ends.skip
    ⟨fun x hx => absurd hx (by simp at hzero; omega), .refl⟩
  obtain ⟨t, rfl⟩ : ∃ t, n = t + 1 := ⟨n - 1, by simp at hpos; omega⟩
  have hlen : (t + 1) * len = t * len + len := Nat.succ_mul t len
  -- Row 0.
  refine Ends.next _ (digitsZero_spec std (by omega) ?_ le_rfl) (by simp; ring_nf; omega)
  -- Row := 1; Prev := dst; Cur := dst + len, written as the invariant at i = 0 has them
  light_set (0 + 1 : ℕ)
  light_set (dst + 0 * len : ℕ)
  light_set (dst + (0 + 1) * len : ℕ)
  -- while Row < n; the n - 1 rounds take (n - 1) (26 len + 22) steps
  refine Ends.whileConst (RowsDone μ (t + 1) b len dst) t (tRow len) ?start ?round ?done
    (by simp [tRow]; ring_nf; omega)
  case start =>
    refine ⟨len, 0, 0, wrote μ dst (fun _ => 0) len, ?_, fun y hy q hq => ?_,
      sameOutside_wrote (hlen ▸ Nat.le_add_left ..)⟩
    · -- The carry and the digit start at 0.
      rw [← frame_append_zeros _ 2]
      rfl
    · obtain rfl : y = 0 := by omega
      rw [Nat.zero_mul, Nat.add_zero, wrote_done hq]
      simp [placeDigit]
  case round =>
    intro i σ hi h
    have hrow := digitsRow_spec (P := P) (d := d) std hb hbw hsp hnw (by omega) h
    obtain ⟨p, c, x, μ', rfl, -⟩ := h
    exact ⟨by light_side, by light_side, hrow⟩
  case done =>
    rintro _ ⟨p, c, x, μ', rfl, hrows, same⟩
    refine ⟨by light_side, by light_side, fun y hy q hq => ?_, same⟩
    have hq' : q < len := by simpa [ThreeSumApsp.digitList] using hq
    rw [List.getElem_map, getElem_digitList hq']
    exact hrows y hy q hq'

/-- **The specification that the callers of digits assume.** -/
theorem digits_entry (std : Std lim) (hP : P[pDigits]? = some digitsBody) {c : ℕ} (hc : 60 ≤ c) :
    DigitsSpec lim P c :=
  fun _ _ _ _ _ hsp hb hbw hnw _ _ => .mono_const (.of_body hP (digits_spec std hsp hb hbw hnw)) hc

end Light.Sec2

end
end

section

/-!
# The table of subsets

Section 2.3.4: "We fix K₀² ≤ K distinct subsets of {1, …, L} of size m, one for each block product
of the grid, the same in every tile."  Section 2.4.4 counts the time to "list the K₀² subsets".
subsets(L, m, KK, mask), which is called with KK = K₀², writes the first KK masks of the enumeration
`Spec.unrank`, one after the other, as 0/1 cells from mask.  Row 0 is m ones followed by zeros
(`firstRow_spec`).  Each further row is made from the row before it: one pass from the end of the
old row finds the last 1 that is followed by a 0 (`scan_spec`), and one pass writes the new row
(`write_spec`).  There is no arithmetic on the entries, and a row takes O(L) steps.  What the two
passes compute is described without a program by `scanAt` and `newCell`, with the facts
`bit_unrank_succ` and `scanAt_fits`; here each pass is connected with this description,
`tableRow_spec` treats one row, and `subsetTable_spec` runs through the rows.  `subsets_entry` is
the specification that the callers of the procedure assume.
-/

@[expose] public section

open ThreeSumApsp.Spec.Subsets

namespace Light.Sec2.Subsets

open ThreeSumApsp

variable {lim : Limits} {P : Program} {d : ℕ}

/-! ## The program -/

/-- The local variables of subsets: Levels = L, Size = m, Rows = KK, Table = mask (the arguments);
Row is the number of the current row and Addr its address; Phase, Ones and Pos are the state of the
scan (phase, number of ones at the end, position found); Cell is the counter of the inner loops. -/
abbrev Levels : ℕ := 0
@[inherit_doc Levels] abbrev Size : ℕ := 1
@[inherit_doc Levels] abbrev Rows : ℕ := 2
@[inherit_doc Levels] abbrev Table : ℕ := 3
@[inherit_doc Levels] abbrev Row : ℕ := 4
@[inherit_doc Levels] abbrev Addr : ℕ := 5
@[inherit_doc Levels] abbrev Phase : ℕ := 6
@[inherit_doc Levels] abbrev Ones : ℕ := 7
@[inherit_doc Levels] abbrev Pos : ℕ := 8
@[inherit_doc Levels] abbrev Cell : ℕ := 9

/-- One cell of the first row: 1 for the first m cells, then 0. -/
def firstRowRound : Stmt :=
  .ite (v Cell <' v Size) (.store (v Addr +' v Cell) (k 1)) (.store (v Addr +' v Cell) (k 0))

/-- The first row: m ones, then zeros. -/
def firstRowLoop : Stmt := .for Cell (v Levels) firstRowRound

/-- One round of the scan: the cell number Cell from the end of the row before the current one. -/
def scanRound : Stmt :=
  .ite (v Phase <' k 1)
    (.ite (M (v Addr -' k 1 -' v Cell) <' k 1) (.set Phase (k 1)) (.set Ones (v Ones +' k 1)))
    (.ite (v Phase <' k 2)
      (.ite (M (v Addr -' k 1 -' v Cell) <' k 1) .skip
        (.set Phase (k 2) ;; .set Pos (v Levels -' k 1 -' v Cell)))
      .skip)

/-- The scan of the row before the current one, from its end. -/
def scanLoop : Stmt :=
  .set Phase (k 0) ;; .set Ones (k 0) ;; .set Pos (k 0) ;; .for Cell (v Levels) scanRound

/-- One cell of the new row, from the row before it and the result of the scan. -/
def writeRound : Stmt :=
  .ite (v Cell <' v Pos) (.store (v Addr +' v Cell) (M (v Addr -' v Levels +' v Cell)))
    (.ite (v Cell <' v Pos +' k 1) (.store (v Addr +' v Cell) (k 0))
      (.ite (v Cell <' v Pos +' k 2 +' v Ones) (.store (v Addr +' v Cell) (k 1))
        (.store (v Addr +' v Cell) (k 0))))

/-- The new row, from the row before it and the result of the scan. -/
def writeLoop : Stmt := .for Cell (v Levels) writeRound

/-- A further row, from the row before it. -/
def nextRow : Stmt := scanLoop ;; writeLoop

/-- One round of the loop over the rows. -/
def tableRow : Stmt :=
  .ite (v Row <' k 1) firstRowLoop nextRow ;;
  .set Row (v Row +' k 1) ;; .set Addr (v Addr +' v Levels)

/-- subsets(L, m, KK, mask). -/
def subsetTableBody : Stmt :=
  .set Row (k 0) ;; .set Addr (v Table) ;; .while (v Row <' v Rows) tableRow

/-! ## The three passes -/

/-- The list of the local variables. -/
abbrev locals (L m KK mask s a : ℕ) (S : Scan) (j : ℤ) : List ℤ :=
  [L, m, KK, mask, s, a, S.phase, S.ones, S.pos, j]

/-- The row of L cells that ends just before the address a. -/
abbrev prevRow (μ : ℕ → ℤ) (a L : ℕ) : ℕ → ℤ := fun q => μ (a - L + q)

/-- The row that the writing pass forms from the row before the address a and the result S of its
scan. -/
abbrev newRow (μ : ℕ → ℤ) (a L : ℕ) (S : Scan) : ℕ → ℤ := fun r => newCell S (prevRow μ a L r) r

variable {μ : ℕ → ℤ} {L m KK mask s a : ℕ} {S : Scan} {j₀ : ℤ} {T : ℕ} {Q : State → Prop}

/-- **The first row**: the pass writes m ones and then zeros to the L cells from a. -/
theorem firstRow_spec (std : Std lim) (ha : a + L ≤ lim.space)
    (done : Q ⟨frame (locals L m KK mask s a S L), wrote μ a (fun r => if r < m then 1 else 0) L⟩)
    (hT : 17 * L + 6 ≤ T) :
    Ends lim P d firstRowLoop ⟨frame (locals L m KK mask s a S j₀), μ⟩ T Q := by
  light_facts std
  -- for Cell < L
  refine Ends.forFrame (fun j μ' => μ' = wrote μ a (fun r => if r < m then 1 else 0) j) L
    wrote_zero.symm ?round (fun μ' h => h ▸ done) (hT := by simp [firstRowRound]; omega)
  rintro j _ hj rfl
  unfold firstRowRound
  -- if Cell < m then mem[Addr + Cell] := 1 else mem[Addr + Cell] := 0
  refine Ends.iteLast (fun hc => ?_) (fun hc => ?_)
  · light_store (a + j) 1
    exact ⟨rfl, by rw [← wrote_succ, if_pos (by simpa using hc)]⟩
  · light_store (a + j) 0
    exact ⟨rfl, by rw [← wrote_succ, if_neg (by simpa using hc)]⟩

/-- One round of the scan does to the local variables what `scanStep` says of the cell number j from
the end of the row of L cells that ends just before the address a. -/
theorem scanRound_runs (std : Std lim) (hLa : L ≤ a) (ha : a ≤ lim.space) {j : ℕ} (hj : j < L)
    (hones : 0 ≤ S.ones ∧ S.ones ≤ j) :
    scanRound.Runs lim ⟨frame (locals L m KK mask s a S j), μ⟩ fun σ' => σ' =
      ⟨frame (locals L m KK mask s a (scanStep (μ (a - 1 - j)) ((L : ℤ) - 1 - j) S) j), μ⟩ := by
  light_facts std
  have haddr : ((a : ℤ) - 1 - j).toNat = a - 1 - j := by omega
  unfold scanRound scanStep
  by_cases hcount : S.phase < 1
  · -- Phase 0: a zero ends the counting, a one is counted.
    rw [if_pos hcount]
    refine .ite_pos ?_
    by_cases hx : μ (a - 1 - j) < 1
    · rw [if_pos hx]
      exact .ite_pos ⟨by light_side, by simp [update_frame_setLocal]⟩ (by simpa [haddr] using hx)
    · rw [if_neg hx]
      exact .ite_neg ⟨by light_side, by simp [update_frame_setLocal]⟩ (by simpa [haddr] using hx)
  · rw [if_neg hcount]
    refine .ite_neg ?_
    by_cases hpass : S.phase < 2
    · -- Phase 1: a zero is passed, a one is what the scan looks for.
      rw [if_pos hpass]
      refine .ite_pos ?_
      by_cases hx : μ (a - 1 - j) < 1
      · rw [if_pos hx]
        exact .ite_pos ⟨trivial, rfl⟩ (by simpa [haddr] using hx)
      · rw [if_neg hx]
        exact .ite_neg ⟨by light_side, by simp [update_frame_setLocal]⟩ (by simpa [haddr] using hx)
    · -- Phase 2: nothing is left to do.
      rw [if_neg hpass]
      exact .ite_neg ⟨trivial, rfl⟩

/-- **The scan** of the row of L cells that ends just before the address a changes no cell and
leaves its result in the local variables. -/
theorem scan_spec (std : Std lim) (hLa : L ≤ a) (ha : a ≤ lim.space)
    (done : Q ⟨frame (locals L m KK mask s a (scanAt (prevRow μ a L) L L) L), μ⟩)
    (hT : 33 * L + 12 ≤ T) :
    Ends lim P d scanLoop ⟨frame (locals L m KK mask s a S j₀), μ⟩ T Q := by
  light_facts std
  -- Phase := 0; Ones := 0; Pos := 0
  light_set 0
  light_set 0
  light_set 0
  -- for Cell < L
  refine Ends.for (fun j σ =>
      σ = ⟨frame (locals L m KK mask s a (scanAt (prevRow μ a L) L j) j), μ⟩)
    L _ ?start (fun j σ hj _ hσ => Ends.block ?round le_rfl) ?done ?bound
    (hT := by simp [scanRound]; omega)
  case start => simp [update_frame_setLocal, scanAt]
  case round =>
    subst hσ
    refine (scanRound_runs std hLa ha hj (scanAt_ones_le _ L j)).mono ?_
    rintro _ rfl
    rw [scanAt, prevRow, show a - L + (L - 1 - j) = a - 1 - j by omega]
    simp [update_frame_setLocal]
  case done => exact fun _ _ h => h ▸ done
  case bound => exact fun j _ _ _ h => h ▸ by light_side

/-- **The writing pass** writes the new row to the L cells from a, from the row of L cells before
it and the result S of the scan. -/
theorem write_spec (std : Std lim) (hLa : L ≤ a) (ha : a + L ≤ lim.space)
    (hS : S.Fits L) (done : Q ⟨frame (locals L m KK mask s a S L), wrote μ a (newRow μ a L S) L⟩)
    (hT : 31 * L + 6 ≤ T) :
    Ends lim P d writeLoop ⟨frame (locals L m KK mask s a S j₀), μ⟩ T Q := by
  light_facts std
  unfold Scan.Fits at hS
  -- for Cell < L
  refine Ends.forFrame (fun j μ' => μ' = wrote μ a (newRow μ a L S) j) L wrote_zero.symm
    ?round (fun μ' h => h ▸ done) (hT := by simp [writeRound]; omega)
  rintro j _ hj rfl
  -- The cell of the old row has not been overwritten.
  have haddr : ((a : ℤ) - L + j).toNat = a - L + j := by omega
  have hold : wrote μ a (newRow μ a L S) j (a - L + j) = μ (a - L + j) :=
    wrote_rest (Or.inl (by omega))
  unfold writeRound
  rw [← wrote_succ, newRow, newCell]
  -- if Cell < Pos then mem[Addr + Cell] := mem[Addr - L + Cell] else if Cell < Pos + 1 then 0
  -- else if Cell < Pos + 2 + Ones then 1 else 0: the four cases of newCell
  refine Ends.iteLast (fun c₁ => ?_) fun c₁ => Ends.iteLast (fun c₂ => ?_) fun c₂ =>
    Ends.iteLast (fun c₃ => ?_) fun c₃ => ?_
  · light_store (a + j) (μ (a - L + j)) using haddr, hold
    exact ⟨rfl, by rw [if_pos (by simpa using c₁)]⟩
  · light_store (a + j) 0
    exact ⟨rfl, by rw [if_neg (by simpa using c₁), if_pos (by simpa using c₂)]⟩
  · light_store (a + j) 1
    exact ⟨rfl, by
      rw [if_neg (by simpa using c₁), if_neg (by simpa using c₂), if_pos (by simpa using c₃)]⟩
  · light_store (a + j) 0
    exact ⟨rfl, by
      rw [if_neg (by simpa using c₁), if_neg (by simpa using c₂), if_neg (by simpa using c₃)]⟩

/-- **A further row**: the two passes write the new row to the L cells from a, from the row of L
cells before it, if the result of the scan leaves room. -/
theorem nextRow_spec (std : Std lim) (hLa : L ≤ a) (ha : a + L ≤ lim.space)
    (hroom : (scanAt (prevRow μ a L) L L).Fits L)
    (done : Q ⟨frame (locals L m KK mask s a (scanAt (prevRow μ a L) L L) L),
      wrote μ a (newRow μ a L (scanAt (prevRow μ a L) L L)) L⟩)
    (hT : 64 * L + 18 ≤ T) :
    Ends lim P d nextRow ⟨frame (locals L m KK mask s a S j₀), μ⟩ T Q :=
  Ends.next _ (scan_spec std hLa (by omega) (write_spec std hLa ha hroom done (by omega)) le_rfl)

/-! ## The loop over the rows -/

/-- The state before row number s is written: the rows before it stand in the table, and no cell
outside the table has changed. -/
def RowsDone (μ : ℕ → ℤ) (L m KK mask s : ℕ) (σ : State) : Prop :=
  ∃ (S : Scan) (j : ℤ) (μ' : ℕ → ℤ), σ = ⟨frame (locals L m KK mask s (mask + s * L) S j), μ'⟩ ∧
    (∀ t < s, SegB μ' (mask + t * L) (Spec.unrank L m t)) ∧ SameOutside μ μ' mask (KK * L)

/-- The time of one round of the loop over the rows. -/
def tRow (L : ℕ) : ℕ := 64 * L + 30

/-- The end of a round: row number s has been written, and the number and the address of the row
move on. -/
private theorem rowDone_spec (std : Std lim) (hmask : mask + KK * L ≤ lim.space)
    (hKK : (KK : ℤ) ≤ lim.word) (hs : s < KK) {μ' : ℕ → ℤ} {f : ℕ → ℤ} {j : ℤ}
    (hrows : ∀ t < s, SegB μ' (mask + t * L) (Spec.unrank L m t))
    (same : SameOutside μ μ' mask (KK * L))
    (hf : ∀ r < L, f r = bit ((Spec.unrank L m s).getD r false))
    (hT : 8 ≤ T := by light_time) :
    Ends lim P d (.set Row (v Row +' k 1) ;; .set Addr (v Addr +' v Levels))
      ⟨frame (locals L m KK mask s (mask + s * L) S j), wrote μ' (mask + s * L) f L⟩ T
      (RowsDone μ L m KK mask (s + 1)) := by
  light_facts std
  have hroom : s * L + L ≤ KK * L := Nat.mul_add_le_mul hs le_rfl
  -- Row := Row + 1; Addr := Addr + L
  light_set (s + 1 : ℕ)
  light_set (mask + (s + 1) * L : ℕ) using Nat.succ_mul
  refine ⟨S, j, _, rfl, fun t ht => ?_,
      same.trans ((sameOutside_wrote le_rfl).mono (by omega) (by omega))⟩
  rcases Nat.lt_succ_iff_lt_or_eq.mp ht with ht | rfl
  · -- An earlier row lies before the cells that were written.
    have hbefore : t * L + L ≤ s * L := Nat.mul_add_le_mul ht le_rfl
    refine Seg.of_sameOutside (hrows t ht) (sameOutside_wrote le_rfl) (Or.inl ?_)
    rw [List.length_map, Spec.length_unrank]
    omega
  · -- The new row.
    intro r hr
    rw [List.length_map, Spec.length_unrank] at hr
    rw [wrote_done hr, hf r hr, List.getElem_map,
      List.getD_eq_getElem _ _ (by rwa [Spec.length_unrank])]
    rfl

/-- **One round of the loop over the rows** writes row number `s`, the mask number `s`. -/
theorem tableRow_spec (std : Std lim) (hmask : mask + KK * L ≤ lim.space) (hm : m ≤ L)
    (hKK : KK ≤ L.choose m) (hKL : ((KK + L : ℕ) : ℤ) ≤ lim.word) (hs : s < KK) {σ : State}
    (h : RowsDone μ L m KK mask s σ) :
    Ends lim P d tableRow σ (tRow L) (RowsDone μ L m KK mask (s + 1)) := by
  obtain ⟨S, j, μ', rfl, hrows, same⟩ := h
  light_facts std
  push_cast at hKL
  have hroom : s * L + L ≤ KK * L := Nat.mul_add_le_mul hs le_rfl
  unfold tableRow tRow
  -- if Row < 1
  refine Ends.iteThen (fun hc => ?_) (fun hc => ?_)
  · -- The first row.
    obtain rfl : s = 0 := by simp at hc; omega
    refine Ends.next _ (firstRow_spec std (by omega) ?_ le_rfl)
    exact rowDone_spec std hmask (by omega) hs hrows same fun r hr => (bit_unrank_zero hm hr).symm
  · -- A further row, from the row before it.
    obtain ⟨p, rfl⟩ : ∃ p, s = p + 1 := ⟨s - 1, by simp at hc; omega⟩
    have hsucc : (p + 1) * L = p * L + L := Nat.succ_mul p L
    have hprev : ∀ q < L, prevRow μ' (mask + (p + 1) * L) L q
        = bit ((Spec.unrank L m p).getD q false) := fun q hq => by
      rw [prevRow, show mask + (p + 1) * L - L + q = mask + p * L + q by omega]
      exact SegB.get (hrows p (by omega)) (by rwa [Spec.length_unrank])
    have hnext : p + 1 < L.choose m := by omega
    refine Ends.next _ (nextRow_spec std (by omega) (by omega) (scanAt_fits hnext hprev) ?_ le_rfl)
    exact rowDone_spec std hmask (by omega) hs hrows same fun r hr =>
      (bit_unrank_succ hnext hprev hr).symm

/-- **subsets** writes the table and changes nothing else. -/
theorem subsetTable_spec (std : Std lim) (hmask : mask + KK * L ≤ lim.space) (hm : m ≤ L)
    (hKK : KK ≤ L.choose m) (hKL : ((KK + L : ℕ) : ℤ) ≤ lim.word) :
    Ends lim P d subsetTableBody ⟨frame [L, m, KK, mask], μ⟩ (64 * ((KK + 1) * (L + 1))) fun σ' =>
      (∀ s < KK, SegB σ'.mem (mask + s * L) (Spec.unrank L m s)) ∧
        SameOutside μ σ'.mem mask (KK * L) := by
  light_facts std
  -- Row := 0; Addr := mask
  light_set 0
  light_set mask
  -- while Row < KK; the KK rounds take KK (64 L + 34) steps
  refine Ends.whileConst (RowsDone μ L m KK mask) KK (tRow L) ?start ?round ?done
    (by simp [tRow]; ring_nf; omega)
  case start =>
    refine ⟨⟨0, 0, 0⟩, 0, μ, ?_, fun t ht => absurd ht (by omega), .refl⟩
    -- The state of the scan and the counter of the inner loops start at 0.
    simp only [setLocal, Nat.zero_mul, Nat.add_zero]
    rw [← frame_append_zeros _ 4]
    rfl
  case round =>
    intro s σ hs h
    have hrow := tableRow_spec (P := P) (d := d) std hmask hm hKK hKL hs h
    obtain ⟨S, j, μ', rfl, -⟩ := h
    push_cast at hKL
    exact ⟨by light_side, by light_side, hrow⟩
  case done =>
    rintro _ ⟨S, j, μ', rfl, hrows, same⟩
    push_cast at hKL
    exact ⟨by light_side, by light_side, hrows, same⟩

end Light.Sec2.Subsets

namespace Light.Sec2

open ThreeSumApsp Subsets

variable {lim : Limits} {P : Program}

/-- **The specification that the callers of subsets assume.** -/
theorem subsets_entry (std : Std lim) (hP : P[pSubsets]? = some subsetTableBody) {c : ℕ}
    (hc : 64 ≤ c) : SubsetsSpec lim P c :=
  fun _ _ _ _ _ hmask hm hKK hKL _ _ =>
    .mono_const (.of_body hP (subsetTable_spec std hmask hm hKK hKL)) hc

end Light.Sec2

end
end

section

/-!
# The tile and the output string of each wanted position

Section 2.4.4: "Each wanted position (I, J) ∈ W lies in one tile T and is indexed by one output
string of T".  For the i-th wanted position (I, J) the routine wanted(w, L, Lo, N, K0, nB, aWI, aWJ,
band, dig3, mask, tid) writes the number BAND[I] · nB + BAND[J] of its tile to tid + i, the code
Spec.outCodeOfPos L m I J of its output string to tid + w + i, and the L digits of the code to
tid + 2 w + i L.  The code is formed by Horner's rule in base 10 while walking the mask of the
subset number BLOCK[I] · K₀ + BLOCK[J]: digit 9 at a level of the subset, and otherwise 3 x + y for
the next base-3 digits x, y of the offsets of I and J.  O(L) steps for each position.

In the paper's letters (Sections 2.3.3 and 2.3.4): D = 4^m, N₀ = 3^(L-m) is the side of a block,
K₀ = ⌊√binom(L, m)⌋ is the number of blocks along the side of a tile, and the offset of I is
I mod N₀, the place of I within its block.

A round of the loop over the positions has three parts, each with its lemma: `prepBlock_ends` (the
position, its tile and the three addresses), `levelLoop_ends` (the walk along the mask; one level is
`levelRound_ends`) and `finishBlock_ends` (the tile and the code are stored).  `wantedRound_ends`
puts them together, `wantedBody_ends` is the loop, and `wanted_entry` is the result for the callers:
a call of procedure `pWanted` does what `WantedSpec` says.
-/

@[expose] public section

namespace Light.Sec2.Wanted

open ThreeSumApsp

variable {lim : Limits} {P : Program} {d : ℕ}

/-! ## The program -/

namespace Local

/-- The number w of wanted positions. -/
abbrev WW : ℕ := 0
/-- The number L of levels. -/
abbrev LL : ℕ := 1
/-- Lo = L - m, the number of base-3 digits of an offset. -/
abbrev LO : ℕ := 2
/-- The size N. -/
abbrev NN : ℕ := 3
/-- K₀, the number of blocks along the side of a tile. -/
abbrev KK : ℕ := 4
/-- The number nB of bands. -/
abbrev NB : ℕ := 5
/-- The rows of the wanted positions. -/
abbrev AWI : ℕ := 6
/-- The columns of the wanted positions. -/
abbrev AWJ : ℕ := 7
/-- The table BAND, followed by the table BLOCK. -/
abbrev BAND : ℕ := 8
/-- The base-3 digits of the offsets. -/
abbrev DIG3 : ℕ := 9
/-- The masks of the subsets. -/
abbrev MASK : ℕ := 10
/-- Where the numbers of the tiles, the codes and the digits are written. -/
abbrev TID : ℕ := 11
/-- The number i of the position. -/
abbrev CI : ℕ := 12
/-- The row I. -/
abbrev PI : ℕ := 13
/-- The column J. -/
abbrev PJ : ℕ := 14
/-- The address of the mask. -/
abbrev AM : ℕ := 15
/-- The address of the next digit of the offset of I. -/
abbrev AI : ℕ := 16
/-- The address of the next digit of the offset of J. -/
abbrev AJ : ℕ := 17
/-- The number formed so far. -/
abbrev ACC : ℕ := 18
/-- The level. -/
abbrev LEV : ℕ := 19
/-- The address of the row of digits. -/
abbrev ROW : ℕ := 20
/-- The digit. -/
abbrev DIG : ℕ := 21
/-- The number of the tile. -/
abbrev TILE : ℕ := 22

end Local

open Local

/-- The digit is stored and appended to the number, and the level moves on. -/
def levelTail : Stmt :=
  .store (v ROW +' v LEV) (v DIG) ;;
  .set ACC (v ACC *' k 10 +' v DIG) ;;
  .set LEV (v LEV +' k 1)

/-- The digit of the level: 9 at a level of the subset, and otherwise 3 x + y for the next digits
x, y of the two offsets. -/
def levelDigit : Stmt :=
  .ite (M (v AM +' v LEV) <' k 1)
    (.set DIG (k 3 *' M (v AI) +' M (v AJ)) ;; .set AI (v AI +' k 1) ;; .set AJ (v AJ +' k 1))
    (.set DIG (k 9))

/-- One level of the walk along the mask. -/
def levelRound : Stmt :=
  levelDigit ;; levelTail

/-- The walk along the mask. -/
def levelLoop : Stmt :=
  .while (v LEV <' v LL) levelRound

/-- Before the walk: the position, the number of its tile, and the three addresses. -/
def prepBlock : Stmt :=
  .set PI (M (v AWI +' v CI)) ;; .set PJ (M (v AWJ +' v CI)) ;;
  .set TILE (M (v BAND +' v PI) *' v NB +' M (v BAND +' v PJ)) ;;
  .set AM (v MASK +' (M (v BAND +' v NN +' v PI) *' v KK +' M (v BAND +' v NN +' v PJ)) *' v LL) ;;
  .set AI (v DIG3 +' v PI *' v LO) ;; .set AJ (v DIG3 +' v PJ *' v LO) ;;
  .set ACC (k 0) ;; .set LEV (k 0)

/-- After the walk: the number of the tile and the code are stored, and the counters move on. -/
def finishBlock : Stmt :=
  .store (v TID +' v CI) (v TILE) ;;
  .store (v TID +' v WW +' v CI) (v ACC) ;;
  .set CI (v CI +' k 1) ;; .set ROW (v ROW +' v LL)

/-- wanted(w, L, Lo, N, K0, nB, aWI, aWJ, band, dig3, mask, tid). -/
def wantedBody : Stmt :=
  .set CI (k 0) ;; .set ROW (v TID +' v WW +' v WW) ;;
  .while (v CI <' v WW) (prepBlock ;; levelLoop ;; finishBlock)

/-- The time of wanted. -/
def tWanted (w L : ℕ) : ℕ := w * (42 * L + 86) + 12

/-- The twelve arguments of wanted. -/
structure Args where
  /-- The number of wanted positions. -/
  w : ℕ
  /-- The number of levels. -/
  L : ℕ
  /-- The number of base-3 digits of an offset. -/
  Lo : ℕ
  /-- The size. -/
  N : ℕ
  /-- The number of blocks along the side of a tile. -/
  K₀ : ℕ
  /-- The number of bands. -/
  nB : ℕ
  /-- The rows of the wanted positions. -/
  aWI : ℕ
  /-- The columns of the wanted positions. -/
  aWJ : ℕ
  /-- The tables BAND and BLOCK. -/
  band : ℕ
  /-- The base-3 digits of the offsets. -/
  dig3 : ℕ
  /-- The masks. -/
  mask : ℕ
  /-- The output. -/
  tid : ℕ

/-- The state of wanted: the arguments, the number i of the position, the address row of its row of
digits, and what the other locals hold. -/
abbrev wstate (a : Args) (i : ℕ) (pI pJ am aI aJ acc lev : ℤ) (row : ℕ) (dig tile : ℤ)
    (μ : ℕ → ℤ) : State :=
  ⟨frame [a.w, a.L, a.Lo, a.N, a.K₀, a.nB, a.aWI, a.aWJ, a.band, a.dig3, a.mask, a.tid, i, pI, pJ,
    am, aI, aJ, acc, lev, row, dig, tile], μ⟩

/-! ## The walk along one mask -/

/-- What the walk along one mask needs: the mask `mk` at `am`, with `m` levels in the subset and
`Lo` outside it, and the base-3 digits `rI` and `rJ` of the two offsets at `aI` and `aJ`, all below
the row of digits that it writes. -/
structure LevelPre (lim : Limits) (μ : ℕ → ℤ) (m : ℕ) (mk : List Bool) (rI rJ : List ℕ)
    (L Lo am aI aJ row : ℕ) : Prop where
  len : mk.length = L
  cntIn : mk.count true = m
  cnt : mk.count false = Lo
  hmk : ∀ l < L, μ (am + l) = if mk.getD l false then 1 else 0
  segI : SegN μ aI rI
  segJ : SegN μ aJ rJ
  lenI : rI.length = Lo
  lenJ : rJ.length = Lo
  ltI : ∀ x ∈ rI, x < 3
  ltJ : ∀ x ∈ rJ, x < 3
  am_le : am + L ≤ row
  aI_le : aI + Lo ≤ row
  aJ_le : aJ + Lo ≤ row
  row_le : row + L ≤ lim.space
  pow_le : ((10 ^ (L + 1) : ℕ) : ℤ) ≤ lim.word

variable {μ μ' : ℕ → ℤ} {m : ℕ} {mk : List Bool} {rI rJ : List ℕ} {L Lo am aI aJ row l : ℕ}

/-- The order of the regions of the memory. -/
theorem LevelPre.sizes (pre : LevelPre lim μ m mk rI rJ L Lo am aI aJ row) :
    am + L ≤ row ∧ aI + Lo ≤ row ∧ aJ + Lo ≤ row ∧ row + L ≤ lim.space :=
  ⟨pre.am_le, pre.aI_le, pre.aJ_le, pre.row_le⟩

/-- The number of levels outside the subset among the first `l` levels: so many digits of each
offset have been used. -/
def usedAt (mk : List Bool) (l : ℕ) : ℕ := (mk.take l).count false

/-- The number formed by Horner's rule from the first `l` digits of the output string. -/
def accAt (m : ℕ) (mk : List Bool) (rI rJ : List ℕ) (l : ℕ) : ℕ :=
  ThreeSumApsp.ofDigitList 10 ((Spec.outDigits m mk rI rJ).take l)

/-- The digit of the output string at level `l`. -/
def digitAt (m : ℕ) (mk : List Bool) (rI rJ : List ℕ) (l : ℕ) : ℕ :=
  (Spec.outDigits m mk rI rJ).getD l 0

/-- The first l digits have been written, and nothing else has changed. -/
structure LevelMem (μ μ' : ℕ → ℤ) (m : ℕ) (mk : List Bool) (rI rJ : List ℕ) (L row l : ℕ) :
    Prop where
  done : SegN μ' row ((Spec.outDigits m mk rI rJ).take l)
  rest : SameOutside μ μ' row L

/-- One more digit is written. -/
theorem LevelMem.write (h : LevelMem μ μ' m mk rI rJ L row l) (hlen : mk.length = L) (hl : l < L) :
    LevelMem μ (Function.update μ' (row + l) (digitAt m mk rI rJ l)) m mk rI rJ L row (l + 1) :=
  ⟨h.done.take_succ (by rw [Spec.length_outDigits, hlen]; exact hl),
    h.rest.update ⟨by omega, by omega⟩ _⟩

/-- One more digit, and the number formed from `l + 1` digits fits in a word. -/
theorem LevelPre.accAt_succ (pre : LevelPre lim μ m mk rI rJ L Lo am aI aJ row) (hl : l < L) :
    accAt m mk rI rJ (l + 1) = accAt m mk rI rJ l * 10 + digitAt m mk rI rJ l ∧
      (accAt m mk rI rJ (l + 1) : ℤ) ≤ lim.word := by
  have hlen : l + 1 ≤ (Spec.outDigits m mk rI rJ).length := by
    rw [Spec.length_outDigits, pre.len]
    exact hl
  have hlt := ThreeSumApsp.ofDigitList_lt ((Spec.outDigits m mk rI rJ).take (l + 1)) fun d hd =>
    Spec.lt_of_mem_outDigits pre.ltI pre.ltJ d (List.mem_of_mem_take hd)
  rw [List.length_take, Nat.min_eq_left hlen] at hlt
  have hpow : 10 ^ (l + 1) ≤ 10 ^ (L + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  exact ⟨ThreeSumApsp.ofDigitList_take_succ 10 _ hlen,
    le_trans (by exact_mod_cast (hlt.le.trans hpow)) pre.pow_le⟩

/-- The invariant of the walk, before level l. -/
def LevelInv (a : Args) (i : ℕ) (pI pJ tile : ℤ) (μ : ℕ → ℤ) (m : ℕ) (mk : List Bool)
    (rI rJ : List ℕ) (am aI aJ row l : ℕ) (σ : State) : Prop :=
  ∃ (dig : ℤ) (μ' : ℕ → ℤ),
    σ = wstate a i pI pJ am (aI + usedAt mk l : ℕ) (aJ + usedAt mk l : ℕ) (accAt m mk rI rJ l) l row
      dig tile μ' ∧
    LevelMem μ μ' m mk rI rJ a.L row l

variable {a : Args} {i : ℕ} {pI pJ tile : ℤ}

/-- The end of a level: the digit of level l is in DIG, and the two addresses have moved. -/
theorem levelTail_ends (std : Std lim) (pre : LevelPre lim μ m mk rI rJ a.L Lo am aI aJ row)
    (h : LevelMem μ μ' m mk rI rJ a.L row l) (hl : l < a.L) :
    Ends lim P d levelTail
      (wstate a i pI pJ am (aI + usedAt mk (l + 1) : ℕ) (aJ + usedAt mk (l + 1) : ℕ)
        (accAt m mk rI rJ l) l row (digitAt m mk rI rJ l) tile μ') 15
      (LevelInv a i pI pJ tile μ m mk rI rJ am aI aJ row (l + 1)) := by
  have hw := std.space_le
  have h100 := std.const_le
  have hsizes := pre.sizes
  obtain ⟨hnext, hacc⟩ := pre.accAt_succ hl
  rw [hnext] at hacc
  push_cast at hacc
  unfold levelTail
  -- mem[row + lev] := dig
  light_store (row + l) (digitAt m mk rI rJ l)
  -- acc := acc * 10 + dig
  refine Ends.setToThen (accAt m mk rI rJ (l + 1) : ℕ) ?_ (by rw [hnext]; simp [abs_le]; omega)
  -- lev := lev + 1
  light_set (l + 1 : ℕ)
  exact ⟨_, _, rfl, h.write pre.len hl⟩

/-- The mask can be read at any time. -/
theorem LevelPre.readMask (pre : LevelPre lim μ m mk rI rJ L Lo am aI aJ row)
    (h : LevelMem μ μ' m mk rI rJ L row l) (hl : l < L) :
    μ' (am + l) = if mk.getD l false then 1 else 0 := by
  have hsizes := pre.sizes
  rw [h.rest _ (by omega)]
  exact pre.hmk l hl

/-- A level outside the subset: the digit is 3 x + y for the next digits x, y of the two offsets,
and the two addresses move on. -/
theorem levelDigit_outside (std : Std lim) (pre : LevelPre lim μ m mk rI rJ a.L Lo am aI aJ row)
    (h : LevelMem μ μ' m mk rI rJ a.L row l) (hl : l < a.L) (hout : mk.getD l false = false)
    (dig : ℤ) :
    Ends lim P d
      (.set DIG (k 3 *' M (v AI) +' M (v AJ)) ;; .set AI (v AI +' k 1) ;; .set AJ (v AJ +' k 1))
      (wstate a i pI pJ am (aI + usedAt mk l : ℕ) (aJ + usedAt mk l : ℕ) (accAt m mk rI rJ l) l row
        dig tile μ') 16
      (· = wstate a i pI pJ am (aI + usedAt mk (l + 1) : ℕ) (aJ + usedAt mk (l + 1) : ℕ)
        (accAt m mk rI rJ l) l row (digitAt m mk rI rJ l) tile μ') := by
  have hw := std.space_le
  have h100 := std.const_le
  have hsizes := pre.sizes
  have hlen : l < mk.length := pre.len ▸ hl
  have hlt : usedAt mk l < Lo := pre.cnt ▸ List.count_take_lt hlen false hout
  have hnext : usedAt mk (l + 1) = usedAt mk l + 1 := by
    unfold usedAt
    rw [List.count_take_succ_getD mk false hlen false, if_pos hout]
  have hreadI : μ' (aI + usedAt mk l) = (rI.getD (usedAt mk l) 0 : ℕ) := by
    rw [h.rest _ (by omega)]
    exact pre.segI.read (pre.lenI ▸ hlt)
  have hreadJ : μ' (aJ + usedAt mk l) = (rJ.getD (usedAt mk l) 0 : ℕ) := by
    rw [h.rest _ (by omega)]
    exact pre.segJ.read (pre.lenJ ▸ hlt)
  have hI3 : rI.getD (usedAt mk l) 0 < 3 := List.getD_of_forall_mem (by norm_num) pre.ltI _
  have hJ3 : rJ.getD (usedAt mk l) 0 < 3 := List.getD_of_forall_mem (by norm_num) pre.ltJ _
  have hdigit : digitAt m mk rI rJ l = 3 * rI.getD (usedAt mk l) 0 + rJ.getD (usedAt mk l) 0 :=
    Spec.getD_outDigits_of_false (pre.lenI.trans pre.cnt.symm) (pre.lenJ.trans pre.cnt.symm) hlen
      hout
  generalize rI.getD (usedAt mk l) 0 = x at hreadI hI3 hdigit
  generalize rJ.getD (usedAt mk l) 0 = y at hreadJ hJ3 hdigit
  -- dig := 3 * mem[ai] + mem[aj]
  light_set (digitAt m mk rI rJ l : ℕ) using hreadI, hreadJ, hdigit
  -- ai := ai + 1; aj := aj + 1
  light_set (aI + usedAt mk (l + 1) : ℕ) using hnext
  light_set (aJ + usedAt mk (l + 1) : ℕ) using hnext
  rfl

/-- The digit of level l is formed. -/
theorem levelDigit_ends (std : Std lim) (pre : LevelPre lim μ m mk rI rJ a.L Lo am aI aJ row)
    (h : LevelMem μ μ' m mk rI rJ a.L row l) (hl : l < a.L) (dig : ℤ) :
    Ends lim P d levelDigit
      (wstate a i pI pJ am (aI + usedAt mk l : ℕ) (aJ + usedAt mk l : ℕ) (accAt m mk rI rJ l) l row
        dig tile μ') 23
      (· = wstate a i pI pJ am (aI + usedAt mk (l + 1) : ℕ) (aJ + usedAt mk (l + 1) : ℕ)
        (accAt m mk rI rJ l) l row (digitAt m mk rI rJ l) tile μ') := by
  have hw := std.space_le
  have h100 := std.const_le
  have hsizes := pre.sizes
  have hmask := pre.readMask h hl
  have hlen : l < mk.length := pre.len ▸ hl
  unfold levelDigit
  -- if mem[am + lev] < 1
  refine Ends.iteLast (fun hc => ?_) (fun hc => ?_) (by light_side)
  · replace hc : μ' (am + l) < 1 := by simpa using hc
    have hout : mk.getD l false = false := by
      by_contra hin
      rw [hmask, if_pos (by simpa using hin)] at hc
      omega
    exact levelDigit_outside std pre h hl hout dig
  · -- a level of the subset
    replace hc : ¬ μ' (am + l) < 1 := by simpa using hc
    have hin : mk.getD l false = true := by
      by_contra hout
      rw [hmask, if_neg hout] at hc
      omega
    have hdigit : digitAt m mk rI rJ l = 9 := Spec.getD_outDigits_of_true pre.cntIn hlen hin
    have hnext : usedAt mk (l + 1) = usedAt mk l := by
      unfold usedAt
      rw [List.count_take_succ_getD mk false hlen false, if_neg (by rw [hin]; decide), Nat.add_zero]
    -- dig := 9
    rw [hnext]
    light_set (digitAt m mk rI rJ l : ℕ) using hdigit
    rfl

/-- **One level of the walk.** -/
theorem levelRound_ends (std : Std lim) (pre : LevelPre lim μ m mk rI rJ a.L Lo am aI aJ row)
    (hl : l < a.L) {σ : State} (hσ : LevelInv a i pI pJ tile μ m mk rI rJ am aI aJ row l σ) :
    Ends lim P d levelRound σ 38 (LevelInv a i pI pJ tile μ m mk rI rJ am aI aJ row (l + 1)) := by
  obtain ⟨dig, μ', rfl, h⟩ := hσ
  refine Ends.next _ ((levelDigit_ends std pre h hl dig).mono le_rfl ?_)
  rintro _ rfl
  exact levelTail_ends std pre h hl

/-- **The walk along one mask** writes the digits and leaves the number in ACC. -/
theorem levelLoop_ends (std : Std lim) (pre : LevelPre lim μ m mk rI rJ a.L Lo am aI aJ row)
    (dig : ℤ) :
    Ends lim P d levelLoop (wstate a i pI pJ am aI aJ 0 0 row dig tile μ) (42 * a.L + 4)
      (LevelInv a i pI pJ tile μ m mk rI rJ am aI aJ row a.L) := by
  -- while lev < L
  refine Ends.whileConst (LevelInv a i pI pJ tile μ m mk rI rJ am aI aJ row) a.L 38 ?start ?round
    ?done (by simp; omega)
  case start => exact ⟨dig, μ, by simp [usedAt, accAt], by simp [SegN, Seg], .refl⟩
  case round =>
    intro l σ hl hσ
    obtain ⟨dig', μ', rfl, -⟩ := id hσ
    exact ⟨⟨trivial, trivial⟩, by simpa using hl, levelRound_ends std pre hl hσ⟩
  case done =>
    intro σ hσ
    obtain ⟨dig', μ', rfl, -⟩ := id hσ
    exact ⟨⟨trivial, trivial⟩, by simp, hσ⟩

/-! ## Before and after the walk -/

/-- What the block before the walk needs: the values it reads, and room for the numbers it forms.
(In, Jn) is the position, bI and bJ are its bands, gI and gJ its blocks. -/
structure PrepPre (lim : Limits) (μ : ℕ → ℤ) (a : Args) (i In Jn bI bJ gI gJ : ℕ) : Prop where
  vI : μ (a.aWI + i) = In
  vJ : μ (a.aWJ + i) = Jn
  vbI : μ (a.band + In) = bI
  vbJ : μ (a.band + Jn) = bJ
  vgI : μ (a.band + a.N + In) = gI
  vgJ : μ (a.band + a.N + Jn) = gJ
  hWI : a.aWI + i < lim.space
  hWJ : a.aWJ + i < lim.space
  hbI : a.band + a.N + In < lim.space
  hbJ : a.band + a.N + Jn < lim.space
  htile : ((bI * a.nB + bJ : ℕ) : ℤ) ≤ lim.word
  hsub : ((gI * a.K₀ + gJ : ℕ) : ℤ) ≤ lim.word
  hmask : ((a.mask + (gI * a.K₀ + gJ) * a.L : ℕ) : ℤ) ≤ lim.space
  hdI : ((a.dig3 + In * a.Lo : ℕ) : ℤ) ≤ lim.space
  hdJ : ((a.dig3 + Jn * a.Lo : ℕ) : ℤ) ≤ lim.space

/-- **The block before the walk.** -/
theorem prepBlock_ends {In Jn bI bJ gI gJ : ℕ} (std : Std lim)
    (pre : PrepPre lim μ a i In Jn bI bJ gI gJ) (x₁ x₂ x₃ x₄ x₅ x₆ x₇ dig x₈ : ℤ) :
    Ends lim P d prepBlock (wstate a i x₁ x₂ x₃ x₄ x₅ x₆ x₇ row dig x₈ μ) 58
      (· = wstate a i In Jn (a.mask + (gI * a.K₀ + gJ) * a.L : ℕ) (a.dig3 + In * a.Lo : ℕ)
        (a.dig3 + Jn * a.Lo : ℕ) 0 0 row dig (bI * a.nB + bJ : ℕ) μ) := by
  have hw := std.space_le
  have h100 := std.const_le
  have hplaces := And.intro pre.hWI (And.intro pre.hWJ (And.intro pre.hbI pre.hbJ))
  have hnumbers := And.intro pre.htile (And.intro pre.hsub (And.intro pre.hmask
    (And.intro pre.hdI pre.hdJ)))
  push_cast at hnumbers
  have hpos₁ : (0 : ℤ) ≤ bI * a.nB := by positivity
  have hpos₂ : (0 : ℤ) ≤ gI * a.K₀ := by positivity
  have hpos₃ : (0 : ℤ) ≤ (gI * a.K₀ + gJ) * a.L := by positivity
  have hpos₄ : (0 : ℤ) ≤ In * a.Lo := by positivity
  have hpos₅ : (0 : ℤ) ≤ Jn * a.Lo := by positivity
  have haddrI : ((a.band : ℤ) + a.N + In).toNat = a.band + a.N + In := by omega
  have haddrJ : ((a.band : ℤ) + a.N + Jn).toNat = a.band + a.N + Jn := by omega
  unfold prepBlock
  -- pi := mem[awi + i]; pj := mem[awj + i]
  light_set In using pre.vI
  light_set Jn using pre.vJ
  -- tile := mem[band + pi] * nb + mem[band + pj]
  light_set (bI * a.nB + bJ : ℕ) using pre.vbI, pre.vbJ
  -- am := mask + (mem[band + n + pi] * k0 + mem[band + n + pj]) * L
  light_set (a.mask + (gI * a.K₀ + gJ) * a.L : ℕ) using haddrI, haddrJ, pre.vgI, pre.vgJ
  -- ai := dig3 + pi * lo; aj := dig3 + pj * lo
  light_set (a.dig3 + In * a.Lo : ℕ)
  light_set (a.dig3 + Jn * a.Lo : ℕ)
  -- acc := 0; lev := 0
  light_set 0
  light_set 0
  rfl

/-- **The block after the walk.** -/
theorem finishBlock_ends (std : Std lim) (hcode : a.tid + a.w + i < lim.space)
    (hrow : row + a.L ≤ lim.space) (x₁ x₂ x₃ x₄ x₅ acc x₇ dig tile : ℤ) :
    Ends lim P d finishBlock (wstate a i x₁ x₂ x₃ x₄ x₅ acc x₇ row dig tile μ) 20
      (· = wstate a (i + 1) x₁ x₂ x₃ x₄ x₅ acc x₇ (row + a.L) dig tile
        (Function.update (Function.update μ (a.tid + i) tile) (a.tid + a.w + i) acc)) := by
  have hw := std.space_le
  have h100 := std.const_le
  unfold finishBlock
  -- mem[tid + i] := tile
  light_store (a.tid + i) tile
  -- mem[tid + w + i] := acc
  light_store (a.tid + a.w + i) acc
  -- i := i + 1; row := row + L
  light_set (i + 1 : ℕ)
  light_set (row + a.L : ℕ)
  rfl

/-! ## One position -/

/-- The arguments of wanted. -/
abbrev wargs (p : Par) (w aWI aWJ band dig3 mask tid : ℕ) : Args :=
  ⟨w, p.L, p.Lo, p.N, p.K0, p.nB, aWI, aWJ, band, dig3, mask, tid⟩

/-- The number, among the K₀² subsets of the table, of the subset of the position (I, J). -/
def subsetNo (p : Par) (I J : ℕ) : ℕ := Spec.maskNo p.L p.m I J

/-- What wanted leaves for the position number i. -/
def Row (p : Par) (w tid : ℕ) (I J : ℕ → ℕ) (μ : ℕ → ℤ) (i : ℕ) : Prop :=
  μ (tid + i) = (I i / (p.K0 * p.N0) * p.nB + J i / (p.K0 * p.N0) : ℕ) ∧
  μ (tid + w + i) = (Spec.outCodeOfPos p.L p.m (I i) (J i) : ℕ) ∧
  SegN μ (tid + 2 * w + i * p.L) (Spec.outDigitsOfPos p.L p.m (I i) (J i))

/-- The first i positions are done, and only the output has changed. -/
structure WantedMem (p : Par) (w tid : ℕ) (I J : ℕ → ℕ) (μ μ' : ℕ → ℤ) (i : ℕ) : Prop where
  done : ∀ i' < i, Row p w tid I J μ' i'
  rest : SameOutside μ μ' tid (2 * w + w * p.L)

section Position

variable {p : Par} {w aWI aWJ band dig3 mask tid : ℕ} {I J : ℕ → ℕ}
  (pre : WantedPre lim p w aWI aWJ band dig3 mask tid I J μ)
  (mem : WantedMem p w tid I J μ μ' i) (hi : i < w)
include pre

/-- The subset of a position is one of the K₀² subsets of the table. -/
theorem WantedPre.subsetNo_lt (In Jn : ℕ) : subsetNo p In Jn < p.K0 * p.K0 :=
  Nat.mul_add_lt_mul (Nat.mod_lt _ (K0_pos pre.hmL)) (Nat.mod_lt _ (K0_pos pre.hmL))

omit pre in
/-- K₀² is at most 10^(L+1), which fits in a word by the hypothesis of wanted. -/
theorem K0_mul_K0_le (p : Par) : p.K0 * p.K0 ≤ 10 ^ (p.L + 1) :=
  calc p.K0 * p.K0 ≤ p.L.choose p.m := Nat.sqrt_le _
    _ ≤ 2 ^ p.L := Nat.choose_le_two_pow _ _
    _ ≤ 10 ^ p.L := Nat.pow_le_pow_left (by norm_num) _
    _ ≤ 10 ^ (p.L + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)

include hi

/-- The order of the regions of the memory, as far as the position number i is concerned. -/
theorem WantedPre.sizes :
    tid + (2 * w + w * p.L) ≤ lim.space ∧ aWI + w ≤ tid ∧ aWJ + w ≤ tid ∧ band + 2 * p.N ≤ tid ∧
      dig3 + p.N * p.Lo ≤ tid ∧ mask + p.K0 * p.K0 * p.L ≤ tid ∧ I i < p.N ∧ J i < p.N ∧
      i * p.L + p.L ≤ w * p.L ∧ I i * p.Lo + p.Lo ≤ p.N * p.Lo ∧ J i * p.Lo + p.Lo ≤ p.N * p.Lo ∧
      subsetNo p (I i) (J i) * p.L + p.L ≤ p.K0 * p.K0 * p.L :=
  ⟨pre.room, pre.hWI, pre.hWJ, pre.tab.band_le, pre.tab.dig3_le, pre.tab.mask_le, (pre.hI i hi).2,
    (pre.hJ i hi).2, Nat.mul_add_le_mul hi le_rfl, Nat.mul_add_le_mul (pre.hI i hi).2 le_rfl,
    Nat.mul_add_le_mul (pre.hJ i hi).2 le_rfl, Nat.mul_add_le_mul (pre.subsetNo_lt _ _) le_rfl⟩

include mem

/-- The block before the walk finds what it assumes. -/
theorem WantedPre.prep :
    PrepPre lim μ' (wargs p w aWI aWJ band dig3 mask tid) i (I i) (J i) (I i / (p.K0 * p.N0))
      (J i / (p.K0 * p.N0)) (I i / p.N0 % p.K0) (J i / p.N0 % p.K0) := by
  have hsizes := pre.sizes hi
  have hread : ∀ c, c < tid → μ' c = μ c := fun c hc => mem.rest c (Or.inl hc)
  have hsub := pre.subsetNo_lt (I i) (J i)
  have hKK := K0_mul_K0_le p
  have htile : I i / (p.K0 * p.N0) * p.nB + J i / (p.K0 * p.N0) < p.nB * p.nB :=
    Nat.mul_add_lt_mul (bandOf_lt_numBands pre.hmL p.N _ (pre.hI i hi).2)
      (bandOf_lt_numBands pre.hmL p.N _ (pre.hJ i hi).2)
  have hsquare : p.nB * p.nB ≤ (p.nB + 1) * (p.nB + 1) := Nat.mul_le_mul (by omega) (by omega)
  rw [subsetNo, Spec.maskNo, show N0 p.L p.m = p.N0 from rfl, show K0 p.L p.m = p.K0 from rfl]
    at hsub hsizes
  exact
    { vI := (hread _ (by dsimp only; omega)).trans (pre.hI i hi).1
      vJ := (hread _ (by dsimp only; omega)).trans (pre.hJ i hi).1
      vbI := by rw [hread _ (by dsimp only; omega)]; exact pre.tab.hband _ (pre.hI i hi).2
      vbJ := by rw [hread _ (by dsimp only; omega)]; exact pre.tab.hband _ (pre.hJ i hi).2
      vgI := by rw [hread _ (by dsimp only; omega)]; exact pre.tab.hblock _ (pre.hI i hi).2
      vgJ := by rw [hread _ (by dsimp only; omega)]; exact pre.tab.hblock _ (pre.hJ i hi).2
      hWI := by dsimp only; omega
      hWJ := by dsimp only; omega
      hbI := by dsimp only; omega
      hbJ := by dsimp only; omega
      htile := le_trans (by exact_mod_cast (htile.le.trans hsquare)) pre.hnB
      hsub := le_trans (by exact_mod_cast (hsub.le.trans hKK)) pre.hpow
      hmask := by exact_mod_cast (by omega :
        mask + (I i / p.N0 % p.K0 * p.K0 + J i / p.N0 % p.K0) * p.L ≤ lim.space)
      hdI := by exact_mod_cast (by omega : dig3 + I i * p.Lo ≤ lim.space)
      hdJ := by exact_mod_cast (by omega : dig3 + J i * p.Lo ≤ lim.space) }

/-- The walk finds what it assumes. -/
theorem WantedPre.level :
    LevelPre lim μ' p.m (Spec.unrank p.L p.m (subsetNo p (I i) (J i)))
      (ThreeSumApsp.digitList 3 p.Lo (I i % p.N0)) (ThreeSumApsp.digitList 3 p.Lo (J i % p.N0)) p.L
          p.Lo
      (mask + subsetNo p (I i) (J i) * p.L) (dig3 + I i * p.Lo) (dig3 + J i * p.Lo)
      (tid + 2 * w + i * p.L) := by
  have hsizes := pre.sizes hi
  have hread : ∀ c, c < tid → μ' c = μ c := fun c hc => mem.rest c (Or.inl hc)
  have hsub := pre.subsetNo_lt (I i) (J i)
  have hlen := Spec.length_unrank p.L p.m (subsetNo p (I i) (J i))
  exact
    { len := hlen
      cntIn := Spec.count_unrank (hsub.trans_le (Nat.sqrt_le _))
      cnt := Spec.count_false_unrank (hsub.trans_le (Nat.sqrt_le _))
      hmk := fun l hl => by
        rw [hread _ (by omega), pre.tab.hmask _ hsub l (by simpa [hlen] using hl),
          List.getElem_map, List.getD_eq_getElem _ _ (by rw [hlen]; exact hl)]
      segI := (pre.tab.hdig3 _ (pre.hI i hi).2).of_sameOutside mem.rest
        (Or.inl (by rw [ThreeSumApsp.length_digitList]; omega))
      segJ := (pre.tab.hdig3 _ (pre.hJ i hi).2).of_sameOutside mem.rest
        (Or.inl (by rw [ThreeSumApsp.length_digitList]; omega))
      lenI := ThreeSumApsp.length_digitList ..
      lenJ := ThreeSumApsp.length_digitList ..
      ltI := fun _ => ThreeSumApsp.lt_of_mem_digitList (by norm_num)
      ltJ := fun _ => ThreeSumApsp.lt_of_mem_digitList (by norm_num)
      am_le := by omega
      aI_le := by omega
      aJ_le := by omega
      row_le := by omega
      pow_le := pre.hpow }

/-- After the walk and the two stores the position number i is done. -/
theorem WantedMem.next {μ₂ : ℕ → ℤ}
    (lm : LevelMem μ' μ₂ p.m (Spec.unrank p.L p.m (subsetNo p (I i) (J i)))
      (ThreeSumApsp.digitList 3 p.Lo (I i % p.N0)) (ThreeSumApsp.digitList 3 p.Lo (J i % p.N0)) p.L
      (tid + 2 * w + i * p.L) p.L) :
    WantedMem p w tid I J μ
      (Function.update (Function.update μ₂ (tid + i)
          ((I i / (p.K0 * p.N0) * p.nB + J i / (p.K0 * p.N0) : ℕ) : ℤ)) (tid + w + i)
        (accAt p.m (Spec.unrank p.L p.m (subsetNo p (I i) (J i)))
          (ThreeSumApsp.digitList 3 p.Lo (I i % p.N0)) (ThreeSumApsp.digitList 3 p.Lo (J i % p.N0))
              p.L : ℤ))
      (i + 1) := by
  have hsizes := pre.sizes hi
  -- After all levels the digits are those of the output string of the position.
  have hall : (Spec.outDigitsOfPos p.L p.m (I i) (J i)).take p.L
      = Spec.outDigitsOfPos p.L p.m (I i) (J i) :=
    List.take_of_length_le (Spec.length_outDigitsOfPos ..).le
  have hdone : SegN μ₂ (tid + 2 * w + i * p.L)
      ((Spec.outDigitsOfPos p.L p.m (I i) (J i)).take p.L) := lm.done
  rw [hall] at hdone
  -- Only two cells and the row of digits of this position have changed since the round began.
  have hsame : ∀ (x y : ℤ) (c : ℕ), c ≠ tid + i → c ≠ tid + w + i →
      (c < tid + 2 * w + i * p.L ∨ tid + 2 * w + i * p.L + p.L ≤ c) →
      Function.update (Function.update μ₂ (tid + i) x) (tid + w + i) y c = μ' c :=
    fun x y c h₁ h₂ h₃ => by
      rw [Function.update_of_ne h₂, Function.update_of_ne h₁]
      exact lm.rest c h₃
  refine ⟨fun i' hi' => ?_, fun c hc => ?_⟩
  · rcases Nat.lt_succ_iff_lt_or_eq.1 hi' with hlt | rfl
    · obtain ⟨htile, hcode, hdigits⟩ := mem.done i' hlt
      have hrows : i' * p.L + p.L ≤ i * p.L := Nat.mul_add_le_mul hlt le_rfl
      refine ⟨?_, ?_, fun l hl => ?_⟩
      · rw [hsame _ _ _ (by omega) (by omega) (by omega)]
        exact htile
      · rw [hsame _ _ _ (by omega) (by omega) (by omega)]
        exact hcode
      · have hlL : l < p.L := by simpa using hl
        rw [hsame _ _ _ (by omega) (by omega) (by omega)]
        exact hdigits l hl
    · refine ⟨?_, ?_, fun l hl => ?_⟩
      · rw [Function.update_of_ne (by omega), Function.update_self]
      · rw [Function.update_self, Spec.outCodeOfPos, ← hall]
        rfl
      · have hlL : l < p.L := by simpa using hl
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
        exact hdone l hl
  · rw [hsame _ _ c (by omega) (by omega) (by omega)]
    exact mem.rest c hc

end Position

/-- The invariant of the loop over the positions, before the position number i. -/
def WantedInv (p : Par) (w aWI aWJ band dig3 mask tid : ℕ) (I J : ℕ → ℕ) (μ : ℕ → ℤ) (i : ℕ)
    (σ : State) : Prop :=
  ∃ (x₁ x₂ x₃ x₄ x₅ x₆ x₇ dig x₈ : ℤ) (μ' : ℕ → ℤ),
    σ = wstate (wargs p w aWI aWJ band dig3 mask tid) i x₁ x₂ x₃ x₄ x₅ x₆ x₇
      (tid + 2 * w + i * p.L) dig x₈ μ' ∧
    WantedMem p w tid I J μ μ' i

variable {p : Par} {w aWI aWJ band dig3 mask tid : ℕ} {I J : ℕ → ℕ}

/-- **One position.** -/
theorem wantedRound_ends (std : Std lim)
    (pre : WantedPre lim p w aWI aWJ band dig3 mask tid I J μ) (hi : i < w) {σ : State}
    (hσ : WantedInv p w aWI aWJ band dig3 mask tid I J μ i σ) :
    Ends lim P d (prepBlock ;; levelLoop ;; finishBlock) σ (42 * p.L + 82)
      (WantedInv p w aWI aWJ band dig3 mask tid I J μ (i + 1)) := by
  obtain ⟨x₁, x₂, x₃, x₄, x₅, x₆, x₇, dig, x₈, μ', rfl, mem⟩ := hσ
  have hsizes := pre.sizes hi
  -- the position, its tile and the three addresses
  light_piece (prepBlock_ends std (pre.prep mem hi) x₁ x₂ x₃ x₄ x₅ x₆ x₇ dig x₈) with _ rfl
  -- the walk along the mask
  light_piece (levelLoop_ends std (pre.level mem hi) dig) with _ ⟨dig', μ₂, rfl, lm⟩
  -- the tile and the code are stored
  light_piece (finishBlock_ends std (by dsimp only; omega) (by dsimp only; omega) _ _ _ _ _ _ _ _
    _) with _ rfl
  exact ⟨_, _, _, _, _, _, _, _, _, _, by rw [Nat.succ_mul i p.L, ← Nat.add_assoc],
    mem.next pre hi lm⟩

/-- **wanted** writes tile numbers, codes and digits, changes nothing else, and takes at most
tWanted w L steps. -/
theorem wantedBody_ends (std : Std lim)
    (pre : WantedPre lim p w aWI aWJ band dig3 mask tid I J μ) :
    Ends lim P d wantedBody
      ⟨frame [w, p.L, p.Lo, p.N, p.K0, p.nB, aWI, aWJ, band, dig3, mask, tid], μ⟩ (tWanted w p.L)
      fun σ' => WantedMem p w tid I J μ σ'.mem w := by
  have hw := std.space_le
  have h100 := std.const_le
  have hroom := pre.room
  unfold wantedBody tWanted
  -- i := 0; row := tid + w + w
  light_set (0 : ℕ)
  light_set (tid + 2 * w + 0 * p.L : ℕ)
  -- while i < w
  refine Ends.whileConst (WantedInv p w aWI aWJ band dig3 mask tid I J μ) w (42 * p.L + 82) ?start
    ?round ?done (by simp; exact Nat.mul_le_mul_left _ (by omega))
  case start =>
    exact ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, μ, by rw [wstate, ← frame_append_zeros _ 2]; rfl,
      fun _ h => absurd h (by omega), .refl⟩
  case round =>
    intro i σ hi hσ
    obtain ⟨x₁, x₂, x₃, x₄, x₅, x₆, x₇, dig, x₈, μ', rfl, -⟩ := id hσ
    exact ⟨⟨trivial, trivial⟩, by simpa using hi, wantedRound_ends std pre hi hσ⟩
  case done =>
    rintro _ ⟨x₁, x₂, x₃, x₄, x₅, x₆, x₇, dig, x₈, μ', rfl, mem⟩
    exact ⟨⟨trivial, trivial⟩, by simp, mem⟩

end Light.Sec2.Wanted

namespace Light.Sec2

open ThreeSumApsp Wanted

variable {lim : Limits} {P : Program}

/-- **wanted**: in a program that has Wanted.wantedBody as procedure number pWanted, a call writes
the tile, the code and the digits of the code of each wanted position, changes no other cell, and
takes at most 86 (w + 1) (L + 1) steps. -/
theorem wanted_entry (std : Std lim) (hP : P[pWanted]? = some wantedBody) {c : ℕ} (hc : 86 ≤ c) :
    WantedSpec lim P c := by
  intro p w aWI aWJ band dig3 mask tid μ I J pre d _
  refine .mono_const (.of_body hP ((wantedBody_ends std pre).mono ?_ ?_)) hc
  · have hleft : w * (42 * p.L + 86) = 42 * (w * p.L) + 86 * w := by ring
    have hright : 86 * ((w + 1) * (p.L + 1)) = 86 * (w * p.L) + 86 * w + 86 * p.L + 86 := by ring
    unfold tWanted
    omega
  · rintro σ' ⟨hrows, hrest⟩
    refine ⟨fun i hi => ?_, hrest⟩
    obtain ⟨htile, hcode, hdigits⟩ := hrows i hi
    exact ⟨htile, hcode, (Spec.digitList_outCodeOfPos ..).symm ▸ hdigits⟩

end Light.Sec2

end
end

section

/-!
# Theorem 5 in the light language: gathering the codes in sorted order

Section 2.4.4: "sort the sets W_T", the wanted positions of each tile T.  Sorting produces a
permutation of the wanted positions.  The procedure gather(w, perm, src, dst) then copies their
codes into sorted order: dst[i] := src[perm[i]] for i < w.

gather_entry shows that a call ends within 20 (w + 1) steps, with dst[i] = src[π[i]] for the list π
at perm, and that no cell outside the w cells of dst has changed.  The proof is one loop with the
invariant GatherInv; each round reads two cells that are still as at the start and writes dst[i].
-/

@[expose] public section

namespace Light.Sec2

open ThreeSumApsp

variable {lim : Limits} {P : Program}

namespace GatherLocal

/-- The number w of cells. -/
abbrev Len : ℕ := 0
/-- The permutation. -/
abbrev Perm : ℕ := 1
/-- The array that is read. -/
abbrev Src : ℕ := 2
/-- The array that is written. -/
abbrev Dest : ℕ := 3
/-- The counter i of the loop. -/
abbrev Pos : ℕ := 4

end GatherLocal

open GatherLocal

/-- gather(w, perm, src, dst): dst[i] := src[perm[i]] for i < w. -/
def gatherBody : Stmt :=
  .for Pos (v Len) (.store (v Dest +' v Pos) (M (v Src +' M (v Perm +' v Pos))))

/-- The memory before round i: the first i cells of dst are filled, and no cell outside the w cells
of dst has changed. -/
def GatherInv (μ : ℕ → ℤ) (w src dst : ℕ) (π : List ℕ) (i : ℕ) (μ' : ℕ → ℤ) : Prop :=
  (∀ j (h : j < π.length), j < i → μ' (dst + j) = μ (src + π[j])) ∧ SameOutside μ μ' dst w

/-- **gather**: a call ends within 20 (w + 1) steps with dst[i] = src[π[i]] for i < w, and no cell
outside the w cells of dst has changed. -/
theorem gather_entry (std : Std lim) (hP : P[pGather]? = some gatherBody) {c : ℕ} (hc : 20 ≤ c) :
    GatherSpec lim P c := by
  intro w perm src dst μ π hspace hlen hperm hlt hpermDst hsrcDst d _
  have hword := std.space_le
  have hconst := std.const_le
  refine .mono_const (.of_body hP ?_) hc
  -- for i < w
  refine Ends.forFrame (GatherInv μ w src dst π) w
    ⟨fun j _ hj => absurd hj (by omega), .refl⟩ ?round ?done
  case round =>
    rintro i μ' hi ⟨filled, rest⟩
    -- The two cells that the round reads are still as at the start: perm[i] = π[i], and src[π[i]].
    have hiπ : i < π.length := by omega
    have hentry : π[i] < w := hlt _ (List.getElem_mem _)
    have hp : μ' (perm + i) = (π[i] : ℕ) := (rest _ (by omega)).trans (hperm.getElem hiπ)
    have hs : μ' (src + π[i]) = μ (src + π[i]) := rest _ (by omega)
    -- dst[i] := src[perm[i]]
    light_store (dst + i) (μ (src + π[i])) using hp, hs
    refine ⟨rfl, fun j hj hji => ?_, rest.update ⟨by omega, by omega⟩ _⟩
    -- The cells below dst + i are as before, and the cell dst + i has just been written.
    rcases Nat.lt_succ_iff_lt_or_eq.1 hji with hji | rfl
    · exact (Function.update_of_ne (by omega) _ _).trans (filled j hj hji)
    · exact Function.update_self ..
  case done => exact fun μ' ⟨filled, rest⟩ => ⟨fun j hj => filled j hj (by omega), rest⟩

end Light.Sec2

end
end

section

/-!
# The tries of all tiles

Proof of Theorem 30, "Preprocessing": "Finally, we compute the values of all the boxes of each of
the at most 4N²/M tiles". The routine `tile` builds the trie of a tile, and this routine calls it
for every tile. The tiles are taken in row-major order. Three pointers move along: the address of
the encoding of the row band, that of the column band, and the cell for the root of the tile. The
text has three parts, one inside the other: one tile (`allTilesStep`), one row of tiles
(`allTilesRow`), all rows (`allTilesBody`). The invariant `AllTiles.Inv` says what the memory holds
before the tile (β, β'); there is one lemma for each part.
-/

@[expose] public section

namespace Light.Sec4

open ThreeSumApsp ThreeSumApsp.Spec

/-! ## The program -/

namespace AllTiles

/-- The local variables of `allTiles`: the arguments aENCA, aENCB, nB, T, aR, tr, fp, cur, box, L,
mt; the row band β, the column band β', the cell for the root of the tile, the address of the
encoding of the row band, that of the column band, and a local for a result that is not used. -/
abbrev EncA : ℕ := 0
@[inherit_doc EncA] abbrev EncB : ℕ := 1
@[inherit_doc EncA] abbrev Bands : ℕ := 2
@[inherit_doc EncA] abbrev Leaves : ℕ := 3
@[inherit_doc EncA] abbrev RootTab : ℕ := 4
@[inherit_doc EncA] abbrev Tries : ℕ := 5
@[inherit_doc EncA] abbrev Free : ℕ := 6
@[inherit_doc EncA] abbrev Cur : ℕ := 7
@[inherit_doc EncA] abbrev Box : ℕ := 8
@[inherit_doc EncA] abbrev Levels : ℕ := 9
@[inherit_doc EncA] abbrev Last : ℕ := 10
@[inherit_doc EncA] abbrev RowBand : ℕ := 11
@[inherit_doc EncA] abbrev ColBand : ℕ := 12
@[inherit_doc EncA] abbrev RootPtr : ℕ := 13
@[inherit_doc EncA] abbrev RowEnc : ℕ := 14
@[inherit_doc EncA] abbrev ColEnc : ℕ := 15
@[inherit_doc EncA] abbrev Void : ℕ := 16

end AllTiles

open AllTiles in
/-- One tile, and on to the next column band. -/
def allTilesStep : Stmt :=
  .call Proc.tile [v RowEnc, v ColEnc, v RootPtr, v Tries, v Free, v Cur, v Box, v Levels, v Last]
    Void ;;
  .set RootPtr (v RootPtr +' k 1) ;;
  .set ColEnc (v ColEnc +' v Leaves) ;;
  .set ColBand (v ColBand +' k 1)

open AllTiles in
/-- One row of tiles, and on to the first tile of the next row band. -/
def allTilesRow : Stmt :=
  .while (v ColBand <' v Bands) allTilesStep ;;
  .set RowEnc (v RowEnc +' v Leaves) ;;
  .set RowBand (v RowBand +' k 1) ;;
  .set ColBand (k 0) ;;
  .set ColEnc (v EncB)

open AllTiles in
/-- allTiles(aENCA, aENCB, nB, T, aR, tr, fp, cur, box, L, mt). -/
def allTilesBody : Stmt :=
  .set RowBand (k 0) ;;
  .set ColBand (k 0) ;;
  .set RootPtr (v RootTab) ;;
  .set RowEnc (v EncA) ;;
  .set ColEnc (v EncB) ;;
  .set Void (k 0) ;;
  .while (v RowBand <' v Bands) allTilesRow

namespace AllTiles

/-! ## The invariant and one tile -/

variable {lim : Limits} {P : Program} {d : ℕ} {μ : ℕ → ℤ} {x : AllTilesArgs} {β β' : ℕ} {σ : State}

/-- The tries and the roots of the tiles before the tile (β, β'). -/
def triesBefore (x : AllTilesArgs) (β β' : ℕ) : TrieStore :=
  allTries x.L x.m x.t (tilesBefore x.nB x.encA x.encB β β')

/-- What the memory μ' holds before the tile (β, β'): the tries and the roots of the tiles before
it; nothing below cur or behind the trie area has changed since μ. -/
structure Mem (μ μ' : ℕ → ℤ) (x : AllTilesArgs) (β β' : ℕ) : Prop where
  trie : TrieMem μ' x.tr x.cap x.fp (triesBefore x β β').cells
  roots : SegN μ' x.aR (triesBefore x β β').roots
  same : SameOn x.Kept μ μ'

/-- The state before the tile (β, β'): the three pointers stand at this tile, and the memory is as
Mem says. -/
def Inv (μ : ℕ → ℤ) (x : AllTilesArgs) (β β' : ℕ) (σ : State) : Prop :=
  ∃ (void : ℤ) (μ' : ℕ → ℤ),
    σ = ⟨frame [x.aENCA, x.aENCB, x.nB, (10 ^ x.L : ℕ), x.aR, x.tr, x.fp, x.cur, x.box, x.L,
      (x.m - x.t : ℕ), β, β', (x.aR + (β * x.nB + β') : ℕ), (x.aENCA + β * 10 ^ x.L : ℕ),
      (x.aENCB + β' * 10 ^ x.L : ℕ), void], μ'⟩ ∧
    Mem μ μ' x β β'

/-- The arguments of the call of `tile` for the tile (β, β'), and the data behind them. -/
def tileArgs (x : AllTilesArgs) (β β' : ℕ) : TileArgs where
  L := x.L
  m := x.m
  t := x.t
  encA := x.encA β
  encB := x.encB β'
  aA := x.aENCA + β * 10 ^ x.L
  aB := x.aENCB + β' * 10 ^ x.L
  tr := x.tr
  cap := x.cap
  fp := x.fp
  cur := x.cur
  box := x.box
  aR := x.aR
  s := triesBefore x β β'
  old := storedAll x.L x.m x.t (tilesBefore x.nB x.encA x.encB β β')
  lo := 1

/-- The surroundings of the tile (β, β'). -/
private theorem tileCtx (C : AllTilesPre lim μ x) (hβ : β < x.nB) (hβ' : β' < x.nB) :
    TileCtx lim x.L x.m x.t (x.encA β) (x.encB β') (x.aENCA + β * 10 ^ x.L)
      (x.aENCB + β' * 10 ^ x.L) x.tr x.cap x.fp x.cur x.box := by
  have horder := C.order
  have hrow := Nat.mul_add_le_mul hβ (le_refl (10 ^ x.L))
  have hcol := Nat.mul_add_le_mul hβ' (le_refl (10 ^ x.L))
  obtain ⟨A, B, hA, hB, hAB⟩ := C.value_le
  generalize β * 10 ^ x.L = a at *
  generalize β' * 10 ^ x.L = b at *
  generalize x.nB * 10 ^ x.L = z at *
  generalize x.nB * x.nB = q at *
  exact
    { std := C.std, ht := C.t_le, hmL := C.m_le, value_le := ⟨A, B, hA β hβ, hB β' hβ', hAB⟩
      pow_le := C.pow_le, layout := by light_order }

/-- Each tile before (β, β') has one root. -/
private theorem length_roots_triesBefore (x : AllTilesArgs) (β β' : ℕ) :
    (triesBefore x β β').roots.length = β * x.nB + β' := by
  rw [triesBefore, length_roots_allTries, length_tilesBefore]

/-- Before the tile (β, β') the memory holds what tile assumes. -/
private theorem tileArgs_pre (C : AllTilesPre lim μ x) (hβ : β < x.nB) (hβ' : β' < x.nB)
    {μ' : ℕ → ℤ} (M : Mem μ μ' x β β') : TilePre lim μ' (tileArgs x β β') := by
  light_facts C
  have hi := Nat.mul_add_lt_mul hβ hβ'
  have hrow := Nat.mul_add_le_mul hβ (le_refl (10 ^ x.L))
  have hcol := Nat.mul_add_le_mul hβ' (le_refl (10 ^ x.L))
  have hlenR := length_roots_triesBefore x β β'
  have hlenT := length_allTries_le x.L x.m x.t (tilesBefore x.nB x.encA x.encB β β')
  rw [length_tilesBefore] at hlenT
  have hroom := Nat.mul_add_le_mul hi (le_refl (11 * (1 + x.L * (boxes x.L x.m x.t).card)))
  have hA : Seg μ' (x.aENCA + β * 10 ^ x.L) (arrT (x.encA β)) :=
    (C.segA β hβ).keep (by light_keep [M.same, length_arrT (x.encA β)])
  have hB : Seg μ' (x.aENCB + β' * 10 ^ x.L) (arrT (x.encB β')) :=
    (C.segB β' hβ').keep (by light_keep [M.same, length_arrT (x.encB β')])
  have hlenT' : (triesBefore x β β').cells.length
      ≤ 1 + (β * x.nB + β') * (11 * (1 + x.L * (boxes x.L x.m x.t).card)) := hlenT
  exact
    { ctx := tileCtx C hβ hβ'
      rep := allTries_rep x.L x.m x.t _
      trie := M.trie
      roots := M.roots
      segA := hA
      segB := hB
      room := by simp only [tileArgs]; omega
      rootsPlace := by simp only [tileArgs, TileArgs.cells]; omega }

/-- The tries after the tile (β, β'). -/
private theorem tries_tileArgs (x : AllTilesArgs) (β β' : ℕ) :
    (tileArgs x β β').tries = triesBefore x β (β' + 1) := by
  rw [triesBefore, tilesBefore_succ, allTries_snoc]
  rfl

/-- The call of `tile` for the tile (β, β') leads from the memory before this tile to the memory
before the next one. -/
private theorem tile_meets (hTile : TileSpec lim P) (C : AllTilesPre lim μ x) (hβ : β < x.nB)
    (hβ' : β' < x.nB) (hd : d + 3 ≤ lim.depth) {μ' : ℕ → ℤ} (M : Mem μ μ' x β β') :
    Meets lim P Proc.tile d [(x.aENCA + β * 10 ^ x.L : ℕ), (x.aENCB + β' * 10 ^ x.L : ℕ),
      (x.aR + (β * x.nB + β') : ℕ), x.tr, x.fp, x.cur, x.box, x.L, (x.m - x.t : ℕ)] μ'
      (tTile x.L x.m x.t) fun _ μ'' => Mem μ μ'' x β (β' + 1) := by
  have horder := C.order
  have hlenR := length_roots_triesBefore x β β'
  have hi := Nat.mul_add_lt_mul hβ hβ'
  have hmeets := hTile _ μ' (tileArgs_pre C hβ hβ' M) _ hd
  rw [← hlenR]
  refine hmeets.mono le_rfl fun _ μ'' ⟨htrie, hroots, same⟩ =>
    ⟨tries_tileArgs x β β' ▸ htrie, tries_tileArgs x β β' ▸ hroots,
      M.same.then same fun c hc => ⟨hc, ?_⟩⟩
  -- a cell below cur or behind the trie area is none of those that tile may change
  have hc' : c < x.cur ∨ x.tr + x.cap ≤ c := hc
  simp only [TileArgs.Kept, tileArgs, Outside]
  omega

/-- One tile: the call, and the pointers move on. -/
private theorem step_spec (hTile : TileSpec lim P) (C : AllTilesPre lim μ x) (hβ : β < x.nB)
    (hβ' : β' < x.nB) (hd : d + 4 ≤ lim.depth) (h : Inv μ x β β' σ) :
    Ends lim P d allTilesStep σ (tTile x.L x.m x.t + 23) (Inv μ x β (β' + 1)) := by
  obtain ⟨void, μ₁, rfl, M⟩ := h
  light_facts C C.std
  -- tile(rowEnc, colEnc, rootPtr, …)
  light_call (tile_meets hTile C hβ hβ' (by omega) M) with void' μ₂ M₂
  -- rootPtr := rootPtr + 1; colEnc := colEnc + leaves; colBand := colBand + 1
  have hptr : x.aR + (β * x.nB + (β' + 1)) = x.aR + (β * x.nB + β') + 1 := by ring
  have hcol : x.aENCB + (β' + 1) * 10 ^ x.L = x.aENCB + β' * 10 ^ x.L + 10 ^ x.L := by ring
  have hi := Nat.mul_add_lt_mul hβ hβ'
  have hcolS := Nat.mul_add_le_mul hβ' (le_refl (10 ^ x.L))
  have hbands : x.nB ≤ x.nB * 10 ^ x.L := Nat.le_mul_of_pos_right _ (by positivity)
  unfold Inv
  rw [hptr, hcol]
  -- names for the products
  generalize β * x.nB + β' = ptr at *
  generalize x.aENCA + β * 10 ^ x.L = row at *
  generalize β' * 10 ^ x.L = off at *
  generalize x.nB * 10 ^ x.L = all at *
  generalize 10 ^ x.L = leaves at *
  light_set (x.aR + ptr + 1 : ℕ)
  light_set (x.aENCB + off + leaves : ℕ)
  light_set (β' + 1 : ℕ)
  exact ⟨void', μ₂, rfl, M₂⟩

/-! ## One row, and all rows -/

/-- One row of tiles. -/
private theorem row_spec (hTile : TileSpec lim P) (C : AllTilesPre lim μ x) (hβ : β < x.nB)
    (hd : d + 4 ≤ lim.depth) (h : Inv μ x β 0 σ) :
    Ends lim P d allTilesRow σ (x.nB * (tTile x.L x.m x.t + 27) + 16) (Inv μ x (β + 1) 0) := by
  light_facts C C.std
  -- while β' < nB: one tile
  refine Ends.next _ (Ends.whileConst (Inv μ x β) x.nB (tTile x.L x.m x.t + 23) h ?round ?done
    le_rfl) (by simp; ring_nf; omega)
  case round =>
    rintro β' σ hβ' hI
    have hstep := step_spec hTile C hβ hβ' hd hI
    obtain ⟨void, μ', rfl, -⟩ := hI
    exact ⟨by simp, by simpa using hβ', hstep⟩
  case done =>
    rintro _ ⟨void, μ', rfl, M⟩
    refine ⟨by simp, by simp, ?_⟩
    -- rowEnc := rowEnc + leaves; rowBand := rowBand + 1; colBand := 0; colEnc := encB
    have hptr : x.aR + ((β + 1) * x.nB + 0) = x.aR + (β * x.nB + x.nB) := by ring
    have hrow : x.aENCA + (β + 1) * 10 ^ x.L = x.aENCA + β * 10 ^ x.L + 10 ^ x.L := by ring
    have hcol : x.aENCB + 0 * 10 ^ x.L = x.aENCB := by ring
    have hrowS := Nat.mul_add_le_mul hβ (le_refl (10 ^ x.L))
    have hbands : x.nB ≤ x.nB * 10 ^ x.L := Nat.le_mul_of_pos_right _ (by positivity)
    have hbefore : triesBefore x β x.nB = triesBefore x (β + 1) 0 := by
      rw [triesBefore, tilesBefore_row, triesBefore]
    have M' : Mem μ μ' x (β + 1) 0 := ⟨hbefore ▸ M.trie, hbefore ▸ M.roots, M.same⟩
    unfold Inv
    rw [hptr, hrow, hcol]
    -- names for the products
    generalize x.aR + (β * x.nB + x.nB) = ptr at *
    generalize β * 10 ^ x.L = off at *
    generalize x.nB * 10 ^ x.L = all at *
    generalize 10 ^ x.L = leaves at *
    light_set (x.aENCA + off + leaves : ℕ)
    light_set (β + 1 : ℕ)
    light_set (0 : ℕ)
    light_set (x.aENCB : ℕ)
    exact ⟨void, μ', rfl, M'⟩

/-- The time of all rows. -/
private theorem time_le (nB T : ℕ) : 12 + (nB * (4 + (nB * (T + 27) + 16)) + 4)
    ≤ nB * (nB * (T + 80) + 40) + 30 := by
  have hrow : nB * (T + 27) ≤ nB * (T + 80) := Nat.mul_le_mul_left _ (by omega)
  have hall : nB * (4 + (nB * (T + 27) + 16)) ≤ nB * (nB * (T + 80) + 40) :=
    Nat.mul_le_mul_left _ (by omega)
  omega

end AllTiles

open AllTiles in
/-- **`allTiles`** meets its specification. -/
theorem allTiles_spec {lim : Limits} {P : Program} (hP : P[Proc.allTiles]? = some allTilesBody)
    (hTile : TileSpec lim P) : AllTilesSpec lim P := by
  intro x μ C
  refine fun d hd => ⟨allTilesBody, hP, ?_⟩
  light_facts C.std
  have htime := time_le x.nB (tTile x.L x.m x.t)
  unfold tAllTiles
  -- β := 0; β' := 0; the three pointers at the first tile
  light_set (0 : ℕ)
  light_set (0 : ℕ)
  light_set (x.aR : ℕ)
  light_set (x.aENCA : ℕ)
  light_set (x.aENCB : ℕ)
  light_set 0
  -- while β < nB: one row
  refine Ends.whileConst (fun β => Inv μ x β 0) x.nB (x.nB * (tTile x.L x.m x.t + 27) + 16) ?start
    ?round ?done (by simp; omega)
  case start =>
    refine ⟨0, μ, by simp, ?_, ?_, .refl⟩
    · rw [triesBefore, tilesBefore_zero]
      exact C.trie
    · rw [triesBefore, tilesBefore_zero]
      simp [allTries, SegN, Seg]
  case round =>
    rintro β σ hβ hI
    have hrow := row_spec hTile C hβ hd hI
    obtain ⟨void, μ', rfl, -⟩ := hI
    exact ⟨by simp, by simpa using hβ, hrow⟩
  case done =>
    rintro _ ⟨void, μ', rfl, M⟩
    have hall : triesBefore x x.nB 0 = x.tries := by
      rw [triesBefore, tilesBefore_all, AllTilesArgs.tries]
    exact ⟨by simp, by simp, hall ▸ M.trie, hall ▸ M.roots, M.same⟩

end Light.Sec4

end
end

section

/-!
# Horner's rule: the code of a string of decimal digits

horner(a, L) returns the number whose L decimal digits, most significant first, are in the cells
from a.  It is used to index an encoding by a leaf (Section 4.3: "The encodings are indexed by the
leaves (Section 2.4.1) […].  Thus reading the product at a leaf […] takes O(L) operations").

After i rounds the routine holds the number formed by the first i digits (`Horner.Inv`).  One more
digit multiplies it by ten and adds the digit (`ofDigitList_take_succ`), and it stays below 10^L
(`ofDigitList_lt`), which fits in a word.  `horner_spec` is the specification.
-/

@[expose] public section

open ThreeSumApsp

namespace Light.Sec4

open ThreeSumApsp.Spec

namespace Horner

/-- The local variables of horner: the arguments (the address of the string and its length), the
level, and the number formed so far.  Local 0 also takes the result. -/
abbrev Str : ℕ := 0
@[inherit_doc Str] abbrev Result : ℕ := 0
@[inherit_doc Str] abbrev Len : ℕ := 1
@[inherit_doc Str] abbrev Level : ℕ := 2
@[inherit_doc Str] abbrev Acc : ℕ := 3

/-- Before round i the number formed by the first i digits has been computed.  The memory is not
changed. -/
def Inv (a : ℕ) (l : List ℕ) (μ : ℕ → ℤ) (i : ℕ) (σ : State) : Prop :=
  σ = ⟨frame [a, l.length, i, (ofDigitList 10 (l.take i) : ℕ)], μ⟩

end Horner

open Horner in
/-- horner(str, len): multiply by ten and add the next digit, from the most significant digit on. -/
def hornerBody : Stmt :=
  .set Level (k 0) ;;
  .set Acc (k 0) ;;
  .while (v Level <' v Len) (
    .set Acc (v Acc *' k 10 +' M (v Str +' v Level)) ;;
    .set Level (v Level +' k 1)) ;;
  .set Result (v Acc)

open Horner in
/-- **horner** returns the number with the given decimal digits, and leaves the memory as it
was. -/
theorem horner_spec {lim : Limits} {P : Program} (hP : P[Proc.horner]? = some hornerBody)
    (hs : Std lim) : HornerSpec lim P := by
  rintro a _ l μ hseg rfl hd ha hpow
  refine fun d _ => ⟨hornerBody, hP, ?_⟩
  light_facts hs
  -- every number formed on the way is below 10^L, so it fits in a word
  have hfits : ∀ i ≤ l.length, ((ofDigitList 10 (l.take i) : ℕ) : ℤ) < lim.word := fun i hi => by
    have hlt := ofDigitList_lt (b := 10) (l.take i) fun x hx => hd x (List.mem_of_mem_take hx)
    have hpow' : 10 ^ (l.take i).length ≤ 10 ^ l.length :=
      Nat.pow_le_pow_right (by norm_num) (List.length_take_le' _ _)
    exact lt_of_lt_of_le (by exact_mod_cast hlt.trans_le hpow') hpow
  unfold tHorner
  -- level := 0; acc := 0
  light_set (0 : ℕ)
  light_set (0 : ℕ)
  -- while level < len
  refine Ends.next _ (Ends.whileBlock (Inv a l μ) l.length ?start ?round ?done (hT := le_rfl))
  case start => rfl
  case round =>
    rintro i _ hi rfl
    have hcell : μ (a + i) = (l.getD i 0 : ℕ) := hseg.read hi
    have hnext : ((ofDigitList 10 (l.take (i + 1)) : ℕ) : ℤ)
        = (ofDigitList 10 (l.take i) : ℕ) * 10 + (l.getD i 0 : ℕ) := by
      exact_mod_cast ofDigitList_take_succ 10 l hi
    have hfit := hfits (i + 1) hi
    generalize l.getD i 0 = digit at hcell hnext
    -- acc := acc * 10 + mem[str + level]; level := level + 1
    refine ⟨by light_side, by light_side, by light_side [hcell], ?_⟩
    simp [Horner.Inv, update_frame_setLocal, hcell, hnext]
  case done =>
    rintro _ rfl
    refine ⟨by light_side, by light_side, ?_⟩
    -- return acc
    light_set (ofDigitList 10 l : ℕ) using List.take_length
    exact ⟨rfl, rfl⟩

end Light.Sec4

end
end

section

/-!
# Looking up a string in a trie (Section 4.3)

"looking up or inserting a box, takes O(L) operations": the routine follows the symbols of the box
down from the root.  A vertex is a block of eleven consecutive cells of the trie area, one for each
symbol, holding the address of the child; a vertex at depth L holds the value in its first cell.
Addresses are relative to the base of the area, so the model is `Spec.trieLookup` on the array T
that the area holds.

The loop goes down one level in each round.  Its invariant (`Lookup.Inv`) says that the walk from
the current vertex along the rest of the string ends where the walk from the root along the whole
string ends, and that it stays inside the array (`Spec.WalkOK`); `Lookup.walk_step` says what one
step down does to both facts.  `lookup_spec` is the specification.
-/

@[expose] public section

namespace Light.Sec4

open ThreeSumApsp ThreeSumApsp.Spec

namespace Lookup

/-- The local variables of lookup: the arguments (the base of the trie area, the root, which becomes
the current vertex, the address of the string and its length) and the level.  Local 0 also takes the
result. -/
abbrev Area : ℕ := 0
@[inherit_doc Area] abbrev Result : ℕ := 0
@[inherit_doc Area] abbrev Vertex : ℕ := 1
@[inherit_doc Area] abbrev Key : ℕ := 2
@[inherit_doc Area] abbrev Len : ℕ := 3
@[inherit_doc Area] abbrev Level : ℕ := 4

end Lookup

open Lookup in
/-- lookup(area, root, key, len): follow the symbols of the string down from the root, and return
the first cell of the vertex that is reached. -/
def lookupBody : Stmt :=
  .set Level (k 0) ;;
  .while (v Level <' v Len) (
    .set Vertex (M (v Area +' v Vertex +' M (v Key +' v Level))) ;;
    .set Level (v Level +' k 1)) ;;
  .set Result (M (v Area +' v Vertex))

namespace Lookup

variable {T : List ℤ} {kl : List ℕ} {p i : ℕ}

/-- One step down: the current vertex lies inside the array, the pointer for the next symbol is
positive, and the walk goes on from the child. -/
private theorem walk_step (hi : i < kl.length) (hok : WalkOK T p (kl.drop i)) :
    p + 11 ≤ T.length ∧ 0 < T.getD (p + kl[i]) 0 ∧
      WalkOK T (T.getD (p + kl[i]) 0).toNat (kl.drop (i + 1)) ∧
      trieWalk T p (kl.drop i) = trieWalk T (T.getD (p + kl[i]) 0).toNat (kl.drop (i + 1)) := by
  rw [List.drop_eq_getElem_cons hi] at hok ⊢
  exact ⟨hok.2.1, hok.2.2.1, hok.2.2.2, rfl⟩

/-- Before round i: the walk from the current vertex p along the rest of the string stays inside the
array and ends where the walk from the root ends.  The memory is not changed. -/
def Inv (tr root key : ℕ) (T : List ℤ) (kl : List ℕ) (μ : ℕ → ℤ) (i : ℕ) (σ : State) : Prop :=
  ∃ p : ℕ, σ = ⟨frame [tr, p, key, kl.length, i], μ⟩ ∧ WalkOK T p (kl.drop i) ∧
    trieWalk T root kl = trieWalk T p (kl.drop i)

end Lookup

open Lookup in
/-- **lookup** returns the value stored for the string, and leaves the memory as it was. -/
theorem lookup_spec {lim : Limits} {P : Program} (hP : P[Proc.lookup]? = some lookupBody)
    (hs : Std lim) : LookupSpec lim P := by
  rintro tr root key _ T kl μ hT hkey rfl hd hwalk htr hkeyB
  refine fun d _ => ⟨lookupBody, hP, ?_⟩
  light_facts hs
  unfold tLookup
  -- level := 0
  light_set (0 : ℕ)
  -- while level < len
  refine Ends.next _ (Ends.whileBlock (Inv tr root key T kl μ) kl.length ?start ?round ?done
    (hT := le_rfl))
  case start => exact ⟨root, rfl, hwalk, rfl⟩
  case round =>
    rintro i _ hi ⟨p, rfl, hok, hwk⟩
    obtain ⟨hpT, hpos, hok', hstep⟩ := walk_step hi hok
    have hsym : kl[i] < 11 := hd _ (List.getElem_mem hi)
    have hcell : μ (key + i) = (kl[i] : ℕ) := hkey.getElem hi
    have hnext : μ (tr + (p + kl[i])) = T.getD (p + kl[i]) 0 := hT.getD (by omega) 0
    have haddr : ((tr : ℤ) + p + (kl[i] : ℕ)).toNat = tr + (p + kl[i]) := by omega
    -- vertex := mem[area + vertex + mem[key + level]]; level := level + 1
    refine ⟨by light_side, by light_side, by light_side [hcell],
      (T.getD (p + kl[i]) 0).toNat, ?_, hok', hwk.trans hstep⟩
    rw [Int.toNat_of_nonneg hpos.le]
    simp [update_frame_setLocal, hcell, haddr, hnext]
  case done =>
    rintro _ ⟨p, rfl, hok, hwk⟩
    rw [List.drop_of_length_le le_rfl] at hok hwk
    have hin := hok.2
    have hread : μ (tr + p) = T.getD p 0 := hT.getD (by omega) 0
    refine ⟨by light_side, by light_side, ?_⟩
    -- return mem[area + vertex]
    light_set (T.getD p 0) using hread
    refine ⟨?_, rfl⟩
    rw [trieLookup, hwk]
    rfl

end Light.Sec4

end
end

section

/-!
# The least string with a given number of nines

nineFirst(a, n, lo) writes n - lo zeros and then lo nines into the cells from a: the first string of
the enumeration `Spec.nineStrs n lo hi`.  The two loops that write zeros and then nines up to the
end of the string are also the end of nineNext, so they are a statement of their own, `fillTail`.

Each of the two loops writes one digit again and again while a test holds (`fillRun`,
`Ends.fillRun`).  Together they write the least string from the current position on
(`fillTail_spec`), and `nineFirst_spec` is the case of the position 0.
-/

@[expose] public section

namespace Light.Sec4

open ThreeSumApsp ThreeSumApsp.Spec

variable {lim : Limits} {P : Program} {d : ℕ}

namespace Nine

/-- The local variables that nineFirst and nineNext share: the address of the string, its length,
the least number of nines, the current position, and the number of nines that are still to be
written.  Local 0 also takes the result. -/
abbrev Str : ℕ := 0
@[inherit_doc Str] abbrev Result : ℕ := 0
@[inherit_doc Str] abbrev Len : ℕ := 1
@[inherit_doc Str] abbrev MinNines : ℕ := 2
@[inherit_doc Str] abbrev Pos : ℕ := 4
@[inherit_doc Str] abbrev Need : ℕ := 10

end Nine

open Nine

/-! ## One digit again and again -/

/-- While the test holds: mem[str + pos] := c; pos := pos + 1. -/
def fillRun (test : Cond) (c : ℕ) : Stmt :=
  .while test (
    .store (v Str +' v Pos) (k c) ;;
    .set Pos (v Pos +' k 1))

/-- The cells that have been written hold the digit. -/
private theorem segN_wrote_const (μ : ℕ → ℤ) (dst c n : ℕ) :
    SegN (wrote μ dst (fun _ => (c : ℤ)) n) dst (List.replicate n c) := fun i hi => by
  rw [wrote_done (by simpa using hi)]
  simp

/-- **The rule for fillRun.**  The test is safe and holds in the first cnt rounds and no longer; it
may depend on the position, not on the memory.  Then the digit c is written into cnt cells.  (A
constant up to 100 fits in a word.) -/
theorem Ends.fillRun (hs : Std lim) {test : Cond} {c a i₀ cnt T : ℕ} {loc μ : ℕ → ℤ}
    {Q : State → Prop} (hc : c ≤ 100) (ha : a + (i₀ + cnt) < lim.space) (hstr : loc Str = a)
    (hpos : loc Pos = i₀)
    (htest : ∀ j ≤ cnt, ∀ μ', test.Safe lim ⟨Function.update loc Pos ((i₀ + j : ℕ) : ℤ), μ'⟩ ∧
      (test.Holds ⟨Function.update loc Pos ((i₀ + j : ℕ) : ℤ), μ'⟩ ↔ j < cnt))
    (done : Q ⟨Function.update loc Pos ((i₀ + cnt : ℕ) : ℤ),
      wrote μ (a + i₀) (fun _ => (c : ℤ)) cnt⟩)
    (hT : cnt * (test.cost + 1 + 9) + (test.cost + 1) ≤ T := by light_time) :
    Ends lim P d (fillRun test c) ⟨loc, μ⟩ T Q := by
  light_facts hs
  refine Ends.whileBlock (fun j σ => σ = ⟨Function.update loc Pos ((i₀ + j : ℕ) : ℤ),
    wrote μ (a + i₀) (fun _ => (c : ℤ)) j⟩) cnt ?start ?round ?done hT
  case start => rw [wrote_zero, Nat.add_zero, ← hpos, Function.update_eq_self]
  case round =>
    rintro j _ hj rfl
    have haddr : ((a : ℤ) + ((i₀ : ℤ) + j)).toNat = a + i₀ + j := by omega
    refine ⟨(htest j hj.le _).1, (htest j hj.le _).2.mpr hj,
      by light_side [hstr], ?_⟩
    rw [← wrote_succ]
    simp [hstr, haddr, add_assoc]
  case done =>
    rintro _ rfl
    exact ⟨(htest cnt le_rfl _).1, fun h => absurd ((htest cnt le_rfl _).2.mp h) (lt_irrefl _),
      done⟩

/-! ## Zeros and then nines up to the end of the string -/

/-- Writes zeros from the current position on as long as more than need cells remain, and nines into
the remaining cells. -/
def fillTail : Stmt :=
  fillRun (v Pos +' v Need <' v Len) 0 ;;
  fillRun (v Pos <' v Len) 9

/-- fillTail writes the least string with need nines into the cells from the position i₀ on. -/
theorem fillTail_spec (hs : Std lim) {μ : ℕ → ℤ} {a n i₀ need : ℕ} (ha : a + n < lim.space)
    (hfit : i₀ + need ≤ n) (loc : ℕ → ℤ) (hstr : loc Str = a) (hlen : loc Len = n)
    (hpos : loc Pos = i₀) (hneed : loc Need = need) :
    Ends lim P d fillTail ⟨loc, μ⟩ (15 * (n - i₀) + 10) fun σ' =>
      σ'.loc = Function.update loc Pos n ∧ SegN σ'.mem (a + i₀) (nineFirst (n - i₀) need) ∧
        SameOutside μ σ'.mem (a + i₀) (n - i₀) := by
  have hw := hs.space_le
  have hmid : i₀ + (n - i₀ - need) = n - need := by omega
  -- zeros while pos + need < len
  refine Ends.next _ (Ends.fillRun hs (a := a) (i₀ := i₀) (cnt := n - i₀ - need) (by norm_num)
    (by omega) hstr hpos
    (fun j hj μ' => by light_side [hlen, hneed]) ?_ (hT := le_rfl)) (by simp; omega)
  -- nines while pos < len
  refine Ends.fillRun hs (a := a) (i₀ := n - need) (cnt := need) (by norm_num) (by omega)
    (by simpa using hstr) (by simp [hmid]) (fun j hj μ' => by simp [hlen]; omega) ?_
    (by simp; omega)
  -- the zeros are kept by the second loop, and both loops stay within the n - i₀ cells
  have hzeros := segN_wrote_const μ (a + i₀) 0 (n - i₀ - need)
  have hsame₀ : SameOutside μ (wrote μ (a + i₀) (fun _ => ((0 : ℕ) : ℤ)) (n - i₀ - need)) (a + i₀)
      (n - i₀ - need) := sameOutside_wrote le_rfl
  generalize wrote μ (a + i₀) (fun _ => ((0 : ℕ) : ℤ)) (n - i₀ - need) = μ₀ at hzeros hsame₀ ⊢
  have hsame₉ : SameOutside μ₀ (wrote μ₀ (a + (n - need)) (fun _ => ((9 : ℕ) : ℤ)) need)
      (a + (n - need)) need := sameOutside_wrote le_rfl
  refine ⟨by simp [Nat.sub_add_cancel (show need ≤ n by omega)], ?_,
    (hsame₀.mono le_rfl (by omega)).trans (hsame₉.mono (by omega) (by omega))⟩
  have hdst : a + i₀ + (List.map (fun x : ℕ => (x : ℤ)) (List.replicate (n - i₀ - need) 0)).length
      = a + (n - need) := by simp; omega
  rw [nineFirst, SegN, List.map_append, seg_append, hdst]
  exact ⟨hzeros.keep, segN_wrote_const _ _ 9 _⟩

/-! ## The least string -/

/-- nineFirst(str, len, minNines): the least string from the position 0 on. -/
def nineFirstBody : Stmt :=
  .set Pos (k 0) ;;
  .set Need (v MinNines) ;;
  fillTail

/-- **nineFirst** writes the least string of n digits with lo nines. -/
theorem nineFirst_spec (hP : P[Proc.nineFirst]? = some nineFirstBody) (hs : Std lim) :
    NineFirstSpec lim P := by
  intro a n lo μ hlo ha
  refine fun d _ => ⟨nineFirstBody, hP, ?_⟩
  have hword := hs.const_le
  unfold tNineFirst
  -- pos := 0; need := minNines
  light_set (0 : ℕ)
  light_set lo
  -- fillTail
  refine (fillTail_spec hs (i₀ := 0) (need := lo) ha (by omega) _ rfl rfl rfl rfl).mono
    (by simp; omega) ?_
  rintro σ' ⟨-, hseg, hsame⟩
  exact ⟨hseg, hsame⟩

end Light.Sec4

end
end

section

/-!
# What outDigits writes is the output string of the position

Nothing here is about programs.  The digits of the output string of a position are those that
outDigits writes (`digitsO_outStrOfPos`): both lists are the `L` digits of the code of the string
(`digitList_ofDigitList`, `digitList_outCodeOfPos`).
-/

public section

open ThreeSumApsp

namespace Light.Sec4

open ThreeSumApsp.Spec

/-! ## The digits of the output string of a position -/

/-- The digits of the output string of the position (I, J), for the computable layout. -/
theorem digitsO_outStrOfPos {L m : ℕ} (hmL : m ≤ L) (I J : ℕ) :
    digitsO (outStrOfPos (stdLayout hmL) I J) = outDigitsOfPos L m I J := by
  have hdigits := digitList_ofDigitList _ (digitsO_lt (outStrOfPos (stdLayout hmL) I J))
  rw [length_digitsO, ofDigitList_digitsO, codeO_outStrOfPos, digitList_outCodeOfPos] at hdigits
  exact hdigits.symm

end Light.Sec4

end
end

section

/-!
# Logarithms up to a constant factor

Bounds on logarithms in the calculus `Dominated`, for every argument of a domain and not only for
large ones.

* Absorbing logarithms, for `x ≥ 1`: `(log x + 1) ^ e` is `O(x ^ η)` for `η > 0`
  (`dominated_log_add_one_pow_rpow`), hence `x ^ a * (log x) ^ e = O(x ^ b)` for `a < b`
  (`dominated_rpow_mul_log_pow_rpow`).
* From 2 on: `log x + 1 = O(log x)` (`dominated_log_add_one_log`) and `⌈log_b n⌉ + 1 = O(log n)`
  (`dominated_clog_add_one_log`).

For a natural number or a field of a parameter record in place of `x`, use `Dominated.comp`.
-/

public section

namespace ThreeSumApsp

open Real

/-! ### Absorbing logarithms, for all `x ≥ 1` -/

/-- `log x + 1 = O(x ^ η)` on `x ≥ 1`, for `η > 0`. -/
theorem dominated_log_add_one_rpow {η : ℝ} (hη : 0 < η) :
    Dominated (fun x : ℝ => 1 ≤ x) (fun x => log x + 1) fun x => x ^ η := by
  refine .of_le_const_mul (C := 1 / η + 1) (by positivity) fun x hx => ?_
  have hlog : log x ≤ x ^ η / η := log_le_rpow_div (zero_le_one.trans hx) hη
  have hone : 1 ≤ x ^ η := one_le_rpow hx hη.le
  rw [add_mul, one_mul, one_div_mul_eq_div]
  exact add_le_add hlog hone

/-- `(log x + 1) ^ e = O(x ^ η)` on `x ≥ 1`, for `η > 0`. -/
theorem dominated_log_add_one_pow_rpow {η : ℝ} (hη : 0 < η) (e : ℕ) :
    Dominated (fun x : ℝ => 1 ≤ x) (fun x => (log x + 1) ^ e) fun x => x ^ η := by
  have hstep := (dominated_log_add_one_rpow (div_pos hη (Nat.cast_add_one_pos e))).pow
    (fun x hx => add_nonneg (log_nonneg hx) zero_le_one) e
  refine hstep.mono_right fun x hx => ?_
  rw [← rpow_natCast, ← rpow_mul (zero_le_one.trans hx)]
  refine rpow_le_rpow_of_exponent_le hx ?_
  rw [div_mul_eq_mul_div, div_le_iff₀ (Nat.cast_add_one_pos e)]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hη.le

/-- Logarithms are absorbed: `x ^ a * (log x + 1) ^ e = O(x ^ b)` on `x ≥ 1`, for `a < b`. -/
theorem dominated_rpow_mul_log_add_one_pow_rpow {a b : ℝ} (hab : a < b) (e : ℕ) :
    Dominated (fun x : ℝ => 1 ≤ x) (fun x => x ^ a * (log x + 1) ^ e) fun x => x ^ b :=
  ((dominated_log_add_one_pow_rpow (sub_pos.2 hab) e).mul_left
    fun x hx => rpow_nonneg (zero_le_one.trans hx) a).congr (fun _ _ => rfl) fun x hx => by
      rw [← rpow_add (zero_lt_one.trans_le hx), add_sub_cancel]

/-- Logarithms are absorbed: `x ^ a * (log x) ^ e = O(x ^ b)` on `x ≥ 1`, for `a < b`. -/
theorem dominated_rpow_mul_log_pow_rpow {a b : ℝ} (hab : a < b) (e : ℕ) :
    Dominated (fun x : ℝ => 1 ≤ x) (fun x => x ^ a * log x ^ e) fun x => x ^ b :=
  (dominated_rpow_mul_log_add_one_pow_rpow hab e).mono_left fun _ hx =>
    mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (log_nonneg hx) (le_add_of_nonneg_right zero_le_one) e)
      (rpow_nonneg (zero_le_one.trans hx) a)

/-! ### `log x + 1` and `⌈log_b n⌉ + 1` are `O(log)`, from `2` on -/

/-- `log x + 1 = O(log x)` on `x ≥ 2`. -/
theorem dominated_log_add_one_log :
    Dominated (fun x : ℝ => 2 ≤ x) (fun x => log x + 1) fun x => log x :=
  .of_le_const_mul (C := 3) (by norm_num) fun _ hx => by
    linarith [one_half_le_log_of_two_le hx]

/-- `⌈log_b n⌉ + 1 = O(log n)` on `n ≥ 2`, for every natural number `b`. -/
theorem dominated_clog_add_one_log (b : ℕ) :
    Dominated (fun n : ℕ => 2 ≤ n) (fun n => (Nat.clog b n : ℝ) + 1) fun n => log n := by
  have hlogb : 0 ≤ log b := log_natCast_nonneg b
  refine .of_le_const_mul (C := 1 / log b + 4) (by positivity) fun n hn => ?_
  have hhalf : 1 / 2 ≤ log n := one_half_le_log_of_two_le (by exact_mod_cast hn)
  have hclog := natCast_clog_lt_logb_add_one b n
  rw [add_mul, one_div_mul_eq_div]
  -- `⌈log_b n⌉ + 1 < log n / log b + 2` and `2 ≤ 4 log n`
  rw [logb] at hclog
  linarith [hclog, hhalf]

end ThreeSumApsp

end
end

module

public import Submission.M10
public import Submission.M119
public import Submission.M127
public import Submission.M128
public import Submission.M129
public import Submission.M131
public import Submission.M133
public import Submission.M134
public import Submission.M135
public import Submission.M139
public meta import Submission.M3
public import Submission.M50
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
# W16(d) nested kind RAM: the pair weight `WN` as an expression (`ModSr2LayNestedKindRamPeWn`)

Prefix `sr2lnkrewn`.

The six weight factors `PN(x_i)`, `PD(x_i)` (`i = 1, 2, 3`) are powers of two in *every* case:
`PN N x = 2 ^ ⌈x (n+1)⌉₊` and `PD N x = 2 ^ ⌊-x n⌋₊` (`n = log2 N`; for the other sign the
exponent is `0`), see `sr2lnkrewn_PN`/`sr2lnkrewn_PD`. The exponents sit in parameter cells
`P + o` (extra forms `ssX`, with `ceil, p = q = 1` resp. `floor, p = 1, q = 0`); the expression
reads them and applies `pow2`.

* `sr2lnkrewnE lP o lQ lC lr lm`: with `2^q`, `2^pc`, `r`, `m` at levels `lQ, lC, lr, lm`.
* **`Sr2lnkrexG.wn`**: its value is
  `2^eN1·Q·2^eD2·2^eD3 + 2^eN2·Q·r·C·2^eD1·2^eD3 + 2^eN3·m·C·2^eD1·2^eD2`;
  `sr2lnkrewn_WN` identifies it with `sr2lnkrctWN` (`Q = 2^q`, `C = 2^pc`).
-/

namespace APSPResearch.Modular.SharedRows

open Finset Sr2lnkrexE

/-! ## 1. The factors are powers of two -/

theorem sr2lnkrewn_PN (N : ℕ) (x : ℚ) :
    sr2lnkrctPN N x = 2 ^ ⌈x * ((Nat.log2 N : ℚ) + 1)⌉₊ := by
  unfold sr2lnkrctPN
  split_ifs with h
  · rfl
  · have : x * ((Nat.log2 N : ℚ) + 1) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith [not_le.1 h]) (by positivity)
    rw [Nat.ceil_eq_zero.2 this, pow_zero]

theorem sr2lnkrewn_PD (N : ℕ) (x : ℚ) :
    sr2lnkrctPD N x = 2 ^ ⌊-x * Nat.log2 N⌋₊ := by
  unfold sr2lnkrctPD
  split_ifs with h
  · have : -x * (Nat.log2 N : ℚ) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
    rw [Nat.floor_eq_zero.2 (by linarith), pow_zero]
  · rfl

/-- **`WN` from its exponents.** -/
theorem sr2lnkrewn_WN (S : Sr2NodeSpec) (L : Sr2LaySpec) (N : ℕ) (es : List ℕ)
    {p q pc r m eN1 eN2 eN3 eD1 eD2 eD3 : ℕ}
    (h1 : ⌈sr2lnkrctX1 S L N es p * ((Nat.log2 N : ℚ) + 1)⌉₊ = eN1)
    (h2 : ⌈sr2lnkrctX2 S L N es p * ((Nat.log2 N : ℚ) + 1)⌉₊ = eN2)
    (h3 : ⌈sr2lnkrctX3 S L N es p * ((Nat.log2 N : ℚ) + 1)⌉₊ = eN3)
    (d1 : ⌊-sr2lnkrctX1 S L N es p * Nat.log2 N⌋₊ = eD1)
    (d2 : ⌊-sr2lnkrctX2 S L N es p * Nat.log2 N⌋₊ = eD2)
    (d3 : ⌊-sr2lnkrctX3 S L N es p * Nat.log2 N⌋₊ = eD3) :
    sr2lnkrctWN S L N es p q pc r m =
      2 ^ eN1 * 2 ^ q * 2 ^ eD2 * 2 ^ eD3 + 2 ^ eN2 * 2 ^ q * r * 2 ^ pc * 2 ^ eD1 * 2 ^ eD3 +
        2 ^ eN3 * m * 2 ^ pc * 2 ^ eD1 * 2 ^ eD2 := by
  unfold sr2lnkrctWN
  simp only [sr2lnkrewn_PN, sr2lnkrewn_PD, h1, h2, h3, d1, d2, d3]

/-! ## 2. The expression -/

/-- A power-of-two factor read from parameter cell `P + o`. -/
def sr2lnkrewnF (lP o : ℕ) : Sr2lnkrexE := pow2 (ld (add (v lP) (c o)))

/-- The six cell offsets of a weight (`N1 N2 N3 D1 D2 D3`). -/
structure Sr2lnkrewnO where
  n1 : ℕ
  n2 : ℕ
  n3 : ℕ
  d1 : ℕ
  d2 : ℕ
  d3 : ℕ

/-- **The weight expression.** -/
def sr2lnkrewnE (lP : ℕ) (o : Sr2lnkrewnO) (lQ lC lr lm : ℕ) : Sr2lnkrexE :=
  add (add
    (mul (mul (mul (sr2lnkrewnF lP o.n1) (v lQ)) (sr2lnkrewnF lP o.d2)) (sr2lnkrewnF lP o.d3))
    (mul (mul (mul (mul (mul (sr2lnkrewnF lP o.n2) (v lQ)) (v lr)) (v lC))
      (sr2lnkrewnF lP o.d1)) (sr2lnkrewnF lP o.d3)))
    (mul (mul (mul (mul (sr2lnkrewnF lP o.n3) (v lm)) (v lC)) (sr2lnkrewnF lP o.d1))
      (sr2lnkrewnF lP o.d2))

/-- The time of a weight (exponents at most `E`). -/
def sr2lnkrewnT (E : ℕ) : ℕ := 1500 + 270 * E

/-- The word bound of a weight. -/
def sr2lnkrewnB (eN1 eN2 eN3 eD1 eD2 eD3 Q C r m : ℕ) : ℕ :=
  2 ^ eN1 * Q * 2 ^ eD2 * 2 ^ eD3 + 2 ^ eN2 * Q * (r + 1) * C * 2 ^ eD1 * 2 ^ eD3 +
    2 ^ eN3 * (m + 1) * C * 2 ^ eD1 * 2 ^ eD2

namespace Sr2lnkrexG

variable {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ} {env : List ℕ}

/-- A power-of-two factor. -/
theorem wf {lP P o e : ℕ} (hlP : lP < env.length) (vP : env.getD lP 0 = P)
    (hS : P + o < S) (hB : PB + D ≤ P) (hν : ν (P + o) = e)
    (hW : ((2 ^ e + e + 1 + P + o : ℕ) : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν (sr2lnkrewnF lP o) env (2 ^ e) (110 + 30 * e) := by
  have hWn : ∀ a : ℕ, a ≤ 2 ^ e + e + 1 + P + o → (a : ℤ) ≤ W := fun a ha =>
    le_trans (by exact_mod_cast ha) hW
  have hp := Nat.one_le_two_pow (n := e)
  have hlt := Nat.lt_two_pow_self (n := e)
  have gP : Sr2lnkrexG W S PB D ν (.v lP) env P 15 := vat hlP vP (hWn _ (by omega))
  have go : Sr2lnkrexG W S PB D ν (.c o) env o 10 := c (hWn _ (by omega))
  have ga := add gP go (hWn _ (by omega))
  have gl := ldv ga hS (Or.inr (by omega)) hν (hWn _ (by omega))
  exact (pow2 gl (hWn _ (by omega))).mono (by omega)

set_option maxHeartbeats 1000000 in
/-- **The weight rule.** -/
theorem wn {lP P lQ lC lr lm Q C r m eN1 eN2 eN3 eD1 eD2 eD3 E : ℕ} (o : Sr2lnkrewnO)
    (hlP : lP < env.length) (vP : env.getD lP 0 = P) (hB : PB + D ≤ P)
    (hS : P + o.n1 < S ∧ P + o.n2 < S ∧ P + o.n3 < S ∧ P + o.d1 < S ∧ P + o.d2 < S ∧
      P + o.d3 < S)
    (c1 : ν (P + o.n1) = eN1) (c2 : ν (P + o.n2) = eN2) (c3 : ν (P + o.n3) = eN3)
    (c4 : ν (P + o.d1) = eD1) (c5 : ν (P + o.d2) = eD2) (c6 : ν (P + o.d3) = eD3)
    (hE : eN1 ≤ E ∧ eN2 ≤ E ∧ eN3 ≤ E ∧ eD1 ≤ E ∧ eD2 ≤ E ∧ eD3 ≤ E)
    (lQ' : lQ < env.length) (lC' : lC < env.length) (lr' : lr < env.length)
    (lm' : lm < env.length) (vQ : env.getD lQ 0 = Q) (vC : env.getD lC 0 = C)
    (vr : env.getD lr 0 = r) (vm : env.getD lm 0 = m) (hQ : 1 ≤ Q) (hC : 1 ≤ C)
    (hW : ((2 * sr2lnkrewnB eN1 eN2 eN3 eD1 eD2 eD3 Q C r m + 1 + P + o.n1 + o.n2 + o.n3 +
      o.d1 + o.d2 + o.d3 : ℕ) : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν (sr2lnkrewnE lP o lQ lC lr lm) env
      (2 ^ eN1 * Q * 2 ^ eD2 * 2 ^ eD3 + 2 ^ eN2 * Q * r * C * 2 ^ eD1 * 2 ^ eD3 +
        2 ^ eN3 * m * C * 2 ^ eD1 * 2 ^ eD2) (sr2lnkrewnT E) := by
  set B := sr2lnkrewnB eN1 eN2 eN3 eD1 eD2 eD3 Q C r m with hBd
  have hWn : ∀ a : ℕ, a ≤ 2 * B + 1 + P + o.n1 + o.n2 + o.n3 + o.d1 + o.d2 + o.d3 →
      (a : ℤ) ≤ W := fun a ha => le_trans (by exact_mod_cast ha) hW
  obtain ⟨s1, s2, s3, s4, s5, s6⟩ := hS
  obtain ⟨E1, E2, E3, E4, E5, E6⟩ := hE
  have p1 := Nat.one_le_two_pow (n := eN1)
  have p2 := Nat.one_le_two_pow (n := eN2)
  have p3 := Nat.one_le_two_pow (n := eN3)
  have p4 := Nat.one_le_two_pow (n := eD1)
  have p5 := Nat.one_le_two_pow (n := eD2)
  have p6 := Nat.one_le_two_pow (n := eD3)
  -- the three terms and their partial products are below `B`
  set T1 := 2 ^ eN1 * Q * 2 ^ eD2 * 2 ^ eD3 with hT1
  set T2 := 2 ^ eN2 * Q * (r + 1) * C * 2 ^ eD1 * 2 ^ eD3 with hT2
  set T3 := 2 ^ eN3 * (m + 1) * C * 2 ^ eD1 * 2 ^ eD2 with hT3
  have hTB : T1 + T2 + T3 = B := rfl
  have le1 : ∀ {a b : ℕ}, 1 ≤ b → a ≤ a * b := fun hb => Nat.le_mul_of_pos_right _ hb
  have a1 : 2 ^ eN1 * Q ≤ 2 ^ eN1 * Q * 2 ^ eD2 := le1 p5
  have a2 : 2 ^ eN1 * Q * 2 ^ eD2 ≤ T1 := le1 p6
  have a0 : 2 ^ eN1 ≤ 2 ^ eN1 * Q := le1 hQ
  have b0 : 2 ^ eN2 ≤ 2 ^ eN2 * Q := le1 hQ
  have b1 : 2 ^ eN2 * Q * r ≤ 2 ^ eN2 * Q * (r + 1) := Nat.mul_le_mul_left _ (by omega)
  have b1' : 2 ^ eN2 * Q ≤ 2 ^ eN2 * Q * (r + 1) := le1 (by omega)
  have b2 : 2 ^ eN2 * Q * r * C ≤ 2 ^ eN2 * Q * (r + 1) * C := Nat.mul_le_mul_right _ b1
  have b2' : 2 ^ eN2 * Q * (r + 1) ≤ 2 ^ eN2 * Q * (r + 1) * C := le1 hC
  have b3 : 2 ^ eN2 * Q * r * C * 2 ^ eD1 ≤ 2 ^ eN2 * Q * (r + 1) * C * 2 ^ eD1 :=
    Nat.mul_le_mul_right _ b2
  have b3' : 2 ^ eN2 * Q * (r + 1) * C ≤ 2 ^ eN2 * Q * (r + 1) * C * 2 ^ eD1 := le1 p4
  have b4 : 2 ^ eN2 * Q * r * C * 2 ^ eD1 * 2 ^ eD3 ≤ T2 := Nat.mul_le_mul_right _ b3
  have b4' : 2 ^ eN2 * Q * (r + 1) * C * 2 ^ eD1 ≤ T2 := le1 p6
  have c0 : 2 ^ eN3 * m ≤ 2 ^ eN3 * (m + 1) := Nat.mul_le_mul_left _ (by omega)
  have c0' : 2 ^ eN3 ≤ 2 ^ eN3 * (m + 1) := le1 (by omega)
  have cc1 : 2 ^ eN3 * m * C ≤ 2 ^ eN3 * (m + 1) * C := Nat.mul_le_mul_right _ c0
  have cc1' : 2 ^ eN3 * (m + 1) ≤ 2 ^ eN3 * (m + 1) * C := le1 hC
  have cc2 : 2 ^ eN3 * m * C * 2 ^ eD1 ≤ 2 ^ eN3 * (m + 1) * C * 2 ^ eD1 :=
    Nat.mul_le_mul_right _ cc1
  have cc2' : 2 ^ eN3 * (m + 1) * C ≤ 2 ^ eN3 * (m + 1) * C * 2 ^ eD1 := le1 p4
  have cc3 : 2 ^ eN3 * m * C * 2 ^ eD1 * 2 ^ eD2 ≤ T3 := Nat.mul_le_mul_right _ cc2
  have cc3' : 2 ^ eN3 * (m + 1) * C * 2 ^ eD1 ≤ T3 := le1 p5
  -- the single factors
  have f4 : 2 ^ eD1 ≤ T2 := le_trans (Nat.le_mul_of_pos_left _ (by
    have := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos p2 hQ) (show 0 < r + 1 by omega)) hC
    omega)) b4'
  have f5 : 2 ^ eD2 ≤ T1 := le_trans (Nat.le_mul_of_pos_left _ (by
    have := Nat.mul_pos p1 hQ; omega)) a2
  have f6 : 2 ^ eD3 ≤ T1 := Nat.le_mul_of_pos_left _ (by
    have := Nat.mul_pos (Nat.mul_pos p1 hQ) p5; omega)
  have hQT : Q ≤ T1 := le_trans (Nat.le_mul_of_pos_left _ p1) (a1.trans a2)
  have hCT : C ≤ T2 := le_trans (Nat.le_mul_of_pos_left _ (by
    have := Nat.mul_pos (Nat.mul_pos p2 hQ) (show 0 < r + 1 by omega); omega)) (b3'.trans b4')
  have hrT : r ≤ T2 := le_trans (Nat.le_succ r) (le_trans (Nat.le_mul_of_pos_left _ (by
    have := Nat.mul_pos p2 hQ; omega)) (b2'.trans (b3'.trans b4')))
  have hmT : m ≤ T3 := le_trans (Nat.le_succ m) (le_trans (Nat.le_mul_of_pos_left _ p3)
    (cc1'.trans (cc2'.trans cc3')))
  have hF : ∀ {oo e : ℕ}, P + oo < S → ν (P + oo) = e → 2 ^ e ≤ B → oo ≤ o.n1 + o.n2 + o.n3 +
      o.d1 + o.d2 + o.d3 → Sr2lnkrexG W S PB D ν (sr2lnkrewnF lP oo) env (2 ^ e) (110 + 30 * e) :=
    fun hs hc hb ho => wf hlP vP hs hB hc (hWn _ (by
      have := Nat.lt_two_pow_self (n := ‹ℕ›); omega))
  have gN1 := hF s1 c1 (by omega) (by omega)
  have gN2 := hF s2 c2 (by omega) (by omega)
  have gN3 := hF s3 c3 (by omega) (by omega)
  have gD1 := hF s4 c4 (by omega) (by omega)
  have gD2 := hF s5 c5 (by omega) (by omega)
  have gD3 := hF s6 c6 (by omega) (by omega)
  have gQ : Sr2lnkrexG W S PB D ν (.v lQ) env Q 15 := vat lQ' vQ (hWn _ (by omega))
  have gC : Sr2lnkrexG W S PB D ν (.v lC) env C 15 := vat lC' vC (hWn _ (by omega))
  have gr : Sr2lnkrexG W S PB D ν (.v lr) env r 15 := vat lr' vr (hWn _ (by omega))
  have gm : Sr2lnkrexG W S PB D ν (.v lm) env m 15 := vat lm' vm (hWn _ (by omega))
  have t1 := mul (mul (mul gN1 gQ (hWn _ (by omega))) gD2 (hWn _ (by omega))) gD3
    (hWn _ (by omega))
  have t2 := mul (mul (mul (mul (mul gN2 gQ (hWn _ (by omega))) gr (hWn _ (by omega))) gC
    (hWn _ (by omega))) gD1 (hWn _ (by omega))) gD3 (hWn _ (by omega))
  have t3 := mul (mul (mul (mul gN3 gm (hWn _ (by omega))) gC (hWn _ (by omega))) gD1
    (hWn _ (by omega))) gD2 (hWn _ (by omega))
  have h12 := add t1 t2 (hWn _ (by omega))
  have h123 := add h12 t3 (hWn _ (by omega))
  refine h123.mono ?_
  unfold sr2lnkrewnT
  omega

end Sr2lnkrexG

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
# W16(d) nested kind RAM: the weight exponents as extra param forms (`ModSr2LayNestedKindRamPeWx`)

Prefix `sr2lnkrewx`.

The child-rate exponents `x₁, x₂, x₃` of population `p` (Ct) are λ-linear on `S.dom`
(`sr2lnkrewx_X`): with `S.st = L.st` and `srExchRate N 0 = 0`, the child of `[] p false` has
`A' = A + r`, `B' = B − y − D`, `R' = R − t` (all mixtures).

* `sr2lnkrewxS L p i` (`i < 6`): for `i < 3` the ceiling form `⌈x_{i+1} (n + 1)⌉₊`
  (`p = q = 1`), for `i ≥ 3` the floor form `⌊−x_{i−2} n⌋₊` (`p = 1, q = 0`, negated
  coefficients). Offset `X + 6p + i`.
* `sr2lnkrewxSs L`: all of them, `nX = 6 · np` (`sr2lnkrewx_ok : Sr2lnkrbXOk`).
* **`sr2lnkrewx_cell`**: on `S.dom`, cell `X + 6p + i` of the param block is
  `sr2lnkrewxE S L N es p i`, the six exponents of `sr2lnkrewn_WN`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

/-- The λ-coefficient of exponent `k` (`0, 1, 2` for `x₁, x₂, x₃`) at block `j`. -/
def sr2lnkrewxC (L : Sr2LaySpec) (p k : ℕ) (j : Fin L.nb) : ℚ :=
  if k = 0 then
    (L.blk j).s.A + (L.pop j p).r + ((L.blk j).s.B - (L.pop j p).y - (L.pop j p).D) +
      ((L.blk j).s.R - (L.pop j p).t)
  else if k = 1 then
    (L.blk j).s.A + (L.pop j p).r + ((L.blk j).s.B - (L.pop j p).y - (L.pop j p).D)
  else (L.blk j).s.A + (L.pop j p).r

/-- The extra form `i < 6` of population `p`. -/
def sr2lnkrewxS (L : Sr2LaySpec) (p i : ℕ) : Sr2lvkdrLS :=
  if i < 3 then ⟨List.ofFn (sr2lnkrewxC L p i), 1, 1, true, sr2lnkrmX L.nb + (6 * p + i)⟩
  else ⟨List.ofFn (fun j => -sr2lnkrewxC L p (i - 3) j), 1, 0, false,
    sr2lnkrmX L.nb + (6 * p + i)⟩

/-- All weight forms. -/
def sr2lnkrewxSs (L : Sr2LaySpec) : List Sr2lvkdrLS :=
  (List.range (6 * L.np)).map fun k => sr2lnkrewxS L (k / 6) (k % 6)

theorem sr2lnkrewx_o (L : Sr2LaySpec) (k : ℕ) :
    (sr2lnkrewxS L (k / 6) (k % 6)).o = sr2lnkrmX L.nb + k := by
  unfold sr2lnkrewxS
  have := Nat.div_add_mod k 6
  split_ifs <;> simp only <;> omega

theorem sr2lnkrewx_ok (L : Sr2LaySpec) : Sr2lnkrbXOk L.nb (6 * L.np) (sr2lnkrewxSs L) := by
  have hmem : ∀ s ∈ sr2lnkrewxSs L, ∃ k < 6 * L.np, s = sr2lnkrewxS L (k / 6) (k % 6) := by
    intro s hs
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hs
    exact ⟨k, List.mem_range.1 hk, rfl⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold sr2lnkrewxSs
    rw [List.map_map]
    have : ((fun s : Sr2lvkdrLS => s.o) ∘ fun k => sr2lnkrewxS L (k / 6) (k % 6)) =
        fun k => sr2lnkrmX L.nb + k := funext fun k => sr2lnkrewx_o L k
    rw [this]
    exact (List.nodup_range).map (fun a b h => by simpa using h)
  · intro s hs
    obtain ⟨k, -, rfl⟩ := hmem s hs
    rw [sr2lnkrewx_o]; omega
  · intro s hs
    obtain ⟨k, hk, rfl⟩ := hmem s hs
    rw [sr2lnkrewx_o]; omega
  · intro s hs
    obtain ⟨k, -, rfl⟩ := hmem s hs
    unfold sr2lnkrewxS; split_ifs <;> simp
  · intro s hs
    obtain ⟨k, -, rfl⟩ := hmem s hs
    unfold sr2lnkrewxS; split_ifs <;> norm_num
  · intro s hs
    obtain ⟨k, -, rfl⟩ := hmem s hs
    unfold sr2lnkrewxS; split_ifs <;> norm_num

/-! ## 1. The exponents are λ-linear -/

theorem sr2lnkrewx_mix (L : Sr2LaySpec) (xs : List ℚ) (f g : Fin L.nb → ℚ) :
    L.mix xs f + L.mix xs g = L.mix xs (fun j => f j + g j) := by
  unfold Sr2LaySpec.mix; rw [← sum_add_distrib]; exact sum_congr rfl fun j _ => by ring

theorem sr2lnkrewx_mixs (L : Sr2LaySpec) (xs : List ℚ) (f g : Fin L.nb → ℚ) :
    L.mix xs f - L.mix xs g = L.mix xs (fun j => f j - g j) := by
  unfold Sr2LaySpec.mix; rw [← sum_sub_distrib]; exact sum_congr rfl fun j _ => by ring

/-- The child of `[] p false` on `S.dom`. -/
theorem sr2lnkrewx_child {S : Sr2NodeSpec} {L : Sr2LaySpec} (hL : Sr2LaySpecOK S L) {N : ℕ}
    {es : List ℕ} (hdom : S.dom (es.map (srExchRate N))) (p : ℕ) :
    (sr2stChild S L N es [] p false).A =
        L.mix (es.map (srExchRate N)) (fun j => (L.blk j).s.A + (L.pop j p).r) ∧
      (sr2stChild S L N es [] p false).B = L.mix (es.map (srExchRate N))
        (fun j => (L.blk j).s.B - (L.pop j p).y - (L.pop j p).D) ∧
      (sr2stChild S L N es [] p false).R =
        L.mix (es.map (srExchRate N)) (fun j => (L.blk j).s.R - (L.pop j p).t) := by
  have h0 : srExchRate N 0 = 0 := by simp [srExchRate]
  unfold sr2stChild
  simp only [Sr2Lists.child, Bool.false_eq_true, ↓reduceIte, List.sum_nil, h0, add_zero]
  rw [hL.st _ hdom]
  simp only [Sr2LaySpec.st]
  refine ⟨sr2lnkrewx_mix _ _ _ _, ?_, ?_⟩
  · rw [sr2lnkrewx_mixs, sr2lnkrewx_mixs]
  · rw [add_sub_cancel_right, sr2lnkrewx_mixs]

/-- The exponent `x_{k+1}` of population `p` (`k < 3`). -/
noncomputable def sr2lnkrewxX (S : Sr2NodeSpec) (L : Sr2LaySpec) (N : ℕ) (es : List ℕ)
    (p k : ℕ) : ℚ :=
  if k = 0 then sr2lnkrctX1 S L N es p else if k = 1 then sr2lnkrctX2 S L N es p
  else sr2lnkrctX3 S L N es p

theorem sr2lnkrewx_X {S : Sr2NodeSpec} {L : Sr2LaySpec} (hL : Sr2LaySpecOK S L) {N : ℕ}
    {es : List ℕ} (hdom : S.dom (es.map (srExchRate N))) (p k : ℕ) :
    sr2lnkrewxX S L N es p k =
      ∑ j, sr2lnkrewxC L p k j * L.lam (es.map (srExchRate N)) j := by
  obtain ⟨hA, hB, hR⟩ := sr2lnkrewx_child hL hdom p
  have e : ∀ f : Fin L.nb → ℚ, L.mix (es.map (srExchRate N)) f =
      ∑ j, f j * L.lam (es.map (srExchRate N)) j := fun f => by
    unfold Sr2LaySpec.mix; exact sum_congr rfl fun j _ => by ring
  unfold sr2lnkrewxX sr2lnkrewxC
  split_ifs
  · unfold sr2lnkrctX1; rw [hA, hB, hR, sr2lnkrewx_mix, sr2lnkrewx_mix, e]
  · unfold sr2lnkrctX2; rw [hA, hB, sr2lnkrewx_mix, e]
  · unfold sr2lnkrctX3; rw [hA, e]

/-! ## 2. The values of the forms -/

/-- The six exponents of population `p`: `⌈x_{i+1}(n+1)⌉₊` for `i < 3`, `⌊−x_{i−2} n⌋₊` else. -/
noncomputable def sr2lnkrewxE (S : Sr2NodeSpec) (L : Sr2LaySpec) (N : ℕ) (es : List ℕ)
    (p i : ℕ) : ℕ :=
  if i < 3 then ⌈sr2lnkrewxX S L N es p i * ((Nat.log2 N : ℚ) + 1)⌉₊
  else ⌊-sr2lnkrewxX S L N es p (i - 3) * Nat.log2 N⌋₊

theorem sr2lnkrewx_val {S : Sr2NodeSpec} {L : Sr2LaySpec} (hL : Sr2LaySpecOK S L) {N : ℕ}
    {es : List ℕ} (hdom : S.dom (es.map (srExchRate N))) (p i : ℕ) :
    (sr2lnkrewxS L p i).val (sr2lvkdqLf0 L N es) (Nat.log2 N) = sr2lnkrewxE S L N es p i := by
  have hlf := sr2lvkdq_lf0 L N es
  unfold sr2lnkrewxE
  by_cases hi : i < 3
  · have e : sr2lnkrewxS L p i =
        ⟨List.ofFn (sr2lnkrewxC L p i), 1, 1, true, sr2lnkrmX L.nb + (6 * p + i)⟩ := by
      unfold sr2lnkrewxS; rw [if_pos hi]
    rw [e, sr2lvkdpb_val_form _ (sr2lnkrewxC L p i) rfl (by norm_num) (by norm_num) _ _ hlf,
      if_pos hi, sr2lnkrewx_X hL hdom]
    simp [sr2lvkdXs]
  · have e : sr2lnkrewxS L p i = ⟨List.ofFn (fun j => -sr2lnkrewxC L p (i - 3) j), 1, 0, false,
        sr2lnkrmX L.nb + (6 * p + i)⟩ := by
      unfold sr2lnkrewxS; rw [if_neg hi]
    rw [e, sr2lvkdpb_val_form _ (fun j => -sr2lnkrewxC L p (i - 3) j) rfl (by norm_num)
      (by norm_num) _ _ hlf, if_neg hi, sr2lnkrewx_X hL hdom]
    simp only [Bool.false_eq_true, ↓reduceIte, one_mul, add_zero, sr2lvkdXs]
    congr 2
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun j _ => by ring

/-! ## 3. The cells -/

theorem sr2lnkrewx_keep (L : Sr2LaySpec) (nc : ℕ) (η : ℚ) (g : ℕ → ℤ) (k : ℕ) :
    sr2lkriRun 0 (sr2lnkrbL L nc η) g (sr2lnkrmX L.nb + k) = g (sr2lnkrmX L.nb + k) := by
  refine sr2lnkrm_keep (fun i hi => ?_) g
  have h := sr2lnkrm_offs L.nb 0 (sr2lnkK L) (sr2lnkrbRad L nc) (sr2lnkhCap η) (sr2lnkrbWTC L nc)
    (sr2lnkrpFB L nc) (sr2lnkrbWPA L nc) i hi i.o (by cases i <;> simp [Sr2lkriIns.offs, Sr2lkriIns.o])
  unfold sr2lnkrmNp at h
  omega

/-- **The weight cells** of the param block (`S.dom`). -/
theorem sr2lnkrewx_cell {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .nested)
    (hL : Sr2LaySpecOK S L) (nc : ℕ) {η : ℚ} (hη : 0 ≤ η) {N : ℕ} {es : List ℕ}
    (hdom : S.dom (es.map (srExchRate N))) {p i : ℕ} (hp : p < L.np) (hi : i < 6) :
    (sr2lnkraPar L nc η (6 * L.np) (sr2lnkrewxSs L) N es).getD
        (sr2lnkrmX L.nb + (6 * p + i)) 0 = (sr2lnkrewxE S L N es p i : ℤ) := by
  have hX := sr2lnkrewx_ok L
  have hs := sr2lnkrb_shape hk hL nc hη hX
  rw [sr2lnkrf_par_getD L nc η _ _ N es (by unfold sr2lnkrmNp; omega), sr2lnkrewx_keep]
  have hk6 : (6 * p + i) / 6 = p ∧ (6 * p + i) % 6 = i := by omega
  have hm : sr2lnkrewxS L p i ∈ sr2lnkrbSs L nc η (sr2lnkrewxSs L) := by
    refine List.mem_append_right _ (List.mem_map.2 ⟨6 * p + i, List.mem_range.2 (by omega), ?_⟩)
    rw [hk6.1, hk6.2]
  have := sr2lvkdrLinMem_mem 0 (sr2lvkdqLf0 L N es) (Nat.log2 N) _ (fun _ => 0) hs.nodup _ hm
  have ho : (sr2lnkrewxS L p i).o = sr2lnkrmX L.nb + (6 * p + i) := by
    have := sr2lnkrewx_o L (6 * p + i); rwa [hk6.1, hk6.2] at this
  rw [ho, Nat.zero_add] at this
  unfold sr2lnkrqG0
  rw [this, sr2lnkrewx_val hL hdom]

/-- The six exponents are those of `sr2lnkrewn_WN`. -/
theorem sr2lnkrewx_E_def (S : Sr2NodeSpec) (L : Sr2LaySpec) (N : ℕ) (es : List ℕ) (p : ℕ) :
    ⌈sr2lnkrctX1 S L N es p * ((Nat.log2 N : ℚ) + 1)⌉₊ = sr2lnkrewxE S L N es p 0 ∧
      ⌈sr2lnkrctX2 S L N es p * ((Nat.log2 N : ℚ) + 1)⌉₊ = sr2lnkrewxE S L N es p 1 ∧
      ⌈sr2lnkrctX3 S L N es p * ((Nat.log2 N : ℚ) + 1)⌉₊ = sr2lnkrewxE S L N es p 2 ∧
      ⌊-sr2lnkrctX1 S L N es p * Nat.log2 N⌋₊ = sr2lnkrewxE S L N es p 3 ∧
      ⌊-sr2lnkrctX2 S L N es p * Nat.log2 N⌋₊ = sr2lnkrewxE S L N es p 4 ∧
      ⌊-sr2lnkrctX3 S L N es p * Nat.log2 N⌋₊ = sr2lnkrewxE S L N es p 5 := by
  simp [sr2lnkrewxE, sr2lnkrewxX]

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
# Nested kind RAM, wTups: the E record list of the item pass (`ModSr2LayNestedKindRamTuEl`)

Prefix `sr2lnkrtTuEl`. Pure.

The item pass (`sr2lnkrtTuEs_meets`) emits, for item `u = (s, g, vx, sh)` (`it u 0 … 3`), the
records of the read positions `[eox vx, eox (vx + 1))` with `eox 0 = 0`, `eox (x + 1) = eOff x`.
`sr2lnkrtTuElList` is that list of `(s, i, k, p, g)`. **`sr2lnkrtTuEl_nodup/bnd/sound/complete`**
give the list facts of `Sr2lnkrtTuEIn` for tuple `τ` with row base `RB` from the item facts
(`Sr2lnkrtTuElIt`): every item of a row `RB + ρ` is a label `g < nLab τ` with
`vx = vOf τ ρ g + 1` (`0` if dead) and `sh = shR τ ρ g`, and every label has one item.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

variable {numR numI numJ w nPv : ℕ}

/-- `eox 0 = 0`, `eox (x + 1) = eOff x`. -/
def sr2lnkrtTuElEox (rd : Sr2lcRd numI w) (x : ℕ) : ℕ := if x = 0 then 0 else rd.eOff (x - 1)

/-- Read range start of item `u`. -/
def sr2lnkrtTuElLo (rd : Sr2lcRd numI w) (it : ℕ → ℕ → ℕ) (u : ℕ) : ℕ :=
  sr2lnkrtTuElEox rd (it u 2)

/-- Read range end of item `u`. -/
def sr2lnkrtTuElHi (rd : Sr2lcRd numI w) (it : ℕ → ℕ → ℕ) (u : ℕ) : ℕ :=
  sr2lnkrtTuElEox rd (it u 2 + 1)

/-- The record of read `c` of item `u`. -/
def sr2lnkrtTuElRec (rd : Sr2lcRd numI w) (it : ℕ → ℕ → ℕ) (u c : ℕ) : ℕ × ℕ × ℕ × ℕ × ℕ :=
  (it u 0, (rd.eI (sr2lnkrtTuElLo rd it u + c)).val,
    (rd.eD (sr2lnkrtTuElLo rd it u + c) + ((it u 3 : ℕ) : ZMod (2 ^ w))).val,
    sr2lnkrtTuElLo rd it u + c, it u 1)

/-- **The emitted E records.** -/
def sr2lnkrtTuElList (rd : Sr2lcRd numI w) (it : ℕ → ℕ → ℕ) (nU : ℕ) :
    List (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  (List.range nU).flatMap fun u =>
    (List.range (sr2lnkrtTuElHi rd it u - sr2lnkrtTuElLo rd it u)).map (sr2lnkrtTuElRec rd it u)

/-- The item facts for tuple `τ` with row base `RB`. -/
structure Sr2lnkrtTuElIt (rd : Sr2lcRd numI w) (ξ : ℕ → ZMod (2 ^ w))
    (lab : Sr2ltmLab numR numJ nPv) (τ RB : ℕ) (it : ℕ → ℕ → ℕ) (nU : ℕ) : Prop where
  sound : ∀ u < nU, ∀ ρ < lab.cR τ, it u 0 = RB + ρ → it u 1 < lab.nLab τ ∧
    it u 2 = ((lab.vOf τ ρ (it u 1)).elim 0 fun v => v.val + 1) ∧
    ((lab.vOf τ ρ (it u 1)).isSome → ((it u 3 : ℕ) : ZMod (2 ^ w)) = sr2ltmShR ξ lab τ ρ (it u 1))
  complete : ∀ ρ < lab.cR τ, ∀ g < lab.nLab τ, ∃ u < nU, it u 0 = RB + ρ ∧ it u 1 = g

section

variable {rd : Sr2lcRd numI w} {it : ℕ → ℕ → ℕ} {nU : ℕ}

theorem sr2lnkrtTuEl_mem {e : ℕ × ℕ × ℕ × ℕ × ℕ} :
    e ∈ sr2lnkrtTuElList rd it nU ↔ ∃ u < nU, ∃ c < sr2lnkrtTuElHi rd it u - sr2lnkrtTuElLo rd it u,
      sr2lnkrtTuElRec rd it u c = e := by
  simp [sr2lnkrtTuElList]

/-- **Nodup**, if the items have distinct `(s, g)`. -/
theorem sr2lnkrtTuEl_nodup
    (hinj : ∀ u < nU, ∀ u' < nU, it u 0 = it u' 0 → it u 1 = it u' 1 → u = u') :
    (sr2lnkrtTuElList rd it nU).Nodup := by
  unfold sr2lnkrtTuElList
  rw [List.nodup_flatMap]
  refine ⟨fun u _ => (List.nodup_range).map ?_, ?_⟩
  · intro c c' h
    have := congrArg (fun e : ℕ × ℕ × ℕ × ℕ × ℕ => e.2.2.2.1) h
    simp only [sr2lnkrtTuElRec] at this; omega
  · refine (List.nodup_range).pairwise_of_forall_ne fun u hu u' hu' hne => ?_
    simp only [List.mem_range] at hu hu'
    rw [Function.onFun, List.disjoint_left]
    intro e he he'
    simp only [List.mem_map, List.mem_range] at he he'
    obtain ⟨c, -, rfl⟩ := he
    obtain ⟨c', -, h⟩ := he'
    have h0 := congrArg (fun e : ℕ × ℕ × ℕ × ℕ × ℕ => e.1) h
    have h4 := congrArg (fun e : ℕ × ℕ × ℕ × ℕ × ℕ => e.2.2.2.2) h
    simp only [sr2lnkrtTuElRec] at h0 h4
    exact hne (hinj u hu u' hu' h0.symm h4.symm)

/-- **Bounds.** -/
theorem sr2lnkrtTuEl_bnd : ∀ e ∈ sr2lnkrtTuElList rd it nU, e.2.1 < numI ∧ e.2.2.1 < 2 ^ w := by
  intro e he
  obtain ⟨u, -, c, -, rfl⟩ := sr2lnkrtTuEl_mem.1 he
  exact ⟨(rd.eI _).isLt, ZMod.val_lt _⟩

variable {ξ : ℕ → ZMod (2 ^ w)} {lab : Sr2ltmLab numR numJ nPv} {τ RB : ℕ}

/-- The range of a live item. -/
theorem sr2lnkrtTuEl_rng {u ρ : ℕ} {v : Fin numR} (h2 : it u 2 = v.val + 1) :
    sr2lnkrtTuElLo rd it u = rd.eOff v.val ∧ sr2lnkrtTuElHi rd it u = rd.eOff (v.val + 1) := by
  simp [sr2lnkrtTuElLo, sr2lnkrtTuElHi, sr2lnkrtTuElEox, h2]

/-- **Soundness.** -/
theorem sr2lnkrtTuEl_sound (h0 : rd.eOff 0 = 0) (hI : Sr2lnkrtTuElIt rd ξ lab τ RB it nU) :
    ∀ e ∈ sr2lnkrtTuElList rd it nU, ∀ ρ < lab.cR τ, e.1 = RB + ρ →
      (e.2.2.2.1, e.2.2.2.2) ∈ sr2ltmRL rd lab τ ρ ∧ e.2.1 = (rd.eI e.2.2.2.1).val ∧
        e.2.2.1 = (rd.eD e.2.2.2.1 + sr2ltmShR ξ lab τ ρ e.2.2.2.2).val := by
  intro e he ρ hρ hs
  obtain ⟨u, hu, c, hc, rfl⟩ := sr2lnkrtTuEl_mem.1 he
  obtain ⟨hg, h2, h3⟩ := hI.sound u hu ρ hρ hs
  simp only [sr2lnkrtTuElRec] at hs ⊢
  rcases hv : lab.vOf τ ρ (it u 1) with _ | v
  · rw [hv] at h2
    simp only [Option.elim_none] at h2
    simp [sr2lnkrtTuElLo, sr2lnkrtTuElHi, sr2lnkrtTuElEox, h2, h0] at hc
  · have h3' := h3 (by rw [hv]; rfl)
    rw [hv] at h2
    simp only [Option.elim_some] at h2
    obtain ⟨e1, e2⟩ := sr2lnkrtTuEl_rng (rd := rd) (ρ := ρ) h2
    refine ⟨?_, trivial, by rw [h3']⟩
    rw [sr2ltm_mem_RL]
    refine ⟨⟨v, hv, ?_⟩, hg⟩
    simp only [sr2lvtRows, Finset.mem_Ico]
    rw [e1, e2] at hc
    rw [e1]
    omega

/-- **Completeness.** -/
theorem sr2lnkrtTuEl_complete (hI : Sr2lnkrtTuElIt rd ξ lab τ RB it nU) :
    ∀ ρ < lab.cR τ, ∀ pg ∈ sr2ltmRL rd lab τ ρ,
      (RB + ρ, (rd.eI pg.1).val, (rd.eD pg.1 + sr2ltmShR ξ lab τ ρ pg.2).val, pg.1, pg.2) ∈
        sr2lnkrtTuElList rd it nU := by
  intro ρ hρ pg hpg
  obtain ⟨⟨v, hv, hp⟩, hg⟩ := sr2ltm_mem_RL.1 hpg
  obtain ⟨u, hu, h0, h1⟩ := hI.complete ρ hρ pg.2 hg
  obtain ⟨-, h2, h3⟩ := hI.sound u hu ρ hρ h0
  have h3 := h3 (by rw [h1, hv]; rfl)
  rw [h1, hv] at h2
  simp only [Option.elim_some] at h2
  obtain ⟨e1, e2⟩ := sr2lnkrtTuEl_rng (rd := rd) (ρ := ρ) h2
  simp only [sr2lvtRows, Finset.mem_Ico] at hp
  rw [sr2lnkrtTuEl_mem]
  refine ⟨u, hu, pg.1 - rd.eOff v.val, by rw [e1, e2]; omega, ?_⟩
  simp only [sr2lnkrtTuElRec, e1, h0, h1, ← h3]
  rw [show rd.eOff v.val + (pg.1 - rd.eOff v.val) = pg.1 by omega, h3, h1]

end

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
# Shared-rows 2.8532298: kind RAM library, the group pass (`ModSr2LayKindRamLibTupsGp`)

Prefix `sr2lkrt`. **`sr2lkrtGp_meets`**: one scan over `m` sorted 8-word records
`[slot, 0, 0, key, v', j, l, a]` at `REC`. At each start of a group (index `0`, or a change of
`(slot, key)`), the scan writes the key to `KEYS[G]` and the index to `GOFF[G]`, and adds one to
`CNT[slot]`. For every record it writes the 4 donor words `v', j, l, APL + a` at `LPG + 4 i`.
At the end it writes `GOFF[G] = m` and returns `G`.
Args `[m, REC, KEYS, GOFF, CNT, LPG, APL]`. The scan writes only `[KEYS, LPG + 4 m)`, laid out
as `REC + 8 m ≤ KEYS`, `KEYS + m ≤ GOFF`, `GOFF + m + 1 ≤ CNT`, `CNT + nS ≤ LPG`.
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

section gives

variable {lim : Limits} {σ : State}

theorem sr2lkrt_gv {x : ℕ} {z : ℤ} (h : σ.loc x = z) : (v x).Gives lim σ z := ⟨trivial, h⟩

theorem sr2lkrt_gk {c : ℕ} (h : (c : ℤ) ≤ lim.word) : (k c).Gives lim σ c := ⟨h, rfl⟩

theorem sr2lkrt_gadd {a b : Expr} {x y z : ℤ} (ha : a.Gives lim σ x) (hb : b.Gives lim σ y)
    (hz : x + y = z) (hw : |z| ≤ lim.word) : (a +' b).Gives lim σ z := by
  obtain ⟨sa, va⟩ := ha; obtain ⟨sb, vb⟩ := hb
  refine ⟨⟨sa, sb, ?_⟩, ?_⟩
  · show |Op.eval .add (a.val σ) (b.val σ)| ≤ lim.word
    rw [va, vb]; simp only [Op.eval]; rw [hz]; exact hw
  · show Op.eval .add (a.val σ) (b.val σ) = z
    rw [va, vb]; exact hz

theorem sr2lkrt_gsub {a b : Expr} {x y z : ℤ} (ha : a.Gives lim σ x) (hb : b.Gives lim σ y)
    (hz : x - y = z) (hw : |z| ≤ lim.word) : (a -' b).Gives lim σ z := by
  obtain ⟨sa, va⟩ := ha; obtain ⟨sb, vb⟩ := hb
  refine ⟨⟨sa, sb, ?_⟩, ?_⟩
  · show |Op.eval .sub (a.val σ) (b.val σ)| ≤ lim.word
    rw [va, vb]; simp only [Op.eval]; rw [hz]; exact hw
  · show Op.eval .sub (a.val σ) (b.val σ) = z
    rw [va, vb]; exact hz

theorem sr2lkrt_gmul {a b : Expr} {x y z : ℤ} (ha : a.Gives lim σ x) (hb : b.Gives lim σ y)
    (hz : x * y = z) (hw : |z| ≤ lim.word) : (a *' b).Gives lim σ z := by
  obtain ⟨sa, va⟩ := ha; obtain ⟨sb, vb⟩ := hb
  refine ⟨⟨sa, sb, ?_⟩, ?_⟩
  · show |Op.eval .mul (a.val σ) (b.val σ)| ≤ lim.word
    rw [va, vb]; simp only [Op.eval]; rw [hz]; exact hw
  · show Op.eval .mul (a.val σ) (b.val σ) = z
    rw [va, vb]; exact hz

theorem sr2lkrt_gM {a : Expr} {b : ℕ} {z : ℤ} (ha : a.Gives lim σ (b : ℤ)) (hb : b < lim.space)
    (hz : σ.mem b = z) : (M a).Gives lim σ z := by
  obtain ⟨sa, va⟩ := ha
  refine ⟨⟨sa, ?_⟩, ?_⟩
  · show lim.Addr (a.val σ)
    rw [va]; exact ⟨by positivity, by exact_mod_cast hb⟩
  · show σ.mem (a.val σ).toNat = z
    rw [va, Int.toNat_natCast, hz]

theorem sr2lkrt_rset {x : ℕ} {e : Expr} {R : State → Prop} (z : ℤ) (he : e.Gives lim σ z)
    (h : R ⟨Function.update σ.loc x z, σ.mem⟩) : (Stmt.set x e).Runs lim σ R :=
  ⟨he.1, by show R ⟨Function.update σ.loc x (e.val σ), σ.mem⟩; rw [he.2]; exact h⟩

theorem sr2lkrt_rstore {a e : Expr} {R : State → Prop} (b : ℕ) (z : ℤ)
    (ha : a.Gives lim σ (b : ℤ)) (he : e.Gives lim σ z) (hb : b < lim.space)
    (h : R ⟨σ.loc, Function.update σ.mem b z⟩) : (Stmt.store a e).Runs lim σ R :=
  ⟨⟨ha.1, he.1, by rw [ha.2]; exact ⟨by positivity, by exact_mod_cast hb⟩⟩, by
    show R ⟨σ.loc, Function.update σ.mem (a.val σ).toNat (e.val σ)⟩
    rw [ha.2, he.2, Int.toNat_natCast]; exact h⟩

end gives

theorem sr2lkrt_upd_eq {f : ℕ → ℤ} {a x : ℕ} {b : ℤ} (h : x = a) :
    Function.update f a b x = b := by subst h; simp

theorem sr2lkrt_upd_ne {f : ℕ → ℤ} {a x : ℕ} {b : ℤ} (h : x ≠ a) :
    Function.update f a b x = f x := Function.update_of_ne h _ _

/-! ## The program -/

/-- Read slot and key of record `i` (`13` its address). -/
def sr2lkrtGpHdr : Stmt :=
  .set 13 (v 1 +' k 8 *' v 7) ;; .set 11 (M (v 13)) ;; .set 12 (M (v 13 +' k 3))

/-- A new group: key, start index, slot count; remember `(slot, key)`. -/
def sr2lkrtGpStart : Stmt :=
  .store (v 2 +' v 8) (v 12) ;; .store (v 3 +' v 8) (v 7) ;;
  .store (v 4 +' v 11) (M (v 4 +' v 11) +' k 1) ;;
  .set 8 (v 8 +' k 1) ;; .set 9 (v 11) ;; .set 10 (v 12)

/-- The 4 donor words of record `i`. -/
def sr2lkrtGpLp : Stmt :=
  .store (v 5 +' k 4 *' v 7) (M (v 13 +' k 4)) ;;
  .store (v 5 +' k 4 *' v 7 +' k 1) (M (v 13 +' k 5)) ;;
  .store (v 5 +' k 4 *' v 7 +' k 2) (M (v 13 +' k 6)) ;;
  .store (v 5 +' k 4 *' v 7 +' k 3) (v 6 +' M (v 13 +' k 7))

def sr2lkrtGpBr : Stmt :=
  .ite (v 11 =' v 9) (.ite (v 12 =' v 10) .skip sr2lkrtGpStart) sr2lkrtGpStart

def sr2lkrtGpRound : Stmt := sr2lkrtGpHdr ;; sr2lkrtGpBr ;; sr2lkrtGpLp

/-- Args `[m, REC, KEYS, GOFF, CNT, LPG, APL]`; locals `7` counter, `8` groups so far,
`9, 10` the previous `(slot, key)`, `11, 12` the current one, `13` the record address. -/
def sr2lkrtGpBody : Stmt :=
  .set 8 (k 0) ;; .set 9 (k 0 -' k 1) ;; .set 10 (k 0) ;;
  Stmt.for 7 (v 0) sr2lkrtGpRound ;;
  .store (v 3 +' v 8) (v 0) ;; .set 0 (v 8)

/-- Time of the group pass. -/
def sr2lkrtGpT (m : ℕ) : ℕ := 110 * m + 30

/-! ## Starts and counts -/

/-- Record `i` starts a group. -/
def sr2lkrtSt (sl kk : ℕ → ℕ) (i : ℕ) : Prop := i = 0 ∨ sl (i - 1) ≠ sl i ∨ kk (i - 1) ≠ kk i

instance (sl kk : ℕ → ℕ) : DecidablePred (sr2lkrtSt sl kk) := fun i => by
  unfold sr2lkrtSt; infer_instance

/-- Groups started before `i`. -/
def sr2lkrtGc (sl kk : ℕ → ℕ) (i : ℕ) : ℕ := sr2lkrtCnt (sr2lkrtSt sl kk) i

/-- Groups of slot `s` started before `i`. -/
def sr2lkrtGh (sl kk : ℕ → ℕ) (s i : ℕ) : ℕ :=
  sr2lkrtCnt (fun j => sr2lkrtSt sl kk j ∧ sl j = s) i

section counts

variable {sl kk : ℕ → ℕ}

theorem sr2lkrt_gc_succ (i : ℕ) :
    sr2lkrtGc sl kk (i + 1) = sr2lkrtGc sl kk i + if sr2lkrtSt sl kk i then 1 else 0 :=
  sr2lkrtCnt_succ _ i

theorem sr2lkrt_gh_succ (s i : ℕ) :
    sr2lkrtGh sl kk s (i + 1) =
      sr2lkrtGh sl kk s i + if sr2lkrtSt sl kk i ∧ sl i = s then 1 else 0 :=
  sr2lkrtCnt_succ _ i

theorem sr2lkrt_gc_le (i : ℕ) : sr2lkrtGc sl kk i ≤ i := by
  unfold sr2lkrtGc sr2lkrtCnt
  exact le_trans (card_filter_le _ _) (by simp)

theorem sr2lkrt_gh_le (s i : ℕ) : sr2lkrtGh sl kk s i ≤ i := by
  unfold sr2lkrtGh sr2lkrtCnt
  exact le_trans (card_filter_le _ _) (by simp)

theorem sr2lkrt_gc_mono {i j : ℕ} (h : i ≤ j) : sr2lkrtGc sl kk i ≤ sr2lkrtGc sl kk j := by
  unfold sr2lkrtGc sr2lkrtCnt
  exact card_le_card (filter_subset_filter _ (range_subset_range.2 h))

theorem sr2lkrt_gc_lt {i j : ℕ} (h : i < j) (hs : sr2lkrtSt sl kk i) :
    sr2lkrtGc sl kk i < sr2lkrtGc sl kk j := by
  have := sr2lkrt_gc_mono (sl := sl) (kk := kk) (show i + 1 ≤ j by omega)
  rw [sr2lkrt_gc_succ, if_pos hs] at this; omega

end counts

/-! ## The scan -/

/-- The inputs of the group pass. -/
structure Sr2lkrtGpIn (lim : Limits) (μ0 : ℕ → ℤ) (m REC KEYS GOFF CNT LPG APL nS : ℕ)
    (sl kk : ℕ → ℕ) : Prop where
  lay : REC + 8 * m ≤ KEYS ∧ KEYS + m ≤ GOFF ∧ GOFF + m + 1 ≤ CNT ∧ CNT + nS ≤ LPG ∧
    LPG + 4 * m ≤ lim.space
  sw : (lim.space : ℤ) ≤ lim.word
  recs : ∀ i < m, μ0 (REC + 8 * i) = sl i ∧ μ0 (REC + 8 * i + 3) = kk i ∧ sl i < nS ∧
    (kk i : ℤ) ≤ lim.word
  pay : ∀ i < m, ∀ r < 3, |μ0 (REC + 8 * i + 4 + r)| ≤ lim.word
  apl : ∀ i < m, 0 ≤ μ0 (REC + 8 * i + 7) ∧ (APL : ℤ) + μ0 (REC + 8 * i + 7) ≤ lim.word
  cnt0 : ∀ s < nS, μ0 (CNT + s) = 0

/-- Keys, group starts and slot counts after `i` records. -/
def Sr2lkrtGpKC (μ : ℕ → ℤ) (KEYS GOFF CNT nS : ℕ) (sl kk : ℕ → ℕ) (i : ℕ) : Prop :=
  (∀ i' < i, sr2lkrtSt sl kk i' → μ (KEYS + sr2lkrtGc sl kk i') = kk i' ∧
      μ (GOFF + sr2lkrtGc sl kk i') = i') ∧
    ∀ s < nS, μ (CNT + s) = sr2lkrtGh sl kk s i

/-- The memory after `i` records. -/
def Sr2lkrtGpMem (μ0 μ : ℕ → ℤ) (m REC KEYS GOFF CNT LPG APL nS : ℕ) (sl kk : ℕ → ℕ)
    (i : ℕ) : Prop :=
  Sr2lkrtGpKC μ KEYS GOFF CNT nS sl kk i ∧
    (∀ i' < i, ∀ r < 3, μ (LPG + 4 * i' + r) = μ0 (REC + 8 * i' + 4 + r)) ∧
    (∀ i' < i, μ (LPG + 4 * i' + 3) = APL + μ0 (REC + 8 * i' + 7)) ∧
    ∀ x, x < KEYS ∨ LPG + 4 * m ≤ x → μ x = μ0 x

def sr2lkrtGpA (m REC KEYS GOFF CNT LPG APL : ℕ) : List ℤ :=
  [(m : ℤ), (REC : ℤ), (KEYS : ℤ), (GOFF : ℤ), (CNT : ℤ), (LPG : ℤ), (APL : ℤ)]

section scan

variable {lim : Limits} {μ0 : ℕ → ℤ} {m REC KEYS GOFF CNT LPG APL nS : ℕ} {sl kk : ℕ → ℕ}

/-- A start: three stores and three sets. -/
theorem sr2lkrt_gp_start (hin : Sr2lkrtGpIn lim μ0 m REC KEYS GOFF CNT LPG APL nS sl kk)
    {i : ℕ} (hi : i < m) {σ : State} {R : State → Prop}
    (h2 : σ.loc 2 = KEYS) (h3 : σ.loc 3 = GOFF) (h4 : σ.loc 4 = CNT) (h7 : σ.loc 7 = i)
    (h8 : σ.loc 8 = sr2lkrtGc sl kk i) (h11 : σ.loc 11 = sl i) (h12 : σ.loc 12 = kk i)
    (hc : σ.mem (CNT + sl i) = sr2lkrtGh sl kk (sl i) i)
    (hR : ∀ σ' : State, σ'.loc 8 = sr2lkrtGc sl kk i + 1 → σ'.loc 9 = sl i →
      σ'.loc 10 = kk i → (∀ t, t ≠ 8 → t ≠ 9 → t ≠ 10 → σ'.loc t = σ.loc t) →
      σ'.mem = Function.update (Function.update (Function.update σ.mem
        (KEYS + sr2lkrtGc sl kk i) (kk i)) (GOFF + sr2lkrtGc sl kk i) i)
        (CNT + sl i) (sr2lkrtGh sl kk (sl i) i + 1) → R σ') :
    sr2lkrtGpStart.Runs lim σ R := by
  obtain ⟨l1, l2, l3, l4, l5⟩ := hin.lay
  have sw := hin.sw
  obtain ⟨-, -, hsn, hkw⟩ := hin.recs i hi
  have gci := sr2lkrt_gc_le (sl := sl) (kk := kk) i
  have ghi := sr2lkrt_gh_le (sl := sl) (kk := kk) (sl i) i
  unfold sr2lkrtGpStart
  refine Stmt.Runs.seq (sr2lkrt_rstore (KEYS + sr2lkrtGc sl kk i) (kk i)
    (sr2lkrt_gadd (sr2lkrt_gv h2) (sr2lkrt_gv h8) (by push_cast; ring) ?_) (sr2lkrt_gv h12)
    (by omega) ?_)
  · rw [abs_le]; constructor <;> push_cast <;> omega
  refine Stmt.Runs.seq (sr2lkrt_rstore (GOFF + sr2lkrtGc sl kk i) i
    (sr2lkrt_gadd (sr2lkrt_gv h3) (sr2lkrt_gv h8) (by push_cast; ring) ?_) (sr2lkrt_gv h7)
    (by omega) ?_)
  · rw [abs_le]; constructor <;> push_cast <;> omega
  have hc' : (Function.update (Function.update σ.mem (KEYS + sr2lkrtGc sl kk i) (kk i))
      (GOFF + sr2lkrtGc sl kk i) i) (CNT + sl i) = sr2lkrtGh sl kk (sl i) i := by
    rw [Function.update_apply, if_neg (by omega), Function.update_apply, if_neg (by omega), hc]
  refine Stmt.Runs.seq (sr2lkrt_rstore (CNT + sl i) (sr2lkrtGh sl kk (sl i) i + 1)
    (sr2lkrt_gadd (sr2lkrt_gv h4) (sr2lkrt_gv h11) (by push_cast; ring) ?_)
    (sr2lkrt_gadd (sr2lkrt_gM (sr2lkrt_gadd (sr2lkrt_gv h4) (sr2lkrt_gv h11) (by push_cast; ring)
      ?_) (by omega) hc') (sr2lkrt_gk ?_) (by push_cast; ring) ?_) (by omega) ?_)
  · rw [abs_le]; constructor <;> push_cast <;> omega
  · rw [abs_le]; constructor <;> push_cast <;> omega
  · push_cast; omega
  · rw [abs_le]; constructor <;> push_cast <;> omega
  refine Stmt.Runs.seq (sr2lkrt_rset ((sr2lkrtGc sl kk i + 1 : ℕ) : ℤ)
    (sr2lkrt_gadd (sr2lkrt_gv h8) (sr2lkrt_gk ?_) (by push_cast; ring) ?_) ?_)
  · push_cast; omega
  · rw [abs_le]; constructor <;> push_cast <;> omega
  refine Stmt.Runs.seq (sr2lkrt_rset (sl i : ℤ) (sr2lkrt_gv ?_) ?_)
  · simp only [Function.update_apply]; simpa using h11
  refine sr2lkrt_rset (kk i : ℤ) (sr2lkrt_gv ?_) ?_
  · simp only [Function.update_apply]; simpa using h12
  refine hR _ (by simp [Function.update_apply]) (by simp [Function.update_apply])
    (by simp [Function.update_apply]) (fun t a b c => ?_) rfl
  simp only [Function.update_apply, if_neg a, if_neg b, if_neg c]

/-- The 4 donor stores. -/
theorem sr2lkrt_gp_lp (hin : Sr2lkrtGpIn lim μ0 m REC KEYS GOFF CNT LPG APL nS sl kk)
    {i : ℕ} (hi : i < m) {σ : State} {R : State → Prop}
    (h5 : σ.loc 5 = LPG) (h6 : σ.loc 6 = APL) (h7 : σ.loc 7 = i)
    (h13 : σ.loc 13 = ((REC + 8 * i : ℕ) : ℤ))
    (hrd : ∀ r < 4, σ.mem (REC + 8 * i + 4 + r) = μ0 (REC + 8 * i + 4 + r))
    (hR : ∀ σ' : State, σ'.loc = σ.loc →
      σ'.mem = Function.update (Function.update (Function.update (Function.update σ.mem
        (LPG + 4 * i) (μ0 (REC + 8 * i + 4 + 0))) (LPG + 4 * i + 1) (μ0 (REC + 8 * i + 4 + 1)))
        (LPG + 4 * i + 2) (μ0 (REC + 8 * i + 4 + 2)))
        (LPG + 4 * i + 3) (APL + μ0 (REC + 8 * i + 4 + 3)) → R σ') :
    sr2lkrtGpLp.Runs lim σ R := by
  obtain ⟨l1, l2, l3, l4, l5⟩ := hin.lay
  have sw := hin.sw
  have p0 := hin.pay i hi 0 (by norm_num)
  have p1 := hin.pay i hi 1 (by norm_num)
  have p2 := hin.pay i hi 2 (by norm_num)
  obtain ⟨a0, a1⟩ := hin.apl i hi
  rw [show REC + 8 * i + 7 = REC + 8 * i + 4 + 3 by ring] at a0 a1
  have g4 : (k 4 *' v 7).Gives lim σ ((4 * i : ℕ) : ℤ) :=
    sr2lkrt_gmul (sr2lkrt_gk (by push_cast; omega)) (sr2lkrt_gv h7) (by push_cast; ring)
      (by rw [abs_le]; constructor <;> push_cast <;> omega)
  unfold sr2lkrtGpLp
  refine Stmt.Runs.seq (sr2lkrt_rstore (LPG + 4 * i) (μ0 (REC + 8 * i + 4 + 0))
    (sr2lkrt_gadd (sr2lkrt_gv h5) g4 (by push_cast; ring) ?_)
    (sr2lkrt_gM (b := REC + 8 * i + 4 + 0)
      (sr2lkrt_gadd (sr2lkrt_gv h13) (sr2lkrt_gk ?_) (by push_cast; ring) ?_) (by omega)
      (hrd 0 (by norm_num))) (by omega) ?_)
  · rw [abs_le]; constructor <;> push_cast <;> omega
  · push_cast; omega
  · rw [abs_le]; constructor <;> push_cast <;> omega
  refine Stmt.Runs.seq (sr2lkrt_rstore (LPG + 4 * i + 1) (μ0 (REC + 8 * i + 4 + 1))
    (sr2lkrt_gadd (sr2lkrt_gadd (sr2lkrt_gv h5) g4 rfl ?_) (sr2lkrt_gk ?_) (by push_cast; ring) ?_)
    (sr2lkrt_gM (b := REC + 8 * i + 4 + 1)
      (sr2lkrt_gadd (sr2lkrt_gv h13) (sr2lkrt_gk ?_) (by push_cast; ring) ?_) (by omega) ?_)
    (by omega) ?_)
  · rw [abs_le]; constructor <;> push_cast <;> omega
  · push_cast; omega
  · rw [abs_le]; constructor <;> push_cast <;> omega
  · push_cast; omega
  · rw [abs_le]; constructor <;> push_cast <;> omega
  · show Function.update σ.mem _ _ _ = _
    rw [Function.update_apply, if_neg (by omega), hrd 1 (by norm_num)]
  refine Stmt.Runs.seq (sr2lkrt_rstore (LPG + 4 * i + 2) (μ0 (REC + 8 * i + 4 + 2))
    (sr2lkrt_gadd (sr2lkrt_gadd (sr2lkrt_gv h5) g4 rfl ?_) (sr2lkrt_gk ?_) (by push_cast; ring) ?_)
    (sr2lkrt_gM (b := REC + 8 * i + 4 + 2)
      (sr2lkrt_gadd (sr2lkrt_gv h13) (sr2lkrt_gk ?_) (by push_cast; ring) ?_) (by omega) ?_)
    (by omega) ?_)
  · rw [abs_le]; constructor <;> push_cast <;> omega
  · push_cast; omega
  · rw [abs_le]; constructor <;> push_cast <;> omega
  · push_cast; omega
  · rw [abs_le]; constructor <;> push_cast <;> omega
  · show Function.update (Function.update σ.mem _ _) _ _ _ = _
    rw [Function.update_apply, if_neg (by omega), Function.update_apply, if_neg (by omega),
      hrd 2 (by norm_num)]
  refine sr2lkrt_rstore (LPG + 4 * i + 3) (APL + μ0 (REC + 8 * i + 4 + 3))
    (sr2lkrt_gadd (sr2lkrt_gadd (sr2lkrt_gv h5) g4 rfl ?_) (sr2lkrt_gk ?_) (by push_cast; ring) ?_)
    (sr2lkrt_gadd (sr2lkrt_gv h6) (sr2lkrt_gM (b := REC + 8 * i + 4 + 3)
      (sr2lkrt_gadd (sr2lkrt_gv h13) (sr2lkrt_gk ?_) (by push_cast; ring) ?_) (by omega) ?_)
      rfl ?_)
    (by omega) (hR _ rfl rfl)
  · rw [abs_le]; constructor <;> push_cast <;> omega
  · push_cast; omega
  · rw [abs_le]; constructor <;> push_cast <;> omega
  · push_cast; omega
  · rw [abs_le]; constructor <;> push_cast <;> omega
  · show Function.update (Function.update (Function.update σ.mem _ _) _ _) _ _ _ = _
    rw [Function.update_apply, if_neg (by omega), Function.update_apply, if_neg (by omega),
      Function.update_apply, if_neg (by omega), hrd 3 (by norm_num)]
  · rw [abs_le]; constructor <;> linarith

/-- `KC` only reads `[KEYS, CNT + nS)`. -/
theorem sr2lkrt_kc_congr (hin : Sr2lkrtGpIn lim μ0 m REC KEYS GOFF CNT LPG APL nS sl kk)
    {i : ℕ} (hi : i ≤ m) {μ μ' : ℕ → ℤ} (h : Sr2lkrtGpKC μ KEYS GOFF CNT nS sl kk i)
    (he : ∀ x, KEYS ≤ x → x < CNT + nS → μ' x = μ x) : Sr2lkrtGpKC μ' KEYS GOFF CNT nS sl kk i := by
  obtain ⟨l1, l2, l3, l4, l5⟩ := hin.lay
  refine ⟨fun i' hi' hs => ?_, fun s hs => ?_⟩
  · have := sr2lkrt_gc_lt (sl := sl) (kk := kk) hi' hs
    have := sr2lkrt_gc_le (sl := sl) (kk := kk) i
    rw [he _ (by omega) (by omega), he _ (by omega) (by omega)]; exact h.1 i' hi' hs
  · rw [he _ (by omega) (by omega)]; exact h.2 s hs

/-- The state after a round. -/
def Sr2lkrtGpPost (μ0 : ℕ → ℤ) (m REC KEYS GOFF CNT LPG APL nS : ℕ) (sl kk : ℕ → ℕ) (i : ℕ)
    (σ' : State) : Prop :=
  (∀ t < 7, σ'.loc t = (sr2lkrtGpA m REC KEYS GOFF CNT LPG APL).getD t 0) ∧ σ'.loc 7 = i ∧
    σ'.loc 8 = sr2lkrtGc sl kk (i + 1) ∧ σ'.loc 9 = sl i ∧ σ'.loc 10 = kk i ∧
    Sr2lkrtGpMem μ0 σ'.mem m REC KEYS GOFF CNT LPG APL nS sl kk (i + 1)

/-- After the branch: the donor stores and the new memory. -/
theorem sr2lkrt_gp_after (hin : Sr2lkrtGpIn lim μ0 m REC KEYS GOFF CNT LPG APL nS sl kk)
    {i : ℕ} (hi : i < m) {σ1 σ2 : State}
    (hl : ∀ t < 7, σ1.loc t = (sr2lkrtGpA m REC KEYS GOFF CNT LPG APL).getD t 0)
    (h7 : σ1.loc 7 = i) (h13 : σ1.loc 13 = ((REC + 8 * i : ℕ) : ℤ))
    (hm : Sr2lkrtGpMem μ0 σ1.mem m REC KEYS GOFF CNT LPG APL nS sl kk i)
    (g8 : σ2.loc 8 = sr2lkrtGc sl kk (i + 1)) (g9 : σ2.loc 9 = sl i) (g10 : σ2.loc 10 = kk i)
    (gl : ∀ t, t ≠ 8 → t ≠ 9 → t ≠ 10 → σ2.loc t = σ1.loc t)
    (gkc : Sr2lkrtGpKC σ2.mem KEYS GOFF CNT nS sl kk (i + 1))
    (gfr : ∀ x, x < KEYS ∨ CNT + nS ≤ x → σ2.mem x = σ1.mem x) :
    sr2lkrtGpLp.Runs lim σ2 (Sr2lkrtGpPost μ0 m REC KEYS GOFF CNT LPG APL nS sl kk i) := by
  obtain ⟨l1, l2, l3, l4, l5⟩ := hin.lay
  have e5 : σ2.loc 5 = LPG := by rw [gl 5 (by omega) (by omega) (by omega), hl 5 (by omega)]; rfl
  have e6 : σ2.loc 6 = APL := by rw [gl 6 (by omega) (by omega) (by omega), hl 6 (by omega)]; rfl
  refine sr2lkrt_gp_lp hin hi e5 e6 (by rw [gl 7 (by omega) (by omega) (by omega), h7])
    (by rw [gl 13 (by omega) (by omega) (by omega), h13]) (fun r hr => ?_) (fun σ3 hl3 hm3 => ?_)
  · rw [gfr _ (Or.inl (by omega)), hm.2.2.2 _ (Or.inl (by omega))]
  have u : ∀ x, (x < LPG + 4 * i ∨ LPG + 4 * i + 4 ≤ x) → σ3.mem x = σ2.mem x := by
    intro x hx; rw [hm3]; simp (disch := (set_option lincert false in omega)) only [sr2lkrt_upd_eq, sr2lkrt_upd_ne]
  refine ⟨fun t ht => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hl3, gl t (by omega) (by omega) (by omega)]; exact hl t ht
  · rw [hl3, gl 7 (by omega) (by omega) (by omega), h7]
  · rw [hl3, g8]
  · rw [hl3, g9]
  · rw [hl3, g10]
  · exact sr2lkrt_kc_congr hin (by omega) gkc fun x a b => u x (Or.inl (by omega))
  · intro i' hi' r hr
    rcases Nat.lt_or_ge i' i with h | h
    · rw [u _ (Or.inl (by omega)), gfr _ (Or.inr (by omega))]; exact hm.2.1 i' h r hr
    · obtain rfl : i' = i := by omega
      rw [hm3]; interval_cases r
      · simp (disch := (set_option lincert false in omega)) only [sr2lkrt_upd_eq, sr2lkrt_upd_ne]
      · simp (disch := (set_option lincert false in omega)) only [sr2lkrt_upd_eq, sr2lkrt_upd_ne]
      · simp (disch := (set_option lincert false in omega)) only [sr2lkrt_upd_eq, sr2lkrt_upd_ne]
  · intro i' hi'
    rcases Nat.lt_or_ge i' i with h | h
    · rw [u _ (Or.inl (by omega)), gfr _ (Or.inr (by omega))]; exact hm.2.2.1 i' h
    · obtain rfl : i' = i := by omega
      rw [hm3]; simp (disch := (set_option lincert false in omega)) only [sr2lkrt_upd_eq, sr2lkrt_upd_ne]
  · intro x hx
    rw [u _ (by omega), gfr _ (by omega)]; exact hm.2.2.2 x hx

/-- Branch and donor stores. -/
theorem sr2lkrt_gp_tail (hin : Sr2lkrtGpIn lim μ0 m REC KEYS GOFF CNT LPG APL nS sl kk)
    {i : ℕ} (hi : i < m) {σ1 : State}
    (hl : ∀ t < 7, σ1.loc t = (sr2lkrtGpA m REC KEYS GOFF CNT LPG APL).getD t 0)
    (h7 : σ1.loc 7 = i) (h8 : σ1.loc 8 = sr2lkrtGc sl kk i)
    (h9 : i = 0 → σ1.loc 9 = -1) (h910 : 0 < i → σ1.loc 9 = sl (i - 1) ∧ σ1.loc 10 = kk (i - 1))
    (h11 : σ1.loc 11 = sl i) (h12 : σ1.loc 12 = kk i) (h13 : σ1.loc 13 = ((REC + 8 * i : ℕ) : ℤ))
    (hm : Sr2lkrtGpMem μ0 σ1.mem m REC KEYS GOFF CNT LPG APL nS sl kk i) :
    (sr2lkrtGpBr ;; sr2lkrtGpLp).Runs lim σ1
      (Sr2lkrtGpPost μ0 m REC KEYS GOFF CNT LPG APL nS sl kk i) := by
  obtain ⟨l1, l2, l3, l4, l5⟩ := hin.lay
  obtain ⟨-, -, hsn, -⟩ := hin.recs i hi
  have gci := sr2lkrt_gc_le (sl := sl) (kk := kk) i
  refine Stmt.Runs.seq ?_
  -- the start case
  have hstart : sr2lkrtSt sl kk i →
      sr2lkrtGpStart.Runs lim σ1 fun σ2 => sr2lkrtGpLp.Runs lim σ2
        (Sr2lkrtGpPost μ0 m REC KEYS GOFF CNT LPG APL nS sl kk i) := by
    intro hst
    have hc : σ1.mem (CNT + sl i) = sr2lkrtGh sl kk (sl i) i := hm.1.2 _ hsn
    refine sr2lkrt_gp_start hin hi (by rw [hl 2 (by omega)]; rfl) (by rw [hl 3 (by omega)]; rfl)
      (by rw [hl 4 (by omega)]; rfl) h7 h8 h11 h12 hc fun σ2 g8 g9 g10 gl gm => ?_
    have gc1 : sr2lkrtGc sl kk (i + 1) = sr2lkrtGc sl kk i + 1 := by
      rw [sr2lkrt_gc_succ, if_pos hst]
    refine sr2lkrt_gp_after hin hi hl h7 h13 hm (by rw [g8, gc1]; push_cast; ring) g9 g10 gl
      ⟨fun i' hi' hs => ?_, fun s hs => ?_⟩ fun x hx => ?_
    · rcases Nat.lt_or_ge i' i with h | h
      · have := sr2lkrt_gc_lt (sl := sl) (kk := kk) h hs
        rw [gm]; simp (disch := (set_option lincert false in omega)) only [sr2lkrt_upd_eq, sr2lkrt_upd_ne]
        exact hm.1.1 i' h hs
      · obtain rfl : i' = i := by omega
        rw [gm]; simp (disch := (set_option lincert false in omega)) only [sr2lkrt_upd_eq, sr2lkrt_upd_ne]
        simp
    · rw [gm, sr2lkrt_gh_succ]; simp only [Function.update_apply]
      by_cases hss : s = sl i
      · subst hss; rw [if_pos rfl, if_pos ⟨hst, rfl⟩]; push_cast; ring
      · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by tauto),
          hm.1.2 s hs]; simp
    · rw [gm]; simp (disch := (set_option lincert false in omega)) only [sr2lkrt_upd_eq, sr2lkrt_upd_ne]
  have hsafe : ∀ a b : ℕ, (v a =' v b).Safe lim σ1 := fun _ _ => ⟨trivial, trivial⟩
  unfold sr2lkrtGpBr
  by_cases c1 : (sl i : ℤ) = σ1.loc 9
  · have hi0 : 0 < i := by
      rcases Nat.eq_zero_or_pos i with h | h
      · rw [h9 h] at c1; omega
      · exact h
    obtain ⟨p9, p10⟩ := h910 hi0
    have hc1 : (v 11 =' v 9).Holds σ1 := by show σ1.loc 11 = σ1.loc 9; rw [h11]; exact c1
    by_cases c2 : (kk i : ℤ) = σ1.loc 10
    · have hc2 : (v 12 =' v 10).Holds σ1 := by show σ1.loc 12 = σ1.loc 10; rw [h12]; exact c2
      have hns : ¬ sr2lkrtSt sl kk i := by
        unfold sr2lkrtSt; push_neg; refine ⟨by omega, ?_, ?_⟩ <;> omega
      refine Stmt.Runs.ite_pos (Stmt.Runs.ite_pos ⟨trivial, ?_⟩ hc2 (hsafe _ _)) hc1 (hsafe _ _)
      show sr2lkrtGpLp.Runs lim σ1 _
      have gc1 : sr2lkrtGc sl kk (i + 1) = sr2lkrtGc sl kk i := by
        rw [sr2lkrt_gc_succ, if_neg hns]; rfl
      refine sr2lkrt_gp_after hin hi hl h7 h13 hm (by rw [h8, gc1]) (by rw [p9]; omega)
        (by rw [p10]; omega) (fun _ _ _ _ => rfl) ⟨fun i' hi' hs => ?_, fun s hs => ?_⟩
        fun _ _ => rfl
      · rcases Nat.lt_or_ge i' i with h | h
        · exact hm.1.1 i' h hs
        · obtain rfl : i' = i := by omega
          exact absurd hs hns
      · rw [sr2lkrt_gh_succ, if_neg (by tauto), hm.1.2 s hs]; rfl
    · have hst : sr2lkrtSt sl kk i := Or.inr (Or.inr (by omega))
      have hc2 : ¬ (v 12 =' v 10).Holds σ1 := by
        show ¬ σ1.loc 12 = σ1.loc 10; rw [h12]; exact c2
      exact Stmt.Runs.ite_pos (Stmt.Runs.ite_neg (hstart hst) hc2 (hsafe _ _)) hc1 (hsafe _ _)
  · have hst : sr2lkrtSt sl kk i := by
      rcases Nat.eq_zero_or_pos i with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl (by have := (h910 h).1; omega))
    have hc1 : ¬ (v 11 =' v 9).Holds σ1 := by show ¬ σ1.loc 11 = σ1.loc 9; rw [h11]; exact c1
    exact Stmt.Runs.ite_neg (hstart hst) hc1 (hsafe _ _)

/-- One round. -/
theorem sr2lkrt_gp_round (hin : Sr2lkrtGpIn lim μ0 m REC KEYS GOFF CNT LPG APL nS sl kk)
    {i : ℕ} (hi : i < m) {σ : State}
    (hl : ∀ t < 7, σ.loc t = (sr2lkrtGpA m REC KEYS GOFF CNT LPG APL).getD t 0)
    (h7 : σ.loc 7 = i) (h8 : σ.loc 8 = sr2lkrtGc sl kk i)
    (h9 : i = 0 → σ.loc 9 = -1) (h910 : 0 < i → σ.loc 9 = sl (i - 1) ∧ σ.loc 10 = kk (i - 1))
    (hm : Sr2lkrtGpMem μ0 σ.mem m REC KEYS GOFF CNT LPG APL nS sl kk i) :
    sr2lkrtGpRound.Runs lim σ (Sr2lkrtGpPost μ0 m REC KEYS GOFF CNT LPG APL nS sl kk i) := by
  obtain ⟨l1, l2, l3, l4, l5⟩ := hin.lay
  have sw := hin.sw
  obtain ⟨r0, r3, -, -⟩ := hin.recs i hi
  have e1 : σ.loc 1 = REC := by rw [hl 1 (by omega)]; rfl
  have m0 : σ.mem (REC + 8 * i) = sl i := by rw [hm.2.2.2 _ (Or.inl (by omega)), r0]
  have m3 : σ.mem (REC + 8 * i + 3) = kk i := by rw [hm.2.2.2 _ (Or.inl (by omega)), r3]
  unfold sr2lkrtGpRound sr2lkrtGpHdr
  refine Stmt.Runs.seq (Stmt.Runs.seq (sr2lkrt_rset ((REC + 8 * i : ℕ) : ℤ)
    (sr2lkrt_gadd (sr2lkrt_gv e1) (sr2lkrt_gmul (z := ((8 * i : ℕ) : ℤ)) (sr2lkrt_gk ?_)
      (sr2lkrt_gv h7) (by push_cast; ring) ?_) (by push_cast; ring) ?_) ?_))
  · push_cast; omega
  · rw [abs_le]; constructor <;> push_cast <;> omega
  · rw [abs_le]; constructor <;> push_cast <;> omega
  refine Stmt.Runs.seq (sr2lkrt_rset (sl i : ℤ)
    (sr2lkrt_gM (b := REC + 8 * i) (sr2lkrt_gv (by simp)) (by omega) m0) ?_)
  refine sr2lkrt_rset (kk i : ℤ)
    (sr2lkrt_gM (b := REC + 8 * i + 3) (sr2lkrt_gadd
      (sr2lkrt_gv (z := ((REC + 8 * i : ℕ) : ℤ)) (by simp)) (sr2lkrt_gk ?_)
      (by push_cast; ring) ?_) (by omega) m3) ?_
  · push_cast; omega
  · rw [abs_le]; constructor <;> push_cast <;> omega
  refine sr2lkrt_gp_tail hin hi (fun t ht => ?_) ?_ ?_ (fun h => ?_) (fun h => ?_) ?_ ?_ ?_ hm
  · simp (disch := (set_option lincert false in omega)) only [sr2lkrt_upd_ne]; exact hl t ht
  · simp (disch := (set_option lincert false in omega)) only [sr2lkrt_upd_ne]; exact h7
  · simp (disch := (set_option lincert false in omega)) only [sr2lkrt_upd_ne]; exact h8
  · simp (disch := (set_option lincert false in omega)) only [sr2lkrt_upd_ne]; exact h9 h
  · simp (disch := (set_option lincert false in omega)) only [sr2lkrt_upd_ne]; exact h910 h
  · simp
  · simp
  · simp

/-- **The group pass.** -/
theorem sr2lkrtGp_meets {P : Program} {p d : ℕ} (hp : P[p]? = some sr2lkrtGpBody)
    (hin : Sr2lkrtGpIn lim μ0 m REC KEYS GOFF CNT LPG APL nS sl kk) :
    Meets lim P p d (sr2lkrtGpA m REC KEYS GOFF CNT LPG APL) μ0 (sr2lkrtGpT m) fun r μ' =>
      r = (sr2lkrtGc sl kk m : ℤ) ∧
        Sr2lkrtGpMem μ0 μ' m REC KEYS GOFF CNT LPG APL nS sl kk m ∧
        μ' (GOFF + sr2lkrtGc sl kk m) = m := by
  obtain ⟨l1, l2, l3, l4, l5⟩ := hin.lay
  have sw := hin.sw
  have hmw : (m : ℤ) ≤ lim.word := by push_cast; omega
  have hb : sr2lkrtGpRound.blockCost = 98 := by
    simp [sr2lkrtGpRound, sr2lkrtGpHdr, sr2lkrtGpBr, sr2lkrtGpStart, sr2lkrtGpLp, Expr.cost,
      Cond.cost]
  refine Meets.of_body hp ?_
  unfold sr2lkrtGpBody
  let I : ℕ → State → Prop := fun i σ =>
    (∀ t < 7, σ.loc t = (sr2lkrtGpA m REC KEYS GOFF CNT LPG APL).getD t 0) ∧
      σ.loc 8 = sr2lkrtGc sl kk i ∧ (i = 0 → σ.loc 9 = -1) ∧
      (0 < i → σ.loc 9 = sl (i - 1) ∧ σ.loc 10 = kk (i - 1)) ∧
      Sr2lkrtGpMem μ0 σ.mem m REC KEYS GOFF CNT LPG APL nS sl kk i
  refine Ends.setThen ?_ (by simp [Expr.Safe] <;> omega) (by simp [Expr.cost, sr2lkrtGpT])
  refine Ends.setThen ?_ (by simp [Expr.Safe, Expr.val, Op.eval] <;> omega)
    (by simp [Expr.cost, sr2lkrtGpT] <;> omega)
  refine Ends.setThen ?_ (by simp [Expr.Safe] <;> omega)
    (by simp [Expr.cost, sr2lkrtGpT] <;> omega)
  refine Ends.next (106 * m + 6)
    (Ends.forVar I m (fun _ => 98) ?start ?round ?done ?bound hmw
      (by simp only [Expr.cost, Finset.sum_const, Finset.card_range, smul_eq_mul]; omega))
    (by simp [Expr.cost, sr2lkrtGpT]; omega)
  case start =>
    refine ⟨fun t ht => ?_, by simp [sr2lkrtGc, sr2lkrtCnt], fun _ => by simp [Expr.val, Op.eval],
      fun h => absurd h (by omega), ⟨fun i' h => absurd h (by omega), fun s hs => ?_⟩,
      fun i' h => absurd h (by omega), fun i' h => absurd h (by omega), fun x _ => rfl⟩
    · simp (disch := (set_option lincert false in omega)) only [sr2lkrt_upd_ne]; rfl
    · show μ0 (CNT + s) = _
      rw [hin.cnt0 s hs]; simp [sr2lkrtGh, sr2lkrtCnt]
  case bound =>
    rintro j σ - - ⟨hl, -⟩
    exact ⟨trivial, by show σ.loc 0 = m; rw [hl 0 (by omega)]; rfl⟩
  case round =>
    rintro j σ hj h7 ⟨hl, h8, h9, h910, hm⟩
    refine Ends.block ((sr2lkrt_gp_round hin hj hl h7 h8 h9 h910 hm).mono ?_) (le_of_eq hb)
    rintro σ' ⟨pl, p7, p8, p9, p10, pm⟩
    refine ⟨p7, fun t ht => ?_, ?_, fun h => absurd h (by omega), fun _ => ?_, pm⟩
    · simp (disch := (set_option lincert false in omega)) only [sr2lkrt_upd_ne]; exact pl t ht
    · simp (disch := (set_option lincert false in omega)) only [sr2lkrt_upd_ne]; exact p8
    · simp (disch := (set_option lincert false in omega)) only [sr2lkrt_upd_ne, Nat.add_sub_cancel]; exact ⟨p9, p10⟩
  case done =>
    rintro σ - ⟨hl, h8, -, -, hm⟩
    have gcm := sr2lkrt_gc_le (sl := sl) (kk := kk) m
    have e0 : σ.loc 0 = m := by rw [hl 0 (by omega)]; rfl
    have e3 : σ.loc 3 = GOFF := by rw [hl 3 (by omega)]; rfl
    refine Ends.block (Stmt.Runs.seq (sr2lkrt_rstore (GOFF + sr2lkrtGc sl kk m) m
      (sr2lkrt_gadd (sr2lkrt_gv e3) (sr2lkrt_gv h8) (by push_cast; ring) ?_) (sr2lkrt_gv e0)
      (by omega) (sr2lkrt_rset (sr2lkrtGc sl kk m : ℤ) (sr2lkrt_gv h8) ?_)))
      (by simp [Expr.cost, sr2lkrtGpT]; omega)
    · rw [abs_le]; constructor <;> push_cast <;> omega
    refine ⟨by simp, ⟨⟨fun i' hi' hs => ?_, fun s hs => ?_⟩, fun i' hi' r hr => ?_,
      fun i' hi' => ?_, fun x hx => ?_⟩, by simp⟩
    · have := sr2lkrt_gc_lt (sl := sl) (kk := kk) hi' hs
      have := sr2lkrt_gc_le (sl := sl) (kk := kk) i'
      show Function.update σ.mem _ _ _ = _ ∧ Function.update σ.mem _ _ _ = _
      simp (disch := (set_option lincert false in omega)) only [sr2lkrt_upd_eq, sr2lkrt_upd_ne]
      exact hm.1.1 i' hi' hs
    · show Function.update σ.mem _ _ _ = _
      simp (disch := (set_option lincert false in omega)) only [sr2lkrt_upd_eq, sr2lkrt_upd_ne]
      exact hm.1.2 s hs
    · show Function.update σ.mem _ _ _ = _
      simp (disch := (set_option lincert false in omega)) only [sr2lkrt_upd_eq, sr2lkrt_upd_ne]
      exact hm.2.1 i' hi' r hr
    · show Function.update σ.mem _ _ _ = _
      simp (disch := (set_option lincert false in omega)) only [sr2lkrt_upd_eq, sr2lkrt_upd_ne]
      exact hm.2.2.1 i' hi'
    · show Function.update σ.mem _ _ _ = _
      simp (disch := (set_option lincert false in omega)) only [sr2lkrt_upd_eq, sr2lkrt_upd_ne]
      exact hm.2.2.2 x hx

end scan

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
# Shared-rows 2.8532298: kind RAM library, the donor records of a labelled frame
(`ModSr2LayKindRamLibTupsRw`)

Prefix `sr2lkrt`. For a labelling `lab : Sr2lvtLab`, the **global slot** of an edge is
`sr2lkrtSlot lab x = SB τ + ρ·cJ τ + j'` (`τ, ρ, j'` its labels, `SB` the prefix sums of
`cR·cJ`); the record of an edge `x` and a donor key `l` is
`sr2lkrtRw … x l = [slot x, 0, 0, (l − ξ_D + ξ_P).val, v', j, l, a]`. Proved: slots decode
(`sr2lkrt_slot_inj`), records are injective on the donor pairs (`sr2lkrt_rw_inj`).
-/

namespace APSPResearch.Modular.SharedRows

open Finset

variable {numR numI numJ w nP : ℕ}

/-- Slot base of tuple `τ`: `Σ_{τ' < τ} cR τ' · cJ τ'`. -/
def sr2lkrtSB (lab : Sr2lvtLab numR numJ nP) (τ : ℕ) : ℕ :=
  ∑ τ' ∈ range τ, lab.cR τ' * lab.cJ τ'

theorem sr2lkrtSB_succ (lab : Sr2lvtLab numR numJ nP) (τ : ℕ) :
    sr2lkrtSB lab (τ + 1) = sr2lkrtSB lab τ + lab.cR τ * lab.cJ τ := sum_range_succ _ _

theorem sr2lkrtSB_mono (lab : Sr2lvtLab numR numJ nP) {τ τ' : ℕ} (h : τ ≤ τ') :
    sr2lkrtSB lab τ ≤ sr2lkrtSB lab τ' :=
  sum_le_sum_of_subset (by intro x hx; simp at hx ⊢; omega)

/-- The global slot of `(τ, ρ, j')`. -/
def sr2lkrtSl (lab : Sr2lvtLab numR numJ nP) (τ ρ j' : ℕ) : ℕ :=
  sr2lkrtSB lab τ + ρ * lab.cJ τ + j'

theorem sr2lkrt_sl_lt (lab : Sr2lvtLab numR numJ nP) {τ ρ j' : ℕ} (hρ : ρ < lab.cR τ)
    (hj : j' < lab.cJ τ) : sr2lkrtSl lab τ ρ j' < sr2lkrtSB lab (τ + 1) := by
  rw [sr2lkrtSB_succ]; unfold sr2lkrtSl
  have : ρ * lab.cJ τ + j' < lab.cR τ * lab.cJ τ := by
    calc ρ * lab.cJ τ + j' < ρ * lab.cJ τ + lab.cJ τ := by omega
      _ = (ρ + 1) * lab.cJ τ := by ring
      _ ≤ lab.cR τ * lab.cJ τ := Nat.mul_le_mul_right _ hρ
  omega

/-- **Slots decode.** -/
theorem sr2lkrt_slot_inj (lab : Sr2lvtLab numR numJ nP) {τ ρ j' τ₂ ρ₂ j₂ : ℕ}
    (hρ : ρ < lab.cR τ) (hj : j' < lab.cJ τ) (hρ₂ : ρ₂ < lab.cR τ₂) (hj₂ : j₂ < lab.cJ τ₂)
    (h : sr2lkrtSl lab τ ρ j' = sr2lkrtSl lab τ₂ ρ₂ j₂) : τ = τ₂ ∧ ρ = ρ₂ ∧ j' = j₂ := by
  have hlt := sr2lkrt_sl_lt lab hρ hj
  have hlt₂ := sr2lkrt_sl_lt lab hρ₂ hj₂
  have hτ : τ = τ₂ := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h1 | h1
    · have := sr2lkrtSB_mono lab (show τ + 1 ≤ τ₂ by omega)
      unfold sr2lkrtSl at h hlt hlt₂; omega
    · have := sr2lkrtSB_mono lab (show τ₂ + 1 ≤ τ by omega)
      unfold sr2lkrtSl at h hlt hlt₂; omega
  subst hτ
  unfold sr2lkrtSl at h
  have h' : ρ * lab.cJ τ + j' = ρ₂ * lab.cJ τ + j₂ := by omega
  have hρe : ρ = ρ₂ := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h1 | h1
    · have : (ρ + 1) * lab.cJ τ ≤ ρ₂ * lab.cJ τ := Nat.mul_le_mul_right _ h1
      rw [add_mul, one_mul] at this; omega
    · have : (ρ₂ + 1) * lab.cJ τ ≤ ρ * lab.cJ τ := Nat.mul_le_mul_right _ h1
      rw [add_mul, one_mul] at this; omega
  subst hρe
  exact ⟨rfl, rfl, by omega⟩

/-- The global slot of an edge. -/
def sr2lkrtSlot (lab : Sr2lvtLab numR numJ nP) (x : Sr2lcEdge numR numJ nP) : ℕ :=
  sr2lkrtSl lab (lab.etup x) (lab.erow x) (lab.ename x)

/-- The record of edge `x` and donor key `l`. -/
def sr2lkrtRw (π : Fin numJ → Fin nP) (F : Sr2lcFrame numR numJ nP) (ξ : ℕ → ZMod (2 ^ w))
    (lab : Sr2lvtLab numR numJ nP) (x : Sr2lcEdge numR numJ nP) (l : ZMod (2 ^ w)) : List ℤ :=
  [(sr2lkrtSlot lab x : ℤ), 0, 0, ((sr2lvtSh π F ξ x l).val : ℤ), (x.1.val : ℤ),
    (x.2.1.val : ℤ), (l.val : ℤ), (x.2.2.2.val : ℤ)]

/-- The donor pairs `(edge, donor key)`. -/
def sr2lkrtPairs (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nP)
    (F : Sr2lcFrame numR numJ nP) : Finset (Sr2lcEdge numR numJ nP × ZMod (2 ^ w)) :=
  (sr2lcEdges inst π F ×ˢ univ).filter fun q => q.2 ∈ inst.L q.1.1 q.1.2.1

theorem sr2lkrt_mem_pairs {inst : SrListInst numR numI numJ w} {π : Fin numJ → Fin nP}
    {F : Sr2lcFrame numR numJ nP} {q : Sr2lcEdge numR numJ nP × ZMod (2 ^ w)} :
    q ∈ sr2lkrtPairs inst π F ↔ q.1 ∈ sr2lcEdges inst π F ∧ q.2 ∈ inst.L q.1.1 q.1.2.1 := by
  simp [sr2lkrtPairs]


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
# Shared-rows 2.8532298: kind RAM library, the donor CSR of a tuple from the sorted records
(`ModSr2LayKindRamLibTupsAtL`)

Prefix `sr2lkrt`. The sorted donor pairs `PL` (records `sr2lkrtRw`) have keys
`sr2lkrtZs … PL j = slot·W + key` (`W = 2^w`), monotone. With the group pass output (global
`KEYS`, `GOFF`, `LP`, `LOFFG`, bundled in `Sr2lkrtGlob`), the child donor lists of tuple `τ` are
the groups of the slots `SB τ + ρ·cJ + j'`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

variable {numR numI numJ w nP : ℕ}

/-- Sort key of a donor pair. -/
def sr2lkrtZq (π : Fin numJ → Fin nP) (F : Sr2lcFrame numR numJ nP) (ξ : ℕ → ZMod (2 ^ w))
    (lab : Sr2lvtLab numR numJ nP) (q : Sr2lcEdge numR numJ nP × ZMod (2 ^ w)) : ℤ :=
  (sr2lkrtSlot lab q.1 : ℤ) * ((2 ^ w : ℕ) : ℤ) + ((sr2lvtSh π F ξ q.1 q.2).val : ℤ)

/-- Sort keys of a pair list. -/
def sr2lkrtZs (π : Fin numJ → Fin nP) (F : Sr2lcFrame numR numJ nP) (ξ : ℕ → ZMod (2 ^ w))
    (lab : Sr2lvtLab numR numJ nP) (PL : List (Sr2lcEdge numR numJ nP × ZMod (2 ^ w))) (j : ℕ) :
    ℤ := (PL.map (sr2lkrtZq π F ξ lab)).getD j 0

theorem sr2lkrt_zs_get {π : Fin numJ → Fin nP} {F : Sr2lcFrame numR numJ nP}
    {ξ : ℕ → ZMod (2 ^ w)} {lab : Sr2lvtLab numR numJ nP}
    {PL : List (Sr2lcEdge numR numJ nP × ZMod (2 ^ w))} {j : ℕ} (hj : j < PL.length) :
    sr2lkrtZs π F ξ lab PL j = sr2lkrtZq π F ξ lab PL[j] := by
  simp [sr2lkrtZs, List.getD_eq_getElem?_getD, hj]

/-- `s'·W ≤ s·W + k < (s' + 1)·W` with `0 ≤ k < W` iff `s = s'`. -/
theorem sr2lkrt_slot_bounds {W : ℤ} (hW : 0 < W) {s s' : ℕ} {k : ℤ} (hk : 0 ≤ k ∧ k < W) :
    ((s' : ℤ) * W ≤ (s : ℤ) * W + k ∧ (s : ℤ) * W + k < ((s' : ℤ) + 1) * W) ↔ s = s' := by
  constructor
  · rintro ⟨h1, h2⟩
    have a : (s' : ℤ) < s + 1 := by
      by_contra hc; push_neg at hc
      have := mul_le_mul_of_nonneg_right hc hW.le; nlinarith
    have b : (s : ℤ) < s' + 1 := by
      by_contra hc; push_neg at hc
      have := mul_le_mul_of_nonneg_right hc hW.le; nlinarith
    omega
  · rintro rfl; constructor <;> nlinarith

theorem sr2lkrt_val_lt (l : ZMod (2 ^ w)) : (l.val : ℤ) < ((2 ^ w : ℕ) : ℤ) := by
  exact_mod_cast ZMod.val_lt l

/-- The global data written by the pass. -/
structure Sr2lkrtGlob (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nP)
    (F : Sr2lcFrame numR numJ nP) (ξ : ℕ → ZMod (2 ^ w)) (lab : Sr2lvtLab numR numJ nP)
    (PL : List (Sr2lcEdge numR numJ nP × ZMod (2 ^ w))) (μ : ℕ → ℤ)
    (KEYS GOFF LPG APL LOFFG : ℕ) : Prop where
  nodup : PL.Nodup
  set : PL.toFinset = sr2lkrtPairs inst π F
  mono : Sr2lkrtMono (sr2lkrtZs π F ξ lab PL) PL.length
  keys : ∀ g < (sr2lkrtD (sr2lkrtZs π F ξ lab PL) PL.length).card,
    μ (KEYS + g) = sr2lkrtZl (sr2lkrtZs π F ξ lab PL) PL.length g % ((2 ^ w : ℕ) : ℤ)
  goff : ∀ g < (sr2lkrtD (sr2lkrtZs π F ξ lab PL) PL.length).card,
    μ (GOFF + g) = (sr2lkrtLtCnt (sr2lkrtZs π F ξ lab PL) PL.length
      (sr2lkrtZl (sr2lkrtZs π F ξ lab PL) PL.length g) : ℤ) ∧
    μ (GOFF + g + 1) = (sr2lkrtLeCnt (sr2lkrtZs π F ξ lab PL) PL.length
      (sr2lkrtZl (sr2lkrtZs π F ξ lab PL) PL.length g) : ℤ)
  lpg : ∀ i (hi : i < PL.length), μ (LPG + 4 * i) = ((PL[i]).1.1.val : ℤ) ∧
    μ (LPG + 4 * i + 1) = ((PL[i]).1.2.1.val : ℤ) ∧ μ (LPG + 4 * i + 2) = ((PL[i]).2.val : ℤ) ∧
    μ (LPG + 4 * i + 3) = ((APL + (PL[i]).1.2.2.2.val : ℕ) : ℤ)
  apl : ∀ a < nP, μ (APL + a) = ((a + 1 : ℕ) : ℤ)
  loffg : ∀ s ≤ sr2lkrtSB lab lab.nT, μ (LOFFG + s) =
    (((sr2lkrtD (sr2lkrtZs π F ξ lab PL) PL.length).filter
      (· < (s : ℤ) * ((2 ^ w : ℕ) : ℤ))).card : ℤ)

section

variable {inst : SrListInst numR numI numJ w} {π : Fin numJ → Fin nP}
  {F : Sr2lcFrame numR numJ nP} {ξ : ℕ → ZMod (2 ^ w)} {lab : Sr2lvtLab numR numJ nP}
  {PL : List (Sr2lcEdge numR numJ nP × ZMod (2 ^ w))}

theorem sr2lkrt_pl_mem (hG : PL.toFinset = sr2lkrtPairs inst π F)
    {q : Sr2lcEdge numR numJ nP × ZMod (2 ^ w)} :
    q ∈ PL ↔ q.1 ∈ sr2lcEdges inst π F ∧ q.2 ∈ inst.L q.1.1 q.1.2.1 := by
  rw [← sr2lkrt_mem_pairs, ← hG, List.mem_toFinset]

/-- **Group `g` lies below `t`** iff it is below the offset of `t`. -/
theorem sr2lkrt_grp_slot {g : ℕ}
    (hg : g < (sr2lkrtD (sr2lkrtZs π F ξ lab PL) PL.length).card) (t : ℤ) :
    sr2lkrtZl (sr2lkrtZs π F ξ lab PL) PL.length g < t ↔
      g < ((sr2lkrtD (sr2lkrtZs π F ξ lab PL) PL.length).filter (· < t)).card := by
  rw [sr2lkrt_D_filter_card]
  exact sr2lkrt_lt_iff_cnt sr2lkrt_zl_mono t hg

/-- A key in the slot range of `s` belongs to an edge of slot `s`. -/
theorem sr2lkrt_zs_slot {j : ℕ} (hj : j < PL.length) {s : ℕ}
    (h1 : (s : ℤ) * ((2 ^ w : ℕ) : ℤ) ≤ sr2lkrtZs π F ξ lab PL j)
    (h2 : sr2lkrtZs π F ξ lab PL j < ((s : ℤ) + 1) * ((2 ^ w : ℕ) : ℤ)) :
    sr2lkrtSlot lab (PL[j]).1 = s := by
  rw [sr2lkrt_zs_get hj] at h1 h2
  unfold sr2lkrtZq at h1 h2
  have hW : (0 : ℤ) < ((2 ^ w : ℕ) : ℤ) := by positivity
  exact (sr2lkrt_slot_bounds hW ⟨Int.natCast_nonneg _, sr2lkrt_val_lt _⟩).1 ⟨h1, h2⟩

/-- The slot of a labelled edge decodes to its labels. -/
theorem sr2lkrt_slot_labels (hlab : Sr2lvtLabOK inst π F lab) {x : Sr2lcEdge numR numJ nP}
    (hx : x ∈ sr2lcEdges inst π F) {τ ρ j' : ℕ} (hρ : ρ < lab.cR τ) (hj : j' < lab.cJ τ)
    (h : sr2lkrtSlot lab x = sr2lkrtSl lab τ ρ j') :
    lab.etup x = τ ∧ lab.erow x = ρ ∧ lab.ename x = j' ∧ x.2.2.1 = lab.vOf τ ρ := by
  obtain ⟨-, hr, hn, hv, -⟩ := hlab x hx
  obtain ⟨e1, e2, e3⟩ := sr2lkrt_slot_inj lab hr hn hρ hj h
  exact ⟨e1, e2, e3, by rw [← hv, e1, e2]⟩


/-- **Donor keys of a slot.** -/
theorem sr2lkrt_L_mem_iff (hlab : Sr2lvtLabOK inst π F lab)
    (hG : PL.toFinset = sr2lkrtPairs inst π F) {τ ρ j' : ℕ} (hρ : ρ < lab.cR τ)
    (hj : j' < lab.cJ τ) (l : ZMod (2 ^ w)) :
    l ∈ sr2lvtL inst π F ξ lab τ ρ j' ↔
      ∃ g < (sr2lkrtD (sr2lkrtZs π F ξ lab PL) PL.length).card,
        sr2lkrtZl (sr2lkrtZs π F ξ lab PL) PL.length g =
          (sr2lkrtSl lab τ ρ j' : ℤ) * ((2 ^ w : ℕ) : ℤ) + (l.val : ℤ) := by
  constructor
  · intro hl
    simp only [sr2lvtL, mem_biUnion, mem_image, sr2lvtAt, mem_filter] at hl
    obtain ⟨x, ⟨hx, e1, e2, e3⟩, l0, hl0, rfl⟩ := hl
    obtain ⟨i, hi, hPi⟩ := List.mem_iff_getElem.1 ((sr2lkrt_pl_mem hG (q := (x, l0))).2 ⟨hx, hl0⟩)
    obtain ⟨g, hg, hzg⟩ := sr2lkrt_zl_surj (z := sr2lkrtZs π F ξ lab PL) (m := PL.length)
      (sr2lkrt_mem_D.2 ⟨i, hi, rfl⟩)
    refine ⟨g, hg, ?_⟩
    rw [hzg, sr2lkrt_zs_get hi, hPi]
    simp only [sr2lkrtZq, sr2lkrtSlot, e1, e2, e3]
  · rintro ⟨g, hg, hzg⟩
    obtain ⟨i, hi, hzi⟩ := sr2lkrt_mem_D.1 (sr2lkrt_zl_mem hg)
    have hW : (0 : ℤ) < ((2 ^ w : ℕ) : ℤ) := by positivity
    have hlv := sr2lkrt_val_lt l
    have hsl : sr2lkrtSlot lab (PL[i]).1 = sr2lkrtSl lab τ ρ j' :=
      sr2lkrt_zs_slot hi (by rw [hzi, hzg]; nlinarith [Int.natCast_nonneg l.val])
        (by rw [hzi, hzg]; nlinarith)
    have hmem := (sr2lkrt_pl_mem hG).1 (List.getElem_mem hi)
    obtain ⟨e1, e2, e3, -⟩ := sr2lkrt_slot_labels hlab hmem.1 hρ hj hsl
    simp only [sr2lvtL, mem_biUnion, mem_image, sr2lvtAt, mem_filter]
    refine ⟨(PL[i]).1, ⟨hmem.1, e1, e2, e3⟩, (PL[i]).2, hmem.2, ?_⟩
    have hz := hzi.trans hzg
    rw [sr2lkrt_zs_get hi] at hz
    unfold sr2lkrtZq at hz
    rw [hsl] at hz
    exact ZMod.val_injective _ (by exact_mod_cast (by linarith : ((sr2lvtSh π F ξ (PL[i]).1 (PL[i]).2).val : ℤ) = l.val))

/-- The key of a group in slot `s`. -/
theorem sr2lkrt_zl_emod {g : ℕ} {s : ℕ}
    (h1 : (s : ℤ) * ((2 ^ w : ℕ) : ℤ) ≤ sr2lkrtZl (sr2lkrtZs π F ξ lab PL) PL.length g)
    (h2 : sr2lkrtZl (sr2lkrtZs π F ξ lab PL) PL.length g < ((s : ℤ) + 1) * ((2 ^ w : ℕ) : ℤ)) :
    sr2lkrtZl (sr2lkrtZs π F ξ lab PL) PL.length g % ((2 ^ w : ℕ) : ℤ) =
      sr2lkrtZl (sr2lkrtZs π F ξ lab PL) PL.length g - (s : ℤ) * ((2 ^ w : ℕ) : ℤ) := by
  set u := sr2lkrtZl (sr2lkrtZs π F ξ lab PL) PL.length g
  have h0 : 0 ≤ u - (s : ℤ) * ((2 ^ w : ℕ) : ℤ) := by linarith
  have h3 : u - (s : ℤ) * ((2 ^ w : ℕ) : ℤ) < ((2 ^ w : ℕ) : ℤ) := by linarith
  conv_lhs => rw [show u = (u - (s : ℤ) * ((2 ^ w : ℕ) : ℤ)) + (s : ℤ) * ((2 ^ w : ℕ) : ℤ) by ring]
  rw [Int.add_mul_emod_self_right, Int.emod_eq_of_lt h0 h3]

/-- At most `2^w` groups per slot. -/
theorem sr2lkrt_slot_card (z : ℕ → ℤ) (m s : ℕ) :
    ((sr2lkrtD z m).filter (· < ((s : ℤ) + 1) * ((2 ^ w : ℕ) : ℤ))).card -
      ((sr2lkrtD z m).filter (· < (s : ℤ) * ((2 ^ w : ℕ) : ℤ))).card ≤ 2 ^ w := by
  set D := sr2lkrtD z m
  set a : ℤ := (s : ℤ) * ((2 ^ w : ℕ) : ℤ)
  set b : ℤ := ((s : ℤ) + 1) * ((2 ^ w : ℕ) : ℤ)
  have hab : b = a + ((2 ^ w : ℕ) : ℤ) := by simp only [a, b]; ring
  have hsplit : D.filter (· < b) = D.filter (· < a) ∪ (D.filter (· < b)).filter (a ≤ ·) := by
    ext u; simp only [mem_union, mem_filter]
    constructor
    · rintro ⟨hu, hb⟩
      by_cases h : u < a
      · exact Or.inl ⟨hu, h⟩
      · exact Or.inr ⟨⟨hu, hb⟩, by omega⟩
    · rintro (⟨hu, h⟩ | ⟨⟨hu, h⟩, -⟩)
      · have : (0 : ℤ) ≤ ((2 ^ w : ℕ) : ℤ) := by positivity
        exact ⟨hu, by rw [hab]; linarith⟩
      · exact ⟨hu, h⟩
  have hc := card_union_le (D.filter (· < a)) ((D.filter (· < b)).filter (a ≤ ·))
  rw [← hsplit] at hc
  have hsub : (D.filter (· < b)).filter (a ≤ ·) ⊆ Ico a b := by
    intro u hu; simp only [mem_filter, mem_Ico] at hu ⊢; exact ⟨hu.2, hu.1.2⟩
  have h2 := card_le_card hsub
  rw [Int.card_Ico, show b - a = ((2 ^ w : ℕ) : ℤ) by rw [hab]; ring,
    Int.toNat_natCast] at h2
  omega

end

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
# Shared-rows 2.8532298: kind RAM library, the donor preimages of a group
(`ModSr2LayKindRamLibTupsAtP`)

Prefix `sr2lkrt`. `sr2lkrt_lp_group`: the records of group `g` (slot `s = SB τ + ρ·cJ + j'`)
are the sorted pairs at `[#{z < zl g}, #{z ≤ zl g})`; their preimage words in `LP` form the
`Sr2TupAt` donor preimage list of the child record (`(v', j, l)` distinct, the set is
`lPre ρ j' l`, the receiving pool word is `APL + a` with `rp τ (v', j) = some a`).
-/

namespace APSPResearch.Modular.SharedRows

open Finset

variable {numR numI numJ w nP : ℕ}
  {inst : SrListInst numR numI numJ w} {π : Fin numJ → Fin nP}
  {F : Sr2lcFrame numR numJ nP} {ξ : ℕ → ZMod (2 ^ w)} {lab : Sr2lvtLab numR numJ nP}
  {PL : List (Sr2lcEdge numR numJ nP × ZMod (2 ^ w))}

theorem sr2lkrt_ltcnt_le (z : ℕ → ℤ) (m : ℕ) (u : ℤ) :
    sr2lkrtLtCnt z m u ≤ sr2lkrtLeCnt z m u :=
  card_le_card fun j hj => by simp only [mem_filter] at hj ⊢; exact ⟨hj.1, hj.2.le⟩

theorem sr2lkrt_lecnt_le (z : ℕ → ℤ) (m : ℕ) (u : ℤ) : sr2lkrtLeCnt z m u ≤ m := by
  unfold sr2lkrtLeCnt; exact (card_filter_le _ _).trans (by simp)

set_option maxHeartbeats 4000000 in
/-- **The donor preimages of a group.** -/
theorem sr2lkrt_lp_group {μ : ℕ → ℤ} {KEYS GOFF LPG APL LOFFG : ℕ}
    (glob : Sr2lkrtGlob inst π F ξ lab PL μ KEYS GOFF LPG APL LOFFG)
    (hlab : Sr2lvtLabOK inst π F lab) (hrp : Sr2lvtRpOK inst π F lab) {τ ρ j' : ℕ}
    (hρ : ρ < lab.cR τ) (hj' : j' < lab.cJ τ) {g : ℕ}
    (hg : g < (sr2lkrtD (sr2lkrtZs π F ξ lab PL) PL.length).card)
    (h1 : (sr2lkrtSl lab τ ρ j' : ℤ) * ((2 ^ w : ℕ) : ℤ) ≤
      sr2lkrtZl (sr2lkrtZs π F ξ lab PL) PL.length g)
    (h2 : sr2lkrtZl (sr2lkrtZs π F ξ lab PL) PL.length g <
      ((sr2lkrtSl lab τ ρ j' : ℤ) + 1) * ((2 ^ w : ℕ) : ℤ)) :
    ∃ (l : ZMod (2 ^ w)) (lst : List ((Fin numR × Fin numJ × ZMod (2 ^ w)) × ℕ)),
      μ (KEYS + g) = (l.val : ℤ) ∧ (lst.map Prod.fst).Nodup ∧
      (lst.map Prod.fst).toFinset =
        (sr2lvtLPre inst π F ξ lab τ ρ j' l).image (fun q => (q.1, q.2.1, q.2.2.1)) ∧
      lst.length = sr2lkrtLeCnt (sr2lkrtZs π F ξ lab PL) PL.length
          (sr2lkrtZl (sr2lkrtZs π F ξ lab PL) PL.length g) -
        sr2lkrtLtCnt (sr2lkrtZs π F ξ lab PL) PL.length
          (sr2lkrtZl (sr2lkrtZs π F ξ lab PL) PL.length g) ∧
      Sr2PreSeg μ LPG 4 (sr2lkrtLtCnt (sr2lkrtZs π F ξ lab PL) PL.length
          (sr2lkrtZl (sr2lkrtZs π F ξ lab PL) PL.length g))
        (lst.map fun q => [(q.1.1.val : ℤ), (q.1.2.1.val : ℤ), (q.1.2.2.val : ℤ), (q.2 : ℤ)]) ∧
      ∀ q ∈ lst, ∃ a : Fin nP, q.2 = APL + a.val ∧ lab.rp τ (q.1.1, q.1.2.1) = some a ∧
        μ (APL + a.val) = ((a.val + 1 : ℕ) : ℤ) := by
  set Z := sr2lkrtZs π F ξ lab PL with hZ
  set m := PL.length with hm
  set u := sr2lkrtZl Z m g with hu
  set s := sr2lkrtSl lab τ ρ j' with hs
  set Lt := sr2lkrtLtCnt Z m u with hLt
  set Le := sr2lkrtLeCnt Z m u with hLe
  have hLL : Lt ≤ Le := sr2lkrt_ltcnt_le Z m u
  have hLm : Le ≤ m := sr2lkrt_lecnt_le Z m u
  have hidx : ∀ j < m, Z j = u ↔ Lt ≤ j ∧ j < Le := by
    intro j hj
    rw [← sr2lkrt_le_iff_cnt glob.mono u hj, ← not_lt, ← sr2lkrt_lt_iff_cnt glob.mono u hj]
    constructor
    · intro h; exact ⟨fun hc => lt_irrefl u (lt_of_eq_of_lt h.symm hc), h.le⟩
    · rintro ⟨a, b⟩; push_neg at a; exact le_antisymm b a
  -- facts of a record of the group
  have hfact : ∀ j (hj : j < m), Z j = u →
      (PL[j]).1 ∈ sr2lcEdges inst π F ∧ (PL[j]).2 ∈ inst.L (PL[j]).1.1 (PL[j]).1.2.1 ∧
      lab.etup (PL[j]).1 = τ ∧ lab.erow (PL[j]).1 = ρ ∧ lab.ename (PL[j]).1 = j' ∧
      (PL[j]).1.2.2.1 = lab.vOf τ ρ ∧
      ((sr2lvtSh π F ξ (PL[j]).1 (PL[j]).2).val : ℤ) = u - (s : ℤ) * ((2 ^ w : ℕ) : ℤ) := by
    intro j hj hzj
    have hsl : sr2lkrtSlot lab (PL[j]).1 = s :=
      sr2lkrt_zs_slot hj (le_of_le_of_eq h1 hzj.symm) (lt_of_eq_of_lt hzj h2)
    have hmem := (sr2lkrt_pl_mem glob.set).1 (List.getElem_mem hj)
    obtain ⟨e1, e2, e3, e4⟩ := sr2lkrt_slot_labels hlab hmem.1 hρ hj' hsl
    refine ⟨hmem.1, hmem.2, e1, e2, e3, e4, ?_⟩
    have := (sr2lkrt_zs_get hj).symm.trans hzj
    unfold sr2lkrtZq at this
    rw [hsl] at this
    linarith
  obtain ⟨i0, hi0, hzi0⟩ := sr2lkrt_mem_D.1 (sr2lkrt_zl_mem hg)
  set l := sr2lvtSh π F ξ (PL[i0]).1 (PL[i0]).2 with hl
  have hf0 := hfact i0 hi0 hzi0
  have hshl : ∀ j (hj : j < m), Z j = u → sr2lvtSh π F ξ (PL[j]).1 (PL[j]).2 = l := by
    intro j hj hzj
    exact ZMod.val_injective _ (by
      have := (hfact j hj hzj).2.2.2.2.2.2; have h0 := hf0.2.2.2.2.2.2; exact_mod_cast this.trans h0.symm)
  -- the sublist of the group
  set sl := (PL.drop Lt).take (Le - Lt) with hsl
  have hsllen : sl.length = Le - Lt := by simp [hsl, List.length_take, List.length_drop]; omega
  have hslget : ∀ c (hc : c < sl.length), sl[c] = PL[Lt + c]'(by omega) := by
    intro c hc; simp [hsl, List.getElem_take, List.getElem_drop]
  have hslmem : ∀ q, q ∈ sl ↔ ∃ j, ∃ (hj : j < m), Lt ≤ j ∧ j < Le ∧ PL[j] = q := by
    intro q
    rw [List.mem_iff_getElem]
    constructor
    · rintro ⟨c, hc, rfl⟩
      exact ⟨Lt + c, by omega, by omega, by omega, (hslget c hc).symm⟩
    · rintro ⟨j, hj, a, b, rfl⟩
      exact ⟨j - Lt, by omega, by rw [hslget]; congr 1; omega⟩
  have hslZ : ∀ q ∈ sl, ∃ j, ∃ (hj : j < m), Z j = u ∧ PL[j] = q := by
    intro q hq
    obtain ⟨j, hj, a, b, rfl⟩ := (hslmem q).1 hq
    exact ⟨j, hj, (hidx j hj).2 ⟨a, b⟩, rfl⟩
  set ψ : Sr2lcEdge numR numJ nP × ZMod (2 ^ w) → Fin numR × Fin numJ × ZMod (2 ^ w) :=
    fun q => (q.1.1, q.1.2.1, q.2) with hψ
  set φ : Sr2lcEdge numR numJ nP × ZMod (2 ^ w) → (Fin numR × Fin numJ × ZMod (2 ^ w)) × ℕ :=
    fun q => (ψ q, APL + q.1.2.2.2.val) with hφ
  refine ⟨l, sl.map φ, ?_, ?_, ?_, by simp [hsllen], ?_, ?_⟩
  · rw [glob.keys g hg, ← hu, sr2lkrt_zl_emod h1 h2, ← hf0.2.2.2.2.2.2]
  · rw [List.map_map]
    refine List.Nodup.map_on ?_ (glob.nodup.sublist ((List.take_sublist _ _).trans
      (List.drop_sublist _ _)))
    intro x hx y hy hxy
    obtain ⟨jx, hjx, hzx, rfl⟩ := hslZ x hx
    obtain ⟨jy, hjy, hzy, rfl⟩ := hslZ y hy
    have fx := hfact jx hjx hzx
    have fy := hfact jy hjy hzy
    have hxy' : ψ PL[jx] = ψ PL[jy] := hxy
    simp only [hψ, Prod.mk.injEq] at hxy'
    obtain ⟨ea, eb, ec⟩ := hxy'
    have ed : (PL[jx]).1.2.2.2 = (PL[jy]).1.2.2.2 := by
      have ra := hrp _ fx.1
      have rb := hrp _ fy.1
      rw [fx.2.2.1] at ra; rw [fy.2.2.1] at rb
      have : ((PL[jx]).1.1, (PL[jx]).1.2.1) = ((PL[jy]).1.1, (PL[jy]).1.2.1) := Prod.ext ea eb
      rw [this, rb] at ra; exact (Option.some.inj ra).symm
    exact Prod.ext (Prod.ext ea (Prod.ext eb (Prod.ext (fx.2.2.2.2.2.1.trans fy.2.2.2.2.2.1.symm) ed))) ec
  · ext y
    simp only [List.map_map, List.mem_toFinset, List.mem_map, mem_image, Function.comp, hφ]
    constructor
    · rintro ⟨q, hq, rfl⟩
      obtain ⟨j, hj, hzj, rfl⟩ := hslZ q hq
      obtain ⟨fe, fl, f1, f2, f3, f4, -⟩ := hfact j hj hzj
      refine ⟨((PL[j]).1.1, (PL[j]).1.2.1, (PL[j]).2, (PL[j]).1.2.2.2), ?_, rfl⟩
      simp only [sr2lvtLPre, mem_filter, mem_univ, true_and, sr2lvtAt]
      have hx : ((PL[j]).1.1, (PL[j]).1.2.1, lab.vOf τ ρ, (PL[j]).1.2.2.2) = (PL[j]).1 := by
        rw [← f4]
      rw [hx]
      exact ⟨⟨fe, f1, f2, f3⟩, fl, hshl j hj hzj⟩
    · rintro ⟨q, hq, rfl⟩
      simp only [sr2lvtLPre, mem_filter, mem_univ, true_and, sr2lvtAt] at hq
      obtain ⟨⟨hx, e1, e2, e3⟩, hl0, hsh⟩ := hq
      obtain ⟨j, hj, hPj⟩ := List.mem_iff_getElem.1
        ((sr2lkrt_pl_mem glob.set (q := ((q.1, q.2.1, lab.vOf τ ρ, q.2.2.2), q.2.2.1))).2
          ⟨hx, hl0⟩)
      have hzj : Z j = u := by
        rw [hZ, sr2lkrt_zs_get hj, hPj]
        unfold sr2lkrtZq
        simp only [sr2lkrtSlot, e1, e2, e3, hsh]
        rw [hl, ← hs]
        have := hf0.2.2.2.2.2.2
        linarith
      obtain ⟨a, b⟩ := (hidx j hj).1 hzj
      refine ⟨PL[j], (hslmem _).2 ⟨j, hj, a, b, rfl⟩, ?_⟩
      rw [hPj]
  · intro c hc r hr
    simp only [List.length_map] at hc
    simp only [List.getElem_map, hslget c hc, List.length_cons, List.length_nil] at hr ⊢
    obtain ⟨g0, g1, g2, g3⟩ := glob.lpg (Lt + c) (by omega)
    interval_cases r
    · simpa [hφ, hψ] using g0
    · simpa [hφ, hψ] using g1
    · simpa [hφ, hψ] using g2
    · simpa [hφ, hψ] using g3
  · intro q hq
    obtain ⟨q', hq', rfl⟩ := List.mem_map.1 hq
    obtain ⟨j, hj, hzj, rfl⟩ := hslZ q' hq'
    have fj := hfact j hj hzj
    refine ⟨(PL[j]).1.2.2.2, rfl, ?_, glob.apl _ (PL[j]).1.2.2.2.isLt⟩
    have := hrp _ fj.1
    rw [fj.2.2.1] at this
    exact this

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
# Shared-rows 2.8532298: kind RAM library, the global data from the group pass
(`ModSr2LayKindRamLibTupsGl`)

Prefix `sr2lkrt`. **`sr2lkrt_glob_of`**: suppose the group pass has run on the records of a
sorted pair list `PL`, that `APL[a] = a + 1`, and that `LOFFG` holds the prefix sums of the
slot counts. Then `Sr2lkrtGlob` holds. Slots and keys of `PL` are `sr2lkrtPsl` and `sr2lkrtPkk`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

variable {numR numI numJ w nP : ℕ}

/-- Slot of the `i`-th pair. -/
def sr2lkrtPsl (lab : Sr2lvtLab numR numJ nP) (PL : List (Sr2lcEdge numR numJ nP × ZMod (2 ^ w)))
    (i : ℕ) : ℕ := if h : i < PL.length then sr2lkrtSlot lab PL[i].1 else 0

/-- Key of the `i`-th pair. -/
def sr2lkrtPkk (π : Fin numJ → Fin nP) (F : Sr2lcFrame numR numJ nP) (ξ : ℕ → ZMod (2 ^ w))
    (PL : List (Sr2lcEdge numR numJ nP × ZMod (2 ^ w))) (i : ℕ) : ℕ :=
  if h : i < PL.length then (sr2lvtSh π F ξ PL[i].1 PL[i].2).val else 0

theorem sr2lkrt_z_inj {W : ℤ} (hW : 0 < W) {s s' : ℕ} {k k' : ℤ} (hk : 0 ≤ k ∧ k < W)
    (hk' : 0 ≤ k' ∧ k' < W) (h : (s : ℤ) * W + k = (s' : ℤ) * W + k') : s = s' ∧ k = k' := by
  have : s = s' := (sr2lkrt_slot_bounds hW hk).1 ⟨by rw [h]; linarith, by rw [h]; linarith⟩
  subst this; exact ⟨rfl, by linarith⟩

section

variable {inst : SrListInst numR numI numJ w} {π : Fin numJ → Fin nP}
  {F : Sr2lcFrame numR numJ nP} {ξ : ℕ → ZMod (2 ^ w)} {lab : Sr2lvtLab numR numJ nP}
  {PL : List (Sr2lcEdge numR numJ nP × ZMod (2 ^ w))}

theorem sr2lkrt_zs_eq {i : ℕ} (hi : i < PL.length) :
    sr2lkrtZs π F ξ lab PL i = (sr2lkrtPsl lab PL i : ℤ) * ((2 ^ w : ℕ) : ℤ) +
      (sr2lkrtPkk π F ξ PL i : ℤ) := by
  rw [sr2lkrt_zs_get hi]; simp [sr2lkrtZq, sr2lkrtPsl, sr2lkrtPkk, hi]

theorem sr2lkrt_pkk_lt (i : ℕ) : (sr2lkrtPkk π F ξ PL i : ℤ) < ((2 ^ w : ℕ) : ℤ) := by
  unfold sr2lkrtPkk; split_ifs
  · exact sr2lkrt_val_lt _
  · push_cast; positivity

theorem sr2lkrt_st_iff {i : ℕ} (hi : i < PL.length) :
    sr2lkrtSt (sr2lkrtPsl lab PL) (sr2lkrtPkk π F ξ PL) i ↔
      (i = 0 ∨ sr2lkrtZs π F ξ lab PL (i - 1) ≠ sr2lkrtZs π F ξ lab PL i) := by
  unfold sr2lkrtSt
  rcases Nat.eq_zero_or_pos i with h | h
  · simp [h]
  · rw [sr2lkrt_zs_eq (by omega), sr2lkrt_zs_eq hi]
    have hW : (0 : ℤ) < ((2 ^ w : ℕ) : ℤ) := by positivity
    have a1 := sr2lkrt_pkk_lt (π := π) (F := F) (ξ := ξ) (PL := PL) (i - 1)
    have a2 := sr2lkrt_pkk_lt (π := π) (F := F) (ξ := ξ) (PL := PL) i
    constructor
    · rintro (h' | h' | h')
      · omega
      · right; intro he
        exact h' (sr2lkrt_z_inj hW ⟨by positivity, a1⟩ ⟨by positivity, a2⟩ he).1
      · right; intro he
        have := (sr2lkrt_z_inj hW ⟨by positivity, a1⟩ ⟨by positivity, a2⟩ he).2
        exact h' (by exact_mod_cast this)
    · rintro (h' | h')
      · omega
      · by_contra hc; push_neg at hc
        exact h' (by rw [hc.2.1, hc.2.2])

theorem sr2lkrt_zs_nonneg (i : ℕ) : 0 ≤ sr2lkrtZs π F ξ lab PL i := by
  rcases Nat.lt_or_ge i PL.length with h | h
  · rw [sr2lkrt_zs_eq h]; positivity
  · simp [sr2lkrtZs, List.getD_eq_getElem?_getD, h]

/-- Slot counts are the distinct keys of the slot. -/
theorem sr2lkrt_gh_eq (hmono : Sr2lkrtMono (sr2lkrtZs π F ξ lab PL) PL.length) (r : ℕ) :
    sr2lkrtGh (sr2lkrtPsl lab PL) (sr2lkrtPkk π F ξ PL) r PL.length =
      ((sr2lkrtD (sr2lkrtZs π F ξ lab PL) PL.length).filter fun u =>
        (r : ℤ) * ((2 ^ w : ℕ) : ℤ) ≤ u ∧ u < ((r : ℤ) + 1) * ((2 ^ w : ℕ) : ℤ)).card := by
  rw [← sr2lkrt_start_card hmono _ (fun i hi => sr2lkrt_st_iff hi)]
  unfold sr2lkrtGh sr2lkrtCnt
  congr 1
  refine filter_congr fun i hi => ?_
  rw [mem_range] at hi
  rw [sr2lkrt_zs_eq hi]
  have hW : (0 : ℤ) < ((2 ^ w : ℕ) : ℤ) := by positivity
  rw [sr2lkrt_slot_bounds hW ⟨by positivity, sr2lkrt_pkk_lt i⟩]

theorem sr2lkrt_pre_gh (hmono : Sr2lkrtMono (sr2lkrtZs π F ξ lab PL) PL.length) (s : ℕ) :
    sr2lkrtPre (fun r => sr2lkrtGh (sr2lkrtPsl lab PL) (sr2lkrtPkk π F ξ PL) r PL.length) s =
      ((sr2lkrtD (sr2lkrtZs π F ξ lab PL) PL.length).filter
        (· < (s : ℤ) * ((2 ^ w : ℕ) : ℤ))).card := by
  induction s with
  | zero =>
    simp only [sr2lkrtPre, Finset.range_zero, Finset.sum_empty, Nat.cast_zero, zero_mul]
    symm; rw [card_eq_zero, filter_eq_empty_iff]
    intro u hu
    obtain ⟨j, -, rfl⟩ := sr2lkrt_mem_D.1 hu
    exact not_lt.2 (sr2lkrt_zs_nonneg j)
  | succ s ih =>
    rw [sr2lkrtPre_succ, ih, sr2lkrt_gh_eq hmono s]
    set D := sr2lkrtD (sr2lkrtZs π F ξ lab PL) PL.length
    have hW : (0 : ℤ) ≤ ((2 ^ w : ℕ) : ℤ) := by positivity
    rw [← card_filter_add_card_filter_not
      (s := D.filter (· < ((s + 1 : ℕ) : ℤ) * ((2 ^ w : ℕ) : ℤ))) (fun u => u < (s : ℤ) * ((2 ^ w : ℕ) : ℤ)),
      filter_filter, filter_filter]
    congr 2
    · refine filter_congr fun u _ => ?_
      push_cast
      constructor
      · intro h; exact ⟨lt_of_lt_of_le h (by nlinarith [show (0 : ℤ) ≤ 2 ^ w by positivity]), h⟩
      · exact fun h => h.2
    · refine filter_congr fun u _ => ?_
      push_cast
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨h2, not_lt.2 h1⟩
      · rintro ⟨h1, h2⟩; exact ⟨not_lt.1 h2, h1⟩

/-- **The global data** from the group pass. -/
theorem sr2lkrt_glob_of (hnd : PL.Nodup) (hset : PL.toFinset = sr2lkrtPairs inst π F)
    (hmono : Sr2lkrtMono (sr2lkrtZs π F ξ lab PL) PL.length)
    {μ : ℕ → ℤ} {KEYS GOFF LPG APL LOFFG : ℕ}
    (hK : ∀ i < PL.length, sr2lkrtSt (sr2lkrtPsl lab PL) (sr2lkrtPkk π F ξ PL) i →
      μ (KEYS + sr2lkrtGc (sr2lkrtPsl lab PL) (sr2lkrtPkk π F ξ PL) i) =
        (sr2lkrtPkk π F ξ PL i : ℤ) ∧
      μ (GOFF + sr2lkrtGc (sr2lkrtPsl lab PL) (sr2lkrtPkk π F ξ PL) i) = (i : ℤ))
    (hGm : μ (GOFF + sr2lkrtGc (sr2lkrtPsl lab PL) (sr2lkrtPkk π F ξ PL) PL.length) =
      (PL.length : ℤ))
    (hlp : ∀ i (hi : i < PL.length), μ (LPG + 4 * i) = ((PL[i]).1.1.val : ℤ) ∧
      μ (LPG + 4 * i + 1) = ((PL[i]).1.2.1.val : ℤ) ∧ μ (LPG + 4 * i + 2) = ((PL[i]).2.val : ℤ) ∧
      μ (LPG + 4 * i + 3) = ((APL + (PL[i]).1.2.2.2.val : ℕ) : ℤ))
    (hapl : ∀ a < nP, μ (APL + a) = ((a + 1 : ℕ) : ℤ))
    (hloff : ∀ s ≤ sr2lkrtSB lab lab.nT, μ (LOFFG + s) = (sr2lkrtPre
      (fun r => sr2lkrtGh (sr2lkrtPsl lab PL) (sr2lkrtPkk π F ξ PL) r PL.length) s : ℤ)) :
    Sr2lkrtGlob inst π F ξ lab PL μ KEYS GOFF LPG APL LOFFG := by
  have hst := fun i (hi : i < PL.length) =>
    sr2lkrt_st_iff (π := π) (F := F) (ξ := ξ) (lab := lab) hi
  obtain ⟨-, hg⟩ := sr2lkrt_groups hmono _ hst (fun i => (sr2lkrtPkk π F ξ PL i : ℤ))
    (fun g => μ (KEYS + g)) (fun g => μ (GOFF + g)) hK hGm
  refine ⟨hnd, hset, hmono, fun g hgl => ?_, fun g hgl => ?_, hlp, hapl, fun s hs => ?_⟩
  · obtain ⟨⟨i, hi, hzi, hk⟩, -, -⟩ := hg g hgl
    beta_reduce at hk
    rw [hk, ← hzi, sr2lkrt_zs_eq hi, add_comm, Int.add_mul_emod_self_right,
      Int.emod_eq_of_lt (by positivity) (sr2lkrt_pkk_lt i)]
  · obtain ⟨-, h1, h2⟩ := hg g hgl
    exact ⟨h1, by rw [add_assoc]; exact h2⟩
  · rw [hloff s hs, sr2lkrt_pre_gh hmono]

end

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
# Nested kind RAM, wTups: the group pass with slot offsets (`ModSr2LayNestedKindRamTuEb`)

Prefix `sr2lnkrtTuEb`. Generic (any sorted width-8 records).

**`sr2lnkrtTuEb_meets`**: `sr2lnkrtTuEbBody iFill iGp iPsd`, args `[m, REC, nS, KEYS]`.
Addresses (`sr2lnkrtTuEbGo/Cn/Lp/Zr/Of`): `GOFF = KEYS + m`, `CNT = GOFF + m + 1`,
`LPG = CNT + nS`, `ZR = LPG + 4m`, `OFF = ZR + nS`; end `OFF + nS + 1`.
`CNT := 0`, the group pass `sr2lkrtGp_meets` (`APL = 0`), `ZR := 0`, `OFF := prefix sums of CNT`.
It returns the group count `Gc m`.
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

def sr2lnkrtTuEbGo (m KEYS : ℕ) : ℕ := KEYS + m
def sr2lnkrtTuEbCn (m KEYS : ℕ) : ℕ := KEYS + 2 * m + 1
def sr2lnkrtTuEbLp (m nS KEYS : ℕ) : ℕ := KEYS + 2 * m + 1 + nS
def sr2lnkrtTuEbOf (m nS KEYS : ℕ) : ℕ := KEYS + 6 * m + 1 + 2 * nS
def sr2lnkrtTuEbEnd (m nS KEYS : ℕ) : ℕ := KEYS + 6 * m + 2 + 3 * nS

/-- Args `[m, REC, nS, KEYS]`; locals `4 … 8` the addresses, `9` the group count. -/
def sr2lnkrtTuEbBody (iFill iGp iPsd : ℕ) : Stmt :=
  .set 4 (v 3 +' v 0) ;;
  .set 5 (v 4 +' v 0 +' k 1) ;;
  .set 6 (v 5 +' v 2) ;;
  .set 7 (v 6 +' k 4 *' v 0) ;;
  .set 8 (v 7 +' v 2) ;;
  .call iFill [v 5, v 2, k 0, k 0] 10 ;;
  .call iGp [v 0, v 1, v 3, v 4, v 5, v 6, k 0] 9 ;;
  .call iFill [v 7, v 2, k 0, k 0] 10 ;;
  .call iPsd [v 2, v 8, v 7, v 5] 10 ;;
  .set 0 (v 9)

/-- Time of `sr2lnkrtTuEbBody`. -/
def sr2lnkrtTuEbT (m nS : ℕ) : ℕ :=
  2 * sr2lkrtLoopT nS + sr2lkrtGpT m + sr2lkrtPsdT nS + 100

/-- The slot counts sum to at most the record count. -/
theorem sr2lnkrtTuEb_pre_le (sl kk : ℕ → ℕ) (n i : ℕ) :
    sr2lkrtPre (fun s => sr2lkrtGh sl kk s i) n ≤ i := by
  induction i with
  | zero => simp [sr2lkrtPre, sr2lkrtGh, sr2lkrtCnt]
  | succ i ih =>
    have h : sr2lkrtPre (fun s => sr2lkrtGh sl kk s (i + 1)) n =
        sr2lkrtPre (fun s => sr2lkrtGh sl kk s i) n +
          ∑ s ∈ range n, (if sr2lkrtSt sl kk i ∧ sl i = s then 1 else 0) := by
      unfold sr2lkrtPre; rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun s _ => sr2lkrt_gh_succ s i
    have h2 : ∑ s ∈ range n, (if sr2lkrtSt sl kk i ∧ sl i = s then 1 else 0) ≤ 1 := by
      by_cases hs : sr2lkrtSt sl kk i
      · simp only [hs, true_and]; rw [Finset.sum_ite_eq]; split_ifs <;> simp
      · simp [hs]
    omega

set_option maxHeartbeats 8000000 in
/-- **The group pass with slot offsets.** -/
theorem sr2lnkrtTuEb_meets {lim : Limits} {P : Program} {p iFill iGp iPsd d : ℕ}
    (hp : P[p]? = some (sr2lnkrtTuEbBody iFill iGp iPsd))
    (hF : P[iFill]? = some sr2lkrtFillBody) (hGp : P[iGp]? = some sr2lkrtGpBody)
    (hPsd : P[iPsd]? = some sr2lkrtPsdBody) (hd : d + 1 < lim.depth)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hk8 : (8 : ℤ) ≤ lim.word) {μ : ℕ → ℤ}
    {m REC nS KEYS : ℕ} {sl kk : ℕ → ℕ}
    (hRK : REC + 8 * m ≤ KEYS) (hsp : sr2lnkrtTuEbEnd m nS KEYS ≤ lim.space)
    (recs : ∀ i < m, μ (REC + 8 * i) = sl i ∧ μ (REC + 8 * i + 3) = kk i ∧ sl i < nS ∧
      (kk i : ℤ) ≤ lim.word)
    (pay : ∀ i < m, ∀ r < 3, |μ (REC + 8 * i + 4 + r)| ≤ lim.word)
    (apl : ∀ i < m, 0 ≤ μ (REC + 8 * i + 7) ∧ μ (REC + 8 * i + 7) ≤ lim.word) :
    Meets lim P p d [(m : ℤ), (REC : ℤ), (nS : ℤ), (KEYS : ℤ)] μ (sr2lnkrtTuEbT m nS)
      fun r μ' => r = (sr2lkrtGc sl kk m : ℤ) ∧
        (∀ i < m, sr2lkrtSt sl kk i → μ' (KEYS + sr2lkrtGc sl kk i) = kk i ∧
          μ' (sr2lnkrtTuEbGo m KEYS + sr2lkrtGc sl kk i) = i) ∧
        μ' (sr2lnkrtTuEbGo m KEYS + sr2lkrtGc sl kk m) = m ∧
        (∀ s < nS, μ' (sr2lnkrtTuEbCn m KEYS + s) = sr2lkrtGh sl kk s m) ∧
        (∀ i < m, ∀ r < 3, μ' (sr2lnkrtTuEbLp m nS KEYS + 4 * i + r) = μ (REC + 8 * i + 4 + r)) ∧
        (∀ i < m, μ' (sr2lnkrtTuEbLp m nS KEYS + 4 * i + 3) = μ (REC + 8 * i + 7)) ∧
        (∀ s ≤ nS, μ' (sr2lnkrtTuEbOf m nS KEYS + s) =
          (sr2lkrtPre (fun r => sr2lkrtGh sl kk r m) s : ℤ)) ∧
        ∀ x, x < KEYS ∨ sr2lnkrtTuEbEnd m nS KEYS ≤ x → μ' x = μ x := by
  unfold sr2lnkrtTuEbGo sr2lnkrtTuEbCn sr2lnkrtTuEbLp sr2lnkrtTuEbOf
  unfold sr2lnkrtTuEbEnd at hsp
  have hs0 : (0 : ℤ) ≤ lim.space := Nat.cast_nonneg _
  have hspZ : ((KEYS + 6 * m + 2 + 3 * nS : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast hsp
  push_cast at hspZ
  refine Meets.of_body hp ?_
  unfold sr2lnkrtTuEbBody
  refine Ends.setToThen (((KEYS + m : ℕ)) : ℤ) ?_ (by simp [frame, abs_le]; push_cast; omega)
    (by unfold sr2lnkrtTuEbT; light_time)
  refine Ends.setToThen (((KEYS + 2 * m + 1 : ℕ)) : ℤ) ?_
    (by simp [frame, abs_le, setLocal]; push_cast; constructor <;> omega)
    (by unfold sr2lnkrtTuEbT; light_time)
  refine Ends.setToThen (((KEYS + 2 * m + 1 + nS : ℕ)) : ℤ) ?_
    (by simp [frame, abs_le, setLocal]; push_cast; constructor <;> omega)
    (by unfold sr2lnkrtTuEbT; light_time)
  refine Ends.setToThen (((KEYS + 6 * m + 1 + nS : ℕ)) : ℤ) ?_
    (by simp [frame, abs_le, setLocal]; push_cast; constructor <;> omega)
    (by unfold sr2lnkrtTuEbT; light_time)
  refine Ends.setToThen (((KEYS + 6 * m + 1 + 2 * nS : ℕ)) : ℤ) ?_
    (by simp [frame, abs_le, setLocal]; push_cast; constructor <;> omega)
    (by unfold sr2lnkrtTuEbT; light_time)
  -- CNT := 0
  have c1 := sr2lkrtFill_meets (P := P) (d := d + 1) hF (μ := μ) (A := KEYS + 2 * m + 1)
    (n := nS) (c := 0) (e := 0) (by omega) hsw (by simp; omega)
  refine Ends.callToThen c1 (fun r1 μ1 ⟨_, hC1, hf1⟩ => ?_)
    ⟨by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl <;> simp [frame, setLocal, abs_le] <;> omega,
      by simp [frame, setLocal]⟩ (by omega) (by unfold sr2lnkrtTuEbT; light_time)
  -- the group pass
  have hin : Sr2lkrtGpIn lim μ1 m REC KEYS (KEYS + m) (KEYS + 2 * m + 1) (KEYS + 2 * m + 1 + nS)
      0 nS sl kk := by
    refine ⟨⟨by omega, by omega, by omega, by omega, by omega⟩, hsw, fun i hi => ?_,
      fun i hi r hr => ?_, fun i hi => ?_, fun s hs => ?_⟩
    · rw [hf1 _ (Or.inl (by omega)), hf1 _ (Or.inl (by omega))]; exact recs i hi
    · rw [hf1 _ (Or.inl (by omega))]; exact pay i hi r hr
    · rw [hf1 _ (Or.inl (by omega))]; simpa using apl i hi
    · rw [hC1 s hs]; simp
  have c2 := sr2lkrtGp_meets (P := P) (d := d + 1) hGp hin
  refine Ends.callToThen c2 (fun r2 μ2 ⟨hr2, ⟨⟨hK2, hC2⟩, hL2, hA2, hf2⟩, hG2⟩ => ?_)
    ⟨by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [frame, setLocal, abs_le] <;> omega,
      by simp [frame, setLocal, sr2lkrtGpA]⟩ (by omega) (by unfold sr2lnkrtTuEbT; light_time)
  -- ZR := 0
  have c3 := sr2lkrtFill_meets (P := P) (d := d + 1) hF (μ := μ2) (A := KEYS + 6 * m + 1 + nS)
    (n := nS) (c := 0) (e := 0) (by omega) hsw (by simp; omega)
  refine Ends.callToThen c3 (fun r3 μ3 ⟨_, hZ3, hf3⟩ => ?_)
    ⟨by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl <;> simp [frame, setLocal, abs_le] <;> omega,
      by simp [frame, setLocal]⟩ (by omega) (by unfold sr2lnkrtTuEbT; light_time)
  -- prefix sums
  have hm0 : (m : ℤ) ≤ lim.word := by
    have : ((m : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast (show m ≤ lim.space by omega)
    omega
  have c4 := sr2lkrtPsd_meets (P := P) (d := d + 1) hPsd (μ := μ3) (n := nS)
    (DST := KEYS + 6 * m + 1 + 2 * nS) (S1 := KEYS + 6 * m + 1 + nS) (S2 := KEYS + 2 * m + 1)
    (fun r => sr2lkrtGh sl kk r m) (by omega) hsw ⟨by omega, by omega⟩
    (fun r hr => by
      rw [hZ3 r hr, hf3 _ (Or.inl (by omega)), hC2 r hr]
      have := sr2lkrt_gh_le (sl := sl) (kk := kk) r m
      have : ((sr2lkrtGh sl kk r m : ℕ) : ℤ) ≤ m := by exact_mod_cast this
      refine ⟨by simp, by simp; omega, by positivity, by omega, by simp⟩)
    (by have := sr2lnkrtTuEb_pre_le sl kk nS m
        have : ((sr2lkrtPre (fun r => sr2lkrtGh sl kk r m) nS : ℕ) : ℤ) ≤ m := by
          exact_mod_cast this
        omega)
  refine Ends.callToThen c4 (fun r4 μ4 ⟨_, hO4, hf4⟩ => ?_)
    ⟨by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl <;> simp [frame, setLocal, abs_le] <;> omega,
      by simp [frame, setLocal]⟩ (by omega) (by unfold sr2lnkrtTuEbT; light_time)
  subst hr2
  have hgc := sr2lkrt_gc_le (sl := sl) (kk := kk) m
  refine Ends.setTo ((sr2lkrtGc sl kk m : ℕ) : ℤ) ?_
    (by simp [frame, setLocal, abs_le])
    (by unfold sr2lnkrtTuEbT; light_time)
  -- memory after the group pass, read through the later writes
  have e34 : ∀ x, x < KEYS + 6 * m + 1 + nS → μ4 x = μ2 x := fun x hx => by
    rw [hf4 x (Or.inl (by omega)), hf3 x (Or.inl hx)]
  refine ⟨by simp [frame, setLocal], fun i hi hs => ?_, ?_, fun s hs => ?_, fun i hi r hr => ?_,
    fun i hi => ?_, fun s hs => ?_, fun x hx => ?_⟩ <;> dsimp only
  · have h := hK2 i hi hs
    have hgi := sr2lkrt_gc_le (sl := sl) (kk := kk) i
    rw [e34 _ (by omega), e34 _ (by omega)]; exact h
  · rw [e34 _ (by omega)]; exact hG2
  · rw [e34 _ (by omega)]; exact hC2 s hs
  · rw [e34 _ (by omega), hL2 i hi r hr, hf1 _ (Or.inl (by omega))]
  · rw [e34 _ (by omega), hA2 i hi, hf1 _ (Or.inl (by omega))]; simp
  · exact hO4 s hs
  · show μ4 x = μ x
    unfold sr2lnkrtTuEbEnd at hx
    rcases hx with hx | hx
    · rw [e34 x (by omega), hf2 x (Or.inl hx), hf1 x (Or.inl (by omega))]
    · rw [hf4 x (Or.inr (by omega)), hf3 x (Or.inr (by omega)), hf2 x (Or.inr (by omega)),
        hf1 x (Or.inr (by omega))]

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
# Shared-rows 2.8532298: kind RAM library, from the record list to the sorted pairs
(`ModSr2LayKindRamLibTupsLink`)

Prefix `sr2lkrt`. Pure math for the tuple core. The labelled edge table lists the edges `lst` with
9 words `sr2lkrtEw` each (`v', j, v, a, slot, 0, 0, cD, cP`). The records written by
`sr2lkrtRecsBody` are then `(sr2lkrtQ csr lst).map Rw` (`sr2lkrt_recList_eq`), where
`sr2lkrtQ` lists the pairs `(edge, donor key)` in emission order. With
`PL = sr2lkrtPL … = (sr2lkrtQ …).insertionSort` (by records), the sorted records are
`PL.map Rw` (`sr2lkrt_sorted_eq`), `PL` is a duplicate-free listing of `sr2lkrtPairs`
(`sr2lkrt_pl_nodup`, `sr2lkrt_pl_set`), and its sort keys are monotone (`sr2lkrt_pl_mono`).
-/

namespace APSPResearch.Modular.SharedRows

open Finset

variable {numR numI numJ w nP : ℕ}

/-- The 9 words of an edge in the labelled edge table. -/
def sr2lkrtEw (π : Fin numJ → Fin nP) (F : Sr2lcFrame numR numJ nP)
    (lab : Sr2lvtLab numR numJ nP) (x : Sr2lcEdge numR numJ nP) : List ℕ :=
  [x.1.val, x.2.1.val, x.2.2.1.val, x.2.2.2.val, sr2lkrtSlot lab x, 0, 0,
    (F.cls (x.1, π x.2.1)).val, (F.cls (x.2.2.1, x.2.2.2)).val]

/-- The edge table words as a function. -/
def sr2lkrtEd (π : Fin numJ → Fin nP) (F : Sr2lcFrame numR numJ nP)
    (lab : Sr2lvtLab numR numJ nP) (lst : List (Sr2lcEdge numR numJ nP)) (q f : ℕ) : ℕ :=
  if h : q < lst.length then (sr2lkrtEw π F lab lst[q]).getD f 0 else 0

section csr

variable {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ} (csr : SrListCsr inst μ)

/-- Donor slice of an edge. -/
def sr2lkrtLo (x : Sr2lcEdge numR numJ nP) : ℕ := csr.lOff (x.1.val * numJ + x.2.1.val)

def sr2lkrtHi (x : Sr2lcEdge numR numJ nP) : ℕ := csr.lOff (x.1.val * numJ + x.2.1.val + 1)

/-- The `c`-th donor key of an edge. -/
def sr2lkrtLk (x : Sr2lcEdge numR numJ nP) (c : ℕ) : ZMod (2 ^ w) :=
  ((μ (csr.L_VAL + sr2lkrtLo csr x + c)).toNat : ZMod (2 ^ w))

/-- The pairs `(edge, donor key)` in emission order. -/
def sr2lkrtQ (lst : List (Sr2lcEdge numR numJ nP)) : List (Sr2lcEdge numR numJ nP × ZMod (2 ^ w)) :=
  lst.flatMap fun x => (List.range (sr2lkrtHi csr x - sr2lkrtLo csr x)).map fun c => (x, sr2lkrtLk csr x c)

/-- The values of the donor slices are in range. -/
def Sr2lkrtLR : Prop := ∀ p < csr.lOff (numR * numJ), 0 ≤ μ (csr.L_VAL + p) ∧ μ (csr.L_VAL + p) < 2 ^ w

theorem sr2lkrt_slice_le (x : Sr2lcEdge numR numJ nP) :
    sr2lkrtLo csr x ≤ sr2lkrtHi csr x ∧ sr2lkrtHi csr x ≤ csr.lOff (numR * numJ) := by
  have h1 : x.1.val * numJ + x.2.1.val < numR * numJ := by
    have := sr2lkrt_mul_lt' x.1.isLt x.2.1.isLt; exact this
  exact ⟨csr.hlOff_mono _ h1, csr.lOff_mono_le (by omega) le_rfl⟩
where
  sr2lkrt_mul_lt' {i n c j : ℕ} (hi : i < n) (hj : j < c) : i * c + j < n * c := by
    have : (i + 1) * c ≤ n * c := Nat.mul_le_mul_right _ hi
    rw [add_mul] at this; omega

theorem sr2lkrt_lk_val (hLR : Sr2lkrtLR csr) (x : Sr2lcEdge numR numJ nP) {c : ℕ}
    (hc : c < sr2lkrtHi csr x - sr2lkrtLo csr x) :
    ((sr2lkrtLk csr x c).val : ℤ) = μ (csr.L_VAL + sr2lkrtLo csr x + c) := by
  obtain ⟨h1, h2⟩ := sr2lkrt_slice_le csr x
  obtain ⟨a, b⟩ := hLR (sr2lkrtLo csr x + c) (by omega)
  rw [← add_assoc] at a b
  have b' : μ (csr.L_VAL + sr2lkrtLo csr x + c) < ((2 ^ w : ℕ) : ℤ) := by push_cast; exact b
  unfold sr2lkrtLk
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  omega

theorem sr2lkrt_lk_inj (hLR : Sr2lkrtLR csr) (x : Sr2lcEdge numR numJ nP) {c c' : ℕ}
    (hc : c < sr2lkrtHi csr x - sr2lkrtLo csr x) (hc' : c' < sr2lkrtHi csr x - sr2lkrtLo csr x)
    (h : sr2lkrtLk csr x c = sr2lkrtLk csr x c') : c = c' := by
  have e := sr2lkrt_lk_val csr hLR x hc
  have e' := sr2lkrt_lk_val csr hLR x hc'
  rw [h, e'] at e
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hl | hl
  · have := csr.hl_sorted x.1 x.2.1 (sr2lkrtLo csr x + c) (sr2lkrtLo csr x + c')
      (show sr2lkrtLo csr x ≤ sr2lkrtLo csr x + c by omega) (by omega)
      (show sr2lkrtLo csr x + c' < sr2lkrtHi csr x by omega)
    rw [← add_assoc, ← add_assoc] at this; omega
  · have := csr.hl_sorted x.1 x.2.1 (sr2lkrtLo csr x + c') (sr2lkrtLo csr x + c)
      (show sr2lkrtLo csr x ≤ sr2lkrtLo csr x + c' by omega) (by omega)
      (show sr2lkrtLo csr x + c < sr2lkrtHi csr x by omega)
    rw [← add_assoc, ← add_assoc] at this; omega

theorem sr2lkrt_mem_Q (hLR : Sr2lkrtLR csr) {lst : List (Sr2lcEdge numR numJ nP)}
    {q : Sr2lcEdge numR numJ nP × ZMod (2 ^ w)} :
    q ∈ sr2lkrtQ csr lst ↔ q.1 ∈ lst ∧ q.2 ∈ inst.L q.1.1 q.1.2.1 := by
  simp only [sr2lkrtQ, List.mem_flatMap, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨x, hx, c, hc, rfl⟩
    refine ⟨hx, (csr.hl_mem_iff _ _ _).2 ⟨sr2lkrtLo csr x + c,
      show sr2lkrtLo csr x ≤ sr2lkrtLo csr x + c by omega,
      show sr2lkrtLo csr x + c < sr2lkrtHi csr x by omega, ?_⟩⟩
    rw [sr2lkrt_lk_val csr hLR x hc, add_assoc]
  · rintro ⟨hx, hl⟩
    obtain ⟨p, hp1, hp2, hpv⟩ := (csr.hl_mem_iff _ _ _).1 hl
    have hc : p - sr2lkrtLo csr q.1 < sr2lkrtHi csr q.1 - sr2lkrtLo csr q.1 := by
      unfold sr2lkrtLo sr2lkrtHi; omega
    refine ⟨q.1, hx, p - sr2lkrtLo csr q.1, hc, ?_⟩
    have := sr2lkrt_lk_val csr hLR q.1 hc
    rw [show csr.L_VAL + sr2lkrtLo csr q.1 + (p - sr2lkrtLo csr q.1) = csr.L_VAL + p by
      unfold sr2lkrtLo; omega, hpv] at this
    exact Prod.ext rfl (ZMod.val_injective _ (by exact_mod_cast this))

theorem sr2lkrt_Q_nodup (hLR : Sr2lkrtLR csr) {lst : List (Sr2lcEdge numR numJ nP)}
    (hnd : lst.Nodup) : (sr2lkrtQ csr lst).Nodup := by
  unfold sr2lkrtQ
  rw [List.nodup_flatMap]
  refine ⟨fun x _ => ?_, ?_⟩
  · refine List.Nodup.map_on (fun c hc c' hc' h => ?_) List.nodup_range
    simp only [List.mem_range] at hc hc'
    exact sr2lkrt_lk_inj csr hLR x hc hc' (congrArg Prod.snd h)
  · refine hnd.pairwise_of_forall_ne fun x _ y _ hxy => ?_
    simp only [List.Disjoint, List.mem_map, List.mem_range]
    rintro a ⟨c, -, rfl⟩ ⟨c', -, h⟩
    exact hxy (congrArg Prod.fst h).symm

end csr

/-! ## The sorted pairs -/

section sorted

variable (π : Fin numJ → Fin nP) (F : Sr2lcFrame numR numJ nP) (ξ : ℕ → ZMod (2 ^ w))
  (lab : Sr2lvtLab numR numJ nP)

/-- The record of a pair. -/
def sr2lkrtRwP (q : Sr2lcEdge numR numJ nP × ZMod (2 ^ w)) : List ℤ := sr2lkrtRw π F ξ lab q.1 q.2

/-- The pairs sorted by their records. -/
def sr2lkrtPL (Q : List (Sr2lcEdge numR numJ nP × ZMod (2 ^ w))) :
    List (Sr2lcEdge numR numJ nP × ZMod (2 ^ w)) :=
  Q.insertionSort fun a b => sr2lkrtRwP π F ξ lab a ≤ sr2lkrtRwP π F ξ lab b

theorem sr2lkrt_sorted_eq (Q : List (Sr2lcEdge numR numJ nP × ZMod (2 ^ w))) :
    APSPResearch.Frontier.h2Q3NSorted (Q.map (sr2lkrtRwP π F ξ lab)) =
      (sr2lkrtPL π F ξ lab Q).map (sr2lkrtRwP π F ξ lab) :=
  (List.map_insertionSort _ _ (sr2lkrtRwP π F ξ lab) Q fun _ _ _ _ => Iff.rfl).symm

theorem sr2lkrt_pl_perm (Q : List (Sr2lcEdge numR numJ nP × ZMod (2 ^ w))) :
    (sr2lkrtPL π F ξ lab Q).Perm Q := List.perm_insertionSort _ _

theorem sr2lkrt_pl_sorted (Q : List (Sr2lcEdge numR numJ nP × ZMod (2 ^ w))) :
    ((sr2lkrtPL π F ξ lab Q).map (sr2lkrtRwP π F ξ lab)).Pairwise (· ≤ ·) := by
  rw [← sr2lkrt_sorted_eq]
  exact List.pairwise_insertionSort _ _

theorem sr2lkrt_zq_eq (q : Sr2lcEdge numR numJ nP × ZMod (2 ^ w)) :
    sr2lkrtZq π F ξ lab q = sr2lkrtZ ((2 ^ w : ℕ) : ℤ) (sr2lkrtRwP π F ξ lab q) := by
  simp [sr2lkrtZq, sr2lkrtZ, sr2lkrtRwP, sr2lkrtRw]

/-- **The sort keys of the sorted pairs are monotone.** -/
theorem sr2lkrt_pl_mono (Q : List (Sr2lcEdge numR numJ nP × ZMod (2 ^ w))) :
    Sr2lkrtMono (sr2lkrtZs π F ξ lab (sr2lkrtPL π F ξ lab Q)) (sr2lkrtPL π F ξ lab Q).length := by
  intro i j hij hj
  rw [sr2lkrt_zs_get (by omega), sr2lkrt_zs_get hj, sr2lkrt_zq_eq, sr2lkrt_zq_eq]
  have hs := sr2lkrt_pl_sorted π F ξ lab Q
  have hle : sr2lkrtRwP π F ξ lab (sr2lkrtPL π F ξ lab Q)[i] ≤
      sr2lkrtRwP π F ξ lab (sr2lkrtPL π F ξ lab Q)[j] := by
    rcases hij.lt_or_eq with h | h
    · have := List.pairwise_iff_getElem.1 hs i j (by simp; omega) (by simpa using hj) h
      simpa using this
    · subst h; exact le_rfl
  have hW : (0 : ℤ) < ((2 ^ w : ℕ) : ℤ) := by positivity
  exact sr2lkrt_z_mono_of_le (t := [_, _, _, _]) (t' := [_, _, _, _])
    ⟨by positivity, sr2lkrt_val_lt _⟩ ⟨by positivity, sr2lkrt_val_lt _⟩ hle

theorem sr2lkrt_pl_nodup {Q : List (Sr2lcEdge numR numJ nP × ZMod (2 ^ w))} (h : Q.Nodup) :
    (sr2lkrtPL π F ξ lab Q).Nodup := (sr2lkrt_pl_perm π F ξ lab Q).nodup_iff.2 h

end sorted

/-! ## The record list -/

theorem sr2lkrt_recOf_eq {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ}
    (csr : SrListCsr inst μ) (hLR : Sr2lkrtLR csr) (π : Fin numJ → Fin nP)
    (F : Sr2lcFrame numR numJ nP) (ξ : ℕ → ZMod (2 ^ w)) (lab : Sr2lvtLab numR numJ nP)
    (lst : List (Sr2lcEdge numR numJ nP)) {q c : ℕ} (hq : q < lst.length)
    (hc : c < sr2lkrtHi csr lst[q] - sr2lkrtLo csr lst[q]) :
    sr2lkrtRecOf (sr2lkrtEd π F lab lst) (fun q => if h : q < lst.length then sr2lkrtLo csr lst[q] else 0)
      (fun p => μ (csr.L_VAL + p)) (fun c => ((ξ c).val : ℤ)) ((2 ^ w : ℕ) : ℤ) q c =
      sr2lkrtRwP π F ξ lab (lst[q], sr2lkrtLk csr lst[q] c) := by
  have hv := sr2lkrt_lk_val csr hLR lst[q] hc
  simp only [sr2lkrtRecOf, sr2lkrtEd, hq, ↓reduceDIte, sr2lkrtEw, sr2lkrtRwP, sr2lkrtRw, sr2lkrtRec,
    List.getD_cons_zero, List.getD_cons_succ]
  rw [← add_assoc, ← hv, sr2lvtSh, sr2lkrt_key_val]
  simp

theorem sr2lkrt_range_flatMap {α β : Type*} (lst : List α) (g : ℕ → List β) (G : α → List β)
    (h : ∀ q (hq : q < lst.length), g q = G lst[q]) :
    (List.range lst.length).flatMap g = lst.flatMap G := by
  induction lst generalizing g with
  | nil => simp
  | cons a l ih =>
    rw [List.length_cons, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map,
      List.flatMap_cons]
    congr 1
    · exact h 0 (by simp)
    · exact ih _ fun q hq => h (q + 1) (by simp; omega)

/-- **The record list is the list of pair records.** -/
theorem sr2lkrt_recList_eq {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ}
    (csr : SrListCsr inst μ) (hLR : Sr2lkrtLR csr) (π : Fin numJ → Fin nP)
    (F : Sr2lcFrame numR numJ nP) (ξ : ℕ → ZMod (2 ^ w)) (lab : Sr2lvtLab numR numJ nP)
    (lst : List (Sr2lcEdge numR numJ nP)) :
    sr2lkrtRecList lst.length (sr2lkrtEd π F lab lst)
      (fun q => if h : q < lst.length then sr2lkrtLo csr lst[q] else 0)
      (fun q => if h : q < lst.length then sr2lkrtHi csr lst[q] else 0)
      (fun p => μ (csr.L_VAL + p)) (fun c => ((ξ c).val : ℤ)) ((2 ^ w : ℕ) : ℤ) =
      (sr2lkrtQ csr lst).map (sr2lkrtRwP π F ξ lab) := by
  unfold sr2lkrtRecList sr2lkrtQ
  rw [List.map_flatMap]
  refine sr2lkrt_range_flatMap lst _ _ fun q hq => ?_
  simp only [hq, ↓reduceDIte, List.map_map]
  refine List.map_congr_left fun c hc => ?_
  rw [List.mem_range] at hc
  exact sr2lkrt_recOf_eq csr hLR π F ξ lab lst hq hc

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
# Shared-rows 2.8532298: kind RAM library, loops for one tuple (`ModSr2LayKindRamLibTupsLp`)

Prefix `sr2lkrt`.
* `sr2lkrtOpBody pF` args `[n, OP, EO, RS, RE]`: for each row `ρ < n`, a call of fill
  `OP[EO[ρ] + c] := RS[ρ] + c` for `c < RE[ρ] − RS[ρ]` (`sr2lkrtOp_meets`).
* `sr2lkrtTcpBody pG` args `[nI, cJ, T, sT, nJ, JOF]`: for each `i < nI`, a call of gather
  `T[i·cJ + j] := sT[i·nJ + JOF[j]]` (`sr2lkrtTcp_meets`).
* `sr2lkrtSpBody` args `[n, DST, SRC]`: `DST[2j] := SRC[j]`, `DST[2j + 1] := 0`
  (`sr2lkrtSp_meets`).
-/

namespace APSPResearch.Modular.SharedRows

open Light

theorem sr2lkrt_args4 {lim : Limits} {σ : State} {a1 a2 a3 a4 : Expr} {z1 z2 z3 z4 : ℤ}
    (h1 : a1.Gives lim σ z1) (h2 : a2.Gives lim σ z2) (h3 : a3.Gives lim σ z3)
    (h4 : a4.Gives lim σ z4) :
    (∀ e ∈ [a1, a2, a3, a4], e.Safe lim σ) ∧
      [a1, a2, a3, a4].map (·.val σ) = [z1, z2, z3, z4] := by
  refine ⟨fun e he => ?_, by simp [h1.2, h2.2, h3.2, h4.2]⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl
  exacts [h1.1, h2.1, h3.1, h4.1]

/-- Args `[n, OP, EO, RS, RE]`; local `5` the counter. -/
def sr2lkrtOpBody (pF : ℕ) : Stmt :=
  Stmt.for 5 (v 0) (.call pF [v 1 +' M (v 2 +' v 5), M (v 4 +' v 5) -' M (v 3 +' v 5),
    M (v 3 +' v 5), k 1] 6) ;;
  .set 0 (k 0)

def sr2lkrtOpT (ln : ℕ → ℕ) (n : ℕ) : ℕ := 30 * sr2lkrtPre ln n + 40 * n + 10

theorem sr2lkrtOp_meets {lim : Limits} {P : Program} {p pF d : ℕ}
    (hp : P[p]? = some (sr2lkrtOpBody pF)) (hF : P[pF]? = some sr2lkrtFillBody)
    (hd : d < lim.depth) {μ : ℕ → ℤ} {n OP EO RS RE : ℕ} (rs ln : ℕ → ℕ)
    (hlay : EO + n ≤ OP ∧ RS + n ≤ OP ∧ RE + n ≤ OP ∧ OP + sr2lkrtPre ln n ≤ lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word)
    (hv : ∀ ρ < n, μ (EO + ρ) = (sr2lkrtPre ln ρ : ℤ) ∧ μ (RS + ρ) = (rs ρ : ℤ) ∧
      μ (RE + ρ) = ((rs ρ + ln ρ : ℕ) : ℤ) ∧ ((rs ρ + ln ρ : ℕ) : ℤ) ≤ lim.word) :
    Meets lim P p d [(n : ℤ), (OP : ℤ), (EO : ℤ), (RS : ℤ), (RE : ℤ)] μ (sr2lkrtOpT ln n)
      fun r μ' => r = 0 ∧
        (∀ ρ < n, ∀ c < ln ρ, μ' (OP + (sr2lkrtPre ln ρ + c)) = ((rs ρ + c : ℕ) : ℤ)) ∧
        ∀ x, x < OP ∨ OP + sr2lkrtPre ln n ≤ x → μ' x = μ x := by
  obtain ⟨l1, l2, l3, l4⟩ := hlay
  refine Meets.of_body hp ?_
  unfold sr2lkrtOpBody
  set A : List ℤ := [(n : ℤ), (OP : ℤ), (EO : ℤ), (RS : ℤ), (RE : ℤ)] with hA
  have hn : (n : ℤ) ≤ lim.word := by push_cast; omega
  have hpre : ∀ ρ ≤ n, sr2lkrtPre ln ρ ≤ sr2lkrtPre ln n := fun ρ h => sr2lkrtPre_mono ln h
  let I : ℕ → State → Prop := fun ρ σ => ∃ (loc μc : ℕ → ℤ), σ = ⟨loc, μc⟩ ∧
    (∀ t < 5, loc t = A.getD t 0) ∧
    (∀ ρ' < ρ, ∀ c < ln ρ', μc (OP + (sr2lkrtPre ln ρ' + c)) = ((rs ρ' + c : ℕ) : ℤ)) ∧
    (∀ x, x < OP ∨ OP + sr2lkrtPre ln ρ ≤ x → μc x = μ x)
  refine Ends.next (30 * sr2lkrtPre ln n + 40 * n + 6)
    (Ends.forVar I n (fun ρ => 30 * ln ρ + 32) ?start ?round ?done ?bound hn ?time)
    (by unfold sr2lkrtOpT; omega)
  case time =>
    simp only [Expr.cost, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
      smul_eq_mul, ← Finset.mul_sum, sr2lkrtPre]
    omega
  case start =>
    refine ⟨_, μ, rfl, fun t ht => ?_, fun ρ' h => absurd h (by omega), fun _ _ => rfl⟩
    simp only [Function.update_apply]; rw [if_neg (by omega)]; rfl
  case bound =>
    rintro ρ σ - - ⟨loc, μc, rfl, hl, -⟩
    exact ⟨trivial, by show loc 0 = n; rw [hl 0 (by omega)]; rfl⟩
  case done =>
    rintro σ - ⟨loc, μc, rfl, hl, hw, hfr⟩
    exact Ends.setLast ⟨by simp [Expr.val], hw, hfr⟩ (by simp [Expr.Safe]; omega)
      (by simp [Expr.cost, sr2lkrtOpT])
  case round =>
    rintro ρ σ hρ h5 ⟨loc, μc, rfl, hl, hw, hfr⟩
    replace h5 : loc 5 = ρ := h5
    obtain ⟨v1, v2, v3, v4⟩ := hv ρ hρ
    have hρ1 := hpre (ρ + 1) hρ
    rw [sr2lkrtPre_succ] at hρ1
    have e1 : loc 1 = OP := by rw [hl 1 (by omega)]; rfl
    have e2 : loc 2 = EO := by rw [hl 2 (by omega)]; rfl
    have e3 : loc 3 = RS := by rw [hl 3 (by omega)]; rfl
    have e4 : loc 4 = RE := by rw [hl 4 (by omega)]; rfl
    have r2 : μc (EO + ρ) = (sr2lkrtPre ln ρ : ℤ) := by rw [hfr _ (Or.inl (by omega)), v1]
    have r3 : μc (RS + ρ) = (rs ρ : ℤ) := by rw [hfr _ (Or.inl (by omega)), v2]
    have r4 : μc (RE + ρ) = ((rs ρ + ln ρ : ℕ) : ℤ) := by rw [hfr _ (Or.inl (by omega)), v3]
    have ab : ∀ a : ℕ, a ≤ lim.space → |((a : ℕ) : ℤ)| ≤ lim.word := fun a ha => by
      rw [abs_le]; constructor <;> push_cast <;> omega
    have g2 : (v 2 +' v 5).Gives lim ⟨loc, μc⟩ ((EO + ρ : ℕ) : ℤ) :=
      sr2lkrt_gadd (sr2lkrt_gv e2) (sr2lkrt_gv h5) (by push_cast; ring) (ab _ (by omega))
    have g3 : (v 3 +' v 5).Gives lim ⟨loc, μc⟩ ((RS + ρ : ℕ) : ℤ) :=
      sr2lkrt_gadd (sr2lkrt_gv e3) (sr2lkrt_gv h5) (by push_cast; ring) (ab _ (by omega))
    have g4 : (v 4 +' v 5).Gives lim ⟨loc, μc⟩ ((RE + ρ : ℕ) : ℤ) :=
      sr2lkrt_gadd (sr2lkrt_gv e4) (sr2lkrt_gv h5) (by push_cast; ring) (ab _ (by omega))
    have hrw : ((rs ρ : ℕ) : ℤ) ≤ lim.word := by push_cast at v4 ⊢; omega
    refine Ends.callLast (sr2lkrtFill_meets (d := d + 1) hF (A := OP + sr2lkrtPre ln ρ)
      (n := ln ρ) (c := rs ρ) (e := 1) (by omega) hsw (by simpa using v4))
      (fun r μ' ⟨_, hfill, hfr'⟩ => ?_)
      (sr2lkrt_args4
        (sr2lkrt_gadd (sr2lkrt_gv e1) (sr2lkrt_gM g2 (by omega) r2) (by push_cast; ring)
          (ab _ (by omega)))
        (sr2lkrt_gsub (sr2lkrt_gM g4 (by omega) r4) (sr2lkrt_gM g3 (by omega) r3)
          (by push_cast; ring) (ab _ (by omega)))
        (sr2lkrt_gM g3 (by omega) r3) (sr2lkrt_gk (by push_cast; omega)))
      hd (by simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Expr.cost,
        sr2lkrtLoopT]; omega)
    refine ⟨by simp [h5], _, _, rfl, fun t ht => ?_, fun ρ' hρ' c hc => ?_, fun x hx => ?_⟩
    · simp only [Function.update_apply]; rw [if_neg (by omega), if_neg (by omega)]; exact hl t ht
    · rcases Nat.lt_or_ge ρ' ρ with h | h
      · have := hpre (ρ' + 1) (by omega)
        have := sr2lkrtPre_mono ln (show ρ' + 1 ≤ ρ by omega)
        rw [sr2lkrtPre_succ] at this
        show μ' _ = _
        rw [hfr' _ (Or.inl (by omega))]; exact hw ρ' h c hc
      · obtain rfl : ρ' = ρ := by omega
        show μ' _ = _
        rw [← add_assoc, hfill c hc]; simp
    · rw [sr2lkrtPre_succ] at hx
      show μ' _ = _
      rw [hfr' _ (by omega), hfr _ (by omega)]

/-- Args `[nI, cJ, T, sT, nJ, JOF]`; local `6` the counter. -/
def sr2lkrtTcpBody (pG : ℕ) : Stmt :=
  Stmt.for 6 (v 0) (.call pG [v 1, v 2 +' v 1 *' v 6, v 3 +' v 4 *' v 6, v 5] 7) ;;
  .set 0 (k 0)

def sr2lkrtTcpT (nI cJ : ℕ) : ℕ := nI * (30 * cJ + 32) + 10

theorem sr2lkrtTcp_meets {lim : Limits} {P : Program} {p pG d : ℕ}
    (hp : P[p]? = some (sr2lkrtTcpBody pG)) (hG : P[pG]? = some sr2lkrtGatherBody)
    (hd : d < lim.depth) {μ : ℕ → ℤ} {nI cJ T sT nJ JOF : ℕ} (jf : ℕ → ℕ)
    (hlay : JOF + cJ ≤ T ∧ sT + nI * nJ ≤ T ∧ T + nI * cJ ≤ lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hn : (nI : ℤ) ≤ lim.word)
    (hj : ∀ j < cJ, μ (JOF + j) = (jf j : ℤ) ∧ jf j < nJ)
    (hs : ∀ q < nI * nJ, |μ (sT + q)| ≤ lim.word) :
    Meets lim P p d [(nI : ℤ), (cJ : ℤ), (T : ℤ), (sT : ℤ), (nJ : ℤ), (JOF : ℤ)] μ
      (sr2lkrtTcpT nI cJ) fun r μ' => r = 0 ∧
        (∀ i < nI, ∀ j < cJ, μ' (T + i * cJ + j) = μ (sT + (i * nJ + jf j))) ∧
        ∀ x, x < T ∨ T + nI * cJ ≤ x → μ' x = μ x := by
  obtain ⟨l1, l2, l3⟩ := hlay
  refine Meets.of_body hp ?_
  unfold sr2lkrtTcpBody
  set A : List ℤ := [(nI : ℤ), (cJ : ℤ), (T : ℤ), (sT : ℤ), (nJ : ℤ), (JOF : ℤ)] with hA
  let I : ℕ → State → Prop := fun i σ => ∃ (loc μc : ℕ → ℤ), σ = ⟨loc, μc⟩ ∧
    (∀ t < 6, loc t = A.getD t 0) ∧
    (∀ i' < i, ∀ j < cJ, μc (T + i' * cJ + j) = μ (sT + (i' * nJ + jf j))) ∧
    (∀ x, x < T ∨ T + i * cJ ≤ x → μc x = μ x)
  refine Ends.next (nI * (30 * cJ + 32) + 6)
    (Ends.forVar I nI (fun _ => 30 * cJ + 24) ?start ?round ?done ?bound hn ?time)
    (by unfold sr2lkrtTcpT; omega)
  case time =>
    simp only [Expr.cost, Finset.sum_const, Finset.card_range, smul_eq_mul]
    ring_nf; omega
  case start =>
    refine ⟨_, μ, rfl, fun t ht => ?_, fun i' h => absurd h (by omega), fun _ _ => rfl⟩
    simp only [Function.update_apply]; rw [if_neg (by omega)]; rfl
  case bound =>
    rintro i σ - - ⟨loc, μc, rfl, hl, -⟩
    exact ⟨trivial, by show loc 0 = nI; rw [hl 0 (by omega)]; rfl⟩
  case done =>
    rintro σ - ⟨loc, μc, rfl, hl, hw, hfr⟩
    exact Ends.setLast ⟨by simp [Expr.val], hw, hfr⟩ (by simp [Expr.Safe]; omega)
      (by simp [Expr.cost, sr2lkrtTcpT])
  case round =>
    rintro i σ hi h6 ⟨loc, μc, rfl, hl, hw, hfr⟩
    replace h6 : loc 6 = i := h6
    have e1 : loc 1 = cJ := by rw [hl 1 (by omega)]; rfl
    have e2 : loc 2 = T := by rw [hl 2 (by omega)]; rfl
    have e3 : loc 3 = sT := by rw [hl 3 (by omega)]; rfl
    have e4 : loc 4 = nJ := by rw [hl 4 (by omega)]; rfl
    have e5 : loc 5 = JOF := by rw [hl 5 (by omega)]; rfl
    have hic : (i + 1) * cJ ≤ nI * cJ := Nat.mul_le_mul_right _ (by omega)
    have hin : (i + 1) * nJ ≤ nI * nJ := Nat.mul_le_mul_right _ (by omega)
    have ab : ∀ a : ℕ, a ≤ lim.space → |((a : ℕ) : ℤ)| ≤ lim.word := fun a ha => by
      rw [abs_le]; constructor <;> push_cast <;> omega
    have hsT : sT + nI * nJ ≤ lim.space := by omega
    have hab : ∀ a b : ℕ, a * b ≤ lim.space → |((a : ℤ) * (b : ℤ))| ≤ lim.word := fun a b h => by
      have := ab (a * b) h; push_cast at this; exact this
    rw [add_mul] at hic hin
    have hb1 : cJ * i ≤ lim.space := by rw [Nat.mul_comm]; omega
    have hb3 : nJ * i ≤ lim.space := by rw [Nat.mul_comm]; omega
    refine Ends.callLast (sr2lkrtGather_meets (d := d + 1) hG (n := cJ) (DST := T + i * cJ)
      (SRC := sT + i * nJ) (IDX := JOF) jf (by omega) hsw (by omega)
      (fun j hjc => ?_)) (fun r μ' ⟨_, hg, hfr'⟩ => ?_)
      (sr2lkrt_args4 (sr2lkrt_gv e1)
        (sr2lkrt_gadd (sr2lkrt_gv e2) (sr2lkrt_gmul (z := ((cJ * i : ℕ) : ℤ)) (sr2lkrt_gv e1)
          (sr2lkrt_gv h6) (by push_cast; ring) (ab _ hb1)) (by push_cast; ring)
          (ab _ (by omega)))
        (sr2lkrt_gadd (sr2lkrt_gv e3) (sr2lkrt_gmul (z := ((nJ * i : ℕ) : ℤ)) (sr2lkrt_gv e4)
          (sr2lkrt_gv h6) (by push_cast; ring) (ab _ hb3)) (by push_cast; ring)
          (ab _ (by omega)))
        (sr2lkrt_gv e5))
      hd (by simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Expr.cost,
        sr2lkrtLoopT]; omega)
    · obtain ⟨hj1, hj2⟩ := hj j hjc
      have : i * nJ + jf j < nI * nJ := by omega
      refine ⟨by rw [hfr _ (Or.inl (by omega))]; exact hj1, by omega, ?_⟩
      rw [hfr _ (Or.inl (by omega))]
      have := hs (i * nJ + jf j) this; rwa [← add_assoc] at this
    refine ⟨by simp [h6], _, _, rfl, fun t ht => ?_, fun i' hi' j hj' => ?_, fun x hx => ?_⟩
    · simp only [Function.update_apply]; rw [if_neg (by omega), if_neg (by omega)]; exact hl t ht
    · show μ' _ = _
      rcases Nat.lt_or_ge i' i with h | h
      · have : (i' + 1) * cJ ≤ i * cJ := Nat.mul_le_mul_right _ (by omega)
        rw [add_mul] at this
        rw [hfr' _ (Or.inl (by omega))]; exact hw i' h j hj'
      · obtain rfl : i' = i := by omega
        rw [hg j hj', hfr _ (Or.inl (by
          have := (hj j hj').2
          have : i' * nJ + jf j < nI * nJ := by omega
          omega)), add_assoc]
    · show μ' _ = _
      rw [add_mul] at hx
      rw [hfr' _ (by omega), hfr _ (by omega)]

/-- Args `[n, DST, SRC]`; local `3` the counter. -/
def sr2lkrtSpBody : Stmt :=
  Stmt.for 3 (v 0) (.store (v 1 +' k 2 *' v 3) (M (v 2 +' v 3)) ;;
    .store (v 1 +' k 2 *' v 3 +' k 1) (k 0)) ;;
  .set 0 (k 0)

theorem sr2lkrtSp_meets {lim : Limits} {P : Program} {p d : ℕ}
    (hp : P[p]? = some sr2lkrtSpBody) {μ : ℕ → ℤ} {n DST SRC : ℕ}
    (hlay : SRC + n ≤ DST ∧ DST + 2 * n ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word)
    (hv : ∀ j < n, |μ (SRC + j)| ≤ lim.word) :
    Meets lim P p d [(n : ℤ), (DST : ℤ), (SRC : ℤ)] μ (sr2lkrtLoopT n) fun r μ' => r = 0 ∧
      (∀ j < n, μ' (DST + 2 * j) = μ (SRC + j) ∧ μ' (DST + 2 * j + 1) = 0) ∧
      ∀ x, x < DST ∨ DST + 2 * n ≤ x → μ' x = μ x := by
  obtain ⟨l1, l2⟩ := hlay
  refine Meets.of_body hp ?_
  unfold sr2lkrtSpBody
  set A : List ℤ := [(n : ℤ), (DST : ℤ), (SRC : ℤ)] with hA
  have hn : (n : ℤ) ≤ lim.word := by push_cast; omega
  let I : ℕ → State → Prop := fun i σ =>
    (∀ t < 3, σ.loc t = A.getD t 0) ∧
    (∀ j < i, σ.mem (DST + 2 * j) = μ (SRC + j) ∧ σ.mem (DST + 2 * j + 1) = 0) ∧
    (∀ x, x < DST ∨ DST + 2 * i ≤ x → σ.mem x = μ x)
  refine Ends.next (27 * n + 6)
    (Ends.forVar I n (fun _ => 19) ?start ?round ?done ?bound hn ?time)
    (by unfold sr2lkrtLoopT; omega)
  case time =>
    simp only [Expr.cost, Finset.sum_const, Finset.card_range, smul_eq_mul]; omega
  case start =>
    refine ⟨fun t ht => ?_, fun j h => absurd h (by omega), fun _ _ => rfl⟩
    simp only [Function.update_apply]; rw [if_neg (by omega)]; rfl
  case bound =>
    rintro i σ - - ⟨hl, -⟩
    exact ⟨trivial, by show σ.loc 0 = n; rw [hl 0 (by omega)]; rfl⟩
  case done =>
    rintro σ - ⟨hl, hw, hfr⟩
    exact Ends.setLast (loc := σ.loc) (μ := σ.mem) ⟨by simp [Expr.val], hw, hfr⟩
      (by simp [Expr.Safe]; omega) (by simp [Expr.cost, sr2lkrtLoopT]; omega)
  case round =>
    rintro i σ hi h3 ⟨hl, hw, hfr⟩
    have e1 : σ.loc 1 = DST := by rw [hl 1 (by omega)]; rfl
    have e2 : σ.loc 2 = SRC := by rw [hl 2 (by omega)]; rfl
    have ab : ∀ a : ℕ, a ≤ lim.space → |((a : ℕ) : ℤ)| ≤ lim.word := fun a ha => by
      rw [abs_le]; constructor <;> push_cast <;> omega
    have g2 : (k 2 *' v 3).Gives lim σ ((2 * i : ℕ) : ℤ) :=
      sr2lkrt_gmul (sr2lkrt_gk (by push_cast; omega)) (sr2lkrt_gv h3) (by push_cast; ring)
        (ab _ (by omega))
    have rd : σ.mem (SRC + i) = μ (SRC + i) := hfr _ (Or.inl (by omega))
    refine Ends.block (Stmt.Runs.seq (sr2lkrt_rstore (DST + 2 * i) (μ (SRC + i))
      (sr2lkrt_gadd (sr2lkrt_gv e1) g2 (by push_cast; ring) (ab _ (by omega)))
      (sr2lkrt_gM (sr2lkrt_gadd (sr2lkrt_gv e2) (sr2lkrt_gv h3) (by push_cast; ring)
        (ab _ (by omega))) (by omega) rd) (by omega)
      (sr2lkrt_rstore (DST + 2 * i + 1) 0
        (sr2lkrt_gadd (sr2lkrt_gadd (sr2lkrt_gv e1) g2 rfl (ab _ (by omega)))
          (sr2lkrt_gk (by push_cast; omega)) (by push_cast; ring) (ab _ (by omega)))
        (sr2lkrt_gk (by push_cast; omega)) (by omega) ?_))) (by simp [Expr.cost])
    refine ⟨h3, fun t ht => ?_, fun j hj => ?_, fun x hx => ?_⟩
    · show Function.update σ.loc 3 _ t = _
      rw [Function.update_apply, if_neg (by omega)]; exact hl t ht
    · show Function.update (Function.update σ.mem _ _) _ _ _ = _ ∧
        Function.update (Function.update σ.mem _ _) _ _ _ = _
      rcases Nat.lt_or_ge j i with h | h
      · simp (disch := (set_option lincert false in omega)) only [sr2lkrt_upd_ne]; exact hw j h
      · obtain rfl : j = i := by omega
        simp (disch := (set_option lincert false in omega)) only [sr2lkrt_upd_ne, sr2lkrt_upd_eq]; simp
    · show Function.update (Function.update σ.mem _ _) _ _ _ = _
      simp (disch := (set_option lincert false in omega)) only [sr2lkrt_upd_ne]; exact hfr x (by omega)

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
# Shared-rows 2.8532298: kind RAM library, one tuple (`ModSr2LayKindRamLibTupsTp`)

Prefix `sr2lkrt`. **`sr2lkrtTp_meets`**: the procedure `sr2lkrtTpBody` writes one tuple. It
allocates upward from `FREE`: the `T` copy, the row starts `RS` and ends `RE`, the read offsets `EO`,
the original positions `OP`, the reads `EI`, `ED`, the pairs `EP`, the identity `ID`, and the local
slot offsets `LO`. It then stores the 16 header words at `H` and returns the new free pointer
`sr2lkrtTpEnd`. The inputs are abstract: `vf ρ` is the source vertex of row `ρ`, `jf j'` the source
column, and `eo v` the source `E_OFF` word.

Args `sr2lkrtTpA` = `[FREE, H, nI, cR, cJ, nJ, POP, VOF, JOF, SIG, NSIG, SBT, sT, sEO, sEI, sED,
LOFFG, KEYS, GOFF, LPG]`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- Procedure numbers: Tcp, gather, Psd, Op, Sp, fill, shift. -/
structure Sr2lkrtTpProcs where
  tcp : ℕ
  gat : ℕ
  psd : ℕ
  op : ℕ
  sp : ℕ
  fill : ℕ
  sh : ℕ

/-- Locals: `20 T, 21 RS, 22 RE, 23 EO, 24 tot, 25 OP, 26 EI, 27 ED, 28 EP, 29 ID, 30 LO,
31 base, 32` scratch. -/
def sr2lkrtTpBody (q : Sr2lkrtTpProcs) : Stmt :=
  .set 20 (v 0) ;; .set 21 (v 20 +' v 2 *' v 4) ;; .set 22 (v 21 +' v 3) ;;
  .set 23 (v 22 +' v 3) ;;
  .call q.tcp [v 2, v 4, v 20, v 12, v 5, v 8] 32 ;;
  .call q.gat [v 3, v 21, v 13, v 7] 32 ;;
  .call q.gat [v 3, v 22, v 13 +' k 1, v 7] 32 ;;
  .call q.psd [v 3, v 23, v 21, v 22] 24 ;;
  .set 25 (v 23 +' v 3 +' k 1) ;; .set 26 (v 25 +' v 24) ;; .set 27 (v 26 +' v 24) ;;
  .set 28 (v 27 +' v 24) ;; .set 29 (v 28 +' k 2 *' v 24) ;; .set 30 (v 29 +' v 24 +' k 1) ;;
  .call q.op [v 3, v 25, v 23, v 21, v 22] 32 ;;
  .call q.gat [v 24, v 26, v 14, v 25] 32 ;;
  .call q.gat [v 24, v 27, v 15, v 25] 32 ;;
  .call q.sp [v 24, v 28, v 25] 32 ;;
  .call q.fill [v 29, v 24 +' k 1, k 0, k 1] 32 ;;
  .set 31 (M (v 16 +' v 11)) ;;
  .call q.sh [v 3 *' v 4 +' k 1, v 30, v 16 +' v 11, v 31] 32 ;;
  .store (v 1) (v 6) ;; .store (v 1 +' k 1) (v 3) ;; .store (v 1 +' k 2) (v 2) ;;
  .store (v 1 +' k 3) (v 4) ;; .store (v 1 +' k 4) (v 20) ;; .store (v 1 +' k 5) (v 23) ;;
  .store (v 1 +' k 6) (v 26) ;; .store (v 1 +' k 7) (v 27) ;; .store (v 1 +' k 8) (v 30) ;;
  .store (v 1 +' k 9) (v 17 +' v 31) ;; .store (v 1 +' k 10) (v 29) ;;
  .store (v 1 +' k 11) (v 28) ;; .store (v 1 +' k 12) (v 18 +' v 31) ;;
  .store (v 1 +' k 13) (v 19) ;; .store (v 1 +' k 14) (v 9) ;; .store (v 1 +' k 15) (v 10) ;;
  .set 0 (v 30 +' v 3 *' v 4 +' k 1)

def sr2lkrtTpA (FREE H nI cR cJ nJ POP VOF JOF SIG NSIG SBT sT sEO sEI sED LOFFG KEYS GOFF LPG : ℕ) :
    List ℤ :=
  [FREE, H, nI, cR, cJ, nJ, POP, VOF, JOF, SIG, NSIG, SBT, sT, sEO, sEI, sED, LOFFG, KEYS, GOFF,
    LPG].map fun x : ℕ => (x : ℤ)

/-- Row lengths. -/
def sr2lkrtTrl (vf eo : ℕ → ℕ) (ρ : ℕ) : ℕ := eo (vf ρ + 1) - eo (vf ρ)

/-- The new free pointer. -/
def sr2lkrtTpEnd (FREE nI cR cJ tot : ℕ) : ℕ :=
  FREE + nI * cJ + 3 * cR + 1 + 6 * tot + 1 + (cR * cJ + 1)

/-- Time of one tuple. -/
def sr2lkrtTpT (nI cR cJ tot : ℕ) : ℕ :=
  sr2lkrtTcpT nI cJ + 2 * sr2lkrtLoopT cR + sr2lkrtPsdT cR + (30 * tot + 40 * cR + 10) +
    3 * sr2lkrtLoopT tot + sr2lkrtLoopT (tot + 1) + sr2lkrtLoopT (cR * cJ + 1) + 600

/-- The inputs of one tuple. -/
structure Sr2lkrtTpIn (lim : Limits) (μ : ℕ → ℤ)
    (FREE H nI cR cJ nJ VOF JOF SBT sT sEO sEI sED LOFFG KEYS GOFF : ℕ)
    (vf jf eo : ℕ → ℕ) : Prop where
  lay : H + 16 ≤ FREE ∧ VOF + cR ≤ FREE ∧ JOF + cJ ≤ FREE ∧ sT + nI * nJ ≤ FREE ∧
    LOFFG + SBT + cR * cJ + 1 ≤ FREE ∧
    sr2lkrtTpEnd FREE nI cR cJ (sr2lkrtPre (sr2lkrtTrl vf eo) cR) ≤ lim.space
  sw : (lim.space : ℤ) ≤ lim.word
  nw : (nI : ℤ) ≤ lim.word
  rows : ∀ ρ < cR, μ (VOF + ρ) = (vf ρ : ℤ) ∧ μ (sEO + vf ρ) = (eo (vf ρ) : ℤ) ∧
    μ (sEO + 1 + vf ρ) = (eo (vf ρ + 1) : ℤ) ∧ eo (vf ρ) ≤ eo (vf ρ + 1) ∧
    sEO + 1 + vf ρ < FREE ∧ sEI + eo (vf ρ + 1) ≤ FREE ∧ sED + eo (vf ρ + 1) ≤ FREE ∧
    ((eo (vf ρ + 1) : ℕ) : ℤ) ≤ lim.word ∧
    ∀ q < eo (vf ρ + 1), |μ (sEI + q)| ≤ lim.word ∧ |μ (sED + q)| ≤ lim.word
  cols : ∀ j < cJ, μ (JOF + j) = (jf j : ℤ) ∧ jf j < nJ
  tv : ∀ q < nI * nJ, |μ (sT + q)| ≤ lim.word
  lof : ∀ idx ≤ cR * cJ, 0 ≤ μ (LOFFG + SBT + idx) ∧ μ (LOFFG + SBT + idx) ≤ lim.word
  base : |(KEYS : ℤ) + μ (LOFFG + SBT)| ≤ lim.word ∧ |(GOFF : ℤ) + μ (LOFFG + SBT)| ≤ lim.word
  seo : sEO + 1 ≤ FREE

theorem sr2lkrt_pre_split' (dd : ℕ → ℕ) {n p : ℕ} (hp : p < sr2lkrtPre dd n) :
    ∃ ρ < n, sr2lkrtPre dd ρ ≤ p ∧ p < sr2lkrtPre dd ρ + dd ρ := by
  induction n with
  | zero => simp [sr2lkrtPre] at hp
  | succ n ih =>
    rw [sr2lkrtPre_succ] at hp
    by_cases h : p < sr2lkrtPre dd n
    · obtain ⟨ρ, hρ, a, b⟩ := ih h; exact ⟨ρ, by omega, a, b⟩
    · exact ⟨n, by omega, by omega, hp⟩

theorem sr2lkrt_argsC {lim : Limits} {σ : State} {e : Expr} {es : List Expr} {z : ℤ}
    {zs : List ℤ} (h : e.Gives lim σ z)
    (hs : (∀ e' ∈ es, e'.Safe lim σ) ∧ es.map (·.val σ) = zs) :
    (∀ e' ∈ e :: es, e'.Safe lim σ) ∧ (e :: es).map (·.val σ) = z :: zs := by
  refine ⟨fun e' he' => ?_, by simp [h.2, hs.2]⟩
  rcases List.mem_cons.1 he' with rfl | h'
  · exact h.1
  · exact hs.1 e' h'

theorem sr2lkrt_argsN {lim : Limits} {σ : State} :
    (∀ e' ∈ ([] : List Expr), e'.Safe lim σ) ∧ ([] : List Expr).map (·.val σ) = [] :=
  ⟨fun _ h => absurd h (List.not_mem_nil), rfl⟩

/-- Local lookups through `Function.update` and the argument frame. -/
macro "sr2lkrt_l" : tactic => `(tactic| (simp (disch := ram_ne) only
  [APSPResearch.Modular.SharedRows.sr2lkrt_upd_ne, APSPResearch.Modular.SharedRows.sr2lkrt_upd_eq,
   Light.frame, APSPResearch.Modular.SharedRows.sr2lkrtTpA, List.map_cons, List.map_nil,
   List.getD_cons_succ, List.getD_cons_zero]) <;> rfl)

macro "sr2lkrt_tm" : tactic => `(tactic| (simp only [APSPResearch.Modular.SharedRows.sr2lkrtTpT,
  APSPResearch.Modular.SharedRows.sr2lkrtOpT,
  Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega))

/-- The memory after one tuple. -/
def Sr2lkrtTpOut (μ μ' : ℕ → ℤ) (FREE H nI cR cJ nJ POP SIG NSIG SBT sT sEI sED LOFFG KEYS GOFF LPG : ℕ)
    (vf jf eo : ℕ → ℕ) : Prop :=
  let rl := sr2lkrtTrl vf eo
  let tot := sr2lkrtPre rl cR
  let EO := FREE + nI * cJ + 2 * cR
  let EI := EO + cR + 1 + tot
  let ED := EI + tot
  let EP := ED + tot
  let ID := EP + 2 * tot
  let LO := ID + tot + 1
  (∀ i < nI, ∀ j < cJ, μ' (FREE + i * cJ + j) = μ (sT + (i * nJ + jf j))) ∧
  (∀ ρ ≤ cR, μ' (EO + ρ) = (sr2lkrtPre rl ρ : ℤ)) ∧
  (∀ ρ < cR, ∀ c < rl ρ, μ' (EI + (sr2lkrtPre rl ρ + c)) = μ (sEI + (eo (vf ρ) + c)) ∧
    μ' (ED + (sr2lkrtPre rl ρ + c)) = μ (sED + (eo (vf ρ) + c)) ∧
    μ' (EP + 2 * (sr2lkrtPre rl ρ + c)) = ((eo (vf ρ) + c : ℕ) : ℤ) ∧
    μ' (EP + 2 * (sr2lkrtPre rl ρ + c) + 1) = 0) ∧
  (∀ p ≤ tot, μ' (ID + p) = (p : ℤ)) ∧
  (∀ idx ≤ cR * cJ, μ' (LO + idx) = μ (LOFFG + SBT + idx) - μ (LOFFG + SBT)) ∧
  (μ' H = POP ∧ μ' (H + 1) = cR ∧ μ' (H + 2) = nI ∧ μ' (H + 3) = cJ ∧ μ' (H + 4) = FREE ∧
    μ' (H + 5) = EO ∧ μ' (H + 6) = EI ∧ μ' (H + 7) = ED ∧ μ' (H + 8) = LO ∧
    μ' (H + 9) = KEYS + μ (LOFFG + SBT) ∧ μ' (H + 10) = ID ∧ μ' (H + 11) = EP ∧
    μ' (H + 12) = GOFF + μ (LOFFG + SBT) ∧ μ' (H + 13) = LPG ∧ μ' (H + 14) = SIG ∧
    μ' (H + 15) = NSIG) ∧
  ∀ x, (x < FREE ∧ (x < H ∨ H + 16 ≤ x)) ∨ LO + cR * cJ + 1 ≤ x → μ' x = μ x

set_option maxHeartbeats 4000000 in
/-- **One tuple.** -/
theorem sr2lkrtTp_meets {lim : Limits} {P : Program} {p d : ℕ} (q : Sr2lkrtTpProcs)
    (hp : P[p]? = some (sr2lkrtTpBody q)) (hTcp : P[q.tcp]? = some (sr2lkrtTcpBody q.gat))
    (hG : P[q.gat]? = some sr2lkrtGatherBody) (hPsd : P[q.psd]? = some sr2lkrtPsdBody)
    (hOp : P[q.op]? = some (sr2lkrtOpBody q.fill)) (hSp : P[q.sp]? = some sr2lkrtSpBody)
    (hF : P[q.fill]? = some sr2lkrtFillBody) (hSh : P[q.sh]? = some sr2lkrtShiftBody)
    (hd : d + 2 < lim.depth) {μ : ℕ → ℤ}
    {FREE H nI cR cJ nJ POP VOF JOF SIG NSIG SBT sT sEO sEI sED LOFFG KEYS GOFF LPG : ℕ}
    {vf jf eo : ℕ → ℕ}
    (hin : Sr2lkrtTpIn lim μ FREE H nI cR cJ nJ VOF JOF SBT sT sEO sEI sED LOFFG KEYS GOFF
      vf jf eo) :
    Meets lim P p d (sr2lkrtTpA FREE H nI cR cJ nJ POP VOF JOF SIG NSIG SBT sT sEO sEI sED LOFFG
      KEYS GOFF LPG) μ (sr2lkrtTpT nI cR cJ (sr2lkrtPre (sr2lkrtTrl vf eo) cR)) fun r μ' =>
      r = (sr2lkrtTpEnd FREE nI cR cJ (sr2lkrtPre (sr2lkrtTrl vf eo) cR) : ℤ) ∧
        Sr2lkrtTpOut μ μ' FREE H nI cR cJ nJ POP SIG NSIG SBT sT sEI sED LOFFG KEYS GOFF LPG
          vf jf eo := by
  obtain ⟨⟨l1, l2, l3, l4, l5, l6⟩, sw, nw, hrows, hcols, htv, hlof, hbase, l7⟩ := hin
  set rl := sr2lkrtTrl vf eo with hrl
  have hrl1 := hrl
  obtain ⟨tot, htot⟩ : ∃ t, sr2lkrtPre rl cR = t := ⟨_, rfl⟩
  rw [htot] at l6 ⊢
  set RS := FREE + nI * cJ with hRS
  set RE := RS + cR with hRE
  set EO := RE + cR with hEO
  set OP := EO + cR + 1 with hOP
  set EI := OP + tot with hEI
  set ED := EI + tot with hED
  set EP := ED + tot with hEP
  set ID := EP + 2 * tot with hID
  set LO := ID + tot + 1 with hLO
  have hEND : sr2lkrtTpEnd FREE nI cR cJ tot = LO + cR * cJ + 1 := by
    simp only [sr2lkrtTpEnd, hLO, hID, hEP, hED, hEI, hOP, hEO, hRE, hRS]; ring
  rw [hEND] at l6 ⊢
  have ab : ∀ a : ℕ, a ≤ lim.space → |((a : ℕ) : ℤ)| ≤ lim.word := fun a ha => by
    rw [abs_le]; constructor <;> push_cast <;> omega
  have kw : ∀ c : ℕ, c ≤ 16 → ((c : ℕ) : ℤ) ≤ lim.word := fun c hc => by
    have : 16 ≤ lim.space := by omega
    push_cast; omega
  refine Meets.of_body hp ?_
  unfold sr2lkrtTpBody
  ram_apply RamLib.Ends.ramStartList
  -- addresses
  ram_refine RamLib.Ends.setAdd (FREE : ℤ) (sr2lkrt_gv (by sr2lkrt_l)) ?_
  ram_refine RamLib.Ends.setAdd (RS : ℤ) (sr2lkrt_gadd (sr2lkrt_gv (z := (FREE : ℤ)) (by sr2lkrt_l))
    (sr2lkrt_gmul (z := ((nI * cJ : ℕ) : ℤ)) (sr2lkrt_gv (z := (nI : ℤ)) (by sr2lkrt_l))
      (sr2lkrt_gv (z := (cJ : ℤ)) (by sr2lkrt_l))
      (by push_cast; ring) (ab _ (by omega))) (by rw [hRS]; push_cast; ring) (ab _ (by omega))) ?_
  ram_refine RamLib.Ends.setAdd (RE : ℤ) (sr2lkrt_gadd (sr2lkrt_gv (z := (RS : ℤ)) (by sr2lkrt_l))
    (sr2lkrt_gv (z := (cR : ℤ)) (by sr2lkrt_l)) (by rw [hRE]; push_cast; ring) (ab _ (by omega))) ?_
  ram_refine RamLib.Ends.setAdd (EO : ℤ) (sr2lkrt_gadd (sr2lkrt_gv (z := (RE : ℤ)) (by sr2lkrt_l))
    (sr2lkrt_gv (z := (cR : ℤ)) (by sr2lkrt_l)) (by rw [hEO]; push_cast; ring) (ab _ (by omega))) ?_
  -- T copy
  ram_refine RamLib.Ends.callAdd (sr2lkrtTcp_meets (d := d + 1) hTcp hG (by omega) (μ := μ) (nI := nI)
    (cJ := cJ) (T := FREE) (sT := sT) (nJ := nJ) (JOF := JOF) jf
    ⟨by omega, by omega, by omega⟩ sw nw hcols htv) (by omega) (sr2lkrt_argsC (sr2lkrt_gv (by sr2lkrt_l)) (sr2lkrt_argsC (sr2lkrt_gv (by sr2lkrt_l))
      (sr2lkrt_argsC (sr2lkrt_gv (by sr2lkrt_l)) (sr2lkrt_argsC (sr2lkrt_gv (by sr2lkrt_l))
        (sr2lkrt_argsC (sr2lkrt_gv (by sr2lkrt_l)) (sr2lkrt_argsC (sr2lkrt_gv (by sr2lkrt_l))
          sr2lkrt_argsN)))))) (fun r μ1 ⟨_, hT1, hf1⟩ => ?_)
  -- row starts and ends
  have hlow1 : ∀ x, x < FREE → μ1 x = μ x := fun x hx => hf1 x (Or.inl hx)
  ram_refine RamLib.Ends.callAdd (sr2lkrtGather_meets (d := d + 1) hG (μ := μ1) (n := cR) (DST := RS)
    (SRC := sEO) (IDX := VOF) vf (by omega) sw (by omega) (fun j hj => ?_)) (by omega) (sr2lkrt_argsC (sr2lkrt_gv (by sr2lkrt_l)) (sr2lkrt_argsC (sr2lkrt_gv (by sr2lkrt_l))
      (sr2lkrt_argsC (sr2lkrt_gv (by sr2lkrt_l)) (sr2lkrt_argsC (sr2lkrt_gv (by sr2lkrt_l))
        sr2lkrt_argsN)))) (fun r μ2 ⟨_, hRS2, hf2⟩ => ?_)
  · obtain ⟨a1, a2, -, a4, a5, -, -, a8, -⟩ := hrows j hj
    refine ⟨by rw [hlow1 _ (by omega)]; exact a1, by omega, ?_⟩
    rw [hlow1 _ (by omega), a2, abs_le]; constructor <;> push_cast <;> omega
  have hlow2 : ∀ x, x < FREE → μ2 x = μ x := fun x hx => by rw [hf2 x (Or.inl (by omega)), hlow1 x hx]
  ram_refine RamLib.Ends.callAdd (sr2lkrtGather_meets (d := d + 1) hG (μ := μ2) (n := cR) (DST := RE)
    (SRC := sEO + 1) (IDX := VOF) vf (by omega) sw (by omega) (fun j hj => ?_)) (by omega) (sr2lkrt_argsC (sr2lkrt_gv (by sr2lkrt_l)) (sr2lkrt_argsC (sr2lkrt_gv (by sr2lkrt_l))
      (sr2lkrt_argsC (sr2lkrt_gadd (sr2lkrt_gv (z := (sEO : ℤ)) (by sr2lkrt_l))
        (sr2lkrt_gk (kw 1 (by omega))) (by push_cast; ring) (ab _ (by omega)))
        (sr2lkrt_argsC (sr2lkrt_gv (by sr2lkrt_l)) sr2lkrt_argsN)))) (fun r μ3 ⟨_, hRE3, hf3⟩ => ?_)
  · obtain ⟨a1, -, a3, a4, a5, -, -, a8, -⟩ := hrows j hj
    refine ⟨by rw [hlow2 _ (by omega)]; exact a1, by omega, ?_⟩
    rw [hlow2 _ (by omega), a3, abs_le]; constructor <;> push_cast <;> omega
  have hlow3 : ∀ x, x < FREE → μ3 x = μ x := fun x hx => by rw [hf3 x (Or.inl (by omega)), hlow2 x hx]
  -- read offsets
  have hrs : ∀ ρ < cR, μ3 (RS + ρ) = (eo (vf ρ) : ℤ) := fun ρ hρ => by
    rw [hf3 _ (Or.inl (by omega)), hRS2 ρ hρ, hlow1 _ (by have := (hrows ρ hρ).2.2.2.2.1; omega),
      (hrows ρ hρ).2.1]
  have hre : ∀ ρ < cR, μ3 (RE + ρ) = (eo (vf ρ + 1) : ℤ) := fun ρ hρ => by
    rw [hRE3 ρ hρ, hlow2 _ (by have := (hrows ρ hρ).2.2.2.2.1; omega), (hrows ρ hρ).2.2.1]
  ram_refine RamLib.Ends.callAdd (sr2lkrtPsd_meets (d := d + 1) hPsd (μ := μ3) (n := cR) (DST := EO)
    (S1 := RS) (S2 := RE) rl (by omega) sw ⟨by omega, by omega⟩ (fun r hr => ?_)
    (le_trans (by rw [htot]; exact_mod_cast (show tot ≤ lim.space by omega)) sw)) (by omega) (sr2lkrt_argsC (sr2lkrt_gv (by sr2lkrt_l)) (sr2lkrt_argsC (sr2lkrt_gv (by sr2lkrt_l))
      (sr2lkrt_argsC (sr2lkrt_gv (by sr2lkrt_l)) (sr2lkrt_argsC (sr2lkrt_gv (by sr2lkrt_l))
        sr2lkrt_argsN)))) (fun r μ4 ⟨hr4, hEO4, hf4⟩ => ?_)
  · obtain ⟨-, -, -, a4, -, -, -, a8, -⟩ := hrows r hr
    rw [hrs r hr, hre r hr]
    refine ⟨by positivity, by push_cast at a8 ⊢; omega, by positivity, a8, ?_⟩
    simp only [hrl, sr2lkrtTrl]; push_cast [a4]; ring
  rw [htot] at hr4; subst hr4
  have hlow4 : ∀ x, x < FREE → μ4 x = μ x := fun x hx => by rw [hf4 x (Or.inl (by omega)), hlow3 x hx]
  have hrlv : ∀ ρ < cR, eo (vf ρ + 1) = eo (vf ρ) + rl ρ := fun ρ hρ => by
    have := (hrows ρ hρ).2.2.2.1; simp only [hrl, sr2lkrtTrl]; omega
  have hpre1 : ∀ ρ < cR, sr2lkrtPre rl ρ + rl ρ ≤ tot := fun ρ hρ => by
    rw [← sr2lkrtPre_succ, ← htot]; exact sr2lkrtPre_mono _ hρ
  ram_refine RamLib.Ends.setAdd (OP : ℤ) (sr2lkrt_gadd (sr2lkrt_gadd (sr2lkrt_gv (z := (EO : ℤ))
    (by sr2lkrt_l)) (sr2lkrt_gv (z := (cR : ℤ)) (by sr2lkrt_l)) rfl (ab _ (by omega)))
    (sr2lkrt_gk (kw 1 (by omega))) (by rw [hOP]; push_cast; ring) (ab _ (by omega))) ?_
  ram_refine RamLib.Ends.setAdd (EI : ℤ) (sr2lkrt_gadd (sr2lkrt_gv (z := (OP : ℤ)) (by sr2lkrt_l))
    (sr2lkrt_gv (z := (tot : ℤ)) (by sr2lkrt_l)) (by rw [hEI]; push_cast; ring) (ab _ (by omega))) ?_
  ram_refine RamLib.Ends.setAdd (ED : ℤ) (sr2lkrt_gadd (sr2lkrt_gv (z := (EI : ℤ)) (by sr2lkrt_l))
    (sr2lkrt_gv (z := (tot : ℤ)) (by sr2lkrt_l)) (by rw [hED]; push_cast; ring) (ab _ (by omega))) ?_
  ram_refine RamLib.Ends.setAdd (EP : ℤ) (sr2lkrt_gadd (sr2lkrt_gv (z := (ED : ℤ)) (by sr2lkrt_l))
    (sr2lkrt_gv (z := (tot : ℤ)) (by sr2lkrt_l)) (by rw [hEP]; push_cast; ring) (ab _ (by omega))) ?_
  ram_refine RamLib.Ends.setAdd (ID : ℤ) (sr2lkrt_gadd (sr2lkrt_gv (z := (EP : ℤ)) (by sr2lkrt_l))
    (sr2lkrt_gmul (z := ((2 * tot : ℕ) : ℤ)) (sr2lkrt_gk (kw 2 (by omega)))
      (sr2lkrt_gv (z := (tot : ℤ)) (by sr2lkrt_l)) (by push_cast; ring) (ab _ (by omega)))
    (by rw [hID]; push_cast; ring) (ab _ (by omega))) ?_
  ram_refine RamLib.Ends.setAdd (LO : ℤ) (sr2lkrt_gadd (sr2lkrt_gadd (sr2lkrt_gv (z := (ID : ℤ))
    (by sr2lkrt_l)) (sr2lkrt_gv (z := (tot : ℤ)) (by sr2lkrt_l)) rfl (ab _ (by omega)))
    (sr2lkrt_gk (kw 1 (by omega))) (by rw [hLO]; push_cast; ring) (ab _ (by omega))) ?_
  -- original positions
  ram_refine RamLib.Ends.callAdd (sr2lkrtOp_meets (d := d + 1) hOp hF (by omega) (μ := μ4) (n := cR)
    (OP := OP) (EO := EO) (RS := RS) (RE := RE) (fun ρ => eo (vf ρ)) rl
    ⟨by omega, by omega, by omega, by omega⟩ sw (fun ρ hρ => ?_)) (by omega) (sr2lkrt_argsC (sr2lkrt_gv (by sr2lkrt_l)) (sr2lkrt_argsC (sr2lkrt_gv (by sr2lkrt_l))
      (sr2lkrt_argsC (sr2lkrt_gv (by sr2lkrt_l)) (sr2lkrt_argsC (sr2lkrt_gv (by sr2lkrt_l))
        (sr2lkrt_argsC (sr2lkrt_gv (by sr2lkrt_l)) sr2lkrt_argsN))))) (fun r μ5 ⟨_, hOP5, hf5⟩ => ?_)
  · refine ⟨hEO4 ρ hρ.le, by rw [hf4 _ (Or.inl (by omega)), hrs ρ hρ], ?_, ?_⟩
    · rw [hf4 _ (Or.inl (by omega)), hre ρ hρ, hrlv ρ hρ]
    · rw [← hrlv ρ hρ]; exact (hrows ρ hρ).2.2.2.2.2.2.2.1
  have hlow5 : ∀ x, x < FREE → μ5 x = μ x := fun x hx => by rw [hf5 x (Or.inl (by omega)), hlow4 x hx]
  have hop : ∀ j < tot, ∃ ρ < cR, ∃ c < rl ρ, j = sr2lkrtPre rl ρ + c ∧
      μ5 (OP + j) = ((eo (vf ρ) + c : ℕ) : ℤ) := fun j hj => by
    obtain ⟨ρ, hρ, a, b⟩ := sr2lkrt_pre_split' rl (n := cR) (by rw [htot]; exact hj)
    refine ⟨ρ, hρ, j - sr2lkrtPre rl ρ, by omega, by omega, ?_⟩
    rw [show OP + j = OP + (sr2lkrtPre rl ρ + (j - sr2lkrtPre rl ρ)) by omega]
    exact hOP5 ρ hρ _ (by omega)
  let opf : ℕ → ℕ := fun j => (μ5 (OP + j)).toNat
  have hopf : ∀ j < tot, μ5 (OP + j) = (opf j : ℤ) ∧ ∃ ρ < cR, ∃ c < rl ρ,
      j = sr2lkrtPre rl ρ + c ∧ opf j = eo (vf ρ) + c := fun j hj => by
    obtain ⟨ρ, hρ, c, hc, hj', hv⟩ := hop j hj
    exact ⟨by simp only [opf]; rw [hv]; simp, ρ, hρ, c, hc, hj', by simp only [opf]; rw [hv]; simp⟩
  -- reads
  ram_refine RamLib.Ends.callAdd (sr2lkrtGather_meets (d := d + 1) hG (μ := μ5) (n := tot) (DST := EI)
    (SRC := sEI) (IDX := OP) opf (by omega) sw (by omega) (fun j hj => ?_)) (by omega) (sr2lkrt_argsC (sr2lkrt_gv (by sr2lkrt_l)) (sr2lkrt_argsC (sr2lkrt_gv (by sr2lkrt_l))
      (sr2lkrt_argsC (sr2lkrt_gv (by sr2lkrt_l)) (sr2lkrt_argsC (sr2lkrt_gv (by sr2lkrt_l))
        sr2lkrt_argsN)))) (fun r μ6 ⟨_, hEI6, hf6⟩ => ?_)
  · obtain ⟨h1, ρ, hρ, c, hc, -, h2⟩ := hopf j hj
    obtain ⟨-, -, -, -, -, a6, -, -, a9⟩ := hrows ρ hρ
    have := hrlv ρ hρ
    refine ⟨h1, by omega, ?_⟩
    rw [hlow5 _ (by omega)]; exact (a9 _ (by omega)).1
  have hlow6 : ∀ x, x < FREE → μ6 x = μ x := fun x hx => by rw [hf6 x (Or.inl (by omega)), hlow5 x hx]
  ram_refine RamLib.Ends.callAdd (sr2lkrtGather_meets (d := d + 1) hG (μ := μ6) (n := tot) (DST := ED)
    (SRC := sED) (IDX := OP) opf (by omega) sw (by omega) (fun j hj => ?_)) (by omega) (sr2lkrt_argsC (sr2lkrt_gv (by sr2lkrt_l)) (sr2lkrt_argsC (sr2lkrt_gv (by sr2lkrt_l))
      (sr2lkrt_argsC (sr2lkrt_gv (by sr2lkrt_l)) (sr2lkrt_argsC (sr2lkrt_gv (by sr2lkrt_l))
        sr2lkrt_argsN)))) (fun r μ7 ⟨_, hED7, hf7⟩ => ?_)
  · obtain ⟨h1, ρ, hρ, c, hc, -, h2⟩ := hopf j hj
    obtain ⟨-, -, -, -, -, -, a7, -, a9⟩ := hrows ρ hρ
    have := hrlv ρ hρ
    refine ⟨by rw [hf6 _ (Or.inl (by omega))]; exact h1, by omega, ?_⟩
    rw [hlow6 _ (by omega)]; exact (a9 _ (by omega)).2
  have hlow7 : ∀ x, x < FREE → μ7 x = μ x := fun x hx => by rw [hf7 x (Or.inl (by omega)), hlow6 x hx]
  -- pairs
  ram_refine RamLib.Ends.callAdd (sr2lkrtSp_meets (d := d + 1) hSp (μ := μ7) (n := tot) (DST := EP)
    (SRC := OP) ⟨by omega, by omega⟩ sw (fun j hj => ?_)) (by omega) (sr2lkrt_argsC (sr2lkrt_gv (by sr2lkrt_l)) (sr2lkrt_argsC (sr2lkrt_gv (by sr2lkrt_l))
      (sr2lkrt_argsC (sr2lkrt_gv (by sr2lkrt_l)) sr2lkrt_argsN))) (fun r μ8 ⟨_, hEP8, hf8⟩ => ?_)
  · obtain ⟨h1, ρ, hρ, c, hc, -, h2⟩ := hopf j hj
    have := hrlv ρ hρ
    have := (hrows ρ hρ).2.2.2.2.2.2.2.1
    rw [hf7 _ (Or.inl (by omega)), hf6 _ (Or.inl (by omega)), h1, h2, abs_le]
    constructor <;> push_cast at this ⊢ <;> omega
  have hlow8 : ∀ x, x < FREE → μ8 x = μ x := fun x hx => by rw [hf8 x (Or.inl (by omega)), hlow7 x hx]
  -- identity
  ram_refine RamLib.Ends.callAdd (sr2lkrtFill_meets (d := d + 1) hF (μ := μ8) (A := ID) (n := tot + 1)
    (c := 0) (e := 1) (by omega) sw (by push_cast; omega)) (by omega) (sr2lkrt_argsC (sr2lkrt_gv (by sr2lkrt_l)) (sr2lkrt_argsC (sr2lkrt_gadd
      (sr2lkrt_gv (z := (tot : ℤ)) (by sr2lkrt_l)) (sr2lkrt_gk (kw 1 (by omega)))
      (by push_cast; ring) (ab _ (by omega))) (sr2lkrt_argsC (sr2lkrt_gk (kw 0 (by omega)))
        (sr2lkrt_argsC (sr2lkrt_gk (kw 1 (by omega))) sr2lkrt_argsN)))) (fun r μ9 ⟨_, hID9, hf9⟩ => ?_)
  have hlow9 : ∀ x, x < FREE → μ9 x = μ x := fun x hx => by rw [hf9 x (Or.inl (by omega)), hlow8 x hx]
  -- local slot offsets
  obtain ⟨b0, b1⟩ := hlof 0 (by omega)
  rw [Nat.add_zero] at b0 b1
  ram_refine RamLib.Ends.setAdd (μ (LOFFG + SBT)) (sr2lkrt_gM (b := LOFFG + SBT)
    (sr2lkrt_gadd (sr2lkrt_gv (z := (LOFFG : ℤ)) (by sr2lkrt_l))
      (sr2lkrt_gv (z := (SBT : ℤ)) (by sr2lkrt_l)) (by push_cast; ring) (ab _ (by omega)))
    (by omega) (hlow9 _ (by omega))) ?_
  ram_refine RamLib.Ends.callAdd (sr2lkrtShift_meets (d := d + 1) hSh (μ := μ9) (n := cR * cJ + 1)
    (DST := LO) (SRC := LOFFG + SBT) (b := μ (LOFFG + SBT)) (by omega) sw (by omega) ⟨b0, b1⟩
    (fun j hj => by rw [hlow9 _ (by omega)]; exact hlof j (by omega))) (by omega) (sr2lkrt_argsC (sr2lkrt_gadd (sr2lkrt_gmul (z := ((cR * cJ : ℕ) : ℤ))
        (sr2lkrt_gv (z := (cR : ℤ)) (by sr2lkrt_l)) (sr2lkrt_gv (z := (cJ : ℤ)) (by sr2lkrt_l))
        (by push_cast; ring) (ab _ (by omega))) (sr2lkrt_gk (kw 1 (by omega)))
        (by push_cast; ring) (ab _ (by omega)))
      (sr2lkrt_argsC (sr2lkrt_gv (by sr2lkrt_l))
        (sr2lkrt_argsC (sr2lkrt_gadd (sr2lkrt_gv (z := (LOFFG : ℤ)) (by sr2lkrt_l))
          (sr2lkrt_gv (z := (SBT : ℤ)) (by sr2lkrt_l)) (by push_cast; ring) (ab _ (by omega)))
          (sr2lkrt_argsC (sr2lkrt_gv (by sr2lkrt_l)) sr2lkrt_argsN)))) (fun r μ10 ⟨_, hLO10, hf10⟩ => ?_)
  -- header
  ram_refine Ends.block ?_ le_rfl
  refine Stmt.Runs.seq (sr2lkrt_rstore H (POP : ℤ)
    (sr2lkrt_gv (by sr2lkrt_l))
    (sr2lkrt_gv (by sr2lkrt_l)) (by omega) ?_)
  refine Stmt.Runs.seq (sr2lkrt_rstore (H + 1) (cR : ℤ)
    (sr2lkrt_gadd (sr2lkrt_gv (z := (H : ℤ)) (by sr2lkrt_l)) (sr2lkrt_gk (kw 1 (by omega))) (by push_cast; ring) (ab _ (by omega)))
    (sr2lkrt_gv (by sr2lkrt_l)) (by omega) ?_)
  refine Stmt.Runs.seq (sr2lkrt_rstore (H + 2) (nI : ℤ)
    (sr2lkrt_gadd (sr2lkrt_gv (z := (H : ℤ)) (by sr2lkrt_l)) (sr2lkrt_gk (kw 2 (by omega))) (by push_cast; ring) (ab _ (by omega)))
    (sr2lkrt_gv (by sr2lkrt_l)) (by omega) ?_)
  refine Stmt.Runs.seq (sr2lkrt_rstore (H + 3) (cJ : ℤ)
    (sr2lkrt_gadd (sr2lkrt_gv (z := (H : ℤ)) (by sr2lkrt_l)) (sr2lkrt_gk (kw 3 (by omega))) (by push_cast; ring) (ab _ (by omega)))
    (sr2lkrt_gv (by sr2lkrt_l)) (by omega) ?_)
  refine Stmt.Runs.seq (sr2lkrt_rstore (H + 4) (FREE : ℤ)
    (sr2lkrt_gadd (sr2lkrt_gv (z := (H : ℤ)) (by sr2lkrt_l)) (sr2lkrt_gk (kw 4 (by omega))) (by push_cast; ring) (ab _ (by omega)))
    (sr2lkrt_gv (by sr2lkrt_l)) (by omega) ?_)
  refine Stmt.Runs.seq (sr2lkrt_rstore (H + 5) (EO : ℤ)
    (sr2lkrt_gadd (sr2lkrt_gv (z := (H : ℤ)) (by sr2lkrt_l)) (sr2lkrt_gk (kw 5 (by omega))) (by push_cast; ring) (ab _ (by omega)))
    (sr2lkrt_gv (by sr2lkrt_l)) (by omega) ?_)
  refine Stmt.Runs.seq (sr2lkrt_rstore (H + 6) (EI : ℤ)
    (sr2lkrt_gadd (sr2lkrt_gv (z := (H : ℤ)) (by sr2lkrt_l)) (sr2lkrt_gk (kw 6 (by omega))) (by push_cast; ring) (ab _ (by omega)))
    (sr2lkrt_gv (by sr2lkrt_l)) (by omega) ?_)
  refine Stmt.Runs.seq (sr2lkrt_rstore (H + 7) (ED : ℤ)
    (sr2lkrt_gadd (sr2lkrt_gv (z := (H : ℤ)) (by sr2lkrt_l)) (sr2lkrt_gk (kw 7 (by omega))) (by push_cast; ring) (ab _ (by omega)))
    (sr2lkrt_gv (by sr2lkrt_l)) (by omega) ?_)
  refine Stmt.Runs.seq (sr2lkrt_rstore (H + 8) (LO : ℤ)
    (sr2lkrt_gadd (sr2lkrt_gv (z := (H : ℤ)) (by sr2lkrt_l)) (sr2lkrt_gk (kw 8 (by omega))) (by push_cast; ring) (ab _ (by omega)))
    (sr2lkrt_gv (by sr2lkrt_l)) (by omega) ?_)
  refine Stmt.Runs.seq (sr2lkrt_rstore (H + 9) ((KEYS : ℤ) + μ (LOFFG + SBT))
    (sr2lkrt_gadd (sr2lkrt_gv (z := (H : ℤ)) (by sr2lkrt_l)) (sr2lkrt_gk (kw 9 (by omega))) (by push_cast; ring) (ab _ (by omega)))
    (sr2lkrt_gadd (sr2lkrt_gv (z := (KEYS : ℤ)) (by sr2lkrt_l)) (sr2lkrt_gv (z := μ (LOFFG + SBT)) (by sr2lkrt_l)) rfl hbase.1) (by omega) ?_)
  refine Stmt.Runs.seq (sr2lkrt_rstore (H + 10) (ID : ℤ)
    (sr2lkrt_gadd (sr2lkrt_gv (z := (H : ℤ)) (by sr2lkrt_l)) (sr2lkrt_gk (kw 10 (by omega))) (by push_cast; ring) (ab _ (by omega)))
    (sr2lkrt_gv (by sr2lkrt_l)) (by omega) ?_)
  refine Stmt.Runs.seq (sr2lkrt_rstore (H + 11) (EP : ℤ)
    (sr2lkrt_gadd (sr2lkrt_gv (z := (H : ℤ)) (by sr2lkrt_l)) (sr2lkrt_gk (kw 11 (by omega))) (by push_cast; ring) (ab _ (by omega)))
    (sr2lkrt_gv (by sr2lkrt_l)) (by omega) ?_)
  refine Stmt.Runs.seq (sr2lkrt_rstore (H + 12) ((GOFF : ℤ) + μ (LOFFG + SBT))
    (sr2lkrt_gadd (sr2lkrt_gv (z := (H : ℤ)) (by sr2lkrt_l)) (sr2lkrt_gk (kw 12 (by omega))) (by push_cast; ring) (ab _ (by omega)))
    (sr2lkrt_gadd (sr2lkrt_gv (z := (GOFF : ℤ)) (by sr2lkrt_l)) (sr2lkrt_gv (z := μ (LOFFG + SBT)) (by sr2lkrt_l)) rfl hbase.2) (by omega) ?_)
  refine Stmt.Runs.seq (sr2lkrt_rstore (H + 13) (LPG : ℤ)
    (sr2lkrt_gadd (sr2lkrt_gv (z := (H : ℤ)) (by sr2lkrt_l)) (sr2lkrt_gk (kw 13 (by omega))) (by push_cast; ring) (ab _ (by omega)))
    (sr2lkrt_gv (by sr2lkrt_l)) (by omega) ?_)
  refine Stmt.Runs.seq (sr2lkrt_rstore (H + 14) (SIG : ℤ)
    (sr2lkrt_gadd (sr2lkrt_gv (z := (H : ℤ)) (by sr2lkrt_l)) (sr2lkrt_gk (kw 14 (by omega))) (by push_cast; ring) (ab _ (by omega)))
    (sr2lkrt_gv (by sr2lkrt_l)) (by omega) ?_)
  refine Stmt.Runs.seq (sr2lkrt_rstore (H + 15) (NSIG : ℤ)
    (sr2lkrt_gadd (sr2lkrt_gv (z := (H : ℤ)) (by sr2lkrt_l)) (sr2lkrt_gk (kw 15 (by omega))) (by push_cast; ring) (ab _ (by omega)))
    (sr2lkrt_gv (by sr2lkrt_l)) (by omega) (sr2lkrt_rset ((LO + cR * cJ + 1 : ℕ) : ℤ)
      (sr2lkrt_gadd (sr2lkrt_gadd (z := ((LO + cR * cJ : ℕ) : ℤ)) (sr2lkrt_gv (z := (LO : ℤ)) (by sr2lkrt_l))
        (sr2lkrt_gmul (z := ((cR * cJ : ℕ) : ℤ)) (sr2lkrt_gv (z := (cR : ℤ)) (by sr2lkrt_l))
          (sr2lkrt_gv (z := (cJ : ℤ)) (by sr2lkrt_l)) (by push_cast; ring) (ab _ (by omega)))
        (by push_cast; ring) (ab _ (by omega))) (sr2lkrt_gk (kw 1 (by omega)))
        (by push_cast; ring) (ab _ (by omega))) ?_))
  -- the final memory
  have c10 : ∀ x, x < LO → μ10 x = μ9 x := fun x hx => hf10 x (Or.inl hx)
  have c9 : ∀ x, x < ID → μ9 x = μ8 x := fun x hx => hf9 x (Or.inl hx)
  have c8 : ∀ x, x < EP → μ8 x = μ7 x := fun x hx => hf8 x (Or.inl hx)
  have c7 : ∀ x, x < ED → μ7 x = μ6 x := fun x hx => hf7 x (Or.inl hx)
  have c6 : ∀ x, x < EI → μ6 x = μ5 x := fun x hx => hf6 x (Or.inl hx)
  have c5 : ∀ x, x < OP → μ5 x = μ4 x := fun x hx => hf5 x (Or.inl hx)
  have c4 : ∀ x, x < EO → μ4 x = μ3 x := fun x hx => hf4 x (Or.inl hx)
  have c3 : ∀ x, x < RE → μ3 x = μ2 x := fun x hx => hf3 x (Or.inl hx)
  have c2 : ∀ x, x < RS → μ2 x = μ1 x := fun x hx => hf2 x (Or.inl hx)
  have hlow10 : ∀ x, x < FREE → μ10 x = μ x := fun x hx => by rw [c10 x (by omega), hlow9 x hx]
  refine ⟨by simp, ?_⟩
  simp only [Sr2lkrtTpOut, ← hrl1, htot]
  have eEO : FREE + nI * cJ + 2 * cR = EO := by omega
  have eEI : EO + cR + 1 + tot = EI := by omega
  rw [eEO, eEI, ← hED, ← hEP, ← hID, ← hLO]
  refine ⟨fun i hi j hj => ?_, fun ρ hρ => ?_, fun ρ hρ c hc => ?_, fun p hp => ?_,
    fun idx hidx => ?_, ?_, fun x hx => ?_⟩
  · have : (i + 1) * cJ ≤ nI * cJ := Nat.mul_le_mul_right _ hi
    rw [add_mul] at this
    simp (disch := ram_ne) only [sr2lkrt_upd_ne]
    rw [c10 _ (by omega), c9 _ (by omega), c8 _ (by omega), c7 _ (by omega), c6 _ (by omega),
      c5 _ (by omega), c4 _ (by omega), c3 _ (by omega), c2 _ (by omega), hT1 i hi j hj]
  · simp (disch := ram_ne) only [sr2lkrt_upd_ne]
    rw [c10 _ (by omega), c9 _ (by omega), c8 _ (by omega), c7 _ (by omega), c6 _ (by omega),
      c5 _ (by omega), hEO4 ρ hρ]
  · have h1 := hpre1 ρ hρ
    have hop5 := hOP5 ρ hρ c hc
    have hopv : opf (sr2lkrtPre rl ρ + c) = eo (vf ρ) + c := by
      simp only [opf]; rw [hop5]; simp
    have := hrlv ρ hρ
    have a6 := (hrows ρ hρ).2.2.2.2.2.1
    have a7 := (hrows ρ hρ).2.2.2.2.2.2.1
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp (disch := ram_ne) only [sr2lkrt_upd_ne]
      rw [c10 _ (by omega), c9 _ (by omega), c8 _ (by omega), c7 _ (by omega),
        hEI6 _ (by omega), hopv, hlow5 _ (by omega)]
    · simp (disch := ram_ne) only [sr2lkrt_upd_ne]
      rw [c10 _ (by omega), c9 _ (by omega), c8 _ (by omega), hED7 _ (by omega), hopv,
        hlow6 _ (by omega)]
    · simp (disch := ram_ne) only [sr2lkrt_upd_ne]
      rw [c10 _ (by omega), c9 _ (by omega), (hEP8 _ (by omega)).1, c7 _ (by omega),
        c6 _ (by omega), hop5]
    · simp (disch := ram_ne) only [sr2lkrt_upd_ne]
      rw [c10 _ (by omega), c9 _ (by omega), (hEP8 _ (by omega)).2]
  · simp (disch := ram_ne) only [sr2lkrt_upd_ne]
    rw [c10 _ (by omega), hID9 p (by omega)]; simp
  · simp (disch := ram_ne) only [sr2lkrt_upd_ne]
    rw [hLO10 idx (by omega), hlow9 _ (by omega)]
  · simp (disch := ram_ne) only [sr2lkrt_upd_ne, sr2lkrt_upd_eq]
    simp
  · simp (disch := ram_ne) only [sr2lkrt_upd_ne]
    rcases hx with ⟨hx1, -⟩ | hx
    · exact hlow10 x hx1
    · rw [hf10 x (Or.inr (by omega)), hf9 x (Or.inr (by omega)), hf8 x (Or.inr (by omega)),
        hf7 x (Or.inr (by omega)), hf6 x (Or.inr (by omega)), hf5 x (Or.inr (by omega)),
        hf4 x (Or.inr (by omega)), hf3 x (Or.inr (by omega)), hf2 x (Or.inr (by omega)),
        hf1 x (Or.inr (by omega))]

  ram_time? [sr2lkrtTpT, sr2lkrtOpT, htot]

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
# Shared-rows 2.8532298: kind RAM library, tuple core part 2: the global data
(`ModSr2LayKindRamLibTupsC2`)

Prefix `sr2lkrt`. Part 2 of the tuple core (`sr2lkrtC2`), after the sorted records at `REC`
(`m` of them in local `18`): the addresses `KEYS = REC + 16m, GOFF, CNT, LPG, Z, LOFFG, APL,
FREE0` (locals `20 … 27`), `CNT := 0`, the group pass, `Z := 0`, `LOFFG := prefix sums of CNT`,
`APL[a] := a + 1`. **`sr2lkrtC2_ends`**: afterwards `Sr2lkrtGlob` holds for the sorted pairs.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- Part 2. -/
def sr2lkrtC2 (iFill iGp iPsd : ℕ) : Stmt :=
  .set 20 (v 19 +' k 8 *' v 18) ;;
  .set 21 (v 20 +' v 18) ;;
  .set 22 (v 21 +' v 18 +' k 1) ;;
  .set 23 (v 22 +' v 8) ;;
  .set 24 (v 23 +' k 4 *' v 18) ;;
  .set 25 (v 24 +' v 8) ;;
  .set 26 (v 25 +' v 8 +' k 1) ;;
  .set 27 (v 26 +' v 9) ;;
  .call iFill [v 22, v 8, k 0, k 0] 29 ;;
  .call iGp [v 18, v 7, v 20, v 21, v 22, v 23, v 26] 28 ;;
  .call iFill [v 24, v 8, k 0, k 0] 29 ;;
  .call iPsd [v 8, v 25, v 24, v 22] 29 ;;
  .call iFill [v 26, v 9, k 1, k 1] 29

/-- Time of part 2. -/
def sr2lkrtC2T (m nS nP : ℕ) : ℕ :=
  2 * sr2lkrtLoopT nS + sr2lkrtGpT m + sr2lkrtPsdT nS + sr2lkrtLoopT nP + 200

/-- A segment of rows of width 8. -/
theorem sr2lkrt_seg_row {μ : ℕ → ℤ} {a : ℕ} {rows : List (List ℤ)} (h : Seg μ a rows.flatten)
    (hl : ∀ r ∈ rows, r.length = 8) {i f : ℕ} (hi : i < rows.length) (hf : f < 8) :
    μ (a + 8 * i + f) = (rows[i]).getD f 0 := by
  induction rows generalizing a i with
  | nil => simp at hi
  | cons r rs ih =>
    have hr : r.length = 8 := hl r (by simp)
    rcases i with _ | i
    · have := h f (by simp [List.length_flatten, hr]; omega)
      simp only [List.flatten_cons] at this
      rw [List.getElem_append_left (by omega)] at this
      simp only [mul_zero, add_zero, List.getElem_cons_zero]
      rw [this, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
    · have h' : Seg μ (a + 8) rs.flatten := by
        intro j hj
        have := h (8 + j) (by simp [List.length_flatten, hr] at hj ⊢; omega)
        simp only [List.flatten_cons] at this
        rw [List.getElem_append_right (by omega)] at this
        simp only [hr, Nat.add_sub_cancel_left] at this
        rw [← this]; congr 1; ring
      have := ih h' (fun r hr' => hl r (by simp [hr'])) (i := i) (by simpa using hi)
      rw [show a + 8 * (i + 1) + f = a + 8 + 8 * i + f by ring, this]
      rfl

variable {numR numI numJ w nP : ℕ}

set_option maxHeartbeats 16000000 in
/-- **Part 2: the global data.** -/
theorem sr2lkrtC2_ends {lim : Limits} {P : Program} {d iFill iGp iPsd : ℕ}
    (hF : P[iFill]? = some sr2lkrtFillBody) (hGp : P[iGp]? = some sr2lkrtGpBody)
    (hPsd : P[iPsd]? = some sr2lkrtPsdBody) (hd : d + 1 < lim.depth)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hk : (100 : ℤ) ≤ lim.word)
    {inst : SrListInst numR numI numJ w} {π : Fin numJ → Fin nP} {F : Sr2lcFrame numR numJ nP}
    {ξ : ℕ → ZMod (2 ^ w)} {lab : Sr2lvtLab numR numJ nP}
    {PL : List (Sr2lcEdge numR numJ nP × ZMod (2 ^ w))}
    (hnd : PL.Nodup) (hset : PL.toFinset = sr2lkrtPairs inst π F)
    (hmono : Sr2lkrtMono (sr2lkrtZs π F ξ lab PL) PL.length) (hlab : Sr2lvtLabOK inst π F lab)
    {loc μ2 : ℕ → ℤ} {REC nS m : ℕ}
    (hl7 : loc 7 = (REC : ℤ)) (hl8 : loc 8 = (nS : ℤ)) (hl9 : loc 9 = (nP : ℤ))
    (hl18 : loc 18 = (m : ℤ)) (hl19 : loc 19 = ((REC + 8 * m : ℕ) : ℤ)) (hm : PL.length = m)
    (hseg : Seg μ2 REC (PL.map (sr2lkrtRwP π F ξ lab)).flatten)
    (hnS : nS = sr2lkrtSB lab lab.nT)
    (hvb : ((numR + numJ + 2 ^ w : ℕ) : ℤ) ≤ lim.word)
    (hsp : REC + 22 * m + 3 * nS + nP + 2 ≤ lim.space) :
    Ends lim P d (sr2lkrtC2 iFill iGp iPsd) ⟨loc, μ2⟩ (sr2lkrtC2T m nS nP) fun σ =>
      ∃ μ5 : ℕ → ℤ, σ.mem = μ5 ∧ (∀ i < 20, σ.loc i = loc i) ∧
        σ.loc 20 = ((REC + 16 * m : ℕ) : ℤ) ∧ σ.loc 21 = ((REC + 17 * m : ℕ) : ℤ) ∧
        σ.loc 23 = ((REC + 18 * m + 1 + nS : ℕ) : ℤ) ∧
        σ.loc 25 = ((REC + 22 * m + 1 + 2 * nS : ℕ) : ℤ) ∧
        σ.loc 27 = ((REC + 22 * m + 2 + 3 * nS + nP : ℕ) : ℤ) ∧
        Sr2lkrtGlob inst π F ξ lab PL μ5 (REC + 16 * m) (REC + 17 * m) (REC + 18 * m + 1 + nS)
          (REC + 22 * m + 2 + 3 * nS) (REC + 22 * m + 1 + 2 * nS) ∧
        μ5 (REC + 17 * m + (sr2lkrtD (sr2lkrtZs π F ξ lab PL) PL.length).card) = (m : ℤ) ∧
        (∀ s ≤ nS, μ5 (REC + 22 * m + 1 + 2 * nS + s) =
          (sr2lkrtPre (fun r => sr2lkrtGh (sr2lkrtPsl lab PL) (sr2lkrtPkk π F ξ PL) r m) s : ℤ)) ∧
        ∀ x, x < REC + 16 * m ∨ REC + 22 * m + 2 + 3 * nS + nP ≤ x → μ5 x = μ2 x := by
  subst hm
  set m := PL.length with hmdef
  set KEYS := REC + 16 * m with hKEYS
  set GOFF := REC + 17 * m with hGOFF
  set CNT := REC + 18 * m + 1 with hCNT
  set LPG := REC + 18 * m + 1 + nS with hLPG
  set Z := REC + 22 * m + 1 + nS with hZ
  set LOFFG := REC + 22 * m + 1 + 2 * nS with hLOFFG
  set APL := REC + 22 * m + 2 + 3 * nS with hAPL
  set FREE0 := REC + 22 * m + 2 + 3 * nS + nP with hFREE0
  have ab : ∀ a : ℕ, a ≤ lim.space → |((a : ℕ) : ℤ)| ≤ lim.word := fun a ha => by
    rw [abs_le]; constructor <;> push_cast <;> omega
  have kw : ∀ c : ℕ, c ≤ 100 → ((c : ℕ) : ℤ) ≤ lim.word := fun c hc => by push_cast; omega
  -- addresses
  refine Ends.setValThen (KEYS : ℤ) ?_ (sr2lkrt_gadd (sr2lkrt_gv hl19)
    (sr2lkrt_gmul (z := ((8 * m : ℕ) : ℤ)) (sr2lkrt_gk (kw 8 (by omega))) (sr2lkrt_gv hl18)
      (by push_cast; ring) (ab _ (by omega))) (by rw [hKEYS]; push_cast; ring) (ab _ (by omega)))
    (by simp only [Expr.cost, sr2lkrtC2T]; omega)
  refine Ends.setValThen (GOFF : ℤ) ?_ (sr2lkrt_gadd (sr2lkrt_gv (z := (KEYS : ℤ)) (by
      simp (disch := (set_option lincert false in omega)) only [sr2lkrt_upd_ne, sr2lkrt_upd_eq]))
    (sr2lkrt_gv (z := (m : ℤ)) (by simp (disch := (set_option lincert false in omega)) only [sr2lkrt_upd_ne, hl18]))
    (by rw [hGOFF, hKEYS]; push_cast; ring) (ab _ (by omega)))
    (by simp only [Expr.cost, sr2lkrtC2T]; omega)
  refine Ends.setValThen (CNT : ℤ) ?_ (sr2lkrt_gadd (sr2lkrt_gadd (sr2lkrt_gv (z := (GOFF : ℤ)) (by
      simp (disch := (set_option lincert false in omega)) only [sr2lkrt_upd_ne, sr2lkrt_upd_eq]))
    (sr2lkrt_gv (z := (m : ℤ)) (by simp (disch := (set_option lincert false in omega)) only [sr2lkrt_upd_ne, hl18]))
    (z := ((GOFF + m : ℕ) : ℤ)) (by push_cast; ring) (ab _ (by omega)))
    (sr2lkrt_gk (kw 1 (by omega))) (by rw [hCNT, hGOFF]; push_cast; ring) (ab _ (by omega)))
    (by simp only [Expr.cost, sr2lkrtC2T]; omega)
  refine Ends.setValThen (LPG : ℤ) ?_ (sr2lkrt_gadd (sr2lkrt_gv (z := (CNT : ℤ)) (by
      simp (disch := (set_option lincert false in omega)) only [sr2lkrt_upd_ne, sr2lkrt_upd_eq]))
    (sr2lkrt_gv (z := (nS : ℤ)) (by simp (disch := (set_option lincert false in omega)) only [sr2lkrt_upd_ne, hl8]))
    (by rw [hLPG, hCNT]; push_cast; ring) (ab _ (by omega)))
    (by simp only [Expr.cost, sr2lkrtC2T]; omega)
  refine Ends.setValThen (Z : ℤ) ?_ (sr2lkrt_gadd (sr2lkrt_gv (z := (LPG : ℤ)) (by
      simp (disch := (set_option lincert false in omega)) only [sr2lkrt_upd_ne, sr2lkrt_upd_eq]))
    (sr2lkrt_gmul (z := ((4 * m : ℕ) : ℤ)) (sr2lkrt_gk (kw 4 (by omega)))
      (sr2lkrt_gv (z := (m : ℤ)) (by simp (disch := (set_option lincert false in omega)) only [sr2lkrt_upd_ne, hl18]))
      (by push_cast; ring) (ab _ (by omega)))
    (by rw [hZ, hLPG]; push_cast; ring) (ab _ (by omega)))
    (by simp only [Expr.cost, sr2lkrtC2T]; omega)
  refine Ends.setValThen (LOFFG : ℤ) ?_ (sr2lkrt_gadd (sr2lkrt_gv (z := (Z : ℤ)) (by
      simp (disch := (set_option lincert false in omega)) only [sr2lkrt_upd_ne, sr2lkrt_upd_eq]))
    (sr2lkrt_gv (z := (nS : ℤ)) (by simp (disch := (set_option lincert false in omega)) only [sr2lkrt_upd_ne, hl8]))
    (by rw [hLOFFG, hZ]; push_cast; ring) (ab _ (by omega)))
    (by simp only [Expr.cost, sr2lkrtC2T]; omega)
  refine Ends.setValThen (APL : ℤ) ?_ (sr2lkrt_gadd (sr2lkrt_gadd (sr2lkrt_gv (z := (LOFFG : ℤ)) (by
      simp (disch := (set_option lincert false in omega)) only [sr2lkrt_upd_ne, sr2lkrt_upd_eq]))
    (sr2lkrt_gv (z := (nS : ℤ)) (by simp (disch := (set_option lincert false in omega)) only [sr2lkrt_upd_ne, hl8]))
    (z := ((LOFFG + nS : ℕ) : ℤ)) (by push_cast; ring) (ab _ (by omega)))
    (sr2lkrt_gk (kw 1 (by omega))) (by rw [hAPL, hLOFFG]; push_cast; ring) (ab _ (by omega)))
    (by simp only [Expr.cost, sr2lkrtC2T]; omega)
  refine Ends.setValThen (FREE0 : ℤ) ?_ (sr2lkrt_gadd (sr2lkrt_gv (z := (APL : ℤ)) (by
      simp (disch := (set_option lincert false in omega)) only [sr2lkrt_upd_ne, sr2lkrt_upd_eq]))
    (sr2lkrt_gv (z := (nP : ℤ)) (by simp (disch := (set_option lincert false in omega)) only [sr2lkrt_upd_ne, hl9]))
    (by rw [hFREE0, hAPL]; push_cast; ring) (ab _ (by omega)))
    (by simp only [Expr.cost, sr2lkrtC2T]; omega)
  set L := Function.update (Function.update (Function.update (Function.update (Function.update
    (Function.update (Function.update (Function.update loc 20 (KEYS : ℤ)) 21 (GOFF : ℤ)) 22
    (CNT : ℤ)) 23 (LPG : ℤ)) 24 (Z : ℤ)) 25 (LOFFG : ℤ)) 26 (APL : ℤ)) 27 (FREE0 : ℤ) with hL
  have fl : ∀ i < 20, L i = loc i := fun i hi => by
    simp (disch := (set_option lincert false in omega)) only [hL, sr2lkrt_upd_ne]
  have f7 : L 7 = (REC : ℤ) := by rw [fl 7 (by norm_num), hl7]
  have f8 : L 8 = (nS : ℤ) := by rw [fl 8 (by norm_num), hl8]
  have f9 : L 9 = (nP : ℤ) := by rw [fl 9 (by norm_num), hl9]
  have f18 : L 18 = (m : ℤ) := by rw [fl 18 (by norm_num), hl18]
  have f20 : L 20 = (KEYS : ℤ) := by simp (disch := (set_option lincert false in omega)) only [hL, sr2lkrt_upd_ne, sr2lkrt_upd_eq]
  have f21 : L 21 = (GOFF : ℤ) := by simp (disch := (set_option lincert false in omega)) only [hL, sr2lkrt_upd_ne, sr2lkrt_upd_eq]
  have f22 : L 22 = (CNT : ℤ) := by simp (disch := (set_option lincert false in omega)) only [hL, sr2lkrt_upd_ne, sr2lkrt_upd_eq]
  have f23 : L 23 = (LPG : ℤ) := by simp (disch := (set_option lincert false in omega)) only [hL, sr2lkrt_upd_ne, sr2lkrt_upd_eq]
  have f24 : L 24 = (Z : ℤ) := by simp (disch := (set_option lincert false in omega)) only [hL, sr2lkrt_upd_ne, sr2lkrt_upd_eq]
  have f25 : L 25 = (LOFFG : ℤ) := by simp (disch := (set_option lincert false in omega)) only [hL, sr2lkrt_upd_ne, sr2lkrt_upd_eq]
  have f26 : L 26 = (APL : ℤ) := by simp (disch := (set_option lincert false in omega)) only [hL, sr2lkrt_upd_ne, sr2lkrt_upd_eq]
  have f27 : L 27 = (FREE0 : ℤ) := by simp (disch := (set_option lincert false in omega)) only [hL, sr2lkrt_upd_eq]
  have g0 : ∀ c : ℕ, c ≤ 100 → (k c).Gives lim ⟨L, μ2⟩ (c : ℤ) := fun c hc => sr2lkrt_gk (kw c hc)
  -- CNT := 0
  have hc1 := sr2lkrtFill_meets (lim := lim) (P := P) (d := d + 1) hF (μ := μ2) (A := CNT)
    (n := nS) (c := 0) (e := 0) (by omega) hsw (by simpa using kw 0 (by omega))
  refine Ends.callThen hc1 (fun r μ3 ⟨_, hC3, hf3⟩ => ?_)
    (sr2lkrt_argsC (sr2lkrt_gv f22) (sr2lkrt_argsC (sr2lkrt_gv f8) (sr2lkrt_argsC (g0 0 (by omega))
      (sr2lkrt_argsC (g0 0 (by omega)) sr2lkrt_argsN)))) (by omega)
    (by simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Expr.cost,
      sr2lkrtC2T]; omega)
  -- the group pass
  have hrow : ∀ i (hi : i < m), ∀ f < 8, μ3 (REC + 8 * i + f) =
      (sr2lkrtRwP π F ξ lab PL[i]).getD f 0 := by
    intro i hi f hf
    rw [hf3 _ (Or.inl (by omega)),
      sr2lkrt_seg_row hseg (fun r hr => by
        simp only [List.mem_map] at hr; obtain ⟨q, -, rfl⟩ := hr; rfl) (by simpa using hi) hf]
    simp
  have hmemE : ∀ i (hi : i < m), PL[i].1 ∈ sr2lcEdges inst π F ∧ PL[i].2 ∈ inst.L PL[i].1.1 PL[i].1.2.1 := by
    intro i hi
    have : PL[i] ∈ PL.toFinset := List.mem_toFinset.2 (List.getElem_mem hi)
    rw [hset] at this
    exact sr2lkrt_mem_pairs.1 this
  have hslot : ∀ i (hi : i < m), sr2lkrtSlot lab PL[i].1 < nS := by
    intro i hi
    obtain ⟨ht, hr, hn, -, -⟩ := hlab _ (hmemE i hi).1
    have := sr2lkrt_sl_lt lab hr hn
    have := sr2lkrtSB_mono lab (show lab.etup PL[i].1 + 1 ≤ lab.nT by omega)
    unfold sr2lkrtSlot; omega
  have hgin : Sr2lkrtGpIn lim μ3 m REC KEYS GOFF CNT LPG APL nS (sr2lkrtPsl lab PL)
      (sr2lkrtPkk π F ξ PL) := by
    refine ⟨⟨by omega, by omega, by omega, by omega, by omega⟩, hsw, fun i hi => ?_,
      fun i hi r hr => ?_, fun i hi => ?_, fun s hs => ?_⟩
    · have a0 := hrow i hi 0 (by norm_num)
      have a3 := hrow i hi 3 (by norm_num)
      simp only [add_zero, sr2lkrtRwP, sr2lkrtRw, List.getD_cons_zero, List.getD_cons_succ] at a0 a3
      have hi' : i < PL.length := hi
      refine ⟨by rw [a0]; simp [sr2lkrtPsl, hi'], by rw [a3]; simp [sr2lkrtPkk, hi'], ?_, ?_⟩
      · simp only [sr2lkrtPsl, hi', ↓reduceDIte]; exact hslot i hi
      · have := sr2lkrt_pkk_lt (π := π) (F := F) (ξ := ξ) (PL := PL) i
        push_cast at hvb this ⊢; omega
    · have := hrow i hi (4 + r) (by omega)
      rw [← add_assoc] at this
      rw [this]
      have h1 := PL[i].1.1.isLt
      have h2 := PL[i].1.2.1.isLt
      have h3 := sr2lkrt_val_lt PL[i].2
      push_cast at hvb h3
      interval_cases r <;>
        simp only [sr2lkrtRwP, sr2lkrtRw, List.getD_cons_zero, List.getD_cons_succ,
          Nat.reduceAdd] <;> rw [abs_le] <;> constructor <;> omega
    · have := hrow i hi 7 (by norm_num)
      rw [this]
      have h4 := PL[i].1.2.2.2.isLt
      simp only [sr2lkrtRwP, sr2lkrtRw, List.getD_cons_zero, List.getD_cons_succ]
      constructor
      · positivity
      · have : APL + PL[i].1.2.2.2.val ≤ lim.space := by omega
        have : ((APL + PL[i].1.2.2.2.val : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast this
        push_cast at this; omega
    · rw [hC3 s hs]; simp
  refine Ends.callThen (sr2lkrtGp_meets (d := d + 1) hGp hgin) (fun r μ4 ⟨_, hmem4, hG4⟩ => ?_)
    (sr2lkrt_argsC (sr2lkrt_gv f18) (sr2lkrt_argsC (sr2lkrt_gv f7) (sr2lkrt_argsC (sr2lkrt_gv f20)
      (sr2lkrt_argsC (sr2lkrt_gv f21) (sr2lkrt_argsC (sr2lkrt_gv f22) (sr2lkrt_argsC
        (sr2lkrt_gv f23) (sr2lkrt_argsC (sr2lkrt_gv f26) sr2lkrt_argsN)))))))
    (by omega)
    (by simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Expr.cost,
      sr2lkrtC2T]; omega)
  obtain ⟨⟨hK4, hC4⟩, hLP4, hAP4, hf4⟩ := hmem4
  -- Z := 0
  have hc5 := sr2lkrtFill_meets (lim := lim) (P := P) (d := d + 1) hF (μ := μ4) (A := Z)
    (n := nS) (c := 0) (e := 0) (by omega) hsw (by simpa using kw 0 (by omega))
  refine Ends.callThen hc5 (fun r μ5 ⟨_, hZ5, hf5⟩ => ?_)
    (sr2lkrt_argsC (sr2lkrt_gv f24) (sr2lkrt_argsC (sr2lkrt_gv f8) (sr2lkrt_argsC (g0 0 (by omega))
      (sr2lkrt_argsC (g0 0 (by omega)) sr2lkrt_argsN)))) (by omega)
    (by simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Expr.cost,
      sr2lkrtC2T]; omega)
  -- prefix sums
  set gh := fun r => sr2lkrtGh (sr2lkrtPsl lab PL) (sr2lkrtPkk π F ξ PL) r m with hgh
  have hpre : sr2lkrtPre gh nS ≤ m := by
    rw [hgh, sr2lkrt_pre_gh hmono]
    exact le_trans (Finset.card_filter_le _ _) (by
      unfold sr2lkrtD; exact le_trans Finset.card_image_le (by rw [Finset.card_range]))
  have hc6 := sr2lkrtPsd_meets (lim := lim) (P := P) (d := d + 1) hPsd (μ := μ5) (n := nS)
    (DST := LOFFG) (S1 := Z) (S2 := CNT) gh (by omega) hsw ⟨by omega, by omega⟩
    (fun r hr => by
      rw [hZ5 r hr, hf5 _ (Or.inl (by omega)), hC4 r hr]
      have := sr2lkrt_gh_le (sl := sr2lkrtPsl lab PL) (kk := sr2lkrtPkk π F ξ PL) r m
      refine ⟨by simp, by simpa using kw 0 (by omega), by positivity, ?_, by simp [hgh]⟩
      have : ((sr2lkrtGh (sr2lkrtPsl lab PL) (sr2lkrtPkk π F ξ PL) r m : ℕ) : ℤ) ≤ m := by
        exact_mod_cast this
      have : (m : ℤ) ≤ lim.space := by exact_mod_cast (show m ≤ lim.space by omega)
      omega)
    (by have : ((sr2lkrtPre gh nS : ℕ) : ℤ) ≤ lim.space := by
          exact_mod_cast (show sr2lkrtPre gh nS ≤ lim.space by omega)
        omega)
  refine Ends.callThen hc6 (fun r μ6 ⟨_, hP6, hf6⟩ => ?_)
    (sr2lkrt_argsC (sr2lkrt_gv f8) (sr2lkrt_argsC (sr2lkrt_gv f25) (sr2lkrt_argsC (sr2lkrt_gv f24)
      (sr2lkrt_argsC (sr2lkrt_gv f22) sr2lkrt_argsN)))) (by omega)
    (by simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Expr.cost,
      sr2lkrtC2T]; omega)
  -- APL[a] := a + 1
  have hc7 := sr2lkrtFill_meets (lim := lim) (P := P) (d := d + 1) hF (μ := μ6) (A := APL)
    (n := nP) (c := 1) (e := 1) (by omega) hsw
    (by have : ((1 + 1 * nP : ℕ) : ℤ) ≤ lim.space := by
          exact_mod_cast (show 1 + 1 * nP ≤ lim.space by omega)
        omega)
  refine Ends.callLast hc7 (fun r μ7 ⟨_, hA7, hf7⟩ => ?_)
    (sr2lkrt_argsC (sr2lkrt_gv f26) (sr2lkrt_argsC (sr2lkrt_gv f9) (sr2lkrt_argsC (g0 1 (by omega))
      (sr2lkrt_argsC (g0 1 (by omega)) sr2lkrt_argsN)))) (by omega)
    (by simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Expr.cost,
      sr2lkrtC2T]; omega)
  -- the final memory
  have up7 : ∀ x, x < Z → μ7 x = μ4 x := fun x hx => by
    rw [hf7 x (Or.inl (by omega)), hf6 x (Or.inl (by omega)), hf5 x (Or.inl hx)]
  have hlp : ∀ i (hi : i < PL.length), μ7 (LPG + 4 * i) = ((PL[i]).1.1.val : ℤ) ∧
      μ7 (LPG + 4 * i + 1) = ((PL[i]).1.2.1.val : ℤ) ∧ μ7 (LPG + 4 * i + 2) = ((PL[i]).2.val : ℤ) ∧
      μ7 (LPG + 4 * i + 3) = ((APL + (PL[i]).1.2.2.2.val : ℕ) : ℤ) := by
    intro i hi
    have r4 := hrow i hi 4 (by norm_num)
    have r5 := hrow i hi 5 (by norm_num)
    have r6 := hrow i hi 6 (by norm_num)
    have r7 := hrow i hi 7 (by norm_num)
    have p0 := hLP4 i hi 0 (by norm_num)
    have p1 := hLP4 i hi 1 (by norm_num)
    have p2 := hLP4 i hi 2 (by norm_num)
    have p3 := hAP4 i hi
    rw [up7 _ (by omega), up7 _ (by omega), up7 _ (by omega), up7 _ (by omega)]
    simp only [add_zero] at p0
    rw [p0, p1, p2, p3, show REC + 8 * i + 4 + 0 = REC + 8 * i + 4 by ring, r4,
      show REC + 8 * i + 4 + 1 = REC + 8 * i + 5 by ring, r5,
      show REC + 8 * i + 4 + 2 = REC + 8 * i + 6 by ring, r6, r7]
    simp [sr2lkrtRwP, sr2lkrtRw]
  have hK : ∀ i < PL.length, sr2lkrtSt (sr2lkrtPsl lab PL) (sr2lkrtPkk π F ξ PL) i →
      μ7 (KEYS + sr2lkrtGc (sr2lkrtPsl lab PL) (sr2lkrtPkk π F ξ PL) i) =
        (sr2lkrtPkk π F ξ PL i : ℤ) ∧
      μ7 (GOFF + sr2lkrtGc (sr2lkrtPsl lab PL) (sr2lkrtPkk π F ξ PL) i) = (i : ℤ) := by
    intro i hi hs
    have := sr2lkrt_gc_le (sl := sr2lkrtPsl lab PL) (kk := sr2lkrtPkk π F ξ PL) i
    obtain ⟨a, b⟩ := hK4 i hi hs
    rw [up7 _ (by omega), up7 _ (by omega)]
    exact ⟨a, b⟩
  have hGm : μ7 (GOFF + sr2lkrtGc (sr2lkrtPsl lab PL) (sr2lkrtPkk π F ξ PL) PL.length) =
      (PL.length : ℤ) := by
    have := sr2lkrt_gc_le (sl := sr2lkrtPsl lab PL) (kk := sr2lkrtPkk π F ξ PL) PL.length
    rw [up7 _ (by omega)]; exact hG4
  have hloff : ∀ s ≤ sr2lkrtSB lab lab.nT, μ7 (LOFFG + s) = (sr2lkrtPre gh s : ℤ) := by
    intro s hs
    rw [hf7 _ (Or.inl (by omega)), hP6 s (by omega)]
  have hapl : ∀ a < nP, μ7 (APL + a) = ((a + 1 : ℕ) : ℤ) := fun a ha => by
    rw [hA7 a ha]; congr 1; ring
  have glob := sr2lkrt_glob_of (lab := lab) hnd hset hmono hK hGm hlp hapl hloff
  have hst := fun i (hi : i < PL.length) =>
    sr2lkrt_st_iff (π := π) (F := F) (ξ := ξ) (lab := lab) hi
  have hcard := (sr2lkrt_groups hmono _ hst (fun i => (sr2lkrtPkk π F ξ PL i : ℤ))
    (fun g => μ7 (KEYS + g)) (fun g => μ7 (GOFF + g)) hK hGm).1
  refine ⟨μ7, rfl, fun i hi => ?_, ?_, ?_, ?_, ?_, ?_, glob, ?_, fun s hs => ?_, fun x hx => ?_⟩
  · simp (disch := (set_option lincert false in omega)) only [sr2lkrt_upd_ne]; exact fl i hi
  · simp (disch := (set_option lincert false in omega)) only [sr2lkrt_upd_ne]; exact f20
  · simp (disch := (set_option lincert false in omega)) only [sr2lkrt_upd_ne]; exact f21
  · simp (disch := (set_option lincert false in omega)) only [sr2lkrt_upd_ne]; exact f23
  · simp (disch := (set_option lincert false in omega)) only [sr2lkrt_upd_ne]; exact f25
  · simp (disch := (set_option lincert false in omega)) only [sr2lkrt_upd_ne]; exact f27
  · rw [← hcard]; exact hGm
  · rw [hf7 _ (Or.inl (by omega)), hP6 s hs]
  · rcases hx with hx | hx
    · rw [up7 x (by omega), hf4 x (Or.inl hx), hf3 x (Or.inl (by omega))]
    · rw [hf7 x (Or.inr (by omega)), hf6 x (Or.inr (by omega)), hf5 x (Or.inr (by omega)),
        hf4 x (Or.inr (by omega)), hf3 x (Or.inr (by omega))]

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Nested kind RAM, wTups: the sorted E list facts (`ModSr2LayNestedKindRamTuEc`)

Prefix `sr2lnkrtTuEc`. Pure.

**`sr2lnkrtTuEc_list`**: a permutation `ER` of the emitted list `sr2lnkrtTuElList` (the sorted
records of `sr2lnkrtTu_sort`) has the four list facts of `Sr2lnkrtTuEIn` (nodup, bounds, sound,
complete) for every tuple whose items satisfy `Sr2lnkrtTuElIt`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

variable {numR numI numJ w nPv : ℕ}

theorem sr2lnkrtTuEc_list {rd : Sr2lcRd numI w} {ξ : ℕ → ZMod (2 ^ w)}
    {lab : Sr2ltmLab numR numJ nPv} {τ RB : ℕ} {it : ℕ → ℕ → ℕ} {nU : ℕ}
    {ER : List (ℕ × ℕ × ℕ × ℕ × ℕ)} (hperm : ER.Perm (sr2lnkrtTuElList rd it nU))
    (h0 : rd.eOff 0 = 0) (hI : Sr2lnkrtTuElIt rd ξ lab τ RB it nU)
    (hinj : ∀ u < nU, ∀ u' < nU, it u 0 = it u' 0 → it u 1 = it u' 1 → u = u') :
    ER.Nodup ∧ (∀ e ∈ ER, e.2.1 < numI ∧ e.2.2.1 < 2 ^ w) ∧
    (∀ e ∈ ER, ∀ ρ < lab.cR τ, e.1 = RB + ρ →
      (e.2.2.2.1, e.2.2.2.2) ∈ sr2ltmRL rd lab τ ρ ∧ e.2.1 = (rd.eI e.2.2.2.1).val ∧
        e.2.2.1 = (rd.eD e.2.2.2.1 + sr2ltmShR ξ lab τ ρ e.2.2.2.2).val) ∧
    (∀ ρ < lab.cR τ, ∀ pg ∈ sr2ltmRL rd lab τ ρ,
      (RB + ρ, (rd.eI pg.1).val, (rd.eD pg.1 + sr2ltmShR ξ lab τ ρ pg.2).val, pg.1, pg.2) ∈ ER) :=
  ⟨hperm.nodup_iff.2 (sr2lnkrtTuEl_nodup hinj),
    fun e he => sr2lnkrtTuEl_bnd e (hperm.mem_iff.1 he),
    fun e he => sr2lnkrtTuEl_sound h0 hI e (hperm.mem_iff.1 he),
    fun ρ hρ pg hpg => hperm.mem_iff.2 (sr2lnkrtTuEl_complete hI ρ hρ pg hpg)⟩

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
# Nested kind RAM, wTups: one tuple's local data and header (`ModSr2LayNestedKindRamTuTw`)

Prefix `sr2lnkrtTuTw`. Generic (abstract arrays).

**`sr2lnkrtTuTw_meets`**: `sr2lnkrtTuTwBody iTcp iSh`, args `sr2lnkrtTuTwA` =
`[FREE, H, nI, cR, cJ, nJ1, POP, JOF, SIG, NSIG, RB, SB, sT, OFFE, EIg, EDg, EPO, EP, OFFL, KL,
GOL, LPGL]`. It writes `T = FREE` (`T[i·cJ + j] = sT[i·nJ1 + jf j]`, generic Tcp),
`EO = T + nI·cJ` (`EO[ρ] = OFFE[RB+ρ] − OFFE[RB]`, `ρ ≤ cR`), `LO = EO + cR + 1`
(`LO[idx] = OFFL[SB+idx] − OFFL[SB]`, `idx ≤ cR·cJ`), and the 16 header words at `H`:
`[POP, cR, nI, cJ, T, EO, EIg + bE, EDg + bE, LO, KL + bL, EPO + bE, EP, GOL + bL, LPGL, SIG,
NSIG]` with `bE = OFFE[RB]`, `bL = OFFL[SB]` (the layout of `sr2lnkrtTu_tupAt`). Returns
`LO + cR·cJ + 1`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

def sr2lnkrtTuTwA (FREE H nI cR cJ nJ1 POP JOF SIG NSIG RB SB sT OFFE EIg EDg EPO EP OFFL KL GOL
    LPGL : ℕ) : List ℤ :=
  [FREE, H, nI, cR, cJ, nJ1, POP, JOF, SIG, NSIG, RB, SB, sT, OFFE, EIg, EDg, EPO, EP, OFFL, KL,
    GOL, LPGL].map fun x : ℕ => (x : ℤ)

/-- Locals `22 EO, 23 LO, 24 bE, 25 bL, 26` scratch. -/
def sr2lnkrtTuTwBody (iTcp iSh : ℕ) : Stmt :=
  .set 22 (v 0 +' v 2 *' v 4) ;; .set 23 (v 22 +' v 3 +' k 1) ;;
  .set 24 (M (v 13 +' v 10)) ;; .set 25 (M (v 18 +' v 11)) ;;
  .call iTcp [v 2, v 4, v 0, v 12, v 5, v 7] 26 ;;
  .call iSh [v 3 +' k 1, v 22, v 13 +' v 10, v 24] 26 ;;
  .call iSh [v 3 *' v 4 +' k 1, v 23, v 18 +' v 11, v 25] 26 ;;
  .store (v 1) (v 6) ;; .store (v 1 +' k 1) (v 3) ;; .store (v 1 +' k 2) (v 2) ;;
  .store (v 1 +' k 3) (v 4) ;; .store (v 1 +' k 4) (v 0) ;; .store (v 1 +' k 5) (v 22) ;;
  .store (v 1 +' k 6) (v 14 +' v 24) ;; .store (v 1 +' k 7) (v 15 +' v 24) ;;
  .store (v 1 +' k 8) (v 23) ;; .store (v 1 +' k 9) (v 19 +' v 25) ;;
  .store (v 1 +' k 10) (v 16 +' v 24) ;; .store (v 1 +' k 11) (v 17) ;;
  .store (v 1 +' k 12) (v 20 +' v 25) ;; .store (v 1 +' k 13) (v 21) ;;
  .store (v 1 +' k 14) (v 8) ;; .store (v 1 +' k 15) (v 9) ;;
  .set 0 (v 23 +' v 3 *' v 4 +' k 1)

/-- The new free pointer. -/
def sr2lnkrtTuTwEnd (FREE nI cR cJ : ℕ) : ℕ := FREE + nI * cJ + cR + 1 + (cR * cJ + 1)

/-- Time of one tuple. -/
def sr2lnkrtTuTwT (nI cR cJ : ℕ) : ℕ :=
  sr2lkrtTcpT nI cJ + sr2lkrtLoopT (cR + 1) + sr2lkrtLoopT (cR * cJ + 1) + 400

macro "sr2lnkrtTu_l" : tactic => `(tactic| (simp (disch := (set_option lincert false in omega)) only
  [APSPResearch.Modular.SharedRows.sr2lkrt_upd_ne, APSPResearch.Modular.SharedRows.sr2lkrt_upd_eq,
   Light.frame, APSPResearch.Modular.SharedRows.sr2lnkrtTuTwA, List.map_cons, List.map_nil,
   List.getD_cons_succ, List.getD_cons_zero]) <;> rfl)

macro "sr2lnkrtTu_tm" : tactic => `(tactic| (simp only
  [APSPResearch.Modular.SharedRows.sr2lnkrtTuTwT,
  Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega))

/-- The inputs of one tuple. -/
structure Sr2lnkrtTuTwIn (lim : Limits) (μ : ℕ → ℤ)
    (FREE H nI cR cJ nJ1 POP JOF SIG NSIG RB SB sT OFFE EIg EDg EPO EP OFFL KL GOL LPGL : ℕ)
    (jf : ℕ → ℕ) : Prop where
  lay : H + 16 ≤ FREE ∧ JOF + cJ ≤ FREE ∧ sT + nI * nJ1 ≤ FREE ∧ OFFE + RB + cR + 1 ≤ FREE ∧
    OFFL + SB + cR * cJ + 1 ≤ FREE ∧ sr2lnkrtTuTwEnd FREE nI cR cJ ≤ lim.space
  sw : (lim.space : ℤ) ≤ lim.word
  small : (nI : ℤ) ≤ lim.word ∧ (POP : ℤ) ≤ lim.word ∧ (SIG : ℤ) ≤ lim.word ∧
    (NSIG : ℤ) ≤ lim.word ∧ (EP : ℤ) ≤ lim.word ∧ (LPGL : ℤ) ≤ lim.word
  cols : ∀ j < cJ, μ (JOF + j) = (jf j : ℤ) ∧ jf j < nJ1
  tv : ∀ q < nI * nJ1, |μ (sT + q)| ≤ lim.word
  offE : ∀ ρ ≤ cR, 0 ≤ μ (OFFE + RB + ρ) ∧ μ (OFFE + RB + ρ) ≤ lim.word
  offL : ∀ idx ≤ cR * cJ, 0 ≤ μ (OFFL + SB + idx) ∧ μ (OFFL + SB + idx) ≤ lim.word
  base : |(EIg : ℤ) + μ (OFFE + RB)| ≤ lim.word ∧ |(EDg : ℤ) + μ (OFFE + RB)| ≤ lim.word ∧
    |(EPO : ℤ) + μ (OFFE + RB)| ≤ lim.word ∧ |(KL : ℤ) + μ (OFFL + SB)| ≤ lim.word ∧
    |(GOL : ℤ) + μ (OFFL + SB)| ≤ lim.word

/-- The memory after one tuple. -/
def Sr2lnkrtTuTwOut (μ μ' : ℕ → ℤ)
    (FREE H nI cR cJ nJ1 POP SIG NSIG RB SB sT OFFE EIg EDg EPO EP OFFL KL GOL LPGL : ℕ)
    (jf : ℕ → ℕ) : Prop :=
  let EO := FREE + nI * cJ
  let LO := EO + cR + 1
  (∀ i < nI, ∀ j < cJ, μ' (FREE + i * cJ + j) = μ (sT + (i * nJ1 + jf j))) ∧
  (∀ ρ ≤ cR, μ' (EO + ρ) = μ (OFFE + RB + ρ) - μ (OFFE + RB)) ∧
  (∀ idx ≤ cR * cJ, μ' (LO + idx) = μ (OFFL + SB + idx) - μ (OFFL + SB)) ∧
  (μ' H = POP ∧ μ' (H + 1) = cR ∧ μ' (H + 2) = nI ∧ μ' (H + 3) = cJ ∧ μ' (H + 4) = FREE ∧
    μ' (H + 5) = EO ∧ μ' (H + 6) = EIg + μ (OFFE + RB) ∧ μ' (H + 7) = EDg + μ (OFFE + RB) ∧
    μ' (H + 8) = LO ∧ μ' (H + 9) = KL + μ (OFFL + SB) ∧ μ' (H + 10) = EPO + μ (OFFE + RB) ∧
    μ' (H + 11) = EP ∧ μ' (H + 12) = GOL + μ (OFFL + SB) ∧ μ' (H + 13) = LPGL ∧
    μ' (H + 14) = SIG ∧ μ' (H + 15) = NSIG) ∧
  ∀ x, (x < FREE ∧ (x < H ∨ H + 16 ≤ x)) ∨ LO + cR * cJ + 1 ≤ x → μ' x = μ x

set_option maxHeartbeats 8000000 in
/-- **One tuple.** -/
theorem sr2lnkrtTuTw_meets {lim : Limits} {P : Program} {p iTcp iG iSh d : ℕ}
    (hp : P[p]? = some (sr2lnkrtTuTwBody iTcp iSh)) (hTcp : P[iTcp]? = some (sr2lkrtTcpBody iG))
    (hG : P[iG]? = some sr2lkrtGatherBody) (hSh : P[iSh]? = some sr2lkrtShiftBody)
    (hd : d + 2 < lim.depth) {μ : ℕ → ℤ}
    {FREE H nI cR cJ nJ1 POP JOF SIG NSIG RB SB sT OFFE EIg EDg EPO EP OFFL KL GOL LPGL : ℕ}
    {jf : ℕ → ℕ}
    (hin : Sr2lnkrtTuTwIn lim μ FREE H nI cR cJ nJ1 POP JOF SIG NSIG RB SB sT OFFE EIg EDg EPO
      EP OFFL KL GOL LPGL jf) :
    Meets lim P p d (sr2lnkrtTuTwA FREE H nI cR cJ nJ1 POP JOF SIG NSIG RB SB sT OFFE EIg EDg EPO
      EP OFFL KL GOL LPGL) μ (sr2lnkrtTuTwT nI cR cJ) fun r μ' =>
      r = (sr2lnkrtTuTwEnd FREE nI cR cJ : ℤ) ∧
        Sr2lnkrtTuTwOut μ μ' FREE H nI cR cJ nJ1 POP SIG NSIG RB SB sT OFFE EIg EDg EPO EP OFFL
          KL GOL LPGL jf := by
  obtain ⟨⟨l1, l2, l3, l4, l5, l6⟩, sw, ⟨nw, pw, sgw, nsw, epw, lpw⟩, hcols, htv, hoE, hoL,
    ⟨bb1, bb2, bb3, bb4, bb5⟩⟩ := hin
  set EO := FREE + nI * cJ with hEO
  set LO := EO + cR + 1 with hLO
  have hEND : sr2lnkrtTuTwEnd FREE nI cR cJ = LO + cR * cJ + 1 := by
    simp only [sr2lnkrtTuTwEnd, hLO, hEO]; ring
  rw [hEND] at l6 ⊢
  have ab : ∀ a : ℕ, a ≤ lim.space → |((a : ℕ) : ℤ)| ≤ lim.word := fun a ha => by
    rw [abs_le]; constructor <;> push_cast <;> omega
  have kw : ∀ c : ℕ, c ≤ 16 → ((c : ℕ) : ℤ) ≤ lim.word := fun c hc => by
    have : 16 ≤ lim.space := by omega
    push_cast; omega
  have aw : ∀ z : ℤ, 0 ≤ z → z ≤ lim.word → |z| ≤ lim.word := fun z h1 h2 => by
    rw [abs_le]; constructor <;> omega
  refine Meets.of_body hp ?_
  unfold sr2lnkrtTuTwBody
  -- addresses
  refine Ends.setValThen (EO : ℤ) ?_ (sr2lkrt_gadd (sr2lkrt_gv (z := (FREE : ℤ)) (by sr2lnkrtTu_l))
    (sr2lkrt_gmul (z := ((nI * cJ : ℕ) : ℤ)) (sr2lkrt_gv (z := (nI : ℤ)) (by sr2lnkrtTu_l))
      (sr2lkrt_gv (z := (cJ : ℤ)) (by sr2lnkrtTu_l))
      (by push_cast; ring) (ab _ (by omega))) (by rw [hEO]; push_cast; ring) (ab _ (by omega)))
    (by sr2lnkrtTu_tm)
  refine Ends.setValThen (LO : ℤ) ?_ (sr2lkrt_gadd (sr2lkrt_gadd (z := ((EO + cR : ℕ) : ℤ))
      (sr2lkrt_gv (z := (EO : ℤ)) (by sr2lnkrtTu_l)) (sr2lkrt_gv (z := (cR : ℤ)) (by sr2lnkrtTu_l))
      (by push_cast; ring) (ab _ (by omega))) (sr2lkrt_gk (kw 1 (by omega)))
    (by rw [hLO]; push_cast; ring) (ab _ (by omega))) (by sr2lnkrtTu_tm)
  refine Ends.setValThen (μ (OFFE + RB)) ?_ (sr2lkrt_gM (b := OFFE + RB)
    (sr2lkrt_gadd (sr2lkrt_gv (z := (OFFE : ℤ)) (by sr2lnkrtTu_l))
      (sr2lkrt_gv (z := (RB : ℤ)) (by sr2lnkrtTu_l)) (by push_cast; ring) (ab _ (by omega)))
    (by omega) rfl) (by sr2lnkrtTu_tm)
  refine Ends.setValThen (μ (OFFL + SB)) ?_ (sr2lkrt_gM (b := OFFL + SB)
    (sr2lkrt_gadd (sr2lkrt_gv (z := (OFFL : ℤ)) (by sr2lnkrtTu_l))
      (sr2lkrt_gv (z := (SB : ℤ)) (by sr2lnkrtTu_l)) (by push_cast; ring) (ab _ (by omega)))
    (by omega) rfl) (by sr2lnkrtTu_tm)
  -- T copy
  refine Ends.callThen (sr2lkrtTcp_meets (d := d + 1) hTcp hG (by omega) (μ := μ) (nI := nI)
    (cJ := cJ) (T := FREE) (sT := sT) (nJ := nJ1) (JOF := JOF) jf
    ⟨by omega, by omega, by omega⟩ sw nw hcols htv) (fun r μ1 ⟨_, hT1, hf1⟩ => ?_)
    (sr2lkrt_argsC (sr2lkrt_gv (by sr2lnkrtTu_l)) (sr2lkrt_argsC (sr2lkrt_gv (by sr2lnkrtTu_l))
      (sr2lkrt_argsC (sr2lkrt_gv (by sr2lnkrtTu_l)) (sr2lkrt_argsC (sr2lkrt_gv (by sr2lnkrtTu_l))
        (sr2lkrt_argsC (sr2lkrt_gv (by sr2lnkrtTu_l)) (sr2lkrt_argsC (sr2lkrt_gv (by sr2lnkrtTu_l))
          sr2lkrt_argsN))))))
    (by omega) (by sr2lnkrtTu_tm)
  have hlow1 : ∀ x, x < FREE → μ1 x = μ x := fun x hx => hf1 x (Or.inl hx)
  -- EO
  obtain ⟨e0, e1⟩ := hoE 0 (by omega)
  rw [Nat.add_zero] at e0 e1
  refine Ends.callThen (sr2lkrtShift_meets (d := d + 1) hSh (μ := μ1) (n := cR + 1)
    (DST := EO) (SRC := OFFE + RB) (b := μ (OFFE + RB)) (by omega) sw (by omega) ⟨e0, e1⟩
    (fun j hj => by rw [hlow1 _ (by omega)]; exact hoE j (by omega)))
    (fun r μ2 ⟨_, hEO2, hf2⟩ => ?_)
    (sr2lkrt_argsC (sr2lkrt_gadd (sr2lkrt_gv (z := (cR : ℤ)) (by sr2lnkrtTu_l))
        (sr2lkrt_gk (kw 1 (by omega))) (by push_cast; ring) (ab _ (by omega)))
      (sr2lkrt_argsC (sr2lkrt_gv (by sr2lnkrtTu_l))
        (sr2lkrt_argsC (sr2lkrt_gadd (sr2lkrt_gv (z := (OFFE : ℤ)) (by sr2lnkrtTu_l))
          (sr2lkrt_gv (z := (RB : ℤ)) (by sr2lnkrtTu_l)) (by push_cast; ring) (ab _ (by omega)))
          (sr2lkrt_argsC (sr2lkrt_gv (by sr2lnkrtTu_l)) sr2lkrt_argsN))))
    (by omega) (by sr2lnkrtTu_tm)
  have hlow2 : ∀ x, x < FREE → μ2 x = μ x := fun x hx => by
    rw [hf2 x (Or.inl (by omega)), hlow1 x hx]
  -- LO
  obtain ⟨b0, b1⟩ := hoL 0 (by omega)
  rw [Nat.add_zero] at b0 b1
  refine Ends.callThen (sr2lkrtShift_meets (d := d + 1) hSh (μ := μ2) (n := cR * cJ + 1)
    (DST := LO) (SRC := OFFL + SB) (b := μ (OFFL + SB)) (by omega) sw (by omega) ⟨b0, b1⟩
    (fun j hj => by rw [hlow2 _ (by omega)]; exact hoL j (by omega)))
    (fun r μ3 ⟨_, hLO3, hf3⟩ => ?_)
    (sr2lkrt_argsC (sr2lkrt_gadd (sr2lkrt_gmul (z := ((cR * cJ : ℕ) : ℤ))
        (sr2lkrt_gv (z := (cR : ℤ)) (by sr2lnkrtTu_l)) (sr2lkrt_gv (z := (cJ : ℤ)) (by sr2lnkrtTu_l))
        (by push_cast; ring) (ab _ (by omega))) (sr2lkrt_gk (kw 1 (by omega)))
        (by push_cast; ring) (ab _ (by omega)))
      (sr2lkrt_argsC (sr2lkrt_gv (by sr2lnkrtTu_l))
        (sr2lkrt_argsC (sr2lkrt_gadd (sr2lkrt_gv (z := (OFFL : ℤ)) (by sr2lnkrtTu_l))
          (sr2lkrt_gv (z := (SB : ℤ)) (by sr2lnkrtTu_l)) (by push_cast; ring) (ab _ (by omega)))
          (sr2lkrt_argsC (sr2lkrt_gv (by sr2lnkrtTu_l)) sr2lkrt_argsN))))
    (by omega) (by sr2lnkrtTu_tm)
  -- header
  refine Ends.block ?_ (by simp only [Stmt.blockCost]; sr2lnkrtTu_tm)
  refine Stmt.Runs.seq (sr2lkrt_rstore H (POP : ℤ)
    (sr2lkrt_gv (by sr2lnkrtTu_l)) (sr2lkrt_gv (by sr2lnkrtTu_l)) (by omega) ?_)
  refine Stmt.Runs.seq (sr2lkrt_rstore (H + 1) (cR : ℤ)
    (sr2lkrt_gadd (sr2lkrt_gv (z := (H : ℤ)) (by sr2lnkrtTu_l)) (sr2lkrt_gk (kw 1 (by omega))) (by push_cast; ring) (ab _ (by omega)))
    (sr2lkrt_gv (by sr2lnkrtTu_l)) (by omega) ?_)
  refine Stmt.Runs.seq (sr2lkrt_rstore (H + 2) (nI : ℤ)
    (sr2lkrt_gadd (sr2lkrt_gv (z := (H : ℤ)) (by sr2lnkrtTu_l)) (sr2lkrt_gk (kw 2 (by omega))) (by push_cast; ring) (ab _ (by omega)))
    (sr2lkrt_gv (by sr2lnkrtTu_l)) (by omega) ?_)
  refine Stmt.Runs.seq (sr2lkrt_rstore (H + 3) (cJ : ℤ)
    (sr2lkrt_gadd (sr2lkrt_gv (z := (H : ℤ)) (by sr2lnkrtTu_l)) (sr2lkrt_gk (kw 3 (by omega))) (by push_cast; ring) (ab _ (by omega)))
    (sr2lkrt_gv (by sr2lnkrtTu_l)) (by omega) ?_)
  refine Stmt.Runs.seq (sr2lkrt_rstore (H + 4) (FREE : ℤ)
    (sr2lkrt_gadd (sr2lkrt_gv (z := (H : ℤ)) (by sr2lnkrtTu_l)) (sr2lkrt_gk (kw 4 (by omega))) (by push_cast; ring) (ab _ (by omega)))
    (sr2lkrt_gv (by sr2lnkrtTu_l)) (by omega) ?_)
  refine Stmt.Runs.seq (sr2lkrt_rstore (H + 5) (EO : ℤ)
    (sr2lkrt_gadd (sr2lkrt_gv (z := (H : ℤ)) (by sr2lnkrtTu_l)) (sr2lkrt_gk (kw 5 (by omega))) (by push_cast; ring) (ab _ (by omega)))
    (sr2lkrt_gv (by sr2lnkrtTu_l)) (by omega) ?_)
  refine Stmt.Runs.seq (sr2lkrt_rstore (H + 6) ((EIg : ℤ) + μ (OFFE + RB))
    (sr2lkrt_gadd (sr2lkrt_gv (z := (H : ℤ)) (by sr2lnkrtTu_l)) (sr2lkrt_gk (kw 6 (by omega))) (by push_cast; ring) (ab _ (by omega)))
    (sr2lkrt_gadd (sr2lkrt_gv (z := (EIg : ℤ)) (by sr2lnkrtTu_l)) (sr2lkrt_gv (z := μ (OFFE + RB)) (by sr2lnkrtTu_l)) rfl bb1) (by omega) ?_)
  refine Stmt.Runs.seq (sr2lkrt_rstore (H + 7) ((EDg : ℤ) + μ (OFFE + RB))
    (sr2lkrt_gadd (sr2lkrt_gv (z := (H : ℤ)) (by sr2lnkrtTu_l)) (sr2lkrt_gk (kw 7 (by omega))) (by push_cast; ring) (ab _ (by omega)))
    (sr2lkrt_gadd (sr2lkrt_gv (z := (EDg : ℤ)) (by sr2lnkrtTu_l)) (sr2lkrt_gv (z := μ (OFFE + RB)) (by sr2lnkrtTu_l)) rfl bb2) (by omega) ?_)
  refine Stmt.Runs.seq (sr2lkrt_rstore (H + 8) (LO : ℤ)
    (sr2lkrt_gadd (sr2lkrt_gv (z := (H : ℤ)) (by sr2lnkrtTu_l)) (sr2lkrt_gk (kw 8 (by omega))) (by push_cast; ring) (ab _ (by omega)))
    (sr2lkrt_gv (by sr2lnkrtTu_l)) (by omega) ?_)
  refine Stmt.Runs.seq (sr2lkrt_rstore (H + 9) ((KL : ℤ) + μ (OFFL + SB))
    (sr2lkrt_gadd (sr2lkrt_gv (z := (H : ℤ)) (by sr2lnkrtTu_l)) (sr2lkrt_gk (kw 9 (by omega))) (by push_cast; ring) (ab _ (by omega)))
    (sr2lkrt_gadd (sr2lkrt_gv (z := (KL : ℤ)) (by sr2lnkrtTu_l)) (sr2lkrt_gv (z := μ (OFFL + SB)) (by sr2lnkrtTu_l)) rfl bb4) (by omega) ?_)
  refine Stmt.Runs.seq (sr2lkrt_rstore (H + 10) ((EPO : ℤ) + μ (OFFE + RB))
    (sr2lkrt_gadd (sr2lkrt_gv (z := (H : ℤ)) (by sr2lnkrtTu_l)) (sr2lkrt_gk (kw 10 (by omega))) (by push_cast; ring) (ab _ (by omega)))
    (sr2lkrt_gadd (sr2lkrt_gv (z := (EPO : ℤ)) (by sr2lnkrtTu_l)) (sr2lkrt_gv (z := μ (OFFE + RB)) (by sr2lnkrtTu_l)) rfl bb3) (by omega) ?_)
  refine Stmt.Runs.seq (sr2lkrt_rstore (H + 11) (EP : ℤ)
    (sr2lkrt_gadd (sr2lkrt_gv (z := (H : ℤ)) (by sr2lnkrtTu_l)) (sr2lkrt_gk (kw 11 (by omega))) (by push_cast; ring) (ab _ (by omega)))
    (sr2lkrt_gv (by sr2lnkrtTu_l)) (by omega) ?_)
  refine Stmt.Runs.seq (sr2lkrt_rstore (H + 12) ((GOL : ℤ) + μ (OFFL + SB))
    (sr2lkrt_gadd (sr2lkrt_gv (z := (H : ℤ)) (by sr2lnkrtTu_l)) (sr2lkrt_gk (kw 12 (by omega))) (by push_cast; ring) (ab _ (by omega)))
    (sr2lkrt_gadd (sr2lkrt_gv (z := (GOL : ℤ)) (by sr2lnkrtTu_l)) (sr2lkrt_gv (z := μ (OFFL + SB)) (by sr2lnkrtTu_l)) rfl bb5) (by omega) ?_)
  refine Stmt.Runs.seq (sr2lkrt_rstore (H + 13) (LPGL : ℤ)
    (sr2lkrt_gadd (sr2lkrt_gv (z := (H : ℤ)) (by sr2lnkrtTu_l)) (sr2lkrt_gk (kw 13 (by omega))) (by push_cast; ring) (ab _ (by omega)))
    (sr2lkrt_gv (by sr2lnkrtTu_l)) (by omega) ?_)
  refine Stmt.Runs.seq (sr2lkrt_rstore (H + 14) (SIG : ℤ)
    (sr2lkrt_gadd (sr2lkrt_gv (z := (H : ℤ)) (by sr2lnkrtTu_l)) (sr2lkrt_gk (kw 14 (by omega))) (by push_cast; ring) (ab _ (by omega)))
    (sr2lkrt_gv (by sr2lnkrtTu_l)) (by omega) ?_)
  refine Stmt.Runs.seq (sr2lkrt_rstore (H + 15) (NSIG : ℤ)
    (sr2lkrt_gadd (sr2lkrt_gv (z := (H : ℤ)) (by sr2lnkrtTu_l)) (sr2lkrt_gk (kw 15 (by omega))) (by push_cast; ring) (ab _ (by omega)))
    (sr2lkrt_gv (by sr2lnkrtTu_l)) (by omega) (sr2lkrt_rset ((LO + cR * cJ + 1 : ℕ) : ℤ)
      (sr2lkrt_gadd (sr2lkrt_gadd (z := ((LO + cR * cJ : ℕ) : ℤ)) (sr2lkrt_gv (z := (LO : ℤ)) (by sr2lnkrtTu_l))
        (sr2lkrt_gmul (z := ((cR * cJ : ℕ) : ℤ)) (sr2lkrt_gv (z := (cR : ℤ)) (by sr2lnkrtTu_l))
          (sr2lkrt_gv (z := (cJ : ℤ)) (by sr2lnkrtTu_l)) (by push_cast; ring) (ab _ (by omega)))
        (by push_cast; ring) (ab _ (by omega))) (sr2lkrt_gk (kw 1 (by omega)))
        (by push_cast; ring) (ab _ (by omega))) ?_))
  -- the final memory
  have c3 : ∀ x, x < LO → μ3 x = μ2 x := fun x hx => hf3 x (Or.inl hx)
  have c2 : ∀ x, x < EO → μ2 x = μ1 x := fun x hx => hf2 x (Or.inl hx)
  have hlow3 : ∀ x, x < FREE → μ3 x = μ x := fun x hx => by rw [c3 x (by omega), hlow2 x hx]
  refine ⟨by simp, ?_⟩
  simp only [Sr2lnkrtTuTwOut, ← hEO, ← hLO]
  refine ⟨fun i hi j hj => ?_, fun ρ hρ => ?_, fun idx hidx => ?_, ?_, fun x hx => ?_⟩
  · have : (i + 1) * cJ ≤ nI * cJ := Nat.mul_le_mul_right _ hi
    rw [add_mul] at this
    simp (disch := (set_option lincert false in omega)) only [sr2lkrt_upd_ne]
    rw [c3 _ (by omega), c2 _ (by omega), hT1 i hi j hj]
  · simp (disch := (set_option lincert false in omega)) only [sr2lkrt_upd_ne]
    rw [c3 _ (by omega), hEO2 ρ (by omega), hlow1 _ (by omega)]
  · simp (disch := (set_option lincert false in omega)) only [sr2lkrt_upd_ne]
    rw [hLO3 idx (by omega), hlow2 _ (by omega)]
  · simp (disch := (set_option lincert false in omega)) only [sr2lkrt_upd_ne, sr2lkrt_upd_eq]
    simp
  · simp (disch := (set_option lincert false in omega)) only [sr2lkrt_upd_ne]
    rcases hx with ⟨hx1, -⟩ | hx
    · exact hlow3 x hx1
    · rw [hf3 x (Or.inr (by omega)), hf2 x (Or.inr (by omega)), hf1 x (Or.inr (by omega))]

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
# Nested kind RAM, wTups: the loop over tuples (`ModSr2LayNestedKindRamTuTl`)

Prefix `sr2lnkrtTuTl`. Generic. Mirrors `sr2lkrtTl_meets`.

**`sr2lnkrtTuTl_meets`**: `sr2lnkrtTuTlBody iTw`, args `sr2lnkrtTuTlA` = `[nT, TT, TUP, FREE0, nI,
nJ1, sT, OFFE, EIg, EDg, EPO, EP, OFFL, KL, GOL, LPGL]`. For `τ < nT` it reads the tuple table row
`TT[8τ ..] = [pop, cR, cJ, JOF, SIG, NSIG, RB, SB]` and calls `sr2lnkrtTuTw` with header
`TUP + 1 + 16τ` and free pointer `sr2lnkrtTuTlFr FREE0 nI cR cJ τ`; then `TUP[0] := nT`. Returns
the final free pointer. Afterwards `Sr2lnkrtTuTwDat` holds for every tuple against the input
memory.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The data part of `Sr2lnkrtTuTwOut`. -/
def Sr2lnkrtTuTwDat (μ μ' : ℕ → ℤ)
    (FREE H nI cR cJ nJ1 POP SIG NSIG RB SB sT OFFE EIg EDg EPO EP OFFL KL GOL LPGL : ℕ)
    (jf : ℕ → ℕ) : Prop :=
  (∀ i < nI, ∀ j < cJ, μ' (FREE + i * cJ + j) = μ (sT + (i * nJ1 + jf j))) ∧
  (∀ ρ ≤ cR, μ' (FREE + nI * cJ + ρ) = μ (OFFE + RB + ρ) - μ (OFFE + RB)) ∧
  (∀ idx ≤ cR * cJ, μ' (FREE + nI * cJ + cR + 1 + idx) = μ (OFFL + SB + idx) - μ (OFFL + SB)) ∧
  (μ' H = POP ∧ μ' (H + 1) = cR ∧ μ' (H + 2) = nI ∧ μ' (H + 3) = cJ ∧ μ' (H + 4) = FREE ∧
    μ' (H + 5) = FREE + nI * cJ ∧ μ' (H + 6) = EIg + μ (OFFE + RB) ∧
    μ' (H + 7) = EDg + μ (OFFE + RB) ∧ μ' (H + 8) = FREE + nI * cJ + cR + 1 ∧
    μ' (H + 9) = KL + μ (OFFL + SB) ∧ μ' (H + 10) = EPO + μ (OFFE + RB) ∧ μ' (H + 11) = EP ∧
    μ' (H + 12) = GOL + μ (OFFL + SB) ∧ μ' (H + 13) = LPGL ∧ μ' (H + 14) = SIG ∧
    μ' (H + 15) = NSIG)

/-- The data survive writes outside the tuple's block and header. -/
theorem sr2lnkrtTuTw_dat_congr {μ μ1 μ2 : ℕ → ℤ}
    {FREE H nI cR cJ nJ1 POP SIG NSIG RB SB sT OFFE EIg EDg EPO EP OFFL KL GOL LPGL : ℕ}
    {jf : ℕ → ℕ}
    (h : Sr2lnkrtTuTwDat μ μ1 FREE H nI cR cJ nJ1 POP SIG NSIG RB SB sT OFFE EIg EDg EPO EP OFFL
      KL GOL LPGL jf)
    (h1 : ∀ x, FREE ≤ x → x < sr2lnkrtTuTwEnd FREE nI cR cJ → μ2 x = μ1 x)
    (h2 : ∀ x, H ≤ x → x < H + 16 → μ2 x = μ1 x) :
    Sr2lnkrtTuTwDat μ μ2 FREE H nI cR cJ nJ1 POP SIG NSIG RB SB sT OFFE EIg EDg EPO EP OFFL KL
      GOL LPGL jf := by
  obtain ⟨a1, a2, a3, a4⟩ := h
  unfold sr2lnkrtTuTwEnd at h1
  refine ⟨fun i hi j hj => ?_, fun ρ hρ => ?_, fun idx hidx => ?_, ?_⟩
  · have : (i + 1) * cJ ≤ nI * cJ := Nat.mul_le_mul_right _ hi
    rw [add_mul] at this
    rw [h1 _ (by omega) (by omega)]; exact a1 i hi j hj
  · rw [h1 _ (by omega) (by omega)]; exact a2 ρ hρ
  · rw [h1 _ (by omega) (by omega)]; exact a3 idx hidx
  · obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15⟩ := a4
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals first
      | (rw [h2 _ (by omega) (by omega)]; assumption)
      | (rw [h2 _ (by omega) (by omega)])

/-- The data read the same sources. -/
theorem sr2lnkrtTuTw_dat_src {μ μc μ' : ℕ → ℤ}
    {FREE H nI cR cJ nJ1 POP SIG NSIG RB SB sT OFFE EIg EDg EPO EP OFFL KL GOL LPGL : ℕ}
    {jf : ℕ → ℕ}
    (h : Sr2lnkrtTuTwDat μc μ' FREE H nI cR cJ nJ1 POP SIG NSIG RB SB sT OFFE EIg EDg EPO EP OFFL
      KL GOL LPGL jf)
    (hj : ∀ j < cJ, jf j < nJ1)
    (s1 : ∀ q < nI * nJ1, μc (sT + q) = μ (sT + q))
    (s2 : ∀ ρ ≤ cR, μc (OFFE + RB + ρ) = μ (OFFE + RB + ρ))
    (s3 : ∀ idx ≤ cR * cJ, μc (OFFL + SB + idx) = μ (OFFL + SB + idx)) :
    Sr2lnkrtTuTwDat μ μ' FREE H nI cR cJ nJ1 POP SIG NSIG RB SB sT OFFE EIg EDg EPO EP OFFL KL
      GOL LPGL jf := by
  obtain ⟨a1, a2, a3, a4⟩ := h
  have e2 : μc (OFFE + RB) = μ (OFFE + RB) := by simpa using s2 0 (by omega)
  have e3 : μc (OFFL + SB) = μ (OFFL + SB) := by simpa using s3 0 (by omega)
  refine ⟨fun i hi j hj' => ?_, fun ρ hρ => ?_, fun idx hidx => ?_, ?_⟩
  · rw [a1 i hi j hj']
    have := hj j hj'
    have : (i + 1) * nJ1 ≤ nI * nJ1 := Nat.mul_le_mul_right _ hi
    rw [add_mul] at this
    exact s1 _ (by omega)
  · rw [a2 ρ hρ, s2 ρ hρ, e2]
  · rw [a3 idx hidx, s3 idx hidx, e3]
  · rw [e2, e3] at a4; exact a4

/-- Args `[nT, TT, TUP, FREE0, nI, nJ1, sT, OFFE, EIg, EDg, EPO, EP, OFFL, KL, GOL, LPGL]`;
locals `16 τ, 17 FREE, 18` the table row. -/
def sr2lnkrtTuTlBody (iTw : ℕ) : Stmt :=
  .set 17 (v 3) ;;
  Stmt.for 16 (v 0)
    (.set 18 (v 1 +' k 8 *' v 16) ;;
     .call iTw [v 17, v 2 +' k 1 +' k 16 *' v 16, v 4, M (v 18 +' k 1), M (v 18 +' k 2), v 5,
       M (v 18), M (v 18 +' k 3), M (v 18 +' k 4), M (v 18 +' k 5), M (v 18 +' k 6),
       M (v 18 +' k 7), v 6, v 7, v 8, v 9, v 10, v 11, v 12, v 13, v 14, v 15] 17) ;;
  .store (v 2) (v 0) ;;
  .set 0 (v 17)

def sr2lnkrtTuTlA (nT TT TUP FREE0 nI nJ1 sT OFFE EIg EDg EPO EP OFFL KL GOL LPGL : ℕ) :
    List ℤ :=
  [nT, TT, TUP, FREE0, nI, nJ1, sT, OFFE, EIg, EDg, EPO, EP, OFFL, KL, GOL, LPGL].map
    fun x : ℕ => (x : ℤ)

/-- The free pointer before tuple `τ`. -/
def sr2lnkrtTuTlFr (F0 nI : ℕ) (cR cJ : ℕ → ℕ) : ℕ → ℕ
  | 0 => F0
  | τ + 1 => sr2lnkrtTuTwEnd (sr2lnkrtTuTlFr F0 nI cR cJ τ) nI (cR τ) (cJ τ)

theorem sr2lnkrtTuTlFr_mono (F0 nI : ℕ) (cR cJ : ℕ → ℕ) {τ τ' : ℕ} (h : τ ≤ τ') :
    sr2lnkrtTuTlFr F0 nI cR cJ τ ≤ sr2lnkrtTuTlFr F0 nI cR cJ τ' := by
  induction τ' with
  | zero => obtain rfl : τ = 0 := by omega
            exact le_rfl
  | succ τ' ih =>
    rcases Nat.lt_or_ge τ (τ' + 1) with h' | h'
    · refine le_trans (ih (by omega)) ?_
      show _ ≤ sr2lnkrtTuTwEnd _ _ _ _; unfold sr2lnkrtTuTwEnd; omega
    · obtain rfl : τ = τ' + 1 := by omega
      exact le_rfl

/-- Time of the tuple loop. -/
def sr2lnkrtTuTlT (nI : ℕ) (cR cJ : ℕ → ℕ) (nT : ℕ) : ℕ :=
  ∑ τ ∈ Finset.range nT, (sr2lnkrtTuTwT nI (cR τ) (cJ τ) + 120) + 30

set_option maxHeartbeats 16000000 in
/-- **The loop over tuples.** -/
theorem sr2lnkrtTuTl_meets {lim : Limits} {P : Program} {p iTw iTcp iG iSh d : ℕ}
    (hp : P[p]? = some (sr2lnkrtTuTlBody iTw)) (hTw : P[iTw]? = some (sr2lnkrtTuTwBody iTcp iSh))
    (hTcp : P[iTcp]? = some (sr2lkrtTcpBody iG))
    (hG : P[iG]? = some sr2lkrtGatherBody) (hSh : P[iSh]? = some sr2lkrtShiftBody)
    (hd : d + 3 < lim.depth) {μ : ℕ → ℤ}
    {nT TT TUP FREE0 nI nJ1 sT OFFE EIg EDg EPO EP OFFL KL GOL LPGL : ℕ}
    (pop cR cJ JOF SIG NSIG RB SB : ℕ → ℕ) (jf : ℕ → ℕ → ℕ)
    (hlay : TUP + 1 + 16 * nT ≤ TT ∧ TT + 8 * nT ≤ FREE0) (hFs : FREE0 ≤ lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word)
    (htab : ∀ τ < nT, μ (TT + 8 * τ) = pop τ ∧ μ (TT + 8 * τ + 1) = cR τ ∧
      μ (TT + 8 * τ + 2) = cJ τ ∧ μ (TT + 8 * τ + 3) = JOF τ ∧ μ (TT + 8 * τ + 4) = SIG τ ∧
      μ (TT + 8 * τ + 5) = NSIG τ ∧ μ (TT + 8 * τ + 6) = RB τ ∧ μ (TT + 8 * τ + 7) = SB τ)
    (hin : ∀ τ < nT, ∀ μc : ℕ → ℤ,
      (∀ x, x < FREE0 ∧ (x < TUP + 1 ∨ TUP + 1 + 16 * nT ≤ x) → μc x = μ x) →
      Sr2lnkrtTuTwIn lim μc (sr2lnkrtTuTlFr FREE0 nI cR cJ τ) (TUP + 1 + 16 * τ) nI (cR τ)
        (cJ τ) nJ1 (pop τ) (JOF τ) (SIG τ) (NSIG τ) (RB τ) (SB τ) sT OFFE EIg EDg EPO EP OFFL KL
        GOL LPGL (jf τ))
    (hsrc : ∀ τ < nT, (∀ q < nI * nJ1, sT + q < FREE0 ∧ TUP + 1 + 16 * nT ≤ sT + q) ∧
      (∀ ρ ≤ cR τ, OFFE + RB τ + ρ < FREE0 ∧ TUP + 1 + 16 * nT ≤ OFFE + RB τ + ρ) ∧
      (∀ idx ≤ cR τ * cJ τ, OFFL + SB τ + idx < FREE0 ∧ TUP + 1 + 16 * nT ≤ OFFL + SB τ + idx)) :
    Meets lim P p d (sr2lnkrtTuTlA nT TT TUP FREE0 nI nJ1 sT OFFE EIg EDg EPO EP OFFL KL GOL LPGL)
      μ (sr2lnkrtTuTlT nI cR cJ nT) fun r μ' =>
      r = (sr2lnkrtTuTlFr FREE0 nI cR cJ nT : ℤ) ∧ μ' TUP = (nT : ℤ) ∧
      (∀ τ < nT, Sr2lnkrtTuTwDat μ μ' (sr2lnkrtTuTlFr FREE0 nI cR cJ τ) (TUP + 1 + 16 * τ) nI
        (cR τ) (cJ τ) nJ1 (pop τ) (SIG τ) (NSIG τ) (RB τ) (SB τ) sT OFFE EIg EDg EPO EP OFFL KL
        GOL LPGL (jf τ)) ∧
      ∀ x, (x < FREE0 ∧ (x < TUP ∨ TUP + 1 + 16 * nT ≤ x)) ∨
        sr2lnkrtTuTlFr FREE0 nI cR cJ nT ≤ x → μ' x = μ x := by
  refine Meets.of_body hp ?_
  unfold sr2lnkrtTuTlBody
  set Fr := sr2lnkrtTuTlFr FREE0 nI cR cJ with hFr
  set A := sr2lnkrtTuTlA nT TT TUP FREE0 nI nJ1 sT OFFE EIg EDg EPO EP OFFL KL GOL LPGL with hA
  obtain ⟨hl1, hl2⟩ := hlay
  have hF0 : ∀ τ, FREE0 ≤ Fr τ := fun τ => sr2lnkrtTuTlFr_mono FREE0 nI cR cJ (Nat.zero_le τ)
  have hFm : ∀ τ τ', τ ≤ τ' → Fr τ ≤ Fr τ' := fun _ _ h => sr2lnkrtTuTlFr_mono FREE0 nI cR cJ h
  have ab : ∀ a : ℕ, a ≤ lim.space → |((a : ℕ) : ℤ)| ≤ lim.word := fun a ha => by
    rw [abs_le]; constructor <;> push_cast <;> omega
  let I : ℕ → State → Prop := fun τ σ => ∃ (loc μc : ℕ → ℤ), σ = ⟨loc, μc⟩ ∧
    (∀ i < 16, loc i = A.getD i 0) ∧ loc 17 = (Fr τ : ℤ) ∧
    (∀ τ' < τ, Sr2lnkrtTuTwDat μ μc (Fr τ') (TUP + 1 + 16 * τ') nI (cR τ') (cJ τ') nJ1 (pop τ')
      (SIG τ') (NSIG τ') (RB τ') (SB τ') sT OFFE EIg EDg EPO EP OFFL KL GOL LPGL (jf τ')) ∧
    (∀ x, (x < FREE0 ∧ (x < TUP + 1 ∨ TUP + 1 + 16 * τ ≤ x)) ∨ Fr τ ≤ x → μc x = μ x)
  refine Ends.setThen ?_ (by simp [Expr.Safe]) (by simp [Expr.cost, sr2lnkrtTuTlT])
  refine Ends.next (∑ τ ∈ Finset.range nT, (sr2lnkrtTuTwT nI (cR τ) (cJ τ) + 120) + 10)
    (Ends.forVar I nT (fun τ => sr2lnkrtTuTwT nI (cR τ) (cJ τ) + 100) ?start ?round ?done ?bound
      (by have := ab nT (by omega); rw [abs_le] at this; exact this.2) (by
        simp only [Expr.cost, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
          smul_eq_mul]; omega))
    (by simp only [sr2lnkrtTuTlT, Expr.cost]; omega)
  case start =>
    refine ⟨_, μ, rfl, fun i hi => ?_, ?_, fun τ' hτ' => absurd hτ' (by omega), fun _ _ => rfl⟩
    · simp only [Function.update_apply]
      rw [if_neg (by omega), if_neg (by omega)]; rfl
    · simp only [Function.update_apply, if_neg (show (17 : ℕ) ≠ 16 by omega), if_true]
      simp [Expr.val, frame, hA, sr2lnkrtTuTlA, hFr, sr2lnkrtTuTlFr]
  case bound =>
    rintro τ σ hτ - ⟨loc, μc, rfl, hl, -⟩
    have h0 := hl 0 (by norm_num)
    simp only [hA, sr2lnkrtTuTlA] at h0
    exact ⟨trivial, by simpa [Expr.val] using h0⟩
  case done =>
    rintro σ - ⟨loc, μc, rfl, hl, h15, hdat, hfr⟩
    have e0 : loc 0 = (nT : ℤ) := by simpa [hA, sr2lnkrtTuTlA] using hl 0 (by norm_num)
    have e2 : loc 2 = (TUP : ℤ) := by simpa [hA, sr2lnkrtTuTlA] using hl 2 (by norm_num)
    have hTUPs : TUP < lim.space := by omega
    refine Ends.storeThen ?_ ⟨trivial, trivial, ?_⟩ (by simp only [Expr.cost, sr2lnkrtTuTlT]; omega)
    swap
    · simp only [Expr.val, e2, Limits.Addr]; constructor <;> push_cast <;> omega
    refine Ends.setLast ?_ trivial (by simp only [Expr.cost, sr2lnkrtTuTlT]; omega)
    simp only [Expr.val, e0, e2, Int.toNat_natCast]
    refine ⟨by simp [h15], by simp, fun τ hτ => ?_, fun x hx => ?_⟩
    · refine sr2lnkrtTuTw_dat_congr (hdat τ hτ) (fun x h1 h2 => ?_) (fun x h1 h2 => ?_)
      · have := hF0 τ
        simp only [Function.update_apply]; rw [if_neg (by omega)]
      · simp only [Function.update_apply]; rw [if_neg (by omega)]
    · have := hF0 nT
      simp only [Function.update_apply]
      rw [if_neg (by omega)]
      exact hfr x (by omega)
  case round =>
    rintro τ σ hτ hτ14 ⟨loc, μc, rfl, hl, h15, hdat, hfr⟩
    replace hτ14 : loc 16 = τ := hτ14
    have e : ∀ i < 16, loc i = A.getD i 0 := hl
    have e1 : loc 1 = (TT : ℤ) := by simpa [hA, sr2lnkrtTuTlA] using e 1 (by norm_num)
    have hTTs : TT + 8 * τ + 8 ≤ lim.space := by omega
    have kw : ∀ c : ℕ, c ≤ 16 → ((c : ℕ) : ℤ) ≤ lim.word := fun c hc => by
      have : 16 ≤ lim.space := by omega
      push_cast; omega
    -- the table row
    refine Ends.setValThen ((TT + 8 * τ : ℕ) : ℤ) ?_ (sr2lkrt_gadd (sr2lkrt_gv e1)
      (sr2lkrt_gmul (z := ((8 * τ : ℕ) : ℤ)) (sr2lkrt_gk (kw 8 (by omega))) (sr2lkrt_gv hτ14)
        (by push_cast; ring) (ab _ (by omega))) (by push_cast; ring) (ab _ (by omega)))
      (by simp only [Expr.cost]; omega)
    set L1 := Function.update loc 18 ((TT + 8 * τ : ℕ) : ℤ) with hL1
    have g : ∀ i, i < 18 → L1 i = loc i := fun i hi => sr2lkrt_upd_ne (by omega)
    have g16 : L1 18 = ((TT + 8 * τ : ℕ) : ℤ) := sr2lkrt_upd_eq rfl
    obtain ⟨t0, t1, t2, t3, t4, t5, t6, t7⟩ := htab τ hτ
    have mt : ∀ f < 8, μc (TT + 8 * τ + f) = μ (TT + 8 * τ + f) := fun f hf =>
      hfr _ (Or.inl ⟨by omega, Or.inr (by omega)⟩)
    have gm : ∀ f < 8, ∀ z : ℤ, μ (TT + 8 * τ + f) = z →
        (M (v 18 +' k f)).Gives lim ⟨L1, μc⟩ z := fun f hf z hz =>
      sr2lkrt_gM (b := TT + 8 * τ + f) (sr2lkrt_gadd (sr2lkrt_gv g16) (sr2lkrt_gk (kw f (by omega)))
        (by push_cast; ring) (ab _ (by omega))) (by omega) (by show μc _ = _; rw [mt f hf, hz])
    have gm0 : (M (v 18)).Gives lim ⟨L1, μc⟩ (pop τ : ℤ) :=
      sr2lkrt_gM (b := TT + 8 * τ) (sr2lkrt_gv g16) (by omega)
        (by show μc _ = _; rw [show TT + 8 * τ = TT + 8 * τ + 0 by rfl, mt 0 (by omega)]; exact t0)
    -- the call
    have hagree : ∀ x, x < FREE0 ∧ (x < TUP + 1 ∨ TUP + 1 + 16 * nT ≤ x) → μc x = μ x :=
      fun x ⟨h1, h2⟩ => hfr x (Or.inl ⟨h1, by omega⟩)
    have hinτ := hin τ hτ μc hagree
    have hjf : ∀ j < cJ τ, jf τ j < nJ1 := fun j hj => (hinτ.cols j hj).2
    have hcall := sr2lnkrtTuTw_meets (d := d + 1) hTw hTcp hG hSh (by omega) hinτ
    have hHs : TUP + 1 + 16 * τ + 16 ≤ lim.space := by omega
    refine Ends.callLast hcall (fun r μ' ⟨hr, hout⟩ => ?_) ?_ (by omega) ?_
    rotate_left
    · have lv : ∀ i, i < 16 → L1 i = A.getD i 0 := fun i hi => by rw [g i (by omega)]; exact e i hi
      have l15 : L1 17 = (Fr τ : ℤ) := by rw [g 17 (by norm_num)]; exact h15
      have l14 : L1 16 = (τ : ℤ) := by rw [g 16 (by norm_num)]; exact hτ14
      have gA : ∀ i, i < 16 → (v i).Gives lim ⟨L1, μc⟩ (A.getD i 0) := fun i hi =>
        sr2lkrt_gv (lv i hi)
      have gH : (v 2 +' k 1 +' k 16 *' v 16).Gives lim ⟨L1, μc⟩ ((TUP + 1 + 16 * τ : ℕ) : ℤ) :=
        sr2lkrt_gadd (z := ((TUP + 1 + 16 * τ : ℕ) : ℤ))
          (sr2lkrt_gadd (z := ((TUP + 1 : ℕ) : ℤ)) (gA 2 (by norm_num)) (sr2lkrt_gk (kw 1 (by omega)))
            (by simp [hA, sr2lnkrtTuTlA]) (ab (TUP + 1) (by omega)))
          (sr2lkrt_gmul (z := ((16 * τ : ℕ) : ℤ)) (sr2lkrt_gk (kw 16 (by omega)))
            (sr2lkrt_gv l14) (by push_cast; ring) (ab _ (by omega)))
          (by push_cast; ring) (ab _ (by omega))
      simp only [hA, sr2lnkrtTuTlA, List.map_cons, List.map_nil, List.getD_cons_succ,
        List.getD_cons_zero] at gA
      refine sr2lkrt_argsC (sr2lkrt_gv l15) ?_
      refine sr2lkrt_argsC gH ?_
      refine sr2lkrt_argsC (gA 4 (by norm_num)) ?_
      refine sr2lkrt_argsC (gm 1 (by norm_num) _ t1) ?_
      refine sr2lkrt_argsC (gm 2 (by norm_num) _ t2) ?_
      refine sr2lkrt_argsC (gA 5 (by norm_num)) ?_
      refine sr2lkrt_argsC gm0 ?_
      refine sr2lkrt_argsC (gm 3 (by norm_num) _ t3) ?_
      refine sr2lkrt_argsC (gm 4 (by norm_num) _ t4) ?_
      refine sr2lkrt_argsC (gm 5 (by norm_num) _ t5) ?_
      refine sr2lkrt_argsC (gm 6 (by norm_num) _ t6) ?_
      refine sr2lkrt_argsC (gm 7 (by norm_num) _ t7) ?_
      refine sr2lkrt_argsC (gA 6 (by norm_num)) ?_
      refine sr2lkrt_argsC (gA 7 (by norm_num)) ?_
      refine sr2lkrt_argsC (gA 8 (by norm_num)) ?_
      refine sr2lkrt_argsC (gA 9 (by norm_num)) ?_
      refine sr2lkrt_argsC (gA 10 (by norm_num)) ?_
      refine sr2lkrt_argsC (gA 11 (by norm_num)) ?_
      refine sr2lkrt_argsC (gA 12 (by norm_num)) ?_
      refine sr2lkrt_argsC (gA 13 (by norm_num)) ?_
      refine sr2lkrt_argsC (gA 14 (by norm_num)) ?_
      refine sr2lkrt_argsC (gA 15 (by norm_num)) ?_
      exact sr2lkrt_argsN
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Expr.cost]; omega
    -- after the call
    have hsucc : Fr (τ + 1) = sr2lnkrtTuTwEnd (Fr τ) nI (cR τ) (cJ τ) := rfl
    have hfr' := hout.2.2.2.2
    have hend : sr2lnkrtTuTwEnd (Fr τ) nI (cR τ) (cJ τ) =
        Fr τ + nI * cJ τ + cR τ + 1 + cR τ * cJ τ + 1 := by
      unfold sr2lnkrtTuTwEnd; ring
    have hframe : ∀ x, (x < Fr τ ∧ (x < TUP + 1 + 16 * τ ∨ TUP + 1 + 16 * τ + 16 ≤ x)) ∨
        Fr (τ + 1) ≤ x → μ' x = μc x := by
      intro x hx
      refine hfr' x ?_
      rw [hsucc, hend] at hx; omega
    have hdatτ : Sr2lnkrtTuTwDat μc μ' (Fr τ) (TUP + 1 + 16 * τ) nI (cR τ) (cJ τ) nJ1 (pop τ)
        (SIG τ) (NSIG τ) (RB τ) (SB τ) sT OFFE EIg EDg EPO EP OFFL KL GOL LPGL (jf τ) :=
      ⟨hout.1, hout.2.1, hout.2.2.1, hout.2.2.2.1⟩
    refine ⟨by simp [g 16 (by norm_num), hτ14], _, μ', rfl, fun i hi => ?_, ?_, fun τ' hτ' => ?_,
      fun x hx => ?_⟩
    · simp only [Function.update_apply]
      rw [if_neg (by omega), if_neg (by omega), g i (by omega)]; exact e i hi
    · simp only [Function.update_apply, if_neg (show (17 : ℕ) ≠ 16 by omega), if_true, hr, hsucc]
    · rcases Nat.lt_or_ge τ' τ with h' | h'
      · refine sr2lnkrtTuTw_dat_congr (hdat τ' h') (fun x h1 h2 => ?_) (fun x h1 h2 => ?_)
        · have h3 := hFm (τ' + 1) τ (by omega)
          have h4 : Fr (τ' + 1) = sr2lnkrtTuTwEnd (Fr τ') nI (cR τ') (cJ τ') := rfl
          have h5 := hF0 τ'
          exact hframe x (Or.inl ⟨by omega, Or.inr (by omega)⟩)
        · have := hF0 τ
          exact hframe x (Or.inl ⟨by omega, Or.inl (by omega)⟩)
      · obtain rfl : τ' = τ := by omega
        obtain ⟨s1, s2, s3⟩ := hsrc τ' hτ
        exact sr2lnkrtTuTw_dat_src hdatτ hjf
          (fun q hq => hagree _ ⟨(s1 q hq).1, Or.inr (s1 q hq).2⟩)
          (fun q hq => hagree _ ⟨(s2 q hq).1, Or.inr (s2 q hq).2⟩)
          (fun q hq => hagree _ ⟨(s3 q hq).1, Or.inr (s3 q hq).2⟩)
    · rw [hframe x ?_]
      · exact hfr x (by omega)
      · rcases hx with ⟨h1, h2⟩ | h1
        · have := hF0 τ; exact Or.inl ⟨by omega, by omega⟩
        · exact Or.inr h1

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
# W16(d) nested kind: crossing counts and the child row rate (`ModSr2LayNestedKindTupR`)

Nested item 3 (tuples), part 10. Prefix `sr2lnktr`.

* `sr2lnktr_pos_eq`: a position is the `nktPos` of its coordinates.
* `sr2lnktr_cross_card`: in group `g`, `|(tgt λ ∖ tgt μ) ∩ g| ≤ t · ks g · (fT g + oS g)`. A
  crossing is a fixed target of `λ`, or an omitted source position of `μ`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

namespace Sr2lnklGeo

variable {ent : List IncFactor × ℕ} (Γ : Sr2lnklGeo ent)

theorem sr2lnktr_pos_eq (p : ℕ) :
    Γ.nktPos (Γ.nktS p) (Γ.nktG p) (Γ.nktC p) (Γ.nktK p) (Γ.nktI p) = p := by
  unfold nktPos nktS nktG nktC nktK nktI
  simp only [Nat.div_add_mod']

/-- **Crossings of one group.** -/
theorem sr2lnktr_cross_card (fp : (s g c : ℕ) → ℕ → Equiv.Perm (Fin (Γ.fT g + Γ.fS g)))
    (t lam mu g : ℕ) :
    ((Γ.nktTgt fp t lam \ Γ.nktTgt fp t mu).filter fun p => Γ.nktG p = g).card ≤
      t * Γ.ks g * (Γ.fT g + Γ.oS g) := by
  let f : ℕ × ℕ × ℕ → ℕ := fun x =>
    if h : x.2.2 < Γ.fT g then
      Γ.nktPos x.1 g x.2.1 0 (fp x.1 g x.2.1 lam ⟨x.2.2, by omega⟩).val
    else if h' : x.2.2 - Γ.fT g < Γ.oS g then
      Γ.nktPos x.1 g x.2.1 1 (Γ.nktPO t mu x.1 g x.2.1 ⟨Γ.oT g + (x.2.2 - Γ.fT g), by omega⟩).val
    else 0
  have hsub : ((Γ.nktTgt fp t lam \ Γ.nktTgt fp t mu).filter fun p => Γ.nktG p = g) ⊆
      (range t ×ˢ range (Γ.ks g) ×ˢ range (Γ.fT g + Γ.oS g)).image f := by
    intro p hp
    simp only [mem_filter, mem_sdiff] at hp
    obtain ⟨⟨h1, h2⟩, hG⟩ := hp
    subst hG
    simp only [nktTgt, mem_filter, mem_range, nktIsT, Bool.and_eq_true, not_and] at h1 h2
    obtain ⟨hlt, hrb, h1⟩ := h1
    have h2 := h2 hlt hrb
    obtain ⟨hs, hg, hc⟩ := (Γ.nkt_rb_iff t p).1 hrb
    have hpe := Γ.sr2lnktr_pos_eq p
    simp only [mem_image, mem_product, mem_range]
    by_cases hk0 : Γ.nktK p = 0
    · rw [if_pos hk0] at h1
      by_cases hI : Γ.nktI p < Γ.fT (Γ.nktG p) + Γ.fS (Γ.nktG p)
      · rw [dif_pos hI, decide_eq_true_eq] at h1
        refine ⟨(Γ.nktS p, Γ.nktC p, ((fp (Γ.nktS p) (Γ.nktG p) (Γ.nktC p) lam).symm ⟨_, hI⟩).val),
          ⟨hs, hc, lt_of_lt_of_le h1 (Nat.le_add_right _ _)⟩, ?_⟩
        simp only [f, h1, dif_pos]
        have e : (⟨((fp (Γ.nktS p) (Γ.nktG p) (Γ.nktC p) lam).symm ⟨_, hI⟩).val, by omega⟩ :
            Fin (Γ.fT (Γ.nktG p) + Γ.fS (Γ.nktG p))) =
            (fp (Γ.nktS p) (Γ.nktG p) (Γ.nktC p) lam).symm ⟨_, hI⟩ := rfl
        rw [e, Equiv.apply_symm_apply]
        conv_rhs => rw [← hpe]
        rw [hk0]
      · rw [dif_neg hI] at h1; exact absurd h1 (by simp)
    · rw [if_neg hk0] at h1 h2
      by_cases hk1 : Γ.nktK p = 1
      · rw [if_pos hk1] at h1 h2
        by_cases hJ : Γ.nktI p < Γ.oT (Γ.nktG p) + Γ.oS (Γ.nktG p)
        · rw [dif_pos hJ] at h2
          have h2' : Γ.oT (Γ.nktG p) ≤
              ((Γ.nktPO t mu (Γ.nktS p) (Γ.nktG p) (Γ.nktC p)).symm ⟨_, hJ⟩).val := by
            simpa using h2
          set r := (Γ.nktPO t mu (Γ.nktS p) (Γ.nktG p) (Γ.nktC p)).symm ⟨_, hJ⟩ with hr
          have hrlt := r.isLt
          refine ⟨(Γ.nktS p, Γ.nktC p, Γ.fT (Γ.nktG p) + (r.val - Γ.oT (Γ.nktG p))),
            ⟨hs, hc, show Γ.fT (Γ.nktG p) + (r.val - Γ.oT (Γ.nktG p)) <
              Γ.fT (Γ.nktG p) + Γ.oS (Γ.nktG p) by omega⟩, ?_⟩
          have hn : ¬ (Γ.fT (Γ.nktG p) + (r.val - Γ.oT (Γ.nktG p)) < Γ.fT (Γ.nktG p)) := by omega
          have hm : Γ.fT (Γ.nktG p) + (r.val - Γ.oT (Γ.nktG p)) - Γ.fT (Γ.nktG p) <
              Γ.oS (Γ.nktG p) := by omega
          simp only [f, dif_neg hn, dif_pos hm]
          have e : (⟨Γ.oT (Γ.nktG p) + (Γ.fT (Γ.nktG p) + (r.val - Γ.oT (Γ.nktG p)) -
              Γ.fT (Γ.nktG p)), by omega⟩ : Fin (Γ.oT (Γ.nktG p) + Γ.oS (Γ.nktG p))) = r :=
            Fin.ext (by simp only; omega)
          rw [e, hr, Equiv.apply_symm_apply]
          conv_rhs => rw [← hpe]
          rw [hk1]
        · rw [dif_neg hJ] at h1; exact absurd h1 (by simp)
      · rw [if_neg hk1] at h1; exact absurd h1 (by simp)
  refine (card_le_card hsub).trans (card_image_le.trans ?_)
  simp only [card_product, card_range]
  ring_nf; exact le_rfl

end Sr2lnklGeo

section Tup

variable {ent : List IncFactor × ℕ} (Γ : Sr2lnklGeo ent) (t : ℕ)
  (fp : (s g c : ℕ) → ℕ → Equiv.Perm (Fin (Γ.fT g + Γ.fS g))) (Y : Sr2lnktFS Γ)
  {numR numI numJ w nPv : ℕ} (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nPv)
  (F : Sr2lcFrame numR numJ nPv) (rd : Sr2lcRd numI w)

/-- The envelope contains the receiving tag's targets. -/
theorem sr2lnktr_tgt_sub_Q (hY : Sr2lnktFSOK Γ t fp Y) (a l : ℕ) :
    Γ.nktTgt fp t (Γ.tag t a) ⊆
      sr2lnktQ Γ t fp Y (sr2lnktB Γ Y l (Γ.tag t a)) (sr2lnktK Γ Y l (Γ.tag t a)) := by
  unfold sr2lnktQ sr2lnktK
  split_ifs with h
  · exact hY.env_sub a
  · exact subset_rfl

/-- **The crossing total of a listed tuple**: `Σσ ≤ Σ_g t · ks g · (fT g + oS g)`. -/
theorem sr2lnktr_sig_sum (hY : Sr2lnktFSOK Γ t fp Y) {pIn pOut nP : ℕ} (ξ : ℕ → ZMod (2 ^ w))
    {c : Sr2Tup numR numJ w nP}
    (hc : c ∈ sr2ltmTups inst π F rd ξ (sr2lnktLab Γ t fp Y inst π F pIn pOut nP) nP) :
    c.sig.sum ≤ ∑ g ∈ range (sr2lnklG ent), t * Γ.ks g * (Γ.fT g + Γ.oS g) := by
  obtain ⟨τ, hτ, rfl⟩ := sr2ltm_mem inst π F rd ξ _ hc
  have hτ' : τ < (sr2lnktTrips Γ t fp Y inst π F).length := hτ
  have hmem : sr2lnktTr Γ t fp Y inst π F τ ∈ sr2lnktTrips Γ t fp Y inst π F := by
    unfold sr2lnktTr; rw [List.getD_eq_getElem _ _ hτ']; exact List.getElem_mem _
  obtain ⟨x, -, he⟩ := (sr2lnkt_trips_mem_iff Γ t fp Y inst π F).1 hmem
  change (sr2lnktSig Γ t fp Y (sr2lnktTr Γ t fp Y inst π F τ).1
    (sr2lnktTr Γ t fp Y inst π F τ).2.1 (sr2lnktTr Γ t fp Y inst π F τ).2.2.1).sum ≤ _
  rw [← he]
  simp only [sr2lnktEdgeT, sr2lnktTupOf]
  have hQ := sr2lnktr_tgt_sub_Q Γ t fp Y hY x.2.2.2.val (Γ.tag t (π x.2.1).val)
  change ∑ g ∈ range (sr2lnklG ent), _ ≤ _
  refine sum_le_sum fun g _ => le_trans (card_le_card ?_)
    (Γ.sr2lnktr_cross_card fp t (Γ.tag t (π x.2.1).val) (Γ.tag t x.2.2.2.val) g)
  exact filter_subset_filter _ (sdiff_subset_sdiff subset_rfl hQ)

end Tup

/-! ## The child row rate -/

/-- Pure arithmetic of `child_R`: `E ≤ n R`. -/
theorem sr2lnktr_arith {E n R cm Sc K Lr C σ : ℝ} (hE : E ≤ Lr * cm + Lr / K * Sc + C)
    (hK : Sc / K ≤ σ / 4) (hcm : 0 ≤ cm) (hc : cm ≤ R - σ) (hLr0 : 0 ≤ Lr)
    (hLr : Lr ≤ (n + 1) * (1 + σ / 16)) (hR : R ≤ 3) (hσ : 0 < σ) (hC : 0 ≤ C)
    (hn : 2 * (3 + C) / σ ≤ n) : E ≤ n * R := by
  have h1 : Lr / K * Sc = Lr * (Sc / K) := by ring
  have h2 : Lr * (Sc / K) ≤ Lr * (σ / 4) := mul_le_mul_of_nonneg_left hK hLr0
  have hR0 : 0 ≤ R - 3 * σ / 4 := by linarith [hc]
  have h3 : Lr * cm + Lr * (σ / 4) ≤ Lr * (R - 3 * σ / 4) := by nlinarith
  have h4 : Lr * (R - 3 * σ / 4) ≤ (n + 1) * (1 + σ / 16) * (R - 3 * σ / 4) :=
    mul_le_mul_of_nonneg_right hLr hR0
  have hn' : 2 * (3 + C) ≤ n * σ := by rwa [div_le_iff₀ hσ] at hn
  have hn0 : 0 ≤ n := le_trans (by positivity) hn
  nlinarith

/-- The crossing rate of a nested type: `m + o_i + o_f` (`0` otherwise). -/
def sr2lnktrC (b : Sr2Block) : ℚ :=
  match b.lrec with
  | .nested _ row _ => row.m + (row.chunks.1 + row.chunks.2.1)
  | _ => 0

/-- Facts of the crossing rate of a nested type: positions `fT + oS = b′ c`, `0 ≤ c`,
`c ≤ R − σ` (`env_r`), and `c ≤ |B_*| + |k| + |B − w|` (covered by `K`). -/
theorem sr2lnktr_C {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .nested)
    (hL : Sr2LaySpecOK S L) (nc : ℕ) (j : Fin L.nb) :
    ((sr2lnksFT L nc j + sr2lnksOS L nc j : ℕ) : ℚ) = sr2lnkBp L nc * sr2lnktrC (L.blk j) ∧
      0 ≤ sr2lnktrC (L.blk j) ∧ sr2lnktrC (L.blk j) ≤ (L.blk j).s.R - sr2LSlack ∧
      sr2lnktrC (L.blk j) ≤ |sr2lnkOuterRate (L.blk j)| + |sr2stBlockK (L.blk j)| +
        |(L.blk j).s.B - (L.blk j).w| := by
  obtain ⟨pc, row, grouped, hr⟩ := sr2ln_blk_nested hk hL j
  have hb := hL.blk j
  obtain ⟨_, hw, _, H⟩ := sr2ln_blk_ok hr hb
  obtain ⟨hm0, hf0, hoi, hof, _, _, _, _, hoiS, _, _, _, hk0, hroom⟩ := sr2lnk_rates_ok hr hb
  have hP : sr2lnksPos L nc j = sr2lnkPosOf L nc j := by simp [sr2lnksPos, j.isLt]
  have hPr : sr2lnkPosOf L nc j = sr2lnkPosRow L nc (L.blk j).s (L.blk j).w row := by
    simp only [sr2lnkPosOf, hr]
  have hC : sr2lnktrC (L.blk j) = row.m + (row.chunks.1 + row.chunks.2.1) := by
    simp only [sr2lnktrC, hr]
  have hK : sr2stBlockK (L.blk j) = row.k := by simp only [sr2stBlockK, hr]
  have hO : sr2lnkOuterRate (L.blk j) =
      (L.blk j).s.B - (L.blk j).w - row.k - (row.chunks.1 + row.chunks.2.1) + row.m := by
    simp only [sr2lnkOuterRate, hr]
  have mem : ∀ q ∈ [row.m, row.chunks.1, row.chunks.2.1], q ∈ sr2lnkRatesOf (L.blk j) := by
    intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    simp only [sr2lnkRatesOf, hr, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
    rcases hq with h | h | h <;> subst h <;> simp
  have c := fun q hq hq0 => sr2lnkP_cast L nc j (q := q) (mem q hq) hq0
  have cm := c row.m (by simp) hm0
  have coi := c row.chunks.1 (by simp) hoi
  have cof := c row.chunks.2.1 (by simp) hof
  have hσ : (0 : ℚ) < sr2LSlack := sr2LSlack_pos
  have henv := H.env_r
  have hS := H.env_room
  have hroomS : row.chunks.1 ≤ row.S := hoiS
  refine ⟨?_, by rw [hC]; linarith, by rw [hC]; linarith, ?_⟩
  · have e : sr2lnksFT L nc j + sr2lnksOS L nc j =
        sr2lnkP L nc row.m + (sr2lnkP L nc row.chunks.1 + sr2lnkP L nc row.chunks.2.1) := by
      simp only [sr2lnksFT, sr2lnksOS, hP, hPr, sr2lnkPosRow]
    rw [e, hC]; push_cast; rw [cm, coi, cof]; ring
  · rw [hC, hO, hK]
    have h1 : row.m + (row.chunks.1 + row.chunks.2.1) ≤
        ((L.blk j).s.B - (L.blk j).w - row.k - (row.chunks.1 + row.chunks.2.1) + row.m) +
          row.k + ((L.blk j).s.B - (L.blk j).w) := by
      linarith
    exact h1.trans (add_le_add (add_le_add (le_abs_self _) (le_abs_self _)) (le_abs_self _))

/-- `Σ_j |c_j|`. -/
noncomputable def sr2lnktrSc (L : Sr2LaySpec) : ℝ := ∑ j, |((sr2lnktrC (L.blk j) : ℚ) : ℝ)|

/-- The additive constant of the crossing total: `b′ (1 + H) Σ_j |c_j|`. -/
noncomputable def sr2lnktrCc (L : Sr2LaySpec) (nc : ℕ) : ℝ :=
  (sr2lnkBp L nc : ℝ) * (1 + L.nb) * sr2lnktrSc L

/-- The scale threshold of `child_R`: `log₂ N ≥ 2 (3 + Cc) / σ`. -/
noncomputable def sr2lnktrM (L : Sr2LaySpec) (nc : ℕ) : ℕ :=
  ⌈2 * (3 + sr2lnktrCc L nc) / (sr2LSlack : ℝ)⌉₊

/-- Nested populations have no target width. -/
theorem sr2lnktr_pop_t {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .nested)
    (hL : Sr2LaySpecOK S L) (j : Fin L.nb) (p : ℕ) : (L.pop j p).t = 0 := by
  obtain ⟨pc, row, grouped, hr⟩ := sr2ln_blk_nested hk hL j
  unfold Sr2LaySpec.pop
  rw [sr2ln_pops_nested hr]
  have hall : ∀ q ∈ sr2lnPops (L.blk j) row grouped, q.t = 0 := by
    unfold sr2lnPops
    split <;> simp [sr2lnInPop, sr2lnOutPop]
  rcases lt_or_ge p (sr2lnPops (L.blk j) row grouped).length with h | h
  · rw [List.getD_eq_getElem _ _ h]; exact hall _ (List.getElem_mem _)
  · rw [List.getD_eq_default _ _ h]; rfl

/-- **`child_R`** of the nested kind: a crossing list bounded by the per-type crossing positions
`t Σ_j ks_j (fT_j + oS_j)` keeps the child row rate nonnegative. -/
theorem sr2lnktr_child_R {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .nested)
    (hL : Sr2LaySpecOK S L) (hset : Sr2StepSetup S L) (hF : Sr2StepFBound S) {nc : ℕ}
    (hnc : 0 < nc) {η : ℚ} (hη : 0 < η) (hηm : η ≤ sr2lnkEmax L) {N : ℕ}
    (hN : 2 ^ (sr2lnkK L * sr2lnkBp L nc) ≤ N) (hM : 2 ^ sr2lnktrM L nc ≤ N) {es : List ℕ}
    (hdom : S.dom (es.map (srExchRate N))) (σs : List ℕ) (p : ℕ)
    (hσ : σs.sum ≤ sr2lnksT L nc η N es *
      ∑ j : Fin L.nb, sr2lnksKs L nc η N es j * (sr2lnksFT L nc j + sr2lnksOS L nc j)) :
    0 ≤ (sr2stChild S L N es σs p false).R := by
  set xs := es.map (srExchRate N) with hxs
  have hdom' : S.dom (sr2lnksXs N es) := hdom
  set n := Nat.log2 N with hn
  have hN0 : N ≠ 0 := by have := Nat.one_le_two_pow (n := sr2lnkK L * sr2lnkBp L nc); omega
  have hnM : sr2lnktrM L nc ≤ n := (Nat.le_log2 hN0).mpr hM
  have hbp : 0 < sr2lnkBp L nc := Nat.mul_pos hnc (Nat.mul_pos (sr2lnkM_pos L) (sr2lnkQ_pos L))
  have hn1 : 1 ≤ n := by
    have h1 : 1 ≤ sr2lnkK L * sr2lnkBp L nc := Nat.mul_pos (sr2lnkK_pos L) hbp
    exact le_trans h1 ((Nat.le_log2 hN0).mpr hN)
  -- the child row rate
  have h0 : L.mix xs (fun j => (L.pop j p).t) = 0 := by
    simp [Sr2LaySpec.mix, sr2lnktr_pop_t hk hL]
  have hchild : (sr2stChild S L N es σs p false).R =
      (S.st xs).R - (σs.sum : ℚ) / n := by
    simp only [sr2stChild, Sr2Lists.child, Bool.false_eq_true, ite_false, ← hxs, h0]
    unfold srExchRate
    rw [max_eq_right (by exact_mod_cast hn1)]
    ring
  rw [hchild, sub_nonneg, div_le_iff₀ (by exact_mod_cast hn1)]
  -- the state
  have hst : (S.st xs).R = L.mix xs (fun j => (L.blk j).s.R) := by rw [hL.st xs hdom]; rfl
  obtain ⟨_, _, _, hinv⟩ := hset xs hdom
  have hR3 : (S.st xs).R ≤ 3 := by
    have := hF xs hdom; unfold sr2fsF at this
    have := hinv.A_gt; have := hinv.B_gt; have := sr2LSlack_pos; linarith
  -- the grouping
  have hLr := sr2lnkq_Lr hk hL nc hη.le hN
  set lam : Fin L.nb → ℝ := fun j => ((L.lam (sr2lnksXs N es) j : ℚ) : ℝ) with hlamd
  have hlam : ∀ j, 0 ≤ lam j := fun j => by
    simp only [hlamd]; exact_mod_cast hL.lam_nonneg _ hdom' j
  have hsum : ∑ j, lam j = 1 := by
    simp only [hlamd]; rw [← Rat.cast_sum, hL.lam_sum _ hdom', Rat.cast_one]
  set cR : Fin L.nb → ℝ := fun j => ((sr2lnktrC (L.blk j) : ℚ) : ℝ) with hcR
  have hc0 : ∀ j, 0 ≤ cR j := fun j => by
    simp only [hcR]; exact_mod_cast (sr2lnktr_C hk hL nc j).2.1
  obtain ⟨-, -, -, h4⟩ := sr2lnk_group lam hlam hsum hbp (sr2lnkK_pos L) hLr cR hc0
  set Lr := sr2lnksLr L η N with hLrd
  set t := sr2lnksT L nc η N es with ht
  set ks := sr2lnksKs L nc η N es with hks
  -- E as positions
  have hE : (σs.sum : ℝ) ≤ (sr2lnkBp L nc : ℝ) * ((t : ℝ) * ∑ j, (ks j : ℝ) * cR j) := by
    have h1 : (σs.sum : ℝ) ≤ ((t * ∑ j : Fin L.nb, ks j *
        (sr2lnksFT L nc j + sr2lnksOS L nc j) : ℕ) : ℝ) := by exact_mod_cast hσ
    refine h1.trans (le_of_eq ?_)
    push_cast
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have e := (sr2lnktr_C hk hL nc j).1
    have e' : ((sr2lnksFT L nc j : ℝ) + (sr2lnksOS L nc j : ℝ)) =
        (sr2lnkBp L nc : ℝ) * cR j := by
      simp only [hcR]
      have := congrArg (fun q : ℚ => (q : ℝ)) e
      push_cast at this; exact this
    rw [e']; ring
  -- K covers Σ c
  have hSc : ∑ j, cR j = sr2lnktrSc L := by
    unfold sr2lnktrSc; exact Finset.sum_congr rfl fun j _ => (abs_of_nonneg (hc0 j)).symm
  have hKc : sr2lnktrSc L / (sr2lnkK L : ℝ) ≤ (sr2LSlack : ℝ) / 4 := by
    have hKge := sr2lnk_K_ge_all L
    have hσ : (0 : ℝ) < (sr2LSlack : ℝ) := by sr2_slack
    have hK : (0 : ℝ) < (sr2lnkK L : ℝ) := by exact_mod_cast sr2lnkK_pos L
    have hcb : sr2lnktrSc L ≤ ∑ j, |((sr2lnkOuterRate (L.blk j) : ℚ) : ℝ)| +
        ∑ j, |((sr2stBlockK (L.blk j) : ℚ) : ℝ)| +
        ∑ j, |(((L.blk j).s.B - (L.blk j).w : ℚ) : ℝ)| := by
      rw [← hSc, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j _ => ?_
      have := (sr2lnktr_C hk hL nc j).2.2.2
      simp only [hcR]
      have h' := (Rat.cast_le (K := ℝ)).2 this
      rw [Rat.cast_add, Rat.cast_add, Rat.cast_abs, Rat.cast_abs, Rat.cast_abs] at h'
      exact h'
    have hcost : (0 : ℝ) ≤ ∑ j, |sr2lnkCost L j| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    rw [div_le_iff₀ hK]
    rw [div_le_iff₀ hσ] at hKge
    nlinarith
  -- Lr bound
  have hδ0 : (0 : ℚ) < sr2lnksDel L := sr2lnksDel_pos hk hL
  have hηδ : η / sr2lnksDel L ≤ sr2LSlack / 16 := by
    rw [div_le_iff₀ hδ0]; have := sr2lnkEmax_le L hδ0.le; linarith
  have hLrle : Lr ≤ ((n : ℝ) + 1) * (1 + (sr2LSlack : ℝ) / 16) := by
    rw [hLrd, sr2lnksLr]
    have : ((((Nat.log2 N : ℚ) + 1) * (1 + η / sr2lnksDel L) : ℚ) : ℝ) ≤
        ((((Nat.log2 N : ℚ) + 1) * (1 + sr2LSlack / 16) : ℚ) : ℝ) := by
      exact_mod_cast mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    refine this.trans (le_of_eq ?_)
    push_cast; rfl
  have hLr0 : 0 ≤ Lr := le_trans (by positivity) hLr
  -- the mixed crossing rate
  have hcm : ∑ j, lam j * cR j ≤ ((S.st xs).R : ℝ) - (sr2LSlack : ℝ) := by
    rw [hst]
    have : ∑ j, lam j * cR j ≤ ∑ j, lam j * (((L.blk j).s.R : ℝ) - (sr2LSlack : ℝ)) :=
      Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (by
        simp only [hcR]
        have h' := (Rat.cast_le (K := ℝ)).2 (sr2lnktr_C hk hL nc j).2.2.1
        push_cast at h'; exact h') (hlam j)
    refine this.trans (le_of_eq ?_)
    simp only [Sr2LaySpec.mix, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum, one_mul]
    push_cast; simp only [hlamd, sr2lnksXs, hxs]
  have hcm0 : 0 ≤ ∑ j, lam j * cR j := Finset.sum_nonneg fun j _ => mul_nonneg (hlam j) (hc0 j)
  have hCc : 0 ≤ sr2lnktrCc L nc := by
    unfold sr2lnktrCc sr2lnktrSc; positivity
  have hnR : 2 * (3 + sr2lnktrCc L nc) / (sr2LSlack : ℝ) ≤ n :=
    (Nat.le_ceil _).trans (by exact_mod_cast hnM)
  have hlast : (sr2lnkBp L nc : ℝ) * (1 + L.nb / (sr2lnkK L : ℝ)) * ∑ j, cR j ≤
      sr2lnktrCc L nc := by
    unfold sr2lnktrCc
    rw [hSc]
    have hK1 : (1 : ℝ) ≤ sr2lnkK L := by exact_mod_cast sr2lnkK_pos L
    have : (L.nb : ℝ) / (sr2lnkK L : ℝ) ≤ L.nb := div_le_self (Nat.cast_nonneg _) hK1
    have hS0 : 0 ≤ sr2lnktrSc L := by unfold sr2lnktrSc; positivity
    have hb0 : (0 : ℝ) ≤ sr2lnkBp L nc := Nat.cast_nonneg _
    apply mul_le_mul_of_nonneg_right _ hS0
    apply mul_le_mul_of_nonneg_left _ hb0
    linarith
  have hE' : (σs.sum : ℝ) ≤ Lr * ∑ j, lam j * cR j + Lr / (sr2lnkK L : ℝ) * sr2lnktrSc L +
      sr2lnktrCc L nc := by
    have h4' : (sr2lnkBp L nc : ℝ) * ((t : ℝ) * ∑ j, (ks j : ℝ) * cR j) ≤
        Lr * ∑ j, lam j * cR j + Lr / (sr2lnkK L : ℝ) * ∑ j, cR j +
          (sr2lnkBp L nc : ℝ) * (1 + L.nb / (sr2lnkK L : ℝ)) * ∑ j, cR j := h4
    rw [← hSc]; linarith [hE, h4']
  have hfin := sr2lnktr_arith hE' hKc hcm0 hcm hLr0 hLrle (by exact_mod_cast hR3)
    (by sr2_slack) hCc hnR
  have : ((σs.sum : ℚ) : ℝ) ≤ (((n : ℚ) * (S.st xs).R : ℚ) : ℝ) := by
    rw [Rat.cast_mul, Rat.cast_natCast, Rat.cast_natCast]; exact hfin
  have h2 : (σs.sum : ℚ) ≤ (n : ℚ) * (S.st xs).R := by exact_mod_cast this
  linarith

/-- The crossing total of a tuple on the instance geometry, in the form of `sr2lnktr_child_R`. -/
theorem sr2lnktr_sig_sum_inst (L : Sr2LaySpec) (n nc : ℕ) (hcap : Sr2lnksCaps L n nc) (η : ℚ)
    (N : ℕ) (es : List ℕ)
    (om : (g : ℕ) → ℕ → Equiv.Perm (Fin (sr2lnksOT L nc g + sr2lnksOS L nc g)))
    (fp : (s g c : ℕ) → ℕ → Equiv.Perm (Fin ((sr2lnksGeo L n nc hcap η N es om).fT g +
      (sr2lnksGeo L n nc hcap η N es om).fS g)))
    (Y : Sr2lnktFS (sr2lnksGeo L n nc hcap η N es om))
    (hY : Sr2lnktFSOK (sr2lnksGeo L n nc hcap η N es om) (sr2lnksT L nc η N es) fp Y)
    {numR numI numJ w nPv : ℕ} (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nPv)
    (F : Sr2lcFrame numR numJ nPv) (rd : Sr2lcRd numI w) {pIn pOut nP : ℕ}
    (ξ : ℕ → ZMod (2 ^ w)) {c : Sr2Tup numR numJ w nP}
    (hc : c ∈ sr2ltmTups inst π F rd ξ (sr2lnktLab (sr2lnksGeo L n nc hcap η N es om)
      (sr2lnksT L nc η N es) fp Y inst π F pIn pOut nP) nP) :
    c.sig.sum ≤ sr2lnksT L nc η N es *
      ∑ j : Fin L.nb, sr2lnksKs L nc η N es j * (sr2lnksFT L nc j + sr2lnksOS L nc j) := by
  have h := sr2lnktr_sig_sum _ _ fp Y inst π F rd hY ξ hc
  refine h.trans (le_of_eq ?_)
  rw [sr2lnks_G, sr2lnks_geo_ks, ← sr2lnks_sum_range (sr2lnksKs L nc η N es)
    (fun g => sr2lnksFT L nc g + sr2lnksOS L nc g), Finset.mul_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  show sr2lnksT L nc η N es * sr2lnklmKs (sr2lnksKs L nc η N es) g *
      (sr2lnksFT L nc g + sr2lnksOS L nc g) = sr2lnksT L nc η N es *
      (sr2lnklmKs (sr2lnksKs L nc η N es) g * (sr2lnksFT L nc g + sr2lnksOS L nc g))
  ring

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
# W16(d) nested kind: the tuple count of the instance labelling (`ModSr2LayNestedKindTupInst`)

Nested item 3 (tuples), part 8. Prefix `sr2lnkti`.

* `sr2lnkti_edges_card`: `|edges| ≤ Σ_{x ∈ edges} |L x|` (every edge has a nonempty list).
* `sr2lnkti_edges_pow`: on the nested frame, `|edges| ≤ Ck N^{F − d + kη η}` (keycls `nTag`,
  `numR ≤ N^{R+η}`, `capB ≤ N^{B+η}`, and `k + σ/4 ≤ A − d` from the state invariant).
* `sr2lnkti_tupCnt_of`: `Sr2lnkwTupCnt` for any labelling map with `nT ≤ |edges|` (for
  `sr2lnkiLab`: `sr2lnkt_trips_len_le`).
-/

namespace APSPResearch.Modular.SharedRows

open Finset

/-- **At most one edge per list entry.** -/
theorem sr2lnkti_edges_card {numR numI numJ w nPv : ℕ} (inst : SrListInst numR numI numJ w)
    (π : Fin numJ → Fin nPv) (F : Sr2lcFrame numR numJ nPv) :
    (sr2lcEdges inst π F).card ≤ ∑ x ∈ sr2lcEdges inst π F, (inst.L x.1 x.2.1).card := by
  rw [card_eq_sum_ones]
  refine sum_le_sum fun x hx => ?_
  simp only [sr2lcEdges, mem_filter, mem_univ, true_and] at hx
  exact Finset.card_pos.2 hx.1

/-! ## Generic tuple fields of the nested labelling -/

section Gen

variable {ent : List IncFactor × ℕ} (Γ : Sr2lnklGeo ent) (t : ℕ)
  (fp : (s g c : ℕ) → ℕ → Equiv.Perm (Fin (Γ.fT g + Γ.fS g))) (Y : Sr2lnktFS Γ)
  {numR numI numJ w nPv : ℕ} (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nPv)
  (F : Sr2lcFrame numR numJ nPv) (rd : Sr2lcRd numI w)

theorem sr2lnkti_pop_lt {np nP : ℕ} (hnp : 0 < np) (ξ : ℕ → ZMod (2 ^ w))
    {c : Sr2Tup numR numJ w nP}
    (hc : c ∈ sr2ltmTups inst π F rd ξ (sr2lnktLab Γ t fp Y inst π F 0 (np - 1) nP) nP) :
    c.pop < np := by
  obtain ⟨τ, -, rfl⟩ := sr2ltm_mem inst π F rd ξ _ hc
  show (if (sr2lnktTr Γ t fp Y inst π F τ).1 then np - 1 else 0) < np
  split_ifs <;> omega

theorem sr2lnkti_sig_len {pIn pOut nP : ℕ} (ξ : ℕ → ZMod (2 ^ w))
    {c : Sr2Tup numR numJ w nP}
    (hc : c ∈ sr2ltmTups inst π F rd ξ (sr2lnktLab Γ t fp Y inst π F pIn pOut nP) nP) :
    c.sig.length = sr2lnklG ent := by
  obtain ⟨τ, -, rfl⟩ := sr2ltm_mem inst π F rd ξ _ hc
  show (sr2lnktSig Γ t fp Y _ _ _).length = _
  simp [sr2lnktSig]

end Gen

theorem sr2lnkti_np_pos {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .nested)
    (hL : Sr2LaySpecOK S L) : 0 < L.np := by
  obtain ⟨pc, row, grouped, hr⟩ := sr2ln_blk_nested hk hL ⟨0, hL.nb_pos⟩
  rw [← hL.np ⟨0, hL.nb_pos⟩, sr2ln_pops_length hr (hL.blk _)]
  split_ifs <;> norm_num

section Inst

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .nested) (hL : Sr2LaySpecOK S L)
  (nc : ℕ)

/-- **Edge count on the nested frame**: `|edges| ≤ Ck N^{F − d + kη η}`. -/
theorem sr2lnkti_edges_pow (hset : Sr2StepSetup S L) (hnc : 0 < nc) (om : Sr2lnkxOm L nc)
    {η : ℚ} (hη : 0 ≤ η) {N : ℕ} (hN : 2 ^ (sr2lnkK L * sr2lnkBp L nc) ≤ N) {es : List ℕ}
    (hdom : S.dom (es.map (srExchRate N))) {numR numI numJ w nP : ℕ}
    (inst : SrListInst numR numI numJ w) (hsz : Sr2SizeEta N (S.st (es.map (srExchRate N))) η inst)
    (π : Fin numJ → Fin nP)
    (φ : Fin (sr2lnkdNd L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) om η N es) →
      Fin (sr2lnkdRadOf L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) om η N es)) :
    (((sr2lcEdges inst (fun j => Fin.castLE (le_max_left _ _) (π j))
        (sr2lnkdFrame L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) om η N es (numR := numR) π
          φ)).card : ℕ) : ℝ) ≤
      sr2lcPow (sr2lnkwCk L nc η) 0 N (sr2fsF (S.st (es.map (srExchRate N))) -
        S.d (es.map (srExchRate N)) + sr2lnkwKeta L * η) := by
  set xs := es.map (srExchRate N)
  have hN1 : 1 ≤ N := le_trans Nat.one_le_two_pow hN
  have hNR : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hN0 : (0 : ℝ) < N := by linarith
  obtain ⟨parent, tt, htt, hinv⟩ := hset _ hdom
  have hσ : (0 : ℚ) < sr2LSlack := sr2LSlack_pos
  have hdk := hinv.dk
  have hkp := hinv.k_pos
  have hw13 := hinv.w_lt
  have hA34 := hinv.A_gt
  have hB34 := hinv.B_gt
  have hRG := hinv.RG
  have hG0 := hinv.G_nonneg
  have hGw := hinv.G_lt
  have hX0 := hinv.X_nonneg
  set Fr := sr2lnkdFrame L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) om η N es (numR := numR) π φ
  set π' : Fin numJ → Fin (sr2lnkdNPv L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) om η N es nP) :=
    fun j => Fin.castLE (le_max_left _ _) (π j)
  set KC := (sr2lnkdSplitOf L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) η N es om).nTag
    (sr2lnksT L nc η N es)
  have hkey := sr2lnkw_keycls L (sr2lnkp_caps hk hL nc) η N es om (numR := numR) π φ
  have h1 := (sr2lnkti_edges_card inst π' Fr).trans (sr2lnkw_edges_le inst π' Fr KC hkey)
  have h1r : (((sr2lcEdges inst π' Fr).card : ℕ) : ℝ) ≤ (KC : ℝ) * ((numR : ℝ) * inst.capB) := by
    exact_mod_cast h1
  have h2 := sr2lnkw_nTag_bound hk hL (sr2lnkp_caps hk hL nc) hnc hη hN om hdom
  rw [sr2lcPow, pow_zero, mul_one] at h2
  have hwp := hinv.w_le
  have hR0 : (0 : ℚ) ≤ (S.st xs).R + η := by linarith
  have hB0 : (0 : ℚ) ≤ (S.st xs).B + η := by linarith
  have hRr : (numR : ℝ) ≤ (N : ℝ) ^ ((((S.st xs).R + η : ℚ)) : ℝ) :=
    (Nat.cast_le.2 hsz.1).trans (srExpSizeExact_le_rpow hN1 hR0)
  have hBr : (inst.capB : ℝ) ≤ (N : ℝ) ^ ((((S.st xs).B + η : ℚ)) : ℝ) :=
    (Nat.cast_le.2 hsz.2.2.2.2).trans (srExpSizeExact_le_rpow hN1 hB0)
  have hCk := sr2lnkwCk_nonneg L nc η
  have hKk0 : (0 : ℚ) ≤ sr2lnkwKk L := Nat.cast_nonneg _
  have hKq0 : (0 : ℚ) ≤ sr2lnkzKq L := Nat.cast_nonneg _
  have hKg0 : (0 : ℚ) ≤ sr2lnkwKg (sr2lnkwPr L) := Nat.cast_nonneg _
  have hKr0 : (0 : ℚ) ≤ sr2lnkwKr L := Nat.cast_nonneg _
  have hkη : (sr2lnkwKeta L : ℚ) = sr2lnkzKq L + sr2lnkwKk L + sr2lnkwKg (sr2lnkwPr L) + 9 +
      sr2lnkwKr L := by
    unfold sr2lnkwKeta; push_cast; ring
  have hFd : sr2fsF (S.st xs) = (S.st xs).R + (S.st xs).A + (S.st xs).B := rfl
  have hexp : L.k xs + sr2LSlack / 4 + sr2lnkwKk L * η + ((S.st xs).R + η) + ((S.st xs).B + η) ≤
      sr2fsF (S.st xs) - S.d xs + sr2lnkwKeta L * η := by
    rw [hFd, hkη]
    have : 0 ≤ sr2lnkzKq L * η := mul_nonneg hKq0 hη
    have : 0 ≤ sr2lnkwKg (sr2lnkwPr L) * η := mul_nonneg hKg0 hη
    have : 0 ≤ sr2lnkwKr L * η := mul_nonneg hKr0 hη
    nlinarith
  unfold sr2lcPow
  rw [pow_zero, mul_one]
  have hKC0 : (0 : ℝ) ≤ KC := Nat.cast_nonneg _
  calc (((sr2lcEdges inst π' Fr).card : ℕ) : ℝ) ≤ (KC : ℝ) * ((numR : ℝ) * inst.capB) := h1r
    _ ≤ (sr2lnkwCk L nc η * (N : ℝ) ^ (((L.k xs + sr2LSlack / 4 + sr2lnkwKk L * η : ℚ)) : ℝ)) *
        ((N : ℝ) ^ ((((S.st xs).R + η : ℚ)) : ℝ) * (N : ℝ) ^ ((((S.st xs).B + η : ℚ)) : ℝ)) := by
        gcongr
    _ = sr2lnkwCk L nc η * (N : ℝ) ^ (((L.k xs + sr2LSlack / 4 + sr2lnkwKk L * η +
        ((S.st xs).R + η) + ((S.st xs).B + η) : ℚ)) : ℝ) := by
        rw [mul_assoc, ← Real.rpow_add hN0, ← Real.rpow_add hN0]; push_cast; ring_nf
    _ ≤ _ := by
        have hexp' : (((L.k xs + sr2LSlack / 4 + sr2lnkwKk L * η + ((S.st xs).R + η) +
            ((S.st xs).B + η) : ℚ)) : ℝ) ≤ (((sr2fsF (S.st xs) - S.d xs + sr2lnkwKeta L * η : ℚ)) : ℝ) := by
          exact_mod_cast hexp
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hNR hexp') hCk

/-- **The tuple count** (`Sr2lnkwTupCnt`) for any labelling map with at most one tuple per
edge of the family frame (for `sr2lnkiLab`: `sr2lnkt_trips_len_le`). -/
theorem sr2lnkti_tupCnt_of (hset : Sr2StepSetup S L) (hnc : 0 < nc) (om : Sr2lnkxOm L nc)
    (lab : Sr2lnkxLabMap L nc (sr2lnkp_caps hk hL nc) om) (est : Sr2lnkxEstMap)
    (hlab : ∀ (η : ℚ) (N : ℕ) (es : List ℕ) {numR numI numJ w nP : ℕ}
      (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nP) (rd : Sr2lcRd numI w) φ,
      (lab η N es inst π rd φ).nT ≤
        (sr2lcEdges inst (fun j => Fin.castLE (le_max_left _ _) (π j))
          (sr2lnkdFrame L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) om η N es (numR := numR) π
            φ)).card) :
    Sr2lnkwTupCnt hk hL nc om lab est := by
  intro η hη
  refine ⟨sr2lnkwCk L nc η, 0, sr2lnkwCk_nonneg L nc η, fun lim N es numR numI numJ w nP inst μ
    csr π POOL SLOTS BASE hN hpre φ => ?_⟩
  have hlen : ((sr2lnkFamOf hk hL nc om lab est (sr2lnkhT S) η N es inst π
      (Sr2lcRd.ofCsr csr)).tups φ sr2lcξ0).length =
      (lab η N es inst π (Sr2lcRd.ofCsr csr) φ).nT := sr2ltm_len _ _ _ _ _ _ _
  rw [hlen]
  refine le_trans ?_ (sr2lnkti_edges_pow hk hL nc hset hnc om hη.le hN hpre.dom inst hpre.size π φ)
  exact_mod_cast hlab η N es inst π (Sr2lcRd.ofCsr csr) φ

/-- **Soundness of the instance labelling** (on the family frame and pool box). -/
theorem sr2lnkti_lab_ok (hnc : 0 < nc) (om : Sr2lnkxOm L nc) {η : ℚ} (hη : 0 ≤ η) {N : ℕ}
    (hN : 2 ^ (sr2lnkK L * sr2lnkBp L nc) ≤ N) {es : List ℕ}
    (hdom : S.dom (es.map (srExchRate N))) {numR numI numJ w nP : ℕ}
    (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nP)
    (hP : nP ≤ srExpSizeExact N ((S.st (es.map (srExchRate N))).B -
      S.w (es.map (srExchRate N)) + η))
    (hdec : ∀ j j' : Fin numJ, π j = π j' → j.val / nP = j'.val / nP → j = j')
    (φ : Fin (sr2lnkdNd L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) om η N es) →
      Fin (sr2lnkdRadOf L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) om η N es)) :
    Sr2ltmLabOK inst (fun j => Fin.castLE (le_max_left _ _) (π j))
      (sr2lnkdFrame L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) om η N es (numR := numR) π φ)
      (sr2lnktLab (sr2lnksGeo L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) η N es om)
        (sr2lnksT L nc η N es)
        ((sr2lnkdSplitOf L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) η N es om).fp
          (sr2lnksT L nc η N es) φ)
        (sr2lnktYOf (sr2lnkdSplitOf L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) η N es om)
          (sr2lnksT L nc η N es)
          ((sr2lnkdSplitOf L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) η N es om).fp
            (sr2lnksT L nc η N es) φ))
        inst (fun j => (Fin.castLE (le_max_left _ _) (π j) :
          Fin (sr2lnkdNPv L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) om η N es nP)))
        (sr2lnkdFrame L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) om η N es (numR := numR) π φ)
        0 (L.np - 1) nP) := by
  have hLr := sr2lnkq_Lr hk hL nc hη hN
  have hlt := sr2lnks_nP_lt hk hL (sr2lnkp_caps hk hL nc) hnc hη hdom hLr om hP
  have hPv : sr2lnkdNPv L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) om η N es nP =
      (sr2lnksGeo L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) η N es om).PA
        (sr2lnksT L nc η N es) := max_eq_right hlt.le
  have hY := sr2lnkt_yOf_ok (t := sr2lnksT L nc η N es)
    (fun g => sr2lnkt_split_hZ hk hL (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) η N es om g)
    ((sr2lnkdSplitOf L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) η N es om).fp
      (sr2lnksT L nc η N es) φ)
  exact sr2lnkt_lab_ok _ _ _ _ inst _ hY hPv
    (fun j j' he hs => hdec j j' (Fin.castLE_injective _ he) hs) 0 (L.np - 1)

end Inst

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
# W16(d) nested kind: crossing-count bounds of the nested tuples (`ModSr2LayNestedKindTupAt`)

Nested item 3 (tuples), part 9. Prefix `sr2lnkta`.

* `sr2lnkta_sig_npos`: every crossing count of a nested tuple is at most the number of
  positions `nktNPos t` (it counts a subset of the donor's targets).
* `sr2lnkta_npos_le`: on the instance geometry, `nktNPos t ≤ t · Cs L nc` once `ks_j ≤ B`.
* `sr2lnkta_sig_le`: so `σ ≤ Kt Cs (log₂ N + 1)` (`Sr2lnkxTupAt.sig_le` with `K0 ≥ Kt Cs`).
* `sr2lnkta_sig_len`: `|sig| = L.nb` on the instance.

Remaining for `sr2lnkr_tup` (ModSr2LayNestedKindRamStubs), in order:
1. Glue file importing RamStubs/LinkInst: `sr2lnkr_tup_done`. Its first conjunct is
   `sr2lnkti_tupCnt_of … (fun … => sr2lnkt_trips_len_le _ _ _ _ _ _ _)`. Its `TupAt` takes
   `N0 = 2^(K·Bp)`, and its `lab_ok`/`pop_lt`/`sig_len`/`sig_le` come from the lemmas above
   (`hpre.pool.2.1` for hdec, `hpre.pool.2.2.2.2.2.1` for `nP ≤ …`). Set `K0 ≥ Kt·Cs`.
2. `child_R`, `child_G`, `sizes`, `cand` (cand = `sr2lvkdt_omega` + `sizes.capA`, `A' ≥ 0`).
   Child of population `p` (`sw = false`): `R' = R − σ/log₂N` and `G' = G + σ/log₂N`. Outside:
   `A' = A + h`, `B' = B − k − S`, `X' = X + h`. Inside: `A' = A`, `B' = B − k`, `X' = X`.
   RISK: `child_R` needs `Σσ ≤ R·log₂N`, but `|P| = t Σ ks (fT+oT)` with
   `Lr = (log₂N+1)(1+η/Δ) > log₂N`.
   `sizes`: `cI = numI` (= `hpre.size.2.1`, since `A'−X' = A−X`), `cJ = SL·AO·2^{|NS|}`,
   `capA = capA_rd·nLab`.

Pitfalls:
* Use `(numR := numR)` on `lab.nT`.
* Unfold lab fields with `have : lab.f x = … := rfl` plus `rw`. A `show` with holes can time
  out in whnf.
* bq is slow (long queue); pqc of a dependent needs the imported olean rebuilt first.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

section Gen

variable {ent : List IncFactor × ℕ} (Γ : Sr2lnklGeo ent) (t : ℕ)
  (fp : (s g c : ℕ) → ℕ → Equiv.Perm (Fin (Γ.fT g + Γ.fS g))) (Y : Sr2lnktFS Γ)
  {numR numI numJ w nPv : ℕ} (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nPv)
  (F : Sr2lcFrame numR numJ nPv) (rd : Sr2lcRd numI w)

theorem sr2lnkta_sig_npos {pIn pOut nP : ℕ} (ξ : ℕ → ZMod (2 ^ w))
    {c : Sr2Tup numR numJ w nP}
    (hc : c ∈ sr2ltmTups inst π F rd ξ (sr2lnktLab Γ t fp Y inst π F pIn pOut nP) nP)
    {σ : ℕ} (hσ : σ ∈ c.sig) : σ ≤ Γ.nktNPos t := by
  obtain ⟨τ, -, rfl⟩ := sr2ltm_mem inst π F rd ξ _ hc
  change σ ∈ sr2lnktSig Γ t fp Y _ _ _ at hσ
  simp only [sr2lnktSig, List.mem_map, List.mem_range] at hσ
  obtain ⟨j, -, rfl⟩ := hσ
  refine (card_filter_le _ _).trans ((card_le_card sdiff_subset).trans ?_)
  unfold Sr2lnklGeo.nktTgt
  exact (card_filter_le _ _).trans (card_range _).le

end Gen

/-- The position constant of the instance geometry. -/
noncomputable def sr2lnktaCs (L : Sr2LaySpec) (nc : ℕ) : ℕ :=
  L.nb * (L.nb * sr2lnkB L) * 3 * (∑ g ∈ range L.nb, (sr2lnksFT L nc g + sr2lnksFS L nc g +
    (sr2lnksOT L nc g + sr2lnksOS L nc g) + sr2lnksUS L nc g) + 1)

theorem sr2lnkta_npos_le (L : Sr2LaySpec) (n nc : ℕ) (hcap : Sr2lnksCaps L n nc) (η : ℚ) (N : ℕ)
    (es : List ℕ) (om : (g : ℕ) → ℕ → Equiv.Perm (Fin (sr2lnksOT L nc g + sr2lnksOS L nc g)))
    (hks : ∀ j, sr2lnksKs L nc η N es j ≤ sr2lnkB L) (t : ℕ) :
    (sr2lnksGeo L n nc hcap η N es om).nktNPos t ≤ t * sr2lnktaCs L nc := by
  have hKc := sr2lnkw_Kc_le L n nc hcap η N es om hks
  have hG := sr2lnks_G L n nc η N es
  unfold Sr2lnklGeo.nktNPos Sr2lnklGeo.nktW
  rw [hG]
  unfold sr2lnktaCs
  show t * L.nb * (sr2lnksGeo L n nc hcap η N es om).Kc * 3 * (∑ g ∈ range L.nb, (sr2lnksFT L nc g +
    sr2lnksFS L nc g + (sr2lnksOT L nc g + sr2lnksOS L nc g) + sr2lnksUS L nc g) + 1) ≤ _
  generalize (∑ g ∈ range L.nb, (sr2lnksFT L nc g + sr2lnksFS L nc g +
    (sr2lnksOT L nc g + sr2lnksOS L nc g) + sr2lnksUS L nc g) + 1) = W
  calc t * L.nb * (sr2lnksGeo L n nc hcap η N es om).Kc * 3 * W
      ≤ t * L.nb * (L.nb * sr2lnkB L) * 3 * W := by gcongr
    _ = t * (L.nb * (L.nb * sr2lnkB L) * 3 * W) := by ring

/-- **Crossing counts are logarithmic** on the instance geometry. -/
theorem sr2lnkta_sig_le {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .nested)
    (hL : Sr2LaySpecOK S L) {n nc : ℕ} (hcap : Sr2lnksCaps L n nc) (hnc : 0 < nc) {η : ℚ}
    (hη : 0 ≤ η) {N : ℕ} (hN : 2 ^ (sr2lnkK L * sr2lnkBp L nc) ≤ N) {es : List ℕ}
    (hdom : S.dom (es.map (srExchRate N)))
    (om : (g : ℕ) → ℕ → Equiv.Perm (Fin (sr2lnksOT L nc g + sr2lnksOS L nc g)))
    (fp : (s g c : ℕ) → ℕ → Equiv.Perm (Fin ((sr2lnksGeo L n nc hcap η N es om).fT g +
      (sr2lnksGeo L n nc hcap η N es om).fS g)))
    (Y : Sr2lnktFS (sr2lnksGeo L n nc hcap η N es om))
    {numR numI numJ w nPv : ℕ} (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nPv)
    (F : Sr2lcFrame numR numJ nPv) (rd : Sr2lcRd numI w) {pIn pOut nP : ℕ}
    (ξ : ℕ → ZMod (2 ^ w)) {c : Sr2Tup numR numJ w nP}
    (hc : c ∈ sr2ltmTups inst π F rd ξ (sr2lnktLab (sr2lnksGeo L n nc hcap η N es om)
      (sr2lnksT L nc η N es) fp Y inst π F pIn pOut nP) nP)
    {σ : ℕ} (hσ : σ ∈ c.sig) :
    σ ≤ sr2lnkvKt L η * sr2lnktaCs L nc * (Nat.log2 N + 1) := by
  have hLr := sr2lnkq_Lr hk hL nc hη hN
  have hks := (sr2lnks_group hL hnc hdom hLr).2.1
  have h1 := sr2lnkta_sig_npos _ _ fp Y inst π F rd ξ hc hσ
  have h2 := sr2lnkta_npos_le L n nc hcap η N es om hks (sr2lnksT L nc η N es)
  have h3 := sr2lnkv_tlog hk hL nc hnc hη hdom
  have hM := sr2lnkM_pos L
  have h4 : sr2lnksT L nc η N es ≤ sr2lnkM L * sr2lnksT L nc η N es := Nat.le_mul_of_pos_left _ hM
  calc σ ≤ sr2lnksT L nc η N es * sr2lnktaCs L nc := h1.trans h2
    _ ≤ sr2lnkvKt L η * (Nat.log2 N + 1) * sr2lnktaCs L nc :=
        Nat.mul_le_mul_right _ (h4.trans h3)
    _ = _ := by ring

/-- `|sig| = L.nb` on the instance geometry. -/
theorem sr2lnkta_sig_len (L : Sr2LaySpec) (n nc : ℕ) (hcap : Sr2lnksCaps L n nc) (η : ℚ) (N : ℕ)
    (es : List ℕ) (om : (g : ℕ) → ℕ → Equiv.Perm (Fin (sr2lnksOT L nc g + sr2lnksOS L nc g)))
    (fp : (s g c : ℕ) → ℕ → Equiv.Perm (Fin ((sr2lnksGeo L n nc hcap η N es om).fT g +
      (sr2lnksGeo L n nc hcap η N es om).fS g)))
    (Y : Sr2lnktFS (sr2lnksGeo L n nc hcap η N es om))
    {numR numI numJ w nPv : ℕ} (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nPv)
    (F : Sr2lcFrame numR numJ nPv) (rd : Sr2lcRd numI w) {pIn pOut nP : ℕ}
    (ξ : ℕ → ZMod (2 ^ w)) {c : Sr2Tup numR numJ w nP}
    (hc : c ∈ sr2ltmTups inst π F rd ξ (sr2lnktLab (sr2lnksGeo L n nc hcap η N es om)
      (sr2lnksT L nc η N es) fp Y inst π F pIn pOut nP) nP) :
    c.sig.length = L.nb :=
  (sr2lnkti_sig_len _ _ fp Y inst π F rd ξ hc).trans (sr2lnks_G L n nc η N es)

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
# W16(d) nested kind: child sizes of the nested tuples (`ModSr2LayNestedKindTupSz`)

Nested item 3 (tuples), sizes. Prefix `sr2lnkts`.

* `sr2lnkts_pop`: the population `pIn = 0` / `pOut = np − 1` of a nested block has
  `(y, t, r, D) = (k, 0, 0, 0)` (inside) / `(k, 0, h, S)` (outside). For an individual block
  (one population) `h = S = 0`, so both read the same population.
* `sr2lnkts_child`: the child rates of a tuple.
* `sr2lnkts_absorb`, `sr2lnkts_big`: a natural number `X ≤ C N^x` is at most
  `srExpSizeExact N (x + η)` once `N^η ≥ C 2^{x+η+1}`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

/-- The individual rate `h` of a nested block (`0` otherwise). -/
def sr2lnktsH (b : Sr2Block) : ℚ :=
  match b.lrec with
  | .nested _ row _ => row.h
  | _ => 0

/-- The cut `S` of a nested block (`0` otherwise). -/
def sr2lnktsS (b : Sr2Block) : ℚ :=
  match b.lrec with
  | .nested _ row _ => row.S
  | _ => 0

/-- **The two populations of a nested block.** -/
theorem sr2lnkts_pop {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .nested)
    (hL : Sr2LaySpecOK S L) (j : Fin L.nb) (o : Bool) :
    (L.pop j (if o then L.np - 1 else 0)).y = sr2stBlockK (L.blk j) ∧
      (L.pop j (if o then L.np - 1 else 0)).t = 0 ∧
      (L.pop j (if o then L.np - 1 else 0)).r = (if o then sr2lnktsH (L.blk j) else 0) ∧
      (L.pop j (if o then L.np - 1 else 0)).D = (if o then sr2lnktsS (L.blk j) else 0) := by
  obtain ⟨pc, row, grouped, hr⟩ := sr2ln_blk_nested hk hL j
  have hb := hL.blk j
  have hlen := sr2ln_pops_length hr hb
  have hnp := hL.np j
  have hfam := (sr2ln_blk_ok hr hb).2.2.2.family
  have hK : sr2stBlockK (L.blk j) = row.k := sr2ln_blockK hr
  have hH : sr2lnktsH (L.blk j) = row.h := by unfold sr2lnktsH; rw [hr]
  have hS : sr2lnktsS (L.blk j) = row.S := by unfold sr2lnktsS; rw [hr]
  rw [hK, hH, hS]
  unfold Sr2LaySpec.pop
  rw [sr2ln_pops_nested hr] at hlen hnp ⊢
  cases grouped with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hfam hlen
    have h1 : L.np = 1 := by rw [← hnp, hlen]
    have hp : (if o then L.np - 1 else 0) = 0 := by split_ifs <;> omega
    rw [hp]
    simp only [sr2lnPops]
    cases o <;> simp [sr2lnOutPop, hfam.1, hfam.2]
  | true =>
    obtain ⟨br, hbr, -⟩ := (sr2ln_blk_ok hr hb).2.2.2.inside rfl
    simp only [↓reduceIte] at hlen
    have h2 : L.np = 2 := by rw [← hnp, hlen]
    rw [h2]
    cases o <;> simp [sr2lnPops, hbr, sr2lnInPop, sr2lnOutPop]

/-- **The child rates of a tuple** with crossing counts `σs` and flag `o` (`true` = outside). -/
theorem sr2lnkts_child {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .nested)
    (hL : Sr2LaySpecOK S L) (N : ℕ) (es σs : List ℕ) (o : Bool) :
    let xs := es.map (srExchRate N)
    let cs := sr2stChild S L N es σs (if o then L.np - 1 else 0) false
    cs.A = (S.st xs).A + (if o then L.mix xs (fun j => sr2lnktsH (L.blk j)) else 0) ∧
      cs.X = (S.st xs).X + (if o then L.mix xs (fun j => sr2lnktsH (L.blk j)) else 0) ∧
      cs.B = (S.st xs).B - L.mix xs (fun j => sr2stBlockK (L.blk j)) -
        (if o then L.mix xs (fun j => sr2lnktsS (L.blk j)) else 0) ∧
      cs.G = (S.st xs).G + srExchRate N σs.sum ∧
      cs.R = (S.st xs).R - srExchRate N σs.sum := by
  intro xs cs
  have hy : ∀ j, (L.pop j (if o then L.np - 1 else 0)).y = sr2stBlockK (L.blk j) :=
    fun j => (sr2lnkts_pop hk hL j o).1
  have ht : ∀ j, (L.pop j (if o then L.np - 1 else 0)).t = 0 :=
    fun j => (sr2lnkts_pop hk hL j o).2.1
  have hr : ∀ j, (L.pop j (if o then L.np - 1 else 0)).r =
      (if o then sr2lnktsH (L.blk j) else 0) := fun j => (sr2lnkts_pop hk hL j o).2.2.1
  have hD : ∀ j, (L.pop j (if o then L.np - 1 else 0)).D =
      (if o then sr2lnktsS (L.blk j) else 0) := fun j => (sr2lnkts_pop hk hL j o).2.2.2
  have mr : L.mix xs (fun j => (L.pop j (if o then L.np - 1 else 0)).r) =
      (if o then L.mix xs (fun j => sr2lnktsH (L.blk j)) else 0) := by
    simp only [hr]; cases o <;> simp [Sr2LaySpec.mix]
  have mD : L.mix xs (fun j => (L.pop j (if o then L.np - 1 else 0)).D) =
      (if o then L.mix xs (fun j => sr2lnktsS (L.blk j)) else 0) := by
    simp only [hD]; cases o <;> simp [Sr2LaySpec.mix]
  have my : L.mix xs (fun j => (L.pop j (if o then L.np - 1 else 0)).y) =
      L.mix xs (fun j => sr2stBlockK (L.blk j)) := by simp only [hy]
  have mt : L.mix xs (fun j => (L.pop j (if o then L.np - 1 else 0)).t) = 0 := by
    simp [ht, Sr2LaySpec.mix]
  simp only [cs, sr2stChild, Sr2Lists.child, Bool.false_eq_true, ↓reduceIte]
  rw [mr, mD, my, mt]
  refine ⟨rfl, rfl, rfl, rfl, by ring⟩

/-- **Absorbing a constant**: `X ≤ C N^x` and `C 2^{x+η+1} ≤ N^η` give
`X ≤ srExpSizeExact N (x + η)`. -/
theorem sr2lnkts_absorb {N X : ℕ} (hN : 1 ≤ N) {C : ℝ} {x η : ℚ} (hx : 0 ≤ x) (hη : 0 ≤ η)
    (hX : (X : ℝ) ≤ C * (N : ℝ) ^ ((x : ℚ) : ℝ))
    (hC : C * (2 : ℝ) ^ (((x + η : ℚ) : ℝ) + 1) ≤ (N : ℝ) ^ ((η : ℚ) : ℝ)) :
    X ≤ srExpSizeExact N (x + η) := by
  have hge := srExpSizeExact_ge_rpow hN (r := x + η) (by linarith)
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have h2 : (0 : ℝ) < (2 : ℝ) ^ (((x + η : ℚ) : ℝ) + 1) := by positivity
  have hxη : (N : ℝ) ^ (((x + η : ℚ)) : ℝ) = (N : ℝ) ^ ((x : ℚ) : ℝ) * (N : ℝ) ^ ((η : ℚ) : ℝ) := by
    rw [← Real.rpow_add hN0]; push_cast; rfl
  have hNx : (0 : ℝ) ≤ (N : ℝ) ^ ((x : ℚ) : ℝ) := by positivity
  have : (X : ℝ) ≤ (srExpSizeExact N (x + η) : ℝ) := by
    refine hX.trans (le_trans ?_ hge)
    rw [hxη, one_div, inv_mul_eq_div, le_div_iff₀ h2]
    calc C * (N : ℝ) ^ ((x : ℚ) : ℝ) * (2 : ℝ) ^ (((x + η : ℚ) : ℝ) + 1)
        = (N : ℝ) ^ ((x : ℚ) : ℝ) * (C * (2 : ℝ) ^ (((x + η : ℚ) : ℝ) + 1)) := by ring
      _ ≤ (N : ℝ) ^ ((x : ℚ) : ℝ) * (N : ℝ) ^ ((η : ℚ) : ℝ) :=
          mul_le_mul_of_nonneg_left hC hNx
  exact_mod_cast this

/-- `N^η` is eventually above any constant. -/
theorem sr2lnkts_big {η : ℚ} (hη : 0 < η) (M : ℝ) :
    ∃ N0 : ℕ, 1 ≤ N0 ∧ ∀ N : ℕ, N0 ≤ N → M ≤ (N : ℝ) ^ ((η : ℚ) : ℝ) := by
  have hη' : (0 : ℝ) < ((η : ℚ) : ℝ) := by exact_mod_cast hη
  refine ⟨⌈(max M 1) ^ (1 / ((η : ℚ) : ℝ))⌉₊ + 1, by omega, fun N hN => ?_⟩
  have hM1 : (1 : ℝ) ≤ max M 1 := le_max_right _ _
  have h1 : (max M 1) ^ (1 / ((η : ℚ) : ℝ)) ≤ (N : ℝ) := by
    have := Nat.le_ceil ((max M 1) ^ (1 / ((η : ℚ) : ℝ)))
    have : ((⌈(max M 1) ^ (1 / ((η : ℚ) : ℝ))⌉₊ + 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast hN
    push_cast at this; linarith
  have h2 : ((max M 1) ^ (1 / ((η : ℚ) : ℝ))) ^ ((η : ℚ) : ℝ) ≤ (N : ℝ) ^ ((η : ℚ) : ℝ) :=
    Real.rpow_le_rpow (by positivity) h1 hη'.le
  rw [← Real.rpow_mul (by positivity), one_div, inv_mul_cancel₀ hη'.ne', Real.rpow_one] at h2
  exact (le_max_left _ _).trans h2

/-! ## The individual count -/

/-- Per type: `0 ≤ h ≤ k`, and the individual bits `hi + yi` are `b′ h`. -/
theorem sr2lnkts_h_cnt {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .nested)
    (hL : Sr2LaySpecOK S L) (nc : ℕ) (j : Fin L.nb) :
    0 ≤ sr2lnktsH (L.blk j) ∧ sr2lnktsH (L.blk j) ≤ sr2stBlockK (L.blk j) ∧
      (((sr2lnksPos L nc j).h - (sr2lnksPos L nc j).yi + (sr2lnksPos L nc j).yi : ℕ) : ℚ) =
        sr2lnkBp L nc * sr2lnktsH (L.blk j) := by
  obtain ⟨pc, row, grouped, hr⟩ := sr2ln_blk_nested hk hL j
  have hb := hL.blk j
  obtain ⟨_, _, _, H⟩ := sr2ln_blk_ok hr hb
  obtain ⟨_, _, _, _, hyi, _, hh, hhk, _, _, _, _, _, _⟩ := sr2lnk_rates_ok hr hb
  have hH : sr2lnktsH (L.blk j) = row.h := by unfold sr2lnktsH; rw [hr]
  have hK : sr2stBlockK (L.blk j) = row.k := sr2ln_blockK hr
  have hP : sr2lnksPos L nc j = sr2lnkPosOf L nc j := by simp [sr2lnksPos, j.isLt]
  have hPr : sr2lnkPosOf L nc j = sr2lnkPosRow L nc (L.blk j).s (L.blk j).w row := by
    simp only [sr2lnkPosOf, hr]
  have hyh : row.chunks.2.2.1 ≤ row.h := by
    rcases H.innerChunk with ⟨-, h1⟩ | ⟨-, -, -, h1⟩ <;> linarith
  have hy' : sr2lnkP L nc row.chunks.2.2.1 ≤ sr2lnkP L nc row.h := sr2lnkP_mono L nc hyh
  have memh : row.h ∈ sr2lnkRatesOf (L.blk j) := by
    simp [sr2lnkRatesOf, hr]
  have ch := sr2lnkP_cast L nc j memh hh
  rw [hH, hK]
  refine ⟨hh, hhk, ?_⟩
  rw [hP, hPr]
  simp only [sr2lnkPosRow]
  rw [Nat.sub_add_cancel hy', ch]

/-- `nInd = 2^{t Σ_j ks_j (hi + yi)_j}`. -/
theorem sr2lnkts_nInd_eq (L : Sr2LaySpec) (n nc : ℕ) (hcap : Sr2lnksCaps L n nc) (η : ℚ) (N : ℕ)
    (es : List ℕ) (om : (g : ℕ) → ℕ → Equiv.Perm (Fin (sr2lnksOT L nc g + sr2lnksOS L nc g)))
    (t : ℕ) : sr2lnktNI (sr2lnkdSplitOf L n nc hcap η N es om) t =
      2 ^ (t * ∑ j : Fin L.nb, sr2lnksKs L nc η N es j *
        ((sr2lnksPos L nc j).h - (sr2lnksPos L nc j).yi + (sr2lnksPos L nc j).yi)) := by
  unfold sr2lnktNI sr2lnktRI
  rw [sr2lnklm_bsR_prod _ _ _ _ _ _ (sr2lnksGeo L n nc hcap η N es om).ks_le, sr2lnks_G,
    sr2lnks_geo_ks, sr2lnks_sum_range]
  congr 2

/-- The constant of the individual count. -/
noncomputable def sr2lnktsHc (L : Sr2LaySpec) : Fin L.nb → ℚ := fun j => sr2lnktsH (L.blk j)

/-- The absorption threshold of `capA`. -/
noncomputable def sr2lnktsMA (L : Sr2LaySpec) (nc : ℕ) (η : ℚ) : ℝ :=
  sr2lnkwCg (sr2lnktsHc L) nc η *
    (2 : ℝ) ^ (5 + sr2lnkwSa (sr2lnktsHc L) + (sr2lnkwKeta L : ℝ) * (η : ℝ) + 1)

theorem sr2lnkts_Sa_h {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .nested)
    (hL : Sr2LaySpecOK S L) : sr2lnkwSa (sr2lnktsHc L) ≤ sr2lnkwKs L := by
  unfold sr2lnkwSa sr2lnkwKs
  refine Finset.sum_le_sum fun j _ => ?_
  obtain ⟨h0, hk', -⟩ := sr2lnkts_h_cnt hk hL 0 j
  simp only [sr2lnktsHc]
  rw [abs_of_nonneg (by exact_mod_cast h0), abs_of_nonneg (by exact_mod_cast h0.trans hk')]
  exact_mod_cast hk'

theorem sr2lnkts_Kg_h {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .nested)
    (hL : Sr2LaySpecOK S L) : sr2lnkwKg (sr2lnktsHc L) ≤ sr2lnkwKk L := by
  unfold sr2lnkwKg sr2lnkwKk
  refine Nat.ceil_le_ceil (div_le_div_of_nonneg_right ?_ ?_)
  · linarith [sr2lnkts_Sa_h hk hL]
  · exact_mod_cast (sr2lnksDel_pos hk hL).le

theorem sr2lnkts_K_h {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .nested)
    (hL : Sr2LaySpecOK S L) : sr2lnkwSa (sr2lnktsHc L) / (sr2lnkK L : ℝ) ≤ (sr2LSlack : ℝ) / 4 := by
  have hKge := sr2lnk_K_ge_all L
  have hσ : (0 : ℝ) < (sr2LSlack : ℝ) := by sr2_slack
  have hK : (0 : ℝ) < (sr2lnkK L : ℝ) := by exact_mod_cast sr2lnkK_pos L
  have h1 := sr2lnkts_Sa_h hk hL
  have h2 : (0 : ℝ) ≤ ∑ j, |sr2lnkCost L j| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have h3 : (0 : ℝ) ≤ ∑ j, |((sr2lnkOuterRate (L.blk j) : ℚ) : ℝ)| :=
    Finset.sum_nonneg fun _ _ => abs_nonneg _
  have h4 : (0 : ℝ) ≤ ∑ j, |(((L.blk j).s.B - (L.blk j).w : ℚ) : ℝ)| :=
    Finset.sum_nonneg fun _ _ => abs_nonneg _
  unfold sr2lnkwKs at h1
  rw [div_le_iff₀ hK]
  rw [div_le_iff₀ hσ] at hKge
  nlinarith

/-- `mix h ≤ Σ|h|` and `0 ≤ mix h`. -/
theorem sr2lnkts_mix_h {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .nested)
    (hL : Sr2LaySpecOK S L) {xs : List ℚ} (hdom : S.dom xs) :
    0 ≤ L.mix xs (sr2lnktsHc L) ∧ ((L.mix xs (sr2lnktsHc L) : ℚ) : ℝ) ≤ sr2lnkwSa (sr2lnktsHc L) := by
  have hl0 := hL.lam_nonneg xs hdom
  have hl1 : ∀ j, L.lam xs j ≤ 1 := fun j => by
    rw [← hL.lam_sum xs hdom]; exact Finset.single_le_sum (fun i _ => hl0 i) (Finset.mem_univ j)
  have hh0 : ∀ j, 0 ≤ sr2lnktsHc L j := fun j => (sr2lnkts_h_cnt hk hL 0 j).1
  refine ⟨Finset.sum_nonneg fun j _ => mul_nonneg (hl0 j) (hh0 j), ?_⟩
  unfold Sr2LaySpec.mix sr2lnkwSa
  push_cast
  refine Finset.sum_le_sum fun j _ => ?_
  rw [abs_of_nonneg (by exact_mod_cast hh0 j)]
  have := hl1 j; have := hl0 j; have := hh0 j
  have h' : L.lam xs j * sr2lnktsHc L j ≤ sr2lnktsHc L j := by nlinarith
  exact_mod_cast h'

/-- **The `capA` core**: a read cap within `N^{A+η}` times the label count (`nInd` outside, `1`
inside) is within the child's `A′ + σ/4 + kη η`. -/
theorem sr2lnkts_capA_core {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .nested)
    (hL : Sr2LaySpecOK S L) (hset : Sr2StepSetup S L) (hF : Sr2StepFBound S) {n nc : ℕ}
    (hcap : Sr2lnksCaps L n nc) (hnc : 0 < nc) {η : ℚ} (hη : 0 < η) {N : ℕ}
    (hN : 2 ^ (sr2lnkK L * sr2lnkBp L nc) ≤ N) {es : List ℕ}
    (hdom : S.dom (es.map (srExchRate N)))
    (om : (g : ℕ) → ℕ → Equiv.Perm (Fin (sr2lnksOT L nc g + sr2lnksOS L nc g)))
    (hbig : sr2lnktsMA L nc η ≤ (N : ℝ) ^ ((η : ℚ) : ℝ)) (o : Bool) (capR : ℕ)
    (hrd : capR ≤ srExpSizeExact N ((S.st (es.map (srExchRate N))).A + η)) :
    capR * (if o then sr2lnktNI (sr2lnkdSplitOf L n nc hcap η N es om) (sr2lnksT L nc η N es)
        else 1) ≤
      srExpSizeExact N ((S.st (es.map (srExchRate N))).A +
        (if o then L.mix (es.map (srExchRate N)) (fun j => sr2lnktsH (L.blk j)) else 0) +
        sr2LSlack / 4 + sr2lnkwKeta L * η) := by
  set xs := es.map (srExchRate N)
  have hN1 : 1 ≤ N := le_trans Nat.one_le_two_pow hN
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN1
  obtain ⟨_, tt, htt, hinv⟩ := hset xs hdom
  have hFx := hF xs hdom
  unfold sr2fsF at hFx
  have := hinv.A_gt; have := hinv.B_gt; have := hinv.RG; have := hinv.G_lt; have := hinv.w_lt
  have := hinv.G_nonneg
  have hσ : (0 : ℚ) < sr2LSlack := sr2LSlack_pos
  have hσ4 : sr2LSlack / 4 ≤ (1 : ℚ) := by sr2_slack
  have hA0 : 0 ≤ (S.st xs).A := by linarith
  have hA3 : (S.st xs).A ≤ 3 := by linarith
  have hKe : (9 : ℚ) ≤ sr2lnkwKeta L := by unfold sr2lnkwKeta; push_cast; linarith [
    (Nat.cast_nonneg (sr2lnkzKq L) : (0 : ℚ) ≤ _), (Nat.cast_nonneg (sr2lnkwKk L) : (0 : ℚ) ≤ _),
    (Nat.cast_nonneg (sr2lnkwKg (sr2lnkwPr L)) : (0 : ℚ) ≤ _)]
  have hKg : (sr2lnkwKg (sr2lnktsHc L) : ℚ) + 2 ≤ sr2lnkwKeta L := by
    have := sr2lnkts_Kg_h hk hL
    unfold sr2lnkwKeta; push_cast
    have : (sr2lnkwKg (sr2lnktsHc L) : ℚ) ≤ sr2lnkwKk L := by exact_mod_cast this
    linarith [(Nat.cast_nonneg (sr2lnkzKq L) : (0 : ℚ) ≤ _),
      (Nat.cast_nonneg (sr2lnkwKg (sr2lnkwPr L)) : (0 : ℚ) ≤ _)]
  cases o with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, mul_one, add_zero]
    refine hrd.trans (srExpSizeExact_mono N (by linarith) ?_)
    nlinarith
  | true =>
    simp only [↓reduceIte]
    obtain ⟨hm0, hmS⟩ := sr2lnkts_mix_h hk hL hdom
    have hmix : L.mix xs (fun j => sr2lnktsH (L.blk j)) = L.mix xs (sr2lnktsHc L) := rfl
    rw [hmix]
    set mh := L.mix xs (sr2lnktsHc L)
    rw [sr2lnkts_nInd_eq]
    set E := sr2lnksT L nc η N es * ∑ j : Fin L.nb, sr2lnksKs L nc η N es j *
        ((sr2lnksPos L nc j).h - (sr2lnksPos L nc j).yi + (sr2lnksPos L nc j).yi)
    have hE : (E : ℝ) = (sr2lnkBp L nc : ℝ) * ((sr2lnksT L nc η N es : ℝ) *
        ∑ j, ((sr2lnksKs L nc η N es j : ℕ) : ℝ) * ((sr2lnktsHc L j : ℚ) : ℝ)) := by
      simp only [E]
      push_cast
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have e := (sr2lnkts_h_cnt hk hL nc j).2.2
      have e' : ((((sr2lnksPos L nc j).h - (sr2lnksPos L nc j).yi +
          (sr2lnksPos L nc j).yi : ℕ) : ℝ)) = (sr2lnkBp L nc : ℝ) * ((sr2lnktsHc L j : ℚ) : ℝ) := by
        have := congrArg (Rat.cast (K := ℝ)) e
        rw [Rat.cast_mul, Rat.cast_natCast, Rat.cast_natCast] at this; exact this
      push_cast at e'
      rw [e']; ring
    have hgp := sr2lnkw_group_pow hk hL hnc hη.le hN hdom (sr2lnktsHc L)
      (fun j => (sr2lnkts_h_cnt hk hL 0 j).1) (sr2lnkts_K_h hk hL) E hE
    rw [sr2lcPow, pow_zero, mul_one] at hgp
    have hrd' : (capR : ℝ) ≤ (N : ℝ) ^ ((((S.st xs).A + η : ℚ)) : ℝ) :=
      (Nat.cast_le.2 hrd).trans (srExpSizeExact_le_rpow hN1 (by linarith))
    set Cg := sr2lnkwCg (sr2lnktsHc L) nc η
    have hCg := sr2lnkwCg_nonneg (sr2lnktsHc L) nc η
    set x : ℚ := (S.st xs).A + mh + sr2LSlack / 4 + (sr2lnkwKg (sr2lnktsHc L) + 1) * η
    have hx0 : 0 ≤ x := by
      have : (0 : ℚ) ≤ (sr2lnkwKg (sr2lnktsHc L) + 1) * η := by positivity
      simp only [x]; linarith
    have hprod : ((capR * 2 ^ E : ℕ) : ℝ) ≤ Cg * (N : ℝ) ^ ((x : ℚ) : ℝ) := by
      push_cast
      have h2 : (2 : ℝ) ^ E ≤ Cg * (N : ℝ) ^ (((mh + sr2LSlack / 4 +
          sr2lnkwKg (sr2lnktsHc L) * η : ℚ)) : ℝ) := by exact_mod_cast hgp
      calc (capR : ℝ) * 2 ^ E ≤ (N : ℝ) ^ ((((S.st xs).A + η : ℚ)) : ℝ) *
            (Cg * (N : ℝ) ^ (((mh + sr2LSlack / 4 + sr2lnkwKg (sr2lnktsHc L) * η : ℚ)) : ℝ)) :=
          mul_le_mul hrd' h2 (by positivity) (by positivity)
        _ = Cg * (N : ℝ) ^ ((x : ℚ) : ℝ) := by
          rw [mul_left_comm, ← Real.rpow_add hN0]; congr 2; simp only [x]; push_cast; ring
    have hC : Cg * (2 : ℝ) ^ (((x + η : ℚ) : ℝ) + 1) ≤ (N : ℝ) ^ ((η : ℚ) : ℝ) := by
      refine le_trans ?_ hbig
      unfold sr2lnktsMA
      apply mul_le_mul_of_nonneg_left _ hCg
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      have hmS' : (mh : ℝ) ≤ sr2lnkwSa (sr2lnktsHc L) := hmS
      have hxη : x + η ≤ 5 + mh + sr2lnkwKeta L * η := by
        simp only [x]; nlinarith
      have : (((x + η : ℚ)) : ℝ) ≤ ((5 + mh + sr2lnkwKeta L * η : ℚ) : ℝ) := by exact_mod_cast hxη
      push_cast at this ⊢
      linarith
    refine (sr2lnkts_absorb hN1 hx0 hη.le hprod hC).trans (srExpSizeExact_mono N (by linarith) ?_)
    simp only [x]; nlinarith

/-- **`cI` and `capA` of a nested tuple** on an instance. -/
theorem sr2lnkts_AI {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .nested)
    (hL : Sr2LaySpecOK S L) (hset : Sr2StepSetup S L) (hF : Sr2StepFBound S) {nc : ℕ}
    (hnc : 0 < nc) {η : ℚ} (hη : 0 < η) {N : ℕ}
    (hN : 2 ^ (sr2lnkK L * sr2lnkBp L nc) ≤ N) {es : List ℕ}
    (hdom : S.dom (es.map (srExchRate N))) (om : Sr2lnkxOm L nc)
    (hbig : sr2lnktsMA L nc η ≤ (N : ℝ) ^ ((η : ℚ) : ℝ))
    {numR numI numJ w : ℕ} {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ}
    (csr : SrListCsr inst μ) (hsz : Sr2SizeEta N (S.st (es.map (srExchRate N))) η inst)
    (fp : (s g c : ℕ) → ℕ → Equiv.Perm (Fin
      ((sr2lnksGeo L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) η N es om).fT g +
      (sr2lnksGeo L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) η N es om).fS g)))
    {nPv : ℕ} (π : Fin numJ → Fin nPv) (F : Sr2lcFrame numR numJ nPv) {nP : ℕ}
    (ξ : ℕ → ZMod (2 ^ w)) {c : Sr2Tup numR numJ w nP}
    (hc : c ∈ sr2ltmTups inst π F (Sr2lcRd.ofCsr csr) ξ (sr2lnktLab
      (sr2lnksGeo L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) η N es om) (sr2lnksT L nc η N es)
      fp (sr2lnktYOf (sr2lnkdSplitOf L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) η N es om)
        (sr2lnksT L nc η N es) fp) inst π F 0 (L.np - 1) nP) nP) :
    c.cI ≤ srExpSizeExact N ((sr2stChild S L N es c.sig c.pop false).A -
        (sr2stChild S L N es c.sig c.pop false).X + sr2LSlack / 4 + sr2lnkwKeta L * η) ∧
      c.ti.capA ≤ srExpSizeExact N ((sr2stChild S L N es c.sig c.pop false).A +
        sr2LSlack / 4 + sr2lnkwKeta L * η) := by
  obtain ⟨τ, hτ, rfl⟩ := sr2ltm_mem inst π F _ ξ _ hc
  set o := (sr2lnktTr (sr2lnksGeo L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) η N es om) (sr2lnksT L nc η N es) fp (sr2lnktYOf (sr2lnkdSplitOf L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) η N es om) (sr2lnksT L nc η N es) fp) inst π F τ).1 with ho
  have hpop : (sr2ltmTup inst π F (Sr2lcRd.ofCsr csr) ξ
      (sr2lnktLab (sr2lnksGeo L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) η N es om) (sr2lnksT L nc η N es) fp (sr2lnktYOf (sr2lnkdSplitOf L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) η N es om) (sr2lnksT L nc η N es) fp) inst π F 0 (L.np - 1) nP) nP τ).pop = if o then L.np - 1 else 0 := rfl
  rw [hpop]
  obtain ⟨hA', hX', -, -, -⟩ := sr2lnkts_child (S := S) hk hL N es
    (sr2ltmTup inst π F (Sr2lcRd.ofCsr csr) ξ
      (sr2lnktLab (sr2lnksGeo L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) η N es om) (sr2lnksT L nc η N es) fp (sr2lnktYOf (sr2lnkdSplitOf L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) η N es om) (sr2lnksT L nc η N es) fp) inst π F 0 (L.np - 1) nP) nP τ).sig o
  rw [hA', hX']
  have hKe : (9 : ℚ) ≤ sr2lnkwKeta L := by unfold sr2lnkwKeta; push_cast; linarith [
    (Nat.cast_nonneg (sr2lnkzKq L) : (0 : ℚ) ≤ _), (Nat.cast_nonneg (sr2lnkwKk L) : (0 : ℚ) ≤ _),
    (Nat.cast_nonneg (sr2lnkwKg (sr2lnkwPr L)) : (0 : ℚ) ≤ _)]
  have hσ : (0 : ℚ) < sr2LSlack := sr2LSlack_pos
  refine ⟨?_, ?_⟩
  · show numI ≤ _
    refine hsz.2.1.trans (srExpSizeExact_mono N ?_ ?_)
    · obtain ⟨_, _, _, hinv⟩ := hset _ hdom
      have := hinv.X_le; have := hinv.X_nonneg; have := hinv.A_gt; have := hinv.w_lt
      linarith
    · nlinarith
  · show sr2lvtCapA (Sr2lcRd.ofCsr csr) numR * (if o then (sr2lnktYOf (sr2lnkdSplitOf L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) η N es om) (sr2lnksT L nc η N es) fp).nInd else 1) ≤ _
    have hrd : sr2lvtCapA (Sr2lcRd.ofCsr csr) numR ≤
        srExpSizeExact N ((S.st (es.map (srExchRate N))).A + η) :=
      (Finset.sup_le fun v _ => csr.row_eLen_le v).trans hsz.2.2.2.1
    have := sr2lnkts_capA_core hk hL hset hF (sr2lnkp_caps hk hL nc) hnc hη hN hdom om hbig o _ hrd
    exact this

/-- **`cand` from `capA`**: `capA ≤ N^{A′+r}` gives `capA · lMass ≤ C N^r · ω` (`C ≥ 1`). -/
theorem sr2lnkts_cand {numR numJ w nP : ℕ} {N : ℕ} (hN : 1 ≤ N) {C0 : ℝ} (hC : 1 ≤ C0) (K0 : ℕ)
    (cs : Sr2Lists) (c : Sr2Tup numR numJ w nP) {r : ℚ} (hr : 0 ≤ cs.A + r) (hr0 : 0 ≤ r)
    (h : c.ti.capA ≤ srExpSizeExact N (cs.A + r)) :
    ((c.ti.capA * c.lMass : ℕ) : ℝ) ≤ sr2lcPow C0 K0 N r * sr2stOmega N cs c := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have h1 : (c.ti.capA : ℝ) ≤ (N : ℝ) ^ ((cs.A : ℝ) + (r : ℝ)) := by
    have := (Nat.cast_le (α := ℝ)).2 h
    refine this.trans ((srExpSizeExact_le_rpow hN hr).trans (le_of_eq ?_))
    push_cast; rfl
  have hl : (1 : ℝ) ≤ (Real.log (N : ℝ) + 1) ^ K0 :=
    one_le_pow₀ (by have := Real.log_nonneg (show (1 : ℝ) ≤ N by exact_mod_cast hN); linarith)
  have hP : (N : ℝ) ^ (r : ℝ) ≤ sr2lcPow C0 K0 N r := by
    unfold sr2lcPow
    have : (0 : ℝ) ≤ (N : ℝ) ^ (r : ℝ) := by positivity
    have h2 : (1 : ℝ) ≤ C0 * (Real.log (N : ℝ) + 1) ^ K0 := by nlinarith
    calc (N : ℝ) ^ (r : ℝ) = 1 * (N : ℝ) ^ (r : ℝ) := (one_mul _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right h2 this
  have hω : (c.lMass : ℝ) * (N : ℝ) ^ (cs.A : ℝ) ≤ sr2stOmega N cs c := by
    unfold sr2stOmega
    have hB : (N : ℝ) ^ ((cs.B : ℚ) : ℝ) > 0 := by positivity
    have e : (c.lMass : ℝ) * (N : ℝ) ^ (cs.A : ℝ) =
        (c.lMass / (N : ℝ) ^ ((cs.B : ℚ) : ℝ)) * (N : ℝ) ^ (((cs.A + cs.B : ℚ)) : ℝ) := by
      rw [show (((cs.A + cs.B : ℚ)) : ℝ) = (cs.A : ℝ) + (cs.B : ℝ) by push_cast; rfl,
        Real.rpow_add hN0]
      field_simp
    rw [e]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have : (0 : ℝ) ≤ (N : ℝ) ^ ((cs.R : ℚ) : ℝ) + c.cR := by positivity
    linarith
  push_cast
  rw [Real.rpow_add hN0] at h1
  calc (c.ti.capA : ℝ) * c.lMass ≤ ((N : ℝ) ^ (cs.A : ℝ) * (N : ℝ) ^ (r : ℝ)) * c.lMass :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = (N : ℝ) ^ (r : ℝ) * ((c.lMass : ℝ) * (N : ℝ) ^ (cs.A : ℝ)) := by ring
    _ ≤ sr2lcPow C0 K0 N r * sr2stOmega N cs c :=
        mul_le_mul hP hω (by positivity) (le_trans (by positivity) hP)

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
# W16(d) nested kind: crossing caps per copy (`ModSr2LayNestedKindTupG`)

Nested item 3 (tuples), `child_G` part 1. Prefix `sr2lnktg`.

* inside (`Q` = the receiver's targets, same family): `min(fT, bW) + min(oT, oi)`;
* outside (`Q ⊇` the receiving family's full envelope): `min(fT, fS − bW) + min(oT, oS − oi)`.

`sr2lnktg_sig_sum`: the crossing total of a listed tuple is at most `Σ_g t · ks g · cap_g`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

/-- Inside count: two `m`-subsets of an `(m + b)`-set differ in at most `min m b` elements. -/
theorem sr2lnktg_in_le {α : Type*} [DecidableEq α] {A B E : Finset α} {m b : ℕ}
    (hA : A ⊆ E) (hB : B ⊆ E) (hAc : A.card = m) (hBc : B.card = m) (hEc : E.card = m + b) :
    (A \ B).card ≤ min m b := by
  refine le_min ((card_le_card sdiff_subset).trans hAc.le) ?_
  calc (A \ B).card ≤ (E \ B).card := card_le_card (sdiff_subset_sdiff hA subset_rfl)
    _ = E.card - B.card := card_sdiff_of_subset hB
    _ = b := by omega

/-- Outside count: an `m`-subset leaves an `(m + b)`-set of `Fin n` in at most
`min m (n − (m + b))` elements. -/
theorem sr2lnktg_out_le {n : ℕ} {A E : Finset (Fin n)} {m b : ℕ} (hAc : A.card = m)
    (hEc : E.card = m + b) : (A \ E).card ≤ min m (n - (m + b)) := by
  refine le_min ((card_le_card sdiff_subset).trans hAc.le) ?_
  calc (A \ E).card ≤ (univ \ E).card := card_le_card (sdiff_subset_sdiff (subset_univ _) subset_rfl)
    _ = n - (m + b) := by rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hEc]

section Gen

variable {ent : List IncFactor × ℕ} {Γ : Sr2lnklGeo ent} (Z : Sr2lnkdSplit Γ) (t : ℕ)
  (fp : (s g c : ℕ) → ℕ → Equiv.Perm (Fin (Γ.fT g + Γ.fS g)))

theorem sr2lnktg_tf_sub {n m m' : ℕ} (h : m ≤ m') (e : Equiv.Perm (Fin n)) :
    sr2lnkbrTf (m := m) e ⊆ sr2lnkbrTf (m := m') e := by
  intro i hi
  simp only [sr2lnkbrTf, mem_filter, mem_univ, true_and] at hi ⊢
  omega

/-- The part of `A ∖ B` is the part of `A` minus the part of `B`, as images. -/
theorem sr2lnktg_part_img {s g c k n : ℕ} (A B : Finset ℕ) (TA TB : Finset (Fin n))
    (hA : sr2lnkbrPart Γ s g c k A = TA.image fun i => Γ.nktPos s g c k i.val)
    (hB : TB.image (fun i => Γ.nktPos s g c k i.val) ⊆ sr2lnkbrPart Γ s g c k B) :
    (sr2lnkbrPart Γ s g c k (A \ B)).card ≤ (TA \ TB).card := by
  have hinj : Function.Injective fun i : Fin n => Γ.nktPos s g c k i.val :=
    fun i j h => Fin.ext (sr2lnkbr_pos_inj Γ s g c k h)
  rw [sr2lnkbr_part_sdiff, hA]
  calc ((TA.image fun i => Γ.nktPos s g c k i.val) \ sr2lnkbrPart Γ s g c k B).card
      ≤ ((TA.image fun i => Γ.nktPos s g c k i.val) \
          TB.image fun i => Γ.nktPos s g c k i.val).card :=
        card_le_card (sdiff_subset_sdiff subset_rfl hB)
    _ = (TA \ TB).card := by rw [← image_sdiff _ _ hinj, card_image_of_injective _ hinj]

/-- **Inside crossings of a block** (receiver of the same family). -/
theorem sr2lnktg_in (hE : Sr2lnkteTwo Z t fp) (hb : Z.bW g ≤ Γ.fS g) (ho : Z.oi g ≤ Γ.oS g)
    {s c : ℕ} (hs : s < t) (hg : g < sr2lnklG ent) (hc : c < Γ.ks g) {x x' : ℕ}
    (hx : Z.famIx t x = Z.famIx t x') :
    (sr2lnkbrPart Γ s g c 0 (Γ.nktTgt fp t x \ Γ.nktTgt fp t x')).card +
      (sr2lnkbrPart Γ s g c 1 (Γ.nktTgt fp t x \ Γ.nktTgt fp t x')).card ≤
      min (Γ.fT g) (Z.bW g) + min (Γ.oT g) (Z.oi g) := by
  refine Nat.add_le_add ?_ ?_
  · refine (sr2lnktg_part_img (Γ := Γ) _ _ _ _ (sr2lnkbr_part_tgtF Γ fp hs hg hc x)
      (sr2lnkbr_part_tgtF Γ fp hs hg hc x').symm.le).trans ?_
    refine sr2lnktg_in_le (E := sr2lnkbrTf (m := Γ.fT g + Z.bW g) (fp s g c x')) ?_
      (sr2lnktg_tf_sub (by omega) _) (sr2lnkbr_tf_card (by omega) _)
      (sr2lnkbr_tf_card (by omega) _) (sr2lnkbr_tf_card (by omega) _)
    intro i hi
    simp only [sr2lnkbrTf, mem_filter, mem_univ, true_and] at hi ⊢
    have := hE.1 s g c x x' hx hs hg hc ((fp s g c x).symm i) hi
    rwa [Equiv.apply_symm_apply] at this
  · refine (sr2lnktg_part_img (Γ := Γ) _ _ _ _ (sr2lnkbr_part_tgtO Γ fp hs hg hc x)
      (sr2lnkbr_part_tgtO Γ fp hs hg hc x').symm.le).trans ?_
    refine sr2lnktg_in_le (E := sr2lnkbrTf (m := Γ.oT g + Z.oi g) (Γ.nktPO t x' s g c)) ?_
      (sr2lnktg_tf_sub (by omega) _) (sr2lnkbr_tf_card (by omega) _)
      (sr2lnkbr_tf_card (by omega) _) (sr2lnkbr_tf_card (by omega) _)
    intro i hi
    simp only [sr2lnkbrTf, mem_filter, mem_univ, true_and] at hi ⊢
    have := hE.2 s g c x x' hx hs hg hc ((Γ.nktPO t x s g c).symm i) hi
    rwa [Equiv.apply_symm_apply] at this

/-- **Outside crossings of a block** (any `Q` containing the receiving family's full envelope). -/
theorem sr2lnktg_out (hb : Z.bW g ≤ Γ.fS g) (ho : Z.oi g ≤ Γ.oS g)
    {s c : ℕ} (hs : s < t) (hg : g < sr2lnklG ent) (hc : c < Γ.ks g) (x κ : ℕ) (Q : Finset ℕ)
    (hQ : sr2lnktEnvF Z t fp κ ⊆ Q) :
    (sr2lnkbrPart Γ s g c 0 (Γ.nktTgt fp t x \ Q)).card +
      (sr2lnkbrPart Γ s g c 1 (Γ.nktTgt fp t x \ Q)).card ≤
      min (Γ.fT g) (Γ.fS g - Z.bW g) + min (Γ.oT g) (Γ.oS g - Z.oi g) := by
  have hP : ∀ k, sr2lnkbrPart Γ s g c k (sr2lnktEnvF Z t fp κ) ⊆ sr2lnkbrPart Γ s g c k Q :=
    fun k => filter_subset_filter _ hQ
  refine Nat.add_le_add ?_ ?_
  · refine (sr2lnktg_part_img (Γ := Γ) _ _ _ _ (sr2lnkbr_part_tgtF Γ fp hs hg hc x)
      ((sr2lnkte_part0 Z t fp hs hg hc κ).symm.le.trans (hP 0))).trans ?_
    have := sr2lnktg_out_le (sr2lnkbr_tf_card (m := Γ.fT g) (by omega) (fp s g c x))
      (sr2lnkbr_tf_card (m := Γ.fT g + Z.bW g) (by omega) (fp s g c (sr2lnktMk Z t κ 0)))
    refine this.trans (le_of_eq ?_)
    congr 1; omega
  · refine (sr2lnktg_part_img (Γ := Γ) _ _ _ _ (sr2lnkbr_part_tgtO Γ fp hs hg hc x)
      ((sr2lnkte_part1 Z t fp hs hg hc κ).symm.le.trans (hP 1))).trans ?_
    have := sr2lnktg_out_le (sr2lnkbr_tf_card (m := Γ.oT g) (by omega) (Γ.nktPO t x s g c))
      (sr2lnkbr_tf_card (m := Γ.oT g + Z.oi g) (by omega)
        (Γ.nktPO t (sr2lnktMk Z t κ 0) s g c))
    refine this.trans (le_of_eq ?_)
    congr 1; omega

/-- The crossing cap of a copy of group `g`: outside (`o`) / inside. -/
def sr2lnktgCap (o : Bool) (g : ℕ) : ℕ :=
  if o then min (Γ.fT g) (Γ.fS g - Z.bW g) + min (Γ.oT g) (Γ.oS g - Z.oi g)
  else min (Γ.fT g) (Z.bW g) + min (Γ.oT g) (Z.oi g)

/-- **Crossings of one group** of a donor/receiver pair. -/
theorem sr2lnktg_group (hE : Sr2lnkteTwo Z t fp) (hb : ∀ g, Z.bW g ≤ Γ.fS g)
    (ho : ∀ g, Z.oi g ≤ Γ.oS g) (o : Bool) (x : ℕ) (Q : Finset ℕ)
    (hQ : o = false → ∃ x', Z.famIx t x = Z.famIx t x' ∧ Q = Γ.nktTgt fp t x')
    (hQ' : o = true → ∃ κ, sr2lnktEnvF Z t fp κ ⊆ Q) (g : ℕ) (hg : g < sr2lnklG ent) :
    ((Γ.nktTgt fp t x \ Q).filter fun p => Γ.nktG p = g).card ≤
      t * Γ.ks g * sr2lnktgCap Z o g := by
  have hA : ∀ p ∈ Γ.nktTgt fp t x \ Q,
      (Γ.nktS p < t ∧ Γ.nktG p < sr2lnklG ent ∧ Γ.nktC p < Γ.ks (Γ.nktG p)) ∧
        (Γ.nktK p = 0 ∨ Γ.nktK p = 1) := fun p hp => sr2lnkbr_tgt_pos Γ fp (mem_sdiff.1 hp).1
  rw [sr2lnkbr_group_card Γ _ hA g]
  have hb1 : ∀ s ∈ range t, ∀ c ∈ range (Γ.ks g),
      (sr2lnkbrPart Γ s g c 0 (Γ.nktTgt fp t x \ Q)).card +
        (sr2lnkbrPart Γ s g c 1 (Γ.nktTgt fp t x \ Q)).card ≤ sr2lnktgCap Z o g := by
    intro s hs c hc
    have hs' := mem_range.1 hs; have hc' := mem_range.1 hc
    cases o with
    | false =>
      obtain ⟨x', hx, rfl⟩ := hQ rfl
      exact sr2lnktg_in Z t fp hE (hb g) (ho g) hs' hg hc' hx
    | true =>
      obtain ⟨κ, hκ⟩ := hQ' rfl
      exact sr2lnktg_out Z t fp (hb g) (ho g) hs' hg hc' x κ Q hκ
  calc ∑ s ∈ range t, ∑ c ∈ range (Γ.ks g), ((sr2lnkbrPart Γ s g c 0 (Γ.nktTgt fp t x \ Q)).card +
        (sr2lnkbrPart Γ s g c 1 (Γ.nktTgt fp t x \ Q)).card)
      ≤ ∑ s ∈ range t, ∑ c ∈ range (Γ.ks g), sr2lnktgCap Z o g :=
        sum_le_sum fun s hs => sum_le_sum fun c hc => hb1 s hs c hc
    _ = t * Γ.ks g * sr2lnktgCap Z o g := by simp [mul_assoc]

end Gen

section Tup

variable {ent : List IncFactor × ℕ} {Γ : Sr2lnklGeo ent} (Z : Sr2lnkdSplit Γ) (t : ℕ)
  (fp : (s g c : ℕ) → ℕ → Equiv.Perm (Fin (Γ.fT g + Γ.fS g)))
  {numR numI numJ w nPv : ℕ} (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nPv)
  (F : Sr2lcFrame numR numJ nPv)

/-- **The crossing total of a listed tuple** with flag `o` (outside): `Σσ ≤ Σ_g t ks_g cap_g`. -/
theorem sr2lnktg_sig_sum
    (hE : Sr2lnkteTwo Z t fp) (hb : ∀ g, Z.bW g ≤ Γ.fS g) (ho : ∀ g, Z.oi g ≤ Γ.oS g) {τ : ℕ}
    (hτ : τ < (sr2lnktTrips Γ t fp (sr2lnktYOf Z t fp) inst π F).length) :
    (sr2lnktSig Γ t fp (sr2lnktYOf Z t fp) (sr2lnktTr Γ t fp (sr2lnktYOf Z t fp) inst π F τ).1
      (sr2lnktTr Γ t fp (sr2lnktYOf Z t fp) inst π F τ).2.1
      (sr2lnktTr Γ t fp (sr2lnktYOf Z t fp) inst π F τ).2.2.1).sum ≤
      ∑ g ∈ range (sr2lnklG ent), t * Γ.ks g *
        sr2lnktgCap Z (sr2lnktTr Γ t fp (sr2lnktYOf Z t fp) inst π F τ).1 g := by
  set Y := sr2lnktYOf Z t fp
  have hmem : sr2lnktTr Γ t fp Y inst π F τ ∈ sr2lnktTrips Γ t fp Y inst π F := by
    unfold sr2lnktTr; rw [List.getD_eq_getElem _ _ hτ]; exact List.getElem_mem _
  obtain ⟨x, -, he⟩ := (sr2lnkt_trips_mem_iff Γ t fp Y inst π F).1 hmem
  rw [← he]
  simp only [sr2lnktEdgeT, sr2lnktTupOf]
  change ∑ g ∈ range (sr2lnklG ent), _ ≤ _
  refine sum_le_sum fun g hg => sr2lnktg_group Z t fp hE hb ho _ _ _ ?_ ?_ g (mem_range.1 hg)
  · intro h0
    refine ⟨Γ.tag t x.2.2.2.val, ?_, ?_⟩
    · simp only [sr2lnktB, decide_eq_false_iff_not, not_not] at h0
      exact h0.symm
    · simp only [sr2lnktQ, sr2lnktK, h0, Bool.false_eq_true, ↓reduceIte]
  · intro h1
    refine ⟨Y.fam (Γ.tag t x.2.2.2.val), ?_⟩
    simp only [sr2lnktQ, sr2lnktK, h1, ↓reduceIte]
    exact subset_union_right

end Tup

/-! ## The crossing rate bound (generic `child_R` argument) -/

/-- **A crossing total within a covered rate**: `E ≤ b′ t Σ_j ks_j c_j` with `0 ≤ c_j ≤ C_j`
(`sr2lnktrC`) and `mix c ≤ Rm − σ`, `Rm ≤ 3` give `E / log₂ N ≤ Rm`. -/
theorem sr2lnktg_rate {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .nested)
    (hL : Sr2LaySpecOK S L) {nc : ℕ} (hnc : 0 < nc) {η : ℚ} (hη : 0 < η)
    (hηm : η ≤ sr2lnkEmax L) {N : ℕ} (hN : 2 ^ (sr2lnkK L * sr2lnkBp L nc) ≤ N)
    (hM : 2 ^ sr2lnktrM L nc ≤ N) {es : List ℕ} (hdom : S.dom (es.map (srExchRate N)))
    (cq : Fin L.nb → ℚ) (hc0 : ∀ j, 0 ≤ cq j) (hcC : ∀ j, cq j ≤ sr2lnktrC (L.blk j))
    (Rm : ℚ) (hR3 : Rm ≤ 3) (hcm : L.mix (es.map (srExchRate N)) cq ≤ Rm - sr2LSlack) (E : ℕ)
    (hE : (E : ℝ) ≤ (sr2lnkBp L nc : ℝ) * ((sr2lnksT L nc η N es : ℝ) *
      ∑ j, (sr2lnksKs L nc η N es j : ℝ) * ((cq j : ℚ) : ℝ))) :
    srExchRate N E ≤ Rm := by
  set xs := es.map (srExchRate N) with hxs
  have hdom' : S.dom (sr2lnksXs N es) := hdom
  set n := Nat.log2 N with hn
  have hN0 : N ≠ 0 := by have := Nat.one_le_two_pow (n := sr2lnkK L * sr2lnkBp L nc); omega
  have hnM : sr2lnktrM L nc ≤ n := (Nat.le_log2 hN0).mpr hM
  have hbp : 0 < sr2lnkBp L nc := Nat.mul_pos hnc (Nat.mul_pos (sr2lnkM_pos L) (sr2lnkQ_pos L))
  have hn1 : 1 ≤ n := by
    have h1 : 1 ≤ sr2lnkK L * sr2lnkBp L nc := Nat.mul_pos (sr2lnkK_pos L) hbp
    exact le_trans h1 ((Nat.le_log2 hN0).mpr hN)
  have hrate : srExchRate N E = (E : ℚ) / n := by
    unfold srExchRate; rw [max_eq_right (by exact_mod_cast hn1)]
  rw [hrate, div_le_iff₀ (by exact_mod_cast hn1)]
  have hLr := sr2lnkq_Lr hk hL nc hη.le hN
  set lam : Fin L.nb → ℝ := fun j => ((L.lam (sr2lnksXs N es) j : ℚ) : ℝ) with hlamd
  have hlam : ∀ j, 0 ≤ lam j := fun j => by
    simp only [hlamd]; exact_mod_cast hL.lam_nonneg _ hdom' j
  have hsum : ∑ j, lam j = 1 := by
    simp only [hlamd]; rw [← Rat.cast_sum, hL.lam_sum _ hdom', Rat.cast_one]
  set cR : Fin L.nb → ℝ := fun j => ((cq j : ℚ) : ℝ) with hcR
  have hc0' : ∀ j, 0 ≤ cR j := fun j => by simp only [hcR]; exact_mod_cast hc0 j
  obtain ⟨-, -, -, h4⟩ := sr2lnk_group lam hlam hsum hbp (sr2lnkK_pos L) hLr cR hc0'
  set Lr := sr2lnksLr L η N with hLrd
  -- `Σ c ≤ Sc`
  have hSc : ∑ j, cR j ≤ sr2lnktrSc L := by
    unfold sr2lnktrSc
    refine Finset.sum_le_sum fun j _ => ?_
    have h' := (Rat.cast_le (K := ℝ)).2 (hcC j)
    exact h'.trans (le_abs_self _)
  have hSc0 : 0 ≤ ∑ j, cR j := Finset.sum_nonneg fun j _ => hc0' j
  have hKc : sr2lnktrSc L / (sr2lnkK L : ℝ) ≤ (sr2LSlack : ℝ) / 4 := by
    have hKge := sr2lnk_K_ge_all L
    have hσ : (0 : ℝ) < (sr2LSlack : ℝ) := by sr2_slack
    have hK : (0 : ℝ) < (sr2lnkK L : ℝ) := by exact_mod_cast sr2lnkK_pos L
    have hcb : sr2lnktrSc L ≤ ∑ j, |((sr2lnkOuterRate (L.blk j) : ℚ) : ℝ)| +
        ∑ j, |((sr2stBlockK (L.blk j) : ℚ) : ℝ)| +
        ∑ j, |(((L.blk j).s.B - (L.blk j).w : ℚ) : ℝ)| := by
      unfold sr2lnktrSc
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j _ => ?_
      have := (sr2lnktr_C hk hL nc j).2.2.2
      have h0 := (sr2lnktr_C hk hL nc j).2.1
      have h' := (Rat.cast_le (K := ℝ)).2 this
      rw [Rat.cast_add, Rat.cast_add, Rat.cast_abs, Rat.cast_abs, Rat.cast_abs] at h'
      rw [abs_of_nonneg (by exact_mod_cast h0)]
      exact h'
    have hcost : (0 : ℝ) ≤ ∑ j, |sr2lnkCost L j| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    rw [div_le_iff₀ hK]
    rw [div_le_iff₀ hσ] at hKge
    nlinarith
  have hδ0 : (0 : ℚ) < sr2lnksDel L := sr2lnksDel_pos hk hL
  have hηδ : η / sr2lnksDel L ≤ sr2LSlack / 16 := by
    rw [div_le_iff₀ hδ0]; have := sr2lnkEmax_le L hδ0.le; linarith
  have hLrle : Lr ≤ ((n : ℝ) + 1) * (1 + (sr2LSlack : ℝ) / 16) := by
    rw [hLrd, sr2lnksLr]
    have : ((((Nat.log2 N : ℚ) + 1) * (1 + η / sr2lnksDel L) : ℚ) : ℝ) ≤
        ((((Nat.log2 N : ℚ) + 1) * (1 + sr2LSlack / 16) : ℚ) : ℝ) := by
      exact_mod_cast mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    refine this.trans (le_of_eq ?_)
    push_cast; rfl
  have hLr0 : 0 ≤ Lr := le_trans (by positivity) hLr
  have hcm' : ∑ j, lam j * cR j ≤ (Rm : ℝ) - (sr2LSlack : ℝ) := by
    have h' := (Rat.cast_le (K := ℝ)).2 hcm
    refine le_trans (le_of_eq ?_) (h'.trans (le_of_eq (by push_cast; rfl)))
    simp only [Sr2LaySpec.mix, hlamd, hcR, sr2lnksXs, hxs]; push_cast; rfl
  have hcm0 : 0 ≤ ∑ j, lam j * cR j := Finset.sum_nonneg fun j _ => mul_nonneg (hlam j) (hc0' j)
  have hCc : 0 ≤ sr2lnktrCc L nc := by
    unfold sr2lnktrCc sr2lnktrSc; positivity
  have hnR : 2 * (3 + sr2lnktrCc L nc) / (sr2LSlack : ℝ) ≤ n :=
    (Nat.le_ceil _).trans (by exact_mod_cast hnM)
  have hlast : (sr2lnkBp L nc : ℝ) * (1 + L.nb / (sr2lnkK L : ℝ)) * ∑ j, cR j ≤
      sr2lnktrCc L nc := by
    unfold sr2lnktrCc
    have hK1 : (1 : ℝ) ≤ sr2lnkK L := by exact_mod_cast sr2lnkK_pos L
    have : (L.nb : ℝ) / (sr2lnkK L : ℝ) ≤ L.nb := div_le_self (Nat.cast_nonneg _) hK1
    have hb0 : (0 : ℝ) ≤ sr2lnkBp L nc := Nat.cast_nonneg _
    have h1 : (sr2lnkBp L nc : ℝ) * (1 + L.nb / (sr2lnkK L : ℝ)) ≤
        (sr2lnkBp L nc : ℝ) * (1 + L.nb) := mul_le_mul_of_nonneg_left (by linarith) hb0
    calc (sr2lnkBp L nc : ℝ) * (1 + L.nb / (sr2lnkK L : ℝ)) * ∑ j, cR j
        ≤ (sr2lnkBp L nc : ℝ) * (1 + L.nb) * ∑ j, cR j := mul_le_mul_of_nonneg_right h1 hSc0
      _ ≤ (sr2lnkBp L nc : ℝ) * (1 + L.nb) * sr2lnktrSc L :=
        mul_le_mul_of_nonneg_left hSc (by positivity)
  have hLK : Lr / (sr2lnkK L : ℝ) * ∑ j, cR j ≤ Lr / (sr2lnkK L : ℝ) * sr2lnktrSc L :=
    mul_le_mul_of_nonneg_left hSc (by have := sr2lnkK_pos L; positivity)
  have hE' : (E : ℝ) ≤ Lr * ∑ j, lam j * cR j + Lr / (sr2lnkK L : ℝ) * sr2lnktrSc L +
      sr2lnktrCc L nc := by
    have h4' : (sr2lnkBp L nc : ℝ) * ((sr2lnksT L nc η N es : ℝ) *
        ∑ j, (sr2lnksKs L nc η N es j : ℝ) * cR j) ≤
        Lr * ∑ j, lam j * cR j + Lr / (sr2lnkK L : ℝ) * ∑ j, cR j +
          (sr2lnkBp L nc : ℝ) * (1 + L.nb / (sr2lnkK L : ℝ)) * ∑ j, cR j := h4
    linarith [hE, h4']
  have hfin := sr2lnktr_arith hE' hKc hcm0 hcm' hLr0 hLrle (by exact_mod_cast hR3)
    (by sr2_slack) hCc hnR
  have : ((E : ℚ) : ℝ) ≤ (((n : ℚ) * Rm : ℚ) : ℝ) := by
    rw [Rat.cast_mul, Rat.cast_natCast, Rat.cast_natCast]; exact hfin
  rw [mul_comm]; exact_mod_cast this

/-! ## The crossing cap of a nested block type -/

/-- The crossing cap rate of a nested type: outside `min(m, f) + min(R − m, o_f)`, inside
`min(m, S − o_i) + min(R − m, o_i)` (the two arms of `sr2stCrossCap`). -/
def sr2lnktgCr (o : Bool) (b : Sr2Block) : ℚ :=
  match b.lrec with
  | .nested _ row _ => if o then min row.m row.f + min (b.s.R - row.m) row.chunks.2.1
      else min row.m (row.S - row.chunks.1) + min (b.s.R - row.m) row.chunks.1
  | _ => 0

/-- **Facts of the crossing cap rate**: positions, range, and the two ledger margins. -/
theorem sr2lnktg_cr {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .nested)
    (hL : Sr2LaySpecOK S L) (nc : ℕ) (j : Fin L.nb) (o : Bool) :
    (((min (sr2lnksPos L nc j).m (if o then (sr2lnksPos L nc j).f else (sr2lnksPos L nc j).b) +
        min (sr2lnksPos L nc j).no
          (if o then (sr2lnksPos L nc j).of else (sr2lnksPos L nc j).oi) : ℕ) : ℚ) =
        sr2lnkBp L nc * sr2lnktgCr o (L.blk j)) ∧
      0 ≤ sr2lnktgCr o (L.blk j) ∧ sr2lnktgCr o (L.blk j) ≤ sr2lnktrC (L.blk j) ∧
      (L.blk j).s.G + sr2lnktgCr o (L.blk j) + sr2LSlack ≤ (L.blk j).s.A ∧
      (L.blk j).s.G + sr2lnktgCr o (L.blk j) + sr2LSlack ≤
        (L.blk j).s.B - sr2stBlockK (L.blk j) - (if o then sr2lnktsS (L.blk j) else 0) := by
  obtain ⟨pc, row, grouped, hr⟩ := sr2ln_blk_nested hk hL j
  have hb := hL.blk j
  obtain ⟨hm, hf, hoi, hof, _, _, _, _, hoiS, hno, hG0, hGw, hk0, hroom⟩ := sr2lnk_rates_ok hr hb
  obtain ⟨hB1, hB2⟩ := sr2lnk_cross_B hr hb
  have hc := hL.cross j
  have hP : sr2lnksPos L nc j = sr2lnkPosOf L nc j := by simp [sr2lnksPos, j.isLt]
  have hPr : sr2lnkPosOf L nc j = sr2lnkPosRow L nc (L.blk j).s (L.blk j).w row := by
    simp only [sr2lnkPosOf, hr]
  have hCr : sr2lnktgCr o (L.blk j) = if o then min row.m row.f +
      min ((L.blk j).s.R - row.m) row.chunks.2.1 else min row.m (row.S - row.chunks.1) +
      min ((L.blk j).s.R - row.m) row.chunks.1 := by simp only [sr2lnktgCr, hr]
  have hC : sr2lnktrC (L.blk j) = row.m + (row.chunks.1 + row.chunks.2.1) := by
    simp only [sr2lnktrC, hr]
  have hX : sr2stCrossCap (L.blk j) = max (min row.m (row.S - row.chunks.1) +
      min ((L.blk j).s.R - row.m) row.chunks.1)
      (min row.m row.f + min ((L.blk j).s.R - row.m) row.chunks.2.1) := by
    simp only [sr2stCrossCap, hr]
  have hK : sr2stBlockK (L.blk j) = row.k := by simp only [sr2stBlockK, hr]
  have hS : sr2lnktsS (L.blk j) = row.S := by simp only [sr2lnktsS, hr]
  have mem : ∀ q ∈ [row.m, row.f, row.S, row.chunks.1, row.chunks.2.1, (L.blk j).s.R - row.m],
      q ∈ sr2lnkRatesOf (L.blk j) := by
    intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    simp only [sr2lnkRatesOf, hr, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
    rcases hq with h | h | h | h | h | h <;> subst h <;> simp
  have c := fun q hq hq0 => sr2lnkP_cast L nc j (q := q) (mem q hq) hq0
  set bp : ℚ := (sr2lnkBp L nc : ℚ)
  have hbp : 0 ≤ bp := Nat.cast_nonneg _
  have cm := c row.m (by simp) hm
  have cf := c row.f (by simp) hf
  have cS := c row.S (by simp) (by linarith)
  have coi := c row.chunks.1 (by simp) hoi
  have cof := c row.chunks.2.1 (by simp) hof
  have cno := c ((L.blk j).s.R - row.m) (by simp) hno
  have hSoi : sr2lnkP L nc row.chunks.1 ≤ sr2lnkP L nc row.S := sr2lnkP_mono L nc hoiS
  have eb : (((sr2lnksPos L nc j).b : ℕ) : ℚ) = bp * (row.S - row.chunks.1) := by
    rw [hP, hPr]; simp only [sr2lnkPosRow]; push_cast [Nat.cast_sub hSoi]; rw [cS, coi]; ring
  have em : (((sr2lnksPos L nc j).m : ℕ) : ℚ) = bp * row.m := by
    rw [hP, hPr]; exact cm
  have ef : (((sr2lnksPos L nc j).f : ℕ) : ℚ) = bp * row.f := by
    rw [hP, hPr]; exact cf
  have eno : (((sr2lnksPos L nc j).no : ℕ) : ℚ) = bp * ((L.blk j).s.R - row.m) := by
    rw [hP, hPr]; exact cno
  have eoi : (((sr2lnksPos L nc j).oi : ℕ) : ℚ) = bp * row.chunks.1 := by
    rw [hP, hPr]; exact coi
  have eof : (((sr2lnksPos L nc j).of : ℕ) : ℚ) = bp * row.chunks.2.1 := by
    rw [hP, hPr]; exact cof
  have hσ : (0 : ℚ) < sr2LSlack := sr2LSlack_pos
  have m1 := min_le_left row.m row.f
  have m2 := min_le_right row.m row.f
  have m3 := min_le_left ((L.blk j).s.R - row.m) row.chunks.2.1
  have m4 := min_le_right ((L.blk j).s.R - row.m) row.chunks.2.1
  have m5 := min_le_left row.m (row.S - row.chunks.1)
  have m6 := min_le_right row.m (row.S - row.chunks.1)
  have m7 := min_le_left ((L.blk j).s.R - row.m) row.chunks.1
  have m8 := min_le_right ((L.blk j).s.R - row.m) row.chunks.1
  have l1 : 0 ≤ min row.m row.f := le_min hm hf
  have l2 : 0 ≤ min ((L.blk j).s.R - row.m) row.chunks.2.1 := le_min hno hof
  have l3 : 0 ≤ min row.m (row.S - row.chunks.1) := le_min hm (by linarith)
  have l4 : 0 ≤ min ((L.blk j).s.R - row.m) row.chunks.1 := le_min hno hoi
  have x1 := le_max_left (min row.m (row.S - row.chunks.1) +
      min ((L.blk j).s.R - row.m) row.chunks.1)
      (min row.m row.f + min ((L.blk j).s.R - row.m) row.chunks.2.1)
  have x2 := le_max_right (min row.m (row.S - row.chunks.1) +
      min ((L.blk j).s.R - row.m) row.chunks.1)
      (min row.m row.f + min ((L.blk j).s.R - row.m) row.chunks.2.1)
  rw [hX] at hc
  rw [hCr, hC, hK, hS]
  cases o with
  | true =>
    simp only [↓reduceIte]
    refine ⟨?_, by linarith, by linarith, by linarith, by linarith⟩
    push_cast
    rw [em, ef, eno, eof, ← mul_min_of_nonneg _ _ hbp,
      ← mul_min_of_nonneg _ _ hbp]
    ring
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, sub_zero]
    refine ⟨?_, by linarith, by linarith, by linarith, by linarith⟩
    push_cast
    rw [em, eb, eno, eoi, ← mul_min_of_nonneg _ _ hbp,
      ← mul_min_of_nonneg _ _ hbp]
    ring

/-! ## `child_G` on an instance -/

theorem sr2lnktg_mix_le {L : Sr2LaySpec} {xs : List ℚ} (hlam : ∀ j, 0 ≤ L.lam xs j)
    {f g : Fin L.nb → ℚ} (h : ∀ j, f j ≤ g j) : L.mix xs f ≤ L.mix xs g :=
  Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (h j) (hlam j)

theorem sr2lnktg_mix_sub {L : Sr2LaySpec} {xs : List ℚ} (hs : ∑ j, L.lam xs j = 1)
    (f : Fin L.nb → ℚ) (c : ℚ) : L.mix xs (fun j => f j - c) = L.mix xs f - c := by
  simp only [Sr2LaySpec.mix, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hs, one_mul]

theorem sr2lnktg_mix_sub' {L : Sr2LaySpec} {xs : List ℚ} (f g : Fin L.nb → ℚ) :
    L.mix xs (fun j => f j - g j) = L.mix xs f - L.mix xs g := by
  simp only [Sr2LaySpec.mix, mul_sub, Finset.sum_sub_distrib]

/-- **`child_G` of the nested kind** on an instance: the child's `G` stays within `B` and `A`. -/
theorem sr2lnktg_child_G {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .nested)
    (hL : Sr2LaySpecOK S L) (hset : Sr2StepSetup S L) (hF : Sr2StepFBound S) {nc : ℕ}
    (hnc : 0 < nc) {η : ℚ} (hη : 0 < η) (hηm : η ≤ sr2lnkEmax L) {N : ℕ}
    (hN : 2 ^ (sr2lnkK L * sr2lnkBp L nc) ≤ N) (hM : 2 ^ sr2lnktrM L nc ≤ N) {es : List ℕ}
    (hdom : S.dom (es.map (srExchRate N))) (om : Sr2lnkxOm L nc) (hom : Sr2lnkxOmOK L nc om)
    {rad : ℕ} (φ : Fin ((sr2lnkdSplitOf L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) η N es
      om).nd (sr2lnksT L nc η N es)) → Fin rad)
    {numR numI numJ w nPv : ℕ} (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nPv)
    (F : Sr2lcFrame numR numJ nPv) (rd : Sr2lcRd numI w) {nP : ℕ} (ξ : ℕ → ZMod (2 ^ w))
    {c : Sr2Tup numR numJ w nP}
    (hc : c ∈ sr2ltmTups inst π F rd ξ (sr2lnktLab
      (sr2lnksGeo L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) η N es om) (sr2lnksT L nc η N es)
      ((sr2lnkdSplitOf L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) η N es om).fp
        (sr2lnksT L nc η N es) φ)
      (sr2lnktYOf (sr2lnkdSplitOf L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) η N es om)
        (sr2lnksT L nc η N es)
        ((sr2lnkdSplitOf L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) η N es om).fp
          (sr2lnksT L nc η N es) φ)) inst π F 0 (L.np - 1) nP) nP) :
    (sr2stChild S L N es c.sig c.pop false).G ≤ (sr2stChild S L N es c.sig c.pop false).B ∧
      (sr2stChild S L N es c.sig c.pop false).G ≤ (sr2stChild S L N es c.sig c.pop false).A := by
  set fp := (sr2lnkdSplitOf L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) η N es om).fp (sr2lnksT L nc η N es) φ
  set Y := sr2lnktYOf (sr2lnkdSplitOf L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) η N es om) (sr2lnksT L nc η N es) fp
  obtain ⟨τ, hτ, rfl⟩ := sr2ltm_mem inst π F rd ξ _ hc
  set o := (sr2lnktTr (sr2lnksGeo L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) η N es om) (sr2lnksT L nc η N es) fp Y inst π F τ).1 with ho
  have hZ := fun g => sr2lnkt_split_hZ hk hL (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) η N es om g
  have hE := sr2lnkte_two_inst L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) η N es om hom hZ (sr2lnksT L nc η N es) φ
  have hb : ∀ g, (sr2lnkdSplitOf L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) η N es om).bW g ≤ (sr2lnksGeo L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) η N es om).fS g := fun g => by
    show (sr2lnksPos L nc g).b ≤ (sr2lnksPos L nc g).b + (sr2lnksPos L nc g).f; omega
  have hoo : ∀ g, (sr2lnkdSplitOf L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) η N es om).oi g ≤ (sr2lnksGeo L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) η N es om).oS g := fun g => by
    show (sr2lnksPos L nc g).oi ≤ (sr2lnksPos L nc g).oi + (sr2lnksPos L nc g).of; omega
  have hsig := sr2lnktg_sig_sum (sr2lnkdSplitOf L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) η N es om) (sr2lnksT L nc η N es) fp inst π F hE hb hoo hτ
  have hpop : (sr2ltmTup inst π F rd ξ (sr2lnktLab (sr2lnksGeo L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) η N es om) (sr2lnksT L nc η N es) fp Y inst π F 0 (L.np - 1) nP) nP τ).pop =
      if o then L.np - 1 else 0 := rfl
  set σs := (sr2ltmTup inst π F rd ξ (sr2lnktLab (sr2lnksGeo L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) η N es om) (sr2lnksT L nc η N es) fp Y inst π F 0 (L.np - 1) nP) nP τ).sig
  have hσs : σs = sr2lnktSig (sr2lnksGeo L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) η N es om) (sr2lnksT L nc η N es) fp Y o (sr2lnktTr (sr2lnksGeo L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) η N es om) (sr2lnksT L nc η N es) fp Y inst π F τ).2.1
      (sr2lnktTr (sr2lnksGeo L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) η N es om) (sr2lnksT L nc η N es) fp Y inst π F τ).2.2.1 := rfl
  rw [hpop]
  obtain ⟨hA', -, hB', hG', -⟩ := sr2lnkts_child (S := S) hk hL N es σs o
  rw [hA', hB', hG']
  -- the crossing total in rates
  set cq : Fin L.nb → ℚ := fun j => sr2lnktgCr o (L.blk j) with hcq
  have hcap : ∀ g : Fin L.nb, sr2lnktgCap (sr2lnkdSplitOf L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) η N es om) o g =
      min (sr2lnksPos L nc g).m (if o then (sr2lnksPos L nc g).f else (sr2lnksPos L nc g).b) +
        min (sr2lnksPos L nc g).no
          (if o then (sr2lnksPos L nc g).of else (sr2lnksPos L nc g).oi) := fun g => by
    unfold sr2lnktgCap
    cases o
    · rfl
    · show min (sr2lnksPos L nc g).m ((sr2lnksPos L nc g).b + (sr2lnksPos L nc g).f -
          (sr2lnksPos L nc g).b) + min (sr2lnksPos L nc g).no ((sr2lnksPos L nc g).oi +
          (sr2lnksPos L nc g).of - (sr2lnksPos L nc g).oi) = _
      simp
  have hEsum : σs.sum ≤ (sr2lnksT L nc η N es) * ∑ j : Fin L.nb, sr2lnksKs L nc η N es j * sr2lnktgCap (sr2lnkdSplitOf L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) η N es om) o j := by
    rw [hσs]
    refine hsig.trans (le_of_eq ?_)
    rw [sr2lnks_G, sr2lnks_geo_ks, ← sr2lnks_sum_range (sr2lnksKs L nc η N es)
      (fun g => sr2lnktgCap (sr2lnkdSplitOf L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) η N es om) o g), Finset.mul_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    ring
  have hER : (σs.sum : ℝ) ≤ (sr2lnkBp L nc : ℝ) * (((sr2lnksT L nc η N es) : ℝ) *
      ∑ j, (sr2lnksKs L nc η N es j : ℝ) * ((cq j : ℚ) : ℝ)) := by
    have h1 : (σs.sum : ℝ) ≤ (((sr2lnksT L nc η N es) * ∑ j : Fin L.nb, sr2lnksKs L nc η N es j *
        sr2lnktgCap (sr2lnkdSplitOf L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) η N es om) o j : ℕ) : ℝ) := by exact_mod_cast hEsum
    refine h1.trans (le_of_eq ?_)
    push_cast
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have e := (sr2lnktg_cr hk hL nc j o).1
    rw [← hcap j] at e
    have e' : ((sr2lnktgCap (sr2lnkdSplitOf L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) η N es om) o j : ℕ) : ℝ) = (sr2lnkBp L nc : ℝ) * ((cq j : ℚ) : ℝ) := by
      have := congrArg (fun q : ℚ => (q : ℝ)) e
      push_cast at this; exact this
    rw [e']; ring
  -- the state
  set xs := es.map (srExchRate N) with hxs
  have hlam := hL.lam_nonneg xs hdom
  have hs := hL.lam_sum xs hdom
  have hstA : (S.st xs).A = L.mix xs (fun j => (L.blk j).s.A) := by rw [hL.st xs hdom]; rfl
  have hstB : (S.st xs).B = L.mix xs (fun j => (L.blk j).s.B) := by rw [hL.st xs hdom]; rfl
  have hstG : (S.st xs).G = L.mix xs (fun j => (L.blk j).s.G) := by rw [hL.st xs hdom]; rfl
  obtain ⟨_, _, _, hinv⟩ := hset xs hdom
  have hFx := hF xs hdom
  unfold sr2fsF at hFx
  have := hinv.A_gt; have := hinv.B_gt; have := hinv.RG; have := hinv.G_lt; have := hinv.w_lt
  have hG0 := hinv.G_nonneg
  have hσ : (0 : ℚ) < sr2LSlack := sr2LSlack_pos
  have hc0 : ∀ j, 0 ≤ cq j := fun j => (sr2lnktg_cr hk hL nc j o).2.1
  have hcC : ∀ j, cq j ≤ sr2lnktrC (L.blk j) := fun j => (sr2lnktg_cr hk hL nc j o).2.2.1
  -- A side
  have hmA : L.mix xs cq ≤ ((S.st xs).A - (S.st xs).G) - sr2LSlack := by
    rw [hstA, hstG, ← sr2lnktg_mix_sub' (L := L), ← sr2lnktg_mix_sub hs]
    exact sr2lnktg_mix_le hlam fun j => by
      have := (sr2lnktg_cr hk hL nc j o).2.2.2.1; simp only [hcq]; linarith
  have hrA := sr2lnktg_rate hk hL hnc hη hηm hN hM hdom cq hc0 hcC _ (by linarith) hmA _ hER
  -- B side
  set Bm : Fin L.nb → ℚ := fun j => (L.blk j).s.B - sr2stBlockK (L.blk j) -
    (if o then sr2lnktsS (L.blk j) else 0) with hBm
  have hBmix : L.mix xs Bm = (S.st xs).B - L.mix xs (fun j => sr2stBlockK (L.blk j)) -
      (if o then L.mix xs (fun j => sr2lnktsS (L.blk j)) else 0) := by
    rw [hstB, sr2lnktg_mix_sub' (L := L) (fun j => (L.blk j).s.B - sr2stBlockK (L.blk j))
      (fun j => if o then sr2lnktsS (L.blk j) else 0),
      sr2lnktg_mix_sub' (L := L) (fun j => (L.blk j).s.B) (fun j => sr2stBlockK (L.blk j))]
    congr 1
    split_ifs <;> simp [Sr2LaySpec.mix]
  have hmB : L.mix xs cq ≤ (L.mix xs Bm - (S.st xs).G) - sr2LSlack := by
    rw [hstG, ← sr2lnktg_mix_sub' (L := L), ← sr2lnktg_mix_sub hs]
    exact sr2lnktg_mix_le hlam fun j => by
      have := (sr2lnktg_cr hk hL nc j o).2.2.2.2; simp only [hcq, hBm]; linarith
  have hBm3 : L.mix xs Bm - (S.st xs).G ≤ 3 := by
    have hle : L.mix xs Bm ≤ L.mix xs (fun j => (L.blk j).s.B) := sr2lnktg_mix_le hlam fun j => by
      obtain ⟨pc, row, grouped, hr⟩ := sr2ln_blk_nested hk hL j
      obtain ⟨_, _, hoi, _, _, _, _, _, hoiS, _, _, _, hk0, _⟩ := sr2lnk_rates_ok hr (hL.blk j)
      have hK : sr2stBlockK (L.blk j) = row.k := by simp only [sr2stBlockK, hr]
      have hS : sr2lnktsS (L.blk j) = row.S := by simp only [sr2lnktsS, hr]
      simp only [hBm, hK, hS]
      split_ifs <;> linarith
    rw [← hstB] at hle
    linarith
  have hrB := sr2lnktg_rate hk hL hnc hη hηm hN hM hdom cq hc0 hcC _ hBm3 hmB _ hER
  have hmh : 0 ≤ (if o then L.mix xs (fun j => sr2lnktsH (L.blk j)) else 0) := by
    split_ifs
    · exact (sr2lnkts_mix_h hk hL hdom).1
    · exact le_rfl
  rw [← hBmix]
  constructor <;> linarith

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
# W16(d) nested kind: the name bits of a nested tuple (`ModSr2LayNestedKindTupJ`)

Nested item 3 (tuples), `cJ` part 1. Prefix `sr2lnktj`.

* `sr2lnktj_real_card`: `|Real| ≤ Σ_g t ks_g (fT + fS + oT + oS + us)`.
* `sr2lnktj_ns`: the name bits `NS = Real ∖ P ∖ Q`, the crossings `P ∖ Q` and any `E ⊆ Q ∩ Real`
  are disjoint parts of `Real`.
* `sr2lnktj_ns_sig`: on a listed tuple, `|NS| + Σσ ≤ Σ_g t ks_g W_g(o)`, with
  `W(o) = fS − bW + oS − oi + us` outside (full envelope) and `fS + oS + us` inside.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

section Gen

variable {ent : List IncFactor × ℕ} {Γ : Sr2lnklGeo ent} (Z : Sr2lnkdSplit Γ) (t : ℕ)
  (fp : (s g c : ℕ) → ℕ → Equiv.Perm (Fin (Γ.fT g + Γ.fS g)))

/-- **The real positions** are at most `Σ_g t ks_g (fT + fS + oT + oS + us)`. -/
theorem sr2lnktj_real_card :
    (Γ.nktReal t).card ≤ ∑ g ∈ range (sr2lnklG ent),
      t * Γ.ks g * (Γ.fT g + Γ.fS g + (Γ.oT g + Γ.oS g) + Γ.us g) := by
  have hsub : Γ.nktReal t ⊆ (range (sr2lnklG ent)).biUnion fun g => (range t).biUnion fun s =>
      (range (Γ.ks g)).biUnion fun c => (range 3).biUnion fun k =>
        (range (Γ.nktWd g k)).image (Γ.nktPos s g c k) := by
    intro p hp
    simp only [Sr2lnklGeo.nktReal, mem_filter, mem_range] at hp
    obtain ⟨-, hrb, hI⟩ := hp
    obtain ⟨hs, hg, hc⟩ := (Γ.nkt_rb_iff t p).1 hrb
    have hK : Γ.nktK p < 3 := Nat.mod_lt _ (by norm_num)
    simp only [mem_biUnion, mem_range, mem_image]
    exact ⟨_, hg, _, hs, _, hc, _, hK, _, hI, Γ.sr2lnktr_pos_eq p⟩
  refine (card_le_card hsub).trans (card_biUnion_le.trans (sum_le_sum fun g _ => ?_))
  refine card_biUnion_le.trans ?_
  have hk : ∀ s c, ((range 3).biUnion fun k =>
      (range (Γ.nktWd g k)).image (Γ.nktPos s g c k)).card ≤
      Γ.fT g + Γ.fS g + (Γ.oT g + Γ.oS g) + Γ.us g := by
    intro s c
    refine card_biUnion_le.trans ?_
    refine (sum_le_sum fun k _ => card_image_le).trans (le_of_eq ?_)
    simp [sum_range_succ, Sr2lnklGeo.nktWd]
  calc ∑ s ∈ range t, ((range (Γ.ks g)).biUnion fun c => (range 3).biUnion fun k =>
        (range (Γ.nktWd g k)).image (Γ.nktPos s g c k)).card
      ≤ ∑ s ∈ range t, ∑ c ∈ range (Γ.ks g), (Γ.fT g + Γ.fS g + (Γ.oT g + Γ.oS g) + Γ.us g) :=
        sum_le_sum fun s _ => card_biUnion_le.trans (sum_le_sum fun c _ => hk s c)
    _ = t * Γ.ks g * (Γ.fT g + Γ.fS g + (Γ.oT g + Γ.oS g) + Γ.us g) := by
      simp [mul_assoc]

/-- The full envelope is real. -/
theorem sr2lnktj_envF_real (κ : ℕ) : sr2lnktEnvF Z t fp κ ⊆ Γ.nktReal t := by
  intro p hp
  have hpos := sr2lnkte_pos Z t fp hp
  simp only [sr2lnktEnvF, sr2lnktIsE, mem_filter, Bool.and_eq_true] at hp
  obtain ⟨hlt, hrb, h⟩ := hp
  simp only [Sr2lnklGeo.nktReal, mem_filter]
  refine ⟨hlt, hrb, ?_⟩
  simp only [Sr2lnklGeo.nktWd]
  split_ifs at h ⊢ with h0 h1 h2 h3 <;> simp_all

/-- **Disjoint parts of the real positions**: `|NS| + |P ∖ Q| + |E| ≤ |Real|`. -/
theorem sr2lnktj_ns (P Q E : Finset ℕ) (hP : P ⊆ Γ.nktReal t) (hEQ : E ⊆ Q)
    (hER : E ⊆ Γ.nktReal t) :
    ((Γ.nktReal t \ P) \ Q).card + (P \ Q).card + E.card ≤ (Γ.nktReal t).card := by
  have d1 : Disjoint ((Γ.nktReal t \ P) \ Q) (P \ Q) := by
    rw [disjoint_left]; intro p h1 h2
    simp only [mem_sdiff] at h1 h2; exact h1.1.2 h2.1
  have d2 : Disjoint (((Γ.nktReal t \ P) \ Q) ∪ (P \ Q)) E := by
    rw [disjoint_left]; intro p h1 h2
    simp only [mem_union, mem_sdiff] at h1
    rcases h1 with h | h
    · exact h.2 (hEQ h2)
    · exact h.2 (hEQ h2)
  rw [← card_union_of_disjoint d1, ← card_union_of_disjoint d2]
  refine card_le_card fun p hp => ?_
  simp only [mem_union, mem_sdiff] at hp
  rcases hp with (h | h) | h
  · exact h.1.1
  · exact hP h.1
  · exact hER h

end Gen

section Tup

variable {ent : List IncFactor × ℕ} {Γ : Sr2lnklGeo ent} (Z : Sr2lnkdSplit Γ) (t : ℕ)
  (fp : (s g c : ℕ) → ℕ → Equiv.Perm (Fin (Γ.fT g + Γ.fS g)))
  {numR numI numJ w nPv : ℕ} (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nPv)
  (F : Sr2lcFrame numR numJ nPv)

/-- The name-bit width of a copy of group `g`: outside `fS − bW + oS − oi + us`, inside
`fS + oS + us`. -/
def sr2lnktjW (o : Bool) (g : ℕ) : ℕ :=
  if o then Γ.fS g - Z.bW g + (Γ.oS g - Z.oi g) + Γ.us g else Γ.fS g + Γ.oS g + Γ.us g

/-- **Name bits and crossings of a listed tuple**: `|NS| + Σσ ≤ Σ_g t ks_g W_g(o)`. -/
theorem sr2lnktj_ns_sig (hb : ∀ g, Z.bW g ≤ Γ.fS g) (ho : ∀ g, Z.oi g ≤ Γ.oS g) {τ : ℕ}
    (hτ : τ < (sr2lnktTrips Γ t fp (sr2lnktYOf Z t fp) inst π F).length) :
    (sr2lnktNS Γ t fp (sr2lnktYOf Z t fp) (sr2lnktTr Γ t fp (sr2lnktYOf Z t fp) inst π F τ).1
        (sr2lnktTr Γ t fp (sr2lnktYOf Z t fp) inst π F τ).2.1
        (sr2lnktTr Γ t fp (sr2lnktYOf Z t fp) inst π F τ).2.2.1).card +
      (sr2lnktSig Γ t fp (sr2lnktYOf Z t fp) (sr2lnktTr Γ t fp (sr2lnktYOf Z t fp) inst π F τ).1
        (sr2lnktTr Γ t fp (sr2lnktYOf Z t fp) inst π F τ).2.1
        (sr2lnktTr Γ t fp (sr2lnktYOf Z t fp) inst π F τ).2.2.1).sum ≤
      ∑ g ∈ range (sr2lnklG ent), t * Γ.ks g *
        sr2lnktjW Z (sr2lnktTr Γ t fp (sr2lnktYOf Z t fp) inst π F τ).1 g := by
  set Y := sr2lnktYOf Z t fp
  set b := (sr2lnktTr Γ t fp Y inst π F τ).1
  set l := (sr2lnktTr Γ t fp Y inst π F τ).2.1
  set κ := (sr2lnktTr Γ t fp Y inst π F τ).2.2.1
  -- `Σσ = |P ∖ Q|`
  have hsig : (sr2lnktSig Γ t fp Y b l κ).sum = (Γ.nktTgt fp t l \ sr2lnktQ Γ t fp Y b κ).card := by
    change ∑ g ∈ range (sr2lnklG ent), _ = _
    exact (sr2lnkbr_card_groups Γ _ fun p hp =>
      (sr2lnkbr_tgt_pos Γ fp (mem_sdiff.1 hp).1).1.2.1).symm
  have hPR := Γ.nkt_tgt_sub_real fp t l
  have hreal := sr2lnktj_real_card (Γ := Γ) t
  unfold sr2lnktNS
  rw [hsig]
  cases hbo : b with
  | false =>
    have hQ : sr2lnktQ Γ t fp Y false κ = Γ.nktTgt fp t κ := by simp [sr2lnktQ]
    rw [hQ] at *
    have h := sr2lnktj_ns t (Γ.nktTgt fp t l) (Γ.nktTgt fp t κ) (Γ.nktTgt fp t κ) hPR subset_rfl
      (Γ.nkt_tgt_sub_real fp t κ)
    rw [sr2lnkbr_tgt_card Γ fp t κ] at h
    unfold sr2lnkbrPc at h
    have e : ∑ g ∈ range (sr2lnklG ent), t * Γ.ks g *
        (Γ.fT g + Γ.fS g + (Γ.oT g + Γ.oS g) + Γ.us g) =
        ∑ g ∈ range (sr2lnklG ent), t * Γ.ks g * sr2lnktjW Z false g +
        ∑ j ∈ range (sr2lnklG ent), ∑ s ∈ range t, ∑ c ∈ range (Γ.ks j), (Γ.fT j + Γ.oT j) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun g _ => ?_
      simp only [sr2lnktjW, Bool.false_eq_true, ↓reduceIte, sum_const, card_range, smul_eq_mul]
      ring
    omega
  | true =>
    have hQ : sr2lnktQ Γ t fp Y true κ = Y.env κ := by simp [sr2lnktQ]
    rw [hQ] at *
    have hEQ : sr2lnktEnvF Z t fp κ ⊆ Y.env κ := subset_union_right
    have h := sr2lnktj_ns t (Γ.nktTgt fp t l) (Y.env κ) (sr2lnktEnvF Z t fp κ) hPR hEQ
      (sr2lnktj_envF_real Z t fp κ)
    rw [sr2lnkte_envF_card Z t fp hb ho κ] at h
    have e : ∑ g ∈ range (sr2lnklG ent), t * Γ.ks g *
        (Γ.fT g + Γ.fS g + (Γ.oT g + Γ.oS g) + Γ.us g) =
        ∑ g ∈ range (sr2lnklG ent), t * Γ.ks g * sr2lnktjW Z true g +
        ∑ j ∈ range (sr2lnklG ent), ∑ s ∈ range t, ∑ c ∈ range (Γ.ks j),
          (Γ.fT j + Z.bW j + (Γ.oT j + Z.oi j)) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun g _ => ?_
      simp only [sr2lnktjW, ↓reduceIte, sum_const, card_range, smul_eq_mul]
      have := hb g; have := ho g
      have e1 : Γ.fS g - Z.bW g + (Γ.oS g - Z.oi g) + Γ.us g + (Γ.fT g + Z.bW g + (Γ.oT g + Z.oi g))
          = Γ.fT g + Γ.fS g + (Γ.oT g + Γ.oS g) + Γ.us g := by omega
      rw [← e1]; ring
    omega

end Tup

/-! ## The real core of the `cJ` bound -/

/-- `N^{Σ/n} ≤ 8 · 2^Σ` once `Σ/n ≤ 3` (`n = log₂ N ≥ 1`). -/
theorem sr2lnktj_pow_sig {N Sg : ℕ} (hn1 : 1 ≤ Nat.log2 N) (h3 : (Sg : ℚ) / Nat.log2 N ≤ 3) :
    (N : ℝ) ^ ((((Sg : ℚ) / Nat.log2 N : ℚ)) : ℝ) ≤ 8 * (2 : ℝ) ^ Sg := by
  set n := Nat.log2 N
  have hN0 : N ≠ 0 := by intro h; simp [n, h] at hn1
  have hlt : N < 2 ^ (n + 1) := Nat.lt_log2_self
  have hy0 : (0 : ℝ) ≤ ((((Sg : ℚ) / n : ℚ)) : ℝ) := by positivity
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  calc (N : ℝ) ^ ((((Sg : ℚ) / n : ℚ)) : ℝ)
      ≤ ((2 : ℝ) ^ ((n : ℝ) + 1)) ^ ((((Sg : ℚ) / n : ℚ)) : ℝ) := by
        apply Real.rpow_le_rpow (Nat.cast_nonneg _) _ hy0
        rw [show ((n : ℝ) + 1) = ((n + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
        exact_mod_cast hlt.le
    _ = (2 : ℝ) ^ ((Sg : ℝ) + (Sg : ℝ) / n) := by
        rw [← Real.rpow_mul (by norm_num)]
        congr 1
        push_cast
        field_simp
    _ ≤ (2 : ℝ) ^ ((Sg : ℝ) + 3) := by
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        have : ((Sg : ℝ) / n) ≤ 3 := by
          have := (Rat.cast_le (K := ℝ)).2 h3; push_cast at this; exact this
        linarith
    _ = 8 * (2 : ℝ) ^ Sg := by
        rw [Real.rpow_add (by norm_num), Real.rpow_natCast]
        norm_num; ring

/-- **The real core**: `J 2^Σ ≤ 4 SL 2^E`, `SL ≤ N^a`, `2^E ≤ C N^b` give
`J ≤ 32 C N^{a + b − Σ/n}`. -/
theorem sr2lnktj_core {N J SL E Sg : ℕ} (hn1 : 1 ≤ Nat.log2 N)
    (h3 : (Sg : ℚ) / Nat.log2 N ≤ 3) {a b : ℚ} {C : ℝ}
    (hJ : J * 2 ^ Sg ≤ 4 * SL * 2 ^ E) (hSL : (SL : ℝ) ≤ (N : ℝ) ^ ((a : ℚ) : ℝ))
    (hE : ((2 ^ E : ℕ) : ℝ) ≤ C * (N : ℝ) ^ ((b : ℚ) : ℝ)) :
    (J : ℝ) ≤ 32 * C * (N : ℝ) ^ (((a + b - (Sg : ℚ) / Nat.log2 N : ℚ)) : ℝ) := by
  have hN0 : N ≠ 0 := by intro h; simp [h] at hn1
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN0
  have hps := sr2lnktj_pow_sig hn1 h3
  have h2 : (0 : ℝ) < (2 : ℝ) ^ Sg := by positivity
  have hJ' : (J : ℝ) * 2 ^ Sg ≤ 4 * SL * 2 ^ E := by exact_mod_cast hJ
  have hE' : (2 : ℝ) ^ E ≤ C * (N : ℝ) ^ ((b : ℚ) : ℝ) := by exact_mod_cast hE
  have hC : 0 ≤ C := by
    have : (0 : ℝ) < (2 : ℝ) ^ E := by positivity
    have : (0 : ℝ) < (N : ℝ) ^ ((b : ℚ) : ℝ) := by positivity
    nlinarith
  set y := ((((Sg : ℚ) / Nat.log2 N : ℚ)) : ℝ)
  have hsplit : (N : ℝ) ^ (((a + b - (Sg : ℚ) / Nat.log2 N : ℚ)) : ℝ) * (N : ℝ) ^ y =
      (N : ℝ) ^ ((a : ℚ) : ℝ) * (N : ℝ) ^ ((b : ℚ) : ℝ) := by
    rw [← Real.rpow_add hN, ← Real.rpow_add hN]; congr 1; simp only [y]; push_cast; ring
  have hy : (0 : ℝ) < (N : ℝ) ^ y := by positivity
  have hX : 0 ≤ (N : ℝ) ^ (((a + b - (Sg : ℚ) / Nat.log2 N : ℚ)) : ℝ) := by positivity
  -- J 2^Σ ≤ 4 C N^{a+b}
  have h1 : (J : ℝ) * 2 ^ Sg ≤ 4 * C * ((N : ℝ) ^ ((a : ℚ) : ℝ) * (N : ℝ) ^ ((b : ℚ) : ℝ)) := by
    calc (J : ℝ) * 2 ^ Sg ≤ 4 * SL * 2 ^ E := hJ'
      _ ≤ 4 * (N : ℝ) ^ ((a : ℚ) : ℝ) * (C * (N : ℝ) ^ ((b : ℚ) : ℝ)) := by
        apply mul_le_mul (by linarith) hE' (by positivity) (by positivity)
      _ = _ := by ring
  rw [← hsplit] at h1
  -- N^y ≤ 8 2^Σ
  have h2' : (J : ℝ) * (N : ℝ) ^ y ≤ (J : ℝ) * (8 * 2 ^ Sg) :=
    mul_le_mul_of_nonneg_left hps (Nat.cast_nonneg _)
  have h3' : (J : ℝ) * (N : ℝ) ^ y ≤
      (32 * C * (N : ℝ) ^ (((a + b - (Sg : ℚ) / Nat.log2 N : ℚ)) : ℝ)) * (N : ℝ) ^ y := by
    nlinarith
  exact le_of_mul_le_mul_right h3' hy

/-! ## The name-bit rate of a block type -/

/-- The name-bit rate of a nested type: `B − w − k − (o ? S : 0)`. -/
def sr2lnktjC (o : Bool) (b : Sr2Block) : ℚ :=
  b.s.B - b.w - sr2stBlockK b - (if o then sr2lnktsS b else 0)

/-- **Facts of the name-bit rate**: positions `b′ c`, `0 ≤ c ≤ B − w`. -/
theorem sr2lnktj_c {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .nested)
    (hL : Sr2LaySpecOK S L) (nc : ℕ) (j : Fin L.nb) (o : Bool) :
    ((((if o then (sr2lnksPos L nc j).f + (sr2lnksPos L nc j).of + (sr2lnksPos L nc j).U else
        (sr2lnksPos L nc j).b + (sr2lnksPos L nc j).f + (sr2lnksPos L nc j).oi +
          (sr2lnksPos L nc j).of + (sr2lnksPos L nc j).U) : ℕ) : ℚ) =
        sr2lnkBp L nc * sr2lnktjC o (L.blk j)) ∧
      0 ≤ sr2lnktjC o (L.blk j) ∧ sr2lnktjC o (L.blk j) ≤ (L.blk j).s.B - (L.blk j).w := by
  obtain ⟨pc, row, grouped, hr⟩ := sr2ln_blk_nested hk hL j
  have hb := hL.blk j
  obtain ⟨hm, hf, hoi, hof, _, _, _, _, hoiS, hno, hG0, hGw, hk0, hroom⟩ := sr2lnk_rates_ok hr hb
  have hP : sr2lnksPos L nc j = sr2lnkPosOf L nc j := by simp [sr2lnksPos, j.isLt]
  have hPr : sr2lnkPosOf L nc j = sr2lnkPosRow L nc (L.blk j).s (L.blk j).w row := by
    simp only [sr2lnkPosOf, hr]
  obtain ⟨-, hpool, -⟩ := sr2lnkPos_eqs nc hr hb
  have hK : sr2stBlockK (L.blk j) = row.k := by simp only [sr2stBlockK, hr]
  have hS : sr2lnktsS (L.blk j) = row.S := by simp only [sr2lnktsS, hr]
  have mem : ∀ q ∈ [row.k, row.S, row.chunks.1], q ∈ sr2lnkRatesOf (L.blk j) := by
    intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    simp only [sr2lnkRatesOf, hr, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
    rcases hq with h | h | h <;> subst h <;> simp
  have c := fun q hq hq0 => sr2lnkP_cast L nc j (q := q) (mem q hq) hq0
  have ck := c row.k (by simp) hk0
  have cS := c row.S (by simp) (by linarith)
  have coi := c row.chunks.1 (by simp) hoi
  have hSoi : sr2lnkP L nc row.chunks.1 ≤ sr2lnkP L nc row.S := sr2lnkP_mono L nc hoiS
  rw [← hP] at hpool
  have ek : (((sr2lnksPos L nc j).k : ℕ) : ℚ) = sr2lnkBp L nc * row.k := by rw [hP, hPr]; exact ck
  have eb : (((sr2lnksPos L nc j).b : ℕ) : ℚ) = sr2lnkBp L nc * (row.S - row.chunks.1) := by
    rw [hP, hPr]; simp only [sr2lnkPosRow]; push_cast [Nat.cast_sub hSoi]; rw [cS, coi]; ring
  have eoi : (((sr2lnksPos L nc j).oi : ℕ) : ℚ) = sr2lnkBp L nc * row.chunks.1 := by
    rw [hP, hPr]; exact coi
  have hσ : (0 : ℚ) < sr2LSlack := sr2LSlack_pos
  unfold sr2lnktjC
  rw [hK, hS]
  push_cast at hpool
  cases o
  · simp only [Bool.false_eq_true, ↓reduceIte, sub_zero]
    refine ⟨?_, by linarith, by linarith⟩
    push_cast; linear_combination hpool - ek
  · simp only [↓reduceIte]
    refine ⟨?_, by linarith, by linarith⟩
    push_cast; linear_combination hpool - ek - eb - eoi

/-- The absorption threshold of `cJ`. -/
noncomputable def sr2lnktjMJ (L : Sr2LaySpec) (nc : ℕ) (η : ℚ) : ℝ :=
  32 * sr2lnkwCg (sr2lnkwPr L) nc η * (2 : ℝ) ^ (5 + (sr2lnkwKeta L : ℝ) * (η : ℝ) + 1)

/-- **`cJ` of a nested tuple** on an instance. -/
theorem sr2lnktj_cJ {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .nested)
    (hL : Sr2LaySpecOK S L) (hset : Sr2StepSetup S L) (hF : Sr2StepFBound S) {nc : ℕ}
    (hnc : 0 < nc) {η : ℚ} (hη : 0 < η) (hηm : η ≤ sr2lnkEmax L) {N : ℕ}
    (hN : 2 ^ (sr2lnkK L * sr2lnkBp L nc) ≤ N) (hM : 2 ^ sr2lnktrM L nc ≤ N) {es : List ℕ}
    (hdom : S.dom (es.map (srExchRate N))) (om : Sr2lnkxOm L nc) (hom : Sr2lnkxOmOK L nc om)
    {rad : ℕ} (φ : Fin ((sr2lnkdSplitOf L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) η N es om).nd (sr2lnksT L nc η N es)) → Fin rad)
    {numR numI numJ w nPv : ℕ} (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nPv)
    (F : Sr2lcFrame numR numJ nPv) (rd : Sr2lcRd numI w) {nP SLOTS : ℕ}
    (hPv : nPv = (sr2lnksGeo L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) η N es om).PA (sr2lnksT L nc η N es)) (hPA : 0 < (sr2lnksGeo L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) η N es om).PA (sr2lnksT L nc η N es)) (hJ : numJ ≤ nP * SLOTS) (hS0 : 0 < SLOTS)
    (hSL : SLOTS ≤ srExpSizeExact N (S.w (es.map (srExchRate N)) -
      (S.st (es.map (srExchRate N))).G + η))
    (hbig : sr2lnktjMJ L nc η ≤ (N : ℝ) ^ ((η : ℚ) : ℝ)) (ξ : ℕ → ZMod (2 ^ w))
    {c : Sr2Tup numR numJ w nP}
    (hc : c ∈ sr2ltmTups inst π F rd ξ (sr2lnktLab (sr2lnksGeo L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) η N es om) (sr2lnksT L nc η N es) ((sr2lnkdSplitOf L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) η N es om).fp (sr2lnksT L nc η N es) φ) (sr2lnktYOf (sr2lnkdSplitOf L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) η N es om) (sr2lnksT L nc η N es) ((sr2lnkdSplitOf L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) η N es om).fp (sr2lnksT L nc η N es) φ)) inst π F 0 (L.np - 1) nP) nP) :
    c.cJ ≤ srExpSizeExact N ((sr2stChild S L N es c.sig c.pop false).B -
      (sr2stChild S L N es c.sig c.pop false).G + sr2LSlack / 4 + sr2lnkwKeta L * η) := by
  have hGB := (sr2lnktg_child_G hk hL hset hF hnc hη hηm hN hM hdom om hom φ inst π F rd ξ hc).1
  obtain ⟨τ, hτ, rfl⟩ := sr2ltm_mem inst π F rd ξ _ hc
  set o := (sr2lnktTr (sr2lnksGeo L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) η N es om) (sr2lnksT L nc η N es) ((sr2lnkdSplitOf L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) η N es om).fp (sr2lnksT L nc η N es) φ) (sr2lnktYOf (sr2lnkdSplitOf L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) η N es om) (sr2lnksT L nc η N es) ((sr2lnkdSplitOf L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) η N es om).fp (sr2lnksT L nc η N es) φ)) inst π F τ).1 with ho
  have hpop : (sr2ltmTup inst π F rd ξ (sr2lnktLab (sr2lnksGeo L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) η N es om) (sr2lnksT L nc η N es) ((sr2lnkdSplitOf L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) η N es om).fp (sr2lnksT L nc η N es) φ) (sr2lnktYOf (sr2lnkdSplitOf L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) η N es om) (sr2lnksT L nc η N es) ((sr2lnkdSplitOf L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) η N es om).fp (sr2lnksT L nc η N es) φ)) inst π F 0 (L.np - 1) nP) nP τ).pop =
      if o then L.np - 1 else 0 := rfl
  set σs := (sr2ltmTup inst π F rd ξ (sr2lnktLab (sr2lnksGeo L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) η N es om) (sr2lnksT L nc η N es) ((sr2lnkdSplitOf L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) η N es om).fp (sr2lnksT L nc η N es) φ) (sr2lnktYOf (sr2lnkdSplitOf L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) η N es om) (sr2lnksT L nc η N es) ((sr2lnkdSplitOf L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) η N es om).fp (sr2lnksT L nc η N es) φ)) inst π F 0 (L.np - 1) nP) nP τ).sig
  have hσs : σs = sr2lnktSig (sr2lnksGeo L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) η N es om) (sr2lnksT L nc η N es) ((sr2lnkdSplitOf L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) η N es om).fp (sr2lnksT L nc η N es) φ) (sr2lnktYOf (sr2lnkdSplitOf L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) η N es om) (sr2lnksT L nc η N es) ((sr2lnkdSplitOf L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) η N es om).fp (sr2lnksT L nc η N es) φ)) o (sr2lnktTr (sr2lnksGeo L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) η N es om) (sr2lnksT L nc η N es) ((sr2lnkdSplitOf L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) η N es om).fp (sr2lnksT L nc η N es) φ) (sr2lnktYOf (sr2lnkdSplitOf L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) η N es om) (sr2lnksT L nc η N es) ((sr2lnkdSplitOf L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) η N es om).fp (sr2lnksT L nc η N es) φ)) inst π F τ).2.1
      (sr2lnktTr (sr2lnksGeo L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) η N es om) (sr2lnksT L nc η N es) ((sr2lnkdSplitOf L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) η N es om).fp (sr2lnksT L nc η N es) φ) (sr2lnktYOf (sr2lnkdSplitOf L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) η N es om) (sr2lnksT L nc η N es) ((sr2lnkdSplitOf L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) η N es om).fp (sr2lnksT L nc η N es) φ)) inst π F τ).2.2.1 := rfl
  have hcJ : (sr2ltmTup inst π F rd ξ (sr2lnktLab (sr2lnksGeo L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) η N es om) (sr2lnksT L nc η N es) ((sr2lnkdSplitOf L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) η N es om).fp (sr2lnksT L nc η N es) φ) (sr2lnktYOf (sr2lnkdSplitOf L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) η N es om) (sr2lnksT L nc η N es) ((sr2lnkdSplitOf L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) η N es om).fp (sr2lnksT L nc η N es) φ)) inst π F 0 (L.np - 1) nP) nP τ).cJ =
      sr2lvgSL numJ nP * (sr2lnktAO (sr2lnksGeo L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) η N es om) (sr2lnksT L nc η N es) nPv * 2 ^ (sr2lnktNS (sr2lnksGeo L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) η N es om) (sr2lnksT L nc η N es) ((sr2lnkdSplitOf L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) η N es om).fp (sr2lnksT L nc η N es) φ) (sr2lnktYOf (sr2lnkdSplitOf L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) η N es om) (sr2lnksT L nc η N es) ((sr2lnkdSplitOf L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) η N es om).fp (sr2lnksT L nc η N es) φ)) o
        (sr2lnktTr (sr2lnksGeo L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) η N es om) (sr2lnksT L nc η N es) ((sr2lnkdSplitOf L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) η N es om).fp (sr2lnksT L nc η N es) φ) (sr2lnktYOf (sr2lnkdSplitOf L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) η N es om) (sr2lnksT L nc η N es) ((sr2lnkdSplitOf L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) η N es om).fp (sr2lnksT L nc η N es) φ)) inst π F τ).2.1 (sr2lnktTr (sr2lnksGeo L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) η N es om) (sr2lnksT L nc η N es) ((sr2lnkdSplitOf L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) η N es om).fp (sr2lnksT L nc η N es) φ) (sr2lnktYOf (sr2lnkdSplitOf L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) η N es om) (sr2lnksT L nc η N es) ((sr2lnkdSplitOf L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) η N es om).fp (sr2lnksT L nc η N es) φ)) inst π F τ).2.2.1).card) := rfl
  rw [hpop] at hGB ⊢
  rw [hcJ]
  obtain ⟨-, -, hB', hG', -⟩ := sr2lnkts_child (S := S) hk hL N es σs o
  rw [hB', hG'] at hGB ⊢
  -- counts
  have hb : ∀ g, (sr2lnkdSplitOf L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) η N es om).bW g ≤ (sr2lnksGeo L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) η N es om).fS g := fun g => by
    show (sr2lnksPos L nc g).b ≤ (sr2lnksPos L nc g).b + (sr2lnksPos L nc g).f; omega
  have hoo : ∀ g, (sr2lnkdSplitOf L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) η N es om).oi g ≤ (sr2lnksGeo L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) η N es om).oS g := fun g => by
    show (sr2lnksPos L nc g).oi ≤ (sr2lnksPos L nc g).oi + (sr2lnksPos L nc g).of; omega
  have hNS := sr2lnktj_ns_sig (sr2lnkdSplitOf L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) η N es om) (sr2lnksT L nc η N es) ((sr2lnkdSplitOf L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) η N es om).fp (sr2lnksT L nc η N es) φ) inst π F hb hoo hτ
  rw [← hσs] at hNS
  have hW : ∀ g : Fin L.nb, sr2lnktjW (sr2lnkdSplitOf L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) η N es om) o g =
      (if o then (sr2lnksPos L nc g).f + (sr2lnksPos L nc g).of + (sr2lnksPos L nc g).U else
        (sr2lnksPos L nc g).b + (sr2lnksPos L nc g).f + (sr2lnksPos L nc g).oi +
          (sr2lnksPos L nc g).of + (sr2lnksPos L nc g).U) := fun g => by
    unfold sr2lnktjW
    cases o
    · show (sr2lnksPos L nc g).b + (sr2lnksPos L nc g).f + ((sr2lnksPos L nc g).oi +
        (sr2lnksPos L nc g).of) + (sr2lnksPos L nc g).U = _
      simp only [Bool.false_eq_true, ↓reduceIte]; omega
    · show (sr2lnksPos L nc g).b + (sr2lnksPos L nc g).f - (sr2lnksPos L nc g).b +
        ((sr2lnksPos L nc g).oi + (sr2lnksPos L nc g).of - (sr2lnksPos L nc g).oi) +
          (sr2lnksPos L nc g).U = _
      simp only [↓reduceIte]; omega
  set E := (sr2lnksT L nc η N es) * ∑ j : Fin L.nb, sr2lnksKs L nc η N es j * sr2lnktjW (sr2lnkdSplitOf L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) η N es om) o j with hEd
  have hNSE : (sr2lnktNS (sr2lnksGeo L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) η N es om) (sr2lnksT L nc η N es) ((sr2lnkdSplitOf L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) η N es om).fp (sr2lnksT L nc η N es) φ) (sr2lnktYOf (sr2lnkdSplitOf L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) η N es om) (sr2lnksT L nc η N es) ((sr2lnkdSplitOf L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) η N es om).fp (sr2lnksT L nc η N es) φ)) o (sr2lnktTr (sr2lnksGeo L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) η N es om) (sr2lnksT L nc η N es) ((sr2lnkdSplitOf L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) η N es om).fp (sr2lnksT L nc η N es) φ) (sr2lnktYOf (sr2lnkdSplitOf L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) η N es om) (sr2lnksT L nc η N es) ((sr2lnkdSplitOf L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) η N es om).fp (sr2lnksT L nc η N es) φ)) inst π F τ).2.1
      (sr2lnktTr (sr2lnksGeo L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) η N es om) (sr2lnksT L nc η N es) ((sr2lnkdSplitOf L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) η N es om).fp (sr2lnksT L nc η N es) φ) (sr2lnktYOf (sr2lnkdSplitOf L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) η N es om) (sr2lnksT L nc η N es) ((sr2lnkdSplitOf L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) η N es om).fp (sr2lnksT L nc η N es) φ)) inst π F τ).2.2.1).card + σs.sum ≤ E := by
    refine hNS.trans (le_of_eq ?_)
    rw [hEd, sr2lnks_G, sr2lnks_geo_ks, ← sr2lnks_sum_range (sr2lnksKs L nc η N es)
      (fun g => sr2lnktjW (sr2lnkdSplitOf L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) η N es om) o g), Finset.mul_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    ring
  set cq : Fin L.nb → ℚ := fun j => sr2lnktjC o (L.blk j) with hcq
  have hc0 : ∀ j, 0 ≤ cq j := fun j => (sr2lnktj_c hk hL nc j o).2.1
  have hcP : ∀ j, cq j ≤ sr2lnkwPr L j := fun j => (sr2lnktj_c hk hL nc j o).2.2
  have hER : (E : ℝ) = (sr2lnkBp L nc : ℝ) * (((sr2lnksT L nc η N es) : ℝ) *
      ∑ j, ((sr2lnksKs L nc η N es j : ℕ) : ℝ) * ((cq j : ℚ) : ℝ)) := by
    rw [hEd]; push_cast
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have e := (sr2lnktj_c hk hL nc j o).1
    rw [← hW j] at e
    have e' : ((sr2lnktjW (sr2lnkdSplitOf L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) η N es om) o j : ℕ) : ℝ) = (sr2lnkBp L nc : ℝ) * ((cq j : ℚ) : ℝ) := by
      have := congrArg (Rat.cast (K := ℝ)) e
      rw [Rat.cast_mul, Rat.cast_natCast, Rat.cast_natCast] at this; exact this
    rw [e']; ring
  -- `Sa c ≤ Sa Pr`, `K`, `Kg`, `Cg`
  have hSa : sr2lnkwSa cq ≤ sr2lnkwSa (sr2lnkwPr L) := by
    unfold sr2lnkwSa
    refine Finset.sum_le_sum fun j _ => ?_
    rw [abs_of_nonneg (by exact_mod_cast hc0 j)]
    exact ((Rat.cast_le (K := ℝ)).2 (hcP j)).trans (le_abs_self _)
  have hSa0 : 0 ≤ sr2lnkwSa cq := by unfold sr2lnkwSa; positivity
  have hσR : (0 : ℝ) < (sr2LSlack : ℝ) := by sr2_slack
  have hKR : (0 : ℝ) < (sr2lnkK L : ℝ) := by exact_mod_cast sr2lnkK_pos L
  have hKc : sr2lnkwSa cq / (sr2lnkK L : ℝ) ≤ (sr2LSlack : ℝ) / 4 := by
    have hKge := sr2lnk_K_ge_all L
    have h1 : sr2lnkwSa (sr2lnkwPr L) = ∑ j, |(((L.blk j).s.B - (L.blk j).w : ℚ) : ℝ)| := rfl
    have hcost : (0 : ℝ) ≤ ∑ j, |sr2lnkCost L j| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hout : (0 : ℝ) ≤ ∑ j, |((sr2lnkOuterRate (L.blk j) : ℚ) : ℝ)| :=
      Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hkk : (0 : ℝ) ≤ ∑ j, |((sr2stBlockK (L.blk j) : ℚ) : ℝ)| :=
      Finset.sum_nonneg fun _ _ => abs_nonneg _
    rw [div_le_iff₀ hKR]
    rw [div_le_iff₀ hσR] at hKge
    nlinarith
  have hδ : (0 : ℝ) < ((sr2lnksDel L : ℚ) : ℝ) := by exact_mod_cast sr2lnksDel_pos hk hL
  have hKg : sr2lnkwKg cq ≤ sr2lnkwKg (sr2lnkwPr L) := by
    unfold sr2lnkwKg
    exact Nat.ceil_mono (div_le_div_of_nonneg_right (by linarith) hδ.le)
  have hCg : sr2lnkwCg cq nc η ≤ sr2lnkwCg (sr2lnkwPr L) nc η := by
    unfold sr2lnkwCg
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have h1 : (0 : ℝ) ≤ (sr2lnkBp L nc : ℝ) * (1 + L.nb) := by positivity
    have h2 : (0 : ℝ) ≤ 1 + (η : ℝ) / ((sr2lnksDel L : ℚ) : ℝ) := by
      have : (0 : ℝ) ≤ (η : ℝ) := by exact_mod_cast hη.le
      positivity
    nlinarith [mul_le_mul_of_nonneg_left hSa h1, mul_le_mul_of_nonneg_left hSa h2]
  have hgp := sr2lnkw_group_pow hk hL hnc hη.le hN hdom cq hc0 hKc E hER
  rw [sr2lcPow, pow_zero, mul_one] at hgp
  -- the state
  set xs := es.map (srExchRate N) with hxs
  have hlam := hL.lam_nonneg xs hdom
  have hs := hL.lam_sum xs hdom
  obtain ⟨_, _, _, hinv⟩ := hset xs hdom
  have hFx := hF xs hdom
  unfold sr2fsF at hFx
  have := hinv.A_gt; have := hinv.B_gt; have := hinv.RG; have := hinv.G_lt; have := hinv.w_lt
  have hG0 := hinv.G_nonneg
  have hσ : (0 : ℚ) < sr2LSlack := sr2LSlack_pos
  have hB3 : (S.st xs).B ≤ 3 := by linarith
  have hmk : 0 ≤ L.mix xs (fun j => sr2stBlockK (L.blk j)) :=
    Finset.sum_nonneg fun j _ => mul_nonneg (hlam j) (by
      obtain ⟨pc, row, grouped, hr⟩ := sr2ln_blk_nested hk hL j
      have := (sr2lnk_rates_ok hr (hL.blk j)).2.2.2.2.2.2.2.2.2.2.2.2.1
      simp only [sr2stBlockK, hr]; exact this)
  have hmS : 0 ≤ (if o then L.mix xs (fun j => sr2lnktsS (L.blk j)) else 0) := by
    split_ifs
    · exact Finset.sum_nonneg fun j _ => mul_nonneg (hlam j) (by
        obtain ⟨pc, row, grouped, hr⟩ := sr2ln_blk_nested hk hL j
        obtain ⟨_, _, hoi, _, _, _, _, _, hoiS, _⟩ := sr2lnk_rates_ok hr (hL.blk j)
        simp only [sr2lnktsS, hr]; linarith)
    · exact le_rfl
  set n := Nat.log2 N with hn
  have hN0 : N ≠ 0 := by have := Nat.one_le_two_pow (n := sr2lnkK L * sr2lnkBp L nc); omega
  have hN1 : 1 ≤ N := Nat.one_le_iff_ne_zero.2 hN0
  have hbp : 0 < sr2lnkBp L nc := Nat.mul_pos hnc (Nat.mul_pos (sr2lnkM_pos L) (sr2lnkQ_pos L))
  have hn1 : 1 ≤ n := le_trans (Nat.mul_pos (sr2lnkK_pos L) hbp) ((Nat.le_log2 hN0).mpr hN)
  have hrate : srExchRate N σs.sum = (σs.sum : ℚ) / n := by
    unfold srExchRate; rw [max_eq_right (by exact_mod_cast hn1)]
  rw [hrate] at hGB ⊢
  have h3 : (σs.sum : ℚ) / n ≤ 3 := by linarith
  -- the counting inequality
  have hSLn : sr2lvgSL numJ nP ≤ 2 * SLOTS := by
    unfold sr2lvgSL
    rcases Nat.eq_zero_or_pos nP with h0 | h0
    · subst h0
      have : numJ = 0 := by simpa using hJ
      subst this; simp; omega
    · have := Nat.div_le_of_le_mul hJ; omega
  have hAO : sr2lnktAO (sr2lnksGeo L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) η N es om) (sr2lnksT L nc η N es) nPv = 2 := by
    unfold sr2lnktAO; rw [hPv, Nat.div_self hPA]
  have hJc : sr2lvgSL numJ nP * (sr2lnktAO (sr2lnksGeo L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) η N es om) (sr2lnksT L nc η N es) nPv * 2 ^ (sr2lnktNS (sr2lnksGeo L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) η N es om) (sr2lnksT L nc η N es) ((sr2lnkdSplitOf L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) η N es om).fp (sr2lnksT L nc η N es) φ) (sr2lnktYOf (sr2lnkdSplitOf L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) η N es om) (sr2lnksT L nc η N es) ((sr2lnkdSplitOf L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) η N es om).fp (sr2lnksT L nc η N es) φ)) o
        (sr2lnktTr (sr2lnksGeo L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) η N es om) (sr2lnksT L nc η N es) ((sr2lnkdSplitOf L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) η N es om).fp (sr2lnksT L nc η N es) φ) (sr2lnktYOf (sr2lnkdSplitOf L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) η N es om) (sr2lnksT L nc η N es) ((sr2lnkdSplitOf L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) η N es om).fp (sr2lnksT L nc η N es) φ)) inst π F τ).2.1 (sr2lnktTr (sr2lnksGeo L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) η N es om) (sr2lnksT L nc η N es) ((sr2lnkdSplitOf L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) η N es om).fp (sr2lnksT L nc η N es) φ) (sr2lnktYOf (sr2lnkdSplitOf L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) η N es om) (sr2lnksT L nc η N es) ((sr2lnkdSplitOf L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) η N es om).fp (sr2lnksT L nc η N es) φ)) inst π F τ).2.2.1).card) *
        2 ^ σs.sum ≤ 4 * SLOTS * 2 ^ E := by
    rw [hAO, mul_assoc, mul_assoc, ← pow_add]
    calc sr2lvgSL numJ nP * (2 * 2 ^ (_ + σs.sum)) ≤ (2 * SLOTS) * (2 * 2 ^ E) :=
          Nat.mul_le_mul hSLn (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) hNSE))
      _ = 4 * SLOTS * 2 ^ E := by ring
  have hSLr : (SLOTS : ℝ) ≤ (N : ℝ) ^ (((S.w xs - (S.st xs).G + η : ℚ)) : ℝ) :=
    (Nat.cast_le.2 hSL).trans (srExpSizeExact_le_rpow hN1 (by linarith))
  have hcore := sr2lnktj_core hn1 h3 hJc hSLr hgp
  -- the exponent
  have hmixc : L.mix xs cq = (S.st xs).B - S.w xs - L.mix xs (fun j => sr2stBlockK (L.blk j)) -
      (if o then L.mix xs (fun j => sr2lnktsS (L.blk j)) else 0) := by
    have hstB : (S.st xs).B = L.mix xs (fun j => (L.blk j).s.B) := by rw [hL.st xs hdom]; rfl
    rw [hstB, hL.w xs hdom]
    simp only [hcq, sr2lnktjC]
    cases o
    · simp only [Bool.false_eq_true, ↓reduceIte, sub_zero]
      rw [sr2lnktg_mix_sub' (L := L), sr2lnktg_mix_sub' (L := L)]
    · simp only [↓reduceIte]
      rw [sr2lnktg_mix_sub' (L := L), sr2lnktg_mix_sub' (L := L), sr2lnktg_mix_sub' (L := L)]
  set x : ℚ := (S.st xs).B - L.mix xs (fun j => sr2stBlockK (L.blk j)) -
      (if o then L.mix xs (fun j => sr2lnktsS (L.blk j)) else 0) -
      ((S.st xs).G + (σs.sum : ℚ) / n) + sr2LSlack / 4 + (sr2lnkwKg (sr2lnkwPr L) + 1) * η with hx
  have hKgq : (sr2lnkwKg cq : ℚ) ≤ sr2lnkwKg (sr2lnkwPr L) := by exact_mod_cast hKg
  have hNx : (N : ℝ) ^ (((S.w xs - (S.st xs).G + η + (L.mix xs cq + sr2LSlack / 4 +
      sr2lnkwKg cq * η) - (σs.sum : ℚ) / n : ℚ)) : ℝ) ≤ (N : ℝ) ^ ((x : ℚ) : ℝ) := by
    apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN1)
    have : (S.w xs - (S.st xs).G + η + (L.mix xs cq + sr2LSlack / 4 + sr2lnkwKg cq * η) -
        (σs.sum : ℚ) / n : ℚ) ≤ x := by
      have hq : (sr2lnkwKg cq : ℚ) * η ≤ sr2lnkwKg (sr2lnkwPr L) * η :=
        mul_le_mul_of_nonneg_right hKgq hη.le
      rw [hx, hmixc]; linarith
    exact_mod_cast this
  have hCg0 := sr2lnkwCg_nonneg cq nc η
  have hX : ((sr2lvgSL numJ nP * (sr2lnktAO (sr2lnksGeo L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) η N es om) (sr2lnksT L nc η N es) nPv * 2 ^ (sr2lnktNS (sr2lnksGeo L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) η N es om) (sr2lnksT L nc η N es) ((sr2lnkdSplitOf L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) η N es om).fp (sr2lnksT L nc η N es) φ) (sr2lnktYOf (sr2lnkdSplitOf L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) η N es om) (sr2lnksT L nc η N es) ((sr2lnkdSplitOf L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) η N es om).fp (sr2lnksT L nc η N es) φ)) o
        (sr2lnktTr (sr2lnksGeo L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) η N es om) (sr2lnksT L nc η N es) ((sr2lnkdSplitOf L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) η N es om).fp (sr2lnksT L nc η N es) φ) (sr2lnktYOf (sr2lnkdSplitOf L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) η N es om) (sr2lnksT L nc η N es) ((sr2lnkdSplitOf L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) η N es om).fp (sr2lnksT L nc η N es) φ)) inst π F τ).2.1 (sr2lnktTr (sr2lnksGeo L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) η N es om) (sr2lnksT L nc η N es) ((sr2lnkdSplitOf L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) η N es om).fp (sr2lnksT L nc η N es) φ) (sr2lnktYOf (sr2lnkdSplitOf L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) η N es om) (sr2lnksT L nc η N es) ((sr2lnkdSplitOf L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) η N es om).fp (sr2lnksT L nc η N es) φ)) inst π F τ).2.2.1).card) :
        ℕ) : ℝ) ≤ (32 * sr2lnkwCg (sr2lnkwPr L) nc η) * (N : ℝ) ^ ((x : ℚ) : ℝ) := by
    refine hcore.trans ?_
    have h32 : 32 * sr2lnkwCg cq nc η ≤ 32 * sr2lnkwCg (sr2lnkwPr L) nc η := by linarith
    exact mul_le_mul h32 hNx (by positivity) (by linarith)
  have hx0 : 0 ≤ x := by
    rw [hx]
    have : (0 : ℚ) ≤ (sr2lnkwKg (sr2lnkwPr L) + 1) * η := by positivity
    linarith
  have hKe : (sr2lnkwKg (sr2lnkwPr L) : ℚ) + 9 ≤ sr2lnkwKeta L := by
    unfold sr2lnkwKeta; push_cast
    linarith [(Nat.cast_nonneg (sr2lnkzKq L) : (0 : ℚ) ≤ _),
      (Nat.cast_nonneg (sr2lnkwKk L) : (0 : ℚ) ≤ _)]
  have hp : ((sr2lnkwKg (sr2lnkwPr L) : ℚ) + 2) * η ≤ sr2lnkwKeta L * η :=
    mul_le_mul_of_nonneg_right (by linarith) hη.le
  have hC : (32 * sr2lnkwCg (sr2lnkwPr L) nc η) * (2 : ℝ) ^ (((x + η : ℚ) : ℝ) + 1) ≤
      (N : ℝ) ^ ((η : ℚ) : ℝ) := by
    refine le_trans ?_ hbig
    unfold sr2lnktjMJ
    apply mul_le_mul_of_nonneg_left _
      (by have := sr2lnkwCg_nonneg (sr2lnkwPr L) nc η; positivity)
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have hxη : x + η ≤ 5 + sr2lnkwKeta L * η := by
      rw [hx]; have : sr2LSlack / 4 ≤ (1 : ℚ) := by sr2_slack
      have h0 : (0 : ℚ) ≤ (σs.sum : ℚ) / n := by positivity
      linarith [hp]
    have : (((x + η : ℚ)) : ℝ) ≤ ((5 + sr2lnkwKeta L * η : ℚ) : ℝ) := by exact_mod_cast hxη
    push_cast at this ⊢
    linarith
  refine (sr2lnkts_absorb hN1 hx0 hη.le hX hC).trans (srExpSizeExact_mono N (by linarith) ?_)
  rw [hx]; linarith [hp]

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
# Nested kind RAM, wTups package: pair sums of the labelling (`ModSr2LayNestedKindRamTuAsSZ1a`)

Prefix `sr2lnkrtTuAsSZ`. Agent SZ1. Generic over the geometry `Γ`:
* `_pairs_len`: `|pairs| ≤ 2 m²` if `|tags| ≤ m`;
* `_tags_len`: `|tags| ≤ nTag` (by the tag enumeration `sr2lnkrtEdEn_lamOf_perm`);
* `_pair_sum`: for a function `G` of the pair `(b, λ, κ)`,
  `Σ_{τ < nT} G (pair τ) ≤ |pairs| · U` if `2^{|Q ∖ P|} G k ≤ U` for every pair `k`;
* `_Q_sub`, `_ZS_NS_le`, `_ZS_RS_le`: `ZS + RS ≤ |Real|`, `ZS + NS ≤ |Real|`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

section Gen

variable {ent : List IncFactor × ℕ} (Γ : Sr2lnklGeo ent) (t : ℕ)
  (fp : (s g c : ℕ) → ℕ → Equiv.Perm (Fin (Γ.fT g + Γ.fS g))) (Y : Sr2lnktFS Γ)

theorem sr2lnkrtTuAsSZ_pairs_len {m : ℕ} (hT : (sr2lnktTags Γ t).length ≤ m) :
    (sr2lnktPairs Γ t Y).length ≤ 2 * m ^ 2 := by
  unfold sr2lnktPairs
  rw [List.length_append, List.length_flatMap, List.length_flatMap]
  have h1 := List.sum_le_card_nsmul ((sr2lnktTags Γ t).map fun l =>
    (((sr2lnktTags Γ t).filter fun l' => Y.fam l' == Y.fam l && l' != l).map fun l' =>
      (false, l, l')).length) m (by
    simp only [List.mem_map]
    rintro _ ⟨l, -, rfl⟩
    rw [List.length_map]
    exact (List.length_filter_le _ _).trans hT)
  have h2 := List.sum_le_card_nsmul ((sr2lnktTags Γ t).map fun l =>
    ((((sr2lnktTags Γ t).map Y.fam).dedup.filter fun κ => κ != Y.fam l).map fun κ =>
      (true, l, κ)).length) m (by
    simp only [List.mem_map]
    rintro _ ⟨l, -, rfl⟩
    rw [List.length_map]
    refine (List.length_filter_le _ _).trans ((List.dedup_sublist _).length_le.trans ?_)
    rw [List.length_map]; exact hT)
  rw [List.length_map, smul_eq_mul] at h1 h2
  have h3 := Nat.mul_le_mul_right m hT
  nlinarith

theorem sr2lnkrtTuAsSZ_tags_len (Z : Sr2lnkdSplit Γ) :
    (sr2lnktTags Γ t).length = Z.nTag t := by
  have := (sr2lnkrtEdEn_lamOf_perm Γ t Z).length_eq
  simpa using this.symm

/-- `ZS ∪ RS = Q` and `ZS ∪ NS` are disjoint parts of the real positions. -/
theorem sr2lnkrtTuAsSZ_Q_real (hQ : ∀ b κ, sr2lnktQ Γ t fp Y b κ ⊆ Γ.nktReal t) (b : Bool) (l κ : ℕ) :
    (sr2lnktZS Γ t fp Y b l κ).card + (sr2lnktRS Γ t fp Y b l κ).card ≤ (Γ.nktReal t).card := by
  unfold sr2lnktZS sr2lnktRS
  rw [Finset.card_sdiff_add_card_inter]
  exact card_le_card (hQ b κ)

theorem sr2lnkrtTuAsSZ_ZS_NS (hQ : ∀ b κ, sr2lnktQ Γ t fp Y b κ ⊆ Γ.nktReal t) (b : Bool) (l κ : ℕ) :
    (sr2lnktZS Γ t fp Y b l κ).card + (sr2lnktNS Γ t fp Y b l κ).card ≤ (Γ.nktReal t).card := by
  have hd : Disjoint (sr2lnktZS Γ t fp Y b l κ) (sr2lnktNS Γ t fp Y b l κ) := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    unfold sr2lnktZS at h1
    unfold sr2lnktNS at h2
    exact (Finset.mem_sdiff.1 h2).2 (Finset.mem_sdiff.1 h1).1
  rw [← card_union_of_disjoint hd]
  refine card_le_card fun p hp => ?_
  rcases Finset.mem_union.1 hp with h | h
  · unfold sr2lnktZS at h
    exact hQ b κ (Finset.mem_sdiff.1 h).1
  · unfold sr2lnktNS at h
    exact (Finset.mem_sdiff.1 (Finset.mem_sdiff.1 h).1).1

end Gen


section Sum

variable {ent : List IncFactor × ℕ} (Γ : Sr2lnklGeo ent) (t : ℕ)
  (fp : (s g c : ℕ) → ℕ → Equiv.Perm (Fin (Γ.fT g + Γ.fS g))) (Y : Sr2lnktFS Γ)

/-- **Pair sums.** A sum over the tuples of a function of the pair `(b, λ, κ)` is at most
`|pairs| · U` if `2^{|Q ∖ P|} · G k ≤ U` for every pair. -/
theorem sr2lnkrtTuAsSZ_pair_sum {numR numI numJ w nP nPv : ℕ} (inst : SrListInst numR numI numJ w)
    (π : Fin numJ → Fin nPv) (G : Bool × ℕ × ℕ → ℕ) (U : ℕ)
    (hU : ∀ k ∈ sr2lnktPairs Γ t Y, 2 ^ (sr2lnktZS Γ t fp Y k.1 k.2.1 k.2.2).card * G k ≤ U) :
    ∑ τ ∈ range (sr2lnktTrips Γ t fp Y inst π
        (sr2lnkfFrame (Γ.addr t numR numJ nP nPv π fp) Γ.phis)).length,
      G ((sr2lnktTr Γ t fp Y inst π
          (sr2lnkfFrame (Γ.addr t numR numJ nP nPv π fp) Γ.phis) τ).1,
        (sr2lnktTr Γ t fp Y inst π
          (sr2lnkfFrame (Γ.addr t numR numJ nP nPv π fp) Γ.phis) τ).2.1,
        (sr2lnktTr Γ t fp Y inst π
          (sr2lnkfFrame (Γ.addr t numR numJ nP nPv π fp) Γ.phis) τ).2.2.1) ≤
      (sr2lnktPairs Γ t Y).length * U := by
  set F := sr2lnkfFrame (Γ.addr t numR numJ nP nPv π fp) Γ.phis
  set T := sr2lnktTrips Γ t fp Y inst π F with hT
  have hnd : T.Nodup := sr2lnkt_trips_nodup Γ t fp Y inst π F
  set f : Bool × ℕ × ℕ × ℕ → ℕ := fun e => G (e.1, e.2.1, e.2.2.1) with hf
  have h1 : ∑ τ ∈ range T.length, G ((sr2lnktTr Γ t fp Y inst π F τ).1,
      (sr2lnktTr Γ t fp Y inst π F τ).2.1, (sr2lnktTr Γ t fp Y inst π F τ).2.2.1) =
      ∑ e ∈ T.toFinset, f e := by
    rw [List.sum_toFinset _ hnd]
    have e1 : ∑ τ ∈ range T.length, G ((sr2lnktTr Γ t fp Y inst π F τ).1,
      (sr2lnktTr Γ t fp Y inst π F τ).2.1, (sr2lnktTr Γ t fp Y inst π F τ).2.2.1) =
        ∑ τ : Fin T.length, f (T.get τ) := by
      rw [← Fin.sum_univ_eq_sum_range (fun τ => G ((sr2lnktTr Γ t fp Y inst π F τ).1,
        (sr2lnktTr Γ t fp Y inst π F τ).2.1, (sr2lnktTr Γ t fp Y inst π F τ).2.2.1)) T.length]
      refine Finset.sum_congr rfl fun τ _ => ?_
      simp [hf, sr2lnktTr, ← hT, List.getD_eq_getElem?_getD]
    rw [e1]
    conv_rhs => rw [← List.ofFn_get T, List.map_ofFn]
    rw [List.sum_ofFn]
    rfl
  rw [h1]
  have hmaps : ∀ e ∈ T.toFinset, (e.1, e.2.1, e.2.2.1) ∈ (sr2lnktPairs Γ t Y).toFinset := by
    intro e he
    exact List.mem_toFinset.2 (sr2lnkt_trips_pr Γ t fp Y inst π (nP := nP) (List.mem_toFinset.1 he))
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  calc ∑ k ∈ (sr2lnktPairs Γ t Y).toFinset, ∑ e ∈ T.toFinset with (e.1, e.2.1, e.2.2.1) = k, f e
      ≤ ∑ k ∈ (sr2lnktPairs Γ t Y).toFinset, U := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hk' := hU k (List.mem_toFinset.1 hk)
        have hc : (T.toFinset.filter fun e => (e.1, e.2.1, e.2.2.1) = k).card ≤
            2 ^ (sr2lnktZS Γ t fp Y k.1 k.2.1 k.2.2).card := by
          have := sr2lnkt_trips_count Γ t fp Y inst π F k
          rw [List.countP_eq_length_filter] at this
          have e2 : (T.toFinset.filter fun e => (e.1, e.2.1, e.2.2.1) = k).card =
              (T.filter fun e => decide ((e.1, e.2.1, e.2.2.1) = k)).length := by
            rw [← List.toFinset_card_of_nodup (hnd.filter _)]
            congr 1
            ext e; simp
          rw [e2]; exact this
        calc ∑ e ∈ T.toFinset with (e.1, e.2.1, e.2.2.1) = k, f e
            = ∑ e ∈ T.toFinset with (e.1, e.2.1, e.2.2.1) = k, G k := by
              refine Finset.sum_congr rfl fun e he => ?_
              simp only [Finset.mem_filter] at he
              simp only [hf, he.2]
          _ = (T.toFinset.filter fun e => (e.1, e.2.1, e.2.2.1) = k).card * G k := by
              rw [Finset.sum_const, smul_eq_mul]
          _ ≤ 2 ^ (sr2lnktZS Γ t fp Y k.1 k.2.1 k.2.2).card * G k := Nat.mul_le_mul_right _ hc
          _ ≤ U := hk'
    _ = (sr2lnktPairs Γ t Y).toFinset.card * U := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ (sr2lnktPairs Γ t Y).length * U :=
        Nat.mul_le_mul_right _ (List.toFinset_card_le _)

end Sum


section Inst

variable {ent : List IncFactor × ℕ} {Γ : Sr2lnklGeo ent} (Z : Sr2lnkdSplit Γ) (t : ℕ)
  (fp : (s g c : ℕ) → ℕ → Equiv.Perm (Fin (Γ.fT g + Γ.fS g)))

/-- **The receiving envelope is real**, for the instance family structure. -/
theorem sr2lnkrtTuAsSZ_Q_real_inst (b : Bool) (κ : ℕ) :
    sr2lnktQ Γ t fp (sr2lnktYOf Z t fp) b κ ⊆ Γ.nktReal t := by
  unfold sr2lnktQ
  split_ifs
  · intro p hp
    simp only [sr2lnktYOf] at hp
    rcases Finset.mem_union.1 hp with h | h
    · obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.1 h
      exact Γ.nkt_tgt_sub_real fp t _ hi
    · exact sr2lnktj_envF_real Z t fp κ h
  · exact Γ.nkt_tgt_sub_real fp t κ

end Inst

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
# Nested kind RAM, wTups package: a calculus of `C · polylog · N^e` bounds (`ModSr2LayNestedKindRamTuAsSZ1e`)

Prefix `sr2lnkrtTuAsSZ`. Agent SZ1. `SZB N x C K e` says `x ≤ sr2lcPow C K N e = C (log N + 1)^K N^e` with `C ≥ 0`.
`_mul`, `_add`, `_mono`, `_nat`, `_of_le`, `_sub_K`: the closure properties used by the six size bounds.
-/

namespace APSPResearch.Modular.SharedRows

/-- `x ≤ C (log N + 1)^K N^e`, `C ≥ 0`. -/
def SZB (N : ℕ) (x C : ℝ) (K : ℕ) (e : ℚ) : Prop := 0 ≤ C ∧ x ≤ sr2lcPow C K N e

section Calc

variable {N : ℕ} (hN : 1 ≤ N)

include hN in
theorem SZB_log1 : (1 : ℝ) ≤ Real.log (N : ℝ) + 1 := by
  have : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN)
  linarith

include hN in
theorem SZB_mul {x y C D : ℝ} {K K' : ℕ} {e f : ℚ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h1 : SZB N x C K e) (h2 : SZB N y D K' f) : SZB N (x * y) (C * D) (K + K') (e + f) := by
  obtain ⟨hC, h1⟩ := h1
  obtain ⟨hD, h2⟩ := h2
  refine ⟨mul_nonneg hC hD, ?_⟩
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hl := SZB_log1 hN
  have e1 : sr2lcPow C K N e * sr2lcPow D K' N f = sr2lcPow (C * D) (K + K') N (e + f) := by
    unfold sr2lcPow
    push_cast
    rw [Real.rpow_add hN0, pow_add]
    ring
  rw [← e1]
  have h0 : 0 ≤ sr2lcPow C K N e := by
    unfold sr2lcPow
    have : (0 : ℝ) ≤ (Real.log N + 1) ^ K := by positivity
    positivity
  exact mul_le_mul h1 h2 hy h0

include hN in
theorem SZB_mono {x C : ℝ} {K K' : ℕ} {e f : ℚ} (h : SZB N x C K e) (hK : K ≤ K') (he : e ≤ f) :
    SZB N x C K' f := by
  obtain ⟨hC, h⟩ := h
  refine ⟨hC, h.trans ?_⟩
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hl := SZB_log1 hN
  unfold sr2lcPow
  have h1 : (Real.log N + 1) ^ K ≤ (Real.log N + 1) ^ K' := pow_le_pow_right₀ hl hK
  have h2 : (N : ℝ) ^ ((e : ℚ) : ℝ) ≤ (N : ℝ) ^ ((f : ℚ) : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN) (by exact_mod_cast he)
  have h3 : 0 ≤ (Real.log N + 1) ^ K := by positivity
  have h4 : 0 ≤ (N : ℝ) ^ ((e : ℚ) : ℝ) := by positivity
  calc C * (Real.log N + 1) ^ K * (N : ℝ) ^ ((e : ℚ) : ℝ)
      ≤ C * (Real.log N + 1) ^ K' * (N : ℝ) ^ ((e : ℚ) : ℝ) := by gcongr
    _ ≤ C * (Real.log N + 1) ^ K' * (N : ℝ) ^ ((f : ℚ) : ℝ) := by gcongr

theorem SZB_add {x y C D : ℝ} {K : ℕ} {e : ℚ} (h1 : SZB N x C K e) (h2 : SZB N y D K e) :
    SZB N (x + y) (C + D) K e := by
  obtain ⟨hC, h1⟩ := h1
  obtain ⟨hD, h2⟩ := h2
  refine ⟨add_nonneg hC hD, ?_⟩
  unfold sr2lcPow at h1 h2 ⊢
  nlinarith


theorem SZB_nat (c : ℕ) : SZB N (c : ℝ) c 0 0 := by
  refine ⟨Nat.cast_nonneg _, ?_⟩
  unfold sr2lcPow
  simp


end Calc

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
# Nested kind RAM, wTups package: the tight size bounds, abstract form (`ModSr2LayNestedKindRamTuAsSZ1`)

Prefix `sr2lnkrtTuAsSZ`. Agent SZ1.
-/

namespace APSPResearch.Modular.SharedRows

theorem SZB_const (N : ℕ) (c : ℝ) (hc : 0 ≤ c) : SZB N c c 0 0 := by
  refine ⟨hc, ?_⟩
  unfold sr2lcPow
  simp

theorem SZB_fin {N : ℕ} (hN : 1 ≤ N) {x C C' : ℝ} {K K' : ℕ} {e f : ℚ} (h : SZB N x C K e)
    (hC : C ≤ C') (hK : K ≤ K') (he : e ≤ f) : x ≤ sr2lcPow C' K' N f := by
  have h1 := (SZB_mono hN h hK he).2
  refine h1.trans ?_
  unfold sr2lcPow
  have : 0 ≤ (Real.log N + 1) ^ K' * (N : ℝ) ^ ((f : ℚ) : ℝ) := by
    have := SZB_log1 hN
    positivity
  nlinarith

theorem sr2lnkrtTuAsSZ_cle {M c : ℝ} (hM : 1 ≤ M) (hc0 : 0 ≤ c) (hc : c ≤ 24) {j : ℕ} (hj : j ≤ 6) :
    c * M ^ j ≤ 24 * M ^ 6 := by
  have h1 : M ^ j ≤ M ^ 6 := pow_le_pow_right₀ hM hj
  have h2 : 0 ≤ M ^ j := by positivity
  nlinarith [pow_pos (by linarith : (0:ℝ) < M) 6]

/-- * `totW_nI`, `totJ`, `nInv`, `nMK`: `k = 0`;
* `totW_nW`, `totN_nW` (`nW = 3 nB`): `k = 1` (the block count `nB` is polylog). -/
structure Sr2lnkrtTuSzTight (N : ℕ) (E : ℚ) (C : ℝ) (totW totN totJ nI nW nInv nMK : ℕ) : Prop where
  totW_nI : ((totW * nI : ℕ) : ℝ) ≤ sr2lcPow C 0 N E
  totW_nW : ((totW * nW : ℕ) : ℝ) ≤ sr2lcPow C 1 N E
  totN_nW : ((totN * nW : ℕ) : ℝ) ≤ sr2lcPow C 1 N E
  totJ : ((totJ : ℕ) : ℝ) ≤ sr2lcPow C 0 N E
  nInv : ((nInv : ℕ) : ℝ) ≤ sr2lcPow C 0 N E
  nMK : ((nMK : ℕ) : ℝ) ≤ sr2lcPow C 0 N E

/-- **`_of_atoms`**: the six bounds from the atom bounds. All atoms are bounded with the one natural constant `M`. -/
theorem sr2lnkrtTuAsSZ_tight_of_atoms {N : ℕ} (hN : 1 ≤ N) {M T PA PV SL nB totW totN totJ nI nInv nMK : ℕ}
    {a b c s E : ℚ} (hM : 1 ≤ M)
    (hT : SZB N T M 0 a) (hPA : SZB N PA M 0 b) (hPV : SZB N PV M 0 c) (hSL : SZB N SL M 0 s)
    (hnB : SZB N nB M 1 0) (hSL1 : 1 ≤ SL)
    (hW : totW ≤ 2 * T ^ 2 * (PA * (2 * PV))) (hNn : totN ≤ 2 * T ^ 2 * (PV * PA))
    (hJ : totJ ≤ 2 * T ^ 2 * ((2 * SL) * (2 * (PV * PA)))) (hI : nI ≤ T)
    (hInv : nInv ≤ (SL + 1) * PA) (hMK : nMK ≤ T)
    (f1 : 3 * a + b + c ≤ E) (f2 : 2 * a + b + c ≤ E) (f4 : 2 * a + s + c + b ≤ E)
    (f5 : s + b ≤ E) (f6 : a ≤ E) :
    Sr2lnkrtTuSzTight N E (24 * (M : ℝ) ^ 6) totW totN totJ nI (3 * nB) nInv nMK := by
  have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hM0 : (0 : ℝ) ≤ M := by linarith
  have t0 : (0 : ℝ) ≤ T := Nat.cast_nonneg _
  have pa0 : (0 : ℝ) ≤ PA := Nat.cast_nonneg _
  have pv0 : (0 : ℝ) ≤ PV := Nat.cast_nonneg _
  have s0 : (0 : ℝ) ≤ SL := Nat.cast_nonneg _
  have n0 : (0 : ℝ) ≤ nB := Nat.cast_nonneg _
  have hSL1' : (1 : ℝ) ≤ SL := by exact_mod_cast hSL1
  have hmul := fun {x y : ℝ} {C D : ℝ} {K K' : ℕ} {e f : ℚ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h1 : SZB N x C K e) (h2 : SZB N y D K' f) => SZB_mul hN hx hy h1 h2
  have c4 : SZB N (4 : ℝ) 4 0 0 := SZB_const N 4 (by norm_num)
  have c12 : SZB N (12 : ℝ) 12 0 0 := SZB_const N 12 (by norm_num)
  have c6 : SZB N (6 : ℝ) 6 0 0 := SZB_const N 6 (by norm_num)
  have c8 : SZB N (8 : ℝ) 8 0 0 := SZB_const N 8 (by norm_num)
  have c2 : SZB N (2 : ℝ) 2 0 0 := SZB_const N 2 (by norm_num)
  have hpp : SZB N ((PA : ℝ) * PV) _ _ _ := hmul pa0 pv0 hPA hPV
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- totW * nI
    have h0 : ((totW * nI : ℕ) : ℝ) ≤ 4 * ((T : ℝ) * ((T : ℝ) * ((T : ℝ) * ((PA : ℝ) * PV)))) := by
      calc ((totW * nI : ℕ) : ℝ) ≤ ((2 * T ^ 2 * (PA * (2 * PV)) * T : ℕ) : ℝ) := by
            exact_mod_cast Nat.mul_le_mul hW hI
        _ = _ := by push_cast; ring
    have h1 := hmul (by positivity) (by positivity) hT (hmul (by positivity) (by positivity) hT
      (hmul (by positivity) (by positivity) hT hpp))
    have h2 := hmul (by norm_num) (by positivity) c4 h1
    refine h0.trans (SZB_fin hN h2 ?_ (by norm_num) (by linarith))
    calc (4 : ℝ) * ((M : ℝ) * ((M : ℝ) * ((M : ℝ) * ((M : ℝ) * (M : ℝ))))) = 4 * (M : ℝ) ^ 5 := by ring
      _ ≤ _ := sr2lnkrtTuAsSZ_cle hM' (by norm_num) (by norm_num) (by norm_num)
  · -- totW * nW
    have h0 : ((totW * (3 * nB) : ℕ) : ℝ) ≤ 12 * ((T : ℝ) * ((T : ℝ) * ((PA : ℝ) * ((PV : ℝ) * nB)))) := by
      calc ((totW * (3 * nB) : ℕ) : ℝ) ≤ ((2 * T ^ 2 * (PA * (2 * PV)) * (3 * nB) : ℕ) : ℝ) := by
            exact_mod_cast Nat.mul_le_mul hW le_rfl
        _ = _ := by push_cast; ring
    have h1 := hmul (by positivity) (by positivity) hT (hmul (by positivity) (by positivity) hT
      (hmul (by positivity) (by positivity) hPA (hmul (by positivity) (by positivity) hPV hnB)))
    have h2 := hmul (by norm_num) (by positivity) c12 h1
    refine h0.trans (SZB_fin hN h2 ?_ (by norm_num) (by linarith))
    calc (12 : ℝ) * ((M : ℝ) * ((M : ℝ) * ((M : ℝ) * ((M : ℝ) * (M : ℝ))))) = 12 * (M : ℝ) ^ 5 := by ring
      _ ≤ _ := sr2lnkrtTuAsSZ_cle hM' (by norm_num) (by norm_num) (by norm_num)
  · -- totN * nW
    have h0 : ((totN * (3 * nB) : ℕ) : ℝ) ≤ 6 * ((T : ℝ) * ((T : ℝ) * ((PV : ℝ) * ((PA : ℝ) * nB)))) := by
      calc ((totN * (3 * nB) : ℕ) : ℝ) ≤ ((2 * T ^ 2 * (PV * PA) * (3 * nB) : ℕ) : ℝ) := by
            exact_mod_cast Nat.mul_le_mul hNn le_rfl
        _ = _ := by push_cast; ring
    have h1 := hmul (by positivity) (by positivity) hT (hmul (by positivity) (by positivity) hT
      (hmul (by positivity) (by positivity) hPV (hmul (by positivity) (by positivity) hPA hnB)))
    have h2 := hmul (by norm_num) (by positivity) c6 h1
    refine h0.trans (SZB_fin hN h2 ?_ (by norm_num) (by linarith))
    calc (6 : ℝ) * ((M : ℝ) * ((M : ℝ) * ((M : ℝ) * ((M : ℝ) * (M : ℝ))))) = 6 * (M : ℝ) ^ 5 := by ring
      _ ≤ _ := sr2lnkrtTuAsSZ_cle hM' (by norm_num) (by norm_num) (by norm_num)
  · -- totJ
    have h0 : ((totJ : ℕ) : ℝ) ≤ 8 * ((T : ℝ) * ((T : ℝ) * ((SL : ℝ) * ((PV : ℝ) * (PA : ℝ))))) := by
      calc ((totJ : ℕ) : ℝ) ≤ ((2 * T ^ 2 * ((2 * SL) * (2 * (PV * PA))) : ℕ) : ℝ) := by
            exact_mod_cast hJ
        _ = _ := by push_cast; ring
    have h1 := hmul (by positivity) (by positivity) hT (hmul (by positivity) (by positivity) hT
      (hmul (by positivity) (by positivity) hSL (hmul (by positivity) (by positivity) hPV hPA)))
    have h2 := hmul (by norm_num) (by positivity) c8 h1
    refine h0.trans (SZB_fin hN h2 ?_ (by norm_num) (by linarith))
    calc (8 : ℝ) * ((M : ℝ) * ((M : ℝ) * ((M : ℝ) * ((M : ℝ) * (M : ℝ))))) = 8 * (M : ℝ) ^ 5 := by ring
      _ ≤ _ := sr2lnkrtTuAsSZ_cle hM' (by norm_num) (by norm_num) (by norm_num)
  · -- nInv
    have h0 : ((nInv : ℕ) : ℝ) ≤ 2 * ((SL : ℝ) * (PA : ℝ)) := by
      calc ((nInv : ℕ) : ℝ) ≤ (((SL + 1) * PA : ℕ) : ℝ) := by exact_mod_cast hInv
        _ ≤ _ := by push_cast; nlinarith
    have h1 := hmul (by positivity) (by positivity) hSL hPA
    have h2 := hmul (by norm_num) (by positivity) c2 h1
    refine h0.trans (SZB_fin hN h2 ?_ (by norm_num) (by linarith))
    calc (2 : ℝ) * ((M : ℝ) * (M : ℝ)) = 2 * (M : ℝ) ^ 2 := by ring
      _ ≤ _ := sr2lnkrtTuAsSZ_cle hM' (by norm_num) (by norm_num) (by norm_num)
  · -- nMK
    have h0 : ((nMK : ℕ) : ℝ) ≤ T := by exact_mod_cast hMK
    refine h0.trans (SZB_fin hN hT ?_ (by norm_num) (by linarith))
    calc (M : ℝ) = 1 * (M : ℝ) ^ 1 := by ring
      _ ≤ _ := sr2lnkrtTuAsSZ_cle hM' (by norm_num) (by norm_num) (by norm_num)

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
# Nested kind RAM, wTups package: the real positions as powers of `N` (`ModSr2LayNestedKindRamTuAsSZ1b`)

Prefix `sr2lnkrtTuAsSZ`. Agent SZ1.
* `_real_le`: `2^{|Real|} ≤ PV t · PA t` (the real positions are the row word and the pool word minus the tag).
* `_PV_bound`: `PV t ≤ Cg(R) N^{R + σ/4 + Kg(R) η}`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

section Real

variable (L : Sr2LaySpec) (n nc : ℕ) (hcap : Sr2lnksCaps L n nc) (η : ℚ) (N : ℕ) (es : List ℕ)
  (om : (g : ℕ) → ℕ → Equiv.Perm (Fin (sr2lnksOT L nc g + sr2lnksOS L nc g)))

theorem sr2lnkrtTuAsSZ_real_le (t : ℕ) :
    2 ^ ((sr2lnksGeo L n nc hcap η N es om).nktReal t).card ≤
      (sr2lnksGeo L n nc hcap η N es om).PV t * (sr2lnksGeo L n nc hcap η N es om).PA t := by
  rw [sr2lnks_PV, sr2lnks_PA, ← pow_add]
  refine Nat.pow_le_pow_right two_pos ?_
  refine (sr2lnktj_real_card (Γ := sr2lnksGeo L n nc hcap η N es om) t).trans ?_
  have hG := sr2lnks_G L n nc η N es
  have e1 : ∑ g ∈ range (sr2lnklG (sr2lnksEnt L n nc η N es)),
      t * (sr2lnksGeo L n nc hcap η N es om).ks g * ((sr2lnksGeo L n nc hcap η N es om).fT g +
        (sr2lnksGeo L n nc hcap η N es om).fS g + ((sr2lnksGeo L n nc hcap η N es om).oT g +
        (sr2lnksGeo L n nc hcap η N es om).oS g) + (sr2lnksGeo L n nc hcap η N es om).us g) =
      t * ∑ g ∈ range (sr2lnklG (sr2lnksEnt L n nc η N es)),
        sr2lnklmKs (sr2lnksKs L nc η N es) g * (sr2lnksFT L nc g + sr2lnksFS L nc g +
          (sr2lnksOT L nc g + sr2lnksOS L nc g) + sr2lnksUS L nc g) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    show t * sr2lnklmKs (sr2lnksKs L nc η N es) g * (sr2lnksFT L nc g + sr2lnksFS L nc g +
          (sr2lnksOT L nc g + sr2lnksOS L nc g) + sr2lnksUS L nc g) = _
    ring
  rw [e1, hG, sr2lnks_sum_range (sr2lnksKs L nc η N es) (fun g => sr2lnksFT L nc g + sr2lnksFS L nc g +
          (sr2lnksOT L nc g + sr2lnksOS L nc g) + sr2lnksUS L nc g)]
  rw [← Nat.mul_add, ← Finset.sum_add_distrib]
  refine Nat.mul_le_mul_left _ (Finset.sum_le_sum fun j _ => ?_)
  rw [← Nat.mul_add]
  refine Nat.mul_le_mul_left _ ?_
  omega

end Real


/-- The row rates `R_j`. -/
def sr2lnkrtTuAsSZRr (L : Sr2LaySpec) : Fin L.nb → ℚ := fun j => (L.blk j).s.R

/-- **The row box is a power of `N`**: `PV t ≤ Cg(R) · N^{R + σ/4 + Kg(R) η}`. -/
theorem sr2lnkrtTuAsSZ_PV_bound {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .nested)
    (hL : Sr2LaySpecOK S L) {n nc : ℕ} (hcap : Sr2lnksCaps L n nc) (hnc : 0 < nc)
    {η : ℚ} (hη : 0 ≤ η) {N : ℕ} (hN : 2 ^ (sr2lnkK L * sr2lnkBp L nc) ≤ N) {es : List ℕ}
    (om : (g : ℕ) → ℕ → Equiv.Perm (Fin (sr2lnksOT L nc g + sr2lnksOS L nc g)))
    (hdom : S.dom (es.map (srExchRate N))) :
    (((sr2lnksGeo L n nc hcap η N es om).PV (sr2lnksT L nc η N es) : ℕ) : ℝ) ≤
      sr2lcPow (sr2lnkwCg (sr2lnkrtTuAsSZRr L) nc η) 0 N
        ((S.st (es.map (srExchRate N))).R + sr2LSlack / 4 +
          sr2lnkwKg (sr2lnkrtTuAsSZRr L) * η) := by
  have hc : ∀ j, 0 ≤ sr2lnkrtTuAsSZRr L j := fun j => by
    have := (sr2lnks_blk_rates hk hL j).1
    have hσ : (0 : ℚ) < sr2LSlack := sr2LSlack_pos
    simp only [sr2lnkrtTuAsSZRr]; linarith
  have hmix : L.mix (es.map (srExchRate N)) (sr2lnkrtTuAsSZRr L) =
      (S.st (es.map (srExchRate N))).R := by
    have hdom' : S.dom (sr2lnksXs N es) := hdom
    show _ = (S.st (sr2lnksXs N es)).R
    rw [hL.st _ hdom']
    rfl
  have hKc : sr2lnkwSa (sr2lnkrtTuAsSZRr L) / (sr2lnkK L : ℝ) ≤ (sr2LSlack : ℝ) / 4 := by
    have hσ : (0 : ℝ) < (sr2LSlack : ℝ) := by sr2_slack
    have hK : (0 : ℝ) < (sr2lnkK L : ℝ) := by exact_mod_cast sr2lnkK_pos L
    have h1 := sr2lnk_K_ge_R L
    have hc : (0 : ℝ) ≤ ∑ j, |sr2lnkCost L j| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hb : (0 : ℝ) ≤ ∑ j, |((sr2lnkOuterRate (L.blk j) : ℚ) : ℝ)| :=
      Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hk0 : (0 : ℝ) ≤ ∑ j, |((sr2stBlockK (L.blk j) : ℚ) : ℝ)| :=
      Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hp : (0 : ℝ) ≤ ∑ j, |(((L.blk j).s.B - (L.blk j).w : ℚ) : ℝ)| :=
      Finset.sum_nonneg fun _ _ => abs_nonneg _
    have e : sr2lnkwSa (sr2lnkrtTuAsSZRr L) = ∑ j, |(((L.blk j).s.R : ℚ) : ℝ)| := rfl
    have h2 := (div_le_iff₀ hσ).1 (by linarith : 4 * (∑ j, |sr2lnkCost L j| +
      ∑ j, |((sr2lnkOuterRate (L.blk j) : ℚ) : ℝ)| + ∑ j, |((sr2stBlockK (L.blk j) : ℚ) : ℝ)| +
      ∑ j, |(((L.blk j).s.B - (L.blk j).w : ℚ) : ℝ)| + ∑ j, |(((L.blk j).s.R : ℚ) : ℝ)|) /
        (sr2LSlack : ℝ) ≤ (sr2lnkK L : ℝ))
    rw [div_le_iff₀ hK, e]
    nlinarith
  rw [sr2lnks_PV, ← hmix]
  refine sr2lnkw_group_pow hk hL hnc hη hN hdom _ hc hKc _ ?_
  push_cast
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have := (sr2lnks_counts hk hL nc j).1
  have h' : ((sr2lnksFT L nc j : ℝ) + (sr2lnksOT L nc j : ℝ)) =
      (sr2lnkBp L nc : ℝ) * (((sr2lnkrtTuAsSZRr L j : ℚ)) : ℝ) := by
    simp only [sr2lnkrtTuAsSZRr]; exact_mod_cast this
  rw [h']; ring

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
# Nested kind RAM, wTups package: exponent arithmetic of the size bounds (`ModSr2LayNestedKindRamTuAsSZ1d`)

Prefix `sr2lnkrtTuAsSZ`. Agent SZ1. Rational facts at one `xs = es.map (srExchRate N)`:
* `_eta_small`: for `0 < η ≤ sr2lnkEmax L`: `Kk · η ≤ σ/8`, `η/δ ≤ σ/32`, `Kg(R) η ≤ (Kr − 2) η + σ/32`;
* `_facts`: the six exponent inequalities `Σ e_i ≤ sr2lnkraE` for the six counts (all the margins come from the state
  invariant `A ≥ 3/4`, `d + k + σ ≤ w ≤ 1/3 − σ`).
-/

namespace APSPResearch.Modular.SharedRows

section Eta

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .nested) (hL : Sr2LaySpecOK S L)

include hk hL in
theorem sr2lnkrtTuAsSZ_eta_small {η : ℚ} (hη : 0 < η) (hηm : η ≤ sr2lnkEmax L) :
    ((sr2lnkwKk L : ℕ) : ℚ) * η ≤ sr2LSlack / 8 ∧ η / sr2lnksDel L ≤ sr2LSlack / 32 ∧
      ((sr2lnkwKg (sr2lnkrtTuAsSZRr L) : ℕ) : ℚ) * η ≤
        (((sr2lnkwKr L : ℕ) : ℚ) - 2) * η + η / sr2lnksDel L := by
  have hδ := sr2lnksDel_pos hk hL
  have hδσ := sr2lnksDel_le_slack L
  have hσ := sr2LSlack_pos
  have hσ1 : sr2LSlack ≤ 1 := by sr2_slack
  have hKs0 := sr2lnkEmaxKs_nonneg L
  have hKsR : ((sr2lnkEmaxKs L : ℚ) : ℝ) = sr2lnkwKs L := by
    unfold sr2lnkEmaxKs sr2lnkwKs
    push_cast; rfl
  -- η ≤ σ δ / (16 (Ks + 2))
  have hη' : η * (16 * (sr2lnkEmaxKs L + 2)) ≤ sr2LSlack * sr2lnksDel L := by
    have h := hηm
    unfold sr2lnkEmax at h
    rwa [le_div_iff₀ (by positivity)] at h
  have hηδ : η / sr2lnksDel L ≤ sr2LSlack / 32 := by
    rw [div_le_iff₀ hδ]
    nlinarith
  refine ⟨?_, hηδ, ?_⟩
  · -- Kk η
    have hKk : (sr2lnkwKk L : ℚ) ≤ (sr2lnkEmaxKs L + 1) / sr2lnksDel L + 1 := by
      have h1 : ((sr2lnkwKk L : ℕ) : ℝ) ≤ ((sr2lnkwKs L + 1) / ((sr2lnksDel L : ℚ) : ℝ)) + 1 := by
        unfold sr2lnkwKk
        exact (Nat.ceil_lt_add_one (by
          have : (0 : ℝ) ≤ sr2lnkwKs L := by
            rw [← hKsR]; exact_mod_cast hKs0
          have hd : (0 : ℝ) < ((sr2lnksDel L : ℚ) : ℝ) := by exact_mod_cast hδ
          positivity)).le
      have h2 : ((sr2lnkwKk L : ℕ) : ℝ) ≤ (((sr2lnkEmaxKs L + 1) / sr2lnksDel L + 1 : ℚ) : ℝ) := by
        push_cast
        rw [hKsR]
        exact h1
      exact_mod_cast h2
    have : ((sr2lnkwKk L : ℕ) : ℚ) * η ≤ ((sr2lnkEmaxKs L + 1) / sr2lnksDel L + 1) * η :=
      mul_le_mul_of_nonneg_right hKk hη.le
    refine this.trans ?_
    have e : ((sr2lnkEmaxKs L + 1) / sr2lnksDel L + 1) * η =
        ((sr2lnkEmaxKs L + 1) * η + sr2lnksDel L * η) / sr2lnksDel L := by
      field_simp
    rw [e, div_le_iff₀ hδ]
    nlinarith
  · -- Kg(R) η
    have hKg : (sr2lnkwKg (sr2lnkrtTuAsSZRr L) : ℝ) ≤
        (sr2lnkwKr L : ℝ) - 3 + 1 / ((sr2lnksDel L : ℚ) : ℝ) + 1 := by
      have hd : (0 : ℝ) < ((sr2lnksDel L : ℚ) : ℝ) := by exact_mod_cast hδ
      have hSa : 0 ≤ sr2lnkwSa (sr2lnkrtTuAsSZRr L) := Finset.sum_nonneg fun _ _ => abs_nonneg _
      have h1 : (sr2lnkwKg (sr2lnkrtTuAsSZRr L) : ℝ) ≤
          (sr2lnkwSa (sr2lnkrtTuAsSZRr L) + 1) / ((sr2lnksDel L : ℚ) : ℝ) + 1 :=
        (Nat.ceil_lt_add_one (by positivity)).le
      have h2 : sr2lnkwSa (sr2lnkrtTuAsSZRr L) / ((sr2lnksDel L : ℚ) : ℝ) ≤
          (sr2lnkwKr L : ℝ) - 3 := by
        unfold sr2lnkwKr
        push_cast
        have := Nat.le_ceil ((∑ j, |(((L.blk j).s.R : ℚ) : ℝ)|) / ((sr2lnksDel L : ℚ) : ℝ))
        have e : sr2lnkwSa (sr2lnkrtTuAsSZRr L) = ∑ j, |(((L.blk j).s.R : ℚ) : ℝ)| := rfl
        rw [e]; linarith
      have h3 : (sr2lnkwSa (sr2lnkrtTuAsSZRr L) + 1) / ((sr2lnksDel L : ℚ) : ℝ) =
          sr2lnkwSa (sr2lnkrtTuAsSZRr L) / ((sr2lnksDel L : ℚ) : ℝ) + 1 / ((sr2lnksDel L : ℚ) : ℝ) := by
        field_simp
      linarith
    have hKgq : (sr2lnkwKg (sr2lnkrtTuAsSZRr L) : ℚ) ≤
        (sr2lnkwKr L : ℚ) - 2 + 1 / sr2lnksDel L := by
      have : ((sr2lnkwKg (sr2lnkrtTuAsSZRr L) : ℕ) : ℝ) ≤
          (((sr2lnkwKr L : ℚ) - 2 + 1 / sr2lnksDel L : ℚ) : ℝ) := by
        push_cast; linarith
      exact_mod_cast this
    calc ((sr2lnkwKg (sr2lnkrtTuAsSZRr L) : ℕ) : ℚ) * η
        ≤ ((sr2lnkwKr L : ℚ) - 2 + 1 / sr2lnksDel L) * η :=
          mul_le_mul_of_nonneg_right hKgq hη.le
      _ = (((sr2lnkwKr L : ℕ) : ℚ) - 2) * η + η / sr2lnksDel L := by
          field_simp

end Eta

section Arith

/-- **The exponent margins** (pure rational arithmetic). With `a = k + σ/4 + Kk η` (nTag), `b = B − w + σ/4 + Kp η`
(PA), `c = R + σ/4 + Kv η` (PV), `e = R + σ/4 + (Kv + 1) η` (PV, numR) and `E = R + A + B − d + (Kq + Kk + Kp + 9 + Kr) η`. -/
theorem sr2lnkrtTuAsSZ_arith (A B R G d w k t η σ Kq Kk Kp Kv Kr : ℚ)
    (hσ0 : 0 < σ) (hσ1 : σ ≤ 1 / 100)
    (hdk : σ ≤ w - d - k) (hk : σ ≤ k) (hd : σ ≤ d) (hw : σ ≤ 1 / 3 - w) (hA : σ ≤ A - 3 / 4)
    (hB : σ ≤ B - 3 / 4) (hRG : σ ≤ R + G - t - 2 / 3) (ht : 0 ≤ t) (hG0 : 0 ≤ G) (hGw : G < w)
    (hη : 0 < η) (hKq : 0 ≤ Kq * η) (hKk0 : 0 ≤ Kk * η) (hKp0 : 0 ≤ Kp * η) (hKv0 : 0 ≤ Kv * η)
    (hKr0 : 0 ≤ Kr * η) (hKk : Kk * η ≤ σ / 8) (hKv : Kv * η ≤ (Kr - 2) * η + σ / 32) :
    (3 * (k + σ / 4 + Kk * η) + (B - w + σ / 4 + Kp * η) + (R + σ / 4 + (Kv + 1) * η) ≤
        R + A + B - d + (Kq + Kk + Kp + 9 + Kr) * η) ∧
    (2 * (k + σ / 4 + Kk * η) + (B - w + σ / 4 + Kp * η) + (R + σ / 4 + (Kv + 1) * η) ≤
        R + A + B - d + (Kq + Kk + Kp + 9 + Kr) * η) ∧
    (2 * (k + σ / 4 + Kk * η) + (R + σ / 4 + Kv * η) + (B - w + σ / 4 + Kp * η) ≤
        R + A + B - d + (Kq + Kk + Kp + 9 + Kr) * η) ∧
    (2 * (k + σ / 4 + Kk * η) + (w - G + η) + (R + σ / 4 + Kv * η) + (B - w + σ / 4 + Kp * η) ≤
        R + A + B - d + (Kq + Kk + Kp + 9 + Kr) * η) ∧
    ((w - G + η) + (B - w + σ / 4 + Kp * η) ≤ R + A + B - d + (Kq + Kk + Kp + 9 + Kr) * η) ∧
    (k + σ / 4 + Kk * η ≤ R + A + B - d + (Kq + Kk + Kp + 9 + Kr) * η) := by
  have e1 : (Kq + Kk + Kp + 9 + Kr) * η = Kq * η + Kk * η + Kp * η + 9 * η + Kr * η := by ring
  have e2 : (Kv + 1) * η = Kv * η + η := by ring
  have e3 : (Kr - 2) * η = Kr * η - 2 * η := by ring
  rw [e3] at hKv
  rw [e1, e2]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> nlinarith

end Arith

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
# Nested kind RAM, wTups package: the exponent facts at `xs` (`ModSr2LayNestedKindRamTuAsSZ1g`)

Prefix `sr2lnkrtTuAsSZ`. Agent SZ1. With
`a = k + σ/4 + Kk η` (nTag), `b = B − w + σ/4 + Kp η` (PA), `c = R + σ/4 + Kv η` (PV), `s = w − G + η` (slots),
`E = sr2lnkraE S L η N es`: `_facts` gives `3a + b + c ≤ E`, `2a + b + c ≤ E`, `2a + s + c + b ≤ E`,
`s + b ≤ E`, `a ≤ E`.
-/

namespace APSPResearch.Modular.SharedRows

section Facts

/-- Exponent of `nTag`. -/
noncomputable def sr2lnkrtTuAsSZea (S : Sr2NodeSpec) (L : Sr2LaySpec) (η : ℚ) (N : ℕ) (es : List ℕ) : ℚ :=
  L.k (es.map (srExchRate N)) + sr2LSlack / 4 + (sr2lnkwKk L : ℚ) * η
/-- Exponent of `PA`. -/
noncomputable def sr2lnkrtTuAsSZeb (S : Sr2NodeSpec) (L : Sr2LaySpec) (η : ℚ) (N : ℕ) (es : List ℕ) : ℚ :=
  (S.st (es.map (srExchRate N))).B - S.w (es.map (srExchRate N)) + sr2LSlack / 4 +
    (sr2lnkwKg (sr2lnkwPr L) : ℚ) * η
/-- Exponent of `PV`. -/
noncomputable def sr2lnkrtTuAsSZec (S : Sr2NodeSpec) (L : Sr2LaySpec) (η : ℚ) (N : ℕ) (es : List ℕ) : ℚ :=
  (S.st (es.map (srExchRate N))).R + sr2LSlack / 4 + (sr2lnkwKg (sr2lnkrtTuAsSZRr L) : ℚ) * η
/-- Exponent of the slots. -/
noncomputable def sr2lnkrtTuAsSZes (S : Sr2NodeSpec) (L : Sr2LaySpec) (η : ℚ) (N : ℕ) (es : List ℕ) : ℚ :=
  S.w (es.map (srExchRate N)) - (S.st (es.map (srExchRate N))).G + η

theorem sr2lnkrtTuAsSZ_facts {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .nested) (hL : Sr2LaySpecOK S L) (hset : Sr2StepSetup S L)
    {η : ℚ} (hη : 0 < η) (hηm : η ≤ sr2lnkEmax L) {N : ℕ} {es : List ℕ}
    (hdom : S.dom (es.map (srExchRate N))) :
    3 * sr2lnkrtTuAsSZea S L η N es + sr2lnkrtTuAsSZeb S L η N es + sr2lnkrtTuAsSZec S L η N es ≤
        sr2lnkraE S L η N es ∧
      2 * sr2lnkrtTuAsSZea S L η N es + sr2lnkrtTuAsSZeb S L η N es + sr2lnkrtTuAsSZec S L η N es ≤
        sr2lnkraE S L η N es ∧
      2 * sr2lnkrtTuAsSZea S L η N es + sr2lnkrtTuAsSZes S L η N es + sr2lnkrtTuAsSZec S L η N es +
        sr2lnkrtTuAsSZeb S L η N es ≤ sr2lnkraE S L η N es ∧
      sr2lnkrtTuAsSZes S L η N es + sr2lnkrtTuAsSZeb S L η N es ≤ sr2lnkraE S L η N es ∧
      sr2lnkrtTuAsSZea S L η N es ≤ sr2lnkraE S L η N es := by
  obtain ⟨parent, tt, htt, hinv⟩ := hset _ hdom
  obtain ⟨hKk, hηδ, hKv⟩ := sr2lnkrtTuAsSZ_eta_small hk hL hη hηm
  have hKq0 : 0 ≤ ((sr2lnkzKq L : ℕ) : ℚ) * η := mul_nonneg (Nat.cast_nonneg _) hη.le
  have hKk0 : 0 ≤ ((sr2lnkwKk L : ℕ) : ℚ) * η := mul_nonneg (Nat.cast_nonneg _) hη.le
  have hKp0 : 0 ≤ ((sr2lnkwKg (sr2lnkwPr L) : ℕ) : ℚ) * η := mul_nonneg (Nat.cast_nonneg _) hη.le
  have hKv0 : 0 ≤ ((sr2lnkwKg (sr2lnkrtTuAsSZRr L) : ℕ) : ℚ) * η :=
    mul_nonneg (Nat.cast_nonneg _) hη.le
  have hKr0 : 0 ≤ ((sr2lnkwKr L : ℕ) : ℚ) * η := mul_nonneg (Nat.cast_nonneg _) hη.le
  have hσ0 := sr2LSlack_pos
  have hσ1 : sr2LSlack ≤ 1 / 100 := by sr2_slack
  have h := sr2lnkrtTuAsSZ_arith (S.st (es.map (srExchRate N))).A (S.st (es.map (srExchRate N))).B
    (S.st (es.map (srExchRate N))).R (S.st (es.map (srExchRate N))).G (S.d (es.map (srExchRate N)))
    (S.w (es.map (srExchRate N))) (L.k (es.map (srExchRate N))) tt η sr2LSlack
    (sr2lnkzKq L) (sr2lnkwKk L) (sr2lnkwKg (sr2lnkwPr L)) (sr2lnkwKg (sr2lnkrtTuAsSZRr L))
    (sr2lnkwKr L) hσ0 hσ1 hinv.dk hinv.k_pos hinv.d_pos hinv.w_lt hinv.A_gt hinv.B_gt hinv.RG htt
    hinv.G_nonneg hinv.G_lt hη hKq0 hKk0 hKp0 hKv0 hKr0 hKk (by linarith)
  have hE : sr2lnkraE S L η N es = (S.st (es.map (srExchRate N))).R + (S.st (es.map (srExchRate N))).A +
      (S.st (es.map (srExchRate N))).B - S.d (es.map (srExchRate N)) +
      (((sr2lnkzKq L : ℕ) : ℚ) + (sr2lnkwKk L : ℚ) + (sr2lnkwKg (sr2lnkwPr L) : ℚ) + 9 +
        (sr2lnkwKr L : ℚ)) * η := by
    unfold sr2lnkraE sr2lnkwKeta
    push_cast
    simp only [sr2fsF]
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := h
  unfold sr2lnkrtTuAsSZea sr2lnkrtTuAsSZeb sr2lnkrtTuAsSZec sr2lnkrtTuAsSZes
  rw [hE]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> nlinarith

end Facts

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
# Shared-rows 2.8532298: layout core, phase-bound lemmas (`ModSr2LayCorePhaseLem`)

Helper lemmas for `sr2lc_phase_bound_done` (`ModSr2LayCorePhaseBound`):
* class regrouping of per-class tests (`sr2lcPh_regroup`);
* the candidate total over all tuples, from the edges (`sr2lcPh_candsum`, `sr2lcPh_edgesum`);
* read rows are at most `capA` (`sr2lcPh_reads`);
* the number of tuple classes is polylogarithmic (`sr2lcPh_ncls`);
* the order `w` is `O(log N)` and `2^w ≳ N^{wo}` under a bounded nominal order.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

/-- **Class regrouping.** Per-class inequalities sum to the inequality over all indices, with the
class of an index read from the class table. -/
theorem sr2lcPh_regroup (cls : List (ℕ × List ℕ)) (I C : ℕ × List ℕ → ℕ → ℝ)
    (h : ∀ κ ∈ cls, ∑ τ ∈ sr2lcClsIdx cls κ, I κ τ ≤ ∑ τ ∈ sr2lcClsIdx cls κ, C κ τ) :
    ∑ τ ∈ range cls.length, I (cls[τ]?.getD (0, [])) τ ≤
      ∑ τ ∈ range cls.length, C (cls[τ]?.getD (0, [])) τ := by
  have hmaps : ∀ τ ∈ range cls.length, cls[τ]?.getD (0, []) ∈ cls.toFinset := by
    intro τ hτ
    rw [mem_range] at hτ
    simp [List.getElem?_eq_getElem hτ, List.getElem_mem]
  have hfib : ∀ κ ∈ cls.toFinset,
      (range cls.length).filter (fun τ => cls[τ]?.getD (0, []) = κ) = sr2lcClsIdx cls κ := by
    intro κ _
    ext τ
    simp only [sr2lcClsIdx, mem_filter, mem_range]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h1, ?_⟩
      rw [List.getElem?_eq_getElem h1] at h2 ⊢
      simp_all
    · rintro ⟨h1, h2⟩
      refine ⟨h1, ?_⟩
      rw [h2]; rfl
  have hval : ∀ κ, ∀ τ ∈ sr2lcClsIdx cls κ, cls[τ]?.getD (0, []) = κ := by
    intro κ τ hτ
    simp only [sr2lcClsIdx, mem_filter] at hτ
    rw [hτ.2]; rfl
  rw [← Finset.sum_fiberwise_of_maps_to hmaps, ← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_le_sum fun κ hκ => ?_
  rw [hfib κ hκ]
  rw [Finset.sum_congr rfl fun τ hτ => by rw [hval κ τ hτ],
    Finset.sum_congr rfl fun τ hτ => by rw [hval κ τ hτ] (f := fun τ => C _ τ)]
  exact h κ (List.mem_toFinset.mp hκ)

/-- Summing a per-edge quantity over tuple indices `< n` gives the total over the edges, when
every edge has a tuple index `< n`. -/
theorem sr2lcPh_candsum {X : Type*} (E : Finset X) (et : X → ℕ) (n : ℕ) (f : X → ℕ)
    (h : ∀ x ∈ E, et x < n) :
    ∑ τ ∈ range n, ∑ x ∈ E.filter (fun x => et x = τ), f x = ∑ x ∈ E, f x :=
  Finset.sum_fiberwise_of_maps_to (fun x hx => mem_range.mpr (h x hx)) f

/-- A CSR row has at most `capA` read positions. -/
theorem sr2lcPh_reads {numR numI numJ w : ℕ} {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ}
    (csr : SrListCsr inst μ) (v : Fin numR) :
    csr.eOff (v.val + 1) - csr.eOff v.val ≤ inst.capA := by
  have hinj : Set.InjOn (fun p => (⟨csr.eI p, csr.eD p⟩ : Σ _ : Fin numI, ZMod (2 ^ w)))
      (Finset.Ico (csr.eOff v.val) (csr.eOff (v.val + 1))) := by
    intro p₁ hp₁ p₂ hp₂ heq
    simp only [coe_Ico, Set.mem_Ico] at hp₁ hp₂
    simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
    exact csr.he_nodup v p₁ p₂ hp₁.1 hp₁.2 hp₂.1 hp₂.2 heq.1 heq.2
  have hmaps : ∀ p ∈ Finset.Ico (csr.eOff v.val) (csr.eOff (v.val + 1)),
      (⟨csr.eI p, csr.eD p⟩ : Σ _ : Fin numI, ZMod (2 ^ w)) ∈
        (Finset.univ : Finset (Fin numI)).sigma fun i => inst.E v i := by
    intro p hp
    simp only [mem_Ico] at hp
    simp only [mem_sigma, mem_univ, true_and]
    exact csr.he_sound v p hp.1 hp.2
  have := Finset.card_le_card_of_injOn _ hmaps hinj
  rw [Nat.card_Ico, Finset.card_sigma] at this
  exact this.trans (inst.hcapA v)

/-- **Total over the edges**: reads of the receiving row times donor keys is at most
`numR · capB · capA · Kc` when every key class has at most `Kc` points. -/
theorem sr2lcPh_edgesum {numR numI numJ w nP : ℕ} (inst : SrListInst numR numI numJ w)
    (π : Fin numJ → Fin nP) (F : Sr2lcFrame numR numJ nP) (r : ℕ → ℕ) (Kc : ℝ) (hKc : 0 ≤ Kc)
    (hK : ∀ D : Fin numR × Fin nP,
      (((Finset.univ.filter fun P => F.bin P = F.bin D ∧ F.row P = F.row D).card : ℕ) : ℝ) ≤ Kc)
    (hr : ∀ v : Fin numR, r v.val ≤ inst.capA) :
    ((∑ x ∈ sr2lcEdges inst π F, r x.2.2.1.val * (inst.L x.1 x.2.1).card : ℕ) : ℝ) ≤
      (numR : ℝ) * inst.capB * inst.capA * Kc := by
  set E := sr2lcEdges inst π F
  have h1 : ∑ x ∈ E, r x.2.2.1.val * (inst.L x.1 x.2.1).card ≤
      ∑ x ∈ E, inst.capA * (inst.L x.1 x.2.1).card :=
    Finset.sum_le_sum fun x _ => Nat.mul_le_mul_right _ (hr _)
  have h2 : ∑ x ∈ E, inst.capA * (inst.L x.1 x.2.1).card =
      ∑ d : Fin numR × Fin numJ, ∑ x ∈ E.filter (fun x => (x.1, x.2.1) = d),
        inst.capA * (inst.L x.1 x.2.1).card :=
    (Finset.sum_fiberwise_of_maps_to (fun x _ => mem_univ _) _).symm
  have h3 : ∀ d : Fin numR × Fin numJ,
      (((E.filter (fun x => (x.1, x.2.1) = d)).card : ℕ) : ℝ) ≤ Kc := by
    intro d
    refine le_trans ?_ (hK (d.1, π d.2))
    have hmaps : ∀ x ∈ E.filter (fun x => (x.1, x.2.1) = d), (x.2.2.1, x.2.2.2) ∈
        (Finset.univ.filter fun P => F.bin P = F.bin (d.1, π d.2) ∧ F.row P = F.row (d.1, π d.2)) := by
      intro x hx
      simp only [E, mem_filter, sr2lcEdges, mem_univ, true_and] at hx
      obtain ⟨⟨_, _, hb, hrw⟩, hd⟩ := hx
      subst hd
      simp only [mem_filter, mem_univ, true_and]
      exact ⟨hb.symm, hrw.symm⟩
    have hinj : Set.InjOn (fun x : Sr2lcEdge numR numJ nP => (x.2.2.1, x.2.2.2))
        (E.filter (fun x => (x.1, x.2.1) = d)) := by
      intro x hx y hy hxy
      simp only [coe_filter, Set.mem_ofPred_eq] at hx hy
      simp only [Prod.mk.injEq] at hxy
      have ha := hx.2; have hb := hy.2
      rw [← hb] at ha
      simp only [Prod.mk.injEq] at ha
      exact Prod.ext ha.1 (Prod.ext ha.2 (Prod.ext hxy.1 hxy.2))
    exact_mod_cast Finset.card_le_card_of_injOn _ hmaps hinj
  have h4 : ∀ d : Fin numR × Fin numJ, ∑ x ∈ E.filter (fun x => (x.1, x.2.1) = d),
      inst.capA * (inst.L x.1 x.2.1).card =
        (E.filter (fun x => (x.1, x.2.1) = d)).card * (inst.capA * (inst.L d.1 d.2).card) := by
    intro d
    rw [Finset.card_eq_sum_ones, Finset.sum_mul, one_mul]
    refine Finset.sum_congr rfl fun x hx => ?_
    simp only [mem_filter] at hx
    rw [← hx.2]
  have hcast : ((∑ x ∈ E, r x.2.2.1.val * (inst.L x.1 x.2.1).card : ℕ) : ℝ) ≤
      ∑ d : Fin numR × Fin numJ, Kc * (inst.capA * (inst.L d.1 d.2).card : ℕ) := by
    have := h1.trans (le_of_eq (h2.trans (Finset.sum_congr rfl fun d _ => h4 d)))
    refine (Nat.cast_le.mpr this).trans ?_
    push_cast
    refine Finset.sum_le_sum fun d _ => ?_
    exact mul_le_mul_of_nonneg_right (h3 d) (by positivity)
  refine hcast.trans ?_
  rw [← Finset.mul_sum, Fintype.sum_prod_type]
  have h5 : ∑ v : Fin numR, ∑ j : Fin numJ, ((inst.capA * (inst.L v j).card : ℕ) : ℝ) ≤
      (numR : ℝ) * inst.capB * inst.capA := by
    have : ∀ v : Fin numR, ∑ j : Fin numJ, ((inst.capA * (inst.L v j).card : ℕ) : ℝ) ≤
        (inst.capA : ℝ) * inst.capB := by
      intro v
      push_cast
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast inst.hcapB v) (by positivity)
    refine (Finset.sum_le_sum fun v _ => this v).trans ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    nlinarith
  nlinarith

/-- **Number of tuple classes**: at most `np · (M + 1)^nb` when populations are `< np` and
signatures have length `nb` and entries `≤ M`. -/
theorem sr2lcPh_ncls (cls : List (ℕ × List ℕ)) (np nb M : ℕ)
    (h : ∀ κ ∈ cls, κ.1 < np ∧ κ.2.length = nb ∧ ∀ σ ∈ κ.2, σ ≤ M) :
    cls.dedup.length ≤ np * (M + 1) ^ nb := by
  rw [← List.card_toFinset]
  let f : ℕ × List ℕ → ℕ × (Fin nb → Fin (M + 1)) :=
    fun κ => (κ.1, fun i => ⟨min (κ.2.getD i.val 0) M, by omega⟩)
  have hmaps : ∀ κ ∈ cls.toFinset, f κ ∈ (range np) ×ˢ (univ : Finset (Fin nb → Fin (M + 1))) := by
    intro κ hκ
    simp only [mem_product, mem_range, mem_univ, and_true, f]
    exact (h κ (List.mem_toFinset.mp hκ)).1
  have hinj : Set.InjOn f cls.toFinset := by
    intro κ hκ κ' hκ' heq
    simp only [List.coe_toFinset, Set.mem_ofPred_eq] at hκ hκ'
    obtain ⟨_, hl, hle⟩ := h κ hκ
    obtain ⟨_, hl', hle'⟩ := h κ' hκ'
    simp only [f, Prod.mk.injEq] at heq
    refine Prod.ext heq.1 ?_
    apply List.ext_getElem (by rw [hl, hl'])
    intro i h1 h2
    have := congrFun heq.2 ⟨i, hl ▸ h1⟩
    simp only [Fin.mk.injEq] at this
    rw [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2,
      min_eq_left (hle _ (List.getElem_mem h1)), min_eq_left (hle' _ (List.getElem_mem h2))] at this
    exact this
  have := Finset.card_le_card_of_injOn f hmaps hinj
  simpa [Finset.card_product, Fintype.card_fun] using this

/-- `log₂ N ≤ 2 log N`. -/
theorem sr2lcPh_log2_le {N : ℕ} (hN : 1 ≤ N) : (Nat.log2 N : ℝ) ≤ 2 * Real.log N := by
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hnatlog : (Nat.log2 N : ℝ) ≤ Real.log (N : ℝ) / Real.log 2 := by
    have h2L : ((2 ^ Nat.log2 N : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.log2_self_le (by omega)
    have hlog := Real.log_le_log (by positivity) h2L
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at hlog
    exact (le_div_iff₀ hlog2_pos).mpr hlog
  have hl2 : (1 / 2 : ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have hlN : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN)
  refine hnatlog.trans ?_
  rw [div_le_iff₀ hlog2_pos]
  nlinarith

/-- The order is `O(log N)` under a bounded nominal order. -/
theorem sr2lcPh_w_le {N w Wn : ℕ} {wo : ℚ} (hN : 1 ≤ N) (hord : Sr2TightOrd N wo w)
    (hW : wo ≤ Wn) : (w : ℝ) + 1 ≤ (6 + 2 * Wn) * (Real.log N + 1) := by
  have hlN : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN)
  set d := srDyadicExpExact (Nat.log2 N) wo
  have hw : w ≤ 5 + d := by
    have h := hord.2
    unfold srExpSizeExact at h
    have : 2 ^ w ≤ 2 ^ (5 + d) := by rw [pow_add]; simpa [d] using h
    exact (Nat.pow_le_pow_iff_right (by norm_num)).mp this
  have hd : (d : ℝ) ≤ (Nat.log2 N : ℝ) * Wn := by
    rcases le_or_gt wo 0 with h0 | h0
    · have hd0 : d = 0 := by
        simp only [d, srDyadicExpExact]
        have : wo.num.toNat = 0 := Int.toNat_eq_zero.mpr (Rat.num_nonpos.mpr h0)
        simp [this]
      rw [hd0, Nat.cast_zero]; positivity
    · refine (srDyadicExpExact_le_mul _ h0.le).trans ?_
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hW) (by positivity)
  have hl := sr2lcPh_log2_le hN
  have hw' : (w : ℝ) ≤ 5 + d := by exact_mod_cast hw
  have : (Nat.log2 N : ℝ) * Wn ≤ 2 * Real.log N * Wn :=
    mul_le_mul_of_nonneg_right hl (by positivity)
  nlinarith

/-- `N^{wo} ≤ 2^{Wn+1} · 2^w` under a bounded nominal order. -/
theorem sr2lcPh_pow_wo {N w Wn : ℕ} {wo : ℚ} (hN : 1 ≤ N) (hord : Sr2TightOrd N wo w)
    (hW : wo ≤ Wn) : (N : ℝ) ^ ((wo : ℚ) : ℝ) ≤ (2 : ℝ) ^ (Wn + 1) * (2 : ℝ) ^ w := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have h2w : (srExpSizeExact N wo : ℝ) ≤ (2 : ℝ) ^ w := by exact_mod_cast hord.1
  rcases le_or_gt wo 0 with h0 | h0
  · have : (N : ℝ) ^ ((wo : ℚ) : ℝ) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hN1 (by exact_mod_cast h0)
    refine this.trans ?_
    have : (1 : ℝ) ≤ (2 : ℝ) ^ (Wn + 1) := one_le_pow₀ (by norm_num)
    have : (1 : ℝ) ≤ (2 : ℝ) ^ w := one_le_pow₀ (by norm_num)
    nlinarith
  · have hge := srExpSizeExact_ge_rpow hN h0.le
    have hp : (0 : ℝ) < (2 : ℝ) ^ ((wo : ℝ) + 1) := by positivity
    have hle : (2 : ℝ) ^ ((wo : ℝ) + 1) ≤ (2 : ℝ) ^ (Wn + 1) := by
      rw [← Real.rpow_natCast]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      push_cast
      have : (wo : ℝ) ≤ Wn := by exact_mod_cast hW
      linarith
    rw [one_div, inv_mul_eq_div, div_le_iff₀ hp] at hge
    have hNp : 0 ≤ (N : ℝ) ^ ((wo : ℚ) : ℝ) := by positivity
    calc (N : ℝ) ^ ((wo : ℚ) : ℝ) ≤ (srExpSizeExact N wo : ℝ) * (2 : ℝ) ^ ((wo : ℝ) + 1) := hge
      _ ≤ (2 : ℝ) ^ w * (2 : ℝ) ^ (Wn + 1) :=
          mul_le_mul h2w hle hp.le (by positivity)
      _ = _ := mul_comm _ _

/-- A size bound `n ≤ srExpSizeExact N r` with `r ≥ 0` gives `n ≤ N^r`. -/
theorem sr2lcPh_size_le {N n : ℕ} {r : ℚ} (hN : 1 ≤ N) (hr : 0 ≤ r)
    (h : n ≤ srExpSizeExact N r) : (n : ℝ) ≤ (N : ℝ) ^ ((r : ℚ) : ℝ) :=
  (Nat.cast_le.mpr h).trans (srExpSizeExact_le_rpow hN hr)

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Nested kind RAM, wTups package: assembly skeleton (`ModSr2LayNestedKindRamTuAsTP3a`)

Prefix `sr2lnkrtTuAsTP3`. Agent TP3, 2026-12-24.

## `Sr2lnkrtTuAsTP3Parts` field list and dischargers
LAYOUT / CHOICES (data, uniform in `N`; body/H take `(η, nl, hb, np)`):
* `body H`: loader / main. Code layout = `sr2lnkrtTuAsTDQPro .. ;; call pFr ;; QP2 ;; call pB ;; PSets .. ;; call pIB ;; PSets .. ;; PSets (TD12Sets) ;; GYTMStmt ..`
  (TD15 body shape, `tailS := GYTMStmt`); `H` = front block (hb+61 chain GX11) ++ chain B procs (GX14d/TQ3c) ++ IB ++ tail drivers (TW2/GY) ++ back end block (TP1: `sr2lnkrtTuAsPBeBlk`, 22 procs).
* `c0 d0 N0 need hneed`: main. `need.word` = polynomial dominating every per-value word hypothesis of TD15 (hbA..hbU, p1..p6, hwL, hW1..) and of the tail (tail convention `S' + 4000*Zb <= word`).
SIZE / TIME (cost, discharged in `cost` via `sr2lnkrtTuAsTP3_cost_gen`):
* `Z Q`: element-count bound and uniform polylog envelope, `T = (Z+1)*Q` (TC1 shape). `Z` = sum of the SZ9 counts, `Q` from TT1.
* `hZ`: `Z+1 <= cz * N^E`, E = `sr2lnkraE`: SZ9 (`Sr2lnkrtTuSzTightAll`).   `hQ`: `Q <= cq (log N + 1)^K`: TT1a/b/c + TP1b + `TW_tmt_le`.
* `hT`: `Tpro + Tfr + Tb + Tmt + Tbe + Tg <= (Z+1)*Q`: TT1 `_total` (`<= (cP+cF+cG+100068)*X`, `X = (Z+1)*Q`; absorb the constant into `Q`, i.e. `Q := (cP+cF+cG+100068) * Q0`).
CONTRACT (`meets`): composition prologue (TD15: Meets of front GX11 via TD14, chain B GX14d, IB TQ3c; ties `hq*`, `hu`, `hTie` with `itm.PH := pl.ph.A`, word bounds
`hbA..hbU p1..p6`) -> tail (`sr2lnkrtTuTail_ok`, TW2/GY) with `Sr2lnkrtTuNum` instance (NU9) -> back end (`sr2lnkrtTuAsTP_beT_le`, TP1).
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- TC1's cost lemma with an `(N, es)`-dependent exponent. -/
theorem sr2lnkrtTuAsTP3_cost_gen (E : ℕ → List ℕ → ℚ) (Z Q : ℕ → List ℕ → ℕ) (P : ℕ → List ℕ → Prop)
    (N1 : ℕ) (cz cq : ℝ) (hcz : 0 ≤ cz) (hcq : 0 ≤ cq) (K : ℕ)
    (hZ : ∀ N es, N1 ≤ N → P N es → ((Z N es + 1 : ℕ) : ℝ) ≤ cz * (N : ℝ) ^ ((E N es : ℚ) : ℝ))
    (hQ : ∀ N es, N1 ≤ N → P N es → ((Q N es : ℕ) : ℝ) ≤ cq * (Real.log N + 1) ^ K) :
    ∀ N es, N1 ≤ N → P N es → (((Z N es + 1) * Q N es : ℕ) : ℝ) ≤ sr2lcPow (cz * cq) K N (E N es) := by
  intro N es hN hP
  have h1 := hZ N es hN hP
  have h2 := hQ N es hN hP
  unfold sr2lcPow
  push_cast at h1 ⊢
  have hQ0 : (0 : ℝ) ≤ (Q N es : ℝ) := Nat.cast_nonneg _
  calc ((Z N es : ℝ) + 1) * Q N es ≤ (cz * (N : ℝ) ^ ((E N es : ℚ) : ℝ)) * (cq * (Real.log N + 1) ^ K) :=
        mul_le_mul h1 h2 hQ0 (le_trans (by positivity) h1)
    _ = _ := by ring

/-- `T = (Z+1) * Q`. -/
structure Sr2lnkrtTuAsTP3Parts (S : Sr2NodeSpec) (L : Sr2LaySpec) (hk : L.kind = .nested)
    (hL : Sr2LaySpecOK S L) (nc : ℕ) (om : Sr2lnkxOm L nc) where
  body : ℚ → ℕ → ℕ → ℕ → Stmt
  H : ℚ → ℕ → ℕ → ℕ → List Stmt
  c0 : ℚ → ℕ
  d0 : ℚ → ℕ
  need : ℚ → List ℕ → Need
  hneed : ∀ η : ℚ, 0 < η → PolyNeedN (need η)
  N0 : ℚ → ℕ
  Z : ℚ → ℕ → List ℕ → ℕ
  Q : ℚ → ℕ → List ℕ → ℕ
  hZ : ∀ η : ℚ, 0 < η → η ≤ sr2lnkEmax L → ∃ (N1 : ℕ) (cz : ℝ), 0 ≤ cz ∧
    ∀ (N : ℕ) (es : List ℕ), N1 ≤ N → S.dom (es.map (srExchRate N)) →
      ((Z η N es + 1 : ℕ) : ℝ) ≤ cz * (N : ℝ) ^ ((sr2lnkraE S L η N es : ℚ) : ℝ)
  hQ : ∀ η : ℚ, 0 < η → η ≤ sr2lnkEmax L → ∃ (N1 : ℕ) (cq : ℝ) (K : ℕ), 0 ≤ cq ∧
    ∀ (N : ℕ) (es : List ℕ), N1 ≤ N → S.dom (es.map (srExchRate N)) →
      ((Q η N es : ℕ) : ℝ) ≤ cq * (Real.log N + 1) ^ K
  meets : ∀ (η : ℚ) (Q' : Program) (nl i hb nX : ℕ) (ssX : List Sr2lvkdrLS), 0 < η →
    η ≤ sr2lnkEmax L → Sr2lnkrbXOk L.nb nX ssX →
    Sr2lnkraAt Q' nl i hb (body η nl hb (sr2lnkrmNp L.nb nX)) (H η nl hb (sr2lnkrmNp L.nb nX)) →
    ∀ c d : ℕ, c0 η ≤ c → d0 η ≤ d →
      Sr2lnkraTuC S L hk hL nc om η Q' i (sr2lnkrmNp L.nb nX) c d (sr2lnkraPar L nc η nX ssX) (need η)
        (fun N es => (Z η N es + 1) * Q η N es) (N0 η)

/-- Parts give the package. -/
noncomputable def sr2lnkrtTuAsTP3_pkg {S : Sr2NodeSpec} {L : Sr2LaySpec} {hk : L.kind = .nested}
    {hL : Sr2LaySpecOK S L} {nc : ℕ} {om : Sr2lnkxOm L nc}
    (P : Sr2lnkrtTuAsTP3Parts S L hk hL nc om) :
    Sr2lnkraPkg S L nc (Sr2lnkraTuC S L hk hL nc om) where
  body := P.body
  H := P.H
  c0 := P.c0
  d0 := P.d0
  T := fun η N es => (P.Z η N es + 1) * P.Q η N es
  need := P.need
  hneed := P.hneed
  N0 := P.N0
  cost := by
    intro η hη hE
    obtain ⟨N1, cz, hcz, hZ⟩ := P.hZ η hη hE
    obtain ⟨N2, cq, K, hcq, hQ⟩ := P.hQ η hη hE
    refine ⟨max N1 N2, cz * cq, K, mul_nonneg hcz hcq, fun N es hN hd => ?_⟩
    exact sr2lnkrtTuAsTP3_cost_gen (sr2lnkraE S L η) (P.Z η) (P.Q η)
      (fun N es => S.dom (es.map (srExchRate N))) (max N1 N2) cz cq hcz hcq K
      (fun N es hN hd => hZ N es (le_trans (le_max_left _ _) hN) hd)
      (fun N es hN hd => hQ N es (le_trans (le_max_right _ _) hN) hd) N es hN hd
  meets := P.meets

theorem sr2lnkra_tu_of_parts {S : Sr2NodeSpec} {L : Sr2LaySpec} {hk : L.kind = .nested}
    {hL : Sr2LaySpecOK S L} {nc : ℕ} {om : Sr2lnkxOm L nc}
    (P : Sr2lnkrtTuAsTP3Parts S L hk hL nc om) :
    Nonempty (Sr2lnkraPkg S L nc (Sr2lnkraTuC S L hk hL nc om)) :=
  ⟨sr2lnkrtTuAsTP3_pkg P⟩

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
# Nested kind RAM, wTups package: the atoms EV, OM, nInd as `SZB`-type bounds (`ModSr2LayNestedKindRamTuAsSZ7b`)

Prefix `sr2lnkrtTuAsSZG`. Agent SZ7. With `S_j = sr2lnktsS (blk j)` (`SZGSr`), `O_j = B_j - w_j - k_j`
(`SZGOr`), `t = sr2lnksT`, `ks_j = sr2lnksKs`, `pos = sr2lnksPos`:
* `EV = 2^{eE}`, `eE = t * Σ_j ks_j * (pos.b + pos.oi)` (`SZGeE`); `OM = 2^{eO}`,
  `eO = t * Σ_j ks_j * (FS + OS + US)` (`SZGeO`).
* `_EV_bound`: `2^eE ≤ Cg(Sr) N^{mix Sr + σ/4 + Kg(Sr) η}`; `_OM_bound`: same with `Or`;
  `_nInd_bound`: `sr2lnktNI ≤ Cg(Hc) N^{mix Hc + σ/4 + Kg(Hc) η}`, `Hc = sr2lnktsHc`.
* `_mixO`: `mix Or = B - w - k`; `_mix_S_lt`: `mix Sr + σ ≤ mix Or`; `_Kg_S_le`, `_Kg_O_le`: `Kg ≤ Kg(sr2lnkwPr)`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

/-- EV rate `S_j`. -/
noncomputable def sr2lnkrtTuAsSZGSr (L : Sr2LaySpec) : Fin L.nb → ℚ := fun j => sr2lnktsS (L.blk j)
/-- OM rate `B_j - w_j - k_j`. -/
noncomputable def sr2lnkrtTuAsSZGOr (L : Sr2LaySpec) : Fin L.nb → ℚ := fun j => sr2lnktjC false (L.blk j)

/-- EV exponent. -/
noncomputable def sr2lnkrtTuAsSZGeE (L : Sr2LaySpec) (nc : ℕ) (η : ℚ) (N : ℕ) (es : List ℕ) : ℕ :=
  sr2lnksT L nc η N es * ∑ j : Fin L.nb, sr2lnksKs L nc η N es j *
    ((sr2lnksPos L nc j).b + (sr2lnksPos L nc j).oi)
/-- OM exponent. -/
noncomputable def sr2lnkrtTuAsSZGeO (L : Sr2LaySpec) (nc : ℕ) (η : ℚ) (N : ℕ) (es : List ℕ) : ℕ :=
  sr2lnksT L nc η N es * ∑ j : Fin L.nb, sr2lnksKs L nc η N es j *
    (sr2lnksFS L nc j + sr2lnksOS L nc j + sr2lnksUS L nc j)

section Rates

variable {S : Sr2NodeSpec} {L : Sr2LaySpec}

/-- **Per-block facts**: `b + oi = b' S_j`, `fS + oS + us = b' O_j`, `0 ≤ S_j`, `S_j + σ ≤ O_j ≤ B_j - w_j`. -/
theorem sr2lnkrtTuAsSZG_rates (hk : L.kind = .nested) (hL : Sr2LaySpecOK S L) {nc : ℕ} (hnc : 0 < nc)
    (j : Fin L.nb) :
    ((((sr2lnksPos L nc j).b + (sr2lnksPos L nc j).oi : ℕ) : ℚ) =
        sr2lnkBp L nc * sr2lnkrtTuAsSZGSr L j) ∧
      (((sr2lnksFS L nc j + sr2lnksOS L nc j + sr2lnksUS L nc j : ℕ) : ℚ) =
        sr2lnkBp L nc * sr2lnkrtTuAsSZGOr L j) ∧
      0 ≤ sr2lnkrtTuAsSZGSr L j ∧ sr2lnkrtTuAsSZGSr L j + sr2LSlack ≤ sr2lnkrtTuAsSZGOr L j ∧
      sr2lnkrtTuAsSZGOr L j ≤ (L.blk j).s.B - (L.blk j).w := by
  obtain ⟨c1, c1', c1''⟩ := sr2lnktj_c hk hL nc j false
  obtain ⟨c2, c2', c2''⟩ := sr2lnktj_c hk hL nc j true
  simp only [Bool.false_eq_true, ↓reduceIte] at c1
  simp only [↓reduceIte] at c2
  have hbp : (0 : ℚ) < sr2lnkBp L nc := by
    have : 0 < sr2lnkBp L nc := Nat.mul_pos hnc (Nat.mul_pos (sr2lnkM_pos L) (sr2lnkQ_pos L))
    exact_mod_cast this
  have hCS : sr2lnktjC false (L.blk j) - sr2lnktjC true (L.blk j) = sr2lnktsS (L.blk j) := by
    unfold sr2lnktjC; simp
  have e1 : (((sr2lnksPos L nc j).b + (sr2lnksPos L nc j).oi : ℕ) : ℚ) =
      sr2lnkBp L nc * sr2lnkrtTuAsSZGSr L j := by
    unfold sr2lnkrtTuAsSZGSr
    rw [← hCS]
    push_cast at c1 c2 ⊢
    linear_combination c1 - c2
  have e2 : ((sr2lnksFS L nc j + sr2lnksOS L nc j + sr2lnksUS L nc j : ℕ) : ℚ) =
      sr2lnkBp L nc * sr2lnkrtTuAsSZGOr L j := by
    unfold sr2lnkrtTuAsSZGOr sr2lnksFS sr2lnksOS sr2lnksUS
    push_cast at c1 ⊢
    linear_combination c1
  have hS0 : 0 ≤ sr2lnkrtTuAsSZGSr L j := by
    have h0 : (0 : ℚ) ≤ (((sr2lnksPos L nc j).b + (sr2lnksPos L nc j).oi : ℕ) : ℚ) :=
      Nat.cast_nonneg _
    rw [e1] at h0
    by_contra hneg
    nlinarith [not_le.1 hneg]
  refine ⟨e1, e2, hS0, ?_, ?_⟩
  · obtain ⟨pc, row, grouped, hr⟩ := sr2ln_blk_nested hk hL j
    have hb := hL.blk j
    obtain ⟨_, _, _, h4, _, _, _, _, _, _, _, _, _, hroom⟩ := sr2lnk_rates_ok hr hb
    have hS : sr2lnktsS (L.blk j) = row.S := by unfold sr2lnktsS; rw [hr]
    have hK : sr2stBlockK (L.blk j) = row.k := by simp only [sr2stBlockK, hr]
    have hf : 0 ≤ row.f := (sr2lnk_rates_ok hr hb).2.1
    unfold sr2lnkrtTuAsSZGSr sr2lnkrtTuAsSZGOr sr2lnktjC
    rw [hS, hK]
    simp only [Bool.false_eq_true, ↓reduceIte, sub_zero]
    linarith
  · unfold sr2lnkrtTuAsSZGOr
    exact c1''

end Rates

section Atoms

variable {S : Sr2NodeSpec} {L : Sr2LaySpec}

theorem sr2lnkrtTuAsSZG_Sa_le (c d : Fin L.nb → ℚ) (h0 : ∀ j, 0 ≤ c j) (h : ∀ j, c j ≤ d j) :
    sr2lnkwSa c ≤ sr2lnkwSa d := by
  unfold sr2lnkwSa
  refine Finset.sum_le_sum fun j _ => ?_
  rw [abs_of_nonneg (by exact_mod_cast h0 j), abs_of_nonneg (by exact_mod_cast (h0 j).trans (h j))]
  exact_mod_cast h j

theorem sr2lnkrtTuAsSZG_Kg_le (c d : Fin L.nb → ℚ) (h0 : ∀ j, 0 ≤ c j) (h : ∀ j, c j ≤ d j)
    (hδ : 0 ≤ sr2lnksDel L) : sr2lnkwKg c ≤ sr2lnkwKg d := by
  unfold sr2lnkwKg
  refine Nat.ceil_le_ceil (div_le_div_of_nonneg_right ?_ ?_)
  · linarith [sr2lnkrtTuAsSZG_Sa_le c d h0 h]
  · exact_mod_cast hδ

/-- `Kg(S) ≤ Kg(B - w)` (the pool multiplier `Kp`). -/
theorem sr2lnkrtTuAsSZG_Kg_S_le (hk : L.kind = .nested) (hL : Sr2LaySpecOK S L) {nc : ℕ} (hnc : 0 < nc) :
    sr2lnkwKg (sr2lnkrtTuAsSZGSr L) ≤ sr2lnkwKg (sr2lnkwPr L) :=
  sr2lnkrtTuAsSZG_Kg_le _ _ (fun j => (sr2lnkrtTuAsSZG_rates hk hL hnc j).2.2.1)
    (fun j => by
      obtain ⟨-, -, -, h4, h5⟩ := sr2lnkrtTuAsSZG_rates hk hL hnc j
      have := sr2LSlack_pos
      show _ ≤ (L.blk j).s.B - (L.blk j).w
      linarith) (sr2lnksDel_pos hk hL).le

/-- `Kg(B - w - k) ≤ Kg(B - w)`. -/
theorem sr2lnkrtTuAsSZG_Kg_O_le (hk : L.kind = .nested) (hL : Sr2LaySpecOK S L) {nc : ℕ} (hnc : 0 < nc) :
    sr2lnkwKg (sr2lnkrtTuAsSZGOr L) ≤ sr2lnkwKg (sr2lnkwPr L) :=
  sr2lnkrtTuAsSZG_Kg_le _ _ (fun j => by
      obtain ⟨-, -, h3, h4, -⟩ := sr2lnkrtTuAsSZG_rates hk hL hnc j
      have := sr2LSlack_pos
      linarith)
    (fun j => (sr2lnkrtTuAsSZG_rates hk hL hnc j).2.2.2.2) (sr2lnksDel_pos hk hL).le

theorem sr2lnkrtTuAsSZG_K_S (hk : L.kind = .nested) (hL : Sr2LaySpecOK S L) {nc : ℕ} (hnc : 0 < nc) :
    sr2lnkwSa (sr2lnkrtTuAsSZGSr L) / (sr2lnkK L : ℝ) ≤ (sr2LSlack : ℝ) / 4 := by
  have hK : (0 : ℝ) < (sr2lnkK L : ℝ) := by exact_mod_cast sr2lnkK_pos L
  refine le_trans (div_le_div_of_nonneg_right ?_ hK.le) (sr2lnk_K_spec_pool L)
  refine (sr2lnkrtTuAsSZG_Sa_le _ (sr2lnkwPr L) (fun j => (sr2lnkrtTuAsSZG_rates hk hL hnc j).2.2.1)
    (fun j => ?_)).trans (le_of_eq rfl)
  obtain ⟨-, -, -, h4, h5⟩ := sr2lnkrtTuAsSZG_rates hk hL hnc j
  have := sr2LSlack_pos
  show _ ≤ (L.blk j).s.B - (L.blk j).w
  linarith

theorem sr2lnkrtTuAsSZG_K_O (hk : L.kind = .nested) (hL : Sr2LaySpecOK S L) {nc : ℕ} (hnc : 0 < nc) :
    sr2lnkwSa (sr2lnkrtTuAsSZGOr L) / (sr2lnkK L : ℝ) ≤ (sr2LSlack : ℝ) / 4 := by
  have hK : (0 : ℝ) < (sr2lnkK L : ℝ) := by exact_mod_cast sr2lnkK_pos L
  refine le_trans (div_le_div_of_nonneg_right ?_ hK.le) (sr2lnk_K_spec_pool L)
  exact (sr2lnkrtTuAsSZG_Sa_le _ (sr2lnkwPr L) (fun j => by
      obtain ⟨-, -, h3, h4, -⟩ := sr2lnkrtTuAsSZG_rates hk hL hnc j
      have := sr2LSlack_pos
      linarith)
    (fun j => (sr2lnkrtTuAsSZG_rates hk hL hnc j).2.2.2.2)).trans (le_of_eq rfl)

/-- **Mixed rate of `O`**: `mix Or = B - w - k`. -/
theorem sr2lnkrtTuAsSZG_mixO (hL : Sr2LaySpecOK S L) {xs : List ℚ} (hdom : S.dom xs) :
    L.mix xs (sr2lnkrtTuAsSZGOr L) = (S.st xs).B - S.w xs - L.k xs := by
  have e1 : L.mix xs (sr2lnkrtTuAsSZGOr L) = L.mix xs (fun j => (L.blk j).s.B - (L.blk j).w) -
      L.mix xs (fun j => sr2stBlockK (L.blk j)) := by
    rw [sr2lnks_mix_sub]
    congr 1
    funext j
    simp [sr2lnkrtTuAsSZGOr, sr2lnktjC]
  rw [e1]
  have e2 : L.mix xs (fun j => (L.blk j).s.B - (L.blk j).w) = (S.st xs).B - S.w xs := by
    rw [hL.st xs hdom, hL.w xs hdom]
    exact (sr2lnks_mix_sub L xs _ _).symm
  rw [e2]
  rfl

/-- **`S < B - w - k`**: `mix Sr + σ ≤ mix Or`. -/
theorem sr2lnkrtTuAsSZG_mix_S_lt (hk : L.kind = .nested) (hL : Sr2LaySpecOK S L) {nc : ℕ} (hnc : 0 < nc)
    {xs : List ℚ} (hdom : S.dom xs) :
    L.mix xs (sr2lnkrtTuAsSZGSr L) + sr2LSlack ≤ L.mix xs (sr2lnkrtTuAsSZGOr L) := by
  have hl0 := hL.lam_nonneg xs hdom
  have hsum := hL.lam_sum xs hdom
  unfold Sr2LaySpec.mix
  have h1 : ∑ j, L.lam xs j * (sr2lnkrtTuAsSZGSr L j + sr2LSlack) ≤
      ∑ j, L.lam xs j * sr2lnkrtTuAsSZGOr L j :=
    Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
      (sr2lnkrtTuAsSZG_rates hk hL hnc j).2.2.2.1 (hl0 j)
  have h2 : ∑ j, L.lam xs j * (sr2lnkrtTuAsSZGSr L j + sr2LSlack) =
      ∑ j, L.lam xs j * sr2lnkrtTuAsSZGSr L j + sr2LSlack := by
    simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hsum, one_mul]
  linarith

end Atoms

section Pow

variable {S : Sr2NodeSpec} {L : Sr2LaySpec}

/-- **A grouped capacity with per-block counts `cnt_j = b' c_j`** is a power of `N`. -/
theorem sr2lnkrtTuAsSZG_pow_cnt (hk : L.kind = .nested) (hL : Sr2LaySpecOK S L) {nc : ℕ} (hnc : 0 < nc)
    {η : ℚ} (hη : 0 ≤ η) {N : ℕ} (hN : 2 ^ (sr2lnkK L * sr2lnkBp L nc) ≤ N) {es : List ℕ}
    (hdom : S.dom (es.map (srExchRate N))) (c : Fin L.nb → ℚ) (hc : ∀ j, 0 ≤ c j)
    (hKc : sr2lnkwSa c / (sr2lnkK L : ℝ) ≤ (sr2LSlack : ℝ) / 4) (cnt : Fin L.nb → ℕ)
    (hcnt : ∀ j, (cnt j : ℚ) = sr2lnkBp L nc * c j) :
    ((2 ^ (sr2lnksT L nc η N es * ∑ j : Fin L.nb, sr2lnksKs L nc η N es j * cnt j) : ℕ) : ℝ) ≤
      sr2lcPow (sr2lnkwCg c nc η) 0 N
        (L.mix (es.map (srExchRate N)) c + sr2LSlack / 4 + sr2lnkwKg c * η) := by
  refine sr2lnkw_group_pow hk hL hnc hη hN hdom c hc hKc _ ?_
  have h1 : ∀ j, ((cnt j : ℕ) : ℝ) = (sr2lnkBp L nc : ℝ) * ((c j : ℚ) : ℝ) := fun j => by
    have := congrArg (Rat.cast (K := ℝ)) (hcnt j)
    rw [Rat.cast_mul, Rat.cast_natCast, Rat.cast_natCast] at this
    exact this
  push_cast
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have := h1 j
  rw [this]; ring

/-- **EV**: `2^{eE} ≤ Cg(S) N^{mix S + σ/4 + Kg(S) η}`. -/
theorem sr2lnkrtTuAsSZG_EV_bound (hk : L.kind = .nested) (hL : Sr2LaySpecOK S L) {nc : ℕ} (hnc : 0 < nc)
    {η : ℚ} (hη : 0 ≤ η) {N : ℕ} (hN : 2 ^ (sr2lnkK L * sr2lnkBp L nc) ≤ N) {es : List ℕ}
    (hdom : S.dom (es.map (srExchRate N))) :
    ((2 ^ sr2lnkrtTuAsSZGeE L nc η N es : ℕ) : ℝ) ≤
      sr2lcPow (sr2lnkwCg (sr2lnkrtTuAsSZGSr L) nc η) 0 N
        (L.mix (es.map (srExchRate N)) (sr2lnkrtTuAsSZGSr L) + sr2LSlack / 4 +
          sr2lnkwKg (sr2lnkrtTuAsSZGSr L) * η) :=
  sr2lnkrtTuAsSZG_pow_cnt hk hL hnc hη hN hdom _ (fun j => (sr2lnkrtTuAsSZG_rates hk hL hnc j).2.2.1)
    (sr2lnkrtTuAsSZG_K_S hk hL hnc) (fun j => (sr2lnksPos L nc j).b + (sr2lnksPos L nc j).oi)
    (fun j => (sr2lnkrtTuAsSZG_rates hk hL hnc j).1)

/-- **OM**: `2^{eO} ≤ Cg(B-w-k) N^{mix + σ/4 + Kg η}`. -/
theorem sr2lnkrtTuAsSZG_OM_bound (hk : L.kind = .nested) (hL : Sr2LaySpecOK S L) {nc : ℕ} (hnc : 0 < nc)
    {η : ℚ} (hη : 0 ≤ η) {N : ℕ} (hN : 2 ^ (sr2lnkK L * sr2lnkBp L nc) ≤ N) {es : List ℕ}
    (hdom : S.dom (es.map (srExchRate N))) :
    ((2 ^ sr2lnkrtTuAsSZGeO L nc η N es : ℕ) : ℝ) ≤
      sr2lcPow (sr2lnkwCg (sr2lnkrtTuAsSZGOr L) nc η) 0 N
        (L.mix (es.map (srExchRate N)) (sr2lnkrtTuAsSZGOr L) + sr2LSlack / 4 +
          sr2lnkwKg (sr2lnkrtTuAsSZGOr L) * η) :=
  sr2lnkrtTuAsSZG_pow_cnt hk hL hnc hη hN hdom _ (fun j => by
      obtain ⟨-, -, h3, h4, -⟩ := sr2lnkrtTuAsSZG_rates hk hL hnc j
      have := sr2LSlack_pos
      linarith)
    (sr2lnkrtTuAsSZG_K_O hk hL hnc)
    (fun j => sr2lnksFS L nc j + sr2lnksOS L nc j + sr2lnksUS L nc j)
    (fun j => (sr2lnkrtTuAsSZG_rates hk hL hnc j).2.1)

/-- **nInd**: `nInd ≤ Cg(h) N^{mix h + σ/4 + Kg(h) η}`. -/
theorem sr2lnkrtTuAsSZG_nInd_bound (hk : L.kind = .nested) (hL : Sr2LaySpecOK S L) {n nc : ℕ}
    (hcap : Sr2lnksCaps L n nc) (hnc : 0 < nc)
    {η : ℚ} (hη : 0 ≤ η) {N : ℕ} (hN : 2 ^ (sr2lnkK L * sr2lnkBp L nc) ≤ N) {es : List ℕ}
    (om : (g : ℕ) → ℕ → Equiv.Perm (Fin (sr2lnksOT L nc g + sr2lnksOS L nc g)))
    (hdom : S.dom (es.map (srExchRate N))) :
    ((sr2lnktNI (sr2lnkdSplitOf L n nc hcap η N es om) (sr2lnksT L nc η N es) : ℕ) : ℝ) ≤
      sr2lcPow (sr2lnkwCg (sr2lnktsHc L) nc η) 0 N
        (L.mix (es.map (srExchRate N)) (sr2lnktsHc L) + sr2LSlack / 4 +
          sr2lnkwKg (sr2lnktsHc L) * η) := by
  rw [sr2lnkts_nInd_eq]
  exact sr2lnkrtTuAsSZG_pow_cnt hk hL hnc hη hN hdom _ (fun j => (sr2lnkts_h_cnt hk hL 0 j).1)
    (sr2lnkts_K_h hk hL) (fun j => (sr2lnksPos L nc j).h - (sr2lnksPos L nc j).yi +
      (sr2lnksPos L nc j).yi) (fun j => (sr2lnkts_h_cnt hk hL nc j).2.2)

end Pow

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
# Nested kind RAM, wTups: the bridge from the row rule to the lab (`ModSr2LayNestedKindRamTuChB2`)

Prefix `sr2lnkrtTuChB`. **`sr2lnkrtTuChB_row_eq`**: the value of the label-aware row rule
`sr2itEncS … (xg, κ) … + PV * vo` (with `xg = b * MKX[..] + (1 - b) * x`, `vo = ρ / 2^|RS|`) is the lab's
`sr2lnktRow … ρ g`. Needs: `x = tagIx a`, `κ_col = famIx a` for the receiving tag word `a`,
the lab `κ = if b then famIx a else a`, `MKX[κ nI + g] = tagIx (mkT κ g)` for `b = 1`.
-/

namespace APSPResearch.Modular.SharedRows

section Geo

variable {L : Sr2LaySpec} {nc : ℕ} {hcap : Sr2lnksCaps L (sr2lnkpN L nc) nc} {om : Sr2lnkxOm L nc}
  {η : ℚ} {N : ℕ} {es : List ℕ}

local notation "Γ" => sr2lnksGeo L (sr2lnkpN L nc) nc hcap η N es om
local notation "Z" => sr2lnkdSplitOf L (sr2lnkpN L nc) nc hcap η N es om

/-- **The row rule is the lab row.** -/
theorem sr2lnkrtTuChB_row_eq (hZ : ∀ g, (Z).hi g ≤ (Γ).tg g ∧ (Z).yi g ≤ (Γ).ch g)
    (t : ℕ) {rad : ℕ} (φ : Fin ((Z).nd t) → Fin rad)
    {FV FT : Sr2lnkrexrF} {Λ : Sr2lnkrexrL} {ks : ℕ → ℕ} (hΛ : Λ.G = L.nb)
    (hks : ∀ g < Λ.G, ks g = (Γ).ks g) (hFV : FV.nk = 2)
    (hwV : ∀ g < Λ.G, ∀ q < 2, FV.w g q = (Γ).wV g q)
    (hbsT : FT.bs Λ t (Γ).Kc ks = sr2lnkretxBT (Z) t)
    (b : Bool) (a l z ρ g xg : ℕ)
    (hg : b = true → g < (sr2lnktYOf (Z) t ((Z).fp t φ)).nInd)
    (hxg : xg = if b then (Z).tagIx t ((sr2lnktYOf (Z) t ((Z).fp t φ)).mkT ((Z).famIx t a) g)
      else (Z).tagIx t a)
    {wd : ℕ → ℕ → ℕ} {dg : ℕ → ℕ}
    (hwd : ∀ s < t, ∀ g' < L.nb, ∀ c < (Γ).Kc, ∀ k < 3, wd ((Z).bIx s g' c) k =
      (Γ).nktRd (sr2lnktF (Γ) t ((Z).fp t φ) (sr2lnktYOf (Z) t ((Z).fp t φ)) b l
        (if b then (Z).famIx t a else a) z ρ 0) s g' c k)
    (hdg : ∀ i, dg i = Sr2lnkdSplit.dig φ i) :
    sr2itEncS (FV.bs Λ t (Γ).Kc ks) (fun i => sr2lnkrtEdXRV (sr2lnkrfTab L nc om)
        (sr2lnkrfMeta L nc) (FT.bs Λ t (Γ).Kc ks) Λ.G (Γ).Kc ((Z).nTag t) ((Z).nFam t)
        ((Z).nBlk t) xg ((Z).famIx t a) wd dg i %
          (FV.bs Λ t (Γ).Kc ks).getD i 1) +
      (Γ).PV t * (ρ / 2 ^ (sr2lnktRS (Γ) t ((Z).fp t φ) (sr2lnktYOf (Z) t ((Z).fp t φ)) b l
        (if b then (Z).famIx t a else a)).card) =
    sr2lnktRow (Γ) t ((Z).fp t φ) (sr2lnktYOf (Z) t ((Z).fp t φ)) b l
      (if b then (Z).famIx t a else a) z ρ g := by
  have hok := sr2lnkt_yOf_ok (t := t) hZ ((Z).fp t φ)
  have hfa : (sr2lnktYOf (Z) t ((Z).fp t φ)).fam ((Γ).tag t a) = (Z).famIx t a :=
    sr2lnkrtEdW5_fx_tag (Z) t a
  have e := sr2lnkrtEdX_R_eq t φ hΛ hks hFV hwV hbsT
    (sr2lnktRT (Γ) (sr2lnktYOf (Z) t ((Z).fp t φ)) b (if b then (Z).famIx t a else a) g)
    (sr2lnktF (Γ) t ((Z).fp t φ) (sr2lnktYOf (Z) t ((Z).fp t φ)) b l
        (if b then (Z).famIx t a else a) z ρ 0) hwd hdg
    (ρ / 2 ^ (sr2lnktRS (Γ) t ((Z).fp t φ) (sr2lnktYOf (Z) t ((Z).fp t φ)) b l
        (if b then (Z).famIx t a else a)).card)
  unfold sr2lnktRow
  rw [← e]
  cases b
  · simp only [sr2lnktRT, Bool.false_eq_true, ite_false] at hxg ⊢
    rw [hxg]
  · have hg' := hg rfl
    simp only [sr2lnktRT, ite_true] at hxg ⊢
    have h2 : (sr2lnktYOf (Z) t ((Z).fp t φ)).fam ((sr2lnktYOf (Z) t ((Z).fp t φ)).mkT
        ((sr2lnktYOf (Z) t ((Z).fp t φ)).fam ((Γ).tag t a)) g) =
        (sr2lnktYOf (Z) t ((Z).fp t φ)).fam ((Γ).tag t a) := (hok.fam_mk a g hg')
    rw [hfa] at h2
    have h3 : (Z).famIx t ((sr2lnktYOf (Z) t ((Z).fp t φ)).mkT ((Z).famIx t a) g) = (Z).famIx t a := h2
    rw [h3, hxg]

end Geo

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
Prefix `sr2lnkrtTuAsASMEZ`. Pure additions; no existing file edited.

## Plan (decision A of NT0)
`body' := Ld ;; ite (load (var (c+19)) = 0) (Empty c) Rest` (`sr2lnkrtTuAsASMEZBody`), `Ld = WP1cLd ..` the loader (it runs Ed and restores the param block),
`c+19` = local `EDG` (`Hdr.hlE`), cell `EDG` = `nE` (`Hdr.hE`), `c+23` = local `TUP` (`Hdr.hlU`).
`Empty c := store (var (c+23)) (const 0) ;; set 0 (var (c+23) + 1)`: writes the tuple count cell `μ TUP := 0` and returns `TEND = TUP + 1`.
Reason for `TEND = TUP+1` (not `TUP`): `Sr2TupMem μ TUP [] = (μ TUP = 0 ∧ _)`; `Sr2TupMemLoc μ' TUP TEND` only transfers cells in `[TUP, TEND)`.
* `sr2lnkrtTuAsASMEZ_tups_nil`: `(sr2lcEdges ..).card = 0 -> fam.tups φ ξ = []` (via `sr2lnkt_trips_len_le`, `sr2ltm_len`; every tuple is the image of an edge).
* `sr2lnkrtTuAsASMEZ_ends_empty`: `Ends (Empty c)` at `⟨loc, μ⟩` in time 7 (no calls: depth is unchanged, `ite` adds NO depth level).
* `sr2lnkrtTuAsASMEZ_ends_comb`: `Ends (Ld ;; ite ..)` from the loader run and the two branches (time `Tld + 5 + T'`).
* `sr2lnkrtTuAsASMEZ_meets`: the combined `Meets`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option maxHeartbeats 4000000

namespace APSPResearch.Modular.SharedRows

open Light

/-- The test `mem[local (c+19)] = 0` (`c+19` holds `EDG`, `mem[EDG] = nE`). Cost 4. -/
def sr2lnkrtTuAsASMEZCond (c : ℕ) : Cond := Cond.eq (Expr.load (Expr.var (c + 19))) (Expr.const 0)

/-- The empty branch: `mem[TUP] := 0; return TUP + 1` (`c+23` holds `TUP`). Cost 7. -/
def sr2lnkrtTuAsASMEZEmpty (c : ℕ) : Stmt :=
  Stmt.store (Expr.var (c + 23)) (Expr.const 0) ;;
    Stmt.set 0 (Expr.op Op.add (Expr.var (c + 23)) (Expr.const 1))

/-- The bypassed body: loader, then `if nE = 0 then Empty else Rest`. -/
def sr2lnkrtTuAsASMEZBody (Ld : Stmt) (c : ℕ) (Rest : Stmt) : Stmt :=
  Ld ;; Stmt.ite (sr2lnkrtTuAsASMEZCond c) (sr2lnkrtTuAsASMEZEmpty c) Rest

theorem sr2lnkrtTuAsASMEZ_ends_empty {lim : Limits} {P : Program} {d c : ℕ} {loc μ : ℕ → ℤ} {TUP : ℕ}
    (hU : loc (c + 23) = TUP) (hs : TUP < lim.space) (hw : (TUP : ℤ) + 1 ≤ lim.word) :
    Ends lim P d (sr2lnkrtTuAsASMEZEmpty c) ⟨loc, μ⟩ 7
      (fun σ => σ.loc 0 = (TUP : ℤ) + 1 ∧ σ.mem = Function.update μ TUP 0) := by
  unfold sr2lnkrtTuAsASMEZEmpty
  have hA : lim.Addr ((Expr.var (c + 23)).val (⟨loc, μ⟩ : State)) := by
    simp only [Expr.val, hU]
    exact ⟨by positivity, by exact_mod_cast hs⟩
  refine Ends.seq 3 4 ?_ (by norm_num)
  refine Ends.store (by simp [Expr.Safe]) (by simp [Expr.Safe]; omega) hA (by simp [Expr.cost]) ?_
  refine Ends.set ?_ (by simp [Expr.cost]) ?_
  · simp only [Expr.Safe, Expr.val, hU, Op.eval, true_and]
    refine ⟨by omega, ?_⟩
    rw [abs_of_nonneg (by positivity)]
    exact hw
  · simp only [Expr.val, hU, Op.eval]
    refine ⟨by simp, ?_⟩
    simp [Expr.val, hU]

theorem sr2lnkrtTuAsASMEZ_ends_comb {lim : Limits} {P : Program} {d c : ℕ} {Ld Rest : Stmt} {σ0 : State}
    {loc μ1 : ℕ → ℤ} {EDG Tld T0 : ℕ} {Q : State → Prop}
    (hld : Ends lim P d Ld σ0 Tld (fun σ => σ = ⟨loc, μ1⟩))
    (hlE : loc (c + 19) = EDG) (hEDG : EDG < lim.space) (hw0 : 0 ≤ lim.word) (hT : Tld + 5 ≤ T0)
    (hE : μ1 EDG = 0 → Ends lim P d (sr2lnkrtTuAsASMEZEmpty c) ⟨loc, μ1⟩ (T0 - Tld - 5) Q)
    (hR : μ1 EDG ≠ 0 → Ends lim P d Rest ⟨loc, μ1⟩ (T0 - Tld - 5) Q) :
    Ends lim P d (sr2lnkrtTuAsASMEZBody Ld c Rest) σ0 T0 Q := by
  unfold sr2lnkrtTuAsASMEZBody
  refine Ends.seq Tld (T0 - Tld) (Ends.mono hld le_rfl ?_) (by omega)
  rintro σ rfl
  have hv : (sr2lnkrtTuAsASMEZCond c).Holds (⟨loc, μ1⟩ : State) ↔ μ1 EDG = 0 := by
    simp [sr2lnkrtTuAsASMEZCond, Cond.Holds, Expr.val, hlE]
  refine Ends.ite (T0 - Tld - 5) ?_ (fun h => hE (hv.1 h)) (fun h => hR (fun h' => h (hv.2 h'))) (by simp [sr2lnkrtTuAsASMEZCond, Cond.cost, Expr.cost]; omega)
  simp only [sr2lnkrtTuAsASMEZCond, Cond.Safe, Expr.Safe, Expr.val, hlE, true_and]
  exact ⟨⟨by omega, by exact_mod_cast hEDG⟩, hw0⟩

/-- Every tuple is the image of an edge: no edges, no tuples. -/
theorem sr2lnkrtTuAsASMEZ_tups_nil {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .nested)
    (hL : Sr2LaySpecOK S L) (nc : ℕ) (om : Sr2lnkxOm L nc) (η : ℚ) (N : ℕ) (es : List ℕ)
    {numR numI numJ w nP : ℕ} (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nP)
    (rd : Sr2lcRd numI w)
    (φ : Fin (sr2lnkraFam S L hk hL nc om η N es inst π rd).nd →
      Fin (sr2lnkraFam S L hk hL nc om η N es inst π rd).rad) (ξ : ℕ → ZMod (2 ^ w))
    (hcard : (sr2lcEdges inst ((sr2lnkraFam S L hk hL nc om η N es inst π rd).pv π)
      ((sr2lnkraFam S L hk hL nc om η N es inst π rd).frame φ)).card = 0) :
    (sr2lnkraFam S L hk hL nc om η N es inst π rd).tups φ ξ = [] := by
  apply List.eq_nil_of_length_eq_zero
  have h := sr2lnkt_trips_len_le (inst := inst) (π := fun j => Fin.castLE (le_max_left _ _) (π j))
    (F := sr2lnkdFrame L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) om η N es (numR := numR) π φ)
    (Γ := sr2lnksGeo L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) η N es om) (t := sr2lnksT L nc η N es)
    (fp := (sr2lnkdSplitOf L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) η N es om).fp (sr2lnksT L nc η N es) φ)
    (Y := sr2lnktYOf (sr2lnkdSplitOf L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) η N es om) (sr2lnksT L nc η N es)
        ((sr2lnkdSplitOf L (sr2lnkpN L nc) nc (sr2lnkp_caps hk hL nc) η N es om).fp (sr2lnksT L nc η N es) φ))
  show (sr2ltmTups _ _ _ _ _ _ _).length = 0
  refine (sr2ltm_len _ _ _ _ _ _ _).trans ?_
  exact Nat.le_zero.mp (h.trans hcard.le)

theorem sr2lnkrtTuAsASMEZ_empty_post {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .nested)
    (hL : Sr2LaySpecOK S L) (nc : ℕ) (om : Sr2lnkxOm L nc) (η : ℚ) (N : ℕ) (es : List ℕ)
    {numR numI numJ w nP : ℕ} (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nP)
    (rd : Sr2lcRd numI w)
    (φ : Fin (sr2lnkraFam S L hk hL nc om η N es inst π rd).nd →
      Fin (sr2lnkraFam S L hk hL nc om η N es inst π rd).rad) (ξ : ℕ → ZMod (2 ^ w))
    (hcard : (sr2lcEdges inst ((sr2lnkraFam S L hk hL nc om η N es inst π rd).pv π)
      ((sr2lnkraFam S L hk hL nc om η N es inst π rd).frame φ)).card = 0)
    {μ0 μ1 : ℕ → ℤ} {TUP bT : ℕ} (hbT : 1 ≤ bT) (hmem : ∀ a < TUP, μ1 a = μ0 a) :
    ∃ TEND : ℕ, (TUP : ℤ) + 1 = (TEND : ℤ) ∧ TUP ≤ TEND ∧ TEND ≤ TUP + bT ∧
      Sr2TupMemLoc (Function.update μ1 TUP 0) TUP TEND ((sr2lnkraFam S L hk hL nc om η N es inst π rd).tups φ ξ) ∧
      ∀ a < TUP, Function.update μ1 TUP 0 a = μ0 a := by
  refine ⟨TUP + 1, by push_cast; ring, by omega, by omega, ?_, ?_⟩
  · rw [sr2lnkrtTuAsASMEZ_tups_nil hk hL nc om η N es inst π rd φ ξ hcard]
    intro μ'' h
    refine ⟨?_, fun t ht => absurd ht (by simp)⟩
    have := h TUP le_rfl (by omega)
    rw [this]; simp
  · intro a ha
    rw [Function.update_of_ne (by omega)]
    exact hmem a ha

/-- **The combined `Meets`.** `hcode`: the body at `i` is the bypassed body. `hld`: the loader run (final state `⟨loc, μ1⟩`). -/
theorem sr2lnkrtTuAsASMEZ_meets {lim : Limits} {P' : Program} {d : ℕ} {μ0 : ℕ → ℤ} {args : List ℤ}
    {R : ℤ → (ℕ → ℤ) → Prop} {T0 i : ℕ} {Ld Rest : Stmt} {c Tld EDG TUP : ℕ} {loc μ1 : ℕ → ℤ}
    (hcode : P'[i]? = some (sr2lnkrtTuAsASMEZBody Ld c Rest))
    (hld : Ends lim P' d Ld ⟨frame args, μ0⟩ Tld (fun σ => σ = ⟨loc, μ1⟩))
    (hlE : loc (c + 19) = EDG) (hlU : loc (c + 23) = TUP)
    (hEDG : EDG < lim.space) (hTUP : TUP < lim.space) (hw : (TUP : ℤ) + 1 ≤ lim.word)
    (hemp : μ1 EDG = 0 → R ((TUP : ℤ) + 1) (Function.update μ1 TUP 0))
    (hTe : μ1 EDG = 0 → Tld + 12 ≤ T0)
    (hne : μ1 EDG ≠ 0 → ∃ T2, Tld + 5 + T2 ≤ T0 ∧
      Ends lim P' d Rest ⟨loc, μ1⟩ T2 (fun σ => R (σ.loc 0) σ.mem)) :
    Meets lim P' i d args μ0 T0 R := by
  refine ⟨_, hcode, ?_⟩
  have hw0 : 0 ≤ lim.word := by omega
  by_cases h0 : μ1 EDG = 0
  · have h12 := hTe h0
    exact sr2lnkrtTuAsASMEZ_ends_comb hld hlE hEDG hw0 (by omega)
      (fun _ => Ends.mono (sr2lnkrtTuAsASMEZ_ends_empty (P := P') (d := d) (μ := μ1) hlU hTUP hw) (by omega)
        (fun σ hσ => by rw [hσ.1, hσ.2]; exact hemp h0))
      (fun h => absurd h0 h)
  · obtain ⟨T2, hT2, hr⟩ := hne h0
    exact sr2lnkrtTuAsASMEZ_ends_comb hld hlE hEDG hw0 (by omega) (fun h => absurd h h0)
      (fun _ => Ends.mono hr (by omega) (fun _ h => h))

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
The extra linear forms are read by the estimator. The nested tuple program may
reuse that region as scratch. The tuple postcondition preserves only addresses
below TUP. Compile both the tuple loader and its embedded edge program with
nX = 0 and ssX = [] for every choice of the estimator's extra forms.
-/

set_option autoImplicit false
namespace APSPResearch.Modular.SharedRows
open Light

theorem sr2lnkrtTuAsASMPrefix_nil (nb nX : ℕ) : Sr2lnkrbXOk nb nX [] := by
  constructor <;> simp

/-- The extra linear forms initialize offsets beyond the base block.
Every offset of the common instruction list is inside the base block. -/
theorem sr2lnkrtTuAsASMPrefix_seg {L : Sr2LaySpec} {nc : ℕ} {η : ℚ} {N nX PB : ℕ}
    {es : List ℕ} {ssX : List Sr2lvkdrLS} {μ : ℕ → ℤ} (hX : Sr2lnkrbXOk L.nb nX ssX)
    (h : Seg μ PB (sr2lnkraPar L nc η nX ssX N es)) :
    Seg μ PB (sr2lnkraPar L nc η 0 [] N es) := by
  have h0 : ∀ i < sr2lnkrmNp L.nb 0,
      sr2lnkrqG0 L (sr2lnkrbSs L nc η ssX) N es i =
      sr2lnkrqG0 L (sr2lnkrbSs L nc η []) N es i := by
    intro i hi
    have hs : ∀ s ∈ ssX, 0 + s.o ≠ i := by
      intro s hmem
      have hl := hX.lo s hmem
      unfold sr2lnkrmNp at hi
      omega
    simp only [sr2lnkrqG0, sr2lnkrbSs, List.append_nil, sr2lvkdrLinMem, List.foldl_append]
    exact sr2lvkdrLinMem_not_mem 0 (sr2lvkdqLf0 L N es) (Nat.log2 N) ssX _ i hs
  have hoff : ∀ u ∈ sr2lnkrbL L nc η, ∀ x ∈ u.offs, x < sr2lnkrmNp L.nb 0 :=
    sr2lnkrm_offs L.nb 0 _ _ _ _ _ _
  have heq := (sr2lkri_congr 0 _ hoff h0).2.2
  intro i hi
  have hi0 : i < sr2lnkrmNp L.nb 0 := by simpa only [sr2lnkraPar, sr2lnkrqPar_length] using hi
  have hix : i < sr2lnkrmNp L.nb nX := by unfold sr2lnkrmNp at *; omega
  rw [sr2lnkrqPar_get h hix, heq i hi0]
  simp [sr2lnkraPar, sr2lnkrqPar]

/-- A TuC proof at the base block suffices at every admissible extension.
The program Q, its arguments, output interval, need and time stay identical. -/
theorem sr2lnkrtTuAsASMPrefix_tu {S : Sr2NodeSpec} {L : Sr2LaySpec} {hk : L.kind = .nested}
    {hL : Sr2LaySpecOK S L} {nc : ℕ} {om : Sr2lnkxOm L nc} {η : ℚ} {Q : Program}
    {i c d nX N0 : ℕ} {ssX : List Sr2lvkdrLS} {need : List ℕ → Need} {T : ℕ → List ℕ → ℕ}
    (hX : Sr2lnkrbXOk L.nb nX ssX)
    (h : Sr2lnkraTuC S L hk hL nc om η Q i (sr2lnkrmNp L.nb 0) c d
      (sr2lnkraPar L nc η 0 []) need T N0) :
    Sr2lnkraTuC S L hk hL nc om η Q i (sr2lnkrmNp L.nb nX) c d
      (sr2lnkraPar L nc η nX ssX) need T N0 := by
  intro lim dp N es numR numI numJ w nP inst μ csr π POOL SLOTS FR PH TUP φ ξ
    hN hpre hpe hdig hfr hph hb hseg hok
  apply h lim dp N es numR numI numJ w nP inst μ csr π POOL SLOTS FR PH TUP φ ξ
    hN hpre hpe hdig hfr hph hb (sr2lnkrtTuAsASMPrefix_seg hX hseg)
  exact hok.mono le_rfl (by unfold sr2lnkrmNp; omega) le_rfl

end APSPResearch.Modular.SharedRows

end
end

module

public import Submission.M11
public import Submission.M19
public import Submission.M22
public import Submission.M23
public import Submission.M24
public import Submission.M27
set_option autoImplicit true
set_option maxHeartbeats 800000


/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/

section

/-!
# Theorem 30 in the light language: limits that are polynomial in N

"Word size", proof of Theorem 30.  For every exponent c of the bound N^c on the entries there are
limits (`lim30`) that the two routines preCore and queryAt can live with (`lim30_ok`) and that are
at most 2^9 ((N + 1) (D + 1))^(20 + 2c) (`small_lim30`).  The exponents are generous: since (10^L)²
≤ N^5, every quantity that depends on L is at most B = (N + 1)^5 (`below`), the block has at most
222 B⁴ cells (`top_sub_le_pow`), and the word bound `word30` is a sum of seven terms, each at most a
small multiple of (N + 1)^(20 + 2c) (`word30_le`).  What the two routines ask of the limits is
`Lim30`, in their specifications.  The polynomial bound is for a block whose base address b0 is at
most 10 (N + 1)³; the end theorems, which put the block behind the input, show this of their b0
(`b0_le`, `wantedB0_le`, `blockAt_le`).
-/

@[expose] public section

namespace Light.Sec4

open ThreeSumApsp ThreeSumApsp.Spec Finset

/-- There are at most `11^L` cubes. -/
theorem card_boxes_le (L m t : ℕ) : (boxes L m t).card ≤ 11 ^ L := by
  have hsymbols : Fintype.card CubeSymbol = 11 := rfl
  calc (boxes L m t).card ≤ (univ : Finset (Cube L)).card := card_filter_le _ _
    _ = 11 ^ L := by rw [card_univ, Fintype.card_fun, hsymbols, Fintype.card_fin]

/-- The number of bands is at most `N + 1`. -/
theorem numBands_le (L m N : ℕ) (hmL : m ≤ L) : numBands L m N ≤ N + 1 := by
  have hband : 1 ≤ bandSize L m :=
    Nat.mul_pos (Nat.sqrt_pos.mpr (Nat.choose_pos hmL)) (Nat.one_le_pow _ _ (by norm_num))
  have hN : N ≤ bandSize L m * N := Nat.le_mul_of_pos_left _ hband
  refine Nat.div_le_of_le_mul ?_
  rw [Nat.mul_add_one]
  omega

/-- `N₀ ≤ N` under the hypotheses of Theorem 30. -/
theorem N0_le_N {p : Sec2.Par} {t : ℕ} (h : Hyp30 p t) : N0 p.L p.m ≤ p.N := by
  have hmL : p.m ≤ p.L := by have := h.L_ge; omega
  have hsqrt : (1 : ℝ) ≤ Real.sqrt (K p.L p.m : ℝ) :=
    Real.one_le_sqrt.2 (by exact_mod_cast Nat.choose_pos hmL)
  exact_mod_cast (le_mul_of_one_le_left (Nat.cast_nonneg _) hsqrt).trans h.N_ge

/-- `D = 4^m ≤ N₀ = 3^{L-m} ≤ N`, since `L ≥ 10 m`. -/
theorem Hyp30.D_le_N {p : Sec2.Par} {t : ℕ} (h : Hyp30 p t) : D p.m ≤ p.N := by
  refine le_trans ?_ (N0_le_N h)
  have hL := h.L_ge
  unfold D N0
  calc 4 ^ p.m ≤ (3 ^ 9) ^ p.m := Nat.pow_le_pow_left (by norm_num) p.m
    _ = 3 ^ (9 * p.m) := by rw [← pow_mul]
    _ ≤ 3 ^ (p.L - p.m) := Nat.pow_le_pow_right (by norm_num) (by omega)

/-- Everything that depends on `L` is at most `B`; see `below` for `B = (N + 1)^5`. -/
structure Below (p : Sec2.Par) (t B : ℕ) : Prop where
  one : 1 ≤ B
  T : 10 ^ p.L ≤ B
  S7 : 7 ^ p.L ≤ B
  L1 : p.L + 1 ≤ B
  tenm : 10 ^ p.m ≤ B
  bx : (boxes p.L p.m t).card ≤ B
  nB : p.nB ≤ B
  N : p.N ≤ B

/-- "Since N ≥ N₀ = 3^{L-m} and L ≥ 10m, we have 10^L ≤ N^{5/2}": so all these quantities are at
most `(10^L)² ≤ N^5`. -/
theorem below {p : Sec2.Par} {t : ℕ} (h : Hyp30 p t) : Below p t ((p.N + 1) ^ 5) := by
  have hmL : p.m ≤ p.L := by have := h.L_ge; omega
  have hsq := Theorem30.ten_pow_le p.L p.m p.N h.L_ge (N0_le_N h)
  have hN5 : p.N ^ 5 ≤ (p.N + 1) ^ 5 := Nat.pow_le_pow_left (by omega) 5
  have hten : 10 ^ p.L ≤ (10 ^ p.L) ^ 2 := Nat.le_self_pow (by norm_num) _
  have hT : 10 ^ p.L ≤ (p.N + 1) ^ 5 := by omega
  have hN1 : p.N + 1 ≤ (p.N + 1) ^ 5 := Nat.le_self_pow (by norm_num) _
  have hL1 : p.L + 1 ≤ (p.L + 1) ^ 2 := Nat.le_self_pow (by norm_num) _
  have h11 : 11 ^ p.L ≤ (10 ^ p.L) ^ 2 := by
    rw [← pow_mul, mul_comm, pow_mul]
    exact Nat.pow_le_pow_left (by norm_num) _
  exact ⟨by omega, hT, (Nat.pow_le_pow_left (by norm_num) _).trans hT,
    (hL1.trans (succ_sq_le_ten_pow p.L)).trans hT,
    (Nat.pow_le_pow_right (by norm_num) hmL).trans hT,
    (card_boxes_le _ _ _).trans (by omega), (numBands_le p.L p.m p.N hmL).trans hN1, by omega⟩

/-- The length of the block is at most `222 B⁴`. -/
theorem top_sub_le_pow {p : Sec2.Par} {t B : ℕ} (h : Hyp30 p t) (hB : Below p t B) (b0 : ℕ) :
    top p t b0 - b0 ≤ 222 * B ^ 4 := by
  have hmL : p.m ≤ p.L := by have := h.L_ge; omega
  have hL1 : 1 ≤ p.L := by have := h.L_ge; have := h.m_pos; omega
  obtain ⟨hone, hT, -, hL, -, hbx, hnB, hN⟩ := hB
  have hshared := sharedEnd_sub_le p b0 hL1 hmL
  rw [top_sub_eq]
  generalize p.sharedEnd b0 - b0 = E at *
  generalize (boxes p.L p.m t).card = bx at *
  generalize p.nB = nB at *
  generalize 10 ^ p.L = T at *
  -- each product of two of the quantities is at most B², and so on
  have hNL : p.N * (p.L + 1) ≤ B * B := Nat.mul_le_mul hN hL
  have hnT : nB * T ≤ B * B := Nat.mul_le_mul hnB hT
  have hnn : nB * nB ≤ B * B := Nat.mul_le_mul hnB hnB
  have hLb : p.L * bx ≤ B * B := Nat.mul_le_mul (by omega) hbx
  have htries : nB * nB * (11 * (1 + p.L * bx)) ≤ B * B * (11 * (B + B * B)) :=
    Nat.mul_le_mul hnn (by omega)
  -- and every power of B up to the fourth is at most B⁴
  have hpow : ∀ j ≤ 4, B ^ j ≤ B ^ 4 := fun j hj => Nat.pow_le_pow_right hone hj
  have hB0 := hpow 0 (by norm_num)
  have hB1 := hpow 1 (by norm_num)
  have hB2 := hpow 2 (by norm_num)
  have hB3 := hpow 3 (by norm_num)
  rw [pow_zero] at hB0
  rw [pow_one] at hB1
  rw [show B ^ 2 = B * B by ring] at hB2
  rw [show B ^ 3 = B * B * B by ring] at hB3
  rw [show B * B * (11 * (B + B * B)) = 11 * (B * B * B) + 11 * B ^ 4 by ring] at htries
  omega

/-- The word bound: the sum of everything that has to fit in a word. -/
def word30 (p : Sec2.Par) (t b0 c : ℕ) : ℕ :=
  top p t b0 + 100 + 10 ^ p.m * ((7 ^ p.L * p.N ^ c) * (7 ^ p.L * p.N ^ c))
    + 7 ^ (p.L + 1) * p.N ^ c + 10 ^ (p.L + 1) + p.N ^ c + p.L

/-- Each summand is below the word bound. -/
theorem word30_parts (p : Sec2.Par) (t b0 c : ℕ) :
    top p t b0 ≤ word30 p t b0 c ∧ 100 ≤ word30 p t b0 c ∧
      10 ^ p.m * ((7 ^ p.L * p.N ^ c) * (7 ^ p.L * p.N ^ c)) ≤ word30 p t b0 c ∧
      7 ^ (p.L + 1) * p.N ^ c ≤ word30 p t b0 c ∧ 10 ^ (p.L + 1) ≤ word30 p t b0 c ∧
      p.N ^ c ≤ word30 p t b0 c ∧ p.L + 10 ≤ word30 p t b0 c := by
  unfold word30
  generalize 10 ^ p.m * ((7 ^ p.L * p.N ^ c) * (7 ^ p.L * p.N ^ c)) = value
  generalize 7 ^ (p.L + 1) * p.N ^ c = enc
  generalize 10 ^ (p.L + 1) = pow
  generalize p.N ^ c = entry
  omega

/-- The limits of Theorem 30. -/
def lim30 (p : Sec2.Par) (t b0 c : ℕ) : Limits := ⟨(word30 p t b0 c : ℤ), top p t b0, p.L + 10⟩

/-- The two routines can live with these limits. -/
theorem lim30_ok (p : Sec2.Par) (t b0 c : ℕ) :
    Lim30 (lim30 p t b0 c) p t b0 ((p.N : ℤ) ^ c) := by
  obtain ⟨htop, hconst, hvalue, henc, hpow, -, -⟩ := word30_parts p t b0 c
  refine ⟨⟨?_, ?_⟩, le_rfl, ?_, ?_, ?_⟩ <;> change _ ≤ ((word30 p t b0 c : ℕ) : ℤ)
  · exact_mod_cast htop
  · exact_mod_cast hconst
  · exact_mod_cast hvalue
  · exact_mod_cast henc
  · exact_mod_cast hpow

/-- A number that is at most the base address of the block, or at most `L`, fits in a word. -/
theorem cast_le_word30 (p : Sec2.Par) (t b0 c : ℕ) {z : ℕ} (hz : z ≤ b0 ∨ z ≤ p.L) :
    (z : ℤ) ≤ (lim30 p t b0 c).word := by
  obtain ⟨htop, -, -, -, -, -, hL⟩ := word30_parts p t b0 c
  have hle := base_le_top p t b0
  exact Int.ofNat_le.2 (by omega)

/-- The bound `N^c` on the entries fits in a word. -/
theorem pow_le_word30 (p : Sec2.Par) (t b0 c : ℕ) : ((p.N ^ c : ℕ) : ℤ) ≤ (lim30 p t b0 c).word :=
  Int.ofNat_le.2 (word30_parts p t b0 c).2.2.2.2.2.1

/-- The parameters `m`, `L`, `t`, which stand in the input, fit in a word. -/
theorem abs_params_le_word30 {m L t : ℕ} (N b0 c : ℕ) (hmL : m ≤ L) (ht : t ≤ m) :
    ∀ v ∈ [(m : ℤ), (L : ℤ), (t : ℤ)], |v| ≤ (lim30 ⟨L, m, N⟩ t b0 c).word := by
  intro v hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl <;> rw [abs_of_nonneg (by positivity)] <;>
    exact cast_le_word30 ⟨L, m, N⟩ t b0 c (Or.inr (by change _ ≤ L; omega))

/-- The word bound is polynomial in `N`. -/
theorem word30_le {p : Sec2.Par} {t : ℕ} (h : Hyp30 p t) (b0 c : ℕ)
    (hb0 : b0 ≤ 10 * (p.N + 1) ^ 3) : word30 p t b0 c ≤ 512 * (p.N + 1) ^ (20 + 2 * c) := by
  obtain ⟨A, hA⟩ : ∃ A, A = p.N + 1 := ⟨_, rfl⟩
  have hblock := top_sub_le_pow h (below h) b0
  obtain ⟨-, hT, hS, hL, hm, -, -, -⟩ := below h
  rw [← hA] at hT hS hL hm hblock hb0 ⊢
  have hentry : p.N ^ c ≤ A ^ c := Nat.pow_le_pow_left (by omega) c
  -- every power of A up to the exponent 20 + 2c is at most Q
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = A ^ (20 + 2 * c) := ⟨_, rfl⟩
  have hup : ∀ j, j ≤ 20 + 2 * c → A ^ j ≤ Q := fun j hj =>
    hQ ▸ Nat.pow_le_pow_right (by omega) hj
  rw [← hQ]
  have hblockQ : (A ^ 5) ^ 4 ≤ Q := by rw [← pow_mul]; exact hup _ (by omega)
  have hbaseQ : A ^ 3 ≤ Q := hup _ (by omega)
  have honeQ : 1 ≤ Q := (hup 0 (by omega)).trans' (by rw [pow_zero])
  have hvalueQ : 10 ^ p.m * ((7 ^ p.L * p.N ^ c) * (7 ^ p.L * p.N ^ c)) ≤ Q :=
    calc 10 ^ p.m * ((7 ^ p.L * p.N ^ c) * (7 ^ p.L * p.N ^ c))
        ≤ A ^ 5 * ((A ^ 5 * A ^ c) * (A ^ 5 * A ^ c)) :=
          Nat.mul_le_mul hm (Nat.mul_le_mul (Nat.mul_le_mul hS hentry) (Nat.mul_le_mul hS hentry))
      _ = A ^ (15 + 2 * c) := by ring
      _ ≤ Q := hup _ (by omega)
  have hencQ : 7 ^ (p.L + 1) * p.N ^ c ≤ 7 * Q :=
    calc 7 ^ (p.L + 1) * p.N ^ c = 7 * (7 ^ p.L * p.N ^ c) := by ring
      _ ≤ 7 * (A ^ 5 * A ^ c) := Nat.mul_le_mul_left _ (Nat.mul_le_mul hS hentry)
      _ = 7 * A ^ (5 + c) := by ring
      _ ≤ 7 * Q := Nat.mul_le_mul_left _ (hup _ (by omega))
  have hpowQ : 10 ^ (p.L + 1) ≤ 10 * Q :=
    calc 10 ^ (p.L + 1) = 10 * 10 ^ p.L := by ring
      _ ≤ 10 * A ^ 5 := Nat.mul_le_mul_left _ hT
      _ ≤ 10 * Q := Nat.mul_le_mul_left _ (hup _ (by omega))
  have hentryQ : p.N ^ c ≤ Q := hentry.trans (hup _ (by omega))
  have hLQ : p.L ≤ Q := le_trans (by omega) (hL.trans (hup _ (by omega)))
  -- 10 + 222 + 100 + 1 + 7 + 10 + 1 + 1 ≤ 512
  unfold word30
  generalize 10 ^ p.m * ((7 ^ p.L * p.N ^ c) * (7 ^ p.L * p.N ^ c)) = value at *
  generalize 7 ^ (p.L + 1) * p.N ^ c = enc at *
  generalize 10 ^ (p.L + 1) = pow at *
  generalize p.N ^ c = entry at *
  omega

/-- **The limits of Theorem 30 are polynomial in `N`.** -/
theorem small_lim30 {p : Sec2.Par} {t : ℕ} (h : Hyp30 p t) (b0 c : ℕ)
    (hb0 : b0 ≤ 10 * (p.N + 1) ^ 3) : Small 9 (20 + 2 * c) [p.N, p.D] (lim30 p t b0 c) := by
  obtain ⟨htop, -, -, -, -, -, hdepth⟩ := word30_parts p t b0 c
  have hword : word30 p t b0 c ≤ polyBound 9 (20 + 2 * c) [p.N, p.D] := by
    refine (word30_le h b0 c hb0).trans ?_
    rw [show polyBound 9 (20 + 2 * c) [p.N, p.D] = 512 * ((p.N + 1) * (p.D + 1)) ^ (20 + 2 * c) by
      simp [polyBound]]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_mul_of_pos_right _ (by omega)) _)
  exact ⟨Int.natCast_nonneg _, Int.ofNat_le.2 hword, htop.trans hword, hdepth.trans hword⟩

end Light.Sec4

end
end

section

/-!
# Section 4.4: the limits of the programs with rational parameters

`lim31` gives the limits within which the programs run, in two regimes: for m < m₀ queries compute
inner products; for m ≥ m₀ the limits are those of Theorem 30 plus the numbers formed in the
computation of L and t. They are what the programs need (`lim31_ok`), they allow exactly the cells
of the structure (`lim31_space`), and they are polynomial in N (`small_lim31`): every summand is at
most a constant, which depends on the parameters only, times ((N + 1) (D₀ + 1))^(20 + 2c).
-/

@[expose] public section

namespace Light.Sec4

open ThreeSumApsp ThreeSumApsp.Spec ThreeSumApsp.WordRam

/-! ## The limits -/

/-- The numbers that the computation of L and t and the comparison with the threshold form. -/
def extraWord31 (G : RatParams) (D₀ : ℕ) : ℕ := G.a * logFour D₀ + G.b + G.p * logFour D₀ + G.q +
    G.m₀

/-- The word bound when m is below the threshold. -/
def wordSmall31 (G : RatParams) (N D₀ fr c : ℕ) : ℕ :=
  fr + 3 + 100 + 4 ^ logFour D₀ + extraWord31 G D₀ + D₀ * (N ^ c * N ^ c) + N ^ c

/-- The word bound of Theorem 30 at the parameters of the programs. -/
private abbrev word30At (G : RatParams) (N D₀ fr c : ℕ) : ℕ :=
  word30 (parOf G N D₀) (switchOf31 G D₀) (blockAt N D₀ fr) c

/-- The limits of the programs. -/
def lim31 (G : RatParams) (N D₀ fr c : ℕ) : Limits :=
  if logFour D₀ < G.m₀ then ⟨(wordSmall31 G N D₀ fr c : ℤ), fr + 3, G.L G.m₀ + 10⟩
  else ⟨((word30 (parOf G N D₀) (switchOf31 G D₀) (blockAt N D₀ fr) c + extraWord31 G D₀ : ℕ) : ℤ),
    G.blockEnd N D₀ fr, G.L (logFour D₀) + 10⟩

/-- Larger words do no harm. -/
theorem Lim30.of_word_le {w w' : ℤ} {sp dp : ℕ} {p : Sec2.Par} {t b0 : ℕ} {U : ℤ}
    (h : Lim30 ⟨w, sp, dp⟩ p t b0 U) (hw : w ≤ w') : Lim30 ⟨w', sp, dp⟩ p t b0 U :=
  ⟨⟨h.std.space_le.trans hw, h.std.const_le.trans hw⟩, h.space, h.value.trans hw, h.enc.trans hw,
    h.pow.trans hw⟩

theorem lim31_small {G : RatParams} {D₀ : ℕ} (h : logFour D₀ < G.m₀) (N fr c : ℕ) :
    lim31 G N D₀ fr c = ⟨(wordSmall31 G N D₀ fr c : ℤ), fr + 3, G.L G.m₀ + 10⟩ :=
  if_pos h

theorem lim31_large {G : RatParams} {D₀ : ℕ} (h : ¬ logFour D₀ < G.m₀) (N fr c : ℕ) :
    lim31 G N D₀ fr c =
      ⟨((word30 (parOf G N D₀) (switchOf31 G D₀) (blockAt N D₀ fr) c + extraWord31 G D₀ : ℕ) : ℤ),
        G.blockEnd N D₀ fr, G.L (logFour D₀) + 10⟩ :=
  if_neg h

/-- Below the threshold every number that the programs form is a summand of the word bound. -/
private theorem lim31_ok_small {G : RatParams} {D₀ : ℕ} (h : logFour D₀ < G.m₀) (N fr c : ℕ) :
    Lim31 ⟨(wordSmall31 G N D₀ fr c : ℤ), fr + 3, G.L G.m₀ + 10⟩ G N D₀ fr ((N : ℤ) ^ c) := by
  have sum : wordSmall31 G N D₀ fr c = fr + 3 + 100 + 4 ^ logFour D₀ +
      (G.a * logFour D₀ + G.b + G.p * logFour D₀ + G.q + G.m₀) + D₀ * (N ^ c * N ^ c) + N ^ c := rfl
  refine {
    std := ⟨?_, ?_⟩
    space := (if_pos h).le
    pow := ?_
    mword := ?_
    m0word := ?_
    ip := ?_
    large := fun h' => absurd h' (by omega) }
  all_goals
    dsimp only
    norm_cast
    generalize 4 ^ logFour D₀ = pow4 at *
    omega

/-- From the threshold on the word bound of Theorem 30 covers 4^m and the inner products, and the
numbers on the way to L and t are added to it. -/
private theorem lim31_ok_large {G : RatParams} {D₀ : ℕ} (h : ¬ logFour D₀ < G.m₀) (N fr c : ℕ) :
    Lim31 ⟨((word30At G N D₀ fr c + extraWord31 G D₀ : ℕ) : ℤ), G.blockEnd N D₀ fr,
      G.L (logFour D₀) + 10⟩ G N D₀ fr ((N : ℤ) ^ c) := by
  have hok := Lim30.of_word_le (w' := ((word30At G N D₀ fr c + extraWord31 G D₀ : ℕ) : ℤ))
    (lim30_ok (parOf G N D₀) (switchOf31 G D₀) (blockAt N D₀ fr) c)
        (by exact_mod_cast Nat.le_add_right _ _)
  obtain ⟨-, -, hvalue, -, hpow, -, -⟩ := word30_parts (parOf G N D₀) (switchOf31 G D₀)
      (blockAt N D₀ fr) c
  have extra : extraWord31 G D₀ = G.a * logFour D₀ + G.b + G.p * logFour D₀ + G.q + G.m₀ := rfl
  -- 4^m ≤ 10^m ≤ 10^(L + 1)
  have h4 : 4 ^ logFour D₀ ≤ 10 ^ logFour D₀ := Nat.pow_le_pow_left (by norm_num) _
  have h10 : 10 ^ logFour D₀ ≤ 10 ^ (G.L (logFour D₀) + 1) :=
    Nat.pow_le_pow_right (by norm_num) (by have := G.ten_le_L (logFour D₀); omega)
  -- D₀ U² ≤ 10^m (7^L U)²
  have hU : N ^ c ≤ 7 ^ G.L (logFour D₀) * N ^ c := Nat.le_mul_of_pos_left _ (by positivity)
  have hip : D₀ * (N ^ c * N ^ c) ≤ word30At G N D₀ fr c :=
    (Nat.mul_le_mul ((le_D_logFour D₀).trans h4) (Nat.mul_le_mul hU hU)).trans hvalue
  have hpow4 : 4 ^ logFour D₀ ≤ word30At G N D₀ fr c := h4.trans (h10.trans hpow)
  refine {
    std := hok.std
    space := (if_neg h).le
    pow := ?_
    mword := ?_
    m0word := ?_
    ip := ?_
    large := fun _ => hok }
  all_goals
    dsimp only
    norm_cast
    omega

/-- The limits are what the programs need. -/
theorem lim31_ok (G : RatParams) (N D₀ fr c : ℕ) :
    Lim31 (lim31 G N D₀ fr c) G N D₀ fr ((N : ℤ) ^ c) := by
  by_cases h : logFour D₀ < G.m₀
  · exact lim31_small h N fr c ▸ lim31_ok_small h N fr c
  · exact lim31_large h N fr c ▸ lim31_ok_large h N fr c

/-- The limits allow for the nesting of calls and for the numbers of the input. -/
theorem lim31_facts (G : RatParams) (N D₀ fr c : ℕ) :
    G.L (logFour D₀) + 10 ≤ (lim31 G N D₀ fr c).depth ∧ (N : ℤ) ^ c ≤ (lim31 G N D₀ fr c).word := by
  by_cases h : logFour D₀ < G.m₀
  · rw [lim31_small h]
    have hentry : N ^ c ≤ wordSmall31 G N D₀ fr c := Nat.le_add_left _ _
    exact ⟨Nat.add_le_add_right (G.L_mono h.le) 10, by dsimp only; exact_mod_cast hentry⟩
  · rw [lim31_large h]
    obtain ⟨-, -, -, -, -, hentry, -⟩ := word30_parts (parOf G N D₀) (switchOf31 G D₀)
        (blockAt N D₀ fr) c
    have hentry' : N ^ c ≤ word30At G N D₀ fr c + extraWord31 G D₀ := hentry.trans
        (Nat.le_add_right _ _)
    exact ⟨le_rfl, by dsimp only; exact_mod_cast hentry'⟩

/-! ## The limits are polynomial in N

All limits are at most `slopeConst31 G` times the polynomial B = ((N + 1) (D₀ + 1))^(20 + 2c): the
summands that grow with N and D₀ are at most a numeral times B, and each summand that depends on the
parameters only occurs in `slopeConst31 G`. -/

/-- The constant factor in the polynomial bound on the limits; it depends on the parameters only. -/
def slopeConst31 (G : RatParams) : ℕ :=
  1200 + 4 ^ G.m₀ + 4 * (G.a + G.p) * (G.m₀ + 1) + G.b + G.q + G.m₀ + G.L G.m₀

/-- The exponent of two in the polynomial bound on the limits: the number of binary digits of the
constant factor. -/
def slopeExp31 (G : RatParams) : ℕ := Nat.size (slopeConst31 G)

theorem nine_le_slopeExp31 (G : RatParams) : 9 ≤ slopeExp31 G := by
  refine Nat.lt_size.2 ?_
  unfold slopeConst31
  generalize 4 ^ G.m₀ = x1
  generalize 4 * (G.a + G.p) * (G.m₀ + 1) = x2
  norm_num
  omega

/-- The base address of the block of Theorem 30 is polynomial in N, for a free pointer behind an
input of 3 + 2 N D₀ + 3 w cells, w ≤ N². -/
theorem blockAt_le {D₀ N w : ℕ} (hD : 1 ≤ D₀) (hDN : D₀ ≤ N) (hw : w ≤ N * N) :
    blockAt N D₀ (3 + 2 * (N * D₀) + 3 * w) ≤ 10 * (N + 1) ^ 3 := by
  have h4 := Nat.pow_clog_le_mul (b := 4) (by norm_num) hD
  change 3 + 2 * (N * D₀) + 3 * w + 3 + N * 4 ^ Nat.clog 4 D₀ + N * 4 ^ Nat.clog 4 D₀ ≤ _
  generalize 4 ^ Nat.clog 4 D₀ = F at *
  -- N D₀ ≤ N² and N 4^m ≤ 4 N D₀; the right side is 10 N³ + 30 N² + 30 N + 10
  have hND : N * D₀ ≤ N * N := Nat.mul_le_mul_left _ hDN
  have hNF : N * F ≤ 4 * (N * D₀) := (Nat.mul_le_mul_left _ h4).trans_eq (by ring)
  have hcube : 10 * (N + 1) ^ 3 = 10 * (N * N * N) + 30 * (N * N) + 30 * N + 10 := by ring
  omega

section poly

variable {G : RatParams} {N D₀ fr c : ℕ}

/-- The polynomial B = ((N + 1) (D₀ + 1))^(20 + 2c). -/
private def limPoly31 (N D₀ c : ℕ) : ℕ := ((N + 1) * (D₀ + 1)) ^ (20 + 2 * c)

private theorem pow_le_limPoly31 {x j : ℕ} (hx : x ≤ (N + 1) * (D₀ + 1)) (hj : j ≤ 20 + 2 * c) :
    x ^ j ≤ limPoly31 N D₀ c :=
  (Nat.pow_le_pow_left hx j).trans (Nat.pow_le_pow_right (Nat.mul_pos N.succ_pos D₀.succ_pos) hj)

private theorem le_mul_limPoly31 (N D₀ c x : ℕ) : x ≤ x * limPoly31 N D₀ c :=
  Nat.le_mul_of_pos_right _ (Nat.pow_pos (Nat.mul_pos N.succ_pos D₀.succ_pos))

private theorem N_le_base (N D₀ : ℕ) : N + 1 ≤ (N + 1) * (D₀ + 1) :=
  Nat.le_mul_of_pos_right _ D₀.succ_pos

private theorem D_le_base (N D₀ : ℕ) : D₀ + 1 ≤ (N + 1) * (D₀ + 1) :=
  Nat.le_mul_of_pos_left _ N.succ_pos

/-- The constant times B, summand by summand. -/
private theorem slopeConst31_mul (G : RatParams) (B : ℕ) :
    slopeConst31 G * B = 1200 * B + 4 ^ G.m₀ * B + 4 * (G.a + G.p) * (G.m₀ + 1) * B + G.b * B + G.q
        * B +
      G.m₀ * B + G.L G.m₀ * B := by
  unfold slopeConst31
  ring

/-- Limits below the constant times B are small. -/
private theorem small_of_le {w sp dp : ℕ} (hw : w ≤ slopeConst31 G * limPoly31 N D₀ c)
    (hsp : sp ≤ slopeConst31 G * limPoly31 N D₀ c) (hdp : dp ≤ slopeConst31 G * limPoly31 N D₀ c) :
    Small (slopeExp31 G) (20 + 2 * c) [N, D₀] ⟨(w : ℤ), sp, dp⟩ := by
  have hfin :
      slopeConst31 G * limPoly31 N D₀ c ≤ polyBound (slopeExp31 G) (20 + 2 * c) [N, D₀] := by
    rw [show polyBound (slopeExp31 G) (20 + 2 * c) [N, D₀] = 2 ^ slopeExp31 G * limPoly31 N D₀ c by
      simp [polyBound, limPoly31]]
    exact Nat.mul_le_mul_right _ (Nat.lt_size_self (slopeConst31 G)).le
  exact ⟨Int.natCast_nonneg w, Int.ofNat_le.2 (hw.trans hfin), hsp.trans hfin, hdp.trans hfin⟩

/-- The numbers a m and p m on the way to L and t. -/
private theorem am_add_pm_le (G : RatParams) {m B : ℕ} (hm : m ≤ 4 * (G.m₀ + 1) * B) :
    G.a * m + G.p * m ≤ 4 * (G.a + G.p) * (G.m₀ + 1) * B :=
  calc G.a * m + G.p * m = (G.a + G.p) * m := by ring
    _ ≤ (G.a + G.p) * (4 * (G.m₀ + 1) * B) := Nat.mul_le_mul_left _ hm
    _ = 4 * (G.a + G.p) * (G.m₀ + 1) * B := by ring

/-- The word bound below the threshold. -/
private theorem wordSmall31_le (h : logFour D₀ < G.m₀) (hfr : fr + 3 ≤ 10 * limPoly31 N D₀ c) :
    wordSmall31 G N D₀ fr c ≤ slopeConst31 G * limPoly31 N D₀ c := by
  have up := le_mul_limPoly31 N D₀ c
  have hN := N_le_base N D₀
  have hD := D_le_base N D₀
  have hentry : N ^ c ≤ limPoly31 N D₀ c := pow_le_limPoly31 (by omega) (by omega)
  have hip : D₀ * (N ^ c * N ^ c) ≤ limPoly31 N D₀ c :=
    calc D₀ * (N ^ c * N ^ c)
        ≤ (N + 1) * (D₀ + 1) * (((N + 1) * (D₀ + 1)) ^ c * ((N + 1) * (D₀ + 1)) ^ c) :=
          Nat.mul_le_mul (by omega) (Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) c)
            (Nat.pow_le_pow_left (by omega) c))
      _ = ((N + 1) * (D₀ + 1)) ^ (1 + c + c) := by ring
      _ ≤ limPoly31 N D₀ c := pow_le_limPoly31 le_rfl (by omega)
  have h4 : 4 ^ logFour D₀ ≤ 4 ^ G.m₀ * limPoly31 N D₀ c :=
    (Nat.pow_le_pow_right (by norm_num) h.le).trans (up _)
  have ham := am_add_pm_le G (m := logFour D₀) (B := limPoly31 N D₀ c)
    (by have := up (4 * (G.m₀ + 1)); omega)
  have hb := up G.b
  have hq := up G.q
  have hm₀ := up G.m₀
  -- fr + 3 ≤ 10 B, 100 ≤ 100 B, and two summands are at most B
  have h100 := up 100
  rw [slopeConst31_mul]
  unfold wordSmall31 extraWord31
  omega

/-- The word bound from the threshold on. -/
private theorem word30At_add_le (hD : 1 ≤ D₀) (hb0 : blockAt N D₀ fr ≤ 10 * (N + 1) ^ 3)
    (hyp : G.Hyp N D₀) :
    word30At G N D₀ fr c + extraWord31 G D₀ ≤ slopeConst31 G * limPoly31 N D₀ c := by
  have up := le_mul_limPoly31 N D₀ c
  have hword : word30At G N D₀ fr c ≤ 512 * limPoly31 N D₀ c :=
    (word30_le hyp (blockAt N D₀ fr) c hb0).trans
      (Nat.mul_le_mul_left _ (pow_le_limPoly31 (N_le_base N D₀) le_rfl))
  -- m ≤ 4 D₀ ≤ 4 B
  have hm : logFour D₀ ≤ 4 * limPoly31 N D₀ c := by
    have h1 : logFour D₀ ≤ 4 * D₀ := logFour_le_four_mul hD
    have h2 : (N + 1) * (D₀ + 1) ≤ limPoly31 N D₀ c := by
      simpa using pow_le_limPoly31 (c := c) (j := 1) (le_refl ((N + 1) * (D₀ + 1))) (by omega)
    have := D_le_base N D₀
    omega
  have ham := am_add_pm_le G (m := logFour D₀) (B := limPoly31 N D₀ c)
    (hm.trans (Nat.mul_le_mul_right _ (by omega)))
  have hb := up G.b
  have hq := up G.q
  have hm₀ := up G.m₀
  rw [slopeConst31_mul]
  unfold extraWord31
  omega

end poly

/-- **The limits are polynomial in N.** -/
theorem small_lim31 {G : RatParams} {N D₀ fr : ℕ} (c : ℕ) (hD : 1 ≤ D₀) (_ : D₀ ≤ N)
    (hb0 : blockAt N D₀ fr ≤ 10 * (N + 1) ^ 3)
    (hyp : G.m₀ ≤ logFour D₀ → G.Hyp N D₀) :
    Small (slopeExp31 G) (20 + 2 * c) [N, D₀] (lim31 G N D₀ fr c) := by
  by_cases h : logFour D₀ < G.m₀
  · have hfr : fr + 3 ≤ 10 * limPoly31 N D₀ c := by
      have h1 : fr + 3 ≤ blockAt N D₀ fr := by unfold blockAt; omega
      have h2 : (N + 1) ^ 3 ≤ limPoly31 N D₀ c := pow_le_limPoly31 (N_le_base N D₀) (by omega)
      omega
    have hword := wordSmall31_le (G := G) h hfr
    have hdepth : G.L G.m₀ + 10 ≤ slopeConst31 G * limPoly31 N D₀ c :=
      le_trans (by unfold slopeConst31; generalize 4 ^ G.m₀ = pow4; omega)
          (le_mul_limPoly31 N D₀ c (slopeConst31 G))
    have hspace : fr + 3 ≤ wordSmall31 G N D₀ fr c := by
      unfold wordSmall31
      generalize 4 ^ logFour D₀ = pow4
      omega
    rw [lim31_small h]
    exact small_of_le hword (hspace.trans hword) hdepth
  · have hword := word30At_add_le (c := c) hD hb0 (hyp (by omega))
    obtain ⟨htop, -, -, -, -, -, hdepth⟩ :=
      word30_parts (parOf G N D₀) (switchOf31 G D₀) (blockAt N D₀ fr) c
    rw [lim31_large h]
    exact small_of_le hword ((htop.trans (Nat.le_add_right _ _)).trans hword)
      ((hdepth.trans (Nat.le_add_right _ _)).trans hword)


/-! ## Cells and natural numbers -/

/-- The limits allow exactly the cells of the structure. -/
theorem lim31_space (G : RatParams) (N D₀ fr c : ℕ) :
    (lim31 G N D₀ fr c).space = structEnd G N D₀ fr := by
  unfold lim31 structEnd
  split_ifs <;> rfl

/-- A natural number up to the free pointer fits in a word. -/
theorem lim31_natCast_le (G : RatParams) (N D₀ fr c : ℕ) {z : ℕ} (hz : z ≤ fr) :
    (z : ℤ) ≤ (lim31 G N D₀ fr c).word := by
  have hlim := lim31_ok G N D₀ fr c
  have hz' : z ≤ (lim31 G N D₀ fr c).space :=
    le_trans (by have := add_three_le_structEnd G N D₀ fr; omega) hlim.space
  exact le_trans (by exact_mod_cast hz') hlim.std.space_le


end Light.Sec4

end
end

section

/-!
# Section 4.4: the costs of the programs with rational parameters

Bounds for the time and the space of the preprocessing and for the time of a query. `CostsWithin`
says of two bounds tp and tq that they dominate the two costs of Theorem 30. A quantity that is
bounded for m < m₀ and within a constant times a cost for m ≥ m₀ is then within a constant times the
bound (`exists_le_of_small_of_large`). The overheads are absorbed by the cost expression (8) of
Theorem 30: padding, copying and filling cost O(N 4^m), and N 4^m ≤ N 10^L/(√K N₀), because K N₀ 4^m
≤ 7^L (`N_mul_pow_le_cost8`); computing L and t costs O(L). For m < m₀ everything is bounded by a
constant. This gives the results that the end theorems use: `exists_tPre31_le`,
`exists_tQuery31_le`, `exists_tOffline32_le`, `exists_structEnd_sub_le`, `exists_lim31_depth_le`.
-/

@[expose] public section

namespace Light.Sec4

open ThreeSumApsp ThreeSumApsp.Spec ThreeSumApsp.WordRam

section
variable (G : RatParams)

/-- **The two bounds dominate the two costs**, at the sizes N and D: sizes and bounds are at least
1, D ≤ N, and from the threshold on the hypotheses of Theorem 30 hold and its two cost expressions,
(8) and L ∑ α_d, are at most C tp and C tq. -/
structure CostsWithin (C : ℝ) (N D₀ : ℕ) (tp tq : ℝ) : Prop where
  one_le_N : 1 ≤ N
  one_le_D : 1 ≤ D₀
  D_le_N : D₀ ≤ N
  one_le_pre : 1 ≤ tp
  one_le_query : 1 ≤ tq
  above : G.m₀ ≤ logFour D₀ → Hyp30 (parOf G N D₀) (switchOf31 G D₀) ∧
    cost8 (G.L (logFour D₀)) (logFour D₀) (switchOf31 G D₀) N ≤ C * tp ∧
    costQuery (G.L (logFour D₀)) (logFour D₀) (switchOf31 G D₀) ≤ C * tq

variable {G} in
/-- For m ≥ m₀ the hypotheses of Theorem 30 hold. -/
theorem CostsWithin.hyp {C : ℝ} {N D₀ : ℕ} {tp tq : ℝ} (h : CostsWithin G C N D₀ tp tq)
    (hm : G.m₀ ≤ logFour D₀) : G.Hyp N D₀ :=
  (h.above hm).1

variable {G} in
/-- For m ≥ m₀ the cost (8) is at most C tp. -/
theorem CostsWithin.pre_le {C : ℝ} {N D₀ : ℕ} {tp tq : ℝ} (h : CostsWithin G C N D₀ tp tq)
    (hm : G.m₀ ≤ logFour D₀) : G.preCost N D₀ ≤ C * tp :=
  (h.above hm).2.1

variable {G} in
/-- For m ≥ m₀ the cost of a query is at most C tq. -/
theorem CostsWithin.query_le {C : ℝ} {N D₀ : ℕ} {tp tq : ℝ} (h : CostsWithin G C N D₀ tp tq)
    (hm : G.m₀ ≤ logFour D₀) : G.queryCost D₀ ≤ C * tq :=
  (h.above hm).2.2

/-- A quantity that is bounded below the threshold, and at most a constant times a cost from the
threshold on, is at most a constant times every bound t ≥ 1 that dominates the cost. -/
theorem exists_le_of_small_of_large {C : ℝ} (hC : 0 ≤ C) {S K : ℝ} (hS : 0 ≤ S) (hK : 0 ≤ K) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (D₀ : ℕ) (cost t z : ℝ), 1 ≤ t → (G.m₀ ≤ logFour D₀ → cost ≤ C * t) →
      (logFour D₀ < G.m₀ → z ≤ S) → (G.m₀ ≤ logFour D₀ → z ≤ K * cost + S) → z ≤ A * t := by
  refine ⟨S + K * C, by positivity, fun D₀ cost t z ht hcost hsmall hlarge => ?_⟩
  have hsplit : (S + K * C) * t = S * t + K * (C * t) := by ring
  have hSt : S ≤ S * t := le_mul_of_one_le_right hS ht
  rw [hsplit]
  by_cases hm : logFour D₀ < G.m₀
  · linarith [hsmall hm, mul_nonneg hK (mul_nonneg hC (by linarith : (0 : ℝ) ≤ t))]
  · linarith [hlarge (by omega), mul_le_mul_of_nonneg_left (hcost (by omega)) hK]

/-! ### The preprocessing -/

/-- Setting up takes O(L + N 4^m) steps. -/
theorem exists_tPre31_le_setup : ∃ k : ℕ, ∀ c0 N D₀ : ℕ, G.m₀ ≤ logFour D₀ →
    tPre31 c0 G N D₀ ≤ k * (G.L (logFour D₀) + 1 + N * 4 ^ logFour D₀ + N)
      + tPreCore c0 (parOf G N D₀) (switchOf31 G D₀) := by
  refine ⟨20 + 20 * G.b + 20 * G.q + 352, fun c0 N D₀ hm => ?_⟩
  have ham := G.am_le (logFour D₀)
  have hpm := G.pm_le (logFour D₀)
  have hmL : logFour D₀ ≤ G.L (logFour D₀) := by have := G.ten_le_L (logFour D₀); omega
  have hDF : D₀ ≤ 4 ^ logFour D₀ := le_D_logFour D₀
  unfold tPre31
  rw [if_neg (not_lt.2 hm)]
  simp only [tLog4, tCeilMul, tPadX, tCopy, tFill, D]
  generalize tPreCore c0 (parOf G N D₀) (switchOf31 G D₀) = tp
  generalize G.L (logFour D₀) = L at *
  generalize logFour D₀ = m at *
  generalize 4 ^ m = F at *
  have hcopy : D₀ * N ≤ N * F := by rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ hDF
  have hfill : (F - D₀) * N ≤ N * F := by
    rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  have hqL : G.q * m ≤ G.q * L := Nat.mul_le_mul_left _ hmL
  have hpad : N * (16 * F + 80) = 16 * (N * F) + 80 * N := by ring
  have hk : (20 + 20 * G.b + 20 * G.q + 352) * (L + 1 + N * F + N)
      = 20 * L + 20 * (G.b * L) + 20 * (G.q * L) + (20 + 20 * G.b + 20 * G.q) * (1 + N * F + N)
        + 352 * (L + 1 + N * F + N) := by ring
  have := Nat.zero_le ((20 + 20 * G.b + 20 * G.q) * (1 + N * F + N))
  omega

/-- From the threshold on the preprocessing takes O((8)) steps. -/
theorem exists_tPre31_le_cost8 (c0 : ℕ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ N D₀ : ℕ, 1 ≤ N → G.m₀ ≤ logFour D₀ →
    G.Hyp N D₀ → (tPre31 c0 G N D₀ : ℝ) ≤ K * G.preCost N D₀ := by
  obtain ⟨k, hk⟩ := exists_tPre31_le_setup G
  obtain ⟨Cp, hCp0, hCp⟩ := exists_tPreCore_le c0
  refine ⟨k * 7 + Cp, by positivity, fun N D₀ hN hm h => ?_⟩
  have hN' : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hL0 : (0 : ℝ) ≤ (G.L (logFour D₀) : ℝ) := by positivity
  have hcore : (tPreCore c0 (parOf G N D₀) (switchOf31 G D₀) : ℝ)
      ≤ Cp * G.preCost N D₀ := hCp (parOf G N D₀) (switchOf31 G D₀) h
  have hNF : (N : ℝ) * (4 : ℝ) ^ logFour D₀ ≤ G.preCost N D₀ := N_mul_pow_le_cost8 h
  have hNL : (N : ℝ) * ((G.L (logFour D₀) : ℝ) + 1) ≤ 3 * G.preCost N D₀ := N_mul_le_cost8 h
  have hsetup : (tPre31 c0 G N D₀ : ℝ)
      ≤ k * ((G.L (logFour D₀) : ℝ) + 1 + N * (4 : ℝ) ^ logFour D₀ + N)
        + (tPreCore c0 (parOf G N D₀) (switchOf31 G D₀) : ℝ) := by exact_mod_cast hk c0 N D₀ hm
  -- L + 1 ≤ N (L + 1) and N ≤ N (L + 1), so that the sum is at most 7 times (8)
  have hL : (G.L (logFour D₀) : ℝ) + 1 ≤ (N : ℝ) * ((G.L (logFour D₀) : ℝ) + 1) :=
    le_mul_of_one_le_left (by positivity) hN'
  have hNle : (N : ℝ) ≤ (N : ℝ) * ((G.L (logFour D₀) : ℝ) + 1) :=
    le_mul_of_one_le_right (by positivity) (by linarith)
  have hsum : (k : ℝ) * ((G.L (logFour D₀) : ℝ) + 1 + N * (4 : ℝ) ^ logFour D₀ + N)
      ≤ k * (7 * G.preCost N D₀) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  linarith

/-- **The time of the preprocessing** is at most a constant times every bound tp ≥ 1 that, from the
threshold on, dominates the cost (8) of Theorem 30. -/
theorem exists_tPre31_le {C : ℝ} (hC : 0 ≤ C) (c0 : ℕ) : ∃ A : ℝ, 0 ≤ A ∧
    ∀ {N D₀ : ℕ} {tp tq : ℝ}, CostsWithin G C N D₀ tp tq → (tPre31 c0 G N D₀ : ℝ) ≤ A * tp := by
  obtain ⟨K, hK0, hK⟩ := exists_tPre31_le_cost8 G c0
  obtain ⟨A, hA0, hA⟩ := exists_le_of_small_of_large G hC
    (S := ((20 * G.m₀ + 50 : ℕ) : ℝ)) (by positivity) hK0
  refine ⟨A, hA0, fun {N D₀ tp tq} h =>
    hA D₀ _ tp _ h.one_le_pre h.pre_le (fun hm => ?_) fun hm => ?_⟩
  · have hsmall : tPre31 c0 G N D₀ ≤ 20 * G.m₀ + 50 := by
      unfold tPre31 tLog4
      rw [if_pos hm]
      omega
    exact_mod_cast hsmall
  · have := hK N D₀ h.one_le_N hm (h.hyp hm)
    have : (0 : ℝ) ≤ ((20 * G.m₀ + 50 : ℕ) : ℝ) := by positivity
    linarith

/-! ### A query -/

/-- **The time of a query** is at most a constant times every bound tq ≥ 1 that, from the threshold
on, dominates the cost L ∑ α_d of Theorem 30. -/
theorem exists_tQuery31_le {C : ℝ} (hC : 0 ≤ C) : ∃ A : ℝ, 0 ≤ A ∧
    ∀ {N D₀ : ℕ} {tp tq : ℝ}, CostsWithin G C N D₀ tp tq → (tQuery31 G D₀ : ℝ) ≤ A * tq := by
  obtain ⟨K, hK0, hK⟩ := exists_tQueryAt_le
  obtain ⟨A, hA0, hA⟩ := exists_le_of_small_of_large G hC
    (S := ((40 * 4 ^ G.m₀ + 40 : ℕ) : ℝ)) (by positivity) hK0
  refine ⟨A, hA0, fun {N D₀ tp tq} h =>
    hA D₀ _ tq _ h.one_le_query h.query_le (fun hm => ?_) fun hm => ?_⟩
  · -- an inner product of D ≤ 4^m₀ summands
    have hD := (Nat.clog_le_iff_le_pow (by norm_num)).1 hm.le
    have hsmall : tQuery31 G D₀ ≤ 40 * 4 ^ G.m₀ + 40 := by
      unfold tQuery31 tIpAt
      rw [if_pos hm]
      omega
    exact_mod_cast hsmall
  · have hquery : (tQueryAt (G.L (logFour D₀)) (logFour D₀) (switchOf31 G D₀) : ℝ)
        ≤ K * G.queryCost D₀ :=
      hK (parOf G N D₀) (switchOf31 G D₀) (h.hyp hm)
    have htime :
        tQuery31 G D₀ = tQueryAt (G.L (logFour D₀)) (logFour D₀) (switchOf31 G D₀) + 20 := by
      unfold tQuery31
      rw [if_neg (not_lt.2 hm)]
    have h40 : (20 : ℝ) ≤ ((40 * 4 ^ G.m₀ + 40 : ℕ) : ℝ) := by exact_mod_cast (by omega)
    rw [htime]
    push_cast at h40 ⊢
    linarith

end

/-- **The time of the offline routine**, with k further steps, is at most a constant times tp + w
tq, for all bounds tp, tq ≥ 1 that dominate the two costs of Theorem 30. -/
theorem exists_tOffline32_le (G : RatParams) {C : ℝ} (hC : 0 ≤ C) (c0 k : ℕ) : ∃ A : ℝ,
    ∀ {N D₀ : ℕ} {tp tq : ℝ} (w : ℕ), CostsWithin G C N D₀ tp tq →
      (tOffline32 c0 G N D₀ w : ℝ) + k ≤ A * (tp + w * tq) := by
  obtain ⟨Ap, hAp0, hAp⟩ := exists_tPre31_le G hC c0
  obtain ⟨Aq, hAq0, hAq⟩ := exists_tQuery31_le G hC
  refine ⟨(Ap + 20 + k) + (Aq + 30), fun {N D₀ tp tq} w h => ?_⟩
  have hpre := hAp h
  have hquery := hAq h
  have htp := h.one_le_pre
  have htq := h.one_le_query
  have hw : (0 : ℝ) ≤ (w : ℝ) := by positivity
  have hk : (0 : ℝ) ≤ (k : ℝ) := by positivity
  have hwtq : 0 ≤ (w : ℝ) * tq := mul_nonneg hw (by linarith)
  have htime : (tOffline32 c0 G N D₀ w : ℝ)
      = (tPre31 c0 G N D₀ : ℝ) + (w : ℝ) * ((tQuery31 G D₀ : ℝ) + 30) + 20 := by
    simp only [tOffline32]
    push_cast
    ring
  -- the preprocessing and the k + 20 further steps against tp, the w queries against w tq
  have hfirst : (tPre31 c0 G N D₀ : ℝ) + 20 + k ≤ (Ap + 20 + k) * tp := by
    linarith [le_mul_of_one_le_right (by positivity : (0 : ℝ) ≤ 20 + (k : ℝ)) htp]
  have hsecond : (w : ℝ) * ((tQuery31 G D₀ : ℝ) + 30) ≤ (Aq + 30) * ((w : ℝ) * tq) := by
    calc (w : ℝ) * ((tQuery31 G D₀ : ℝ) + 30) ≤ (w : ℝ) * ((Aq + 30) * tq) :=
          mul_le_mul_of_nonneg_left (by linarith) hw
      _ = (Aq + 30) * ((w : ℝ) * tq) := by ring
  have hcross₁ : 0 ≤ (Ap + 20 + k) * ((w : ℝ) * tq) := mul_nonneg (by positivity) hwtq
  have hcross₂ : 0 ≤ (Aq + 30) * tp := mul_nonneg (by positivity) (by linarith)
  rw [htime]
  linarith

/-! ### Space and the nesting of calls -/

/-- **The number of cells** of a structure at fr is at most a constant times every bound tp ≥ 1
that, from the threshold on, dominates the cost (8) of Theorem 30. -/
theorem exists_structEnd_sub_le (G : RatParams) {C : ℝ} (hC : 0 ≤ C) : ∃ A : ℝ, 0 ≤ A ∧
    ∀ {N D₀ : ℕ} {tp tq : ℝ} (fr : ℕ), CostsWithin G C N D₀ tp tq →
      ((structEnd G N D₀ fr - fr : ℕ) : ℝ) ≤ A * tp := by
  obtain ⟨K, hK0, hK⟩ := exists_top_sub_le
  obtain ⟨A, hA0, hA⟩ := exists_le_of_small_of_large G hC (S := 3) (by norm_num)
    (by positivity : (0 : ℝ) ≤ K + 2)
  refine ⟨A, hA0, fun {N D₀ tp tq} fr hc =>
    hA D₀ _ tp _ hc.one_le_pre hc.pre_le (fun hm => ?_) fun hm => ?_⟩
  · have hsmall : structEnd G N D₀ fr - fr = 3 := by rw [structEnd_small hm]; omega
    rw [hsmall]
    norm_num
  · -- three cells, the two padded matrices, and the block of Theorem 30
    have h := hc.hyp hm
    have hblock : ((G.blockEnd N D₀ fr - blockAt N D₀ fr : ℕ) : ℝ) ≤ K * G.preCost N D₀ :=
      hK (parOf G N D₀) (switchOf31 G D₀) _ h
    have hNF : (N : ℝ) * (4 : ℝ) ^ logFour D₀ ≤ G.preCost N D₀ := N_mul_pow_le_cost8 h
    have hle := (G.blockAt_lt_blockEnd N D₀ fr).le
    have hb0 : blockAt N D₀ fr = fr + (3 + 2 * (N * 4 ^ logFour D₀)) := by
      change fr + 3 + N * 4 ^ logFour D₀ + N * 4 ^ logFour D₀ = _
      ring
    have hcells : structEnd G N D₀ fr - fr = (3 + 2 * (N * 4 ^ logFour D₀))
        + (G.blockEnd N D₀ fr - blockAt N D₀ fr) := by
      rw [structEnd_large hm]
      omega
    rw [hcells]
    push_cast
    linarith

/-- The same for a structure at the address 0. -/
theorem exists_structEnd_le (G : RatParams) {C : ℝ} (hC : 0 ≤ C) : ∃ A : ℝ, 0 ≤ A ∧
    ∀ {N D₀ : ℕ} {tp tq : ℝ}, CostsWithin G C N D₀ tp tq →
      ((structEnd G N D₀ 0 : ℕ) : ℝ) ≤ A * tp := by
  obtain ⟨A, hA0, hA⟩ := exists_structEnd_sub_le G hC
  exact ⟨A, hA0, fun h => hA 0 h⟩

/-- **The nesting of calls** that the limits allow is at most a constant times every bound tp ≥ 1
that, from the threshold on, dominates the cost (8) of Theorem 30. -/
theorem exists_lim31_depth_le (G : RatParams) {C : ℝ} (hC : 0 ≤ C) : ∃ A : ℝ, 0 ≤ A ∧
    ∀ {N D₀ : ℕ} {tp tq : ℝ} (fr c : ℕ), CostsWithin G C N D₀ tp tq →
      ((lim31 G N D₀ fr c).depth : ℝ) ≤ A * tp := by
  obtain ⟨A, hA0, hA⟩ := exists_le_of_small_of_large G hC
    (S := ((G.L G.m₀ + 10 : ℕ) : ℝ)) (K := 3) (by positivity) (by norm_num)
  refine ⟨A, hA0, fun {N D₀ tp tq} fr c h =>
    hA D₀ _ tp _ h.one_le_pre h.pre_le (fun hm => ?_) fun hm => ?_⟩
  · rw [lim31_small hm]
  · -- L + 1 ≤ N (L + 1), which is at most 3 times (8)
    have hNL : (N : ℝ) * ((G.L (logFour D₀) : ℝ) + 1) ≤ 3 * G.preCost N D₀ := N_mul_le_cost8
            (h.hyp hm)
    have hL : (G.L (logFour D₀) : ℝ) + 1 ≤ (N : ℝ) * ((G.L (logFour D₀) : ℝ) + 1) :=
      le_mul_of_one_le_left (by positivity) (by exact_mod_cast h.one_le_N)
    have h10 : (10 : ℝ) ≤ ((G.L G.m₀ + 10 : ℕ) : ℝ) := by exact_mod_cast (by omega)
    rw [lim31_large (not_lt.2 hm)]
    push_cast at h10 ⊢
    linarith

end Light.Sec4

end
end

section

/-!
# The pruned encoding, by the recursion of Section 2.4.1

The pruned encoder is `encode` with one more argument, the budget r of digits 9.  At level `L + 1`
the terms 0, …, 8 are treated as in `encode`, with the same budget for the recursive call; the term
number 9 (the term P₀ of Schönhage's identity) is treated only if `0 < r`, with the budget `r - 1`.
So the leaves whose code has more than r digits 9 are not written.  Before the term 9 the budget is
cut down to the level: a budget of more than `L` nines prunes nothing at level `L`, and so the
budget `r - 1` that is passed on is at most `L` and fits in a word.

* `encPTime L r` is the number of steps, and `encPTime_le` bounds it by `O(retW L r)`.
* `encodePTerm_spec` treats the two calls for one term, `encodeP_leaf` the level 0, `encodeP_node`
  the levels `L + 1`, and `encodeP_spec` is the induction.
-/

@[expose] public section

namespace Light.Sec2

open Finset ThreeSumApsp

namespace EncodeP

/-- The local variables of encodeP: the arguments L, src, out, scr, tab, p7, p10, r; the lengths
7^{L-1} and 10^{L-1}; the number of the term; the result of a call, which is not used. -/
abbrev Level : ℕ := 0
@[inherit_doc Level] abbrev Src : ℕ := 1
@[inherit_doc Level] abbrev Out : ℕ := 2
@[inherit_doc Level] abbrev Scr : ℕ := 3
@[inherit_doc Level] abbrev Table : ℕ := 4
@[inherit_doc Level] abbrev Pow7 : ℕ := 5
@[inherit_doc Level] abbrev Pow10 : ℕ := 6
@[inherit_doc Level] abbrev Budget : ℕ := 7
@[inherit_doc Level] abbrev Len7 : ℕ := 8
@[inherit_doc Level] abbrev Len10 : ℕ := 9
@[inherit_doc Level] abbrev TermNo : ℕ := 10
@[inherit_doc Level] abbrev Res : ℕ := 11

end EncodeP

open EncodeP

/-- The two calls for the term number TermNo, the recursive one with the budget b. -/
def encodePTerm (pS pE : ℕ) (b : Expr) : Stmt :=
  .call pS [v Src, v Scr, v Len7, v TermNo, v Table] Res ;;
  .call pE [v Level -' k 1, v Scr, v Out +' v TermNo *' v Len10, v Scr +' v Len7, v Table, v Pow7,
    v Pow10, b] Res

/-- encodeP(L, src, out, scr, tab, p7, p10, r).  The loop over the terms 0, …, 8 leaves 9 in
TermNo; the term 9 is treated only if `0 < r`, with the budget `min(r, L) - 1`.  pS and pE are the
numbers that the procedures encStep and encodeP have in the program. -/
def encodePBody (pS pE : ℕ) : Stmt :=
  .ite (v Level =' k 0)
    (.store (v Out) (M (v Src)))
    (.set Len7 (M (v Pow7 +' v Level -' k 1)) ;;
     .set Len10 (M (v Pow10 +' v Level -' k 1)) ;;
     .for TermNo (k 9) (encodePTerm pS pE (v Budget)) ;;
     .ite (k 0 <' v Budget)
       (.ite (v Level <' v Budget) (.set Budget (v Level)) .skip ;;
        encodePTerm pS pE (v Budget -' k 1))
       .skip)

/-! ## The number of steps -/

/-- The number of steps of `encodeP`: at level `L + 1`, nine times the two calls for a term with the
same budget, and if `0 < r` once more the two calls with the budget `min (r - 1) L`. -/
def encPTime : ℕ → ℕ → ℕ
  | 0, _ => 8
  | L + 1, 0 => 100 + 9 * (27 + tEncStep (7 ^ L) + encPTime L 0)
  | L + 1, r + 1 => 106 + 9 * (27 + tEncStep (7 ^ L) + encPTime L (r + 1)) +
      (27 + tEncStep (7 ^ L) + encPTime L (min r L))

/-- The time of the two calls for one term, with the budget `r` for the recursive call. -/
def tTermP (L r : ℕ) : ℕ := 27 + tEncStep (7 ^ L) + encPTime L r

/-- The number of steps at level `L + 1` with no nine allowed. -/
theorem encPTime_succ_zero (L : ℕ) : encPTime (L + 1) 0 = 100 + 9 * tTermP L 0 := rfl

/-- The number of steps at level `L + 1` with `r + 1` nines allowed. -/
theorem encPTime_succ_succ (L r : ℕ) :
    encPTime (L + 1) (r + 1) = 106 + 9 * tTermP L (r + 1) + tTermP L (min r L) := rfl

/-- The constant of the running time of `encodeP`. -/
def cEncodeP : ℕ := 1035

/-- `retW L r` grows with `r`. -/
theorem retW_le_succ (L r : ℕ) : retW L r ≤ retW L (r + 1) := by
  induction L generalizing r with
  | zero => simp [retW]
  | succ L ih =>
    cases r with
    | zero => simp only [retW]; have := ih 0; omega
    | succ r => simp only [retW]; have := ih (r + 1); have := ih r; omega

/-- `retW L r` grows with `r`. -/
theorem retW_mono (L : ℕ) {r s : ℕ} (h : r ≤ s) : retW L r ≤ retW L s :=
  monotone_nat_of_le_succ (retW_le_succ L) h

/-- The number of steps is `O(retW L r)`.  The two further terms on the left make the induction go
through: `7^L` is small against the `9^L ≤ retW L r` leaves. -/
theorem encPTime_le (L r : ℕ) : encPTime L r + 977 * 7 ^ L + 50 ≤ cEncodeP * retW L r := by
  unfold cEncodeP
  induction L generalizing r with
  | zero => simp [encPTime, retW]
  | succ L ih =>
    cases r with
    | zero =>
      have := ih 0
      simp only [encPTime, tEncStep, retW, pow_succ]
      omega
    | succ r =>
      have := ih (r + 1)
      have := ih (min r L)
      have := retW_mono L (min_le_left r L)
      simp only [encPTime, tEncStep, retW, pow_succ]
      omega

/-! ## Facts about the positions -/

/-- The part of the encoding below the term number lam is the encoding of A_lam. -/
private theorem encIdx_succ' (c a : ℕ → ℤ) (L lam : ℕ) {i : ℕ} (hi : i < 10 ^ L) :
    encIdx c (L + 1) a (lam * 10 ^ L + i) = encIdx c L (encSlice c a L lam) i := by
  rw [encIdx, Nat.mul_add_div_of_lt hi, Nat.mul_add_mod_of_lt hi]

/-- The nines of a position below the term number lam: one more if `lam = 9`. -/
theorem ninesIdx_part (L lam : ℕ) {i : ℕ} (hi : i < 10 ^ L) :
    ninesIdx (L + 1) (lam * 10 ^ L + i) = (if lam = 9 then 1 else 0) + ninesIdx L i := by
  rw [ninesIdx, Nat.mul_add_div_of_lt hi, Nat.mul_add_mod_of_lt hi]

variable {lim : Limits} {P : Program} {d : ℕ} {μ μ' μ₁ μ₂ : ℕ → ℤ}
  {src out scr tab p7 p10 L lam r : ℕ} {V : ℤ} {a c : ℕ → ℤ}

/-- What has not changed at level `L + 1`, with the sizes in terms of `10^L`, `7^L` and
`scrSize L`. -/
private theorem sameOutside2_succ'
    (h : SameOutside2 μ μ' out (10 ^ (L + 1)) scr (scrSize (L + 1))) :
    SameOutside2 μ μ' out (10 * 10 ^ L) scr (7 ^ L + scrSize L) := by
  simpa only [pow_succ', scrSize] using h

/-- The layout of the recursive call for the term number `lam`. -/
private theorem EncodeLayout.toRecP (lay : EncodeLayout lim src out scr tab p7 p10 (L + 1))
    (hlam : lam < 10) :
    EncodeLayout lim scr (out + lam * 10 ^ L) (scr + 7 ^ L) tab p7 p10 L := by
  have hplaces := lay.places_succ
  have hpart : lam * 10 ^ L + 10 ^ L ≤ 10 * 10 ^ L := Nat.mul_add_le_mul hlam le_rfl
  exact ⟨lay.std, by omega, by omega, by omega, by omega, by omega, by omega⟩

namespace EncodePre

/-- The bound `V` is not negative. -/
private theorem V_nonneg' (pre : EncodePre lim μ src out scr tab p7 p10 V L a c) : 0 ≤ V := by
  have := pre.src_bound 0 (by positivity)
  omega

/-- In the course of `encodeP` at level `L + 1`, the hypotheses of `encStep` hold for every
term. -/
private theorem toStepP (pre : EncodePre lim μ src out scr tab p7 p10 V (L + 1) a c)
    (hlam : lam < 10) (same : SameOutside2 μ μ' out (10 ^ (L + 1)) scr (scrSize (L + 1))) :
    EncStepPre lim μ' src scr (7 ^ L) lam tab V := by
  have hplaces := pre.lay.places_succ
  have hkept := sameOutside2_succ' same
  have hV := pre.V_nonneg'
  have hword := pre.word_bound
  have hone : (1 : ℤ) ≤ 7 ^ L := one_le_pow₀ (by norm_num)
  rw [pow_succ'] at hword
  push_cast at hword
  exact
    { std := pre.lay.std, tab_le := by omega, src_le := by omega, dst_le := by omega
      coef := fun i hi => by
        rw [Nat.add_assoc, hkept _ (by omega), pre.tabV _ (by omega)]
        exact pre.coef_bound _ (by omega)
      vals := fun i hi => by
        rw [hkept _ (by omega), pre.srcV i (by rw [pow_succ']; omega)]
        exact pre.src_bound i (by rw [pow_succ']; omega)
      word_bound := (mul_le_mul_of_nonneg_right (by omega) hV).trans hword }

/-- After `encStep` has written `A_lam` to the scratch area, the hypotheses of `encodeP` hold at
level `L` for the recursive call. -/
private theorem toRecP (pre : EncodePre lim μ src out scr tab p7 p10 V (L + 1) a c)
    (hlam : lam < 10) (same : SameOutside2 μ μ' out (10 ^ (L + 1)) scr (scrSize (L + 1)))
    (hstep : ∀ j < 7 ^ L, μ₁ (scr + j) = encStepVal μ' src lam tab (7 ^ L) j 7)
    (same₁ : SameOutside μ' μ₁ scr (7 ^ L)) :
    EncodePre lim μ₁ scr (out + lam * 10 ^ L) (scr + 7 ^ L) tab p7 p10 (7 * V) L
      (encSlice c a L lam) c := by
  have hplaces := pre.lay.places_succ
  have hkept := sameOutside2_succ' same
  have hword := pre.word_bound
  have hsrc : ∀ j < 7 * 7 ^ L, μ' (src + j) = a j := fun j hj => by
    rw [hkept _ (by omega)]
    exact pre.srcV j (by rw [pow_succ']; omega)
  have htab : ∀ i < 70, μ' (tab + i) = c i := fun i hi => by
    rw [hkept _ (by omega)]
    exact pre.tabV i hi
  exact
    { lay := pre.lay.toRecP hlam
      srcV := fun j hj => by
        rw [hstep j hj]
        refine Finset.sum_congr rfl fun s hs => ?_
        have hs7 : s < 7 := Finset.mem_range.mp hs
        rw [Nat.add_assoc tab, htab (7 * lam + s) (by omega), Nat.add_assoc src,
          hsrc _ (Nat.mul_add_lt_mul hs7 hj)]
      src_bound := fun j hj => by
        simpa [encSlice] using enc_sum_bound 7 fun s hs =>
          enc_coef_mul_bound (pre.coef_bound (7 * lam + s) (by omega))
            (pre.src_bound (s * 7 ^ L + j) (by rw [pow_succ']; exact Nat.mul_add_lt_mul hs hj))
      tabV := fun i hi => by rw [same₁ _ (by omega), htab i hi]
      coef_bound := pre.coef_bound
      p7V := fun i hi => by rw [same₁ _ (by omega), hkept _ (by omega), pre.p7V i (by omega)]
      p10V := fun i hi => by rw [same₁ _ (by omega), hkept _ (by omega), pre.p10V i (by omega)]
      word_bound := by
        rw [pow_succ'] at hword
        push_cast at hword ⊢
        rwa [show (7 : ℤ) ^ L * (7 * V) = 7 * 7 ^ L * V by ring] }

end EncodePre

/-! ## What encodeP guarantees -/

/-- What `encodeP` guarantees: the output holds the encoding at the positions with at most `r`
nines, and only the `10^L` cells of `out` and the `scrSize L` cells of the scratch area have
changed. -/
def EncodePPost (μ : ℕ → ℤ) (out scr L r : ℕ) (a c : ℕ → ℤ) (μ' : ℕ → ℤ) : Prop :=
  (∀ i < 10 ^ L, ninesIdx L i ≤ r → μ' (out + i) = encIdx c L a i) ∧
    SameOutside2 μ μ' out (10 ^ L) scr (scrSize L)

/-- The memory before the round of the term number `lam`: the parts of the output below the earlier
terms are filled at the positions with at most `r` nines, and only the output and the scratch area
have changed. -/
def TermsDoneP (μ : ℕ → ℤ) (out scr L r : ℕ) (a c : ℕ → ℤ) (lam : ℕ) (μ' : ℕ → ℤ) : Prop :=
  (∀ i < lam * 10 ^ L, ninesIdx (L + 1) i ≤ r → μ' (out + i) = encIdx c (L + 1) a i) ∧
    SameOutside2 μ μ' out (10 ^ (L + 1)) scr (scrSize (L + 1))

/-- The two calls for the term number `lam`, the recursive one with a budget `r₀` that is large
enough, fill the part of the output below it. -/
theorem TermsDoneP.step {r₀ : ℕ} (lay : EncodeLayout lim src out scr tab p7 p10 (L + 1))
    (hlam : lam < 10) (hr : ∀ x ≤ L, (if lam = 9 then 1 else 0) + x ≤ r → x ≤ r₀)
    (h : TermsDoneP μ out scr L r a c lam μ') (same₁ : SameOutside μ' μ₁ scr (7 ^ L))
    (hpost : EncodePPost μ₁ (out + lam * 10 ^ L) (scr + 7 ^ L) L r₀ (encSlice c a L lam) c μ₂) :
    TermsDoneP μ out scr L r a c (lam + 1) μ₂ := by
  have hplaces := lay.places_succ
  have hpart : lam * 10 ^ L + 10 ^ L ≤ 10 * 10 ^ L := Nat.mul_add_le_mul hlam le_rfl
  obtain ⟨hdone, same⟩ := h
  obtain ⟨hnew, same₂⟩ := hpost
  have hkept := sameOutside2_succ' same
  refine ⟨fun i hi hn => ?_, ?_⟩
  · rw [Nat.succ_mul] at hi
    by_cases hold : i < lam * 10 ^ L
    · -- The parts below the earlier terms are not touched.
      rw [same₂ _ (by omega), same₁ _ (by omega), hdone i hold hn]
    · -- The part below this term.
      obtain ⟨i, rfl⟩ : ∃ i', i = lam * 10 ^ L + i' := ⟨i - lam * 10 ^ L, by omega⟩
      rw [ninesIdx_part L lam (by omega)] at hn
      rw [← Nat.add_assoc, hnew i (by omega) (hr _ (ninesIdx_le L i) hn),
        encIdx_succ' c a L lam (by omega)]
  · simp only [pow_succ', scrSize]
    clear same
    light_keep

/-- The list of the local variables at level L + 1, with the value `rb` of the budget. -/
abbrev EncodeP.locals (L src out scr tab p7 p10 rb lam : ℕ) (res : ℤ) : List ℤ :=
  [(L + 1 : ℕ), src, out, scr, tab, p7, p10, rb, (7 ^ L : ℕ), (10 ^ L : ℕ), lam, res]

/-- The specification of encodeP at level L, for a caller at depth d, with every budget. -/
def EncodePMeets (lim : Limits) (P : Program) (pE d tab p7 p10 L : ℕ) (c : ℕ → ℤ) : Prop :=
  ∀ (μ : ℕ → ℤ) (src out scr : ℕ) (V : ℤ) (a : ℕ → ℤ) (r : ℕ),
    EncodePre lim μ src out scr tab p7 p10 V L a c →
    Meets lim P pE (d + 1) [L, src, out, scr, tab, p7, p10, r] μ (encPTime L r) fun _ μ' =>
      EncodePPost μ out scr L r a c μ'

variable {pS pE : ℕ}

/-- **One term**: step (2) and step (3) fill the part of the output below the term number `lam`,
at the positions with at most `r` nines, if the budget `r₀` that the expression `b` gives is large
enough. -/
theorem encodePTerm_spec (hS : P[pS]? = some encStepBody)
    (hrec : EncodePMeets lim P pE d tab p7 p10 L c)
    (pre : EncodePre lim μ src out scr tab p7 p10 V (L + 1) a c) (hd : d < lim.depth)
    (hlam : lam < 10) {b : Expr} {rb r₀ : ℕ}
    (hb : ∀ σ : State, σ.loc Budget = rb → b.Gives lim σ r₀) (hbc : b.cost ≤ 3)
    (hr : ∀ x ≤ L, (if lam = 9 then 1 else 0) + x ≤ r → x ≤ r₀)
    (h : TermsDoneP μ out scr L r a c lam μ') (res : ℤ) :
    Ends lim P d (encodePTerm pS pE b) ⟨frame (EncodeP.locals L src out scr tab p7 p10 rb lam res),
      μ'⟩ (tTermP L r₀)
      fun σ' => ∃ (res' : ℤ) (μ'' : ℕ → ℤ),
        σ' = ⟨frame (EncodeP.locals L src out scr tab p7 p10 rb lam res'), μ''⟩ ∧
          TermsDoneP μ out scr L r a c (lam + 1) μ'' := by
  have hplaces := pre.lay.places_succ
  -- The arguments of the two calls fit in a word, by the layout and the next three facts.
  have hpart : lam * 10 ^ L + 10 ^ L ≤ 10 * 10 ^ L := Nat.mul_add_le_mul hlam le_rfl
  have hprod : ((lam * 10 ^ L : ℕ) : ℤ) = lam * 10 ^ L := by push_cast; rfl
  have hpow : ((7 ^ L : ℕ) : ℤ) = 7 ^ L := by push_cast; rfl
  unfold encodePTerm tTermP
  -- Res := encStep(src, scr, 7^L, lam, tab)
  light_call (encStep_meets hS (pre.toStepP hlam h.2)) with r₁ μ₁ ⟨hstep, same₁⟩
  -- Res := encodeP(L, scr, out + lam 10^L, scr + 7^L, tab, p7, p10, b)
  obtain ⟨hbs, hbv⟩ := hb ⟨frame (EncodeP.locals L src out scr tab p7 p10 rb lam r₁), μ₁⟩ rfl
  refine Ends.callTo (hrec _ _ _ _ _ _ r₀ (pre.toRecP hlam h.2 hstep same₁)) ?_ ?_ hd ?_
  · exact fun r₂ μ₂ hpost => ⟨r₂, μ₂, rfl, h.step pre.lay hlam hr same₁ hpost⟩
  · change (∀ e ∈ _, Expr.Safe lim ⟨frame (EncodeP.locals L src out scr tab p7 p10 rb lam r₁), μ₁⟩
      e) ∧ List.map (Expr.val ⟨frame (EncodeP.locals L src out scr tab p7 p10 rb lam r₁), μ₁⟩) _ = _
    light_side [hbs, hbv]
  · light_time

/-! ## The recursion -/

/-- **A leaf**: the number is copied. -/
theorem encodeP_leaf (pre : EncodePre lim μ src out scr tab p7 p10 V 0 a c) :
    Ends lim P d (encodePBody pS pE) ⟨frame [(0 : ℕ), src, out, scr, tab, p7, p10, r], μ⟩
      (encPTime 0 r) fun σ' => EncodePPost μ out scr 0 r a c σ'.mem := by
  light_facts pre.lay pre.lay.std
  have hread : μ src = a 0 := pre.srcV 0 (by norm_num)
  -- if Level = 0 then mem[Out] := mem[Src]
  refine Ends.iteLast (fun _ => ?_) (fun h => absurd (by simp) h) (hT := by simp [encPTime])
  refine Ends.storeTo out (a 0) ⟨fun i hi _ => ?_, by light_keep⟩
    (by light_side [hread]) (by simp [encPTime])
  obtain rfl : i = 0 := by simpa using hi
  exact Function.update_self ..

/-- After the ten terms the output is filled at the positions with at most `r` nines. -/
private theorem TermsDoneP.post (h : TermsDoneP μ out scr L r a c 10 μ') :
    EncodePPost μ out scr (L + 1) r a c μ' :=
  ⟨fun i hi hn => h.1 i (by rwa [pow_succ'] at hi) hn, h.2⟩

/-- With no nine allowed, the output is filled after nine terms. -/
private theorem TermsDoneP.post_zero (h : TermsDoneP μ out scr L 0 a c 9 μ') :
    EncodePPost μ out scr (L + 1) 0 a c μ' := by
  refine ⟨fun i hi hn => ?_, h.2⟩
  by_cases hlow : i < 9 * 10 ^ L
  · exact h.1 i hlow hn
  · obtain ⟨i, rfl⟩ : ∃ i', i = 9 * 10 ^ L + i' := ⟨i - 9 * 10 ^ L, by omega⟩
    rw [pow_succ'] at hi
    rw [ninesIdx_part L 9 (by omega)] at hn
    simp at hn

/-- **An inner vertex**: the two lengths are read from the tables, the loop runs through the terms
0, …, 8, and the term 9 follows if a nine is allowed. -/
theorem encodeP_node (hS : P[pS]? = some encStepBody)
    (hrec : EncodePMeets lim P pE d tab p7 p10 L c)
    (pre : EncodePre lim μ src out scr tab p7 p10 V (L + 1) a c) (hd : d < lim.depth) :
    Ends lim P d (encodePBody pS pE) ⟨frame [(L + 1 : ℕ), src, out, scr, tab, p7, p10, r], μ⟩
      (encPTime (L + 1) r) fun σ' => EncodePPost μ out scr (L + 1) r a c σ'.mem := by
  have hplaces := pre.lay.places_succ
  have haddr7 : ((p7 : ℤ) + ((L : ℤ) + 1) - 1).toNat = p7 + L := by omega
  have haddr10 : ((p10 : ℤ) + ((L : ℤ) + 1) - 1).toNat = p10 + L := by omega
  have hread7 := pre.p7V L (by omega)
  have hread10 := pre.p10V L (by omega)
  have htime : 100 + 9 * tTermP L r ≤ encPTime (L + 1) r := by
    cases r <;> simp only [encPTime, tTermP] <;> omega
  -- if Level = 0
  refine Ends.iteLast (fun h => absurd h (by simp; omega)) (fun _ => ?_)
  -- Len7 := mem[Pow7 + Level - 1]; Len10 := mem[Pow10 + Level - 1]
  light_set (7 ^ L : ℕ) using haddr7, hread7
  light_set (10 ^ L : ℕ) using haddr10, hread10
  -- for TermNo < 9: the parts of the output below the earlier terms are filled
  refine Ends.next (9 * (1 + tTermP L r + 7) + 1 + 5)
    (Ends.forShape
      (fun lam res μ' => ⟨frame (EncodeP.locals L src out scr tab p7 p10 r lam res), μ'⟩)
      (TermsDoneP μ out scr L r a c) 9 (tTermP L r) 0 ⟨fun i hi => absurd hi (by omega), .refl⟩
      (fun lam res μ' hlam h => encodePTerm_spec (b := v Budget) hS hrec pre hd (by omega)
        (fun σ hσ => ⟨trivial, hσ⟩) (by simp)
        (fun x _ hx => by simp [show lam ≠ 9 by omega] at hx; omega) h res)
      ?_ (by rw [update_frame_setLocal, ← frame_append_zeros _ 1]; rfl) (hT := le_rfl)) ?_
  case refine_2 => light_time
  intro res μ' h
  -- if 0 < r: the term 9
  light_if hpos hzero : 0 < r
  · obtain ⟨r, rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
    -- if Level < r then r := Level
    light_if hbig hsmall : L + 1 < r + 1 using encPTime_succ_succ
    · have hmin : min r L = L := by omega
      light_set ((L + 1 : ℕ) : ℤ) using encPTime_succ_succ
      light_piece (encodePTerm_spec (b := v Budget -' k 1) (rb := L + 1) (r₀ := L) hS hrec pre hd
        (by omega) (fun σ hσ => by light_side [hσ]) (by simp) (fun x hx _ => hx) h res)
        using encPTime_succ_succ, hmin with σ' ⟨res', μ'', rfl, hdone⟩
      light_skip
      exact hdone.post
    · have hmin : min r L = r := by omega
      light_piece (encodePTerm_spec (b := v Budget -' k 1) (rb := r + 1) (r₀ := r) hS hrec pre hd
        (by omega) (fun σ hσ => by light_side [hσ]) (by simp)
        (fun x _ hx => by simp at hx; omega) h res)
        using encPTime_succ_succ, hmin with σ' ⟨res', μ'', rfl, hdone⟩
      light_skip
      exact hdone.post
  · obtain rfl : r = 0 := by omega
    light_skip
    exact h.post_zero

/-- **encodeP** is correct and takes at most `encPTime L r` steps, in every program whose procedures
number pS and pE are encStep and encodeP.  It nests calls at most L deep. -/
theorem encodeP_spec (hS : P[pS]? = some encStepBody) (hE : P[pE]? = some (encodePBody pS pE))
    (hd : d + L ≤ lim.depth) (pre : EncodePre lim μ src out scr tab p7 p10 V L a c) :
    Ends lim P d (encodePBody pS pE) ⟨frame [L, src, out, scr, tab, p7, p10, r], μ⟩
      (encPTime L r) fun σ' => EncodePPost μ out scr L r a c σ'.mem := by
  induction L generalizing d μ src out scr V a r with
  | zero => exact encodeP_leaf pre
  | succ L ih =>
    exact encodeP_node hS (fun _ _ _ _ _ _ _ pre' => Meets.of_body hE (ih (by omega) pre')) pre
      (by omega)

end Light.Sec2

end
end

section

/-!
# The entries of the pruned encoder

What `encodeP` computes, in the paper's terms: at the positions with at most r nines the output
holds the encoding of the array (`encodeP_str`), as for `encode` (`encode_str`).  The places that
the callers provide are a layout for it (`EncodePlaces.layout`), so the entries `EncodePLSpec` and
`EncodePRSpec` hold for every program that has encStep and encodeP at their numbers
(`encodePL_entry`, `encodePR_entry`), within `cEncodeP · retW n r` steps (`encPTime_le`).
-/

public section

open ThreeSumApsp

namespace Light.Sec2

open Finset ThreeSumApsp.Spec

/-! ## From positions to strings -/

section
variable {α : Type} [Fintype α] (e : α ≃ Fin 7) (coef : Term → α → ℤ)

/-- The recursion on positions computes the procedure of Section 2.4.1, if the array and the table
of coefficients are stored by digits (a copy of the lemma behind `encode_str`). -/
private theorem encIdx_eq_computeEncoding' {c : ℕ → ℤ}
    (hc : ∀ lam s, c (7 * (termIdx lam : ℕ) + (e s : ℕ)) = coef lam s) (L : ℕ)
    (A : (Fin L → α) → ℤ) {arr : ℕ → ℤ}
    (harr : ∀ j < 7 ^ L, arr j = A (decodeStr e L j)) {i : ℕ} (hi : i < 10 ^ L) :
    encIdx c L arr i = computeEncoding coef L A (decodeT L i) := by
  induction L generalizing arr i with
  | zero =>
    rw [encIdx, computeEncoding, harr 0 (by norm_num)]
    exact congrArg A (Subsingleton.elim _ _)
  | succ L ih =>
    -- The first digit of i is the digit of a term λ, and the rest of i is the code of a leaf below.
    have hpos : 0 < 10 ^ L := by positivity
    have hdigit : i / 10 ^ L < 10 := by rwa [Nat.div_lt_iff_lt_mul hpos, ← pow_succ']
    have hrest : i % 10 ^ L < 10 ^ L := Nat.mod_lt _ hpos
    obtain ⟨lam, hidx⟩ : ∃ lam : Term, ((termEquiv lam : Fin 10) : ℕ) = i / 10 ^ L :=
      ⟨termOfNat _, termIdx_termOfNat hdigit⟩
    have hleaf : decodeT (L + 1) i = Fin.cons lam (decodeT L (i % 10 ^ L)) := by
      have hcons := decodeStr_cons termEquiv lam hrest
      rwa [hidx, Nat.div_add_mod'] at hcons
    rw [encIdx, hleaf, computeEncoding, Fin.cons_zero, Fin.tail_cons]
    unfold encSlice
    -- Step (2) of the procedure: the sum over the digits is the sum over the variables.
    refine ih _ (fun j hj => ?_) hrest
    rw [← Fin.sum_univ_eq_sum_range (fun s => c (7 * (i / 10 ^ L) + s) * arr (s * 7 ^ L + j)) 7,
      ← e.sum_comp fun s : Fin 7 => c (7 * (i / 10 ^ L) + (s : ℕ)) * arr ((s : ℕ) * 7 ^ L + j)]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [sliceAt, ← hidx, show ((termEquiv lam : Fin 10) : ℕ) = termIdx lam from rfl, hc,
      harr _ (by rw [pow_succ']; exact Nat.mul_add_lt_mul (e s).isLt hj), decodeStr_cons e s hj]

end

/-! ## The specification of encodeP, on lists -/

variable {lim : Limits} {P : Program} {d : ℕ} {μ : ℕ → ℤ} {src out scr tab p7 p10 L r : ℕ} {V : ℤ}

/-- The hypotheses of encode hold if the source, the table of coefficients and the two tables of
powers are in their places and the numbers obey the bounds. -/
private theorem EncodePre.of_seg' {l T : List ℤ} (lay : EncodeLayout lim src out scr tab p7 p10 L)
    (hl : l.length = 7 ^ L) (hsrc : Seg μ src l) (hV : ∀ x ∈ l, -V ≤ x ∧ x ≤ V)
    (hT : T.length = 70) (htab : Seg μ tab T) (hc : ∀ x ∈ T, -1 ≤ x ∧ x ≤ 1)
    (h7 : ∀ i < L, μ (p7 + i) = ((7 ^ i : ℕ) : ℤ)) (h10 : ∀ i < L, μ (p10 + i) = ((10 ^ i : ℕ) : ℤ))
    (hVB : ((7 ^ L : ℕ) : ℤ) * V ≤ lim.word) :
    EncodePre lim μ src out scr tab p7 p10 V L (fun j => l.getD j 0) (fun i => T.getD i 0) :=
  { lay := lay
    srcV := fun j hj => hsrc.getD (by omega) 0
    src_bound := fun j hj => by
      rw [List.getD_eq_getElem _ _ (by omega)]
      exact hV _ (List.getElem_mem _)
    tabV := fun i hi => htab.getD (by omega) 0
    coef_bound := fun i hi => by
      rw [List.getD_eq_getElem _ _ (by omega)]
      exact hc _ (List.getElem_mem _)
    p7V := h7, p10V := h10, word_bound := hVB }

/-- **The pruned encoding of an array on strings**, for both alphabets at once.  If the source holds
the array A on the strings of length L, the table holds the coefficients, the tables of powers are
in their places and the numbers obey the bounds, then encodeP ends within `cEncodeP · retW L r`
steps, the output holds what the procedure of Section 2.4.1 computes at the positions with at most
r nines, and only the output and the scratch area have changed. -/
theorem encodeP_str {α : Type} [Fintype α] (e : α ≃ Fin 7) (coef : Term → α → ℤ) {T : List ℤ}
    (hT : T.length = 70) (hc : ∀ x ∈ T, -1 ≤ x ∧ x ≤ 1)
    (hcoef : ∀ lam s, T.getD (7 * (termIdx lam : ℕ) + (e s : ℕ)) 0 = coef lam s) {pS pE : ℕ}
    (hS : P[pS]? = some encStepBody) (hE : P[pE]? = some (encodePBody pS pE))
    (lay : EncodeLayout lim src out scr tab p7 p10 L) (A : (Fin L → α) → ℤ)
    (hsrc : Seg μ src (arrStr e A)) (hV : ∀ u, |A u| ≤ V) (htab : Seg μ tab T)
    (h7 : ∀ i < L, μ (p7 + i) = ((7 ^ i : ℕ) : ℤ)) (h10 : ∀ i < L, μ (p10 + i) = ((10 ^ i : ℕ) : ℤ))
    (hVB : ((7 ^ L : ℕ) : ℤ) * V ≤ lim.word) (hd : d + L ≤ lim.depth) :
    Ends lim P d (encodePBody pS pE) ⟨frame [L, src, out, scr, tab, p7, p10, r], μ⟩
      (cEncodeP * retW L r) fun σ' => RetSeg L r σ'.mem out (arrT (computeEncoding coef L A)) ∧
        SameOutside2 μ σ'.mem out (10 ^ L) scr (scrSize L) := by
  have hbound : ∀ x ∈ arrStr e A, -V ≤ x ∧ x ≤ V := fun x hx => by
    obtain ⟨c, -, rfl⟩ := List.mem_map.1 hx
    exact abs_le.1 (hV _)
  have pre := EncodePre.of_seg' lay (length_arrStr e A) hsrc hbound hT htab hc h7 h10 hVB
  refine (encodeP_spec hS hE hd pre).mono (by have := encPTime_le L r; omega)
    fun σ' h => ⟨?_, h.2⟩
  intro i hi hn
  rw [length_arrT] at hi
  rw [h.1 i hi hn,
    encIdx_eq_computeEncoding' e coef hcoef L A (fun j hj => getD_arrStr_of_lt e A hj) hi,
    arrT, getD_arrStr_of_lt termEquiv _ hi]
  rfl

/-! ## The entries -/

variable {n Lmax dst : ℕ}

/-- The scratch area of encode has fewer than 7^L cells. -/
private theorem scrSize_le' (L : ℕ) : scrSize L + 1 ≤ 7 ^ L := by
  induction L with
  | zero => simp [scrSize]
  | succ L ih =>
    rw [scrSize, pow_succ]
    omega

/-- A cell of a table of powers. -/
private theorem pow_of_seg' {p b : ℕ} (h : Seg μ p (powList b (Lmax + 1))) (hn : n ≤ Lmax) :
    ∀ i < n, μ (p + i) = ((b ^ i : ℕ) : ℤ) := fun i hi => by
  rw [h.get (i := i) (by simp; omega), getElem_powList]

/-- **The specification that the callers of encodeP assume**, for any alphabet of seven
variables. -/
theorem encodeP_entry {α : Type} [Fintype α] (e : α ≃ Fin 7) (coef : Term → α → ℤ)
    {T : List ℤ} (hT : T.length = 70) (hc : ∀ x ∈ T, -1 ≤ x ∧ x ≤ 1)
    (hcoef : ∀ lam s, T.getD (7 * (termIdx lam : ℕ) + (e s : ℕ)) 0 = coef lam s) (std : Std lim)
    (hS : P[pEncStep]? = some encStepBody)
    (hE : P[pEncodeP]? = some (encodePBody pEncStep pEncodeP))
    {d : ℕ} (hd : d + (n + 1) ≤ lim.depth) (hpl : EncodePlaces lim n Lmax src dst scr tab p7 p10 μ)
    (htab : Seg μ tab T) (A : (Fin n → α) → ℤ) (hsrc : Seg μ src (arrStr e A)) {V : ℤ}
    (hV : ∀ u, |A u| ≤ V) (hVB : 7 ^ (n + 1) * V ≤ lim.word) (r : ℕ) :
    Meets lim P pEncodeP d [n, src, dst, scr, tab, p7, p10, r] μ (cEncodeP * retW n r)
      fun _ μ' => RetSeg n r μ' dst (arrT (computeEncoding coef n A)) ∧
        SameOutside2 μ μ' dst (10 ^ n) scr (7 ^ n) := by
  have hV0 : 0 ≤ V := (abs_nonneg _).trans (hV fun _ => e.symm 0)
  have hVB' : ((7 ^ n : ℕ) : ℤ) * V ≤ lim.word := by
    refine le_trans ?_ hVB
    push_cast
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (Nat.le_succ n)) hV0
  have hscr := scrSize_le' n
  refine .of_body hE ((encodeP_str e coef hT hc hcoef hS hE (hpl.layout std) A hsrc hV htab
    (pow_of_seg' hpl.hp7 hpl.n_le) (pow_of_seg' hpl.hp10 hpl.n_le) hVB' (by omega)).mono le_rfl
    fun σ' h => ⟨h.1, h.2.mono fun x hx => by omega⟩)

/-- **The pruned encoder, for the array a.** -/
theorem encodePL_entry (std : Std lim) (hS : P[pEncStep]? = some encStepBody)
    (hE : P[pEncodeP]? = some (encodePBody pEncStep pEncodeP)) : EncodePLSpec lim P cEncodeP := by
  intro n Lmax src dst scr tab p7 p10 r μ a V hpl htab hsrc hV hVB d hd
  exact computeEncoding_phi a ▸ encodeP_entry leftEquiv phi (by decide) (by decide) phiFlat_spec
    std hS hE hd hpl htab a hsrc hV hVB r

/-- **The pruned encoder, for the array b.** -/
theorem encodePR_entry (std : Std lim) (hS : P[pEncStep]? = some encStepBody)
    (hE : P[pEncodeP]? = some (encodePBody pEncStep pEncodeP)) : EncodePRSpec lim P cEncodeP := by
  intro n Lmax src dst scr tab p7 p10 r μ b V hpl htab hsrc hV hVB d hd
  exact computeEncoding_psi b ▸ encodeP_entry rightEquiv psi (by decide) (by decide) psiFlat_spec
    std hS hE hd hpl htab b hsrc hV hVB r

end Light.Sec2

end
end

section

/-!
# The numerical toolkit for Table 2

Table 2 and the proof of Corollary 26 evaluate the exponents `q(θ)` and `γ = θ ln(1/ρ_c)/ln 4` of
Corollary 31 and the bound `R_c(γ)` of (11) at rational points. All three are built from logarithms
of rational numbers. This file turns each such claim into inequalities between rational numbers,
which the tactic `numerics` checks by evaluating both sides.

* `log_mem` encloses `log θ`: write `θ = 2^k (1 + x)/(1 - x)` with `2^k` near `θ`, and sum `n` terms
  of `log ((1 + x)/(1 - x)) = 2 (x + x³/3 + x⁵/5 + ⋯)`.
* `qOf_le` and `le_qOf` bound `q(θ)` at a rational `θ`.
* `gammaOf_one_mem`, `lnΛ_zero_mem`, `lt_Rc_of_lnΛ_zero_mem` and `Rc_lt_of_lnΛ_zero_mem` treat the
  two numbers on which a row of the table depends: `ln(1/ρ_c)/ln 4` and the denominator of (11) at
  `γ = 0`.
* `Table2Query.intro`, `Table2Ninth.intro` and `Table2Density.intro` give an entry of the table from
  two rational numbers that enclose its `θ`; the `θ` itself comes from the intermediate value
  theorem.
-/

@[expose] public section

namespace ThreeSumApsp

/-! ## Logarithms of rational numbers -/

/-- Mathlib's lower bound on `ln 2 = 0.693147180559…`. -/
noncomputable def logTwoLo : ℝ := 0.6931471803

/-- Mathlib's upper bound on `ln 2 = 0.693147180559…`. -/
noncomputable def logTwoHi : ℝ := 0.6931471808

/-- A lower bound on `ln 3 = 1.098612288668…`. -/
noncomputable def logThreeLo : ℝ := 1.0986122881

/-- An upper bound on `ln 3 = 1.098612288668…`. -/
noncomputable def logThreeHi : ℝ := 1.0986122892

/-- A lower bound on `ln 10 = 2.302585092994…`. -/
noncomputable def logTenLo : ℝ := 2.3025850922

/-- An upper bound on `ln 10 = 2.302585092994…`. -/
noncomputable def logTenHi : ℝ := 2.3025850938

/-- The `x` with `θ = 2^k (1 + x)/(1 - x)`. It is small when `2^k` is near `θ`. -/
noncomputable def seriesArg (k : ℤ) (θ : ℝ) : ℝ := (θ - 2 ^ k) / (θ + 2 ^ k)

/-- The approximation `k ln 2 + 2 (x + x³/3 + ⋯)` of `log θ`, with `n` terms of the series at
`x = seriesArg k θ`, and with the midpoint of the two bounds in place of `ln 2`. -/
noncomputable def logApprox (k : ℤ) (n : ℕ) (θ : ℝ) : ℝ :=
  k * ((logTwoLo + logTwoHi) / 2)
    + 2 * ∑ i ∈ Finset.range n, seriesArg k θ ^ (2 * i + 1) / (2 * i + 1)

/-- A bound on the error of `logApprox`: `|k|` times half the distance of the two bounds on `ln 2`,
and the remainder of the series. -/
noncomputable def logErr (k : ℤ) (n : ℕ) (θ : ℝ) : ℝ :=
  |(k : ℝ)| * ((logTwoHi - logTwoLo) / 2) + 2 * (seriesArg k θ ^ (2 * n) / (1 - seriesArg k θ ^ 2))

/-- Proves an equation or inequality between explicit rational numbers by evaluating both sides,
after unfolding the approximations of logarithms. -/
macro "numerics" : tactic =>
  `(tactic| norm_num [logApprox, logErr, seriesArg, logTwoLo, logTwoHi, logThreeLo, logThreeHi,
    logTenLo, logTenHi, Finset.sum_range_succ, rhoC])

private lemma log_two_mem : Real.log 2 ∈ Set.Icc logTwoLo logTwoHi :=
  ⟨Real.log_two_gt_d9.le, Real.log_two_lt_d9.le⟩

/-- The enclosure of `log θ`, between two rational numbers if `θ` is rational. It holds for every
`k` and `n`; they decide only how tight it is. -/
theorem log_mem (k : ℤ) (n : ℕ) {θ : ℝ} (hθ : 0 < θ := by numerics) :
    Real.log θ ∈ Set.Icc (logApprox k n θ - logErr k n θ) (logApprox k n θ + logErr k n θ) := by
  have hpow : (0 : ℝ) < 2 ^ k := by positivity
  have hx : |seriesArg k θ| < 1 := by
    rw [seriesArg, abs_div, abs_of_pos (add_pos hθ hpow), div_lt_one (add_pos hθ hpow), abs_lt]
    constructor <;> linarith
  have hsq : 0 < 1 - seriesArg k θ ^ 2 := sub_pos.2 ((sq_lt_one_iff_abs_lt_one _).2 hx)
  -- `log θ = k log 2 + log ((1 + x)/(1 - x))`
  have hlog : Real.log θ
      = k * Real.log 2 + Real.log ((1 + seriesArg k θ) / (1 - seriesArg k θ)) := by
    have hdiv : (1 + seriesArg k θ) / (1 - seriesArg k θ) = θ / 2 ^ k := by
      rw [seriesArg]
      field_simp
      ring
    rw [hdiv, Real.log_div hθ.ne' hpow.ne', Real.log_zpow]
    ring
  have htwo : |k * Real.log 2 - k * ((logTwoLo + logTwoHi) / 2)|
      ≤ |(k : ℝ)| * ((logTwoHi - logTwoLo) / 2) := by
    rw [← mul_sub, abs_mul]
    refine mul_le_mul_of_nonneg_left (abs_le.2 ⟨?_, ?_⟩) (abs_nonneg _) <;>
      linarith [log_two_mem.1, log_two_mem.2]
  -- Mathlib: the sum of `n` terms differs from `½ log ((1 + x)/(1 - x))` by at most
  -- `|x|^(2n+1)/(1 - x²)`. We use `|x|^(2n+1) ≤ x^(2n)`, which is free of absolute values.
  have hseries := (Real.sum_range_sub_log_div_le hx n).trans
    (div_le_div_of_nonneg_right (pow_le_pow_of_le_one (abs_nonneg _) hx.le (Nat.le_succ _)) hsq.le)
  rw [(even_two_mul n).pow_abs] at hseries
  rw [abs_le] at htwo hseries
  rw [hlog, logApprox, logErr]
  constructor <;> linarith [htwo.1, htwo.2, hseries.1, hseries.2]

private lemma log_three_mem : Real.log 3 ∈ Set.Icc logThreeLo logThreeHi :=
  ⟨le_trans (by numerics) (log_mem 2 7).1, (log_mem 2 7).2.trans (by numerics)⟩

private lemma log_ten_mem : Real.log 10 ∈ Set.Icc logTenLo logTenHi :=
  ⟨le_trans (by numerics) (log_mem 3 6).1, (log_mem 3 6).2.trans (by numerics)⟩

/-! ## The exponent `q` of the query time (Corollary 31) -/

/-- `q(θ)` written out in terms of `log 2` and `log 3`. -/
private lemma qOf_eq_div (θ : ℝ) :
    qOf θ = (-θ * Real.log θ - (1 - θ) * Real.log (1 - θ) + θ * (2 * Real.log 3))
      / (2 * Real.log 2) := by
  unfold qOf entropy
  rw [Real.log_four, Real.log_nine]

/-- An upper bound on `q(θ)` at a rational `θ`. The hypothesis `h` is `H(θ) + θ ln 9 ≤ r ln 4` with
every logarithm replaced by the bound that makes the inequality harder. Here `2^k` is the power of
two nearest to `θ`; four terms of the series for `log θ` and for `log (1 - θ)` are enough for every
entry of Table 2. -/
theorem qOf_le (k : ℤ) {θ r : ℝ} (h0 : 0 < θ := by numerics) (h1 : θ < 1 := by numerics)
    (hr : 0 ≤ r := by numerics)
    (h : -θ * (logApprox k 4 θ - logErr k 4 θ)
        - (1 - θ) * (logApprox 0 4 (1 - θ) - logErr 0 4 (1 - θ)) + θ * (2 * logThreeHi)
      ≤ r * (2 * logTwoLo) := by numerics) : qOf θ ≤ r := by
  have hcompl : 0 < 1 - θ := sub_pos.2 h1
  rw [qOf_eq_div, div_le_iff₀ (mul_pos two_pos (Real.log_pos one_lt_two))]
  have hlog := mul_le_mul_of_nonneg_left (log_mem k 4 h0).1 h0.le
  have hlogc := mul_le_mul_of_nonneg_left (log_mem 0 4 hcompl).1 hcompl.le
  have hthree := mul_le_mul_of_nonneg_left log_three_mem.2 h0.le
  have htwo := mul_le_mul_of_nonneg_left log_two_mem.1 hr
  linarith [h, hlog, hlogc, hthree, htwo]

/-- A lower bound on `q(θ)` at a rational `θ`, computed as in `qOf_le`. -/
theorem le_qOf (k : ℤ) {θ r : ℝ} (h0 : 0 < θ := by numerics) (h1 : θ < 1 := by numerics)
    (hr : 0 ≤ r := by numerics)
    (h : r * (2 * logTwoHi)
      ≤ -θ * (logApprox k 4 θ + logErr k 4 θ)
        - (1 - θ) * (logApprox 0 4 (1 - θ) + logErr 0 4 (1 - θ)) + θ * (2 * logThreeLo) := by
      numerics) : r ≤ qOf θ := by
  have hcompl : 0 < 1 - θ := sub_pos.2 h1
  rw [qOf_eq_div, le_div_iff₀ (mul_pos two_pos (Real.log_pos one_lt_two))]
  have hlog := mul_le_mul_of_nonneg_left (log_mem k 4 h0).2 h0.le
  have hlogc := mul_le_mul_of_nonneg_left (log_mem 0 4 hcompl).2 hcompl.le
  have hthree := mul_le_mul_of_nonneg_left log_three_mem.1 h0.le
  have htwo := mul_le_mul_of_nonneg_left log_two_mem.2 hr
  linarith [h, hlog, hlogc, hthree, htwo]

/-! ## The exponent `γ` (Corollary 31) -/

/-- Bounds on `γ` at `θ = 1`, that is on `ln(1/ρ_c)/ln 4`, from bounds on `ln(1/ρ_c)`. -/
theorem gammaOf_one_mem {c a b glo ghi : ℝ} (h : Real.log (1 / rhoC c) ∈ Set.Icc a b)
    (hglo : 0 ≤ glo := by numerics) (hghi : 0 ≤ ghi := by numerics)
    (hlo : glo * (2 * logTwoHi) ≤ a := by numerics)
    (hhi : b ≤ ghi * (2 * logTwoLo) := by numerics) : gammaOf c 1 ∈ Set.Icc glo ghi := by
  have hpos : 0 < 2 * Real.log 2 := mul_pos two_pos (Real.log_pos one_lt_two)
  have htwolo := mul_le_mul_of_nonneg_left log_two_mem.2 hglo
  have htwohi := mul_le_mul_of_nonneg_left log_two_mem.1 hghi
  rw [Set.mem_Icc, gammaOf, Real.log_four, one_mul, le_div_iff₀ hpos, div_le_iff₀ hpos]
  exact ⟨by linarith [hlo, htwolo, h.1], by linarith [hhi, htwohi, h.2]⟩

/-- `γ` at a `θ` between `θlo` and `θhi`, from bounds on `γ` at `θ = 1`. -/
theorem gammaOf_mem {c θ θlo θhi glo ghi : ℝ} (hg : gammaOf c 1 ∈ Set.Icc glo ghi)
    (hglo : 0 ≤ glo) (h0 : 0 ≤ θlo) (hθ : θ ∈ Set.Icc θlo θhi) :
    gammaOf c θ ∈ Set.Icc (θlo * glo) (θhi * ghi) := by
  rw [gammaOf_eq_mul]
  exact ⟨mul_le_mul hθ.1 hg.1 hglo (h0.trans hθ.1),
    mul_le_mul hθ.2 hg.2 (hglo.trans hg.1) ((h0.trans hθ.1).trans hθ.2)⟩

/-! ## The bound `R_c(γ)` (equation (11)) -/

/-- Bounds on the denominator of (11) at `γ = 0` from bounds on `log (1/c)` and `log (1 - 1/c)`. -/
theorem lnΛ_zero_mem {c alo ahi blo bhi Blo Bhi : ℝ} (ha : Real.log (1 / c) ∈ Set.Icc alo ahi)
    (hb : Real.log (1 - 1 / c) ∈ Set.Icc blo bhi) (hc : 1 ≤ c := by numerics)
    (hlo : Blo ≤ c * logTenLo + 1 / 2 * alo + 1 / 2 * (c - 1) * blo - (c - 1) * logThreeHi := by
      numerics)
    (hhi : c * logTenHi + 1 / 2 * ahi + 1 / 2 * (c - 1) * bhi - (c - 1) * logThreeLo ≤ Bhi := by
      numerics) : lnΛ c 0 ∈ Set.Icc Blo Bhi := by
  have hc0 : 0 ≤ c := by linarith
  have hc1 : 0 ≤ c - 1 := by linarith
  have heq : lnΛ c 0 = c * Real.log 10 + 1 / 2 * Real.log (1 / c)
      + 1 / 2 * (c - 1) * Real.log (1 - 1 / c) - (c - 1) * Real.log 3 := by
    have : c ≠ 0 := by positivity
    unfold lnΛ entropy
    field_simp
    ring
  rw [heq]
  constructor
  · linarith [hlo, ha.1, mul_le_mul_of_nonneg_left log_ten_mem.1 hc0,
      mul_le_mul_of_nonneg_left hb.1 hc1, mul_le_mul_of_nonneg_left log_three_mem.2 hc1]
  · linarith [hhi, ha.2, mul_le_mul_of_nonneg_left log_ten_mem.2 hc0,
      mul_le_mul_of_nonneg_left hb.2 hc1, mul_le_mul_of_nonneg_left log_three_mem.1 hc1]

/-- `ε < R_c(γ)` for all `0 ≤ γ ≤ Γ`, from an upper bound on the denominator of (11) at `γ = 0`. -/
theorem lt_Rc_of_lnΛ_zero_mem {c ε Γ Blo Bhi : ℝ} (hB : lnΛ c 0 ∈ Set.Icc Blo Bhi)
    (hBlo : 0 < Blo := by numerics) (hε : 0 ≤ ε := by numerics)
    (h : ε * (Bhi + Γ * (2 * logTwoHi)) < 2 * logTwoLo := by numerics) :
    ∀ γ : ℝ, 0 ≤ γ → γ ≤ Γ → ε < Rc c γ := by
  intro γ hγ0 hγ
  have htwo := log_two_mem
  have hpos : 0 ≤ 2 * Real.log 2 := (mul_pos two_pos (Real.log_pos one_lt_two)).le
  have hγ' : γ * (2 * Real.log 2) ≤ Γ * (2 * logTwoHi) :=
    mul_le_mul hγ (by linarith [htwo.2]) hpos (hγ0.trans hγ)
  rw [Rc, lnΛ_eq_add, Real.log_four,
    lt_div_iff₀ (by linarith [hBlo, hB.1, mul_nonneg hγ0 hpos])]
  calc ε * (lnΛ c 0 + γ * (2 * Real.log 2)) ≤ ε * (Bhi + Γ * (2 * logTwoHi)) :=
        mul_le_mul_of_nonneg_left (by linarith [hB.2, hγ']) hε
    _ < 2 * logTwoLo := h
    _ ≤ 2 * Real.log 2 := by linarith [htwo.1]

/-- `R_c(γ) < r` for all `γ ≥ γlo ≥ 0`, from a lower bound on the denominator of (11) at `γ = 0`. -/
theorem Rc_lt_of_lnΛ_zero_mem {c r γlo Blo Bhi : ℝ} (hB : lnΛ c 0 ∈ Set.Icc Blo Bhi)
    (hBlo : 0 < Blo := by numerics) (hr : 0 ≤ r := by numerics) (hγlo : 0 ≤ γlo := by numerics)
    (h : 2 * logTwoHi < r * (Blo + γlo * (2 * logTwoLo)) := by numerics) :
    ∀ γ : ℝ, γlo ≤ γ → Rc c γ < r := by
  intro γ hγ
  have htwo := log_two_mem
  have hpos : (0 : ℝ) ≤ 2 * logTwoLo := by numerics
  have hγ' : γlo * (2 * logTwoLo) ≤ γ * (2 * Real.log 2) :=
    mul_le_mul hγ (by linarith [htwo.1]) hpos (hγlo.trans hγ)
  rw [Rc, lnΛ_eq_add, Real.log_four,
    div_lt_iff₀ (by linarith [hBlo, hB.1, hγ', mul_nonneg hγlo hpos])]
  calc 2 * Real.log 2 ≤ 2 * logTwoHi := by linarith [htwo.2]
    _ < r * (Blo + γlo * (2 * logTwoLo)) := h
    _ ≤ r * (lnΛ c 0 + γ * (2 * Real.log 2)) :=
        mul_le_mul_of_nonneg_left (by linarith [hB.1, hγ']) hr

/-! ## Entries of Table 2

An entry needs two facts on its row, `hg` (an enclosure of `ln(1/ρ_c)/ln 4`) and `hR` (the `ε` of
the row is below `R_c(γ)` up to the largest `γ` of the row), and two rational numbers `θlo ≤ θhi`
that enclose its `θ`. -/

/-- What all entries have in common: if `θ` lies between `θlo` and `θhi` then the printed `γ₀` is
`γ` rounded down to four decimals, and `ε < R_c(γ)`. -/
private lemma entry_of_mem {c ε γ₀ θ θlo θhi glo ghi Γ : ℝ} (hg : gammaOf c 1 ∈ Set.Icc glo ghi)
    (hR : ∀ γ : ℝ, 0 ≤ γ → γ ≤ Γ → ε < Rc c γ) (hθ : θ ∈ Set.Icc θlo θhi) (hglo : 0 ≤ glo)
    (h0 : 0 ≤ θlo) (hdown : γ₀ ≤ θlo * glo) (hup : θhi * ghi < γ₀ + 0.0001)
    (hΓ : γ₀ + 0.0001 ≤ Γ) :
    γ₀ ≤ gammaOf c θ ∧ gammaOf c θ < γ₀ + 0.0001 ∧ ε < Rc c (gammaOf c θ) := by
  obtain ⟨hlow, hupp⟩ := gammaOf_mem hg hglo h0 hθ
  exact ⟨hdown.trans hlow, hupp.trans_lt hup,
    hR _ ((mul_nonneg h0 hglo).trans hlow) ((hupp.trans hup.le).trans hΓ)⟩

/-- If `q(θlo) ≤ q ≤ q(θhi)` then `q(θ) = q` for some `θ` between `θlo` and `θhi`. -/
theorem exists_qOf_eq {q θlo θhi : ℝ} (hlo : qOf θlo ≤ q) (hhi : q ≤ qOf θhi)
    (hle : θlo ≤ θhi := by numerics) : ∃ θ ∈ Set.Icc θlo θhi, qOf θ = q :=
  intermediate_value_Icc hle continuous_qOf.continuousOn ⟨hlo, hhi⟩

/-- An entry of the left half of Table 2, from an enclosure of the `θ` of its column. -/
theorem Table2Query.intro {c ε q γ₀ θlo θhi glo ghi Γ : ℝ}
    (hθ : ∃ θ ∈ Set.Icc θlo θhi, qOf θ = q) (hg : gammaOf c 1 ∈ Set.Icc glo ghi)
    (hR : ∀ γ : ℝ, 0 ≤ γ → γ ≤ Γ → ε < Rc c γ)
    (hc : 10 < c := by numerics) (hglo : 0 ≤ glo := by numerics) (h0 : 0 < θlo := by numerics)
    (h9 : θhi < 0.9 := by numerics) (hdown : γ₀ ≤ θlo * glo := by numerics)
    (hup : θhi * ghi < γ₀ + 0.0001 := by numerics) (hΓ : γ₀ + 0.0001 ≤ Γ := by numerics) :
    Table2Query c ε q γ₀ := by
  obtain ⟨θ, hθ, hq⟩ := hθ
  exact ⟨hc, θ, h0.trans_le hθ.1, hθ.2.trans_lt h9, hq,
    entry_of_mem hg hR hθ hglo h0.le hdown hup hΓ⟩

/-- An entry of the column `q = 0.43` of Table 2, which uses `θ = 1/9`. -/
theorem Table2Ninth.intro {c ε γ₀ glo ghi Γ : ℝ} (hg : gammaOf c 1 ∈ Set.Icc glo ghi)
    (hR : ∀ γ : ℝ, 0 ≤ γ → γ ≤ Γ → ε < Rc c γ)
    (hc : 10 < c := by numerics) (hglo : 0 ≤ glo := by numerics)
    (hdown : γ₀ ≤ 1 / 9 * glo := by numerics) (hup : 1 / 9 * ghi < γ₀ + 0.0001 := by numerics)
    (hΓ : γ₀ + 0.0001 ≤ Γ := by numerics) : Table2Ninth c ε γ₀ :=
  ⟨hc, entry_of_mem hg hR ⟨le_rfl, le_rfl⟩ hglo (by norm_num) hdown hup hΓ⟩

/-- An entry of the right half of Table 2: `γ + q` is at most `κ` at `θlo` (`hqlo`) and at least `κ`
at `θhi` (`hqhi`), so it equals `κ` in between. -/
theorem Table2Density.intro {c ε κ γ₀ glo ghi Γ : ℝ} (hg : gammaOf c 1 ∈ Set.Icc glo ghi)
    (hR : ∀ γ : ℝ, 0 ≤ γ → γ ≤ Γ → ε < Rc c γ)
    (θlo θhi : ℝ) (hqlo : qOf θlo ≤ κ - θlo * ghi) (hqhi : κ - θhi * glo ≤ qOf θhi)
    (hc : 10 < c := by numerics) (hκ : 0 < κ := by numerics) (hglo : 0 ≤ glo := by numerics)
    (h0 : 0 < θlo := by numerics) (hle : θlo ≤ θhi := by numerics) (h9 : θhi < 0.9 := by numerics)
    (hdown : γ₀ ≤ θlo * glo := by numerics) (hup : θhi * ghi < γ₀ + 0.0001 := by numerics)
    (hΓ : γ₀ + 0.0001 ≤ Γ := by numerics) : Table2Density c ε κ γ₀ := by
  have hbelow := (gammaOf_mem hg hglo h0.le ⟨le_rfl, le_rfl⟩).2
  have habove := (gammaOf_mem hg hglo (h0.le.trans hle) ⟨le_rfl, le_rfl⟩).1
  obtain ⟨θ, hθ, hκθ⟩ := intermediate_value_Icc hle (continuous_gammaOf_add_qOf c).continuousOn
    (show κ ∈ Set.Icc (gammaOf c θlo + qOf θlo) (gammaOf c θhi + qOf θhi) from
      ⟨by linarith [hbelow, hqlo], by linarith [habove, hqhi]⟩)
  exact ⟨hc, hκ, θ, h0.trans_le hθ.1, hθ.2.trans_lt h9, eq_sub_of_add_eq hκθ,
    entry_of_mem hg hR hθ hglo h0.le hdown hup hΓ⟩

/-- At the `θ` of a column of the left half, `R_c(γ) < r`. With `r = ε + 0.001` this shows that the
`ε` of a row is the smallest `R_c(γ)` of the row rounded down to three decimals (Section 4.4). -/
theorem exists_Rc_lt {c r q θlo θhi glo ghi Blo Bhi : ℝ} (hθ : ∃ θ ∈ Set.Icc θlo θhi, qOf θ = q)
    (hg : gammaOf c 1 ∈ Set.Icc glo ghi) (hB : lnΛ c 0 ∈ Set.Icc Blo Bhi)
    (hglo : 0 ≤ glo := by numerics) (h0 : 0 < θlo := by numerics) (h9 : θhi < 0.9 := by numerics)
    (hBlo : 0 < Blo := by numerics) (hr : 0 ≤ r := by numerics)
    (h : 2 * logTwoHi < r * (Blo + θlo * glo * (2 * logTwoLo)) := by numerics) :
    ∃ θ : ℝ, 0 < θ ∧ θ < 0.9 ∧ qOf θ = q ∧ Rc c (gammaOf c θ) < r := by
  obtain ⟨θ, hθ, hq⟩ := hθ
  exact ⟨θ, h0.trans_le hθ.1, hθ.2.trans_lt h9, hq,
    Rc_lt_of_lnΛ_zero_mem hB hBlo hr (mul_nonneg h0.le hglo) h _ (gammaOf_mem hg hglo h0.le hθ).1⟩

end ThreeSumApsp

end
end

section

/-!
# Table 2

Section 4.4 prescribes how an entry is computed. The left half has the `γ` of Corollary 31, "with
the c of the row and the θ that gives the q of the column (θ = 1/9 for q = 0.43)". The right half
has the `γ` of Corollary 32, "with the θ at which γ = κ - q". "The ε of a row of the table is the
smallest R_c(γ) over its entries." All values are rounded down (caption).

* The `θ` of a column of the left half does not depend on the row. It is enclosed between two
  decimal numbers (`exists_qOf_eq_010` to `exists_qOf_eq_090`): `q(θ)` is at most the `q` of the
  column at the lower number (`qOf_le`) and at least that `q` at the upper number (`le_qOf`), and it
  is continuous.
* A row (`table_2_c40` to `table_2_c10_5`) depends on `c` through two numbers: `ln(1/ρ_c)/ln 4`, by
  which `θ` is multiplied to give `γ` (`hg`), and the denominator of (11) at `γ = 0` (`hB`), which
  gives `ε < R_c(γ)` for every `γ` up to the largest one of the row (`hR`).
* An entry of the left half is `Table2Query.intro` at the enclosure of the `θ` of its column. An
  entry of the right half (`Table2Density.intro`) names two decimal numbers: at the lower one
  `γ + q ≤ κ` (`qOf_le`), at the upper one `γ + q ≥ κ` (`le_qOf`), so the root `θ` of `γ + q = κ`
  lies between them; and `γ = θ ln(1/ρ_c)/ln 4` has the printed four decimals at both.

How to read the numbers in the proofs. The two decimal numbers around a `θ` are `θ` cut after five
decimals and the next such number, or after six decimals where `γ` is too close to a multiple of
`0.0001`. The argument `k` of `qOf_le`, `le_qOf` and `log_mem` is the exponent of the power of two
nearest to the number whose logarithm is taken, and the second argument of `log_mem` is the number
of terms of the series.
-/

public section

open Finset

namespace ThreeSumApsp

/-! ## The `θ` of the columns of the left half -/

/-- The `θ` of the column `q = 0.10` is `0.01945042…`. -/
theorem exists_qOf_eq_010 : ∃ θ ∈ Set.Icc 0.01945 0.019451, qOf θ = 0.10 :=
  exists_qOf_eq (qOf_le (-6)) (le_qOf (-6))

/-- The `θ` of the column `q = 0.25` is `0.05754017…`. -/
theorem exists_qOf_eq_025 : ∃ θ ∈ Set.Icc 0.05754 0.05755, qOf θ = 0.25 :=
  exists_qOf_eq (qOf_le (-4)) (le_qOf (-4))

/-- The `θ` of the column `q = 0.50` is `0.13518246…`. -/
theorem exists_qOf_eq_050 : ∃ θ ∈ Set.Icc 0.13518 0.13519, qOf θ = 0.50 :=
  exists_qOf_eq (qOf_le (-3)) (le_qOf (-3))

/-- The `θ` of the column `q = 0.75` is `0.22855783…`. -/
theorem exists_qOf_eq_075 : ∃ θ ∈ Set.Icc 0.22855 0.22856, qOf θ = 0.75 :=
  exists_qOf_eq (qOf_le (-2)) (le_qOf (-2))

/-- The `θ` of the column `q = 0.90` is `0.29269537…`. -/
theorem exists_qOf_eq_090 : ∃ θ ∈ Set.Icc 0.29269 0.292696, qOf θ = 0.90 :=
  exists_qOf_eq (qOf_le (-2)) (le_qOf (-2))

/-- Caption of Table 2: at `θ = 1/9`, "more precisely, q = 0.4277…". -/
theorem qOf_ninth_mem : qOf (1 / 9) ∈ Set.Icc 0.42773 0.42774 :=
  ⟨le_qOf (-3), qOf_le (-3)⟩

/-! ## The six rows -/

/-- Table 2, the row `c = 40`. -/
theorem table_2_c40 :
    Table2Row 40 0.029 0.0205 0.0608 0.1175 0.1429 0.2417 0.3095
      0.0166 0.0473 0.1060 0.1720 0.2442 :=
  have hg : gammaOf 40 1 ∈ Set.Icc 1.057738 1.057739 := gammaOf_one_mem (log_mem 2 3)
  have hB : lnΛ 40 0 ∈ Set.Icc 46.919 46.920 := lnΛ_zero_mem (log_mem (-5) 2) (log_mem 0 2)
  have hR : ∀ γ : ℝ, 0 ≤ γ → γ ≤ 0.3096 → 0.029 < Rc 40 γ := lt_Rc_of_lnΛ_zero_mem hB
  { q010 := .intro exists_qOf_eq_010 hg hR
    q025 := .intro exists_qOf_eq_025 hg hR
    q043 := .intro hg hR
    q050 := .intro exists_qOf_eq_050 hg hR
    q075 := .intro exists_qOf_eq_075 hg hR
    q090 := .intro exists_qOf_eq_090 hg hR
    k010 := .intro hg hR 0.01574 0.01575 (qOf_le (-6)) (le_qOf (-6))
    k025 := .intro hg hR 0.04473 0.04474 (qOf_le (-4)) (le_qOf (-4))
    k050 := .intro hg hR 0.10029 0.10030 (qOf_le (-3)) (le_qOf (-3))
    k075 := .intro hg hR 0.162613 0.16262 (qOf_le (-3)) (le_qOf (-3))
    k100 := .intro hg hR 0.23090 0.23091 (qOf_le (-2)) (le_qOf (-2))
    eps := exists_Rc_lt exists_qOf_eq_090 hg hB }

/-- `ln(1/ρ_c)/ln 4` for `c = 21` (the proof of Corollary 26 uses it too). -/
theorem gammaOf_21_one_mem : gammaOf 21 1 ∈ Set.Icc 0.576001 0.576002 :=
  gammaOf_one_mem (log_mem 1 3)

/-- The denominator of (11) at `γ = 0` for `c = 21` (`Corollary26.Rc_digits` uses it too). -/
theorem lnΛ_21_zero_mem : lnΛ 21 0 ∈ Set.Icc 24.371 24.372 :=
  lnΛ_zero_mem (log_mem (-4) 3) (log_mem 0 3)

/-- Table 2, the row `c = 21`. -/
theorem table_2_c21 :
    Table2Row 21 0.056 0.0112 0.0331 0.0640 0.0778 0.1316 0.1685
      0.0099 0.0286 0.0653 0.1074 0.1546 :=
  have hg := gammaOf_21_one_mem
  have hB := lnΛ_21_zero_mem
  have hR : ∀ γ : ℝ, 0 ≤ γ → γ ≤ 0.1686 → 0.056 < Rc 21 γ := lt_Rc_of_lnΛ_zero_mem hB
  { q010 := .intro exists_qOf_eq_010 hg hR
    q025 := .intro exists_qOf_eq_025 hg hR
    q043 := .intro hg hR
    q050 := .intro exists_qOf_eq_050 hg hR
    q075 := .intro exists_qOf_eq_075 hg hR
    q090 := .intro exists_qOf_eq_090 hg hR
    k010 := .intro hg hR 0.01722 0.01723 (qOf_le (-6)) (le_qOf (-6))
    k025 := .intro hg hR 0.04970 0.04971 (qOf_le (-4)) (le_qOf (-4))
    k050 := .intro hg hR 0.11337 0.11338 (qOf_le (-3)) (le_qOf (-3))
    k075 := .intro hg hR 0.18647 0.18648 (qOf_le (-2)) (le_qOf (-2))
    k100 := .intro hg hR 0.26854 0.26855 (qOf_le (-2)) (le_qOf (-2))
    eps := exists_Rc_lt exists_qOf_eq_090 hg hB }

/-- For `c = 19` one has `ρ_c = 1/2`, so `γ` is exactly `θ/2`. -/
theorem gammaOf_19 (θ : ℝ) : gammaOf 19 θ = θ / 2 := by
  have htwo : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  rw [gammaOf, rhoC, Real.log_four, show (1 / (9 / (19 - 1)) : ℝ) = 2 by norm_num]
  field_simp

/-- The denominator of (11) at `γ = 0` for `c = 19` (Table 1's column on Section 2 uses it too). -/
theorem lnΛ_19_zero_mem : lnΛ 19 0 ∈ Set.Icc 22.015 22.016 :=
  lnΛ_zero_mem (log_mem (-4) 2) (log_mem 0 2)

/-- Table 2, the row `c = 19`. -/
theorem table_2_c19 :
    Table2Row 19 0.062 0.0097 0.0287 0.0555 0.0675 0.1142 0.1463
      0.0087 0.0253 0.0578 0.0954 0.1379 :=
  -- `ln(1/ρ_c)/ln 4` is exactly `1/2`, in the form that the entries take
  have hg : gammaOf 19 1 ∈ Set.Icc 0.5 0.5 := by rw [gammaOf_19]; norm_num
  have hB := lnΛ_19_zero_mem
  have hR : ∀ γ : ℝ, 0 ≤ γ → γ ≤ 0.1464 → 0.062 < Rc 19 γ := lt_Rc_of_lnΛ_zero_mem hB
  { q010 := .intro exists_qOf_eq_010 hg hR
    q025 := .intro exists_qOf_eq_025 hg hR
    q043 := .intro hg hR
    q050 := .intro exists_qOf_eq_050 hg hR
    q075 := .intro exists_qOf_eq_075 hg hR
    q090 := .intro exists_qOf_eq_090 hg hR
    k010 := .intro hg hR 0.01748 0.01749 (qOf_le (-6)) (le_qOf (-6))
    k025 := .intro hg hR 0.05060 0.05061 (qOf_le (-4)) (le_qOf (-4))
    k050 := .intro hg hR 0.11579 0.115794 (qOf_le (-3)) (le_qOf (-3))
    k075 := .intro hg hR 0.19099 0.190998 (qOf_le (-2)) (le_qOf (-2))
    k100 := .intro hg hR 0.27584 0.27585 (qOf_le (-2)) (le_qOf (-2))
    eps := exists_Rc_lt exists_qOf_eq_090 hg hB }

/-- Table 2, the row `c = 15`. -/
theorem table_2_c15 :
    Table2Row 15 0.079 0.0061 0.0183 0.0354 0.0430 0.0728 0.0932
      0.0057 0.0168 0.0389 0.0646 0.0941 :=
  have hg : gammaOf 15 1 ∈ Set.Icc 0.318714 0.318715 := gammaOf_one_mem (log_mem 1 5)
  have hB : lnΛ 15 0 ∈ Set.Icc 17.321 17.322 := lnΛ_zero_mem (log_mem (-4) 2) (log_mem 0 2)
  have hR : ∀ γ : ℝ, 0 ≤ γ → γ ≤ 0.0942 → 0.079 < Rc 15 γ := lt_Rc_of_lnΛ_zero_mem hB
  { q010 := .intro exists_qOf_eq_010 hg hR
    q025 := .intro exists_qOf_eq_025 hg hR
    q043 := .intro hg hR
    q050 := .intro exists_qOf_eq_050 hg hR
    q075 := .intro exists_qOf_eq_075 hg hR
    q090 := .intro exists_qOf_eq_090 hg hR
    k010 := .intro hg hR 0.01814 0.01815 (qOf_le (-6)) (le_qOf (-6))
    k025 := .intro hg hR 0.05290 0.05291 (qOf_le (-4)) (le_qOf (-4))
    k050 := .intro hg hR 0.12206 0.12207 (qOf_le (-3)) (le_qOf (-3))
    k075 := .intro hg hR 0.20286 0.20287 (qOf_le (-2)) (le_qOf (-2))
    k100 := .intro hg hR 0.29534 0.29535 (qOf_le (-2)) (le_qOf (-2))
    eps := exists_Rc_lt exists_qOf_eq_090 hg hB }

/-- Table 2, the row `c = 12`. -/
theorem table_2_c12 :
    Table2Row 12 0.099 0.0028 0.0083 0.0160 0.0195 0.0330 0.0423
      0.0027 0.0080 0.0186 0.0312 0.0459 :=
  have hg : gammaOf 12 1 ∈ Set.Icc 0.144753 0.144754 := gammaOf_one_mem (log_mem 0 4)
  have hB : lnΛ 12 0 ∈ Set.Icc 13.825 13.826 := lnΛ_zero_mem (log_mem (-4) 3) (log_mem 0 3)
  have hR : ∀ γ : ℝ, 0 ≤ γ → γ ≤ 0.0460 → 0.099 < Rc 12 γ := lt_Rc_of_lnΛ_zero_mem hB
  { q010 := .intro exists_qOf_eq_010 hg hR
    q025 := .intro exists_qOf_eq_025 hg hR
    q043 := .intro hg hR
    q050 := .intro exists_qOf_eq_050 hg hR
    q075 := .intro exists_qOf_eq_075 hg hR
    q090 := .intro exists_qOf_eq_090 hg hR
    k010 := .intro hg hR 0.01883 0.01884 (qOf_le (-6)) (le_qOf (-6))
    k025 := .intro hg hR 0.05532 0.05533 (qOf_le (-4)) (le_qOf (-4))
    k050 := .intro hg hR 0.12884 0.12885 (qOf_le (-3)) (le_qOf (-3))
    k075 := .intro hg hR 0.21599 0.21600 (qOf_le (-2)) (le_qOf (-2))
    k100 := .intro hg hR 0.31749 0.31750 (qOf_le (-2)) (le_qOf (-2))
    eps := exists_Rc_lt exists_qOf_eq_090 hg hB }

/-- Table 2, the row `c = 10.5`. -/
theorem table_2_c10_5 :
    Table2Row 10.5 0.114 0.0007 0.0022 0.0043 0.0052 0.0089 0.0114
      0.0007 0.0022 0.0052 0.0087 0.0129 :=
  have hg : gammaOf 10.5 1 ∈ Set.Icc 0.039001 0.039002 := gammaOf_one_mem (log_mem 0 3)
  have hB : lnΛ 10.5 0 ∈ Set.Icc 12.089 12.090 := lnΛ_zero_mem (log_mem (-3) 3) (log_mem 0 3)
  have hR : ∀ γ : ℝ, 0 ≤ γ → γ ≤ 0.0130 → 0.114 < Rc 10.5 γ := lt_Rc_of_lnΛ_zero_mem hB
  { q010 := .intro exists_qOf_eq_010 hg hR
    q025 := .intro exists_qOf_eq_025 hg hR
    q043 := .intro hg hR
    q050 := .intro exists_qOf_eq_050 hg hR
    q075 := .intro exists_qOf_eq_075 hg hR
    q090 := .intro exists_qOf_eq_090 hg hR
    k010 := .intro hg hR 0.01928 0.01929 (qOf_le (-6)) (le_qOf (-6))
    k025 := .intro hg hR 0.05692 0.05693 (qOf_le (-4)) (le_qOf (-4))
    k050 := .intro hg hR 0.13340 0.13341 (qOf_le (-3)) (le_qOf (-3))
    k075 := .intro hg hR 0.22500 0.22501 (qOf_le (-2)) (le_qOf (-2))
    k100 := .intro hg hR 0.33311 0.33312 (qOf_le (-2)) (le_qOf (-2))
    eps := exists_Rc_lt exists_qOf_eq_090 hg hB }

end ThreeSumApsp

end
end

section

/-!
# Corollary 26: the parameters `L = 21m`, `t = ⌈m/9⌉`

The proof of Corollary 26 from Theorem 30, in the five steps of the paper. The parts of these steps
that hold for all `L` and `t` are proved before (`Corollary26.setting_up` to
`dominated_cost8_of_eq_10`), and Corollary 31 uses them too. The exponents `γ` and `q` of the proof
are written `gammaOf 21 (1 / 9)` and `qOf (1 / 9)`: they are the `γ` and `q` of Corollary 31 at
`c = 21` and `θ = 1/9` (`Corollary26.gamma_eq`, `Corollary26.q_eq`). The result is
`Corollary26.costs`: for `N ≥ D^18` and `m = ⌈log_4 D⌉ ≥ 60` the hypothesis `N ≥ √K N₀` of Theorem
30 holds at `L = 21m` and `t = ⌈m/9⌉`, its preprocessing cost (8) (`cost8`) is `O(N²/D^{0.063})`,
and its query cost `L ∑_{d ≤ t} α_d` (`costQuery`) is `O(D^{0.437})`.

* Setting up. The inner dimension is padded to `D = 4^m` (`Corollary26.setting_up`). This changes no
  entry of the product (`Corollary26.padding`), it changes the bounds by a constant factor
  (`padded_le`), and the hypothesis reads `N ≥ 4^{18(m-1)}` (`Corollary26.hypothesis`). The number
  `t = ⌈m/9⌉` is `switchOf (1 / 9) m`, and `t ≤ m` (`switchOf_le`).
* Boxes. `ρ < 9/20` and `ρ^t ≤ (9/20)^{m/9} = D^{-γ}` with `γ = 0.0640…` (`Corollary26.rho_lt`,
  `Corollary26.rho_pow_le`, `Corollary26.gamma_digits`), so the first term of (8) is `O(m² N²/D^γ)`
  (`Corollary26.first_term`).
* Queries. `∑_{d ≤ t} α_d ≤ 72^t (9/8)^m < 72 D^q` with `q = 0.4277…` (`sum_alpha_le`,
  `Corollary26.sum_alpha_lt`, `Corollary26.q_digits`), so a query costs `O(m D^q)`
  (`Corollary26.query_cost`).
* Encodings. Inequality (10) bounds the last term of (8) and gives the hypothesis of Theorem 30
  (`Equation10.last_term`, `Equation10.tile_fits`). The standard bound on `K` (`Corollary26.le_K`)
  shows that the left-hand side of (10) is at most `√(21m+1) Λ^m` (`Corollary26.lhs10_le`);
  `Λ = 4.198… · 10^10` is below `4^18 = 6.871… · 10^10` by a factor of more than 1.63
  (`baseLambda_numeric`, `four_pow_eighteen_numeric`, `baseLambda_mul_lt`), and
  `1.63^m ≥ 4^18 √(21m+1)` for `m ≥ 60` (`Corollary26.threshold`). Together they give (10) for all
  `m ≥ 60` (`eq_10_corollary_26`).
* Conclusion. For `m ≥ 60` the hypothesis `N ≥ √K N₀` holds and (8) is `O(m² N²/D^γ)`
  (`Corollary26.tile_fits`, `dominated_cost8_of_eq_10`, `Corollary26.preprocessing`), the powers of
  `m` are absorbed into the exponents (`dominated_pow_mul_D_rpow`, `Corollary26.conclusion`), and
  the bounds are stated in the given `D` (`Corollary26.costs`). For `|W| ≤ N²/√D` queries the total
  is `O(N²/D^{0.063})` (`corollary_26_W`).

Bounds "up to a constant" are written with `Dominated`, in the one parameter `m` or in the record
`Sizes` of the given `D`, of `N` and of `m`. Two sentences of the proof are proved with the programs
(`wordRam_corollary_26`, `wordRam_corollary_26_wanted`): "(For m < 60, D is bounded by a constant,
and the corollary holds trivially.)" and "The bound for a set W follows by asking |W| queries." The
last section shows that the parameters of this proof are those of Corollary 31 and of Table 2 at
`c = 21` and `θ = 1/9`; nothing else rests on it.
-/

@[expose] public section

open Finset

namespace ThreeSumApsp

/-! ### Setting up -/

/-- Proof of Corollary 26, "Setting up": "since the original D was larger than 4^{m-1}, the
assumption N ≥ D^18 now reads N ≥ 4^{18(m-1)}". -/
theorem Corollary26.hypothesis {D₀ N m : ℕ} (hgt : 4 ^ (m - 1) < D₀) (hN : D₀ ^ 18 ≤ N) :
    4 ^ (18 * (m - 1)) ≤ N := by
  rw [mul_comm, pow_mul]
  exact (Nat.pow_le_pow_left hgt.le 18).trans hN

/-! ### Boxes -/

/-- Proof of Corollary 26: "ρ = 9m/(L-m+1) = 9m/(20m+1) < 9/20, so 1/(1-ρ) < 2". -/
theorem Corollary26.rho_lt (m : ℕ) :
    rho (21 * m) m = 9 * (m : ℝ) / (20 * (m : ℝ) + 1) ∧ rho (21 * m) m < 9 / 20 ∧
      1 / (1 - rho (21 * m) m) < 2 := by
  have heq : rho (21 * m) m = 9 * (m : ℝ) / (20 * (m : ℝ) + 1) := by
    rw [rho]
    push_cast
    ring_nf
  have hlt : rho (21 * m) m < 9 / 20 := by
    rw [heq, div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  refine ⟨heq, hlt, ?_⟩
  rw [div_lt_iff₀ (by linarith)]
  linarith

/-- Proof of Corollary 26: "since t ≥ m/9, also ρ^t ≤ (9/20)^{m/9} = D^{-γ}". -/
theorem Corollary26.rho_pow_le (m : ℕ) :
    rho (21 * m) m ^ switchOf (1 / 9) m ≤ (9 / 20 : ℝ) ^ ((m : ℝ) / 9) ∧
      (9 / 20 : ℝ) ^ ((m : ℝ) / 9) = (D m : ℝ) ^ (-gammaOf 21 (1 / 9)) := by
  obtain ⟨-, hlt, -⟩ := Corollary26.rho_lt m
  constructor
  · calc rho (21 * m) m ^ switchOf (1 / 9) m
        ≤ (9 / 20 : ℝ) ^ switchOf (1 / 9) m :=
          pow_le_pow_left₀ (rho_nonneg (by omega)) hlt.le _
      _ = (9 / 20 : ℝ) ^ ((switchOf (1 / 9) m : ℕ) : ℝ) := (Real.rpow_natCast _ _).symm
      _ ≤ (9 / 20 : ℝ) ^ ((m : ℝ) / 9) :=
          Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num)
            ((by ring_nf : (m : ℝ) / 9 = 1 / 9 * m).le.trans (Nat.le_ceil _))
  · -- `ρ_c = 9/20` at `c = 21`
    have h := rhoC_rpow_eq_D_rpow 21 (1 / 9) (by norm_num) m
    rwa [show rhoC 21 = 9 / 20 by norm_num [rhoC], show (1 / 9 : ℝ) * m = m / 9 by ring] at h

/-- Proof of Corollary 26: "γ := ln(20/9)/(9 ln 4)". This is the `γ` of Corollary 31 at `c = 21` and
`θ = 1/9`, where `ρ_c = 9/20`; the statements of this file write it `gammaOf 21 (1 / 9)`. -/
theorem Corollary26.gamma_eq : gammaOf 21 (1 / 9) = Real.log (20 / 9) / (9 * Real.log 4) := by
  have hfour : Real.log 4 ≠ 0 := log_four_pos.ne'
  rw [gammaOf, rhoC, show (1 / (9 / (21 - 1)) : ℝ) = 20 / 9 by norm_num]
  field_simp

/-- Proof of Corollary 26: "γ := ln(20/9)/(9 ln 4) = 0.0640…". The digits come from the bounds on
logarithms proved for Table 2. -/
theorem Corollary26.gamma_digits : 0.0640 < gammaOf 21 (1 / 9) ∧ gammaOf 21 (1 / 9) < 0.0641 := by
  have heq := gammaOf_eq_mul 21 (1 / 9)
  have hmem := gammaOf_21_one_mem
  exact ⟨by linarith [heq, hmem.1], by linarith [heq, hmem.2]⟩

/-- Proof of Corollary 26: "Hence the first term of (8) is O(m² N²/D^γ)". The common factor `N²` is
left out. -/
theorem Corollary26.first_term :
    Dominated (fun _ : ℕ => True)
      (fun m => ((21 * m : ℕ) : ℝ) * m *
        (rho (21 * m) m ^ switchOf (1 / 9) m / (1 - rho (21 * m) m)))
      fun m => (m : ℝ) ^ 2 * (D m : ℝ) ^ (-gammaOf 21 (1 / 9)) := by
  refine .of_le_const_mul (C := 42) (by norm_num) fun m _ => ?_
  obtain ⟨-, hlt, htwo⟩ := Corollary26.rho_lt m
  obtain ⟨hpow, heq⟩ := Corollary26.rho_pow_le m
  rw [heq] at hpow
  -- `ρ^t/(1-ρ) ≤ 2 D^{-γ}`
  have hdecay : rho (21 * m) m ^ switchOf (1 / 9) m / (1 - rho (21 * m) m)
      ≤ (D m : ℝ) ^ (-gammaOf 21 (1 / 9)) * 2 := by
    rw [div_eq_mul_one_div]
    exact mul_le_mul hpow htwo.le (one_div_nonneg.2 (by linarith)) (by positivity)
  calc ((21 * m : ℕ) : ℝ) * m * (rho (21 * m) m ^ switchOf (1 / 9) m / (1 - rho (21 * m) m))
      ≤ ((21 * m : ℕ) : ℝ) * m * ((D m : ℝ) ^ (-gammaOf 21 (1 / 9)) * 2) := by
        gcongr
    _ = 42 * ((m : ℝ) ^ 2 * (D m : ℝ) ^ (-gammaOf 21 (1 / 9))) := by
        push_cast
        ring

/-! ### Queries -/

/-- `72^{m/9} (9/8)^m = D^q`: at `θ = 1/9` the number `x = (1-θ)/θ` is 8. -/
private lemma rpow_div_nine_eq (m : ℕ) :
    (72 : ℝ) ^ ((m : ℝ) / 9) * (9 / 8 : ℝ) ^ m = (D m : ℝ) ^ qOf (1 / 9) := by
  have h := rpow_mul_pow_eq_D_rpow_qOf (θ := 1 / 9) (by norm_num) (by norm_num) m
  rwa [show (9 * ((1 - 1 / 9) / (1 / 9)) : ℝ) = 72 by norm_num,
    show (1 + 1 / ((1 - 1 / 9) / (1 / 9)) : ℝ) = 9 / 8 by norm_num,
    show (1 / 9 : ℝ) * m = m / 9 by ring] at h

/-- Proof of Corollary 26, the display of the step "Queries": "∑_{d=0}^{t} binom(m, d) 9^d ≤ 72^t
∑_{d=0}^{m} binom(m, d) 8^{-d} = 72^t (9/8)^m < 72 · (72 · (9/8)^9)^{m/9} = 72 D^q", with
`t = ⌈m/9⌉`. -/
theorem Corollary26.sum_alpha_lt (m : ℕ) :
    ∑ d ∈ range (switchOf (1 / 9) m + 1), (alpha m d : ℝ) < 72 * (D m : ℝ) ^ qOf (1 / 9) := by
  set t : ℕ := switchOf (1 / 9) m
  have htm : t ≤ m := switchOf_le (by norm_num) m
  -- "t < m/9 + 1"
  have htlt : (t : ℝ) < (m : ℝ) / 9 + 1 := by
    have h : (t : ℝ) < 1 / 9 * (m : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith
  calc ∑ d ∈ range (t + 1), (alpha m d : ℝ)
      ≤ (9 * 8) ^ t * (1 + 1 / 8 : ℝ) ^ m := sum_alpha_le (by norm_num) (by norm_num) htm
    _ = 72 ^ t * (9 / 8 : ℝ) ^ m := by norm_num
    _ < 72 * (72 : ℝ) ^ ((m : ℝ) / 9) * (9 / 8 : ℝ) ^ m := by
        gcongr
        calc (72 : ℝ) ^ t = (72 : ℝ) ^ (t : ℝ) := (Real.rpow_natCast _ _).symm
          _ < (72 : ℝ) ^ ((m : ℝ) / 9 + 1) :=
              Real.rpow_lt_rpow_of_exponent_lt (by norm_num) htlt
          _ = 72 * (72 : ℝ) ^ ((m : ℝ) / 9) := by
              rw [Real.rpow_add (by norm_num), Real.rpow_one, mul_comm]
    _ = 72 * (D m : ℝ) ^ qOf (1 / 9) := by
        rw [mul_assoc, rpow_div_nine_eq]

/-- Proof of Corollary 26: "q := ln(72 · (9/8)^9)/(9 ln 4)". This is the `q` of Corollary 31 at
`θ = 1/9`; the statements of this file write it `qOf (1 / 9)`. -/
theorem Corollary26.q_eq : qOf (1 / 9) = Real.log (72 * (9 / 8) ^ 9) / (9 * Real.log 4) := by
  have hfour := log_four_pos.ne'
  have h72 : Real.log 72 = Real.log 8 + Real.log 9 := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  rw [qOf, entropy, show (1 : ℝ) - 1 / 9 = 8 / 9 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num),
    Real.log_one, Real.log_mul (by norm_num) (by positivity), Real.log_pow,
    Real.log_div (by norm_num) (by norm_num), h72]
  field_simp
  ring

/-- Proof of Corollary 26: "q := ln(72 · (9/8)^9)/(9 ln 4) = 0.4277…". The digits come from the
bounds on logarithms proved for Table 2. -/
theorem Corollary26.q_digits : 0.4277 < qOf (1 / 9) ∧ qOf (1 / 9) < 0.4278 :=
  ⟨lt_of_lt_of_le (by norm_num) qOf_ninth_mem.1, lt_of_le_of_lt qOf_ninth_mem.2 (by norm_num)⟩

/-- Proof of Corollary 26: "Hence a query takes O(L D^q) = O(m D^q) time." -/
theorem Corollary26.query_cost :
    Dominated (fun _ : ℕ => True) (fun m => costQuery (21 * m) m (switchOf (1 / 9) m))
      fun m => (m : ℝ) * (D m : ℝ) ^ qOf (1 / 9) := by
  refine .of_le_const_mul (C := 21 * 72) (by norm_num) fun m _ => ?_
  calc costQuery (21 * m) m (switchOf (1 / 9) m)
      ≤ ((21 * m : ℕ) : ℝ) * (72 * (D m : ℝ) ^ qOf (1 / 9)) :=
        mul_le_mul_of_nonneg_left (Corollary26.sum_alpha_lt m).le (Nat.cast_nonneg _)
    _ = 21 * 72 * ((m : ℝ) * (D m : ℝ) ^ qOf (1 / 9)) := by
        push_cast
        ring

/-! ### Encodings -/

/-- Proof of Corollary 26: "the standard bound [...] gives K = binom(21m, m) ≥ 1/(21m+1) ·
(21^21/20^20)^m". -/
theorem Corollary26.le_K {m : ℕ} (hm : 1 ≤ m) :
    ((21 : ℝ) ^ 21 / 20 ^ 20) ^ m / (21 * (m : ℝ) + 1) ≤ (K (21 * m) m : ℝ) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  -- the standard bound at `n = 21m`, `k = m`
  have hstd : ((21 : ℝ) * m) ^ (21 * m)
      ≤ (21 * (m : ℝ) + 1) * ((K (21 * m) m : ℝ) * (m : ℝ) ^ m * ((20 : ℝ) * m) ^ (20 * m)) := by
    have h := Nat.pow_self_le_mul_choose_mul_pow_mul_pow (n := 21 * m) (k := m) (by omega)
    rw [show 21 * m - m = 20 * m by omega] at h
    unfold K
    exact_mod_cast h
  -- the powers of `m` cancel: `m^{21m} = m^m m^{20m}`
  have hsplit : (m : ℝ) ^ (21 * m) = (m : ℝ) ^ m * (m : ℝ) ^ (20 * m) := by
    rw [← pow_add]
    congr 1
    omega
  rw [mul_pow, mul_pow, hsplit] at hstd
  have hcancel : (21 : ℝ) ^ (21 * m)
      ≤ (K (21 * m) m : ℝ) * ((20 : ℝ) ^ (20 * m) * (21 * (m : ℝ) + 1)) := by
    refine le_of_mul_le_mul_right (hstd.trans_eq ?_)
      (show 0 < (m : ℝ) ^ m * (m : ℝ) ^ (20 * m) by positivity)
    ring
  rwa [div_pow, ← pow_mul, ← pow_mul, div_div, div_le_iff₀ (by positivity)]

/-- The base `Λ` of the proof of Corollary 26: "Λ := 10^21 · (20/9)^{1/9} / ((21^21/20^20)^{1/2} ·
3^20)". -/
noncomputable def baseLambda : ℝ :=
  10 ^ 21 * (20 / 9 : ℝ) ^ (1 / 9 : ℝ) / (Real.sqrt (21 ^ 21 / 20 ^ 20) * 3 ^ 20)

/-- Proof of Corollary 26: "the left-hand side of (10) is at most √(21m+1) · Λ^m". -/
theorem Corollary26.lhs10_le {m : ℕ} (hm : 1 ≤ m) :
    lhs10 (21 * m) m (gammaOf 21 (1 / 9)) ≤ Real.sqrt (21 * (m : ℝ) + 1) * baseLambda ^ m := by
  -- "D^γ = (20/9)^{m/9}, 10^L = 10^{21m}, and N₀ = 3^{20m}"
  have hD : (D m : ℝ) ^ gammaOf 21 (1 / 9) = ((20 / 9 : ℝ) ^ (1 / 9 : ℝ)) ^ m := by
    have hfour := log_four_pos.ne'
    rw [Corollary26.gamma_eq, cast_D_rpow, ← Real.rpow_mul_natCast (by norm_num),
      Real.rpow_def_of_pos (by norm_num)]
    congr 1
    field_simp
  have hN0 : (N0 (21 * m) m : ℝ) = ((3 : ℝ) ^ 20) ^ m := by
    rw [N0, show 21 * m - m = 20 * m by omega, pow_mul]
    simp only [Nat.cast_pow, Nat.cast_ofNat]
  have hroot : 0 < Real.sqrt (21 * (m : ℝ) + 1) := Real.sqrt_pos.2 (by positivity)
  have hs : 0 < Real.sqrt (21 ^ 21 / 20 ^ 20) := Real.sqrt_pos.2 (by positivity)
  -- the bound on `K`, under the square root
  have hK : Real.sqrt (21 ^ 21 / 20 ^ 20) ^ m / Real.sqrt (21 * (m : ℝ) + 1)
      ≤ Real.sqrt (K (21 * m) m) := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [div_pow, ← pow_mul, mul_comm m 2, pow_mul, Real.sq_sqrt (by positivity),
      Real.sq_sqrt (by positivity)]
    exact Corollary26.le_K hm
  rw [lhs10, sqrtKN0, hD, hN0, pow_mul]
  calc ((20 / 9 : ℝ) ^ (1 / 9 : ℝ)) ^ m * ((10 : ℝ) ^ 21) ^ m
        / (Real.sqrt (K (21 * m) m) * ((3 : ℝ) ^ 20) ^ m)
      ≤ ((20 / 9 : ℝ) ^ (1 / 9 : ℝ)) ^ m * ((10 : ℝ) ^ 21) ^ m
        / (Real.sqrt (21 ^ 21 / 20 ^ 20) ^ m / Real.sqrt (21 * (m : ℝ) + 1)
          * ((3 : ℝ) ^ 20) ^ m) := by
        gcongr
    _ = Real.sqrt (21 * (m : ℝ) + 1) * baseLambda ^ m := by
        rw [baseLambda, div_pow, mul_pow, mul_pow]
        field_simp

/-- Proof of Corollary 26: `Λ` "= 4.198… · 10^10". Eighteenth powers are compared: `Λ^18` is a
rational number. -/
theorem baseLambda_numeric : 4.198 * 10 ^ 10 < baseLambda ∧ baseLambda < 4.199 * 10 ^ 10 := by
  have hpow : baseLambda ^ 18
      = (10 ^ 21) ^ 18 * (20 / 9) ^ 2 / ((21 ^ 21 / 20 ^ 20) ^ 9 * (3 ^ 20) ^ 18) := by
    rw [baseLambda, div_pow, mul_pow, mul_pow, ← Real.rpow_mul_natCast (by norm_num),
      pow_mul (Real.sqrt _) 2 9, Real.sq_sqrt (by positivity)]
    norm_num
  exact ⟨lt_of_pow_lt_pow_left₀ 18 (by unfold baseLambda; positivity) (by rw [hpow]; norm_num),
    lt_of_pow_lt_pow_left₀ 18 (by norm_num) (by rw [hpow]; norm_num)⟩

/-- Proof of Corollary 26: "Its base 4^18 = 6.871… · 10^10". -/
theorem four_pow_eighteen_numeric :
    6.871 * 10 ^ 10 < (4 : ℝ) ^ 18 ∧ (4 : ℝ) ^ 18 < 6.872 * 10 ^ 10 := by
  constructor <;> norm_num

/-- Proof of Corollary 26: `4^18` "is larger than Λ by a factor of more than 1.63". -/
theorem baseLambda_mul_lt : 1.63 * baseLambda < 4 ^ 18 :=
  calc 1.63 * baseLambda < 1.63 * (4.199 * 10 ^ 10) :=
        mul_lt_mul_of_pos_left baseLambda_numeric.2 (by norm_num)
    _ < 6.871 * 10 ^ 10 := by norm_num
    _ < 4 ^ 18 := four_pow_eighteen_numeric.1

/-- Proof of Corollary 26: "1.63^m ≥ 4^18 √(21m+1), which is the case for all m ≥ 60". -/
theorem Corollary26.threshold {m : ℕ} (hm : 60 ≤ m) :
    (4 : ℝ) ^ 18 * Real.sqrt (21 * (m : ℝ) + 1) ≤ 1.63 ^ m := by
  -- the squares: `4^36 (21m + 1) ≤ 1.63^{2m}`, by induction from `m = 60`
  have hsq : (4 : ℝ) ^ 36 * (21 * (m : ℝ) + 1) ≤ (1.63 ^ m) ^ 2 := by
    induction m, hm using Nat.le_induction with
    | base => norm_num
    | succ n hn ih =>
      have hn' : (60 : ℝ) ≤ n := by exact_mod_cast hn
      rw [pow_succ (1.63 : ℝ), mul_pow]
      push_cast
      -- `1.63²` times the bound for `n`, and `21 (n + 1) + 1 ≤ 1.63² (21n + 1)`
      linarith [ih, hn']
  rw [← le_div_iff₀' (by positivity)]
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  rwa [div_pow, le_div_iff₀' (by positivity), ← pow_mul]

/-- Equation (10), `D^γ · 10^L / (√K N₀) ≤ N`, where it is printed, in the proof of Corollary 26.
There `D = 4^m`, "L := 21m", "γ := ln(20/9)/(9 ln 4)", "K = binom(21m, m)", "N₀ = 3^{20m}", and "the
assumption N ≥ D^18 now reads N ≥ 4^{18(m-1)}". The inequality "holds whenever
1.63^m ≥ 4^18 √(21m+1), which is the case for all m ≥ 60". -/
theorem eq_10_corollary_26 (m N : ℕ) (hm : 60 ≤ m) (hN : 4 ^ (18 * (m - 1)) ≤ N) :
    (D m : ℝ) ^ (Real.log (20 / 9) / (9 * Real.log 4)) * (10 : ℝ) ^ (21 * m)
        / (Real.sqrt (K (21 * m) m) * (N0 (21 * m) m : ℝ))
      ≤ (N : ℝ) := by
  have hΛ0 : 0 ≤ baseLambda := by linarith [baseLambda_numeric.1]
  have hΛ : baseLambda ≤ 4 ^ 18 / 1.63 := by
    rw [le_div_iff₀' (by norm_num)]
    exact baseLambda_mul_lt.le
  rw [← Corollary26.gamma_eq]
  calc lhs10 (21 * m) m (gammaOf 21 (1 / 9))
      ≤ Real.sqrt (21 * (m : ℝ) + 1) * baseLambda ^ m := Corollary26.lhs10_le (by omega)
    _ ≤ Real.sqrt (21 * (m : ℝ) + 1) * ((4 : ℝ) ^ 18 / 1.63) ^ m := by gcongr
    _ = (4 : ℝ) ^ 18 * Real.sqrt (21 * (m : ℝ) + 1) / 1.63 ^ m * (4 : ℝ) ^ (18 * (m - 1)) := by
        obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
        rw [Nat.add_sub_cancel, div_pow, ← pow_mul]
        field_simp
        ring
    _ ≤ 1 * (4 : ℝ) ^ (18 * (m - 1)) := by
        gcongr
        exact (div_le_one (by positivity)).2 (Corollary26.threshold hm)
    _ ≤ (N : ℝ) := by
        rw [one_mul]
        exact_mod_cast hN

/-! ### Conclusion -/

/-- The range of the step "Conclusion": "m ≥ 60", and "N ≥ 4^{18(m-1)}". -/
structure Sizes.Large26 (p : Sizes) : Prop where
  m_ge : 60 ≤ p.m
  N_ge : 4 ^ (18 * (p.m - 1)) ≤ p.N

/-- Inequality (10) holds in this range (`eq_10_corollary_26`). -/
theorem Sizes.Large26.lhs10_le {p : Sizes} (h : p.Large26) :
    lhs10 (21 * p.m) p.m (gammaOf 21 (1 / 9)) ≤ p.N := by
  rw [Corollary26.gamma_eq]
  exact eq_10_corollary_26 p.m p.N h.m_ge h.N_ge

/-- Proof of Corollary 26, "Conclusion": "For m ≥ 60, Theorem 30 thus applies": its hypothesis
`N ≥ √K N₀` holds. -/
theorem Corollary26.tile_fits {p : Sizes} (h : p.Large26) : sqrtKN0 (21 * p.m) p.m ≤ p.N :=
  Equation10.tile_fits (by omega) (by linarith [Corollary26.gamma_digits.1]) h.lhs10_le

/-- Proof of Corollary 26, "Conclusion": "The preprocessing takes O(m² N²/D^γ) time and space". -/
theorem Corollary26.preprocessing :
    Dominated Sizes.Large26 (fun p => cost8 (21 * p.m) p.m (switchOf (1 / 9) p.m) p.N)
      fun p => (p.m : ℝ) ^ 2 * (D p.m : ℝ) ^ (-gammaOf 21 (1 / 9)) * (p.N : ℝ) ^ 2 :=
  dominated_cost8_of_eq_10 (Lof := fun m => 21 * m) Corollary26.first_term (fun _ _ => trivial)
    (fun p hp => le_mul_of_one_le_left (by positivity)
      (one_le_pow₀ (Nat.one_le_cast.2 (le_trans (by norm_num) hp.m_ge))))
    fun _ hp => hp.lhs10_le

/-- Proof of Corollary 26, "Conclusion": "Since m = O(log D) and the exponents γ - 0.063 and 0.437 -
q are positive, we have m² = O(D^{γ-0.063}) and m = O(D^{0.437-q})". In general, `m^e D^a = O(D^b)`
for `D = 4^m` and `a < b`. -/
theorem dominated_pow_mul_D_rpow {a b : ℝ} (hab : a < b) (e : ℕ) :
    Dominated (fun _ : ℕ => True) (fun m => (m : ℝ) ^ e * (D m : ℝ) ^ a)
      fun m => (D m : ℝ) ^ b := by
  refine ((dominated_rpow_mul_log_pow_rpow hab e).comp (fun m : ℕ => (D m : ℝ))
    fun m (_ : True) => one_le_cast_D m).mono_left fun m _ => ?_
  have hm := cast_le_log_cast_D m
  rw [mul_comm]
  gcongr

/-- Proof of Corollary 26, "Conclusion", with `D = 4^m`: "which gives the bounds O(N²/D^{0.063}) and
O(D^{0.437}) of the corollary". -/
theorem Corollary26.conclusion :
    Dominated Sizes.Large26 (fun p => cost8 (21 * p.m) p.m (switchOf (1 / 9) p.m) p.N)
        (fun p => (D p.m : ℝ) ^ (-0.063 : ℝ) * (p.N : ℝ) ^ 2) ∧
      Dominated (fun _ : ℕ => True) (fun m => costQuery (21 * m) m (switchOf (1 / 9) m))
        fun m => (D m : ℝ) ^ (0.437 : ℝ) := by
  -- "the exponents γ - 0.063 and 0.437 - q are positive"
  have hγ : -gammaOf 21 (1 / 9) < -0.063 := by linarith [Corollary26.gamma_digits.1]
  have hq : qOf (1 / 9) < 0.437 := by linarith [Corollary26.q_digits.2]
  exact ⟨Corollary26.preprocessing.trans
      (((dominated_pow_mul_D_rpow hγ 2).comp Sizes.m fun _ _ => trivial).mul_right
        fun _ _ => sq_nonneg _),
    Corollary26.query_cost.trans (by simpa only [pow_one] using dominated_pow_mul_D_rpow hq 1)⟩

/-- The instances of Corollary 26 from the threshold on: `N ≥ D^{18}` and `m = ⌈log_4 D⌉ ≥ 60`. -/
structure Sizes.Corollary26 (p : Sizes) : Prop where
  N_ge : p.D₀ ^ 18 ≤ p.N
  m_eq : p.m = ⌈Real.logb 4 (p.D₀ : ℝ)⌉₊
  m_ge : 60 ≤ p.m

/-- `D ≥ 2`, since `m = 0` for `D ≤ 1`. -/
theorem Sizes.Corollary26.setUp {p : Sizes} (h : p.Corollary26) : p.SetUp := by
  obtain ⟨-, hm, hm60⟩ := h
  refine ⟨?_, hm⟩
  by_contra hlt
  obtain h0 | h1 : p.D₀ = 0 ∨ p.D₀ = 1 := by omega
  · simp only [h0, Nat.cast_zero, Real.logb_zero, Nat.ceil_zero] at hm
    omega
  · simp only [h1, Nat.cast_one, Real.logb_one, Nat.ceil_zero] at hm
    omega

/-- After "Setting up", these instances are in the range of the step "Conclusion". -/
theorem Sizes.Corollary26.large {p : Sizes} (h : p.Corollary26) : p.Large26 :=
  ⟨h.m_ge, Corollary26.hypothesis h.setUp.gt h.N_ge⟩

/-- Corollary 26, the costs of Theorem 30 at "L := 21m and t := ⌈m/9⌉", in terms of the given `D`:
there is a constant `C` such that for all `N ≥ D^{18}` with `m = ⌈log_4 D⌉ ≥ 60` the hypothesis
`N ≥ √K N₀` of Theorem 30 holds, the expression (8) is at most `C N²/D^{0.063}`, and the query cost
is at most `C D^{0.437}`. -/
theorem Corollary26.costs :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ D₀ N m : ℕ, D₀ ^ 18 ≤ N → m = ⌈Real.logb 4 (D₀ : ℝ)⌉₊ → 60 ≤ m →
      sqrtKN0 (21 * m) m ≤ N ∧
      cost8 (21 * m) m (switchOf (1 / 9) m) N ≤ C * ((N : ℝ) ^ 2 / (D₀ : ℝ) ^ (0.063 : ℝ)) ∧
      costQuery (21 * m) m (switchOf (1 / 9) m) ≤ C * (D₀ : ℝ) ^ (0.437 : ℝ) := by
  -- the padding "changes D by a factor less than 4, which only affects the constants"
  have hpad : ∀ a : ℝ, Dominated Sizes.Corollary26 (fun p => (D p.m : ℝ) ^ a)
      fun p => (p.D₀ : ℝ) ^ a := fun a => by
    simpa only [pow_zero, mul_one] using (padded_le a 0).mono_dom fun _ hp => hp.setUp
  have hpre := ((Corollary26.conclusion.1.mono_dom fun _ hp => hp.large).trans
    ((hpad (-0.063)).mul_right fun _ _ => sq_nonneg _)).congr (fun _ _ => rfl)
      fun p _ => show (p.D₀ : ℝ) ^ (-0.063 : ℝ) * (p.N : ℝ) ^ 2
          = (p.N : ℝ) ^ 2 / (p.D₀ : ℝ) ^ (0.063 : ℝ) by
        rw [Real.rpow_neg (Nat.cast_nonneg _)]
        ring
  have hquery := (Corollary26.conclusion.2.comp Sizes.m fun _ _ => trivial).trans (hpad 0.437)
  obtain ⟨C, hC, hboth⟩ := hpre.exists_const_and hquery (fun _ _ => by positivity)
    fun _ _ => by positivity
  exact ⟨C, hC, fun D₀ N m hN hm hm60 =>
    have hp : Sizes.Corollary26 ⟨D₀, N, m⟩ := ⟨hN, hm, hm60⟩
    ⟨Corollary26.tile_fits hp.large, hboth _ hp⟩⟩

/-- Corollary 26: `|W| D^{0.437} + N²/D^{0.063}` "is O(N²/D^{0.063}) whenever |W| ≤ N²/√D"
(with constant 2).

NOTE.  The paper states no lower bound on `D`; `D ≥ 1` is assumed, as in `Items.Corollary_26`. -/
theorem corollary_26_W (N D₀ W : ℕ) (hD : 1 ≤ D₀)
    (hW : (W : ℝ) ≤ (N : ℝ) ^ 2 / Real.sqrt (D₀ : ℝ)) :
    (W : ℝ) * (D₀ : ℝ) ^ (0.437 : ℝ) + (N : ℝ) ^ 2 / (D₀ : ℝ) ^ (0.063 : ℝ)
      ≤ 2 * ((N : ℝ) ^ 2 / (D₀ : ℝ) ^ (0.063 : ℝ)) := by
  have hD0 : (0 : ℝ) < (D₀ : ℝ) := by exact_mod_cast hD
  have hpowq : 0 < (D₀ : ℝ) ^ (0.437 : ℝ) := Real.rpow_pos_of_pos hD0 _
  have hpowγ : 0 < (D₀ : ℝ) ^ (0.063 : ℝ) := Real.rpow_pos_of_pos hD0 _
  have hsqrt : 0 < Real.sqrt (D₀ : ℝ) := Real.sqrt_pos.mpr hD0
  -- `D^{0.437} D^{0.063} = √D`.
  have hprod : (D₀ : ℝ) ^ (0.437 : ℝ) * (D₀ : ℝ) ^ (0.063 : ℝ) = Real.sqrt (D₀ : ℝ) := by
    rw [← Real.rpow_add hD0, Real.sqrt_eq_rpow]
    norm_num
  have hqueries : (W : ℝ) * (D₀ : ℝ) ^ (0.437 : ℝ) ≤ (N : ℝ) ^ 2 / (D₀ : ℝ) ^ (0.063 : ℝ) := by
    calc (W : ℝ) * (D₀ : ℝ) ^ (0.437 : ℝ)
        ≤ (N : ℝ) ^ 2 / Real.sqrt (D₀ : ℝ) * (D₀ : ℝ) ^ (0.437 : ℝ) := by gcongr
      _ = (N : ℝ) ^ 2 / (D₀ : ℝ) ^ (0.063 : ℝ) := by
          rw [← hprod]
          field_simp
  linarith

/-! ### The parameters `c = 21` and `θ = 1/9` of Corollary 31 and Table 2

The sentence before Corollary 26 says: "It is the entry c = 21, q = 0.43 of Table 2". The parameters
of the proof above are those of Corollary 31 at `c = 21`, `θ = 1/9`: this holds for `L`
(`levelsOf_21`), for `γ` and `q` (`Corollary26.gamma_eq` and `Corollary26.q_eq` above), and for `Λ`
(`baseLambda_eq_exp_lnΛ`). The condition `ε < R_c(γ)` holds at `ε = 1/18` (`Corollary26.Rc_digits`),
and `N ≥ D^18` gives the condition `D ≤ N^{0.056}` of the row `c = 21` of the table, which is
`table_2_c21` (`Corollary26.row_condition`). Nothing else rests on this section. -/

/-- "L := 21m" is the `L = ⌈cm⌉` of Corollary 31 at `c = 21`. -/
theorem levelsOf_21 (m : ℕ) : levelsOf 21 m = 21 * m := by
  unfold levelsOf
  rw [show (21 : ℝ) * (m : ℝ) = ((21 * m : ℕ) : ℝ) by push_cast; ring, Nat.ceil_natCast]

/-- Section 4.4: the `Λ` of (11), whose logarithm is `lnΛ c γ`, is "the general form of the base Λ
above". At `c = 21` and `θ = 1/9` it is the `Λ` of the proof of Corollary 26. -/
theorem baseLambda_eq_exp_lnΛ : baseLambda = Real.exp (lnΛ 21 (gammaOf 21 (1 / 9))) := by
  have hfour := log_four_pos.ne'
  -- `21 H(1/21) = ln(21^21/20^20)`
  have hH : 21 * entropy (1 / 21) = Real.log ((21 : ℝ) ^ 21 / 20 ^ 20) := by
    rw [entropy, show (1 : ℝ) - 1 / 21 = 20 / 21 by norm_num,
      Real.log_div (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num),
      Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_one]
    push_cast
    ring
  have hlog : Real.log baseLambda = 21 * Real.log 10 + 1 / 9 * Real.log (20 / 9)
      - (1 / 2 * Real.log ((21 : ℝ) ^ 21 / 20 ^ 20) + 20 * Real.log 3) := by
    rw [baseLambda, Real.log_div (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_rpow (by norm_num), Real.log_sqrt (by positivity)]
    push_cast
    ring
  rw [← Real.exp_log (show 0 < baseLambda by unfold baseLambda; positivity), hlog, ← hH, lnΛ,
    Corollary26.gamma_eq]
  congr 1
  field_simp
  ring

/-- At `c = 21` and `θ = 1/9` the number `R_c(γ)` lies between 0.0566 and 0.0567, so the condition
`ε < R_c(γ)` of Corollary 31 holds at `ε = 1/18`. -/
theorem Corollary26.Rc_digits :
    0.0566 < Rc 21 (gammaOf 21 (1 / 9)) ∧ Rc 21 (gammaOf 21 (1 / 9)) < 0.0567 ∧
      1 / 18 < Rc 21 (gammaOf 21 (1 / 9)) := by
  obtain ⟨hγlo, hγhi⟩ := Corollary26.gamma_digits
  have hlow : 0.0566 < Rc 21 (gammaOf 21 (1 / 9)) :=
    (lt_Rc_of_lnΛ_zero_mem (Γ := 0.0641) lnΛ_21_zero_mem) _ (by linarith) hγhi.le
  have hupp : Rc 21 (gammaOf 21 (1 / 9)) < 0.0567 :=
    (Rc_lt_of_lnΛ_zero_mem (γlo := 0.0640) lnΛ_21_zero_mem) _ hγlo.le
  exact ⟨hlow, hupp, lt_trans (by norm_num) hlow⟩

/-- Table 2: "every entry of the row holds whenever D ≤ N^ε", and the row `c = 21` has `ε = 0.056`.
Under the hypothesis `N ≥ D^{18}` of Corollary 26 this condition holds: `D ≤ N^{1/18}`, and
`1/18 < 0.056`. -/
theorem Corollary26.row_condition (N D₀ : ℕ) (hD : 1 ≤ D₀) (hN : D₀ ^ 18 ≤ N) :
    (D₀ : ℝ) ≤ (N : ℝ) ^ (1 / 18 : ℝ) ∧ (D₀ : ℝ) ≤ (N : ℝ) ^ (0.056 : ℝ) := by
  have hD0 : (0 : ℝ) ≤ (D₀ : ℝ) := Nat.cast_nonneg _
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by
    have : 1 ≤ N := (Nat.one_le_pow _ _ hD).trans hN
    exact_mod_cast this
  have hN' : (D₀ : ℝ) ^ 18 ≤ (N : ℝ) := by exact_mod_cast hN
  have h18 : (D₀ : ℝ) ≤ (N : ℝ) ^ (1 / 18 : ℝ) := by
    calc (D₀ : ℝ) = ((D₀ : ℝ) ^ 18) ^ (1 / 18 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hD0]
          norm_num
      _ ≤ (N : ℝ) ^ (1 / 18 : ℝ) := Real.rpow_le_rpow (by positivity) hN' (by norm_num)
  exact ⟨h18, h18.trans (Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num))⟩

end ThreeSumApsp

end
end

section

/-!
# Corollary 26: the parameters 21, 1/9 and 60, and the regime N ≥ D^18

Corollary 26 is the case c = 21, θ = 1/9 of the programs with rational parameters, with the
threshold 60 (`ratParams26`): the preprocessing calls that of Theorem 30 with L = 21 m and t = ⌈m/9⌉
if m = ⌈log₄ D⌉ ≥ 60. On the inputs with N ≥ D^18, and for m ≥ 60, the hypotheses of Theorem 30 hold
at these L and t (`hyp30_26`), and its two cost expressions are O(N²/D^{0.063}) and O(D^{0.437})
(`costs26`); both come from `Corollary26.costs`. Then the bound N²/D^{0.063} (`preBound26`) and what
is used about it. `regime26` puts this in the form in which the statements about the programs with
rational parameters ask for it (`CostsWithin`).
-/

@[expose] public section

open ThreeSumApsp

namespace Light.Sec4

open ThreeSumApsp.Spec Finset

/-! ## The parameters -/

/-- The parameters of Corollary 26 in the program text: "L := 21m and t := ⌈m/9⌉", and the 60 of
"for all m ≥ 60". -/
def ratParams26 : RatParams where
  a := 21
  b := 1
  p := 1
  q := 9
  m₀ := 60
  hb := le_rfl
  hq := by norm_num
  hc := by norm_num
  hp := le_rfl
  hθ := by norm_num
  hm₀ := by norm_num

/-- L = 21 m. -/
theorem ratParams26_L (m : ℕ) : ratParams26.L m = 21 * m := by
  simp [RatParams.L, ratParams26]

/-- t = ⌈m/9⌉. -/
theorem ratParams26_t (m : ℕ) : ratParams26.t m = (m + 8) / 9 := by
  simp [RatParams.t, ratParams26]

/-- The 60 of "for all m ≥ 60": below it the program computes inner products. -/
theorem ratParams26_m₀ : ratParams26.m₀ = 60 := rfl

/-- The parameters of Theorem 30: L = 21 m. -/
def par26 (N D₀ : ℕ) : Sec2.Par := ⟨21 * logFour D₀, logFour D₀, N⟩
/-- t = ⌈m/9⌉. -/
def switch26 (D₀ : ℕ) : ℕ := (logFour D₀ + 8) / 9

/-- At the parameters of Corollary 26, Theorem 30 is used with L = 21 m. -/
theorem parOf_ratParams26 (N D₀ : ℕ) : parOf ratParams26 N D₀ = par26 N D₀ := by
  simp only [parOf, par26, ratParams26_L]

/-- At the parameters of Corollary 26, Theorem 30 is used with t = ⌈m/9⌉. -/
theorem switchOf31_ratParams26 (D₀ : ℕ) : switchOf31 ratParams26 D₀ = switch26 D₀ := by
  simp only [switchOf31, switch26, ratParams26_t]

/-- The ceiling ⌈m/9⌉ in natural numbers. -/
theorem switchOf_ninth (m : ℕ) : switchOf (1 / 9) m = (m + 8) / 9 := by
  have h := switchOf_div 1 m (q := 9) (by norm_num)
  norm_num at h
  exact h

/-! ## The two cost expressions -/

/-- The bound of the preprocessing of Corollary 26. -/
noncomputable def preBound26 (D₀ N : ℕ) : ℝ := (N : ℝ) ^ 2 / (D₀ : ℝ) ^ (0.063 : ℝ)

/-- **The costs of Theorem 30 at the parameters of Corollary 26**, for m ≥ 60. -/
theorem costs26 : ∃ C : ℝ, 0 ≤ C ∧
    ∀ D₀ N : ℕ, D₀ ^ 18 ≤ N → 60 ≤ logFour D₀ → Hyp30 (par26 N D₀) (switch26 D₀) ∧
      cost8 (21 * logFour D₀) (logFour D₀) (switch26 D₀) N ≤ C * preBound26 D₀ N ∧
      costQuery (21 * logFour D₀) (logFour D₀) (switch26 D₀) ≤ C * (D₀ : ℝ) ^ (0.437 : ℝ) := by
  obtain ⟨C, hC, h⟩ := Corollary26.costs
  refine ⟨C, hC, fun D₀ N hN hm => ?_⟩
  obtain ⟨hN0, hcost8, hquery⟩ := h D₀ N (logFour D₀) hN (ceil_logb_four D₀).symm hm
  rw [switchOf_ninth] at hcost8 hquery
  refine ⟨⟨le_trans (by norm_num) hm, ?_, ?_, hN0⟩, hcost8, hquery⟩
  · change 10 * logFour D₀ ≤ 21 * logFour D₀
    omega
  · change (logFour D₀ + 8) / 9 ≤ logFour D₀
    omega

/-- Proof of Corollary 26: "For m ≥ 60, Theorem 30 thus applies". -/
theorem hyp30_26 {N D₀ : ℕ} (hN : D₀ ^ 18 ≤ N) (hm : 60 ≤ logFour D₀) :
    Hyp30 (par26 N D₀) (switch26 D₀) := by
  obtain ⟨_, -, hcosts⟩ := costs26
  exact (hcosts D₀ N hN hm).1

/-! ## The overheads -/

/-- `N D₀ ≤ N²/D₀^{0.063}`, because `D₀^{1.063} ≤ D₀^{18} ≤ N`. -/
theorem N_mul_D_le_preBound26 {D₀ N : ℕ} (hD : 1 ≤ D₀) (hN : D₀ ^ 18 ≤ N) :
    (N : ℝ) * (D₀ : ℝ) ≤ preBound26 D₀ N := by
  have hD1 : (1 : ℝ) ≤ (D₀ : ℝ) := by exact_mod_cast hD
  have hD0 : (0 : ℝ) < (D₀ : ℝ) := by linarith
  have hle : (D₀ : ℝ) * (D₀ : ℝ) ^ (0.063 : ℝ) ≤ (N : ℝ) :=
    calc (D₀ : ℝ) * (D₀ : ℝ) ^ (0.063 : ℝ) = (D₀ : ℝ) ^ (1.063 : ℝ) := by
          rw [show (1.063 : ℝ) = 1 + 0.063 by norm_num, Real.rpow_add hD0, Real.rpow_one]
      _ ≤ (D₀ : ℝ) ^ ((18 : ℕ) : ℝ) := Real.rpow_le_rpow_of_exponent_le hD1 (by norm_num)
      _ ≤ (N : ℝ) := by
          rw [Real.rpow_natCast]
          exact_mod_cast hN
  rw [preBound26, le_div_iff₀ (by positivity), mul_assoc, sq]
  gcongr

/-- N ≥ 1, because N ≥ D^18. -/
theorem one_le_of_pow_eighteen_le {D₀ N : ℕ} (hD : 1 ≤ D₀) (hN : D₀ ^ 18 ≤ N) : 1 ≤ N :=
    le_trans (Nat.one_le_pow _ _ hD) hN

/-- N ≥ D, because N ≥ D^18. -/
theorem le_of_pow_eighteen_le {D₀ N : ℕ} (hD : 1 ≤ D₀) (hN : D₀ ^ 18 ≤ N) : D₀ ≤ N := by
  refine le_trans ?_ hN
  calc D₀ = D₀ ^ 1 := (pow_one _).symm
    _ ≤ D₀ ^ 18 := Nat.pow_le_pow_right hD (by norm_num)

/-- The bound of the preprocessing is at least 1. -/
theorem one_le_preBound26 {D₀ N : ℕ} (hD : 1 ≤ D₀) (hN : D₀ ^ 18 ≤ N) : 1 ≤ preBound26 D₀ N := by
  refine le_trans ?_ (N_mul_D_le_preBound26 hD hN)
  have : 1 ≤ N * D₀ := Nat.mul_pos (one_le_of_pow_eighteen_le hD hN) hD
  exact_mod_cast this

/-! ## The regime -/

/-- **The regime N ≥ D^18.** There is a constant with which, on these inputs, the two bounds of
Corollary 26 dominate the two costs of Theorem 30 at L = 21 m and t = ⌈m/9⌉ for m ≥ 60. -/
theorem regime26 : ∃ C : ℝ, 0 ≤ C ∧ ∀ N D₀ : ℕ, 1 ≤ D₀ → D₀ ^ 18 ≤ N →
    CostsWithin ratParams26 C N D₀ (preBound26 D₀ N) ((D₀ : ℝ) ^ (0.437 : ℝ)) := by
  obtain ⟨C, hC, hcost⟩ := costs26
  refine ⟨C, hC, fun N D₀ hD hN => ⟨one_le_of_pow_eighteen_le hD hN, hD,
    le_of_pow_eighteen_le hD hN, one_le_preBound26 hD hN,
    Real.one_le_rpow (by exact_mod_cast hD) (by norm_num), fun hm => ?_⟩⟩
  rw [parOf_ratParams26, switchOf31_ratParams26, ratParams26_L]
  exact hcost D₀ N hN hm

end Light.Sec4

end
end

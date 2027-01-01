module

public import Submission.M127
public import Submission.M128
public import Submission.M13
public import Submission.M130
public import Submission.M131
public import Submission.M133
public import Submission.M134
public import Submission.M135
public import Submission.M137
public import Submission.M138
public import Submission.M160
public import Submission.M165
public import Submission.M166
public import Submission.M167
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
# `sr2lnkra_ed_done`: the output-bound constants (`ModSr2LayNestedKindRamEdDn7b`)

Prefix `sr2lnkre`. `sr2lkrwBnd c d ps = c * (Σ ps + 1)^d` covers `a + x` when `x ≤ (Σ ps + 1)^K`,
`a + 1 ≤ c`, `K ≤ d`. Instances: `x = 2 nT + 3 nB`-type layout sizes (`nT, nF, PA ≤ N^K`, `nB = nb`).
-/

namespace APSPResearch.Modular.SharedRows

theorem sr2lnkre_bnd_ge (a : ℕ) {x K c d S : ℕ} (hS : 1 ≤ S) (hx : x ≤ S ^ K) (hc : a + 1 ≤ c)
    (hd : K ≤ d) : a + x ≤ c * S ^ d := by
  have h1 : S ^ K ≤ S ^ d := Nat.pow_le_pow_right hS hd
  have h2 : 1 ≤ S ^ d := Nat.one_le_pow _ _ hS
  calc a + x ≤ a * S ^ d + S ^ d := by nlinarith
    _ = (a + 1) * S ^ d := by ring
    _ ≤ c * S ^ d := Nat.mul_le_mul_right _ hc

/-- `N ≤ Σ ps` for `ps = [N, …]` (`sr2lkrwSum`), so `N^K ≤ (Σ ps)^K`. -/
theorem sr2lnkre_N_le_sum (N numR numI numJ w : ℕ) :
    N ≤ sr2lkrwSum [N, numR, numI, numJ, 2 ^ w] := by
  unfold sr2lkrwSum; simp; generalize 2 ^ w = q; omega

theorem sr2lnkre_bnd_N {a x K c d N numR numI numJ w : ℕ} (hx : x ≤ N ^ K) (hc : a + 1 ≤ c)
    (hd : K ≤ d) : a + x ≤ sr2lkrwBnd c d [N, numR, numI, numJ, 2 ^ w] := by
  have hS : 1 ≤ sr2lkrwSum [N, numR, numI, numJ, 2 ^ w] := by unfold sr2lkrwSum; simp
  refine sr2lnkre_bnd_ge a hS (hx.trans (Nat.pow_le_pow_left (sr2lnkre_N_le_sum N numR numI numJ w) _)) hc hd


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
# `sr2lnkra_ed_done`: the polynomial need (`ModSr2LayNestedKindRamEdDn7c`)

Prefix `sr2lnkre`. `sr2lnkre_poly_ge`: `cst + cst · R J nT ≤ polyBound s k [N, R, I, J, 2^w]` for `nT ≤ N^K`
(`s = cst + 1`, `k = K + 2`). The need of the package is `sr2bd2Need s k` (`sr2bd2_need_poly`).
-/

namespace APSPResearch.Modular.SharedRows

open Light

theorem sr2lnkre_poly_ge (cst K : ℕ) :
    ∀ (N numR numI numJ w nT : ℕ), nT ≤ N ^ K →
      cst + cst * (numR * numJ * nT) ≤ polyBound (cst + 1) (K + 2) [N, numR, numI, numJ, 2 ^ w] := by
  intro N numR numI numJ w nT hnT
  unfold polyBound
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  set M := (N + 1) * ((numR + 1) * ((numI + 1) * ((numJ + 1) * (2 ^ w + 1)))) with hM
  have hM1 : 1 ≤ M := Nat.succ_le_of_lt (by positivity)
  have hRM : numR ≤ M := by
    have : numR + 1 ≤ M := by
      calc numR + 1 ≤ (N + 1) * (numR + 1) := Nat.le_mul_of_pos_left _ (by omega)
        _ ≤ M := by
          rw [hM]
          have : 1 ≤ (numI + 1) * ((numJ + 1) * (2 ^ w + 1)) := Nat.succ_le_of_lt (by positivity)
          calc (N + 1) * (numR + 1) = (N + 1) * ((numR + 1) * 1) := by ring
            _ ≤ (N + 1) * ((numR + 1) * ((numI + 1) * ((numJ + 1) * (2 ^ w + 1)))) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ this)
    omega
  have hJM : numJ ≤ M := by
    have : numJ + 1 ≤ M := by
      rw [hM]
      have h1 : 1 ≤ (N + 1) * ((numR + 1) * (numI + 1)) := Nat.succ_le_of_lt (by positivity)
      calc numJ + 1 ≤ (numJ + 1) * (2 ^ w + 1) := Nat.le_mul_of_pos_right _ (by positivity)
        _ ≤ ((N + 1) * ((numR + 1) * (numI + 1))) * ((numJ + 1) * (2 ^ w + 1)) :=
          Nat.le_mul_of_pos_left _ h1
        _ = _ := by ring
    omega
  have hNM : N ≤ M := by
    have : N + 1 ≤ M := Nat.le_mul_of_pos_right _ (by positivity)
    omega
  clear_value M
  have hT : nT ≤ M ^ K := hnT.trans (Nat.pow_le_pow_left hNM K)
  have hX : numR * numJ * nT ≤ M ^ (K + 2) := by
    calc numR * numJ * nT ≤ M * M * M ^ K := Nat.mul_le_mul (Nat.mul_le_mul hRM hJM) hT
      _ = M ^ (K + 2) := by ring
  have h1 : 1 ≤ M ^ (K + 2) := Nat.one_le_pow _ _ hM1
  have h2s : 2 * cst ≤ 2 ^ (cst + 1) := by
    have := Nat.lt_two_pow_self (n := cst)
    calc 2 * cst ≤ 2 * 2 ^ cst := by omega
      _ = 2 ^ (cst + 1) := by ring
  calc cst + cst * (numR * numJ * nT) ≤ cst * M ^ (K + 2) + cst * M ^ (K + 2) := by nlinarith
    _ = (2 * cst) * M ^ (K + 2) := by ring
    _ ≤ 2 ^ (cst + 1) * M ^ (K + 2) := Nat.mul_le_mul_right _ h2s

theorem sr2lnkre_pb_def (s k : ℕ) (N numR numI numJ w : ℕ) :
    polyBound s k [N, numR, numI, numJ, 2 ^ w] =
      2 ^ s * ((N + 1) * ((numR + 1) * ((numI + 1) * ((numJ + 1) * (2 ^ w + 1))))) ^ k := by
  unfold polyBound
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]

theorem sr2lnkre_pb_mono {s s' k k' : ℕ} {N numR numI numJ w : ℕ} (hs : s ≤ s') (hk : k ≤ k') :
    polyBound s k [N, numR, numI, numJ, 2 ^ w] ≤ polyBound s' k' [N, numR, numI, numJ, 2 ^ w] := by
  rw [sr2lnkre_pb_def, sr2lnkre_pb_def]
  have hM : 1 ≤ (N + 1) * ((numR + 1) * ((numI + 1) * ((numJ + 1) * (2 ^ w + 1)))) :=
    Nat.succ_le_of_lt (by positivity)
  exact Nat.mul_le_mul (Nat.pow_le_pow_right two_pos hs) (Nat.pow_le_pow_right hM hk)

/-- A quantity `≤ N^K` is `≤ polyBound s k` for `K ≤ k`. -/
theorem sr2lnkre_pb_ge_pow {x K s k N numR numI numJ w : ℕ} (hx : x ≤ N ^ K) (hk : K ≤ k) :
    x ≤ polyBound s k [N, numR, numI, numJ, 2 ^ w] := by
  rw [sr2lnkre_pb_def]
  set M := (N + 1) * ((numR + 1) * ((numI + 1) * ((numJ + 1) * (2 ^ w + 1)))) with hM
  have hM1 : 1 ≤ M := Nat.succ_le_of_lt (by positivity)
  have hNM : N ≤ M := by
    have : N + 1 ≤ M := Nat.le_mul_of_pos_right _ (by positivity)
    omega
  calc x ≤ N ^ K := hx
    _ ≤ M ^ K := Nat.pow_le_pow_left hNM K
    _ ≤ M ^ k := Nat.pow_le_pow_right hM1 hk
    _ ≤ 2 ^ s * M ^ k := Nat.le_mul_of_pos_left _ (by positivity)

/-- `c · x ≤ polyBound s k` for `x ≤ N^K`, `c ≤ 2^s`, `K ≤ k`. -/
theorem sr2lnkre_pb_ge_mul {c x K s k N numR numI numJ w : ℕ} (hx : x ≤ N ^ K) (hc : c ≤ 2 ^ s)
    (hk : K ≤ k) : c * x ≤ polyBound s k [N, numR, numI, numJ, 2 ^ w] := by
  rw [sr2lnkre_pb_def]
  set M := (N + 1) * ((numR + 1) * ((numI + 1) * ((numJ + 1) * (2 ^ w + 1)))) with hM
  have hM1 : 1 ≤ M := Nat.succ_le_of_lt (by positivity)
  have hNM : N ≤ M := by
    have : N + 1 ≤ M := Nat.le_mul_of_pos_right _ (by positivity)
    omega
  exact Nat.mul_le_mul hc ((hx.trans (Nat.pow_le_pow_left hNM K)).trans (Nat.pow_le_pow_right hM1 hk))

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
# `sr2lnkra_ed_done`: the output bound covers the layout and the edges (`ModSr2LayNestedKindRamEdDn11e`)

Prefix `sr2lnkre`. For `c >= D + 40 + 9 nb`, `d >= K0 + 3`, `nT <= N^K0`:
`D + 19 + 2 nT + 3 nb + 8 <= bnd` (the low layout region) and `2 + (6 + nb) · numR numJ nT <= bnd`
(the edge table and class table, `o1` of `sr2lnkre_run_meets`), `bnd = sr2lkrwBnd c d [N, numR, numI, numJ, 2^w]`.
-/

namespace APSPResearch.Modular.SharedRows

theorem sr2lnkre_out_bnd {D nb nB K0 c d N numR numI numJ w nT : ℕ} (hN : 2 ≤ N) (hnT : nT ≤ N ^ K0)
    (hnB : nB ≤ N ^ K0) (hc : D + 40 + 9 * nb ≤ c) (hd : K0 + 4 ≤ d) :
    D + 19 + 2 * nT + 3 * nB + 8 ≤ sr2lkrwBnd c d [N, numR, numI, numJ, 2 ^ w] ∧
    2 + (6 + nb) * (numR * numJ * nT) ≤ sr2lkrwBnd c d [N, numR, numI, numJ, 2 ^ w] := by
  have hx : 2 * nT + 3 * nB ≤ N ^ (K0 + 3) := by
    have h8 : 8 ≤ N ^ 3 := by
      calc 8 = 2 ^ 3 := by norm_num
        _ ≤ N ^ 3 := Nat.pow_le_pow_left hN 3
    rw [pow_add]
    nlinarith [Nat.zero_le (N ^ K0)]
  refine ⟨?_, ?_⟩
  · have := sr2lnkre_bnd_N (a := D + 27) (x := 2 * nT + 3 * nB) (K := K0 + 3) (c := c) (d := d)
      (numR := numR) (numI := numI) (numJ := numJ) (w := w) hx (by omega) (by omega)
    omega
  clear hx
  unfold sr2lkrwBnd
  have hS' : sr2lkrwSum [N, numR, numI, numJ, 2 ^ w] = N + numR + numI + numJ + 2 ^ w + 1 := by
    simp [sr2lkrwSum]
  rw [hS']
  obtain ⟨S, hSS⟩ : ∃ S, S = N + numR + numI + numJ + 2 ^ w + 1 := ⟨_, rfl⟩
  rw [← hSS]
  have h2w : 0 < 2 ^ w := by positivity
  have hS1 : 1 ≤ S := by omega
  have hNS : N ≤ S := by omega
  have hRS : numR ≤ S := by omega
  have hJS : numJ ≤ S := by omega
  have hT : nT ≤ S ^ K0 := hnT.trans (Nat.pow_le_pow_left hNS _)
  have hcap : numR * numJ * nT ≤ S ^ d := by
    calc numR * numJ * nT ≤ S * S * S ^ K0 := Nat.mul_le_mul (Nat.mul_le_mul hRS hJS) hT
      _ = S ^ (K0 + 2) := by ring
      _ ≤ S ^ d := Nat.pow_le_pow_right hS1 (by omega)
  have h1 : 1 ≤ S ^ d := Nat.one_le_pow _ _ hS1
  calc 2 + (6 + nb) * (numR * numJ * nT) ≤ 2 * S ^ d + (6 + nb) * S ^ d := by
        have := Nat.mul_le_mul_left (6 + nb) hcap
        omega
    _ = (8 + nb) * S ^ d := by ring
    _ ≤ c * S ^ d := Nat.mul_le_mul_right _ (by omega)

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
# Nested kind RAM, wTups package: the pool decode with long division, part 1 (`ModSr2LayNestedKindRamTuAsTP1e`)

Prefix `sr2lnkrtTuAsTP`. Agent TP1. `sr2lnkrtTuAsTPDpIE` = `sr2lnkrtTuDpIE` with `q = ρ / SL`, `nm = q / AO`, `ao = q % AO` by `sr2lnkrexmLdiv/Ldiv/Lmd`
(levels `11 + K, 12 + K, 13 + K` unchanged). `sr2lnkrtTuAsTPDpI_pre`: the three values with times `TdQ B = LdT B B + 30` (twice) and `TdM B = LdT B B + 180`,
for `ρ, SL, AO ≤ B`, `16 * (B + B + 2) ≤ M ≤ W`.
-/

namespace APSPResearch.Modular.SharedRows

open Sr2lnkrexG


def sr2lnkrtTuAsTPTdQ (B : ℕ) : ℕ := sr2lnkrexmLdT B B + 30
def sr2lnkrtTuAsTPTdM (B : ℕ) : ℕ := sr2lnkrexmLdT B B + 180

set_option maxHeartbeats 8000000 in
theorem sr2lnkrtTuAsTPDpI_pre {W : ℤ} {S PB D K : ℕ} {ν : ℕ → ℤ} {e0 : List ℕ} {SL AO ρ B M : ℕ}
    {sSL sAO : ℕ} (hl : e0.length = 11 + K)
    (vρ : (6 + K) < e0.length ∧ e0.getD (6 + K) 0 = ρ)
    (vSL : (3 + sSL) < e0.length ∧ e0.getD (3 + sSL) 0 = SL)
    (vAO : (3 + sAO) < e0.length ∧ e0.getD (3 + sAO) 0 = AO)
    (hSL : 1 ≤ SL) (hAO : 1 ≤ AO) (hρB : ρ ≤ B) (hSB : SL ≤ B) (hAB : AO ≤ B)
    (hMW : (M : ℤ) ≤ W) (hW16 : 16 * (B + B + 2) ≤ M) :
    Sr2lnkrexG W S PB D ν (sr2lnkrexmLdiv (11 + K) (.v (6 + K)) (.v (3 + sSL))) e0 (ρ / SL)
      (sr2lnkrtTuAsTPTdQ B) ∧
    Sr2lnkrexG W S PB D ν (sr2lnkrexmLdiv (12 + K) (.v (11 + K)) (.v (3 + sAO))) (e0 ++ [ρ / SL])
      (ρ / SL / AO) (sr2lnkrtTuAsTPTdQ B) ∧
    Sr2lnkrexG W S PB D ν (sr2lnkrexmLmd (13 + K) (.v (11 + K)) (.v (3 + sAO)))
      ((e0 ++ [ρ / SL]) ++ [ρ / SL / AO]) (ρ / SL % AO) (sr2lnkrtTuAsTPTdM B) := by
  have hWn : ∀ a : ℕ, a ≤ M → (a : ℤ) ≤ W := fun a ha => le_trans (by exact_mod_cast ha) hMW
  have hqρ : ρ / SL ≤ ρ := Nat.div_le_self _ _
  have hnq : ρ / SL / AO ≤ ρ / SL := Nat.div_le_self _ _
  have vq : (11 + K) < (e0 ++ [ρ / SL]).length ∧ (e0 ++ [ρ / SL]).getD (11 + K) 0 = ρ / SL := by
    refine ⟨by simp [hl], ?_⟩
    have := sr2lnkrexm_getD_app e0 [ρ / SL] 0
    rw [hl] at this; simpa using this
  have gρ := vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) vρ.1 vρ.2 (hWn ρ (by omega))
  have vSL' : (3 + sSL) < (e0 ++ [ρ]).length ∧ (e0 ++ [ρ]).getD (3 + sSL) 0 = SL :=
    ⟨by have := vSL.1; simp; omega, by rw [sr2lnkrexm_getD_left _ vSL.1]; exact vSL.2⟩
  have gSL := vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) vSL'.1 vSL'.2 (hWn SL (by omega))
  have g1 := ldiv (ℓ := 11 + K) hl gρ gSL hSL (hWn _ (by omega))
  have m1 : sr2lnkrexmLdT ρ SL ≤ sr2lnkrexmLdT B B := sr2lnkrexm_ldT_mono hρB hSB
  have m2 : sr2lnkrexmLdT (ρ / SL) AO ≤ sr2lnkrexmLdT B B := sr2lnkrexm_ldT_mono (by omega) hAB
  refine ⟨g1.mono (by unfold sr2lnkrtTuAsTPTdQ; omega), ?_, ?_⟩
  · have gq := vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) vq.1 vq.2 (hWn (ρ / SL) (by omega))
    have vAO' : (3 + sAO) < (e0 ++ [ρ / SL] ++ [ρ / SL]).length ∧
        (e0 ++ [ρ / SL] ++ [ρ / SL]).getD (3 + sAO) 0 = AO :=
      ⟨by have := vAO.1; simp; omega, by
        rw [sr2lnkrexm_getD_left _ (by have := vAO.1; simp; omega), sr2lnkrexm_getD_left _ vAO.1]
        exact vAO.2⟩
    have gAO := vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) vAO'.1 vAO'.2 (hWn AO (by omega))
    have := ldiv (ℓ := 12 + K) (by simp [hl]; omega) gq gAO hAO (hWn _ (by omega))
    refine this.mono ?_
    unfold sr2lnkrtTuAsTPTdQ; omega
  · have vq2 : (11 + K) < ((e0 ++ [ρ / SL]) ++ [ρ / SL / AO]).length ∧
        ((e0 ++ [ρ / SL]) ++ [ρ / SL / AO]).getD (11 + K) 0 = ρ / SL := by
      refine ⟨by simp [hl], ?_⟩
      rw [sr2lnkrexm_getD_left _ vq.1]; exact vq.2
    have vA : (3 + sAO) < (e0 ++ [ρ / SL] ++ [ρ / SL / AO] ++ [ρ / SL]).length ∧
        (e0 ++ [ρ / SL] ++ [ρ / SL / AO] ++ [ρ / SL]).getD (3 + sAO) 0 = AO :=
      ⟨by have := vAO.1; simp; omega, by
        rw [sr2lnkrexm_getD_left _ (by have := vAO.1; simp; omega),
          sr2lnkrexm_getD_left _ (by have := vAO.1; simp; omega), sr2lnkrexm_getD_left _ vAO.1]
        exact vAO.2⟩
    have ga := vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) vq2.1 vq2.2
      (hWn (ρ / SL) (by omega))
    have gb := vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) vA.1 vA.2 (hWn AO (by omega))
    have := lmd (ℓ := 13 + K) (by simp [hl]; omega) ga gb hAO (hWn _ (by omega))
    refine this.mono ?_
    unfold sr2lnkrtTuAsTPTdM; omega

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
# Nested kind RAM, wTups package: the JOF stage with long division (`ModSr2LayNestedKindRamTuAsTP1h`)

Prefix `sr2lnkrtTuAsTP`. Agent TP1. Copies with long division for `ρ / SL`, `/ AO`, `% AO`, `% SL`:
`sr2lnkrtTuAsTPJofISl` (slot `ρ % SL`, `Lmd`), `_JofI_rule`, `_ChBJofE`, `_ChBJof_meets`, `_B12Td` (time with `TdQ BB`, `TdM BB`), `_B12_pfq`, `_B13Jof_meets`.
Hypotheses `hQ hQm hM` become `hρB : ρ ≤ B`, `hSB : SL ≤ B`, `hAB : AO ≤ B`, `hW16 : 16 * (BB + BB + 2) ≤ M`.
-/

namespace APSPResearch.Modular.SharedRows

open Light Sr2lnkrexG

def sr2lnkrtTuAsTPJofISl (K sSL ℓ : ℕ) : Sr2lnkrexE := sr2lnkrexmLmd ℓ (.v (6 + K)) (.v (3 + sSL))

set_option maxHeartbeats 4000000 in
/-- **The JOF body.** -/
theorem sr2lnkrtTuAsTPJofI_rule {W : ℤ} {S PB D A n H K m dv INVA npv nInv td BB SL M pl : ℕ}
    {hvf : ℕ → ℕ} {pf : ℕ → List ℕ} {μ : ℕ → ℤ} {off : ℕ → ℕ} {dp : Sr2lnkrexE}
    {inv0 : ℕ → ℕ} {dpv : ℕ → ℕ → ℕ} {sInv snPv sSL : ℕ} (hpl : ∀ τ, (pf τ).length = pl)
    (hsInv : sInv < K) (hsnPv : snPv < K) (hsSL : sSL < K)
    (hvInv : hvf sInv = INVA) (hvnPv : hvf snPv = npv) (hvSL : hvf sSL = SL) (hSL : 1 ≤ SL)
    (hd : Sr2lnkrtTuPfQ PB D A n H K hvf μ m dv off pf fun ν τ ρ _ env =>
      Sr2lnkrexG W S PB D ν dp env (dpv τ ρ) td)
    (hSW : (S : ℤ) ≤ W) (hPS : PB ≤ S)
    (hI : ∀ x < nInv, μ (INVA + x) = (inv0 x : ℤ)) (hIB : INVA + nInv ≤ PB)
    (hIH : INVA + nInv ≤ H ∨ H + K ≤ INVA) (hIA : INVA + nInv ≤ A ∨ A + n ≤ INVA)
    (hdl : ∀ τ < m, ∀ ρ < off (τ + 1) - off τ, dpv τ ρ < npv → ρ % SL * npv + dpv τ ρ < nInv)
    (hyW : ∀ x < nInv, (inv0 x : ℤ) ≤ W)
    (hvW : ∀ s < K, ((hvf s : ℕ) : ℤ) ≤ W) (hMW : (M : ℤ) ≤ W) (hρB : ∀ τ < m, ∀ ρ < off (τ + 1) - off τ, ρ ≤ BB) (hSB : SL ≤ BB)
    (hW16 : 16 * (BB + BB + 2) ≤ M) :
    Sr2lnkrtTuPfQ PB D A n H K hvf μ m dv off pf fun ν τ ρ f env =>
      Sr2lnkrexG W S PB D ν (sr2lnkrtTuDpJofE (.v (3 + sInv)) (sr2lnkrtTuAsTPJofISl K sSL (7 + K + pl))
        (.v (3 + snPv)) dp) env
        (sr2lnkrtTuJofSV inv0 npv (fun _ ρ => ρ % SL) dpv τ ρ f)
        (td + 15 + 12 + max (15 + ((sr2lnkrtTuAsTPTdM BB + 15 + 20) + td + 20) + 20 + 15) 10) := by
  have hWn : ∀ a : ℕ, a ≤ M → (a : ℤ) ≤ W := fun a ha => le_trans (by exact_mod_cast ha) hMW
  have hhd : ∀ ν : ℕ → ℤ, ∀ f' τ ρ : ℕ, ∀ xs : List ℕ, ∀ s < K, ∀ y : ℕ, hvf s = y → (y : ℤ) ≤ W →
      Sr2lnkrtTuBqEnv K H PB hvf f' τ ρ xs →
      Sr2lnkrexG W S PB D ν (.v (3 + s)) (xs ++ pf τ) y 15 := by
    intro ν f' τ ρ xs s hs y hy hyW hxs
    refine vat (by simp [hxs.1, hpl]; omega) ?_ hyW
    rw [sr2lnkrexm_getD_left _ (by rw [hxs.1]; omega), hxs.2.2.2.1 s hs, hy]
  refine sr2lnkrtTuJofP_rule (ti := 15) (ts := sr2lnkrtTuAsTPTdM BB) (tn := 15) (td := td) (INVA := INVA)
    (npv := npv) (nInv := nInv) (sl := fun _ ρ => ρ % SL) (inv0 := inv0) (dpv := dpv)
    (inv := .v (3 + sInv)) (slot := sr2lnkrtTuAsTPJofISl K sSL (7 + K + pl)) (nPvE := .v (3 + snPv))
    ?_ ?_ ?_ hd hSW hPS hI hIB hIH hIA hdl hyW
  · intro ν hh hk τ hτ ρ hρ f hf xs hxs
    exact hhd ν f τ ρ xs sInv hsInv INVA hvInv (by rw [← hvInv]; exact hvW sInv hsInv) hxs
  · intro ν hh hk τ hτ ρ hρ f hf xs hxs
    have hl : (xs ++ pf τ).length = 7 + K + pl := by simp [hxs.1, hpl]
    have vρ : (6 + K) < (xs ++ pf τ).length ∧ (xs ++ pf τ).getD (6 + K) 0 = ρ := by
      refine ⟨by omega, ?_⟩
      rw [sr2lnkrexm_getD_left _ (by rw [hxs.1]; omega)]; exact hxs.2.2.2.2.2.2
    have gρ := vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) vρ.1 vρ.2 (hWn ρ (by have := hρB τ hτ ρ hρ; omega))
    have gSL : Sr2lnkrexG W S PB D ν (.v (3 + sSL)) ((xs ++ pf τ) ++ [ρ]) SL 15 := by
      refine vat (k := 3 + sSL) (y := SL) (by simp only [List.length_append, List.length_singleton, hl]; omega) ?_ (by rw [← hvSL]; exact hvW sSL hsSL)
      rw [sr2lnkrexm_getD_left _ (by simp [hl]; omega), sr2lnkrexm_getD_left _ (by rw [hxs.1]; omega),
        hxs.2.2.2.1 sSL hsSL, hvSL]
    have := lmd (ℓ := 7 + K + pl) hl gρ gSL hSL (hWn _ (by have := hρB τ hτ ρ hρ; omega))
    refine this.mono ?_
    have := sr2lnkrexm_ldT_mono (hρB τ hτ ρ hρ) hSB
    unfold sr2lnkrtTuAsTPTdM; omega
  · intro ν hh hk τ hτ ρ hρ f hf xs hxs
    exact hhd ν f τ ρ xs snPv hsnPv npv hvnPv (by rw [← hvnPv]; exact hvW snPv hsnPv) hxs


/-- The JOF body expression at the layout. -/
def sr2lnkrtTuAsTPChBJofE (dp : Sr2lnkrexE) : Sr2lnkrexE :=
  sr2lnkrtTuDpJofE (.v (3 + sr2lnkrtTuSlInv))
    (sr2lnkrtTuAsTPJofISl sr2lnkrtTuLayK sr2lnkrtTuSlSL (7 + sr2lnkrtTuLayK + 4))
    (.v (3 + sr2lnkrtTuSlnPv)) dp

set_option maxHeartbeats 4000000 in
/-- **The JOF stage at the layout.** -/
theorem sr2lnkrtTuAsTPChBJof_meets {lim : Limits} {P : Program} {p d fp q iDiv iPow iLog D : ℕ}
    {Λ : Sr2lnkrexrL} {PB B0 E : ℕ} {μ0 : ℕ → ℤ} {h : Sr2lnkrtTuHv} {ks dg : ℕ → ℕ} {Dm : ℕ}
    (C : Sr2lnkrtTuCtx Λ lim.word lim.space PB D B0 E μ0 h ks dg Dm)
    {H A n offA m dv nb M td BB SL nInv : ℕ} {μ : ℕ → ℤ} {dp : Sr2lnkrexE}
    (dpv : ℕ → ℕ → ℕ) (inv0 : ℕ → ℕ) (off : ℕ → ℕ)
    (hH : B0 ≤ H ∧ H + sr2lnkrtTuLayK ≤ E)
    (hAr : B0 ≤ A ∧ A + n ≤ E) (hHA : H + sr2lnkrtTuLayK ≤ A ∨ A + n ≤ H)
    (hp : P[p]? = some (sr2lake3sStBody fp (sr2lnkrtTuHvL h offA m dv).length))
    (hfp : P[fp]? = some (sr2lake3FillBody q))
    (hq : P[q]? = some (sr2lnkrexBody 3 1 iDiv iPow iLog (sr2lnkrtTuBqE sr2lnkrtTuLayK
      (sr2lnkrtTuPfE (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCl) (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCk1)
        (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCb) (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCl)
        (sr2lnkrtTuAsTPChBJofE dp)))))
    (hdiv : P[iDiv]? = some srDivNatBody) (hpow : P[iPow]? = some paPow2Body)
    (hlog : P[iLog]? = some srLog2Body)
    (hmono : Monotone off) (h0 : off 0 = 0)
    (hn : n = dv * off m) (hnb : n ≤ nb) (hdv : 1 ≤ dv) (hdvn : dv ≤ nb) (hm : off m ≤ nb)
    (hD : 3 + sr2lnkrexDep (sr2lnkrtTuBqE sr2lnkrtTuLayK
      (sr2lnkrtTuPfE (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCl) (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCk1)
        (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCb) (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCl)
        (sr2lnkrtTuAsTPChBJofE dp))) ≤ D)
    (hsp : PB + D ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word) (hd : d + 2 < lim.depth)
    (hvW : ∀ s < sr2lnkrtTuLayK, ((sr2lnkrtTuHvf h offA m dv s : ℕ) : ℤ) ≤ lim.word)
    (hOffμ : ∀ c ≤ m, μ (offA + c) = (off c : ℤ))
    (hOffr : B0 ≤ offA ∧ offA + m < E)
    (hOffH : offA + m < H ∨ H + sr2lnkrtTuLayK ≤ offA) (hOffA : offA + m < A ∨ A + n ≤ offA)
    (hW : ((lim.space + 16 * (2 * nb + m + 8) : ℕ) : ℤ) ≤ lim.word)
    {xv κv bv lv : ℕ → ℕ} (hMW : (M : ℤ) ≤ lim.word)
    (c1 : Sr2lnkrtTuInCol lim.word lim.space PB D A n H sr2lnkrtTuLayK m μ h.Cl xv M)
    (c2 : Sr2lnkrtTuInCol lim.word lim.space PB D A n H sr2lnkrtTuLayK m μ h.Ck1 κv M)
    (c3 : Sr2lnkrtTuInCol lim.word lim.space PB D A n H sr2lnkrtTuLayK m μ h.Cb bv M)
    (c4 : Sr2lnkrtTuInCol lim.word lim.space PB D A n H sr2lnkrtTuLayK m μ h.Cl lv M)
    (hd' : Sr2lnkrtTuPfQ PB D A n H sr2lnkrtTuLayK (sr2lnkrtTuHvf h offA m dv) μ m dv off
      (fun τ => [xv τ, κv τ, bv τ, lv τ])
      fun ν τ ρ _ env => Sr2lnkrexG lim.word lim.space PB D ν dp env (dpv τ ρ) td)
    (hSL : 1 ≤ SL) (hvSL : sr2lnkrtTuHvf h offA m dv sr2lnkrtTuSlSL = SL)
    (hPS : PB ≤ lim.space)
    (hI : ∀ x < nInv, μ (h.INV + x) = (inv0 x : ℤ)) (hIB : h.INV + nInv ≤ PB)
    (hIH : h.INV + nInv ≤ H ∨ H + sr2lnkrtTuLayK ≤ h.INV) (hIA : h.INV + nInv ≤ A ∨ A + n ≤ h.INV)
    (hdl : ∀ τ < m, ∀ ρ < off (τ + 1) - off τ, dpv τ ρ < h.nPv → ρ % SL * h.nPv + dpv τ ρ < nInv)
    (hyW : ∀ x < nInv, (inv0 x : ℤ) ≤ lim.word)
    (hρB : ∀ τ < m, ∀ ρ < off (τ + 1) - off τ, ρ ≤ BB) (hSB : SL ≤ BB)
    (hW16 : 16 * (BB + BB + 2) ≤ M) :
    Meets lim P p d (sr2lake3sStArgs A n H PB (sr2lnkrtTuHvL h offA m dv)) μ
      (sr2lnkrtTuKT sr2lnkrtTuLayK n (sr2lnkrtTuBqT sr2lnkrtTuLayK nb m
        (130 + (130 + (130 + (130 + (td + 15 + 12 + max (15 + ((sr2lnkrtTuAsTPTdM BB + 15 + 20) + td + 20) + 20 + 15) 10) + 15)
          + 15) + 15) + 15)))
      (sr2lnkrtTuKPost PB D A n H (sr2lnkrtTuHvL h offA m dv) (sr2lnkrtTuBqSVal off m dv
        (sr2lnkrtTuJofSV inv0 h.nPv (fun _ ρ => ρ % SL) dpv)) μ) := by
  have hb := sr2lnkrtTuAsTPJofI_rule (pl := 4) (m := m) (dv := dv) (hvf := sr2lnkrtTuHvf h offA m dv)
    (pf := fun τ => [xv τ, κv τ, bv τ, lv τ]) (off := off) (dp := dp) (INVA := h.INV) (npv := h.nPv)
    (sInv := sr2lnkrtTuSlInv) (snPv := sr2lnkrtTuSlnPv) (sSL := sr2lnkrtTuSlSL)
    (fun _ => rfl) (by decide) (by decide) (by decide) rfl rfl hvSL hSL hd' hsw hPS hI hIB hIH hIA hdl hyW
    hvW hMW hρB hSB hW16
  exact sr2lnkrtTuInPf_meets C off hH hAr hHA (s1 := sr2lnkrtTuSlCl) (s2 := sr2lnkrtTuSlCk1)
    (s3 := sr2lnkrtTuSlCb) (s4 := sr2lnkrtTuSlCl) (by decide) (by decide) (by decide) (by decide)
    rfl rfl rfl rfl hp hfp hq hdiv hpow hlog hmono h0 hn hnb hdv hdvn hm hD hsp hsw hd hvW hOffμ hOffr hOffH hOffA hW
    hMW c1 c2 c3 c4 hb








end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Nested kind RAM, wTups package: `ex`-header generalisation, core (`ModSr2LayNestedKindRamTuAsGX1`)

Prefix `sr2lnkrtTuAsGX`. Agent GX, 2026-12-24.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The header `h` with the extra slots replaced by `ex` (definitionally equal to `sr2lnkrtTuAsGL3Hx h ex`). -/
def sr2lnkrtTuAsGXHx (h : Sr2lnkrtTuHv) (ex : ℕ → ℕ) : Sr2lnkrtTuHv := { h with ex := ex }

theorem sr2lnkrtTuAsGX_ctx_ex {Λ : Sr2lnkrexrL} {W : ℤ} {S PB D B0 E : ℕ} {μ0 : ℕ → ℤ} {h : Sr2lnkrtTuHv} {ks dg : ℕ → ℕ}
    {Dm : ℕ} (C : Sr2lnkrtTuCtx Λ W S PB D B0 E μ0 h ks dg Dm) (ex : ℕ → ℕ) :
    Sr2lnkrtTuCtx Λ W S PB D B0 E μ0 (sr2lnkrtTuAsGXHx h ex) ks dg Dm :=
  ⟨C.R, C.F, C.hnB, C.extR, C.extF, C.lP, C.lt, C.lK, C.BE, C.EPB⟩

theorem sr2lnkrtTuAsGX_b7i_ex {W : ℤ} {S : ℕ} {Λ : Sr2lnkrexrL} {FV FT : Sr2lnkrexrF} {Tab Meta : List ℕ}
    {h : Sr2lnkrtTuHv} {ks off : ℕ → ℕ} {m dv J Dm Wm Rm M wm wmV : ℕ} {mkx xv κv bv lv : ℕ → ℕ}
    {wd : ℕ → ℕ → ℕ → ℕ → ℕ} {c2 : ℕ → ℕ}
    (R : Sr2lnkrtTuChB7I W S Λ FV FT Tab Meta h ks off m dv J Dm Wm Rm M wm wmV mkx xv κv bv lv wd c2) (ex : ℕ → ℕ) :
    Sr2lnkrtTuChB7I W S Λ FV FT Tab Meta (sr2lnkrtTuAsGXHx h ex) ks off m dv J Dm Wm Rm M wm wmV mkx xv κv bv lv wd c2 :=
  ⟨R.HT, R.MW, R.SM, R.hJ, R.hFT, R.hFV, R.hnW, R.hPV1, R.hc2, R.hxT, R.hmkT, R.hlT, R.hbb, R.hκF, R.hdv, R.hwl, R.hwlV,
    R.hWD, R.hdD, R.hWV, R.wdW, R.big⟩

/-- The slot values below `LayK0 = 35` do not depend on `ex`. -/
theorem sr2lnkrtTuAsGX_hvf_lt (h : Sr2lnkrtTuHv) (ex : ℕ → ℕ) (off m dv s : ℕ) (hs : s < 35) :
    sr2lnkrtTuHvf (sr2lnkrtTuAsGXHx h ex) off m dv s = sr2lnkrtTuHvf h off m dv s := by
  interval_cases s <;> rfl

/-- The slot `35 + i` of `{h with ex}` is `ex i` (`i < 64`). -/
theorem sr2lnkrtTuAsGX_hvf_ex (h : Sr2lnkrtTuHv) (ex : ℕ → ℕ) (off m dv i : ℕ) (hi : i < 64) :
    sr2lnkrtTuHvf (sr2lnkrtTuAsGXHx h ex) off m dv (i + 35) = ex i := by
  simp [sr2lnkrtTuHvf, sr2lnkrtTuAsGXHx, hi]

/-- All header words of `{h with ex}` are `≤ W` if those of `h` below 35 and the `ex` slots are. -/
theorem sr2lnkrtTuAsGX_hvW {W : ℤ} {h : Sr2lnkrtTuHv} {off m dv : ℕ} {ex : ℕ → ℕ}
    (hv : ∀ s < 35, ((sr2lnkrtTuHvf h off m dv s : ℕ) : ℤ) ≤ W) (hex : ∀ i < 64, ((ex i : ℕ) : ℤ) ≤ W) :
    ∀ s < sr2lnkrtTuLayK, ((sr2lnkrtTuHvf (sr2lnkrtTuAsGXHx h ex) off m dv s : ℕ) : ℤ) ≤ W := by
  intro s hs
  by_cases h35 : s < 35
  · rw [sr2lnkrtTuAsGX_hvf_lt h ex off m dv s h35]; exact hv s h35
  · obtain ⟨i, rfl⟩ : ∃ i, s = i + 35 := ⟨s - 35, by omega⟩
    have hi : i < 64 := by simp only [sr2lnkrtTuLayK] at hs; omega
    rw [sr2lnkrtTuAsGX_hvf_ex h ex off m dv i hi]; exact hex i hi


/-- `ChAPost` ignores `ex`. -/
theorem sr2lnkrtTuAsGX_post_ex {PB D B0 E : ℕ} {μ0 μ : ℕ → ℤ} {h : Sr2lnkrtTuHv} {z : Sr2lnkrtTuSz}
    {off noff pj : ℕ → ℕ} {qf xv κv bv lv dw k1 : ℕ → ℕ} {mkT mkX : ℕ → ℕ → ℕ}
    {wd nd : ℕ → ℕ → ℕ → ℕ → ℕ} {cr cn cj : ℕ → ℕ}
    (Po : Sr2lnkrtTuChAPost PB D B0 E μ0 μ h z off noff pj qf xv κv bv lv dw k1 mkT mkX wd nd cr cn cj) (ex : ℕ → ℕ) :
    Sr2lnkrtTuChAPost PB D B0 E μ0 μ (sr2lnkrtTuAsGXHx h ex) z off noff pj qf xv κv bv lv dw k1 mkT mkX wd nd cr cn cj :=
  ⟨Po.ext, Po.lay, Po.offMono, Po.off0, Po.offEnd, Po.noffMono, Po.noff0, Po.noffEnd, Po.pjMono, Po.pj0, Po.pjEnd,
    Po.hOW, Po.hCR, Po.hCN, Po.hCJ, Po.offStep, Po.noffStep, Po.pjStep, Po.hON, Po.hOJ, Po.hREP, Po.hCx, Po.hCk,
    Po.hCb, Po.hCl, Po.hCd, Po.hCk1, Po.hMKT, Po.hMKX, Po.hWB, Po.hNB⟩

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section



namespace APSPResearch.Modular.SharedRows

open Light Sr2lnkrexG

set_option linter.unusedTactic false

theorem sr2lnkrtTuAsGX_b12i_ex {W : ℤ} {S : ℕ} {Λ : Sr2lnkrexrL} {FA FT : Sr2lnkrexrF} {Tab Meta FTl OTl : List ℕ}
    {h : Sr2lnkrtTuHv} {ks noff pj cn cj : ℕ → ℕ} {m : ℕ} {J Dm Wm Rm M wm wmV wf : ℕ}
    {xv κv bv : ℕ → ℕ} {nd : ℕ → ℕ → ℕ → ℕ → ℕ}
    (R : Sr2lnkrtTuChB12I W S Λ FA FT Tab Meta FTl OTl h ks noff pj cn cj m J Dm Wm Rm M wm wmV wf xv κv bv nd) (ex : ℕ → ℕ) :
    Sr2lnkrtTuChB12I W S Λ FA FT Tab Meta FTl OTl (sr2lnkrtTuAsGXHx h ex) ks noff pj cn cj m J Dm Wm Rm M wm wmV wf xv κv bv nd :=
  ⟨R.HT, R.MW, R.SM, R.hJ, R.hFT, R.hFA, R.hnW, R.hSL1, R.hAO1, R.hcj, R.hxT, R.hκF, R.hbb, R.hwl, R.hwlV,
    R.hWD, R.hdD, R.hWV, R.hFTl, R.hOTl, R.hwf, R.ndW, R.big⟩

variable (ex : ℕ → ℕ)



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
# EN1: log-time row / pool receivers for the wTups layout (`ModSr2LayNestedKindRamTuAsEN1a`)

Prefix `sr2lnkrtTuAsEN`. Agent EN1. `sr2lnkrtTuAsEN_R` / `_A` = `sr2lnkrtTuAsB_R` / `_A` with `sr2lnkreDn19XR/XA` (long-division digits,
`rEncL`) and times `sr2lnkreDn19XRT/XAT` (log in `Wm`), plus ONE new hypothesis right after `hWV`:
`hW16 : 16 * (Wm + 2^wmV + 2) <= W` (row), `16 * ((Wm + Dm) + 2^wmV + 2) <= W` (pool).
-/

namespace APSPResearch.Modular.SharedRows

open Sr2lnkrexE

namespace Sr2lnkrexG

variable {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ} {env : List ℕ}

set_option maxHeartbeats 4000000 in
/-- **The receiver row** `Enc_{FV}(DecF, DecO fields) + PV · vov`. -/
theorem sr2lnkrtTuAsEN_R {Tab Meta : List ℕ} {J Dm Wm Rm M : ℕ}
    (HT : Sr2lnkrtEdXTB Tab Meta J Dm Wm Rm M) (hMW : (M : ℤ) ≤ W) (hSM : S ≤ M)
    {FV FT : Sr2lnkrexrF} {Λ : Sr2lnkrexrL} {P t Kc : ℕ} {ks : ℕ → ℕ}
    (H : Sr2lnkrexrH Λ W S PB D ν env P t Kc ks)
    {FR DW nT nF nB : ℕ} {wd : ℕ → ℕ → ℕ} {dg : ℕ → ℕ}
    (B : Sr2lnkrtEdXBk S PB D ν FR DW nT nF nB wd dg Wm Dm) (hnB : nB = t * Λ.G * Kc)
    (hJ : 6 * Λ.G ≤ J)
    {ℓ lFR lDW lnT lnF lnB lx lκ lPV lvo : ℕ} (hℓ : env.length = ℓ) {x κ PV vo X wm wmV : ℕ}
    (vFR : lFR < ℓ ∧ env.getD lFR 0 = FR) (vDW : lDW < ℓ ∧ env.getD lDW 0 = DW)
    (vnT : lnT < ℓ ∧ env.getD lnT 0 = nT) (vnF : lnF < ℓ ∧ env.getD lnF 0 = nF)
    (vnB : lnB < ℓ ∧ env.getD lnB 0 = nB) (vx : lx < ℓ ∧ env.getD lx 0 = x)
    (vκ : lκ < ℓ ∧ env.getD lκ 0 = κ) (vPV : lPV < ℓ ∧ env.getD lPV 0 = PV)
    (vvo : lvo < ℓ ∧ env.getD lvo 0 = vo)
    (hx : x < nT) (hκ : κ < nF) (hFT : FT.nk = 2) (hFV : FV.nk = 2) (hxX : x ≤ X)
    (hwl : ∀ y ∈ FT.wl, y ≤ wm)
    (hWD : ((16 * (sr2lnkrexrB (t * Λ.G * Kc * FT.nk) Kc Λ.G FT.nk FT.wl.length wm +
      t * Λ.G * Kc * FT.nk + t * Λ.G * Kc + t * Λ.G + t + (FT.bs Λ t Kc ks).prod + X + 4) : ℕ) : ℤ)
        ≤ W)
    (hdD : ∀ j, incSplitDigit (FT.bs Λ t Kc ks) x j ≤ Dm)
    (hwlV : ∀ y ∈ FV.wl, y ≤ wmV)
    (hWV : ((sr2lnkrexrB (t * Λ.G * Kc * FV.nk) Kc Λ.G FV.nk FV.wl.length wmV +
      t * Λ.G * Kc * FV.nk + t * Λ.G * Kc + t * Λ.G + t + (FV.bs Λ t Kc ks).prod + Wm : ℕ) : ℤ) ≤ W)
    (hW16 : ((16 * (Wm + 2 ^ wmV + 2) : ℕ) : ℤ) ≤ W)
    (hPM : (FV.bs Λ t Kc ks).prod + PV * vo + PV + vo ≤ M)
    (hV1 : FR + (nT + nF + nB + x + κ + 2 * nB + Kc + Λ.G) ≤ M) (hV2 : DW + (nT + nF + nB + x + κ + 2 * nB + Kc + Λ.G) ≤ M) :
    Sr2lnkrexG W S PB D ν (sr2lnkreDn19XR Tab Meta FV FT Λ ℓ lFR lDW lnT lnF lnB lx lκ lPV lvo) env
      (sr2itEncS (FV.bs Λ t Kc ks) (fun i => sr2lnkrtEdXRV Tab Meta (FT.bs Λ t Kc ks) Λ.G Kc nT nF nB
          x κ wd dg i % (FV.bs Λ t Kc ks).getD i 1) + PV * vo)
      (sr2lnkreDn19XRT (t * Λ.G * Kc * FV.nk) FV.wl.length wmV Wm
        (sr2lnkrtEdXRFT (nB * 2) (sr2lnkrtEdXTET Tab.length Meta.length Dm Rm)
          (sr2lnkrexeTDL X (FT.bs Λ t Kc ks).prod (t * Λ.G * Kc * FT.nk) FT.wl.length wm))) := by
  have hWn : ∀ a : ℕ, a ≤ M → (a : ℤ) ≤ W := fun a ha => le_trans (by exact_mod_cast ha) hMW
  have hE := rEncL (F := FV) H hℓ (ve := sr2lnkrtEdXRF Tab Meta FT Λ ℓ lFR lDW lnT lnF lnB lx lκ)
    (val := sr2lnkrtEdXRV Tab Meta (FT.bs Λ t Kc ks) Λ.G Kc nT nF nB x κ wd dg) (V := Wm)
    (fun i hi => sr2lnkrtTuAsB_fR HT hMW hSM (H.app [i]) B hnB hJ (by simp [hℓ])
      ⟨vFR.1, (sr2lnkrtEdX_gl [i] (by omega) vFR.2).2⟩ ⟨vDW.1, (sr2lnkrtEdX_gl [i] (by omega) vDW.2).2⟩
      ⟨vnT.1, (sr2lnkrtEdX_gl [i] (by omega) vnT.2).2⟩ ⟨vnF.1, (sr2lnkrtEdX_gl [i] (by omega) vnF.2).2⟩
      ⟨vnB.1, (sr2lnkrtEdX_gl [i] (by omega) vnB.2).2⟩ ⟨vx.1, (sr2lnkrtEdX_gl [i] (by omega) vx.2).2⟩
      ⟨vκ.1, (sr2lnkrtEdX_gl [i] (by omega) vκ.2).2⟩ (sr2lnkrexr_getD_last _ _ _ hℓ.symm)
      (by rw [hnB]; rw [hFV] at hi; exact hi) hx hκ hFT hxX hwl hWD hdD hV1 hV2)
    (fun i _ => by
      unfold sr2lnkrtEdXRV sr2lnkrtEdXdF sr2lnkrtEdXdO
      split_ifs <;> exact sr2lnkrtEdX_tev_le HT _ _ _) hwlV hWV hW16
  have hlt : sr2itEncS (FV.bs Λ t Kc ks) (fun i => sr2lnkrtEdXRV Tab Meta (FT.bs Λ t Kc ks) Λ.G
      Kc nT nF nB x κ wd dg i % (FV.bs Λ t Kc ks).getD i 1) < (FV.bs Λ t Kc ks).prod :=
    sr2itEncS_lt _ _ fun j _ => Nat.mod_lt _ (by
      exact lt_of_lt_of_le Nat.zero_lt_one (sr2lnkrexr_bs_pos (F := FV) (Λ := Λ) t Kc ks j))
  have gP := sr2lnkrtEdX_vM (S := S) (PB := PB) (D := D) (ν := ν) hMW ⟨by omega, vPV.2⟩ (by omega)
  have gv := sr2lnkrtEdX_vM (S := S) (PB := PB) (D := D) (ν := ν) hMW ⟨by omega, vvo.2⟩ (by omega)
  have gm := Sr2lnkrexG.mul gP gv (hWn (PV * vo) (by omega))
  refine (Sr2lnkrexG.add hE gm (hWn _ (by omega))).mono ?_
  unfold sr2lnkreDn19XRT
  omega

set_option maxHeartbeats 8000000 in
/-- **The receiver pool** `Enc_{FA}(fields) + PA · aov`. -/
theorem sr2lnkrtTuAsEN_A {Tab Meta : List ℕ} {J Dm Wm Rm M : ℕ}
    (HT : Sr2lnkrtEdXTB Tab Meta J Dm Wm Rm M) (hMW : (M : ℤ) ≤ W) (hSM : S ≤ M)
    {FA FT : Sr2lnkrexrF} {Λ : Sr2lnkrexrL} {P t Kc : ℕ} {ks : ℕ → ℕ}
    (H : Sr2lnkrexrH Λ W S PB D ν env P t Kc ks) {FTl OTl : List ℕ} {wf : ℕ}
    (hFTl : ∀ y ∈ FTl, y ≤ wf) (hOTl : ∀ y ∈ OTl, y ≤ wf)
    (hwf : 16 * (Wm + 2 ^ wf + 2) + 2 ^ wf + wf + 1 + FTl.length + OTl.length ≤ M)
    {FR DW nT nF nB : ℕ} {wd : ℕ → ℕ → ℕ} {dg : ℕ → ℕ}
    (B : Sr2lnkrtEdXBk S PB D ν FR DW nT nF nB wd dg Wm Dm) (hnB : nB = t * Λ.G * Kc)
    (hJ : 6 * Λ.G ≤ J)
    {ℓ lFR lDW lnT lnF lnB lx lκ lPA lao : ℕ} (hℓ : env.length = ℓ) {x κ PA ao X wm wmV : ℕ}
    (vFR : lFR < ℓ ∧ env.getD lFR 0 = FR) (vDW : lDW < ℓ ∧ env.getD lDW 0 = DW)
    (vnT : lnT < ℓ ∧ env.getD lnT 0 = nT) (vnF : lnF < ℓ ∧ env.getD lnF 0 = nF)
    (vnB : lnB < ℓ ∧ env.getD lnB 0 = nB) (vx : lx < ℓ ∧ env.getD lx 0 = x)
    (vκ : lκ < ℓ ∧ env.getD lκ 0 = κ) (vPA : lPA < ℓ ∧ env.getD lPA 0 = PA)
    (vao : lao < ℓ ∧ env.getD lao 0 = ao)
    (hx : x < nT) (hκ : κ < nF) (hFT : FT.nk = 2) (hFA : FA.nk = 5) (hxX : x ≤ X)
    (hwl : ∀ y ∈ FT.wl, y ≤ wm)
    (hWD : ((16 * (sr2lnkrexrB (t * Λ.G * Kc * FT.nk) Kc Λ.G FT.nk FT.wl.length wm +
      t * Λ.G * Kc * FT.nk + t * Λ.G * Kc + t * Λ.G + t + (FT.bs Λ t Kc ks).prod + X + 4) : ℕ) : ℤ)
        ≤ W)
    (hdD : ∀ j, incSplitDigit (FT.bs Λ t Kc ks) x j ≤ Dm)
    (hwlV : ∀ y ∈ FA.wl, y ≤ wmV)
    (hWV : ((sr2lnkrexrB (t * Λ.G * Kc * FA.nk) Kc Λ.G FA.nk FA.wl.length wmV +
      t * Λ.G * Kc * FA.nk + t * Λ.G * Kc + t * Λ.G + t + (FA.bs Λ t Kc ks).prod + (Wm + Dm) : ℕ) : ℤ) ≤ W)
    (hW16 : ((16 * ((Wm + Dm) + 2 ^ wmV + 2) : ℕ) : ℤ) ≤ W)
    (hPM : (FA.bs Λ t Kc ks).prod + PA * ao + PA + ao ≤ M)
    (hV1 : FR + (nT + nF + nB + x + κ + 5 * nB + Kc + Λ.G) ≤ M) (hV2 : DW + (nT + nF + nB + x + κ + 5 * nB + Kc + Λ.G) ≤ M) :
    Sr2lnkrexG W S PB D ν (sr2lnkreDn19XA Tab Meta FA FT Λ FTl OTl ℓ lFR lDW lnT lnF lnB lx lκ lPA lao) env
      (sr2itEncS (FA.bs Λ t Kc ks) (fun i => sr2lnkrtEdXAV Tab Meta (FT.bs Λ t Kc ks) FTl OTl Λ.G Kc nT nF
          nB x κ wd dg i % (FA.bs Λ t Kc ks).getD i 1) + PA * ao)
      (sr2lnkreDn19XAT (t * Λ.G * Kc * FA.nk) FA.wl.length wmV (Wm + Dm)
        (sr2lnkrtEdXAFT (nB * 5) (sr2lnkrtEdXTET Tab.length Meta.length Dm Rm)
          (sr2lnkrexeTDL X (FT.bs Λ t Kc ks).prod (t * Λ.G * Kc * FT.nk) FT.wl.length wm)
          (FTl.length + OTl.length) wf Wm)) := by
  have hWn : ∀ a : ℕ, a ≤ M → (a : ℤ) ≤ W := fun a ha => le_trans (by exact_mod_cast ha) hMW
  have hE := rEncL (F := FA) H hℓ (ve := sr2lnkrtEdXAF Tab Meta FT Λ FTl OTl ℓ lFR lDW lnT lnF lnB lx lκ)
    (val := sr2lnkrtEdXAV Tab Meta (FT.bs Λ t Kc ks) FTl OTl Λ.G Kc nT nF nB x κ wd dg) (V := Wm + Dm)
    (fun i hi => sr2lnkrtTuAsB_fA HT hMW hSM (H.app [i]) hFTl hOTl hwf B hnB hJ (by simp [hℓ])
      ⟨vFR.1, (sr2lnkrtEdX_gl [i] (by omega) vFR.2).2⟩ ⟨vDW.1, (sr2lnkrtEdX_gl [i] (by omega) vDW.2).2⟩
      ⟨vnT.1, (sr2lnkrtEdX_gl [i] (by omega) vnT.2).2⟩ ⟨vnF.1, (sr2lnkrtEdX_gl [i] (by omega) vnF.2).2⟩
      ⟨vnB.1, (sr2lnkrtEdX_gl [i] (by omega) vnB.2).2⟩ ⟨vx.1, (sr2lnkrtEdX_gl [i] (by omega) vx.2).2⟩
      ⟨vκ.1, (sr2lnkrtEdX_gl [i] (by omega) vκ.2).2⟩ (sr2lnkrexr_getD_last _ _ _ hℓ.symm)
      (by rw [hnB]; rw [hFA] at hi; exact hi) hx hκ hFT hxX hwl hWD hdD hV1 hV2)
    (fun i hi => by
      unfold sr2lnkrtEdXAV sr2lnkrtEdXdF sr2lnkrtEdXdO
      split_ifs
      · have := hdD (2 * (i / 5) + i % 5); omega
      · exact (Nat.div_le_self _ _).trans ((sr2lnkrtEdX_tev_le HT _ _ _).trans (by omega))
      · exact (Nat.div_le_self _ _).trans ((sr2lnkrtEdX_tev_le HT _ _ _).trans (by omega))
      · have := B.wdW (i / 5) (by rw [hnB]; rw [hFA] at hi; omega) 2 (by norm_num); omega)
    hwlV hWV hW16
  have hlt : sr2itEncS (FA.bs Λ t Kc ks) (fun i => sr2lnkrtEdXAV Tab Meta (FT.bs Λ t Kc ks) FTl OTl Λ.G
      Kc nT nF nB x κ wd dg i % (FA.bs Λ t Kc ks).getD i 1) < (FA.bs Λ t Kc ks).prod :=
    sr2itEncS_lt _ _ fun j _ => Nat.mod_lt _ (by
      exact lt_of_lt_of_le Nat.zero_lt_one (sr2lnkrexr_bs_pos (F := FA) (Λ := Λ) t Kc ks j))
  have gP := sr2lnkrtEdX_vM (S := S) (PB := PB) (D := D) (ν := ν) hMW ⟨by omega, vPA.2⟩ (by omega)
  have gv := sr2lnkrtEdX_vM (S := S) (PB := PB) (D := D) (ν := ν) hMW ⟨by omega, vao.2⟩ (by omega)
  have gm := Sr2lnkrexG.mul gP gv (hWn (PA * ao) (by omega))
  refine (Sr2lnkrexG.add hE gm (hWn _ (by omega))).mono ?_
  unfold sr2lnkreDn19XAT
  omega

end Sr2lnkrexG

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
# EN1: pool-decode rule with log-time pool encoding (`ModSr2LayNestedKindRamTuAsEN1c`)

Prefix `sr2lnkrtTuAsEN`. Agent EN1. `sr2lnkrtTuAsENDpIE` = `sr2lnkrtTuAsTPDpIE` with `sr2lnkreDn19XA`; `sr2lnkrtTuAsEN_dpIR_rule` = `sr2lnkrtTuAsTP_dpIR_rule`
(TP1f) with that expression and time `sr2lnkreDn19XAT` (log in `Wm + Dm`); ONE new hypothesis
`hWA16 : 16 * ((Wm + Dm) + 2^wmV + 2) <= W` right after `hWV`.
-/

namespace APSPResearch.Modular.SharedRows

open Sr2lnkrexG

def sr2lnkrtTuAsENDpIE (Tab Meta : List ℕ) (FA FT : Sr2lnkrexrF) (Λ : Sr2lnkrexrL) (FTl OTl : List ℕ)
    (K sFR snT snF snB sNB sNO snW sPA sSL sAO : ℕ) : Sr2lnkrexE :=
  .lett (sr2lnkrexmLdiv (11 + K) (.v (6 + K)) (.v (3 + sSL)))
    (.lett (sr2lnkrexmLdiv (12 + K) (.v (11 + K)) (.v (3 + sAO)))
      (.lett (sr2lnkrexmLmd (13 + K) (.v (11 + K)) (.v (3 + sAO)))
        (.lett (sr2lnkrtTuRwDwE (3 + sNB) (3 + sNO) (5 + K) (12 + K) (3 + snW))
          (sr2lnkreDn19XA Tab Meta FA FT Λ FTl OTl (15 + K) (3 + sFR) (14 + K) (3 + snT) (3 + snF)
            (3 + snB) (7 + K) (8 + K) (3 + sPA) (13 + K)))))

set_option maxHeartbeats 8000000 in
theorem sr2lnkrtTuAsEN_dpIR_rule {W : ℤ} {S PB D A n H K : ℕ} {hvf : ℕ → ℕ} {μ : ℕ → ℤ} {off noff : ℕ → ℕ}
    {mb dv : ℕ} {Tab Meta : List ℕ} {J Dm Wm Rm M BB : ℕ}
    (HT : Sr2lnkrtEdXTB Tab Meta J Dm Wm Rm M) (hMW : (M : ℤ) ≤ W) (hSM : S ≤ M)
    {FA FT : Sr2lnkrexrF} {Λ : Sr2lnkrexrL} {P t Kc : ℕ} {ks : ℕ → ℕ} {FR nT nF nB : ℕ}
    {dg : ℕ → ℕ} {sP st sK sFR snT snF snB : ℕ}
    {FTl OTl : List ℕ} {wf : ℕ} (hFTl : ∀ y ∈ FTl, y ≤ wf) (hOTl : ∀ y ∈ OTl, y ≤ wf)
    (hwf : 16 * (Wm + 2 ^ wf + 2) + 2 ^ wf + wf + 1 + FTl.length + OTl.length ≤ M)
    (Fm : Sr2lnkrtTuFrame Λ W S PB D A n H K hvf μ P t Kc ks FR nT nF nB Dm dg
      sP st sK sFR snT snF snB)
    {NB : ℕ} {wd : ℕ → ℕ → ℕ → ℕ → ℕ}
    (B : Sr2lnkrtTuFrameB S PB D A n H K μ NB nB mb noff Wm wd)
    {sNB sNO snW sPA sSL sAO NO PA SL AO : ℕ} (hsNB : sNB < K) (hsNO : sNO < K) (hsnW : snW < K)
    (hsPA : sPA < K) (hsSL : sSL < K) (hsAO : sAO < K)
    (hvNB : hvf sNB = NB) (hvNO : hvf sNO = NO) (hvnW : hvf snW = 3 * nB) (hvPA : hvf sPA = PA)
    (hvSL : hvf sSL = SL) (hvAO : hvf sAO = AO) (hSL : 1 ≤ SL) (hAO : 1 ≤ AO)
    (hOS : ∀ τ < mb, NO + τ < S) (hOK : ∀ τ < mb, Sr2lnkrtTuKeep PB D A n H K (NO + τ) 1)
    (hOμ : ∀ τ < mb, μ (NO + τ) = (noff τ : ℤ))
    (xv κv bv lv : ℕ → ℕ) {X wm wmV : ℕ}
    (hnB : nB = t * Λ.G * Kc) (hJ : 6 * Λ.G ≤ J) (hFT : FT.nk = 2) (hFA : FA.nk = 5)
    (hx : ∀ τ < mb, xv τ < nT) (hκ : ∀ τ < mb, κv τ < nF) (hxX : ∀ τ < mb, xv τ ≤ X)
    (hwl : ∀ y ∈ FT.wl, y ≤ wm)
    (hWD : ((16 * (sr2lnkrexrB (t * Λ.G * Kc * FT.nk) Kc Λ.G FT.nk FT.wl.length wm +
      t * Λ.G * Kc * FT.nk + t * Λ.G * Kc + t * Λ.G + t + (FT.bs Λ t Kc ks).prod + X + 4) : ℕ) : ℤ)
        ≤ W)
    (hdD : ∀ τ < mb, ∀ j, incSplitDigit (FT.bs Λ t Kc ks) (xv τ) j ≤ Dm)
    (hwlV : ∀ y ∈ FA.wl, y ≤ wmV)
    (hWV : ((sr2lnkrexrB (t * Λ.G * Kc * FA.nk) Kc Λ.G FA.nk FA.wl.length wmV +
      t * Λ.G * Kc * FA.nk + t * Λ.G * Kc + t * Λ.G + t + (FA.bs Λ t Kc ks).prod + (Wm + Dm) : ℕ) : ℤ)
        ≤ W)
    (hWA16 : ((16 * ((Wm + Dm) + 2 ^ wmV + 2) : ℕ) : ℤ) ≤ W)
    (hρB : ∀ τ < mb, ∀ ρ < off (τ + 1) - off τ, ρ ≤ BB) (hSB : SL ≤ BB) (hAB : AO ≤ BB)
    (hW16 : 16 * (BB + BB + 2) ≤ M)
    (hnm : ∀ τ < mb, ∀ ρ < off (τ + 1) - off τ, ρ / SL / AO < noff (τ + 1) - noff τ)
    (hPM : ∀ τ < mb, ∀ ρ < off (τ + 1) - off τ,
      (FA.bs Λ t Kc ks).prod + PA * (ρ / SL % AO) + PA + ρ / SL % AO ≤ M)
    (hV1 : ∀ τ < mb, ∀ ρ < off (τ + 1) - off τ,
      FR + (nT + nF + nB + xv τ + κv τ + 5 * nB + Kc + Λ.G) ≤ M)
    (hV2 : ∀ τ < mb, ∀ ρ < off (τ + 1) - off τ,
      (NB + (noff τ + ρ / SL / AO) * (3 * nB)) + (nT + nF + nB + xv τ + κv τ + 5 * nB + Kc + Λ.G) ≤ M)
    (hDW1 : ∀ τ < mb, ∀ ρ < off (τ + 1) - off τ,
      NB + (noff τ + ρ / SL / AO + 3 * nB + (noff τ + ρ / SL / AO) * (3 * nB) + 2) ≤ M)
    (hDW2 : ∀ τ < mb, ∀ ρ < off (τ + 1) - off τ,
      NO + (τ + noff τ + ρ / SL / AO + 3 * nB + (noff τ + ρ / SL / AO) * (3 * nB) + 2) ≤ M) :
    Sr2lnkrtTuPfQ PB D A n H K hvf μ mb dv off (fun τ => [xv τ, κv τ, bv τ, lv τ])
      fun ν τ ρ _ env =>
        Sr2lnkrexG W S PB D ν
          (sr2lnkrtTuAsENDpIE Tab Meta FA FT Λ FTl OTl K sFR snT snF snB sNB sNO snW sPA sSL sAO) env
          (sr2itEncS (FA.bs Λ t Kc ks) (fun i => sr2lnkrtEdXAV Tab Meta (FT.bs Λ t Kc ks) FTl OTl Λ.G Kc
            nT nF nB (xv τ) (κv τ) (wd τ (ρ / SL / AO)) dg i % (FA.bs Λ t Kc ks).getD i 1)
            + PA * (ρ / SL % AO))
          (sr2lnkrtTuAsTPTdQ BB + (sr2lnkrtTuAsTPTdQ BB + (sr2lnkrtTuAsTPTdM BB + (170 +
            sr2lnkreDn19XAT (t * Λ.G * Kc * FA.nk) FA.wl.length wmV (Wm + Dm)
              (sr2lnkrtEdXAFT (nB * 5) (sr2lnkrtEdXTET Tab.length Meta.length Dm Rm)
                (sr2lnkrexeTDL X (FT.bs Λ t Kc ks).prod (t * Λ.G * Kc * FT.nk) FT.wl.length wm)
                (FTl.length + OTl.length) wf Wm) + 15) + 15) + 15) + 15) := by
  intro ν hh hk τ hτ ρ hρ f hf xs hxs
  have A := Fm.at_env hnB hk hxs (x := xv τ) (κ := κv τ) (b := bv τ) (l := lv τ)
  set e0 : List ℕ := xs ++ [xv τ, κv τ, bv τ, lv τ] with he0
  have hl : e0.length = 11 + K := by simp [he0, hxs.1]; omega
  have hL := fun s (hs : s < K) => (sr2lnkrtTuLvl_hdr hxs hs).app [xv τ, κv τ, bv τ, lv τ]
  have vρ : (6 + K) < e0.length ∧ e0.getD (6 + K) 0 = ρ := by
    refine ⟨by omega, ?_⟩
    rw [he0, sr2lnkrexm_getD_left _ (by rw [hxs.1]; omega)]; exact hxs.2.2.2.2.2.2
  have vτ : (5 + K) < e0.length ∧ e0.getD (5 + K) 0 = τ := by
    refine ⟨by omega, ?_⟩
    rw [he0, sr2lnkrexm_getD_left _ (by rw [hxs.1]; omega)]; exact hxs.2.2.2.2.2.1
  have vSL := hL sSL hsSL; rw [hvSL] at vSL
  have vAO := hL sAO hsAO; rw [hvAO] at vAO
  obtain ⟨g1, g2, g3⟩ := sr2lnkrtTuAsTPDpI_pre (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (B := BB)
    (M := M) hl vρ vSL vAO hSL hAO (hρB τ hτ ρ hρ) hSB hAB hMW hW16
  have hl1 : (e0 ++ [ρ / SL]).length = 12 + K := by simp [hl]; omega
  have hl2 : (e0 ++ [ρ / SL] ++ [ρ / SL / AO]).length = 13 + K := by simp [hl]; omega
  have hl3 : (e0 ++ [ρ / SL] ++ [ρ / SL / AO] ++ [ρ / SL % AO]).length = 14 + K := by simp [hl]; omega
  have lift3 : ∀ {l v : ℕ}, Sr2lnkrtTuLvl e0 l v →
      Sr2lnkrtTuLvl (e0 ++ [ρ / SL] ++ [ρ / SL / AO] ++ [ρ / SL % AO]) l v := fun h =>
    ((h.app [ρ / SL]).app [ρ / SL / AO]).app [ρ / SL % AO]
  have vnm : (12 + K) < (e0 ++ [ρ / SL] ++ [ρ / SL / AO] ++ [ρ / SL % AO]).length ∧
      (e0 ++ [ρ / SL] ++ [ρ / SL / AO] ++ [ρ / SL % AO]).getD (12 + K) 0 = ρ / SL / AO := by
    refine ⟨by omega, ?_⟩
    rw [sr2lnkrexm_getD_left _ (by omega : 12 + K < (e0 ++ [ρ / SL] ++ [ρ / SL / AO]).length)]
    have := sr2lnkrexm_getD_app (e0 ++ [ρ / SL]) [ρ / SL / AO] 0
    rw [hl1] at this; simpa using this
  have hh3 := fun s (hs : s < K) => lift3 (hL s hs)
  have v1 := hh3 sNB hsNB; have v2 := hh3 sNO hsNO; have v3 := hh3 snW hsnW
  rw [hvNB] at v1; rw [hvNO] at v2; rw [hvnW] at v3
  have vt3 := lift3 (show Sr2lnkrtTuLvl e0 (5 + K) τ from vτ)
  have hKp := hOK τ hτ
  have hy : ν (NO + τ) = (noff τ : ℤ) := by
    rw [hKp.eq hk (by omega) (by omega), hOμ τ hτ]
  have hdw := sr2lnkrtTuAsB_dw (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (M := M) (oτ := noff τ) (O := NO) (τ := τ) (ρ := ρ / SL / AO) (nW := 3 * nB) (WB := NB) v1 v2 vt3 vnm v3 (hOS τ hτ)
    (by have h3 := hKp.1; omega) hy hMW (hDW1 τ hτ ρ hρ) (hDW2 τ hτ ρ hρ)
  have hBk := B.bk hk A.F hτ (hnm τ hτ ρ hρ)
  have hl4 : (e0 ++ [ρ / SL] ++ [ρ / SL / AO] ++ [ρ / SL % AO] ++
      [NB + (noff τ + ρ / SL / AO) * (3 * nB)]).length = 15 + K := by simp [hl]; omega
  have lift4 : ∀ {l v : ℕ}, Sr2lnkrtTuLvl e0 l v → (l < 15 + K ∧
      (e0 ++ [ρ / SL] ++ [ρ / SL / AO] ++ [ρ / SL % AO] ++
        [NB + (noff τ + ρ / SL / AO) * (3 * nB)]).getD l 0 = v) := fun h => by
    have := (lift3 h).app [NB + (noff τ + ρ / SL / AO) * (3 * nB)]
    exact ⟨by have := this.1; omega, this.2⟩
  have vPA := (lift3 (hL sPA hsPA)).app [NB + (noff τ + ρ / SL / AO) * (3 * nB)]
  rw [hvPA] at vPA
  have vDW : (14 + K) < 15 + K ∧ (e0 ++ [ρ / SL] ++ [ρ / SL / AO] ++ [ρ / SL % AO] ++
      [NB + (noff τ + ρ / SL / AO) * (3 * nB)]).getD (14 + K) 0 =
      NB + (noff τ + ρ / SL / AO) * (3 * nB) := by
    refine ⟨by omega, ?_⟩
    have := sr2lnkrexm_getD_app (e0 ++ [ρ / SL] ++ [ρ / SL / AO] ++ [ρ / SL % AO])
      [NB + (noff τ + ρ / SL / AO) * (3 * nB)] 0
    rw [hl3] at this; simpa using this
  have vao : (13 + K) < 15 + K ∧ (e0 ++ [ρ / SL] ++ [ρ / SL / AO] ++ [ρ / SL % AO] ++
      [NB + (noff τ + ρ / SL / AO) * (3 * nB)]).getD (13 + K) 0 = ρ / SL % AO := by
    refine ⟨by omega, ?_⟩
    rw [sr2lnkrexm_getD_left _ (by omega : 13 + K < (e0 ++ [ρ / SL] ++ [ρ / SL / AO] ++
      [ρ / SL % AO]).length)]
    have := sr2lnkrexm_getD_app (e0 ++ [ρ / SL] ++ [ρ / SL / AO]) [ρ / SL % AO] 0
    rw [hl2] at this; simpa using this
  have hrow := sr2lnkrtTuAsEN_A HT hMW hSM ((((A.H.app [ρ / SL]).app [ρ / SL / AO]).app [ρ / SL % AO]).app
      [NB + (noff τ + ρ / SL / AO) * (3 * nB)]) hFTl hOTl hwf hBk hnB hJ hl4
    (lift4 A.vFR) vDW (lift4 A.vnT) (lift4 A.vnF) (lift4 A.vnB) (lift4 A.vx) (lift4 A.vκ)
    ⟨by have := vPA.1; rw [hl4] at this; exact this, vPA.2⟩ vao (hx τ hτ) (hκ τ hτ) hFT hFA
    (hxX τ hτ) hwl hWD (hdD τ hτ) hwlV hWV hWA16 (hPM τ hτ ρ hρ) (hV1 τ hτ ρ hρ) (hV2 τ hτ ρ hρ)
  exact Sr2lnkrexG.lett g1 (Sr2lnkrexG.lett g2 (Sr2lnkrexG.lett g3 (Sr2lnkrexG.lett hdw hrow))) |>.mono (by omega)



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
# EN1: pool-decode stages with log-time pool encoding (`ModSr2LayNestedKindRamTuAsEN1e`)

Prefix `sr2lnkrtTuAsEN`. Agent EN1. Copies of `sr2lnkrtTuAsTPB12Td/B12_pfq/B13Jof_meets` (TP1h) with the pool expression `sr2lnkreDn19XA`
(via `sr2lnkrtTuAsENDpIE`) and time `sr2lnkreDn19XAT`; ONE new hypothesis `hWA : 16 * ((Wm + Dm) + 2 ^ wmV + 2) <= M` right after `hW16`.
-/

namespace APSPResearch.Modular.SharedRows

open Light Sr2lnkrexG

/-- The time of the pool-decode rule. -/
def sr2lnkrtTuAsENB12Td (Λ : Sr2lnkrexrL) (FA FT : Sr2lnkrexrF) (Tab Meta FTl OTl : List ℕ) (h : Sr2lnkrtTuHv)
    (ks : ℕ → ℕ) (Dm Rm Wm wm wmV wf BB : ℕ) : ℕ :=
  sr2lnkrtTuAsTPTdQ BB + (sr2lnkrtTuAsTPTdQ BB + (sr2lnkrtTuAsTPTdM BB + (170 +
    sr2lnkreDn19XAT (h.t * Λ.G * h.Kc * FA.nk) FA.wl.length wmV (Wm + Dm)
      (sr2lnkrtEdXAFT (h.nB * 5) (sr2lnkrtEdXTET Tab.length Meta.length Dm Rm)
        (sr2lnkrexeTDL h.nTg (FT.bs Λ h.t h.Kc ks).prod (h.t * Λ.G * h.Kc * FT.nk) FT.wl.length wm)
        (FTl.length + OTl.length) wf Wm) + 15) + 15) + 15) + 15


set_option maxHeartbeats 8000000 in
theorem sr2lnkrtTuAsENB12_pfq {lim : Limits} {Λ : Sr2lnkrexrL} {PB B0 E D : ℕ} {μ0 μ : ℕ → ℤ} {h : Sr2lnkrtTuHv}
    {ks dg : ℕ → ℕ} {Dm : ℕ}
    (C : Sr2lnkrtTuCtx Λ lim.word lim.space PB D B0 E μ0 h ks dg Dm) (hx : Sr2lnkrtTuExt PB D B0 E μ0 μ)
    {H A n offA m dv : ℕ} (hH : B0 ≤ H ∧ H + sr2lnkrtTuLayK ≤ E) (hAr : B0 ≤ A ∧ A + n ≤ E)
    {Tab Meta FTl OTl : List ℕ} {J Wm Rm M wm wmV wf : ℕ} {FA FT : Sr2lnkrexrF} {noff pj cn cj : ℕ → ℕ}
    {xv κv bv lv : ℕ → ℕ} {nd : ℕ → ℕ → ℕ → ℕ → ℕ}
    (R : Sr2lnkrtTuChB12I lim.word lim.space Λ FA FT Tab Meta FTl OTl h ks noff pj cn cj m J Dm Wm Rm M wm wmV wf
      xv κv bv nd)
    (hnm : ∀ τ < m, ∀ ρ < pj (τ + 1) - pj τ, ρ / h.SL / h.AO < noff (τ + 1) - noff τ)
    (hmono : Monotone pj) (hnmono : Monotone noff)
    (B : Sr2lnkrtTuFrameB lim.space PB D A n H sr2lnkrtTuLayK μ h.NB h.nB m noff Wm nd)
    (hOS : ∀ τ < m, h.NO + τ < lim.space)
    (hOK : ∀ τ < m, Sr2lnkrtTuKeep PB D A n H sr2lnkrtTuLayK (h.NO + τ) 1)
    (hOμ : ∀ τ < m, μ (h.NO + τ) = (noff τ : ℤ))
    {BB : ℕ} (hρB : ∀ τ < m, ∀ ρ < pj (τ + 1) - pj τ, ρ ≤ BB) (hSB : h.SL ≤ BB) (hAB : h.AO ≤ BB)
    (hW16 : 16 * (BB + BB + 2) ≤ M) (hWA : 16 * ((Wm + Dm) + 2 ^ wmV + 2) ≤ M) :
    Sr2lnkrtTuPfQ PB D A n H sr2lnkrtTuLayK (sr2lnkrtTuHvf h offA m dv) μ m dv pj
      (fun τ => [xv τ, κv τ, bv τ, lv τ])
      fun ν τ ρ _ env => Sr2lnkrexG lim.word lim.space PB D ν
        (sr2lnkrtTuAsENDpIE Tab Meta FA FT Λ FTl OTl sr2lnkrtTuLayK sr2lnkrtTuSlFR sr2lnkrtTuSlnT sr2lnkrtTuSlnF
          sr2lnkrtTuSlnB sr2lnkrtTuSlNB sr2lnkrtTuSlNO sr2lnkrtTuSlnW sr2lnkrtTuSlPA sr2lnkrtTuSlSL sr2lnkrtTuSlAO) env
        (sr2lnkrtTuChB12Dp Λ FA FT Tab Meta FTl OTl h ks dg xv κv nd τ ρ)
        (sr2lnkrtTuAsENB12Td Λ FA FT Tab Meta FTl OTl h ks Dm Rm Wm wm wmV wf BB) := by
  have Fm := C.frame hx hAr hH offA m dv
  have hMn := R.big
  unfold sr2lnkrtTuChB12Mn at hMn
  have hp0 : ∀ τ < m, pj (τ + 1) ≤ pj m := fun τ hτ => hmono (by omega)
  have hn0 : ∀ τ < m, noff (τ + 1) ≤ noff m := fun τ hτ => hnmono (by omega)
  have hrngn : ∀ τ < m, ∀ ρ < pj (τ + 1) - pj τ, noff τ + ρ / h.SL / h.AO < noff m := by
    intro τ hτ ρ hρ; have h1 := hnm τ hτ ρ hρ; have h2 := hn0 τ hτ
    generalize ρ / h.SL / h.AO = q' at *
    omega
  have hmulN : ∀ τ < m, ∀ ρ < pj (τ + 1) - pj τ,
      (noff τ + ρ / h.SL / h.AO) * (3 * h.nB) ≤ noff m * (3 * h.nB) := by
    intro τ hτ ρ hρ
    exact Nat.mul_le_mul_right _ (by have := hrngn τ hτ ρ hρ; omega)
  have hAOp : ∀ ρ, ρ / h.SL % h.AO < h.AO := fun ρ => Nat.mod_lt _ R.hAO1
  have key := sr2lnkrtTuAsEN_dpIR_rule (W := lim.word) (S := lim.space) (PB := PB) (D := D) (A := A) (n := n)
    (H := H) (K := sr2lnkrtTuLayK) (hvf := sr2lnkrtTuHvf h offA m dv) (μ := μ) (off := pj) (noff := noff)
    (mb := m) (dv := dv) (BB := BB) (SL := h.SL) (AO := h.AO) (PA := h.PA) (NB := h.NB) (NO := h.NO) R.HT R.MW R.SM (wf := wf) R.hFTl R.hOTl R.hwf Fm B
    (sNB := sr2lnkrtTuSlNB) (sNO := sr2lnkrtTuSlNO) (snW := sr2lnkrtTuSlnW) (sPA := sr2lnkrtTuSlPA)
    (sSL := sr2lnkrtTuSlSL) (sAO := sr2lnkrtTuSlAO) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) rfl rfl (by simp [sr2lnkrtTuHvf, R.hnW]) rfl rfl rfl R.hSL1 R.hAO1 hOS hOK hOμ
    xv κv bv lv (X := h.nTg) (wm := wm) (wmV := wmV) C.hnB R.hJ R.hFT R.hFA R.hxT R.hκF
    (fun τ hτ => (R.hxT τ hτ).le) R.hwl R.hWD (fun τ hτ j => R.hdD _ (R.hxT τ hτ) j) R.hwlV R.hWV (le_trans (by exact_mod_cast hWA) R.MW)
    hρB hSB hAB hW16
    hnm
    (fun τ hτ ρ hρ => by
      have h1 := hAOp ρ
      have h3 : h.PA * (ρ / h.SL % h.AO) ≤ h.PA * h.AO := Nat.mul_le_mul_left _ h1.le
      omega)
    (fun τ hτ ρ hρ => by
      have h2 := R.hxT τ hτ
      have h4 := R.hκF τ hτ
      omega)
    (fun τ hτ ρ hρ => by
      have h1 := hmulN τ hτ ρ hρ
      have h2 := R.hxT τ hτ
      have h4 := R.hκF τ hτ
      omega)
    (fun τ hτ ρ hρ => by
      have h1 := hmulN τ hτ ρ hρ
      have h2 := hrngn τ hτ ρ hρ
      omega)
    (fun τ hτ ρ hρ => by
      have h1 := hmulN τ hτ ρ hρ
      have h2 := hrngn τ hτ ρ hρ
      omega)
  exact key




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



namespace APSPResearch.Modular.SharedRows

open Light Sr2lnkrexG

set_option linter.unusedTactic false

variable (ex : ℕ → ℕ)

set_option maxHeartbeats 8000000 in
theorem sr2lnkrtTuAsENGB13Jof_meets {lim : Limits} {P : Program} {p d fp q iDiv iPow iLog D : ℕ}
    {Λ : Sr2lnkrexrL} {PB B0 E : ℕ} {μ0 μ : ℕ → ℤ} {z : Sr2lnkrtTuSz} {h : Sr2lnkrtTuHv}
    {P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR : ℕ}
    (hh : h = sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex)
    {ks dg : ℕ → ℕ} {Dm : ℕ} (C : Sr2lnkrtTuCtx Λ lim.word lim.space PB D B0 E μ0 h ks dg Dm)
    (hsp : PB + D ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word)
    {off noff pj cr cn cj : ℕ → ℕ} {qf xv κv bv lv dw k1 : ℕ → ℕ} {mkT mkX : ℕ → ℕ → ℕ}
    {wd nd : ℕ → ℕ → ℕ → ℕ → ℕ}
    (Po : Sr2lnkrtTuChAPost PB D B0 E μ0 μ h z off noff pj qf xv κv bv lv dw k1 mkT mkX wd nd cr cn cj)
    {Tab Meta FTl OTl : List ℕ} {FA FT : Sr2lnkrexrF} {J Wm Rm M wm wmV wf nb BB : ℕ}
    (R : Sr2lnkrtTuChB12I lim.word lim.space Λ FA FT Tab Meta FTl OTl h ks noff pj cn cj h.nT J Dm Wm Rm M wm wmV wf
      (sr2lnkrtTuChB8Cl h.nT lv) (sr2lnkrtTuChB8Cl h.nT k1) (sr2lnkrtTuChB8Cl h.nT bv) nd)
    (hk1F : ∀ τ < h.nT, k1 τ < h.nF) (hlT : ∀ τ < h.nT, lv τ < h.nTg)
    (inv0 : ℕ → ℕ) {nInv : ℕ}
    (hI : ∀ x < nInv, μ (h.INV + x) = (inv0 x : ℤ)) 
    (hyW : ∀ x < nInv, (inv0 x : ℤ) ≤ lim.word) (hnInv : h.INV + nInv ≤ sr2lnkrtTuLayJOF B0 z)
    (hdl : ∀ τ < h.nT, ∀ ρ < pj (τ + 1) - pj τ,
      sr2lnkrtTuChB12Dp Λ FA FT Tab Meta FTl OTl h ks dg (sr2lnkrtTuChB8Cl h.nT lv) (sr2lnkrtTuChB8Cl h.nT k1) nd τ ρ
        < h.nPv → ρ % h.SL * h.nPv + sr2lnkrtTuChB12Dp Λ FA FT Tab Meta FTl OTl h ks dg
          (sr2lnkrtTuChB8Cl h.nT lv) (sr2lnkrtTuChB8Cl h.nT k1) nd τ ρ < nInv)
    (hp : P[p]? = some (sr2lake3sStBody fp (sr2lnkrtTuHvL h (sr2lnkrtTuLayOJ B0 z) h.nT 1).length))
    (hfp : P[fp]? = some (sr2lake3FillBody q))
    (hq : P[q]? = some (sr2lnkrexBody 3 1 iDiv iPow iLog (sr2lnkrtTuBqE sr2lnkrtTuLayK
      (sr2lnkrtTuPfE (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCl) (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCk1)
        (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCb) (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCl)
        (sr2lnkrtTuAsTPChBJofE (sr2lnkrtTuAsENDpIE Tab Meta FA FT Λ FTl OTl sr2lnkrtTuLayK sr2lnkrtTuSlFR sr2lnkrtTuSlnT
          sr2lnkrtTuSlnF sr2lnkrtTuSlnB sr2lnkrtTuSlNB sr2lnkrtTuSlNO sr2lnkrtTuSlnW sr2lnkrtTuSlPA sr2lnkrtTuSlSL
          sr2lnkrtTuSlAO))))))
    (hdiv : P[iDiv]? = some srDivNatBody) (hpow : P[iPow]? = some paPow2Body)
    (hlog : P[iLog]? = some srLog2Body)
    (hnb : 1 * pj h.nT ≤ nb) (hdvn : 1 ≤ nb) (hm : pj h.nT ≤ nb)
    (hD : 3 + sr2lnkrexDep (sr2lnkrtTuBqE sr2lnkrtTuLayK
      (sr2lnkrtTuPfE (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCl) (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCk1)
        (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCb) (sr2lnkrtTuInRdE sr2lnkrtTuLayK sr2lnkrtTuSlCl)
        (sr2lnkrtTuAsTPChBJofE (sr2lnkrtTuAsENDpIE Tab Meta FA FT Λ FTl OTl sr2lnkrtTuLayK sr2lnkrtTuSlFR sr2lnkrtTuSlnT
          sr2lnkrtTuSlnF sr2lnkrtTuSlnB sr2lnkrtTuSlNB sr2lnkrtTuSlNO sr2lnkrtTuSlnW sr2lnkrtTuSlPA sr2lnkrtTuSlSL
          sr2lnkrtTuSlAO)))) ≤ D)
    (hd : d + 2 < lim.depth)
    (hvW : ∀ s < sr2lnkrtTuLayK, ((sr2lnkrtTuHvf h (sr2lnkrtTuLayOJ B0 z) h.nT 1 s : ℕ) : ℤ) ≤ lim.word)
    (hW : ((lim.space + 16 * (2 * nb + h.nT + 8) : ℕ) : ℤ) ≤ lim.word)
    (hρB : ∀ τ < h.nT, ∀ ρ < pj (τ + 1) - pj τ, ρ ≤ BB) (hSB : h.SL ≤ BB) (hAB : h.AO ≤ BB)
    (hW16 : 16 * (BB + BB + 2) ≤ M) (hWA : 16 * ((Wm + Dm) + 2 ^ wmV + 2) ≤ M) :
    Meets lim P p d (sr2lake3sStArgs (sr2lnkrtTuLayJOF B0 z) (1 * pj h.nT) B0 PB
      (sr2lnkrtTuHvL h (sr2lnkrtTuLayOJ B0 z) h.nT 1)) μ
      (sr2lnkrtTuKT sr2lnkrtTuLayK (1 * pj h.nT) (sr2lnkrtTuBqT sr2lnkrtTuLayK nb h.nT
        (130 + (130 + (130 + (130 + (sr2lnkrtTuAsENB12Td Λ FA FT Tab Meta FTl OTl h ks Dm Rm Wm wm wmV wf BB + 15 + 12 +
          max (15 + ((sr2lnkrtTuAsTPTdM BB + 15 + 20) + sr2lnkrtTuAsENB12Td Λ FA FT Tab Meta FTl OTl h ks Dm Rm Wm wm wmV wf
            BB + 20) + 20 + 15) 10) + 15) + 15) + 15) + 15)))
      (sr2lnkrtTuKPost PB D (sr2lnkrtTuLayJOF B0 z) (1 * pj h.nT) B0 (sr2lnkrtTuHvL h (sr2lnkrtTuLayOJ B0 z) h.nT 1)
        (sr2lnkrtTuBqSVal pj h.nT 1 (sr2lnkrtTuJofSV inv0 h.nPv (fun _ ρ => ρ % h.SL)
          (sr2lnkrtTuChB12Dp Λ FA FT Tab Meta FTl OTl h ks dg (sr2lnkrtTuChB8Cl h.nT lv)
            (sr2lnkrtTuChB8Cl h.nT k1) nd))) μ) := by
  subst hh
  dsimp only [sr2lnkrtTuAsGXHx] at *
  have hx := Po.ext
  have lay := sr2lnkrtTuLay_mono B0 z
  obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, m12, m13, m14, m15⟩ := lay
  have hE := Po.lay.1
  rw [sr2lnkrtTuChAE_eq] at hE
  have hpjE : pj z.nT = z.totJ := Po.pjEnd
  have hnoE : noff z.nT = z.totN := Po.noffEnd
  have eCk : sr2lnkrtTuLayCk B0 z = sr2lnkrtTuLayCx B0 z + z.nT := rfl
  have eCb : sr2lnkrtTuLayCb B0 z = sr2lnkrtTuLayCk B0 z + z.nT := rfl
  have eCl : sr2lnkrtTuLayCl B0 z = sr2lnkrtTuLayCb B0 z + z.nT := rfl
  have eCd : sr2lnkrtTuLayCd B0 z = sr2lnkrtTuLayCl B0 z + z.nT := rfl
  have eCk1 : sr2lnkrtTuLayCk1 B0 z = sr2lnkrtTuLayCd B0 z + z.nT := rfl
  have hEP := C.EPB
  have hB0 := C.BE
  have hnW := R.hnW
  have hbig := R.big
  dsimp only [sr2lnkrtTuChB12Mn, sr2lnkrtTuLayHv] at hbig hnW
  have hMW := R.MW
  have hAE : sr2lnkrtTuLayJOF B0 z + 1 * pj z.nT ≤ E := by rw [hpjE]; omega
  have hnm : ∀ τ < z.nT, ∀ ρ < pj (τ + 1) - pj τ, ρ / SL / AO < noff (τ + 1) - noff τ := by
    intro τ hτ ρ hρ
    have e1 := Po.pjStep τ hτ
    have e2 := Po.noffStep τ hτ
    have e3 := R.hcj τ hτ
    have hSL1 := R.hSL1
    have hAO1 := R.hAO1
    dsimp only [sr2lnkrtTuLayHv] at e3 hSL1 hAO1
    have hρ' : ρ < SL * (AO * cn τ) := by omega
    have h4 : ρ / SL < AO * cn τ := by
      rw [Nat.div_lt_iff_lt_mul (by omega)]; nlinarith
    have h5 : ρ / SL / AO < cn τ := by
      rw [Nat.div_lt_iff_lt_mul (by omega)]; nlinarith
    omega
  have B : Sr2lnkrtTuFrameB lim.space PB D (sr2lnkrtTuLayJOF B0 z) (1 * pj z.nT) B0 sr2lnkrtTuLayK μ
      (sr2lnkrtTuLayNB B0 z) nB z.nT noff Wm nd := by
    refine ⟨Po.noffMono, ?_, ?_, ?_, fun τ hτ ρ hρ β hβ k hk => Po.hNB τ hτ ρ hρ β hβ k hk, R.ndW⟩
    · rw [hnoE, ← hnW, Nat.mul_comm z.totN z.nW]
      exact sr2lnkrtTuChB8_keep (by omega) hEP (by omega) (by omega)
    · rw [hnoE, ← hnW, Nat.mul_comm z.totN z.nW]; left; omega
    · rw [hnoE, ← hnW, Nat.mul_comm z.totN z.nW]; omega
  have hw := sr2lnkrtTuAsENB12_pfq C hx (H := B0) (A := sr2lnkrtTuLayJOF B0 z) (n := 1 * pj z.nT)
    (offA := sr2lnkrtTuLayOJ B0 z) (m := z.nT) (dv := 1) (lv := sr2lnkrtTuChB8Cl z.nT lv) (by omega) (by omega) R hnm Po.pjMono Po.noffMono B
    (fun τ hτ => by (try dsimp only [sr2lnkrtTuLayHv, sr2lnkrtTuAsGXHx]); omega)
    (fun τ hτ => by dsimp only [sr2lnkrtTuLayHv]; exact sr2lnkrtTuChB8_keep (by omega) hEP (by omega) (by omega))
    (fun τ hτ => by
      exact (Po.hON τ hτ.le)) hρB hSB hAB hW16 hWA
  have hbC : ∀ y : ℕ → ℕ, (∀ τ < z.nT, y τ ≤ M) → ∀ τ, ((sr2lnkrtTuChB8Cl z.nT y τ : ℕ) : ℤ) ≤ lim.word := by
    intro y hy τ
    have : sr2lnkrtTuChB8Cl z.nT y τ ≤ M := by
      unfold sr2lnkrtTuChB8Cl
      split_ifs with hτ
      · exact hy τ hτ
      · omega
    exact le_trans (by exact_mod_cast this) hMW
  have c1 : Sr2lnkrtTuInCol lim.word lim.space PB D (sr2lnkrtTuLayJOF B0 z) (1 * pj z.nT) B0 sr2lnkrtTuLayK z.nT μ
      (sr2lnkrtTuLayCl B0 z) (sr2lnkrtTuChB8Cl z.nT lv) M := by
    refine sr2lnkrtTuChB8_col lv (by omega) (sr2lnkrtTuChB8_keep (by omega) hEP (by omega) (by omega))
      (fun τ hτ => Po.hCl τ hτ) (hbC lv ?_) (by omega)
    intro τ hτ; have := hlT τ hτ; dsimp only [sr2lnkrtTuLayHv] at this; omega
  have c2 : Sr2lnkrtTuInCol lim.word lim.space PB D (sr2lnkrtTuLayJOF B0 z) (1 * pj z.nT) B0 sr2lnkrtTuLayK z.nT μ
      (sr2lnkrtTuLayCk1 B0 z) (sr2lnkrtTuChB8Cl z.nT k1) M := by
    refine sr2lnkrtTuChB8_col k1 (by omega) (sr2lnkrtTuChB8_keep (by omega) hEP (by omega) (by omega))
      (fun τ hτ => Po.hCk1 τ hτ) (hbC k1 ?_) (by omega)
    intro τ hτ; have := hk1F τ hτ; dsimp only [sr2lnkrtTuLayHv] at this; omega
  have c3 : Sr2lnkrtTuInCol lim.word lim.space PB D (sr2lnkrtTuLayJOF B0 z) (1 * pj z.nT) B0 sr2lnkrtTuLayK z.nT μ
      (sr2lnkrtTuLayCb B0 z) (sr2lnkrtTuChB8Cl z.nT bv) M := by
    refine sr2lnkrtTuChB8_col bv (by omega) (sr2lnkrtTuChB8_keep (by omega) hEP (by omega) (by omega))
      (fun τ hτ => Po.hCb τ hτ) (hbC bv ?_) (by omega)
    intro τ hτ; have := R.hbb τ hτ; simp [sr2lnkrtTuChB8Cl, hτ, sr2lnkrtTuLayHv] at this; omega
  have hSL1 := R.hSL1
  dsimp only [sr2lnkrtTuLayHv] at hSL1 hnInv
  exact sr2lnkrtTuAsTPChBJof_meets (h := sr2lnkrtTuAsGXHx (sr2lnkrtTuLayHv B0 z P0 t Kc FR nF nB PV PA SL AO nPv EDGE POOL numR) ex) C
    (sr2lnkrtTuChB12Dp Λ FA FT Tab Meta FTl OTl _ ks dg (sr2lnkrtTuChB8Cl z.nT lv) (sr2lnkrtTuChB8Cl z.nT k1) nd)
    inv0 pj (by omega) (by (try dsimp only [sr2lnkrtTuLayHv, sr2lnkrtTuAsGXHx]); omega)
    (by (try dsimp only [sr2lnkrtTuLayHv, sr2lnkrtTuAsGXHx]); omega) hp hfp hq hdiv hpow hlog Po.pjMono Po.pj0 rfl hnb le_rfl hdvn hm hD hsp hsw hd
    hvW (fun c hc => Po.hOJ c hc) (by (try dsimp only [sr2lnkrtTuLayHv, sr2lnkrtTuAsGXHx]); omega) (by (try dsimp only [sr2lnkrtTuLayHv, sr2lnkrtTuAsGXHx]); omega)
    (by (try dsimp only [sr2lnkrtTuLayHv, sr2lnkrtTuAsGXHx]); omega) hW hMW c1 c2 c3 c1 hw hSL1 rfl (by omega) hI (by (try dsimp only [sr2lnkrtTuLayHv, sr2lnkrtTuAsGXHx]); omega)
    (by (try dsimp only [sr2lnkrtTuLayHv, sr2lnkrtTuAsGXHx]); omega) (by (try dsimp only [sr2lnkrtTuLayHv, sr2lnkrtTuAsGXHx]); omega) hdl hyW
    hρB hSB hW16


end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# W16(a) affine kind RAM, wEdges: the etup callback (C) (`ModSr2LayAffineKindRamEdEt`)

Prefix `sr2lake6`. The header record `sr2lake6Hd` (24 words, shared by (P), (B), (C)):

    0 nP   1 WT   2 FT   3 dX   4 dZ   5 labS  6 labT  7 17^dX  8 17^dZ
    9 POOL 10 RB  11 LS  12 LT  13 CXP 14 CKP  15 REL  16 TOFF
    17 UT  18 OT  19 US+OS+FS  20 numR  21 NTb  22 nTy  23 GT = REL + NTb·WT

The callback is one expression `sr2lake6EtE` at the arguments `[v', j, v, a, H, PB]`: it binds
`H[0..16]` (levels `6 … 22`), reads `a' = POOL[j]`, the labels, forms the point indices, the
codes `dx, dk` of the digit differences (`sr2lake6DdE`), the base code, `TOFF[code]` and the
crossing values (`sr2lake6ZE`). **`sr2lake6_etB`** (body rule) and **`sr2lake6_etE`** give
`sr2lake4Et φ v' (π j) v a`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset Sr2lnkrexE

/-- **The header record** of the wEdges expressions. -/
def sr2lake6Hd (lay : Sr2lakLay) (numR nP POOL RB LS LT CXP CKP REL TOFF : ℕ) : List ℕ :=
  [nP, sr2lake4WT lay, lay.FT, lay.dX, lay.dZ, lay.labS, lay.labT, 17 ^ lay.dX, 17 ^ lay.dZ,
    POOL, RB, LS, LT, CXP, CKP, REL, TOFF, lay.UT, lay.OT, lay.US + lay.OS + lay.FS, numR,
    sr2lagNTb lay, lay.nTy, REL + sr2lagNTb lay * sr2lake4WT lay]


/-- The base code from its fields (levels `24 … 27`, `30`, `31`; constants at `11 … 14`). -/
def sr2lake6CodeE : Sr2lnkrexE :=
  add (mul (add (mul (add (mul (add (mul (add (mul (v 24) (v 12)) (v 25)) (v 11)) (v 26))
    (v 12)) (v 27)) (v 13)) (v 30)) (v 14)) (v 31)

/-- `TbOK` of the fields at levels `24 … 27`, `30`, `31` as `0/1`. -/
def sr2lake6OkE : Sr2lnkrexE :=
  Sr2lnkrexE.eq (v 24) (v 26)
    (Sr2lnkrexE.eq (v 25) (v 27)
      (Sr2lnkrexE.eq (v 30) (c 0) (Sr2lnkrexE.eq (v 31) (c 0) (c 0) (c 1)) (c 1)) (c 1)) (c 1)

/-- The value of `sr2lake6OkE`. -/
def sr2lake6OkV (a b c d e f : ℕ) : ℕ :=
  if a = c then (if b = d then (if e = 0 then (if f = 0 then 0 else 1) else 1) else 1) else 1

/-- `T = TOFF[NTb]` (TOFF at level 22, `labS, labT, 17^dX, 17^dZ` at `11 … 14`). -/
def sr2lake6TE : Sr2lnkrexE :=
  ld (add (v 22) (mul (mul (mul (mul (mul (v 11) (v 12)) (v 11)) (v 12)) (v 13)) (v 14)))

/-- **The tail** of the callback (env length 32): the code, `TOFF[code]`, the crossing value `z`,
the crossing count `σ`, `OK`; result `TOFF[code] + z` for a tuple, else `T`. -/
def sr2lake6EtTlE : Sr2lnkrexE :=
  lett sr2lake6CodeE
    (lett (ld (add (v 22) (v 32)))
      (lett (sr2lake6ZE 34 21 32 7 16 2)
        (lett (sr2lake6RkE 35 7 21 32 7)
          (lett sr2lake6OkE
            (Sr2lnkrexE.eq (v 36) (c 1)
              (Sr2lnkrexE.lt (v 34) (pow2 (v 35)) (add (v 33) (v 34)) sr2lake6TE) sr2lake6TE)))))

/-- **The body** of the callback (env length 23). -/
def sr2lake6EtB : Sr2lnkrexE :=
  lett (ld (add (v 15) (v 1)))
  (lett (ld (add (v 17) (v 23)))
  (lett (ld (add (v 18) (v 0)))
  (lett (ld (add (v 17) (v 3)))
  (lett (ld (add (v 18) (v 2)))
  (lett (add (mul (v 0) (v 6)) (v 23))
  (lett (add (mul (v 2) (v 6)) (v 3))
  (lett (sr2lake6DdE 30 19 29 28 9)
  (lett (sr2lake6DdE 31 20 29 28 10)
  sr2lake6EtTlE))))))))

/-- **The callback expression** at `[v', j, v, a, H, PB]`. -/
def sr2lake6EtE : Sr2lnkrexE := sr2lake3Pre 4 0 17 sr2lake6EtB

/-- The time bound of the callback body. -/
def sr2lake6EtT (lay : Sr2lakLay) : ℕ :=
  sr2lake6DdT lay.dX + sr2lake6DdT lay.dZ + sr2lake6ZT (sr2lake4WT lay) +
    300 * sr2lake4WT lay + 4000

/-- The size bound used by the callback. -/
def sr2lake6EtBig {lay : Sr2lakLay} (φ : Sr2lakDig lay) : ℕ :=
  sr2lagNTb lay + sr2lake4Toff φ (sr2lagNTb lay) + 2 ^ sr2lake4WT lay + sr2lake4WT lay +
    17 ^ lay.dX + 17 ^ lay.dZ + 40

/-- The digit function of a table row (`0` past the length). -/
def sr2lake6Dg {d : ℕ} (x : Fin d → ZMod 17) (i : ℕ) : ℕ := if h : i < d then (x ⟨i, h⟩).val else 0

theorem sr2lake6Dg_lt {d : ℕ} (x : Fin d → ZMod 17) (i : ℕ) : sr2lake6Dg x i < 17 := by
  unfold sr2lake6Dg; split_ifs
  · exact ZMod.val_lt _
  · omega

/-- **The code of the pair's base tuple** from the table digits. -/
theorem sr2lake6_code {lay : Sr2lakLay} (φ : Sr2lakDig lay) (v' a' v a : ℕ) :
    sr2lagTbCode lay (sr2lagTbOfPair φ v' a' v a) =
      ((((sr2lagLabS lay a' * lay.labT + sr2lagLabT lay v') * lay.labS + sr2lagLabS lay a) *
        lay.labT + sr2lagLabT lay v) * 17 ^ lay.dX +
        ∑ i ∈ range lay.dX, (sr2lake6Dg (sr2lagCX φ (sr2lagU φ v a)) i + 17 -
          sr2lake6Dg (sr2lagCX φ (sr2lagU φ v' a')) i) % 17 * 17 ^ i) * 17 ^ lay.dZ +
        ∑ i ∈ range lay.dZ, (sr2lake6Dg (sr2lagCK φ (sr2lagU φ v a) (sr2lagV φ v a)) i + 17 -
          sr2lake6Dg (sr2lagCK φ (sr2lagU φ v' a') (sr2lagV φ v' a')) i) % 17 * 17 ^ i := by
  unfold sr2lagTbCode sr2lagTbOfPair
  simp only
  rw [sr2lake6_codeV_sub' _ _ _ (sr2lake6Dg (sr2lagCX φ (sr2lagU φ v a)))
      (sr2lake6Dg (sr2lagCX φ (sr2lagU φ v' a'))) (fun i => by simp [sr2lake6Dg, i.isLt])
      (fun i => by simp [sr2lake6Dg, i.isLt]),
    sr2lake6_codeV_sub' _ _ _ (sr2lake6Dg (sr2lagCK φ (sr2lagU φ v a) (sr2lagV φ v a)))
      (sr2lake6Dg (sr2lagCK φ (sr2lagU φ v' a') (sr2lagV φ v' a')))
      (fun i => by simp [sr2lake6Dg, i.isLt]) (fun i => by simp [sr2lake6Dg, i.isLt])]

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
# W16(a) affine kind RAM, wEdges: the callback body rule (`ModSr2LayAffineKindRamEdEtR`)

Prefix `sr2lake6`. **`sr2lake6_etB`**: at the environment `[v', j, v, a, H, PB] ++ H[0..16]`, the
callback body `sr2lake6EtB` has value `sr2lake4Et φ v' (π j) v a`, given the tables below `PB`
(`Sr2lake6EtIn`).
-/

namespace APSPResearch.Modular.SharedRows

open Finset Sr2lnkrexE

/-- **The tables of the callback** in memory `ν`, all below `PB ≤ S`, word bound `W`. -/
structure Sr2lake6EtIn (W : ℤ) (S PB : ℕ) (ν : ℕ → ℤ) {lay : Sr2lakLay} (φ : Sr2lakDig lay)
    (numR : ℕ) {numJ nP : ℕ} (π : Fin numJ → Fin nP) (POOL RB LS LT CXP CKP REL TOFF : ℕ) : Prop where
  pool : ∀ j : Fin numJ, ν (POOL + j.val) = ((π j).val : ℤ)
  pt : Sr2lake4PtAt ν lay numR nP RB LS LT
  cx : ∀ (v : Fin numR) (a : Fin nP), ∀ i : Fin lay.dX,
    ν (CXP + (v.val * nP + a.val) * lay.dX + i.val) =
      ((sr2lagCX φ (sr2lagU φ v.val a.val) i).val : ℤ)
  ck : ∀ (v : Fin numR) (a : Fin nP), ∀ i : Fin lay.dZ,
    ν (CKP + (v.val * nP + a.val) * lay.dZ + i.val) =
      ((sr2lagCK φ (sr2lagU φ v.val a.val) (sr2lagV φ v.val a.val) i).val : ℤ)
  rel : Sr2lake4RelAt ν REL φ
  toff : ∀ c ≤ sr2lagNTb lay, ν (TOFF + c) = (sr2lake4Toff φ c : ℤ)
  relW : ∀ c < sr2lagNTb lay, ∀ k < sr2lake4WT lay, (sr2lake4Rel φ c k : ℤ) ≤ W
  ePOOL : POOL + numJ ≤ PB
  eRB : RB + numR * sr2lake4WT lay ≤ PB
  eLS : LS + nP ≤ PB
  eLT : LT + numR ≤ PB
  eCX : CXP + numR * nP * lay.dX ≤ PB
  eCK : CKP + numR * nP * lay.dZ ≤ PB
  eREL : sr2lake4RelEnd lay REL ≤ PB
  eTOFF : TOFF + sr2lagNTb lay + 1 ≤ PB
  ePt : numR * nP ≤ PB
  hPS : PB ≤ S
  hSW : ((S + sr2lake6EtBig φ : ℕ) : ℤ) ≤ W

theorem sr2lake6_idx {p m i d : ℕ} (hp : p < m) (hi : i < d) : p * d + i < m * d := by
  have : (p + 1) * d ≤ m * d := Nat.mul_le_mul_right _ hp
  rw [Nat.add_mul, Nat.one_mul] at this; omega

theorem sr2lake6_le_ntb (lay : Sr2lakLay) :
    lay.labS ≤ sr2lagNTb lay ∧ lay.labT ≤ sr2lagNTb lay ∧ 17 ^ lay.dX ≤ sr2lagNTb lay ∧
      17 ^ lay.dZ ≤ sr2lagNTb lay := by
  have h1 := sr2lalb_labS_pos lay
  have h2 := sr2lalb_labT_pos lay
  have h3 : 0 < 17 ^ lay.dX := by positivity
  have h4 : 0 < 17 ^ lay.dZ := by positivity
  unfold sr2lagNTb
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc lay.labS ≤ lay.labS * (lay.labT * lay.labS * lay.labT * 17 ^ lay.dX * 17 ^ lay.dZ) :=
          Nat.le_mul_of_pos_right _ (by positivity)
      _ = _ := by ring
  · calc lay.labT ≤ lay.labT * (lay.labS * lay.labS * lay.labT * 17 ^ lay.dX * 17 ^ lay.dZ) :=
          Nat.le_mul_of_pos_right _ (by positivity)
      _ = _ := by ring
  · calc 17 ^ lay.dX ≤ 17 ^ lay.dX * (lay.labS * lay.labT * lay.labS * lay.labT * 17 ^ lay.dZ) :=
          Nat.le_mul_of_pos_right _ (by positivity)
      _ = _ := by ring
  · exact Nat.le_mul_of_pos_left _ (by positivity)

/-- The header part of the callback environment. -/
def sr2lake6E0 (lay : Sr2lakLay) (v' j v a H PB nP POOL RB LS LT CXP CKP REL TOFF : ℕ) : List ℕ :=
  [v', j, v, a, H, PB, nP, sr2lake4WT lay, lay.FT, lay.dX, lay.dZ, lay.labS, lay.labT,
    17 ^ lay.dX, 17 ^ lay.dZ, POOL, RB, LS, LT, CXP, CKP, REL, TOFF]

theorem sr2lake6E0_length (lay : Sr2lakLay) (v' j v a H PB nP POOL RB LS LT CXP CKP REL TOFF : ℕ) :
    (sr2lake6E0 lay v' j v a H PB nP POOL RB LS LT CXP CKP REL TOFF).length = 23 := rfl

/-- The crossing value of row `v` at code `cf`. -/
def sr2lake6ZV {lay : Sr2lakLay} (φ : Sr2lakDig lay) (v cf : ℕ) : ℕ :=
  ∑ k ∈ range (sr2lake4WT lay),
    if sr2lake3X φ cf k = true ∧ sr2lake4Bit lay v 0 k = true then
      2 ^ ((List.range k).filter (sr2lake3X φ cf)).length else 0

/-- The crossing count at code `cf`. -/
def sr2lake6SgV {lay : Sr2lakLay} (φ : Sr2lakDig lay) (cf : ℕ) : ℕ :=
  ((List.range (sr2lake4WT lay)).filter (sr2lake3X φ cf)).length

/-- The value of the tail. -/
def sr2lake6TlV {lay : Sr2lakLay} (φ : Sr2lakDig lay) (v cf okv : ℕ) : ℕ :=
  if okv = 1 then
    (if sr2lake6ZV φ v cf < 2 ^ sr2lake6SgV φ cf then sr2lake4Toff φ cf + sr2lake6ZV φ v cf
      else sr2lake4Toff φ (sr2lagNTb lay))
  else sr2lake4Toff φ (sr2lagNTb lay)

namespace Sr2lnkrexG

set_option maxHeartbeats 8000000 in
/-- **The tail of the callback**: code, `TOFF[code]`, crossing values. -/
theorem sr2lake6_etTail {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ} {lay : Sr2lakLay} (φ : Sr2lakDig lay)
    {numR numJ nP : ℕ} (π : Fin numJ → Fin nP) {POOL RB LS LT CXP CKP REL TOFF : ℕ}
    (I : Sr2lake6EtIn W S PB ν φ numR π POOL RB LS LT CXP CKP REL TOFF)
    {v' j v a H : ℕ} (hv : v < numR) (x23 x24 x25 x26 x27 x28 x29 x30 x31 : ℕ)
    (hc : ((((x24 * lay.labT + x25) * lay.labS + x26) * lay.labT + x27) * 17 ^ lay.dX + x30) *
      17 ^ lay.dZ + x31 < sr2lagNTb lay) :
    Sr2lnkrexG W S PB D ν sr2lake6EtTlE
      (sr2lake6E0 lay v' j v a H PB nP POOL RB LS LT CXP CKP REL TOFF ++
        [x23, x24, x25, x26, x27, x28, x29, x30, x31])
      (sr2lake6TlV φ v (((((x24 * lay.labT + x25) * lay.labS + x26) * lay.labT + x27) *
          17 ^ lay.dX + x30) * 17 ^ lay.dZ + x31) (sr2lake6OkV x24 x25 x26 x27 x30 x31))
      (sr2lake6ZT (sr2lake4WT lay) + 300 * sr2lake4WT lay + 2500) := by
  obtain ⟨-, ⟨hRB, -, -⟩, -, -, hrel, htoff, hrelW, -, eRB, -, -, -, -, eREL, eTOFF, -, hPS,
    hSW⟩ := I
  obtain ⟨hlS, hlT, hpX, hpZ⟩ := sr2lake6_le_ntb lay
  have hlS1 := sr2lalb_labS_pos lay
  have hlT1 := sr2lalb_labT_pos lay
  have hX1 : 1 ≤ 17 ^ lay.dX := Nat.one_le_pow _ _ (by norm_num)
  have hZ1 : 1 ≤ 17 ^ lay.dZ := Nat.one_le_pow _ _ (by norm_num)
  have htm := sr2lake3_toff_mono φ (show _ ≤ sr2lagNTb lay from hc.le)
  have hWB : ∀ n : ℕ, n ≤ S + sr2lagNTb lay + sr2lake4Toff φ (sr2lagNTb lay) + 2 ^ sr2lake4WT lay +
      sr2lake4WT lay + 40 → (n : ℤ) ≤ W := by
    intro n hn
    have h' : n ≤ S + sr2lake6EtBig φ := by
      unfold sr2lake6EtBig
      generalize 2 ^ sr2lake4WT lay = t at *
      omega
    exact le_trans (by exact_mod_cast h') hSW
  have hW : ∀ n : ℕ, n ≤ S + sr2lagNTb lay → (n : ℤ) ≤ W := fun n hn =>
    hWB n (by generalize 2 ^ sr2lake4WT lay = t; omega)
  have hWT : ∀ n : ℕ, n ≤ S + sr2lagNTb lay + sr2lake4Toff φ (sr2lagNTb lay) → (n : ℤ) ≤ W :=
    fun n hn => hWB n (by generalize 2 ^ sr2lake4WT lay = t; omega)
  -- the partial codes
  generalize hP : 17 ^ lay.dX = PX at *
  generalize hQ : 17 ^ lay.dZ = PZ at *
  have m0 : x24 ≤ x24 * lay.labT := Nat.le_mul_of_pos_right _ hlT1
  have m1 : (x24 * lay.labT + x25) ≤ (x24 * lay.labT + x25) * lay.labS := Nat.le_mul_of_pos_right _ hlS1
  have m2 : ((x24 * lay.labT + x25) * lay.labS + x26) ≤ ((x24 * lay.labT + x25) * lay.labS + x26) * lay.labT := Nat.le_mul_of_pos_right _ hlT1
  have m3 : (((x24 * lay.labT + x25) * lay.labS + x26) * lay.labT + x27) ≤ (((x24 * lay.labT + x25) * lay.labS + x26) * lay.labT + x27) * PX := Nat.le_mul_of_pos_right _ hX1
  have m4 : ((((x24 * lay.labT + x25) * lay.labS + x26) * lay.labT + x27) * PX + x30) ≤ ((((x24 * lay.labT + x25) * lay.labS + x26) * lay.labT + x27) * PX + x30) * PZ := Nat.le_mul_of_pos_right _ hZ1
  set cf := ((((x24 * lay.labT + x25) * lay.labS + x26) * lay.labT + x27) * PX + x30) * PZ + x31 with hcf
  set E := sr2lake6E0 lay v' j v a H PB nP POOL RB LS LT CXP CKP REL TOFF ++
    [x23, x24, x25, x26, x27, x28, x29, x30, x31] with hE
  have hEl : E.length = 32 := rfl
  have g24 := vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := E) (k := 24) (y := x24) (by omega)
    rfl (hW x24 (by omega))
  have g25 := vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := E) (k := 25) (y := x25) (by omega)
    rfl (hW x25 (by omega))
  have g26 := vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := E) (k := 26) (y := x26) (by omega)
    rfl (hW x26 (by omega))
  have g27 := vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := E) (k := 27) (y := x27) (by omega)
    rfl (hW x27 (by omega))
  have g30 := vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := E) (k := 30) (y := x30) (by omega)
    rfl (hW x30 (by omega))
  have g31 := vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := E) (k := 31) (y := x31) (by omega)
    rfl (hW x31 (by omega))
  have g11 := vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := E) (k := 11) (y := lay.labS) (by omega)
    rfl (hW lay.labS (by omega))
  have g12 := vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := E) (k := 12) (y := lay.labT) (by omega)
    rfl (hW lay.labT (by omega))
  have g13 : Sr2lnkrexG W S PB D ν (.v 13) E PX 15 :=
    vat (by omega) (by rw [← hP]; rfl) (hW PX (by omega))
  have g14 : Sr2lnkrexG W S PB D ν (.v 14) E PZ 15 :=
    vat (by omega) (by rw [← hQ]; rfl) (hW PZ (by omega))
  have cE := add (mul (add (mul (add (mul (add (mul (add (mul g24 g12 (hW _ (by omega))) g25
    (hW _ (by omega))) g11 (hW _ (by omega))) g26 (hW _ (by omega))) g12 (hW _ (by omega))) g27
    (hW _ (by omega))) g13 (hW _ (by omega))) g30 (hW _ (by omega))) g14 (hW _ (by omega))) g31
    (hW _ (by omega))
  -- `TOFF[code]`
  have hTO := htoff cf (by omega)
  have vT := sr2lake6_vp (W := W) (S := S) (PB := PB) (D := D) (ν := ν) [cf] (env := E) (k := 22) (y := TOFF)
    (by omega) rfl (hW TOFF (by omega))
  have vc := sr2lake6_vl (W := W) (S := S) (PB := PB) (D := D) (ν := ν) E (y := cf) (hW cf (by omega))
  rw [hEl] at vc
  have tE := sr2lake6_rd (add vT vc (hW _ (by omega))) (by omega) hPS hTO (hWT _ (by omega))
  -- the crossing values
  set E2 := E ++ [cf] ++ [sr2lake4Toff φ cf] with hE2
  have hE2l : E2.length = 34 := rfl
  have H : Sr2lake6RelCx W S PB ν E2 21 32 7 REL cf (sr2lake4WT lay) (sr2lake3X φ cf) :=
    { hrel := by omega
      hcode := by omega
      hwt := by omega
      erel := rfl
      ecode := rfl
      ewt := rfl
      rd := fun k hk => ⟨sr2lake4Rel φ cf k, hrel.1 cf hc k hk, hrelW cf hc k hk, rfl, by
        have := sr2lake6_idx hc hk
        unfold sr2lake4RelEnd at eREL; omega⟩
      hPS := hPS
      hSW := hWB _ (by omega) }
  have zE := sr2lake6_zE (D := D) (ℓ := 34) (rb := 16) (vv := 2) (RB := RB) (V := v)
    (g := fun k => sr2lake4Bit lay v 0 k) hE2l H (by omega) (by omega) rfl rfl (fun k hk => by
      refine ⟨?_, ?_⟩
      · rw [hRB v hv k hk]; unfold sr2lake4RB; cases sr2lake4Bit lay v 0 k <;> rfl
      · have := sr2lake6_idx hv hk; omega)
  have hzl := sr2lake6_zsum_lt (sr2lake3X φ cf) (fun k => sr2lake4Bit lay v 0 k) (sr2lake4WT lay)
  have hZV : (∑ k ∈ range (sr2lake4WT lay), if sr2lake3X φ cf k = true ∧
      sr2lake4Bit lay v 0 k = true then 2 ^ ((List.range k).filter (sr2lake3X φ cf)).length
      else 0) = sr2lake6ZV φ v cf := rfl
  rw [hZV] at zE hzl
  have h2W : sr2lake4WT lay < 2 ^ sr2lake4WT lay := Nat.lt_two_pow_self
  -- σ
  set E3 := E2 ++ [sr2lake6ZV φ v cf] with hE3
  have hE3l : E3.length = 35 := rfl
  have rk := sr2lake6_rkE (D := D) (ℓ := 35) (kk := 7) (K := sr2lake4WT lay) hE3l
    (H.app [sr2lake6ZV φ v cf]) (by omega) rfl le_rfl
  have hSg : ((List.range (sr2lake4WT lay)).filter (sr2lake3X φ cf)).length = sr2lake6SgV φ cf :=
    rfl
  rw [hSg] at rk
  have hSgle : sr2lake6SgV φ cf ≤ sr2lake4WT lay := by
    have := List.length_filter_le (sr2lake3X φ cf) (List.range (sr2lake4WT lay))
    rw [List.length_range] at this; exact this
  have h2S : 2 ^ sr2lake6SgV φ cf ≤ 2 ^ sr2lake4WT lay := Nat.pow_le_pow_right (by norm_num) hSgle
  -- OK
  set E4 := E3 ++ [sr2lake6SgV φ cf] with hE4
  have V4 : ∀ k y, k < 36 → E4.getD k 0 = y → y ≤ S + sr2lagNTb lay →
      Sr2lnkrexG W S PB D ν (.v k) E4 y 15 := fun k y hk e hy =>
      vat (by rw [show E4.length = 36 from rfl]; exact hk) e (hW y hy)
  have z4 := Sr2lnkrexG.c (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := E4) (n := 0)
    (hW 0 (by omega))
  have o4 := Sr2lnkrexG.c (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := E4) (n := 1)
    (hW 1 (by omega))
  have ok := Sr2lnkrexG.eq (tp := 140) (tq := 10)
    (V4 24 x24 (by omega) rfl (by omega)) (V4 26 x26 (by omega) rfl (by omega))
    (fun _ => (Sr2lnkrexG.eq (tp := 90) (tq := 10)
      (V4 25 x25 (by omega) rfl (by omega)) (V4 27 x27 (by omega) rfl (by omega))
      (fun _ => (Sr2lnkrexG.eq (tp := 50) (tq := 10)
        (V4 30 x30 (by omega) rfl (by omega)) z4
        (fun _ => (Sr2lnkrexG.eq (V4 31 x31 (by omega) rfl (by omega)) z4 (fun _ => z4)
          (fun _ => o4)).mono (by omega)) (fun _ => o4)).mono (by omega))
      (fun _ => o4)).mono (by omega)) (fun _ => o4)
  have hok : (if x24 = x26 then (if x25 = x27 then (if x30 = 0 then (if x31 = 0 then 0 else 1)
      else 1) else 1) else 1) = sr2lake6OkV x24 x25 x26 x27 x30 x31 := rfl
  rw [hok] at ok
  -- the result
  set E5 := E4 ++ [sr2lake6OkV x24 x25 x26 x27 x30 x31] with hE5
  have V5 : ∀ k y, k < 37 → E5.getD k 0 = y → y ≤ S + sr2lagNTb lay →
      Sr2lnkrexG W S PB D ν (.v k) E5 y 15 := fun k y hk e hy =>
      vat (by rw [show E5.length = 37 from rfl]; exact hk) e (hW y hy)
  have hN : sr2lagNTb lay = lay.labS * lay.labT * lay.labS * lay.labT * PX * PZ := by
    rw [← hP, ← hQ]; rfl
  have m1 := mul (V5 11 lay.labS (by omega) rfl (by omega)) (V5 12 lay.labT (by omega) rfl
    (by omega)) (hW _ (by
      have : lay.labS * lay.labT ≤ sr2lagNTb lay := by
        rw [hN]
        calc lay.labS * lay.labT ≤ lay.labS * lay.labT * (lay.labS * lay.labT * PX * PZ) :=
              Nat.le_mul_of_pos_right _ (by positivity)
          _ = _ := by ring
      omega))
  have m2 := mul m1 (V5 11 lay.labS (by omega) rfl (by omega)) (hW _ (by
      have : lay.labS * lay.labT * lay.labS ≤ sr2lagNTb lay := by
        rw [hN]
        calc lay.labS * lay.labT * lay.labS ≤
              lay.labS * lay.labT * lay.labS * (lay.labT * PX * PZ) :=
              Nat.le_mul_of_pos_right _ (by positivity)
          _ = _ := by ring
      omega))
  have m3 := mul m2 (V5 12 lay.labT (by omega) rfl (by omega)) (hW _ (by
      have : lay.labS * lay.labT * lay.labS * lay.labT ≤ sr2lagNTb lay := by
        rw [hN]
        calc lay.labS * lay.labT * lay.labS * lay.labT ≤
              lay.labS * lay.labT * lay.labS * lay.labT * (PX * PZ) :=
              Nat.le_mul_of_pos_right _ (by positivity)
          _ = _ := by ring
      omega))
  have m4 := mul m3 (V5 13 PX (by omega) (by rw [← hP]; rfl) (by omega)) (hW _ (by
      have : lay.labS * lay.labT * lay.labS * lay.labT * PX ≤ sr2lagNTb lay := by
        rw [hN]; exact Nat.le_mul_of_pos_right _ (by omega)
      omega))
  have m5 := mul m4 (V5 14 PZ (by omega) (by rw [← hQ]; rfl) (by omega)) (hW _ (by
      rw [← hN]; omega))
  rw [← hN] at m5
  have tT := sr2lake6_rd (add (V5 22 TOFF (by omega) rfl (by omega)) m5 (hW _ (by omega)))
    (by omega) hPS (htoff _ le_rfl) (hWT _ (by omega))
  have hzW : ((sr2lake6ZV φ v cf : ℕ) : ℤ) ≤ W := by
    refine hWB _ ?_
    generalize 2 ^ sr2lake4WT lay = t at *
    omega
  have hpW : ((2 ^ sr2lake6SgV φ cf + sr2lake6SgV φ cf + 1 : ℕ) : ℤ) ≤ W := by
    refine hWB _ ?_
    generalize 2 ^ sr2lake6SgV φ cf = t' at *
    generalize 2 ^ sr2lake4WT lay = t at *
    omega
  have haW : ((sr2lake4Toff φ cf + sr2lake6ZV φ v cf : ℕ) : ℤ) ≤ W := by
    refine hWB _ ?_
    generalize 2 ^ sr2lake4WT lay = t at *
    omega
  have hTW : ((sr2lake4Toff φ cf : ℕ) : ℤ) ≤ W := hWT _ (by omega)
  have vZ := vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := E5) (k := 34)
    (y := sr2lake6ZV φ v cf) (by rw [show E5.length = 37 from rfl]; omega) rfl hzW
  have pw := Sr2lnkrexG.pow2 (vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := E5)
    (k := 35) (y := sr2lake6SgV φ cf) (by rw [show E5.length = 37 from rfl]; omega) rfl
    (le_trans (by exact_mod_cast le_trans (Nat.le_add_left (sr2lake6SgV φ cf)
      (2 ^ sr2lake6SgV φ cf)) (Nat.le_succ _)) hpW)) hpW
  have ad := add (vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := E5) (k := 33)
    (y := sr2lake4Toff φ cf) (by rw [show E5.length = 37 from rfl]; omega) rfl hTW) vZ haW
  have lt' := Sr2lnkrexG.lt (tp := 300) (tq := 300) vZ pw (fun _ => ad.mono (by omega))
    (fun _ => tT.mono (by omega))
  have hokle : sr2lake6OkV x24 x25 x26 x27 x30 x31 ≤ 1 := by
    unfold sr2lake6OkV; split_ifs <;> omega
  have fin := Sr2lnkrexG.eq (tp := 400 + 30 * sr2lake4WT lay) (tq := 300)
    (V5 36 (sr2lake6OkV x24 x25 x26 x27 x30 x31) (by omega) rfl (by omega))
    (Sr2lnkrexG.c (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := E5) (n := 1)
      (hW 1 (by omega))) (fun _ => lt'.mono (by omega)) (fun _ => tT.mono (by omega))
  refine (lett cE (lett tE (lett zE (lett rk (lett ok fin))))).mono ?_
  rw [Nat.max_def]; split_ifs <;> omega

end Sr2lnkrexG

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
# W16(a) affine kind RAM, wEdges: the callback rule (`ModSr2LayAffineKindRamEdEtH`)

Prefix `sr2lake6`. **`sr2lake6_etB`**: the callback body `sr2lake6EtB` at
`sr2lake6E0 … = [v', j, v, a, H, PB] ++ H[0..16]` has value `sr2lake4Et φ v' (π j) v a`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset Sr2lnkrexE

namespace Sr2lnkrexG

variable {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ}

/-- `lett` at a flat environment. -/
theorem sr2lake6_lett {env xs : List ℕ} {a b : Sr2lnkrexE} {x ta y tb : ℕ}
    (ha : Sr2lnkrexG W S PB D ν a (env ++ xs) x ta)
    (hb : Sr2lnkrexG W S PB D ν b (env ++ (xs ++ [x])) y tb) :
    Sr2lnkrexG W S PB D ν (Sr2lnkrexE.lett a b) (env ++ xs) y (ta + tb + 15) :=
  lett ha (by rw [List.append_assoc]; exact hb)

/-- A read `TAB[x]` from two levels (`ℓa` holds `TAB`, `ℓb` holds `x`). -/
theorem sr2lake6_rd2 {env : List ℕ} {ka kb A B y : ℕ} (hka : ka < env.length)
    (hkb : kb < env.length) (ea : env.getD ka 0 = A) (eb : env.getD kb 0 = B)
    (hAB : A + B < PB) (hPS : PB ≤ S) (hy : ν (A + B) = y) (hW : (S : ℤ) ≤ W)
    (hyW : (y : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν (Sr2lnkrexE.ld (Sr2lnkrexE.add (Sr2lnkrexE.v ka) (Sr2lnkrexE.v kb)))
      env y 65 := by
  have hWn : ∀ n : ℕ, n ≤ S → (n : ℤ) ≤ W := fun n hn => le_trans (by exact_mod_cast hn) hW
  have := sr2lake6_rd (D := D) (add (vat hka ea (hWn A (by omega))) (vat hkb eb (hWn B (by omega)))
    (hWn _ (by omega))) hAB hPS hy hyW
  exact this.mono (by omega)

/-- `x · y + z` from three levels. -/
theorem sr2lake6_mad {env : List ℕ} {kx ky kz X Y Z : ℕ} (hkx : kx < env.length)
    (hky : ky < env.length) (hkz : kz < env.length) (ex : env.getD kx 0 = X)
    (ey : env.getD ky 0 = Y) (ez : env.getD kz 0 = Z) (hW : (S : ℤ) ≤ W) (hXYZ : X * Y + Z ≤ S)
    (hX : X ≤ S) (hY : Y ≤ S) :
    Sr2lnkrexG W S PB D ν (Sr2lnkrexE.add (Sr2lnkrexE.mul (Sr2lnkrexE.v kx) (Sr2lnkrexE.v ky))
      (Sr2lnkrexE.v kz)) env (X * Y + Z) 85 := by
  have hWn : ∀ n : ℕ, n ≤ S → (n : ℤ) ≤ W := fun n hn =>
    le_trans (by exact_mod_cast hn) hW
  exact add (mul (vat hkx ex (hWn X (by omega))) (vat hky ey (hWn Y (by omega)))
    (hWn _ (by omega))) (vat hkz ez (hWn Z (by omega))) (hWn _ (by omega))

end Sr2lnkrexG

/-- **The etup value**: the index of the pair's tuple in the tuple list
(`= (sr2lagLab φ π v₀ j₀).etup (v', j, v, a)` with `a' = π j`). -/
def sr2lake6EtV {lay : Sr2lakLay} (φ : Sr2lakDig lay) (v' a' v a : ℕ) : ℕ :=
  (sr2lagTups φ).idxOf (sr2lagTbCode lay (sr2lagTbOfPair φ v' a' v a),
    sr2lagZOf φ (sr2lagTbOfPair φ v' a' v a) v)

theorem sr2lake6_dx {lay : Sr2lakLay} (φ : Sr2lakDig lay) (v' a' v a : ℕ) :
    (sr2lagTbOfPair φ v' a' v a).dx =
      ∑ i ∈ range lay.dX, (sr2lake6Dg (sr2lagCX φ (sr2lagU φ v a)) i + 17 -
        sr2lake6Dg (sr2lagCX φ (sr2lagU φ v' a')) i) % 17 * 17 ^ i := by
  unfold sr2lagTbOfPair
  simp only
  exact sr2lake6_codeV_sub' _ _ _ _ _ (fun i => by simp [sr2lake6Dg, i.isLt])
    (fun i => by simp [sr2lake6Dg, i.isLt])

theorem sr2lake6_dk {lay : Sr2lakLay} (φ : Sr2lakDig lay) (v' a' v a : ℕ) :
    (sr2lagTbOfPair φ v' a' v a).dk =
      ∑ i ∈ range lay.dZ, (sr2lake6Dg (sr2lagCK φ (sr2lagU φ v a) (sr2lagV φ v a)) i + 17 -
        sr2lake6Dg (sr2lagCK φ (sr2lagU φ v' a') (sr2lagV φ v' a')) i) % 17 * 17 ^ i := by
  unfold sr2lagTbOfPair
  simp only
  exact sr2lake6_codeV_sub' _ _ _ _ _ (fun i => by simp [sr2lake6Dg, i.isLt])
    (fun i => by simp [sr2lake6Dg, i.isLt])

theorem sr2lake6_okV (τ : Sr2lagTb) :
    sr2lake6OkV τ.lsD τ.ltD τ.lsR τ.ltR τ.dx τ.dk = (sr2lagTbOK τ).toNat := by
  unfold sr2lake6OkV sr2lagTbOK
  by_cases h1 : τ.lsD = τ.lsR <;> by_cases h2 : τ.ltD = τ.ltR <;> by_cases h3 : τ.dx = 0 <;>
    by_cases h4 : τ.dk = 0 <;> simp [h1, h2, h3, h4, beq_eq_decide]

theorem sr2lake6_etV_tl {lay : Sr2lakLay} (φ : Sr2lakDig lay) (v' a' v a : ℕ) :
    sr2lake6TlV φ v (sr2lagTbCode lay (sr2lagTbOfPair φ v' a' v a))
      (sr2lake6OkV (sr2lagTbOfPair φ v' a' v a).lsD (sr2lagTbOfPair φ v' a' v a).ltD
        (sr2lagTbOfPair φ v' a' v a).lsR (sr2lagTbOfPair φ v' a' v a).ltR
        (sr2lagTbOfPair φ v' a' v a).dx (sr2lagTbOfPair φ v' a' v a).dk) =
      sr2lake6EtV φ v' a' v a := by
  obtain ⟨h1, h2⟩ := sr2lal_tbOfPair_code φ v' a' v a
  set τb := sr2lagTbOfPair φ v' a' v a with hτb
  set cc := sr2lagTbCode lay τb with hcc
  unfold sr2lake6EtV
  rw [← hτb, ← hcc, sr2lake6_idxOf_gen φ h2, sr2lake6_okV]
  have hz : sr2lagZOf φ τb v = sr2lake6ZV φ v cc := by
    rw [← h1, sr2lake6_zOf]; rfl
  have hs : sr2lake4Sg φ cc = sr2lake6SgV φ cc := sr2lake6_sg φ cc
  have ho : sr2lake4Ok (lay := lay) cc = sr2lagTbOK τb := by
    show sr2lagTbOK (sr2lagTbOf lay cc) = _; rw [h1]
  rw [hz, hs, ho]
  unfold sr2lake6TlV
  cases sr2lagTbOK τb <;> simp

set_option maxHeartbeats 8000000 in
/-- **The callback body rule.** -/
theorem sr2lake6_etB {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ} {lay : Sr2lakLay} (φ : Sr2lakDig lay) {numR numJ nP : ℕ}
    (π : Fin numJ → Fin nP) {POOL RB LS LT CXP CKP REL TOFF H : ℕ}
    (I : Sr2lake6EtIn W S PB ν φ numR π POOL RB LS LT CXP CKP REL TOFF)
    (v' : Fin numR) (j : Fin numJ) (v : Fin numR) (a : Fin nP) :
    Sr2lnkrexG W S PB D ν sr2lake6EtB
      (sr2lake6E0 lay v'.val j.val v.val a.val H PB nP POOL RB LS LT CXP CKP REL TOFF)
      (sr2lake6EtV φ v'.val (π j).val v.val a.val) (sr2lake6EtT lay) := by
  have I0 := I
  obtain ⟨hpool, ⟨-, hLS, hLT⟩, hcx, hck, -, -, -, ePOOL, -, eLS, eLT, eCX, eCK, -, -, ePt, hPS,
    hSW⟩ := I0
  set E0 := sr2lake6E0 lay v'.val j.val v.val a.val H PB nP POOL RB LS LT CXP CKP REL TOFF
    with hE0
  obtain ⟨hlS, hlT, hpX, hpZ⟩ := sr2lake6_le_ntb lay
  have hBig : ∀ n : ℕ, n ≤ S + sr2lagNTb lay + 40 → (n : ℤ) ≤ W := by
    intro n hn
    have h' : n ≤ S + sr2lake6EtBig φ := by
      unfold sr2lake6EtBig
      generalize 2 ^ sr2lake4WT lay = t
      generalize 17 ^ lay.dX = t1 at *
      generalize 17 ^ lay.dZ = t2 at *
      omega
    exact le_trans (by exact_mod_cast h') hSW
  have hSW0 : (S : ℤ) ≤ W := hBig S (by omega)
  have hX : ((S + 17 ^ lay.dX + 40 : ℕ) : ℤ) ≤ W := hBig _ (by omega)
  have hZ : ((S + 17 ^ lay.dZ + 40 : ℕ) : ℤ) ≤ W := hBig _ (by omega)
  have hv' := v'.isLt
  have hj := j.isLt
  have hv := v.isLt
  have ha := a.isLt
  have ha' := (π j).isLt
  have hlS0 : sr2lagLabS lay (π j).val < lay.labS := Nat.mod_lt _ (sr2lalb_labS_pos lay)
  have hlS1 : sr2lagLabS lay a.val < lay.labS := Nat.mod_lt _ (sr2lalb_labS_pos lay)
  have hlT0 : sr2lagLabT lay v'.val < lay.labT := Nat.mod_lt _ (sr2lalb_labT_pos lay)
  have hlT1 : sr2lagLabT lay v.val < lay.labT := Nat.mod_lt _ (sr2lalb_labT_pos lay)
  have hpD := sr2lake6_idx hv' ha'
  have hpR := sr2lake6_idx hv ha
  have hnR : numR ≤ numR * nP := Nat.le_mul_of_pos_right _ (by omega)
  -- the reads
  have r1 : Sr2lnkrexG W S PB D ν (Sr2lnkrexE.ld (Sr2lnkrexE.add (Sr2lnkrexE.v 15) (Sr2lnkrexE.v 1))) E0 (π j).val 65 :=
    Sr2lnkrexG.sr2lake6_rd2 (A := POOL) (B := j.val) (by simp [hE0, sr2lake6E0_length]) (by simp [hE0, sr2lake6E0_length])
      rfl rfl (by omega) hPS (hpool j) hSW0 (hBig _ (by omega))
  have r2 : Sr2lnkrexG W S PB D ν (Sr2lnkrexE.ld (Sr2lnkrexE.add (Sr2lnkrexE.v 17) (Sr2lnkrexE.v 23))) (E0 ++ [(π j).val])
      (sr2lagLabS lay (π j).val) 65 :=
    Sr2lnkrexG.sr2lake6_rd2 (A := LS) (B := (π j).val) (by simp [hE0, sr2lake6E0_length])
      (by simp [hE0, sr2lake6E0_length]) rfl rfl (by omega) hPS (hLS _ ha') hSW0 (hBig _ (by omega))
  have r3 : Sr2lnkrexG W S PB D ν (Sr2lnkrexE.ld (Sr2lnkrexE.add (Sr2lnkrexE.v 18) (Sr2lnkrexE.v 0)))
      (E0 ++ [(π j).val, sr2lagLabS lay (π j).val]) (sr2lagLabT lay v'.val) 65 :=
    Sr2lnkrexG.sr2lake6_rd2 (A := LT) (B := v'.val) (by simp [hE0, sr2lake6E0_length])
      (by simp [hE0, sr2lake6E0_length]) rfl rfl (by omega) hPS (hLT _ hv') hSW0 (hBig _ (by omega))
  have r4 : Sr2lnkrexG W S PB D ν (Sr2lnkrexE.ld (Sr2lnkrexE.add (Sr2lnkrexE.v 17) (Sr2lnkrexE.v 3)))
      (E0 ++ [(π j).val, sr2lagLabS lay (π j).val, sr2lagLabT lay v'.val])
      (sr2lagLabS lay a.val) 65 :=
    Sr2lnkrexG.sr2lake6_rd2 (A := LS) (B := a.val) (by simp [hE0, sr2lake6E0_length])
      (by simp [hE0, sr2lake6E0_length]) rfl rfl (by omega) hPS (hLS _ ha) hSW0 (hBig _ (by omega))
  have r5 : Sr2lnkrexG W S PB D ν (Sr2lnkrexE.ld (Sr2lnkrexE.add (Sr2lnkrexE.v 18) (Sr2lnkrexE.v 2)))
      (E0 ++ [(π j).val, sr2lagLabS lay (π j).val, sr2lagLabT lay v'.val, sr2lagLabS lay a.val])
      (sr2lagLabT lay v.val) 65 :=
    Sr2lnkrexG.sr2lake6_rd2 (A := LT) (B := v.val) (by simp [hE0, sr2lake6E0_length])
      (by simp [hE0, sr2lake6E0_length]) rfl rfl (by omega) hPS (hLT _ hv) hSW0 (hBig _ (by omega))
  have hnPS : v'.val * nP + nP ≤ S := by
    have : (v'.val + 1) * nP ≤ numR * nP := Nat.mul_le_mul_right _ hv'
    rw [Nat.add_mul, Nat.one_mul] at this; omega
  have hnPS' : v.val * nP + nP ≤ S := by
    have : (v.val + 1) * nP ≤ numR * nP := Nat.mul_le_mul_right _ hv
    rw [Nat.add_mul, Nat.one_mul] at this; omega
  have r6 : Sr2lnkrexG W S PB D ν (Sr2lnkrexE.add (Sr2lnkrexE.mul (Sr2lnkrexE.v 0) (Sr2lnkrexE.v 6)) (Sr2lnkrexE.v 23))
      (E0 ++ [(π j).val, sr2lagLabS lay (π j).val, sr2lagLabT lay v'.val, sr2lagLabS lay a.val,
        sr2lagLabT lay v.val]) (v'.val * nP + (π j).val) 85 :=
    Sr2lnkrexG.sr2lake6_mad (by simp [hE0, sr2lake6E0_length]) (by simp [hE0, sr2lake6E0_length])
      (by simp [hE0, sr2lake6E0_length]) rfl rfl rfl hSW0 (by omega) (by omega) (by omega)
  have r7 : Sr2lnkrexG W S PB D ν (Sr2lnkrexE.add (Sr2lnkrexE.mul (Sr2lnkrexE.v 2) (Sr2lnkrexE.v 6)) (Sr2lnkrexE.v 3))
      (E0 ++ [(π j).val, sr2lagLabS lay (π j).val, sr2lagLabT lay v'.val, sr2lagLabS lay a.val,
        sr2lagLabT lay v.val, v'.val * nP + (π j).val]) (v.val * nP + a.val) 85 :=
    Sr2lnkrexG.sr2lake6_mad (by simp [hE0, sr2lake6E0_length]) (by simp [hE0, sr2lake6E0_length])
      (by simp [hE0, sr2lake6E0_length]) rfl rfl rfl hSW0 (by omega) (by omega) (by omega)
  have r8 : Sr2lnkrexG W S PB D ν (sr2lake6DdE 30 19 29 28 9) (E0 ++ [(π j).val, sr2lagLabS lay (π j).val, sr2lagLabT lay v'.val, sr2lagLabS lay a.val, sr2lagLabT lay v.val, v'.val * nP + (π j).val, v.val * nP + a.val]) (∑ i ∈ range lay.dX, (sr2lake6Dg (sr2lagCX φ (sr2lagU φ v.val a.val)) i + 17 - sr2lake6Dg (sr2lagCX φ (sr2lagU φ v'.val (π j).val)) i) % 17 * 17 ^ i)
      (sr2lake6DdT lay.dX) :=
    Sr2lnkrexG.sr2lake6_ddE (sr2lake6Dg (sr2lagCX φ (sr2lagU φ v.val a.val)))
      (sr2lake6Dg (sr2lagCX φ (sr2lagU φ v'.val (π j).val))) (T := CXP) (r := v.val * nP + a.val)
      (q := v'.val * nP + (π j).val) (dd := lay.dX) (by simp [hE0, sr2lake6E0_length])
      (by omega) (by omega) (by omega) (by omega) rfl rfl rfl rfl
      (fun i hi => ⟨by rw [hcx v a ⟨i, hi⟩]; simp [sr2lake6Dg, hi], sr2lake6Dg_lt _ _, by
        have := sr2lake6_idx hpR hi; omega⟩)
      (fun i hi => ⟨by rw [hcx v' (π j) ⟨i, hi⟩]; simp [sr2lake6Dg, hi], sr2lake6Dg_lt _ _, by
        have := sr2lake6_idx hpD hi; omega⟩) hPS hX
  have r9 : Sr2lnkrexG W S PB D ν (sr2lake6DdE 31 20 29 28 10)
      (E0 ++ [(π j).val, sr2lagLabS lay (π j).val, sr2lagLabT lay v'.val, sr2lagLabS lay a.val, sr2lagLabT lay v.val, v'.val * nP + (π j).val, v.val * nP + a.val, (∑ i ∈ range lay.dX, (sr2lake6Dg (sr2lagCX φ (sr2lagU φ v.val a.val)) i + 17 - sr2lake6Dg (sr2lagCX φ (sr2lagU φ v'.val (π j).val)) i) % 17 * 17 ^ i)]) (∑ i ∈ range lay.dZ, (sr2lake6Dg (sr2lagCK φ (sr2lagU φ v.val a.val) (sr2lagV φ v.val a.val)) i + 17 - sr2lake6Dg (sr2lagCK φ (sr2lagU φ v'.val (π j).val) (sr2lagV φ v'.val (π j).val)) i) % 17 * 17 ^ i) (sr2lake6DdT lay.dZ) :=
    Sr2lnkrexG.sr2lake6_ddE
      (sr2lake6Dg (sr2lagCK φ (sr2lagU φ v.val a.val) (sr2lagV φ v.val a.val)))
      (sr2lake6Dg (sr2lagCK φ (sr2lagU φ v'.val (π j).val) (sr2lagV φ v'.val (π j).val)))
      (T := CKP) (r := v.val * nP + a.val) (q := v'.val * nP + (π j).val) (dd := lay.dZ)
      (by simp [hE0, sr2lake6E0_length])
      (by omega) (by omega) (by omega) (by omega) rfl rfl rfl rfl
      (fun i hi => ⟨by rw [hck v a ⟨i, hi⟩]; simp [sr2lake6Dg, hi], sr2lake6Dg_lt _ _, by
        have := sr2lake6_idx hpR hi; omega⟩)
      (fun i hi => ⟨by rw [hck v' (π j) ⟨i, hi⟩]; simp [sr2lake6Dg, hi], sr2lake6Dg_lt _ _, by
        have := sr2lake6_idx hpD hi; omega⟩) hPS hZ
  have hc := sr2lake6_code φ v'.val (π j).val v.val a.val
  have hclt := (sr2lal_tbOfPair_code φ v'.val (π j).val v.val a.val).2
  rw [hc] at hclt
  have tl := Sr2lnkrexG.sr2lake6_etTail (D := D) (H := H) (v' := v'.val) (j := j.val) (a := a.val) φ π I hv
    ((π j).val) (sr2lagLabS lay (π j).val) (sr2lagLabT lay v'.val) (sr2lagLabS lay a.val) (sr2lagLabT lay v.val) (v'.val * nP + (π j).val) (v.val * nP + a.val)
    (∑ i ∈ range lay.dX, (sr2lake6Dg (sr2lagCX φ (sr2lagU φ v.val a.val)) i + 17 - sr2lake6Dg (sr2lagCX φ (sr2lagU φ v'.val (π j).val)) i) % 17 * 17 ^ i) (∑ i ∈ range lay.dZ, (sr2lake6Dg (sr2lagCK φ (sr2lagU φ v.val a.val) (sr2lagV φ v.val a.val)) i + 17 - sr2lake6Dg (sr2lagCK φ (sr2lagU φ v'.val (π j).val) (sr2lagV φ v'.val (π j).val)) i) % 17 * 17 ^ i) hclt
  have s9 := Sr2lnkrexG.sr2lake6_lett r9 tl
  have s8 := Sr2lnkrexG.sr2lake6_lett r8 s9
  have s7 := Sr2lnkrexG.sr2lake6_lett r7 s8
  have s6 := Sr2lnkrexG.sr2lake6_lett r6 s7
  have s5 := Sr2lnkrexG.sr2lake6_lett r5 s6
  have s4 := Sr2lnkrexG.sr2lake6_lett r4 s5
  have s3 := Sr2lnkrexG.sr2lake6_lett r3 s4
  have s2 := Sr2lnkrexG.sr2lake6_lett r2 s3
  have s1 := Sr2lnkrexG.lett r1 s2
  rw [← sr2lake6_etV_tl, sr2lake6_dx, sr2lake6_dk, hc]
  refine s1.mono ?_
  unfold sr2lake6EtT
  omega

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
# W16(a) affine kind RAM, wEdges: the etup callback as a procedure (`ModSr2LayAffineKindRamEdCb`)

Prefix `sr2lake6`. The callback `sr2lnkrexBody 6 5 iDiv iPow iLog sr2lake6EtE` at the arguments
`[v', j, v, a, H, PB]` (header `sr2lake6Hd` at `H`, tables `Sr2lake6EtIn` below `PB`, the
expression block at `PB`) returns `sr2lake6EtV φ v' (π j) v a` (the tuple index of the pair) and keeps every cell below `PB`
(**`sr2lake6_cb`**).
-/

namespace APSPResearch.Modular.SharedRows

open Finset Sr2lnkrexE Light

/-- The block size of the callback. -/
def sr2lake6EtD : ℕ := 6 + sr2lnkrexDep sr2lake6EtE

/-- The time of the callback procedure. -/
def sr2lake6CbT (lay : Sr2lakLay) : ℕ := sr2lake6EtT lay + 80 * 17 + 70

/-- `Sr2lake6EtIn` only reads below `PB`. -/
theorem Sr2lake6EtIn.congr {W : ℤ} {S PB : ℕ} {μ ν : ℕ → ℤ} {lay : Sr2lakLay}
    {φ : Sr2lakDig lay} {numR numJ nP : ℕ} {π : Fin numJ → Fin nP}
    {POOL RB LS LT CXP CKP REL TOFF : ℕ}
    (I : Sr2lake6EtIn W S PB μ φ numR π POOL RB LS LT CXP CKP REL TOFF)
    (h : ∀ a < PB, ν a = μ a) : Sr2lake6EtIn W S PB ν φ numR π POOL RB LS LT CXP CKP REL TOFF := by
  obtain ⟨hpool, ⟨hRB, hLS, hLT⟩, hcx, hck, ⟨hrel, hgt⟩, htoff, hrelW, ePOOL, eRB, eLS, eLT, eCX,
    eCK, eREL, eTOFF, ePt, hPS, hSW⟩ := I
  unfold sr2lake4RelEnd at eREL
  refine ⟨fun j => ?_, ⟨fun v hv k hk => ?_, fun a ha => ?_, fun v hv => ?_⟩, fun v a i => ?_,
    fun v a i => ?_, ⟨fun c hc k hk => ?_, fun k hk => ?_⟩, fun c hc => ?_, hrelW, ePOOL, eRB, eLS,
    eLT, eCX, eCK, (by unfold sr2lake4RelEnd; omega), eTOFF, ePt, hPS, hSW⟩
  · rw [h _ (by have := j.isLt; omega)]; exact hpool j
  · rw [h _ (by have := sr2lake6_idx hv hk; omega)]; exact hRB v hv k hk
  · rw [h _ (by omega)]; exact hLS a ha
  · rw [h _ (by omega)]; exact hLT v hv
  · have := sr2lake6_idx (sr2lake6_idx v.isLt a.isLt) i.isLt
    rw [h _ (by omega)]; exact hcx v a i
  · have := sr2lake6_idx (sr2lake6_idx v.isLt a.isLt) i.isLt
    rw [h _ (by omega)]; exact hck v a i
  · rw [h _ (by have := sr2lake6_idx hc hk; omega)]; exact hrel c hc k hk
  · rw [h _ (by omega)]; exact hgt k hk
  · rw [h _ (by omega)]; exact htoff c hc

set_option maxHeartbeats 4000000 in
/-- **The callback expression** (header prefix included). -/
theorem Sr2lnkrexG.sr2lake6_etE {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ} {lay : Sr2lakLay}
    (φ : Sr2lakDig lay) {numR numJ nP : ℕ} (π : Fin numJ → Fin nP)
    {POOL RB LS LT CXP CKP REL TOFF H : ℕ}
    (I : Sr2lake6EtIn W S PB ν φ numR π POOL RB LS LT CXP CKP REL TOFF)
    (hHd : ∀ s < 17, ν (H + s) =
      ((sr2lake6Hd lay numR nP POOL RB LS LT CXP CKP REL TOFF).getD s 0 : ℤ))
    (hH : H + 17 ≤ PB) (v' : Fin numR) (j : Fin numJ) (v : Fin numR) (a : Fin nP) :
    Sr2lnkrexG W S PB D ν sr2lake6EtE [v'.val, j.val, v.val, a.val, H, PB]
      (sr2lake6EtV φ v'.val (π j).val v.val a.val) (sr2lake6EtT lay + 80 * 17) := by
  have I0 := I
  obtain ⟨-, -, -, -, -, -, -, ePOOL, eRB, eLS, eLT, eCX, eCK, eREL, eTOFF, ePt, hPS, hSW⟩ := I0
  unfold sr2lake4RelEnd at eREL
  obtain ⟨hlS, hlT, hpX, hpZ⟩ := sr2lake6_le_ntb lay
  have hBig : ∀ n : ℕ, n ≤ S + sr2lagNTb lay + 2 ^ sr2lake4WT lay → (n : ℤ) ≤ W := by
    intro n hn
    have h' : n ≤ S + sr2lake6EtBig φ := by
      unfold sr2lake6EtBig
      clear hSW
      generalize 2 ^ sr2lake4WT lay = t at *
      generalize 17 ^ lay.dX = t1 at *
      generalize 17 ^ lay.dZ = t2 at *
      omega
    exact le_trans (by exact_mod_cast h') hSW
  have hWT : sr2lake4WT lay < 2 ^ sr2lake4WT lay := Nat.lt_two_pow_self
  have hdX : lay.dX < 17 ^ lay.dX := Nat.lt_pow_self (by norm_num)
  have hdZ : lay.dZ < 17 ^ lay.dZ := Nat.lt_pow_self (by norm_num)
  have hnP : nP ≤ PB := by
    have := Nat.le_mul_of_pos_left nP (show 0 < numR by have := v.isLt; omega); omega
  have hFT : lay.FT ≤ sr2lake4WT lay := by unfold sr2lake4WT; omega
  have hpre := Sr2lnkrexG.pre (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (kH := 4) (H := H)
    (fun s => (sr2lake6Hd lay numR nP POOL RB LS LT CXP CKP REL TOFF).getD s 0)
    (b := sr2lake6EtB) (hBig S (by omega)) 17 0 [v'.val, j.val, v.val, a.val, H, PB] (by simp)
    rfl (by omega) (fun s hs => ⟨by simpa using hHd s hs, Or.inl (by omega), ?_⟩)
    (sr2lake6_etB (D := D) (H := H) φ π I v' j v a)
  · exact hpre
  · rw [Nat.zero_add]
    refine hBig _ ?_
    interval_cases s <;>
      simp only [sr2lake6Hd, List.getD_cons_succ, List.getD_cons_zero] <;> omega

set_option maxHeartbeats 4000000 in
/-- **The etup callback as a procedure.** At `[v', j, v, a, H, PB]` (header at `H`, tables below
`PB`, block `PB .. PB + sr2lake6EtD` in the space) it returns `sr2lake6EtV φ v' (π j) v a` (the tuple index of the pair) and keeps
every cell below `PB`. -/
theorem sr2lake6_cb {lim : Limits} {P : Program} {dp p iDiv iPow iLog : ℕ}
    (hp : P[p]? = some (sr2lnkrexBody 6 5 iDiv iPow iLog sr2lake6EtE))
    (hdiv : P[iDiv]? = some srDivNatBody) (hpow : P[iPow]? = some paPow2Body)
    (hlog : P[iLog]? = some srLog2Body) {lay : Sr2lakLay} (φ : Sr2lakDig lay)
    {numR numJ nP : ℕ} (π : Fin numJ → Fin nP) {POOL RB LS LT CXP CKP REL TOFF H PB : ℕ}
    {μ : ℕ → ℤ}
    (I : Sr2lake6EtIn lim.word lim.space PB μ φ numR π POOL RB LS LT CXP CKP REL TOFF)
    (hHd : ∀ s < 17, μ (H + s) =
      ((sr2lake6Hd lay numR nP POOL RB LS LT CXP CKP REL TOFF).getD s 0 : ℤ))
    (hH : H + 17 ≤ PB) (hsp : PB + sr2lake6EtD ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word)
    (hd : dp < lim.depth) (v' : Fin numR) (j : Fin numJ) (v : Fin numR) (a : Fin nP) :
    Meets lim P p dp [(v'.val : ℤ), (j.val : ℤ), (v.val : ℤ), (a.val : ℤ), (H : ℤ), (PB : ℤ)] μ
      (sr2lake6CbT lay)
      (fun r μ' => r = (sr2lake6EtV φ v'.val (π j).val v.val a.val : ℤ) ∧ ∀ a < PB, μ' a = μ a) := by
  set args : List ℤ := [(v'.val : ℤ), (j.val : ℤ), (v.val : ℤ), (a.val : ℤ), (H : ℤ), (PB : ℤ)]
    with hargs
  have hin : ∀ x < PB, sr2lnkrtEdIn PB args μ x = μ x := fun x hx => sr2lnkrtEd_in_out (Or.inl hx)
  have I' := I.congr (ν := sr2lnkrtEdIn PB args μ) hin
  have hG := Sr2lnkrexG.sr2lake6_etE (D := sr2lake6EtD) φ π I'
    (fun s hs => by rw [hin _ (by omega)]; exact hHd s hs) hH v' j v a
  have henv : args.map Int.toNat = [v'.val, j.val, v.val, a.val, H, PB] := by simp [hargs]
  have hcall := sr2lnkrex_meets (lim := lim) (P := P) (dp := dp) (p := p) (na := 6) (pb := 5)
    (PB := PB) (D := sr2lake6EtD) (e := sr2lake6EtE) (args := args) (μ := μ) hp hdiv hpow hlog
    rfl (by omega) (by simp [hargs]) (by unfold sr2lake6EtD; omega) hsp hsw hd
    (by
      intro x hx
      simp only [hargs, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> positivity)
    (by rw [henv]; exact hG.2.1)
  rw [henv, hG.1] at hcall
  have hT := hG.2.2
  exact hcall.mono (by unfold sr2lake6CbT; omega) (fun _ _ h => h)

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# W16(a) affine kind RAM, E0: the contracts of the pe consumer (`ModSr2LayAffineKindRamE0Stubs`)

Prefix `sr2lake0`. The pe procedure (`Sr2lkrwParts.pe`) of the affine kind computes

  `pe pre = ⌊8 Σ_i n_i / d_i⌋` over the 5 tests `[cls0, cls1, X, K, PI]` (`sr2lagPe_eq`,
  `sr2laktrT`, `sr2lateTests`):
  * `n_c = A_c · 2^{z⁻_p}`, `d_c = CDen_p · 8 · 4 · labS · labT · c_p · 2^{Dc_p} · 2^{z⁺_p}`
    (`p = 0, 1`; `A_c = sr2lakqValC L n p …`, `CDen_p = sr2lakqCDen lay (sr2laktrU L p) (max 1 μtot)`,
    `c_p = if p = 0 then 4 else 2`, `Dc_p = ⌈sr2lbqDc (sr2lbqK L n sr2laktrCm) (sr2laktrG L p) (sr2lakBw L n)⌉₊`,
    `θ_p = sr2latbTh lay 8 (sr2laktrBq …)`, `sr2laktrBq = c_p 2^{Dc_p} 2^{z⁺_p − z⁻_p}`);
  * `n_X = A_X`, `d_X = XDen`; `n_K = A_K`, `d_K = KDen`; `n_PI = A_PI`, `d_PI = IDen`
    (`A_i = sr2lakqVal* …`, the integer numerators of `ModSr2LayAffineKindRamQ`).
  Compute `P = Σ_i n_i Π_{j≠i} d_j` and `Q = Π_j d_j`, then `⌊8P/Q⌋` with `a1sKQ_meets` (ModA1sKQ;
  `srDivNat` is linear in the quotient).

Time. Every piece is bounded by `C · (NTb + Isz + 1) · Sz^K` (`sr2lake0Isz`: the instance
size bound from `Sr2SizeEta`; (L) and the tests have no `Isz` term). **Open cost question (main):**
the mass table is rebuilt in every pe call. `Sr2lvkpRam.cost` charges `nd · rad · Tpe`, so the
`Isz` term must fit that budget, or the table must be passed another way.
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

/-! ## 1. (Z) The param block with the dyadic exponents -/

/-- `z⁺_p = ⌈x_p (ℓ + 1)⌉₊` (`ℓ = log₂ N`). -/
noncomputable def sr2lake0Zp (L : Sr2LaySpec) (n : ℕ) (η : ℚ) (N : ℕ) (es : List ℕ) (p : ℕ) : ℕ :=
  ⌈sr2laktrX L n η N es p * ((Nat.log2 N : ℚ) + 1)⌉₊

/-- `z⁻_p = ⌊−x_p ℓ⌋₊`. -/
noncomputable def sr2lake0Zm (L : Sr2LaySpec) (n : ℕ) (η : ℚ) (N : ℕ) (es : List ℕ) (p : ℕ) : ℕ :=
  ⌊-sr2laktrX L n η N es p * (Nat.log2 N : ℚ)⌋₊

theorem sr2lake0_Z_eq (L : Sr2LaySpec) (n : ℕ) (η : ℚ) (N : ℕ) (es : List ℕ) (p : ℕ) :
    sr2laktrZ (sr2laktrX L n η N es p) N =
      (sr2lake0Zp L n η N es p : ℤ) - (sr2lake0Zm L n η N es p : ℤ) := rfl

/-- The four exponents `[z⁺₀, z⁻₀, z⁺₁, z⁻₁]`. -/
noncomputable def sr2lake0Z (L : Sr2LaySpec) (n : ℕ) (η : ℚ) (N : ℕ) (es : List ℕ) : List ℤ :=
  [(sr2lake0Zp L n η N es 0 : ℤ), (sr2lake0Zm L n η N es 0 : ℤ), (sr2lake0Zp L n η N es 1 : ℤ),
    (sr2lake0Zm L n η N es 1 : ℤ)]

/-- **The affine param block**: the block of `ModSr2LayAffineKindRamPp` and the exponents. -/
noncomputable def sr2lake0Par (L : Sr2LaySpec) (n : ℕ) (η : ℚ) (N : ℕ) (es : List ℕ) : List ℤ :=
  sr2lakrvPar L n η N es ++ sr2lake0Z L n η N es

/-- Its length. -/
def sr2lake0Np (L : Sr2LaySpec) : ℕ := sr2lakrmNp L.nb + 4

theorem sr2lake0Par_length (L : Sr2LaySpec) (n : ℕ) (η : ℚ) (N : ℕ) (es : List ℕ) :
    (sr2lake0Par L n η N es).length = sr2lake0Np L := by
  simp [sr2lake0Par, sr2lake0Z, sr2lake0Np, sr2lakrv_par_length]

/-! ## 2. Contracts -/

/-- The instance size bound (`Sr2SizeEta`): `numR · numJ + capA + capB` bounds. -/
noncomputable def sr2lake0Isz (S : Sr2NodeSpec) (η : ℚ) (N : ℕ) (es : List ℕ) : ℕ :=
  srExpSizeExact N ((S.st (es.map (srExchRate N))).R + η) *
      srExpSizeExact N ((S.st (es.map (srExchRate N))).B - (S.st (es.map (srExchRate N))).G + η) +
    srExpSizeExact N ((S.st (es.map (srExchRate N))).A + η) +
    srExpSizeExact N ((S.st (es.map (srExchRate N))).B + η)

/-- **(L) The layout-record writer.** Args `[PARB + 4, LAY, SC]` (the block counts `ns_j` at
`PARB + 4 + j`); writes the record at `LAY`, scratch from `SC`, keeps every cell below `LAY`. -/
structure Sr2lake0LayW (S : Sr2NodeSpec) (L : Sr2LaySpec) (n : ℕ) where
  code : ℚ → ℕ → List Stmt
  T : ℚ → ℕ → List ℕ → ℕ
  need : ℚ → List ℕ → Need
  hneed : ∀ η : ℚ, 0 < η → PolyNeedN (need η)
  C : ℕ
  K : ℕ
  hT : ∀ (η : ℚ) (N : ℕ) (es : List ℕ), 0 < η → S.dom (es.map (srExchRate N)) →
    T η N es ≤ C * (sr2lagNTb (sr2lakLay L n η N es) + 1) * sr2lakqSz (sr2lakLay L n η N es) ^ K
  meets : ∀ (η : ℚ) (P : Program) (base : ℕ),
    (∀ j < (code η base).length, P[base + j]? = (code η base)[j]?) →
    ∀ (lim : Limits) (dp N : ℕ) (es : List ℕ) (μ : ℕ → ℤ) (PARB LAY SC : ℕ),
      0 < η → S.dom (es.map (srExchRate N)) →
      Seg μ PARB (sr2lakrvPar L n η N es) → PARB + sr2lakrmNp L.nb ≤ LAY →
      LAY + (sr2lakqLay (sr2lakLay L n η N es)).length ≤ SC →
      (need η [N]).Ok lim SC dp →
      Meets lim P base dp [((PARB + 4 : ℕ) : ℤ), (LAY : ℤ), (SC : ℤ)] μ (T η N es)
        (fun _ μ' => Seg μ' LAY (sr2lakqLay (sr2lakLay L n η N es)) ∧ ∀ a < LAY, μ' a = μ a)

/-- **(M) The mass-table writer.** Args `sr2lcArgs ++ [LAY, MT]` (the layout record at `LAY`);
writes `sr2lakqMass` at `MT`, scratch above it, keeps every cell below `MT`. -/
structure Sr2lake0Mass (S : Sr2NodeSpec) (L : Sr2LaySpec) (n : ℕ) where
  code : ℚ → ℕ → List Stmt
  T : ℚ → ℕ → List ℕ → ℕ
  need : ℚ → List ℕ → Need
  hneed : ∀ η : ℚ, 0 < η → PolyNeedN (need η)
  C : ℕ
  K : ℕ
  hT : ∀ (η : ℚ) (N : ℕ) (es : List ℕ), 0 < η → S.dom (es.map (srExchRate N)) →
    T η N es ≤ C * (sr2lagNTb (sr2lakLay L n η N es) + sr2lake0Isz S η N es + 1) *
      sr2lakqSz (sr2lakLay L n η N es) ^ K
  meets : ∀ (η : ℚ) (P : Program) (base : ℕ),
    (∀ j < (code η base).length, P[base + j]? = (code η base)[j]?) →
    ∀ (lim : Limits) (dp N : ℕ) (es : List ℕ) (numR numI numJ w nP : ℕ)
      (inst : SrListInst numR numI numJ w) (μ : ℕ → ℤ) (csr : SrListCsr inst μ)
      (π : Fin numJ → Fin nP) (POOL SLOTS LAY MT : ℕ),
      0 < η → Sr2lcPre S η N es inst μ csr lim π POOL SLOTS MT →
      Seg μ LAY (sr2lakqLay (sr2lakLay L n η N es)) →
      LAY + (sr2lakqLay (sr2lakLay L n η N es)).length ≤ MT →
      (need η (sr2lkrwPs N numR numI numJ w)).Ok lim MT dp →
      Meets lim P base dp (sr2lcArgs csr N nP POOL SLOTS ++ [(LAY : ℤ), (MT : ℤ)]) μ (T η N es)
        (fun _ μ' => Seg μ' MT (sr2lakqMass (sr2lakLay L n η N es) inst π) ∧
          ∀ a < MT, μ' a = μ a)

/-- **(D+F) The pe procedure**, in the shape of `Sr2lkrwParts.pe` (param block at `PARB ≥ BASE`,
scratch from `PARB + np`). -/
structure Sr2lake0Pe (S : Sr2NodeSpec) (L : Sr2LaySpec) (n : ℕ) where
  code : ℚ → ℕ → List Stmt
  T : ℚ → ℕ → List ℕ → ℕ
  need : ℚ → List ℕ → Need
  hneed : ∀ η : ℚ, 0 < η → PolyNeedN (need η)
  C : ℕ
  K : ℕ
  hT : ∀ (η : ℚ) (N : ℕ) (es : List ℕ), 0 < η → η ≤ sr2lakEmax L →
    S.dom (es.map (srExchRate N)) →
    T η N es ≤ C * (sr2lagNTb (sr2lakLay L n η N es) + sr2lake0Isz S η N es + 1) *
      sr2lakqSz (sr2lakLay L n η N es) ^ K
  meets : ∀ (η : ℚ) (P : Program) (base : ℕ),
    (∀ j < (code η base).length, P[base + j]? = (code η base)[j]?) →
    ∀ (lim : Limits) (dp N : ℕ) (es : List ℕ) (numR numI numJ w nP : ℕ)
      (inst : SrListInst numR numI numJ w) (μ : ℕ → ℤ) (csr : SrListCsr inst μ)
      (π : Fin numJ → Fin nP) (POOL SLOTS FR BASE PARB : ℕ) (pre : List ℕ),
      0 < η → η ≤ sr2lakEmax L → Sr2lcPre S η N es inst μ csr lim π POOL SLOTS BASE →
      pre.length ≤ (sr2lakFam (sr2lagGeoMap (sr2laktrRc S L n)) η N es inst π
        (Sr2lcRd.ofCsr csr)).nd →
      (∀ x ∈ pre, x < (sr2lakFam (sr2lagGeoMap (sr2laktrRc S L n)) η N es inst π
        (Sr2lcRd.ofCsr csr)).rad) →
      Sr2lcDigitsAt μ FR pre →
      FR + (sr2lakFam (sr2lagGeoMap (sr2laktrRc S L n)) η N es inst π (Sr2lcRd.ofCsr csr)).nd ≤
        BASE →
      BASE ≤ PARB → Seg μ PARB (sr2lake0Par L n η N es) →
      (need η (sr2lkrwPs N numR numI numJ w)).Ok lim (PARB + sr2lake0Np L) dp →
      Meets lim P base dp
        (sr2lcArgs csr N nP POOL SLOTS ++ [(pre.length : ℤ), (FR : ℤ), (BASE : ℤ)] ++
          es.map (fun e : ℕ => (e : ℤ)) ++ [(PARB : ℤ)]) μ (T η N es)
        (fun res μ' => res = ((sr2lakFam (sr2lagGeoMap (sr2laktrRc S L n)) η N es inst π
            (Sr2lcRd.ofCsr csr)).pe pre : ℤ) ∧ ∀ a < BASE, μ' a = μ a)

section Stubs

variable (S : Sr2NodeSpec) (L : Sr2LaySpec)

set_option linter.unusedVariables false in
def sr2lake0_layw.stmt (hk : L.kind = .affine) (hL : Sr2LaySpecOK S L) (hset : Sr2StepSetup S L)
    {m : ℕ} (har : Sr2Arity S m) (hlam : Sr2LamImpl S L m) (hbd : Sr2DomBd S) (_ :
    ∃ n0, ∀ n ≥ n0, Sr2lakBig L n → Nonempty (Sr2lake0LayW S L n)) :
    Prop := True

set_option linter.unusedVariables false in
def sr2lake0_mass.stmt (hk : L.kind = .affine) (hL : Sr2LaySpecOK S L) (hset : Sr2StepSetup S L)
    {m : ℕ} (har : Sr2Arity S m) (hlam : Sr2LamImpl S L m) (hbd : Sr2DomBd S) (_ :
    ∃ n0, ∀ n ≥ n0, Sr2lakBig L n → Nonempty (Sr2lake0Mass S L n)) :
    Prop := True

set_option linter.unusedVariables false in
def sr2lake0_pe.stmt (hk : L.kind = .affine) (hL : Sr2LaySpecOK S L) (hset : Sr2StepSetup S L)
    {m : ℕ} (har : Sr2Arity S m) (hlam : Sr2LamImpl S L m) (hbd : Sr2DomBd S) (n : ℕ)
    (hbig : Sr2lakBig L n) (hbw : (8 : ℚ) ≤ sr2lakBw L n * sr2LSlack)
    (QC : ∀ p < 2, Sr2lakqProc S L n (sr2lakqValC L n p))
    (QX : Sr2lakqProc S L n (sr2lakqValX L n)) (QK : Sr2lakqProc S L n (sr2lakqValK L n))
    (QI : Sr2lakqProc S L n (sr2lakqValI L n))
    (QL : Sr2lake0LayW S L n) (QM : Sr2lake0Mass S L n) (_ :
    Nonempty (Sr2lake0Pe S L n)) :
    Prop := True

end Stubs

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
# W16(a) affine kind, piece C sizes: the outer-bin count `nOut` (`ModSr2LayAffineKindRecipeSzTupOut`)

Prefix `sr2lakzx`. At good digits (`Sr2lakaGoodX`) the frame's outer-bin count
`nOut = max 1 (NInvS · #RepsX)`, `NInvS = 2^US (nP / srcW + 1)`, satisfies
* `sr2lakzx_nOut_raw`: `nOut · 17^dX ≤ 2 · NInvS · 2^{17 mF}` (the raw form, for the price);
* `sr2lakzx_nOut_le`: `nOut ≤ 2 (nP · 2^{FT} + 2^{US + FS + FT})` (`17 mF = FS + FT`, `2^{US+FS} ≤ srcW`);
* `sr2lakzx_usf_pow` (recipe layout): `2^{US + FS + FT} ≤ sr2lcPow C K N (m + (η/δ) m)` with
  `m = mix (B − w + tgt)`, since per affine type `uS + fS ≤ b_w (B − w)` and `fT ≤ b_w tgt`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

set_option linter.unusedSectionVars false

/-! ## 1. Generic layout facts -/

section Gen

variable (lay : Sr2lakLay)

theorem sr2lakzx_pop_le (m : ℕ) : Sr2lakTy.pop m ≤ 17 := by
  unfold Sr2lakTy.pop srMaskSet17
  exact (Finset.card_filter_le _ _).trans (by simp)

theorem sr2lakzx_popSum_le : ∀ l : List ℕ, (l.map Sr2lakTy.pop).sum ≤ 17 * l.length
  | [] => by simp
  | x :: l => by
    rw [List.map_cons, List.sum_cons, List.length_cons]
    have := sr2lakzx_pop_le x
    have := sr2lakzx_popSum_le l
    omega

/-- Per type `fS + fT = 17 nF`. -/
theorem sr2lakzx_ty_F (τ : Sr2lakTy) : τ.fS + τ.fT = 17 * τ.nF := by
  unfold Sr2lakTy.fT Sr2lakTy.fS Sr2lakTy.nF
  have := sr2lakzx_popSum_le τ.fM
  omega

/-- `17 mF = FS + FT`. -/
theorem sr2lakzx_mF : 17 * lay.mF = lay.FS + lay.FT := by
  unfold Sr2lakLay.mF Sr2lakLay.FS Sr2lakLay.FT Sr2lakLay.tot Sr2lakLay.off
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => (sr2lakzx_ty_F _).symm

/-- `2^US · (nP / srcW) · 2^FS ≤ nP`. -/
theorem sr2lakzx_div (nP : ℕ) : 2 ^ lay.US * (nP / lay.srcW) * 2 ^ lay.FS ≤ nP := by
  have h : 2 ^ lay.US * 2 ^ lay.FS ≤ lay.srcW := by
    unfold Sr2lakLay.srcW
    have h1 := sr2lalb_labS_pos lay
    have h2 : 1 ≤ 2 ^ lay.OS := Nat.one_le_two_pow
    calc 2 ^ lay.US * 2 ^ lay.FS = 2 ^ lay.US * 1 * 2 ^ lay.FS * 1 := by ring
      _ ≤ 2 ^ lay.US * 2 ^ lay.OS * 2 ^ lay.FS * lay.labS := by gcongr; omega
  calc 2 ^ lay.US * (nP / lay.srcW) * 2 ^ lay.FS = (2 ^ lay.US * 2 ^ lay.FS) * (nP / lay.srcW) := by
        ring
    _ ≤ lay.srcW * (nP / lay.srcW) := Nat.mul_le_mul_right _ h
    _ ≤ nP := Nat.mul_div_le nP lay.srcW

/-- `NInvS · 2^{17 mF} ≤ nP · 2^FT + 2^{US + FS + FT}`. -/
theorem sr2lakzx_ninv (nP : ℕ) :
    sr2lagNInvS lay nP * 2 ^ (17 * lay.mF) ≤ nP * 2 ^ lay.FT + 2 ^ (lay.US + lay.FS + lay.FT) := by
  unfold sr2lagNInvS
  rw [sr2lakzx_mF, pow_add, pow_add, pow_add]
  have h := Nat.mul_le_mul_right (2 ^ lay.FT) (sr2lakzx_div lay nP)
  nlinarith [h]

variable {lay} (φ : Sr2lakDig lay)

theorem sr2lakzx_repsX_pos : 1 ≤ (sr2lagRepsX φ).card := by
  unfold sr2lagRepsX
  exact Finset.card_pos.2 (Finset.univ_nonempty.image _)

omit φ in
theorem sr2lakzx_ninv_pos (nP : ℕ) : 1 ≤ sr2lagNInvS lay nP := by
  unfold sr2lagNInvS
  exact Nat.one_le_iff_ne_zero.2 (by positivity)

/-- **The raw `nOut` bound** at good digits: `nOut · 17^dX ≤ 2 · NInvS · 2^{17 mF}`. -/
theorem sr2lakzx_nOut_raw {numR numJ nP : ℕ} (π : Fin numJ → Fin nP)
    (hX : ((sr2lagRepsX φ).card : ℝ) * 17 ^ lay.dX ≤ 2 * 2 ^ (17 * lay.mF)) :
    ((sr2lagPts (numR := numR) lay φ π).nOut : ℝ) * 17 ^ lay.dX ≤
      2 * (sr2lagNInvS lay nP : ℝ) * 2 ^ (17 * lay.mF) := by
  have e : (sr2lagPts (numR := numR) lay φ π).nOut = sr2lagNInvS lay nP * (sr2lagRepsX φ).card := by
    show max 1 (sr2lagNInvS lay nP * (sr2lagRepsX φ).card) = _
    exact max_eq_right (Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero
      (by have := sr2lakzx_ninv_pos (lay := lay) nP; omega) (by have := sr2lakzx_repsX_pos φ; omega)))
  rw [e]
  have h0 : (0 : ℝ) ≤ sr2lagNInvS lay nP := Nat.cast_nonneg _
  push_cast
  calc (sr2lagNInvS lay nP : ℝ) * ((sr2lagRepsX φ).card : ℝ) * 17 ^ lay.dX
      = (sr2lagNInvS lay nP : ℝ) * (((sr2lagRepsX φ).card : ℝ) * 17 ^ lay.dX) := by ring
    _ ≤ (sr2lagNInvS lay nP : ℝ) * (2 * 2 ^ (17 * lay.mF)) := mul_le_mul_of_nonneg_left hX h0
    _ = _ := by ring

/-- **The `nOut` bound** at good digits: `nOut ≤ 2 (nP · 2^{FT} + 2^{US + FS + FT})`. -/
theorem sr2lakzx_nOut_le {numR numJ nP : ℕ} (π : Fin numJ → Fin nP)
    (hX : ((sr2lagRepsX φ).card : ℝ) * 17 ^ lay.dX ≤ 2 * 2 ^ (17 * lay.mF)) :
    ((sr2lagPts (numR := numR) lay φ π).nOut : ℝ) ≤
      2 * ((nP : ℝ) * 2 ^ lay.FT + 2 ^ (lay.US + lay.FS + lay.FT)) := by
  have h1 := sr2lakzx_nOut_raw φ (numR := numR) π hX
  have h17 : (1 : ℝ) ≤ 17 ^ lay.dX := one_le_pow₀ (by norm_num)
  have h0 : (0 : ℝ) ≤ (sr2lagPts (numR := numR) lay φ π).nOut := Nat.cast_nonneg _
  have h2 : ((sr2lagNInvS lay nP * 2 ^ (17 * lay.mF) : ℕ) : ℝ) ≤
      ((nP * 2 ^ lay.FT + 2 ^ (lay.US + lay.FS + lay.FT) : ℕ) : ℝ) := by
    exact_mod_cast sr2lakzx_ninv lay nP
  push_cast at h2
  nlinarith

end Gen

/-! ## 2. The source widths at the recipe layout -/

section Pow

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .affine) (hL : Sr2LaySpecOK S L)
  (n : ℕ)

/-- The per-type exponent `B − w + tgt` of `2^{uS + fS + fT}`. -/
noncomputable def sr2lakzxG (L : Sr2LaySpec) (j : Fin L.nb) : ℚ :=
  (L.blk j).s.B - (L.blk j).w + sr2lakoTgt (L.blk j)

include hk hL in
/-- Per affine type: `uS + fS + fT ≤ b_w (B − w + tgt)`, and `σ ≤ B − w`. -/
theorem sr2lakzx_blk (hbw : 0 < sr2lakBw L n) (j : Fin L.nb) :
    (((sr2lakTy L n j).uS + (sr2lakTy L n j).fS + (sr2lakTy L n j).fT : ℕ) : ℚ) ≤
      sr2lakBw L n * sr2lakzxG L j ∧ sr2LSlack ≤ (L.blk j).s.B - (L.blk j).w := by
  obtain ⟨a, pw, hr⟩ := sr2la_blk_affine hk hL j
  have hA := sr2la_affOK_of_blockOK (hL.blk j) hr
  have hσ := sr2LSlack_pos
  have hty : sr2lakTy L n j = sr2lakTyR (sr2lakTyA a (sr2lakBw L n) pw
      ((L.blk j).s.B - (L.blk j).w) (L.blk j).s.R
      (sr2laProd (L.blk j).s (L.blk j).w (L.blk j).d a pw).isDense (sr2lakstTy L n j))
      (sr2lakM L) := by
    unfold sr2lakTy; rw [sr2lakro_ty0_eq n j hr]
  have hu : (sr2lakTy L n j).uS = sr2lakrW (sr2lakBw L n) ((L.blk j).s.B - (L.blk j).w) -
      sr2lakrW (sr2lakBw L n) a.y - (sr2lakTy L n j).fS - (sr2lakTy L n j).oS := by
    rw [hty]; rfl
  obtain ⟨hT, hS⟩ := sr2lakrt_sec hk hL n j
  have hcr : sr2stCrossCap (L.blk j) = (sr2LEvalF a pw.1).source + (sr2LEvalO a pw.1 pw.2).source := by
    unfold sr2stCrossCap; rw [hr]
  have hbin := hA.binFit
  have hy := hA.y_pos
  have hBw : sr2LSlack ≤ (L.blk j).s.B - (L.blk j).w := by
    have := (sr2lakzv_tgt_nonneg hk hL n hbw j).2
    rw [hcr] at this; linarith
  have hb0 : (0 : ℚ) ≤ sr2lakBw L n := Nat.cast_nonneg _
  have hW : ((sr2lakrW (sr2lakBw L n) ((L.blk j).s.B - (L.blk j).w) : ℕ) : ℚ) ≤
      sr2lakBw L n * ((L.blk j).s.B - (L.blk j).w) :=
    Nat.floor_le (mul_nonneg hb0 (by linarith))
  have hnat : (sr2lakTy L n j).uS + (sr2lakTy L n j).fS ≤
      max (sr2lakrW (sr2lakBw L n) ((L.blk j).s.B - (L.blk j).w))
        ((sr2lakTy L n j).fS + (sr2lakTy L n j).oS) := by
    rw [hu]; omega
  have hmax : (((max (sr2lakrW (sr2lakBw L n) ((L.blk j).s.B - (L.blk j).w))
        ((sr2lakTy L n j).fS + (sr2lakTy L n j).oS)) : ℕ) : ℚ) ≤
      sr2lakBw L n * ((L.blk j).s.B - (L.blk j).w) := by
    rw [Nat.cast_max]
    refine max_le hW ?_
    rw [hS, hcr]
    exact mul_le_mul_of_nonneg_left (by linarith) hb0
  have hfT : ((sr2lakTy L n j).fT : ℚ) ≤ sr2lakBw L n * sr2lakoTgt (L.blk j) := by
    rw [← hT]; push_cast; linarith [(Nat.cast_nonneg (sr2lakTy L n j).oT : (0 : ℚ) ≤ _)]
  refine ⟨?_, hBw⟩
  have h1 : (((sr2lakTy L n j).uS + (sr2lakTy L n j).fS : ℕ) : ℚ) ≤
      sr2lakBw L n * ((L.blk j).s.B - (L.blk j).w) := (Nat.cast_le.2 hnat).trans hmax
  unfold sr2lakzxG
  push_cast at h1 ⊢
  linarith

theorem sr2lakzx_G_le (L : Sr2LaySpec) (j : Fin L.nb) :
    sr2lakzxG L j ≤ ∑ i, (|(L.blk i).s.B| + |(L.blk i).w| + |sr2lakoTgt (L.blk i)|) := by
  have h := Finset.single_le_sum (f := fun i => |(L.blk i).s.B| + |(L.blk i).w| +
    |sr2lakoTgt (L.blk i)|) (fun _ _ => by positivity) (Finset.mem_univ j)
  unfold sr2lakzxG
  have := le_abs_self (L.blk j).s.B; have := neg_abs_le (L.blk j).w
  have := le_abs_self (sr2lakoTgt (L.blk j))
  linarith

include hk hL in
/-- **The source factor**: `2^{US + FS + FT} ≤ sr2lcPow C K N (m + (η/δ) m)`,
`m = mix (B − w + tgt)`. -/
theorem sr2lakzx_usf_pow (hbw : 0 < sr2lakBw L n) {η : ℚ} (hη : 0 < η)
    (hηm : η ≤ sr2lakEmax L) {N : ℕ} (hN : 1 ≤ N) {es : List ℕ}
    (hdom : S.dom (es.map (srExchRate N))) (K : ℕ) :
    (((2 ^ ((sr2lakLay L n η N es).US + (sr2lakLay L n η N es).FS +
        (sr2lakLay L n η N es).FT) : ℕ)) : ℝ) ≤
      sr2lcPow ((2 : ℝ) ^ ((2 * ∑ i, (|(L.blk i).s.B| + |(L.blk i).w| +
          |sr2lakoTgt (L.blk i)|) : ℚ) : ℝ) *
          (2 : ℝ) ^ ((sr2lakBw L n : ℝ) * ((∑ j, sr2lakzxG L j : ℚ) : ℝ))) K N
        (L.mix (es.map (srExchRate N)) (sr2lakzxG L) +
          η / sr2lnksDel L * L.mix (es.map (srExchRate N)) (sr2lakzxG L)) := by
  have hg0 : ∀ j, 0 ≤ sr2lakzxG L j := fun j => by
    have := (sr2lakzx_blk hk hL n hbw j).2
    have := (sr2lakzv_tgt_nonneg hk hL n hbw j).1
    have := sr2LSlack_pos
    unfold sr2lakzxG; linarith
  have hP := sr2lakrk_powG hk hL n hη hηm hN hdom (sr2lakzxG L) hg0 (sr2lakzx_G_le L) K
  refine le_trans ?_ hP
  have eT : (sr2lakLay L n η N es).US + (sr2lakLay L n η N es).FS + (sr2lakLay L n η N es).FT =
      ∑ j : Fin L.nb, sr2lakNs L n η N es j *
        ((sr2lakTy L n j).uS + (sr2lakTy L n j).fS + (sr2lakTy L n j).fT) := by
    show (sr2lakLay L n η N es).tot (·.uS) + (sr2lakLay L n η N es).tot (·.fS) +
      (sr2lakLay L n η N es).tot (·.fT) = _
    rw [sr2lakrt_tot_add, sr2lakrt_tot_add, sr2lakrt_tot]
  rw [eT, Nat.cast_pow, ← Real.rpow_natCast]
  refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
  push_cast
  refine Finset.sum_le_sum fun j _ => ?_
  have h := (sr2lakzx_blk hk hL n hbw j).1
  have h' : (((((sr2lakTy L n j).uS + (sr2lakTy L n j).fS + (sr2lakTy L n j).fT : ℕ) : ℚ)) : ℝ) ≤
      (((sr2lakBw L n * sr2lakzxG L j : ℚ)) : ℝ) := by exact_mod_cast h
  push_cast at h'
  exact mul_le_mul_of_nonneg_left h' (Nat.cast_nonneg _)

end Pow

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
# W16(a) affine kind, piece C sizes: `nOut` against the bin rate (`ModSr2LayAffineKindRecipeSzOut`)

Prefix `sr2lakzy`. Input to the `price` field. At the recipe layout (`8 ≤ b_w σ`), per affine
type `j` with bin rate `B_* = B − w − k + z + t + F.tgt − O.src` (`sr2lakBinOf`):
* `sr2lakzy_ty`: `uS + fS + fT ≤ b_w (B − w − y − O.src + F.tgt)`, `fT = b_w F.tgt`,
  `oS = b_w O.src`, `2^{W y} ≤ 2 · lab_j` (`lab_j = 2^{ap + rl} 17^{sp}`), `2^{W f} < 17^{dX_j + 1}`;
* `sr2lakzy_TB`, `sr2lakzy_TA`: `2^{uS + fS + fT} ≤ 17^{dX_j} 2^{E_j}` and
  `2^{fT} 2^{b_w (B − w)} ≤ 2^{oS} lab_j 17^{dX_j} 2^{E_j}` with `E_j = 6 + b_w B_*j`;
* `sr2lakzy_nOut`: at good digits, `nOut ≤ 4 N^η 2^{Σ_j ns_j E_j}` (with `nP ≤ N^{mix(B−w)+η}`).
-/

namespace APSPResearch.Modular.SharedRows

open Finset

set_option linter.unusedSectionVars false

/-- The source label range of one type: `2^{ap + rl} 17^{sp}`. -/
def sr2lakzyLab (τ : Sr2lakTy) : ℕ := 2 ^ (τ.ap + τ.rl) * 17 ^ τ.sp

/-- The per-type exponent `E_j = 6 + b_w B_*j`. -/
noncomputable def sr2lakzyE (L : Sr2LaySpec) (n : ℕ) (j : Fin L.nb) : ℝ :=
  6 + (sr2lakBw L n : ℝ) * ((sr2lakBinOf (L.blk j) : ℚ) : ℝ)

/-! ## 1. One affine type -/

section Ty

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .affine) (hL : Sr2LaySpecOK S L)
  (n : ℕ)

include hk hL in
/-- **Per-type widths** against the affine rates (`8 ≤ b_w σ`). -/
theorem sr2lakzy_ty (hbig : (8 : ℚ) ≤ sr2lakBw L n * sr2LSlack) (j : Fin L.nb)
    {a : Sr2Affine} {pw : ℚ × ℚ} (hr : (L.blk j).lrec = .affine a pw) :
    (((sr2lakTy L n j).uS + (sr2lakTy L n j).fS + (sr2lakTy L n j).fT : ℕ) : ℚ) ≤
        sr2lakBw L n * ((L.blk j).s.B - (L.blk j).w - a.y - (sr2LEvalO a pw.1 pw.2).source +
          (sr2LEvalF a pw.1).target) ∧
      (((sr2lakTy L n j).fT : ℕ) : ℚ) = sr2lakBw L n * (sr2LEvalF a pw.1).target ∧
      (((sr2lakTy L n j).oS : ℕ) : ℚ) = sr2lakBw L n * (sr2LEvalO a pw.1 pw.2).source ∧
      2 ^ sr2lakrW (sr2lakBw L n) a.y ≤ 2 * sr2lakzyLab (sr2lakTy L n j) ∧
      ((sr2lakrW (sr2lakBw L n) a.y : ℕ) : ℚ) = sr2lakBw L n * a.y ∧
      ((sr2lakrW (sr2lakBw L n) (a.k - a.y - a.t - a.z) : ℕ) : ℚ) =
        sr2lakBw L n * (a.k - a.y - a.t - a.z) ∧
      2 ^ sr2lakrW (sr2lakBw L n) (a.k - a.y - a.t - a.z) < 17 ^ (sr2lakDXk L n j.val + 1) := by
  have hA := sr2la_affOK_of_blockOK (hL.blk j) hr
  have hσ := sr2LSlack_pos
  have hty : sr2lakTy L n j = sr2lakTyR (sr2lakTyA a (sr2lakBw L n) pw
      ((L.blk j).s.B - (L.blk j).w) (L.blk j).s.R
      (sr2laProd (L.blk j).s (L.blk j).w (L.blk j).d a pw).isDense (sr2lakstTy L n j))
      (sr2lakM L) := by
    unfold sr2lakTy; rw [sr2lakro_ty0_eq n j hr]
  have hDX : sr2lakDXk L n j.val = sr2lakrDX a (sr2lakBw L n) := by
    unfold sr2lakDXk; simp only [j.isLt, ↓reduceDIte, Fin.eta, hr]
  rw [hDX, hty]
  set bw := sr2lakBw L n with hbw
  have mem : ∀ q ∈ sr2lakAffRates (L.blk j).s (L.blk j).w (L.blk j).d a pw, 0 ≤ q →
      ((sr2lakrW bw q : ℕ) : ℚ) = bw * q := fun q hq h0 => sr2lakrk_W hL n j hr hq h0
  have eY := mem a.y (by simp [sr2lakAffRates]) (by linarith [hA.y_pos])
  have eVY := mem a.vy (by simp [sr2lakAffRates]) (by linarith [hA.vy_pos])
  have eXF := mem a.xf (by simp [sr2lakAffRates]) (by linarith [hA.xf_pos])
  have eF := mem (a.k - a.y - a.t - a.z) (by simp [sr2lakAffRates]) (by linarith [hA.f_pos])
  have hb0 : (0 : ℚ) ≤ bw := Nat.cast_nonneg _
  have hWF : ∀ s ∈ a.F.sites, ((sr2lakrW bw s.2 : ℕ) : ℚ) = bw * s.2 :=
    fun s hs => mem s.2 (List.mem_append.2 (Or.inl (List.mem_append.2 (Or.inr
      (List.mem_map.2 ⟨s, hs, rfl⟩))))) (sr2lakry_valid hA.masksF s hs).2.2.le
  have hWO : ∀ s ∈ a.O.sites, ((sr2lakrW bw s.2 : ℕ) : ℚ) = bw * s.2 :=
    fun s hs => mem s.2 (List.mem_append.2 (Or.inr (List.mem_map.2 ⟨s, hs, rfl⟩)))
      (sr2lakry_valid hA.masksO s hs).2.2.le
  obtain ⟨-, eSF, eTF, -⟩ := sr2lakry_section (bw := bw) hA.masksF hWF
  obtain ⟨-, eSO, -, -⟩ := sr2lakry_section (bw := bw) hA.masksO hWO
  have eSF' : ((sr2lakrPop (sr2lakrFM a bw) : ℕ) : ℚ) = bw * (sr2LEvalF a pw.1).source := by
    rw [sr2lakrFM, eSF]; rfl
  have eTF' : ((17 * (sr2lakrFM a bw).length - sr2lakrPop (sr2lakrFM a bw) : ℕ) : ℚ) =
      bw * (sr2LEvalF a pw.1).target := by
    rw [sr2lakrFM, eTF]; rfl
  have eSO' : ((sr2lakrPop (sr2lakrOM a bw) : ℕ) : ℚ) = bw * (sr2LEvalO a pw.1 pw.2).source := by
    rw [sr2lakrOM, eSO]; rfl
  have hbin := hA.binFit
  refine ⟨?_, eTF', eSO', ?_, eY, eF, Nat.lt_pow_succ_log_self (by norm_num) _⟩
  · -- the unused sources
    change ((sr2lakrW bw ((L.blk j).s.B - (L.blk j).w) - sr2lakrW bw a.y -
        sr2lakrPop (sr2lakrFM a bw) - sr2lakrPop (sr2lakrOM a bw) +
        sr2lakrPop (sr2lakrFM a bw) +
        (17 * (sr2lakrFM a bw).length - sr2lakrPop (sr2lakrFM a bw)) : ℕ) : ℚ) ≤ _
    set X := sr2lakrW bw ((L.blk j).s.B - (L.blk j).w)
    set Y := sr2lakrW bw a.y
    set PF := sr2lakrPop (sr2lakrFM a bw)
    set PO := sr2lakrPop (sr2lakrOM a bw)
    set TF := 17 * (sr2lakrFM a bw).length - PF
    have hX : (X : ℚ) ≤ bw * ((L.blk j).s.B - (L.blk j).w) := by
      have : (0 : ℚ) ≤ bw * ((L.blk j).s.B - (L.blk j).w) := by
        have := hA.state.B_gt; have := hA.state.w_lt
        exact mul_nonneg hb0 (by linarith)
      exact Nat.floor_le this
    have hpos : (0 : ℚ) ≤ bw * ((L.blk j).s.B - (L.blk j).w - a.y -
        (sr2LEvalF a pw.1).source - (sr2LEvalO a pw.1 pw.2).source) :=
      mul_nonneg hb0 (by linarith)
    rcases le_or_gt (Y + PF + PO) X with h | h
    · have e : X - Y - PF - PO + PF + TF = (X - (Y + PF + PO)) + PF + TF := by omega
      rw [e]
      push_cast [h]
      rw [eSF', eTF', eSO', eY]
      nlinarith
    · have e : X - Y - PF - PO + PF + TF = PF + TF := by omega
      rw [e]
      push_cast
      rw [eSF', eTF']
      nlinarith
  · -- the source label
    have hJ : 17 ^ sr2lakrNJ a bw ≤ 2 ^ sr2lakrW bw a.xf := Nat.pow_log_le_self 17 (by positivity)
    have hF : 2 ^ sr2lakrW bw (a.k - a.y - a.t - a.z) < 17 ^ (sr2lakrDX a bw + 1) :=
      Nat.lt_pow_succ_log_self (by norm_num) _
    have hfit : sr2lakrAp a bw + Nat.clog 2 (17 ^ sr2lakrSp a bw) ≤ sr2lakrW bw a.y := by
      unfold sr2lakrSp sr2lakrAp
      rcases sr2lakrk_clog hJ hF with h | h
      · have hq : (sr2lakrW bw a.vy : ℚ) + sr2lakrW bw a.xf + 5 <
            sr2lakrW bw a.y + sr2lakrW bw (a.k - a.y - a.t - a.z) := by
          rw [eY, eVY, eXF, eF]
          have := hA.mixed
          have := mul_le_mul_of_nonneg_left this hb0
          nlinarith
        have hq' : sr2lakrW bw a.vy + sr2lakrW bw a.xf + 5 <
            sr2lakrW bw a.y + sr2lakrW bw (a.k - a.y - a.t - a.z) := by exact_mod_cast hq
        omega
      · rw [h, pow_zero, Nat.clog_one_right, add_zero]
        have hq : (sr2lakrW bw a.vy : ℚ) ≤ sr2lakrW bw a.y := by
          rw [eY, eVY]; have := hA.vy_lt; exact mul_le_mul_of_nonneg_left (by linarith) hb0
        exact_mod_cast hq
    have hcl : 2 ^ Nat.clog 2 (17 ^ sr2lakrSp a bw) ≤ 2 * 17 ^ sr2lakrSp a bw := by
      rcases Nat.eq_zero_or_pos (sr2lakrSp a bw) with h0 | h0
      · rw [h0, pow_zero, Nat.clog_one_right]; norm_num
      · have h1 : 1 < 17 ^ sr2lakrSp a bw := Nat.one_lt_pow h0.ne' (by norm_num)
        have hc := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) h1
        have hc1 : 0 < Nat.clog 2 (17 ^ sr2lakrSp a bw) := Nat.clog_pos (by norm_num) h1
        have e : 2 ^ Nat.clog 2 (17 ^ sr2lakrSp a bw) =
            2 * 2 ^ (Nat.clog 2 (17 ^ sr2lakrSp a bw)).pred := by
          rw [← pow_succ']; congr 1; rw [Nat.pred_eq_sub_one]; omega
        omega
    show 2 ^ sr2lakrW bw a.y ≤ 2 * (2 ^ (sr2lakrAp a bw + (sr2lakrW bw a.y - sr2lakrAp a bw -
      Nat.clog 2 (17 ^ sr2lakrSp a bw))) * 17 ^ sr2lakrSp a bw)
    have e : sr2lakrW bw a.y = (sr2lakrAp a bw + (sr2lakrW bw a.y - sr2lakrAp a bw -
        Nat.clog 2 (17 ^ sr2lakrSp a bw))) + Nat.clog 2 (17 ^ sr2lakrSp a bw) := by omega
    calc 2 ^ sr2lakrW bw a.y = 2 ^ (sr2lakrAp a bw + (sr2lakrW bw a.y - sr2lakrAp a bw -
          Nat.clog 2 (17 ^ sr2lakrSp a bw))) * 2 ^ Nat.clog 2 (17 ^ sr2lakrSp a bw) := by
          rw [← pow_add, ← e]
      _ ≤ 2 ^ (sr2lakrAp a bw + (sr2lakrW bw a.y - sr2lakrAp a bw -
          Nat.clog 2 (17 ^ sr2lakrSp a bw))) * (2 * 17 ^ sr2lakrSp a bw) :=
          Nat.mul_le_mul_left _ hcl
      _ = _ := by ring

include hk hL in
/-- The bin rate of an affine block. -/
theorem sr2lakzy_bin (j : Fin L.nb) {a : Sr2Affine} {pw : ℚ × ℚ}
    (hr : (L.blk j).lrec = .affine a pw) :
    sr2lakBinOf (L.blk j) = (L.blk j).s.B - (L.blk j).w - a.k + a.z + a.t +
      (sr2LEvalF a pw.1).target - (sr2LEvalO a pw.1 pw.2).source := by
  simp only [sr2lakBinOf, hr, sr2laProd, Sr2ProductRec.b]

/-- `17 · 2^x ≤ 2^{6 + x}`. -/
theorem sr2lakzy_17 (x : ℝ) : 17 * (2 : ℝ) ^ x ≤ (2 : ℝ) ^ (6 + x) := by
  rw [Real.rpow_add (by norm_num)]
  have : (17 : ℝ) ≤ (2 : ℝ) ^ (6 : ℝ) := by norm_num
  have h0 : (0 : ℝ) < (2 : ℝ) ^ x := by positivity
  nlinarith

include hk hL in
/-- **Term B per type**: `2^{uS + fS + fT} ≤ 17^{dX_j} 2^{E_j}`. -/
theorem sr2lakzy_TB (hbig : (8 : ℚ) ≤ sr2lakBw L n * sr2LSlack) (j : Fin L.nb) :
    (2 : ℝ) ^ ((sr2lakTy L n j).uS + (sr2lakTy L n j).fS + (sr2lakTy L n j).fT) ≤
      (17 : ℝ) ^ sr2lakDXk L n j.val * (2 : ℝ) ^ sr2lakzyE L n j := by
  obtain ⟨a, pw, hr⟩ := sr2la_blk_affine hk hL j
  obtain ⟨h1, -, -, -, -, eF, hdx⟩ := sr2lakzy_ty hk hL n hbig j hr
  have hB := sr2lakzy_bin hk hL j hr
  set U := (sr2lakTy L n j).uS + (sr2lakTy L n j).fS + (sr2lakTy L n j).fT
  set Wf := sr2lakrW (sr2lakBw L n) (a.k - a.y - a.t - a.z)
  have hU : (U : ℝ) ≤ (sr2lakBw L n : ℝ) * ((sr2lakBinOf (L.blk j) : ℚ) : ℝ) + (Wf : ℝ) := by
    have : (U : ℚ) ≤ (sr2lakBw L n : ℚ) * sr2lakBinOf (L.blk j) + (Wf : ℚ) := by
      rw [eF, hB]; linarith
    exact_mod_cast this
  have h17 : ((2 ^ Wf : ℕ) : ℝ) ≤ 17 * (17 : ℝ) ^ sr2lakDXk L n j.val := by
    have := hdx.le
    rw [pow_succ] at this
    have : ((2 ^ Wf : ℕ) : ℝ) ≤ ((17 ^ sr2lakDXk L n j.val * 17 : ℕ) : ℝ) := by exact_mod_cast this
    push_cast at this ⊢; linarith
  set x : ℝ := (sr2lakBw L n : ℝ) * ((sr2lakBinOf (L.blk j) : ℚ) : ℝ)
  calc (2 : ℝ) ^ U = (2 : ℝ) ^ (U : ℝ) := (Real.rpow_natCast _ _).symm
    _ ≤ (2 : ℝ) ^ (x + (Wf : ℝ)) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hU
    _ = (2 : ℝ) ^ x * ((2 ^ Wf : ℕ) : ℝ) := by
        rw [Real.rpow_add (by norm_num), Real.rpow_natCast]; push_cast; ring
    _ ≤ (2 : ℝ) ^ x * (17 * (17 : ℝ) ^ sr2lakDXk L n j.val) :=
        mul_le_mul_of_nonneg_left h17 (by positivity)
    _ = (17 : ℝ) ^ sr2lakDXk L n j.val * (17 * (2 : ℝ) ^ x) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (sr2lakzy_17 x) (by positivity)

include hk hL in
/-- **Term A per type**: `2^{fT} 2^{b_w (B − w)} ≤ 2^{oS} lab_j 17^{dX_j} 2^{E_j}`. -/
theorem sr2lakzy_TA (hbig : (8 : ℚ) ≤ sr2lakBw L n * sr2LSlack) (j : Fin L.nb) :
    (2 : ℝ) ^ (sr2lakTy L n j).fT *
        (2 : ℝ) ^ ((sr2lakBw L n : ℝ) * ((((L.blk j).s.B - (L.blk j).w : ℚ)) : ℝ)) ≤
      (2 : ℝ) ^ (sr2lakTy L n j).oS * (sr2lakzyLab (sr2lakTy L n j) : ℝ) *
        (17 : ℝ) ^ sr2lakDXk L n j.val * (2 : ℝ) ^ sr2lakzyE L n j := by
  obtain ⟨a, pw, hr⟩ := sr2la_blk_affine hk hL j
  obtain ⟨-, eT, eO, hlab, eY, eF, hdx⟩ := sr2lakzy_ty hk hL n hbig j hr
  have hB := sr2lakzy_bin hk hL j hr
  set Wf := sr2lakrW (sr2lakBw L n) (a.k - a.y - a.t - a.z)
  set Wy := sr2lakrW (sr2lakBw L n) a.y
  set x : ℝ := (sr2lakBw L n : ℝ) * ((sr2lakBinOf (L.blk j) : ℚ) : ℝ)
  have hE : ((sr2lakTy L n j).fT : ℝ) +
      (sr2lakBw L n : ℝ) * ((((L.blk j).s.B - (L.blk j).w : ℚ)) : ℝ) =
      x + (((Wf + Wy + (sr2lakTy L n j).oS : ℕ)) : ℝ) := by
    have : ((sr2lakTy L n j).fT : ℚ) + (sr2lakBw L n : ℚ) * ((L.blk j).s.B - (L.blk j).w) =
        (sr2lakBw L n : ℚ) * sr2lakBinOf (L.blk j) + ((Wf + Wy + (sr2lakTy L n j).oS : ℕ) : ℚ) := by
      push_cast; rw [eT, eO, eY, eF, hB]; ring
    simp only [x]
    exact_mod_cast this
  have h17 : ((2 ^ Wf : ℕ) : ℝ) ≤ 17 * (17 : ℝ) ^ sr2lakDXk L n j.val := by
    have := hdx.le
    rw [pow_succ] at this
    have : ((2 ^ Wf : ℕ) : ℝ) ≤ ((17 ^ sr2lakDXk L n j.val * 17 : ℕ) : ℝ) := by exact_mod_cast this
    push_cast at this ⊢; linarith
  have hlab' : ((2 ^ Wy : ℕ) : ℝ) ≤ 2 * (sr2lakzyLab (sr2lakTy L n j) : ℝ) := by
    exact_mod_cast hlab
  have hx : (0 : ℝ) < (2 : ℝ) ^ x := by positivity
  calc (2 : ℝ) ^ (sr2lakTy L n j).fT *
        (2 : ℝ) ^ ((sr2lakBw L n : ℝ) * ((((L.blk j).s.B - (L.blk j).w : ℚ)) : ℝ))
      = (2 : ℝ) ^ (((sr2lakTy L n j).fT : ℝ) +
          (sr2lakBw L n : ℝ) * ((((L.blk j).s.B - (L.blk j).w : ℚ)) : ℝ)) := by
        rw [Real.rpow_add (by norm_num), Real.rpow_natCast]
    _ = (2 : ℝ) ^ x * (((2 ^ Wf : ℕ) : ℝ) * ((2 ^ Wy : ℕ) : ℝ) * (2 : ℝ) ^ (sr2lakTy L n j).oS) := by
        rw [hE, Real.rpow_add (by norm_num), Real.rpow_natCast]; push_cast; ring
    _ ≤ (2 : ℝ) ^ x * ((17 * (17 : ℝ) ^ sr2lakDXk L n j.val) *
          (2 * (sr2lakzyLab (sr2lakTy L n j) : ℝ)) * (2 : ℝ) ^ (sr2lakTy L n j).oS) := by
        gcongr
    _ = (2 : ℝ) ^ (sr2lakTy L n j).oS * (sr2lakzyLab (sr2lakTy L n j) : ℝ) *
          (17 : ℝ) ^ sr2lakDXk L n j.val * (2 * (17 * (2 : ℝ) ^ x)) := by ring
    _ ≤ (2 : ℝ) ^ (sr2lakTy L n j).oS * (sr2lakzyLab (sr2lakTy L n j) : ℝ) *
          (17 : ℝ) ^ sr2lakDXk L n j.val * (2 : ℝ) ^ sr2lakzyE L n j := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        unfold sr2lakzyE
        have h1 := sr2lakzy_17 x
        have h2 : (2 : ℝ) * (2 : ℝ) ^ (6 + x) ≤ (2 : ℝ) ^ (6 + x) * 2 := by linarith
        -- 2 · 17 · 2^x = 34 · 2^x ≤ 64 · 2^x = 2^{6+x}
        rw [Real.rpow_add (by norm_num)]
        have : (2 : ℝ) ^ (6 : ℝ) = 64 := by norm_num
        rw [this]; nlinarith

end Ty


/-! ## 2. Generic: the finer `NInvS` bound -/

/-- `NInvS · 2^{17 mF} · 2^{OS} · labS ≤ nP · 2^{FT} + 2^{US + FS + FT} · 2^{OS} · labS`. -/
theorem sr2lakzy_ninv (lay : Sr2lakLay) (nP : ℕ) :
    sr2lagNInvS lay nP * 2 ^ (17 * lay.mF) * (2 ^ lay.OS * lay.labS) ≤
      nP * 2 ^ lay.FT + 2 ^ (lay.US + lay.FS + lay.FT) * (2 ^ lay.OS * lay.labS) := by
  unfold sr2lagNInvS
  rw [sr2lakzx_mF]
  have hd : lay.srcW * (nP / lay.srcW) ≤ nP := Nat.mul_div_le nP lay.srcW
  have e1 : 2 ^ lay.US * (nP / lay.srcW + 1) * 2 ^ (lay.FS + lay.FT) * (2 ^ lay.OS * lay.labS) =
      (lay.srcW * (nP / lay.srcW)) * 2 ^ lay.FT +
        2 ^ (lay.US + lay.FS + lay.FT) * (2 ^ lay.OS * lay.labS) := by
    unfold Sr2lakLay.srcW; simp only [pow_add]; ring
  rw [e1]
  exact Nat.add_le_add_right (Nat.mul_le_mul_right _ hd) _

/-! ## 3. Products over the types at the recipe layout -/

section Glob

variable (L : Sr2LaySpec) (n : ℕ) (η : ℚ) (N : ℕ) (es : List ℕ)

/-- `b^{tot f} = Π_j (b^{f_j})^{ns_j}`. -/
theorem sr2lakzy_pow_tot (b : ℝ) (f : Sr2lakTy → ℕ) :
    b ^ (sr2lakLay L n η N es).tot f =
      ∏ j : Fin L.nb, (b ^ f (sr2lakTy L n j)) ^ sr2lakNs L n η N es j := by
  rw [sr2lakrt_tot, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [← pow_mul, mul_comm]

/-- `17^{dX} = Π_j (17^{dX_j})^{ns_j}`. -/
theorem sr2lakzy_pow_dX :
    (17 : ℝ) ^ (sr2lakLay L n η N es).dX =
      ∏ j : Fin L.nb, ((17 : ℝ) ^ sr2lakDXk L n j.val) ^ sr2lakNs L n η N es j := by
  show (17 : ℝ) ^ (∑ β ∈ range (sr2lakBlks L n η N es).length,
    sr2lakDXk L n ((sr2lakBlks L n η N es).getD β 0)) = _
  rw [sr2lakrk_blkSum L n η N es (sr2lakDXk L n), ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [← pow_mul, mul_comm]

/-- `2^{OS} labS = Π_j (2^{oS_j} lab_j)^{ns_j}`. -/
theorem sr2lakzy_pow_lab :
    (2 : ℝ) ^ (sr2lakLay L n η N es).OS * ((sr2lakLay L n η N es).labS : ℝ) =
      ∏ j : Fin L.nb, ((2 : ℝ) ^ (sr2lakTy L n j).oS * (sr2lakzyLab (sr2lakTy L n j) : ℝ)) ^
        sr2lakNs L n η N es j := by
  unfold Sr2lakLay.labS Sr2lakLay.OS Sr2lakLay.AP Sr2lakLay.SP Sr2lakLay.RL
  push_cast
  rw [sr2lakzy_pow_tot, sr2lakzy_pow_tot, sr2lakzy_pow_tot, sr2lakzy_pow_tot]
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  unfold sr2lakzyLab
  push_cast
  rw [← mul_pow, ← mul_pow, ← mul_pow, pow_add]
  ring_nf

/-- `Π_j (2^{x_j})^{ns_j} = 2^{Σ_j ns_j x_j}`. -/
theorem sr2lakzy_prod_rpow (x : Fin L.nb → ℝ) :
    ∏ j : Fin L.nb, ((2 : ℝ) ^ x j) ^ sr2lakNs L n η N es j =
      (2 : ℝ) ^ (∑ j, (sr2lakNs L n η N es j : ℝ) * x j) := by
  rw [Real.rpow_sum_of_pos (by norm_num)]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm]

theorem sr2lakzy_prod_le {x y : Fin L.nb → ℝ} (hx : ∀ j, 0 ≤ x j) (h : ∀ j, x j ≤ y j) :
    ∏ j : Fin L.nb, x j ^ sr2lakNs L n η N es j ≤ ∏ j : Fin L.nb, y j ^ sr2lakNs L n η N es j :=
  Finset.prod_le_prod (fun j _ => pow_nonneg (hx j) _)
    fun j _ => pow_le_pow_left₀ (hx j) (h j) _

end Glob

section GlobOK

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .affine) (hL : Sr2LaySpecOK S L)
  (n : ℕ) (η : ℚ) (N : ℕ) (es : List ℕ)

/-- The total of `E`. -/
noncomputable def sr2lakzyEs (L : Sr2LaySpec) (n : ℕ) (η : ℚ) (N : ℕ) (es : List ℕ) : ℝ :=
  ∑ j, (sr2lakNs L n η N es j : ℝ) * sr2lakzyE L n j

/-- The pool exponent `Σ_j ns_j b_w (B − w)_j`. -/
noncomputable def sr2lakzySb (L : Sr2LaySpec) (n : ℕ) (η : ℚ) (N : ℕ) (es : List ℕ) : ℝ :=
  ∑ j, (sr2lakNs L n η N es j : ℝ) *
    ((sr2lakBw L n : ℝ) * ((((L.blk j).s.B - (L.blk j).w : ℚ)) : ℝ))

include hk hL in
/-- **Term B**: `2^{US + FS + FT} ≤ 17^{dX} 2^{Σ ns E}`. -/
theorem sr2lakzy_GB (hbig : (8 : ℚ) ≤ sr2lakBw L n * sr2LSlack) :
    (2 : ℝ) ^ ((sr2lakLay L n η N es).US + (sr2lakLay L n η N es).FS +
        (sr2lakLay L n η N es).FT) ≤
      (17 : ℝ) ^ (sr2lakLay L n η N es).dX * (2 : ℝ) ^ sr2lakzyEs L n η N es := by
  have e : (sr2lakLay L n η N es).US + (sr2lakLay L n η N es).FS + (sr2lakLay L n η N es).FT =
      (sr2lakLay L n η N es).tot (fun τ => τ.uS + τ.fS + τ.fT) := by
    unfold Sr2lakLay.US Sr2lakLay.FS Sr2lakLay.FT
    rw [sr2lakrt_tot_add, sr2lakrt_tot_add]
  rw [e, sr2lakzy_pow_tot, sr2lakzy_pow_dX, sr2lakzyEs, ← sr2lakzy_prod_rpow,
    ← Finset.prod_mul_distrib]
  refine (sr2lakzy_prod_le L n η N es (fun j => by positivity)
    (fun j => sr2lakzy_TB hk hL n hbig j)).trans_eq ?_
  exact Finset.prod_congr rfl fun j _ => mul_pow _ _ _

include hk hL in
/-- **Term A**: `2^{FT} 2^{Sb} ≤ 2^{OS} labS 17^{dX} 2^{Σ ns E}`. -/
theorem sr2lakzy_GA (hbig : (8 : ℚ) ≤ sr2lakBw L n * sr2LSlack) :
    (2 : ℝ) ^ (sr2lakLay L n η N es).FT * (2 : ℝ) ^ sr2lakzySb L n η N es ≤
      (2 : ℝ) ^ (sr2lakLay L n η N es).OS * ((sr2lakLay L n η N es).labS : ℝ) *
        (17 : ℝ) ^ (sr2lakLay L n η N es).dX * (2 : ℝ) ^ sr2lakzyEs L n η N es := by
  unfold Sr2lakLay.FT
  rw [sr2lakzy_pow_tot, sr2lakzySb, ← sr2lakzy_prod_rpow, ← Finset.prod_mul_distrib,
    sr2lakzy_pow_lab, sr2lakzy_pow_dX, sr2lakzyEs, ← sr2lakzy_prod_rpow,
    ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  calc _ = ∏ j : Fin L.nb, ((2 : ℝ) ^ (sr2lakTy L n j).fT * (2 : ℝ) ^ ((sr2lakBw L n : ℝ) *
          ((((L.blk j).s.B - (L.blk j).w : ℚ)) : ℝ))) ^ sr2lakNs L n η N es j :=
        Finset.prod_congr rfl fun j _ => (mul_pow _ _ _).symm
    _ ≤ ∏ j : Fin L.nb, ((2 : ℝ) ^ (sr2lakTy L n j).oS * (sr2lakzyLab (sr2lakTy L n j) : ℝ) *
          (17 : ℝ) ^ sr2lakDXk L n j.val * (2 : ℝ) ^ sr2lakzyE L n j) ^ sr2lakNs L n η N es j :=
        sr2lakzy_prod_le L n η N es (fun j => by positivity) (fun j => sr2lakzy_TA hk hL n hbig j)
    _ = _ := Finset.prod_congr rfl fun j _ => by rw [mul_pow, mul_pow]

/-- The real arithmetic of `sr2lakzy_nOut`. -/
theorem sr2lakzy_alg {o NI P Q D X Y nP F U Sb : ℝ} (hQ : 0 < Q) (hD : 0 < D) (hY : 1 ≤ Y)
    (hX : 0 < X) (hF : 0 ≤ F) (_hNI : 0 ≤ NI) (_hP : 0 ≤ P)
    (h1 : o * D ≤ 2 * NI * P) (h2 : NI * P * Q ≤ nP * F + U * Q) (hA : F * Sb ≤ Q * D * X)
    (hB : U ≤ D * X) (hnP : nP ≤ Y * Sb) : o ≤ 4 * Y * X := by
  have hnP' : nP * F ≤ Y * (Q * D * X) := by
    have := mul_le_mul_of_nonneg_right hnP hF
    have h0 : 0 ≤ Y := by linarith
    nlinarith
  have key : o * (D * Q) ≤ (4 * Y * X) * (D * Q) := by
    have h3 : o * D * Q ≤ 2 * NI * P * Q := mul_le_mul_of_nonneg_right h1 hQ.le
    have h4 : U * Q ≤ D * X * Q := mul_le_mul_of_nonneg_right hB hQ.le
    have h5 : 0 ≤ Q * D * X := by positivity
    nlinarith
  exact le_of_mul_le_mul_right key (mul_pos hD hQ)

include hk hL in
/-- **The outer-bin count at good digits**: `nOut ≤ 4 N^η 2^{Σ_j ns_j E_j}`, given
`nP ≤ N^η 2^{Σ_j ns_j b_w (B − w)_j}`. -/
theorem sr2lakzy_nOut (hbig : (8 : ℚ) ≤ sr2lakBw L n * sr2LSlack) (hN : 1 ≤ N) (hη : 0 ≤ η)
    (φ : Sr2lakDig (sr2lakLay L n η N es)) {numR numJ nP : ℕ} (π : Fin numJ → Fin nP)
    (hX : ((sr2lagRepsX φ).card : ℝ) * 17 ^ (sr2lakLay L n η N es).dX ≤
      2 * 2 ^ (17 * (sr2lakLay L n η N es).mF))
    (hnP : (nP : ℝ) ≤ (N : ℝ) ^ ((η : ℚ) : ℝ) * (2 : ℝ) ^ sr2lakzySb L n η N es) :
    ((sr2lagPts (numR := numR) (sr2lakLay L n η N es) φ π).nOut : ℝ) ≤
      4 * (N : ℝ) ^ ((η : ℚ) : ℝ) * (2 : ℝ) ^ sr2lakzyEs L n η N es := by
  have h1 := sr2lakzx_nOut_raw φ (numR := numR) π hX
  have h2 : ((sr2lagNInvS (sr2lakLay L n η N es) nP * 2 ^ (17 * (sr2lakLay L n η N es).mF) *
      (2 ^ (sr2lakLay L n η N es).OS * (sr2lakLay L n η N es).labS) : ℕ) : ℝ) ≤
      ((nP * 2 ^ (sr2lakLay L n η N es).FT + 2 ^ ((sr2lakLay L n η N es).US +
        (sr2lakLay L n η N es).FS + (sr2lakLay L n η N es).FT) *
        (2 ^ (sr2lakLay L n η N es).OS * (sr2lakLay L n η N es).labS) : ℕ) : ℝ) := by
    exact_mod_cast sr2lakzy_ninv (sr2lakLay L n η N es) nP
  push_cast at h2
  have hA := sr2lakzy_GA hk hL n η N es hbig
  have hB := sr2lakzy_GB hk hL n η N es hbig
  have hl : (0 : ℝ) < ((sr2lakLay L n η N es).labS : ℝ) := by
    exact_mod_cast sr2lalb_labS_pos (sr2lakLay L n η N es)
  exact sr2lakzy_alg (Q := (2 : ℝ) ^ (sr2lakLay L n η N es).OS * ((sr2lakLay L n η N es).labS : ℝ))
    (D := (17 : ℝ) ^ (sr2lakLay L n η N es).dX)
    (F := (2 : ℝ) ^ (sr2lakLay L n η N es).FT)
    (U := (2 : ℝ) ^ ((sr2lakLay L n η N es).US + (sr2lakLay L n η N es).FS +
      (sr2lakLay L n η N es).FT))
    (Sb := (2 : ℝ) ^ sr2lakzySb L n η N es) (nP := (nP : ℝ))
    (by positivity) (by positivity)
    (Real.one_le_rpow (by exact_mod_cast hN) (by exact_mod_cast hη)) (by positivity)
    (by positivity) (Nat.cast_nonneg _) (by positivity) h1 h2 (by linarith) hB hnP

end GlobOK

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
# W16(a) affine kind, piece C sizes: the price ledger, sparse and dense (`ModSr2LayAffineKindRecipeSzLedger`)

Prefix `sr2lakzl`. The affine analogue of `sr2lnkmp_block_le`/`sr2lnkmp_mix` (input to the
`price` field of `Sr2lakzzRest`):
* `sr2lakzl_block_le`: every affine block, sparse or dense, has
  `cost + w + B_* ≤ F − d − σ` (`B_* = sr2lakBinOf`, `σ = sr2LSlack = sr2Eps`); dense via
  `Sr2ProductOK.budget_dense_real`.
* `sr2lakzl_bin_pos`: `σ ≤ B_*` (`Sr2ProductOK.b_pos`).
* `sr2lakzl_mix`: `Σ_j λ_j (cost_j + w_j + B_*j) ≤ F(S.st) − S.d − σ` at served parameters.
-/

namespace APSPResearch.Modular.SharedRows

/-- **Cost, order and bin rate fit the block budget**, sparse or dense. -/
theorem sr2lakzl_block_le {b : Sr2Block} {a : Sr2Affine} {pw : ℚ × ℚ}
    (hr : b.lrec = .affine a pw) (hb : Sr2BlockOK b) :
    sr2lakCostOf b + ((b.w + sr2lakBinOf b : ℚ) : ℝ) ≤
      ((sr2fsF b.s - b.d - sr2LSlack : ℚ) : ℝ) := by
  have hP := (sr2la_affOK_of_blockOK hb hr).prod
  have hE : sr2Eps = sr2LSlack := sr2Eps_eq_slack
  cases hd : (sr2laProd b.s b.w b.d a pw).isDense with
  | false =>
    rw [sr2lak_cost_sparse hr hb hd]
    have he := sr2lak_budget_eq hr hb
    rw [hE] at he
    have h1 : ((sr2lakAllocOf b : ℚ) : ℝ) + ((b.w + sr2lakBinOf b : ℚ) : ℝ) =
        ((sr2fsF b.s - b.d - sr2LSlack : ℚ) : ℝ) := by
      rw [← he]; push_cast; ring
    rw [h1]
  | true =>
    have hc : sr2lakCostOf b = matrixCurve ((sr2laProd b.s b.w b.d a pw).l : ℝ)
        ((sr2laProd b.s b.w b.d a pw).u : ℝ) ((sr2laProd b.s b.w b.d a pw).c : ℝ) := by
      simp only [sr2lakCostOf, hr, hd, ↓reduceIte]
    rw [hc]
    have hden := hP.budget_dense_real hd
    have hb' : (sr2laProd b.s b.w b.d a pw).b = sr2lakBinOf b := by
      simp only [sr2lakBinOf, hr]
    have hw' : (sr2laProd b.s b.w b.d a pw).w = b.w := rfl
    have hF : (sr2laProd b.s b.w b.d a pw).F - (sr2laProd b.s b.w b.d a pw).d =
        sr2fsF b.s - b.d := by
      simp [Sr2ProductRec.F, sr2laProd, sr2fsF]
    rw [hb', hw', hF] at hden
    push_cast at hden ⊢
    linarith

/-- **The bin rate is positive**: `σ ≤ B_*`. -/
theorem sr2lakzl_bin_pos {b : Sr2Block} {a : Sr2Affine} {pw : ℚ × ℚ}
    (hr : b.lrec = .affine a pw) (hb : Sr2BlockOK b) : sr2LSlack ≤ sr2lakBinOf b := by
  have hP := (sr2la_affOK_of_blockOK hb hr).prod
  have h := hP.b_pos
  simp only [sr2lakBinOf, hr]
  exact h

/-- **The mixed ledger**: `Σ_j λ_j (cost_j + w_j + B_*j) ≤ F(S.st) − S.d − σ`. -/
theorem sr2lakzl_mix {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .affine)
    (hL : Sr2LaySpecOK S L) {xs : List ℚ} (hxs : S.dom xs) :
    ∑ j, ((L.lam xs j : ℚ) : ℝ) *
        (sr2lakCostOf (L.blk j) + (((L.blk j).w + sr2lakBinOf (L.blk j) : ℚ) : ℝ)) ≤
      ((sr2fsF (S.st xs) - S.d xs - sr2LSlack : ℚ) : ℝ) := by
  have hj : ∀ j, sr2lakCostOf (L.blk j) + (((L.blk j).w + sr2lakBinOf (L.blk j) : ℚ) : ℝ) ≤
      ((sr2fsF (L.blk j).s - (L.blk j).d - sr2LSlack : ℚ) : ℝ) := by
    intro j
    obtain ⟨a, pw, hr⟩ := sr2la_blk_affine hk hL j
    exact sr2lakzl_block_le hr (hL.blk j)
  have hq : ∑ j, L.lam xs j * (sr2fsF (L.blk j).s - (L.blk j).d - sr2LSlack) ≤
      sr2fsF (S.st xs) - S.d xs - sr2LSlack := by
    have hlam := hL.lam_sum xs hxs
    have hd := hL.d xs hxs
    rw [hL.st xs hxs]
    simp only [Sr2LaySpec.mix] at hd
    have hF : sr2fsF (L.st xs) = ∑ j, L.lam xs j * sr2fsF (L.blk j).s := by
      simp only [sr2fsF, Sr2LaySpec.st, Sr2LaySpec.mix, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    have hsplit : ∑ j, L.lam xs j * (sr2fsF (L.blk j).s - (L.blk j).d - sr2LSlack) =
        ∑ j, L.lam xs j * sr2fsF (L.blk j).s - ∑ j, L.lam xs j * (L.blk j).d -
          (∑ j, L.lam xs j) * sr2LSlack := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [hsplit, hF, hlam]
    linarith
  calc ∑ j, ((L.lam xs j : ℚ) : ℝ) *
        (sr2lakCostOf (L.blk j) + (((L.blk j).w + sr2lakBinOf (L.blk j) : ℚ) : ℝ))
      ≤ ∑ j, ((L.lam xs j : ℚ) : ℝ) *
          ((sr2fsF (L.blk j).s - (L.blk j).d - sr2LSlack : ℚ) : ℝ) :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hj j)
          (by exact_mod_cast hL.lam_nonneg xs hxs j)
    _ = ((∑ j, L.lam xs j * (sr2fsF (L.blk j).s - (L.blk j).d - sr2LSlack) : ℚ) : ℝ) := by
        push_cast; rfl
    _ ≤ _ := by exact_mod_cast hq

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
# W16(a) affine kind RAM: the program and the `par`, `dims` fields (`ModSr2LayAffineKindRamProg`)

Prefix `sr2lakrz`. The program of the affine kind's parts (`Sr2lkrwParts`) is

    Pl ++ [srLog2Body, srDivNatBody, paPow2Body, a1sKPow17Body, sr2lnkrqBody …, sr2lakrxBody …,
      sr2lkrdBody m] ++ Cs

with `Pl` the λ program of `hlam : Sr2LamImpl S L m` (procedure `il`), `nl = Pl.length`:
`log2 = nl`, `div = nl + 1`, `pow2 = nl + 2`, `pow17 = nl + 3`, generic param procedure
`nl + 4`, **`iPar = nl + 5`**, **`iDm = nl + 6`**, consumers `Cs` from `nl + 7`
(`sr2lakrz_get_cs`).

* `sr2lakrz_par`: the `par` field (block `sr2lakrvPar`, need `sr2lakrvNeed`, time `sr2lakrvT`).
* `sr2lakrz_fam`: `nd, rad, si, nPv` of the affine family at any recipe `sr2lakRecipeOf S L n Dn T`.
* `sr2lakrz_dims`: the `dims` field (time `40`) for any output bound `≥ 4`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The fixed procedures after the λ program. -/
noncomputable def sr2lakrzTail (L : Sr2LaySpec) (n : ℕ) (η : ℚ) (m il nl : ℕ) : Program :=
  [srLog2Body, srDivNatBody, paPow2Body, a1sKPow17Body,
    sr2lnkrqBody (sr2lakrmNp L.nb) (sr2lakrbSs L n η) (sr2lakrbL L n η) m il nl (nl + 1) (nl + 2),
    sr2lakrxBody (sr2lakrmM L.nb) m (nl + 4) (nl + 3),
    sr2lkrdBody m]

/-- The program of the parts. -/
noncomputable def sr2lakrzP (L : Sr2LaySpec) (n : ℕ) (η : ℚ) (m : ℕ) (Pl : Program) (il : ℕ)
    (Cs : Program) : Program :=
  Pl ++ sr2lakrzTail L n η m il Pl.length ++ Cs

theorem sr2lakrz_get (L : Sr2LaySpec) (n : ℕ) (η : ℚ) (m : ℕ) (Pl : Program) (il : ℕ)
    (Cs R : Program) (i : ℕ) (hi : i < 7) :
    (sr2lakrzP L n η m Pl il Cs ++ R)[Pl.length + i]? =
      (sr2lakrzTail L n η m il Pl.length)[i]? := by
  unfold sr2lakrzP
  rw [List.append_assoc, List.append_assoc, List.getElem?_append_right (by omega),
    show Pl.length + i - Pl.length = i by omega,
    List.getElem?_append_left (by simp [sr2lakrzTail]; omega)]

theorem sr2lakrz_get_cs (L : Sr2LaySpec) (n : ℕ) (η : ℚ) (m : ℕ) (Pl : Program) (il : ℕ)
    (Cs R : Program) (i : ℕ) (hi : i < Cs.length) :
    (sr2lakrzP L n η m Pl il Cs ++ R)[Pl.length + 7 + i]? = Cs[i]? := by
  unfold sr2lakrzP
  rw [List.append_assoc, List.append_assoc, List.getElem?_append_right (by omega),
    show Pl.length + 7 + i - Pl.length = 7 + i by omega,
    List.getElem?_append_right (by simp [sr2lakrzTail]),
    List.getElem?_append_left (by simp [sr2lakrzTail]; omega)]
  simp [sr2lakrzTail]

/-- The λ program contract (the body of `Sr2LamImpl`). -/
def Sr2lakrzLam (S : Sr2NodeSpec) (L : Sr2LaySpec) (m : ℕ) (Pl : Program) (il CL KL : ℕ)
    (needL : List ℕ → Need) : Prop :=
  ∀ (R : Program) (lim : Limits) (dp N : ℕ) (es : List ℕ) (OUT : ℕ) (μ : ℕ → ℤ),
    es.length = m → S.dom (es.map (srExchRate N)) → (needL [N]).Ok lim OUT dp →
    Meets lim (Pl ++ R) il dp ([(N : ℤ), (OUT : ℤ)] ++ es.map (fun e : ℕ => (e : ℤ))) μ
      (CL * (Nat.log2 N + es.sum + 2) ^ KL)
      (fun _ μ' => sr2lvkdqLamPost L N KL OUT es μ' ∧ ∀ a < OUT, μ' a = μ a)

/-- `Sr2LamImpl` unpacked. -/
theorem sr2lakrz_lam {S : Sr2NodeSpec} {L : Sr2LaySpec} {m : ℕ} (h : Sr2LamImpl S L m) :
    ∃ (Pl : Program) (il CL KL : ℕ) (needL : List ℕ → Need), PolyNeedN needL ∧
      Sr2lakrzLam S L m Pl il CL KL needL := h

/-- **The `par` field.** -/
theorem sr2lakrz_par {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .affine)
    (hL : Sr2LaySpecOK S L) (n : ℕ) {η : ℚ} (hη : 0 < η) {m : ℕ} (har : Sr2Arity S m)
    {Pl : Program} {il CL KL : ℕ} {needL : List ℕ → Need}
    (hlam : Sr2lakrzLam S L m Pl il CL KL needL) (Cs R : Program) (lim : Limits) (dp N : ℕ)
    (es : List ℕ) (μ : ℕ → ℤ) (PB : ℕ) (hdom : S.dom (es.map (srExchRate N)))
    (hneed : (sr2lakrvNeed L n η KL needL [N]).Ok lim PB dp) :
    Meets lim (sr2lakrzP L n η m Pl il Cs ++ R) (Pl.length + 5) dp
      ([(N : ℤ), (PB : ℤ)] ++ es.map (fun e : ℕ => (e : ℤ))) μ
      (sr2lakrvT L n η m CL KL N es)
      (fun _ μ' => Seg μ' PB (sr2lakrvPar L n η N es) ∧ ∀ a < PB, μ' a = μ a) := by
  have g := sr2lakrz_get L n η m Pl il Cs R
  refine sr2lakrv_par_meets hk hL n hη har (iQ := Pl.length + 4) (iPw := Pl.length + 3)
    (iLam := il) (iLog := Pl.length) (iDiv := Pl.length + 1) (iPow := Pl.length + 2)
    (CL := CL) (KL := KL) (needL := needL)
    (by rw [g 5 (by norm_num)]; rfl) (by rw [g 4 (by norm_num)]; rfl)
    (by rw [g 3 (by norm_num)]; rfl)
    (by rw [← Nat.add_zero Pl.length, g 0 (by norm_num)]; rfl)
    (by rw [g 1 (by norm_num)]; rfl) (by rw [g 2 (by norm_num)]; rfl) ?_ lim dp N es μ PB hdom
    hneed
  intro lim dp N es OUT μ hm hdom hok
  have := hlam (sr2lakrzTail L n η m il Pl.length ++ Cs ++ R) lim dp N es OUT μ hm hdom hok
  have e : sr2lakrzP L n η m Pl il Cs ++ R =
      Pl ++ (sr2lakrzTail L n η m il Pl.length ++ Cs ++ R) := by
    simp [sr2lakrzP]
  rw [e]
  exact this

/-- **The dims of the affine family** at any recipe of the form `sr2lakRecipeOf S L n Dn T`
(both the positive and the degenerate family). -/
theorem sr2lakrz_fam (S : Sr2NodeSpec) (L : Sr2LaySpec) (n : ℕ) (Dn : ℚ → ℕ → List ℕ → ℕ)
    (T : Sr2lakTestsT L n) (η : ℚ) (N : ℕ) (es : List ℕ) {numR numI numJ w nP : ℕ}
    (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nP) (rd : Sr2lcRd numI w) :
    (sr2lakFam (sr2lagGeoMap (sr2lakRecipeOf S L n Dn T)) η N es inst π rd).nd =
        sr2lagND (sr2lakLay L n η N es) ∧
      (sr2lakFam (sr2lagGeoMap (sr2lakRecipeOf S L n Dn T)) η N es inst π rd).rad =
        sr2lagRad (sr2lakLay L n η N es) ∧
      (sr2lakFam (sr2lagGeoMap (sr2lakRecipeOf S L n Dn T)) η N es inst π rd).si =
        sr2lakSi S η N es ∧
      (sr2lakFam (sr2lagGeoMap (sr2lakRecipeOf S L n Dn T)) η N es inst π rd).nPv = nP := by
  unfold sr2lakFam
  split_ifs <;> exact ⟨rfl, rfl, rfl, rfl⟩

/-- **The `dims` field** (the consumer `sr2lkrdBody m` at `Pl.length + 6`). -/
theorem sr2lakrz_dims {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .affine)
    (hL : Sr2LaySpecOK S L) (n : ℕ) (Dn : ℚ → ℕ → List ℕ → ℕ) (T : Sr2lakTestsT L n)
    {η : ℚ} (hη : 0 < η) {m : ℕ} (har : Sr2Arity S m) (Pl : Program) (il : ℕ) (Cs R : Program)
    (bnd : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (hbnd : ∀ N numR numI numJ w, 4 ≤ bnd N numR numI numJ w)
    (needC : List ℕ → Need)
    (lim : Limits) (dp N : ℕ) (es : List ℕ) (numR numI numJ w nP : ℕ)
    (inst : SrListInst numR numI numJ w) (μ : ℕ → ℤ) (csr : SrListCsr inst μ)
    (π : Fin numJ → Fin nP) (POOL SLOTS OUT : ℕ)
    (hpre : Sr2lcPre S η N es inst μ csr lim π POOL SLOTS OUT)
    (hseg : Seg μ (OUT + bnd N numR numI numJ w) (sr2lakrvPar L n η N es))
    (hneed : (needC (sr2lkrwPs N numR numI numJ w)).Ok lim
      (OUT + bnd N numR numI numJ w + sr2lakrmNp L.nb) dp) :
    Meets lim (sr2lakrzP L n η m Pl il Cs ++ R) (Pl.length + 6) dp
      (sr2lcArgs csr N nP POOL SLOTS ++ [(OUT : ℤ)] ++ es.map (fun e : ℕ => (e : ℤ)) ++
        [((OUT + bnd N numR numI numJ w : ℕ) : ℤ)]) μ 40
      (fun _ μ' =>
        μ' OUT = ((sr2lakFam (sr2lagGeoMap (sr2lakRecipeOf S L n Dn T)) η N es inst π
          (Sr2lcRd.ofCsr csr)).nd : ℤ) ∧
        μ' (OUT + 1) = ((sr2lakFam (sr2lagGeoMap (sr2lakRecipeOf S L n Dn T)) η N es inst π
          (Sr2lcRd.ofCsr csr)).rad : ℤ) ∧
        μ' (OUT + 2) = ((sr2lakFam (sr2lagGeoMap (sr2lakRecipeOf S L n Dn T)) η N es inst π
          (Sr2lcRd.ofCsr csr)).si : ℤ) ∧
        μ' (OUT + 3) = ((sr2lakFam (sr2lagGeoMap (sr2lakRecipeOf S L n Dn T)) η N es inst π
          (Sr2lcRd.ofCsr csr)).nPv : ℤ) ∧
        ∀ a < OUT, μ' a = μ a) := by
  have hm : es.length = m := by simpa using har _ hpre.dom
  obtain ⟨f0, f1, f2, f3⟩ := sr2lakrz_fam S L n Dn T η N es inst π (Sr2lcRd.ofCsr csr)
  have hlen := sr2lakrv_par_length L n η N es
  have hnp : 4 ≤ sr2lakrmNp L.nb := by unfold sr2lakrmNp sr2lakrmM; omega
  obtain ⟨v0, v1, v2⟩ := sr2lakrv_par_get hk hL n hη hpre.dom (by omega)
  have hb := hbnd N numR numI numJ w
  have hcells := hneed.cells
  have hsw := hneed.space
  refine (sr2lkrd_meets (by rw [sr2lakrz_get L n η m Pl il Cs R 6 (by norm_num)]; rfl)
    csr es hm hseg (by omega) (by omega) (by omega) hsw).mono le_rfl fun r μ' h => ?_
  obtain ⟨h0, h1, h2, h3, h4⟩ := h
  refine ⟨?_, ?_, ?_, ?_, h4⟩
  · rw [h0, v0, f0]
  · rw [h1, v1, f1]
  · rw [h2, v2, f2]
  · rw [h3, f3]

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
# W16(a) affine kind RAM, wEdges: the point tables, expression (`ModSr2LayAffineKindRamEdPtE`)

Prefix `sr2lake6`. The field `x / 2^e % m` (`sr2lake6FldE`, rule `Sr2lnkrexG.sr2lake6_fld`; the
power is formed only when `2^e ≤ x`), and the math of the point tables: `sr2lake4RB` and the
labels as fields (`sr2lake6_rb_fld`, `sr2lake6_labS_fld`, `sr2lake6_labT_fld`).
-/

namespace APSPResearch.Modular.SharedRows

open Finset Sr2lnkrexE

/-- `x / 2^e % m` with `x, e, m` at levels `kx, ke, km` (environment length `ℓ`). -/
def sr2lake6FldE (ℓ kx ke km : ℕ) : Sr2lnkrexE :=
  Sr2lnkrexE.lt (Sr2lnkrexE.log2 (v kx)) (v ke) (c 0)
    (sr2lnkrexmLmd ℓ (sr2lnkrexmLdiv ℓ (v kx) (pow2 (v ke))) (v km))

/-- The time of the field at `x, e, m ≤ X`. -/
def sr2lake6FldT (X : ℕ) : ℕ := 2 * sr2lnkrexmLdT (X + 1) (X + 1) + 90 * Nat.log2 X + 800

theorem sr2lake6_fld_zero {x e m : ℕ} (h : Nat.log2 x < e) : x / 2 ^ e % m = 0 := by
  have : x < 2 ^ e := by
    have := Nat.lt_log2_self (n := x)
    exact lt_of_lt_of_le this (Nat.pow_le_pow_right (by norm_num) h)
  rw [Nat.div_eq_of_lt this, Nat.zero_mod]

theorem sr2lake6_log2_le (x : ℕ) : Nat.log2 x ≤ x := by
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · simp
  · have h1 := Nat.log2_self_le (n := x) (by omega)
    have h2 : Nat.log2 x < 2 ^ Nat.log2 x := Nat.lt_two_pow_self
    omega

theorem sr2lake6_pow_le {x e : ℕ} (h : ¬ Nat.log2 x < e) : 2 ^ e ≤ x + 1 := by
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · have : e = 0 := by simp at h; omega
    subst this; simp
  · have h1 := Nat.log2_self_le (n := x) (by omega)
    have h2 : 2 ^ e ≤ 2 ^ Nat.log2 x := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega

set_option maxHeartbeats 2000000 in
theorem Sr2lnkrexG.sr2lake6_fldB {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ} {env : List ℕ}
    {ℓ kx ke km x e m X : ℕ} (hℓ : env.length = ℓ) (hkx : kx < ℓ) (hke : ke < ℓ) (hkm : km < ℓ)
    (ex : env.getD kx 0 = x) (ee : env.getD ke 0 = e) (em : env.getD km 0 = m) (hm : 1 ≤ m)
    (hxX : x ≤ X) (heX : e ≤ X) (hmX : m ≤ X) (hW : ((16 * (2 * X + 4) : ℕ) : ℤ) ≤ W)
    (h : ¬ Nat.log2 x < e) :
    Sr2lnkrexG W S PB D ν (sr2lnkrexmLmd ℓ (sr2lnkrexmLdiv ℓ (Sr2lnkrexE.v kx)
      (Sr2lnkrexE.pow2 (Sr2lnkrexE.v ke))) (Sr2lnkrexE.v km)) env
      (x / 2 ^ e % m) (2 * sr2lnkrexmLdT (X + 1) (X + 1) + 30 * Nat.log2 X + 400) := by
  have hWn : ∀ n : ℕ, n ≤ 16 * (2 * X + 4) → (n : ℤ) ≤ W := fun n hn =>
    le_trans (by exact_mod_cast hn) hW
  have hp := sr2lake6_pow_le h
  have hp1 : 1 ≤ 2 ^ e := Nat.one_le_two_pow
  have hdl : x / 2 ^ e ≤ x := Nat.div_le_self _ _
  have vx := Sr2lnkrexG.vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := env)
    (k := kx) (y := x) (by omega) ex (hWn x (by omega))
  have ve := Sr2lnkrexG.vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := env ++ [x])
    (k := ke) (y := e) (by simp; omega) (by rw [List.getD_append _ _ _ _ (by omega)]; exact ee)
    (hWn e (by omega))
  have pw := Sr2lnkrexG.pow2 ve (hWn _ (by omega))
  have dv := Sr2lnkrexG.ldiv hℓ vx pw hp1 (hWn _ (by omega))
  have vm := Sr2lnkrexG.vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
    (env := env ++ [x / 2 ^ e]) (k := km) (y := m) (by simp; omega)
    (by rw [List.getD_append _ _ _ _ (by omega)]; exact em) (hWn m (by omega))
  have md := Sr2lnkrexG.lmd hℓ dv vm hm (hWn _ (by omega))
  have hT := sr2lnkrexm_ldT_mono (x := x) (y := 2 ^ e) (X := X + 1) (Y := X + 1) (by omega)
    (by omega)
  have hT2 := sr2lnkrexm_ldT_mono (x := x / 2 ^ e) (y := m) (X := X + 1) (Y := X + 1) (by omega)
    (by omega)
  have hel : e ≤ Nat.log2 X := le_trans (by omega) (sr2lnkrexm_log2_mono hxX)
  exact md.mono (by omega)

set_option maxHeartbeats 2000000 in
/-- **The field rule.** -/
theorem Sr2lnkrexG.sr2lake6_fld {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ} {env : List ℕ}
    {ℓ kx ke km x e m X : ℕ} (hℓ : env.length = ℓ) (hkx : kx < ℓ) (hke : ke < ℓ) (hkm : km < ℓ)
    (ex : env.getD kx 0 = x) (ee : env.getD ke 0 = e) (em : env.getD km 0 = m) (hm : 1 ≤ m)
    (hxX : x ≤ X) (heX : e ≤ X) (hmX : m ≤ X) (hW : ((16 * (2 * X + 4) : ℕ) : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν (sr2lake6FldE ℓ kx ke km) env (x / 2 ^ e % m) (sr2lake6FldT X) := by
  have hWn : ∀ n : ℕ, n ≤ 16 * (2 * X + 4) → (n : ℤ) ≤ W := fun n hn =>
    le_trans (by exact_mod_cast hn) hW
  have vx := Sr2lnkrexG.vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := env)
    (k := kx) (y := x) (by omega) ex (hWn x (by omega))
  have ve := Sr2lnkrexG.vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := env)
    (k := ke) (y := e) (by omega) ee (hWn e (by omega))
  have lg := Sr2lnkrexG.log2 vx (by have := hWn (2 * x + 2) (by omega); push_cast at this; omega)
  have hlx := sr2lake6_log2_le x
  have hst : srLog2Steps x ≤ 30 * Nat.log2 X + 35 := by
    have := sr2lnkrexm_log2_mono hxX
    unfold srLog2Steps; omega
  have key : (if Nat.log2 x < e then 0 else x / 2 ^ e % m) = x / 2 ^ e % m := by
    split_ifs with h
    · exact (sr2lake6_fld_zero h).symm
    · rfl
  rw [← key]
  refine (Sr2lnkrexG.lt (p := Sr2lnkrexE.c 0)
    (tq := 2 * sr2lnkrexmLdT (X + 1) (X + 1) + 30 * Nat.log2 X + 400) lg ve
    (fun _ => Sr2lnkrexG.c (n := 0) (hWn 0 (by omega))) (fun h => ?_)).mono ?_
  · exact Sr2lnkrexG.sr2lake6_fldB hℓ hkx hke hkm ex ee em hm hxX heX hmX hW h
  · unfold sr2lake6FldT
    omega

/-! ## The math of the point tables -/

section Math

variable (lay : Sr2lakLay)

theorem sr2lake6_bit_mod (y : ℕ) : (if decide (y % 2 = 1) = true then 1 else 0) = y % 2 := by
  rcases Nat.mod_two_eq_zero_or_one y with h | h <;> simp [h]

/-- The bit offset of `RB[v, k]`. -/
def sr2lake6RbE (k : ℕ) : ℕ :=
  if k < lay.FT then lay.UT + lay.OT + k else lay.UT + k - lay.FT

theorem sr2lake6_rb {v k : ℕ} (hk : k < sr2lake4WT lay) :
    sr2lake4RB lay v k = v / 2 ^ sr2lake6RbE lay k % 2 := by
  unfold sr2lake4RB sr2lake4Bit sr2lake6RbE
  unfold sr2lake4WT at hk
  by_cases h : k < lay.FT
  · simp only [if_pos h, sr2lagFTb, sr2lagBit, Nat.testBit_eq_decide_div_mod_eq, Nat.div_div_eq_div_mul,
      ← pow_add]
    exact sr2lake6_bit_mod _
  · simp only [if_neg h, if_pos hk, sr2lagOTb, sr2lagBit, Nat.testBit_eq_decide_div_mod_eq,
      Nat.div_div_eq_div_mul, ← pow_add]
    rw [show lay.UT + k - lay.FT = lay.UT + (k - lay.FT) by omega]
    exact sr2lake6_bit_mod _

theorem sr2lake6_labS (a : ℕ) :
    sr2lagLabS lay a = a / 2 ^ (lay.US + lay.OS + lay.FS) % lay.labS := by
  unfold sr2lagLabS; rw [pow_add, pow_add]

theorem sr2lake6_labT (v : ℕ) :
    sr2lagLabT lay v = v / 2 ^ (lay.UT + lay.OT + lay.FT) % lay.labT := by
  unfold sr2lagLabT; rw [pow_add, pow_add]

/-- The values of the point fill (`RB`, then `LS`, then `LT`). -/
def sr2lake6PtV (numR nP i : ℕ) : ℕ :=
  if i < numR * sr2lake4WT lay then sr2lake4RB lay (i / sr2lake4WT lay) (i % sr2lake4WT lay)
  else if i - numR * sr2lake4WT lay < nP then sr2lagLabS lay (i - numR * sr2lake4WT lay)
  else sr2lagLabT lay (i - numR * sr2lake4WT lay - nP)

/-- The header of the point fill (11 words). -/
def sr2lake6PH (numR nP : ℕ) : List ℕ :=
  [numR * sr2lake4WT lay, nP, sr2lake4WT lay, lay.FT, lay.UT, lay.UT + lay.OT,
    lay.US + lay.OS + lay.FS, lay.UT + lay.OT + lay.FT, lay.labS, lay.labT, 2]

/-- The value bound of the point fill. -/
def sr2lake6PX (numR nP : ℕ) : ℕ :=
  numR * sr2lake4WT lay + nP + numR + (lay.UT + lay.OT + lay.FT) + (lay.US + lay.OS + lay.FS) +
    sr2lake4WT lay + lay.labS + lay.labT + 2

end Math

/-! ## The expression: env `[H, PB, i]`, header levels `3 … 13` -/

/-- The `RB` branch (env length 14). -/
def sr2lake6RbX : Sr2lnkrexE :=
  lett (sr2lnkrexmLdiv 14 (v 2) (v 5))
    (lett (sub (v 2) (mul (v 14) (v 5)))
      (lett (Sr2lnkrexE.lt (v 15) (v 6) (add (v 8) (v 15)) (sub (add (v 7) (v 15)) (v 6)))
        (sr2lake6FldE 17 14 16 13)))

/-- The body. -/
def sr2lake6PtB : Sr2lnkrexE :=
  Sr2lnkrexE.lt (v 2) (v 3) sr2lake6RbX
    (lett (sub (v 2) (v 3))
      (Sr2lnkrexE.lt (v 14) (v 4) (sr2lake6FldE 15 14 9 11)
        (lett (sub (v 14) (v 4)) (sr2lake6FldE 16 15 10 12))))

/-- **The point fill expression.** -/
def sr2lake6PtE : Sr2lnkrexE := sr2lake3Pre 0 0 11 sr2lake6PtB

/-- Its time. -/
def sr2lake6PtT (X : ℕ) : ℕ := sr2lake6FldT X + sr2lnkrexmLdT X X + 80 * 11 + 1000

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
# W16(a) affine kind RAM, wEdges: the point tables, rule (`ModSr2LayAffineKindRamEdPtR`)

Prefix `sr2lake6`. **`Sr2lnkrexG.sr2lake6_ptE`**: at `[H, PB, i]` (header `sr2lake6PH` at `H`)
the point expression has value `sr2lake6PtV lay numR nP i`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset Sr2lnkrexE

set_option maxHeartbeats 8000000 in
/-- The `RB` branch. -/
theorem Sr2lnkrexG.sr2lake6_rbX {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ} {lay : Sr2lakLay}
    {numR nP H i : ℕ} (hi : i < numR * sr2lake4WT lay)
    (hW : ((16 * (2 * sr2lake6PX lay numR nP + 4) : ℕ) : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν sr2lake6RbX ([H, PB, i] ++ sr2lake6PH lay numR nP)
      (sr2lake4RB lay (i / sr2lake4WT lay) (i % sr2lake4WT lay))
      (sr2lake6FldT (sr2lake6PX lay numR nP) +
        sr2lnkrexmLdT (sr2lake6PX lay numR nP) (sr2lake6PX lay numR nP) + 500) := by
  set X := sr2lake6PX lay numR nP with hX
  set WT := sr2lake4WT lay with hWT
  have hXe : numR * WT + (lay.UT + lay.OT + lay.FT) + WT + 2 ≤ X := by
    rw [hX]; unfold sr2lake6PX; rw [← hWT]; omega
  have hWn : ∀ n : ℕ, n ≤ 16 * (2 * X + 4) → (n : ℤ) ≤ W := fun n hn =>
    le_trans (by exact_mod_cast hn) hW
  have hWT1 : 1 ≤ WT := by
    rcases Nat.eq_zero_or_pos WT with h | h
    · rw [h, Nat.mul_zero] at hi; omega
    · exact h
  have hkW : i % WT < WT := Nat.mod_lt _ (by omega)
  have hdm := Nat.div_add_mod' i WT
  have hq : i / WT ≤ i := Nat.div_le_self _ _
  have hFT : lay.FT ≤ WT := by rw [hWT]; unfold sr2lake4WT; omega
  set E := [H, PB, i] ++ sr2lake6PH lay numR nP with hE
  have hEl : E.length = 14 := rfl
  have a1 := Sr2lnkrexG.vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := E) (k := 2)
    (y := i) (by omega) rfl (hWn i (by omega))
  have b1 := Sr2lnkrexG.vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := E ++ [i])
    (k := 5) (y := WT) (by simp [hEl]) rfl (hWn WT (by omega))
  have d1 := Sr2lnkrexG.ldiv hEl a1 b1 hWT1 (hWn _ (by omega))
  set E1 := E ++ [i / WT] with hE1
  have a2 := Sr2lnkrexG.vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := E1) (k := 2)
    (y := i) (by simp [hE1, hEl]) rfl (hWn i (by omega))
  have b2 := Sr2lnkrexG.vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := E1) (k := 14)
    (y := i / WT) (by simp [hE1, hEl]) rfl (hWn _ (by omega))
  have c2 := Sr2lnkrexG.vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := E1) (k := 5)
    (y := WT) (by simp [hE1, hEl]) rfl (hWn WT (by omega))
  have m2 := Sr2lnkrexG.mul b2 c2 (hWn _ (by omega))
  have s2 := Sr2lnkrexG.sub a2 m2
  rw [show i - i / WT * WT = i % WT by omega] at s2
  set E2 := E1 ++ [i % WT] with hE2
  have k3 := Sr2lnkrexG.vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := E2) (k := 15)
    (y := i % WT) (by simp [hE2, hE1, hEl]) rfl (hWn _ (by omega))
  have f3 := Sr2lnkrexG.vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := E2) (k := 6)
    (y := lay.FT) (by simp [hE2, hE1, hEl]) rfl (hWn _ (by omega))
  have u3 := Sr2lnkrexG.vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := E2) (k := 7)
    (y := lay.UT) (by simp [hE2, hE1, hEl]) rfl (hWn _ (by omega))
  have o3 := Sr2lnkrexG.vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := E2) (k := 8)
    (y := lay.UT + lay.OT) (by simp [hE2, hE1, hEl]) rfl (hWn _ (by omega))
  have l3 := Sr2lnkrexG.lt (tp := 50) (tq := 92) k3 f3
    (fun _ => (Sr2lnkrexG.add o3 k3 (hWn _ (by omega))).mono (by omega))
    (fun _ => (Sr2lnkrexG.sub (Sr2lnkrexG.add u3 k3 (hWn _ (by omega))) f3).mono (by omega))
  have hRb : (if i % WT < lay.FT then lay.UT + lay.OT + i % WT else lay.UT + i % WT - lay.FT) =
      sr2lake6RbE lay (i % WT) := rfl
  rw [hRb] at l3
  have hRbX : sr2lake6RbE lay (i % WT) ≤ X := by
    unfold sr2lake6RbE; split_ifs <;> omega
  have fl := Sr2lnkrexG.sr2lake6_fld (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
    (env := E2 ++ [sr2lake6RbE lay (i % WT)]) (ℓ := 17) (kx := 14) (ke := 16) (km := 13)
    (x := i / WT) (e := sr2lake6RbE lay (i % WT)) (m := 2) (X := X) (by simp [hE2, hE1, hEl])
    (by omega) (by omega) (by omega) rfl rfl rfl (by omega) (by omega) hRbX (by omega) hW
  rw [← sr2lake6_rb lay hkW] at fl
  have hT := sr2lnkrexm_ldT_mono (x := i) (y := WT) (X := X) (Y := X) (by omega) (by omega)
  refine (Sr2lnkrexG.lett d1 (Sr2lnkrexG.lett s2 (Sr2lnkrexG.lett l3 fl))).mono ?_
  omega

set_option maxHeartbeats 8000000 in
/-- **The point body.** -/
theorem Sr2lnkrexG.sr2lake6_ptB {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ} {lay : Sr2lakLay}
    {numR nP H i : ℕ} (hi : i < numR * sr2lake4WT lay + nP + numR)
    (hW : ((16 * (2 * sr2lake6PX lay numR nP + 4) : ℕ) : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν sr2lake6PtB ([H, PB, i] ++ sr2lake6PH lay numR nP)
      (sr2lake6PtV lay numR nP i)
      (sr2lake6FldT (sr2lake6PX lay numR nP) +
        sr2lnkrexmLdT (sr2lake6PX lay numR nP) (sr2lake6PX lay numR nP) + 600) := by
  set X := sr2lake6PX lay numR nP with hX
  set WT := sr2lake4WT lay with hWT
  have hXe : numR * WT + nP + numR + (lay.UT + lay.OT + lay.FT) + (lay.US + lay.OS + lay.FS) +
      lay.labS + lay.labT + 2 ≤ X := by
    rw [hX]; unfold sr2lake6PX; rw [← hWT]; omega
  have hWn : ∀ n : ℕ, n ≤ 16 * (2 * X + 4) → (n : ℤ) ≤ W := fun n hn =>
    le_trans (by exact_mod_cast hn) hW
  have hlS := sr2lalb_labS_pos lay
  have hlT := sr2lalb_labT_pos lay
  set E := [H, PB, i] ++ sr2lake6PH lay numR nP with hE
  have hEl : E.length = 14 := rfl
  have a1 := Sr2lnkrexG.vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := E) (k := 2)
    (y := i) (by omega) rfl (hWn i (by omega))
  have b1 := Sr2lnkrexG.vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := E) (k := 3)
    (y := numR * WT) (by omega) rfl (hWn _ (by omega))
  have hT := sr2lnkrexm_ldT_mono (x := 0) (y := 0) (X := X) (Y := X) (by omega) (by omega)
  have key : (if i < numR * WT then sr2lake4RB lay (i / WT) (i % WT) else
      (if i - numR * WT < nP then sr2lagLabS lay (i - numR * WT) else
        sr2lagLabT lay (i - numR * WT - nP))) = sr2lake6PtV lay numR nP i := rfl
  rw [← key]
  refine (Sr2lnkrexG.lt (tp := sr2lake6FldT X + sr2lnkrexmLdT X X + 500)
    (tq := sr2lake6FldT X + 300) a1 b1 (fun h => Sr2lnkrexG.sr2lake6_rbX h hW)
    (fun h => ?_)).mono (by omega)
  set E1 := E ++ [i - numR * WT] with hE1
  have s1 := Sr2lnkrexG.sub a1 b1
  have a2 := Sr2lnkrexG.vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := E1) (k := 14)
    (y := i - numR * WT) (by simp [hE1, hEl]) rfl (hWn _ (by omega))
  have b2 := Sr2lnkrexG.vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := E1) (k := 4)
    (y := nP) (by simp [hE1, hEl]) rfl (hWn _ (by omega))
  have fS := Sr2lnkrexG.sr2lake6_fld (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
    (env := E1) (ℓ := 15) (kx := 14) (ke := 9) (km := 11) (x := i - numR * WT)
    (e := lay.US + lay.OS + lay.FS) (m := lay.labS) (X := X) (by simp [hE1, hEl])
    (by omega) (by omega) (by omega) rfl rfl rfl hlS (by omega) (by omega) (by omega) hW
  rw [← sr2lake6_labS] at fS
  set E2 := E1 ++ [i - numR * WT - nP] with hE2
  have s2 := Sr2lnkrexG.sub a2 b2
  have fT := Sr2lnkrexG.sr2lake6_fld (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
    (env := E2) (ℓ := 16) (kx := 15) (ke := 10) (km := 12) (x := i - numR * WT - nP)
    (e := lay.UT + lay.OT + lay.FT) (m := lay.labT) (X := X) (by simp [hE2, hE1, hEl])
    (by omega) (by omega) (by omega) rfl rfl rfl hlT (by omega) (by omega) (by omega) hW
  rw [← sr2lake6_labT] at fT
  have l2 := Sr2lnkrexG.lt (tp := sr2lake6FldT X) (tq := sr2lake6FldT X + 100) a2 b2
    (fun _ => fS) (fun _ => (Sr2lnkrexG.lett s2 fT).mono (by omega))
  exact (Sr2lnkrexG.lett s1 l2).mono (by rw [Nat.max_def]; split_ifs <;> omega)

set_option maxHeartbeats 4000000 in
/-- **The point expression** (header prefix included). -/
theorem Sr2lnkrexG.sr2lake6_ptE {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ} {lay : Sr2lakLay}
    {numR nP H i : ℕ} (hi : i < numR * sr2lake4WT lay + nP + numR)
    (hW : ((16 * (2 * sr2lake6PX lay numR nP + 4) : ℕ) : ℤ) ≤ W)
    (hH : ∀ s < 11, ν (H + s) = ((sr2lake6PH lay numR nP).getD s 0 : ℤ)) (hHP : H + 11 ≤ PB)
    (hPS : PB ≤ S) (hSW : (S : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν sr2lake6PtE [H, PB, i] (sr2lake6PtV lay numR nP i)
      (sr2lake6PtT (sr2lake6PX lay numR nP)) := by
  have hXe : numR * sr2lake4WT lay + nP + (lay.UT + lay.OT + lay.FT) + (lay.US + lay.OS + lay.FS) +
      sr2lake4WT lay + lay.labS + lay.labT + 2 ≤ sr2lake6PX lay numR nP := by
    unfold sr2lake6PX; omega
  have hWn : ∀ n : ℕ, n ≤ 16 * (2 * sr2lake6PX lay numR nP + 4) → (n : ℤ) ≤ W := fun n hn =>
    le_trans (by exact_mod_cast hn) hW
  have hb := Sr2lnkrexG.sr2lake6_ptB (S := S) (PB := PB) (D := D) (ν := ν) (H := H) hi hW
  have := Sr2lnkrexG.pre (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (kH := 0) (H := H)
    (fun s => (sr2lake6PH lay numR nP).getD s 0) (b := sr2lake6PtB) hSW 11 0 [H, PB, i]
    (by simp) rfl (by omega) (fun s hs => ⟨by simpa using hH s hs, Or.inl (by omega), ?_⟩) hb
  · exact this.mono (by unfold sr2lake6PtT; omega)
  · refine hWn _ ?_
    rw [Nat.zero_add]
    interval_cases s <;> simp only [sr2lake6PH, List.getD_cons_succ, List.getD_cons_zero] <;> omega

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
# W16(a) affine kind RAM, wEdges: the point tables, RAM (`ModSr2LayAffineKindRamEdPtM`)

Prefix `sr2lake6`. **`sr2lake6_pt_meets`**: the call-fill `sr2lake3FillBody q` with the
expression procedure `sr2lake3XBody iDiv iPow iLog sr2lake6PtE` at `q`, args
`[A, numR·WT + nP + numR, H, PB]` (header `sr2lake6PH` at `H`, `H + 11 ≤ A`), writes the point
tables `RB = A`, `LS = A + numR·WT`, `LT = LS + nP` (`Sr2lake4PtAt`).
-/

namespace APSPResearch.Modular.SharedRows

open Finset Light

/-- The block size of the point expression. -/
def sr2lake6PtD : ℕ := 3 + sr2lnkrexDep sr2lake6PtE

/-- The time of the point fill. -/
def sr2lake6PtRT (lay : Sr2lakLay) (numR nP : ℕ) : ℕ :=
  sr2lake3FillT (numR * sr2lake4WT lay + nP + numR) (sr2lake6PtT (sr2lake6PX lay numR nP) + 40)

theorem sr2lake6_idxP {p m i d : ℕ} (hp : p < m) (hi : i < d) : p * d + i < m * d := by
  have : (p + 1) * d ≤ m * d := Nat.mul_le_mul_right _ hp
  rw [Nat.add_mul, Nat.one_mul] at this; omega

theorem sr2lake6_ptV_at (lay : Sr2lakLay) (numR nP : ℕ) :
    (∀ v < numR, ∀ k < sr2lake4WT lay,
      sr2lake6PtV lay numR nP (v * sr2lake4WT lay + k) = sr2lake4RB lay v k) ∧
    (∀ a < nP, sr2lake6PtV lay numR nP (numR * sr2lake4WT lay + a) = sr2lagLabS lay a) ∧
    (∀ v < numR, sr2lake6PtV lay numR nP (numR * sr2lake4WT lay + nP + v) = sr2lagLabT lay v) := by
  refine ⟨fun v hv k hk => ?_, fun a ha => ?_, fun v hv => ?_⟩
  · have := sr2lake6_idxP hv hk
    unfold sr2lake6PtV
    rw [if_pos this]
    congr 1
    · rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hk, Nat.zero_add]
    · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hk]
  · unfold sr2lake6PtV
    rw [if_neg (by omega), if_pos (by omega)]
    congr 1; omega
  · unfold sr2lake6PtV
    rw [if_neg (by omega), if_neg (by omega)]
    congr 1; omega

set_option maxHeartbeats 4000000 in
/-- **The point fill.** -/
theorem sr2lake6_pt_meets {lim : Limits} {P : Program} {p d q iDiv iPow iLog : ℕ}
    (hp : P[p]? = some (sr2lake3FillBody q))
    (hq : P[q]? = some (sr2lake3XBody iDiv iPow iLog sr2lake6PtE))
    (hdiv : P[iDiv]? = some srDivNatBody) (hpow : P[iPow]? = some paPow2Body)
    (hlog : P[iLog]? = some srLog2Body) {lay : Sr2lakLay} {numR nP : ℕ} {μ : ℕ → ℤ}
    {H A PB : ℕ}
    (hH : ∀ s < 11, μ (H + s) = ((sr2lake6PH lay numR nP).getD s 0 : ℤ)) (hHA : H + 11 ≤ A)
    (hAP : A + (numR * sr2lake4WT lay + nP + numR) ≤ PB) (hsp : PB + sr2lake6PtD ≤ lim.space)
    (hW : ((16 * (2 * sr2lake6PX lay numR nP + 4) : ℕ) : ℤ) ≤ lim.word)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hd : d + 1 < lim.depth) :
    Meets lim P p d
      [(A : ℤ), ((numR * sr2lake4WT lay + nP + numR : ℕ) : ℤ), (H : ℤ), (PB : ℤ)] μ
      (sr2lake6PtRT lay numR nP)
      (fun r μ' => r = 0 ∧
        Sr2lake4PtAt μ' lay numR nP A (A + numR * sr2lake4WT lay)
          (A + numR * sr2lake4WT lay + nP) ∧
        ∀ x < PB, (x < A ∨ A + (numR * sr2lake4WT lay + nP + numR) ≤ x) → μ' x = μ x) := by
  have hm := sr2lake3FillX_meets (lim := lim) (d := d) (A := A)
    (n := numR * sr2lake4WT lay + nP + numR) (H := H) (PB := PB) (D := sr2lake6PtD)
    (t := sr2lake6PtT (sr2lake6PX lay numR nP)) (μ := μ) hp hq hdiv hpow hlog
    (sr2lake6PtV lay numR nP) hAP (by unfold sr2lake6PtD; omega) hsp hsw hd
    (fun i hi μc _ hkeep => by
      refine Sr2lnkrexG.sr2lake6_ptE hi hW (fun s hs => ?_) (by omega) (by omega) hsw
      rw [sr2lnkrtEd_in_out (Or.inl (by omega)), hkeep _ (by omega) (Or.inl (by omega))]
      exact hH s hs)
  refine hm.mono le_rfl fun r μ' ⟨h1, h2, h3⟩ => ⟨h1, ⟨fun v hv k hk => ?_, fun a ha => ?_,
    fun v hv => ?_⟩, h3⟩
  · have := sr2lake6_idxP hv hk
    rw [Nat.add_assoc, h2 _ (by omega), (sr2lake6_ptV_at lay numR nP).1 v hv k hk]
  · rw [Nat.add_assoc, h2 _ (by omega), (sr2lake6_ptV_at lay numR nP).2.1 a ha]
  · rw [Nat.add_assoc, Nat.add_assoc, h2 _ (by omega), ← Nat.add_assoc,
      (sr2lake6_ptV_at lay numR nP).2.2 v hv]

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
# W16(a) affine kind RAM, pe engine: the generic code enumeration (`ModSr2LayAffineKindRamQE`)

Prefix `sr2lakqe`. Family-agnostic. The PI and X tests have the exact numerators (QI, QX)

  `Σ_{k ∈ F₁₇^d, k ≠ 0} Π_{r < R} W(r, k)`,

where row `r` reads the digits `B + r·St + i` (`i < d`). The weight is `W = w1` if some unread
digit (index `≥ |pre|`) has `k_i ≠ 0`. Otherwise `W = w2` if `Σ_i k_i pre_i ≡ 0 (mod 17)`, and
`W = w3` if not. In codes `kk ∈ [1, 17^d)` (digits `sr2lakqkDg kk i`) this is `sr2lakqeV`.

**`sr2lakqe_core`**: the block program `sr2lakqeCore` (loop machine, ModSr2LayNestedKindRamPeIr)
computes `sr2lakqeV` in cell `17`. It runs on a block of `40` cells at `PB` and a digit array of
length `d` at `PB + 40` (an odometer). Cells `0 … 11` are the inputs:
`0 |pre|, 1 FR, 4 PB, 5 d, 6 R, 7 B, 8 St, 9 w1, 10 w2, 11 w3`.
Work cells: `12 0, 13 1, 14 17, 15 KA, 16 17^d − 1, 17 tot, 18 j, 19 prod, 20 r, 21 S, 22 i,
23 sum, 24 free, 25 idx, 26 addr, 27 k_i, 28 pre_i, 29 tmp, 30 carry, 31 quotient, 32 power`.
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset Sr2lnkreiP Sr2lkriIns

/-! ## 1. The value -/

section Val

variable (pre : List ℕ) (d B St : ℕ)

/-- Row `r` has an unread digit with a nonzero coefficient. -/
def sr2lakqeFr (r kk : ℕ) : Prop :=
  ∃ i < d, pre.length ≤ B + r * St + i ∧ 0 < sr2lakqkDg kk i

instance (r kk : ℕ) : Decidable (sr2lakqeFr pre d B St r kk) := by
  unfold sr2lakqeFr; infer_instance

/-- The read part of the row sum. -/
def sr2lakqeSum (r kk : ℕ) : ℕ :=
  ∑ i ∈ range d, if B + r * St + i < pre.length then
    pre.getD (B + r * St + i) 0 % 17 * sr2lakqkDg kk i else 0

/-- The row weight. -/
def sr2lakqeW (w1 w2 w3 r kk : ℕ) : ℕ :=
  if sr2lakqeFr pre d B St r kk then w1 else if sr2lakqeSum pre d B St r kk % 17 = 0 then w2 else w3

/-- **The value**: `Σ_{kk ∈ [1, 17^d)} Π_{r < R} W(r, kk)`. -/
def sr2lakqeV (R w1 w2 w3 : ℕ) : ℕ :=
  ∑ j ∈ range (17 ^ d - 1), ∏ r ∈ range R, sr2lakqeW pre d B St w1 w2 w3 r (j + 1)

end Val

/-! ## 2. The program -/

/-- One digit: `sum += (pre_idx mod 17)·k_i` (read) or `free := 1` (unread, `k_i > 0`). -/
def sr2lakqePDig : Sr2lnkreiP :=
  seqL [ins (add 25 21 22), ins (add 26 15 22), ld 27 26,
    ite 25 0 (seqL [ins (add 26 1 25), ld 28 26, ins (div 31 28 14), ins (mulc 29 31 17),
        sub 28 28 29, ins (mul 29 28 27), ins (add 23 23 29)])
      (ite 12 27 (ins (cst 24 1)) skip)]

/-- One row `r`: `prod *= W(r, kk)`. -/
def sr2lakqePRow : Sr2lnkreiP :=
  seqL [ins (mul 21 20 8), ins (add 21 21 7), ins (cst 23 0), ins (cst 24 0),
    loop 22 5 sr2lakqePDig, ins (div 31 23 14), ins (mulc 29 31 17), sub 23 23 29,
    ieq 24 13 (ins (mul 19 19 9)) (ieq 23 12 (ins (mul 19 19 10)) (ins (mul 19 19 11)))]

/-- The odometer step of the digit array. -/
def sr2lakqePOdo : Sr2lnkreiP :=
  seq (ins (cst 30 1))
    (loop 22 5 (seqL [ins (add 26 15 22), ld 27 26, ins (add 27 27 30),
      ieq 27 14 (st 26 12) (seq (st 26 27) (ins (cst 30 0)))]))

/-- One code: `tot += Π_r W(r, j + 1)`. -/
def sr2lakqePBody : Sr2lnkreiP :=
  seqL [sr2lakqePOdo, ins (cst 19 1), loop 20 6 sr2lakqePRow, ins (add 17 17 19)]

/-- The setup: constants, `KA = PB + 40`, the zero array, `17^d − 1`, `tot = 0`. -/
def sr2lakqePInit : Sr2lnkreiP :=
  seqL [ins (cst 12 0), ins (cst 13 1), ins (cst 14 17), ins (addc 15 4 40),
    loop 22 5 (seq (ins (add 26 15 22)) (st 26 12)),
    ins (cst 32 1), loop 22 5 (ins (mulc 32 32 17)), sub 16 32 13, ins (cst 17 0)]

/-- **The core program.** -/
def sr2lakqeCore : Sr2lnkreiP := seq sr2lakqePInit (loop 18 16 sr2lakqePBody)

theorem sr2lakqe_core_wf : sr2lakqeCore.Wf 40 := by
  simp [sr2lakqeCore, sr2lakqePInit, sr2lakqePBody, sr2lakqePRow, sr2lakqePDig, sr2lakqePOdo,
    Sr2lnkreiP.Wf, Sr2lnkreiP.wr, seqL, Sr2lkriIns.offs, Sr2lkriIns.o]

/-! ## 3. The odometer arithmetic -/

theorem sr2lakqe_dg_succ (kk i : ℕ) :
    sr2lakqkDg (kk + 1) i = if kk % 17 ^ i = 17 ^ i - 1 then (sr2lakqkDg kk i + 1) % 17
      else sr2lakqkDg kk i := by
  have hP : 0 < 17 ^ i := by positivity
  unfold sr2lakqkDg
  have e := Nat.div_add_mod kk (17 ^ i)
  have hr := Nat.mod_lt kk hP
  split_ifs with h
  · have : (kk + 1) / 17 ^ i = kk / 17 ^ i + 1 := by
      have e2 : kk + 1 = 17 ^ i * (kk / 17 ^ i + 1) := by rw [mul_add, mul_one]; omega
      rw [e2, Nat.mul_div_cancel_left _ hP]
    rw [this]; omega
  · have : (kk + 1) / 17 ^ i = kk / 17 ^ i := by
      have e2 : kk + 1 = (kk % 17 ^ i + 1) + 17 ^ i * (kk / 17 ^ i) := by omega
      rw [e2, Nat.add_mul_div_left _ _ hP, Nat.div_eq_of_lt (by omega), zero_add]
    rw [this]

theorem sr2lakqe_mod_succ (kk i : ℕ) :
    kk % 17 ^ (i + 1) = kk % 17 ^ i + 17 ^ i * sr2lakqkDg kk i := by
  unfold sr2lakqkDg
  rw [pow_succ, Nat.mod_mul]

theorem sr2lakqe_carry (kk i : ℕ) :
    (kk % 17 ^ (i + 1) = 17 ^ (i + 1) - 1) ↔
      (kk % 17 ^ i = 17 ^ i - 1 ∧ sr2lakqkDg kk i = 16) := by
  rw [sr2lakqe_mod_succ]
  have hP : 0 < 17 ^ i := by positivity
  have hr := Nat.mod_lt kk hP
  have hd := sr2lakqk_dg_lt kk i
  have e : 17 ^ (i + 1) = 17 ^ i * 17 := pow_succ _ _
  rw [e]
  constructor
  · intro h
    by_cases hd16 : sr2lakqkDg kk i = 16
    · refine ⟨?_, hd16⟩; rw [hd16] at h; omega
    · exfalso
      have : sr2lakqkDg kk i ≤ 15 := by omega
      have : 17 ^ i * sr2lakqkDg kk i ≤ 17 ^ i * 15 := Nat.mul_le_mul_left _ this
      omega
  · rintro ⟨h1, h2⟩; rw [h1, h2]; omega

/-! ## 4. Sequencing helpers on the block view -/

section Then

variable {W : ℤ} {S PB D : ℕ}

theorem sr2lakqe_ins_then {i : Sr2lkriIns} {q : Sr2lnkreiP} {g ν : ℕ → ℤ} {t : ℕ}
    {P : (ℕ → ℤ) → (ℕ → ℤ) → Prop} (hD : ∀ x ∈ i.offs, x < D) (hok : i.Ok W g)
    (h : Sr2lakqkSq W S PB D q (Function.update g i.o (i.val g)) ν t P) :
    Sr2lakqkSq W S PB D (.seq (.ins i) q) g ν (i.T g + t) P :=
  sr2lakqk_sq_seq (P₁ := fun g' ν' => g' = Function.update g i.o (i.val g) ∧ ν' = ν)
    (sr2lakqk_sq_ins hD hok ⟨rfl, rfl⟩) fun _ _ ⟨e1, e2⟩ => e1 ▸ e2 ▸ h

theorem sr2lakqe_sub_then {o a b : ℕ} {q : Sr2lnkreiP} {g ν : ℕ → ℤ} {t : ℕ}
    {P : (ℕ → ℤ) → (ℕ → ℤ) → Prop} (ho : o < D) (ha : a < D) (hb : b < D)
    (hok : |g a - g b| ≤ W)
    (h : Sr2lakqkSq W S PB D q (Function.update g o (g a - g b)) ν t P) :
    Sr2lakqkSq W S PB D (.seq (.sub o a b) q) g ν (15 + t) P :=
  sr2lakqk_sq_seq (P₁ := fun g' ν' => g' = Function.update g o (g a - g b) ∧ ν' = ν)
    (sr2lakqk_sq_sub ho ha hb hok ⟨rfl, rfl⟩) fun _ _ ⟨e1, e2⟩ => e1 ▸ e2 ▸ h

theorem sr2lakqe_ld_then {o a : ℕ} {q : Sr2lnkreiP} {g ν : ℕ → ℤ} {t : ℕ}
    {P : (ℕ → ℤ) → (ℕ → ℤ) → Prop} {x : ℕ} (ho : o < D) (ha : a < D) (hx : g a = x)
    (hS : x < S) (hout : x < PB ∨ PB + D ≤ x)
    (h : Sr2lakqkSq W S PB D q (Function.update g o (ν x)) ν t P) :
    Sr2lakqkSq W S PB D (.seq (.ld o a) q) g ν (15 + t) P :=
  sr2lakqk_sq_seq (P₁ := fun g' ν' => g' = Function.update g o (ν x) ∧ ν' = ν)
    (sr2lakqk_sq_ld ho ha hx hS hout ⟨rfl, rfl⟩) fun _ _ ⟨e1, e2⟩ => e1 ▸ e2 ▸ h

theorem sr2lakqe_st_then {a b : ℕ} {q : Sr2lnkreiP} {g ν : ℕ → ℤ} {t : ℕ}
    {P : (ℕ → ℤ) → (ℕ → ℤ) → Prop} {x : ℕ} (ha : a < D) (hb : b < D) (hx : g a = x)
    (hS : x < S) (hout : PB + D ≤ x)
    (h : Sr2lakqkSq W S PB D q g (Function.update ν x (g b)) t P) :
    Sr2lakqkSq W S PB D (.seq (.st a b) q) g ν (15 + t) P :=
  sr2lakqk_sq_seq (P₁ := fun g' ν' => g' = g ∧ ν' = Function.update ν x (g b))
    (sr2lakqk_sq_st ha hb hx hS hout ⟨rfl, rfl⟩) fun _ _ ⟨e1, e2⟩ => e1 ▸ e2 ▸ h

theorem sr2lakqe_ins_last {i : Sr2lkriIns} {g ν : ℕ → ℤ}
    {P : (ℕ → ℤ) → (ℕ → ℤ) → Prop} (hD : ∀ x ∈ i.offs, x < D) (hok : i.Ok W g)
    (h : P (Function.update g i.o (i.val g)) ν) :
    Sr2lakqkSq W S PB D (.seq (.ins i) .skip) g ν (i.T g + 0) P :=
  sr2lakqe_ins_then hD hok (sr2lakqk_sq_skip h)

theorem sr2lakqe_then {p q : Sr2lnkreiP} {g ν : ℕ → ℤ} {t₁ t₂ : ℕ}
    {P₁ P₂ : (ℕ → ℤ) → (ℕ → ℤ) → Prop}
    (hp : Sr2lakqkSq W S PB D p g ν t₁ P₁)
    (hq : ∀ g' ν', P₁ g' ν' → Sr2lakqkSq W S PB D q g' ν' t₂ P₂) :
    Sr2lakqkSq W S PB D (.seq p q) g ν (t₁ + t₂) P₂ := sr2lakqk_sq_seq hp hq

end Then

/-! ## 5. The environment -/

section Env

/-- The input and constant cells `0 … 15`. -/
def sr2lakqeE (pre : List ℕ) (FR PB d R B St w1 w2 w3 : ℕ) (g : ℕ → ℤ) : Prop :=
  g 0 = pre.length ∧ g 1 = FR ∧ g 4 = PB ∧ g 5 = d ∧ g 6 = R ∧ g 7 = B ∧ g 8 = St ∧
    g 9 = w1 ∧ g 10 = w2 ∧ g 11 = w3 ∧ g 12 = 0 ∧ g 13 = 1 ∧ g 14 = 17 ∧
    g 15 = ((PB + 40 : ℕ) : ℤ)

/-- The prefix digits at `FR`. -/
def sr2lakqeEN (pre : List ℕ) (FR : ℕ) (ν : ℕ → ℤ) : Prop :=
  ∀ s < pre.length, ν (FR + s) = pre.getD s 0

/-- The digit array at `PB + 40` holds `kk`. -/
def sr2lakqeKar (d PB kk : ℕ) (ν : ℕ → ℤ) : Prop :=
  ∀ i < d, ν (PB + 40 + i) = sr2lakqkDg kk i

/-- The numeric side conditions. -/
structure Sr2lakqeOk (pre : List ℕ) (FR PB d R B St w1 w2 w3 rad : ℕ) (W : ℤ) (S : ℕ) :
    Prop where
  fr : FR + pre.length ≤ PB
  ks : PB + 40 + d ≤ S
  sw : (S : ℤ) ≤ W
  lt : ∀ x ∈ pre, x < rad
  wb : ((17 ^ d * (w1 + w2 + w3 + 1) ^ R + rad + 300 * d + B + R * St + R + 300 : ℕ) : ℤ) ≤ W

variable {pre : List ℕ} {FR PB d R B St w1 w2 w3 rad : ℕ}



theorem sr2lakqe_W {W : ℤ} {S : ℕ} (hO : Sr2lakqeOk pre FR PB d R B St w1 w2 w3 rad W S) {n : ℕ}
    (hn : n ≤ 17 ^ d * (w1 + w2 + w3 + 1) ^ R + rad + 300 * d + B + R * St + R + 300) :
    (n : ℤ) ≤ W := le_trans (by exact_mod_cast hn) hO.wb

theorem sr2lakqe_SW {W : ℤ} {S : ℕ} (hO : Sr2lakqeOk pre FR PB d R B St w1 w2 w3 rad W S) {n : ℕ}
    (hn : n ≤ S) : (n : ℤ) ≤ W := le_trans (by exact_mod_cast hn) hO.sw

end Env

theorem sr2lakqe_toNat17 : (17 : ℤ).toNat = 17 := rfl

/-- Evaluate block reads after updates. -/
macro "qeev" : tactic => `(tactic| simp only [Sr2lkriIns.Ok, Sr2lkriIns.o, Sr2lkriIns.val,
  Sr2lkriIns.T, Function.update_apply, ↓reduceIte, Nat.reduceEqDiff, OfNat.ofNat_ne_zero,
  zero_ne_one, sr2lakqe_toNat17, Int.toNat_natCast, Nat.cast_ofNat] )

section Then2

variable {W : ℤ} {S PB D : ℕ}

theorem sr2lakqe_div_then {o a b : ℕ} {q : Sr2lnkreiP} {g ν : ℕ → ℤ} {t tb : ℕ}
    {P : (ℕ → ℤ) → (ℕ → ℤ) → Prop} (hD : ∀ x ∈ (div o a b).offs, x < D)
    (hok : (div o a b).Ok W g) (htb : (div o a b).T g ≤ tb)
    (h : Sr2lakqkSq W S PB D q (Function.update g o ((div o a b).val g)) ν t P) :
    Sr2lakqkSq W S PB D (.seq (.ins (div o a b)) q) g ν (tb + t) P :=
  sr2lakqk_sq_mono (sr2lakqe_ins_then hD hok h) (by omega) fun _ _ h => h

theorem sr2lakqe_sq_mono' {p : Sr2lnkreiP} {g ν : ℕ → ℤ} {t t' : ℕ}
    {P : (ℕ → ℤ) → (ℕ → ℤ) → Prop} (ht : t ≤ t') (h : Sr2lakqkSq W S PB D p g ν t P) :
    Sr2lakqkSq W S PB D p g ν t' P := sr2lakqk_sq_mono h ht fun _ _ h => h

end Then2

/-! ## 6. One digit -/

section Dig

variable {pre : List ℕ} {FR PB d R B St w1 w2 w3 rad : ℕ} {W : ℤ} {S : ℕ}

set_option maxHeartbeats 2000000 in
/-- **One digit** `i` of the row at `s`. -/
theorem sr2lakqe_dig {g ν : ℕ → ℤ} {kk s i : ℕ}
    (hE : sr2lakqeE pre FR PB d R B St w1 w2 w3 g) (hN : sr2lakqeEN pre FR ν)
    (hK : sr2lakqeKar d PB kk ν) (hO : Sr2lakqeOk pre FR PB d R B St w1 w2 w3 rad W S)
    (hi : i < d) (hs : s ≤ B + R * St) (h21 : g 21 = s) (h22 : g 22 = i)
    (h23 : 0 ≤ g 23) (h23b : g 23 ≤ 256 * i) :
    Sr2lakqkSq W S PB 40 sr2lakqePDig g ν (250 + 30 * rad) fun g' ν' => ν' = ν ∧
      (∀ o, (o < 23 ∨ o = 30 ∨ 32 ≤ o) → g' o = g o) ∧
      g' 23 = g 23 + ((if s + i < pre.length then pre.getD (s + i) 0 % 17 * sr2lakqkDg kk i
        else 0 : ℕ) : ℤ) ∧
      g' 24 = if pre.length ≤ s + i ∧ 0 < sr2lakqkDg kk i then 1 else g 24 := by
  obtain ⟨e0, e1, e4, -, -, -, -, -, -, -, e12, -, e14, e15⟩ := hE
  have hdg := sr2lakqk_dg_lt kk i
  have hks := hO.ks
  have hfr := hO.fr
  unfold sr2lakqePDig
  simp only [seqL]
  refine sr2lakqe_sq_mono' (t := 20 + (20 + (15 + ((12 + (170 + 30 * rad)) + 0)))) (by omega) ?_
  refine sr2lakqe_ins_then (by decide) (by
    qeev; rw [h21, h22, abs_of_nonneg (by positivity)]
    exact_mod_cast sr2lakqe_W hO (n := s + i) (by omega)) ?_
  refine sr2lakqe_ins_then (by decide) (by
    qeev; rw [e15, h22, abs_of_nonneg (by positivity)]
    exact_mod_cast sr2lakqe_SW hO (n := PB + 40 + i) (by omega)) ?_
  refine sr2lakqe_ld_then (x := PB + 40 + i) (by norm_num) (by norm_num)
    (by qeev; rw [e15, h22]; push_cast; ring) (by omega) (by omega) ?_
  rw [hK i hi]
  refine sr2lakqk_sq_seq (P₁ := fun g' ν' => ν' = ν ∧
      (∀ o, (o < 23 ∨ o = 30 ∨ 32 ≤ o) → g' o = g o) ∧
      g' 23 = g 23 + ((if s + i < pre.length then pre.getD (s + i) 0 % 17 * sr2lakqkDg kk i
        else 0 : ℕ) : ℤ) ∧
      g' 24 = if pre.length ≤ s + i ∧ 0 < sr2lakqkDg kk i then 1 else g 24)
    (sr2lakqk_sq_ite (t := 170 + 30 * rad) (by norm_num) (by norm_num)
      (fun hc => ?_) (fun hc => ?_)) (fun g' ν' h => sr2lakqk_sq_skip h)
  · -- a read digit
    simp only [Sr2lkriIns.o, Sr2lkriIns.val, Function.update_apply, ↓reduceIte, Nat.reduceEqDiff, e0, h21, h22] at hc
    have hc' : s + i < pre.length := by exact_mod_cast hc
    have hd := hN (s + i) hc'
    have hdR : pre.getD (s + i) 0 < rad := by
      rw [List.getD_eq_getElem _ _ hc']; exact hO.lt _ (List.getElem_mem _)
    set pv := pre.getD (s + i) 0 with hpv
    refine sr2lakqe_sq_mono'
      (t := 20 + (15 + ((60 + 30 * rad) + (15 + (15 + (20 + (20 + 0))))))) (by omega) ?_
    refine sr2lakqe_ins_then (by decide) (by
      qeev; rw [e1, h21, h22, abs_of_nonneg (by positivity)]
      exact_mod_cast sr2lakqe_SW hO (n := FR + (s + i)) (by omega)) ?_
    refine sr2lakqe_ld_then (x := FR + (s + i)) (by norm_num) (by norm_num)
      (by qeev; rw [e1, h21, h22]; push_cast; ring) (by omega) (by omega) ?_
    rw [hd]
    refine sr2lakqe_div_then (tb := 60 + 30 * rad) (by decide)
      (by qeev; rw [e14]; refine ⟨by positivity, by norm_num, ?_⟩
          exact_mod_cast sr2lakqe_W hO (n := pv + 17 + 1) (by omega))
      (by qeev; rw [e14]; simp only [srDivNatSteps, Int.toNat_natCast, sr2lakqe_toNat17]
          have : pv / 17 ≤ rad := (Nat.div_le_self _ _).trans hdR.le
          norm_num; omega) ?_
    refine sr2lakqe_ins_then (by decide) (by
      qeev; rw [e14]; try simp only [sr2lakqe_toNat17, Int.toNat_natCast, Nat.cast_ofNat]; push_cast
      refine ⟨by norm_num; exact_mod_cast sr2lakqe_W hO (n := 17) (by omega), ?_⟩
      rw [abs_of_nonneg (by positivity)]
      exact_mod_cast sr2lakqe_W hO (n := pv / 17 * 17) (by
        have := Nat.div_mul_le_self pv 17; omega)) ?_
    refine sr2lakqe_sub_then (by norm_num) (by norm_num) (by norm_num) (by
      qeev; rw [e14]; try simp only [sr2lakqe_toNat17, Int.toNat_natCast, Nat.cast_ofNat]
      have e : (pv : ℤ) - ((pv / 17 : ℕ) : ℤ) * 17 = ((pv % 17 : ℕ) : ℤ) := by
        have := Nat.div_add_mod pv 17; push_cast; omega
      rw [e, abs_of_nonneg (by positivity)]
      exact_mod_cast sr2lakqe_W hO (n := pv % 17) (by have := Nat.mod_lt pv (show 17 > 0 by norm_num); omega)) ?_
    have e : (pv : ℤ) - ((pv / 17 : ℕ) : ℤ) * 17 = ((pv % 17 : ℕ) : ℤ) := by
      have := Nat.div_add_mod pv 17; push_cast; omega
    have hm := Nat.mod_lt pv (show 17 > 0 by norm_num)
    have hmd : pv % 17 * sr2lakqkDg kk i ≤ 256 := by nlinarith
    refine sr2lakqe_ins_then (by decide) (by
      qeev; rw [e14]; try simp only [sr2lakqe_toNat17, Int.toNat_natCast, Nat.cast_ofNat]; rw [e]
      rw [abs_of_nonneg (by positivity)]
      exact_mod_cast sr2lakqe_W hO (n := pv % 17 * sr2lakqkDg kk i) (by omega)) ?_
    refine sr2lakqe_ins_then (by decide) (by
      qeev; rw [e14]; try simp only [sr2lakqe_toNat17, Int.toNat_natCast, Nat.cast_ofNat]; rw [e]
      rw [abs_of_nonneg (by positivity)]
      have h23n : (g 23).toNat ≤ 256 * i := by omega
      have : g 23 = ((g 23).toNat : ℤ) := (Int.toNat_of_nonneg h23).symm
      rw [this]
      exact_mod_cast sr2lakqe_W hO (n := (g 23).toNat + pv % 17 * sr2lakqkDg kk i)
        (by omega)) ?_
    refine sr2lakqk_sq_skip ⟨rfl, fun o ho => ?_, ?_, ?_⟩
    · qeev
      rcases ho with ho | ho | ho
      · repeat rw [if_neg (by omega)]
      · subst ho; simp
      · repeat rw [if_neg (by omega)]
    · qeev; rw [e14]; try simp only [sr2lakqe_toNat17, Int.toNat_natCast, Nat.cast_ofNat]; rw [e, if_pos hc']; push_cast; ring
    · qeev; rw [if_neg (by omega)]
  · -- an unread digit
    simp only [Sr2lkriIns.o, Sr2lkriIns.val, Function.update_apply, ↓reduceIte, Nat.reduceEqDiff, e0, h21, h22, not_lt] at hc
    have hc' : pre.length ≤ s + i := by exact_mod_cast hc
    refine sr2lakqe_sq_mono' (t := 12 + (158 + 30 * rad)) (by omega)
      (sr2lakqk_sq_ite (t := 158 + 30 * rad) (by norm_num) (by norm_num)
      (fun hc2 => ?_) (fun hc2 => ?_))
    · simp only [Sr2lkriIns.o, Sr2lkriIns.val, Function.update_apply, ↓reduceIte, Nat.reduceEqDiff, e12] at hc2
      have hc2' : 0 < sr2lakqkDg kk i := by exact_mod_cast hc2
      refine sr2lakqe_sq_mono' (by simp only [Sr2lkriIns.T]; omega) (sr2lakqk_sq_ins (by decide)
        (by qeev; exact_mod_cast sr2lakqe_W hO (n := 1) (by omega)) ⟨rfl, fun o ho => ?_, ?_, ?_⟩)
      · qeev; rw [if_neg (by omega)]; repeat rw [if_neg (by omega)]
      · qeev; rw [if_neg (show ¬ s + i < pre.length by omega)]; simp
      · qeev; rw [if_pos ⟨hc', hc2'⟩]; rfl
    · simp only [Sr2lkriIns.o, Sr2lkriIns.val, Function.update_apply, ↓reduceIte, Nat.reduceEqDiff, e12, not_lt] at hc2
      have hc2' : sr2lakqkDg kk i = 0 := by omega
      refine sr2lakqe_sq_mono' (by omega) (sr2lakqk_sq_skip ⟨rfl, fun o ho => ?_, ?_, ?_⟩)
      · qeev; repeat rw [if_neg (by omega)]
      · qeev; rw [if_neg (show ¬ s + i < pre.length by omega)]; simp
      · qeev; rw [if_neg (by omega)]

end Dig

/-! ## 7. One row -/

section Row

variable (pre : List ℕ) (B St : ℕ)

/-- The partial row sum over the first `j` digits. -/
def sr2lakqeSumP (r kk j : ℕ) : ℕ :=
  ∑ i ∈ range j, if B + r * St + i < pre.length then
    pre.getD (B + r * St + i) 0 % 17 * sr2lakqkDg kk i else 0

/-- Some of the first `j` digits is unread with a nonzero coefficient. -/
def sr2lakqeFrP (r kk j : ℕ) : Prop :=
  ∃ i < j, pre.length ≤ B + r * St + i ∧ 0 < sr2lakqkDg kk i

instance (r kk j : ℕ) : Decidable (sr2lakqeFrP pre B St r kk j) := by
  unfold sr2lakqeFrP; infer_instance

variable {pre B St}

theorem sr2lakqe_sumP_le (r kk j : ℕ) : sr2lakqeSumP pre B St r kk j ≤ 256 * j := by
  unfold sr2lakqeSumP
  calc _ ≤ ∑ _i ∈ range j, 256 := sum_le_sum fun i _ => by
          split_ifs
          · have h1 := Nat.mod_lt (pre.getD (B + r * St + i) 0) (show 17 > 0 by norm_num)
            have h2 := sr2lakqk_dg_lt kk i
            nlinarith
          · omega
    _ = 256 * j := by simp [mul_comm]

theorem sr2lakqe_sumP_succ (r kk j : ℕ) : sr2lakqeSumP pre B St r kk (j + 1) =
    sr2lakqeSumP pre B St r kk j + if B + r * St + j < pre.length then
      pre.getD (B + r * St + j) 0 % 17 * sr2lakqkDg kk j else 0 := by
  unfold sr2lakqeSumP; rw [sum_range_succ]

theorem sr2lakqe_frP_succ (r kk j : ℕ) : sr2lakqeFrP pre B St r kk (j + 1) ↔
    (sr2lakqeFrP pre B St r kk j ∨ (pre.length ≤ B + r * St + j ∧ 0 < sr2lakqkDg kk j)) := by
  unfold sr2lakqeFrP
  constructor
  · rintro ⟨i, hi, h⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
    · exact Or.inl ⟨i, hi, h⟩
    · exact Or.inr h
  · rintro (⟨i, hi, h⟩ | h)
    · exact ⟨i, by omega, h⟩
    · exact ⟨j, by omega, h⟩

theorem sr2lakqe_E_congr {FR PB d R w1 w2 w3 : ℕ} {g g' : ℕ → ℤ}
    (h : sr2lakqeE pre FR PB d R B St w1 w2 w3 g) (hg : ∀ o < 16, g' o = g o) :
    sr2lakqeE pre FR PB d R B St w1 w2 w3 g' := by
  unfold sr2lakqeE at *
  simp only [hg _ (show 0 < 16 by norm_num), hg _ (show 1 < 16 by norm_num),
    hg _ (show 4 < 16 by norm_num), hg _ (show 5 < 16 by norm_num), hg _ (show 6 < 16 by norm_num),
    hg _ (show 7 < 16 by norm_num), hg _ (show 8 < 16 by norm_num), hg _ (show 9 < 16 by norm_num),
    hg _ (show 10 < 16 by norm_num), hg _ (show 11 < 16 by norm_num),
    hg _ (show 12 < 16 by norm_num), hg _ (show 13 < 16 by norm_num),
    hg _ (show 14 < 16 by norm_num), hg _ (show 15 < 16 by norm_num)]
  exact h

theorem sr2lakqe_wm_pow {w1 w2 w3 R r : ℕ} (hr : r < R) :
    (w1 + w2 + w3 + 1) ^ (r + 1) ≤ (w1 + w2 + w3 + 1) ^ R :=
  Nat.pow_le_pow_right (by omega) hr

end Row

section RowSpec

variable {pre : List ℕ} {FR PB d R B St w1 w2 w3 rad : ℕ} {W : ℤ} {S : ℕ}

/-- The time of a row. -/
def sr2lakqeTR (d rad : ℕ) : ℕ := 300 + d * (800 + 30 * rad)

set_option maxHeartbeats 4000000 in
/-- **One row** `r`: `prod *= W(r, kk)`. -/
theorem sr2lakqe_row {g ν : ℕ → ℤ} {kk r : ℕ}
    (hE : sr2lakqeE pre FR PB d R B St w1 w2 w3 g) (hN : sr2lakqeEN pre FR ν)
    (hK : sr2lakqeKar d PB kk ν) (hO : Sr2lakqeOk pre FR PB d R B St w1 w2 w3 rad W S)
    (hr : r < R) (h20 : g 20 = r) (h19 : 0 ≤ g 19)
    (h19b : g 19 ≤ (((w1 + w2 + w3 + 1) ^ r : ℕ) : ℤ)) :
    Sr2lakqkSq W S PB 40 sr2lakqePRow g ν (sr2lakqeTR d rad) fun g' ν' => ν' = ν ∧
      (∀ o, (o < 19 ∨ o = 20 ∨ o = 30 ∨ 32 ≤ o) → g' o = g o) ∧
      g' 19 = g 19 * (sr2lakqeW pre d B St w1 w2 w3 r kk : ℤ) := by
  have hE' := hE
  obtain ⟨e0, e1, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15⟩ := hE'
  have hks := hO.ks
  have hrS : r * St ≤ R * St := Nat.mul_le_mul_right _ hr.le
  set s := B + r * St with hs
  unfold sr2lakqePRow
  simp only [seqL]
  -- the loop invariant of the digits
  let I : ℕ → (ℕ → ℤ) → (ℕ → ℤ) → Prop := fun j g' ν' => ν' = ν ∧
    (∀ o, (o < 21 ∨ o = 30 ∨ 32 ≤ o) → g' o = g o) ∧ g' 21 = s ∧
    g' 23 = sr2lakqeSumP pre B St r kk j ∧
    g' 24 = if sr2lakqeFrP pre B St r kk j then 1 else 0
  refine sr2lakqe_sq_mono' (t := 20 + (20 + (10 + (10 + ((30 + d * ((250 + 30 * rad) + 30)) +
    ((60 + 480 * d) + (15 + (15 + ((12 + (12 + 20)) + 0))))))))) (by unfold sr2lakqeTR; nlinarith) ?_
  refine sr2lakqe_ins_then (by decide) (by
    qeev; rw [h20, e8, abs_of_nonneg (by positivity)]
    exact_mod_cast sr2lakqe_W hO (n := r * St) (by omega)) ?_
  refine sr2lakqe_ins_then (by decide) (by
    qeev; rw [h20, e8, e7, abs_of_nonneg (by positivity)]
    exact_mod_cast sr2lakqe_W hO (n := r * St + B) (by omega)) ?_
  refine sr2lakqe_ins_then (by decide) (by
    qeev; exact_mod_cast sr2lakqe_W hO (n := 0) (by omega)) ?_
  refine sr2lakqe_ins_then (by decide) (by
    qeev; exact_mod_cast sr2lakqe_W hO (n := 0) (by omega)) ?_
  refine sr2lakqe_then (P₁ := I d) (sr2lakqk_sq_loop I (250 + 30 * rad) d (by norm_num)
    (by norm_num) (by qeev; exact e5) (by exact_mod_cast sr2lakqe_W hO (n := d + 1) (by omega))
    ?_ ?_) ?_
  · -- start
    refine ⟨rfl, fun o ho => ?_, ?_, ?_, ?_⟩
    · qeev; repeat rw [if_neg (by omega)]
    · qeev; rw [h20, e8, e7, hs]; push_cast; ring
    · qeev; simp [sr2lakqeSumP]
    · qeev; simp [sr2lakqeFrP]
  · -- a digit
    rintro j hj g' ν' ⟨hν, hg, h21, h23, h24⟩ h22
    subst ν'
    have hE2 : sr2lakqeE pre FR PB d R B St w1 w2 w3 g' :=
      sr2lakqe_E_congr hE fun o ho => hg o (Or.inl (by omega))
    have hsb := sr2lakqe_sumP_le (pre := pre) (B := B) (St := St) r kk j
    refine sr2lakqk_sq_mono (sr2lakqe_dig (rad := rad) (s := s) (i := j) hE2 hN hK hO hj
      (by omega) h21 h22 (by rw [h23]; positivity) (by rw [h23]; push_cast; exact_mod_cast hsb))
      le_rfl ?_
    rintro g'' ν'' ⟨hν, hg2, h23', h24'⟩
    refine ⟨hν, fun o ho => ?_, ?_, ?_, ?_⟩
    · rw [Function.update_of_ne (by omega), hg2 o (by omega), hg o ho]
    · rw [Function.update_of_ne (by omega), hg2 21 (by omega), h21]
    · rw [Function.update_of_ne (by omega), h23', h23, sr2lakqe_sumP_succ]; push_cast; rfl
    · rw [Function.update_of_ne (by omega), h24', h24]
      by_cases hf : sr2lakqeFrP pre B St r kk j
      · have : sr2lakqeFrP pre B St r kk (j + 1) := (sr2lakqe_frP_succ r kk j).2 (Or.inl hf)
        rw [if_pos this, if_pos hf]; split_ifs <;> rfl
      · by_cases hc : pre.length ≤ s + j ∧ 0 < sr2lakqkDg kk j
        · rw [if_pos hc, if_pos ((sr2lakqe_frP_succ r kk j).2 (Or.inr hc))]
        · rw [if_neg hc, if_neg hf, if_neg (fun h => ((sr2lakqe_frP_succ r kk j).1 h).elim hf hc)]
  · -- after the digits
    rintro g' ν' ⟨hν, hg, h21, h23, h24⟩
    subst ν'
    have hsb := sr2lakqe_sumP_le (pre := pre) (B := B) (St := St) r kk d
    set sm := sr2lakqeSumP pre B St r kk d with hsm
    have h14' : g' 14 = 17 := by rw [hg 14 (by omega), e14]
    have h12' : g' 12 = 0 := by rw [hg 12 (by omega), e12]
    have h13' : g' 13 = 1 := by rw [hg 13 (by omega), e13]
    have h19' : g' 19 = g 19 := hg 19 (by omega)
    have h9' : g' 9 = w1 := by rw [hg 9 (by omega), e9]
    have h10' : g' 10 = w2 := by rw [hg 10 (by omega), e10]
    have h11' : g' 11 = w3 := by rw [hg 11 (by omega), e11]
    refine sr2lakqe_div_then (tb := 60 + 480 * d) (by decide)
      (by qeev; rw [h23, h14']; refine ⟨by positivity, by norm_num, ?_⟩
          exact_mod_cast sr2lakqe_W hO (n := sm + 17 + 1) (by omega))
      (by qeev; rw [h23, h14']; simp only [srDivNatSteps, Int.toNat_natCast, sr2lakqe_toNat17]
          have : sm / 17 ≤ 16 * d := by omega
          omega) ?_
    refine sr2lakqe_ins_then (by decide) (by
      qeev; refine ⟨by exact_mod_cast sr2lakqe_W hO (n := 17) (by omega), ?_⟩
      rw [h23, h14']; simp only [Int.toNat_natCast, sr2lakqe_toNat17]
      rw [abs_of_nonneg (by positivity)]
      exact_mod_cast sr2lakqe_W hO (n := sm / 17 * 17) (by omega)) ?_
    have e : (sm : ℤ) - ((sm / 17 : ℕ) : ℤ) * 17 = ((sm % 17 : ℕ) : ℤ) := by
      have := Nat.div_add_mod sm 17; push_cast; omega
    refine sr2lakqe_sub_then (by norm_num) (by norm_num) (by norm_num) (by
      qeev; rw [h23, h14']; simp only [Int.toNat_natCast, sr2lakqe_toNat17]; rw [e]
      rw [abs_of_nonneg (by positivity)]
      exact_mod_cast sr2lakqe_W hO (n := sm % 17) (by omega)) ?_
    have hwm := sr2lakqe_wm_pow (w1 := w1) (w2 := w2) (w3 := w3) hr
    have hp1 : (w1 + w2 + w3 + 1) ^ (r + 1) = (w1 + w2 + w3 + 1) ^ r * (w1 + w2 + w3 + 1) :=
      pow_succ _ _
    have h17 : 1 ≤ 17 ^ d := Nat.one_le_pow _ _ (by norm_num)
    have hbig : (w1 + w2 + w3 + 1) ^ R ≤ 17 ^ d * (w1 + w2 + w3 + 1) ^ R :=
      Nat.le_mul_of_pos_left _ (by omega)
    set q : ℕ := (g 19).toNat with hq
    have hg19 : g 19 = (q : ℤ) := (Int.toNat_of_nonneg h19).symm
    have hq1 : q ≤ (w1 + w2 + w3 + 1) ^ r := by rw [hg19] at h19b; exact_mod_cast h19b
    have hmulw : ∀ w, w ≤ w1 + w2 + w3 → q * w ≤ 17 ^ d * (w1 + w2 + w3 + 1) ^ R := by
      intro w hw
      have : q * w ≤ (w1 + w2 + w3 + 1) ^ r * (w1 + w2 + w3 + 1) :=
        Nat.mul_le_mul hq1 (by omega)
      omega
    have hmulW : ∀ w : ℕ, w ≤ w1 + w2 + w3 → |g 19 * (w : ℤ)| ≤ W := by
      intro w hw
      rw [hg19, abs_of_nonneg (by positivity)]
      exact_mod_cast sr2lakqe_W hO (n := q * w) (by have := hmulw w hw; omega)
    -- the weight
    have hW : sr2lakqeW pre d B St w1 w2 w3 r kk =
        if sr2lakqeFrP pre B St r kk d then w1 else if sm % 17 = 0 then w2 else w3 := rfl
    refine sr2lakqk_sq_seq (P₁ := fun g'' ν'' => ν'' = ν ∧
        (∀ o, (o < 19 ∨ o = 20 ∨ o = 30 ∨ 32 ≤ o) → g'' o = g o) ∧
        g'' 19 = g 19 * (sr2lakqeW pre d B St w1 w2 w3 r kk : ℤ))
      (sr2lakqk_sq_ieq (t := 12 + 20) (by norm_num) (by norm_num) (fun hc => ?_) (fun hc => ?_))
      (fun _ _ h => sr2lakqk_sq_skip h)
    · simp only [Sr2lkriIns.o, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte, h24, h13'] at hc
      have hf : sr2lakqeFrP pre B St r kk d := by
        by_contra hf; rw [if_neg hf] at hc; norm_num at hc
      refine sr2lakqe_sq_mono' (by simp only [Sr2lkriIns.T]; omega)
        (sr2lakqk_sq_ins (by decide) (by
          qeev; rw [h19', h9']; exact hmulW w1 (by omega)) ⟨rfl, fun o ho => ?_, ?_⟩)
      · qeev; repeat rw [if_neg (by omega)]
        exact hg o (by omega)
      · qeev; rw [h19', h9', hW, if_pos hf]
    · simp only [Sr2lkriIns.o, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte, h24, h13'] at hc
      have hf : ¬ sr2lakqeFrP pre B St r kk d := by
        intro hf; rw [if_pos hf] at hc; exact hc rfl
      refine sr2lakqk_sq_ieq (t := 20) (by norm_num) (by norm_num) (fun hc2 => ?_) (fun hc2 => ?_)
      · simp only [Sr2lkriIns.o, Sr2lkriIns.val, Function.update_apply, Nat.reduceEqDiff,
          ↓reduceIte, h12', h23, h14', Int.toNat_natCast, sr2lakqe_toNat17, Nat.cast_ofNat] at hc2
        rw [e] at hc2
        have hz : sm % 17 = 0 := by exact_mod_cast hc2
        refine sr2lakqk_sq_ins (by decide) (by
          qeev; rw [h19', h10']; exact hmulW w2 (by omega)) ⟨rfl, fun o ho => ?_, ?_⟩
        · qeev; repeat rw [if_neg (by omega)]
          exact hg o (by omega)
        · qeev; rw [h19', h10', hW, if_neg hf, if_pos hz]
      · simp only [Sr2lkriIns.o, Sr2lkriIns.val, Function.update_apply, Nat.reduceEqDiff,
          ↓reduceIte, h12', h23, h14', Int.toNat_natCast, sr2lakqe_toNat17, Nat.cast_ofNat] at hc2
        rw [e] at hc2
        have hz : sm % 17 ≠ 0 := by intro h; apply hc2; exact_mod_cast h
        refine sr2lakqk_sq_ins (by decide) (by
          qeev; rw [h19', h11']; exact hmulW w3 (by omega)) ⟨rfl, fun o ho => ?_, ?_⟩
        · qeev; repeat rw [if_neg (by omega)]
          exact hg o (by omega)
        · qeev; rw [h19', h11', hW, if_neg hf, if_neg hz]

end RowSpec

/-! ## 8. The odometer -/

section Odo

variable {pre : List ℕ} {FR PB d R B St w1 w2 w3 rad : ℕ} {W : ℤ} {S : ℕ}

set_option maxHeartbeats 4000000 in
/-- **The odometer step**: the digit array goes from `kk` to `kk + 1`. -/
theorem sr2lakqe_odo {g ν : ℕ → ℤ} {kk : ℕ}
    (hE : sr2lakqeE pre FR PB d R B St w1 w2 w3 g) (hK : sr2lakqeKar d PB kk ν)
    (hO : Sr2lakqeOk pre FR PB d R B St w1 w2 w3 rad W S) :
    Sr2lakqkSq W S PB 40 sr2lakqePOdo g ν (40 + 130 * d) fun g' ν' =>
      (∀ o, (o < 22 ∨ 31 ≤ o) → g' o = g o) ∧
      (∀ x, x < PB + 40 → ν' x = ν x) ∧ sr2lakqeKar d PB (kk + 1) ν' := by
  have hE' := hE
  obtain ⟨-, -, -, e5, -, -, -, -, -, -, e12, -, e14, e15⟩ := hE'
  have hks := hO.ks
  unfold sr2lakqePOdo
  let J : ℕ → (ℕ → ℤ) → (ℕ → ℤ) → Prop := fun i g' ν' =>
    (∀ o, (o < 22 ∨ 31 ≤ o) → g' o = g o) ∧
    (∀ x, (x < PB + 40 ∨ PB + 40 + d ≤ x) → ν' x = ν x) ∧
    (∀ i' < d, ν' (PB + 40 + i') = if i' < i then sr2lakqkDg (kk + 1) i'
      else sr2lakqkDg kk i') ∧
    g' 30 = if kk % 17 ^ i = 17 ^ i - 1 then 1 else 0
  refine sr2lakqe_sq_mono' (t := 10 + (30 + d * (92 + 30))) (by omega) ?_
  refine sr2lakqe_ins_then (by decide) (by
    qeev; exact_mod_cast sr2lakqe_W hO (n := 1) (by omega)) ?_
  refine sr2lakqk_sq_mono (sr2lakqk_sq_loop J 92 d (by norm_num) (by norm_num)
    (by qeev; exact e5) (by exact_mod_cast sr2lakqe_W hO (n := d + 1) (by omega)) ?_ ?_)
    le_rfl ?_
  · refine ⟨fun o ho => ?_, fun x _ => rfl, fun i' hi' => ?_, ?_⟩
    · qeev; repeat rw [if_neg (by omega)]
    · rw [if_neg (by omega)]; exact hK i' hi'
    · qeev; simp [Nat.mod_one]
  · rintro i hi g' ν' ⟨hg, hν, hA, hc⟩ h22
    have h15 : g' 15 = ((PB + 40 : ℕ) : ℤ) := by rw [hg 15 (by omega), e15]
    have h14 : g' 14 = 17 := by rw [hg 14 (by omega), e14]
    have h12 : g' 12 = 0 := by rw [hg 12 (by omega), e12]
    have hai := hA i hi
    rw [if_neg (lt_irrefl i)] at hai
    have hdg := sr2lakqk_dg_lt kk i
    have hcar := sr2lakqe_carry kk i
    have hsucc := sr2lakqe_dg_succ kk i
    simp only [seqL]
    refine sr2lakqe_sq_mono' (t := 20 + (15 + (20 + ((12 + 25) + 0)))) (by omega) ?_
    refine sr2lakqe_ins_then (by decide) (by
      qeev; rw [h15, h22, abs_of_nonneg (by positivity)]
      exact_mod_cast sr2lakqe_SW hO (n := PB + 40 + i) (by omega)) ?_
    refine sr2lakqe_ld_then (x := PB + 40 + i) (by norm_num) (by norm_num)
      (by qeev; rw [h15, h22]; push_cast; ring) (by omega) (by omega) ?_
    rw [hai]
    have hc01 : g' 30 = 0 ∨ g' 30 = 1 := by rw [hc]; split_ifs <;> simp
    refine sr2lakqe_ins_then (by decide) (by
      qeev; rcases hc01 with h | h <;> rw [h] <;> rw [abs_of_nonneg (by positivity)] <;>
        exact le_trans (by push_cast; omega) (sr2lakqe_W hO (n := 17) (by omega))) ?_
    refine sr2lakqk_sq_seq (P₁ := fun g'' ν'' => J (i + 1) (Function.update g'' 22 ((i : ℤ) + 1)) ν'')
      (sr2lakqk_sq_ieq (t := 25) (by norm_num) (by norm_num) (fun hx => ?_) (fun hx => ?_))
      (fun _ _ h => sr2lakqk_sq_skip h)
    · -- carry out of this digit
      simp only [Sr2lkriIns.o, Sr2lkriIns.val, Function.update_apply, Nat.reduceEqDiff,
        ↓reduceIte, h14] at hx
      have hc1 : g' 30 = 1 := by rcases hc01 with h | h <;> rw [h] at hx <;> [omega; exact h]
      have hcond : kk % 17 ^ i = 17 ^ i - 1 := by
        by_contra hn; rw [hc, if_neg hn] at hc1; norm_num at hc1
      rw [hc1] at hx
      have h16 : sr2lakqkDg kk i = 16 := by omega
      refine sr2lakqe_sq_mono' (by omega) (sr2lakqk_sq_st (x := PB + 40 + i) (by norm_num)
        (by norm_num) (by qeev; rw [h15, h22]; push_cast; ring) (by omega) (by omega)
        ⟨fun o ho => ?_, fun x hx' => ?_, fun i' hi' => ?_, ?_⟩)
      · qeev; rw [if_neg (by omega)]; repeat rw [if_neg (by omega)]
        exact hg o ho
      · rw [Function.update_of_ne (by omega)]; exact hν x hx'
      · by_cases e : i' = i
        · subst e; simp only [Function.update_self]; qeev
          rw [h12, if_pos (by omega), hsucc, if_pos hcond, h16]; norm_num
        · rw [Function.update_of_ne (by omega), hA i' hi']
          by_cases h' : i' < i
          · rw [if_pos h', if_pos (by omega)]
          · rw [if_neg h', if_neg (by omega)]
      · qeev; rw [hc1, if_pos (hcar.2 ⟨hcond, h16⟩)]
    · -- no carry out
      simp only [Sr2lkriIns.o, Sr2lkriIns.val, Function.update_apply, Nat.reduceEqDiff,
        ↓reduceIte, h14] at hx
      have hnc : ¬ (kk % 17 ^ (i + 1) = 17 ^ (i + 1) - 1) := by
        intro h; obtain ⟨h1, h2⟩ := hcar.1 h
        rw [hc, if_pos h1] at hx; apply hx; rw [h2]; norm_num
      have hval : sr2lakqkDg (kk + 1) i = (sr2lakqkDg kk i : ℤ) + g' 30 := by
        rw [hsucc]
        by_cases hcond : kk % 17 ^ i = 17 ^ i - 1
        · rw [if_pos hcond, hc, if_pos hcond]
          have : sr2lakqkDg kk i ≠ 16 := fun h16 => hnc (hcar.2 ⟨hcond, h16⟩)
          rw [Nat.mod_eq_of_lt (by omega)]; push_cast; ring
        · rw [if_neg hcond, hc, if_neg hcond]; ring
      refine sr2lakqe_sq_mono' (t := 15 + 10) (by omega) ?_
      refine sr2lakqe_st_then (x := PB + 40 + i) (by norm_num) (by norm_num)
        (by qeev; rw [h15, h22]; push_cast; ring) (by omega) (by omega) ?_
      refine sr2lakqk_sq_ins (by decide) (by
        qeev; exact_mod_cast sr2lakqe_W hO (n := 0) (by omega))
        ⟨fun o ho => ?_, fun x hx' => ?_, fun i' hi' => ?_, ?_⟩
      · qeev; rw [if_neg (by omega)]; repeat rw [if_neg (by omega)]
        exact hg o ho
      · rw [Function.update_of_ne (by omega)]; exact hν x hx'
      · by_cases e : i' = i
        · subst e; simp only [Function.update_self]
          rw [if_pos (by omega), hval]; qeev
        · rw [Function.update_of_ne (by omega), hA i' hi']
          by_cases h' : i' < i
          · rw [if_pos h', if_pos (by omega)]
          · rw [if_neg h', if_neg (by omega)]
      · qeev; rw [if_neg hnc]; simp
  · rintro g' ν' ⟨hg, hν, hA, -⟩
    refine ⟨fun o ho => ?_, fun x hx => hν x (Or.inl hx), fun i' hi' => ?_⟩
    · exact hg o ho
    · rw [hA i' hi', if_pos hi']

end Odo

/-! ## 9. One code, the setup, the core -/

section Core

variable {pre : List ℕ} {FR PB d R B St w1 w2 w3 rad : ℕ} {W : ℤ} {S : ℕ}

theorem sr2lakqe_prod_le (kk r : ℕ) :
    ∏ r' ∈ range r, sr2lakqeW pre d B St w1 w2 w3 r' kk ≤ (w1 + w2 + w3 + 1) ^ r := by
  have := Finset.prod_le_pow_card (range r) (fun r' => sr2lakqeW pre d B St w1 w2 w3 r' kk)
    (w1 + w2 + w3 + 1) (fun r' _ => by unfold sr2lakqeW; split_ifs <;> omega)
  simpa using this

/-- The time of one code. -/
def sr2lakqeTB (d R rad : ℕ) : ℕ := 100 + 130 * d + R * (sr2lakqeTR d rad + 30)

set_option maxHeartbeats 4000000 in
/-- **One code** `j + 1`: `tot += Π_r W(r, j + 1)`. -/
theorem sr2lakqe_body {g ν : ℕ → ℤ} {j : ℕ}
    (hE : sr2lakqeE pre FR PB d R B St w1 w2 w3 g) (hN : sr2lakqeEN pre FR ν)
    (hK : sr2lakqeKar d PB j ν) (hO : Sr2lakqeOk pre FR PB d R B St w1 w2 w3 rad W S)
    (hj : j + 1 < 17 ^ d) (h17 : 0 ≤ g 17)
    (h17b : g 17 ≤ ((j * (w1 + w2 + w3 + 1) ^ R : ℕ) : ℤ)) :
    Sr2lakqkSq W S PB 40 sr2lakqePBody g ν (sr2lakqeTB d R rad) fun g' ν' =>
      (∀ o, (o < 17 ∨ o = 18) → g' o = g o) ∧ (∀ x, x < PB + 40 → ν' x = ν x) ∧
      sr2lakqeKar d PB (j + 1) ν' ∧
      g' 17 = g 17 + ((∏ r ∈ range R, sr2lakqeW pre d B St w1 w2 w3 r (j + 1) : ℕ) : ℤ) := by
  have hE' := hE
  obtain ⟨-, -, -, -, e6, -, -, -, -, -, -, -, -, -⟩ := hE'
  have hfr := hO.fr
  unfold sr2lakqePBody
  simp only [seqL]
  refine sr2lakqe_sq_mono' (t := (40 + 130 * d) + (10 + ((30 + R * (sr2lakqeTR d rad + 30)) +
    (20 + 0)))) (by unfold sr2lakqeTB; omega) ?_
  refine sr2lakqe_then (sr2lakqe_odo (kk := j) hE hK hO) ?_
  rintro g1 ν1 ⟨hg1, hν1, hK1⟩
  have hE1 : sr2lakqeE pre FR PB d R B St w1 w2 w3 g1 :=
    sr2lakqe_E_congr hE fun o ho => hg1 o (Or.inl (by omega))
  have hN1 : sr2lakqeEN pre FR ν1 := fun s hs => by rw [hν1 _ (by omega)]; exact hN s hs
  refine sr2lakqe_ins_then (by decide) (by
    qeev; exact_mod_cast sr2lakqe_W hO (n := 1) (by omega)) ?_
  let I : ℕ → (ℕ → ℤ) → (ℕ → ℤ) → Prop := fun r g' ν' => ν' = ν1 ∧
    (∀ o, o < 19 → g' o = g1 o) ∧
    g' 19 = ((∏ r' ∈ range r, sr2lakqeW pre d B St w1 w2 w3 r' (j + 1) : ℕ) : ℤ)
  refine sr2lakqe_then (P₁ := I R) (sr2lakqk_sq_loop I (sr2lakqeTR d rad) R (by norm_num)
    (by norm_num) (by qeev; rw [hg1 6 (by omega), e6])
    (by exact_mod_cast sr2lakqe_W hO (n := R + 1) (by omega))
    ?_ ?_) ?_
  · refine ⟨rfl, fun o ho => ?_, ?_⟩
    · qeev; repeat rw [if_neg (by omega)]
    · qeev; simp
  · rintro r hr g' ν' ⟨hν, hg, h19⟩ h20
    subst ν'
    have hE2 : sr2lakqeE pre FR PB d R B St w1 w2 w3 g' :=
      sr2lakqe_E_congr hE1 fun o ho => hg o (by omega)
    have hpl := sr2lakqe_prod_le (pre := pre) (d := d) (B := B) (St := St) (w1 := w1) (w2 := w2)
      (w3 := w3) (j + 1) r
    refine sr2lakqk_sq_mono (sr2lakqe_row (rad := rad) (kk := j + 1) (r := r) hE2 hN1 hK1 hO hr h20
      (by rw [h19]; positivity) (by rw [h19]; exact_mod_cast hpl)) le_rfl ?_
    rintro g'' ν'' ⟨hν, hg2, h19'⟩
    refine ⟨hν, fun o ho => ?_, ?_⟩
    · rw [Function.update_of_ne (by omega), hg2 o (Or.inl ho), hg o ho]
    · rw [Function.update_of_ne (by omega), h19', h19, prod_range_succ]; push_cast; ring
  · rintro g' ν' ⟨hν, hg, h19⟩
    subst ν'
    have hpl := sr2lakqe_prod_le (pre := pre) (d := d) (B := B) (St := St) (w1 := w1) (w2 := w2)
      (w3 := w3) (j + 1) R
    have h17' : g' 17 = g 17 := by rw [hg 17 (by omega)]; exact hg1 17 (Or.inl (by omega))
    set t : ℕ := (g 17).toNat with ht
    have hg17 : g 17 = (t : ℤ) := (Int.toNat_of_nonneg h17).symm
    have htb : t ≤ j * (w1 + w2 + w3 + 1) ^ R := by rw [hg17] at h17b; exact_mod_cast h17b
    have hsum : t + ∏ r ∈ range R, sr2lakqeW pre d B St w1 w2 w3 r (j + 1) ≤
        17 ^ d * (w1 + w2 + w3 + 1) ^ R := by
      have : (j + 1) * (w1 + w2 + w3 + 1) ^ R ≤ 17 ^ d * (w1 + w2 + w3 + 1) ^ R :=
        Nat.mul_le_mul_right _ (by omega)
      rw [add_mul, one_mul] at this
      omega
    refine sr2lakqe_ins_last (by decide) (by
      qeev; rw [h17', h19, hg17, abs_of_nonneg (by positivity)]
      exact_mod_cast sr2lakqe_W hO (n := t + ∏ r ∈ range R, sr2lakqeW pre d B St w1 w2 w3 r (j + 1))
        (by omega)) ⟨fun o ho => ?_, hν1, hK1, ?_⟩
    · qeev; rw [if_neg (by omega)]; rw [hg o (by omega)]; try qeev
      rcases ho with ho | rfl
      · exact hg1 o (Or.inl (by omega))
      · exact hg1 18 (Or.inl (by omega))
    · qeev; rw [h17', h19]

/-- The inputs: cells `0, 1, 4, …, 11`. -/
def sr2lakqeEI (pre : List ℕ) (FR PB d R B St w1 w2 w3 : ℕ) (g : ℕ → ℤ) : Prop :=
  g 0 = pre.length ∧ g 1 = FR ∧ g 4 = PB ∧ g 5 = d ∧ g 6 = R ∧ g 7 = B ∧ g 8 = St ∧
    g 9 = w1 ∧ g 10 = w2 ∧ g 11 = w3

/-- The constant cells after the first four instructions. -/
def sr2lakqeC (g g' : ℕ → ℤ) (PB : ℕ) : Prop :=
  (∀ o < 12, g' o = g o) ∧ g' 12 = 0 ∧ g' 13 = 1 ∧ g' 14 = 17 ∧ g' 15 = ((PB + 40 : ℕ) : ℤ)

theorem sr2lakqe_E_of {g g' : ℕ → ℤ} (hE : sr2lakqeEI pre FR PB d R B St w1 w2 w3 g)
    (hC : sr2lakqeC g g' PB) : sr2lakqeE pre FR PB d R B St w1 w2 w3 g' := by
  obtain ⟨e0, e1, e4, e5, e6, e7, e8, e9, e10, e11⟩ := hE
  obtain ⟨hc, c12, c13, c14, c15⟩ := hC
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, c12, c13, c14, c15⟩ <;>
    first
    | (rw [hc 0 (by norm_num)]; assumption) | (rw [hc 1 (by norm_num)]; assumption)
    | (rw [hc 4 (by norm_num)]; assumption) | (rw [hc 5 (by norm_num)]; assumption)
    | (rw [hc 6 (by norm_num)]; assumption) | (rw [hc 7 (by norm_num)]; assumption)
    | (rw [hc 8 (by norm_num)]; assumption) | (rw [hc 9 (by norm_num)]; assumption)
    | (rw [hc 10 (by norm_num)]; assumption) | (rw [hc 11 (by norm_num)]; assumption)

theorem sr2lakqe_C_upd {g g' : ℕ → ℤ} (h : sr2lakqeC g g' PB) {o : ℕ} (ho : 16 ≤ o) (v : ℤ) :
    sr2lakqeC g (Function.update g' o v) PB := by
  obtain ⟨hc, c12, c13, c14, c15⟩ := h
  refine ⟨fun o' ho' => ?_, ?_, ?_, ?_, ?_⟩ <;> rw [Function.update_of_ne (by omega)]
  exacts [hc o' ho', c12, c13, c14, c15]

set_option maxHeartbeats 4000000 in
/-- **The setup.** -/
theorem sr2lakqe_init {g ν : ℕ → ℤ} (hE : sr2lakqeEI pre FR PB d R B St w1 w2 w3 g)
    (hO : Sr2lakqeOk pre FR PB d R B St w1 w2 w3 rad W S) :
    Sr2lakqkSq W S PB 40 sr2lakqePInit g ν (140 + 110 * d) fun g' ν' =>
      sr2lakqeE pre FR PB d R B St w1 w2 w3 g' ∧ g' 16 = ((17 ^ d - 1 : ℕ) : ℤ) ∧ g' 17 = 0 ∧
      (∀ x, x < PB + 40 → ν' x = ν x) ∧ sr2lakqeKar d PB 0 ν' := by
  have hE' := hE
  obtain ⟨e0, e1, e4, e5, e6, e7, e8, e9, e10, e11⟩ := hE'
  have hks := hO.ks
  have h17 : 1 ≤ 17 ^ d := Nat.one_le_pow _ _ (by norm_num)
  have hwm : 1 ≤ (w1 + w2 + w3 + 1) ^ R := Nat.one_le_pow _ _ (by omega)
  have hbig : 17 ^ d ≤ 17 ^ d * (w1 + w2 + w3 + 1) ^ R := Nat.le_mul_of_pos_right _ (by omega)
  unfold sr2lakqePInit
  simp only [seqL]
  refine sr2lakqe_sq_mono' (t := 10 + (10 + (10 + (15 + ((30 + d * ((20 + 15) + 30)) +
    (10 + ((30 + d * (15 + 30)) + (15 + (10 + 0))))))))) (by nlinarith) ?_
  refine sr2lakqe_ins_then (by decide) (by
    qeev; exact_mod_cast sr2lakqe_W hO (n := 0) (by omega)) ?_
  refine sr2lakqe_ins_then (by decide) (by
    qeev; exact_mod_cast sr2lakqe_W hO (n := 1) (by omega)) ?_
  refine sr2lakqe_ins_then (by decide) (by
    qeev; exact_mod_cast sr2lakqe_W hO (n := 17) (by omega)) ?_
  refine sr2lakqe_ins_then (by decide) (by
    qeev; rw [e4]; refine ⟨by exact_mod_cast sr2lakqe_W hO (n := 40) (by omega), ?_⟩
    rw [abs_of_nonneg (by positivity)]
    exact_mod_cast sr2lakqe_SW hO (n := PB + 40) (by omega)) ?_
  -- zero the array
  let I : ℕ → (ℕ → ℤ) → (ℕ → ℤ) → Prop := fun i g' ν' =>
    sr2lakqeC g g' PB ∧ (∀ x, x < PB + 40 → ν' x = ν x) ∧ ∀ i' < i, ν' (PB + 40 + i') = 0
  refine sr2lakqe_then (P₁ := I d) (sr2lakqk_sq_loop I (20 + 15) d (by norm_num) (by norm_num)
    (by qeev; exact e5) (by exact_mod_cast sr2lakqe_W hO (n := d + 1) (by omega)) ?_ ?_) ?_
  · refine ⟨⟨fun o ho => ?_, ?_, ?_, ?_, ?_⟩, fun x _ => rfl, fun i' hi' => absurd hi' (by omega)⟩
    · qeev; repeat rw [if_neg (by omega)]
    · qeev; try rfl
    · qeev; try rfl
    · qeev; try rfl
    · qeev; rw [e4]; push_cast; ring
  · rintro i hi g' ν' ⟨hC, hν, hz⟩ h22
    have h15 := hC.2.2.2.2
    have h12 := hC.2.1
    refine sr2lakqe_ins_then (by decide) (by
      qeev; rw [h15, h22, abs_of_nonneg (by positivity)]
      exact_mod_cast sr2lakqe_SW hO (n := PB + 40 + i) (by omega)) ?_
    refine sr2lakqk_sq_st (x := PB + 40 + i) (by norm_num) (by norm_num)
      (by qeev; rw [h15, h22]; push_cast; ring) (by omega) (by omega)
      ⟨sr2lakqe_C_upd (sr2lakqe_C_upd hC (by simp [Sr2lkriIns.o]) _) (by norm_num) _, fun x hx => ?_,
        fun i' hi' => ?_⟩
    · rw [Function.update_of_ne (by omega), hν x hx]
    · by_cases e : i' = i
      · subst e; rw [Function.update_self]; qeev; exact h12
      · rw [Function.update_of_ne (by omega)]; exact hz i' (by omega)
  · rintro g' ν' ⟨hC, hν, hz⟩
    have hE1 := sr2lakqe_E_of hE hC
    have h5 : g' 5 = d := hE1.2.2.2.1
    have h13 : g' 13 = 1 := hC.2.2.1
    refine sr2lakqe_ins_then (by decide) (by
      qeev; exact_mod_cast sr2lakqe_W hO (n := 1) (by omega)) ?_
    let J : ℕ → (ℕ → ℤ) → (ℕ → ℤ) → Prop := fun i g'' ν'' => ν'' = ν' ∧
      sr2lakqeC g g'' PB ∧ g'' 32 = ((17 ^ i : ℕ) : ℤ)
    refine sr2lakqe_then (P₁ := J d) (sr2lakqk_sq_loop J 15 d (by norm_num) (by norm_num)
      (by qeev; exact h5) (by exact_mod_cast sr2lakqe_W hO (n := d + 1) (by omega)) ?_ ?_) ?_
    · refine ⟨rfl, sr2lakqe_C_upd (sr2lakqe_C_upd hC (by simp [Sr2lkriIns.o]) _) (by norm_num) _, ?_⟩
      · qeev; simp
    · rintro i hi g'' ν'' ⟨hν', hC', h32⟩ h22
      have hpw : 17 ^ (i + 1) ≤ 17 ^ d := Nat.pow_le_pow_right (by norm_num) hi
      refine sr2lakqk_sq_ins (by decide) (by
        qeev; refine ⟨by exact_mod_cast sr2lakqe_W hO (n := 17) (by omega), ?_⟩
        rw [h32, abs_of_nonneg (by positivity)]
        exact_mod_cast sr2lakqe_W hO (n := 17 ^ i * 17) (by rw [← pow_succ]; omega))
        ⟨hν', sr2lakqe_C_upd (sr2lakqe_C_upd hC' (by simp [Sr2lkriIns.o]) _) (by norm_num) _, ?_⟩
      · qeev; rw [h32, pow_succ]; push_cast; ring
    · rintro g'' ν'' ⟨hν', hC', h32⟩
      subst ν''
      have h13' : g'' 13 = 1 := hC'.2.2.1
      have h17z : (1 : ℤ) ≤ ((17 ^ d : ℕ) : ℤ) := by exact_mod_cast h17
      refine sr2lakqe_sub_then (by norm_num) (by norm_num) (by norm_num) (by
        rw [h32, h13', abs_of_nonneg (by linarith)]
        exact le_trans (by linarith) (sr2lakqe_W hO (n := 17 ^ d) (by omega))) ?_
      refine sr2lakqe_ins_last (by decide) (by
        qeev; exact_mod_cast sr2lakqe_W hO (n := 0) (by omega))
        ⟨sr2lakqe_E_of hE (sr2lakqe_C_upd (sr2lakqe_C_upd hC' (by simp [Sr2lkriIns.o]) _) (by simp [Sr2lkriIns.o]) _),
          ?_, ?_, fun x hx => hν x hx, fun i' hi' => ?_⟩
      · qeev; rw [h32, h13']; push_cast [Nat.cast_sub h17]; ring
      · qeev; try rfl
      · rw [hz i' hi']; simp [sr2lakqkDg]

/-- **The time of the core.** -/
def sr2lakqeT (d R rad : ℕ) : ℕ :=
  140 + 110 * d + (30 + (17 ^ d - 1) * (sr2lakqeTB d R rad + 30))

set_option maxHeartbeats 4000000 in
/-- **The core program computes `sr2lakqeV`** (in cell `17`). -/
theorem sr2lakqe_core {g ν : ℕ → ℤ} (hE : sr2lakqeEI pre FR PB d R B St w1 w2 w3 g)
    (hN : sr2lakqeEN pre FR ν) (hO : Sr2lakqeOk pre FR PB d R B St w1 w2 w3 rad W S) :
    Sr2lakqkSq W S PB 40 sr2lakqeCore g ν (sr2lakqeT d R rad) fun g' _ =>
      g' 17 = (sr2lakqeV pre d B St R w1 w2 w3 : ℤ) := by
  have h17 : 1 ≤ 17 ^ d := Nat.one_le_pow _ _ (by norm_num)
  unfold sr2lakqeCore
  refine sr2lakqe_then (sr2lakqe_init hE hO) ?_
  rintro g0 ν0 ⟨hE0, h16, h170, hν0, hK0⟩
  have hN0 : sr2lakqeEN pre FR ν0 := fun s hs => by rw [hν0 _ (by have := hO.fr; omega)]; exact hN s hs
  let I : ℕ → (ℕ → ℤ) → (ℕ → ℤ) → Prop := fun j g' ν' =>
    (∀ o, o < 17 → g' o = g0 o) ∧ (∀ x, x < PB + 40 → ν' x = ν0 x) ∧ sr2lakqeKar d PB j ν' ∧
    g' 17 = ((∑ j' ∈ range j, ∏ r ∈ range R, sr2lakqeW pre d B St w1 w2 w3 r (j' + 1) : ℕ) : ℤ)
  refine sr2lakqk_sq_mono (sr2lakqk_sq_loop I (sr2lakqeTB d R rad) (17 ^ d - 1) (by norm_num)
    (by norm_num) h16 (by exact_mod_cast sr2lakqe_W hO (n := 17 ^ d - 1 + 1) (by
      have : 17 ^ d ≤ 17 ^ d * (w1 + w2 + w3 + 1) ^ R :=
        Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ (by omega))
      omega)) ?_ ?_) le_rfl ?_
  · refine ⟨fun o ho => ?_, fun x _ => rfl, hK0, ?_⟩
    · rw [Function.update_of_ne (by omega)]
    · rw [Function.update_of_ne (by omega), h170]; simp
  · rintro j hj g' ν' ⟨hg, hν, hK, h17'⟩ h18
    have hE' : sr2lakqeE pre FR PB d R B St w1 w2 w3 g' :=
      sr2lakqe_E_congr hE0 fun o ho => hg o (by omega)
    have hN' : sr2lakqeEN pre FR ν' := fun s hs => by
      rw [hν _ (by have := hO.fr; omega)]; exact hN0 s hs
    have hsl : ∑ j' ∈ range j, ∏ r ∈ range R, sr2lakqeW pre d B St w1 w2 w3 r (j' + 1) ≤
        j * (w1 + w2 + w3 + 1) ^ R := by
      calc _ ≤ ∑ _j' ∈ range j, (w1 + w2 + w3 + 1) ^ R :=
            sum_le_sum fun j' _ => sr2lakqe_prod_le _ _
        _ = j * (w1 + w2 + w3 + 1) ^ R := by simp
    refine sr2lakqk_sq_mono (sr2lakqe_body (rad := rad) (j := j) hE' hN' hK hO (by omega)
      (by rw [h17']; positivity) (by rw [h17']; exact_mod_cast hsl)) le_rfl ?_
    rintro g'' ν'' ⟨hg2, hν2, hK2, h17''⟩
    refine ⟨fun o ho => ?_, fun x hx => ?_, hK2, ?_⟩
    · rw [Function.update_of_ne (by omega), hg2 o (Or.inl ho), hg o ho]
    · rw [hν2 x hx, hν x hx]
    · rw [Function.update_of_ne (by omega), h17'', h17', sum_range_succ]; push_cast; ring
  · rintro g' ν' ⟨-, -, -, h⟩
    rw [h]; rfl

end Core

/-! ## 10. The bridge: sums over coefficient vectors as sums over codes -/

section Bridge

variable {nd : ℕ} (pre : List ℕ) {d R : ℕ} (B St w1 w2 w3 : ℕ)

theorem sr2lakqe_free_iff (ι : Fin d → Fin nd) (r : ℕ)
    (hι : ∀ i, (ι i).val = B + r * St + i.val) (kk : ℕ) :
    Sr2lakqrFree pre ι (sr2lakqkK d kk) ↔ sr2lakqeFr pre d B St r kk := by
  unfold Sr2lakqrFree sr2lakqeFr sr2lakqkK
  constructor
  · rintro ⟨i, h1, h2⟩
    rw [hι] at h1
    exact ⟨i.val, i.isLt, h1, (sr2lakqk_cast_ne_zero (sr2lakqk_dg_lt _ _)).1 h2⟩
  · rintro ⟨i, hi, h1, h2⟩
    refine ⟨⟨i, hi⟩, ?_, (sr2lakqk_cast_ne_zero (sr2lakqk_dg_lt _ _)).2 h2⟩
    rw [hι]; exact h1

theorem sr2lakqe_fix_eq (ι : Fin d → Fin nd) (r : ℕ)
    (hι : ∀ i, (ι i).val = B + r * St + i.val) (kk : ℕ) :
    sr2lakqrFix pre ι (sr2lakqkK d kk) = ((sr2lakqeSum pre d B St r kk : ℕ) : ZMod 17) := by
  unfold sr2lakqrFix sr2lakqkK sr2lakqeSum
  have e : ∀ i ∈ range d, (if B + r * St + i < pre.length then
      pre.getD (B + r * St + i) 0 % 17 * sr2lakqkDg kk i else 0) =
      pre.getD (B + r * St + i) 0 % 17 * sr2lakqkDg kk i := fun i _ => by
    split_ifs with h
    · rfl
    · rw [List.getD_eq_default _ _ (by omega)]; simp
  rw [sum_congr rfl e]
  push_cast
  rw [← Fin.sum_univ_eq_sum_range (fun i => ((pre.getD (B + r * St + i) 0 % 17 : ℕ) : ZMod 17) *
    ((sr2lakqkDg kk i : ℕ) : ZMod 17))]
  refine sum_congr rfl fun i _ => ?_
  rw [hι, mul_comm]

/-- **The bridge**: a weighted sum over `k ≠ 0` with row weights given by the free/fixed
cases is `sr2lakqeV`. -/
theorem sr2lakqe_bridge (ι : Fin R → Fin d → Fin nd)
    (hι : ∀ r i, (ι r i).val = B + r.val * St + i.val)
    (Wf : (Fin d → ZMod 17) → Fin R → ℕ)
    (h1 : ∀ k r, Sr2lakqrFree pre (ι r) k → Wf k r = w1)
    (h2 : ∀ k r, ¬ Sr2lakqrFree pre (ι r) k → sr2lakqrFix pre (ι r) k = 0 → Wf k r = w2)
    (h3 : ∀ k r, ¬ Sr2lakqrFree pre (ι r) k → sr2lakqrFix pre (ι r) k ≠ 0 → Wf k r = w3) :
    ∑ k ∈ (univ : Finset (Fin d → ZMod 17)).erase 0, ∏ r, Wf k r =
      sr2lakqeV pre d B St R w1 w2 w3 := by
  have key : ∀ kk (r : Fin R), Wf (sr2lakqkK d kk) r = sr2lakqeW pre d B St w1 w2 w3 r.val kk := by
    intro kk r
    have hF := sr2lakqe_free_iff pre B St (ι r) r.val (hι r) kk
    have hS := sr2lakqe_fix_eq pre B St (ι r) r.val (hι r) kk
    unfold sr2lakqeW
    by_cases hf : sr2lakqeFr pre d B St r.val kk
    · rw [if_pos hf]; exact h1 _ _ (hF.2 hf)
    · rw [if_neg hf]
      have hz : (((sr2lakqeSum pre d B St r.val kk : ℕ) : ZMod 17) = 0) ↔
          sr2lakqeSum pre d B St r.val kk % 17 = 0 := by
        rw [ZMod.natCast_eq_zero_iff]; exact Nat.dvd_iff_mod_eq_zero
      by_cases h0 : sr2lakqeSum pre d B St r.val kk % 17 = 0
      · rw [if_pos h0]; exact h2 _ _ (fun h => hf (hF.1 h)) (by rw [hS]; exact hz.2 h0)
      · rw [if_neg h0]; exact h3 _ _ (fun h => hf (hF.1 h)) (by rw [hS]; exact fun h => h0 (hz.1 h))
  apply Nat.cast_injective (R := ℚ)
  push_cast
  rw [sr2lakqk_sum_erase d (fun k => ∏ r, (Wf k r : ℚ))]
  unfold sr2lakqeV
  push_cast
  refine sum_congr rfl fun j _ => ?_
  rw [← Fin.prod_univ_eq_prod_range (fun r => (sr2lakqeW pre d B St w1 w2 w3 r (j + 1) : ℚ)) R]
  refine prod_congr rfl fun r _ => ?_
  rw [key]

end Bridge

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
# W16(a) affine kind RAM, pe engine: the PI test, exact value (`ModSr2LayAffineKindRamQI`)

Prefix `sr2lakqi`. The P-injectivity test `sr2ltpiT φ = Σ_{k ≠ 0} [Q k = 0]` (`Q` = the `z₀`-columns
of the pure matrix, `RHO × dZ`). Its conditional mean factors over the rows (`sr2lakqg_prod`), and
each row is a linear form (`sr2lakqr_row`). With the row weight
`sr2lakqiW pre k r = 1` (a free digit with `k_j ≠ 0`), `17` (fixed sum `0`), `0` (fixed sum `≠ 0`):

* **`sr2lakqi_eq`**: `meanQ(sr2ltpiT, pre) · 17^RHO = sr2lakqiF lay pre = Σ_{k ≠ 0} Π_r W`;
-/

namespace APSPResearch.Modular.SharedRows

open Finset

/-- Linearity of the conditional mean over any finite index set. -/
theorem sr2lakqi_mean_sumT {nd rad : ℕ} {ι : Type*} (pre : List ℕ) (s : Finset ι)
    (g : ι → (Fin nd → Fin rad) → ℚ) :
    sr2lakrMeanQ (fun φ => ∑ t ∈ s, g t φ) pre = ∑ t ∈ s, sr2lakrMeanQ (g t) pre := by
  unfold sr2lakrMeanQ
  rw [sum_comm, sum_div]

section PI

variable (lay : Sr2lakLay)

/-- The digit indices of row `r` of `Q`. -/
def sr2lakqiIx (r : Fin lay.RHO) (j : Fin lay.dZ) : Fin (sr2lagND lay) :=
  sr2lthkIQ lay (finProdFinEquiv (r, j))

theorem sr2lakqiIx_val (r : Fin lay.RHO) (j : Fin lay.dZ) :
    (sr2lakqiIx lay r j).val = sr2lagOffP lay + r.val * lay.dIn + (lay.dX + j.val) :=
  sr2lthkIQ_val lay r j

theorem sr2lakqiIx_inj {r r' : Fin lay.RHO} {j j' : Fin lay.dZ}
    (h : sr2lakqiIx lay r j = sr2lakqiIx lay r' j') : r = r' ∧ j = j' := by
  have := finProdFinEquiv.injective (sr2lthkIQ_inj lay h)
  exact ⟨(Prod.ext_iff.1 this).1, (Prod.ext_iff.1 this).2⟩

/-- The row weight `17 · Pr[Q_r k = 0 | pre]`. -/
noncomputable def sr2lakqiW (pre : List ℕ) (k : Fin lay.dZ → ZMod 17) (r : Fin lay.RHO) : ℕ := by
  classical
  exact if Sr2lakqrFree pre (sr2lakqiIx lay r) k then 1
    else if sr2lakqrFix pre (sr2lakqiIx lay r) k = 0 then 17 else 0

/-- **The exact numerator** of the PI test. -/
noncomputable def sr2lakqiF (pre : List ℕ) : ℕ :=
  ∑ k ∈ (univ : Finset (Fin lay.dZ → ZMod 17)).erase 0, ∏ r : Fin lay.RHO, sr2lakqiW lay pre k r

variable {lay}

/-- The row indicator as a linear form. -/
theorem sr2lakqi_row_form (φ : Sr2lakDig lay) (k : Fin lay.dZ → ZMod 17) (r : Fin lay.RHO) :
    srMat17Hom (sr2lthkQ φ) k r = sr2lakqrForm (sr2lakqiIx lay r) k φ := by
  rw [srMat17Hom_apply]
  unfold sr2lakqrForm sr2lthkQ sr2lthkQM sr2lakqiIx
  refine sum_congr rfl fun j _ => ?_
  ring

/-- The row function at a natural index (`1` beyond `RHO`). -/
noncomputable def sr2lakqiRowF (k : Fin lay.dZ → ZMod 17) (j : ℕ) (φ : Sr2lakDig lay) : ℚ :=
  if h : j < lay.RHO then
    (if sr2lakqrForm (sr2lakqiIx lay ⟨j, h⟩) k φ = 0 then 1 else 0)
  else 1

/-- The digit set of row `j`. -/
def sr2lakqiS (lay : Sr2lakLay) (j : ℕ) : Finset ℕ :=
  if h : j < lay.RHO then univ.image fun i : Fin lay.dZ => (sr2lakqiIx lay ⟨j, h⟩ i).val else ∅

theorem sr2lakqi_S_disj : ∀ j < lay.RHO, ∀ k < lay.RHO, j ≠ k →
    Disjoint (sr2lakqiS lay j) (sr2lakqiS lay k) := by
  intro j hj k hk hne
  unfold sr2lakqiS
  rw [dif_pos hj, dif_pos hk, disjoint_left]
  intro x hx hx'
  obtain ⟨i, -, rfl⟩ := mem_image.1 hx
  obtain ⟨i', -, h⟩ := mem_image.1 hx'
  have := (sr2lakqiIx_inj lay (Fin.ext h)).1
  exact hne (congrArg Fin.val this).symm

theorem sr2lakqi_dep (k : Fin lay.dZ → ZMod 17) :
    ∀ j < lay.RHO, Sr2lakqgDep (sr2lakqiS lay j) (sr2lakqiRowF k j) := by
  intro j hj φ ψ h
  unfold sr2lakqiRowF
  rw [dif_pos hj, dif_pos hj]
  have e : sr2lakqrForm (sr2lakqiIx lay ⟨j, hj⟩) k φ = sr2lakqrForm (sr2lakqiIx lay ⟨j, hj⟩) k ψ := by
    unfold sr2lakqrForm
    refine sum_congr rfl fun i _ => ?_
    rw [h _ (by unfold sr2lakqiS; rw [dif_pos hj]; exact mem_image.2 ⟨i, mem_univ _, rfl⟩)]
  rw [e]

/-- The test as a sum of row products. -/
theorem sr2lakqi_T_eq (φ : Sr2lakDig lay) :
    sr2ltpiT φ = ∑ k ∈ (univ : Finset (Fin lay.dZ → ZMod 17)).erase 0,
      ∏ j ∈ range lay.RHO, sr2lakqiRowF k j φ := by
  unfold sr2ltpiT
  refine sum_congr rfl fun k _ => ?_
  rw [← Fin.prod_univ_eq_prod_range (fun j => sr2lakqiRowF k j φ)]
  simp only [sr2lakqiRowF, Fin.is_lt, dif_pos]
  by_cases h : srMat17Hom (sr2lthkQ φ) k = 0
  · rw [if_pos h]
    refine (prod_eq_one fun r _ => ?_).symm
    rw [if_pos]
    rw [← sr2lakqi_row_form]
    exact congrFun h r
  · rw [if_neg h]
    obtain ⟨r, hr⟩ : ∃ r, srMat17Hom (sr2lthkQ φ) k r ≠ 0 := by
      by_contra hc; push_neg at hc; exact h (funext hc)
    refine (prod_eq_zero (mem_univ r) ?_).symm
    rw [if_neg]
    rw [← sr2lakqi_row_form]; exact hr

/-- **Exact value of the PI test.** -/
theorem sr2lakqi_eq (pre : List ℕ) (hlen : pre.length ≤ sr2lagND lay)
    (hlt : ∀ x ∈ pre, x < sr2lagRad lay) :
    sr2lakrMeanQ (sr2ltpiT (lay := lay)) pre * (sr2lakqIDen lay : ℚ) = (sr2lakqiF lay pre : ℚ) := by
  classical
  have hrad := sr2ltk_rad_pos lay
  have h17 := sr2ltk_17_dvd_rad lay
  rw [show (sr2ltpiT (lay := lay)) = fun φ => ∑ k ∈ (univ : Finset (Fin lay.dZ → ZMod 17)).erase 0,
      ∏ j ∈ range lay.RHO, sr2lakqiRowF k j φ from funext sr2lakqi_T_eq]
  rw [sr2lakqi_mean_sumT, sum_mul]
  unfold sr2lakqiF
  push_cast
  refine sum_congr rfl fun k _ => ?_
  rw [sr2lakqg_prod_done hrad pre hlen hlt lay.RHO (sr2lakqiS lay) sr2lakqi_S_disj
    (sr2lakqiRowF k) (sr2lakqi_dep k)]
  unfold sr2lakqIDen
  push_cast
  rw [← Fin.prod_univ_eq_prod_range (fun j => sr2lakrMeanQ (sr2lakqiRowF k j) pre),
    ← Fin.prod_const, ← prod_mul_distrib]
  refine prod_congr rfl fun r _ => ?_
  have e : sr2lakqiRowF k r.val = fun φ : Sr2lakDig lay =>
      if sr2lakqrForm (sr2lakqiIx lay r) k φ = 0 then (1 : ℚ) else 0 := by
    funext φ; unfold sr2lakqiRowF; rw [dif_pos r.isLt]
  rw [e, sr2lakqr_row hrad h17 pre hlen hlt (sr2lakqiIx lay r)
    (fun j j' h => (sr2lakqiIx_inj lay h).2) k 0]
  unfold sr2lakqiW
  split_ifs <;> norm_num

end PI

theorem sr2lakqi_int_done : stub_pi% @sr2lakqi_int.stmt := by
  intro S L n η N es hη hdom numR numI numJ w nP inst π pre hlen hlt
  have h := sr2lakqi_eq pre hlen hlt
  unfold sr2lakqValI sr2lakqA
  rw [h, Nat.floor_natCast]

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
# W16(a) affine kind RAM, pe engine: the X test, exact value (`ModSr2LayAffineKindRamQX`)

Prefix `sr2lakqx`. The fixed-section fixed-fraction test
`sr2lateX φ = Σ_{x ≠ 0} #{w : F x w = w} / 2^{17 mF}`. The fixed count factors over the sites
(`2^17` at shift `0`, `2` otherwise), the shifts `e_s = (E x)_s` are rows of `E`, and the rows are
on disjoint digit sets. With the site weight
`sr2lakqxW pre x s = 2^17 + 32` (free), `17 · 2^17` (fixed shift `0`), `34` (fixed shift `≠ 0`):

* **`sr2lakqx_eq`**: `meanQ(sr2lateX, pre) · (17 · 2^17)^mF = sr2lakqxF lay pre = Σ_{x≠0} Π_s W`;
-/

namespace APSPResearch.Modular.SharedRows

open Finset

/-- Fixed words of one shift. -/
theorem sr2lakqx_cnt (t : ZMod 17) :
    ((univ.filter fun u : SrWord17 => srShift17ActWord t u = u).card : ℚ) =
      2 + (2 ^ 17 - 2) * (if t = 0 then 1 else 0) := by
  by_cases h : t = 0
  · subst h
    rw [if_pos rfl]
    have h0 : ∀ u : SrWord17, srShift17ActWord 0 u = u := fun u => by
      funext j; simp [srShift17ActWord]
    have : (univ.filter fun u : SrWord17 => srShift17ActWord 0 u = u) = univ :=
      filter_true_of_mem fun u _ => h0 u
    rw [this, card_univ]
    simp [SrWord17, ZMod.card]
    norm_num
  · rw [srShift17_fix_card h, if_neg h]; norm_num

section X

variable (lay : Sr2lakLay)

/-- The digit indices of row `s` of `E`. -/
def sr2lakqxIx (s : Fin lay.mF) (i : Fin lay.dX) : Fin (sr2lagND lay) :=
  sr2ltkIE lay (finProdFinEquiv (s, i))

theorem sr2lakqxIx_val (s : Fin lay.mF) (i : Fin lay.dX) :
    (sr2lakqxIx lay s i).val = i.val + lay.dX * s.val := by
  simp [sr2lakqxIx, sr2ltkIE]

theorem sr2lakqxIx_inj {s s' : Fin lay.mF} {i i' : Fin lay.dX}
    (h : sr2lakqxIx lay s i = sr2lakqxIx lay s' i') : s = s' ∧ i = i' := by
  have := finProdFinEquiv.injective (sr2ltkIE_inj lay h)
  exact ⟨(Prod.ext_iff.1 this).1, (Prod.ext_iff.1 this).2⟩

/-- The site weight `17 · 2^17 · E[cnt(e_s)/2^17 | pre]`. -/
noncomputable def sr2lakqxW (pre : List ℕ) (x : Fin lay.dX → ZMod 17) (s : Fin lay.mF) : ℕ := by
  classical
  exact if Sr2lakqrFree pre (sr2lakqxIx lay s) x then 2 ^ 17 + 32
    else if sr2lakqrFix pre (sr2lakqxIx lay s) x = 0 then 17 * 2 ^ 17 else 34

/-- **The exact numerator** of the X test. -/
noncomputable def sr2lakqxF (pre : List ℕ) : ℕ :=
  ∑ x ∈ (univ : Finset (Fin lay.dX → ZMod 17)).erase 0, ∏ s : Fin lay.mF, sr2lakqxW lay pre x s

variable {lay}

/-- The site shift as a linear form. -/
theorem sr2lakqx_shift_form (φ : Sr2lakDig lay) (x : Fin lay.dX → ZMod 17) (s : Fin lay.mF) :
    sr2lagPF φ x s = sr2lakqrForm (sr2lakqxIx lay s) x φ := by
  rw [sr2ltk_PF_eq, srMat17Hom_apply]
  unfold sr2lakqrForm sr2ltkEM sr2lakqxIx
  refine sum_congr rfl fun j _ => ?_
  ring

/-- The site factor at a natural index (`1` beyond `mF`). -/
noncomputable def sr2lakqxRowF (x : Fin lay.dX → ZMod 17) (j : ℕ) (φ : Sr2lakDig lay) : ℚ :=
  if h : j < lay.mF then
    ((univ.filter fun u : SrWord17 =>
      srShift17ActWord (sr2lakqrForm (sr2lakqxIx lay ⟨j, h⟩) x φ) u = u).card : ℚ) / 2 ^ 17
  else 1

/-- The digit set of row `j`. -/
def sr2lakqxS (lay : Sr2lakLay) (j : ℕ) : Finset ℕ :=
  if h : j < lay.mF then univ.image fun i : Fin lay.dX => (sr2lakqxIx lay ⟨j, h⟩ i).val else ∅

theorem sr2lakqx_S_disj : ∀ j < lay.mF, ∀ k < lay.mF, j ≠ k →
    Disjoint (sr2lakqxS lay j) (sr2lakqxS lay k) := by
  intro j hj k hk hne
  unfold sr2lakqxS
  rw [dif_pos hj, dif_pos hk, disjoint_left]
  intro y hy hy'
  obtain ⟨i, -, rfl⟩ := mem_image.1 hy
  obtain ⟨i', -, h⟩ := mem_image.1 hy'
  have := (sr2lakqxIx_inj lay (Fin.ext h)).1
  exact hne (congrArg Fin.val this).symm

theorem sr2lakqx_dep (x : Fin lay.dX → ZMod 17) :
    ∀ j < lay.mF, Sr2lakqgDep (sr2lakqxS lay j) (sr2lakqxRowF x j) := by
  intro j hj φ ψ h
  unfold sr2lakqxRowF
  rw [dif_pos hj, dif_pos hj]
  have e : sr2lakqrForm (sr2lakqxIx lay ⟨j, hj⟩) x φ =
      sr2lakqrForm (sr2lakqxIx lay ⟨j, hj⟩) x ψ := by
    unfold sr2lakqrForm
    refine sum_congr rfl fun i _ => ?_
    rw [h _ (by unfold sr2lakqxS; rw [dif_pos hj]; exact mem_image.2 ⟨i, mem_univ _, rfl⟩)]
  rw [e]

/-- The fixed count factors over the sites. -/
theorem sr2lakqx_fix_card (e : Fin lay.mF → ZMod 17) :
    ((univ.filter fun w : SrSites17 lay.mF => (fun s => srShift17ActWord (e s) (w s)) = w).card) =
      ∏ s, (univ.filter fun u : SrWord17 => srShift17ActWord (e s) u = u).card := by
  rw [← Fintype.card_piFinset]
  congr 1
  ext w
  simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
  exact funext_iff

/-- The test as a sum of site products. -/
theorem sr2lakqx_T_eq (φ : Sr2lakDig lay) :
    sr2lateX φ = ∑ x ∈ (univ : Finset (Fin lay.dX → ZMod 17)).erase 0,
      ∏ j ∈ range lay.mF, sr2lakqxRowF x j φ := by
  unfold sr2lateX
  rw [sum_div]
  refine sum_congr rfl fun x _ => ?_
  rw [← Fin.prod_univ_eq_prod_range (fun j => sr2lakqxRowF x j φ)]
  simp only [sr2lakqxRowF, Fin.is_lt, dif_pos, Fin.eta]
  have hc := sr2lakqx_fix_card (lay := lay) (fun s => sr2lagPF φ x s)
  have hF : ∀ w : SrSites17 lay.mF,
      (srPrime17Action (sr2lagPF φ) (sr2lagPFO φ) (sr2lagPO φ)).F x w =
        fun s => srShift17ActWord (sr2lagPF φ x s) (w s) := fun w => rfl
  simp_rw [hF]
  rw [hc, prod_div_distrib, Fin.prod_const]
  push_cast
  congr 1
  · refine prod_congr rfl fun s _ => ?_
    rw [sr2lakqx_shift_form]
  · rw [← pow_mul]

/-- **Exact value of the X test.** -/
theorem sr2lakqx_eq (pre : List ℕ) (hlen : pre.length ≤ sr2lagND lay)
    (hlt : ∀ x ∈ pre, x < sr2lagRad lay) :
    sr2lakrMeanQ (sr2lateX (lay := lay)) pre * (sr2lakqXDen lay : ℚ) = (sr2lakqxF lay pre : ℚ) := by
  classical
  have hrad := sr2ltk_rad_pos lay
  have h17 := sr2ltk_17_dvd_rad lay
  rw [show (sr2lateX (lay := lay)) = fun φ => ∑ x ∈ (univ : Finset (Fin lay.dX → ZMod 17)).erase 0,
      ∏ j ∈ range lay.mF, sr2lakqxRowF x j φ from funext sr2lakqx_T_eq]
  rw [sr2lakqi_mean_sumT, sum_mul]
  unfold sr2lakqxF
  push_cast
  refine sum_congr rfl fun x _ => ?_
  rw [sr2lakqg_prod_done hrad pre hlen hlt lay.mF (sr2lakqxS lay) sr2lakqx_S_disj
    (sr2lakqxRowF x) (sr2lakqx_dep x)]
  unfold sr2lakqXDen
  push_cast
  rw [← Fin.prod_univ_eq_prod_range (fun j => sr2lakrMeanQ (sr2lakqxRowF x j) pre),
    ← Fin.prod_const, ← prod_mul_distrib]
  refine prod_congr rfl fun s _ => ?_
  have e : sr2lakqxRowF x s.val = fun φ : Sr2lakDig lay =>
      (2 / 2 ^ 17 : ℚ) + ((2 ^ 17 - 2) / 2 ^ 17) *
        (if sr2lakqrForm (sr2lakqxIx lay s) x φ = 0 then (1 : ℚ) else 0) := by
    funext φ; unfold sr2lakqxRowF; rw [dif_pos s.isLt, sr2lakqx_cnt]; ring
  have hmean : sr2lakrMeanQ (sr2lakqxRowF x s.val) pre =
      (2 / 2 ^ 17 : ℚ) + ((2 ^ 17 - 2) / 2 ^ 17) *
        sr2lakrMeanQ (fun φ : Sr2lakDig lay =>
          if sr2lakqrForm (sr2lakqxIx lay s) x φ = 0 then (1 : ℚ) else 0) pre := by
    rw [e]
    unfold sr2lakrMeanQ
    rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum]
    have hc := sr2lakqg_card_pos hrad pre hlen hlt
    field_simp
  rw [hmean, sr2lakqr_row hrad h17 pre hlen hlt (sr2lakqxIx lay s)
    (fun j j' h => (sr2lakqxIx_inj lay h).2) x 0]
  unfold sr2lakqxW
  split_ifs <;> norm_num

end X

theorem sr2lakqx_int_done : stub_pi% @sr2lakqx_int.stmt := by
  intro S L n η N es hη hdom numR numI numJ w nP inst π pre hlen hlt
  have h := sr2lakqx_eq pre hlen hlt
  unfold sr2lakqValX sr2lakqA
  rw [h, Nat.floor_natCast]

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
# W16(a) affine kind RAM, pe engine: the PI and X procedures (`ModSr2LayAffineKindRamQEP`)

Prefix `sr2lakqep`. The procedure body is `sr2lnkrtEdBw 5 4 5 iDiv iPow iLog 17 (seq pro core)`
(ModSr2LayNestedKindRamEdBw). Its args are `[|pre|, FR, LAY, MT, SC]`, and the block base is
`PB = SC`. The prologue `pro` reads the row geometry from the layout record at `LAY`. The core
`sr2lakqeCore` (ModSr2LayAffineKindRamQE) then sums over the codes.

* **`sr2lakqep_meets`**: the generic wrapper. If the prologue sets the inputs, the procedure returns
  `sr2lakqeV` and keeps every cell below `SC`.
* **`sr2lakqep_pi_meets`**: the PI test. It returns `sr2lakqiF lay pre`
  (`= meanQ(PI, pre) · 17^RHO`, `sr2lakqi_eq`).
* **`sr2lakqep_x_meets`**: the X test. It returns `sr2lakqxF lay pre`.

What these give, as hypotheses, is a word `≥ sr2lakqeWb` and space `SC + 40 + d`. Their
uniform bounds in `N` (for `Sr2lakqProc.need`) are separate.
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset Sr2lnkreiP Sr2lkriIns

/-! ## 1. The layout header -/

theorem sr2lakqep_hdr {lay : Sr2lakLay} {ν : ℕ → ℤ} {LAY : ℕ} (h : Seg ν LAY (sr2lakqLay lay))
    {i : ℕ} (hi : i < 28) : ν (LAY + i) = (((sr2lakqHdr lay).getD i 0 : ℕ) : ℤ) := by
  have hl : i < (sr2lakqLay lay).length := by
    unfold sr2lakqLay; simp only [List.length_map, List.length_append]
    rw [sr2lakqHdr_length]; unfold sr2lakqHW; omega
  rw [h i hl]
  have h28 : i < (sr2lakqHdr lay).length := by rw [sr2lakqHdr_length]; unfold sr2lakqHW; omega
  unfold sr2lakqLay
  simp only [List.map_append]
  rw [List.getElem_append_left (by simpa using h28), List.getElem_map,
    List.getD_eq_getElem _ _ h28]

theorem sr2lakqep_lay_len (lay : Sr2lakLay) : 28 ≤ (sr2lakqLay lay).length := by
  unfold sr2lakqLay; simp only [List.length_map, List.length_append]
  rw [sr2lakqHdr_length]; unfold sr2lakqHW; omega

/-! ## 2. The generic wrapper -/

section Wrap

variable {lim : Limits} {P : Program} {p iDiv iPow iLog dp : ℕ}

/-- The procedure time. -/
def sr2lakqepT (tp d R rad : ℕ) : ℕ := 50 + (tp + sr2lakqeT d R rad) + 10

set_option maxHeartbeats 2000000 in
/-- **The generic wrapper.** -/
theorem sr2lakqep_meets {pro : Sr2lnkreiP}
    (hp : P[p]? = some (sr2lnkrtEdBw 5 4 5 iDiv iPow iLog 17 (.seq pro sr2lakqeCore)))
    (hdiv : P[iDiv]? = some srDivNatBody) (hpow : P[iPow]? = some paPow2Body)
    (hlog : P[iLog]? = some srLog2Body) (hwf : pro.Wf 40)
    {pre : List ℕ} {FR LAY MT SC d R B St w1 w2 w3 rad tp : ℕ} {μ : ℕ → ℤ}
    (hpro : ∀ g ν : ℕ → ℤ, g 0 = pre.length → g 1 = FR → g 2 = LAY → g 4 = SC →
      (∀ x < SC, ν x = μ x) → Sr2lakqkSq lim.word lim.space SC 40 pro g ν tp fun g' ν' =>
        sr2lakqeEI pre FR SC d R B St w1 w2 w3 g' ∧ ν' = ν)
    (hdig : Sr2lcDigitsAt μ FR pre)
    (hO : Sr2lakqeOk pre FR SC d R B St w1 w2 w3 rad lim.word lim.space) (hd : dp < lim.depth) :
    Meets lim P p dp [(pre.length : ℤ), (FR : ℤ), (LAY : ℤ), (MT : ℤ), (SC : ℤ)] μ
      (sr2lakqepT tp d R rad) fun res μ' =>
        res = (sr2lakqeV pre d B St R w1 w2 w3 : ℤ) ∧ ∀ a < SC, μ' a = μ a := by
  set args : List ℤ := [(pre.length : ℤ), (FR : ℤ), (LAY : ℤ), (MT : ℤ), (SC : ℤ)] with hargs
  set μ0 := sr2lnkrtEdIn SC args μ with hμ0
  have hks := hO.ks
  have hfr := hO.fr
  have hout : ∀ x < SC, μ0 x = μ x := fun x hx => sr2lnkrtEd_in_out (Or.inl hx)
  have hget : ∀ i (hi : i < 5), μ0 (SC + i) = args.getD i 0 := fun i hi =>
    sr2lnkrtEd_in_get (by simpa [hargs] using hi)
  set g0 : ℕ → ℤ := fun o => μ0 (SC + o) with hg0
  have hRep : Sr2lakqkRep SC 40 μ0 g0 μ0 := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  have hEN : sr2lakqeEN pre FR μ0 := fun s hs => by
    rw [hout _ (by omega), hdig s hs, List.getD_eq_getElem]
  have hsq : Sr2lakqkSq lim.word lim.space SC 40 (.seq pro sr2lakqeCore) g0 μ0
      (tp + sr2lakqeT d R rad) fun g' _ => g' 17 = (sr2lakqeV pre d B St R w1 w2 w3 : ℤ) :=
    sr2lakqk_sq_seq (hpro g0 μ0 (by simp [hg0, hget 0 (by norm_num), hargs])
      (by simp [hg0, hget 1 (by norm_num), hargs]) (by simp [hg0, hget 2 (by norm_num), hargs])
      (by simp [hg0, hget 4 (by norm_num), hargs]) hout)
      fun g' ν' ⟨hEI, hν⟩ => by subst hν; exact sr2lakqe_core hEI hEN hO
  obtain ⟨hok, hT, ⟨g', ν', hrep, hv⟩, hkeep⟩ := hsq μ0 hRep
  have hm := sr2lnkrtEdBw_meets (lim := lim) (dp := dp) hp hdiv hpow hlog (args := args)
    (by simp [hargs]) (by norm_num) (by simp [hargs]) le_rfl (by norm_num) (by norm_num)
    (by omega) hO.sw hd ⟨hwf, sr2lakqe_core_wf⟩ hok
  rw [← hμ0] at hm
  refine hm.mono (by unfold sr2lnkrtEdBwT sr2lakqepT; omega) fun res μ' ⟨h1, h2⟩ => ⟨?_, ?_⟩
  · rw [h2, hrep.1 17 (by norm_num), hv]
  · intro a ha; rw [h1, hkeep a ha, hout a ha]

end Wrap

/-! ## 3. The PI test -/

/-- The PI prologue: `d = dZ`, `R = RHO`, `B = OffP + dX`, `St = dIn`, `w = (1, 17, 0)`. -/
def sr2lakqepProPI : Sr2lnkreiP :=
  seqL [ins (addc 26 2 2), ld 5 26, ins (addc 26 2 10), ld 6 26, ins (addc 26 2 12), ld 7 26,
    ins (addc 26 2 1), ld 29 26, ins (add 7 7 29), ins (addc 26 2 11), ld 8 26,
    ins (cst 9 1), ins (cst 10 17), ins (cst 11 0)]

theorem sr2lakqep_proPI_wf : sr2lakqepProPI.Wf 40 := by
  simp [sr2lakqepProPI, Sr2lnkreiP.Wf, seqL, Sr2lkriIns.offs]

/-- The PI word bound. -/
def sr2lakqepOkPI (lay : Sr2lakLay) (pre : List ℕ) (FR SC : ℕ) (W : ℤ) (S : ℕ) : Prop :=
  Sr2lakqeOk pre FR SC lay.dZ lay.RHO (sr2lagOffP lay + lay.dX) lay.dIn 1 17 0 (sr2lagRad lay) W S

set_option maxHeartbeats 4000000 in
theorem sr2lakqep_proPI_spec {lay : Sr2lakLay} {pre : List ℕ} {FR LAY SC : ℕ} {W : ℤ} {S : ℕ}
    {g ν : ℕ → ℤ} (h0 : g 0 = pre.length) (h1 : g 1 = FR) (h2 : g 2 = LAY) (h4 : g 4 = SC)
    (hlay : Seg ν LAY (sr2lakqLay lay)) (hLAY : LAY + 28 ≤ SC)
    (hO : sr2lakqepOkPI lay pre FR SC W S) :
    Sr2lakqkSq W S SC 40 sr2lakqepProPI g ν 210 fun g' ν' =>
      sr2lakqeEI pre FR SC lay.dZ lay.RHO (sr2lagOffP lay + lay.dX) lay.dIn 1 17 0 g' ∧ ν' = ν := by
  have hks := hO.ks
  have hW := hO.wb
  have hSW := hO.sw
  have hL : ∀ i, i < 28 → ((LAY + i : ℕ) : ℤ) ≤ W := fun i hi =>
    sr2lakqe_SW hO (n := LAY + i) (by omega)
  have v1 := sr2lakqep_hdr hlay (i := 1) (by norm_num)
  have v2 := sr2lakqep_hdr hlay (i := 2) (by norm_num)
  have v10 := sr2lakqep_hdr hlay (i := 10) (by norm_num)
  have v11 := sr2lakqep_hdr hlay (i := 11) (by norm_num)
  have v12 := sr2lakqep_hdr hlay (i := 12) (by norm_num)
  simp only [sr2lakqHdr, List.getD_cons_succ, List.getD_cons_zero] at v1 v2 v10 v11 v12
  unfold sr2lakqepProPI
  simp only [seqL]
  refine sr2lakqe_sq_mono' (t := 15 + (15 + (15 + (15 + (15 + (15 + (15 + (15 + (20 + (15 +
    (15 + (10 + (10 + (10 + 0)))))))))))))) (by norm_num) ?_
  refine sr2lakqe_ins_then (by decide) (by
    qeev; rw [h2]; refine ⟨by exact_mod_cast sr2lakqe_W hO (n := 2) (by omega), ?_⟩
    rw [abs_of_nonneg (by positivity)]; exact_mod_cast hL 2 (by norm_num)) ?_
  refine sr2lakqe_ld_then (x := LAY + 2) (by norm_num) (by norm_num)
    (by qeev; rw [h2]; push_cast; ring) (by omega) (by omega) ?_
  refine sr2lakqe_ins_then (by decide) (by
    qeev; rw [h2]; refine ⟨by exact_mod_cast sr2lakqe_W hO (n := 10) (by omega), ?_⟩
    rw [abs_of_nonneg (by positivity)]; exact_mod_cast hL 10 (by norm_num)) ?_
  refine sr2lakqe_ld_then (x := LAY + 10) (by norm_num) (by norm_num)
    (by qeev; rw [h2]; push_cast; ring) (by omega) (by omega) ?_
  refine sr2lakqe_ins_then (by decide) (by
    qeev; rw [h2]; refine ⟨by exact_mod_cast sr2lakqe_W hO (n := 12) (by omega), ?_⟩
    rw [abs_of_nonneg (by positivity)]; exact_mod_cast hL 12 (by norm_num)) ?_
  refine sr2lakqe_ld_then (x := LAY + 12) (by norm_num) (by norm_num)
    (by qeev; rw [h2]; push_cast; ring) (by omega) (by omega) ?_
  refine sr2lakqe_ins_then (by decide) (by
    qeev; rw [h2]; refine ⟨by exact_mod_cast sr2lakqe_W hO (n := 1) (by omega), ?_⟩
    rw [abs_of_nonneg (by positivity)]; exact_mod_cast hL 1 (by norm_num)) ?_
  refine sr2lakqe_ld_then (x := LAY + 1) (by norm_num) (by norm_num)
    (by qeev; rw [h2]; push_cast; ring) (by omega) (by omega) ?_
  refine sr2lakqe_ins_then (by decide) (by
    qeev; rw [v12, v1, abs_of_nonneg (by positivity)]
    exact_mod_cast sr2lakqe_W hO (n := sr2lagOffP lay + lay.dX) (by omega)) ?_
  refine sr2lakqe_ins_then (by decide) (by
    qeev; rw [h2]; refine ⟨by exact_mod_cast sr2lakqe_W hO (n := 11) (by omega), ?_⟩
    rw [abs_of_nonneg (by positivity)]; exact_mod_cast hL 11 (by norm_num)) ?_
  refine sr2lakqe_ld_then (x := LAY + 11) (by norm_num) (by norm_num)
    (by qeev; rw [h2]; push_cast; ring) (by omega) (by omega) ?_
  refine sr2lakqe_ins_then (by decide) (by
    qeev; exact_mod_cast sr2lakqe_W hO (n := 1) (by omega)) ?_
  refine sr2lakqe_ins_then (by decide) (by
    qeev; exact_mod_cast sr2lakqe_W hO (n := 17) (by omega)) ?_
  refine sr2lakqe_ins_then (by decide) (by
    qeev; exact_mod_cast sr2lakqe_W hO (n := 0) (by omega)) ?_
  refine sr2lakqk_sq_skip ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, rfl⟩
  · qeev; exact h0
  · qeev; exact h1
  · qeev; exact h4
  · qeev; exact v2
  · qeev; exact v10
  · qeev; rw [v12, v1]; push_cast; ring
  · qeev; exact v11
  · qeev; try rfl
  · qeev; try rfl
  · qeev; try rfl

theorem sr2lakqep_seg_of {ν μ : ℕ → ℤ} {LAY SC : ℕ} {l : List ℤ} (h : Seg μ LAY l)
    (hl : LAY + l.length ≤ SC) (hν : ∀ x < SC, ν x = μ x) : Seg ν LAY l := fun i hi => by
  rw [hν _ (by omega)]; exact h i hi

/-- **The PI numerator as a code sum.** -/
theorem sr2lakqep_pi_val (lay : Sr2lakLay) (pre : List ℕ) :
    sr2lakqiF lay pre = sr2lakqeV pre lay.dZ (sr2lagOffP lay + lay.dX) lay.dIn lay.RHO 1 17 0 := by
  unfold sr2lakqiF
  refine sr2lakqe_bridge pre _ _ 1 17 0 (sr2lakqiIx lay) (fun r i => ?_) (sr2lakqiW lay pre)
    (fun k r hf => ?_) (fun k r hf h0 => ?_) (fun k r hf h0 => ?_)
  · rw [sr2lakqiIx_val]; ring
  · unfold sr2lakqiW; rw [if_pos hf]
  · unfold sr2lakqiW; rw [if_neg hf, if_pos h0]
  · unfold sr2lakqiW; rw [if_neg hf, if_neg h0]

section PI

variable {lim : Limits} {P : Program} {p iDiv iPow iLog dp : ℕ}

/-- **The PI procedure.** -/
theorem sr2lakqep_pi_meets
    (hp : P[p]? = some (sr2lnkrtEdBw 5 4 5 iDiv iPow iLog 17 (.seq sr2lakqepProPI sr2lakqeCore)))
    (hdiv : P[iDiv]? = some srDivNatBody) (hpow : P[iPow]? = some paPow2Body)
    (hlog : P[iLog]? = some srLog2Body) {lay : Sr2lakLay} {pre : List ℕ} {FR LAY MT SC : ℕ}
    {μ : ℕ → ℤ} (hdig : Sr2lcDigitsAt μ FR pre) (hlay : Seg μ LAY (sr2lakqLay lay))
    (hLAY : LAY + (sr2lakqLay lay).length ≤ SC)
    (hO : sr2lakqepOkPI lay pre FR SC lim.word lim.space) (hd : dp < lim.depth) :
    Meets lim P p dp [(pre.length : ℤ), (FR : ℤ), (LAY : ℤ), (MT : ℤ), (SC : ℤ)] μ
      (sr2lakqepT 210 lay.dZ lay.RHO (sr2lagRad lay)) fun res μ' =>
        res = (sr2lakqiF lay pre : ℤ) ∧ ∀ a < SC, μ' a = μ a := by
  have h28 := sr2lakqep_lay_len lay
  refine (sr2lakqep_meets hp hdiv hpow hlog sr2lakqep_proPI_wf
    (fun g ν h0 h1 h2 h4 hν => sr2lakqep_proPI_spec h0 h1 h2 h4
      (sr2lakqep_seg_of hlay hLAY hν) (by omega) hO) hdig hO hd).mono le_rfl
    fun res μ' ⟨h1, h2⟩ => ⟨by rw [h1, sr2lakqep_pi_val], h2⟩

end PI

/-! ## 4. The X test -/

/-- The X prologue: `d = dX`, `R = mF`, `B = 0`, `St = dX`, `w = (2^17 + 32, 17·2^17, 34)`. -/
def sr2lakqepProX : Sr2lnkreiP :=
  seqL [ins (addc 26 2 1), ld 5 26, ins (addc 26 2 8), ld 6 26, ins (cst 7 0), ins (addc 8 5 0),
    ins (cst 9 (2 ^ 17 + 32)), ins (cst 10 (17 * 2 ^ 17)), ins (cst 11 34)]

theorem sr2lakqep_proX_wf : sr2lakqepProX.Wf 40 := by
  simp [sr2lakqepProX, Sr2lnkreiP.Wf, seqL, Sr2lkriIns.offs]

/-- The X word bound. -/
def sr2lakqepOkX (lay : Sr2lakLay) (pre : List ℕ) (FR SC : ℕ) (W : ℤ) (S : ℕ) : Prop :=
  Sr2lakqeOk pre FR SC lay.dX lay.mF 0 lay.dX (2 ^ 17 + 32) (17 * 2 ^ 17) 34 (sr2lagRad lay) W S ∧
    (2 ^ 22 : ℤ) ≤ W

set_option maxHeartbeats 4000000 in
theorem sr2lakqep_proX_spec {lay : Sr2lakLay} {pre : List ℕ} {FR LAY SC : ℕ} {W : ℤ} {S : ℕ}
    {g ν : ℕ → ℤ} (h0 : g 0 = pre.length) (h1 : g 1 = FR) (h2 : g 2 = LAY) (h4 : g 4 = SC)
    (hlay : Seg ν LAY (sr2lakqLay lay)) (hLAY : LAY + 28 ≤ SC)
    (hOX : sr2lakqepOkX lay pre FR SC W S) :
    Sr2lakqkSq W S SC 40 sr2lakqepProX g ν 115 fun g' ν' =>
      sr2lakqeEI pre FR SC lay.dX lay.mF 0 lay.dX (2 ^ 17 + 32) (17 * 2 ^ 17) 34 g' ∧ ν' = ν := by
  obtain ⟨hO, h22⟩ := hOX
  have hks := hO.ks
  have hL : ∀ i, i < 28 → ((LAY + i : ℕ) : ℤ) ≤ W := fun i hi =>
    sr2lakqe_SW hO (n := LAY + i) (by omega)
  have v1 := sr2lakqep_hdr hlay (i := 1) (by norm_num)
  have v8 := sr2lakqep_hdr hlay (i := 8) (by norm_num)
  simp only [sr2lakqHdr, List.getD_cons_succ, List.getD_cons_zero] at v1 v8
  unfold sr2lakqepProX
  simp only [seqL]
  refine sr2lakqe_sq_mono' (t := 15 + (15 + (15 + (15 + (10 + (15 + (10 + (10 + (10 +
    0))))))))) (by norm_num) ?_
  refine sr2lakqe_ins_then (by decide) (by
    qeev; rw [h2]; refine ⟨by exact_mod_cast sr2lakqe_W hO (n := 1) (by omega), ?_⟩
    rw [abs_of_nonneg (by positivity)]; exact_mod_cast hL 1 (by norm_num)) ?_
  refine sr2lakqe_ld_then (x := LAY + 1) (by norm_num) (by norm_num)
    (by qeev; rw [h2]; push_cast; ring) (by omega) (by omega) ?_
  refine sr2lakqe_ins_then (by decide) (by
    qeev; rw [h2]; refine ⟨by exact_mod_cast sr2lakqe_W hO (n := 8) (by omega), ?_⟩
    rw [abs_of_nonneg (by positivity)]; exact_mod_cast hL 8 (by norm_num)) ?_
  refine sr2lakqe_ld_then (x := LAY + 8) (by norm_num) (by norm_num)
    (by qeev; rw [h2]; push_cast; ring) (by omega) (by omega) ?_
  refine sr2lakqe_ins_then (by decide) (by
    qeev; exact_mod_cast sr2lakqe_W hO (n := 0) (by omega)) ?_
  refine sr2lakqe_ins_then (by decide) (by
    qeev; rw [v1]; refine ⟨by exact_mod_cast sr2lakqe_W hO (n := 0) (by omega), ?_⟩
    simp only [Nat.cast_zero, add_zero]
    rw [abs_of_nonneg (by positivity)]
    exact_mod_cast sr2lakqe_W hO (n := lay.dX) (by omega)) ?_
  refine sr2lakqe_ins_then (by decide) (by qeev; push_cast; linarith) ?_
  refine sr2lakqe_ins_then (by decide) (by qeev; push_cast; linarith) ?_
  refine sr2lakqe_ins_then (by decide) (by qeev; push_cast; linarith) ?_
  refine sr2lakqk_sq_skip ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, rfl⟩
  · qeev; exact h0
  · qeev; exact h1
  · qeev; exact h4
  · qeev; exact v1
  · qeev; exact v8
  · qeev; try rfl
  · qeev; rw [v1]; simp
  · qeev; try rfl
  · qeev; try rfl
  · qeev; try rfl

/-- **The X numerator as a code sum.** -/
theorem sr2lakqep_x_val (lay : Sr2lakLay) (pre : List ℕ) :
    sr2lakqxF lay pre =
      sr2lakqeV pre lay.dX 0 lay.dX lay.mF (2 ^ 17 + 32) (17 * 2 ^ 17) 34 := by
  unfold sr2lakqxF
  refine sr2lakqe_bridge pre _ _ _ _ _ (sr2lakqxIx lay) (fun r i => ?_) (sr2lakqxW lay pre)
    (fun k r hf => ?_) (fun k r hf h0 => ?_) (fun k r hf h0 => ?_)
  · rw [sr2lakqxIx_val]; ring
  · unfold sr2lakqxW; rw [if_pos hf]
  · unfold sr2lakqxW; rw [if_neg hf, if_pos h0]
  · unfold sr2lakqxW; rw [if_neg hf, if_neg h0]

section X

variable {lim : Limits} {P : Program} {p iDiv iPow iLog dp : ℕ}

/-- **The X procedure.** -/
theorem sr2lakqep_x_meets
    (hp : P[p]? = some (sr2lnkrtEdBw 5 4 5 iDiv iPow iLog 17 (.seq sr2lakqepProX sr2lakqeCore)))
    (hdiv : P[iDiv]? = some srDivNatBody) (hpow : P[iPow]? = some paPow2Body)
    (hlog : P[iLog]? = some srLog2Body) {lay : Sr2lakLay} {pre : List ℕ} {FR LAY MT SC : ℕ}
    {μ : ℕ → ℤ} (hdig : Sr2lcDigitsAt μ FR pre) (hlay : Seg μ LAY (sr2lakqLay lay))
    (hLAY : LAY + (sr2lakqLay lay).length ≤ SC)
    (hO : sr2lakqepOkX lay pre FR SC lim.word lim.space) (hd : dp < lim.depth) :
    Meets lim P p dp [(pre.length : ℤ), (FR : ℤ), (LAY : ℤ), (MT : ℤ), (SC : ℤ)] μ
      (sr2lakqepT 115 lay.dX lay.mF (sr2lagRad lay)) fun res μ' =>
        res = (sr2lakqxF lay pre : ℤ) ∧ ∀ a < SC, μ' a = μ a := by
  have h28 := sr2lakqep_lay_len lay
  refine (sr2lakqep_meets hp hdiv hpow hlog sr2lakqep_proX_wf
    (fun g ν h0 h1 h2 h4 hν => sr2lakqep_proX_spec h0 h1 h2 h4
      (sr2lakqep_seg_of hlay hLAY hν) (by omega) hO) hdig hO.1 hd).mono le_rfl
    fun res μ' ⟨h1, h2⟩ => ⟨by rw [h1, sr2lakqep_x_val], h2⟩

end X

end APSPResearch.Modular.SharedRows

end
end

section

-- proof-shrink (CSE: depth-sharing compression of theorem proofs)
set_option cse true
set_option cse.minSize 8

-- proof-shrink (ShrinkTac: lincert + omega.gen + omegadecide + ringshrink)
set_option lincert true
set_option omega.gen true
set_option omegadecide true
set_option ringshrink true


@[expose] public section


/-!
# W16(a) affine kind RAM, point data: the name-key table KEY (`ModSr2LayAffineKindRamFrPtsKey`)

Prefix `sr2lakptKy`. RankB (`sr2lakptRb_meets`) reads `KEY[c] = sr2lakptRbK lay c =
NmK (Dec mO c)` for `c < 2^{17 mO}`. Per block `β`:

* the block code `x_β = (c / 2^{17 off β}) % 2^{17 nO β}` decodes to the block's part of the
  word (`sr2lakpt_blkW_dec`: `BlkW (Dec mO c) β = Dec nO (x_β)`);
* the name is a lookup in a per-type constant table (`sr2lakptLNT τ`, the local names of all
  `2^{17 nO}` local words; dense types give `0`), selected by a chain of type tests
  (`sr2lakptLnC`, depends only on `lay.tys`), so only the selected table enters the word bound.

`sr2lakptKyE lay` (env `[n, OUT, PB, CTX, c]`, LAY at `CTX + 2`) sums the names times
`2^{17 off β}` with long division (`sr2lnkrexmLdiv`/`Lmd`). `sr2lakptKey_meets` is the fill
(`sr2lakrfx_meets`). The expression depends on `lay` only through `nTy` and `tys`.
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset Sr2lnkrexE

/-! ## 1. Block codes -/

section Blk

variable {lay : Sr2lakLay}

theorem sr2lakptKy_digit (m c : ℕ) (i : Fin m) (hc : c < (2 ^ 17) ^ m) :
    ((finFunctionFinEquiv.symm (Fin.ofNat _ c : Fin ((2 ^ 17) ^ m))) i : ℕ) =
      c / (2 ^ 17) ^ (i : ℕ) % 2 ^ 17 := by
  rw [finFunctionFinEquiv_symm_apply_val, Fin.val_ofNat, Nat.mod_eq_of_lt hc]

theorem sr2lakptKy_mod_div (y B q n : ℕ) (hq : q < n) :
    y % B ^ n / B ^ q % B = y / B ^ q % B := by
  have e : B ^ n = B ^ q * B ^ (n - q) := by rw [← pow_add]; congr 1; omega
  rw [e, Nat.mod_mul_right_div_self]
  exact Nat.mod_mod_of_dvd _ (dvd_pow_self B (by omega))

theorem sr2lakptKy_off_le {β : ℕ} (hβ : β < lay.nB) :
    lay.off (·.nO) β + (lay.ty β).nO ≤ lay.mO := by
  rw [← sr2lakpt_off_succ]
  exact sr2lakpt_off_mono lay _ hβ

/-- **The block part of a decoded word** is the decoded block code. -/
theorem sr2lakpt_blkW_dec {β c : ℕ} (hβ : β < lay.nB) (hc : c < (2 ^ 17) ^ lay.mO) :
    sr2lagBlkW (sr2lakptDec lay.mO c) β =
      sr2lakptDec (lay.ty β).nO (c / 2 ^ (17 * lay.off (·.nO) β) % 2 ^ (17 * (lay.ty β).nO)) := by
  have hle := sr2lakptKy_off_le hβ
  funext q
  have hq : lay.off (·.nO) β + q.val < lay.mO := by have := q.isLt; omega
  unfold sr2lagBlkW
  rw [dite_cond_eq_true (eq_true hq)]
  unfold sr2lakptDec
  congr 1
  apply Fin.ext
  have hx : c / 2 ^ (17 * lay.off (·.nO) β) % 2 ^ (17 * (lay.ty β).nO) <
      (2 ^ 17) ^ (lay.ty β).nO := by
    rw [← pow_mul]; exact Nat.mod_lt _ (by positivity)
  rw [sr2lakptKy_digit _ _ _ hc, sr2lakptKy_digit _ _ _ hx, Fin.val_mk]
  have e1 : 2 ^ (17 * (lay.ty β).nO) = (2 ^ 17) ^ (lay.ty β).nO := pow_mul _ _ _
  rw [e1, sr2lakptKy_mod_div _ _ _ _ q.isLt, Nat.div_div_eq_div_mul, pow_mul, ← pow_add]

end Blk

/-! ## 2. The local name tables -/

section Tab

/-- Local names are below `2^{17 nO}`. -/
theorem sr2lakptKy_lnameT_lt (τ : Sr2lakTy) (w : SrSites17 τ.nO) :
    sr2lagLNameT τ w < 2 ^ (17 * τ.nO) := by
  unfold sr2lagLNameT
  have hc := sr2lakpt_codeS_lt τ.nO (sr2lagLRepT τ w)
  rw [← pow_mul] at hc
  refine lt_of_le_of_lt ?_ hc
  calc _ ≤ (range (sr2lagCodeS _ (sr2lagLRepT τ w))).card :=
        card_le_card_of_injOn (sr2lagCodeS _) (fun r hr => by
          simp only [coe_filter, Set.mem_setOf_eq] at hr
          simpa using hr.2)
          (fun a _ b _ h => sr2lagCodeS_inj _ h)
    _ = _ := card_range _

/-- The local name table of a type (all zero for dense types). -/
def sr2lakptLNT (τ : Sr2lakTy) : List ℕ :=
  (List.range (2 ^ (17 * τ.nO))).map fun x =>
    if τ.dense then 0 else sr2lagLNameT τ (sr2lakptDec τ.nO x)

theorem sr2lakptKy_lnt_len (τ : Sr2lakTy) : (sr2lakptLNT τ).length = 2 ^ (17 * τ.nO) := by
  simp [sr2lakptLNT]

theorem sr2lakptKy_lnt_get (τ : Sr2lakTy) {x : ℕ} (hx : x < 2 ^ (17 * τ.nO)) :
    (sr2lakptLNT τ).getD x 0 = if τ.dense then 0 else sr2lagLNameT τ (sr2lakptDec τ.nO x) := by
  unfold sr2lakptLNT
  rw [List.getD_eq_getElem _ _ (by simpa using hx)]; simp

theorem sr2lakptKy_lnt_mem (τ : Sr2lakTy) {y : ℕ} (hy : y ∈ sr2lakptLNT τ) :
    y < 2 ^ (17 * τ.nO) := by
  unfold sr2lakptLNT at hy
  obtain ⟨x, -, rfl⟩ := List.mem_map.1 hy
  split_ifs
  · positivity
  · exact sr2lakptKy_lnameT_lt τ _

/-- **The type-test chain**: `k` tests starting at type `j`; the type at level `a`, the local
code at level `b`. -/
def sr2lakptLnC (tys : ℕ → Sr2lakTy) (a b : ℕ) : ℕ → ℕ → Sr2lnkrexE
  | 0, _ => c 0
  | k + 1, j => eq (v a) (c j) (tab (sr2lakptLNT (tys j)) (v b)) (sr2lakptLnC tys a b k (j + 1))

/-- The constant bounding the chain's lookups: all table lengths. -/
def sr2lakptLnK (nTy : ℕ) (tys : ℕ → Sr2lakTy) : ℕ := ∑ j ∈ range nTy, 2 ^ (17 * (tys j).nO)

theorem sr2lakptKy_lnK_ge {nTy : ℕ} (tys : ℕ → Sr2lakTy) {j : ℕ} (hj : j < nTy) :
    2 ^ (17 * (tys j).nO) ≤ sr2lakptLnK nTy tys :=
  single_le_sum (f := fun j => 2 ^ (17 * (tys j).nO)) (fun _ _ => Nat.zero_le _)
    (mem_range.2 hj)

variable {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ}

/-- **The value of the chain.** -/
theorem sr2lakptKy_lnC (tys : ℕ → Sr2lakTy) {a b : ℕ} {env : List ℕ} {t x M : ℕ}
    (ha : a < env.length) (hta : env.getD a 0 = t) (hb : b < env.length) (hxb : env.getD b 0 = x)
    (hx : x < 2 ^ (17 * (tys t).nO)) (hW : ((2 ^ (17 * (tys t).nO) + t + x : ℕ) : ℤ) ≤ W) :
    ∀ k j, j ≤ t → t < j + k → (∀ i, j ≤ i → i < j + k → 2 ^ (17 * (tys i).nO) ≤ M) →
      Sr2lnkrexG W S PB D ν (sr2lakptLnC tys a b k j) env
        (if (tys t).dense then 0 else sr2lagLNameT (tys t) (sr2lakptDec (tys t).nO x))
        (40 * k + 15 * (M + 1) + 50)
  | 0, j, h1, h2, _ => absurd h2 (by omega)
  | k + 1, j, h1, h2, hM => by
    have hWn : ∀ n : ℕ, n ≤ 2 ^ (17 * (tys t).nO) + t + x → (n : ℤ) ≤ W := fun n hn =>
      le_trans (by exact_mod_cast hn) hW
    have Gt := Sr2lnkrexG.vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) ha hta
      (hWn t (by omega))
    have Gj := Sr2lnkrexG.c (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := env)
      (n := j) (hWn j (by omega))
    have Ge := Sr2lnkrexG.eq (p := tab (sr2lakptLNT (tys j)) (v b))
      (q := sr2lakptLnC tys a b k (j + 1))
      (vp := if (tys t).dense then 0 else sr2lagLNameT (tys t) (sr2lakptDec (tys t).nO x))
      (vq := if (tys t).dense then 0 else sr2lagLNameT (tys t) (sr2lakptDec (tys t).nO x))
      (tp := 15 + 15 * (M + 1)) (tq := 40 * k + 15 * (M + 1) + 50) Gt Gj
      (fun he => by
        subst he
        have Gx := Sr2lnkrexG.vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) hb hxb
          (hWn x (by omega))
        have G := Sr2lnkrexG.tab (l := sr2lakptLNT (tys t)) Gx
          (fun y hy => hWn y (by have := sr2lakptKy_lnt_mem _ hy; omega))
          (by rw [sr2lakptKy_lnt_len]; exact hWn _ (by omega))
        rw [sr2lakptKy_lnt_get _ hx, sr2lakptKy_lnt_len] at G
        refine G.mono ?_
        have := hM t le_rfl (by omega)
        omega)
      (fun he => sr2lakptKy_lnC tys ha hta hb hxb hx hW k (j + 1) (by omega) (by omega)
        fun i h1 h2 => hM i (by omega) (by omega))
    rw [ite_self] at Ge
    refine Ge.mono ?_
    omega

end Tab

/-! ## 3. The key expression -/

section Expr

variable (lay : Sr2lakLay)

/-- The block body (env `[n, OUT, PB, CTX, c, LAY, β]`): levels `7` block record, `8` type,
`9` `2^{17 off}`, `10` `2^{17 nO}`, `11` the block code. -/
def sr2lakptKyB : Sr2lnkrexE :=
  lett (add (v 5) (add (c 28) (mul (c 18) (v 6)))) <|
  lett (ld (v 7)) <|
  lett (pow2 (mul (c 17) (ld (add (v 7) (c 2))))) <|
  lett (pow2 (mul (c 17) (tab (sr2lakptTab lay (·.nO)) (v 8)))) <|
  lett (sr2lnkrexmLmd 11 (sr2lnkrexmLdiv 11 (v 4) (v 9)) (v 10)) <|
  mul (sr2lakptLnC lay.tys 8 11 lay.nTy 0) (v 9)

/-- **The key expression** (env `[n, OUT, PB, CTX, c]`, `CTX[2] = LAY`). -/
def sr2lakptKyE : Sr2lnkrexE :=
  lett (ld (add (v 3) (c 2))) <| red .sum (ld (add (v 5) (c 0))) (c 0) (sr2lakptKyB lay)

/-- The long-division time at the largest arguments. -/
def sr2lakptKyL : ℕ := sr2lnkrexmLdT (2 ^ (17 * lay.mO)) (2 ^ (17 * lay.mO))

/-- Time of the block body. -/
def sr2lakptKyBT : ℕ :=
  1000 + 510 * lay.mO + 55 * lay.nTy + 2 * sr2lakptKyL lay + 15 * sr2lakptLnK lay.nTy lay.tys

/-- Time of the key expression. -/
def sr2lakptKyT : ℕ := 200 + lay.nB * (sr2lakptKyBT lay + 50)

end Expr

section Val

variable {lay : Sr2lakLay} {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ}

theorem sr2lakptKy_nmB {β c : ℕ} (hβ : β < lay.nB) (hc : c < (2 ^ 17) ^ lay.mO) :
    sr2lakptNmB (sr2lakptDec lay.mO c) β =
      if (lay.ty β).dense then 0 else sr2lagLNameT (lay.ty β) (sr2lakptDec (lay.ty β).nO
        (c / 2 ^ (17 * lay.off (·.nO) β) % 2 ^ (17 * (lay.ty β).nO))) := by
  unfold sr2lakptNmB
  rw [sr2lakpt_blkW_dec hβ hc]
  rfl

theorem sr2lakptKy_pow_le {a b : ℕ} (h : a ≤ b) : 2 ^ a ≤ 2 ^ b :=
  Nat.pow_le_pow_right (by norm_num) h

set_option maxHeartbeats 4000000 in
/-- **The value of the block body.** -/
theorem sr2lakptKy_body {n OUT CTX LAY c β K : ℕ} (hβ : β < lay.nB)
    (hc : c < (2 ^ 17) ^ lay.mO)
    (hlay : Seg ν LAY (sr2lakqLay lay)) (hLP : LAY + (28 + 18 * lay.nB) ≤ PB) (hPS : PB ≤ S)
    (hty : ∀ β < lay.nB, lay.blkTy β < lay.nTy)
    (hK : ∀ j < lay.nTy, (lay.tys j).nO ≤ K) (hTK : lay.nTy + 1 ≤ K)
    (hW : ((S + 2 * K + 64 * 2 ^ (17 * lay.mO) + 64 : ℕ) : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν (sr2lakptKyB lay) [n, OUT, PB, CTX, c, LAY, β]
      (sr2lakptNmB (sr2lakptDec lay.mO c) β * 2 ^ sr2lakptNmO (sr2lakptNmW lay) β)
      (sr2lakptKyBT lay) := by
  have hcX : c < 2 ^ (17 * lay.mO) := by rw [pow_mul]; exact hc
  have hWn : ∀ x : ℕ, x ≤ S + 2 * K + 64 * 2 ^ (17 * lay.mO) + 64 → (x : ℤ) ≤ W := fun x hx =>
    le_trans (by exact_mod_cast hx) hW
  have hle := sr2lakptKy_off_le hβ
  have hmX : 17 * lay.mO < 2 ^ (17 * lay.mO) := Nat.lt_two_pow_self
  have hPX : 2 ^ (17 * lay.off (·.nO) β) ≤ 2 ^ (17 * lay.mO) := sr2lakptKy_pow_le (by omega)
  have hQX : 2 ^ (17 * (lay.ty β).nO) ≤ 2 ^ (17 * lay.mO) := sr2lakptKy_pow_le (by omega)
  have hP0 : 1 ≤ 2 ^ (17 * lay.off (·.nO) β) := Nat.one_le_two_pow
  have hQ0 : 1 ≤ 2 ^ (17 * (lay.ty β).nO) := Nat.one_le_two_pow
  have hTy := hty β hβ
  -- level 7: the block record
  have G7 := Sr2lnkrexG.add (Sr2lnkrexG.vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
    (env := [n, OUT, PB, CTX, c, LAY, β]) (k := 5) (y := LAY) (by simp) (by simp)
    (hWn _ (by omega))) (Sr2lnkrexG.add (Sr2lnkrexG.c (hWn 28 (by omega)))
      (Sr2lnkrexG.mul (Sr2lnkrexG.c (hWn 18 (by omega)))
        (Sr2lnkrexG.vat (k := 6) (y := β) (by simp) (by simp) (hWn _ (by omega)))
        (hWn _ (by omega))) (hWn _ (by omega))) (hWn _ (by omega))
  have rT : ν (LAY + (28 + 18 * β)) = (lay.blkTy β : ℤ) := by
    have := sr2lakqk_seg_blk hlay hβ (e := 0) (by norm_num)
    simp only [Nat.add_zero] at this; rw [this]; rfl
  have rO : ν (LAY + (28 + 18 * β) + 2) = (lay.off (·.nO) β : ℤ) := by
    rw [show LAY + (28 + 18 * β) + 2 = LAY + (28 + 18 * β + 2) by omega,
      sr2lakqk_seg_blk hlay hβ (by norm_num)]; rfl
  -- level 8: the type
  have G8 := Sr2lnkrexG.ldv (Sr2lnkrexG.vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
    (env := [n, OUT, PB, CTX, c, LAY, β] ++ [LAY + (28 + 18 * β)]) (k := 7)
    (y := LAY + (28 + 18 * β)) (by simp) (by simp) (hWn _ (by omega))) (by omega)
    (Or.inl (by omega)) rT (hWn _ (by omega))
  -- level 9: 2^{17 off}
  have G9 := Sr2lnkrexG.pow2 (Sr2lnkrexG.mul (Sr2lnkrexG.c (hWn 17 (by omega)))
    (Sr2lnkrexG.ldv (Sr2lnkrexG.add (Sr2lnkrexG.vat (W := W) (S := S) (PB := PB) (D := D)
      (ν := ν) (env := [n, OUT, PB, CTX, c, LAY, β] ++ [LAY + (28 + 18 * β)] ++ [lay.blkTy β])
      (k := 7) (y := LAY + (28 + 18 * β)) (by simp) (by simp) (hWn _ (by omega)))
      (Sr2lnkrexG.c (hWn 2 (by omega))) (hWn _ (by omega)))
      (by omega) (Or.inl (by omega)) rO (hWn _ (by omega))) (hWn _ (by omega)))
      (hWn _ (by omega))
  -- level 10: 2^{17 nO}
  have Gtb := Sr2lnkrexG.tab (l := sr2lakptTab lay (·.nO)) (Sr2lnkrexG.vat (W := W) (S := S)
      (PB := PB) (D := D) (ν := ν) (env := [n, OUT, PB, CTX, c, LAY, β] ++
        [LAY + (28 + 18 * β)] ++ [lay.blkTy β] ++ [2 ^ (17 * lay.off (·.nO) β)]) (k := 8)
      (y := lay.blkTy β) (by simp) (by simp) (hWn _ (by omega)))
    (fun y hy => by
      unfold sr2lakptTab at hy
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hy
      exact hWn _ (by have := hK j (List.mem_range.1 hj); dsimp only; omega))
    (by rw [sr2lakpt_tab_len]; exact hWn _ (by omega))
  rw [sr2lakpt_tab_get lay _ hTy] at Gtb
  have G10 := Sr2lnkrexG.pow2 (Sr2lnkrexG.mul (Sr2lnkrexG.c (hWn 17 (by omega))) Gtb
    (hWn _ (by show 17 * (lay.ty β).nO ≤ _; omega))) (hWn _ (by
      show 2 ^ (17 * (lay.ty β).nO) + 17 * (lay.ty β).nO + 1 ≤ _; omega))
  -- level 11: the block code
  have Gd := Sr2lnkrexG.ldiv (ℓ := 11) (env := [n, OUT, PB, CTX, c, LAY, β] ++
      [LAY + (28 + 18 * β)] ++ [lay.blkTy β] ++ [2 ^ (17 * lay.off (·.nO) β)] ++
      [2 ^ (17 * (lay.ty β).nO)])
    (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (by simp)
    (Sr2lnkrexG.vat (k := 4) (y := c) (by simp) (by simp) (hWn _ (by omega)))
    (Sr2lnkrexG.vat (k := 9) (y := 2 ^ (17 * lay.off (·.nO) β)) (by simp) (by simp)
      (hWn _ (by omega))) hP0 (hWn _ (by omega))
  have hcP : c / 2 ^ (17 * lay.off (·.nO) β) ≤ c := Nat.div_le_self _ _
  have Gm := Sr2lnkrexG.lmd (ℓ := 11) (by simp) Gd (Sr2lnkrexG.vat (k := 10)
    (y := 2 ^ (17 * (lay.ty β).nO)) (by simp) (by simp) (hWn _ (by omega))) hQ0
    (hWn _ (by omega))
  have hxQ : c / 2 ^ (17 * lay.off (·.nO) β) % 2 ^ (17 * (lay.ty β).nO) <
      2 ^ (17 * (lay.ty β).nO) := Nat.mod_lt _ (by omega)
  -- the name
  have Gn := sr2lakptKy_lnC (W := W) (S := S) (PB := PB) (D := D) (ν := ν) lay.tys (a := 8)
    (b := 11) (env := [n, OUT, PB, CTX, c, LAY, β] ++
      [LAY + (28 + 18 * β)] ++ [lay.blkTy β] ++ [2 ^ (17 * lay.off (·.nO) β)] ++
      [2 ^ (17 * (lay.ty β).nO)] ++
      [c / 2 ^ (17 * lay.off (·.nO) β) % 2 ^ (17 * (lay.ty β).nO)])
    (t := lay.blkTy β) (x := c / 2 ^ (17 * lay.off (·.nO) β) % 2 ^ (17 * (lay.ty β).nO))
    (M := sr2lakptLnK lay.nTy lay.tys) (by simp) (by simp) (by simp) (by simp) hxQ
    (hWn _ (by show 2 ^ (17 * (lay.ty β).nO) + lay.blkTy β + _ ≤ _; omega)) lay.nTy 0
    (by omega) (by omega) (fun i _ hi => sr2lakptKy_lnK_ge lay.tys (by omega))
  have hnm := sr2lakptKy_nmB hβ hc
  have hnmlt := sr2lakpt_nm_lt (sr2lakptDec lay.mO c) β
  unfold sr2lakptNmW at hnmlt
  have hty' : lay.tys (lay.blkTy β) = lay.ty β := rfl
  rw [hty', ← hnm] at Gn
  have hNP : sr2lakptNmB (sr2lakptDec lay.mO c) β * 2 ^ (17 * lay.off (·.nO) β) ≤
      2 ^ (17 * lay.mO) := by
    have h1 : sr2lakptNmB (sr2lakptDec lay.mO c) β * 2 ^ (17 * lay.off (·.nO) β) ≤
        2 ^ (17 * (lay.ty β).nO) * 2 ^ (17 * lay.off (·.nO) β) :=
      Nat.mul_le_mul_right _ hnmlt.le
    have h2 : 2 ^ (17 * (lay.ty β).nO) * 2 ^ (17 * lay.off (·.nO) β) ≤ 2 ^ (17 * lay.mO) := by
      rw [← pow_add]; exact sr2lakptKy_pow_le (by omega)
    omega
  have Gml := Sr2lnkrexG.mul Gn (Sr2lnkrexG.vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
    (k := 9) (y := 2 ^ (17 * lay.off (·.nO) β)) (by simp) (by simp) (hWn _ (by omega)))
    (hWn _ (by omega))
  have G := Sr2lnkrexG.lett G7 (Sr2lnkrexG.lett G8 (Sr2lnkrexG.lett G9 (Sr2lnkrexG.lett G10
    (Sr2lnkrexG.lett Gm Gml))))
  rw [sr2lakpt_nmO]
  refine G.mono ?_
  have hL1 : sr2lnkrexmLdT c (2 ^ (17 * lay.off (·.nO) β)) ≤ sr2lakptKyL lay :=
    sr2lnkrexm_ldT_mono hcX.le hPX
  have hL2 : sr2lnkrexmLdT (c / 2 ^ (17 * lay.off (·.nO) β)) (2 ^ (17 * (lay.ty β).nO)) ≤
      sr2lakptKyL lay := sr2lnkrexm_ldT_mono (by omega) hQX
  rw [sr2lakpt_tab_len]
  unfold sr2lakptKyBT
  have : (lay.tys (lay.blkTy β)).nO = (lay.ty β).nO := rfl
  omega

end Val

/-! ## 4. The whole expression and the fill -/

section Full

variable {lay : Sr2lakLay} {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ}

theorem sr2lakptKy_lnC_dep (tys : ℕ → Sr2lakTy) (a b : ℕ) :
    ∀ k j, sr2lnkrexDep (sr2lakptLnC tys a b k j) ≤ 2
  | 0, _ => by simp [sr2lakptLnC, sr2lnkrexDep]
  | k + 1, j => by
    have := sr2lakptKy_lnC_dep tys a b k (j + 1)
    simp only [sr2lakptLnC, sr2lnkrexDep]
    omega

theorem sr2lakptKy_dep (lay : Sr2lakLay) : 5 + sr2lnkrexDep (sr2lakptKyE lay) ≤ 60 := by
  have := sr2lakptKy_lnC_dep lay.tys 8 11 lay.nTy 0
  suffices h : sr2lnkrexDep (sr2lakptKyE lay) ≤ 55 by omega
  simp only [sr2lakptKyE, sr2lakptKyB, sr2lnkrexmLmd, sr2lnkrexmLdiv, sr2lnkrexDep, ← max_add_add_right, max_le_iff, Nat.reduceAdd, Nat.reduceLeDiff, and_true, true_and]
  all_goals first | decide | omega  -- closed atoms by evaluation (CONSOL)

/-- The type constant bounding the `nO` table. -/
def sr2lakptKyK (lay : Sr2lakLay) : ℕ := ∑ j ∈ range lay.nTy, (lay.tys j).nO + lay.nTy + 1

theorem sr2lakptKy_K (lay : Sr2lakLay) {j : ℕ} (hj : j < lay.nTy) :
    (lay.tys j).nO ≤ sr2lakptKyK lay := by
  have := single_le_sum (f := fun j => (lay.tys j).nO) (fun _ _ => Nat.zero_le _) (mem_range.2 hj)
  unfold sr2lakptKyK; omega

/-- The word bound of the key fill (above the space). -/
def sr2lakptKyW (lay : Sr2lakLay) : ℕ := 2 * sr2lakptKyK lay + 64 * 2 ^ (17 * lay.mO) + 64

set_option maxHeartbeats 4000000 in
/-- **The value of the key expression.** -/
theorem sr2lakptKy_val {n OUT CTX LAY c : ℕ} (hc : c < (2 ^ 17) ^ lay.mO)
    (hC2 : ν (CTX + 2) = (LAY : ℤ)) (hCP : CTX + 3 ≤ PB)
    (hlay : Seg ν LAY (sr2lakqLay lay)) (hLP : LAY + (28 + 18 * lay.nB) ≤ PB) (hPS : PB ≤ S)
    (hty : ∀ β < lay.nB, lay.blkTy β < lay.nTy)
    (hW : ((S + sr2lakptKyW lay : ℕ) : ℤ) ≤ W) (hn : n ≤ S) (hOUT : OUT ≤ S) :
    Sr2lnkrexG W S PB D ν (sr2lakptKyE lay) [n, OUT, PB, CTX, c] (sr2lakptRbK lay c)
      (sr2lakptKyT lay) := by
  have hWn : ∀ x : ℕ, x ≤ S + sr2lakptKyW lay → (x : ℤ) ≤ W := fun x hx =>
    le_trans (by exact_mod_cast hx) hW
  have hX : 1 ≤ 2 ^ (17 * lay.mO) := Nat.one_le_two_pow
  have hKW : lay.nB ≤ S := by omega
  have GLy := Sr2lnkrexG.ldv (Sr2lnkrexG.add (Sr2lnkrexG.vat (W := W) (S := S) (PB := PB) (D := D)
      (ν := ν) (env := [n, OUT, PB, CTX, c]) (k := 3) (y := CTX) (by simp) (by simp)
      (hWn _ (by omega))) (Sr2lnkrexG.c (hWn 2 (by unfold sr2lakptKyW; omega))) (hWn _ (by omega)))
      (by omega) (Or.inl (by omega)) hC2 (hWn _ (by omega))
  have hh0 : ν (LAY + 0) = (lay.nB : ℤ) := by
    rw [sr2lakqk_seg_hdr hlay (by norm_num)]; rfl
  have GnB := Sr2lnkrexG.ldv (Sr2lnkrexG.add (Sr2lnkrexG.vat (W := W) (S := S) (PB := PB) (D := D)
      (ν := ν) (env := [n, OUT, PB, CTX, c] ++ [LAY]) (k := 5) (y := LAY) (by simp) (by simp)
      (hWn _ (by omega))) (Sr2lnkrexG.c (hWn 0 (by omega))) (hWn _ (by omega))) (by omega)
      (Or.inl (by omega)) hh0 (hWn _ (by omega))
  have hnB1 : ((lay.nB : ℕ) : ℤ) + 1 ≤ W := by
    have := hWn (lay.nB + 1) (by unfold sr2lakptKyW; omega); push_cast at this; exact this
  have hlt := sr2lakpt_nmK_lt (sr2lakptDec lay.mO c)
  have Gs := Sr2lnkrexG.sum (fun β => sr2lakptNmB (sr2lakptDec lay.mO c) β *
      2 ^ sr2lakptNmO (sr2lakptNmW lay) β) GnB hnB1
    (fun β hβ => sr2lakptKy_body (n := n) (OUT := OUT) (CTX := CTX) hβ hc hlay hLP hPS hty
      (fun j hj => sr2lakptKy_K lay hj) (by unfold sr2lakptKyK; omega)
      (le_trans (by exact_mod_cast (show S + 2 * sr2lakptKyK lay + 64 * 2 ^ (17 * lay.mO) + 64 ≤
        S + sr2lakptKyW lay by unfold sr2lakptKyW; omega)) hW))
    (hWn _ (by
      show sr2lakptNmK (sr2lakptDec lay.mO c) ≤ _
      unfold sr2lakptKyW; omega))
  refine (Sr2lnkrexG.lett GLy Gs).mono ?_
  unfold sr2lakptKyT
  omega

/-- **The KEY fill.** `KEY[c] = RbK lay c` for `c < 2^{17 mO}`. -/
theorem sr2lakptKey_fill {lim : Limits} {P : Program} {p iE iDiv iPow iLog d : ℕ}
    (hp : P[p]? = some (sr2lakrfxBody iE))
    (hE : P[iE]? = some (sr2lnkrexBody 5 2 iDiv iPow iLog (sr2lakptKyE lay)))
    (hdiv : P[iDiv]? = some srDivNatBody) (hpow : P[iPow]? = some paPow2Body)
    (hlog : P[iLog]? = some srLog2Body)
    {μ : ℕ → ℤ} {KEY PB CTX LAY : ℕ}
    (hC2 : μ (CTX + 2) = (LAY : ℤ)) (hlay : Seg μ LAY (sr2lakqLay lay))
    (hLC : LAY + (sr2lakqLay lay).length ≤ CTX) (hCK : CTX + 3 ≤ KEY)
    (hKP : KEY + (2 ^ 17) ^ lay.mO ≤ PB) (hsp : PB + 60 ≤ lim.space)
    (hW : ((lim.space + sr2lakptKyW lay : ℕ) : ℤ) ≤ lim.word)
    (hty : ∀ β < lay.nB, lay.blkTy β < lay.nTy) (hd : d + 1 < lim.depth) :
    Meets lim P p d [(((2 ^ 17) ^ lay.mO : ℕ) : ℤ), (KEY : ℤ), (PB : ℤ), (CTX : ℤ)] μ
      (sr2lakrfxT ((2 ^ 17) ^ lay.mO) (sr2lakptKyT lay))
      (fun _ μ' => (∀ c < (2 ^ 17) ^ lay.mO, μ' (KEY + c) = (sr2lakptRbK lay c : ℤ)) ∧
        ∀ a < PB, (a < KEY ∨ KEY + (2 ^ 17) ^ lay.mO ≤ a) → μ' a = μ a) := by
  have hsw : (lim.space : ℤ) ≤ lim.word :=
    le_trans (by exact_mod_cast (show lim.space ≤ lim.space + sr2lakptKyW lay by omega)) hW
  generalize hNN : (2 ^ 17) ^ lay.mO = NN at hKP
  have hCTX : (CTX : ℤ) ≤ lim.word :=
    le_trans (by exact_mod_cast (show CTX ≤ lim.space by omega)) hsw
  have hLl := sr2lakqk_lay_len lay
  refine sr2lakrfx_meets hp hE hdiv hpow hlog hKP (sr2lakptKy_dep lay) hsp hsw hCTX hd
    fun c hc ν hag => ?_
  have hlayν : Seg ν LAY (sr2lakqLay lay) := fun i hi => by
    rw [hag _ (by omega) (Or.inl (by omega))]; exact hlay i hi
  subst hNN
  exact sr2lakptKy_val (S := lim.space) (PB := PB) (D := 60) (n := (2 ^ 17) ^ lay.mO) (OUT := KEY) hc
    (by rw [hag _ (by omega) (Or.inl (by omega)), hC2]) (by omega) hlayν (by omega) (by omega)
    hty hW (by omega) (by omega)

end Full

/-! ## 5. The relocatable code -/

/-- The code of the KEY stage at index `b` (entry `b`). -/
def sr2lakptKyCode (T : Sr2lakLay) (b : ℕ) : List Stmt :=
  [sr2lakrfxBody (b + 1), sr2lnkrexBody 5 2 (b + 2) (b + 3) (b + 4) (sr2lakptKyE T),
    srDivNatBody, paPow2Body, srLog2Body]

/-- The time of the KEY stage. -/
def sr2lakptKyTK (lay : Sr2lakLay) : ℕ := sr2lakrfxT ((2 ^ 17) ^ lay.mO) (sr2lakptKyT lay)

theorem sr2lakptKy_congr {T lay : Sr2lakLay} (h1 : T.nTy = lay.nTy) (h2 : T.tys = lay.tys) :
    sr2lakptKyE T = sr2lakptKyE lay := by
  unfold sr2lakptKyE sr2lakptKyB sr2lakptTab; rw [h1, h2]

/-- **The KEY stage meets its contract** (relocatable form). -/
theorem sr2lakptKey_meets {T lay : Sr2lakLay} (h1 : T.nTy = lay.nTy) (h2 : T.tys = lay.tys)
    {P : Program} {b : ℕ}
    (hP : ∀ i (h : i < (sr2lakptKyCode T b).length), P[b + i]? = some ((sr2lakptKyCode T b)[i]))
    {lim : Limits} {dp : ℕ} {μ : ℕ → ℤ} {KEY PB CTX LAY : ℕ} (hd : dp + 1 < lim.depth)
    (hC2 : μ (CTX + 2) = (LAY : ℤ)) (hlay : Seg μ LAY (sr2lakqLay lay))
    (hLC : LAY + (sr2lakqLay lay).length ≤ CTX) (hCK : CTX + 3 ≤ KEY)
    (hKP : KEY + (2 ^ 17) ^ lay.mO ≤ PB) (hsp : PB + 60 ≤ lim.space)
    (hW : ((lim.space + sr2lakptKyW lay : ℕ) : ℤ) ≤ lim.word)
    (hty : ∀ β < lay.nB, lay.blkTy β < lay.nTy) :
    Meets lim P b dp [(((2 ^ 17) ^ lay.mO : ℕ) : ℤ), (KEY : ℤ), (PB : ℤ), (CTX : ℤ)] μ
      (sr2lakptKyTK lay)
      (fun _ μ' => (∀ c < (2 ^ 17) ^ lay.mO, μ' (KEY + c) = (sr2lakptRbK lay c : ℤ)) ∧
        ∀ a < PB, (a < KEY ∨ KEY + (2 ^ 17) ^ lay.mO ≤ a) → μ' a = μ a) := by
  have e0 := hP 0 (by simp [sr2lakptKyCode])
  have e1 := hP 1 (by simp [sr2lakptKyCode])
  have e2 := hP 2 (by simp [sr2lakptKyCode])
  have e3 := hP 3 (by simp [sr2lakptKyCode])
  have e4 := hP 4 (by simp [sr2lakptKyCode])
  simp only [sr2lakptKyCode, Nat.add_zero, List.getElem_cons_succ, List.getElem_cons_zero] at e0 e1 e2 e3 e4
  rw [sr2lakptKy_congr h1 h2] at e1
  exact sr2lakptKey_fill e0 e1 e2 e3 e4 hC2 hlay hLC hCK hKP hsp hW hty hd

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
# W16(a) affine kind RAM, point data: the header stage `cH`, expression pieces
(`ModSr2LayAffineKindRamFrPtsHdQ`)

Prefix `sr2lakptH`.

It calls
three expression procedures (`sr2lnkrexBody 5 2 …`, args `[numR, nP, numJ, CTX, PB]`, `PB = SC =
CTX[20]`) computing `nOut, nRP, nMP` of `sr2lagPts` and stores them at `O = CTX[16]`.
`cH` carries its own copies of the division, `2^·` and `log2` helper bodies.

Header constants come from the layout record at `LAY = CTX[2]`
(`sr2lakqHdr`: `SP 4, RL 5, mF 8, RHO 10, dX 1, dZ 2, labS 18, labT 19, US 21, OS 22, FS 23,
UT 24, OT 25, FT 26, JT 27`). `srcW = 2^US·2^OS·2^FS·labS` and `tgtW` are never formed: `n / srcW`
is computed as `n / (2^e · labS)` with the capped exponent `e = min (US+OS+FS) (log2 n + 1)`
(`sr2lakptH_cap`), so no word bound on `srcW` is needed. `RKr` and `DKW` are products over the
blocks of per-type constant tables (`sr2lakptHNT`, `sr2lakptHKT`).

This file: the capped quotient expression `sr2lakptHQ` and its rule.
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset Sr2lnkrexE

/-- A layout header read: `LAY` is at env index `5`. -/
def sr2lakptHl (a : ℕ) : Sr2lnkrexE := ld (add (v 5) (c a))

theorem sr2lakptH_cap (n k lab : ℕ) (hl : 1 ≤ lab) :
    n / (2 ^ (min k (Nat.log2 n + 1)) * lab) = n / (2 ^ k * lab) := by
  rcases le_or_gt k (Nat.log2 n + 1) with h | h
  · rw [min_eq_left h]
  · rw [min_eq_right h.le]
    have h1 : n < 2 ^ (Nat.log2 n + 1) := Nat.lt_log2_self
    have h2 : 2 ^ (Nat.log2 n + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) h.le
    rw [Nat.div_eq_of_lt (lt_of_lt_of_le h1 (by nlinarith [Nat.one_le_two_pow (n := k)])),
      Nat.div_eq_of_lt (lt_of_lt_of_le h1 (by nlinarith [Nat.one_le_two_pow (n := Nat.log2 n + 1)]))]

theorem sr2lakptH_pow_cap (n k : ℕ) : 2 ^ (min k (Nat.log2 n + 1)) ≤ 2 * n + 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : min k (Nat.log2 0 + 1) ≤ 1 := by simp
    calc 2 ^ (min k (Nat.log2 0 + 1)) ≤ 2 ^ 1 := Nat.pow_le_pow_right (by norm_num) this
      _ ≤ _ := by norm_num
  · have h1 : min k (Nat.log2 n + 1) ≤ Nat.log2 n + 1 := min_le_right _ _
    have h2 : 2 ^ (Nat.log2 n) ≤ n := by
      rw [Nat.log2_eq_log_two]; exact Nat.pow_log_le_self 2 (by omega)
    calc 2 ^ (min k (Nat.log2 n + 1)) ≤ 2 ^ (Nat.log2 n + 1) := Nat.pow_le_pow_right (by norm_num) h1
      _ = 2 * 2 ^ Nat.log2 n := by ring
      _ ≤ _ := by omega

/-- **The capped quotient** `n / (2^k · lab)`, `k = hdr[a1] + hdr[a2] + hdr[a3]`, `n = env[i]`,
`lab = hdr[lb]` (env `[numR, nP, numJ, CTX, PB, LAY]`; uses levels `6..8`). -/
def sr2lakptHQ (i a1 a2 a3 lb : ℕ) : Sr2lnkrexE :=
  lett (add (sr2lakptHl a1) (add (sr2lakptHl a2) (sr2lakptHl a3))) <|
  lett (add (log2 (v i)) (c 1)) <|
  lett (Sr2lnkrexE.lt (v 6) (v 7) (v 6) (v 7)) <|
  sr2lnkrexmLdiv 9 (v i) (mul (pow2 (v 8)) (sr2lakptHl lb))

/-- Time of the capped quotient. -/
def sr2lakptHQT (N B : ℕ) : ℕ :=
  1500 + srLog2Steps N + 30 * Nat.log2 N + sr2lnkrexmLdT N ((2 * N + 2) * B)

section Rule

variable {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ}

theorem sr2lakptH_hl {env : List ℕ} {LAY a x : ℕ} (h5 : 5 < env.length) (hg : env.getD 5 0 = LAY)
    (hS : LAY + a < S) (hout : LAY + a < PB) (hν : ν (LAY + a) = x) (hW : (x : ℤ) ≤ W)
    (hL : (LAY : ℤ) ≤ W) (ha : (a : ℤ) ≤ W) (hLa : ((LAY + a : ℕ) : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν (sr2lakptHl a) env x 60 := by
  have G := Sr2lnkrexG.ldv (Sr2lnkrexG.add (Sr2lnkrexG.v (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := env) (k := 5) h5 (by rw [hg]; exact hL))
    (Sr2lnkrexG.c (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := env) ha) (by rw [hg]; exact hLa)) (by rw [hg]; exact hS)
    (Or.inl (by rw [hg]; exact hout)) (by rw [hg]; exact hν) hW
  exact G.mono (by omega)

set_option maxHeartbeats 4000000 in
/-- **Rule of the capped quotient.** -/
theorem sr2lakptH_q {numR nP numJ CTX LAY n a1 a2 a3 lb x1 x2 x3 xl N B i : ℕ} (hi : i < 6)
    (hn : [numR, nP, numJ, CTX, PB, LAY].getD i 0 = n) (hnN : n ≤ N)
    (hS : LAY + 28 ≤ S) (hP : LAY + 28 ≤ PB) (ha1 : a1 < 28) (ha2 : a2 < 28) (ha3 : a3 < 28)
    (hlb : lb < 28)
    (h1 : ν (LAY + a1) = x1) (h2 : ν (LAY + a2) = x2) (h3 : ν (LAY + a3) = x3)
    (hl : ν (LAY + lb) = xl) (hxl : 1 ≤ xl) (hxB : xl ≤ B)
    (hLW : ((LAY + 28 : ℕ) : ℤ) ≤ W)
    (hW : ((16 * (N + (2 * N + 2) * B + x1 + x2 + x3 + 60) : ℕ) : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν (sr2lakptHQ i a1 a2 a3 lb) [numR, nP, numJ, CTX, PB, LAY]
      (n / (2 ^ (x1 + x2 + x3) * xl)) (sr2lakptHQT N B) := by
  have hWn : ∀ m : ℕ, m ≤ 16 * (N + (2 * N + 2) * B + x1 + x2 + x3 + 60) → (m : ℤ) ≤ W :=
    fun m hm => le_trans (by exact_mod_cast hm) hW
  have hL5 : 5 < ([numR, nP, numJ, CTX, PB, LAY] : List ℕ).length := by simp
  have hg5 : ([numR, nP, numJ, CTX, PB, LAY] : List ℕ).getD 5 0 = LAY := rfl
  have H : ∀ a x : ℕ, a < 28 → ν (LAY + a) = x →
      x ≤ N + (2 * N + 2) * B + x1 + x2 + x3 + 60 → ∀ env : List ℕ, 5 < env.length →
      env.getD 5 0 = LAY → Sr2lnkrexG W S PB D ν (sr2lakptHl a) env x 60 :=
    fun a x ha hx hxW env hl5 hg =>
    sr2lakptH_hl (W := W) (S := S) (PB := PB) (D := D) (ν := ν) hl5 hg (by omega) (by omega) hx
      (hWn _ (by omega)) (le_trans (by exact_mod_cast (by omega : LAY ≤ LAY + 28)) hLW) (hWn _ (by omega))
      (le_trans (by exact_mod_cast (by omega : LAY + a ≤ LAY + 28)) hLW)
  have Gk := Sr2lnkrexG.add (H a1 x1 ha1 h1 (by omega) _ hL5 hg5) (Sr2lnkrexG.add
    (H a2 x2 ha2 h2 (by omega) _ hL5 hg5) (H a3 x3 ha3 h3 (by omega) _ hL5 hg5)
    (hWn _ (by omega))) (hWn _ (by omega))
  have hnW : (n : ℤ) ≤ W := hWn _ (by omega)
  have hgn : ∀ extra : List ℕ, ([numR, nP, numJ, CTX, PB, LAY] ++ extra).getD i 0 = n :=
    fun extra => by rw [List.getD_append _ _ _ _ (by simp; omega)]; exact hn
  have hvn : ∀ env : List ℕ, env.getD i 0 = n → i < env.length →
      Sr2lnkrexG W S PB D ν (v i) env n 15 := fun env he hi' => by
    have := Sr2lnkrexG.v (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := env) (k := i)
      hi' (by rw [he]; exact hnW)
    rwa [he] at this
  have hlog := sr2lnkrexm_log2_mono hnN
  have hL1 : n.log2 + 1 ≤ n + 1 := by
    rcases Nat.eq_zero_or_pos n with rfl | hn0
    · simp
    · have := (Nat.log2_lt (by omega : n ≠ 0) (k := n + 1)).2
        (lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by norm_num) (by omega)))
      omega
  have h2n : (2 * (n : ℤ) + 2 ≤ W) := by
    have := hWn (2 * n + 2) (by omega); push_cast at this; exact this
  have Gn := hvn ([numR, nP, numJ, CTX, PB, LAY] ++ [x1 + (x2 + x3)]) (hgn _) (by simp; omega)
  have GLg := Sr2lnkrexG.add (Sr2lnkrexG.log2 Gn h2n) (Sr2lnkrexG.c (W := W) (S := S)
    (PB := PB) (D := D) (ν := ν) (env := [numR, nP, numJ, CTX, PB, LAY] ++ [x1 + (x2 + x3)])
    (n := 1) (hWn _ (by omega))) (hWn _ (by omega))
  have G6 := Sr2lnkrexG.v (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
    (env := [numR, nP, numJ, CTX, PB, LAY] ++ [x1 + (x2 + x3)] ++ [n.log2 + 1]) (k := 6)
    (by simp) (by show ((x1 + (x2 + x3) : ℕ) : ℤ) ≤ W; exact hWn _ (by omega))
  have G7 := Sr2lnkrexG.v (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
    (env := [numR, nP, numJ, CTX, PB, LAY] ++ [x1 + (x2 + x3)] ++ [n.log2 + 1]) (k := 7)
    (by simp) (by show ((n.log2 + 1 : ℕ) : ℤ) ≤ W; exact hWn _ (by omega))
  have Ge : Sr2lnkrexG W S PB D ν (Sr2lnkrexE.lt (v 6) (v 7) (v 6) (v 7))
      ([numR, nP, numJ, CTX, PB, LAY] ++ [x1 + (x2 + x3)] ++ [n.log2 + 1])
      (min (x1 + (x2 + x3)) (n.log2 + 1)) (15 + 15 + 12 + max 15 15) := by
    have h := Sr2lnkrexG.lt G6 G7 (fun _ => G6) (fun _ => G7)
    have hee : (if x1 + (x2 + x3) < n.log2 + 1 then x1 + (x2 + x3) else n.log2 + 1) =
        min (x1 + (x2 + x3)) (n.log2 + 1) := by split_ifs <;> omega
    exact hee ▸ h
  have hepow := sr2lakptH_pow_cap n (x1 + (x2 + x3))
  have hP8 : 2 ^ (min (x1 + (x2 + x3)) (n.log2 + 1)) ≥ 1 := Nat.one_le_two_pow
  have hemin : min (x1 + (x2 + x3)) (n.log2 + 1) ≤ n.log2 + 1 := min_le_right _ _
  have G8 := Sr2lnkrexG.v (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
    (env := [numR, nP, numJ, CTX, PB, LAY] ++ [x1 + (x2 + x3)] ++ [n.log2 + 1] ++
      [min (x1 + (x2 + x3)) (n.log2 + 1)] ++ [n]) (k := 8)
    (by simp) (by show ((min (x1 + (x2 + x3)) (n.log2 + 1) : ℕ) : ℤ) ≤ W; exact hWn _ (by omega))
  have Gp := Sr2lnkrexG.pow2 G8 (hWn _ (by show 2 ^ (min (x1 + (x2 + x3)) (n.log2 + 1)) +
    (min (x1 + (x2 + x3)) (n.log2 + 1)) + 1 ≤ _; omega))
  have hBN : xl ≤ (2 * N + 2) * B := le_trans hxB (Nat.le_mul_of_pos_left _ (by omega))
  have Gl := H lb xl hlb hl (by omega) ([numR, nP, numJ, CTX, PB, LAY] ++ [x1 + (x2 + x3)] ++
    [n.log2 + 1] ++ [min (x1 + (x2 + x3)) (n.log2 + 1)] ++ [n]) (by simp) rfl
  have hyB : 2 ^ (min (x1 + (x2 + x3)) (n.log2 + 1)) * xl ≤ (2 * N + 2) * B :=
    Nat.mul_le_mul (by omega) hxB
  have Gm := Sr2lnkrexG.mul Gp Gl (hWn _ (le_trans hyB (by omega)))
  have hW16 : ((16 * (n + 2 ^ (min (x1 + (x2 + x3)) (n.log2 + 1)) * xl + 2) : ℕ) : ℤ) ≤ W :=
    hWn _ (by
      have h := hyB
      generalize 2 ^ min (x1 + (x2 + x3)) (n.log2 + 1) * xl = y at h ⊢
      generalize (2 * N + 2) * B = Y at h ⊢
      omega)
  have Gd := Sr2lnkrexG.ldiv (ℓ := 9) (env := [numR, nP, numJ, CTX, PB, LAY] ++ [x1 + (x2 + x3)] ++
    [n.log2 + 1] ++ [min (x1 + (x2 + x3)) (n.log2 + 1)]) (W := W) (S := S) (PB := PB) (D := D)
    (ν := ν) (by simp)
    (hvn _ (by simpa [List.append_assoc] using hgn [x1 + (x2 + x3), n.log2 + 1, min (x1 + (x2 + x3)) (n.log2 + 1)]) (by simp; omega))
    Gm (Nat.mul_pos hP8 hxl) hW16
  have G := Sr2lnkrexG.lett Gk (Sr2lnkrexG.lett GLg (Sr2lnkrexG.lett Ge Gd))
  rw [show 2 ^ (x1 + x2 + x3) = 2 ^ (x1 + (x2 + x3)) by rw [add_assoc], ← sr2lakptH_cap n _ xl hxl]
  refine G.mono ?_
  have e8 : ([numR, nP, numJ, CTX, PB, LAY] ++ [x1 + (x2 + x3)] ++ [n.log2 + 1] ++
      [min (x1 + (x2 + x3)) (n.log2 + 1)] ++ [n]).getD 8 0 = min (x1 + (x2 + x3)) (n.log2 + 1) :=
    rfl
  rw [e8]
  have hT := sr2lnkrexm_ldT_mono (x := n) (y := 2 ^ (min (x1 + (x2 + x3)) (n.log2 + 1)) * xl)
    hnN hyB
  unfold sr2lakptHQT srLog2Steps
  unfold srLog2Steps at *
  omega

end Rule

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
# W16(a) affine kind RAM, point data: block products `∏_β f(ty β)` (`ModSr2LayAffineKindRamFrPtsHdD`)

Prefix `sr2lakptH`.
Used for `DKW`.
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset Sr2lnkrexE

/-- The type-test chain (`a`: the level of the type). -/
def sr2lakptHC (f : Sr2lakTy → ℕ) (tys : ℕ → Sr2lakTy) (a : ℕ) : ℕ → ℕ → Sr2lnkrexE
  | 0, _ => c 1
  | k + 1, j => eq (v a) (c j) (c (f (tys j))) (sr2lakptHC f tys a k (j + 1))

/-- The block factor (env `[CTX, PB, LAY, β]`). -/
def sr2lakptHB (f : Sr2lakTy → ℕ) (tys : ℕ → Sr2lakTy) (nTy : ℕ) : Sr2lnkrexE :=
  lett (ld (add (v 2) (add (c 28) (mul (c 18) (v 3))))) (sr2lakptHC f tys 4 nTy 0)

/-- **The product expression** (env `[CTX, PB]`, `CTX[2] = LAY`). -/
def sr2lakptHPE (f : Sr2lakTy → ℕ) (tys : ℕ → Sr2lakTy) (nTy : ℕ) : Sr2lnkrexE :=
  lett (ld (add (v 0) (c 2))) <|
  red .prod (ld (add (v 2) (c 0))) (c 1) (sr2lakptHB f tys nTy)

theorem sr2lakptH_C_dep (f : Sr2lakTy → ℕ) (tys : ℕ → Sr2lakTy) (a : ℕ) :
    ∀ k j, sr2lnkrexDep (sr2lakptHC f tys a k j) ≤ 2
  | 0, _ => by simp [sr2lakptHC, sr2lnkrexDep]
  | k + 1, j => by
    have := sr2lakptH_C_dep f tys a k (j + 1)
    simp only [sr2lakptHC, sr2lnkrexDep]
    omega

theorem sr2lakptH_pe_dep (f : Sr2lakTy → ℕ) (tys : ℕ → Sr2lakTy) (nTy : ℕ) :
    2 + sr2lnkrexDep (sr2lakptHPE f tys nTy) ≤ 60 := by
  have := sr2lakptH_C_dep f tys 4 nTy 0
  simp only [sr2lakptHPE, sr2lakptHB, sr2lnkrexDep]
  omega

section Val

variable {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ}

/-- The constant bounding every factor. -/
def sr2lakptHK (f : Sr2lakTy → ℕ) (nTy : ℕ) (tys : ℕ → Sr2lakTy) : ℕ :=
  ∑ j ∈ range nTy, f (tys j) + nTy + 1

theorem sr2lakptH_K_ge (f : Sr2lakTy → ℕ) {nTy : ℕ} (tys : ℕ → Sr2lakTy) {j : ℕ} (hj : j < nTy) :
    f (tys j) ≤ sr2lakptHK f nTy tys := by
  have := single_le_sum (f := fun j => f (tys j)) (fun _ _ => Nat.zero_le _)
    (mem_range.2 hj)
  unfold sr2lakptHK; omega

/-- **The value of the chain.** -/
theorem sr2lakptH_C (f : Sr2lakTy → ℕ) (tys : ℕ → Sr2lakTy) {a : ℕ} {env : List ℕ} {t M : ℕ}
    (ha : a < env.length) (hta : env.getD a 0 = t) (hWn : ∀ n : ℕ, n ≤ M → (n : ℤ) ≤ W) :
    ∀ k j, j ≤ t → t < j + k → (∀ i, j ≤ i → i < j + k → i ≤ M ∧ f (tys i) ≤ M) →
      Sr2lnkrexG W S PB D ν (sr2lakptHC f tys a k j) env (f (tys t)) (40 * k + 50)
  | 0, j, h1, h2, _ => absurd h2 (by omega)
  | k + 1, j, h1, h2, hM => by
    have Gt := Sr2lnkrexG.vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) ha hta
      (hWn t (hM t h1 (by omega)).1)
    have Gj := Sr2lnkrexG.c (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := env)
      (n := j) (hWn j (hM j le_rfl (by omega)).1)
    have Ge := Sr2lnkrexG.eq (p := c (f (tys j)))
      (q := sr2lakptHC f tys a k (j + 1))
      (vp := f (tys t)) (vq := f (tys t))
      (tp := 10) (tq := 40 * k + 50) Gt Gj
      (fun he => by
        subst he
        exact Sr2lnkrexG.c (hWn _ (hM t le_rfl (by omega)).2))
      (fun he => sr2lakptH_C f tys ha hta hWn k (j + 1) (by omega) (by omega)
        fun i h1 h2 => hM i (by omega) (by omega))
    rw [ite_self] at Ge
    refine Ge.mono ?_
    omega

/-- The word bound of the product procedure (above the space). -/
def sr2lakptHPW (f : Sr2lakTy → ℕ) (lay : Sr2lakLay) : ℕ :=
  ∏ β ∈ range lay.nB, f (lay.ty β) + lay.nB + 2 * sr2lakptHK f lay.nTy lay.tys + 64

/-- Time of one block factor. -/
def sr2lakptHBT (lay : Sr2lakLay) : ℕ := 200 + 40 * lay.nTy

/-- Time of the product expression. -/
def sr2lakptHPT (lay : Sr2lakLay) : ℕ := 500 + lay.nB * (sr2lakptHBT lay + 50)

theorem sr2lakptH_blk (f : Sr2lakTy → ℕ) {CTX LAY β : ℕ} {lay : Sr2lakLay} (hβ : β < lay.nB)
    (hlay : Seg ν LAY (sr2lakqLay lay)) (hLP : LAY + (28 + 18 * lay.nB) ≤ PB) (hPS : PB ≤ S)
    (hty : ∀ β < lay.nB, lay.blkTy β < lay.nTy)
    (hW : ((S + sr2lakptHPW f lay : ℕ) : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν (sr2lakptHB f lay.tys lay.nTy) [CTX, PB, LAY, β]
      (f (lay.ty β)) (sr2lakptHBT lay) := by
  have hWn : ∀ x : ℕ, x ≤ S + sr2lakptHPW f lay → (x : ℤ) ≤ W := fun x hx =>
    le_trans (by exact_mod_cast hx) hW
  have hTy := hty β hβ
  have hK : sr2lakptHK f lay.nTy lay.tys ≤ sr2lakptHPW f lay := by unfold sr2lakptHPW; omega
  have hK2 : lay.nTy ≤ sr2lakptHPW f lay := by
    have : lay.nTy ≤ sr2lakptHK f lay.nTy lay.tys := by unfold sr2lakptHK; omega
    omega
  have G7 := Sr2lnkrexG.add (Sr2lnkrexG.vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
    (env := [CTX, PB, LAY, β]) (k := 2) (y := LAY) (by simp) (by simp)
    (hWn _ (by omega))) (Sr2lnkrexG.add (Sr2lnkrexG.c (hWn 28 (by unfold sr2lakptHPW; omega)))
      (Sr2lnkrexG.mul (Sr2lnkrexG.c (hWn 18 (by unfold sr2lakptHPW; omega)))
        (Sr2lnkrexG.vat (k := 3) (y := β) (by simp) (by simp) (hWn _ (by omega)))
        (hWn _ (by omega))) (hWn _ (by omega))) (hWn _ (by omega))
  have rT : ν (LAY + (28 + 18 * β)) = (lay.blkTy β : ℤ) := by
    have := sr2lakqk_seg_blk hlay hβ (e := 0) (by norm_num)
    simp only [Nat.add_zero] at this; rw [this]; rfl
  have G8 := Sr2lnkrexG.ldv G7 (by omega) (Or.inl (by omega)) rT (hWn _ (by omega))
  have Gc := sr2lakptH_C (W := W) (S := S) (PB := PB) (D := D) (ν := ν) f lay.tys
    (a := 4) (env := [CTX, PB, LAY, β] ++ [lay.blkTy β]) (t := lay.blkTy β)
    (M := S + sr2lakptHPW f lay) (by simp) (by simp) hWn lay.nTy 0 (by omega) (by omega)
    (fun i _ hi => ⟨by omega, by
      have := sr2lakptH_K_ge f lay.tys (show i < lay.nTy by omega); omega⟩)
  have G := Sr2lnkrexG.lett G8 Gc
  refine G.mono ?_
  unfold sr2lakptHBT
  omega

theorem sr2lakptH_prod_le (f : Sr2lakTy → ℕ) (hf : ∀ τ, 1 ≤ f τ) (lay : Sr2lakLay) {j : ℕ}
    (hj : j ≤ lay.nB) :
    ∏ i ∈ range j, f (lay.ty i) ≤ ∏ i ∈ range lay.nB, f (lay.ty i) := by
  refine Nat.le_of_dvd (prod_pos fun i _ => hf _) ?_
  exact prod_dvd_prod_of_subset _ _ _ (range_subset_range.2 hj)

set_option maxHeartbeats 2000000 in
/-- **The value of the product expression.** -/
theorem sr2lakptH_pe_val (f : Sr2lakTy → ℕ) (hf : ∀ τ, 1 ≤ f τ) {CTX LAY : ℕ} {lay : Sr2lakLay}
    (hC2 : ν (CTX + 2) = (LAY : ℤ)) (hCP : CTX + 3 ≤ PB)
    (hlay : Seg ν LAY (sr2lakqLay lay)) (hLP : LAY + (28 + 18 * lay.nB) ≤ PB) (hPS : PB ≤ S)
    (hty : ∀ β < lay.nB, lay.blkTy β < lay.nTy)
    (hW : ((S + sr2lakptHPW f lay : ℕ) : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν (sr2lakptHPE f lay.tys lay.nTy) [CTX, PB]
      (∏ β ∈ range lay.nB, f (lay.ty β)) (sr2lakptHPT lay) := by
  have hWn : ∀ x : ℕ, x ≤ S + sr2lakptHPW f lay → (x : ℤ) ≤ W := fun x hx =>
    le_trans (by exact_mod_cast hx) hW
  have GLy := Sr2lnkrexG.ldv (Sr2lnkrexG.add (Sr2lnkrexG.vat (W := W) (S := S) (PB := PB) (D := D)
      (ν := ν) (env := [CTX, PB]) (k := 0) (y := CTX) (by simp) (by simp)
      (hWn _ (by omega))) (Sr2lnkrexG.c (hWn 2 (by unfold sr2lakptHPW; omega))) (hWn _ (by omega)))
      (by omega) (Or.inl (by omega)) hC2 (hWn _ (by omega))
  have hh : ∀ e, e < 28 → ν (LAY + e) = (((sr2lakqHdr lay).getD e 0 : ℕ) : ℤ) :=
    fun e he => sr2lakqk_seg_hdr hlay he
  have GnB := Sr2lnkrexG.ldv (Sr2lnkrexG.add (Sr2lnkrexG.vat (W := W) (S := S) (PB := PB) (D := D)
      (ν := ν) (env := [CTX, PB] ++ [LAY]) (k := 2) (y := LAY) (by simp) (by simp)
      (hWn _ (by omega))) (Sr2lnkrexG.c (hWn 0 (by omega))) (hWn _ (by omega))) (by omega)
      (Or.inl (by omega)) (y := lay.nB) (by rw [hh 0 (by norm_num)]; rfl) (hWn _ (by omega))
  have GP := Sr2lnkrexG.prod (b := sr2lakptHB f lay.tys lay.nTy) (fun β => f (lay.ty β))
    GnB (by have := hWn (lay.nB + 1) (by unfold sr2lakptHPW; omega); push_cast at this ⊢; omega)
    (fun β hβ => sr2lakptH_blk f (CTX := CTX) hβ hlay hLP hPS hty hW)
    (fun j hj => hWn _ (by
      have := sr2lakptH_prod_le f hf lay hj
      unfold sr2lakptHPW; omega))
  refine (Sr2lnkrexG.lett GLy GP).mono ?_
  unfold sr2lakptHPT
  omega

end Val

/-- Time of the product procedure. -/
def sr2lakptHPTM (lay : Sr2lakLay) : ℕ := sr2lakptHPT lay + 30

/-- **The product procedure**: args `[CTX, PB]`, returns `∏_β f (ty β)`, keeps everything below `PB`. -/
theorem sr2lakptH_pe_meets (f : Sr2lakTy → ℕ) (hf : ∀ τ, 1 ≤ f τ) {lim : Limits} {P : Program}
    {dp p iDiv iPow iLog : ℕ} {lay : Sr2lakLay}
    (hp : P[p]? = some (sr2lnkrexBody 2 1 iDiv iPow iLog (sr2lakptHPE f lay.tys lay.nTy)))
    (hdiv : P[iDiv]? = some srDivNatBody) (hpow : P[iPow]? = some paPow2Body)
    (hlog : P[iLog]? = some srLog2Body) {μ : ℕ → ℤ} {CTX PB LAY : ℕ}
    (hC2 : μ (CTX + 2) = (LAY : ℤ)) (hCP : CTX + 3 ≤ PB)
    (hlay : Seg μ LAY (sr2lakqLay lay)) (hLP : LAY + (28 + 18 * lay.nB) ≤ PB) (hPS : PB ≤ lim.space)
    (hty : ∀ β < lay.nB, lay.blkTy β < lay.nTy)
    (hsp : PB + 60 ≤ lim.space) (hW : ((lim.space + sr2lakptHPW f lay : ℕ) : ℤ) ≤ lim.word)
    (hd : dp < lim.depth) :
    Meets lim P p dp [(CTX : ℤ), (PB : ℤ)] μ (sr2lakptHPTM lay)
      fun res μ' => res = (∏ β ∈ range lay.nB, f (lay.ty β) : ℕ) ∧ ∀ a < PB, μ' a = μ a := by
  have hsw : (lim.space : ℤ) ≤ lim.word :=
    le_trans (by exact_mod_cast (show lim.space ≤ lim.space + sr2lakptHPW f lay by omega)) hW
  have hout : ∀ a, a < PB → sr2lnkrtEdIn PB [(CTX : ℤ), (PB : ℤ)] μ a = μ a := fun a ha =>
    sr2lnkrtEd_in_out (Or.inl ha)
  have hlayν : Seg (sr2lnkrtEdIn PB [(CTX : ℤ), (PB : ℤ)] μ) LAY (sr2lakqLay lay) := fun i hi => by
    rw [hout _ (by have := sr2lakqk_lay_len lay; omega)]; exact hlay i hi
  have G := sr2lakptH_pe_val (W := lim.word) (S := lim.space) (PB := PB) (D := 60)
    (ν := sr2lnkrtEdIn PB [(CTX : ℤ), (PB : ℤ)] μ) f hf (CTX := CTX) (LAY := LAY) (lay := lay)
    (by rw [hout _ (by omega)]; exact hC2) hCP hlayν hLP hPS hty hW
  have hm := sr2lnkrex_meets (lim := lim) (dp := dp) (p := p) (na := 2) (pb := 1) (PB := PB)
    (D := 60) hp hdiv hpow hlog (args := [(CTX : ℤ), (PB : ℤ)]) (μ := μ) rfl (by norm_num)
    rfl (by have := sr2lakptH_pe_dep f lay.tys lay.nTy; omega) hsp hsw hd
    (by intro a ha; simp at ha; rcases ha with rfl | rfl <;> positivity)
    (by simpa using G.2.1)
  have e : ([(CTX : ℤ), (PB : ℤ)].map Int.toNat) = [CTX, PB] := by simp
  rw [e] at hm
  refine hm.mono ?_ fun res μ' ⟨h1, h2⟩ => ⟨?_, fun a ha => h2 a (by omega)⟩
  · have := G.2.2; unfold sr2lakptHPTM; omega
  · rw [h1, G.1]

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
# W16(a) affine kind RAM, point data: the header expressions (`ModSr2LayAffineKindRamFrPtsHdE`)

Prefix `sr2lakptH`. The three header values as expressions over the env
`[a0, a1, a2, CTX, PB]` (+ `LAY = CTX[2]` at level 5):

* `nOut = max 1 (2^US · (nP / srcW + 1) · RKA[2^{17 mF}])` (`sr2lakptHEo`, `a1 = nP`);
* `nRP = max 1 (2^UT · (numR / tgtW + 1) · RKr)` (`sr2lakptHEr`, `a0 = numR`, `a1 = RKr`);
* `nMP = max 1 ((numJ / nP + 1) · (2^RL · 17^NU · DKW))` (`sr2lakptHEm`, `a0 = DKW`, `a1 = nP`,
  `a2 = numJ`).

The shared shape `max 1 (2^u · (n / (2^(u+o+f)·lab) + 1) · R)` is `sr2lakptHG` (rule `sr2lakptH_g`).
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset Sr2lnkrexE

/-- `max 1 (2^hdr[u] · (env[i] / (2^(u+o+f)·lab) + 1) · R)` (env `[…, LAY]` at level `5`). -/
def sr2lakptHG (i u o f lb : ℕ) (R : Sr2lnkrexE) : Sr2lnkrexE :=
  lett (sr2lakptHQ i u o f lb) <|
  lett (sr2lakptHl u) <|
  lett R <|
  lett (mul (mul (pow2 (v 7)) (add (v 6) (c 1))) (v 8)) <|
  Sr2lnkrexE.lt (v 9) (c 1) (c 1) (v 9)

/-- The time of `sr2lakptHG` (besides `Q` and `R`). -/
def sr2lakptHGT (N B tR Ub : ℕ) : ℕ := 600 + sr2lakptHQT N B + tR + 30 * Ub

section Rule

variable {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ}

set_option maxHeartbeats 4000000 in
theorem sr2lakptH_g {numR nP numJ CTX LAY n u o f lb x2 x3 xl x1 N B i r Rb tR : ℕ} {R : Sr2lnkrexE}
    (hi : i < 6) (hn : [numR, nP, numJ, CTX, PB, LAY].getD i 0 = n) (hnN : n ≤ N)
    (hS : LAY + 28 ≤ S) (hP : LAY + 28 ≤ PB) (hu : u < 28) (ho : o < 28) (hf : f < 28)
    (hlb : lb < 28)
    (h1 : ν (LAY + u) = x1) (h2 : ν (LAY + o) = x2) (h3 : ν (LAY + f) = x3)
    (hl : ν (LAY + lb) = xl) (hxl : 1 ≤ xl) (hxB : xl ≤ B)
    (hR : ∀ q : ℕ, Sr2lnkrexG W S PB D ν R ([numR, nP, numJ, CTX, PB, LAY] ++ [q] ++ [x1]) r tR)
    (hr : r ≤ Rb) (hRb : 1 ≤ Rb) (hLW : ((LAY + 28 : ℕ) : ℤ) ≤ W)
    (hW : ((16 * (N + (2 * N + 2) * B + x1 + x2 + x3 + 60) : ℕ) : ℤ) ≤ W)
    (hZ : ((2 ^ x1 * (N + 1) * Rb + x1 + 60 : ℕ) : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν (sr2lakptHG i u o f lb R) [numR, nP, numJ, CTX, PB, LAY]
      (max 1 (2 ^ x1 * (n / (2 ^ (x1 + x2 + x3) * xl) + 1) * r))
      (sr2lakptHGT N B tR x1) := by
  have Gq := sr2lakptH_q (W := W) (S := S) (PB := PB) (D := D) (ν := ν) hi hn hnN hS hP hu ho hf hlb
    h1 h2 h3 hl hxl hxB hLW hW
  set q := n / (2 ^ (x1 + x2 + x3) * xl) with hq
  have hqN : q ≤ N := le_trans (Nat.div_le_self _ _) hnN
  have hZn : ∀ m : ℕ, m ≤ 2 ^ x1 * (N + 1) * Rb + x1 + 60 → (m : ℤ) ≤ W := fun m hm =>
    le_trans (by exact_mod_cast hm) hZ
  have hP1 : 1 ≤ 2 ^ x1 := Nat.one_le_two_pow
  have hzq : 2 ^ x1 * (q + 1) ≤ 2 ^ x1 * (N + 1) := Nat.mul_le_mul_left _ (by omega)
  have hz : 2 ^ x1 * (q + 1) * r ≤ 2 ^ x1 * (N + 1) * Rb := Nat.mul_le_mul hzq hr
  have hzq' : 2 ^ x1 * (q + 1) ≤ 2 ^ x1 * (N + 1) * Rb := by
    calc 2 ^ x1 * (q + 1) ≤ 2 ^ x1 * (N + 1) := hzq
      _ = 2 ^ x1 * (N + 1) * 1 := (Nat.mul_one _).symm
      _ ≤ _ := Nat.mul_le_mul_left _ hRb
  have hbig1 : N + 1 ≤ 2 ^ x1 * (N + 1) * Rb := by
    calc N + 1 = 1 * (N + 1) * 1 := by ring
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul hP1 le_rfl) hRb
  have hbig2 : 2 ^ x1 ≤ 2 ^ x1 * (N + 1) * Rb := by
    calc 2 ^ x1 = 2 ^ x1 * 1 * 1 := by ring
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul le_rfl (by omega)) hRb
  have hxZ : x1 ≤ 2 ^ x1 * (N + 1) * Rb + x1 + 60 := by omega
  have hrZ : r ≤ 2 ^ x1 * (N + 1) * Rb + x1 + 60 := by
    have : 1 * 1 * Rb ≤ 2 ^ x1 * (N + 1) * Rb := Nat.mul_le_mul (Nat.mul_le_mul hP1 (by omega)) le_rfl
    omega
  have hLx : x1 < 28 → True := fun _ => trivial
  have GU : Sr2lnkrexG W S PB D ν (sr2lakptHl u) ([numR, nP, numJ, CTX, PB, LAY] ++ [q]) x1 60 :=
    sr2lakptH_hl (LAY := LAY) (a := u) (x := x1) (by simp) rfl (by omega) (by omega) h1 (hZn _ (by omega))
      (le_trans (by exact_mod_cast (by omega : LAY ≤ LAY + 28)) hLW) (hZn _ (by omega))
      (le_trans (by exact_mod_cast (by omega : LAY + u ≤ LAY + 28)) hLW)
  have Gr := hR q
  have G7 : Sr2lnkrexG W S PB D ν (v 7) ([numR, nP, numJ, CTX, PB, LAY] ++ [q] ++ [x1] ++ [r]) x1 15 :=
    Sr2lnkrexG.v (by simp) (by show (x1 : ℤ) ≤ W; exact hZn _ hxZ)
  have G6 : Sr2lnkrexG W S PB D ν (v 6) ([numR, nP, numJ, CTX, PB, LAY] ++ [q] ++ [x1] ++ [r]) q 15 :=
    Sr2lnkrexG.v (by simp) (by show (q : ℤ) ≤ W; exact hZn _ (by
      omega))
  have G8 : Sr2lnkrexG W S PB D ν (v 8) ([numR, nP, numJ, CTX, PB, LAY] ++ [q] ++ [x1] ++ [r]) r 15 :=
    Sr2lnkrexG.v (by simp) (by show (r : ℤ) ≤ W; exact hZn _ hrZ)
  have Gc1 := Sr2lnkrexG.c (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
    (env := [numR, nP, numJ, CTX, PB, LAY] ++ [q] ++ [x1] ++ [r]) (n := 1) (hZn _ (by omega))
  have Gp := Sr2lnkrexG.pow2 G7 (hZn _ (by
    omega))
  have Gs := Sr2lnkrexG.add G6 Gc1 (hZn _ (by
    omega))
  have Gm1 := Sr2lnkrexG.mul Gp Gs (hZn _ (by omega))
  have Gm2 := Sr2lnkrexG.mul Gm1 G8 (hZn _ (by omega))
  have Gc1' := Sr2lnkrexG.c (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
    (env := [numR, nP, numJ, CTX, PB, LAY] ++ [q] ++ [x1] ++ [r] ++ [2 ^ x1 * (q + 1) * r])
    (n := 1) (hZn _ (by omega))
  have G9 : Sr2lnkrexG W S PB D ν (v 9)
      ([numR, nP, numJ, CTX, PB, LAY] ++ [q] ++ [x1] ++ [r] ++ [2 ^ x1 * (q + 1) * r])
      (2 ^ x1 * (q + 1) * r) 15 :=
    Sr2lnkrexG.v (by simp) (by show ((2 ^ x1 * (q + 1) * r : ℕ) : ℤ) ≤ W; exact hZn _ (by omega))
  have Gfin := Sr2lnkrexG.lt G9 Gc1' (fun _ => Gc1') (fun _ => G9)
  have hmax : (if 2 ^ x1 * (q + 1) * r < 1 then 1 else 2 ^ x1 * (q + 1) * r) =
      max 1 (2 ^ x1 * (q + 1) * r) := by split_ifs <;> omega
  have e9 : ([numR, nP, numJ, CTX, PB, LAY] ++ [q] ++ [x1] ++ [r] ++ [2 ^ x1 * (q + 1) * r]).getD 9 0
      = 2 ^ x1 * (q + 1) * r := rfl
  have G := Sr2lnkrexG.lett Gq (Sr2lnkrexG.lett GU (Sr2lnkrexG.lett Gr (Sr2lnkrexG.lett Gm2 Gfin)))
  rw [hmax] at G
  refine G.mono ?_
  unfold sr2lakptHGT
  omega

end Rule

/-! ## The three expressions -/

section Exprs

/-- `RKA[2^{17 mF}]` (env level `5` = `LAY`; `CTX[10] = RKA`). -/
def sr2lakptHRkaE : Sr2lnkrexE :=
  ld (add (ld (add (v 3) (c 10))) (pow2 (mul (c 17) (sr2lakptHl 8))))

/-- **`nOut`** (env `[numR, nP, numJ, CTX, PB]`). -/
def sr2lakptHEo : Sr2lnkrexE :=
  lett (ld (add (v 3) (c 2))) (sr2lakptHG 1 21 22 23 18 sr2lakptHRkaE)

/-- **`nRP`** (env `[numR, RKr, numJ, CTX, PB]`). -/
def sr2lakptHEr : Sr2lnkrexE :=
  lett (ld (add (v 3) (c 2))) (sr2lakptHG 0 24 25 26 19 (v 1))

/-- `2^{17 mF}`-sized word budget of `nOut`. -/
def sr2lakptHWo (nP : ℕ) (lay : Sr2lakLay) : ℕ :=
  16 * (nP + (2 * nP + 2) * lay.labS + (lay.US + lay.OS + lay.FS) + 60) +
    2 ^ lay.US * (nP + 1) * 2 ^ (17 * lay.mF) + lay.US + 2 * 2 ^ (17 * lay.mF) + 17 * lay.mF + 200

/-- Time of `nOut`. -/
def sr2lakptHTo (nP : ℕ) (lay : Sr2lakLay) : ℕ :=
  1000 + sr2lakptHGT nP lay.labS (500 + 30 * (17 * lay.mF)) lay.US

/-- **`nMP`** (env `[DKW, nP, numJ, CTX, PB]`). -/
def sr2lakptHEm : Sr2lnkrexE :=
  lett (ld (add (v 3) (c 2))) <|
  lett (eq (v 1) (c 0) (c 0) (sr2lnkrexmLdiv 6 (v 2) (v 1))) <|
  lett (sr2lakptHl 5) <|
  lett (red .prod (sub (add (sr2lakptHl 1) (sr2lakptHl 4)) (sr2lakptHl 27)) (c 1) (c 17)) <|
  lett (mul (mul (pow2 (v 7)) (v 8)) (v 0)) <|
  lett (mul (add (v 6) (c 1)) (v 9)) <|
  Sr2lnkrexE.lt (v 10) (c 1) (c 1) (v 10)

end Exprs

section Val

variable {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ}

theorem sr2lakptH_labS_pos (lay : Sr2lakLay) : 1 ≤ lay.labS := by
  have : 0 < lay.labS := by unfold Sr2lakLay.labS; positivity
  omega

theorem sr2lakptH_labT_pos (lay : Sr2lakLay) : 1 ≤ lay.labT := by
  have : 0 < lay.labT := by unfold Sr2lakLay.labT; positivity
  omega

theorem sr2lakptH_srcW_eq (lay : Sr2lakLay) :
    2 ^ (lay.US + lay.OS + lay.FS) * lay.labS = lay.srcW := by
  unfold Sr2lakLay.srcW; rw [pow_add, pow_add]

theorem sr2lakptH_tgtW_eq (lay : Sr2lakLay) :
    2 ^ (lay.UT + lay.OT + lay.FT) * lay.labT = lay.tgtW := by
  unfold Sr2lakLay.tgtW; rw [pow_add, pow_add]

set_option maxHeartbeats 4000000 in
/-- **The value of `nOut`** (`cnt = RKA[2^{17 mF}]`). -/
theorem sr2lakptH_eo {lay : Sr2lakLay} {numR nP numJ CTX LAY RKA cnt : ℕ}
    (hC2 : ν (CTX + 2) = (LAY : ℤ)) (hC10 : ν (CTX + 10) = (RKA : ℤ)) (hCP : CTX + 11 ≤ PB)
    (hlay : Seg ν LAY (sr2lakqLay lay)) (hLP : LAY + 28 ≤ PB) (hPS : PB ≤ S)
    (hrka : ν (RKA + 2 ^ (17 * lay.mF)) = (cnt : ℤ)) (hRP : RKA + 2 ^ (17 * lay.mF) < PB)
    (hcnt : cnt ≤ 2 ^ (17 * lay.mF))
    (hW : ((S + sr2lakptHWo nP lay : ℕ) : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν sr2lakptHEo [numR, nP, numJ, CTX, PB]
      (max 1 (2 ^ lay.US * (nP / lay.srcW + 1) * cnt)) (sr2lakptHTo nP lay) := by
  have hWn : ∀ m : ℕ, m ≤ S + sr2lakptHWo nP lay → (m : ℤ) ≤ W := fun m hm =>
    le_trans (by exact_mod_cast hm) hW
  have hh : ∀ e, e < 28 → ν (LAY + e) = (((sr2lakqHdr lay).getD e 0 : ℕ) : ℤ) :=
    fun e he => sr2lakqk_seg_hdr hlay he
  have hX : 1 ≤ 2 ^ (17 * lay.mF) := Nat.one_le_two_pow
  have hmF : 17 * lay.mF < 2 ^ (17 * lay.mF) := Nat.lt_two_pow_self
  have hlab := sr2lakptH_labS_pos lay
  have GLy : Sr2lnkrexG W S PB D ν (ld (add (v 3) (c 2))) [numR, nP, numJ, CTX, PB] LAY 60 :=
    (Sr2lnkrexG.ldv (Sr2lnkrexG.add (Sr2lnkrexG.v (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
      (env := [numR, nP, numJ, CTX, PB]) (k := 3) (by simp) (by show (CTX : ℤ) ≤ W; exact hWn _ (by omega)))
      (Sr2lnkrexG.c (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := [numR, nP, numJ, CTX, PB])
        (n := 2) (hWn _ (by unfold sr2lakptHWo; omega))) (hWn (CTX + 2) (by omega)))
      (by show CTX + 2 < S; omega) (Or.inl (by show CTX + 2 < PB; omega)) hC2 (hWn _ (by omega))).mono (by omega)
  have hR : ∀ q : ℕ, Sr2lnkrexG W S PB D ν sr2lakptHRkaE
      ([numR, nP, numJ, CTX, PB, LAY] ++ [q] ++ [lay.US]) cnt (500 + 30 * (17 * lay.mF)) := by
    intro q
    have Gm := sr2lakptH_hl (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (LAY := LAY) (a := 8)
      (x := lay.mF) (env := [numR, nP, numJ, CTX, PB, LAY] ++ [q] ++ [lay.US]) (by simp) rfl
      (by omega) (by omega) (by rw [hh 8 (by norm_num)]; rfl) (hWn _ (by unfold sr2lakptHWo; omega))
      (hWn _ (by omega)) (hWn _ (by unfold sr2lakptHWo; omega)) (hWn _ (by omega))
    have Gp := Sr2lnkrexG.pow2 (Sr2lnkrexG.mul (Sr2lnkrexG.c (W := W) (S := S) (PB := PB) (D := D)
      (ν := ν) (env := [numR, nP, numJ, CTX, PB, LAY] ++ [q] ++ [lay.US]) (n := 17)
      (hWn _ (by unfold sr2lakptHWo; omega))) Gm (hWn _ (by unfold sr2lakptHWo; omega)))
      (hWn _ (by unfold sr2lakptHWo; omega))
    have Gc : Sr2lnkrexG W S PB D ν (ld (add (v 3) (c 10)))
        ([numR, nP, numJ, CTX, PB, LAY] ++ [q] ++ [lay.US]) RKA 60 :=
      (Sr2lnkrexG.ldv (Sr2lnkrexG.add (Sr2lnkrexG.v (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
        (env := [numR, nP, numJ, CTX, PB, LAY] ++ [q] ++ [lay.US]) (k := 3) (by simp)
        (by show (CTX : ℤ) ≤ W; exact hWn _ (by omega)))
        (Sr2lnkrexG.c (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
          (env := [numR, nP, numJ, CTX, PB, LAY] ++ [q] ++ [lay.US]) (n := 10)
          (hWn _ (by unfold sr2lakptHWo; omega))) (hWn (CTX + 10) (by omega)))
        (by show CTX + 10 < S; omega) (Or.inl (by show CTX + 10 < PB; omega)) hC10 (hWn _ (by omega))).mono (by omega)
    have Ga := Sr2lnkrexG.add Gc Gp (hWn _ (by unfold sr2lakptHWo; omega))
    have Gl := Sr2lnkrexG.ldv Ga (by omega) (Or.inl (by omega)) hrka (hWn _ (by
      have := hcnt; unfold sr2lakptHWo; omega))
    refine Gl.mono ?_
    omega
  have hUS : ν (LAY + 21) = (lay.US : ℤ) := by rw [hh 21 (by norm_num)]; rfl
  have hOS : ν (LAY + 22) = (lay.OS : ℤ) := by rw [hh 22 (by norm_num)]; rfl
  have hFS : ν (LAY + 23) = (lay.FS : ℤ) := by rw [hh 23 (by norm_num)]; rfl
  have hLB : ν (LAY + 18) = (lay.labS : ℤ) := by rw [hh 18 (by norm_num)]; rfl
  have G := Sr2lnkrexG.lett GLy (sr2lakptH_g (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
    (numR := numR) (nP := nP) (numJ := numJ) (CTX := CTX) (LAY := LAY) (n := nP) (i := 1)
    (N := nP) (B := lay.labS) (r := cnt) (Rb := 2 ^ (17 * lay.mF)) (R := sr2lakptHRkaE)
    (by norm_num) rfl le_rfl (by omega) (by omega) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hUS hOS hFS hLB hlab le_rfl hR hcnt hX (hWn _ (by omega))
    (hWn _ (by unfold sr2lakptHWo; omega)) (hWn _ (by unfold sr2lakptHWo; omega)))
  rw [sr2lakptH_srcW_eq lay] at G
  refine G.mono ?_
  unfold sr2lakptHTo
  omega

/-- Word budget of `nRP` (`rk = RKr`). -/
def sr2lakptHWr (numR rk : ℕ) (lay : Sr2lakLay) : ℕ :=
  16 * (numR + (2 * numR + 2) * lay.labT + (lay.UT + lay.OT + lay.FT) + 60) +
    2 ^ lay.UT * (numR + 1) * rk + lay.UT + rk + 200

/-- Time of `nRP`. -/
def sr2lakptHTr (numR : ℕ) (lay : Sr2lakLay) : ℕ :=
  1000 + sr2lakptHGT numR lay.labT 100 lay.UT

set_option maxHeartbeats 4000000 in
/-- **The value of `nRP`** (`rk = RKr`, the second argument). -/
theorem sr2lakptH_er {lay : Sr2lakLay} {numR nP numJ CTX LAY rk : ℕ}
    (hC2 : ν (CTX + 2) = (LAY : ℤ)) (hCP : CTX + 3 ≤ PB)
    (hlay : Seg ν LAY (sr2lakqLay lay)) (hLP : LAY + 28 ≤ PB) (hPS : PB ≤ S)
    (hrk : 1 ≤ rk) (hW : ((S + sr2lakptHWr numR rk lay : ℕ) : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν sr2lakptHEr [numR, rk, numJ, CTX, PB]
      (max 1 (2 ^ lay.UT * (numR / lay.tgtW + 1) * rk)) (sr2lakptHTr numR lay) := by
  have hWn : ∀ m : ℕ, m ≤ S + sr2lakptHWr numR rk lay → (m : ℤ) ≤ W := fun m hm =>
    le_trans (by exact_mod_cast hm) hW
  have hh : ∀ e, e < 28 → ν (LAY + e) = (((sr2lakqHdr lay).getD e 0 : ℕ) : ℤ) :=
    fun e he => sr2lakqk_seg_hdr hlay he
  have hlab := sr2lakptH_labT_pos lay
  have GLy : Sr2lnkrexG W S PB D ν (ld (add (v 3) (c 2))) [numR, rk, numJ, CTX, PB] LAY 60 :=
    (Sr2lnkrexG.ldv (Sr2lnkrexG.add (Sr2lnkrexG.v (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
      (env := [numR, rk, numJ, CTX, PB]) (k := 3) (by simp) (by show (CTX : ℤ) ≤ W; exact hWn _ (by omega)))
      (Sr2lnkrexG.c (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := [numR, rk, numJ, CTX, PB])
        (n := 2) (hWn _ (by unfold sr2lakptHWr; omega))) (hWn (CTX + 2) (by omega)))
      (by show CTX + 2 < S; omega) (Or.inl (by show CTX + 2 < PB; omega)) hC2 (hWn _ (by omega))).mono (by omega)
  have hR : ∀ q : ℕ, Sr2lnkrexG W S PB D ν (v 1)
      ([numR, rk, numJ, CTX, PB, LAY] ++ [q] ++ [lay.UT]) rk 100 := by
    intro q
    exact (Sr2lnkrexG.v (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
      (env := [numR, rk, numJ, CTX, PB, LAY] ++ [q] ++ [lay.UT]) (k := 1) (by simp)
      (by show (rk : ℤ) ≤ W; exact hWn _ (by unfold sr2lakptHWr; omega))).mono (by omega)
  have hUT : ν (LAY + 24) = (lay.UT : ℤ) := by rw [hh 24 (by norm_num)]; rfl
  have hOT : ν (LAY + 25) = (lay.OT : ℤ) := by rw [hh 25 (by norm_num)]; rfl
  have hFT : ν (LAY + 26) = (lay.FT : ℤ) := by rw [hh 26 (by norm_num)]; rfl
  have hLB : ν (LAY + 19) = (lay.labT : ℤ) := by rw [hh 19 (by norm_num)]; rfl
  have G := Sr2lnkrexG.lett GLy (sr2lakptH_g (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
    (numR := numR) (nP := rk) (numJ := numJ) (CTX := CTX) (LAY := LAY) (n := numR) (i := 0)
    (N := numR) (B := lay.labT) (r := rk) (Rb := rk) (R := v 1)
    (by norm_num) rfl le_rfl (by omega) (by omega) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hUT hOT hFT hLB hlab le_rfl hR le_rfl hrk (hWn _ (by omega))
    (hWn _ (by unfold sr2lakptHWr; omega)) (hWn _ (by unfold sr2lakptHWr; omega)))
  rw [sr2lakptH_tgtW_eq lay] at G
  refine G.mono ?_
  unfold sr2lakptHTr
  omega

/-- Word budget of `nMP` (`dk = DKW`). -/
def sr2lakptHWm (numJ nP dk : ℕ) (lay : Sr2lakLay) : ℕ :=
  16 * (numJ + nP + 2) + (numJ + 1) * (2 ^ lay.RL * 17 ^ sr2lagNU (lay := lay) * dk) +
    (lay.dX + lay.SP + lay.JT) + lay.RL + 200

/-- Time of `nMP`. -/
def sr2lakptHTm (numJ nP : ℕ) (lay : Sr2lakLay) : ℕ :=
  2000 + sr2lnkrexmLdT numJ nP + 30 * lay.RL + 70 * sr2lagNU (lay := lay)

end Val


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
# W16(a) affine kind RAM, point data: the value of `nMP` (`ModSr2LayAffineKindRamFrPtsHdM`)

Prefix `sr2lakptH`. Rule `sr2lakptH_em`: `sr2lakptHEm` at env `[DKW, nP, numJ, CTX, PB]` has value
`max 1 ((numJ / nP + 1) · (2^RL · 17^NU · DKW))`.
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset Sr2lnkrexE

section Val

variable {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ}

theorem sr2lakptH_vk {env : List ℕ} {k x : ℕ} (hk : k < env.length) (hx : env.getD k 0 = x)
    (hW : (x : ℤ) ≤ W) : Sr2lnkrexG W S PB D ν (v k) env x 15 := by
  have := Sr2lnkrexG.v (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := env) hk
    (by rw [hx]; exact hW)
  rwa [hx] at this

set_option maxHeartbeats 8000000 in
/-- **The value of `nMP`.** -/
theorem sr2lakptH_em {lay : Sr2lakLay} {nP numJ CTX LAY dk : ℕ}
    (hC2 : ν (CTX + 2) = (LAY : ℤ)) (hCP : CTX + 3 ≤ PB)
    (hlay : Seg ν LAY (sr2lakqLay lay)) (hLP : LAY + 28 ≤ PB) (hPS : PB ≤ S)
    (hdk : 1 ≤ dk) (hW : ((S + sr2lakptHWm numJ nP dk lay : ℕ) : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν sr2lakptHEm [dk, nP, numJ, CTX, PB]
      (max 1 ((numJ / nP + 1) * (2 ^ lay.RL * 17 ^ sr2lagNU (lay := lay) * dk)))
      (sr2lakptHTm numJ nP lay) := by
  have hWn : ∀ m : ℕ, m ≤ S + sr2lakptHWm numJ nP dk lay → (m : ℤ) ≤ W := fun m hm =>
    le_trans (by exact_mod_cast hm) hW
  have hh : ∀ e, e < 28 → ν (LAY + e) = (((sr2lakqHdr lay).getD e 0 : ℕ) : ℤ) :=
    fun e he => sr2lakqk_seg_hdr hlay he
  have hX1 : 1 ≤ 2 ^ lay.RL := Nat.one_le_two_pow
  have hX2 : 1 ≤ 17 ^ sr2lagNU (lay := lay) := Nat.one_le_pow _ _ (by norm_num)
  set NU := sr2lagNU (lay := lay) with hNU
  set P := 2 ^ lay.RL * 17 ^ NU * dk with hP
  have hP1 : 1 ≤ P := Nat.mul_pos (Nat.mul_pos hX1 hX2) hdk
  have hPa : 2 ^ lay.RL ≤ P := by
    calc 2 ^ lay.RL = 2 ^ lay.RL * 1 * 1 := by ring
      _ ≤ P := Nat.mul_le_mul (Nat.mul_le_mul le_rfl hX2) hdk
  have hPb : 17 ^ NU ≤ P := by
    calc 17 ^ NU = 1 * 17 ^ NU * 1 := by ring
      _ ≤ P := Nat.mul_le_mul (Nat.mul_le_mul hX1 le_rfl) hdk
  have hPc : 2 ^ lay.RL * 17 ^ NU ≤ P := by
    calc 2 ^ lay.RL * 17 ^ NU = 2 ^ lay.RL * 17 ^ NU * 1 := by ring
      _ ≤ P := Nat.mul_le_mul le_rfl hdk
  have hPd : dk ≤ P := by
    calc dk = 1 * 1 * dk := by ring
      _ ≤ P := Nat.mul_le_mul (Nat.mul_le_mul hX1 hX2) le_rfl
  have hRLx : lay.RL < 2 ^ lay.RL := Nat.lt_two_pow_self
  have hNUx : NU < 17 ^ NU := Nat.lt_pow_self (by norm_num)
  have hQP : (numJ + 1) * P ≥ P := Nat.le_mul_of_pos_left _ (by omega)
  have hWm : sr2lakptHWm numJ nP dk lay = 16 * (numJ + nP + 2) + (numJ + 1) * P +
      (lay.dX + lay.SP + lay.JT) + lay.RL + 200 := rfl
  have hLy : Sr2lnkrexG W S PB D ν (ld (add (v 3) (c 2))) [dk, nP, numJ, CTX, PB] LAY 60 :=
    (Sr2lnkrexG.ldv (Sr2lnkrexG.add (Sr2lnkrexG.v (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
      (env := [dk, nP, numJ, CTX, PB]) (k := 3) (by simp) (by show (CTX : ℤ) ≤ W; exact hWn _ (by omega)))
      (Sr2lnkrexG.c (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := [dk, nP, numJ, CTX, PB])
        (n := 2) (hWn _ (by omega))) (hWn (CTX + 2) (by omega)))
      (by show CTX + 2 < S; omega) (Or.inl (by show CTX + 2 < PB; omega)) hC2 (hWn _ (by omega))).mono (by omega)
  -- the quotient numJ / nP
  have Gq : Sr2lnkrexG W S PB D ν (Sr2lnkrexE.eq (v 1) (c 0) (c 0) (sr2lnkrexmLdiv 6 (v 2) (v 1)))
      ([dk, nP, numJ, CTX, PB] ++ [LAY]) (numJ / nP)
      (15 + 10 + 12 + max 10 (15 + 15 + sr2lnkrexmLdT numJ nP)) := by
    have G1 : Sr2lnkrexG W S PB D ν (v 1) ([dk, nP, numJ, CTX, PB] ++ [LAY]) nP 15 :=
      Sr2lnkrexG.v (by simp) (by show (nP : ℤ) ≤ W; exact hWn _ (by omega))
    have G0 := Sr2lnkrexG.c (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
      (env := [dk, nP, numJ, CTX, PB] ++ [LAY]) (n := 0) (hWn _ (by omega))
    have Ge := Sr2lnkrexG.eq G1 G0 (fun _ => G0) (fun hne =>
      (Sr2lnkrexG.ldiv (ℓ := 6) (by simp)
        (Sr2lnkrexG.v (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (k := 2)
          (env := [dk, nP, numJ, CTX, PB] ++ [LAY]) (by simp)
          (by show (numJ : ℤ) ≤ W; exact hWn _ (by omega)) : Sr2lnkrexG W S PB D ν (v 2)
            ([dk, nP, numJ, CTX, PB] ++ [LAY]) numJ 15)
        (Sr2lnkrexG.v (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (k := 1)
          (env := [dk, nP, numJ, CTX, PB] ++ [LAY] ++ [numJ]) (by simp)
          (by show (nP : ℤ) ≤ W; exact hWn _ (by omega)) : Sr2lnkrexG W S PB D ν (v 1)
            ([dk, nP, numJ, CTX, PB] ++ [LAY] ++ [numJ]) nP 15)
        (Nat.one_le_iff_ne_zero.2 hne) (hWn (16 * (numJ + nP + 2)) (by omega)) :
        Sr2lnkrexG W S PB D ν (sr2lnkrexmLdiv 6 (v 2) (v 1)) ([dk, nP, numJ, CTX, PB] ++ [LAY])
          (numJ / nP) (15 + 15 + sr2lnkrexmLdT numJ nP)))
    have hq : (if nP = 0 then 0 else numJ / nP) = numJ / nP := by split_ifs with h <;> simp [h]
    rw [hq] at Ge
    exact Ge
  have hqJ : numJ / nP ≤ numJ := Nat.div_le_self _ _
  set q := numJ / nP with hq
  have hhv : ∀ a x : ℕ, a < 28 → ν (LAY + a) = x → x ≤ S + sr2lakptHWm numJ nP dk lay →
      ∀ env : List ℕ, 5 < env.length → env.getD 5 0 = LAY →
      Sr2lnkrexG W S PB D ν (sr2lakptHl a) env x 60 := fun a x ha hx hxW env hl5 hg =>
    sr2lakptH_hl (W := W) (S := S) (PB := PB) (D := D) (ν := ν) hl5 hg (by omega) (by omega) hx
      (hWn _ hxW) (hWn LAY (by omega)) (hWn _ (by omega)) (hWn _ (by omega))
  have hRL : ν (LAY + 5) = (lay.RL : ℤ) := by rw [hh 5 (by norm_num)]; rfl
  have hdX : ν (LAY + 1) = (lay.dX : ℤ) := by rw [hh 1 (by norm_num)]; rfl
  have hSP : ν (LAY + 4) = (lay.SP : ℤ) := by rw [hh 4 (by norm_num)]; rfl
  have hJT : ν (LAY + 27) = (lay.JT : ℤ) := by rw [hh 27 (by norm_num)]; rfl
  have GRL := hhv 5 lay.RL (by norm_num) hRL (by omega) ([dk, nP, numJ, CTX, PB, LAY] ++ [q])
    (by simp) rfl
  have hdXW : lay.dX + lay.SP + lay.JT ≤ S + sr2lakptHWm numJ nP dk lay := by rw [hWm]; omega
  have G1 := hhv 1 lay.dX (by norm_num) hdX (by omega) ([dk, nP, numJ, CTX, PB, LAY] ++ [q] ++ [lay.RL])
    (by simp) rfl
  have G4 := hhv 4 lay.SP (by norm_num) hSP (by omega) ([dk, nP, numJ, CTX, PB, LAY] ++ [q] ++ [lay.RL])
    (by simp) rfl
  have G27 := hhv 27 lay.JT (by norm_num) hJT (by omega) ([dk, nP, numJ, CTX, PB, LAY] ++ [q] ++ [lay.RL])
    (by simp) rfl
  have Gn : Sr2lnkrexG W S PB D ν (sub (add (sr2lakptHl 1) (sr2lakptHl 4)) (sr2lakptHl 27))
      ([dk, nP, numJ, CTX, PB, LAY] ++ [q] ++ [lay.RL]) NU _ :=
    Sr2lnkrexG.sub (Sr2lnkrexG.add G1 G4 (hWn _ (by omega))) G27
  have hNW : (NU : ℤ) + 1 ≤ W := by
    have := hWn (NU + 1) (by omega); push_cast at this; exact this
  have Gpr := Sr2lnkrexG.prod (b := c 17) (fun _ => 17) Gn hNW
    (fun j _ => Sr2lnkrexG.c (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
      (env := [dk, nP, numJ, CTX, PB, LAY] ++ [q] ++ [lay.RL] ++ [j]) (n := 17) (hWn _ (by omega)))
    (fun j hj => by
      rw [prod_const, card_range]
      exact hWn _ (le_trans (Nat.pow_le_pow_right (by norm_num) hj) (by omega)))
  rw [prod_const, card_range] at Gpr
  have Gv7 := sr2lakptH_vk (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
    (env := [dk, nP, numJ, CTX, PB, LAY] ++ [q] ++ [lay.RL] ++ [17 ^ NU]) (k := 7) (x := lay.RL)
    (by simp) rfl (hWn _ (by omega))
  have Gv8 := sr2lakptH_vk (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
    (env := [dk, nP, numJ, CTX, PB, LAY] ++ [q] ++ [lay.RL] ++ [17 ^ NU]) (k := 8) (x := 17 ^ NU)
    (by simp) rfl (hWn _ (by omega))
  have Gv0 := sr2lakptH_vk (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
    (env := [dk, nP, numJ, CTX, PB, LAY] ++ [q] ++ [lay.RL] ++ [17 ^ NU]) (k := 0) (x := dk)
    (by simp) rfl (hWn _ (by omega))
  have Gp2 := Sr2lnkrexG.pow2 Gv7 (hWn _ (by omega))
  have Gm1 := Sr2lnkrexG.mul Gp2 Gv8 (hWn _ (by omega))
  have Gm2 := Sr2lnkrexG.mul Gm1 Gv0 (hWn _ (by omega))
  have Gw6 := sr2lakptH_vk (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
    (env := [dk, nP, numJ, CTX, PB, LAY] ++ [q] ++ [lay.RL] ++ [17 ^ NU] ++ [P]) (k := 6) (x := q)
    (by simp) rfl (hWn _ (by omega))
  have Gw9 := sr2lakptH_vk (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
    (env := [dk, nP, numJ, CTX, PB, LAY] ++ [q] ++ [lay.RL] ++ [17 ^ NU] ++ [P]) (k := 9) (x := P)
    (by simp) rfl (hWn _ (by omega))
  have Gc1 := Sr2lnkrexG.c (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
    (env := [dk, nP, numJ, CTX, PB, LAY] ++ [q] ++ [lay.RL] ++ [17 ^ NU] ++ [P]) (n := 1)
    (hWn _ (by omega))
  have Gs := Sr2lnkrexG.add Gw6 Gc1 (hWn _ (by omega))
  have Gz := Sr2lnkrexG.mul Gs Gw9 (hWn _ (by nlinarith))
  have Gv10 := sr2lakptH_vk (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
    (env := [dk, nP, numJ, CTX, PB, LAY] ++ [q] ++ [lay.RL] ++ [17 ^ NU] ++ [P] ++ [(q + 1) * P])
    (k := 10) (x := (q + 1) * P) (by simp) rfl (hWn _ (by nlinarith))
  have Gc1' := Sr2lnkrexG.c (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
    (env := [dk, nP, numJ, CTX, PB, LAY] ++ [q] ++ [lay.RL] ++ [17 ^ NU] ++ [P] ++ [(q + 1) * P])
    (n := 1) (hWn _ (by omega))
  have Gfin := Sr2lnkrexG.lt Gv10 Gc1' (fun _ => Gc1') (fun _ => Gv10)
  have hmax : (if (q + 1) * P < 1 then 1 else (q + 1) * P) = max 1 ((q + 1) * P) := by
    split_ifs <;> omega
  rw [hmax] at Gfin
  have G := Sr2lnkrexG.lett hLy (Sr2lnkrexG.lett Gq (Sr2lnkrexG.lett GRL (Sr2lnkrexG.lett Gpr
    (Sr2lnkrexG.lett Gm2 (Sr2lnkrexG.lett Gz Gfin)))))
  refine G.mono ?_
  unfold sr2lakptHTm
  have hNn : NU * (10 + 50) ≤ 70 * NU := by omega
  omega

end Val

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
# W16(a) affine kind RAM, point data: the header expression procedures (`ModSr2LayAffineKindRamFrPtsHdP`)

Prefix `sr2lakptH`. Procedure form (`sr2lnkrex_meets`) of the three header expressions: args
`[a0, a1, a2, CTX, PB]`, result the value, every cell below `PB` kept, time `60 + T`.
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset Sr2lnkrexE

theorem sr2lakptH_dep_o : 5 + sr2lnkrexDep sr2lakptHEo ≤ 60 := by
  simp only [sr2lakptHEo, sr2lakptHG, sr2lakptHQ, sr2lakptHl, sr2lakptHRkaE, sr2lnkrexmLdiv,
    sr2lnkrexDep]
  decide  -- closed after unfolding: `.c _` has depth 1 (CONSOL)

theorem sr2lakptH_dep_r : 5 + sr2lnkrexDep sr2lakptHEr ≤ 60 := by
  simp only [sr2lakptHEr, sr2lakptHG, sr2lakptHQ, sr2lakptHl, sr2lnkrexmLdiv, sr2lnkrexDep]
  decide  -- closed after unfolding: `.c _` has depth 1 (CONSOL)

theorem sr2lakptH_dep_m : 5 + sr2lnkrexDep sr2lakptHEm ≤ 60 := by
  simp only [sr2lakptHEm, sr2lakptHl, sr2lnkrexmLdiv, sr2lnkrexDep]
  decide  -- closed after unfolding: `.c _` has depth 1 (CONSOL)

/-- Generic wrapper: an expression with a `G`-derivation at the memory `ν = sr2lnkrtEdIn …`. -/
theorem sr2lakptH_proc {lim : Limits} {P : Program} {dp p iDiv iPow iLog : ℕ} {e : Sr2lnkrexE}
    {a0 a1 a2 CTX PB : ℕ} {μ : ℕ → ℤ} {val T : ℕ}
    (hp : P[p]? = some (sr2lnkrexBody 5 4 iDiv iPow iLog e))
    (hdiv : P[iDiv]? = some srDivNatBody) (hpow : P[iPow]? = some paPow2Body)
    (hlog : P[iLog]? = some srLog2Body) (hdep : 5 + sr2lnkrexDep e ≤ 60)
    (hsp : PB + 60 ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word) (hd : dp < lim.depth)
    (hG : Sr2lnkrexG lim.word lim.space PB 60
      (sr2lnkrtEdIn PB [(a0 : ℤ), (a1 : ℤ), (a2 : ℤ), (CTX : ℤ), (PB : ℤ)] μ) e
      [a0, a1, a2, CTX, PB] val T) :
    Meets lim P p dp [(a0 : ℤ), (a1 : ℤ), (a2 : ℤ), (CTX : ℤ), (PB : ℤ)] μ (60 + T)
      fun res μ' => res = (val : ℤ) ∧ ∀ a < PB, μ' a = μ a := by
  have hm := sr2lnkrex_meets (lim := lim) (dp := dp) (p := p) (na := 5) (pb := 4) (PB := PB)
    (D := 60) hp hdiv hpow hlog
    (args := [(a0 : ℤ), (a1 : ℤ), (a2 : ℤ), (CTX : ℤ), (PB : ℤ)]) (μ := μ) rfl (by norm_num)
    rfl (by omega) hsp hsw hd
    (by intro a ha; simp at ha; rcases ha with rfl | rfl | rfl | rfl | rfl <;> positivity)
    (by simpa using hG.2.1)
  have e' : ([(a0 : ℤ), (a1 : ℤ), (a2 : ℤ), (CTX : ℤ), (PB : ℤ)].map Int.toNat) =
      [a0, a1, a2, CTX, PB] := by simp
  rw [e'] at hm
  refine hm.mono ?_ fun res μ' ⟨h1, h2⟩ => ⟨?_, h2⟩
  · have := hG.2.2; omega
  · rw [h1, hG.1]

section Meets

/-- Transfer of a `Seg` to the block memory. -/
theorem sr2lakptH_seg {lay : Sr2lakLay} {PB LAY : ℕ} {args : List ℤ} {μ : ℕ → ℤ}
    (hlay : Seg μ LAY (sr2lakqLay lay)) (hLP : LAY + (28 + 18 * lay.nB) ≤ PB) :
    Seg (sr2lnkrtEdIn PB args μ) LAY (sr2lakqLay lay) := fun i hi => by
  rw [sr2lnkrtEd_in_out (Or.inl (by have := sr2lakqk_lay_len lay; omega))]; exact hlay i hi

/-- **`nOut`.** -/
theorem sr2lakptH_eo_meets {lim : Limits} {P : Program} {dp p iDiv iPow iLog : ℕ} {lay : Sr2lakLay}
    {numR nP numJ CTX LAY RKA cnt PB : ℕ} {μ : ℕ → ℤ}
    (hp : P[p]? = some (sr2lnkrexBody 5 4 iDiv iPow iLog sr2lakptHEo))
    (hdiv : P[iDiv]? = some srDivNatBody) (hpow : P[iPow]? = some paPow2Body)
    (hlog : P[iLog]? = some srLog2Body)
    (hC2 : μ (CTX + 2) = (LAY : ℤ)) (hC10 : μ (CTX + 10) = (RKA : ℤ)) (hCP : CTX + 11 ≤ PB)
    (hlay : Seg μ LAY (sr2lakqLay lay)) (hLP : LAY + (28 + 18 * lay.nB) ≤ PB)
    (hPS : PB ≤ lim.space) (hsp : PB + 60 ≤ lim.space)
    (hrka : μ (RKA + 2 ^ (17 * lay.mF)) = (cnt : ℤ)) (hRP : RKA + 2 ^ (17 * lay.mF) < PB)
    (hcnt : cnt ≤ 2 ^ (17 * lay.mF))
    (hW : ((lim.space + sr2lakptHWo nP lay : ℕ) : ℤ) ≤ lim.word) (hd : dp < lim.depth) :
    Meets lim P p dp [(numR : ℤ), (nP : ℤ), (numJ : ℤ), (CTX : ℤ), (PB : ℤ)] μ
      (60 + sr2lakptHTo nP lay)
      fun res μ' => res = ((max 1 (2 ^ lay.US * (nP / lay.srcW + 1) * cnt) : ℕ) : ℤ) ∧
        ∀ a < PB, μ' a = μ a := by
  have hsw : (lim.space : ℤ) ≤ lim.word :=
    le_trans (by exact_mod_cast (show lim.space ≤ lim.space + sr2lakptHWo nP lay by omega)) hW
  have hout : ∀ a, a < PB →
      sr2lnkrtEdIn PB [(numR : ℤ), (nP : ℤ), (numJ : ℤ), (CTX : ℤ), (PB : ℤ)] μ a = μ a :=
    fun a ha => sr2lnkrtEd_in_out (Or.inl ha)
  have G := sr2lakptH_eo (W := lim.word) (S := lim.space) (PB := PB) (D := 60)
    (ν := sr2lnkrtEdIn PB [(numR : ℤ), (nP : ℤ), (numJ : ℤ), (CTX : ℤ), (PB : ℤ)] μ)
    (lay := lay) (numR := numR) (nP := nP) (numJ := numJ) (CTX := CTX) (LAY := LAY) (RKA := RKA)
    (cnt := cnt) (by rw [hout _ (by omega)]; exact hC2) (by rw [hout _ (by omega)]; exact hC10)
    hCP (sr2lakptH_seg hlay hLP) (by omega) hPS (by rw [hout _ (by omega)]; exact hrka) hRP hcnt hW
  exact sr2lakptH_proc hp hdiv hpow hlog sr2lakptH_dep_o hsp hsw hd G

/-- **`nRP`** (second argument `rk = RKr`). -/
theorem sr2lakptH_er_meets {lim : Limits} {P : Program} {dp p iDiv iPow iLog : ℕ} {lay : Sr2lakLay}
    {numR numJ CTX LAY rk PB : ℕ} {μ : ℕ → ℤ}
    (hp : P[p]? = some (sr2lnkrexBody 5 4 iDiv iPow iLog sr2lakptHEr))
    (hdiv : P[iDiv]? = some srDivNatBody) (hpow : P[iPow]? = some paPow2Body)
    (hlog : P[iLog]? = some srLog2Body)
    (hC2 : μ (CTX + 2) = (LAY : ℤ)) (hCP : CTX + 3 ≤ PB)
    (hlay : Seg μ LAY (sr2lakqLay lay)) (hLP : LAY + (28 + 18 * lay.nB) ≤ PB)
    (hPS : PB ≤ lim.space) (hsp : PB + 60 ≤ lim.space) (hrk : 1 ≤ rk)
    (hW : ((lim.space + sr2lakptHWr numR rk lay : ℕ) : ℤ) ≤ lim.word) (hd : dp < lim.depth) :
    Meets lim P p dp [(numR : ℤ), (rk : ℤ), (numJ : ℤ), (CTX : ℤ), (PB : ℤ)] μ
      (60 + sr2lakptHTr numR lay)
      fun res μ' => res = ((max 1 (2 ^ lay.UT * (numR / lay.tgtW + 1) * rk) : ℕ) : ℤ) ∧
        ∀ a < PB, μ' a = μ a := by
  have hsw : (lim.space : ℤ) ≤ lim.word :=
    le_trans (by exact_mod_cast (show lim.space ≤ lim.space + sr2lakptHWr numR rk lay by omega)) hW
  have hout : ∀ a, a < PB →
      sr2lnkrtEdIn PB [(numR : ℤ), (rk : ℤ), (numJ : ℤ), (CTX : ℤ), (PB : ℤ)] μ a = μ a :=
    fun a ha => sr2lnkrtEd_in_out (Or.inl ha)
  have G := sr2lakptH_er (W := lim.word) (S := lim.space) (PB := PB) (D := 60)
    (ν := sr2lnkrtEdIn PB [(numR : ℤ), (rk : ℤ), (numJ : ℤ), (CTX : ℤ), (PB : ℤ)] μ)
    (lay := lay) (numR := numR) (nP := numJ) (numJ := numJ) (CTX := CTX) (LAY := LAY) (rk := rk)
    (by rw [hout _ (by omega)]; exact hC2) hCP (sr2lakptH_seg hlay hLP) (by omega) hPS hrk hW
  exact sr2lakptH_proc hp hdiv hpow hlog sr2lakptH_dep_r hsp hsw hd G

/-- **`nMP`** (first argument `dk = DKW`). -/
theorem sr2lakptH_em_meets {lim : Limits} {P : Program} {dp p iDiv iPow iLog : ℕ} {lay : Sr2lakLay}
    {nP numJ CTX LAY dk PB : ℕ} {μ : ℕ → ℤ}
    (hp : P[p]? = some (sr2lnkrexBody 5 4 iDiv iPow iLog sr2lakptHEm))
    (hdiv : P[iDiv]? = some srDivNatBody) (hpow : P[iPow]? = some paPow2Body)
    (hlog : P[iLog]? = some srLog2Body)
    (hC2 : μ (CTX + 2) = (LAY : ℤ)) (hCP : CTX + 3 ≤ PB)
    (hlay : Seg μ LAY (sr2lakqLay lay)) (hLP : LAY + (28 + 18 * lay.nB) ≤ PB)
    (hPS : PB ≤ lim.space) (hsp : PB + 60 ≤ lim.space) (hdk : 1 ≤ dk)
    (hW : ((lim.space + sr2lakptHWm numJ nP dk lay : ℕ) : ℤ) ≤ lim.word) (hd : dp < lim.depth) :
    Meets lim P p dp [(dk : ℤ), (nP : ℤ), (numJ : ℤ), (CTX : ℤ), (PB : ℤ)] μ
      (60 + sr2lakptHTm numJ nP lay)
      fun res μ' => res = ((max 1 ((numJ / nP + 1) * (2 ^ lay.RL * 17 ^ sr2lagNU (lay := lay) * dk)) : ℕ) : ℤ) ∧
        ∀ a < PB, μ' a = μ a := by
  have hsw : (lim.space : ℤ) ≤ lim.word :=
    le_trans (by exact_mod_cast (show lim.space ≤ lim.space + sr2lakptHWm numJ nP dk lay by omega)) hW
  have hout : ∀ a, a < PB →
      sr2lnkrtEdIn PB [(dk : ℤ), (nP : ℤ), (numJ : ℤ), (CTX : ℤ), (PB : ℤ)] μ a = μ a :=
    fun a ha => sr2lnkrtEd_in_out (Or.inl ha)
  have G := sr2lakptH_em (W := lim.word) (S := lim.space) (PB := PB) (D := 60)
    (ν := sr2lnkrtEdIn PB [(dk : ℤ), (nP : ℤ), (numJ : ℤ), (CTX : ℤ), (PB : ℤ)] μ)
    (lay := lay) (nP := nP) (numJ := numJ) (CTX := CTX) (LAY := LAY) (dk := dk)
    (by rw [hout _ (by omega)]; exact hC2) hCP (sr2lakptH_seg hlay hLP) (by omega) hPS hdk hW
  exact sr2lakptH_proc hp hdiv hpow hlog sr2lakptH_dep_m hsp hsw hd G

end Meets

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
# W16(a) affine kind RAM, point data: the per-point constants (`ModSr2LayAffineKindRamFrPtsPtK`)

Prefix `sr2lakptPK`.

Args `[numR, nP, numJ, CTX]`; `n1 = numR` rows `v`, `n2 = nP` points `a`, `r = v·nP + a`.
Scratch from `SC = CTX[20]`: tables `USN, UC, CXP', CAC, VSN, WSN, WC, CKP', CBC` (one entry or `dX/dZ/mF/mO`
entries per `r`; `CXP/CKP/YB/KB/OUTER/RPRE` are written straight to the output areas, so no scratch
for them). Cells `CTX + 21 .. 36` (owned by cP; the header only uses them as scratch):

    21 USN  22 UC  23 CXP  24 CAC  25 VSN  26 WSN  27 WC  28 CKP  29 CBC  (table pointers, read by
                                  Cd/Ga/Ws/Yb/Kb through `CTX[k]`)
    30 E  31 Wd  32 R     (the Bn constants: outer `US, srcW, |RepsX| = RKA[NCF]`, then rpre
                           `UT, tgtW, RKr`; written between the two Bn calls)

Pipeline (each step an existing fill, `sr2lkrf2Body`/`sr2lakrfxBody` wrapper, args `[numR, nP, …, TAB, PB, CTX]`):
USN (U) → UC (Cd, m = mF = CTX[40], kS = 21) → CXP (Ga, A = ARGF, B = UC, nc = dX) → CAC (Ga, A = MINF, nc = 1)
→ VSN (new, `…FrPtsPtV`) → WSN (Ws) → WC (Cd, m = mO = CTX[41]) → CKP (Ga, A = ARGO, B = WC, nc = dZ)
→ CBC (Ga, A = MINO, nc = 1) → YB (Yb) → KB (Kb, kC = 23) → constants (outer) → OUTER (Bn, kx = 1, RK = RKA,
BB = CAC) → constants (rpre) → RPRE (Bn, kx = 0, RK = RKB, BB = CBC) → MPRE (new, `…FrPtsPtM`).

Constants (this file): `US = LAY[21]`, `UT = LAY[24]`, `srcW = 2^(US+OS+FS)·labS` (LAY[21..23, 18]),
`tgtW = 2^(UT+OT+FT)·labT` (LAY[24..26, 19]), `|RepsX| = RKA[NCF]`, and `RKr = 17^(RHO−dZ)·Π_{β<nB}
(dense ↦ NOrb(ty β), else 1)` computed by ONE expression `sr2lakptPKRkE` (a `prod` over the blocks with a
type-test chain whose table is the per-type constant `sr2lakptPKF`); procedure `sr2nkrexBody 2 1 …` with
args `[CTX, PB]`, value `sr2lakptPKRkE_val`.
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset Sr2lnkrexE

/-! ## 1. The per-type factor and the RKr expression -/

/-- The number of local pure orbits of a type. -/
def sr2lakptPKNO (τ : Sr2lakTy) : ℕ := (univ.image (sr2lagLRepT τ)).card

/-- The factor of a type in `RKr`. -/
def sr2lakptPKF (τ : Sr2lakTy) : ℕ := if τ.dense then sr2lakptPKNO τ else 1


/-- The type-test chain (`a`: the level of the type). -/
def sr2lakptPKC (tys : ℕ → Sr2lakTy) (a : ℕ) : ℕ → ℕ → Sr2lnkrexE
  | 0, _ => c 1
  | k + 1, j => eq (v a) (c j) (c (sr2lakptPKF (tys j))) (sr2lakptPKC tys a k (j + 1))

/-- The block factor (env `[CTX, PB, LAY, β]`). -/
def sr2lakptPKB (tys : ℕ → Sr2lakTy) (nTy : ℕ) : Sr2lnkrexE :=
  lett (ld (add (v 2) (add (c 28) (mul (c 18) (v 3))))) (sr2lakptPKC tys 4 nTy 0)

/-- **The expression of `RKr`** (env `[CTX, PB]`, `CTX[2] = LAY`). -/
def sr2lakptPKRkE (tys : ℕ → Sr2lakTy) (nTy : ℕ) : Sr2lnkrexE :=
  lett (ld (add (v 0) (c 2))) <|
  mul (red .prod (sub (ld (add (v 2) (c 10))) (ld (add (v 2) (c 2)))) (c 1) (c 17))
    (red .prod (ld (add (v 2) (c 0))) (c 1) (sr2lakptPKB tys nTy))

theorem sr2lakptPK_C_dep (tys : ℕ → Sr2lakTy) (a : ℕ) :
    ∀ k j, sr2lnkrexDep (sr2lakptPKC tys a k j) ≤ 2
  | 0, _ => by simp [sr2lakptPKC, sr2lnkrexDep]
  | k + 1, j => by
    have := sr2lakptPK_C_dep tys a k (j + 1)
    simp only [sr2lakptPKC, sr2lnkrexDep]
    omega

theorem sr2lakptPK_dep (tys : ℕ → Sr2lakTy) (nTy : ℕ) :
    2 + sr2lnkrexDep (sr2lakptPKRkE tys nTy) ≤ 60 := by
  have := sr2lakptPK_C_dep tys 4 nTy 0
  simp only [sr2lakptPKRkE, sr2lakptPKB, sr2lnkrexDep]
  omega


/-! ## 2. The value -/

section Val

variable {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ}

theorem sr2lakptPK_NO_pos (τ : Sr2lakTy) : 1 ≤ sr2lakptPKNO τ := by
  unfold sr2lakptPKNO
  exact Finset.card_pos.2 (Finset.image_nonempty.2 Finset.univ_nonempty)

theorem sr2lakptPK_F_pos (τ : Sr2lakTy) : 1 ≤ sr2lakptPKF τ := by
  unfold sr2lakptPKF
  split_ifs
  · exact sr2lakptPK_NO_pos τ
  · exact le_rfl

/-- The constant bounding every factor. -/
def sr2lakptPKK (nTy : ℕ) (tys : ℕ → Sr2lakTy) : ℕ := ∑ j ∈ range nTy, sr2lakptPKF (tys j) + nTy + 1

theorem sr2lakptPK_K_ge {nTy : ℕ} (tys : ℕ → Sr2lakTy) {j : ℕ} (hj : j < nTy) :
    sr2lakptPKF (tys j) ≤ sr2lakptPKK nTy tys := by
  have := single_le_sum (f := fun j => sr2lakptPKF (tys j)) (fun _ _ => Nat.zero_le _)
    (mem_range.2 hj)
  unfold sr2lakptPKK; omega

/-- **The value of the chain.** -/
theorem sr2lakptPK_C (tys : ℕ → Sr2lakTy) {a : ℕ} {env : List ℕ} {t M : ℕ}
    (ha : a < env.length) (hta : env.getD a 0 = t) (hWn : ∀ n : ℕ, n ≤ M → (n : ℤ) ≤ W) :
    ∀ k j, j ≤ t → t < j + k → (∀ i, j ≤ i → i < j + k → i ≤ M ∧ sr2lakptPKF (tys i) ≤ M) →
      Sr2lnkrexG W S PB D ν (sr2lakptPKC tys a k j) env (sr2lakptPKF (tys t)) (40 * k + 50)
  | 0, j, h1, h2, _ => absurd h2 (by omega)
  | k + 1, j, h1, h2, hM => by
    have Gt := Sr2lnkrexG.vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν) ha hta
      (hWn t (hM t h1 (by omega)).1)
    have Gj := Sr2lnkrexG.c (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := env)
      (n := j) (hWn j (hM j le_rfl (by omega)).1)
    have Ge := Sr2lnkrexG.eq (p := c (sr2lakptPKF (tys j)))
      (q := sr2lakptPKC tys a k (j + 1))
      (vp := sr2lakptPKF (tys t)) (vq := sr2lakptPKF (tys t))
      (tp := 10) (tq := 40 * k + 50) Gt Gj
      (fun he => by
        subst he
        exact Sr2lnkrexG.c (hWn _ (hM t le_rfl (by omega)).2))
      (fun he => sr2lakptPK_C tys ha hta hWn k (j + 1) (by omega) (by omega)
        fun i h1 h2 => hM i (by omega) (by omega))
    rw [ite_self] at Ge
    refine Ge.mono ?_
    omega


/-- The word bound of the `RKr` procedure (above the space). -/
def sr2lakptPKW (lay : Sr2lakLay) : ℕ :=
  sr2lagRKr lay + lay.RHO + lay.dZ + lay.nB + 2 * sr2lakptPKK lay.nTy lay.tys + 64

/-- Time of one block factor. -/
def sr2lakptPKBT (lay : Sr2lakLay) : ℕ := 200 + 40 * lay.nTy

/-- Time of the `RKr` expression. -/
def sr2lakptPKT (lay : Sr2lakLay) : ℕ := 500 + 60 * lay.RHO + lay.nB * (sr2lakptPKBT lay + 50)

theorem sr2lakptPK_RKr_eq (lay : Sr2lakLay) :
    sr2lagRKr lay = 17 ^ (lay.RHO - lay.dZ) * ∏ β ∈ range lay.nB, sr2lakptPKF (lay.ty β) := rfl

theorem sr2lakptPK_blk {CTX LAY β : ℕ} {lay : Sr2lakLay} (hβ : β < lay.nB)
    (hlay : Seg ν LAY (sr2lakqLay lay)) (hLP : LAY + (28 + 18 * lay.nB) ≤ PB) (hPS : PB ≤ S)
    (hty : ∀ β < lay.nB, lay.blkTy β < lay.nTy)
    (hW : ((S + sr2lakptPKW lay : ℕ) : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν (sr2lakptPKB lay.tys lay.nTy) [CTX, PB, LAY, β]
      (sr2lakptPKF (lay.ty β)) (sr2lakptPKBT lay) := by
  have hWn : ∀ x : ℕ, x ≤ S + sr2lakptPKW lay → (x : ℤ) ≤ W := fun x hx =>
    le_trans (by exact_mod_cast hx) hW
  have hTy := hty β hβ
  have hK2 : lay.nTy ≤ sr2lakptPKW lay := by unfold sr2lakptPKW sr2lakptPKK; omega
  have G7 := Sr2lnkrexG.add (Sr2lnkrexG.vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
    (env := [CTX, PB, LAY, β]) (k := 2) (y := LAY) (by simp) (by simp)
    (hWn _ (by omega))) (Sr2lnkrexG.add (Sr2lnkrexG.c (hWn 28 (by unfold sr2lakptPKW; omega)))
      (Sr2lnkrexG.mul (Sr2lnkrexG.c (hWn 18 (by unfold sr2lakptPKW; omega)))
        (Sr2lnkrexG.vat (k := 3) (y := β) (by simp) (by simp) (hWn _ (by omega)))
        (hWn _ (by omega))) (hWn _ (by omega))) (hWn _ (by omega))
  have rT : ν (LAY + (28 + 18 * β)) = (lay.blkTy β : ℤ) := by
    have := sr2lakqk_seg_blk hlay hβ (e := 0) (by norm_num)
    simp only [Nat.add_zero] at this; rw [this]; rfl
  have G8 := Sr2lnkrexG.ldv G7 (by omega) (Or.inl (by omega)) rT (hWn _ (by omega))
  have hK : sr2lakptPKK lay.nTy lay.tys ≤ sr2lakptPKW lay := by unfold sr2lakptPKW; omega
  have Gc := sr2lakptPK_C (W := W) (S := S) (PB := PB) (D := D) (ν := ν) lay.tys
    (a := 4) (env := [CTX, PB, LAY, β] ++ [lay.blkTy β]) (t := lay.blkTy β)
    (M := S + sr2lakptPKW lay) (by simp) (by simp) hWn lay.nTy 0 (by omega) (by omega)
    (fun i _ hi => ⟨by omega, by
      have := sr2lakptPK_K_ge lay.tys (show i < lay.nTy by omega); omega⟩)
  have G := Sr2lnkrexG.lett G8 Gc
  refine G.mono ?_
  unfold sr2lakptPKBT
  omega


theorem sr2lakptPK_prod_le (lay : Sr2lakLay) {j : ℕ} (hj : j ≤ lay.nB) :
    ∏ i ∈ range j, sr2lakptPKF (lay.ty i) ≤ ∏ i ∈ range lay.nB, sr2lakptPKF (lay.ty i) := by
  refine Nat.le_of_dvd (prod_pos fun i _ => sr2lakptPK_F_pos _) ?_
  exact prod_dvd_prod_of_subset _ _ _ (range_subset_range.2 hj)

set_option maxHeartbeats 2000000 in
/-- **The value of the `RKr` expression.** -/
theorem sr2lakptPK_val {CTX LAY : ℕ} {lay : Sr2lakLay}
    (hC2 : ν (CTX + 2) = (LAY : ℤ)) (hCP : CTX + 3 ≤ PB)
    (hlay : Seg ν LAY (sr2lakqLay lay)) (hLP : LAY + (28 + 18 * lay.nB) ≤ PB) (hPS : PB ≤ S)
    (hty : ∀ β < lay.nB, lay.blkTy β < lay.nTy)
    (hW : ((S + sr2lakptPKW lay : ℕ) : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν (sr2lakptPKRkE lay.tys lay.nTy) [CTX, PB] (sr2lagRKr lay)
      (sr2lakptPKT lay) := by
  have hWn : ∀ x : ℕ, x ≤ S + sr2lakptPKW lay → (x : ℤ) ≤ W := fun x hx =>
    le_trans (by exact_mod_cast hx) hW
  have GLy := Sr2lnkrexG.ldv (Sr2lnkrexG.add (Sr2lnkrexG.vat (W := W) (S := S) (PB := PB) (D := D)
      (ν := ν) (env := [CTX, PB]) (k := 0) (y := CTX) (by simp) (by simp)
      (hWn _ (by omega))) (Sr2lnkrexG.c (hWn 2 (by unfold sr2lakptPKW; omega))) (hWn _ (by omega)))
      (by omega) (Or.inl (by omega)) hC2 (hWn _ (by omega))
  have hh : ∀ e, e < 28 → ν (LAY + e) = (((sr2lakqHdr lay).getD e 0 : ℕ) : ℤ) :=
    fun e he => sr2lakqk_seg_hdr hlay he
  have GRho := Sr2lnkrexG.ldv (Sr2lnkrexG.add (Sr2lnkrexG.vat (W := W) (S := S) (PB := PB)
      (D := D) (ν := ν) (env := [CTX, PB] ++ [LAY]) (k := 2) (y := LAY) (by simp) (by simp)
      (hWn _ (by omega))) (Sr2lnkrexG.c (hWn 10 (by unfold sr2lakptPKW; omega)))
      (hWn _ (by omega))) (by omega) (Or.inl (by omega)) (y := lay.RHO) (by
        rw [hh 10 (by norm_num)]; rfl) (hWn _ (by unfold sr2lakptPKW; omega))
  have GdZ := Sr2lnkrexG.ldv (Sr2lnkrexG.add (Sr2lnkrexG.vat (W := W) (S := S) (PB := PB)
      (D := D) (ν := ν) (env := [CTX, PB] ++ [LAY]) (k := 2) (y := LAY) (by simp) (by simp)
      (hWn _ (by omega))) (Sr2lnkrexG.c (hWn 2 (by unfold sr2lakptPKW; omega)))
      (hWn _ (by omega))) (by omega) (Or.inl (by omega)) (y := lay.dZ) (by
        rw [hh 2 (by norm_num)]; rfl) (hWn _ (by unfold sr2lakptPKW; omega))
  have GnB := Sr2lnkrexG.ldv (Sr2lnkrexG.add (Sr2lnkrexG.vat (W := W) (S := S) (PB := PB) (D := D)
      (ν := ν) (env := [CTX, PB] ++ [LAY]) (k := 2) (y := LAY) (by simp) (by simp)
      (hWn _ (by omega))) (Sr2lnkrexG.c (hWn 0 (by omega))) (hWn _ (by omega))) (by omega)
      (Or.inl (by omega)) (y := lay.nB) (by rw [hh 0 (by norm_num)]; rfl) (hWn _ (by omega))
  have GSub := Sr2lnkrexG.sub GRho GdZ 
  have hRKpos : 1 ≤ ∏ β ∈ range lay.nB, sr2lakptPKF (lay.ty β) :=
    Nat.one_le_iff_ne_zero.2 (prod_pos fun i _ => sr2lakptPK_F_pos _).ne'
  have hRK := sr2lakptPK_RKr_eq lay
  have h17 : 17 ^ (lay.RHO - lay.dZ) ≤ sr2lagRKr lay := by
    rw [hRK]; exact Nat.le_mul_of_pos_right _ hRKpos
  have hPr : ∏ β ∈ range lay.nB, sr2lakptPKF (lay.ty β) ≤ sr2lagRKr lay := by
    rw [hRK]; exact Nat.le_mul_of_pos_left _ (by positivity)
  have G17 := Sr2lnkrexG.prod (b := c 17) (fun _ => 17) GSub
    (by have := hWn (lay.RHO - lay.dZ + 1) (by unfold sr2lakptPKW; omega); push_cast at this ⊢; omega)
    (fun j _ => Sr2lnkrexG.c (hWn 17 (by unfold sr2lakptPKW; omega)))
    (fun j hj => by
      rw [prod_const, card_range]
      refine hWn _ (le_trans (Nat.pow_le_pow_right (by norm_num) hj) (by
        have : sr2lagRKr lay ≤ sr2lakptPKW lay := by unfold sr2lakptPKW; omega
        omega)))
  have GP := Sr2lnkrexG.prod (b := sr2lakptPKB lay.tys lay.nTy) (fun β => sr2lakptPKF (lay.ty β))
    GnB (by have := hWn (lay.nB + 1) (by unfold sr2lakptPKW; omega); push_cast at this ⊢; omega)
    (fun β hβ => sr2lakptPK_blk (CTX := CTX) hβ hlay hLP hPS hty hW)
    (fun j hj => hWn _ (by
      have := sr2lakptPK_prod_le lay hj
      have : sr2lagRKr lay ≤ sr2lakptPKW lay := by unfold sr2lakptPKW; omega
      omega))
  rw [prod_const, card_range] at G17
  have Gm := Sr2lnkrexG.mul G17 GP (by
    rw [← hRK]; exact hWn _ (by unfold sr2lakptPKW; omega))
  rw [← hRK] at Gm
  refine (Sr2lnkrexG.lett GLy Gm).mono ?_
  unfold sr2lakptPKT
  have h2 : (lay.RHO - lay.dZ) * (10 + 50) ≤ lay.RHO * 60 := Nat.mul_le_mul_right 60 (Nat.sub_le _ _)
  omega

end Val

/-! ## 3. The procedure -/

/-- Time of the `RKr` procedure. -/
def sr2lakptPKTM (lay : Sr2lakLay) : ℕ := sr2lakptPKT lay + 30

/-- **The `RKr` procedure**: args `[CTX, PB]`, returns `RKr`, keeps everything below `PB`. -/
theorem sr2lakptPK_rk_meets {lim : Limits} {P : Program} {dp p iDiv iPow iLog : ℕ} {lay : Sr2lakLay}
    (hp : P[p]? = some (sr2lnkrexBody 2 1 iDiv iPow iLog (sr2lakptPKRkE lay.tys lay.nTy)))
    (hdiv : P[iDiv]? = some srDivNatBody) (hpow : P[iPow]? = some paPow2Body)
    (hlog : P[iLog]? = some srLog2Body) {μ : ℕ → ℤ} {CTX PB LAY : ℕ}
    (hC2 : μ (CTX + 2) = (LAY : ℤ)) (hCP : CTX + 3 ≤ PB)
    (hlay : Seg μ LAY (sr2lakqLay lay)) (hLP : LAY + (28 + 18 * lay.nB) ≤ PB) (hPS : PB ≤ lim.space)
    (hty : ∀ β < lay.nB, lay.blkTy β < lay.nTy)
    (hsp : PB + 60 ≤ lim.space) (hW : ((lim.space + sr2lakptPKW lay : ℕ) : ℤ) ≤ lim.word)
    (hd : dp < lim.depth) :
    Meets lim P p dp [(CTX : ℤ), (PB : ℤ)] μ (sr2lakptPKTM lay)
      fun res μ' => res = (sr2lagRKr lay : ℤ) ∧ ∀ a < PB, μ' a = μ a := by
  have hsw : (lim.space : ℤ) ≤ lim.word :=
    le_trans (by exact_mod_cast (show lim.space ≤ lim.space + sr2lakptPKW lay by omega)) hW
  have hout : ∀ a, a < PB → sr2lnkrtEdIn PB [(CTX : ℤ), (PB : ℤ)] μ a = μ a := fun a ha =>
    sr2lnkrtEd_in_out (Or.inl ha)
  have hlayν : Seg (sr2lnkrtEdIn PB [(CTX : ℤ), (PB : ℤ)] μ) LAY (sr2lakqLay lay) := fun i hi => by
    rw [hout _ (by have := sr2lakqk_lay_len lay; omega)]; exact hlay i hi
  have G := sr2lakptPK_val (W := lim.word) (S := lim.space) (PB := PB) (D := 60)
    (ν := sr2lnkrtEdIn PB [(CTX : ℤ), (PB : ℤ)] μ) (CTX := CTX) (LAY := LAY) (lay := lay)
    (by rw [hout _ (by omega)]; exact hC2) hCP hlayν hLP hPS hty hW
  have hm := sr2lnkrex_meets (lim := lim) (dp := dp) (p := p) (na := 2) (pb := 1) (PB := PB)
    (D := 60) hp hdiv hpow hlog (args := [(CTX : ℤ), (PB : ℤ)]) (μ := μ) rfl (by norm_num)
    rfl (by have := sr2lakptPK_dep lay.tys lay.nTy; omega) hsp hsw hd
    (by intro a ha; simp at ha; rcases ha with rfl | rfl <;> positivity)
    (by simpa using G.2.1)
  have e : ([(CTX : ℤ), (PB : ℤ)].map Int.toNat) = [CTX, PB] := by simp
  rw [e] at hm
  refine hm.mono ?_ fun res μ' ⟨h1, h2⟩ => ⟨?_, fun a ha => h2 a (by omega)⟩
  · have := G.2.2; unfold sr2lakptPKTM; omega
  · rw [h1, G.1]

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
# W16(a) affine kind RAM, point data: the header stage `cH` (`ModSr2LayAffineKindRamFrPtsHdT`)

Prefix `sr2lakptH`. The code `sr2lakptHCode T b` (indices relative to `b`): `0` top, `1` nOut,
`2` nRP, `3` nMP, `4` the `DKW` product, `5` the `RKr` product (`sr2lakptPKRkE`), `6` div, `7` pow2,
`8` log2. Costs `sr2lakptHTH/DH/WH`. **`sr2lakptH_hdr : Sr2lakptHdrH …`**.
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

/-- The per-type factor of `DKW`. -/
def sr2lakptHKW (τ : Sr2lakTy) : ℕ := if τ.dense then 2 ^ τ.oS * 2 ^ τ.ap * 17 ^ τ.nJ else 1

theorem sr2lakptHKW_pos (τ : Sr2lakTy) : 1 ≤ sr2lakptHKW τ := by
  unfold sr2lakptHKW; split_ifs
  · exact Nat.one_le_iff_ne_zero.2 (by positivity)
  · exact le_rfl

theorem sr2lakptH_dkw_eq (lay : Sr2lakLay) :
    ∏ β ∈ range lay.nB, sr2lakptHKW (lay.ty β) = sr2lagDKW lay := by
  unfold sr2lagDKW sr2lagKW sr2lakptHKW
  rfl

/-- The top body (args `[numR, nP, numJ, CTX]`). -/
def sr2lakptHTop (iEo iEr iEm iDK iRK : ℕ) : Stmt :=
  .set 4 (M (v 3 +' k 20)) ;;
  .set 5 (M (v 3 +' k 16)) ;;
  .call iDK [v 3, v 4] 6 ;;
  .call iRK [v 3, v 4] 7 ;;
  .call iEo [v 0, v 1, v 2, v 3, v 4] 8 ;;
  .call iEr [v 0, v 7, v 2, v 3, v 4] 9 ;;
  .call iEm [v 6, v 1, v 2, v 3, v 4] 10 ;;
  .store (v 5) (v 8) ;;
  .store (v 5 +' k 1) (v 9) ;;
  .store (v 5 +' k 2) (v 10) ;;
  .set 0 (k 0)

/-- **The header code** at `b`. -/
def sr2lakptHCode (T : Sr2lakLay) (b : ℕ) : List Stmt :=
  [sr2lakptHTop (b + 1) (b + 2) (b + 3) (b + 4) (b + 5),
    sr2lnkrexBody 5 4 (b + 6) (b + 7) (b + 8) sr2lakptHEo,
    sr2lnkrexBody 5 4 (b + 6) (b + 7) (b + 8) sr2lakptHEr,
    sr2lnkrexBody 5 4 (b + 6) (b + 7) (b + 8) sr2lakptHEm,
    sr2lnkrexBody 2 1 (b + 6) (b + 7) (b + 8) (sr2lakptHPE sr2lakptHKW T.tys T.nTy),
    sr2lnkrexBody 2 1 (b + 6) (b + 7) (b + 8) (sr2lakptPKRkE T.tys T.nTy),
    srDivNatBody, paPow2Body, srLog2Body]


/-- Time of the header. -/
def sr2lakptHTH (numR nP numJ : ℕ) (lay : Sr2lakLay) : ℕ :=
  1000 + sr2lakptHPTM lay + sr2lakptPKTM lay + sr2lakptHTo nP lay + sr2lakptHTr numR lay +
    sr2lakptHTm numJ nP lay

/-- Scratch of the header. -/
def sr2lakptHDH (_numR _nP _numJ : ℕ) (_lay : Sr2lakLay) : ℕ := 60

/-- Word bound of the header (beyond the space). -/
def sr2lakptHWH (numR nP numJ : ℕ) (lay : Sr2lakLay) : ℕ :=
  sr2lakptHWo nP lay + sr2lakptHWr numR (sr2lagRKr lay) lay +
    sr2lakptHWm numJ nP (sr2lagDKW lay) lay + sr2lakptPKW lay + sr2lakptHPW sr2lakptHKW lay + 100

theorem sr2lakpt_cnt_le (g : ℕ → ℕ) (c : ℕ) : sr2lakptRkCnt g c ≤ c := by
  unfold sr2lakptRkCnt
  exact (card_filter_le _ _).trans (by simp)

set_option maxHeartbeats 16000000 in
/-- **The header stage meets `Sr2lakptHdrH`.** -/
theorem sr2lakptH_hdr : Sr2lakptHdrH sr2lakptHCode sr2lakptHTH sr2lakptHDH sr2lakptHWH := by
  intro T lay hT P b hP lim dp μ φ numJ nP π numR CTX x hstd hd hTabs hnR hty hsp hword hsw
  have e0 := hP 0 (by simp [sr2lakptHCode])
  have e1 := hP 1 (by simp [sr2lakptHCode])
  have e2 := hP 2 (by simp [sr2lakptHCode])
  have e3 := hP 3 (by simp [sr2lakptHCode])
  have e4 := hP 4 (by simp [sr2lakptHCode])
  have e5 := hP 5 (by simp [sr2lakptHCode])
  have e6 := hP 6 (by simp [sr2lakptHCode])
  have e7 := hP 7 (by simp [sr2lakptHCode])
  have e8 := hP 8 (by simp [sr2lakptHCode])
  simp only [sr2lakptHCode, Nat.add_zero, List.getElem_cons_succ, List.getElem_cons_zero] at e0 e1 e2 e3 e4 e5 e6 e7 e8
  obtain ⟨hT1, hT2⟩ := hT
  rw [hT1, hT2] at e4 e5
  refine Meets.of_body e0 ?_
  unfold sr2lakptHTop sr2lakptHTH
  have hsw0 := hstd.space_le
  have hnP : x.nP = nP := hTabs.hnP
  have hnJ : x.numJ = numJ := hTabs.hnumJ
  have hSCd : x.SC + 60 ≤ lim.space := by have := hsp; unfold sr2lakptHDH at this; omega
  have hLl : x.LAY + (28 + 18 * lay.nB) ≤ x.O := by
    have := hTabs.hlayB; rwa [sr2lakqk_lay_len] at this
  have hOC : x.O + 3 ≤ CTX := by
    have := hTabs.ctx; unfold sr2lakptEnd2 sr2lakptEnd at this; omega
  have hMINF := hTabs.iMINF
  have hCS : CTX + 40 < x.SC := by have h1 := hMINF.1; have := hMINF.2; unfold sr2lakptCxN at h1; have : 1 ≤ 2 ^ (17 * lay.mF) := Nat.one_le_two_pow; omega
  have rSC : μ ((CTX : ℤ) + 20).toNat = (x.SC : ℤ) := by
    rw [show ((CTX : ℤ) + 20).toNat = CTX + 20 by omega]; exact hTabs.c20
  have rO : μ ((CTX : ℤ) + 16).toNat = (x.O : ℤ) := by
    rw [show ((CTX : ℤ) + 16).toNat = CTX + 16 by omega]; exact hTabs.c16
  light_set (x.SC : ℤ) using rSC
  light_set (x.O : ℤ) using rO
  have hLP : x.LAY + (28 + 18 * lay.nB) ≤ x.SC := by omega
  have hW := hword
  unfold sr2lakptHWH at hW
  have hWn : ∀ n : ℕ, n ≤ sr2lakptHWH numR nP numJ lay → ((lim.space + n : ℕ) : ℤ) ≤ lim.word :=
    fun n hn => le_trans (by exact_mod_cast (by unfold sr2lakptHWH at hn ⊢; omega)) hword
  have hDK := sr2lakptH_pe_meets sr2lakptHKW sr2lakptHKW_pos (lim := lim) (P := P) (dp := dp + 1)
    (p := b + 4) (lay := lay) e4 e6 e7 e8 (μ := μ) (CTX := CTX) (PB := x.SC) (LAY := x.LAY)
    hTabs.c2 (by omega) hTabs.hlay hLP (by omega) hty (by omega)
    (hWn _ (by unfold sr2lakptHWH; omega)) (by omega)
  light_call hDK with rDK μ1 ⟨hrDK, hk1⟩
  subst hrDK
  rw [sr2lakptH_dkw_eq] at *
  have k1 : ∀ a < x.SC, μ1 a = μ a := hk1
  have hC2' : μ1 (CTX + 2) = (x.LAY : ℤ) := by rw [k1 _ (by omega)]; exact hTabs.c2
  have hlay1 : Seg μ1 x.LAY (sr2lakqLay lay) := fun i hi => by
    rw [k1 _ (by have := sr2lakqk_lay_len lay; omega)]; exact hTabs.hlay i hi
  have hRK := sr2lakptPK_rk_meets (lim := lim) (P := P) (dp := dp + 1) (p := b + 5) (lay := lay)
    e5 e6 e7 e8 (μ := μ1) (CTX := CTX) (PB := x.SC) (LAY := x.LAY) hC2' (by omega) hlay1 hLP
    (by omega) hty (by omega) (hWn _ (by unfold sr2lakptHWH; omega)) (by omega)
  light_call hRK with rRK μ2 ⟨hrRK, hk2⟩
  subst hrRK
  have k2 : ∀ a < x.SC, μ2 a = μ a := fun a ha => (hk2 a ha).trans (k1 a ha)
  have hC2'' : μ2 (CTX + 2) = (x.LAY : ℤ) := by rw [k2 _ (by omega)]; exact hTabs.c2
  have hlay2 : Seg μ2 x.LAY (sr2lakqLay lay) := fun i hi => by
    rw [k2 _ (by have := sr2lakqk_lay_len lay; omega)]; exact hTabs.hlay i hi
  obtain ⟨hRa1, hRa2⟩ := hTabs.iRKA
  unfold sr2lakptCxN at hRa1
  have hNCF : 1 ≤ 2 ^ (17 * lay.mF) := Nat.one_le_two_pow
  have hRKAv := hTabs.rka (2 ^ (17 * lay.mF)) le_rfl
  have hcntle := sr2lakpt_cnt_le (sr2lakptRkG φ) (2 ^ (17 * lay.mF))
  have hcard : sr2lakptRkCnt (sr2lakptRkG φ) (2 ^ (17 * lay.mF)) = (sr2lagRepsX φ).card := by
    rw [pow_mul]; exact sr2lakpt_rk_card φ
  have hEo := sr2lakptH_eo_meets (lim := lim) (P := P) (dp := dp + 1) (p := b + 1) (lay := lay)
    e1 e6 e7 e8 (numR := numR) (nP := nP) (numJ := numJ) (CTX := CTX) (LAY := x.LAY)
    (RKA := x.RKA) (cnt := sr2lakptRkCnt (sr2lakptRkG φ) (2 ^ (17 * lay.mF))) (PB := x.SC)
    (μ := μ2) hC2'' (by rw [k2 _ (by omega)]; exact hTabs.c10) (by omega) hlay2 hLP (by omega)
    (by omega) (by rw [k2 _ (by omega)]; exact hRKAv) (by omega) hcntle
    (hWn _ (by unfold sr2lakptHWH; omega)) (by omega)
  light_call hEo with rEo μ3 ⟨hrEo, hk3⟩
  subst hrEo
  have k3 : ∀ a < x.SC, μ3 a = μ a := fun a ha => (hk3 a ha).trans (k2 a ha)
  have hC2''' : μ3 (CTX + 2) = (x.LAY : ℤ) := by rw [k3 _ (by omega)]; exact hTabs.c2
  have hlay3 : Seg μ3 x.LAY (sr2lakqLay lay) := fun i hi => by
    rw [k3 _ (by have := sr2lakqk_lay_len lay; omega)]; exact hTabs.hlay i hi
  have hRKpos : 1 ≤ sr2lagRKr lay := by
    rw [sr2lakptPK_RKr_eq]
    exact Nat.mul_pos (by positivity) (prod_pos fun i _ => sr2lakptPK_F_pos _)
  have hEr := sr2lakptH_er_meets (lim := lim) (P := P) (dp := dp + 1) (p := b + 2) (lay := lay)
    e2 e6 e7 e8 (numR := numR) (numJ := numJ) (CTX := CTX) (LAY := x.LAY) (rk := sr2lagRKr lay)
    (PB := x.SC) (μ := μ3) hC2''' (by omega) hlay3 hLP (by omega) (by omega) hRKpos
    (hWn _ (by unfold sr2lakptHWH; omega)) (by omega)
  light_call hEr with rEr μ4 ⟨hrEr, hk4⟩
  subst hrEr
  have k4 : ∀ a < x.SC, μ4 a = μ a := fun a ha => (hk4 a ha).trans (k3 a ha)
  have hC2d : μ4 (CTX + 2) = (x.LAY : ℤ) := by rw [k4 _ (by omega)]; exact hTabs.c2
  have hlay4 : Seg μ4 x.LAY (sr2lakqLay lay) := fun i hi => by
    rw [k4 _ (by have := sr2lakqk_lay_len lay; omega)]; exact hTabs.hlay i hi
  have hDKpos : 1 ≤ sr2lagDKW lay := by
    rw [← sr2lakptH_dkw_eq]
    exact Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => by
      have := sr2lakptHKW_pos (lay.ty i); omega)
  have hEm := sr2lakptH_em_meets (lim := lim) (P := P) (dp := dp + 1) (p := b + 3) (lay := lay)
    e3 e6 e7 e8 (nP := nP) (numJ := numJ) (CTX := CTX) (LAY := x.LAY) (dk := sr2lagDKW lay)
    (PB := x.SC) (μ := μ4) hC2d (by omega) hlay4 hLP (by omega) (by omega) hDKpos
    (hWn _ (by unfold sr2lakptHWH; omega)) (by omega)
  light_call hEm with rEm μ5 ⟨hrEm, hk5⟩
  subst hrEm
  have k5 : ∀ a < x.SC, μ5 a = μ a := fun a ha => (hk5 a ha).trans (k4 a ha)
  light_store x.O (((max 1 (2 ^ lay.US * (nP / lay.srcW + 1) *
    sr2lakptRkCnt (sr2lakptRkG φ) (2 ^ (17 * lay.mF))) : ℕ) : ℤ))
  light_store (x.O + 1) (((max 1 (2 ^ lay.UT * (numR / lay.tgtW + 1) * sr2lagRKr lay) : ℕ) : ℤ))
  light_store (x.O + 2) (((max 1 ((numJ / nP + 1) * (2 ^ lay.RL * 17 ^ sr2lagNU (lay := lay) *
    sr2lagDKW lay)) : ℕ) : ℤ))
  light_set 0
  refine ⟨⟨?_, ?_, ?_⟩, fun a ha hao => ?_⟩
  · simp only [Function.update_apply, if_true, show x.O ≠ x.O + 1 by omega,
      show x.O ≠ x.O + 2 by omega, if_false]
    show _ = ((max 1 (sr2lagNInvS lay nP * (sr2lagRepsX φ).card) : ℕ) : ℤ)
    rw [← hcard]; rfl
  · simp only [Function.update_apply, show x.O + 1 ≠ x.O + 2 by omega, if_false, if_true,
      show x.O + 1 ≠ x.O by omega]
    show _ = ((max 1 (sr2lagNInvT lay numR * sr2lagRKr lay) : ℕ) : ℤ)
    rfl
  · simp only [Function.update_apply, if_true, show x.O + 2 ≠ x.O by omega,
      show x.O + 2 ≠ x.O + 1 by omega, if_false]
    show _ = ((max 1 ((numJ / nP + 1) * (2 ^ lay.RL * 17 ^ sr2lagNU (lay := lay) *
      sr2lagDKW lay)) : ℕ) : ℤ)
    rfl
  · simp only [Function.update_apply]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    exact k5 a ha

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
# Point-data core, stage A helpers (`ModSr2LayAffineKindRamFrPtsCoreA`)

Prefix `sr2lakptC`. The power `17^e` (`sr2lakptP17_meets`); the partner's KEY lemma as the
contract `Sr2lakptKeyH` (`sr2lakpt_keyH`).
-/

namespace APSPResearch.Modular.SharedRows

open Light

theorem sr2lakptP17_meets {lim : Limits} {P : Program} {d p : ℕ}
    (hp : P[p]? = some sr2lakptP17Body) (μ : ℕ → ℤ) {e : ℕ}
    (hword : ((17 ^ e + e + 18 : ℕ) : ℤ) ≤ lim.word) :
    Meets lim P p d [(e : ℤ)] μ (30 * e + 30)
      fun r μ' => r = ((17 ^ e : ℕ) : ℤ) ∧ μ' = μ := by
  refine .of_body hp ?_
  unfold sr2lakptP17Body
  have he : e < 17 ^ e := Nat.lt_pow_self (by norm_num)
  light_set 1
  light_set 0
  refine Ends.next (30 * e + 20)
    (Ends.whileBlock (fun i σ => σ = ⟨frame [(e : ℤ), ((17 ^ i : ℕ) : ℤ), i], μ⟩)
      e (by simp) ?round ?done (by simp only [Cond.cost, Expr.cost, Stmt.blockCost]; omega)) ?tm
  case round =>
    rintro i _ hi rfl
    have h2 : 17 ^ (i + 1) = 17 ^ i * 17 := by ring
    have h1 : 17 ^ i * 17 ≤ 17 ^ e := by
      rw [← h2]; exact Nat.pow_le_pow_right (by norm_num) hi
    rw [h2]
    generalize 17 ^ i = a at h1 ⊢
    have : (i : ℤ) < e := by exact_mod_cast hi
    exact ⟨by light_side, by light_side, by light_side, by simp [update_frame_setLocal]⟩
  case done =>
    rintro _ rfl
    generalize 17 ^ e = Pw at *
    refine ⟨by light_side, by light_side, ?_⟩
    light_set (Pw : ℤ)
    exact ⟨rfl, rfl⟩
  case tm => simp only [Expr.cost]; omega

/-- The partner's KEY fill meets the core's KEY contract. -/
theorem sr2lakpt_keyH :
    Sr2lakptKeyH sr2lakptKyCode sr2lakptKyTK (fun _ => 60) sr2lakptKyW := by
  intro T lay hT P b hcode lim dp μ KEY PB CTX LAY _ hd hC2 hlay hLC hCK hKP hsp hW _ hty
  exact sr2lakptKey_meets hT.1 hT.2 hcode (by omega) hC2 hlay hLC hCK hKP hsp hW hty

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
# Point-data core, stage A: the record (`ModSr2LayAffineKindRamFrPtsCoreSt`)

Prefix `sr2lakptC`. The address relations `Sr2lakptCAd` (abstract addresses, instantiated by
`sr2lakpt_cAd` at the `sr2lakptC*` definitions), the record facts `Sr2lakptCRecAt`, the store
chain `sr2lakptCSt` (a generic lemma for straight-line stores `CTX[o] := v i`), and
**`sr2lakptCA_meets`**: stage A writes the record.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-! ## 1. Abstract addresses -/

/-- The address relations of the memory plan (abstract names; `sr2lakpt_cAd`). -/
structure Sr2lakptCAd (CTX : ℕ) (x : Sr2lakptCx) (lay : Sr2lakLay)
    (FXS OXS KEY CNT NCF NCO : ℕ) : Prop where
  sbo : x.SBO = CTX + 64
  sbf : x.SBF = x.SBO + lay.mO
  mt : x.MT = x.SBF + lay.mF
  sh : x.SH = x.MT + x.R
  fxs : FXS = x.SH + 2228224
  minf : x.MINF = FXS + x.R + lay.mF * lay.dX
  argf : x.ARGF = x.MINF + NCF
  rka : x.RKA = x.MINF + NCF + NCF * lay.dX + 2228513 + 2 * lay.dX + 2 * lay.mF
  oxs : OXS = x.RKA + NCF + 1
  mino : x.MINO = OXS + lay.mO * lay.dZ
  argo : x.ARGO = x.MINO + NCO
  key : KEY = x.MINO + NCO + NCO * lay.dZ + 2228513 + 2 * lay.dZ + 2 * lay.mO
  cnt : CNT = KEY + NCO
  rkb : x.RKB = CNT + NCO
  nfo : x.NFO = x.RKB + NCO
  sc : x.SC = x.NFO + lay.mO * lay.dX + 64
  r : x.R = sr2lagRad lay + 289
  ncf : NCF = 2 ^ (17 * lay.mF)
  nco : NCO = 2 ^ (17 * lay.mO)

theorem sr2lakpt_cAd (lay : Sr2lakLay) (O numR nP numJ POOL FR LAY : ℕ) :
    Sr2lakptCAd (sr2lakptCCTX lay O numR nP numJ) (sr2lakptCX lay O numR nP numJ POOL FR LAY) lay
      (sr2lakptCFXS lay O numR nP numJ) (sr2lakptCOXS lay O numR nP numJ)
      (sr2lakptCKEY lay O numR nP numJ) (sr2lakptCCNT lay O numR nP numJ)
      (sr2lakptCNF lay) (sr2lakptCNO lay) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **The record** at `CTX` (cells `2..20` and the extras `40..52`). -/
structure Sr2lakptCRecAt (μ : ℕ → ℤ) (CTX : ℕ) (x : Sr2lakptCx) (lay : Sr2lakLay)
    (FXS OXS KEY CNT NCF NCO PX PZ : ℕ) : Prop where
  c2 : μ (CTX + 2) = (x.LAY : ℤ)
  c3 : μ (CTX + 3) = (x.FR : ℤ)
  c4 : μ (CTX + 4) = (x.SBO : ℤ)
  c5 : μ (CTX + 5) = (x.SBF : ℤ)
  c6 : μ (CTX + 6) = (x.SH : ℤ)
  c7 : μ (CTX + 7) = (x.MT : ℤ)
  c8 : μ (CTX + 8) = (x.MINF : ℤ)
  c9 : μ (CTX + 9) = (x.ARGF : ℤ)
  c10 : μ (CTX + 10) = (x.RKA : ℤ)
  c11 : μ (CTX + 11) = (x.MINO : ℤ)
  c12 : μ (CTX + 12) = (x.ARGO : ℤ)
  c13 : μ (CTX + 13) = (x.RKB : ℤ)
  c14 : μ (CTX + 14) = (x.NFO : ℤ)
  c15 : μ (CTX + 15) = (x.POOL : ℤ)
  c16 : μ (CTX + 16) = (x.O : ℤ)
  c17 : μ (CTX + 17) = (x.numR : ℤ)
  c18 : μ (CTX + 18) = (x.nP : ℤ)
  c19 : μ (CTX + 19) = (x.numJ : ℤ)
  c20 : μ (CTX + 20) = (x.SC : ℤ)
  e40 : μ (CTX + 40) = (lay.mF : ℤ)
  e41 : μ (CTX + 41) = (lay.mO : ℤ)
  e42 : μ (CTX + 42) = (lay.dX : ℤ)
  e43 : μ (CTX + 43) = (lay.dZ : ℤ)
  e44 : μ (CTX + 44) = (NCF : ℤ)
  e45 : μ (CTX + 45) = (NCO : ℤ)
  e46 : μ (CTX + 46) = (PX : ℤ)
  e47 : μ (CTX + 47) = (PZ : ℤ)
  e48 : μ (CTX + 48) = (FXS : ℤ)
  e49 : μ (CTX + 49) = (OXS : ℤ)
  e50 : μ (CTX + 50) = (KEY : ℤ)
  e51 : μ (CTX + 51) = (CNT : ℤ)
  e52 : μ (CTX + 52) = (x.R : ℤ)

/-- The record survives a run that keeps `[CTX + 2, CTX + 53)`. -/
theorem Sr2lakptCRecAt.keep {μ μ' : ℕ → ℤ} {CTX : ℕ} {x : Sr2lakptCx} {lay : Sr2lakLay}
    {FXS OXS KEY CNT NCF NCO PX PZ : ℕ}
    (h : Sr2lakptCRecAt μ CTX x lay FXS OXS KEY CNT NCF NCO PX PZ)
    (hk : ∀ a, CTX + 2 ≤ a → a < CTX + 53 → μ' a = μ a) :
    Sr2lakptCRecAt μ' CTX x lay FXS OXS KEY CNT NCF NCO PX PZ := by
  have k : ∀ i, 2 ≤ i → i < 53 → μ' (CTX + i) = μ (CTX + i) := fun i h1 h2 =>
    hk _ (by omega) (by omega)
  exact ⟨by rw [k 2 (by omega) (by omega)]; exact h.c2, by rw [k 3 (by omega) (by omega)]; exact h.c3,
    by rw [k 4 (by omega) (by omega)]; exact h.c4, by rw [k 5 (by omega) (by omega)]; exact h.c5,
    by rw [k 6 (by omega) (by omega)]; exact h.c6, by rw [k 7 (by omega) (by omega)]; exact h.c7,
    by rw [k 8 (by omega) (by omega)]; exact h.c8, by rw [k 9 (by omega) (by omega)]; exact h.c9,
    by rw [k 10 (by omega) (by omega)]; exact h.c10, by rw [k 11 (by omega) (by omega)]; exact h.c11,
    by rw [k 12 (by omega) (by omega)]; exact h.c12, by rw [k 13 (by omega) (by omega)]; exact h.c13,
    by rw [k 14 (by omega) (by omega)]; exact h.c14, by rw [k 15 (by omega) (by omega)]; exact h.c15,
    by rw [k 16 (by omega) (by omega)]; exact h.c16, by rw [k 17 (by omega) (by omega)]; exact h.c17,
    by rw [k 18 (by omega) (by omega)]; exact h.c18, by rw [k 19 (by omega) (by omega)]; exact h.c19,
    by rw [k 20 (by omega) (by omega)]; exact h.c20, by rw [k 40 (by omega) (by omega)]; exact h.e40,
    by rw [k 41 (by omega) (by omega)]; exact h.e41, by rw [k 42 (by omega) (by omega)]; exact h.e42,
    by rw [k 43 (by omega) (by omega)]; exact h.e43, by rw [k 44 (by omega) (by omega)]; exact h.e44,
    by rw [k 45 (by omega) (by omega)]; exact h.e45, by rw [k 46 (by omega) (by omega)]; exact h.e46,
    by rw [k 47 (by omega) (by omega)]; exact h.e47, by rw [k 48 (by omega) (by omega)]; exact h.e48,
    by rw [k 49 (by omega) (by omega)]; exact h.e49, by rw [k 50 (by omega) (by omega)]; exact h.e50,
    by rw [k 51 (by omega) (by omega)]; exact h.e51, by rw [k 52 (by omega) (by omega)]; exact h.e52⟩

/-! ## 2. Store chains -/

/-- The stores `CTX[o] := v i` (base local `7`), then `s`. -/
def sr2lakptCSt : List (ℕ × ℕ) → Stmt → Stmt
  | [], s => s
  | p :: L, s => .store (v 7 +' k p.1) (v p.2) ;; sr2lakptCSt L s

/-- The memory after the store chain. -/
def sr2lakptCStM (CTX : ℕ) (loc : ℕ → ℤ) : List (ℕ × ℕ) → (ℕ → ℤ) → ℕ → ℤ
  | [], μ => μ
  | p :: L, μ => sr2lakptCStM CTX loc L (Function.update μ (CTX + p.1) (loc p.2))

theorem sr2lakptCSt_ends {lim : Limits} {P : Program} {d : ℕ} (hstd : Std lim)
    {loc : ℕ → ℤ} {CTX : ℕ} (hC : loc 7 = (CTX : ℤ)) {s : Stmt} {Q : State → Prop} :
    ∀ (L : List (ℕ × ℕ)) (μ : ℕ → ℤ) (T : ℕ), (∀ p ∈ L, CTX + p.1 < lim.space ∧ p.1 ≤ 100) →
      5 * L.length ≤ T →
      Ends lim P d s ⟨loc, sr2lakptCStM CTX loc L μ⟩ (T - 5 * L.length) Q →
      Ends lim P d (sr2lakptCSt L s) ⟨loc, μ⟩ T Q
  | [], μ, T, _, _, h => by simpa [sr2lakptCSt, sr2lakptCStM] using h
  | p :: L, μ, T, hL, hT, h => by
    have hsw := hstd.space_le
    have hcw := hstd.const_le
    obtain ⟨hp1, hp2⟩ := hL p (List.mem_cons_self ..)
    have hval : (v 7 +' k p.1).val ⟨loc, μ⟩ = ((CTX + p.1 : ℕ) : ℤ) := by
      simp [Expr.val, Op.eval, hC]
    have hlen : (p :: L).length = L.length + 1 := rfl
    refine Ends.next 5 (Ends.store ?_ trivial ?_ ?_ ?_) (by omega)
    · refine ⟨trivial, ?_, ?_⟩
      · show ((p.1 : ℕ) : ℤ) ≤ lim.word; omega
      · rw [show Op.eval Op.add ((v 7).val ⟨loc, μ⟩) ((k p.1).val ⟨loc, μ⟩) =
          ((CTX + p.1 : ℕ) : ℤ) from hval, abs_of_nonneg (by positivity)]
        omega
    · rw [hval]; exact ⟨by positivity, by exact_mod_cast hp1⟩
    · simp [Expr.cost]
    · rw [hval, Int.toNat_natCast]
      refine sr2lakptCSt_ends hstd hC L _ (T - 5) (fun q hq => hL q (List.mem_cons_of_mem _ hq))
        (by rw [hlen] at hT; omega) ?_
      rw [hlen] at h
      rw [show T - 5 - 5 * L.length = T - 5 * (L.length + 1) by omega]
      exact h

theorem sr2lakptCStM_out (CTX : ℕ) (loc : ℕ → ℤ) :
    ∀ (L : List (ℕ × ℕ)) (μ : ℕ → ℤ) (a : ℕ), (∀ p ∈ L, a ≠ CTX + p.1) →
      sr2lakptCStM CTX loc L μ a = μ a
  | [], μ, a, _ => rfl
  | p :: L, μ, a, h => by
    rw [sr2lakptCStM, sr2lakptCStM_out CTX loc L _ a (fun q hq => h q (List.mem_cons_of_mem _ hq)),
      Function.update_of_ne (h p (List.mem_cons_self ..))]

theorem sr2lakptCStM_in (CTX : ℕ) (loc : ℕ → ℤ) :
    ∀ (L : List (ℕ × ℕ)) (μ : ℕ → ℤ), (L.map Prod.fst).Nodup → ∀ p ∈ L,
      sr2lakptCStM CTX loc L μ (CTX + p.1) = loc p.2
  | [], _, _, p, hp => absurd hp (List.not_mem_nil)
  | q :: L, μ, hN, p, hp => by
    rw [List.map_cons, List.nodup_cons] at hN
    rw [sr2lakptCStM]
    rcases List.mem_cons.1 hp with rfl | hp'
    · rw [sr2lakptCStM_out CTX loc L _ _ (fun r hr he => hN.1 (by
        have : r.1 = p.1 := by omega
        exact List.mem_map.2 ⟨r, hr, this⟩)), Function.update_self]
    · exact sr2lakptCStM_in CTX loc L _ hN.2 p hp'

/-! ## 3. Stage A -/

/-- The stores of stage A: `(offset, local)`. -/
def sr2lakptCAL : List (ℕ × ℕ) :=
  [(2, 5), (3, 4), (4, 17), (5, 18), (6, 20), (7, 19), (8, 22), (9, 23), (10, 24), (11, 26),
    (12, 27), (13, 30), (14, 31), (15, 3), (16, 6), (17, 0), (18, 1), (19, 2), (20, 32),
    (40, 8), (41, 9), (42, 10), (43, 11), (44, 13), (45, 14), (46, 15), (47, 16), (48, 21),
    (49, 25), (50, 28), (51, 29), (52, 12)]

theorem sr2lakptCA_eq (iPow iP17 : ℕ) :
    sr2lakptCA iPow iP17 =
      (.set 8 (M (v 5 +' k 8)) ;;
      .set 9 (M (v 5 +' k 9)) ;;
      .set 10 (M (v 5 +' k 1)) ;;
      .set 11 (M (v 5 +' k 2)) ;;
      .set 12 (M (v 5 +' k 17) +' k 289) ;;
      .call iPow [k 17 *' v 8] 13 ;;
      .call iPow [k 17 *' v 9] 14 ;;
      .call iP17 [v 10] 15 ;;
      .call iP17 [v 11] 16 ;;
      .set 17 (v 7 +' k 64) ;;
      .set 18 (v 17 +' v 9) ;;
      .set 19 (v 18 +' v 8) ;;
      .set 20 (v 19 +' v 12) ;;
      .set 21 (v 20 +' k 2228224) ;;
      .set 22 (v 21 +' v 12 +' v 8 *' v 10) ;;
      .set 23 (v 22 +' v 13) ;;
      .set 24 (v 22 +' v 13 +' v 13 *' v 10 +' k 2228513 +' k 2 *' v 10 +' k 2 *' v 8) ;;
      .set 25 (v 24 +' v 13 +' k 1) ;;
      .set 26 (v 25 +' v 9 *' v 11) ;;
      .set 27 (v 26 +' v 14) ;;
      .set 28 (v 26 +' v 14 +' v 14 *' v 11 +' k 2228513 +' k 2 *' v 11 +' k 2 *' v 9) ;;
      .set 29 (v 28 +' v 14) ;;
      .set 30 (v 29 +' v 14) ;;
      .set 31 (v 30 +' v 14) ;;
      .set 32 (v 31 +' v 9 *' v 10 +' k 64) ;;
      sr2lakptCSt sr2lakptCAL (.set 0 (k 0))) := rfl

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
# Point-data core, stage A proof (`ModSr2LayAffineKindRamFrPtsCoreSA`)

Prefix `sr2lakptC`. **`sr2lakptCA_meets`**: stage A computes the addresses of the memory plan
and writes the record (`Sr2lakptCRecAt`), keeping every cell outside `[CTX + 2, CTX + 53)`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The memory after the stores of stage A, read through the locals. -/
theorem sr2lakptCA_post {CTX : ℕ} {x : Sr2lakptCx} {lay : Sr2lakLay}
    {FXS OXS KEY CNT NCF NCO PX PZ : ℕ} (loc μ : ℕ → ℤ)
    (l0 : loc 0 = x.numR) (l1 : loc 1 = x.nP) (l2 : loc 2 = x.numJ) (l3 : loc 3 = x.POOL)
    (l4 : loc 4 = x.FR) (l5 : loc 5 = x.LAY) (l6 : loc 6 = x.O) (l8 : loc 8 = lay.mF)
    (l9 : loc 9 = lay.mO) (l10 : loc 10 = lay.dX) (l11 : loc 11 = lay.dZ) (l12 : loc 12 = x.R)
    (l13 : loc 13 = NCF) (l14 : loc 14 = NCO) (l15 : loc 15 = PX) (l16 : loc 16 = PZ)
    (l17 : loc 17 = x.SBO) (l18 : loc 18 = x.SBF) (l19 : loc 19 = x.MT) (l20 : loc 20 = x.SH)
    (l21 : loc 21 = FXS) (l22 : loc 22 = x.MINF) (l23 : loc 23 = x.ARGF) (l24 : loc 24 = x.RKA)
    (l25 : loc 25 = OXS) (l26 : loc 26 = x.MINO) (l27 : loc 27 = x.ARGO) (l28 : loc 28 = KEY)
    (l29 : loc 29 = CNT) (l30 : loc 30 = x.RKB) (l31 : loc 31 = x.NFO) (l32 : loc 32 = x.SC) :
    Sr2lakptCRecAt (sr2lakptCStM CTX loc sr2lakptCAL μ) CTX x lay FXS OXS KEY CNT NCF NCO PX PZ ∧
      ∀ a, (a < CTX + 2 ∨ CTX + 53 ≤ a) → sr2lakptCStM CTX loc sr2lakptCAL μ a = μ a := by
  have rd := sr2lakptCStM_in CTX loc sr2lakptCAL μ (by decide)
  have hb : ∀ p ∈ sr2lakptCAL, 2 ≤ p.1 ∧ p.1 ≤ 52 := by decide
  refine ⟨⟨(rd (2, 5) (by decide)).trans l5, (rd (3, 4) (by decide)).trans l4,
    (rd (4, 17) (by decide)).trans l17, (rd (5, 18) (by decide)).trans l18,
    (rd (6, 20) (by decide)).trans l20, (rd (7, 19) (by decide)).trans l19,
    (rd (8, 22) (by decide)).trans l22, (rd (9, 23) (by decide)).trans l23,
    (rd (10, 24) (by decide)).trans l24, (rd (11, 26) (by decide)).trans l26,
    (rd (12, 27) (by decide)).trans l27, (rd (13, 30) (by decide)).trans l30,
    (rd (14, 31) (by decide)).trans l31, (rd (15, 3) (by decide)).trans l3,
    (rd (16, 6) (by decide)).trans l6, (rd (17, 0) (by decide)).trans l0,
    (rd (18, 1) (by decide)).trans l1, (rd (19, 2) (by decide)).trans l2,
    (rd (20, 32) (by decide)).trans l32, (rd (40, 8) (by decide)).trans l8,
    (rd (41, 9) (by decide)).trans l9, (rd (42, 10) (by decide)).trans l10,
    (rd (43, 11) (by decide)).trans l11, (rd (44, 13) (by decide)).trans l13,
    (rd (45, 14) (by decide)).trans l14, (rd (46, 15) (by decide)).trans l15,
    (rd (47, 16) (by decide)).trans l16, (rd (48, 21) (by decide)).trans l21,
    (rd (49, 25) (by decide)).trans l25, (rd (50, 28) (by decide)).trans l28,
    (rd (51, 29) (by decide)).trans l29, (rd (52, 12) (by decide)).trans l12⟩, fun a ha => ?_⟩
  refine sr2lakptCStM_out CTX loc sr2lakptCAL μ a fun p hp => ?_
  have := hb p hp
  omega

set_option maxHeartbeats 16000000 in
/-- **Stage A** writes the record. -/
theorem sr2lakptCA_meets {lim : Limits} {P : Program} {p d iPow iP17 : ℕ}
    (hp : P[p]? = some (sr2lakptCA iPow iP17)) (hpow : P[iPow]? = some paPow2Body)
    (hp17 : P[iP17]? = some sr2lakptP17Body) (hstd : Std lim) (hd : d < lim.depth)
    {μ : ℕ → ℤ} {lay : Sr2lakLay} {CTX FXS OXS KEY CNT NCF NCO PX PZ : ℕ} {x : Sr2lakptCx}
    (hA : Sr2lakptCAd CTX x lay FXS OXS KEY CNT NCF NCO) (hPX : PX = 17 ^ lay.dX)
    (hPZ : PZ = 17 ^ lay.dZ)
    (h8 : μ (x.LAY + 8) = (lay.mF : ℤ)) (h9 : μ (x.LAY + 9) = (lay.mO : ℤ))
    (h1 : μ (x.LAY + 1) = (lay.dX : ℤ)) (h2 : μ (x.LAY + 2) = (lay.dZ : ℤ))
    (h17 : μ (x.LAY + 17) = (sr2lagRad lay : ℤ))
    (hLs : x.LAY + 17 < lim.space) (hsp : x.SC ≤ lim.space)
    (hWF : ((NCF + 17 * lay.mF + 1 : ℕ) : ℤ) ≤ lim.word)
    (hWO : ((NCO + 17 * lay.mO + 1 : ℕ) : ℤ) ≤ lim.word)
    (hWX : ((PX + lay.dX + 18 : ℕ) : ℤ) ≤ lim.word)
    (hWZ : ((PZ + lay.dZ + 18 : ℕ) : ℤ) ≤ lim.word) :
    Meets lim P p d [(x.numR : ℤ), (x.nP : ℤ), (x.numJ : ℤ), (x.POOL : ℤ), (x.FR : ℤ),
      (x.LAY : ℤ), (x.O : ℤ), (CTX : ℤ)] μ (sr2lakptCTA lay)
      (fun _ μ' => Sr2lakptCRecAt μ' CTX x lay FXS OXS KEY CNT NCF NCO PX PZ ∧
        ∀ a, (a < CTX + 2 ∨ CTX + 53 ≤ a) → μ' a = μ a) := by
  refine Meets.of_body hp ?_
  rw [sr2lakptCA_eq]
  unfold sr2lakptCTA
  obtain ⟨hSBO, hSBF, hMT, hSH, hFXS, hMINF, hARGF, hRKA, hOXS, hMINO, hARGO, hKEY, hCNT, hRKB,
    hNFO, hSC, hR, hNCF, hNCO⟩ := hA
  have hsw := hstd.space_le
  have hcw := hstd.const_le
  have r8 : μ ((x.LAY : ℤ) + 8).toNat = (lay.mF : ℤ) := by
    rw [show ((x.LAY : ℤ) + 8).toNat = x.LAY + 8 by omega]; exact h8
  have r9 : μ ((x.LAY : ℤ) + 9).toNat = (lay.mO : ℤ) := by
    rw [show ((x.LAY : ℤ) + 9).toNat = x.LAY + 9 by omega]; exact h9
  have r1 : μ ((x.LAY : ℤ) + 1).toNat = (lay.dX : ℤ) := by
    rw [show ((x.LAY : ℤ) + 1).toNat = x.LAY + 1 by omega]; exact h1
  have r2 : μ ((x.LAY : ℤ) + 2).toNat = (lay.dZ : ℤ) := by
    rw [show ((x.LAY : ℤ) + 2).toNat = x.LAY + 2 by omega]; exact h2
  have r17 : μ ((x.LAY : ℤ) + 17).toNat = (sr2lagRad lay : ℤ) := by
    rw [show ((x.LAY : ℤ) + 17).toNat = x.LAY + 17 by omega]; exact h17
  have zR : (x.R : ℤ) = (sr2lagRad lay : ℤ) + 289 := by rw [hR]; push_cast; ring
  have zMINF : (x.MINF : ℤ) = FXS + x.R + (lay.mF : ℤ) * lay.dX := by rw [hMINF]; push_cast; ring
  have zRKA : (x.RKA : ℤ) = x.MINF + NCF + (NCF : ℤ) * lay.dX + 2228513 + 2 * lay.dX +
      2 * lay.mF := by rw [hRKA]; push_cast; ring
  have zMINO : (x.MINO : ℤ) = OXS + (lay.mO : ℤ) * lay.dZ := by rw [hMINO]; push_cast; ring
  have zKEY : (KEY : ℤ) = x.MINO + NCO + (NCO : ℤ) * lay.dZ + 2228513 + 2 * lay.dZ +
      2 * lay.mO := by rw [hKEY]; push_cast; ring
  have zSC : (x.SC : ℤ) = x.NFO + (lay.mO : ℤ) * lay.dX + 64 := by rw [hSC]; push_cast; ring
  have q1 : (0 : ℤ) ≤ (lay.mF : ℤ) * lay.dX := by positivity
  have q2 : (0 : ℤ) ≤ (NCF : ℤ) * lay.dX := by positivity
  have q3 : (0 : ℤ) ≤ (lay.mO : ℤ) * lay.dZ := by positivity
  have q4 : (0 : ℤ) ≤ (NCO : ℤ) * lay.dZ := by positivity
  have q5 : (0 : ℤ) ≤ (lay.mO : ℤ) * lay.dX := by positivity
  have hSCw : (x.SC : ℤ) ≤ lim.word := le_trans (by exact_mod_cast hsp) hsw
  clear hMINF hRKA hMINO hKEY hSC hR
  light_set (lay.mF : ℤ) using r8
  light_set (lay.mO : ℤ) using r9
  light_set (lay.dX : ℤ) using r1
  light_set (lay.dZ : ℤ) using r2
  light_set (x.R : ℤ) using r17
  light_call (paPow2_meets hpow _ (e := 17 * lay.mF) (hNCF ▸ hWF)) with r μ1 ⟨hr, rfl⟩
  rw [← hNCF] at hr; subst hr
  light_call (paPow2_meets hpow _ (e := 17 * lay.mO) (hNCO ▸ hWO)) with r μ1 ⟨hr, rfl⟩
  rw [← hNCO] at hr; subst hr
  light_call (sr2lakptP17_meets hp17 _ (e := lay.dX) (hPX ▸ hWX)) with r μ1 ⟨hr, rfl⟩
  rw [← hPX] at hr; subst hr
  light_call (sr2lakptP17_meets hp17 _ (e := lay.dZ) (hPZ ▸ hWZ)) with r μ1 ⟨hr, rfl⟩
  rw [← hPZ] at hr; subst hr
  light_set (x.SBO : ℤ)
  light_set (x.SBF : ℤ)
  light_set (x.MT : ℤ)
  light_set (x.SH : ℤ)
  light_set (FXS : ℤ)
  light_set (x.MINF : ℤ)
  light_set (x.ARGF : ℤ)
  light_set (x.RKA : ℤ)
  light_set (OXS : ℤ)
  light_set (x.MINO : ℤ)
  light_set (x.ARGO : ℤ)
  light_set (KEY : ℤ)
  light_set (CNT : ℤ)
  light_set (x.RKB : ℤ)
  light_set (x.NFO : ℤ)
  light_set (x.SC : ℤ)
  have hb : ∀ q ∈ sr2lakptCAL, q.1 ≤ 52 := by decide
  refine sr2lakptCSt_ends hstd (CTX := CTX) rfl sr2lakptCAL _ _ ?_ ?_ ?_
  · intro q hq
    have := hb q hq
    constructor <;> omega
  · simp only [sr2lakptCAL, List.length_cons, List.length_nil, Expr.cost, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil]
    omega
  have hlen : sr2lakptCAL.length = 32 := rfl
  light_set 0 using hlen
  exact sr2lakptCA_post _ _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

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
# Point-data core, stage B: the site-block tables, the mod-17 table, the Rot table
(`ModSr2LayAffineKindRamFrPtsCoreB`)

Prefix `sr2lakptC`. **`sr2lakptCB_meets`**: from the record (`Sr2lakptCRecAt`) stage B writes
`SBO[s] = SB nO s`, `SBF[s] = SB nF s`, `MT[i] = i % 17` (`i < R`), `SH[i] = RotE i`, and keeps
every cell below `SBO`.
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

theorem sr2lakpt_sbE_dep (e : ℕ) (lay : Sr2lakLay) (f : Sr2lakTy → ℕ) :
    5 + sr2lnkrexDep (sr2lakptSbE e lay f) ≤ 60 := by
  simp only [sr2lakptSbE, sr2lnkrexDep]
  omega

set_option maxHeartbeats 8000000 in
/-- **Stage B.** -/
theorem sr2lakptCB_meets {lim : Limits} {P : Program} {p d iXo iEo iXf iEf iDiv iPow iLog iMtn
    iRot : ℕ} {lay : Sr2lakLay}
    (hp : P[p]? = some (sr2lakptCB iXo iXf iMtn iRot))
    (hXo : P[iXo]? = some (sr2lakrfxBody iEo))
    (hEo : P[iEo]? = some (sr2lnkrexBody 5 2 iDiv iPow iLog (sr2lakptSbE 2 lay (·.nO))))
    (hXf : P[iXf]? = some (sr2lakrfxBody iEf))
    (hEf : P[iEf]? = some (sr2lnkrexBody 5 2 iDiv iPow iLog (sr2lakptSbE 1 lay (·.nF))))
    (hdiv : P[iDiv]? = some srDivNatBody) (hpow : P[iPow]? = some paPow2Body)
    (hlog : P[iLog]? = some srLog2Body) (hmtn : P[iMtn]? = some sr2lakptMtNBody)
    (hrot : P[iRot]? = some sr2lakptRotBody)
    (hstd : Std lim) (hd : d + 2 < lim.depth)
    {μ : ℕ → ℤ} {CTX FXS OXS KEY CNT NCF NCO PX PZ : ℕ} {x : Sr2lakptCx}
    (hA : Sr2lakptCAd CTX x lay FXS OXS KEY CNT NCF NCO)
    (hR : Sr2lakptCRecAt μ CTX x lay FXS OXS KEY CNT NCF NCO PX PZ)
    (hlay : Seg μ x.LAY (sr2lakqLay lay)) (hLC : x.LAY + (sr2lakqLay lay).length ≤ CTX)
    (hty : ∀ β < lay.nB, lay.blkTy β < lay.nTy) (hsp : x.SC ≤ lim.space)
    (hWO : ((lim.space + 2 * (sr2lakptLQ lay + lay.mO + lay.nTy + 1) : ℕ) : ℤ) ≤ lim.word)
    (hWF : ((lim.space + 2 * (sr2lakptLF lay + lay.mF + lay.nTy + 1) : ℕ) : ℤ) ≤ lim.word) :
    Meets lim P p d [(CTX : ℤ)] μ (sr2lakptCTB lay)
      (fun _ μ' => (∀ s < lay.mO, μ' (x.SBO + s) = (sr2lakptSB lay (·.nO) s : ℤ)) ∧
        (∀ s < lay.mF, μ' (x.SBF + s) = (sr2lakptSB lay (·.nF) s : ℤ)) ∧
        (∀ i < 17 * 2 ^ 17, μ' (x.SH + i) = (sr2lakptRotE i : ℤ)) ∧
        (∀ i < x.R, μ' (x.MT + i) = ((i % 17 : ℕ) : ℤ)) ∧
        ∀ a < x.SBO, μ' a = μ a) := by
  refine Meets.of_body hp ?_
  unfold sr2lakptCB sr2lakptCTB
  have hSBO := hA.sbo
  have hSBF := hA.sbf
  have hMT := hA.mt
  have hSH := hA.sh
  have hRr := hA.r
  rw [show sr2lakptCR lay = x.R by rw [hRr]; rfl]
  have hSCs : x.SH + 17 * 2 ^ 17 ≤ x.SC := by
    have := hA.fxs; have := hA.minf; have := hA.argf; have := hA.rka; have := hA.oxs
    have := hA.mino; have := hA.argo; have := hA.key; have := hA.cnt; have := hA.rkb
    have := hA.nfo; have := hA.sc
    omega
  have hsw := hstd.space_le
  have hcw := hstd.const_le
  have hLl : x.LAY + (28 + 18 * lay.nB) ≤ CTX := by rwa [sr2lakqk_lay_len] at hLC
  -- the record, read through `toNat`
  have r4 : μ ((CTX : ℤ) + 4).toNat = (x.SBO : ℤ) := by
    rw [show ((CTX : ℤ) + 4).toNat = CTX + 4 by omega]; exact hR.c4
  have r41 : μ ((CTX : ℤ) + 41).toNat = (lay.mO : ℤ) := by
    rw [show ((CTX : ℤ) + 41).toNat = CTX + 41 by omega]; exact hR.e41
  have hmO : lay.tot (·.nO) = lay.mO := rfl
  have hmF : lay.tot (·.nF) = lay.mF := rfl
  have hC2 : μ (CTX + 2 + 0) = (x.LAY : ℤ) := hR.c2
  -- 1. SBO
  have hSo : Meets lim P iXo (d + 1)
      [(lay.mO : ℤ), (x.SBO : ℤ), (x.SBF : ℤ), ((CTX + 2 : ℕ) : ℤ)] μ
      (sr2lakrfxT lay.mO (sr2lakptSbT lay.nB lay.nTy))
      (fun _ μ' => (∀ s < lay.mO, μ' (x.SBO + s) = (sr2lakptSB lay (·.nO) s : ℤ)) ∧
        ∀ a < x.SBF, (a < x.SBO ∨ x.SBO + lay.mO ≤ a) → μ' a = μ a) :=
    sr2lakptSb_meets (K := sr2lakptLQ lay + lay.mO + lay.nTy + 1) (D := 60) hXo hEo hdiv hpow
      hlog (by norm_num) (fun _ _ => rfl) hC2 (by omega) hlay (by omega) (by omega) hty
      (fun j hj => by have := sr2lakpt_le_sumT lay (·.nO) hj; unfold sr2lakptLQ; omega)
      (by show lay.mO ≤ _; omega) (by omega) hWO (sr2lakpt_sbE_dep 2 lay _) (by omega) hd
  light_call hSo using r4, r41 with r1 μ1 ⟨hT1, hO1⟩
  -- 2. SBF
  have k1 : ∀ a < x.SBO, μ1 a = μ a := fun a ha => hO1 a (by omega) (Or.inl ha)
  have r5 : μ1 ((CTX : ℤ) + 5).toNat = (x.SBF : ℤ) := by
    rw [show ((CTX : ℤ) + 5).toNat = CTX + 5 by omega, k1 _ (by omega)]; exact hR.c5
  have r40 : μ1 ((CTX : ℤ) + 40).toNat = (lay.mF : ℤ) := by
    rw [show ((CTX : ℤ) + 40).toNat = CTX + 40 by omega, k1 _ (by omega)]; exact hR.e40
  have hC2' : μ1 (CTX + 2 + 0) = (x.LAY : ℤ) := by rw [k1 _ (by omega)]; exact hC2
  have hlay1 : Seg μ1 x.LAY (sr2lakqLay lay) := fun i hi => by
    rw [k1 _ (by omega)]; exact hlay i hi
  have hSf : Meets lim P iXf (d + 1)
      [(lay.mF : ℤ), (x.SBF : ℤ), (x.MT : ℤ), ((CTX + 2 : ℕ) : ℤ)] μ1
      (sr2lakrfxT lay.mF (sr2lakptSbT lay.nB lay.nTy))
      (fun _ μ' => (∀ s < lay.mF, μ' (x.SBF + s) = (sr2lakptSB lay (·.nF) s : ℤ)) ∧
        ∀ a < x.MT, (a < x.SBF ∨ x.SBF + lay.mF ≤ a) → μ' a = μ1 a) :=
    sr2lakptSb_meets (K := sr2lakptLF lay + lay.mF + lay.nTy + 1) (D := 60) hXf hEf hdiv hpow
      hlog (by norm_num) (fun _ _ => rfl) hC2' (by omega) hlay1 (by omega) (by omega) hty
      (fun j hj => by have := sr2lakpt_le_sumT lay (·.nF) hj; unfold sr2lakptLF; omega)
      (by show lay.mF ≤ _; omega) (by omega) hWF (sr2lakpt_sbE_dep 1 lay _) (by omega) hd
  light_call hSf using r5, r40 with r2 μ2 ⟨hT2, hO2⟩
  -- 3. MT
  have k2 : ∀ a < x.SBF, μ2 a = μ1 a := fun a ha => hO2 a (by omega) (Or.inl ha)
  have r7 : μ2 ((CTX : ℤ) + 7).toNat = (x.MT : ℤ) := by
    rw [show ((CTX : ℤ) + 7).toNat = CTX + 7 by omega, k2 _ (by omega), k1 _ (by omega)]
    exact hR.c7
  have r52 : μ2 ((CTX : ℤ) + 52).toNat = (x.R : ℤ) := by
    rw [show ((CTX : ℤ) + 52).toNat = CTX + 52 by omega, k2 _ (by omega), k1 _ (by omega)]
    exact hR.e52
  light_call (sr2lakptMtN_meets (d := d + 1) hmtn hstd (μ := μ2) (MT := x.MT) (n := x.R)
    (by omega)) using r7, r52 with r3 μ3 ⟨-, rfl⟩
  -- 4. SH
  have r6 : sr2lakptPut μ2 x.MT x.R (fun j => ((j % 17 : ℕ) : ℤ)) ((CTX : ℤ) + 6).toNat =
      (x.SH : ℤ) := by
    rw [show ((CTX : ℤ) + 6).toNat = CTX + 6 by omega, sr2lakpt_put_out _ _ _ _ (by omega),
      k2 _ (by omega), k1 _ (by omega)]
    exact hR.c6
  have r6' : sr2lakptPut μ2 x.MT x.R (fun j => (j : ℤ) % 17) ((CTX : ℤ) + 6).toNat =
      (x.SH : ℤ) := by
    rw [show ((CTX : ℤ) + 6).toNat = CTX + 6 by omega, sr2lakpt_put_out _ _ _ _ (by omega),
      k2 _ (by omega), k1 _ (by omega)]
    exact hR.c6
  light_call (sr2lakptRot_meets (d := d + 1) hrot (μ := sr2lakptPut μ2 x.MT x.R
    (fun j => ((j % 17 : ℕ) : ℤ))) (SH := x.SH) (by omega) hsw) using r6, r6' with r4 μ4 ⟨hT4, hO4⟩
  light_set 0
  refine ⟨fun s hs => ?_, fun s hs => ?_, hT4, fun i hi => ?_, fun a ha => ?_⟩ <;> dsimp only
  · rw [hO4 _ (Or.inl (by omega)), sr2lakpt_put_out _ _ _ _ (by omega), hO2 _ (by omega)
      (Or.inl (by omega))]
    exact hT1 s hs
  · rw [hO4 _ (Or.inl (by omega)), sr2lakpt_put_out _ _ _ _ (by omega)]
    exact hT2 s hs
  · rw [hO4 _ (Or.inl (by omega)), sr2lakpt_put_in _ _ _ _ hi]
  · rw [hO4 _ (Or.inl (by omega)), sr2lakpt_put_out _ _ _ _ (by omega), k2 _ (by omega),
      k1 _ ha]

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
# Shared-rows 2.8532298: grouping a weighted mixture (`ModSr2LayVisKindProjGroup`)

Prefix `sr2lvkpg`. `sr2lnk_group` (ModSr2LayNestedKindGroup) needs weights summing to `1`. The
projected copies have weights `λ_j c_j` (sum `Λ > 0`, any value). `sr2lvkpg_group` rescales:
`⌈(lam_j/Λ)(Λ Lr)/M⌉ = ⌈lam_j Lr/M⌉`, so the copies are the same, and the grouping facts hold
with `Λ Lr` in place of `Lr`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

/-- **Grouping a weighted mixture** (`Σ lam = Λ > 0`). -/
theorem sr2lvkpg_group {H : ℕ} (lam : Fin H → ℝ) (hlam : ∀ j, 0 ≤ lam j) {Λ : ℝ}
    (hΛ : 0 < Λ) (hsum : ∑ j, lam j = Λ) {Lr : ℝ} {bp K : ℕ} (hbp : 0 < bp) (hK : 0 < K)
    (hLr : (K : ℝ) * bp ≤ Λ * Lr) (c : Fin H → ℝ) (hc : ∀ j, 0 ≤ c j) :
    let ns := sr2lnkNs lam Lr bp
    let t := sr2itRep K (∑ j, ns j)
    let ks := fun j => sr2itCopies t (ns j)
    0 < t ∧ (∀ j, ks j ≤ 2 * K + H) ∧ (∀ j, lam j * Lr ≤ (t * ks j * bp : ℕ)) ∧
      (bp : ℝ) * (t * ∑ j, (ks j : ℝ) * c j) ≤
        Lr * ∑ j, lam j * c j + Λ * Lr / K * ∑ j, c j + bp * (1 + H / K) * ∑ j, c j := by
  intro ns t ks
  have hns : sr2lnkNs (fun j => lam j / Λ) (Λ * Lr) bp = ns := by
    funext j
    unfold ns sr2lnkNs
    congr 1
    field_simp
  have hsum' : ∑ j, lam j / Λ = 1 := by rw [← sum_div, hsum, div_self hΛ.ne']
  have h := sr2lnk_group (fun j => lam j / Λ) (fun j => div_nonneg (hlam j) hΛ.le) hsum' hbp hK
    hLr c hc
  simp only [hns] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨h1, h2, fun j => ?_, ?_⟩
  · have := h3 j
    have e : lam j / Λ * (Λ * Lr) = lam j * Lr := by field_simp
    rwa [e] at this
  · have e : Λ * Lr * ∑ j, lam j / Λ * c j = Lr * ∑ j, lam j * c j := by
      rw [mul_sum, mul_sum]
      refine sum_congr rfl fun j _ => ?_
      field_simp
    rw [e] at h4
    exact h4

end APSPResearch.Modular.SharedRows

end
end

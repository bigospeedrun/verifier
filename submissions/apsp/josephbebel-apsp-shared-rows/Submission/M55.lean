module

public import Mathlib.NumberTheory.Bertrand
public import Submission.M10
public import Submission.M11
public meta import Submission.M3
public import Submission.M38
public import Submission.M39
public import Submission.M8
public meta import Submission.M8
set_option autoImplicit true
set_option maxHeartbeats 800000


section

@[expose] public section


/-!
Liu Lemma `filter` with `t = 2`, made deterministic and checkable.

## Parameters (pure functions of `n`, `H`)

* `B = log₂ n + 1`, `e = max 2 ⌈p B⌉`, `e₂ = max 1 ⌊e/3⌋`, `e₁ = e - e₂`, `gⱼ = 2^{eⱼ}`;
  then `n^p ≤ g₁ g₂ ≤ 4 n^p`, `g₁ ≈ n^{2p/3}`, `g₂ ≈ n^{p/3}`.
* `R = 2B` greedy rounds (`4^B > n²`), classes `m = R⁴`.
* `Qⱼ = H gⱼ B³`, window `Wⱼ = primes in (gⱼ, 2Qⱼ]`, `Pⱼ = |Wⱼ| ≥ 1` (Bertrand).
* Bounds on the extra (false) passes after stage `j`: `Fⱼ = Nⱼ/Dⱼ`, `F₀ = n`,
  `Nⱼ = Nⱼ₋₁ (3(H+2) gⱼ + 12 Pⱼ)`, `Dⱼ = Dⱼ₋₁ Pⱼ gⱼ`, i.e. `Fⱼ = Fⱼ₋₁ (3(H+2)/Pⱼ + 12/gⱼ)`.
* `Kf = min(n, ⌊N₂/D₂⌋)`.

## The algorithm (each stage `j = 1, 2`, within each class of the previous stage)

Counts are complete cyclic counts of packed tests (`flBatch`, a sum of `countTask` results):
* prime phase: `cntₚ(r, o) = #{k : prev ∧ r ∣ res}` for `r ∈ Wⱼ`; `mn(o) = min_r cntₚ(r,o)`;
  `r` is *good* for `o` when `Pⱼ Dⱼ₋₁ cntₚ(r,o) ≤ Pⱼ Dⱼ₋₁ mn(o) + 2 Nⱼ₋₁ (H+2)`;
  greedy: `R` rounds, each picks the prime good for most uncovered outputs (`FlGreedy`);
  `base(o) = cntₚ(chosen r, o)`.
* multiplier phase, per prime round: `cntₘ(b, o) = #{k : prev ∧ stage (r,b,gⱼ) passes}` for
  `b < r`; good when `gⱼ Dⱼ₋₁ cntₘ(b,o) ≤ gⱼ Dⱼ₋₁ base(o) + 12 Nⱼ₋₁`; greedy again.

`FlCert` records exactly what the native program establishes; `ModFlParts` derives
`ModFilterGood` from it.
-/

namespace APSPResearch
namespace Modular

open Filter Light Finset

/-! ## Parameters -/

/-- `B = ⌊log₂ n⌋ + 1`, so `2^{B-1} ≤ n < 2^B` for `n ≥ 1`. -/
def flB (n : ℕ) : ℕ := Nat.log 2 n + 1

/-- `⌈p B⌉` for `p = modP = 31801111/10⁸`. -/
def flCeilP (B : ℕ) : ℕ := (31801111 * B + 99999999) / 100000000

def flE (n : ℕ) : ℕ := max 2 (flCeilP (flB n))
def flE₂ (n : ℕ) : ℕ := max 1 (flE n / 3)
def flE₁ (n : ℕ) : ℕ := flE n - flE₂ n
def flG₁ (n : ℕ) : ℕ := 2 ^ flE₁ n
def flG₂ (n : ℕ) : ℕ := 2 ^ flE₂ n

/-- Number of greedy rounds. -/
def flR (n : ℕ) : ℕ := 2 * flB n

/-- Prime window half-length `Q = H g B³`. -/
def flQ (n H g : ℕ) : ℕ := H * g * flB n ^ 3

/-- The prime window `(g, 2Q]`. -/
def flW (n H g : ℕ) : Finset ℕ := (Finset.Ioc g (2 * flQ n H g)).filter Nat.Prime

def flW₁ (n H : ℕ) : Finset ℕ := flW n H (flG₁ n)
def flW₂ (n H : ℕ) : Finset ℕ := flW n H (flG₂ n)
def flP₁ (n H : ℕ) : ℕ := (flW₁ n H).card
def flP₂ (n H : ℕ) : ℕ := (flW₂ n H).card

/-- Extra-pass bounds `Fⱼ = Nⱼ / Dⱼ`. -/
def flN₁ (n H : ℕ) : ℕ := n * (3 * (H + 2) * flG₁ n + 12 * flP₁ n H)
def flD₁ (n H : ℕ) : ℕ := flP₁ n H * flG₁ n



/-! ## Counts -/

/-- The trivial stage (`h ≡ 0`, `g = 1`). -/
def flTriv : HStage := ⟨1, 0, 1⟩

/-- The divisibility stage: `h(x) = x mod r`, so offset `0` passes iff `r ∣ x + y - z`. -/
def flDiv (r : ℕ) : HStage := ⟨r, 1, r⟩

/-- The packed test with explicit offsets and lifts (as `prepArrays` builds it). -/
def flPk (s₁ s₂ : HStage) (o₁ o₂ l₁ l₂ : ℕ) (x y z : ℤ) : Prop :=
  (modPk s₁ s₂ x + modPk s₁ s₂ y - modPkTarget s₁ s₂ o₁ o₂ l₁ l₂ z) % (modPkMod s₁ s₂ : ℤ) = 0

instance (s₁ s₂ : HStage) (o₁ o₂ l₁ l₂ : ℕ) (x y z : ℤ) : Decidable (flPk s₁ s₂ o₁ o₂ l₁ l₂ x y z) := by
  unfold flPk; infer_instance

/-- **A count batch** at output `o = i n + j`: the sum of the complete cyclic counts of the packed
tests over offsets `o₁ < u₁`, `o₂ < u₂` and lifts `l₁, l₂ < 2` (all masks one). -/
def flBatch (n : ℕ) (X Y Z : List ℤ) (s₁ s₂ : HStage) (u₁ u₂ : ℕ) (o : ℕ) : ℕ :=
  ∑ o₁ ∈ range u₁, ∑ o₂ ∈ range u₂, ∑ l₁ ∈ range 2, ∑ l₂ ∈ range 2,
    ((range n).filter fun k => flPk s₁ s₂ o₁ o₂ l₁ l₂ (mget X n (o / n) k) (mget Y n k (o % n))
      (mget Z n (o / n) (o % n))).card

/-! ## Greedy certificates -/

/-- Outputs of `U₀` not covered before round `ρ`. -/
def flLeft (U₀ : Finset ℕ) (asg : ℕ → ℕ) (ρ : ℕ) : Finset ℕ := U₀.filter fun o => ρ ≤ asg o

/-- **Greedy covering** of `U₀` by candidates from `C` in `R` rounds: round `ρ` chooses `ch ρ ∈ C`
good for the most outputs still left; `asg o` is the first round whose choice is good for `o`
(`R` if none). -/
structure FlGreedy (U₀ C : Finset ℕ) (good : ℕ → ℕ → Prop) [∀ c o, Decidable (good c o)]
    (R : ℕ) (asg ch : ℕ → ℕ) : Prop where
  ch_mem : ∀ ρ < R, ch ρ ∈ C
  ch_max : ∀ ρ < R, ∀ c ∈ C, ((flLeft U₀ asg ρ).filter (good c)).card ≤
    ((flLeft U₀ asg ρ).filter (good (ch ρ))).card
  asg_le : ∀ o ∈ U₀, asg o ≤ R
  asg_good : ∀ o ∈ U₀, asg o < R → good (ch (asg o)) o
  asg_first : ∀ o ∈ U₀, ∀ ρ < asg o, ¬ good (ch ρ) o

/-! ## The run certificate -/

/-- Everything the native filter search chooses. -/
structure FlData : Type where
  /-- stage 1: min over primes, prime round, base count, multiplier round -/
  mn1 : ℕ → ℕ
  a1 : ℕ → ℕ
  base1 : ℕ → ℕ
  a1m : ℕ → ℕ
  /-- stage 1 choices: prime of round `ρ₁`, multiplier of rounds `ρ₁, ρ₁'` -/
  pr1 : ℕ → ℕ
  mb1 : ℕ → ℕ → ℕ
  /-- stage 2 per output -/
  mn2 : ℕ → ℕ
  a2 : ℕ → ℕ
  base2 : ℕ → ℕ
  a2m : ℕ → ℕ
  /-- stage 2 choices, indexed by the stage-1 rounds -/
  pr2 : ℕ → ℕ → ℕ → ℕ
  mb2 : ℕ → ℕ → ℕ → ℕ → ℕ

/-- Stage 1 of stage-1 rounds `ρ₁, ρ₁'`. -/
def FlData.st1 (n : ℕ) (D : FlData) (ρ₁ ρ₁' : ℕ) : HStage := ⟨D.pr1 ρ₁, D.mb1 ρ₁ ρ₁', flG₁ n⟩

/-- The stage-2 group of stage-1 rounds `ρ₁, ρ₁'`. -/
def FlData.grp2 (n : ℕ) (D : FlData) (ρ₁ ρ₁' : ℕ) : Finset ℕ :=
  (range (n * n)).filter fun o => D.a1 o = ρ₁ ∧ D.a1m o = ρ₁'

/-- **What the native filter search establishes.** -/
structure FlCert (n H : ℕ) (X Y Z : List ℤ) (D : FlData) : Prop where
  min1 : ∀ o < n * n,
    (∀ r ∈ flW₁ n H, D.mn1 o ≤ flBatch n X Y Z flTriv (flDiv r) 1 1 o) ∧
    ∃ r ∈ flW₁ n H, flBatch n X Y Z flTriv (flDiv r) 1 1 o = D.mn1 o
  gr1 : FlGreedy (range (n * n)) (flW₁ n H)
    (fun r o => flP₁ n H * flBatch n X Y Z flTriv (flDiv r) 1 1 o ≤
      flP₁ n H * D.mn1 o + 2 * n * (H + 2)) (flR n) D.a1 D.pr1
  base1 : ∀ o < n * n, D.a1 o < flR n →
    D.base1 o = flBatch n X Y Z flTriv (flDiv (D.pr1 (D.a1 o))) 1 1 o
  gr1m : ∀ ρ₁ < flR n, FlGreedy ((range (n * n)).filter fun o => D.a1 o = ρ₁) (range (D.pr1 ρ₁))
    (fun b o => flG₁ n * flBatch n X Y Z flTriv ⟨D.pr1 ρ₁, b, flG₁ n⟩ 1 2 o ≤
      flG₁ n * D.base1 o + 12 * n) (flR n) D.a1m (D.mb1 ρ₁)
  min2 : ∀ ρ₁ < flR n, ∀ ρ₁' < flR n, ∀ o ∈ D.grp2 n ρ₁ ρ₁',
    (∀ r ∈ flW₂ n H, D.mn2 o ≤ flBatch n X Y Z (D.st1 n ρ₁ ρ₁') (flDiv r) 2 1 o) ∧
    ∃ r ∈ flW₂ n H, flBatch n X Y Z (D.st1 n ρ₁ ρ₁') (flDiv r) 2 1 o = D.mn2 o
  gr2 : ∀ ρ₁ < flR n, ∀ ρ₁' < flR n, FlGreedy (D.grp2 n ρ₁ ρ₁') (flW₂ n H)
    (fun r o => flP₂ n H * flD₁ n H * flBatch n X Y Z (D.st1 n ρ₁ ρ₁') (flDiv r) 2 1 o ≤
      flP₂ n H * flD₁ n H * D.mn2 o + 2 * flN₁ n H * (H + 2)) (flR n) D.a2 (D.pr2 ρ₁ ρ₁')
  base2 : ∀ ρ₁ < flR n, ∀ ρ₁' < flR n, ∀ o ∈ D.grp2 n ρ₁ ρ₁', D.a2 o < flR n →
    D.base2 o = flBatch n X Y Z (D.st1 n ρ₁ ρ₁') (flDiv (D.pr2 ρ₁ ρ₁' (D.a2 o))) 2 1 o
  gr2m : ∀ ρ₁ < flR n, ∀ ρ₁' < flR n, ∀ ρ₂ < flR n,
    FlGreedy ((D.grp2 n ρ₁ ρ₁').filter fun o => D.a2 o = ρ₂) (range (D.pr2 ρ₁ ρ₁' ρ₂))
    (fun b o => flG₂ n * flD₁ n H *
        flBatch n X Y Z (D.st1 n ρ₁ ρ₁') ⟨D.pr2 ρ₁ ρ₁' ρ₂, b, flG₂ n⟩ 2 2 o ≤
      flG₂ n * flD₁ n H * D.base2 o + 12 * flN₁ n H) (flR n) D.a2m (D.mb2 ρ₁ ρ₁' ρ₂)




/-! ## The certified task and its time shape -/




end Modular
end APSPResearch

end
end

section

@[expose] public section


/-!
# R4-N1: what a count batch counts

`flBatch` sums packed-test counts over offsets and lifts.  Per `k` the packed test is the
conjunction of two exact digit equations; summing the lifts gives the offset test `passO`, and
summing the offsets (when `g ≥ 2`) gives `pass`.  Specializations:
* `flBatch_triv_div`: `#{k : r ∣ x + y - z}`;
* `flBatch_triv_st`: `#{k : s passes}`;
* `flBatch_st_div`: `#{k : s₁ passes ∧ r ∣ x + y - z}`;
* `flBatch_st_st`: `#{k : s₁ and s₂ pass}`.
-/

namespace APSPResearch
namespace Modular

open Finset

/-- One digit equation. -/
def flDig (s : HStage) (o l : ℕ) (x y z : ℤ) : Prop := modFh s x + modFh s y = modTgtDigit s o l z

instance (s : HStage) (o l : ℕ) (x y z : ℤ) : Decidable (flDig s o l x y z) := by
  unfold flDig; infer_instance









section
variable (n : ℕ) (X Y Z : List ℤ) (o : ℕ)

/-- Shorthands for the entries at output `o` and index `k`. -/
abbrev flx (k : ℕ) : ℤ := mget X n (o / n) k
abbrev fly (k : ℕ) : ℤ := mget Y n k (o % n)
abbrev flz : ℤ := mget Z n (o / n) (o % n)





end

end Modular
end APSPResearch

end
end

section

@[expose] public section


/-!
# R4-N1: the parameters `B, e, g₁, g₂, R, Q, W`

* `flB_pow`: `2^{B-1} ≤ n < 2^B`;
* `flG_facts`: `g₁ = 2^{e₁}, g₂ = 2^{e₂}`, both `≥ 2`, `g₁ g₂ = 2^e ≤ 4n`;
* `flG_lo`, `flG_hi`: `n^p ≤ g₁ g₂ ≤ 4 n^p`;
* `flR_sq`: `n² < 2^R`;
* `flW_mem`: window primes are primes in `(g, 2Q]`, at most `modRBound n H`;
* `flW_card_pos`: the windows are nonempty (Bertrand).
-/

namespace APSPResearch
namespace Modular

open Finset

theorem flB_pow {n : ℕ} (hn : 1 ≤ n) : 2 ^ (flB n - 1) ≤ n ∧ n < 2 ^ flB n := by
  unfold flB
  refine ⟨by simpa using Nat.pow_log_le_self 2 (by omega : n ≠ 0), Nat.lt_pow_succ_log_self (by norm_num) n⟩

theorem flB_pos (n : ℕ) : 1 ≤ flB n := by unfold flB; omega

theorem flB_le {n : ℕ} (hn : 1 ≤ n) : flB n ≤ n := by
  have h := (flB_pow hn).1
  have : flB n - 1 < 2 ^ (flB n - 1) := Nat.lt_two_pow_self
  omega

























end Modular
end APSPResearch

end
end

section

@[expose] public section


/-!
# R4-N1: the two averaging (Markov) steps of Liu Lemma `filter`

Fix one output; `res k = x k + y k - z` for `k < n`, `|res k| < 3·2^H`; `prev` is the previous
test; `F = #{k : prev ∧ res ≠ 0}` with `D F ≤ N`.

* `flPrime_markov`: over a set `W` of `P` primes, with `cnt r = #{prev ∧ r ∣ res}` and
  `mn = min_r cnt r`, the primes with `P D cnt r ≤ P D mn + 2N(H+2)` are at least half, and each
  has `P D #{prev ∧ r ∣ res ∧ res ≠ 0} ≤ 3N(H+2)`.
* `flMult_markov`: for a prime `r > g ≥ 2`, with `base = #{prev ∧ r ∣ res}` and
  `cnt b = #{prev ∧ (r,b,g) passes}`, the `b < r` with `g D cnt b ≤ g D base + 12 N` are at least
  half, and each has `g D #{prev ∧ pass ∧ r ∤ res} ≤ 12 N`.
-/

namespace APSPResearch
namespace Modular

open Finset


section
variable {n H : ℕ} {res : ℕ → ℤ} {prev : ℕ → Prop} [DecidablePred prev]

/-- The extra count of a prime. -/
abbrev flEx (n : ℕ) (res : ℕ → ℤ) (prev : ℕ → Prop) [DecidablePred prev] (r : ℕ) : ℕ :=
  ((range n).filter fun k => prev k ∧ (r : ℤ) ∣ res k ∧ res k ≠ 0).card

abbrev flT0 (n : ℕ) (res : ℕ → ℤ) (prev : ℕ → Prop) [DecidablePred prev] : ℕ :=
  ((range n).filter fun k => prev k ∧ res k = 0).card

abbrev flF (n : ℕ) (res : ℕ → ℤ) (prev : ℕ → Prop) [DecidablePred prev] : ℕ :=
  ((range n).filter fun k => prev k ∧ res k ≠ 0).card




end

section
variable {n : ℕ} {x y : ℕ → ℤ} {z : ℤ} {prev : ℕ → Prop} [DecidablePred prev]


end

end Modular
end APSPResearch

end
end

section

@[expose] public section


/-!
# R4-N1: soundness of the run certificate (`FlCertGoodStmt`)

Per output `o`: both greedy phases of both stages terminate (`flA1_lt`, `flA1m_lt`, `flA2_lt`,
`flA2m_lt`, from greedy halving and the Markov steps), the stage-1 extra count is at most
`N₁/D₁` (`flE1`), the stage-2 extra count at most `N₂/D₂` (`flE2`).  Then `ModFilterGood`.
-/

namespace APSPResearch
namespace Modular

open Finset




section
variable {n H : ℕ} {X Y Z : List ℤ} {D : FlData}


variable (hn : 1 ≤ n) (hH : 1 ≤ H) (iX : AllIn X (2 ^ H)) (iY : AllIn Y (2 ^ H))
  (iZ : AllIn Z (2 ^ H)) (hc : FlCert n H X Y Z D)
include hn hH iX iY iZ hc








/-- Stage 1 of output `o`. -/
abbrev flS1 (n : ℕ) (D : FlData) (o : ℕ) : HStage := D.st1 n (D.a1 o) (D.a1m o)









/-- Stage 2 of output `o`. -/
abbrev flS2 (n : ℕ) (D : FlData) (o : ℕ) : HStage :=
  ⟨D.pr2 (D.a1 o) (D.a1m o) (D.a2 o), D.mb2 (D.a1 o) (D.a1m o) (D.a2 o) (D.a2m o), flG₂ n⟩





end


end Modular
end APSPResearch

end
end

section

@[expose] public section


/-!
# R4-N1 filter search, native part: sub-tasks and `flNative_of_parts`

`FlNativeStmt` (count solver → `flTask` solver in time `K · flShape Tc`) splits into four native
statements, each taking the solver of the layer below as a hypothesis, with a time of a fixed
shape in the count time `Tc`:

* `FlBatchStmt`: count solver → **batch** solver. A batch writes, for every output `o < n²`,
  `flBatch n X Y Z s₁ s₂ u₁ u₂ o` (`≤ 16` count calls modulo `4 g₁ g₂` on the packed arrays
  `modPk`/`modPkTarget`, EX = EY = all ones, summed; cf. `flBatch_eq`, `ModInPrep`).
  Time `Kb · flBShape Tc [n, H, 2^H, qb, Gb]`.
* `FlMinStmt`: batch solver → **min phase** solver: `mn o = min_{c ∈ Cs} batch(c) o`.
* `FlGreedyStmt`: batch solver → **greedy phase** solver: `Rr` rounds, each picking the candidate
  good for most uncovered active outputs (a `FlGreedy` certificate), plus the base counts.
* `FlDriverStmt`: min and greedy solvers → `flTask` solver: parameters (`flB`, `flE`, `flG₁`,
  `flG₂`, `flR`, `flQ`), sieve and windows `flW₁`/`flW₂`, the four phases of `FlCert` (stage 1
  primes: min + greedy over all outputs; stage 1 multipliers: per `ρ₁`, greedy over
  `{a1 = ρ₁}` with candidates `range (pr1 ρ₁)`; stage 2 primes per group `grp2 ρ₁ ρ₁'`;
  stage 2 multipliers per `ρ₁, ρ₁', ρ₂`), `flKf` (counting loop, no division) and the words
  `D.words`.

Ghost bounds in the parameters (`qb ≥` every modulus, `Gb ≥` the stage sizes, `Lb ≥` the number
of candidates, `Rb ≥` the rounds, `Wb ≥` the weights) make the times monotone, so a caller passes
fixed bounds per phase type (e.g. stage-1 primes: `qb = 8 Q₁`, `Lb = 2 Q₁`).

Phase candidates: `flPhStage mode r₂ g₂ c` is `flDiv c` (mode 0, prime trials) or `⟨r₂, c, g₂⟩`
(mode 1, multiplier trials); the fixed first stage is `⟨r₁, b₁, g₁⟩` (`flTriv` or `D.st1`).
-/

namespace APSPResearch
namespace Modular

open Filter Light Finset

/-! ## Batch -/

/-- A batch instance: the arrays, the two stages, the offset ranges, the output and ghost bounds. -/
structure FlBInst : Type where
  n : ℕ
  H : ℕ
  x : ℕ
  y : ℕ
  z : ℕ
  r₁ : ℕ
  b₁ : ℕ
  g₁ : ℕ
  r₂ : ℕ
  b₂ : ℕ
  g₂ : ℕ
  u₁ : ℕ
  u₂ : ℕ
  acc : ℕ
  qb : ℕ
  Gb : ℕ
  X : List ℤ
  Y : List ℤ
  Z : List ℤ

/-- A stage `⟨r, b, g⟩` the native search uses. -/
structure FlStageOk (r b g : ℕ) : Prop where
  r_pos : 1 ≤ r
  b_lt : b < r
  g_pos : 1 ≤ g

structure FlBInst.Pre (x : FlBInst) (μ : ℕ → ℤ) (fr : ℕ) : Prop where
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
  st₁ : FlStageOk x.r₁ x.b₁ x.g₁
  st₂ : FlStageOk x.r₂ x.b₂ x.g₂
  u₁_le : x.u₁ ≤ 2
  u₂_le : x.u₂ ≤ 2
  q_le : 4 * x.g₁ * x.g₂ ≤ x.qb
  G_le : x.r₁ + x.g₁ + x.r₂ + x.g₂ ≤ x.Gb
  belowX : x.x + x.n * x.n ≤ x.acc
  belowY : x.y + x.n * x.n ≤ x.acc
  belowZ : x.z + x.n * x.n ≤ x.acc
  belowAcc : x.acc + x.n * x.n ≤ fr





/-! ## Phases -/

/-- The second stage of candidate `c`: prime trial (`mode = 0`) or multiplier trial. -/
def flPhStage (mode r₂ g₂ c : ℕ) : HStage := if mode = 0 then flDiv c else ⟨r₂, c, g₂⟩

/-- A phase instance: the arrays, the first stage, the candidates `Cs` at `cl`, the active
outputs (bits `Act` at `act`), the reference counts `Ref` at `ref`, the weights `α, θ`, the
rounds `Rr`, the output region `out` and ghost bounds. -/
structure FlPhInst : Type where
  n : ℕ
  H : ℕ
  x : ℕ
  y : ℕ
  z : ℕ
  r₁ : ℕ
  b₁ : ℕ
  g₁ : ℕ
  u₁ : ℕ
  u₂ : ℕ
  mode : ℕ
  r₂ : ℕ
  g₂ : ℕ
  cl : ℕ
  L : ℕ
  act : ℕ
  ref : ℕ
  α : ℕ
  θ : ℕ
  Rr : ℕ
  out : ℕ
  qb : ℕ
  Gb : ℕ
  Lb : ℕ
  Rb : ℕ
  Wb : ℕ
  X : List ℤ
  Y : List ℤ
  Z : List ℤ
  Cs : List ℕ
  Act : List ℤ
  Ref : List ℤ

/-- The batch value of candidate `c` at output `o`. -/
def FlPhInst.bat (x : FlPhInst) (c o : ℕ) : ℕ :=
  flBatch x.n x.X x.Y x.Z ⟨x.r₁, x.b₁, x.g₁⟩ (flPhStage x.mode x.r₂ x.g₂ c) x.u₁ x.u₂ o

/-- The active outputs. -/
def FlPhInst.U (x : FlPhInst) : Finset ℕ := (range (x.n * x.n)).filter fun o => x.Act.getD o 0 = 1

/-- Candidate `c` is good for output `o`. -/
def FlPhInst.good (x : FlPhInst) (c o : ℕ) : Prop :=
  x.α * x.bat c o ≤ x.α * (x.Ref.getD o 0).toNat + x.θ

instance (x : FlPhInst) (c o : ℕ) : Decidable (x.good c o) := by unfold FlPhInst.good; infer_instance

/-- What both phases need (the reference and active arrays only matter for the greedy phase). -/
structure FlPhInst.Pre (x : FlPhInst) (μ : ℕ → ℤ) (fr : ℕ) : Prop where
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
  st₁ : FlStageOk x.r₁ x.b₁ x.g₁
  u₁_le : x.u₁ ≤ 2
  u₂_le : x.u₂ ≤ 2
  mode_le : x.mode ≤ 1
  lenCs : x.Cs.length = x.L
  L_pos : 1 ≤ x.L
  segCs : Seg μ x.cl (x.Cs.map fun c => (c : ℤ))
  stC : ∀ c ∈ x.Cs, FlStageOk (flPhStage x.mode x.r₂ x.g₂ c).r (flPhStage x.mode x.r₂ x.g₂ c).b
    (flPhStage x.mode x.r₂ x.g₂ c).g
  qC : ∀ c ∈ x.Cs, 4 * x.g₁ * (flPhStage x.mode x.r₂ x.g₂ c).g ≤ x.qb
  GC : ∀ c ∈ x.Cs, x.r₁ + x.g₁ + (flPhStage x.mode x.r₂ x.g₂ c).r +
    (flPhStage x.mode x.r₂ x.g₂ c).g ≤ x.Gb
  L_le : x.L ≤ x.Lb
  lenAct : x.Act.length = x.n * x.n
  segAct : Seg μ x.act x.Act
  bitAct : AllBit x.Act
  lenRef : x.Ref.length = x.n * x.n
  segRef : Seg μ x.ref x.Ref
  refIn : AllIn x.Ref (x.Wb + 1)
  α_le : x.α ≤ x.Wb
  θ_le : x.θ ≤ x.Wb
  R_le : x.Rr ≤ x.Rb
  belowX : x.x + x.n * x.n ≤ x.out
  belowY : x.y + x.n * x.n ≤ x.out
  belowZ : x.z + x.n * x.n ≤ x.out
  belowCs : x.cl + x.L ≤ x.out
  belowAct : x.act + x.n * x.n ≤ x.out
  belowRef : x.ref + x.n * x.n ≤ x.out
  belowOut : x.out + 2 * (x.n * x.n) + x.Rr ≤ fr











end Modular
end APSPResearch

end
end

section

@[expose] public section


/-!
# R4-N1 filter search: the math of one batch

A batch is a sum of `4 u₁ u₂` complete cyclic counts modulo `q = modPkMod s₁ s₂ = 4 g₁ g₂` on
the packed arrays `flPkArr X`, `flPkArr Y`, `flTgArr Z` with all-ones masks (`flCountInst`):
* `flCountInst_count`: such a count at `(i, j)` is the filter-card of `flPk` in `flBatch`;
* `flBatch_counts`: `flBatch … o` is the sum of the counts at `(o / n, o % n)`;
* `flPkArr_in`, `flTgArr_in`: the packed arrays lie in `[0, q)` (count precondition).
-/

namespace APSPResearch
namespace Modular

open Finset Light

/-- The packed array of `X`. -/
def flPkArr (s₁ s₂ : HStage) (X : List ℤ) : List ℤ := X.map (modPk s₁ s₂)

/-- The packed target array of `Z`. -/
def flTgArr (s₁ s₂ : HStage) (o₁ o₂ l₁ l₂ : ℕ) (Z : List ℤ) : List ℤ :=
  Z.map (modPkTarget s₁ s₂ o₁ o₂ l₁ l₂)

/-- All-ones masks. -/
def flOnes (n : ℕ) : List ℤ := List.replicate (n * n) 1

/-- The count instance of one combo (addresses arbitrary). -/
def flCountInst (n : ℕ) (X Y Z : List ℤ) (s₁ s₂ : HStage) (o₁ o₂ l₁ l₂ x y z ex ey cnt : ℕ) :
    CountInst :=
  ⟨n, modPkMod s₁ s₂, x, y, z, ex, ey, cnt, flPkArr s₁ s₂ X, flPkArr s₁ s₂ Y,
    flTgArr s₁ s₂ o₁ o₂ l₁ l₂ Z, flOnes n, flOnes n⟩








end Modular
end APSPResearch

end
end

section

@[expose] public section


/-!
# R4-N2 prep: arithmetic behind the hash tables and the bit scans

* The stage table of `(r, b, g)` holds, for `j < H`, `t_j = b 2^j mod r`, `Q_j = ⌊g t_j / r⌋` and
  `S_j = g t_j mod r`; it is filled by a doubling recurrence (`stT_succ`, `stQS_succ`).
* The hash of `v < 2^H` scans the bits of `v` from the top; after the bits `≥ J` the accumulators
  satisfy `HashAcc` (`hashAcc_step`), and at `J = 0` the quotient is `⌊g (b v mod r) / r⌋`.
* The two-bit window of `v` at `pos` is read off the same scan (`bit2Acc`).
-/

namespace APSPResearch
namespace Modular

/-- `t_j = b 2^j mod r`. -/
def stT (r b j : ℕ) : ℕ := b * 2 ^ j % r
/-- `Q_j = ⌊g t_j / r⌋`. -/
def stQ (r b g j : ℕ) : ℕ := g * stT r b j / r
/-- `S_j = g t_j mod r`. -/
def stS (r b g j : ℕ) : ℕ := g * stT r b j % r








/-! ## Bits from the top -/





/-! ## The hash accumulators -/

/-- After the bits `≥ J`: `a = b·hi mod r`, `g a = q r + s`. -/
structure HashAcc (r b g v J a q s : ℕ) : Prop where
  a_lt : a < r
  s_lt : s < r
  a_eq : a = b * (v / 2 ^ J * 2 ^ J) % r
  qs : g * a = q * r + s





/-! ## The two-bit window -/





/-! ## The hash in natural numbers -/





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
# R4-N2 prep: the procedures `hash` and `bit2`

* `hash(v, H, pw, tab, r, g)` returns `⌊g (b v mod r) / r⌋` for `v < 2^H`, given the powers
  `2^j` (`j < H`) at `pw` and the stage table of `(r, b, g)` at `tab`.  It scans the bits of `v`
  from the top (`HashAcc`).
* `bit2(v, H, pw, pos)` returns `modBit2 v pos` for `pos < H`, by the same scan.
-/

namespace APSPResearch
namespace Modular

open Light

/-! ## hash -/

/-- One round of the hash scan.  Locals: 0 v, 1 H, 2 pw, 3 tab, 4 r, 5 g, 6 j, 7 rem, 8 a, 9 q,
10 s. -/
def hashRound : Stmt :=
  .set 6 (v 6 -' k 1) ;;
  .ite (v 7 <' M (v 2 +' v 6)) .skip (
    .set 7 (v 7 -' M (v 2 +' v 6)) ;;
    .set 8 (v 8 +' M (v 3 +' (v 6 +' v 6 +' v 6))) ;;
    .set 9 (v 9 +' M (v 3 +' (v 6 +' v 6 +' v 6) +' k 1)) ;;
    .set 10 (v 10 +' M (v 3 +' (v 6 +' v 6 +' v 6) +' k 2)) ;;
    .ite (v 10 <' v 4) .skip (.set 10 (v 10 -' v 4) ;; .set 9 (v 9 +' k 1)) ;;
    .ite (v 8 <' v 4) .skip (.set 8 (v 8 -' v 4) ;; .set 9 (v 9 -' v 5)))

/-- `hash(v, H, pw, tab, r, g)`. -/
def hashBody : Stmt :=
  .set 6 (v 1) ;; .set 7 (v 0) ;; .set 8 (k 0) ;; .set 9 (k 0) ;; .set 10 (k 0) ;;
  .while (k 0 <' v 6) hashRound ;;
  .set 0 (v 9)


/-- The facts that `hash` reads. -/
structure HashPre (lim : Limits) (μ : ℕ → ℤ) (v H pw tab r b g : ℕ) : Prop where
  r_pos : 0 < r
  g_pos : 0 < g
  v_lt : v < 2 ^ H
  pow : ∀ j < H, μ (pw + j) = (2 ^ j : ℕ)
  tT : ∀ j < H, μ (tab + 3 * j) = stT r b j
  tQ : ∀ j < H, μ (tab + 3 * j + 1) = stQ r b g j
  tS : ∀ j < H, μ (tab + 3 * j + 2) = stS r b g j
  pw_room : pw + H ≤ lim.space
  tab_room : tab + 3 * H ≤ lim.space
  word_v : ((2 ^ H : ℕ) : ℤ) ≤ lim.word
  word_r : ((3 * r + 3 * g + 3 : ℕ) : ℤ) ≤ lim.word
  space_word : (lim.space : ℤ) ≤ lim.word




/-! ## bit2 -/

/-- One round of the bit scan.  Locals: 0 v, 1 H, 2 pw, 3 pos, 4 j, 5 rem, 6 res. -/
def bit2Round : Stmt :=
  .set 4 (v 4 -' k 1) ;;
  .ite (v 5 <' M (v 2 +' v 4)) .skip (
    .set 5 (v 5 -' M (v 2 +' v 4)) ;;
    .ite (v 4 =' v 3) (.set 6 (v 6 +' k 1)) .skip ;;
    .ite (v 4 =' v 3 +' k 1) (.set 6 (v 6 +' k 2)) .skip)

/-- `bit2(v, H, pw, pos)`. -/
def bit2Body : Stmt :=
  .set 4 (v 1) ;; .set 5 (v 0) ;; .set 6 (k 0) ;;
  .while (k 0 <' v 4) bit2Round ;;
  .set 0 (v 6)


structure Bit2Pre (lim : Limits) (μ : ℕ → ℤ) (v H pw pos : ℕ) : Prop where
  v_lt : v < 2 ^ H
  pos_lt : pos < H
  pow : ∀ j < H, μ (pw + j) = (2 ^ j : ℕ)
  pw_room : pw + H ≤ lim.space
  word_v : ((2 ^ H : ℕ) : ℤ) ≤ lim.word
  word_c : (8 : ℤ) ≤ lim.word
  space_word : (lim.space : ℤ) ≤ lim.word




/-! ## The table of powers -/




/-! ## The stage table -/



/-- The table as a function of the cell. -/
def stageCell (r b g : ℕ) (e : ℕ) : ℤ :=
  if e % 3 = 0 then stT r b (e / 3) else if e % 3 = 1 then stQ r b g (e / 3) else stS r b g (e / 3)


structure StagePre (lim : Limits) (r b g H dst : ℕ) : Prop where
  r_pos : 0 < r
  b_lt : b < r
  g_pos : 0 < g
  room : dst + 3 * H ≤ lim.space
  word : ((2 * g * r + 2 * r + 2 * g + 2 : ℕ) : ℤ) ≤ lim.word
  word_H : (H : ℤ) ≤ lim.word
  space_word : (lim.space : ℤ) ≤ lim.word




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
# R4-N2 prep: per-cell procedures and the map loop

* `digit(h, o, l, g)`: the target digit `(h - o) mod g + l g` for `h < g`, `o ≤ 1`.
* `pk(v, H, pw, t₁, r₁, g₁, t₂, r₂, g₂)`: `modPk` of `v`.
* `tgt(v, H, pw, t₁, r₁, g₁, t₂, r₂, g₂, o₁, o₂, l₁, l₂)`: `modPkTarget` of `v`.
* `mask(v, H, pw, pos, b)`: `1` for `pos < 0`, else `[modBit2 v pos = b]`.
* `rq(cl, c, v, H, pw, pos, zb)`: `[cl = c] · mask(v, H, pw, pos, zb)`.
* `Ends.mapCall`: the loop `for i < n: tmp := p(args); mem[dst + i] := tmp`.
-/

namespace APSPResearch
namespace Modular

open Light

/-! ## The map loop -/



/-! ## Shared preconditions -/

/-- Tables in memory and word bounds shared by the cell procedures. -/
structure CellPre (lim : Limits) (μ : ℕ → ℤ) (H pw t₁ r₁ b₁ g₁ t₂ r₂ b₂ g₂ : ℕ) : Prop where
  r₁_pos : 0 < r₁
  r₂_pos : 0 < r₂
  g₁_pos : 0 < g₁
  g₂_pos : 0 < g₂
  pow : ∀ j < H, μ (pw + j) = (2 ^ j : ℕ)
  tT₁ : ∀ j < H, μ (t₁ + 3 * j) = stT r₁ b₁ j
  tQ₁ : ∀ j < H, μ (t₁ + 3 * j + 1) = stQ r₁ b₁ g₁ j
  tS₁ : ∀ j < H, μ (t₁ + 3 * j + 2) = stS r₁ b₁ g₁ j
  tT₂ : ∀ j < H, μ (t₂ + 3 * j) = stT r₂ b₂ j
  tQ₂ : ∀ j < H, μ (t₂ + 3 * j + 1) = stQ r₂ b₂ g₂ j
  tS₂ : ∀ j < H, μ (t₂ + 3 * j + 2) = stS r₂ b₂ g₂ j
  pw_room : pw + H ≤ lim.space
  t₁_room : t₁ + 3 * H ≤ lim.space
  t₂_room : t₂ + 3 * H ≤ lim.space
  word_v : ((2 ^ H : ℕ) : ℤ) ≤ lim.word
  word_r₁ : ((3 * r₁ + 3 * g₁ + 3 : ℕ) : ℤ) ≤ lim.word
  word_r₂ : ((3 * r₂ + 3 * g₂ + 3 : ℕ) : ℤ) ≤ lim.word
  word_g : ((4 * g₁ * g₂ + 8 : ℕ) : ℤ) ≤ lim.word
  space_word : (lim.space : ℤ) ≤ lim.word



/-! ## pk -/

/-- `pk(v, H, pw, t₁, r₁, g₁, t₂, r₂, g₂)`; `ph` is the index of `hash`. -/
def pkBody (ph : ℕ) : Stmt :=
  .call ph [v 0, v 1, v 2, v 3, v 4, v 5] 9 ;;
  .call ph [v 0, v 1, v 2, v 6, v 7, v 8] 10 ;;
  .set 0 (v 9 +' (v 5 +' v 5) *' v 10)



/-! ## digit and tgt -/


/-- `digit(h, o, l, g)`. -/
def digitBody : Stmt :=
  .set 0 (v 0 -' v 1) ;; .ite (v 0 <' k 0) (.set 0 (v 0 +' v 3)) .skip ;;
  .set 0 (v 0 +' v 2 *' v 3)


/-- `tgt(v, H, pw, t₁, r₁, g₁, t₂, r₂, g₂, o₁, o₂, l₁, l₂)`. -/
def tgtBody (ph pd : ℕ) : Stmt :=
  .call ph [v 0, v 1, v 2, v 3, v 4, v 5] 13 ;;
  .call pd [v 13, v 9, v 11, v 5] 13 ;;
  .call ph [v 0, v 1, v 2, v 6, v 7, v 8] 14 ;;
  .call pd [v 14, v 10, v 12, v 8] 14 ;;
  .set 0 (v 13 +' (v 5 +' v 5) *' v 14)



/-! ## mask and rq -/


/-- `mask(v, H, pw, pos, b)`; `pb` is the index of `bit2`. -/
def maskBody (pb : ℕ) : Stmt :=
  .ite (v 3 <' k 0) (.set 0 (k 1))
    (.call pb [v 0, v 1, v 2, v 3] 5 ;; .ite (v 5 =' v 4) (.set 0 (k 1)) (.set 0 (k 0)))



/-- `rq(cl, c, v, H, pw, pos, zb)`; `pm` is the index of `mask`. -/
def rqBody (pm : ℕ) : Stmt :=
  .ite (v 0 =' v 1) (.call pm [v 2, v 3, v 4, v 5, v 6] 7 ;; .set 0 (v 7)) (.set 0 (k 0))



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


/-!
# R4-N2 prep: data lemmas, setup, tables and the generic block

The program `prepProg`: the body reads the filter words of class `c`, splits the combo into its
four bits, writes the powers of two and the two stage tables above the free pointer, and then fills
the six output arrays by six map loops over the `n²` cells (`Ends.mapCall`).
-/

namespace APSPResearch
namespace Modular

open Light

/-! ## Data lemmas -/

theorem wrote_append {μ : ℕ → ℤ} {o m len : ℕ} {F : ℕ → ℤ} :
    wrote (wrote μ o F m) (o + m) (fun j => F (m + j)) len = wrote μ o F (m + len) := by
  funext a
  unfold wrote
  split_ifs with h1 h2 h3 h3 h2
  all_goals first | rfl | (exfalso; omega) | (beta_reduce; congr 1; omega)

theorem Seg.getSome {μ : ℕ → ℤ} {a : ℕ} {L : List ℤ} (h : Seg μ a L) {i : ℕ} {z : ℤ}
    (hz : L[i]? = some z) : μ (a + i) = z := by
  obtain ⟨hi, he⟩ := List.getElem?_eq_some_iff.mp hz
  rw [h i hi, he]

theorem Seg.getD {μ : ℕ → ℤ} {a : ℕ} {L : List ℤ} (h : Seg μ a L) {i : ℕ} (hi : i < L.length) :
    μ (a + i) = L.getD i 0 := by
  rw [h i hi, List.getD_eq_getElem _ _ hi]






/-! ## The six blocks of `prepArrays` -/










section blocks
variable (x : PrepInst)


def blk (k j : ℕ) : ℤ := (prepArrays x).getD (k * (x.n * x.n) + j) 0








end blocks

/-! ## Splitting the combo -/




/-! ## The program -/

/-- Procedure indices. -/
abbrev iPow2 : ℕ := 1
abbrev iStage : ℕ := 2
abbrev iHash : ℕ := 3
abbrev iBit2 : ℕ := 4
abbrev iPk : ℕ := 5
abbrev iDigit : ℕ := 6
abbrev iTgt : ℕ := 7
abbrev iMask : ℕ := 8
abbrev iRq : ℕ := 9




/-! ## The tables -/


/-- Word bounds used by the body. -/
structure PrepWords (lim : Limits) (x : PrepInst) : Prop where
  pow : ((2 ^ x.H : ℕ) : ℤ) ≤ lim.word
  st₁ : ((2 * x.g₁ * (x.rb x.c).1 + 2 * (x.rb x.c).1 + 2 * x.g₁ + 2 : ℕ) : ℤ) ≤ lim.word
  st₂ : ((2 * x.g₂ * (x.rb x.c).2.2.1 + 2 * (x.rb x.c).2.2.1 + 2 * x.g₂ + 2 : ℕ) : ℤ) ≤ lim.word
  r₁ : ((3 * (x.rb x.c).1 + 3 * x.g₁ + 3 : ℕ) : ℤ) ≤ lim.word
  r₂ : ((3 * (x.rb x.c).2.2.1 + 3 * x.g₂ + 3 : ℕ) : ℤ) ≤ lim.word
  g : ((4 * x.g₁ * x.g₂ + 8 : ℕ) : ℤ) ≤ lim.word
  c16 : (16 : ℤ) ≤ lim.word
  sw : (lim.space : ℤ) ≤ lim.word

/-- The memory after the tables. -/
structure TabFacts (x : PrepInst) (fr : ℕ) (μ μ₃ : ℕ → ℤ) : Prop where
  low : ∀ a < fr, μ₃ a = μ a
  pow : ∀ j ≤ x.H, μ₃ (fr + j) = ((2 ^ j : ℕ) : ℤ)
  st₁ : ∀ e < 3 * x.H, μ₃ (fr + x.H + 1 + e) = stageCell (x.rb x.c).1 (x.rb x.c).2.1 x.g₁ e
  st₂ : ∀ e < 3 * x.H, μ₃ (fr + x.H + 1 + 3 * x.H + e) =
    stageCell (x.rb x.c).2.2.1 (x.rb x.c).2.2.2 x.g₂ e




/-! ## The six blocks -/




/-! ## Context of the blocks -/

structure BlockCtx (lim : Limits) (P : Program) (d : ℕ) (x : PrepInst) (fr : ℕ) (μ μ₃ : ℕ → ℤ) :
    Prop where
  pre : x.Pre μ fr
  tab : TabFacts x fr μ μ₃
  w : PrepWords lim x
  room : fr + 7 * x.H + 2 ≤ lim.space
  depth : d + 3 ≤ lim.depth
  pHash : P[iHash]? = some hashBody
  pBit2 : P[iBit2]? = some bit2Body
  pPk : P[iPk]? = some (pkBody iHash)
  pDigit : P[iDigit]? = some digitBody
  pTgt : P[iTgt]? = some (tgtBody iHash iDigit)
  pMask : P[iMask]? = some (maskBody iBit2)
  pRq : P[iRq]? = some (rqBody iMask)

section ctx
variable {lim : Limits} {P : Program} {d : ℕ} {x : PrepInst} {fr : ℕ} {μ μ₃ : ℕ → ℤ}

/-- The memory during block `k`, round `j`. -/
abbrev memAt (x : PrepInst) (μ₃ : ℕ → ℤ) (m : ℕ) : ℕ → ℤ :=
  wrote μ₃ x.o (fun a => (prepArrays x).getD a 0) m






end ctx

end Modular
end APSPResearch
end
end

section

@[expose] public section


/-!
The batch program (`fnBatchBody`) lays out from `fr`: powers `pw = fr`, two stage tables, the
packed arrays `XP`, `YP`, the ones mask `EX`, the target array `ZT`, the count output `CNT`, and
the free pointer `frc` handed to the count.  Then a loop over `t < 16` (`o₁ = t/8`, `o₂ = t/4 % 2`,
`l₁ = t/2 % 2`, `l₂ = t % 2`) runs the combos with `o₁ < u₁`, `o₂ < u₂`.
-/

namespace APSPResearch
namespace Modular

open Light Finset


/-! ## The program -/

abbrev fnPow2 : ℕ := 1
abbrev fnStage : ℕ := 2
abbrev fnHash : ℕ := 3
abbrev fnDigit : ℕ := 4
abbrev fnPk : ℕ := 5
abbrev fnTgt : ℕ := 6
abbrev fnFill : ℕ := 7
abbrev fnAdd : ℕ := 8
abbrev fnPkMap : ℕ := 9
abbrev fnTgtMap : ℕ := 10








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


namespace APSPResearch
namespace Modular

open Light Finset

/-! ## Layout -/

def fxp (fr H : ℕ) : ℕ := fr + 7 * H + 1
def fyp (fr H nn : ℕ) : ℕ := fxp fr H + nn
def fex (fr H nn : ℕ) : ℕ := fxp fr H + 2 * nn
def fzt (fr H nn : ℕ) : ℕ := fxp fr H + 3 * nn
def fcn (fr H nn : ℕ) : ℕ := fxp fr H + 4 * nn

/-- The two stages of a batch instance. -/
def FlBInst.s₁ (x : FlBInst) : HStage := ⟨x.r₁, x.b₁, x.g₁⟩
def FlBInst.s₂ (x : FlBInst) : HStage := ⟨x.r₂, x.b₂, x.g₂⟩

/-- The count instance of one combo, with the batch's layout. -/
def fnCInst (x : FlBInst) (fr o₁ o₂ l₁ l₂ : ℕ) : CountInst :=
  flCountInst x.n x.X x.Y x.Z x.s₁ x.s₂ o₁ o₂ l₁ l₂ (fxp fr x.H) (fyp fr x.H (x.n * x.n))
    (fzt fr x.H (x.n * x.n)) (fex fr x.H (x.n * x.n)) (fex fr x.H (x.n * x.n))
    (fcn fr x.H (x.n * x.n))

/-- The contribution of round `t` at output `o`. -/
def fnG (x : FlBInst) (fr t o : ℕ) : ℤ :=
  if t / 8 < x.u₁ ∧ t / 4 % 2 < x.u₂ then
    (countAt (fnCInst x fr (t / 8) (t / 4 % 2) (t / 2 % 2) (t % 2)) (o / x.n) (o % x.n) : ℤ)
  else 0

def fnS (x : FlBInst) (fr m o : ℕ) : ℤ := ∑ t ∈ range m, fnG x fr t o

/-- The memory with the first `m` rounds accumulated onto `μ₇`. -/
def fnAcc (x : FlBInst) (fr : ℕ) (μ₇ : ℕ → ℤ) (m : ℕ) : ℕ → ℤ := fun a =>
  if x.acc ≤ a ∧ a < x.acc + x.n * x.n then μ₇ a + fnS x fr m (a - x.acc) else μ₇ a

/-- The loop invariant: below `ZT` the memory is `fnAcc`. -/
def fnBInv (x : FlBInst) (fr : ℕ) (μ₇ : ℕ → ℤ) (m : ℕ) (μ' : ℕ → ℤ) : Prop :=
  ∀ a < fzt fr x.H (x.n * x.n), μ' a = fnAcc x fr μ₇ m a






theorem fnS_succ (x : FlBInst) (fr m o : ℕ) :
    fnS x fr (m + 1) o = fnS x fr m o + fnG x fr m o := by
  simp [fnS, Finset.sum_range_succ]



/-! ## Locals -/




/-! ## The memory context -/

structure FnB (lim : Limits) (x : FlBInst) (fr : ℕ) (μ μ₇ : ℕ → ℤ) : Prop where
  pre : x.Pre μ fr
  low : ∀ a < fr, (a < x.acc ∨ x.acc + x.n * x.n ≤ a) → μ₇ a = μ a
  accz : ∀ o < x.n * x.n, μ₇ (x.acc + o) = 0
  cell : CellPre lim μ₇ x.H fr (fr + x.H + 1) x.r₁ x.b₁ x.g₁ (fr + x.H + 1 + 3 * x.H) x.r₂ x.b₂
    x.g₂
  segXP : Seg μ₇ (fxp fr x.H) (flPkArr x.s₁ x.s₂ x.X)
  segYP : Seg μ₇ (fyp fr x.H (x.n * x.n)) (flPkArr x.s₁ x.s₂ x.Y)
  segEX : Seg μ₇ (fex fr x.H (x.n * x.n)) (flOnes x.n)

section combo
variable {lim : Limits} {x : FlBInst} {fr : ℕ} {μ μ₇ μ' : ℕ → ℤ}







theorem fnBInv.skip {m : ℕ} (hI : fnBInv x fr μ₇ m μ') (hg : ¬ (m / 8 < x.u₁ ∧ m / 4 % 2 < x.u₂)) :
    fnBInv x fr μ₇ (m + 1) μ' := by
  intro a ha
  rw [hI a ha]
  unfold fnAcc
  have : fnG x fr m (a - x.acc) = 0 := by unfold fnG; rw [if_neg hg]
  simp only [fnS_succ, this, add_zero]


end combo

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


namespace APSPResearch
namespace Modular

open Light Finset

structure FnWords (lim : Limits) (x : FlBInst) : Prop where
  pow : ((2 ^ x.H : ℕ) : ℤ) ≤ lim.word
  st₁ : ((2 * x.g₁ * x.r₁ + 2 * x.r₁ + 2 * x.g₁ + 2 : ℕ) : ℤ) ≤ lim.word
  st₂ : ((2 * x.g₂ * x.r₂ + 2 * x.r₂ + 2 * x.g₂ + 2 : ℕ) : ℤ) ≤ lim.word
  r₁ : ((3 * x.r₁ + 3 * x.g₁ + 3 : ℕ) : ℤ) ≤ lim.word
  r₂ : ((3 * x.r₂ + 3 * x.g₂ + 3 : ℕ) : ℤ) ≤ lim.word
  g : ((4 * x.g₁ * x.g₂ + 8 : ℕ) : ℤ) ≤ lim.word
  n16 : ((16 * x.n : ℕ) : ℤ) ≤ lim.word
  sw : (lim.space : ℤ) ≤ lim.word








end Modular
end APSPResearch

end
end

section

@[expose] public section


/-!
All driver memory lives from the free pointer `F`.  A parameter block of `lbP` cells, then the
read-only arrays (sieve list `lst` with sentinel, `iota`, `zero`), then the mutable region from
`lMut`: arrays `a1m a2 a2m base2` (zeroed by the head together with `zero`), `a1 act braw base1
k12 k123 scr cls1 cls2 cls3` (`n²` cells each), the tables `pr1 (R) mb1 (R²) pr2 (R³) mb2 (R⁴)`,
and on top the two phase output regions `outm`, `outg` (`2 n² + R` cells each).  Everything the phases and procedures write lies at
or above `lMut`; `lFrp` is the free pointer handed to the phases.
-/

namespace APSPResearch
namespace Modular

open Light

namespace FlD

/-- Size of the parameter block. -/
def lbP : ℕ := 48

/-- `m₁ = 2 Q₁`: the sieve bound. -/
def lM1 (n H : ℕ) : ℕ := 2 * flQ n H (flG₁ n)

def lLst (F : ℕ) : ℕ := F + lbP
def lIota (n H F : ℕ) : ℕ := lLst F + lM1 n H + 1
def lZero (n H F : ℕ) : ℕ := lIota n H F + lM1 n H
/-- Start of the mutable region; `a1m a2 a2m base2` follow the zero array and are zeroed with it. -/
def lMut (n H F : ℕ) : ℕ := lZero n H F + n * n
def lA1m (n H F : ℕ) : ℕ := lMut n H F
def lA2 (n H F : ℕ) : ℕ := lA1m n H F + n * n
def lA2m (n H F : ℕ) : ℕ := lA2 n H F + n * n
def lBase2 (n H F : ℕ) : ℕ := lA2m n H F + n * n
def lA1 (n H F : ℕ) : ℕ := lBase2 n H F + n * n
def lAct (n H F : ℕ) : ℕ := lA1 n H F + n * n
def lBraw (n H F : ℕ) : ℕ := lAct n H F + n * n
def lBase1 (n H F : ℕ) : ℕ := lBraw n H F + n * n
def lK12 (n H F : ℕ) : ℕ := lBase1 n H F + n * n
def lK123 (n H F : ℕ) : ℕ := lK12 n H F + n * n
def lScr (n H F : ℕ) : ℕ := lK123 n H F + n * n
def lCls1 (n H F : ℕ) : ℕ := lScr n H F + n * n
def lCls2 (n H F : ℕ) : ℕ := lCls1 n H F + n * n
def lCls3 (n H F : ℕ) : ℕ := lCls2 n H F + n * n
def lPr1 (n H F : ℕ) : ℕ := lCls3 n H F + n * n
def lMb1 (n H F : ℕ) : ℕ := lPr1 n H F + flR n
def lPr2 (n H F : ℕ) : ℕ := lMb1 n H F + flR n * flR n
def lMb2 (n H F : ℕ) : ℕ := lPr2 n H F + flR n * flR n * flR n
/-- The two phase output regions lie on top, so that every phase input lies below them. -/
def lOutm (n H F : ℕ) : ℕ := lMb2 n H F + flR n * flR n * flR n * flR n
def lOutg (n H F : ℕ) : ℕ := lOutm n H F + (2 * (n * n) + flR n)
/-- The free pointer handed to the phases. -/
def lFrp (n H F : ℕ) : ℕ := lOutg n H F + (2 * (n * n) + flR n)

/-- Unfold the layout. -/
macro "lay_unf" : tactic => `(tactic| simp only [lbP, lM1, lLst, lIota, lZero, lMut, lAct, lOutm, lOutg,
  lA1, lA1m, lA2, lA2m, lBraw, lBase1, lBase2, lK12, lK123, lScr, lCls1, lCls2, lCls3, lPr1, lMb1,
  lPr2, lMb2, lFrp])

end FlD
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


namespace APSPResearch
namespace Modular

open Light Finset


/-- The test of the counting loop on the memory `μ`. -/
def CntP (μ : ℕ → ℤ) (act out S ref : ℕ) (α θ Rr : ℤ) (o : ℕ) : Prop :=
  μ (act + o) = 1 ∧ μ (out + o) = Rr ∧ α * μ (S + o) < α * μ (ref + o) + θ + 1

instance (μ : ℕ → ℤ) (act out S ref : ℕ) (α θ Rr : ℤ) (o : ℕ) :
    Decidable (CntP μ act out S ref α θ Rr o) := by unfold CntP; infer_instance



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


namespace APSPResearch
namespace Modular

open Light Finset


def UpdP (μ : ℕ → ℤ) (out S ref : ℕ) (α θ Rr : ℤ) (o : ℕ) : Prop :=
  μ (out + o) = Rr ∧ α * μ (S + o) < α * μ (ref + o) + θ + 1

instance (μ : ℕ → ℤ) (out S ref : ℕ) (α θ Rr : ℤ) (o : ℕ) : Decidable (UpdP μ out S ref α θ Rr o) := by
  unfold UpdP; infer_instance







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


namespace APSPResearch
namespace Modular

open Light

namespace FlD





/-- Locals: `0` `N`, `1` `key`, `2` `k`, `3` `dst`, `4` `o`.  `M[dst+o] := [M[key+o] = k]`. -/
def actBody : Stmt :=
  .for 4 (v 0) (.ite (M (v 1 +' v 4) =' v 2) (.store (v 3 +' v 4) (k 1))
    (.store (v 3 +' v 4) (k 0))) ;; .set 0 (k 0)

theorem act_meets {lim : Limits} {P : Program} {d p : ℕ} (hp : P[p]? = some actBody)
    {μ : ℕ → ℤ} {N key dst : ℕ} {kk : ℤ} (hw : (lim.space : ℤ) ≤ lim.word)
    (hs : key + N ≤ lim.space) (hd : dst + N ≤ lim.space) (hap : key + N ≤ dst ∨ dst + N ≤ key) :
    Meets lim P p d [(N : ℤ), key, kk, dst] μ (40 * N + 10)
      fun _ μ' => μ' = wrote μ dst (fun o => if μ (key + o) = kk then 1 else 0) N := by
  apply Meets.of_body hp
  unfold actBody
  refine Ends.next (N * (30 + 8) + 6) ?_ (by omega)
  refine Ends.forMem (i := 4) (fun j μ' => μ' = wrote μ dst (fun o => if μ (key + o) = kk then 1 else 0) j)
    N 30 wrote_zero.symm ?round ?done ?bound (by omega) (by simp only [Expr.cost]; omega)
  case round =>
    intro j μ' hj hμ'
    subst hμ'
    have e1 : wrote μ dst (fun o => if μ (key + o) = kk then 1 else 0) j (key + j) = μ (key + j) := by
      rw [wrote_rest (by simp only [Outside]; omega)]
    rw [update_frame_setLocal]
    light_if h1 h2 : μ (key + j) = kk using e1, frame, setLocal
    · light_store (dst + j) (1 : ℤ) using e1, frame, setLocal
      refine ⟨rfl, ?_⟩
      rw [← wrote_succ]; simp [h1]
    · light_store (dst + j) (0 : ℤ) using e1, frame, setLocal
      refine ⟨rfl, ?_⟩
      rw [← wrote_succ]; simp [h2]
  case done =>
    intro μ' hμ'
    rw [update_frame_setLocal]
    light_set (0 : ℤ)
    exact hμ'
  case bound =>
    intro j μ' _ _
    simp [Expr.Safe, Expr.val, frame]

/-- Locals: `0` `N`, `1` `key`, `2` `k`, `3` `src`, `4` `dst`, `5` `o`.
`if M[key+o] = k then M[dst+o] := M[src+o]`. -/
def mergeBody : Stmt :=
  .for 5 (v 0) (.ite (M (v 1 +' v 5) =' v 2) (.store (v 4 +' v 5) (M (v 3 +' v 5)))
    (.store (v 4 +' v 5) (M (v 4 +' v 5)))) ;; .set 0 (k 0)

theorem merge_meets {lim : Limits} {P : Program} {d p : ℕ} (hp : P[p]? = some mergeBody)
    {μ : ℕ → ℤ} {N key src dst : ℕ} {kk : ℤ} (hw : (lim.space : ℤ) ≤ lim.word)
    (hs : key + N ≤ lim.space) (hs' : src + N ≤ lim.space) (hd : dst + N ≤ lim.space)
    (hap : key + N ≤ dst ∨ dst + N ≤ key) (hap' : src + N ≤ dst ∨ dst + N ≤ src) :
    Meets lim P p d [(N : ℤ), key, kk, src, dst] μ (50 * N + 10)
      fun _ μ' => μ' = wrote μ dst
        (fun o => if μ (key + o) = kk then μ (src + o) else μ (dst + o)) N := by
  apply Meets.of_body hp
  unfold mergeBody
  refine Ends.next (N * (40 + 8) + 6) ?_ (by omega)
  refine Ends.forMem (i := 5) (fun j μ' => μ' = wrote μ dst
      (fun o => if μ (key + o) = kk then μ (src + o) else μ (dst + o)) j)
    N 40 wrote_zero.symm ?round ?done ?bound (by omega) (by simp only [Expr.cost]; omega)
  case round =>
    intro j μ' hj hμ'
    subst hμ'
    have e1 : wrote μ dst (fun o => if μ (key + o) = kk then μ (src + o) else μ (dst + o)) j
        (key + j) = μ (key + j) := by
      rw [wrote_rest (by simp only [Outside]; omega)]
    have e2 : wrote μ dst (fun o => if μ (key + o) = kk then μ (src + o) else μ (dst + o)) j
        (src + j) = μ (src + j) := by
      rw [wrote_rest (by simp only [Outside]; omega)]
    have e3 : wrote μ dst (fun o => if μ (key + o) = kk then μ (src + o) else μ (dst + o)) j
        (dst + j) = μ (dst + j) := by
      rw [wrote_rest (by simp only [Outside]; omega)]
    rw [update_frame_setLocal]
    light_if h1 h2 : μ (key + j) = kk using e1, e2, e3, frame, setLocal
    · light_store (dst + j) (μ (src + j)) using e1, e2, e3, frame, setLocal
      refine ⟨rfl, ?_⟩
      rw [← wrote_succ]; simp [h1]
    · light_store (dst + j) (μ (dst + j)) using e1, e2, e3, frame, setLocal
      refine ⟨rfl, ?_⟩
      rw [← wrote_succ]; simp [h2]
  case done =>
    intro μ' hμ'
    rw [update_frame_setLocal]
    light_set (0 : ℤ)
    exact hμ'
  case bound =>
    intro j μ' _ _
    simp [Expr.Safe, Expr.val, frame]





end FlD
end Modular
end APSPResearch

end
end

section

@[expose] public section


/-!
Every stage procedure gets the `dPars` and the `dAddr`s as arguments (locals `0 … 42`).
-/

namespace APSPResearch
namespace Modular

open Light

namespace FlD






/-- The sieve list with its sentinel. -/
def sentList (n H : ℕ) : List ℤ :=
  (Sieve.primesBelow (lM1 n H + 1)).map (fun p : ℕ => (p : ℤ)) ++ [((lM1 n H + 1 : ℕ) : ℤ)]

/-- The read-only data every stage needs. -/
structure SetupInv (x : FilterInst) (F : ℕ) (μ : ℕ → ℤ) : Prop where
  lst : Seg μ (lLst F) (sentList x.n x.H)
  iota : Seg μ (lIota x.n x.H F) ((List.range (lM1 x.n x.H)).map (fun i : ℕ => (i : ℤ)))
  zero : Seg μ (lZero x.n x.H F) (List.replicate (x.n * x.n) 0)
  segX : Seg μ x.x x.X
  segY : Seg μ x.y x.Y
  segZ : Seg μ x.z x.Z



end FlD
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
open Light
namespace FlD

/-- Locals: `0` `n`, `1` `t`, `2` `B`.  Returns `flB n`. -/
def logBody : Stmt :=
  .set 1 (k 1) ;; .set 2 (k 0) ;;
  .while (v 1 <' v 0 +' k 1) (.set 1 (v 1 *' k 2) ;; .set 2 (v 2 +' k 1)) ;; .set 0 (v 2)

theorem log_meets {lim : Limits} {P : Program} {d p : ℕ} (hp : P[p]? = some logBody)
    {μ : ℕ → ℤ} {n : ℕ} (hn : 1 ≤ n) (hw : ((2 * n + 2 : ℕ) : ℤ) ≤ lim.word) :
    Meets lim P p d [(n : ℤ)] μ (40 * flB n + 40) fun r μ' => r = (flB n : ℤ) ∧ μ' = μ := by
  refine .of_body hp ?_
  unfold logBody
  obtain ⟨hB1, hB2⟩ := flB_pow hn
  have hBp := flB_pos n
  have hlog : flB n = Nat.log 2 n + 1 := rfl
  have hw' : 2 * (n : ℤ) + 2 ≤ lim.word := by exact_mod_cast hw
  light_set (1 : ℤ)
  light_set (0 : ℤ)
  refine Ends.next (flB n * (7 + 1 + 20) + 8) ?_ (by simp [Expr.cost]; omega)
  refine (Ends.while (fun i σ => σ = ⟨frame [(n : ℤ), 2 ^ i, i], μ⟩) (flB n) (fun _ => 20) ?_ ?_ ?_).mono
    (by simp [Cond.cost, Expr.cost] <;> omega) fun _ h => h
  · simp [setLocal]
  · rintro i σ hi rfl
    have h2 : 2 ^ i ≤ n := by
      have : i ≤ Nat.log 2 n := by omega
      exact Nat.pow_le_of_le_log (by omega) this
    have h2' : (2 : ℤ) ^ i ≤ n := by exact_mod_cast h2
    have hp : (2 ^ (i + 1) : ℕ) ≤ 2 * n := by rw [pow_succ]; omega
    have hp' : (2 : ℤ) ^ (i + 1) ≤ 2 * n := by exact_mod_cast hp
    have hq : (2 : ℤ) ^ i * 2 ≤ 2 * n := by rw [← pow_succ]; exact hp'
    have hpos : (0 : ℤ) < 2 ^ i := by positivity
    have hin : (i : ℤ) + 1 ≤ n := by have := flB_le hn; omega
    refine ⟨?_, ?_, ?_⟩
    · simp [Cond.Safe, Expr.Safe, Expr.val, frame, Op.eval, abs_le]; push_cast; omega
    · simp [Cond.Holds, Expr.val, frame, Op.eval]; omega
    · light_set ((2 : ℤ) ^ (i + 1)) using frame, setLocal, pow_succ
      light_set ((i + 1 : ℕ) : ℤ) using frame, setLocal
      simp [setLocal, pow_succ]
  · rintro σ rfl
    have h2 : n < 2 ^ flB n := hB2
    have h2' : (n : ℤ) < (2 : ℤ) ^ flB n := by exact_mod_cast h2
    have hp : (2 ^ flB n : ℕ) ≤ 2 * n := by
      have : 2 ^ (flB n - 1) ≤ n := hB1
      rw [show flB n = (flB n - 1) + 1 by omega, pow_succ]; omega
    have hp' : (2 : ℤ) ^ flB n ≤ 2 * n := by exact_mod_cast hp
    refine ⟨?_, ?_, ?_⟩
    · simp [Cond.Safe, Expr.Safe, Expr.val, frame, Op.eval, abs_le]; push_cast; omega
    · simp [Cond.Holds, Expr.val, frame, Op.eval]; omega
    · light_set (flB n : ℤ) using frame
      simp [frame]

/-- Locals: `0` `a`, `1` `b`, `2` `q`.  Returns `a / b` (`b ≥ 1`). -/
def divBody : Stmt :=
  .set 2 (k 0) ;; .while ((v 2 +' k 1) *' v 1 <' v 0 +' k 1) (.set 2 (v 2 +' k 1)) ;; .set 0 (v 2)

theorem div_meets {lim : Limits} {P : Program} {d p : ℕ} (hp : P[p]? = some divBody)
    {μ : ℕ → ℤ} {a b : ℕ} (hb : 1 ≤ b) (hw : ((a + b + 2 : ℕ) : ℤ) ≤ lim.word) :
    Meets lim P p d [(a : ℤ), b] μ (30 * (a / b) + 40) fun r μ' => r = ((a / b : ℕ) : ℤ) ∧ μ' = μ := by
  refine .of_body hp ?_
  unfold divBody
  have hw' : (a : ℤ) + b + 2 ≤ lim.word := by exact_mod_cast hw
  have hlt : ∀ i, i < a / b → (i + 1) * b ≤ a := fun i hi => (Nat.le_div_iff_mul_le hb).1 hi
  have hend1 : a < (a / b + 1) * b := by
    nlinarith [Nat.div_add_mod a b, Nat.mod_lt a hb]
  have hend2 : (a / b + 1) * b ≤ a + b := by nlinarith [Nat.div_mul_le_self a b]
  have hqa : a / b ≤ a := Nat.div_le_self a b
  generalize a / b = q at *
  light_set (0 : ℤ)
  refine Ends.next (q * (9 + 1 + 20) + 10) ?_ (by simp [Expr.cost]; omega)
  refine (Ends.while (fun i σ => σ = ⟨frame [(a : ℤ), b, i], μ⟩) q (fun _ => 20) ?_ ?_ ?_).mono
    (by simp [Cond.cost, Expr.cost] <;> omega) fun _ h => h
  · simp [setLocal]
  · rintro i σ hi rfl
    have h1 : (i + 1) * b ≤ a := hlt i hi
    have h1' : ((i : ℤ) + 1) * b ≤ a := by exact_mod_cast h1
    have hia : (i : ℤ) + 1 ≤ a := by
      have : i + 1 ≤ a := le_trans (Nat.le_mul_of_pos_right _ hb) h1
      exact_mod_cast this
    have e1 : |(i : ℤ) + 1| = i + 1 := abs_of_nonneg (by positivity)
    have : (0 : ℤ) ≤ ((i : ℤ) + 1) * b := by positivity
    refine ⟨?_, ?_, ?_⟩
    · simp [Cond.Safe, Expr.Safe, Expr.val, frame, Op.eval, abs_le, abs_mul, e1]
      omega
    · simp [Cond.Holds, Expr.val, frame, Op.eval]; omega
    · light_set ((i + 1 : ℕ) : ℤ) using frame, setLocal
      simp [setLocal]
  · rintro σ rfl
    have h1' : (a : ℤ) < ((q : ℤ) + 1) * b := by exact_mod_cast hend1
    have h2' : ((q : ℤ) + 1) * b ≤ a + b := by exact_mod_cast hend2
    have : (0 : ℤ) ≤ ((q : ℤ) + 1) * b := by positivity
    have hq : (q : ℤ) ≤ a := by exact_mod_cast hqa
    have e1 : |(q : ℤ) + 1| = q + 1 := abs_of_nonneg (by positivity)
    refine ⟨?_, ?_, ?_⟩
    · simp [Cond.Safe, Expr.Safe, Expr.val, frame, Op.eval, abs_le, abs_mul, e1]
      omega
    · simp [Cond.Holds, Expr.val, frame, Op.eval]; omega
    · light_set (q : ℤ) using frame
      simp [frame]

/-- Locals: `0` `e`, `1` `g`, `2` `i`.  Returns `2 ^ e`. -/
def powBody : Stmt :=
  .set 1 (k 1) ;; .set 2 (k 0) ;;
  .while (v 2 <' v 0) (.set 1 (v 1 *' k 2) ;; .set 2 (v 2 +' k 1)) ;; .set 0 (v 1)

theorem pow_meets {lim : Limits} {P : Program} {d p : ℕ} (hp : P[p]? = some powBody)
    {μ : ℕ → ℤ} {e : ℕ} (hw : ((2 ^ e + e + 2 : ℕ) : ℤ) ≤ lim.word) :
    Meets lim P p d [(e : ℤ)] μ (40 * e + 40) fun r μ' => r = ((2 ^ e : ℕ) : ℤ) ∧ μ' = μ := by
  refine .of_body hp ?_
  unfold powBody
  have hw' : (2 : ℤ) ^ e + e + 2 ≤ lim.word := by exact_mod_cast hw
  have hee : (e : ℤ) < 2 ^ e := by exact_mod_cast Nat.lt_two_pow_self
  light_set (1 : ℤ)
  light_set (0 : ℤ)
  refine Ends.next (e * (7 + 1 + 20) + 8) ?_ (by simp [Expr.cost]; omega)
  refine (Ends.while (fun i σ => σ = ⟨frame [(e : ℤ), 2 ^ i, i], μ⟩) e (fun _ => 20) ?_ ?_ ?_).mono
    (by simp [Cond.cost, Expr.cost] <;> omega) fun _ h => h
  · simp [setLocal]
  · rintro i σ hi rfl
    have hp : (2 : ℤ) ^ (i + 1) ≤ 2 ^ e := pow_le_pow_right₀ (by norm_num) hi
    have hq : (2 : ℤ) ^ i * 2 ≤ 2 ^ e := by rw [← pow_succ]; exact hp
    have hpos : (0 : ℤ) < 2 ^ i := by positivity
    refine ⟨?_, ?_, ?_⟩
    · simp [Cond.Safe, Expr.Safe, Expr.val, frame, Op.eval, abs_le] <;> omega
    · simp [Cond.Holds, Expr.val, frame, Op.eval]; omega
    · light_set ((2 : ℤ) ^ (i + 1)) using frame, setLocal, pow_succ
      light_set ((i + 1 : ℕ) : ℤ) using frame, setLocal
      simp [setLocal, pow_succ]
  · rintro σ rfl
    have hpos : (0 : ℤ) < 2 ^ e := by positivity
    refine ⟨?_, ?_, ?_⟩
    · simp [Cond.Safe, Expr.Safe, Expr.val, frame, Op.eval, abs_le] <;> omega
    · simp [Cond.Holds, Expr.val, frame, Op.eval]
    · light_set ((2 ^ e : ℕ) : ℤ) using frame
      simp [frame]

end FlD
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
# R4 driver: the shift stage (native)

`shift(n, U, ab, bc, ac, dst)` writes the three `n²` arrays of the listing problem at `dst`:
`X_{ik} = AC_{ik} + U`, `Y_{kj} = BC_{jk} + U` (transposed), `Z_{ij} = 2U - AB_{ij}`, and returns
`H = log₂(4U) + 1`, so that all entries lie in `[0, 2^H)` and `X_{ac} + Y_{cb} = Z_{ab}` iff
`AB_{ab} + BC_{bc} + AC_{ac} = 0`.
-/

namespace APSPResearch
namespace Modular

open Light

/-- The shifted arrays, as one function on `[0, 3n²)`. -/
def shiftF (n U : ℕ) (AB BC AC : List ℤ) (e : ℕ) : ℤ :=
  if e < n * n then AC.getD e 0 + U
  else if e < 2 * (n * n) then BC.getD ((e - n * n) % n * n + (e - n * n) / n) 0 + U
  else 2 * U - AB.getD (e - 2 * (n * n)) 0

/-- Locals: 0 n, 1 U, 2 ab, 3 bc, 4 ac, 5 dst, 6 fr, 7 n², 8 counter, 9 Y base, 10 row, 11 column,
12 row base, 13 Z base. -/
def shiftBody : Stmt :=
  .set 7 (v 0 *' v 0) ;;
  pass 8 (v 7) (v 5) (M (v 4 +' v 8) +' v 1) ;;
  .set 9 (v 5 +' v 7) ;;
  Stmt.for 10 (v 0) (.set 12 (v 9 +' v 10 *' v 0) ;;
    pass 11 (v 0) (v 12) (M (v 3 +' v 11 *' v 0 +' v 10) +' v 1)) ;;
  .set 13 (v 9 +' v 7) ;;
  pass 8 (v 7) (v 13) (v 1 +' v 1 -' M (v 2 +' v 8)) ;;
  .set 0 (k 0)

structure ShiftPre (lim : Limits) (μ : ℕ → ℤ) (n U ab bc ac dst : ℕ) (AB BC AC : List ℤ) :
    Prop where
  n_pos : 1 ≤ n
  U_pos : 1 ≤ U
  lenAB : AB.length = n * n
  lenBC : BC.length = n * n
  lenAC : AC.length = n * n
  segAB : Seg μ ab AB
  segBC : Seg μ bc BC
  segAC : Seg μ ac AC
  leAB : ThreeSumApsp.AbsLe AB U
  leBC : ThreeSumApsp.AbsLe BC U
  leAC : ThreeSumApsp.AbsLe AC U
  belowAB : ab + n * n ≤ dst
  belowBC : bc + n * n ≤ dst
  belowAC : ac + n * n ≤ dst
  room : dst + 3 * (n * n) ≤ lim.space
  word : ((8 * U + 8 : ℕ) : ℤ) ≤ lim.word
  space_word : (lim.space : ℤ) ≤ lim.word

def shiftTime (n : ℕ) : ℕ := 100 * (n * n) + 100 * n + 100

/-! ## The number of bits -/

/-- `bits(W)`: the least `H` with `W < 2^H`, i.e. `log₂ W + 1` for `W ≥ 1`.  Locals: 0 W, 1 H,
2 power. -/
def bitsBody : Stmt :=
  .set 1 (k 0) ;; .set 2 (k 1) ;;
  .while (v 2 ≤' v 0) (.set 2 (v 2 +' v 2) ;; .set 1 (v 1 +' k 1)) ;;
  .set 0 (v 1)

def bitsTime (W : ℕ) : ℕ := 20 * (Nat.log 2 W + 1) + 20

theorem bits_meets {lim : Limits} {P : Program} {d p : ℕ} {μ : ℕ → ℤ} {W : ℕ}
    (hP : P[p]? = some bitsBody) (hW : 1 ≤ W) (hw : ((2 * W + 2 : ℕ) : ℤ) ≤ lim.word) :
    Meets lim P p d [(W : ℤ)] μ (bitsTime W)
      fun res μ' => res = ((Nat.log 2 W + 1 : ℕ) : ℤ) ∧ μ' = μ := by
  apply Meets.of_body hP
  push_cast at hw
  have hc : ∀ i, 2 ^ i ≤ W ↔ i < Nat.log 2 W + 1 := fun i => by
    constructor
    · intro h
      by_contra h'
      have h1 := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) W
      have h2 : 2 ^ (Nat.log 2 W + 1) ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    · intro h
      exact le_trans (Nat.pow_le_pow_right (by norm_num) (by omega))
        (Nat.pow_log_le_self 2 (by omega))
  unfold bitsBody bitsTime
  light_set (0 : ℤ)
  light_set (1 : ℤ)
  refine Ends.next ((Nat.log 2 W + 1) * (((v 2 ≤' v 0).cost) + 1 + 8) + ((v 2 ≤' v 0).cost + 1))
    (Ends.whileConst (fun i σ => σ = ⟨frame [(W : ℤ), (i : ℤ), ((2 ^ i : ℕ) : ℤ)], μ⟩)
      (Nat.log 2 W + 1) 8 (by simp [setLocal]) ?_ ?_ (by simp)) ?_
  · rintro i _ hi rfl
    have h1 := (hc i).mpr hi
    have h2 : i < 2 ^ i := Nat.lt_two_pow_self
    have h3 : ((2 ^ i : ℕ) : ℤ) ≤ W := by exact_mod_cast h1
    have h4 : (i : ℤ) < W := by
      have : i < W := lt_of_lt_of_le h2 h1
      exact_mod_cast this
    have h5 : (0 : ℤ) ≤ ((2 ^ i : ℕ) : ℤ) := by positivity
    have h5' : (0 : ℤ) ≤ (2 : ℤ) ^ i := by positivity
    have h3' : (2 : ℤ) ^ i ≤ W := by exact_mod_cast h1
    refine ⟨by simp [abs_le]; refine ⟨by omega, by omega, by omega⟩, by simp; exact_mod_cast h1, ?_⟩
    light_set (((2 ^ (i + 1) : ℕ) : ℤ)) using pow_succ
    light_set (((i + 1 : ℕ) : ℤ))
    simp [setLocal]
  · rintro _ rfl
    have h1 := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) W
    refine ⟨by simp [abs_le]; refine ⟨by omega, by omega, by omega⟩, by simp; exact_mod_cast h1, ?_⟩
    light_set (((Nat.log 2 W + 1 : ℕ) : ℤ))
    simp [setLocal]
  · light_time [Cond.le]

theorem absLe_getD {L : List ℤ} {U : ℕ} (h : ThreeSumApsp.AbsLe L U) (i : ℕ) :
    -(U : ℤ) ≤ L.getD i 0 ∧ L.getD i 0 ≤ U := by
  by_cases hi : i < L.length
  · rw [List.getD_eq_getElem _ _ hi]
    exact abs_le.mp (h _ (List.getElem_mem hi))
  · rw [List.getD_eq_default _ _ (by omega)]; omega

end Modular
end APSPResearch

namespace APSPResearch
namespace Modular

open Light

theorem shift_meets {lim : Limits} {P : Program} {d p : ℕ} {μ : ℕ → ℤ}
    {n U ab bc ac dst fr : ℕ} {AB BC AC : List ℤ} (hP : P[p]? = some shiftBody)
    (h : ShiftPre lim μ n U ab bc ac dst AB BC AC) :
    Meets lim P p d [(n : ℤ), U, ab, bc, ac, dst, fr] μ (shiftTime n)
      fun _ μ' => μ' = wrote μ dst (shiftF n U AB BC AC) (3 * (n * n)) := by
  apply Meets.of_body hP
  have hroom := h.room
  have hsw := h.space_word
  have hw := h.word
  push_cast at hw
  have hn := h.n_pos
  have hU := h.U_pos
  have hAB := absLe_getD h.leAB
  have hBC := absLe_getD h.leBC
  have hAC := absLe_getD h.leAC
  have hbAB := h.belowAB
  have hbBC := h.belowBC
  have hbAC := h.belowAC
  set nn := n * n with hnn
  have hn1 : n ≤ nn := Nat.le_mul_of_pos_left _ hn
  set F := shiftF n U AB BC AC with hF
  unfold shiftBody shiftTime
  light_set ((nn : ℕ) : ℤ)
  have rdAC : ∀ j < nn, ∀ m ≤ 3 * nn, wrote μ dst F m (ac + j) = AC.getD j 0 := by
    intro j hj m hm
    rw [wrote_rest (by omega), Seg.getD h.segAC (by rw [h.lenAC]; omega)]
  refine Ends.next (nn * ((M (v 4 +' v 8) +' v 1).cost + 12) + 6)
    (Ends.pass (c := 8) (x := 7) (y := 5) (n := nn) (dst := dst) F ?_ ?_ hsw (by omega)
      (by simp [setLocal]) (by simp [setLocal]) (hT := le_rfl)) (by simp only [Expr.cost]; omega)
  · intro j hj
    have hr := rdAC j hj j (by omega)
    have hv : F j = AC.getD j 0 + U := by
      simp only [hF, shiftF]; rw [if_pos (show j < n * n by omega)]
    have e : ((ac : ℤ) + (j : ℤ)).toNat = ac + j := by omega
    have hA := hAC j
    simp only [Expr.Safe, Expr.val, Op.eval, Function.update_apply, frame, setLocal,
      Limits.Addr, abs_le]
    have hA' : -(U : ℤ) ≤ AC[j]?.getD 0 ∧ AC[j]?.getD 0 ≤ U := by
      simpa [List.getD_eq_getElem?_getD] using hA
    simp [e, hr, hv]
    omega
  rw [update_frame_setLocal]
  light_set (((dst + nn : ℕ) : ℤ))
  have hkn : ∀ k < n, ∀ j < n, k * n + j < nn := by
    intro k hk j hj
    have : (k + 1) * n ≤ n * n := Nat.mul_le_mul_right _ hk
    rw [Nat.add_mul] at this; omega
  have hFY : ∀ k < n, ∀ j < n, F (nn + (k * n + j)) = BC.getD (j * n + k) 0 + U := by
    intro k hk j hj
    have h1 := hkn k hk j hj
    simp only [hF, shiftF]
    rw [if_neg (by omega), if_pos (by omega), show nn + (k * n + j) - n * n = k * n + j by omega,
      show (k * n + j) % n = j by rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hj],
      show (k * n + j) / n = k by
        rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hj, Nat.add_zero]]
  have hT2 : n * ((v 0).cost + (30 * n + 30) + 7) + (v 0).cost + 5 = 30 * nn + 38 * n + 6 := by
    simp only [Expr.cost]; rw [hnn]; ring
  refine Ends.next (n * ((v 0).cost + (30 * n + 30) + 7) + (v 0).cost + 5)
    (Ends.forScratch [12, 11] (fun k μ' => μ' = wrote μ dst F (nn + k * n)) n (30 * n + 30)
      (by simp) ?_ ?_ ?_ (by simp) (by simp) (by omega) le_rfl) (by rw [hT2]; simp only [Expr.cost]; omega)
  · rintro k loc' μ' hk rfl
    have hkn' : (k + 1) * n ≤ nn := Nat.mul_le_mul_right _ hk
    have hkn'' : k * n + n ≤ nn := by rw [Nat.add_mul, Nat.one_mul] at hkn'; exact hkn'
    light_set (((dst + (nn + k * n)) : ℕ) : ℤ)
    refine Ends.pass (c := 11) (x := 0) (y := 12) (n := n) (dst := dst + (nn + k * n))
      (fun j => F (nn + k * n + j)) ?_ ?_ hsw (by omega) (by simp [setLocal]) (by simp [setLocal])
      (hT := by simp only [Expr.cost]; omega)
    · intro j hj
      rw [wrote_append]
      have hjk := hkn k hk j hj
      have hjn : j * n + k < nn := by
        have := hkn j hj k hk; linarith [Nat.mul_comm j n]
      have hr : wrote μ dst F (nn + k * n + j) (bc + j * n + k) = BC.getD (j * n + k) 0 := by
        rw [wrote_rest (by omega), show bc + j * n + k = bc + (j * n + k) by ring,
          Seg.getD h.segBC (by rw [h.lenBC]; omega)]
      have hv : F (nn + k * n + j) = BC.getD (j * n + k) 0 + U := by
        rw [show nn + k * n + j = nn + (k * n + j) by ring]; exact hFY k hk j hj
      have hB := hBC (j * n + k)
      have hB' : -(U : ℤ) ≤ BC[j * n + k]?.getD 0 ∧ BC[j * n + k]?.getD 0 ≤ U := by
        simpa [List.getD_eq_getElem?_getD] using hB
      have e : ((bc : ℤ) + (j : ℤ) * (n : ℤ) + (k : ℤ)).toNat = bc + j * n + k := by
        have : ((bc : ℤ) + (j : ℤ) * (n : ℤ) + (k : ℤ)) = ((bc + j * n + k : ℕ) : ℤ) := by push_cast; ring
        rw [this, Int.toNat_natCast]
      have hjn' : ((j : ℤ) * n) ≤ nn := by
        have : j * n ≤ nn := by omega
        exact_mod_cast this
      have hjn0 : (0 : ℤ) ≤ (j : ℤ) * n := by positivity
      simp only [Expr.Safe, Expr.val, Op.eval, Function.update_apply, frame, setLocal,
        Limits.Addr, abs_le]
      have hjnk : (j : ℤ) * n + k < (nn : ℤ) := by exact_mod_cast hjn
      simp [e, hr, hv]
      omega
    · show wrote (wrote μ dst F (nn + k * n)) (dst + (nn + k * n)) (fun j => F (nn + k * n + j)) n =
        wrote μ dst F (nn + (k + 1) * n)
      rw [wrote_append, Nat.add_mul, Nat.one_mul, Nat.add_assoc]
  · rintro loc' μ' rfl
    have e2 : nn + n * n = 2 * nn := by rw [hnn]; ring
    rw [e2]
    have hv0 : (v 0).cost = 1 := rfl
    have hsq : n ^ 2 = nn := by rw [hnn]; ring
    have hmul : n * (1 + (30 * n + 30) + 7) = 30 * nn + 38 * n := by rw [hnn]; ring
    simp only [hv0, hmul] at *
    light_set (((dst + 2 * nn : ℕ) : ℤ))
    have rdAB : ∀ j < nn, wrote (wrote μ dst F (2 * nn)) (dst + 2 * nn) (fun j => F (2 * nn + j)) j
        (ab + j) = AB.getD j 0 := by
      intro j hj
      rw [wrote_append, wrote_rest (by omega), Seg.getD h.segAB (by rw [h.lenAB]; omega)]
    refine Ends.next (nn * ((v 1 +' v 1 -' M (v 2 +' v 8)).cost + 12) + 6)
      (Ends.pass (c := 8) (x := 7) (y := 13) (n := nn) (dst := dst + 2 * nn)
        (fun j => F (2 * nn + j)) ?_ ?_ hsw (by omega) (by simp [setLocal]) (by simp [setLocal])
        (hT := le_rfl)) (by simp only [Expr.cost]; omega)
    · intro j hj
      have hr := rdAB j hj
      have hv : F (2 * nn + j) = 2 * U - AB.getD j 0 := by
        simp only [hF, shiftF]
        rw [if_neg (by omega), if_neg (by omega), show 2 * nn + j - 2 * (n * n) = j by omega]
      have e : ((ab : ℤ) + (j : ℤ)).toNat = ab + j := by omega
      have hA := hAB j
      have hA' : -(U : ℤ) ≤ AB[j]?.getD 0 ∧ AB[j]?.getD 0 ≤ U := by
        simpa [List.getD_eq_getElem?_getD] using hA
      simp only [Expr.Safe, Expr.val, Op.eval, Function.update_apply, frame, setLocal,
        Limits.Addr, abs_le]
      simp [e, hr, hv]
      omega
    · rw [update_frame_setLocal, wrote_append]
      light_set (0 : ℤ)
      rw [show 2 * nn + nn = 3 * (n * n) by rw [hnn]; ring]
  · intro k loc' μ' hk _
    simp [setLocal]

/-! ## The shifted cells -/

theorem shiftF_X {n U : ℕ} {AB BC AC : List ℤ} {i k : ℕ} (hi : i < n) (hk : k < n) :
    shiftF n U AB BC AC (i * n + k) = AC.getD (i * n + k) 0 + U := by
  have : i * n + k < n * n := by
    have : (i + 1) * n ≤ n * n := Nat.mul_le_mul_right _ hi
    rw [Nat.add_mul] at this; omega
  simp only [shiftF]; rw [if_pos this]

theorem shiftF_Y {n U : ℕ} {AB BC AC : List ℤ} {k j : ℕ} (hk : k < n) (hj : j < n) :
    shiftF n U AB BC AC (n * n + (k * n + j)) = BC.getD (j * n + k) 0 + U := by
  have h1 : k * n + j < n * n := by
    have : (k + 1) * n ≤ n * n := Nat.mul_le_mul_right _ hk
    rw [Nat.add_mul] at this; omega
  simp only [shiftF]
  rw [if_neg (by omega), if_pos (by omega), show n * n + (k * n + j) - n * n = k * n + j by omega,
    show (k * n + j) % n = j by rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hj],
    show (k * n + j) / n = k by
      rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hj, Nat.add_zero]]

theorem shiftF_Z {n U : ℕ} {AB BC AC : List ℤ} {i j : ℕ} (hi : i < n) (hj : j < n) :
    shiftF n U AB BC AC (2 * (n * n) + (i * n + j)) = 2 * U - AB.getD (i * n + j) 0 := by
  simp only [shiftF]
  rw [if_neg (by omega), if_neg (by omega), show 2 * (n * n) + (i * n + j) - 2 * (n * n) = i * n + j
    by omega]

/-- The listing condition is the triangle condition. -/
theorem shift_equiv {n U : ℕ} {AB BC AC : List ℤ} {i j k : ℕ} (hi : i < n) (hj : j < n)
    (hk : k < n) :
    shiftF n U AB BC AC (i * n + k) + shiftF n U AB BC AC (n * n + (k * n + j)) =
      shiftF n U AB BC AC (2 * (n * n) + (i * n + j)) ↔
    AB.getD (i * n + j) 0 + BC.getD (j * n + k) 0 + AC.getD (i * n + k) 0 = 0 := by
  rw [shiftF_X hi hk, shiftF_Y hk hj, shiftF_Z hi hj]
  constructor <;> intro h <;> linarith

/-- All shifted entries lie in `[0, 2^H)` for `H = log₂(4U) + 1`. -/
theorem shiftF_range {n U : ℕ} {AB BC AC : List ℤ} (hAB : ThreeSumApsp.AbsLe AB U)
    (hBC : ThreeSumApsp.AbsLe BC U) (hAC : ThreeSumApsp.AbsLe AC U) (e : ℕ) :
    0 ≤ shiftF n U AB BC AC e ∧ shiftF n U AB BC AC e < ((2 ^ (Nat.log 2 (4 * U) + 1) : ℕ) : ℤ) := by
  have hlt : 4 * U < 2 ^ (Nat.log 2 (4 * U) + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
  have hlt' : (4 * U : ℤ) < ((2 ^ (Nat.log 2 (4 * U) + 1) : ℕ) : ℤ) := by exact_mod_cast hlt
  have a1 := absLe_getD hAB
  have a2 := absLe_getD hBC
  have a3 := absLe_getD hAC
  unfold shiftF
  split_ifs
  · have := a3 e; constructor <;> linarith
  · have := a2 ((e - n * n) % n * n + (e - n * n) / n); constructor <;> linarith
  · have := a1 (e - 2 * (n * n)); constructor <;> linarith

end Modular
end APSPResearch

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
# Shared-Rows Outer Reduction: Light-RAM Primitives

Small, self-contained Light-RAM procedures and their Hoare (`Meets`) specifications:
1. `srFillBody` : fill an array of length `N` with a constant `val`.
2. `srScanLeBody` : count elements `≤ bound` in a sorted array.
3. `srModArrBody` : map `o ↦ (mem[src+o] + add) % M + sh` via upstream `emodBody`.
4. `srMinUpdBody` : pointwise `mn[o] := min(mn[o], src[o])`.
5. `srCountCovBody` : count active outputs covered by a candidate prime's count array.
6. `srBestIdxBody` : pick the candidate prime covering the most active outputs.
7. `srCoverBody` : mark newly covered outputs inactive and record their class index.
-/

namespace APSPResearch
namespace Modular

open Light Finset

/-! ## 1. `srFillBody` -/

/-- `fill(N, dst, val)`: sets `mem[dst + o] := val` for `o < N`.
Locals: 0 N, 1 dst, 2 val, 3 o. -/
def srFillBody : Stmt :=
  .for 3 (v 0) (.store (v 1 +' v 3) (v 2)) ;; .set 0 (k 0)

def srFillT (N : ℕ) : ℕ := 30 * N + 20

theorem srFill_meets {lim : Limits} {P : Program} {d p : ℕ} (hp : P[p]? = some srFillBody)
    {μ : ℕ → ℤ} {N dst : ℕ} {val : ℤ}
    (hsw : (lim.space : ℤ) ≤ lim.word) (hd : dst + N ≤ lim.space) (hval : |val| ≤ lim.word) :
    Meets lim P p d [(N : ℤ), dst, val] μ (srFillT N)
      fun _ μ' => μ' = wrote μ dst (fun _ => val) N := by
  apply Meets.of_body hp
  unfold srFillBody srFillT
  refine Ends.next (N * (20 + 8) + 6) ?_ (by omega)
  refine Ends.forMem (i := 3) (fun j μ' => μ' = wrote μ dst (fun _ => val) j) N 20
    wrote_zero.symm ?round ?done ?bound (by omega) (by simp only [Expr.cost]; omega)
  case round =>
    rintro j μ' hj rfl
    rw [update_frame_setLocal]
    have h2 : -lim.word ≤ val ∧ val ≤ lim.word := abs_le.mp hval
    light_store (dst + j) val using frame, setLocal
    exact ⟨rfl, wrote_succ⟩
  case done =>
    rintro μ' rfl
    rw [update_frame_setLocal]
    light_set (0 : ℤ)
    rfl
  case bound =>
    intro j μ' _ _; simp [Expr.Safe, Expr.val, frame]

/-! ## 2. `srScanLeBody` -/

/-- `scanLe(arr, len, bnd)`: returns the first `k0 ≤ len` with `k0 = len ∨ mem[arr + k0] > bnd`.
Locals: 0 arr, 1 len, 2 bnd, 3 i, 4 go. -/
def srScanLeBody : Stmt :=
  .set 3 (k 0) ;; .set 4 (k 1) ;;
  .while (v 4 =' k 1) (
    .ite (v 3 <' v 1) (
      .ite (M (v 0 +' v 3) ≤' v 2) (.set 3 (v 3 +' k 1)) (.set 4 (k 0))
    ) (.set 4 (k 0))) ;;
  .set 0 (v 3)

def srScanLeT (len : ℕ) : ℕ := 50 * len + 80

theorem srScanLe_meets {lim : Limits} {P : Program} {d p : ℕ} (hp : P[p]? = some srScanLeBody)
    {μ : ℕ → ℤ} {arr len k0 : ℕ} {bnd : ℤ}
    (hsw : (lim.space : ℤ) ≤ lim.word) (hw1 : (1 : ℤ) ≤ lim.word)
    (hbnd : |bnd| + 1 ≤ lim.word) (ha : arr + len ≤ lim.space)
    (hk0 : k0 ≤ len)
    (hlt : ∀ i < k0, μ (arr + i) ≤ bnd)
    (hge : k0 < len → bnd < μ (arr + k0)) :
    Meets lim P p d [(arr : ℤ), len, bnd] μ (srScanLeT len)
      fun r μ' => r = (k0 : ℤ) ∧ μ' = μ := by
  apply Meets.of_body hp
  unfold srScanLeBody srScanLeT
  light_set (0 : ℤ)
  light_set (1 : ℤ)
  let I : ℕ → State → Prop := fun j σ =>
    if j ≤ k0 then σ = ⟨frame [(arr : ℤ), len, bnd, j, 1], μ⟩
    else σ = ⟨frame [(arr : ℤ), len, bnd, k0, 0], μ⟩
  refine Ends.next ((k0 + 1) * (4 + 1 + 40) + (4 + 1))
    ((Ends.while I (k0 + 1) (fun _ => 40) ?start ?round ?done).mono
      (by simp [Cond.cost, Expr.cost]; omega) fun _ h => h)
    (by simp [Expr.cost]; omega)
  case start =>
    simp [I, setLocal]
  case round =>
    intro j σ hj hσ
    have hjk : j ≤ k0 := by omega
    simp only [I, hjk, ↓reduceIte] at hσ
    subst hσ
    refine ⟨by simp [Cond.Safe, Expr.Safe]; exact hw1, by simp [Cond.Holds, Expr.val, frame], ?_⟩
    light_if hlt1 hge1 : (j : ℤ) < (len : ℤ) using frame
    · have hjlen : j < len := by omega
      have e1 : μ ((arr : ℤ) + j).toNat = μ (arr + j) := by rw [show ((arr : ℤ) + j).toNat = arr + j by omega]
      have hb1 : -lim.word ≤ bnd + 1 ∧ bnd + 1 ≤ lim.word := by
        have := abs_le.mp (show |bnd| ≤ lim.word - 1 by omega); constructor <;> omega
      light_if hle2 hgt2 : μ (arr + j) ≤ bnd using frame, e1, hsw, ha, hjlen, hb1.1, hb1.2
      · have hlt_k0 : j < k0 := by
          by_contra h
          have heq : j = k0 := by omega
          subst heq; have := hge hjlen; omega
        light_set ((j + 1 : ℕ) : ℤ) using frame, setLocal
        simp only [I, show j + 1 ≤ k0 by omega, ↓reduceIte, setLocal]
      · have heq : j = k0 := by
          by_contra h
          have := hlt j (by omega); omega
        subst heq
        light_set (0 : ℤ) using frame, setLocal
        simp only [I, show ¬ (j + 1 ≤ j) by omega, ↓reduceIte, setLocal]
    · have heq : j = k0 := by omega
      subst heq
      light_set (0 : ℤ) using frame, setLocal
      simp only [I, show ¬ (j + 1 ≤ j) by omega, ↓reduceIte, setLocal]
  case done =>
    intro σ hσ
    have hnot : ¬ (k0 + 1 ≤ k0) := by omega
    simp only [I, hnot, ↓reduceIte] at hσ
    subst hσ
    refine ⟨by simp [Cond.Safe, Expr.Safe]; omega,
      by simp [Cond.Holds, Expr.val, frame], ?_⟩
    light_set (k0 : ℤ) using frame
    exact ⟨rfl, rfl⟩

/-! ## 3. `srModArrBody` -/

/-- `modArr(N, src, add, M, sh, dst, fr)`:
for `o < N`, sets `mem[dst + o] := ((mem[src + o] + add) % M) + sh`.
Locals: 0 N, 1 src, 2 add, 3 M, 4 sh, 5 dst, 6 fr, 7 o, 8 r. -/
def srModArrBody (pEmod : ℕ) : Stmt :=
  .for 7 (v 0) (
    .call pEmod [M (v 1 +' v 7) +' v 2, v 3, v 6] 8 ;;
    .store (v 5 +' v 7) (v 8 +' v 4)) ;;
  .set 0 (k 0)

def srModArrT (N V M : ℕ) : ℕ := N * (emodTime V M + 40) + 30

theorem srModArr_meets {lim : Limits} {P : Program} {d p pEmod : ℕ}
    (hp : P[p]? = some (srModArrBody pEmod)) (he : P[pEmod]? = some emodBody)
    {μ : ℕ → ℤ} {N src dst M V fr : ℕ} {add sh : ℤ}
    (hE : Emod.Pre lim M V fr)
    (hsrc : src + N ≤ dst) (hdst : dst + N ≤ fr)
    (hval : ∀ o < N, |μ (src + o) + add| ≤ (V : ℤ))
    (hsh : |(M : ℤ) + sh| ≤ lim.word ∧ |sh| ≤ lim.word)
    (hd : d < lim.depth) :
    Meets lim P p d [(N : ℤ), src, add, M, sh, dst, fr] μ (srModArrT N V M)
      fun _ μ' =>
        Seg μ' dst ((List.range N).map fun o => (μ (src + o) + add) % (M : ℤ) + sh) ∧
        KeptBut μ μ' fr dst N := by
  apply Meets.of_body hp
  unfold srModArrBody srModArrT
  have hsw := hE.space
  have hM1 := hE.mod_pos
  have hword := hE.word
  have hfr_le : fr ≤ lim.space := by have := hE.free; omega
  let f : ℕ → ℤ := fun o => (μ (src + o) + add) % (M : ℤ) + sh
  let Inv : ℕ → (ℕ → ℤ) → Prop := fun j μ' =>
    (∀ o < j, μ' (dst + o) = f o) ∧ KeptBut μ μ' fr dst N
  refine Ends.next (N * (1 + (emodTime V M + 30) + 7) + 1 + 5)
    (Ends.forScratch [8] Inv N (emodTime V M + 30) ?start ?round ?done ?bound
      (by simp) (by simp) (by omega) le_rfl)
    (by
      have h1 : 1 + (emodTime V M + 30) + 7 ≤ emodTime V M + 40 := by omega
      have h2 := Nat.mul_le_mul_left N h1
      omega)
  case start =>
    exact ⟨fun _ h => (Nat.not_lt_zero _ h).elim, fun _ _ => rfl⟩
  case round =>
    rintro j loc' μ' hj ⟨hseg, hkept⟩
    simp only [refreshLocals]
    have hread : μ' (src + j) = μ (src + j) := hkept (src + j) ⟨by omega, Or.inl (by omega)⟩
    have hbv : |μ (src + j) + add| ≤ (V : ℤ) := hval j hj
    have hnat_le : (μ (src + j) + add).natAbs ≤ V := by
      have : ((μ (src + j) + add).natAbs : ℤ) = |μ (src + j) + add| := Int.natCast_natAbs _
      omega
    have hem := (emod_meets (P := P) (d := d + 1) (μ := μ') he hE hbv).mono_time
      (show emodTime (μ (src + j) + add).natAbs M ≤ emodTime V M by
        unfold emodTime emodRounds
        have : ((μ (src + j) + add).natAbs / M).size ≤ (V / M).size :=
          Nat.size_le_size (Nat.div_le_div_right hnat_le)
        omega)
    refine Ends.callToThen hem ?_ ?_ hd (by simp [Expr.cost]; omega)
    swap
    · refine ⟨?_, ?_⟩
      · intro e he'
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at he'
        rcases he' with rfl | rfl | rfl
        · simp only [Expr.Safe, Expr.val, Op.eval, frame, setLocal, Limits.Addr, abs_le,
            List.getD_cons_zero, List.getD_cons_succ]
          have e1 : ((src : ℤ) + j).toNat = src + j := by omega
          rw [e1, hread]
          refine ⟨⟨⟨trivial, trivial, by omega⟩, by omega⟩, trivial, ?_⟩
          have := abs_le.mp hbv; omega
        · simp [Expr.Safe]
        · simp [Expr.Safe]
      · simp only [List.map_cons, List.map_nil, Expr.val, Op.eval, frame, setLocal,
          List.getD_cons_zero, List.getD_cons_succ]
        have e1 : ((src : ℤ) + j).toNat = src + j := by omega
        rw [e1, hread]
    · rintro r μ'' ⟨rfl, hk''⟩
      have hrem_nn : 0 ≤ (μ (src + j) + add) % (M : ℤ) :=
        Int.emod_nonneg _ (by exact_mod_cast (show M ≠ 0 by omega))
      have hrem_lt : (μ (src + j) + add) % (M : ℤ) < (M : ℤ) :=
        Int.emod_lt_of_pos _ (by exact_mod_cast (show 0 < M by omega))
      have hsum_w : |(μ (src + j) + add) % (M : ℤ) + sh| ≤ lim.word := by
        have h1 := abs_le.mp hsh.1; have h2 := abs_le.mp hsh.2
        rw [abs_le]; constructor <;> omega
      have hsw' := abs_le.mp hsum_w
      light_store (dst + j) (f j) using frame, setLocal, f
      refine ⟨fun o ho => ?_, fun a ⟨ha, hout⟩ => ?_⟩
      · dsimp only
        by_cases hoeq : o = j
        · subst hoeq; simp [f]
        · rw [Function.update_of_ne (by omega), hk'' (dst + o) (by omega)]
          exact hseg o (by omega)
      · dsimp only
        simp only [Outside] at hout
        rw [Function.update_of_ne (by rcases hout with h | h <;> omega), hk'' a ha]
        exact hkept a ⟨ha, hout⟩
  case done =>
    rintro loc' μ' ⟨hseg, hkept⟩
    light_set (0 : ℤ)
    refine ⟨?_, hkept⟩
    intro o ho
    dsimp only
    simp only [List.length_map, List.length_range] at ho
    rw [hseg o ho, List.getElem_map, List.getElem_range]
  case bound =>
    intro j _ _ _ _; simp [Expr.Safe, Expr.val, frame, setLocal]

/-! ## 4. `srMinUpdBody` -/

/-- `minUpd(N, src, mn)`: for `o < N`, `if mem[src+o] < mem[mn+o] then mem[mn+o] := mem[src+o]`.
Locals: 0 N, 1 src, 2 mn, 3 o. -/
def srMinUpdBody : Stmt :=
  .for 3 (v 0) (
    .ite (M (v 1 +' v 3) <' M (v 2 +' v 3)) (.store (v 2 +' v 3) (M (v 1 +' v 3))) .skip) ;;
  .set 0 (k 0)

def srMinUpdT (N : ℕ) : ℕ := 50 * N + 20

theorem srMinUpd_meets {lim : Limits} {P : Program} {d p : ℕ} (hp : P[p]? = some srMinUpdBody)
    {μ : ℕ → ℤ} {N src mn : ℕ}
    (hsw : (lim.space : ℤ) ≤ lim.word)
    (hs : src + N ≤ lim.space) (hm : mn + N ≤ lim.space)
    (hap : src + N ≤ mn ∨ mn + N ≤ src) :
    Meets lim P p d [(N : ℤ), src, mn] μ (srMinUpdT N)
      fun _ μ' => μ' = wrote μ mn (fun o => min (μ (mn + o)) (μ (src + o))) N := by
  apply Meets.of_body hp
  unfold srMinUpdBody srMinUpdT
  let f : ℕ → ℤ := fun o => min (μ (mn + o)) (μ (src + o))
  refine Ends.next (N * (40 + 8) + 6) ?_ (by omega)
  refine Ends.forMem (i := 3) (fun j μ' => μ' = wrote μ mn f j) N 40
    wrote_zero.symm ?round ?done ?bound (by omega) (by simp only [Expr.cost]; omega)
  case round =>
    rintro j μ' hj rfl
    rw [update_frame_setLocal]
    have e1 : wrote μ mn f j (src + j) = μ (src + j) :=
      wrote_rest (by rcases hap with h | h <;> [exact Or.inl (by omega); exact Or.inr (by omega)])
    have e2 : wrote μ mn f j (mn + j) = μ (mn + j) := wrote_rest (Or.inr (by omega))
    light_if hlt hge : μ (src + j) < μ (mn + j) using e1, e2, frame, setLocal
    · light_store (mn + j) (μ (src + j)) using e1, frame, setLocal
      refine ⟨rfl, ?_⟩
      rw [← wrote_succ]; simp [f, min_eq_right hlt.le]
    · refine Ends.skip ⟨rfl, ?_⟩
      change wrote μ mn f j = wrote μ mn f (j + 1)
      have hmin : f j = μ (mn + j) := min_eq_left (by omega)
      funext a; unfold wrote
      by_cases ha : a = mn + j
      · subst ha; simp [hmin]
      · split_ifs <;> first | rfl | omega
  case done =>
    rintro μ' rfl
    rw [update_frame_setLocal]
    light_set (0 : ℤ)
    rfl
  case bound =>
    intro j μ' _ _; simp [Expr.Safe, Expr.val, frame]

/-! ## 5. `srCountCovBody` -/

/-- `countCov(N, act, cnt, mn, thr)`:
returns `#{o < N : mem[act+o] = 1 ∧ mem[cnt+o] ≤ mem[mn+o] + thr}`.
Locals: 0 N, 1 act, 2 cnt, 3 mn, 4 thr, 5 tot, 6 o. -/
def srCountCovBody : Stmt :=
  .set 5 (k 0) ;;
  .for 6 (v 0) (
    .ite (M (v 1 +' v 6) =' k 1) (
      .ite (M (v 2 +' v 6) ≤' M (v 3 +' v 6) +' v 4) (.set 5 (v 5 +' k 1)) .skip
    ) .skip) ;;
  .set 0 (v 5)

def srCountCovT (N : ℕ) : ℕ := 50 * N + 30

def srCovCount (μ : ℕ → ℤ) (N act cnt mn : ℕ) (thr : ℤ) : ℕ :=
  ((Finset.range N).filter fun o => μ (act + o) = 1 ∧ μ (cnt + o) ≤ μ (mn + o) + thr).card

theorem srCountCov_meets {lim : Limits} {P : Program} {d p : ℕ} (hp : P[p]? = some srCountCovBody)
    {μ : ℕ → ℤ} {N act cnt mn : ℕ} {thr : ℤ}
    (hsw : (lim.space : ℤ) ≤ lim.word) (hw1 : (1 : ℤ) ≤ lim.word)
    (hact : act + N ≤ lim.space) (hcnt : cnt + N ≤ lim.space) (hmn : mn + N ≤ lim.space)
    (hsum : ∀ o < N, |μ (mn + o) + thr| + 1 ≤ lim.word) :
    Meets lim P p d [(N : ℤ), act, cnt, mn, thr] μ (srCountCovT N)
      fun r μ' => r = (srCovCount μ N act cnt mn thr : ℤ) ∧ μ' = μ := by
  apply Meets.of_body hp
  unfold srCountCovBody srCountCovT
  light_set (0 : ℤ)
  let I : ℕ → State → Prop := fun j σ =>
    σ = ⟨frame [(N : ℤ), act, cnt, mn, thr, (srCovCount μ j act cnt mn thr : ℤ), j], μ⟩
  refine Ends.next (N * (1 + 36 + 7) + 1 + 5)
    (Ends.for I N 36 ?start ?round ?done ?bound (by omega) le_rfl)
    (by simp only [Expr.cost]; omega)
  case start =>
    simp [I, srCovCount, update_frame_setLocal, setLocal]
  case round =>
    rintro j σ hj - rfl
    have hcard_le : srCovCount μ j act cnt mn thr ≤ j :=
      (Finset.card_filter_le _ _).trans (by simp)
    have hstep : srCovCount μ (j + 1) act cnt mn thr =
        srCovCount μ j act cnt mn thr +
          if μ (act + j) = 1 ∧ μ (cnt + j) ≤ μ (mn + j) + thr then 1 else 0 := by
      unfold srCovCount
      rw [Finset.range_add_one, Finset.filter_insert]
      split_ifs <;> simp
    have hs1 : -lim.word ≤ μ (mn + j) + thr ∧ μ (mn + j) + thr + 1 ≤ lim.word := by
      have := abs_le.mp (show |μ (mn + j) + thr| ≤ lim.word - 1 by have := hsum j hj; omega)
      constructor <;> omega
    light_if h1 hn1 : μ (act + j) = 1 using frame
    · light_if h2 hn2 : μ (cnt + j) ≤ μ (mn + j) + thr using frame, hs1.1, hs1.2
      · light_set ((srCovCount μ (j + 1) act cnt mn thr : ℕ) : ℤ) using frame, setLocal, hstep, h1, h2
        refine ⟨by simp [frame, setLocal], ?_⟩
        simp [I, update_frame_setLocal, setLocal]
      · refine Ends.skip ⟨by simp [frame], ?_⟩
        have hstep0 : srCovCount μ (j + 1) act cnt mn thr = srCovCount μ j act cnt mn thr := by
          rw [hstep, if_neg (by tauto), Nat.add_zero]
        simp [I, update_frame_setLocal, setLocal, hstep0]
    · refine Ends.skip ⟨by simp [frame], ?_⟩
      have hstep0 : srCovCount μ (j + 1) act cnt mn thr = srCovCount μ j act cnt mn thr := by
        rw [hstep, if_neg (by tauto), Nat.add_zero]
      simp [I, update_frame_setLocal, setLocal, hstep0]
  case done =>
    rintro σ - rfl
    light_set (srCovCount μ N act cnt mn thr : ℤ) using frame
    exact ⟨rfl, rfl⟩
  case bound =>
    rintro j σ _ - rfl; simp [Expr.Safe, Expr.val, frame]

/-! ## 6. `srBestIdxBody` -/

/-- `bestIdx(N, psLen, act, cntBuf, mn, thr)`:
returns `best < psLen` maximizing `srCovCount μ N act (cntBuf + idx * N) mn thr`.
Locals: 0 N, 1 psLen, 2 act, 3 cntBuf, 4 mn, 5 thr, 6 best, 7 bestV, 8 idx, 9 cur. -/
def srBestIdxBody (pCov : ℕ) : Stmt :=
  .set 6 (k 0) ;; .set 7 (k 0) ;;
  .for 8 (v 1) (
    .call pCov [v 0, v 2, v 3 +' v 8 *' v 0, v 4, v 5] 9 ;;
    .ite (v 7 <' v 9) (.set 7 (v 9) ;; .set 6 (v 8)) .skip) ;;
  .set 0 (v 6)

def srBestIdxT (N psLen : ℕ) : ℕ := psLen * (srCountCovT N + 50) + 40

theorem srBestIdx_meets {lim : Limits} {P : Program} {d p pCov : ℕ}
    (hp : P[p]? = some (srBestIdxBody pCov)) (hc : P[pCov]? = some srCountCovBody)
    {μ : ℕ → ℤ} {N psLen act cntBuf mn : ℕ} {thr : ℤ}
    (hps : 1 ≤ psLen) (hps_w : (psLen : ℤ) ≤ lim.word)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hw1 : (1 : ℤ) ≤ lim.word)
    (hact : act + N ≤ lim.space) (hcnt : cntBuf + psLen * N ≤ lim.space)
    (hmn : mn + N ≤ lim.space)
    (hsum : ∀ o < N, |μ (mn + o) + thr| + 1 ≤ lim.word)
    (hd : d < lim.depth) :
    Meets lim P p d [(N : ℤ), psLen, act, cntBuf, mn, thr] μ (srBestIdxT N psLen)
      fun r μ' => ∃ best < psLen, r = (best : ℤ) ∧ μ' = μ ∧
        ∀ idx < psLen,
          srCovCount μ N act (cntBuf + idx * N) mn thr ≤
          srCovCount μ N act (cntBuf + best * N) mn thr := by
  apply Meets.of_body hp
  unfold srBestIdxBody srBestIdxT
  light_set (0 : ℤ)
  light_set (0 : ℤ)
  let score : ℕ → ℕ := fun idx => srCovCount μ N act (cntBuf + idx * N) mn thr
  let I : ℕ → State → Prop := fun j σ =>
    ∃ best bv cur : ℕ, (j = 0 → best = 0 ∧ bv = 0) ∧
      (0 < j → best < j ∧ bv = score best ∧ ∀ idx < j, score idx ≤ bv) ∧
      σ = ⟨frame [(N : ℤ), psLen, act, cntBuf, mn, thr, best, bv, j, cur], μ⟩
  refine Ends.next (psLen * (1 + (srCountCovT N + 38) + 7) + 1 + 5)
    (Ends.for I psLen (srCountCovT N + 38) ?start ?round ?done ?bound (by omega) le_rfl)
    (by
      simp only [Expr.cost]
      have h1 : 1 + (srCountCovT N + 38) + 7 ≤ srCountCovT N + 50 := by omega
      have h2 := Nat.mul_le_mul_left psLen h1
      omega)
  case start =>
    refine ⟨0, 0, 0, fun _ => ⟨rfl, rfl⟩, fun h => (Nat.not_lt_zero 0 h).elim, ?_⟩
    simp only [update_frame_setLocal, setLocal]
    congr 1
    exact (frame_append_zeros [(N : ℤ), psLen, act, cntBuf, mn, thr, 0, 0, 0] 1).symm
  case round =>
    rintro j σ hj - ⟨best, bv, cur, h0, hpos, rfl⟩
    have hjN : cntBuf + j * N + N ≤ lim.space := by
      have : (j + 1) * N ≤ psLen * N := Nat.mul_le_mul_right N hj
      rw [Nat.add_mul, Nat.one_mul] at this; omega
    have hcov := srCountCov_meets (lim := lim) (P := P) (d := d + 1) (μ := μ) hc hsw hw1
      hact hjN hmn hsum
    refine Ends.callToThen hcov ?_ ?_ hd (by simp [Expr.cost]; omega)
    swap
    · refine ⟨?_, ?_⟩
      · intro e he
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl
        · simp [Expr.Safe]
        · simp [Expr.Safe]
        · simp only [Expr.Safe, Expr.val, Op.eval, frame, abs_le,
            List.getD_cons_zero, List.getD_cons_succ]
          have hmul : (j : ℤ) * N ≤ lim.space := by
            have : j * N ≤ psLen * N := Nat.mul_le_mul_right N (by omega)
            exact_mod_cast (show j * N ≤ lim.space by omega)
          have hnn : (0 : ℤ) ≤ (j : ℤ) * N := by positivity
          exact ⟨trivial, ⟨trivial, trivial, by omega⟩, by omega⟩
        · simp [Expr.Safe]
        · simp [Expr.Safe]
      · simp only [List.map_cons, List.map_nil, Expr.val, Op.eval, frame,
          List.getD_cons_zero, List.getD_cons_succ]
        push_cast; ring_nf
    · rintro _ μ1 ⟨rfl, hμ1⟩
      subst μ1
      light_if hgt hle : (bv : ℤ) < (srCovCount μ N act (cntBuf + j * N) mn thr : ℤ) using frame, setLocal
      · light_set (score j : ℤ) using frame, setLocal, score
        light_set (j : ℤ) using frame, setLocal
        refine ⟨by simp [frame, setLocal], j, score j, score j, fun h => by omega,
          fun _ => ⟨by omega, rfl, fun idx hidx => ?_⟩, ?_⟩
        · by_cases hlt : idx < j
          · exact (hpos (by omega)).2.2 idx hlt |>.trans (by dsimp [score]; omega)
          · have : idx = j := by omega
            subst this; exact le_rfl
        · simp [update_frame_setLocal, setLocal, score]
      · refine Ends.skip ⟨by simp [frame, setLocal], ?_⟩
        by_cases hj0 : j = 0
        · subst hj0
          obtain ⟨rfl, rfl⟩ := h0 rfl
          have hs0 : score 0 = 0 := by dsimp [score] at hle ⊢; omega
          refine ⟨0, 0, 0, fun h => by omega, fun _ => ⟨by omega, hs0.symm, fun idx hidx => ?_⟩, ?_⟩
          · have : idx = 0 := by omega
            subst this; omega
          · have hsc0 : srCovCount μ N act cntBuf mn thr = 0 := by simpa [score] using hs0
            simp [update_frame_setLocal, setLocal, hsc0]
        · obtain ⟨hb_lt, hbv, hmax⟩ := hpos (by omega)
          refine ⟨best, bv, score j, fun h => by omega, fun _ => ⟨by omega, hbv, fun idx hidx => ?_⟩, ?_⟩
          · by_cases hlt : idx < j
            · exact hmax idx hlt
            · have : idx = j := by omega
              subst this; dsimp [score] at hle ⊢; omega
          · simp [update_frame_setLocal, setLocal, score]
  case done =>
    rintro σ - ⟨best, bv, cur, _, hpos, rfl⟩
    obtain ⟨hb_lt, hbv, hmax⟩ := hpos (by omega)
    light_set (best : ℤ) using frame
    exact ⟨best, hb_lt, rfl, rfl, fun idx hidx => (hmax idx hidx).trans_eq hbv⟩
  case bound =>
    rintro j σ _ - ⟨best, bv, cur, _, _, rfl⟩; simp [Expr.Safe, Expr.val, frame]

/-! ## 7. `srCoverBody` -/

/-- `cover(N, act, cnt, mn, thr, clsOut, clsVal)`:
for `o < N`, if `mem[act+o] = 1 ∧ mem[cnt+o] ≤ mem[mn+o] + thr`,
sets `mem[act+o] := 0` and `mem[clsOut+o] := clsVal`.
Locals: 0 N, 1 act, 2 cnt, 3 mn, 4 thr, 5 clsOut, 6 clsVal, 7 o. -/
def srCoverBody : Stmt :=
  .for 7 (v 0) (
    .ite (M (v 1 +' v 7) =' k 1) (
      .ite (M (v 2 +' v 7) ≤' M (v 3 +' v 7) +' v 4) (
        .store (v 1 +' v 7) (k 0) ;; .store (v 5 +' v 7) (v 6)
      ) .skip
    ) .skip) ;;
  .set 0 (k 0)

def srCoverT (N : ℕ) : ℕ := 60 * N + 20

theorem srCover_meets {lim : Limits} {P : Program} {d p : ℕ} (hp : P[p]? = some srCoverBody)
    {μ : ℕ → ℤ} {N act cnt mn clsOut : ℕ} {thr clsVal : ℤ}
    (hsw : (lim.space : ℤ) ≤ lim.word) (hw1 : (1 : ℤ) ≤ lim.word) (hcv : |clsVal| ≤ lim.word)
    (hact : act + N ≤ lim.space) (hcnt : cnt + N ≤ lim.space) (hmn : mn + N ≤ lim.space)
    (hcls : clsOut + N ≤ lim.space)
    (hd1 : act + N ≤ cnt ∨ cnt + N ≤ act) (hd2 : act + N ≤ mn ∨ mn + N ≤ act)
    (hd3 : act + N ≤ clsOut ∨ clsOut + N ≤ act)
    (hd4 : clsOut + N ≤ cnt ∨ cnt + N ≤ clsOut) (hd5 : clsOut + N ≤ mn ∨ mn + N ≤ clsOut)
    (hsum : ∀ o < N, |μ (mn + o) + thr| + 1 ≤ lim.word) :
    Meets lim P p d [(N : ℤ), act, cnt, mn, thr, clsOut, clsVal] μ (srCoverT N)
      fun _ μ' =>
        (∀ o < N,
          if μ (act + o) = 1 ∧ μ (cnt + o) ≤ μ (mn + o) + thr then
            μ' (act + o) = 0 ∧ μ' (clsOut + o) = clsVal
          else μ' (act + o) = μ (act + o) ∧ μ' (clsOut + o) = μ (clsOut + o)) ∧
        SameOutside2 μ μ' act N clsOut N := by
  apply Meets.of_body hp
  unfold srCoverBody srCoverT
  let good : ℕ → Prop := fun o => μ (act + o) = 1 ∧ μ (cnt + o) ≤ μ (mn + o) + thr
  let Inv : ℕ → (ℕ → ℤ) → Prop := fun j μ' =>
    (∀ o < j, if good o then μ' (act + o) = 0 ∧ μ' (clsOut + o) = clsVal
      else μ' (act + o) = μ (act + o) ∧ μ' (clsOut + o) = μ (clsOut + o)) ∧
    (∀ o, j ≤ o → o < N → μ' (act + o) = μ (act + o) ∧ μ' (clsOut + o) = μ (clsOut + o)) ∧
    SameOutside2 μ μ' act N clsOut N
  refine Ends.next (N * (50 + 8) + 6) ?_ (by omega)
  refine Ends.forMem (i := 7) Inv N 50 ?start ?round ?done ?bound (by omega)
    (by simp only [Expr.cost]; omega)
  case start =>
    exact ⟨fun _ h => (Nat.not_lt_zero _ h).elim, fun _ _ _ => ⟨rfl, rfl⟩, fun _ _ => rfl⟩
  case round =>
    rintro j μ' hj ⟨hdone, hrem, hout⟩
    rw [update_frame_setLocal]
    have hact_j : μ' (act + j) = μ (act + j) := (hrem j le_rfl hj).1
    have hcnt_j : μ' (cnt + j) = μ (cnt + j) :=
      hout (cnt + j) ⟨by rcases hd1 with h | h <;> omega, by rcases hd4 with h | h <;> omega⟩
    have hmn_j : μ' (mn + j) = μ (mn + j) :=
      hout (mn + j) ⟨by rcases hd2 with h | h <;> omega, by rcases hd5 with h | h <;> omega⟩
    have hs1 : -lim.word ≤ μ (mn + j) + thr ∧ μ (mn + j) + thr + 1 ≤ lim.word := by
      have := abs_le.mp (show |μ (mn + j) + thr| ≤ lim.word - 1 by have := hsum j hj; omega)
      constructor <;> omega
    have hcv1 : -lim.word ≤ clsVal := (abs_le.mp hcv).1
    have hcv2 : clsVal ≤ lim.word := (abs_le.mp hcv).2
    light_if h1 hn1 : μ (act + j) = 1 using hact_j, frame, setLocal
    · light_if h2 hn2 : μ (cnt + j) ≤ μ (mn + j) + thr using hcnt_j, hmn_j, frame, setLocal, hs1.1, hs1.2
      · light_store (act + j) (0 : ℤ) using frame, setLocal
        light_store (clsOut + j) clsVal using frame, setLocal, hcv1, hcv2
        refine ⟨rfl, fun o ho => ?_, fun o ho1 ho2 => ?_, fun a ⟨ha1, ha2⟩ => ?_⟩
        · by_cases hoeq : o = j
          · subst hoeq
            simp only [good, h1, h2, and_self, ↓reduceIte]
            refine ⟨?_, by simp⟩
            rw [Function.update_of_ne (by rcases hd3 with h | h <;> omega), Function.update_self]
          · have hlt : o < j := by omega
            have hne1 : act + o ≠ clsOut + j := by rcases hd3 with h | h <;> omega
            have hne2 : act + o ≠ act + j := by omega
            have hne3 : clsOut + o ≠ clsOut + j := by omega
            have hne4 : clsOut + o ≠ act + j := by rcases hd3 with h | h <;> omega
            simpa [Function.update_of_ne hne1, Function.update_of_ne hne2,
              Function.update_of_ne hne3, Function.update_of_ne hne4] using hdone o hlt
        · have hne1 : act + o ≠ clsOut + j := by rcases hd3 with h | h <;> omega
          have hne2 : act + o ≠ act + j := by omega
          have hne3 : clsOut + o ≠ clsOut + j := by omega
          have hne4 : clsOut + o ≠ act + j := by rcases hd3 with h | h <;> omega
          simpa [Function.update_of_ne hne1, Function.update_of_ne hne2,
            Function.update_of_ne hne3, Function.update_of_ne hne4] using hrem o (by omega) ho2
        · dsimp only
          simp only [Outside] at ha1 ha2
          rw [Function.update_of_ne (by rcases ha2 with h | h <;> omega),
            Function.update_of_ne (by rcases ha1 with h | h <;> omega)]
          exact hout a ⟨ha1, ha2⟩
      · refine Ends.skip ⟨rfl, fun o ho => ?_, fun o ho1 ho2 => hrem o (by omega) ho2, hout⟩
        by_cases hoeq : o = j
        · subst hoeq; simp only [good, h1, hn2, and_false, ↓reduceIte]; simpa [h1] using hrem o le_rfl hj
        · exact hdone o (by omega)
    · refine Ends.skip ⟨rfl, fun o ho => ?_, fun o ho1 ho2 => hrem o (by omega) ho2, hout⟩
      by_cases hoeq : o = j
      · subst hoeq; simp only [good, hn1, false_and, ↓reduceIte]; exact hrem o le_rfl hj
      · exact hdone o (by omega)
  case done =>
    rintro μ' ⟨hdone, _, hout⟩
    rw [update_frame_setLocal]
    light_set (0 : ℤ)
    exact ⟨hdone, hout⟩
  case bound =>
    intro j μ' _ _; simp [Expr.Safe, Expr.val, frame]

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
# Shared-Rows Outer Reduction: Prime-Filter Pass (`srFilterPhaseA` & `srFilterPhaseB`)

- `srFilterPhaseABody`: computes `cntBuf[idx * nn + o] = #{k < n : srPass (M_par * Ps[idx]) ...}`
  for all `idx < psLen`, and pointwise minima `mn[o] = min_{idx < psLen} cntBuf[idx * nn + o]`.
- `srFilterPhaseBBody`: runs `R = srR n` greedy halving rounds; by `srHalfGood_of_primes`,
  `srGreedy_exists_half`, and `srGreedy_zero_after_R`, every initially active output is covered
  and assigned a modulus `M_par * r` (`r ∈ Ps`) with false-pass count `≤ 2 * (F_in / g + 1)`.
-/

namespace APSPResearch
namespace Modular

open Light Finset

/-! ## Helper: `countAt` for modulo-reduced arrays -/

theorem srCountAt_eq {n M : ℕ} {X Y Z : List ℤ}
    {x y z ex ey cnt : ℕ} {i j : ℕ} (hi : i < n) (hj : j < n) :
    countAt ⟨n, M, x, y, z, ex, ey, cnt,
      (List.range (n * n)).map (fun o => X.getD o 0 % (M : ℤ)),
      (List.range (n * n)).map (fun o => Y.getD o 0 % (M : ℤ)),
      (List.range (n * n)).map (fun o => Z.getD o 0 % (M : ℤ)),
      (List.range (n * n)).map (fun _ => 1),
      (List.range (n * n)).map (fun _ => 1)⟩ i j =
    ((Finset.range n).filter fun k => srPass M (mget X n i k) (mget Y n k j) (mget Z n i j)).card := by
  unfold countAt
  congr 1; ext k
  simp only [mem_filter, mem_range]
  refine and_congr_right fun hk => ?_
  have h1 : i * n + k < n * n := by
    have : (i + 1) * n ≤ n * n := Nat.mul_le_mul_right n hi
    rw [Nat.add_mul, Nat.one_mul] at this; omega
  have h2 : k * n + j < n * n := by
    have : (k + 1) * n ≤ n * n := Nat.mul_le_mul_right n hk
    rw [Nat.add_mul, Nat.one_mul] at this; omega
  have h3 : i * n + j < n * n := by
    have : (i + 1) * n ≤ n * n := Nat.mul_le_mul_right n hi
    rw [Nat.add_mul, Nat.one_mul] at this; omega
  have hm : ∀ (L : List ℤ) (idx : ℕ), idx < n * n →
      ((List.range (n * n)).map (fun o => L.getD o 0 % (M : ℤ))).getD idx 0 =
        L.getD idx 0 % (M : ℤ) := fun L idx hidx => by
    rw [List.getD_eq_getElem _ _ (by simp; exact hidx)]
    simp [List.getElem_map, List.getElem_range]
  have hone : ∀ idx, idx < n * n →
      ((List.range (n * n)).map (fun _ => (1 : ℤ))).getD idx 0 = 1 := fun idx hidx => by
    rw [List.getD_eq_getElem _ _ (by simp; exact hidx)]
    simp
  simp only [mget, hm X _ h1, hm Y _ h2, hm Z _ h3, hone _ h1, hone _ h2, true_and, srPass]
  rw [Int.dvd_iff_emod_eq_zero.symm, Int.dvd_iff_emod_eq_zero.symm]
  have hdiff : (X.getD (i * n + k) 0 + Y.getD (k * n + j) 0 - Z.getD (i * n + j) 0) -
      (X.getD (i * n + k) 0 % (M : ℤ) + Y.getD (k * n + j) 0 % (M : ℤ) -
        Z.getD (i * n + j) 0 % (M : ℤ)) =
      (M : ℤ) * (X.getD (i * n + k) 0 / M + Y.getD (k * n + j) 0 / M -
        Z.getD (i * n + j) 0 / M) := by
    have hx := Int.mul_ediv_add_emod (X.getD (i * n + k) 0) M
    have hy := Int.mul_ediv_add_emod (Y.getD (k * n + j) 0) M
    have hz := Int.mul_ediv_add_emod (Z.getD (i * n + j) 0) M
    linarith
  constructor <;> intro hd
  · have := dvd_add hd (dvd_mul_right (M : ℤ)
      (X.getD (i * n + k) 0 / M + Y.getD (k * n + j) 0 / M - Z.getD (i * n + j) 0 / M))
    rwa [show X.getD (i * n + k) 0 % (M : ℤ) + Y.getD (k * n + j) 0 % (M : ℤ) -
        Z.getD (i * n + j) 0 % (M : ℤ) +
        (M : ℤ) * (X.getD (i * n + k) 0 / M + Y.getD (k * n + j) 0 / M -
          Z.getD (i * n + j) 0 / M) =
        X.getD (i * n + k) 0 + Y.getD (k * n + j) 0 - Z.getD (i * n + j) 0 by linarith] at this
  · have := dvd_sub hd (dvd_mul_right (M : ℤ)
      (X.getD (i * n + k) 0 / M + Y.getD (k * n + j) 0 / M - Z.getD (i * n + j) 0 / M))
    rwa [show X.getD (i * n + k) 0 + Y.getD (k * n + j) 0 - Z.getD (i * n + j) 0 -
        (M : ℤ) * (X.getD (i * n + k) 0 / M + Y.getD (k * n + j) 0 / M -
          Z.getD (i * n + j) 0 / M) =
        X.getD (i * n + k) 0 % (M : ℤ) + Y.getD (k * n + j) 0 % (M : ℤ) -
          Z.getD (i * n + j) 0 % (M : ℤ) by linarith] at this

/-! ## Phase A: counts for all candidate primes + pointwise minima -/

/-- `filterPhaseA(n, nn, Mpar, psBase, psLen, X, Y, Z, ones, mn, cntBuf, fr)`
Memory layout: `ones` (`nn`), `mn` (`nn`), `tmpX = mn + nn` (`nn`), `tmpY = mn + 2*nn` (`nn`),
`tmpZ = mn + 3*nn` (`nn`), `cntBuf` (`psLen * nn`, above `mn + 4*nn`), `fr` (above `cntBuf + psLen * nn`).
Locals: 0 n, 1 nn, 2 Mpar, 3 psBase, 4 psLen, 5 X, 6 Y, 7 Z, 8 ones, 9 mn, 10 cntBuf, 11 fr,
12 idx, 13 M, 14 dummy. -/
def srFilterPhaseABody (pFill pMod pCnt pMin : ℕ) : Stmt :=
  .call pFill [v 1, v 8, k 1] 14 ;;
  .call pFill [v 1, v 9, v 0 +' k 1] 14 ;;
  .for 12 (v 4) (
    .set 13 (v 2 *' M (v 3 +' v 12)) ;;
    .call pMod [v 1, v 5, k 0, v 13, k 0, v 9 +' v 1, v 11] 14 ;;
    .call pMod [v 1, v 6, k 0, v 13, k 0, v 9 +' k 2 *' v 1, v 11] 14 ;;
    .call pMod [v 1, v 7, k 0, v 13, k 0, v 9 +' k 3 *' v 1, v 11] 14 ;;
    .call pCnt [v 0, v 13, v 9 +' v 1, v 9 +' k 2 *' v 1, v 9 +' k 3 *' v 1, v 8, v 8,
      v 10 +' v 12 *' v 1, v 11] 14 ;;
    .call pMin [v 1, v 10 +' v 12 *' v 1, v 9] 14) ;;
  .set 0 (k 0)

def srFilterPhaseAT (nn psLen V tCnt : ℕ) : ℕ :=
  2 * srFillT nn + psLen * (3 * srModArrT nn V 1 + tCnt + srMinUpdT nn + 200) + 200

/-- Precondition record for `srFilterPhaseA`. -/
structure SrPhaseAPre (lim : Limits) (needC : List ℕ → Need) (TC : List ℕ → ℕ) (d : ℕ)
    (μ : ℕ → ℤ) (n Mpar psBase psLen x y z ones mn cntBuf fr V Mmax tCnt : ℕ)
    (X Y Z : List ℤ) (Ps : List ℕ) : Prop where
  n_pos : 1 ≤ n
  Mpar_pos : 1 ≤ Mpar
  psLen_pos : 1 ≤ psLen
  lenPs : Ps.length = psLen
  segPs : SegN μ psBase Ps
  ps_pos : ∀ r ∈ Ps, 1 ≤ r ∧ Mpar * r ≤ Mmax
  lenX : X.length = n * n
  lenY : Y.length = n * n
  lenZ : Z.length = n * n
  segX : Seg μ x X
  segY : Seg μ y Y
  segZ : Seg μ z Z
  inX : ∀ v ∈ X, 0 ≤ v ∧ v ≤ (V : ℤ)
  inY : ∀ v ∈ Y, 0 ≤ v ∧ v ≤ (V : ℤ)
  inZ : ∀ v ∈ Z, 0 ≤ v ∧ v ≤ (V : ℤ)
  belowPs : psBase + psLen ≤ ones
  belowX : x + n * n ≤ ones
  belowY : y + n * n ≤ ones
  belowZ : z + n * n ≤ ones
  ones_mn : ones + n * n ≤ mn
  mn_cnt : mn + 4 * (n * n) ≤ cntBuf
  cnt_fr : cntBuf + psLen * (n * n) ≤ fr
  hsw : (lim.space : ℤ) ≤ lim.word
  hword : (4 * V + 4 * Mmax + 16 : ℤ) ≤ lim.word
  hsp : fr + (Nat.log 2 (V + 1) + 2) ≤ lim.space
  hcntNeed : ∀ r ∈ Ps, (needC [n, Mpar * r]).Ok lim fr (d + 1)
  hcntT : ∀ r ∈ Ps, TC [n, Mpar * r] ≤ tCnt
  hdepth : d + 2 ≤ lim.depth

set_option maxHeartbeats 1200000 in
theorem srFilterPhaseA_meets {lim : Limits} {P : Program} {d p pFill pMod pCnt pMin pEmod : ℕ}
    {TC : List ℕ → ℕ} {needC : List ℕ → Need}
    (hp : P[p]? = some (srFilterPhaseABody pFill pMod pCnt pMin))
    (hFill : P[pFill]? = some srFillBody)
    (hMod : P[pMod]? = some (srModArrBody pEmod))
    (hEmod : P[pEmod]? = some emodBody)
    (hMin : P[pMin]? = some srMinUpdBody)
    (hCnt : SolvesN countTask P pCnt TC needC)
    {μ : ℕ → ℤ} {n Mpar psBase psLen x y z ones mn cntBuf fr V Mmax tCnt : ℕ}
    {X Y Z : List ℤ} {Ps : List ℕ}
    (h : SrPhaseAPre lim needC TC d μ n Mpar psBase psLen x y z ones mn cntBuf fr V Mmax tCnt X Y Z Ps) :
    Meets lim P p d [(n : ℤ), (n * n : ℕ), Mpar, psBase, psLen, x, y, z, ones, mn, cntBuf, fr] μ
      (srFilterPhaseAT (n * n) psLen V tCnt)
      fun _ μ' =>
        Kept μ μ' ones ∧
        (∀ a, cntBuf + psLen * (n * n) ≤ a → a < fr → μ' a = μ a) ∧
        (∀ o < n * n, μ' (ones + o) = 1) ∧
        (∀ idx (hi : idx < psLen), ∀ o < n * n,
          μ' (cntBuf + idx * (n * n) + o) =
            (((Finset.range n).filter fun k =>
              srPass (Mpar * Ps[idx]'(by rw [h.lenPs]; exact hi))
                (mget X n (o / n) k) (mget Y n k (o % n)) (mget Z n (o / n) (o % n))).card : ℤ)) ∧
        (∀ o < n * n,
          (∀ idx < psLen, μ' (mn + o) ≤ μ' (cntBuf + idx * (n * n) + o)) ∧
          (∃ idx < psLen, μ' (mn + o) = μ' (cntBuf + idx * (n * n) + o))) := by
  apply Meets.of_body hp
  unfold srFilterPhaseABody srFilterPhaseAT
  set nn := n * n with hnn_def
  have hsw := h.hsw
  have hMmax_w : (Mmax : ℤ) ≤ lim.word := by have := h.hword; omega
  have hfr_le : fr ≤ lim.space := by have := h.hsp; omega
  have h16w : (16 : ℤ) ≤ lim.word := by have := h.hword; omega
  have hw1 : (1 : ℤ) ≤ lim.word := by omega
  have hn_le_nn : n ≤ nn := Nat.le_mul_of_pos_left n h.n_pos
  have hn1_w : ((n + 1 : ℕ) : ℤ) ≤ lim.word := by
    have hnn1 : 1 ≤ nn := Nat.mul_pos h.n_pos h.n_pos
    have : n + 1 ≤ lim.space := by have := h.ones_mn; have := h.mn_cnt; have := h.cnt_fr; omega
    omega
  -- 1. fill ones
  have hf1 := srFill_meets (lim := lim) (P := P) (d := d + 1) (μ := μ) (N := nn) (dst := ones)
    (val := 1) hFill hsw
    (by have := h.ones_mn; have := h.mn_cnt; have := h.cnt_fr; omega)
    (by rw [abs_of_nonneg (by norm_num)]; exact hw1)
  refine Ends.callToThen hf1 ?_ ⟨by intro e he; simp at he; rcases he with rfl | rfl | rfl <;> simp [Expr.Safe]; exact hw1,
    by simp [frame]⟩ (by have := h.hdepth; omega) (by simp [Expr.cost]; omega)
  rintro _ μ1 rfl
  -- 2. fill mn with n + 1
  have hf2 := srFill_meets (lim := lim) (P := P) (d := d + 1) (μ := wrote μ ones (fun _ => 1) nn)
    (N := nn) (dst := mn) (val := (n : ℤ) + 1) hFill hsw (by have := h.mn_cnt; have := h.cnt_fr; omega)
    (by rw [abs_of_nonneg (by omega)]; exact_mod_cast hn1_w)
  refine Ends.callToThen hf2 ?_ ?_ (by have := h.hdepth; omega) (by simp [Expr.cost]; omega)
  swap
  · refine ⟨?_, by simp [frame, setLocal]⟩
    intro e he; simp at he; rcases he with rfl | rfl | rfl
    · simp [Expr.Safe]
    · simp [Expr.Safe]
    · simp only [Expr.Safe, Expr.val, Op.eval, frame, setLocal, abs_le, List.getD_cons_zero,
        List.getD_cons_succ]; exact ⟨trivial, hw1, by push_cast at hn1_w; omega⟩
  rintro _ μ2 rfl
  set μ0 := wrote (wrote μ ones (fun _ => 1) nn) mn (fun _ => (n : ℤ) + 1) nn with hμ0_def
  let passCard : ℕ → ℕ → ℤ := fun M o =>
    (((Finset.range n).filter fun k =>
      srPass M (mget X n (o / n) k) (mget Y n k (o % n)) (mget Z n (o / n) (o % n))).card : ℤ)
  let Inv : ℕ → (ℕ → ℤ) → Prop := fun j μ' =>
    Kept μ μ' ones ∧
    (∀ a, cntBuf + psLen * nn ≤ a → a < fr → μ' a = μ a) ∧
    (∀ o < nn, μ' (ones + o) = 1) ∧
    (∀ idx < j, ∀ o < nn, μ' (cntBuf + idx * nn + o) = passCard (Mpar * Ps.getD idx 0) o) ∧
    (∀ o < nn,
      (j = 0 → μ' (mn + o) = (n : ℤ) + 1) ∧
      (0 < j →
        (∀ idx < j, μ' (mn + o) ≤ μ' (cntBuf + idx * nn + o)) ∧
        (∃ idx < j, μ' (mn + o) = μ' (cntBuf + idx * nn + o))))
  let Tstep := 3 * srModArrT nn V 1 + tCnt + srMinUpdT nn + 150
  have hTstep_le : psLen * (1 + Tstep + 7) + 1 + 5 + 10 ≤
      psLen * (3 * srModArrT nn V 1 + tCnt + srMinUpdT nn + 200) + 100 := by
    have h1 : 1 + Tstep + 7 ≤ 3 * srModArrT nn V 1 + tCnt + srMinUpdT nn + 200 := by dsimp [Tstep]; omega
    have h2 := Nat.mul_le_mul_left psLen h1
    omega
  refine Ends.next (psLen * (1 + Tstep + 7) + 1 + 5)
    (Ends.forScratch [13, 14] Inv psLen Tstep ?start ?round ?done ?bound
      (by simp) (by simp [setLocal]) (by have := h.belowPs; have := h.ones_mn; have := h.mn_cnt; have := h.cnt_fr; omega) le_rfl)
    (by simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Expr.cost]; omega)
  case start =>
    refine ⟨fun a ha => ?_, fun a ha1 ha2 => ?_, fun o ho => ?_, fun _ hi => (Nat.not_lt_zero _ hi).elim,
      fun o ho => ⟨fun _ => ?_, fun h0 => (Nat.not_lt_zero _ h0).elim⟩⟩
    · simp only [hμ0_def]; rw [wrote_rest (Or.inl (by have := h.ones_mn; omega)), wrote_rest (Or.inl ha)]
    · simp only [hμ0_def]
      rw [wrote_rest (Or.inr (by have := h.mn_cnt; omega)),
        wrote_rest (Or.inr (by have := h.ones_mn; have := h.mn_cnt; omega))]
    · simp only [hμ0_def]; rw [wrote_rest (Or.inl (by have := h.ones_mn; omega)), wrote_done ho]
    · simp only [hμ0_def]; rw [wrote_done ho]
  case round =>
    rintro idx loc' μ' hidx ⟨hkept, hkeptHi, hones, hcnts, hmns⟩
    simp only [refreshLocals]
    have hidx_Ps : idx < Ps.length := by rw [h.lenPs]; exact hidx
    set r := Ps[idx]'hidx_Ps with hr_def
    have hr_mem : r ∈ Ps := List.getElem_mem hidx_Ps
    obtain ⟨hr_pos, hMr_le⟩ := h.ps_pos r hr_mem
    set Mv := Mpar * r with hM_def
    have hM_pos : 1 ≤ Mv := Nat.mul_pos h.Mpar_pos hr_pos
    have hPs_read : μ' (psBase + idx) = (r : ℤ) := by
      rw [hkept (psBase + idx) (by have := h.belowPs; omega)]
      have h1 := h.segPs idx (by simp; exact hidx_Ps)
      rw [List.getElem_map] at h1
      exact h1
    have hMw : (Mv : ℤ) ≤ lim.word := by
      have : (Mv : ℤ) ≤ Mmax := by exact_mod_cast hMr_le
      omega
    -- set 13 := Mpar * mem[psBase + idx]
    refine Ends.setToThen (Mv : ℤ) ?_ ?_ (by simp [Expr.cost]; omega)
    swap
    · simp only [Expr.Gives, Expr.Safe, Expr.val, Op.eval, frame, setLocal, Limits.Addr, abs_le,
        List.getD_cons_zero, List.getD_cons_succ]
      have e1 : ((psBase : ℤ) + idx).toNat = psBase + idx := by omega
      rw [e1, hPs_read]
      have hMnn : (0 : ℤ) ≤ (Mpar : ℤ) * r := by positivity
      have hMw' : (Mpar : ℤ) * r ≤ lim.word := by push_cast at hMw; exact hMw
      exact ⟨⟨trivial, ⟨⟨trivial, trivial, by have := h.belowPs; have := h.ones_mn; have := h.mn_cnt; have := h.cnt_fr; omega⟩,
        by have := h.belowPs; have := h.ones_mn; have := h.mn_cnt; have := h.cnt_fr; omega⟩,
        ⟨by omega, hMw'⟩⟩, by push_cast; rfl⟩
    -- Emod.Pre for Mv, V, fr
    have hE : Emod.Pre lim Mv V fr := by
      refine ⟨hM_pos, hsw, ?_, h.hsp⟩
      have h1 := h.hword
      have h2 : (Mv : ℤ) ≤ Mmax := by exact_mod_cast hMr_le
      omega
    have hmodT_mono : srModArrT nn V Mv ≤ srModArrT nn V 1 := by
      unfold srModArrT emodTime emodRounds
      have hsz : (V / Mv).size ≤ (V / 1).size := Nat.size_le_size (Nat.div_le_div_left hM_pos (by norm_num))
      have h1 : 43 * (V / Mv).size + 34 + 40 ≤ 43 * (V / 1).size + 34 + 40 := by omega
      have h2 := Nat.mul_le_mul_left nn h1
      omega
    -- 3 calls to srModArr (X, Y, Z -> mn+nn, mn+2*nn, mn+3*nn)
    have hvalX : ∀ o < nn, |μ' (x + o) + 0| ≤ (V : ℤ) := fun o ho => by
      rw [add_zero, hkept (x + o) (by have := h.belowX; omega), h.segX o (by rw [h.lenX]; exact ho)]
      have := h.inX (X[o]'(by rw [h.lenX]; exact ho)) (List.getElem_mem _)
      rw [abs_of_nonneg this.1]; exact this.2
    have hmX := (srModArr_meets (lim := lim) (P := P) (d := d + 1) (μ := μ') (dst := mn + nn) (fr := fr)
      (add := 0) (sh := 0) hMod hEmod hE (by have := h.belowX; have := h.ones_mn; omega)
      (by have := h.mn_cnt; have := h.cnt_fr; omega) hvalX
      ⟨by rw [add_zero, abs_of_nonneg (by positivity)]; exact hMw, by simp; omega⟩
      (by have := h.hdepth; omega)).mono_time hmodT_mono
    refine Ends.callToThen hmX ?_ ?_ (by have := h.hdepth; omega) (by simp [Expr.cost]; omega)
    swap
    · refine ⟨?_, ?_⟩
      · intro e he; simp at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [Expr.Safe, Expr.val, Op.eval, frame, setLocal, abs_le, List.getD_cons_zero, List.getD_cons_succ]
        all_goals (have := h.mn_cnt; have := h.cnt_fr; omega)
      · simp [Expr.val, Op.eval, frame, setLocal, List.getD_cons_zero, List.getD_cons_succ]
    rintro _ μ1 ⟨hsegX1, hk1⟩
    have hvalY : ∀ o < nn, |μ1 (y + o) + 0| ≤ (V : ℤ) := fun o ho => by
      rw [add_zero, hk1 (y + o) ⟨by have := h.belowY; have := h.ones_mn; have := h.mn_cnt; have := h.cnt_fr; omega,
        Or.inl (by have := h.belowY; have := h.ones_mn; omega)⟩,
        hkept (y + o) (by have := h.belowY; omega), h.segY o (by rw [h.lenY]; exact ho)]
      have := h.inY (Y[o]'(by rw [h.lenY]; exact ho)) (List.getElem_mem _)
      rw [abs_of_nonneg this.1]; exact this.2
    have hmY := (srModArr_meets (lim := lim) (P := P) (d := d + 1) (μ := μ1) (dst := mn + 2 * nn) (fr := fr)
      (add := 0) (sh := 0) hMod hEmod hE (by have := h.belowY; have := h.ones_mn; omega)
      (by have := h.mn_cnt; have := h.cnt_fr; omega) hvalY
      ⟨by rw [add_zero, abs_of_nonneg (by positivity)]; exact hMw, by simp; omega⟩
      (by have := h.hdepth; omega)).mono_time hmodT_mono
    refine Ends.callToThen hmY ?_ ?_ (by have := h.hdepth; omega) (by simp [Expr.cost]; omega)
    swap
    · refine ⟨?_, ?_⟩
      · intro e he; simp at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [Expr.Safe, Expr.val, Op.eval, frame, setLocal, abs_le, List.getD_cons_zero, List.getD_cons_succ]
        all_goals (have := h.mn_cnt; have := h.cnt_fr; omega)
      · simp [Expr.val, Op.eval, frame, setLocal, List.getD_cons_zero, List.getD_cons_succ]
    rintro _ μ2 ⟨hsegY2, hk2⟩
    have hvalZ : ∀ o < nn, |μ2 (z + o) + 0| ≤ (V : ℤ) := fun o ho => by
      rw [add_zero, hk2 (z + o) ⟨by have := h.belowZ; have := h.ones_mn; have := h.mn_cnt; have := h.cnt_fr; omega,
        Or.inl (by have := h.belowZ; have := h.ones_mn; omega)⟩,
        hk1 (z + o) ⟨by have := h.belowZ; have := h.ones_mn; have := h.mn_cnt; have := h.cnt_fr; omega,
        Or.inl (by have := h.belowZ; have := h.ones_mn; omega)⟩,
        hkept (z + o) (by have := h.belowZ; omega), h.segZ o (by rw [h.lenZ]; exact ho)]
      have := h.inZ (Z[o]'(by rw [h.lenZ]; exact ho)) (List.getElem_mem _)
      rw [abs_of_nonneg this.1]; exact this.2
    have hmZ := (srModArr_meets (lim := lim) (P := P) (d := d + 1) (μ := μ2) (dst := mn + 3 * nn) (fr := fr)
      (add := 0) (sh := 0) hMod hEmod hE (by have := h.belowZ; have := h.ones_mn; omega)
      (by have := h.mn_cnt; have := h.cnt_fr; omega) hvalZ
      ⟨by rw [add_zero, abs_of_nonneg (by positivity)]; exact hMw, by simp; omega⟩
      (by have := h.hdepth; omega)).mono_time hmodT_mono
    refine Ends.callToThen hmZ ?_ ?_ (by have := h.hdepth; omega) (by simp [Expr.cost]; omega)
    swap
    · refine ⟨?_, ?_⟩
      · intro e he; simp at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [Expr.Safe, Expr.val, Op.eval, frame, setLocal, abs_le, List.getD_cons_zero, List.getD_cons_succ]
        all_goals (have := h.mn_cnt; have := h.cnt_fr; omega)
      · simp [Expr.val, Op.eval, frame, setLocal, List.getD_cons_zero, List.getD_cons_succ]
    rintro _ μ3 ⟨hsegZ3, hk3⟩
    -- Build CountInst and call countTask
    let XM := (List.range nn).map fun o => X.getD o 0 % (Mv : ℤ)
    let YM := (List.range nn).map fun o => Y.getD o 0 % (Mv : ℤ)
    let ZM := (List.range nn).map fun o => Z.getD o 0 % (Mv : ℤ)
    let ON := (List.range nn).map fun _ => (1 : ℤ)
    let ci : CountInst := ⟨n, Mv, mn + nn, mn + 2 * nn, mn + 3 * nn, ones, ones, cntBuf + idx * nn, XM, YM, ZM, ON, ON⟩
    have hKeep3_lo : ∀ a < mn + nn, μ3 a = μ' a := fun a ha => by
      have hlt : a < fr := by have := h.mn_cnt; have := h.cnt_fr; omega
      rw [hk3 a ⟨hlt, Or.inl (by omega)⟩, hk2 a ⟨hlt, Or.inl (by omega)⟩, hk1 a ⟨hlt, Or.inl ha⟩]
    have hKeep3_hi : ∀ a, mn + 4 * nn ≤ a → a < fr → μ3 a = μ' a := fun a ha1 ha2 => by
      rw [hk3 a ⟨ha2, Or.inr (by omega)⟩, hk2 a ⟨ha2, Or.inr (by omega)⟩, hk1 a ⟨ha2, Or.inr (by omega)⟩]
    have hidxN : cntBuf + idx * nn + nn ≤ fr := by
      have : (idx + 1) * nn ≤ psLen * nn := Nat.mul_le_mul_right nn hidx
      rw [Nat.add_mul, Nat.one_mul] at this
      have hcf := h.cnt_fr; rw [← hnn_def] at hcf; omega
    have hciPre : CountInst.Pre ci μ3 fr := by
      have hmnc := h.mn_cnt; rw [← hnn_def] at hmnc
      have hom := h.ones_mn; rw [← hnn_def] at hom
      refine ⟨h.n_pos, hM_pos, by dsimp [ci, XM]; simp [nn], by dsimp [ci, YM]; simp [nn],
        by dsimp [ci, ZM]; simp [nn], by dsimp [ci, ON]; simp [nn], by dsimp [ci, ON]; simp [nn],
        ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
        by dsimp [ci]; omega, by dsimp [ci]; omega, by dsimp [ci]; omega,
        by dsimp [ci]; omega, by dsimp [ci]; omega, by dsimp [ci]; omega⟩
      · intro o ho; dsimp [ci] at ho ⊢; simp only [XM, List.length_map, List.length_range] at ho
        have hlt : mn + nn + o < fr := by omega
        rw [hk3 (mn + nn + o) ⟨hlt, Or.inl (by omega)⟩, hk2 (mn + nn + o) ⟨hlt, Or.inl (by omega)⟩,
          hsegX1 o (by simp; exact ho)]
        simp [XM, add_zero, hkept (x + o) (by have := h.belowX; omega), Seg.getD h.segX (by rw [h.lenX]; exact ho)]
      · intro o ho; dsimp [ci] at ho ⊢; simp only [YM, List.length_map, List.length_range] at ho
        have hlt : mn + 2 * nn + o < fr := by omega
        rw [hk3 (mn + 2 * nn + o) ⟨hlt, Or.inl (by omega)⟩, hsegY2 o (by simp; exact ho)]
        simp [YM, add_zero, hk1 (y + o) ⟨by have := h.belowY; omega, Or.inl (by have := h.belowY; omega)⟩,
          hkept (y + o) (by have := h.belowY; omega), Seg.getD h.segY (by rw [h.lenY]; exact ho)]
      · intro o ho; dsimp [ci] at ho ⊢; simp only [ZM, List.length_map, List.length_range] at ho
        rw [hsegZ3 o (by simp; exact ho)]
        simp [ZM, add_zero, hk2 (z + o) ⟨by have := h.belowZ; omega, Or.inl (by have := h.belowZ; omega)⟩,
          hk1 (z + o) ⟨by have := h.belowZ; omega, Or.inl (by have := h.belowZ; omega)⟩,
          hkept (z + o) (by have := h.belowZ; omega), Seg.getD h.segZ (by rw [h.lenZ]; exact ho)]
      · intro o ho; dsimp [ci] at ho ⊢; simp only [ON, List.length_map, List.length_range] at ho
        rw [hKeep3_lo (ones + o) (by omega), hones o ho]; simp [ON]
      · intro o ho; dsimp [ci] at ho ⊢; simp only [ON, List.length_map, List.length_range] at ho
        rw [hKeep3_lo (ones + o) (by omega), hones o ho]; simp [ON]
      · intro v hv; dsimp [ci, XM] at hv; simp only [List.mem_map, List.mem_range] at hv; rcases hv with ⟨o, _, rfl⟩
        exact ⟨Int.emod_nonneg _ (by exact_mod_cast (show Mv ≠ 0 by omega)),
          Int.emod_lt_of_pos _ (by exact_mod_cast (show 0 < Mv by omega))⟩
      · intro v hv; dsimp [ci, YM] at hv; simp only [List.mem_map, List.mem_range] at hv; rcases hv with ⟨o, _, rfl⟩
        exact ⟨Int.emod_nonneg _ (by exact_mod_cast (show Mv ≠ 0 by omega)),
          Int.emod_lt_of_pos _ (by exact_mod_cast (show 0 < Mv by omega))⟩
      · intro v hv; dsimp [ci, ZM] at hv; simp only [List.mem_map, List.mem_range] at hv; rcases hv with ⟨o, _, rfl⟩
        exact ⟨Int.emod_nonneg _ (by exact_mod_cast (show Mv ≠ 0 by omega)),
          Int.emod_lt_of_pos _ (by exact_mod_cast (show 0 < Mv by omega))⟩
      · intro v hv; dsimp [ci, ON] at hv; simp only [List.mem_map] at hv; rcases hv with ⟨_, _, rfl⟩; exact Or.inr rfl
      · intro v hv; dsimp [ci, ON] at hv; simp only [List.mem_map] at hv; rcases hv with ⟨_, _, rfl⟩; exact Or.inr rfl
    have hcallC : Meets lim P pCnt (d + 1) (countTask.args ci ++ [(fr : ℤ)]) μ3 tCnt
        (countTask.Post ci μ3 fr) := by
      obtain ⟨body, hbody, hspec⟩ := hCnt
      have he := hspec [] lim (d + 1) ci μ3 fr hciPre (h.hcntNeed r hr_mem)
      rw [List.append_nil] at he
      exact (Meets.of_body hbody he).mono_time (h.hcntT r hr_mem)
    refine Ends.callToThen hcallC ?_ ?_ (by have := h.hdepth; omega) (by simp [Expr.cost]; omega)
    swap
    · refine ⟨?_, ?_⟩
      · intro e he; simp at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [Expr.Safe, Expr.val, Op.eval, frame, setLocal, abs_le]
        all_goals (try (have := h.mn_cnt; have := h.cnt_fr; omega))
      · simp [countTask, ci, Expr.val, Op.eval, frame, setLocal]
    rintro _ μ4 ⟨hsegC4, hk4⟩
    -- minUpd(nn, cntBuf + idx * nn, mn)
    have hminU := srMinUpd_meets (lim := lim) (P := P) (d := d + 1) (μ := μ4) (N := nn)
      (src := cntBuf + idx * nn) (mn := mn) hMin hsw (by omega) (by have := h.mn_cnt; omega)
      (Or.inr (by have := h.mn_cnt; omega))
    refine Ends.callLast hminU ?_ ?_ (by have := h.hdepth; omega) (by simp [Expr.cost]; omega)
    swap
    · refine ⟨?_, ?_⟩
      · intro e he; simp at he; rcases he with rfl | rfl | rfl <;>
          simp [Expr.Safe, Expr.val, Op.eval, frame, setLocal, abs_le]
        have hmul : idx * nn ≤ psLen * nn := Nat.mul_le_mul_right nn (by omega)
        have hcf := h.cnt_fr; rw [← hnn_def] at hcf
        have hidxw : (idx : ℤ) * nn ≤ lim.word := by
          have : ((idx * nn : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast (show idx * nn ≤ lim.space by omega)
          push_cast at this; omega
        have hnn0 : (0 : ℤ) ≤ (idx : ℤ) * nn := by positivity
        omega
      · simp [Expr.val, Op.eval, frame, setLocal]
    rintro _ μ5 rfl
    -- Establish Inv (idx + 1)
    have hcnt_new : ∀ o < nn, μ4 (cntBuf + idx * nn + o) = passCard Mv o := fun o ho => by
      have h1 := hsegC4 o (by simp [countList, ci, nn]; exact ho)
      rw [h1]
      simp only [countList, List.getElem_map, List.getElem_range]
      have ho_div : o / n < n := Nat.div_lt_of_lt_mul (by rwa [← hnn_def])
      have ho_mod : o % n < n := Nat.mod_lt o h.n_pos
      exact congrArg Nat.cast (srCountAt_eq ho_div ho_mod)
    have hμ4_lo : ∀ a < mn + nn, μ4 a = μ' a := fun a ha => by
      rw [hk4 a ⟨by have := h.mn_cnt; have := h.cnt_fr; omega, Or.inl (by dsimp [ci]; have := h.mn_cnt; omega)⟩,
        hKeep3_lo a ha]
    have hμ4_cnt : ∀ a, mn + 4 * nn ≤ a → a < cntBuf + idx * nn → μ4 a = μ' a := fun a ha1 ha2 => by
      rw [hk4 a ⟨by omega, Or.inl (by dsimp [ci]; exact ha2)⟩, hKeep3_hi a ha1 (by omega)]
    dsimp only
    refine ⟨fun a ha => ?_, fun a ha1 ha2 => ?_, fun o ho => ?_, fun j hj o ho => ?_, fun o ho => ⟨fun h0 => by omega, fun _ => ?_⟩⟩
    · rw [wrote_rest (Or.inl (by have := h.ones_mn; omega)), hμ4_lo a (by have := h.ones_mn; omega)]
      exact hkept a ha
    · have hle_idx : (idx + 1) * nn ≤ psLen * nn := Nat.mul_le_mul_right nn hidx
      rw [Nat.add_mul, Nat.one_mul] at hle_idx
      rw [wrote_rest (Or.inr (by have := h.mn_cnt; omega)),
        hk4 a ⟨ha2, Or.inr (by dsimp [ci]; rw [← hnn_def]; omega)⟩,
        hKeep3_hi a (by have := h.mn_cnt; omega) ha2]
      exact hkeptHi a ha1 ha2
    · rw [wrote_rest (Or.inl (by have := h.ones_mn; omega)),
        hμ4_lo (ones + o) (by have := h.ones_mn; omega)]
      exact hones o ho
    · rw [wrote_rest (Or.inr (by have := h.mn_cnt; omega))]
      by_cases hj_eq : j = idx
      · subst hj_eq
        rw [List.getD_eq_getElem _ _ hidx_Ps]
        exact hcnt_new o ho
      · have hjlt : j < idx := by omega
        have hlt_addr : cntBuf + j * nn + o < cntBuf + idx * nn := by
          have : (j + 1) * nn ≤ idx * nn := Nat.mul_le_mul_right nn hjlt
          rw [Nat.add_mul, Nat.one_mul] at this; omega
        rw [hμ4_cnt _ (by have := h.mn_cnt; omega) hlt_addr]
        exact hcnts j hjlt o ho
    · rw [wrote_done ho, hμ4_lo (mn + o) (by omega)]
      by_cases hidx0 : idx = 0
      · subst hidx0
        have hmn_old : μ' (mn + o) = (n : ℤ) + 1 := (hmns o ho).1 rfl
        have hpc_le : μ4 (cntBuf + 0 * nn + o) ≤ (n : ℤ) := by
          rw [hcnt_new o ho]; dsimp only [passCard]
          exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)
        have hmin_eq : min (μ' (mn + o)) (μ4 (cntBuf + 0 * nn + o)) = μ4 (cntBuf + 0 * nn + o) :=
          min_eq_right (by omega)
        rw [hmin_eq]
        refine ⟨fun j hj => ?_, ⟨0, by omega, ?_⟩⟩
        · have hj0 : j = 0 := by omega
          subst hj0; rw [wrote_rest (Or.inr (by have := h.mn_cnt; omega))]
        · rw [wrote_rest (Or.inr (by have := h.mn_cnt; omega))]
      · obtain ⟨hle_old, ⟨i0, hi0, heq_old⟩⟩ := (hmns o ho).2 (by omega)
        constructor
        · intro j hj
          rw [wrote_rest (Or.inr (by have := h.mn_cnt; omega))]
          by_cases hjeq : j = idx
          · subst hjeq; exact min_le_right _ _
          · have hjlt : j < idx := by omega
            have hlt_addr : cntBuf + j * nn + o < cntBuf + idx * nn := by
              have : (j + 1) * nn ≤ idx * nn := Nat.mul_le_mul_right nn hjlt
              rw [Nat.add_mul, Nat.one_mul] at this; omega
            rw [hμ4_cnt _ (by have := h.mn_cnt; omega) hlt_addr]
            exact (min_le_left _ _).trans (hle_old j hjlt)
        · by_cases hle : μ' (mn + o) ≤ μ4 (cntBuf + idx * nn + o)
          · refine ⟨i0, by omega, ?_⟩
            rw [min_eq_left hle, wrote_rest (Or.inr (by have := h.mn_cnt; omega))]
            have hlt_addr : cntBuf + i0 * nn + o < cntBuf + idx * nn := by
              have : (i0 + 1) * nn ≤ idx * nn := Nat.mul_le_mul_right nn hi0
              rw [Nat.add_mul, Nat.one_mul] at this; omega
            rw [hμ4_cnt _ (by have := h.mn_cnt; omega) hlt_addr, heq_old]
          · refine ⟨idx, by omega, ?_⟩
            rw [min_eq_right (by omega), wrote_rest (Or.inr (by have := h.mn_cnt; omega))]
  case done =>
    rintro loc' μ' ⟨hkept, hkeptHi, hones, hcnts, hmns⟩
    refine Ends.setTo 0 ⟨hkept, hkeptHi, hones, fun idx hi o ho => ?_, fun o ho => (hmns o ho).2 h.psLen_pos⟩
      (by simp [Expr.Gives, Expr.Safe]; omega) (by simp [Expr.cost]; omega)
    have h1 := hcnts idx hi o ho
    rwa [List.getD_eq_getElem _ _ (by rw [h.lenPs]; exact hi)] at h1
  case bound =>
    intro j _ _ _ _; simp [Expr.Safe, Expr.val, frame, setLocal]

/-! ## Phase B: `R` greedy halving rounds -/

/-- `filterPhaseB(nn, Mpar, thr, R, psBase, psLen, act, cntBuf, mn, clsOut, modOut)`
Locals: 0 nn, 1 Mpar, 2 thr, 3 R, 4 psBase, 5 psLen, 6 act, 7 cntBuf, 8 mn, 9 clsOut, 10 modOut,
11 t, 12 best, 13 dummy. -/
def srFilterPhaseBBody (pBest pCov : ℕ) : Stmt :=
  .for 11 (v 3) (
    .call pBest [v 0, v 5, v 6, v 7, v 8, v 2] 12 ;;
    .store (v 10 +' v 11) (v 1 *' M (v 4 +' v 12)) ;;
    .call pCov [v 0, v 6, v 7 +' v 12 *' v 0, v 8, v 2, v 9, v 11] 13) ;;
  .set 0 (k 0)

def srFilterPhaseBT (nn psLen R : ℕ) : ℕ :=
  R * (srBestIdxT nn psLen + srCoverT nn + 100) + 50

set_option maxHeartbeats 800000 in
/-- Pure greedy halving spec for `srFilterPhaseBBody`. -/
theorem srFilterPhaseB_meets {lim : Limits} {P : Program} {d p pBest pCov pCovCnt : ℕ}
    (hp : P[p]? = some (srFilterPhaseBBody pBest pCov))
    (hBest : P[pBest]? = some (srBestIdxBody pCovCnt))
    (hCovCnt : P[pCovCnt]? = some srCountCovBody)
    (hCov : P[pCov]? = some srCoverBody)
    {μ : ℕ → ℤ} {n Mpar thr R psBase psLen act cntBuf mn clsOut modOut Mmax : ℕ}
    {Ps : List ℕ}
    (hn : 1 ≤ n) (hR : R = srR n) (hpsLen : 1 ≤ psLen) (hLenPs : Ps.length = psLen)
    (hsegPs : SegN μ psBase Ps) (hPs_le : ∀ r ∈ Ps, Mpar * r ≤ Mmax)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hw1 : (1 : ℤ) ≤ lim.word)
    (hMw : (Mmax : ℤ) ≤ lim.word) (hRw : (R : ℤ) ≤ lim.word)
    (hPs_w : (psLen : ℤ) ≤ lim.word)
    (hact_sp : act + n * n ≤ lim.space) (hcnt_sp : cntBuf + psLen * (n * n) ≤ lim.space)
    (hmn_sp : mn + n * n ≤ lim.space) (hcls_sp : clsOut + n * n ≤ lim.space)
    (hmod_sp : modOut + R ≤ lim.space) (hps_sp : psBase + psLen ≤ lim.space)
    (hd1 : act + n * n ≤ cntBuf ∨ cntBuf + psLen * (n * n) ≤ act)
    (hd2 : act + n * n ≤ mn ∨ mn + n * n ≤ act)
    (hd3 : act + n * n ≤ clsOut ∨ clsOut + n * n ≤ act)
    (hd4 : clsOut + n * n ≤ cntBuf ∨ cntBuf + psLen * (n * n) ≤ clsOut)
    (hd5 : clsOut + n * n ≤ mn ∨ mn + n * n ≤ clsOut)
    (hd6 : modOut + R ≤ act ∨ act + n * n ≤ modOut)
    (hd7 : modOut + R ≤ cntBuf ∨ cntBuf + psLen * (n * n) ≤ modOut)
    (hd8 : modOut + R ≤ mn ∨ mn + n * n ≤ modOut)
    (hd9 : modOut + R ≤ clsOut ∨ clsOut + n * n ≤ modOut)
    (hd10 : modOut + R ≤ psBase ∨ psBase + psLen ≤ modOut)
    (hd11 : act + n * n ≤ psBase ∨ psBase + psLen ≤ act)
    (hd12 : clsOut + n * n ≤ psBase ∨ psBase + psLen ≤ clsOut)
    (hsum : ∀ o < n * n, |μ (mn + o) + (thr : ℤ)| + 1 ≤ lim.word)
    (hhalf : ∀ o < n * n, μ (act + o) = 1 →
      psLen ≤ 2 * ((Finset.range psLen).filter fun idx =>
        μ (cntBuf + idx * (n * n) + o) ≤ μ (mn + o) + (thr : ℤ)).card)
    (hd : d + 2 ≤ lim.depth) :
    Meets lim P p d [(n * n : ℕ), Mpar, thr, R, psBase, psLen, act, cntBuf, mn, clsOut, modOut] μ
      (srFilterPhaseBT (n * n) psLen R)
      fun _ μ' =>
        (∀ o < n * n, μ (act + o) = 1 →
          μ' (act + o) = 0 ∧
          ∃ t < R, μ' (clsOut + o) = (t : ℤ) ∧
            ∃ idx, ∃ (hi : idx < psLen),
              μ' (modOut + t) = ((Mpar * Ps[idx]'(by rw [hLenPs]; exact hi) : ℕ) : ℤ) ∧
              μ (cntBuf + idx * (n * n) + o) ≤ μ (mn + o) + (thr : ℤ)) ∧
        (∀ t < R, ∃ idx, ∃ (hi : idx < psLen),
          μ' (modOut + t) = ((Mpar * Ps[idx]'(by rw [hLenPs]; exact hi) : ℕ) : ℤ)) ∧
        (∀ o < n * n, μ (act + o) ≠ 1 → μ' (clsOut + o) = μ (clsOut + o)) ∧
        (∀ a, Outside act (n * n) a → Outside clsOut (n * n) a → Outside modOut R a → μ' a = μ a) := by
  apply Meets.of_body hp
  unfold srFilterPhaseBBody srFilterPhaseBT
  set nn := n * n with hnn_def
  let activeSet : (ℕ → ℤ) → Finset ℕ := fun m => (Finset.range nn).filter fun o => m (act + o) = 1
  let Inv : ℕ → (ℕ → ℤ) → Prop := fun j μ' =>
    (∀ o < nn, μ' (act + o) = 1 → μ (act + o) = 1) ∧
    (∀ o < nn, μ (act + o) = 1 → μ' (act + o) ≠ 1 →
      μ' (act + o) = 0 ∧
      ∃ t < j, μ' (clsOut + o) = (t : ℤ) ∧
        ∃ idx, ∃ (hi : idx < psLen),
          μ' (modOut + t) = ((Mpar * Ps[idx]'(by rw [hLenPs]; exact hi) : ℕ) : ℤ) ∧
          μ (cntBuf + idx * nn + o) ≤ μ (mn + o) + (thr : ℤ)) ∧
    (∀ t < j, ∃ idx, ∃ (hi : idx < psLen),
      μ' (modOut + t) = ((Mpar * Ps[idx]'(by rw [hLenPs]; exact hi) : ℕ) : ℤ)) ∧
    (∀ o < nn, μ (act + o) ≠ 1 → μ' (clsOut + o) = μ (clsOut + o)) ∧
    (activeSet μ').card * 2 ^ j ≤ nn ∧
    (∀ a, Outside act nn a → Outside clsOut nn a → Outside modOut R a → μ' a = μ a)
  let Tstep := srBestIdxT nn psLen + srCoverT nn + 80
  have hTstep_le : R * (1 + Tstep + 7) + 1 + 5 + 10 ≤
      R * (srBestIdxT nn psLen + srCoverT nn + 100) + 50 := by
    have h1 : 1 + Tstep + 7 ≤ srBestIdxT nn psLen + srCoverT nn + 100 := by dsimp [Tstep]; omega
    have h2 := Nat.mul_le_mul_left R h1
    omega
  refine Ends.next (R * (1 + Tstep + 7) + 1 + 5)
    (Ends.forScratch [12, 13] Inv R Tstep ?start ?round ?done ?bound
      (by simp) (by simp) (by omega) le_rfl)
    (by omega)
  case start =>
    refine ⟨fun _ _ h => h, fun _ _ h1 h2 => (h2 h1).elim, fun _ h => (Nat.not_lt_zero _ h).elim,
      fun _ _ _ => rfl,
      by simp only [pow_zero, mul_one]; exact (Finset.card_filter_le _ _).trans (by simp),
      fun _ _ _ _ => rfl⟩
  case round =>
    rintro t loc' μ' ht ⟨hact_sub, hcov_done, hmods, hcls_keep, hcard, hout⟩
    simp only [refreshLocals]
    have hread_cnt : ∀ idx < psLen, ∀ o < nn, μ' (cntBuf + idx * nn + o) = μ (cntBuf + idx * nn + o) := by
      intro idx hidx o ho
      have hlt : idx * nn + o < psLen * nn := by
        have : (idx + 1) * nn ≤ psLen * nn := Nat.mul_le_mul_right nn hidx
        rw [Nat.add_mul, Nat.one_mul] at this; omega
      exact hout _ (by rcases hd1 with h | h <;> [exact Or.inr (by omega); exact Or.inl (by omega)])
        (by rcases hd4 with h | h <;> [exact Or.inr (by omega); exact Or.inl (by omega)])
        (by rcases hd7 with h | h <;> [exact Or.inr (by omega); exact Or.inl (by omega)])
    have hread_mn : ∀ o < nn, μ' (mn + o) = μ (mn + o) := fun o ho =>
      hout _ (by rcases hd2 with h | h <;> [exact Or.inr (by omega); exact Or.inl (by omega)])
        (by rcases hd5 with h | h <;> [exact Or.inr (by omega); exact Or.inl (by omega)])
        (by rcases hd8 with h | h <;> [exact Or.inr (by omega); exact Or.inl (by omega)])
    have hread_ps : ∀ idx < psLen, μ' (psBase + idx) = μ (psBase + idx) := fun idx hidx =>
      hout _ (by rcases hd11 with h | h <;> [exact Or.inr (by omega); exact Or.inl (by omega)])
        (by rcases hd12 with h | h <;> [exact Or.inr (by omega); exact Or.inl (by omega)])
        (by rcases hd10 with h | h <;> [exact Or.inr (by omega); exact Or.inl (by omega)])
    have hsum' : ∀ o < nn, |μ' (mn + o) + (thr : ℤ)| + 1 ≤ lim.word := fun o ho => by
      rw [hread_mn o ho]; exact hsum o ho
    -- 1. call bestIdx
    have hbi := srBestIdx_meets (lim := lim) (P := P) (d := d + 1) (μ := μ') hBest hCovCnt
      hpsLen hPs_w hsw hw1 hact_sp hcnt_sp hmn_sp hsum' (by omega)
    refine Ends.callToThen hbi ?_ ?_ (by omega) (by simp [Expr.cost]; omega)
    swap
    · exact ⟨by intro e he; simp at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [Expr.Safe],
        by simp [Expr.val, frame, setLocal, List.getD_cons_zero, List.getD_cons_succ]⟩
    rintro _ μ1 ⟨best, hbest, rfl, hμ1, hmax⟩
    subst μ1
    -- 2. store modOut[t] := Mpar * mem[psBase + best]
    have hbest_Ps : best < Ps.length := by rw [hLenPs]; exact hbest
    set r := Ps[best]'hbest_Ps with hr_def
    have hr_read : μ' (psBase + best) = (r : ℤ) := by
      rw [hread_ps best hbest]
      have h1 := hsegPs best (by simp; exact hbest_Ps)
      rw [List.getElem_map] at h1
      exact h1
    have hMr_w : ((Mpar * r : ℕ) : ℤ) ≤ lim.word :=
      (Nat.cast_le.mpr (hPs_le r (List.getElem_mem hbest_Ps))).trans hMw
    refine Ends.storeToThen (modOut + t) ((Mpar * r : ℕ) : ℤ) ?_ ?_ (by simp [Expr.cost]; omega)
    swap
    · simp only [Expr.Gives, Expr.Safe, Expr.val, Op.eval, frame, setLocal, Limits.Addr, abs_le,
        List.getD_cons_zero, List.getD_cons_succ]
      have e1 : ((psBase : ℤ) + best).toNat = psBase + best := by omega
      rw [e1, hr_read]
      have hMnn : (0 : ℤ) ≤ (Mpar : ℤ) * r := by positivity
      have hMw' : (Mpar : ℤ) * r ≤ lim.word := by push_cast at hMr_w; exact hMr_w
      exact ⟨⟨⟨trivial, trivial, by omega⟩, by push_cast; ring⟩,
        ⟨⟨trivial, ⟨⟨trivial, trivial, by omega⟩, by omega⟩, ⟨by omega, hMw'⟩⟩, by push_cast; rfl⟩,
        by omega⟩
    set μ2 := Function.update μ' (modOut + t) ((Mpar * r : ℕ) : ℤ) with hμ2_def
    have hμ2_act : ∀ o < nn, μ2 (act + o) = μ' (act + o) := fun o ho =>
      Function.update_of_ne (by rcases hd6 with h | h <;> omega) _ _
    have hμ2_cnt : ∀ idx < psLen, ∀ o < nn, μ2 (cntBuf + idx * nn + o) = μ (cntBuf + idx * nn + o) := by
      intro idx hidx o ho
      have hlt : idx * nn + o < psLen * nn := by
        have : (idx + 1) * nn ≤ psLen * nn := Nat.mul_le_mul_right nn hidx
        rw [Nat.add_mul, Nat.one_mul] at this; omega
      simp only [hμ2_def]
      rw [Function.update_of_ne (by rcases hd7 with h | h <;> omega), hread_cnt idx hidx o ho]
    have hμ2_mn : ∀ o < nn, μ2 (mn + o) = μ (mn + o) := fun o ho => by
      simp only [hμ2_def]
      rw [Function.update_of_ne (by rcases hd8 with h | h <;> omega), hread_mn o ho]
    -- 3. call cover
    have hbest_sp : cntBuf + best * nn + nn ≤ lim.space := by
      have : (best + 1) * nn ≤ psLen * nn := Nat.mul_le_mul_right nn hbest
      rw [Nat.add_mul, Nat.one_mul] at this; omega
    have hbd1 : act + nn ≤ cntBuf + best * nn ∨ cntBuf + best * nn + nn ≤ act := by
      have : (best + 1) * nn ≤ psLen * nn := Nat.mul_le_mul_right nn hbest
      rw [Nat.add_mul, Nat.one_mul] at this
      rcases hd1 with h | h <;> [exact Or.inl (by omega); exact Or.inr (by omega)]
    have hbd4 : clsOut + nn ≤ cntBuf + best * nn ∨ cntBuf + best * nn + nn ≤ clsOut := by
      have : (best + 1) * nn ≤ psLen * nn := Nat.mul_le_mul_right nn hbest
      rw [Nat.add_mul, Nat.one_mul] at this
      rcases hd4 with h | h <;> [exact Or.inl (by omega); exact Or.inr (by omega)]
    have hcv := srCover_meets (lim := lim) (P := P) (d := d + 1) (μ := μ2)
      (cnt := cntBuf + best * nn) (thr := thr) (clsVal := t) hCov hsw hw1
      (by rw [abs_of_nonneg (by positivity)]; omega)
      hact_sp hbest_sp hmn_sp hcls_sp hbd1 hd2 hd3 hbd4 hd5
      (fun o ho => by rw [hμ2_mn o ho]; exact hsum o ho)
    refine Ends.callLast hcv ?_ ?_ (by omega) (by simp [Expr.cost]; omega)
    swap
    · refine ⟨?_, ?_⟩
      · intro e he; simp at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [Expr.Safe, Expr.val, Op.eval, frame, setLocal, abs_le, List.getD_cons_zero, List.getD_cons_succ]
        have hmul : best * nn ≤ psLen * nn := Nat.mul_le_mul_right nn (by omega)
        have hbw : (best : ℤ) * nn ≤ lim.word := by
          have : ((best * nn : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast (show best * nn ≤ lim.space by omega)
          push_cast at this; omega
        have hnn0 : (0 : ℤ) ≤ (best : ℤ) * nn := by positivity
        omega
      · simp [Expr.val, Op.eval, frame, setLocal]
    rintro _ μ3 ⟨hcv_res, hcv_out⟩
    -- Establish Inv (t + 1)
    have hμ3_mod : ∀ t' < t + 1, μ3 (modOut + t') = μ2 (modOut + t') := fun t' ht' =>
      hcv_out (modOut + t') ⟨by rcases hd6 with h | h <;> [exact Or.inl (by omega); exact Or.inr (by omega)],
        by rcases hd9 with h | h <;> [exact Or.inl (by omega); exact Or.inr (by omega)]⟩
    have hμ3_mod_lt : ∀ t' < t, μ3 (modOut + t') = μ' (modOut + t') := fun t' ht' => by
      rw [hμ3_mod t' (by omega)]; simp only [hμ2_def]; rw [Function.update_of_ne (by omega)]
    -- Halving bound via srGreedy_exists_half
    have hhalve : 2 * (activeSet μ3).card ≤ (activeSet μ').card := by
      have hcov_card : (activeSet μ').card ≤ 2 * srCovCount μ' nn act (cntBuf + best * nn) mn thr := by
        have hgood_half : ∀ o ∈ activeSet μ',
            (Finset.range psLen).card ≤ 2 * ((Finset.range psLen).filter fun idx =>
              μ (cntBuf + idx * nn + o) ≤ μ (mn + o) + (thr : ℤ)).card := by
          intro o ho
          simp only [activeSet, mem_filter, mem_range] at ho
          rw [Finset.card_range]
          exact hhalf o ho.1 (hact_sub o ho.1 ho.2)
        obtain ⟨idx0, hidx0, hcov0⟩ := srGreedy_exists_half (Finset.nonempty_range_iff.mpr (by omega))
          (fun idx o => μ (cntBuf + idx * nn + o) ≤ μ (mn + o) + (thr : ℤ)) hgood_half
        have hidx0_lt : idx0 < psLen := Finset.mem_range.mp hidx0
        have heq_cov : ((activeSet μ').filter fun o =>
            μ (cntBuf + idx0 * nn + o) ≤ μ (mn + o) + (thr : ℤ)).card =
            srCovCount μ' nn act (cntBuf + idx0 * nn) mn thr := by
          unfold srCovCount activeSet
          congr 1; ext o
          simp only [mem_filter, mem_range]
          constructor
          · rintro ⟨⟨ho, ha⟩, hc⟩; refine ⟨ho, ha, ?_⟩
            rw [hread_cnt idx0 hidx0_lt o ho, hread_mn o ho]; exact hc
          · rintro ⟨ho, ha, hc⟩; refine ⟨⟨ho, ha⟩, ?_⟩
            rw [← hread_cnt idx0 hidx0_lt o ho, ← hread_mn o ho]; exact hc
        have h1 := hmax idx0 hidx0_lt
        omega
      have hsplit_act : (activeSet μ3).card + srCovCount μ' nn act (cntBuf + best * nn) mn thr =
          (activeSet μ').card := by
        unfold srCovCount
        rw [← Finset.card_union_of_disjoint]
        · congr 1; ext o
          simp only [activeSet, mem_union, mem_filter, mem_range]
          constructor
          · rintro (⟨ho, ha3⟩ | ⟨ho, ha', _⟩)
            · have hc := hcv_res o ho
              rw [hμ2_act o ho] at hc
              by_cases hg : μ' (act + o) = 1 ∧ μ2 (cntBuf + best * nn + o) ≤ μ2 (mn + o) + (thr : ℤ)
              · simp only [hg, ↓reduceIte] at hc; omega
              · simp only [hg, ↓reduceIte] at hc; exact ⟨ho, by omega⟩
            · exact ⟨ho, ha'⟩
          · rintro ⟨ho, ha'⟩
            have hc := hcv_res o ho
            rw [hμ2_act o ho, hμ2_cnt best hbest o ho, hμ2_mn o ho] at hc
            by_cases hg : μ (cntBuf + best * nn + o) ≤ μ (mn + o) + (thr : ℤ)
            · right; refine ⟨ho, ha', ?_⟩
              rw [hread_cnt best hbest o ho, hread_mn o ho]; exact hg
            · left; simp only [ha', hg, and_false, ↓reduceIte] at hc
              exact ⟨ho, by omega⟩
        · rw [Finset.disjoint_left]
          intro o ho3 hoc
          simp only [activeSet, mem_filter, mem_range] at ho3 hoc
          have hc := hcv_res o ho3.1
          rw [hμ2_act o ho3.1, hμ2_cnt best hbest o ho3.1, hμ2_mn o ho3.1] at hc
          rw [hread_cnt best hbest o ho3.1, hread_mn o ho3.1] at hoc
          simp only [hoc.2.1, hoc.2.2, and_self, ↓reduceIte] at hc
          omega
      omega
    dsimp only
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro o ho ha3
      have hc := hcv_res o ho
      rw [hμ2_act o ho] at hc
      by_cases hg : μ' (act + o) = 1 ∧ μ2 (cntBuf + best * nn + o) ≤ μ2 (mn + o) + (thr : ℤ)
      · exact hact_sub o ho hg.1
      · simp only [hg, ↓reduceIte] at hc; exact hact_sub o ho (by omega)
    · intro o ho ha0 ha3
      have hc := hcv_res o ho
      rw [hμ2_act o ho, hμ2_cnt best hbest o ho, hμ2_mn o ho] at hc
      by_cases ha' : μ' (act + o) = 1
      · by_cases hg : μ (cntBuf + best * nn + o) ≤ μ (mn + o) + (thr : ℤ)
        · simp only [ha', hg, and_self, ↓reduceIte] at hc
          refine ⟨hc.1, t, by omega, hc.2, best, hbest, ?_, hg⟩
          rw [hμ3_mod t (by omega)]; simp [hμ2_def, hr_def]
        · simp only [ha', hg, and_false, ↓reduceIte] at hc; omega
      · obtain ⟨ha'0, t0, ht0, hcls0, idx0, hidx0, hmod0, hle0⟩ := hcov_done o ho ha0 ha'
        simp only [ha', false_and, ↓reduceIte] at hc
        refine ⟨by omega, t0, by omega, ?_, idx0, hidx0, ?_, hle0⟩
        · rw [hc.2]; simp only [hμ2_def]
          rw [Function.update_of_ne (by rcases hd9 with h | h <;> omega), hcls0]
        · rw [hμ3_mod_lt t0 ht0, hmod0]
    · intro t' ht'
      by_cases hteq : t' = t
      · subst t'
        refine ⟨best, hbest, ?_⟩
        rw [hμ3_mod t (by omega)]; simp [hμ2_def, hr_def]
      · obtain ⟨idx0, hidx0, hmod0⟩ := hmods t' (by omega)
        exact ⟨idx0, hidx0, by rw [hμ3_mod_lt t' (by omega), hmod0]⟩
    · intro o ho hne
      have hc := hcv_res o ho
      rw [hμ2_act o ho] at hc
      have hne' : μ' (act + o) ≠ 1 := fun h1 => hne (hact_sub o ho h1)
      simp only [hne', false_and, ↓reduceIte] at hc
      rw [hc.2]; simp only [hμ2_def]
      rw [Function.update_of_ne (by rcases hd9 with h | h <;> omega), hcls_keep o ho hne]
    · calc (activeSet μ3).card * 2 ^ (t + 1) = (2 * (activeSet μ3).card) * 2 ^ t := by rw [pow_succ]; ring
        _ ≤ (activeSet μ').card * 2 ^ t := Nat.mul_le_mul_right _ hhalve
        _ ≤ nn := hcard
    · intro a ha1 ha2 ha3
      rw [hcv_out a ⟨ha1, ha2⟩]; simp only [hμ2_def]
      rw [Function.update_of_ne (by simp only [Outside] at ha3; rcases ha3 with h | h <;> omega)]
      exact hout a ha1 ha2 ha3
  case done =>
    rintro loc' μ' ⟨_, hcov_done, hmods, hcls_keep, hcard, hout⟩
    have hact_zero : (activeSet μ').card = 0 := by
      have hlt : nn < 2 ^ R := by
        rw [hR]; unfold srR
        have h1 : n < 2 ^ srB n := Nat.lt_pow_succ_log_self (by norm_num) n
        rw [two_mul, pow_add]; exact Nat.mul_lt_mul'' h1 h1
      by_contra hne
      have h1 : 1 ≤ (activeSet μ').card := by omega
      have h2 : 2 ^ R ≤ (activeSet μ').card * 2 ^ R := Nat.le_mul_of_pos_left _ h1
      omega
    refine Ends.setTo 0 ⟨fun o ho ha0 => ?_, hmods, hcls_keep, hout⟩
      (by simp [Expr.Gives, Expr.Safe]; omega) (by simp [Expr.cost]; omega)
    have hnot1 : μ' (act + o) ≠ 1 := by
      intro h1
      have hmem : o ∈ activeSet μ' := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ho, h1⟩
      have := Finset.card_pos.mpr ⟨o, hmem⟩
      omega
    exact hcov_done o ho ha0 hnot1
  case bound =>
    intro j _ _ _ _; simp [Expr.Safe, Expr.val, frame]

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
# Shared-Rows Outer Reduction: Quotient Listing per Class (`srListOneS` & `srListClass`)

- `srListOneSBody`: for a fixed prime `s ∈ S` with `M = s * P` and `tmpX = X mod M`, `tmpY = Y mod M`
  already prepared, loops `b ∈ {1, ..., s - 1}` and `l ∈ {0, 1}`, calling `srModArr` on `Z` and
  `listTask` at the power-of-two cyclic order `q` with cap `F2`, appending triples to `trBuf`.
- `srListClassBody`: for one Pass-2 class with modulus `P` and request mask `RQ`:
  1. computes `total[o] := #{k < n : srPass P ...}` on `RQ[o] = 1` via `countTask` + `FlD.mergeBody`;
  2. loops `si < sLen` calling `srModArr` on `X, Y` and `srListOneSBody`.
  By `srFalse_iff_quotient`, the appended triples cover EVERY false pass `(i, j, k)` with
  `RQ(i, j) = 1`, and every appended triple IS a false pass with `RQ(i, j) = 1`.
-/

namespace APSPResearch
namespace Modular

open Light Finset

/-! ## Helper lemmas for `encTriples` and `listSols` -/

theorem encTriples_append (L1 L2 : List (ℕ × ℕ × ℕ)) :
    encTriples (L1 ++ L2) = encTriples L1 ++ encTriples L2 := by
  simp [encTriples, List.flatMap_append]

theorem encTriples_length (L : List (ℕ × ℕ × ℕ)) : (encTriples L).length = 3 * L.length := by
  induction L with
  | nil => simp [encTriples]
  | cons a t ih => simp [encTriples, ih]; omega

theorem seg_append_triples {μ : ℕ → ℤ} {base : ℕ} {L1 L2 : List (ℕ × ℕ × ℕ)}
    (h1 : Seg μ base (encTriples L1)) (h2 : Seg μ (base + 3 * L1.length) (encTriples L2)) :
    Seg μ base (encTriples (L1 ++ L2)) := by
  rw [encTriples_append]
  intro i hi
  rw [List.length_append, encTriples_length, encTriples_length] at hi
  by_cases hlt : i < 3 * L1.length
  · rw [List.getElem_append_left (by rw [encTriples_length]; exact hlt)]
    exact h1 i (by rw [encTriples_length]; exact hlt)
  · rw [List.getElem_append_right (by rw [encTriples_length]; omega)]
    have hidx : i - 3 * L1.length < (encTriples L2).length := by rw [encTriples_length]; omega
    have h := h2 (i - 3 * L1.length) hidx
    rw [show base + 3 * L1.length + (i - 3 * L1.length) = base + i by omega] at h
    convert h using 2
    rw [encTriples_length]

/-- `listSols` for one `(s, b, l)` quotient-listing call. -/
def srQuotSols (n P s b l q : ℕ) (X Y Z RQ : List ℤ) : Finset (ℕ × ℕ × ℕ) :=
  ((Finset.range n) ×ˢ (Finset.range n) ×ˢ (Finset.range n)).filter fun t =>
    mget RQ n t.1 t.2.1 = 1 ∧
    (mget X n t.1 t.2.2 % ((s * P : ℕ) : ℤ) + mget Y n t.2.2 t.2.1 % ((s * P : ℕ) : ℤ) -
      (((mget Z n t.1 t.2.1 + (b : ℤ) * P) % ((s * P : ℕ) : ℤ)) + (l : ℤ) * (s * P : ℕ))) % (q : ℤ) = 0

theorem srQuotSols_eq_listSols {n q K P s b l : ℕ} {tx ty tz on rq out outLen : ℕ}
    {X Y Z RQ : List ℤ} :
    listSols ⟨n, q, K, tx, ty, tz, on, on, rq, out, outLen,
      (List.range (n * n)).map (fun o => X.getD o 0 % ((s * P : ℕ) : ℤ)),
      (List.range (n * n)).map (fun o => Y.getD o 0 % ((s * P : ℕ) : ℤ)),
      (List.range (n * n)).map (fun o => (Z.getD o 0 + (b : ℤ) * P) % ((s * P : ℕ) : ℤ) + (l : ℤ) * (s * P : ℕ)),
      (List.range (n * n)).map (fun _ => 1),
      (List.range (n * n)).map (fun _ => 1),
      RQ⟩ = srQuotSols n P s b l q X Y Z RQ := by
  unfold listSols srQuotSols
  ext t
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  refine and_congr_right fun ⟨hi, hj, hk⟩ => ?_
  have h1 : t.1 * n + t.2.2 < n * n := by
    have : (t.1 + 1) * n ≤ n * n := Nat.mul_le_mul_right n hi
    rw [Nat.add_mul, Nat.one_mul] at this; omega
  have h2 : t.2.2 * n + t.2.1 < n * n := by
    have : (t.2.2 + 1) * n ≤ n * n := Nat.mul_le_mul_right n hk
    rw [Nat.add_mul, Nat.one_mul] at this; omega
  have h3 : t.1 * n + t.2.1 < n * n := by
    have : (t.1 + 1) * n ≤ n * n := Nat.mul_le_mul_right n hi
    rw [Nat.add_mul, Nat.one_mul] at this; omega
  have hm : ∀ (f : ℕ → ℤ) (idx : ℕ), idx < n * n →
      ((List.range (n * n)).map f).getD idx 0 = f idx := fun f idx hidx => by
    rw [List.getD_eq_getElem _ _ (by simp; exact hidx)]
    simp [List.getElem_map, List.getElem_range]
  simp only [mget, hm _ _ h1, hm _ _ h2, hm _ _ h3, true_and]

theorem srQuotSols_sub_false {n P s b l q : ℕ} (hP : 1 ≤ P) (hs : 1 ≤ s) (hb1 : 1 ≤ b) (hbs : b < s)
    (hl : l < 2) (hq : 2 * (s * P) ≤ q) {X Y Z RQ : List ℤ} {t : ℕ × ℕ × ℕ}
    (ht : t ∈ srQuotSols n P s b l q X Y Z RQ) :
    t.1 < n ∧ t.2.1 < n ∧ t.2.2 < n ∧ mget RQ n t.1 t.2.1 = 1 ∧
      srFalse P (mget X n t.1 t.2.2) (mget Y n t.2.2 t.2.1) (mget Z n t.1 t.2.1) := by
  simp only [srQuotSols, mem_filter, mem_product, mem_range] at ht
  obtain ⟨⟨hi, hj, hk⟩, hrq, hmod⟩ := ht
  refine ⟨hi, hj, hk, hrq, ?_⟩
  have hsP : 1 ≤ s * P := Nat.mul_pos hs hP
  have hcong := (srQuotient_lift_iff hsP hq).mpr ⟨l, hl, hmod⟩
  obtain ⟨u, hu⟩ := Int.dvd_iff_emod_eq_zero.mpr hcong
  constructor
  · unfold srPass; rw [← Int.dvd_iff_emod_eq_zero]
    refine ⟨(s : ℤ) * u + b, ?_⟩; push_cast at hu; linarith
  · intro heq
    have h1 : (P : ℤ) * (-(b : ℤ)) = (P : ℤ) * ((s : ℤ) * u) := by push_cast at hu; linarith
    have h2 : -(b : ℤ) = (s : ℤ) * u :=
      mul_left_cancel₀ (by exact_mod_cast (show P ≠ 0 by omega)) h1
    have h3 : s ∣ b := Int.natCast_dvd_natCast.mp ⟨-u, by linarith⟩
    have h4 : s ≤ b := Nat.le_of_dvd (by omega) h3
    omega

theorem srQuotSols_cap {n P s b l q F2 : ℕ} (hP : 1 ≤ P) (hs : 1 ≤ s) (hb1 : 1 ≤ b) (hbs : b < s)
    (hl : l < 2) (hq : 2 * (s * P) ≤ q) {X Y Z RQ : List ℤ}
    (hcap : ∀ i < n, ∀ j < n, mget RQ n i j = 1 →
      ((Finset.range n).filter fun k => srFalse P (mget X n i k) (mget Y n k j) (mget Z n i j)).card ≤ F2) :
    ∀ i < n, ∀ j < n, mget RQ n i j = 1 →
      ((srQuotSols n P s b l q X Y Z RQ).filter fun t => t.1 = i ∧ t.2.1 = j).card ≤ F2 := by
  intro i hi j hj hrq
  have hsub : ((srQuotSols n P s b l q X Y Z RQ).filter fun t => t.1 = i ∧ t.2.1 = j).card ≤
      ((Finset.range n).filter fun k => srFalse P (mget X n i k) (mget Y n k j) (mget Z n i j)).card := by
    refine Finset.card_le_card_of_injOn (fun t => t.2.2) ?_ ?_
    · intro t ht
      simp only [Finset.mem_coe, Finset.mem_filter] at ht ⊢
      obtain ⟨_, _, hk, _, hf⟩ := srQuotSols_sub_false hP hs hb1 hbs hl hq ht.1
      rw [ht.2.1, ht.2.2] at hf
      exact ⟨Finset.mem_range.mpr hk, hf⟩
    · intro t1 ht1 t2 ht2 heq
      simp only [Finset.mem_coe, Finset.mem_filter] at ht1 ht2
      ext <;> [exact ht1.2.1.trans ht2.2.1.symm; exact ht1.2.2.trans ht2.2.2.symm; exact heq]
  exact hsub.trans (hcap i hi j hj hrq)

theorem srQuotSols_card_le {n P s b l q F2 : ℕ} (hP : 1 ≤ P) (hs : 1 ≤ s) (hb1 : 1 ≤ b) (hbs : b < s)
    (hl : l < 2) (hq : 2 * (s * P) ≤ q) {X Y Z RQ : List ℤ}
    (hcap : ∀ i < n, ∀ j < n, mget RQ n i j = 1 →
      ((Finset.range n).filter fun k => srFalse P (mget X n i k) (mget Y n k j) (mget Z n i j)).card ≤ F2) :
    (srQuotSols n P s b l q X Y Z RQ).card ≤ n * n * F2 := by
  have hpart : (srQuotSols n P s b l q X Y Z RQ).card =
      ∑ p ∈ (Finset.range n) ×ˢ (Finset.range n),
        ((srQuotSols n P s b l q X Y Z RQ).filter fun t => t.1 = p.1 ∧ t.2.1 = p.2).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext t
      simp only [mem_biUnion, mem_product, mem_range, mem_filter]
      constructor
      · intro ht
        obtain ⟨hi, hj, _, _, _⟩ := srQuotSols_sub_false hP hs hb1 hbs hl hq ht
        exact ⟨(t.1, t.2.1), ⟨hi, hj⟩, ht, rfl, rfl⟩
      · rintro ⟨_, _, ht, _, _⟩; exact ht
    · intro p1 _ p2 _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro t ht1 ht2
      simp only [mem_filter] at ht1 ht2
      apply hne; ext <;> [exact ht1.2.1.symm.trans ht2.2.1; exact ht1.2.2.symm.trans ht2.2.2]
  rw [hpart]
  calc ∑ p ∈ (Finset.range n) ×ˢ (Finset.range n),
          ((srQuotSols n P s b l q X Y Z RQ).filter fun t => t.1 = p.1 ∧ t.2.1 = p.2).card
      ≤ ∑ _p ∈ (Finset.range n) ×ˢ (Finset.range n), F2 := by
        refine Finset.sum_le_sum fun p hp => ?_
        obtain ⟨hi, hj⟩ := Finset.mem_product.mp hp
        by_cases hrq : mget RQ n p.1 p.2 = 1
        · exact srQuotSols_cap hP hs hb1 hbs hl hq hcap p.1 (mem_range.mp hi) p.2 (mem_range.mp hj) hrq
        · have hempty : (srQuotSols n P s b l q X Y Z RQ).filter (fun t => t.1 = p.1 ∧ t.2.1 = p.2) = ∅ := by
            rw [Finset.filter_eq_empty_iff]
            intro t ht ⟨h1, h2⟩
            have := (srQuotSols_sub_false hP hs hb1 hbs hl hq ht).2.2.2.1
            rw [h1, h2] at this; exact hrq this
          rw [hempty, Finset.card_empty]; exact Nat.zero_le _
    _ = n * n * F2 := by simp [Finset.card_product]

/-! ## 1. `srListOneSBody`: quotient listing for a fixed prime `s` -/

/-- `listOneS(n, nn, q, F2, P, s, M, Z, tmpX, tmpY, tmpZ, ones, RQ, trBuf, trCap, bufLen, fr)`
Locals: 0 n, 1 nn, 2 q, 3 F2, 4 P, 5 s, 6 M, 7 Z, 8 tmpX, 9 tmpY, 10 tmpZ, 11 ones, 12 RQ,
13 trBuf, 14 trCap, 15 bufLen, 16 fr, 17 b0, 18 add, 19 res, 20 dummy. -/
def srListOneSBody (pMod pLst : ℕ) : Stmt :=
  .for 17 (v 5 -' k 1) (
    .set 18 ((v 17 +' k 1) *' v 4) ;;
    ((.call pMod [v 1, v 7, v 18, v 6, k 0, v 10, v 16] 20 ;;
      .call pLst [v 0, v 2, v 3, v 8, v 9, v 10, v 11, v 11, v 12,
        v 13 +' k 3 *' v 15, v 14 -' k 3 *' v 15, v 16] 19 ;;
      .set 15 (v 15 +' v 19)) ;;
     (.call pMod [v 1, v 7, v 18, v 6, v 6, v 10, v 16] 20 ;;
      .call pLst [v 0, v 2, v 3, v 8, v 9, v 10, v 11, v 11, v 12,
        v 13 +' k 3 *' v 15, v 14 -' k 3 *' v 15, v 16] 19 ;;
      .set 15 (v 15 +' v 19)))) ;;
  .set 0 (v 15)

def srListOneST (nn V s tLst : ℕ) : ℕ :=
  s * (2 * srModArrT nn V 1 + 2 * tLst + 200) + 100

structure SrOneSPre (lim : Limits) (needL : List ℕ → Need) (TL : List ℕ → ℕ) (d : ℕ)
    (μ : ℕ → ℤ) (n q F2 P s z tx ty tz ones rq trBuf trCap V : ℕ)
    (X Y Z RQ : List ℤ) (L0 : List (ℕ × ℕ × ℕ)) : Prop where
  n_pos : 1 ≤ n
  q_pow : ∃ e, q = 2 ^ e
  P_pos : 1 ≤ P
  s_ge2 : 2 ≤ s
  mod_le_q : 2 * (s * P) ≤ q
  lenX : X.length = n * n
  lenY : Y.length = n * n
  lenZ : Z.length = n * n
  lenRQ : RQ.length = n * n
  segZ : Seg μ z Z
  segTX : Seg μ tx ((List.range (n * n)).map fun o => X.getD o 0 % ((s * P : ℕ) : ℤ))
  segTY : Seg μ ty ((List.range (n * n)).map fun o => Y.getD o 0 % ((s * P : ℕ) : ℤ))
  segOnes : Seg μ ones ((List.range (n * n)).map fun _ => (1 : ℤ))
  segRQ : Seg μ rq RQ
  bitRQ : AllBit RQ
  inZ : ∀ v ∈ Z, 0 ≤ v ∧ v + ((s * P : ℕ) : ℤ) ≤ (V : ℤ)
  segL0 : Seg μ trBuf (encTriples L0)
  z_tz : z + n * n ≤ tz
  tx_tr : tx + n * n ≤ trBuf
  ty_tr : ty + n * n ≤ trBuf
  tz_tr : tz + n * n ≤ trBuf
  ones_tr : ones + n * n ≤ trBuf
  rq_tr : rq + n * n ≤ trBuf
  tz_apart_tx : tx + n * n ≤ tz ∨ tz + n * n ≤ tx
  tz_apart_ty : ty + n * n ≤ tz ∨ tz + n * n ≤ ty
  tz_apart_ones : ones + n * n ≤ tz ∨ tz + n * n ≤ ones
  tz_apart_rq : rq + n * n ≤ tz ∨ tz + n * n ≤ rq
  room : 3 * (L0.length + 2 * (s - 1) * (n * n * F2)) ≤ trCap
  hcap : ∀ i < n, ∀ j < n, mget RQ n i j = 1 →
    ((Finset.range n).filter fun k => srFalse P (mget X n i k) (mget Y n k j) (mget Z n i j)).card ≤ F2
  hsw : (lim.space : ℤ) ≤ lim.word
  hword : (4 * V + 4 * (s * P) + 16 : ℤ) ≤ lim.word
  hqw : (2 * q + 16 : ℤ) ≤ lim.word
  hsp : trBuf + trCap + (Nat.log 2 (V + 1) + 2) ≤ lim.space
  hlstNeed : (needL [n, q, F2]).Ok lim (trBuf + trCap) (d + 1)
  hdepth : d + 2 ≤ lim.depth

set_option maxHeartbeats 1200000 in
theorem srListOneS_meets {lim : Limits} {Pprog : Program} {d p pMod pLst pEmod : ℕ}
    {TL : List ℕ → ℕ} {needL : List ℕ → Need}
    (hp : Pprog[p]? = some (srListOneSBody pMod pLst))
    (hMod : Pprog[pMod]? = some (srModArrBody pEmod))
    (hEmod : Pprog[pEmod]? = some emodBody)
    (hLst : SolvesN listTask Pprog pLst TL needL)
    {μ : ℕ → ℤ} {n q F2 P s z tx ty tz ones rq trBuf trCap V : ℕ}
    {X Y Z RQ : List ℤ} {L0 : List (ℕ × ℕ × ℕ)}
    (h : SrOneSPre lim needL TL d μ n q F2 P s z tx ty tz ones rq trBuf trCap V X Y Z RQ L0) :
    Meets lim Pprog p d
      [(n : ℤ), (n * n : ℕ), q, F2, P, s, (s * P : ℕ), z, tx, ty, tz, ones, rq, trBuf, trCap,
        L0.length, (trBuf + trCap : ℕ)] μ
      (srListOneST (n * n) V s (TL [n, q, F2]))
      fun r μ' =>
        ∃ Ladd : List (ℕ × ℕ × ℕ),
          r = ((L0.length + Ladd.length : ℕ) : ℤ) ∧
          Ladd.length ≤ 2 * (s - 1) * (n * n * F2) ∧
          (∀ t ∈ Ladd, t.1 < n ∧ t.2.1 < n ∧ t.2.2 < n ∧ mget RQ n t.1 t.2.1 = 1 ∧
            srFalse P (mget X n t.1 t.2.2) (mget Y n t.2.2 t.2.1) (mget Z n t.1 t.2.1)) ∧
          (∀ b, 1 ≤ b → b < s → ∀ l < 2, ∀ t ∈ srQuotSols n P s b l q X Y Z RQ, t ∈ Ladd) ∧
          Seg μ' trBuf (encTriples (L0 ++ Ladd)) ∧
          (∀ a < trBuf, Outside tz (n * n) a → μ' a = μ a) := by
  apply Meets.of_body hp
  unfold srListOneSBody srListOneST
  set nn := n * n with hnn_def
  set Mv := s * P with hM_def
  set fr := trBuf + trCap with hfr_def
  have hM_pos : 1 ≤ Mv := Nat.mul_pos (by have := h.s_ge2; omega) h.P_pos
  have hsw := h.hsw
  have hfr_le : fr ≤ lim.space := by have := h.hsp; omega
  have h16w : (16 : ℤ) ≤ lim.word := by have := h.hword; omega
  have hMw : (2 * Mv : ℤ) ≤ lim.word := by have := h.hword; omega
  have hE : Emod.Pre lim Mv V fr := ⟨hM_pos, hsw, h.hword, h.hsp⟩
  have hmodT_mono : srModArrT nn V Mv ≤ srModArrT nn V 1 := by
    unfold srModArrT emodTime emodRounds
    have hsz : (V / Mv).size ≤ (V / 1).size := Nat.size_le_size (Nat.div_le_div_left hM_pos (by norm_num))
    have h1 : 43 * (V / Mv).size + 34 + 40 ≤ 43 * (V / 1).size + 34 + 40 := by omega
    have h2 := Nat.mul_le_mul_left nn h1; omega
  let Inv : ℕ → State → Prop := fun j σ =>
    ∃ (Ladd : List (ℕ × ℕ × ℕ)) (addv resv dumv : ℤ) (μ' : ℕ → ℤ),
      Ladd.length ≤ 2 * j * (nn * F2) ∧
      (∀ t ∈ Ladd, t.1 < n ∧ t.2.1 < n ∧ t.2.2 < n ∧ mget RQ n t.1 t.2.1 = 1 ∧
        srFalse P (mget X n t.1 t.2.2) (mget Y n t.2.2 t.2.1) (mget Z n t.1 t.2.1)) ∧
      (∀ b, 1 ≤ b → b ≤ j → ∀ l < 2, ∀ t ∈ srQuotSols n P s b l q X Y Z RQ, t ∈ Ladd) ∧
      Seg μ' trBuf (encTriples (L0 ++ Ladd)) ∧
      (∀ a < trBuf, Outside tz nn a → μ' a = μ a) ∧
      σ = ⟨frame [(n : ℤ), (nn : ℕ), q, F2, P, s, Mv, z, tx, ty, tz, ones, rq, trBuf, trCap,
        ((L0.length + Ladd.length : ℕ) : ℤ), fr, (j : ℤ), addv, resv, dumv], μ'⟩
  let Tstep := 2 * srModArrT nn V 1 + 2 * TL [n, q, F2] + 160
  have hT_le : (s - 1) * (3 + Tstep + 7) + 3 + 5 + 10 ≤
      s * (2 * srModArrT nn V 1 + 2 * TL [n, q, F2] + 200) + 100 := by
    have h1 : 3 + Tstep + 7 ≤ 2 * srModArrT nn V 1 + 2 * TL [n, q, F2] + 200 := by dsimp [Tstep]; omega
    have h2 : (s - 1) * (3 + Tstep + 7) ≤ s * (2 * srModArrT nn V 1 + 2 * TL [n, q, F2] + 200) :=
      Nat.mul_le_mul (by omega) h1
    omega
  have hs_le_M : s ≤ Mv := Nat.le_mul_of_pos_right s h.P_pos
  refine Ends.next ((s - 1) * (3 + Tstep + 7) + 3 + 5)
    (Ends.for Inv (s - 1) Tstep ?start ?round ?done ?bound (by omega)
      (by simp only [Expr.cost]; rfl))
    (by omega)
  case start =>
    refine ⟨[], 0, 0, 0, μ, by simp, fun _ h' => (List.not_mem_nil h').elim,
      fun b h1 h2 => by omega, by simpa using h.segL0, fun _ _ _ => rfl, ?_⟩
    simp only [update_frame_setLocal, setLocal, List.length_nil, Nat.add_zero]
    congr 1
    exact (frame_append_zeros [(n : ℤ), (nn : ℕ), q, F2, P, s, Mv, z, tx, ty, tz, ones, rq,
      trBuf, trCap, L0.length, fr, 0] 3).symm
  case round =>
    rintro b0 σ hb0 - ⟨Ladd, addv, resv, dumv, μ', hlen, hsub, hcov, hseg, hout, rfl⟩
    set b := b0 + 1 with hb_def
    have hb1 : 1 ≤ b := by omega
    have hbs : b < s := by have := h.s_ge2; omega
    have hadd_le : b * P ≤ Mv := Nat.mul_le_mul_right P hbs.le
    have hadd_w : ((b * P : ℕ) : ℤ) ≤ lim.word := by
      have : ((b * P : ℕ) : ℤ) ≤ Mv := by exact_mod_cast hadd_le
      omega
    -- set 18 := (b0 + 1) * P
    refine Ends.setToThen ((b * P : ℕ) : ℤ) ?_ ?_ (by simp [Expr.cost]; omega)
    swap
    · simp only [Expr.Gives, Expr.Safe, Expr.val, Op.eval, frame, abs_le,
        List.getD_cons_zero, List.getD_cons_succ]
      have h1 : (b0 : ℤ) + 1 ≤ lim.word := by
        have : (b : ℤ) ≤ Mv := by exact_mod_cast (show b ≤ Mv by nlinarith [h.P_pos])
        rw [hb_def] at this; push_cast at this; omega
      have h2 : ((b0 : ℤ) + 1) * P = ((b * P : ℕ) : ℤ) := by rw [hb_def]; push_cast; ring
      have h2' : ((b0 : ℤ) + (1 : ℕ)) * P = ((b * P : ℕ) : ℤ) := by simpa using h2
      exact ⟨⟨⟨trivial, by omega, by omega⟩, trivial, by rw [h2']; omega⟩, h2'⟩
    -- Helper to run one lift l ∈ {0, 1}
    have hOneLift : ∀ (l : ℕ) (hl : l < 2) (Lcur : List (ℕ × ℕ × ℕ)) (μcur : ℕ → ℤ)
        (hLcur_len : Lcur.length ≤ (2 * b0 + l) * (nn * F2))
        (hseg_cur : Seg μcur trBuf (encTriples (L0 ++ Lcur)))
        (hout_cur : ∀ a < trBuf, Outside tz nn a → μcur a = μ a),
        ∃ (Lnew : List (ℕ × ℕ × ℕ)),
          Lnew.length ≤ nn * F2 ∧
          (∀ t, t ∈ Lnew ↔ t ∈ srQuotSols n P s b l q X Y Z RQ) ∧
          True := fun l hl _ _ _ _ _ => by
      refine ⟨(srQuotSols n P s b l q X Y Z RQ).toList, ?_, fun t => Finset.mem_toList, trivial⟩
      rw [Finset.length_toList]
      exact srQuotSols_card_le h.P_pos (by have := h.s_ge2; omega) hb1 hbs hl h.mod_le_q h.hcap
    -- Shared helper for one (l = 0 or l = 1) modArr + listTask step
    have hLiftStep : ∀ (l : ℕ) (hl : l < 2) (Lcur : List (ℕ × ℕ × ℕ)) (μcur : ℕ → ℤ) (r0 d0 : ℤ),
        Lcur.length ≤ (2 * b0 + l) * (nn * F2) →
        Seg μcur trBuf (encTriples (L0 ++ Lcur)) →
        (∀ a < trBuf, Outside tz nn a → μcur a = μ a) →
        Ends lim Pprog d
          (.call pMod [v 1, v 7, v 18, v 6, if l = 0 then k 0 else v 6, v 10, v 16] 20 ;;
           .call pLst [v 0, v 2, v 3, v 8, v 9, v 10, v 11, v 11, v 12,
             v 13 +' k 3 *' v 15, v 14 -' k 3 *' v 15, v 16] 19 ;;
           .set 15 (v 15 +' v 19))
          ⟨frame [(n : ℤ), (nn : ℕ), q, F2, P, s, Mv, z, tx, ty, tz, ones, rq, trBuf, trCap,
            ((L0.length + Lcur.length : ℕ) : ℤ), fr, (b0 : ℤ), ((b * P : ℕ) : ℤ), r0, d0], μcur⟩
          (srModArrT nn V 1 + TL [n, q, F2] + 60)
          (fun σ' => ∃ (Lnew : List (ℕ × ℕ × ℕ)) (r1 d1 : ℤ) (μnext : ℕ → ℤ),
            Lnew.length ≤ nn * F2 ∧
            (∀ t, t ∈ Lnew ↔ t ∈ srQuotSols n P s b l q X Y Z RQ) ∧
            Seg μnext trBuf (encTriples (L0 ++ (Lcur ++ Lnew))) ∧
            (∀ a < trBuf, Outside tz nn a → μnext a = μ a) ∧
            σ' = ⟨frame [(n : ℤ), (nn : ℕ), q, F2, P, s, Mv, z, tx, ty, tz, ones, rq, trBuf, trCap,
              ((L0.length + (Lcur ++ Lnew).length : ℕ) : ℤ), fr, (b0 : ℤ), ((b * P : ℕ) : ℤ), r1, d1], μnext⟩) := by
      intro l hl Lcur μcur r0 d0 hLcur_len hseg_cur hout_cur
      have hcur_cap : 3 * (L0.length + Lcur.length) + 3 * (nn * F2) ≤ trCap := by
        have h1 : 2 * b0 + l + 1 ≤ 2 * (s - 1) := by omega
        have h2 : (2 * b0 + l + 1) * (nn * F2) ≤ 2 * (s - 1) * (nn * F2) :=
          Nat.mul_le_mul_right _ h1
        have h3 := h.room; rw [← hnn_def] at h3
        nlinarith
      -- 1. srModArr on Z
      have hvalZ : ∀ o < nn, |μcur (z + o) + ((b * P : ℕ) : ℤ)| ≤ (V : ℤ) := fun o ho => by
        rw [hout_cur (z + o) (by have := h.z_tz; have := h.tz_tr; omega) (Or.inl (by have := h.z_tz; omega)),
          h.segZ o (by rw [h.lenZ]; exact ho)]
        have hZ := h.inZ (Z[o]'(by rw [h.lenZ]; exact ho)) (List.getElem_mem _)
        have h1 : ((b * P : ℕ) : ℤ) ≤ Mv := by exact_mod_cast hadd_le
        rw [abs_of_nonneg (by omega)]; linarith
      have hmZ := (srModArr_meets (lim := lim) (P := Pprog) (d := d + 1) (μ := μcur) (N := nn)
        (src := z) (dst := tz) (M := Mv) (V := V) (fr := fr) (add := ((b * P : ℕ) : ℤ))
        (sh := (l : ℤ) * Mv) hMod hEmod hE h.z_tz (by have := h.tz_tr; omega) hvalZ
        ⟨by rw [abs_of_nonneg (by positivity)]; have : (l : ℤ) ≤ 1 := by omega
            have : (Mv : ℤ) + (l : ℤ) * Mv ≤ 2 * Mv := by nlinarith
            omega,
         by rw [abs_of_nonneg (by positivity)]; have : (l : ℤ) ≤ 1 := by omega
            have : (l : ℤ) * Mv ≤ 2 * Mv := by nlinarith
            omega⟩
        (by have := h.hdepth; omega)).mono_time hmodT_mono
      refine Ends.callToThen hmZ ?_ ?_ (by have := h.hdepth; omega) (by split_ifs <;> simp [Expr.cost] <;> omega)
      swap
      · refine ⟨?_, ?_⟩
        · intro e he; split_ifs at he <;> simp at he <;>
            rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            simp [Expr.Safe] <;> omega
        · rcases (show l = 0 ∨ l = 1 by omega) with rfl | rfl <;>
            simp [Expr.val, frame, List.getD_cons_zero, List.getD_cons_succ]
      rintro d1 μ1 ⟨hsegZ1, hk1⟩
      -- 2. Build ListInst and call listTask
      let XM := (List.range nn).map fun o => X.getD o 0 % (Mv : ℤ)
      let YM := (List.range nn).map fun o => Y.getD o 0 % (Mv : ℤ)
      let ZM := (List.range nn).map fun o => (Z.getD o 0 + (b : ℤ) * P) % (Mv : ℤ) + (l : ℤ) * Mv
      let ON := (List.range nn).map fun _ => (1 : ℤ)
      let pos := trBuf + 3 * (L0.length + Lcur.length)
      let rem := trCap - 3 * (L0.length + Lcur.length)
      let li : ListInst := ⟨n, q, F2, tx, ty, tz, ones, ones, rq, pos, rem, XM, YM, ZM, ON, ON, RQ⟩
      have hKeep1 : ∀ a < trBuf, Outside tz nn a → μ1 a = μ a := fun a ha1 ha2 => by
        rw [hk1 a ⟨by omega, ha2⟩, hout_cur a ha1 ha2]
      have hli_sols : listSols li = srQuotSols n P s b l q X Y Z RQ := srQuotSols_eq_listSols
      have hliPre : ListInst.Pre li μ1 fr := by
        refine ⟨h.n_pos, h.q_pow, by dsimp [li, XM]; simp [nn], by dsimp [li, YM]; simp [nn],
          by dsimp [li, ZM]; simp [nn], by dsimp [li, ON]; simp [nn], by dsimp [li, ON]; simp [nn],
          h.lenRQ, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, h.bitRQ,
          by dsimp [li, pos]; have := h.tx_tr; omega, by dsimp [li, pos]; have := h.ty_tr; omega,
          by dsimp [li, pos]; have := h.tz_tr; omega, by dsimp [li, pos]; have := h.ones_tr; omega,
          by dsimp [li, pos]; have := h.ones_tr; omega, by dsimp [li, pos]; have := h.rq_tr; omega,
          by dsimp [li, pos, rem, fr]; omega, ?_, ?_⟩
        · intro o ho; dsimp [li] at ho ⊢; simp only [XM, List.length_map, List.length_range] at ho
          rw [hKeep1 (tx + o) (by have := h.tx_tr; omega) (by rcases h.tz_apart_tx with h' | h' <;> [exact Or.inl (by omega); exact Or.inr (by omega)])]
          exact h.segTX o (by simp; exact ho)
        · intro o ho; dsimp [li] at ho ⊢; simp only [YM, List.length_map, List.length_range] at ho
          rw [hKeep1 (ty + o) (by have := h.ty_tr; omega) (by rcases h.tz_apart_ty with h' | h' <;> [exact Or.inl (by omega); exact Or.inr (by omega)])]
          exact h.segTY o (by simp; exact ho)
        · intro o ho; dsimp [li] at ho ⊢; simp only [ZM, List.length_map, List.length_range] at ho
          rw [hsegZ1 o (by simp; exact ho)]
          simp only [ZM, List.getElem_map, List.getElem_range]
          rw [hout_cur (z + o) (by have := h.z_tz; have := h.tz_tr; omega) (Or.inl (by have := h.z_tz; omega)),
            Seg.getD h.segZ (by rw [h.lenZ]; exact ho)]
          push_cast; rfl
        · intro o ho; dsimp [li] at ho ⊢; simp only [ON, List.length_map, List.length_range] at ho
          rw [hKeep1 (ones + o) (by have := h.ones_tr; omega) (by rcases h.tz_apart_ones with h' | h' <;> [exact Or.inl (by omega); exact Or.inr (by omega)])]
          exact h.segOnes o (by simp; exact ho)
        · intro o ho; dsimp [li] at ho ⊢; simp only [ON, List.length_map, List.length_range] at ho
          rw [hKeep1 (ones + o) (by have := h.ones_tr; omega) (by rcases h.tz_apart_ones with h' | h' <;> [exact Or.inl (by omega); exact Or.inr (by omega)])]
          exact h.segOnes o (by simp; exact ho)
        · intro o ho; dsimp [li] at ho ⊢
          rw [hKeep1 (rq + o) (by have := h.rq_tr; rw [h.lenRQ] at ho; omega)
            (by rw [h.lenRQ] at ho; rcases h.tz_apart_rq with h' | h' <;> [exact Or.inl (by omega); exact Or.inr (by omega)])]
          exact h.segRQ o ho
        · intro v hv; dsimp [li, XM] at hv; simp only [List.mem_map, List.mem_range] at hv; rcases hv with ⟨o, _, rfl⟩
          have hMne : (Mv : ℤ) ≠ 0 := by exact_mod_cast (show Mv ≠ 0 by omega)
          have hMposZ : (0 : ℤ) < Mv := by exact_mod_cast (show 0 < Mv by omega)
          have h1 := Int.emod_nonneg (X.getD o 0) hMne
          have h2 := Int.emod_lt_of_pos (X.getD o 0) hMposZ
          have h3 : (Mv : ℤ) ≤ q := by exact_mod_cast (show Mv ≤ q by have := h.mod_le_q; omega)
          exact ⟨h1, lt_of_lt_of_le h2 h3⟩
        · intro v hv; dsimp [li, YM] at hv; simp only [List.mem_map, List.mem_range] at hv; rcases hv with ⟨o, _, rfl⟩
          have hMne : (Mv : ℤ) ≠ 0 := by exact_mod_cast (show Mv ≠ 0 by omega)
          have hMposZ : (0 : ℤ) < Mv := by exact_mod_cast (show 0 < Mv by omega)
          have h1 := Int.emod_nonneg (Y.getD o 0) hMne
          have h2 := Int.emod_lt_of_pos (Y.getD o 0) hMposZ
          have h3 : (Mv : ℤ) ≤ q := by exact_mod_cast (show Mv ≤ q by have := h.mod_le_q; omega)
          exact ⟨h1, lt_of_lt_of_le h2 h3⟩
        · intro v hv; dsimp [li, ZM] at hv; simp only [List.mem_map, List.mem_range] at hv; rcases hv with ⟨o, _, rfl⟩
          have hMne : (Mv : ℤ) ≠ 0 := by exact_mod_cast (show Mv ≠ 0 by omega)
          have hMposZ : (0 : ℤ) < Mv := by exact_mod_cast (show 0 < Mv by omega)
          have h1 := Int.emod_nonneg (Z.getD o 0 + (b : ℤ) * P) hMne
          have h2 := Int.emod_lt_of_pos (Z.getD o 0 + (b : ℤ) * P) hMposZ
          have h3 : 2 * (Mv : ℤ) ≤ q := by exact_mod_cast h.mod_le_q
          have hl1 : (l : ℤ) ≤ 1 := by omega
          have hl0 : (0 : ℤ) ≤ l := by positivity
          have : (l : ℤ) * Mv ≤ Mv := by nlinarith
          exact ⟨by nlinarith, by linarith⟩
        · intro v hv; dsimp [li, ON] at hv; simp only [List.mem_map] at hv; rcases hv with ⟨_, _, rfl⟩; exact Or.inr rfl
        · intro v hv; dsimp [li, ON] at hv; simp only [List.mem_map] at hv; rcases hv with ⟨_, _, rfl⟩; exact Or.inr rfl
        · intro i hi j hj hrq; rw [hli_sols]
          exact srQuotSols_cap h.P_pos (by have := h.s_ge2; omega) hb1 hbs hl h.mod_le_q h.hcap i hi j hj hrq
        · rw [hli_sols]
          have hc := srQuotSols_card_le h.P_pos (by have := h.s_ge2; omega) hb1 hbs hl h.mod_le_q h.hcap
          rw [← hnn_def] at hc
          dsimp [li, rem]; omega
      have hcallL : Meets lim Pprog pLst (d + 1) (listTask.args li ++ [(fr : ℤ)]) μ1 (TL [n, q, F2])
          (listTask.Post li μ1 fr) := by
        obtain ⟨body, hbody, hspec⟩ := hLst
        have he := hspec [] lim (d + 1) li μ1 fr hliPre h.hlstNeed
        rw [List.append_nil] at he
        exact Meets.of_body hbody he
      have hif_cost : (if l = 0 then k 0 else v 6).cost = 1 := by split_ifs <;> rfl
      refine Ends.callToThen hcallL ?_ ?_ (by have := h.hdepth; omega) (by simp [Expr.cost, hif_cost]; omega)
      swap
      · refine ⟨?_, ?_⟩
        · have h3len : 3 * (L0.length + Lcur.length) ≤ trCap := by omega
          have habs : |(L0.length : ℤ) + Lcur.length| = (L0.length : ℤ) + Lcur.length :=
            abs_of_nonneg (by positivity)
          intro e he; simp at he
          rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            simp [Expr.Safe, Expr.val, Op.eval, frame, setLocal, abs_le, habs]
          all_goals (try omega)
        · have hle : 3 * (L0.length + Lcur.length) ≤ trCap := by omega
          simp [listTask, li, pos, rem, Expr.val, Op.eval, frame, setLocal]
          rw [Nat.cast_sub hle]; push_cast; ring
      rintro r1 μ2 ⟨Lnew, hnodup, hmem, hr1, hseg_new, hk2⟩
      rw [hli_sols] at hmem
      have hLnew_len : Lnew.length ≤ nn * F2 := by
        have h1 : Lnew.length = (srQuotSols n P s b l q X Y Z RQ).card := by
          rw [← List.toFinset_card_of_nodup hnodup]; congr 1; ext t; simp [hmem]
        rw [h1]; exact srQuotSols_card_le h.P_pos (by have := h.s_ge2; omega) hb1 hbs hl h.mod_le_q h.hcap
      -- set 15 := bufLen + res
      refine Ends.setTo ((L0.length + (Lcur ++ Lnew).length : ℕ) : ℤ) ?_ ?_ (by simp [Expr.cost]; omega)
      · refine ⟨Lnew, r1, d1, μ2, hLnew_len, hmem, ?_, ?_, ?_⟩
        · have hseg_prev : Seg μ2 trBuf (encTriples (L0 ++ Lcur)) := by
            intro i hi
            rw [encTriples_length, List.length_append] at hi
            rw [hk2 (trBuf + i) ⟨by omega, Or.inl (by dsimp [li, pos]; omega)⟩,
              hk1 (trBuf + i) ⟨by omega, Or.inr (by have := h.tz_tr; omega)⟩]
            exact hseg_cur i (by rw [encTriples_length, List.length_append]; exact hi)
          have hseg_cat := seg_append_triples hseg_prev (by
            simpa [List.length_append, li, pos] using hseg_new)
          simpa [List.append_assoc] using hseg_cat
        · intro a ha1 ha2
          rw [hk2 a ⟨by omega, Or.inl (by dsimp [li, pos]; omega)⟩]
          exact hKeep1 a ha1 ha2
        · simp [update_frame_setLocal, setLocal, hb_def]
      · simp only [Expr.Gives, Expr.Safe, Expr.val, Op.eval, frame, setLocal, abs_le,
          List.getD_cons_zero, List.getD_cons_succ]
        refine ⟨⟨trivial, trivial, ?_⟩, ?_⟩
        · rw [hr1]; have : L0.length + Lcur.length + Lnew.length ≤ lim.space := by omega
          omega
        · rw [hr1, List.length_append]; push_cast; ring
    -- Apply hLiftStep for l = 0, then l = 1
    have hstep0 := hLiftStep 0 (by omega) Ladd μ' resv dumv (by simpa using hlen) hseg hout
    refine Ends.next (srModArrT nn V 1 + TL [n, q, F2] + 60) ?_ (by simp [Expr.cost, Tstep]; omega)
    simp only [setLocal]
    refine hstep0.mono le_rfl ?_
    rintro σ1 ⟨L1, r1, d1, μ1, hL1_len, hL1_mem, hseg1, hout1, rfl⟩
    have hL1_tot : (Ladd ++ L1).length ≤ (2 * b0 + 1) * (nn * F2) := by
      rw [List.length_append, Nat.add_mul, Nat.one_mul]; omega
    have hstep1 := hLiftStep 1 (by omega) (Ladd ++ L1) μ1 r1 d1 hL1_tot hseg1 hout1
    refine hstep1.mono (by simp [Expr.cost, Tstep]; omega) ?_
    rintro σ2 ⟨L2, r2, d2, μ2, hL2_len, hL2_mem, hseg2, hout2, rfl⟩
    refine ⟨by simp [frame], (Ladd ++ L1) ++ L2, ((b * P : ℕ) : ℤ), r2, d2, μ2, ?_, ?_, ?_,
      hseg2, hout2, ?_⟩
    · rw [List.length_append, List.length_append, hb_def]
      rw [List.length_append] at hL1_tot
      have : 2 * (b0 + 1) * (nn * F2) = (2 * b0 + 1) * (nn * F2) + nn * F2 := by ring
      omega
    · intro t ht
      simp only [List.mem_append] at ht
      rcases ht with (ht | ht) | ht
      · exact hsub t ht
      · exact srQuotSols_sub_false h.P_pos (by have := h.s_ge2; omega) hb1 hbs (by omega) h.mod_le_q
          ((hL1_mem t).mp ht)
      · exact srQuotSols_sub_false h.P_pos (by have := h.s_ge2; omega) hb1 hbs (by omega) h.mod_le_q
          ((hL2_mem t).mp ht)
    · intro b' hb'1 hb'le l hl t ht
      by_cases hlt : b' ≤ b0
      · simp only [List.mem_append]; exact Or.inl (Or.inl (hcov b' hb'1 hlt l hl t ht))
      · have hbeq : b' = b := by omega
        subst hbeq
        rcases (show l = 0 ∨ l = 1 by omega) with rfl | rfl
        · simp only [List.mem_append]; exact Or.inl (Or.inr ((hL1_mem t).mpr ht))
        · simp only [List.mem_append]; exact Or.inr ((hL2_mem t).mpr ht)
    · simp [update_frame_setLocal, setLocal, hb_def]
  case done =>
    rintro σ - ⟨Ladd, addv, resv, dumv, μ', hlen, hsub, hcov, hseg, hout, rfl⟩
    light_set ((L0.length + Ladd.length : ℕ) : ℤ) using frame
    refine ⟨Ladd, rfl, hlen, hsub, fun b hb1 hbs => hcov b hb1 (by omega), hseg, hout⟩
  case bound =>
    rintro j σ _ - ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩
    simp only [Expr.Safe, Expr.val, Op.eval, frame, abs_le, List.getD_cons_zero, List.getD_cons_succ]
    have : (s : ℤ) ≤ Mv := by exact_mod_cast (Nat.le_mul_of_pos_right s h.P_pos)
    exact ⟨⟨trivial, by omega, by omega⟩, by rw [Nat.cast_sub (by have := h.s_ge2; omega)]⟩

end Modular
end APSPResearch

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
# Shared-Rows Outer Reduction: Per-Class Quotient Listing & Pass-2 Loop

1. `srSubFlagBody`: computes `out[o] := [falseCnt[o] < total[o]]` for `o < nn`.
2. `srListClassBody`: for one Pass-2 class with modulus `P` and request mask `RQ`,
   writes `total[o] := #{k < n : srPass P ...}` on `RQ[o] = 1` (via `countTask` + `FlD.mergeBody`)
   and appends all false passes `(i, j, k)` with `RQ(i, j) = 1` to `trBuf` (via `srListOneSBody`).
3. `srPass2OneBody`: for one Pass-1 class `c1` with modulus `P1`, runs Pass 2 of the prime filter
   (`srFilterPhaseA` + `srFilterPhaseB`) on `{o : cls1[o] = c1}`, and immediately runs
   `srListClassBody` for each of the `R` child classes `c2 < R`.
-/

namespace APSPResearch
namespace Modular

open Light Finset

/-! ## 1. `srSubFlagBody` -/

/-- `subFlag(N, tot, fc, out)`: sets `mem[out + o] := if mem[fc + o] < mem[tot + o] then 1 else 0`.
Locals: 0 N, 1 tot, 2 fc, 3 out, 4 o. -/
def srSubFlagBody : Stmt :=
  .for 4 (v 0) (
    .ite (M (v 2 +' v 4) <' M (v 1 +' v 4)) (.store (v 3 +' v 4) (k 1)) (.store (v 3 +' v 4) (k 0))) ;;
  .set 0 (k 0)

def srSubFlagT (N : ℕ) : ℕ := 50 * N + 20

theorem srSubFlag_meets {lim : Limits} {P : Program} {d p : ℕ} (hp : P[p]? = some srSubFlagBody)
    {μ : ℕ → ℤ} {N tot fc out : ℕ}
    (hsw : (lim.space : ℤ) ≤ lim.word) (hw1 : (1 : ℤ) ≤ lim.word)
    (ht : tot + N ≤ lim.space) (hf : fc + N ≤ lim.space) (ho : out + N ≤ lim.space)
    (h1 : out + N ≤ tot ∨ tot + N ≤ out) (h2 : out + N ≤ fc ∨ fc + N ≤ out) :
    Meets lim P p d [(N : ℤ), tot, fc, out] μ (srSubFlagT N)
      fun _ μ' => μ' = wrote μ out (fun o => if μ (fc + o) < μ (tot + o) then 1 else 0) N := by
  apply Meets.of_body hp
  unfold srSubFlagBody srSubFlagT
  let f : ℕ → ℤ := fun o => if μ (fc + o) < μ (tot + o) then 1 else 0
  refine Ends.next (N * (40 + 8) + 6) ?_ (by omega)
  refine Ends.forMem (i := 4) (fun j μ' => μ' = wrote μ out f j) N 40
    wrote_zero.symm ?round ?done ?bound (by omega) (by simp only [Expr.cost]; omega)
  case round =>
    rintro j μ' hj rfl
    rw [update_frame_setLocal]
    have ef : wrote μ out f j (fc + j) = μ (fc + j) :=
      wrote_rest (by rcases h2 with h | h <;> [exact Or.inr (by omega); exact Or.inl (by omega)])
    have et : wrote μ out f j (tot + j) = μ (tot + j) :=
      wrote_rest (by rcases h1 with h | h <;> [exact Or.inr (by omega); exact Or.inl (by omega)])
    light_if hlt hge : μ (fc + j) < μ (tot + j) using ef, et, frame, setLocal
    · light_store (out + j) (1 : ℤ) using frame, setLocal
      refine ⟨rfl, ?_⟩; rw [← wrote_succ]; simp [f, hlt]
    · light_store (out + j) (0 : ℤ) using frame, setLocal
      refine ⟨rfl, ?_⟩; rw [← wrote_succ]; simp [f, hge]
  case done =>
    rintro μ' rfl
    rw [update_frame_setLocal]; light_set (0 : ℤ); rfl
  case bound =>
    intro j μ' _ _; simp [Expr.Safe, Expr.val, frame]

/-! ## 2. `srListClassBody` -/

/-- `listClass(n, nn, q, F2, P, sBase, sLen, X, Y, Z, ones, RQ, total, tmpX, tmpCnt, trBuf, trCap, bufLen)`
Memory: `tmpX` (`nn`), `tmpY = tmpX + nn` (`nn`), `tmpZ = tmpX + 2*nn` (`nn`), `tmpCnt` (`nn`),
`trBuf` (`trCap`), `fr = trBuf + trCap`.
Locals: 0 n, 1 nn, 2 q, 3 F2, 4 P, 5 sBase, 6 sLen, 7 X, 8 Y, 9 Z, 10 ones, 11 RQ, 12 total,
13 tmpX, 14 tmpCnt, 15 trBuf, 16 trCap, 17 bufLen, 18 si, 19 s, 20 M, 21 dum. -/
def srListClassBody (pMod pCnt pMerge pOneS : ℕ) : Stmt :=
  -- Step A: count all P-passes and merge into total on RQ = 1
  .call pMod [v 1, v 7, k 0, v 4, k 0, v 13, v 15 +' v 16] 21 ;;
  .call pMod [v 1, v 8, k 0, v 4, k 0, v 13 +' v 1, v 15 +' v 16] 21 ;;
  .call pMod [v 1, v 9, k 0, v 4, k 0, v 13 +' k 2 *' v 1, v 15 +' v 16] 21 ;;
  .call pCnt [v 0, v 4, v 13, v 13 +' v 1, v 13 +' k 2 *' v 1, v 10, v 10, v 14, v 15 +' v 16] 21 ;;
  .call pMerge [v 1, v 11, k 1, v 14, v 12] 21 ;;
  -- Step B: for each prime s in S, reduce X, Y mod s*P and run srListOneS
  .for 18 (v 6) (
    .set 19 (M (v 5 +' v 18)) ;;
    .set 20 (v 19 *' v 4) ;;
    .call pMod [v 1, v 7, k 0, v 20, k 0, v 13, v 15 +' v 16] 21 ;;
    .call pMod [v 1, v 8, k 0, v 20, k 0, v 13 +' v 1, v 15 +' v 16] 21 ;;
    .call pOneS [v 0, v 1, v 2, v 3, v 4, v 19, v 20, v 9, v 13, v 13 +' v 1, v 13 +' k 2 *' v 1,
      v 10, v 11, v 15, v 16, v 17, v 15 +' v 16] 17) ;;
  .set 0 (v 17)

def srListClassT (nn V sLen sMax tCnt tLst : ℕ) : ℕ :=
  3 * srModArrT nn V 1 + tCnt + (50 * nn + 30) +
    sLen * (2 * srModArrT nn V 1 + srListOneST nn V sMax tLst + 200) + 300

structure SrListClassPre (lim : Limits) (needC needL : List ℕ → Need) (TC TL : List ℕ → ℕ) (d : ℕ)
    (μ : ℕ → ℤ) (n H q F2 P sBase sLen sMax x y z ones rq total tmpX tmpCnt trBuf trCap V : ℕ)
    (X Y Z RQ : List ℤ) (Slist : List ℕ) (L0 : List (ℕ × ℕ × ℕ)) : Prop where
  n_pos : 1 ≤ n
  q_pow : ∃ e, q = 2 ^ e
  P_pos : 1 ≤ P
  lenS : Slist.length = sLen
  segS : SegN μ sBase Slist
  S_prime : ∀ s ∈ Slist, s.Prime ∧ s ≤ sMax
  S_nodup : Slist.Nodup
  S_card : H + 3 ≤ sLen
  mod_le_q : ∀ s ∈ Slist, 2 * (s * P) ≤ q
  lenX : X.length = n * n
  lenY : Y.length = n * n
  lenZ : Z.length = n * n
  lenRQ : RQ.length = n * n
  segX : Seg μ x X
  segY : Seg μ y Y
  segZ : Seg μ z Z
  segOnes : Seg μ ones ((List.range (n * n)).map fun _ => (1 : ℤ))
  segRQ : Seg μ rq RQ
  bitRQ : AllBit RQ
  inX : ∀ v ∈ X, 0 ≤ v ∧ v < (2 : ℤ) ^ H
  inY : ∀ v ∈ Y, 0 ≤ v ∧ v < (2 : ℤ) ^ H
  inZ : ∀ v ∈ Z, 0 ≤ v ∧ v < (2 : ℤ) ^ H
  hV_ge : (2 : ℤ) ^ H + ((sMax * P : ℕ) : ℤ) ≤ (V : ℤ)
  segL0 : Seg μ trBuf (encTriples L0)
  -- Memory ordering: x, y, z, sBase, ones, rq, total < tmpX < tmpCnt < trBuf < fr
  x_tmp : x + n * n ≤ tmpX
  y_tmp : y + n * n ≤ tmpX
  z_tmp : z + n * n ≤ tmpX
  s_tmp : sBase + sLen ≤ tmpX
  ones_tmp : ones + n * n ≤ tmpX
  rq_tmp : rq + n * n ≤ tmpX
  tot_tmp : total + n * n ≤ tmpX
  tot_apart_x : total + n * n ≤ x ∨ x + n * n ≤ total
  tot_apart_y : total + n * n ≤ y ∨ y + n * n ≤ total
  tot_apart_z : total + n * n ≤ z ∨ z + n * n ≤ total
  tot_apart_s : total + n * n ≤ sBase ∨ sBase + sLen ≤ total
  tot_apart_ones : total + n * n ≤ ones ∨ ones + n * n ≤ total
  tot_apart_rq : total + n * n ≤ rq ∨ rq + n * n ≤ total
  tmp_cnt : tmpX + 3 * (n * n) ≤ tmpCnt
  cnt_tr : tmpCnt + n * n ≤ trBuf
  room : 3 * (L0.length + sLen * (2 * sMax * (n * n * F2))) ≤ trCap
  hcap : ∀ i < n, ∀ j < n, mget RQ n i j = 1 →
    ((Finset.range n).filter fun k => srFalse P (mget X n i k) (mget Y n k j) (mget Z n i j)).card ≤ F2
  hsw : (lim.space : ℤ) ≤ lim.word
  hword : (4 * V + 4 * (sMax * P) + 16 : ℤ) ≤ lim.word
  hqw : (2 * q + 16 : ℤ) ≤ lim.word
  hsp : trBuf + trCap + (Nat.log 2 (V + 1) + 2) ≤ lim.space
  hcntNeed : (needC [n, P]).Ok lim (trBuf + trCap) (d + 1)
  hlstNeed : (needL [n, q, F2]).Ok lim (trBuf + trCap) (d + 2)
  hdepth : d + 3 ≤ lim.depth

set_option maxHeartbeats 1600000 in
theorem srListClass_meets {lim : Limits} {Pprog : Program}
    {d p pMod pCnt pMerge pOneS pEmod pLst : ℕ}
    {TC TL : List ℕ → ℕ} {needC needL : List ℕ → Need}
    (hp : Pprog[p]? = some (srListClassBody pMod pCnt pMerge pOneS))
    (hMod : Pprog[pMod]? = some (srModArrBody pEmod))
    (hEmod : Pprog[pEmod]? = some emodBody)
    (hCnt : SolvesN countTask Pprog pCnt TC needC)
    (hMerge : Pprog[pMerge]? = some FlD.mergeBody)
    (hOneS : Pprog[pOneS]? = some (srListOneSBody pMod pLst))
    (hLst : SolvesN listTask Pprog pLst TL needL)
    {μ : ℕ → ℤ} {n H q F2 P sBase sLen sMax x y z ones rq total tmpX tmpCnt trBuf trCap V : ℕ}
    {X Y Z RQ : List ℤ} {Slist : List ℕ} {L0 : List (ℕ × ℕ × ℕ)}
    (h : SrListClassPre lim needC needL TC TL d μ n H q F2 P sBase sLen sMax x y z ones rq total
      tmpX tmpCnt trBuf trCap V X Y Z RQ Slist L0) :
    Meets lim Pprog p d
      [(n : ℤ), (n * n : ℕ), q, F2, P, sBase, sLen, x, y, z, ones, rq, total, tmpX, tmpCnt,
        trBuf, trCap, L0.length] μ
      (srListClassT (n * n) V sLen sMax (TC [n, P]) (TL [n, q, F2]))
      fun r μ' =>
        ∃ Lcls : List (ℕ × ℕ × ℕ),
          r = ((L0.length + Lcls.length : ℕ) : ℤ) ∧
          Lcls.length ≤ sLen * (2 * sMax * (n * n * F2)) ∧
          (∀ t, t ∈ Lcls ↔
            t.1 < n ∧ t.2.1 < n ∧ t.2.2 < n ∧ mget RQ n t.1 t.2.1 = 1 ∧
              srFalse P (mget X n t.1 t.2.2) (mget Y n t.2.2 t.2.1) (mget Z n t.1 t.2.1)) ∧
          Seg μ' trBuf (encTriples (L0 ++ Lcls)) ∧
          (∀ o < n * n, μ' (total + o) =
            if mget RQ n (o / n) (o % n) = 1 then
              (((Finset.range n).filter fun k =>
                srPass P (mget X n (o / n) k) (mget Y n k (o % n)) (mget Z n (o / n) (o % n))).card : ℤ)
            else μ (total + o)) ∧
          (∀ a < tmpX, Outside total (n * n) a → μ' a = μ a) := by
  apply Meets.of_body hp
  unfold srListClassBody srListClassT
  set nn := n * n with hnn_def
  set fr := trBuf + trCap with hfr_def
  have hsw := h.hsw
  have hfr_le : fr ≤ lim.space := by have := h.hsp; omega
  have h16w : (16 : ℤ) ≤ lim.word := by
    have := h.hword; have : (0 : ℤ) ≤ V := Nat.cast_nonneg _
    have : (0 : ℤ) ≤ ((sMax * P : ℕ) : ℤ) := Nat.cast_nonneg _; omega
  have hsLen_pos : 1 ≤ sLen := by have := h.S_card; omega
  have hsMax_pos : 1 ≤ sMax := by
    have h0 : 0 < Slist.length := by rw [h.lenS]; omega
    have hmem := List.getElem_mem h0
    have := h.S_prime _ hmem
    have := this.1.two_le; omega
  have hP_le_sP : P ≤ sMax * P := Nat.le_mul_of_pos_left P hsMax_pos
  have hPw : (P : ℤ) ≤ lim.word := by
    have h1 := h.hword
    have h2 : (P : ℤ) ≤ ((sMax * P : ℕ) : ℤ) := by exact_mod_cast hP_le_sP
    omega
  have hV_ge_2H : (2 : ℤ) ^ H ≤ (V : ℤ) := by have := h.hV_ge; omega
  have hmodT_le : ∀ Mv, 1 ≤ Mv → srModArrT nn V Mv ≤ srModArrT nn V 1 := fun Mv hM1 => by
    unfold srModArrT emodTime emodRounds
    have hsz : (V / Mv).size ≤ (V / 1).size := Nat.size_le_size (Nat.div_le_div_left hM1 (by norm_num))
    have h1 : 43 * (V / Mv).size + 34 + 40 ≤ 43 * (V / 1).size + 34 + 40 := by omega
    have h2 := Nat.mul_le_mul_left nn h1; omega
  have hEP : Emod.Pre lim P V fr := by
    refine ⟨h.P_pos, hsw, ?_, h.hsp⟩
    have h1 := h.hword; have h2 : (P : ℤ) ≤ ((sMax * P : ℕ) : ℤ) := by exact_mod_cast hP_le_sP
    omega
  -- Step A: modArr X, Y, Z mod P -> tmpX, tmpX+nn, tmpX+2*nn
  have hvalX : ∀ o < nn, |μ (x + o) + 0| ≤ (V : ℤ) := fun o ho => by
    rw [add_zero, h.segX o (by rw [h.lenX]; exact ho)]
    have := h.inX (X[o]'(by rw [h.lenX]; exact ho)) (List.getElem_mem _)
    rw [abs_of_nonneg this.1]; omega
  have hmX := (srModArr_meets (lim := lim) (P := Pprog) (d := d + 1) (μ := μ) (N := nn)
    (src := x) (dst := tmpX) (M := P) (V := V) (fr := fr) (add := 0) (sh := 0) hMod hEmod hEP
    h.x_tmp (by have := h.tmp_cnt; have := h.cnt_tr; omega) hvalX
    ⟨by rw [add_zero, abs_of_nonneg (by positivity)]; exact hPw, by simp; omega⟩
    (by have := h.hdepth; omega)).mono_time (hmodT_le P h.P_pos)
  refine Ends.callToThen hmX ?_ ?_ (by have := h.hdepth; omega) (by simp [Expr.cost]; omega)
  swap
  · refine ⟨?_, by simp [Expr.val, Op.eval, frame, hfr_def]⟩
    intro e he; simp at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [Expr.Safe, Expr.val, Op.eval, frame, abs_le]
    all_goals omega
  rintro _ μ1 ⟨hsegX1, hk1⟩
  have hvalY : ∀ o < nn, |μ1 (y + o) + 0| ≤ (V : ℤ) := fun o ho => by
    rw [add_zero, hk1 (y + o) ⟨by have := h.y_tmp; have := h.tmp_cnt; have := h.cnt_tr; omega,
      Or.inl (by have := h.y_tmp; omega)⟩, h.segY o (by rw [h.lenY]; exact ho)]
    have := h.inY (Y[o]'(by rw [h.lenY]; exact ho)) (List.getElem_mem _)
    rw [abs_of_nonneg this.1]; omega
  have hmY := (srModArr_meets (lim := lim) (P := Pprog) (d := d + 1) (μ := μ1) (N := nn)
    (src := y) (dst := tmpX + nn) (M := P) (V := V) (fr := fr) (add := 0) (sh := 0) hMod hEmod hEP
    (by have := h.y_tmp; omega) (by have := h.tmp_cnt; have := h.cnt_tr; omega) hvalY
    ⟨by rw [add_zero, abs_of_nonneg (by positivity)]; exact hPw, by simp; omega⟩
    (by have := h.hdepth; omega)).mono_time (hmodT_le P h.P_pos)
  refine Ends.callToThen hmY ?_ ?_ (by have := h.hdepth; omega) (by simp [Expr.cost]; omega)
  swap
  · refine ⟨?_, by simp [Expr.val, Op.eval, frame, setLocal, hfr_def]⟩
    intro e he; simp at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [Expr.Safe, Expr.val, Op.eval, frame, setLocal, abs_le]
    all_goals (have := h.tmp_cnt; have := h.cnt_tr; omega)
  rintro _ μ2 ⟨hsegY2, hk2⟩
  have hvalZ : ∀ o < nn, |μ2 (z + o) + 0| ≤ (V : ℤ) := fun o ho => by
    rw [add_zero, hk2 (z + o) ⟨by have := h.z_tmp; have := h.tmp_cnt; have := h.cnt_tr; omega,
      Or.inl (by have := h.z_tmp; omega)⟩,
      hk1 (z + o) ⟨by have := h.z_tmp; have := h.tmp_cnt; have := h.cnt_tr; omega,
      Or.inl (by have := h.z_tmp; omega)⟩, h.segZ o (by rw [h.lenZ]; exact ho)]
    have := h.inZ (Z[o]'(by rw [h.lenZ]; exact ho)) (List.getElem_mem _)
    rw [abs_of_nonneg this.1]; omega
  have hmZ := (srModArr_meets (lim := lim) (P := Pprog) (d := d + 1) (μ := μ2) (N := nn)
    (src := z) (dst := tmpX + 2 * nn) (M := P) (V := V) (fr := fr) (add := 0) (sh := 0) hMod hEmod hEP
    (by have := h.z_tmp; omega) (by have := h.tmp_cnt; have := h.cnt_tr; omega) hvalZ
    ⟨by rw [add_zero, abs_of_nonneg (by positivity)]; exact hPw, by simp; omega⟩
    (by have := h.hdepth; omega)).mono_time (hmodT_le P h.P_pos)
  refine Ends.callToThen hmZ ?_ ?_ (by have := h.hdepth; omega) (by simp [Expr.cost]; omega)
  swap
  · refine ⟨?_, by simp [Expr.val, Op.eval, frame, setLocal, hfr_def]⟩
    intro e he; simp at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [Expr.Safe, Expr.val, Op.eval, frame, setLocal, abs_le]
    all_goals (have := h.tmp_cnt; have := h.cnt_tr; omega)
  rintro _ μ3 ⟨hsegZ3, hk3⟩
  have hKeep3_lo : ∀ a < tmpX, μ3 a = μ a := fun a ha => by
    have hlt : a < fr := by have := h.tmp_cnt; have := h.cnt_tr; omega
    rw [hk3 a ⟨hlt, Or.inl (by omega)⟩, hk2 a ⟨hlt, Or.inl (by omega)⟩, hk1 a ⟨hlt, Or.inl ha⟩]
  have hKeep3_tr : ∀ a, tmpCnt ≤ a → a < fr → μ3 a = μ a := fun a ha1 ha2 => by
    have := h.tmp_cnt
    rw [hk3 a ⟨ha2, Or.inr (by omega)⟩, hk2 a ⟨ha2, Or.inr (by omega)⟩, hk1 a ⟨ha2, Or.inr (by omega)⟩]
  -- Call countTask mod P -> tmpCnt
  let XP := (List.range nn).map fun o => X.getD o 0 % (P : ℤ)
  let YP := (List.range nn).map fun o => Y.getD o 0 % (P : ℤ)
  let ZP := (List.range nn).map fun o => Z.getD o 0 % (P : ℤ)
  let ON := (List.range nn).map fun _ => (1 : ℤ)
  let ci : CountInst := ⟨n, P, tmpX, tmpX + nn, tmpX + 2 * nn, ones, ones, tmpCnt, XP, YP, ZP, ON, ON⟩
  have hciPre : CountInst.Pre ci μ3 fr := by
    have htc := h.tmp_cnt; rw [← hnn_def] at htc
    have hct := h.cnt_tr; rw [← hnn_def] at hct
    have hot := h.ones_tmp; rw [← hnn_def] at hot
    refine ⟨h.n_pos, h.P_pos, by dsimp [ci, XP]; simp [nn], by dsimp [ci, YP]; simp [nn],
      by dsimp [ci, ZP]; simp [nn], by dsimp [ci, ON]; simp [nn], by dsimp [ci, ON]; simp [nn],
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      by dsimp [ci]; omega, by dsimp [ci]; omega, by dsimp [ci]; omega,
      by dsimp [ci]; omega, by dsimp [ci]; omega, by dsimp [ci]; omega⟩
    · intro o ho; dsimp [ci] at ho ⊢; simp only [XP, List.length_map, List.length_range] at ho
      have hlt : tmpX + o < fr := by omega
      rw [hk3 (tmpX + o) ⟨hlt, Or.inl (by omega)⟩, hk2 (tmpX + o) ⟨hlt, Or.inl (by omega)⟩,
        hsegX1 o (by simp; exact ho)]
      simp [XP, add_zero, Seg.getD h.segX (by rw [h.lenX]; exact ho)]
    · intro o ho; dsimp [ci] at ho ⊢; simp only [YP, List.length_map, List.length_range] at ho
      have hlt : tmpX + nn + o < fr := by omega
      rw [hk3 (tmpX + nn + o) ⟨hlt, Or.inl (by omega)⟩, hsegY2 o (by simp; exact ho)]
      simp [YP, add_zero, hk1 (y + o) ⟨by have := h.y_tmp; omega, Or.inl (by have := h.y_tmp; omega)⟩,
        Seg.getD h.segY (by rw [h.lenY]; exact ho)]
    · intro o ho; dsimp [ci] at ho ⊢; simp only [ZP, List.length_map, List.length_range] at ho
      rw [hsegZ3 o (by simp; exact ho)]
      simp [ZP, add_zero, hk2 (z + o) ⟨by have := h.z_tmp; omega, Or.inl (by have := h.z_tmp; omega)⟩,
        hk1 (z + o) ⟨by have := h.z_tmp; omega, Or.inl (by have := h.z_tmp; omega)⟩,
        Seg.getD h.segZ (by rw [h.lenZ]; exact ho)]
    · intro o ho; dsimp [ci] at ho ⊢; simp only [ON, List.length_map, List.length_range] at ho
      rw [hKeep3_lo (ones + o) (by omega)]; exact h.segOnes o (by simp; exact ho)
    · intro o ho; dsimp [ci] at ho ⊢; simp only [ON, List.length_map, List.length_range] at ho
      rw [hKeep3_lo (ones + o) (by omega)]; exact h.segOnes o (by simp; exact ho)
    · intro v hv; dsimp [ci, XP] at hv; simp only [List.mem_map, List.mem_range] at hv; rcases hv with ⟨o, _, rfl⟩
      exact ⟨Int.emod_nonneg _ (by exact_mod_cast (show P ≠ 0 by have := h.P_pos; omega)),
        Int.emod_lt_of_pos _ (by exact_mod_cast h.P_pos)⟩
    · intro v hv; dsimp [ci, YP] at hv; simp only [List.mem_map, List.mem_range] at hv; rcases hv with ⟨o, _, rfl⟩
      exact ⟨Int.emod_nonneg _ (by exact_mod_cast (show P ≠ 0 by have := h.P_pos; omega)),
        Int.emod_lt_of_pos _ (by exact_mod_cast h.P_pos)⟩
    · intro v hv; dsimp [ci, ZP] at hv; simp only [List.mem_map, List.mem_range] at hv; rcases hv with ⟨o, _, rfl⟩
      exact ⟨Int.emod_nonneg _ (by exact_mod_cast (show P ≠ 0 by have := h.P_pos; omega)),
        Int.emod_lt_of_pos _ (by exact_mod_cast h.P_pos)⟩
    · intro v hv; dsimp [ci, ON] at hv; simp only [List.mem_map] at hv; rcases hv with ⟨_, _, rfl⟩; exact Or.inr rfl
    · intro v hv; dsimp [ci, ON] at hv; simp only [List.mem_map] at hv; rcases hv with ⟨_, _, rfl⟩; exact Or.inr rfl
  have hcallC : Meets lim Pprog pCnt (d + 1) (countTask.args ci ++ [(fr : ℤ)]) μ3 (TC [n, P])
      (countTask.Post ci μ3 fr) := by
    obtain ⟨body, hbody, hspec⟩ := hCnt
    have he := hspec [] lim (d + 1) ci μ3 fr hciPre h.hcntNeed
    rw [List.append_nil] at he
    exact Meets.of_body hbody he
  refine Ends.callToThen hcallC ?_ ?_ (by have := h.hdepth; omega) (by simp [Expr.cost]; omega)
  swap
  · refine ⟨?_, by simp [countTask, ci, Expr.val, Op.eval, frame, setLocal, hfr_def]⟩
    intro e he; simp at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [Expr.Safe, Expr.val, Op.eval, frame, setLocal, abs_le]
    all_goals (have := h.tmp_cnt; have := h.cnt_tr; omega)
  rintro _ μ4 ⟨hsegC4, hk4⟩
  -- Call FlD.mergeBody(nn, rq, 1, tmpCnt, total)
  have hmg := FlD.merge_meets (lim := lim) (P := Pprog) (d := d + 1) (μ := μ4) (N := nn)
    (key := rq) (src := tmpCnt) (dst := total) (kk := 1) hMerge hsw
    (by have := h.rq_tmp; have := h.tmp_cnt; have := h.cnt_tr; omega)
    (by have := h.cnt_tr; omega)
    (by have := h.tot_tmp; have := h.tmp_cnt; have := h.cnt_tr; omega)
    (by rcases h.tot_apart_rq with h' | h' <;> [exact Or.inr (by omega); exact Or.inl (by omega)])
    (Or.inr (by have := h.tot_tmp; have := h.tmp_cnt; omega))
  refine Ends.callToThen hmg ?_ ?_ (by have := h.hdepth; omega) (by simp [Expr.cost]; omega)
  swap
  · refine ⟨?_, by simp [Expr.val, frame, setLocal]⟩
    intro e he; simp at he; rcases he with rfl | rfl | rfl | rfl | rfl <;> simp [Expr.Safe]
    omega
  rintro r_mg μ5 hμ5
  -- μ5 has total updated on RQ = 1 and L0 intact at trBuf
  have hμ5_tot : ∀ o < nn, μ5 (total + o) =
      if mget RQ n (o / n) (o % n) = 1 then
        (((Finset.range n).filter fun k =>
          srPass P (mget X n (o / n) k) (mget Y n k (o % n)) (mget Z n (o / n) (o % n))).card : ℤ)
      else μ (total + o) := fun o ho => by
    rw [hμ5, wrote_done ho]
    have hμ4_lo : ∀ a < tmpX, μ4 a = μ a := fun a ha => by
      rw [hk4 a ⟨by have := h.tmp_cnt; have := h.cnt_tr; omega, Or.inl (by dsimp [ci]; have := h.tmp_cnt; omega)⟩,
        hKeep3_lo a ha]
    have hrq_o : μ4 (rq + o) = mget RQ n (o / n) (o % n) := by
      rw [hμ4_lo (rq + o) (by have := h.rq_tmp; omega), Seg.getD h.segRQ (by rw [h.lenRQ]; exact ho)]
      simp only [mget, Nat.div_add_mod']
    have htot_o : μ4 (total + o) = μ (total + o) := hμ4_lo (total + o) (by have := h.tot_tmp; omega)
    have hcnt_o : μ4 (tmpCnt + o) =
        (((Finset.range n).filter fun k =>
          srPass P (mget X n (o / n) k) (mget Y n k (o % n)) (mget Z n (o / n) (o % n))).card : ℤ) := by
      have h1 := hsegC4 o (by simp [countList, ci, nn]; exact ho)
      rw [h1]; simp only [countList, List.getElem_map, List.getElem_range]
      have ho_div : o / n < n := Nat.div_lt_of_lt_mul (by rwa [← hnn_def])
      have ho_mod : o % n < n := Nat.mod_lt o h.n_pos
      exact congrArg Nat.cast (srCountAt_eq ho_div ho_mod)
    rw [hrq_o, htot_o, hcnt_o]
  have hμ5_out : ∀ a < tmpX, Outside total nn a → μ5 a = μ a := fun a ha hout => by
    rw [hμ5, wrote_rest hout,
      hk4 a ⟨by have := h.tmp_cnt; have := h.cnt_tr; omega, Or.inl (by dsimp [ci]; have := h.tmp_cnt; omega)⟩,
      hKeep3_lo a ha]
  have hμ5_L0 : Seg μ5 trBuf (encTriples L0) := by
    intro i hi
    rw [encTriples_length] at hi
    have hlt_fr : trBuf + i < fr := by
      have := h.room; omega
    rw [hμ5, wrote_rest (Or.inr (by have := h.tot_tmp; have := h.tmp_cnt; have := h.cnt_tr; omega)),
      hk4 (trBuf + i) ⟨hlt_fr, Or.inr (by dsimp [ci]; have := h.cnt_tr; omega)⟩,
      hKeep3_tr (trBuf + i) (by have := h.cnt_tr; omega) hlt_fr]
    exact h.segL0 i (by rw [encTriples_length]; exact hi)
  -- Step B: loop si < sLen
  let Inv : ℕ → State → Prop := fun j σ =>
    ∃ (Lcls : List (ℕ × ℕ × ℕ)) (sv mv dv : ℤ) (μ' : ℕ → ℤ),
      Lcls.length ≤ j * (2 * sMax * (nn * F2)) ∧
      (∀ t ∈ Lcls, t.1 < n ∧ t.2.1 < n ∧ t.2.2 < n ∧ mget RQ n t.1 t.2.1 = 1 ∧
        srFalse P (mget X n t.1 t.2.2) (mget Y n t.2.2 t.2.1) (mget Z n t.1 t.2.1)) ∧
      (∀ si (hsi : si < j), ∀ b, 1 ≤ b → b < Slist.getD si 0 → ∀ l < 2,
        ∀ t ∈ srQuotSols n P (Slist.getD si 0) b l q X Y Z RQ, t ∈ Lcls) ∧
      Seg μ' trBuf (encTriples (L0 ++ Lcls)) ∧
      (∀ a < tmpX, μ' a = μ5 a) ∧
      σ = ⟨frame [(n : ℤ), (nn : ℕ), q, F2, P, sBase, sLen, x, y, z, ones, rq, total, tmpX, tmpCnt,
        trBuf, trCap, ((L0.length + Lcls.length : ℕ) : ℤ), (j : ℤ), sv, mv, dv], μ'⟩
  let Tstep := 2 * srModArrT nn V 1 + srListOneST nn V sMax (TL [n, q, F2]) + 160
  have hT_le : sLen * (1 + Tstep + 7) + 1 + 5 + 10 ≤
      sLen * (2 * srModArrT nn V 1 + srListOneST nn V sMax (TL [n, q, F2]) + 200) + 100 := by
    have h1 : 1 + Tstep + 7 ≤ 2 * srModArrT nn V 1 + srListOneST nn V sMax (TL [n, q, F2]) + 200 := by
      dsimp [Tstep]; omega
    have h2 := Nat.mul_le_mul_left sLen h1; omega
  refine Ends.next (sLen * (1 + Tstep + 7) + 1 + 5)
    (Ends.for Inv sLen Tstep ?start ?round ?done ?bound
      (by have := h.s_tmp; have := h.tmp_cnt; have := h.cnt_tr; omega)
      (by simp only [Expr.cost]; omega))
    (by
      have hmgT : 40 * nn + 20 ≤ 50 * nn + 30 := by omega
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Expr.cost]; omega)
  case start =>
    refine ⟨[], 0, 0, r_mg, μ5, by simp, fun _ h' => (List.not_mem_nil h').elim,
      fun _ h' => (Nat.not_lt_zero _ h').elim, by simpa using hμ5_L0, fun _ _ => rfl, ?_⟩
    simp only [update_frame_setLocal, setLocal, List.length_nil, Nat.add_zero, Nat.cast_zero]
  case round =>
    rintro si σ hsi - ⟨Lcls, sv, mv, dv, μ', hlen, hsub, hcov, hseg, hkeep5, rfl⟩
    have hsi_S : si < Slist.length := by rw [h.lenS]; exact hsi
    set s := Slist[si]'hsi_S with hs_def
    have hs_mem : s ∈ Slist := List.getElem_mem hsi_S
    obtain ⟨hs_prime, hs_le⟩ := h.S_prime s hs_mem
    have hs_ge2 : 2 ≤ s := hs_prime.two_le
    set Mv := s * P with hMv_def
    have hMv_pos : 1 ≤ Mv := Nat.mul_pos (by omega) h.P_pos
    have hMv_le : Mv ≤ sMax * P := Nat.mul_le_mul_right P hs_le
    have hMw : (Mv : ℤ) ≤ lim.word := by
      have h1 := h.hword; have h2 : (Mv : ℤ) ≤ ((sMax * P : ℕ) : ℤ) := by exact_mod_cast hMv_le
      omega
    have hs_read : μ' (sBase + si) = (s : ℤ) := by
      rw [hkeep5 (sBase + si) (by have := h.s_tmp; omega),
        hμ5_out (sBase + si) (by have := h.s_tmp; omega)
          (by rcases h.tot_apart_s with h' | h' <;> [exact Or.inr (by omega); exact Or.inl (by omega)])]
      have h1 := h.segS si (by simp; exact hsi_S)
      rw [List.getElem_map] at h1; exact h1
    -- set 19 := mem[sBase + si]
    refine Ends.setToThen (s : ℤ) ?_ ?_ (by simp [Expr.cost]; omega)
    swap
    · simp only [Expr.Gives, Expr.Safe, Expr.val, Op.eval, frame, Limits.Addr, abs_le,
        List.getD_cons_zero, List.getD_cons_succ]
      have e1 : ((sBase : ℤ) + si).toNat = sBase + si := by omega
      rw [e1, hs_read]
      exact ⟨⟨⟨trivial, trivial, by have := h.s_tmp; have := h.tmp_cnt; have := h.cnt_tr; omega⟩,
        by have := h.s_tmp; have := h.tmp_cnt; have := h.cnt_tr; omega⟩, rfl⟩
    -- set 20 := s * P
    refine Ends.setToThen (Mv : ℤ) ?_ ?_ (by simp [Expr.cost]; omega)
    swap
    · simp only [Expr.Gives, Expr.Safe, Expr.val, Op.eval, frame, setLocal, abs_le,
        List.getD_cons_zero, List.getD_cons_succ]
      have hMnn : (0 : ℤ) ≤ (s : ℤ) * P := by positivity
      exact ⟨⟨trivial, trivial, by push_cast at hMw; omega⟩, by push_cast; rfl⟩
    -- Emod.Pre for Mv, V, fr
    have hEM : Emod.Pre lim Mv V fr := by
      refine ⟨hMv_pos, hsw, ?_, h.hsp⟩
      have h1 := h.hword; have h2 : (Mv : ℤ) ≤ ((sMax * P : ℕ) : ℤ) := by exact_mod_cast hMv_le
      omega
    -- modArr X mod Mv -> tmpX
    have hvalX' : ∀ o < nn, |μ' (x + o) + 0| ≤ (V : ℤ) := fun o ho => by
      rw [add_zero, hkeep5 (x + o) (by have := h.x_tmp; omega),
        hμ5_out (x + o) (by have := h.x_tmp; omega)
          (by rcases h.tot_apart_x with h' | h' <;> [exact Or.inr (by omega); exact Or.inl (by omega)]),
        h.segX o (by rw [h.lenX]; exact ho)]
      have := h.inX (X[o]'(by rw [h.lenX]; exact ho)) (List.getElem_mem _)
      rw [abs_of_nonneg this.1]; omega
    have hmX' := (srModArr_meets (lim := lim) (P := Pprog) (d := d + 1) (μ := μ') (N := nn)
      (src := x) (dst := tmpX) (M := Mv) (V := V) (fr := fr) (add := 0) (sh := 0) hMod hEmod hEM
      h.x_tmp (by have := h.tmp_cnt; have := h.cnt_tr; omega) hvalX'
      ⟨by rw [add_zero, abs_of_nonneg (by positivity)]; exact hMw, by simp; omega⟩
      (by have := h.hdepth; omega)).mono_time (hmodT_le Mv hMv_pos)
    refine Ends.callToThen hmX' ?_ ?_ (by have := h.hdepth; omega) (by simp [Expr.cost]; omega)
    swap
    · refine ⟨?_, by simp [Expr.val, Op.eval, frame, setLocal, hfr_def]⟩
      intro e he; simp at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [Expr.Safe, Expr.val, Op.eval, frame, setLocal, abs_le]
      all_goals omega
    rintro _ μa ⟨hsegXa, hka⟩
    -- modArr Y mod Mv -> tmpX + nn
    have hvalY' : ∀ o < nn, |μa (y + o) + 0| ≤ (V : ℤ) := fun o ho => by
      rw [add_zero, hka (y + o) ⟨by have := h.y_tmp; have := h.tmp_cnt; have := h.cnt_tr; omega,
        Or.inl (by have := h.y_tmp; omega)⟩, hkeep5 (y + o) (by have := h.y_tmp; omega),
        hμ5_out (y + o) (by have := h.y_tmp; omega)
          (by rcases h.tot_apart_y with h' | h' <;> [exact Or.inr (by omega); exact Or.inl (by omega)]),
        h.segY o (by rw [h.lenY]; exact ho)]
      have := h.inY (Y[o]'(by rw [h.lenY]; exact ho)) (List.getElem_mem _)
      rw [abs_of_nonneg this.1]; omega
    have hmY' := (srModArr_meets (lim := lim) (P := Pprog) (d := d + 1) (μ := μa) (N := nn)
      (src := y) (dst := tmpX + nn) (M := Mv) (V := V) (fr := fr) (add := 0) (sh := 0) hMod hEmod hEM
      (by have := h.y_tmp; omega) (by have := h.tmp_cnt; have := h.cnt_tr; omega) hvalY'
      ⟨by rw [add_zero, abs_of_nonneg (by positivity)]; exact hMw, by simp; omega⟩
      (by have := h.hdepth; omega)).mono_time (hmodT_le Mv hMv_pos)
    refine Ends.callToThen hmY' ?_ ?_ (by have := h.hdepth; omega) (by simp [Expr.cost]; omega)
    swap
    · refine ⟨?_, by simp [Expr.val, Op.eval, frame, setLocal, hfr_def]⟩
      intro e he; simp at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [Expr.Safe, Expr.val, Op.eval, frame, setLocal, abs_le]
      all_goals (have := h.tmp_cnt; have := h.cnt_tr; omega)
    rintro rY μb ⟨hsegYb, hkb⟩
    have hKeepb_lo : ∀ a < tmpX, μb a = μ5 a := fun a ha => by
      have hlt : a < fr := by have := h.tmp_cnt; have := h.cnt_tr; omega
      rw [hkb a ⟨hlt, Or.inl (by omega)⟩, hka a ⟨hlt, Or.inl ha⟩, hkeep5 a ha]
    have hKeepb_tr : ∀ a, trBuf ≤ a → a < fr → μb a = μ' a := fun a ha1 ha2 => by
      have := h.tmp_cnt; have := h.cnt_tr
      rw [hkb a ⟨ha2, Or.inr (by omega)⟩, hka a ⟨ha2, Or.inr (by omega)⟩]
    -- Call srListOneS
    have hOneSPre : SrOneSPre lim needL TL (d + 1) μb n q F2 P s z tmpX (tmpX + nn) (tmpX + 2 * nn)
        ones rq trBuf trCap V X Y Z RQ (L0 ++ Lcls) := by
      have htc := h.tmp_cnt; rw [← hnn_def] at htc
      have hct := h.cnt_tr; rw [← hnn_def] at hct
      refine ⟨h.n_pos, h.q_pow, h.P_pos, hs_ge2, h.mod_le_q s hs_mem, h.lenX, h.lenY, h.lenZ,
        h.lenRQ, ?_, ?_, ?_, ?_, ?_, h.bitRQ, ?_, ?_,
        by have := h.z_tmp; omega, by omega, by omega, by omega,
        by have := h.ones_tmp; omega, by have := h.rq_tmp; omega,
        Or.inl (by omega), Or.inl (by omega), Or.inl (by have := h.ones_tmp; omega),
        Or.inl (by have := h.rq_tmp; omega), ?_, h.hcap, hsw,
        by have h1 := h.hword; have h2 : (Mv : ℤ) ≤ ((sMax * P : ℕ) : ℤ) := by exact_mod_cast hMv_le
           rw [hMv_def] at h2; push_cast at h1 h2; omega,
        h.hqw, h.hsp, h.hlstNeed, by have := h.hdepth; omega⟩
      · intro o ho; rw [hKeepb_lo (z + o) (by have := h.z_tmp; rw [h.lenZ] at ho; omega),
          hμ5_out (z + o) (by have := h.z_tmp; rw [h.lenZ] at ho; omega)
            (by rw [h.lenZ] at ho; rcases h.tot_apart_z with h' | h' <;> [exact Or.inr (by omega); exact Or.inl (by omega)])]
        exact h.segZ o ho
      · intro o ho; simp only [List.length_map, List.length_range] at ho
        rw [hkb (tmpX + o) ⟨by omega, Or.inl (by omega)⟩, hsegXa o (by simp; exact ho)]
        simp only [List.getElem_map, List.getElem_range, add_zero]
        rw [hkeep5 (x + o) (by have := h.x_tmp; omega),
          hμ5_out (x + o) (by have := h.x_tmp; omega)
            (by rcases h.tot_apart_x with h' | h' <;> [exact Or.inr (by omega); exact Or.inl (by omega)]),
          Seg.getD h.segX (by rw [h.lenX]; exact ho)]
      · intro o ho; simp only [List.length_map, List.length_range] at ho
        rw [hsegYb o (by simp; exact ho)]
        simp only [List.getElem_map, List.getElem_range, add_zero]
        rw [hka (y + o) ⟨by have := h.y_tmp; omega, Or.inl (by have := h.y_tmp; omega)⟩,
          hkeep5 (y + o) (by have := h.y_tmp; omega),
          hμ5_out (y + o) (by have := h.y_tmp; omega)
            (by rcases h.tot_apart_y with h' | h' <;> [exact Or.inr (by omega); exact Or.inl (by omega)]),
          Seg.getD h.segY (by rw [h.lenY]; exact ho)]
      · intro o ho; simp only [List.length_map, List.length_range] at ho
        rw [hKeepb_lo (ones + o) (by have := h.ones_tmp; omega),
          hμ5_out (ones + o) (by have := h.ones_tmp; omega)
            (by rcases h.tot_apart_ones with h' | h' <;> [exact Or.inr (by omega); exact Or.inl (by omega)])]
        exact h.segOnes o (by simp; exact ho)
      · intro o ho
        rw [hKeepb_lo (rq + o) (by have := h.rq_tmp; rw [h.lenRQ] at ho; omega),
          hμ5_out (rq + o) (by have := h.rq_tmp; rw [h.lenRQ] at ho; omega)
            (by rw [h.lenRQ] at ho; rcases h.tot_apart_rq with h' | h' <;> [exact Or.inr (by omega); exact Or.inl (by omega)])]
        exact h.segRQ o ho
      · intro v hv
        have := h.inZ v hv
        have h1 := h.hV_ge
        have h2 : ((s * P : ℕ) : ℤ) ≤ ((sMax * P : ℕ) : ℤ) := by exact_mod_cast hMv_le
        exact ⟨this.1, by omega⟩
      · intro i hi; rw [encTriples_length, List.length_append] at hi
        have hlt : trBuf + i < fr := by
          have h1 : si * (2 * sMax * (nn * F2)) ≤ sLen * (2 * sMax * (nn * F2)) :=
            Nat.mul_le_mul_right _ hsi.le
          have h2 := h.room; rw [← hnn_def] at h2; omega
        rw [hKeepb_tr (trBuf + i) (by omega) hlt]
        exact hseg i (by rw [encTriples_length, List.length_append]; exact hi)
      · rw [List.length_append]
        have h1 : 2 * (s - 1) * (n * n * F2) ≤ 2 * sMax * (nn * F2) := by
          rw [← hnn_def]; exact Nat.mul_le_mul_right _ (by omega)
        have h2 : (si + 1) * (2 * sMax * (nn * F2)) ≤ sLen * (2 * sMax * (nn * F2)) :=
          Nat.mul_le_mul_right _ hsi
        rw [Nat.add_mul, Nat.one_mul] at h2
        have h3 := h.room; rw [← hnn_def] at h3; omega
    have hOneS_call := (srListOneS_meets (lim := lim) (Pprog := Pprog) (d := d + 1) hOneS hMod hEmod
      hLst hOneSPre).mono_time (show srListOneST nn V s (TL [n, q, F2]) ≤ srListOneST nn V sMax (TL [n, q, F2]) by
        unfold srListOneST; exact Nat.add_le_add_right (Nat.mul_le_mul_right _ hs_le) _)
    refine Ends.callLast hOneS_call ?_ ?_ (by have := h.hdepth; omega) (by simp [Expr.cost]; omega)
    swap
    · refine ⟨?_, by simp [Expr.val, Op.eval, frame, setLocal, hnn_def, hMv_def, List.length_append, Nat.cast_add, Nat.cast_mul]⟩
      intro e he; simp at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [Expr.Safe, Expr.val, Op.eval, frame, setLocal, abs_le]
      all_goals (
        have h1 : si * (2 * sMax * (nn * F2)) ≤ sLen * (2 * sMax * (nn * F2)) :=
          Nat.mul_le_mul_right _ hsi.le
        have := h.tmp_cnt; have := h.cnt_tr; have := h.room; rw [← hnn_def] at *; omega)
    rintro rnew μc ⟨Ladd, hrnew, hLadd_len, hLadd_sub, hLadd_cov, hseg_c, hout_c⟩
    refine ⟨by simp [frame, setLocal], Lcls ++ Ladd, (s : ℤ), (Mv : ℤ), rY, μc, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [List.length_append, Nat.add_mul, Nat.one_mul]
      rw [← hnn_def] at hLadd_len
      have h1 : 2 * (s - 1) * (nn * F2) ≤ 2 * sMax * (nn * F2) := Nat.mul_le_mul_right _ (by omega)
      omega
    · intro t ht; simp only [List.mem_append] at ht
      rcases ht with ht | ht
      · exact hsub t ht
      · exact hLadd_sub t ht
    · intro si' hsi' b hb1 hbs l hl t ht
      by_cases hlt : si' < si
      · exact List.mem_append_left _ (hcov si' hlt b hb1 hbs l hl t ht)
      · have hseq : si' = si := by omega
        subst hseq
        rw [List.getD_eq_getElem _ _ hsi_S] at hbs ht
        exact List.mem_append_right _ (hLadd_cov b hb1 hbs l hl t ht)
    · simpa [List.append_assoc] using hseg_c
    · intro a ha
      rw [hout_c a (by have := h.tmp_cnt; have := h.cnt_tr; omega) (Or.inl (by omega)), hKeepb_lo a ha]
    · simp only [update_frame_setLocal, setLocal, hrnew, List.length_append, Nat.cast_add]
      congr 1; push_cast; ring_nf
  case done =>
    rintro σ - ⟨Lcls, sv, mv, dv, μ', hlen, hsub, hcov, hseg, hkeep5, rfl⟩
    light_set ((L0.length + Lcls.length : ℕ) : ℤ) using frame
    refine ⟨Lcls, rfl, hlen, fun t => ⟨hsub t, ?_⟩, hseg, fun o ho => ?_, fun a ha hout => ?_⟩
    · rintro ⟨hi, hj, hk, hrq, hfalse⟩
      have hbnd : |mget X n t.1 t.2.2 + mget Y n t.2.2 t.2.1 - mget Z n t.1 t.2.1| < 3 * (2 : ℤ) ^ H := by
        have h1 : t.1 * n + t.2.2 < X.length := by
          rw [h.lenX]; have : (t.1 + 1) * n ≤ n * n := Nat.mul_le_mul_right n hi
          rw [Nat.add_mul, Nat.one_mul] at this; omega
        have h2 : t.2.2 * n + t.2.1 < Y.length := by
          rw [h.lenY]; have : (t.2.2 + 1) * n ≤ n * n := Nat.mul_le_mul_right n hk
          rw [Nat.add_mul, Nat.one_mul] at this; omega
        have h3 : t.1 * n + t.2.1 < Z.length := by
          rw [h.lenZ]; have : (t.1 + 1) * n ≤ n * n := Nat.mul_le_mul_right n hi
          rw [Nat.add_mul, Nat.one_mul] at this; omega
        have hx := h.inX (X.getD (t.1 * n + t.2.2) 0) (by rw [List.getD_eq_getElem _ _ h1]; exact List.getElem_mem h1)
        have hy := h.inY (Y.getD (t.2.2 * n + t.2.1) 0) (by rw [List.getD_eq_getElem _ _ h2]; exact List.getElem_mem h2)
        have hz := h.inZ (Z.getD (t.1 * n + t.2.1) 0) (by rw [List.getD_eq_getElem _ _ h3]; exact List.getElem_mem h3)
        simp only [mget]
        rw [abs_lt]; constructor <;> omega
      have hS_fin : H + 3 ≤ Slist.toFinset.card := by
        rw [List.toFinset_card_of_nodup h.S_nodup, h.lenS]; exact h.S_card
      obtain ⟨s, hs_fin, b, hb1, hbs, l, hl, hmod⟩ :=
        (srFalse_iff_quotient h.P_pos (fun s hs => (h.S_prime s (List.mem_toFinset.mp hs)).1)
          hS_fin (fun s hs => h.mod_le_q s (List.mem_toFinset.mp hs)) hbnd).mp hfalse
      obtain ⟨si, hsi, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp hs_fin)
      have hsi_lt : si < sLen := by rw [← h.lenS]; exact hsi
      have ht_sol : t ∈ srQuotSols n P (Slist.getD si 0) b l q X Y Z RQ := by
        rw [List.getD_eq_getElem _ _ hsi]
        simp only [srQuotSols, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
        exact ⟨⟨hi, hj, hk⟩, hrq, hmod⟩
      exact hcov si hsi_lt b hb1 (by rwa [List.getD_eq_getElem _ _ hsi]) l hl t ht_sol
    · dsimp only; rw [hkeep5 (total + o) (by have := h.tot_tmp; omega)]; exact hμ5_tot o ho
    · dsimp only; rw [hkeep5 a ha]; exact hμ5_out a ha hout
  case bound =>
    rintro j σ _ - ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩; simp [Expr.Safe, Expr.val, frame]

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
# Outer reduction for `2.8536759`: brute-force fallback & Pass-2 + listing loop

* `srAeBruteBody` / `srAeBrute_meets`: `O(n^3)` exact triangle check on shifted arrays `X, Y, Z`
  (used as the small-`n` fallback when parameter bounds do not yet hold).
* `srPass2InnerBody` / `srPass2Inner_meets`: inner `c2 < R` loop calling `FlD.actBody` and
  `srListClassBody`.
* `srPass2LoopBody` / `srPass2Loop_meets`: outer `c1 < R` loop running Pass-2 filtering
  (`srFilterPhaseA` + `srFilterPhaseB`) and `srPass2InnerBody`, accumulating all false-pass
  triples into `trBuf` and writing `total[o]` for every output `o < n^2`.
-/

namespace APSPResearch
namespace Modular

open Finset Light

/-! ## 1. Small-`n` brute-force fallback on shifted arrays -/

/-- `srAeBruteK(n, X, Y, Z, i, j)`: returns `1` iff `∃ k < n, X[i,k] + Y[k,j] = Z[i,j]`, else `0`.
Locals: 0 n, 1 x, 2 y, 3 z, 4 i, 5 j, 6 k, 7 found, 8 diff. -/
def srAeBruteKBody : Stmt :=
  .set 7 (k 0) ;;
  .for 6 (v 0) (
    .set 8 (M (v 1 +' v 4 *' v 0 +' v 6) +' M (v 2 +' v 6 *' v 0 +' v 5) -'
      M (v 3 +' v 4 *' v 0 +' v 5)) ;;
    .ite (Cond.eq (v 8) (k 0)) (.set 7 (k 1)) .skip) ;;
  .set 0 (v 7)

def srAeBruteKT (n : ℕ) : ℕ := 50 * n + 50

theorem srAeBruteK_meets {lim : Limits} {P : Program} {d p : ℕ}
    (hp : P[p]? = some srAeBruteKBody) {μ : ℕ → ℤ} {n x y z i j V : ℕ} {X Y Z : List ℤ}
    (hn : 1 ≤ n) (hi : i < n) (hj : j < n)
    (hlenX : X.length = n * n) (hlenY : Y.length = n * n) (hlenZ : Z.length = n * n)
    (hsegX : Seg μ x X) (hsegY : Seg μ y Y) (hsegZ : Seg μ z Z)
    (hinX : ∀ v ∈ X, 0 ≤ v ∧ v ≤ (V : ℤ))
    (hinY : ∀ v ∈ Y, 0 ≤ v ∧ v ≤ (V : ℤ))
    (hinZ : ∀ v ∈ Z, 0 ≤ v ∧ v ≤ (V : ℤ))
    (hx_sp : x + n * n ≤ lim.space) (hy_sp : y + n * n ≤ lim.space) (hz_sp : z + n * n ≤ lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hVw : 4 * (V : ℤ) + 4 ≤ lim.word) :
    Meets lim P p d [(n : ℤ), x, y, z, i, j] μ (srAeBruteKT n)
      fun r μ' =>
        r = ThreeSumApsp.flag (∃ k < n, mget X n i k + mget Y n k j = mget Z n i j) ∧ μ' = μ := by
  apply Meets.of_body hp
  unfold srAeBruteKBody srAeBruteKT
  have hw0 : (0 : ℤ) ≤ lim.word := by omega
  have hw1 : (1 : ℤ) ≤ lim.word := by omega
  have hnw : (n : ℤ) ≤ lim.word := by
    have : n ≤ n * n := Nat.le_mul_of_pos_left n hn; omega
  have hnn_w : ((n * n : ℕ) : ℤ) ≤ lim.word := by omega
  have h_ij : i * n + j < n * n := by
    have : (i + 1) * n ≤ n * n := Nat.mul_le_mul_right n hi
    rw [Nat.add_mul, Nat.one_mul] at this; omega
  have hinw : (i : ℤ) * n ≤ lim.word := by
    have : ((i * n : ℕ) : ℤ) ≤ ((n * n : ℕ) : ℤ) := by exact_mod_cast (show i * n ≤ n * n by omega)
    push_cast at this; omega
  refine Ends.setToThen (0 : ℤ) ?_ (by simp [Expr.Gives, Expr.Safe]; exact hw0) (by simp [Expr.cost])
  let InvK : ℕ → State → Prop := fun k σ =>
    ∃ (fv dv : ℤ),
      fv = ThreeSumApsp.flag (∃ k' < k, mget X n i k' + mget Y n k' j = mget Z n i j) ∧
      σ = ⟨frame [(n : ℤ), x, y, z, i, j, k, fv, dv], μ⟩
  refine Ends.next (n * (1 + 40 + 7) + 1 + 5)
    (Ends.for InvK n 40 ?startK ?roundK ?doneK ?boundK hnw le_rfl) (by simp only [Expr.cost]; omega)
  case startK =>
    refine ⟨0, 0, by simp [ThreeSumApsp.flag], ?_⟩
    simp only [update_frame_setLocal, setLocal, Nat.cast_zero]
    congr 1; exact (frame_append_zeros [(n : ℤ), x, y, z, i, j, 0, 0] 1).symm
  case boundK => rintro k σ _ - ⟨_, _, _, rfl⟩; simp [Expr.Safe, Expr.val, frame]
  case doneK =>
    rintro σ - ⟨fv, dv, hfv, rfl⟩
    light_set fv using frame
    exact ⟨hfv, rfl⟩
  case roundK =>
    rintro k σ hk - ⟨fv, dv, hfv, rfl⟩
    have h_ik : i * n + k < n * n := by
      have : (i + 1) * n ≤ n * n := Nat.mul_le_mul_right n hi
      rw [Nat.add_mul, Nat.one_mul] at this; omega
    have h_kj : k * n + j < n * n := by
      have : (k + 1) * n ≤ n * n := Nat.mul_le_mul_right n hk
      rw [Nat.add_mul, Nat.one_mul] at this; omega
    have hrx : μ (x + (i * n + k)) = mget X n i k := by
      rw [Seg.getD hsegX (by rw [hlenX]; exact h_ik)]; rfl
    have hry : μ (y + (k * n + j)) = mget Y n k j := by
      rw [Seg.getD hsegY (by rw [hlenY]; exact h_kj)]; rfl
    have hrz : μ (z + (i * n + j)) = mget Z n i j := by
      rw [Seg.getD hsegZ (by rw [hlenZ]; exact h_ij)]; rfl
    have hbx := hinX (mget X n i k) (by
      simp only [mget]; rw [List.getD_eq_getElem _ _ (by rw [hlenX]; exact h_ik)]; exact List.getElem_mem _)
    have hby := hinY (mget Y n k j) (by
      simp only [mget]; rw [List.getD_eq_getElem _ _ (by rw [hlenY]; exact h_kj)]; exact List.getElem_mem _)
    have hbz := hinZ (mget Z n i j) (by
      simp only [mget]; rw [List.getD_eq_getElem _ _ (by rw [hlenZ]; exact h_ij)]; exact List.getElem_mem _)
    have hknw : (k : ℤ) * n ≤ lim.word := by
      have : ((k * n : ℕ) : ℤ) ≤ ((n * n : ℕ) : ℤ) := by exact_mod_cast (show k * n ≤ n * n by omega)
      push_cast at this; omega
    set diff := mget X n i k + mget Y n k j - mget Z n i j
    have hdiff_b : -lim.word ≤ diff ∧ diff ≤ lim.word := by omega
    refine Ends.setToThen diff ?_ ?_ (by simp [Expr.cost])
    swap
    · refine ⟨?_, ?_⟩
      · simp only [Expr.Safe, Expr.val, Op.eval, frame, List.getD_cons_zero, List.getD_cons_succ,
          Limits.Addr, abs_le]
        refine ⟨⟨⟨⟨⟨trivial, ⟨trivial, trivial, by omega⟩, by omega⟩, trivial, by omega⟩,
            by omega, by omega⟩,
          ⟨⟨⟨trivial, ⟨trivial, trivial, by omega⟩, by omega⟩, trivial, by omega⟩,
            by omega, by omega⟩, ?_⟩,
          ⟨⟨⟨trivial, ⟨trivial, trivial, by omega⟩, by omega⟩, trivial, by omega⟩,
            by omega, by omega⟩, ?_⟩
        · have e1 : ((x : ℤ) + (i : ℤ) * n + k).toNat = x + (i * n + k) := by omega
          have e2 : ((y : ℤ) + (k : ℤ) * n + j).toNat = y + (k * n + j) := by omega
          rw [e1, e2, hrx, hry]; omega
        · have e1 : ((x : ℤ) + (i : ℤ) * n + k).toNat = x + (i * n + k) := by omega
          have e2 : ((y : ℤ) + (k : ℤ) * n + j).toNat = y + (k * n + j) := by omega
          have e3 : ((z : ℤ) + (i : ℤ) * n + j).toNat = z + (i * n + j) := by omega
          rw [e1, e2, e3, hrx, hry, hrz]; omega
      · simp only [Expr.val, Op.eval, frame, List.getD_cons_zero, List.getD_cons_succ]
        have e1 : ((x : ℤ) + (i : ℤ) * n + k).toNat = x + (i * n + k) := by omega
        have e2 : ((y : ℤ) + (k : ℤ) * n + j).toNat = y + (k * n + j) := by omega
        have e3 : ((z : ℤ) + (i : ℤ) * n + j).toNat = z + (i * n + j) := by omega
        rw [e1, e2, e3, hrx, hry, hrz]
    · refine Ends.ite 5 (by simp [Cond.Safe, Expr.Safe]; omega)
        (fun h0 => ?_) (fun hne => ?_) (by simp [Cond.cost, Expr.cost])
      · simp only [Cond.Holds, Expr.val, frame, setLocal, List.getD_cons_zero, List.getD_cons_succ] at h0
        refine Ends.setTo (1 : ℤ) ?_ (by simp [Expr.Gives, Expr.Safe]; omega) (by simp [Expr.cost])
        refine ⟨by simp [frame, setLocal], 1, diff, ?_, ?_⟩
        · have hex : ∃ k' < k + 1, mget X n i k' + mget Y n k' j = mget Z n i j :=
            ⟨k, by omega, by omega⟩
          simp only [ThreeSumApsp.flag, if_pos hex]
        · simp [update_frame_setLocal, setLocal]
      · simp only [Cond.Holds, Expr.val, frame, setLocal, List.getD_cons_zero, List.getD_cons_succ] at hne
        refine Ends.skip ⟨by simp [frame, setLocal], fv, diff, ?_, ?_⟩
        · rw [hfv]; unfold ThreeSumApsp.flag; congr 1; apply propext
          constructor
          · rintro ⟨k', hk', heq⟩; exact ⟨k', by omega, heq⟩
          · rintro ⟨k', hk', heq⟩
            by_cases hlt' : k' < k
            · exact ⟨k', hlt', heq⟩
            · have : k' = k := by omega
              subst this; omega
        · simp [update_frame_setLocal, setLocal]

/-- `srAeBrute(n, X, Y, Z, out)`:
Locals: 0 n, 1 x, 2 y, 3 z, 4 out, 5 i, 6 j, 7 found. -/
def srAeBruteBody (pK : ℕ) : Stmt :=
  .for 5 (v 0) (
    .for 6 (v 0) (
      .call pK [v 0, v 1, v 2, v 3, v 5, v 6] 7 ;;
      .store (v 4 +' v 5 *' v 0 +' v 6) (v 7))) ;;
  .set 0 (k 0)

def srAeBruteT (n : ℕ) : ℕ := 60 * (n * n * n) + 120 * (n * n) + 60 * n + 60

set_option maxHeartbeats 600000 in
theorem srAeBrute_meets {lim : Limits} {P : Program} {d p pK : ℕ}
    (hp : P[p]? = some (srAeBruteBody pK)) (hK : P[pK]? = some srAeBruteKBody)
    {μ : ℕ → ℤ} {n x y z out V : ℕ} {X Y Z : List ℤ}
    (hn : 1 ≤ n) (hlenX : X.length = n * n) (hlenY : Y.length = n * n) (hlenZ : Z.length = n * n)
    (hsegX : Seg μ x X) (hsegY : Seg μ y Y) (hsegZ : Seg μ z Z)
    (hinX : ∀ v ∈ X, 0 ≤ v ∧ v ≤ (V : ℤ))
    (hinY : ∀ v ∈ Y, 0 ≤ v ∧ v ≤ (V : ℤ))
    (hinZ : ∀ v ∈ Z, 0 ≤ v ∧ v ≤ (V : ℤ))
    (hout_x : out + n * n ≤ x) (hx_y : x + n * n ≤ y) (hy_z : y + n * n ≤ z)
    (hz_sp : z + n * n ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word)
    (hVw : 4 * (V : ℤ) + 4 ≤ lim.word) (hd : d + 1 ≤ lim.depth) :
    Meets lim P p d [(n : ℤ), x, y, z, out] μ (srAeBruteT n)
      fun r μ' =>
        r = 0 ∧
        Seg μ' out ((List.range (n * n)).map fun q =>
          ThreeSumApsp.flag (∃ k < n,
            mget X n (q / n) k + mget Y n k (q % n) = mget Z n (q / n) (q % n))) ∧
        (∀ a, Outside out (n * n) a → μ' a = μ a) := by
  apply Meets.of_body hp
  unfold srAeBruteBody srAeBruteT
  have hw0 : (0 : ℤ) ≤ lim.word := by omega
  have hw1 : (1 : ℤ) ≤ lim.word := by omega
  have hnw : (n : ℤ) ≤ lim.word := by
    have : n ≤ n * n := Nat.le_mul_of_pos_left n hn; omega
  have hnn_w : ((n * n : ℕ) : ℤ) ≤ lim.word := by omega
  let flagAt : ℕ → ℕ → ℤ := fun i j =>
    ThreeSumApsp.flag (∃ k < n, mget X n i k + mget Y n k j = mget Z n i j)
  let InvI : ℕ → State → Prop := fun i σ =>
    ∃ (jv fv : ℤ) (μ' : ℕ → ℤ),
      (∀ i' < i, ∀ j < n, μ' (out + (i' * n + j)) = flagAt i' j) ∧
      (∀ a, Outside out (n * n) a → μ' a = μ a) ∧
      σ = ⟨frame [(n : ℤ), x, y, z, out, i, jv, fv], μ'⟩
  let Tj := srAeBruteKT n + 30
  let Ti := n * (1 + Tj + 7) + 1 + 5
  have hTout : n * (1 + Ti + 7) + 1 + 5 + 10 ≤ 60 * (n * n * n) + 120 * (n * n) + 60 * n + 60 := by
    dsimp [Ti, Tj, srAeBruteKT]
    have h1 : n * (1 + (n * (1 + (50 * n + 50 + 30) + 7) + 1 + 5) + 7) =
        50 * (n * n * n) + 88 * (n * n) + 14 * n := by ring
    rw [h1]; omega
  refine Ends.next (n * (1 + Ti + 7) + 1 + 5)
    (Ends.for InvI n Ti ?startI ?roundI ?doneI ?boundI hnw le_rfl)
    (le_trans (Nat.le_add_right _ 10) hTout)
  case startI =>
    refine ⟨0, 0, μ, fun _ h => (Nat.not_lt_zero _ h).elim, fun _ _ => rfl, ?_⟩
    simp only [update_frame_setLocal, setLocal, Nat.cast_zero]
    congr 1; exact (frame_append_zeros [(n : ℤ), x, y, z, out, 0] 2).symm
  case boundI => rintro _ _ _ - ⟨_, _, _, _, _, rfl⟩; simp [Expr.Safe, Expr.val, frame]
  case doneI =>
    rintro σ - ⟨_, _, μ', hdone, hout, rfl⟩
    refine Ends.setTo 0 ⟨rfl, fun q hq => ?_, hout⟩ (by simp [Expr.Gives, Expr.Safe]; omega)
      (by simp [Expr.cost]; omega)
    simp only [List.length_map, List.length_range] at hq
    simp only [List.getElem_map, List.getElem_range]
    have hi : q / n < n := Nat.div_lt_of_lt_mul hq
    have hj : q % n < n := Nat.mod_lt q hn
    have hq_eq : q / n * n + q % n = q := Nat.div_add_mod' q n
    have h1 := hdone (q / n) hi (q % n) hj
    rwa [hq_eq] at h1
  case roundI =>
    rintro i σ hi - ⟨jv, fv0, μ', hdoneI, houtI, rfl⟩
    let InvJ : ℕ → State → Prop := fun j σ1 =>
      ∃ (fv' : ℤ) (μ1 : ℕ → ℤ),
        (∀ i' < i, ∀ j' < n, μ1 (out + (i' * n + j')) = flagAt i' j') ∧
        (∀ j' < j, μ1 (out + (i * n + j')) = flagAt i j') ∧
        (∀ a, Outside out (n * n) a → μ1 a = μ a) ∧
        σ1 = ⟨frame [(n : ℤ), x, y, z, out, i, j, fv'], μ1⟩
    refine Ends.for InvJ n Tj ?startJ ?roundJ ?doneJ ?boundJ hnw le_rfl
    case startJ =>
      refine ⟨fv0, μ', hdoneI, fun _ h => (Nat.not_lt_zero _ h).elim, houtI, ?_⟩
      simp [update_frame_setLocal, setLocal]
    case boundJ => rintro _ _ _ - ⟨_, _, _, _, _, rfl⟩; simp [Expr.Safe, Expr.val, frame]
    case doneJ =>
      rintro σ2 - ⟨fv', μ2, h1, h2, h3, rfl⟩
      refine ⟨by simp [frame], (n : ℤ), fv', μ2, fun i' hi' j' hj' => ?_, h3, ?_⟩
      · by_cases hlt : i' < i
        · exact h1 i' hlt j' hj'
        · have heq : i' = i := by omega
          subst heq; exact h2 j' hj'
      · simp [update_frame_setLocal, setLocal]
    case roundJ =>
      rintro j σ2 hj - ⟨fv', μ2, h1, h2, h3, rfl⟩
      have h_ij : i * n + j < n * n := by
        have : (i + 1) * n ≤ n * n := Nat.mul_le_mul_right n hi
        rw [Nat.add_mul, Nat.one_mul] at this; omega
      have hinw : (i : ℤ) * n ≤ lim.word := by
        have : ((i * n : ℕ) : ℤ) ≤ ((n * n : ℕ) : ℤ) := by exact_mod_cast (show i * n ≤ n * n by omega)
        push_cast at this; omega
      have hK_call := srAeBruteK_meets (lim := lim) (P := P) (d := d + 1) hK (μ := μ2) (n := n)
        (x := x) (y := y) (z := z) (i := i) (j := j) (V := V) hn hi hj hlenX hlenY hlenZ
        (fun o ho => by rw [h3 _ (Or.inr (by omega))]; exact hsegX o ho)
        (fun o ho => by rw [h3 _ (Or.inr (by omega))]; exact hsegY o ho)
        (fun o ho => by rw [h3 _ (Or.inr (by omega))]; exact hsegZ o ho)
        hinX hinY hinZ (by omega) (by omega) hz_sp hsw hVw
      refine Ends.callToThen hK_call ?_ ?_ hd (by simp [Expr.cost]; omega)
      swap
      · refine ⟨?_, by simp [Expr.val, frame]⟩
        intro e he; simp at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [Expr.Safe]
      rintro r_k μ3 ⟨hrk, rfl⟩
      have hfv_b : -lim.word ≤ r_k ∧ r_k ≤ lim.word := by
        rw [hrk]; unfold ThreeSumApsp.flag; split_ifs <;> omega
      light_store (out + (i * n + j)) r_k using frame, setLocal, hfv_b.1, hfv_b.2
      dsimp only
      refine ⟨by simp [frame, setLocal], r_k, Function.update μ3 (out + (i * n + j)) r_k,
        fun i' hi' j' hj' => ?_, fun j' hj' => ?_, fun a ha => ?_, ?_⟩
      · rw [Function.update_of_ne (by
          have : (i' + 1) * n ≤ i * n := Nat.mul_le_mul_right n hi'
          rw [Nat.add_mul, Nat.one_mul] at this; omega)]
        exact h1 i' hi' j' hj'
      · by_cases hlt' : j' < j
        · rw [Function.update_of_ne (by omega)]; exact h2 j' hlt'
        · have heq : j' = j := by omega
          subst heq; rw [Function.update_self]; exact hrk
      · rw [Function.update_of_ne (by simp only [Outside] at ha; rcases ha with ha | ha <;> omega)]
        exact h3 a ha
      · simp [update_frame_setLocal, setLocal]

/-! ## 2. Inner Pass-2 loop (`for c2 < R`) -/

/-- `srPass2Inner(n, nn, q, R, F2, sBase, sLen, X, Y, Z, ones, cls2, mod2, rq, total, tmpX,
tmpCnt, trBuf, trCap, bufLen)`:
Locals: 0 n, 1 nn, 2 q, 3 R, 4 F2, 5 sBase, 6 sLen, 7 x, 8 y, 9 z, 10 ones, 11 cls2, 12 mod2,
13 rq, 14 total, 15 tmpX, 16 tmpCnt, 17 trBuf, 18 trCap, 19 bufLen, 20 c2, 21 P, 22 dummy. -/
def srPass2InnerBody (pAct pCls : ℕ) : Stmt :=
  .for 20 (v 3) (
    .set 21 (M (v 12 +' v 20)) ;;
    .call pAct [v 1, v 11, v 20, v 13] 22 ;;
    .call pCls [v 0, v 1, v 2, v 4, v 21, v 5, v 6, v 7, v 8, v 9, v 10, v 13, v 14,
      v 15, v 16, v 17, v 18, v 19] 19) ;;
  .set 0 (v 19)

def srPass2InnerT (nn R V sLen sMax tCnt tLst : ℕ) : ℕ :=
  R * (40 * nn + 20 + srListClassT nn V sLen sMax tCnt tLst + 100) + 50

structure SrPass2InnerPre (lim : Limits) (needC needL : List ℕ → Need) (TC TL : List ℕ → ℕ)
    (d : ℕ) (μ : ℕ → ℤ)
    (n H q R F2 sBase sLen sMax x y z ones cls2 mod2 rq total tmpX tmpCnt trBuf trCap V Pmax tCnt : ℕ)
    (X Y Z : List ℤ) (Slist : List ℕ) (L0 : List (ℕ × ℕ × ℕ)) (cls2Fn mod2Fn : ℕ → ℕ) : Prop where
  n_pos : 1 ≤ n
  q_pow : ∃ e, q = 2 ^ e
  R_pos : 1 ≤ R
  lenS : Slist.length = sLen
  S_nodup : Slist.Nodup
  S_card : H + 3 ≤ sLen
  S_prime : ∀ s ∈ Slist, Nat.Prime s ∧ s ≤ sMax
  segS : SegN μ sBase Slist
  lenX : X.length = n * n
  lenY : Y.length = n * n
  lenZ : Z.length = n * n
  segX : Seg μ x X
  segY : Seg μ y Y
  segZ : Seg μ z Z
  inX : ∀ v ∈ X, 0 ≤ v ∧ v < (2 : ℤ) ^ H
  inY : ∀ v ∈ Y, 0 ≤ v ∧ v < (2 : ℤ) ^ H
  inZ : ∀ v ∈ Z, 0 ≤ v ∧ v < (2 : ℤ) ^ H
  segOnes : Seg μ ones (List.replicate (n * n) (1 : ℤ))
  segCls2 : ∀ o < n * n, μ (cls2 + o) = (cls2Fn o : ℤ)
  segMod2 : ∀ c < R, μ (mod2 + c) = (mod2Fn c : ℤ)
  mod2_ok : ∀ c < R, 1 ≤ mod2Fn c ∧ mod2Fn c ≤ Pmax
  mod_le_q : ∀ c < R, ∀ s ∈ Slist, 2 * s * mod2Fn c ≤ q
  cap_ok : ∀ c < R, ∀ o < n * n, cls2Fn o = c →
    ((Finset.range n).filter fun k =>
      srFalse (mod2Fn c) (mget X n (o / n) k) (mget Y n k (o % n)) (mget Z n (o / n) (o % n))).card ≤ F2
  segL0 : Seg μ trBuf (encTriples L0)
  -- Layout: everything below tmpX, rq and total pairwise apart from each other and from x,y,z,sBase,ones,cls2,mod2
  x_tmp : x + n * n ≤ tmpX
  y_tmp : y + n * n ≤ tmpX
  z_tmp : z + n * n ≤ tmpX
  s_tmp : sBase + sLen ≤ tmpX
  ones_tmp : ones + n * n ≤ tmpX
  cls2_tmp : cls2 + n * n ≤ tmpX
  mod2_tmp : mod2 + R ≤ tmpX
  rq_tmp : rq + n * n ≤ tmpX
  tot_tmp : total + n * n ≤ tmpX
  rq_apart_x : x + n * n ≤ rq ∨ rq + n * n ≤ x
  rq_apart_y : y + n * n ≤ rq ∨ rq + n * n ≤ y
  rq_apart_z : z + n * n ≤ rq ∨ rq + n * n ≤ z
  rq_apart_s : sBase + sLen ≤ rq ∨ rq + n * n ≤ sBase
  rq_apart_ones : ones + n * n ≤ rq ∨ rq + n * n ≤ ones
  rq_apart_cls2 : cls2 + n * n ≤ rq ∨ rq + n * n ≤ cls2
  rq_apart_mod2 : mod2 + R ≤ rq ∨ rq + n * n ≤ mod2
  tot_apart_x : x + n * n ≤ total ∨ total + n * n ≤ x
  tot_apart_y : y + n * n ≤ total ∨ total + n * n ≤ y
  tot_apart_z : z + n * n ≤ total ∨ total + n * n ≤ z
  tot_apart_s : sBase + sLen ≤ total ∨ total + n * n ≤ sBase
  tot_apart_ones : ones + n * n ≤ total ∨ total + n * n ≤ ones
  tot_apart_cls2 : cls2 + n * n ≤ total ∨ total + n * n ≤ cls2
  tot_apart_mod2 : mod2 + R ≤ total ∨ total + n * n ≤ mod2
  tot_apart_rq : rq + n * n ≤ total ∨ total + n * n ≤ rq
  tmp_cnt : tmpX + 3 * (n * n) ≤ tmpCnt
  cnt_tr : tmpCnt + n * n ≤ trBuf
  room : 3 * (L0.length + R * (sLen * (2 * sMax * (n * n * F2)))) ≤ trCap
  hV_ge : (2 : ℤ) ^ H + ((sMax * Pmax : ℕ) : ℤ) ≤ (V : ℤ)
  hsw : (lim.space : ℤ) ≤ lim.word
  hword : 4 * (V : ℤ) + 4 * ((sMax * Pmax : ℕ) : ℤ) + 16 ≤ lim.word
  hqw : (2 * q + 16 : ℤ) ≤ lim.word
  hRw : (R : ℤ) ≤ lim.word
  hF2w : (F2 : ℤ) ≤ lim.word
  hsp : trBuf + trCap + (Nat.log 2 (V + 1) + 2) ≤ lim.space
  hcntT : ∀ c < R, TC [n, mod2Fn c] ≤ tCnt
  hcntNeed : ∀ c < R, (needC [n, mod2Fn c]).Ok lim (trBuf + trCap) (d + 2)
  hlstNeed : (needL [n, q, F2]).Ok lim (trBuf + trCap) (d + 3)
  hdepth : d + 5 ≤ lim.depth

set_option maxHeartbeats 1200000 in
theorem srPass2Inner_meets {lim : Limits} {Pprog : Program}
    {d p pAct pCls pMod pCnt pMerge pOneS pEmod pLst : ℕ}
    {TC TL : List ℕ → ℕ} {needC needL : List ℕ → Need}
    (hp : Pprog[p]? = some (srPass2InnerBody pAct pCls))
    (hAct : Pprog[pAct]? = some FlD.actBody)
    (hCls : Pprog[pCls]? = some (srListClassBody pMod pCnt pMerge pOneS))
    (hMod : Pprog[pMod]? = some (srModArrBody pEmod))
    (hEmod : Pprog[pEmod]? = some emodBody)
    (hCnt : SolvesN countTask Pprog pCnt TC needC)
    (hMerge : Pprog[pMerge]? = some FlD.mergeBody)
    (hOneS : Pprog[pOneS]? = some (srListOneSBody pMod pLst))
    (hLst : SolvesN listTask Pprog pLst TL needL)
    {μ : ℕ → ℤ}
    {n H q R F2 sBase sLen sMax x y z ones cls2 mod2 rq total tmpX tmpCnt trBuf trCap V Pmax tCnt : ℕ}
    {X Y Z : List ℤ} {Slist : List ℕ} {L0 : List (ℕ × ℕ × ℕ)} {cls2Fn mod2Fn : ℕ → ℕ}
    (h : SrPass2InnerPre lim needC needL TC TL d μ n H q R F2 sBase sLen sMax x y z ones cls2 mod2
      rq total tmpX tmpCnt trBuf trCap V Pmax tCnt X Y Z Slist L0 cls2Fn mod2Fn) :
    Meets lim Pprog p d
      [(n : ℤ), (n * n : ℕ), q, R, F2, sBase, sLen, x, y, z, ones, cls2, mod2, rq, total,
        tmpX, tmpCnt, trBuf, trCap, L0.length] μ
      (srPass2InnerT (n * n) R V sLen sMax tCnt (TL [n, q, F2]))
      fun r μ' =>
        ∃ Lnew : List (ℕ × ℕ × ℕ),
          r = ((L0.length + Lnew.length : ℕ) : ℤ) ∧
          Lnew.length ≤ R * (sLen * (2 * sMax * (n * n * F2))) ∧
          (∀ t, t ∈ Lnew ↔ t.1 < n ∧ t.2.1 < n ∧ t.2.2 < n ∧ cls2Fn (t.1 * n + t.2.1) < R ∧
            srFalse (mod2Fn (cls2Fn (t.1 * n + t.2.1)))
              (mget X n t.1 t.2.2) (mget Y n t.2.2 t.2.1) (mget Z n t.1 t.2.1)) ∧
          Seg μ' trBuf (encTriples (L0 ++ Lnew)) ∧
          (∀ o < n * n, μ' (total + o) =
            if cls2Fn o < R then
              (((Finset.range n).filter fun k =>
                srPass (mod2Fn (cls2Fn o))
                  (mget X n (o / n) k) (mget Y n k (o % n)) (mget Z n (o / n) (o % n))).card : ℤ)
            else μ (total + o)) ∧
          (∀ a < tmpX, Outside total (n * n) a → Outside rq (n * n) a → μ' a = μ a) := by
  apply Meets.of_body hp
  unfold srPass2InnerBody srPass2InnerT
  set nn := n * n with hnn_def
  set fr := trBuf + trCap with hfr_def
  have hsw := h.hsw
  have hfr_le : fr ≤ lim.space := by have := h.hsp; omega
  let Inv : ℕ → State → Prop := fun j σ =>
    ∃ (Lacc : List (ℕ × ℕ × ℕ)) (pv dv : ℤ) (μ' : ℕ → ℤ),
      Lacc.length ≤ j * (sLen * (2 * sMax * (nn * F2))) ∧
      (∀ t, t ∈ Lacc ↔ t.1 < n ∧ t.2.1 < n ∧ t.2.2 < n ∧ cls2Fn (t.1 * n + t.2.1) < j ∧
        srFalse (mod2Fn (cls2Fn (t.1 * n + t.2.1)))
          (mget X n t.1 t.2.2) (mget Y n t.2.2 t.2.1) (mget Z n t.1 t.2.1)) ∧
      Seg μ' trBuf (encTriples (L0 ++ Lacc)) ∧
      (∀ o < nn, μ' (total + o) =
        if cls2Fn o < j then
          (((Finset.range n).filter fun k =>
            srPass (mod2Fn (cls2Fn o))
              (mget X n (o / n) k) (mget Y n k (o % n)) (mget Z n (o / n) (o % n))).card : ℤ)
        else μ (total + o)) ∧
      (∀ a < tmpX, Outside total nn a → Outside rq nn a → μ' a = μ a) ∧
      σ = ⟨frame [(n : ℤ), (nn : ℕ), q, R, F2, sBase, sLen, x, y, z, ones, cls2, mod2, rq, total,
        tmpX, tmpCnt, trBuf, trCap, ((L0.length + Lacc.length : ℕ) : ℤ), (j : ℤ), pv, dv], μ'⟩
  let Tstep := 40 * nn + 20 + srListClassT nn V sLen sMax tCnt (TL [n, q, F2]) + 80
  have hT_le : R * (1 + Tstep + 7) + 1 + 5 + 10 ≤
      R * (40 * nn + 20 + srListClassT nn V sLen sMax tCnt (TL [n, q, F2]) + 100) + 50 := by
    have h1 : 1 + Tstep + 7 ≤ 40 * nn + 20 + srListClassT nn V sLen sMax tCnt (TL [n, q, F2]) + 100 := by
      dsimp [Tstep]; omega
    have h2 := Nat.mul_le_mul_left R h1; omega
  refine Ends.next (R * (1 + Tstep + 7) + 1 + 5)
    (Ends.for Inv R Tstep ?start ?round ?done ?bound h.hRw (by simp [Expr.cost]))
    (by omega)
  case start =>
    refine ⟨[], 0, 0, μ, by simp, fun t => by simp, by simpa using h.segL0,
      fun o _ => by simp, fun _ _ _ _ => rfl, ?_⟩
    simp only [update_frame_setLocal, setLocal, List.length_nil, Nat.add_zero, Nat.cast_zero]
    congr 1
    exact (frame_append_zeros [(n : ℤ), (nn : ℕ), q, R, F2, sBase, sLen, x, y, z, ones, cls2, mod2,
      rq, total, tmpX, tmpCnt, trBuf, trCap, L0.length, 0] 2).symm
  case bound =>
    rintro j σ _ - ⟨_, _, _, _, _, _, _, _, _, rfl⟩; simp [Expr.Safe, Expr.val, frame]
  case done =>
    rintro σ - ⟨Lacc, pv, dv, μ', hlen, hiff, hseg, htot, hout, rfl⟩
    light_set ((L0.length + Lacc.length : ℕ) : ℤ) using frame
    exact ⟨Lacc, rfl, hlen, hiff, hseg, htot, hout⟩
  case round =>
    rintro c2 σ hc2 - ⟨Lacc, pv, dv, μ', hlen, hiff, hseg, htot, hout, rfl⟩
    set Pv := mod2Fn c2 with hPv_def
    obtain ⟨hPv_pos, hPv_le⟩ := h.mod2_ok c2 hc2
    have hPv_read : μ' (mod2 + c2) = (Pv : ℤ) := by
      rw [hout (mod2 + c2) (by have := h.mod2_tmp; omega)
        (by rcases h.tot_apart_mod2 with h' | h' <;> [exact Or.inl (by omega); exact Or.inr (by omega)])
        (by rcases h.rq_apart_mod2 with h' | h' <;> [exact Or.inl (by omega); exact Or.inr (by omega)])]
      exact h.segMod2 c2 hc2
    -- 1. set 21 := mem[mod2 + c2] = Pv
    refine Ends.setToThen (Pv : ℤ) ?_ ?_ (by simp [Expr.cost]; omega)
    swap
    · refine ⟨?_, ?_⟩
      · simp only [Expr.Safe, Expr.val, Op.eval, frame, List.getD_cons_zero, List.getD_cons_succ,
          Limits.Addr, abs_le]
        refine ⟨⟨trivial, trivial, by have := h.mod2_tmp; have := h.tmp_cnt; have := h.cnt_tr; omega⟩,
          by omega, by have := h.mod2_tmp; have := h.tmp_cnt; have := h.cnt_tr; omega⟩
      · simp only [Expr.val, Op.eval, frame, List.getD_cons_zero, List.getD_cons_succ]
        have e1 : ((mod2 : ℤ) + (c2 : ℤ)).toNat = mod2 + c2 := by omega
        rw [e1, hPv_read]
    -- 2. call FlD.actBody(nn, cls2, c2, rq)
    have hact := FlD.act_meets (lim := lim) (P := Pprog) (d := d + 1) (μ := μ') (N := nn)
      (key := cls2) (dst := rq) (kk := (c2 : ℤ)) hAct hsw
      (by have := h.cls2_tmp; have := h.tmp_cnt; have := h.cnt_tr; omega)
      (by have := h.rq_tmp; have := h.tmp_cnt; have := h.cnt_tr; omega)
      (by rcases h.rq_apart_cls2 with h' | h' <;> [exact Or.inl (by omega); exact Or.inr (by omega)])
    refine Ends.callToThen hact ?_ ?_ (by have := h.hdepth; omega) (by simp [Expr.cost]; omega)
    swap
    · refine ⟨?_, by simp [Expr.val, frame, setLocal]⟩
      intro e he; simp at he; rcases he with rfl | rfl | rfl | rfl <;> simp [Expr.Safe]
    rintro r_act μ1 hμ1
    -- RQ list for class c2
    let RQ : List ℤ := (List.range nn).map fun o => if cls2Fn o = c2 then 1 else 0
    have hμ1_out : ∀ a, Outside rq nn a → μ1 a = μ' a := fun a ha => by rw [hμ1, wrote_rest ha]
    have hμ1_lo : ∀ a < tmpX, Outside total nn a → Outside rq nn a → μ1 a = μ a := fun a ha h1 h2 => by
      rw [hμ1_out a h2, hout a ha h1 h2]
    have hRQ_seg : Seg μ1 rq RQ := by
      intro o ho; simp only [RQ, List.length_map, List.length_range] at ho
      rw [hμ1, wrote_done ho, hout (cls2 + o) (by have := h.cls2_tmp; omega)
        (by rcases h.tot_apart_cls2 with h' | h' <;> [exact Or.inl (by omega); exact Or.inr (by omega)])
        (by rcases h.rq_apart_cls2 with h' | h' <;> [exact Or.inl (by omega); exact Or.inr (by omega)]),
        h.segCls2 o ho]
      simp only [RQ, List.getElem_map, List.getElem_range]
      by_cases heq : cls2Fn o = c2
      · simp [heq]
      · simp [heq, (show (cls2Fn o : ℤ) ≠ (c2 : ℤ) by omega)]
    -- 3. call srListClassBody
    have hClsPre : SrListClassPre lim needC needL TC TL (d + 1) μ1 n H q F2 Pv sBase sLen sMax
        x y z ones rq total tmpX tmpCnt trBuf trCap V X Y Z RQ Slist (L0 ++ Lacc) :=
      { n_pos := h.n_pos
        q_pow := h.q_pow
        P_pos := hPv_pos
        lenS := h.lenS
        segS := by
          intro i hi; simp only [List.length_map] at hi
          rw [hμ1_lo (sBase + i) (by have := h.s_tmp; rw [h.lenS] at hi; omega)
            (by rw [h.lenS] at hi; rcases h.tot_apart_s with h' | h' <;> [exact Or.inl (by omega); exact Or.inr (by omega)])
            (by rw [h.lenS] at hi; rcases h.rq_apart_s with h' | h' <;> [exact Or.inl (by omega); exact Or.inr (by omega)])]
          exact h.segS i (by simp; exact hi)
        S_nodup := h.S_nodup
        S_card := h.S_card
        S_prime := h.S_prime
        mod_le_q := fun s hs => by have := h.mod_le_q c2 hc2 s hs; rw [← hPv_def] at this; linarith
        lenX := h.lenX
        lenY := h.lenY
        lenZ := h.lenZ
        lenRQ := by simp [RQ, nn]
        segX := by
          intro i hi; rw [hμ1_lo (x + i) (by have := h.x_tmp; rw [h.lenX] at hi; omega)
            (by rw [h.lenX] at hi; rcases h.tot_apart_x with h' | h' <;> [exact Or.inl (by omega); exact Or.inr (by omega)])
            (by rw [h.lenX] at hi; rcases h.rq_apart_x with h' | h' <;> [exact Or.inl (by omega); exact Or.inr (by omega)])]
          exact h.segX i hi
        segY := by
          intro i hi; rw [hμ1_lo (y + i) (by have := h.y_tmp; rw [h.lenY] at hi; omega)
            (by rw [h.lenY] at hi; rcases h.tot_apart_y with h' | h' <;> [exact Or.inl (by omega); exact Or.inr (by omega)])
            (by rw [h.lenY] at hi; rcases h.rq_apart_y with h' | h' <;> [exact Or.inl (by omega); exact Or.inr (by omega)])]
          exact h.segY i hi
        segZ := by
          intro i hi; rw [hμ1_lo (z + i) (by have := h.z_tmp; rw [h.lenZ] at hi; omega)
            (by rw [h.lenZ] at hi; rcases h.tot_apart_z with h' | h' <;> [exact Or.inl (by omega); exact Or.inr (by omega)])
            (by rw [h.lenZ] at hi; rcases h.rq_apart_z with h' | h' <;> [exact Or.inl (by omega); exact Or.inr (by omega)])]
          exact h.segZ i hi
        segOnes := by
          intro i hi; simp only [List.length_map, List.length_range] at hi
          rw [hμ1_lo (ones + i) (by have := h.ones_tmp; omega)
            (by rcases h.tot_apart_ones with h' | h' <;> [exact Or.inl (by omega); exact Or.inr (by omega)])
            (by rcases h.rq_apart_ones with h' | h' <;> [exact Or.inl (by omega); exact Or.inr (by omega)])]
          have h1 := h.segOnes i (by simp; exact hi)
          simpa only [List.getElem_replicate, List.getElem_map, List.getElem_range] using h1
        segRQ := hRQ_seg
        bitRQ := by
          intro v hv; simp only [RQ, List.mem_map, List.mem_range] at hv
          rcases hv with ⟨o, _, rfl⟩; split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl]
        inX := h.inX
        inY := h.inY
        inZ := h.inZ
        hV_ge := by
          have h1 : sMax * Pv ≤ sMax * Pmax := Nat.mul_le_mul_left sMax hPv_le
          have h2 := h.hV_ge; have h3 : ((sMax * Pv : ℕ) : ℤ) ≤ ((sMax * Pmax : ℕ) : ℤ) := by exact_mod_cast h1
          omega
        segL0 := by
          intro i hi; rw [hμ1_out (trBuf + i) (Or.inr (by have := h.rq_tmp; have := h.tmp_cnt; have := h.cnt_tr; omega))]
          exact hseg i hi
        x_tmp := h.x_tmp
        y_tmp := h.y_tmp
        z_tmp := h.z_tmp
        s_tmp := h.s_tmp
        ones_tmp := h.ones_tmp
        rq_tmp := h.rq_tmp
        tot_tmp := h.tot_tmp
        tot_apart_x := h.tot_apart_x.symm
        tot_apart_y := h.tot_apart_y.symm
        tot_apart_z := h.tot_apart_z.symm
        tot_apart_s := h.tot_apart_s.symm
        tot_apart_ones := h.tot_apart_ones.symm
        tot_apart_rq := h.tot_apart_rq.symm
        tmp_cnt := h.tmp_cnt
        cnt_tr := h.cnt_tr
        room := by
          rw [List.length_append, ← hnn_def]
          have h1 : (c2 + 1) * (sLen * (2 * sMax * (nn * F2))) ≤ R * (sLen * (2 * sMax * (nn * F2))) :=
            Nat.mul_le_mul_right _ hc2
          rw [Nat.add_mul, Nat.one_mul] at h1
          have h2 := h.room; rw [← hnn_def] at h2; omega
        hcap := by
          intro i hi j hj hrq
          have hij : i * n + j < nn := by
            have : (i + 1) * n ≤ n * n := Nat.mul_le_mul_right n hi
            rw [Nat.add_mul, Nat.one_mul] at this; omega
          simp only [mget, RQ] at hrq
          rw [List.getD_eq_getElem _ _ (by simp [hij])] at hrq
          simp only [List.getElem_map, List.getElem_range] at hrq
          have hcls_eq : cls2Fn (i * n + j) = c2 := by split_ifs at hrq with hc <;> [exact hc; omega]
          have hdiv : (i * n + j) / n = i := by
            rw [Nat.mul_comm, Nat.mul_add_div h.n_pos, Nat.div_eq_of_lt hj, Nat.add_zero]
          have hmod : (i * n + j) % n = j := by rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
          have hc := h.cap_ok c2 hc2 (i * n + j) hij hcls_eq
          rwa [hdiv, hmod] at hc
        hsw := hsw
        hword := by
          have h1 : sMax * Pv ≤ sMax * Pmax := Nat.mul_le_mul_left sMax hPv_le
          have h2 := h.hword; have h3 : ((sMax * Pv : ℕ) : ℤ) ≤ ((sMax * Pmax : ℕ) : ℤ) := by exact_mod_cast h1
          push_cast at h2 h3 ⊢; omega
        hqw := h.hqw
        hsp := h.hsp
        hcntNeed := h.hcntNeed c2 hc2
        hlstNeed := h.hlstNeed
        hdepth := by have := h.hdepth; omega }
    have hCls_call := (srListClass_meets (lim := lim) (Pprog := Pprog) (d := d + 1)
      hCls hMod hEmod hCnt hMerge hOneS hLst hClsPre).mono_time
      (T' := srListClassT nn V sLen sMax tCnt (TL [n, q, F2])) (by
        unfold srListClassT; rw [← hnn_def]; have := h.hcntT c2 hc2; rw [← hPv_def] at this; omega)
    refine Ends.callLast hCls_call ?_ ?_ (by have := h.hdepth; omega) (by simp [Expr.cost]; omega)
    swap
    · refine ⟨?_, by simp [Expr.val, frame, setLocal, hnn_def, List.length_append, Nat.cast_add]⟩
      intro e he; simp at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [Expr.Safe]
    rintro rnew μ2 ⟨Lcls, hrnew, hLcls_len, hLcls_iff, hseg2, htot2, hout2⟩
    refine ⟨by simp [frame, setLocal], Lacc ++ Lcls, (Pv : ℤ), r_act, μ2, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [List.length_append, Nat.add_mul, Nat.one_mul]
      rw [← hnn_def] at hLcls_len; omega
    · intro t; rw [List.mem_append, hiff t, hLcls_iff t]
      constructor
      · rintro (ht | ht)
        · exact ⟨ht.1, ht.2.1, ht.2.2.1, by omega, ht.2.2.2.2⟩
        · have hij : t.1 * n + t.2.1 < nn := by
            have : (t.1 + 1) * n ≤ n * n := Nat.mul_le_mul_right n ht.1
            rw [Nat.add_mul, Nat.one_mul] at this; omega
          have hrq := ht.2.2.2.1
          simp only [mget, RQ] at hrq
          rw [List.getD_eq_getElem _ _ (by simp [hij])] at hrq
          simp only [List.getElem_map, List.getElem_range] at hrq
          have hceq : cls2Fn (t.1 * n + t.2.1) = c2 := by split_ifs at hrq with hc <;> [exact hc; omega]
          exact ⟨ht.1, ht.2.1, ht.2.2.1, by omega, by rw [hceq, ← hPv_def]; exact ht.2.2.2.2⟩
      · rintro ⟨hi, hj, hk, hlt, hf⟩
        by_cases hlt' : cls2Fn (t.1 * n + t.2.1) < c2
        · exact Or.inl ⟨hi, hj, hk, hlt', hf⟩
        · have hceq : cls2Fn (t.1 * n + t.2.1) = c2 := by omega
          have hij : t.1 * n + t.2.1 < nn := by
            have : (t.1 + 1) * n ≤ n * n := Nat.mul_le_mul_right n hi
            rw [Nat.add_mul, Nat.one_mul] at this; omega
          refine Or.inr ⟨hi, hj, hk, ?_, by rw [hPv_def, ← hceq]; exact hf⟩
          simp only [mget, RQ]
          rw [List.getD_eq_getElem _ _ (by simp [hij])]
          simp [hceq]
    · simpa [List.append_assoc] using hseg2
    · intro o ho
      have h1 := htot2 o ho
      have hrq_eq : mget RQ n (o / n) (o % n) = if cls2Fn o = c2 then 1 else 0 := by
        simp only [mget, Nat.div_add_mod', RQ]
        rw [List.getD_eq_getElem _ _ (by simp [ho])]
        simp
      rw [hrq_eq] at h1
      by_cases hceq : cls2Fn o = c2
      · simp only [hceq, ↓reduceIte] at h1
        rw [if_pos (by omega), h1, hceq]
      · simp only [hceq, ↓reduceIte, zero_ne_one] at h1
        rw [h1, hμ1_out (total + o) (by rcases h.tot_apart_rq with h' | h' <;> [exact Or.inr (by omega); exact Or.inl (by omega)]),
          htot o ho]
        by_cases hlt' : cls2Fn o < c2
        · rw [if_pos hlt', if_pos (by omega)]
        · rw [if_neg hlt', if_neg (by omega)]
    · intro a ha h1 h2
      rw [hout2 a ha h1, hμ1_lo a ha h1 h2]
    · simp only [update_frame_setLocal, setLocal, hrnew, List.length_append, Nat.cast_add]
      congr 1; push_cast; ring_nf

/-! ## 3. Outer Pass-2 loop (`for c1 < R`) -/


end Modular
end APSPResearch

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


namespace APSPResearch
namespace Modular

open Finset Light

/-- `srPass2Loop(n, nn, q, R, F2, psBase, psLen, sBase, sLen, X, Y, Z, ones, cls1, mod1, cls2,
mod2, act, rq, total, mn, cntBuf, trBuf, trCap)`:
Locals: 0..23 args, 24 bufLen, 25 c1, 26 M1, 27 dummy. -/
def srPass2LoopBody (pFill pAct pPhA pPhB pInner : ℕ) : Stmt :=
  .set 24 (k 0) ;;
  .for 25 (v 3) (
    .call pFill [v 1, v 15, v 3] 27 ;;
    .call pAct [v 1, v 13, v 25, v 17] 27 ;;
    .set 26 (M (v 14 +' v 25)) ;;
    .call pPhA [v 0, v 1, v 26, v 5, v 6, v 9, v 10, v 11, v 12, v 20, v 21, v 22 +' v 23] 27 ;;
    .call pPhB [v 1, v 26, k 2 *' v 4, v 3, v 5, v 6, v 17, v 21, v 20, v 15, v 16] 27 ;;
    .call pInner [v 0, v 1, v 2, v 3, k 6 *' v 4, v 7, v 8, v 9, v 10, v 11, v 12, v 15, v 16, v 18,
      v 19, v 20 +' v 1, v 21, v 22, v 23, v 24] 24) ;;
  .set 0 (v 24)

def srPass2LoopT (nn R psLen sLen sMax V tCnt tLst : ℕ) : ℕ :=
  R * (srFillT nn + (40 * nn + 20) + srFilterPhaseAT nn psLen V tCnt + srFilterPhaseBT nn psLen R +
    srPass2InnerT nn R V sLen sMax tCnt tLst + 200) + 100

structure SrPass2Pre (lim : Limits) (needC needL : List ℕ → Need) (TC TL : List ℕ → ℕ)
    (d : ℕ) (μ : ℕ → ℤ)
    (n H q g R F1 F2 psBase psLen sBase sLen sMax pMax x y z ones cls1 mod1 cls2 mod2 act rq total
      mn cntBuf trBuf trCap V tCnt : ℕ)
    (X Y Z : List ℤ) (Ps Slist : List ℕ) (cls1Fn mod1Fn : ℕ → ℕ) : Prop where
  n_pos : 1 ≤ n
  q_pow : ∃ e, q = 2 ^ e
  g_pos : 1 ≤ g
  R_eq : R = srR n
  R_pos : 1 ≤ R
  psLen_pos : 1 ≤ psLen
  lenPs : Ps.length = psLen
  Ps_nodup : Ps.Nodup
  Ps_card : 2 * (H + 2) * g ≤ psLen
  Ps_prime : ∀ r ∈ Ps, Nat.Prime r ∧ g < r ∧ r ≤ pMax
  segPs : SegN μ psBase Ps
  lenS : Slist.length = sLen
  S_nodup : Slist.Nodup
  S_card : H + 3 ≤ sLen
  S_prime : ∀ s ∈ Slist, Nat.Prime s ∧ s ≤ sMax
  segS : SegN μ sBase Slist
  lenX : X.length = n * n
  lenY : Y.length = n * n
  lenZ : Z.length = n * n
  segX : Seg μ x X
  segY : Seg μ y Y
  segZ : Seg μ z Z
  inX : ∀ v ∈ X, 0 ≤ v ∧ v < (2 : ℤ) ^ H
  inY : ∀ v ∈ Y, 0 ≤ v ∧ v < (2 : ℤ) ^ H
  inZ : ∀ v ∈ Z, 0 ≤ v ∧ v < (2 : ℤ) ^ H
  segCls1 : ∀ o < n * n, μ (cls1 + o) = (cls1Fn o : ℤ)
  cls1_lt : ∀ o < n * n, cls1Fn o < R
  segMod1 : ∀ c < R, μ (mod1 + c) = (mod1Fn c : ℤ)
  mod1_ok : ∀ c < R, 1 ≤ mod1Fn c ∧ mod1Fn c ≤ pMax
  pass1_cap : ∀ o < n * n,
    ((Finset.range n).filter fun k =>
      srFalse (mod1Fn (cls1Fn o)) (mget X n (o / n) k) (mget Y n k (o % n)) (mget Z n (o / n) (o % n))).card ≤ 2 * F1
  F2_ge : (2 * F1) / g + 1 ≤ 2 * F2
  mod_le_q : ∀ s ∈ Slist, 2 * s * (pMax * pMax) ≤ q
  -- Monotone non-overlapping layout:
  -- psBase, sBase, x, y, z, cls1, mod1, cls2, mod2, act, rq, total < ones < mn < cntBuf < trBuf
  lay_ps_x : psBase + psLen ≤ x
  lay_s_x : sBase + sLen ≤ x
  lay_x_y : x + n * n ≤ y
  lay_y_z : y + n * n ≤ z
  lay_z_c1 : z + n * n ≤ cls1
  lay_c1_m1 : cls1 + n * n ≤ mod1
  lay_m1_c2 : mod1 + R ≤ cls2
  lay_c2_m2 : cls2 + n * n ≤ mod2
  lay_m2_act : mod2 + R ≤ act
  lay_act_rq : act + n * n ≤ rq
  lay_rq_tot : rq + n * n ≤ total
  lay_tot_ones : total + n * n ≤ ones
  lay_ones_mn : ones + n * n ≤ mn
  lay_mn_cnt : mn + 4 * (n * n) ≤ cntBuf
  lay_cnt_tr : cntBuf + psLen * (n * n) ≤ trBuf
  room : 3 * (R * (R * (sLen * (2 * sMax * (n * n * (6 * F2)))))) ≤ trCap
  hV_ge : (2 : ℤ) ^ H + ((sMax * (pMax * pMax) : ℕ) : ℤ) ≤ (V : ℤ)
  hsw : (lim.space : ℤ) ≤ lim.word
  hword : 4 * (V : ℤ) + 4 * ((sMax * (pMax * pMax) : ℕ) : ℤ) + 16 ≤ lim.word
  hqw : (2 * q + 16 : ℤ) ≤ lim.word
  hRw : (R : ℤ) ≤ lim.word
  hF2w : ((n + 6 * F2 + 2 : ℕ) : ℤ) ≤ lim.word
  hsp : trBuf + trCap + (Nat.log 2 (V + 1) + 2) ≤ lim.space
  hcntT : ∀ M, 1 ≤ M → M ≤ pMax * pMax → TC [n, M] ≤ tCnt
  hcntNeed : ∀ M, 1 ≤ M → M ≤ pMax * pMax → (needC [n, M]).Ok lim (trBuf + trCap) (d + 3)
  hlstNeed : (needL [n, q, 6 * F2]).Ok lim (trBuf + trCap) (d + 4)
  hdepth : d + 6 ≤ lim.depth

set_option maxHeartbeats 1400000 in
theorem srPass2Loop_meets {lim : Limits} {Pprog : Program}
    {d p pFill pAct pPhA pPhB pInner pMod pCnt pMin pBest pCov pCovCnt pCls pMerge pOneS pEmod pLst : ℕ}
    {TC TL : List ℕ → ℕ} {needC needL : List ℕ → Need}
    (hp : Pprog[p]? = some (srPass2LoopBody pFill pAct pPhA pPhB pInner))
    (hFill : Pprog[pFill]? = some srFillBody)
    (hAct : Pprog[pAct]? = some FlD.actBody)
    (hPhA : Pprog[pPhA]? = some (srFilterPhaseABody pFill pMod pCnt pMin))
    (hPhB : Pprog[pPhB]? = some (srFilterPhaseBBody pBest pCov))
    (hInner : Pprog[pInner]? = some (srPass2InnerBody pAct pCls))
    (hMod : Pprog[pMod]? = some (srModArrBody pEmod))
    (hEmod : Pprog[pEmod]? = some emodBody)
    (hCnt : SolvesN countTask Pprog pCnt TC needC)
    (hMin : Pprog[pMin]? = some srMinUpdBody)
    (hBest : Pprog[pBest]? = some (srBestIdxBody pCovCnt))
    (hCovCnt : Pprog[pCovCnt]? = some srCountCovBody)
    (hCov : Pprog[pCov]? = some srCoverBody)
    (hCls : Pprog[pCls]? = some (srListClassBody pMod pCnt pMerge pOneS))
    (hMerge : Pprog[pMerge]? = some FlD.mergeBody)
    (hOneS : Pprog[pOneS]? = some (srListOneSBody pMod pLst))
    (hLst : SolvesN listTask Pprog pLst TL needL)
    {μ : ℕ → ℤ}
    {n H q g R F1 F2 psBase psLen sBase sLen sMax pMax x y z ones cls1 mod1 cls2 mod2 act rq total
      mn cntBuf trBuf trCap V tCnt : ℕ}
    {X Y Z : List ℤ} {Ps Slist : List ℕ} {cls1Fn mod1Fn : ℕ → ℕ}
    (h : SrPass2Pre lim needC needL TC TL d μ n H q g R F1 F2 psBase psLen sBase sLen sMax pMax
      x y z ones cls1 mod1 cls2 mod2 act rq total mn cntBuf trBuf trCap V tCnt X Y Z Ps Slist
      cls1Fn mod1Fn) :
    Meets lim Pprog p d
      [(n : ℤ), (n * n : ℕ), q, R, F2, psBase, psLen, sBase, sLen, x, y, z, ones, cls1, mod1,
        cls2, mod2, act, rq, total, mn, cntBuf, trBuf, trCap] μ
      (srPass2LoopT (n * n) R psLen sLen sMax V tCnt (TL [n, q, 6 * F2]))
      fun r μ' =>
        ∃ (Lall : List (ℕ × ℕ × ℕ)) (Pof : ℕ → ℕ),
          r = (Lall.length : ℤ) ∧
          Lall.length ≤ R * (R * (sLen * (2 * sMax * (n * n * (6 * F2))))) ∧
          Seg μ' trBuf (encTriples Lall) ∧
          (∀ t ∈ Lall, t.1 < n ∧ t.2.1 < n ∧ t.2.2 < n) ∧
          (∀ o < n * n,
            μ' (total + o) =
              (((Finset.range n).filter fun k =>
                srPass (Pof o) (mget X n (o / n) k) (mget Y n k (o % n)) (mget Z n (o / n) (o % n))).card : ℤ) ∧
            ∀ k < n, (o / n, o % n, k) ∈ Lall ↔
              srFalse (Pof o) (mget X n (o / n) k) (mget Y n k (o % n)) (mget Z n (o / n) (o % n))) ∧
          Kept μ μ' cls2 := by
  apply Meets.of_body hp
  unfold srPass2LoopBody srPass2LoopT
  set nn := n * n with hnn_def
  set fr := trBuf + trCap with hfr_def
  have hsw := h.hsw
  have hfr_le : fr ≤ lim.space := by have := h.hsp; omega
  have h16w : (16 : ℤ) ≤ lim.word := by
    have := h.hword; have : (0 : ℤ) ≤ V := Nat.cast_nonneg _
    have : (0 : ℤ) ≤ ((sMax * (pMax * pMax) : ℕ) : ℤ) := Nat.cast_nonneg _; omega
  have hw1 : (1 : ℤ) ≤ lim.word := by omega
  have hsMax_pos : 1 ≤ sMax := by
    have h0 : 0 < Slist.length := by rw [h.lenS]; have := h.S_card; omega
    have hsp := h.S_prime _ (List.getElem_mem h0)
    have := hsp.1.two_le; have := hsp.2; omega
  -- set 24 := 0
  refine Ends.setToThen (0 : ℤ) ?_ (by simp [Expr.Gives, Expr.Safe]; omega) (by simp [Expr.cost])
  simp only [setLocal]
  let Inv : ℕ → State → Prop := fun j σ =>
    ∃ (Lacc : List (ℕ × ℕ × ℕ)) (Pof : ℕ → ℕ) (m1v dv : ℤ) (μ' : ℕ → ℤ),
      Lacc.length ≤ j * (R * (sLen * (2 * sMax * (nn * (6 * F2))))) ∧
      Seg μ' trBuf (encTriples Lacc) ∧
      (∀ t ∈ Lacc, t.1 < n ∧ t.2.1 < n ∧ t.2.2 < n ∧ cls1Fn (t.1 * n + t.2.1) < j) ∧
      (∀ o < nn, cls1Fn o < j →
        μ' (total + o) =
          (((Finset.range n).filter fun k =>
            srPass (Pof o) (mget X n (o / n) k) (mget Y n k (o % n)) (mget Z n (o / n) (o % n))).card : ℤ) ∧
        ∀ k < n, (o / n, o % n, k) ∈ Lacc ↔
          srFalse (Pof o) (mget X n (o / n) k) (mget Y n k (o % n)) (mget Z n (o / n) (o % n))) ∧
      Kept μ μ' cls2 ∧
      σ = ⟨frame [(n : ℤ), (nn : ℕ), q, R, F2, psBase, psLen, sBase, sLen, x, y, z, ones, cls1, mod1,
        cls2, mod2, act, rq, total, mn, cntBuf, trBuf, trCap, (Lacc.length : ℤ), (j : ℤ), m1v, dv], μ'⟩
  let Tstep := srFillT nn + (40 * nn + 20) + srFilterPhaseAT (n * n) psLen V tCnt +
    srFilterPhaseBT (n * n) psLen R + srPass2InnerT (n * n) R V sLen sMax tCnt (TL [n, q, 6 * F2]) + 180
  have hT_le : R * (1 + Tstep + 7) + 1 + 5 + 20 ≤
      R * (srFillT nn + (40 * nn + 20) + srFilterPhaseAT nn psLen V tCnt +
        srFilterPhaseBT nn psLen R + srPass2InnerT nn R V sLen sMax tCnt (TL [n, q, 6 * F2]) + 200) + 100 -
      ((k 0).cost + 1) := by
    have h1 : 1 + Tstep + 7 ≤ srFillT nn + (40 * nn + 20) + srFilterPhaseAT nn psLen V tCnt +
        srFilterPhaseBT nn psLen R + srPass2InnerT nn R V sLen sMax tCnt (TL [n, q, 6 * F2]) + 200 := by
      dsimp [Tstep]; rw [← hnn_def]; omega
    have h2 := Nat.mul_le_mul_left R h1
    simp only [Expr.cost]
    generalize R * (1 + Tstep + 7) = A at h2 ⊢
    generalize R * (srFillT nn + (40 * nn + 20) + srFilterPhaseAT nn psLen V tCnt +
        srFilterPhaseBT nn psLen R + srPass2InnerT nn R V sLen sMax tCnt (TL [n, q, 6 * F2]) + 200) = B at h2 ⊢
    omega
  refine Ends.next (R * (1 + Tstep + 7) + 1 + 5)
    (Ends.for Inv R Tstep ?start ?round ?done ?bound h.hRw le_rfl)
    (le_trans (Nat.le_add_right _ 20) hT_le)
  case start =>
    refine ⟨[], fun _ => 1, 0, 0, μ, by simp, by simp [Seg, encTriples],
      fun _ h' => (List.not_mem_nil h').elim, fun _ _ h' => (Nat.not_lt_zero _ h').elim,
      fun _ _ => rfl, ?_⟩
    simp only [update_frame_setLocal, setLocal, List.length_nil, Nat.cast_zero]
    congr 1
    exact (frame_append_zeros [(n : ℤ), (nn : ℕ), q, R, F2, psBase, psLen, sBase, sLen, x, y, z,
      ones, cls1, mod1, cls2, mod2, act, rq, total, mn, cntBuf, trBuf, trCap, 0, 0] 2).symm
  case bound =>
    rintro j σ _ - ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩; simp [Expr.Safe, Expr.val, frame]
  case done =>
    rintro σ - ⟨Lacc, Pof, m1v, dv, μ', hlen, hseg, hlt, hspec, hkept, rfl⟩
    refine Ends.setTo (Lacc.length : ℤ)
      ⟨Lacc, Pof, rfl, hlen, hseg, fun t ht => ⟨(hlt t ht).1, (hlt t ht).2.1, (hlt t ht).2.2.1⟩,
        fun o ho => hspec o ho (h.cls1_lt o ho), hkept⟩
      (by simp [Expr.Gives, Expr.Safe, frame]) (by simp only [Expr.cost]; omega)
  case round =>
    rintro c1 σ hc1 - ⟨Lacc, Pof, m1v, dv, μ', hlen, hseg, hlt, hspec, hkept, rfl⟩
    have hlay : cls2 + nn ≤ mod2 ∧ mod2 + R ≤ act ∧ act + nn ≤ rq ∧ rq + nn ≤ total ∧
        total + nn ≤ ones ∧ ones + nn ≤ mn ∧ mn + 4 * nn ≤ cntBuf ∧ cntBuf + psLen * nn ≤ trBuf := by
      refine ⟨h.lay_c2_m2, h.lay_m2_act, h.lay_act_rq, h.lay_rq_tot, h.lay_tot_ones,
        h.lay_ones_mn, h.lay_mn_cnt, h.lay_cnt_tr⟩
    have hlo : psBase + psLen ≤ cls2 ∧ sBase + sLen ≤ cls2 ∧ x + nn ≤ cls2 ∧ y + nn ≤ cls2 ∧
        z + nn ≤ cls2 ∧ cls1 + nn ≤ cls2 ∧ mod1 + R ≤ cls2 := by
      have := h.lay_ps_x; have := h.lay_s_x; have := h.lay_x_y; have := h.lay_y_z
      have := h.lay_z_c1; have := h.lay_c1_m1; have := h.lay_m1_c2
      omega
    -- 1. srFill(nn, cls2, R)
    have hfill := srFill_meets (lim := lim) (P := Pprog) (d := d + 1) (μ := μ') (N := nn)
      (dst := cls2) (val := (R : ℤ)) hFill hsw (by omega) (by rw [abs_of_nonneg (by positivity)]; exact h.hRw)
    refine Ends.callToThen hfill ?_ ?_ (by have := h.hdepth; omega) (by simp [Expr.cost]; omega)
    swap
    · refine ⟨?_, by simp [Expr.val, frame, setLocal]⟩
      intro e he; simp at he; rcases he with rfl | rfl | rfl <;> simp [Expr.Safe]
    rintro _ μ1 hμ1
    simp only [setLocal]
    -- 2. FlD.actBody(nn, cls1, c1, act)
    have hact := FlD.act_meets (lim := lim) (P := Pprog) (d := d + 1) (μ := μ1) (N := nn)
      (key := cls1) (dst := act) (kk := (c1 : ℤ)) hAct hsw (by omega) (by omega) (Or.inl (by omega))
    refine Ends.callToThen hact ?_ ?_ (by have := h.hdepth; omega) (by simp [Expr.cost]; omega)
    swap
    · refine ⟨?_, by simp [Expr.val, frame, setLocal]⟩
      intro e he; simp at he; rcases he with rfl | rfl | rfl | rfl <;> simp [Expr.Safe]
    rintro _ μ2 hμ2
    simp only [setLocal]
    -- 3. set 26 := M1 = mod1[c1]
    set M1 := mod1Fn c1 with hM1_def
    obtain ⟨hM1_pos, hM1_le⟩ := h.mod1_ok c1 hc1
    have hμ2_kept : Kept μ μ2 cls2 := fun a ha => by
      rw [hμ2, wrote_rest (Or.inl (by omega)), hμ1, wrote_rest (Or.inl ha), hkept a ha]
    have hM1_read : μ2 (mod1 + c1) = (M1 : ℤ) := by
      rw [hμ2_kept (mod1 + c1) (by omega)]; exact h.segMod1 c1 hc1
    refine Ends.setToThen (M1 : ℤ) ?_ ?_ (by simp [Expr.cost]; omega)
    swap
    · refine ⟨?_, ?_⟩
      · simp only [Expr.Safe, Expr.val, Op.eval, frame, setLocal, List.getD_cons_zero,
          List.getD_cons_succ, Limits.Addr, abs_le]
        refine ⟨⟨trivial, trivial, by omega⟩, by omega, by omega⟩
      · simp only [Expr.val, Op.eval, frame, setLocal, List.getD_cons_zero, List.getD_cons_succ]
        have e1 : ((mod1 : ℤ) + (c1 : ℤ)).toNat = mod1 + c1 := by omega
        rw [e1, hM1_read]
    simp only [setLocal]
    -- 4. srFilterPhaseA
    have hV_ge_2H : (2 : ℤ) ^ H ≤ (V : ℤ) := by
      have := h.hV_ge; have : (0 : ℤ) ≤ ((sMax * (pMax * pMax) : ℕ) : ℤ) := Nat.cast_nonneg _; omega
    have hPhAPre : SrPhaseAPre lim needC TC (d + 1) μ2 n M1 psBase psLen x y z ones mn cntBuf fr V
        (pMax * pMax) tCnt X Y Z Ps :=
      { n_pos := h.n_pos
        Mpar_pos := hM1_pos
        psLen_pos := h.psLen_pos
        lenPs := h.lenPs
        segPs := by
          intro i hi; simp only [List.length_map] at hi
          rw [hμ2_kept (psBase + i) (by rw [h.lenPs] at hi; omega)]; exact h.segPs i (by simp; exact hi)
        ps_pos := fun r hr => ⟨(h.Ps_prime r hr).1.pos, Nat.mul_le_mul hM1_le (h.Ps_prime r hr).2.2⟩
        lenX := h.lenX
        lenY := h.lenY
        lenZ := h.lenZ
        segX := fun i hi => by rw [hμ2_kept (x + i) (by rw [h.lenX] at hi; omega)]; exact h.segX i hi
        segY := fun i hi => by rw [hμ2_kept (y + i) (by rw [h.lenY] at hi; omega)]; exact h.segY i hi
        segZ := fun i hi => by rw [hμ2_kept (z + i) (by rw [h.lenZ] at hi; omega)]; exact h.segZ i hi
        inX := fun v hv => ⟨(h.inX v hv).1, by have := (h.inX v hv).2; omega⟩
        inY := fun v hv => ⟨(h.inY v hv).1, by have := (h.inY v hv).2; omega⟩
        inZ := fun v hv => ⟨(h.inZ v hv).1, by have := (h.inZ v hv).2; omega⟩
        belowPs := by omega
        belowX := by omega
        belowY := by omega
        belowZ := by omega
        ones_mn := h.lay_ones_mn
        mn_cnt := h.lay_mn_cnt
        cnt_fr := by rw [← hnn_def]; omega
        hsw := hsw
        hword := by
          have h1 : pMax * pMax ≤ sMax * (pMax * pMax) := Nat.le_mul_of_pos_left _ hsMax_pos
          have h2 := h.hword; have h3 : ((pMax * pMax : ℕ) : ℤ) ≤ ((sMax * (pMax * pMax) : ℕ) : ℤ) := by
            exact_mod_cast h1
          push_cast at h2 h3 ⊢; omega
        hsp := h.hsp
        hcntNeed := fun r hr => (h.hcntNeed (M1 * r) (Nat.mul_pos hM1_pos (h.Ps_prime r hr).1.pos)
          (Nat.mul_le_mul hM1_le (h.Ps_prime r hr).2.2)).mono le_rfl le_rfl (by omega)
        hcntT := fun r hr => h.hcntT (M1 * r) (Nat.mul_pos hM1_pos (h.Ps_prime r hr).1.pos)
          (Nat.mul_le_mul hM1_le (h.Ps_prime r hr).2.2)
        hdepth := by have := h.hdepth; omega }
    have hphA := srFilterPhaseA_meets (lim := lim) (P := Pprog) (d := d + 1) hPhA hFill hMod hEmod
      hMin hCnt hPhAPre
    refine Ends.callToThen hphA ?_ ?_ (by have := h.hdepth; omega) (by simp [Expr.cost]; omega)
    swap
    · refine ⟨?_, by simp [Expr.val, Op.eval, frame, setLocal, hfr_def, hnn_def]⟩
      intro e he; simp at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [Expr.Safe, Expr.val, Op.eval, frame, setLocal, abs_le]
      omega
    rintro _ μ3 ⟨hkept3, hkept3Hi, hones3, hcnt3, hmn3⟩
    simp only [setLocal]
    -- 5. srFilterPhaseB with thr = 2 * F2
    have hμ3_act : ∀ o < nn, μ3 (act + o) = if cls1Fn o = c1 then 1 else 0 := fun o ho => by
      rw [hkept3 (act + o) (by omega), hμ2, wrote_done ho, hμ1, wrote_rest (Or.inl (by omega)),
        hkept (cls1 + o) (by omega), h.segCls1 o ho]
      by_cases heq : cls1Fn o = c1
      · simp [heq]
      · simp [heq, (show (cls1Fn o : ℤ) ≠ (c1 : ℤ) by omega)]
    have hμ3_mn_le : ∀ o < nn, 0 ≤ μ3 (mn + o) ∧ μ3 (mn + o) ≤ (n : ℤ) := fun o ho => by
      obtain ⟨idx0, hidx0, heq0⟩ := (hmn3 o ho).2
      rw [heq0, hcnt3 idx0 hidx0 o ho]
      exact ⟨Nat.cast_nonneg _, by exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)⟩
    -- Helper: srHalfGood_of_primes at any o with cls1Fn o = c1
    have hgood_at : ∀ o < nn, cls1Fn o = c1 →
        (2 * (Ps.toFinset.filter fun r =>
            ((Finset.range n).filter fun k =>
              srPass (M1 * r) (mget X n (o / n) k) (mget Y n k (o % n)) (mget Z n (o / n) (o % n))).card ≤
            (μ3 (mn + o)).toNat + ((2 * F1) / g + 1)).card ≥ Ps.toFinset.card) ∧
        (∀ r ∈ Ps.toFinset,
            ((Finset.range n).filter fun k =>
              srPass (M1 * r) (mget X n (o / n) k) (mget Y n k (o % n)) (mget Z n (o / n) (o % n))).card ≤
            (μ3 (mn + o)).toNat + ((2 * F1) / g + 1) →
            ((Finset.range n).filter fun k =>
              srFalse (M1 * r) (mget X n (o / n) k) (mget Y n k (o % n)) (mget Z n (o / n) (o % n))).card ≤
            2 * ((2 * F1) / g + 1)) := by
      intro o ho hcls1_eq
      have hcap1 := h.pass1_cap o ho; rw [hcls1_eq] at hcap1
      have hPs_fin : 2 * (H + 2) * g ≤ Ps.toFinset.card := by
        rw [List.toFinset_card_of_nodup h.Ps_nodup, h.lenPs]; exact h.Ps_card
      have ho_div : o / n < n := Nat.div_lt_of_lt_mul (by rwa [← hnn_def])
      have ho_mod : o % n < n := Nat.mod_lt o h.n_pos
      have hbnd : ∀ k < n, |mget X n (o / n) k + mget Y n k (o % n) - mget Z n (o / n) (o % n)| < 3 * (2 : ℤ) ^ H := by
        intro k hk
        have h1 : o / n * n + k < X.length := by
          rw [h.lenX]; have : (o / n + 1) * n ≤ n * n := Nat.mul_le_mul_right n ho_div
          rw [Nat.add_mul, Nat.one_mul] at this; omega
        have h2 : k * n + o % n < Y.length := by
          rw [h.lenY]; have : (k + 1) * n ≤ n * n := Nat.mul_le_mul_right n hk
          rw [Nat.add_mul, Nat.one_mul] at this; omega
        have h3 : o / n * n + o % n < Z.length := by rw [h.lenZ, Nat.div_add_mod']; exact ho
        have hx := h.inX (X.getD (o / n * n + k) 0) (by rw [List.getD_eq_getElem _ _ h1]; exact List.getElem_mem h1)
        have hy := h.inY (Y.getD (k * n + o % n) 0) (by rw [List.getD_eq_getElem _ _ h2]; exact List.getElem_mem h2)
        have hz := h.inZ (Z.getD (o / n * n + o % n) 0) (by rw [List.getD_eq_getElem _ _ h3]; exact List.getElem_mem h3)
        simp only [mget]; rw [abs_lt]; constructor <;> omega
      refine srHalfGood_of_primes hM1_pos h.g_pos hbnd hcap1
        (fun r hr => (h.Ps_prime r (List.mem_toFinset.mp hr)).1) hPs_fin ?_ ?_
      · intro r hr
        have hidx_lt : Ps.idxOf r < psLen := by rw [← h.lenPs]; exact List.idxOf_lt_length_of_mem (List.mem_toFinset.mp hr)
        have hle := (hmn3 o ho).1 (Ps.idxOf r) hidx_lt
        rw [hcnt3 (Ps.idxOf r) hidx_lt o ho] at hle
        have hget : Ps[Ps.idxOf r]'(by rw [h.lenPs]; exact hidx_lt) = r := List.getElem_idxOf _
        simp only [hget] at hle
        have hmn0 := (hμ3_mn_le o ho).1
        rw [← hM1_def]; omega
      · obtain ⟨idx0, hidx0, heq0⟩ := (hmn3 o ho).2
        refine ⟨Ps[idx0]'(by rw [h.lenPs]; exact hidx0), List.mem_toFinset.mpr (List.getElem_mem _), ?_⟩
        rw [heq0, hcnt3 idx0 hidx0 o ho, ← hM1_def]; exact (Int.toNat_natCast _).symm
    have hhalf : ∀ o < nn, μ3 (act + o) = 1 →
        psLen ≤ 2 * ((Finset.range psLen).filter fun idx =>
          μ3 (cntBuf + idx * nn + o) ≤ μ3 (mn + o) + ((2 * F2 : ℕ) : ℤ)).card := by
      intro o ho hact1
      rw [hμ3_act o ho] at hact1
      have hcls1_eq : cls1Fn o = c1 := by split_ifs at hact1 with hc <;> [exact hc; omega]
      have hgood := (hgood_at o ho hcls1_eq).1
      have hcard_le : (Ps.toFinset.filter fun r =>
          ((Finset.range n).filter fun k =>
            srPass (M1 * r) (mget X n (o / n) k) (mget Y n k (o % n)) (mget Z n (o / n) (o % n))).card ≤
          (μ3 (mn + o)).toNat + ((2 * F1) / g + 1)).card ≤
          ((Finset.range psLen).filter fun idx =>
            μ3 (cntBuf + idx * nn + o) ≤ μ3 (mn + o) + ((2 * F2 : ℕ) : ℤ)).card := by
        refine Finset.card_le_card_of_injOn (fun r => Ps.idxOf r) (fun r hr => ?_) (fun r1 hr1 r2 hr2 heq => ?_)
        · simp only [Finset.mem_coe, mem_filter, List.mem_toFinset] at hr
          have hidx_lt : Ps.idxOf r < psLen := by rw [← h.lenPs]; exact List.idxOf_lt_length_of_mem hr.1
          simp only [Finset.mem_coe, mem_filter, mem_range]
          refine ⟨hidx_lt, ?_⟩
          rw [hcnt3 (Ps.idxOf r) hidx_lt o ho]
          have hget : Ps[Ps.idxOf r]'(by rw [h.lenPs]; exact hidx_lt) = r := List.getElem_idxOf _
          simp only [hget]
          have hmn0 := (hμ3_mn_le o ho).1
          have hF2 := h.F2_ge; have hr2 := hr.2
          omega
        · simp only [Finset.mem_coe, mem_filter, List.mem_toFinset] at hr1 hr2
          have h1 : Ps[Ps.idxOf r1]'(List.idxOf_lt_length_of_mem hr1.1) = r1 := List.getElem_idxOf _
          have h2 : Ps[Ps.idxOf r2]'(List.idxOf_lt_length_of_mem hr2.1) = r2 := List.getElem_idxOf _
          rw [← h1, ← h2]; congr 1
      rw [List.toFinset_card_of_nodup h.Ps_nodup, h.lenPs] at hgood
      omega
    have hphB := srFilterPhaseB_meets (lim := lim) (P := Pprog) (d := d + 1) hPhB hBest hCovCnt hCov
      (μ := μ3) (n := n) (Mpar := M1) (thr := 2 * F2) (R := R) (psBase := psBase) (psLen := psLen)
      (act := act) (cntBuf := cntBuf) (mn := mn) (clsOut := cls2) (modOut := mod2) (Mmax := pMax * pMax)
      (Ps := Ps) h.n_pos h.R_eq h.psLen_pos h.lenPs
      (fun i hi => by rw [hkept3 (psBase + i) (by simp only [List.length_map] at hi; rw [h.lenPs] at hi; omega),
        hμ2_kept (psBase + i) (by simp only [List.length_map] at hi; rw [h.lenPs] at hi; omega)]; exact h.segPs i hi)
      (fun r hr => Nat.mul_le_mul hM1_le (h.Ps_prime r hr).2.2)
      hsw hw1 (by
        have h1 : pMax * pMax ≤ sMax * (pMax * pMax) := Nat.le_mul_of_pos_left _ hsMax_pos
        have h2 := h.hword; have h3 : ((pMax * pMax : ℕ) : ℤ) ≤ ((sMax * (pMax * pMax) : ℕ) : ℤ) := by exact_mod_cast h1
        omega)
      h.hRw (by omega)
      (by omega) (by rw [← hnn_def]; omega) (by omega) (by omega) (by omega) (by omega)
      (Or.inl (by omega)) (Or.inl (by omega)) (Or.inr (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
      (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inr (by omega)) (Or.inr (by omega))
      (Or.inr (by omega)) (Or.inr (by omega))
      (fun o ho => by have := hμ3_mn_le o ho; have := h.hF2w; rw [abs_of_nonneg (by omega)]; push_cast at *; omega)
      hhalf (by have := h.hdepth; omega)
    refine Ends.callToThen hphB ?_ ?_ (by have := h.hdepth; omega) (by simp [Expr.cost]; omega)
    swap
    · refine ⟨?_, by simp [Expr.val, Op.eval, frame, setLocal, hnn_def]⟩
      intro e he; simp at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [Expr.Safe, Expr.val, Op.eval, frame, setLocal, abs_le]
      have := h.hF2w; push_cast at this; omega
    rintro r_phB μ4 ⟨hcov4, hmods4, hcls_keep4, hout4⟩
    simp only [setLocal]
    -- Extract cls2Fn and mod2Fn from μ4
    let cls2Fn : ℕ → ℕ := fun o => (μ4 (cls2 + o)).toNat
    let mod2Fn : ℕ → ℕ := fun c => (μ4 (mod2 + c)).toNat
    have hcls2_eq : ∀ o < nn, μ4 (cls2 + o) = (cls2Fn o : ℤ) := fun o ho => by
      dsimp [cls2Fn]
      by_cases h1 : cls1Fn o = c1
      · obtain ⟨_, t, _, ht, _⟩ := hcov4 o ho (by rw [hμ3_act o ho, if_pos h1])
        rw [ht]; simp
      · rw [hcls_keep4 o ho (by rw [hμ3_act o ho, if_neg h1]; norm_num),
          hkept3 (cls2 + o) (by omega), hμ2, wrote_rest (Or.inl (by omega)), hμ1, wrote_done ho]
        simp
    have hcls2_iff : ∀ o < nn, cls2Fn o < R ↔ cls1Fn o = c1 := fun o ho => by
      by_cases h1 : cls1Fn o = c1
      · obtain ⟨_, t, htR, ht, _⟩ := hcov4 o ho (by rw [hμ3_act o ho, if_pos h1])
        have : cls2Fn o = t := by dsimp [cls2Fn]; rw [ht]; simp
        simp [h1, this, htR]
      · have : cls2Fn o = R := by
          dsimp [cls2Fn]
          rw [hcls_keep4 o ho (by rw [hμ3_act o ho, if_neg h1]; norm_num),
            hkept3 (cls2 + o) (by omega), hμ2, wrote_rest (Or.inl (by omega)), hμ1, wrote_done ho]
          simp
        simp [h1, this]
    have hmod2_eq : ∀ c < R, μ4 (mod2 + c) = (mod2Fn c : ℤ) ∧
        ∃ idx, ∃ (hi : idx < psLen), mod2Fn c = M1 * Ps[idx]'(by rw [h.lenPs]; exact hi) := fun c hc => by
      obtain ⟨idx, hi, hm⟩ := hmods4 c hc
      have h1 : mod2Fn c = M1 * Ps[idx]'(by rw [h.lenPs]; exact hi) := by
        dsimp [mod2Fn]; rw [hm]; exact Int.toNat_natCast _
      exact ⟨by rw [hm, ← h1], idx, hi, h1⟩
    have hmod2_ok : ∀ c < R, 1 ≤ mod2Fn c ∧ mod2Fn c ≤ pMax * pMax := fun c hc => by
      obtain ⟨_, idx, hi, heq⟩ := hmod2_eq c hc
      have hmem : Ps[idx]'(by rw [h.lenPs]; exact hi) ∈ Ps := List.getElem_mem _
      rw [heq]
      exact ⟨Nat.mul_pos hM1_pos (h.Ps_prime _ hmem).1.pos, Nat.mul_le_mul hM1_le (h.Ps_prime _ hmem).2.2⟩
    have hcap2 : ∀ c < R, ∀ o < nn, cls2Fn o = c →
        ((Finset.range n).filter fun k =>
          srFalse (mod2Fn c) (mget X n (o / n) k) (mget Y n k (o % n)) (mget Z n (o / n) (o % n))).card ≤ 6 * F2 := by
      intro c hc o ho hco
      have h1 : cls1Fn o = c1 := (hcls2_iff o ho).mp (by omega)
      obtain ⟨_, t, _, ht, idx, hidx, hmt, hle⟩ := hcov4 o ho (by rw [hμ3_act o ho, if_pos h1])
      have hteq : t = c := by have := hcls2_eq o ho; rw [ht, hco] at this; exact_mod_cast this
      subst hteq
      have hmod_eq : mod2Fn t = M1 * Ps[idx]'(by rw [h.lenPs]; exact hidx) := by
        dsimp [mod2Fn]; rw [hmt]; exact Int.toNat_natCast _
      rw [hmod_eq]
      obtain ⟨idx0, hidx0, heq0⟩ := (hmn3 o ho).2
      set r0 := Ps[idx0]'(by rw [h.lenPs]; exact hidx0)
      have hfc0 := (hgood_at o ho h1).2 r0 (List.mem_toFinset.mpr (List.getElem_mem _))
        (by rw [heq0, hcnt3 idx0 hidx0 o ho, Int.toNat_natCast]; exact Nat.le_add_right _ _)
      rw [hcnt3 idx hidx o ho, heq0, hcnt3 idx0 hidx0 o ho] at hle
      have hsplit_idx := srPass_card_split n (M1 * Ps[idx]'(by rw [h.lenPs]; exact hidx))
        (fun k => mget X n (o / n) k) (fun k => mget Y n k (o % n)) (mget Z n (o / n) (o % n))
      have hsplit_r0 := srPass_card_split n (M1 * r0)
        (fun k => mget X n (o / n) k) (fun k => mget Y n k (o % n)) (mget Z n (o / n) (o % n))
      have hF2 := h.F2_ge
      have hle' : ((Finset.range n).filter fun k =>
          srPass (M1 * Ps[idx]'(by rw [h.lenPs]; exact hidx))
            (mget X n (o / n) k) (mget Y n k (o % n)) (mget Z n (o / n) (o % n))).card ≤
          ((Finset.range n).filter fun k =>
            srPass (M1 * r0) (mget X n (o / n) k) (mget Y n k (o % n)) (mget Z n (o / n) (o % n))).card + 2 * F2 := by
        exact_mod_cast hle
      omega
    -- 6. Call srPass2InnerBody
    have hμ4_kept : Kept μ μ4 cls2 := fun a ha => by
      rw [hout4 a (Or.inl (by omega)) (Or.inl ha) (Or.inl (by omega)), hkept3 a (by omega), hμ2_kept a ha]
    have hμ4_ones : Seg μ4 ones (List.replicate nn (1 : ℤ)) := by
      intro o ho; rw [List.length_replicate] at ho; rw [List.getElem_replicate]
      rw [hout4 (ones + o) (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega))]
      exact hones3 o ho
    have hμ4_Lacc : Seg μ4 trBuf (encTriples Lacc) := by
      intro i hi; rw [encTriples_length] at hi
      have hlt_fr : trBuf + i < fr := by
        have h1 : c1 * (R * (sLen * (2 * sMax * (nn * (6 * F2))))) ≤
            R * (R * (sLen * (2 * sMax * (nn * (6 * F2))))) := Nat.mul_le_mul_right _ hc1.le
        have h2 := h.room; rw [← hnn_def] at h2; omega
      rw [hout4 (trBuf + i) (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega)),
        hkept3Hi (trBuf + i) (by rw [← hnn_def]; omega) hlt_fr,
        hμ2, wrote_rest (Or.inr (by omega)), hμ1, wrote_rest (Or.inr (by omega))]
      exact hseg i (by rw [encTriples_length]; exact hi)
    have hInnerPre : SrPass2InnerPre lim needC needL TC TL (d + 1) μ4 n H q R (6 * F2) sBase sLen
        sMax x y z ones cls2 mod2 rq total (mn + nn) cntBuf trBuf trCap V (pMax * pMax) tCnt
        X Y Z Slist Lacc cls2Fn mod2Fn := by
      refine ⟨h.n_pos, h.q_pow, h.R_pos, h.lenS, h.S_nodup, h.S_card, h.S_prime, ?_,
        h.lenX, h.lenY, h.lenZ, ?_, ?_, ?_, h.inX, h.inY, h.inZ, hμ4_ones, hcls2_eq,
        fun c hc => (hmod2_eq c hc).1, hmod2_ok,
        fun c hc s hs => (Nat.mul_le_mul_left (2 * s) (hmod2_ok c hc).2).trans (h.mod_le_q s hs),
        hcap2, hμ4_Lacc,
        by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
        Or.inl (by omega), Or.inl (by omega), Or.inl (by omega), Or.inl (by omega), Or.inr (by omega),
        Or.inl (by omega), Or.inl (by omega),
        Or.inl (by omega), Or.inl (by omega), Or.inl (by omega), Or.inl (by omega), Or.inr (by omega),
        Or.inl (by omega), Or.inl (by omega), Or.inl (by omega),
        by omega, by have := h.psLen_pos; have : nn ≤ psLen * nn := Nat.le_mul_of_pos_left nn this; omega,
        ?_, h.hV_ge, hsw, h.hword, h.hqw, h.hRw, by have := h.hF2w; push_cast at this ⊢; omega,
        h.hsp,
        fun c hc => h.hcntT (mod2Fn c) (hmod2_ok c hc).1 (hmod2_ok c hc).2,
        fun c hc => h.hcntNeed (mod2Fn c) (hmod2_ok c hc).1 (hmod2_ok c hc).2,
        h.hlstNeed, by have := h.hdepth; omega⟩
      · intro i hi; simp only [List.length_map] at hi
        rw [hμ4_kept (sBase + i) (by rw [h.lenS] at hi; omega)]; exact h.segS i (by simp; exact hi)
      · intro i hi; rw [hμ4_kept (x + i) (by rw [h.lenX] at hi; omega)]; exact h.segX i hi
      · intro i hi; rw [hμ4_kept (y + i) (by rw [h.lenY] at hi; omega)]; exact h.segY i hi
      · intro i hi; rw [hμ4_kept (z + i) (by rw [h.lenZ] at hi; omega)]; exact h.segZ i hi
      · rw [← hnn_def]
        have h1 : (c1 + 1) * (R * (sLen * (2 * sMax * (nn * (6 * F2))))) ≤
            R * (R * (sLen * (2 * sMax * (nn * (6 * F2))))) := Nat.mul_le_mul_right _ hc1
        rw [Nat.add_mul, Nat.one_mul] at h1
        have h2 := h.room; rw [← hnn_def] at h2; omega
    have hIn_call := srPass2Inner_meets (lim := lim) (Pprog := Pprog) (d := d + 1)
      hInner hAct hCls hMod hEmod hCnt hMerge hOneS hLst hInnerPre
    refine Ends.callLast hIn_call ?_ ?_ (by have := h.hdepth; omega) (by simp [Expr.cost]; omega)
    swap
    · refine ⟨?_, by simp [Expr.val, Op.eval, frame, setLocal, hnn_def]⟩
      intro e he; simp at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [Expr.Safe, Expr.val, Op.eval, frame, setLocal, abs_le]
      all_goals (have := h.hF2w; push_cast at this; omega)
    rintro rnew μ5 ⟨Lnew, hrnew, hLnew_len, hLnew_iff, hseg5, htot5, hout5⟩
    let Pof' : ℕ → ℕ := fun o => if cls1Fn o = c1 then mod2Fn (cls2Fn o) else Pof o
    refine ⟨by simp [frame, setLocal], Lacc ++ Lnew, Pof', (M1 : ℤ), r_phB, μ5, ?_, hseg5, ?_, ?_, ?_, ?_⟩
    · rw [List.length_append, Nat.add_mul, Nat.one_mul]
      rw [← hnn_def] at hLnew_len; omega
    · intro t ht; simp only [List.mem_append] at ht
      rcases ht with ht | ht
      · have := hlt t ht; exact ⟨this.1, this.2.1, this.2.2.1, by omega⟩
      · have := (hLnew_iff t).mp ht
        have hij : t.1 * n + t.2.1 < nn := by
          have : (t.1 + 1) * n ≤ n * n := Nat.mul_le_mul_right n this.1
          rw [Nat.add_mul, Nat.one_mul] at this; omega
        have hc1eq : cls1Fn (t.1 * n + t.2.1) = c1 := (hcls2_iff _ hij).mp this.2.2.2.1
        exact ⟨this.1, this.2.1, this.2.2.1, by omega⟩
    · intro o ho hlt_o
      by_cases hceq : cls1Fn o = c1
      · have hltR : cls2Fn o < R := (hcls2_iff o ho).mpr hceq
        have hPeq : Pof' o = mod2Fn (cls2Fn o) := by simp [Pof', hceq]
        rw [hPeq]
        refine ⟨by rw [htot5 o ho, if_pos hltR], fun k hk => ?_⟩
        rw [List.mem_append, hLnew_iff]
        have hnot_old : (o / n, o % n, k) ∉ Lacc := fun hmem => by
          have := (hlt _ hmem).2.2.2
          rw [Nat.div_add_mod'] at this; omega
        simp only [hnot_old, false_or, Nat.div_add_mod']
        have hdiv : o / n < n := Nat.div_lt_of_lt_mul (by rwa [← hnn_def])
        have hmod : o % n < n := Nat.mod_lt o h.n_pos
        simp [hdiv, hmod, hk, hltR]
      · have hlt_old : cls1Fn o < c1 := by omega
        have hnotR : ¬ cls2Fn o < R := by rw [hcls2_iff o ho]; exact hceq
        have hPeq : Pof' o = Pof o := by simp [Pof', hceq]
        rw [hPeq]
        refine ⟨?_, fun k hk => ?_⟩
        · rw [htot5 o ho, if_neg hnotR,
            hout4 (total + o) (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega)),
            hkept3 (total + o) (by omega), hμ2, wrote_rest (Or.inr (by omega)),
            hμ1, wrote_rest (Or.inr (by omega))]
          exact (hspec o ho hlt_old).1
        · rw [List.mem_append, hLnew_iff]
          have hnot_new : ¬ (o / n < n ∧ o % n < n ∧ k < n ∧ cls2Fn (o / n * n + o % n) < R ∧
              srFalse (mod2Fn (cls2Fn (o / n * n + o % n)))
                (mget X n (o / n) k) (mget Y n k (o % n)) (mget Z n (o / n) (o % n))) := by
            rw [Nat.div_add_mod']; intro h'; exact hnotR h'.2.2.2.1
          simp only [hnot_new, or_false]
          exact (hspec o ho hlt_old).2 k hk
    · intro a ha
      rw [hout5 a (by omega) (Or.inl (by omega)) (Or.inl (by omega)), hμ4_kept a ha]
    · simp only [update_frame_setLocal, setLocal, hrnew, List.length_append, Nat.cast_add]
      congr 1

end Modular
end APSPResearch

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
# Outer reduction for `2.8536759`: fast-path pipeline

`srFastPathBody` / `srFastPath_meets`: given shifted arrays `X, Y, Z` and sieved prime arrays
`Ps, Slist` satisfying the parameter validity bounds, runs:
1. Pass 1 of the prime filter (`srFill` + `srFilterPhaseA` + `srFilterPhaseB` with `Mpar = 1`,
   threshold `F1`), reducing false passes per output to `≤ 2 * F1`.
2. Pass 2 + quotient listing (`srPass2LoopBody`), producing `total[o]` and all false-pass triples
   `Lall` at `trBuf`.
3. Deduplicating tally (`tallyTask`) of `Lall` into `falseCnt`.
4. Flag output (`srSubFlagBody`): `out[o] := [falseCnt[o] < total[o]]`, matching the exact
   triangle flags `∃ k < n, X[i, k] + Y[k, j] = Z[i, j]`.
-/

namespace APSPResearch
namespace Modular

open Finset Light

/-! ## Tally-to-false-pass cardinality lemma -/

theorem srTallyAt_eq {n i j : ℕ} {L : List (ℕ × ℕ × ℕ)} {P : ℕ → Prop} [DecidablePred P]
    (hL : ∀ t ∈ L, t.1 < n ∧ t.2.1 < n ∧ t.2.2 < n)
    (hiff : ∀ k < n, (i, j, k) ∈ L ↔ P k) :
    ((L.toFinset).filter fun t => t.1 = i ∧ t.2.1 = j).card = ((Finset.range n).filter P).card := by
  refine Finset.card_bij (fun t _ => t.2.2) ?_ ?_ ?_
  · intro t ht
    simp only [mem_filter, List.mem_toFinset] at ht
    have hlt := hL t ht.1
    have hteq : t = (i, j, t.2.2) := by rcases t with ⟨a, b, c⟩; dsimp at ht; rw [ht.2.1, ht.2.2]
    rw [hteq] at ht
    exact mem_filter.mpr ⟨mem_range.mpr hlt.2.2, (hiff t.2.2 hlt.2.2).mp ht.1⟩
  · intro t1 ht1 t2 ht2 heq
    simp only [mem_filter] at ht1 ht2
    rcases t1 with ⟨a1, b1, c1⟩; rcases t2 with ⟨a2, b2, c2⟩
    dsimp at ht1 ht2 heq
    rw [ht1.2.1, ht1.2.2, ht2.2.1, ht2.2.2, heq]
  · intro k hk
    simp only [mem_filter, mem_range] at hk
    refine ⟨(i, j, k), ?_, rfl⟩
    simp only [mem_filter, List.mem_toFinset, true_and, and_true]
    exact (hiff k hk.1).mpr hk.2

/-! ## Fast-path procedure -/

/-- `srFastPath(n, nn, q, R, F1, F2, psBase, psLen, sBase, sLen, x, out, trCap)`:
Locals:
  0 n, 1 nn, 2 q, 3 R, 4 F1, 5 F2, 6 psBase, 7 psLen, 8 sBase, 9 sLen, 10 x, 11 out, 12 trCap,
  13 y, 14 z, 15 cls1, 16 mod1, 17 cls2, 18 mod2, 19 act, 20 rq, 21 total,
  22 ones, 23 mn, 24 cntBuf, 25 trBuf, 26 falseCnt, 27 bufLen, 28 dummy. -/
def srFastPathBody (pFill pPhA pPhB pP2 pTal pSub : ℕ) : Stmt :=
  .set 13 (v 10 +' v 1) ;;
  .set 14 (v 13 +' v 1) ;;
  .set 15 (v 14 +' v 1) ;;
  .set 16 (v 15 +' v 1) ;;
  .set 17 (v 16 +' v 3) ;;
  .set 18 (v 17 +' v 1) ;;
  .set 19 (v 18 +' v 3) ;;
  .set 20 (v 19 +' v 1) ;;
  .set 21 (v 20 +' v 1) ;;
  .set 22 (v 21 +' v 1) ;;
  .set 23 (v 22 +' v 1) ;;
  .set 24 (v 23 +' k 4 *' v 1) ;;
  .set 25 (v 24 +' v 7 *' v 1) ;;
  .set 26 (v 25 +' v 12) ;;
  .call pFill [v 1, v 19, k 1] 28 ;;
  .call pPhA [v 0, v 1, k 1, v 6, v 7, v 10, v 13, v 14, v 22, v 23, v 24, v 26] 28 ;;
  .call pPhB [v 1, k 1, v 4, v 3, v 6, v 7, v 19, v 24, v 23, v 15, v 16] 28 ;;
  .call pP2 [v 0, v 1, v 2, v 3, v 5, v 6, v 7, v 8, v 9, v 10, v 13, v 14, v 22, v 15, v 16,
    v 17, v 18, v 19, v 20, v 21, v 23, v 24, v 25, v 12] 27 ;;
  .call pTal [v 0, v 27, v 25, v 26, v 26 +' v 1] 28 ;;
  .call pSub [v 1, v 21, v 26, v 11] 28 ;;
  .set 0 (k 0)

def srFastPathT (nn R psLen sLen sMax V tCnt tLst tTal : ℕ) : ℕ :=
  srFillT nn + srFilterPhaseAT nn psLen V tCnt + srFilterPhaseBT nn psLen R +
  srPass2LoopT nn R psLen sLen sMax V tCnt tLst + tTal + srSubFlagT nn + 400

structure SrFastPre (lim : Limits) (needC needL needT : List ℕ → Need)
    (TC TL TT : List ℕ → ℕ) (d : ℕ) (μ : ℕ → ℤ)
    (n H q g R F1 F2 psBase psLen sBase sLen sMax pMax x out trCap V tCnt tTal : ℕ)
    (X Y Z : List ℤ) (Ps Slist : List ℕ) : Prop where
  n_pos : 1 ≤ n
  q_pow : ∃ e, q = 2 ^ e
  g_pos : 1 ≤ g
  R_eq : R = srR n
  R_pos : 1 ≤ R
  F1_eq : F1 = n / g + 1
  F2_ge : (2 * F1) / g + 1 ≤ 2 * F2
  psLen_pos : 1 ≤ psLen
  lenPs : Ps.length = psLen
  Ps_nodup : Ps.Nodup
  Ps_card : 2 * (H + 2) * g ≤ psLen
  Ps_prime : ∀ r ∈ Ps, Nat.Prime r ∧ g < r ∧ r ≤ pMax
  segPs : SegN μ psBase Ps
  lenS : Slist.length = sLen
  S_nodup : Slist.Nodup
  S_card : H + 3 ≤ sLen
  S_prime : ∀ s ∈ Slist, Nat.Prime s ∧ s ≤ sMax
  segS : SegN μ sBase Slist
  lenX : X.length = n * n
  lenY : Y.length = n * n
  lenZ : Z.length = n * n
  segX : Seg μ x X
  segY : Seg μ (x + n * n) Y
  segZ : Seg μ (x + 2 * (n * n)) Z
  inX : ∀ v ∈ X, 0 ≤ v ∧ v < (2 : ℤ) ^ H
  inY : ∀ v ∈ Y, 0 ≤ v ∧ v < (2 : ℤ) ^ H
  inZ : ∀ v ∈ Z, 0 ≤ v ∧ v < (2 : ℤ) ^ H
  mod_le_q : ∀ s ∈ Slist, 2 * s * (pMax * pMax) ≤ q
  out_x : out + n * n ≤ x
  ps_x : psBase + psLen ≤ x
  s_x : sBase + sLen ≤ x
  room : 3 * (R * (R * (sLen * (2 * sMax * (n * n * (6 * F2)))))) ≤ trCap
  hV_ge : (2 : ℤ) ^ H + ((sMax * (pMax * pMax) : ℕ) : ℤ) ≤ (V : ℤ)
  hsw : (lim.space : ℤ) ≤ lim.word
  hword : 4 * (V : ℤ) + 4 * ((sMax * (pMax * pMax) : ℕ) : ℤ) + 16 ≤ lim.word
  hqw : (2 * q + 16 : ℤ) ≤ lim.word
  hRw : (R : ℤ) ≤ lim.word
  hF1w : ((n + F1 + 2 : ℕ) : ℤ) ≤ lim.word
  hF2w : ((n + 6 * F2 + 2 : ℕ) : ℤ) ≤ lim.word
  hsp : x + 14 * (n * n) + 2 * R + psLen * (n * n) + trCap + (Nat.log 2 (V + 1) + 2) ≤ lim.space
  hcntT : ∀ M, 1 ≤ M → M ≤ pMax * pMax → TC [n, M] ≤ tCnt
  hcntNeed : ∀ M, 1 ≤ M → M ≤ pMax * pMax →
    (needC [n, M]).Ok lim (x + 13 * (n * n) + 2 * R + psLen * (n * n) + trCap) (d + 4)
  hlstNeed : (needL [n, q, 6 * F2]).Ok lim (x + 13 * (n * n) + 2 * R + psLen * (n * n) + trCap) (d + 5)
  htalT : ∀ N ≤ R * (R * (sLen * (2 * sMax * (n * n * (6 * F2))))), TT [n, N] ≤ tTal
  htalNeed : ∀ N ≤ R * (R * (sLen * (2 * sMax * (n * n * (6 * F2))))),
    (needT [n, N]).Ok lim (x + 14 * (n * n) + 2 * R + psLen * (n * n) + trCap) (d + 1)
  hdepth : d + 7 ≤ lim.depth

set_option maxHeartbeats 1600000 in
theorem srFastPath_meets {lim : Limits} {Pprog : Program}
    {d p pFill pPhA pPhB pP2 pTal pSub pAct pInner pMod pCnt pMin pBest pCov pCovCnt pCls pMerge pOneS pEmod pLst : ℕ}
    {TC TL TT : List ℕ → ℕ} {needC needL needT : List ℕ → Need}
    (hp : Pprog[p]? = some (srFastPathBody pFill pPhA pPhB pP2 pTal pSub))
    (hFill : Pprog[pFill]? = some srFillBody)
    (hPhA : Pprog[pPhA]? = some (srFilterPhaseABody pFill pMod pCnt pMin))
    (hPhB : Pprog[pPhB]? = some (srFilterPhaseBBody pBest pCov))
    (hP2 : Pprog[pP2]? = some (srPass2LoopBody pFill pAct pPhA pPhB pInner))
    (hTal : SolvesN tallyTask Pprog pTal TT needT)
    (hSub : Pprog[pSub]? = some srSubFlagBody)
    (hAct : Pprog[pAct]? = some FlD.actBody)
    (hInner : Pprog[pInner]? = some (srPass2InnerBody pAct pCls))
    (hMod : Pprog[pMod]? = some (srModArrBody pEmod))
    (hEmod : Pprog[pEmod]? = some emodBody)
    (hCnt : SolvesN countTask Pprog pCnt TC needC)
    (hMin : Pprog[pMin]? = some srMinUpdBody)
    (hBest : Pprog[pBest]? = some (srBestIdxBody pCovCnt))
    (hCovCnt : Pprog[pCovCnt]? = some srCountCovBody)
    (hCov : Pprog[pCov]? = some srCoverBody)
    (hCls : Pprog[pCls]? = some (srListClassBody pMod pCnt pMerge pOneS))
    (hMerge : Pprog[pMerge]? = some FlD.mergeBody)
    (hOneS : Pprog[pOneS]? = some (srListOneSBody pMod pLst))
    (hLst : SolvesN listTask Pprog pLst TL needL)
    {μ : ℕ → ℤ}
    {n H q g R F1 F2 psBase psLen sBase sLen sMax pMax x out trCap V tCnt tTal : ℕ}
    {X Y Z : List ℤ} {Ps Slist : List ℕ}
    (h : SrFastPre lim needC needL needT TC TL TT d μ n H q g R F1 F2 psBase psLen sBase sLen
      sMax pMax x out trCap V tCnt tTal X Y Z Ps Slist) :
    Meets lim Pprog p d
      [(n : ℤ), (n * n : ℕ), q, R, F1, F2, psBase, psLen, sBase, sLen, x, out, trCap] μ
      (srFastPathT (n * n) R psLen sLen sMax V tCnt (TL [n, q, 6 * F2]) tTal)
      fun r μ' =>
        r = 0 ∧
        Seg μ' out ((List.range (n * n)).map fun o =>
          ThreeSumApsp.flag (∃ k < n,
            mget X n (o / n) k + mget Y n k (o % n) = mget Z n (o / n) (o % n))) ∧
        (∀ a < x, Outside out (n * n) a → μ' a = μ a) := by
  apply Meets.of_body hp
  unfold srFastPathBody srFastPathT
  set nn := n * n with hnn_def
  set y := x + nn
  set z := y + nn
  set cls1 := z + nn
  set mod1 := cls1 + nn
  set cls2 := mod1 + R
  set mod2 := cls2 + nn
  set act := mod2 + R
  set rq := act + nn
  set total := rq + nn
  set ones := total + nn
  set mn := ones + nn
  set cntBuf := mn + 4 * nn
  set trBuf := cntBuf + psLen * nn
  set falseCnt := trBuf + trCap
  have hfc_eq : falseCnt = x + 13 * nn + 2 * R + psLen * nn + trCap := by omega
  have hsw := h.hsw
  have hsp : falseCnt + nn + (Nat.log 2 (V + 1) + 2) ≤ lim.space := by
    have := h.hsp; rw [← hnn_def] at this; omega
  have h16w : (16 : ℤ) ≤ lim.word := by
    have := h.hword; have : (0 : ℤ) ≤ V := Nat.cast_nonneg _
    have : (0 : ℤ) ≤ ((sMax * (pMax * pMax) : ℕ) : ℤ) := Nat.cast_nonneg _; omega
  have hw1 : (1 : ℤ) ≤ lim.word := by omega
  have hsMax_pos : 1 ≤ sMax := by
    have h0 : 0 < Slist.length := by rw [h.lenS]; have := h.S_card; omega
    have hsp' := h.S_prime _ (List.getElem_mem h0); have := hsp'.1.two_le; have := hsp'.2; omega
  have hpMax_pos : 1 ≤ pMax := by
    have h0 : 0 < Ps.length := by rw [h.lenPs]; exact h.psLen_pos
    have hpp := h.Ps_prime _ (List.getElem_mem h0); have := hpp.1.pos; have := hpp.2.2; omega
  have hV_ge_2H : (2 : ℤ) ^ H ≤ (V : ℤ) := by
    have := h.hV_ge; have : (0 : ℤ) ≤ ((sMax * (pMax * pMax) : ℕ) : ℤ) := Nat.cast_nonneg _; omega
  -- 14 pointer sets
  have hptr_w : ∀ a : ℕ, a ≤ falseCnt + nn → (a : ℤ) ≤ lim.word := fun a ha => by omega
  refine Ends.setToThen (y : ℤ) ?_ (by simp [Expr.Gives, Expr.Safe, Expr.val, Op.eval, frame, abs_le]; omega) (by simp [Expr.cost])
  simp only [setLocal]
  refine Ends.setToThen (z : ℤ) ?_ (by simp [Expr.Gives, Expr.Safe, Expr.val, Op.eval, frame, abs_le]; omega) (by simp [Expr.cost])
  simp only [setLocal]
  refine Ends.setToThen (cls1 : ℤ) ?_ (by simp [Expr.Gives, Expr.Safe, Expr.val, Op.eval, frame, abs_le]; omega) (by simp [Expr.cost])
  simp only [setLocal]
  refine Ends.setToThen (mod1 : ℤ) ?_ (by simp [Expr.Gives, Expr.Safe, Expr.val, Op.eval, frame, abs_le]; omega) (by simp [Expr.cost])
  simp only [setLocal]
  refine Ends.setToThen (cls2 : ℤ) ?_ (by simp [Expr.Gives, Expr.Safe, Expr.val, Op.eval, frame, abs_le]; omega) (by simp [Expr.cost])
  simp only [setLocal]
  refine Ends.setToThen (mod2 : ℤ) ?_ (by simp [Expr.Gives, Expr.Safe, Expr.val, Op.eval, frame, abs_le]; omega) (by simp [Expr.cost])
  simp only [setLocal]
  refine Ends.setToThen (act : ℤ) ?_ (by simp [Expr.Gives, Expr.Safe, Expr.val, Op.eval, frame, abs_le]; omega) (by simp [Expr.cost])
  simp only [setLocal]
  refine Ends.setToThen (rq : ℤ) ?_ (by simp [Expr.Gives, Expr.Safe, Expr.val, Op.eval, frame, abs_le]; omega) (by simp [Expr.cost])
  simp only [setLocal]
  refine Ends.setToThen (total : ℤ) ?_ (by simp [Expr.Gives, Expr.Safe, Expr.val, Op.eval, frame, abs_le]; omega) (by simp [Expr.cost])
  simp only [setLocal]
  refine Ends.setToThen (ones : ℤ) ?_ (by simp [Expr.Gives, Expr.Safe, Expr.val, Op.eval, frame, abs_le]; omega) (by simp [Expr.cost])
  simp only [setLocal]
  refine Ends.setToThen (mn : ℤ) ?_ (by simp [Expr.Gives, Expr.Safe, Expr.val, Op.eval, frame, abs_le]; omega) (by simp [Expr.cost])
  simp only [setLocal]
  refine Ends.setToThen (cntBuf : ℤ) ?_ (by simp [Expr.Gives, Expr.Safe, Expr.val, Op.eval, frame, abs_le]; omega) (by simp [Expr.cost])
  simp only [setLocal]
  refine Ends.setToThen (trBuf : ℤ) ?_ (by simp [Expr.Gives, Expr.Safe, Expr.val, Op.eval, frame, abs_le]; omega) (by simp [Expr.cost])
  simp only [setLocal]
  refine Ends.setToThen (falseCnt : ℤ) ?_ (by simp [Expr.Gives, Expr.Safe, Expr.val, Op.eval, frame, abs_le]; omega) (by simp [Expr.cost])
  simp only [setLocal]
  -- 1. srFill(nn, act, 1)
  have hfill := srFill_meets (lim := lim) (P := Pprog) (d := d + 1) (μ := μ) (N := nn) (dst := act)
    (val := 1) hFill hsw (by omega) (by rw [abs_of_nonneg (by norm_num)]; exact hw1)
  refine Ends.callToThen hfill ?_ ?_ (by have := h.hdepth; omega) (by simp [Expr.cost]; omega)
  swap
  · refine ⟨?_, by simp [Expr.val, frame]⟩
    intro e he; simp at he; rcases he with rfl | rfl | rfl <;> simp [Expr.Safe]; exact hw1
  rintro _ μ1 hμ1
  simp only [setLocal]
  -- 2. Pass-1 srFilterPhaseA(n, nn, 1, psBase, psLen, x, y, z, ones, mn, cntBuf, falseCnt)
  have hμ1_lo : ∀ a < act, μ1 a = μ a := fun a ha => by rw [hμ1, wrote_rest (Or.inl ha)]
  have hPhAPre1 : SrPhaseAPre lim needC TC (d + 1) μ1 n 1 psBase psLen x y z ones mn cntBuf falseCnt
      V pMax tCnt X Y Z Ps :=
    { n_pos := h.n_pos
      Mpar_pos := le_rfl
      psLen_pos := h.psLen_pos
      lenPs := h.lenPs
      segPs := fun i hi => by
        rw [hμ1_lo (psBase + i) (by simp only [List.length_map] at hi; rw [h.lenPs] at hi; have := h.ps_x; omega)]
        exact h.segPs i hi
      ps_pos := fun r hr => ⟨(h.Ps_prime r hr).1.pos, by simpa using (h.Ps_prime r hr).2.2⟩
      lenX := h.lenX
      lenY := h.lenY
      lenZ := h.lenZ
      segX := fun i hi => by rw [hμ1_lo (x + i) (by rw [h.lenX] at hi; omega)]; exact h.segX i hi
      segY := fun i hi => by
        rw [hμ1_lo (y + i) (by rw [h.lenY] at hi; omega)]
        exact h.segY i hi
      segZ := fun i hi => by
        rw [hμ1_lo (z + i) (by rw [h.lenZ] at hi; omega)]
        have hz_eq : z = x + 2 * (n * n) := by omega
        rw [hz_eq]; exact h.segZ i hi
      inX := fun v hv => ⟨(h.inX v hv).1, by have := (h.inX v hv).2; omega⟩
      inY := fun v hv => ⟨(h.inY v hv).1, by have := (h.inY v hv).2; omega⟩
      inZ := fun v hv => ⟨(h.inZ v hv).1, by have := (h.inZ v hv).2; omega⟩
      belowPs := by have := h.ps_x; omega
      belowX := by omega
      belowY := by omega
      belowZ := by omega
      ones_mn := by omega
      mn_cnt := by omega
      cnt_fr := by rw [← hnn_def]; omega
      hsw := hsw
      hword := by
        have h1 : pMax ≤ sMax * (pMax * pMax) :=
          le_trans (Nat.le_mul_of_pos_right pMax hpMax_pos) (Nat.le_mul_of_pos_left _ hsMax_pos)
        have h2 := h.hword; have h3 : (pMax : ℤ) ≤ ((sMax * (pMax * pMax) : ℕ) : ℤ) := by exact_mod_cast h1
        push_cast at h2 h3 ⊢; omega
      hsp := by omega
      hcntNeed := fun r hr => by
        have hr1 := (h.Ps_prime r hr).1.pos
        have hrle : 1 * r ≤ pMax * pMax := by
          rw [one_mul]; exact le_trans (h.Ps_prime r hr).2.2 (Nat.le_mul_of_pos_right pMax hpMax_pos)
        have hok := h.hcntNeed (1 * r) (by omega) hrle
        rw [← hnn_def, ← hfc_eq] at hok
        exact hok.mono le_rfl le_rfl (by omega)
      hcntT := fun r hr => h.hcntT (1 * r) (by have := (h.Ps_prime r hr).1.pos; omega)
        (by rw [one_mul]; exact le_trans (h.Ps_prime r hr).2.2 (Nat.le_mul_of_pos_right pMax hpMax_pos))
      hdepth := by have := h.hdepth; omega }
  have hphA1 := srFilterPhaseA_meets (lim := lim) (P := Pprog) (d := d + 1) hPhA hFill hMod hEmod
    hMin hCnt hPhAPre1
  rw [← hnn_def] at hphA1
  refine Ends.callToThen hphA1 ?_ ?_ (by have := h.hdepth; omega) (by simp [Expr.cost]; omega)
  swap
  · refine ⟨?_, by simp [Expr.val, frame]⟩
    intro e he; simp at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [Expr.Safe]
    exact hw1
  rintro _ μ2 ⟨hkept2, _, _, hcnt2, hmn2⟩
  simp only [setLocal]
  -- 3. Pass-1 srFilterPhaseB(nn, 1, F1, R, psBase, psLen, act, cntBuf, mn, cls1, mod1)
  have hμ2_act : ∀ o < nn, μ2 (act + o) = 1 := fun o ho => by
    rw [hkept2 (act + o) (by omega), hμ1, wrote_done ho]
  have hμ2_mn_le : ∀ o < nn, 0 ≤ μ2 (mn + o) ∧ μ2 (mn + o) ≤ (n : ℤ) := fun o ho => by
    obtain ⟨idx0, hidx0, heq0⟩ := (hmn2 o ho).2
    rw [heq0, hcnt2 idx0 hidx0 o ho]
    exact ⟨Nat.cast_nonneg _, by exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)⟩
  have hgood1_at : ∀ o < nn,
      (2 * (Ps.toFinset.filter fun r =>
          ((Finset.range n).filter fun k =>
            srPass (1 * r) (mget X n (o / n) k) (mget Y n k (o % n)) (mget Z n (o / n) (o % n))).card ≤
          (μ2 (mn + o)).toNat + (n / g + 1)).card ≥ Ps.toFinset.card) ∧
      (∀ r ∈ Ps.toFinset,
          ((Finset.range n).filter fun k =>
            srPass (1 * r) (mget X n (o / n) k) (mget Y n k (o % n)) (mget Z n (o / n) (o % n))).card ≤
          (μ2 (mn + o)).toNat + (n / g + 1) →
          ((Finset.range n).filter fun k =>
            srFalse (1 * r) (mget X n (o / n) k) (mget Y n k (o % n)) (mget Z n (o / n) (o % n))).card ≤
          2 * (n / g + 1)) := by
    intro o ho
    have hPs_fin : 2 * (H + 2) * g ≤ Ps.toFinset.card := by
      rw [List.toFinset_card_of_nodup h.Ps_nodup, h.lenPs]; exact h.Ps_card
    have ho_div : o / n < n := Nat.div_lt_of_lt_mul (by rwa [← hnn_def])
    have ho_mod : o % n < n := Nat.mod_lt o h.n_pos
    have hbnd : ∀ k < n, |mget X n (o / n) k + mget Y n k (o % n) - mget Z n (o / n) (o % n)| < 3 * (2 : ℤ) ^ H := by
      intro k hk
      have h1 : o / n * n + k < X.length := by
        rw [h.lenX]; have : (o / n + 1) * n ≤ n * n := Nat.mul_le_mul_right n ho_div
        rw [Nat.add_mul, Nat.one_mul] at this; omega
      have h2 : k * n + o % n < Y.length := by
        rw [h.lenY]; have : (k + 1) * n ≤ n * n := Nat.mul_le_mul_right n hk
        rw [Nat.add_mul, Nat.one_mul] at this; omega
      have h3 : o / n * n + o % n < Z.length := by rw [h.lenZ, Nat.div_add_mod']; exact ho
      have hx := h.inX (X.getD (o / n * n + k) 0) (by rw [List.getD_eq_getElem _ _ h1]; exact List.getElem_mem h1)
      have hy := h.inY (Y.getD (k * n + o % n) 0) (by rw [List.getD_eq_getElem _ _ h2]; exact List.getElem_mem h2)
      have hz := h.inZ (Z.getD (o / n * n + o % n) 0) (by rw [List.getD_eq_getElem _ _ h3]; exact List.getElem_mem h3)
      simp only [mget]; rw [abs_lt]; constructor <;> omega
    refine srHalfGood_of_primes (le_refl 1) h.g_pos hbnd ((Finset.card_filter_le _ _).trans (by simp))
      (fun r hr => (h.Ps_prime r (List.mem_toFinset.mp hr)).1) hPs_fin ?_ ?_
    · intro r hr
      have hidx_lt : Ps.idxOf r < psLen := by rw [← h.lenPs]; exact List.idxOf_lt_length_of_mem (List.mem_toFinset.mp hr)
      have hle := (hmn2 o ho).1 (Ps.idxOf r) hidx_lt
      rw [hcnt2 (Ps.idxOf r) hidx_lt o ho] at hle
      have hget : Ps[Ps.idxOf r]'(by rw [h.lenPs]; exact hidx_lt) = r := List.getElem_idxOf _
      simp only [hget] at hle
      have hmn0 := (hμ2_mn_le o ho).1
      omega
    · obtain ⟨idx0, hidx0, heq0⟩ := (hmn2 o ho).2
      refine ⟨Ps[idx0]'(by rw [h.lenPs]; exact hidx0), List.mem_toFinset.mpr (List.getElem_mem _), ?_⟩
      rw [heq0, hcnt2 idx0 hidx0 o ho]; exact (Int.toNat_natCast _).symm
  have hhalf1 : ∀ o < nn, μ2 (act + o) = 1 →
      psLen ≤ 2 * ((Finset.range psLen).filter fun idx =>
        μ2 (cntBuf + idx * nn + o) ≤ μ2 (mn + o) + (F1 : ℤ)).card := by
    intro o ho _
    have hgood := (hgood1_at o ho).1
    have hcard_le : (Ps.toFinset.filter fun r =>
        ((Finset.range n).filter fun k =>
          srPass (1 * r) (mget X n (o / n) k) (mget Y n k (o % n)) (mget Z n (o / n) (o % n))).card ≤
        (μ2 (mn + o)).toNat + (n / g + 1)).card ≤
        ((Finset.range psLen).filter fun idx =>
          μ2 (cntBuf + idx * nn + o) ≤ μ2 (mn + o) + (F1 : ℤ)).card := by
      refine Finset.card_le_card_of_injOn (fun r => Ps.idxOf r) (fun r hr => ?_) (fun r1 hr1 r2 hr2 heq => ?_)
      · simp only [Finset.mem_coe, mem_filter, List.mem_toFinset] at hr
        have hidx_lt : Ps.idxOf r < psLen := by rw [← h.lenPs]; exact List.idxOf_lt_length_of_mem hr.1
        simp only [Finset.mem_coe, mem_filter, mem_range]
        refine ⟨hidx_lt, ?_⟩
        rw [hcnt2 (Ps.idxOf r) hidx_lt o ho]
        have hget : Ps[Ps.idxOf r]'(by rw [h.lenPs]; exact hidx_lt) = r := List.getElem_idxOf _
        simp only [hget]
        have hmn0 := (hμ2_mn_le o ho).1
        have hF1 := h.F1_eq; have hr2 := hr.2
        omega
      · simp only [Finset.mem_coe, mem_filter, List.mem_toFinset] at hr1 hr2
        have h1 : Ps[Ps.idxOf r1]'(List.idxOf_lt_length_of_mem hr1.1) = r1 := List.getElem_idxOf _
        have h2 : Ps[Ps.idxOf r2]'(List.idxOf_lt_length_of_mem hr2.1) = r2 := List.getElem_idxOf _
        rw [← h1, ← h2]; congr 1
    rw [List.toFinset_card_of_nodup h.Ps_nodup, h.lenPs] at hgood
    omega
  have hphB1 := srFilterPhaseB_meets (lim := lim) (P := Pprog) (d := d + 1) hPhB hBest hCovCnt hCov
    (μ := μ2) (n := n) (Mpar := 1) (thr := F1) (R := R) (psBase := psBase) (psLen := psLen)
    (act := act) (cntBuf := cntBuf) (mn := mn) (clsOut := cls1) (modOut := mod1) (Mmax := pMax)
    (Ps := Ps) h.n_pos h.R_eq h.psLen_pos h.lenPs
    (fun i hi => by
      rw [hkept2 (psBase + i) (by simp only [List.length_map] at hi; rw [h.lenPs] at hi; have := h.ps_x; omega),
        hμ1_lo (psBase + i) (by simp only [List.length_map] at hi; rw [h.lenPs] at hi; have := h.ps_x; omega)]
      exact h.segPs i hi)
    (fun r hr => by simpa using (h.Ps_prime r hr).2.2)
    hsw hw1 (by
      have h1 : pMax ≤ sMax * (pMax * pMax) :=
        le_trans (Nat.le_mul_of_pos_right pMax hpMax_pos) (Nat.le_mul_of_pos_left _ hsMax_pos)
      have h2 := h.hword; have h3 : (pMax : ℤ) ≤ ((sMax * (pMax * pMax) : ℕ) : ℤ) := by exact_mod_cast h1
      omega)
    h.hRw (by have := h.ps_x; omega)
    (by omega) (by rw [← hnn_def]; omega) (by omega) (by omega) (by omega) (by have := h.ps_x; omega)
    (Or.inl (by omega)) (Or.inl (by omega)) (Or.inr (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
    (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inr (by omega)) (Or.inr (by have := h.ps_x; omega))
    (Or.inr (by have := h.ps_x; omega)) (Or.inr (by have := h.ps_x; omega))
    (fun o ho => by have := hμ2_mn_le o ho; have := h.hF1w; rw [abs_of_nonneg (by omega)]; push_cast at *; omega)
    hhalf1 (by have := h.hdepth; omega)
  rw [← hnn_def] at hphB1
  refine Ends.callToThen hphB1 ?_ ?_ (by have := h.hdepth; omega) (by simp [Expr.cost]; omega)
  swap
  · refine ⟨?_, by simp [Expr.val, frame]⟩
    intro e he; simp at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [Expr.Safe]
    exact hw1
  rintro _ μ3 ⟨hcov3, hmods3, _, hout3⟩
  simp only [setLocal]
  -- Extract cls1Fn, mod1Fn
  let cls1Fn : ℕ → ℕ := fun o => (μ3 (cls1 + o)).toNat
  let mod1Fn : ℕ → ℕ := fun c => (μ3 (mod1 + c)).toNat
  have hμ3_kept : Kept μ μ3 cls1 := fun a ha => by
    rw [hout3 a (Or.inl (by omega)) (Or.inl ha) (Or.inl (by omega)), hkept2 a (by omega), hμ1_lo a (by omega)]
  have hcls1_ok : ∀ o < nn, μ3 (cls1 + o) = (cls1Fn o : ℤ) ∧ cls1Fn o < R := fun o ho => by
    obtain ⟨_, t, htR, ht, _⟩ := hcov3 o ho (hμ2_act o ho)
    have h1 : cls1Fn o = t := by dsimp [cls1Fn]; rw [ht]; exact Int.toNat_natCast _
    exact ⟨by rw [ht, ← h1], by rw [h1]; exact htR⟩
  have hmod1_ok : ∀ c < R, μ3 (mod1 + c) = (mod1Fn c : ℤ) ∧ 1 ≤ mod1Fn c ∧ mod1Fn c ≤ pMax := fun c hc => by
    obtain ⟨idx, hi, hm⟩ := hmods3 c hc
    have h1 : mod1Fn c = 1 * Ps[idx]'(by rw [h.lenPs]; exact hi) := by
      dsimp [mod1Fn]; rw [hm]; exact Int.toNat_natCast _
    have hmem : Ps[idx]'(by rw [h.lenPs]; exact hi) ∈ Ps := List.getElem_mem _
    exact ⟨by rw [hm, ← h1], by rw [h1, one_mul]; exact (h.Ps_prime _ hmem).1.pos,
      by rw [h1, one_mul]; exact (h.Ps_prime _ hmem).2.2⟩
  have hpass1_cap : ∀ o < nn,
      ((Finset.range n).filter fun k =>
        srFalse (mod1Fn (cls1Fn o)) (mget X n (o / n) k) (mget Y n k (o % n)) (mget Z n (o / n) (o % n))).card ≤ 2 * F1 := by
    intro o ho
    obtain ⟨_, t, htR, ht, idx, hidx, hmt, hle⟩ := hcov3 o ho (hμ2_act o ho)
    have h1 : cls1Fn o = t := by dsimp [cls1Fn]; rw [ht]; exact Int.toNat_natCast _
    have h2 : mod1Fn t = 1 * Ps[idx]'(by rw [h.lenPs]; exact hidx) := by
      dsimp [mod1Fn]; rw [hmt]; exact Int.toNat_natCast _
    rw [h1, h2]
    have hmn0 := (hμ2_mn_le o ho).1
    rw [hcnt2 idx hidx o ho] at hle
    have hfc := (hgood1_at o ho).2 (Ps[idx]'(by rw [h.lenPs]; exact hidx))
      (List.mem_toFinset.mpr (List.getElem_mem _))
      (by rw [h.F1_eq] at hle; omega)
    exact hfc.trans (by have := h.F1_eq; omega)
  -- 4. srPass2LoopBody
  have hP2Pre : SrPass2Pre lim needC needL TC TL (d + 1) μ3 n H q g R F1 F2 psBase psLen sBase sLen
      sMax pMax x y z ones cls1 mod1 cls2 mod2 act rq total mn cntBuf trBuf trCap V tCnt
      X Y Z Ps Slist cls1Fn mod1Fn :=
    { n_pos := h.n_pos
      q_pow := h.q_pow
      g_pos := h.g_pos
      R_eq := h.R_eq
      R_pos := h.R_pos
      psLen_pos := h.psLen_pos
      lenPs := h.lenPs
      Ps_nodup := h.Ps_nodup
      Ps_card := h.Ps_card
      Ps_prime := h.Ps_prime
      segPs := fun i hi => by
        rw [hμ3_kept (psBase + i) (by simp only [List.length_map] at hi; rw [h.lenPs] at hi; have := h.ps_x; omega)]
        exact h.segPs i hi
      lenS := h.lenS
      S_nodup := h.S_nodup
      S_card := h.S_card
      S_prime := h.S_prime
      segS := fun i hi => by
        rw [hμ3_kept (sBase + i) (by simp only [List.length_map] at hi; rw [h.lenS] at hi; have := h.s_x; omega)]
        exact h.segS i hi
      lenX := h.lenX
      lenY := h.lenY
      lenZ := h.lenZ
      segX := fun i hi => by rw [hμ3_kept (x + i) (by rw [h.lenX] at hi; omega)]; exact h.segX i hi
      segY := fun i hi => by rw [hμ3_kept (y + i) (by rw [h.lenY] at hi; omega)]; exact h.segY i hi
      segZ := fun i hi => by
        rw [hμ3_kept (z + i) (by rw [h.lenZ] at hi; omega)]
        have hz_eq : z = x + 2 * (n * n) := by omega
        rw [hz_eq]; exact h.segZ i hi
      inX := h.inX
      inY := h.inY
      inZ := h.inZ
      segCls1 := fun o ho => (hcls1_ok o ho).1
      cls1_lt := fun o ho => (hcls1_ok o ho).2
      segMod1 := fun c hc => (hmod1_ok c hc).1
      mod1_ok := fun c hc => (hmod1_ok c hc).2
      pass1_cap := hpass1_cap
      F2_ge := h.F2_ge
      mod_le_q := h.mod_le_q
      lay_ps_x := h.ps_x
      lay_s_x := h.s_x
      lay_x_y := by omega
      lay_y_z := by omega
      lay_z_c1 := by omega
      lay_c1_m1 := by omega
      lay_m1_c2 := by omega
      lay_c2_m2 := by omega
      lay_m2_act := by omega
      lay_act_rq := by omega
      lay_rq_tot := by omega
      lay_tot_ones := by omega
      lay_ones_mn := by omega
      lay_mn_cnt := by omega
      lay_cnt_tr := by rw [← hnn_def]
      room := h.room
      hV_ge := h.hV_ge
      hsw := hsw
      hword := h.hword
      hqw := h.hqw
      hRw := h.hRw
      hF2w := h.hF2w
      hsp := by omega
      hcntT := h.hcntT
      hcntNeed := fun M hM1 hM2 => by
        have hok := h.hcntNeed M hM1 hM2
        rwa [← hnn_def, ← hfc_eq] at hok
      hlstNeed := by
        have hok := h.hlstNeed
        rwa [← hnn_def, ← hfc_eq] at hok
      hdepth := by have := h.hdepth; omega }
  have hp2_call := srPass2Loop_meets (lim := lim) (Pprog := Pprog) (d := d + 1)
    hP2 hFill hAct hPhA hPhB hInner hMod hEmod hCnt hMin hBest hCovCnt hCov hCls hMerge hOneS hLst hP2Pre
  rw [← hnn_def] at hp2_call
  refine Ends.callToThen hp2_call ?_ ?_ (by have := h.hdepth; omega) (by simp [Expr.cost]; omega)
  swap
  · refine ⟨?_, by simp [Expr.val, frame]⟩
    intro e he; simp at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [Expr.Safe]
  rintro r_buf μ4 ⟨Lall, Pof, hrbuf, hLlen, hsegL, hLlt, hP2spec, hkept4⟩
  simp only [setLocal]
  -- 5. tallyTask(n, Lall.length, trBuf, falseCnt, falseCnt + nn)
  let ti : TallyInst := { n := n, N := Lall.length, tr := trBuf, out := falseCnt, L := Lall }
  have htiPre : ti.Pre μ4 (falseCnt + nn) :=
    { n_pos := h.n_pos
      len := rfl
      seg := hsegL
      lt := hLlt
      below := by dsimp [ti]; have := h.room; rw [← hnn_def] at this; omega
      belowOut := by dsimp [ti]; rw [← hnn_def] }
  have htal_call : Meets lim Pprog pTal (d + 1) (tallyTask.args ti ++ [((falseCnt + nn : ℕ) : ℤ)]) μ4
      tTal (tallyTask.Post ti μ4 (falseCnt + nn)) := by
    obtain ⟨body, hbody, hspec⟩ := hTal
    have hLlen' : Lall.length ≤ R * (R * (sLen * (2 * sMax * (n * n * (6 * F2))))) := by rwa [← hnn_def]
    have hok := h.htalNeed Lall.length hLlen'
    rw [← hnn_def, show x + 14 * nn + 2 * R + psLen * nn + trCap = falseCnt + nn by omega] at hok
    have he := hspec [] lim (d + 1) ti μ4 (falseCnt + nn) htiPre hok
    rw [List.append_nil] at he
    exact (Meets.of_body hbody he).mono_time (h.htalT Lall.length hLlen')
  refine Ends.callToThen htal_call ?_ ?_ (by have := h.hdepth; omega) (by simp [Expr.cost]; omega)
  swap
  · refine ⟨?_, by simp [tallyTask, ti, Expr.val, Op.eval, frame, hrbuf]⟩
    intro e he; simp at he
    rcases he with rfl | rfl | rfl | rfl | rfl <;> simp [Expr.Safe, Expr.val, Op.eval, frame, abs_le]
    omega
  rintro _ μ5 ⟨hsegF5, hk5⟩
  simp only [setLocal]
  -- 6. srSubFlagBody(nn, total, falseCnt, out)
  have hsub_call := srSubFlag_meets (lim := lim) (P := Pprog) (d := d + 1) (μ := μ5)
    (N := nn) (tot := total) (fc := falseCnt) (out := out) hSub hsw hw1
    (by omega) (by omega) (by have := h.out_x; omega)
    (Or.inl (by have := h.out_x; omega)) (Or.inl (by have := h.out_x; omega))
  refine Ends.callToThen hsub_call ?_ ?_ (by have := h.hdepth; omega) (by simp [Expr.cost]; omega)
  swap
  · refine ⟨?_, by simp [Expr.val, frame]⟩
    intro e he; simp at he; rcases he with rfl | rfl | rfl | rfl <;> simp [Expr.Safe]
  rintro _ μ6 hμ6
  simp only [setLocal]
  -- 7. return 0
  refine Ends.setTo 0 ⟨rfl, ?_, ?_⟩ (by simp [Expr.Gives, Expr.Safe]; omega) (by simp [Expr.cost]; omega)
  · intro o ho; simp only [List.length_map, List.length_range] at ho
    dsimp only; rw [hμ6, wrote_done ho]
    simp only [List.getElem_map, List.getElem_range]
    have htot5 : μ5 (total + o) =
        (((Finset.range n).filter fun k =>
          srPass (Pof o) (mget X n (o / n) k) (mget Y n k (o % n)) (mget Z n (o / n) (o % n))).card : ℤ) := by
      rw [hk5 (total + o) ⟨by omega, Or.inl (by dsimp [ti]; omega)⟩]
      exact (hP2spec o ho).1
    have hfc5 : μ5 (falseCnt + o) =
        (((Finset.range n).filter fun k =>
          srFalse (Pof o) (mget X n (o / n) k) (mget Y n k (o % n)) (mget Z n (o / n) (o % n))).card : ℤ) := by
      have h1 := hsegF5 o (by simp [ti, nn]; exact ho)
      rw [h1]; simp only [List.getElem_map, List.getElem_range]
      exact congrArg Nat.cast (srTallyAt_eq hLlt (hP2spec o ho).2)
    rw [htot5, hfc5]
    have hsplit := srPass_card_split n (Pof o)
      (fun k => mget X n (o / n) k) (fun k => mget Y n k (o % n)) (mget Z n (o / n) (o % n))
    unfold ThreeSumApsp.flag
    by_cases hex : ∃ k < n, mget X n (o / n) k + mget Y n k (o % n) = mget Z n (o / n) (o % n)
    · have hpos : 0 < ((Finset.range n).filter fun k =>
          mget X n (o / n) k + mget Y n k (o % n) = mget Z n (o / n) (o % n)).card := by
        obtain ⟨k, hk, heq⟩ := hex
        exact Finset.card_pos.mpr ⟨k, mem_filter.mpr ⟨mem_range.mpr hk, heq⟩⟩
      rw [if_pos hex, if_pos (by omega)]
    · have hzero : ((Finset.range n).filter fun k =>
          mget X n (o / n) k + mget Y n k (o % n) = mget Z n (o / n) (o % n)).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro k hk heq; exact hex ⟨k, mem_range.mp hk, heq⟩
      rw [if_neg hex, if_neg (by omega)]
  · intro a ha hout
    dsimp only; rw [hμ6, wrote_rest hout, hk5 a ⟨by omega, Or.inl (by dsimp [ti]; omega)⟩,
      hkept4 a (by omega), hμ3_kept a (by omega)]

end Modular
end APSPResearch

end
end

section

@[expose] public section


/-!
# Outer reduction for `2.8536759`: main `aeTask` driver (`srMain_solves`, `srMain_polyNeed`)

Assembles all native procedures (`srProcs`) and `srMainBody` to solve `Light.Sec3.aeTask` with:
* Fast path (`srFastPathBody`) whenever `SrValid C0 n (drH U)` holds (which holds eventually
  for every polynomial weight window `U ≤ n^degree` by `srParams_valid_eventually`).
* Exact `O(n^3)` fallback (`srAeBruteBody`) for small `n` or out-of-window `U`.
-/

namespace APSPResearch
namespace Modular

open Finset Light

/-! ## 1. Helper lemmas: shifted flags & sieve prime windows -/








/-! ## 2. Validity predicate & program layout -/


/-- Procedure indices for the complete outer-reduction program. -/
structure SrIx where
  pCnt : ℕ
  pLst : ℕ
  pTal : ℕ
  base : ℕ




/-! ## 3. Need and fuel definitions -/






/-! ## 4. Polynomial need -/











/-! ## 5. Program lookup & main correctness (`srMain_solves`) -/







end Modular
end APSPResearch

end
end

section

@[expose] public section


namespace APSPResearch
namespace Modular

open Finset Light
open scoped Classical


local macro "sr_costB" : tactic => `(tactic| (
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Expr.cost, Cond.cost]
  omega))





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


/-!
# Outer-reduction parameters at the 2.8532298 target (`ModSr2OuterMath`)

W4 retargeting (C11) of the `p`-dependent part of `ModSrOuterMath`: `p = 799647887/2500000000`
(`SharedRows.srP2`), `α = 14266149/5000000` (`SharedRows.srTarget2`). The `p`-independent part
(`SrModListRate`, `SrModListSolved`, `srB`, `srD`, `srQS`, `srR`, filter/quotient lemmas) is reused.
Section "Parameter sizing" is a mechanical copy of `ModSrOuterMath` with
`799647887/10^8 ↦ 799647887/2500000000` (names prefixed `sr2o`).
-/

namespace APSPResearch
namespace Modular

open Filter Finset Light

/-- The modular-listing exponent `p = 0.3198591548` (= `SharedRows.srP2`). -/
def sr2oP : ℚ := 799647887 / 2500000000



theorem sr2oP_pos : (0 : ℝ) < (sr2oP : ℝ) := by norm_num [sr2oP]
theorem sr2oP_lt_one : (sr2oP : ℝ) < 1 := by norm_num [sr2oP]
theorem sr2o_two_le_filter : (2 : ℝ) ≤ 9 / 4 + 3 * (sr2oP : ℝ) / 2 := by norm_num [sr2oP]

/-- Exponent `e = ⌈p · B⌉` for the power-of-two listing modulus `q = 2^e`. -/
def sr2oExpQ (n : ℕ) : ℕ := (srB n * 799647887 + 2499999999) / 2500000000

/-- Power-of-two listing modulus `q = 2^e ∈ [n^p, 4 n^p]`. -/
def sr2oQ (n : ℕ) : ℕ := 2 ^ sr2oExpQ n

/-- Filter prime lower cutoff `g = max 1 (⌊2^{e/2} / D⌋)`. -/
def sr2oG (C0 n H : ℕ) : ℕ := max 1 (2 ^ (sr2oExpQ n / 2) / srD C0 n H)

/-- Upper bound half-window for the large filter primes. -/
def sr2oQp (C0 n H : ℕ) : ℕ := 16 * (C0 + 1) * (H + 3) * sr2oG C0 n H * srB n

/-- First-pass support cap. -/
def sr2oF1 (C0 n H : ℕ) : ℕ := 2 * (n / sr2oG C0 n H + 1)

/-- Second-pass support cap. -/
def sr2oF2 (C0 n H : ℕ) : ℕ := 2 * (sr2oF1 C0 n H / sr2oG C0 n H + 1)

theorem sr2oG_pos (C0 n H : ℕ) : 1 ≤ sr2oG C0 n H := le_max_left _ _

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

private theorem sr_two_rpow_logb {n : ℕ} (hn : 1 ≤ n) (e : ℝ) :
    (2 : ℝ) ^ (e * Real.logb 2 (n : ℝ)) = (n : ℝ) ^ e := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  rw [mul_comm, Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hn0]

/-- `n^sr2oP ≤ sr2oQ n ≤ 4 · n^sr2oP` for all `n ≥ 1`. -/
theorem sr2oQ_bounds {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) ^ (sr2oP : ℝ) ≤ (sr2oQ n : ℝ) ∧ (sr2oQ n : ℝ) ≤ 4 * (n : ℝ) ^ (sr2oP : ℝ) := by
  have hlo : (sr2oP : ℝ) * Real.logb 2 (n : ℝ) ≤ (sr2oExpQ n : ℝ) := by
    have h1 : (sr2oP : ℝ) * Real.logb 2 (n : ℝ) ≤ (sr2oP : ℝ) * (srB n : ℝ) :=
      mul_le_mul_of_nonneg_left (sr_logb_lt_srB hn).le sr2oP_pos.le
    have h2 : (sr2oP : ℝ) * (srB n : ℝ) = ((srB n * 799647887 : ℕ) : ℝ) / 2500000000 := by
      unfold sr2oP; push_cast; ring
    have h3 : ((srB n * 799647887 : ℕ) : ℝ) / 2500000000 ≤ (sr2oExpQ n : ℝ) := by
      rw [div_le_iff₀ (by norm_num)]
      have hdiv := Nat.lt_div_mul_add (a := srB n * 799647887 + 2499999999) (b := 2500000000) (by decide)
      have hnat : srB n * 799647887 ≤ sr2oExpQ n * 2500000000 := by unfold sr2oExpQ; omega
      exact_mod_cast hnat
    linarith
  have hhi : (sr2oExpQ n : ℝ) ≤ (sr2oP : ℝ) * Real.logb 2 (n : ℝ) + 2 := by
    have h1 : (sr2oExpQ n : ℝ) ≤ ((srB n * 799647887 + 2499999999 : ℕ) : ℝ) / 2500000000 := by
      rw [le_div_iff₀ (by norm_num)]
      exact_mod_cast Nat.div_mul_le_self (srB n * 799647887 + 2499999999) 2500000000
    have h2 : ((srB n * 799647887 + 2499999999 : ℕ) : ℝ) / 2500000000 ≤
        (sr2oP : ℝ) * (srB n : ℝ) + 1 := by
      unfold sr2oP; push_cast; linarith
    have h3 : (srB n : ℝ) ≤ Real.logb 2 (n : ℝ) + 1 := by
      unfold srB; push_cast; linarith [sr_log2_le_logb hn]
    have h4 : (sr2oP : ℝ) * (srB n : ℝ) ≤ (sr2oP : ℝ) * (Real.logb 2 (n : ℝ) + 1) :=
      mul_le_mul_of_nonneg_left h3 sr2oP_pos.le
    have h5 : (sr2oP : ℝ) ≤ 1 := sr2oP_lt_one.le
    linarith
  constructor
  · calc (n : ℝ) ^ (sr2oP : ℝ) = (2 : ℝ) ^ ((sr2oP : ℝ) * Real.logb 2 (n : ℝ)) :=
          (sr_two_rpow_logb hn _).symm
      _ ≤ (2 : ℝ) ^ (sr2oExpQ n : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hlo
      _ = (sr2oQ n : ℝ) := by unfold sr2oQ; rw [Real.rpow_natCast]; push_cast; rfl
  · calc (sr2oQ n : ℝ) = (2 : ℝ) ^ (sr2oExpQ n : ℝ) := by unfold sr2oQ; rw [Real.rpow_natCast]; push_cast; rfl
      _ ≤ (2 : ℝ) ^ ((sr2oP : ℝ) * Real.logb 2 (n : ℝ) + 2) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hhi
      _ = 4 * (n : ℝ) ^ (sr2oP : ℝ) := by
          rw [Real.rpow_add (by norm_num), sr_two_rpow_logb hn]; norm_num; ring

/-- When `srD C0 n H ≤ 2 ^ (sr2oExpQ n / 2)`, the modulus bound `2 · (2 Q_S) · (2 Q_p)² ≤ q` holds. -/
theorem sr2o_mod_le_q {C0 n H : ℕ} (hd : srD C0 n H ≤ 2 ^ (sr2oExpQ n / 2)) :
    2 * (2 * srQS C0 n H) * (2 * sr2oQp C0 n H) * (2 * sr2oQp C0 n H) ≤ sr2oQ n := by
  have hg_eq : sr2oG C0 n H = 2 ^ (sr2oExpQ n / 2) / srD C0 n H := by
    unfold sr2oG
    exact max_eq_right (Nat.div_pos hd (by unfold srD; have := srB_pos n; positivity))
  have hgD : sr2oG C0 n H * srD C0 n H ≤ 2 ^ (sr2oExpQ n / 2) := by
    rw [hg_eq]; exact Nat.div_mul_le_self _ _
  have hsq : sr2oG C0 n H ^ 2 * srD C0 n H ^ 2 ≤ sr2oQ n := by
    calc sr2oG C0 n H ^ 2 * srD C0 n H ^ 2
        = (sr2oG C0 n H * srD C0 n H) ^ 2 := by ring
      _ ≤ (2 ^ (sr2oExpQ n / 2)) ^ 2 := Nat.pow_le_pow_left hgD 2
      _ = 2 ^ (sr2oExpQ n / 2 * 2) := by rw [← pow_mul]
      _ ≤ 2 ^ sr2oExpQ n := Nat.pow_le_pow_right (by norm_num) (Nat.div_mul_le_self _ 2)
      _ = sr2oQ n := rfl
  have hB1 : 1 ≤ srB n := srB_pos n
  have hfac : 2 * (2 * srQS C0 n H) * (2 * sr2oQp C0 n H) * (2 * sr2oQp C0 n H) ≤
      sr2oG C0 n H ^ 2 * srD C0 n H ^ 2 := by
    unfold srQS sr2oQp srD
    set a := (C0 + 1) * (H + 3) * srB n
    have ha1 : 1 ≤ a := Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)) hB1
    have h1 : 2 * (2 * (16 * (C0 + 1) * (H + 3) * srB n)) *
        (2 * (16 * (C0 + 1) * (H + 3) * sr2oG C0 n H * srB n)) *
        (2 * (16 * (C0 + 1) * (H + 3) * sr2oG C0 n H * srB n)) =
        65536 * sr2oG C0 n H ^ 2 * a ^ 3 := by dsimp [a]; ring
    have h2 : sr2oG C0 n H ^ 2 * (256 * (C0 + 1) ^ 2 * (H + 3) ^ 2 * srB n ^ 2) ^ 2 =
        65536 * sr2oG C0 n H ^ 2 * a ^ 4 := by dsimp [a]; ring
    rw [h1, h2]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right ha1 (by omega))
  exact hfac.trans hsq

set_option maxHeartbeats 800000 in
/-- Eventually for all `H ≤ κ · srB n`, all prime-supply, modulus, and cap bounds hold. -/
theorem sr2oParams_valid_eventually {c : ℝ} (hc : 0 < c)
    (hPr : ∀ Q g : ℕ, 4 ≤ Q →
      c * (Q / Real.log Q) - g ≤ (((Finset.Ioc g (2 * Q)).filter Nat.Prime).card : ℝ))
    {C0 : ℕ} (hC0 : 1 ≤ c * ((C0 : ℝ) + 1)) (κ : ℕ) :
    ∃ Kcap : ℕ, ∀ᶠ n : ℕ in atTop, ∀ H : ℕ, H ≤ κ * srB n →
      2 * (H + 2) * sr2oG C0 n H ≤ ((Finset.Ioc (sr2oG C0 n H) (2 * sr2oQp C0 n H)).filter Nat.Prime).card ∧
      H + 3 ≤ ((Finset.Ioc 0 (2 * srQS C0 n H)).filter Nat.Prime).card ∧
      2 * (2 * srQS C0 n H) * (2 * sr2oQp C0 n H) * (2 * sr2oQp C0 n H) ≤ sr2oQ n ∧
      sr2oQp C0 n H ≤ n ∧ srQS C0 n H ≤ n ∧
      (sr2oF2 C0 n H : ℝ) ≤ (Kcap : ℝ) * (n : ℝ) ^ (1 - (sr2oP : ℝ)) * (Real.log (n : ℝ) + 1) ^ 8 := by
  set Mκ : ℕ := 256 * (C0 + 1) ^ 2 * (κ + 3) ^ 2 * 16
  refine ⟨64 * Mκ ^ 2 + 10, ?_⟩
  have hD_ev := sr_eventually_log_pow_le 4 (4 * (Mκ : ℝ)) (show (0 : ℝ) < (sr2oP : ℝ) / 2 by
    have := sr2oP_pos; linarith)
  have hQ_ev := sr_eventually_log_pow_le 2 (64 * ((C0 : ℝ) + 1) * ((κ : ℝ) + 3) * 4)
    (show (0 : ℝ) < 1 - (sr2oP : ℝ) / 2 by have := sr2oP_lt_one; linarith)
  filter_upwards [hD_ev, hQ_ev, eventually_ge_atTop 16] with n hDn hQn hn16 H hH
  have hn1 : 1 ≤ n := by omega
  have hnR1 : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hnR0 : (0 : ℝ) < n := by linarith
  have hlog1 : (1 : ℝ) ≤ Real.log (n : ℝ) + 1 := by linarith [Real.log_nonneg hnR1]
  have hB2 := srB_le_two_log hn1
  have hH3 : (H + 3 : ℝ) ≤ ((κ : ℝ) + 3) * (srB n : ℝ) := by
    have hH' : (H : ℝ) ≤ (κ : ℝ) * (srB n : ℝ) := by exact_mod_cast hH
    have hB1 : (1 : ℝ) ≤ srB n := by exact_mod_cast srB_pos n
    nlinarith
  have hD_le : (srD C0 n H : ℝ) ≤ (Mκ : ℝ) * (Real.log (n : ℝ) + 1) ^ 4 := by
    have hB4 : (srB n : ℝ) ^ 4 ≤ 16 * (Real.log (n : ℝ) + 1) ^ 4 := by
      calc (srB n : ℝ) ^ 4 ≤ (2 * (Real.log (n : ℝ) + 1)) ^ 4 :=
            pow_le_pow_left₀ (by positivity) hB2 4
        _ = 16 * (Real.log (n : ℝ) + 1) ^ 4 := by ring
    have hsq : ((H + 3 : ℕ) : ℝ) ^ 2 ≤ ((κ : ℝ) + 3) ^ 2 * (srB n : ℝ) ^ 2 := by
      push_cast; nlinarith
    calc (srD C0 n H : ℝ)
        = 256 * ((C0 : ℝ) + 1) ^ 2 * ((H + 3 : ℕ) : ℝ) ^ 2 * (srB n : ℝ) ^ 2 := by
          unfold srD; push_cast; ring
      _ ≤ 256 * ((C0 : ℝ) + 1) ^ 2 * (((κ : ℝ) + 3) ^ 2 * (srB n : ℝ) ^ 2) * (srB n : ℝ) ^ 2 := by
          gcongr
      _ = 256 * ((C0 : ℝ) + 1) ^ 2 * ((κ : ℝ) + 3) ^ 2 * (srB n : ℝ) ^ 4 := by ring
      _ ≤ 256 * ((C0 : ℝ) + 1) ^ 2 * ((κ : ℝ) + 3) ^ 2 * (16 * (Real.log (n : ℝ) + 1) ^ 4) := by
          gcongr
      _ = (Mκ : ℝ) * (Real.log (n : ℝ) + 1) ^ 4 := by dsimp [Mκ]; push_cast; ring
  -- 2 * srD ≤ 2 ^ (sr2oExpQ n / 2)
  have hqlo := (sr2oQ_bounds hn1).1
  have hqhi := (sr2oQ_bounds hn1).2
  have hpow_lo : (n : ℝ) ^ ((sr2oP : ℝ) / 2) ≤ 2 * ((2 ^ (sr2oExpQ n / 2) : ℕ) : ℝ) := by
    have h1 : (sr2oQ n : ℝ) ≤ 2 * (((2 ^ (sr2oExpQ n / 2) : ℕ) : ℝ) ^ 2) := by
      have : sr2oQ n ≤ 2 * (2 ^ (sr2oExpQ n / 2)) ^ 2 := by
        unfold sr2oQ; rw [← pow_mul, ← pow_succ']
        exact Nat.pow_le_pow_right (by norm_num) (by omega)
      exact_mod_cast this
    have hsq : ((n : ℝ) ^ ((sr2oP : ℝ) / 2)) ^ 2 = (n : ℝ) ^ (sr2oP : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hnR0.le]; congr 1; ring
    have h2 : ((n : ℝ) ^ ((sr2oP : ℝ) / 2)) ^ 2 ≤ (2 * ((2 ^ (sr2oExpQ n / 2) : ℕ) : ℝ)) ^ 2 := by
      nlinarith [hqlo, h1]
    have hnn1 : (0 : ℝ) ≤ (n : ℝ) ^ ((sr2oP : ℝ) / 2) := Real.rpow_nonneg hnR0.le _
    have hnn2 : (0 : ℝ) ≤ ((2 ^ (sr2oExpQ n / 2) : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith [h2, hnn1, hnn2]
  have h2D : 2 * srD C0 n H ≤ 2 ^ (sr2oExpQ n / 2) := by
    have hR : (2 * srD C0 n H : ℝ) ≤ ((2 ^ (sr2oExpQ n / 2) : ℕ) : ℝ) := by linarith
    exact_mod_cast hR
  have hmod_le : 2 * (2 * srQS C0 n H) * (2 * sr2oQp C0 n H) * (2 * sr2oQp C0 n H) ≤ sr2oQ n :=
    sr2o_mod_le_q (by omega)
  -- Upper bound on g: g ≤ 2 * n^{p/2}
  have hg_le : (sr2oG C0 n H : ℝ) ≤ 2 * (n : ℝ) ^ ((sr2oP : ℝ) / 2) := by
    have hg1 : sr2oG C0 n H ≤ 2 ^ (sr2oExpQ n / 2) := by
      unfold sr2oG; exact max_le Nat.one_le_two_pow (Nat.div_le_self _ _)
    have hsq : (((2 ^ (sr2oExpQ n / 2) : ℕ) : ℝ)) ^ 2 ≤ 4 * (n : ℝ) ^ (sr2oP : ℝ) := by
      have : (2 ^ (sr2oExpQ n / 2)) ^ 2 ≤ sr2oQ n := by
        unfold sr2oQ; rw [← pow_mul]
        exact Nat.pow_le_pow_right (by norm_num) (Nat.div_mul_le_self _ 2)
      exact le_trans (by exact_mod_cast this) hqhi
    have hsq2 : (2 * (n : ℝ) ^ ((sr2oP : ℝ) / 2)) ^ 2 = 4 * (n : ℝ) ^ (sr2oP : ℝ) := by
      rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ _), ← Real.rpow_mul hnR0.le]; norm_num
    have h2 : ((2 ^ (sr2oExpQ n / 2) : ℕ) : ℝ) ≤ 2 * (n : ℝ) ^ ((sr2oP : ℝ) / 2) := by
      have hnn1 : (0 : ℝ) ≤ (n : ℝ) ^ ((sr2oP : ℝ) / 2) := Real.rpow_nonneg hnR0.le _
      have hnn2 : (0 : ℝ) ≤ ((2 ^ (sr2oExpQ n / 2) : ℕ) : ℝ) := Nat.cast_nonneg _
      nlinarith [hsq, hsq2, hnn1, hnn2]
    exact le_trans (by exact_mod_cast hg1) h2
  -- Q_p ≤ n and Q_S ≤ n
  have hQp_le : sr2oQp C0 n H ≤ n := by
    have h1 : (sr2oQp C0 n H : ℝ) ≤ (n : ℝ) := by
      have hB2' : (srB n : ℝ) ^ 2 ≤ 4 * (Real.log (n : ℝ) + 1) ^ 2 := by
        calc (srB n : ℝ) ^ 2 ≤ (2 * (Real.log (n : ℝ) + 1)) ^ 2 :=
              pow_le_pow_left₀ (by positivity) hB2 2
          _ = 4 * (Real.log (n : ℝ) + 1) ^ 2 := by ring
      calc (sr2oQp C0 n H : ℝ)
          = 16 * ((C0 : ℝ) + 1) * ((H + 3 : ℕ) : ℝ) * (sr2oG C0 n H : ℝ) * (srB n : ℝ) := by
            unfold sr2oQp; push_cast; ring
        _ ≤ 16 * ((C0 : ℝ) + 1) * (((κ : ℝ) + 3) * (srB n : ℝ)) *
              (2 * (n : ℝ) ^ ((sr2oP : ℝ) / 2)) * (srB n : ℝ) := by gcongr; push_cast; exact hH3
        _ = 32 * ((C0 : ℝ) + 1) * ((κ : ℝ) + 3) * (srB n : ℝ) ^ 2 * (n : ℝ) ^ ((sr2oP : ℝ) / 2) := by
            ring
        _ ≤ 32 * ((C0 : ℝ) + 1) * ((κ : ℝ) + 3) * (4 * (Real.log (n : ℝ) + 1) ^ 2) *
              (n : ℝ) ^ ((sr2oP : ℝ) / 2) := by gcongr
        _ ≤ (64 * ((C0 : ℝ) + 1) * ((κ : ℝ) + 3) * 4 * (Real.log (n : ℝ) + 1) ^ 2) *
              (n : ℝ) ^ ((sr2oP : ℝ) / 2) := by
            have : (0 : ℝ) ≤ ((C0 : ℝ) + 1) * ((κ : ℝ) + 3) * (Real.log (n : ℝ) + 1) ^ 2 *
                (n : ℝ) ^ ((sr2oP : ℝ) / 2) := by positivity
            linarith
        _ ≤ (n : ℝ) ^ (1 - (sr2oP : ℝ) / 2) * (n : ℝ) ^ ((sr2oP : ℝ) / 2) := by gcongr
        _ = (n : ℝ) := by rw [← Real.rpow_add hnR0]; norm_num
    exact_mod_cast h1
  have hQS_le : srQS C0 n H ≤ n := by
    have h1 : srQS C0 n H ≤ sr2oQp C0 n H := by
      unfold srQS sr2oQp
      have := sr2oG_pos C0 n H
      calc 16 * (C0 + 1) * (H + 3) * srB n
          = 16 * (C0 + 1) * (H + 3) * 1 * srB n := by ring
        _ ≤ 16 * (C0 + 1) * (H + 3) * sr2oG C0 n H * srB n := by gcongr
    exact h1.trans hQp_le
  -- Prime supply for Ps and S
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hlog_le_B := sr_log_le_srB hn1
  have hPs_card : 2 * (H + 2) * sr2oG C0 n H ≤
      ((Finset.Ioc (sr2oG C0 n H) (2 * sr2oQp C0 n H)).filter Nat.Prime).card := by
    have hQp4 : 4 ≤ sr2oQp C0 n H := by
      unfold sr2oQp
      have h1 : 1 ≤ (C0 + 1) * (H + 3) * sr2oG C0 n H * srB n :=
        Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)) (sr2oG_pos C0 n H)) (srB_pos n)
      calc 4 ≤ 16 * 1 := by omega
        _ ≤ 16 * ((C0 + 1) * (H + 3) * sr2oG C0 n H * srB n) := Nat.mul_le_mul_left 16 h1
        _ = 16 * (C0 + 1) * (H + 3) * sr2oG C0 n H * srB n := by ring
    have hpr := hPr (sr2oQp C0 n H) (sr2oG C0 n H) hQp4
    have hlogQ : 0 < Real.log (sr2oQp C0 n H : ℝ) :=
      Real.log_pos (by exact_mod_cast (show 1 < sr2oQp C0 n H by omega))
    have hlogQ_le : Real.log (sr2oQp C0 n H : ℝ) ≤ (srB n : ℝ) :=
      (Real.log_le_log (by positivity) (by exact_mod_cast hQp_le)).trans hlog_le_B
    have hdiv_ge : (sr2oQp C0 n H : ℝ) / (srB n : ℝ) ≤ (sr2oQp C0 n H : ℝ) / Real.log (sr2oQp C0 n H : ℝ) :=
      div_le_div_of_nonneg_left (by positivity) hlogQ hlogQ_le
    have hB0 : (0 : ℝ) < (srB n : ℝ) := by exact_mod_cast srB_pos n
    have hval : (sr2oQp C0 n H : ℝ) / (srB n : ℝ) =
        16 * ((C0 : ℝ) + 1) * ((H + 3 : ℕ) : ℝ) * (sr2oG C0 n H : ℝ) := by
      unfold sr2oQp; push_cast; field_simp
    have hmul : 16 * ((H + 3 : ℕ) : ℝ) * (sr2oG C0 n H : ℝ) ≤
        c * ((sr2oQp C0 n H : ℝ) / Real.log (sr2oQp C0 n H : ℝ)) := by
      calc 16 * ((H + 3 : ℕ) : ℝ) * (sr2oG C0 n H : ℝ)
          = 1 * (16 * ((H + 3 : ℕ) : ℝ) * (sr2oG C0 n H : ℝ)) := by ring
        _ ≤ (c * ((C0 : ℝ) + 1)) * (16 * ((H + 3 : ℕ) : ℝ) * (sr2oG C0 n H : ℝ)) := by gcongr
        _ = c * (16 * ((C0 : ℝ) + 1) * ((H + 3 : ℕ) : ℝ) * (sr2oG C0 n H : ℝ)) := by ring
        _ = c * ((sr2oQp C0 n H : ℝ) / (srB n : ℝ)) := by rw [hval]
        _ ≤ c * ((sr2oQp C0 n H : ℝ) / Real.log (sr2oQp C0 n H : ℝ)) := by gcongr
    have hfin : (2 * (H + 2) * sr2oG C0 n H : ℝ) ≤
        (((Finset.Ioc (sr2oG C0 n H) (2 * sr2oQp C0 n H)).filter Nat.Prime).card : ℝ) := by
      push_cast at hmul ⊢; nlinarith
    exact_mod_cast hfin
  have hS_card : H + 3 ≤ ((Finset.Ioc 0 (2 * srQS C0 n H)).filter Nat.Prime).card := by
    have hQS4 : 4 ≤ srQS C0 n H := by
      unfold srQS
      have h1 : 1 ≤ (C0 + 1) * (H + 3) * srB n :=
        Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)) (srB_pos n)
      calc 4 ≤ 16 * 1 := by omega
        _ ≤ 16 * ((C0 + 1) * (H + 3) * srB n) := Nat.mul_le_mul_left 16 h1
        _ = 16 * (C0 + 1) * (H + 3) * srB n := by ring
    have hpr := hPr (srQS C0 n H) 0 hQS4
    have hlogQ : 0 < Real.log (srQS C0 n H : ℝ) :=
      Real.log_pos (by exact_mod_cast (show 1 < srQS C0 n H by omega))
    have hlogQ_le : Real.log (srQS C0 n H : ℝ) ≤ (srB n : ℝ) :=
      (Real.log_le_log (by positivity) (by exact_mod_cast hQS_le)).trans hlog_le_B
    have hdiv_ge : (srQS C0 n H : ℝ) / (srB n : ℝ) ≤ (srQS C0 n H : ℝ) / Real.log (srQS C0 n H : ℝ) :=
      div_le_div_of_nonneg_left (by positivity) hlogQ hlogQ_le
    have hB0 : (0 : ℝ) < (srB n : ℝ) := by exact_mod_cast srB_pos n
    have hval : (srQS C0 n H : ℝ) / (srB n : ℝ) = 16 * ((C0 : ℝ) + 1) * ((H + 3 : ℕ) : ℝ) := by
      unfold srQS; push_cast; field_simp
    have hmul : 16 * ((H + 3 : ℕ) : ℝ) ≤ c * ((srQS C0 n H : ℝ) / Real.log (srQS C0 n H : ℝ)) := by
      calc 16 * ((H + 3 : ℕ) : ℝ) = 1 * (16 * ((H + 3 : ℕ) : ℝ)) := by ring
        _ ≤ (c * ((C0 : ℝ) + 1)) * (16 * ((H + 3 : ℕ) : ℝ)) := by gcongr
        _ = c * ((srQS C0 n H : ℝ) / (srB n : ℝ)) := by rw [hval]; ring
        _ ≤ c * ((srQS C0 n H : ℝ) / Real.log (srQS C0 n H : ℝ)) := by gcongr
    have hfin : ((H + 3 : ℕ) : ℝ) ≤ (((Finset.Ioc 0 (2 * srQS C0 n H)).filter Nat.Prime).card : ℝ) := by
      simp only [Nat.cast_zero, sub_zero] at hpr; linarith
    exact_mod_cast hfin
  -- False-pass cap sr2oF2 ≤ Kcap * n^{1 - sr2oP} * (log n + 1)^8
  have hF2_le : (sr2oF2 C0 n H : ℝ) ≤
      ((64 * Mκ ^ 2 + 10 : ℕ) : ℝ) * (n : ℝ) ^ (1 - (sr2oP : ℝ)) * (Real.log (n : ℝ) + 1) ^ 8 := by
    have hD_pos : 1 ≤ srD C0 n H := by
      unfold srD
      have hB1 := srB_pos n
      exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by norm_num) (pow_pos (Nat.succ_pos _) 2))
        (pow_pos (Nat.succ_pos _) 2)) (pow_pos hB1 2)
    have hg_eq : sr2oG C0 n H = 2 ^ (sr2oExpQ n / 2) / srD C0 n H := by
      unfold sr2oG; exact max_eq_right (Nat.div_pos (by omega) hD_pos)
    have h2gD : 2 ^ (sr2oExpQ n / 2) ≤ 2 * sr2oG C0 n H * srD C0 n H := by
      have h1 : 2 ^ (sr2oExpQ n / 2) < (sr2oG C0 n H + 1) * srD C0 n H := by
        rw [hg_eq]; have := Nat.lt_div_mul_add (a := 2 ^ (sr2oExpQ n / 2)) (b := srD C0 n H) hD_pos
        rw [Nat.add_mul, Nat.one_mul]; omega
      have h2 : 1 ≤ sr2oG C0 n H := sr2oG_pos C0 n H
      nlinarith
    have hg_lo : (n : ℝ) ^ ((sr2oP : ℝ) / 2) ≤ 4 * (sr2oG C0 n H : ℝ) * (srD C0 n H : ℝ) := by
      have hR : ((2 ^ (sr2oExpQ n / 2) : ℕ) : ℝ) ≤ 2 * (sr2oG C0 n H : ℝ) * (srD C0 n H : ℝ) := by
        exact_mod_cast h2gD
      linarith
    have hg2_lo : (n : ℝ) ^ (sr2oP : ℝ) ≤ 16 * (sr2oG C0 n H : ℝ) ^ 2 * (srD C0 n H : ℝ) ^ 2 := by
      have hsq : ((n : ℝ) ^ ((sr2oP : ℝ) / 2)) ^ 2 = (n : ℝ) ^ (sr2oP : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hnR0.le]; congr 1; ring
      have := mul_self_le_mul_self (Real.rpow_nonneg hnR0.le _) hg_lo
      nlinarith [hsq]
    have hF2_alg : sr2oF2 C0 n H * (sr2oG C0 n H) ^ 2 ≤ 4 * n + 6 * (sr2oG C0 n H) ^ 2 := by
      unfold sr2oF2 sr2oF1
      have hg1 : 1 ≤ sr2oG C0 n H := sr2oG_pos C0 n H
      have h1 : (2 * (n / sr2oG C0 n H + 1)) / sr2oG C0 n H * sr2oG C0 n H ≤ 2 * (n / sr2oG C0 n H + 1) :=
        Nat.div_mul_le_self _ _
      have h2 : n / sr2oG C0 n H * sr2oG C0 n H ≤ n := Nat.div_mul_le_self _ _
      nlinarith
    have hF2_div : (sr2oF2 C0 n H : ℝ) ≤ 4 * (n : ℝ) / (sr2oG C0 n H : ℝ) ^ 2 + 6 := by
      have hg0 : (0 : ℝ) < (sr2oG C0 n H : ℝ) ^ 2 := by
        have : (1 : ℝ) ≤ sr2oG C0 n H := by exact_mod_cast sr2oG_pos C0 n H
        positivity
      rw [← sub_le_iff_le_add, le_div_iff₀ hg0]
      have hR : (sr2oF2 C0 n H : ℝ) * (sr2oG C0 n H : ℝ) ^ 2 ≤
          4 * (n : ℝ) + 6 * (sr2oG C0 n H : ℝ) ^ 2 := by exact_mod_cast hF2_alg
      linarith
    have h4n_div : 4 * (n : ℝ) / (sr2oG C0 n H : ℝ) ^ 2 ≤
        64 * (srD C0 n H : ℝ) ^ 2 * (n : ℝ) ^ (1 - (sr2oP : ℝ)) := by
      have hg0 : (0 : ℝ) < (sr2oG C0 n H : ℝ) ^ 2 := by
        have : (1 : ℝ) ≤ sr2oG C0 n H := by exact_mod_cast sr2oG_pos C0 n H
        positivity
      rw [div_le_iff₀ hg0]
      have hsplit : (n : ℝ) = (n : ℝ) ^ (1 - (sr2oP : ℝ)) * (n : ℝ) ^ (sr2oP : ℝ) := by
        rw [← Real.rpow_add hnR0]; norm_num
      calc 4 * (n : ℝ) = 4 * ((n : ℝ) ^ (1 - (sr2oP : ℝ)) * (n : ℝ) ^ (sr2oP : ℝ)) := by rw [← hsplit]
        _ = 4 * (n : ℝ) ^ (1 - (sr2oP : ℝ)) * (n : ℝ) ^ (sr2oP : ℝ) := by ring
        _ ≤ 4 * (n : ℝ) ^ (1 - (sr2oP : ℝ)) * (16 * (sr2oG C0 n H : ℝ) ^ 2 * (srD C0 n H : ℝ) ^ 2) := by
            gcongr
        _ = 64 * (srD C0 n H : ℝ) ^ 2 * (n : ℝ) ^ (1 - (sr2oP : ℝ)) * (sr2oG C0 n H : ℝ) ^ 2 := by ring
    have hD2 : (srD C0 n H : ℝ) ^ 2 ≤ (Mκ : ℝ) ^ 2 * (Real.log (n : ℝ) + 1) ^ 8 := by
      calc (srD C0 n H : ℝ) ^ 2 ≤ ((Mκ : ℝ) * (Real.log (n : ℝ) + 1) ^ 4) ^ 2 :=
            pow_le_pow_left₀ (by positivity) hD_le 2
        _ = (Mκ : ℝ) ^ 2 * (Real.log (n : ℝ) + 1) ^ 8 := by ring
    have h1p : (1 : ℝ) ≤ (n : ℝ) ^ (1 - (sr2oP : ℝ)) :=
      Real.one_le_rpow hnR1 (by linarith [sr2oP_lt_one])
    have hlog8 : (1 : ℝ) ≤ (Real.log (n : ℝ) + 1) ^ 8 := one_le_pow₀ hlog1
    have h6 : (6 : ℝ) ≤ 10 * (n : ℝ) ^ (1 - (sr2oP : ℝ)) * (Real.log (n : ℝ) + 1) ^ 8 := by
      calc (6 : ℝ) ≤ 10 * 1 * 1 := by norm_num
        _ ≤ 10 * (n : ℝ) ^ (1 - (sr2oP : ℝ)) * (Real.log (n : ℝ) + 1) ^ 8 := by gcongr
    have hF2_step : (sr2oF2 C0 n H : ℝ) ≤
        64 * (srD C0 n H : ℝ) ^ 2 * (n : ℝ) ^ (1 - (sr2oP : ℝ)) + 6 :=
      hF2_div.trans (add_le_add h4n_div le_rfl)
    have hF2_step2 : 64 * (srD C0 n H : ℝ) ^ 2 * (n : ℝ) ^ (1 - (sr2oP : ℝ)) + 6 ≤
        64 * ((Mκ : ℝ) ^ 2 * (Real.log (n : ℝ) + 1) ^ 8) * (n : ℝ) ^ (1 - (sr2oP : ℝ)) +
        10 * (n : ℝ) ^ (1 - (sr2oP : ℝ)) * (Real.log (n : ℝ) + 1) ^ 8 := by
      apply add_le_add _ h6
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hD2 (by norm_num)) (by positivity)
    calc (sr2oF2 C0 n H : ℝ)
        ≤ 64 * ((Mκ : ℝ) ^ 2 * (Real.log (n : ℝ) + 1) ^ 8) * (n : ℝ) ^ (1 - (sr2oP : ℝ)) +
            10 * (n : ℝ) ^ (1 - (sr2oP : ℝ)) * (Real.log (n : ℝ) + 1) ^ 8 := hF2_step.trans hF2_step2
      _ = ((64 * Mκ ^ 2 + 10 : ℕ) : ℝ) * (n : ℝ) ^ (1 - (sr2oP : ℝ)) * (Real.log (n : ℝ) + 1) ^ 8 := by
          push_cast; ring
  exact ⟨hPs_card, hS_card, hmod_le, hQp_le, hQS_le, hF2_le⟩

end Modular
end APSPResearch

end
end

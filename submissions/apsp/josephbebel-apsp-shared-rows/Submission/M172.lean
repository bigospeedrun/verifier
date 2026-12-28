module

public import Submission.M10
public import Submission.M119
public import Submission.M127
public import Submission.M129
public import Submission.M13
public import Submission.M130
public import Submission.M134
public import Submission.M139
public import Submission.M167
public import Submission.M20
public meta import Submission.M3
public import Submission.M50
public meta import Submission.M8
set_option autoImplicit true
set_option maxHeartbeats 800000


section

-- proof-shrink (ShrinkTac: lincert + omega.gen + omegadecide + ringshrink)
set_option lincert true
set_option omega.gen true
set_option omegadecide true
set_option ringshrink true


@[expose] public section


/-!
# Shared-rows 2.8532298: kind RAM library, the group edge writer, programs (`ModSr2LayKindRamLibGrpPr`)

Prefix `sr2lkrg`. The code of the two contracts in ModSr2LayKindRamLibGrp. Definitions and
well-formedness only; the proofs are in ModSr2LayKindRamLibGrpA (program A), ModSr2LayKindRamLibGrpB*
(program B), ModSr2LayKindRamLibGrpE (etup pass) and ModSr2LayKindRamLibGrpW (the top).

**(W) the writer**, `sr2lkrgWCode b` = `[top, A, sort, B, div, pow2, log2]` at `b + 0 … b + 6`.
* top (Light), args `[numR, numJ, nP, BIN, ROW, LOFF, POOL, EDG, SC]`: `m := numR·nP` (local 9);
  `A [m, nP, BIN, ROW, SC, SC+19m]`; `sort [m, 8, SC, SC+8m]`;
  `B [m, nP, numR, numJ, SC, SC+16m, SC+17m, SC+18m, LOFF, POOL, EDG, SC+19m]` into local 0.
  The block of A and B is at `PB = SC + 19m` (64 cells, `sr2lkrgCells`).
* A (PeIr, block cells `0 m, 1 nP, 2 BIN, 3 ROW, 4 REC, 5 PB, 6 u, 7 v, 9 a, 10 addr,
  11 val, 12 tmp, 13 zero`): for `u < m`, `REC[8u + ·] := [BIN[u], ROW[u], v, a, 0, 0, 0, 0]`
  with `u = v·nP + a`; `(v, a)` is advanced by `sr2lkrgANx` (no division: a `div` costs
  `u / nP` steps, too slow).
* B (PeIr, args at cells `0 m, 1 nP, 2 numR, 3 numJ, 4 REC, 5 POS, 6 GLO, 7 GHI, 8 LOFF, 9 POOL,
  10 EDG, 11 PB`; then `12` loop counter, `13` record address, `14, 15` compared words, `16` tmp,
  `17` table address, `18` neighbour address, `19` value, `20` zero, `21` one, `22` eight, `23`
  count, `24` v', `25` j, `26` tmp, `27` lo, `28` hi, `29` a', `30` t, `31` g0, `32` g1, `33` g1−g0,
  `34` run counter, `35` u, `36` its address, `37` v, `38` a, `39` edge address, `40` t of GHI):
  `POS` loop, `GLO` loop, `GHI` loop, the donor loop (only if `0 < numJ`: else its `numR`
  empty rounds would cost more than the time shape when `nP = 0`), `EDG[0] := cnt`; result cell `23`.

**(E) the etup pass**, `sr2lkrgEtCode b iE = [loop, round]`.
* loop: `sr2lkreLoop 4 0 5 (b+1) [v 4, v 1, v 2, v 3]` over args `[nE, EDG, e0, e1]`.
* round, args `[q, EDG, e0, e1]`: `x := EDG + 1 + 5q`; `y := call iE [M x, M (x+1), M (x+2),
  M (x+3), e0, e1]`; `M (x+4) := y`; return 0.
-/

namespace APSPResearch.Modular.SharedRows

open Light Sr2lnkreiP

/-! ## 1. Program A: the records -/

/-- One record word from a table: `REC[addr + f] := TAB[u]` (table base in cell `tb`). -/
def sr2lkrgAW (tb f : ℕ) : Sr2lnkreiP :=
  seqL [.ins (.add 12 tb 6), .ld 11 12, .ins (.addc 12 10 f), .st 12 11]

/-- One record word from a cell: `REC[addr + f] := g x`. -/
def sr2lkrgAC (x f : ℕ) : Sr2lnkreiP :=
  seqL [.ins (.addc 12 10 f), .st 12 x]

/-- Advance `(v, a)` (cells `7`, `9`) to the next point: `a += 1`; at `a = nP`, `a := 0`,
`v += 1`. -/
def sr2lkrgANx : Sr2lnkreiP :=
  seqL [.ins (.addc 9 9 1), .ieq 9 1 (seqL [.ins (.cst 9 0), .ins (.addc 7 7 1)]) .skip]

/-- The record of point `u` (cell `6`), `u = v·nP + a`. -/
def sr2lkrgABody : Sr2lnkreiP :=
  seqL [.ins (.mulc 10 6 8), .ins (.add 10 10 4), sr2lkrgAW 2 0, sr2lkrgAW 3 1,
    sr2lkrgAC 7 2, sr2lkrgAC 9 3, sr2lkrgAC 13 4, sr2lkrgAC 13 5, sr2lkrgAC 13 6,
    sr2lkrgAC 13 7, sr2lkrgANx]

/-- **Program A.** -/
def sr2lkrgAP : Sr2lnkreiP :=
  seqL [.ins (.cst 13 0), .ins (.cst 7 0), .ins (.cst 9 0), .loop 6 0 sr2lkrgABody]

theorem sr2lkrgA_wf : sr2lkrgAP.Wf 14 := by
  simp [sr2lkrgAP, sr2lkrgABody, sr2lkrgAW, sr2lkrgAC, sr2lkrgANx, seqL, Wf, wr,
    Sr2lkriIns.offs, Sr2lkriIns.o]

/-! ## 2. Program B: positions, runs, donors -/

/-- `POS[v·nP + a] := t` for the sorted record `t` (cell `12`). -/
def sr2lkrgPosBody : Sr2lnkreiP :=
  seqL [.ins (.mulc 13 12 8), .ins (.add 13 13 4), .ins (.addc 16 13 2), .ld 14 16,
    .ins (.addc 16 13 3), .ld 15 16, .ins (.mul 14 14 1), .ins (.add 14 14 15),
    .ins (.add 14 14 5), .st 14 12]

/-- `GLO[t] := GLO[t − 1]` if record `t` has the key of record `t − 1`, else `t`. -/
def sr2lkrgGloBody : Sr2lnkreiP :=
  seqL [.ins (.mulc 13 12 8), .ins (.add 13 13 4), .ins (.add 17 6 12),
    .ieq 12 20 (.st 17 12)
      (seqL [.sub 18 13 22, .ld 14 13, .ld 15 18,
        .ieq 14 15
          (seqL [.ins (.addc 16 13 1), .ld 14 16, .ins (.addc 16 18 1), .ld 15 16,
            .ieq 14 15 (seqL [.sub 16 17 21, .ld 19 16, .st 17 19]) (.st 17 12)])
          (.st 17 12)])]

/-- `GHI[t] := m` at `t = m − 1`; else `GHI[t + 1]` if record `t` has the key of record `t + 1`,
else `t + 1` (`t = m − 1 − c`, cell `40`; `c` in cell `12`). -/
def sr2lkrgGhiBody : Sr2lnkreiP :=
  seqL [.sub 40 0 21, .sub 40 40 12, .ins (.mulc 13 40 8), .ins (.add 13 13 4),
    .ins (.add 17 7 40),
    .ieq 12 20 (.st 17 0)
      (seqL [.ins (.addc 18 13 8), .ld 14 13, .ld 15 18,
        .ieq 14 15
          (seqL [.ins (.addc 16 13 1), .ld 14 16, .ins (.addc 16 18 1), .ld 15 16,
            .ieq 14 15 (seqL [.ins (.addc 16 17 1), .ld 19 16, .st 17 19])
              (seqL [.ins (.addc 19 40 1), .st 17 19])])
          (seqL [.ins (.addc 19 40 1), .st 17 19])])]

/-- Write the edge `(v', j, v, a, 0)` at `EDG + 1 + 5·cnt`, `cnt += 1`. -/
def sr2lkrgWr : Sr2lnkreiP :=
  seqL [.ins (.mulc 39 23 5), .ins (.add 39 39 10), .ins (.addc 39 39 1), .st 39 24,
    .ins (.addc 39 39 1), .st 39 25, .ins (.addc 39 39 1), .st 39 37,
    .ins (.addc 39 39 1), .st 39 38, .ins (.addc 39 39 1), .st 39 20, .ins (.addc 23 23 1)]

/-- One sorted point `u = g0 + c` of the run (`c` in cell `34`). -/
def sr2lkrgRunBody : Sr2lnkreiP :=
  seqL [.ins (.add 35 31 34), .ins (.mulc 36 35 8), .ins (.add 36 36 4),
    .ins (.addc 16 36 2), .ld 37 16, .ins (.addc 16 36 3), .ld 38 16,
    .ieq 37 24 (.ieq 38 29 .skip sr2lkrgWr) sr2lkrgWr]

/-- An enabled donor `(v', j)`: its run. -/
def sr2lkrgDonor : Sr2lnkreiP :=
  seqL [.ins (.add 16 9 25), .ld 29 16, .ins (.mul 16 24 1), .ins (.add 16 16 29),
    .ins (.add 16 16 5), .ld 30 16, .ins (.add 16 6 30), .ld 31 16, .ins (.add 16 7 30),
    .ld 32 16, .sub 33 32 31, .loop 34 33 sr2lkrgRunBody]

/-- Slot `j` (cell `25`) of row `v'` (cell `24`). -/
def sr2lkrgJBody : Sr2lnkreiP :=
  seqL [.ins (.mul 26 24 3), .ins (.add 26 26 25), .ins (.add 26 26 8), .ld 27 26,
    .ins (.addc 26 26 1), .ld 28 26, .ite 27 28 sr2lkrgDonor .skip]

/-- **Program B.** -/
def sr2lkrgBP : Sr2lnkreiP :=
  seqL [.ins (.cst 20 0), .ins (.cst 21 1), .ins (.cst 22 8), .ins (.cst 23 0),
    .loop 12 0 sr2lkrgPosBody, .loop 12 0 sr2lkrgGloBody, .loop 12 0 sr2lkrgGhiBody,
    .ite 20 3 (.loop 24 2 (.loop 25 3 sr2lkrgJBody)) .skip, .st 10 23]

theorem sr2lkrgB_wf : sr2lkrgBP.Wf 41 := by
  simp [sr2lkrgBP, sr2lkrgPosBody, sr2lkrgGloBody, sr2lkrgGhiBody, sr2lkrgWr, sr2lkrgRunBody,
    sr2lkrgDonor, sr2lkrgJBody, seqL, Wf, wr, Sr2lkriIns.offs, Sr2lkriIns.o]

/-! ## 3. The writer -/

/-- The top procedure of the writer (procedures `A, sort, B` at `iA, iA+1, iA+2`). -/
def sr2lkrgTop (iA : ℕ) : Stmt :=
  .set 9 (v 0 *' v 2) ;;
  .call iA [v 9, v 2, v 3, v 4, v 8, v 8 +' k 19 *' v 9] 10 ;;
  .call (iA + 1) [v 9, k 8, v 8, v 8 +' k 8 *' v 9] 10 ;;
  .call (iA + 2) [v 9, v 2, v 0, v 1, v 8, v 8 +' k 16 *' v 9, v 8 +' k 17 *' v 9,
    v 8 +' k 18 *' v 9, v 5, v 6, v 7, v 8 +' k 19 *' v 9] 0

/-- **The writer's code** at base `b`. -/
def sr2lkrgWCode (b : ℕ) : List Stmt :=
  [sr2lkrgTop (b + 1),
    sr2lnkrtEdBw 6 5 6 (b + 4) (b + 5) (b + 6) 13 sr2lkrgAP,
    APSPResearch.Frontier.h2q3sSortBody,
    sr2lnkrtEdBw 12 11 12 (b + 4) (b + 5) (b + 6) 23 sr2lkrgBP,
    srDivNatBody, paPow2Body, srLog2Body]

/-! ## 4. The etup pass -/

/-- The round, args `[q, EDG, e0, e1]`. -/
def sr2lkrgEtRound (iE : ℕ) : Stmt :=
  .set 4 (v 1 +' k 1 +' k 5 *' v 0) ;;
  .call iE [M (v 4), M (v 4 +' k 1), M (v 4 +' k 2), M (v 4 +' k 3), v 2, v 3] 5 ;;
  .store (v 4 +' k 4) (v 5) ;;
  .set 0 (k 0)

/-- **The etup pass's code** at base `b`, callback at `iE`. -/
def sr2lkrgEtCode (b iE : ℕ) : List Stmt :=
  [sr2lkreLoop 4 0 5 (b + 1) [v 4, v 1, v 2, v 3], sr2lkrgEtRound iE]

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
# Shared-rows 2.8532298: kind RAM library, the group edge writer, the etup pass (`ModSr2LayKindRamLibGrpE`)

Prefix `sr2lkrg`. **`sr2lkrgEt_goal : Sr2lkrgEtGoal`**: the code `sr2lkrgEtCode` meets
`Sr2lkrgEtSpec` with `C = 100`. It is a call loop (`sr2lkreLoop_meets`) over the edge records. The
round `sr2lkrgEtRound iE` (`sr2lkrgEt_round`) calls the callback on the record's words 0..3 and
stores the result in word 4. The memory after `c` rounds is `sr2lkrgEtM … c` below `CB`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-! ## 1. The round -/

set_option maxHeartbeats 4000000 in
/-- **One round**: the callback on the words of record `q`, then the store. -/
theorem sr2lkrgEt_round {lim : Limits} {P : Program} {p iE d : ℕ}
    (hp : P[p]? = some (sr2lkrgEtRound iE)) (hd : d < lim.depth) {μ : ℕ → ℤ} {q EDG : ℕ}
    {e0 e1 : ℤ} {Te : ℕ} {R : ℤ → (ℕ → ℤ) → Prop}
    (hS : EDG + 1 + 5 * q + 4 < lim.space) (hw : (lim.space : ℤ) + 1 ≤ lim.word)
    (hcb : Meets lim P iE (d + 1)
      [μ (EDG + 1 + 5 * q), μ (EDG + 1 + 5 * q + 1), μ (EDG + 1 + 5 * q + 2),
        μ (EDG + 1 + 5 * q + 3), e0, e1] μ Te R) :
    Meets lim P p d [(q : ℤ), (EDG : ℤ), e0, e1] μ (Te + 80) fun _ μ'' =>
      ∃ r μ', R r μ' ∧ μ'' = Function.update μ' (EDG + 1 + 5 * q + 4) r := by
  refine Meets.of_body hp ?_
  unfold sr2lkrgEtRound
  have hsw0 : (0 : ℤ) ≤ lim.space := Nat.cast_nonneg _
  have hS' : ((EDG + 1 + 5 * q + 4 : ℕ) : ℤ) < lim.space := by exact_mod_cast hS
  push_cast at hS'
  have ha : ∀ i : ℕ, i ≤ 4 → ((EDG : ℤ) + 1 + 5 * (q : ℤ) + i).toNat = EDG + 1 + 5 * q + i :=
    fun i _ => by
      rw [show ((EDG : ℤ) + 1 + 5 * q + i) = ((EDG + 1 + 5 * q + i : ℕ) : ℤ) by push_cast; ring]
      exact Int.toNat_natCast _
  refine Ends.seq 12 (Te + 68) (Ends.set ?_ (by simp only [Expr.cost]; omega) ?_) (by omega)
  · simp [Expr.Safe, Expr.val, frame, Op.eval, abs_le]
    omega
  refine Ends.seq (Te + 40) 28 (Ends.callLast hcb (fun r μ' hR => ?_) ?_ hd
    (by simp only [List.map, Expr.cost, List.sum_cons, List.sum_nil]; omega)) (by omega)
  · refine Ends.seq 12 16 (Ends.store ?_ ?_ ?_ (by simp only [Expr.cost]; omega) ?_) (by omega)
    · simp [Expr.Safe, Expr.val, frame, Op.eval, abs_le]; omega
    · simp [Expr.Safe]
    · simp [Expr.val, frame, Op.eval, Limits.Addr]; omega
    refine Ends.setLast ⟨r, μ', hR, ?_⟩ (by simp [Expr.Safe]; omega)
      (by simp only [Expr.cost]; omega)
    have e4 := ha 4 le_rfl
    simp [Expr.val, frame, Op.eval]
    rfl
  · refine ⟨?_, ?_⟩
    · intro e he
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [Expr.Safe, Expr.val, frame, Op.eval, abs_le, Limits.Addr] <;> omega
    · have e0' := ha 0 (by omega); have e1' := ha 1 (by omega); have e2' := ha 2 (by omega)
      have e3' := ha 3 (by omega)
      simp only [Nat.cast_zero, add_zero] at e0'
      simp [Expr.val, frame, Op.eval]
      push_cast at e1' e2' e3' ⊢
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [e0']
      · rw [e1']
      · rw [e2']
      · rw [e3']

/-! ## 2. The memory after `c` rounds -/

/-- The memory after `c` rounds: word 4 of records `q < c` set to `f q`. -/
def sr2lkrgEtM (μ : ℕ → ℤ) (EDG : ℕ) (f : ℕ → ℤ) : ℕ → ℕ → ℤ
  | 0 => μ
  | c + 1 => Function.update (sr2lkrgEtM μ EDG f c) (EDG + 1 + 5 * c + 4) (f c)

theorem sr2lkrgEtM_off {μ : ℕ → ℤ} {EDG : ℕ} {f : ℕ → ℤ} :
    ∀ (c a : ℕ), (∀ q < c, a ≠ EDG + 1 + 5 * q + 4) → sr2lkrgEtM μ EDG f c a = μ a
  | 0, _, _ => rfl
  | c + 1, a, h => by
    rw [sr2lkrgEtM, Function.update_of_ne (h c (by omega))]
    exact sr2lkrgEtM_off c a fun q hq => h q (by omega)

theorem sr2lkrgEtM_on {μ : ℕ → ℤ} {EDG : ℕ} {f : ℕ → ℤ} :
    ∀ (c q : ℕ), q < c → sr2lkrgEtM μ EDG f c (EDG + 1 + 5 * q + 4) = f q
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | c + 1, q, h => by
    rw [sr2lkrgEtM]
    by_cases e : q = c
    · subst e; simp
    · rw [Function.update_of_ne (by omega)]; exact sr2lkrgEtM_on c q (by omega)

/-! ## 3. The pass -/

set_option maxHeartbeats 4000000 in
/-- **The etup pass meets its contract** (`C = 100`). -/
theorem sr2lkrgEt_goal : Sr2lkrgEtGoal := by
  refine ⟨sr2lkrgEtCode, 100, ?_⟩
  intro P b iE hc lim dp numR numJ nP EL μ EDG CB e0 e1 etup Te hS hd hrec hcb hCB hCBs hw
  have hp0 : P[b]? = some (sr2lkreLoop 4 0 5 (b + 1) [v 4, v 1, v 2, v 3]) := by
    simpa [sr2lkrgEtCode] using hc 0 (by simp [sr2lkrgEtCode])
  have hp1 : P[b + 1]? = some (sr2lkrgEtRound iE) := by
    simpa [sr2lkrgEtCode] using hc 1 (by simp [sr2lkrgEtCode])
  set n := EL.length with hn
  let f : ℕ → ℤ := fun q => ((EL[q]?).map fun x => (etup x : ℤ)).getD 0
  have hf : ∀ q (hq : q < n), f q = (etup EL[q] : ℤ) := fun q hq => by
    simp [f, List.getElem?_eq_getElem hq]
  have hW4 : ∀ c ≤ n, ∀ a, ¬ Sr2lkrgW4 EDG n a → sr2lkrgEtM μ EDG f c a = μ a := by
    intro c hcn a ha
    exact sr2lkrgEtM_off c a fun q hq e => ha ⟨q, by omega, e⟩
  have hspw : (0 : ℤ) ≤ lim.space := Nat.cast_nonneg _
  let Inv : ℕ → ℤ → (ℕ → ℤ) → Prop := fun c _ μc => ∀ a < CB, μc a = sr2lkrgEtM μ EDG f c a
  have hL := sr2lkreLoop_meets (lim := lim) (d := dp) hp0 (vals := [(n : ℤ), (EDG : ℤ), e0, e1])
    (μ := μ) (n := n) (by norm_num) (by norm_num) (by norm_num) (by simp [frame]) Inv
    (fun c _ => [(c : ℤ), (EDG : ℤ), e0, e1]) (fun _ => Te + 80)
    (fun c acc μ' _ _ => by
      refine ⟨?_, ?_⟩
      · intro e he
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
        rcases he with rfl | rfl | rfl | rfl <;> simp [Expr.Safe]
      · simp [sr2lkreLoopL, frame, Expr.val])
    (fun a _ => rfl)
    (fun c hc acc μc hI => by
      obtain ⟨τ, r0, r1, r2, r3, -⟩ := hrec c hc
      have hlt : EDG + 1 + 5 * c + 4 < CB := by omega
      have hcell : ∀ i < 4, μc (EDG + 1 + 5 * c + i) = μ (EDG + 1 + 5 * c + i) := by
        intro i hi
        rw [hI _ (by omega), hW4 c hc.le _ ?_]
        rintro ⟨q, hq, e⟩
        omega
      have hagree : ∀ a < CB, ¬ Sr2lkrgW4 EDG n a → μc a = μ a := fun a ha hw4 => by
        rw [hI a ha, hW4 c hc.le a hw4]
      have hcb' := hcb μc hagree EL[c] (List.getElem_mem hc)
      have e0' := hcell 0 (by norm_num)
      have e1' := hcell 1 (by norm_num)
      have e2' := hcell 2 (by norm_num)
      have e3' := hcell 3 (by norm_num)
      simp only [Nat.add_zero] at e0'
      rw [← r0, ← r1, ← r2, ← r3, ← e0', ← e1', ← e2', ← e3'] at hcb'
      refine (sr2lkrgEt_round hp1 (by omega) (by omega) hw hcb').mono le_rfl ?_
      rintro - μ'' ⟨r, μ', ⟨hr, hk⟩, rfl⟩ a ha
      rw [sr2lkrgEtM]
      by_cases e : a = EDG + 1 + 5 * c + 4
      · subst e; rw [Function.update_self, Function.update_self, hr, hf c hc]
      · rw [Function.update_of_ne e, Function.update_of_ne e, hk a ha, hI a ha])
    (by omega) (by
      have : (n : ℤ) ≤ lim.space := by exact_mod_cast (show n ≤ lim.space by omega)
      omega)
    (T := 100 * (n * (Te + 1) + 1)) (by
      simp only [List.map, Expr.cost, List.sum_cons, List.sum_nil, Finset.sum_const,
        Finset.card_range, smul_eq_mul]
      nlinarith)
  refine hL.mono le_rfl fun _ μ' hI => ⟨fun q hq => ?_, fun a ha hw4 => ?_⟩
  · obtain ⟨τ, r0, r1, r2, r3, -⟩ := hrec q hq
    have hcell : ∀ i < 4, μ' (EDG + 1 + 5 * q + i) = μ (EDG + 1 + 5 * q + i) := by
      intro i hi
      rw [hI _ (by omega), hW4 n le_rfl _ ?_]
      rintro ⟨q', hq', e⟩
      omega
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · have := hcell 0 (by norm_num); simp only [Nat.add_zero] at this; rw [this, r0]
    · rw [hcell 1 (by norm_num), r1]
    · rw [hcell 2 (by norm_num), r2]
    · rw [hcell 3 (by norm_num), r3]
    · rw [hI _ (by omega), sr2lkrgEtM_on n q hq, hf q hq]
  · rw [hI a ha, hW4 n le_rfl a hw4]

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
# Shared-rows 2.8532298: the group edge writer, program B, context and the POS scan (`ModSr2LayKindRamLibGrpWB1`)

Prefix `sr2lkrgWB`. Program B (`sr2lkrgBP`, ModSr2LayKindRamLibGrpPr) at block level, generic in
the sorted records: record `t < m` at `REC + 8t` has key words `kb t, kr t` and point words
`kv t, ka t` (`Sr2lkrgWBR`). The addresses are bundled in `Sr2lkrgWBA`, the layout in
`Sr2lkrgWBL`, the static block cells (`0 … 10, 20, 21, 22`) in `Sr2lkrgWBS`.

This file: small helpers and the POS scan `sr2lkrgPosBody`: after it,
`POS[kv s·nP + ka s] = s` for every `s < m` (`sr2lkrgWB_posLoop`).
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset Sr2lnkreiP

/-! ## 1. Context -/

/-- The addresses and sizes of program B (`PB` is the block). -/
structure Sr2lkrgWBA where
  m : ℕ
  nP : ℕ
  numR : ℕ
  numJ : ℕ
  REC : ℕ
  POS : ℕ
  GLO : ℕ
  GHI : ℕ
  LOFF : ℕ
  POOL : ℕ
  EDG : ℕ
  NE : ℕ
  PB : ℕ

/-- The static block cells of program B. -/
structure Sr2lkrgWBS (A : Sr2lkrgWBA) (bc : ℕ → ℤ) : Prop where
  s0 : bc 0 = A.m
  s1 : bc 1 = A.nP
  s2 : bc 2 = A.numR
  s3 : bc 3 = A.numJ
  s4 : bc 4 = A.REC
  s5 : bc 5 = A.POS
  s6 : bc 6 = A.GLO
  s7 : bc 7 = A.GHI
  s8 : bc 8 = A.LOFF
  s9 : bc 9 = A.POOL
  s10 : bc 10 = A.EDG
  s20 : bc 20 = 0
  s21 : bc 21 = 1
  s22 : bc 22 = 8

/-- The static cells. -/
def Sr2lkrgWBSt (x : ℕ) : Prop := x ≤ 10 ∨ (20 ≤ x ∧ x ≤ 22)

theorem Sr2lkrgWBS.mv {A : Sr2lkrgWBA} {bc bc' : ℕ → ℤ} (h : Sr2lkrgWBS A bc)
    (hk : ∀ x, Sr2lkrgWBSt x → bc' x = bc x) : Sr2lkrgWBS A bc' := by
  obtain ⟨s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s20, s21, s22⟩ := h
  have k : ∀ x, x ≤ 10 ∨ (20 ≤ x ∧ x ≤ 22) → bc' x = bc x := hk
  exact ⟨by rw [k 0 (by omega), s0], by rw [k 1 (by omega), s1], by rw [k 2 (by omega), s2],
    by rw [k 3 (by omega), s3], by rw [k 4 (by omega), s4], by rw [k 5 (by omega), s5],
    by rw [k 6 (by omega), s6], by rw [k 7 (by omega), s7], by rw [k 8 (by omega), s8],
    by rw [k 9 (by omega), s9], by rw [k 10 (by omega), s10], by rw [k 20 (by omega), s20],
    by rw [k 21 (by omega), s21], by rw [k 22 (by omega), s22]⟩

/-- The layout of program B. -/
structure Sr2lkrgWBL (lim : Limits) (A : Sr2lkrgWBA) : Prop where
  mm : A.m = A.numR * A.nP
  i1 : A.LOFF + A.numR * A.numJ + 1 ≤ A.EDG
  i2 : A.POOL + A.numJ ≤ A.EDG
  i3 : A.EDG + 1 + 5 * A.NE ≤ A.REC
  r1 : A.REC + 8 * A.m ≤ A.POS
  r2 : A.POS + A.m ≤ A.GLO
  r3 : A.GLO + A.m ≤ A.GHI
  r4 : A.GHI + A.m ≤ A.PB
  r5 : A.PB + 41 ≤ lim.space
  sw : (lim.space : ℤ) + 1 ≤ lim.word

/-- The sorted records at `REC`: key `(kb, kr)`, point `(kv, ka)`. -/
structure Sr2lkrgWBR (A : Sr2lkrgWBA) (kb kr kv ka : ℕ → ℕ) (μ : ℕ → ℤ) : Prop where
  w0 : ∀ t < A.m, μ (A.REC + 8 * t) = kb t
  w1 : ∀ t < A.m, μ (A.REC + 8 * t + 1) = kr t
  w2 : ∀ t < A.m, μ (A.REC + 8 * t + 2) = kv t
  w3 : ∀ t < A.m, μ (A.REC + 8 * t + 3) = ka t
  bv : ∀ t < A.m, kv t < A.numR
  ba : ∀ t < A.m, ka t < A.nP
  inj : ∀ s < A.m, ∀ t < A.m, kv s = kv t → ka s = ka t → s = t

/-- The key of sorted record `t`. -/
def sr2lkrgWBk (kb kr : ℕ → ℕ) (t : ℕ) : ℕ ×ₗ ℕ := toLex (kb t, kr t)

theorem sr2lkrgWB_k_eq {kb kr : ℕ → ℕ} {s t : ℕ} :
    sr2lkrgWBk kb kr s = sr2lkrgWBk kb kr t ↔ kb s = kb t ∧ kr s = kr t := by
  unfold sr2lkrgWBk
  constructor
  · intro h; have := toLex.injective h; simp only [Prod.mk.injEq] at this; exact this
  · rintro ⟨h1, h2⟩; rw [h1, h2]

/-! ## 2. Safety helpers -/

theorem sr2lkrgWB_okAdd {W : ℤ} {a b : ℕ} (h : ((a + b : ℕ) : ℤ) ≤ W) :
    |(a : ℤ) + (b : ℤ)| ≤ W := by
  rw [abs_of_nonneg (by positivity)]; push_cast at h; exact h

theorem sr2lkrgWB_okAddc {W : ℤ} {a c : ℕ} (h : ((a + c : ℕ) : ℤ) ≤ W) :
    ((c : ℕ) : ℤ) ≤ W ∧ |(a : ℤ) + ((c : ℕ) : ℤ)| ≤ W := by
  refine ⟨le_trans (by push_cast; omega) h, ?_⟩
  rw [abs_of_nonneg (by positivity)]; push_cast at h; exact h

theorem sr2lkrgWB_okMulc {W : ℤ} {a c : ℕ} (h : ((a * c : ℕ) : ℤ) ≤ W) (hc : ((c : ℕ) : ℤ) ≤ W) :
    ((c : ℕ) : ℤ) ≤ W ∧ |(a : ℤ) * ((c : ℕ) : ℤ)| ≤ W := by
  refine ⟨hc, ?_⟩
  rw [abs_of_nonneg (by positivity)]; push_cast at h; exact h

theorem sr2lkrgWB_okMul {W : ℤ} {a b : ℕ} (h : ((a * b : ℕ) : ℤ) ≤ W) :
    |(a : ℤ) * (b : ℤ)| ≤ W := by
  rw [abs_of_nonneg (by positivity)]; push_cast at h; exact h

/-- The point index is below `m`. -/
theorem sr2lkrgWB_ix_lt {A : Sr2lkrgWBA} (mm : A.m = A.numR * A.nP) {v a : ℕ} (hv : v < A.numR)
    (ha : a < A.nP) : v * A.nP + a < A.m := by
  rw [mm]; nlinarith

theorem sr2lkrgWB_ix_inj {n v a v' a' : ℕ} (ha : a < n) (ha' : a' < n)
    (h : v * n + a = v' * n + a') : v = v' ∧ a = a' := by
  have hn : 0 < n := by omega
  have e1 : (v * n + a) / n = v := by
    rw [show v * n + a = a + n * v by ring, Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt ha,
      zero_add]
  have e2 : (v' * n + a') / n = v' := by
    rw [show v' * n + a' = a' + n * v' by ring, Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt ha',
      zero_add]
  have hv : v = v' := by rw [← e1, ← e2, h]
  subst hv
  exact ⟨rfl, by omega⟩

/-- The static cells after a step that writes none of them, and a counter write. -/
theorem sr2lkrgWB_fin {A : Sr2lkrgWBA} {μ μ' bc out : ℕ → ℤ} {c : ℕ} {val : ℤ}
    (hS : Sr2lkrgWBS A (fun x => μ (A.PB + x))) (h : Sr2lnkrtEdVw A.PB 41 μ' bc out)
    (hc : ¬ Sr2lkrgWBSt c) (hk : ∀ x, Sr2lkrgWBSt x → bc x = μ (A.PB + x)) :
    Sr2lkrgWBS A (fun x => Function.update μ' (A.PB + c) val (A.PB + x)) :=
  hS.mv fun x hx => by
    have hx' : x ≤ 10 ∨ (20 ≤ x ∧ x ≤ 22) := hx
    have hne : x ≠ c := fun e => hc (e ▸ hx)
    show Function.update μ' (A.PB + c) val (A.PB + x) = μ (A.PB + x)
    rw [Function.update_of_ne (by omega), h.1 x (by omega), hk x hx]

/-! ## 3. The POS scan -/

/-- The invariant of the POS scan before record `t`. -/
structure Sr2lkrgWBP (A : Sr2lkrgWBA) (kv ka : ℕ → ℕ) (μ₀ : ℕ → ℤ) (t : ℕ) (μ : ℕ → ℤ) :
    Prop where
  s : Sr2lkrgWBS A (fun x => μ (A.PB + x))
  c12 : μ (A.PB + 12) = t
  out : ∀ a, (a < A.PB ∨ A.PB + 41 ≤ a) → (a < A.POS ∨ A.POS + A.m ≤ a) → μ a = μ₀ a
  pos : ∀ s < t, μ (A.POS + (kv s * A.nP + ka s)) = s

/-- After record `t`, before the counter increment. -/
def sr2lkrgWBPQ (A : Sr2lkrgWBA) (kv ka : ℕ → ℕ) (μ₀ : ℕ → ℤ) (t : ℕ) (μ : ℕ → ℤ) : Prop :=
  Sr2lkrgWBP A kv ka μ₀ (t + 1) (Function.update μ (A.PB + 12) ((t : ℤ) + 1))

theorem sr2lkrgWB_posT (PB : ℕ) (μ : ℕ → ℤ) : sr2lnkreiT PB sr2lkrgPosBody μ ≤ 200 := by
  simp only [sr2lkrgPosBody, seqL, sr2lnkreiT, Sr2lkriIns.T]; omega

section Pos

variable {lim : Limits} {A : Sr2lkrgWBA} {kb kr kv ka : ℕ → ℕ} {μ₀ : ℕ → ℤ}

set_option maxHeartbeats 4000000 in
/-- **One record of the POS scan.** -/
theorem sr2lkrgWB_posStep (H : Sr2lkrgWBL lim A) (R : Sr2lkrgWBR A kb kr kv ka μ₀) {t : ℕ}
    (ht : t < A.m) {μ : ℕ → ℤ} (hI : Sr2lkrgWBP A kv ka μ₀ t μ) :
    sr2lnkreiOk lim.word lim.space A.PB 41 sr2lkrgPosBody μ ∧
      sr2lkrgWBPQ A kv ka μ₀ t (sr2lnkreiRun A.PB sr2lkrgPosBody μ) := by
  obtain ⟨hS, c12, hout, hpos⟩ := hI
  have hS' := hS
  obtain ⟨s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s20, s21, s22⟩ := hS'
  have mm := H.mm; have r1 := H.r1; have r2 := H.r2; have r3 := H.r3; have r4 := H.r4
  have r5 := H.r5; have sw := H.sw
  have hNW : ∀ x : ℕ, x ≤ lim.space → ((x : ℕ) : ℤ) ≤ lim.word := fun x hx => by
    have : (x : ℤ) ≤ lim.space := by exact_mod_cast hx
    linarith
  have hv := R.bv t ht; have ha := R.ba t ht
  have hix := sr2lkrgWB_ix_lt mm hv ha
  have hvn : kv t * A.nP ≤ A.m := by omega
  have h0 : Sr2lnkrtEdVw A.PB 41 μ (fun x => μ (A.PB + x)) μ := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  unfold sr2lkrgPosBody
  refine sr2lnkrtEdVw_insA h0 (.mulc 13 12 8) (by simp [Sr2lkriIns.offs]) ?_
    fun μ1 bc1 h1 e1 k1 => ?_
  · simp only [Sr2lkriIns.Ok, c12]
    exact sr2lkrgWB_okMulc (hNW _ (by omega)) (hNW 8 (by omega))
  simp only [Sr2lkriIns.o, Sr2lkriIns.val, c12] at e1 k1
  refine sr2lnkrtEdVw_insA h1 (.add 13 13 4) (by simp [Sr2lkriIns.offs]) ?_
    fun μ2 bc2 h2 e2 k2 => ?_
  · simp only [Sr2lkriIns.Ok, e1, k1 4 (by norm_num), s4]
    have := hNW (t * 8 + A.REC) (by omega); push_cast at this ⊢; rw [abs_of_nonneg (by positivity)]
    exact this
  simp only [Sr2lkriIns.o, Sr2lkriIns.val, e1, k1 4 (by norm_num), s4] at e2 k2
  have b13 : bc2 13 = ((A.REC + 8 * t : ℕ) : ℤ) := by rw [e2]; push_cast; ring
  have kA : ∀ x, x ≠ 13 → bc2 x = μ (A.PB + x) := fun x h => by rw [k2 x h, k1 x h]
  refine sr2lnkrtEdVw_insA h2 (.addc 16 13 2) (by simp [Sr2lkriIns.offs]) ?_
    fun μ3 bc3 h3 e3 k3 => ?_
  · simp only [Sr2lkriIns.Ok, b13]; exact sr2lkrgWB_okAddc (hNW _ (by omega))
  simp only [Sr2lkriIns.o, Sr2lkriIns.val, b13] at e3 k3
  refine sr2lnkrtEdVw_ldA h3 14 16 (by norm_num) (by norm_num) (A.REC + 8 * t + 2)
    (by rw [e3]; push_cast; ring) (Or.inl (by omega)) (by omega) fun μ4 bc4 h4 e4 k4 => ?_
  rw [hout _ (Or.inl (by omega)) (Or.inl (by omega)), R.w2 t ht] at e4
  refine sr2lnkrtEdVw_insA h4 (.addc 16 13 3) (by simp [Sr2lkriIns.offs]) ?_
    fun μ5 bc5 h5 e5 k5 => ?_
  · simp only [Sr2lkriIns.Ok, k4 13 (by norm_num), k3 13 (by norm_num), b13]
    exact sr2lkrgWB_okAddc (hNW _ (by omega))
  simp only [Sr2lkriIns.o, Sr2lkriIns.val, k4 13 (by norm_num), k3 13 (by norm_num), b13] at e5 k5
  refine sr2lnkrtEdVw_ldA h5 15 16 (by norm_num) (by norm_num) (A.REC + 8 * t + 3)
    (by rw [e5]; push_cast; ring) (Or.inl (by omega)) (by omega) fun μ6 bc6 h6 e6 k6 => ?_
  rw [hout _ (Or.inl (by omega)) (Or.inl (by omega)), R.w3 t ht] at e6
  have b14 : bc6 14 = kv t := by rw [k6 14 (by norm_num), k5 14 (by norm_num), e4]
  have b1 : bc6 1 = A.nP := by
    rw [k6 1 (by norm_num), k5 1 (by norm_num), k4 1 (by norm_num), k3 1 (by norm_num),
      kA 1 (by norm_num), s1]
  refine sr2lnkrtEdVw_insA h6 (.mul 14 14 1) (by simp [Sr2lkriIns.offs]) ?_
    fun μ7 bc7 h7 e7 k7 => ?_
  · simp only [Sr2lkriIns.Ok, b14, b1]; exact sr2lkrgWB_okMul (hNW _ (by omega))
  simp only [Sr2lkriIns.o, Sr2lkriIns.val, b14, b1] at e7 k7
  refine sr2lnkrtEdVw_insA h7 (.add 14 14 15) (by simp [Sr2lkriIns.offs]) ?_
    fun μ8 bc8 h8 e8 k8 => ?_
  · simp only [Sr2lkriIns.Ok, e7, k7 15 (by norm_num), e6]
    have := hNW (kv t * A.nP + ka t) (by omega); push_cast at this ⊢
    rw [abs_of_nonneg (by positivity)]; exact this
  simp only [Sr2lkriIns.o, Sr2lkriIns.val, e7, k7 15 (by norm_num), e6] at e8 k8
  have b5 : bc8 5 = A.POS := by
    rw [k8 5 (by norm_num), k7 5 (by norm_num), k6 5 (by norm_num), k5 5 (by norm_num),
      k4 5 (by norm_num), k3 5 (by norm_num), kA 5 (by norm_num), s5]
  refine sr2lnkrtEdVw_insA h8 (.add 14 14 5) (by simp [Sr2lkriIns.offs]) ?_
    fun μ9 bc9 h9 e9 k9 => ?_
  · simp only [Sr2lkriIns.Ok, e8, b5]
    have := hNW (kv t * A.nP + ka t + A.POS) (by omega); push_cast at this ⊢
    rw [abs_of_nonneg (by positivity)]; exact this
  simp only [Sr2lkriIns.o, Sr2lkriIns.val, e8, b5] at e9 k9
  have b12 : bc9 12 = t := by
    rw [k9 12 (by norm_num), k8 12 (by norm_num), k7 12 (by norm_num), k6 12 (by norm_num),
      k5 12 (by norm_num), k4 12 (by norm_num), k3 12 (by norm_num), kA 12 (by norm_num), c12]
  refine sr2lnkrtEdVw_stA h9 14 12 (by norm_num) (by norm_num)
    (A.POS + (kv t * A.nP + ka t)) (by rw [e9]; push_cast; ring) (Or.inl (by omega))
    (by omega) fun μ10 h10 => ?_
  refine sr2lnkrtEdVw_nil ?_
  rw [b12] at h10
  have kz : ∀ x, Sr2lkrgWBSt x → bc9 x = μ (A.PB + x) := fun x hx => by
    have hx' : x ≤ 10 ∨ (20 ≤ x ∧ x ≤ 22) := hx
    rw [k9 x (by omega), k8 x (by omega), k7 x (by omega), k6 x (by omega), k5 x (by omega),
      k4 x (by omega), k3 x (by omega), kA x (by omega)]
  refine ⟨sr2lkrgWB_fin hS h10 (by unfold Sr2lkrgWBSt; omega) kz, by simp, fun a ha hb => ?_,
    fun s hs => ?_⟩
  · rw [Function.update_of_ne (by omega), h10.2 a ha, Function.update_of_ne (by omega)]
    exact hout a ha hb
  · have hsm : s < A.m := by omega
    have hsx := sr2lkrgWB_ix_lt mm (R.bv s hsm) (R.ba s hsm)
    rw [Function.update_of_ne (by omega), h10.2 _ (Or.inl (by omega))]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hs with hs | rfl
    · rw [Function.update_of_ne, hpos s hs]
      intro e
      have e' : kv s * A.nP + ka s = kv t * A.nP + ka t := by omega
      obtain ⟨i1, i2⟩ := sr2lkrgWB_ix_inj (R.ba s hsm) ha e'
      have := R.inj s hsm t ht i1 i2
      omega
    · simp

/-- The start of a loop with counter `c` (not static) on a memory with the static cells. -/
theorem sr2lkrgWB_start {A : Sr2lkrgWBA} {μ : ℕ → ℤ} {c : ℕ} (hS : Sr2lkrgWBS A (fun x => μ (A.PB + x)))
    (hc' : ¬ Sr2lkrgWBSt c) :
    Sr2lkrgWBS A (fun x => Function.update μ (A.PB + c) 0 (A.PB + x)) :=
  sr2lkrgWB_fin (out := μ) hS ⟨fun _ _ => rfl, fun _ _ => rfl⟩ hc' fun _ _ => rfl

/-- **The POS scan.** -/
theorem sr2lkrgWB_posLoop (H : Sr2lkrgWBL lim A) (R : Sr2lkrgWBR A kb kr kv ka μ₀) {μ : ℕ → ℤ}
    (hS : Sr2lkrgWBS A (fun x => μ (A.PB + x)))
    (hout : ∀ a, (a < A.PB ∨ A.PB + 41 ≤ a) → μ a = μ₀ a) :
    sr2lnkreiOk lim.word lim.space A.PB 41 (.loop 12 0 sr2lkrgPosBody) μ ∧
      Sr2lkrgWBP A kv ka μ₀ A.m (sr2lnkreiRun A.PB (.loop 12 0 sr2lkrgPosBody) μ) ∧
      sr2lnkreiT A.PB (.loop 12 0 sr2lkrgPosBody) μ ≤ 30 + 230 * A.m := by
  have r1 := H.r1; have r2 := H.r2; have r3 := H.r3; have r4 := H.r4; have r5 := H.r5
  have sw := H.sw
  have hW : ((A.m : ℕ) : ℤ) + 1 ≤ lim.word := by
    have : (A.m : ℤ) ≤ lim.space := by exact_mod_cast (by omega : A.m ≤ lim.space)
    linarith
  obtain ⟨lok, lI, lT⟩ := sr2lnkrtEdLp_run (S := lim.space) (D := 41) (K := 200)
    (fun t μ' => Sr2lkrgWBP A kv ka μ₀ t μ') hS.s0 hW
    ⟨sr2lkrgWB_start hS (by unfold Sr2lkrgWBSt; omega), by simp,
      fun a ha _ => by rw [Function.update_of_ne (by omega)]; exact hout a ha,
      fun s hs => absurd hs (by omega)⟩
    (fun t ht μ' hI => ⟨(sr2lkrgWB_posStep H R ht hI).1, sr2lkrgWB_posT A.PB μ',
      (sr2lkrgWB_posStep H R ht hI).2⟩)
  exact ⟨lok, lI, by omega⟩

end Pos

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
# Shared-rows 2.8532298: the group edge writer, program B, the GLO scan (`ModSr2LayKindRamLibGrpWB2`)

Prefix `sr2lkrgWB`. The forward scan `sr2lkrgGloBody`: after it, `GLO[t] = sr2lkrgGlo κ t` for
every `t < m`, with `κ = sr2lkrgWBk kb kr` (`sr2lkrgWB_gloLoop`).
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset Sr2lnkreiP

theorem Sr2lkrgWBR.mv {A : Sr2lkrgWBA} {kb kr kv ka : ℕ → ℕ} {μ μ' : ℕ → ℤ}
    (R : Sr2lkrgWBR A kb kr kv ka μ) (h : ∀ a, A.REC ≤ a → a < A.REC + 8 * A.m → μ' a = μ a) :
    Sr2lkrgWBR A kb kr kv ka μ' :=
  ⟨fun t ht => by rw [h _ (by omega) (by omega)]; exact R.w0 t ht,
    fun t ht => by rw [h _ (by omega) (by omega)]; exact R.w1 t ht,
    fun t ht => by rw [h _ (by omega) (by omega)]; exact R.w2 t ht,
    fun t ht => by rw [h _ (by omega) (by omega)]; exact R.w3 t ht, R.bv, R.ba, R.inj⟩

/-- The invariant of the GLO scan before record `t`. -/
structure Sr2lkrgWBG (A : Sr2lkrgWBA) (kb kr : ℕ → ℕ) (μ₀ : ℕ → ℤ) (t : ℕ) (μ : ℕ → ℤ) :
    Prop where
  s : Sr2lkrgWBS A (fun x => μ (A.PB + x))
  c12 : μ (A.PB + 12) = t
  out : ∀ a, (a < A.PB ∨ A.PB + 41 ≤ a) → (a < A.GLO ∨ A.GLO + A.m ≤ a) → μ a = μ₀ a
  glo : ∀ s < t, μ (A.GLO + s) = (sr2lkrgGlo (sr2lkrgWBk kb kr) s : ℤ)

/-- After record `t`, before the counter increment. -/
def sr2lkrgWBGQ (A : Sr2lkrgWBA) (kb kr : ℕ → ℕ) (μ₀ : ℕ → ℤ) (t : ℕ) (μ : ℕ → ℤ) : Prop :=
  Sr2lkrgWBG A kb kr μ₀ (t + 1) (Function.update μ (A.PB + 12) ((t : ℤ) + 1))

theorem sr2lkrgWB_gloT (PB : ℕ) (μ : ℕ → ℤ) : sr2lnkreiT PB sr2lkrgGloBody μ ≤ 400 := by
  simp only [sr2lkrgGloBody, seqL, sr2lnkreiT, Sr2lkriIns.T]; split_ifs <;> omega

section Glo

variable {lim : Limits} {A : Sr2lkrgWBA} {kb kr kv ka : ℕ → ℕ} {μ₀ : ℕ → ℤ}

/-- The end of a GLO round. -/
theorem sr2lkrgWB_gloFin (H : Sr2lkrgWBL lim A) {t : ℕ} (ht : t < A.m) {μ μ' bc : ℕ → ℤ}
    {val : ℤ} (hI : Sr2lkrgWBG A kb kr μ₀ t μ)
    (h : Sr2lnkrtEdVw A.PB 41 μ' bc (Function.update μ (A.GLO + t) val))
    (hk : ∀ x, (x < 13 ∨ 19 < x) → bc x = μ (A.PB + x))
    (hval : val = (sr2lkrgGlo (sr2lkrgWBk kb kr) t : ℤ)) :
    sr2lkrgWBGQ A kb kr μ₀ t μ' := by
  have r3 := H.r3; have r4 := H.r4
  refine ⟨sr2lkrgWB_fin hI.s h (by unfold Sr2lkrgWBSt; omega)
    (fun x hx => hk x (by unfold Sr2lkrgWBSt at hx; omega)), by simp, fun a ha hb => ?_,
    fun s hs => ?_⟩
  · rw [Function.update_of_ne (by omega), h.2 a ha, Function.update_of_ne (by omega)]
    exact hI.out a ha hb
  · rw [Function.update_of_ne (by omega), h.2 _ (Or.inl (by omega))]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hs with hs | rfl
    · rw [Function.update_of_ne (by omega)]; exact hI.glo s hs
    · rw [Function.update_self, hval]

set_option maxHeartbeats 4000000 in
/-- **One record of the GLO scan.** -/
theorem sr2lkrgWB_gloStep (H : Sr2lkrgWBL lim A) (R : Sr2lkrgWBR A kb kr kv ka μ₀) {t : ℕ}
    (ht : t < A.m) {μ : ℕ → ℤ} (hI : Sr2lkrgWBG A kb kr μ₀ t μ) :
    sr2lnkreiOk lim.word lim.space A.PB 41 sr2lkrgGloBody μ ∧
      sr2lkrgWBGQ A kb kr μ₀ t (sr2lnkreiRun A.PB sr2lkrgGloBody μ) := by
  have hI' := hI
  obtain ⟨hS, c12, hout, hglo⟩ := hI'
  have hS' := hS
  obtain ⟨s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s20, s21, s22⟩ := hS'
  have mm := H.mm; have r1 := H.r1; have r2 := H.r2; have r3 := H.r3; have r4 := H.r4
  have r5 := H.r5; have sw := H.sw
  have hNW : ∀ x : ℕ, x ≤ lim.space → ((x : ℕ) : ℤ) ≤ lim.word := fun x hx => by
    have : (x : ℤ) ≤ lim.space := by exact_mod_cast hx
    linarith
  have hrd : ∀ a, A.REC ≤ a → a < A.REC + 8 * A.m → μ a = μ₀ a := fun a h1 h2 =>
    hout a (Or.inl (by omega)) (Or.inl (by omega))
  have h0 : Sr2lnkrtEdVw A.PB 41 μ (fun x => μ (A.PB + x)) μ := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  unfold sr2lkrgGloBody
  refine sr2lnkrtEdVw_insA h0 (.mulc 13 12 8) (by simp [Sr2lkriIns.offs]) ?_
    fun μ1 bc1 h1 e1 k1 => ?_
  · simp only [Sr2lkriIns.Ok, c12]
    exact sr2lkrgWB_okMulc (hNW _ (by omega)) (hNW 8 (by omega))
  simp only [Sr2lkriIns.o, Sr2lkriIns.val, c12] at e1 k1
  refine sr2lnkrtEdVw_insA h1 (.add 13 13 4) (by simp [Sr2lkriIns.offs]) ?_
    fun μ2 bc2 h2 e2 k2 => ?_
  · simp only [Sr2lkriIns.Ok, e1, k1 4 (by norm_num), s4]
    have := hNW (t * 8 + A.REC) (by omega); push_cast at this ⊢; rw [abs_of_nonneg (by positivity)]
    exact this
  simp only [Sr2lkriIns.o, Sr2lkriIns.val, e1, k1 4 (by norm_num), s4] at e2 k2
  have b13 : bc2 13 = ((A.REC + 8 * t : ℕ) : ℤ) := by rw [e2]; push_cast; ring
  refine sr2lnkrtEdVw_insA h2 (.add 17 6 12) (by simp [Sr2lkriIns.offs]) ?_
    fun μ3 bc3 h3 e3 k3 => ?_
  · simp only [Sr2lkriIns.Ok, k2 6 (by norm_num), k1 6 (by norm_num), s6, k2 12 (by norm_num),
      k1 12 (by norm_num), c12]
    exact sr2lkrgWB_okAdd (hNW _ (by omega))
  simp only [Sr2lkriIns.o, Sr2lkriIns.val, k2 6 (by norm_num), k1 6 (by norm_num), s6,
    k2 12 (by norm_num), k1 12 (by norm_num), c12] at e3 k3
  have b17 : bc3 17 = ((A.GLO + t : ℕ) : ℤ) := by rw [e3]; push_cast; ring
  have b13' : bc3 13 = ((A.REC + 8 * t : ℕ) : ℤ) := by rw [k3 13 (by norm_num), b13]
  have kk3 : ∀ x, (x < 13 ∨ 19 < x) → bc3 x = μ (A.PB + x) := fun x hx => by
    rw [k3 x (by omega), k2 x (by omega), k1 x (by omega)]
  have b12 : bc3 12 = t := by rw [kk3 12 (by omega), c12]
  have b20 : bc3 20 = 0 := by rw [kk3 20 (by omega), s20]
  have hGo : A.GLO + t < A.PB := by omega
  -- the end of the round, after the store `GLO[t] := val`
  have fin : ∀ (bc' : ℕ → ℤ) μ' val, Sr2lnkrtEdVw A.PB 41 μ' bc' (Function.update μ (A.GLO + t) val) →
      (∀ x, (x < 13 ∨ 19 < x) → bc' x = bc3 x) →
      val = (sr2lkrgGlo (sr2lkrgWBk kb kr) t : ℤ) →
      sr2lnkreiOk lim.word lim.space A.PB 41 (seqL []) μ' ∧
        sr2lkrgWBGQ A kb kr μ₀ t (sr2lnkreiRun A.PB (seqL []) μ') :=
    fun bc' μ' val h' k' hv => sr2lnkrtEdVw_nil (sr2lkrgWB_gloFin H ht hI h'
      (fun x hx => by rw [k' x hx, kk3 x hx]) hv)
  refine sr2lnkrtEdVw_ieqC h3 (by norm_num) (by norm_num) (fun e => ?_) fun e => ?_
  · -- t = 0
    rw [b12, b20] at e
    have t0 : t = 0 := by exact_mod_cast e
    refine sr2lnkrtEdVw_stA h3 17 12 (by norm_num) (by norm_num) (A.GLO + t) b17
      (Or.inl hGo) (by omega) fun μ4 h4 => fin bc3 μ4 _ h4 (fun _ _ => rfl) ?_
    rw [b12, t0]; rfl
  rw [b12, b20] at e
  obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by have : (t : ℤ) ≠ 0 := e; omega⟩
  have hGlo : sr2lkrgGlo (sr2lkrgWBk kb kr) (t' + 1) =
      if sr2lkrgWBk kb kr (t' + 1) = sr2lkrgWBk kb kr t' then sr2lkrgGlo (sr2lkrgWBk kb kr) t'
      else t' + 1 := rfl
  refine sr2lnkrtEdVw_app _ _ _ ?_
  simp only [List.cons_append, List.nil_append]
  refine sr2lnkrtEdVw_subA h3 18 13 22 (by norm_num) (by norm_num) (by norm_num) ?_
    fun μ4 bc4 h4 e4 k4 => ?_
  · rw [b13', kk3 22 (by omega), s22]
    have := hNW (A.REC + 8 * (t' + 1)) (by omega)
    rw [abs_le]; push_cast at this ⊢; constructor <;> linarith
  rw [b13', kk3 22 (by omega), s22] at e4
  have b18 : bc4 18 = ((A.REC + 8 * t' : ℕ) : ℤ) := by rw [e4]; push_cast; ring
  refine sr2lnkrtEdVw_ldA h4 14 13 (by norm_num) (by norm_num) (A.REC + 8 * (t' + 1))
    (by rw [k4 13 (by norm_num), b13']) (Or.inl (by omega)) (by omega) fun μ5 bc5 h5 e5 k5 => ?_
  rw [hrd _ (by omega) (by omega), R.w0 _ ht] at e5
  refine sr2lnkrtEdVw_ldA h5 15 18 (by norm_num) (by norm_num) (A.REC + 8 * t')
    (by rw [k5 18 (by norm_num), b18]) (Or.inl (by omega)) (by omega) fun μ6 bc6 h6 e6 k6 => ?_
  rw [hrd _ (by omega) (by omega), R.w0 _ (by omega)] at e6
  have kk6 : ∀ x, (x < 13 ∨ 19 < x) → bc6 x = bc3 x := fun x hx => by
    rw [k6 x (by omega), k5 x (by omega), k4 x (by omega)]
  have b17' : bc6 17 = ((A.GLO + (t' + 1) : ℕ) : ℤ) := by
    rw [k6 17 (by norm_num), k5 17 (by norm_num), k4 17 (by norm_num), b17]
  have b6_12 : bc6 12 = ((t' + 1 : ℕ) : ℤ) := by rw [kk6 12 (by omega), b12]
  -- the store of `t` (a new key)
  have newk : ∀ (bc' : ℕ → ℤ) μ', Sr2lnkrtEdVw A.PB 41 μ' bc' μ →
      (∀ x, (x < 13 ∨ 19 < x) → bc' x = bc3 x) → bc' 17 = ((A.GLO + (t' + 1) : ℕ) : ℤ) →
      sr2lkrgWBk kb kr (t' + 1) ≠ sr2lkrgWBk kb kr t' →
      sr2lnkreiOk lim.word lim.space A.PB 41 (seqL [.st 17 12]) μ' ∧
        sr2lkrgWBGQ A kb kr μ₀ (t' + 1) (sr2lnkreiRun A.PB (seqL [.st 17 12]) μ') := by
    intro bc' μ' h' k' b' hne
    refine sr2lnkrtEdVw_stA h' 17 12 (by norm_num) (by norm_num) (A.GLO + (t' + 1)) b'
      (Or.inl hGo) (by omega) fun μ7 h7 => fin bc' μ7 _ h7 k' ?_
    rw [k' 12 (by omega), b12, hGlo]; simp only [hne, ↓reduceIte]
  refine sr2lnkrtEdVw_ieqC h6 (by norm_num) (by norm_num) (fun e => ?_) fun e => ?_
  · rw [k6 14 (by norm_num), e5, e6] at e
    have eb : kb (t' + 1) = kb t' := by exact_mod_cast e
    refine sr2lnkrtEdVw_app _ _ _ ?_
    simp only [List.cons_append, List.nil_append]
    refine sr2lnkrtEdVw_insA h6 (.addc 16 13 1) (by simp [Sr2lkriIns.offs]) ?_
      fun μ7 bc7 h7 e7 k7 => ?_
    · simp only [Sr2lkriIns.Ok, k6 13 (by norm_num), k5 13 (by norm_num), k4 13 (by norm_num), b13']
      exact sr2lkrgWB_okAddc (hNW _ (by omega))
    simp only [Sr2lkriIns.o, Sr2lkriIns.val, k6 13 (by norm_num), k5 13 (by norm_num),
      k4 13 (by norm_num), b13'] at e7 k7
    refine sr2lnkrtEdVw_ldA h7 14 16 (by norm_num) (by norm_num) (A.REC + 8 * (t' + 1) + 1)
      (by rw [e7]; push_cast; ring) (Or.inl (by omega)) (by omega) fun μ8 bc8 h8 e8 k8 => ?_
    rw [hrd _ (by omega) (by omega), R.w1 _ ht] at e8
    refine sr2lnkrtEdVw_insA h8 (.addc 16 18 1) (by simp [Sr2lkriIns.offs]) ?_
      fun μ9 bc9 h9 e9 k9 => ?_
    · simp only [Sr2lkriIns.Ok, k8 18 (by norm_num), k7 18 (by norm_num), k6 18 (by norm_num),
        k5 18 (by norm_num), b18]
      exact sr2lkrgWB_okAddc (hNW _ (by omega))
    simp only [Sr2lkriIns.o, Sr2lkriIns.val, k8 18 (by norm_num), k7 18 (by norm_num),
      k6 18 (by norm_num), k5 18 (by norm_num), b18] at e9 k9
    refine sr2lnkrtEdVw_ldA h9 15 16 (by norm_num) (by norm_num) (A.REC + 8 * t' + 1)
      (by rw [e9]; push_cast; ring) (Or.inl (by omega)) (by omega) fun μ10 bc10 h10 e10 k10 => ?_
    rw [hrd _ (by omega) (by omega), R.w1 _ (by omega)] at e10
    have kk10 : ∀ x, (x < 13 ∨ 19 < x) → bc10 x = bc3 x := fun x hx => by
      rw [k10 x (by omega), k9 x (by omega), k8 x (by omega), k7 x (by omega), kk6 x hx]
    have b10_17 : bc10 17 = ((A.GLO + (t' + 1) : ℕ) : ℤ) := by
      rw [k10 17 (by norm_num), k9 17 (by norm_num), k8 17 (by norm_num), k7 17 (by norm_num),
        b17']
    refine sr2lnkrtEdVw_ieqC h10 (by norm_num) (by norm_num) (fun e' => ?_) fun e' => ?_
    · rw [k10 14 (by norm_num), k9 14 (by norm_num), e8, e10] at e'
      have er : kr (t' + 1) = kr t' := by exact_mod_cast e'
      have hk : sr2lkrgWBk kb kr (t' + 1) = sr2lkrgWBk kb kr t' := sr2lkrgWB_k_eq.2 ⟨eb, er⟩
      refine sr2lnkrtEdVw_app _ _ _ ?_
      simp only [List.cons_append, List.nil_append]
      refine sr2lnkrtEdVw_subA h10 16 17 21 (by norm_num) (by norm_num) (by norm_num) ?_
        fun μ11 bc11 h11 e11 k11 => ?_
      · rw [b10_17, kk10 21 (by omega), kk3 21 (by omega), s21]
        have := hNW (A.GLO + (t' + 1)) (by omega)
        rw [abs_le]; push_cast at this ⊢; constructor <;> linarith
      rw [b10_17, kk10 21 (by omega), kk3 21 (by omega), s21] at e11
      refine sr2lnkrtEdVw_ldA h11 19 16 (by norm_num) (by norm_num) (A.GLO + t')
        (by rw [e11]; push_cast; ring) (Or.inl (by omega)) (by omega) fun μ12 bc12 h12 e12 k12 => ?_
      rw [hglo t' (by omega)] at e12
      refine sr2lnkrtEdVw_stA h12 17 19 (by norm_num) (by norm_num) (A.GLO + (t' + 1))
        (by rw [k12 17 (by norm_num), k11 17 (by norm_num), b10_17]) (Or.inl hGo) (by omega)
        fun μ13 h13 => fin bc12 μ13 _ h13 (fun x hx => by
          rw [k12 x (by omega), k11 x (by omega), kk10 x hx]) ?_
      rw [e12, hGlo]; simp only [hk, ↓reduceIte]
    · rw [k10 14 (by norm_num), k9 14 (by norm_num), e8, e10] at e'
      have hne : sr2lkrgWBk kb kr (t' + 1) ≠ sr2lkrgWBk kb kr t' := fun h =>
        e' (by rw [(sr2lkrgWB_k_eq.1 h).2])
      exact newk bc10 μ10 h10 kk10 b10_17 hne
  · rw [k6 14 (by norm_num), e5, e6] at e
    have hne : sr2lkrgWBk kb kr (t' + 1) ≠ sr2lkrgWBk kb kr t' := fun h =>
      e (by rw [(sr2lkrgWB_k_eq.1 h).1])
    exact newk bc6 μ6 h6 kk6 b17' hne

/-- **The GLO scan.** -/
theorem sr2lkrgWB_gloLoop (H : Sr2lkrgWBL lim A) (R : Sr2lkrgWBR A kb kr kv ka μ₀) {μ : ℕ → ℤ}
    (hS : Sr2lkrgWBS A (fun x => μ (A.PB + x)))
    (hout : ∀ a, (a < A.PB ∨ A.PB + 41 ≤ a) → μ a = μ₀ a) :
    sr2lnkreiOk lim.word lim.space A.PB 41 (.loop 12 0 sr2lkrgGloBody) μ ∧
      Sr2lkrgWBG A kb kr μ₀ A.m (sr2lnkreiRun A.PB (.loop 12 0 sr2lkrgGloBody) μ) ∧
      sr2lnkreiT A.PB (.loop 12 0 sr2lkrgGloBody) μ ≤ 30 + 430 * A.m := by
  have r1 := H.r1; have r2 := H.r2; have r3 := H.r3; have r4 := H.r4; have r5 := H.r5
  have sw := H.sw
  have hW : ((A.m : ℕ) : ℤ) + 1 ≤ lim.word := by
    have : (A.m : ℤ) ≤ lim.space := by exact_mod_cast (by omega : A.m ≤ lim.space)
    linarith
  obtain ⟨lok, lI, lT⟩ := sr2lnkrtEdLp_run (S := lim.space) (D := 41) (K := 400)
    (fun t μ' => Sr2lkrgWBG A kb kr μ₀ t μ') hS.s0 hW
    ⟨sr2lkrgWB_start hS (by unfold Sr2lkrgWBSt; omega), by simp,
      fun a ha _ => by rw [Function.update_of_ne (by omega)]; exact hout a ha,
      fun s hs => absurd hs (by omega)⟩
    (fun t ht μ' hI => ⟨(sr2lkrgWB_gloStep H R ht hI).1, sr2lkrgWB_gloT A.PB μ',
      (sr2lkrgWB_gloStep H R ht hI).2⟩)
  exact ⟨lok, lI, by omega⟩

end Glo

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
# Shared-rows 2.8532298: the group edge writer, program B, the GHI scan (`ModSr2LayKindRamLibGrpWB3`)

Prefix `sr2lkrgWB`. The backward scan `sr2lkrgGhiBody`: round `c` handles record `m − 1 − c`;
after it, `GHI[m − 1 − c] = sr2lkrgGhiR κ m c` for every `c < m` (`sr2lkrgWB_ghiLoop`).
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset Sr2lnkreiP

/-- The invariant of the GHI scan before round `c`. -/
structure Sr2lkrgWBH (A : Sr2lkrgWBA) (kb kr : ℕ → ℕ) (μ₀ : ℕ → ℤ) (c : ℕ) (μ : ℕ → ℤ) :
    Prop where
  s : Sr2lkrgWBS A (fun x => μ (A.PB + x))
  c12 : μ (A.PB + 12) = c
  out : ∀ a, (a < A.PB ∨ A.PB + 41 ≤ a) → (a < A.GHI ∨ A.GHI + A.m ≤ a) → μ a = μ₀ a
  ghi : ∀ c' < c, μ (A.GHI + (A.m - 1 - c')) = (sr2lkrgGhiR (sr2lkrgWBk kb kr) A.m c' : ℤ)

/-- After round `c`, before the counter increment. -/
def sr2lkrgWBHQ (A : Sr2lkrgWBA) (kb kr : ℕ → ℕ) (μ₀ : ℕ → ℤ) (c : ℕ) (μ : ℕ → ℤ) : Prop :=
  Sr2lkrgWBH A kb kr μ₀ (c + 1) (Function.update μ (A.PB + 12) ((c : ℤ) + 1))

theorem sr2lkrgWB_ghiT (PB : ℕ) (μ : ℕ → ℤ) : sr2lnkreiT PB sr2lkrgGhiBody μ ≤ 400 := by
  simp only [sr2lkrgGhiBody, seqL, sr2lnkreiT, Sr2lkriIns.T]; split_ifs <;> omega

section Ghi

variable {lim : Limits} {A : Sr2lkrgWBA} {kb kr kv ka : ℕ → ℕ} {μ₀ : ℕ → ℤ}

/-- The end of a GHI round. -/
theorem sr2lkrgWB_ghiFin (H : Sr2lkrgWBL lim A) {c : ℕ} (hc : c < A.m) {μ μ' bc : ℕ → ℤ}
    {val : ℤ} (hI : Sr2lkrgWBH A kb kr μ₀ c μ)
    (h : Sr2lnkrtEdVw A.PB 41 μ' bc (Function.update μ (A.GHI + (A.m - 1 - c)) val))
    (hk : ∀ x, (x < 13 ∨ (19 < x ∧ x ≠ 40)) → bc x = μ (A.PB + x))
    (hval : val = (sr2lkrgGhiR (sr2lkrgWBk kb kr) A.m c : ℤ)) :
    sr2lkrgWBHQ A kb kr μ₀ c μ' := by
  have r4 := H.r4
  refine ⟨sr2lkrgWB_fin hI.s h (by unfold Sr2lkrgWBSt; omega)
    (fun x hx => hk x (by unfold Sr2lkrgWBSt at hx; omega)), by simp, fun a ha hb => ?_,
    fun s hs => ?_⟩
  · rw [Function.update_of_ne (by omega), h.2 a ha, Function.update_of_ne (by omega)]
    exact hI.out a ha hb
  · rw [Function.update_of_ne (by omega), h.2 _ (Or.inl (by omega))]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hs with hs | rfl
    · rw [Function.update_of_ne (by omega)]; exact hI.ghi s hs
    · rw [Function.update_self, hval]

set_option maxHeartbeats 4000000 in
/-- **One round of the GHI scan.** -/
theorem sr2lkrgWB_ghiStep (H : Sr2lkrgWBL lim A) (R : Sr2lkrgWBR A kb kr kv ka μ₀) {c : ℕ}
    (hc : c < A.m) {μ : ℕ → ℤ} (hI : Sr2lkrgWBH A kb kr μ₀ c μ) :
    sr2lnkreiOk lim.word lim.space A.PB 41 sr2lkrgGhiBody μ ∧
      sr2lkrgWBHQ A kb kr μ₀ c (sr2lnkreiRun A.PB sr2lkrgGhiBody μ) := by
  have hI' := hI
  obtain ⟨hS, c12, hout, hghi⟩ := hI'
  have hS' := hS
  obtain ⟨s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s20, s21, s22⟩ := hS'
  have mm := H.mm; have r1 := H.r1; have r2 := H.r2; have r3 := H.r3; have r4 := H.r4
  have r5 := H.r5; have sw := H.sw
  have hNW : ∀ x : ℕ, x ≤ lim.space → ((x : ℕ) : ℤ) ≤ lim.word := fun x hx => by
    have : (x : ℤ) ≤ lim.space := by exact_mod_cast hx
    linarith
  have hrd : ∀ a, A.REC ≤ a → a < A.REC + 8 * A.m → μ a = μ₀ a := fun a h1 h2 =>
    hout a (Or.inl (by omega)) (Or.inl (by omega))
  have h0 : Sr2lnkrtEdVw A.PB 41 μ (fun x => μ (A.PB + x)) μ := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  unfold sr2lkrgGhiBody
  refine sr2lnkrtEdVw_subA h0 40 0 21 (by norm_num) (by norm_num) (by norm_num) ?_
    fun μ1 bc1 h1 e1 k1 => ?_
  · simp only [s0, s21]
    have := hNW A.m (by omega)
    rw [abs_le]; constructor <;> omega
  simp only [s0, s21] at e1
  have b40 : bc1 40 = ((A.m - 1 : ℕ) : ℤ) := by rw [e1]; omega
  refine sr2lnkrtEdVw_subA h1 40 40 12 (by norm_num) (by norm_num) (by norm_num) ?_
    fun μ2 bc2 h2 e2 k2 => ?_
  · rw [b40, k1 12 (by norm_num), c12]
    have := hNW A.m (by omega)
    rw [abs_le]; constructor <;> omega
  rw [b40, k1 12 (by norm_num), c12] at e2
  have b40' : bc2 40 = ((A.m - 1 - c : ℕ) : ℤ) := by rw [e2]; omega
  refine sr2lnkrtEdVw_insA h2 (.mulc 13 40 8) (by simp [Sr2lkriIns.offs]) ?_
    fun μ3 bc3 h3 e3 k3 => ?_
  · simp only [Sr2lkriIns.Ok, b40']
    exact sr2lkrgWB_okMulc (hNW _ (by omega)) (hNW 8 (by omega))
  simp only [Sr2lkriIns.o, Sr2lkriIns.val, b40'] at e3 k3
  refine sr2lnkrtEdVw_insA h3 (.add 13 13 4) (by simp [Sr2lkriIns.offs]) ?_
    fun μ4 bc4 h4 e4 k4 => ?_
  · simp only [Sr2lkriIns.Ok, e3, k3 4 (by norm_num), k2 4 (by norm_num), k1 4 (by norm_num), s4]
    have := hNW ((A.m - 1 - c) * 8 + A.REC) (by omega); push_cast at this ⊢
    rw [abs_of_nonneg (by positivity)]; exact this
  simp only [Sr2lkriIns.o, Sr2lkriIns.val, e3, k3 4 (by norm_num), k2 4 (by norm_num),
    k1 4 (by norm_num), s4] at e4 k4
  have b13 : bc4 13 = ((A.REC + 8 * (A.m - 1 - c) : ℕ) : ℤ) := by rw [e4]; push_cast; ring
  refine sr2lnkrtEdVw_insA h4 (.add 17 7 40) (by simp [Sr2lkriIns.offs]) ?_
    fun μ5 bc5 h5 e5 k5 => ?_
  · simp only [Sr2lkriIns.Ok, k4 7 (by norm_num), k3 7 (by norm_num), k2 7 (by norm_num),
      k1 7 (by norm_num), s7, k4 40 (by norm_num), k3 40 (by norm_num), b40']
    exact sr2lkrgWB_okAdd (hNW _ (by omega))
  simp only [Sr2lkriIns.o, Sr2lkriIns.val, k4 7 (by norm_num), k3 7 (by norm_num),
    k2 7 (by norm_num), k1 7 (by norm_num), s7, k4 40 (by norm_num), k3 40 (by norm_num),
    b40'] at e5 k5
  have b17 : bc5 17 = ((A.GHI + (A.m - 1 - c) : ℕ) : ℤ) := by rw [e5]; push_cast; ring
  have b13' : bc5 13 = ((A.REC + 8 * (A.m - 1 - c) : ℕ) : ℤ) := by rw [k5 13 (by norm_num), b13]
  have b40'' : bc5 40 = ((A.m - 1 - c : ℕ) : ℤ) := by
    rw [k5 40 (by norm_num), k4 40 (by norm_num), k3 40 (by norm_num), b40']
  have kk5 : ∀ x, (x < 13 ∨ (19 < x ∧ x ≠ 40)) → bc5 x = μ (A.PB + x) := fun x hx => by
    rw [k5 x (by omega), k4 x (by omega), k3 x (by omega), k2 x (by omega), k1 x (by omega)]
  have b12 : bc5 12 = c := by rw [kk5 12 (by omega), c12]
  have b20 : bc5 20 = 0 := by rw [kk5 20 (by omega), s20]
  have hGo : A.GHI + (A.m - 1 - c) < A.PB := by omega
  have fin : ∀ (bc' : ℕ → ℤ) μ' val,
      Sr2lnkrtEdVw A.PB 41 μ' bc' (Function.update μ (A.GHI + (A.m - 1 - c)) val) →
      (∀ x, (x < 13 ∨ (19 < x ∧ x ≠ 40)) → bc' x = bc5 x) →
      val = (sr2lkrgGhiR (sr2lkrgWBk kb kr) A.m c : ℤ) →
      sr2lnkreiOk lim.word lim.space A.PB 41 (seqL []) μ' ∧
        sr2lkrgWBHQ A kb kr μ₀ c (sr2lnkreiRun A.PB (seqL []) μ') :=
    fun bc' μ' val h' k' hv => sr2lnkrtEdVw_nil (sr2lkrgWB_ghiFin H hc hI h'
      (fun x hx => by rw [k' x hx, kk5 x hx]) hv)
  refine sr2lnkrtEdVw_ieqC h5 (by norm_num) (by norm_num) (fun e => ?_) fun e => ?_
  · -- c = 0
    rw [b12, b20] at e
    have c0 : c = 0 := by exact_mod_cast e
    refine sr2lnkrtEdVw_stA h5 17 0 (by norm_num) (by norm_num) (A.GHI + (A.m - 1 - c)) b17
      (Or.inl hGo) (by omega) fun μ6 h6 => fin bc5 μ6 _ h6 (fun _ _ => rfl) ?_
    rw [kk5 0 (by omega), s0, c0]; rfl
  rw [b12, b20] at e
  obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by have : (c : ℤ) ≠ 0 := e; omega⟩
  have hGhi : sr2lkrgGhiR (sr2lkrgWBk kb kr) A.m (c' + 1) =
      if sr2lkrgWBk kb kr (A.m - 1 - (c' + 1)) = sr2lkrgWBk kb kr (A.m - 1 - c') then
        sr2lkrgGhiR (sr2lkrgWBk kb kr) A.m c' else A.m - 1 - c' := by
    show (if _ then _ else _) = _
    rw [show A.m - 2 - c' = A.m - 1 - (c' + 1) by omega]
  have i1 : A.m - 1 - (c' + 1) < A.m := by omega
  have i2 : A.m - 1 - c' < A.m := by omega
  -- a new key: `GHI[t] := t + 1`
  have newk : ∀ (bc' : ℕ → ℤ) μ', Sr2lnkrtEdVw A.PB 41 μ' bc' μ →
      (∀ x, (x < 13 ∨ (19 < x ∧ x ≠ 40)) → bc' x = bc5 x) →
      bc' 17 = ((A.GHI + (A.m - 1 - (c' + 1)) : ℕ) : ℤ) →
      bc' 40 = ((A.m - 1 - (c' + 1) : ℕ) : ℤ) →
      sr2lkrgWBk kb kr (A.m - 1 - (c' + 1)) ≠ sr2lkrgWBk kb kr (A.m - 1 - c') →
      sr2lnkreiOk lim.word lim.space A.PB 41
          (seqL [seqL [.ins (.addc 19 40 1), .st 17 19]]) μ' ∧
        sr2lkrgWBHQ A kb kr μ₀ (c' + 1)
          (sr2lnkreiRun A.PB (seqL [seqL [.ins (.addc 19 40 1), .st 17 19]]) μ') := by
    intro bc' μ' h' k' b' b40 hne
    refine sr2lnkrtEdVw_app _ _ _ ?_
    simp only [List.cons_append, List.nil_append]
    refine sr2lnkrtEdVw_insA h' (.addc 19 40 1) (by simp [Sr2lkriIns.offs]) ?_
      fun μ7 bc7 h7 e7 k7 => ?_
    · simp only [Sr2lkriIns.Ok, b40]; exact sr2lkrgWB_okAddc (hNW _ (by omega))
    simp only [Sr2lkriIns.o, Sr2lkriIns.val, b40] at e7 k7
    refine sr2lnkrtEdVw_stA h7 17 19 (by norm_num) (by norm_num) (A.GHI + (A.m - 1 - (c' + 1)))
      (by rw [k7 17 (by norm_num), b']) (Or.inl hGo) (by omega) fun μ8 h8 => fin bc7 μ8 _ h8
        (fun x hx => by rw [k7 x (by omega), k' x hx]) ?_
    rw [e7, hGhi]; simp only [hne, ↓reduceIte]; omega
  refine sr2lnkrtEdVw_app _ _ _ ?_
  simp only [List.cons_append, List.nil_append]
  refine sr2lnkrtEdVw_insA h5 (.addc 18 13 8) (by simp [Sr2lkriIns.offs]) ?_
    fun μ6 bc6 h6 e6 k6 => ?_
  · simp only [Sr2lkriIns.Ok, b13']; exact sr2lkrgWB_okAddc (hNW _ (by omega))
  simp only [Sr2lkriIns.o, Sr2lkriIns.val, b13'] at e6 k6
  have b18 : bc6 18 = ((A.REC + 8 * (A.m - 1 - c') : ℕ) : ℤ) := by rw [e6]; push_cast; omega
  refine sr2lnkrtEdVw_ldA h6 14 13 (by norm_num) (by norm_num) (A.REC + 8 * (A.m - 1 - (c' + 1)))
    (by rw [k6 13 (by norm_num), b13']) (Or.inl (by omega)) (by omega) fun μ7 bc7 h7 e7 k7 => ?_
  rw [hrd _ (by omega) (by omega), R.w0 _ i1] at e7
  refine sr2lnkrtEdVw_ldA h7 15 18 (by norm_num) (by norm_num) (A.REC + 8 * (A.m - 1 - c'))
    (by rw [k7 18 (by norm_num), b18]) (Or.inl (by omega)) (by omega) fun μ8 bc8 h8 e8 k8 => ?_
  rw [hrd _ (by omega) (by omega), R.w0 _ i2] at e8
  have kk8 : ∀ x, (x < 13 ∨ (19 < x ∧ x ≠ 40)) → bc8 x = bc5 x := fun x hx => by
    rw [k8 x (by omega), k7 x (by omega), k6 x (by omega)]
  have b8_17 : bc8 17 = ((A.GHI + (A.m - 1 - (c' + 1)) : ℕ) : ℤ) := by
    rw [k8 17 (by norm_num), k7 17 (by norm_num), k6 17 (by norm_num), b17]
  have b8_40 : bc8 40 = ((A.m - 1 - (c' + 1) : ℕ) : ℤ) := by
    rw [k8 40 (by norm_num), k7 40 (by norm_num), k6 40 (by norm_num), b40'']
  refine sr2lnkrtEdVw_ieqC h8 (by norm_num) (by norm_num) (fun e => ?_) fun e => ?_
  · rw [k8 14 (by norm_num), e7, e8] at e
    have eb : kb (A.m - 1 - (c' + 1)) = kb (A.m - 1 - c') := by exact_mod_cast e
    refine sr2lnkrtEdVw_app _ _ _ ?_
    simp only [List.cons_append, List.nil_append]
    refine sr2lnkrtEdVw_insA h8 (.addc 16 13 1) (by simp [Sr2lkriIns.offs]) ?_
      fun μ9 bc9 h9 e9 k9 => ?_
    · simp only [Sr2lkriIns.Ok, k8 13 (by norm_num), k7 13 (by norm_num), k6 13 (by norm_num),
        b13']
      exact sr2lkrgWB_okAddc (hNW _ (by omega))
    simp only [Sr2lkriIns.o, Sr2lkriIns.val, k8 13 (by norm_num), k7 13 (by norm_num),
      k6 13 (by norm_num), b13'] at e9 k9
    refine sr2lnkrtEdVw_ldA h9 14 16 (by norm_num) (by norm_num)
      (A.REC + 8 * (A.m - 1 - (c' + 1)) + 1) (by rw [e9]; push_cast; ring) (Or.inl (by omega))
      (by omega) fun μ10 bc10 h10 e10 k10 => ?_
    rw [hrd _ (by omega) (by omega), R.w1 _ i1] at e10
    refine sr2lnkrtEdVw_insA h10 (.addc 16 18 1) (by simp [Sr2lkriIns.offs]) ?_
      fun μ11 bc11 h11 e11 k11 => ?_
    · simp only [Sr2lkriIns.Ok, k10 18 (by norm_num), k9 18 (by norm_num), k8 18 (by norm_num),
        k7 18 (by norm_num), b18]
      exact sr2lkrgWB_okAddc (hNW _ (by omega))
    simp only [Sr2lkriIns.o, Sr2lkriIns.val, k10 18 (by norm_num), k9 18 (by norm_num),
      k8 18 (by norm_num), k7 18 (by norm_num), b18] at e11 k11
    refine sr2lnkrtEdVw_ldA h11 15 16 (by norm_num) (by norm_num) (A.REC + 8 * (A.m - 1 - c') + 1)
      (by rw [e11]; push_cast; ring) (Or.inl (by omega)) (by omega) fun μ12 bc12 h12 e12 k12 => ?_
    rw [hrd _ (by omega) (by omega), R.w1 _ i2] at e12
    have kk12 : ∀ x, (x < 13 ∨ (19 < x ∧ x ≠ 40)) → bc12 x = bc5 x := fun x hx => by
      rw [k12 x (by omega), k11 x (by omega), k10 x (by omega), k9 x (by omega), kk8 x hx]
    have b12_17 : bc12 17 = ((A.GHI + (A.m - 1 - (c' + 1)) : ℕ) : ℤ) := by
      rw [k12 17 (by norm_num), k11 17 (by norm_num), k10 17 (by norm_num), k9 17 (by norm_num),
        b8_17]
    have b12_40 : bc12 40 = ((A.m - 1 - (c' + 1) : ℕ) : ℤ) := by
      rw [k12 40 (by norm_num), k11 40 (by norm_num), k10 40 (by norm_num), k9 40 (by norm_num),
        b8_40]
    refine sr2lnkrtEdVw_ieqC h12 (by norm_num) (by norm_num) (fun e' => ?_) fun e' => ?_
    · rw [k12 14 (by norm_num), k11 14 (by norm_num), e10, e12] at e'
      have er : kr (A.m - 1 - (c' + 1)) = kr (A.m - 1 - c') := by exact_mod_cast e'
      have hk : sr2lkrgWBk kb kr (A.m - 1 - (c' + 1)) = sr2lkrgWBk kb kr (A.m - 1 - c') :=
        sr2lkrgWB_k_eq.2 ⟨eb, er⟩
      refine sr2lnkrtEdVw_app _ _ _ ?_
      simp only [List.cons_append, List.nil_append]
      refine sr2lnkrtEdVw_insA h12 (.addc 16 17 1) (by simp [Sr2lkriIns.offs]) ?_
        fun μ13 bc13 h13 e13 k13 => ?_
      · simp only [Sr2lkriIns.Ok, b12_17]; exact sr2lkrgWB_okAddc (hNW _ (by omega))
      simp only [Sr2lkriIns.o, Sr2lkriIns.val, b12_17] at e13 k13
      refine sr2lnkrtEdVw_ldA h13 19 16 (by norm_num) (by norm_num) (A.GHI + (A.m - 1 - c'))
        (by rw [e13]; push_cast; omega) (Or.inl (by omega)) (by omega)
        fun μ14 bc14 h14 e14 k14 => ?_
      rw [hghi c' (by omega)] at e14
      refine sr2lnkrtEdVw_stA h14 17 19 (by norm_num) (by norm_num) (A.GHI + (A.m - 1 - (c' + 1)))
        (by rw [k14 17 (by norm_num), k13 17 (by norm_num), b12_17]) (Or.inl hGo) (by omega)
        fun μ15 h15 => fin bc14 μ15 _ h15 (fun x hx => by
          rw [k14 x (by omega), k13 x (by omega), kk12 x hx]) ?_
      rw [e14, hGhi]; simp only [hk, ↓reduceIte]
    · rw [k12 14 (by norm_num), k11 14 (by norm_num), e10, e12] at e'
      have hne : sr2lkrgWBk kb kr (A.m - 1 - (c' + 1)) ≠ sr2lkrgWBk kb kr (A.m - 1 - c') :=
        fun h => e' (by rw [(sr2lkrgWB_k_eq.1 h).2])
      exact newk bc12 μ12 h12 kk12 b12_17 b12_40 hne
  · rw [k8 14 (by norm_num), e7, e8] at e
    have hne : sr2lkrgWBk kb kr (A.m - 1 - (c' + 1)) ≠ sr2lkrgWBk kb kr (A.m - 1 - c') :=
      fun h => e (by rw [(sr2lkrgWB_k_eq.1 h).1])
    exact newk bc8 μ8 h8 kk8 b8_17 b8_40 hne

/-- **The GHI scan.** -/
theorem sr2lkrgWB_ghiLoop (H : Sr2lkrgWBL lim A) (R : Sr2lkrgWBR A kb kr kv ka μ₀) {μ : ℕ → ℤ}
    (hS : Sr2lkrgWBS A (fun x => μ (A.PB + x)))
    (hout : ∀ a, (a < A.PB ∨ A.PB + 41 ≤ a) → μ a = μ₀ a) :
    sr2lnkreiOk lim.word lim.space A.PB 41 (.loop 12 0 sr2lkrgGhiBody) μ ∧
      Sr2lkrgWBH A kb kr μ₀ A.m (sr2lnkreiRun A.PB (.loop 12 0 sr2lkrgGhiBody) μ) ∧
      sr2lnkreiT A.PB (.loop 12 0 sr2lkrgGhiBody) μ ≤ 30 + 430 * A.m := by
  have r1 := H.r1; have r2 := H.r2; have r3 := H.r3; have r4 := H.r4; have r5 := H.r5
  have sw := H.sw
  have hW : ((A.m : ℕ) : ℤ) + 1 ≤ lim.word := by
    have : (A.m : ℤ) ≤ lim.space := by exact_mod_cast (by omega : A.m ≤ lim.space)
    linarith
  obtain ⟨lok, lI, lT⟩ := sr2lnkrtEdLp_run (S := lim.space) (D := 41) (K := 400)
    (fun c μ' => Sr2lkrgWBH A kb kr μ₀ c μ') hS.s0 hW
    ⟨sr2lkrgWB_start hS (by unfold Sr2lkrgWBSt; omega), by simp,
      fun a ha _ => by rw [Function.update_of_ne (by omega)]; exact hout a ha,
      fun s hs => absurd hs (by omega)⟩
    (fun c hc μ' hI => ⟨(sr2lkrgWB_ghiStep H R hc hI).1, sr2lkrgWB_ghiT A.PB μ',
      (sr2lkrgWB_ghiStep H R hc hI).2⟩)
  exact ⟨lok, lI, by omega⟩

end Ghi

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
# Shared-rows 2.8532298: the group edge writer, program B, the edge writes and the run loop (`ModSr2LayKindRamLibGrpWB4`)

Prefix `sr2lkrgWB`. Edges are `ℕ`-quadruples `(v', j, v, a)`. `Sr2lkrgWBE A μ₄ L μ`: the edge
table at `EDG` holds `L` (word 4 is `0`) and the rest outside the block is `μ₄`.
* `sr2lkrgWB_wr`: the write `sr2lkrgWr` appends an edge.
* `sr2lkrgWBRun kv ka v' j a' g0 c`: the edges of the first `c` sorted points `g0 + i` of a run,
  other than `(v', a')`; `sr2lkrgWB_runLoop`: the run loop `loop 34 33 sr2lkrgRunBody` appends
  `sr2lkrgWBRun … n` for `n = μ (PB + 33)`.
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset Sr2lnkreiP

/-- An edge as numbers. -/
abbrev Sr2lkrgWBEd := ℕ × ℕ × ℕ × ℕ

/-- The edge table at `EDG` holds `L`; the rest outside the block is `μ₄`. -/
def Sr2lkrgWBE (A : Sr2lkrgWBA) (μ₄ : ℕ → ℤ) (L : List Sr2lkrgWBEd) (μ : ℕ → ℤ) : Prop :=
  (∀ a, (a < A.PB ∨ A.PB + 41 ≤ a) → (a < A.EDG + 1 ∨ A.EDG + 1 + 5 * L.length ≤ a) →
    μ a = μ₄ a) ∧
  ∀ q (hq : q < L.length), μ (A.EDG + 1 + 5 * q) = (L[q].1 : ℤ) ∧
    μ (A.EDG + 1 + 5 * q + 1) = (L[q].2.1 : ℤ) ∧ μ (A.EDG + 1 + 5 * q + 2) = (L[q].2.2.1 : ℤ) ∧
    μ (A.EDG + 1 + 5 * q + 3) = (L[q].2.2.2 : ℤ) ∧ μ (A.EDG + 1 + 5 * q + 4) = 0

/-- The edges of the first `c` points `g0 + i` of a run, other than `(v', a')`. -/
def sr2lkrgWBRun (kv ka : ℕ → ℕ) (v' j a' g0 c : ℕ) : List Sr2lkrgWBEd :=
  ((List.range c).filter fun i => decide (¬(kv (g0 + i) = v' ∧ ka (g0 + i) = a'))).map
    fun i => (v', j, kv (g0 + i), ka (g0 + i))

theorem sr2lkrgWB_run_succ (kv ka : ℕ → ℕ) (v' j a' g0 c : ℕ) :
    sr2lkrgWBRun kv ka v' j a' g0 (c + 1) = sr2lkrgWBRun kv ka v' j a' g0 c ++
      if kv (g0 + c) = v' ∧ ka (g0 + c) = a' then [] else [(v', j, kv (g0 + c), ka (g0 + c))] := by
  unfold sr2lkrgWBRun
  rw [List.range_succ, List.filter_append, List.map_append]
  congr 1
  by_cases h : kv (g0 + c) = v' ∧ ka (g0 + c) = a'
  · simp [h]
  · simp only [List.filter_cons, List.filter_nil, h, not_false_eq_true, decide_true, ite_true,
      ite_false, List.map_cons, List.map_nil]

theorem sr2lkrgWB_run_len_le (kv ka : ℕ → ℕ) (v' j a' g0 : ℕ) {c n : ℕ} (h : c ≤ n) :
    (sr2lkrgWBRun kv ka v' j a' g0 c).length ≤ (sr2lkrgWBRun kv ka v' j a' g0 n).length := by
  induction n with
  | zero => rw [Nat.le_zero.1 h]
  | succ n ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.1 (Nat.lt_succ_of_le h) with h' | rfl
    · rw [sr2lkrgWB_run_succ, List.length_append]
      exact (ih (by omega)).trans (Nat.le_add_right _ _)
    · exact le_rfl

/-! ## 1. The write of an edge -/

section Wr

variable {W : ℤ} {S : ℕ} {A : Sr2lkrgWBA} {μ₄ μ bc out : ℕ → ℤ} {Q : (ℕ → ℤ) → Prop}
  {t : List Sr2lnkreiP}

set_option maxHeartbeats 4000000 in
/-- **The write `(v', j, v, a, 0)` at slot `|L|`.** -/
theorem sr2lkrgWB_wr (h : Sr2lnkrtEdVw A.PB 41 μ bc out) {L : List Sr2lkrgWBEd} {v' j v a : ℕ}
    (hE : Sr2lkrgWBE A μ₄ L out) (b23 : bc 23 = L.length) (b24 : bc 24 = v') (b25 : bc 25 = j)
    (b37 : bc 37 = v) (b38 : bc 38 = a) (b20 : bc 20 = 0) (b10 : bc 10 = A.EDG)
    (hroom : A.EDG + 1 + 5 * (L.length + 1) ≤ A.PB) (hS : A.PB + 41 ≤ S)
    (hW : (S : ℤ) + 1 ≤ W)
    (hk : ∀ μ' bc' out', Sr2lnkrtEdVw A.PB 41 μ' bc' out' →
      Sr2lkrgWBE A μ₄ (L ++ [(v', j, v, a)]) out' → bc' 23 = L.length + 1 →
      (∀ x, x ≠ 23 → x ≠ 39 → bc' x = bc x) →
      sr2lnkreiOk W S A.PB 41 (seqL t) μ' ∧ Q (sr2lnkreiRun A.PB (seqL t) μ')) :
    sr2lnkreiOk W S A.PB 41 (seqL (sr2lkrgWr :: t)) μ ∧
      Q (sr2lnkreiRun A.PB (seqL (sr2lkrgWr :: t)) μ) := by
  have hNW : ∀ x : ℕ, x ≤ S → ((x : ℕ) : ℤ) ≤ W := fun x hx => by
    have : (x : ℤ) ≤ S := by exact_mod_cast hx
    linarith
  set n := L.length with hn
  set B := A.EDG + 1 + 5 * n with hB
  unfold sr2lkrgWr
  refine sr2lnkrtEdVw_app _ _ _ ?_
  simp only [List.cons_append, List.nil_append]
  refine sr2lnkrtEdVw_insA h (.mulc 39 23 5) (by simp [Sr2lkriIns.offs]) ?_
    fun μ1 bc1 h1 e1 k1 => ?_
  · simp only [Sr2lkriIns.Ok, b23]
    exact sr2lkrgWB_okMulc (hNW _ (by omega)) (hNW 5 (by omega))
  simp only [Sr2lkriIns.o, Sr2lkriIns.val, b23] at e1 k1
  refine sr2lnkrtEdVw_insA h1 (.add 39 39 10) (by simp [Sr2lkriIns.offs]) ?_
    fun μ2 bc2 h2 e2 k2 => ?_
  · simp only [Sr2lkriIns.Ok, e1, k1 10 (by norm_num), b10]
    have := hNW (n * 5 + A.EDG) (by omega); push_cast at this ⊢
    rw [abs_of_nonneg (by positivity)]; exact this
  simp only [Sr2lkriIns.o, Sr2lkriIns.val, e1, k1 10 (by norm_num), b10] at e2 k2
  have kk : ∀ (bc' : ℕ → ℤ), (∀ x, x ≠ 39 → bc' x = bc x) → bc' 24 = v' ∧ bc' 25 = j ∧
      bc' 37 = v ∧ bc' 38 = a ∧ bc' 20 = 0 ∧ bc' 23 = n := fun bc' k =>
    ⟨by rw [k 24 (by norm_num), b24], by rw [k 25 (by norm_num), b25],
      by rw [k 37 (by norm_num), b37], by rw [k 38 (by norm_num), b38],
      by rw [k 20 (by norm_num), b20], by rw [k 23 (by norm_num), b23]⟩
  have kA : ∀ x, x ≠ 39 → bc2 x = bc x := fun x hx => by rw [k2 x hx, k1 x hx]
  -- one word: `addc 39 39 1 ; st 39 y`
  have word : ∀ (μa bca outa : ℕ → ℤ) (f : ℕ) (y : ℕ) (Y : ℤ) (tt : List Sr2lnkreiP)
      (Q' : (ℕ → ℤ) → Prop), Sr2lnkrtEdVw A.PB 41 μa bca outa → bca 39 = ((B + f - 1 : ℕ) : ℤ) →
      1 ≤ B + f → f ≤ 4 → y < 41 → y ≠ 39 → bca y = Y →
      (∀ μb bcb, Sr2lnkrtEdVw A.PB 41 μb bcb (Function.update outa (B + f) Y) →
        bcb 39 = ((B + f : ℕ) : ℤ) → (∀ x, x ≠ 39 → bcb x = bca x) →
        sr2lnkreiOk W S A.PB 41 (seqL tt) μb ∧ Q' (sr2lnkreiRun A.PB (seqL tt) μb)) →
      sr2lnkreiOk W S A.PB 41 (seqL (.ins (.addc 39 39 1) :: .st 39 y :: tt)) μa ∧
        Q' (sr2lnkreiRun A.PB (seqL (.ins (.addc 39 39 1) :: .st 39 y :: tt)) μa) := by
    intro μa bca outa f y Y tt Q' ha b39 hf1 hf4 hy hy' bY k'
    refine sr2lnkrtEdVw_insA ha (.addc 39 39 1) (by simp [Sr2lkriIns.offs]) ?_
      fun μb bcb hb eb kb => ?_
    · simp only [Sr2lkriIns.Ok, b39]
      have := hNW (B + f - 1 + 1) (by omega)
      exact sr2lkrgWB_okAddc this
    simp only [Sr2lkriIns.o, Sr2lkriIns.val, b39] at eb kb
    have eb' : bcb 39 = ((B + f : ℕ) : ℤ) := by rw [eb]; push_cast; omega
    refine sr2lnkrtEdVw_stA hb 39 y (by norm_num) hy (B + f) eb' (Or.inl (by omega)) (by omega)
      fun μc hc => ?_
    rw [kb y hy', bY] at hc
    exact k' μc bcb hc eb' kb
  have b39 : bc2 39 = ((B + 0 - 1 : ℕ) : ℤ) := by
    rw [e2]
    have : B + 0 - 1 = n * 5 + A.EDG := by omega
    rw [this]; push_cast; ring
  refine word μ2 bc2 out 0 24 v' _ _ h2 b39 (by omega) (by norm_num) (by norm_num) (by norm_num)
    (by rw [kA 24 (by norm_num), b24]) fun μ3 bc3 h3 e3 k3 => ?_
  refine word μ3 bc3 _ 1 25 j _ _ h3 (by rw [e3]; omega) (by omega) (by norm_num) (by norm_num)
    (by norm_num) (by rw [k3 25 (by norm_num), kA 25 (by norm_num), b25])
    fun μ4 bc4 h4 e4 k4 => ?_
  refine word μ4 bc4 _ 2 37 v _ _ h4 (by rw [e4]; omega) (by omega) (by norm_num) (by norm_num)
    (by norm_num) (by rw [k4 37 (by norm_num), k3 37 (by norm_num), kA 37 (by norm_num), b37])
    fun μ5 bc5 h5 e5 k5 => ?_
  refine word μ5 bc5 _ 3 38 a _ _ h5 (by rw [e5]; omega) (by omega) (by norm_num) (by norm_num)
    (by norm_num) (by rw [k5 38 (by norm_num), k4 38 (by norm_num), k3 38 (by norm_num),
      kA 38 (by norm_num), b38]) fun μ6 bc6 h6 e6 k6 => ?_
  refine word μ6 bc6 _ 4 20 0 _ _ h6 (by rw [e6]; omega) (by omega) (by norm_num) (by norm_num)
    (by norm_num) (by rw [k6 20 (by norm_num), k5 20 (by norm_num), k4 20 (by norm_num),
      k3 20 (by norm_num), kA 20 (by norm_num), b20]) fun μ7 bc7 h7 e7 k7 => ?_
  have k7' : ∀ x, x ≠ 39 → bc7 x = bc x := fun x hx => by
    rw [k7 x hx, k6 x hx, k5 x hx, k4 x hx, k3 x hx, kA x hx]
  refine sr2lnkrtEdVw_insA h7 (.addc 23 23 1) (by simp [Sr2lkriIns.offs]) ?_
    fun μ8 bc8 h8 e8 k8 => ?_
  · simp only [Sr2lkriIns.Ok, (kk bc7 k7').2.2.2.2.2]
    exact sr2lkrgWB_okAddc (hNW _ (by omega))
  simp only [Sr2lkriIns.o, Sr2lkriIns.val, (kk bc7 k7').2.2.2.2.2] at e8 k8
  refine hk μ8 bc8 _ h8 ⟨fun a' ha hb => ?_, fun q hq => ?_⟩ (by rw [e8]; push_cast; ring) fun x h23 h39 => by
    rw [k8 x h23, k7' x h39]
  · simp only [List.length_append, List.length_singleton] at hb
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega)]
    exact hE.1 a' ha (by omega)
  · simp only [List.length_append, List.length_singleton] at hq
    rcases Nat.lt_succ_iff_lt_or_eq.1 hq with hq | rfl
    · obtain ⟨g0, g1, g2, g3, g4⟩ := hE.2 q hq
      simp only [List.getElem_append_left hq]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
      · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_of_ne (by omega)]
        assumption
    · simp only [List.getElem_append_right (le_refl _), Nat.sub_self, List.getElem_singleton]
      rw [← hB]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp

end Wr

/-! ## 2. The run loop -/

/-- The invariant of the run loop before point `c` of the run. -/
structure Sr2lkrgWBI (A : Sr2lkrgWBA) (kv ka : ℕ → ℕ) (μ₄ : ℕ → ℤ) (base : List Sr2lkrgWBEd)
    (v' j a' g0 c : ℕ) (μ : ℕ → ℤ) : Prop where
  s : Sr2lkrgWBS A (fun x => μ (A.PB + x))
  c23 : μ (A.PB + 23) = ((base ++ sr2lkrgWBRun kv ka v' j a' g0 c).length : ℤ)
  c24 : μ (A.PB + 24) = v'
  c25 : μ (A.PB + 25) = j
  c29 : μ (A.PB + 29) = a'
  c31 : μ (A.PB + 31) = g0
  c34 : μ (A.PB + 34) = c
  e : Sr2lkrgWBE A μ₄ (base ++ sr2lkrgWBRun kv ka v' j a' g0 c) μ

/-- After point `c`, before the counter increment. -/
def sr2lkrgWBIQ (A : Sr2lkrgWBA) (kv ka : ℕ → ℕ) (μ₄ : ℕ → ℤ) (base : List Sr2lkrgWBEd)
    (v' j a' g0 c : ℕ) (μ : ℕ → ℤ) : Prop :=
  Sr2lkrgWBI A kv ka μ₄ base v' j a' g0 (c + 1) (Function.update μ (A.PB + 34) ((c : ℤ) + 1))

theorem sr2lkrgWB_runT (PB : ℕ) (μ : ℕ → ℤ) : sr2lnkreiT PB sr2lkrgRunBody μ ≤ 400 := by
  simp only [sr2lkrgRunBody, sr2lkrgWr, seqL, sr2lnkreiT, Sr2lkriIns.T]; split_ifs <;> omega

section Run

variable {lim : Limits} {A : Sr2lkrgWBA} {kb kr kv ka : ℕ → ℕ} {μ₄ : ℕ → ℤ}
  {base : List Sr2lkrgWBEd} {v' j a' g0 : ℕ}

/-- The cells kept by a run round. -/
def Sr2lkrgWBK (x : ℕ) : Prop := Sr2lkrgWBSt x ∨ x = 24 ∨ x = 25 ∨ x = 29 ∨ x = 31

/-- Moving the edge table to a memory that agrees outside the block. -/
theorem sr2lkrgWBE_mv {L : List Sr2lkrgWBEd} {μ μ' : ℕ → ℤ} (hE : Sr2lkrgWBE A μ₄ L μ)
    (hL : A.EDG + 1 + 5 * L.length ≤ A.PB)
    (h : ∀ a, (a < A.PB ∨ A.PB + 41 ≤ a) → μ' a = μ a) : Sr2lkrgWBE A μ₄ L μ' := by
  refine ⟨fun a ha hb => by rw [h a ha]; exact hE.1 a ha hb, fun q hq => ?_⟩
  obtain ⟨e0, e1, e2, e3, e4⟩ := hE.2 q hq
  have hq5 : A.EDG + 1 + 5 * q + 4 < A.PB := by omega
  rw [h _ (Or.inl (by omega)), h _ (Or.inl (by omega)), h _ (Or.inl (by omega)),
    h _ (Or.inl (by omega)), h _ (Or.inl (by omega))]
  exact ⟨e0, e1, e2, e3, e4⟩

/-- The end of a run round. -/
theorem sr2lkrgWB_runFin {c : ℕ} {μ μ' bc out : ℕ → ℤ}
    (hI : Sr2lkrgWBI A kv ka μ₄ base v' j a' g0 c μ) (h : Sr2lnkrtEdVw A.PB 41 μ' bc out)
    (hE : Sr2lkrgWBE A μ₄ (base ++ sr2lkrgWBRun kv ka v' j a' g0 (c + 1)) out)
    (hL : A.EDG + 1 + 5 * (base ++ sr2lkrgWBRun kv ka v' j a' g0 (c + 1)).length ≤ A.PB)
    (b23 : bc 23 = ((base ++ sr2lkrgWBRun kv ka v' j a' g0 (c + 1)).length : ℤ))
    (hk : ∀ x, Sr2lkrgWBK x → bc x = μ (A.PB + x)) :
    sr2lkrgWBIQ A kv ka μ₄ base v' j a' g0 c μ' := by
  have g : ∀ x, x < 41 → x ≠ 34 → Function.update μ' (A.PB + 34) ((c : ℤ) + 1) (A.PB + x) = bc x :=
    fun x hx h34 => by rw [Function.update_of_ne (by omega), h.1 x hx]
  refine ⟨sr2lkrgWB_fin hI.s h (by unfold Sr2lkrgWBSt; omega)
    (fun x hx => hk x (Or.inl hx)), ?_, ?_, ?_, ?_, ?_, by simp,
    sr2lkrgWBE_mv hE hL fun a ha => by rw [Function.update_of_ne (by omega), h.2 a ha]⟩
  · rw [g 23 (by norm_num) (by norm_num), b23]
  · rw [g 24 (by norm_num) (by norm_num), hk 24 (by unfold Sr2lkrgWBK; omega), hI.c24]
  · rw [g 25 (by norm_num) (by norm_num), hk 25 (by unfold Sr2lkrgWBK; omega), hI.c25]
  · rw [g 29 (by norm_num) (by norm_num), hk 29 (by unfold Sr2lkrgWBK; omega), hI.c29]
  · rw [g 31 (by norm_num) (by norm_num), hk 31 (by unfold Sr2lkrgWBK; omega), hI.c31]

set_option maxHeartbeats 4000000 in
/-- **One point of the run.** -/
theorem sr2lkrgWB_runStep (H : Sr2lkrgWBL lim A) (R : Sr2lkrgWBR A kb kr kv ka μ₄) {c n : ℕ}
    (hc : c < n) (hn : g0 + n ≤ A.m)
    (hroom : base.length + (sr2lkrgWBRun kv ka v' j a' g0 n).length ≤ A.NE) {μ : ℕ → ℤ}
    (hI : Sr2lkrgWBI A kv ka μ₄ base v' j a' g0 c μ) :
    sr2lnkreiOk lim.word lim.space A.PB 41 sr2lkrgRunBody μ ∧
      sr2lkrgWBIQ A kv ka μ₄ base v' j a' g0 c (sr2lnkreiRun A.PB sr2lkrgRunBody μ) := by
  have hI' := hI
  obtain ⟨hS, c23, c24, c25, c29, c31, c34, hE⟩ := hI'
  have hS' := hS
  obtain ⟨s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s20, s21, s22⟩ := hS'
  have mm := H.mm; have i3 := H.i3; have r1 := H.r1; have r2 := H.r2; have r3 := H.r3
  have r4 := H.r4; have r5 := H.r5; have sw := H.sw
  have hNW : ∀ x : ℕ, x ≤ lim.space → ((x : ℕ) : ℤ) ≤ lim.word := fun x hx => by
    have : (x : ℤ) ≤ lim.space := by exact_mod_cast hx
    linarith
  have hlen1 := sr2lkrgWB_run_len_le kv ka v' j a' g0 (show c + 1 ≤ n by omega)
  have hsucc := sr2lkrgWB_run_succ kv ka v' j a' g0 c
  have hu : g0 + c < A.m := by omega
  have hlenS : (base ++ sr2lkrgWBRun kv ka v' j a' g0 (c + 1)).length ≤ A.NE := by
    rw [List.length_append]; omega
  have hrd : ∀ a, A.REC ≤ a → a < A.REC + 8 * A.m → μ a = μ₄ a := fun a h1 h2 =>
    hE.1 a (Or.inl (by omega)) (Or.inr (by
      have : (base ++ sr2lkrgWBRun kv ka v' j a' g0 c).length ≤ A.NE := by
        rw [List.length_append]
        have := sr2lkrgWB_run_len_le kv ka v' j a' g0 (show c ≤ n by omega); omega
      omega))
  have h0 : Sr2lnkrtEdVw A.PB 41 μ (fun x => μ (A.PB + x)) μ := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  unfold sr2lkrgRunBody
  refine sr2lnkrtEdVw_insA h0 (.add 35 31 34) (by simp [Sr2lkriIns.offs]) ?_
    fun μ1 bc1 h1 e1 k1 => ?_
  · simp only [Sr2lkriIns.Ok, c31, c34]; exact sr2lkrgWB_okAdd (hNW _ (by omega))
  simp only [Sr2lkriIns.o, Sr2lkriIns.val, c31, c34] at e1 k1
  refine sr2lnkrtEdVw_insA h1 (.mulc 36 35 8) (by simp [Sr2lkriIns.offs]) ?_
    fun μ2 bc2 h2 e2 k2 => ?_
  · simp only [Sr2lkriIns.Ok, e1]
    have := hNW ((g0 + c) * 8) (by omega); push_cast at this ⊢
    refine ⟨by have := hNW 8 (by omega); exact_mod_cast this, ?_⟩
    rw [abs_of_nonneg (by positivity)]; exact this
  simp only [Sr2lkriIns.o, Sr2lkriIns.val, e1] at e2 k2
  refine sr2lnkrtEdVw_insA h2 (.add 36 36 4) (by simp [Sr2lkriIns.offs]) ?_
    fun μ3 bc3 h3 e3 k3 => ?_
  · simp only [Sr2lkriIns.Ok, e2, k2 4 (by norm_num), k1 4 (by norm_num), s4]
    have := hNW ((g0 + c) * 8 + A.REC) (by omega); push_cast at this ⊢
    rw [abs_of_nonneg (by positivity)]; exact this
  simp only [Sr2lkriIns.o, Sr2lkriIns.val, e2, k2 4 (by norm_num), k1 4 (by norm_num), s4] at e3 k3
  have b36 : bc3 36 = ((A.REC + 8 * (g0 + c) : ℕ) : ℤ) := by rw [e3]; push_cast; ring
  refine sr2lnkrtEdVw_insA h3 (.addc 16 36 2) (by simp [Sr2lkriIns.offs]) ?_
    fun μ4 bc4 h4 e4 k4 => ?_
  · simp only [Sr2lkriIns.Ok, b36]; exact sr2lkrgWB_okAddc (hNW _ (by omega))
  simp only [Sr2lkriIns.o, Sr2lkriIns.val, b36] at e4 k4
  refine sr2lnkrtEdVw_ldA h4 37 16 (by norm_num) (by norm_num) (A.REC + 8 * (g0 + c) + 2)
    (by rw [e4]; push_cast; ring) (Or.inl (by omega)) (by omega) fun μ5 bc5 h5 e5 k5 => ?_
  rw [hrd _ (by omega) (by omega), R.w2 _ hu] at e5
  refine sr2lnkrtEdVw_insA h5 (.addc 16 36 3) (by simp [Sr2lkriIns.offs]) ?_
    fun μ6 bc6 h6 e6 k6 => ?_
  · simp only [Sr2lkriIns.Ok, k5 36 (by norm_num), k4 36 (by norm_num), b36]
    exact sr2lkrgWB_okAddc (hNW _ (by omega))
  simp only [Sr2lkriIns.o, Sr2lkriIns.val, k5 36 (by norm_num), k4 36 (by norm_num), b36] at e6 k6
  refine sr2lnkrtEdVw_ldA h6 38 16 (by norm_num) (by norm_num) (A.REC + 8 * (g0 + c) + 3)
    (by rw [e6]; push_cast; ring) (Or.inl (by omega)) (by omega) fun μ7 bc7 h7 e7 k7 => ?_
  rw [hrd _ (by omega) (by omega), R.w3 _ hu] at e7
  have kk7 : ∀ x, Sr2lkrgWBK x ∨ x = 23 → bc7 x = μ (A.PB + x) := fun x hx => by
    unfold Sr2lkrgWBK Sr2lkrgWBSt at hx
    rw [k7 x (by omega), k6 x (by omega), k5 x (by omega), k4 x (by omega), k3 x (by omega),
      k2 x (by omega), k1 x (by omega)]
  have b37 : bc7 37 = kv (g0 + c) := by rw [k7 37 (by norm_num), k6 37 (by norm_num), e5]
  have b24 : bc7 24 = v' := by rw [kk7 24 (by unfold Sr2lkrgWBK; omega), c24]
  have b29 : bc7 29 = a' := by rw [kk7 29 (by unfold Sr2lkrgWBK; omega), c29]
  -- the write
  have hW : ¬ (kv (g0 + c) = v' ∧ ka (g0 + c) = a') →
      sr2lnkreiOk lim.word lim.space A.PB 41 (seqL [sr2lkrgWr]) μ7 ∧
        sr2lkrgWBIQ A kv ka μ₄ base v' j a' g0 c (sr2lnkreiRun A.PB (seqL [sr2lkrgWr]) μ7) := by
    intro hne
    simp only [hne, ↓reduceIte] at hsucc
    have hL : (base ++ sr2lkrgWBRun kv ka v' j a' g0 c).length + 1 ≤ A.NE := by
      have := congrArg List.length hsucc
      simp only [List.length_append, List.length_singleton] at this ⊢
      omega
    refine sr2lkrgWB_wr h7 hE (by rw [kk7 23 (Or.inr rfl), c23]) b24
      (by rw [kk7 25 (by unfold Sr2lkrgWBK; omega), c25]) b37 e7
      (by rw [kk7 20 (by unfold Sr2lkrgWBK Sr2lkrgWBSt; omega), s20])
      (by rw [kk7 10 (by unfold Sr2lkrgWBK Sr2lkrgWBSt; omega), s10]) (by omega) r5 sw
      fun μ8 bc8 out8 h8 hE8 b23 k8 => ?_
    rw [List.append_assoc, ← hsucc] at hE8
    refine sr2lnkrtEdVw_nil (sr2lkrgWB_runFin hI h8 hE8 ?_ ?_ fun x hx => ?_)
    · rw [List.length_append]; omega
    · rw [b23, hsucc]; simp only [List.length_append, List.length_singleton]; push_cast; ring
    · have : x ≠ 23 ∧ x ≠ 39 := by unfold Sr2lkrgWBK Sr2lkrgWBSt at hx; omega
      rw [k8 x this.1 this.2, kk7 x (Or.inl hx)]
  refine sr2lnkrtEdVw_ieqC h7 (by norm_num) (by norm_num) (fun e => ?_) fun e => ?_
  · rw [b37, b24] at e
    have ev : kv (g0 + c) = v' := by exact_mod_cast e
    refine sr2lnkrtEdVw_ieqC h7 (by norm_num) (by norm_num) (fun e' => ?_) fun e' => ?_
    · rw [e7, b29] at e'
      have ea : ka (g0 + c) = a' := by exact_mod_cast e'
      simp only [ev, ea, and_self, ↓reduceIte, List.append_nil] at hsucc
      refine sr2lnkrtEdVw_skip (sr2lnkrtEdVw_nil (sr2lkrgWB_runFin hI h7 (by rw [hsucc]; exact hE)
        (by omega) (by rw [hsucc, kk7 23 (Or.inr rfl), c23])
        fun x hx => kk7 x (Or.inl hx)))
    · rw [e7, b29] at e'
      exact hW fun h => e' (by rw [h.2])
  · rw [b37, b24] at e
    exact hW fun h => e (by rw [h.1])

/-- **The run loop.** -/
theorem sr2lkrgWB_runLoop (H : Sr2lkrgWBL lim A) (R : Sr2lkrgWBR A kb kr kv ka μ₄) {n : ℕ}
    (hn : g0 + n ≤ A.m)
    (hroom : base.length + (sr2lkrgWBRun kv ka v' j a' g0 n).length ≤ A.NE) {μ : ℕ → ℤ}
    (h33 : μ (A.PB + 33) = n)
    (h0 : Sr2lkrgWBI A kv ka μ₄ base v' j a' g0 0 (Function.update μ (A.PB + 34) 0)) :
    sr2lnkreiOk lim.word lim.space A.PB 41 (.loop 34 33 sr2lkrgRunBody) μ ∧
      Sr2lkrgWBI A kv ka μ₄ base v' j a' g0 n (sr2lnkreiRun A.PB (.loop 34 33 sr2lkrgRunBody) μ) ∧
      sr2lnkreiT A.PB (.loop 34 33 sr2lkrgRunBody) μ ≤ 30 + 430 * n := by
  have r1 := H.r1; have r2 := H.r2; have r3 := H.r3; have r4 := H.r4; have r5 := H.r5
  have sw := H.sw
  have hW : ((n : ℕ) : ℤ) + 1 ≤ lim.word := by
    have : (n : ℤ) ≤ lim.space := by exact_mod_cast (by omega : n ≤ lim.space)
    linarith
  obtain ⟨lok, lI, lT⟩ := sr2lnkrtEdLp_run (S := lim.space) (D := 41) (K := 400)
    (fun c μ' => Sr2lkrgWBI A kv ka μ₄ base v' j a' g0 c μ') h33 hW h0
    (fun c hc μ' hI => ⟨(sr2lkrgWB_runStep H R hc hn hroom hI).1, sr2lkrgWB_runT A.PB μ',
      (sr2lkrgWB_runStep H R hc hn hroom hI).2⟩)
  exact ⟨lok, lI, by omega⟩

end Run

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
# Shared-rows 2.8532298: the group edge writer, program B, the donor prefixes (`ModSr2LayKindRamLibGrpWB5`)

Prefix `sr2lkrgWB`. The donor phase `loop 24 2 (loop 25 3 sr2lkrgJBody)` reads its inputs from the
memory `μ₄` before it (`Sr2lkrgWBDn`: pool, POS, GLO, GHI tables as functions `Sr2lkrgWBF`).
The edges of donor `(v', j)` are `sr2lkrgWBDL`, those before row `i` are `sr2lkrgWBLv i`.
* `sr2lkrgWB_jpre`: the prefix of `sr2lkrgJBody` (it reads the two `LOFF` entries);
* `sr2lkrgWB_dpre`: the prefix of `sr2lkrgDonor` (it sets up the run loop).
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset Sr2lnkreiP

/-! ## 1. Sequences with a last element -/

theorem sr2lkrgWB_snocRun (PB : ℕ) : ∀ (l : List Sr2lnkreiP) (q : Sr2lnkreiP) (μ : ℕ → ℤ),
    sr2lnkreiRun PB (seqL (l ++ [q])) μ = sr2lnkreiRun PB q (sr2lnkreiRun PB (seqL l) μ)
  | [], q, μ => rfl
  | p :: l, q, μ => by
    simp only [List.cons_append, seqL, sr2lnkreiRun]; exact sr2lkrgWB_snocRun PB l q _

theorem sr2lkrgWB_snocOk {W : ℤ} {S PB D : ℕ} : ∀ (l : List Sr2lnkreiP) (q : Sr2lnkreiP)
    (μ : ℕ → ℤ), sr2lnkreiOk W S PB D (seqL l) μ →
    sr2lnkreiOk W S PB D q (sr2lnkreiRun PB (seqL l) μ) → sr2lnkreiOk W S PB D (seqL (l ++ [q])) μ
  | [], _, _, _, h => ⟨h, trivial⟩
  | _ :: l, q, _, h, h' => ⟨h.1, sr2lkrgWB_snocOk l q _ h.2 h'⟩

/-! ## 2. The edge lists -/

/-- The functions read by the donor phase. -/
structure Sr2lkrgWBF where
  kv : ℕ → ℕ
  ka : ℕ → ℕ
  ap : ℕ → ℕ
  tix : ℕ → ℕ → ℕ
  glo : ℕ → ℕ
  ghi : ℕ → ℕ

/-- Donor `(v', j)` is enabled. -/
def Sr2lkrgWBEn (A : Sr2lkrgWBA) (μ₄ : ℕ → ℤ) (v' j : ℕ) : Prop :=
  μ₄ (A.LOFF + (v' * A.numJ + j)) < μ₄ (A.LOFF + (v' * A.numJ + j + 1))

instance (A : Sr2lkrgWBA) (μ₄ : ℕ → ℤ) (v' j : ℕ) : Decidable (Sr2lkrgWBEn A μ₄ v' j) := by
  unfold Sr2lkrgWBEn; infer_instance

/-- The sorted point of donor `(v', j)`. -/
def sr2lkrgWBt (F : Sr2lkrgWBF) (v' j : ℕ) : ℕ := F.tix v' (F.ap j)

/-- The edges of donor `(v', j)`. -/
def sr2lkrgWBDL (A : Sr2lkrgWBA) (F : Sr2lkrgWBF) (μ₄ : ℕ → ℤ) (v' j : ℕ) :
    List Sr2lkrgWBEd :=
  if Sr2lkrgWBEn A μ₄ v' j then
    sr2lkrgWBRun F.kv F.ka v' j (F.ap j) (F.glo (sr2lkrgWBt F v' j))
      (F.ghi (sr2lkrgWBt F v' j) - F.glo (sr2lkrgWBt F v' j))
  else []

/-- The edges of the first `k` donors of row `v'`. -/
def sr2lkrgWBLj (A : Sr2lkrgWBA) (F : Sr2lkrgWBF) (μ₄ : ℕ → ℤ) (v' k : ℕ) : List Sr2lkrgWBEd :=
  (List.range k).flatMap (sr2lkrgWBDL A F μ₄ v')

/-- The edges of the first `i` rows. -/
def sr2lkrgWBLv (A : Sr2lkrgWBA) (F : Sr2lkrgWBF) (μ₄ : ℕ → ℤ) (i : ℕ) : List Sr2lkrgWBEd :=
  (List.range i).flatMap fun v' => sr2lkrgWBLj A F μ₄ v' A.numJ

theorem sr2lkrgWB_fm_succ {α : Type*} (f : ℕ → List α) (k : ℕ) :
    (List.range (k + 1)).flatMap f = (List.range k).flatMap f ++ f k := by
  rw [List.range_succ, List.flatMap_append]; simp

theorem sr2lkrgWB_fm_le {α : Type*} (f : ℕ → List α) {k n : ℕ} (h : k ≤ n) :
    ((List.range k).flatMap f).length ≤ ((List.range n).flatMap f).length := by
  induction n with
  | zero => rw [Nat.le_zero.1 h]
  | succ n ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.1 (Nat.lt_succ_of_le h) with h' | rfl
    · rw [sr2lkrgWB_fm_succ, List.length_append]
      exact (ih (by omega)).trans (Nat.le_add_right _ _)
    · exact le_rfl

theorem sr2lkrgWB_pre_le (A : Sr2lkrgWBA) (F : Sr2lkrgWBF) (μ₄ : ℕ → ℤ) {v' k : ℕ}
    (hv : v' < A.numR) (hk : k ≤ A.numJ) :
    (sr2lkrgWBLv A F μ₄ v' ++ sr2lkrgWBLj A F μ₄ v' k).length ≤
      (sr2lkrgWBLv A F μ₄ A.numR).length := by
  have h1 : (sr2lkrgWBLj A F μ₄ v' k).length ≤ (sr2lkrgWBLj A F μ₄ v' A.numJ).length :=
    sr2lkrgWB_fm_le (sr2lkrgWBDL A F μ₄ v') hk
  have h2 := sr2lkrgWB_fm_le (fun v' => sr2lkrgWBLj A F μ₄ v' A.numJ) (show v' + 1 ≤ A.numR by omega)
  rw [sr2lkrgWB_fm_succ, List.length_append] at h2
  rw [List.length_append]
  change (sr2lkrgWBLv A F μ₄ v').length + (sr2lkrgWBLj A F μ₄ v' A.numJ).length ≤
    (sr2lkrgWBLv A F μ₄ A.numR).length at h2
  exact le_trans (by omega) h2

/-- The inputs of the donor phase in the memory `μ₄` before it. -/
structure Sr2lkrgWBDn (A : Sr2lkrgWBA) (F : Sr2lkrgWBF) (μ₄ : ℕ → ℤ) (G : ℕ) : Prop where
  pool : ∀ j < A.numJ, μ₄ (A.POOL + j) = F.ap j
  apl : ∀ j < A.numJ, F.ap j < A.nP
  pos : ∀ v < A.numR, ∀ a < A.nP, μ₄ (A.POS + (v * A.nP + a)) = F.tix v a
  tixl : ∀ v < A.numR, ∀ a < A.nP, F.tix v a < A.m
  glo : ∀ t < A.m, μ₄ (A.GLO + t) = F.glo t
  ghi : ∀ t < A.m, μ₄ (A.GHI + t) = F.ghi t
  le : ∀ t < A.m, F.glo t ≤ F.ghi t
  hm : ∀ t < A.m, F.ghi t ≤ A.m
  hG : ∀ t < A.m, F.ghi t - F.glo t ≤ G
  room : (sr2lkrgWBLv A F μ₄ A.numR).length ≤ A.NE

/-! ## 3. The invariant of the inner loop -/

/-- Before donor `(v', k)`. -/
structure Sr2lkrgWBJ (A : Sr2lkrgWBA) (F : Sr2lkrgWBF) (μ₄ : ℕ → ℤ) (v' k : ℕ) (μ : ℕ → ℤ) :
    Prop where
  s : Sr2lkrgWBS A (fun x => μ (A.PB + x))
  c23 : μ (A.PB + 23) = ((sr2lkrgWBLv A F μ₄ v' ++ sr2lkrgWBLj A F μ₄ v' k).length : ℤ)
  c24 : μ (A.PB + 24) = v'
  c25 : μ (A.PB + 25) = k
  e : Sr2lkrgWBE A μ₄ (sr2lkrgWBLv A F μ₄ v' ++ sr2lkrgWBLj A F μ₄ v' k) μ

section Pre

variable {lim : Limits} {A : Sr2lkrgWBA} {F : Sr2lkrgWBF} {μ₄ : ℕ → ℤ} {G : ℕ}

theorem sr2lkrgWB_edgL (H : Sr2lkrgWBL lim A) (D : Sr2lkrgWBDn A F μ₄ G) {v' k : ℕ}
    (hv : v' < A.numR) (hk : k ≤ A.numJ) :
    A.EDG + 1 + 5 * (sr2lkrgWBLv A F μ₄ v' ++ sr2lkrgWBLj A F μ₄ v' k).length ≤ A.REC := by
  have := sr2lkrgWB_pre_le A F μ₄ hv hk; have := D.room; have := H.i3; omega

/-- Moving the inner invariant along a view. -/
theorem Sr2lkrgWBJ.vw (H : Sr2lkrgWBL lim A) (D : Sr2lkrgWBDn A F μ₄ G) {v' k : ℕ}
    (hv : v' < A.numR) (hk : k ≤ A.numJ) {μ μ' bc : ℕ → ℤ}
    (hJ : Sr2lkrgWBJ A F μ₄ v' k μ) (h : Sr2lnkrtEdVw A.PB 41 μ' bc μ)
    (hb : ∀ x, (Sr2lkrgWBSt x ∨ x = 23 ∨ x = 24 ∨ x = 25) → bc x = μ (A.PB + x)) :
    Sr2lkrgWBJ A F μ₄ v' k μ' := by
  have hL := sr2lkrgWB_edgL H D hv hk
  have r1 := H.r1; have r2 := H.r2; have r3 := H.r3; have r4 := H.r4
  have g : ∀ x, x < 41 → (Sr2lkrgWBSt x ∨ x = 23 ∨ x = 24 ∨ x = 25) →
      μ' (A.PB + x) = μ (A.PB + x) := fun x hx hx' => by rw [h.1 x hx, hb x hx']
  refine ⟨hJ.s.mv fun x hx => g x (by unfold Sr2lkrgWBSt at hx; omega) (Or.inl hx), ?_, ?_, ?_,
    sr2lkrgWBE_mv hJ.e (by omega) fun a ha => h.2 a ha⟩
  · rw [g 23 (by norm_num) (by omega), hJ.c23]
  · rw [g 24 (by norm_num) (by omega), hJ.c24]
  · rw [g 25 (by norm_num) (by omega), hJ.c25]

/-- After the prefix of `sr2lkrgJBody`. -/
def sr2lkrgWBJPQ (A : Sr2lkrgWBA) (F : Sr2lkrgWBF) (μ₄ : ℕ → ℤ) (v' k : ℕ) (μ : ℕ → ℤ) : Prop :=
  Sr2lkrgWBJ A F μ₄ v' k μ ∧ μ (A.PB + 27) = μ₄ (A.LOFF + (v' * A.numJ + k)) ∧
    μ (A.PB + 28) = μ₄ (A.LOFF + (v' * A.numJ + k + 1))

/-- The prefix of `sr2lkrgJBody`. -/
def sr2lkrgWBJPre : List Sr2lnkreiP :=
  [.ins (.mul 26 24 3), .ins (.add 26 26 25), .ins (.add 26 26 8), .ld 27 26,
    .ins (.addc 26 26 1), .ld 28 26]

theorem sr2lkrgWB_jbody_eq :
    sr2lkrgJBody = seqL (sr2lkrgWBJPre ++ [.ite 27 28 sr2lkrgDonor .skip]) := rfl

set_option maxHeartbeats 4000000 in
/-- **The prefix of `sr2lkrgJBody`.** -/
theorem sr2lkrgWB_jpre (H : Sr2lkrgWBL lim A) (D : Sr2lkrgWBDn A F μ₄ G) {v' k : ℕ}
    (hv : v' < A.numR) (hk : k < A.numJ) {μ : ℕ → ℤ} (hJ : Sr2lkrgWBJ A F μ₄ v' k μ) :
    sr2lnkreiOk lim.word lim.space A.PB 41 (seqL sr2lkrgWBJPre) μ ∧
      sr2lkrgWBJPQ A F μ₄ v' k (sr2lnkreiRun A.PB (seqL sr2lkrgWBJPre) μ) := by
  have hJ' := hJ
  obtain ⟨hS, c23, c24, c25, hE⟩ := hJ'
  have hS' := hS
  obtain ⟨s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s20, s21, s22⟩ := hS'
  have i1 := H.i1; have i3 := H.i3; have r1 := H.r1; have r2 := H.r2; have r3 := H.r3
  have r4 := H.r4; have r5 := H.r5; have sw := H.sw
  have hL := sr2lkrgWB_edgL H D hv hk.le
  have hNW : ∀ x : ℕ, x ≤ lim.space → ((x : ℕ) : ℤ) ≤ lim.word := fun x hx => by
    have : (x : ℤ) ≤ lim.space := by exact_mod_cast hx
    linarith
  have hvk : v' * A.numJ + k + 1 ≤ A.numR * A.numJ := by nlinarith
  have hrd : ∀ a, A.LOFF ≤ a → a ≤ A.LOFF + A.numR * A.numJ → μ a = μ₄ a := fun a h1 h2 =>
    hE.1 a (Or.inl (by omega)) (Or.inl (by omega))
  have h0 : Sr2lnkrtEdVw A.PB 41 μ (fun x => μ (A.PB + x)) μ := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  unfold sr2lkrgWBJPre
  refine sr2lnkrtEdVw_insA h0 (.mul 26 24 3) (by simp [Sr2lkriIns.offs]) ?_
    fun μ1 bc1 h1 e1 k1 => ?_
  · simp only [Sr2lkriIns.Ok, c24, s3]; exact sr2lkrgWB_okMul (hNW _ (by nlinarith))
  simp only [Sr2lkriIns.o, Sr2lkriIns.val, c24, s3] at e1 k1
  refine sr2lnkrtEdVw_insA h1 (.add 26 26 25) (by simp [Sr2lkriIns.offs]) ?_
    fun μ2 bc2 h2 e2 k2 => ?_
  · simp only [Sr2lkriIns.Ok, e1, k1 25 (by norm_num), c25]
    have := hNW (v' * A.numJ + k) (by omega); push_cast at this
    rw [abs_of_nonneg (by positivity)]; exact this
  simp only [Sr2lkriIns.o, Sr2lkriIns.val, e1, k1 25 (by norm_num), c25] at e2 k2
  refine sr2lnkrtEdVw_insA h2 (.add 26 26 8) (by simp [Sr2lkriIns.offs]) ?_
    fun μ3 bc3 h3 e3 k3 => ?_
  · simp only [Sr2lkriIns.Ok, e2, k2 8 (by norm_num), k1 8 (by norm_num), s8]
    have := hNW (v' * A.numJ + k + A.LOFF) (by omega); push_cast at this
    rw [abs_of_nonneg (by positivity)]; exact this
  simp only [Sr2lkriIns.o, Sr2lkriIns.val, e2, k2 8 (by norm_num), k1 8 (by norm_num), s8] at e3 k3
  have b26 : bc3 26 = ((A.LOFF + (v' * A.numJ + k) : ℕ) : ℤ) := by rw [e3]; push_cast; ring
  refine sr2lnkrtEdVw_ldA h3 27 26 (by norm_num) (by norm_num) _ b26 (Or.inl (by omega))
    (by omega) fun μ4 bc4 h4 e4 k4 => ?_
  rw [hrd _ (by omega) (by omega)] at e4
  refine sr2lnkrtEdVw_insA h4 (.addc 26 26 1) (by simp [Sr2lkriIns.offs]) ?_
    fun μ5 bc5 h5 e5 k5 => ?_
  · simp only [Sr2lkriIns.Ok, k4 26 (by norm_num), b26]
    exact sr2lkrgWB_okAddc (hNW _ (by omega))
  simp only [Sr2lkriIns.o, Sr2lkriIns.val, k4 26 (by norm_num), b26] at e5 k5
  refine sr2lnkrtEdVw_ldA h5 28 26 (by norm_num) (by norm_num) (A.LOFF + (v' * A.numJ + k) + 1)
    (by rw [e5]; push_cast; ring) (Or.inl (by omega)) (by omega) fun μ6 bc6 h6 e6 k6 => ?_
  rw [hrd _ (by omega) (by omega)] at e6
  refine sr2lnkrtEdVw_nil ⟨hJ.vw H D hv hk.le h6 fun x hx => ?_, ?_, ?_⟩
  · have : x ≠ 26 ∧ x ≠ 27 ∧ x ≠ 28 := by unfold Sr2lkrgWBSt at hx; omega
    rw [k6 x this.2.2, k5 x this.1, k4 x this.2.1, k3 x this.1, k2 x this.1, k1 x this.1]
  · rw [h6.1 27 (by norm_num), k6 27 (by norm_num), k5 27 (by norm_num), e4]
  · rw [h6.1 28 (by norm_num), e6]; congr 1

/-- The prefix of `sr2lkrgDonor`. -/
def sr2lkrgWBDPre : List Sr2lnkreiP :=
  [.ins (.add 16 9 25), .ld 29 16, .ins (.mul 16 24 1), .ins (.add 16 16 29),
    .ins (.add 16 16 5), .ld 30 16, .ins (.add 16 6 30), .ld 31 16, .ins (.add 16 7 30),
    .ld 32 16, .sub 33 32 31]

theorem sr2lkrgWB_donor_eq :
    sr2lkrgDonor = seqL (sr2lkrgWBDPre ++ [.loop 34 33 sr2lkrgRunBody]) := rfl

theorem sr2lkrgWB_run_zero (kv ka : ℕ → ℕ) (v' j a' g0 : ℕ) :
    sr2lkrgWBRun kv ka v' j a' g0 0 = [] := by simp [sr2lkrgWBRun]

/-- After the prefix of `sr2lkrgDonor`: the run loop can start. -/
def sr2lkrgWBDQ (A : Sr2lkrgWBA) (F : Sr2lkrgWBF) (μ₄ : ℕ → ℤ) (v' k : ℕ) (μ : ℕ → ℤ) : Prop :=
  μ (A.PB + 33) = ((F.ghi (sr2lkrgWBt F v' k) - F.glo (sr2lkrgWBt F v' k) : ℕ) : ℤ) ∧
    Sr2lkrgWBI A F.kv F.ka μ₄ (sr2lkrgWBLv A F μ₄ v' ++ sr2lkrgWBLj A F μ₄ v' k) v' k (F.ap k)
      (F.glo (sr2lkrgWBt F v' k)) 0 (Function.update μ (A.PB + 34) 0)

set_option maxHeartbeats 4000000 in
/-- **The prefix of `sr2lkrgDonor`.** -/
theorem sr2lkrgWB_dpre (H : Sr2lkrgWBL lim A) (D : Sr2lkrgWBDn A F μ₄ G) {v' k : ℕ}
    (hv : v' < A.numR) (hk : k < A.numJ) {μ : ℕ → ℤ} (hJ : Sr2lkrgWBJ A F μ₄ v' k μ) :
    sr2lnkreiOk lim.word lim.space A.PB 41 (seqL sr2lkrgWBDPre) μ ∧
      sr2lkrgWBDQ A F μ₄ v' k (sr2lnkreiRun A.PB (seqL sr2lkrgWBDPre) μ) := by
  have hJ' := hJ
  obtain ⟨hS, c23, c24, c25, hE⟩ := hJ'
  have hS' := hS
  obtain ⟨s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s20, s21, s22⟩ := hS'
  have mm := H.mm; have i2 := H.i2; have i3 := H.i3; have r1 := H.r1; have r2 := H.r2
  have r3 := H.r3; have r4 := H.r4; have r5 := H.r5; have sw := H.sw
  have hL := sr2lkrgWB_edgL H D hv hk.le
  have hNW : ∀ x : ℕ, x ≤ lim.space → ((x : ℕ) : ℤ) ≤ lim.word := fun x hx => by
    have : (x : ℤ) ≤ lim.space := by exact_mod_cast hx
    linarith
  have hrd : ∀ a, A.EDG + 1 + 5 * A.NE ≤ a → a < A.PB → μ a = μ₄ a := fun a h1 h2 =>
    hE.1 a (Or.inl h2) (Or.inr (by have := sr2lkrgWB_pre_le A F μ₄ hv hk.le; have := D.room; omega))
  set a' := F.ap k with ha'
  have ha : a' < A.nP := D.apl k hk
  have hix := sr2lkrgWB_ix_lt mm hv ha
  set t := sr2lkrgWBt F v' k with ht
  have htt : F.tix v' a' = t := rfl
  have htm : t < A.m := D.tixl v' hv a' ha
  have hlo := D.le t htm
  have hhm := D.hm t htm
  have h0 : Sr2lnkrtEdVw A.PB 41 μ (fun x => μ (A.PB + x)) μ := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  unfold sr2lkrgWBDPre
  refine sr2lnkrtEdVw_insA h0 (.add 16 9 25) (by simp [Sr2lkriIns.offs]) ?_
    fun μ1 bc1 h1 e1 k1 => ?_
  · simp only [Sr2lkriIns.Ok, s9, c25]; exact sr2lkrgWB_okAdd (hNW _ (by omega))
  simp only [Sr2lkriIns.o, Sr2lkriIns.val, s9, c25] at e1 k1
  refine sr2lnkrtEdVw_ldA h1 29 16 (by norm_num) (by norm_num) (A.POOL + k)
    (by rw [e1]; push_cast; ring) (Or.inl (by omega)) (by omega) fun μ2 bc2 h2 e2 k2 => ?_
  rw [hE.1 _ (Or.inl (by omega)) (Or.inl (by omega)), D.pool k hk] at e2
  refine sr2lnkrtEdVw_insA h2 (.mul 16 24 1) (by simp [Sr2lkriIns.offs]) ?_
    fun μ3 bc3 h3 e3 k3 => ?_
  · simp only [Sr2lkriIns.Ok, k2 24 (by norm_num), k1 24 (by norm_num), c24, k2 1 (by norm_num),
      k1 1 (by norm_num), s1]
    exact sr2lkrgWB_okMul (hNW _ (by nlinarith))
  simp only [Sr2lkriIns.o, Sr2lkriIns.val, k2 24 (by norm_num), k1 24 (by norm_num), c24,
    k2 1 (by norm_num), k1 1 (by norm_num), s1] at e3 k3
  refine sr2lnkrtEdVw_insA h3 (.add 16 16 29) (by simp [Sr2lkriIns.offs]) ?_
    fun μ4 bc4 h4 e4 k4 => ?_
  · simp only [Sr2lkriIns.Ok, e3, k3 29 (by norm_num), e2]
    have := hNW (v' * A.nP + a') (by omega); push_cast at this
    rw [abs_of_nonneg (by positivity)]; exact this
  simp only [Sr2lkriIns.o, Sr2lkriIns.val, e3, k3 29 (by norm_num), e2] at e4 k4
  refine sr2lnkrtEdVw_insA h4 (.add 16 16 5) (by simp [Sr2lkriIns.offs]) ?_
    fun μ5 bc5 h5 e5 k5 => ?_
  · simp only [Sr2lkriIns.Ok, e4, k4 5 (by norm_num), k3 5 (by norm_num), k2 5 (by norm_num),
      k1 5 (by norm_num), s5]
    have := hNW (v' * A.nP + a' + A.POS) (by omega); push_cast at this
    rw [abs_of_nonneg (by positivity)]; exact this
  simp only [Sr2lkriIns.o, Sr2lkriIns.val, e4, k4 5 (by norm_num), k3 5 (by norm_num),
    k2 5 (by norm_num), k1 5 (by norm_num), s5] at e5 k5
  refine sr2lnkrtEdVw_ldA h5 30 16 (by norm_num) (by norm_num) (A.POS + (v' * A.nP + a'))
    (by rw [e5]; push_cast; ring) (Or.inl (by omega)) (by omega) fun μ6 bc6 h6 e6 k6 => ?_
  rw [hrd _ (by omega) (by omega), D.pos v' hv a' ha, htt] at e6
  have kk6 : ∀ x, x ≠ 16 → x ≠ 29 → x ≠ 30 → bc6 x = μ (A.PB + x) := fun x a b c => by
    rw [k6 x c, k5 x a, k4 x a, k3 x a, k2 x b, k1 x a]
  refine sr2lnkrtEdVw_insA h6 (.add 16 6 30) (by simp [Sr2lkriIns.offs]) ?_
    fun μ7 bc7 h7 e7 k7 => ?_
  · simp only [Sr2lkriIns.Ok, kk6 6 (by norm_num) (by norm_num) (by norm_num), s6, e6]
    exact sr2lkrgWB_okAdd (hNW _ (by omega))
  simp only [Sr2lkriIns.o, Sr2lkriIns.val, kk6 6 (by norm_num) (by norm_num) (by norm_num), s6,
    e6] at e7 k7
  refine sr2lnkrtEdVw_ldA h7 31 16 (by norm_num) (by norm_num) (A.GLO + t)
    (by rw [e7]; push_cast; ring) (Or.inl (by omega)) (by omega) fun μ8 bc8 h8 e8 k8 => ?_
  rw [hrd _ (by omega) (by omega), D.glo _ htm] at e8
  refine sr2lnkrtEdVw_insA h8 (.add 16 7 30) (by simp [Sr2lkriIns.offs]) ?_
    fun μ9 bc9 h9 e9 k9 => ?_
  · simp only [Sr2lkriIns.Ok, k8 7 (by norm_num), k7 7 (by norm_num),
      kk6 7 (by norm_num) (by norm_num) (by norm_num), s7, k8 30 (by norm_num),
      k7 30 (by norm_num), e6]
    exact sr2lkrgWB_okAdd (hNW _ (by omega))
  simp only [Sr2lkriIns.o, Sr2lkriIns.val, k8 7 (by norm_num), k7 7 (by norm_num),
    kk6 7 (by norm_num) (by norm_num) (by norm_num), s7, k8 30 (by norm_num),
    k7 30 (by norm_num), e6] at e9 k9
  refine sr2lnkrtEdVw_ldA h9 32 16 (by norm_num) (by norm_num) (A.GHI + t)
    (by rw [e9]; push_cast; ring) (Or.inl (by omega)) (by omega) fun μ10 bc10 h10 e10 k10 => ?_
  rw [hrd _ (by omega) (by omega), D.ghi _ htm] at e10
  have b31 : bc10 31 = F.glo t := by rw [k10 31 (by norm_num), k9 31 (by norm_num), e8]
  refine sr2lnkrtEdVw_subA h10 33 32 31 (by norm_num) (by norm_num) (by norm_num) ?_
    fun μ11 bc11 h11 e11 k11 => ?_
  · rw [e10, b31, abs_le]
    have := hNW (F.ghi t) (by omega)
    constructor <;> push_cast <;> omega
  rw [e10, b31] at e11
  have kk : ∀ x, x ≠ 16 → x ≠ 29 → x ≠ 30 → x ≠ 31 → x ≠ 32 → x ≠ 33 →
      bc11 x = μ (A.PB + x) := fun x a b c d e f => by
    rw [k11 x f, k10 x e, k9 x a, k8 x d, k7 x a, kk6 x a b c]
  have g : ∀ x, x < 41 → x ≠ 34 →
      Function.update μ11 (A.PB + 34) 0 (A.PB + x) = bc11 x := fun x hx h34 => by
    rw [Function.update_of_ne (by omega), h11.1 x hx]
  refine sr2lnkrtEdVw_nil ⟨?_, ⟨sr2lkrgWB_fin hS h11 (by unfold Sr2lkrgWBSt; omega) fun x hx => ?_,
    ?_, ?_, ?_, ?_, ?_, by simp, ?_⟩⟩
  · rw [h11.1 33 (by norm_num), e11, ← ht, Nat.cast_sub hlo]
  · unfold Sr2lkrgWBSt at hx; exact kk x (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega)
  · rw [g 23 (by norm_num) (by norm_num), kk 23 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num), c23, sr2lkrgWB_run_zero, List.append_nil]
  · rw [g 24 (by norm_num) (by norm_num), kk 24 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num), c24]
  · rw [g 25 (by norm_num) (by norm_num), kk 25 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num), c25]
  · rw [g 29 (by norm_num) (by norm_num), k11 29 (by norm_num), k10 29 (by norm_num),
      k9 29 (by norm_num), k8 29 (by norm_num), k7 29 (by norm_num), k6 29 (by norm_num),
      k5 29 (by norm_num), k4 29 (by norm_num), k3 29 (by norm_num), e2]
  · rw [g 31 (by norm_num) (by norm_num), k11 31 (by norm_num), b31]
  · rw [sr2lkrgWB_run_zero, List.append_nil]
    exact sr2lkrgWBE_mv hE (by omega) fun a ha => by
      rw [Function.update_of_ne (by omega), h11.2 a ha]

end Pre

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
# Shared-rows 2.8532298: the group edge writer, program B, the donor loops (`ModSr2LayKindRamLibGrpWB6`)

Prefix `sr2lkrgWB`.
* `sr2lkrgWB_jstep`: one donor `sr2lkrgJBody` (time `≤ 400 + 430 G`);
* `sr2lkrgWB_jLoop`: the inner loop over the donors `j` of row `v'`;
* `sr2lkrgWB_vLoop`: the outer loop over the rows; afterwards the edge table holds
  `sr2lkrgWBLv A F μ₄ numR`.
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset Sr2lnkreiP

/-- The invariant of the outer loop before row `i`. -/
structure Sr2lkrgWBV (A : Sr2lkrgWBA) (F : Sr2lkrgWBF) (μ₄ : ℕ → ℤ) (i : ℕ) (μ : ℕ → ℤ) :
    Prop where
  s : Sr2lkrgWBS A (fun x => μ (A.PB + x))
  c23 : μ (A.PB + 23) = ((sr2lkrgWBLv A F μ₄ i).length : ℤ)
  c24 : μ (A.PB + 24) = i
  e : Sr2lkrgWBE A μ₄ (sr2lkrgWBLv A F μ₄ i) μ

theorem sr2lkrgWB_lj_succ (A : Sr2lkrgWBA) (F : Sr2lkrgWBF) (μ₄ : ℕ → ℤ) (v' k : ℕ) :
    sr2lkrgWBLj A F μ₄ v' (k + 1) = sr2lkrgWBLj A F μ₄ v' k ++ sr2lkrgWBDL A F μ₄ v' k :=
  sr2lkrgWB_fm_succ _ k

theorem sr2lkrgWB_lv_succ (A : Sr2lkrgWBA) (F : Sr2lkrgWBF) (μ₄ : ℕ → ℤ) (i : ℕ) :
    sr2lkrgWBLv A F μ₄ (i + 1) = sr2lkrgWBLv A F μ₄ i ++ sr2lkrgWBLj A F μ₄ i A.numJ :=
  sr2lkrgWB_fm_succ _ i

theorem sr2lkrgWB_lj_zero (A : Sr2lkrgWBA) (F : Sr2lkrgWBF) (μ₄ : ℕ → ℤ) (v' : ℕ) :
    sr2lkrgWBLj A F μ₄ v' 0 = [] := by simp [sr2lkrgWBLj]

theorem sr2lkrgWB_lv_zero (A : Sr2lkrgWBA) (F : Sr2lkrgWBF) (μ₄ : ℕ → ℤ) :
    sr2lkrgWBLv A F μ₄ 0 = [] := by simp [sr2lkrgWBLv]

section Loops

variable {lim : Limits} {A : Sr2lkrgWBA} {F : Sr2lkrgWBF} {kb kr : ℕ → ℕ} {μ₄ : ℕ → ℤ} {G : ℕ}

/-- The end of a donor round. -/
theorem sr2lkrgWB_jfin (H : Sr2lkrgWBL lim A) (D : Sr2lkrgWBDn A F μ₄ G) {v' k : ℕ}
    (hv : v' < A.numR) (hk : k < A.numJ) {μ : ℕ → ℤ} {L : List Sr2lkrgWBEd}
    (hL : L = sr2lkrgWBLv A F μ₄ v' ++ sr2lkrgWBLj A F μ₄ v' (k + 1))
    (hS : Sr2lkrgWBS A (fun x => μ (A.PB + x))) (c23 : μ (A.PB + 23) = (L.length : ℤ))
    (c24 : μ (A.PB + 24) = v') (hE : Sr2lkrgWBE A μ₄ L μ) :
    Sr2lkrgWBJ A F μ₄ v' (k + 1) (Function.update μ (A.PB + 25) ((k : ℤ) + 1)) := by
  subst hL
  have hb := sr2lkrgWB_edgL H D hv (show k + 1 ≤ A.numJ by omega)
  have r1 := H.r1; have r2 := H.r2; have r3 := H.r3; have r4 := H.r4
  refine ⟨hS.mv fun x hx => ?_, ?_, ?_, by simp, sr2lkrgWBE_mv hE (by omega) fun a ha => ?_⟩
  · unfold Sr2lkrgWBSt at hx; exact Function.update_of_ne (by omega) _ _
  · rw [Function.update_of_ne (by omega), c23]
  · rw [Function.update_of_ne (by omega), c24]
  · exact Function.update_of_ne (by omega) _ _

set_option maxHeartbeats 4000000 in
/-- **One donor.** -/
theorem sr2lkrgWB_jstep (H : Sr2lkrgWBL lim A) (R : Sr2lkrgWBR A kb kr F.kv F.ka μ₄)
    (D : Sr2lkrgWBDn A F μ₄ G) {v' k : ℕ} (hv : v' < A.numR) (hk : k < A.numJ) {μ : ℕ → ℤ}
    (hJ : Sr2lkrgWBJ A F μ₄ v' k μ) :
    sr2lnkreiOk lim.word lim.space A.PB 41 sr2lkrgJBody μ ∧
      sr2lnkreiT A.PB sr2lkrgJBody μ ≤ 400 + 430 * G ∧
      Sr2lkrgWBJ A F μ₄ v' (k + 1)
        (Function.update (sr2lnkreiRun A.PB sr2lkrgJBody μ) (A.PB + 25) ((k : ℤ) + 1)) := by
  rw [sr2lkrgWB_jbody_eq]
  obtain ⟨okP, hJP, c27, c28⟩ := sr2lkrgWB_jpre H D hv hk hJ
  rw [sr2lkrgWB_snocRun, sr2lnkrtEdLp_snocT]
  have hTP : sr2lnkreiT A.PB (seqL sr2lkrgWBJPre) μ = 105 := by
    simp [sr2lkrgWBJPre, seqL, sr2lnkreiT, Sr2lkriIns.T]
  rw [hTP]
  set μ' := sr2lnkreiRun A.PB (seqL sr2lkrgWBJPre) μ with hμ'
  by_cases hen : Sr2lkrgWBEn A μ₄ v' k
  · have hlt : μ' (A.PB + 27) < μ' (A.PB + 28) := by rw [c27, c28]; exact hen
    obtain ⟨okD, c33, hI0⟩ := sr2lkrgWB_dpre H D hv hk hJP
    set t := sr2lkrgWBt F v' k
    have htm : t < A.m := D.tixl v' hv _ (D.apl k hk)
    have hDL : sr2lkrgWBDL A F μ₄ v' k = sr2lkrgWBRun F.kv F.ka v' k (F.ap k) (F.glo t)
        (F.ghi t - F.glo t) := by unfold sr2lkrgWBDL; rw [if_pos hen]
    have hLeq : sr2lkrgWBLv A F μ₄ v' ++ sr2lkrgWBLj A F μ₄ v' (k + 1) =
        (sr2lkrgWBLv A F μ₄ v' ++ sr2lkrgWBLj A F μ₄ v' k) ++
          sr2lkrgWBRun F.kv F.ka v' k (F.ap k) (F.glo t) (F.ghi t - F.glo t) := by
      rw [sr2lkrgWB_lj_succ, hDL, List.append_assoc]
    have hroom : (sr2lkrgWBLv A F μ₄ v' ++ sr2lkrgWBLj A F μ₄ v' k).length +
        (sr2lkrgWBRun F.kv F.ka v' k (F.ap k) (F.glo t) (F.ghi t - F.glo t)).length ≤ A.NE := by
      have h1 := sr2lkrgWB_pre_le A F μ₄ hv (show k + 1 ≤ A.numJ by omega)
      rw [hLeq, List.length_append] at h1
      exact h1.trans D.room
    obtain ⟨okL, hIn, hTL⟩ := sr2lkrgWB_runLoop H R
      (show F.glo t + (F.ghi t - F.glo t) ≤ A.m by have := D.le t htm; have := D.hm t htm; omega)
      hroom c33 hI0
    have hTD : sr2lnkreiT A.PB (seqL sr2lkrgWBDPre) μ' = 195 := by
      simp [sr2lkrgWBDPre, seqL, sr2lnkreiT, Sr2lkriIns.T]
    have hGt := D.hG t htm
    simp only [sr2lnkreiOk, sr2lnkreiRun, sr2lnkreiT, hlt, ↓reduceIte]
    rw [sr2lkrgWB_donor_eq, sr2lkrgWB_snocRun, sr2lnkrtEdLp_snocT, hTD]
    refine ⟨sr2lkrgWB_snocOk _ _ _ okP (by
      have hlt' : sr2lnkreiRun A.PB (seqL sr2lkrgWBJPre) μ (A.PB + 27) <
          sr2lnkreiRun A.PB (seqL sr2lkrgWBJPre) μ (A.PB + 28) := hlt
      (try simp only [sr2lnkreiOk, hlt', ↓reduceIte])
      exact sr2lkrgWB_snocOk _ _ _ okD okL), by nlinarith, ?_⟩
    exact sr2lkrgWB_jfin H D hv hk hLeq.symm hIn.s hIn.c23 hIn.c24 hIn.e
  · have hnlt : ¬ μ' (A.PB + 27) < μ' (A.PB + 28) := by rw [c27, c28]; exact hen
    have hDL : sr2lkrgWBDL A F μ₄ v' k = [] := by unfold sr2lkrgWBDL; simp only [hen, ↓reduceIte]
    simp only [sr2lnkreiOk, sr2lnkreiRun, sr2lnkreiT, hnlt, ↓reduceIte]
    refine ⟨sr2lkrgWB_snocOk _ _ _ okP (by
      have hnlt' : ¬ sr2lnkreiRun A.PB (seqL sr2lkrgWBJPre) μ (A.PB + 27) <
          sr2lnkreiRun A.PB (seqL sr2lkrgWBJPre) μ (A.PB + 28) := hnlt
      simp only [sr2lnkreiOk, hnlt', ↓reduceIte]),
      by omega, ?_⟩
    exact sr2lkrgWB_jfin H D hv hk (by rw [sr2lkrgWB_lj_succ, hDL, List.append_nil]) hJP.s
      hJP.c23 hJP.c24 hJP.e



end Loops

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
# Shared-rows 2.8532298: the group edge writer, program B, the whole run (`ModSr2LayKindRamLibGrpWB7`)

Prefix `sr2lkrgWB`. `sr2lkrgWB_bRun`: program `sr2lkrgBP` from a block holding its arguments, over a
memory `μ₀` holding the sorted records (`Sr2lkrgWBR`): the edge table at `EDG` then holds
`sr2lkrgWBLv A F μ₀ numR` (with `F.glo, F.ghi` the run bounds of the sorted keys), `mem[EDG]` its
length; nothing else changes outside the block and the scratch `[POS, GHI + m)`.
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset Sr2lnkreiP

/-! ## 1. Triples -/

/-- Safe, with post `Q` and time `≤ K`. -/
def Sr2lkrgWBTr (W : ℤ) (S PB D : ℕ) (p : Sr2lnkreiP) (μ : ℕ → ℤ) (Q : (ℕ → ℤ) → Prop)
    (K : ℕ) : Prop :=
  sr2lnkreiOk W S PB D p μ ∧ Q (sr2lnkreiRun PB p μ) ∧ sr2lnkreiT PB p μ ≤ K

theorem sr2lkrgWB_trCons {W : ℤ} {S PB D : ℕ} {p : Sr2lnkreiP} {t : List Sr2lnkreiP}
    {μ : ℕ → ℤ} {Q : (ℕ → ℤ) → Prop} {K1 K2 : ℕ} (h1 : sr2lnkreiOk W S PB D p μ)
    (h2 : sr2lnkreiT PB p μ ≤ K1) (h3 : Sr2lkrgWBTr W S PB D (seqL t) (sr2lnkreiRun PB p μ) Q K2) :
    Sr2lkrgWBTr W S PB D (seqL (p :: t)) μ Q (K1 + K2) :=
  ⟨⟨h1, h3.1⟩, h3.2.1, by
    have := h3.2.2; show sr2lnkreiT PB p μ + sr2lnkreiT PB (seqL t) _ ≤ _; omega⟩

theorem sr2lkrgWB_trNil {W : ℤ} {S PB D : ℕ} {μ : ℕ → ℤ} {Q : (ℕ → ℤ) → Prop} (h : Q μ) :
    Sr2lkrgWBTr W S PB D (seqL []) μ Q 0 := ⟨trivial, h, le_rfl⟩

/-! ## 2. The edge lists -/

theorem sr2lkrgWB_lv_nil (A : Sr2lkrgWBA) (F : Sr2lkrgWBF) (μ₄ : ℕ → ℤ) (hJ : A.numJ = 0) :
    ∀ i, sr2lkrgWBLv A F μ₄ i = []
  | 0 => sr2lkrgWB_lv_zero A F μ₄
  | i + 1 => by
    rw [sr2lkrgWB_lv_succ, sr2lkrgWB_lv_nil A F μ₄ hJ i, hJ, sr2lkrgWB_lj_zero]; rfl

theorem sr2lkrgWB_lv_congr (A : Sr2lkrgWBA) (F : Sr2lkrgWBF) {μ μ' : ℕ → ℤ}
    (h : ∀ i ≤ A.numR * A.numJ, μ (A.LOFF + i) = μ' (A.LOFF + i)) :
    ∀ n ≤ A.numR, sr2lkrgWBLv A F μ n = sr2lkrgWBLv A F μ' n := by
  have hDL : ∀ v' < A.numR, ∀ j < A.numJ, sr2lkrgWBDL A F μ v' j = sr2lkrgWBDL A F μ' v' j := by
    intro v' hv j hj
    have : v' * A.numJ + j + 1 ≤ A.numR * A.numJ := by nlinarith
    have hE : Sr2lkrgWBEn A μ v' j ↔ Sr2lkrgWBEn A μ' v' j := by
      unfold Sr2lkrgWBEn; rw [h _ (by omega), h _ (by omega)]
    unfold sr2lkrgWBDL
    by_cases e : Sr2lkrgWBEn A μ v' j
    · rw [if_pos e, if_pos (hE.1 e)]
    · rw [if_neg e, if_neg (mt hE.2 e)]
  have hLj : ∀ v' < A.numR, ∀ k ≤ A.numJ, sr2lkrgWBLj A F μ v' k = sr2lkrgWBLj A F μ' v' k := by
    intro v' hv k
    induction k with
    | zero => intro _; rw [sr2lkrgWB_lj_zero, sr2lkrgWB_lj_zero]
    | succ k ih =>
      intro hk
      rw [sr2lkrgWB_lj_succ, sr2lkrgWB_lj_succ, ih (by omega), hDL v' hv k (by omega)]
  intro n
  induction n with
  | zero => intro _; rw [sr2lkrgWB_lv_zero, sr2lkrgWB_lv_zero]
  | succ n ih =>
    intro hn
    rw [sr2lkrgWB_lv_succ, sr2lkrgWB_lv_succ, ih (by omega), hLj n (by omega) _ le_rfl]

/-! ## 3. The run of program B -/

/-- The argument cells of the block. -/
structure Sr2lkrgWBIn (A : Sr2lkrgWBA) (μ : ℕ → ℤ) : Prop where
  i0 : μ (A.PB + 0) = A.m
  i1 : μ (A.PB + 1) = A.nP
  i2 : μ (A.PB + 2) = A.numR
  i3 : μ (A.PB + 3) = A.numJ
  i4 : μ (A.PB + 4) = A.REC
  i5 : μ (A.PB + 5) = A.POS
  i6 : μ (A.PB + 6) = A.GLO
  i7 : μ (A.PB + 7) = A.GHI
  i8 : μ (A.PB + 8) = A.LOFF
  i9 : μ (A.PB + 9) = A.POOL
  i10 : μ (A.PB + 10) = A.EDG

/-- The inputs of program B in the memory `μ₀`. -/
structure Sr2lkrgWBH0 (A : Sr2lkrgWBA) (F : Sr2lkrgWBF) (kb kr : ℕ → ℕ) (μ₀ : ℕ → ℤ) (G : ℕ) :
    Prop where
  R : Sr2lkrgWBR A kb kr F.kv F.ka μ₀
  pool : ∀ j < A.numJ, μ₀ (A.POOL + j) = F.ap j
  apl : ∀ j < A.numJ, F.ap j < A.nP
  tix : ∀ v < A.numR, ∀ a < A.nP, F.tix v a < A.m ∧ F.kv (F.tix v a) = v ∧ F.ka (F.tix v a) = a
  glo : ∀ t, F.glo t = sr2lkrgGlo (sr2lkrgWBk kb kr) t
  ghi : ∀ t, F.ghi t = sr2lkrgGhi (sr2lkrgWBk kb kr) A.m t
  hG : ∀ t < A.m, F.ghi t - F.glo t ≤ G
  room : (sr2lkrgWBLv A F μ₀ A.numR).length ≤ A.NE

/-- The post of program B. -/
def Sr2lkrgWBPost (A : Sr2lkrgWBA) (F : Sr2lkrgWBF) (μ₀ μ : ℕ → ℤ) : Prop :=
  (∀ a, (a < A.PB ∨ A.PB + 41 ≤ a) → (a < A.POS ∨ A.GHI + A.m ≤ a) →
      (a < A.EDG ∨ A.EDG + 1 + 5 * (sr2lkrgWBLv A F μ₀ A.numR).length ≤ a) → μ a = μ₀ a) ∧
    μ A.EDG = (sr2lkrgWBLv A F μ₀ A.numR).length ∧
    μ (A.PB + 23) = (sr2lkrgWBLv A F μ₀ A.numR).length ∧
    ∀ q (hq : q < (sr2lkrgWBLv A F μ₀ A.numR).length),
      μ (A.EDG + 1 + 5 * q) = ((sr2lkrgWBLv A F μ₀ A.numR)[q].1 : ℤ) ∧
      μ (A.EDG + 1 + 5 * q + 1) = ((sr2lkrgWBLv A F μ₀ A.numR)[q].2.1 : ℤ) ∧
      μ (A.EDG + 1 + 5 * q + 2) = ((sr2lkrgWBLv A F μ₀ A.numR)[q].2.2.1 : ℤ) ∧
      μ (A.EDG + 1 + 5 * q + 3) = ((sr2lkrgWBLv A F μ₀ A.numR)[q].2.2.2 : ℤ) ∧
      μ (A.EDG + 1 + 5 * q + 4) = 0

section Run

variable {lim : Limits} {A : Sr2lkrgWBA} {F : Sr2lkrgWBF} {kb kr : ℕ → ℕ} {μ₀ : ℕ → ℤ} {G : ℕ}

theorem Sr2lkrgWBTr.mono {W : ℤ} {S PB D : ℕ} {p : Sr2lnkreiP} {μ : ℕ → ℤ}
    {Q : (ℕ → ℤ) → Prop} {K K' : ℕ} (h : Sr2lkrgWBTr W S PB D p μ Q K) (hK : K ≤ K') :
    Sr2lkrgWBTr W S PB D p μ Q K' := ⟨h.1, h.2.1, h.2.2.trans hK⟩

/-- The last store `mem[EDG] := |L|`. -/
theorem sr2lkrgWB_bFin (H : Sr2lkrgWBL lim A) {μd μe : ℕ → ℤ} {L : List Sr2lkrgWBEd}
    (hL : L = sr2lkrgWBLv A F μ₀ A.numR) (hroom : A.EDG + 1 + 5 * L.length ≤ A.REC)
    (hS : Sr2lkrgWBS A (fun x => μe (A.PB + x))) (c23 : μe (A.PB + 23) = (L.length : ℤ))
    (hE : Sr2lkrgWBE A μd L μe)
    (hoD : ∀ a, (a < A.PB ∨ A.PB + 41 ≤ a) → (a < A.POS ∨ A.GHI + A.m ≤ a) → μd a = μ₀ a) :
    Sr2lkrgWBTr lim.word lim.space A.PB 41 (seqL [.st 10 23]) μe (Sr2lkrgWBPost A F μ₀) 15 := by
  subst hL
  have r1 := H.r1; have r2 := H.r2; have r3 := H.r3; have r4 := H.r4; have r5 := H.r5
  have s10 : μe (A.PB + 10) = A.EDG := hS.s10
  refine sr2lkrgWB_trCons ?_ le_rfl (sr2lkrgWB_trNil ?_)
  · show 0 ≤ μe (A.PB + 10) ∧ μe (A.PB + 10) < lim.space ∧
      ((μe (A.PB + 10)).toNat < A.PB ∨ A.PB + 41 ≤ (μe (A.PB + 10)).toNat)
    rw [s10, Int.toNat_natCast]
    exact ⟨by positivity, by exact_mod_cast (show A.EDG < lim.space by omega), Or.inl (by omega)⟩
  · show Sr2lkrgWBPost A F μ₀ (Function.update μe (μe (A.PB + 10)).toNat (μe (A.PB + 23)))
    rw [s10, Int.toNat_natCast, c23]
    refine ⟨fun a ha hb hc => ?_, by simp, ?_, fun q hq => ?_⟩
    · rw [Function.update_of_ne (by omega), hE.1 a ha (by omega), hoD a ha hb]
    · rw [Function.update_of_ne (by omega), c23]
    · obtain ⟨e0, e1, e2, e3, e4⟩ := hE.2 q hq
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rw [Function.update_of_ne (by omega)] <;> assumption

theorem sr2lkrgWB_loopWf (b : Sr2lnkreiP) (hb : b.Wf 41) (h12 : 12 ∉ b.wr) (h0 : 0 ∉ b.wr) :
    (Sr2lnkreiP.loop 12 0 b).Wf 41 := ⟨by norm_num, by norm_num, by norm_num, h12, h0, hb⟩

/-- Cell `23` survives the three scans. -/
theorem sr2lkrgWB_keep23 {b : Sr2lnkreiP} (hb : b.Wf 41) (h12 : 12 ∉ b.wr) (h0 : 0 ∉ b.wr)
    (h23 : 23 ∉ b.wr) {μ : ℕ → ℤ}
    (hok : sr2lnkreiOk lim.word lim.space A.PB 41 (.loop 12 0 b) μ) :
    sr2lnkreiRun A.PB (.loop 12 0 b) μ (A.PB + 23) = μ (A.PB + 23) :=
  sr2lnkrei_keep (by norm_num) _ μ (sr2lkrgWB_loopWf b hb h12 h0)
    (by simp [Sr2lnkreiP.wr, h23]) hok


end Run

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
# Shared-rows 2.8532298: the group edge writer charged by the edge count, the donor loops (`ModSr2LayKindRamLibGrpWE1`)

Prefix `sr2lkrgWE1`. The donor loops of program B, with time charged by the edges each donor
writes instead of a uniform group bound `G`:
* `sr2lkrgWE1_lpRun`: a PeIr loop with a per-round time bound `K j`;
* `sr2lkrgWE1_runLen`: a run of `c` points loses at most one point (the donor itself);
* `sr2lkrgWE1_jT`: one donor takes time `≤ 830 + 430·|DL v' k|`;
* `sr2lkrgWE1_jLoop`, `sr2lkrgWE1_vLoop`: the loops, time
  `≤ 30 + (60 + 860·numJ)·numR + 430·|Lv numR|`.
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset Sr2lnkreiP

/-! ## 1. Loops with a per-round time bound -/

/-- **A PeIr loop with an invariant and a per-round time bound.** -/
theorem sr2lkrgWE1_lpRun {W : ℤ} {S PB D c n N : ℕ} {K : ℕ → ℕ} {b : Sr2lnkreiP} {μ : ℕ → ℤ}
    (I : ℕ → (ℕ → ℤ) → Prop) (hn : μ (PB + n) = N) (hW : (N : ℤ) + 1 ≤ W)
    (h0 : I 0 (Function.update μ (PB + c) 0))
    (hs : ∀ j < N, ∀ μ', I j μ' → sr2lnkreiOk W S PB D b μ' ∧ sr2lnkreiT PB b μ' ≤ K j ∧
      I (j + 1) (Function.update (sr2lnkreiRun PB b μ') (PB + c) ((j : ℤ) + 1))) :
    sr2lnkreiOk W S PB D (.loop c n b) μ ∧ I N (sr2lnkreiRun PB (.loop c n b) μ) ∧
      sr2lnkreiT PB (.loop c n b) μ ≤ 30 + ∑ j ∈ range N, (K j + 30) := by
  have key : ∀ j ≤ N, I j (sr2lnkreiIt PB c (sr2lnkreiRun PB b) μ j) := by
    intro j
    induction j with
    | zero => intro _; exact h0
    | succ j ih => intro hj; exact (hs j (by omega) _ (ih (by omega))).2.2
  have hN : (μ (PB + n)).toNat = N := by rw [hn]; simp
  refine ⟨⟨by rw [hN]; exact hW, fun j hj => (hs j (by omega) _ (key j (by omega))).1⟩, ?_, ?_⟩
  · simp only [sr2lnkreiRun, hN]; exact key N le_rfl
  · simp only [sr2lnkreiT, hN]
    have : ∑ j ∈ range N, (sr2lnkreiT PB b (sr2lnkreiIt PB c (sr2lnkreiRun PB b) μ j) + 30) ≤
        ∑ j ∈ range N, (K j + 30) :=
      sum_le_sum fun j hj => by
        have := (hs j (mem_range.1 hj) _ (key j (mem_range.1 hj).le)).2.1
        omega
    omega

/-- A sum of affine terms in the lengths of a flattened list. -/
theorem sr2lkrgWE1_sum_fm {α : Type*} (f : ℕ → List α) (a b : ℕ) : ∀ N : ℕ,
    ∑ j ∈ range N, (a + b * (f j).length) = a * N + b * ((List.range N).flatMap f).length
  | 0 => by simp
  | N + 1 => by
    rw [sum_range_succ, sr2lkrgWE1_sum_fm f a b N, sr2lkrgWB_fm_succ, List.length_append]; ring

/-! ## 2. The length of a run -/

/-- A run of `c` points with distinct points writes at least `c - 1` edges. -/
theorem sr2lkrgWE1_runLen (kv ka : ℕ → ℕ) (v' j a' g0 : ℕ) {n : ℕ}
    (hinj : ∀ s < n, ∀ t < n, kv (g0 + s) = kv (g0 + t) → ka (g0 + s) = ka (g0 + t) → s = t) :
    ∀ c ≤ n, c ≤ (sr2lkrgWBRun kv ka v' j a' g0 c).length + 1 ∧
      ((∀ i < c, ¬(kv (g0 + i) = v' ∧ ka (g0 + i) = a')) →
        c ≤ (sr2lkrgWBRun kv ka v' j a' g0 c).length)
  | 0, _ => ⟨Nat.zero_le _, fun _ => Nat.zero_le _⟩
  | c + 1, hc => by
    obtain ⟨ih1, ih2⟩ := sr2lkrgWE1_runLen kv ka v' j a' g0 hinj c (by omega)
    rw [sr2lkrgWB_run_succ, List.length_append]
    by_cases hP : kv (g0 + c) = v' ∧ ka (g0 + c) = a'
    · rw [if_pos hP, List.length_nil]
      refine ⟨?_, fun h => absurd hP (h c (by omega))⟩
      have := ih2 fun i hi hPi =>
        absurd (hinj i (by omega) c (by omega) (by rw [hPi.1, hP.1]) (by rw [hPi.2, hP.2]))
          (by omega)
      omega
    · rw [if_neg hP, List.length_singleton]
      exact ⟨by omega, fun h => by have := ih2 fun i hi => h i (by omega); omega⟩

/-! ## 3. One donor, charged by its edges -/

section Loops

variable {lim : Limits} {A : Sr2lkrgWBA} {F : Sr2lkrgWBF} {kb kr : ℕ → ℕ} {μ₄ : ℕ → ℤ} {G : ℕ}

set_option maxHeartbeats 4000000 in
/-- **The time of one donor**, by the edges it writes. -/
theorem sr2lkrgWE1_jT (H : Sr2lkrgWBL lim A) (R : Sr2lkrgWBR A kb kr F.kv F.ka μ₄)
    (D : Sr2lkrgWBDn A F μ₄ G) {v' k : ℕ} (hv : v' < A.numR) (hk : k < A.numJ) {μ : ℕ → ℤ}
    (hJ : Sr2lkrgWBJ A F μ₄ v' k μ) :
    sr2lnkreiT A.PB sr2lkrgJBody μ ≤ 830 + 430 * (sr2lkrgWBDL A F μ₄ v' k).length := by
  rw [sr2lkrgWB_jbody_eq]
  obtain ⟨-, hJP, c27, c28⟩ := sr2lkrgWB_jpre H D hv hk hJ
  rw [sr2lnkrtEdLp_snocT]
  have hTP : sr2lnkreiT A.PB (seqL sr2lkrgWBJPre) μ = 105 := by
    simp [sr2lkrgWBJPre, seqL, sr2lnkreiT, Sr2lkriIns.T]
  rw [hTP]
  set μ' := sr2lnkreiRun A.PB (seqL sr2lkrgWBJPre) μ with hμ'
  by_cases hen : Sr2lkrgWBEn A μ₄ v' k
  · have hlt : μ' (A.PB + 27) < μ' (A.PB + 28) := by rw [c27, c28]; exact hen
    obtain ⟨-, c33, hI0⟩ := sr2lkrgWB_dpre H D hv hk hJP
    set t := sr2lkrgWBt F v' k
    have htm : t < A.m := D.tixl v' hv _ (D.apl k hk)
    have hle := D.le t htm
    have hhm := D.hm t htm
    have hDL : sr2lkrgWBDL A F μ₄ v' k = sr2lkrgWBRun F.kv F.ka v' k (F.ap k) (F.glo t)
        (F.ghi t - F.glo t) := by unfold sr2lkrgWBDL; rw [if_pos hen]
    have hLeq : sr2lkrgWBLv A F μ₄ v' ++ sr2lkrgWBLj A F μ₄ v' (k + 1) =
        (sr2lkrgWBLv A F μ₄ v' ++ sr2lkrgWBLj A F μ₄ v' k) ++
          sr2lkrgWBRun F.kv F.ka v' k (F.ap k) (F.glo t) (F.ghi t - F.glo t) := by
      rw [sr2lkrgWB_lj_succ, hDL, List.append_assoc]
    have hroom : (sr2lkrgWBLv A F μ₄ v' ++ sr2lkrgWBLj A F μ₄ v' k).length +
        (sr2lkrgWBRun F.kv F.ka v' k (F.ap k) (F.glo t) (F.ghi t - F.glo t)).length ≤ A.NE := by
      have h1 := sr2lkrgWB_pre_le A F μ₄ hv (show k + 1 ≤ A.numJ by omega)
      rw [hLeq, List.length_append] at h1
      exact h1.trans D.room
    obtain ⟨-, -, hTL⟩ := sr2lkrgWB_runLoop H R
      (show F.glo t + (F.ghi t - F.glo t) ≤ A.m by omega) hroom c33 hI0
    have hTD : sr2lnkreiT A.PB (seqL sr2lkrgWBDPre) μ' = 195 := by
      simp [sr2lkrgWBDPre, seqL, sr2lnkreiT, Sr2lkriIns.T]
    have hlen := (sr2lkrgWE1_runLen F.kv F.ka v' k (F.ap k) (F.glo t)
      (n := F.ghi t - F.glo t) (fun s hs u hu h1 h2 => by
        have := R.inj _ (by omega) _ (by omega) h1 h2; omega) _ le_rfl).1
    simp only [sr2lnkreiT, hlt, ↓reduceIte]
    rw [sr2lkrgWB_donor_eq, sr2lnkrtEdLp_snocT, hTD, hDL]
    omega
  · have hnlt : ¬ μ' (A.PB + 27) < μ' (A.PB + 28) := by rw [c27, c28]; exact hen
    simp only [sr2lnkreiT, hnlt, ↓reduceIte]
    omega

/-- **The inner loop** over the donors of row `v'`, charged by the edges. -/
theorem sr2lkrgWE1_jLoop (H : Sr2lkrgWBL lim A) (R : Sr2lkrgWBR A kb kr F.kv F.ka μ₄)
    (D : Sr2lkrgWBDn A F μ₄ G) {v' : ℕ} (hv : v' < A.numR) {μ : ℕ → ℤ}
    (h3 : μ (A.PB + 3) = A.numJ)
    (h0 : Sr2lkrgWBJ A F μ₄ v' 0 (Function.update μ (A.PB + 25) 0)) :
    sr2lnkreiOk lim.word lim.space A.PB 41 (.loop 25 3 sr2lkrgJBody) μ ∧
      Sr2lkrgWBJ A F μ₄ v' A.numJ (sr2lnkreiRun A.PB (.loop 25 3 sr2lkrgJBody) μ) ∧
      sr2lnkreiT A.PB (.loop 25 3 sr2lkrgJBody) μ ≤
        30 + 860 * A.numJ + 430 * (sr2lkrgWBLj A F μ₄ v' A.numJ).length := by
  have r5 := H.r5; have sw := H.sw; have i2 := H.i2; have i3 := H.i3; have r1 := H.r1
  have r2 := H.r2; have r3 := H.r3; have r4 := H.r4
  have hW : ((A.numJ : ℕ) : ℤ) + 1 ≤ lim.word := by
    have : (A.numJ : ℤ) ≤ lim.space := by exact_mod_cast (by omega : A.numJ ≤ lim.space)
    linarith
  obtain ⟨lok, lI, lT⟩ := sr2lkrgWE1_lpRun (S := lim.space) (D := 41)
    (K := fun k => 830 + 430 * (sr2lkrgWBDL A F μ₄ v' k).length)
    (fun k μ' => Sr2lkrgWBJ A F μ₄ v' k μ') h3 hW h0
    (fun k hk μ' hJ => ⟨(sr2lkrgWB_jstep H R D hv hk hJ).1, sr2lkrgWE1_jT H R D hv hk hJ,
      (sr2lkrgWB_jstep H R D hv hk hJ).2.2⟩)
  refine ⟨lok, lI, ?_⟩
  have e := sr2lkrgWE1_sum_fm (sr2lkrgWBDL A F μ₄ v') 860 430 A.numJ
  have e' : ∑ j ∈ range A.numJ, (830 + 430 * (sr2lkrgWBDL A F μ₄ v' j).length + 30) =
      ∑ j ∈ range A.numJ, (860 + 430 * (sr2lkrgWBDL A F μ₄ v' j).length) :=
    sum_congr rfl fun _ _ => by omega
  rw [e', e] at lT
  unfold sr2lkrgWBLj
  omega

/-- **The outer loop** over the rows (`0 < numJ`), charged by the edges. -/
theorem sr2lkrgWE1_vLoop (H : Sr2lkrgWBL lim A) (R : Sr2lkrgWBR A kb kr F.kv F.ka μ₄)
    (D : Sr2lkrgWBDn A F μ₄ G) (hJ1 : 0 < A.numJ) {μ : ℕ → ℤ}
    (h2 : μ (A.PB + 2) = A.numR)
    (h0 : Sr2lkrgWBV A F μ₄ 0 (Function.update μ (A.PB + 24) 0)) :
    sr2lnkreiOk lim.word lim.space A.PB 41 (.loop 24 2 (.loop 25 3 sr2lkrgJBody)) μ ∧
      Sr2lkrgWBV A F μ₄ A.numR (sr2lnkreiRun A.PB (.loop 24 2 (.loop 25 3 sr2lkrgJBody)) μ) ∧
      sr2lnkreiT A.PB (.loop 24 2 (.loop 25 3 sr2lkrgJBody)) μ ≤
        30 + (60 + 860 * A.numJ) * A.numR + 430 * (sr2lkrgWBLv A F μ₄ A.numR).length := by
  have i1 := H.i1; have i3 := H.i3; have r1 := H.r1; have r2 := H.r2; have r3 := H.r3
  have r4 := H.r4; have r5 := H.r5; have sw := H.sw
  have hRJ : A.numR ≤ A.numR * A.numJ := Nat.le_mul_of_pos_right _ hJ1
  have hW : ((A.numR : ℕ) : ℤ) + 1 ≤ lim.word := by
    have : (A.numR : ℤ) ≤ lim.space := by exact_mod_cast (by omega : A.numR ≤ lim.space)
    linarith
  obtain ⟨lok, lI, lT⟩ := sr2lkrgWE1_lpRun (S := lim.space) (D := 41)
    (K := fun i => 30 + 860 * A.numJ + 430 * (sr2lkrgWBLj A F μ₄ i A.numJ).length)
    (fun i μ' => Sr2lkrgWBV A F μ₄ i μ') h2 hW h0 (fun i hi μ' hV => by
      have hb := sr2lkrgWB_edgL H D hi (Nat.zero_le _)
      have hb' := sr2lkrgWB_edgL H D hi le_rfl
      have hJ0 : Sr2lkrgWBJ A F μ₄ i 0 (Function.update μ' (A.PB + 25) 0) := by
        refine ⟨hV.s.mv fun x hx => ?_, ?_, ?_, by simp, ?_⟩
        · unfold Sr2lkrgWBSt at hx; exact Function.update_of_ne (by omega) _ _
        · rw [Function.update_of_ne (by omega), hV.c23, sr2lkrgWB_lj_zero, List.append_nil]
        · rw [Function.update_of_ne (by omega), hV.c24]
        · rw [sr2lkrgWB_lj_zero, List.append_nil]
          refine sr2lkrgWBE_mv hV.e (by
            rw [sr2lkrgWB_lj_zero, List.append_nil] at hb; omega) fun a ha => ?_
          exact Function.update_of_ne (by omega) _ _
      obtain ⟨jok, jJ, jT⟩ := sr2lkrgWE1_jLoop H R D hi hV.s.s3 hJ0
      refine ⟨jok, jT, ?_⟩
      rw [← sr2lkrgWB_lv_succ] at hb'
      refine ⟨jJ.s.mv fun x hx => ?_, ?_, by simp, sr2lkrgWBE_mv (by
        rw [sr2lkrgWB_lv_succ]; exact jJ.e) (by omega) fun a ha => ?_⟩
      · unfold Sr2lkrgWBSt at hx; exact Function.update_of_ne (by omega) _ _
      · rw [Function.update_of_ne (by omega), jJ.c23, sr2lkrgWB_lv_succ]
      · exact Function.update_of_ne (by omega) _ _)
  refine ⟨lok, lI, ?_⟩
  have e := sr2lkrgWE1_sum_fm (fun i => sr2lkrgWBLj A F μ₄ i A.numJ) (60 + 860 * A.numJ) 430
    A.numR
  have e' : ∑ i ∈ range A.numR, (30 + 860 * A.numJ + 430 * (sr2lkrgWBLj A F μ₄ i A.numJ).length
      + 30) = ∑ i ∈ range A.numR,
        (60 + 860 * A.numJ + 430 * (sr2lkrgWBLj A F μ₄ i A.numJ).length) :=
    sum_congr rfl fun _ _ => by omega
  rw [e', e] at lT
  unfold sr2lkrgWBLv
  rw [Nat.mul_comm (60 + 860 * A.numJ) A.numR] at lT ⊢
  omega

end Loops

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
# Shared-rows 2.8532298: the group edge writer, program A (`ModSr2LayKindRamLibGrpWA`)

Prefix `sr2lkrgWA`. Program A of the writer (`sr2lkrgAP`, ModSr2LayKindRamLibGrpPr) writes the
record `sr2lkrgWAF μ nP BIN ROW u = [BIN[u], ROW[u], u / nP, u % nP, 0, 0, 0, 0]` at `REC + 8u`
for every `u < m`. **`sr2lkrgWA_meets`**: the procedure `sr2lnkrtEdBw 6 5 6 … 13 sr2lkrgAP`
(args `[m, nP, BIN, ROW, REC, PB]`) leaves `Seg μ' REC ((range m).map F).flatten` and changes
nothing outside `[REC, REC + 8m)` and the block `[PB, PB + 14)`.
**`sr2lkrgWA_rows`**: with the frame tables at `BIN`, `ROW`, these rows are
`(sr2lkrgAll numR nP).map (sr2lkrgRec bin row)`.
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset Sr2lnkreiP

/-- The record that program A writes for point `u`. -/
def sr2lkrgWAF (μ : ℕ → ℤ) (nP BIN ROW u : ℕ) : List ℤ :=
  [μ (BIN + u), μ (ROW + u), ((u / nP : ℕ) : ℤ), ((u % nP : ℕ) : ℤ), 0, 0, 0, 0]

/-! ## 1. Two record-word helpers -/

section Help

variable {W : ℤ} {S PB : ℕ} {μ bc out : ℕ → ℤ} {Q : (ℕ → ℤ) → Prop} {t : List Sr2lnkreiP}

/-- `REC[R + f] := TAB[U]`. -/
theorem sr2lkrgWA_aw (h : Sr2lnkrtEdVw PB 14 μ bc out) (tb f : ℕ) (htb : tb < 14)
    {TB U R : ℕ} {val : ℤ} (btb : bc tb = TB) (b6 : bc 6 = U)
    (b10 : bc 10 = R) (hrd : out (TB + U) = val) (hAo : TB + U < PB) (hAS : TB + U < S)
    (hRo : R + f < PB) (hRS : R + f < S) (hW1 : ((TB + U : ℕ) : ℤ) ≤ W)
    (hW2 : ((R + f : ℕ) : ℤ) ≤ W) (hf : (f : ℤ) ≤ W)
    (hk : ∀ μ' bc', Sr2lnkrtEdVw PB 14 μ' bc' (Function.update out (R + f) val) →
      (∀ x, x ≠ 11 → x ≠ 12 → bc' x = bc x) →
      sr2lnkreiOk W S PB 14 (seqL t) μ' ∧ Q (sr2lnkreiRun PB (seqL t) μ')) :
    sr2lnkreiOk W S PB 14 (seqL (sr2lkrgAW tb f :: t)) μ ∧
      Q (sr2lnkreiRun PB (seqL (sr2lkrgAW tb f :: t)) μ) := by
  unfold sr2lkrgAW
  refine sr2lnkrtEdVw_app _ _ _ ?_
  simp only [List.cons_append, List.nil_append]
  refine sr2lnkrtEdVw_insA h (.add 12 tb 6) (by simp [Sr2lkriIns.offs, htb]) ?_
    fun μ1 bc1 h1 e1 k1 => ?_
  · simp only [Sr2lkriIns.Ok, btb, b6]
    rw [abs_of_nonneg (by positivity)]; push_cast at hW1; exact hW1
  simp only [Sr2lkriIns.o, Sr2lkriIns.val, btb, b6] at e1 k1
  refine sr2lnkrtEdVw_ldA h1 11 12 (by norm_num) (by norm_num) (TB + U) (by rw [e1]; push_cast; ring)
    (Or.inl hAo) hAS fun μ2 bc2 h2 e2 k2 => ?_
  have b10' : bc2 10 = R := by rw [k2 10 (by norm_num), k1 10 (by norm_num), b10]
  refine sr2lnkrtEdVw_insA h2 (.addc 12 10 f) (by simp [Sr2lkriIns.offs]) ?_
    fun μ3 bc3 h3 e3 k3 => ?_
  · simp only [Sr2lkriIns.Ok, b10']
    refine ⟨hf, ?_⟩
    rw [abs_of_nonneg (by positivity)]; push_cast at hW2; exact hW2
  simp only [Sr2lkriIns.o, Sr2lkriIns.val, b10'] at e3 k3
  refine sr2lnkrtEdVw_stA h3 12 11 (by norm_num) (by norm_num) (R + f) (by rw [e3]; push_cast; ring)
    (Or.inl hRo) hRS fun μ4 h4 => ?_
  rw [k3 11 (by norm_num), e2, hrd] at h4
  exact hk μ4 bc3 h4 fun x h11 h12 => by rw [k3 x h12, k2 x h11, k1 x h12]

/-- `REC[R + f] := g x`. -/
theorem sr2lkrgWA_ac (h : Sr2lnkrtEdVw PB 14 μ bc out) (x f : ℕ) (hx : x < 14) (hx12 : x ≠ 12)
    {R : ℕ} {X : ℤ} (bx : bc x = X) (b10 : bc 10 = R) (hRo : R + f < PB) (hRS : R + f < S)
    (hW2 : ((R + f : ℕ) : ℤ) ≤ W) (hf : (f : ℤ) ≤ W)
    (hk : ∀ μ' bc', Sr2lnkrtEdVw PB 14 μ' bc' (Function.update out (R + f) X) →
      (∀ y, y ≠ 12 → bc' y = bc y) →
      sr2lnkreiOk W S PB 14 (seqL t) μ' ∧ Q (sr2lnkreiRun PB (seqL t) μ')) :
    sr2lnkreiOk W S PB 14 (seqL (sr2lkrgAC x f :: t)) μ ∧
      Q (sr2lnkreiRun PB (seqL (sr2lkrgAC x f :: t)) μ) := by
  unfold sr2lkrgAC
  refine sr2lnkrtEdVw_app _ _ _ ?_
  simp only [List.cons_append, List.nil_append]
  refine sr2lnkrtEdVw_insA h (.addc 12 10 f) (by simp [Sr2lkriIns.offs]) ?_
    fun μ1 bc1 h1 e1 k1 => ?_
  · simp only [Sr2lkriIns.Ok, b10]
    refine ⟨hf, ?_⟩
    rw [abs_of_nonneg (by positivity)]; push_cast at hW2; exact hW2
  simp only [Sr2lkriIns.o, Sr2lkriIns.val, b10] at e1 k1
  refine sr2lnkrtEdVw_stA h1 12 x (by norm_num) hx (R + f) (by rw [e1]; push_cast; ring)
    (Or.inl hRo) hRS fun μ2 h2 => ?_
  rw [k1 x hx12, bx] at h2
  exact hk μ2 bc1 h2 k1

end Help

/-! ## 2. One point -/

/-- The layout of program A. -/
structure Sr2lkrgWAL (lim : Limits) (PB m nP BIN ROW REC : ℕ) : Prop where
  bin : BIN + m ≤ REC
  row : ROW + m ≤ REC
  rc : REC + 8 * m ≤ PB
  sp : PB + 14 ≤ lim.space
  sw : (lim.space : ℤ) + 1 ≤ lim.word
  np : m = 0 ∨ 0 < nP

/-- The invariant before point `u`. -/
structure Sr2lkrgWAI (PB m nP BIN ROW REC : ℕ) (μ₀ : ℕ → ℤ) (u : ℕ) (μ : ℕ → ℤ) : Prop where
  c0 : μ (PB + 0) = m
  c1 : μ (PB + 1) = nP
  c2 : μ (PB + 2) = BIN
  c3 : μ (PB + 3) = ROW
  c4 : μ (PB + 4) = REC
  c6 : μ (PB + 6) = u
  c7 : μ (PB + 7) = ((u / nP : ℕ) : ℤ)
  c9 : μ (PB + 9) = ((u % nP : ℕ) : ℤ)
  c13 : μ (PB + 13) = 0
  o1 : ∀ a, (a < PB ∨ PB + 14 ≤ a) → (a < REC ∨ REC + 8 * u ≤ a) → μ a = μ₀ a
  o2 : ∀ s < u, ∀ f < 8, μ (REC + 8 * s + f) = (sr2lkrgWAF μ₀ nP BIN ROW s).getD f 0

/-- The next point: `(u + 1) / n`, `(u + 1) % n`. -/
theorem sr2lkrgWA_nx {n : ℕ} (hn : 0 < n) (u : ℕ) :
    (u % n + 1 = n → (u + 1) / n = u / n + 1 ∧ (u + 1) % n = 0) ∧
      (u % n + 1 ≠ n → (u + 1) / n = u / n ∧ (u + 1) % n = u % n + 1) := by
  have h1 := Nat.mod_add_div u n
  have h2 := Nat.mod_lt u hn
  refine ⟨fun h => (Nat.div_mod_unique hn).2 ⟨?_, hn⟩, fun h => (Nat.div_mod_unique hn).2 ⟨?_, ?_⟩⟩
  · rw [Nat.mul_add, Nat.mul_one]; omega
  · omega
  · omega

theorem sr2lkrgWA_bodyT (PB : ℕ) (μ : ℕ → ℤ) : sr2lnkreiT PB sr2lkrgABody μ ≤ 400 := by
  simp only [sr2lkrgABody, sr2lkrgAW, sr2lkrgAC, sr2lkrgANx, seqL, sr2lnkreiT, Sr2lkriIns.T]
  split_ifs <;> omega

/-- The invariant after point `u` (before the counter increment). -/
def sr2lkrgWAQ (PB m nP BIN ROW REC : ℕ) (μ₀ : ℕ → ℤ) (u : ℕ) (μ : ℕ → ℤ) : Prop :=
  Sr2lkrgWAI PB m nP BIN ROW REC μ₀ (u + 1) (Function.update μ (PB + 6) ((u : ℤ) + 1))

section Step

variable {lim : Limits} {PB m nP BIN ROW REC : ℕ} {μ₀ : ℕ → ℤ}

set_option maxHeartbeats 4000000 in
/-- **One point.** -/
theorem sr2lkrgWA_step (H : Sr2lkrgWAL lim PB m nP BIN ROW REC) {u : ℕ} (hu : u < m)
    {μ : ℕ → ℤ} (hI : Sr2lkrgWAI PB m nP BIN ROW REC μ₀ u μ) :
    sr2lnkreiOk lim.word lim.space PB 14 sr2lkrgABody μ ∧
      sr2lkrgWAQ PB m nP BIN ROW REC μ₀ u (sr2lnkreiRun PB sr2lkrgABody μ) := by
  obtain ⟨c0, c1, c2, c3, c4, c6, c7, c9, c13, o1, o2⟩ := hI
  obtain ⟨hbin, hrow, hrec, hsp, hsw, hnp⟩ := H
  have hn : 0 < nP := by rcases hnp with h | h <;> omega
  have hNW : ∀ x : ℕ, x ≤ lim.space → (x : ℤ) ≤ lim.word := fun x hx => by
    have : (x : ℤ) ≤ lim.space := by exact_mod_cast hx
    linarith
  have hdiv : u / nP ≤ u := Nat.div_le_self u nP
  have hmod : u % nP < nP := Nat.mod_lt u hn
  have hmodle : u % nP ≤ u := Nat.mod_le u nP
  have h8 : 8 * u + 8 ≤ 8 * m := by omega
  set R := REC + 8 * u with hR
  have hR8 : R + 8 ≤ PB := by omega
  have hRW : ∀ f : ℕ, f < 8 → ((R + f : ℕ) : ℤ) ≤ lim.word := fun f hf => hNW _ (by omega)
  have hfW : ∀ f : ℕ, f < 8 → (f : ℤ) ≤ lim.word := fun f hf => hNW _ (by omega)
  have h0 : Sr2lnkrtEdVw PB 14 μ (fun x => μ (PB + x)) μ := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  unfold sr2lkrgABody
  -- the address
  refine sr2lnkrtEdVw_insA h0 (.mulc 10 6 8) (by simp [Sr2lkriIns.offs]) ?_
    fun μ1 bc1 h1 e1 k1 => ?_
  · simp only [Sr2lkriIns.Ok, c6]
    refine ⟨by have := hNW 8 (by omega); exact_mod_cast this, ?_⟩
    rw [abs_of_nonneg (by positivity)]
    have := hNW (u * 8) (by omega); push_cast at this; exact this
  simp only [Sr2lkriIns.o, Sr2lkriIns.val, c6] at e1 k1
  refine sr2lnkrtEdVw_insA h1 (.add 10 10 4) (by simp [Sr2lkriIns.offs]) ?_
    fun μ2 bc2 h2 e2 k2 => ?_
  · simp only [Sr2lkriIns.Ok, e1, k1 4 (by norm_num), c4]
    rw [abs_of_nonneg (by positivity)]
    have := hNW (REC + 8 * u) (by omega); push_cast at this ⊢; linarith
  simp only [Sr2lkriIns.o, Sr2lkriIns.val, e1, k1 4 (by norm_num), c4] at e2 k2
  have b10 : bc2 10 = ((R : ℕ) : ℤ) := by rw [e2, hR]; push_cast; ring
  have kA : ∀ x, x ≠ 10 → bc2 x = μ (PB + x) := fun x h => by rw [k2 x h, k1 x h]
  -- word 0: BIN[u]
  refine sr2lkrgWA_aw h2 2 0 (by norm_num) (TB := BIN) (U := u) (R := R)
    (val := μ₀ (BIN + u)) (by rw [kA 2 (by norm_num), c2]) (by rw [kA 6 (by norm_num), c6]) b10
    (o1 _ (Or.inl (by omega)) (Or.inl (by omega))) (by omega) (by omega) (by omega) (by omega)
    (hNW _ (by omega)) (hRW 0 (by norm_num)) (hfW 0 (by norm_num)) fun μ3 bc3 h3 k3 => ?_
  have kB : ∀ x, x ≠ 10 → x ≠ 11 → x ≠ 12 → bc3 x = μ (PB + x) := fun x a b c => by
    rw [k3 x b c, kA x a]
  have b10' : ∀ bc' : ℕ → ℤ, (∀ x, x ≠ 11 → x ≠ 12 → bc' x = bc2 x) → bc' 10 = ((R : ℕ) : ℤ) :=
    fun bc' h => by rw [h 10 (by norm_num) (by norm_num), b10]
  -- word 1: ROW[u]
  refine sr2lkrgWA_aw h3 3 1 (by norm_num) (TB := ROW) (U := u) (R := R)
    (val := μ₀ (ROW + u)) (by rw [kB 3 (by norm_num) (by norm_num) (by norm_num), c3])
    (by rw [kB 6 (by norm_num) (by norm_num) (by norm_num), c6]) (b10' bc3 k3)
    (by rw [Function.update_of_ne (by omega)]; exact o1 _ (Or.inl (by omega)) (Or.inl (by omega)))
    (by omega) (by omega) (by omega) (by omega)
    (hNW _ (by omega)) (hRW 1 (by norm_num)) (hfW 1 (by norm_num)) fun μ4 bc4 h4 k4 => ?_
  have kC : ∀ x, x ≠ 10 → x ≠ 11 → x ≠ 12 → bc4 x = μ (PB + x) := fun x a b c => by
    rw [k4 x b c, kB x a b c]
  have b10C : ∀ bc' : ℕ → ℤ, (∀ x, x ≠ 12 → bc' x = bc4 x) → bc' 10 = ((R : ℕ) : ℤ) :=
    fun bc' h => by rw [h 10 (by norm_num), b10' bc4 fun x a b => by rw [k4 x a b, k3 x a b]]
  -- words 2..7
  refine sr2lkrgWA_ac h4 7 2 (by norm_num) (by norm_num) (X := ((u / nP : ℕ) : ℤ))
    (by rw [kC 7 (by norm_num) (by norm_num) (by norm_num), c7]) (b10C bc4 fun _ _ => rfl)
    (by omega) (by omega) (hRW 2 (by norm_num)) (hfW 2 (by norm_num)) fun μ5 bc5 h5 k5 => ?_
  refine sr2lkrgWA_ac h5 9 3 (by norm_num) (by norm_num) (X := ((u % nP : ℕ) : ℤ))
    (by rw [k5 9 (by norm_num), kC 9 (by norm_num) (by norm_num) (by norm_num), c9])
    (b10C bc5 k5) (by omega) (by omega) (hRW 3 (by norm_num)) (hfW 3 (by norm_num))
    fun μ6 bc6 h6 k6 => ?_
  have k6' : ∀ x, x ≠ 12 → bc6 x = bc4 x := fun x a => by rw [k6 x a, k5 x a]
  refine sr2lkrgWA_ac h6 13 4 (by norm_num) (by norm_num) (X := 0)
    (by rw [k6' 13 (by norm_num), kC 13 (by norm_num) (by norm_num) (by norm_num), c13])
    (b10C bc6 k6') (by omega) (by omega) (hRW 4 (by norm_num)) (hfW 4 (by norm_num))
    fun μ7 bc7 h7 k7 => ?_
  have k7' : ∀ x, x ≠ 12 → bc7 x = bc4 x := fun x a => by rw [k7 x a, k6' x a]
  refine sr2lkrgWA_ac h7 13 5 (by norm_num) (by norm_num) (X := 0)
    (by rw [k7' 13 (by norm_num), kC 13 (by norm_num) (by norm_num) (by norm_num), c13])
    (b10C bc7 k7') (by omega) (by omega) (hRW 5 (by norm_num)) (hfW 5 (by norm_num))
    fun μ8 bc8 h8 k8 => ?_
  have k8' : ∀ x, x ≠ 12 → bc8 x = bc4 x := fun x a => by rw [k8 x a, k7' x a]
  refine sr2lkrgWA_ac h8 13 6 (by norm_num) (by norm_num) (X := 0)
    (by rw [k8' 13 (by norm_num), kC 13 (by norm_num) (by norm_num) (by norm_num), c13])
    (b10C bc8 k8') (by omega) (by omega) (hRW 6 (by norm_num)) (hfW 6 (by norm_num))
    fun μ9 bc9 h9 k9 => ?_
  have k9' : ∀ x, x ≠ 12 → bc9 x = bc4 x := fun x a => by rw [k9 x a, k8' x a]
  refine sr2lkrgWA_ac h9 13 7 (by norm_num) (by norm_num) (X := 0)
    (by rw [k9' 13 (by norm_num), kC 13 (by norm_num) (by norm_num) (by norm_num), c13])
    (b10C bc9 k9') (by omega) (by omega) (hRW 7 (by norm_num)) (hfW 7 (by norm_num))
    fun μ10 bc10 h10 k10 => ?_
  have kD : ∀ x, x ≠ 10 → x ≠ 11 → x ≠ 12 → bc10 x = μ (PB + x) := fun x a b c => by
    rw [k10 x c, k9' x c, kC x a b c]
  -- the memory outside
  set out := Function.update (Function.update (Function.update (Function.update
    (Function.update (Function.update (Function.update (Function.update μ
    (R + 0) (μ₀ (BIN + u))) (R + 1) (μ₀ (ROW + u))) (R + 2) ((u / nP : ℕ) : ℤ))
    (R + 3) ((u % nP : ℕ) : ℤ)) (R + 4) 0) (R + 5) 0) (R + 6) 0) (R + 7) 0 with hout
  have hO1 : ∀ a, (a < PB ∨ PB + 14 ≤ a) → (a < REC ∨ REC + 8 * (u + 1) ≤ a) → out a = μ₀ a := by
    intro a ha hb
    simp only [hout]
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
    exact o1 a ha (by omega)
  have hO2 : ∀ s < u + 1, ∀ f < 8, out (REC + 8 * s + f) = (sr2lkrgWAF μ₀ nP BIN ROW s).getD f 0 := by
    intro s hs f hf
    rcases Nat.lt_succ_iff_lt_or_eq.1 hs with hs | rfl
    · simp only [hout]
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
      exact o2 s hs f hf
    · rw [← hR]
      interval_cases f <;> simp [hout, sr2lkrgWAF]
  -- the next point
  have hfin : ∀ μ' bc', Sr2lnkrtEdVw PB 14 μ' bc' out → (∀ x, x ≠ 7 → x ≠ 9 → bc' x = bc10 x) →
      bc' 7 = (((u + 1) / nP : ℕ) : ℤ) → bc' 9 = (((u + 1) % nP : ℕ) : ℤ) →
      sr2lkrgWAQ PB m nP BIN ROW REC μ₀ u μ' := by
    intro μ' bc' h' k' e7 e9
    have g : ∀ x, x < 14 → x ≠ 6 → Function.update μ' (PB + 6) ((u : ℤ) + 1) (PB + x) = bc' x :=
      fun x hx h6 => by rw [Function.update_of_ne (by omega), h'.1 x hx]
    have gs : ∀ x, x < 14 → x ≠ 6 → x ≠ 7 → x ≠ 9 → x ≠ 10 → x ≠ 11 → x ≠ 12 →
        Function.update μ' (PB + 6) ((u : ℤ) + 1) (PB + x) = μ (PB + x) := fun x a b c d e f g' => by
      rw [g x a b, k' x c d, kD x e f g']
    refine ⟨?_, ?_, ?_, ?_, ?_, by simp, ?_, ?_, ?_, fun a ha hb => ?_, fun s hs f hf => ?_⟩
    · rw [gs 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), c0]
    · rw [gs 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), c1]
    · rw [gs 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), c2]
    · rw [gs 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), c3]
    · rw [gs 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), c4]
    · rw [g 7 (by norm_num) (by norm_num), e7]
    · rw [g 9 (by norm_num) (by norm_num), e9]
    · rw [gs 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), c13]
    · rw [Function.update_of_ne (by omega), h'.2 a ha]; exact hO1 a ha hb
    · rw [Function.update_of_ne (by omega), h'.2 _ (Or.inl (by nlinarith))]; exact hO2 s hs f hf
  -- advance `(v, a)`
  have b9 : bc10 9 = ((u % nP : ℕ) : ℤ) := by
    rw [kD 9 (by norm_num) (by norm_num) (by norm_num), c9]
  have b7 : bc10 7 = ((u / nP : ℕ) : ℤ) := by
    rw [kD 7 (by norm_num) (by norm_num) (by norm_num), c7]
  have b1 : bc10 1 = nP := by rw [kD 1 (by norm_num) (by norm_num) (by norm_num), c1]
  obtain ⟨nx1, nx2⟩ := sr2lkrgWA_nx hn u
  unfold sr2lkrgANx
  refine sr2lnkrtEdVw_app _ _ _ ?_
  simp only [List.cons_append, List.nil_append]
  refine sr2lnkrtEdVw_insA h10 (.addc 9 9 1) (by simp [Sr2lkriIns.offs]) ?_
    fun μ11 bc11 h11 e11 k11 => ?_
  · simp only [Sr2lkriIns.Ok, b9]
    refine ⟨hfW 1 (by norm_num), ?_⟩
    rw [abs_of_nonneg (by positivity)]
    have := hNW (u % nP + 1) (by omega); push_cast at this; exact this
  simp only [Sr2lkriIns.o, Sr2lkriIns.val, b9] at e11 k11
  refine sr2lnkrtEdVw_ieqC h11 (by norm_num) (by norm_num) (fun e => ?_) fun e => ?_
  · rw [e11, k11 1 (by norm_num), b1] at e
    have e' : u % nP + 1 = nP := by exact_mod_cast e
    obtain ⟨d1, d2⟩ := nx1 e'
    refine sr2lnkrtEdVw_app _ _ _ ?_
    simp only [List.cons_append, List.nil_append]
    refine sr2lnkrtEdVw_insA h11 (.cst 9 0) (by simp [Sr2lkriIns.offs])
      (by simp only [Sr2lkriIns.Ok]; exact le_trans (by norm_num) (hfW 1 (by norm_num)))
      fun μ12 bc12 h12 e12 k12 => ?_
    simp only [Sr2lkriIns.o, Sr2lkriIns.val] at e12 k12
    refine sr2lnkrtEdVw_insA h12 (.addc 7 7 1) (by simp [Sr2lkriIns.offs]) ?_
      fun μ13 bc13 h13 e13 k13 => ?_
    · simp only [Sr2lkriIns.Ok, k12 7 (by norm_num), k11 7 (by norm_num), b7]
      refine ⟨hfW 1 (by norm_num), ?_⟩
      rw [abs_of_nonneg (by positivity)]
      have := hNW (u / nP + 1) (by omega); push_cast at this; exact this
    simp only [Sr2lkriIns.o, Sr2lkriIns.val, k12 7 (by norm_num), k11 7 (by norm_num), b7]
      at e13 k13
    refine sr2lnkrtEdVw_nil (hfin μ13 bc13 h13 (fun x a b => by rw [k13 x a, k12 x b, k11 x b])
      (by rw [e13, d1]; push_cast; ring) (by rw [k13 9 (by norm_num), e12, d2]))
  · rw [e11, k11 1 (by norm_num), b1] at e
    have e' : u % nP + 1 ≠ nP := fun h => e (by exact_mod_cast h)
    obtain ⟨d1, d2⟩ := nx2 e'
    refine sr2lnkrtEdVw_skip (sr2lnkrtEdVw_nil (hfin μ11 bc11 h11 (fun x a b => k11 x b)
      (by rw [k11 7 (by norm_num), b7, d1]) (by rw [e11, d2]; push_cast; ring)))

end Step

/-! ## 3. The program -/

section Run

variable {lim : Limits} {PB m nP BIN ROW REC : ℕ} {μ₀ : ℕ → ℤ}

set_option maxHeartbeats 4000000 in
/-- **Program A (block level)**, from the arguments at `PB + 0 … PB + 4`. -/
theorem sr2lkrgWA_run (H : Sr2lkrgWAL lim PB m nP BIN ROW REC) {μ : ℕ → ℤ}
    (a0 : μ (PB + 0) = m) (a1 : μ (PB + 1) = nP) (a2 : μ (PB + 2) = BIN) (a3 : μ (PB + 3) = ROW)
    (a4 : μ (PB + 4) = REC) (hout : ∀ a, a < PB ∨ PB + 14 ≤ a → μ a = μ₀ a) :
    sr2lnkreiOk lim.word lim.space PB 14 sr2lkrgAP μ ∧
      ((∀ a, (a < PB ∨ PB + 14 ≤ a) → (a < REC ∨ REC + 8 * m ≤ a) →
          sr2lnkreiRun PB sr2lkrgAP μ a = μ₀ a) ∧
        ∀ s < m, ∀ f < 8, sr2lnkreiRun PB sr2lkrgAP μ (REC + 8 * s + f) =
          (sr2lkrgWAF μ₀ nP BIN ROW s).getD f 0) ∧
      sr2lnkreiT PB sr2lkrgAP μ ≤ 60 + 430 * m := by
  have hsw := H.sw; have hrec := H.rc; have hsp := H.sp
  have hW1 : (1 : ℤ) ≤ lim.word := by linarith [(Nat.cast_nonneg lim.space : (0:ℤ) ≤ _)]
  have hm : ((m : ℕ) : ℤ) + 1 ≤ lim.word := by
    have : (m : ℤ) ≤ lim.space := by exact_mod_cast (by omega : m ≤ lim.space)
    linarith
  set μ3 := sr2lnkreiRun PB (.ins (.cst 9 0)) (sr2lnkreiRun PB (.ins (.cst 7 0))
    (sr2lnkreiRun PB (.ins (.cst 13 0)) μ)) with hμ3
  have e3 : ∀ x, μ3 x = if x = PB + 9 then 0 else if x = PB + 7 then 0 else
      if x = PB + 13 then 0 else μ x := by
    intro x
    simp only [hμ3, sr2lnkreiRun, sr2lkriStep, Sr2lkriIns.o, Sr2lkriIns.val, Function.update_apply]
    split_ifs <;> simp_all
  have g3 : ∀ x, x ≠ 9 → x ≠ 7 → x ≠ 13 → μ3 (PB + x) = μ (PB + x) := by
    intro x h1 h2 h3
    rw [e3]; simp only [show PB + x ≠ PB + 9 by omega, show PB + x ≠ PB + 7 by omega,
      show PB + x ≠ PB + 13 by omega, ↓reduceIte]
  have hm3 : μ3 (PB + 0) = m := by rw [g3 0 (by norm_num) (by norm_num) (by norm_num), a0]
  have u6 : ∀ x, x ≠ 6 → Function.update μ3 (PB + 6) 0 (PB + x) = μ3 (PB + x) :=
    fun x hx => Function.update_of_ne (by omega) _ _
  have hI0 : Sr2lkrgWAI PB m nP BIN ROW REC μ₀ 0 (Function.update μ3 (PB + 6) 0) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, by simp, ?_, ?_, ?_, fun a ha _ => ?_, fun s hs => absurd hs (by omega)⟩
    · rw [u6 0 (by norm_num), hm3]
    · rw [u6 1 (by norm_num), g3 1 (by norm_num) (by norm_num) (by norm_num), a1]
    · rw [u6 2 (by norm_num), g3 2 (by norm_num) (by norm_num) (by norm_num), a2]
    · rw [u6 3 (by norm_num), g3 3 (by norm_num) (by norm_num) (by norm_num), a3]
    · rw [u6 4 (by norm_num), g3 4 (by norm_num) (by norm_num) (by norm_num), a4]
    · rw [u6 7 (by norm_num), e3]; simp
    · rw [u6 9 (by norm_num), e3]; simp
    · rw [u6 13 (by norm_num), e3]; simp
    · rw [Function.update_of_ne (by omega), e3]
      simp only [show a ≠ PB + 9 by omega, show a ≠ PB + 7 by omega, show a ≠ PB + 13 by omega,
        ↓reduceIte]
      exact hout a ha
  obtain ⟨lok, lI, lT⟩ := sr2lnkrtEdLp_run (S := lim.space) (D := 14) (K := 400)
    (fun u μ' => Sr2lkrgWAI PB m nP BIN ROW REC μ₀ u μ') hm3 hm hI0
    (fun u hu μ' hI => ⟨(sr2lkrgWA_step H hu hI).1, sr2lkrgWA_bodyT PB μ',
      (sr2lkrgWA_step H hu hI).2⟩)
  have hRun : sr2lnkreiRun PB sr2lkrgAP μ = sr2lnkreiRun PB (.loop 6 0 sr2lkrgABody) μ3 := rfl
  have hT : sr2lnkreiT PB sr2lkrgAP μ = 10 + (10 + (10 + (sr2lnkreiT PB
      (.loop 6 0 sr2lkrgABody) μ3 + 0))) := rfl
  refine ⟨⟨by simp [sr2lnkreiOk, Sr2lkriIns.Ok]; omega,
    ⟨by simp [sr2lnkreiOk, Sr2lkriIns.Ok]; omega,
    ⟨by simp [sr2lnkreiOk, Sr2lkriIns.Ok]; omega, ⟨lok, trivial⟩⟩⟩⟩, ⟨?_, ?_⟩, ?_⟩
  · intro a ha hb; rw [hRun]; exact lI.o1 a ha hb
  · intro s hs f hf; rw [hRun]; exact lI.o2 s hs f hf
  · rw [hT]; omega

end Run


/-! ## 4. The procedure -/

section Meets

variable {lim : Limits} {P : Program} {dp : ℕ}

/-- **Program A as a procedure.** Args `[m, nP, BIN, ROW, REC, PB]`. -/
theorem sr2lkrgWA_meets {p iDiv iPow iLog PB m nP BIN ROW REC : ℕ} {μ : ℕ → ℤ}
    (hp : P[p]? = some (sr2lnkrtEdBw 6 5 6 iDiv iPow iLog 13 sr2lkrgAP))
    (hdiv : P[iDiv]? = some srDivNatBody) (hpow : P[iPow]? = some paPow2Body)
    (hlog : P[iLog]? = some srLog2Body) (H : Sr2lkrgWAL lim PB m nP BIN ROW REC)
    (hd : dp < lim.depth) :
    Meets lim P p dp [(m : ℤ), (nP : ℤ), (BIN : ℤ), (ROW : ℤ), (REC : ℤ), (PB : ℤ)] μ
      (200 + 430 * m) fun _ μ' =>
        (∀ a, (a < PB ∨ PB + 14 ≤ a) → (a < REC ∨ REC + 8 * m ≤ a) → μ' a = μ a) ∧
        Seg μ' REC ((List.range m).map (sr2lkrgWAF μ nP BIN ROW)).flatten := by
  set args : List ℤ := [(m : ℤ), (nP : ℤ), (BIN : ℤ), (ROW : ℤ), (REC : ℤ), (PB : ℤ)] with hargs
  obtain ⟨hok, ⟨ho1, ho2⟩, hT⟩ := sr2lkrgWA_run (μ₀ := μ) H (μ := sr2lnkrtEdIn PB args μ)
    (sr2lnkrtEd_in_get (by simp [hargs])) (sr2lnkrtEd_in_get (by simp [hargs]))
    (sr2lnkrtEd_in_get (by simp [hargs])) (sr2lnkrtEd_in_get (by simp [hargs]))
    (sr2lnkrtEd_in_get (by simp [hargs])) (fun a ha => sr2lnkrtEd_in_out (by simp [hargs]; omega))
  have := H.sp; have := H.sw
  refine (sr2lnkrtEdBw_meets hp hdiv hpow hlog (by simp [hargs]) (by norm_num) (by simp [hargs])
    le_rfl (D := 14) (by norm_num) (by norm_num) (by omega) (by linarith) hd sr2lkrgA_wf hok).mono
    ?_ ?_
  · unfold sr2lnkrtEdBwT; omega
  · rintro res μ' ⟨rfl, -⟩
    refine ⟨ho1, sr2lkrt_seg_rows _ (fun _ => rfl) m ho2⟩

end Meets

/-! ## 5. The rows are the point records -/

theorem sr2lkrgWA_fm_get {α β : Type*} (g : α → List β) {k : ℕ} (hk : 0 < k)
    (hg : ∀ x, (g x).length = k) :
    ∀ (L : List α) (i : ℕ), (L.flatMap g)[i]? = (L[i / k]?).bind fun x => (g x)[i % k]?
  | [], i => by simp
  | x :: L, i => by
    rw [List.flatMap_cons]
    rcases Nat.lt_or_ge i k with h | h
    · rw [List.getElem?_append_left (by rw [hg]; exact h), Nat.div_eq_of_lt h,
        Nat.mod_eq_of_lt h]
      simp
    · rw [List.getElem?_append_right (by rw [hg]; exact h), hg, sr2lkrgWA_fm_get g hk hg L,
        Nat.div_eq_sub_div hk h, Nat.mod_eq_sub_mod h]
      simp

theorem sr2lkrgWA_all_get {numR nP : ℕ} (hn : 0 < nP) (u : ℕ) :
    (sr2lkrgAll numR nP)[u]? = if h : u < numR * nP then
      some (⟨u / nP, (Nat.div_lt_iff_lt_mul hn).2 h⟩, ⟨u % nP, Nat.mod_lt u hn⟩) else none := by
  unfold sr2lkrgAll
  rw [sr2lkrgWA_fm_get _ hn (fun v => by simp)]
  split_ifs with h
  · have h1 : u / nP < numR := (Nat.div_lt_iff_lt_mul hn).2 h
    rw [List.getElem?_eq_getElem (by simpa using h1)]
    simp [List.getElem?_eq_getElem (show u % nP < ((List.finRange nP).map _).length by
      simpa using Nat.mod_lt u hn)]
  · have h1 : ¬ u / nP < numR := fun h' => h (by
      have := (Nat.div_lt_iff_lt_mul hn).1 h'; exact this)
    rw [List.getElem?_eq_none (by simpa using h1)]
    rfl

/-- **Program A's rows are the point records.** -/
theorem sr2lkrgWA_rows {numR nP : ℕ} (bin row : Fin numR × Fin nP → ℕ) {μ : ℕ → ℤ} {BIN ROW : ℕ}
    (hB : ∀ (v : Fin numR) (a : Fin nP), μ (BIN + (v.val * nP + a.val)) = (bin (v, a) : ℤ))
    (hR : ∀ (v : Fin numR) (a : Fin nP), μ (ROW + (v.val * nP + a.val)) = (row (v, a) : ℤ)) :
    (List.range (numR * nP)).map (sr2lkrgWAF μ nP BIN ROW) =
      (sr2lkrgAll numR nP).map (sr2lkrgRec bin row) := by
  rcases Nat.eq_zero_or_pos nP with h0 | hn
  · subst h0
    have : sr2lkrgAll numR 0 = [] := List.eq_nil_of_length_eq_zero (by
      rw [sr2lkrg_all_length]; simp)
    simp [this]
  refine List.ext_getElem? fun u => ?_
  rw [List.getElem?_map, List.getElem?_map, sr2lkrgWA_all_get hn]
  split_ifs with h
  · rw [List.getElem?_range h]
    simp only [Option.map_some, sr2lkrgWAF, sr2lkrgRec]
    have e : u / nP * nP + u % nP = u := Nat.div_add_mod' u nP
    have hb := hB ⟨u / nP, (Nat.div_lt_iff_lt_mul hn).2 h⟩ ⟨u % nP, Nat.mod_lt u hn⟩
    have hr := hR ⟨u / nP, (Nat.div_lt_iff_lt_mul hn).2 h⟩ ⟨u % nP, Nat.mod_lt u hn⟩
    simp only [e] at hb hr
    rw [hb, hr]
  · rw [List.getElem?_eq_none (by simpa using h)]; rfl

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
# Shared-rows 2.8532298: the group edge writer, the math bridge (`ModSr2LayKindRamLibGrpWM`)

Prefix `sr2lkrgWM`. The sorted points `srt = sr2lkrgSrt bin row` give the number functions of
program B (`sr2lkrgWMF`). `sr2lkrgWM_Lv`: B's edge list `sr2lkrgWBLv` is `sr2lkrgEL` as numbers.
`sr2lkrgWM_runLen`: the run of sorted point `t` is its group.
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

/-- A number function of a list of points (`0` past the end). -/
def sr2lkrgWMf {numR nP : ℕ} (l : List (Fin numR × Fin nP)) (g : Fin numR × Fin nP → ℕ)
    (u : ℕ) : ℕ :=
  ((l[u]?).map g).getD 0

theorem sr2lkrgWM_f_eq {numR nP : ℕ} {l : List (Fin numR × Fin nP)} {g : Fin numR × Fin nP → ℕ}
    {u : ℕ} (hu : u < l.length) : sr2lkrgWMf l g u = g l[u] := by
  simp [sr2lkrgWMf, List.getElem?_eq_getElem hu]

theorem sr2lkrgWM_fm_congr {α β : Type*} {f g : α → List β} :
    ∀ {l : List α}, (∀ x ∈ l, f x = g x) → l.flatMap f = l.flatMap g
  | [], _ => rfl
  | x :: l, h => by
    rw [List.flatMap_cons, List.flatMap_cons, h x (by simp),
      sr2lkrgWM_fm_congr fun y hy => h y (by simp [hy])]

theorem sr2lkrgWM_take_drop {α : Type*} (l : List α) (d : α) {g n : ℕ}
    (h : g + n ≤ l.length) :
    (l.drop g).take n = (List.range n).map fun i => l.getD (g + i) d := by
  apply List.ext_getElem
  · simp; omega
  · intro i h1 h2
    simp only [List.getElem_take, List.getElem_drop, List.getElem_map, List.getElem_range]
    rw [List.getD_eq_getElem _ _ (by simp at h2; omega)]

/-- An edge as numbers. -/
def sr2lkrgWMed {numR numJ nP : ℕ} (x : Sr2lcEdge numR numJ nP) : Sr2lkrgWBEd :=
  (x.1.val, x.2.1.val, x.2.2.1.val, x.2.2.2.val)

section Bridge

variable {numR numI numJ w nP : ℕ} (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nP)
  (bin row : Fin numR × Fin nP → ℕ)

/-- Word 0 of sorted record `u`. -/
def sr2lkrgWMkb (u : ℕ) : ℕ := sr2lkrgWMf (sr2lkrgSrt bin row) bin u

/-- Word 1 of sorted record `u`. -/
def sr2lkrgWMkr (u : ℕ) : ℕ := sr2lkrgWMf (sr2lkrgSrt bin row) row u

/-- The number functions of program B. -/
def sr2lkrgWMF : Sr2lkrgWBF where
  kv := sr2lkrgWMf (sr2lkrgSrt bin row) fun P => P.1.val
  ka := sr2lkrgWMf (sr2lkrgSrt bin row) fun P => P.2.val
  ap := fun j => if h : j < numJ then (π ⟨j, h⟩).val else 0
  tix := fun v a => if h : v < numR ∧ a < nP then
    (sr2lkrgSrt bin row).idxOf (⟨v, h.1⟩, ⟨a, h.2⟩) else 0
  glo := sr2lkrgGlo (sr2lkrgWBk (sr2lkrgWMkb bin row) (sr2lkrgWMkr bin row))
  ghi := sr2lkrgGhi (sr2lkrgWBk (sr2lkrgWMkb bin row) (sr2lkrgWMkr bin row)) (numR * nP)

theorem sr2lkrgWM_key {u : ℕ} (hu : u < (sr2lkrgSrt bin row).length) :
    sr2lkrgWBk (sr2lkrgWMkb bin row) (sr2lkrgWMkr bin row) u =
      sr2lkrgKey bin row (sr2lkrgSrt bin row)[u] := by
  unfold sr2lkrgWBk sr2lkrgWMkb sr2lkrgWMkr sr2lkrgKey
  rw [sr2lkrgWM_f_eq hu, sr2lkrgWM_f_eq hu]

/-- **The group of sorted point `t` is the slice of its run.** -/
theorem sr2lkrgWM_grp {t : ℕ} (ht : t < (sr2lkrgSrt bin row).length) :
    sr2lkrgGrp bin row (sr2lkrgSrt bin row)[t] =
      ((sr2lkrgSrt bin row).drop ((sr2lkrgWMF π bin row).glo t)).take
        ((sr2lkrgWMF π bin row).ghi t - (sr2lkrgWMF π bin row).glo t) := by
  have h := sr2lkrg_slice (sr2lkrgWBk (sr2lkrgWMkb bin row) (sr2lkrgWMkr bin row))
    (sr2lkrgSrt bin row) (sr2lkrgKey bin row) (sr2lkrg_srt_pairwise bin row) ht
    (fun u hu => sr2lkrgWM_key bin row hu)
  rw [sr2lkrg_srt_length] at h
  exact h


/-- **One donor.** -/
theorem sr2lkrgWM_DL (A : Sr2lkrgWBA) (μ₀ : ℕ → ℤ) (v' : Fin numR) (j : Fin numJ)
    (hEn : (inst.L v' j).Nonempty ↔ Sr2lkrgWBEn A μ₀ v' j) :
    sr2lkrgWBDL A (sr2lkrgWMF π bin row) μ₀ v' j =
      (sr2lkrgDL inst π bin row v' j).map sr2lkrgWMed := by
  set srt := sr2lkrgSrt bin row with hsrt
  have hl : srt.length = numR * nP := sr2lkrg_srt_length bin row
  unfold sr2lkrgWBDL sr2lkrgDL
  by_cases hL : (inst.L v' j).Nonempty
  · rw [if_pos (hEn.1 hL), if_pos hL]
    set D : Fin numR × Fin nP := (v', π j) with hD
    have hap : (sr2lkrgWMF π bin row).ap j = (π j).val := dif_pos j.2
    have hmem : D ∈ srt := sr2lkrg_mem_srt bin row D
    set t := srt.idxOf D with ht
    have htl : t < srt.length := List.idxOf_lt_length_of_mem hmem
    have htD : srt[t] = D := List.getElem_idxOf htl
    have htix : sr2lkrgWBt (sr2lkrgWMF π bin row) v' j = t := by
      unfold sr2lkrgWBt; rw [hap]
      show (if h : v'.val < numR ∧ (π j).val < nP then
        srt.idxOf (⟨v'.val, h.1⟩, ⟨(π j).val, h.2⟩) else 0) = t
      rw [dif_pos ⟨v'.2, (π j).2⟩]
    have hgrp := sr2lkrgWM_grp π bin row htl
    rw [htD] at hgrp
    have hlo := sr2lkrg_glo_le (sr2lkrgWBk (sr2lkrgWMkb bin row) (sr2lkrgWMkr bin row)) t
    have hhi := (sr2lkrg_ghi_facts (sr2lkrgWBk (sr2lkrgWMkb bin row) (sr2lkrgWMkr bin row))
      (show t < numR * nP by omega)).2.1
    set g0 := (sr2lkrgWMF π bin row).glo t with hg0
    set n := (sr2lkrgWMF π bin row).ghi t - (sr2lkrgWMF π bin row).glo t with hn
    have hgn : g0 + n ≤ srt.length := by
      have : (sr2lkrgWMF π bin row).ghi t ≤ numR * nP := hhi
      have : g0 ≤ t := hlo
      omega
    rw [hgrp, sr2lkrgWM_take_drop srt D hgn, htix, hap, List.filter_map, List.map_map,
      List.map_map]
    unfold sr2lkrgWBRun
    rw [← hg0]
    have hsel : ∀ i ∈ List.range n, g0 + i < srt.length := fun i hi => by
      rw [List.mem_range] at hi; omega
    have hkv : ∀ i ∈ List.range n, (sr2lkrgWMF π bin row).kv (g0 + i) =
        (srt.getD (g0 + i) D).1.val := fun i hi => by
      show sr2lkrgWMf srt _ _ = _
      rw [sr2lkrgWM_f_eq (hsel i hi), List.getD_eq_getElem _ _ (hsel i hi)]
    have hka : ∀ i ∈ List.range n, (sr2lkrgWMF π bin row).ka (g0 + i) =
        (srt.getD (g0 + i) D).2.val := fun i hi => by
      show sr2lkrgWMf srt _ _ = _
      rw [sr2lkrgWM_f_eq (hsel i hi), List.getD_eq_getElem _ _ (hsel i hi)]
    rw [List.filter_congr (q := (fun R => decide (R ≠ D)) ∘ fun i => srt.getD (g0 + i) D)
      (fun i hi => by
        simp only [Function.comp, hkv i hi, hka i hi, hD, ne_eq, Prod.ext_iff, Fin.ext_iff])]
    refine List.map_congr_left fun i hi => ?_
    have hi' := (List.mem_filter.1 hi).1
    simp only [Function.comp, sr2lkrgWMed, hkv i hi', hka i hi']
  · rw [if_neg (mt hEn.2 hL), if_neg hL]; rfl

/-- **B's edge list is the edge list.** -/
theorem sr2lkrgWM_Lv (A : Sr2lkrgWBA) (μ₀ : ℕ → ℤ) (hJ : A.numJ = numJ)
    (hEn : ∀ (v' : Fin numR) (j : Fin numJ), (inst.L v' j).Nonempty ↔ Sr2lkrgWBEn A μ₀ v' j) :
    sr2lkrgWBLv A (sr2lkrgWMF π bin row) μ₀ numR =
      (sr2lkrgEL inst π bin row).map sr2lkrgWMed := by
  have e1 : List.range numR = (List.finRange numR).map Fin.val :=
    List.map_coe_finRange_eq_range.symm
  have e2 : List.range numJ = (List.finRange numJ).map Fin.val :=
    List.map_coe_finRange_eq_range.symm
  unfold sr2lkrgWBLv sr2lkrgEL
  rw [List.map_flatMap, e1, List.flatMap_map]
  refine sr2lkrgWM_fm_congr fun v' _ => ?_
  unfold sr2lkrgWBLj
  rw [List.map_flatMap, hJ, e2, List.flatMap_map]
  exact sr2lkrgWM_fm_congr fun j _ => sr2lkrgWM_DL inst π bin row A μ₀ v' j (hEn v' j)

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
# Shared-rows 2.8532298: the group edge writer charged by the edge count, program B (`ModSr2LayKindRamLibGrpWE2`)

Prefix `sr2lkrgWE2`. `sr2lkrgWE2_bRun`: the run of program B (as `sr2lkrgWB_bRun`), with time
`sr2lkrgWE2T A L = 300 + 1100·m + 1000·(numR·numJ + L)` where `L = |sr2lkrgWBLv A F μ₀ numR|`
is the number of edges written. `sr2lkrgWE2_meets`: B as a procedure (as `sr2lkrgWB_meets`).
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset Sr2lnkreiP

/-- The time of program B, charged by the number `L` of edges. -/
def sr2lkrgWE2T (A : Sr2lkrgWBA) (L : ℕ) : ℕ :=
  300 + 1100 * A.m + 1000 * (A.numR * A.numJ + L)

section Run

variable {lim : Limits} {A : Sr2lkrgWBA} {F : Sr2lkrgWBF} {kb kr : ℕ → ℕ} {μ₀ : ℕ → ℤ} {G : ℕ}

set_option maxHeartbeats 4000000 in
/-- **The run of program B**, charged by the edges. -/
theorem sr2lkrgWE2_bRun (H : Sr2lkrgWBL lim A) (H0 : Sr2lkrgWBH0 A F kb kr μ₀ G) {μ : ℕ → ℤ}
    (hIn : Sr2lkrgWBIn A μ) (hout : ∀ a, (a < A.PB ∨ A.PB + 41 ≤ a) → μ a = μ₀ a) :
    Sr2lkrgWBTr lim.word lim.space A.PB 41 sr2lkrgBP μ (Sr2lkrgWBPost A F μ₀)
      (sr2lkrgWE2T A (sr2lkrgWBLv A F μ₀ A.numR).length) := by
  have mm := H.mm; have i1 := H.i1; have i2 := H.i2; have i3 := H.i3; have r1 := H.r1
  have r2 := H.r2; have r3 := H.r3; have r4 := H.r4; have r5 := H.r5; have sw := H.sw
  have R := H0.R
  have hNW : ∀ x : ℕ, x ≤ lim.space → ((x : ℕ) : ℤ) ≤ lim.word := fun x hx => by
    have : (x : ℤ) ≤ lim.space := by exact_mod_cast hx
    linarith
  have c8 : ((8 : ℕ) : ℤ) ≤ lim.word := hNW 8 (by omega)
  have c1 : ((1 : ℕ) : ℤ) ≤ lim.word := hNW 1 (by omega)
  have c0 : ((0 : ℕ) : ℤ) ≤ lim.word := hNW 0 (by omega)
  -- the constants
  set μa := Function.update (Function.update (Function.update (Function.update μ (A.PB + 20) 0)
    (A.PB + 21) 1) (A.PB + 22) 8) (A.PB + 23) 0 with hμa
  have ga : ∀ x, x ≠ 20 → x ≠ 21 → x ≠ 22 → x ≠ 23 → μa (A.PB + x) = μ (A.PB + x) :=
    fun x a b c d => by
      rw [hμa, Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
  have hSa : Sr2lkrgWBS A (fun x => μa (A.PB + x)) :=
    ⟨by rw [ga 0 (by omega) (by omega) (by omega) (by omega), hIn.i0],
      by rw [ga 1 (by omega) (by omega) (by omega) (by omega), hIn.i1],
      by rw [ga 2 (by omega) (by omega) (by omega) (by omega), hIn.i2],
      by rw [ga 3 (by omega) (by omega) (by omega) (by omega), hIn.i3],
      by rw [ga 4 (by omega) (by omega) (by omega) (by omega), hIn.i4],
      by rw [ga 5 (by omega) (by omega) (by omega) (by omega), hIn.i5],
      by rw [ga 6 (by omega) (by omega) (by omega) (by omega), hIn.i6],
      by rw [ga 7 (by omega) (by omega) (by omega) (by omega), hIn.i7],
      by rw [ga 8 (by omega) (by omega) (by omega) (by omega), hIn.i8],
      by rw [ga 9 (by omega) (by omega) (by omega) (by omega), hIn.i9],
      by rw [ga 10 (by omega) (by omega) (by omega) (by omega), hIn.i10],
      by simp [hμa], by simp [hμa], by simp [hμa]⟩
  have ha23 : μa (A.PB + 23) = 0 := by simp [hμa]
  have houta : ∀ a, (a < A.PB ∨ A.PB + 41 ≤ a) → μa a = μ₀ a := fun a ha => by
    rw [hμa, Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega), Function.update_of_ne (by omega), hout a ha]
  -- the scans
  set L := (sr2lkrgWBLv A F μ₀ A.numR).length with hLL
  set Y := A.numR * A.numJ with hY
  refine Sr2lkrgWBTr.mono (K := 10 + (10 + (10 + (10 + ((30 + 230 * A.m) + ((30 + 430 * A.m) +
      ((30 + 430 * A.m) + ((42 + 920 * Y + 430 * L) + 15)))))))) ?_
    (by unfold sr2lkrgWE2T; omega)
  unfold sr2lkrgBP
  refine sr2lkrgWB_trCons (show ((0 : ℕ) : ℤ) ≤ _ from c0) le_rfl ?_
  refine sr2lkrgWB_trCons (show ((1 : ℕ) : ℤ) ≤ _ from c1) le_rfl ?_
  refine sr2lkrgWB_trCons (show ((8 : ℕ) : ℤ) ≤ _ from c8) le_rfl ?_
  refine sr2lkrgWB_trCons (show ((0 : ℕ) : ℤ) ≤ _ from c0) le_rfl ?_
  have e : sr2lnkreiRun A.PB (.ins (.cst 23 0)) (sr2lnkreiRun A.PB (.ins (.cst 22 8))
      (sr2lnkreiRun A.PB (.ins (.cst 21 1)) (sr2lnkreiRun A.PB (.ins (.cst 20 0)) μ))) = μa := by
    simp only [sr2lnkreiRun, sr2lkriStep, Sr2lkriIns.o, Sr2lkriIns.val, hμa]; norm_cast
  rw [e]
  obtain ⟨pok, hP, pT⟩ := sr2lkrgWB_posLoop H R hSa houta
  refine sr2lkrgWB_trCons pok pT ?_
  set μb := sr2lnkreiRun A.PB (.loop 12 0 sr2lkrgPosBody) μa with hμb
  have Rb : Sr2lkrgWBR A kb kr F.kv F.ka μb :=
    R.mv fun a h1 h2 => hP.out a (Or.inl (by omega)) (Or.inl (by omega))
  obtain ⟨gok, hG', gT⟩ := sr2lkrgWB_gloLoop H Rb hP.s fun _ _ => rfl
  refine sr2lkrgWB_trCons gok gT ?_
  set μc := sr2lnkreiRun A.PB (.loop 12 0 sr2lkrgGloBody) μb with hμc
  have Rc : Sr2lkrgWBR A kb kr F.kv F.ka μc :=
    Rb.mv fun a h1 h2 => hG'.out a (Or.inl (by omega)) (Or.inl (by omega))
  obtain ⟨hok, hH, hT⟩ := sr2lkrgWB_ghiLoop H Rc hG'.s fun _ _ => rfl
  refine sr2lkrgWB_trCons hok hT ?_
  set μd := sr2lnkreiRun A.PB (.loop 12 0 sr2lkrgGhiBody) μc with hμd
  have Rd : Sr2lkrgWBR A kb kr F.kv F.ka μd :=
    Rc.mv fun a h1 h2 => hH.out a (Or.inl (by omega)) (Or.inl (by omega))
  have hd23 : μd (A.PB + 23) = 0 := by
    rw [hμd, sr2lkrgWB_keep23 (by simp [sr2lkrgGhiBody, seqL, Sr2lnkreiP.Wf, Sr2lkriIns.offs])
      (by simp [sr2lkrgGhiBody, seqL, Sr2lnkreiP.wr, Sr2lkriIns.o])
      (by simp [sr2lkrgGhiBody, seqL, Sr2lnkreiP.wr, Sr2lkriIns.o])
      (by simp [sr2lkrgGhiBody, seqL, Sr2lnkreiP.wr, Sr2lkriIns.o]) hok,
      hμc, sr2lkrgWB_keep23 (by simp [sr2lkrgGloBody, seqL, Sr2lnkreiP.Wf, Sr2lkriIns.offs])
      (by simp [sr2lkrgGloBody, seqL, Sr2lnkreiP.wr, Sr2lkriIns.o])
      (by simp [sr2lkrgGloBody, seqL, Sr2lnkreiP.wr, Sr2lkriIns.o])
      (by simp [sr2lkrgGloBody, seqL, Sr2lnkreiP.wr, Sr2lkriIns.o]) gok,
      hμb, sr2lkrgWB_keep23 (by simp [sr2lkrgPosBody, seqL, Sr2lnkreiP.Wf, Sr2lkriIns.offs])
      (by simp [sr2lkrgPosBody, seqL, Sr2lnkreiP.wr, Sr2lkriIns.o])
      (by simp [sr2lkrgPosBody, seqL, Sr2lnkreiP.wr, Sr2lkriIns.o])
      (by simp [sr2lkrgPosBody, seqL, Sr2lnkreiP.wr, Sr2lkriIns.o]) pok, ha23]
  have hoD : ∀ a, (a < A.PB ∨ A.PB + 41 ≤ a) → (a < A.POS ∨ A.GHI + A.m ≤ a) → μd a = μ₀ a :=
    fun a ha hb => by
      rw [hH.out a ha (by omega), hG'.out a ha (by omega), hP.out a ha (by omega)]
  have hLv : sr2lkrgWBLv A F μd A.numR = sr2lkrgWBLv A F μ₀ A.numR :=
    sr2lkrgWB_lv_congr A F (fun i hi => hoD _ (Or.inl (by omega)) (Or.inl (by omega))) _ le_rfl
  have D : Sr2lkrgWBDn A F μd G := by
    refine ⟨fun j hj => ?_, H0.apl, fun v hv a ha => ?_, fun v hv a ha => (H0.tix v hv a ha).1,
      fun t ht => ?_, fun t ht => ?_, fun t ht => ?_, fun t ht => ?_, H0.hG, by
        rw [hLv]; exact H0.room⟩
    · rw [hoD _ (Or.inl (by omega)) (Or.inl (by omega)), H0.pool j hj]
    · obtain ⟨t1, t2, t3⟩ := H0.tix v hv a ha
      have hix := sr2lkrgWB_ix_lt mm hv ha
      rw [hH.out _ (Or.inl (by omega)) (Or.inl (by omega)),
        hG'.out _ (Or.inl (by omega)) (Or.inl (by omega))]
      have := hP.pos _ t1
      rw [t2, t3] at this
      exact this
    · rw [hH.out _ (Or.inl (by omega)) (Or.inl (by omega)), hG'.glo t ht, H0.glo]
    · have := hH.ghi (A.m - 1 - t) (by omega)
      rw [show A.m - 1 - (A.m - 1 - t) = t by omega] at this
      rw [this, H0.ghi]; rfl
    · rw [H0.glo, H0.ghi]
      have := sr2lkrg_glo_le (sr2lkrgWBk kb kr) t
      have := (sr2lkrg_ghi_facts (sr2lkrgWBk kb kr) ht).1
      omega
    · rw [H0.ghi]; exact (sr2lkrg_ghi_facts (sr2lkrgWBk kb kr) ht).2.1
  have hroom : A.EDG + 1 + 5 * (sr2lkrgWBLv A F μ₀ A.numR).length ≤ A.REC := by
    have := H0.room; omega
  have hd20 : μd (A.PB + 20) = 0 := hH.s.s20
  have hd3 : μd (A.PB + 3) = A.numJ := hH.s.s3
  by_cases hJ1 : 0 < A.numJ
  · have hlt : μd (A.PB + 20) < μd (A.PB + 3) := by rw [hd20, hd3]; exact_mod_cast hJ1
    have h0V : Sr2lkrgWBV A F μd 0 (Function.update μd (A.PB + 24) 0) := by
      refine ⟨hH.s.mv fun x hx => ?_, ?_, by simp, ?_⟩
      · unfold Sr2lkrgWBSt at hx; exact Function.update_of_ne (by omega) _ _
      · rw [Function.update_of_ne (by omega), hd23, sr2lkrgWB_lv_zero]; rfl
      · rw [sr2lkrgWB_lv_zero]
        exact ⟨fun a ha _ => Function.update_of_ne (by omega) _ _, fun q hq => absurd hq (by simp)⟩
    obtain ⟨vok, hV, vT⟩ := sr2lkrgWE1_vLoop H Rd D hJ1 hH.s.s2 h0V
    rw [hLv] at vT
    have hR : sr2lnkreiRun A.PB (.ite 20 3 (.loop 24 2 (.loop 25 3 sr2lkrgJBody)) .skip) μd =
        sr2lnkreiRun A.PB (.loop 24 2 (.loop 25 3 sr2lkrgJBody)) μd := if_pos hlt
    have hXY : (60 + 860 * A.numJ) * A.numR ≤ 920 * Y := by
      have h1 : A.numR ≤ A.numR * A.numJ := Nat.le_mul_of_pos_right _ hJ1
      have e : (60 + 860 * A.numJ) * A.numR = 60 * A.numR + 860 * Y := by
        rw [hY]; ring
      omega
    refine sr2lkrgWB_trCons (show (if _ then _ else _) from by rw [if_pos hlt]; exact vok)
      (show 12 + (if _ then _ else _) ≤ _ from by rw [if_pos hlt]; omega) ?_
    rw [hR]
    exact sr2lkrgWB_bFin H hLv (by rw [hLv]; exact hroom) hV.s hV.c23 hV.e hoD
  · have hJ0 : A.numJ = 0 := by omega
    have hnlt : ¬ μd (A.PB + 20) < μd (A.PB + 3) := by rw [hd20, hd3, hJ0]; simp
    have hR : sr2lnkreiRun A.PB (.ite 20 3 (.loop 24 2 (.loop 25 3 sr2lkrgJBody)) .skip) μd =
        μd := if_neg hnlt
    refine sr2lkrgWB_trCons (show (if _ then _ else _) from by rw [if_neg hnlt]; trivial)
      (show 12 + (if _ then _ else _) ≤ _ from by rw [if_neg hnlt]; show 12 + 0 ≤ _; omega) ?_
    rw [hR]
    have hnil := sr2lkrgWB_lv_nil A F μ₀ hJ0 A.numR
    refine sr2lkrgWB_bFin H rfl hroom hH.s (by rw [hd23, hnil]; rfl) ?_ hoD
    rw [hnil]
    exact ⟨fun _ _ _ => rfl, fun q hq => absurd hq (by simp)⟩

end Run

/-! ## B as a procedure -/

section MeetsBE

variable {lim : Limits} {P : Program} {dp : ℕ}

set_option maxHeartbeats 4000000 in
theorem sr2lkrgWE2_meets {p iDiv iPow iLog : ℕ} {A : Sr2lkrgWBA} {F : Sr2lkrgWBF} {kb kr : ℕ → ℕ}
    {μ₀ : ℕ → ℤ} {G : ℕ}
    (hp : P[p]? = some (sr2lnkrtEdBw 12 11 12 iDiv iPow iLog 23 sr2lkrgBP))
    (hdiv : P[iDiv]? = some srDivNatBody) (hpow : P[iPow]? = some paPow2Body)
    (hlog : P[iLog]? = some srLog2Body) (H : Sr2lkrgWBL lim A) (H0 : Sr2lkrgWBH0 A F kb kr μ₀ G)
    (hd : dp < lim.depth) :
    Meets lim P p dp [(A.m : ℤ), (A.nP : ℤ), (A.numR : ℤ), (A.numJ : ℤ), (A.REC : ℤ),
      (A.POS : ℤ), (A.GLO : ℤ), (A.GHI : ℤ), (A.LOFF : ℤ), (A.POOL : ℤ), (A.EDG : ℤ),
      (A.PB : ℤ)] μ₀ (10 * 12 + sr2lkrgWE2T A (sr2lkrgWBLv A F μ₀ A.numR).length + 10) fun res μ' =>
        res = ((sr2lkrgWBLv A F μ₀ A.numR).length : ℤ) ∧ Sr2lkrgWBPost A F μ₀ μ' := by
  set args : List ℤ := [(A.m : ℤ), (A.nP : ℤ), (A.numR : ℤ), (A.numJ : ℤ), (A.REC : ℤ),
      (A.POS : ℤ), (A.GLO : ℤ), (A.GHI : ℤ), (A.LOFF : ℤ), (A.POOL : ℤ), (A.EDG : ℤ),
      (A.PB : ℤ)] with hargs
  have hg : ∀ i, i < 12 → sr2lnkrtEdIn A.PB args μ₀ (A.PB + i) = args.getD i 0 :=
    fun i hi => sr2lnkrtEd_in_get (by simp [hargs]; omega)
  have hIn : Sr2lkrgWBIn A (sr2lnkrtEdIn A.PB args μ₀) :=
    ⟨by rw [hg 0 (by norm_num)]; rfl, by rw [hg 1 (by norm_num)]; rfl,
      by rw [hg 2 (by norm_num)]; rfl, by rw [hg 3 (by norm_num)]; rfl,
      by rw [hg 4 (by norm_num)]; rfl, by rw [hg 5 (by norm_num)]; rfl,
      by rw [hg 6 (by norm_num)]; rfl, by rw [hg 7 (by norm_num)]; rfl,
      by rw [hg 8 (by norm_num)]; rfl, by rw [hg 9 (by norm_num)]; rfl,
      by rw [hg 10 (by norm_num)]; rfl⟩
  obtain ⟨hok, hpost, hT⟩ := sr2lkrgWE2_bRun H H0 hIn fun a ha =>
    sr2lnkrtEd_in_out (by simp [hargs]; omega)
  have := H.r5; have := H.sw
  refine (sr2lnkrtEdBw_meets hp hdiv hpow hlog (by simp [hargs]) (by norm_num) (by simp [hargs])
    le_rfl (D := 41) (by norm_num) (by norm_num) (by omega) (by linarith) hd sr2lkrgB_wf hok).mono
    ?_ ?_
  · unfold sr2lnkrtEdBwT; omega
  · rintro res μ' ⟨rfl, rfl⟩
    exact ⟨hpost.2.2.1, hpost⟩

end MeetsBE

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
# Shared-rows 2.8532298: the group edge writer charged by the edge count, proved (`ModSr2LayKindRamLibGrpWE`)

Prefix `sr2lkrgWE`.
* `sr2lkrgWE_toSpec`: `Sr2lkrgSpecE code C → Sr2lkrgSpec code C` (with `EB = numR·numJ·G`).
* `sr2lkrgWE_EL_card`: `|EL| = (sr2lcEdges inst π F).card`.
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

/-- The constant of the writer's time bound charged by the edge count. -/
def sr2lkrgWEC : ℕ := 10000

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
/-- **(W) the group edge writer meets its contract charged by the edge count.** -/
theorem sr2lkrgWE_spec : Sr2lkrgSpecE sr2lkrgWCode sr2lkrgWEC := by
  intro P b hcode lim dp numR numI numJ w nP inst π F μ BIN ROW LOFF POOL EDG SC EB hstd hdep
    hBIN hROW hLO hPO hEB l1 l2 hLO' hPO' l5 l6 l7
  have hP : ∀ i, i < 7 → P[b + i]? = (sr2lkrgWCode b)[i]? := fun i hi =>
    hcode i (by simp [sr2lkrgWCode]; omega)
  have hP0 : P[b]? = some (sr2lkrgTop (b + 1)) := by simpa [sr2lkrgWCode] using hP 0 (by norm_num)
  have hP1 : P[b + 1]? = some (sr2lnkrtEdBw 6 5 6 (b + 4) (b + 5) (b + 6) 13 sr2lkrgAP) := by
    simpa [sr2lkrgWCode] using hP 1 (by norm_num)
  have hP2 : P[b + 1 + 1]? = some APSPResearch.Frontier.h2q3sSortBody := by
    simpa [sr2lkrgWCode] using hP 2 (by norm_num)
  have hP3 : P[b + 1 + 2]? = some (sr2lnkrtEdBw 12 11 12 (b + 4) (b + 5) (b + 6) 23 sr2lkrgBP) := by
    simpa [sr2lkrgWCode] using hP 3 (by norm_num)
  have hP4 : P[b + 4]? = some srDivNatBody := by simpa [sr2lkrgWCode] using hP 4 (by norm_num)
  have hP5 : P[b + 5]? = some paPow2Body := by simpa [sr2lkrgWCode] using hP 5 (by norm_num)
  have hP6 : P[b + 6]? = some srLog2Body := by simpa [sr2lkrgWCode] using hP 6 (by norm_num)
  have hsw := hstd.space_le
  have hc100 := hstd.const_le
  set bin : Fin numR × Fin nP → ℕ := fun P => (F.bin P).val with hbin
  set row : Fin numR × Fin nP → ℕ := fun P => (F.row P).val with hrow
  have hsl : (sr2lkrgSrt bin row).length = numR * nP := sr2lkrg_srt_length bin row
  have hcells : sr2lkrgCells (numR * nP) = 19 * (numR * nP) + 64 := rfl
  have hX : numR * nP + 1 ≤ (numR * nP + 1) * (Nat.log 2 (numR * nP) + 1) :=
    Nat.le_mul_of_pos_right _ (by omega)
  have hWS : ((SC + 19 * (numR * nP) + 64 : ℕ) : ℤ) ≤ lim.word := by
    have : ((SC + 19 * (numR * nP) + 64 : ℕ) : ℤ) ≤ lim.space := by
      exact_mod_cast (show SC + 19 * (numR * nP) + 64 ≤ lim.space by omega)
    linarith
  push_cast at hWS
  have hmn : (0 : ℤ) ≤ (numR : ℤ) * (nP : ℤ) := by positivity
  refine Meets.of_body hP0 ?_
  unfold sr2lkrgTop sr2lkrgTE sr2lkrgWEC
  -- `m := numR · nP`
  refine Ends.setToThen ((numR * nP : ℕ) : ℤ) ?_ (by
      simp [frame, abs_le] <;> push_cast <;> (repeat' apply And.intro) <;> nlinarith)
    (by light_time)
  -- program A
  have HA : Sr2lkrgWAL lim (SC + 19 * (numR * nP)) (numR * nP) nP BIN ROW SC :=
    ⟨by omega, by omega, by omega, by omega, by linarith, by
      rcases Nat.eq_zero_or_pos nP with h | h
      · left; rw [h, Nat.mul_zero]
      · right; exact h⟩
  have hA := (sr2lkrgWA_meets (dp := dp + 1) (μ := μ) hP1 hP4 hP5 hP6 HA (by omega))
  refine Ends.callToThen hA (fun r1 μ1 ⟨hk1, hseg1⟩ => ?_)
    ⟨by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [frame, abs_le] <;> push_cast <;>
          (repeat' apply And.intro) <;> nlinarith,
      by simp [frame]⟩ (by omega) (by light_time)
  rw [sr2lkrgWA_rows bin row (fun v a => hBIN v a) (fun v a => hROW v a)] at hseg1
  -- the sort
  have hS := sr2lkrtSort_meets (P := P) (d := dp + 1) hP2 hstd (m := numR * nP) (a := SC)
    (ws := SC + 8 * (numR * nP)) (rows := (sr2lkrgAll numR nP).map (sr2lkrgRec bin row))
    (by rw [List.length_map, sr2lkrg_all_length])
    (fun r hr => by obtain ⟨q, -, rfl⟩ := List.mem_map.1 hr; rfl) hseg1 (by omega)
    (by omega) (by push_cast; nlinarith)
  have hS' := hS.mono (show 500 * ((numR * nP + 1) * (Nat.log 2 (numR * nP) + 1) * (8 + 1)) ≤
    4500 * ((numR * nP + 1) * (Nat.log 2 (numR * nP) + 1)) by ring_nf; omega) fun r μ' h => h
  refine Ends.callToThen hS' (fun r2 μ2 ⟨hk2, hseg2⟩ => ?_)
    ⟨by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl <;> simp [frame, abs_le] <;> push_cast <;>
          (repeat' apply And.intro) <;> nlinarith,
      by simp [frame]⟩ (by omega) (by light_time)
  rw [← sr2lkrg_srt_map] at hseg2
  -- memory below `SC`
  have hlow : ∀ a, a < SC → μ2 a = μ a := fun a ha => by
    rw [hk2 a (Or.inl ha) (Or.inl (by omega)), hk1 a (Or.inl (by omega)) (Or.inl ha)]
  -- the records
  have hrl : ∀ r ∈ (sr2lkrgSrt bin row).map (sr2lkrgRec bin row), r.length = 8 := fun r hr => by
    obtain ⟨q, -, rfl⟩ := List.mem_map.1 hr; rfl
  have hrec : ∀ t (ht : t < numR * nP), ∀ f < 8, μ2 (SC + 8 * t + f) =
      (sr2lkrgRec bin row ((sr2lkrgSrt bin row)[t]'(by omega))).getD f 0 := fun t ht f hf => by
    rw [sr2lnkrtEdSr_seg_get hseg2 hrl (by rw [List.length_map]; omega) hf, List.getElem_map]
  set A : Sr2lkrgWBA := ⟨numR * nP, nP, numR, numJ, SC, SC + 16 * (numR * nP),
    SC + 17 * (numR * nP), SC + 18 * (numR * nP), LOFF, POOL, EDG, EB,
    SC + 19 * (numR * nP)⟩ with hA
  have hAm : A.m = numR * nP := rfl
  have hAnP : A.nP = nP := rfl
  have hAnR : A.numR = numR := rfl
  have hAnJ : A.numJ = numJ := rfl
  have hAREC : A.REC = SC := rfl
  have hAPOS : A.POS = SC + 16 * (numR * nP) := rfl
  have hAGLO : A.GLO = SC + 17 * (numR * nP) := rfl
  have hAGHI : A.GHI = SC + 18 * (numR * nP) := rfl
  have hALOFF : A.LOFF = LOFF := rfl
  have hAPOOL : A.POOL = POOL := rfl
  have hAEDG : A.EDG = EDG := rfl
  have hANE : A.NE = EB := rfl
  have hAPB : A.PB = SC + 19 * (numR * nP) := rfl
  set FF := sr2lkrgWMF π bin row with hFF
  have HL : Sr2lkrgWBL lim A := ⟨rfl, hLO', hPO', l5, by simp only [hA]; omega,
    by simp only [hA]; omega, by simp only [hA]; omega, by simp only [hA]; omega,
    by simp only [hA]; omega, l7⟩
  -- the inputs of B
  set kb := sr2lkrgWMkb bin row with hkb
  set kr := sr2lkrgWMkr bin row with hkr
  have hnd := sr2lkrg_srt_nodup bin row
  have hkv : ∀ t (ht : t < (sr2lkrgSrt bin row).length), FF.kv t = ((sr2lkrgSrt bin row)[t]).1.val := fun t ht =>
    sr2lkrgWM_f_eq ht
  have hka : ∀ t (ht : t < (sr2lkrgSrt bin row).length), FF.ka t = ((sr2lkrgSrt bin row)[t]).2.val := fun t ht =>
    sr2lkrgWM_f_eq ht
  have R : Sr2lkrgWBR A kb kr FF.kv FF.ka μ2 := by
    refine ⟨fun t ht => ?_, fun t ht => ?_, fun t ht => ?_, fun t ht => ?_, fun t ht => ?_,
      fun t ht => ?_, fun s hs t ht hv ha => ?_⟩
    · have := hrec t ht 0 (by norm_num); rw [add_zero] at this
      show μ2 (SC + 8 * t) = _
      rw [this, hkb]; unfold sr2lkrgWMkb; rw [sr2lkrgWM_f_eq (by omega)]; simp [sr2lkrgRec]
    · have := hrec t ht 1 (by norm_num)
      show μ2 (SC + 8 * t + 1) = _
      rw [this, hkr]; unfold sr2lkrgWMkr; rw [sr2lkrgWM_f_eq (by omega)]; simp [sr2lkrgRec]
    · have := hrec t ht 2 (by norm_num)
      show μ2 (SC + 8 * t + 2) = _
      rw [this, hkv t (by omega)]; simp [sr2lkrgRec]
    · have := hrec t ht 3 (by norm_num)
      show μ2 (SC + 8 * t + 3) = _
      rw [this, hka t (by omega)]; simp [sr2lkrgRec]
    · rw [hkv t (by omega)]; exact ((sr2lkrgSrt bin row)[t]).1.2
    · rw [hka t (by omega)]; exact ((sr2lkrgSrt bin row)[t]).2.2
    · rw [hkv s (by omega), hkv t (by omega)] at hv
      rw [hka s (by omega), hka t (by omega)] at ha
      exact (hnd.getElem_inj_iff (hi := by omega) (hj := by omega)).1
        (Prod.ext (Fin.ext hv) (Fin.ext ha))
  have hEn : ∀ (v' : Fin numR) (j : Fin numJ), (inst.L v' j).Nonempty ↔ Sr2lkrgWBEn A μ2 v' j := by
    intro v' j
    have : v'.val * numJ + j.val + 1 ≤ numR * numJ := by
      have := v'.2; have := j.2; nlinarith
    unfold Sr2lkrgWBEn
    show _ ↔ μ2 (LOFF + (v'.val * numJ + j.val)) < μ2 (LOFF + (v'.val * numJ + j.val + 1))
    rw [hlow _ (by omega), hlow _ (by omega)]
    exact hLO v' j
  have hLv := sr2lkrgWM_Lv inst π bin row A μ2 rfl hEn
  have hlen0 : (sr2lkrgWBLv A FF μ2 A.numR).length = (sr2lkrgEL inst π bin row).length := by
    show (sr2lkrgWBLv A FF μ2 numR).length = _
    rw [hLv, List.length_map]
  have H0 : Sr2lkrgWBH0 A FF kb kr μ2 (numR * nP) := by
    refine ⟨R, fun j hj => ?_, fun j hj => ?_, fun v hv a ha => ?_, fun t => rfl, fun t => rfl,
      fun t ht => ?_, ?_⟩
    · show μ2 (POOL + j) = ((if h : j < numJ then (π ⟨j, h⟩).val else 0 : ℕ) : ℤ)
      rw [dif_pos hj, hlow _ (by omega)]
      exact hPO ⟨j, hj⟩
    · show (if h : j < numJ then (π ⟨j, h⟩).val else 0) < nP
      rw [dif_pos hj]; exact (π _).2
    · have hti : FF.tix v a = (sr2lkrgSrt bin row).idxOf (⟨v, hv⟩, ⟨a, ha⟩) := dif_pos ⟨hv, ha⟩
      have hmem := sr2lkrg_mem_srt bin row (⟨v, hv⟩, ⟨a, ha⟩)
      have hlt := List.idxOf_lt_length_of_mem hmem
      have hge := List.getElem_idxOf hlt
      refine ⟨by rw [hti]; show _ < numR * nP; omega, ?_, ?_⟩
      · rw [hti, hkv _ hlt]; simp only [hge]
      · rw [hti, hka _ hlt]; simp only [hge]
    · exact (Nat.sub_le _ _).trans (sr2lkrg_ghi_facts (sr2lkrgWBk kb kr) ht).2.1
    · rw [hLv, List.length_map]; exact hEB
  have hB := sr2lkrgWE2_meets (dp := dp + 1) hP3 hP4 hP5 hP6 HL H0 (by omega)
  have hB' := hB.mono (show 10 * 12 + sr2lkrgWE2T A (sr2lkrgWBLv A FF μ2 A.numR).length + 10 ≤
    430 + 1100 * (numR * nP) + 1000 * (numR * numJ + (sr2lkrgEL inst π bin row).length) by
      rw [hlen0]; simp only [sr2lkrgWE2T, hA]; omega) fun r μ' h => h
  refine Ends.callTo hB' (fun r3 μ3 ⟨hr3, hpost⟩ => ?_)
    ⟨by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [frame, abs_le] <;> push_cast <;> (repeat' apply And.intro) <;> nlinarith,
      by simp [frame, hA]⟩ (by omega) (by light_time)
  -- the result
  set EL := sr2lkrgEL inst π bin row with hEL
  have hlen : (sr2lkrgWBLv A FF μ2 A.numR).length = EL.length := by
    show (sr2lkrgWBLv A FF μ2 numR).length = _
    rw [hLv, List.length_map]
  obtain ⟨p1, p2, p3, p4⟩ := hpost
  simp only [frame, setLocal, List.getD_cons_zero]
  refine ⟨by rw [hr3, hlen], by rw [show EDG = A.EDG from rfl, p2, hlen], fun q hq => ?_,
    fun a ha => ?_⟩
  · have hq' : q < (sr2lkrgWBLv A FF μ2 A.numR).length := by omega
    obtain ⟨e0, e1, e2, e3, e4⟩ := p4 q hq'
    have hLq : (sr2lkrgWBLv A FF μ2 A.numR)[q] = sr2lkrgWMed EL[q] := by
      rw [List.getElem_of_eq hLv hq', List.getElem_map]
    rw [hLq] at e0 e1 e2 e3
    exact ⟨e0, e1, e2, e3, e4⟩
  · unfold Sr2lkrgW at ha
    simp only [not_or, not_and, not_lt, not_le] at ha
    have hsc : a < SC := ha.2
    rw [p1 a (Or.inl (by simp only [hA]; omega)) (Or.inl (by simp only [hA]; omega))
      (by rw [hlen]; by_cases h : EDG ≤ a
          · exact Or.inr (ha.1 h)
          · exact Or.inl (by simp only [hA]; omega)), hlow a hsc]

/-- **The goal of the group edge writer charged by the edge count.** -/
theorem sr2lkrgWE_goal : Sr2lkrgGoalE := ⟨sr2lkrgWCode, sr2lkrgWEC, sr2lkrgWE_spec⟩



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
# Shared-rows 2.8532298: kind RAM library, tuple and name math of the fills (`ModSr2LayKindRamLibTupsAdT`)

Prefix `sr2lkrta`. Pure math for the call-fills of the visible-kind tuple adapter.
* `sr2lkrta_trips_blk`: `g.trips` is the block list `sr2lake3Blk (sr2lkrtaBf g) (2^nK·2^nK)`
  (pair `p = λ₁·2^nK + λ₂`, block size `[λ₁ ≠ λ₂]·2^σ`), mapped by `(p, z) ↦ (p / 2^nK,
  p % 2^nK, z)`. So `nT = Off (2^nK·2^nK)` (`sr2lkrta_trips_len`), and **`sr2lkrta_trips_getD`**
  gives entry `τ` from `p = findGreatest (Off · ≤ τ)`. This is what a binary search on the
  TOFF table computes.
* **`sr2lkrta_fg_off`**: `findGreatest (Off f · ≤ g) n = τ` when `Off f τ ≤ g < Off f (τ+1)`
  (used for the VOF/JOF/SB fills over the prefix sums of `cR`, `cJ`).
* **`sr2lkrta_sc_inv`**: the descending scatter (`sr2lake3Sc`, round `i` writes `n − i` at the
  key `(j/nP)·nP + π j` of `j = n−1−i`) leaves `sr2lake3InvM π numJ s a` in cell
  `s·nP + a`, which is the table of `sr2lake3_jOf_inv`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

/-! ## 1. The tuple list as blocks -/

theorem sr2lkrta_flatMap_pair {α : Type*} (a b : ℕ) (F : ℕ → ℕ → List α) :
    (List.range a).flatMap (fun l₁ => (List.range b).flatMap fun l₂ => F l₁ l₂) =
      (List.range (a * b)).flatMap fun p => F (p / b) (p % b) := by
  rcases Nat.eq_zero_or_pos b with hb | hb
  · subst hb; simp
  induction a with
  | zero => simp
  | succ a ih =>
    rw [List.range_succ, List.flatMap_append, ih, Nat.succ_mul, List.range_add,
      List.flatMap_append, List.flatMap_map]
    congr 1
    simp only [List.flatMap_singleton]
    refine List.flatMap_congr fun q hq => ?_
    have hq' := List.mem_range.1 hq
    congr 1
    · rw [Nat.add_comm, Nat.add_mul_div_right _ _ hb, Nat.div_eq_of_lt hq', Nat.zero_add]
    · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hq']

/-- The block size of pair `p` (`λ₁ = p / 2^nK`, `λ₂ = p % 2^nK`). -/
def sr2lkrtaBf (g : Sr2lvgPar) (p : ℕ) : ℕ :=
  if p / 2 ^ g.nK = p % 2 ^ g.nK then 0 else 2 ^ g.sigma (p / 2 ^ g.nK) (p % 2 ^ g.nK)

/-- The pair map. -/
def sr2lkrtaPm (g : Sr2lvgPar) (q : ℕ × ℕ) : ℕ × ℕ × ℕ :=
  (q.1 / 2 ^ g.nK, q.1 % 2 ^ g.nK, q.2)

theorem sr2lkrta_trips_blk (g : Sr2lvgPar) :
    g.trips = (sr2lake3Blk (sr2lkrtaBf g) (2 ^ g.nK * 2 ^ g.nK)).map (sr2lkrtaPm g) := by
  unfold Sr2lvgPar.trips sr2lake3Blk
  rw [sr2lkrta_flatMap_pair, List.map_flatMap]
  refine List.flatMap_congr fun p _ => ?_
  unfold sr2lkrtaBf
  split_ifs with h
  · simp
  · simp [List.map_map, sr2lkrtaPm, Function.comp_def]

theorem sr2lkrta_trips_len (g : Sr2lvgPar) :
    g.trips.length = sr2lake3Off (sr2lkrtaBf g) (2 ^ g.nK * 2 ^ g.nK) := by
  rw [sr2lkrta_trips_blk, List.length_map, sr2lake3_blk_len]

/-- The pair of tuple `τ`. -/
def sr2lkrtaPOf (g : Sr2lvgPar) (τ : ℕ) : ℕ :=
  Nat.findGreatest (fun c => sr2lake3Off (sr2lkrtaBf g) c ≤ τ) (2 ^ g.nK * 2 ^ g.nK)

/-- **Entry `τ` of the tuple list.** -/
theorem sr2lkrta_trips_getD (g : Sr2lvgPar) {τ : ℕ}
    (hτ : τ < sr2lake3Off (sr2lkrtaBf g) (2 ^ g.nK * 2 ^ g.nK)) :
    sr2lvlTrip g τ = (sr2lkrtaPOf g τ / 2 ^ g.nK, sr2lkrtaPOf g τ % 2 ^ g.nK,
      τ - sr2lake3Off (sr2lkrtaBf g) (sr2lkrtaPOf g τ)) := by
  have hl : τ < (sr2lake3Blk (sr2lkrtaBf g) (2 ^ g.nK * 2 ^ g.nK)).length := by
    rwa [sr2lake3_blk_len]
  have hb := sr2lake3_blk_getD (sr2lkrtaBf g) (2 ^ g.nK * 2 ^ g.nK) τ hτ
  unfold sr2lvlTrip
  rw [sr2lkrta_trips_blk]
  rw [List.getD_eq_getElem _ _ (by simpa using hl), List.getElem_map]
  rw [List.getD_eq_getElem _ _ hl] at hb
  rw [hb]; rfl

theorem sr2lkrta_pOf_lt (g : Sr2lvgPar) {τ : ℕ}
    (hτ : τ < sr2lake3Off (sr2lkrtaBf g) (2 ^ g.nK * 2 ^ g.nK)) :
    sr2lkrtaPOf g τ < 2 ^ g.nK * 2 ^ g.nK := by
  have hle : sr2lkrtaPOf g τ ≤ 2 ^ g.nK * 2 ^ g.nK := Nat.findGreatest_le _
  refine lt_of_le_of_ne hle fun h => ?_
  have := Nat.findGreatest_spec (P := fun c => sr2lake3Off (sr2lkrtaBf g) c ≤ τ)
    (n := 2 ^ g.nK * 2 ^ g.nK) (m := 0) (Nat.zero_le _) (by simp [sr2lake3Off])
  unfold sr2lkrtaPOf at h
  rw [h] at this
  omega

/-! ## 2. Prefix sums and the greatest offset -/

/-- **The greatest offset below `g`.** -/
theorem sr2lkrta_fg_off (f : ℕ → ℕ) {n τ g : ℕ} (hτ : τ < n) (h1 : sr2lake3Off f τ ≤ g)
    (h2 : g < sr2lake3Off f (τ + 1)) :
    Nat.findGreatest (fun c => sr2lake3Off f c ≤ g) n = τ := by
  refine (Nat.findGreatest_eq_iff).2 ⟨hτ.le, fun _ => h1, fun c hc hcn hle => ?_⟩
  have := sr2lake3_off_mono f (show τ + 1 ≤ c by omega)
  omega

/-! ## 3. The descending INV scatter -/

section Inv

variable {numJ nP : ℕ} (π : Fin numJ → Fin nP)

/-- The key of name `j`. -/
def sr2lkrtaKey (j : ℕ) : ℕ := if h : j < numJ then j / nP * nP + (π ⟨j, h⟩).val else 0

/-- The scatter address of round `i` (name `numJ − 1 − i`). -/
def sr2lkrtaAdr (i : ℕ) : ℕ := sr2lkrtaKey π (numJ - 1 - i)

theorem sr2lkrta_key_iff {j s a : ℕ} (ha : a < nP) (hj : j < numJ) :
    sr2lkrtaKey π j = s * nP + a ↔ sr2lake3Q π s a j = true := by
  unfold sr2lkrtaKey sr2lake3Q
  rw [dif_pos hj, dif_pos hj]
  simp only [decide_eq_true_eq]
  have hp := (π ⟨j, hj⟩).isLt
  constructor
  · intro h
    have e1 : (j / nP * nP + (π ⟨j, hj⟩).val) / nP = j / nP := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hp, Nat.zero_add]
    have e2 : (s * nP + a) / nP = s := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt ha, Nat.zero_add]
    have hs : j / nP = s := by rw [← e1, h, e2]
    subst hs
    exact ⟨by omega, rfl⟩
  · rintro ⟨h1, h2⟩
    rw [h1, h2]

/-- The cell after the names `≥ m`. -/
def sr2lkrtaInvR (m s a : ℕ) : ℕ :=
  ((List.range' m (numJ - m)).find? (sr2lake3Q π s a)).elim 0 (· + 1)

theorem sr2lkrta_sc_invR {s a : ℕ} (ha : a < nP) :
    ∀ i ≤ numJ, sr2lake3Sc numJ (sr2lkrtaAdr π) (fun _ => 0) i (s * nP + a) =
      (sr2lkrtaInvR π (numJ - i) s a : ℤ)
  | 0, _ => by simp [sr2lake3Sc, sr2lkrtaInvR]
  | i + 1, hi => by
    have ih := sr2lkrta_sc_invR (s := s) ha i (by omega)
    have e : numJ - (numJ - (i + 1)) = i + 1 := by omega
    have hr : List.range' (numJ - (i + 1)) (numJ - (numJ - (i + 1))) =
        (numJ - (i + 1)) :: List.range' (numJ - i) (numJ - (numJ - i)) := by
      rw [e, List.range'_succ]; congr 2 <;> omega
    simp only [sr2lake3Sc]
    unfold sr2lkrtaInvR
    rw [hr, List.find?_cons]
    have hk := sr2lkrta_key_iff π (s := s) ha (j := numJ - (i + 1)) (by omega)
    unfold sr2lkrtaAdr
    rw [show numJ - 1 - i = numJ - (i + 1) by omega]
    by_cases hq : sr2lake3Q π s a (numJ - (i + 1)) = true
    · rw [if_pos (hk.2 hq), hq]
      simp only [Option.elim_some]
      push_cast; omega
    · rw [if_neg (fun h => hq (hk.1 h))]
      simp only [Bool.not_eq_true] at hq
      rw [hq]
      exact ih

/-- **The descending scatter builds the INV table.** -/
theorem sr2lkrta_sc_inv {s a : ℕ} (ha : a < nP) :
    sr2lake3Sc numJ (sr2lkrtaAdr π) (fun _ => 0) numJ (s * nP + a) =
      (sr2lake3InvM π numJ s a : ℤ) := by
  rw [sr2lkrta_sc_invR π ha numJ le_rfl, Nat.sub_self]
  unfold sr2lkrtaInvR sr2lake3InvM
  rw [Nat.sub_zero, List.range_eq_range']

theorem sr2lkrta_key_lt (hP : 0 < nP) (j : ℕ) :
    sr2lkrtaKey π j < (numJ / nP + 1) * nP := by
  unfold sr2lkrtaKey
  split_ifs with h
  · have hp := (π ⟨j, h⟩).isLt
    have : j / nP ≤ numJ / nP := Nat.div_le_div_right h.le
    have : j / nP * nP + nP ≤ (numJ / nP + 1) * nP := by nlinarith
    omega
  · positivity

end Inv

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
| Stub | Meaning | Reuse | Size |
|---|---|---|---|
| `sr2nb_build` | band CSR builder (copy table with mask/scale, filter reads by degree band, copy in-range donor cells scaled) | `sr2maTable_ends`, `sr2maScale_ends` (ModSr2MaskAdapt), `srRectZeroArr_ends` | M (RAM) |
| `sr2nb_hist_band` | band degree table at order `2^{w+s}` for the band contract's `HIST`: masked histogram scattered to the multiples of `h`, plus the per-row counts `#{j : l ∈ L v j}` at `1 − h l` (the disabled cells of the adapter have table `1`); row sums `≤ 2 capB` (= the band `capB`) | `sr2nb_adapt_deg_le`, `srRectZeroArr_ends` | S-M (RAM) |
| `sr2nh_hist_rate` | masked read-degree histogram at order `Q` by square tiles of side `2^τ`, `τ` from the spec exponents (`min(eR, eA−eX, eB−eG)`); dense menu `[dense 1 1 1 1]`, `M = 1`; rate `R+A+B−X−G − 3j/4 + w < F − d` (`Sr2StateInv.setup_costs`; `matrixCurve 1 1 1 = 9/4`) | ModSrNodeStepHist* (packers `srPackRectReqDegBody`, fold extractor, `srRectReqDegInst_eq_reqDeg`), `srRectHistIncRate_done` | L |
-/

namespace APSPResearch.Modular.SharedRows

set_option linter.unusedVariables false in
/-- **S1a-B. Band CSR builder.** -/
def sr2nb_build.stmt (_ : Sr2NbBuildOK) :
    Prop := True

set_option linter.unusedVariables false in
/-- **S1a-HB. Band degree table** (`HB[h d] = H[d]`, `HB[1 − h l] = #{j : l ∈ L v j}`, else `0`;
needs `sr2nb_adapt_deg_le` at the multiples of `h`, and the disabled-cell count elsewhere). -/
def sr2nb_hist_band.stmt (_ : Sr2NbHistOK) :
    Prop := True

set_option linter.unusedVariables false in
/-- **S1a-H. Masked read-degree histogram.** -/
def sr2nh_hist_rate.stmt {S : Sr2NodeSpec} {L : Sr2LaySpec} {m : ℕ} (har : Sr2Arity S m)
    (hspec : Sr2SpecImpl S m) (hset : Sr2StepSetup S L) (_ : Sr2NhHistRate S) :
    Prop := True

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
# S1a-B: kept-cell counts for the band CSR builder (`ModSr2StepNodeBuildCnt`)

A filter pass over positions `p = 0, 1, 2, …` keeps the positions with `keep p = true` and writes
kept position `p` at output index `sr2nbuK keep p`, the number of kept positions below `p`.
-/

namespace APSPResearch.Modular.SharedRows

/-- Number of kept positions below `p`. -/
def sr2nbuK (keep : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | p + 1 => sr2nbuK keep p + if keep p then 1 else 0

@[simp] lemma sr2nbuK_zero (keep : ℕ → Bool) : sr2nbuK keep 0 = 0 := rfl

lemma sr2nbuK_succ (keep : ℕ → Bool) (p : ℕ) :
    sr2nbuK keep (p + 1) = sr2nbuK keep p + if keep p then 1 else 0 := rfl

lemma sr2nbuK_succ_true {keep : ℕ → Bool} {p : ℕ} (h : keep p = true) :
    sr2nbuK keep (p + 1) = sr2nbuK keep p + 1 := by simp [sr2nbuK_succ, h]

lemma sr2nbuK_succ_false {keep : ℕ → Bool} {p : ℕ} (h : keep p = false) :
    sr2nbuK keep (p + 1) = sr2nbuK keep p := by simp [sr2nbuK_succ, h]

lemma sr2nbuK_mono (keep : ℕ → Bool) {a b : ℕ} (h : a ≤ b) : sr2nbuK keep a ≤ sr2nbuK keep b := by
  induction b with
  | zero => have : a = 0 := by omega
            subst this; exact le_rfl
  | succ b ih =>
    rcases Nat.eq_or_lt_of_le h with rfl | hlt
    · exact le_rfl
    · exact le_trans (ih (by omega)) (by rw [sr2nbuK_succ]; omega)

/-- `K b − K a ≤ b − a`. -/
lemma sr2nbuK_sub_le (keep : ℕ → Bool) {a b : ℕ} (h : a ≤ b) :
    sr2nbuK keep b ≤ sr2nbuK keep a + (b - a) := by
  induction b with
  | zero => have : a = 0 := by omega
            subst this; simp
  | succ b ih =>
    rcases Nat.eq_or_lt_of_le h with rfl | hlt
    · omega
    · have := ih (by omega)
      rw [sr2nbuK_succ]; split_ifs <;> omega

lemma sr2nbuK_le (keep : ℕ → Bool) (p : ℕ) : sr2nbuK keep p ≤ p := by
  have := sr2nbuK_sub_le keep (Nat.zero_le p); simpa using this

/-- A kept position below `p` is written below `K p`. -/
lemma sr2nbuK_lt_of_keep {keep : ℕ → Bool} {q p : ℕ} (hq : q < p) (hk : keep q = true) :
    sr2nbuK keep q < sr2nbuK keep p := by
  have h1 := sr2nbuK_succ_true hk
  have h2 := sr2nbuK_mono keep (show q + 1 ≤ p by omega)
  omega

/-- Kept positions are written at distinct indices. -/
lemma sr2nbuK_inj {keep : ℕ → Bool} {q₁ q₂ : ℕ} (h1 : keep q₁ = true) (h2 : keep q₂ = true)
    (he : sr2nbuK keep q₁ = sr2nbuK keep q₂) : q₁ = q₂ := by
  rcases Nat.lt_trichotomy q₁ q₂ with h | h | h
  · have := sr2nbuK_lt_of_keep h h1; omega
  · exact h
  · have := sr2nbuK_lt_of_keep h h2; omega

/-- Every output index in `[K a, K b)` is the index of a kept position of `[a, b)`. -/
lemma sr2nbuK_surj (keep : ℕ → Bool) {a b t : ℕ} (hab : a ≤ b) (h1 : sr2nbuK keep a ≤ t)
    (h2 : t < sr2nbuK keep b) : ∃ q, a ≤ q ∧ q < b ∧ keep q = true ∧ sr2nbuK keep q = t := by
  induction b with
  | zero => have : a = 0 := by omega
            subst this; simp at h2
  | succ b ih =>
    rcases Nat.eq_or_lt_of_le hab with rfl | hlt
    · omega
    · by_cases hk : keep b = true
      · rw [sr2nbuK_succ_true hk] at h2
        rcases Nat.lt_succ_iff_lt_or_eq.mp h2 with h | h
        · obtain ⟨q, hq1, hq2, hq3, hq4⟩ := ih (by omega) h
          exact ⟨q, hq1, by omega, hq3, hq4⟩
        · exact ⟨b, by omega, by omega, hk, h.symm⟩
      · rw [sr2nbuK_succ_false (by simpa using hk)] at h2
        obtain ⟨q, hq1, hq2, hq3, hq4⟩ := ih (by omega) h2
        exact ⟨q, hq1, by omega, hq3, hq4⟩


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
# S1a-B: the `E` filter of the band CSR builder (`ModSr2StepNodeBuildE`)

`sr2nbuEBody` scans the reads of every row `r < numR` (positions `p ∈ [eo r, eo (r+1))`), looks up
the degree `z = H[(r·numI + E_I[p])·Q + E_D[p]]`, and keeps the read iff `lo ≤ z ≤ hi`: the kept
read `p` goes to output index `K p = sr2nbuK keep p` (`EI[K p] = E_I[p]`, `ED[K p] = h·E_D[p]`), and
`EO[r] = K (eo r)`.

Args `[numR, numI, Q, h, E_OFF, E_I, E_D, H, lo, hi, EO, EI, ED]`; locals `13: r`, `14: c`,
`15: p`, `16: end`, `17: x`, `18: y`, `19: z`. Returns `K (eo numR)`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- Inner scan of one row. -/
def sr2nbuEInner : Stmt :=
  .while (v 15 <' v 16)
   (.set 17 (M (v 5 +' v 15)) ;;
    .set 18 (M (v 6 +' v 15)) ;;
    .set 19 (M (v 7 +' (v 13 *' v 1 +' v 17) *' v 2 +' v 18)) ;;
    .ite (v 19 <' v 8) .skip
      (.ite (v 9 <' v 19) .skip
        (.store (v 11 +' v 14) (v 17) ;;
         .store (v 12 +' v 14) (v 3 *' v 18) ;;
         .set 14 (v 14 +' k 1))) ;;
    .set 15 (v 15 +' k 1))

/-- The `E` filter. -/
def sr2nbuEBody : Stmt :=
  .set 14 (k 0) ;; .set 13 (k 0) ;;
  .while (v 13 <' v 0)
    (.store (v 10 +' v 13) (v 14) ;;
     .set 15 (M (v 4 +' v 13)) ;;
     .set 16 (M (v 4 +' v 13 +' k 1)) ;;
     sr2nbuEInner ;;
     .set 13 (v 13 +' k 1)) ;;
  .store (v 10 +' v 0) (v 14) ;;
  .set 0 (v 14)

/-- Steps of the `E` filter. -/
def sr2nbuESteps (numR tot : ℕ) : ℕ := 50 * numR + 80 * tot + 20

/-- The argument list. -/
def sr2nbuEArgs (numR numI Q h E_OFF E_I E_D H lo hi EO EI ED : ℕ) : List ℤ :=
  [(numR : ℤ), (numI : ℤ), (Q : ℤ), (h : ℤ), (E_OFF : ℤ), (E_I : ℤ), (E_D : ℤ), (H : ℤ),
    (lo : ℤ), (hi : ℤ), (EO : ℤ), (EI : ℤ), (ED : ℤ)]

/-- Hypotheses of the `E` filter. -/
structure Sr2nbuEHyp (lim : Limits) (μ : ℕ → ℤ) (IN numR numI Q h E_OFF E_I E_D H lo hi EO EI ED : ℕ)
    (eo eI eD : ℕ → ℕ) (keep : ℕ → Bool) : Prop where
  sw : (lim.space : ℤ) ≤ lim.word
  Q1 : 1 ≤ Q
  eo0 : eo 0 = 0
  eoM : ∀ r ≤ numR, μ (E_OFF + r) = (eo r : ℤ)
  mono : ∀ r < numR, eo r ≤ eo (r + 1)
  inA : E_OFF + numR + 1 ≤ IN
  inO : IN ≤ EO
  rd : ∀ r < numR, ∀ p, eo r ≤ p → p < eo (r + 1) →
    μ (E_I + p) = (eI p : ℤ) ∧ μ (E_D + p) = (eD p : ℤ) ∧ E_I + p < IN ∧ E_D + p < IN ∧
    H + (r * numI + eI p) * Q + eD p < IN ∧ ((h * eD p : ℕ) : ℤ) ≤ lim.word ∧
    (keep p = true ↔ ((lo : ℤ) ≤ μ (H + (r * numI + eI p) * Q + eD p) ∧
      μ (H + (r * numI + eI p) * Q + eD p) ≤ (hi : ℤ)))
  o1 : EO + numR + 1 ≤ EI
  o2 : EI + eo numR ≤ ED
  o3 : ED + eo numR ≤ lim.space

/-- Memory invariant: offsets of rows `< r`, kept reads `< p`, nothing else changed. -/
def Sr2nbuEInv (μ μ' : ℕ → ℤ) (EO EI ED Eend h : ℕ) (eo eI eD : ℕ → ℕ) (keep : ℕ → Bool)
    (r p : ℕ) : Prop :=
  (∀ r' < r, μ' (EO + r') = (sr2nbuK keep (eo r') : ℤ)) ∧
  (∀ q < p, keep q = true → μ' (EI + sr2nbuK keep q) = (eI q : ℤ) ∧
    μ' (ED + sr2nbuK keep q) = ((h * eD q : ℕ) : ℤ)) ∧
  (∀ a, (a < EO ∨ Eend ≤ a) → μ' a = μ a)

/-- The hypotheses only read memory below `IN`. -/
lemma Sr2nbuEHyp.congr {lim : Limits} {μ μ' : ℕ → ℤ}
    {IN numR numI Q h E_OFF E_I E_D H lo hi EO EI ED : ℕ} {eo eI eD : ℕ → ℕ} {keep : ℕ → Bool}
    (hy : Sr2nbuEHyp lim μ IN numR numI Q h E_OFF E_I E_D H lo hi EO EI ED eo eI eD keep)
    (hμ : ∀ a < IN, μ' a = μ a) :
    Sr2nbuEHyp lim μ' IN numR numI Q h E_OFF E_I E_D H lo hi EO EI ED eo eI eD keep where
  sw := hy.sw
  Q1 := hy.Q1
  eo0 := hy.eo0
  eoM := fun r hr => by have := hy.inA; rw [hμ _ (by omega)]; exact hy.eoM r hr
  mono := hy.mono
  inA := hy.inA
  inO := hy.inO
  rd := fun r hr p h1 h2 => by
    obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := hy.rd r hr p h1 h2
    rw [hμ _ a3, hμ _ a4, hμ _ a5]
    exact ⟨a1, a2, a3, a4, a5, a6, a7⟩
  o1 := hy.o1
  o2 := hy.o2
  o3 := hy.o3

lemma Sr2nbuEHyp.eo_le {lim : Limits} {μ : ℕ → ℤ}
    {IN numR numI Q h E_OFF E_I E_D H lo hi EO EI ED : ℕ} {eo eI eD : ℕ → ℕ} {keep : ℕ → Bool}
    (hy : Sr2nbuEHyp lim μ IN numR numI Q h E_OFF E_I E_D H lo hi EO EI ED eo eI eD keep)
    {a b : ℕ} (hab : a ≤ b) (hb : b ≤ numR) : eo a ≤ eo b := by
  induction b with
  | zero => have : a = 0 := by omega
            subst this; exact le_rfl
  | succ b ih =>
    rcases Nat.eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    · exact le_trans (ih (by omega) (by omega)) (hy.mono b (by omega))


lemma sr2nbuEInv_skip {μ μ2 : ℕ → ℤ} {EO EI ED Eend h : ℕ} {eo eI eD : ℕ → ℕ} {keep : ℕ → Bool}
    {r p : ℕ} (hinv : Sr2nbuEInv μ μ2 EO EI ED Eend h eo eI eD keep r p) (hk : keep p = false) :
    Sr2nbuEInv μ μ2 EO EI ED Eend h eo eI eD keep r (p + 1) := by
  obtain ⟨h1, h2, h3⟩ := hinv
  refine ⟨h1, fun q hq hkq => ?_, h3⟩
  rcases Nat.lt_succ_iff_lt_or_eq.mp hq with hq | rfl
  · exact h2 q hq hkq
  · rw [hk] at hkq; exact absurd hkq (by simp)

lemma sr2nbuEInv_keep {μ μ2 : ℕ → ℤ} {EO EI ED h nR tot : ℕ} {eo eI eD : ℕ → ℕ}
    {keep : ℕ → Bool} {r p : ℕ} (hinv : Sr2nbuEInv μ μ2 EO EI ED (ED + tot) h eo eI eD keep r p)
    (hk : keep p = true) (hr : r ≤ nR + 1) (ho1 : EO + nR + 1 ≤ EI) (ho2 : EI + tot ≤ ED)
    (hK : sr2nbuK keep p < tot) :
    Sr2nbuEInv μ (Function.update (Function.update μ2 (EI + sr2nbuK keep p) (eI p : ℤ))
      (ED + sr2nbuK keep p) ((h * eD p : ℕ) : ℤ)) EO EI ED (ED + tot) h eo eI eD keep r
      (p + 1) := by
  obtain ⟨h1, h2, h3⟩ := hinv
  refine ⟨fun r' hr' => ?_, fun q hq hkq => ?_, fun a ha => ?_⟩
  · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; exact h1 r' hr'
  · rcases Nat.lt_succ_iff_lt_or_eq.mp hq with hq | rfl
    · have := sr2nbuK_lt_of_keep hq hkq
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
      exact h2 q hq hkq
    · refine ⟨?_, Function.update_self _ _ _⟩
      rw [Function.update_of_ne (by omega), Function.update_self]
  · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; exact h3 a ha

set_option maxHeartbeats 4000000 in
theorem sr2nbuEInner_ends {lim : Limits} {P : Program} {d : ℕ} {μ : ℕ → ℤ}
    {IN numR numI Q h E_OFF E_I E_D H lo hi EO EI ED : ℕ} {eo eI eD : ℕ → ℕ} {keep : ℕ → Bool}
    (hy : Sr2nbuEHyp lim μ IN numR numI Q h E_OFF E_I E_D H lo hi EO EI ED eo eI eD keep)
    {r : ℕ} (hr : r < numR) {μ1 : ℕ → ℤ}
    (hinv : Sr2nbuEInv μ μ1 EO EI ED (ED + eo numR) h eo eI eD keep (r + 1) (eo r))
    (x0 y0 z0 : ℤ) :
    Ends lim P d sr2nbuEInner
      ⟨frame (sr2nbuEArgs numR numI Q h E_OFF E_I E_D H lo hi EO EI ED ++
        [(r : ℤ), (sr2nbuK keep (eo r) : ℤ), (eo r : ℤ), (eo (r + 1) : ℤ), x0, y0, z0]), μ1⟩
      (70 * (eo (r + 1) - eo r) + 10)
      (fun σ => ∃ (x y z : ℤ) (μ2 : ℕ → ℤ),
        σ = ⟨frame (sr2nbuEArgs numR numI Q h E_OFF E_I E_D H lo hi EO EI ED ++
          [(r : ℤ), (sr2nbuK keep (eo (r + 1)) : ℤ), (eo (r + 1) : ℤ), (eo (r + 1) : ℤ), x, y, z]),
          μ2⟩ ∧
        Sr2nbuEInv μ μ2 EO EI ED (ED + eo numR) h eo eI eD keep (r + 1) (eo (r + 1))) := by
  have hsw := hy.sw
  have hinO := hy.inO
  have ho1 := hy.o1
  have ho2 := hy.o2
  have ho3 := hy.o3
  have hmr := hy.mono r hr
  have hrN := hy.eo_le (show r + 1 ≤ numR by omega) le_rfl
  unfold sr2nbuEInner
  let I (j : ℕ) (σ : State) : Prop := ∃ (p : ℕ) (x y z : ℤ) (μ2 : ℕ → ℤ), p = eo r + j ∧
    σ = ⟨frame (sr2nbuEArgs numR numI Q h E_OFF E_I E_D H lo hi EO EI ED ++
      [(r : ℤ), (sr2nbuK keep p : ℤ), (p : ℤ), (eo (r + 1) : ℤ), x, y, z]), μ2⟩ ∧
    Sr2nbuEInv μ μ2 EO EI ED (ED + eo numR) h eo eI eD keep (r + 1) p
  refine Ends.whileConst I (eo (r + 1) - eo r) 60 ⟨eo r, x0, y0, z0, μ1, by omega, rfl, hinv⟩
    ?_ ?_ (by simp only [Cond.cost, Expr.cost]; omega)
  · intro j σ hj hI
    obtain ⟨p, x, y, z, μ2, hpj, rfl, hi1, hi2, hi3⟩ := hI
    have hp1 : eo r ≤ p := by omega
    have hp2 : p < eo (r + 1) := by omega
    obtain ⟨mI, mD, aI, aD, aZ, wD, hk⟩ := hy.rd r hr p hp1 hp2
    have hKp := sr2nbuK_le keep (p + 1)
    have hKs := sr2nbuK_succ keep p
    have hKm := sr2nbuK_mono keep (show p ≤ p + 1 by omega)
    have m1 : μ2 ((E_I : ℤ) + (p : ℤ)).toNat = (eI p : ℤ) := by
      rw [show ((E_I : ℤ) + (p : ℤ)).toNat = E_I + p by omega, hi3 _ (by omega)]; exact mI
    have m2 : μ2 ((E_D : ℤ) + (p : ℤ)).toNat = (eD p : ℤ) := by
      rw [show ((E_D : ℤ) + (p : ℤ)).toNat = E_D + p by omega, hi3 _ (by omega)]; exact mD
    set zc := H + (r * numI + eI p) * Q + eD p with hzc
    have hzI : ((H : ℤ) + ((r : ℤ) * (numI : ℤ) + (eI p : ℤ)) * (Q : ℤ) + (eD p : ℤ)) =
        ((zc : ℕ) : ℤ) := by rw [hzc]; push_cast; ring
    have m3 : μ2 zc = μ zc := hi3 _ (by omega)
    have hQ := hy.Q1
    have n1 : (0 : ℤ) ≤ (r : ℤ) * (numI : ℤ) := by positivity
    have n2 : (r : ℤ) * (numI : ℤ) + (eI p : ℤ) ≤ ((r : ℤ) * (numI : ℤ) + (eI p : ℤ)) * (Q : ℤ) :=
      le_mul_of_one_le_right (by positivity) (by exact_mod_cast hQ)
    have hKlt : sr2nbuK keep p < eo numR := by
      have := sr2nbuK_le keep p; omega
    refine ⟨by simp [Cond.Safe], by simp [Cond.Holds, sr2nbuEArgs]; omega, ?_⟩
    have m1' : μ2 (E_I + p) = (eI p : ℤ) := by rw [hi3 _ (by omega)]; exact mI
    have m2' : μ2 (E_D + p) = (eD p : ℤ) := by rw [hi3 _ (by omega)]; exact mD
    light_set (eI p : ℤ) using m1, m1', sr2nbuEArgs
    light_set (eD p : ℤ) using m2, m2', sr2nbuEArgs
    light_set (μ zc) using m3, hzI, sr2nbuEArgs
    light_if c1 nc1 : (μ zc < (lo : ℤ)) using sr2nbuEArgs
    on_goal 2 => light_if c2 nc2 : ((hi : ℤ) < μ zc) using sr2nbuEArgs
    on_goal 3 =>
      have hkt : keep p = true := hk.mpr ⟨by omega, by omega⟩
      light_store (EI + sr2nbuK keep p) (eI p : ℤ) using sr2nbuEArgs
      light_store (ED + sr2nbuK keep p) ((h * eD p : ℕ) : ℤ) using sr2nbuEArgs
      light_set ((sr2nbuK keep p + 1 : ℕ) : ℤ) using sr2nbuEArgs
      light_set ((p + 1 : ℕ) : ℤ) using sr2nbuEArgs
      refine ⟨p + 1, eI p, eD p, μ zc, _, by omega, ?_,
        sr2nbuEInv_keep ⟨hi1, hi2, hi3⟩ hkt (nR := numR) (by omega) ho1 ho2 hKlt⟩
      simp [sr2nbuEArgs, setLocal, sr2nbuK_succ_true hkt]
    all_goals
      have hkf : keep p = false := by
        cases hb : keep p
        · rfl
        · have := hk.mp hb; omega
      light_set ((p + 1 : ℕ) : ℤ) using sr2nbuEArgs
      refine ⟨p + 1, eI p, eD p, μ zc, μ2, by omega, ?_,
        sr2nbuEInv_skip ⟨hi1, hi2, hi3⟩ hkf⟩
      simp [sr2nbuEArgs, setLocal, sr2nbuK_succ_false hkf]
  · intro σ hI
    obtain ⟨p, x, y, z, μ2, hpj, rfl, hinv'⟩ := hI
    refine ⟨by simp [Cond.Safe], by simp [Cond.Holds, sr2nbuEArgs]; omega, ?_⟩
    refine ⟨x, y, z, μ2, ?_, ?_⟩
    · have : p = eo (r + 1) := by omega
      subst this; rfl
    · have : p = eo (r + 1) := by omega
      subst this; exact hinv'

end APSPResearch.Modular.SharedRows

namespace APSPResearch.Modular.SharedRows

open Light

lemma sr2nbuEInv_off {μ μ2 : ℕ → ℤ} {EO EI ED h nR tot : ℕ} {eo eI eD : ℕ → ℕ}
    {keep : ℕ → Bool} {r : ℕ} (hinv : Sr2nbuEInv μ μ2 EO EI ED (ED + tot) h eo eI eD keep r (eo r))
    (hr : r < nR) (ho1 : EO + nR ≤ EI) (ho2 : EI ≤ ED) (hK : ∀ q < eo r, keep q = true → sr2nbuK keep q < tot) :
    Sr2nbuEInv μ (Function.update μ2 (EO + r) (sr2nbuK keep (eo r) : ℤ)) EO EI ED (ED + tot) h eo
      eI eD keep (r + 1) (eo r) := by
  obtain ⟨h1, h2, h3⟩ := hinv
  refine ⟨fun r' hr' => ?_, fun q hq hkq => ?_, fun a ha => ?_⟩
  · rcases Nat.lt_succ_iff_lt_or_eq.mp hr' with hr' | rfl
    · rw [Function.update_of_ne (by omega)]; exact h1 r' hr'
    · exact Function.update_self _ _ _
  · have := hK q hq hkq
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; exact h2 q hq hkq
  · rw [Function.update_of_ne (by omega)]; exact h3 a ha

set_option maxHeartbeats 4000000 in
/-- **The `E` filter.** -/
theorem sr2nbuE_meets {lim : Limits} {P : Program} {pp d : ℕ} {μ : ℕ → ℤ}
    {IN numR numI Q h E_OFF E_I E_D H lo hi EO EI ED : ℕ} {eo eI eD : ℕ → ℕ} {keep : ℕ → Bool}
    (hp : P[pp]? = some sr2nbuEBody)
    (hy : Sr2nbuEHyp lim μ IN numR numI Q h E_OFF E_I E_D H lo hi EO EI ED eo eI eD keep) :
    Meets lim P pp d (sr2nbuEArgs numR numI Q h E_OFF E_I E_D H lo hi EO EI ED) μ
      (sr2nbuESteps numR (eo numR))
      (fun res μ' => res = (sr2nbuK keep (eo numR) : ℤ) ∧
        Sr2nbuEInv μ μ' EO EI ED (ED + eo numR) h eo eI eD keep (numR + 1) (eo numR)) := by
  have hsw := hy.sw
  have hinO := hy.inO
  have ho1 := hy.o1
  have ho2 := hy.o2
  have ho3 := hy.o3
  have hinA := hy.inA
  have heoN : ∀ r ≤ numR, eo r ≤ eo numR := fun r hr => hy.eo_le hr le_rfl
  have hKN : ∀ q < eo numR, sr2nbuK keep q < eo numR := fun q hq =>
    lt_of_le_of_lt (sr2nbuK_le keep q) hq
  refine Meets.of_body hp ?_
  unfold sr2nbuEBody
  set A := sr2nbuEArgs numR numI Q h E_OFF E_I E_D H lo hi EO EI ED with hA
  let I (r : ℕ) (σ : State) : Prop := ∃ (p e x y z : ℤ) (μ' : ℕ → ℤ),
    σ = ⟨frame (A ++ [(r : ℤ), (sr2nbuK keep (eo r) : ℤ), p, e, x, y, z]), μ'⟩ ∧
    Sr2nbuEInv μ μ' EO EI ED (ED + eo numR) h eo eI eD keep r (eo r)
  have hloop : Ends lim P d (.while (v 13 <' v 0)
    (.store (v 10 +' v 13) (v 14) ;;
     .set 15 (M (v 4 +' v 13)) ;;
     .set 16 (M (v 4 +' v 13 +' k 1)) ;;
     sr2nbuEInner ;;
     .set 13 (v 13 +' k 1)))
      ⟨frame (A ++ [0, 0, 0, 0, 0, 0, 0]), μ⟩
      (∑ r ∈ Finset.range numR, (3 + 1 + (40 + 70 * (eo (r + 1) - eo r))) + 4) (I numR) := by
    refine Ends.while I numR (fun r => 40 + 70 * (eo (r + 1) - eo r))
      ⟨0, 0, 0, 0, 0, μ, by simp [hy.eo0], fun _ h => absurd h (by omega),
        fun q hq => absurd hq (by rw [hy.eo0]; omega), fun _ _ => rfl⟩ ?_ ?_
    · intro r σ hr hI
      obtain ⟨p0, e0, x, y, z, μ', rfl, hinv⟩ := hI
      have hmr := hy.mono r hr
      have hr1 := heoN (r + 1) (by omega)
      have hinv1 := sr2nbuEInv_off hinv hr (by omega) (by omega) (fun q hq _ => hKN q (by omega))
      have hfr := hinv.2.2
      refine ⟨by simp [Cond.Safe], by simp [Cond.Holds, hA, sr2nbuEArgs]; exact_mod_cast hr, ?_⟩
      have mA : Function.update μ' (EO + r) (sr2nbuK keep (eo r) : ℤ)
          ((E_OFF : ℤ) + (r : ℤ)).toNat = (eo r : ℤ) := by
        rw [show ((E_OFF : ℤ) + (r : ℤ)).toNat = E_OFF + r by omega,
          Function.update_of_ne (by omega), hfr _ (by omega)]
        exact hy.eoM r (by omega)
      have mB : Function.update μ' (EO + r) (sr2nbuK keep (eo r) : ℤ)
          ((E_OFF : ℤ) + (r : ℤ) + 1).toNat = (eo (r + 1) : ℤ) := by
        rw [show ((E_OFF : ℤ) + (r : ℤ) + 1).toNat = E_OFF + (r + 1) by omega,
          Function.update_of_ne (by omega), hfr _ (by omega)]
        exact hy.eoM (r + 1) (by omega)
      have mA' : Function.update μ' (EO + r) (sr2nbuK keep (eo r) : ℤ) (E_OFF + r) = (eo r : ℤ) := by
        rw [← mA, show ((E_OFF : ℤ) + (r : ℤ)).toNat = E_OFF + r by omega]
      have mB' : Function.update μ' (EO + r) (sr2nbuK keep (eo r) : ℤ) (E_OFF + r + 1) =
          (eo (r + 1) : ℤ) := by
        rw [← mB, show ((E_OFF : ℤ) + (r : ℤ) + 1).toNat = E_OFF + r + 1 by omega]
      have mB'' : Function.update μ' (EO + r) (sr2nbuK keep (eo r) : ℤ) (E_OFF + (r + 1)) =
          (eo (r + 1) : ℤ) := by rw [← mB', Nat.add_assoc]
      light_store (EO + r) (sr2nbuK keep (eo r) : ℤ) using hA, sr2nbuEArgs
      light_set (eo r : ℤ) using mA, mA', hA, sr2nbuEArgs
      light_set (eo (r + 1) : ℤ) using mB, mB', mB'', hA, sr2nbuEArgs
      have key : ∀ (l : List ℤ) (T' : ℕ),
          frame l = frame (A ++ [(r : ℤ), (sr2nbuK keep (eo r) : ℤ), (eo r : ℤ),
            (eo (r + 1) : ℤ), x, y, z]) → 70 * (eo (r + 1) - eo r) + 10 + 4 ≤ T' →
          Ends lim P d (sr2nbuEInner ;; .set 13 (v 13 +' k 1))
            ⟨frame l, Function.update μ' (EO + r) (sr2nbuK keep (eo r) : ℤ)⟩ T' (I (r + 1)) := by
        intro l T' hl hT'
        rw [hl]
        refine Ends.pieceThen (sr2nbuEInner_ends hy hr hinv1 x y z) ?_ (by omega)
        rintro σ ⟨x', y', z', μ2, rfl, hinv2⟩
        light_set ((r + 1 : ℕ) : ℤ) using hA, sr2nbuEArgs
        exact ⟨(eo (r + 1) : ℤ), (eo (r + 1) : ℤ), x', y', z', μ2,
          by simp [hA, sr2nbuEArgs, setLocal], hinv2⟩
      exact key _ _ (by simp [hA, sr2nbuEArgs, setLocal]) (by simp only [Expr.cost]; omega)
    · intro σ hI
      obtain ⟨p0, e0, x, y, z, μ', rfl, hinv⟩ := hI
      exact ⟨by simp [Cond.Safe], by simp [Cond.Holds, hA, sr2nbuEArgs],
        ⟨p0, e0, x, y, z, μ', rfl, hinv⟩⟩
  have hsum : ∀ n ≤ numR, ∑ r ∈ Finset.range n, (3 + 1 + (40 + 70 * (eo (r + 1) - eo r))) =
      44 * n + 70 * (eo n - eo 0) := by
    intro n hn
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih (by omega)]
      have := hy.mono n (by omega)
      have := hy.eo_le (Nat.zero_le n) (by omega)
      have hm1 : 70 * (eo (n + 1) - eo n) + 70 * (eo n - eo 0) = 70 * (eo (n + 1) - eo 0) := by
        rw [← Nat.mul_add]; congr 1; omega
      omega
  have hL : frame (A ++ [0, 0, 0, 0, 0, 0, 0]) = frame (setLocal (setLocal A 14 0) 13 0) := by
    rw [show A ++ [(0 : ℤ), 0, 0, 0, 0, 0, 0] = (A ++ [0, 0]) ++ List.replicate 5 0 by
      simp [hA, sr2nbuEArgs], frame_append_zeros]
    simp [hA, sr2nbuEArgs, setLocal]
  have hs := hsum numR le_rfl
  rw [hy.eo0] at hs
  unfold sr2nbuESteps
  light_set (0 : ℤ) using hA, sr2nbuEArgs
  light_set (0 : ℤ) using hA, sr2nbuEArgs
  rw [← hL]
  refine sr_next _ hloop (by rw [hs]; simp only [Expr.cost]; omega) ?_
  rintro σ ⟨p0, e0, x, y, z, μ', rfl, hinv⟩
  light_store (EO + numR) (sr2nbuK keep (eo numR) : ℤ) using hA, sr2nbuEArgs
  refine Ends.setTo (sr2nbuK keep (eo numR) : ℤ) ?_ (by light_side [hA, sr2nbuEArgs])
    (by rw [hs]; simp only [Expr.cost]; omega)
  refine ⟨by simp [hA, sr2nbuEArgs], ?_⟩
  have := sr2nbuEInv_off hinv (nR := numR + 1) (by omega) (by omega) (by omega)
    (fun q hq _ => hKN q hq)
  exact this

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
# S1a-B: the `L` filter of the band CSR builder (`ModSr2StepNodeBuildL`)

`sr2nbuLBody` scans the donor cells of every slot `x < nX` (positions `p ∈ [lo x, lo (x+1))`) and
keeps the cells with `0 ≤ L_VAL[p] < Q` (junk cells are dropped): kept cell `p` goes to output index
`K p = sr2nbuK keep p` (`LV[K p] = h·L_VAL[p]`), and `LO[x] = K (lo x)`.

Args `[nX, Q, h, L_OFF, L_VAL, LO, LV]`; locals `7: x`, `8: c`, `9: p`, `10: end`, `11: y`.
Returns `K (lo nX)`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- Inner scan of one slot. -/
def sr2nbuLInner : Stmt :=
  .while (v 9 <' v 10)
   (.set 11 (M (v 4 +' v 9)) ;;
    .ite (v 11 <' k 0) .skip
      (.ite (v 11 <' v 1)
        (.store (v 6 +' v 8) (v 2 *' v 11) ;;
         .set 8 (v 8 +' k 1))
        .skip) ;;
    .set 9 (v 9 +' k 1))

/-- The `L` filter. -/
def sr2nbuLBody : Stmt :=
  .set 8 (k 0) ;; .set 7 (k 0) ;;
  .while (v 7 <' v 0)
    (.store (v 5 +' v 7) (v 8) ;;
     .set 9 (M (v 3 +' v 7)) ;;
     .set 10 (M (v 3 +' v 7 +' k 1)) ;;
     sr2nbuLInner ;;
     .set 7 (v 7 +' k 1)) ;;
  .store (v 5 +' v 0) (v 8) ;;
  .set 0 (v 8)

/-- Steps of the `L` filter. -/
def sr2nbuLSteps (nX tot : ℕ) : ℕ := 50 * nX + 50 * tot + 20

/-- The argument list. -/
def sr2nbuLArgs (nX Q h L_OFF L_VAL LO LV : ℕ) : List ℤ :=
  [(nX : ℤ), (Q : ℤ), (h : ℤ), (L_OFF : ℤ), (L_VAL : ℤ), (LO : ℤ), (LV : ℤ)]

/-- Hypotheses of the `L` filter. -/
structure Sr2nbuLHyp (lim : Limits) (μ : ℕ → ℤ) (IN nX Q h L_OFF L_VAL LO LV : ℕ) (lo : ℕ → ℕ)
    (keep : ℕ → Bool) : Prop where
  sw : (lim.space : ℤ) ≤ lim.word
  hQw : (h : ℤ) * (Q : ℤ) ≤ lim.word
  lo0 : lo 0 = 0
  loM : ∀ x ≤ nX, μ (L_OFF + x) = (lo x : ℤ)
  mono : ∀ x < nX, lo x ≤ lo (x + 1)
  inA : L_OFF + nX + 1 ≤ IN
  inO : IN ≤ LO
  rd : ∀ p < lo nX, L_VAL + p < IN ∧
    (keep p = true ↔ (0 ≤ μ (L_VAL + p) ∧ μ (L_VAL + p) < (Q : ℤ)))
  o1 : LO + nX + 1 ≤ LV
  o2 : LV + lo nX ≤ lim.space

/-- Memory invariant: offsets of slots `< x`, kept cells `< p`, nothing else changed. -/
def Sr2nbuLInv (μ μ' : ℕ → ℤ) (L_VAL LO LV Lend h : ℕ) (lo : ℕ → ℕ) (keep : ℕ → Bool)
    (x p : ℕ) : Prop :=
  (∀ x' < x, μ' (LO + x') = (sr2nbuK keep (lo x') : ℤ)) ∧
  (∀ q < p, keep q = true → μ' (LV + sr2nbuK keep q) = (h : ℤ) * μ (L_VAL + q)) ∧
  (∀ a, (a < LO ∨ Lend ≤ a) → μ' a = μ a)

/-- The hypotheses only read memory below `IN`. -/
lemma Sr2nbuLHyp.congr {lim : Limits} {μ μ' : ℕ → ℤ} {IN nX Q h L_OFF L_VAL LO LV : ℕ}
    {lo : ℕ → ℕ} {keep : ℕ → Bool} (hy : Sr2nbuLHyp lim μ IN nX Q h L_OFF L_VAL LO LV lo keep)
    (hμ : ∀ a < IN, μ' a = μ a) : Sr2nbuLHyp lim μ' IN nX Q h L_OFF L_VAL LO LV lo keep where
  sw := hy.sw
  hQw := hy.hQw
  lo0 := hy.lo0
  loM := fun x hx => by have := hy.inA; rw [hμ _ (by omega)]; exact hy.loM x hx
  mono := hy.mono
  inA := hy.inA
  inO := hy.inO
  rd := fun p hp => by
    obtain ⟨a1, a2⟩ := hy.rd p hp
    rw [hμ _ a1]
    exact ⟨a1, a2⟩
  o1 := hy.o1
  o2 := hy.o2

lemma Sr2nbuLHyp.lo_le {lim : Limits} {μ : ℕ → ℤ} {IN nX Q h L_OFF L_VAL LO LV : ℕ}
    {lo : ℕ → ℕ} {keep : ℕ → Bool} (hy : Sr2nbuLHyp lim μ IN nX Q h L_OFF L_VAL LO LV lo keep)
    {a b : ℕ} (hab : a ≤ b) (hb : b ≤ nX) : lo a ≤ lo b := by
  induction b with
  | zero => have : a = 0 := by omega
            subst this; exact le_rfl
  | succ b ih =>
    rcases Nat.eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    · exact le_trans (ih (by omega) (by omega)) (hy.mono b (by omega))

lemma sr2nbuLInv_skip {μ μ2 : ℕ → ℤ} {L_VAL LO LV Lend h : ℕ} {lo : ℕ → ℕ} {keep : ℕ → Bool}
    {x p : ℕ} (hinv : Sr2nbuLInv μ μ2 L_VAL LO LV Lend h lo keep x p) (hk : keep p = false) :
    Sr2nbuLInv μ μ2 L_VAL LO LV Lend h lo keep x (p + 1) := by
  obtain ⟨h1, h2, h3⟩ := hinv
  refine ⟨h1, fun q hq hkq => ?_, h3⟩
  rcases Nat.lt_succ_iff_lt_or_eq.mp hq with hq | rfl
  · exact h2 q hq hkq
  · rw [hk] at hkq; exact absurd hkq (by simp)

lemma sr2nbuLInv_keep {μ μ2 : ℕ → ℤ} {L_VAL LO LV h nX tot : ℕ} {lo : ℕ → ℕ}
    {keep : ℕ → Bool} {x p : ℕ} (hinv : Sr2nbuLInv μ μ2 L_VAL LO LV (LV + tot) h lo keep x p)
    (hk : keep p = true) (hx : x ≤ nX + 1) (ho1 : LO + nX + 1 ≤ LV)
    (hK : sr2nbuK keep p < tot) :
    Sr2nbuLInv μ (Function.update μ2 (LV + sr2nbuK keep p) ((h : ℤ) * μ (L_VAL + p))) L_VAL LO LV
      (LV + tot) h lo keep x (p + 1) := by
  obtain ⟨h1, h2, h3⟩ := hinv
  refine ⟨fun x' hx' => ?_, fun q hq hkq => ?_, fun a ha => ?_⟩
  · rw [Function.update_of_ne (by omega)]; exact h1 x' hx'
  · rcases Nat.lt_succ_iff_lt_or_eq.mp hq with hq | rfl
    · have := sr2nbuK_lt_of_keep hq hkq
      rw [Function.update_of_ne (by omega)]
      exact h2 q hq hkq
    · exact Function.update_self _ _ _
  · rw [Function.update_of_ne (by omega)]; exact h3 a ha

lemma sr2nbuLInv_off {μ μ2 : ℕ → ℤ} {L_VAL LO LV h nX tot : ℕ} {lo : ℕ → ℕ}
    {keep : ℕ → Bool} {x : ℕ} (hinv : Sr2nbuLInv μ μ2 L_VAL LO LV (LV + tot) h lo keep x (lo x))
    (hx : x < nX) (ho1 : LO + nX ≤ LV) :
    Sr2nbuLInv μ (Function.update μ2 (LO + x) (sr2nbuK keep (lo x) : ℤ)) L_VAL LO LV (LV + tot) h
      lo keep (x + 1) (lo x) := by
  obtain ⟨h1, h2, h3⟩ := hinv
  refine ⟨fun x' hx' => ?_, fun q hq hkq => ?_, fun a ha => ?_⟩
  · rcases Nat.lt_succ_iff_lt_or_eq.mp hx' with hx' | rfl
    · rw [Function.update_of_ne (by omega)]; exact h1 x' hx'
    · exact Function.update_self _ _ _
  · rw [Function.update_of_ne (by omega)]; exact h2 q hq hkq
  · rw [Function.update_of_ne (by omega)]; exact h3 a ha

set_option maxHeartbeats 4000000 in
theorem sr2nbuLInner_ends {lim : Limits} {P : Program} {d : ℕ} {μ : ℕ → ℤ}
    {IN nX Q h L_OFF L_VAL LO LV : ℕ} {lo : ℕ → ℕ} {keep : ℕ → Bool}
    (hy : Sr2nbuLHyp lim μ IN nX Q h L_OFF L_VAL LO LV lo keep)
    {x : ℕ} (hx : x < nX) {μ1 : ℕ → ℤ}
    (hinv : Sr2nbuLInv μ μ1 L_VAL LO LV (LV + lo nX) h lo keep (x + 1) (lo x)) (y0 : ℤ) :
    Ends lim P d sr2nbuLInner
      ⟨frame (sr2nbuLArgs nX Q h L_OFF L_VAL LO LV ++
        [(x : ℤ), (sr2nbuK keep (lo x) : ℤ), (lo x : ℤ), (lo (x + 1) : ℤ), y0]), μ1⟩
      (40 * (lo (x + 1) - lo x) + 10)
      (fun σ => ∃ (y : ℤ) (μ2 : ℕ → ℤ),
        σ = ⟨frame (sr2nbuLArgs nX Q h L_OFF L_VAL LO LV ++
          [(x : ℤ), (sr2nbuK keep (lo (x + 1)) : ℤ), (lo (x + 1) : ℤ), (lo (x + 1) : ℤ), y]),
          μ2⟩ ∧
        Sr2nbuLInv μ μ2 L_VAL LO LV (LV + lo nX) h lo keep (x + 1) (lo (x + 1))) := by
  have hsw := hy.sw
  have hinO := hy.inO
  have ho1 := hy.o1
  have ho2 := hy.o2
  have hQw := hy.hQw
  have hmx := hy.mono x hx
  have hxN := hy.lo_le (show x + 1 ≤ nX by omega) le_rfl
  unfold sr2nbuLInner
  let I (j : ℕ) (σ : State) : Prop := ∃ (p : ℕ) (y : ℤ) (μ2 : ℕ → ℤ), p = lo x + j ∧
    σ = ⟨frame (sr2nbuLArgs nX Q h L_OFF L_VAL LO LV ++
      [(x : ℤ), (sr2nbuK keep p : ℤ), (p : ℤ), (lo (x + 1) : ℤ), y]), μ2⟩ ∧
    Sr2nbuLInv μ μ2 L_VAL LO LV (LV + lo nX) h lo keep (x + 1) p
  refine Ends.whileConst I (lo (x + 1) - lo x) 30 ⟨lo x, y0, μ1, by omega, rfl, hinv⟩
    ?_ ?_ (by simp only [Cond.cost, Expr.cost]; omega)
  · intro j σ hj hI
    obtain ⟨p, y, μ2, hpj, rfl, hi1, hi2, hi3⟩ := hI
    have hp1 : lo x ≤ p := by omega
    have hp2 : p < lo (x + 1) := by omega
    obtain ⟨aV, hk⟩ := hy.rd p (by omega)
    have hKp := sr2nbuK_le keep (p + 1)
    have hKs := sr2nbuK_succ keep p
    set yv := μ (L_VAL + p) with hyv
    have m1 : μ2 ((L_VAL : ℤ) + (p : ℤ)).toNat = yv := by
      rw [show ((L_VAL : ℤ) + (p : ℤ)).toNat = L_VAL + p by omega, hi3 _ (by omega)]
    have hKlt : sr2nbuK keep p < lo nX := by
      have := sr2nbuK_le keep p; omega
    refine ⟨by simp [Cond.Safe], by simp [Cond.Holds, sr2nbuLArgs]; omega, ?_⟩
    have m1' : μ2 (L_VAL + p) = yv := hi3 _ (by omega)
    light_set yv using m1, m1', sr2nbuLArgs
    light_if c1 nc1 : (yv < 0) using sr2nbuLArgs
    on_goal 2 => light_if c2 nc2 : (yv < (Q : ℤ)) using sr2nbuLArgs
    on_goal 2 =>
      have hkt : keep p = true := hk.mpr ⟨by omega, by omega⟩
      have hw1 : (h : ℤ) * yv ≤ (h : ℤ) * (Q : ℤ) :=
        mul_le_mul_of_nonneg_left (by omega) (by positivity)
      have hw2 : (0 : ℤ) ≤ (h : ℤ) * yv := mul_nonneg (by positivity) (by omega)
      light_store (LV + sr2nbuK keep p) ((h : ℤ) * yv) using sr2nbuLArgs
      light_set ((sr2nbuK keep p + 1 : ℕ) : ℤ) using sr2nbuLArgs
      light_set ((p + 1 : ℕ) : ℤ) using sr2nbuLArgs
      refine ⟨p + 1, yv, Function.update μ2 (LV + sr2nbuK keep p) ((h : ℤ) * μ (L_VAL + p)),
        by omega, ?_, sr2nbuLInv_keep ⟨hi1, hi2, hi3⟩ hkt (nX := nX) (by omega) ho1 hKlt⟩
      simp [sr2nbuLArgs, setLocal, sr2nbuK_succ_true hkt, hyv]
    all_goals
      have hkf : keep p = false := by
        cases hb : keep p
        · rfl
        · have := hk.mp hb; omega
      light_set ((p + 1 : ℕ) : ℤ) using sr2nbuLArgs
      refine ⟨p + 1, yv, μ2, by omega, ?_, sr2nbuLInv_skip ⟨hi1, hi2, hi3⟩ hkf⟩
      simp [sr2nbuLArgs, setLocal, sr2nbuK_succ_false hkf]
  · intro σ hI
    obtain ⟨p, y, μ2, hpj, rfl, hinv'⟩ := hI
    refine ⟨by simp [Cond.Safe], by simp [Cond.Holds, sr2nbuLArgs]; omega, ?_⟩
    have : p = lo (x + 1) := by omega
    subst this
    exact ⟨y, μ2, rfl, hinv'⟩

set_option maxHeartbeats 4000000 in
/-- **The `L` filter.** -/
theorem sr2nbuL_meets {lim : Limits} {P : Program} {pp d : ℕ} {μ : ℕ → ℤ}
    {IN nX Q h L_OFF L_VAL LO LV : ℕ} {lo : ℕ → ℕ} {keep : ℕ → Bool}
    (hp : P[pp]? = some sr2nbuLBody)
    (hy : Sr2nbuLHyp lim μ IN nX Q h L_OFF L_VAL LO LV lo keep) :
    Meets lim P pp d (sr2nbuLArgs nX Q h L_OFF L_VAL LO LV) μ (sr2nbuLSteps nX (lo nX))
      (fun res μ' => res = (sr2nbuK keep (lo nX) : ℤ) ∧
        Sr2nbuLInv μ μ' L_VAL LO LV (LV + lo nX) h lo keep (nX + 1) (lo nX)) := by
  have hsw := hy.sw
  have hinO := hy.inO
  have ho1 := hy.o1
  have ho2 := hy.o2
  have hinA := hy.inA
  have hloN : ∀ x ≤ nX, lo x ≤ lo nX := fun x hx => hy.lo_le hx le_rfl
  refine Meets.of_body hp ?_
  unfold sr2nbuLBody
  set A := sr2nbuLArgs nX Q h L_OFF L_VAL LO LV with hA
  let I (x : ℕ) (σ : State) : Prop := ∃ (p e y : ℤ) (μ' : ℕ → ℤ),
    σ = ⟨frame (A ++ [(x : ℤ), (sr2nbuK keep (lo x) : ℤ), p, e, y]), μ'⟩ ∧
    Sr2nbuLInv μ μ' L_VAL LO LV (LV + lo nX) h lo keep x (lo x)
  have hloop : Ends lim P d (.while (v 7 <' v 0)
    (.store (v 5 +' v 7) (v 8) ;;
     .set 9 (M (v 3 +' v 7)) ;;
     .set 10 (M (v 3 +' v 7 +' k 1)) ;;
     sr2nbuLInner ;;
     .set 7 (v 7 +' k 1)))
      ⟨frame (A ++ [0, 0, 0, 0, 0]), μ⟩
      (∑ x ∈ Finset.range nX, (3 + 1 + (40 + 40 * (lo (x + 1) - lo x))) + 4) (I nX) := by
    refine Ends.while I nX (fun x => 40 + 40 * (lo (x + 1) - lo x))
      ⟨0, 0, 0, μ, by simp [hy.lo0], fun _ h => absurd h (by omega),
        fun q hq => absurd hq (by rw [hy.lo0]; omega), fun _ _ => rfl⟩ ?_ ?_
    · intro x σ hx hI
      obtain ⟨p0, e0, y, μ', rfl, hinv⟩ := hI
      have hmx := hy.mono x hx
      have hx1 := hloN (x + 1) (by omega)
      have hinv1 := sr2nbuLInv_off hinv hx (by omega)
      have hfr := hinv.2.2
      refine ⟨by simp [Cond.Safe], by simp [Cond.Holds, hA, sr2nbuLArgs]; exact_mod_cast hx, ?_⟩
      have mA : Function.update μ' (LO + x) (sr2nbuK keep (lo x) : ℤ)
          ((L_OFF : ℤ) + (x : ℤ)).toNat = (lo x : ℤ) := by
        rw [show ((L_OFF : ℤ) + (x : ℤ)).toNat = L_OFF + x by omega,
          Function.update_of_ne (by omega), hfr _ (by omega)]
        exact hy.loM x (by omega)
      have mB : Function.update μ' (LO + x) (sr2nbuK keep (lo x) : ℤ)
          ((L_OFF : ℤ) + (x : ℤ) + 1).toNat = (lo (x + 1) : ℤ) := by
        rw [show ((L_OFF : ℤ) + (x : ℤ) + 1).toNat = L_OFF + (x + 1) by omega,
          Function.update_of_ne (by omega), hfr _ (by omega)]
        exact hy.loM (x + 1) (by omega)
      have mA' : Function.update μ' (LO + x) (sr2nbuK keep (lo x) : ℤ) (L_OFF + x) = (lo x : ℤ) := by
        rw [← mA, show ((L_OFF : ℤ) + (x : ℤ)).toNat = L_OFF + x by omega]
      have mB' : Function.update μ' (LO + x) (sr2nbuK keep (lo x) : ℤ) (L_OFF + x + 1) =
          (lo (x + 1) : ℤ) := by
        rw [← mB, show ((L_OFF : ℤ) + (x : ℤ) + 1).toNat = L_OFF + x + 1 by omega]
      have mB'' : Function.update μ' (LO + x) (sr2nbuK keep (lo x) : ℤ) (L_OFF + (x + 1)) =
          (lo (x + 1) : ℤ) := by rw [← mB', Nat.add_assoc]
      light_store (LO + x) (sr2nbuK keep (lo x) : ℤ) using hA, sr2nbuLArgs
      light_set (lo x : ℤ) using mA, mA', hA, sr2nbuLArgs
      light_set (lo (x + 1) : ℤ) using mB, mB', mB'', hA, sr2nbuLArgs
      have key : ∀ (l : List ℤ) (T' : ℕ),
          frame l = frame (A ++ [(x : ℤ), (sr2nbuK keep (lo x) : ℤ), (lo x : ℤ),
            (lo (x + 1) : ℤ), y]) → 40 * (lo (x + 1) - lo x) + 10 + 4 ≤ T' →
          Ends lim P d (sr2nbuLInner ;; .set 7 (v 7 +' k 1))
            ⟨frame l, Function.update μ' (LO + x) (sr2nbuK keep (lo x) : ℤ)⟩ T' (I (x + 1)) := by
        intro l T' hl hT'
        rw [hl]
        refine Ends.pieceThen (sr2nbuLInner_ends hy hx hinv1 y) ?_ (by omega)
        rintro σ ⟨y', μ2, rfl, hinv2⟩
        light_set ((x + 1 : ℕ) : ℤ) using hA, sr2nbuLArgs
        exact ⟨(lo (x + 1) : ℤ), (lo (x + 1) : ℤ), y', μ2,
          by simp [hA, sr2nbuLArgs, setLocal], hinv2⟩
      exact key _ _ (by simp [hA, sr2nbuLArgs, setLocal]) (by simp only [Expr.cost]; omega)
    · intro σ hI
      obtain ⟨p0, e0, y, μ', rfl, hinv⟩ := hI
      exact ⟨by simp [Cond.Safe], by simp [Cond.Holds, hA, sr2nbuLArgs],
        ⟨p0, e0, y, μ', rfl, hinv⟩⟩
  have hsum : ∀ n ≤ nX, ∑ x ∈ Finset.range n, (3 + 1 + (40 + 40 * (lo (x + 1) - lo x))) =
      44 * n + 40 * (lo n - lo 0) := by
    intro n hn
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih (by omega)]
      have := hy.mono n (by omega)
      have := hy.lo_le (Nat.zero_le n) (by omega)
      have hm1 : 40 * (lo (n + 1) - lo n) + 40 * (lo n - lo 0) = 40 * (lo (n + 1) - lo 0) := by
        rw [← Nat.mul_add]; congr 1; omega
      omega
  have hL : frame (A ++ [0, 0, 0, 0, 0]) = frame (setLocal (setLocal A 8 0) 7 0) := by
    rw [show A ++ [(0 : ℤ), 0, 0, 0, 0] = (A ++ [0, 0]) ++ List.replicate 3 0 by
      simp [hA, sr2nbuLArgs], frame_append_zeros]
    simp [hA, sr2nbuLArgs, setLocal]
  have hs := hsum nX le_rfl
  rw [hy.lo0] at hs
  unfold sr2nbuLSteps
  light_set (0 : ℤ) using hA, sr2nbuLArgs
  light_set (0 : ℤ) using hA, sr2nbuLArgs
  rw [← hL]
  refine sr_next _ hloop (by rw [hs]; simp only [Expr.cost]; omega) ?_
  rintro σ ⟨p0, e0, y, μ', rfl, hinv⟩
  light_store (LO + nX) (sr2nbuK keep (lo nX) : ℤ) using hA, sr2nbuLArgs
  refine Ends.setTo (sr2nbuK keep (lo nX) : ℤ) ?_ (by light_side [hA, sr2nbuLArgs])
    (by rw [hs]; simp only [Expr.cost]; omega)
  exact ⟨by simp [hA, sr2nbuLArgs], sr2nbuLInv_off hinv (nX := nX + 1) (by omega) (by omega)⟩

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
# S1a-B: the band CSR from the filtered memory (`ModSr2StepNodeBuildCsr`)

Pure part of the band builder: a memory `μF` that holds, at the layout `sr2nbAddr`,

* the adapted table (`h·T` at enabled cells, `1` at disabled ones),
* the kept reads (`lo ≤ deg ≤ hi`) at their ranks `KE p`, with `E_D` scaled by `h = 2^s`, and row
  offsets `KE (eOff r)`,
* the kept donor cells (values in `[0, 2^w)`) at their ranks `KL p`, scaled by `h`, and slot
  offsets `KL (lOff x)`,

carries a valid CSR of `sr2maInst (sr2nbInst inst deg lo hi) eyMask s`.
-/

namespace APSPResearch.Modular.SharedRows

section
variable {numR numI numJ w : ℕ} {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ}

/-- Keep read `p` iff it lies in a row `v` with `lo ≤ deg v (eI p) (eD p) ≤ hi`. -/
def sr2nbuKeepE (csr : SrListCsr inst μ) (deg : Fin numR → Fin numI → ZMod (2 ^ w) → ℕ)
    (lo hi : ℕ) (p : ℕ) : Bool :=
  decide (∃ v : Fin numR, csr.eOff v.val ≤ p ∧ p < csr.eOff (v.val + 1) ∧
    lo ≤ deg v (csr.eI p) (csr.eD p) ∧ deg v (csr.eI p) (csr.eD p) ≤ hi)

/-- Keep donor cell `p` iff its value lies in `[0, 2^w)`. -/
def sr2nbuKeepL (csr : SrListCsr inst μ) (p : ℕ) : Bool :=
  decide (0 ≤ μ (csr.L_VAL + p) ∧ μ (csr.L_VAL + p) < ((2 ^ w : ℕ) : ℤ))

/-- The row of a read is unique. -/
lemma sr2nbu_row_unique (csr : SrListCsr inst μ) {v v' : Fin numR} {p : ℕ}
    (h1 : csr.eOff v.val ≤ p) (h2 : p < csr.eOff (v.val + 1))
    (h3 : csr.eOff v'.val ≤ p) (h4 : p < csr.eOff (v'.val + 1)) : v = v' := by
  apply Fin.ext
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · have := csr.eOff_mono_le (show v.val + 1 ≤ v'.val by omega) (by have := v'.isLt; omega)
    omega
  · have := csr.eOff_mono_le (show v'.val + 1 ≤ v.val by omega) (by have := v.isLt; omega)
    omega

lemma sr2nbuKeepE_iff (csr : SrListCsr inst μ) (deg : Fin numR → Fin numI → ZMod (2 ^ w) → ℕ)
    (lo hi : ℕ) {v : Fin numR} {p : ℕ} (h1 : csr.eOff v.val ≤ p) (h2 : p < csr.eOff (v.val + 1)) :
    sr2nbuKeepE csr deg lo hi p = true ↔
      (lo ≤ deg v (csr.eI p) (csr.eD p) ∧ deg v (csr.eI p) (csr.eD p) ≤ hi) := by
  unfold sr2nbuKeepE
  rw [decide_eq_true_iff]
  constructor
  · rintro ⟨v', h3, h4, h5⟩
    rw [sr2nbu_row_unique csr h1 h2 h3 h4]; exact h5
  · intro h; exact ⟨v, h1, h2, h⟩

/-- The kept position written at output index `t` (junk `0` if there is none). -/
noncomputable def sr2nbuInv (keep : ℕ → Bool) (t : ℕ) : ℕ :=
  open Classical in
  if h : ∃ q, keep q = true ∧ sr2nbuK keep q = t then Classical.choose h else 0

lemma sr2nbuInv_K {keep : ℕ → Bool} {q : ℕ} (hk : keep q = true) :
    sr2nbuInv keep (sr2nbuK keep q) = q := by
  have hex : ∃ q', keep q' = true ∧ sr2nbuK keep q' = sr2nbuK keep q := ⟨q, hk, rfl⟩
  unfold sr2nbuInv
  rw [dif_pos hex]
  have := Classical.choose_spec hex
  exact sr2nbuK_inj this.1 hk this.2

end

/-! ## The CSR -/

section
variable {numR numI numJ w s : ℕ} {inst : SrListInst numR numI numJ w} {μ μF : ℕ → ℤ}

lemma sr2nbu_lOff_slot (csr : SrListCsr inst μ) (v : Fin numR) (j : Fin numJ) :
    v.val * numJ + j.val + 1 ≤ numR * numJ := by
  have : (v.val + 1) * numJ ≤ numR * numJ := Nat.mul_le_mul_right numJ v.isLt
  rw [Nat.succ_mul] at this; have := j.isLt; omega

set_option maxHeartbeats 4000000 in
/-- **The band CSR.** -/
theorem sr2nbu_csr (csr : SrListCsr inst μ) (hs : 1 ≤ s)
    (eyMask : Fin numI → Fin numJ → Bool) (lo hi : ℕ) {EY B EO EI ED LO LV : ℕ}
    (hEY : ∀ (i : Fin numI) (j : Fin numJ),
      μ (EY + i.val * numJ + j.val) = if eyMask i j then 1 else 0)
    (hTab : ∀ c < numI * numJ, μF (B + c) =
      if μ (EY + c) = 1 then ((2 ^ s : ℕ) : ℤ) * μ (csr.T_TAB + c) else 1)
    (hEO : ∀ r ≤ numR, μF (EO + r) =
      (sr2nbuK (sr2nbuKeepE csr (srReqDegHist inst eyMask) lo hi) (csr.eOff r) : ℤ))
    (hED : ∀ q < csr.eOff numR, sr2nbuKeepE csr (srReqDegHist inst eyMask) lo hi q = true →
      μF (EI + sr2nbuK (sr2nbuKeepE csr (srReqDegHist inst eyMask) lo hi) q) =
        ((csr.eI q).val : ℤ) ∧
      μF (ED + sr2nbuK (sr2nbuKeepE csr (srReqDegHist inst eyMask) lo hi) q) =
        ((2 ^ s * (csr.eD q).val : ℕ) : ℤ))
    (hLO : ∀ x ≤ numR * numJ, μF (LO + x) = (sr2nbuK (sr2nbuKeepL csr) (csr.lOff x) : ℤ))
    (hLV : ∀ q < csr.lOff (numR * numJ), sr2nbuKeepL csr q = true →
      μF (LV + sr2nbuK (sr2nbuKeepL csr) q) = ((2 ^ s : ℕ) : ℤ) * μ (csr.L_VAL + q)) :
    ∃ csr' : SrListCsr (sr2maInst (sr2nbInst inst (srReqDegHist inst eyMask) lo hi) eyMask s) μF,
      csr'.T_TAB = B ∧ csr'.E_OFF = EO ∧ csr'.E_I = EI ∧ csr'.E_D = ED ∧ csr'.L_OFF = LO ∧
      csr'.L_VAL = LV ∧
      csr'.eOff = (fun r => sr2nbuK (sr2nbuKeepE csr (srReqDegHist inst eyMask) lo hi)
        (csr.eOff r)) ∧
      csr'.lOff = (fun x => sr2nbuK (sr2nbuKeepL csr) (csr.lOff x)) := by
  set deg := srReqDegHist inst eyMask with hdeg
  set kE := sr2nbuKeepE csr deg lo hi with hkE
  set kL := sr2nbuKeepL csr with hkL
  have hEtot : ∀ (v : Fin numR) (p : ℕ), p < csr.eOff (v.val + 1) → p < csr.eOff numR :=
    fun v p hp => lt_of_lt_of_le hp (csr.eOff_mono_le (by have := v.isLt; omega) le_rfl)
  have hLtot : ∀ (v : Fin numR) (j : Fin numJ) (p : ℕ),
      p < csr.lOff (v.val * numJ + j.val + 1) → p < csr.lOff (numR * numJ) := fun v j p hp =>
    lt_of_lt_of_le hp (csr.lOff_mono_le (sr2nbu_lOff_slot csr v j) le_rfl)
  have hEmono : ∀ v : Fin numR, csr.eOff v.val ≤ csr.eOff (v.val + 1) :=
    fun v => csr.heOff_mono v.val v.isLt
  have hLmono : ∀ (v : Fin numR) (j : Fin numJ),
      csr.lOff (v.val * numJ + j.val) ≤ csr.lOff (v.val * numJ + j.val + 1) :=
    fun v j => csr.hlOff_mono _ (by have := sr2nbu_lOff_slot csr v j; omega)
  -- a kept read at an output index of row `v`
  have hEsurj : ∀ (v : Fin numR) (t : ℕ), sr2nbuK kE (csr.eOff v.val) ≤ t →
      t < sr2nbuK kE (csr.eOff (v.val + 1)) →
      ∃ q, csr.eOff v.val ≤ q ∧ q < csr.eOff (v.val + 1) ∧ kE q = true ∧ sr2nbuK kE q = t :=
    fun v t h1 h2 => sr2nbuK_surj kE (hEmono v) h1 h2
  have hLsurj : ∀ (v : Fin numR) (j : Fin numJ) (t : ℕ),
      sr2nbuK kL (csr.lOff (v.val * numJ + j.val)) ≤ t →
      t < sr2nbuK kL (csr.lOff (v.val * numJ + j.val + 1)) →
      ∃ q, csr.lOff (v.val * numJ + j.val) ≤ q ∧ q < csr.lOff (v.val * numJ + j.val + 1) ∧
        kL q = true ∧ sr2nbuK kL q = t :=
    fun v j t h1 h2 => sr2nbuK_surj kL (hLmono v j) h1 h2
  have hEall : ∀ t < sr2nbuK kE (csr.eOff numR),
      ∃ q, q < csr.eOff numR ∧ kE q = true ∧ sr2nbuK kE q = t := by
    intro t ht
    obtain ⟨q, -, h2, h3, h4⟩ := sr2nbuK_surj kE (Nat.zero_le _) (by simp) ht
    exact ⟨q, h2, h3, h4⟩
  have hLall : ∀ t < sr2nbuK kL (csr.lOff (numR * numJ)),
      ∃ q, q < csr.lOff (numR * numJ) ∧ kL q = true ∧ sr2nbuK kL q = t := by
    intro t ht
    obtain ⟨q, -, h2, h3, h4⟩ := sr2nbuK_surj kL (Nat.zero_le _) (by simp) ht
    exact ⟨q, h2, h3, h4⟩
  have hkLv : ∀ q, kL q = true →
      0 ≤ μ (csr.L_VAL + q) ∧ μ (csr.L_VAL + q) < ((2 ^ w : ℕ) : ℤ) := by
    intro q hq
    simpa [hkL, sr2nbuKeepL] using hq
  have hKlt : ∀ {kp : ℕ → Bool} {a b : ℕ}, sr2nbuK kp a < sr2nbuK kp b → a < b := by
    intro kp a b h
    by_contra hc
    have := sr2nbuK_mono kp (show b ≤ a by omega); omega
  refine ⟨{ T_TAB := B, E_OFF := EO, E_I := EI, E_D := ED, L_OFF := LO, L_VAL := LV,
            eOff := fun r => sr2nbuK kE (csr.eOff r),
            eI := fun t => csr.eI (sr2nbuInv kE t),
            eD := fun t => sr2maUp s (csr.eD (sr2nbuInv kE t)),
            lOff := fun x => sr2nbuK kL (csr.lOff x),
            hT := ?_, heOff_zero := ?_, heOff_mono := ?_, heOff_mem := hEO, he_mem := ?_,
            he_sound := ?_, he_nodup := ?_, he_complete := ?_, hlOff_zero := ?_,
            hlOff_mono := ?_, hlOff_mem := hLO, hl_len := ?_, hl_sorted := ?_,
            hl_mem_iff := ?_ },
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · -- table
    intro i j
    have hc : i.val * numJ + j.val < numI * numJ := by
      have : (i.val + 1) * numJ ≤ numI * numJ := Nat.mul_le_mul_right numJ i.isLt
      rw [Nat.succ_mul] at this; have := j.isLt; omega
    rw [show B + i.val * numJ + j.val = B + (i.val * numJ + j.val) by omega, hTab _ hc,
      show EY + (i.val * numJ + j.val) = EY + i.val * numJ + j.val by omega, hEY i j,
      show csr.T_TAB + (i.val * numJ + j.val) = csr.T_TAB + i.val * numJ + j.val by omega,
      csr.hT i j]
    show _ = (((if eyMask i j then sr2maUp s (inst.T i j) else 1 :
      ZMod (2 ^ (w + s)))).val : ℤ)
    by_cases hm : eyMask i j = true
    · rw [if_pos hm, if_pos hm, if_pos rfl, sr2maUp_val]; push_cast; ring
    · rw [if_neg hm, if_neg hm, if_neg (by norm_num)]
      exact (sr2ma_one_val (by omega)).symm
  · show sr2nbuK kE (csr.eOff 0) = 0
    rw [csr.heOff_zero]; rfl
  · intro v hv
    exact sr2nbuK_mono kE (csr.heOff_mono v hv)
  · intro t ht
    obtain ⟨q, hq, hkq, rfl⟩ := hEall t ht
    obtain ⟨e1, e2⟩ := hED q hq hkq
    refine ⟨?_, ?_⟩
    · show _ = ((csr.eI (sr2nbuInv kE (sr2nbuK kE q))).val : ℤ)
      rw [sr2nbuInv_K hkq]; exact e1
    · show _ = ((sr2maUp s (csr.eD (sr2nbuInv kE (sr2nbuK kE q)))).val : ℤ)
      rw [sr2nbuInv_K hkq, sr2maUp_val]; exact e2
  · intro v t h1 h2
    obtain ⟨q, hq1, hq2, hkq, rfl⟩ := hEsurj v t h1 h2
    show sr2maUp s (csr.eD (sr2nbuInv kE (sr2nbuK kE q))) ∈
      ((sr2nbInst inst deg lo hi).E v (csr.eI (sr2nbuInv kE (sr2nbuK kE q)))).map (sr2maEmb s w)
    rw [sr2nbuInv_K hkq]
    refine Finset.mem_map_of_mem (sr2maEmb s w) ?_
    show csr.eD q ∈ (inst.E v (csr.eI q)).filter _
    rw [Finset.mem_filter]
    exact ⟨csr.he_sound v q hq1 hq2, (sr2nbuKeepE_iff csr deg lo hi hq1 hq2).mp hkq⟩
  · intro v t₁ t₂ h1 h2 h3 h4 hI hD
    obtain ⟨q₁, hq1, hq2, hk1, rfl⟩ := hEsurj v t₁ h1 h2
    obtain ⟨q₂, hq3, hq4, hk2, rfl⟩ := hEsurj v t₂ h3 h4
    simp only [sr2nbuInv_K hk1, sr2nbuInv_K hk2] at hI hD
    rw [csr.he_nodup v q₁ q₂ hq1 hq2 hq3 hq4 hI (sr2maUp_injective s hD)]
  · intro v i d hd
    obtain ⟨d₀, hd₀, rfl⟩ := (sr2ma_mem_E _ _ s v i d).mp hd
    have hd₀' : d₀ ∈ (inst.E v i).filter
        (fun e => lo ≤ deg v i e ∧ deg v i e ≤ hi) := hd₀
    rw [Finset.mem_filter] at hd₀'
    obtain ⟨q, h1, h2, h3, h4⟩ := csr.he_complete v i d₀ hd₀'.1
    have hkq : kE q = true := by
      rw [hkE, sr2nbuKeepE_iff csr deg lo hi h1 h2, h3, h4]; exact hd₀'.2
    refine ⟨sr2nbuK kE q, sr2nbuK_mono kE h1, ?_, ?_, ?_⟩
    · exact lt_of_lt_of_le (sr2nbuK_succ_true hkq ▸ Nat.lt_succ_self _)
        (sr2nbuK_mono kE (show q + 1 ≤ csr.eOff (v.val + 1) by omega))
    · show csr.eI (sr2nbuInv kE (sr2nbuK kE q)) = i
      rw [sr2nbuInv_K hkq, h3]
    · show sr2maUp s (csr.eD (sr2nbuInv kE (sr2nbuK kE q))) = sr2maUp s d₀
      rw [sr2nbuInv_K hkq, h4]
  · show sr2nbuK kL (csr.lOff 0) = 0
    rw [csr.hlOff_zero]; rfl
  · intro x hx
    exact sr2nbuK_mono kL (csr.hlOff_mono x hx)
  · intro v j
    show sr2nbuK kL (csr.lOff (v.val * numJ + j.val + 1)) -
      sr2nbuK kL (csr.lOff (v.val * numJ + j.val)) ≤ 2 ^ (w + s)
    have h1 := sr2nbuK_sub_le kL (hLmono v j)
    have h2 := csr.hl_len v j
    have h3 : 2 ^ w ≤ 2 ^ (w + s) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  · intro v j t₁ t₂ h1 h12 h2
    obtain ⟨q₁, hq1, hq2, hk1, rfl⟩ := hLsurj v j t₁ h1 (by omega)
    obtain ⟨q₂, hq3, hq4, hk2, rfl⟩ := hLsurj v j t₂ (by omega) h2
    have hq12 : q₁ < q₂ := hKlt h12
    rw [hLV q₁ (hLtot v j q₁ hq2) hk1, hLV q₂ (hLtot v j q₂ hq4) hk2]
    exact mul_lt_mul_of_pos_left (csr.hl_sorted v j q₁ q₂ hq1 hq12 hq4) (by positivity)
  · intro v j l
    rw [sr2ma_mem_L]
    show (∃ l₀ ∈ inst.L v j, sr2maUp s l₀ = l) ↔ _
    constructor
    · rintro ⟨l₀, hl₀, rfl⟩
      obtain ⟨q, h1, h2, hm⟩ := (csr.hl_mem_iff v j l₀).mp hl₀
      have hkq : kL q = true := by
        simp only [hkL, sr2nbuKeepL, decide_eq_true_eq, hm]
        exact ⟨by positivity, by exact_mod_cast ZMod.val_lt l₀⟩
      refine ⟨sr2nbuK kL q, sr2nbuK_mono kL h1, ?_, ?_⟩
      · exact lt_of_lt_of_le (sr2nbuK_succ_true hkq ▸ Nat.lt_succ_self _)
          (sr2nbuK_mono kL (show q + 1 ≤ csr.lOff (v.val * numJ + j.val + 1) by omega))
      · rw [hLV q (hLtot v j q h2) hkq, hm, sr2maUp_val]; push_cast; ring
    · rintro ⟨t, h1, h2, hm⟩
      obtain ⟨q, hq1, hq2, hkq, rfl⟩ := hLsurj v j t h1 h2
      have hq := hLtot v j q hq2
      obtain ⟨hnn, hlt⟩ := hkLv q hkq
      have hlt' : (μ (csr.L_VAL + q)).toNat < 2 ^ w := by omega
      have hl0v : (((μ (csr.L_VAL + q)).toNat : ZMod (2 ^ w)).val : ℤ) = μ (csr.L_VAL + q) := by
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt', Int.toNat_of_nonneg hnn]
      refine ⟨((μ (csr.L_VAL + q)).toNat : ZMod (2 ^ w)),
        (csr.hl_mem_iff v j _).mpr ⟨q, hq1, hq2, hl0v.symm⟩, ZMod.val_injective _ ?_⟩
      rw [hLV q hq hkq] at hm
      have : ((sr2maUp s ((μ (csr.L_VAL + q)).toNat : ZMod (2 ^ w))).val : ℤ) = (l.val : ℤ) := by
        rw [sr2maUp_val, ← hm]; push_cast; rw [hl0v]
      exact_mod_cast this

end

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
# S1a-B: the band CSR builder (`ModSr2StepNodeBuild`)

Proves `sr2nb_build_done : type_of% @sr2nb_build` (`Sr2NbBuildOK`, `ModSr2StepNodeDefs`).

The program `[sr2nbuMainBody, sr2nbuEBody, sr2nbuLBody]` (entry `0`) writes at `B`, layout
`sr2nbAddr`:

1. the adapted table: `B[c] := h·T[c]` if `EY_MASK[c] = 1`, else `1` (`c < numI·numJ`);
2. `eTot := E_OFF[numR]` and the output addresses;
3. the `E` filter (`sr2nbuEBody`, procedure `1`): reads with `lo ≤ H[(v·numI+i)·Q+d] ≤ hi`, `E_D`
   scaled by `h`;
4. the `L` filter (`sr2nbuLBody`, procedure `2`): donor cells in `[0, Q)`, scaled by `h`.

Main locals: args `0..15` (`numR, numI, numJ, Q, h, T_TAB, E_OFF, E_I, E_D, L_OFF, L_VAL, EY, H,
lo, hi, B`), `16: numI·numJ`, `17: c`, `18: eTot`, `19: EO`, `20: EI`, `21: ED`, `22: LO`,
`23: LV`, `24: result`, `25: numR·numJ`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-! ## 1. The table -/

/-- The main argument list. -/
def sr2nbuMArgs (numR numI numJ Q hh TT E_OFF E_I E_D L_OFF L_VAL EY H lo hi B : ℕ) : List ℤ :=
  [(numR : ℤ), (numI : ℤ), (numJ : ℤ), (Q : ℤ), (hh : ℤ), (TT : ℤ), (E_OFF : ℤ), (E_I : ℤ),
    (E_D : ℤ), (L_OFF : ℤ), (L_VAL : ℤ), (EY : ℤ), (H : ℤ), (lo : ℤ), (hi : ℤ), (B : ℤ)]

/-- The adapted table loop. -/
def sr2nbuTabStmt : Stmt :=
  Stmt.for 17 (v 16)
    (.ite (M (v 11 +' v 17) =' k 1)
      (.store (v 15 +' v 17) (v 4 *' M (v 5 +' v 17)))
      (.store (v 15 +' v 17) (k 1)))

/-- New table cell `c`. -/
def sr2nbuTabNew (μ : ℕ → ℤ) (hh : ℤ) (TT EY c : ℕ) : ℤ :=
  if μ (EY + c) = 1 then hh * μ (TT + c) else 1

/-- Memory after the first `c` table cells. -/
def sr2nbuTabMem (μ : ℕ → ℤ) (hh : ℤ) (B TT EY c : ℕ) : ℕ → ℤ :=
  fun a => if B ≤ a ∧ a < B + c then sr2nbuTabNew μ hh TT EY (a - B) else μ a

lemma sr2nbuTabMem_out {μ : ℕ → ℤ} {hh : ℤ} {B TT EY c a : ℕ} (ha : a < B ∨ B + c ≤ a) :
    sr2nbuTabMem μ hh B TT EY c a = μ a := by
  simp only [sr2nbuTabMem]; rw [if_neg (by omega)]

lemma sr2nbuTabMem_in {μ : ℕ → ℤ} {hh : ℤ} {B TT EY c t : ℕ} (ht : t < c) :
    sr2nbuTabMem μ hh B TT EY c (B + t) = sr2nbuTabNew μ hh TT EY t := by
  simp only [sr2nbuTabMem]; rw [if_pos (by omega), Nat.add_sub_cancel_left]

lemma sr2nbuTabMem_succ (μ : ℕ → ℤ) (hh : ℤ) (B TT EY c : ℕ) :
    Function.update (sr2nbuTabMem μ hh B TT EY c) (B + c) (sr2nbuTabNew μ hh TT EY c) =
      sr2nbuTabMem μ hh B TT EY (c + 1) := by
  funext a
  by_cases ha : a = B + c
  · subst ha; rw [Function.update_self, sr2nbuTabMem_in (by omega)]
  · rw [Function.update_of_ne ha]; simp only [sr2nbuTabMem]
    split_ifs with h1 h2 h2 <;> first | rfl | omega

set_option maxHeartbeats 4000000 in
theorem sr2nbuTab_ends {lim : Limits} {P : Program} {d : ℕ} {μ : ℕ → ℤ}
    {numR numI numJ Q E_OFF E_I E_D L_OFF L_VAL H lo hi n hh TT EY B : ℕ}
    (hrd : ∀ c < n, EY + c < B ∧ TT + c < B ∧ 0 ≤ μ (TT + c) ∧ (hh : ℤ) * μ (TT + c) ≤ lim.word)
    (hsp : B + n ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word) (hw1 : (1 : ℤ) ≤ lim.word) :
    Ends lim P d sr2nbuTabStmt
      ⟨frame (sr2nbuMArgs numR numI numJ Q hh TT E_OFF E_I E_D L_OFF L_VAL EY H lo hi B ++
        [(n : ℤ)]), μ⟩ (25 * n + 10)
      (fun σ => σ = ⟨frame (sr2nbuMArgs numR numI numJ Q hh TT E_OFF E_I E_D L_OFF L_VAL EY H lo
        hi B ++ [(n : ℤ), (n : ℤ)]), sr2nbuTabMem μ (hh : ℤ) B TT EY n⟩) := by
  unfold sr2nbuTabStmt
  refine Ends.forFrame (fun j μ' => μ' = sr2nbuTabMem μ (hh : ℤ) B TT EY j) n
    (by funext a; simp only [sr2nbuTabMem]; rw [if_neg (by omega)]) ?_ ?_ ?_ (by omega)
  · intro j μ' hj hI
    subst hI
    obtain ⟨r1, r2, r3, r4⟩ := hrd j hj
    have r5 : 0 ≤ (hh : ℤ) * μ (TT + j) := mul_nonneg (by positivity) r3
    have m1 : sr2nbuTabMem μ (hh : ℤ) B TT EY j (EY + j) = μ (EY + j) :=
      sr2nbuTabMem_out (by omega)
    have m2 : sr2nbuTabMem μ (hh : ℤ) B TT EY j (TT + j) = μ (TT + j) :=
      sr2nbuTabMem_out (by omega)
    light_if c1 nc1 : (μ (EY + j) = 1) using sr2nbuMArgs, m1, m2
    · light_store (B + j) ((hh : ℤ) * μ (TT + j)) using sr2nbuMArgs, m1, m2
      refine ⟨rfl, ?_⟩
      rw [← sr2nbuTabMem_succ]; simp [sr2nbuTabNew, c1]
    · light_store (B + j) (1 : ℤ) using sr2nbuMArgs, m1, m2
      refine ⟨rfl, ?_⟩
      rw [← sr2nbuTabMem_succ]; simp [sr2nbuTabNew, nc1]
  · intro μ' hI
    subst hI; simp [sr2nbuMArgs, setLocal]
  · intro j μ' hj _
    light_side [sr2nbuMArgs]

/-! ## 2. The main procedure -/

/-- The builder's entry procedure (procedure `0`; calls `1` = `E` filter, `2` = `L` filter). -/
def sr2nbuMainBody : Stmt :=
  .set 16 (v 1 *' v 2) ;;
  sr2nbuTabStmt ;;
  .set 18 (M (v 6 +' v 0)) ;;
  .set 19 (v 15 +' v 16) ;;
  .set 20 (v 19 +' v 0 +' k 1) ;;
  .set 21 (v 20 +' v 18) ;;
  .set 22 (v 21 +' v 18) ;;
  .set 25 (v 0 *' v 2) ;;
  .set 23 (v 22 +' v 25 +' k 1) ;;
  .call 1 [v 0, v 1, v 3, v 4, v 6, v 7, v 8, v 12, v 13, v 14, v 19, v 20, v 21] 24 ;;
  .call 2 [v 25, v 3, v 4, v 9, v 10, v 22, v 23] 24 ;;
  .set 0 (k 0)

/-- Steps of the builder. -/
def sr2nbuMainSteps (nIJ nRJ numR eTot lTot : ℕ) : ℕ :=
  25 * nIJ + 50 * numR + 80 * eTot + 50 * nRJ + 50 * lTot + 200

set_option maxHeartbeats 8000000 in
theorem sr2nbuMain_meets {lim : Limits} {P : Program} {dp : ℕ} {μ : ℕ → ℤ}
    {numR numI numJ Q hh TT E_OFF E_I E_D L_OFF L_VAL EY H lo hi B : ℕ}
    {eo eI eD lof : ℕ → ℕ} {keepE keepL : ℕ → Bool}
    (hp0 : P[0]? = some sr2nbuMainBody) (hp1 : P[1]? = some sr2nbuEBody)
    (hp2 : P[2]? = some sr2nbuLBody) (hd : dp < lim.depth)
    (hyE : Sr2nbuEHyp lim μ B numR numI Q hh E_OFF E_I E_D H lo hi (B + numI * numJ)
      (B + numI * numJ + (numR + 1)) (B + numI * numJ + (numR + 1) + eo numR) eo eI eD keepE)
    (hyL : Sr2nbuLHyp lim μ B (numR * numJ) Q hh L_OFF L_VAL
      (B + numI * numJ + (numR + 1) + eo numR + eo numR)
      (B + numI * numJ + (numR + 1) + eo numR + eo numR + (numR * numJ + 1)) lof keepL)
    (hrd : ∀ c < numI * numJ,
      EY + c < B ∧ TT + c < B ∧ 0 ≤ μ (TT + c) ∧ (hh : ℤ) * μ (TT + c) ≤ lim.word)
    (hw1 : (1 : ℤ) ≤ lim.word) :
    Meets lim P 0 dp (sr2nbuMArgs numR numI numJ Q hh TT E_OFF E_I E_D L_OFF L_VAL EY H lo hi B) μ
      (sr2nbuMainSteps (numI * numJ) (numR * numJ) numR (eo numR) (lof (numR * numJ)))
      (fun r μ' => r = 0 ∧
        (∀ c < numI * numJ, μ' (B + c) = sr2nbuTabNew μ (hh : ℤ) TT EY c) ∧
        (∀ r ≤ numR, μ' (B + numI * numJ + r) = (sr2nbuK keepE (eo r) : ℤ)) ∧
        (∀ q < eo numR, keepE q = true →
          μ' (B + numI * numJ + (numR + 1) + sr2nbuK keepE q) = (eI q : ℤ) ∧
          μ' (B + numI * numJ + (numR + 1) + eo numR + sr2nbuK keepE q) =
            ((hh * eD q : ℕ) : ℤ)) ∧
        (∀ x ≤ numR * numJ, μ' (B + numI * numJ + (numR + 1) + eo numR + eo numR + x) =
          (sr2nbuK keepL (lof x) : ℤ)) ∧
        (∀ q < lof (numR * numJ), keepL q = true →
          μ' (B + numI * numJ + (numR + 1) + eo numR + eo numR + (numR * numJ + 1) +
            sr2nbuK keepL q) = (hh : ℤ) * μ (L_VAL + q)) ∧
        ∀ a, (a < B ∨ B + numI * numJ + (numR + 1) + eo numR + eo numR + (numR * numJ + 1) +
          lof (numR * numJ) ≤ a) → μ' a = μ a) := by
  have hsw := hyE.sw
  have hE1 := hyE.o1
  have hE2 := hyE.o2
  have hE3 := hyE.o3
  have hEin := hyE.inA
  have hL1 := hyL.o1
  have hL2 := hyL.o2
  have hLin := hyL.inA
  refine Meets.of_body hp0 ?_
  unfold sr2nbuMainBody sr2nbuMainSteps
  light_set ((numI * numJ : ℕ) : ℤ) using sr2nbuMArgs
  rw [show setLocal (sr2nbuMArgs numR numI numJ Q hh TT E_OFF E_I E_D L_OFF L_VAL EY H lo hi B)
      16 ((numI * numJ : ℕ) : ℤ) = sr2nbuMArgs numR numI numJ Q hh TT E_OFF E_I E_D L_OFF L_VAL EY
      H lo hi B ++ [((numI * numJ : ℕ) : ℤ)] by simp [sr2nbuMArgs, setLocal]]
  light_piece (sr2nbuTab_ends (P := P) (d := dp) (numR := numR) (Q := Q) (E_OFF := E_OFF)
    (E_I := E_I) (E_D := E_D) (L_OFF := L_OFF) (L_VAL := L_VAL) (H := H) (lo := lo) (hi := hi)
    hrd (by omega) hsw hw1) with σ rfl
  set μ1 := sr2nbuTabMem μ (hh : ℤ) B TT EY (numI * numJ) with hμ1
  have hμ1o : ∀ a < B, μ1 a = μ a := fun a ha => sr2nbuTabMem_out (Or.inl ha)
  have mE : μ1 (E_OFF + numR) = (eo numR : ℤ) := by
    rw [hμ1o _ (by omega)]; exact hyE.eoM numR le_rfl
  light_set (eo numR : ℤ) using mE, sr2nbuMArgs
  light_set ((B + numI * numJ : ℕ) : ℤ) using sr2nbuMArgs
  light_set ((B + numI * numJ + (numR + 1) : ℕ) : ℤ) using sr2nbuMArgs
  light_set ((B + numI * numJ + (numR + 1) + eo numR : ℕ) : ℤ) using sr2nbuMArgs
  light_set ((B + numI * numJ + (numR + 1) + eo numR + eo numR : ℕ) : ℤ) using sr2nbuMArgs
  light_set ((numR * numJ : ℕ) : ℤ) using sr2nbuMArgs
  light_set ((B + numI * numJ + (numR + 1) + eo numR + eo numR + (numR * numJ + 1) : ℕ) : ℤ)
    using sr2nbuMArgs
  have hyE1 := hyE.congr (μ' := μ1) hμ1o
  light_call (sr2nbuE_meets (pp := 1) (d := dp + 1) hp1 hyE1)
    using sr2nbuEArgs, sr2nbuMArgs, sr2nbuESteps with r1 μ2 ⟨hr1, hinv1⟩
  have hμ2o : ∀ a < B, μ2 a = μ a := fun a ha => by
    rw [hinv1.2.2 a (Or.inl (by omega))]; exact hμ1o a ha
  have hyL2 := hyL.congr (μ' := μ2) hμ2o
  light_call (sr2nbuL_meets (pp := 2) (d := dp + 1) hp2 hyL2)
    using sr2nbuLArgs, sr2nbuMArgs, sr2nbuESteps, sr2nbuLSteps with r2 μ3 ⟨hr2, hinv2⟩
  light_set (0 : ℤ) using sr2nbuMArgs, sr2nbuESteps, sr2nbuLSteps
  obtain ⟨e1, e2, e3⟩ := hinv1
  obtain ⟨l1, l2, l3⟩ := hinv2
  dsimp only
  refine ⟨by simp [sr2nbuMArgs, setLocal], fun c hc => ?_, fun r hr => ?_, fun q hq hkq => ?_,
    fun x hx => ?_, fun q hq hkq => ?_, fun a ha => ?_⟩
  · rw [l3 _ (Or.inl (by omega)), e3 _ (Or.inl (by omega)), hμ1]
    exact sr2nbuTabMem_in hc
  · rw [l3 _ (Or.inl (by omega))]; exact e1 r (by omega)
  · have hK := sr2nbuK_le keepE q
    obtain ⟨d1, d2⟩ := e2 q hq hkq
    refine ⟨?_, ?_⟩
    · rw [l3 _ (Or.inl (by omega))]; exact d1
    · rw [l3 _ (Or.inl (by omega))]; exact d2
  · exact l1 x (by omega)
  · rw [l2 q hq hkq, hμ2o _ (hyL.rd q hq).1]
  · have hle := hyE.inO
    rw [l3 _ (by omega), e3 _ (by omega)]
    exact sr2nbuTabMem_out (by omega)

/-! ## 3. The contract -/

lemma sr2nbu_cell_lt {numR numI Q r i d : ℕ} (hr : r < numR) (hi : i < numI) (hd : d < Q) :
    (r * numI + i) * Q + d < numR * numI * Q := by
  have h1 : r * numI + i + 1 ≤ numR * numI := by
    have : (r + 1) * numI ≤ numR * numI := Nat.mul_le_mul_right numI hr
    rw [Nat.succ_mul] at this; omega
  have h2 : (r * numI + i + 1) * Q ≤ numR * numI * Q := Nat.mul_le_mul_right Q h1
  rw [Nat.succ_mul] at h2; omega

set_option maxHeartbeats 8000000 in
/-- **S1a-B. Band CSR builder.** -/
theorem sr2nb_build_done : stub_pi% @sr2nb_build.stmt := by
  refine ⟨[sr2nbuMainBody, sr2nbuEBody, sr2nbuLBody], 0, 300, ?_⟩
  intro R lim dp numR numI numJ w inst eyMask μ csr EY_MASK H s lo hi B hs hEY hH hbelow hsp hsw
    hwq hhi hd
  unfold sr2nbSize at hsp
  have hpos2 : (1 : ℤ) ≤ ((2 ^ (w + s) : ℕ) : ℤ) := by
    have : 1 ≤ 2 ^ (w + s) := Nat.one_le_two_pow
    exact_mod_cast this
  have hw1 : (1 : ℤ) ≤ lim.word := le_trans hpos2 hwq
  have hEOFF : csr.E_OFF + numR + 1 ≤ B := by
    have := hbelow (csr.E_OFF + numR) (Or.inl (Or.inr (Or.inl ⟨by omega, by omega⟩))); omega
  have hLOFF : csr.L_OFF + numR * numJ + 1 ≤ B := by
    have := hbelow (csr.L_OFF + numR * numJ)
      (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))))); omega
  have hEIb : ∀ p < csr.eOff numR, csr.E_I + p < B ∧ csr.E_D + p < B := fun p hp =>
    ⟨hbelow _ (Or.inl (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))),
     hbelow _ (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))))⟩
  have hLVb : ∀ p < csr.lOff (numR * numJ), csr.L_VAL + p < B := fun p hp =>
    hbelow _ (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))))))
  have hTb : ∀ c < numI * numJ, csr.T_TAB + c < B := fun c hc =>
    hbelow _ (Or.inl (Or.inl ⟨by omega, by omega⟩))
  have hEYb : ∀ c < numI * numJ, EY_MASK + c < B := fun c hc =>
    hbelow _ (Or.inr (Or.inl ⟨by omega, by omega⟩))
  have hHb : ∀ a, H ≤ a → a < H + numR * numI * 2 ^ w → a < B := fun a h1 h2 =>
    hbelow _ (Or.inr (Or.inr ⟨h1, h2⟩))
  have hsc : ((2 ^ (w + s) : ℕ) : ℤ) = ((2 ^ s : ℕ) : ℤ) * ((2 ^ w : ℕ) : ℤ) := by
    push_cast; rw [pow_add, mul_comm]
  set deg := srReqDegHist inst eyMask with hdeg
  have hyE : Sr2nbuEHyp lim μ B numR numI (2 ^ w) (2 ^ s) csr.E_OFF csr.E_I csr.E_D H lo hi
      (B + numI * numJ) (B + numI * numJ + (numR + 1))
      (B + numI * numJ + (numR + 1) + csr.eOff numR) csr.eOff (fun p => (csr.eI p).val)
      (fun p => (csr.eD p).val) (sr2nbuKeepE csr deg lo hi) :=
    { sw := hsw
      Q1 := Nat.one_le_two_pow
      eo0 := csr.heOff_zero
      eoM := csr.heOff_mem
      mono := csr.heOff_mono
      inA := hEOFF
      inO := by omega
      rd := fun r hr p h1 h2 => by
        have hp : p < csr.eOff numR :=
          lt_of_lt_of_le h2 (csr.eOff_mono_le (by omega) le_rfl)
        have hcell := sr2nbu_cell_lt hr (csr.eI p).isLt (ZMod.val_lt (csr.eD p))
        have hHc := hH ⟨r, hr⟩ (csr.eI p) (csr.eD p)
        simp only at hHc ⊢
        refine ⟨(csr.he_mem p hp).1, (csr.he_mem p hp).2, (hEIb p hp).1, (hEIb p hp).2,
          hHb _ (by omega) (by omega), ?_, ?_⟩
        · have h3 : 2 ^ s * (csr.eD p).val < 2 ^ (w + s) := by
            rw [pow_add, mul_comm (2 ^ w)]
            exact Nat.mul_lt_mul_of_pos_left (ZMod.val_lt _) (by positivity)
          have : ((2 ^ s * (csr.eD p).val : ℕ) : ℤ) < ((2 ^ (w + s) : ℕ) : ℤ) := by
            exact_mod_cast h3
          omega
        · rw [sr2nbuKeepE_iff csr deg lo hi (v := ⟨r, hr⟩) h1 h2, hHc]
          simp only [Nat.cast_le]
      o1 := by omega
      o2 := le_rfl
      o3 := by omega }
  have hyL : Sr2nbuLHyp lim μ B (numR * numJ) (2 ^ w) (2 ^ s) csr.L_OFF csr.L_VAL
      (B + numI * numJ + (numR + 1) + csr.eOff numR + csr.eOff numR)
      (B + numI * numJ + (numR + 1) + csr.eOff numR + csr.eOff numR + (numR * numJ + 1))
      csr.lOff (sr2nbuKeepL csr) :=
    { sw := hsw
      hQw := by rw [← hsc]; exact hwq
      lo0 := csr.hlOff_zero
      loM := csr.hlOff_mem
      mono := csr.hlOff_mono
      inA := hLOFF
      inO := by omega
      rd := fun p hp => ⟨hLVb p hp, by simp [sr2nbuKeepL]⟩
      o1 := le_rfl
      o2 := by omega }
  have hrd : ∀ c < numI * numJ, EY_MASK + c < B ∧ csr.T_TAB + c < B ∧ 0 ≤ μ (csr.T_TAB + c) ∧
      ((2 ^ s : ℕ) : ℤ) * μ (csr.T_TAB + c) ≤ lim.word := fun c hc =>
    ⟨hEYb c hc, hTb c hc, (sr2ma_csr_T_at csr hc).1,
      sr2ma_scale_word (sr2ma_csr_T_at csr hc).1 (sr2ma_csr_T_at csr hc).2 hwq⟩
  have key := sr2nbuMain_meets (P := [sr2nbuMainBody, sr2nbuEBody, sr2nbuLBody] ++ R) (dp := dp)
    (TT := csr.T_TAB) (EY := EY_MASK) (by simp) (by simp) (by simp) hd hyE hyL hrd hw1
  have hargs : [(numR : ℤ), (numI : ℤ), (numJ : ℤ), ((2 ^ w : ℕ) : ℤ), ((2 ^ s : ℕ) : ℤ)] ++
      sr2stCsrArgs csr ++ [(EY_MASK : ℤ), (H : ℤ), (lo : ℤ), (hi : ℤ), (B : ℤ)] =
      sr2nbuMArgs numR numI numJ (2 ^ w) (2 ^ s) csr.T_TAB csr.E_OFF csr.E_I csr.E_D csr.L_OFF
        csr.L_VAL EY_MASK H lo hi B := by
    simp [sr2stCsrArgs, sr2nbuMArgs]
  rw [hargs]
  refine key.mono (by unfold sr2nbuMainSteps; omega) ?_
  rintro r μ' ⟨-, hTab, hEO, hED, hLO, hLV, hfr⟩
  obtain ⟨csr', c1, c2, c3, c4, c5, c6, c7, c8⟩ := sr2nbu_csr csr hs eyMask lo hi
    (EY := EY_MASK) (B := B) (μF := μ') hEY (fun c hc => hTab c hc) hEO hED hLO hLV
  refine ⟨csr', ?_, ?_, ?_, ?_, ?_⟩
  · rw [c1, c2, c3, c4, c5, c6]; rfl
  · rw [c7]; exact sr2nbuK_le _ _
  · rw [c8]; exact sr2nbuK_le _ _
  · intro t ht
    rw [c8] at ht
    obtain ⟨q, -, hq, hkq, rfl⟩ := sr2nbuK_surj (sr2nbuKeepL csr) (Nat.zero_le _) (by simp) ht
    rw [c6, hLV q hq hkq]
    have hk : 0 ≤ μ (csr.L_VAL + q) ∧ μ (csr.L_VAL + q) < ((2 ^ w : ℕ) : ℤ) := by
      simpa [sr2nbuKeepL] using hkq
    have hpos : (0 : ℤ) ≤ ((2 ^ s : ℕ) : ℤ) := by positivity
    have hpos' : (0 : ℤ) < ((2 ^ s : ℕ) : ℤ) := by positivity
    have e : (2 : ℤ) ^ (w + s) = ((2 ^ (w + s) : ℕ) : ℤ) := by push_cast; rfl
    rw [e, hsc]
    exact ⟨mul_nonneg hpos hk.1, mul_lt_mul_of_pos_left hk.2 hpos'⟩
  · intro a ha
    unfold sr2nbSize at ha
    exact hfr a (by omega)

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
# S1a-HB: math of the band degree table (`ModSr2StepNodeHistBandMath`)

The band degree table at order `Q' = 2^{w+s}` (`h = 2^s`, `Q = 2^w`): in row `(v, i)`, the cell
`x = d·h + r` (`d < Q`, `r < h`) holds

* `r = 0`: the masked degree `H[v, i, d]` (`x = h·d`);
* `r = 1`: the donor count `#{j : l ∈ L v j}` with `l = (Q − d) mod Q` (`x = 1 − h·l`);
* otherwise `0`.

`sr2nhb_deg_le`: this bounds the degree of the adapted instance; `sr2nhb_row_sum`: each row sums to
at most `2 capB`; `sr2nhb_row_cnt`: the donor count is the number of donor cells of row `v` with
value `l`.
-/

namespace APSPResearch.Modular.SharedRows

open scoped BigOperators

variable {numR numI numJ w : ℕ}

/-- Number of right names `j` with donor `l` in row `v`. -/
def sr2nhbCntL (inst : SrListInst numR numI numJ w) (v : Fin numR) (l : ZMod (2 ^ w)) : ℕ :=
  (Finset.univ.filter fun j : Fin numJ => l ∈ inst.L v j).card

/-- Number of cells `p ∈ [a, P)` of the array at `LV` holding the value `y`. -/
def sr2nhbCnt (μ : ℕ → ℤ) (LV a P : ℕ) (y : ℤ) : ℕ :=
  ((Finset.Ico a P).filter fun p => μ (LV + p) = y).card

lemma sr2nhbCnt_self (μ : ℕ → ℤ) (LV a : ℕ) (y : ℤ) : sr2nhbCnt μ LV a a y = 0 := by
  simp [sr2nhbCnt]

lemma sr2nhbCnt_succ (μ : ℕ → ℤ) (LV a P : ℕ) (y : ℤ) (hP : a ≤ P) :
    sr2nhbCnt μ LV a (P + 1) y = sr2nhbCnt μ LV a P y + if μ (LV + P) = y then 1 else 0 := by
  unfold sr2nhbCnt
  rw [← Finset.Ico_union_Ico_eq_Ico hP (Nat.le_succ P), Finset.filter_union,
    Finset.card_union_of_disjoint (Finset.disjoint_filter_filter (Finset.Ico_disjoint_Ico_consecutive _ _ _))]
  congr 1
  rw [Nat.Ico_succ_singleton, Finset.filter_singleton]
  split_ifs <;> simp

lemma sr2nhbCnt_split (μ : ℕ → ℤ) (LV a b c : ℕ) (y : ℤ) (hab : a ≤ b) (hbc : b ≤ c) :
    sr2nhbCnt μ LV a c y = sr2nhbCnt μ LV a b y + sr2nhbCnt μ LV b c y := by
  unfold sr2nhbCnt
  rw [← Finset.Ico_union_Ico_eq_Ico hab hbc, Finset.filter_union,
    Finset.card_union_of_disjoint (Finset.disjoint_filter_filter (Finset.Ico_disjoint_Ico_consecutive _ _ _))]

lemma sr2nhbCnt_mono (μ : ℕ → ℤ) (LV a b c : ℕ) (y : ℤ) (hab : a ≤ b) (hbc : b ≤ c) :
    sr2nhbCnt μ LV a b y ≤ sr2nhbCnt μ LV a c y := by
  rw [sr2nhbCnt_split μ LV a b c y hab hbc]; omega

section csr
variable {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ}

/-- One slot holds a donor value at most once, exactly when it is a donor. -/
lemma sr2nhb_seg_cnt (csr : SrListCsr inst μ) (v : Fin numR) (j : Fin numJ) (l : ZMod (2 ^ w)) :
    sr2nhbCnt μ csr.L_VAL (csr.lOff (v.val * numJ + j.val)) (csr.lOff (v.val * numJ + j.val + 1))
      (l.val : ℤ) = if l ∈ inst.L v j then 1 else 0 := by
  unfold sr2nhbCnt
  split_ifs with hl
  · obtain ⟨p, h1, h2, hp⟩ := (csr.hl_mem_iff v j l).mp hl
    refine le_antisymm (Finset.card_le_one.mpr fun a ha b hb => ?_)
      (Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨h1, h2⟩, hp⟩⟩)
    obtain ⟨ha1, ha2⟩ := Finset.mem_filter.mp ha
    obtain ⟨hb1, hb2⟩ := Finset.mem_filter.mp hb
    rw [Finset.mem_Ico] at ha1 hb1
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · have := csr.hl_sorted v j a b ha1.1 h hb1.2; omega
    · have := csr.hl_sorted v j b a hb1.1 h ha1.2; omega
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro p hp hpv
    rw [Finset.mem_Ico] at hp
    exact hl ((csr.hl_mem_iff v j l).mpr ⟨p, hp.1, hp.2, hpv⟩)

/-- **Row count**: the donor cells of row `v` holding `l` are as many as the slots with donor `l`. -/
theorem sr2nhb_row_cnt (csr : SrListCsr inst μ) (v : Fin numR) (l : ZMod (2 ^ w)) :
    sr2nhbCnt μ csr.L_VAL (csr.lOff (v.val * numJ)) (csr.lOff (v.val * numJ + numJ)) (l.val : ℤ) =
      sr2nhbCntL inst v l := by
  let f : ℕ → ℕ := fun j => if hj : j < numJ then (if l ∈ inst.L v ⟨j, hj⟩ then 1 else 0) else 0
  have hslot : ∀ j < numJ, v.val * numJ + j + 1 ≤ numR * numJ := by
    intro j hj
    have : (v.val + 1) * numJ ≤ numR * numJ := Nat.mul_le_mul_right numJ v.isLt
    rw [Nat.succ_mul] at this; omega
  have key : ∀ k ≤ numJ, sr2nhbCnt μ csr.L_VAL (csr.lOff (v.val * numJ))
      (csr.lOff (v.val * numJ + k)) (l.val : ℤ) = ∑ j ∈ Finset.range k, f j := by
    intro k hk
    induction k with
    | zero => simp [sr2nhbCnt_self]
    | succ k ih =>
      have hm1 := csr.lOff_mono_le (show v.val * numJ ≤ v.val * numJ + k by omega)
        (by have := hslot k (by omega); omega)
      have hm2 := csr.hlOff_mono (v.val * numJ + k) (by have := hslot k (by omega); omega)
      rw [Finset.sum_range_succ, ← ih (by omega), show v.val * numJ + (k + 1) =
        v.val * numJ + k + 1 by omega, sr2nhbCnt_split _ _ _ _ _ _ hm1 hm2]
      congr 1
      have := sr2nhb_seg_cnt csr v ⟨k, by omega⟩ l
      simp only at this
      rw [this]
      simp only [f, dif_pos (show k < numJ by omega)]
  rw [key numJ le_rfl, ← Fin.sum_univ_eq_sum_range, sr2nhbCntL, Finset.card_filter]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [f, dif_pos j.isLt]


end csr

/-! ## Scaled residues -/

lemma sr2nhb_up_add (s : ℕ) (a b : ZMod (2 ^ w)) :
    sr2maUp s (a + b) = sr2maUp s a + sr2maUp s b := by
  apply ZMod.val_injective
  rw [ZMod.val_add, sr2maUp_val, sr2maUp_val, sr2maUp_val, ZMod.val_add, pow_add,
    mul_comm (2 ^ w) (2 ^ s), ← Nat.mul_add, Nat.mul_mod_mul_left]

lemma sr2nhb_up_sub (s : ℕ) (a b : ZMod (2 ^ w)) :
    sr2maUp s (a - b) = sr2maUp s a - sr2maUp s b := by
  rw [eq_sub_iff_add_eq, ← sr2nhb_up_add, sub_add_cancel]

/-- `(1 − h·l).val = d·h + 1` where `l = (Q − d) mod Q`. -/
lemma sr2nhb_one_sub_val {s : ℕ} (hs : 1 ≤ s) {d : ℕ} (hd : d < 2 ^ w) :
    (1 - sr2maUp s (((2 ^ w - d) % 2 ^ w : ℕ) : ZMod (2 ^ w))).val = d * 2 ^ s + 1 := by
  have hQ : 0 < 2 ^ w := by positivity
  have hh : 2 ≤ 2 ^ s := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ s := Nat.pow_le_pow_right (by norm_num) hs
  have hQ' : 2 ^ (w + s) = 2 ^ w * 2 ^ s := pow_add _ _ _
  have hlt : (2 ^ w - d) % 2 ^ w < 2 ^ w := Nat.mod_lt _ hQ
  have hval : (sr2maUp s (((2 ^ w - d) % 2 ^ w : ℕ) : ZMod (2 ^ w))).val =
      2 ^ s * ((2 ^ w - d) % 2 ^ w) := by
    rw [sr2maUp_val, ZMod.val_cast_of_lt hlt]
  have hdh : d * 2 ^ s + 1 < 2 ^ (w + s) := by
    rw [hQ']
    have : (d + 1) * 2 ^ s ≤ 2 ^ w * 2 ^ s := Nat.mul_le_mul_right _ hd
    rw [Nat.succ_mul] at this; omega
  rcases Nat.eq_zero_or_pos d with rfl | hdpos
  · rw [Nat.sub_zero, Nat.mod_self, Nat.cast_zero]
    have : sr2maUp s (0 : ZMod (2 ^ w)) = 0 := by
      apply ZMod.val_injective; rw [sr2maUp_val, ZMod.val_zero, ZMod.val_zero, Nat.mul_zero]
    rw [this, sub_zero, Nat.zero_mul, Nat.zero_add, ZMod.val_one_eq_one_mod,
      Nat.mod_eq_of_lt (by omega)]
  · have hm : (2 ^ w - d) % 2 ^ w = 2 ^ w - d := Nat.mod_eq_of_lt (by omega)
    rw [hm] at hval ⊢
    have e : (1 : ZMod (2 ^ (w + s))) - sr2maUp s (((2 ^ w - d : ℕ)) : ZMod (2 ^ w)) =
        ((d * 2 ^ s + 1 : ℕ) : ZMod (2 ^ (w + s))) := by
      rw [sub_eq_iff_eq_add, ← ZMod.natCast_zmod_val (sr2maUp s _), hval, ← Nat.cast_add]
      have : d * 2 ^ s + 1 + 2 ^ s * (2 ^ w - d) = 2 ^ (w + s) + 1 := by
        rw [hQ', Nat.mul_sub, mul_comm (2 ^ s) (2 ^ w), mul_comm (2 ^ s) d]
        have : d * 2 ^ s ≤ 2 ^ w * 2 ^ s := Nat.mul_le_mul_right _ hd.le
        omega
      rw [this, Nat.cast_add, ZMod.natCast_self, zero_add, Nat.cast_one]
    rw [e, ZMod.val_cast_of_lt hdh]

/-- Classification of a counted right name: `x = h·(T − l)` (enabled) or `x = 1 − h·l`. -/
lemma sr2nhb_deg_cases {s : ℕ} (inst : SrListInst numR numI numJ w)
    (mask : Fin numI → Fin numJ → Bool) (v : Fin numR) (i : Fin numI) (j : Fin numJ)
    (x : ZMod (2 ^ (w + s)))
    (hj : (sr2maInst inst mask s).T i j - x ∈ (sr2maInst inst mask s).L v j) :
    (mask i j = true ∧ ∃ d : ZMod (2 ^ w), x = sr2maUp s d) ∨
      (mask i j = false ∧ ∃ l ∈ inst.L v j, x = 1 - sr2maUp s l) := by
  obtain ⟨l, hl, hle⟩ := (sr2ma_mem_L inst mask s v j _).mp hj
  have hT : (sr2maInst inst mask s).T i j =
      if mask i j then sr2maUp s (inst.T i j) else 1 := rfl
  by_cases hm : mask i j = true
  · refine Or.inl ⟨hm, inst.T i j - l, ?_⟩
    rw [hT, if_pos hm] at hle
    rw [sr2nhb_up_sub, hle]; abel
  · refine Or.inr ⟨by simpa using hm, l, hl, ?_⟩
    rw [hT, if_neg hm] at hle
    rw [hle]; abel

lemma sr2nhb_up_mod {s : ℕ} (d : ZMod (2 ^ w)) : (sr2maUp s d).val % 2 ^ s = 0 := by
  rw [sr2maUp_val]; exact Nat.mul_mod_right _ _

lemma sr2nhb_one_sub_mod {s : ℕ} (hs : 1 ≤ s) (l : ZMod (2 ^ w)) :
    (1 - sr2maUp s l).val % 2 ^ s = 1 := by
  have hQ : 0 < 2 ^ w := by positivity
  have hh : 2 ≤ 2 ^ s := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ s := Nat.pow_le_pow_right (by norm_num) hs
  set d := (2 ^ w - l.val) % 2 ^ w with hd
  have hdl : d < 2 ^ w := Nat.mod_lt _ hQ
  have hl : l = (((2 ^ w - d) % 2 ^ w : ℕ) : ZMod (2 ^ w)) := by
    apply ZMod.val_injective
    have hlv := ZMod.val_lt l
    rw [ZMod.val_cast_of_lt (Nat.mod_lt _ hQ)]
    rcases Nat.eq_zero_or_pos l.val with h0 | hpos
    · rw [hd, h0]; simp
    · rw [hd, Nat.mod_eq_of_lt (show 2 ^ w - l.val < 2 ^ w by omega),
        Nat.mod_eq_of_lt (show 2 ^ w - (2 ^ w - l.val) < 2 ^ w by omega)]
      omega
  rw [hl, sr2nhb_one_sub_val hs hdl, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]

/-! ## The degree bound -/

/-- **Degree bound** of a band-table cell. -/
theorem sr2nhb_deg_le {s : ℕ} (hs : 1 ≤ s) (inst : SrListInst numR numI numJ w)
    (mask : Fin numI → Fin numJ → Bool) (v : Fin numR) (i : Fin numI) (x : ZMod (2 ^ (w + s)))
    (val : ℤ)
    (h0 : x.val % 2 ^ s = 0 →
      val = (srReqDegHist inst mask v i (((x.val / 2 ^ s : ℕ)) : ZMod (2 ^ w)) : ℤ))
    (h1 : x.val % 2 ^ s = 1 →
      val = (sr2nhbCntL inst v (((2 ^ w - x.val / 2 ^ s) % 2 ^ w : ℕ) : ZMod (2 ^ w)) : ℤ))
    (h2 : x.val % 2 ^ s ≠ 0 → x.val % 2 ^ s ≠ 1 → val = 0) :
    (sr2stDeg (sr2maInst inst mask s) v i x : ℤ) ≤ val := by
  have hQ : 0 < 2 ^ w := by positivity
  have hhp : 0 < 2 ^ s := by positivity
  have hxQ : x.val < 2 ^ (w + s) := ZMod.val_lt x
  have hdQ : x.val / 2 ^ s < 2 ^ w := by
    rw [Nat.div_lt_iff_lt_mul hhp, ← pow_add]; exact hxQ
  by_cases hr0 : x.val % 2 ^ s = 0
  · rw [h0 hr0]
    have hx : x = sr2maUp s (((x.val / 2 ^ s : ℕ)) : ZMod (2 ^ w)) := by
      apply ZMod.val_injective
      rw [sr2maUp_val, ZMod.val_cast_of_lt hdQ]
      have := Nat.div_add_mod x.val (2 ^ s); omega
    have := sr2nb_adapt_deg_le hs inst mask v i (((x.val / 2 ^ s : ℕ)) : ZMod (2 ^ w))
    rw [← hx] at this
    exact_mod_cast this
  by_cases hr1 : x.val % 2 ^ s = 1
  · rw [h1 hr1]
    set l : ZMod (2 ^ w) := (((2 ^ w - x.val / 2 ^ s) % 2 ^ w : ℕ) : ZMod (2 ^ w)) with hl
    have hx : x = 1 - sr2maUp s l := by
      apply ZMod.val_injective
      rw [hl, sr2nhb_one_sub_val hs hdQ]
      have := Nat.div_add_mod x.val (2 ^ s); rw [hr1] at this; rw [Nat.mul_comm]; omega
    unfold sr2stDeg sr2nhbCntL
    have : (Finset.univ.filter fun j : Fin numJ =>
        (sr2maInst inst mask s).T i j - x ∈ (sr2maInst inst mask s).L v j) ⊆
        Finset.univ.filter fun j : Fin numJ => l ∈ inst.L v j := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      rcases sr2nhb_deg_cases inst mask v i j x hj with ⟨-, d, hd⟩ | ⟨-, l0, hl0, hx0⟩
      · have := sr2nhb_up_mod (s := s) d; rw [← hd] at this; omega
      · rw [hx] at hx0
        have : sr2maUp s l0 = sr2maUp s l := by
          have := congrArg (fun z => 1 - z) hx0; simpa using this.symm
        rw [← sr2maUp_injective s this]; exact hl0
    exact_mod_cast Finset.card_le_card this
  · rw [h2 hr0 hr1]
    have : sr2stDeg (sr2maInst inst mask s) v i x = 0 := by
      unfold sr2stDeg
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro j _ hj
      rcases sr2nhb_deg_cases inst mask v i j x hj with ⟨-, d, hd⟩ | ⟨-, l0, -, hx0⟩
      · have := sr2nhb_up_mod (s := s) d; rw [← hd] at this; exact hr0 this
      · have := sr2nhb_one_sub_mod hs l0; rw [← hx0] at this; exact hr1 this
    rw [this]; simp

/-! ## Row sums -/

/-- Sum of a function of `ZMod (2^m)` as a sum over `range (2^m)`. -/
lemma sr2nhb_sum_zmod {m : ℕ} (f : ℕ → ℤ) :
    ∑ x : ZMod (2 ^ m), f x.val = ∑ t ∈ Finset.range (2 ^ m), f t := by
  refine Finset.sum_nbij' (fun x => x.val) (fun t => (t : ZMod (2 ^ m))) ?_ ?_ ?_ ?_ ?_
  · intro x _; exact Finset.mem_range.mpr (ZMod.val_lt x)
  · intro t _; exact Finset.mem_univ _
  · intro x _; exact ZMod.natCast_zmod_val x
  · intro t ht; exact ZMod.val_cast_of_lt (Finset.mem_range.mp ht)
  · intro x _; rfl

/-- Sum of masked degrees over a row: at most `capB`. -/
lemma sr2nhb_hist_sum (inst : SrListInst numR numI numJ w) (mask : Fin numI → Fin numJ → Bool)
    (v : Fin numR) (i : Fin numI) :
    ∑ d : ZMod (2 ^ w), srReqDegHist inst mask v i d ≤ inst.capB := by
  have h1 : ∀ d : ZMod (2 ^ w), srReqDegHist inst mask v i d ≤
      ∑ j : Fin numJ, if inst.T i j - d ∈ inst.L v j then 1 else 0 := by
    intro d
    unfold srReqDegHist
    rw [Finset.card_filter]
    exact Finset.sum_le_sum fun j _ => by split_ifs <;> simp_all
  refine le_trans (Finset.sum_le_sum fun d _ => h1 d) ?_
  rw [Finset.sum_comm]
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_)) (inst.hcapB v)
  rw [← Finset.card_filter]
  refine Finset.card_bij (fun d _ => inst.T i j - d) ?_ ?_ ?_
  · intro d hd; simpa using hd
  · intro a _ b _ h; simpa using h
  · intro l hl; exact ⟨inst.T i j - l, by simpa using hl, by abel⟩

/-- Sum of donor counts of a row: at most `capB`. -/
lemma sr2nhb_cntL_sum (inst : SrListInst numR numI numJ w) (v : Fin numR) :
    ∑ l : ZMod (2 ^ w), sr2nhbCntL inst v l ≤ inst.capB := by
  unfold sr2nhbCntL
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_)) (inst.hcapB v)
  rw [← Finset.card_filter]; simp

/-- **Row sum** of a band-table row given as `g (d·h + r)`. -/
theorem sr2nhb_row_sum {s : ℕ} (hs : 1 ≤ s) (inst : SrListInst numR numI numJ w)
    (mask : Fin numI → Fin numJ → Bool) (v : Fin numR) (i : Fin numI) (g : ℕ → ℤ)
    (h0 : ∀ d < 2 ^ w, g (d * 2 ^ s) = (srReqDegHist inst mask v i (d : ZMod (2 ^ w)) : ℤ))
    (h1 : ∀ d < 2 ^ w, g (d * 2 ^ s + 1) =
      (sr2nhbCntL inst v (((2 ^ w - d) % 2 ^ w : ℕ) : ZMod (2 ^ w)) : ℤ))
    (h2 : ∀ d < 2 ^ w, ∀ r, 2 ≤ r → r < 2 ^ s → g (d * 2 ^ s + r) = 0) :
    ∑ x : ZMod (2 ^ (w + s)), g x.val ≤ 2 * (inst.capB : ℤ) := by
  have hQ : 0 < 2 ^ w := by positivity
  have hh : 2 ≤ 2 ^ s := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ s := Nat.pow_le_pow_right (by norm_num) hs
  rw [sr2nhb_sum_zmod g]
  have hblock : ∀ n ≤ 2 ^ w, ∑ t ∈ Finset.range (n * 2 ^ s), g t =
      ∑ d ∈ Finset.range n, (g (d * 2 ^ s) + g (d * 2 ^ s + 1)) := by
    intro n hn
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.succ_mul, Finset.sum_range_add, ih (by omega), Finset.sum_range_succ]
      congr 1
      obtain ⟨k, hk⟩ : ∃ k, 2 ^ s = k + 2 := ⟨2 ^ s - 2, by omega⟩
      rw [hk, Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_eq_zero]
      · simp only [zero_add, Nat.add_zero]; ring_nf
      · intro r hr
        rw [Finset.mem_range] at hr
        have := h2 n (by omega) (r + 2) (by omega) (by omega)
        rw [show n * (k + 2) + (r + 1 + 1) = n * 2 ^ s + (r + 2) by rw [hk]]
        exact this
  rw [show 2 ^ (w + s) = 2 ^ w * 2 ^ s from pow_add _ _ _, hblock _ le_rfl,
    Finset.sum_add_distrib]
  have e0 : ∑ d ∈ Finset.range (2 ^ w), g (d * 2 ^ s) =
      ∑ d : ZMod (2 ^ w), (srReqDegHist inst mask v i d : ℤ) := by
    rw [Finset.sum_congr rfl (fun d hd => h0 d (Finset.mem_range.mp hd)),
      ← sr2nhb_sum_zmod (fun t => (srReqDegHist inst mask v i (t : ZMod (2 ^ w)) : ℤ))]
    simp only [ZMod.natCast_zmod_val]
  have e1 : ∑ d ∈ Finset.range (2 ^ w), g (d * 2 ^ s + 1) =
      ∑ l : ZMod (2 ^ w), (sr2nhbCntL inst v l : ℤ) := by
    rw [show (∑ l : ZMod (2 ^ w), (sr2nhbCntL inst v l : ℤ)) =
        ∑ l : ZMod (2 ^ w), (sr2nhbCntL inst v (l.val : ZMod (2 ^ w)) : ℤ) by
      simp only [ZMod.natCast_zmod_val],
      sr2nhb_sum_zmod (fun t => (sr2nhbCntL inst v (t : ZMod (2 ^ w)) : ℤ))]
    refine Finset.sum_nbij' (fun d => (2 ^ w - d) % 2 ^ w) (fun d => (2 ^ w - d) % 2 ^ w)
      ?_ ?_ ?_ ?_ ?_
    · intro d _; exact Finset.mem_range.mpr (Nat.mod_lt _ hQ)
    · intro d _; exact Finset.mem_range.mpr (Nat.mod_lt _ hQ)
    · intro d hd
      have hd' := Finset.mem_range.mp hd
      rcases Nat.eq_zero_or_pos d with rfl | hpos
      · simp
      · rw [Nat.mod_eq_of_lt (show 2 ^ w - d < 2 ^ w by omega),
          Nat.mod_eq_of_lt (show 2 ^ w - (2 ^ w - d) < 2 ^ w by omega)]; omega
    · intro d hd
      have hd' := Finset.mem_range.mp hd
      rcases Nat.eq_zero_or_pos d with rfl | hpos
      · simp
      · rw [Nat.mod_eq_of_lt (show 2 ^ w - d < 2 ^ w by omega),
          Nat.mod_eq_of_lt (show 2 ^ w - (2 ^ w - d) < 2 ^ w by omega)]; omega
    · intro d hd; exact h1 d (Finset.mem_range.mp hd)
  rw [e0, e1]
  have a0 := sr2nhb_hist_sum inst mask v i
  have a1 := sr2nhb_cntL_sum inst v
  have b0 : ∑ d : ZMod (2 ^ w), (srReqDegHist inst mask v i d : ℤ) ≤ (inst.capB : ℤ) := by
    exact_mod_cast a0
  have b1 : ∑ l : ZMod (2 ^ w), (sr2nhbCntL inst v l : ℤ) ≤ (inst.capB : ℤ) := by
    exact_mod_cast a1
  linarith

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
# S1a-HB: donor counts per row (`ModSr2StepNodeHistBandCnt`)

`sr2nhbCntBody` counts, for every row `v < numR` and value `y < Q`, the donor cells of row `v`
(positions `[lo (v·numJ), lo (v·numJ + numJ))`) holding `y`, into `G[v·Q + y]` (which must hold `0`
before). Cells with values outside `[0, Q)` are skipped.

Args `[numR, numJ, Q, L_OFF, L_VAL, G]`; locals `6: v`, `7: p`, `8: end`, `9: y`. Returns `0`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- Inner scan of one row. -/
def sr2nhbCntInner : Stmt :=
  .while (v 7 <' v 8)
   (.set 9 (M (v 4 +' v 7)) ;;
    .ite (v 9 <' k 0) .skip
      (.ite (v 9 <' v 2)
        (.store (v 5 +' v 6 *' v 2 +' v 9) (M (v 5 +' v 6 *' v 2 +' v 9) +' k 1))
        .skip) ;;
    .set 7 (v 7 +' k 1))

/-- The donor count procedure. -/
def sr2nhbCntBody : Stmt :=
  .set 6 (k 0) ;;
  .while (v 6 <' v 0)
    (.set 7 (M (v 3 +' v 6 *' v 1)) ;;
     .set 8 (M (v 3 +' v 6 *' v 1 +' v 1)) ;;
     sr2nhbCntInner ;;
     .set 6 (v 6 +' k 1)) ;;
  .set 0 (k 0)

/-- Steps of the count procedure. -/
def sr2nhbCntSteps (numR tot : ℕ) : ℕ := 60 * numR + 50 * tot + 20

/-- The argument list. -/
def sr2nhbCntArgs (numR numJ Q L_OFF L_VAL G : ℕ) : List ℤ :=
  [(numR : ℤ), (numJ : ℤ), (Q : ℤ), (L_OFF : ℤ), (L_VAL : ℤ), (G : ℤ)]

/-- Full count of row `v`. -/
def sr2nhbFull (μ : ℕ → ℤ) (L_VAL numJ : ℕ) (lo : ℕ → ℕ) (v y : ℕ) : ℕ :=
  sr2nhbCnt μ L_VAL (lo (v * numJ)) (lo (v * numJ + numJ)) (y : ℤ)

/-- Hypotheses of the count procedure. -/
structure Sr2nhbCHyp (lim : Limits) (μ : ℕ → ℤ) (numR numJ Q L_OFF L_VAL G : ℕ) (lo : ℕ → ℕ) :
    Prop where
  sw : (lim.space : ℤ) ≤ lim.word
  Q1 : 1 ≤ Q
  lo0 : lo 0 = 0
  loM : ∀ x ≤ numR * numJ, μ (L_OFF + x) = (lo x : ℤ)
  mono : ∀ a b, a ≤ b → b ≤ numR * numJ → lo a ≤ lo b
  inA : L_OFF + numR * numJ + 1 ≤ G
  lvA : ∀ p < lo (numR * numJ), L_VAL + p < G
  gsp : G + numR * Q ≤ lim.space
  zero : ∀ t < numR * Q, μ (G + t) = 0
  bnd : ∀ v < numR, ∀ y < Q, (sr2nhbFull μ L_VAL numJ lo v y : ℤ) ≤ lim.word

/-- Memory invariant at row `v`, position `P`. -/
def Sr2nhbCInv (μ μ' : ℕ → ℤ) (numR L_VAL G Q numJ : ℕ) (lo : ℕ → ℕ) (v P : ℕ) : Prop :=
  (∀ v' < v, ∀ y < Q, μ' (G + v' * Q + y) = (sr2nhbFull μ L_VAL numJ lo v' y : ℤ)) ∧
  (v < numR → ∀ y < Q, μ' (G + v * Q + y) = (sr2nhbCnt μ L_VAL (lo (v * numJ)) P (y : ℤ) : ℤ)) ∧
  (∀ a, (a < G ∨ G + min ((v + 1) * Q) (numR * Q) ≤ a) → μ' a = μ a)

lemma sr2nhb_row_lt {numR Q v y : ℕ} (hv : v < numR) (hy : y < Q) : v * Q + y < numR * Q := by
  have : (v + 1) * Q ≤ numR * Q := Nat.mul_le_mul_right Q hv
  rw [Nat.succ_mul] at this; omega

lemma sr2nhbCInv_skip {μ μ' : ℕ → ℤ} {numR L_VAL G Q numJ : ℕ} {lo : ℕ → ℕ} {v P : ℕ}
    (hinv : Sr2nhbCInv μ μ' numR L_VAL G Q numJ lo v P) (hP : lo (v * numJ) ≤ P)
    (hy : ¬ (0 ≤ μ (L_VAL + P) ∧ μ (L_VAL + P) < (Q : ℤ))) :
    Sr2nhbCInv μ μ' numR L_VAL G Q numJ lo v (P + 1) := by
  obtain ⟨h1, h2, h3⟩ := hinv
  refine ⟨h1, fun hv y hyQ => ?_, h3⟩
  rw [h2 hv y hyQ, sr2nhbCnt_succ _ _ _ _ _ hP, if_neg (by omega)]; simp

lemma sr2nhbCInv_inc {μ μ' : ℕ → ℤ} {numR L_VAL G Q numJ : ℕ} {lo : ℕ → ℕ} {v P : ℕ}
    (hinv : Sr2nhbCInv μ μ' numR L_VAL G Q numJ lo v P) (hP : lo (v * numJ) ≤ P)
    (hv : v < numR) {y : ℕ} (hyv : μ (L_VAL + P) = (y : ℤ)) (hyQ : y < Q) :
    Sr2nhbCInv μ (Function.update μ' (G + v * Q + y)
      ((sr2nhbCnt μ L_VAL (lo (v * numJ)) P (y : ℤ) : ℤ) + 1)) numR L_VAL G Q numJ lo v
      (P + 1) := by
  obtain ⟨h1, h2, h3⟩ := hinv
  refine ⟨fun v' hv' y' hy' => ?_, fun _ y' hy' => ?_, fun a ha => ?_⟩
  · have : v' * Q + y' < v * Q := by
      have : (v' + 1) * Q ≤ v * Q := Nat.mul_le_mul_right Q hv'
      rw [Nat.succ_mul] at this; omega
    rw [Function.update_of_ne (by omega)]; exact h1 v' hv' y' hy'
  · rw [sr2nhbCnt_succ _ _ _ _ _ hP]
    by_cases hyy : y' = y
    · subst hyy
      rw [Function.update_self, if_pos hyv]; push_cast; ring
    · rw [Function.update_of_ne (by omega), h2 hv y' hy', if_neg (by rw [hyv]; omega)]; simp
  · have := sr2nhb_row_lt hv hyQ
    have : v * Q + y < (v + 1) * Q := by rw [Nat.succ_mul]; omega
    rw [Function.update_of_ne (by omega)]; exact h3 a ha

set_option maxHeartbeats 4000000 in
theorem sr2nhbCntInner_ends {lim : Limits} {P : Program} {d : ℕ} {μ : ℕ → ℤ}
    {numR numJ Q L_OFF L_VAL G : ℕ} {lo : ℕ → ℕ}
    (hy : Sr2nhbCHyp lim μ numR numJ Q L_OFF L_VAL G lo) {v : ℕ} (hv : v < numR)
    {μ1 : ℕ → ℤ} (hinv : Sr2nhbCInv μ μ1 numR L_VAL G Q numJ lo v (lo (v * numJ))) (y0 : ℤ) :
    Ends lim P d sr2nhbCntInner
      ⟨frame (sr2nhbCntArgs numR numJ Q L_OFF L_VAL G ++
        [(v : ℤ), (lo (v * numJ) : ℤ), (lo (v * numJ + numJ) : ℤ), y0]), μ1⟩
      (44 * (lo (v * numJ + numJ) - lo (v * numJ)) + 10)
      (fun σ => ∃ (y : ℤ) (μ2 : ℕ → ℤ),
        σ = ⟨frame (sr2nhbCntArgs numR numJ Q L_OFF L_VAL G ++
          [(v : ℤ), (lo (v * numJ + numJ) : ℤ), (lo (v * numJ + numJ) : ℤ), y]), μ2⟩ ∧
        Sr2nhbCInv μ μ2 numR L_VAL G Q numJ lo v (lo (v * numJ + numJ))) := by
  have hsw := hy.sw
  have hgsp := hy.gsp
  have hinA := hy.inA
  have hQ1 := hy.Q1
  have hvJ : v * numJ + numJ ≤ numR * numJ := by
    have : (v + 1) * numJ ≤ numR * numJ := Nat.mul_le_mul_right numJ hv
    rw [Nat.succ_mul] at this; omega
  have hm1 := hy.mono (v * numJ) (v * numJ + numJ) (by omega) hvJ
  have hm2 := hy.mono (v * numJ + numJ) (numR * numJ) hvJ le_rfl
  have hvQ : v * Q + Q ≤ numR * Q := by
    have : (v + 1) * Q ≤ numR * Q := Nat.mul_le_mul_right Q hv
    rw [Nat.succ_mul] at this; omega
  unfold sr2nhbCntInner
  let I (j : ℕ) (σ : State) : Prop := ∃ (p : ℕ) (y : ℤ) (μ2 : ℕ → ℤ), p = lo (v * numJ) + j ∧
    σ = ⟨frame (sr2nhbCntArgs numR numJ Q L_OFF L_VAL G ++
      [(v : ℤ), (p : ℤ), (lo (v * numJ + numJ) : ℤ), y]), μ2⟩ ∧
    Sr2nhbCInv μ μ2 numR L_VAL G Q numJ lo v p
  refine Ends.whileConst I (lo (v * numJ + numJ) - lo (v * numJ)) 40
    ⟨lo (v * numJ), y0, μ1, by omega, rfl, hinv⟩ ?_ ?_ (by simp only [Cond.cost, Expr.cost]; omega)
  · intro j σ hj hI
    obtain ⟨p, y, μ2, hpj, rfl, hi1, hi2, hi3⟩ := hI
    have hp1 : lo (v * numJ) ≤ p := by omega
    have hp2 : p < lo (v * numJ + numJ) := by omega
    have hLV := hy.lvA p (by omega)
    set yv := μ (L_VAL + p) with hyv
    have m1 : μ2 ((L_VAL : ℤ) + (p : ℤ)).toNat = yv := by
      rw [show ((L_VAL : ℤ) + (p : ℤ)).toNat = L_VAL + p by omega, hi3 _ (Or.inl hLV)]
    have m1' : μ2 (L_VAL + p) = yv := hi3 _ (Or.inl hLV)
    have n1 : (0 : ℤ) ≤ (v : ℤ) * (Q : ℤ) := by positivity
    have n2 : ((v * Q + Q : ℕ) : ℤ) ≤ ((numR * Q : ℕ) : ℤ) := by exact_mod_cast hvQ
    refine ⟨by simp [Cond.Safe], by simp [Cond.Holds, sr2nhbCntArgs]; omega, ?_⟩
    light_set yv using m1, m1', sr2nhbCntArgs
    light_if c1 nc1 : (yv < 0) using sr2nhbCntArgs
    on_goal 2 => light_if c2 nc2 : (yv < (Q : ℤ)) using sr2nhbCntArgs
    on_goal 2 =>
      obtain ⟨yn, hyn⟩ : ∃ yn : ℕ, yv = (yn : ℤ) := ⟨yv.toNat, by omega⟩
      have hynQ : yn < Q := by omega
      have hcell := hi2 hv yn hynQ
      have hcnt := sr2nhbCnt_succ μ L_VAL (lo (v * numJ)) p (yn : ℤ) hp1
      rw [if_pos (by rw [← hyn])] at hcnt
      have hfull := hy.bnd v hv yn hynQ
      have hmono := sr2nhbCnt_mono μ L_VAL (lo (v * numJ)) (p + 1) (lo (v * numJ + numJ))
        (yn : ℤ) (by omega) (by omega)
      have hw : ((sr2nhbCnt μ L_VAL (lo (v * numJ)) p (yn : ℤ) : ℕ) : ℤ) + 1 ≤ lim.word := by
        unfold sr2nhbFull at hfull
        have : ((sr2nhbCnt μ L_VAL (lo (v * numJ)) (p + 1) (yn : ℤ) : ℕ) : ℤ) ≤
            ((sr2nhbCnt μ L_VAL (lo (v * numJ)) (lo (v * numJ + numJ)) (yn : ℤ) : ℕ) : ℤ) := by
          exact_mod_cast hmono
        rw [hcnt] at this; push_cast at this; omega
      have hcellI : μ2 (G + v * Q + yn) = (sr2nhbCnt μ L_VAL (lo (v * numJ)) p (yn : ℤ) : ℤ) :=
        hcell
      have hcellT : μ2 ((G : ℤ) + (v : ℤ) * (Q : ℤ) + (yn : ℤ)).toNat =
          (sr2nhbCnt μ L_VAL (lo (v * numJ)) p (yn : ℤ) : ℤ) := by
        rw [show ((G : ℤ) + (v : ℤ) * (Q : ℤ) + (yn : ℤ)).toNat = G + v * Q + yn by
          push_cast; omega]
        exact hcell
      light_store (G + v * Q + yn) ((sr2nhbCnt μ L_VAL (lo (v * numJ)) p (yn : ℤ) : ℤ) + 1)
        using hcellT, hyn, sr2nhbCntArgs
      light_set ((p + 1 : ℕ) : ℤ) using sr2nhbCntArgs
      refine ⟨p + 1, yv, _, by omega, by simp [sr2nhbCntArgs, setLocal],
        sr2nhbCInv_inc ⟨hi1, hi2, hi3⟩ hp1 hv (by rw [← hyv, hyn]) hynQ⟩
    all_goals
      light_set ((p + 1 : ℕ) : ℤ) using sr2nhbCntArgs
      refine ⟨p + 1, yv, μ2, by omega, by simp [sr2nhbCntArgs, setLocal],
        sr2nhbCInv_skip ⟨hi1, hi2, hi3⟩ hp1 (by rw [← hyv]; omega)⟩
  · intro σ hI
    obtain ⟨p, y, μ2, hpj, rfl, hinv'⟩ := hI
    refine ⟨by simp [Cond.Safe], by simp [Cond.Holds, sr2nhbCntArgs]; omega, ?_⟩
    have : p = lo (v * numJ + numJ) := by omega
    subst this
    exact ⟨y, μ2, rfl, hinv'⟩

lemma sr2nhbCInv_next {μ μ' : ℕ → ℤ} {numR L_VAL G Q numJ : ℕ} {lo : ℕ → ℕ} {v : ℕ}
    (hinv : Sr2nhbCInv μ μ' numR L_VAL G Q numJ lo v (lo (v * numJ + numJ))) (hv : v < numR)
    (hzero : ∀ t < numR * Q, μ (G + t) = 0) :
    Sr2nhbCInv μ μ' numR L_VAL G Q numJ lo (v + 1) (lo ((v + 1) * numJ)) := by
  obtain ⟨h1, h2, h3⟩ := hinv
  have hm : (v + 1) * Q ≤ (v + 1 + 1) * Q := Nat.mul_le_mul_right Q (by omega)
  refine ⟨fun v' hv' y hy => ?_, fun hv1 y hy => ?_, fun a ha => h3 a ?_⟩
  · rcases Nat.lt_succ_iff_lt_or_eq.mp hv' with hv' | rfl
    · exact h1 v' hv' y hy
    · exact h2 hv y hy
  · have hlt := sr2nhb_row_lt hv1 hy
    have hmin : min ((v + 1) * Q) (numR * Q) = (v + 1) * Q := by
      have : (v + 1 + 1) * Q ≤ numR * Q := Nat.mul_le_mul_right Q hv1
      omega
    rw [h3 _ (Or.inr (by rw [hmin]; omega)), Nat.add_assoc, hzero _ hlt, sr2nhbCnt_self]
    simp
  · rcases ha with ha | ha
    · exact Or.inl ha
    · right; omega

set_option maxHeartbeats 4000000 in
/-- **Donor counts.** -/
theorem sr2nhbCnt_meets {lim : Limits} {P : Program} {pp d : ℕ} {μ : ℕ → ℤ}
    {numR numJ Q L_OFF L_VAL G : ℕ} {lo : ℕ → ℕ} (hp : P[pp]? = some sr2nhbCntBody)
    (hy : Sr2nhbCHyp lim μ numR numJ Q L_OFF L_VAL G lo) :
    Meets lim P pp d (sr2nhbCntArgs numR numJ Q L_OFF L_VAL G) μ
      (sr2nhbCntSteps numR (lo (numR * numJ)))
      (fun res μ' => res = 0 ∧
        (∀ v < numR, ∀ y < Q, μ' (G + v * Q + y) = (sr2nhbFull μ L_VAL numJ lo v y : ℤ)) ∧
        ∀ a, (a < G ∨ G + numR * Q ≤ a) → μ' a = μ a) := by
  have hsw := hy.sw
  have hgsp := hy.gsp
  have hinA := hy.inA
  have hQ1 := hy.Q1
  have hRQ : numR ≤ numR * Q := Nat.le_mul_of_pos_right _ hQ1
  have hRQ' : (numR : ℤ) ≤ (numR : ℤ) * (Q : ℤ) := by exact_mod_cast hRQ
  refine Meets.of_body hp ?_
  unfold sr2nhbCntBody
  set A := sr2nhbCntArgs numR numJ Q L_OFF L_VAL G with hA
  let I (v : ℕ) (σ : State) : Prop := ∃ (p e y : ℤ) (μ' : ℕ → ℤ),
    σ = ⟨frame (A ++ [(v : ℤ), p, e, y]), μ'⟩ ∧
    Sr2nhbCInv μ μ' numR L_VAL G Q numJ lo v (lo (v * numJ))
  have hstart : Sr2nhbCInv μ μ numR L_VAL G Q numJ lo 0 (lo (0 * numJ)) := by
    refine ⟨fun _ h => absurd h (by omega), fun h0 y hy0 => ?_, fun _ _ => rfl⟩
    rw [Nat.zero_mul, Nat.zero_mul, Nat.add_zero, sr2nhbCnt_self,
      hy.zero y (by have := sr2nhb_row_lt (v := 0) h0 hy0; simpa using this)]
    simp
  have hloop : Ends lim P d (.while (v 6 <' v 0)
    (.set 7 (M (v 3 +' v 6 *' v 1)) ;;
     .set 8 (M (v 3 +' v 6 *' v 1 +' v 1)) ;;
     sr2nhbCntInner ;;
     .set 6 (v 6 +' k 1)))
      ⟨frame (A ++ [0, 0, 0, 0]), μ⟩
      (∑ v ∈ Finset.range numR, (3 + 1 + (30 + 44 * (lo ((v + 1) * numJ) - lo (v * numJ)))) + 4)
      (I numR) := by
    refine Ends.while I numR (fun v => 30 + 44 * (lo ((v + 1) * numJ) - lo (v * numJ)))
      ⟨0, 0, 0, μ, by simp, hstart⟩ ?_ ?_
    · intro v σ hv hI
      obtain ⟨p0, e0, y, μ', rfl, hinv⟩ := hI
      have hvJ : v * numJ + numJ ≤ numR * numJ := by
        have : (v + 1) * numJ ≤ numR * numJ := Nat.mul_le_mul_right numJ hv
        rw [Nat.succ_mul] at this; omega
      have hS : (v + 1) * numJ = v * numJ + numJ := Nat.succ_mul _ _
      have hfr := hinv.2.2
      refine ⟨by simp [Cond.Safe], by simp [Cond.Holds, hA, sr2nhbCntArgs]; exact_mod_cast hv, ?_⟩
      have mA : μ' ((L_OFF : ℤ) + (v : ℤ) * (numJ : ℤ)).toNat = (lo (v * numJ) : ℤ) := by
        rw [show ((L_OFF : ℤ) + (v : ℤ) * (numJ : ℤ)) = ((L_OFF + v * numJ : ℕ) : ℤ) by
          push_cast; ring, Int.toNat_natCast, hfr _ (Or.inl (by omega))]
        exact hy.loM _ (by omega)
      have mB : μ' ((L_OFF : ℤ) + (v : ℤ) * (numJ : ℤ) + (numJ : ℤ)).toNat =
          (lo (v * numJ + numJ) : ℤ) := by
        rw [show ((L_OFF : ℤ) + (v : ℤ) * (numJ : ℤ) + (numJ : ℤ)) =
          ((L_OFF + (v * numJ + numJ) : ℕ) : ℤ) by push_cast; ring, Int.toNat_natCast,
          hfr _ (Or.inl (by omega))]
        exact hy.loM _ hvJ
      have n1 : (0 : ℤ) ≤ (v : ℤ) * (numJ : ℤ) := by positivity
      have n2 : ((v * numJ + numJ : ℕ) : ℤ) ≤ ((numR * numJ : ℕ) : ℤ) := by exact_mod_cast hvJ
      light_set (lo (v * numJ) : ℤ) using mA, hA, sr2nhbCntArgs
      light_set (lo (v * numJ + numJ) : ℤ) using mB, hA, sr2nhbCntArgs
      have key : ∀ (l : List ℤ) (T' : ℕ),
          frame l = frame (A ++ [(v : ℤ), (lo (v * numJ) : ℤ), (lo (v * numJ + numJ) : ℤ), y]) →
          44 * (lo (v * numJ + numJ) - lo (v * numJ)) + 10 + 4 ≤ T' →
          Ends lim P d (sr2nhbCntInner ;; .set 6 (.var 6 +' k 1)) ⟨frame l, μ'⟩ T' (I (v + 1)) := by
        intro l T' hl hT'
        rw [hl]
        refine Ends.pieceThen (sr2nhbCntInner_ends hy hv hinv y) ?_ (by omega)
        rintro σ ⟨y', μ2, rfl, hinv2⟩
        light_set ((v + 1 : ℕ) : ℤ) using hA, sr2nhbCntArgs
        exact ⟨(lo (v * numJ + numJ) : ℤ), (lo (v * numJ + numJ) : ℤ), y', μ2,
          by simp [hA, sr2nhbCntArgs, setLocal], sr2nhbCInv_next hinv2 hv hy.zero⟩
      exact key _ _ (by simp [hA, sr2nhbCntArgs, setLocal])
        (by rw [hS]; simp only [Expr.cost]; omega)
    · intro σ hI
      obtain ⟨p0, e0, y, μ', rfl, hinv⟩ := hI
      exact ⟨by simp [Cond.Safe], by simp [Cond.Holds, hA, sr2nhbCntArgs],
        ⟨p0, e0, y, μ', rfl, hinv⟩⟩
  have hmono : ∀ v < numR, lo (v * numJ) ≤ lo ((v + 1) * numJ) := fun v hv =>
    hy.mono _ _ (Nat.mul_le_mul_right numJ (by omega)) (Nat.mul_le_mul_right numJ hv)
  have hsum : ∀ n ≤ numR, ∑ v ∈ Finset.range n,
      (3 + 1 + (30 + 44 * (lo ((v + 1) * numJ) - lo (v * numJ)))) =
      34 * n + 44 * (lo (n * numJ) - lo (0 * numJ)) := by
    intro n hn
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih (by omega)]
      have := hmono n (by omega)
      have := hy.mono (0 * numJ) (n * numJ) (by simp) (Nat.mul_le_mul_right numJ (by omega))
      have hm1 : 44 * (lo ((n + 1) * numJ) - lo (n * numJ)) + 44 * (lo (n * numJ) - lo (0 * numJ))
          = 44 * (lo ((n + 1) * numJ) - lo (0 * numJ)) := by
        rw [← Nat.mul_add]; congr 1; omega
      omega
  have hs := hsum numR le_rfl
  rw [Nat.zero_mul, hy.lo0] at hs
  have hL : frame (A ++ [0, 0, 0, 0]) = frame (setLocal A 6 0) := by
    rw [show A ++ [(0 : ℤ), 0, 0, 0] = (A ++ [0]) ++ List.replicate 3 0 by
      simp [hA, sr2nhbCntArgs], frame_append_zeros]
    simp [hA, sr2nhbCntArgs, setLocal]
  unfold sr2nhbCntSteps
  light_set (0 : ℤ) using hA, sr2nhbCntArgs
  rw [← hL]
  refine sr_next _ hloop (by rw [hs]; simp only [Expr.cost]; omega) ?_
  rintro σ ⟨p0, e0, y, μ', rfl, h1, -, h3⟩
  refine Ends.setTo (0 : ℤ) ?_ (by light_side [hA, sr2nhbCntArgs])
    (by rw [hs]; simp only [Expr.cost]; omega)
  have hm : numR * Q ≤ (numR + 1) * Q := Nat.mul_le_mul_right Q (by omega)
  refine ⟨by simp [hA, sr2nhbCntArgs], fun v hv y hy' => h1 v hv y hy', fun a ha => h3 a ?_⟩
  rcases ha with ha | ha
  · exact Or.inl ha
  · right; omega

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
# S1a-HB: zero fill and band-table scatter (`ModSr2StepNodeHistBandWr`)

* `sr2nhbZeroBody` (args `[base, len]`, local `2`): `M[base + t] := 0` for `t < len`.
* `sr2nhbScBody` (args `[N, NIQ, Q, h, H, HB, G]`, locals `7: t`, `8: d = t % Q`, `9: c = t % NIQ`,
  `10: g = (t / NIQ)·Q`, `11: y = (Q − d) % Q`): for `t < N`,
  `HB[t·h] := H[t]` and `HB[t·h + 1] := G[g + y]`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-! ## 1. Zero fill -/

/-- Zero fill of `[base, base + len)`. -/
def sr2nhbZeroBody : Stmt :=
  Stmt.for 2 (v 1) (.store (v 0 +' v 2) (k 0)) ;;
  .set 0 (k 0)

set_option maxHeartbeats 4000000 in
theorem sr2nhbZero_meets {lim : Limits} {P : Program} {pp d : ℕ} {μ : ℕ → ℤ} {base len : ℕ}
    (hp : P[pp]? = some sr2nhbZeroBody) (hsp : base + len ≤ lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) :
    Meets lim P pp d [(base : ℤ), (len : ℤ)] μ (30 * len + 20)
      (fun res μ' => res = 0 ∧ (∀ t < len, μ' (base + t) = 0) ∧
        ∀ a, (a < base ∨ base + len ≤ a) → μ' a = μ a) := by
  refine Meets.of_body hp ?_
  unfold sr2nhbZeroBody
  let Z (j : ℕ) : ℕ → ℤ := fun a => if base ≤ a ∧ a < base + j then 0 else μ a
  have hZ : ∀ j, Function.update (Z j) (base + j) 0 = Z (j + 1) := by
    intro j; funext a
    by_cases ha : a = base + j
    · subst ha; simp [Z]
    · rw [Function.update_of_ne ha]; simp only [Z]; split_ifs <;> first | rfl | omega
  have hloop : Ends lim P d (Stmt.for 2 (v 1) (.store (v 0 +' v 2) (k 0)))
      ⟨frame [(base : ℤ), (len : ℤ)], μ⟩ (25 * len + 10)
      (fun σ => σ = ⟨frame [(base : ℤ), (len : ℤ), (len : ℤ)], Z len⟩) := by
    refine Ends.forFrame (fun j μ' => μ' = Z j) len
      (by funext a; simp only [Z]; rw [if_neg (by omega)]) ?_ ?_ ?_ (by omega)
    · intro j μ' hj hI
      subst hI
      light_store (base + j) (0 : ℤ) using setLocal
      exact ⟨rfl, hZ j⟩
    · intro μ' hI
      subst hI; simp [setLocal]
    · intro j μ' hj _
      light_side [setLocal]
  refine sr_next _ hloop (by first | omega | (simp only [Expr.cost]; omega)) ?_
  rintro σ rfl
  refine Ends.setTo (0 : ℤ) ?_ (by light_side [setLocal]) (by simp only [Expr.cost]; omega)
  refine ⟨by simp [setLocal], fun t ht => ?_, fun a ha => ?_⟩
  · simp only [Z]; rw [if_pos (by omega)]
  · simp only [Z]; rw [if_neg (by omega)]

/-! ## 2. Odometer arithmetic -/

lemma sr2nhb_succ_mod (t n : ℕ) : (t + 1) % n = if t % n + 1 = n then 0 else t % n + 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have h := Nat.div_add_mod t n
  have hr := Nat.mod_lt t hn
  split_ifs with hc
  · rw [show t + 1 = n * (t / n + 1) by rw [Nat.mul_succ]; omega, Nat.mul_mod_right]
  · rw [show t + 1 = n * (t / n) + (t % n + 1) by omega, Nat.mul_add_mod,
      Nat.mod_eq_of_lt (by omega)]

lemma sr2nhb_succ_div (t n : ℕ) : (t + 1) / n = if t % n + 1 = n then t / n + 1 else t / n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have h := Nat.div_add_mod t n
  have hr := Nat.mod_lt t hn
  split_ifs with hc
  · rw [show t + 1 = n * (t / n + 1) by rw [Nat.mul_succ]; omega, Nat.mul_div_cancel_left _ hn]
  · rw [show t + 1 = n * (t / n) + (t % n + 1) by omega, Nat.mul_add_div hn,
      Nat.div_eq_of_lt (show t % n + 1 < n by omega), Nat.add_zero]

/-! ## 3. The scatter -/

/-- The donor-count cell of block `t`. -/
def sr2nhbGv (μ : ℕ → ℤ) (G NIQ Q t : ℕ) : ℤ := μ (G + t / NIQ * Q + (Q - t % Q) % Q)

/-- Memory after `t` scatter rounds. -/
def sr2nhbSc (μ : ℕ → ℤ) (HB h H G NIQ Q : ℕ) : ℕ → ℕ → ℤ
  | 0 => μ
  | t + 1 => Function.update (Function.update (sr2nhbSc μ HB h H G NIQ Q t) (HB + t * h)
      (μ (H + t))) (HB + t * h + 1) (sr2nhbGv μ G NIQ Q t)

lemma sr2nhbSc_out {μ : ℕ → ℤ} {HB h H G NIQ Q : ℕ} (hh : 2 ≤ h) (t a : ℕ)
    (ha : a < HB ∨ HB + t * h ≤ a) : sr2nhbSc μ HB h H G NIQ Q t a = μ a := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have : HB + t * h + h ≤ HB + (t + 1) * h := by rw [Nat.succ_mul]; omega
    simp only [sr2nhbSc]
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
    exact ih (by omega)

lemma sr2nhbSc_cell {μ : ℕ → ℤ} {HB h H G NIQ Q : ℕ} (hh : 2 ≤ h) (t t' r : ℕ) (ht : t' < t)
    (hr : r < h) : sr2nhbSc μ HB h H G NIQ Q t (HB + t' * h + r) =
      if r = 0 then μ (H + t') else if r = 1 then sr2nhbGv μ G NIQ Q t'
      else μ (HB + t' * h + r) := by
  induction t with
  | zero => omega
  | succ t ih =>
    simp only [sr2nhbSc]
    rcases Nat.lt_succ_iff_lt_or_eq.mp ht with hlt | rfl
    · have : (t' + 1) * h ≤ t * h := Nat.mul_le_mul_right h hlt
      rw [Nat.succ_mul] at this
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
      exact ih hlt
    · by_cases h0 : r = 0
      · subst h0; rw [Function.update_of_ne (by omega)]; simp
      by_cases h1 : r = 1
      · subst h1; simp
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), if_neg h0,
        if_neg h1, sr2nhbSc_out hh _ _ (Or.inr (by omega))]

/-- The scatter procedure. -/
def sr2nhbScBody : Stmt :=
  .while (v 7 <' v 0)
    (.store (v 5 +' v 7 *' v 3) (M (v 4 +' v 7)) ;;
     .ite (v 8 =' k 0) (.set 11 (k 0)) (.set 11 (v 2 -' v 8)) ;;
     .store (v 5 +' v 7 *' v 3 +' k 1) (M (v 6 +' v 10 +' v 11)) ;;
     .set 7 (v 7 +' k 1) ;;
     .set 8 (v 8 +' k 1) ;;
     .ite (v 8 =' v 2) (.set 8 (k 0)) .skip ;;
     .set 9 (v 9 +' k 1) ;;
     .ite (v 9 =' v 1) (.set 9 (k 0) ;; .set 10 (v 10 +' v 2)) .skip) ;;
  .set 0 (k 0)

/-- The scatter argument list. -/
def sr2nhbScArgs (N NIQ Q h H HB G : ℕ) : List ℤ :=
  [(N : ℤ), (NIQ : ℤ), (Q : ℤ), (h : ℤ), (H : ℤ), (HB : ℤ), (G : ℤ)]

/-- Hypotheses of the scatter. -/
structure Sr2nhbSHyp (lim : Limits) (μ : ℕ → ℤ) (N NIQ Q h H HB G gLen : ℕ) : Prop where
  sw : (lim.space : ℤ) ≤ lim.word
  Q1 : 1 ≤ Q
  h2 : 2 ≤ h
  hH : ∀ t < N, H + t < HB
  hHB : HB + N * h ≤ G
  gsp : G + gLen ≤ lim.space
  gIn : ∀ t < N, t / NIQ * Q + Q ≤ gLen
  gW : ∀ t ≤ N, t / NIQ * Q ≤ gLen
  NIQw : (NIQ : ℤ) ≤ lim.word
  Qw : (Q : ℤ) ≤ lim.word

set_option maxHeartbeats 16000000 in
/-- **Scatter.** -/
theorem sr2nhbSc_meets {lim : Limits} {P : Program} {pp d : ℕ} {μ : ℕ → ℤ}
    {N NIQ Q h H HB G gLen : ℕ} (hp : P[pp]? = some sr2nhbScBody)
    (hy : Sr2nhbSHyp lim μ N NIQ Q h H HB G gLen) :
    Meets lim P pp d (sr2nhbScArgs N NIQ Q h H HB G) μ (100 * N + 20)
      (fun res μ' => res = 0 ∧ μ' = sr2nhbSc μ HB h H G NIQ Q N) := by
  have hsw := hy.sw
  have hQ1 := hy.Q1
  have hh2 := hy.h2
  have hHB := hy.hHB
  have hgsp := hy.gsp
  have hNIQw := hy.NIQw
  have hQw := hy.Qw
  have hNh : N ≤ N * h := Nat.le_mul_of_pos_right _ (by omega)
  refine Meets.of_body hp ?_
  unfold sr2nhbScBody
  set A := sr2nhbScArgs N NIQ Q h H HB G with hA
  let I (j : ℕ) (σ : State) : Prop := ∃ y : ℤ,
    σ = ⟨frame (A ++ [(j : ℤ), ((j % Q : ℕ) : ℤ), ((j % NIQ : ℕ) : ℤ), ((j / NIQ * Q : ℕ) : ℤ), y]),
      sr2nhbSc μ HB h H G NIQ Q j⟩
  have hstart : I 0 ⟨frame A, μ⟩ := by
    refine ⟨0, ?_⟩
    rw [show A ++ [((0 : ℕ) : ℤ), ((0 % Q : ℕ) : ℤ), ((0 % NIQ : ℕ) : ℤ),
      ((0 / NIQ * Q : ℕ) : ℤ), 0] = A ++ List.replicate 5 0 by simp, frame_append_zeros]
    rfl
  have hloop : Ends lim P d (.while (v 7 <' v 0)
    (.store (v 5 +' v 7 *' v 3) (M (v 4 +' v 7)) ;;
     .ite (v 8 =' k 0) (.set 11 (k 0)) (.set 11 (v 2 -' v 8)) ;;
     .store (v 5 +' v 7 *' v 3 +' k 1) (M (v 6 +' v 10 +' v 11)) ;;
     .set 7 (v 7 +' k 1) ;;
     .set 8 (v 8 +' k 1) ;;
     .ite (v 8 =' v 2) (.set 8 (k 0)) .skip ;;
     .set 9 (v 9 +' k 1) ;;
     .ite (v 9 =' v 1) (.set 9 (k 0) ;; .set 10 (v 10 +' v 2)) .skip))
      ⟨frame A, μ⟩ (N * (3 + 1 + 90) + (3 + 1)) (I N) := by
    refine Ends.whileConst I N 90 hstart ?_ ?_ le_rfl
    · intro j σ hj hI
      obtain ⟨y, rfl⟩ := hI
      set μj := sr2nhbSc μ HB h H G NIQ Q j with hμj
      have hjh : j * h + h ≤ N * h := by
        have := Nat.mul_le_mul_right h (show j + 1 ≤ N by omega); rw [Nat.succ_mul] at this
        exact this
      have n1 : (0 : ℤ) ≤ (j : ℤ) * (h : ℤ) := by positivity
      have n2 : ((j * h + h : ℕ) : ℤ) ≤ ((N * h : ℕ) : ℤ) := by exact_mod_cast hjh
      have hHj := hy.hH j hj
      have mH : μj (H + j) = μ (H + j) := sr2nhbSc_out hh2 j _ (Or.inl hHj)
      have mH' : μj ((H : ℤ) + (j : ℤ)).toNat = μ (H + j) := by
        rw [show ((H : ℤ) + (j : ℤ)).toNat = H + j by omega]; exact mH
      have hdQ : j % Q < Q := Nat.mod_lt _ (by omega)
      have hgj := hy.gIn j hj
      have hgN := hy.gW N le_rfl
      set yv := (Q - j % Q) % Q with hyv
      have hyvQ : yv < Q := Nat.mod_lt _ (by omega)
      have hy0 : j % Q = 0 → yv = 0 := fun h0 => by rw [hyv, h0, Nat.sub_zero, Nat.mod_self]
      have hy1 : j % Q ≠ 0 → yv = Q - j % Q := fun h0 => by
        rw [hyv, Nat.mod_eq_of_lt (by omega)]
      set gv := j / NIQ * Q with hgv
      set μj1 := Function.update μj (HB + j * h) (μ (H + j)) with hμj1
      have mG : μj1 (G + gv + yv) = sr2nhbGv μ G NIQ Q j := by
        rw [hμj1, Function.update_of_ne (by omega), hμj, sr2nhbSc_out hh2 j _ (Or.inr (by omega))]
        rfl
      have mG' : μj1 ((G : ℤ) + (gv : ℤ) + (yv : ℤ)).toNat = sr2nhbGv μ G NIQ Q j := by
        rw [show ((G : ℤ) + (gv : ℤ) + (yv : ℤ)).toNat = G + gv + yv by omega]; exact mG
      refine ⟨by simp [Cond.Safe], by simp [Cond.Holds, hA, sr2nhbScArgs]; omega, ?_⟩
      light_store (HB + j * h) (μ (H + j)) using mH, mH', hA, sr2nhbScArgs
      have hgQ : ((gv + Q : ℕ) : ℤ) ≤ lim.word := by
        have : gv + Q ≤ gLen := hgj
        have : ((gv + Q : ℕ) : ℤ) ≤ ((G + gLen : ℕ) : ℤ) := by exact_mod_cast (by omega)
        omega
      have hcN : j % NIQ + 1 ≤ N := by
        rcases Nat.eq_zero_or_pos NIQ with h0 | hpos
        · rw [h0, Nat.mod_zero]; omega
        · have := Nat.mod_le j NIQ; omega
      have hdQ' : j % Q + 1 ≤ Q := by omega
      have key : ∀ T' : ℕ, 60 ≤ T' →
          Ends lim P d
            (.store (v 5 +' v 7 *' v 3 +' k 1) (M (v 6 +' v 10 +' v 11)) ;;
             .set 7 (v 7 +' k 1) ;;
             .set 8 (v 8 +' k 1) ;;
             .ite (v 8 =' v 2) (.set 8 (k 0)) .skip ;;
             .set 9 (v 9 +' k 1) ;;
             .ite (v 9 =' v 1) (.set 9 (k 0) ;; .set 10 (v 10 +' v 2)) .skip)
            ⟨frame (setLocal (A ++ [(j : ℤ), ((j % Q : ℕ) : ℤ), ((j % NIQ : ℕ) : ℤ), (gv : ℤ), y])
              11 (yv : ℤ)), μj1⟩ T' (I (j + 1)) := by
        intro T' hT'
        light_store (HB + j * h + 1) (sr2nhbGv μ G NIQ Q j) using mG, mG', hA, sr2nhbScArgs
        light_set ((j + 1 : ℕ) : ℤ) using hA, sr2nhbScArgs
        light_set ((j % Q + 1 : ℕ) : ℤ) using hA, sr2nhbScArgs
        light_if b1 nb1 : (((j % Q + 1 : ℕ) : ℤ) = (Q : ℤ)) using hA, sr2nhbScArgs
        on_goal 1 => light_set (0 : ℤ) using hA, sr2nhbScArgs
        all_goals light_set ((j % NIQ + 1 : ℕ) : ℤ) using hA, sr2nhbScArgs
        all_goals light_if c1 nc1 : (((j % NIQ + 1 : ℕ) : ℤ) = (NIQ : ℤ)) using hA, sr2nhbScArgs
        on_goal 1 => light_set (0 : ℤ) using hA, sr2nhbScArgs
        on_goal 1 => light_set ((gv + Q : ℕ) : ℤ) using hA, sr2nhbScArgs
        on_goal 3 => light_set (0 : ℤ) using hA, sr2nhbScArgs
        on_goal 3 => light_set ((gv + Q : ℕ) : ℤ) using hA, sr2nhbScArgs
        all_goals
          try refine Ends.skip ?_
          refine ⟨(yv : ℤ), ?_⟩
          simp only [State.mk.injEq]
          refine ⟨?_, rfl⟩
          rw [sr2nhb_succ_mod j Q, sr2nhb_succ_mod j NIQ, sr2nhb_succ_div j NIQ]
          split_ifs <;> first | (exfalso; omega) | simp [hA, sr2nhbScArgs, setLocal, hgv, Nat.succ_mul]
      light_if a1 na1 : (((j % Q : ℕ) : ℤ) = 0) using hA, sr2nhbScArgs
      · have e : (yv : ℤ) = 0 := by have := hy0 (by omega); omega
        light_set (yv : ℤ) using e, hA, sr2nhbScArgs
        exact key _ (by simp only [Expr.cost, Cond.cost]; omega)
      · have e : (yv : ℤ) = (Q : ℤ) - ((j % Q : ℕ) : ℤ) := by have := hy1 (by omega); omega
        light_set (yv : ℤ) using e, hA, sr2nhbScArgs
        exact key _ (by simp only [Expr.cost, Cond.cost]; omega)
    · intro σ hI
      obtain ⟨y, rfl⟩ := hI
      exact ⟨by simp [Cond.Safe], by simp [Cond.Holds, hA, sr2nhbScArgs], ⟨y, rfl⟩⟩
  refine sr_next _ hloop (by first | omega | (simp only [Expr.cost]; omega)) ?_
  rintro σ ⟨y, rfl⟩
  refine Ends.setTo (0 : ℤ) ?_ (by light_side [hA, sr2nhbScArgs])
    (by simp only [Expr.cost]; omega)
  exact ⟨by simp [hA, sr2nhbScArgs, setLocal], rfl⟩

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
# S1a-HB: the band degree table (`ModSr2StepNodeHistBand`)

Proves `sr2nb_hist_band_done : type_of% @sr2nb_hist_band` (`Sr2NbHistOK`, `ModSr2StepNodeDefs`).

The program `[sr2nhbMainBody, sr2nhbZeroBody, sr2nhbCntBody, sr2nhbScBody]` (entry `0`), with
`Q = 2^w`, `h = 2^s`, `N = numR·numI·Q`, `G = HB + N·h` (scratch of `numR·Q` cells):

1. zero `[HB, HB + N·h)` and `[G, G + numR·Q)` (procedure `1`);
2. donor counts `G[v·Q + l] = #{p in row v : L_VAL[p] = l}` (procedure `2`);
3. scatter (procedure `3`): `HB[t·h] := H[t]`, `HB[t·h + 1] := G[(t / (numI·Q))·Q + (Q − t % Q) % Q]`.

Main locals: args `0..12` (`numR, numI, numJ, Q, h, T_TAB, E_OFF, E_I, E_D, L_OFF, L_VAL, H, HB`),
`13: N`, `14: N·h`, `15: G`, `16: numR·Q`, `17: result`, `18: numI·Q` (`0` if `numR = 0`).
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-! ## 1. Count congruence -/

lemma sr2nhbCnt_congr {μ μ' : ℕ → ℤ} {LV a P : ℕ} {y : ℤ}
    (h : ∀ p, a ≤ p → p < P → μ' (LV + p) = μ (LV + p)) :
    sr2nhbCnt μ' LV a P y = sr2nhbCnt μ LV a P y := by
  unfold sr2nhbCnt
  congr 1
  refine Finset.filter_congr fun p hp => ?_
  rw [Finset.mem_Ico] at hp
  rw [h p hp.1 hp.2]

lemma sr2nhbCnt_le (μ : ℕ → ℤ) (LV a P : ℕ) (y : ℤ) : sr2nhbCnt μ LV a P y ≤ P - a := by
  unfold sr2nhbCnt
  exact le_trans (Finset.card_filter_le _ _) (by simp)

/-- The wrap modulus of the scatter. -/
def sr2nhbNIQ (numR numI Q : ℕ) : ℕ := if numR = 0 then 0 else numI * Q

lemma sr2nhb_div_bounds {numR numI Q t : ℕ} (hQ : 1 ≤ Q) :
    (t < numR * numI * Q → t / sr2nhbNIQ numR numI Q < numR) ∧
    (t ≤ numR * numI * Q → t / sr2nhbNIQ numR numI Q ≤ numR) := by
  unfold sr2nhbNIQ
  rcases Nat.eq_zero_or_pos numR with h0 | hpos
  · subst h0; simp
  rw [if_neg (by omega)]
  refine ⟨fun ht => ?_, fun ht => ?_⟩
  · have hpos2 : 0 < numI * Q := by
      rcases Nat.eq_zero_or_pos (numI * Q) with h | h
      · rw [Nat.mul_assoc, h] at ht; omega
      · exact h
    rw [Nat.div_lt_iff_lt_mul hpos2]; rw [Nat.mul_assoc] at ht; exact ht
  · exact Nat.div_le_of_le_mul (by rw [Nat.mul_assoc] at ht; rw [Nat.mul_comm]; exact ht)

/-! ## 2. The main procedure -/

/-- The main argument list. -/
def sr2nhbMArgs (numR numI numJ Q hh TT E_OFF E_I E_D L_OFF L_VAL H HB : ℕ) : List ℤ :=
  [(numR : ℤ), (numI : ℤ), (numJ : ℤ), (Q : ℤ), (hh : ℤ), (TT : ℤ), (E_OFF : ℤ), (E_I : ℤ),
    (E_D : ℤ), (L_OFF : ℤ), (L_VAL : ℤ), (H : ℤ), (HB : ℤ)]

/-- The entry procedure. -/
def sr2nhbMainBody : Stmt :=
  .set 13 (v 0 *' v 1 *' v 3) ;;
  .set 14 (v 13 *' v 4) ;;
  .set 15 (v 12 +' v 14) ;;
  .set 16 (v 0 *' v 3) ;;
  .call 1 [v 12, v 14] 17 ;;
  .call 1 [v 15, v 16] 17 ;;
  .call 2 [v 0, v 2, v 3, v 9, v 10, v 15] 17 ;;
  .ite (v 0 =' k 0) (.set 18 (k 0)) (.set 18 (v 1 *' v 3)) ;;
  .call 3 [v 13, v 18, v 3, v 4, v 11, v 12, v 15] 17 ;;
  .set 0 (k 0)

/-- Steps of the main procedure. -/
def sr2nhbMainSteps (N Nh RQ numR lTot : ℕ) : ℕ :=
  30 * Nh + 30 * RQ + 60 * numR + 50 * lTot + 100 * N + 400

set_option maxHeartbeats 16000000 in
theorem sr2nhbMain_meets {lim : Limits} {P : Program} {dp : ℕ} {μ : ℕ → ℤ}
    {numR numI numJ Q hh TT E_OFF E_I E_D L_OFF L_VAL H HB : ℕ} {lo : ℕ → ℕ}
    (hp0 : P[0]? = some sr2nhbMainBody) (hp1 : P[1]? = some sr2nhbZeroBody)
    (hp2 : P[2]? = some sr2nhbCntBody) (hp3 : P[3]? = some sr2nhbScBody) (hd : dp < lim.depth)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hQ1 : 1 ≤ Q) (hh2 : 2 ≤ hh) (hQw : (Q : ℤ) ≤ lim.word)
    (hsp : HB + numR * numI * Q * hh + numR * Q ≤ lim.space)
    (hHin : ∀ t < numR * numI * Q, H + t < HB)
    (hyC : ∀ μ2 : ℕ → ℤ, (∀ a < HB, μ2 a = μ a) → (∀ t < numR * Q,
      μ2 (HB + numR * numI * Q * hh + t) = 0) →
      Sr2nhbCHyp lim μ2 numR numJ Q L_OFF L_VAL (HB + numR * numI * Q * hh) lo)
    (hLV : ∀ p < lo (numR * numJ), L_VAL + p < HB) :
    Meets lim P 0 dp (sr2nhbMArgs numR numI numJ Q hh TT E_OFF E_I E_D L_OFF L_VAL H HB) μ
      (sr2nhbMainSteps (numR * numI * Q) (numR * numI * Q * hh) (numR * Q) numR
        (lo (numR * numJ)))
      (fun r μ' => r = 0 ∧
        (∀ t < numR * numI * Q, ∀ r < hh, μ' (HB + t * hh + r) =
          if r = 0 then μ (H + t) else if r = 1 then
            (sr2nhbFull μ L_VAL numJ lo (t / sr2nhbNIQ numR numI Q) ((Q - t % Q) % Q) : ℤ)
          else 0) ∧
        ∀ a, (a < HB ∨ HB + numR * numI * Q * hh + numR * Q ≤ a) → μ' a = μ a) := by
  set N := numR * numI * Q with hN
  set G := HB + N * hh with hG
  set NIQ := sr2nhbNIQ numR numI Q with hNIQ
  have hNh : N ≤ N * hh := Nat.le_mul_of_pos_right _ (by omega)
  have hRQ : numR ≤ numR * Q := Nat.le_mul_of_pos_right _ hQ1
  have hRI : numR * numI ≤ N := Nat.le_mul_of_pos_right _ hQ1
  have hNIQN : 0 < numR → NIQ ≤ N := fun h => by
    rw [hNIQ, sr2nhbNIQ, if_neg (by omega), hN, Nat.mul_assoc]
    exact Nat.le_mul_of_pos_left _ h
  have wsp : HB + N * hh + numR * Q ≤ lim.space := hsp
  have w1 : (numR : ℤ) * (numI : ℤ) ≤ lim.word := by
    have : ((numR * numI : ℕ) : ℤ) ≤ (lim.space : ℤ) := by exact_mod_cast (by omega)
    push_cast at this; omega
  have w2 : (numR : ℤ) * (numI : ℤ) * (Q : ℤ) ≤ lim.word := by
    have : ((N : ℕ) : ℤ) ≤ (lim.space : ℤ) := by exact_mod_cast (by omega)
    rw [hN] at this; push_cast at this; omega
  have w3 : (numR : ℤ) * (numI : ℤ) * (Q : ℤ) * (hh : ℤ) ≤ lim.word := by
    have : ((N * hh : ℕ) : ℤ) ≤ (lim.space : ℤ) := by exact_mod_cast (by omega)
    rw [hN] at this; push_cast at this; omega
  have w4 : (numR : ℤ) * (Q : ℤ) ≤ lim.word := by
    have : ((numR * Q : ℕ) : ℤ) ≤ (lim.space : ℤ) := by exact_mod_cast (by omega)
    push_cast at this; omega
  have w5 : ((G : ℕ) : ℤ) ≤ lim.word := by
    have : ((G : ℕ) : ℤ) ≤ (lim.space : ℤ) := by exact_mod_cast (by omega)
    omega
  have n1 : (0 : ℤ) ≤ (numR : ℤ) * (numI : ℤ) := by positivity
  have n2 : (0 : ℤ) ≤ (numR : ℤ) * (numI : ℤ) * (Q : ℤ) := by positivity
  have n3 : (0 : ℤ) ≤ (numR : ℤ) * (numI : ℤ) * (Q : ℤ) * (hh : ℤ) := by positivity
  have n4 : (0 : ℤ) ≤ (numR : ℤ) * (Q : ℤ) := by positivity
  have e1 : ((numR * numI : ℕ) : ℤ) * (Q : ℤ) = (numR : ℤ) * (numI : ℤ) * (Q : ℤ) := by
    push_cast; ring
  have e2 : (N : ℤ) = (numR : ℤ) * (numI : ℤ) * (Q : ℤ) := by rw [hN]; push_cast; ring
  have e3 : ((N : ℕ) : ℤ) * (hh : ℤ) = (numR : ℤ) * (numI : ℤ) * (Q : ℤ) * (hh : ℤ) := by
    rw [e2]
  refine Meets.of_body hp0 ?_
  unfold sr2nhbMainBody sr2nhbMainSteps
  light_set ((N : ℕ) : ℤ) using e1, e2, sr2nhbMArgs
  light_set ((N * hh : ℕ) : ℤ) using e1, e2, e3, sr2nhbMArgs
  light_set ((G : ℕ) : ℤ) using sr2nhbMArgs
  light_set ((numR * Q : ℕ) : ℤ) using sr2nhbMArgs
  light_call (sr2nhbZero_meets (pp := 1) (d := dp + 1) (μ := μ) (base := HB) (len := N * hh) hp1
    (by omega) hsw) using sr2nhbMArgs with r1 μ1 ⟨-, z1, f1⟩
  light_call (sr2nhbZero_meets (pp := 1) (d := dp + 1) (μ := μ1) (base := G) (len := numR * Q) hp1
    (by omega) hsw) using sr2nhbMArgs with r2 μ2 ⟨-, z2, f2⟩
  have hμ2 : ∀ a < HB, μ2 a = μ a := fun a ha => by
    rw [f2 a (Or.inl (by omega)), f1 a (Or.inl ha)]
  have hyC2 := hyC μ2 hμ2 z2
  light_call (sr2nhbCnt_meets (pp := 2) (d := dp + 1) hp2 hyC2)
    using sr2nhbMArgs, sr2nhbCntArgs, sr2nhbCntSteps with r3 μ3 ⟨-, c1, c2⟩
  have hyS : Sr2nhbSHyp lim μ3 N NIQ Q hh H HB G (numR * Q) :=
    { sw := hsw
      Q1 := hQ1
      h2 := hh2
      hH := hHin
      hHB := le_rfl
      gsp := by omega
      gIn := fun t ht => by
        have h1 := (sr2nhb_div_bounds (numR := numR) (numI := numI) (t := t) hQ1).1 ht
        rw [← hNIQ] at h1
        have := Nat.mul_le_mul_right Q (show t / NIQ + 1 ≤ numR by omega)
        rw [Nat.succ_mul] at this; exact this
      gW := fun t ht => Nat.mul_le_mul_right Q
        ((sr2nhb_div_bounds (numR := numR) (numI := numI) (t := t) hQ1).2 ht)
      NIQw := by
        rw [hNIQ, sr2nhbNIQ]
        split_ifs with h0
        · simp; omega
        · have := hNIQN (by omega)
          rw [hNIQ, sr2nhbNIQ, if_neg h0] at this
          have : ((numI * Q : ℕ) : ℤ) ≤ (lim.space : ℤ) := by exact_mod_cast (by omega)
          omega
      Qw := hQw }
  have post : ∀ μ4 : ℕ → ℤ, μ4 = sr2nhbSc μ3 HB hh H G NIQ Q N →
      (∀ t < N, ∀ r < hh, μ4 (HB + t * hh + r) =
        if r = 0 then μ (H + t) else if r = 1 then
          (sr2nhbFull μ L_VAL numJ lo (t / NIQ) ((Q - t % Q) % Q) : ℤ)
        else 0) ∧
      ∀ a, (a < HB ∨ HB + N * hh + numR * Q ≤ a) → μ4 a = μ a := by
    rintro μ4 rfl
    have hmono := hyC2.mono
    refine ⟨fun t ht r hr => ?_, fun a ha => ?_⟩
    · have htN : t * hh + hh ≤ N * hh := by
        have := Nat.mul_le_mul_right hh (show t + 1 ≤ N by omega)
        rw [Nat.succ_mul] at this; exact this
      have hHt := hHin t ht
      rw [sr2nhbSc_cell hh2 N t r ht hr]
      split_ifs with r0 r1
      · rw [c2 _ (Or.inl (by omega)), hμ2 _ hHt]
      · unfold sr2nhbGv
        have hv := (sr2nhb_div_bounds (numR := numR) (numI := numI) (t := t) hQ1).1 ht
        rw [← hNIQ] at hv
        have hy : (Q - t % Q) % Q < Q := Nat.mod_lt _ (by omega)
        rw [c1 _ hv _ hy]
        congr 1
        unfold sr2nhbFull
        apply sr2nhbCnt_congr
        intro p hp1 hp2
        have hJ : t / NIQ * numJ + numJ ≤ numR * numJ := by
          have := Nat.mul_le_mul_right numJ (show t / NIQ + 1 ≤ numR by omega)
          rw [Nat.succ_mul] at this; exact this
        have := hmono _ _ hJ le_rfl
        exact hμ2 _ (hLV p (by omega))
      · rw [c2 _ (Or.inl (by omega)), f2 _ (Or.inl (by omega))]
        have := z1 (t * hh + r) (by omega)
        rw [← Nat.add_assoc] at this; exact this
    · rw [sr2nhbSc_out hh2 N a (by omega), c2 a (by omega), f2 a (by omega), f1 a (by omega)]
  light_if q1 nq1 : ((numR : ℤ) = 0) using sr2nhbMArgs, sr2nhbCntSteps
  · have eq : (NIQ : ℤ) = 0 := by
      rw [hNIQ, sr2nhbNIQ, if_pos (by omega)]; simp
    light_set (NIQ : ℤ) using eq, sr2nhbMArgs, sr2nhbCntSteps
    light_call (sr2nhbSc_meets (pp := 3) (d := dp + 1) hp3 hyS)
      using sr2nhbMArgs, sr2nhbScArgs, sr2nhbCntSteps with r4 μ4 ⟨-, h4⟩
    light_set (0 : ℤ) using sr2nhbMArgs, sr2nhbCntSteps
    dsimp only
    exact ⟨by simp [sr2nhbMArgs, setLocal], post μ4 h4⟩
  · have hR : 0 < numR := by omega
    have eq : (NIQ : ℤ) = (numI : ℤ) * (Q : ℤ) := by
      rw [hNIQ, sr2nhbNIQ, if_neg (by omega)]; push_cast; ring
    have wq : (numI : ℤ) * (Q : ℤ) ≤ lim.word := by
      have := hNIQN hR
      have : ((NIQ : ℕ) : ℤ) ≤ (lim.space : ℤ) := by exact_mod_cast (by omega)
      omega
    have nq : (0 : ℤ) ≤ (numI : ℤ) * (Q : ℤ) := by positivity
    light_set (NIQ : ℤ) using eq, wq, nq, sr2nhbMArgs, sr2nhbCntSteps
    light_call (sr2nhbSc_meets (pp := 3) (d := dp + 1) hp3 hyS)
      using sr2nhbMArgs, sr2nhbScArgs, sr2nhbCntSteps with r4 μ4 ⟨-, h4⟩
    light_set (0 : ℤ) using sr2nhbMArgs, sr2nhbCntSteps
    dsimp only
    exact ⟨by simp [sr2nhbMArgs, setLocal], post μ4 h4⟩

/-! ## 3. The contract -/

lemma sr2nhb_cell_lt {numR numI Q r i d : ℕ} (hr : r < numR) (hi : i < numI) (hd : d < Q) :
    (r * numI + i) * Q + d < numR * numI * Q := by
  have h1 : r * numI + i + 1 ≤ numR * numI := by
    have : (r + 1) * numI ≤ numR * numI := Nat.mul_le_mul_right numI hr
    rw [Nat.succ_mul] at this; omega
  have h2 : (r * numI + i + 1) * Q ≤ numR * numI * Q := Nat.mul_le_mul_right Q h1
  rw [Nat.succ_mul] at h2; omega

lemma sr2nhb_cell_div {numR numI Q r i d : ℕ} (hr : r < numR) (hi : i < numI) (hd : d < Q) :
    ((r * numI + i) * Q + d) / sr2nhbNIQ numR numI Q = r ∧ ((r * numI + i) * Q + d) % Q = d := by
  have hiq : i * Q + d < numI * Q := by
    have : (i + 1) * Q ≤ numI * Q := Nat.mul_le_mul_right Q hi
    rw [Nat.succ_mul] at this; omega
  unfold sr2nhbNIQ
  rw [if_neg (by omega)]
  refine ⟨?_, ?_⟩
  · rw [show (r * numI + i) * Q + d = numI * Q * r + (i * Q + d) by ring,
      Nat.mul_add_div (by omega), Nat.div_eq_of_lt hiq, Nat.add_zero]
  · rw [show (r * numI + i) * Q + d = Q * (r * numI + i) + d by ring, Nat.mul_add_mod,
      Nat.mod_eq_of_lt hd]

set_option maxHeartbeats 8000000 in
/-- **S1a-HB. Band degree table.** -/
theorem sr2nb_hist_band_done : stub_pi% @sr2nb_hist_band.stmt := by
  refine ⟨[sr2nhbMainBody, sr2nhbZeroBody, sr2nhbCntBody, sr2nhbScBody], 0, 400, ?_⟩
  intro R lim dp numR numI numJ w inst mask μ csr H HB s hs hH hbelow hsp hsw hwq hJw hd
  have hQ1 : 1 ≤ 2 ^ w := Nat.one_le_two_pow
  have hh2 : 2 ≤ 2 ^ s := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ s := Nat.pow_le_pow_right (by norm_num) hs
  have hQQ : 2 ^ (w + s) = 2 ^ w * 2 ^ s := pow_add _ _ _
  have hQw : ((2 ^ w : ℕ) : ℤ) ≤ lim.word := by
    have : 2 ^ w ≤ 2 ^ (w + s) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have : ((2 ^ w : ℕ) : ℤ) ≤ ((2 ^ (w + s) : ℕ) : ℤ) := by exact_mod_cast this
    omega
  have hNh : numR * numI * 2 ^ (w + s) = numR * numI * 2 ^ w * 2 ^ s := by
    rw [hQQ]; ring
  rw [hNh] at hsp
  have hLOFF : csr.L_OFF + numR * numJ + 1 ≤ HB := by
    have := hbelow (csr.L_OFF + numR * numJ)
      (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))))); omega
  have hLVb : ∀ p < csr.lOff (numR * numJ), csr.L_VAL + p < HB := fun p hp =>
    hbelow _ (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))))))
  have hLOb : ∀ x ≤ numR * numJ, csr.L_OFF + x < HB := fun x hx => by omega
  have hlTot : csr.lOff (numR * numJ) ≤ HB := by
    rcases Nat.eq_zero_or_pos (csr.lOff (numR * numJ)) with h0 | hpos
    · omega
    · have := hLVb _ (Nat.sub_lt hpos Nat.one_pos); omega
  have hHin : ∀ t < numR * numI * 2 ^ w, H + t < HB := fun t ht =>
    hbelow _ (Or.inr ⟨by omega, by omega⟩)
  have hyC : ∀ μ2 : ℕ → ℤ, (∀ a < HB, μ2 a = μ a) → (∀ t < numR * 2 ^ w,
      μ2 (HB + numR * numI * 2 ^ w * 2 ^ s + t) = 0) →
      Sr2nhbCHyp lim μ2 numR numJ (2 ^ w) csr.L_OFF csr.L_VAL
        (HB + numR * numI * 2 ^ w * 2 ^ s) csr.lOff := fun μ2 hag hz =>
    { sw := hsw
      Q1 := hQ1
      lo0 := csr.hlOff_zero
      loM := fun x hx => by rw [hag _ (hLOb x hx)]; exact csr.hlOff_mem x hx
      mono := fun a b hab hb => csr.lOff_mono_le hab hb
      inA := by omega
      lvA := fun p hp => by have := hLVb p hp; omega
      gsp := by omega
      zero := hz
      bnd := fun v hv y hy => by
        unfold sr2nhbFull
        have h1 := sr2nhbCnt_le μ2 csr.L_VAL (csr.lOff (v * numJ)) (csr.lOff (v * numJ + numJ))
          (y : ℤ)
        have hJ : v * numJ + numJ ≤ numR * numJ := by
          have := Nat.mul_le_mul_right numJ (show v + 1 ≤ numR by omega)
          rw [Nat.succ_mul] at this; exact this
        have h2 := csr.lOff_mono_le hJ le_rfl
        have h3 : (sr2nhbCnt μ2 csr.L_VAL (csr.lOff (v * numJ)) (csr.lOff (v * numJ + numJ))
            (y : ℤ) : ℤ) ≤ (lim.space : ℤ) := by exact_mod_cast (by omega)
        omega }
  have key := sr2nhbMain_meets (P := [sr2nhbMainBody, sr2nhbZeroBody, sr2nhbCntBody,
    sr2nhbScBody] ++ R) (dp := dp) (TT := csr.T_TAB) (E_OFF := csr.E_OFF) (E_I := csr.E_I)
    (E_D := csr.E_D) (by simp) (by simp) (by simp) (by simp) hd hsw hQ1 hh2 hQw hsp hHin hyC hLVb
  have hargs : [(numR : ℤ), (numI : ℤ), (numJ : ℤ), ((2 ^ w : ℕ) : ℤ), ((2 ^ s : ℕ) : ℤ)] ++
      sr2stCsrArgs csr ++ [(H : ℤ), (HB : ℤ)] =
      sr2nhbMArgs numR numI numJ (2 ^ w) (2 ^ s) csr.T_TAB csr.E_OFF csr.E_I csr.E_D csr.L_OFF
        csr.L_VAL H HB := by
    simp [sr2stCsrArgs, sr2nhbMArgs]
  rw [hargs, hNh]
  have hN1 : numR * numI * 2 ^ w ≤ numR * numI * 2 ^ w * 2 ^ s :=
    Nat.le_mul_of_pos_right _ (by omega)
  have hR1 : numR ≤ numR * 2 ^ w := Nat.le_mul_of_pos_right _ hQ1
  refine key.mono (by unfold sr2nhbMainSteps; omega) ?_
  rintro r μ' ⟨-, hcell, hfr⟩
  -- the band cell values
  have cell : ∀ (v : Fin numR) (i : Fin numI) (dd r : ℕ), dd < 2 ^ w → r < 2 ^ s →
      μ' (HB + (v.val * numI + i.val) * 2 ^ (w + s) + (dd * 2 ^ s + r)) =
        if r = 0 then (srReqDegHist inst mask v i (dd : ZMod (2 ^ w)) : ℤ)
        else if r = 1 then
          (sr2nhbCntL inst v (((2 ^ w - dd) % 2 ^ w : ℕ) : ZMod (2 ^ w)) : ℤ)
        else 0 := by
    intro v i dd r hdd hr
    have ht := sr2nhb_cell_lt v.isLt i.isLt hdd
    obtain ⟨hdv, hmd⟩ := sr2nhb_cell_div v.isLt i.isLt hdd
    rw [show HB + (v.val * numI + i.val) * 2 ^ (w + s) + (dd * 2 ^ s + r) =
      HB + ((v.val * numI + i.val) * 2 ^ w + dd) * 2 ^ s + r by rw [hQQ]; ring,
      hcell _ ht r hr, hdv, hmd]
    split_ifs with r0 r1
    · have := hH v i (dd : ZMod (2 ^ w))
      rw [ZMod.val_cast_of_lt hdd, Nat.add_assoc] at this
      exact this
    · congr 1
      have hy : (2 ^ w - dd) % 2 ^ w < 2 ^ w := Nat.mod_lt _ (by omega)
      have := sr2nhb_row_cnt csr v (((2 ^ w - dd) % 2 ^ w : ℕ) : ZMod (2 ^ w))
      rw [ZMod.val_cast_of_lt hy] at this
      unfold sr2nhbFull
      exact this
    · rfl
  refine ⟨fun v i x => ?_, fun v i => ?_, fun a ha => hfr a (by omega)⟩
  · have hxv := Nat.div_add_mod' x.val (2 ^ s)
    have hdd : x.val / 2 ^ s < 2 ^ w := by
      rw [Nat.div_lt_iff_lt_mul (by omega), ← hQQ]; exact ZMod.val_lt x
    have hr : x.val % 2 ^ s < 2 ^ s := Nat.mod_lt _ (by omega)
    have hc := cell v i (x.val / 2 ^ s) (x.val % 2 ^ s) hdd hr
    rw [hxv] at hc
    refine sr2nhb_deg_le hs inst mask v i x _ (fun h0 => ?_) (fun h1 => ?_) (fun h0 h1 => ?_)
    · rw [hc, if_pos h0]
    · rw [hc, if_neg (by omega), if_pos h1]
    · rw [hc, if_neg h0, if_neg h1]
  · refine sr2nhb_row_sum hs inst mask v i
      (fun y => μ' (HB + (v.val * numI + i.val) * 2 ^ (w + s) + y)) (fun d hd => ?_)
      (fun d hd => ?_) (fun d hd r hr1 hr2 => ?_)
    · have := cell v i d 0 hd (by omega)
      rw [Nat.add_zero, if_pos rfl] at this; exact this
    · have := cell v i d 1 hd (by omega)
      rw [if_neg (by omega), if_pos rfl] at this; exact this
    · have := cell v i d r hd hr2
      rw [if_neg (by omega), if_neg (by omega)] at this; exact this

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
# S1a-H: exponent bookkeeping of the tiled histogram (`ModSr2StepNodeHistRate`)

Pure real arithmetic. With `j = min(R, A − X, B − G)` and the setup estimate
`F − X − G − 3j/4 + w < F − d` (`Sr2StateInv.setup_costs`), every tile shape
`x ∈ {R, A − X, B − G}` (`x ≥ j`) has exponent
`x (1/4 + ε') + (R + (A − X) + (B − G) − x) + w (1 + ε') ≤ F − d + ε` for
`ε' = min(1/4, ε/3)`.
-/

namespace APSPResearch.Modular.SharedRows

/-- The gap argument. -/
theorem sr2nhr_exp {R A B X G w d ε ε' j x : ℝ} (hX : 0 ≤ X) (hG : 0 ≤ G) (hd : 0 < d)
    (hdw : d < w) (hw : w < 1 / 3) (hj0 : 0 ≤ j) (hjx : j ≤ x)
    (hset : R + A + B - X - G - 3 / 4 * j + w < R + A + B - d)
    (hε : 0 < ε) (he0 : 0 ≤ ε') (he1 : ε' ≤ 1 / 4) (he2 : ε' ≤ ε / 3) :
    x * (1 / 4 + ε') + ((R + (A - X) + (B - G)) - x) + w * (1 + ε') ≤ R + A + B - d + ε := by
  have h1 : x * (1 / 4 + ε') - x ≤ j * (1 / 4 + ε') - j := by nlinarith
  rcases le_or_gt j (3 / 2) with hj | hj
  · have : ε' * (j + w) ≤ ε / 3 * (3 / 2 + 1 / 3) := by
      apply mul_le_mul he2 (by linarith) (by linarith) (by linarith)
    nlinarith
  · have : ε' * (j + w) ≤ 1 / 4 * (j + w) := by
      apply mul_le_mul_of_nonneg_right he1 (by linarith)
    nlinarith

end APSPResearch.Modular.SharedRows

namespace APSPResearch.Modular.SharedRows

/-- One tile-shape term: `u^{1-p} v t q^{1+e} ≤ 36125·N^{x(1-p)+y+z+w(1+e)}`. -/
theorem sr2nhr_term {N x y z w0 u v t qq p e : ℝ} (hN : 1 ≤ N) (hu : 1 ≤ u)
    (hu' : u ≤ 5 * N ^ x) (hv : 1 ≤ v) (hv' : v ≤ 5 * N ^ y) (ht : 1 ≤ t) (ht' : t ≤ 5 * N ^ z)
    (hq : 1 ≤ qq) (hq' : qq ≤ 17 * N ^ w0) (hp0 : 0 ≤ 1 - p) (hp1 : 1 - p ≤ 1) (he : 0 ≤ e)
    (he1 : e ≤ 1) :
    u ^ (1 - p) * v * t * qq ^ (1 + e) ≤ 36125 * N ^ (x * (1 - p) + y + z + w0 * (1 + e)) := by
  have hN0 : 0 < N := by linarith
  have h1 : u ^ (1 - p) ≤ 5 * N ^ (x * (1 - p)) := by
    calc u ^ (1 - p) ≤ (5 * N ^ x) ^ (1 - p) := Real.rpow_le_rpow (by linarith) hu' hp0
      _ = 5 ^ (1 - p) * N ^ (x * (1 - p)) := by
          rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hN0.le]
      _ ≤ 5 * N ^ (x * (1 - p)) := by
          gcongr
          calc (5 : ℝ) ^ (1 - p) ≤ 5 ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) hp1
            _ = 5 := Real.rpow_one 5
  have h2 : qq ^ (1 + e) ≤ 289 * N ^ (w0 * (1 + e)) := by
    calc qq ^ (1 + e) ≤ (17 * N ^ w0) ^ (1 + e) := Real.rpow_le_rpow (by linarith) hq' (by linarith)
      _ = 17 ^ (1 + e) * N ^ (w0 * (1 + e)) := by
          rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hN0.le]
      _ ≤ 289 * N ^ (w0 * (1 + e)) := by
          gcongr
          calc (17 : ℝ) ^ (1 + e) ≤ 17 ^ (2 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
            _ = 289 := by norm_num
  have hu0 : 0 ≤ u ^ (1 - p) := by positivity
  have hq0 : 0 ≤ qq ^ (1 + e) := by positivity
  calc u ^ (1 - p) * v * t * qq ^ (1 + e)
      ≤ (5 * N ^ (x * (1 - p))) * (5 * N ^ y) * (5 * N ^ z) * (289 * N ^ (w0 * (1 + e))) := by
        gcongr
    _ = 36125 * (N ^ (x * (1 - p)) * N ^ y * N ^ z * N ^ (w0 * (1 + e))) := by ring
    _ = 36125 * N ^ (x * (1 - p) + y + z + w0 * (1 + e)) := by
        rw [Real.rpow_add hN0, Real.rpow_add hN0, Real.rpow_add hN0]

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
# Shared-rows 2.8532298: S1b-2a phases, the pending reads in loop order (`ModSr2BandRound2PhaseMath`)

The phase part visits the pending reads by groups `g < nG`, batch indices `k ∈ [goff g, goff (g+1))`
and positions `p` of row `rows k` with `pd p` (the flag test): items `(k, p, goff g, goff (g+1))`,
the list `sr2bppOrd`. The phase edges of an item are `(k, k', p)` for the other `k'` of its group
(`sr2bppEdgesOf`); all of them form `sr2bppL`.

* `sr2bpp_mem_ord`: what an item satisfies; `sr2bpp_mem_ord_of`: every pending read of the batch
  is visited.
* `sr2bpp_ord_nodup`: positions are visited once.
* prefixes of the loop levels (`sr2bpp_pre_*`), lengths.
* `sr2bpp_sum_own`: a sum over the edges owned by `p` is the sum over the other rows of its group.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- A visited item: `(k, p, glo, ghi)`. -/
abbrev Sr2bppIt := ℕ × ℕ × ℕ × ℕ

section
variable {numR nB nG eb : ℕ} (G : Sr2bd2Grp numR nB nG eb)

/-- The row of batch index `k` (`0` off the batch). -/
def Sr2bd2Grp.rowN (k : ℕ) : ℕ := if h : k < nB then (G.rows ⟨k, h⟩).val else 0

/-- Items of batch index `k` with group bounds `lo, hi`. -/
def sr2bppOrdK (eOff : ℕ → ℕ) (pd : ℕ → Bool) (lo hi k : ℕ) : List Sr2bppIt :=
  ((List.range' (eOff (G.rowN k)) (eOff (G.rowN k + 1) - eOff (G.rowN k))).filter pd).map
    fun p => (k, p, lo, hi)

/-- Items of group `g`. -/
def sr2bppOrdG (eOff : ℕ → ℕ) (pd : ℕ → Bool) (g : ℕ) : List Sr2bppIt :=
  (List.range' (G.goff g) (G.goff (g + 1) - G.goff g)).flatMap
    (sr2bppOrdK G eOff pd (G.goff g) (G.goff (g + 1)))

/-- All items, in loop order. -/
def sr2bppOrd (eOff : ℕ → ℕ) (pd : ℕ → Bool) : List Sr2bppIt :=
  (List.range nG).flatMap (sr2bppOrdG G eOff pd)

/-- The phase edges `(a, b, p)` of an item. -/
def sr2bppEdgesOf (x : Sr2bppIt) : List (ℕ × ℕ × ℕ) :=
  ((List.range' x.2.2.1 (x.2.2.2 - x.2.2.1)).filter (fun k' => k' ≠ x.1)).map
    fun k' => (x.1, k', x.2.1)

/-- All phase edges. -/
def sr2bppL (l : List Sr2bppIt) : List (ℕ × ℕ × ℕ) := l.flatMap sr2bppEdgesOf

end

/-! ## Prefixes -/

theorem sr2bpp_range'_prefix (s t n : ℕ) (h : t ≤ n) : List.range' s t <+: List.range' s n := by
  have : List.range' s n = List.range' s t ++ List.range' (s + t) (n - t) := by
    rw [List.range'_append_1]; congr 1; omega
  rw [this]; exact List.prefix_append _ _

theorem sr2bpp_flatMap_prefix {α β : Type*} (f : α → List β) {l l' : List α} (h : l <+: l') :
    l.flatMap f <+: l'.flatMap f := by
  obtain ⟨r, rfl⟩ := h
  rw [List.flatMap_append]; exact List.prefix_append _ _

theorem sr2bpp_range'_succ (s t : ℕ) : List.range' s (t + 1) = List.range' s t ++ [s + t] := by
  rw [List.range'_append_1.symm]; simp

theorem sr2bpp_flatMap_succ {β : Type*} (f : ℕ → List β) (s t : ℕ) :
    (List.range' s (t + 1)).flatMap f = (List.range' s t).flatMap f ++ f (s + t) := by
  rw [sr2bpp_range'_succ, List.flatMap_append]; simp

theorem sr2bpp_filter_map_succ {β : Type*} (pd : ℕ → Bool) (f : ℕ → β) (s t : ℕ) :
    ((List.range' s (t + 1)).filter pd).map f =
      ((List.range' s t).filter pd).map f ++ (if pd (s + t) then [f (s + t)] else []) := by
  rw [sr2bpp_range'_succ, List.filter_append, List.map_append]
  congr 1
  by_cases h : pd (s + t) <;> simp [h]

theorem sr2bpp_filter_map_prefix {β : Type*} (pd : ℕ → Bool) (f : ℕ → β) (s t n : ℕ)
    (h : t ≤ n) :
    ((List.range' s t).filter pd).map f <+: ((List.range' s n).filter pd).map f :=
  ((sr2bpp_range'_prefix s t n h).filter pd).map f

section
variable {numR nB nG eb : ℕ} (G : Sr2bd2Grp numR nB nG eb)

theorem sr2bpp_ord_prefix (eOff : ℕ → ℕ) (pd : ℕ → Bool) (g : ℕ) (hg : g < nG) :
    (List.range g).flatMap (sr2bppOrdG G eOff pd) ++ sr2bppOrdG G eOff pd g <+:
      sr2bppOrd G eOff pd := by
  unfold sr2bppOrd
  have : (List.range g).flatMap (sr2bppOrdG G eOff pd) ++ sr2bppOrdG G eOff pd g =
      (List.range (g + 1)).flatMap (sr2bppOrdG G eOff pd) := by
    rw [List.range_succ, List.flatMap_append]; simp
  rw [this, List.range_eq_range', List.range_eq_range']
  exact sr2bpp_flatMap_prefix _ (sr2bpp_range'_prefix 0 _ _ hg)


end

/-! ## Items -/

section
variable {numR nB nG eb : ℕ} (G : Sr2bd2Grp numR nB nG eb)

theorem sr2bpp_mem_ordK {eOff : ℕ → ℕ} {pd : ℕ → Bool} {lo hi k : ℕ} {x : Sr2bppIt}
    (hx : x ∈ sr2bppOrdK G eOff pd lo hi k) :
    x.1 = k ∧ x.2.2.1 = lo ∧ x.2.2.2 = hi ∧ eOff (G.rowN k) ≤ x.2.1 ∧
      x.2.1 < eOff (G.rowN k + 1) ∧ pd x.2.1 = true := by
  unfold sr2bppOrdK at hx
  simp only [List.mem_map, List.mem_filter, List.mem_range'_1] at hx
  obtain ⟨p, ⟨⟨h1, h2⟩, h3⟩, rfl⟩ := hx
  exact ⟨rfl, rfl, rfl, h1, by dsimp only; omega, h3⟩

theorem sr2bpp_mem_ord {eOff : ℕ → ℕ} {pd : ℕ → Bool} {x : Sr2bppIt}
    (hx : x ∈ sr2bppOrd G eOff pd) :
    x.1 < nB ∧ x.2.2.1 = G.goff (G.gidx x.1) ∧ x.2.2.2 = G.goff (G.gidx x.1 + 1) ∧
      eOff (G.rowN x.1) ≤ x.2.1 ∧ x.2.1 < eOff (G.rowN x.1 + 1) ∧ pd x.2.1 = true := by
  unfold sr2bppOrd sr2bppOrdG at hx
  simp only [List.mem_flatMap, List.mem_range, List.mem_range'_1] at hx
  obtain ⟨g, hg, k, ⟨hk1, hk2⟩, hx⟩ := hx
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := sr2bpp_mem_ordK G hx
  have hk : G.goff g ≤ k ∧ k < G.goff (g + 1) := ⟨hk1, by omega⟩
  have hgi := G.gidx_eq hg hk.1 hk.2
  have hkB : k < nB := by
    have := G.goff_mono' (a := g + 1) (b := nG) (by omega) le_rfl
    rw [G.goff_end] at this; omega
  subst e1
  exact ⟨hkB, by rw [hgi, e2], by rw [hgi, e3], e4, e5, e6⟩

theorem sr2bpp_mem_ord_of {eOff : ℕ → ℕ} {pd : ℕ → Bool} {k p : ℕ} (hk : k < nB)
    (h1 : eOff (G.rowN k) ≤ p) (h2 : p < eOff (G.rowN k + 1)) (h3 : pd p = true) :
    (k, p, G.goff (G.gidx k), G.goff (G.gidx k + 1)) ∈ sr2bppOrd G eOff pd := by
  obtain ⟨s1, s2, s3⟩ := G.gidx_spec hk
  unfold sr2bppOrd sr2bppOrdG
  simp only [List.mem_flatMap, List.mem_range, List.mem_range'_1]
  refine ⟨G.gidx k, s1, k, ⟨s2, by omega⟩, ?_⟩
  unfold sr2bppOrdK
  simp only [List.mem_map, List.mem_filter, List.mem_range'_1]
  exact ⟨p, ⟨⟨h1, by omega⟩, h3⟩, rfl⟩

/-- The length of the items of batch index `k`. -/
theorem sr2bpp_ordK_length_le (eOff : ℕ → ℕ) (pd : ℕ → Bool) (lo hi k : ℕ) :
    (sr2bppOrdK G eOff pd lo hi k).length ≤ eOff (G.rowN k + 1) - eOff (G.rowN k) := by
  unfold sr2bppOrdK
  rw [List.length_map]
  exact (List.length_filter_le _ _).trans (by simp)

theorem sr2bpp_flatMap_len {α β : Type*} (l : List α) (f : α → List β) :
    (l.flatMap f).length = (l.map fun a => (f a).length).sum := by
  induction l with
  | nil => simp
  | cons a t ih => simp [List.flatMap_cons, ih]

theorem sr2bpp_list_sum_range' (s n : ℕ) (f : ℕ → ℕ) :
    ((List.range' s n).map f).sum = ∑ k ∈ Finset.Ico s (s + n), f k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sr2bpp_range'_succ, List.map_append, List.sum_append, ih,
      show s + (n + 1) = s + n + 1 by omega, Finset.sum_Ico_succ_top (by omega)]
    simp

/-- At most `bReads` items. -/
theorem sr2bpp_ord_length_le {numI numJ w : ℕ} {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ}
    (csr : SrListCsr inst μ) (pd : ℕ → Bool) :
    (sr2bppOrd G csr.eOff pd).length ≤ G.bReads csr := by
  rw [sr2bd2_bReads_eq csr G]
  unfold sr2bppOrd
  rw [sr2bpp_flatMap_len, List.range_eq_range', sr2bpp_list_sum_range']
  simp only [Nat.zero_add, ← Finset.range_eq_Ico]
  refine Finset.sum_le_sum fun g hg => ?_
  unfold sr2bppOrdG
  rw [sr2bpp_flatMap_len, sr2bpp_list_sum_range']
  have hle : G.goff g ≤ G.goff (g + 1) := G.goff_mono g (Finset.mem_range.1 hg)
  rw [show G.goff g + (G.goff (g + 1) - G.goff g) = G.goff (g + 1) by omega]
  refine Finset.sum_le_sum fun k hk => ?_
  refine (sr2bpp_ordK_length_le G _ _ _ _ _).trans (le_of_eq ?_)
  have hkB : k < nB := by
    have := G.goff_mono' (a := g + 1) (b := nG) (by have := Finset.mem_range.1 hg; omega) le_rfl
    rw [G.goff_end] at this; have := Finset.mem_Ico.1 hk; omega
  simp [Sr2bd2Grp.rowN, hkB]

end

/-! ## Distinct positions -/

section
variable {numR nB nG eb : ℕ} (G : Sr2bd2Grp numR nB nG eb)

theorem sr2bpp_ord_eq (eOff : ℕ → ℕ) (pd : ℕ → Bool) :
    sr2bppOrd G eOff pd = (List.range nB).flatMap fun k =>
      sr2bppOrdK G eOff pd (G.goff (G.gidx k)) (G.goff (G.gidx k + 1)) k := by
  have key : ∀ n ≤ nG, (List.range n).flatMap (sr2bppOrdG G eOff pd) =
      (List.range (G.goff n)).flatMap fun k =>
        sr2bppOrdK G eOff pd (G.goff (G.gidx k)) (G.goff (G.gidx k + 1)) k := by
    intro n hn
    induction n with
    | zero => simp [G.goff_zero]
    | succ n ih =>
      have hle := G.goff_mono n (by omega)
      rw [List.range_succ, List.flatMap_append, ih (by omega), List.flatMap_singleton,
        List.range_eq_range', List.range_eq_range',
        show G.goff (n + 1) = G.goff n + (G.goff (n + 1) - G.goff n) by omega,
        ← List.range'_append_1, List.flatMap_append]
      simp only [Nat.zero_add]
      congr 1
      unfold sr2bppOrdG
      refine List.flatMap_congr fun k hk => ?_
      rw [List.mem_range'_1] at hk
      have := G.gidx_eq (g := n) (k := k) (by omega) hk.1 (by omega)
      rw [this]
  unfold sr2bppOrd
  rw [key nG le_rfl, G.goff_end]

theorem sr2bpp_ord_nodup {eOff : ℕ → ℕ} (pd : ℕ → Bool)
    (hmono : ∀ a b, a ≤ b → b ≤ numR → eOff a ≤ eOff b) :
    ((sr2bppOrd G eOff pd).map fun x => x.2.1).Nodup := by
  rw [sr2bpp_ord_eq, List.map_flatMap]
  refine List.nodup_flatMap.2 ⟨fun k hk => ?_, ?_⟩
  · unfold sr2bppOrdK
    rw [List.map_map]
    exact ((List.nodup_range').filter _).map (fun a b h => by simpa using h)
  · refine (List.pairwise_lt_range (n := nB)).imp_of_mem fun {k k'} hk hk' hlt => ?_
    rw [List.mem_range] at hk hk'
    rw [Function.onFun, List.disjoint_left]
    intro q h1 h2
    unfold sr2bppOrdK at h1 h2
    simp only [List.map_map, List.mem_map, List.mem_filter, List.mem_range'_1,
      Function.comp] at h1 h2
    obtain ⟨p1, ⟨⟨a1, a2⟩, _⟩, rfl⟩ := h1
    obtain ⟨p2, ⟨⟨b1, b2⟩, _⟩, e⟩ := h2
    have hne : G.rows ⟨k, hk⟩ ≠ G.rows ⟨k', hk'⟩ := fun h => by
      have := congrArg Fin.val (G.rows_inj h); simp at this; omega
    simp only [Sr2bd2Grp.rowN, hk, hk', dif_pos] at a1 a2 b1 b2
    have hr := Fin.val_ne_of_ne hne
    rcases Nat.lt_or_gt_of_ne hr with h | h
    · have := hmono _ _ (show (G.rows ⟨k, hk⟩).val + 1 ≤ (G.rows ⟨k', hk'⟩).val by omega)
        (G.rows ⟨k', hk'⟩).2.le
      omega
    · have := hmono _ _ (show (G.rows ⟨k', hk'⟩).val + 1 ≤ (G.rows ⟨k, hk⟩).val by omega)
        (G.rows ⟨k, hk⟩).2.le
      omega

end

/-! ## Edges -/

theorem sr2bpp_mem_edgesOf {x : Sr2bppIt} {y : ℕ × ℕ × ℕ} (hy : y ∈ sr2bppEdgesOf x) :
    y.1 = x.1 ∧ x.2.2.1 ≤ y.2.1 ∧ y.2.1 < x.2.2.2 ∧ y.2.1 ≠ x.1 ∧ y.2.2 = x.2.1 := by
  unfold sr2bppEdgesOf at hy
  simp only [List.mem_map, List.mem_filter, List.mem_range'_1, decide_eq_true_eq] at hy
  obtain ⟨k', ⟨⟨h1, h2⟩, h3⟩, rfl⟩ := hy
  exact ⟨rfl, h1, by dsimp only; omega, h3, rfl⟩

theorem sr2bpp_edgesOf_length (x : Sr2bppIt) :
    (sr2bppEdgesOf x).length ≤ x.2.2.2 - x.2.2.1 := by
  unfold sr2bppEdgesOf
  rw [List.length_map]
  exact (List.length_filter_le _ _).trans (by simp)

/-- A sum over a list with a filter, as a sum over the indices. -/
theorem sr2bpp_sum_filter {α : Type*} (L : List α) (P : α → Prop) [DecidablePred P]
    (h : α → ℕ) : (L.map fun a => if P a then h a else 0).sum = ((L.filter P).map h).sum := by
  induction L with
  | nil => simp
  | cons a t ih => by_cases hp : P a <;> simp [List.filter_cons, hp, ih]

theorem sr2bpp_sum_idx {α : Type*} (L : List α) (P : α → Prop) [DecidablePred P] (h : α → ℕ) :
    ∑ i : Fin L.length, (if P L[i] then h L[i] else 0) = ((L.filter P).map h).sum := by
  rw [← sr2bpp_sum_filter, ← List.sum_ofFn]
  congr 1
  conv_rhs => rw [← List.ofFn_getElem (xs := L)]
  rw [List.map_ofFn]; rfl

/-- The edges of all items owned by position `p`, when `p` is the position of exactly the item
`x`. -/
theorem sr2bpp_filter_L (l : List Sr2bppIt) (hnd : (l.map fun x => x.2.1).Nodup) {x : Sr2bppIt}
    (hx : x ∈ l) :
    (sr2bppL l).filter (fun y => y.2.2 = x.2.1) = sr2bppEdgesOf x := by
  induction l with
  | nil => simp at hx
  | cons a t ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
    unfold sr2bppL at ih ⊢
    rw [List.flatMap_cons, List.filter_append]
    have hall : ∀ z : Sr2bppIt, ∀ y ∈ sr2bppEdgesOf z, y.2.2 = z.2.1 := fun z y hy =>
      (sr2bpp_mem_edgesOf hy).2.2.2.2
    rcases List.mem_cons.1 hx with rfl | hxt
    · have h1 : (sr2bppEdgesOf x).filter (fun y => y.2.2 = x.2.1) = sr2bppEdgesOf x :=
        List.filter_eq_self.2 fun y hy => by simp [hall x y hy]
      have h2 : (t.flatMap sr2bppEdgesOf).filter (fun y => y.2.2 = x.2.1) = [] := by
        rw [List.filter_eq_nil_iff]
        intro y hy
        obtain ⟨z, hz, hyz⟩ := List.mem_flatMap.1 hy
        rw [hall z y hyz]
        simp only [decide_eq_true_eq]
        exact fun h => hnd.1 ⟨z, hz, h⟩
      rw [h1, h2, List.append_nil]
    · have h1 : (sr2bppEdgesOf a).filter (fun y => y.2.2 = x.2.1) = [] := by
        rw [List.filter_eq_nil_iff]
        intro y hy
        rw [hall a y hy]
        simp only [decide_eq_true_eq]
        exact fun h => hnd.1 ⟨x, hxt, h.symm⟩
      rw [h1, List.nil_append, ih hnd.2 hxt]

/-- The sum of `h` over the edges of an item: a sum over the other rows of its group. -/
theorem sr2bpp_sum_edgesOf (x : Sr2bppIt) (h : ℕ × ℕ × ℕ → ℕ) :
    ((sr2bppEdgesOf x).map h).sum =
      ∑ k' ∈ (Finset.Ico x.2.2.1 x.2.2.2).filter (fun k' => k' ≠ x.1), h (x.1, k', x.2.1) := by
  unfold sr2bppEdgesOf
  rw [List.map_map]
  have hnd : ((List.range' x.2.2.1 (x.2.2.2 - x.2.2.1)).filter (fun k' => k' ≠ x.1)).Nodup :=
    (List.nodup_range').filter _
  rw [← List.sum_toFinset _ hnd]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext k'
  simp only [List.mem_toFinset, List.mem_filter, List.mem_range'_1, Finset.mem_filter,
    Finset.mem_Ico, decide_eq_true_eq]
  omega

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Shared-rows 2.8532298: S1b-2 math, greedy phases register at least half (`ModSr2BandGreedy`)

Each phase edge belongs to one pending request (`own e ∈ U`). A request's interference under the
greedy phases is the sum of its edge costs, and its table mass is the sum of its full cost tables.
`greedyPhase_bound` (`Q · phaseObj ≤ phaseTableSum`) and `sr2bd_markov` give: at most half of the
pending requests have `2Θ < Q · interference` when every table mass is `≤ Θ`.
-/

namespace APSPResearch.Modular.SharedRows

/-- Interference of request `p` under phases `ξ`: the sum of its edge costs. -/
def sr2bdInterf {V Q E : ℕ} {ι : Type*} (edges : Fin E → PhaseEdge V Q) (own : Fin E → ι)
    [DecidableEq ι] (ξ : Fin V → Fin Q) (p : ι) : ℕ :=
  ∑ e ∈ Finset.univ.filter (fun e => own e = p), (edges e).cost (ξ (edges e).a - ξ (edges e).b)

/-- Table mass of request `p`: the sum of its full edge cost tables. -/
def sr2bdTabMass {V Q E : ℕ} {ι : Type*} (edges : Fin E → PhaseEdge V Q) (own : Fin E → ι)
    [DecidableEq ι] (p : ι) : ℕ :=
  ∑ e ∈ Finset.univ.filter (fun e => own e = p), ∑ d : Fin Q, (edges e).cost d

/-- **Greedy registration.** With every edge owned by a pending request and every table mass
`≤ Θ`, at most half of the pending requests have `2Θ < Q · interference` under `greedyPhase`. -/
theorem sr2bd_greedy_half {V Q E : ℕ} [NeZero Q] {ι : Type*} [DecidableEq ι]
    (edges : Fin E → PhaseEdge V Q) (own : Fin E → ι) (U : Finset ι) (hown : ∀ e, own e ∈ U)
    {Θ : ℕ} (hm : ∀ p ∈ U, sr2bdTabMass edges own p ≤ Θ) :
    2 * (U.filter fun p => 2 * Θ < Q * sr2bdInterf edges own (greedyPhase edges) p).card ≤
      U.card := by
  refine sr2bd_markov U Q Θ (sr2bdInterf edges own (greedyPhase edges)) (sr2bdTabMass edges own)
    ?_ hm
  have hfib : ∀ f : Fin E → ℕ, ∑ p ∈ U, ∑ e ∈ Finset.univ.filter (fun e => own e = p), f e =
      ∑ e, f e := fun f =>
    Finset.sum_fiberwise_of_maps_to (g := own) (fun e _ => hown e) f
  have h1 : ∑ p ∈ U, Q * sr2bdInterf edges own (greedyPhase edges) p =
      Q * phaseObj edges (greedyPhase edges) := by
    rw [← Finset.mul_sum]; unfold sr2bdInterf phaseObj; rw [hfib]
  have h2 : ∑ p ∈ U, sr2bdTabMass edges own p = phaseTableSum edges := by
    unfold sr2bdTabMass phaseTableSum; rw [hfib]
  rw [h1, h2]
  exact greedyPhase_bound edges

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
Prefix `sr2laktr`. `sr2lakas_TR` (ModSr2LayAffineKindAsmStubs) at the concrete estimator
`(sr2laktrDn, sr2laktrT L n)` (ModSr2LayAffineKindRecipeTRDef) splits into

`sr2lakas_TR_done` (ModSr2LayAffineKindRecipeTRDone) assembles them.
-/

namespace APSPResearch.Modular.SharedRows

set_option linter.unusedVariables false in
def sr2laktr_math.stmt (S : Sr2NodeSpec) (L : Sr2LaySpec) (hk : L.kind = .affine)
    (hL : Sr2LaySpecOK S L) (hset : Sr2StepSetup S L) {m : ℕ} (har : Sr2Arity S m)
    (hlam : Sr2LamImpl S L m) (hbd : Sr2DomBd S) (_ :
    ∃ n0, ∀ n ≥ n0, Sr2lakBig L n → Sr2lakaTObl S L n sr2laktrDn (sr2laktrT L n)) :
    Prop := True

set_option linter.unusedVariables false in
def sr2lakd_ram.stmt (S : Sr2NodeSpec) (L : Sr2LaySpec) (hk : L.kind = .affine)
    (hL : Sr2LaySpecOK S L) (hset : Sr2StepSetup S L) {m : ℕ} (har : Sr2Arity S m)
    (hF : Sr2StepFBound S)
    (hlam : Sr2LamImpl S L m) (hbd : Sr2DomBd S) (_ :
    ∃ n0, ∀ n ≥ n0, Sr2lakBig L n →
      Nonempty (Sr2lakRam S L n (sr2lagGeoMap (sr2laktrRc S L n)) (sr2lakKη L n)
        (sr2lakEmax L))) :
    Prop := True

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
# W16(a) affine kind: the class bounds `Bq_p` exist (`ModSr2LayAffineKindRecipeTRBq`)

Prefix `sr2laktrb`. For `5 ≤ bw σ`, `0 ≤ η ≤ ηmax`, `1 ≤ N` and `dom`, the specification
`Sr2laktrBqP L n η N es p` (ModSr2LayAffineKindRecipeTRDef) is satisfiable for `p < 2`
(`sr2laktrb_exists`), so `sr2laktrBq` meets it (`sr2laktrb_spec`). The raw bounds are the
α-free forms of `sr2lbq_hBq0/1` (ModSr2LayAffineKindTestsBqFin).
-/

namespace APSPResearch.Modular.SharedRows

open Finset

theorem sr2laktrb_U_of {L : Sr2LaySpec} (p : ℕ) {k : ℕ} {a : Sr2Affine} {pw : ℚ × ℚ}
    (h : sr2lbqAff L k = some (a, pw)) : sr2laktrU L p k = if p = 0 then pw.1 else pw.2 := by
  unfold sr2laktrU; rw [h]

section Raw

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .affine) (hL : Sr2LaySpecOK S L)
  (n : ℕ) (hbig : 5 ≤ (sr2lakBw L n : ℚ) * sr2LSlack) {η : ℚ} (hη : 0 ≤ η)
  (hηm : η ≤ sr2lakEmax L)

include hk hL hbig hη hηm in
/-- Raw main-class bound (α-free `sr2lbq_hBq0`). -/
theorem sr2laktrb_raw0 {N : ℕ} (hN : 1 ≤ N) {es : List ℕ} (hdom : S.dom (es.map (srExchRate N))) :
    ∃ Bq : ℚ, 0 ≤ Bq ∧ (∀ ls lt, sr2laktrSec L n η N es 0 ls lt ≤ (Bq : ℝ)) ∧
      (Bq : ℝ) ≤ sr2laktrUb L n η N es 0 := by
  set lay := sr2lakLay L n η N es
  set u := sr2laktrU L 0
  set C : ℕ → ℚ := fun _ => (sr2laktrCm : ℚ)
  have hC0 : ∀ β, 0 ≤ C β := fun _ => by positivity
  have hCm : ∀ β, C β ≤ sr2laktrCm := fun _ => le_rfl
  have hbw := sr2lbq_bw_pos hbig
  have hu' : ∀ k a pw, sr2lbqAff L k = some (a, pw) → u k = pw.1 := fun k a pw h => by
    simp [u, sr2laktrb_U_of 0 h]
  have hY : ∀ β j, 0 < sr2lbqYty L 0 (lay.blkTy β) j := fun β j => sr2lbq_Ypos hk hL 0 _ j
  have hP := sr2lbq_blocks_pow hk hL n sr2laktrCm 0 hbw hη hηm hN hdom
  set R := (2 : ℝ) ^ ((sr2lbqDc (sr2lbqK L n sr2laktrCm) (fun j => sr2lbqG L 0 j.val)
    (sr2lakBw L n) : ℚ) : ℝ) * (N : ℝ) ^ (((-(L.mix (es.map (srExchRate N))
      fun j => sr2lbqG L 0 j.val) + sr2lbqEe (sr2lbqK L n sr2laktrCm) (fun j => sr2lbqG L 0 j.val)
        (sr2lakBw L n) (η / sr2lnksDel L) : ℚ)) : ℝ) with hR
  have hR0 : 0 < R := by
    have : (0 : ℝ) < N := by exact_mod_cast hN
    positivity
  have hQ : ∀ (Q : ℕ → ℝ), (∀ β, 0 ≤ Q β) → (∀ β < lay.nB, Q β ≤
      (sr2lbqKn L n sr2laktrCm (lay.blkTy β) : ℝ) *
        sr2lbqE (sr2lakBw L n) (sr2lbqG L 0 (lay.blkTy β))) →
      ∏ β ∈ range lay.nB, Q β ≤ R := fun Q h0 h1 =>
    (prod_le_prod (fun β _ => h0 β) (fun β hβ => h1 β (mem_range.1 hβ))).trans hP
  obtain ⟨q, hq0, hq1, hq2⟩ := sr2lbq_rat (B := 2 * R) (R := 2 * R) (by linarith) le_rfl
  refine ⟨q, hq0, fun ls lt => ?_, ?_⟩
  · show sr2laktrSec L n η N es 0 ls lt ≤ _
    unfold sr2laktrSec
    simp only [↓reduceIte]
    refine le_trans (sr2lbq_main_cmb u _ hY C hC0 _ _ rfl rfl ls lt) (le_trans ?_ hq1)
    have h1 := hQ _ (sr2lbqQ1_nonneg lay _ _ C _ _ hY hC0)
      (sr2lbq_blkQ1 hk hL n η N es hbig u hu' C sr2laktrCm hC0 hCm)
    have h2 := hQ _ (sr2lbqQ2_nonneg lay _ _ C _ _ hY hC0)
      (sr2lbq_blkQ2 hk hL n η N es hbig u hu' C sr2laktrCm hC0 hCm)
    exact (add_le_add h1 h2).trans (le_of_eq (two_mul R).symm)
  · calc (q : ℝ) ≤ 2 * (2 * R) := hq2
      _ = _ := by
        unfold sr2laktrUb sr2laktrG
        simp only [↓reduceIte]; rw [← sr2lbq_lcPow, hR]; ring

include hk hL hbig hη hηm in
/-- Raw pure-class bound (α-free `sr2lbq_hBq1`). -/
theorem sr2laktrb_raw1 {N : ℕ} (hN : 1 ≤ N) {es : List ℕ} (hdom : S.dom (es.map (srExchRate N))) :
    ∃ Bq : ℚ, 0 ≤ Bq ∧ (∀ ls lt, sr2laktrSec L n η N es 1 ls lt ≤ (Bq : ℝ)) ∧
      (Bq : ℝ) ≤ sr2laktrUb L n η N es 1 := by
  set lay := sr2lakLay L n η N es
  set v := sr2laktrU L 1
  set C : ℕ → ℚ := fun _ => (sr2laktrCm : ℚ)
  have hC0 : ∀ β, 0 ≤ C β := fun _ => by positivity
  have hCm : ∀ β, C β ≤ sr2laktrCm := fun _ => le_rfl
  have hbw := sr2lbq_bw_pos hbig
  have hv' : ∀ k a pw, sr2lbqAff L k = some (a, pw) → v k = pw.2 := fun k a pw h => by
    simp [v, sr2laktrb_U_of 1 h]
  have hY : ∀ β j, 0 < sr2lbqYty L 1 (lay.blkTy β) j := fun β j => sr2lbq_Ypos hk hL 1 _ j
  have hP := sr2lbq_blocks_pow hk hL n sr2laktrCm 1 hbw hη hηm hN hdom
  set R := (2 : ℝ) ^ ((sr2lbqDc (sr2lbqK L n sr2laktrCm) (fun j => sr2lbqG L 1 j.val)
    (sr2lakBw L n) : ℚ) : ℝ) * (N : ℝ) ^ (((-(L.mix (es.map (srExchRate N))
      fun j => sr2lbqG L 1 j.val) + sr2lbqEe (sr2lbqK L n sr2laktrCm) (fun j => sr2lbqG L 1 j.val)
        (sr2lakBw L n) (η / sr2lnksDel L) : ℚ)) : ℝ) with hR
  have hR0 : 0 < R := by
    have : (0 : ℝ) < N := by exact_mod_cast hN
    positivity
  obtain ⟨q, hq0, hq1, hq2⟩ := sr2lbq_rat (B := R) hR0 le_rfl
  refine ⟨q, hq0, fun ls lt => ?_, ?_⟩
  · show sr2laktrSec L n η N es 1 ls lt ≤ _
    unfold sr2laktrSec
    simp only [one_ne_zero, ↓reduceIte]
    refine le_trans (sr2lbq_pure_cmb v _ hY C hC0 _ rfl ls lt) (le_trans ?_ hq1)
    exact (prod_le_prod (fun β _ => sr2lbqQ3_nonneg lay _ _ C _ hY hC0 β)
      (fun β hβ => sr2lbq_blkQ3 hk hL n η N es hbig v hv' C sr2laktrCm hC0 hCm β
        (mem_range.1 hβ))).trans hP
  · calc (q : ℝ) ≤ 2 * R := hq2
      _ = _ := by
        unfold sr2laktrUb sr2laktrG
        simp only [one_ne_zero, ↓reduceIte]; rw [← sr2lbq_lcPow, hR]; ring

end Raw


/-! ## The dyadic rounding -/

/-- `N^x ≤ 2^{z(x)} ≤ 2 · 2^{|x|} N^x` for the dyadic exponent `z = sr2laktrZ x N`. -/
theorem sr2laktrb_pow {N : ℕ} (hN : 1 ≤ N) (x : ℚ) :
    (N : ℝ) ^ ((x : ℚ) : ℝ) ≤ (2 : ℝ) ^ ((sr2laktrZ x N : ℤ) : ℝ) ∧
      (2 : ℝ) ^ ((sr2laktrZ x N : ℤ) : ℝ) ≤
        2 * (2 : ℝ) ^ ((|x| : ℚ) : ℝ) * (N : ℝ) ^ ((x : ℚ) : ℝ) := by
  have hN0 : N ≠ 0 := by omega
  have hNp : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN0
  set ℓ := Real.logb 2 (N : ℝ) with hℓ
  have h1 : ((2 ^ Nat.log2 N : ℕ) : ℝ) ≤ N := by exact_mod_cast Nat.log2_self_le hN0
  have h2 : (N : ℝ) < ((2 ^ (Nat.log2 N + 1) : ℕ) : ℝ) := by exact_mod_cast Nat.lt_log2_self
  have hl1 : ((Nat.log2 N : ℕ) : ℝ) ≤ ℓ := by
    rw [hℓ, Real.le_logb_iff_rpow_le (by norm_num) hNp, Real.rpow_natCast]
    push_cast at h1; exact h1
  have hl2 : ℓ < ((Nat.log2 N : ℕ) : ℝ) + 1 := by
    rw [hℓ, Real.logb_lt_iff_lt_rpow (by norm_num) hNp]
    have : ((Nat.log2 N : ℕ) : ℝ) + 1 = ((Nat.log2 N + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [this, Real.rpow_natCast]
    push_cast at h2; exact h2
  have eN : (N : ℝ) ^ ((x : ℚ) : ℝ) = (2 : ℝ) ^ (ℓ * (x : ℝ)) := by
    rw [Real.rpow_mul (by norm_num), hℓ, Real.rpow_logb (by norm_num) (by norm_num) hNp]
  set L2 : ℝ := ((Nat.log2 N : ℕ) : ℝ) with hL2
  have hL20 : (0 : ℝ) ≤ L2 := by positivity
  -- the exponent bracket `x ℓ ≤ z ≤ x ℓ + |x| + 1`
  have hz : ℓ * (x : ℝ) ≤ ((sr2laktrZ x N : ℤ) : ℝ) ∧
      ((sr2laktrZ x N : ℤ) : ℝ) ≤ ℓ * (x : ℝ) + |(x : ℝ)| + 1 := by
    unfold sr2laktrZ
    rcases le_or_gt 0 x with hx | hx
    · have hf : ⌊-x * (Nat.log2 N : ℚ)⌋₊ = 0 :=
        Nat.floor_eq_zero.2 (lt_of_le_of_lt (by nlinarith [(Nat.cast_nonneg (Nat.log2 N) : (0:ℚ) ≤ _)])
          zero_lt_one)
      have hpos : 0 ≤ x * ((Nat.log2 N : ℚ) + 1) := by positivity
      have hc1 := Nat.le_ceil (x * ((Nat.log2 N : ℚ) + 1))
      have hc2 := Nat.ceil_lt_add_one hpos
      rw [hf]
      have hc1' : ((x : ℝ) * (L2 + 1)) ≤ ((⌈x * ((Nat.log2 N : ℚ) + 1)⌉₊ : ℕ) : ℝ) := by
        rw [hL2]; exact_mod_cast hc1
      have hc2' : ((⌈x * ((Nat.log2 N : ℚ) + 1)⌉₊ : ℕ) : ℝ) < (x : ℝ) * (L2 + 1) + 1 := by
        rw [hL2]; exact_mod_cast hc2
      have hx' : (0 : ℝ) ≤ x := by exact_mod_cast hx
      rw [abs_of_nonneg hx']
      push_cast
      constructor <;> nlinarith
    · have hc : ⌈x * ((Nat.log2 N : ℚ) + 1)⌉₊ = 0 :=
        Nat.ceil_eq_zero.2 (by nlinarith [(Nat.cast_nonneg (Nat.log2 N) : (0:ℚ) ≤ _)])
      have hnn : 0 ≤ -x * (Nat.log2 N : ℚ) := by
        have : (0 : ℚ) ≤ (Nat.log2 N : ℚ) := Nat.cast_nonneg _
        nlinarith
      have hf1 := Nat.floor_le hnn
      have hf2 := Nat.lt_floor_add_one (-x * (Nat.log2 N : ℚ))
      rw [hc]
      have hf1' : ((⌊-x * (Nat.log2 N : ℚ)⌋₊ : ℕ) : ℝ) ≤ -(x : ℝ) * L2 := by
        rw [hL2]; exact_mod_cast hf1
      have hf2' : -(x : ℝ) * L2 < ((⌊-x * (Nat.log2 N : ℚ)⌋₊ : ℕ) : ℝ) + 1 := by
        rw [hL2]; exact_mod_cast hf2
      have hx' : (x : ℝ) < 0 := by exact_mod_cast hx
      rw [abs_of_neg hx']
      push_cast
      constructor <;> nlinarith
  rw [eN]
  constructor
  · exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hz.1
  · have e2 : 2 * (2 : ℝ) ^ ((|x| : ℚ) : ℝ) * (2 : ℝ) ^ (ℓ * (x : ℝ)) =
        (2 : ℝ) ^ (ℓ * (x : ℝ) + |(x : ℝ)| + 1) := by
      rw [Real.rpow_add (by norm_num), Real.rpow_add (by norm_num), Real.rpow_one]
      push_cast; ring
    rw [e2]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hz.2

theorem sr2laktrb_Dc_nonneg (L : Sr2LaySpec) (n p : ℕ) :
    0 ≤ sr2lbqDc (sr2lbqK L n sr2laktrCm) (sr2laktrG L p) (sr2lakBw L n) := by
  unfold sr2lbqDc
  have h1 : 0 ≤ ∑ j, ((sr2lakBw L n : ℚ) * |sr2laktrG L p j| + (sr2lbqK L n sr2laktrCm j : ℚ)) :=
    Finset.sum_nonneg fun j _ => by positivity
  have h2 : 0 ≤ ∑ j, |sr2laktrG L p j| := Finset.sum_nonneg fun j _ => abs_nonneg _
  have h3 : 0 ≤ 4 * (∑ j, (sr2lbqK L n sr2laktrCm j : ℚ)) / (sr2lakBw L n : ℚ) :=
    div_nonneg (mul_nonneg (by norm_num) (Finset.sum_nonneg fun j _ => by positivity)) (by positivity)
  linarith

/-- `U_p ≤ Bq_p ≤ 4 · 4^{|x_p|} U_p`. -/
theorem sr2laktrb_Bq_Ub (L : Sr2LaySpec) (n : ℕ) (η : ℚ) {N : ℕ} (hN : 1 ≤ N) (es : List ℕ)
    (p : ℕ) :
    sr2laktrUb L n η N es p ≤ (sr2laktrBq L n η N es p : ℝ) ∧
      (sr2laktrBq L n η N es p : ℝ) ≤
        4 * (4 : ℝ) ^ ((|sr2laktrX L n η N es p| : ℚ) : ℝ) * sr2laktrUb L n η N es p := by
  set x := sr2laktrX L n η N es p with hx
  set Dc := sr2lbqDc (sr2lbqK L n sr2laktrCm) (sr2laktrG L p) (sr2lakBw L n) with hDc
  set c : ℝ := if p = 0 then 4 else 2 with hc
  have hc0 : 0 < c := by simp only [hc]; split_ifs <;> norm_num
  have hDc0 : 0 ≤ Dc := sr2laktrb_Dc_nonneg L n p
  obtain ⟨hP1, hP2⟩ := sr2laktrb_pow hN x
  set z : ℤ := sr2laktrZ x N with hz
  have hNx : (0 : ℝ) < (N : ℝ) ^ ((x : ℚ) : ℝ) := by
    have : (0 : ℝ) < N := by exact_mod_cast hN
    positivity
  have eUb : sr2laktrUb L n η N es p = c * (2 : ℝ) ^ ((Dc : ℚ) : ℝ) * (N : ℝ) ^ ((x : ℚ) : ℝ) := by
    unfold sr2laktrUb sr2lcPow
    rw [pow_zero, mul_one]
    simp only [hc, hDc, hx, sr2laktrX]
  have eBq : (sr2laktrBq L n η N es p : ℝ) =
      c * (2 : ℝ) ^ ((⌈Dc⌉₊ : ℕ) : ℝ) * (2 : ℝ) ^ ((z : ℤ) : ℝ) := by
    unfold sr2laktrBq
    rw [Real.rpow_natCast, Real.rpow_intCast]
    simp only [hc, ← hx, ← hDc, ← hz]
    all_goals (split_ifs <;> push_cast <;> ring)
  have hD1 : (2 : ℝ) ^ ((Dc : ℚ) : ℝ) ≤ (2 : ℝ) ^ ((⌈Dc⌉₊ : ℕ) : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by exact_mod_cast Nat.le_ceil Dc)
  have hD2 : (2 : ℝ) ^ ((⌈Dc⌉₊ : ℕ) : ℝ) ≤ 2 * (2 : ℝ) ^ ((Dc : ℚ) : ℝ) := by
    have h := Nat.ceil_lt_add_one hDc0
    have : ((⌈Dc⌉₊ : ℕ) : ℝ) ≤ ((Dc : ℚ) : ℝ) + 1 := by exact_mod_cast h.le
    calc (2 : ℝ) ^ ((⌈Dc⌉₊ : ℕ) : ℝ) ≤ (2 : ℝ) ^ (((Dc : ℚ) : ℝ) + 1) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) this
      _ = _ := by rw [Real.rpow_add (by norm_num), Real.rpow_one]; ring
  have h24 : (2 : ℝ) ^ ((|x| : ℚ) : ℝ) ≤ (4 : ℝ) ^ ((|x| : ℚ) : ℝ) :=
    Real.rpow_le_rpow (by norm_num) (by norm_num) (by exact_mod_cast abs_nonneg x)
  have p1 : (0 : ℝ) < (2 : ℝ) ^ ((Dc : ℚ) : ℝ) := by positivity
  have p3 : (0 : ℝ) < (4 : ℝ) ^ ((|x| : ℚ) : ℝ) := by positivity
  have p4 : (0 : ℝ) < (2 : ℝ) ^ ((|x| : ℚ) : ℝ) := by positivity
  rw [eUb, eBq]
  constructor
  · calc c * (2 : ℝ) ^ ((Dc : ℚ) : ℝ) * (N : ℝ) ^ ((x : ℚ) : ℝ)
        ≤ c * (2 : ℝ) ^ ((⌈Dc⌉₊ : ℕ) : ℝ) * (2 : ℝ) ^ ((z : ℤ) : ℝ) := by
          gcongr
      _ ≤ _ := le_rfl
  · calc c * (2 : ℝ) ^ ((⌈Dc⌉₊ : ℕ) : ℝ) * (2 : ℝ) ^ ((z : ℤ) : ℝ)
        ≤ c * (2 * (2 : ℝ) ^ ((Dc : ℚ) : ℝ)) *
            (2 * (2 : ℝ) ^ ((|x| : ℚ) : ℝ) * (N : ℝ) ^ ((x : ℚ) : ℝ)) := by
          gcongr
      _ ≤ c * (2 * (2 : ℝ) ^ ((Dc : ℚ) : ℝ)) *
            (2 * (4 : ℝ) ^ ((|x| : ℚ) : ℝ) * (N : ℝ) ^ ((x : ℚ) : ℝ)) := by
          gcongr
      _ = _ := by ring

theorem sr2laktrb_Bq_pos (L : Sr2LaySpec) (n : ℕ) (η : ℚ) (N : ℕ) (es : List ℕ) (p : ℕ) :
    0 < sr2laktrBq L n η N es p := by
  unfold sr2laktrBq
  have : (0 : ℚ) < if p = 0 then 4 else 2 := by split_ifs <;> norm_num
  positivity

section Spec

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .affine) (hL : Sr2LaySpecOK S L)
  (n : ℕ) (hbig : 5 ≤ (sr2lakBw L n : ℚ) * sr2LSlack) {η : ℚ} (hη : 0 ≤ η)
  (hηm : η ≤ sr2lakEmax L)

include hk hL hbig hη hηm in
/-- **The class bounds meet their specification.** -/
theorem sr2laktrb_spec {N : ℕ} (hN : 1 ≤ N) {es : List ℕ}
    (hdom : S.dom (es.map (srExchRate N))) {p : ℕ} (hp : p < 2) :
    Sr2laktrBqP L n η N es p (sr2laktrBq L n η N es p) := by
  obtain ⟨q, -, hq1, hq2⟩ : ∃ Bq : ℚ, 0 ≤ Bq ∧
      (∀ ls lt, sr2laktrSec L n η N es p ls lt ≤ (Bq : ℝ)) ∧
      (Bq : ℝ) ≤ sr2laktrUb L n η N es p := by
    interval_cases p
    · exact sr2laktrb_raw0 hk hL n hbig hη hηm hN hdom
    · exact sr2laktrb_raw1 hk hL n hbig hη hηm hN hdom
  obtain ⟨h1, h2⟩ := sr2laktrb_Bq_Ub L n η hN es p
  exact ⟨sr2laktrb_Bq_pos L n η N es p, fun ls lt => (hq1 ls lt).trans (hq2.trans h1), h1, h2⟩

end Spec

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
# W16(a) affine kind: the local tables pass the selection tests (`ModSr2LayAffineKindRecipeTRCs`)

Prefix `sr2laktrc`. For every block `β < nB` of the recipe layout (affine record `(a, pw)` of
type `k = blkTy β`):

* `sr2laktrc_ok`: the block's local table datum `sr2ltkTab lay β` passes `sr2lakrlOK [u₀ k, u₁ k]`
  (`u_p = sr2laktrU L p`), hence `sr2lktSelMain/Pure 5` at `u_p` and `sr2lktSelOrb (cs β)`;
* `sr2laktrc_cs`: the orbit allowance `cs β = 5 (17^ρ − 1) φ^{nO}` is in `[0, 85/256]` once
  `8 ≤ bw σ` (`colO_free`: `17^ρ φ^{nO} ≤ 17 · 2^{bw (ρ − O.free)}`), so `8 (1 + cs β) ≤ 2^8`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

set_option linter.unusedSectionVars false

/-- The orbit allowance of block `β`. -/
noncomputable def sr2laktrCs (L : Sr2LaySpec) (lay : Sr2lakLay) (β : ℕ) : ℚ :=
  sr2lakrlC [sr2laktrU L 0 (lay.blkTy β), sr2laktrU L 1 (lay.blkTy β)] (lay.ty β).rho
    (lay.ty β).oM.length

section Blk

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .affine) (hL : Sr2LaySpecOK S L)
  (n : ℕ) (η : ℚ) (N : ℕ) (es : List ℕ)

/-- The type of block `β` as an explicit affine type. -/
theorem sr2laktrc_ty (β : ℕ) (hβ : β < (sr2lakLay L n η N es).nB) {a : Sr2Affine} {pw : ℚ × ℚ}
    (hr : (L.blk ⟨(sr2lakLay L n η N es).blkTy β, sr2lakro_blkTy_lt L n η N es β hβ⟩).lrec =
      .affine a pw) :
    (sr2lakLay L n η N es).ty β = sr2lakTyR (sr2lakTyA a (sr2lakBw L n) pw
      ((L.blk ⟨_, sr2lakro_blkTy_lt L n η N es β hβ⟩).s.B -
        (L.blk ⟨_, sr2lakro_blkTy_lt L n η N es β hβ⟩).w)
      (L.blk ⟨_, sr2lakro_blkTy_lt L n η N es β hβ⟩).s.R
      (sr2laProd (L.blk ⟨_, sr2lakro_blkTy_lt L n η N es β hβ⟩).s
        (L.blk ⟨_, sr2lakro_blkTy_lt L n η N es β hβ⟩).w
        (L.blk ⟨_, sr2lakro_blkTy_lt L n η N es β hβ⟩).d a pw).isDense
      (sr2lakstTy L n ⟨_, sr2lakro_blkTy_lt L n η N es β hβ⟩)) (sr2lakM L) := by
  rw [sr2lbq_ty_blk n η N es β hβ]
  unfold sr2lakTy
  rw [sr2lakro_ty0_eq n _ hr]

include hk hL in
/-- **The block table passes the selection tests.** -/
theorem sr2laktrc_ok (β : ℕ) (hβ : β < (sr2lakLay L n η N es).nB) :
    sr2lakrlOK [sr2laktrU L 0 ((sr2lakLay L n η N es).blkTy β),
      sr2laktrU L 1 ((sr2lakLay L n η N es).blkTy β)] (sr2ltkTab (sr2lakLay L n η N es) β) := by
  set j : Fin L.nb := ⟨_, sr2lakro_blkTy_lt L n η N es β hβ⟩
  obtain ⟨a, pw, hr⟩ := sr2la_blk_affine hk hL j
  have hA := sr2la_affOK_of_blockOK (hL.blk j) hr
  have hU0 : sr2laktrU L 0 ((sr2lakLay L n η N es).blkTy β) = pw.1 := by
    rw [sr2laktrb_U_of 0 (sr2lbqAff_eq j hr)]; simp
  have hU1 : sr2laktrU L 1 ((sr2lakLay L n η N es).blkTy β) = pw.2 := by
    rw [sr2laktrb_U_of 1 (sr2lbqAff_eq j hr)]; simp
  rw [hU0, hU1]
  have hty := sr2laktrc_ty n η N es β hβ hr
  have hmsk : ∀ m ∈ (sr2lakrOM a (sr2lakBw L n)), m < 2 ^ 17 := fun m hm => by
    obtain ⟨s, hs, rfl⟩ := sr2lakry_masks_mem hm
    have := (sr2lakry_valid hA.masksO s hs).2.1
    omega
  have hu : ∀ u ∈ [pw.1, pw.2], 0 ≤ u := by
    intro u hu
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl
    · exact hA.u_pos.le
    · exact hA.v_pos.le
  have := sr2lakrl_ok (oM := sr2lakrOM a (sr2lakBw L n)) (ap := sr2lakrAp a (sr2lakBw L n))
    (tp := sr2lakrTp a (sr2lakBw L n)) (nJ := sr2lakrNJ a (sr2lakBw L n))
    (rho := sr2lakrRho a (sr2lakBw L n)) (us := [pw.1, pw.2]) hmsk hu
  unfold sr2ltkTab
  rw [hty]
  exact this

/-- `17^{clog₁₇ x} ≤ 17 x` for `x ≥ 1`. -/
theorem sr2laktrc_clog (x : ℕ) (hx : 1 ≤ x) : 17 ^ Nat.clog 17 x ≤ 17 * x := by
  rcases Nat.eq_or_lt_of_le hx with rfl | h1
  · simp
  · have h := Nat.pow_pred_clog_lt_self (by norm_num : 1 < 17) h1
    have hc : 0 < Nat.clog 17 x := Nat.clog_pos (by norm_num) h1
    have e : 17 ^ Nat.clog 17 x = 17 * 17 ^ (Nat.clog 17 x).pred := by
      rw [← pow_succ']; congr 1; exact (Nat.succ_pred_eq_of_pos hc).symm
    rw [e]; omega

include hk hL in
/-- **The orbit allowance is small**: `0 ≤ cs β ≤ 85/256` for `8 ≤ bw σ`. -/
theorem sr2laktrc_cs (hbig : (8 : ℚ) ≤ sr2lakBw L n * sr2LSlack) (β : ℕ)
    (hβ : β < (sr2lakLay L n η N es).nB) :
    0 ≤ sr2laktrCs L (sr2lakLay L n η N es) β ∧ sr2laktrCs L (sr2lakLay L n η N es) β ≤ 85 / 256 := by
  set j : Fin L.nb := ⟨_, sr2lakro_blkTy_lt L n η N es β hβ⟩
  obtain ⟨a, pw, hr⟩ := sr2la_blk_affine hk hL j
  have hA := sr2la_affOK_of_blockOK (hL.blk j) hr
  have hσ := sr2LSlack_pos
  set bw := sr2lakBw L n with hbw
  have hb0 : (0 : ℚ) ≤ bw := Nat.cast_nonneg _
  have hty := sr2laktrc_ty n η N es β hβ hr
  have hrho : ((sr2lakLay L n η N es).ty β).rho = sr2lakrRho a bw := by rw [hty]; rfl
  have hnO : ((sr2lakLay L n η N es).ty β).oM.length = (sr2lakrOM a bw).length := by
    rw [hty]; rfl
  unfold sr2laktrCs
  rw [hrho, hnO]
  unfold sr2lakrlC
  have hNI : sr2lakrlNI [sr2laktrU L 0 ((sr2lakLay L n η N es).blkTy β),
      sr2laktrU L 1 ((sr2lakLay L n η N es).blkTy β)] = 5 := rfl
  rw [hNI]
  have hφ0 : (0 : ℚ) ≤ sr2lakrlPhi := by unfold sr2lakrlPhi; norm_num
  have h17 : (1 : ℚ) ≤ 17 ^ sr2lakrRho a bw := one_le_pow₀ (by norm_num)
  refine ⟨by have := pow_nonneg hφ0 (sr2lakrOM a bw).length; push_cast; nlinarith, ?_⟩
  -- real bound
  have mem : ∀ q ∈ sr2lakAffRates (L.blk j).s (L.blk j).w (L.blk j).d a pw, 0 ≤ q →
      ((sr2lakrW bw q : ℕ) : ℚ) = bw * q := fun q hq h0 => sr2lakrk_W hL n j hr hq h0
  have hWO : ∀ s ∈ a.O.sites, ((sr2lakrW bw s.2 : ℕ) : ℚ) = bw * s.2 :=
    fun s hs => mem s.2 (List.mem_append.2 (Or.inr (List.mem_map.2 ⟨s, hs, rfl⟩)))
      (sr2lakry_valid hA.masksO s hs).2.2.le
  obtain ⟨eM, -, -, -⟩ := sr2lakry_section (bw := bw) hA.masksO hWO
  have eR := mem a.rho (by simp [sr2lakAffRates]) (by linarith [hA.z_pos, hA.rho_z])
  have hfree : (sr2LEvalO a pw.1 pw.2).free = (sr2LEvalO a pw.1 pw.2).mass * 17 * srFreeRate 17 :=
    rfl
  -- 17^ρ ≤ 17 · 2^{bw ρ}
  have hR17 : (17 : ℝ) ^ sr2lakrRho a bw ≤ 17 * (2 : ℝ) ^ (((bw * a.rho : ℚ)) : ℝ) := by
    have h := sr2laktrc_clog (2 ^ sr2lakrW bw a.rho) (Nat.one_le_two_pow)
    have h' : ((17 ^ sr2lakrRho a bw : ℕ) : ℝ) ≤ ((17 * 2 ^ sr2lakrW bw a.rho : ℕ) : ℝ) := by
      exact_mod_cast h
    have e2 : ((2 ^ sr2lakrW bw a.rho : ℕ) : ℝ) = (2 : ℝ) ^ (((bw * a.rho : ℚ)) : ℝ) := by
      rw [← eR]; push_cast; rw [Real.rpow_natCast]
    push_cast at h' e2 ⊢
    rw [← e2]; exact h'
  have hφ : sr2lkmPhi ^ (sr2lakrOM a bw).length ≤
      (2 : ℝ) ^ (((-(bw * (sr2LEvalO a pw.1 pw.2).free)) : ℚ) : ℝ) := by
    have h1 := pow_le_pow_left₀ sr2lkmPhi_pos.le sr2lkmPhi_le_rate (sr2lakrOM a bw).length
    refine h1.trans (le_of_eq ?_)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    congr 1
    have eM' : ((sr2lakrOM a bw).length : ℚ) = bw * (sr2LEvalO a pw.1 pw.2).mass := eM
    have : (((sr2lakrOM a bw).length : ℚ) : ℝ) = ((bw * (sr2LEvalO a pw.1 pw.2).mass : ℚ) : ℝ) := by
      rw [eM']
    push_cast at this ⊢
    rw [this, hfree]; push_cast; ring
  have hexp : (2 : ℝ) ^ (((bw * a.rho : ℚ)) : ℝ) *
      (2 : ℝ) ^ (((-(bw * (sr2LEvalO a pw.1 pw.2).free)) : ℚ) : ℝ) ≤ 1 / 256 := by
    rw [← Real.rpow_add (by norm_num)]
    have : (((bw * a.rho : ℚ)) : ℝ) + (((-(bw * (sr2LEvalO a pw.1 pw.2).free)) : ℚ) : ℝ) ≤ -8 := by
      have := mul_le_mul_of_nonneg_left hA.colO_free hb0
      have h : bw * a.rho + -(bw * (sr2LEvalO a pw.1 pw.2).free) ≤ -8 := by nlinarith
      exact_mod_cast h
    calc (2 : ℝ) ^ ((((bw * a.rho : ℚ)) : ℝ) + (((-(bw * (sr2LEvalO a pw.1 pw.2).free)) : ℚ) : ℝ))
        ≤ (2 : ℝ) ^ (-8 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) this
      _ = 1 / 256 := by rw [Real.rpow_neg (by norm_num)]; norm_num
  have hP0 : (0 : ℝ) ≤ sr2lkmPhi ^ (sr2lakrOM a bw).length := pow_nonneg sr2lkmPhi_pos.le _
  have key : ((5 : ℚ) : ℝ) * (((17 : ℚ) ^ sr2lakrRho a bw - 1 : ℚ) : ℝ) *
      ((sr2lakrlPhi : ℚ) : ℝ) ^ (sr2lakrOM a bw).length ≤ ((85 / 256 : ℚ) : ℝ) := by
    rw [sr2lakrlPhi_cast]
    push_cast
    have h1 : ((17 : ℝ) ^ sr2lakrRho a bw - 1) * sr2lkmPhi ^ (sr2lakrOM a bw).length ≤
        (17 : ℝ) ^ sr2lakrRho a bw * sr2lkmPhi ^ (sr2lakrOM a bw).length := by nlinarith
    have h2 : (17 : ℝ) ^ sr2lakrRho a bw * sr2lkmPhi ^ (sr2lakrOM a bw).length ≤
        17 * ((2 : ℝ) ^ (((bw * a.rho : ℚ)) : ℝ) *
          (2 : ℝ) ^ (((-(bw * (sr2LEvalO a pw.1 pw.2).free)) : ℚ) : ℝ)) := by
      rw [← mul_assoc]
      exact mul_le_mul hR17 hφ hP0 (by positivity)
    nlinarith
  have : ((5 * ((17 : ℚ) ^ sr2lakrRho a bw - 1) * sr2lakrlPhi ^ (sr2lakrOM a bw).length : ℚ) : ℝ) ≤
      ((85 / 256 : ℚ) : ℝ) := by push_cast at key ⊢; exact key
  have h5 : ((5 : ℕ) : ℚ) = 5 := by norm_num
  rw [h5]
  exact_mod_cast this

end Blk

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
# W16(a) affine kind: the pointwise potential bound (`ModSr2LayAffineKindRecipeTRPot`)

Prefix `sr2laktrp`. For the test list `sr2lateTests lay inst π u₀ u₁ θ₀ θ₁` with
`θ_p = sr2latbTh lay 8 Bq_p` (`Bq_p > 0`, `u_p ≥ 0`), at every digit vector
`0 ≤ Pot φ ≤ NTb/(16 Bq₀) + NTb/(16 Bq₁) + 17^dX + 2 · 17^dZ` (`sr2laktrp_pot`), from
* class tests `≤ NTb (1 + labS labT)` (weights `≤ 1 + labS labT`, factors `2^{-⌊·⌋} ≤ 1`);
* the X, K tests `≤ 17^dX`, `≤ 17^dZ` (fixed-word counts `≤ 2^{17 m}`); the PI test `≤ 17^dZ`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

section Pot

variable {lay : Sr2lakLay} {numR numI numJ w nP : ℕ} (inst : SrListInst numR numI numJ w)
  (π : Fin numJ → Fin nP)

theorem sr2laktrp_mu_le (ls lt : ℕ) : sr2lattMu lay inst π ls lt ≤ sr2lattMuTot inst := by
  unfold sr2lattMu sr2lattMuTot
  exact sum_le_sum fun v _ => sum_le_sum fun j _ => by split_ifs <;> omega

theorem sr2laktrp_W_le (τ : Sr2lagTb) :
    sr2lattW lay inst π τ ≤ 1 + ((lay.labS * lay.labT : ℕ) : ℚ) := by
  unfold sr2lattW
  have hm : (sr2lattMu lay inst π τ.lsD τ.ltD : ℚ) ≤ ((max 1 (sr2lattMuTot inst) : ℕ) : ℚ) := by
    exact_mod_cast (sr2laktrp_mu_le inst π _ _).trans (le_max_right _ _)
  have hpos : (0 : ℚ) < ((max 1 (sr2lattMuTot inst) : ℕ) : ℚ) := by
    exact_mod_cast lt_of_lt_of_le one_pos (le_max_left _ _)
  have h1 : (sr2lattMu lay inst π τ.lsD τ.ltD : ℚ) / ((max 1 (sr2lattMuTot inst) : ℕ) : ℚ) ≤ 1 :=
    (div_le_one hpos).2 hm
  have hST : (0 : ℚ) ≤ ((lay.labS * lay.labT : ℕ) : ℚ) := by positivity
  rw [mul_div_assoc]
  nlinarith

theorem sr2laktrp_F_le (u : ℕ → ℚ) (hu : ∀ g, 0 ≤ u g) (φ : Sr2lakDig lay) (τ : Sr2lagTb) :
    sr2lattF u φ τ ≤ 1 := by
  unfold sr2lattF
  have h0 : 0 ≤ sr2lattExp u φ τ :=
    sum_nonneg fun g _ => mul_nonneg (hu g) (Nat.cast_nonneg _)
  have : 0 ≤ ⌊sr2lattExp u φ τ⌋ := Int.floor_nonneg.2 h0
  exact zpow_le_one_of_nonpos₀ (by norm_num) (by omega)

/-- A class test is at most `NTb (1 + labS labT)`. -/
theorem sr2laktrp_cls_le (u : ℕ → ℚ) (hu : ∀ g, 0 ≤ u g) (p : ℕ) (φ : Sr2lakDig lay) :
    sr2lattCls u (sr2lattW lay inst π) p φ ≤
      (sr2lagNTb lay : ℚ) * (1 + ((lay.labS * lay.labT : ℕ) : ℚ)) := by
  unfold sr2lattCls
  have hST : (0 : ℚ) ≤ ((lay.labS * lay.labT : ℕ) : ℚ) := by positivity
  calc _ ≤ ∑ _c ∈ range (sr2lagNTb lay), (1 + ((lay.labS * lay.labT : ℕ) : ℚ)) := by
        refine sum_le_sum fun c _ => ?_
        split_ifs
        · have hW := sr2laktrp_W_le inst π (lay := lay) (sr2lagTbOf lay c)
          have hF := sr2laktrp_F_le u hu φ (sr2lagTbOf lay c)
          have hF0 := (sr2lattF_pos u φ (sr2lagTbOf lay c)).le
          have hW0 := sr2lattW_nonneg lay inst π (sr2lagTbOf lay c)
          nlinarith
        · linarith
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]

theorem sr2laktrp_X_le (φ : Sr2lakDig lay) : sr2lateX φ ≤ ((17 ^ lay.dX : ℕ) : ℚ) := by
  unfold sr2lateX
  have hP : (0 : ℚ) < ((2 ^ (17 * lay.mF) : ℕ) : ℚ) := by positivity
  rw [div_le_iff₀ hP]
  calc _ ≤ ∑ _x ∈ (univ : Finset (Fin lay.dX → ZMod 17)).erase 0,
        ((2 ^ (17 * lay.mF) : ℕ) : ℚ) := by
        refine sum_le_sum fun x _ => ?_
        exact_mod_cast (card_le_univ _).trans_eq (sr2lakso_card_sites lay.mF)
    _ ≤ ∑ _x : Fin lay.dX → ZMod 17, ((2 ^ (17 * lay.mF) : ℕ) : ℚ) :=
        sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun _ _ _ => by positivity
    _ = _ := by
        rw [sum_const, card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin, nsmul_eq_mul]

theorem sr2laktrp_K_le (φ : Sr2lakDig lay) : sr2lateK φ ≤ ((17 ^ lay.dZ : ℕ) : ℚ) := by
  unfold sr2lateK
  have hP : (0 : ℚ) < ((2 ^ (17 * lay.mO) : ℕ) : ℚ) := by positivity
  rw [div_le_iff₀ hP]
  calc _ ≤ ∑ _x ∈ (univ : Finset (Fin lay.dZ → ZMod 17)).erase 0,
        ((2 ^ (17 * lay.mO) : ℕ) : ℚ) := by
        refine sum_le_sum fun x _ => ?_
        exact_mod_cast (card_le_univ _).trans_eq (sr2lakso_card_sites lay.mO)
    _ ≤ ∑ _x : Fin lay.dZ → ZMod 17, ((2 ^ (17 * lay.mO) : ℕ) : ℚ) :=
        sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun _ _ _ => by positivity
    _ = _ := by
        rw [sum_const, card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin, nsmul_eq_mul]

theorem sr2laktrp_PI_le (φ : Sr2lakDig lay) : sr2ltpiT φ ≤ ((17 ^ lay.dZ : ℕ) : ℚ) :=
  (sr2ltpiT_le_card φ).trans (by exact_mod_cast Nat.sub_le _ _)

/-- The potential of the affine test list. -/
theorem sr2laktrp_pot_eq (u₀ u₁ : ℕ → ℚ) (θ₀ θ₁ : ℚ) (φ : Sr2lakDig lay) :
    sr2lagPot (sr2lateTests lay inst π u₀ u₁ θ₀ θ₁) φ =
      sr2lattCls u₀ (sr2lattW lay inst π) 0 φ / θ₀ + sr2lattCls u₁ (sr2lattW lay inst π) 1 φ / θ₁ +
        sr2lateX φ + sr2lateK φ + sr2ltpiT φ := by
  simp only [sr2lagPot, sr2lateTests, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    div_one]
  ring

/-- **The pointwise potential bound.** -/
theorem sr2laktrp_pot (u₀ u₁ : ℕ → ℚ) (hu₀ : ∀ g, 0 ≤ u₀ g) (hu₁ : ∀ g, 0 ≤ u₁ g) {Bq₀ Bq₁ : ℚ}
    (h₀ : 0 < Bq₀) (h₁ : 0 < Bq₁) (φ : Sr2lakDig lay) :
    0 ≤ sr2lagPot (sr2lateTests lay inst π u₀ u₁ (sr2latbTh lay 8 Bq₀) (sr2latbTh lay 8 Bq₁)) φ ∧
      sr2lagPot (sr2lateTests lay inst π u₀ u₁ (sr2latbTh lay 8 Bq₀) (sr2latbTh lay 8 Bq₁)) φ ≤
        (sr2lagNTb lay : ℚ) / (16 * Bq₀) + (sr2lagNTb lay : ℚ) / (16 * Bq₁) +
          ((17 ^ lay.dX : ℕ) : ℚ) + 2 * ((17 ^ lay.dZ : ℕ) : ℚ) := by
  rw [sr2laktrp_pot_eq]
  have hST : (1 : ℚ) ≤ ((lay.labS * lay.labT : ℕ) : ℚ) := by
    have := sr2lalb_labS_pos lay; have := sr2lalb_labT_pos lay
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (by positivity)
  have hθ : ∀ Bq : ℚ, 0 < Bq → sr2latbTh lay 8 Bq = 32 * ((lay.labS * lay.labT : ℕ) : ℚ) * Bq :=
    fun Bq _ => by unfold sr2latbTh; ring
  have hc : ∀ (Bq : ℚ) (hB : 0 < Bq) (x : ℚ), 0 ≤ x →
      x ≤ (sr2lagNTb lay : ℚ) * (1 + ((lay.labS * lay.labT : ℕ) : ℚ)) →
      0 ≤ x / sr2latbTh lay 8 Bq ∧ x / sr2latbTh lay 8 Bq ≤ (sr2lagNTb lay : ℚ) / (16 * Bq) := by
    intro Bq hB x hx0 hx
    rw [hθ Bq hB]
    have hpos : (0 : ℚ) < 32 * ((lay.labS * lay.labT : ℕ) : ℚ) * Bq := by positivity
    refine ⟨div_nonneg hx0 hpos.le, ?_⟩
    rw [div_le_div_iff₀ hpos (by positivity)]
    have hN : (0 : ℚ) ≤ (sr2lagNTb lay : ℚ) := Nat.cast_nonneg _
    calc x * (16 * Bq) ≤ (sr2lagNTb lay : ℚ) * (1 + ((lay.labS * lay.labT : ℕ) : ℚ)) * (16 * Bq) :=
          mul_le_mul_of_nonneg_right hx (by positivity)
      _ ≤ _ := by
          have h1 : 0 ≤ (sr2lagNTb lay : ℚ) * Bq * (((lay.labS * lay.labT : ℕ) : ℚ) - 1) :=
            mul_nonneg (mul_nonneg hN hB.le) (by linarith)
          nlinarith
  have hw : ∀ τ, 0 ≤ sr2lattW lay inst π τ := sr2lattW_nonneg lay inst π
  obtain ⟨a0, a1⟩ := hc Bq₀ h₀ _ (sr2lattCls_nonneg u₀ hw 0 φ) (sr2laktrp_cls_le inst π u₀ hu₀ 0 φ)
  obtain ⟨b0, b1⟩ := hc Bq₁ h₁ _ (sr2lattCls_nonneg u₁ hw 1 φ) (sr2laktrp_cls_le inst π u₁ hu₁ 1 φ)
  have x0 := sr2lateX_nonneg φ
  have k0 := sr2lateK_nonneg φ
  have p0 := sr2ltpiT_nonneg φ
  have x1 := sr2laktrp_X_le φ
  have k1 := sr2laktrp_K_le φ
  have p1 := sr2laktrp_PI_le φ
  constructor <;> linarith

end Pot

/-! ## The fixed-representative bound at good digits -/

section GoodX

variable {lay : Sr2lakLay} {numR numI numJ w nP : ℕ} (inst : SrListInst numR numI numJ w)
  (π : Fin numJ → Fin nP)

/-- **`hX` of `sr2laka_posT_of_tests`/`sr2laka_degT_of_tests`**: below the final test bounds
with `Mu < 1`, the X test gives `bX ≤ Mu`, so `#RepsX · 17^dX ≤ 2^{17 mF} (1 + Mu) ≤ 2 · 2^{17 mF}`. -/
theorem sr2laktrp_hX (u₀ u₁ : ℕ → ℚ) (θ₀ θ₁ : ℚ) {Mu : ℝ} (hMu : Mu < 1) (φ : Sr2lakDig lay)
    (hfin : ∀ i : Fin (sr2lateTests lay inst π u₀ u₁ θ₀ θ₁).length,
      ((((sr2lateTests lay inst π u₀ u₁ θ₀ θ₁).get i).1 φ : ℚ) : ℝ) ≤
        (((sr2lateTests lay inst π u₀ u₁ θ₀ θ₁).get i).2 : ℝ) * Mu) :
    ((sr2lagRepsX φ).card : ℝ) * 17 ^ lay.dX ≤ 2 * 2 ^ (17 * lay.mF) := by
  have h2 : ((sr2lateX φ : ℚ) : ℝ) ≤ ((1 : ℚ) : ℝ) * Mu :=
    hfin ⟨2, by rw [sr2lateTests_len]; norm_num⟩
  rw [sr2late_X_cast] at h2
  push_cast at h2
  rw [one_mul] at h2
  letI := sr2lagOrdS lay.mF
  have h := sr2lakso_fixX_le (sr2lagPF φ) (sr2lagPFO φ) (sr2lagPO φ) h2
  have e : sr2lagRepsX φ =
      univ.image (sr2laksoRep (srPrime17Action (sr2lagPF φ) (sr2lagPFO φ) (sr2lagPO φ)).F) := rfl
  rw [← e, Fintype.card_fun, ZMod.card, Fintype.card_fin] at h
  push_cast at h
  have hP : (0 : ℝ) ≤ 2 ^ (17 * lay.mF) := by positivity
  nlinarith

end GoodX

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
# W16(a) affine kind: the budget `hbud` at the concrete estimator (`ModSr2LayAffineKindRecipeTRBud`)

Prefix `sr2laktru`. For `8 ≤ bw σ` and `c(bw) = 2 Σ_j k_j / bw ≤ σ/4` (`sr2lbq_cbw`), every class
`p < 2` of the recipe layout has
`κ_p · θ_p · Mu ≤ sr2lcPow (sr2laktruCb L n η p) 0 N (F − gain_p + σ/4 + kη η)` for `Mu ≤ 1`
(`sr2laktru_bud`), from `sr2latb_bud` with
* `hST = sr2lakrk_ST` (`e₁ = η/δ`), `hCR = sr2lakrk_CR` (`e₂ = η + (η/δ) Σ|R|`),
* `hμ = sr2latb_mu` (`e₃ = 2η`), `hBq` from `Sr2laktrBqP` (`e₄ = c(bw) + (η/δ) Σ|g|`),
and `sr2lakrk_Kη_full` for `e₁ + e₂ + e₃ + e₄ ≤ σ/4 + kη η`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

/-! ## Mixtures -/

theorem sr2laktru_mix_abs {S : Sr2NodeSpec} {L : Sr2LaySpec} (hL : Sr2LaySpecOK S L) {xs : List ℚ}
    (hdom : S.dom xs) (f : Fin L.nb → ℚ) : |L.mix xs f| ≤ ∑ j, |f j| := by
  have h0 := hL.lam_nonneg xs hdom
  have h1 : ∀ j, L.lam xs j ≤ 1 := fun j => by
    have := Finset.single_le_sum (fun i _ => h0 i) (Finset.mem_univ j)
    rw [hL.lam_sum xs hdom] at this; exact this
  unfold Sr2LaySpec.mix
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
  rw [abs_mul, abs_of_nonneg (h0 j)]
  exact mul_le_of_le_one_left (abs_nonneg _) (h1 j)

theorem sr2laktru_mix_zero (L : Sr2LaySpec) (xs : List ℚ) (f : Fin L.nb → ℚ) (hf : ∀ j, f j = 0) :
    L.mix xs f = 0 := by
  unfold Sr2LaySpec.mix; simp [hf]

/-! ## Constants -/

section Const

variable (L : Sr2LaySpec) (n : ℕ) (η : ℚ)

/-- `Σ|g_p| + Ee_p ≥ |x_p|`. -/
noncomputable def sr2laktruXp (p : ℕ) : ℚ :=
  ∑ j, |sr2laktrG L p j| +
    sr2lbqEe (sr2lbqK L n sr2laktrCm) (sr2laktrG L p) (sr2lakBw L n) (η / sr2lnksDel L)

noncomputable def sr2laktruC1 (p : ℕ) : ℝ :=
  4 * (2 : ℝ) ^ ((sr2lakBw L n : ℝ) * ((∑ j, ((L.pop j p).y + (L.pop j p).t) : ℚ) : ℝ))

noncomputable def sr2laktruC2 (p : ℕ) : ℝ :=
  1 + (2 : ℝ) ^ ((2 * ∑ j, |(L.blk j).s.R| : ℚ) : ℝ) *
    (2 : ℝ) ^ ((sr2lakBw L n : ℝ) * ((∑ j, ((L.blk j).s.R - (L.pop j p).t) : ℚ) : ℝ))

noncomputable def sr2laktruC4 (p : ℕ) : ℝ :=
  16 * (4 : ℝ) ^ ((sr2laktruXp L n η p : ℚ) : ℝ) *
    (2 : ℝ) ^ ((sr2lbqDc (sr2lbqK L n sr2laktrCm) (sr2laktrG L p) (sr2lakBw L n) : ℚ) : ℝ)

/-- **The budget constant** of class `p`. -/
noncomputable def sr2laktruCb (p : ℕ) : ℝ :=
  32 * sr2laktruC4 L n η p * (sr2laktruC1 L n p * (1 + sr2laktruC2 L n p) + 1)

theorem sr2laktruCb_nonneg (p : ℕ) : 0 ≤ sr2laktruCb L n η p := by
  unfold sr2laktruCb sr2laktruC4 sr2laktruC1 sr2laktruC2; positivity

end Const

/-! ## The budget -/

section Bud

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} (hk : L.kind = .affine) (hL : Sr2LaySpecOK S L)
  (hset : Sr2StepSetup S L) (n : ℕ) (hbig : (8 : ℚ) ≤ sr2lakBw L n * sr2LSlack)
  (hcb : 2 * (∑ j, (sr2lbqK L n sr2laktrCm j : ℚ)) / sr2lakBw L n ≤ sr2LSlack / 4)

include hk hL in
theorem sr2laktru_rD (p : ℕ) (hp : p < 2) (j : Fin L.nb) : (L.pop j p).r = 0 ∧ (L.pop j p).D = 0 := by
  obtain ⟨a, pw, hr⟩ := sr2la_blk_affine hk hL j
  interval_cases p
  · rw [sr2la_pop0 hr]; exact ⟨rfl, rfl⟩
  · rw [sr2la_pop1 hr]; exact ⟨rfl, rfl⟩

include hk hL in
theorem sr2laktru_Ee_nonneg {η : ℚ} (hη : 0 ≤ η) (p : ℕ) :
    0 ≤ sr2lbqEe (sr2lbqK L n sr2laktrCm) (sr2laktrG L p) (sr2lakBw L n) (η / sr2lnksDel L) := by
  have hδ := sr2laksg_del_pos hk hL
  unfold sr2lbqEe
  have h1 : 0 ≤ 2 * (∑ j, (sr2lbqK L n sr2laktrCm j : ℚ)) / (sr2lakBw L n : ℚ) :=
    div_nonneg (mul_nonneg (by norm_num) (sum_nonneg fun j _ => by positivity)) (by positivity)
  have h2 : 0 ≤ η / sr2lnksDel L * ∑ j, |sr2laktrG L p j| :=
    mul_nonneg (div_nonneg hη hδ.le) (sum_nonneg fun j _ => abs_nonneg _)
  linarith

include hk hL in
/-- `|x_p| ≤ Xp`. -/
theorem sr2laktru_absX {η : ℚ} (hη : 0 ≤ η) {N : ℕ} {es : List ℕ}
    (hdom : S.dom (es.map (srExchRate N))) (p : ℕ) :
    |sr2laktrX L n η N es p| ≤ sr2laktruXp L n η p := by
  unfold sr2laktrX sr2laktruXp
  have hE := sr2laktru_Ee_nonneg hk hL n hη p
  have hm := sr2laktru_mix_abs hL hdom (sr2laktrG L p)
  refine (abs_add_le _ _).trans ?_
  rw [abs_neg, abs_of_nonneg hE]
  linarith

include hk hL in
theorem sr2laktru_Xp_nonneg {η : ℚ} (hη : 0 ≤ η) (p : ℕ) : 0 ≤ sr2laktruXp L n η p := by
  have hE := sr2laktru_Ee_nonneg hk hL n hη p
  unfold sr2laktruXp
  have : 0 ≤ ∑ j, |sr2laktrG L p j| := sum_nonneg fun j _ => abs_nonneg _
  linarith

include hset in
theorem sr2laktru_RB {xs : List ℚ} (hdom : S.dom xs) : 0 ≤ (S.st xs).R ∧ 0 ≤ (S.st xs).B := by
  obtain ⟨parent, t, ht, h⟩ := hset xs hdom
  have hσ : (0 : ℚ) < sr2LSlack := sr2LSlack_pos
  have := h.w_lt; have := h.A_gt; have := h.B_gt; have := h.RG; have := h.G_lt
  exact ⟨by linarith, by linarith⟩

include hk hL hset hbig hcb in
/-- **The budget** of class `p` at the concrete class bound. -/
theorem sr2laktru_bud {η : ℚ} (hη : 0 < η) (hηm : η ≤ sr2lakEmax L) {N : ℕ} (hN : 1 ≤ N)
    {es : List ℕ} {numR numI numJ w : ℕ} {inst : SrListInst numR numI numJ w}
    (hdom : S.dom (es.map (srExchRate N)))
    (hsz : Sr2SizeEta N (S.st (es.map (srExchRate N))) η inst)
    {p : ℕ} (hp : p < 2) {α : ℕ} (hα : α < L.na p) {Mu : ℝ} (hMu1 : Mu ≤ 1) :
    sr2latlKap S L N es p (sr2lakLay L n η N es) inst *
        ((sr2latbTh (sr2lakLay L n η N es) 8 (sr2laktrBq L n η N es p) : ℚ) : ℝ) * Mu ≤
      sr2lcPow (sr2laktruCb L n η p) 0 N (sr2fsF (S.st (es.map (srExchRate N))) -
        L.gain p α (es.map (srExchRate N)) + sr2LSlack / 4 + sr2lakKη L n * η) := by
  set xs := es.map (srExchRate N) with hxs
  have hδ := sr2laksg_del_pos hk hL
  obtain ⟨hBq0, -, -, hBqU⟩ := sr2laktrb_spec hk hL n (by linarith) hη.le hηm hN hdom hp
  have hrD := sr2laktru_rD hk hL p hp
  have hX := sr2laktru_absX hk hL n hη.le hdom p
  set Ee := sr2lbqEe (sr2lbqK L n sr2laktrCm) (sr2laktrG L p) (sr2lakBw L n) (η / sr2lnksDel L)
    with hEe
  have hBq : ((sr2laktrBq L n η N es p : ℚ) : ℝ) ≤ sr2lcPow (sr2laktruC4 L n η p) 0 N
      (-(L.mix xs (sr2laktrG L p)) + Ee) := by
    refine hBqU.trans ?_
    have ex : sr2laktrX L n η N es p = -(L.mix xs (sr2laktrG L p)) + Ee := rfl
    rw [ex] at hX
    have h4 : (4 : ℝ) ^ (((|-(L.mix xs (sr2laktrG L p)) + Ee| : ℚ)) : ℝ) ≤
        (4 : ℝ) ^ ((sr2laktruXp L n η p : ℚ) : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by exact_mod_cast hX)
    have hc : (if p = 0 then (4 : ℝ) else 2) ≤ 4 := by split_ifs <;> norm_num
    have hc0 : (0 : ℝ) ≤ (if p = 0 then (4 : ℝ) else 2) := by split_ifs <;> norm_num
    have hNp : (0 : ℝ) < N := by exact_mod_cast hN
    unfold sr2laktrUb sr2laktruC4 sr2lcPow
    rw [ex]
    set A := (2 : ℝ) ^ ((sr2lbqDc (sr2lbqK L n sr2laktrCm) (sr2laktrG L p) (sr2lakBw L n) : ℚ) : ℝ) *
      (N : ℝ) ^ (((-(L.mix xs (sr2laktrG L p)) + Ee : ℚ)) : ℝ) with hA
    have hA0 : 0 ≤ A := by positivity
    have hP0 : (0 : ℝ) ≤ (4 : ℝ) ^ (((|-(L.mix xs (sr2laktrG L p)) + Ee| : ℚ)) : ℝ) := by
      positivity
    calc 4 * (4 : ℝ) ^ (((|-(L.mix xs (sr2laktrG L p)) + Ee| : ℚ)) : ℝ) *
          ((if p = 0 then 4 else 2) *
            (2 : ℝ) ^ ((sr2lbqDc (sr2lbqK L n sr2laktrCm) (sr2laktrG L p) (sr2lakBw L n) : ℚ) : ℝ) *
            (Real.log N + 1) ^ 0 * (N : ℝ) ^ (((-(L.mix xs (sr2laktrG L p)) + Ee : ℚ)) : ℝ))
        = 4 * ((if p = 0 then 4 else 2) *
            (4 : ℝ) ^ (((|-(L.mix xs (sr2laktrG L p)) + Ee| : ℚ)) : ℝ)) * A := by
          rw [hA]; ring
      _ ≤ 4 * (4 * (4 : ℝ) ^ ((sr2laktruXp L n η p : ℚ) : ℝ)) * A := by
          gcongr
      _ = _ := by rw [hA]; ring
  obtain ⟨hR0, hB0⟩ := sr2laktru_RB hset hdom
  have hμ := sr2latb_mu hsz hN (by linarith) (by linarith)
  have hST := sr2lakrk_ST hk hL n hbig hη hηm hN hdom hp 0
  have hCR := sr2lakrk_CR hk hL n hbig hη hηm hN hdom hsz.1 hp 0
  have hq0 : 0 ≤ η / sr2lnksDel L := div_nonneg hη.le hδ.le
  have hbud := sr2latb_bud (lay := sr2lakLay L n η N es) inst p hN hBq0.le hMu1
    (C₁ := sr2laktruC1 L n p) (C₂ := sr2laktruC2 L n p)
    (by unfold sr2laktruC1; positivity) (by unfold sr2laktruC2; positivity) zero_le_one
    (by unfold sr2laktruC4; positivity) hq0
    (by have : (0 : ℚ) ≤ ∑ j, |(L.blk j).s.R| := sum_nonneg fun j _ => abs_nonneg _
        have := mul_nonneg hq0 this
        linarith)
    (by linarith)
    (sr2laktru_mix_zero L xs _ fun j => (hrD j).1) (sr2laktru_mix_zero L xs _ fun j => (hrD j).2)
    hST hCR hμ hBq
  refine hbud.trans (sr2latb_pow_mono hN ?_ le_rfl (by omega) ?_)
  · have := sr2laktruCb_nonneg L n η p
    unfold sr2laktruCb at this; exact this
  · -- exponents
    have hg := sr2lbq_gain hk hL p hp hα xs
    have hG : ∑ j : Fin L.nb, |sr2laktrG L p j| ≤ ∑ j : Fin L.nb, sr2lakrGn (L.blk j) :=
      sr2lbq_sumG_le L p
    have hKη := sr2lakrk_Kη_full hk hL n hη.le
    rw [Finset.sum_add_distrib] at hKη
    have hEe : Ee = 2 * (∑ j, (sr2lbqK L n sr2laktrCm j : ℚ)) / sr2lakBw L n +
        η / sr2lnksDel L * ∑ j, |sr2laktrG L p j| := rfl
    have hm1 := mul_le_mul_of_nonneg_left hG hq0
    have hg' : L.mix xs (sr2laktrG L p) = L.gain p α xs := hg
    rw [← hxs, hg', hEe]
    have hR0' : 0 ≤ ∑ j, |(L.blk j).s.R| := sum_nonneg fun j _ => abs_nonneg _
    have e2 : (16 + (∑ x, |(L.blk x).s.R| + ∑ x, sr2lakrGn (L.blk x))) * (η / sr2lnksDel L) =
        16 * (η / sr2lnksDel L) + η / sr2lnksDel L * ∑ x, |(L.blk x).s.R| +
          η / sr2lnksDel L * ∑ x, sr2lakrGn (L.blk x) := by ring
    linarith

end Bud

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Pe call helpers: the argument list and the stored-argument memory (`ModSr2LayVisKindDenseRamPeAg`)

Prefix `sr2lvkdpe`. Generic (no dense imports); shared with the projected pe.
* `sr2lvkdpe_args`: the pe argument list is `(l17 ++ es ++ [PB]).map cast`;
* `sr2lvkdpe_args_nn`: a cast list is nonnegative;
* `sr2lvkdpe_edin_lo/hi`: `sr2lnkrtEdIn BASE args μ` is `μ` below `BASE` and from `BASE + |args|`;
* `sr2lvkdpe_seg_tr`: a `Seg` at `PB ≥ BASE + |args|` carries over to that memory.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The argument list as naturals. -/
theorem sr2lvkdpe_args {numR numI numJ w : ℕ} {inst : SrListInst numR numI numJ w} {μ : ℕ → ℤ}
    (csr : SrListCsr inst μ) (N nP POOL SLOTS len FR BASE PB : ℕ) (es : List ℕ) :
    sr2lcArgs csr N nP POOL SLOTS ++ [(len : ℤ), (FR : ℤ), (BASE : ℤ)] ++
        es.map (fun e : ℕ => (e : ℤ)) ++ [((PB : ℕ) : ℤ)] =
      ([N, numR, numI, numJ, 2 ^ w, csr.T_TAB, csr.E_OFF, csr.E_I, csr.E_D, csr.L_OFF, csr.L_VAL,
        nP, POOL, SLOTS, len, FR, BASE] ++ es ++ [PB]).map (fun n : ℕ => (n : ℤ)) := by
  simp [sr2lcArgs, sr2stCsrArgs]


theorem sr2lvkdpe_args_toNat (l : List ℕ) : (l.map (fun n : ℕ => (n : ℤ))).map Int.toNat = l := by
  rw [List.map_map]
  conv_rhs => rw [← List.map_id l]
  exact List.map_congr_left fun n _ => by simp




end APSPResearch.Modular.SharedRows

end
end

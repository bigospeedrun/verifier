module

public import Submission.M145
public import Submission.M164
public import Submission.M169
public import Submission.M173
public import Submission.M185
public import Submission.M187
public import Submission.M348
public import Submission.M356
public import Submission.M361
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
# Hub planner, piece materializer: the E side (`ModSr2Hub2PlanWEd`)

Prefix `sr2h2w`. **`sr2h2wEd_meets`**: from the `m` records (8 words each) at `REC`, the
procedure sorts them, groups them, and writes the child E side:

| address | size | contents |
|---|---|---|
| `REC` | `8m` | the sorted records `S` |
| `WS = REC + 8m` | `8m` | sort scratch |
| `KEYS = REC + 16m` | `m` | `E_D`: key of group `g` |
| `GOFF = REC + 17m` | `m + 1` | `PRE_OFF`: first record of group `g` |
| `CNT = REC + 18m + 1` | `RJ` | groups per slot |
| `LPG = CNT + RJ` | `4m` | scratch of the group pass |
| `Z = LPG + 4m` | `RJ` | zeros |
| `EC = Z + RJ` | `RJ + 1` | `E_COFF` |
| `EO = EC + RJ + 1` | `R + 1` | `E_OFF[v] = E_COFF[v·J]` |
| `EI = EO + R + 1` | `m` | `E_I`: word 1 (`slot % J`) of the group's first record |
| `PRE = EI + m` | `m` | `PRE`: word 7 (pool) of every record |

and returns the number of groups. Args `[m, REC, R, J]`. The end is
`REC + 24m + 3RJ + R + 3` (`sr2h2wEdEnd`).
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

/-- Procedure numbers: sort, fill, group pass, prefix sums, strided gather, indexed gather. -/
structure Sr2h2wEdProcs where
  srt : ℕ
  fill : ℕ
  gp : ℕ
  psd : ℕ
  sg : ℕ
  ei : ℕ

/-- The second half (prefix sums, `E_OFF`, `E_I`, `PRE`). Locals of `sr2h2wEdBody`: `20 WS, 21 KEYS, 22 GOFF, 23 CNT, 24 RJ, 25 LPG, 26 Z, 27 EC, 28 EO, 29 EI, 30 PRE,
31 G, 32` scratch. -/
def sr2h2wEdTail (q : Sr2h2wEdProcs) : Stmt :=
  .call q.psd [v 24, v 27, v 26, v 23] 32 ;;
  .call q.sg [v 2 +' k 1, v 28, v 27, v 3] 32 ;;
  .call q.ei [v 31, v 29, v 1 +' k 1, v 22] 32 ;;
  .call q.sg [v 0, v 30, v 1 +' k 7, k 8] 32 ;;
  .set 0 (v 31)

def sr2h2wEdBody (q : Sr2h2wEdProcs) : Stmt :=
  .set 20 (v 1 +' k 8 *' v 0) ;; .set 21 (v 20 +' k 8 *' v 0) ;; .set 22 (v 21 +' v 0) ;;
  .set 23 (v 22 +' v 0 +' k 1) ;; .set 24 (v 2 *' v 3) ;; .set 25 (v 23 +' v 24) ;;
  .set 26 (v 25 +' k 4 *' v 0) ;; .set 27 (v 26 +' v 24) ;; .set 28 (v 27 +' v 24 +' k 1) ;;
  .set 29 (v 28 +' v 2 +' k 1) ;; .set 30 (v 29 +' v 0) ;;
  .call q.srt [v 0, k 8, v 1, v 20] 32 ;;
  .call q.fill [v 23, v 24, k 0, k 0] 32 ;;
  .call q.fill [v 26, v 24, k 0, k 0] 32 ;;
  .call q.gp [v 0, v 1, v 21, v 22, v 23, v 25, k 0] 31 ;;
  sr2h2wEdTail q

/-- End of the E side. -/
def sr2h2wEdEnd (m REC R J : ℕ) : ℕ := REC + 24 * m + 3 * (R * J) + R + 3

/-- Time of the E side. -/
def sr2h2wEdT (m R J : ℕ) : ℕ :=
  500 * ((m + 1) * (Nat.log 2 m + 1) * (8 + 1)) + 300 * m + 200 * (R * J) + 100 * R + 1000

/-- Inputs: `m` records `rows` at `REC`, their sorted list `S` of shape `[s, s % J, 0, k, …]`
with monotone keys, slots `< R·J`, payload words, and room. -/
structure Sr2h2wEdIn (lim : Limits) (μ : ℕ → ℤ) (m REC R J w : ℕ) (rows : List (List ℤ)) :
    Prop where
  hlen : rows.length = m
  hrl : ∀ r ∈ rows, r.length = 8
  hseg : Seg μ REC rows.flatten
  hzm : Sr2lkrtMono (sr2h2wSZ (2 ^ w) (APSPResearch.Frontier.h2Q3NSorted rows)) m
  hok : ∀ x ∈ APSPResearch.Frontier.h2Q3NSorted rows, Sr2h2wRowOK J (2 ^ w) x
  hslot : ∀ i < m, sr2h2wSl (APSPResearch.Frontier.h2Q3NSorted rows) i < R * J
  hpay : ∀ x ∈ APSPResearch.Frontier.h2Q3NSorted rows, ∀ f, 4 ≤ f → f < 7 →
    |x.getD f 0| ≤ lim.word
  hpl : ∀ x ∈ APSPResearch.Frontier.h2Q3NSorted rows, 0 ≤ x.getD 7 0 ∧ x.getD 7 0 ≤ lim.word
  hW : ((2 ^ w : ℕ) : ℤ) ≤ lim.word
  hsp : sr2h2wEdEnd m REC R J + 8 ≤ lim.space
  hsw : (lim.space : ℤ) ≤ lim.word
  hc : (100 : ℤ) ≤ lim.word

/-- The E side in memory (`S` sorted records, `z` their keys). -/
structure Sr2h2wEdOut (μ μ' : ℕ → ℤ) (m REC R J w : ℕ) (rows : List (List ℤ)) (r : ℤ) :
    Prop where
  hr : r = ((sr2lkrtD (sr2h2wSZ (2 ^ w) (APSPResearch.Frontier.h2Q3NSorted rows)) m).card : ℤ)
  hS : ∀ i < m, ∀ f < 8, μ' (REC + 8 * i + f) =
    ((APSPResearch.Frontier.h2Q3NSorted rows).getD i []).getD f 0
  hED : ∀ g < (sr2lkrtD (sr2h2wSZ (2 ^ w) (APSPResearch.Frontier.h2Q3NSorted rows)) m).card,
    μ' (REC + 16 * m + g) =
      ((sr2h2rED w m (sr2h2wSZ (2 ^ w) (APSPResearch.Frontier.h2Q3NSorted rows)) g).val : ℤ)
  hPO : ∀ g ≤ (sr2lkrtD (sr2h2wSZ (2 ^ w) (APSPResearch.Frontier.h2Q3NSorted rows)) m).card,
    μ' (REC + 17 * m + g) =
      (sr2h2rPreO m (sr2h2wSZ (2 ^ w) (APSPResearch.Frontier.h2Q3NSorted rows)) g : ℤ)
  hEC : ∀ c ≤ R * J, μ' (REC + 22 * m + 2 * (R * J) + 1 + c) =
    (sr2h2rCOff w m (sr2h2wSZ (2 ^ w) (APSPResearch.Frontier.h2Q3NSorted rows)) c : ℤ)
  hEO : ∀ u ≤ R, μ' (REC + 22 * m + 3 * (R * J) + 2 + u) =
    (sr2h2rCOff w m (sr2h2wSZ (2 ^ w) (APSPResearch.Frontier.h2Q3NSorted rows)) (u * J) : ℤ)
  hEI : ∀ g < (sr2lkrtD (sr2h2wSZ (2 ^ w) (APSPResearch.Frontier.h2Q3NSorted rows)) m).card,
    μ' (REC + 22 * m + 3 * (R * J) + R + 3 + g) =
      ((((sr2lkrtZl (sr2h2wSZ (2 ^ w) (APSPResearch.Frontier.h2Q3NSorted rows)) m g).toNat /
        2 ^ w) % J : ℕ) : ℤ)
  hPRE : ∀ t < m, μ' (REC + 23 * m + 3 * (R * J) + R + 3 + t) =
    (sr2h2wSP (APSPResearch.Frontier.h2Q3NSorted rows) t : ℤ)
  hfr : ∀ x, x < REC ∨ sr2h2wEdEnd m REC R J ≤ x → μ' x = μ x

/-- A group's first record is a record. -/
theorem sr2h2w_preO_lt_m {z : ℕ → ℤ} {m g : ℕ} (hg : g < (sr2lkrtD z m).card) :
    sr2h2rPreO m z g < m := by
  rw [sr2h2r_preO_lt hg]
  obtain ⟨i, hi, hzi⟩ := sr2lkrt_mem_D.1 (sr2lkrt_zl_mem hg)
  unfold sr2lkrtLtCnt
  calc ((range m).filter fun j => z j < sr2lkrtZl z m g).card < (range m).card := by
        refine card_lt_card (filter_ssubset.2 ⟨i, mem_range.2 hi, ?_⟩)
        rw [hzi]; exact lt_irrefl _
    _ = m := card_range m

theorem sr2h2w_coff_le_card {w m : ℕ} {z : ℕ → ℤ} (c : ℕ) :
    sr2h2rCOff w m z c ≤ (sr2lkrtD z m).card := card_filter_le _ _

theorem sr2h2w_card_le {z : ℕ → ℤ} (m : ℕ) : (sr2lkrtD z m).card ≤ m :=
  card_image_le.trans (card_range m).le

section tail

variable {lim : Limits} {P : Program} {d : ℕ}

macro "sr2h2w_tm" : tactic => `(tactic| (simp only [Expr.cost, List.map_cons, List.map_nil,
  List.sum_cons, List.sum_nil, sr2lkrtPsdT, sr2lkrtLoopT, sr2lkrtGpT]; omega))

set_option maxHeartbeats 8000000 in
/-- **The E side, second half**: prefix sums, `E_OFF`, `E_I`, `PRE`. -/
theorem sr2h2w_edTail_ends (q : Sr2h2wEdProcs) (hPsd : P[q.psd]? = some sr2lkrtPsdBody)
    (hSg : P[q.sg]? = some sr2h2wSgBody) (hEi : P[q.ei]? = some sr2h2wEiBody)
    (hd : d < lim.depth) {μ μ4 : ℕ → ℤ} {m REC R J w : ℕ} {rows : List (List ℤ)}
    (hin : Sr2h2wEdIn lim μ m REC R J w rows) {L : ℕ → ℤ} {T : ℕ}
    (hl : L 0 = m ∧ L 1 = REC ∧ L 2 = R ∧ L 3 = J ∧ L 22 = ((REC + 17 * m : ℕ) : ℤ) ∧
      L 23 = ((REC + 18 * m + 1 : ℕ) : ℤ) ∧ L 24 = ((R * J : ℕ) : ℤ) ∧
      L 26 = ((REC + 22 * m + R * J + 1 : ℕ) : ℤ) ∧
      L 27 = ((REC + 22 * m + 2 * (R * J) + 1 : ℕ) : ℤ) ∧
      L 28 = ((REC + 22 * m + 3 * (R * J) + 2 : ℕ) : ℤ) ∧
      L 29 = ((REC + 22 * m + 3 * (R * J) + R + 3 : ℕ) : ℤ) ∧
      L 30 = ((REC + 23 * m + 3 * (R * J) + R + 3 : ℕ) : ℤ) ∧
      L 31 = (sr2lkrtD (sr2h2wSZ (2 ^ w) (APSPResearch.Frontier.h2Q3NSorted rows)) m).card)
    (hS4 : ∀ i < m, ∀ f < 8, μ4 (REC + 8 * i + f) =
      ((APSPResearch.Frontier.h2Q3NSorted rows).getD i []).getD f 0)
    (hZ4 : ∀ s < R * J, μ4 (REC + 22 * m + R * J + 1 + s) = 0)
    (hC4 : ∀ s < R * J, μ4 (REC + 18 * m + 1 + s) =
      sr2lkrtGh (sr2h2wSl (APSPResearch.Frontier.h2Q3NSorted rows))
        (sr2h2wKk (APSPResearch.Frontier.h2Q3NSorted rows)) s m)
    (hK4 : ∀ g < (sr2lkrtD (sr2h2wSZ (2 ^ w) (APSPResearch.Frontier.h2Q3NSorted rows)) m).card,
      μ4 (REC + 16 * m + g) =
        ((sr2h2rED w m (sr2h2wSZ (2 ^ w) (APSPResearch.Frontier.h2Q3NSorted rows)) g).val : ℤ))
    (hP4 : ∀ g ≤ (sr2lkrtD (sr2h2wSZ (2 ^ w) (APSPResearch.Frontier.h2Q3NSorted rows)) m).card,
      μ4 (REC + 17 * m + g) =
        (sr2h2rPreO m (sr2h2wSZ (2 ^ w) (APSPResearch.Frontier.h2Q3NSorted rows)) g : ℤ))
    (hW4 : ∀ g < (sr2lkrtD (sr2h2wSZ (2 ^ w) (APSPResearch.Frontier.h2Q3NSorted rows)) m).card,
      μ4 (REC + 1 + 8 * sr2h2rPreO m (sr2h2wSZ (2 ^ w) (APSPResearch.Frontier.h2Q3NSorted rows))
        g) = ((((sr2lkrtZl (sr2h2wSZ (2 ^ w) (APSPResearch.Frontier.h2Q3NSorted rows)) m g).toNat /
          2 ^ w) % J : ℕ) : ℤ))
    (hcoff : ∀ c, sr2lkrtPre (fun s => sr2lkrtGh (sr2h2wSl (APSPResearch.Frontier.h2Q3NSorted rows))
        (sr2h2wKk (APSPResearch.Frontier.h2Q3NSorted rows)) s m) c =
      sr2h2rCOff w m (sr2h2wSZ (2 ^ w) (APSPResearch.Frontier.h2Q3NSorted rows)) c)
    (hf4 : ∀ x, x < REC ∨ REC + 22 * m + 2 * (R * J) + 1 ≤ x → μ4 x = μ x)
    (hT : 50 * (R * J) + 60 * R + 120 * m + 400 ≤ T) :
    Ends lim P d (sr2h2wEdTail q) ⟨L, μ4⟩ T fun σ =>
      Sr2h2wEdOut μ σ.mem m REC R J w rows (σ.loc 0) := by
  obtain ⟨l0, l1, l2, l3, l22, l23, l24, l26, l27, l28, l29, l30, l31⟩ := hl
  set S := APSPResearch.Frontier.h2Q3NSorted rows with hSd
  set z := sr2h2wSZ (2 ^ w) S with hzd
  obtain ⟨RJ, hRJ⟩ : ∃ t, R * J = t := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ t, (sr2lkrtD z m).card = t := ⟨_, rfl⟩
  rw [hRJ] at l24 l26 l27 l28 l29 l30 hZ4 hC4 hf4 hT
  rw [hG] at l31 hK4 hP4 hW4
  have hGm : G ≤ m := hG ▸ sr2h2w_card_le m
  have hsp := hin.hsp
  have hsw := hin.hsw
  have hc := hin.hc
  unfold sr2h2wEdEnd at hsp
  rw [hRJ] at hsp
  have ab : ∀ a : ℕ, a ≤ lim.space → |((a : ℕ) : ℤ)| ≤ lim.word := fun a ha => by
    rw [abs_le]; constructor <;> push_cast <;> omega
  have hmw : ((m : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast (show m ≤ lim.space by omega)
  unfold sr2h2wEdTail
  -- prefix sums
  have hcl : ∀ s < RJ, sr2lkrtGh (sr2h2wSl S) (sr2h2wKk S) s m ≤ m := fun s _ => sr2lkrt_gh_le _ _
  refine Ends.callThen (sr2lkrtPsd_meets (d := d + 1) hPsd (μ := μ4) (n := RJ)
    (DST := REC + 22 * m + 2 * RJ + 1) (S1 := REC + 22 * m + RJ + 1) (S2 := REC + 18 * m + 1)
    (fun s => sr2lkrtGh (sr2h2wSl S) (sr2h2wKk S) s m) (by omega) hsw ⟨by omega, by omega⟩
    (fun s hs => ?_) ?_) (fun r μ5 ⟨_, hEC5, hf5⟩ => ?_)
    (sr2lkrt_argsC (sr2lkrt_gv l24) (sr2lkrt_argsC (sr2lkrt_gv l27)
      (sr2lkrt_argsC (sr2lkrt_gv l26) (sr2lkrt_argsC (sr2lkrt_gv l23) sr2lkrt_argsN))))
    (by omega) (by sr2h2w_tm)
  · rw [hZ4 s hs, hC4 s hs]
    have := hcl s hs
    refine ⟨le_rfl, by omega, by positivity, by push_cast; omega, by ring⟩
  · rw [hcoff]
    have := sr2h2w_coff_le_card (w := w) (m := m) (z := z) RJ
    push_cast; omega
  -- E_OFF
  have hf5' : ∀ x, x < REC + 22 * m + 2 * RJ + 1 → μ5 x = μ4 x := fun x hx => hf5 x (Or.inl hx)
  have l2' : (Function.update L 32 r) 2 = R := by sr2h2w_l; exact l2
  refine Ends.callThen (sr2h2wSg_meets (d := d + 1) hSg (μ := μ5) (n := R + 1)
    (DST := REC + 22 * m + 3 * RJ + 2) (SRC := REC + 22 * m + 2 * RJ + 1) (s := J) (by omega) hsw
    (fun i hi => ?_)) (fun r6 μ6 ⟨_, hEO6, hf6⟩ => ?_)
    (sr2lkrt_argsC (sr2lkrt_gadd (sr2lkrt_gv (z := (R : ℤ)) (by sr2h2w_l; exact l2))
      (sr2lkrt_gk (c := 1) (by omega)) (by push_cast; ring) (by apply ab; omega))
      (sr2lkrt_argsC (sr2lkrt_gv (by sr2h2w_l; exact l28)) (sr2lkrt_argsC
        (sr2lkrt_gv (by sr2h2w_l; exact l27)) (sr2lkrt_argsC (sr2lkrt_gv (by sr2h2w_l; exact l3))
          sr2lkrt_argsN))))
    (by omega) (by sr2h2w_tm)
  · have : J * i ≤ RJ := by rw [← hRJ, mul_comm]; exact Nat.mul_le_mul_right _ (by omega)
    constructor <;> omega
  -- E_I
  have hf6' : ∀ x, x < REC + 22 * m + 2 * RJ + 1 → μ6 x = μ4 x := fun x hx =>
    (hf6 x (Or.inl (by omega))).trans (hf5' x hx)
  have hpo : ∀ g < G, sr2h2rPreO m z g < m := fun g hg => sr2h2w_preO_lt_m (hG ▸ hg)
  refine Ends.callThen (sr2h2wEi_meets (d := d + 1) hEi (μ := μ6) (n := G)
    (DST := REC + 22 * m + 3 * RJ + R + 3) (SRC := REC + 1) (IDX := REC + 17 * m)
    (sr2h2rPreO m z) (by omega) hsw (by omega) (fun g hg => ?_))
    (fun r7 μ7 ⟨_, hEI7, hf7⟩ => ?_)
    (sr2lkrt_argsC (sr2lkrt_gv (by sr2h2w_l; exact l31))
      (sr2lkrt_argsC (sr2lkrt_gv (by sr2h2w_l; exact l29)) (sr2lkrt_argsC
        (sr2lkrt_gadd (sr2lkrt_gv (z := (REC : ℤ)) (by sr2h2w_l; exact l1))
          (sr2lkrt_gk (c := 1) (by omega)) (by push_cast; ring) (ab (REC + 1) (by omega)))
        (sr2lkrt_argsC (sr2lkrt_gv (by sr2h2w_l; exact l22)) sr2lkrt_argsN))))
    (by omega) (by sr2h2w_tm)
  · have := hpo g hg
    refine ⟨by rw [hf6' _ (by omega)]; exact hP4 g hg.le, by omega, by omega, by omega, by omega⟩
  -- PRE
  have hf7' : ∀ x, x < REC + 22 * m + 2 * RJ + 1 → μ7 x = μ4 x := fun x hx =>
    (hf7 x (Or.inl (by omega))).trans (hf6' x hx)
  refine Ends.callThen (sr2h2wSg_meets (d := d + 1) hSg (μ := μ7) (n := m)
    (DST := REC + 23 * m + 3 * RJ + R + 3) (SRC := REC + 7) (s := 8) (by omega) hsw
    (fun i hi => ?_)) (fun r8 μ8 ⟨_, hPR8, hf8⟩ => ?_)
    (sr2lkrt_argsC (sr2lkrt_gv (by sr2h2w_l; exact l0))
      (sr2lkrt_argsC (sr2lkrt_gv (by sr2h2w_l; exact l30)) (sr2lkrt_argsC
        (sr2lkrt_gadd (sr2lkrt_gv (z := (REC : ℤ)) (by sr2h2w_l; exact l1))
          (sr2lkrt_gk (c := 7) (by omega)) (by push_cast; ring) (ab (REC + 7) (by omega)))
        (sr2lkrt_argsC (sr2lkrt_gk (c := 8) (by omega)) sr2lkrt_argsN))))
    (by omega) (by sr2h2w_tm)
  · constructor <;> omega
  have hf8' : ∀ x, x < REC + 23 * m + 3 * RJ + R + 3 → μ8 x = μ7 x := fun x hx => hf8 x (Or.inl hx)
  have e47 : ∀ x, x < REC + 22 * m + 2 * RJ + 1 → μ8 x = μ4 x := fun x hx =>
    (hf8' x (by omega)).trans (hf7' x hx)
  have hSl : S.length = m := (List.perm_insertionSort _ _).length_eq.trans hin.hlen
  have hcm : (sr2lkrtD (sr2h2wSZ (2 ^ w) (APSPResearch.Frontier.h2Q3NSorted rows)) m).card ≤ m :=
    sr2h2w_card_le m
  refine Ends.setLast ?_ (by simp [Expr.Safe]) (by sr2h2w_tm)
  refine ⟨?_, fun i hi f hf => ?_, fun g hg => ?_, fun g hg => ?_, fun c hc => ?_, fun u hu => ?_,
    fun g hg => ?_, fun t ht => ?_, fun x hx => ?_⟩
  · simp only [Expr.val, Function.update_self]
    rw [sr2lkrt_upd_ne (by omega), sr2lkrt_upd_ne (by omega), sr2lkrt_upd_ne (by omega),
      sr2lkrt_upd_ne (by omega), l31, hG]
  · show μ8 _ = _
    rw [e47 _ (by omega)]; exact hS4 i hi f hf
  · show μ8 _ = _
    rw [e47 _ (by omega)]; exact hK4 g (hG ▸ hg)
  · show μ8 _ = _
    rw [e47 _ (by omega)]; exact hP4 g (hG ▸ hg)
  · show μ8 _ = _
    rw [hRJ] at hc ⊢
    rw [hf8' _ (by omega), hf7 _ (Or.inl (by omega)), hf6 _ (Or.inl (by omega)), hEC5 c hc, hcoff]
  · show μ8 _ = _
    rw [hRJ, hf8' _ (by omega), hf7 _ (Or.inl (by omega)), hEO6 u (by omega), hEC5 _ (by
      have : J * u ≤ RJ := by rw [← hRJ, mul_comm]; exact Nat.mul_le_mul_right _ hu
      omega), hcoff, mul_comm]
  · show μ8 _ = _
    rw [hRJ, hf8' _ (by omega), hEI7 g (hG ▸ hg), hf6' _ (by have := hpo g (hG ▸ hg); omega)]
    exact hW4 g (hG ▸ hg)
  · show μ8 _ = _
    rw [hRJ, hPR8 t ht, hf7' _ (by omega), show REC + 7 + 8 * t = REC + 8 * t + 7 by ring,
      hS4 t ht 7 (by norm_num)]
    have hmem : S.getD t [] ∈ S := by
      rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
    have := (hin.hpl _ hmem).1
    unfold sr2h2wSP
    rw [Int.toNat_of_nonneg this]
  · show μ8 _ = _
    unfold sr2h2wEdEnd at hx
    rw [hRJ] at hx
    rcases hx with hx | hx
    · rw [e47 _ (by omega)]; exact hf4 _ (Or.inl hx)
    · rw [hf8 _ (Or.inr (by omega)), hf7 _ (Or.inr (by omega)),
        hf6 _ (Or.inr (by omega)), hf5 _ (Or.inr (by omega))]
      exact hf4 _ (Or.inr (by omega))


set_option maxHeartbeats 16000000 in
/-- **The E side.** -/
theorem sr2h2wEd_meets {lim : Limits} {P : Program} {p d : ℕ} (q : Sr2h2wEdProcs)
    (hp : P[p]? = some (sr2h2wEdBody q))
    (hSrt : P[q.srt]? = some APSPResearch.Frontier.h2q3sSortBody)
    (hF : P[q.fill]? = some sr2lkrtFillBody) (hGp : P[q.gp]? = some sr2lkrtGpBody)
    (hPsd : P[q.psd]? = some sr2lkrtPsdBody)
    (hSg : P[q.sg]? = some sr2h2wSgBody) (hEi : P[q.ei]? = some sr2h2wEiBody)
    (hStd : Std lim) (hd : d < lim.depth) {μ : ℕ → ℤ} {m REC R J w : ℕ}
    {rows : List (List ℤ)} (hin : Sr2h2wEdIn lim μ m REC R J w rows) :
    Meets lim P p d [(m : ℤ), (REC : ℤ), (R : ℤ), (J : ℤ)] μ (sr2h2wEdT m R J) fun r μ' =>
      Sr2h2wEdOut μ μ' m REC R J w rows r := by
  have hsp := hin.hsp
  have hsw := hin.hsw
  have hc := hin.hc
  unfold sr2h2wEdEnd at hsp
  obtain ⟨RJ, hRJ⟩ : ∃ t, R * J = t := ⟨_, rfl⟩
  obtain ⟨ST, hST⟩ : ∃ t, 500 * ((m + 1) * (Nat.log 2 m + 1) * (8 + 1)) = t := ⟨_, rfl⟩
  rw [hRJ] at hsp
  have ab : ∀ a : ℕ, a ≤ lim.space → |((a : ℕ) : ℤ)| ≤ lim.word := fun a ha => by
    rw [abs_le]; constructor <;> push_cast <;> omega
  have kw : ∀ c : ℕ, c ≤ 8 → ((c : ℕ) : ℤ) ≤ lim.word := fun c hc' => by push_cast; omega
  set S := APSPResearch.Frontier.h2Q3NSorted rows with hSd
  have hSl : S.length = m := (List.perm_insertionSort _ _).length_eq.trans hin.hlen
  have hrlS : ∀ r ∈ S, r.length = 8 := fun r hr =>
    hin.hrl r ((List.perm_insertionSort _ _).mem_iff.1 hr)
  have hsort := sr2lkrtSort_meets (d := d + 1) hSrt hStd hin.hlen hin.hrl hin.hseg
    (a := REC) (ws := REC + 8 * m) (by omega) (by omega)
    (by push_cast; have : ((m : ℕ) : ℤ) * 8 ≤ lim.space := by exact_mod_cast (show m * 8 ≤ lim.space by omega)
        omega)
  rw [hST] at hsort
  unfold sr2h2wEdT
  rw [hST, hRJ]
  refine Meets.of_body hp ?_
  unfold sr2h2wEdBody
  -- addresses
  refine Ends.setValThen ((REC + 8 * m : ℕ) : ℤ) ?_
    (sr2lkrt_gadd (z := ((REC + 8 * m : ℕ) : ℤ)) (sr2lkrt_gv (z := (REC : ℤ)) (by sr2lkrt_l)) (sr2lkrt_gmul (z := ((8 * m : ℕ) : ℤ)) (sr2lkrt_gk (c := 8) (kw 8 (by norm_num))) (sr2lkrt_gv (z := (m : ℤ)) (by sr2lkrt_l)) (by push_cast; ring) (ab (8 * m) (by omega))) (by push_cast; ring) (ab (REC + 8 * m) (by omega)))
    (by sr2h2w_tm)
  refine Ends.setValThen ((REC + 16 * m : ℕ) : ℤ) ?_
    (sr2lkrt_gadd (z := ((REC + 16 * m : ℕ) : ℤ)) (sr2lkrt_gv (z := ((REC + 8 * m : ℕ) : ℤ)) (by sr2lkrt_l)) (sr2lkrt_gmul (z := ((8 * m : ℕ) : ℤ)) (sr2lkrt_gk (c := 8) (kw 8 (by norm_num))) (sr2lkrt_gv (z := (m : ℤ)) (by sr2lkrt_l)) (by push_cast; ring) (ab (8 * m) (by omega))) (by push_cast; ring) (ab (REC + 16 * m) (by omega)))
    (by sr2h2w_tm)
  refine Ends.setValThen ((REC + 17 * m : ℕ) : ℤ) ?_
    (sr2lkrt_gadd (z := ((REC + 17 * m : ℕ) : ℤ)) (sr2lkrt_gv (z := ((REC + 16 * m : ℕ) : ℤ)) (by sr2lkrt_l)) (sr2lkrt_gv (z := (m : ℤ)) (by sr2lkrt_l)) (by push_cast; ring) (ab (REC + 17 * m) (by omega)))
    (by sr2h2w_tm)
  refine Ends.setValThen ((REC + 18 * m + 1 : ℕ) : ℤ) ?_
    (sr2lkrt_gadd (z := ((REC + 18 * m + 1 : ℕ) : ℤ)) (sr2lkrt_gadd (z := ((REC + 18 * m : ℕ) : ℤ)) (sr2lkrt_gv (z := ((REC + 17 * m : ℕ) : ℤ)) (by sr2lkrt_l)) (sr2lkrt_gv (z := (m : ℤ)) (by sr2lkrt_l)) (by push_cast; ring) (ab (REC + 18 * m) (by omega))) (sr2lkrt_gk (c := 1) (kw 1 (by norm_num))) (by push_cast; ring) (ab (REC + 18 * m + 1) (by omega)))
    (by sr2h2w_tm)
  refine Ends.setValThen ((RJ : ℕ) : ℤ) ?_
    (sr2lkrt_gmul (z := ((RJ : ℕ) : ℤ)) (sr2lkrt_gv (z := (R : ℤ)) (by sr2lkrt_l)) (sr2lkrt_gv (z := (J : ℤ)) (by sr2lkrt_l)) (by rw [← hRJ]; push_cast; ring) (ab RJ (by omega)))
    (by sr2h2w_tm)
  refine Ends.setValThen ((REC + 18 * m + 1 + RJ : ℕ) : ℤ) ?_
    (sr2lkrt_gadd (z := ((REC + 18 * m + 1 + RJ : ℕ) : ℤ)) (sr2lkrt_gv (z := ((REC + 18 * m + 1 : ℕ) : ℤ)) (by sr2lkrt_l)) (sr2lkrt_gv (z := ((RJ : ℕ) : ℤ)) (by sr2lkrt_l)) (by push_cast; ring) (ab (REC + 18 * m + 1 + RJ) (by omega)))
    (by sr2h2w_tm)
  refine Ends.setValThen ((REC + 22 * m + RJ + 1 : ℕ) : ℤ) ?_
    (sr2lkrt_gadd (z := ((REC + 22 * m + RJ + 1 : ℕ) : ℤ)) (sr2lkrt_gv (z := ((REC + 18 * m + 1 + RJ : ℕ) : ℤ)) (by sr2lkrt_l)) (sr2lkrt_gmul (z := ((4 * m : ℕ) : ℤ)) (sr2lkrt_gk (c := 4) (kw 4 (by norm_num))) (sr2lkrt_gv (z := (m : ℤ)) (by sr2lkrt_l)) (by push_cast; ring) (ab (4 * m) (by omega))) (by push_cast; ring) (ab (REC + 22 * m + RJ + 1) (by omega)))
    (by sr2h2w_tm)
  refine Ends.setValThen ((REC + 22 * m + 2 * RJ + 1 : ℕ) : ℤ) ?_
    (sr2lkrt_gadd (z := ((REC + 22 * m + 2 * RJ + 1 : ℕ) : ℤ)) (sr2lkrt_gv (z := ((REC + 22 * m + RJ + 1 : ℕ) : ℤ)) (by sr2lkrt_l)) (sr2lkrt_gv (z := ((RJ : ℕ) : ℤ)) (by sr2lkrt_l)) (by push_cast; ring) (ab (REC + 22 * m + 2 * RJ + 1) (by omega)))
    (by sr2h2w_tm)
  refine Ends.setValThen ((REC + 22 * m + 3 * RJ + 2 : ℕ) : ℤ) ?_
    (sr2lkrt_gadd (z := ((REC + 22 * m + 3 * RJ + 2 : ℕ) : ℤ)) (sr2lkrt_gadd (z := ((REC + 22 * m + 3 * RJ + 1 : ℕ) : ℤ)) (sr2lkrt_gv (z := ((REC + 22 * m + 2 * RJ + 1 : ℕ) : ℤ)) (by sr2lkrt_l)) (sr2lkrt_gv (z := ((RJ : ℕ) : ℤ)) (by sr2lkrt_l)) (by push_cast; ring) (ab (REC + 22 * m + 3 * RJ + 1) (by omega))) (sr2lkrt_gk (c := 1) (kw 1 (by norm_num))) (by push_cast; ring) (ab (REC + 22 * m + 3 * RJ + 2) (by omega)))
    (by sr2h2w_tm)
  refine Ends.setValThen ((REC + 22 * m + 3 * RJ + R + 3 : ℕ) : ℤ) ?_
    (sr2lkrt_gadd (z := ((REC + 22 * m + 3 * RJ + R + 3 : ℕ) : ℤ)) (sr2lkrt_gadd (z := ((REC + 22 * m + 3 * RJ + R + 2 : ℕ) : ℤ)) (sr2lkrt_gv (z := ((REC + 22 * m + 3 * RJ + 2 : ℕ) : ℤ)) (by sr2lkrt_l)) (sr2lkrt_gv (z := (R : ℤ)) (by sr2lkrt_l)) (by push_cast; ring) (ab (REC + 22 * m + 3 * RJ + R + 2) (by omega))) (sr2lkrt_gk (c := 1) (kw 1 (by norm_num))) (by push_cast; ring) (ab (REC + 22 * m + 3 * RJ + R + 3) (by omega)))
    (by sr2h2w_tm)
  refine Ends.setValThen ((REC + 23 * m + 3 * RJ + R + 3 : ℕ) : ℤ) ?_
    (sr2lkrt_gadd (z := ((REC + 23 * m + 3 * RJ + R + 3 : ℕ) : ℤ)) (sr2lkrt_gv (z := ((REC + 22 * m + 3 * RJ + R + 3 : ℕ) : ℤ)) (by sr2lkrt_l)) (sr2lkrt_gv (z := (m : ℤ)) (by sr2lkrt_l)) (by push_cast; ring) (ab (REC + 23 * m + 3 * RJ + R + 3) (by omega)))
    (by sr2h2w_tm)
  -- sort
  refine Ends.callThen hsort (fun r1 μ1 ⟨hf1, hseg1⟩ => ?_)
    (sr2lkrt_argsC (sr2lkrt_gv (by sr2lkrt_l)) (sr2lkrt_argsC (sr2lkrt_gk (c := 8) (kw 8 le_rfl))
      (sr2lkrt_argsC (sr2lkrt_gv (by sr2lkrt_l)) (sr2lkrt_argsC (sr2lkrt_gv (by sr2lkrt_l))
        sr2lkrt_argsN))))
    (by omega) (by sr2h2w_tm)
  have hrow1 : ∀ i < m, ∀ f < 8, μ1 (REC + 8 * i + f) = (S.getD i []).getD f 0 := by
    intro i hi f hf
    have hiS : i < S.length := by omega
    rw [sr2lkrt_seg_row hseg1 hrlS hiS hf]
    congr 1
    rw [List.getD_eq_getElem _ _ hiS]
  -- zero the slot counts and the zeros
  refine Ends.callThen (sr2lkrtFill_meets (d := d + 1) hF (μ := μ1) (A := REC + 18 * m + 1)
    (n := RJ) (c := 0) (e := 0) (by omega) hsw (by simp; omega)) (fun r2 μ2 ⟨_, hz2, hf2⟩ => ?_)
    (sr2lkrt_argsC (sr2lkrt_gv (by sr2lkrt_l)) (sr2lkrt_argsC (sr2lkrt_gv (by sr2lkrt_l))
      (sr2lkrt_argsC (sr2lkrt_gk (c := 0) (kw 0 (by norm_num)))
        (sr2lkrt_argsC (sr2lkrt_gk (c := 0) (kw 0 (by norm_num))) sr2lkrt_argsN))))
    (by omega) (by sr2h2w_tm)
  refine Ends.callThen (sr2lkrtFill_meets (d := d + 1) hF (μ := μ2) (A := REC + 22 * m + RJ + 1)
    (n := RJ) (c := 0) (e := 0) (by omega) hsw (by simp; omega)) (fun r3 μ3 ⟨_, hz3, hf3⟩ => ?_)
    (sr2lkrt_argsC (sr2lkrt_gv (by sr2lkrt_l)) (sr2lkrt_argsC (sr2lkrt_gv (by sr2lkrt_l))
      (sr2lkrt_argsC (sr2lkrt_gk (c := 0) (kw 0 (by norm_num)))
        (sr2lkrt_argsC (sr2lkrt_gk (c := 0) (kw 0 (by norm_num))) sr2lkrt_argsN))))
    (by omega) (by sr2h2w_tm)
  have e31 : ∀ x, x < REC + 18 * m + 1 → μ3 x = μ1 x := fun x hx =>
    (hf3 x (Or.inl (by omega))).trans (hf2 x (Or.inl hx))
  -- the group pass
  have hok := hin.hok
  have hrf := fun i (hi : i < m) => sr2h2w_row_facts hok (i := i) (show i < S.length by omega)
  have hgin : Sr2lkrtGpIn lim μ3 m REC (REC + 16 * m) (REC + 17 * m) (REC + 18 * m + 1)
      (REC + 18 * m + 1 + RJ) 0 RJ (sr2h2wSl S) (sr2h2wKk S) := by
    refine ⟨⟨by omega, by omega, by omega, by omega, by omega⟩, hsw, fun i hi => ?_,
      fun i hi r hr => ?_, fun i hi => ?_, fun s hs => ?_⟩
    · obtain ⟨w0, -, w3, wk, -⟩ := hrf i hi
      refine ⟨?_, ?_, by rw [← hRJ]; exact hin.hslot i hi, ?_⟩
      · rw [e31 _ (by omega), show REC + 8 * i = REC + 8 * i + 0 by ring,
          hrow1 i hi 0 (by norm_num), w0]
      · rw [e31 _ (by omega), hrow1 i hi 3 (by norm_num), w3]
      · have := hin.hW
        have : ((sr2h2wKk S i : ℕ) : ℤ) < ((2 ^ w : ℕ) : ℤ) := by exact_mod_cast wk
        omega
    · have hmem : S.getD i [] ∈ S := by
        rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
      rw [e31 _ (by omega), show REC + 8 * i + 4 + r = REC + 8 * i + (4 + r) by ring,
        hrow1 i hi _ (by omega)]
      exact hin.hpay _ hmem _ (by omega) (by omega)
    · have hmem : S.getD i [] ∈ S := by
        rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
      rw [e31 _ (by omega), hrow1 i hi 7 (by norm_num)]
      obtain ⟨a1, a2⟩ := hin.hpl _ hmem
      exact ⟨a1, by push_cast; omega⟩
    · rw [hf3 _ (Or.inl (by omega)), hz2 s hs]; simp
  refine Ends.callThen (sr2lkrtGp_meets (d := d + 1) hGp hgin) (fun r4 μ4 ⟨hr4, ⟨⟨hKs, hCs⟩, _, _,
      hf4⟩, hgm⟩ => ?_)
    (sr2lkrt_argsC (sr2lkrt_gv (by sr2lkrt_l)) (sr2lkrt_argsC (sr2lkrt_gv (by sr2lkrt_l))
      (sr2lkrt_argsC (sr2lkrt_gv (by sr2lkrt_l)) (sr2lkrt_argsC (sr2lkrt_gv (by sr2lkrt_l))
        (sr2lkrt_argsC (sr2lkrt_gv (by sr2lkrt_l)) (sr2lkrt_argsC (sr2lkrt_gv (by sr2lkrt_l))
          (sr2lkrt_argsC (sr2lkrt_gk (c := 0) (kw 0 (by norm_num))) sr2lkrt_argsN)))))))
    (by omega) (by sr2h2w_tm)
  -- group facts
  have hzm : Sr2lkrtMono (sr2h2wSZ (2 ^ w) S) S.length := hSl ▸ hin.hzm
  have hK : ∀ i < S.length, sr2lkrtSt (sr2h2wSl S) (sr2h2wKk S) i →
      μ4 (REC + 16 * m + sr2lkrtGc (sr2h2wSl S) (sr2h2wKk S) i) = sr2h2wKk S i ∧
      μ4 (REC + 17 * m + sr2lkrtGc (sr2h2wSl S) (sr2h2wKk S) i) = i :=
    fun i hi hs => hKs i (by omega) hs
  have hGm' : μ4 (REC + 17 * m + sr2lkrtGc (sr2h2wSl S) (sr2h2wKk S) S.length) = S.length := by
    rw [hSl]; exact hgm
  obtain ⟨hc4, hK4, hP4⟩ := sr2h2w_keys hzm hok hK hGm'
  have e41 : ∀ x, x < REC + 16 * m → μ4 x = μ1 x := fun x hx =>
    (hf4 x (Or.inl hx)).trans (e31 x (by omega))
  have hW4 := sr2h2w_ei hzm hok (μ := μ4) (REC := REC) (GOFF := REC + 17 * m)
    (fun i hi => by
      rw [e41 _ (by omega), show REC + 1 + 8 * i = REC + 8 * i + 1 by ring]
      exact hrow1 i (by omega) 1 (by norm_num))
    (fun i hi hs => (hK i hi hs).2) hGm' hP4
  have hco := fun c => sr2h2w_coff (w := w) hzm hok c
  rw [hSl] at hc4 hK4 hP4 hW4 hco
  refine sr2h2w_edTail_ends q hPsd hSg hEi hd hin (L := Function.update _ 31 r4)
    ⟨by sr2lkrt_l, by sr2lkrt_l, by sr2lkrt_l, by sr2lkrt_l, by sr2lkrt_l, by sr2lkrt_l,
      by rw [hRJ]; sr2lkrt_l, by rw [hRJ]; sr2lkrt_l, by rw [hRJ]; sr2lkrt_l,
      by rw [hRJ]; sr2lkrt_l, by rw [hRJ]; sr2lkrt_l, by rw [hRJ]; sr2lkrt_l,
      by rw [Function.update_self, hr4, hc4]⟩
    (fun i hi f hf => by rw [e41 _ (by omega)]; exact hrow1 i hi f hf)
    (fun s hs => by
      rw [hRJ] at hs ⊢
      rw [hf4 _ (Or.inr (by omega)), hz3 s hs]; simp)
    (fun s hs => by rw [hRJ] at hs; exact hCs s hs) hK4 hP4 hW4 hco
    (fun x hx => by
      rw [hRJ] at hx
      rcases hx with hx | hx
      · rw [e41 _ (by omega)]
        exact (hf1 x (Or.inl hx) (Or.inl (by omega)))
      · rw [hf4 x (Or.inr (by omega)), hf3 x (Or.inr (by omega)), hf2 x (Or.inr (by omega))]
        exact hf1 x (Or.inr (by omega)) (Or.inr (by omega)))
    (by sr2h2w_tm)

end tail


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
# Hub planner, piece materializer: facts about the loop records (`ModSr2Hub2PlanWEdIn`)

Prefix `sr2h2w`. `sr2h2wRD_rowfacts`: from `Sr2h2wRecIn`, every record row has length 8, the
row shape of `Sr2h2wRowOK`, a slot below `R·J`, payload words and pool id in word range.
-/

namespace APSPResearch.Modular.SharedRows

open Light

theorem sr2h2wRD_rowfacts {lim : Limits} {μ : ℕ → ℤ} {R IO IJ ID ISH IP COLS DON n REC : ℕ}
    {D : Sr2h2wRD} (hin : Sr2h2wRecIn lim μ R IO IJ ID ISH IP COLS DON n REC D)
    (hn3 : ((n * n * n : ℕ) : ℤ) ≤ lim.word) {x : List ℤ} (hx : x ∈ D.recs R) :
    x.length = 8 ∧ Sr2h2wRowOK D.J D.W x ∧ (x.getD 0 0).toNat < R * D.J ∧
      (∀ f, 4 ≤ f → f < 7 → |x.getD f 0| ≤ lim.word) ∧ 0 ≤ x.getD 7 0 ∧
      x.getD 7 0 ≤ lim.word := by
  obtain ⟨r, hr, u, hu, h0, rfl⟩ := D.mem_recs hx
  obtain ⟨-, -, -, -, hj, hv, hs, hp⟩ := hin.hinc r hr u hu
  obtain ⟨hcl, hcn⟩ := hin.hcol _ hj
  obtain ⟨-, hdk⟩ := hin.hdon _ hv _ hcn
  have h1 : D.dk (D.off r + u) < D.W := by
    have := hdk h0; exact_mod_cast this
  have hW := hin.hW
  refine ⟨rfl, D.row_ok hj h0 (by exact_mod_cast h1) hs, ?_, fun f hf4 hf7 => ?_, ?_, ?_⟩
  · simp only [Sr2h2wRD.row, List.getD_cons_zero]
    rw [Int.toNat_natCast]
    have : r * D.J + D.jj (D.off r + u) < R * D.J := by
      have : (r + 1) * D.J ≤ R * D.J := Nat.mul_le_mul_right _ hr
      rw [add_mul] at this; omega
    exact this
  · have hnn : n ≤ n * n * n := by
      have : 0 < n := by omega
      nlinarith [Nat.mul_le_mul_left n (Nat.mul_le_mul this this)]
    have hnw : (n : ℤ) ≤ lim.word := le_trans (by exact_mod_cast hnn) hn3
    have hdw : D.dk (D.off r + u) ≤ lim.word := by omega
    interval_cases f <;> simp only [Sr2h2wRD.row, List.getD_cons_succ, List.getD_cons_zero] <;>
      rw [abs_le] <;> constructor <;> (try push_cast) <;> omega
  · simp only [Sr2h2wRD.row, List.getD_cons_succ, List.getD_cons_zero]; positivity
  · simpa only [Sr2h2wRD.row, List.getD_cons_succ, List.getD_cons_zero] using hp

/-- **The E-side input** from the record loop input and its output. -/
theorem sr2h2wRD_edIn {lim : Limits} {μ μ1 : ℕ → ℤ} {R IO IJ ID ISH IP COLS DON n REC w : ℕ}
    {D : Sr2h2wRD} (hin : Sr2h2wRecIn lim μ R IO IJ ID ISH IP COLS DON n REC D)
    (hn3 : ((n * n * n : ℕ) : ℤ) ≤ lim.word) (hWw : D.W = 2 ^ w)
    (hseg : Seg μ1 REC (D.recs R).flatten)
    (hzm : Sr2lkrtMono (sr2h2wSZ (2 ^ w) (APSPResearch.Frontier.h2Q3NSorted (D.recs R)))
      (D.recs R).length)
    (hsp : sr2h2wEdEnd (D.recs R).length REC R D.J + 8 ≤ lim.space) :
    Sr2h2wEdIn lim μ1 (D.recs R).length REC R D.J w (D.recs R) := by
  have hperm : (APSPResearch.Frontier.h2Q3NSorted (D.recs R)).Perm (D.recs R) :=
    List.perm_insertionSort _ _
  have hmem : ∀ x ∈ APSPResearch.Frontier.h2Q3NSorted (D.recs R), x ∈ D.recs R :=
    fun x hx => hperm.mem_iff.1 hx
  have hf := fun x (hx : x ∈ D.recs R) => sr2h2wRD_rowfacts hin hn3 hx
  have hW := hin.hW
  refine ⟨rfl, fun r hr => (hf r hr).1, hseg, hzm, fun x hx => ?_, fun i hi => ?_,
    fun x hx f h4 h7 => (hf x (hmem x hx)).2.2.2.1 f h4 h7, fun x hx => ?_, ?_, hsp, hin.hsw, hin.hc⟩
  · have := (hf x (hmem x hx)).2.1; rw [hWw] at this; exact this
  · have hl : i < (APSPResearch.Frontier.h2Q3NSorted (D.recs R)).length := by
      rw [hperm.length_eq]; exact hi
    have := (hf _ (hmem _ (List.getD_eq_getElem _ [] hl ▸ List.getElem_mem hl))).2.2.1
    simpa [sr2h2wSl, hin.hW] using this
  · exact ⟨(hf x (hmem x hx)).2.2.2.2.1, (hf x (hmem x hx)).2.2.2.2.2⟩
  · rw [← hWw]; have := hW.2; have h0 := hW.1
    have : (D.W : ℤ) ≤ lim.word := by omega
    exact_mod_cast this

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
# Hub planner, piece materializer: the child L side (`ModSr2Hub2PlanWLo`)

Prefix `sr2h2w`. **`sr2h2wLo_meets`**: over the `R·I` cells `c = r'·I + i'` in row-major order,
`LO[c] = cnt`; `d = DENSE[ROWV[r']·n + SLAB[i']]`; if `d ≥ 0` then `LV[cnt] = d`, `cnt += 1`.
Finally `LO[R·I] = cnt`, returned. Args `[R, I, n, ROWV, SLAB, DENSE, LO, LV]`; locals `8` cnt,
`9` r', `10` i', `11` d.

The count after `c` cells is `sr2lkrtCnt (sr2h2wLoNN …) c` (`sr2h2wLoC`).
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

def sr2h2wLoCell : Stmt :=
  .store (v 6 +' v 9 *' v 1 +' v 10) (v 8) ;;
  .set 11 (M (v 5 +' M (v 3 +' v 9) *' v 2 +' M (v 4 +' v 10))) ;;
  .ite (v 11 <' k 0) .skip (.store (v 7 +' v 8) (v 11) ;; .set 8 (v 8 +' k 1))

def sr2h2wLoBody : Stmt :=
  .set 8 (k 0) ;; Stmt.for 9 (v 0) (Stmt.for 10 (v 1) sr2h2wLoCell) ;;
  .store (v 6 +' v 0 *' v 1) (v 8) ;; .set 0 (v 8)

def sr2h2wLoA (R I n ROWV SLAB DENSE LO LV : ℕ) : List ℤ :=
  [(R : ℤ), (I : ℤ), (n : ℤ), (ROWV : ℤ), (SLAB : ℤ), (DENSE : ℤ), (LO : ℤ), (LV : ℤ)]

/-- Time of the L side. -/
def sr2h2wLoT (R I : ℕ) : ℕ := 70 * (R * I) + 60 * R + 80

/-- The dense value of cell `c`. -/
def sr2h2wLoV (μ : ℕ → ℤ) (I n DENSE : ℕ) (vr sl : ℕ → ℕ) (c : ℕ) : ℤ :=
  μ (DENSE + vr (c / I) * n + sl (c % I))

/-- Cell `c` is nonempty. -/
def sr2h2wLoNN (μ : ℕ → ℤ) (I n DENSE : ℕ) (vr sl : ℕ → ℕ) (c : ℕ) : Prop :=
  0 ≤ sr2h2wLoV μ I n DENSE vr sl c

instance (μ : ℕ → ℤ) (I n DENSE : ℕ) (vr sl : ℕ → ℕ) :
    DecidablePred (sr2h2wLoNN μ I n DENSE vr sl) := fun c => by
  unfold sr2h2wLoNN; infer_instance

/-- Nonempty cells before `c`. -/
def sr2h2wLoC (μ : ℕ → ℤ) (I n DENSE : ℕ) (vr sl : ℕ → ℕ) (c : ℕ) : ℕ :=
  sr2lkrtCnt (sr2h2wLoNN μ I n DENSE vr sl) c

/-- Inputs. -/
structure Sr2h2wLoIn (lim : Limits) (μ : ℕ → ℤ) (R I n ROWV SLAB DENSE LO LV : ℕ)
    (vr sl : ℕ → ℕ) : Prop where
  hvr : ∀ r < R, μ (ROWV + r) = vr r ∧ vr r < n
  hsl : ∀ i < I, μ (SLAB + i) = sl i ∧ sl i < n
  hd : ∀ v < n, ∀ i < n, 0 ≤ μ (DENSE + v * n + i) → μ (DENSE + v * n + i) ≤ lim.word
  hout : ∀ x, ((∃ r < R, x = ROWV + r) ∨ (∃ i < I, x = SLAB + i) ∨
      (∃ v < n, ∃ i < n, x = DENSE + v * n + i)) →
    (x < LO ∨ LO + R * I + 1 ≤ x) ∧ (x < LV ∨ LV + R * I ≤ x) ∧ x < lim.space
  hsp : LO + R * I + 1 ≤ LV ∧ LV + R * I ≤ lim.space ∧ DENSE + n * n ≤ lim.space
  hRs : R ≤ lim.space
  hsw : (lim.space : ℤ) ≤ lim.word
  hc : (100 : ℤ) ≤ lim.word

/-- The memory after `c` cells. -/
def Sr2h2wLoMem (μ μc : ℕ → ℤ) (I n DENSE LO LV : ℕ) (vr sl : ℕ → ℕ) (c : ℕ) : Prop :=
  (∀ c' < c, μc (LO + c') = sr2h2wLoC μ I n DENSE vr sl c') ∧
    (∀ c' < c, sr2h2wLoNN μ I n DENSE vr sl c' →
      μc (LV + sr2h2wLoC μ I n DENSE vr sl c') = sr2h2wLoV μ I n DENSE vr sl c') ∧
    ∀ x, (x < LO ∨ LO + c ≤ x) → (x < LV ∨ LV + sr2h2wLoC μ I n DENSE vr sl c ≤ x) → μc x = μ x

theorem sr2h2w_loC_le (μ : ℕ → ℤ) (I n DENSE : ℕ) (vr sl : ℕ → ℕ) (c : ℕ) :
    sr2h2wLoC μ I n DENSE vr sl c ≤ c := by
  unfold sr2h2wLoC sr2lkrtCnt
  exact (card_filter_le _ _).trans (card_range c).le

theorem sr2h2w_loC_mono (μ : ℕ → ℤ) (I n DENSE : ℕ) (vr sl : ℕ → ℕ) {c c' : ℕ} (h : c ≤ c') :
    sr2h2wLoC μ I n DENSE vr sl c ≤ sr2h2wLoC μ I n DENSE vr sl c' := by
  unfold sr2h2wLoC sr2lkrtCnt
  exact card_le_card (filter_subset_filter _ (range_subset_range.2 h))

theorem sr2h2w_divI {r i I : ℕ} (hi : i < I) : (r * I + i) / I = r ∧ (r * I + i) % I = i := by
  have h := sr2h2w_divmod (W := I) (s := r) hi
  exact h

section blk

variable {lim : Limits}

theorem sr2h2w_loA_l {loc : ℕ → ℤ} {R I n ROWV SLAB DENSE LO LV : ℕ}
    (hl : ∀ i < 8, loc i = (sr2h2wLoA R I n ROWV SLAB DENSE LO LV).getD i 0) :
    loc 0 = R ∧ loc 1 = I ∧ loc 2 = n ∧ loc 3 = ROWV ∧ loc 4 = SLAB ∧ loc 5 = DENSE ∧
      loc 6 = LO ∧ loc 7 = LV :=
  ⟨hl 0 (by norm_num), hl 1 (by norm_num), hl 2 (by norm_num), hl 3 (by norm_num),
    hl 4 (by norm_num), hl 5 (by norm_num), hl 6 (by norm_num), hl 7 (by norm_num)⟩

set_option maxHeartbeats 8000000 in
/-- **One cell** `c = r·I + i`. -/
theorem sr2h2w_lc_runs {μ : ℕ → ℤ} {R I n ROWV SLAB DENSE LO LV : ℕ} {vr sl : ℕ → ℕ}
    (hin : Sr2h2wLoIn lim μ R I n ROWV SLAB DENSE LO LV vr sl) {loc μc : ℕ → ℤ}
    (hl : ∀ i < 8, loc i = (sr2h2wLoA R I n ROWV SLAB DENSE LO LV).getD i 0)
    {r i : ℕ} (hr : r < R) (hi : i < I) (h9 : loc 9 = r) (h10 : loc 10 = i)
    (h8 : loc 8 = sr2h2wLoC μ I n DENSE vr sl (r * I + i))
    (hm : Sr2h2wLoMem μ μc I n DENSE LO LV vr sl (r * I + i)) :
    sr2h2wLoCell.Runs lim ⟨loc, μc⟩ fun σ' => (∀ j < 11, j ≠ 8 → σ'.loc j = loc j) ∧
      σ'.loc 8 = sr2h2wLoC μ I n DENSE vr sl (r * I + i + 1) ∧
      Sr2h2wLoMem μ σ'.mem I n DENSE LO LV vr sl (r * I + i + 1) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := sr2h2w_loA_l hl
  obtain ⟨hs1, hs2, hs3⟩ := hin.hsp
  have hsw := hin.hsw
  have hc := hin.hc
  set c := r * I + i with hcd
  have hcRI : c < R * I := by
    have : (r + 1) * I ≤ R * I := Nat.mul_le_mul_right _ hr
    rw [add_mul] at this; omega
  have hCc := sr2h2w_loC_le μ I n DENSE vr sl c
  have hCs : sr2h2wLoC μ I n DENSE vr sl (c + 1) = sr2h2wLoC μ I n DENSE vr sl c +
      if sr2h2wLoNN μ I n DENSE vr sl c then 1 else 0 := sr2lkrtCnt_succ _ c
  obtain ⟨hvr, hvn⟩ := hin.hvr r hr
  obtain ⟨hsl, hsn⟩ := hin.hsl i hi
  obtain ⟨o1, o1', s1⟩ := hin.hout (ROWV + r) (Or.inl ⟨r, hr, rfl⟩)
  obtain ⟨o2, o2', s2⟩ := hin.hout (SLAB + i) (Or.inr (Or.inl ⟨i, hi, rfl⟩))
  obtain ⟨o3, o3', s3⟩ := hin.hout (DENSE + vr r * n + sl i)
    (Or.inr (Or.inr ⟨vr r, hvn, sl i, hsn, rfl⟩))
  have hdiv := sr2h2w_divI (r := r) hi
  have hV : sr2h2wLoV μ I n DENSE vr sl c = μ (DENSE + vr r * n + sl i) := by
    unfold sr2h2wLoV; rw [hcd, hdiv.1, hdiv.2]
  have ab := fun a (ha : a ≤ lim.space) => sr2h2w_abs (lim := lim) ha hsw
  have hvn' : vr r * n ≤ n * n := Nat.mul_le_mul_right _ hvn.le
  have hRIs : R * I ≤ lim.space := by omega
  have hrI : r * I ≤ R * I := Nat.mul_le_mul_right _ hr.le
  -- store LO[c]
  unfold sr2h2wLoCell
  refine Stmt.Runs.seq (sr2lkrt_rstore (LO + c) (sr2h2wLoC μ I n DENSE vr sl c)
    (sr2lkrt_gadd (z := ((LO + c : ℕ) : ℤ))
      (sr2lkrt_gadd (z := ((LO + r * I : ℕ) : ℤ)) (sr2lkrt_gv h6)
        (sr2lkrt_gmul (z := ((r * I : ℕ) : ℤ)) (sr2lkrt_gv h9) (sr2lkrt_gv h1)
          (by push_cast; ring) (ab (r * I) (by omega)))
        (by push_cast; ring) (ab (LO + r * I) (by omega)))
      (sr2lkrt_gv h10) (by rw [hcd]; push_cast; ring) (ab (LO + c) (by omega)))
    (sr2lkrt_gv h8) (by omega) ?_)
  set μ1 := Function.update μc (LO + c) (sr2h2wLoC μ I n DENSE vr sl c) with hμ1
  have rd : ∀ x, (x < LO ∨ LO + R * I + 1 ≤ x) → (x < LV ∨ LV + R * I ≤ x) → μ1 x = μ x := by
    intro x a1 a2
    rw [hμ1, sr2lkrt_upd_ne (by omega)]
    exact hm.2.2 x (by omega) (by omega)
  have m1 := (rd _ o1 o1').trans hvr
  have m2 := (rd _ o2 o2').trans hsl
  have m3 := rd _ o3 o3'
  refine Stmt.Runs.seq (sr2lkrt_rset (μ (DENSE + vr r * n + sl i)) (sr2lkrt_gM
    (sr2lkrt_gadd (z := ((DENSE + vr r * n + sl i : ℕ) : ℤ))
      (sr2lkrt_gadd (z := ((DENSE + vr r * n : ℕ) : ℤ)) (sr2lkrt_gv h5)
        (sr2lkrt_gmul (z := ((vr r * n : ℕ) : ℤ))
          (sr2lkrt_gM (sr2lkrt_gadd (z := ((ROWV + r : ℕ) : ℤ)) (sr2lkrt_gv h3) (sr2lkrt_gv h9)
            (by push_cast; ring) (ab (ROWV + r) s1.le)) s1 m1)
          (sr2lkrt_gv h2) (by push_cast; ring) (ab (vr r * n) (by omega)))
        (by push_cast; ring) (ab (DENSE + vr r * n) (by omega)))
      (sr2lkrt_gM (sr2lkrt_gadd (z := ((SLAB + i : ℕ) : ℤ)) (sr2lkrt_gv h4) (sr2lkrt_gv h10)
        (by push_cast; ring) (ab (SLAB + i) s2.le)) s2 m2)
      (by push_cast; ring) (ab (DENSE + vr r * n + sl i) s3.le)) s3 m3) ?_)
  set L2 := Function.update loc 11 (μ (DENSE + vr r * n + sl i)) with hL2
  have l : ∀ j, j ≠ 11 → L2 j = loc j := fun j hj => by rw [hL2]; sr2h2w_l
  have l11 : L2 11 = μ (DENSE + vr r * n + sl i) := by rw [hL2]; sr2h2w_l
  have hsafe : (v 11 <' k 0).Safe lim ⟨L2, μ1⟩ := ⟨trivial, (sr2lkrt_gk (c := 0) (by omega)).1⟩
  have hLOc : ∀ c' < c + 1, μ1 (LO + c') = sr2h2wLoC μ I n DENSE vr sl c' := by
    intro c' hc'
    rcases Nat.lt_succ_iff_lt_or_eq.1 hc' with h | rfl
    · rw [hμ1, sr2lkrt_upd_ne (by omega)]; exact hm.1 c' h
    · rw [hμ1, sr2lkrt_upd_eq rfl]
  by_cases hneg : μ (DENSE + vr r * n + sl i) < 0
  · have hnn : ¬ sr2h2wLoNN μ I n DENSE vr sl c := by
      unfold sr2h2wLoNN; rw [hV]; omega
    rw [if_neg hnn, add_zero] at hCs
    refine Stmt.Runs.ite_pos ⟨trivial, ?_⟩ (by show L2 11 < (0 : ℤ); rw [l11]; exact hneg) hsafe
    show (∀ j < 11, j ≠ 8 → L2 j = loc j) ∧ L2 8 = (sr2h2wLoC μ I n DENSE vr sl (c + 1) : ℤ) ∧
      Sr2h2wLoMem μ μ1 I n DENSE LO LV vr sl (c + 1)
    refine ⟨fun j hj _ => l j (by omega), by rw [l 8 (by omega), h8, hCs], hLOc, ?_, ?_⟩
    · intro c' hc' hn
      rcases Nat.lt_succ_iff_lt_or_eq.1 hc' with h | rfl
      · have := sr2h2w_loC_le μ I n DENSE vr sl c'
        have := sr2h2w_loC_mono μ I n DENSE vr sl h.le
        rw [hμ1, sr2lkrt_upd_ne (by omega)]; exact hm.2.1 c' h hn
      · exact absurd hn hnn
    · intro x a1 a2
      rw [hCs] at a2
      rw [hμ1, sr2lkrt_upd_ne (by omega)]
      exact hm.2.2 x (by omega) a2
  · push_neg at hneg
    have hnn : sr2h2wLoNN μ I n DENSE vr sl c := by unfold sr2h2wLoNN; rw [hV]; exact hneg
    rw [if_pos hnn] at hCs
    have hdw := hin.hd _ hvn _ hsn hneg
    refine Stmt.Runs.ite_neg ?_ (by show ¬ L2 11 < (0 : ℤ); rw [l11]; exact not_lt.2 hneg) hsafe
    refine Stmt.Runs.seq (sr2lkrt_rstore (LV + sr2h2wLoC μ I n DENSE vr sl c)
      (μ (DENSE + vr r * n + sl i))
      (sr2lkrt_gadd (sr2lkrt_gv ((l 7 (by omega)).trans h7)) (sr2lkrt_gv ((l 8 (by omega)).trans h8))
        (by push_cast; ring) (ab _ (by omega))) (sr2lkrt_gv l11) (by omega) ?_)
    refine sr2lkrt_rset ((sr2h2wLoC μ I n DENSE vr sl c : ℤ) + 1) (sr2lkrt_gadd
      (sr2lkrt_gv ((l 8 (by omega)).trans h8)) (sr2lkrt_gk (c := 1) (by omega)) rfl
      (by rw [abs_le]; constructor <;> push_cast <;> omega)) ?_
    refine ⟨fun j hj h8' => ?_, ?_, ?_, ?_, ?_⟩
    · show Function.update L2 8 _ j = _
      rw [sr2lkrt_upd_ne h8', l j (by omega)]
    · show Function.update L2 8 ((sr2h2wLoC μ I n DENSE vr sl c : ℤ) + 1) 8 =
        ((sr2h2wLoC μ I n DENSE vr sl (c + 1) : ℕ) : ℤ)
      rw [Function.update_self, hCs]; push_cast; ring
    · intro c' hc'
      show Function.update μ1 _ _ _ = _
      rw [sr2lkrt_upd_ne (by have := sr2h2w_loC_le μ I n DENSE vr sl c; omega)]
      exact hLOc c' hc'
    · intro c' hc' hn
      show Function.update μ1 _ _ _ = _
      rcases Nat.lt_succ_iff_lt_or_eq.1 hc' with h | rfl
      · have h1' : sr2h2wLoC μ I n DENSE vr sl (c' + 1) ≤ sr2h2wLoC μ I n DENSE vr sl c :=
          sr2h2w_loC_mono μ I n DENSE vr sl h
        have h2' : sr2h2wLoC μ I n DENSE vr sl (c' + 1) = sr2h2wLoC μ I n DENSE vr sl c' + 1 := by
          rw [show sr2h2wLoC μ I n DENSE vr sl (c' + 1) = _ from sr2lkrtCnt_succ _ c', if_pos hn]
          rfl
        have := sr2h2w_loC_le μ I n DENSE vr sl c'
        rw [sr2lkrt_upd_ne (by omega), hμ1, sr2lkrt_upd_ne (by omega)]
        exact hm.2.1 c' h hn
      · rw [sr2lkrt_upd_eq rfl, hV]
    · intro x a1 a2
      show Function.update μ1 _ _ _ = _
      rw [hCs] at a2
      rw [sr2lkrt_upd_ne (by omega), hμ1, sr2lkrt_upd_ne (by omega)]
      exact hm.2.2 x (by omega) (by omega)

theorem sr2h2w_lc_cost : sr2h2wLoCell.blockCost ≤ 45 := by
  simp [sr2h2wLoCell, Stmt.blockCost, Expr.cost, Cond.cost]

set_option maxHeartbeats 8000000 in
/-- **One row** `r` of cells. -/
theorem sr2h2w_lrow_ends {P : Program} {d : ℕ} {μ : ℕ → ℤ} {R I n ROWV SLAB DENSE LO LV : ℕ}
    {vr sl : ℕ → ℕ} (hin : Sr2h2wLoIn lim μ R I n ROWV SLAB DENSE LO LV vr sl) {loc μc : ℕ → ℤ}
    (hl : ∀ i < 8, loc i = (sr2h2wLoA R I n ROWV SLAB DENSE LO LV).getD i 0)
    {r : ℕ} (hr : r < R) (h9 : loc 9 = r) (h8 : loc 8 = sr2h2wLoC μ I n DENSE vr sl (r * I))
    (hm : Sr2h2wLoMem μ μc I n DENSE LO LV vr sl (r * I)) :
    Ends lim P d (Stmt.for 10 (v 1) sr2h2wLoCell) ⟨loc, μc⟩ (70 * I + 20) fun σ' =>
      (∀ i < 8, σ'.loc i = (sr2h2wLoA R I n ROWV SLAB DENSE LO LV).getD i 0) ∧
      σ'.loc 9 = r ∧ σ'.loc 8 = sr2h2wLoC μ I n DENSE vr sl ((r + 1) * I) ∧
      Sr2h2wLoMem μ σ'.mem I n DENSE LO LV vr sl ((r + 1) * I) := by
  obtain ⟨-, h1, -⟩ := sr2h2w_loA_l hl
  have hsw := hin.hsw
  obtain ⟨hs1, hs2, -⟩ := hin.hsp
  have hIw : (I : ℤ) ≤ lim.word := by
    have : I ≤ lim.space := by
      have : 1 * I ≤ R * I := Nat.mul_le_mul_right _ (by omega)
      omega
    have : (I : ℤ) ≤ lim.space := by exact_mod_cast this
    omega
  let Iv : ℕ → State → Prop := fun u σ => ∃ (L μ' : ℕ → ℤ), σ = ⟨L, μ'⟩ ∧
    (∀ i < 8, L i = (sr2h2wLoA R I n ROWV SLAB DENSE LO LV).getD i 0) ∧
    L 9 = r ∧ L 8 = sr2h2wLoC μ I n DENSE vr sl (r * I + u) ∧
    Sr2h2wLoMem μ μ' I n DENSE LO LV vr sl (r * I + u)
  have hb := sr2h2w_lc_cost
  refine Ends.forVar Iv I (fun _ => 45) ?start ?round ?done ?bound hIw ?_
  case start =>
    refine ⟨_, μc, rfl, fun i hi => ?_, ?_, ?_, hm⟩
    · sr2h2w_l; exact hl i hi
    · sr2h2w_l; exact h9
    · sr2h2w_l; exact h8
  case round =>
    rintro u σ hu hc10 ⟨L, μ', rfl, hL, hL9, hL8, hm'⟩
    refine Ends.block ((sr2h2w_lc_runs hin hL hr hu hL9 hc10 hL8 hm').mono ?_) (by omega)
    rintro σ' ⟨a, b, c⟩
    refine ⟨(a 10 (by norm_num) (by norm_num)).trans hc10, _, _, rfl, fun i hi => ?_, ?_, ?_, c⟩
    · sr2h2w_l; exact (a i (by omega) (by omega)).trans (hL i hi)
    · sr2h2w_l; exact (a 9 (by omega) (by omega)).trans hL9
    · sr2h2w_l; exact b
  case done =>
    rintro σ - ⟨L, μ', rfl, hL, hL9, hL8, hm'⟩
    rw [show (r + 1) * I = r * I + I by ring]
    exact ⟨hL, hL9, hL8, hm'⟩
  case bound =>
    rintro u σ - - ⟨L, μ', rfl, hL, -⟩
    exact ⟨trivial, by show L 1 = _; exact (sr2h2w_loA_l hL).2.1⟩
  · simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, Expr.cost]
    omega

set_option maxHeartbeats 8000000 in
/-- **The L side.** -/
theorem sr2h2wLo_meets {P : Program} {p d : ℕ} (hp : P[p]? = some sr2h2wLoBody) {μ : ℕ → ℤ}
    {R I n ROWV SLAB DENSE LO LV : ℕ} {vr sl : ℕ → ℕ}
    (hin : Sr2h2wLoIn lim μ R I n ROWV SLAB DENSE LO LV vr sl) :
    Meets lim P p d (sr2h2wLoA R I n ROWV SLAB DENSE LO LV) μ (sr2h2wLoT R I) fun r μ' =>
      r = (sr2h2wLoC μ I n DENSE vr sl (R * I) : ℤ) ∧
      (∀ c ≤ R * I, μ' (LO + c) = sr2h2wLoC μ I n DENSE vr sl c) ∧
      (∀ c < R * I, sr2h2wLoNN μ I n DENSE vr sl c →
        μ' (LV + sr2h2wLoC μ I n DENSE vr sl c) = sr2h2wLoV μ I n DENSE vr sl c) ∧
      ∀ x, (x < LO ∨ LO + R * I + 1 ≤ x) →
        (x < LV ∨ LV + sr2h2wLoC μ I n DENSE vr sl (R * I) ≤ x) → μ' x = μ x := by
  refine Meets.of_body hp ?_
  have hsw := hin.hsw
  have hc := hin.hc
  obtain ⟨hs1, hs2, -⟩ := hin.hsp
  have hRw : (R : ℤ) ≤ lim.word := by
    have : (R : ℤ) ≤ lim.space := by exact_mod_cast hin.hRs
    omega
  have hRI : R * I ≤ lim.space := by omega
  have ab := fun a (ha : a ≤ lim.space) => sr2h2w_abs (lim := lim) ha hsw
  let Jv : ℕ → State → Prop := fun r σ => ∃ (L μ' : ℕ → ℤ), σ = ⟨L, μ'⟩ ∧
    (∀ i < 8, L i = (sr2h2wLoA R I n ROWV SLAB DENSE LO LV).getD i 0) ∧
    L 8 = sr2h2wLoC μ I n DENSE vr sl (r * I) ∧
    Sr2h2wLoMem μ μ' I n DENSE LO LV vr sl (r * I)
  unfold sr2h2wLoBody
  refine Ends.setValThen 0 ?_ (sr2lkrt_gk (c := 0) (by omega)) (by simp [Expr.cost, sr2h2wLoT])
  refine Ends.next (70 * (R * I) + 50 * R + 6)
    (Ends.forVar Jv R (fun _ => 70 * I + 20) ?start ?round ?done ?bound hRw ?time)
    (by simp [Expr.cost, sr2h2wLoT]; omega)
  case start =>
    refine ⟨_, μ, rfl, fun i hi => ?_, ?_, ⟨fun c hc => by simp at hc, fun c hc => by simp at hc,
      fun _ _ _ => rfl⟩⟩
    · sr2h2w_l; rfl
    · sr2h2w_l; simp [sr2h2wLoC, sr2lkrtCnt]
  case round =>
    rintro r σ hr hc9 ⟨L, μ', rfl, hL, hL8, hm⟩
    refine (sr2h2w_lrow_ends hin hL hr hc9 hL8 hm).mono le_rfl ?_
    rintro σ' ⟨a, b, c, e⟩
    refine ⟨b, _, _, rfl, fun i hi => ?_, ?_, e⟩
    · sr2h2w_l; exact a i hi
    · sr2h2w_l; exact c
  case done =>
    rintro σ - ⟨L, μ', rfl, hL, hL8, hm⟩
    obtain ⟨l0, l1, -, -, -, -, l6, -⟩ := sr2h2w_loA_l hL
    have hC := sr2h2w_loC_le μ I n DENSE vr sl (R * I)
    have ga : (v 6 +' v 0 *' v 1).Gives lim ⟨L, μ'⟩ ((LO + R * I : ℕ) : ℤ) :=
      sr2lkrt_gadd (sr2lkrt_gv l6) (sr2lkrt_gmul (z := ((R * I : ℕ) : ℤ)) (sr2lkrt_gv l0)
        (sr2lkrt_gv l1) (by push_cast; ring) (ab (R * I) hRI)) (by push_cast; ring)
        (ab (LO + R * I) (by omega))
    have ge : (v 8).Gives lim ⟨L, μ'⟩ (sr2h2wLoC μ I n DENSE vr sl (R * I) : ℤ) := sr2lkrt_gv hL8
    refine Ends.storeThen ?_ ⟨ga.1, ge.1, by
      rw [ga.2]; exact ⟨by positivity, by exact_mod_cast (show LO + R * I < lim.space by omega)⟩⟩
      (by simp [Expr.cost, sr2h2wLoT]; omega)
    rw [ga.2, ge.2, Int.toNat_natCast]
    refine Ends.setLast ⟨?_, fun c hc => ?_, fun c hc hn => ?_, fun x a1 a2 => ?_⟩
      (by simp [Expr.Safe]) (by simp [Expr.cost, sr2h2wLoT]; omega)
    · simp only [Function.update_self, Expr.val]; exact hL8
    · show Function.update μ' _ _ _ = _
      rcases Nat.lt_or_eq_of_le hc with h | rfl
      · rw [sr2lkrt_upd_ne (by omega)]; exact hm.1 c h
      · rw [sr2lkrt_upd_eq rfl]
    · show Function.update μ' _ _ _ = _
      rw [sr2lkrt_upd_ne (by omega)]; exact hm.2.1 c hc hn
    · show Function.update μ' _ _ _ = _
      rw [sr2lkrt_upd_ne (by omega)]; exact hm.2.2 x (by omega) a2
  case bound =>
    rintro r σ - - ⟨L, μ', rfl, hL, -⟩
    exact ⟨trivial, by show L 0 = _; exact (sr2h2w_loA_l hL).1⟩
  case time =>
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, Expr.cost]
    ring_nf; omega

end blk

/-! ### The math bridge -/

theorem sr2h2w_cnt_sum (st : ℕ → Prop) [DecidablePred st] (c : ℕ) :
    sr2lkrtCnt st c = ∑ x ∈ range c, if st x then 1 else 0 := by
  unfold sr2lkrtCnt; rw [card_filter]

theorem sr2h2w_sum_rows (f : ℕ → ℕ) (I : ℕ) (r : ℕ) :
    ∑ x ∈ range (r * I), f x = ∑ r' ∈ range r, ∑ i ∈ range I, f (r' * I + i) := by
  induction r with
  | zero => simp
  | succ r ih => rw [add_mul, one_mul, sum_range_add, ih, sum_range_succ]

/-- Every count below `C c` is hit by a nonempty cell before `c`. -/
theorem sr2h2w_cnt_hit (st : ℕ → Prop) [DecidablePred st] (c : ℕ) :
    ∀ q < sr2lkrtCnt st c, ∃ c' < c, st c' ∧ sr2lkrtCnt st c' = q := by
  induction c with
  | zero => intro q hq; simp [sr2lkrtCnt] at hq
  | succ c ih =>
    intro q hq
    rw [sr2lkrtCnt_succ] at hq
    by_cases h : st c
    · rw [if_pos h] at hq
      rcases Nat.lt_succ_iff_lt_or_eq.1 hq with h' | h'
      · obtain ⟨c', hc', h1, h2⟩ := ih q h'
        exact ⟨c', by omega, h1, h2⟩
      · exact ⟨c, by omega, h, h'.symm⟩
    · rw [if_neg h, add_zero] at hq
      obtain ⟨c', hc', h1, h2⟩ := ih q hq
      exact ⟨c', by omega, h1, h2⟩

namespace Sr2hp2Geo

variable {E : Sr2PlanEnv} {nPools : ℕ} (G : Sr2hp2Geo E nPools) (pc : Fin G.nPc)

/-- **The L side facts** of `Sr2h2rPcMem` and `hLV`, from the loop post. -/
theorem sr2h2w_lo_facts {μ μ' : ℕ → ℤ} {DENSE LO LV : ℕ} {vr sl : ℕ → ℕ}
    (hvr : ∀ r' : Fin (G.pcs pc).rows.length, vr r'.val = (G.pcV pc r').val)
    (hsl : ∀ i' : Fin (G.pcs pc).slab.length, sl i'.val = (G.pcI pc i').val)
    (hdense : ∀ v i : Fin E.x.n,
      (((rootInstOfListInst E.x E.w).E v i).val.map fun z => (z.val : ℤ)) =
        if 0 ≤ μ (DENSE + v.val * E.x.n + i.val) then {μ (DENSE + v.val * E.x.n + i.val)} else 0)
    (hLO : ∀ c ≤ (G.pcs pc).rows.length * (G.pcs pc).slab.length,
      μ' (LO + c) = sr2h2wLoC μ (G.pcs pc).slab.length E.x.n DENSE vr sl c)
    (hLV : ∀ c < (G.pcs pc).rows.length * (G.pcs pc).slab.length,
      sr2h2wLoNN μ (G.pcs pc).slab.length E.x.n DENSE vr sl c →
      μ' (LV + sr2h2wLoC μ (G.pcs pc).slab.length E.x.n DENSE vr sl c) =
        sr2h2wLoV μ (G.pcs pc).slab.length E.x.n DENSE vr sl c) :
    let lOff := sr2h2wLoC μ (G.pcs pc).slab.length E.x.n DENSE vr sl
    lOff 0 = 0 ∧
    (∀ c < (G.pcs pc).rows.length * (G.pcs pc).slab.length, lOff c ≤ lOff (c + 1)) ∧
    (∀ c ≤ (G.pcs pc).rows.length * (G.pcs pc).slab.length, μ' (LO + c) = (lOff c : ℤ)) ∧
    (∀ (r' : Fin (G.pcs pc).rows.length) (i' : Fin (G.pcs pc).slab.length),
      lOff (r'.val * (G.pcs pc).slab.length + i'.val + 1) -
          lOff (r'.val * (G.pcs pc).slab.length + i'.val) ≤ 1 ∧
        (((List.range (lOff (r'.val * (G.pcs pc).slab.length + i'.val + 1) -
            lOff (r'.val * (G.pcs pc).slab.length + i'.val))).map fun u =>
            μ' (LV + lOff (r'.val * (G.pcs pc).slab.length + i'.val) + u) : List ℤ) :
            Multiset ℤ) =
          ((rootInstOfListInst E.x E.w).E (G.pcV pc r') (G.pcI pc i')).val.map
            fun d => (d.val : ℤ)) ∧
    lOff ((G.pcs pc).rows.length * (G.pcs pc).slab.length) = G.pcLOut pc ∧
    (∀ q < lOff ((G.pcs pc).rows.length * (G.pcs pc).slab.length),
      0 ≤ μ' (LV + q) ∧ μ' (LV + q) < ((2 ^ E.w : ℕ) : ℤ)) := by
  intro lOff
  set R := (G.pcs pc).rows.length
  set I := (G.pcs pc).slab.length
  set n := E.x.n
  -- the value of a cell, on Fin indices
  have hcell : ∀ (r' : Fin R) (i' : Fin I),
      sr2h2wLoV μ I n DENSE vr sl (r'.val * I + i'.val) =
        μ (DENSE + (G.pcV pc r').val * n + (G.pcI pc i').val) := by
    intro r' i'
    have hdiv := sr2h2w_divI (r := r'.val) i'.isLt
    unfold sr2h2wLoV; rw [hdiv.1, hdiv.2, hvr, hsl]
  have hlt : ∀ (r' : Fin R) (i' : Fin I), r'.val * I + i'.val < R * I := by
    intro r' i'
    have : (r'.val + 1) * I ≤ R * I := Nat.mul_le_mul_right _ r'.isLt
    have := i'.isLt
    rw [add_mul] at *; omega
  have hnn : ∀ (r' : Fin R) (i' : Fin I),
      sr2h2wLoNN μ I n DENSE vr sl (r'.val * I + i'.val) ↔
        ((rootInstOfListInst E.x E.w).E (G.pcV pc r') (G.pcI pc i')).Nonempty := by
    intro r' i'
    have hd := hdense (G.pcV pc r') (G.pcI pc i')
    unfold sr2h2wLoNN; rw [hcell]
    constructor
    · intro h0
      rw [if_pos h0] at hd
      refine Finset.nonempty_iff_ne_empty.2 fun h => ?_
      rw [h] at hd; simp at hd
    · rintro ⟨x, hx⟩
      by_contra h0
      rw [if_neg h0] at hd
      have := Multiset.mem_map_of_mem (fun z => (z.val : ℤ)) (Finset.mem_def.1 hx)
      rw [hd] at this; simp at this
  have hsucc : ∀ c, lOff (c + 1) = lOff c + if sr2h2wLoNN μ I n DENSE vr sl c then 1 else 0 :=
    fun c => sr2lkrtCnt_succ _ c
  refine ⟨by simp [lOff, sr2h2wLoC, sr2lkrtCnt], fun c _ => sr2h2w_loC_mono _ _ _ _ _ _ (by omega),
    hLO, fun r' i' => ?_, ?_, fun q hq => ?_⟩
  · have hd := hdense (G.pcV pc r') (G.pcI pc i')
    rw [hsucc]
    by_cases h : sr2h2wLoNN μ I n DENSE vr sl (r'.val * I + i'.val)
    · have h' := h
      unfold sr2h2wLoNN at h'; rw [hcell] at h'
      rw [if_pos h, if_pos h'] at *
      refine ⟨by omega, ?_⟩
      rw [show lOff (r'.val * I + i'.val) + 1 - lOff (r'.val * I + i'.val) = 1 by omega]
      simp only [List.range_one, List.map_cons, List.map_nil, add_zero]
      rw [hLV _ (hlt r' i') h, hcell, hd]; rfl
    · have h' := h
      unfold sr2h2wLoNN at h'; rw [hcell] at h'
      rw [if_neg h, if_neg h'] at *
      refine ⟨by omega, ?_⟩
      rw [show lOff (r'.val * I + i'.val) + 0 - lOff (r'.val * I + i'.val) = 0 by omega, hd]
      rfl
  · show sr2lkrtCnt _ _ = _
    rw [sr2h2w_cnt_sum, sr2h2w_sum_rows, Finset.sum_range]
    unfold pcLOut
    refine Finset.sum_congr rfl fun r' _ => ?_
    rw [Finset.sum_range]
    refine Finset.sum_congr rfl fun i' _ => ?_
    by_cases h : sr2h2wLoNN μ I n DENSE vr sl (r'.val * I + i'.val)
    · rw [if_pos h, if_pos ((hnn r' i').1 h)]
    · rw [if_neg h, if_neg (fun h2 => h ((hnn r' i').2 h2))]
  · obtain ⟨c, hc, hst, hcq⟩ := sr2h2w_cnt_hit _ _ q hq
    have hc' : c < R * I := hc
    have hI : 0 < I := by
      rcases Nat.eq_zero_or_pos I with h | h
      · rw [h, mul_zero] at hc'; omega
      · exact h
    have hcR : c / I < R := by
      rw [Nat.div_lt_iff_lt_mul hI]; exact hc
    set r' : Fin R := ⟨c / I, hcR⟩
    set i' : Fin I := ⟨c % I, Nat.mod_lt _ hI⟩
    have hce : c = r'.val * I + i'.val := by
      simp only [r', i']; rw [mul_comm]; exact (Nat.div_add_mod c I).symm
    have hv := hLV c hc hst
    rw [show sr2h2wLoC μ I n DENSE vr sl c = q from hcq] at hv
    rw [hv]
    have hst' := hst
    unfold sr2h2wLoNN at hst'
    refine ⟨hst', ?_⟩
    rw [hce, hcell] at hst' ⊢
    have hd := hdense (G.pcV pc r') (G.pcI pc i')
    rw [if_pos hst'] at hd
    have hm : μ (DENSE + (G.pcV pc r').val * n + (G.pcI pc i').val) ∈
        (((rootInstOfListInst E.x E.w).E (G.pcV pc r') (G.pcI pc i')).val.map
          fun z => (z.val : ℤ)) := by rw [hd]; exact Multiset.mem_singleton_self _
    obtain ⟨z, -, hz⟩ := Multiset.mem_map.1 hm
    rw [← hz]
    exact_mod_cast ZMod.val_lt z

end Sr2hp2Geo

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
# Hub planner, piece materializer: the maps bridge (`ModSr2Hub2PlanWMpB`)

Prefix `sr2h2wMp`. Instantiate `sr2h2wMaps_meets` for merged piece `pc` with
`ROWV/SLAB/COLS := a.ROWV/a.SLAB/a.COLS`, `R/I/J :=` the lengths, `n := E.x.n`,
`TMASK := E.T_MASKED`, `sl := sr2h2wMpLf slab`, `cl := sr2h2wMpLf cols`:
* `sr2h2w_maps_tab`: the `hsl`/`hcl`/`hinj` inputs from `Sr2h2rTabAt`;
* `sr2h2w_maps_tm`: the `|TMASK|` word bound from `E.Ok.hTm`;
* `Sr2hp2Geo.sr2h2w_maps_facts`: the `Sr2h2rPcMem` fields `hVR`, `hIM`, `hII`, `hJM`, `hT`,
  `hMask` from the post `Sr2h2wMpOut`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- A list of `Fin n` as a function `ℕ → ℕ` (`0` past the end). -/
def sr2h2wMpLf {n : ℕ} (L : List (Fin n)) (i : ℕ) : ℕ :=
  if h : i < L.length then (L.get ⟨i, h⟩).val else 0

theorem sr2h2wMp_lf {n : ℕ} (L : List (Fin n)) (i : Fin L.length) :
    sr2h2wMpLf L i.val = (L.get i).val := by
  unfold sr2h2wMpLf; rw [dif_pos i.isLt]

theorem sr2h2wMp_lf_lt {n : ℕ} (L : List (Fin n)) {i : ℕ} (hi : i < L.length) :
    sr2h2wMpLf L i < n := by
  unfold sr2h2wMpLf; rw [dif_pos hi]; exact Fin.isLt _

theorem sr2h2wMp_lf_inj {n : ℕ} {L : List (Fin n)} (hL : L.Nodup) :
    ∀ i < L.length, ∀ i' < L.length, sr2h2wMpLf L i = sr2h2wMpLf L i' → i = i' := by
  intro i hi i' hi' e
  unfold sr2h2wMpLf at e
  rw [dif_pos hi, dif_pos hi'] at e
  have := List.nodup_iff_injective_get.1 hL (Fin.ext e)
  exact congrArg Fin.val this

/-- The inverse map of a duplicate-free list, from the scatter post. -/
theorem sr2h2wMp_inv {n : ℕ} {L : List (Fin n)} (hL : L.Nodup) {f : ℕ → ℤ}
    (h1 : ∀ i < L.length, f (sr2h2wMpLf L i) = i)
    (h2 : ∀ x < n, (∀ i < L.length, sr2h2wMpLf L i ≠ x) → f x = -1) (x : Fin n) :
    f x.val = (if h : x ∈ L then some (⟨L.idxOf x, List.idxOf_lt_length_of_mem h⟩ : Fin L.length)
      else none).elim (-1) fun i' => (i'.val : ℤ) := by
  by_cases hx : x ∈ L
  · rw [dif_pos hx]
    have hlt := List.idxOf_lt_length_of_mem hx
    have e := h1 _ hlt
    unfold sr2h2wMpLf at e
    rw [dif_pos hlt] at e
    simp only [List.get_eq_getElem, List.getElem_idxOf hlt] at e
    exact e
  · rw [dif_neg hx]
    refine h2 x.val x.isLt fun i hi e => hx ?_
    unfold sr2h2wMpLf at e
    rw [dif_pos hi] at e
    have : L.get ⟨i, hi⟩ = x := Fin.ext e
    rw [← this]; exact List.get_mem _ _

section words

variable {N0 kT : ℕ} {planNeed : List ℕ → Need} {E : Sr2PlanEnv}

/-- **The masked table is in word range** (`|T_MASKED[a]| ≤ word`). -/
theorem sr2h2w_maps_tm (hE : Sr2PlanEnv.Ok N0 kT planNeed E) {μ : ℕ → ℤ} {lim : Limits}
    (hst : ∀ a < E.ctx.TALLY_CTX, μ a = E.μ2 a) (hW : ((2 ^ E.w : ℕ) : ℤ) ≤ lim.word) :
    ∀ a < E.x.n * E.x.n, |μ (E.T_MASKED + a)| ≤ lim.word := by
  intro a ha
  have hn : 0 < E.x.n := by
    rcases Nat.eq_zero_or_pos E.x.n with h | h
    · rw [h] at ha; simp at ha
    · exact h
  have hdiv : a / E.x.n < E.x.n := by rw [Nat.div_lt_iff_lt_mul hn]; exact ha
  set i : Fin E.x.n := ⟨a / E.x.n, hdiv⟩
  set j : Fin E.x.n := ⟨a % E.x.n, Nat.mod_lt _ hn⟩
  have ea : E.T_MASKED + a = E.T_MASKED + i.val * E.x.n + j.val := by
    simp only [i, j]; rw [Nat.add_assoc, Nat.div_add_mod' a E.x.n]
  have hlt : E.T_MASKED + i.val * E.x.n + j.val < E.ctx.TALLY_CTX := by
    obtain ⟨-, -, -, -, -, -, -, c8, c9, c10, c11, c12, c13⟩ := hE.hcsrLay
    have : i.val * E.x.n + j.val < E.x.n * E.x.n := by
      have : (i.val + 1) * E.x.n ≤ E.x.n * E.x.n := Nat.mul_le_mul_right _ i.isLt
      have := j.isLt
      rw [add_mul, one_mul] at *; omega
    omega
  rw [ea, hst _ hlt, hE.hTm i j]
  have h0 : (0 : ℤ) ≤ lim.word := le_trans (by positivity) hW
  split_ifs
  · have h1 := ZMod.val_lt ((rootInstOfListInst E.x E.w).T i j)
    have : (((rootInstOfListInst E.x E.w).T i j).val : ℤ) < ((2 ^ E.w : ℕ) : ℤ) := by
      exact_mod_cast h1
    rw [abs_of_nonneg (by positivity)]; omega
  · have h1 : (1 : ℤ) ≤ lim.word := le_trans (by exact_mod_cast Nat.one_le_two_pow) hW
    simp; omega

end words

namespace Sr2hp2Geo

variable {E : Sr2PlanEnv} {nPools : ℕ} (G : Sr2hp2Geo E nPools) (pc : Fin G.nPc)

/-- **The table inputs** of `Sr2h2wMpIn` (`hsl`, `hcl`, `hinj`). -/
theorem sr2h2w_maps_tab {μ : ℕ → ℤ} {PT : ℕ} {a : Sr2h2rTabAd} (hTab : Sr2h2rTabAt G pc μ PT a) :
    (∀ i < (G.pcs pc).slab.length, μ (a.SLAB + i) = sr2h2wMpLf (G.pcs pc).slab i ∧
      sr2h2wMpLf (G.pcs pc).slab i < E.x.n) ∧
    (∀ j < (G.pcs pc).cols.length, μ (a.COLS + j) = sr2h2wMpLf (G.pcs pc).cols j ∧
      sr2h2wMpLf (G.pcs pc).cols j < E.x.n) ∧
    (∀ i < (G.pcs pc).slab.length, ∀ i' < (G.pcs pc).slab.length,
      sr2h2wMpLf (G.pcs pc).slab i = sr2h2wMpLf (G.pcs pc).slab i' → i = i') := by
  refine ⟨fun i hi => ⟨?_, sr2h2wMp_lf_lt _ hi⟩, fun j hj => ⟨?_, sr2h2wMp_lf_lt _ hj⟩,
    sr2h2wMp_lf_inj (G.pcs pc).hslab⟩
  · rw [hTab.hslab ⟨i, hi⟩, sr2h2wMp_lf _ ⟨i, hi⟩]; rfl
  · rw [hTab.hcols ⟨j, hj⟩, sr2h2wMp_lf _ ⟨j, hj⟩]; rfl

/-- **The maps facts** of `Sr2h2rPcMem`, from the post of `sr2h2wMaps_meets`. -/
theorem sr2h2w_maps_facts {μ μ' : ℕ → ℤ} {PT : ℕ} {a : Sr2h2rTabAd} {TROOT F : ℕ} {r : ℤ}
    (pa : Sr2hp2PcAddr) (hTab : Sr2h2rTabAt G pc μ PT a)
    (hTr : ∀ i j : Fin E.x.n, μ (TROOT + i.val * E.x.n + j.val) =
      (((rootInstOfListInst E.x E.w).T i j).val : ℤ))
    (hTm : ∀ i j : Fin E.x.n, μ (E.T_MASKED + i.val * E.x.n + j.val) =
      if srRootEyMask E.x i j = true then (((rootInstOfListInst E.x E.w).T i j).val : ℤ) else -1)
    (hout : Sr2h2wMpOut μ μ' (G.pcs pc).rows.length (G.pcs pc).slab.length
      (G.pcs pc).cols.length E.x.n a.ROWV a.SLAB a.COLS TROOT E.T_MASKED F
      (sr2h2wMpLf (G.pcs pc).slab) (sr2h2wMpLf (G.pcs pc).cols) r)
    (eVR : pa.VR_MAP = F) (eIM : pa.I_MAP = F + (G.pcs pc).rows.length)
    (eJM : pa.J_MAP = F + (G.pcs pc).rows.length + (G.pcs pc).slab.length)
    (eII : pa.I_INV = F + (G.pcs pc).rows.length + 2 * (G.pcs pc).slab.length +
      (G.pcs pc).cols.length)
    (eTT : pa.T_TAB = F + (G.pcs pc).rows.length + 2 * (G.pcs pc).slab.length +
      (G.pcs pc).cols.length + E.x.n)
    (eMK : pa.MASK_C = F + (G.pcs pc).rows.length + 2 * (G.pcs pc).slab.length +
      (G.pcs pc).cols.length + E.x.n + (G.pcs pc).cols.length * (G.pcs pc).slab.length) :
    (∀ r' : Fin (G.pcs pc).rows.length, μ' (pa.VR_MAP + r'.val) = ((G.pcV pc r').val : ℤ)) ∧
    (∀ i' : Fin (G.pcs pc).slab.length, μ' (pa.I_MAP + i'.val) = ((G.pcI pc i').val : ℤ)) ∧
    (∀ i : Fin E.x.n, μ' (pa.I_INV + i.val) =
      match G.pcIInv pc i with | some i' => (i'.val : ℤ) | none => -1) ∧
    (∀ j' : Fin (G.pcs pc).cols.length, μ' (pa.J_MAP + j'.val) = ((G.pcJ pc j').val : ℤ)) ∧
    (∀ (j' : Fin (G.pcs pc).cols.length) (i' : Fin (G.pcs pc).slab.length),
      μ' (pa.T_TAB + j'.val * (G.pcs pc).slab.length + i'.val) =
        (((rootInstOfListInst E.x E.w).T (G.pcI pc i') (G.pcJ pc j')).val : ℤ)) ∧
    (∀ (j' : Fin (G.pcs pc).cols.length) (i' : Fin (G.pcs pc).slab.length),
      μ' (pa.MASK_C + j'.val * (G.pcs pc).slab.length + i'.val) =
        if srRootEyMask E.x (G.pcI pc i') (G.pcJ pc j') then 1 else 0) := by
  have hsl : ∀ i' : Fin (G.pcs pc).slab.length,
      sr2h2wMpLf (G.pcs pc).slab i'.val = (G.pcI pc i').val := fun i' => sr2h2wMp_lf _ i'
  have hcl : ∀ j' : Fin (G.pcs pc).cols.length,
      sr2h2wMpLf (G.pcs pc).cols j'.val = (G.pcJ pc j').val := fun j' => sr2h2wMp_lf _ j'
  refine ⟨fun r' => ?_, fun i' => ?_, fun i => ?_, fun j' => ?_, fun j' i' => ?_,
    fun j' i' => ?_⟩
  · rw [eVR, hout.hVR _ r'.isLt, hTab.hrowv r']
  · rw [eIM, hout.hIM _ i'.isLt, hTab.hslab i']
  · rw [eII]
    refine (sr2h2wMp_inv (G.pcs pc).hslab (f := fun x => μ' (F + (G.pcs pc).rows.length +
      2 * (G.pcs pc).slab.length + (G.pcs pc).cols.length + x)) (fun i hi => hout.hII i hi)
      (fun x hx hne => hout.hIIn x hx hne) i).trans ?_
    unfold pcIInv
    split_ifs <;> rfl
  · rw [eJM, hout.hJM _ j'.isLt, hTab.hcols j']
  · rw [eTT, hout.hT _ j'.isLt _ i'.isLt, hsl, hcl, hTr]
  · rw [eMK, hout.hMk _ j'.isLt _ i'.isLt, hsl, hcl, hTm]
    by_cases hm : srRootEyMask E.x (G.pcI pc i') (G.pcJ pc j') = true
    · rw [if_pos hm, if_pos hm, if_neg (by
        have : (0 : ℤ) ≤ (((rootInstOfListInst E.x E.w).T (G.pcI pc i') (G.pcJ pc j')).val : ℤ) :=
          by positivity
        omega)]
    · rw [if_neg hm, if_neg hm, if_pos (by norm_num)]

end Sr2hp2Geo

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
# Hub planner, piece materializer: the L-side input (`ModSr2Hub2PlanWInL`)

Prefix `sr2h2w`. `Sr2h2wCx.at`: the hypotheses bundle holds at every memory agreeing with the
input outside the work region. `Sr2h2wCx.loIn`: `Sr2h2wLoIn` at such a memory.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The row map as a function on `ℕ`. -/
def sr2h2wVr {E : Sr2PlanEnv} {nPools : ℕ} (G : Sr2hp2Geo E nPools) (pc : Fin G.nPc) (r : ℕ) : ℕ :=
  if h : r < (G.pcs pc).rows.length then (G.pcV pc ⟨r, h⟩).val else 0

namespace Sr2h2wCx

variable {lim : Limits} {E : Sr2PlanEnv} {nPools : ℕ} {G : Sr2hp2Geo E nPools} {pc : Fin G.nPc}
  {μ : ℕ → ℤ} {CB DENSE DON MODT SCR POOL_IN PT FREE DESC : ℕ} {a : Sr2h2rTabAd}
  (X : Sr2h2wCx lim G pc μ CB DENSE DON MODT SCR POOL_IN PT FREE DESC a)

include X

/-- The bundle at any memory that agrees outside the work region. -/
theorem at' {μc : ℕ → ℤ}
    (h : ∀ x, (x < FREE ∨ FREE + sr2h2wSz G pc a ≤ x) → μc x = μ x) :
    Sr2h2wCx lim G pc μc CB DENSE DON MODT SCR POOL_IN PT FREE DESC a :=
  { X with hst := fun μ' h' => X.hst μ' fun x hx => (h' x hx).trans (h x hx) }

/-- The L-side input at a memory agreeing outside the work region, with `LO, LV` inside it. -/
theorem loIn {μc : ℕ → ℤ} {LO LV : ℕ}
    (h : ∀ x, (x < FREE ∨ FREE + sr2h2wSz G pc a ≤ x) → μc x = μ x)
    (hLO : FREE ≤ LO) (hLV : LO + (G.pcs pc).rows.length * (G.pcs pc).slab.length + 1 ≤ LV)
    (hEnd : LV + (G.pcs pc).rows.length * (G.pcs pc).slab.length ≤ FREE + sr2h2wSz G pc a) :
    Sr2h2wLoIn lim μc (G.pcs pc).rows.length (G.pcs pc).slab.length E.x.n a.ROWV a.SLAB DENSE LO LV
      (sr2h2wVr G pc) (sr2h2wMpLf (G.pcs pc).slab) := by
  have Y := X.at' h
  have hT := Y.tab
  have hC := Y.ctx
  have hsp := X.hsp
  have hfree := X.hfree
  have hscr := X.hscr
  obtain ⟨t0, t1, t2, t3, t4, t5, t6, t7, t8⟩ := hsp.htab
  have hw := hC.hwords
  refine ⟨fun r hr => ⟨?_, ?_⟩, fun i hi => ⟨?_, sr2h2wMp_lf_lt _ hi⟩, fun v hv i hi h0 => ?_,
    fun x hx => ?_, ⟨hLV, by omega, by have := hsp.hDENSE; omega⟩, by omega, X.hStd.space_le,
    X.hStd.const_le⟩
  · unfold sr2h2wVr; rw [dif_pos hr]; exact hT.hrowv ⟨r, hr⟩
  · unfold sr2h2wVr; rw [dif_pos hr]; exact (G.pcV pc ⟨r, hr⟩).isLt
  · rw [hT.hslab ⟨i, hi⟩, sr2h2wMp_lf _ ⟨i, hi⟩]; rfl
  · have hd := hC.hdense ⟨v, hv⟩ ⟨i, hi⟩
    simp only at hd
    rw [if_pos h0] at hd
    have hm : μc (DENSE + v * E.x.n + i) ∈
        (((rootInstOfListInst E.x E.w).E ⟨v, hv⟩ ⟨i, hi⟩).val.map fun z => (z.val : ℤ)) := by
      rw [hd]; exact Multiset.mem_singleton_self _
    obtain ⟨z, -, hz⟩ := Multiset.mem_map.1 hm
    have h1 : (z.val : ℤ) < ((2 ^ E.w : ℕ) : ℤ) := by exact_mod_cast ZMod.val_lt z
    have h2 : ((2 ^ E.w : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast
      (show 2 ^ E.w ≤ 2 ^ (E.w + 1) + E.x.n * E.x.n * E.x.n + 1 by
        have : 2 ^ E.w ≤ 2 ^ (E.w + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega)) X.hword
    rw [← hz]; omega
  · have hrd : Sr2h2wRd G pc a CB PT DENSE DON x := by
      rcases hx with ⟨r, hr, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨v, hv, i, hi, rfl⟩
      · exact Or.inr (Or.inr (Or.inl ⟨r, hr, rfl⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, hi, rfl⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨v, hv, i, hi, Or.inl rfl⟩)))))))
    have ho := X.out hrd
    have hl := X.rd_lt hrd
    refine ⟨?_, ?_, by omega⟩ <;> omega

/-- The maps input at a memory agreeing outside the work region, with `F = FREE`. -/
theorem mpIn {N0 kT : ℕ} {planNeed : List ℕ → Need} (hE : Sr2PlanEnv.Ok N0 kT planNeed E)
    {μc : ℕ → ℤ}
    (h : ∀ x, (x < FREE ∨ FREE + sr2h2wSz G pc a ≤ x) → μc x = μ x)
    (hEnd : sr2h2wMpEnd (G.pcs pc).rows.length (G.pcs pc).slab.length (G.pcs pc).cols.length
      E.x.n FREE ≤ FREE + sr2h2wSz G pc a) :
    Sr2h2wMpIn lim μc (G.pcs pc).rows.length (G.pcs pc).slab.length (G.pcs pc).cols.length
      E.x.n a.ROWV a.SLAB a.COLS E.csr.T_TAB E.T_MASKED FREE (sr2h2wMpLf (G.pcs pc).slab)
      (sr2h2wMpLf (G.pcs pc).cols) := by
  have Y := X.at' h
  have hT := Y.tab
  have hC := Y.ctx
  have hsp := X.hsp
  have hscr := X.hscr
  have hfree := X.hfree
  have hw := hC.hwords
  obtain ⟨t0, t1, t2, t3, t4, t5, t6, t7, t8⟩ := hsp.htab
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -⟩ := hw
  have hsc := hsp.hroot
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13⟩ := hE.hcsrLay
  have hnn : E.x.n * E.x.n ≤ lim.space := by have := hsp.hDENSE; omega
  obtain ⟨s1, s2, s3⟩ := Sr2hp2Geo.sr2h2w_maps_tab G pc hT
  have hrd : ∀ x, Sr2h2wRd G pc a CB PT DENSE DON x → (x < FREE ∨ FREE + sr2h2wSz G pc a ≤ x) ∧
      x < lim.space := fun x hx => ⟨X.out hx, by have := X.rd_lt hx; omega⟩
  refine ⟨s1, s2, s3, fun r hr => ?_, fun i hi => ?_, fun j hj => ?_, fun a' ha' => ?_,
    fun a' ha' => ⟨?_, ?_, ?_⟩, by omega, X.hStd.space_le, X.hStd.const_le, ?_⟩
  · have := hrd _ (Or.inr (Or.inr (Or.inl ⟨r, hr, rfl⟩))); omega
  · have := hrd _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, hi, rfl⟩))))); omega
  · have := hrd _ (Or.inr (Or.inr (Or.inr (Or.inl ⟨j, hj, rfl⟩)))); omega
  · have := hrd (E.csr.T_TAB + a') (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (by omega))))))))); omega
  · have := hrd (E.T_MASKED + a') (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (by omega))))))))); omega
  · omega
  · exact (sr2h2w_maps_tm hE (fun a'' ha'' => (hC.hroot a'' ha'')) (by
      have h2 : ((2 ^ E.w : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast
        (show 2 ^ E.w ≤ 2 ^ (E.w + 1) + E.x.n * E.x.n * E.x.n + 1 by
          have : 2 ^ E.w ≤ 2 ^ (E.w + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
          omega)) X.hword
      exact h2) a' ha')
  · have := X.hStd.space_le
    have : ((E.x.n * E.x.n : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast hnn
    omega

end Sr2h2wCx

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Hub planner, piece materializer: the library and the main body (`ModSr2Hub2PlanWMainD`)

Prefix `sr2h2wM`. Definitions only.

Library `sr2h2wMCode o` (procedure `o + i`): `0` main, `1` rec, `2` ed, `3` lo, `4` maps,
`5` sort, `6` fill, `7` gp, `8` psd, `9` sg, `10` ei, `11` sc, `12` cst, `13` iv, `14` gather,
`15` mask.

Main locals (args `0 CB, 1 PT, 2 FREE, 3 DESC`):
* `20..36`: the context block words `CB+i`; `n = 20`, `q = 21`, `TROOT = 24`, `TMASK = 25`,
  `DENSE = 26`, `MODT = 27`, `READ_IDX = 28`, `SCR = 29`, `nPools = 30`, `ACC_CNT = 31`,
  `ACC_SUM = 32`, `POOL_IN = 33`, `DON = 36`;
* `40..56`: the table header words `PT+i`; `R = 40`, `J = 41`, `I = 42`, `tail = 43`, `N = 44`,
  `f = 45`, `e = 46`, `wRed = 47`, `s = 48`, `ROWV = 49`, `INC_OFF = 50`, `INC_J = 51`,
  `INC_D = 52`, `INC_SH = 53`, `INC_POOL = 54`, `COLS = 55`, `SLAB = 56`;
* `59 = R·J`, `60 = J·I`, `61 = LO`, `62 = R·I`, `63 = LV`, `64 = REC`;
* `65 = m`, `66 = g` (groups), `67 = lOut`, `68` maps result;
* `70 E_D`, `71 PRE_OFF`, `72 E_COFF`, `73 E_OFF`, `74 E_I`, `75 PRE`, `76 END`, `77 I_MAP`,
  `78 J_MAP`, `79 I_INV`, `80 T_TAB`, `81 MASK_C`, `82 MOD_TAB`, `83 = 0`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The sub-procedure numbers of the E side. -/
def sr2h2wMEq (o : ℕ) : Sr2h2wEdProcs := ⟨o + 5, o + 6, o + 7, o + 8, o + 9, o + 10⟩

/-- The sub-procedure numbers of the maps. -/
def sr2h2wMMq (o : ℕ) : Sr2h2wMpProcs := ⟨o + 9, o + 11, o + 12, o + 13, o + 14, o + 15⟩

/-- Which local holds descriptor word `i` (`83` holds `0`). -/
def sr2h2wMdl (i : ℕ) : ℕ :=
  [43, 40, 42, 41, 44, 45, 46, 47, 48, 2, 77, 79, 78, 71, 75, 65, 81, 72, 28, 29, 83, 66, 67, 80,
    73, 74, 70, 61, 63, 20, 21, 30, 31, 32, 33, 82].getD i 83

/-- Loads and layout arithmetic. -/
def sr2h2wMPreA : Stmt :=
  sr2h2wLd (fun i => M (v 0 +' k i)) 20 0 17 ;;
  sr2h2wLd (fun i => M (v 1 +' k i)) 40 0 17 ;;
  .set 59 (v 40 *' v 41) ;; .set 60 (v 41 *' v 42) ;;
  .set 61 (v 2 +' v 40 +' v 42 +' v 42 +' v 41 +' v 20 +' v 60 +' v 60) ;;
  .set 62 (v 40 *' v 42) ;; .set 63 (v 61 +' v 62 +' k 1) ;; .set 64 (v 63 +' v 62)

/-- A linear address form `REC + a·m + b·RJ + r·R + c`. -/
def sr2h2wMU (a b r c : ℕ) : Expr := v 64 +' k a *' v 65 +' k b *' v 59 +' k r *' v 40 +' k c

/-- The addresses, the descriptor, the return value. -/
def sr2h2wMPostC : Stmt :=
  .set 70 (sr2h2wMU 16 0 0 0) ;; .set 71 (sr2h2wMU 17 0 0 0) ;;
  .set 72 (sr2h2wMU 22 2 0 1) ;; .set 73 (sr2h2wMU 22 3 0 2) ;; .set 74 (sr2h2wMU 22 3 1 3) ;;
  .set 75 (sr2h2wMU 23 3 1 3) ;; .set 76 (sr2h2wMU 24 3 1 3) ;;
  .set 77 (v 2 +' v 40) ;; .set 78 (v 77 +' v 42) ;; .set 79 (v 78 +' v 42 +' v 41) ;;
  .set 80 (v 79 +' v 20) ;; .set 81 (v 80 +' v 60) ;; .set 82 (v 27 +' v 47 *' v 21) ;;
  .set 83 (k 0) ;;
  sr2h2wSt (fun i => v (sr2h2wMdl i)) 3 0 srRootDebitFixedDescStride ;;
  .set 0 (v 76)

/-- The main body. -/
def sr2h2wMBody (o : ℕ) : Stmt :=
  sr2h2wMPreA ;;
  .call (o + 1) [v 40, v 41, v 50, v 51, v 52, v 53, v 54, v 55, v 36, v 20, v 21, v 64] 65 ;;
  .call (o + 2) [v 65, v 64, v 40, v 41] 66 ;;
  .call (o + 3) [v 40, v 42, v 20, v 49, v 56, v 26, v 61, v 63] 67 ;;
  .call (o + 4) [v 40, v 42, v 41, v 20, v 49, v 56, v 55, v 24, v 25, v 2] 68 ;;
  sr2h2wMPostC

/-- The library. -/
def sr2h2wMCode (o : ℕ) : List Stmt :=
  [sr2h2wMBody o, sr2h2wRecBody, sr2h2wEdBody (sr2h2wMEq o), sr2h2wLoBody,
    sr2h2wMpBody (sr2h2wMMq o), APSPResearch.Frontier.h2q3sSortBody, sr2lkrtFillBody,
    sr2lkrtGpBody, sr2lkrtPsdBody, sr2h2wSgBody, sr2h2wEiBody, sr2h2wScBody, sr2h2wCstBody,
    sr2h2wIvBody, sr2lkrtGatherBody, sr2h2wMkBody]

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
# Hub planner, piece materializer: the loads and the layout arithmetic (`ModSr2Hub2PlanWMainA`)

Prefix `sr2h2wM`. `sr2h2wMPreA` is the first block of the main body.
-/

namespace APSPResearch.Modular.SharedRows

open Light

theorem sr2h2wMPreA_cost : sr2h2wMPreA.blockCost ≤ 400 := by
  have h1 := sr2h2w_ld_cost (fun i => M (v 0 +' k i)) 20 8 (fun i => by simp [Expr.cost]) 0 17
  have h2 := sr2h2w_ld_cost (fun i => M (v 1 +' k i)) 40 8 (fun i => by simp [Expr.cost]) 0 17
  simp only [sr2h2wMPreA, Stmt.blockCost, Expr.cost] at h1 h2 ⊢
  omega

section A

variable {lim : Limits}

macro "sr2h2wM_l" : tactic => `(tactic| (simp (disch := (set_option lincert false in omega)) only
  [APSPResearch.Modular.SharedRows.sr2lkrt_upd_ne, APSPResearch.Modular.SharedRows.sr2lkrt_upd_eq]))

set_option maxHeartbeats 4000000 in
/-- **Phase A**: the locals after the loads and the arithmetic. -/
theorem sr2h2wMPreA_runs {loc μ : ℕ → ℤ} {CB PT F DESC R J I n : ℕ}
    (h0 : loc 0 = CB) (h1 : loc 1 = PT) (h2 : loc 2 = F) (hsw : (lim.space : ℤ) ≤ lim.word)
    (hCB : CB + 17 ≤ lim.space) (hPT : PT + 17 ≤ lim.space)
    (hR : μ PT = R) (hJ : μ (PT + 1) = J) (hI : μ (PT + 2) = I) (hn : μ CB = n)
    (hRJ : R * J ≤ lim.space)
    (hbig : F + R + 2 * I + J + n + 2 * (J * I) + 2 * (R * I) + 1 ≤ lim.space) :
    sr2h2wMPreA.Runs lim ⟨loc, μ⟩ fun σ' => σ'.mem = μ ∧ (∀ t < 20, σ'.loc t = loc t) ∧
      (∀ i < 17, σ'.loc (20 + i) = μ (CB + i) ∧ σ'.loc (40 + i) = μ (PT + i)) ∧
      σ'.loc 59 = ((R * J : ℕ) : ℤ) ∧ σ'.loc 60 = ((J * I : ℕ) : ℤ) ∧
      σ'.loc 61 = ((F + R + 2 * I + J + n + 2 * (J * I) : ℕ) : ℤ) ∧
      σ'.loc 62 = ((R * I : ℕ) : ℤ) ∧
      σ'.loc 63 = ((F + R + 2 * I + J + n + 2 * (J * I) + R * I + 1 : ℕ) : ℤ) ∧
      σ'.loc 64 = ((F + R + 2 * I + J + n + 2 * (J * I) + 2 * (R * I) + 1 : ℕ) : ℤ) := by
  have ab := fun a (ha : a ≤ lim.space) => sr2h2w_abs (lim := lim) ha hsw
  have hRI : R * I ≤ R * I := le_rfl
  refine Stmt.Runs.seq ((sr2h2w_ldM 0 20 CB 17 loc μ h0 (by omega) hsw hCB).mono ?_)
  rintro ⟨loc1, μ1⟩ ⟨ha, hb, hc⟩
  simp only at ha hb hc
  have ha' := ha.symm; subst ha'
  refine Stmt.Runs.seq ((sr2h2w_ldM 1 40 PT 17 loc1 μ (by rw [hb 1 (by omega)]; exact h1)
    (by omega) hsw hPT).mono ?_)
  rintro ⟨loc2, μ2⟩ ⟨ha2, hb2, hc2⟩
  simp only at ha2 hb2 hc2
  have ha2' := ha2.symm; subst ha2'
  have e40 : loc2 40 = R := by rw [hc2 0 (by omega)]; simpa using hR
  have e41 : loc2 41 = J := by rw [hc2 1 (by omega)]; simpa using hJ
  have e42 : loc2 42 = I := by rw [hc2 2 (by omega)]; simpa using hI
  have e20 : loc2 20 = n := by rw [hb2 20 (by omega), hc 0 (by omega)]; simpa using hn
  have e2 : loc2 2 = F := by rw [hb2 2 (by omega), hb 2 (by omega)]; exact h2
  have hJI : ((J : ℤ) * I) = ((J * I : ℕ) : ℤ) := by push_cast; ring
  have hb1 : J * I ≤ lim.space := by omega
  have hb2' : R * I ≤ lim.space := by omega
  have hb3 := hRJ
  refine Stmt.Runs.seq (sr2lkrt_rset (((R * J : ℕ) : ℤ)) (sr2lkrt_gmul (sr2lkrt_gv e40)
    (sr2lkrt_gv e41) (by push_cast; ring) (ab _ hb3)) ?_)
  refine Stmt.Runs.seq (sr2lkrt_rset (((J * I : ℕ) : ℤ)) (sr2lkrt_gmul
    (sr2lkrt_gv (by sr2h2wM_l; exact e41)) (sr2lkrt_gv (by sr2h2wM_l; exact e42)) hJI
    (ab _ hb1)) ?_)
  refine Stmt.Runs.seq (sr2lkrt_rset (((F + R + 2 * I + J + n + 2 * (J * I) : ℕ) : ℤ))
    (sr2lkrt_gadd (sr2lkrt_gadd (sr2lkrt_gadd (sr2lkrt_gadd (sr2lkrt_gadd (sr2lkrt_gadd
    (sr2lkrt_gadd (sr2lkrt_gv (by sr2h2wM_l; exact e2)) (sr2lkrt_gv (by sr2h2wM_l; exact e40))
      (by push_cast; ring) (ab (F + R) (by omega))) (sr2lkrt_gv (by sr2h2wM_l; exact e42)) (by push_cast; ring)
      (ab (F + R + I) (by omega))) (sr2lkrt_gv (by sr2h2wM_l; exact e42)) (by push_cast; ring)
      (ab (F + R + I + I) (by omega))) (sr2lkrt_gv (by sr2h2wM_l; exact e41)) (by push_cast; ring)
      (ab (F + R + I + I + J) (by omega))) (sr2lkrt_gv (by sr2h2wM_l; exact e20)) (by push_cast; ring)
      (ab (F + R + I + I + J + n) (by omega))) (sr2lkrt_gv (z := ((J * I : ℕ) : ℤ)) (by sr2h2wM_l)) (by push_cast; ring)
      (ab (F + R + I + I + J + n + J * I) (by omega))) (sr2lkrt_gv (z := ((J * I : ℕ) : ℤ)) (by sr2h2wM_l)) (by push_cast; ring)
      (ab _ (by omega))) ?_)
  refine Stmt.Runs.seq (sr2lkrt_rset (((R * I : ℕ) : ℤ)) (sr2lkrt_gmul
    (sr2lkrt_gv (by sr2h2wM_l; exact e40)) (sr2lkrt_gv (by sr2h2wM_l; exact e42))
    (by push_cast; ring) (ab _ hb2')) ?_)
  refine Stmt.Runs.seq (sr2lkrt_rset (((F + R + 2 * I + J + n + 2 * (J * I) + R * I + 1 : ℕ) : ℤ))
    (sr2lkrt_gadd (z := ((F + R + 2 * I + J + n + 2 * (J * I) + R * I + 1 : ℕ) : ℤ))
      (sr2lkrt_gadd (z := ((F + R + 2 * I + J + n + 2 * (J * I) + R * I : ℕ) : ℤ))
      (sr2lkrt_gv (z := ((F + R + 2 * I + J + n + 2 * (J * I) : ℕ) : ℤ))
      (by sr2h2wM_l)) (sr2lkrt_gv (z := ((R * I : ℕ) : ℤ)) (by sr2h2wM_l))
      (by push_cast; ring) (ab _ (by omega))) (sr2lkrt_gk (c := 1) (by omega))
      (by push_cast; ring) (ab _ (by omega))) ?_)
  refine sr2lkrt_rset (((F + R + 2 * I + J + n + 2 * (J * I) + 2 * (R * I) + 1 : ℕ) : ℤ))
    (sr2lkrt_gadd (sr2lkrt_gv (z := ((F + R + 2 * I + J + n + 2 * (J * I) + R * I + 1 : ℕ) : ℤ))
      (by sr2h2wM_l)) (sr2lkrt_gv (z := ((R * I : ℕ) : ℤ)) (by sr2h2wM_l))
      (by push_cast; ring) (ab _ (by omega))) ?_
  refine ⟨rfl, fun t ht => ?_, fun i hi => ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · sr2h2wM_l; exact (hb2 t (by omega)).trans (hb t (by omega))
  · sr2h2wM_l; exact (hb2 (20 + i) (by omega)).trans (hc i hi)
  · sr2h2wM_l; exact hc2 i hi
  all_goals (sr2h2wM_l; try rfl)

end A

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
# Hub planner, piece materializer: the descriptor block (`ModSr2Hub2PlanWMainC`)

Prefix `sr2h2wM`. `sr2h2wMU_gives`: the linear address form; `sr2h2wMPostC_runs`: the last
block of the main body (addresses, `0`, the 96-word descriptor, the return value).
-/

namespace APSPResearch.Modular.SharedRows

open Light

section C

variable {lim : Limits}

theorem sr2h2wMU_gives {loc μ : ℕ → ℤ} {REC m RJ R : ℕ} (a b r c : ℕ)
    (h64 : loc 64 = REC) (h65 : loc 65 = m) (h59 : loc 59 = RJ) (h40 : loc 40 = R)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hw : (100 : ℤ) ≤ lim.word)
    (hk : a ≤ 100 ∧ b ≤ 100 ∧ r ≤ 100 ∧ c ≤ 100) (hs : REC + a * m + b * RJ + r * R + c ≤ lim.space) :
    (sr2h2wMU a b r c).Gives lim ⟨loc, μ⟩ ((REC + a * m + b * RJ + r * R + c : ℕ) : ℤ) := by
  have ab := fun x (hx : x ≤ lim.space) => sr2h2w_abs (lim := lim) hx hsw
  have kw : ∀ x : ℕ, x ≤ lim.space → ((x : ℕ) : ℤ) ≤ lim.word := fun x hx => by
    have := ab x hx; rw [abs_le] at this; exact this.2
  unfold sr2h2wMU
  refine sr2lkrt_gadd (z := ((REC + a * m + b * RJ + r * R + c : ℕ) : ℤ))
    (sr2lkrt_gadd (z := ((REC + a * m + b * RJ + r * R : ℕ) : ℤ))
    (sr2lkrt_gadd (z := ((REC + a * m + b * RJ : ℕ) : ℤ))
    (sr2lkrt_gadd (z := ((REC + a * m : ℕ) : ℤ)) (sr2lkrt_gv (z := (REC : ℤ)) h64)
      (sr2lkrt_gmul (z := ((a * m : ℕ) : ℤ)) (sr2lkrt_gk (c := a) (by have := hk.1; push_cast; omega))
        (sr2lkrt_gv (z := (m : ℤ)) h65) (by push_cast; ring) (ab _ (by omega)))
      (by push_cast; ring) (ab _ (by omega)))
    (sr2lkrt_gmul (z := ((b * RJ : ℕ) : ℤ)) (sr2lkrt_gk (c := b) (by have := hk.2.1; push_cast; omega))
        (sr2lkrt_gv (z := (RJ : ℤ)) h59) (by push_cast; ring) (ab _ (by omega)))
      (by push_cast; ring) (ab _ (by omega)))
    (sr2lkrt_gmul (z := ((r * R : ℕ) : ℤ)) (sr2lkrt_gk (c := r) (by have := hk.2.2.1; push_cast; omega))
        (sr2lkrt_gv (z := (R : ℤ)) h40) (by push_cast; ring) (ab _ (by omega)))
      (by push_cast; ring) (ab _ (by omega)))
    (sr2lkrt_gk (c := c) (by have := hk.2.2.2; push_cast; omega)) (by push_cast; ring) (ab _ hs)

/-- The store chain and the return value. -/
theorem sr2h2wMSt_runs (loc μ : ℕ → ℤ) {DESC : ℕ} (hB : loc 3 = DESC)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hDesc : DESC + srRootDebitFixedDescStride ≤ lim.space)
    (h76 : True) :
    (sr2h2wSt (fun i => v (sr2h2wMdl i)) 3 0 srRootDebitFixedDescStride ;; .set 0 (v 76)).Runs lim
      ⟨loc, μ⟩ fun σ' => (∀ j < srRootDebitFixedDescStride, σ'.mem (DESC + j) = loc (sr2h2wMdl j)) ∧
        (∀ x, (x < DESC ∨ DESC + srRootDebitFixedDescStride ≤ x) → σ'.mem x = μ x) ∧
        σ'.loc = Function.update loc 0 (loc 76) := by
  refine Stmt.Runs.seq ((sr2h2w_st_chain (lim := lim) (fun i => v (sr2h2wMdl i)) 3 DESC
    (fun i => loc (sr2h2wMdl i)) hB hsw srRootDebitFixedDescStride 0 μ (by omega)
    (fun i _ _ μ' => sr2lkrt_gv rfl)).mono ?_)
  rintro ⟨loc', μ'⟩ ⟨a, b, c⟩
  simp only at a b c
  have a' := a.symm
  subst a'
  exact sr2lkrt_rset (loc 76) (sr2lkrt_gv rfl) ⟨fun j hj => b j (by omega) hj, fun x hx => c x (by omega), rfl⟩

theorem sr2h2wMdl_ne (j : ℕ) : sr2h2wMdl j ≠ 0 := by
  unfold sr2h2wMdl
  by_cases h : j < 36
  · interval_cases j <;> simp
  · rw [List.getD_eq_default _ _ (by simp; omega)]; norm_num

theorem sr2h2wMPostC_cost : sr2h2wMPostC.blockCost ≤ 1200 := by
  have h := sr2h2w_st_cost (fun i => v (sr2h2wMdl i)) 3 (fun i => by simp [Expr.cost])
    0 srRootDebitFixedDescStride
  have : srRootDebitFixedDescStride = 96 := rfl
  simp only [sr2h2wMPostC, sr2h2wMU, Stmt.blockCost, Expr.cost] at h ⊢
  omega

set_option maxHeartbeats 8000000 in
/-- **The descriptor block.** -/
theorem sr2h2wMPostC_runs {loc μ : ℕ → ℤ} {F DESC R J I n q MODT wR m REC : ℕ}
    (hsw : (lim.space : ℤ) ≤ lim.word) (hw : (100 : ℤ) ≤ lim.word)
    (h2 : loc 2 = F) (h3 : loc 3 = DESC) (h20 : loc 20 = n) (h21 : loc 21 = q)
    (h27 : loc 27 = MODT) (h47 : loc 47 = wR) (h40 : loc 40 = R) (h41 : loc 41 = J)
    (h42 : loc 42 = I) (h59 : loc 59 = ((R * J : ℕ) : ℤ)) (h60 : loc 60 = ((J * I : ℕ) : ℤ))
    (h64 : loc 64 = REC) (h65 : loc 65 = m)
    (hEnd : REC + 24 * m + 3 * (R * J) + R + 3 ≤ lim.space)
    (hLay : F + R + 2 * I + J + n + J * I ≤ lim.space) (hMod : MODT + wR * q ≤ lim.space)
    (hDesc : DESC + srRootDebitFixedDescStride ≤ lim.space) :
    sr2h2wMPostC.Runs lim ⟨loc, μ⟩ fun σ' =>
      σ'.loc 0 = ((REC + 24 * m + 3 * (R * J) + R + 3 : ℕ) : ℤ) ∧
      (∀ j < srRootDebitFixedDescStride, σ'.mem (DESC + j) = σ'.loc (sr2h2wMdl j)) ∧
      (∀ x, (x < DESC ∨ DESC + srRootDebitFixedDescStride ≤ x) → σ'.mem x = μ x) ∧
      σ'.loc 70 = ((REC + 16 * m : ℕ) : ℤ) ∧ σ'.loc 71 = ((REC + 17 * m : ℕ) : ℤ) ∧
      σ'.loc 72 = ((REC + 22 * m + 2 * (R * J) + 1 : ℕ) : ℤ) ∧
      σ'.loc 73 = ((REC + 22 * m + 3 * (R * J) + 2 : ℕ) : ℤ) ∧
      σ'.loc 74 = ((REC + 22 * m + 3 * (R * J) + R + 3 : ℕ) : ℤ) ∧
      σ'.loc 75 = ((REC + 23 * m + 3 * (R * J) + R + 3 : ℕ) : ℤ) ∧
      σ'.loc 76 = ((REC + 24 * m + 3 * (R * J) + R + 3 : ℕ) : ℤ) ∧
      σ'.loc 77 = ((F + R : ℕ) : ℤ) ∧ σ'.loc 78 = ((F + R + I : ℕ) : ℤ) ∧
      σ'.loc 79 = ((F + R + 2 * I + J : ℕ) : ℤ) ∧
      σ'.loc 80 = ((F + R + 2 * I + J + n : ℕ) : ℤ) ∧
      σ'.loc 81 = ((F + R + 2 * I + J + n + J * I : ℕ) : ℤ) ∧
      σ'.loc 82 = ((MODT + wR * q : ℕ) : ℤ) ∧ σ'.loc 83 = 0 ∧
      ∀ t, t ≠ 0 → (t < 70 ∨ 83 < t) → σ'.loc t = loc t := by
  have ab := fun a (ha : a ≤ lim.space) => sr2h2w_abs (lim := lim) ha hsw
  have hk : ∀ a b r c : ℕ, a ≤ 100 → b ≤ 100 → r ≤ 100 → c ≤ 100 → a ≤ 100 ∧ b ≤ 100 ∧ r ≤ 100 ∧ c ≤ 100 :=
    fun _ _ _ _ h1 h2 h3 h4 => ⟨h1, h2, h3, h4⟩
  have hU : ∀ (loc' : ℕ → ℤ), (∀ t < 70, loc' t = loc t) → ∀ a b r c : ℕ, a ≤ 100 → b ≤ 100 →
      r ≤ 100 → c ≤ 100 → REC + a * m + b * (R * J) + r * R + c ≤ lim.space →
      (sr2h2wMU a b r c).Gives lim ⟨loc', μ⟩ ((REC + a * m + b * (R * J) + r * R + c : ℕ) : ℤ) :=
    fun loc' hl a b r c ha hb hr hc hs => sr2h2wMU_gives a b r c (by rw [hl 64 (by omega)]; exact h64)
      (by rw [hl 65 (by omega)]; exact h65) (by rw [hl 59 (by omega)]; exact h59)
      (by rw [hl 40 (by omega)]; exact h40) hsw hw (hk a b r c ha hb hr hc) hs
  refine Stmt.Runs.seq (sr2lkrt_rset _ (hU loc (fun _ _ => rfl) 16 0 0 0 (by omega) (by omega)
    (by omega) (by omega) (by omega)) ?_)
  refine Stmt.Runs.seq (sr2lkrt_rset _ (hU _ (fun t ht => by sr2h2wM_l) 17 0 0 0 (by omega)
    (by omega) (by omega) (by omega) (by omega)) ?_)
  refine Stmt.Runs.seq (sr2lkrt_rset _ (hU _ (fun t ht => by sr2h2wM_l) 22 2 0 1 (by omega)
    (by omega) (by omega) (by omega) (by omega)) ?_)
  refine Stmt.Runs.seq (sr2lkrt_rset _ (hU _ (fun t ht => by sr2h2wM_l) 22 3 0 2 (by omega)
    (by omega) (by omega) (by omega) (by omega)) ?_)
  refine Stmt.Runs.seq (sr2lkrt_rset _ (hU _ (fun t ht => by sr2h2wM_l) 22 3 1 3 (by omega)
    (by omega) (by omega) (by omega) (by omega)) ?_)
  refine Stmt.Runs.seq (sr2lkrt_rset _ (hU _ (fun t ht => by sr2h2wM_l) 23 3 1 3 (by omega)
    (by omega) (by omega) (by omega) (by omega)) ?_)
  refine Stmt.Runs.seq (sr2lkrt_rset _ (hU _ (fun t ht => by sr2h2wM_l) 24 3 1 3 (by omega)
    (by omega) (by omega) (by omega) (by omega)) ?_)
  have gv := fun (loc' : ℕ → ℤ) (x : ℕ) (z : ℤ) (h : loc' x = z) =>
    sr2lkrt_gv (lim := lim) (σ := ⟨loc', μ⟩) h
  have hLd : (F + R : ℕ) ≤ lim.space ∧ (F + R + I : ℕ) ≤ lim.space ∧
      (F + R + 2 * I + J : ℕ) ≤ lim.space ∧ (F + R + 2 * I + J + n : ℕ) ≤ lim.space ∧
      (F + R + 2 * I + J + n + J * I : ℕ) ≤ lim.space := by omega
  obtain ⟨b1, b2, b3, b4, b5⟩ := hLd
  refine Stmt.Runs.seq (sr2lkrt_rset (((F + R : ℕ) : ℤ)) (sr2lkrt_gadd
    (gv _ 2 F (by sr2h2wM_l; exact h2)) (gv _ 40 R (by sr2h2wM_l; exact h40))
    (by push_cast; ring) (ab _ b1)) ?_)
  refine Stmt.Runs.seq (sr2lkrt_rset (((F + R + I : ℕ) : ℤ)) (sr2lkrt_gadd
    (gv _ 77 ((F + R : ℕ) : ℤ) (by sr2h2wM_l)) (gv _ 42 I (by sr2h2wM_l; exact h42))
    (by push_cast; ring) (ab _ b2)) ?_)
  refine Stmt.Runs.seq (sr2lkrt_rset (((F + R + 2 * I + J : ℕ) : ℤ)) (sr2lkrt_gadd
    (sr2lkrt_gadd (z := ((F + R + 2 * I : ℕ) : ℤ)) (gv _ 78 ((F + R + I : ℕ) : ℤ) (by sr2h2wM_l)) (gv _ 42 I (by sr2h2wM_l; exact h42))
      (by push_cast; ring) (ab _ (by omega))) (gv _ 41 J (by sr2h2wM_l; exact h41))
    (by push_cast; ring) (ab _ b3)) ?_)
  refine Stmt.Runs.seq (sr2lkrt_rset (((F + R + 2 * I + J + n : ℕ) : ℤ)) (sr2lkrt_gadd
    (gv _ 79 ((F + R + 2 * I + J : ℕ) : ℤ) (by sr2h2wM_l)) (gv _ 20 n (by sr2h2wM_l; exact h20))
    (by push_cast; ring) (ab _ b4)) ?_)
  refine Stmt.Runs.seq (sr2lkrt_rset (((F + R + 2 * I + J + n + J * I : ℕ) : ℤ)) (sr2lkrt_gadd
    (gv _ 80 ((F + R + 2 * I + J + n : ℕ) : ℤ) (by sr2h2wM_l))
    (gv _ 60 ((J * I : ℕ) : ℤ) (by sr2h2wM_l; exact h60))
    (by push_cast; ring) (ab _ b5)) ?_)
  refine Stmt.Runs.seq (sr2lkrt_rset (((MODT + wR * q : ℕ) : ℤ)) (sr2lkrt_gadd
    (gv _ 27 MODT (by sr2h2wM_l; exact h27)) (sr2lkrt_gmul (z := ((wR * q : ℕ) : ℤ))
      (gv _ 47 wR (by sr2h2wM_l; exact h47)) (gv _ 21 q (by sr2h2wM_l; exact h21))
      (by push_cast; ring) (ab _ (by omega))) (by push_cast; ring) (ab _ hMod)) ?_)
  refine Stmt.Runs.seq (sr2lkrt_rset (0 : ℤ) (sr2lkrt_gk (c := 0) (by omega)) ?_)
  refine (sr2h2wMSt_runs _ _ (by sr2h2wM_l; exact h3) hsw hDesc trivial).mono ?_
  rintro σ' ⟨a, b, c⟩
  refine ⟨?_, fun j hj => ?_, b, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first
    | (rw [a j hj, c, Function.update_of_ne (sr2h2wMdl_ne j)]; done)
    | (rw [c]; sr2h2wM_l; done)
    | (intro t h0 ht; rw [c]; sr2h2wM_l; done)
    | (rw [c]; sr2h2wM_l; push_cast; ring)
    | (rw [a j hj, c, Function.update_of_ne (sr2h2wMdl_ne j)])
    | skip

end C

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
# Hub planner, piece materializer: the main procedure (`ModSr2Hub2PlanWMain`)

Prefix `sr2h2wM`. `Sr2h2wMLF`: the locals invariant. Stage 1 = `sr2h2wM_stage1`: PreA block then
the record call; post: `Sr2h2wMLF`, `loc 65 = m`, the records in memory, the frame.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The locals invariant after the loads and the layout arithmetic. -/
structure Sr2h2wMLF (loc μ : ℕ → ℤ) (CB PT F DESC R J I n : ℕ) : Prop where
  h0 : ∀ t < 20, loc t = frame [(CB : ℤ), (PT : ℤ), (F : ℤ), (DESC : ℤ)] t
  h1 : ∀ i < 17, loc (20 + i) = μ (CB + i) ∧ loc (40 + i) = μ (PT + i)
  h59 : loc 59 = ((R * J : ℕ) : ℤ)
  h60 : loc 60 = ((J * I : ℕ) : ℤ)
  h61 : loc 61 = ((F + R + 2 * I + J + n + 2 * (J * I) : ℕ) : ℤ)
  h62 : loc 62 = ((R * I : ℕ) : ℤ)
  h63 : loc 63 = ((F + R + 2 * I + J + n + 2 * (J * I) + R * I + 1 : ℕ) : ℤ)
  h64 : loc 64 = ((F + R + 2 * I + J + n + 2 * (J * I) + 2 * (R * I) + 1 : ℕ) : ℤ)

theorem Sr2h2wMLF.upd {loc μ : ℕ → ℤ} {CB PT F DESC R J I n : ℕ}
    (h : Sr2h2wMLF loc μ CB PT F DESC R J I n) {x : ℕ} (hx : 65 ≤ x) (r : ℤ) :
    Sr2h2wMLF (Function.update loc x r) μ CB PT F DESC R J I n := by
  have u : ∀ t, t < 65 → Function.update loc x r t = loc t := fun t ht =>
    Function.update_of_ne (by omega) _ _
  exact ⟨fun t ht => by rw [u t (by omega)]; exact h.h0 t ht,
    fun i hi => by rw [u _ (by omega), u _ (by omega)]; exact h.h1 i hi,
    by rw [u _ (by omega)]; exact h.h59, by rw [u _ (by omega)]; exact h.h60,
    by rw [u _ (by omega)]; exact h.h61, by rw [u _ (by omega)]; exact h.h62,
    by rw [u _ (by omega)]; exact h.h63, by rw [u _ (by omega)]; exact h.h64⟩

section
variable {lim : Limits}

/-- Arguments that are locals. -/
theorem sr2h2w_argsV (σ : State) (idx : List ℕ) :
    (∀ e ∈ idx.map v, e.Safe lim σ) ∧ (idx.map v).map (·.val σ) = idx.map σ.loc := by
  refine ⟨fun e he => ?_, ?_⟩
  · obtain ⟨i, -, rfl⟩ := List.mem_map.1 he
    trivial
  · simp [List.map_map, Function.comp_def, Expr.val]

end

set_option maxHeartbeats 8000000 in
theorem sr2h2wM_stage1 {Prog : Program} {o d : ℕ} {lim : Limits}
    (hp1 : Prog[o + 1]? = some sr2h2wRecBody)
    (hd : d + 4 ≤ lim.depth) {E : Sr2PlanEnv} {nPools : ℕ} {G : Sr2hp2Geo E nPools}
    {pc : Fin G.nPc} {μ : ℕ → ℤ} {CB DENSE DON MODT SCR POOL_IN PT FREE DESC : ℕ}
    {a : Sr2h2rTabAd}
    (X : Sr2h2wCx lim G pc μ CB DENSE DON MODT SCR POOL_IN PT FREE DESC a) :
    Ends lim Prog d (sr2h2wMPreA ;;
      .call (o + 1) [v 40, v 41, v 50, v 51, v 52, v 53, v 54, v 55, v 36, v 20, v 21, v 64] 65)
      ⟨frame [(CB : ℤ), (PT : ℤ), (FREE : ℤ), (DESC : ℤ)], μ⟩ (500 + sr2h2wRecT (G.pcs pc).rows.length (a.incOff (G.pcs pc).rows.length)) fun σ =>
      Sr2h2wMLF σ.loc μ CB PT FREE DESC (G.pcs pc).rows.length (G.pcs pc).cols.length
        (G.pcs pc).slab.length E.x.n ∧
      σ.loc 65 = (((sr2h2wTD μ a DON E.x.n (G.pcs pc).cols.length (2 ^ E.w)).recs
        (G.pcs pc).rows.length).length : ℤ) ∧
      Seg σ.mem (FREE + (G.pcs pc).rows.length + 2 * (G.pcs pc).slab.length +
        (G.pcs pc).cols.length + E.x.n + 2 * ((G.pcs pc).cols.length * (G.pcs pc).slab.length) +
        2 * ((G.pcs pc).rows.length * (G.pcs pc).slab.length) + 1)
        ((sr2h2wTD μ a DON E.x.n (G.pcs pc).cols.length (2 ^ E.w)).recs
          (G.pcs pc).rows.length).flatten ∧
      ∀ x, (x < FREE + (G.pcs pc).rows.length + 2 * (G.pcs pc).slab.length +
        (G.pcs pc).cols.length + E.x.n + 2 * ((G.pcs pc).cols.length * (G.pcs pc).slab.length) +
        2 * ((G.pcs pc).rows.length * (G.pcs pc).slab.length) + 1 ∨
        FREE + (G.pcs pc).rows.length + 2 * (G.pcs pc).slab.length +
        (G.pcs pc).cols.length + E.x.n + 2 * ((G.pcs pc).cols.length * (G.pcs pc).slab.length) +
        2 * ((G.pcs pc).rows.length * (G.pcs pc).slab.length) + 1 + 8 *
        ((sr2h2wTD μ a DON E.x.n (G.pcs pc).cols.length (2 ^ E.w)).recs
          (G.pcs pc).rows.length).length ≤ x) → σ.mem x = μ x := by
  have hT := X.tab
  have hC := X.ctx
  have hsz := X.sz_ge
  have hfree := X.hfree
  have hscr := X.hscr
  have hsp := X.hsp
  have hw := hC.hwords
  obtain ⟨t0, t1, t2, t3, t4, t5, t6, t7, t8⟩ := hsp.htab
  have hCB := hsp.hCB
  set R := (G.pcs pc).rows.length with hRdef
  set J := (G.pcs pc).cols.length with hJdef
  set I := (G.pcs pc).slab.length with hIdef
  set n := E.x.n with hndef
  have hsz2 : sr2h2wSz G pc a = 64 * (a.incOff R + R * J + R * I + J * I + R + J + I + n + 1) := rfl
  refine Ends.next 400 ((Ends.block (sr2h2wMPreA_runs (CB := CB) (PT := PT) (F := FREE)
    (DESC := DESC) (R := R) (J := J) (I := I) (n := n) (by simp [frame]) (by simp [frame])
    (by simp [frame]) X.hStd.space_le (by omega) (by omega) hT.hR hT.hJ hT.hI hw.1
    (by omega) (by omega)) sr2h2wMPreA_cost).mono le_rfl ?_) (by omega)
  rintro ⟨loc1, μ1⟩ ⟨hm1, hl0, hl1, h59, h60, h61, h62, h63, h64⟩
  simp only at hm1 hl0 hl1 h59 h60 h61 h62 h63 h64
  have hm1' := hm1.symm
  subst hm1'
  have e : ∀ i, i ≤ 16 → loc1 (40 + i) = μ (PT + i) := fun i hi => (hl1 i (by omega)).2
  have c : ∀ i, i ≤ 16 → loc1 (20 + i) = μ (CB + i) := fun i hi => (hl1 i (by omega)).1
  obtain ⟨a9, a10, a11, a12, a13, a14, a15, a16⟩ := hT.hhdr
  have hREC : FREE ≤ FREE + R + 2 * I + J + n + 2 * (J * I) + 2 * (R * I) + 1 := by omega
  have hREC2 : FREE + R + 2 * I + J + n + 2 * (J * I) + 2 * (R * I) + 1 + 8 * a.incOff R ≤
      FREE + sr2h2wSz G pc a := by omega
  have hv := sr2h2w_argsV (lim := lim) ⟨loc1, μ⟩ [40, 41, 50, 51, 52, 53, 54, 55, 36, 20, 21, 64]
  simp only [List.map_cons, List.map_nil] at hv
  refine Ends.callLast (sr2h2wRec_meets (d := d + 1) hp1 (X.recIn hREC hREC2))
    (fun r μ2 hr => ?_) ⟨hv.1, ?_⟩ (by omega) ?_
  · obtain ⟨hr1, hr2, hr3⟩ := hr
    exact ⟨Sr2h2wMLF.upd ⟨hl0, hl1, h59, h60, h61, h62, h63, h64⟩ (by omega) r,
      by show Function.update loc1 65 r 65 = _; rw [Function.update_self]; exact hr1, hr2, hr3⟩
  · simp only [List.map_cons, List.map_nil, sr2h2wRecA, add_zero]
    have e40 : loc1 40 = μ PT := by simpa using e 0 (by omega)
    have c20 : loc1 20 = μ CB := by simpa using c 0 (by omega)
    rw [hv.2]
    rw [e40, e 1 (by omega), e 10 (by omega), e 11 (by omega), e 12 (by omega),
      e 13 (by omega), e 14 (by omega), e 15 (by omega), c 16 (by omega), c20,
      c 1 (by omega), h64, hT.hR, hT.hJ, a10, a11, a12, a13, a14, a15, hw.1, hw.2.1,
      hw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]
    rfl
  · simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      sr2h2wRecT]
    have hoff : (sr2h2wTD μ a DON E.x.n (G.pcs pc).cols.length (2 ^ E.w)).off (G.pcs pc).rows.length =
      a.incOff R := rfl
    simp only [hoff]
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
# Hub planner, piece materializer: the middle calls (`ModSr2Hub2PlanWMainS`)

Prefix `sr2h2wM`. The stages after the record call: `sr2h2wM_stageEd`, `_stageLo`, `_stageMp`.
Each is one `Ends` of one call, from the locals invariant `Sr2h2wMLF`, the facts about the
current memory (agreeing with the input outside the work region) and the output of the call.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The records of the record loop. -/
abbrev sr2h2wMRows {E : Sr2PlanEnv} {nPools : ℕ} (G : Sr2hp2Geo E nPools) (pc : Fin G.nPc)
    (μ : ℕ → ℤ) (a : Sr2h2rTabAd) (DON : ℕ) : List (List ℤ) :=
  (sr2h2wTD μ a DON E.x.n (G.pcs pc).cols.length (2 ^ E.w)).recs (G.pcs pc).rows.length

/-- The address of the records. -/
abbrev sr2h2wMREC {E : Sr2PlanEnv} {nPools : ℕ} (G : Sr2hp2Geo E nPools) (pc : Fin G.nPc)
    (F : ℕ) : ℕ :=
  F + (G.pcs pc).rows.length + 2 * (G.pcs pc).slab.length + (G.pcs pc).cols.length + E.x.n +
    2 * ((G.pcs pc).cols.length * (G.pcs pc).slab.length) +
    2 * ((G.pcs pc).rows.length * (G.pcs pc).slab.length) + 1

/-- The address of the `L_OFF` array. -/
abbrev sr2h2wMLO {E : Sr2PlanEnv} {nPools : ℕ} (G : Sr2hp2Geo E nPools) (pc : Fin G.nPc)
    (F : ℕ) : ℕ :=
  F + (G.pcs pc).rows.length + 2 * (G.pcs pc).slab.length + (G.pcs pc).cols.length + E.x.n +
    2 * ((G.pcs pc).cols.length * (G.pcs pc).slab.length)

/-- The address of the `L_VAL` array. -/
abbrev sr2h2wMLV {E : Sr2PlanEnv} {nPools : ℕ} (G : Sr2hp2Geo E nPools) (pc : Fin G.nPc)
    (F : ℕ) : ℕ :=
  sr2h2wMLO G pc F + (G.pcs pc).rows.length * (G.pcs pc).slab.length + 1

/-- What the L side leaves. -/
structure Sr2h2wMLoOut (μ μ' : ℕ → ℤ) (R I n DENSE LO LV : ℕ) (vr sl : ℕ → ℕ) (r : ℤ) : Prop where
  hr : r = (sr2h2wLoC μ I n DENSE vr sl (R * I) : ℤ)
  hLO : ∀ c ≤ R * I, μ' (LO + c) = sr2h2wLoC μ I n DENSE vr sl c
  hLV : ∀ c < R * I, sr2h2wLoNN μ I n DENSE vr sl c →
    μ' (LV + sr2h2wLoC μ I n DENSE vr sl c) = sr2h2wLoV μ I n DENSE vr sl c
  hfr : ∀ x, (x < LO ∨ LO + R * I + 1 ≤ x) →
    (x < LV ∨ LV + sr2h2wLoC μ I n DENSE vr sl (R * I) ≤ x) → μ' x = μ x

theorem sr2h2wMREC_eq {E : Sr2PlanEnv} {nPools : ℕ} (G : Sr2hp2Geo E nPools) (pc : Fin G.nPc)
    (F : ℕ) : sr2h2wMREC G pc F = sr2h2wMLV G pc F + (G.pcs pc).rows.length *
      (G.pcs pc).slab.length := by
  unfold sr2h2wMREC sr2h2wMLV sr2h2wMLO; omega

theorem sr2h2wMLV_eq {E : Sr2PlanEnv} {nPools : ℕ} (G : Sr2hp2Geo E nPools) (pc : Fin G.nPc)
    (F : ℕ) : sr2h2wMLV G pc F = sr2h2wMLO G pc F + (G.pcs pc).rows.length *
      (G.pcs pc).slab.length + 1 := rfl

theorem sr2h2wMLO_eq {E : Sr2PlanEnv} {nPools : ℕ} (G : Sr2hp2Geo E nPools) (pc : Fin G.nPc)
    (F : ℕ) : sr2h2wMLO G pc F = F + (G.pcs pc).rows.length + 2 * (G.pcs pc).slab.length +
      (G.pcs pc).cols.length + E.x.n + 2 * ((G.pcs pc).cols.length * (G.pcs pc).slab.length) :=
  rfl

theorem sr2h2wM_sz_eq {E : Sr2PlanEnv} {nPools : ℕ} (G : Sr2hp2Geo E nPools) (pc : Fin G.nPc)
    (a : Sr2h2rTabAd) : sr2h2wSz G pc a = 64 * (a.incOff (G.pcs pc).rows.length +
      (G.pcs pc).rows.length * (G.pcs pc).cols.length +
      (G.pcs pc).rows.length * (G.pcs pc).slab.length +
      (G.pcs pc).cols.length * (G.pcs pc).slab.length + (G.pcs pc).rows.length +
      (G.pcs pc).cols.length + (G.pcs pc).slab.length + E.x.n + 1) := rfl

section S

variable {lim : Limits} {E : Sr2PlanEnv} {nPools : ℕ} {G : Sr2hp2Geo E nPools} {pc : Fin G.nPc}
  {μ : ℕ → ℤ} {CB DENSE DON MODT SCR POOL_IN PT FREE DESC : ℕ} {a : Sr2h2rTabAd}

/-- The values of the locals that the calls read. -/
theorem Sr2h2wMLF.vals {loc : ℕ → ℤ}
    (X : Sr2h2wCx lim G pc μ CB DENSE DON MODT SCR POOL_IN PT FREE DESC a)
    (L : Sr2h2wMLF loc μ CB PT FREE DESC (G.pcs pc).rows.length (G.pcs pc).cols.length
      (G.pcs pc).slab.length E.x.n) :
    loc 40 = (G.pcs pc).rows.length ∧ loc 41 = (G.pcs pc).cols.length ∧
    loc 42 = (G.pcs pc).slab.length ∧ loc 20 = E.x.n ∧ loc 49 = a.ROWV ∧ loc 56 = a.SLAB ∧
    loc 55 = a.COLS ∧ loc 24 = E.csr.T_TAB ∧ loc 25 = E.T_MASKED ∧ loc 26 = DENSE ∧
    loc 2 = FREE := by
  have hT := X.tab
  have hC := X.ctx
  have hw := hC.hwords
  obtain ⟨a9, a10, a11, a12, a13, a14, a15, a16⟩ := hT.hhdr
  have e : ∀ i, i < 17 → loc (40 + i) = μ (PT + i) := fun i hi => (L.h1 i hi).2
  have c : ∀ i, i < 17 → loc (20 + i) = μ (CB + i) := fun i hi => (L.h1 i hi).1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := e 0 (by omega); simpa [hT.hR] using this
  · have := e 1 (by omega); rw [this]; exact hT.hJ
  · have := e 2 (by omega); rw [this]; exact hT.hI
  · have := c 0 (by omega); simpa [hw.1] using this
  · have := e 9 (by omega); rw [this]; exact a9
  · have := e 16 (by omega); rw [this]; exact a16
  · have := e 15 (by omega); rw [this]; exact a15
  · have := c 4 (by omega); rw [this]; exact hw.2.2.2.2.1
  · have := c 5 (by omega); rw [this]; exact hw.2.2.2.2.2.1
  · have := c 6 (by omega); rw [this]; exact hw.2.2.2.2.2.2.1
  · rw [L.h0 2 (by omega)]; rfl

/-- The number of records is at most the number of incidences. -/
theorem sr2h2wM_m_le (X : Sr2h2wCx lim G pc μ CB DENSE DON MODT SCR POOL_IN PT FREE DESC a) :
    (sr2h2wMRows G pc μ a DON).length ≤ a.incOff (G.pcs pc).rows.length :=
  (sr2h2wTD μ a DON E.x.n (G.pcs pc).cols.length (2 ^ E.w)).recs_len_le
    (R := (G.pcs pc).rows.length) X.tab.hincMono

/-- The arguments of a call that are locals, with their values. -/
theorem sr2h2wM_argsL (σ : State) (idx : List ℕ) :
    (∀ e ∈ idx.map v, e.Safe lim σ) ∧ (idx.map v).map (·.val σ) = idx.map σ.loc :=
  sr2h2w_argsV σ idx

/-- **The E side call.** -/
theorem sr2h2wM_stageEd {Prog : Program} {o d : ℕ} (hP : sr2hbAt Prog o (sr2h2wMCode o))
    (hd : d + 4 ≤ lim.depth)
    (X : Sr2h2wCx lim G pc μ CB DENSE DON MODT SCR POOL_IN PT FREE DESC a)
    {loc : ℕ → ℤ} {μ1 : ℕ → ℤ}
    (L : Sr2h2wMLF loc μ CB PT FREE DESC (G.pcs pc).rows.length (G.pcs pc).cols.length
      (G.pcs pc).slab.length E.x.n)
    (h65 : loc 65 = ((sr2h2wMRows G pc μ a DON).length : ℤ))
    (hseg : Seg μ1 (sr2h2wMREC G pc FREE) (sr2h2wMRows G pc μ a DON).flatten)
    (hag : ∀ x, (x < FREE ∨ FREE + sr2h2wSz G pc a ≤ x) → μ1 x = μ x) {T : ℕ}
    (hT : sr2h2wEdT (sr2h2wMRows G pc μ a DON).length (G.pcs pc).rows.length
      (G.pcs pc).cols.length + 10 ≤ T) :
    Ends lim Prog d (.call (o + 2) [v 65, v 64, v 40, v 41] 66) ⟨loc, μ1⟩ T fun σ =>
      ∃ r, σ.loc = Function.update loc 66 r ∧
        Sr2h2wEdOut μ1 σ.mem (sr2h2wMRows G pc μ a DON).length (sr2h2wMREC G pc FREE)
          (G.pcs pc).rows.length (G.pcs pc).cols.length E.w (sr2h2wMRows G pc μ a DON) r := by
  obtain ⟨v40, v41, -⟩ := L.vals X
  have hsz := X.sz_ge
  have hm := sr2h2wM_m_le X
  have hfree := X.hfree
  have hscr := X.hscr
  have hsz2 := sr2h2wM_sz_eq G pc a
  have hREC := sr2h2wMREC_eq G pc FREE
  have hLV := sr2h2wMLV_eq G pc FREE
  have hLO := sr2h2wMLO_eq G pc FREE
  have hC := X.ctx
  have hword := X.hword
  have hn3 : ((E.x.n * E.x.n * E.x.n : ℕ) : ℤ) ≤ lim.word := by
    have : ((E.x.n * E.x.n * E.x.n : ℕ) : ℤ) ≤ ((2 ^ (E.w + 1) + E.x.n * E.x.n * E.x.n + 1 : ℕ) : ℤ) := by
      exact_mod_cast Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)
    omega
  have hRecIn := X.recIn (REC := sr2h2wMREC G pc FREE) (by omega) (by omega)
  have hl : (APSPResearch.Frontier.h2Q3NSorted (sr2h2wMRows G pc μ a DON)).length =
      (sr2h2wMRows G pc μ a DON).length := (List.perm_insertionSort _ _).length_eq
  have hz := (G.sr2h2w_srt (pc := pc) hC.hdon X.tab).mono
  rw [hl] at hz
  have hspE : sr2h2wEdEnd (sr2h2wMRows G pc μ a DON).length (sr2h2wMREC G pc FREE)
      (G.pcs pc).rows.length (G.pcs pc).cols.length + 8 ≤ lim.space := by
    unfold sr2h2wEdEnd; omega
  have hin := sr2h2wRD_edIn hRecIn hn3 rfl hseg hz hspE
  have hv := sr2h2wM_argsL (lim := lim) ⟨loc, μ1⟩ [65, 64, 40, 41]
  simp only [List.map_cons, List.map_nil] at hv
  refine Ends.callLast (sr2h2wEd_meets (d := d + 1) (sr2h2wMEq o) (hP 2 (by simp [sr2h2wMCode]))
    (hP 5 (by simp [sr2h2wMCode])) (hP 6 (by simp [sr2h2wMCode])) (hP 7 (by simp [sr2h2wMCode]))
    (hP 8 (by simp [sr2h2wMCode])) (hP 9 (by simp [sr2h2wMCode])) (hP 10 (by simp [sr2h2wMCode]))
    X.hStd (by omega) hin) (fun r μ2 hr => ⟨r, rfl, hr⟩) ⟨hv.1, ?_⟩ (by omega) ?_
  · simp only [List.map_cons, List.map_nil]
    rw [hv.2, h65, L.h64, v40, v41]
    rfl
  · show (List.map Expr.cost [v 65, v 64, v 40, v 41]).sum + 2 +
      sr2h2wEdT (sr2h2wMRows G pc μ a DON).length (G.pcs pc).rows.length
        (G.pcs pc).cols.length ≤ T
    simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    omega

/-- **The L side call.** -/
theorem sr2h2wM_stageLo {Prog : Program} {o d : ℕ} (hP : sr2hbAt Prog o (sr2h2wMCode o))
    (hd : d + 4 ≤ lim.depth)
    (X : Sr2h2wCx lim G pc μ CB DENSE DON MODT SCR POOL_IN PT FREE DESC a)
    {loc : ℕ → ℤ} {μ2 : ℕ → ℤ}
    (L : Sr2h2wMLF loc μ CB PT FREE DESC (G.pcs pc).rows.length (G.pcs pc).cols.length
      (G.pcs pc).slab.length E.x.n)
    (hag : ∀ x, (x < FREE ∨ FREE + sr2h2wSz G pc a ≤ x) → μ2 x = μ x) {T : ℕ}
    (hT : sr2h2wLoT (G.pcs pc).rows.length (G.pcs pc).slab.length + 10 ≤ T) :
    Ends lim Prog d (.call (o + 3) [v 40, v 42, v 20, v 49, v 56, v 26, v 61, v 63] 67)
      ⟨loc, μ2⟩ T fun σ => ∃ r, σ.loc = Function.update loc 67 r ∧
        Sr2h2wMLoOut μ2 σ.mem (G.pcs pc).rows.length (G.pcs pc).slab.length E.x.n DENSE
          (sr2h2wMLO G pc FREE) (sr2h2wMLV G pc FREE) (sr2h2wVr G pc)
          (sr2h2wMpLf (G.pcs pc).slab) r := by
  obtain ⟨v40, v41, v42, v20, v49, v56, -, -, -, v26, -⟩ := L.vals X
  have hsz := X.sz_ge
  have hsz2 := sr2h2wM_sz_eq G pc a
  have hREC := sr2h2wMREC_eq G pc FREE
  have hLV := sr2h2wMLV_eq G pc FREE
  have hLO := sr2h2wMLO_eq G pc FREE
  have hv := sr2h2wM_argsL (lim := lim) ⟨loc, μ2⟩ [40, 42, 20, 49, 56, 26, 61, 63]
  simp only [List.map_cons, List.map_nil] at hv
  have hin := X.loIn hag (LO := sr2h2wMLO G pc FREE) (LV := sr2h2wMLV G pc FREE)
    (by omega) (by omega) (by omega)
  refine Ends.callLast (R := fun r μ' => Sr2h2wMLoOut μ2 μ' (G.pcs pc).rows.length
    (G.pcs pc).slab.length E.x.n DENSE (sr2h2wMLO G pc FREE) (sr2h2wMLV G pc FREE)
    (sr2h2wVr G pc) (sr2h2wMpLf (G.pcs pc).slab) r)
    ((sr2h2wLo_meets (d := d + 1) (hP 3 (by simp [sr2h2wMCode])) hin).mono le_rfl
      (fun r μ' h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩))
    (fun r μ' hr => ⟨r, rfl, hr⟩) ⟨hv.1, ?_⟩ (by omega) ?_
  · simp only [List.map_cons, List.map_nil]
    rw [hv.2, v40, v42, v20, v49, v56, v26, L.h61, L.h63]
    rfl
  · simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    omega

/-- **The maps call.** -/
theorem sr2h2wM_stageMp {Prog : Program} {o d : ℕ} (hP : sr2hbAt Prog o (sr2h2wMCode o))
    (hd : d + 4 ≤ lim.depth) {N0 kT : ℕ} {planNeed : List ℕ → Need}
    (hE : Sr2PlanEnv.Ok N0 kT planNeed E)
    (X : Sr2h2wCx lim G pc μ CB DENSE DON MODT SCR POOL_IN PT FREE DESC a)
    {loc : ℕ → ℤ} {μ3 : ℕ → ℤ}
    (L : Sr2h2wMLF loc μ CB PT FREE DESC (G.pcs pc).rows.length (G.pcs pc).cols.length
      (G.pcs pc).slab.length E.x.n)
    (hag : ∀ x, (x < FREE ∨ FREE + sr2h2wSz G pc a ≤ x) → μ3 x = μ x) {T : ℕ}
    (hT : sr2h2wMpT (G.pcs pc).rows.length (G.pcs pc).slab.length (G.pcs pc).cols.length
      E.x.n + 20 ≤ T) :
    Ends lim Prog d (.call (o + 4) [v 40, v 42, v 41, v 20, v 49, v 56, v 55, v 24, v 25, v 2] 68)
      ⟨loc, μ3⟩ T fun σ => ∃ r, σ.loc = Function.update loc 68 r ∧
        Sr2h2wMpOut μ3 σ.mem (G.pcs pc).rows.length (G.pcs pc).slab.length
          (G.pcs pc).cols.length E.x.n a.ROWV a.SLAB a.COLS E.csr.T_TAB E.T_MASKED FREE
          (sr2h2wMpLf (G.pcs pc).slab) (sr2h2wMpLf (G.pcs pc).cols) r := by
  obtain ⟨v40, v41, v42, v20, v49, v56, v55, v24, v25, -, v2⟩ := L.vals X
  have hsz := X.sz_ge
  have hsz2 := sr2h2wM_sz_eq G pc a
  have hREC := sr2h2wMREC_eq G pc FREE
  have hLV := sr2h2wMLV_eq G pc FREE
  have hLO := sr2h2wMLO_eq G pc FREE
  have hv := sr2h2wM_argsL (lim := lim) ⟨loc, μ3⟩ [40, 42, 41, 20, 49, 56, 55, 24, 25, 2]
  simp only [List.map_cons, List.map_nil] at hv
  have hin := X.mpIn hE hag (by unfold sr2h2wMpEnd; omega)
  refine Ends.callLast (sr2h2wMaps_meets (d := d + 1) (sr2h2wMMq o)
    (hP 4 (by simp [sr2h2wMCode])) (hP 9 (by simp [sr2h2wMCode])) (hP 11 (by simp [sr2h2wMCode]))
    (hP 12 (by simp [sr2h2wMCode])) (hP 13 (by simp [sr2h2wMCode]))
    (hP 14 (by simp [sr2h2wMCode])) (hP 15 (by simp [sr2h2wMCode])) (by omega) hin)
    (fun r μ' hr => ⟨r, rfl, hr⟩) ⟨hv.1, ?_⟩ (by omega) ?_
  · simp only [List.map_cons, List.map_nil]
    rw [hv.2, v40, v42, v41, v20, v49, v56, v55, v24, v25, v2]
  · simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    omega

end S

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
# Hub planner, piece materializer: the whole body (`ModSr2Hub2PlanWMainM`)

Prefix `sr2h2wM`. `sr2h2wMDv`: the descriptor words. `sr2h2wMDv_eq`: the locals of the store chain.
`sr2h2wM_stageC`: the last block. `Sr2h2wMPost`: what the body leaves. `sr2h2wM_ends`: `Ends` of
the whole body.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The 36 meaningful descriptor words. -/
def sr2h2wMDv (μ : ℕ → ℤ) (CB PT MODT F REC R J I n m wR q LO LV : ℕ) (g lO : ℤ) : List ℤ :=
  [μ (PT + 3),
    (R : ℤ),
    (I : ℤ),
    (J : ℤ),
    μ (PT + 4),
    μ (PT + 5),
    μ (PT + 6),
    μ (PT + 7),
    μ (PT + 8),
    (F : ℤ),
    ((F + R : ℕ) : ℤ),
    ((F + R + 2 * I + J : ℕ) : ℤ),
    ((F + R + I : ℕ) : ℤ),
    ((REC + 17 * m : ℕ) : ℤ),
    ((REC + 23 * m + 3 * (R * J) + R + 3 : ℕ) : ℤ),
    (m : ℤ),
    ((F + R + 2 * I + J + n + J * I : ℕ) : ℤ),
    ((REC + 22 * m + 2 * (R * J) + 1 : ℕ) : ℤ),
    μ (CB + 8),
    μ (CB + 9),
    0,
    g,
    lO,
    ((F + R + 2 * I + J + n : ℕ) : ℤ),
    ((REC + 22 * m + 3 * (R * J) + 2 : ℕ) : ℤ),
    ((REC + 22 * m + 3 * (R * J) + R + 3 : ℕ) : ℤ),
    ((REC + 16 * m : ℕ) : ℤ),
    (LO : ℤ),
    (LV : ℤ),
    μ CB,
    μ (CB + 1),
    μ (CB + 10),
    μ (CB + 11),
    μ (CB + 12),
    μ (CB + 13),
    ((MODT + wR * q : ℕ) : ℤ)]

theorem sr2h2wMDv_eq {loc : ℕ → ℤ} {μ : ℕ → ℤ} {CB PT MODT F REC R J I n m wR q LO LV : ℕ} {g lO : ℤ}
    (hA : ∀ i < 17, loc (20 + i) = μ (CB + i)) (hB : ∀ i < 17, loc (40 + i) = μ (PT + i))
    (h2 : loc 2 = F) (h40 : loc 40 = R) (h41 : loc 41 = J) (h42 : loc 42 = I)
    (h61 : loc 61 = LO) (h63 : loc 63 = LV) (h65 : loc 65 = m) (h66 : loc 66 = g)
    (h67 : loc 67 = lO)
    (h70 : loc 70 = ((REC + 16 * m : ℕ) : ℤ)) (h71 : loc 71 = ((REC + 17 * m : ℕ) : ℤ))
    (h72 : loc 72 = ((REC + 22 * m + 2 * (R * J) + 1 : ℕ) : ℤ))
    (h73 : loc 73 = ((REC + 22 * m + 3 * (R * J) + 2 : ℕ) : ℤ))
    (h74 : loc 74 = ((REC + 22 * m + 3 * (R * J) + R + 3 : ℕ) : ℤ))
    (h75 : loc 75 = ((REC + 23 * m + 3 * (R * J) + R + 3 : ℕ) : ℤ))
    (h77 : loc 77 = ((F + R : ℕ) : ℤ)) (h78 : loc 78 = ((F + R + I : ℕ) : ℤ))
    (h79 : loc 79 = ((F + R + 2 * I + J : ℕ) : ℤ))
    (h80 : loc 80 = ((F + R + 2 * I + J + n : ℕ) : ℤ))
    (h81 : loc 81 = ((F + R + 2 * I + J + n + J * I : ℕ) : ℤ))
    (h82 : loc 82 = ((MODT + wR * q : ℕ) : ℤ)) (h83 : loc 83 = 0) :
    ∀ j < srRootDebitFixedDescStride, loc (sr2h2wMdl j) =
      (sr2h2wMDv μ CB PT MODT F REC R J I n m wR q LO LV g lO).getD j 0 := by
  intro j hj
  by_cases hj36 : j < 36
  · interval_cases j
    · show loc 43 = μ (PT + 3)
      exact hB 3 (by norm_num)
    · show loc 40 = (R : ℤ)
      exact h40
    · show loc 42 = (I : ℤ)
      exact h42
    · show loc 41 = (J : ℤ)
      exact h41
    · show loc 44 = μ (PT + 4)
      exact hB 4 (by norm_num)
    · show loc 45 = μ (PT + 5)
      exact hB 5 (by norm_num)
    · show loc 46 = μ (PT + 6)
      exact hB 6 (by norm_num)
    · show loc 47 = μ (PT + 7)
      exact hB 7 (by norm_num)
    · show loc 48 = μ (PT + 8)
      exact hB 8 (by norm_num)
    · show loc 2 = (F : ℤ)
      exact h2
    · show loc 77 = ((F + R : ℕ) : ℤ)
      exact h77
    · show loc 79 = ((F + R + 2 * I + J : ℕ) : ℤ)
      exact h79
    · show loc 78 = ((F + R + I : ℕ) : ℤ)
      exact h78
    · show loc 71 = ((REC + 17 * m : ℕ) : ℤ)
      exact h71
    · show loc 75 = ((REC + 23 * m + 3 * (R * J) + R + 3 : ℕ) : ℤ)
      exact h75
    · show loc 65 = (m : ℤ)
      exact h65
    · show loc 81 = ((F + R + 2 * I + J + n + J * I : ℕ) : ℤ)
      exact h81
    · show loc 72 = ((REC + 22 * m + 2 * (R * J) + 1 : ℕ) : ℤ)
      exact h72
    · show loc 28 = μ (CB + 8)
      exact hA 8 (by norm_num)
    · show loc 29 = μ (CB + 9)
      exact hA 9 (by norm_num)
    · show loc 83 = 0
      exact h83
    · show loc 66 = g
      exact h66
    · show loc 67 = lO
      exact h67
    · show loc 80 = ((F + R + 2 * I + J + n : ℕ) : ℤ)
      exact h80
    · show loc 73 = ((REC + 22 * m + 3 * (R * J) + 2 : ℕ) : ℤ)
      exact h73
    · show loc 74 = ((REC + 22 * m + 3 * (R * J) + R + 3 : ℕ) : ℤ)
      exact h74
    · show loc 70 = ((REC + 16 * m : ℕ) : ℤ)
      exact h70
    · show loc 61 = (LO : ℤ)
      exact h61
    · show loc 63 = (LV : ℤ)
      exact h63
    · show loc 20 = μ CB
      exact hA 0 (by norm_num)
    · show loc 21 = μ (CB + 1)
      exact hA 1 (by norm_num)
    · show loc 30 = μ (CB + 10)
      exact hA 10 (by norm_num)
    · show loc 31 = μ (CB + 11)
      exact hA 11 (by norm_num)
    · show loc 32 = μ (CB + 12)
      exact hA 12 (by norm_num)
    · show loc 33 = μ (CB + 13)
      exact hA 13 (by norm_num)
    · show loc 82 = ((MODT + wR * q : ℕ) : ℤ)
      exact h82
  · have e : sr2h2wMdl j = 83 := by
      unfold sr2h2wMdl; rw [List.getD_eq_default _ _ (by simp; omega)]
    rw [e, h83]
    unfold sr2h2wMDv
    rw [List.getD_eq_default _ _ (by simp; omega)]

theorem Ends.assoc' {lim : Limits} {P : Program} {d : ℕ} {σ : State} {T : ℕ} {s₁ s₂ s₃ : Stmt}
    {Q : State → Prop} (h : Ends lim P d ((s₁ ;; s₂) ;; s₃) σ T Q) :
    Ends lim P d (s₁ ;; (s₂ ;; s₃)) σ T Q := by
  obtain ⟨σ', c, he, hc, hq⟩ := h
  cases he with
  | seq he12 he3 =>
    cases he12 with
    | seq he1 he2 => exact ⟨σ', _, .seq he1 (.seq he2 he3), by omega, hq⟩

section M

variable {lim : Limits} {E : Sr2PlanEnv} {nPools : ℕ} {G : Sr2hp2Geo E nPools} {pc : Fin G.nPc}
  {μ : ℕ → ℤ} {CB DENSE DON MODT SCR POOL_IN PT FREE DESC : ℕ} {a : Sr2h2rTabAd}

/-- **The last block**: addresses, descriptor, return value. -/
theorem sr2h2wM_stageC {Prog : Program} {d : ℕ}
    (X : Sr2h2wCx lim G pc μ CB DENSE DON MODT SCR POOL_IN PT FREE DESC a)
    {loc : ℕ → ℤ} {μ4 : ℕ → ℤ}
    (L : Sr2h2wMLF loc μ CB PT FREE DESC (G.pcs pc).rows.length (G.pcs pc).cols.length
      (G.pcs pc).slab.length E.x.n)
    {g lO : ℤ} (h65 : loc 65 = ((sr2h2wMRows G pc μ a DON).length : ℤ))
    (h66 : loc 66 = g) (h67 : loc 67 = lO) {T : ℕ} (hT : 1200 ≤ T) :
    Ends lim Prog d sr2h2wMPostC ⟨loc, μ4⟩ T fun σ =>
      σ.loc 0 = ((sr2h2wEdEnd (sr2h2wMRows G pc μ a DON).length (sr2h2wMREC G pc FREE)
        (G.pcs pc).rows.length (G.pcs pc).cols.length : ℕ) : ℤ) ∧
      (∀ j < srRootDebitFixedDescStride, σ.mem (DESC + j) =
        (sr2h2wMDv μ CB PT MODT FREE (sr2h2wMREC G pc FREE) (G.pcs pc).rows.length
          (G.pcs pc).cols.length (G.pcs pc).slab.length E.x.n (sr2h2wMRows G pc μ a DON).length
          (G.pcs pc).wRed (2 ^ E.w) (sr2h2wMLO G pc FREE) (sr2h2wMLV G pc FREE) g lO).getD j 0) ∧
      ∀ x, (x < DESC ∨ DESC + srRootDebitFixedDescStride ≤ x) → σ.mem x = μ4 x := by
  obtain ⟨v40, v41, v42, v20, -, -, -, -, -, -, v2⟩ := L.vals X
  have hsz := X.sz_ge
  have hsz2 := sr2h2wM_sz_eq G pc a
  have hREC := sr2h2wMREC_eq G pc FREE
  have hLV := sr2h2wMLV_eq G pc FREE
  have hLO := sr2h2wMLO_eq G pc FREE
  have hm := sr2h2wM_m_le X
  have hfree := X.hfree
  have hscr := X.hscr
  have hdesc := X.hdesc
  have hmodt := X.hmodt
  have hC := X.ctx
  have hw := hC.hwords
  have hwR := (G.pcs pc).hwRed
  have hq : loc 21 = ((2 ^ E.w : ℕ) : ℤ) := by rw [(L.h1 1 (by omega)).1]; exact hw.2.1
  have h27 : loc 27 = MODT := by rw [(L.h1 7 (by omega)).1]; exact hw.2.2.2.2.2.2.2.1
  have h47 : loc 47 = ((G.pcs pc).wRed : ℤ) := by rw [(L.h1 7 (by omega)).2]; exact X.tab.hwRed
  have hmod : MODT + (G.pcs pc).wRed * 2 ^ E.w ≤ lim.space := by
    have := Nat.mul_le_mul (show (G.pcs pc).wRed ≤ E.w + 1 by omega) (le_refl (2 ^ E.w))
    omega
  have hst : srRootDebitFixedDescStride = 96 := rfl
  have hRun := sr2h2wMPostC_runs (lim := lim) (loc := loc) (μ := μ4) (F := FREE) (DESC := DESC)
    (R := (G.pcs pc).rows.length) (J := (G.pcs pc).cols.length) (I := (G.pcs pc).slab.length)
    (n := E.x.n) (q := 2 ^ E.w) (MODT := MODT) (wR := (G.pcs pc).wRed)
    (m := (sr2h2wMRows G pc μ a DON).length) (REC := sr2h2wMREC G pc FREE)
    X.hStd.space_le X.hStd.const_le (by rw [L.h0 2 (by omega)]; rfl)
    (by rw [L.h0 3 (by omega)]; rfl) v20 hq h27 h47 v40 v41 v42 L.h59 L.h60 L.h64 h65
    (by unfold sr2h2wMREC; omega) (by omega) hmod (by omega)
  refine Ends.block (hRun.mono ?_) (sr2h2wMPostC_cost.trans hT)
  rintro σ ⟨r0, hdsc, hfr, l70, l71, l72, l73, l74, l75, l76, l77, l78, l79, l80, l81, l82, l83, hrest⟩
  refine ⟨?_, fun j hj => ?_, hfr⟩
  · rw [r0]; rfl
  · rw [hdsc j hj]
    have hr : ∀ t, t ≠ 0 → (t < 70 ∨ 83 < t) → σ.loc t = loc t := hrest
    have hL66 : loc 66 = g := h66
    refine sr2h2wMDv_eq (loc := σ.loc) (fun i hi => ?_) (fun i hi => ?_) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      l70 l71 l72 l73 l74 l75 l77 l78 l79 l80 l81 l82 l83 j hj
    · rw [hr (20 + i) (by omega) (by omega)]; exact (L.h1 i hi).1
    · rw [hr (40 + i) (by omega) (by omega)]; exact (L.h1 i hi).2
    · rw [hr 2 (by omega) (by omega), L.h0 2 (by omega)]; rfl
    · rw [hr 40 (by omega) (by omega)]; exact v40
    · rw [hr 41 (by omega) (by omega)]; exact v41
    · rw [hr 42 (by omega) (by omega)]; exact v42
    · rw [hr 61 (by omega) (by omega)]; exact L.h61
    · rw [hr 63 (by omega) (by omega)]; exact L.h63
    · rw [hr 65 (by omega) (by omega)]; exact h65
    · rw [hr 66 (by omega) (by omega)]; exact h66
    · rw [hr 67 (by omega) (by omega)]; exact h67

theorem sr2h2wMREC_def (G : Sr2hp2Geo E nPools) (pc : Fin G.nPc) (F : ℕ) :
    sr2h2wMREC G pc F = F + (G.pcs pc).rows.length + 2 * (G.pcs pc).slab.length +
      (G.pcs pc).cols.length + E.x.n + 2 * ((G.pcs pc).cols.length * (G.pcs pc).slab.length) +
      2 * ((G.pcs pc).rows.length * (G.pcs pc).slab.length) + 1 := rfl

/-- **What the body leaves** (the memories after the record loop, the E side, the L side and
the maps; the descriptor). -/
def Sr2h2wMPost (G : Sr2hp2Geo E nPools) (pc : Fin G.nPc) (μ : ℕ → ℤ) (a : Sr2h2rTabAd)
    (DON CB PT MODT FREE DESC DENSE : ℕ) (r : ℤ) (μ' : ℕ → ℤ) : Prop :=
  ∃ (μ1 μe μl μm : ℕ → ℤ) (g lO : ℤ),
    r = ((sr2h2wEdEnd (sr2h2wMRows G pc μ a DON).length (sr2h2wMREC G pc FREE)
      (G.pcs pc).rows.length (G.pcs pc).cols.length : ℕ) : ℤ) ∧
    Seg μ1 (sr2h2wMREC G pc FREE) (sr2h2wMRows G pc μ a DON).flatten ∧
    (∀ x, (x < sr2h2wMREC G pc FREE ∨
      sr2h2wMREC G pc FREE + 8 * (sr2h2wMRows G pc μ a DON).length ≤ x) → μ1 x = μ x) ∧
    Sr2h2wEdOut μ1 μe (sr2h2wMRows G pc μ a DON).length (sr2h2wMREC G pc FREE)
      (G.pcs pc).rows.length (G.pcs pc).cols.length E.w (sr2h2wMRows G pc μ a DON) g ∧
    Sr2h2wMLoOut μe μl (G.pcs pc).rows.length (G.pcs pc).slab.length E.x.n DENSE
      (sr2h2wMLO G pc FREE) (sr2h2wMLV G pc FREE) (sr2h2wVr G pc)
      (sr2h2wMpLf (G.pcs pc).slab) lO ∧
    Sr2h2wMpOut μl μm (G.pcs pc).rows.length (G.pcs pc).slab.length (G.pcs pc).cols.length
      E.x.n a.ROWV a.SLAB a.COLS E.csr.T_TAB E.T_MASKED FREE (sr2h2wMpLf (G.pcs pc).slab)
      (sr2h2wMpLf (G.pcs pc).cols) 0 ∧
    (∀ x, (x < DESC ∨ DESC + srRootDebitFixedDescStride ≤ x) → μ' x = μm x) ∧
    ∀ j < srRootDebitFixedDescStride, μ' (DESC + j) =
      (sr2h2wMDv μ CB PT MODT FREE (sr2h2wMREC G pc FREE) (G.pcs pc).rows.length
        (G.pcs pc).cols.length (G.pcs pc).slab.length E.x.n (sr2h2wMRows G pc μ a DON).length
        (G.pcs pc).wRed (2 ^ E.w) (sr2h2wMLO G pc FREE) (sr2h2wMLV G pc FREE) g lO).getD j 0

/-- The time of the whole body. -/
def sr2h2wMT (R I J n nInc m : ℕ) : ℕ :=
  (500 + sr2h2wRecT R nInc) + (sr2h2wEdT m R J + 10) + (sr2h2wLoT R I + 10) +
    (sr2h2wMpT R I J n + 20) + 1200

set_option maxHeartbeats 8000000 in
/-- **The whole body.** -/
theorem sr2h2wM_ends {Prog : Program} {o d : ℕ} (hP : sr2hbAt Prog o (sr2h2wMCode o))
    (hd : d + 4 ≤ lim.depth) {N0 kT : ℕ} {planNeed : List ℕ → Need}
    (hE : Sr2PlanEnv.Ok N0 kT planNeed E)
    (X : Sr2h2wCx lim G pc μ CB DENSE DON MODT SCR POOL_IN PT FREE DESC a) {T : ℕ}
    (hT : sr2h2wMT (G.pcs pc).rows.length (G.pcs pc).slab.length (G.pcs pc).cols.length E.x.n
      (a.incOff (G.pcs pc).rows.length) (sr2h2wMRows G pc μ a DON).length ≤ T) :
    Ends lim Prog d (sr2h2wMBody o) ⟨frame [(CB : ℤ), (PT : ℤ), (FREE : ℤ), (DESC : ℤ)], μ⟩ T
      fun σ => Sr2h2wMPost G pc μ a DON CB PT MODT FREE DESC DENSE (σ.loc 0) σ.mem := by
  have hp1 : Prog[o + 1]? = some sr2h2wRecBody := hP 1 (by simp [sr2h2wMCode])
  have hsz := X.sz_ge
  have hsz2 := sr2h2wM_sz_eq G pc a
  have hREC := sr2h2wMREC_def G pc FREE
  have hLV := sr2h2wMLV_eq G pc FREE
  have hLO := sr2h2wMLO_eq G pc FREE
  have hm := sr2h2wM_m_le X
  have hfree := X.hfree
  have hscr := X.hscr
  unfold sr2h2wMT at hT
  unfold sr2h2wMBody
  refine Ends.assoc' (Ends.next (500 + sr2h2wRecT (G.pcs pc).rows.length
    (a.incOff (G.pcs pc).rows.length)) ((sr2h2wM_stage1 hp1 hd X).mono le_rfl ?_) (by omega))
  rintro ⟨loc1, μ1⟩ ⟨L1, h65, hseg, hfr1⟩
  simp only at L1 h65 hseg hfr1
  replace hfr1 : ∀ x, (x < sr2h2wMREC G pc FREE ∨
      sr2h2wMREC G pc FREE + 8 * (sr2h2wMRows G pc μ a DON).length ≤ x) → μ1 x = μ x := hfr1
  have hag1 : ∀ x, (x < FREE ∨ FREE + sr2h2wSz G pc a ≤ x) → μ1 x = μ x := fun x hx =>
    hfr1 x (by rcases hx with hx | hx <;> [left; right] <;> omega)
  refine Ends.next (sr2h2wEdT (sr2h2wMRows G pc μ a DON).length (G.pcs pc).rows.length
    (G.pcs pc).cols.length + 10) ((sr2h2wM_stageEd hP hd X L1 h65 hseg hag1 le_rfl).mono le_rfl ?_)
    (by omega)
  rintro ⟨loc2, μ2⟩ ⟨g, hl2, hed⟩
  simp only at hl2 hed
  subst hl2
  have L2 := L1.upd (x := 66) (by omega) g
  have hag2 : ∀ x, (x < FREE ∨ FREE + sr2h2wSz G pc a ≤ x) → μ2 x = μ x := fun x hx =>
    (hed.hfr x (by unfold sr2h2wEdEnd; rcases hx with hx | hx <;> [left; right] <;> omega)).trans
      (hag1 x hx)
  refine Ends.next (sr2h2wLoT (G.pcs pc).rows.length (G.pcs pc).slab.length + 10)
    ((sr2h2wM_stageLo hP hd X L2 hag2 le_rfl).mono le_rfl ?_) (by omega)
  rintro ⟨loc3, μ3⟩ ⟨lO, hl3, hlo⟩
  simp only at hl3 hlo
  subst hl3
  have L3 := L2.upd (x := 67) (by omega) lO
  have hC := sr2h2w_loC_le μ2 (G.pcs pc).slab.length E.x.n DENSE (sr2h2wVr G pc)
    (sr2h2wMpLf (G.pcs pc).slab) ((G.pcs pc).rows.length * (G.pcs pc).slab.length)
  have hag3 : ∀ x, (x < FREE ∨ FREE + sr2h2wSz G pc a ≤ x) → μ3 x = μ x := fun x hx =>
    (hlo.hfr x (by rcases hx with hx | hx <;> [left; right] <;> omega)
      (by rcases hx with hx | hx <;> [left; right] <;> omega)).trans (hag2 x hx)
  refine Ends.next (sr2h2wMpT (G.pcs pc).rows.length (G.pcs pc).slab.length
    (G.pcs pc).cols.length E.x.n + 20)
    ((sr2h2wM_stageMp hP hd hE X L3 hag3 le_rfl).mono le_rfl ?_) (by omega)
  rintro ⟨loc4, μ4⟩ ⟨r4, hl4, hmp⟩
  simp only at hl4 hmp
  obtain rfl : r4 = 0 := hmp.hr
  subst hl4
  have L4 := L3.upd (x := 68) (by omega) 0
  have u : ∀ x, x ≠ 66 → x ≠ 67 → x ≠ 68 → Function.update (Function.update (Function.update
      loc1 66 g) 67 lO) 68 0 x = loc1 x := fun x h1 h2 h3 => by
    rw [Function.update_of_ne h3, Function.update_of_ne h2, Function.update_of_ne h1]
  refine (sr2h2wM_stageC (Prog := Prog) (d := d) X L4 (g := g) (lO := lO)
    (by rw [u 65 (by omega) (by omega) (by omega)]; exact h65)
    (by rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_self])
    (by rw [Function.update_of_ne (by omega), Function.update_self]) (T := _) ?_).mono le_rfl ?_
  · omega
  · rintro σ ⟨r0, hdsc, hfr⟩
    exact ⟨μ1, μ2, μ3, μ4, g, lO, r0, hseg, hfr1, hed, hlo, hmp, hfr, hdsc⟩

end M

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
# Hub planner, piece materializer: `Meets` and the glue (`ModSr2Hub2PlanWMainG`)

Prefix `sr2h2wM`. `sr2h2wM_meets`: `Meets` of the main body with `Sr2h2wMPost` and the time `sr2h2rPcT`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

section G

variable {lim : Limits} {E : Sr2PlanEnv} {nPools : ℕ} {G : Sr2hp2Geo E nPools} {pc : Fin G.nPc}
  {μ : ℕ → ℤ} {CB DENSE DON MODT SCR POOL_IN PT FREE DESC : ℕ} {a : Sr2h2rTabAd}

theorem sr2h2wM_time (R I J n N m : ℕ) (hm : m ≤ N) :
    sr2h2wMT R I J n N m ≤ sr2h2rPcT N R J I n := by
  have h1 : (m + 1) * (Nat.log 2 m + 1) ≤ (N + 1) * (Nat.log 2 N + 2) :=
    Nat.mul_le_mul (by omega) (by have := Nat.log_mono_right (b := 2) hm; omega)
  unfold sr2h2wMT sr2h2rPcT sr2h2wRecT sr2h2wEdT sr2h2wLoT sr2h2wMpT
  nlinarith [h1]

/-- **`Meets` of the main body.** -/
theorem sr2h2wM_meets {Prog : Program} {o d : ℕ} (hP : sr2hbAt Prog o (sr2h2wMCode o))
    (hd : d + 4 ≤ lim.depth) {N0 kT : ℕ} {planNeed : List ℕ → Need}
    (hE : Sr2PlanEnv.Ok N0 kT planNeed E)
    (X : Sr2h2wCx lim G pc μ CB DENSE DON MODT SCR POOL_IN PT FREE DESC a) :
    Meets lim Prog o d [(CB : ℤ), (PT : ℤ), (FREE : ℤ), (DESC : ℤ)] μ
      (sr2h2rPcT (a.incOff (G.pcs pc).rows.length) (G.pcs pc).rows.length
        (G.pcs pc).cols.length (G.pcs pc).slab.length E.x.n)
      fun r μ' => Sr2h2wMPost G pc μ a DON CB PT MODT FREE DESC DENSE r μ' :=
  Meets.of_body (by
    have h := hP 0 (by simp [sr2h2wMCode])
    rw [Nat.add_zero] at h
    exact h)
    (sr2h2wM_ends hP hd hE X (sr2h2wM_time _ _ _ _ _ _ (sr2h2wM_m_le X)))

end G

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


namespace APSPResearch.Modular.SharedRows

open Light

set_option maxHeartbeats 4000000 in
theorem sr2h2qcbd_meets {lim : Limits} {P : Program} {p iLay iMass iSel d : ℕ}
    (hp : P[p]? = some (sr2h2qcbdBody iLay iMass iSel)) {μ : ℕ → ℤ}
    {TC nPools POOL_IN BASE RA n Lo nSub SUB LAY MT FR nd rad T1 T2 T3 : ℕ}
    (QL QM : (ℕ → ℤ) → Prop) (R3 : (ℕ → ℤ) → (ℕ → ℤ) → Prop)
    (hTC : μ (TC + 7) = n) (hLo : μ (TC + 16) = Lo) (hnS : μ (BASE + 5) = nSub)
    (hSUB : μ (BASE + 6) = SUB) (hLAY : LAY = RA + 1) (hMT : LAY + 18 ≤ MT) (hFR : MT ≤ FR)
    (hSp : FR + nd ≤ lim.space) (hSw : (lim.space : ℤ) ≤ lim.word)
    (hLaddr : TC + 7 < lim.space ∧ TC + 16 < lim.space ∧ BASE + 6 < lim.space)
    (hLay : Meets lim P iLay (d + 1) [(n : ℤ), nSub, LAY] μ T1
      fun r μ1 => r = (MT : ℤ) ∧ QL μ1 ∧ ∀ a < LAY, μ1 a = μ a)
    (hMass : ∀ μ1 : ℕ → ℤ, QL μ1 → (∀ a < LAY, μ1 a = μ a) →
      Meets lim P iMass (d + 1) [(n : ℤ), nSub, n, n, Lo, SUB, LAY, MT] μ1 T2
        fun r μ2 => r = (FR : ℤ) ∧ QM μ2 ∧ ∀ a < MT, μ2 a = μ1 a)
    (hrec : ∀ μ1 : ℕ → ℤ, QL μ1 → μ1 (LAY + 16) = nd ∧ μ1 (LAY + 17) = rad)
    (hQL : ∀ μ1 μ2 : ℕ → ℤ, QL μ1 → (∀ a, LAY ≤ a → a < MT → μ2 a = μ1 a) → QL μ2)
    (hQM : ∀ μ1 μ2 : ℕ → ℤ, QM μ1 → (∀ a, MT ≤ a → a < FR → μ2 a = μ1 a) → QM μ2)
    (hSel : ∀ μ3 : ℕ → ℤ, (∀ a < RA, μ3 a = μ a) → QL μ3 → QM μ3 → μ3 RA = FR →
      Meets lim P iSel (d + 1)
        (List.replicate 14 0 ++ [(nd : ℤ), rad, FR, ((FR + nd : ℕ) : ℤ), LAY, MT]) μ3 T3
        fun _ μ' => R3 μ3 μ')
    (hd : d < lim.depth) :
    Meets lim P p d [(TC : ℤ), nPools, POOL_IN, BASE, RA] μ (T1 + T2 + T3 + 100)
      fun r μ' => r = ((FR + nd : ℕ) : ℤ) ∧ ∃ μ3 : ℕ → ℤ, (∀ a < RA, μ3 a = μ a) ∧ QL μ3 ∧
        QM μ3 ∧ μ3 RA = FR ∧ R3 μ3 μ' := by
  refine Meets.of_body hp ?_
  unfold sr2h2qcbdBody
  set A : List ℤ := [(TC : ℤ), nPools, POOL_IN, BASE, RA] with hA
  have f0 : frame A 0 = TC := rfl
  have f3 : frame A 3 = BASE := rfl
  have f4 : frame A 4 = RA := rfl
  generalize frame A = loc0 at f0 f3 f4 ⊢
  have hsw : (0 : ℤ) ≤ lim.word := by omega
  obtain ⟨hA7, hA16, hA6⟩ := hLaddr
  have hμ5 : μ ((TC : ℤ) + 7).toNat = n := by
    rw [show ((TC : ℤ) + 7).toNat = TC + 7 by omega]; exact hTC
  have hμ6 : μ ((TC : ℤ) + 16).toNat = Lo := by
    rw [show ((TC : ℤ) + 16).toNat = TC + 16 by omega]; exact hLo
  have hμ7 : μ ((BASE : ℤ) + 5).toNat = nSub := by
    rw [show ((BASE : ℤ) + 5).toNat = BASE + 5 by omega]; exact hnS
  have hμ8 : μ ((BASE : ℤ) + 6).toNat = SUB := by
    rw [show ((BASE : ℤ) + 6).toNat = BASE + 6 by omega]; exact hSUB
  -- the state after the five sets
  have key : ∀ L : ℕ → ℤ, L 0 = TC → L 3 = BASE → L 4 = RA → L 5 = n → L 6 = Lo → L 7 = nSub →
      L 8 = SUB → L 9 = LAY →
      Ends lim P d (.call iLay [v 5, v 7, v 9] 10 ;;
        .call iMass [v 5, v 7, v 5, v 5, v 6, v 8, v 9, v 10] 11 ;;
        .set 12 (M (v 9 +' k 16)) ;; .set 13 (M (v 9 +' k 17)) ;; .store (v 4) (v 11) ;;
        .set 14 (v 11 +' v 12) ;;
        .call iSel (sr2h2qcbdZeros ++ [v 12, v 13, v 11, v 14, v 9, v 10]) 15 ;;
        .set 0 (v 14)) ⟨L, μ⟩ (T1 + T2 + T3 + 60)
        (fun σ => σ.loc 0 = ((FR + nd : ℕ) : ℤ) ∧ ∃ μ3 : ℕ → ℤ, (∀ a < RA, μ3 a = μ a) ∧ QL μ3 ∧
          QM μ3 ∧ μ3 RA = FR ∧ R3 μ3 σ.mem) := by
    intro L h0 h3 h4 h5 h6 h7 h8 h9
    refine Ends.callThen hLay (fun r μ1 ⟨hr, hql, hag1⟩ => ?_)
      ⟨fun e he => by simp at he; rcases he with rfl | rfl | rfl <;> trivial,
        by simp [Expr.val, h5, h7, h9]⟩ hd (by simp [Expr.cost] <;> omega)
    subst hr
    refine Ends.callThen (hMass μ1 hql hag1) (fun r μ2 ⟨hr, hqm, hag2⟩ => ?_)
      ⟨fun e he => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> trivial,
        by simp [Expr.val, Function.update_apply, h5, h6, h7, h8, h9]⟩ hd
      (by simp [Expr.cost] <;> omega)
    subst hr
    have hql2 : QL μ2 := hQL μ1 μ2 hql fun a _ h => hag2 a h
    obtain ⟨hnd, hrad⟩ := hrec μ2 hql2
    have hdat : ∀ L1 : ℕ → ℤ, L1 4 = RA → L1 9 = LAY → L1 10 = MT → L1 11 = FR →
        Ends lim P d (.set 12 (M (v 9 +' k 16)) ;; .set 13 (M (v 9 +' k 17)) ;;
          .store (v 4) (v 11) ;; .set 14 (v 11 +' v 12) ;;
          .call iSel (sr2h2qcbdZeros ++ [v 12, v 13, v 11, v 14, v 9, v 10]) 15 ;;
          .set 0 (v 14)) ⟨L1, μ2⟩ (T3 + 45)
          (fun σ => σ.loc 0 = ((FR + nd : ℕ) : ℤ) ∧ ∃ μ3 : ℕ → ℤ, (∀ a < RA, μ3 a = μ a) ∧
            QL μ3 ∧ QM μ3 ∧ μ3 RA = FR ∧ R3 μ3 σ.mem) := by
      intro L1 g4 g9 g10 g11
      have e16 : μ2 (L1 9 + 16).toNat = nd := by
        rw [g9, show ((LAY : ℤ) + 16).toNat = LAY + 16 by omega]; exact_mod_cast hnd
      have e16b : μ2 ((LAY : ℤ) + 16).toNat = nd := by
        rw [show ((LAY : ℤ) + 16).toNat = LAY + 16 by omega]; exact_mod_cast hnd
      have e17b : μ2 ((LAY : ℤ) + 17).toNat = rad := by
        rw [show ((LAY : ℤ) + 17).toNat = LAY + 17 by omega]; exact_mod_cast hrad
      have e17 : μ2 (L1 9 + 17).toNat = rad := by
        rw [g9, show ((LAY : ℤ) + 17).toNat = LAY + 17 by omega]; exact_mod_cast hrad
      refine Ends.setThen ?_ (by simp [Expr.Safe, Expr.val, Op.eval, Limits.Addr, g9, abs_le]; omega)
        (by simp [Expr.cost])
      refine Ends.setThen ?_ (by simp [Expr.Safe, Expr.val, Op.eval, Limits.Addr, g9, abs_le]; omega)
        (by simp [Expr.cost])
      refine Ends.storeThen ?_ ⟨by simp [Expr.Safe], by simp [Expr.Safe], by
        simp [Expr.val, Limits.Addr, Function.update_apply, g4]; omega⟩ (by simp [Expr.cost])
      refine Ends.setThen ?_ (by
        simp [Expr.Safe, Expr.val, Op.eval, Function.update_apply, g11, e16, e17, abs_le]; omega)
        (by simp [Expr.cost])
      have ev : ∀ (L m : ℕ → ℤ) (j : ℕ) (z : ℤ), L j = z → (v j).val ⟨L, m⟩ = z :=
        fun _ _ _ _ h => h
      rw [ev _ _ 4 (RA : ℤ) (by simp [Function.update_apply, g4]),
        ev _ _ 11 (FR : ℤ) (by simp [Function.update_apply, g11]), Int.toNat_natCast]
      have hz : (sr2h2qcbdZeros.map Expr.cost).sum = 14 := by
        simp [sr2h2qcbdZeros, Expr.cost, List.sum_replicate]
      have hM3 : ∀ a < RA, Function.update μ2 RA (FR : ℤ) a = μ a := fun a ha => by
        rw [Function.update_of_ne (by omega), hag2 a (by omega), hag1 a (by omega)]
      have hq3 : QL (Function.update μ2 RA (FR : ℤ)) := hQL μ2 _ hql2 fun a h1 h2 =>
        Function.update_of_ne (by omega) _ _
      have hqm3 : QM (Function.update μ2 RA (FR : ℤ)) := hQM μ2 _ hqm fun a h1 h2 =>
        Function.update_of_ne (by omega) _ _
      have hsel := hSel _ hM3 hq3 hqm3 (by simp)
      refine Ends.callThen hsel (fun r μ' hR => ?_) ⟨fun e he => ?_, ?_⟩ hd
        (by simp [Expr.cost, hz] <;> omega)
      · refine Ends.setLast ?_ (by simp [Expr.Safe]) (by simp [Expr.cost, hz] <;> omega)
        refine ⟨by simp [Function.update_apply, Expr.val, Op.eval, g11, e16, e17], _, hM3, hq3, hqm3, by simp, hR⟩
      · rcases List.mem_append.1 he with he | he
        · obtain ⟨-, rfl⟩ := List.mem_replicate.1 he
          simp [Expr.Safe]; omega
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> trivial
      · simp [sr2h2qcbdZeros, Expr.val, Op.eval, Function.update_apply, g9, g10, g11, e16, e17, e16b, e17b]
    refine (hdat _ ?_ ?_ ?_ ?_).mono (by simp [Expr.cost] <;> omega) fun _ h => h
    all_goals simp [Function.update_apply, h4, h9]
  refine Ends.setThen ?_ (by simp [Expr.Safe, Expr.val, Op.eval, Limits.Addr, f0, abs_le]; omega)
    (by simp [Expr.cost])
  refine Ends.setThen ?_ (by simp [Expr.Safe, Expr.val, Op.eval, Limits.Addr, f0, abs_le]; omega)
    (by simp [Expr.cost])
  refine Ends.setThen ?_ (by simp [Expr.Safe, Expr.val, Op.eval, Limits.Addr, f0, f3, abs_le]; omega)
    (by simp [Expr.cost])
  refine Ends.setThen ?_ (by simp [Expr.Safe, Expr.val, Op.eval, Limits.Addr, f0, f3, abs_le]; omega)
    (by simp [Expr.cost])
  refine Ends.setThen ?_ (by simp [Expr.Safe, Expr.val, Op.eval, f4, abs_le]; omega)
    (by simp [Expr.cost])
  refine (key _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_).mono (by simp [Expr.cost] <;> omega) fun _ h => h
  all_goals simp [Function.update_apply, f0, f3, f4, Expr.val, Op.eval, hμ5, hμ6, hμ7, hμ8, hLAY]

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
# Hub planner core, stage B top: the estimator adapter (`ModSr2Hub2PlanQCoreBTopSel`)

Prefix `sr2h2qcbd`. `sr2h2qcbd_adapter`: the adapter `sr2h2qcbdAdapter iPe` turns the potential
procedure's contract (`Sr2h2qcBPreSpec`) into the callee contract of the greedy loop.
-/

namespace APSPResearch.Modular.SharedRows

open Light

theorem sr2h2qcbd_adapter {lim : Limits} {P : Program} {iAd iPe dp C k : ℕ} {need : List ℕ → Need}
    {M : ℕ} (hAd : P[iAd]? = some (sr2h2qcbdAdapter iPe))
    (hPe : Sr2h2qcBPreSpec M P iPe C k need fun n _ _ _ _ _ inst π pre =>
      sr2h2qcBPeV M n inst π pre)
    (hdp : dp + 1 < lim.depth) (hw : (1 : ℤ) ≤ lim.word)
    {n : ℕ} {numR numI numJ w nP : ℕ} (inst : SrListInst numR numI numJ w)
    (π : Fin numJ → Fin nP) (pre : List ℕ) (μ : ℕ → ℤ) (FR LAY MT SC : ℕ) (hn : 0 < n)
    (hlen : pre.length ≤ sr2lagND (sr2hrdLay M n))
    (hlt : ∀ x ∈ pre, x < sr2lagRad (sr2hrdLay M n))
    (hdig : Sr2lcDigitsAt μ FR pre) (hfr : FR + pre.length ≤ SC)
    (hrec : Seg μ LAY (sr2h2qcBRec M n nP)) (hrl : LAY + (sr2h2qcBRec M n nP).length ≤ SC)
    (hmt : Seg μ MT (sr2lakqMass (sr2hrdLay M n) inst π))
    (hml : MT + (sr2lakqMass (sr2hrdLay M n) inst π).length ≤ SC)
    (hN : (need [n, nP, numR, numI, numJ, 2 ^ w]).Ok lim SC (dp + 2)) :
    Meets lim P iAd (dp + 1)
      (List.replicate 14 0 ++ [(pre.length : ℤ), (FR : ℤ), (SC : ℤ), (LAY : ℤ), (MT : ℤ)]) μ
      (C * (sr2lagNTb (sr2hrdLay M n) + 1) * (Nat.log2 n + 1) ^ k + 20)
      fun r μ' => r = (sr2h2qcBPeV M n inst π pre : ℤ) ∧ ∀ a < SC, μ' a = μ a := by
  refine Meets.of_body hAd ?_
  unfold sr2h2qcbdAdapter
  have hP := hPe lim (dp + 2) n inst π pre μ FR LAY MT SC hn hlen hlt hdig hfr hrec hrl hmt hml hN
  set A : List ℤ := List.replicate 14 0 ++ [(pre.length : ℤ), (FR : ℤ), (SC : ℤ), (LAY : ℤ),
    (MT : ℤ)] with hA
  have f14 : frame A 14 = pre.length := by simp [hA, frame]
  have f15 : frame A 15 = FR := by simp [hA, frame]
  have f16 : frame A 16 = SC := by simp [hA, frame]
  have f17 : frame A 17 = LAY := by simp [hA, frame]
  have f18 : frame A 18 = MT := by simp [hA, frame]
  generalize frame A = loc0 at f14 f15 f16 f17 f18 ⊢
  have hsafe : ∀ e ∈ [v 14, v 15, v 17, v 18, v 16], e.Safe lim ⟨loc0, μ⟩ := by
    intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl <;> trivial
  refine Ends.callThen hP (fun r μ' ⟨hr, hag⟩ => ?_) ⟨hsafe, by simp [Expr.val, f14, f15, f16, f17, f18]⟩
    (by omega) (by simp [Expr.cost] <;> omega)
  subst hr
  refine Ends.setLast ⟨by simp [Function.update_apply], hag⟩ (by simp [Expr.Safe]) (by simpa [Expr.cost] using (fun X : ℕ => (by omega : 2 ≤ X + 20 - (7 + X))) _)

set_option maxHeartbeats 2000000 in
/-- **The greedy loop** over the estimator `PeV`: digits `pre` of length `nd` with
`PeV pre ≤ PeV []`. -/
theorem sr2h2qcbd_sel {lim : Limits} {P : Program} {iSel iAd iPe dp C k : ℕ} {need : List ℕ → Need}
    {M : ℕ} (hSel : P[iSel]? = some (sr2lcmASelBody iAd 2))
    (hAd : P[iAd]? = some (sr2h2qcbdAdapter iPe))
    (hPe : Sr2h2qcBPreSpec M P iPe C k need fun n _ _ _ _ _ inst π pre =>
      sr2h2qcBPeV M n inst π pre)
    (hdp : dp + 1 < lim.depth) (hw : (1 : ℤ) ≤ lim.word) (hsw : (lim.space : ℤ) ≤ lim.word)
    {n : ℕ} {numR numI numJ w nP : ℕ} (inst : SrListInst numR numI numJ w)
    (π : Fin numJ → Fin nP) (μ0 : ℕ → ℤ) (FR LAY MT SC : ℕ) (hn : 0 < n)
    (hrad : ((sr2lagRad (sr2hrdLay M n) : ℕ) : ℤ) ≤ lim.word)
    (hstep : ∀ pre : List ℕ, pre.length < sr2lagND (sr2hrdLay M n) →
      (∀ x ∈ pre, x < sr2lagRad (sr2hrdLay M n)) →
      ∃ d < sr2lagRad (sr2hrdLay M n),
        sr2h2qcBPeV M n inst π (pre ++ [d]) ≤ sr2h2qcBPeV M n inst π pre)
    (hradpos : 0 < sr2lagRad (sr2hrdLay M n))
    (hfr : FR + sr2lagND (sr2hrdLay M n) = SC) (hsp : SC ≤ lim.space)
    (hrec : Seg μ0 LAY (sr2h2qcBRec M n nP)) (hrl : LAY + (sr2h2qcBRec M n nP).length ≤ MT)
    (hmt : Seg μ0 MT (sr2lakqMass (sr2hrdLay M n) inst π))
    (hml : MT + (sr2lakqMass (sr2hrdLay M n) inst π).length ≤ FR)
    (hN : (need [n, nP, numR, numI, numJ, 2 ^ w]).Ok lim SC (dp + 2)) :
    Meets lim P iSel dp
      (List.replicate 14 0 ++ [((sr2lagND (sr2hrdLay M n) : ℕ) : ℤ),
        ((sr2lagRad (sr2hrdLay M n) : ℕ) : ℤ), (FR : ℤ), (SC : ℤ), (LAY : ℤ), (MT : ℤ)]) μ0
      (sr2lcmASelSteps (sr2lagND (sr2hrdLay M n)) (sr2lagRad (sr2hrdLay M n))
        (C * (sr2lagNTb (sr2hrdLay M n) + 1) * (Nat.log2 n + 1) ^ k + 20) 2)
      fun _ μ' => ∃ pre : List ℕ, pre.length = sr2lagND (sr2hrdLay M n) ∧
        (∀ x ∈ pre, x < sr2lagRad (sr2hrdLay M n)) ∧
        sr2h2qcBPeV M n inst π pre ≤ sr2h2qcBPeV M n inst π [] ∧
        Sr2lcmAKeep μ0 FR (sr2lagND (sr2hrdLay M n)) SC μ' ∧ Sr2lcmADig μ' FR pre := by
  have HA : Sr2lcmAHyp lim P dp iAd 2 (List.replicate 14 0)
      [(LAY : ℤ), (MT : ℤ)] (sr2lagND (sr2hrdLay M n)) (sr2lagRad (sr2hrdLay M n)) FR SC
      (C * (sr2lagNTb (sr2hrdLay M n) + 1) * (Nat.log2 n + 1) ^ k + 20)
      (fun pre => sr2h2qcBPeV M n inst π pre) μ0 :=
    { hA0 := by simp
      hes := rfl
      rad_pos := fun _ => hradpos
      hFR := hfr.le
      hsp := hsp
      hsw := hsw
      hrad := hrad
      hone := hw
      hdp := by omega
      pe_call := fun μ' pre hkeep hlen hlt hdg => by
        have hm : ∀ a, a < FR → μ' a = μ0 a := fun a ha => hkeep a (by omega) (Or.inl ha)
        have := sr2h2qcbd_adapter hAd hPe (dp := dp) hdp hw inst π pre μ' FR LAY MT SC hn
          (by omega) hlt hdg (by omega)
          (fun i hi => by rw [hm _ (by omega)]; exact hrec i hi) (by omega)
          (fun i hi => by rw [hm _ (by omega)]; exact hmt i hi) (by omega) hN
        simpa using this
      step := hstep }
  exact sr2lcmASel_meets HA hSel |>.mono le_rfl fun _ μ' h => h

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
# Hub planner core, stage B top: record facts (`ModSr2Hub2PlanQCoreBTopRec`)

Prefix `sr2h2qcbd`. The header entries `ND`, `rad` of the root record, the record and mass
lengths, `1 ≤ nd`, `labS · labT ≤ NTb`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

theorem sr2h2qcbd_hdr_nd {M n nP LAY : ℕ} {μ : ℕ → ℤ} (h : Seg μ LAY (sr2h2qcBRec M n nP)) :
    μ (LAY + 16) = ((sr2lagND (sr2hrdLay M n) : ℕ) : ℤ) ∧
      μ (LAY + 17) = ((sr2lagRad (sr2hrdLay M n) : ℕ) : ℤ) := by
  have hs := sr2h2qcBm_seg_left h
  exact ⟨sr2lakqep_hdr hs (i := 16) (by norm_num), sr2lakqep_hdr hs (i := 17) (by norm_num)⟩

theorem sr2h2qcbd_rec_len (M n nP : ℕ) :
    (sr2h2qcBRec M n nP).length = 33 + 18 * sr2hplNB M n := by
  rw [sr2h2qcBm_rec_len, sr2lakrfl_lay_len]; show 28 + 18 * sr2hplNB M n + 5 = _; omega

theorem sr2h2qcbd_labST_le (lay : Sr2lakLay) : lay.labS * lay.labT ≤ sr2lagNTb lay := by
  unfold sr2lagNTb
  have h1 : 1 ≤ lay.labS * lay.labT := Nat.one_le_iff_ne_zero.2 (by
    have : 0 < lay.labS := by unfold Sr2lakLay.labS; positivity
    have : 0 < lay.labT := by unfold Sr2lakLay.labT; positivity
    positivity)
  have h2 : 1 ≤ 17 ^ lay.dX * 17 ^ lay.dZ := Nat.one_le_iff_ne_zero.2 (by positivity)
  calc lay.labS * lay.labT = lay.labS * lay.labT * 1 * 1 := by ring
    _ ≤ lay.labS * lay.labT * (lay.labS * lay.labT) * (17 ^ lay.dX * 17 ^ lay.dZ) := by
        gcongr <;> omega
    _ = _ := by ring

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Hub planner core, stage D1: the rate of the cP time `sr2lakptPTTP` (`ModSr2Hub2PlanQCoreDEdPtBX`)
-/

namespace APSPResearch.Modular.SharedRows

open Light

variable {M : ℕ}

/-- `17^(log17 2^P - log17 2^Q) ≤ 2^(5 + (P - Q))`. -/
theorem sr2h2qdptb_p17sp {P Q : ℕ} (hQP : Q ≤ P) :
    17 ^ (Nat.log 17 (2 ^ P) - Nat.log 17 (2 ^ Q)) ≤ 2 ^ (5 + (P - Q)) := by
  set nJ := Nat.log 17 (2 ^ P)
  set dX := Nat.log 17 (2 ^ Q)
  have h1 : 17 ^ nJ ≤ 2 ^ P := Nat.pow_log_le_self 17 (by positivity)
  have h2 : 2 ^ Q < 17 ^ (dX + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
  have h3 : dX ≤ nJ := Nat.log_mono_right (Nat.pow_le_pow_right two_pos hQP)
  have h4 : 17 ^ (nJ - dX) * 17 ^ dX = 17 ^ nJ := by rw [← pow_add]; congr 1; omega
  have h5 : 2 ^ P = 2 ^ Q * 2 ^ (P - Q) := by rw [← pow_add]; congr 1; omega
  have h6 : 2 ^ Q * 17 ^ (nJ - dX) < 17 * 17 ^ nJ := by
    calc 2 ^ Q * 17 ^ (nJ - dX) < 17 ^ (dX + 1) * 17 ^ (nJ - dX) :=
          Nat.mul_lt_mul_of_pos_right h2 (by positivity)
      _ = 17 * 17 ^ nJ := by rw [← h4]; ring
  have h7 : 2 ^ Q * 17 ^ (nJ - dX) < 2 ^ Q * (17 * 2 ^ (P - Q)) := by
    calc _ < 17 * 17 ^ nJ := h6
      _ ≤ 17 * 2 ^ P := Nat.mul_le_mul_left _ h1
      _ = _ := by rw [h5]; ring
  have h8 := lt_of_mul_lt_mul_left h7 (Nat.zero_le _)
  calc 17 ^ (nJ - dX) ≤ 17 * 2 ^ (P - Q) := h8.le
    _ ≤ 32 * 2 ^ (P - Q) := Nat.mul_le_mul_right _ (by norm_num)
    _ = 2 ^ (5 + (P - Q)) := by rw [pow_add]; norm_num

/-- The exponent of `labS · labT` per block. -/
noncomputable def sr2h2qdptbLE (M : ℕ) : ℕ :=
  sr2lakrW (sr2hrtBw M) srCert2Primary.aff.y + 5 +
    (sr2lakrW (sr2hrtBw M) srCert2Primary.aff.xf - sr2lakrW (sr2hrtBw M)
      (srCert2Primary.aff.k - srCert2Primary.aff.y - srCert2Primary.aff.t - srCert2Primary.aff.z)) +
    sr2lakrW (sr2hrtBw M) srCert2Primary.aff.t

theorem sr2h2qdptb_LE_le (hM : 10 ^ 98 ≤ M) : 100 * sr2h2qdptbLE M ≤ 2 * M := by
  unfold sr2h2qdptbLE
  have hy := sr2hrnn_W_le (sr2hrtBw M) (q := srCert2Primary.aff.y) (by norm_num [srCert2Primary])
  have ht := sr2hrnn_W_le (sr2hrtBw M) (q := srCert2Primary.aff.t) (by norm_num [srCert2Primary])
  have hx := sr2hrnn_W_le (sr2hrtBw M) (q := srCert2Primary.aff.xf) (by norm_num [srCert2Primary])
  have hmono : sr2lakrW (sr2hrtBw M) (srCert2Primary.aff.k - srCert2Primary.aff.y -
      srCert2Primary.aff.t - srCert2Primary.aff.z) ≤ sr2lakrW (sr2hrtBw M) srCert2Primary.aff.xf :=
    sr2hrnn_W_mono _ (by norm_num [srCert2Primary])
  have ha : ((sr2hrtBw M : ℚ)) * (srCert2Primary.aff.k - srCert2Primary.aff.y -
      srCert2Primary.aff.t - srCert2Primary.aff.z) <
      (sr2lakrW (sr2hrtBw M) (srCert2Primary.aff.k - srCert2Primary.aff.y -
      srCert2Primary.aff.t - srCert2Primary.aff.z) : ℚ) + 1 := Nat.lt_floor_add_one _
  have hbw : (sr2hrtBw M : ℚ) ≤ M := by exact_mod_cast sr2hrt_bw_le M
  have hM' : (10 ^ 98 : ℚ) ≤ M := by exact_mod_cast hM
  have hbw0 : (0 : ℚ) ≤ sr2hrtBw M := Nat.cast_nonneg _
  generalize sr2lakrW (sr2hrtBw M) (srCert2Primary.aff.k - srCert2Primary.aff.y -
      srCert2Primary.aff.t - srCert2Primary.aff.z) = Wa at *
  generalize sr2lakrW (sr2hrtBw M) srCert2Primary.aff.xf = Wx at *
  generalize sr2lakrW (sr2hrtBw M) srCert2Primary.aff.y = Wy at *
  generalize sr2lakrW (sr2hrtBw M) srCert2Primary.aff.t = Wt at *
  have hd : ((Wx - Wa : ℕ) : ℚ) = (Wx : ℚ) - Wa := Nat.cast_sub hmono
  norm_num [srCert2Primary] at hy ht hx ha
  have : (((100 * (Wy + 5 + (Wx - Wa) + Wt) : ℕ)) : ℚ) ≤ ((2 * M : ℕ) : ℚ) := by
    push_cast
    rw [hd]
    nlinarith
  exact_mod_cast this

theorem sr2h2qdptb_lab_le (n : ℕ) :
    (sr2hrdLay M n).labS * (sr2hrdLay M n).labT ≤ 2 ^ (sr2hplNB M n * sr2h2qdptbLE M) := by
  unfold Sr2lakLay.labS Sr2lakLay.labT Sr2lakLay.AP Sr2lakLay.SP Sr2lakLay.RL Sr2lakLay.TP
    Sr2lakLay.RT
  simp only [sr2h2qcBf_tot]
  set B := sr2hplNB M n
  have hap := sr2hrnn_aprl_le M
  have hTP : (sr2hrtTy M).tp ≤ sr2lakrW (sr2hrtBw M) srCert2Primary.aff.t :=
    sr2hrnn_W_mono _ (by norm_num [srCert2Primary])
  have hrt : (sr2hrtTy M).tp + (sr2hrtTy M).rt = sr2lakrW (sr2hrtBw M) srCert2Primary.aff.t := by
    show sr2lakrTp srCert2Primary.aff (sr2hrtBw M) + (sr2lakrW (sr2hrtBw M) srCert2Primary.aff.t -
      sr2lakrTp srCert2Primary.aff (sr2hrtBw M)) = _
    have : sr2lakrTp srCert2Primary.aff (sr2hrtBw M) ≤ sr2lakrW (sr2hrtBw M) srCert2Primary.aff.t :=
      hTP
    omega
  have hsp := sr2h2qdptb_p17sp (P := sr2lakrW (sr2hrtBw M) srCert2Primary.aff.xf)
    (Q := sr2lakrW (sr2hrtBw M) (srCert2Primary.aff.k - srCert2Primary.aff.y -
      srCert2Primary.aff.t - srCert2Primary.aff.z)) (sr2hrnn_W_mono _ (by norm_num [srCert2Primary]))
  have hsp' : 17 ^ (sr2hrtTy M).sp ≤ 2 ^ (5 + (sr2lakrW (sr2hrtBw M) srCert2Primary.aff.xf -
      sr2lakrW (sr2hrtBw M) (srCert2Primary.aff.k - srCert2Primary.aff.y -
      srCert2Primary.aff.t - srCert2Primary.aff.z))) := hsp
  calc 2 ^ (B * (sr2hrtTy M).ap) * 17 ^ (B * (sr2hrtTy M).sp) * 2 ^ (B * (sr2hrtTy M).rl) *
        (2 ^ (B * (sr2hrtTy M).tp) * 2 ^ (B * (sr2hrtTy M).rt))
      = 2 ^ (B * ((sr2hrtTy M).ap + (sr2hrtTy M).rl + ((sr2hrtTy M).tp + (sr2hrtTy M).rt))) *
        (17 ^ (sr2hrtTy M).sp) ^ B := by
        rw [← pow_mul 17]; simp only [mul_add, pow_add]; ring
    _ ≤ 2 ^ (B * (sr2lakrW (sr2hrtBw M) srCert2Primary.aff.y + sr2lakrW (sr2hrtBw M) srCert2Primary.aff.t)) *
        (2 ^ (5 + (sr2lakrW (sr2hrtBw M) srCert2Primary.aff.xf -
      sr2lakrW (sr2hrtBw M) (srCert2Primary.aff.k - srCert2Primary.aff.y -
      srCert2Primary.aff.t - srCert2Primary.aff.z)))) ^ B := by
        refine Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left _ ?_))
          (Nat.pow_le_pow_left hsp' _)
        omega
    _ = _ := by
        unfold sr2h2qdptbLE
        rw [← pow_mul, ← pow_add]; congr 1; ring

theorem sr2h2qdptb_ND_eq (n : ℕ) : sr2lagND (sr2hrdLay M n) =
    (sr2hrdLay M n).mF * (sr2hrdLay M n).dX + sr2hplNB M n * (sr2hrtTy M).rho * (sr2hrdLay M n).dIn +
      (sr2hrdLay M n).SP * (sr2hrdLay M n).dX + (sr2hrdLay M n).labS * (sr2hplNB M n * (1 + (sr2hrtTy M).nF)) +
      sr2hplNB M n * (2 ^ ((sr2hrtTy M).ap + (sr2hrtTy M).tp) * (1 + (sr2hrtTy M).nO)) := by
  unfold sr2lagND sr2lagOffOF sr2lagOffFF sr2lagOffT sr2lagOffP sr2lagFFW sr2lagFW sr2lagOFoff sr2lagOW
  simp [Sr2lakLay.off, Sr2lakLay.ty, sr2hplLay, Sr2lakLay.mF, Sr2lakLay.SP, Sr2lakLay.tot]

theorem sr2h2qdptb_rlab (hM : 10 ^ 98 ≤ M) :
    Sr2h2qdxB 3 fun n => (sr2hrdLay M n).labS * (sr2hrdLay M n).labT := by
  have h := sr2h2qdz_pow2 (M := M) (by omega) (a := sr2h2qdptbLE M) (q := 2)
    (by have := sr2h2qdptb_LE_le hM; omega) (by norm_num)
  exact sr2h2qdx_le h fun n _ => sr2h2qdptb_lab_le n

theorem sr2h2qdptb_rlabS (hM : 10 ^ 98 ≤ M) : Sr2h2qdxB 3 fun n => (sr2hrdLay M n).labS :=
  sr2h2qdx_le (sr2h2qdptb_rlab hM) fun n _ => sr2h2qcBf_labS_le M n

theorem sr2h2qdptb_rlabT (hM : 10 ^ 98 ≤ M) : Sr2h2qdxB 3 fun n => (sr2hrdLay M n).labT :=
  sr2h2qdx_le (sr2h2qdptb_rlab hM) fun n _ => sr2h2qcBf_labT_le M n

theorem sr2h2qdptb_rdIn (hM : 0 < M) : Sr2h2qdxB 0 fun n => (sr2hrdLay M n).dIn := by
  have := sr2h2qdptb_rdX hM; have := sr2h2qdptb_rdZ hM
  have h1 := sr2h2qdptb_rtot hM (·.ap); have h2 := sr2h2qdptb_rtot hM (·.sp)
  have h3 := sr2h2qdptb_rtot hM (·.rl); have h4 := sr2h2qdptb_rtot hM (·.tp)
  have h5 := sr2h2qdptb_rtot hM (·.rt)
  unfold Sr2lakLay.dIn Sr2lakLay.AP Sr2lakLay.SP Sr2lakLay.RL Sr2lakLay.TP Sr2lakLay.RT
  rtt

theorem sr2h2qdptb_rND (hM : 10 ^ 98 ≤ M) : Sr2h2qdxB 3 fun n => sr2lagND (sr2hrdLay M n) := by
  have hM0 : 0 < M := by omega
  have e1 := sr2h2qdptb_rmF hM0; have e2 := sr2h2qdptb_rdX hM0
  have e3 := sr2h2qdptb_rnB hM0; have e4 := sr2h2qdptb_rdIn hM0
  have e5 := sr2h2qdptb_rSP hM0; have e6 := sr2h2qdptb_rlabS hM
  have e7 : Sr2h2qdxB 0 fun n => sr2hplNB M n := sr2h2qdptb_rnB hM0
  have e8 : ∀ c : ℕ, Sr2h2qdxB 0 fun _ : ℕ => c := fun c => sr2h2qdx_const 0 c
  refine sr2h2qdx_le ?_ fun n _ => (sr2h2qdptb_ND_eq n).le
  have e9 : Sr2h2qdxB 0 fun n => (sr2hrdLay M n).RHO := sr2h2qdptb_rRHO hM0
  rtt

section Xc

variable (hM : 10 ^ 98 ≤ M)
include hM

theorem sr2h2qdptb_rP3dL : Sr2h2qdxB 0 fun n => sr2lakptP3dL (sr2hrdLay M n) := by
  have hM0 : 0 < M := by omega
  have h1 : Sr2h2qdxB 0 fun n => (sr2hrdLay M n).AP := sr2h2qdc_tot hM0 _
  have h2 : Sr2h2qdxB 0 fun n => (sr2hrdLay M n).SP := sr2h2qdc_tot hM0 _
  have h3 : Sr2h2qdxB 0 fun n => (sr2hrdLay M n).RL := sr2h2qdc_tot hM0 _
  have h4 : Sr2h2qdxB 0 fun n => (sr2hrdLay M n).TP := sr2h2qdc_tot hM0 _
  have h5 : Sr2h2qdxB 0 fun n => (sr2hrdLay M n).RT := sr2h2qdc_tot hM0 _
  unfold sr2lakptP3dL; rtt

theorem sr2h2qdptb_rP3K : Sr2h2qdxB 0 fun n => sr2lakptP3K (sr2hrdLay M n) := by
  have hM0 : 0 < M := by omega
  have h1 := sr2h2qdptb_rP3dL hM
  have h2 := sr2h2qdptb_rdIn hM0
  have h3 : Sr2h2qdxB 0 fun n => (sr2hrdLay M n).RHO := sr2h2qdc_tot hM0 _
  have c1 : Sr2h2qdxB 0 fun n => sr2lakptFoK (sr2hrdLay M n) :=
    sr2h2qdx_const 0 (sr2lakptFoK (sr2hrdLay M 0))
  have c2 : Sr2h2qdxB 0 fun n => sr2lakptP0K (sr2hrdLay M n) :=
    sr2h2qdx_const 0 (sr2lakptP0K (sr2hrdLay M 0))
  have c3 : Sr2h2qdxB 0 fun n => sr2lakptP1TK (sr2hrdLay M n) :=
    sr2h2qdx_const 0 (sr2lakptP1TK (sr2hrdLay M 0))
  unfold sr2lakptP3K; rtt

theorem sr2h2qdptb_rKbCapT : Sr2h2qdxB 0 fun n => sr2lakptKbCapT (sr2hrdLay M n) := by
  have hM0 : 0 < M := by omega
  have h1 : Sr2h2qdxB 0 fun n => (sr2hrdLay M n).US := sr2h2qdc_tot hM0 _
  have h2 : Sr2h2qdxB 0 fun n => (sr2hrdLay M n).OS := sr2h2qdc_tot hM0 _
  have h3 : Sr2h2qdxB 0 fun n => (sr2hrdLay M n).FS := sr2h2qdc_tot hM0 _
  have h4 : Sr2h2qdxB 0 fun n => (sr2hrdLay M n).AP := sr2h2qdc_tot hM0 _
  have h5 : Sr2h2qdxB 0 fun n => (sr2hrdLay M n).RL := sr2h2qdc_tot hM0 _
  have h6 : Sr2h2qdxB 0 fun n => (sr2hrdLay M n).SP := sr2h2qdc_tot hM0 _
  have h7 : Sr2h2qdxB 0 fun n => (sr2hrdLay M n).JT := sr2h2qdc_tot hM0 _
  have h8 := sr2h2qdptb_rnB hM0
  have h9 := sr2h2qdptb_rdX hM0
  have c1 : Sr2h2qdxB 0 fun n => sr2lakptKbK (sr2hrdLay M n) :=
    sr2h2qdx_const 0 (sr2lakptKbK (sr2hrdLay M 0))
  unfold sr2lakptKbCapT; rtt

/-- **`Xc` has rate 3** (it contains `labS · labT`). -/
theorem sr2h2qdptb_rXc : Sr2h2qdxB 3 fun n => sr2lakptPTXc (sr2hrdLay M n) := by
  have hM0 : 0 < M := by omega
  have h1 : Sr2h2qdxB 0 fun n => (sr2hrdLay M n).US := sr2h2qdc_tot hM0 _
  have h2 : Sr2h2qdxB 0 fun n => (sr2hrdLay M n).OS := sr2h2qdc_tot hM0 _
  have h3 : Sr2h2qdxB 0 fun n => (sr2hrdLay M n).FS := sr2h2qdc_tot hM0 _
  have h4 : Sr2h2qdxB 0 fun n => (sr2hrdLay M n).AP := sr2h2qdc_tot hM0 _
  have h5 : Sr2h2qdxB 0 fun n => (sr2hrdLay M n).TP := sr2h2qdc_tot hM0 _
  have h6 : Sr2h2qdxB 0 fun n => (sr2hrdLay M n).UT := sr2h2qdc_tot hM0 _
  have h7 : Sr2h2qdxB 0 fun n => (sr2hrdLay M n).OT := sr2h2qdc_tot hM0 _
  have h8 : Sr2h2qdxB 0 fun n => (sr2hrdLay M n).FT := sr2h2qdc_tot hM0 _
  have h9 := sr2h2qdptb_rnB hM0
  have h10 := sr2h2qdptb_rmF hM0
  have h11 := sr2h2qdptb_rmO hM0
  have h12 := sr2h2qdptb_rrad hM0
  have h13 := sr2h2qdptb_rND hM
  have h14 := sr2h2qdptb_rlabS hM
  have h15 := sr2h2qdptb_rlabT hM
  have h16 := sr2h2qdptb_rlab hM
  have h17 := sr2h2qdptb_rP3K hM
  have h18 := sr2h2qdptb_rKbCapT hM
  have c1 : Sr2h2qdxB 0 fun n => sr2lakptUK (sr2hrdLay M n) :=
    sr2h2qdx_const 0 (sr2lakptUK (sr2hrdLay M 0))
  have c2 : Sr2h2qdxB 0 fun n => sr2lakptP0K (sr2hrdLay M n) :=
    sr2h2qdx_const 0 (sr2lakptP0K (sr2hrdLay M 0))
  have c3 : Sr2h2qdxB 0 fun n => sr2lakptP1TK (sr2hrdLay M n) :=
    sr2h2qdx_const 0 (sr2lakptP1TK (sr2hrdLay M 0))
  have c4 : Sr2h2qdxB 0 fun n => sr2lakptPMK (sr2hrdLay M n) := sr2h2qdx_const 0 0
  unfold sr2lakptPTXc; rtt

/-- **`Xm` (`Xc` without `ND`) has rate 3.** -/
theorem sr2h2qdptb_rXm : Sr2h2qdxB 3 fun n => sr2lakptPTXm (sr2hrdLay M n) := by
  have hM0 : 0 < M := by omega
  have h1 : Sr2h2qdxB 0 fun n => (sr2hrdLay M n).US := sr2h2qdc_tot hM0 _
  have h2 : Sr2h2qdxB 0 fun n => (sr2hrdLay M n).OS := sr2h2qdc_tot hM0 _
  have h3 : Sr2h2qdxB 0 fun n => (sr2hrdLay M n).FS := sr2h2qdc_tot hM0 _
  have h4 : Sr2h2qdxB 0 fun n => (sr2hrdLay M n).AP := sr2h2qdc_tot hM0 _
  have h5 : Sr2h2qdxB 0 fun n => (sr2hrdLay M n).TP := sr2h2qdc_tot hM0 _
  have h6 : Sr2h2qdxB 0 fun n => (sr2hrdLay M n).UT := sr2h2qdc_tot hM0 _
  have h7 : Sr2h2qdxB 0 fun n => (sr2hrdLay M n).OT := sr2h2qdc_tot hM0 _
  have h8 : Sr2h2qdxB 0 fun n => (sr2hrdLay M n).FT := sr2h2qdc_tot hM0 _
  have h9 := sr2h2qdptb_rnB hM0
  have h10 := sr2h2qdptb_rmF hM0
  have h11 := sr2h2qdptb_rmO hM0
  have h12 := sr2h2qdptb_rrad hM0
  have h17 := sr2h2qdptb_rP3K hM
  have h18 := sr2h2qdptb_rKbCapT hM
  have c1 : Sr2h2qdxB 0 fun n => sr2lakptUK (sr2hrdLay M n) :=
    sr2h2qdx_const 0 (sr2lakptUK (sr2hrdLay M 0))
  have c2 : Sr2h2qdxB 0 fun n => sr2lakptP0K (sr2hrdLay M n) :=
    sr2h2qdx_const 0 (sr2lakptP0K (sr2hrdLay M 0))
  have c3 : Sr2h2qdxB 0 fun n => sr2lakptP1TK (sr2hrdLay M n) :=
    sr2h2qdx_const 0 (sr2lakptP1TK (sr2hrdLay M 0))
  have c4 : Sr2h2qdxB 0 fun n => sr2lakptPMK (sr2hrdLay M n) := sr2h2qdx_const 0 0
  unfold sr2lakptPTXm; rtt

/-- **`Xp = Xc + labS + labT + labS·labT` has rate 3.** -/
theorem sr2h2qdptb_rXp : Sr2h2qdxB 3 fun n => sr2lakptPTXp (sr2hrdLay M n) := by
  have h1 := sr2h2qdptb_rXc hM
  have h14 := sr2h2qdptb_rlabS hM
  have h15 := sr2h2qdptb_rlabT hM
  have h16 := sr2h2qdptb_rlab hM
  unfold sr2lakptPTXp; rtt

end Xc

/-! ## Polynomial atoms for `B`, `DP`, `WP` -/

section PolyAtoms

variable (hM : 0 < M)
include hM

theorem sr2h2qdptb_pDKW : sr2h2qdptbP fun n _ => sr2lagDKW (sr2hrdLay M n) :=
  sr2h2qdptbP_mono (sr2h2qdptbP_const 1) fun n s _ => by
    unfold sr2lagDKW
    rw [Finset.prod_eq_one (fun β _ => by
      show (if (sr2hrtTy M).dense then _ else 1) = 1
      rw [sr2hrt_dense]; rfl)]

theorem sr2h2qdptb_pPMQ : sr2h2qdptbP fun n _ => sr2lakptPMQ (sr2hrdLay M n) := by
  have h1 := sr2h2qdptb_2RL hM
  have h2 := sr2h2qdptb_nU hM
  have h3 := sr2h2qdptb_pDKW hM
  unfold sr2lakptPMQ; pbt

theorem sr2h2qdptb_pOffT : sr2h2qdptbP fun n _ => sr2lagOffT (sr2hrdLay M n) :=
  sr2h2qdptbP_mono (sr2h2qdptbA (sr2h2qdz_ND hM)) fun n s _ => by
    unfold sr2lagND sr2lagOffOF sr2lagOffFF; omega

omit hM in
theorem sr2h2qdptb_KbQ_le (n β : ℕ) (hβ : β < sr2hplNB M n) :
    sr2lakptKbQ (sr2hrdLay M n) β ≤
      8 * 17 ^ (sr2hplNB M n * ((sr2hrtTy M).oS + (sr2hrtTy M).ap + (sr2hrtTy M).nJ + 1)) := by
  have hq : ∀ f : Sr2lakTy → ℕ, (sr2hrdLay M n).off f β = β * f (sr2hrtTy M) := fun f => by
    simp [Sr2lakLay.off, Sr2lakLay.ty, sr2hplLay]
  unfold sr2lakptKbQ
  rw [hq, hq, hq]
  show 2 ^ (β * (sr2hrtTy M).oS) + 2 ^ (sr2hrtTy M).oS + 2 ^ (β * (sr2hrtTy M).ap) + 2 ^ (sr2hrtTy M).ap +
    (sr2hrtTy M).nJ + β * (sr2hrtTy M).nJ + 17 ^ (β * (sr2hrtTy M).nJ + (sr2hrtTy M).nJ) +
    2 ^ (sr2hrtTy M).oS * 2 ^ (sr2hrtTy M).ap * 17 ^ (sr2hrtTy M).nJ ≤ _
  set B := sr2hplNB M n
  set c := (sr2hrtTy M).oS + (sr2hrtTy M).ap + (sr2hrtTy M).nJ + 1
  have p2 : ∀ x y : ℕ, x ≤ y → 2 ^ x ≤ 17 ^ y := fun x y h =>
    (Nat.pow_le_pow_left (by norm_num) x).trans (Nat.pow_le_pow_right (by norm_num) h)
  have hBc : ∀ k : ℕ, k ≤ c → β * k ≤ B * c := fun k hk =>
    Nat.mul_le_mul hβ.le hk
  have hB1 : 1 ≤ B := by omega
  have hk1 : ∀ k : ℕ, k ≤ c → k ≤ B * c := fun k hk => hk.trans (Nat.le_mul_of_pos_left c hB1)
  have hk2 : ∀ k : ℕ, k ≤ c → β * k + k ≤ B * c := fun k hk => by
    have := Nat.mul_le_mul (Nat.succ_le_of_lt hβ) hk
    calc β * k + k = (β + 1) * k := by ring
      _ ≤ B * c := this
  have hco : (sr2hrtTy M).oS ≤ c := by simp only [c]; omega
  have hca : (sr2hrtTy M).ap ≤ c := by simp only [c]; omega
  have hcj : (sr2hrtTy M).nJ ≤ c := by simp only [c]; omega
  have hcs : (sr2hrtTy M).oS + (sr2hrtTy M).ap + (sr2hrtTy M).nJ ≤ c := by simp only [c]; omega
  have e1 := p2 (β * (sr2hrtTy M).oS) (B * c) (hBc _ hco)
  have e2 := p2 ((sr2hrtTy M).oS) (B * c) (hk1 _ hco)
  have e3 := p2 (β * (sr2hrtTy M).ap) (B * c) (hBc _ hca)
  have e4 := p2 ((sr2hrtTy M).ap) (B * c) (hk1 _ hca)
  have e5 : 17 ^ (β * (sr2hrtTy M).nJ + (sr2hrtTy M).nJ) ≤ 17 ^ (B * c) :=
    Nat.pow_le_pow_right (by norm_num) (hk2 _ hcj)
  have e6 : 2 ^ (sr2hrtTy M).oS * 2 ^ (sr2hrtTy M).ap * 17 ^ (sr2hrtTy M).nJ ≤ 17 ^ (B * c) := by
    have a1 : 2 ^ (sr2hrtTy M).oS ≤ 17 ^ (sr2hrtTy M).oS := Nat.pow_le_pow_left (by norm_num) _
    have a2 : 2 ^ (sr2hrtTy M).ap ≤ 17 ^ (sr2hrtTy M).ap := Nat.pow_le_pow_left (by norm_num) _
    calc _ ≤ 17 ^ (sr2hrtTy M).oS * 17 ^ (sr2hrtTy M).ap * 17 ^ (sr2hrtTy M).nJ :=
          Nat.mul_le_mul (Nat.mul_le_mul a1 a2) le_rfl
      _ = 17 ^ ((sr2hrtTy M).oS + (sr2hrtTy M).ap + (sr2hrtTy M).nJ) := by rw [pow_add, pow_add]
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (hk1 _ hcs)
  have e7 : (sr2hrtTy M).nJ ≤ 17 ^ (B * c) :=
    (Nat.lt_pow_self (by norm_num : 1 < 17)).le.trans (Nat.pow_le_pow_right (by norm_num) (hk1 _ hcj))
  have e8 : β * (sr2hrtTy M).nJ ≤ 17 ^ (B * c) :=
    (Nat.lt_pow_self (by norm_num : 1 < 17)).le.trans (Nat.pow_le_pow_right (by norm_num) (hBc _ hcj))
  omega

theorem sr2h2qdptb_pKbCap : sr2h2qdptbP fun n _ => sr2lakptKbCap (sr2hrdLay M n) := by
  have hQ : sr2h2qdptbP fun n _ => sr2hplNB M n *
      (8 * 17 ^ (sr2hplNB M n * ((sr2hrtTy M).oS + (sr2hrtTy M).ap + (sr2hrtTy M).nJ + 1))) := by
    have h1 : sr2h2qdptbP fun n _ => sr2hplNB M n := sr2h2qdptb_nB hM
    have h2 := sr2h2qdptb_pow17_pb (M := M) (x := fun n => sr2hplNB M n *
      ((sr2hrtTy M).oS + (sr2hrtTy M).ap + (sr2hrtTy M).nJ + 1))
      ((sr2hrtTy M).oS + (sr2hrtTy M).ap + (sr2hrtTy M).nJ + 1) hM (fun n => le_rfl)
    pbt
  have hS : sr2h2qdptbP fun n _ => ∑ β ∈ Finset.range (sr2hrdLay M n).nB, sr2lakptKbQ (sr2hrdLay M n) β :=
    sr2h2qdptbP_mono hQ fun n s _ => by
      refine (Finset.sum_le_sum fun β hβ => sr2h2qdptb_KbQ_le n β (Finset.mem_range.1 hβ)).trans ?_
      simp
  have h1 := sr2h2qdptb_2US hM
  have h2 : sr2h2qdptbP fun n _ => 2 ^ (sr2hrdLay M n).OS := sr2h2qdptb_2tot hM _
  have h3 : sr2h2qdptbP fun n _ => 2 ^ (sr2hrdLay M n).FS := sr2h2qdptb_2tot hM _
  have h4 := sr2h2qdptb_labS hM
  have h5 : sr2h2qdptbP fun n _ => 17 ^ (sr2hrdLay M n).SP := sr2h2qdptb_17tot hM _
  have h6 := sr2h2qdptb_2RL hM
  have h7 := sr2h2qdptb_adX hM
  have h8 := sr2h2qdptb_pOffT hM
  have h9 : sr2h2qdptbP fun n _ => (sr2hrdLay M n).SP := sr2h2qdptb_tot_pb hM _
  have c1 : sr2h2qdptbP fun n _ => sr2lakptKbK (sr2hrdLay M n) :=
    sr2h2qdptbP_const (sr2lakptKbK (sr2hrdLay M 0))
  have e : ∀ n, 2 ^ ((sr2hrdLay M n).US + (sr2hrdLay M n).OS + (sr2hrdLay M n).FS) =
      2 ^ (sr2hrdLay M n).US * 2 ^ (sr2hrdLay M n).OS * 2 ^ (sr2hrdLay M n).FS := fun n => by
    rw [pow_add, pow_add]
  unfold sr2lakptKbCap
  simp only [e]
  pbt

theorem sr2h2qdptb_pUK : sr2h2qdptbP fun n _ => sr2lakptUK (sr2hrdLay M n) :=
  sr2h2qdptbP_const (sr2lakptUK (sr2hrdLay M 0))

end PolyAtoms

section PolyB

variable (hM : 10 ^ 98 ≤ M)
include hM

theorem sr2h2qdptb_pBJ {J : ℕ → ℕ → ℕ} (hJ : sr2h2qdptbP J) :
    sr2h2qdptbP fun n s => sr2lakptPTB n s (J n s) (sr2hrdLay M n) := by
  have hM0 : 0 < M := by omega
  have hn : sr2h2qdptbP fun n _ => n := sr2h2qdptbP_n
  have hs : sr2h2qdptbP fun _ s => s := sr2h2qdptbP_s
  have a1 := sr2h2qdptbA (sr2h2qdptb_rXc hM)
  have a2 := sr2h2qdptbA (sr2h2qdptb_rP3K hM)
  have a3 := sr2h2qdptb_pKbCap hM0
  have a4 := sr2h2qdptbA (sr2h2qdz_ND hM0)
  have a5 := sr2h2qdptb_nB hM0
  have a6 := sr2h2qdptb_aMO hM0
  have a7 := sr2h2qdptb_aMF hM0
  have a8 := sr2h2qdptb_labS hM0
  have a9 := sr2h2qdptb_labT hM0
  have a10 := sr2h2qdptb_rad hM0
  have a11 := sr2h2qdptb_aUS hM0
  have a12 := sr2h2qdptb_aOS hM0
  have a13 := sr2h2qdptb_aFS hM0
  have a14 := sr2h2qdptb_aUT hM0
  have a15 := sr2h2qdptb_aOT hM0
  have a16 := sr2h2qdptb_aFT hM0
  have a17 := sr2h2qdptb_2US hM0
  have a18 := sr2h2qdptb_2UT hM0
  have a19 : sr2h2qdptbP fun n _ => 2 ^ (sr2hrdLay M n).OS := sr2h2qdptb_2tot hM0 _
  have a20 : sr2h2qdptbP fun n _ => 2 ^ (sr2hrdLay M n).FS := sr2h2qdptb_2tot hM0 _
  have a21 : sr2h2qdptbP fun n _ => 2 ^ (sr2hrdLay M n).OT := sr2h2qdptb_2tot hM0 _
  have a22 : sr2h2qdptbP fun n _ => 2 ^ (sr2hrdLay M n).FT := sr2h2qdptb_2tot hM0 _
  have a23 := sr2h2qdptb_2mF hM0
  have a24 := sr2h2qdptb_2mO hM0
  have a25 := sr2h2qdptb_RKr hM0
  have a26 := sr2h2qdptb_pPMQ hM0
  have a27 := sr2h2qdptb_pUK hM0
  have c4 : sr2h2qdptbP fun n _ => sr2lakptPMK (sr2hrdLay M n) := sr2h2qdptbP_const 0
  unfold sr2lakptPTB Sr2lakLay.srcW Sr2lakLay.tgtW
  pbt


end PolyB

/-- `B` is monotone in `nP`. -/
theorem sr2h2qdptb_B_mono (numR numJ : ℕ) (lay : Sr2lakLay) {s s' : ℕ} (h : s ≤ s') :
    sr2lakptPTB numR s numJ lay ≤ sr2lakptPTB numR s' numJ lay := by
  unfold sr2lakptPTB
  gcongr

attribute [local gcongr] sr2lnkrexm_ldT_mono

theorem sr2h2qdptb_UwDT_mono {b b' : ℕ} (h : b ≤ b') : sr2lakptUwDT b ≤ sr2lakptUwDT b' := by
  unfold sr2lakptUwDT srLog2Steps
  have := sr2lnkrexm_ldT_mono h h
  have := sr2lnkrexm_log2_mono h
  omega

theorem sr2h2qdptb_UwBT_mono {b b' : ℕ} (h : b ≤ b') : sr2lakptUwBT b ≤ sr2lakptUwBT b' := by
  unfold sr2lakptUwBT
  have := sr2h2qdptb_UwDT_mono h
  have := sr2lnkrexm_ldT_mono h (le_refl 2)
  omega

theorem sr2h2qdptb_UwT_mono {b b' : ℕ} (LM LO : ℕ) (h : b ≤ b') :
    sr2lakptUwT b LM LO ≤ sr2lakptUwT b' LM LO := by
  unfold sr2lakptUwT
  have := sr2h2qdptb_UwBT_mono h
  omega

theorem sr2h2qdptb_KbTc_mono {b b' : ℕ} (dX n : ℕ) (h : b ≤ b') :
    sr2lakptKbTc b dX n ≤ sr2lakptKbTc b' dX n := by
  unfold sr2lakptKbTc
  have := sr2lnkrexm_ldT_mono h h
  omega

attribute [local gcongr] sr2h2qdptb_UwDT_mono sr2h2qdptb_UwBT_mono sr2h2qdptb_UwT_mono
  sr2h2qdptb_KbTc_mono

theorem sr2h2qdptb_UT_mono (lay : Sr2lakLay) {b b' : ℕ} (h : b ≤ b') :
    sr2lakptUT lay b ≤ sr2lakptUT lay b' := by
  unfold sr2lakptUT; gcongr

theorem sr2h2qdptb_BnT_mono {b b' : ℕ} (E : ℕ) (h : b ≤ b') :
    sr2lakptBnT b E ≤ sr2lakptBnT b' E := by
  unfold sr2lakptBnT; gcongr

theorem sr2h2qdptb_P1T_mono (lay : Sr2lakLay) (Xc : ℕ) {b b' : ℕ} (h : b ≤ b') :
    sr2lakptP1T lay Xc b ≤ sr2lakptP1T lay Xc b' := by
  unfold sr2lakptP1T sr2lakptP1T2 sr2lakptP1KT sr2lakptP0T3; gcongr

theorem sr2h2qdptb_P3T_mono (lay : Sr2lakLay) (Xc : ℕ) {b b' : ℕ} (h : b ≤ b') :
    sr2lakptP3T lay Xc b ≤ sr2lakptP3T lay Xc b' := by
  unfold sr2lakptP3T sr2lakptP3T2 sr2lakptP3TB sr2lakptP3Tr sr2lakptP3Tb sr2lakptP3TT; gcongr

theorem sr2h2qdptb_KbETX_mono (lay : Sr2lakLay) (Xc : ℕ) {b b' : ℕ} (h : b ≤ b') :
    sr2lakptKbETX lay Xc b ≤ sr2lakptKbETX lay Xc b' := by
  unfold sr2lakptKbETX sr2lakptKbBTX; gcongr

theorem sr2h2qdptb_PMT_mono (lay : Sr2lakLay) (Xc : ℕ) {b b' : ℕ} (h : b ≤ b') :
    sr2lakptPMT lay Xc b ≤ sr2lakptPMT lay Xc b' := by
  unfold sr2lakptPMT sr2lakptPMTr sr2lakptPMTdk; gcongr

/-- `sr2lakptPTTP` with the value bound `B` as a parameter. -/
def sr2h2qdptbTPB (numR nP numJ : ℕ) (lay : Sr2lakLay) (B : ℕ) : ℕ :=
  sr2lkrf2T numR nP lay.mF (sr2lakptUT lay B) + sr2lkrf2T numR nP 1 (sr2lakptCdT lay.mF) +
    sr2lkrf2T numR nP lay.dX sr2lakptGaT + sr2lkrf2T numR nP 1 sr2lakptGaT +
    sr2lkrf2T numR nP lay.mO (sr2lakptP1T lay (sr2lakptPTXc lay) B) + sr2lkrf2T numR nP lay.mO (sr2lakptP3T lay (sr2lakptPTXp lay) B) +
    sr2lakptShT (numR * nP * lay.mO) + sr2lkrf2T numR nP lay.mO (sr2lakptWsT lay.dX) +
    sr2lkrf2T numR nP 1 (sr2lakptCdT lay.mO) + sr2lkrf2T numR nP lay.dZ sr2lakptGaT +
    sr2lkrf2T numR nP 1 sr2lakptGaT + sr2lkrf2T numR nP lay.nB (sr2lakptYbT lay) +
    sr2lkrf2T numR nP lay.nB (sr2lakptKbETX lay (sr2lakptPTXc lay) B) + sr2lkrf2T numR nP 1 (sr2lakptBnT B lay.US) +
    sr2lkrf2T numR nP 1 (sr2lakptBnT B lay.UT) + sr2lkrf2T numR numJ 1 (sr2lakptPMT lay (sr2lakptPTXm lay) B) +
    sr2lakptPCTM lay.US lay.OS lay.FS + sr2lakptPCTM lay.UT lay.OT lay.FT +
    sr2lakptPCRTM lay.mF + sr2lakptPKTM lay + 5000

theorem sr2h2qdptb_TP_eq (numR nP numJ : ℕ) (lay : Sr2lakLay) :
    sr2lakptPTTP numR nP numJ lay = sr2h2qdptbTPB numR nP numJ lay (sr2lakptPTB numR nP numJ lay) := rfl

theorem sr2h2qdptb_TPB_mono (numR nP numJ : ℕ) (lay : Sr2lakLay) {b b' : ℕ} (hB : b ≤ b') :
    sr2h2qdptbTPB numR nP numJ lay b ≤ sr2h2qdptbTPB numR nP numJ lay b' := by
  unfold sr2h2qdptbTPB sr2lkrf2T sr2lakrfxT
  gcongr
  · exact sr2h2qdptb_UT_mono _ hB
  · exact sr2h2qdptb_P1T_mono _ _ hB
  · exact sr2h2qdptb_P3T_mono _ _ hB
  · exact sr2h2qdptb_KbETX_mono _ _ hB
  · exact sr2h2qdptb_BnT_mono _ hB
  · exact sr2h2qdptb_BnT_mono _ hB
  · exact sr2h2qdptb_PMT_mono _ _ hB

theorem sr2h2qdptb_TPB_mono_J (numR nP : ℕ) (lay : Sr2lakLay) (b : ℕ) {J J' : ℕ} (h : J ≤ J') :
    sr2h2qdptbTPB numR nP J lay b ≤ sr2h2qdptbTPB numR nP J' lay b := by
  unfold sr2h2qdptbTPB sr2lkrf2T sr2lakrfxT
  gcongr

theorem sr2h2qdptb_TPB_mono_nP (numR numJ : ℕ) (lay : Sr2lakLay) (b : ℕ) {s s' : ℕ} (h : s ≤ s') :
    sr2h2qdptbTPB numR s numJ lay b ≤ sr2h2qdptbTPB numR s' numJ lay b := by
  unfold sr2h2qdptbTPB sr2lkrf2T sr2lakrfxT
  gcongr
  unfold sr2lakptShT; have := Nat.mul_le_mul_right lay.mO (Nat.mul_le_mul_left numR h); omega

theorem sr2h2qdptb_poly_rate {f : ℕ → ℕ → ℕ} (h : sr2h2qdptbP f) :
    ∃ p g, Sr2h2qdxB p g ∧ ∀ n s, s ≤ 64 * n → f n s ≤ g n := by
  obtain ⟨A, e, h⟩ := h
  refine ⟨100 * e, fun n => A * (n + 1) ^ e, ⟨A * 2 ^ e, 0, fun n hn => ?_⟩, fun n s hs => h n s hs⟩
  have h1 : n + 1 ≤ 2 ^ (Nat.log2 n + 1) := by
    have := Nat.lt_log2_self (n := n); omega
  have h2 : (n + 1) ^ e ≤ 2 ^ e * 2 ^ (100 * e * Nat.log2 n / 100) := by
    calc (n + 1) ^ e ≤ (2 ^ (Nat.log2 n + 1)) ^ e := Nat.pow_le_pow_left h1 e
      _ = 2 ^ e * 2 ^ (100 * e * Nat.log2 n / 100) := by
        rw [← pow_mul, ← pow_add]; congr 1
        have : 100 * e * Nat.log2 n / 100 = e * Nat.log2 n := by
          rw [show 100 * e * Nat.log2 n = 100 * (e * Nat.log2 n) by ring]; omega
        rw [this]; ring
  calc A * (n + 1) ^ e ≤ A * (2 ^ e * 2 ^ (100 * e * Nat.log2 n / 100)) := Nat.mul_le_mul_left _ h2
    _ = A * 2 ^ e * (Nat.log2 n + 1) ^ 0 * 2 ^ (100 * e * Nat.log2 n / 100) := by ring



theorem sr2h2qdptb_pWPJ (hM : 10 ^ 98 ≤ M) {J : ℕ → ℕ → ℕ} (hJ : sr2h2qdptbP J) :
    sr2h2qdptbP fun n s => sr2lakptPTWP n s (J n s) (sr2hrdLay M n) := by
  have hM0 : 0 < M := by omega
  have a1 := sr2h2qdptb_pBJ hM hJ
  have a2 := sr2h2qdptbA (sr2h2qdptb_rP3K hM)
  have a5 := sr2h2qdptb_aMF hM0
  have a6 := sr2h2qdptb_aMO hM0
  have a7 := sr2h2qdptb_adX hM0
  have a8 := sr2h2qdptb_adZ hM0
  have a9 := sr2h2qdptb_labS hM0
  have a10 := sr2h2qdptb_labT hM0
  have a11 := sr2h2qdptb_aUS hM0
  have a12 := sr2h2qdptb_aOS hM0
  have a13 := sr2h2qdptb_aFS hM0
  have a14 := sr2h2qdptb_aUT hM0
  have a15 := sr2h2qdptb_aOT hM0
  have a16 := sr2h2qdptb_aFT hM0
  have a17 := sr2h2qdptb_2US hM0
  have a18 := sr2h2qdptb_2UT hM0
  have a19 : sr2h2qdptbP fun n _ => 2 ^ (sr2hrdLay M n).OS := sr2h2qdptb_2tot hM0 _
  have a20 : sr2h2qdptbP fun n _ => 2 ^ (sr2hrdLay M n).FS := sr2h2qdptb_2tot hM0 _
  have a21 : sr2h2qdptbP fun n _ => 2 ^ (sr2hrdLay M n).OT := sr2h2qdptb_2tot hM0 _
  have a22 : sr2h2qdptbP fun n _ => 2 ^ (sr2hrdLay M n).FT := sr2h2qdptb_2tot hM0 _
  have a23 := sr2h2qdptb_2mF hM0
  have a24 := sr2h2qdptb_2mO hM0
  have a25 := sr2h2qdptb_RKr hM0
  have a27 := sr2h2qdptb_pUK hM0
  have a28 := sr2h2qdptb_aRHO hM0
  have a29 := sr2h2qdptb_nB hM0
  have c1 : sr2h2qdptbP fun n _ => sr2lakptP0K (sr2hrdLay M n) :=
    sr2h2qdptbP_const (sr2lakptP0K (sr2hrdLay M 0))
  have c2 : sr2h2qdptbP fun n _ => sr2lakptKyK (sr2hrdLay M n) :=
    sr2h2qdptbP_const (sr2lakptKyK (sr2hrdLay M 0))
  have c3 : sr2h2qdptbP fun n _ => sr2lakptPKK (sr2hrdLay M n).nTy (sr2hrdLay M n).tys :=
    sr2h2qdptbP_const (sr2lakptPKK (sr2hrdLay M 0).nTy (sr2hrdLay M 0).tys)
  have c4 : sr2h2qdptbP fun n _ => sr2lakptPMK (sr2hrdLay M n) := sr2h2qdptbP_const 0
  unfold sr2lakptPTWP sr2lakptKyW sr2lakptPCK sr2lakptPCRK sr2lakptPKW
  pbt



syntax "rtm" : tactic
macro_rules
  | `(tactic| rtm) =>
    `(tactic| first
      | (with_reducible apply sr2h2qdx_const; done)
      | (refine sr2h2qdx_mono (by with_reducible assumption) (by omega); done)
      | (with_reducible apply sr2h2qdx_add <;> rtm)
      | (with_reducible apply sr2h2qdx_mul0 <;> rtm)
      | (with_reducible apply sr2h2qdptb_mul0L <;> rtm)
      | (with_reducible apply sr2h2qdx_mul (q := 3) <;> rtm)
      | (with_reducible apply sr2h2qdx_mul (q := 6) <;> rtm)
      | (with_reducible apply sr2h2qdx_mul (q := 9) <;> rtm)
      | (with_reducible apply sr2h2qdx_mul (q := 100) <;> rtm)
      | (with_reducible apply sr2h2qdx_mul (q := 101) <;> rtm))

section RateTP

variable (hM : 10 ^ 98 ≤ M)
include hM


end RateTP

section MonoJ

variable {cP : Sr2lakLay → ℕ → List Stmt} {TP DP WP : ℕ → ℕ → ℕ → Sr2lakLay → ℕ}

theorem sr2h2qdptb_B_mono_J (numR nP : ℕ) (lay : Sr2lakLay) {J J' : ℕ} (h : J ≤ J') :
    sr2lakptPTB numR nP J lay ≤ sr2lakptPTB numR nP J' lay := by
  unfold sr2lakptPTB
  gcongr

theorem sr2h2qdptb_cells_mono_J
    (hD : ∀ n s J J' : ℕ, ∀ lay, J ≤ J' → DP n s J lay ≤ DP n s J' lay)
    (n s : ℕ) (lay : Sr2lakLay) {J J' : ℕ} (h : J ≤ J') :
    sr2lakptCCells (sr2lakptHX cP TP DP WP) n s J lay ≤
      sr2lakptCCells (sr2lakptHX cP TP DP WP) n s J' lay := by
  simp only [sr2lakptCCells, sr2lakptCSC, sr2lakptCNFO, sr2lakptCRKB, sr2lakptCCNT, sr2lakptCKEY,
    sr2lakptCMINO, sr2lakptCOXS, sr2lakptCRKA, sr2lakptCMINF, sr2lakptCFXS, sr2lakptCSH, sr2lakptCMT,
    sr2lakptCSBF, sr2lakptCSBO, sr2lakptCCTX, sr2lakptEnd2, sr2lakptEnd, sr2lakptTPEnd, sr2lakptCNF,
    sr2lakptCNO, sr2lakptCR, sr2lakptHX, sr2lakptHDH, Sr2lakLay.dIn]
  gcongr
  exact hD _ _ _ _ _ h

theorem sr2h2qdptb_word_mono_J
    (hW : ∀ n s J J' : ℕ, ∀ lay, J ≤ J' → WP n s J lay ≤ WP n s J' lay)
    (n s : ℕ) (lay : Sr2lakLay) {J J' : ℕ} (h : J ≤ J') :
    sr2lakptCWord (sr2lakptHX cP TP DP WP) n s J lay ≤
      sr2lakptCWord (sr2lakptHX cP TP DP WP) n s J' lay := by
  simp only [sr2lakptCWord, sr2lakptCNF, sr2lakptCNO, sr2lakptCR, sr2lakptNoK, sr2lakptFoK,
    sr2lakptLQ, sr2lakptLF, sr2lakptLC, sr2lakptLR, sr2lakptLJ, sr2lakptHX, sr2lakptHWH,
    sr2lakptHWo, sr2lakptHWr, sr2lakptHWm, sr2lakptPKW, sr2lakptHPW, sr2lakptPKK, sr2lakptHK,
    sr2lakptKyW, sr2lakptKyK, Sr2lakLay.dIn]
  gcongr
  exact hW _ _ _ _ _ h

end MonoJ


end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Hub planner core, stage D1: point-data bounds for all frame sizes (`ModSr2Hub2PlanQCoreDEdPtBY`)

Prefix `sr2h2qdptb`. The time rate and the size of the cP point-data bundle at `numJ = J`,
`J ≤ sr2h2qccfhJmax n` (time) resp. `J ≤ n (nSub + 1)` (size). See `ModSr2Hub2PlanQCoreDEdPtBX`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

variable {M : ℕ}

theorem sr2h2qdptb_Jmax_le (n : ℕ) : sr2h2qccfhJmax n ≤ 64 * ((n + 1) * (n + 1)) := by
  unfold sr2h2qccfhJmax
  have h1 : Nat.log2 n * 100000001 / 10 ^ 8 ≤ 2 * Nat.log2 n := by
    rw [Nat.div_le_iff_le_mul_add_pred (by norm_num)]; omega
  have h2 : 2 ^ Nat.log2 n ≤ n + 1 := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · exact (Nat.log2_self_le hn.ne').trans (Nat.le_succ _)
  calc 64 * 2 ^ (Nat.log2 n * 100000001 / 10 ^ 8) ≤ 64 * 2 ^ (2 * Nat.log2 n) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) h1)
    _ = 64 * (2 ^ Nat.log2 n * 2 ^ Nat.log2 n) := by rw [two_mul, pow_add]
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul h2 h2)

/-- The rate of a cost function over all frame sizes `J ≤ Jmax n`. -/
def Sr2h2qdptbRateJ (M p : ℕ) (F : ℕ → ℕ → ℕ → Sr2lakLay → ℕ) : Prop :=
  ∃ g : ℕ → ℕ, Sr2h2qdxB p g ∧ ∀ n s J : ℕ, 0 < n → s ≤ 64 * n → J ≤ sr2h2qccfhJmax n →
    F n s J (sr2hrdLay M n) ≤ g n

theorem sr2h2qdptb_HTH_mono2 (n : ℕ) (lay : Sr2lakLay) {s s' J J' : ℕ} (hs : s ≤ s') (hJ : J ≤ J') :
    sr2lakptHTH n s J lay ≤ sr2lakptHTH n s' J' lay := by
  unfold sr2lakptHTH sr2lakptHTo sr2lakptHTm sr2lakptHGT sr2lakptHQT srLog2Steps
  have h1 := sr2lnkrexm_log2_mono hs
  have h2 := sr2lnkrexm_ldT_mono hs (Nat.mul_le_mul_right lay.labS (by omega : 2 * s + 2 ≤ 2 * s' + 2))
  have h3 := sr2lnkrexm_ldT_mono hJ hs
  omega

theorem sr2h2qdptb_THJ (hM : 0 < M) :
    Sr2h2qdxB 0 fun n => sr2lakptHTH n (64 * n) (sr2h2qccfhJmax n) (sr2hrdLay M n) := by
  have hn : Sr2h2qdxB 100 fun n => 64 * n := sr2h2qdx_smul 64 sr2h2qdx_id |> sr2h2qdx_mono (q := 100) <| by norm_num
  have e1 := sr2h2qdptb_hqt hn (sr2h2qdc_labS hM)
  have e2 := sr2h2qdptb_hqt (sr2h2qdc_n) (sr2h2qdc_labT hM)
  have e3 := sr2h2qdptb_ld2 sr2h2qccft_Jmax hn
  have := sr2h2qdptb_rnB hM; have := sr2h2qdptb_rmF hM; have := sr2h2qdptb_rRHO hM
  have := sr2h2qdptb_rUS hM; have := sr2h2qdptb_rUT hM; have := sr2h2qdptb_rRL hM
  have := sr2h2qdptb_rNU hM; have := sr2h2qdptb_rnTy hM
  unfold sr2lakptHTH sr2lakptHPTM sr2lakptHPT sr2lakptHBT sr2lakptPKTM sr2lakptPKT sr2lakptPKBT
    sr2lakptHTo sr2lakptHTr sr2lakptHTm sr2lakptHGT
  rtt

section RateTPJ

variable (hM : 10 ^ 98 ≤ M)
include hM

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem sr2h2qdptb_rTPJ : Sr2h2qdptbRateJ M 270 sr2lakptPTTP := by
  have hM0 : 0 < M := by omega
  obtain ⟨p, g, hg, hgB⟩ := sr2h2qdptb_poly_rate (sr2h2qdptb_pBJ hM
    (J := fun n _ => 64 * ((n + 1) * (n + 1))) (by
      refine sr2h2qdptbP_mono (sr2h2qdptbP_mul (sr2h2qdptbP_const 64) (sr2h2qdptbP_mul
        (sr2h2qdptbP_add sr2h2qdptbP_n (sr2h2qdptbP_const 1)) (sr2h2qdptbP_add sr2h2qdptbP_n
        (sr2h2qdptbP_const 1)))) fun n s _ => le_rfl))
  refine ⟨fun n => sr2h2qdptbTPB n (64 * n) (sr2h2qccfhJmax n) (sr2hrdLay M n) (g n), ?_, fun n s J hn hs hJ => ?_⟩
  · have hX := sr2h2qdptb_rXc hM
    have hXp := sr2h2qdptb_rXp hM
    have hXm := sr2h2qdptb_rXm hM
    have hn : Sr2h2qdxB 100 fun n => n := sr2h2qdx_id
    have hJm : Sr2h2qdxB 101 sr2h2qccfhJmax := sr2h2qccft_Jmax
    have hn64 : Sr2h2qdxB 100 fun n => 64 * n := sr2h2qdx_smul 64 sr2h2qdx_id
    have hL := sr2h2qdptb_ld2 hg hg
    have hL2 := sr2h2qdptb_ld2 hg (sr2h2qdx_const 0 2)
    have hlg := sr2h2qdy_log hg
    have r1 := sr2h2qdptb_rmF hM0; have r2 := sr2h2qdptb_rmO hM0
    have r3 := sr2h2qdptb_rdX hM0; have r4 := sr2h2qdptb_rdZ hM0
    have r5 := sr2h2qdptb_rnB hM0; have r6 : Sr2h2qdxB 0 fun n => (sr2hrdLay M n).US := sr2h2qdc_tot hM0 _
    have r7 : Sr2h2qdxB 0 fun n => (sr2hrdLay M n).UT := sr2h2qdc_tot hM0 _
    have r8 : Sr2h2qdxB 0 fun n => (sr2hrdLay M n).OS := sr2h2qdc_tot hM0 _
    have r9 : Sr2h2qdxB 0 fun n => (sr2hrdLay M n).FS := sr2h2qdc_tot hM0 _
    have r10 : Sr2h2qdxB 0 fun n => (sr2hrdLay M n).OT := sr2h2qdc_tot hM0 _
    have r11 : Sr2h2qdxB 0 fun n => (sr2hrdLay M n).FT := sr2h2qdc_tot hM0 _
    have r12 : Sr2h2qdxB 0 fun n => (sr2hrdLay M n).RHO := sr2h2qdc_tot hM0 _
    have r13 := sr2h2qdptb_rnTy hM0
    have l1 := sr2h2qdptb_ld2 (sr2h2qdx_smul 256 (sr2h2qdptb_rdX hM0)) (sr2h2qdx_const 0 17)
    have hNC := sr2h2qdptb_NCO hM0
    have l2 := sr2h2qdptb_ld2 hNC hNC
    have c1 : Sr2h2qdxB 0 fun n => sr2lakptUK (sr2hrdLay M n) := sr2h2qdx_const 0 (sr2lakptUK (sr2hrdLay M 0))
    have c2 : Sr2h2qdxB 0 fun n => sr2lakptP0K (sr2hrdLay M n) := sr2h2qdx_const 0 (sr2lakptP0K (sr2hrdLay M 0))
    have c3 : Sr2h2qdxB 0 fun n => sr2lakptFoK (sr2hrdLay M n) := sr2h2qdx_const 0 (sr2lakptFoK (sr2hrdLay M 0))
    have c4 : Sr2h2qdxB 0 fun n => (sr2lakptUMT (sr2hrdLay M n)).length := sr2h2qdx_const 0 (sr2lakptUMT (sr2hrdLay M 0)).length
    have c5 : Sr2h2qdxB 0 fun n => (sr2lakptUOT (sr2hrdLay M n)).length := sr2h2qdx_const 0 (sr2lakptUOT (sr2hrdLay M 0)).length
    have c6 : Sr2h2qdxB 0 fun n => (sr2lakptP0MT (sr2hrdLay M n)).length := sr2h2qdx_const 0 (sr2lakptP0MT (sr2hrdLay M 0)).length
    have c7 : Sr2h2qdxB 0 fun n => (sr2lakptP0OT (sr2hrdLay M n)).length := sr2h2qdx_const 0 (sr2lakptP0OT (sr2hrdLay M 0)).length
    simp only [sr2h2qdptbTPB, sr2lkrf2T, sr2lakrfxT, sr2lakptUT, sr2lakptUwT, sr2lakptUwBT,
      sr2lakptUwDT, srLog2Steps, sr2lakptCdT, sr2lakptGaT, sr2lakptP1T, sr2lakptP1T2,
      sr2lakptP1KT, sr2lakptP0T3, sr2lakptP3T, sr2lakptP3T2, sr2lakptP3TB, sr2lakptP3Tr,
      sr2lakptP3Tb, sr2lakptP3TT, sr2lakptShT, sr2lakptWsT, sr2lakptYbT, sr2lakptKyBT,
      sr2lakptKyL, sr2lakptLnK, sr2lakptKbETX, sr2lakptKbBTX, sr2lakptKbTc, sr2lakptBnT,
      sr2lakptPMT, sr2lakptPMTr, sr2lakptPMTdk, sr2lakptPCTM, sr2lakptPCT, sr2lakptPCRTM,
      sr2lakptPCRT, sr2lakptPKTM, sr2lakptPKT, sr2lakptPKBT, sr2h2qdptb_tys, Finset.sum_const,
      Finset.card_range, smul_eq_mul, sr2h2qdz_nTy]
    repeat' (with_reducible apply sr2h2qdx_add)
    all_goals rtm
  · calc sr2lakptPTTP n s J (sr2hrdLay M n)
        = sr2h2qdptbTPB n s J (sr2hrdLay M n) (sr2lakptPTB n s J (sr2hrdLay M n)) := rfl
      _ ≤ sr2h2qdptbTPB n s J (sr2hrdLay M n) (g n) :=
        sr2h2qdptb_TPB_mono _ _ _ _ (hgB n s hs |> fun h => (sr2h2qdptb_B_mono_J n s _
          (hJ.trans (sr2h2qdptb_Jmax_le n))).trans h)
      _ ≤ sr2h2qdptbTPB n (64 * n) J (sr2hrdLay M n) (g n) :=
        sr2h2qdptb_TPB_mono_nP _ _ _ _ hs
      _ ≤ sr2h2qdptbTPB n (64 * n) (sr2h2qccfhJmax n) (sr2hrdLay M n) (g n) :=
        sr2h2qdptb_TPB_mono_J _ _ _ _ hJ

end RateTPJ

theorem sr2h2qdptb_cellsJ (hM : 0 < M) (cP : Sr2lakLay → ℕ → List Stmt)
    (TP DP WP : ℕ → ℕ → ℕ → Sr2lakLay → ℕ) {J : ℕ → ℕ → ℕ} (hJ : sr2h2qdptbP J)
    (aD : sr2h2qdptbP fun n s => DP n s (J n s) (sr2hrdLay M n)) :
    sr2h2qdptbP fun n s => sr2lakptCCells (sr2lakptHX cP TP DP WP) n s (J n s) (sr2hrdLay M n) := by
  have a1 := sr2h2qdptb_nB hM
  have a2 := sr2h2qdptb_adX hM
  have a3 := sr2h2qdptb_adZ hM
  have a4 := sr2h2qdptb_aMO hM
  have a5 := sr2h2qdptb_aMF hM
  have a6 := sr2h2qdptb_rad hM
  have a7 := sr2h2qdptb_2mF hM
  have a8 := sr2h2qdptb_2mO hM
  have a9 := sr2h2qdptb_aRHO hM
  have a10 := sr2h2qdptb_aAP hM
  have a11 := sr2h2qdptb_aSP hM
  have a12 := sr2h2qdptb_aRL hM
  have a13 := sr2h2qdptb_aTP hM
  have a14 := sr2h2qdptb_aRT hM
  simp only [sr2lakptCCells, sr2lakptCSC, sr2lakptCNFO, sr2lakptCRKB, sr2lakptCCNT, sr2lakptCKEY,
    sr2lakptCMINO, sr2lakptCOXS, sr2lakptCRKA, sr2lakptCMINF, sr2lakptCFXS, sr2lakptCSH, sr2lakptCMT,
    sr2lakptCSBF, sr2lakptCSBO, sr2lakptCCTX, sr2lakptEnd2, sr2lakptEnd, sr2lakptTPEnd, sr2lakptCNF,
    sr2lakptCNO, sr2lakptCR, sr2lakptHX, sr2lakptHDH, Sr2lakLay.dIn]
  pbt


theorem sr2h2qdptb_wordJ (hM : 0 < M) (cP : Sr2lakLay → ℕ → List Stmt)
    (TP DP WP : ℕ → ℕ → ℕ → Sr2lakLay → ℕ) {J : ℕ → ℕ → ℕ} (hJ : sr2h2qdptbP J)
    (aW : sr2h2qdptbP fun n s => WP n s (J n s) (sr2hrdLay M n)) :
    sr2h2qdptbP fun n s => sr2lakptCWord (sr2lakptHX cP TP DP WP) n s (J n s) (sr2hrdLay M n) := by
  have a1 := sr2h2qdptb_nB hM
  have a2 := sr2h2qdptb_adX hM
  have a3 := sr2h2qdptb_adZ hM
  have a4 := sr2h2qdptb_aMO hM
  have a5 := sr2h2qdptb_aMF hM
  have a6 := sr2h2qdptb_rad hM
  have a7 := sr2h2qdptb_2mF hM
  have a8 := sr2h2qdptb_2mO hM
  have a9 := sr2h2qdptb_aRHO hM
  have a10 := sr2h2qdptb_aAP hM
  have a11 := sr2h2qdptb_aSP hM
  have a12 := sr2h2qdptb_aRL hM
  have a13 := sr2h2qdptb_aTP hM
  have a14 := sr2h2qdptb_aRT hM
  have a15 := sr2h2qdptb_aJT hM
  have a16 := sr2h2qdptb_aUS hM
  have a17 := sr2h2qdptb_aOS hM
  have a18 := sr2h2qdptb_aFS hM
  have a19 := sr2h2qdptb_aUT hM
  have a20 := sr2h2qdptb_aOT hM
  have a21 := sr2h2qdptb_aFT hM
  have a22 := sr2h2qdptb_2US hM
  have a23 := sr2h2qdptb_2UT hM
  have a24 := sr2h2qdptb_2RL hM
  have a25 := sr2h2qdptb_nU hM
  have a26 := sr2h2qdptb_RKr hM
  have a27 := sr2h2qdptb_17dX hM
  have a28 := sr2h2qdptb_17dZ hM
  have a29 := sr2h2qdptb_labS hM
  have a30 := sr2h2qdptb_labT hM
  simp only [sr2lakptCWord, sr2lakptCNF, sr2lakptCNO, sr2lakptCR, sr2lakptNoK, sr2lakptFoK,
    sr2lakptLQ, sr2lakptLF, sr2lakptLC, sr2lakptLR, sr2lakptLJ, sr2lakptHX, sr2lakptHWH,
    sr2lakptHWo, sr2lakptHWr, sr2lakptHWm, sr2lakptPKW, sr2lakptHPW, sr2lakptPKK, sr2lakptHK,
    sr2lakptKyW, sr2lakptKyK, Sr2lakLay.dIn]
  simp only [sr2h2qdptb_tys, Finset.sum_const, Finset.card_range, smul_eq_mul, sr2h2qdptb_prodHKW, sr2h2qccm_DKW, sr2h2qdz_nTy]
  pbt


theorem sr2h2qdptb_DP_mono_J (n s : ℕ) (lay : Sr2lakLay) {J J' : ℕ} (h : J ≤ J') :
    sr2lakptPTDP n s J lay ≤ sr2lakptPTDP n s J' lay := by
  unfold sr2lakptPTDP
  have := sr2h2qdptb_B_mono_J n s lay h
  omega

theorem sr2h2qdptb_WP_mono_J (n s : ℕ) (lay : Sr2lakLay) {J J' : ℕ} (h : J ≤ J') :
    sr2lakptPTWP n s J lay ≤ sr2lakptPTWP n s J' lay := by
  unfold sr2lakptPTWP
  dsimp only
  have := sr2h2qdptb_B_mono_J n s lay h
  omega

theorem sr2h2qdptb_timeJ (hM : 10 ^ 98 ≤ M) :
    ∃ C k : ℕ, ∀ n nSub J : ℕ, 0 < n → nSub ≤ 64 * n → J ≤ sr2h2qccfhJmax n →
      sr2lakptCTime (sr2lakptHX sr2lakptPTCode sr2lakptPTTP sr2lakptPTDP sr2lakptPTWP) n nSub J
        (sr2hrdLay M n) ≤ sr2plBudget C k (27 / 10) n := by
  have hM0 : 0 < M := by omega
  obtain ⟨g, hg, hb⟩ := sr2h2qdptb_rTPJ hM
  have hA := sr2h2qdx_mono (sr2h2qdptb_TA hM0) (show 0 ≤ 270 by norm_num)
  have hB := sr2h2qdx_mono (sr2h2qdptb_TB hM0) (show 0 ≤ 270 by norm_num)
  have hC := sr2h2qdx_mono (sr2h2qdptb_TC hM0) (show 46 ≤ 270 by norm_num)
  have hD := sr2h2qdx_mono (sr2h2qdptb_TD (cP := sr2lakptPTCode) (TP := sr2lakptPTTP)
    (DP := sr2lakptPTDP) (WP := sr2lakptPTWP) hM0) (show 143 ≤ 270 by norm_num)
  have hE := sr2h2qdx_mono (sr2h2qdptb_TE hM0) (show 0 ≤ 270 by norm_num)
  have hH := sr2h2qdx_mono (sr2h2qdptb_THJ hM0) (show 0 ≤ 270 by norm_num)
  have hS := sr2h2qdx_add (sr2h2qdx_add (sr2h2qdx_add (sr2h2qdx_add (sr2h2qdx_add (sr2h2qdx_add
    (sr2h2qdx_add hA hB) hC) hD) hE) hH) hg) (sr2h2qdx_const 270 200)
  obtain ⟨C, k, hCk⟩ := sr2h2qdx_budget hS (le_refl _)
  refine ⟨C, k, fun n nSub J hn hs hJ => (le_trans ?_ (hCk n hn))⟩
  have h1 := sr2h2qdptb_HTH_mono2 n (sr2hrdLay M n) hs hJ
  have h2 := hb n nSub J hn hs hJ
  unfold sr2lakptCTime
  simp only [sr2lakptHX]
  omega

theorem sr2h2qdptb_sizeJ (hM : 10 ^ 98 ≤ M) :
    ∃ A e : ℕ, ∀ n nSub J : ℕ, nSub ≤ 64 * n → J ≤ n * (nSub + 1) →
      sr2lakptCCells (sr2lakptHX sr2lakptPTCode sr2lakptPTTP sr2lakptPTDP sr2lakptPTWP) n nSub J
          (sr2hrdLay M n) +
        sr2lakptCWord (sr2lakptHX sr2lakptPTCode sr2lakptPTTP sr2lakptPTDP sr2lakptPTWP) n nSub J
          (sr2hrdLay M n) ≤ A * (n + 1) ^ e := by
  have hM0 : 0 < M := by omega
  have hJ : sr2h2qdptbP fun n s => n * (s + 1) :=
    sr2h2qdptbP_mul sr2h2qdptbP_n (sr2h2qdptbP_add sr2h2qdptbP_s (sr2h2qdptbP_const 1))
  have hB := sr2h2qdptb_pBJ hM (J := fun n s => n * (s + 1)) hJ
  have aD : sr2h2qdptbP fun n s => sr2lakptPTDP n s (n * (s + 1)) (sr2hrdLay M n) := by
    have a5 := sr2h2qdptb_aMF hM0
    have a6 := sr2h2qdptb_aMO hM0
    unfold sr2lakptPTDP sr2lakptPTTabs
    pbt
  have aW : sr2h2qdptbP fun n s => sr2lakptPTWP n s (n * (s + 1)) (sr2hrdLay M n) :=
    sr2h2qdptb_pWPJ hM hJ
  obtain ⟨A, e, h⟩ := sr2h2qdptbP_add
    (sr2h2qdptb_cellsJ hM0 sr2lakptPTCode sr2lakptPTTP sr2lakptPTDP sr2lakptPTWP hJ aD)
    (sr2h2qdptb_wordJ hM0 sr2lakptPTCode sr2lakptPTTP sr2lakptPTDP sr2lakptPTWP hJ aW)
  refine ⟨A, e, fun n nSub J hs hJ' => (le_trans ?_ (h n nSub hs))⟩
  exact Nat.add_le_add
    (sr2h2qdptb_cells_mono_J (fun n s J J' lay h => sr2h2qdptb_DP_mono_J n s lay h) n nSub _ hJ')
    (sr2h2qdptb_word_mono_J (fun n s J J' lay h => sr2h2qdptb_WP_mono_J n s lay h) n nSub _ hJ')

theorem sr2h2qccf_pts_ex (hM : 10 ^ 98 ≤ M) : ∃ X, Sr2h2qccfPts M X :=
  ⟨sr2lakptHX sr2lakptPTCode sr2lakptPTTP sr2lakptPTDP sr2lakptPTWP,
    sr2lakptH_coreSpec sr2lakptPT_ptH, sr2h2qdptb_timeJ hM, sr2h2qdptb_sizeJ hM⟩

end APSPResearch.Modular.SharedRows

end
end

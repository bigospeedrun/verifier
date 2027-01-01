module

public import Submission.M10
public import Submission.M134
public import Submission.M142
public import Submission.M147
public import Submission.M160
public import Submission.M166
public import Submission.M167
public import Submission.M188
public import Submission.M195
public meta import Submission.M3
public import Submission.M348
public import Submission.M349
public import Submission.M360
public meta import Submission.M8
set_option autoImplicit true
set_option maxHeartbeats 800000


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
# W16(a) affine kind RAM, class tests: the Ws writer of a block (`ModSr2LayAffineKindRamQNWs`)

Prefix `sr2lakqn` (E4c). `sr2lakqnWsBody iFr iCst iFL iDL iJL` writes the encoded coordinate laws
`sr2lakqnWsE w` of a block at `OUT` (triples, `sr2lakqnTripL`), by eleven calls of the segment
writers (`QNFr`, `QNWsP`). Contract: `sr2lakqnWs_meets`. With `w = sr2lakqnWPOf lay τ pre β` the
list is `(sr2lakqbWs lay τ pre β).map sr2lakqnEnc` (`sr2lakqn_ws_enc`, `QNWsL`).

Args (`sr2lakqnWsArgs`): `0 nF, 1 nF!, 2 nO, 3 nO!, 4 R, 5 R/nF!, 6 R/nO!, 7 R/272, 8 LP, 9 FR,
10 FRb, 11 FDb, 12 [eqF], 13 ORb, 14 ODb, 15 [eqO], 16 dX, 17 DXA, 18 b0E, 19 ap, 20 APRA,
21 APDA, 22 tp, 23 TPRA, 24 TPDA, 25 nJ, 26 offnJ, 27 SPRA, 28 SPDA, 29 OffT, 30 rho, 31 PWA,
32 dIn, 33 b0P, 34 OUT`. Locals `35 o` (output pointer), `36 r`.
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

/-! ## 1. Triples of a list -/

/-- Memory `μ` with the triples of the list `L` at `OUT`. -/
def sr2lakqnTripL (L : List (ℕ × ℕ × ℕ)) (OUT : ℕ) (μ : ℕ → ℤ) : ℕ → ℤ :=
  sr2lakqnTrip (fun j => L.getD j default) OUT L.length μ

theorem sr2lakqn_tripL_nil (OUT : ℕ) (μ : ℕ → ℤ) : sr2lakqnTripL [] OUT μ = μ :=
  sr2lakqn_trip_zero _ _ _

theorem sr2lakqn_trip_congr {f g : ℕ → ℕ × ℕ × ℕ} {OUT n : ℕ} (μ : ℕ → ℤ)
    (h : ∀ j < n, f j = g j) : sr2lakqnTrip f OUT n μ = sr2lakqnTrip g OUT n μ := by
  funext x; simp only [sr2lakqnTrip]
  by_cases h1 : OUT ≤ x ∧ x < OUT + 3 * n
  · rw [if_pos h1, if_pos h1, h _ (by omega)]
  · rw [if_neg h1, if_neg h1]

/-- **One more segment.** -/
theorem sr2lakqn_tripL_seg (L : List (ℕ × ℕ × ℕ)) (g g' : ℕ → ℕ × ℕ × ℕ) (n o OUT : ℕ)
    (μ : ℕ → ℤ) (ho : o = OUT + 3 * L.length) (hg : ∀ j < n, g j = g' j) :
    sr2lakqnTrip g o n (sr2lakqnTripL L OUT μ) =
      sr2lakqnTripL (L ++ (List.range n).map g') OUT μ := by
  subst ho
  unfold sr2lakqnTripL
  rw [← sr2lakqn_trip_list]
  simp only [List.length_map, List.length_range]
  refine sr2lakqn_trip_congr _ fun j hj => ?_
  rw [hg j hj, List.getD_eq_getElem _ _ (by simpa using hj)]
  simp

theorem sr2lakqn_tripL_out {L : List (ℕ × ℕ × ℕ)} {OUT : ℕ} {μ : ℕ → ℤ} {x : ℕ}
    (hx : x < OUT ∨ OUT + 3 * L.length ≤ x) : sr2lakqnTripL L OUT μ x = μ x :=
  sr2lakqn_trip_out _ _ _ _ _ hx

theorem sr2lakqn_tripL_rd {L : List (ℕ × ℕ × ℕ)} {OUT nC X n : ℕ} {μ : ℕ → ℤ} {f : ℕ → ℕ}
    (hL : L.length ≤ nC) (hd : X + n ≤ OUT ∨ OUT + 3 * nC ≤ X) (h : ∀ j < n, μ (X + j) = f j) :
    ∀ j < n, sr2lakqnTripL L OUT μ (X + j) = f j := fun j hj => by
  rw [sr2lakqn_tripL_out (by omega), h j hj]

/-! ## 2. The procedure -/

/-- **The Ws writer.** -/
def sr2lakqnWsBody (iFr iCst iFL iDL iJL : ℕ) : Stmt :=
  .set 35 (v 34) ;;
  .call iFr [v 0, v 1, v 10, v 8, v 9, v 4, v 5, v 7, v 35] 36 ;;
  .set 35 (v 35 +' v 0 +' v 0 +' v 0 +' k 3) ;;
  .ite (v 12 =' k 0) (.call iFr [v 0, v 1, v 11, v 8, v 9, v 4, v 5, v 7, v 35] 36)
    (.call iCst [v 0 +' k 1, k 1, k 0, v 4, v 35] 36) ;;
  .set 35 (v 35 +' v 0 +' v 0 +' v 0 +' k 3) ;;
  .call iCst [k 1, k 1, v 12, k 1, v 35] 36 ;;
  .set 35 (v 35 +' k 3) ;;
  .call iFr [v 2, v 3, v 13, v 8, v 9, v 4, v 6, v 7, v 35] 36 ;;
  .set 35 (v 35 +' v 2 +' v 2 +' v 2 +' k 3) ;;
  .ite (v 15 =' k 0) (.call iFr [v 2, v 3, v 14, v 8, v 9, v 4, v 6, v 7, v 35] 36)
    (.call iCst [v 2 +' k 1, k 1, k 0, v 4, v 35] 36) ;;
  .set 35 (v 35 +' v 2 +' v 2 +' v 2 +' k 3) ;;
  .call iCst [k 1, k 1, v 15, k 1, v 35] 36 ;;
  .set 35 (v 35 +' k 3) ;;
  .call iFL [v 0, v 16, v 17, v 18, v 16, v 8, v 9, v 35] 36 ;;
  .set 35 (v 35 +' v 0 +' v 0 +' v 0) ;;
  .call iDL [v 19, v 20, v 21, v 35] 36 ;;
  .set 35 (v 35 +' v 19 +' v 19 +' v 19) ;;
  .call iDL [v 22, v 23, v 24, v 35] 36 ;;
  .set 35 (v 35 +' v 22 +' v 22 +' v 22) ;;
  .call iJL [v 25, v 26, v 16, v 17, v 27, v 28, v 29, v 8, v 9, v 35] 36 ;;
  .set 35 (v 35 +' v 25 +' v 25 +' v 25) ;;
  .call iFL [v 30, v 32, v 31, v 33, v 32, v 8, v 9, v 35] 36 ;;
  .set 0 (k 0)

/-- `[b]` as a number. -/
def sr2lakqnB (b : Bool) : ℕ := if b then 1 else 0

/-- The arguments of the Ws writer. -/
def sr2lakqnWsArgs (w : Sr2lakqnWP) (FR DXA b0E APRA APDA TPRA TPDA SPRA SPDA PWA b0P OUT : ℕ) :
    List ℤ :=
  [(w.nF : ℤ), (Nat.factorial w.nF : ℤ), (w.nO : ℤ), (Nat.factorial w.nO : ℤ), (w.R : ℤ),
    ((w.R / Nat.factorial w.nF : ℕ) : ℤ), ((w.R / Nat.factorial w.nO : ℕ) : ℤ),
    ((w.R / 272 : ℕ) : ℤ), (w.LP : ℤ), (FR : ℤ), (w.FRb : ℤ), (w.FDb : ℤ),
    (sr2lakqnB w.eqF : ℤ), (w.ORb : ℤ), (w.ODb : ℤ), (sr2lakqnB w.eqO : ℤ), (w.dX : ℤ),
    (DXA : ℤ), (b0E : ℤ), (w.ap : ℤ), (APRA : ℤ), (APDA : ℤ), (w.tp : ℤ), (TPRA : ℤ),
    (TPDA : ℤ), (w.nJ : ℤ), (w.offnJ : ℤ), (SPRA : ℤ), (SPDA : ℤ), (w.OffT : ℤ), (w.rho : ℤ),
    (PWA : ℤ), (w.dIn : ℤ), (b0P : ℤ), (OUT : ℤ)]

/-- Time of the Ws writer. -/
def sr2lakqnWsT (w : Sr2lakqnWP) (Rb : ℕ) : ℕ :=
  2 * sr2lakqnFrT w.nF Rb + 2 * sr2lakqnFrT w.nO Rb + sr2lakqnCstT (w.nF + 1) +
    sr2lakqnCstT (w.nO + 1) + 2 * sr2lakqnCstT 1 + sr2lakqnFLT w.nF w.dX Rb + sr2lakqnDLT w.ap +
    sr2lakqnDLT w.tp + sr2lakqnJLT w.nJ w.dX Rb + sr2lakqnFLT w.rho w.dIn Rb + 1000

/-- The word bound of the Ws writer. -/
def sr2lakqnWsW (w : Sr2lakqnWP) (Rb b0E b0P : ℕ) : ℕ :=
  Rb + w.R + Nat.factorial w.nF + Nat.factorial w.nO + w.FRb + w.FDb + w.ORb + w.ODb + w.nF +
    w.nO + 257 * w.dX + 257 * w.dIn + b0E + w.nF * w.dX + w.OffT + (w.offnJ + w.nJ) * w.dX +
    b0P + w.rho * w.dIn + w.ap + w.tp + w.nJ + 1000


/-! ## 3. The second frame: `D` frame or constants -/

section Alt

variable {lim : Limits} {P : Program} {iFr iCst iDiv d : ℕ}

/-- `x ≤ y ≤ W` for casts. -/
private theorem sr2lakqn_ab {x y : ℕ} {W : ℤ} (h : x ≤ y) (hy : ((y : ℕ) : ℤ) ≤ W) :
    |((x : ℕ) : ℤ)| ≤ W := by
  rw [abs_of_nonneg (Int.natCast_nonneg x)]; exact le_trans (Int.ofNat_le.2 h) hy

private theorem sr2lakqn_cl {x y : ℕ} {W : ℤ} (h : x ≤ y) (hy : ((y : ℕ) : ℤ) ≤ W) :
    ((x : ℕ) : ℤ) ≤ W := le_trans (Int.ofNat_le.2 h) hy

section Gv

variable {lim : Limits}

private theorem sr2lakqn_gc {σ : State} {c : ℕ} (h : ((c : ℕ) : ℤ) ≤ lim.word) :
    (k c).Gives lim σ (c : ℤ) := ⟨h, rfl⟩

/-- A branch whose test holds. -/
private theorem sr2lakqn_iteT {P : Program} {d : ℕ} {σ : State} {c : Cond} {s₁ s₂ : Stmt} {T : ℕ}
    {Q : State → Prop} (hc : c.Holds σ) (hs : c.Safe lim σ) (h : Ends lim P d s₁ σ T Q) :
    Ends lim P d (.ite c s₁ s₂) σ (c.cost + 1 + T) Q :=
  Ends.iteLast (fun _ => by rw [Nat.add_sub_cancel_left]; exact h) (fun h' => absurd hc h') hs
    (Nat.le_add_right _ _)

/-- A branch whose test fails. -/
private theorem sr2lakqn_iteF {P : Program} {d : ℕ} {σ : State} {c : Cond} {s₁ s₂ : Stmt} {T : ℕ}
    {Q : State → Prop} (hc : ¬ c.Holds σ) (hs : c.Safe lim σ) (h : Ends lim P d s₂ σ T Q) :
    Ends lim P d (.ite c s₁ s₂) σ (c.cost + 1 + T) Q :=
  Ends.iteLast (fun h' => absurd h' hc) (fun _ => by rw [Nat.add_sub_cancel_left]; exact h) hs
    (Nat.le_add_right _ _)

/-- Arguments that are locals. -/
private theorem sr2lakqn_va {σ : State} (xs : List ℕ) {vals : List ℤ}
    (hv : (xs.map Expr.var).map (·.val σ) = vals) :
    (∀ e ∈ xs.map Expr.var, e.Safe lim σ) ∧ (xs.map Expr.var).map (·.val σ) = vals :=
  ⟨fun e he => by obtain ⟨x, -, rfl⟩ := List.mem_map.1 he; trivial, hv⟩

private theorem sr2lakqn_l9 {a1 a2 a3 a4 a5 a6 a7 a8 a9 b1 b2 b3 b4 b5 b6 b7 b8 b9 : ℤ}
    (h1 : a1 = b1) (h2 : a2 = b2) (h3 : a3 = b3) (h4 : a4 = b4) (h5 : a5 = b5) (h6 : a6 = b6)
    (h7 : a7 = b7) (h8 : a8 = b8) (h9 : a9 = b9) :
    [a1, a2, a3, a4, a5, a6, a7, a8, a9] = [b1, b2, b3, b4, b5, b6, b7, b8, b9] := by
  subst h1 h2 h3 h4 h5 h6 h7 h8 h9; rfl

/-- The arguments of the constants call of the second frame. -/
private theorem sr2lakqn_vaA {σ : State} {i0 n R OUT : ℕ} (h0 : σ.loc i0 = (n : ℤ))
    (h4 : σ.loc 4 = (R : ℤ)) (h35 : σ.loc 35 = (OUT : ℤ)) (hc : (100 : ℤ) ≤ lim.word)
    (hn : (((n + 1 : ℕ) : ℕ) : ℤ) ≤ lim.word) :
    (∀ e ∈ [v i0 +' k 1, k 1, k 0, v 4, v 35], e.Safe lim σ) ∧
      [v i0 +' k 1, k 1, k 0, v 4, v 35].map (·.val σ) =
        [((n + 1 : ℕ) : ℤ), ((1 : ℕ) : ℤ), ((0 : ℕ) : ℤ), (R : ℤ), (OUT : ℤ)] := by
  have h1 : ((1 : ℕ) : ℤ) ≤ lim.word := by push_cast; omega
  have h0' : ((0 : ℕ) : ℤ) ≤ lim.word := by push_cast; omega
  refine ⟨List.forall_mem_cons.2 ⟨⟨trivial, h1, ?_⟩, List.forall_mem_cons.2 ⟨h1,
    List.forall_mem_cons.2 ⟨h0', List.forall_mem_cons.2 ⟨trivial, List.forall_mem_cons.2
      ⟨trivial, fun _ h => nomatch h⟩⟩⟩⟩⟩, ?_⟩
  · show |σ.loc i0 + ((1 : ℕ) : ℤ)| ≤ lim.word
    rw [h0]; exact sr2lakqn_ab le_rfl hn
  · show [σ.loc i0 + ((1 : ℕ) : ℤ), _, _, σ.loc 4, σ.loc 35] = _
    rw [h0, h4, h35]; rfl

private theorem sr2lakqn_wle' {x W : ℕ} (h : x ≤ W) (hw : ((W : ℕ) : ℤ) + lim.space ≤ lim.word) :
    ((x : ℕ) : ℤ) + lim.space ≤ lim.word := by
  have : ((x : ℕ) : ℤ) ≤ (W : ℤ) := by exact_mod_cast h
  omega

private theorem sr2lakqn_n1 {n OUT S : ℕ} (h : OUT + 3 * (n + 1) ≤ S) : n + 1 ≤ S := by omega

private theorem sr2lakqn_tA (x y A B : ℕ) (h : x + y ≤ 60) : x + (y + A) ≤ A + B + 60 := by omega
private theorem sr2lakqn_tB (x y A B : ℕ) (h : x + y ≤ 60) : x + (y + B) ≤ A + B + 60 := by omega
private theorem sr2lakqn_w10 (a b c d e : ℕ) : 1 + 0 + b ≤ a + b + c + d + e + 400 := by omega

end Gv

/-- The second frame of a pair: the frame laws at `base`, or `n + 1` triples `(1, 0, R)` if the
flag `eq` is set. -/
theorem sr2lakqn_ws_alt (hfr : P[iFr]? = some (sr2lakqnFrBody iDiv))
    (hcst : P[iCst]? = some sr2lakqnCstBody) (hdiv : P[iDiv]? = some srDivNatBody)
    (hstd : Std lim) {l : List ℤ} {μ0 : ℕ → ℤ} {i0 i1 ib iq ie : ℕ} (eq : Bool)
    {n base LP FR R OUT Rb : ℕ} (prd : ℕ → ℕ)
    (h0 : frame l i0 = n) (h1 : frame l i1 = (Nat.factorial n : ℤ)) (hb : frame l ib = base)
    (h8 : frame l 8 = LP) (h9 : frame l 9 = FR) (h4 : frame l 4 = R)
    (hq : frame l iq = ((R / Nat.factorial n : ℕ) : ℤ)) (h7 : frame l 7 = ((R / 272 : ℕ) : ℤ))
    (h35 : frame l 35 = OUT) (he : frame l ie = (sr2lakqnB eq : ℤ))
    (hpre : ∀ j < LP, μ0 (FR + j) = prd j) (hRb : ∀ j < LP, prd j ≤ Rb)
    (hsF : FR + LP ≤ lim.space) (hsO : OUT + 3 * (n + 1) ≤ lim.space)
    (hdj : FR + LP ≤ OUT ∨ OUT + 3 * (n + 1) ≤ FR)
    (hw : ((Rb + R + Nat.factorial n + base + n + 400 : ℕ) : ℤ) + lim.space ≤ lim.word)
    (hd : d + 2 < lim.depth) :
    Ends lim P d (.ite (v ie =' k 0)
        (.call iFr [v i0, v i1, v ib, v 8, v 9, v 4, v iq, v 7, v 35] 36)
        (.call iCst [v i0 +' k 1, k 1, k 0, v 4, v 35] 36)) ⟨frame l, μ0⟩
      (sr2lakqnFrT n Rb + sr2lakqnCstT (n + 1) + 60)
      (fun σ' => σ' = ⟨frame (setLocal l 36 0), sr2lakqnTrip (fun j =>
        if eq then ((1, 0, R) : ℕ × ℕ × ℕ) else sr2lakqnFrF prd LP R n base j) OUT (n + 1) μ0⟩) := by
  have hsw := hstd.space_le
  have hc100 := hstd.const_le
  have hk0 : ((0 : ℕ) : ℤ) ≤ lim.word := by push_cast; omega
  have hd0 : d < lim.depth := Nat.lt_of_le_of_lt (Nat.le_add_right d 2) hd
  cases eq
  · refine Ends.mono (sr2lakqn_iteT he ⟨trivial, hk0⟩
      (RamLib.Ends.listCallLast (sr2lakqnFr_meets (d := d + 1) hfr hdiv hstd prd
        hpre hRb hsF hsO hdj hw hd) hd0
        (sr2lakqn_va [i0, i1, ib, 8, 9, 4, iq, 7, 35] (sr2lakqn_l9 h0 h1 hb h8 h9 h4 hq h7 h35))
        (fun r μ' h => by obtain ⟨rfl, rfl⟩ := h; rfl)))
      (sr2lakqn_tA _ _ _ _ (Nat.le_of_ble_eq_true rfl)) (fun _ h => h)
  · refine Ends.mono (sr2lakqn_iteF (fun h => absurd (he.symm.trans h)
      (by decide : ((sr2lakqnB true : ℕ) : ℤ) ≠ ((0 : ℕ) : ℤ))) ⟨trivial, hk0⟩
      (RamLib.Ends.listCallLast (sr2lakqnCst_meets (d := d + 1) (n := n + 1) (a := 1) (b := 0)
        (c := R) hcst hstd hsO (sr2lakqn_wle' (sr2lakqn_w10 _ _ _ _ _) hw)) hd0
        (sr2lakqn_vaA h0 h4 h35 hc100 (sr2lakqn_cl (sr2lakqn_n1 hsO) hsw))
        (fun r μ' h => by obtain ⟨rfl, rfl⟩ := h; rfl)))
      (sr2lakqn_tB _ _ _ _ (Nat.le_of_ble_eq_true rfl)) (fun _ h => h)

end Alt

/-! ## 4. Steps of the contract -/

section Steps

variable {lim : Limits} {P : Program} {d : ℕ}

/-- A call with result `0` that writes a segment of triples behind the list `L`. -/
private theorem sr2lakqn_stC {p x : ℕ} {args : List Expr} {vals : List ℤ} {T' T : ℕ}
    {l : List ℤ} {L : List (ℕ × ℕ × ℕ)} {g g' : ℕ → ℕ × ℕ × ℕ} {n o OUT : ℕ} {μ : ℕ → ℤ}
    {s : Stmt} {Q : State → Prop}
    (hp : Meets lim P p (d + 1) vals (sr2lakqnTripL L OUT μ) T' fun r μ' =>
      r = 0 ∧ μ' = sr2lakqnTrip g o n (sr2lakqnTripL L OUT μ))
    (hd : d < lim.depth)
    (ha : (∀ e ∈ args, e.Safe lim ⟨frame l, sr2lakqnTripL L OUT μ⟩) ∧
      args.map (·.val ⟨frame l, sr2lakqnTripL L OUT μ⟩) = vals)
    (ho : o = OUT + 3 * L.length) (hg : ∀ j < n, g j = g' j)
    (h : Ends lim P d s ⟨frame (setLocal l x 0),
      sr2lakqnTripL (L ++ (List.range n).map g') OUT μ⟩ T Q) :
    Ends lim P d (.call p args x ;; s) ⟨frame l, sr2lakqnTripL L OUT μ⟩
      ((args.map Expr.cost).sum + 2 + T' + T) Q :=
  RamLib.Ends.listCall hp hd ha fun r μ' hR => by
    rw [hR.1, hR.2, sr2lakqn_tripL_seg L g g' n o OUT μ ho hg]; exact h

/-- A piece that writes a segment of triples behind the list `L` and sets `36` to `0`. -/
private theorem sr2lakqn_stP {s₁ s : Stmt} {T₁ T : ℕ} {l : List ℤ} {L : List (ℕ × ℕ × ℕ)}
    {g g' : ℕ → ℕ × ℕ × ℕ} {n o OUT : ℕ} {μ : ℕ → ℤ} {Q : State → Prop}
    (h₁ : Ends lim P d s₁ ⟨frame l, sr2lakqnTripL L OUT μ⟩ T₁ fun σ' =>
      σ' = ⟨frame (setLocal l 36 0), sr2lakqnTrip g o n (sr2lakqnTripL L OUT μ)⟩)
    (ho : o = OUT + 3 * L.length) (hg : ∀ j < n, g j = g' j)
    (h : Ends lim P d s ⟨frame (setLocal l 36 0),
      sr2lakqnTripL (L ++ (List.range n).map g') OUT μ⟩ T Q) :
    Ends lim P d (s₁ ;; s) ⟨frame l, sr2lakqnTripL L OUT μ⟩ (T₁ + T) Q :=
  RamLib.Ends.listPiece h₁ fun σ' hσ => by
    rw [hσ, sr2lakqn_tripL_seg L g g' n o OUT μ ho hg]; exact h

private theorem sr2lakqn_st0 {s : Stmt} {T : ℕ} {l : List ℤ} {OUT : ℕ} {μ : ℕ → ℤ}
    {Q : State → Prop} (h : Ends lim P d s ⟨frame l, sr2lakqnTripL [] OUT μ⟩ T Q) :
    Ends lim P d s ⟨frame l, μ⟩ T Q := by
  rwa [sr2lakqn_tripL_nil] at h

/-- The arguments of a flag triple. -/
private theorem sr2lakqn_vaC {σ : State} {y : ℕ} (hc : (100 : ℤ) ≤ lim.word) {vals : List ℤ}
    (hv : [k 1, k 1, v y, k 1, v 35].map (·.val σ) = vals) :
    (∀ e ∈ [k 1, k 1, v y, k 1, v 35], e.Safe lim σ) ∧
      [k 1, k 1, v y, k 1, v 35].map (·.val σ) = vals :=
  have h1 : ((1 : ℕ) : ℤ) ≤ lim.word := le_trans (by decide) hc
  ⟨List.forall_mem_cons.2 ⟨h1, List.forall_mem_cons.2 ⟨h1, List.forall_mem_cons.2 ⟨trivial,
    List.forall_mem_cons.2 ⟨h1, List.forall_mem_cons.2 ⟨trivial, fun _ h => nomatch h⟩⟩⟩⟩⟩, hv⟩

private theorem sr2lakqn_g33 {σ : State} {x a o n c : ℕ} (hx : σ.loc x = (o : ℤ))
    (ha : σ.loc a = (n : ℤ)) (hb : ((o + n + n + n + c : ℕ) : ℤ) ≤ lim.word) :
    (v x +' v a +' v a +' v a +' k c).Gives lim σ ((o + n + n + n + c : ℕ) : ℤ) :=
  RamLib.gives_add (z := ((o + n + n + n + c : ℕ) : ℤ))
    (RamLib.gives_add (z := ((o + n + n + n : ℕ) : ℤ))
      (RamLib.gives_add (z := ((o + n + n : ℕ) : ℤ))
        (RamLib.gives_add (z := ((o + n : ℕ) : ℤ)) (RamLib.gives_var hx) (RamLib.gives_var ha) rfl
          (sr2lakqn_ab (Nat.le_trans (Nat.le_add_right _ n)
            (Nat.le_trans (Nat.le_add_right _ n) (Nat.le_add_right _ c))) hb))
        (RamLib.gives_var ha) rfl
        (sr2lakqn_ab (Nat.le_trans (Nat.le_add_right _ n) (Nat.le_add_right _ c)) hb))
      (RamLib.gives_var ha) rfl (sr2lakqn_ab (Nat.le_add_right _ c) hb))
    (sr2lakqn_gc (sr2lakqn_cl (Nat.le_add_left c _) hb)) rfl (sr2lakqn_ab le_rfl hb)

private theorem sr2lakqn_g3 {σ : State} {x a o n : ℕ} (hx : σ.loc x = (o : ℤ))
    (ha : σ.loc a = (n : ℤ)) (hb : ((o + n + n + n : ℕ) : ℤ) ≤ lim.word) :
    (v x +' v a +' v a +' v a).Gives lim σ ((o + n + n + n : ℕ) : ℤ) :=
  RamLib.gives_add (z := ((o + n + n + n : ℕ) : ℤ))
    (RamLib.gives_add (z := ((o + n + n : ℕ) : ℤ))
      (RamLib.gives_add (z := ((o + n : ℕ) : ℤ)) (RamLib.gives_var hx) (RamLib.gives_var ha) rfl
        (sr2lakqn_ab (Nat.le_trans (Nat.le_add_right _ n) (Nat.le_add_right _ n)) hb))
      (RamLib.gives_var ha) rfl (sr2lakqn_ab (Nat.le_add_right _ n) hb))
    (RamLib.gives_var ha) rfl (sr2lakqn_ab le_rfl hb)

private theorem sr2lakqn_gk {σ : State} {x o c : ℕ} (hx : σ.loc x = (o : ℤ))
    (hb : ((o + c : ℕ) : ℤ) ≤ lim.word) :
    (v x +' k c).Gives lim σ ((o + c : ℕ) : ℤ) :=
  RamLib.gives_add (z := ((o + c : ℕ) : ℤ)) (RamLib.gives_var hx)
    (sr2lakqn_gc (sr2lakqn_cl (Nat.le_add_left c _) hb)) rfl (sr2lakqn_ab le_rfl hb)

private theorem sr2lakqn_gk0 {σ : State} (hc : (100 : ℤ) ≤ lim.word) :
    (k 0).Gives lim σ ((0 : ℕ) : ℤ) := sr2lakqn_gc (le_trans (by decide) hc)

private theorem sr2lakqn_wd {o m N : ℕ} (hm : o + 3 * m = N) (hs : N ≤ lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) : ((o : ℕ) : ℤ) ≤ lim.word := by
  have : ((o : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast (show o ≤ lim.space by omega)
  omega

private theorem sr2lakqn_wle {x W : ℕ} (h : x ≤ W) (hw : ((W : ℕ) : ℤ) + lim.space ≤ lim.word) :
    ((x : ℕ) : ℤ) + lim.space ≤ lim.word := by
  have : ((x : ℕ) : ℤ) ≤ (W : ℤ) := by exact_mod_cast h
  omega

end Steps

private theorem sr2lakqn_nx {L : List (ℕ × ℕ × ℕ)} (g : ℕ → ℕ × ℕ × ℕ) {o o' n m OUT N : ℕ}
    (ho : o = OUT + 3 * L.length) (hm : o + 3 * (n + m) = N) (h' : o' = o + 3 * n) :
    o' = OUT + 3 * (L ++ (List.range n).map g).length ∧ o' + 3 * m = N := by
  subst h'
  simp only [List.length_append, List.length_map, List.length_range]
  constructor <;> omega

private theorem sr2lakqn_sp {o n m N S : ℕ} (hm : o + 3 * (n + m) = N) (hs : N ≤ S) :
    o + 3 * n ≤ S := by omega

private theorem sr2lakqn_dj {L : List (ℕ × ℕ × ℕ)} {X m' o n m OUT nC : ℕ}
    (h : X + m' ≤ OUT ∨ OUT + 3 * nC ≤ X) (ho : o = OUT + 3 * L.length)
    (hm : o + 3 * (n + m) = OUT + 3 * nC) : X + m' ≤ o ∨ o + 3 * n ≤ X := by omega

private theorem sr2lakqn_lc {L : List (ℕ × ℕ × ℕ)} {o n m OUT nC : ℕ}
    (ho : o = OUT + 3 * L.length) (hm : o + 3 * (n + m) = OUT + 3 * nC) : L.length ≤ nC := by
  omega

private theorem sr2lakqn_e33 (o n : ℕ) : o + n + n + n + 3 = o + 3 * (n + 1) := by omega
private theorem sr2lakqn_e3 (o n : ℕ) : o + n + n + n = o + 3 * n := by omega
private theorem sr2lakqn_e3k (o : ℕ) : o + 3 = o + 3 * 1 := rfl

private theorem sr2lakqn_m1 (w : Sr2lakqnWP) (OUT : ℕ) :
    OUT + 3 * ((w.nF + 1) + ((w.nF + 1) + (1 + ((w.nO + 1) + ((w.nO + 1) + (1 + (w.nF +
      (w.ap + (w.tp + (w.nJ + (w.rho + 0))))))))))) = OUT + 3 * (sr2lakqnWsE w).length := by
  rw [sr2lakqn_wsE_length]; omega

private theorem sr2lakqnB_le (b : Bool) : sr2lakqnB b ≤ 1 := by cases b <;> decide

section WB

variable (w : Sr2lakqnWP) (Rb b0E b0P : ℕ)

private theorem sr2lakqn_wF {base : ℕ} (hb : base = w.FRb ∨ base = w.FDb) :
    Rb + w.R + Nat.factorial w.nF + base + w.nF + 400 ≤ sr2lakqnWsW w Rb b0E b0P := by
  unfold sr2lakqnWsW; omega

private theorem sr2lakqn_wO {base : ℕ} (hb : base = w.ORb ∨ base = w.ODb) :
    Rb + w.R + Nat.factorial w.nO + base + w.nO + 400 ≤ sr2lakqnWsW w Rb b0E b0P := by
  unfold sr2lakqnWsW; omega

private theorem sr2lakqn_wC {b : ℕ} (hb : b ≤ 1) : 1 + b + 1 ≤ sr2lakqnWsW w Rb b0E b0P := by
  unfold sr2lakqnWsW; omega

private theorem sr2lakqn_wE :
    256 * w.dX + Rb + b0E + w.nF * w.dX + w.dX + 100 ≤ sr2lakqnWsW w Rb b0E b0P := by
  unfold sr2lakqnWsW; omega

private theorem sr2lakqn_wP :
    256 * w.dIn + Rb + b0P + w.rho * w.dIn + w.dIn + 100 ≤ sr2lakqnWsW w Rb b0E b0P := by
  unfold sr2lakqnWsW; omega

private theorem sr2lakqn_wJ :
    256 * w.dX + Rb + w.OffT + (w.offnJ + w.nJ) * w.dX + w.dX + 200 ≤ sr2lakqnWsW w Rb b0E b0P := by
  unfold sr2lakqnWsW; omega

end WB

private theorem sr2lakqn_hgE (w : Sr2lakqnWP) {b0E n : ℕ} (hb0E : b0E = w.offnF * w.dX) :
    ∀ j < n, sr2lakqnFL w.dxd w.prd w.dX (b0E + j * w.dX) w.LP 0 =
      sr2lakqnFL w.dxd w.prd w.dX ((w.offnF + j) * w.dX) w.LP 0 := fun j _ => by
  rw [hb0E, Nat.add_mul]

private theorem sr2lakqn_hgP (w : Sr2lakqnWP) {b0P n : ℕ} (hb0P : b0P = w.OffP + w.offrho * w.dIn) :
    ∀ j < n, sr2lakqnFL w.pw w.prd w.dIn (b0P + j * w.dIn) w.LP 0 =
      sr2lakqnFL w.pw w.prd w.dIn (w.OffP + (w.offrho + j) * w.dIn) w.LP 0 := fun j _ => by
  rw [hb0P, Nat.add_mul, Nat.add_assoc]

private theorem sr2lakqn_time0 (F G CF CG C1 E DA DT J PO : ℕ) :
    1 + 1 + (9 + 2 + F + (9 + 1 + (F + CF + 60 + (9 + 1 + (5 + 2 + C1 + (3 + 1 +
      (9 + 2 + G + (9 + 1 + (G + CG + 60 + (9 + 1 + (5 + 2 + C1 + (3 + 1 + (8 + 2 + E +
      (7 + 1 + (4 + 2 + DA + (7 + 1 + (4 + 2 + DT + (7 + 1 + (10 + 2 + J + (7 + 1 +
      (8 + 2 + PO + (1 + 1)))))))))))))))))))))) ≤
      2 * F + 2 * G + CF + CG + 2 * C1 + E + DA + DT + J + PO + 1000 := by
  omega

private theorem sr2lakqn_as11 {α : Type} (A1 A2 A3 A4 A5 A6 A7 A8 A9 A10 A11 : List α) :
    [] ++ A1 ++ A2 ++ A3 ++ A4 ++ A5 ++ A6 ++ A7 ++ A8 ++ A9 ++ A10 ++ A11 =
      A1 ++ A2 ++ A3 ++ (A4 ++ A5 ++ A6) ++ A7 ++ (A8 ++ A9) ++ (A10 ++ A11) := by
  rw [List.nil_append, List.append_assoc _ A10 A11, List.append_assoc _ A8 A9,
    List.append_assoc (A1 ++ A2 ++ A3) A4 A5, List.append_assoc (A1 ++ A2 ++ A3) (A4 ++ A5) A6]

/-- The offsets of the segments. -/
private def sr2lakqnE1 (w : Sr2lakqnWP) (OUT : ℕ) :=
  sr2lakqn_nx (sr2lakqnFrF w.prd w.LP w.R w.nF w.FRb)
    (show OUT = OUT + 3 * ([] : List (ℕ × ℕ × ℕ)).length from rfl) (sr2lakqn_m1 w OUT) (sr2lakqn_e33 _ _)
private def sr2lakqnE2 (w : Sr2lakqnWP) (OUT : ℕ) :=
  sr2lakqn_nx (fun j => if w.eqF then ((1, 0, w.R) : ℕ × ℕ × ℕ) else
    sr2lakqnFrF w.prd w.LP w.R w.nF w.FDb j) (sr2lakqnE1 w OUT).1 (sr2lakqnE1 w OUT).2
    (sr2lakqn_e33 _ _)
private def sr2lakqnE3 (w : Sr2lakqnWP) (OUT : ℕ) :=
  sr2lakqn_nx (fun _ => ((1, sr2lakqnB w.eqF, 1) : ℕ × ℕ × ℕ)) (sr2lakqnE2 w OUT).1
    (sr2lakqnE2 w OUT).2 (sr2lakqn_e3k _)
private def sr2lakqnE4 (w : Sr2lakqnWP) (OUT : ℕ) :=
  sr2lakqn_nx (sr2lakqnFrF w.prd w.LP w.R w.nO w.ORb) (sr2lakqnE3 w OUT).1 (sr2lakqnE3 w OUT).2
    (sr2lakqn_e33 _ _)
private def sr2lakqnE5 (w : Sr2lakqnWP) (OUT : ℕ) :=
  sr2lakqn_nx (fun j => if w.eqO then ((1, 0, w.R) : ℕ × ℕ × ℕ) else
    sr2lakqnFrF w.prd w.LP w.R w.nO w.ODb j) (sr2lakqnE4 w OUT).1 (sr2lakqnE4 w OUT).2
    (sr2lakqn_e33 _ _)
private def sr2lakqnE6 (w : Sr2lakqnWP) (OUT : ℕ) :=
  sr2lakqn_nx (fun _ => ((1, sr2lakqnB w.eqO, 1) : ℕ × ℕ × ℕ)) (sr2lakqnE5 w OUT).1
    (sr2lakqnE5 w OUT).2 (sr2lakqn_e3k _)
private def sr2lakqnE7 (w : Sr2lakqnWP) (OUT : ℕ) :=
  sr2lakqn_nx (fun q => sr2lakqnFL w.dxd w.prd w.dX ((w.offnF + q) * w.dX) w.LP 0)
    (sr2lakqnE6 w OUT).1 (sr2lakqnE6 w OUT).2 (sr2lakqn_e3 _ _)
private def sr2lakqnE8 (w : Sr2lakqnWP) (OUT : ℕ) :=
  sr2lakqn_nx (fun c => ((1, sr2lakqnSub17 (w.apR c) (w.apD c), 1) : ℕ × ℕ × ℕ))
    (sr2lakqnE7 w OUT).1 (sr2lakqnE7 w OUT).2 (sr2lakqn_e3 _ _)
private def sr2lakqnE9 (w : Sr2lakqnWP) (OUT : ℕ) :=
  sr2lakqn_nx (fun c => ((1, sr2lakqnSub17 (w.tpR c) (w.tpD c), 1) : ℕ × ℕ × ℕ))
    (sr2lakqnE8 w OUT).1 (sr2lakqnE8 w OUT).2 (sr2lakqn_e3 _ _)
private def sr2lakqnE10 (w : Sr2lakqnWP) (OUT : ℕ) :=
  sr2lakqn_nx (sr2lakqnJF w) (sr2lakqnE9 w OUT).1 (sr2lakqnE9 w OUT).2 (sr2lakqn_e3 _ _)

/-! ## 5. The contract -/

section Meets

variable {lim : Limits} {P : Program} {p iFr iCst iFL iDL iJL iForm iDiv d : ℕ}

/-- **The Ws writer meets** its contract. -/
theorem sr2lakqnWs_meets (hp : P[p]? = some (sr2lakqnWsBody iFr iCst iFL iDL iJL))
    (hfr : P[iFr]? = some (sr2lakqnFrBody iDiv)) (hcst : P[iCst]? = some sr2lakqnCstBody)
    (hfl : P[iFL]? = some (sr2lakqnFLBody iForm)) (hdl : P[iDL]? = some sr2lakqnDLBody)
    (hjl : P[iJL]? = some (sr2lakqnJLBody iForm)) (hform : P[iForm]? = some (sr2lakqnFormBody iDiv))
    (hdiv : P[iDiv]? = some srDivNatBody) (hstd : Std lim) (w : Sr2lakqnWP) {μ : ℕ → ℤ}
    {FR DXA b0E APRA APDA TPRA TPDA SPRA SPDA PWA b0P OUT Rb MJ : ℕ}
    (hb0E : b0E = w.offnF * w.dX) (hb0P : b0P = w.OffP + w.offrho * w.dIn)
    (hpre : ∀ j < w.LP, μ (FR + j) = w.prd j) (hRb : ∀ j < w.LP, w.prd j ≤ Rb)
    (hdx : ∀ i < w.dX, μ (DXA + i) = w.dxd i) (hdx17 : ∀ i, w.dxd i < 17)
    (hapR : ∀ c < w.ap, μ (APRA + c) = w.apR c) (hapD : ∀ c < w.ap, μ (APDA + c) = w.apD c)
    (htpR : ∀ c < w.tp, μ (TPRA + c) = w.tpR c) (htpD : ∀ c < w.tp, μ (TPDA + c) = w.tpD c)
    (hap17 : ∀ c < w.ap, w.apR c < 17 ∧ w.apD c < 17)
    (htp17 : ∀ c < w.tp, w.tpR c < 17 ∧ w.tpD c < 17)
    (hspR : ∀ m < MJ, μ (SPRA + m) = w.spR m) (hspD : ∀ m < MJ, μ (SPDA + m) = w.spD m)
    (hsp17 : ∀ m < MJ, w.spR m < 17 ∧ w.spD m < 17) (hMJ : w.offnJ + w.nJ ≤ w.dX + MJ)
    (hpw : ∀ c < w.dIn, μ (PWA + c) = w.pw c) (hpw17 : ∀ c, w.pw c < 17)
    (hdF : FR + w.LP ≤ OUT ∨ OUT + 3 * (sr2lakqnWsE w).length ≤ FR)
    (hdD : DXA + w.dX ≤ OUT ∨ OUT + 3 * (sr2lakqnWsE w).length ≤ DXA)
    (hdAR : APRA + w.ap ≤ OUT ∨ OUT + 3 * (sr2lakqnWsE w).length ≤ APRA)
    (hdAD : APDA + w.ap ≤ OUT ∨ OUT + 3 * (sr2lakqnWsE w).length ≤ APDA)
    (hdTR : TPRA + w.tp ≤ OUT ∨ OUT + 3 * (sr2lakqnWsE w).length ≤ TPRA)
    (hdTD : TPDA + w.tp ≤ OUT ∨ OUT + 3 * (sr2lakqnWsE w).length ≤ TPDA)
    (hdSR : SPRA + MJ ≤ OUT ∨ OUT + 3 * (sr2lakqnWsE w).length ≤ SPRA)
    (hdSD : SPDA + MJ ≤ OUT ∨ OUT + 3 * (sr2lakqnWsE w).length ≤ SPDA)
    (hdP : PWA + w.dIn ≤ OUT ∨ OUT + 3 * (sr2lakqnWsE w).length ≤ PWA)
    (hsF : FR + w.LP ≤ lim.space) (hsD : DXA + w.dX ≤ lim.space)
    (hsAR : APRA + w.ap ≤ lim.space) (hsAD : APDA + w.ap ≤ lim.space)
    (hsTR : TPRA + w.tp ≤ lim.space) (hsTD : TPDA + w.tp ≤ lim.space)
    (hsSR : SPRA + MJ ≤ lim.space) (hsSD : SPDA + MJ ≤ lim.space)
    (hsP : PWA + w.dIn ≤ lim.space) (hsO : OUT + 3 * (sr2lakqnWsE w).length ≤ lim.space)
    (hw : ((sr2lakqnWsW w Rb b0E b0P : ℕ) : ℤ) + lim.space ≤ lim.word)
    (hd : d + 3 < lim.depth) :
    Meets lim P p d (sr2lakqnWsArgs w FR DXA b0E APRA APDA TPRA TPDA SPRA SPDA PWA b0P OUT) μ
      (sr2lakqnWsT w Rb) fun r μ' => r = 0 ∧ μ' = sr2lakqnTripL (sr2lakqnWsE w) OUT μ := by
  refine Meets.of_body hp ?_
  have hsw := hstd.space_le
  have hc100 := hstd.const_le
  have hd0 : d < lim.depth := Nat.lt_of_le_of_lt (Nat.le_add_right d 3) hd
  have hd2 : d + 2 < lim.depth := Nat.lt_of_succ_lt hd
  refine sr2lakqn_st0 (OUT := OUT) ?_
  ram_light_begin
  -- step 1: the R frame
  ram_refine RamLib.Ends.listSet (OUT : ℤ) (RamLib.gives_var rfl) ?_
  ram_refine sr2lakqn_stC (sr2lakqnFr_meets (d := d + 1) (n := w.nF) (base := w.FRb) (LP := w.LP)
    (FR := FR) (R := w.R) (OUT := OUT) (Rb := Rb) hfr hdiv hstd w.prd
    (sr2lakqn_tripL_rd (Nat.zero_le _) hdF hpre) hRb hsF (sr2lakqn_sp (sr2lakqn_m1 w OUT) hsO)
    (sr2lakqn_dj hdF (show OUT = OUT + 3 * ([] : List (ℕ × ℕ × ℕ)).length from rfl) (sr2lakqn_m1 w OUT)) (sr2lakqn_wle (sr2lakqn_wF w Rb b0E b0P (Or.inl rfl)) hw) hd2)
    hd0 (sr2lakqn_va [0, 1, 10, 8, 9, 4, 5, 7, 35] rfl) (show OUT = OUT + 3 * ([] : List (ℕ × ℕ × ℕ)).length from rfl) (fun _ _ => rfl) ?_
  -- step 2: the D frame or constants
  ram_refine RamLib.Ends.listSet _ (sr2lakqn_g33 rfl rfl (sr2lakqn_wd (sr2lakqnE1 w OUT).2 hsO hsw)) ?_
  ram_refine sr2lakqn_stP (sr2lakqn_ws_alt (i0 := 0) (i1 := 1) (ib := 11) (iq := 5) (ie := 12)
    (d := d) (n := w.nF) (base := w.FDb) (LP := w.LP) (FR := FR) (R := w.R) (Rb := Rb) hfr hcst
    hdiv hstd w.eqF w.prd rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (sr2lakqn_tripL_rd (sr2lakqn_lc (sr2lakqnE1 w OUT).1 (sr2lakqnE1 w OUT).2) hdF hpre) hRb hsF (sr2lakqn_sp (sr2lakqnE1 w OUT).2 hsO)
    (sr2lakqn_dj hdF (sr2lakqnE1 w OUT).1 (sr2lakqnE1 w OUT).2) (sr2lakqn_wle (sr2lakqn_wF w Rb b0E b0P (Or.inr rfl)) hw) hd2)
    (sr2lakqnE1 w OUT).1 (fun _ _ => rfl) ?_
  -- step 3: the flag
  ram_refine RamLib.Ends.listSet _ (sr2lakqn_g33 rfl rfl (sr2lakqn_wd (sr2lakqnE2 w OUT).2 hsO hsw)) ?_
  ram_refine sr2lakqn_stC (sr2lakqnCst_meets (d := d + 1) (n := 1) (a := 1)
    (b := sr2lakqnB w.eqF) (c := 1) hcst hstd (sr2lakqn_sp (sr2lakqnE2 w OUT).2 hsO)
    (sr2lakqn_wle (sr2lakqn_wC w Rb b0E b0P (sr2lakqnB_le w.eqF)) hw))
    hd0 (sr2lakqn_vaC hc100 rfl) (sr2lakqnE2 w OUT).1 (fun _ _ => rfl) ?_
  -- step 4: the omitted R frame
  ram_refine RamLib.Ends.listSet _ (sr2lakqn_gk rfl (sr2lakqn_wd (sr2lakqnE3 w OUT).2 hsO hsw)) ?_
  ram_refine sr2lakqn_stC (sr2lakqnFr_meets (d := d + 1) (n := w.nO) (base := w.ORb) (LP := w.LP)
    (FR := FR) (R := w.R) (Rb := Rb) hfr hdiv hstd w.prd
    (sr2lakqn_tripL_rd (sr2lakqn_lc (sr2lakqnE3 w OUT).1 (sr2lakqnE3 w OUT).2) hdF hpre) hRb hsF (sr2lakqn_sp (sr2lakqnE3 w OUT).2 hsO)
    (sr2lakqn_dj hdF (sr2lakqnE3 w OUT).1 (sr2lakqnE3 w OUT).2) (sr2lakqn_wle (sr2lakqn_wO w Rb b0E b0P (Or.inl rfl)) hw) hd2)
    hd0 (sr2lakqn_va [2, 3, 13, 8, 9, 4, 6, 7, 35] rfl) (sr2lakqnE3 w OUT).1 (fun _ _ => rfl) ?_
  -- step 5: the omitted D frame or constants
  ram_refine RamLib.Ends.listSet _ (sr2lakqn_g33 rfl rfl (sr2lakqn_wd (sr2lakqnE4 w OUT).2 hsO hsw)) ?_
  ram_refine sr2lakqn_stP (sr2lakqn_ws_alt (i0 := 2) (i1 := 3) (ib := 14) (iq := 6) (ie := 15)
    (d := d) (n := w.nO) (base := w.ODb) (LP := w.LP) (FR := FR) (R := w.R) (Rb := Rb) hfr hcst
    hdiv hstd w.eqO w.prd rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (sr2lakqn_tripL_rd (sr2lakqn_lc (sr2lakqnE4 w OUT).1 (sr2lakqnE4 w OUT).2) hdF hpre) hRb hsF (sr2lakqn_sp (sr2lakqnE4 w OUT).2 hsO)
    (sr2lakqn_dj hdF (sr2lakqnE4 w OUT).1 (sr2lakqnE4 w OUT).2) (sr2lakqn_wle (sr2lakqn_wO w Rb b0E b0P (Or.inr rfl)) hw) hd2)
    (sr2lakqnE4 w OUT).1 (fun _ _ => rfl) ?_
  -- step 6: the flag
  ram_refine RamLib.Ends.listSet _ (sr2lakqn_g33 rfl rfl (sr2lakqn_wd (sr2lakqnE5 w OUT).2 hsO hsw)) ?_
  ram_refine sr2lakqn_stC (sr2lakqnCst_meets (d := d + 1) (n := 1) (a := 1)
    (b := sr2lakqnB w.eqO) (c := 1) hcst hstd (sr2lakqn_sp (sr2lakqnE5 w OUT).2 hsO)
    (sr2lakqn_wle (sr2lakqn_wC w Rb b0E b0P (sr2lakqnB_le w.eqO)) hw))
    hd0 (sr2lakqn_vaC hc100 rfl) (sr2lakqnE5 w OUT).1 (fun _ _ => rfl) ?_
  -- step 7: the E forms
  ram_refine RamLib.Ends.listSet _ (sr2lakqn_gk rfl (sr2lakqn_wd (sr2lakqnE6 w OUT).2 hsO hsw)) ?_
  ram_refine sr2lakqn_stC (sr2lakqnFL_meets (d := d + 1) (cnt := w.nF) (n := w.dX) (COEF := DXA)
    (b0 := b0E) (st := w.dX) (LP := w.LP) (FR := FR) (Rb := Rb) hfl hform hdiv hstd w.dxd w.prd
    (sr2lakqn_tripL_rd (sr2lakqn_lc (sr2lakqnE6 w OUT).1 (sr2lakqnE6 w OUT).2) hdD hdx) hdx17
    (sr2lakqn_tripL_rd (sr2lakqn_lc (sr2lakqnE6 w OUT).1 (sr2lakqnE6 w OUT).2) hdF hpre) hRb (sr2lakqn_dj hdD (sr2lakqnE6 w OUT).1 (sr2lakqnE6 w OUT).2)
    (sr2lakqn_dj hdF (sr2lakqnE6 w OUT).1 (sr2lakqnE6 w OUT).2) hsD hsF (sr2lakqn_sp (sr2lakqnE6 w OUT).2 hsO)
    (sr2lakqn_wle (sr2lakqn_wE w Rb b0E b0P) hw) hd)
    hd0 (sr2lakqn_va [0, 16, 17, 18, 16, 8, 9, 35] rfl) (sr2lakqnE6 w OUT).1 (sr2lakqn_hgE w hb0E) ?_
  -- steps 8, 9: the label bit differences
  ram_refine RamLib.Ends.listSet _ (sr2lakqn_g3 rfl rfl (sr2lakqn_wd (sr2lakqnE7 w OUT).2 hsO hsw)) ?_
  ram_refine sr2lakqn_stC (sr2lakqnDL_meets (d := d + 1) (n := w.ap) (A := APRA) (B := APDA) hdl
    hstd w.apR w.apD (sr2lakqn_tripL_rd (sr2lakqn_lc (sr2lakqnE7 w OUT).1 (sr2lakqnE7 w OUT).2) hdAR hapR)
    (sr2lakqn_tripL_rd (sr2lakqn_lc (sr2lakqnE7 w OUT).1 (sr2lakqnE7 w OUT).2) hdAD hapD)
    (fun c hc => (hap17 c hc).1) (fun c hc => (hap17 c hc).2) (sr2lakqn_dj hdAR (sr2lakqnE7 w OUT).1 (sr2lakqnE7 w OUT).2)
    (sr2lakqn_dj hdAD (sr2lakqnE7 w OUT).1 (sr2lakqnE7 w OUT).2) hsAR hsAD (sr2lakqn_sp (sr2lakqnE7 w OUT).2 hsO))
    hd0 (sr2lakqn_va [19, 20, 21, 35] rfl) (sr2lakqnE7 w OUT).1 (fun _ _ => rfl) ?_
  ram_refine RamLib.Ends.listSet _ (sr2lakqn_g3 rfl rfl (sr2lakqn_wd (sr2lakqnE8 w OUT).2 hsO hsw)) ?_
  ram_refine sr2lakqn_stC (sr2lakqnDL_meets (d := d + 1) (n := w.tp) (A := TPRA) (B := TPDA) hdl
    hstd w.tpR w.tpD (sr2lakqn_tripL_rd (sr2lakqn_lc (sr2lakqnE8 w OUT).1 (sr2lakqnE8 w OUT).2) hdTR htpR)
    (sr2lakqn_tripL_rd (sr2lakqn_lc (sr2lakqnE8 w OUT).1 (sr2lakqnE8 w OUT).2) hdTD htpD)
    (fun c hc => (htp17 c hc).1) (fun c hc => (htp17 c hc).2) (sr2lakqn_dj hdTR (sr2lakqnE8 w OUT).1 (sr2lakqnE8 w OUT).2)
    (sr2lakqn_dj hdTD (sr2lakqnE8 w OUT).1 (sr2lakqnE8 w OUT).2) hsTR hsTD (sr2lakqn_sp (sr2lakqnE8 w OUT).2 hsO))
    hd0 (sr2lakqn_va [22, 23, 24, 35] rfl) (sr2lakqnE8 w OUT).1 (fun _ _ => rfl) ?_
  -- step 10: the J laws
  ram_refine RamLib.Ends.listSet _ (sr2lakqn_g3 rfl rfl (sr2lakqn_wd (sr2lakqnE9 w OUT).2 hsO hsw)) ?_
  ram_refine sr2lakqn_stC (g' := sr2lakqnJF w) (sr2lakqnJL_meets (d := d + 1) (cnt := w.nJ)
    (offnJ := w.offnJ) (dX := w.dX) (DXA := DXA) (SPRA := SPRA) (SPDA := SPDA) (OffT := w.OffT)
    (LP := w.LP) (FR := FR) (Rb := Rb) (MJ := MJ) hjl hform hdiv hstd
    w.dxd w.prd w.spR w.spD (sr2lakqn_tripL_rd (sr2lakqn_lc (sr2lakqnE9 w OUT).1 (sr2lakqnE9 w OUT).2) hdD hdx) hdx17
    (sr2lakqn_tripL_rd (sr2lakqn_lc (sr2lakqnE9 w OUT).1 (sr2lakqnE9 w OUT).2) hdSR hspR)
    (sr2lakqn_tripL_rd (sr2lakqn_lc (sr2lakqnE9 w OUT).1 (sr2lakqnE9 w OUT).2) hdSD hspD)
    (fun m hm => (hsp17 m hm).1) (fun m hm => (hsp17 m hm).2) hMJ
    (sr2lakqn_tripL_rd (sr2lakqn_lc (sr2lakqnE9 w OUT).1 (sr2lakqnE9 w OUT).2) hdF hpre) hRb (sr2lakqn_dj hdD (sr2lakqnE9 w OUT).1 (sr2lakqnE9 w OUT).2)
    (sr2lakqn_dj hdF (sr2lakqnE9 w OUT).1 (sr2lakqnE9 w OUT).2) (sr2lakqn_dj hdSR (sr2lakqnE9 w OUT).1 (sr2lakqnE9 w OUT).2) (sr2lakqn_dj hdSD (sr2lakqnE9 w OUT).1 (sr2lakqnE9 w OUT).2)
    hsD hsF (sr2lakqn_sp (sr2lakqnE9 w OUT).2 hsO) hsSR hsSD (sr2lakqn_wle (sr2lakqn_wJ w Rb b0E b0P) hw) hd)
    hd0 (sr2lakqn_va [25, 26, 16, 17, 27, 28, 29, 8, 9, 35] rfl) (sr2lakqnE9 w OUT).1 (fun _ _ => rfl) ?_
  -- step 11: the PO forms
  ram_refine RamLib.Ends.listSet _ (sr2lakqn_g3 rfl rfl (sr2lakqn_wd (sr2lakqnE10 w OUT).2 hsO hsw)) ?_
  ram_refine sr2lakqn_stC (sr2lakqnFL_meets (d := d + 1) (cnt := w.rho) (n := w.dIn) (COEF := PWA)
    (b0 := b0P) (st := w.dIn) (LP := w.LP) (FR := FR) (Rb := Rb) hfl hform hdiv hstd w.pw w.prd
    (sr2lakqn_tripL_rd (sr2lakqn_lc (sr2lakqnE10 w OUT).1 (sr2lakqnE10 w OUT).2) hdP hpw) hpw17
    (sr2lakqn_tripL_rd (sr2lakqn_lc (sr2lakqnE10 w OUT).1 (sr2lakqnE10 w OUT).2) hdF hpre) hRb (sr2lakqn_dj hdP (sr2lakqnE10 w OUT).1 (sr2lakqnE10 w OUT).2)
    (sr2lakqn_dj hdF (sr2lakqnE10 w OUT).1 (sr2lakqnE10 w OUT).2) hsP hsF (sr2lakqn_sp (sr2lakqnE10 w OUT).2 hsO)
    (sr2lakqn_wle (sr2lakqn_wP w Rb b0E b0P) hw) hd)
    hd0 (sr2lakqn_va [30, 32, 31, 33, 32, 8, 9, 35] rfl) (sr2lakqnE10 w OUT).1 (sr2lakqn_hgP w hb0P) ?_
  ram_refine RamLib.Ends.listSetLast _ (sr2lakqn_gk0 hc100)
    ⟨rfl, congrArg (sr2lakqnTripL · OUT μ) (sr2lakqn_as11 _ _ _ _ _ _ _ _ _ _ _)⟩
  exact sr2lakqn_time0 _ _ _ _ _ _ _ _ _ _

end Meets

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
# W16(a) affine kind RAM, class tests: one block of the cross-block DP (`ModSr2LayAffineKindRamQNBlk`)

Prefix `sr2lakqn` (E4c/E4d). `sr2lakqnBlkBody iWs iEnum iConv` processes block `β` of one code:
it writes the encoded coordinate laws `sr2lakqnWsE w` at `WS` (`sr2lakqnWs_meets`), enumerates
the local configurations into the block law `LAW[σ]`, `σ ≤ SPAN` (`sr2lakqnEnum_meets`), and makes
one DP step `NEW = OLD ⊛ LAW` with the shift `Xf s = SH + A·s` (`sr2lakqdConv_meets`).
Contract: `sr2lakqnBlk_meets`. The memory layout is `DEC, TAB < WS < LAW < NEW`, `OLD < NEW`.

`sr2lakqn_blk_law`: with `w = sr2lakqnWPOf lay τ pre β` and the type tables, the enumerated law
is `sr2lakqbLaw lay τ pre β`.
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

/-! ## 1. Math -/

/-- The kind, point and weight of encoded law `k`. -/
def sr2lakqnEK (L : List (ℕ × ℕ × ℕ)) (k : ℕ) : ℕ := (L.getD k default).1
def sr2lakqnEX (L : List (ℕ × ℕ × ℕ)) (k : ℕ) : ℕ := (L.getD k default).2.1
def sr2lakqnEW (L : List (ℕ × ℕ × ℕ)) (k : ℕ) : ℕ := (L.getD k default).2.2

theorem sr2lakqn_rs_length (ty : Sr2lakTy) :
    (sr2lakqbRs ty).length = 2 * (ty.nF + 1) + 1 + (2 * (ty.nO + 1) + 1) + ty.nF +
      (ty.ap + ty.tp) + (ty.nJ + ty.rho) := by
  simp [sr2lakqbRs, sr2lakqbFrR]; ring

theorem sr2lakqn_ws_length (lay : Sr2lakLay) (τ : Sr2lagTb) (pre : List ℕ) (β : ℕ) :
    (sr2lakqbWs lay τ pre β).length = (sr2lakqbRs (lay.ty β)).length := by
  rw [← List.length_map (f := sr2lakqnEnc), sr2lakqn_ws_enc, sr2lakqn_wsE_length,
    sr2lakqn_rs_length]
  rfl


/-- **The enumerated law of block `β`** is `sr2lakqbLaw`. -/
theorem sr2lakqn_blk_law (lay : Sr2lakLay) (τ : Sr2lagTb) (pre : List ℕ) (β σ : ℕ) :
    sr2lakqnLw (fun v k => (sr2lakqbDec (sr2lakqbRs (lay.ty β)) v).getD k 0)
        (fun v => sr2lakqbTab (lay.ty β) (sr2lakqbDec (sr2lakqbRs (lay.ty β)) v))
        (sr2lakqnEK (sr2lakqnWsE (sr2lakqnWPOf lay τ pre β)))
        (sr2lakqnEX (sr2lakqnWsE (sr2lakqnWPOf lay τ pre β)))
        (sr2lakqnEW (sr2lakqnWsE (sr2lakqnWPOf lay τ pre β)))
        (sr2lakqbRs (lay.ty β)).length (sr2lakqbRs (lay.ty β)).prod σ =
      sr2lakqbLaw lay τ pre β σ := by
  rw [sr2lakqn_lw_law lay τ pre β σ (sr2lakqn_ws_length lay τ pre β)]
  have h : ∀ k, (sr2lakqnWsE (sr2lakqnWPOf lay τ pre β)).getD k default =
      sr2lakqnEnc ((sr2lakqbWs lay τ pre β).getD k default) := fun k => by
    rw [← sr2lakqn_ws_enc]
    by_cases hk : k < (sr2lakqbWs lay τ pre β).length
    · rw [List.getD_eq_getElem _ _ (by simpa using hk), List.getD_eq_getElem _ _ hk,
        List.getElem_map]
    · rw [List.getD_eq_default _ _ (by simpa using hk), List.getD_eq_default _ _ (by omega)]
      rfl
  have e1 : sr2lakqnEK (sr2lakqnWsE (sr2lakqnWPOf lay τ pre β)) =
      fun k => sr2lakqnKd ((sr2lakqbWs lay τ pre β).getD k default) :=
    funext fun k => by rw [sr2lakqnEK, h]; rfl
  have e2 : sr2lakqnEX (sr2lakqnWsE (sr2lakqnWPOf lay τ pre β)) =
      fun k => sr2lakqnXs ((sr2lakqbWs lay τ pre β).getD k default) :=
    funext fun k => by rw [sr2lakqnEX, h]; rfl
  have e3 : sr2lakqnEW (sr2lakqnWsE (sr2lakqnWPOf lay τ pre β)) =
      fun k => sr2lakqnWs ((sr2lakqbWs lay τ pre β).getD k default) :=
    funext fun k => by rw [sr2lakqnEW, h]; rfl
  rw [e1, e2, e3]

/-- All weights of the encoded laws are positive (given `R ≥ nF!, nO!, 272`). -/
theorem sr2lakqn_wsE_w1 (w : Sr2lakqnWP) (hF : Nat.factorial w.nF ≤ w.R)
    (hO : Nat.factorial w.nO ≤ w.R) (h272 : 272 ≤ w.R) :
    ∀ x ∈ sr2lakqnWsE w, 1 ≤ x.2.2 := by
  have hfr : ∀ n, Nat.factorial n ≤ w.R → ∀ base j, 1 ≤ (sr2lakqnFrF w.prd w.LP w.R n base j).2.2 :=
    fun n hn base j => by
      have := Nat.factorial_pos n
      unfold sr2lakqnFrF
      split_ifs <;> simp <;> first | omega | exact Nat.div_pos (by omega) (by omega)
  have hfl : ∀ coef n base c0, 1 ≤ (sr2lakqnFL coef w.prd n base w.LP c0).2.2 := fun _ _ _ _ => by
    unfold sr2lakqnFL; split_ifs <;> simp
  simp only [sr2lakqnWsE, sr2lakqnSgF, sr2lakqnSgO, sr2lakqnSgE, sr2lakqnSgL, sr2lakqnSgJ,
    List.forall_mem_append, List.forall_mem_map, List.mem_range, List.forall_mem_singleton,
    and_assoc]
  refine ⟨fun j _ => hfr _ hF _ _, fun j _ => ?_, by simp, fun j _ => hfr _ hO _ _,
    fun j _ => ?_, by simp, fun j _ => hfl _ _ _ _, fun j _ => by simp, fun j _ => by simp,
    fun j _ => ?_, fun j _ => hfl _ _ _ _⟩
  · split_ifs
    · simp; omega
    · exact hfr _ hF _ _
  · split_ifs
    · simp; omega
    · exact hfr _ hO _ _
  · unfold sr2lakqnJF; split_ifs
    · simp
    · exact hfl _ _ _ _


/-! ## 2. The procedure -/

/-- **One block**: args `sr2lakqnWsArgs … WS ++ [DEC, TAB, PR, nC, LAW, SPAN, OLD, LEN, SH, A, NEW]`
(`35 DEC, 36 TAB, 37 PR, 38 nC, 39 LAW, 40 SPAN, 41 OLD, 42 LEN, 43 SH, 44 A, 45 NEW`). -/
def sr2lakqnBlkBody (iWs iEnum iConv : ℕ) : Stmt :=
  .call iWs [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9, v 10, v 11, v 12, v 13, v 14, v 15,
    v 16, v 17, v 18, v 19, v 20, v 21, v 22, v 23, v 24, v 25, v 26, v 27, v 28, v 29, v 30, v 31,
    v 32, v 33, v 34] 46 ;;
  .call iEnum [v 35, v 36, v 37, v 38, v 34, v 39, v 40] 46 ;;
  .call iConv [v 41, v 42, v 39, v 40, v 43, v 44, v 45] 46 ;;
  .set 0 (k 0)

/-- Time of one block. -/
def sr2lakqnBlkT (w : Sr2lakqnWP) (Rb PR nC SPAN LEN SH : ℕ) : ℕ :=
  sr2lakqnWsT w Rb + sr2lakqnEnumT PR nC SPAN + sr2lakqdConvT LEN SPAN SH + 300

section Meets

variable {lim : Limits} {P : Program} {p iWs iEnum iConv iFr iCst iFL iDL iJL iForm iDiv d : ℕ}

set_option maxHeartbeats 40000000 in
/-- **One block meets** its contract. -/
theorem sr2lakqnBlk_meets (hp : P[p]? = some (sr2lakqnBlkBody iWs iEnum iConv))
    (hws : P[iWs]? = some (sr2lakqnWsBody iFr iCst iFL iDL iJL))
    (henum : P[iEnum]? = some sr2lakqnEnumBody) (hconv : P[iConv]? = some sr2lakqdConvBody)
    (hfr : P[iFr]? = some (sr2lakqnFrBody iDiv)) (hcst : P[iCst]? = some sr2lakqnCstBody)
    (hfl : P[iFL]? = some (sr2lakqnFLBody iForm)) (hdl : P[iDL]? = some sr2lakqnDLBody)
    (hjl : P[iJL]? = some (sr2lakqnJLBody iForm)) (hform : P[iForm]? = some (sr2lakqnFormBody iDiv))
    (hdiv : P[iDiv]? = some srDivNatBody) (hstd : Std lim) (w : Sr2lakqnWP) {μ : ℕ → ℤ}
    {FR DXA b0E APRA APDA TPRA TPDA SPRA SPDA PWA b0P WS Rb MJ : ℕ}
    {DEC TAB PR nC LAW SPAN OLD LEN SH NEW WE WC : ℕ} {A : ℤ}
    (hb0E : b0E = w.offnF * w.dX) (hb0P : b0P = w.OffP + w.offrho * w.dIn)
    (hpre : ∀ j < w.LP, μ (FR + j) = w.prd j) (hRb : ∀ j < w.LP, w.prd j ≤ Rb)
    (hdx : ∀ i < w.dX, μ (DXA + i) = w.dxd i) (hdx17 : ∀ i, w.dxd i < 17)
    (hapR : ∀ c < w.ap, μ (APRA + c) = w.apR c) (hapD : ∀ c < w.ap, μ (APDA + c) = w.apD c)
    (htpR : ∀ c < w.tp, μ (TPRA + c) = w.tpR c) (htpD : ∀ c < w.tp, μ (TPDA + c) = w.tpD c)
    (hap17 : ∀ c < w.ap, w.apR c < 17 ∧ w.apD c < 17)
    (htp17 : ∀ c < w.tp, w.tpR c < 17 ∧ w.tpD c < 17)
    (hspR : ∀ m < MJ, μ (SPRA + m) = w.spR m) (hspD : ∀ m < MJ, μ (SPDA + m) = w.spD m)
    (hsp17 : ∀ m < MJ, w.spR m < 17 ∧ w.spD m < 17) (hMJ : w.offnJ + w.nJ ≤ w.dX + MJ)
    (hpw : ∀ c < w.dIn, μ (PWA + c) = w.pw c) (hpw17 : ∀ c, w.pw c < 17)
    (hnC : nC = (sr2lakqnWsE w).length)
    (hdF : FR + w.LP ≤ WS ∨ LAW + SPAN + 1 ≤ FR)
    (hdD : DXA + w.dX ≤ WS ∨ LAW + SPAN + 1 ≤ DXA)
    (hdAR : APRA + w.ap ≤ WS ∨ LAW + SPAN + 1 ≤ APRA)
    (hdAD : APDA + w.ap ≤ WS ∨ LAW + SPAN + 1 ≤ APDA)
    (hdTR : TPRA + w.tp ≤ WS ∨ LAW + SPAN + 1 ≤ TPRA)
    (hdTD : TPDA + w.tp ≤ WS ∨ LAW + SPAN + 1 ≤ TPDA)
    (hdSR : SPRA + MJ ≤ WS ∨ LAW + SPAN + 1 ≤ SPRA)
    (hdSD : SPDA + MJ ≤ WS ∨ LAW + SPAN + 1 ≤ SPDA)
    (hdP : PWA + w.dIn ≤ WS ∨ LAW + SPAN + 1 ≤ PWA)
    (hsF : FR + w.LP ≤ lim.space) (hsD : DXA + w.dX ≤ lim.space)
    (hsAR : APRA + w.ap ≤ lim.space) (hsAD : APDA + w.ap ≤ lim.space)
    (hsTR : TPRA + w.tp ≤ lim.space) (hsTD : TPDA + w.tp ≤ lim.space)
    (hsSR : SPRA + MJ ≤ lim.space) (hsSD : SPDA + MJ ≤ lim.space)
    (hsP : PWA + w.dIn ≤ lim.space)
    (hwW : ((sr2lakqnWsW w Rb b0E b0P : ℕ) : ℤ) + lim.space ≤ lim.word)
    (dec : ℕ → ℕ → ℕ) (tab : ℕ → ℕ)
    (hdec : ∀ v < PR, ∀ k < nC, μ (DEC + v * nC + k) = dec v k)
    (htab : ∀ v < PR, μ (TAB + v) = tab v) (htabs : ∀ v < PR, tab v ≤ SPAN)
    (hws1 : ∀ x ∈ sr2lakqnWsE w, 1 ≤ x.2.2)
    (hDEC : DEC + PR * nC ≤ WS) (hTAB : TAB + PR ≤ WS) (hWS : WS + 3 * nC ≤ LAW)
    (hWE : PR * ∏ k ∈ range nC, sr2lakqnEW (sr2lakqnWsE w) k ≤ WE)
    (hWEw : (WE : ℤ) + lim.space ≤ lim.word)
    (F : ℕ → ℕ) (hF : ∀ x < LEN, μ (OLD + x) = F x)
    (hdO : OLD + LEN ≤ WS ∨ LAW + SPAN + 1 ≤ OLD) (hOLD : OLD + LEN ≤ NEW)
    (hLAW : LAW + SPAN + 1 ≤ NEW) (hA : |A| * (SPAN : ℤ) ≤ (SH : ℤ))
    (hsp : NEW + LEN + 2 * SH ≤ lim.space)
    (hWC : ∀ y, sr2lakqdCv F (sr2lakqnLw dec tab (sr2lakqnEK (sr2lakqnWsE w))
        (sr2lakqnEX (sr2lakqnWsE w)) (sr2lakqnEW (sr2lakqnWsE w)) nC PR)
        (fun s => ((SH : ℤ) + A * s).toNat) LEN (SPAN + 1) y ≤ WC)
    (hWCw : (WC : ℤ) + lim.space ≤ lim.word)
    (hAw : |A| ≤ lim.word) (hPRw : (PR : ℤ) ≤ lim.word) (hd : d + 4 < lim.depth) :
    Meets lim P p d (sr2lakqnWsArgs w FR DXA b0E APRA APDA TPRA TPDA SPRA SPDA PWA b0P WS ++
        [(DEC : ℤ), (TAB : ℤ), (PR : ℤ), (nC : ℤ), (LAW : ℤ), (SPAN : ℤ), (OLD : ℤ), (LEN : ℤ),
          (SH : ℤ), A, (NEW : ℤ)]) μ
      (sr2lakqnBlkT w Rb PR nC SPAN LEN SH) fun r μ' => r = 0 ∧
        (∀ y < LEN + 2 * SH, μ' (NEW + y) =
          (sr2lakqdCv F (sr2lakqnLw dec tab (sr2lakqnEK (sr2lakqnWsE w))
            (sr2lakqnEX (sr2lakqnWsE w)) (sr2lakqnEW (sr2lakqnWsE w)) nC PR)
            (fun s => ((SH : ℤ) + A * s).toNat) LEN (SPAN + 1) y : ℤ)) ∧
        ∀ a, (a < WS ∨ (LAW + SPAN + 1 ≤ a ∧ a < NEW) ∨ NEW + LEN + 2 * SH ≤ a) → μ' a = μ a := by
  refine Meets.of_body hp ?_
  unfold sr2lakqnBlkBody sr2lakqnBlkT
  have hsw := hstd.space_le
  have hc100 := hstd.const_le
  subst hnC
  set L := sr2lakqnWsE w with hL
  have hLl : (sr2lakqnWsE w).length = L.length := rfl
  have hlen := sr2lakqn_wsE_length w
  have hW := hwW
  unfold sr2lakqnWsW at hW
  push_cast at hW
  have hp1 : (0 : ℤ) ≤ (w.nF : ℤ) * (w.dX : ℤ) := by positivity
  have hp2 : (0 : ℤ) ≤ ((w.offnJ : ℤ) + (w.nJ : ℤ)) * (w.dX : ℤ) := by positivity
  have hp3 : (0 : ℤ) ≤ (w.rho : ℤ) * (w.dIn : ℤ) := by positivity
  have hq1 : w.R / Nat.factorial w.nF ≤ w.R := Nat.div_le_self _ _
  have hq2 : w.R / Nat.factorial w.nO ≤ w.R := Nat.div_le_self _ _
  have hq3 : w.R / 272 ≤ w.R := Nat.div_le_self _ _
  have hBF : sr2lakqnB w.eqF ≤ 1 := by unfold sr2lakqnB; split_ifs <;> omega
  have hBO : sr2lakqnB w.eqO ≤ 1 := by unfold sr2lakqnB; split_ifs <;> omega
  have hA0 := abs_nonneg A
  -- the Ws writer
  have hm1 := sr2lakqnWs_meets (d := d + 1) (OUT := WS) (Rb := Rb) (MJ := MJ) hws hfr hcst hfl hdl
    hjl hform hdiv hstd w hb0E hb0P hpre hRb hdx hdx17 hapR hapD htpR htpD hap17 htp17 hspR hspD
    hsp17 hMJ hpw hpw17 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) hsF hsD hsAR hsAD hsTR hsTD hsSR hsSD hsP (by omega) hwW
    (by omega)
  refine Ends.callToThen hm1 ?_ ?_ (by omega) ?_
  · rintro r μ1 ⟨-, rfl⟩
    -- the enumeration
    have hm2 := sr2lakqnEnum_meets (d := d + 1) (DEC := DEC) (TAB := TAB) (PR := PR) (nC := L.length)
      (WS := WS) (LAW := LAW) (SPAN := SPAN) (W := WE) (μ := sr2lakqnTripL L WS μ) henum hstd dec tab
      (sr2lakqnEK L) (sr2lakqnEX L) (sr2lakqnEW L)
      (fun v hv k hk => by
        have : v * L.length + k < PR * L.length := by
          calc v * L.length + k < v * L.length + L.length := by omega
            _ = (v + 1) * L.length := by ring
            _ ≤ PR * L.length := Nat.mul_le_mul_right _ hv
        rw [sr2lakqn_tripL_out (by omega), hdec v hv k hk])
      (fun v hv => by rw [sr2lakqn_tripL_out (by omega), htab v hv]) htabs
      (fun k hk => by
        have := sr2lakqn_trip_get (fun j => L.getD j default) WS L.length μ k hk
        exact ⟨this.1, this.2.1, this.2.2⟩)
      (fun k hk => hws1 _ (by rw [List.getD_eq_getElem _ _ hk]; exact List.getElem_mem hk)) (by omega) (by omega) hWS (by omega) hWE hWEw
    refine Ends.callToThen hm2 ?_ ?_ (by omega) ?_
    · rintro r μ2 ⟨-, hlaw, hk2⟩
      have hm3 := sr2lakqdConv_meets (d := d + 1) (OLD := OLD) (LEN := LEN) (LAW := LAW) (SP := SPAN)
        (SH := SH) (NEW := NEW) (W := WC) (A := A) (μ := μ2) hconv hstd F
        (sr2lakqnLw dec tab (sr2lakqnEK L) (sr2lakqnEX L) (sr2lakqnEW L) L.length PR)
        (fun x hx => by rw [hk2 _ (by omega), sr2lakqn_tripL_out (by omega), hF x hx])
        (fun s hs => hlaw s hs) hOLD hLAW hA hsp hWC hWCw
      refine Ends.callToThen hm3 ?_ ?_ (by omega) ?_
      · rintro r μ3 ⟨-, hnew, hk3⟩
        light_set (0 : ℤ)
        refine ⟨rfl, hnew, fun a ha => ?_⟩
        show μ3 a = μ a
        rw [hk3 a (by omega), hk2 a (by omega), sr2lakqn_tripL_out (by omega)]
      · refine ⟨?_, ?_⟩
        · intro e he
          simp only [List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            simp [Expr.Safe, frame_setLocal, frame, sr2lakqnWsArgs, abs_le] <;> omega
        · simp [Expr.val, frame_setLocal, frame, sr2lakqnWsArgs]
      · simp [Expr.cost, sr2lakqdConvT]; omega
    · refine ⟨?_, ?_⟩
      · intro e he
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [Expr.Safe, frame_setLocal, frame, sr2lakqnWsArgs, abs_le] <;> omega
      · simp [Expr.val, frame_setLocal, frame, sr2lakqnWsArgs]
    · simp [Expr.cost, sr2lakqnEnumT]; omega
  · refine ⟨?_, ?_⟩
    · intro e he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [Expr.Safe, sr2lakqnWsArgs, abs_le] <;> omega
    · simp [Expr.val, sr2lakqnWsArgs]
  · simp [Expr.cost]; omega

end Meets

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
# W16(a) affine kind RAM, class tests: the omitted frame keys (`ModSr2LayAffineKindRamQNKey`)

Prefix `sr2lakqn` (E4c/E4d). `sr2lakqnKeyBody iDot`, args
`[AR, TR, ap, tp, POW, AD, TD, base, OW, OUT, 2^tp]`, computes the keys
`κ = (Σ_{i<ap} A[i] 2^i) · 2^tp + Σ_{i<tp} T[i] 2^i` of the R side (bits at `AR`, `TR`) and the
D side (bits at `AD`, `TD`) with dot products against `POW[i] = 2^i`, and writes
`OUT[0] = base + κR · OW`, `OUT[1] = base + κD · OW`, `OUT[2] = [κR = κD]`
(`sr2lakqnKey_meets`). With the digit positions of `sr2lakqn_kapR_dot` these are `ORb`, `ODb`
and `eqO` of `sr2lakqnWPOf`.
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

/-- The key of bit functions `a` (`ap` bits) and `t` (`tp` bits). -/
def sr2lakqnKap (a t : ℕ → ℕ) (ap tp : ℕ) : ℕ :=
  (∑ i ∈ range ap, a i * 2 ^ i) * 2 ^ tp + ∑ i ∈ range tp, t i * 2 ^ i

theorem sr2lakqn_bits_lt (b : ℕ → ℕ) (hb : ∀ i, b i ≤ 1) :
    ∀ n, ∑ i ∈ range n, b i * 2 ^ i < 2 ^ n
  | 0 => by simp
  | n + 1 => by
    rw [sum_range_succ, pow_succ]
    have := sr2lakqn_bits_lt b hb n
    have h1 : b n * 2 ^ n ≤ 2 ^ n := by
      calc b n * 2 ^ n ≤ 1 * 2 ^ n := Nat.mul_le_mul_right _ (hb n)
        _ = 2 ^ n := one_mul _
    omega

theorem sr2lakqn_kap_lt (a t : ℕ → ℕ) (ha : ∀ i, a i ≤ 1) (ht : ∀ i, t i ≤ 1) (ap tp : ℕ) :
    sr2lakqnKap a t ap tp < 2 ^ (ap + tp) := by
  unfold sr2lakqnKap
  have h1 := sr2lakqn_bits_lt a ha ap
  have h2 := sr2lakqn_bits_lt t ht tp
  rw [pow_add]
  calc (∑ i ∈ range ap, a i * 2 ^ i) * 2 ^ tp + ∑ i ∈ range tp, t i * 2 ^ i
      < (∑ i ∈ range ap, a i * 2 ^ i) * 2 ^ tp + 2 ^ tp := by omega
    _ = ((∑ i ∈ range ap, a i * 2 ^ i) + 1) * 2 ^ tp := by ring
    _ ≤ 2 ^ ap * 2 ^ tp := Nat.mul_le_mul_right _ h1

/-- The three outputs. -/
def sr2lakqnK3 (x y z : ℕ) (i : ℕ) : ℕ := if i = 0 then x else if i = 1 then y else z

theorem sr2lakqn_arr3 (x y z OUT : ℕ) (μ : ℕ → ℤ) :
    sr2lakqnArr (sr2lakqnK3 x y z) OUT 3 μ =
      Function.update (Function.update (Function.update μ OUT (x : ℤ)) (OUT + 1) (y : ℤ))
        (OUT + 2) (z : ℤ) := by
  rw [← sr2lakqn_arr_succ, ← sr2lakqn_arr_succ, ← sr2lakqn_arr_succ, sr2lakqn_arr_zero]
  simp [sr2lakqnK3]

/-- Body; arg `10 PT = 2^tp`. Locals: `11 a, 12 b, 13 κR, 14 κD`. -/
def sr2lakqnKeyBody (iDot : ℕ) : Stmt :=
  .call iDot [v 0, v 4, v 2] 11 ;; .call iDot [v 1, v 4, v 3] 12 ;;
  .set 13 (v 11 *' v 10 +' v 12) ;;
  .call iDot [v 5, v 4, v 2] 11 ;; .call iDot [v 6, v 4, v 3] 12 ;;
  .set 14 (v 11 *' v 10 +' v 12) ;;
  .store (v 9) (v 7 +' v 13 *' v 8) ;;
  .store (v 9 +' k 1) (v 7 +' v 14 *' v 8) ;;
  .ite (v 13 =' v 14) (.store (v 9 +' k 2) (k 1)) (.store (v 9 +' k 2) (k 0)) ;;
  .set 0 (k 0)

/-- Time of the keys. -/
def sr2lakqnKeyT (ap tp : ℕ) : ℕ := 2 * (sr2lakqdDotT ap + sr2lakqdDotT tp) + 400

set_option maxHeartbeats 16000000 in
theorem sr2lakqnKey_meets {lim : Limits} {P : Program} {p iDot d : ℕ}
    (hp : P[p]? = some (sr2lakqnKeyBody iDot)) (hdot : P[iDot]? = some sr2lakqdDotBody)
    (hstd : Std lim) {μ : ℕ → ℤ} {AR TR ap tp POW AD TD base OW OUT : ℕ}
    (aR tR aD tD : ℕ → ℕ)
    (haR : ∀ i < ap, μ (AR + i) = aR i) (htR : ∀ i < tp, μ (TR + i) = tR i)
    (haD : ∀ i < ap, μ (AD + i) = aD i) (htD : ∀ i < tp, μ (TD + i) = tD i)
    (h1aR : ∀ i, aR i ≤ 1) (h1tR : ∀ i, tR i ≤ 1) (h1aD : ∀ i, aD i ≤ 1) (h1tD : ∀ i, tD i ≤ 1)
    (hpow : ∀ i ≤ ap + tp, μ (POW + i) = ((2 ^ i : ℕ) : ℤ))
    (hdO : ∀ x ∈ [AR, TR, AD, TD], OUT + 3 ≤ x ∨ x + ap + tp ≤ OUT)
    (hdP : OUT + 3 ≤ POW ∨ POW + ap + tp + 1 ≤ OUT)
    (hsA : AR + ap ≤ lim.space) (hsT : TR + tp ≤ lim.space) (hsA' : AD + ap ≤ lim.space)
    (hsT' : TD + tp ≤ lim.space) (hsP : POW + ap + tp + 1 ≤ lim.space)
    (hsO : OUT + 3 ≤ lim.space)
    (hw : ((base + 2 ^ (ap + tp) * OW + 2 ^ (ap + tp) : ℕ) : ℤ) + lim.space ≤ lim.word)
    (hd : d + 1 < lim.depth) :
    Meets lim P p d [(AR : ℤ), (TR : ℤ), (ap : ℤ), (tp : ℤ), (POW : ℤ), (AD : ℤ), (TD : ℤ),
        (base : ℤ), (OW : ℤ), (OUT : ℤ), ((2 ^ tp : ℕ) : ℤ)] μ (sr2lakqnKeyT ap tp)
      fun r μ' => r = 0 ∧ μ' = sr2lakqnArr (sr2lakqnK3 (base + sr2lakqnKap aR tR ap tp * OW)
        (base + sr2lakqnKap aD tD ap tp * OW)
        (if sr2lakqnKap aR tR ap tp = sr2lakqnKap aD tD ap tp then 1 else 0)) OUT 3 μ := by
  refine Meets.of_body hp ?_
  unfold sr2lakqnKeyBody sr2lakqnKeyT
  have hsw := hstd.space_le
  have hc100 := hstd.const_le
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hdO
  obtain ⟨hdO1, hdO2, hdO3, hdO4⟩ := hdO
  have hP := pow_pos (show 0 < 2 by norm_num) (ap + tp)
  have hPa : 2 ^ ap ≤ 2 ^ (ap + tp) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hPt : 2 ^ tp ≤ 2 ^ (ap + tp) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hOW : 2 ^ (ap + tp) ≤ base + 2 ^ (ap + tp) * OW + 2 ^ (ap + tp) := by omega
  have hwP : ((2 ^ (ap + tp) : ℕ) : ℤ) + lim.space ≤ lim.word := by
    have : ((2 ^ (ap + tp) : ℕ) : ℤ) ≤ ((base + 2 ^ (ap + tp) * OW + 2 ^ (ap + tp) : ℕ) : ℤ) := by
      exact_mod_cast hOW
    omega
  have bR := sr2lakqn_bits_lt aR h1aR ap
  have bT := sr2lakqn_bits_lt tR h1tR tp
  have bR' := sr2lakqn_bits_lt aD h1aD ap
  have bT' := sr2lakqn_bits_lt tD h1tD tp
  have hpt : μ (POW + tp) = ((2 ^ tp : ℕ) : ℤ) := hpow tp (by omega)
  have hpt' : μ ((POW : ℤ) + (tp : ℤ)).toNat = ((2 ^ tp : ℕ) : ℤ) := by
    rw [show ((POW : ℤ) + (tp : ℤ)).toNat = POW + tp by omega, hpt]
  have hkR := sr2lakqn_kap_lt aR tR h1aR h1tR ap tp
  have hkD := sr2lakqn_kap_lt aD tD h1aD h1tD ap tp
  have hkRw : sr2lakqnKap aR tR ap tp * OW ≤ 2 ^ (ap + tp) * OW := Nat.mul_le_mul_right _ hkR.le
  have hkDw : sr2lakqnKap aD tD ap tp * OW ≤ 2 ^ (ap + tp) * OW := Nat.mul_le_mul_right _ hkD.le
  unfold sr2lakqnKap at hkR hkD hkRw hkDw ⊢
  obtain ⟨sA, eA⟩ : ∃ x, ∑ i ∈ range ap, aR i * 2 ^ i = x := ⟨_, rfl⟩
  obtain ⟨sT, eT⟩ : ∃ x, ∑ i ∈ range tp, tR i * 2 ^ i = x := ⟨_, rfl⟩
  obtain ⟨sA', eA'⟩ : ∃ x, ∑ i ∈ range ap, aD i * 2 ^ i = x := ⟨_, rfl⟩
  obtain ⟨sT', eT'⟩ : ∃ x, ∑ i ∈ range tp, tD i * 2 ^ i = x := ⟨_, rfl⟩
  rw [eA, eT] at hkR hkRw
  rw [eA', eT'] at hkD hkDw
  rw [eA] at bR
  rw [eT] at bT
  rw [eA'] at bR'
  rw [eT'] at bT'
  rw [eA, eT, eA', eT']
  have hpw : ∀ i < ap + tp, μ (POW + i) = ((2 ^ i : ℕ) : ℤ) := fun i hi => hpow i hi.le
  light_call (sr2lakqdDot_meets (d := d + 1) (A := AR) (B := POW) (n := ap) (W := 2 ^ (ap + tp))
    hdot hstd aR (fun i => 2 ^ i) haR (fun i hi => hpw i (by omega)) hsA (by omega) (by omega)
    hwP) with r1 μ1 ⟨hr1, hμ1⟩
  rw [eA] at hr1
  subst hμ1
  light_call (sr2lakqdDot_meets (d := d + 1) (A := TR) (B := POW) (n := tp) (W := 2 ^ (ap + tp))
    hdot hstd tR (fun i => 2 ^ i) htR (fun i hi => hpw i (by omega)) hsT (by omega) (by omega)
    hwP) with r2 μ2 ⟨hr2, hμ2⟩
  rw [eT] at hr2
  subst hμ2 hr1 hr2
  have hm2 : (sA : ℤ) * 2 ^ tp = ((sA * 2 ^ tp : ℕ) : ℤ) := by push_cast; ring
  have hm2' : (sA : ℤ) * ((2 ^ tp : ℕ) : ℤ) = ((sA * 2 ^ tp : ℕ) : ℤ) := by push_cast; ring
  have hm3 : (sA' : ℤ) * 2 ^ tp = ((sA' * 2 ^ tp : ℕ) : ℤ) := by push_cast; ring
  have hm3' : (sA' : ℤ) * ((2 ^ tp : ℕ) : ℤ) = ((sA' * 2 ^ tp : ℕ) : ℤ) := by push_cast; ring
  have hv1 : ((base + (sA * 2 ^ tp + sT) * OW : ℕ) : ℤ) + lim.space ≤ lim.word := by
    have : base + (sA * 2 ^ tp + sT) * OW ≤ base + 2 ^ (ap + tp) * OW + 2 ^ (ap + tp) := by omega
    have : ((base + (sA * 2 ^ tp + sT) * OW : ℕ) : ℤ) ≤
        ((base + 2 ^ (ap + tp) * OW + 2 ^ (ap + tp) : ℕ) : ℤ) := by exact_mod_cast this
    omega
  have hv2 : ((base + (sA' * 2 ^ tp + sT') * OW : ℕ) : ℤ) + lim.space ≤ lim.word := by
    have : base + (sA' * 2 ^ tp + sT') * OW ≤ base + 2 ^ (ap + tp) * OW + 2 ^ (ap + tp) := by
      omega
    have : ((base + (sA' * 2 ^ tp + sT') * OW : ℕ) : ℤ) ≤
        ((base + 2 ^ (ap + tp) * OW + 2 ^ (ap + tp) : ℕ) : ℤ) := by exact_mod_cast this
    omega
  have hv3 : ((sA * 2 ^ tp + sT : ℕ) : ℤ) ≤ ((2 ^ (ap + tp) : ℕ) : ℤ) := by exact_mod_cast hkR.le
  have hv4 : ((sA' * 2 ^ tp + sT' : ℕ) : ℤ) ≤ ((2 ^ (ap + tp) : ℕ) : ℤ) := by exact_mod_cast hkD.le
  have hv5 : (((sA * 2 ^ tp + sT) * OW : ℕ) : ℤ) = ((sA * 2 ^ tp + sT : ℕ) : ℤ) * (OW : ℤ) := by
    push_cast; ring
  have hv6 : (((sA' * 2 ^ tp + sT') * OW : ℕ) : ℤ) = ((sA' * 2 ^ tp + sT' : ℕ) : ℤ) * (OW : ℤ) := by
    push_cast; ring
  have hv7 : ((sA : ℤ) * 2 ^ tp + sT) * OW = ((sA * 2 ^ tp + sT : ℕ) : ℤ) * (OW : ℤ) := by
    push_cast; ring
  have hv8 : ((sA' : ℤ) * 2 ^ tp + sT') * OW = ((sA' * 2 ^ tp + sT' : ℕ) : ℤ) * (OW : ℤ) := by
    push_cast; ring
  have hv9 : (0 : ℤ) ≤ ((sA * 2 ^ tp + sT : ℕ) : ℤ) * (OW : ℤ) := by positivity
  have hv10 : (0 : ℤ) ≤ ((sA' * 2 ^ tp + sT' : ℕ) : ℤ) * (OW : ℤ) := by positivity
  light_set ((sA * 2 ^ tp + sT : ℕ) : ℤ)
  light_call (sr2lakqdDot_meets (d := d + 1) (A := AD) (B := POW) (n := ap) (W := 2 ^ (ap + tp))
    hdot hstd aD (fun i => 2 ^ i) haD (fun i hi => hpw i (by omega)) hsA' (by omega) (by omega)
    hwP) with r3 μ3 ⟨hr3, hμ3⟩
  rw [eA'] at hr3
  subst hμ3
  light_call (sr2lakqdDot_meets (d := d + 1) (A := TD) (B := POW) (n := tp) (W := 2 ^ (ap + tp))
    hdot hstd tD (fun i => 2 ^ i) htD (fun i hi => hpw i (by omega)) hsT' (by omega) (by omega)
    hwP) with r4 μ4 ⟨hr4, hμ4⟩
  rw [eT'] at hr4
  subst hμ4 hr3 hr4
  light_set ((sA' * 2 ^ tp + sT' : ℕ) : ℤ)
  light_store OUT ((base + (sA * 2 ^ tp + sT) * OW : ℕ) : ℤ)
  light_store (OUT + 1) ((base + (sA' * 2 ^ tp + sT') * OW : ℕ) : ℤ)
  light_if q1 q2 : sA * 2 ^ tp + sT = sA' * 2 ^ tp + sT'
  · light_store (OUT + 2) (1 : ℤ)
    light_set (0 : ℤ)
    refine ⟨rfl, ?_⟩
    rw [sr2lakqn_arr3, if_pos q1]
    simp
  · light_store (OUT + 2) (0 : ℤ)
    light_set (0 : ℤ)
    refine ⟨rfl, ?_⟩
    rw [sr2lakqn_arr3, if_neg q2]
    simp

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
# W16(a) affine kind RAM, class tests: the per-block caller (`ModSr2LayAffineKindRamQNBc`)

Prefix `sr2lakqn` (E4c/E4d). `sr2lakqnBcBody iKey iDiv iBlk` computes the arguments of the block
procedure `sr2lakqnBlkBody` for block `β` of one code from

* the layout record at `LAY` (header `LAY + j`, block record `RB = LAY + 28 + 18 β`),
* the type row `TR = CT + 18 g` (`g = blkTy β`) of the constant table (`sr2lakqnRow`),
* the per-code context passed as arguments,

in three stages (A: addresses, B: keys and divisions, E: the call) calls the keys `sr2lakqnKeyBody` (writing `ORb, ODb, [eqO]` at `WS`, which the block overwrites
later) and three divisions, and calls the block. Contract (generic in the block scalars `w`):
`sr2lakqnBc_meets`.

Args: `0 CT, 1 LAY, 2 β, 3 G, 4 FR, 5 LP, 6 PWA, 7 POW, 8 (unused), 9 WS, 10 LAW, 11 OLD,
12 LEN, 13 NEW, 14 FFR, 15 FFD, 16 [eqF]` (`FFR = OffFF + lsR·FFW`, `FFD = OffFF + lsD·FFW`).
Locals: `17 RB, 18 TR, 19 R/nF!, 20 R/nO!, 21 R/272, 22 A, 23 sink, 24 PSR, 25 DEL, 26 APRA,
27 TPRA, 28 SPRA`.

Type row (`18` entries): `0 nF, 1 nF!, 2 nO, 3 nO!, 4 ap, 5 tp, 6 nJ, 7 rho, 8 DEC offset,
9 TAB offset, 10 PR, 11 nC, 12 SPAN, 13 |a|, 14 [a < 0], 15 2^tp, 16 OW = 1 + nO, 17 SH`.
The step `A = −a = (2 [a<0] − 1)|a|`.
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

set_option linter.unusedSimpArgs false

/-! ## 1. The bodies -/

/-- **Stage A** (the per-block caller): addresses. -/
def sr2lakqnBcBody (iBb : ℕ) : Stmt :=
  .set 17 (v 1 +' k 28 +' k 18 *' v 2) ;;
  .set 18 (v 0 +' k 18 *' M (v 17)) ;;
  .set 24 (M (v 1 +' k 2) +' M (v 1 +' k 1) +' M (v 1 +' k 7) +' M (v 1 +' k 6)) ;;
  .set 25 (M (v 1 +' k 7) +' M (v 1 +' k 6) +' M (v 1 +' k 5) +' M (v 1 +' k 4) +'
    M (v 1 +' k 3)) ;;
  .set 28 (v 3 +' v 24 +' M (v 1 +' k 5)) ;;
  .set 26 (v 28 +' M (v 1 +' k 4) +' M (v 17 +' k 5)) ;;
  .set 27 (v 3 +' M (v 1 +' k 2) +' M (v 1 +' k 1) +' M (v 1 +' k 7) +' M (v 17 +' k 8)) ;;
  .call iBb [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9, v 10, v 11, v 12, v 13, v 14, v 15, v 16, v 17, v 18, v 19, v 20, v 21, v 22, v 23, v 24, v 25, v 26, v 27, v 28] 29 ;;
  .set 0 (k 0)

/-- **Stage B**: the keys (at `WS`), the three quotients and the step `A`. -/
def sr2lakqnBbBody (iKey iDiv iBe : ℕ) : Stmt :=
  .call iKey [v 26, v 27, M (v 18 +' k 4), M (v 18 +' k 5), v 7, v 26 +' v 25, v 27 +' v 25,
    M (v 1 +' k 15) +' M (v 17 +' k 17), M (v 18 +' k 16), v 9, M (v 18 +' k 15)] 23 ;;
  .call iDiv [M (v 1 +' k 17), M (v 18 +' k 1)] 19 ;;
  .call iDiv [M (v 1 +' k 17), M (v 18 +' k 3)] 20 ;;
  .call iDiv [M (v 1 +' k 17), k 272] 21 ;;
  .set 22 (k 2 *' M (v 18 +' k 14) *' M (v 18 +' k 13) -' M (v 18 +' k 13)) ;;
  .call iBe [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9, v 10, v 11, v 12, v 13, v 14, v 15, v 16, v 17, v 18, v 19, v 20, v 21, v 22, v 23, v 24, v 25, v 26, v 27, v 28] 29 ;;
  .set 0 (k 0)

/-- **Stage E**: the block call. -/
def sr2lakqnBeBody (iBlk : ℕ) : Stmt :=
  .call iBlk [M (v 18), M (v 18 +' k 1), M (v 18 +' k 2), M (v 18 +' k 3), M (v 1 +' k 17), v 19,
    v 20, v 21, v 5, v 4, v 14 +' M (v 17 +' k 16), v 15 +' M (v 17 +' k 16), v 16, M (v 9),
    M (v 9 +' k 1), M (v 9 +' k 2), M (v 1 +' k 1), v 3 +' M (v 1 +' k 2),
    M (v 17 +' k 1) *' M (v 1 +' k 1), M (v 18 +' k 4), v 26, v 26 +' v 25, M (v 18 +' k 5), v 27,
    v 27 +' v 25, M (v 18 +' k 6), M (v 17 +' k 4), v 28, v 28 +' v 25, M (v 1 +' k 13),
    M (v 18 +' k 7), v 6, M (v 1 +' k 11), M (v 1 +' k 12) +' M (v 17 +' k 3) *' M (v 1 +' k 11),
    v 9, v 0 +' M (v 18 +' k 8), v 0 +' M (v 18 +' k 9), M (v 18 +' k 10), M (v 18 +' k 11), v 10,
    M (v 18 +' k 12), v 11, v 12, M (v 18 +' k 17), v 22, v 13] 29 ;;
  .set 0 (k 0)

/-! ## 2. Stage A -/

section A

variable {lim : Limits} {P : Program} {p iBb d : ℕ}

set_option maxHeartbeats 8000000 in
theorem sr2lakqnBcA_meets (hp : P[p]? = some (sr2lakqnBcBody iBb)) (hstd : Std lim) {μ : ℕ → ℤ}
    {CT LAY β G FR LP PWA POW WS LAW OLD LEN NEW FFR FFD BF : ℕ}
    {dX dZ AP SP RL TP RT offap offtp g RB TR SPRA APRA TPRA DEL TB : ℕ}
    {Q : ℤ → (ℕ → ℤ) → Prop}
    (hRB : RB = LAY + 28 + 18 * β) (hTR : TR = CT + 18 * g)
    (hSPRA : SPRA = G + (dZ + dX + RT + TP) + RL) (hAPRA : APRA = SPRA + SP + offap)
    (hTPRA : TPRA = G + dZ + dX + RT + offtp) (hDEL : DEL = RT + TP + RL + SP + AP)
    (hL1 : μ (LAY + 1) = dX) (hL2 : μ (LAY + 2) = dZ) (hL3 : μ (LAY + 3) = AP)
    (hL4 : μ (LAY + 4) = SP) (hL5 : μ (LAY + 5) = RL) (hL6 : μ (LAY + 6) = TP)
    (hL7 : μ (LAY + 7) = RT) (hB0 : μ RB = g) (hB5 : μ (RB + 5) = offap)
    (hB8 : μ (RB + 8) = offtp)
    (hsRB : RB + 18 ≤ lim.space) (hsTR : TR ≤ lim.space) (hsA : APRA + DEL ≤ lim.space)
    (hsT : TPRA ≤ lim.space)
    (hd : d + 1 < lim.depth)
    (hB : Meets lim P iBb (d + 1) [(CT : ℤ), (LAY : ℤ), (β : ℤ), (G : ℤ), (FR : ℤ), (LP : ℤ), (PWA : ℤ), (POW : ℤ), 0, (WS : ℤ), (LAW : ℤ), (OLD : ℤ), (LEN : ℤ), (NEW : ℤ), (FFR : ℤ), (FFD : ℤ), (BF : ℤ), (RB : ℤ), (TR : ℤ), 0, 0, 0, 0, 0, ((dZ + dX + RT + TP : ℕ) : ℤ), (DEL : ℤ), (APRA : ℤ), (TPRA : ℤ), (SPRA : ℤ)] μ TB Q) :
    Meets lim P p d [(CT : ℤ), (LAY : ℤ), (β : ℤ), (G : ℤ), (FR : ℤ), (LP : ℤ), (PWA : ℤ), (POW : ℤ), 0, (WS : ℤ), (LAW : ℤ), (OLD : ℤ), (LEN : ℤ), (NEW : ℤ), (FFR : ℤ), (FFD : ℤ), (BF : ℤ)] μ (TB + 400) fun r μ' => r = 0 ∧ ∃ r', Q r' μ' := by
  refine Meets.of_body hp ?_
  unfold sr2lakqnBcBody
  have hsw := hstd.space_le
  have hc100 := hstd.const_le
  have aL1 : ((LAY : ℤ) + 1).toNat = LAY + 1 := by omega
  have aL2 : ((LAY : ℤ) + 2).toNat = LAY + 2 := by omega
  have aL3 : ((LAY : ℤ) + 3).toNat = LAY + 3 := by omega
  have aL4 : ((LAY : ℤ) + 4).toNat = LAY + 4 := by omega
  have aL5 : ((LAY : ℤ) + 5).toNat = LAY + 5 := by omega
  have aL6 : ((LAY : ℤ) + 6).toNat = LAY + 6 := by omega
  have aL7 : ((LAY : ℤ) + 7).toNat = LAY + 7 := by omega
  have aB5 : ((RB : ℤ) + 5).toNat = RB + 5 := by omega
  have aB8 : ((RB : ℤ) + 8).toNat = RB + 8 := by omega
  clear hp
  light_set ((RB : ℕ) : ℤ)
  light_set ((TR : ℕ) : ℤ) using hB0
  light_set ((dZ + dX + RT + TP : ℕ) : ℤ) using aL1, aL2, aL6, aL7, hL1, hL2, hL6, hL7
  light_set ((DEL : ℕ) : ℤ) using aL3, aL4, aL5, aL6, aL7, hL3, hL4, hL5, hL6, hL7
  light_set ((SPRA : ℕ) : ℤ) using aL5, hL5
  light_set ((APRA : ℕ) : ℤ) using aL4, hL4, aB5, hB5
  light_set ((TPRA : ℕ) : ℤ) using aL1, aL2, aL7, hL1, hL2, hL7, aB8, hB8
  light_call hB with r μ' hQ
  light_set (0 : ℤ)
  exact ⟨rfl, r, hQ⟩

end A

/-! ## 3. Stage B -/

section B

variable {lim : Limits} {P : Program} {p iKey iDot iDiv iBe d : ℕ}

set_option maxHeartbeats 16000000 in
theorem sr2lakqnBcB_meets (hp : P[p]? = some (sr2lakqnBbBody iKey iDiv iBe))
    (hkey : P[iKey]? = some (sr2lakqnKeyBody iDot)) (hdot : P[iDot]? = some sr2lakqdDotBody)
    (hdiv : P[iDiv]? = some srDivNatBody) (hstd : Std lim) {μ : ℕ → ℤ}
    {CT LAY β G FR LP PWA POW WS LAW OLD LEN NEW FFR FFD BF : ℕ}
    {RB TR PSR DEL APRA TPRA SPRA R fF fO ap tp OW aa ng OffOF OFoff TB : ℕ}
    {Q : ℤ → (ℕ → ℤ) → Prop} (aR tR aD tD : ℕ → ℕ)
    (hL15 : μ (LAY + 15) = OffOF) (hL17 : μ (LAY + 17) = R) (hB17 : μ (RB + 17) = OFoff)
    (hT1 : μ (TR + 1) = fF) (hT3 : μ (TR + 3) = fO) (hT4 : μ (TR + 4) = ap)
    (hT5 : μ (TR + 5) = tp) (hT13 : μ (TR + 13) = aa) (hT14 : μ (TR + 14) = ng)
    (hT15 : μ (TR + 15) = ((2 ^ tp : ℕ) : ℤ)) (hT16 : μ (TR + 16) = OW)
    (hLw : LAY + 18 ≤ WS) (hRw : RB + 18 ≤ WS) (hTw : TR + 18 ≤ WS)
    (hfF : 1 ≤ fF) (hfO : 1 ≤ fO) (hng : ng ≤ 1)
    (haR : ∀ i < ap, μ (APRA + i) = aR i) (htR : ∀ i < tp, μ (TPRA + i) = tR i)
    (haD : ∀ i < ap, μ (APRA + DEL + i) = aD i) (htD : ∀ i < tp, μ (TPRA + DEL + i) = tD i)
    (h1aR : ∀ i, aR i ≤ 1) (h1tR : ∀ i, tR i ≤ 1) (h1aD : ∀ i, aD i ≤ 1) (h1tD : ∀ i, tD i ≤ 1)
    (hpow : ∀ i ≤ ap + tp, μ (POW + i) = ((2 ^ i : ℕ) : ℤ))
    (hdO : ∀ x ∈ [APRA, TPRA, APRA + DEL, TPRA + DEL], WS + 3 ≤ x ∨ x + ap + tp ≤ WS)
    (hdP : WS + 3 ≤ POW ∨ POW + ap + tp + 1 ≤ WS)
    (hsA : APRA + DEL + ap ≤ lim.space) (hsT : TPRA + DEL + tp ≤ lim.space)
    (hsP : POW + ap + tp + 1 ≤ lim.space) (hsO : WS + 3 ≤ lim.space)
    (hw : ((OffOF + OFoff + 2 ^ (ap + tp) * OW + 2 ^ (ap + tp) : ℕ) : ℤ) + lim.space ≤ lim.word)
    (hwR : ((R + fF + fO + 273 : ℕ) : ℤ) ≤ lim.word)
    (haaw : ((2 * aa : ℕ) : ℤ) + lim.space ≤ lim.word)
    (hd : d + 2 < lim.depth)
    (hB : Meets lim P iBe (d + 1) [(CT : ℤ), (LAY : ℤ), (β : ℤ), (G : ℤ), (FR : ℤ), (LP : ℤ), (PWA : ℤ), (POW : ℤ), 0, (WS : ℤ), (LAW : ℤ), (OLD : ℤ), (LEN : ℤ), (NEW : ℤ), (FFR : ℤ), (FFD : ℤ), (BF : ℤ), (RB : ℤ), (TR : ℤ), ((R / fF : ℕ) : ℤ), ((R / fO : ℕ) : ℤ), ((R / 272 : ℕ) : ℤ), 2 * (ng : ℤ) * aa - aa, 0, (PSR : ℤ), (DEL : ℤ), (APRA : ℤ), (TPRA : ℤ), (SPRA : ℤ)]
      (sr2lakqnArr (sr2lakqnK3 (OffOF + OFoff + sr2lakqnKap aR tR ap tp * OW)
        (OffOF + OFoff + sr2lakqnKap aD tD ap tp * OW)
        (if sr2lakqnKap aR tR ap tp = sr2lakqnKap aD tD ap tp then 1 else 0)) WS 3 μ) TB Q) :
    Meets lim P p d [(CT : ℤ), (LAY : ℤ), (β : ℤ), (G : ℤ), (FR : ℤ), (LP : ℤ), (PWA : ℤ), (POW : ℤ), 0, (WS : ℤ), (LAW : ℤ), (OLD : ℤ), (LEN : ℤ), (NEW : ℤ), (FFR : ℤ), (FFD : ℤ), (BF : ℤ), (RB : ℤ), (TR : ℤ), 0, 0, 0, 0, 0, (PSR : ℤ), (DEL : ℤ), (APRA : ℤ), (TPRA : ℤ), (SPRA : ℤ)] μ
      (TB + sr2lakqnKeyT ap tp + srDivNatSteps R fF + srDivNatSteps R fO + srDivNatSteps R 272 + 500)
      fun r μ' => r = 0 ∧ ∃ r', Q r' μ' := by
  refine Meets.of_body hp ?_
  unfold sr2lakqnBbBody
  have hsw := hstd.space_le
  have hc100 := hstd.const_le
  have aL15 : ((LAY : ℤ) + 15).toNat = LAY + 15 := by omega
  have aL17 : ((LAY : ℤ) + 17).toNat = LAY + 17 := by omega
  have aB17 : ((RB : ℤ) + 17).toNat = RB + 17 := by omega
  have aT1 : ((TR : ℤ) + 1).toNat = TR + 1 := by omega
  have aT3 : ((TR : ℤ) + 3).toNat = TR + 3 := by omega
  have aT4 : ((TR : ℤ) + 4).toNat = TR + 4 := by omega
  have aT5 : ((TR : ℤ) + 5).toNat = TR + 5 := by omega
  have aT13 : ((TR : ℤ) + 13).toNat = TR + 13 := by omega
  have aT14 : ((TR : ℤ) + 14).toNat = TR + 14 := by omega
  have aT15 : ((TR : ℤ) + 15).toNat = TR + 15 := by omega
  have aT16 : ((TR : ℤ) + 16).toNat = TR + 16 := by omega
  obtain ⟨K, hK⟩ : ∃ K, K = OffOF + OFoff + 2 ^ (ap + tp) * OW + 2 ^ (ap + tp) := ⟨_, rfl⟩
  have hKw : (K : ℤ) + lim.space ≤ lim.word := by rw [hK]; exact hw
  have hK1 : OffOF + OFoff ≤ K := by
    rw [hK]; exact (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
  have hK2 : 2 ^ tp ≤ K := by
    have : 2 ^ tp ≤ 2 ^ (ap + tp) := Nat.pow_le_pow_right (by norm_num) (by omega)
    exact this.trans (by rw [hK]; exact Nat.le_add_left _ _)
  have hK3 : OW ≤ K := by
    have : 1 ≤ 2 ^ (ap + tp) := Nat.one_le_two_pow
    have : OW ≤ 2 ^ (ap + tp) * OW := Nat.le_mul_of_pos_left _ this
    exact this.trans (by rw [hK]; exact (Nat.le_add_left _ _).trans (Nat.le_add_right _ _))
  clear hK
  clear hp
  light_call (sr2lakqnKey_meets (d := d + 1) (AR := APRA) (TR := TPRA) (ap := ap) (tp := tp)
    (POW := POW) (AD := APRA + DEL) (TD := TPRA + DEL) (base := OffOF + OFoff) (OW := OW)
    (OUT := WS) hkey hdot hstd aR tR aD tD haR htR haD htD h1aR h1tR h1aD h1tD hpow hdO hdP
    (by omega) (by omega) hsA hsT hsP hsO hw (by omega))
    using aL15, aB17, aT4, aT5, aT15, aT16, hL15, hB17, hT4, hT5, hT15, hT16 with r1 μ1 ⟨rfl, hμ1⟩
  subst hμ1
  set μ1 := sr2lakqnArr (sr2lakqnK3 (OffOF + OFoff + sr2lakqnKap aR tR ap tp * OW)
        (OffOF + OFoff + sr2lakqnKap aD tD ap tp * OW)
        (if sr2lakqnKap aR tR ap tp = sr2lakqnKap aD tD ap tp then 1 else 0)) WS 3 μ with hμ1
  have e : ∀ a, a < WS → μ1 a = μ a := fun a ha => sr2lakqn_arr_out _ _ _ _ _ (Or.inl ha)
  have gL17 : μ1 (LAY + 17) = R := by rw [e _ (by omega), hL17]
  have gT1 : μ1 (TR + 1) = fF := by rw [e _ (by omega), hT1]
  have gT3 : μ1 (TR + 3) = fO := by rw [e _ (by omega), hT3]
  have gT13 : μ1 (TR + 13) = aa := by rw [e _ (by omega), hT13]
  have gT14 : μ1 (TR + 14) = ng := by rw [e _ (by omega), hT14]
  light_call (srDivNat_meets (d := d + 1) (a := R) (b := fF) (μ := μ1) hdiv hfF
    (by push_cast at hwR ⊢; omega)) using aL17, aT1, gL17, gT1 with r2 μ2 ⟨rfl, rfl⟩
  light_call (srDivNat_meets (d := d + 1) (a := R) (b := fO) (μ := μ1) hdiv hfO
    (by push_cast at hwR ⊢; omega)) using aL17, aT3, gL17, gT3 with r3 μ3 ⟨rfl, rfl⟩
  light_call (srDivNat_meets (d := d + 1) (a := R) (b := 272) (μ := μ1) hdiv (by norm_num)
    (by push_cast at hwR ⊢; omega)) using aL17, gL17 with r4 μ4 ⟨rfl, rfl⟩
  have hn0 : (0 : ℤ) ≤ (ng : ℤ) * aa := by positivity
  have hn1 : (ng : ℤ) * aa ≤ aa := by
    have : (ng : ℤ) ≤ 1 := by exact_mod_cast hng
    nlinarith
  have hm : 2 * (ng : ℤ) * aa = 2 * ((ng : ℤ) * aa) := by ring
  light_set (2 * (ng : ℤ) * aa - aa) using aT13, aT14, gT13, gT14
  light_call hB with r5 μ5 hQ
  light_set (0 : ℤ)
  exact ⟨rfl, r5, hQ⟩

end B

/-! ## 4. Stage E -/

section E

variable {lim : Limits} {P : Program} {p iBlk d : ℕ}

set_option maxHeartbeats 16000000 in
theorem sr2lakqnBcE_meets (hp : P[p]? = some (sr2lakqnBeBody iBlk)) (hstd : Std lim)
    (w : Sr2lakqnWP) {μ : ℕ → ℤ}
    {CT LAY β G FR PWA POW WS LAW OLD LEN NEW FFR FFD : ℕ}
    {RB TR PSR DEL APRA TPRA SPRA dZ it DECo TABo PR nC SPAN SH TB : ℕ} {A : ℤ}
    {Q : ℤ → (ℕ → ℤ) → Prop}
    (hT0 : μ (TR) = ((w.nF : ℕ) : ℤ)) (hT1 : μ (TR + 1) = ((Nat.factorial w.nF : ℕ) : ℤ)) (hT2 : μ (TR + 2) = ((w.nO : ℕ) : ℤ))
    (hT3 : μ (TR + 3) = ((Nat.factorial w.nO : ℕ) : ℤ)) (hT4 : μ (TR + 4) = ((w.ap : ℕ) : ℤ)) (hT5 : μ (TR + 5) = ((w.tp : ℕ) : ℤ))
    (hT6 : μ (TR + 6) = ((w.nJ : ℕ) : ℤ)) (hT7 : μ (TR + 7) = ((w.rho : ℕ) : ℤ)) (hT8 : μ (TR + 8) = ((DECo : ℕ) : ℤ))
    (hT9 : μ (TR + 9) = ((TABo : ℕ) : ℤ)) (hT10 : μ (TR + 10) = ((PR : ℕ) : ℤ)) (hT11 : μ (TR + 11) = ((nC : ℕ) : ℤ))
    (hT12 : μ (TR + 12) = ((SPAN : ℕ) : ℤ)) (hT17 : μ (TR + 17) = ((SH : ℕ) : ℤ)) (hL1 : μ (LAY + 1) = ((w.dX : ℕ) : ℤ))
    (hL2 : μ (LAY + 2) = ((dZ : ℕ) : ℤ)) (hL11 : μ (LAY + 11) = ((w.dIn : ℕ) : ℤ)) (hL12 : μ (LAY + 12) = ((w.OffP : ℕ) : ℤ))
    (hL13 : μ (LAY + 13) = ((w.OffT : ℕ) : ℤ)) (hL17 : μ (LAY + 17) = ((w.R : ℕ) : ℤ)) (hB1 : μ (RB + 1) = ((w.offnF : ℕ) : ℤ))
    (hB3 : μ (RB + 3) = ((w.offrho : ℕ) : ℤ)) (hB4 : μ (RB + 4) = ((w.offnJ : ℕ) : ℤ)) (hB16 : μ (RB + 16) = ((it : ℕ) : ℤ))
    (hW0 : μ (WS) = ((w.ORb : ℕ) : ℤ)) (hW1 : μ (WS + 1) = ((w.ODb : ℕ) : ℤ)) (hW2 : μ (WS + 2) = ((sr2lakqnB w.eqO : ℕ) : ℤ))
    (hFRb : w.FRb = FFR + it) (hFDb : w.FDb = FFD + it)
    (hsT : TR + 18 ≤ lim.space) (hsL : LAY + 18 ≤ lim.space) (hsB : RB + 18 ≤ lim.space)
    (hsW : WS + 3 ≤ lim.space) (hsG : G + dZ ≤ lim.space) (hsA : APRA + DEL ≤ lim.space)
    (hsTP : TPRA + DEL ≤ lim.space) (hsS : SPRA + DEL ≤ lim.space)
    (hsC : CT + TABo ≤ lim.space) (hDT : DECo ≤ TABo)
    (hwF : (w.FRb : ℤ) + w.FDb + lim.space ≤ lim.word)
    (hwE : ((w.offnF * w.dX + (w.OffP + w.offrho * w.dIn) : ℕ) : ℤ) + lim.space ≤ lim.word)
    (hd : d + 1 < lim.depth)
    (hB : Meets lim P iBlk (d + 1) (sr2lakqnWsArgs w FR (G + dZ) (w.offnF * w.dX) APRA (APRA + DEL)
      TPRA (TPRA + DEL) SPRA (SPRA + DEL) PWA (w.OffP + w.offrho * w.dIn) WS ++
        [((CT + DECo : ℕ) : ℤ), ((CT + TABo : ℕ) : ℤ), (PR : ℤ), (nC : ℤ), (LAW : ℤ), (SPAN : ℤ),
          (OLD : ℤ), (LEN : ℤ), (SH : ℤ), A, (NEW : ℤ)]) μ TB Q) :
    Meets lim P p d [(CT : ℤ), (LAY : ℤ), (β : ℤ), (G : ℤ), (FR : ℤ), (w.LP : ℤ), (PWA : ℤ), (POW : ℤ), 0, (WS : ℤ), (LAW : ℤ), (OLD : ℤ), (LEN : ℤ), (NEW : ℤ), (FFR : ℤ), (FFD : ℤ), (sr2lakqnB w.eqF : ℤ), (RB : ℤ), (TR : ℤ), ((w.R / Nat.factorial w.nF : ℕ) : ℤ), ((w.R / Nat.factorial w.nO : ℕ) : ℤ), ((w.R / 272 : ℕ) : ℤ), A, 0, (PSR : ℤ), (DEL : ℤ), (APRA : ℤ), (TPRA : ℤ), (SPRA : ℤ)] μ (TB + 600) fun r μ' => r = 0 ∧ ∃ r', Q r' μ' := by
  refine Meets.of_body hp ?_
  unfold sr2lakqnBeBody
  have hsw := hstd.space_le
  have hc100 := hstd.const_le
  have aT1 : ((TR : ℤ) + 1).toNat = TR + 1 := by norm_cast
  have aT2 : ((TR : ℤ) + 2).toNat = TR + 2 := by norm_cast
  have aT3 : ((TR : ℤ) + 3).toNat = TR + 3 := by norm_cast
  have aT4 : ((TR : ℤ) + 4).toNat = TR + 4 := by norm_cast
  have aT5 : ((TR : ℤ) + 5).toNat = TR + 5 := by norm_cast
  have aT6 : ((TR : ℤ) + 6).toNat = TR + 6 := by norm_cast
  have aT7 : ((TR : ℤ) + 7).toNat = TR + 7 := by norm_cast
  have aT8 : ((TR : ℤ) + 8).toNat = TR + 8 := by norm_cast
  have aT9 : ((TR : ℤ) + 9).toNat = TR + 9 := by norm_cast
  have aT10 : ((TR : ℤ) + 10).toNat = TR + 10 := by norm_cast
  have aT11 : ((TR : ℤ) + 11).toNat = TR + 11 := by norm_cast
  have aT12 : ((TR : ℤ) + 12).toNat = TR + 12 := by norm_cast
  have aT17 : ((TR : ℤ) + 17).toNat = TR + 17 := by norm_cast
  have aL1 : ((LAY : ℤ) + 1).toNat = LAY + 1 := by norm_cast
  have aL2 : ((LAY : ℤ) + 2).toNat = LAY + 2 := by norm_cast
  have aL11 : ((LAY : ℤ) + 11).toNat = LAY + 11 := by norm_cast
  have aL12 : ((LAY : ℤ) + 12).toNat = LAY + 12 := by norm_cast
  have aL13 : ((LAY : ℤ) + 13).toNat = LAY + 13 := by norm_cast
  have aL17 : ((LAY : ℤ) + 17).toNat = LAY + 17 := by norm_cast
  have aB1 : ((RB : ℤ) + 1).toNat = RB + 1 := by norm_cast
  have aB3 : ((RB : ℤ) + 3).toNat = RB + 3 := by norm_cast
  have aB4 : ((RB : ℤ) + 4).toNat = RB + 4 := by norm_cast
  have aB16 : ((RB : ℤ) + 16).toNat = RB + 16 := by norm_cast
  have aW1 : ((WS : ℤ) + 1).toNat = WS + 1 := by norm_cast
  have aW2 : ((WS : ℤ) + 2).toNat = WS + 2 := by norm_cast
  obtain ⟨E1, hE1⟩ : ∃ x, x = w.offnF * w.dX := ⟨_, rfl⟩
  obtain ⟨E2, hE2⟩ : ∃ x, x = w.offrho * w.dIn := ⟨_, rfl⟩
  have e1 : (w.offnF : ℤ) * w.dX = E1 := by rw [hE1]; push_cast; ring
  have e2 : (w.offrho : ℤ) * w.dIn = E2 := by rw [hE2]; push_cast; ring
  rw [← hE1, ← hE2] at hB
  rw [← hE1, ← hE2] at hwE
  push_cast at hwE
  clear hp hE1 hE2
  have hF1 : (FFR : ℤ) + (it : ℤ) = (w.FRb : ℤ) := by rw [hFRb]; push_cast; ring
  have hF2 : (FFD : ℤ) + (it : ℤ) = (w.FDb : ℤ) := by rw [hFDb]; push_cast; ring
  have hE10 : (0 : ℤ) ≤ E1 := by positivity
  have hE20 : (0 : ℤ) ≤ E2 := by positivity
  refine Ends.callToThen hB ?_ ?_ (by omega) ?_
  · rintro r μ' hQ
    light_set (0 : ℤ)
    exact ⟨rfl, r, hQ⟩
  · refine ⟨fun e he => ?_, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [Expr.Safe, frame, Limits.Addr, abs_le, hT0, hT1, aT1, hT2, aT2, hT3, aT3, hT4, aT4, hT5, aT5, hT6, aT6, hT7, aT7, hT8, aT8, hT9, aT9, hT10, aT10, hT11, aT11, hT12, aT12, hT17, aT17, hL1, aL1, hL2, aL2, hL11, aL11, hL12, aL12, hL13, aL13, hL17, aL17, hB1, aB1, hB3, aB3, hB4, aB4, hB16, aB16, hW0, hW1, aW1, hW2, aW2, e1, e2, e1, e2] <;>
        (clear hB hFRb hFDb hT0 hT1 aT1 hT2 aT2 hT3 aT3 hT4 aT4 hT5 aT5 hT6 aT6 hT7 aT7 hT8 aT8 hT9 aT9 hT10 aT10 hT11 aT11 hT12 aT12 hT17 aT17 hL1 aL1 hL2 aL2 hL11 aL11 hL12 aL12 hL13 aL13 hL17 aL17 hB1 aB1 hB3 aB3 hB4 aB4 hB16 aB16 hW0 hW1 aW1 hW2 aW2 e1 e2; omega)
    · simp [Expr.val, frame, sr2lakqnWsArgs, hT0, hT1, aT1, hT2, aT2, hT3, aT3, hT4, aT4, hT5, aT5, hT6, aT6, hT7, aT7, hT8, aT8, hT9, aT9, hT10, aT10, hT11, aT11, hT12, aT12, hT17, aT17, hL1, aL1, hL2, aL2, hL11, aL11, hL12, aL12, hL13, aL13, hL17, aL17, hB1, aB1, hB3, aB3, hB4, aB4, hB16, aB16, hW0, hW1, aW1, hW2, aW2, e1, e2, e1, e2, hF1, hF2]
  · simp [Expr.cost]; omega

end E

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
# W16(a) affine kind RAM, class tests: the constant table (`ModSr2LayAffineKindRamQNCt`)

Prefix `sr2lakqn` (E4c/E4d). Math only. The constant table `sr2lakqnCT nb tys a` of the class
procedure, generic in the number of types `nb`, the types `tys` and the integer coefficients
`a g` (for class `p` at `L`: `a = sr2lakqdA L p`). It is written once per call by `sr2lkrcBody`.

Layout: the type rows `sr2lakqnRow` (18 entries, row `g` at `18 g`), then for each type the block
tables `DEC_g ++ TAB_g` at `sr2lakqnCO g` (`DEC_g[v·nC + k] = (sr2lakqbDec Rs v)[k]`,
`TAB_g[v] = sr2lakqbTab ty (sr2lakqbDec Rs v)`).
Row: `0 nF, 1 nF!, 2 nO, 3 nO!, 4 ap, 5 tp, 6 nJ, 7 rho, 8 CO, 9 CO + PR·nC, 10 PR, 11 nC,
12 SPAN, 13 |a|, 14 [a < 0], 15 2^tp, 16 1 + nO, 17 |a|·SPAN` (as in `ModSr2LayAffineKindRamQNBc`).
-/

namespace APSPResearch.Modular.SharedRows

open Finset

/-! ## 1. Indexing a flattened list -/

theorem sr2lakqn_flat_len (f : ℕ → List ℕ) :
    ∀ n, ((List.range n).flatMap f).length = ∑ h ∈ range n, (f h).length :=
  RamLib.length_flatMap_range_off f

theorem sr2lakqn_flat_getD (f : ℕ → List ℕ) :
    ∀ (n g i : ℕ), g < n → i < (f g).length →
      ((List.range n).flatMap f).getD ((∑ h ∈ range g, (f h).length) + i) 0 = (f g).getD i 0 :=
  fun _ _ _ hg hi => RamLib.getD_flatMap_range_off f hg hi 0

/-! ## 2. The table -/

section Tab

variable (ty : Sr2lakTy)

/-- Product and length of the radices of a type. -/
def sr2lakqnPR : ℕ := (sr2lakqbRs ty).prod
def sr2lakqnNC : ℕ := (sr2lakqbRs ty).length
/-- The block span `17 (nF + nO)`. -/
def sr2lakqnSpan : ℕ := 17 * (ty.nF + ty.nO)

/-- The decoding table `DEC[v·nC + k]`. -/
def sr2lakqnDecL : List ℕ :=
  (List.range (sr2lakqnPR ty * sr2lakqnNC ty)).map fun i =>
    (sr2lakqbDec (sr2lakqbRs ty) (i / sr2lakqnNC ty)).getD (i % sr2lakqnNC ty) 0

/-- The crossing table `TAB[v]`. -/
def sr2lakqnTabL : List ℕ :=
  (List.range (sr2lakqnPR ty)).map fun v => sr2lakqbTab ty (sr2lakqbDec (sr2lakqbRs ty) v)

/-- The block tables of a type. -/
def sr2lakqnBlkL : List ℕ := sr2lakqnDecL ty ++ sr2lakqnTabL ty

theorem sr2lakqn_blkL_length :
    (sr2lakqnBlkL ty).length = sr2lakqnPR ty * sr2lakqnNC ty + sr2lakqnPR ty := by
  simp [sr2lakqnBlkL, sr2lakqnDecL, sr2lakqnTabL]

theorem sr2lakqn_nC_pos : 0 < sr2lakqnNC ty := by
  unfold sr2lakqnNC; rw [sr2lakqn_rs_length]; omega

theorem sr2lakqn_decL_get {v k : ℕ} (hv : v < sr2lakqnPR ty) (hk : k < sr2lakqnNC ty) :
    (sr2lakqnBlkL ty).getD (v * sr2lakqnNC ty + k) 0 =
      (sr2lakqbDec (sr2lakqbRs ty) v).getD k 0 := by
  have hn := sr2lakqn_nC_pos ty
  have hlt : v * sr2lakqnNC ty + k < sr2lakqnPR ty * sr2lakqnNC ty := by
    calc v * sr2lakqnNC ty + k < v * sr2lakqnNC ty + sr2lakqnNC ty := by omega
      _ = (v + 1) * sr2lakqnNC ty := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ hv
  unfold sr2lakqnBlkL
  rw [List.getD_append _ _ _ _ (by simp [sr2lakqnDecL]; exact hlt)]
  unfold sr2lakqnDecL
  rw [List.getD_eq_getElem _ _ (by simpa using hlt)]
  simp only [List.getElem_map, List.getElem_range]
  rw [show (v * sr2lakqnNC ty + k) / sr2lakqnNC ty = v by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt hk, zero_add],
    show (v * sr2lakqnNC ty + k) % sr2lakqnNC ty = k by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hk]]

theorem sr2lakqn_tabL_get {v : ℕ} (hv : v < sr2lakqnPR ty) :
    (sr2lakqnBlkL ty).getD (sr2lakqnPR ty * sr2lakqnNC ty + v) 0 =
      sr2lakqbTab ty (sr2lakqbDec (sr2lakqbRs ty) v) := by
  unfold sr2lakqnBlkL
  rw [List.getD_append_right _ _ _ _ (by simp [sr2lakqnDecL])]
  simp [sr2lakqnDecL, sr2lakqnTabL, hv]

/-- The crossing table is at most the span. -/
theorem sr2lakqn_tab_le (x : List ℕ) : sr2lakqbTab ty x ≤ sr2lakqnSpan ty := by
  unfold sr2lakqbTab sr2lakqbTabF sr2lakqbTabO sr2lakqnSpan
  have h1 : ∀ (n : ℕ) (f : ℕ → ℕ), (∀ q, f q ≤ 17) → ∑ q ∈ range n, f q ≤ 17 * n := fun n f hf => by
    calc ∑ q ∈ range n, f q ≤ ∑ _q ∈ range n, 17 := sum_le_sum fun q _ => hf q
      _ = 17 * n := by simp [mul_comm]
  dsimp only
  refine (Nat.add_le_add (h1 ty.nF _ fun q => srSiteExch_le_17 _ _ _)
    (h1 ty.nO _ fun q => srSiteExch_le_17 _ _ _)).trans (by omega)

end Tab

section CT

variable (nb : ℕ) (tys : ℕ → Sr2lakTy) (a : ℕ → ℤ)

/-- The offset of the block tables of type `g`. -/
def sr2lakqnCO (g : ℕ) : ℕ := 18 * nb + ∑ h ∈ range g, (sr2lakqnBlkL (tys h)).length

/-- **The type row** of type `g`. -/
def sr2lakqnRow (g : ℕ) : List ℕ :=
  [(tys g).nF, Nat.factorial (tys g).nF, (tys g).nO, Nat.factorial (tys g).nO, (tys g).ap,
    (tys g).tp, (tys g).nJ, (tys g).rho, sr2lakqnCO nb tys g,
    sr2lakqnCO nb tys g + sr2lakqnPR (tys g) * sr2lakqnNC (tys g), sr2lakqnPR (tys g),
    sr2lakqnNC (tys g), sr2lakqnSpan (tys g), (a g).natAbs, if a g < 0 then 1 else 0,
    2 ^ (tys g).tp, 1 + (tys g).nO, (a g).natAbs * sr2lakqnSpan (tys g)]

theorem sr2lakqn_row_length (g : ℕ) : (sr2lakqnRow nb tys a g).length = 18 := rfl

/-- **The constant table.** -/
def sr2lakqnCT : List ℕ :=
  (List.range nb).flatMap (sr2lakqnRow nb tys a) ++
    (List.range nb).flatMap fun g => sr2lakqnBlkL (tys g)

theorem sr2lakqn_rows_length : ((List.range nb).flatMap (sr2lakqnRow nb tys a)).length = 18 * nb := by
  rw [sr2lakqn_flat_len]; simp [sr2lakqn_row_length, mul_comm]

theorem sr2lakqn_ct_length :
    (sr2lakqnCT nb tys a).length = sr2lakqnCO nb tys nb := by
  unfold sr2lakqnCT sr2lakqnCO
  rw [List.length_append, sr2lakqn_rows_length, sr2lakqn_flat_len]

theorem sr2lakqn_ct_row {g j : ℕ} (hg : g < nb) (hj : j < 18) :
    (sr2lakqnCT nb tys a).getD (18 * g + j) 0 = (sr2lakqnRow nb tys a g).getD j 0 := by
  unfold sr2lakqnCT
  have hlt : 18 * g + j < 18 * nb := by omega
  rw [List.getD_append _ _ _ _ (by rw [sr2lakqn_rows_length]; exact hlt)]
  have := sr2lakqn_flat_getD (sr2lakqnRow nb tys a) nb g j hg (by rw [sr2lakqn_row_length]; exact hj)
  simpa [sr2lakqn_row_length, mul_comm] using this

theorem sr2lakqn_ct_blk {g i : ℕ} (hg : g < nb) (hi : i < (sr2lakqnBlkL (tys g)).length) :
    (sr2lakqnCT nb tys a).getD (sr2lakqnCO nb tys g + i) 0 = (sr2lakqnBlkL (tys g)).getD i 0 := by
  unfold sr2lakqnCT sr2lakqnCO
  rw [Nat.add_assoc, List.getD_append_right _ _ _ _ (by rw [sr2lakqn_rows_length]; omega),
    sr2lakqn_rows_length, Nat.add_sub_cancel_left]
  exact sr2lakqn_flat_getD (fun g => sr2lakqnBlkL (tys g)) nb g i hg hi

/-- The signed step: `2 [a < 0] |a| − |a| = −a`. -/
theorem sr2lakqn_step_A (x : ℤ) :
    2 * ((if x < 0 then 1 else 0 : ℕ) : ℤ) * (x.natAbs : ℤ) - (x.natAbs : ℤ) = -x := by
  split_ifs with h
  · rw [Int.natCast_natAbs, abs_of_neg h]; push_cast; ring
  · rw [Int.natCast_natAbs, abs_of_nonneg (not_lt.1 h)]; push_cast; ring

end CT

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
# W16(a) affine kind RAM, class tests: the code digits (`ModSr2LayAffineKindRamQNCode`)

Prefix `sr2lakqn` (E4c/E4d). The class-test loop runs over the codes `c < NTb` with an odometer
of the digits `sr2lakqbDec (sr2lakqnRsC lay) c` (low first):
`dk` (dZ × 17), `dx` (dX × 17), `ltR` (RT × 2, TP × 2), `lsR` (RL × 2, SP × 17, AP × 2), `ltD`, `lsD`.

* `sr2lakqn_dec_code`: the digits are the digits of the fields of `sr2lagTbOf lay c`.
* `sr2lakqn_dg_*`: each digit is a label bit / spare digit / `dx`, `dk` digit.
* `sr2lakqn_mod_dot`: a number below the product is the dot product of its digits with the
  prefix products (so `ls`, `lt` are dot products of digit slices).
-/

namespace APSPResearch.Modular.SharedRows

open Finset

/-! ## 1. Mixed-radix decoding -/

theorem sr2lakqn_dec_append : ∀ (a b : List ℕ) (v : ℕ),
    sr2lakqbDec (a ++ b) v = sr2lakqbDec a v ++ sr2lakqbDec b (v / a.prod)
  | [], b, v => by simp [sr2lakqbDec]
  | r :: a, b, v => by
    simp only [List.cons_append, sr2lakqbDec, List.prod_cons, sr2lakqn_dec_append a b (v / r),
      Nat.div_div_eq_div_mul]

theorem sr2lakqn_dec_mod : ∀ (rs : List ℕ) (v : ℕ), sr2lakqbDec rs v = sr2lakqbDec rs (v % rs.prod)
  | [], v => rfl
  | r :: rs, v => by
    simp only [sr2lakqbDec, List.prod_cons]
    rw [Nat.mod_mul_right_mod, sr2lakqn_dec_mod rs (v / r), sr2lakqn_dec_mod rs (v % (r * _) / r),
      Nat.mod_mul_right_div_self, Nat.mod_mod]

theorem sr2lakqn_dec_rep (n b x i : ℕ) (hi : i < n) :
    (sr2lakqbDec (List.replicate n b) x).getD i 0 = x / b ^ i % b := by
  induction n generalizing x i with
  | zero => omega
  | succ n ih =>
    rcases i with _ | i
    · simp [List.replicate_succ, sr2lakqbDec]
    · simp only [List.replicate_succ, sr2lakqbDec, List.getD_cons_succ]
      rw [ih _ _ (by omega), Nat.div_div_eq_div_mul, pow_succ', mul_comm b]

theorem sr2lakqn_prod_rep (n b : ℕ) : (List.replicate n b).prod = b ^ n := by simp

/-- Digits of a number below the product: `x = Σ dᵢ · Πⱼ<ᵢ rⱼ`. -/
theorem sr2lakqn_mod_dot : ∀ (rs : List ℕ) (x : ℕ),
    x % rs.prod = ∑ i ∈ range rs.length, (sr2lakqbDec rs x).getD i 0 * (rs.take i).prod
  | [], x => by simp [Nat.mod_one]
  | r :: rs, x => by
    rw [List.length_cons, sum_range_succ']
    simp only [sr2lakqbDec, List.getD_cons_succ, List.getD_cons_zero, List.take_succ_cons,
      List.prod_cons, List.take_zero, List.prod_nil, mul_one]
    have ih := sr2lakqn_mod_dot rs (x / r)
    have e : ∑ i ∈ range rs.length, (sr2lakqbDec rs (x / r)).getD i 0 * (r * (rs.take i).prod) =
        r * ((x / r) % rs.prod) := by
      rw [ih, mul_sum]; refine sum_congr rfl fun i _ => by ring
    rw [e, Nat.mod_mul]
    ring

/-! ## 2. The code radices -/

section Code

variable (lay : Sr2lakLay)

/-- Radices of a target label: `RT` bits, then `TP` bits. -/
def sr2lakqnRsT : List ℕ := List.replicate lay.RT 2 ++ List.replicate lay.TP 2
/-- Radices of a source label: `RL` bits, `SP` digits, `AP` bits. -/
def sr2lakqnRsS : List ℕ :=
  List.replicate lay.RL 2 ++ List.replicate lay.SP 17 ++ List.replicate lay.AP 2
/-- Radices of a code. -/
def sr2lakqnRsC : List ℕ :=
  List.replicate lay.dZ 17 ++ List.replicate lay.dX 17 ++ sr2lakqnRsT lay ++ sr2lakqnRsS lay ++
    sr2lakqnRsT lay ++ sr2lakqnRsS lay

theorem sr2lakqn_rsT_prod : (sr2lakqnRsT lay).prod = lay.labT := by
  simp [sr2lakqnRsT, Sr2lakLay.labT, mul_comm, pow_add]

theorem sr2lakqn_rsS_prod : (sr2lakqnRsS lay).prod = lay.labS := by
  simp [sr2lakqnRsS, Sr2lakLay.labS]; ring

theorem sr2lakqn_rsT_length : (sr2lakqnRsT lay).length = lay.RT + lay.TP := by simp [sr2lakqnRsT]
theorem sr2lakqn_rsS_length : (sr2lakqnRsS lay).length = lay.RL + lay.SP + lay.AP := by
  simp [sr2lakqnRsS]; omega

theorem sr2lakqn_rsC_length :
    (sr2lakqnRsC lay).length = lay.dZ + lay.dX + 2 * ((lay.RT + lay.TP) + (lay.RL + lay.SP + lay.AP)) := by
  simp [sr2lakqnRsC, sr2lakqnRsT, sr2lakqnRsS]; ring

theorem sr2lakqn_rsC_prod : (sr2lakqnRsC lay).prod = sr2lagNTb lay := by
  simp only [sr2lakqnRsC, List.prod_append, sr2lakqn_rsT_prod, sr2lakqn_rsS_prod, sr2lakqn_prod_rep,
    sr2lagNTb]
  ring

theorem sr2lakqn_rsC_pos : ∀ r ∈ sr2lakqnRsC lay, 0 < r := by
  intro r hr
  simp only [sr2lakqnRsC, sr2lakqnRsT, sr2lakqnRsS, List.mem_append, List.mem_replicate] at hr
  omega

theorem sr2lakqn_rsC_le : ∀ r ∈ sr2lakqnRsC lay, r ≤ 17 := by
  intro r hr
  simp only [sr2lakqnRsC, sr2lakqnRsT, sr2lakqnRsS, List.mem_append, List.mem_replicate] at hr
  omega

/-- **The code digits** are the digits of the base-tuple fields. -/
theorem sr2lakqn_dec_code (c : ℕ) :
    sr2lakqbDec (sr2lakqnRsC lay) c =
      sr2lakqbDec (List.replicate lay.dZ 17) (sr2lagTbOf lay c).dk ++
      sr2lakqbDec (List.replicate lay.dX 17) (sr2lagTbOf lay c).dx ++
      sr2lakqbDec (sr2lakqnRsT lay) (sr2lagTbOf lay c).ltR ++
      sr2lakqbDec (sr2lakqnRsS lay) (sr2lagTbOf lay c).lsR ++
      sr2lakqbDec (sr2lakqnRsT lay) (sr2lagTbOf lay c).ltD ++
      sr2lakqbDec (sr2lakqnRsS lay) (sr2lagTbOf lay c).lsD := by
  simp only [sr2lakqnRsC, sr2lakqn_dec_append, List.prod_append, sr2lakqn_prod_rep,
    sr2lakqn_rsT_prod, sr2lakqn_rsS_prod, sr2lagTbOf, Nat.div_div_eq_div_mul]
  congr 1
  · congr 1
    · congr 1
      · congr 1
        · congr 1
          · rw [sr2lakqn_dec_mod, sr2lakqn_prod_rep]
          · rw [sr2lakqn_dec_mod, sr2lakqn_prod_rep]
        · rw [sr2lakqn_dec_mod, sr2lakqn_rsT_prod]
      · rw [sr2lakqn_dec_mod, sr2lakqn_rsS_prod]
    · rw [sr2lakqn_dec_mod, sr2lakqn_rsT_prod]

/-! ## 3. Digit positions -/

/-- Start of the `dx` digits, the `ltR`, `lsR`, `ltD`, `lsD` digit ranges. -/
def sr2lakqnPX : ℕ := lay.dZ
def sr2lakqnPTR : ℕ := lay.dZ + lay.dX
def sr2lakqnPSR : ℕ := lay.dZ + lay.dX + (lay.RT + lay.TP)
def sr2lakqnPTD : ℕ := lay.dZ + lay.dX + (lay.RT + lay.TP) + (lay.RL + lay.SP + lay.AP)
def sr2lakqnPSD : ℕ := lay.dZ + lay.dX + 2 * (lay.RT + lay.TP) + (lay.RL + lay.SP + lay.AP)

/-- The code digit `k` of `c`. -/
def sr2lakqnDg (c k : ℕ) : ℕ := (sr2lakqbDec (sr2lakqnRsC lay) c).getD k 0

theorem sr2lakqn_getD_app_left {l1 l2 : List ℕ} {k : ℕ} (h : k < l1.length) :
    (l1 ++ l2).getD k 0 = l1.getD k 0 := by
  rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ h, List.getElem_append_left]

theorem sr2lakqn_getD_app_right {l1 l2 : List ℕ} {k : ℕ} :
    (l1 ++ l2).getD (l1.length + k) 0 = l2.getD k 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right]

theorem sr2lakqn_getD_app_right' {l1 l2 : List ℕ} {n k : ℕ} (h : l1.length = n) :
    (l1 ++ l2).getD (n + k) 0 = l2.getD k 0 := by
  subst h; exact sr2lakqn_getD_app_right

theorem sr2lakqn_bit_eq (x j : ℕ) : x / 2 ^ j % 2 = if x.testBit j then 1 else 0 := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  rcases Nat.mod_two_eq_zero_or_one (x / 2 ^ j) with h | h <;> simp [h]

/-- The digits of the six parts. -/
theorem sr2lakqn_dg_dk (c i : ℕ) (hi : i < lay.dZ) :
    sr2lakqnDg lay c i = (sr2lagTbOf lay c).dk / 17 ^ i % 17 := by
  unfold sr2lakqnDg
  rw [sr2lakqn_dec_code]
  simp only [List.append_assoc]
  rw [sr2lakqn_getD_app_left (by rw [sr2lakqn_dec_length]; simpa using hi), sr2lakqn_dec_rep _ _ _ _ hi]

theorem sr2lakqn_dg_dx (c i : ℕ) (hi : i < lay.dX) :
    sr2lakqnDg lay c (sr2lakqnPX lay + i) = (sr2lagTbOf lay c).dx / 17 ^ i % 17 := by
  unfold sr2lakqnDg sr2lakqnPX
  rw [sr2lakqn_dec_code]
  simp only [List.append_assoc]
  rw [sr2lakqn_getD_app_right' (by rw [sr2lakqn_dec_length]; simp),
    sr2lakqn_getD_app_left (by rw [sr2lakqn_dec_length]; simpa using hi), sr2lakqn_dec_rep _ _ _ _ hi]

/-- Digits of a target label. -/
theorem sr2lakqn_dgT (lt i : ℕ) (hi : i < lay.RT + lay.TP) :
    (sr2lakqbDec (sr2lakqnRsT lay) lt).getD i 0 =
      if i < lay.RT then (if sr2lagRTb lay lt i then 1 else 0)
      else (if sr2lagTPb lay lt (i - lay.RT) then 1 else 0) := by
  unfold sr2lakqnRsT
  rw [sr2lakqn_dec_append]
  by_cases h : i < lay.RT
  · rw [if_pos h, sr2lakqn_getD_app_left (by rw [sr2lakqn_dec_length]; simpa using h),
      sr2lakqn_dec_rep _ _ _ _ h, sr2lakqn_bit_eq]
    simp only [sr2lagRTb, Nat.testBit_mod_two_pow, h, decide_true, Bool.true_and]
  · rw [if_neg h]
    obtain ⟨j, rfl⟩ : ∃ j, i = lay.RT + j := ⟨i - lay.RT, by omega⟩
    rw [show lay.RT + j - lay.RT = j by omega,
      sr2lakqn_getD_app_right' (by rw [sr2lakqn_dec_length]; simp),
      sr2lakqn_dec_rep _ _ _ _ (by omega), sr2lakqn_prod_rep, sr2lakqn_bit_eq]
    simp only [sr2lagTPb]
    rfl

/-- Digits of a source label. -/
theorem sr2lakqn_dgS (ls i : ℕ) (hi : i < lay.RL + lay.SP + lay.AP) :
    (sr2lakqbDec (sr2lakqnRsS lay) ls).getD i 0 =
      if i < lay.RL then (if sr2lagRLb lay ls i then 1 else 0)
      else if i < lay.RL + lay.SP then (sr2lagSPd lay ls (i - lay.RL)).val
      else (if sr2lagAPb lay ls (i - lay.RL - lay.SP) then 1 else 0) := by
  unfold sr2lakqnRsS
  rw [sr2lakqn_dec_append, sr2lakqn_dec_append, List.prod_append, sr2lakqn_prod_rep,
    sr2lakqn_prod_rep, List.append_assoc]
  by_cases ha : i < lay.RL
  · rw [if_pos ha, sr2lakqn_getD_app_left (by rw [sr2lakqn_dec_length]; simpa using ha),
      sr2lakqn_dec_rep _ _ _ _ ha, sr2lakqn_bit_eq]
    simp only [sr2lagRLb, Nat.testBit_mod_two_pow, ha, decide_true, Bool.true_and]
  rw [if_neg ha]
  obtain ⟨j, rfl⟩ : ∃ j, i = lay.RL + j := ⟨i - lay.RL, by omega⟩
  rw [sr2lakqn_getD_app_right' (by rw [sr2lakqn_dec_length]; simp)]
  by_cases hb : lay.RL + j < lay.RL + lay.SP
  · rw [if_pos hb, show lay.RL + j - lay.RL = j by omega,
      sr2lakqn_getD_app_left (by rw [sr2lakqn_dec_length]; simp; omega),
      sr2lakqn_dec_rep _ _ _ _ (by omega), sr2lagSPd, ZMod.val_natCast]
    obtain ⟨t, ht⟩ : ∃ t, lay.SP = j + 1 + t := ⟨lay.SP - j - 1, by omega⟩
    rw [ht, pow_add, pow_succ, mul_assoc, Nat.mod_mul_right_div_self, Nat.mod_mul_right_mod,
      Nat.mod_mod]
  · rw [if_neg hb]
    obtain ⟨m, rfl⟩ : ∃ m, j = lay.SP + m := ⟨j - lay.SP, by omega⟩
    rw [show lay.RL + (lay.SP + m) - lay.RL - lay.SP = m by omega,
      sr2lakqn_getD_app_right' (by rw [sr2lakqn_dec_length]; simp),
      sr2lakqn_dec_rep _ _ _ _ (by omega), sr2lakqn_bit_eq]
    simp only [sr2lagAPb]
    rfl

/-! ## 4. The four label slices -/

private theorem sr2lakqn_len_rep (n b x : ℕ) : (sr2lakqbDec (List.replicate n b) x).length = n := by
  rw [sr2lakqn_dec_length]; simp

theorem sr2lakqn_dg_tR (c i : ℕ) (hi : i < lay.RT + lay.TP) :
    sr2lakqnDg lay c (sr2lakqnPTR lay + i) =
      (sr2lakqbDec (sr2lakqnRsT lay) (sr2lagTbOf lay c).ltR).getD i 0 := by
  unfold sr2lakqnDg sr2lakqnPTR
  rw [sr2lakqn_dec_code]
  simp only [List.append_assoc]
  rw [show lay.dZ + lay.dX + i = lay.dZ + (lay.dX + i) by ring,
    sr2lakqn_getD_app_right' (sr2lakqn_len_rep _ _ _),
    sr2lakqn_getD_app_right' (sr2lakqn_len_rep _ _ _),
    sr2lakqn_getD_app_left (by rw [sr2lakqn_dec_length, sr2lakqn_rsT_length]; exact hi)]

theorem sr2lakqn_dg_sR (c i : ℕ) (hi : i < lay.RL + lay.SP + lay.AP) :
    sr2lakqnDg lay c (sr2lakqnPSR lay + i) =
      (sr2lakqbDec (sr2lakqnRsS lay) (sr2lagTbOf lay c).lsR).getD i 0 := by
  unfold sr2lakqnDg sr2lakqnPSR
  rw [sr2lakqn_dec_code]
  simp only [List.append_assoc]
  rw [show lay.dZ + lay.dX + (lay.RT + lay.TP) + i = lay.dZ + (lay.dX + ((lay.RT + lay.TP) + i))
      by ring,
    sr2lakqn_getD_app_right' (sr2lakqn_len_rep _ _ _),
    sr2lakqn_getD_app_right' (sr2lakqn_len_rep _ _ _),
    sr2lakqn_getD_app_right' (by rw [sr2lakqn_dec_length, sr2lakqn_rsT_length]),
    sr2lakqn_getD_app_left (by rw [sr2lakqn_dec_length, sr2lakqn_rsS_length]; exact hi)]

theorem sr2lakqn_dg_tD (c i : ℕ) (hi : i < lay.RT + lay.TP) :
    sr2lakqnDg lay c (sr2lakqnPTD lay + i) =
      (sr2lakqbDec (sr2lakqnRsT lay) (sr2lagTbOf lay c).ltD).getD i 0 := by
  unfold sr2lakqnDg sr2lakqnPTD
  rw [sr2lakqn_dec_code]
  simp only [List.append_assoc]
  rw [show lay.dZ + lay.dX + (lay.RT + lay.TP) + (lay.RL + lay.SP + lay.AP) + i =
      lay.dZ + (lay.dX + ((lay.RT + lay.TP) + ((lay.RL + lay.SP + lay.AP) + i))) by ring,
    sr2lakqn_getD_app_right' (sr2lakqn_len_rep _ _ _),
    sr2lakqn_getD_app_right' (sr2lakqn_len_rep _ _ _),
    sr2lakqn_getD_app_right' (by rw [sr2lakqn_dec_length, sr2lakqn_rsT_length]),
    sr2lakqn_getD_app_right' (by rw [sr2lakqn_dec_length, sr2lakqn_rsS_length]),
    sr2lakqn_getD_app_left (by rw [sr2lakqn_dec_length, sr2lakqn_rsT_length]; exact hi)]

theorem sr2lakqn_dg_sD (c i : ℕ) :
    sr2lakqnDg lay c (sr2lakqnPSD lay + i) =
      (sr2lakqbDec (sr2lakqnRsS lay) (sr2lagTbOf lay c).lsD).getD i 0 := by
  unfold sr2lakqnDg sr2lakqnPSD
  rw [sr2lakqn_dec_code]
  simp only [List.append_assoc]
  rw [show lay.dZ + lay.dX + 2 * (lay.RT + lay.TP) + (lay.RL + lay.SP + lay.AP) + i =
      lay.dZ + (lay.dX + ((lay.RT + lay.TP) + ((lay.RL + lay.SP + lay.AP) +
        ((lay.RT + lay.TP) + i)))) by ring,
    sr2lakqn_getD_app_right' (sr2lakqn_len_rep _ _ _),
    sr2lakqn_getD_app_right' (sr2lakqn_len_rep _ _ _),
    sr2lakqn_getD_app_right' (by rw [sr2lakqn_dec_length, sr2lakqn_rsT_length]),
    sr2lakqn_getD_app_right' (by rw [sr2lakqn_dec_length, sr2lakqn_rsS_length]),
    sr2lakqn_getD_app_right' (by rw [sr2lakqn_dec_length, sr2lakqn_rsT_length])]

/-! ## 5. Field bounds and label values as dot products -/

theorem sr2lakqn_ltR_lt (c : ℕ) : (sr2lagTbOf lay c).ltR < lay.labT :=
  Nat.mod_lt _ (by unfold Sr2lakLay.labT; positivity)
theorem sr2lakqn_ltD_lt (c : ℕ) : (sr2lagTbOf lay c).ltD < lay.labT :=
  Nat.mod_lt _ (by unfold Sr2lakLay.labT; positivity)
theorem sr2lakqn_lsR_lt (c : ℕ) : (sr2lagTbOf lay c).lsR < lay.labS :=
  Nat.mod_lt _ (by unfold Sr2lakLay.labS; positivity)
theorem sr2lakqn_lsD_lt (c : ℕ) (hc : c < sr2lagNTb lay) : (sr2lagTbOf lay c).lsD < lay.labS := by
  unfold sr2lagTbOf
  simp only [Nat.div_div_eq_div_mul]
  apply Nat.div_lt_of_lt_mul
  calc c < sr2lagNTb lay := hc
    _ = 17 ^ lay.dZ * 17 ^ lay.dX * lay.labT * lay.labS * lay.labT * lay.labS := by
      unfold sr2lagNTb; ring

/-- Prefix products of a radix list (the Horner weights). -/
def sr2lakqnPP (rs : List ℕ) (i : ℕ) : ℕ := (rs.take i).prod

theorem sr2lakqn_val_dot (rs : List ℕ) (x : ℕ) (hx : x < rs.prod) :
    x = ∑ i ∈ range rs.length, (sr2lakqbDec rs x).getD i 0 * sr2lakqnPP rs i := by
  have h := sr2lakqn_mod_dot rs x
  rw [Nat.mod_eq_of_lt hx] at h
  exact h

theorem sr2lakqn_lsR_dot (c : ℕ) :
    (sr2lagTbOf lay c).lsR = ∑ i ∈ range (lay.RL + lay.SP + lay.AP),
      sr2lakqnDg lay c (sr2lakqnPSR lay + i) * sr2lakqnPP (sr2lakqnRsS lay) i := by
  conv_lhs => rw [sr2lakqn_val_dot (sr2lakqnRsS lay) (sr2lagTbOf lay c).lsR
    (by rw [sr2lakqn_rsS_prod]; exact sr2lakqn_lsR_lt lay c)]
  rw [sr2lakqn_rsS_length]
  refine sum_congr rfl fun i hi => by rw [sr2lakqn_dg_sR lay c i (by simpa using hi)]

theorem sr2lakqn_lsD_dot (c : ℕ) (hc : c < sr2lagNTb lay) :
    (sr2lagTbOf lay c).lsD = ∑ i ∈ range (lay.RL + lay.SP + lay.AP),
      sr2lakqnDg lay c (sr2lakqnPSD lay + i) * sr2lakqnPP (sr2lakqnRsS lay) i := by
  conv_lhs => rw [sr2lakqn_val_dot (sr2lakqnRsS lay) (sr2lagTbOf lay c).lsD
    (by rw [sr2lakqn_rsS_prod]; exact sr2lakqn_lsD_lt lay c hc)]
  rw [sr2lakqn_rsS_length]
  refine sum_congr rfl fun i _ => by rw [sr2lakqn_dg_sD lay c i]

theorem sr2lakqn_ltD_dot (c : ℕ) :
    (sr2lagTbOf lay c).ltD = ∑ i ∈ range (lay.RT + lay.TP),
      sr2lakqnDg lay c (sr2lakqnPTD lay + i) * sr2lakqnPP (sr2lakqnRsT lay) i := by
  conv_lhs => rw [sr2lakqn_val_dot (sr2lakqnRsT lay) (sr2lagTbOf lay c).ltD
    (by rw [sr2lakqn_rsT_prod]; exact sr2lakqn_ltD_lt lay c)]
  rw [sr2lakqn_rsT_length]
  refine sum_congr rfl fun i hi => by rw [sr2lakqn_dg_tD lay c i (by simpa using hi)]

/-- The label bits and spare digits as code digits. -/
theorem sr2lakqn_dg_apR (c j : ℕ) (hj : j < lay.AP) :
    sr2lakqnDg lay c (sr2lakqnPSR lay + (lay.RL + lay.SP + j)) =
      if sr2lagAPb lay (sr2lagTbOf lay c).lsR j then 1 else 0 := by
  rw [sr2lakqn_dg_sR lay c _ (by omega), sr2lakqn_dgS lay _ _ (by omega), if_neg (by omega),
    if_neg (by omega), show lay.RL + lay.SP + j - lay.RL - lay.SP = j by omega]

theorem sr2lakqn_dg_apD (c j : ℕ) (hj : j < lay.AP) :
    sr2lakqnDg lay c (sr2lakqnPSD lay + (lay.RL + lay.SP + j)) =
      if sr2lagAPb lay (sr2lagTbOf lay c).lsD j then 1 else 0 := by
  rw [sr2lakqn_dg_sD lay c _, sr2lakqn_dgS lay _ _ (by omega), if_neg (by omega),
    if_neg (by omega), show lay.RL + lay.SP + j - lay.RL - lay.SP = j by omega]

theorem sr2lakqn_dg_spR (c m : ℕ) (hm : m < lay.SP) :
    sr2lakqnDg lay c (sr2lakqnPSR lay + (lay.RL + m)) = (sr2lagSPd lay (sr2lagTbOf lay c).lsR m).val := by
  rw [sr2lakqn_dg_sR lay c _ (by omega), sr2lakqn_dgS lay _ _ (by omega), if_neg (by omega),
    if_pos (by omega), show lay.RL + m - lay.RL = m by omega]

theorem sr2lakqn_dg_spD (c m : ℕ) (hm : m < lay.SP) :
    sr2lakqnDg lay c (sr2lakqnPSD lay + (lay.RL + m)) = (sr2lagSPd lay (sr2lagTbOf lay c).lsD m).val := by
  rw [sr2lakqn_dg_sD lay c _, sr2lakqn_dgS lay _ _ (by omega), if_neg (by omega),
    if_pos (by omega), show lay.RL + m - lay.RL = m by omega]

theorem sr2lakqn_dg_tpR (c j : ℕ) (hj : j < lay.TP) :
    sr2lakqnDg lay c (sr2lakqnPTR lay + (lay.RT + j)) =
      if sr2lagTPb lay (sr2lagTbOf lay c).ltR j then 1 else 0 := by
  rw [sr2lakqn_dg_tR lay c _ (by omega), sr2lakqn_dgT lay _ _ (by omega), if_neg (by omega),
    show lay.RT + j - lay.RT = j by omega]

theorem sr2lakqn_dg_tpD (c j : ℕ) (hj : j < lay.TP) :
    sr2lakqnDg lay c (sr2lakqnPTD lay + (lay.RT + j)) =
      if sr2lagTPb lay (sr2lagTbOf lay c).ltD j then 1 else 0 := by
  rw [sr2lakqn_dg_tD lay c _ (by omega), sr2lakqn_dgT lay _ _ (by omega), if_neg (by omega),
    show lay.RT + j - lay.RT = j by omega]

theorem sr2lakqn_dec_lt : ∀ (rs : List ℕ) (x k : ℕ), (∀ r ∈ rs, 0 < r) → k < rs.length →
    (sr2lakqbDec rs x).getD k 0 < rs.getD k 1
  | [], _, _, _, hk => by simp at hk
  | r :: rs, x, 0, hpos, _ => by simp [sr2lakqbDec, Nat.mod_lt _ (hpos r (by simp))]
  | r :: rs, x, k + 1, hpos, hk => by
    simp only [sr2lakqbDec, List.getD_cons_succ]
    exact sr2lakqn_dec_lt rs _ k (fun r' h => hpos r' (by simp [h])) (by simpa using hk)

/-- The digits are below their radices (odometer invariant). -/
theorem sr2lakqn_dg_lt (c k : ℕ) (hk : k < (sr2lakqnRsC lay).length) :
    sr2lakqnDg lay c k < (sr2lakqnRsC lay).getD k 1 :=
  sr2lakqn_dec_lt _ _ _ (sr2lakqn_rsC_pos lay) hk

end Code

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
# W16(a) affine kind RAM, class tests: block scalars from code digits (`ModSr2LayAffineKindRamQNCodeW`)

Prefix `sr2lakqn` (E4c/E4d). For the code `c` and block `β < nB`, the digit functions of
`sr2lakqnWPOf lay (sr2lagTbOf lay c) pre β` are code digits `sr2lakqnDg lay c k` at fixed
positions (`sr2lakqn_wp_dxd`, `_apR`, `_apD`, `_tpR`, `_tpD`, `_spR`, `_spD`), and the frame keys
`κ` are dot products of digit slices with powers of two (`sr2lakqn_kap_dot`).
-/

namespace APSPResearch.Modular.SharedRows

open Finset

section W

variable (lay : Sr2lakLay)

theorem sr2lakqn_off_add_le (f : Sr2lakTy → ℕ) {β : ℕ} (hβ : β < lay.nB) :
    lay.off f β + f (lay.ty β) ≤ lay.tot f := by
  unfold Sr2lakLay.tot Sr2lakLay.off
  rw [← sum_range_succ]
  exact sum_le_sum_of_subset (fun x hx => by simp only [mem_range] at hx ⊢; omega)

variable (pre : List ℕ) (c : ℕ) {β : ℕ} (hβ : β < lay.nB)
include hβ

theorem sr2lakqn_wp_dxd {i : ℕ} (hi : i < lay.dX) :
    (sr2lakqnWPOf lay (sr2lagTbOf lay c) pre β).dxd i = sr2lakqnDg lay c (sr2lakqnPX lay + i) := by
  rw [sr2lakqn_dg_dx lay c i hi]; rfl

theorem sr2lakqn_wp_apR {j : ℕ} (hj : j < (lay.ty β).ap) :
    (sr2lakqnWPOf lay (sr2lagTbOf lay c) pre β).apR j =
      sr2lakqnDg lay c (sr2lakqnPSR lay + (lay.RL + lay.SP + (lay.off (·.ap) β + j))) := by
  have := sr2lakqn_off_add_le lay (·.ap) hβ
  rw [sr2lakqn_dg_apR lay c _ (by unfold Sr2lakLay.AP; omega)]; rfl

theorem sr2lakqn_wp_apD {j : ℕ} (hj : j < (lay.ty β).ap) :
    (sr2lakqnWPOf lay (sr2lagTbOf lay c) pre β).apD j =
      sr2lakqnDg lay c (sr2lakqnPSD lay + (lay.RL + lay.SP + (lay.off (·.ap) β + j))) := by
  have := sr2lakqn_off_add_le lay (·.ap) hβ
  rw [sr2lakqn_dg_apD lay c _ (by unfold Sr2lakLay.AP; omega)]; rfl

theorem sr2lakqn_wp_tpR {j : ℕ} (hj : j < (lay.ty β).tp) :
    (sr2lakqnWPOf lay (sr2lagTbOf lay c) pre β).tpR j =
      sr2lakqnDg lay c (sr2lakqnPTR lay + (lay.RT + (lay.off (·.tp) β + j))) := by
  have := sr2lakqn_off_add_le lay (·.tp) hβ
  rw [sr2lakqn_dg_tpR lay c _ (by unfold Sr2lakLay.TP; omega)]; rfl

theorem sr2lakqn_wp_tpD {j : ℕ} (hj : j < (lay.ty β).tp) :
    (sr2lakqnWPOf lay (sr2lagTbOf lay c) pre β).tpD j =
      sr2lakqnDg lay c (sr2lakqnPTD lay + (lay.RT + (lay.off (·.tp) β + j))) := by
  have := sr2lakqn_off_add_le lay (·.tp) hβ
  rw [sr2lakqn_dg_tpD lay c _ (by unfold Sr2lakLay.TP; omega)]; rfl

omit hβ in
theorem sr2lakqn_wp_spR {m : ℕ} (hm : m < lay.SP) :
    (sr2lakqnWPOf lay (sr2lagTbOf lay c) pre β).spR m =
      sr2lakqnDg lay c (sr2lakqnPSR lay + (lay.RL + m)) := by
  rw [sr2lakqn_dg_spR lay c m hm]; rfl

omit hβ in
theorem sr2lakqn_wp_spD {m : ℕ} (hm : m < lay.SP) :
    (sr2lakqnWPOf lay (sr2lagTbOf lay c) pre β).spD m =
      sr2lakqnDg lay c (sr2lakqnPSD lay + (lay.RL + m)) := by
  rw [sr2lakqn_dg_spD lay c m hm]; rfl

omit hβ in
/-- A block's bit number as a dot product with powers of two. -/
theorem sr2lakqn_blk_dot (b : ℕ → Bool) (n : ℕ) :
    (∑ i ∈ range n, if b i then 2 ^ i else 0) = ∑ i ∈ range n, (if b i then 1 else 0) * 2 ^ i := by
  refine sum_congr rfl fun i _ => by split_ifs <;> simp

/-- **The frame keys** as dot products of digit slices. -/
theorem sr2lakqn_kapR_dot :
    sr2lagKap (lay := lay) (sr2lagTbOf lay c).lsR (sr2lagTbOf lay c).ltR β =
      (∑ i ∈ range (lay.ty β).ap,
        sr2lakqnDg lay c (sr2lakqnPSR lay + (lay.RL + lay.SP + (lay.off (·.ap) β + i))) * 2 ^ i) *
          2 ^ (lay.ty β).tp +
      ∑ i ∈ range (lay.ty β).tp,
        sr2lakqnDg lay c (sr2lakqnPTR lay + (lay.RT + (lay.off (·.tp) β + i))) * 2 ^ i := by
  have hA := sr2lakqn_off_add_le lay (·.ap) hβ
  have hT := sr2lakqn_off_add_le lay (·.tp) hβ
  unfold sr2lagKap sr2lagAPblk sr2lagTPblk
  rw [sr2lakqn_blk_dot, sr2lakqn_blk_dot]
  have e1 : (∑ i ∈ range (lay.ty β).ap,
      (if sr2lagAPb lay (sr2lagTbOf lay c).lsR (lay.off (·.ap) β + i) then 1 else 0) * 2 ^ i) =
      ∑ i ∈ range (lay.ty β).ap,
        sr2lakqnDg lay c (sr2lakqnPSR lay + (lay.RL + lay.SP + (lay.off (·.ap) β + i))) * 2 ^ i :=
    sum_congr rfl fun i hi => by
      simp only [mem_range] at hi
      rw [sr2lakqn_dg_apR lay c _ (by unfold Sr2lakLay.AP; omega)]
  have e2 : (∑ i ∈ range (lay.ty β).tp,
      (if sr2lagTPb lay (sr2lagTbOf lay c).ltR (lay.off (·.tp) β + i) then 1 else 0) * 2 ^ i) =
      ∑ i ∈ range (lay.ty β).tp,
        sr2lakqnDg lay c (sr2lakqnPTR lay + (lay.RT + (lay.off (·.tp) β + i))) * 2 ^ i :=
    sum_congr rfl fun i hi => by
      simp only [mem_range] at hi
      rw [sr2lakqn_dg_tpR lay c _ (by unfold Sr2lakLay.TP; omega)]
  rw [e1, e2]

theorem sr2lakqn_kapD_dot :
    sr2lagKap (lay := lay) (sr2lagTbOf lay c).lsD (sr2lagTbOf lay c).ltD β =
      (∑ i ∈ range (lay.ty β).ap,
        sr2lakqnDg lay c (sr2lakqnPSD lay + (lay.RL + lay.SP + (lay.off (·.ap) β + i))) * 2 ^ i) *
          2 ^ (lay.ty β).tp +
      ∑ i ∈ range (lay.ty β).tp,
        sr2lakqnDg lay c (sr2lakqnPTD lay + (lay.RT + (lay.off (·.tp) β + i))) * 2 ^ i := by
  have hA := sr2lakqn_off_add_le lay (·.ap) hβ
  have hT := sr2lakqn_off_add_le lay (·.tp) hβ
  unfold sr2lagKap sr2lagAPblk sr2lagTPblk
  rw [sr2lakqn_blk_dot, sr2lakqn_blk_dot]
  have e1 : (∑ i ∈ range (lay.ty β).ap,
      (if sr2lagAPb lay (sr2lagTbOf lay c).lsD (lay.off (·.ap) β + i) then 1 else 0) * 2 ^ i) =
      ∑ i ∈ range (lay.ty β).ap,
        sr2lakqnDg lay c (sr2lakqnPSD lay + (lay.RL + lay.SP + (lay.off (·.ap) β + i))) * 2 ^ i :=
    sum_congr rfl fun i hi => by
      simp only [mem_range] at hi
      rw [sr2lakqn_dg_apD lay c _ (by unfold Sr2lakLay.AP; omega)]
  have e2 : (∑ i ∈ range (lay.ty β).tp,
      (if sr2lagTPb lay (sr2lagTbOf lay c).ltD (lay.off (·.tp) β + i) then 1 else 0) * 2 ^ i) =
      ∑ i ∈ range (lay.ty β).tp,
        sr2lakqnDg lay c (sr2lakqnPTD lay + (lay.RT + (lay.off (·.tp) β + i))) * 2 ^ i :=
    sum_congr rfl fun i hi => by
      simp only [mem_range] at hi
      rw [sr2lakqn_dg_tpD lay c _ (by unfold Sr2lakLay.TP; omega)]
  rw [e1, e2]

/-! ## The pure input weights -/

/-- Code position (R side) of label coordinate `c'` (`sr2lagLabCoord` order: AP, SP, RL, TP, RT). -/
def sr2lakqnLCPos (c' : ℕ) : ℕ :=
  if c' < lay.AP then sr2lakqnPSR lay + (lay.RL + lay.SP + c')
  else if c' < lay.AP + lay.SP then sr2lakqnPSR lay + (lay.RL + (c' - lay.AP))
  else if c' < lay.AP + lay.SP + lay.RL then sr2lakqnPSR lay + (c' - lay.AP - lay.SP)
  else if c' < lay.AP + lay.SP + lay.RL + lay.TP then
    sr2lakqnPTR lay + (lay.RT + (c' - lay.AP - lay.SP - lay.RL))
  else sr2lakqnPTR lay + (c' - lay.AP - lay.SP - lay.RL - lay.TP)

/-- The shift from the R labels to the D labels in the code. -/
def sr2lakqnDel : ℕ := (lay.RT + lay.TP) + (lay.RL + lay.SP + lay.AP)

/-- Code position of input coordinate `c < dIn` (R side), and of the subtracted digit (D side;
`none` for the `dx`, `dk` coordinates). -/
def sr2lakqnPwA (c : ℕ) : ℕ :=
  if c < lay.dX then sr2lakqnPX lay + c
  else if c < lay.dX + lay.dZ then c - lay.dX
  else sr2lakqnLCPos lay (c - lay.dX - lay.dZ)

omit hβ in
theorem sr2lakqn_bitv (b : Bool) : ((if b then 1 else 0 : ℕ) : ZMod 17) = if b then 1 else 0 := by
  split_ifs <;> simp

omit hβ in
theorem sr2lakqn_lc_R {c' : ℕ} (hc : c' < lay.AP + lay.SP + lay.RL + (lay.TP + lay.RT)) :
    sr2lagLabCoord lay (sr2lagTbOf lay c).lsR (sr2lagTbOf lay c).ltR c' =
      ((sr2lakqnDg lay c (sr2lakqnLCPos lay c') : ℕ) : ZMod 17) := by
  unfold sr2lagLabCoord sr2lakqnLCPos
  by_cases h1 : c' < lay.AP
  · rw [if_pos h1, if_pos h1, sr2lakqn_dg_apR lay c _ h1, sr2lakqn_bitv]
  rw [if_neg h1, if_neg h1]
  by_cases h2 : c' < lay.AP + lay.SP
  · rw [if_pos h2, if_pos h2, sr2lakqn_dg_spR lay c _ (by omega), ZMod.natCast_zmod_val]
  rw [if_neg h2, if_neg h2]
  by_cases h3 : c' < lay.AP + lay.SP + lay.RL
  · rw [if_pos h3, if_pos h3, sr2lakqn_dg_sR lay c _ (by omega), sr2lakqn_dgS lay _ _ (by omega),
      if_pos (show c' - lay.AP - lay.SP < lay.RL by omega), sr2lakqn_bitv]
  rw [if_neg h3, if_neg h3]
  by_cases h4 : c' < lay.AP + lay.SP + lay.RL + lay.TP
  · rw [if_pos h4, if_pos h4, sr2lakqn_dg_tpR lay c _ (by omega), sr2lakqn_bitv]
  rw [if_neg h4, if_neg h4, sr2lakqn_dg_tR lay c _ (by omega), sr2lakqn_dgT lay _ _ (by omega),
    if_pos (show c' - lay.AP - lay.SP - lay.RL - lay.TP < lay.RT by omega), sr2lakqn_bitv]

omit hβ in
theorem sr2lakqn_lc_D {c' : ℕ} (hc : c' < lay.AP + lay.SP + lay.RL + (lay.TP + lay.RT)) :
    sr2lagLabCoord lay (sr2lagTbOf lay c).lsD (sr2lagTbOf lay c).ltD c' =
      ((sr2lakqnDg lay c (sr2lakqnLCPos lay c' + sr2lakqnDel lay) : ℕ) : ZMod 17) := by
  have eS : ∀ x, sr2lakqnPSR lay + x + sr2lakqnDel lay = sr2lakqnPSD lay + x := fun x => by
    unfold sr2lakqnPSR sr2lakqnPSD sr2lakqnDel; ring
  have eT : ∀ x, sr2lakqnPTR lay + x + sr2lakqnDel lay = sr2lakqnPTD lay + x := fun x => by
    unfold sr2lakqnPTR sr2lakqnPTD sr2lakqnDel; ring
  unfold sr2lagLabCoord sr2lakqnLCPos
  by_cases h1 : c' < lay.AP
  · rw [if_pos h1, if_pos h1, eS, sr2lakqn_dg_apD lay c _ h1, sr2lakqn_bitv]
  rw [if_neg h1, if_neg h1]
  by_cases h2 : c' < lay.AP + lay.SP
  · rw [if_pos h2, if_pos h2, eS, sr2lakqn_dg_spD lay c _ (by omega), ZMod.natCast_zmod_val]
  rw [if_neg h2, if_neg h2]
  by_cases h3 : c' < lay.AP + lay.SP + lay.RL
  · rw [if_pos h3, if_pos h3, eS, sr2lakqn_dg_sD lay c _, sr2lakqn_dgS lay _ _ (by omega),
      if_pos (show c' - lay.AP - lay.SP < lay.RL by omega), sr2lakqn_bitv]
  rw [if_neg h3, if_neg h3]
  by_cases h4 : c' < lay.AP + lay.SP + lay.RL + lay.TP
  · rw [if_pos h4, if_pos h4, eT, sr2lakqn_dg_tpD lay c _ (by omega), sr2lakqn_bitv]
  rw [if_neg h4, if_neg h4, eT, sr2lakqn_dg_tD lay c _ (by omega), sr2lakqn_dgT lay _ _ (by omega),
    if_pos (show c' - lay.AP - lay.SP - lay.RL - lay.TP < lay.RT by omega), sr2lakqn_bitv]

omit hβ in
/-- All code digits are below 17. -/
theorem sr2lakqn_dg_lt17 (k : ℕ) : sr2lakqnDg lay c k < 17 := by
  by_cases hk : k < (sr2lakqnRsC lay).length
  · have h1 := sr2lakqn_dg_lt lay c k hk
    have h2 := sr2lakqn_rsC_le lay ((sr2lakqnRsC lay).getD k 1)
      (by rw [List.getD_eq_getElem _ _ hk]; exact List.getElem_mem hk)
    omega
  · unfold sr2lakqnDg
    rw [List.getD_eq_default _ _ (by rw [sr2lakqn_dec_length]; omega)]; omega

omit hβ in
/-- **The pure input weights** from code digits. -/
theorem sr2lakqn_wp_pw {i : ℕ} (hi : i < lay.dIn) :
    (sr2lakqnWPOf lay (sr2lagTbOf lay c) pre β).pw i =
      if i < lay.dX + lay.dZ then sr2lakqnDg lay c (sr2lakqnPwA lay i)
      else sr2lakqnSub17 (sr2lakqnDg lay c (sr2lakqnPwA lay i))
        (sr2lakqnDg lay c (sr2lakqnPwA lay i + sr2lakqnDel lay)) := by
  show (sr2lakqbPw lay (sr2lagTbOf lay c) i).val = _
  unfold sr2lakqbPw sr2lakqnPwA
  by_cases h1 : i < lay.dX
  · rw [if_pos h1, if_pos (by omega), if_pos h1, sr2lakqbV, ZMod.val_natCast,
      sr2lakqn_dg_dx lay c i h1, Nat.mod_mod]
  rw [if_neg h1, if_neg h1]
  by_cases h2 : i < lay.dX + lay.dZ
  · rw [if_pos h2, if_pos h2, if_pos h2, sr2lakqbV, ZMod.val_natCast,
      sr2lakqn_dg_dk lay c _ (by omega), Nat.mod_mod]
  rw [if_neg h2, if_neg h2, if_neg h2]
  have hc : i - lay.dX - lay.dZ < lay.AP + lay.SP + lay.RL + (lay.TP + lay.RT) := by
    have : lay.dIn = lay.dX + lay.dZ + (lay.AP + lay.SP + lay.RL) + (lay.TP + lay.RT) := rfl
    omega
  rw [sr2lakqn_lc_R lay c hc, sr2lakqn_lc_D lay c hc,
    sr2lakqn_sub17_val (sr2lakqn_dg_lt17 lay c _) (sr2lakqn_dg_lt17 lay c _)]

end W

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# W16(a) affine kind RAM, class tests: keys from code digits (`ModSr2LayAffineKindRamQNKeyL`)

Prefix `sr2lakqn` (E4c/E4d). `sr2lakqn_wp_O`: the `O` frame scalars `ORb, ODb, eqO` of
`sr2lakqnWPOf lay (sr2lagTbOf lay c) pre β` are the outputs of `sr2lakqnKey_meets` on the digit
slices `sr2lakqnKaR/KtR/KaD/KtD` with `base = OffOF + OFoff β`, `OW = sr2lagOW lay β`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

/-! ## The link to the block scalars -/

/-- The digit bit functions of the keys (R and D sides) of block `β`. -/
def sr2lakqnKaR (lay : Sr2lakLay) (c β : ℕ) (i : ℕ) : ℕ :=
  sr2lakqnDg lay c (sr2lakqnPSR lay + (lay.RL + lay.SP + (lay.off (·.ap) β + i)))
def sr2lakqnKtR (lay : Sr2lakLay) (c β : ℕ) (i : ℕ) : ℕ :=
  sr2lakqnDg lay c (sr2lakqnPTR lay + (lay.RT + (lay.off (·.tp) β + i)))
def sr2lakqnKaD (lay : Sr2lakLay) (c β : ℕ) (i : ℕ) : ℕ :=
  sr2lakqnDg lay c (sr2lakqnPSD lay + (lay.RL + lay.SP + (lay.off (·.ap) β + i)))
def sr2lakqnKtD (lay : Sr2lakLay) (c β : ℕ) (i : ℕ) : ℕ :=
  sr2lakqnDg lay c (sr2lakqnPTD lay + (lay.RT + (lay.off (·.tp) β + i)))

theorem sr2lakqn_keyR (lay : Sr2lakLay) (c : ℕ) {β : ℕ} (hβ : β < lay.nB) :
    sr2lagKap (lay := lay) (sr2lagTbOf lay c).lsR (sr2lagTbOf lay c).ltR β =
      sr2lakqnKap (sr2lakqnKaR lay c β) (sr2lakqnKtR lay c β) (lay.ty β).ap (lay.ty β).tp :=
  sr2lakqn_kapR_dot lay c hβ

theorem sr2lakqn_keyD (lay : Sr2lakLay) (c : ℕ) {β : ℕ} (hβ : β < lay.nB) :
    sr2lagKap (lay := lay) (sr2lagTbOf lay c).lsD (sr2lagTbOf lay c).ltD β =
      sr2lakqnKap (sr2lakqnKaD lay c β) (sr2lakqnKtD lay c β) (lay.ty β).ap (lay.ty β).tp :=
  sr2lakqn_kapD_dot lay c hβ

/-- **The `O` frame scalars** of `sr2lakqnWPOf` are the outputs of `sr2lakqnKey`. -/
theorem sr2lakqn_wp_O (lay : Sr2lakLay) (pre : List ℕ) (c : ℕ) {β : ℕ} (hβ : β < lay.nB) :
    (sr2lakqnWPOf lay (sr2lagTbOf lay c) pre β).ORb = sr2lagOffOF lay + sr2lagOFoff lay β +
        sr2lakqnKap (sr2lakqnKaR lay c β) (sr2lakqnKtR lay c β) (lay.ty β).ap (lay.ty β).tp *
          sr2lagOW lay β ∧
    (sr2lakqnWPOf lay (sr2lagTbOf lay c) pre β).ODb = sr2lagOffOF lay + sr2lagOFoff lay β +
        sr2lakqnKap (sr2lakqnKaD lay c β) (sr2lakqnKtD lay c β) (lay.ty β).ap (lay.ty β).tp *
          sr2lagOW lay β ∧
    ((sr2lakqnWPOf lay (sr2lagTbOf lay c) pre β).eqO = true ↔
      sr2lakqnKap (sr2lakqnKaR lay c β) (sr2lakqnKtR lay c β) (lay.ty β).ap (lay.ty β).tp =
        sr2lakqnKap (sr2lakqnKaD lay c β) (sr2lakqnKtD lay c β) (lay.ty β).ap (lay.ty β).tp) := by
  refine ⟨?_, ?_, ?_⟩
  · show sr2lagOFix lay β _ = _
    rw [sr2lakqn_keyR lay c hβ]; rfl
  · show sr2lagOFix lay β _ = _
    rw [sr2lakqn_keyD lay c hβ]; rfl
  · show decide _ = true ↔ _
    rw [sr2lakqn_keyR lay c hβ, sr2lakqn_keyD lay c hβ, decide_eq_true_iff]
    exact eq_comm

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
# W16(a) affine kind RAM, class tests: block `β` of code `c` (`ModSr2LayAffineKindRamQNBcL`)

Prefix `sr2lakqn` (E4c/E4d). **`sr2lakqnBcL_meets`**: the per-block caller
(`sr2lakqnBcBody`, stages A, B, E of `ModSr2LayAffineKindRamQNBc`) at block `β` of code `c`, with
the layout record at `LAY`, the constant table `sr2lakqnCT nb tys a` at `CT`, the odometer digits
of `c` at `G`, the pure weights at `PWA`, the powers of two at `POW` and the prefix at `FR`, makes
one DP step with the block law `sr2lakqbLaw lay (sr2lagTbOf lay c) pre β` and the part map
`sr2lakqdX lay (a ∘ blkTy) β`. Generic in `lay`, `nb`, `tys`, `a` (with `lay.tys = tys`).
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

/-! ## 1. Small facts -/

theorem sr2lakqn_seg_getD {μ : ℕ → ℤ} {A : ℕ} {l : List ℕ}
    (h : Seg μ A (l.map fun x : ℕ => (x : ℤ))) {i : ℕ} (hi : i < l.length) :
    μ (A + i) = ((l.getD i 0 : ℕ) : ℤ) := by
  rw [h i (by simpa using hi), List.getElem_map, List.getD_eq_getElem _ _ hi]

theorem sr2lakqn_kap_congr {a a' t t' : ℕ → ℕ} {ap tp : ℕ} (ha : ∀ i < ap, a i = a' i)
    (ht : ∀ i < tp, t i = t' i) : sr2lakqnKap a t ap tp = sr2lakqnKap a' t' ap tp := by
  unfold sr2lakqnKap
  have h1 : ∑ i ∈ range ap, a i * 2 ^ i = ∑ i ∈ range ap, a' i * 2 ^ i :=
    sum_congr rfl fun i hi => by rw [ha i (mem_range.1 hi)]
  have h2 : ∑ i ∈ range tp, t i * 2 ^ i = ∑ i ∈ range tp, t' i * 2 ^ i :=
    sum_congr rfl fun i hi => by rw [ht i (mem_range.1 hi)]
  rw [h1, h2]

theorem sr2lakqn_rsC_len (lay : Sr2lakLay) :
    (sr2lakqnRsC lay).length = lay.dZ + lay.dX + 2 * (lay.RT + lay.TP) +
      2 * (lay.RL + lay.SP + lay.AP) := by
  rw [sr2lakqn_rsC_length]; ring

theorem sr2lakqn_ct_rowM {nb : ℕ} {tys : ℕ → Sr2lakTy} {a : ℕ → ℤ} {μ : ℕ → ℤ} {CT g j : ℕ}
    (hCT : Seg μ CT ((sr2lakqnCT nb tys a).map fun x : ℕ => (x : ℤ))) (hg : g < nb) (hj : j < 18) :
    μ (CT + 18 * g + j) = (((sr2lakqnRow nb tys a g).getD j 0 : ℕ) : ℤ) := by
  have hl : 18 * g + j < (sr2lakqnCT nb tys a).length := by
    rw [sr2lakqn_ct_length]; unfold sr2lakqnCO; omega
  rw [Nat.add_assoc, sr2lakqn_seg_getD hCT hl, sr2lakqn_ct_row nb tys a hg hj]

theorem sr2lakqn_co_le (nb : ℕ) (tys : ℕ → Sr2lakTy) {g : ℕ} (hg : g < nb) :
    sr2lakqnCO nb tys g + (sr2lakqnBlkL (tys g)).length ≤ sr2lakqnCO nb tys nb := by
  unfold sr2lakqnCO
  rw [Nat.add_assoc, ← sum_range_succ]
  exact Nat.add_le_add_left (sum_le_sum_of_subset (range_subset_range.2 hg)) _

theorem sr2lakqn_ct_blkM {nb : ℕ} {tys : ℕ → Sr2lakTy} {a : ℕ → ℤ} {μ : ℕ → ℤ} {CT g i : ℕ}
    (hCT : Seg μ CT ((sr2lakqnCT nb tys a).map fun x : ℕ => (x : ℤ))) (hg : g < nb)
    (hi : i < (sr2lakqnBlkL (tys g)).length) :
    μ (CT + sr2lakqnCO nb tys g + i) = (((sr2lakqnBlkL (tys g)).getD i 0 : ℕ) : ℤ) := by
  have h1 := sr2lakqn_co_le nb tys hg
  have hl : sr2lakqnCO nb tys g + i < (sr2lakqnCT nb tys a).length := by
    rw [sr2lakqn_ct_length]; omega
  rw [Nat.add_assoc, sr2lakqn_seg_getD hCT hl, sr2lakqn_ct_blk nb tys a hg hi]

theorem sr2lakqn_wsW_ge (w : Sr2lakqnWP) (Rb b0E b0P : ℕ) :
    Rb + w.R + Nat.factorial w.nF + Nat.factorial w.nO + 273 ≤ sr2lakqnWsW w Rb b0E b0P ∧
      w.FRb + w.FDb ≤ sr2lakqnWsW w Rb b0E b0P ∧ b0E + b0P ≤ sr2lakqnWsW w Rb b0E b0P := by
  unfold sr2lakqnWsW
  refine ⟨by omega, by omega, by omega⟩

theorem sr2lakqn_rad_fact (lay : Sr2lakLay) {β : ℕ} (hβ : β < lay.nB) :
    Nat.factorial (lay.ty β).nF ≤ sr2lagRad lay ∧ Nat.factorial (lay.ty β).nO ≤ sr2lagRad lay ∧
      272 ≤ sr2lagRad lay := by
  have h0 := Nat.factorial_pos lay.nmax
  have h1 := Nat.factorial_le (sr2lsec_nF_le lay hβ)
  have h2 := Nat.factorial_le (sr2lsec_nO_le lay hβ)
  unfold sr2lagRad
  refine ⟨by omega, by omega, by omega⟩

/-- The index facts of block `β` (positions in the code digits). -/
theorem sr2lakqn_bcl_arith (lay : Sr2lakLay) {β : ℕ} (hβ : β < lay.nB) :
    lay.off (·.ap) β + (lay.ty β).ap ≤ lay.AP ∧ lay.off (·.tp) β + (lay.ty β).tp ≤ lay.TP ∧
      lay.off (·.nJ) β + (lay.ty β).nJ ≤ lay.JT :=
  ⟨sr2lakqn_off_add_le lay (·.ap) hβ, sr2lakqn_off_add_le lay (·.tp) hβ,
    sr2lakqn_off_add_le lay (·.nJ) hβ⟩

theorem sr2lakqn_blkM {lay : Sr2lakLay} {ν : ℕ → ℤ} {LAY : ℕ} (h : Seg ν LAY (sr2lakqLay lay))
    {β e : ℕ} (hβ : β < lay.nB) (he : e < 18) :
    ν (LAY + 28 + 18 * β + e) = (((sr2lakqBlk lay β).getD e 0 : ℕ) : ℤ) := by
  rw [← sr2lakqk_seg_blk h hβ he]; congr 1; ring

/-- **The code digits of block `β`** at their memory positions. -/
theorem sr2lakqn_bcl_dig (lay : Sr2lakLay) (pre : List ℕ) (c : ℕ) {β : ℕ} (hβ : β < lay.nB)
    {ν : ℕ → ℤ} {G : ℕ} (hG : ∀ k < (sr2lakqnRsC lay).length, ν (G + k) = sr2lakqnDg lay c k) :
    (∀ j < (lay.ty β).ap, ν ((G + (lay.dZ + lay.dX + lay.RT + lay.TP) + lay.RL + lay.SP + lay.off (·.ap) β) + j) = (((sr2lakqnWPOf lay (sr2lagTbOf lay c) pre β).apR j : ℕ) : ℤ)) ∧
    (∀ j < (lay.ty β).ap, ν ((G + (lay.dZ + lay.dX + lay.RT + lay.TP) + lay.RL + lay.SP + lay.off (·.ap) β) + (lay.RT + lay.TP + lay.RL + lay.SP + lay.AP) + j) = (((sr2lakqnWPOf lay (sr2lagTbOf lay c) pre β).apD j : ℕ) : ℤ)) ∧
    (∀ j < (lay.ty β).tp, ν ((G + lay.dZ + lay.dX + lay.RT + lay.off (·.tp) β) + j) = (((sr2lakqnWPOf lay (sr2lagTbOf lay c) pre β).tpR j : ℕ) : ℤ)) ∧
    (∀ j < (lay.ty β).tp, ν ((G + lay.dZ + lay.dX + lay.RT + lay.off (·.tp) β) + (lay.RT + lay.TP + lay.RL + lay.SP + lay.AP) + j) = (((sr2lakqnWPOf lay (sr2lagTbOf lay c) pre β).tpD j : ℕ) : ℤ)) ∧
    (∀ m < lay.SP, ν ((G + (lay.dZ + lay.dX + lay.RT + lay.TP) + lay.RL) + m) = (((sr2lakqnWPOf lay (sr2lagTbOf lay c) pre β).spR m : ℕ) : ℤ)) ∧
    (∀ m < lay.SP, ν ((G + (lay.dZ + lay.dX + lay.RT + lay.TP) + lay.RL) + (lay.RT + lay.TP + lay.RL + lay.SP + lay.AP) + m) = (((sr2lakqnWPOf lay (sr2lagTbOf lay c) pre β).spD m : ℕ) : ℤ)) ∧
    (∀ i < lay.dX, ν (G + lay.dZ + i) = (((sr2lakqnWPOf lay (sr2lagTbOf lay c) pre β).dxd i : ℕ) : ℤ)) := by
  have hlen := sr2lakqn_rsC_len lay
  obtain ⟨hoA, hoT, -⟩ := sr2lakqn_bcl_arith lay hβ
  refine ⟨fun j hj => ?_, fun j hj => ?_, fun j hj => ?_, fun j hj => ?_, fun m hm => ?_,
    fun m hm => ?_, fun i hi => ?_⟩
  · rw [sr2lakqn_wp_apR lay pre c hβ hj, ← hG _ (by unfold sr2lakqnPSR; omega)]
    congr 1; unfold sr2lakqnPSR; ring
  · rw [sr2lakqn_wp_apD lay pre c hβ hj, ← hG _ (by unfold sr2lakqnPSD; omega)]
    congr 1; unfold sr2lakqnPSD; ring
  · rw [sr2lakqn_wp_tpR lay pre c hβ hj, ← hG _ (by unfold sr2lakqnPTR; omega)]
    congr 1; unfold sr2lakqnPTR; ring
  · rw [sr2lakqn_wp_tpD lay pre c hβ hj, ← hG _ (by unfold sr2lakqnPTD; omega)]
    congr 1; unfold sr2lakqnPTD; ring
  · rw [sr2lakqn_wp_spR lay pre c (β := β) hm, ← hG _ (by unfold sr2lakqnPSR; omega)]
    congr 1; unfold sr2lakqnPSR; ring
  · rw [sr2lakqn_wp_spD lay pre c (β := β) hm, ← hG _ (by unfold sr2lakqnPSD; omega)]
    congr 1; unfold sr2lakqnPSD; ring
  · rw [sr2lakqn_wp_dxd lay pre c hβ hi, ← hG _ (by unfold sr2lakqnPX; omega)]
    congr 1; unfold sr2lakqnPX; ring

/-- **The keys of block `β`** (the `O` frame bases and their equality bit). -/
theorem sr2lakqn_bcl_key (lay : Sr2lakLay) (pre : List ℕ) (c : ℕ) {β : ℕ} (hβ : β < lay.nB) :
    (sr2lakqnWPOf lay (sr2lagTbOf lay c) pre β).ORb = sr2lagOffOF lay + sr2lagOFoff lay β + sr2lakqnKap (sr2lakqnWPOf lay (sr2lagTbOf lay c) pre β).apR (sr2lakqnWPOf lay (sr2lagTbOf lay c) pre β).tpR (lay.ty β).ap (lay.ty β).tp * (1 + (lay.ty β).nO) ∧
    (sr2lakqnWPOf lay (sr2lagTbOf lay c) pre β).ODb = sr2lagOffOF lay + sr2lagOFoff lay β + sr2lakqnKap (sr2lakqnWPOf lay (sr2lagTbOf lay c) pre β).apD (sr2lakqnWPOf lay (sr2lagTbOf lay c) pre β).tpD (lay.ty β).ap (lay.ty β).tp * (1 + (lay.ty β).nO) ∧
    (sr2lakqnB (sr2lakqnWPOf lay (sr2lagTbOf lay c) pre β).eqO : ℕ) = if sr2lakqnKap (sr2lakqnWPOf lay (sr2lagTbOf lay c) pre β).apR (sr2lakqnWPOf lay (sr2lagTbOf lay c) pre β).tpR (lay.ty β).ap (lay.ty β).tp = sr2lakqnKap (sr2lakqnWPOf lay (sr2lagTbOf lay c) pre β).apD (sr2lakqnWPOf lay (sr2lagTbOf lay c) pre β).tpD (lay.ty β).ap (lay.ty β).tp then 1 else 0 := by
  obtain ⟨kR, kD, kE⟩ := sr2lakqn_wp_O lay pre c hβ
  have cR : sr2lakqnKap (sr2lakqnKaR lay c β) (sr2lakqnKtR lay c β) (lay.ty β).ap (lay.ty β).tp = sr2lakqnKap (sr2lakqnWPOf lay (sr2lagTbOf lay c) pre β).apR (sr2lakqnWPOf lay (sr2lagTbOf lay c) pre β).tpR (lay.ty β).ap (lay.ty β).tp :=
    sr2lakqn_kap_congr (fun i hi => (sr2lakqn_wp_apR lay pre c hβ hi).symm)
      (fun i hi => (sr2lakqn_wp_tpR lay pre c hβ hi).symm)
  have cD : sr2lakqnKap (sr2lakqnKaD lay c β) (sr2lakqnKtD lay c β) (lay.ty β).ap (lay.ty β).tp = sr2lakqnKap (sr2lakqnWPOf lay (sr2lagTbOf lay c) pre β).apD (sr2lakqnWPOf lay (sr2lagTbOf lay c) pre β).tpD (lay.ty β).ap (lay.ty β).tp :=
    sr2lakqn_kap_congr (fun i hi => (sr2lakqn_wp_apD lay pre c hβ hi).symm)
      (fun i hi => (sr2lakqn_wp_tpD lay pre c hβ hi).symm)
  rw [cR] at kR kE
  rw [cD] at kD kE
  refine ⟨kR, kD, ?_⟩
  unfold sr2lakqnB
  by_cases h : sr2lakqnKap (sr2lakqnWPOf lay (sr2lagTbOf lay c) pre β).apR (sr2lakqnWPOf lay (sr2lagTbOf lay c) pre β).tpR (lay.ty β).ap (lay.ty β).tp = sr2lakqnKap (sr2lakqnWPOf lay (sr2lagTbOf lay c) pre β).apD (sr2lakqnWPOf lay (sr2lagTbOf lay c) pre β).tpD (lay.ty β).ap (lay.ty β).tp
  · rw [if_pos (kE.2 h), if_pos h]
  · rw [if_neg (fun h' => h (kE.1 h')), if_neg h]

/-- Header reads. -/
theorem sr2lakqn_hdr_facts {lay : Sr2lakLay} {ν : ℕ → ℤ} {LAY : ℕ} (h : Seg ν LAY (sr2lakqLay lay)) :
    ν (LAY + 1) = ((lay.dX : ℕ) : ℤ) ∧ ν (LAY + 2) = ((lay.dZ : ℕ) : ℤ) ∧
    ν (LAY + 3) = ((lay.AP : ℕ) : ℤ) ∧ ν (LAY + 4) = ((lay.SP : ℕ) : ℤ) ∧
    ν (LAY + 5) = ((lay.RL : ℕ) : ℤ) ∧ ν (LAY + 6) = ((lay.TP : ℕ) : ℤ) ∧
    ν (LAY + 7) = ((lay.RT : ℕ) : ℤ) ∧ ν (LAY + 11) = ((lay.dIn : ℕ) : ℤ) ∧
    ν (LAY + 12) = ((sr2lagOffP lay : ℕ) : ℤ) ∧ ν (LAY + 13) = ((sr2lagOffT lay : ℕ) : ℤ) ∧
    ν (LAY + 15) = ((sr2lagOffOF lay : ℕ) : ℤ) ∧ ν (LAY + 17) = ((sr2lagRad lay : ℕ) : ℤ) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (rw [sr2lakqep_hdr h (by norm_num)]; rfl)

/-- Block-record reads. -/
theorem sr2lakqn_blk_facts {lay : Sr2lakLay} {ν : ℕ → ℤ} {LAY : ℕ} (h : Seg ν LAY (sr2lakqLay lay))
    {β : ℕ} (hβ : β < lay.nB) :
    ν (LAY + 28 + 18 * β) = ((lay.blkTy β : ℕ) : ℤ) ∧
    ν (LAY + 28 + 18 * β + 1) = ((lay.off (·.nF) β : ℕ) : ℤ) ∧
    ν (LAY + 28 + 18 * β + 3) = ((lay.off (·.rho) β : ℕ) : ℤ) ∧
    ν (LAY + 28 + 18 * β + 4) = ((lay.off (·.nJ) β : ℕ) : ℤ) ∧
    ν (LAY + 28 + 18 * β + 5) = ((lay.off (·.ap) β : ℕ) : ℤ) ∧
    ν (LAY + 28 + 18 * β + 8) = ((lay.off (·.tp) β : ℕ) : ℤ) ∧
    ν (LAY + 28 + 18 * β + 16) = ((∑ i ∈ range β, sr2lagFW lay i : ℕ) : ℤ) ∧
    ν (LAY + 28 + 18 * β + 17) = ((sr2lagOFoff lay β : ℕ) : ℤ) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← Nat.add_zero (LAY + 28 + 18 * β), sr2lakqn_blkM h hβ (by norm_num)]; rfl
  all_goals (rw [sr2lakqn_blkM h hβ (by norm_num)]; rfl)

/-- Type-row reads (row `g` of the constant table, for the type `ty = tys g`). -/
theorem sr2lakqn_row_facts {nb : ℕ} {tys : ℕ → Sr2lakTy} {a : ℕ → ℤ} {ν : ℕ → ℤ} {CT g : ℕ}
    {ty : Sr2lakTy} (hCT : Seg ν CT ((sr2lakqnCT nb tys a).map fun x : ℕ => (x : ℤ))) (hg : g < nb)
    (hty : ty = tys g) :
    ν (CT + 18 * g) = ((ty.nF : ℕ) : ℤ) ∧
    ν (CT + 18 * g + 1) = ((Nat.factorial ty.nF : ℕ) : ℤ) ∧
    ν (CT + 18 * g + 2) = ((ty.nO : ℕ) : ℤ) ∧
    ν (CT + 18 * g + 3) = ((Nat.factorial ty.nO : ℕ) : ℤ) ∧
    ν (CT + 18 * g + 4) = ((ty.ap : ℕ) : ℤ) ∧ ν (CT + 18 * g + 5) = ((ty.tp : ℕ) : ℤ) ∧
    ν (CT + 18 * g + 6) = ((ty.nJ : ℕ) : ℤ) ∧ ν (CT + 18 * g + 7) = ((ty.rho : ℕ) : ℤ) ∧
    ν (CT + 18 * g + 8) = ((sr2lakqnCO nb tys g : ℕ) : ℤ) ∧
    ν (CT + 18 * g + 9) = ((sr2lakqnCO nb tys g + sr2lakqnPR ty * sr2lakqnNC ty : ℕ) : ℤ) ∧
    ν (CT + 18 * g + 10) = ((sr2lakqnPR ty : ℕ) : ℤ) ∧
    ν (CT + 18 * g + 11) = ((sr2lakqnNC ty : ℕ) : ℤ) ∧
    ν (CT + 18 * g + 12) = ((sr2lakqnSpan ty : ℕ) : ℤ) ∧
    ν (CT + 18 * g + 13) = (((a g).natAbs : ℕ) : ℤ) ∧
    ν (CT + 18 * g + 14) = (((if a g < 0 then 1 else 0 : ℕ)) : ℤ) ∧
    ν (CT + 18 * g + 15) = ((2 ^ ty.tp : ℕ) : ℤ) ∧
    ν (CT + 18 * g + 16) = ((1 + ty.nO : ℕ) : ℤ) ∧
    ν (CT + 18 * g + 17) = (((a g).natAbs * sr2lakqnSpan ty : ℕ) : ℤ) := by
  subst hty
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← Nat.add_zero (CT + 18 * g), sr2lakqn_ct_rowM hCT hg (by norm_num)]; rfl
  all_goals (rw [sr2lakqn_ct_rowM hCT hg (by norm_num)]; rfl)

/-- The decoding and class tables of type `ty = tys g`. -/
theorem sr2lakqn_tab_facts {nb : ℕ} {tys : ℕ → Sr2lakTy} {a : ℕ → ℤ} {ν : ℕ → ℤ} {CT g : ℕ}
    {ty : Sr2lakTy} (hCT : Seg ν CT ((sr2lakqnCT nb tys a).map fun x : ℕ => (x : ℤ))) (hg : g < nb)
    (hty : ty = tys g) :
    (∀ v < sr2lakqnPR ty, ∀ k < sr2lakqnNC ty, ν (CT + sr2lakqnCO nb tys g + v * sr2lakqnNC ty + k) =
      (((sr2lakqbDec (sr2lakqbRs ty) v).getD k 0 : ℕ) : ℤ)) ∧
    (∀ v < sr2lakqnPR ty, ν (CT + (sr2lakqnCO nb tys g + sr2lakqnPR ty * sr2lakqnNC ty) + v) =
      ((sr2lakqbTab ty (sr2lakqbDec (sr2lakqbRs ty) v) : ℕ) : ℤ)) ∧
    sr2lakqnCO nb tys g + sr2lakqnPR ty * sr2lakqnNC ty + sr2lakqnPR ty ≤ sr2lakqnCO nb tys nb := by
  subst hty
  have hco := sr2lakqn_co_le nb tys hg
  have hbl := sr2lakqn_blkL_length (tys g)
  refine ⟨fun v hv k hk => ?_, fun v hv => ?_, by omega⟩
  · have hi : v * sr2lakqnNC (tys g) + k < (sr2lakqnBlkL (tys g)).length := by
      rw [hbl]
      have : v * sr2lakqnNC (tys g) + k < (v + 1) * sr2lakqnNC (tys g) := by
        rw [Nat.succ_mul]; omega
      have : (v + 1) * sr2lakqnNC (tys g) ≤ sr2lakqnPR (tys g) * sr2lakqnNC (tys g) :=
        Nat.mul_le_mul_right _ hv
      omega
    rw [Nat.add_assoc (CT + _), sr2lakqn_ct_blkM hCT hg hi, sr2lakqn_decL_get _ hv hk]
  · have hi : sr2lakqnPR (tys g) * sr2lakqnNC (tys g) + v < (sr2lakqnBlkL (tys g)).length := by
      rw [hbl]; omega
    rw [← Nat.add_assoc, Nat.add_assoc (CT + _), sr2lakqn_ct_blkM hCT hg hi,
      sr2lakqn_tabL_get _ hv]

/-! ## 2. The block step -/

section L0

variable {lim : Limits} {P : Program} {iBe iBlk iWs iEnum iConv iFr iCst iFL iDL iJL iForm iDiv d POW : ℕ}

set_option maxHeartbeats 40000000 in
/-- **Stage E with the block DP** at block `β` of code `c` (memory `ν` after the keys). -/
theorem sr2lakqnBcLE_meets (hbe : P[iBe]? = some (sr2lakqnBeBody iBlk))
    (hblk : P[iBlk]? = some (sr2lakqnBlkBody iWs iEnum iConv))
    (hws : P[iWs]? = some (sr2lakqnWsBody iFr iCst iFL iDL iJL))
    (henum : P[iEnum]? = some sr2lakqnEnumBody) (hconv : P[iConv]? = some sr2lakqdConvBody)
    (hfr : P[iFr]? = some (sr2lakqnFrBody iDiv)) (hcst : P[iCst]? = some sr2lakqnCstBody)
    (hfl : P[iFL]? = some (sr2lakqnFLBody iForm)) (hdl : P[iDL]? = some sr2lakqnDLBody)
    (hjl : P[iJL]? = some (sr2lakqnJLBody iForm)) (hform : P[iForm]? = some (sr2lakqnFormBody iDiv))
    (hdiv : P[iDiv]? = some srDivNatBody) (hstd : Std lim)
    (lay : Sr2lakLay) (nb : ℕ) (tys : ℕ → Sr2lakTy) (a : ℕ → ℤ) (pre : List ℕ) (c β : ℕ)
    {μ ν : ℕ → ℤ} {CT LAY G FR PWA WS LAW OLD LEN NEW WE WC : ℕ}
    (hβ : β < lay.nB) (hg : lay.blkTy β < nb) (hty : lay.ty β = tys (lay.blkTy β))
    (hJT : lay.JT ≤ lay.dX + lay.SP)
    (hLAY : Seg ν LAY (sr2lakqLay lay))
    (hCT : Seg ν CT ((sr2lakqnCT nb tys a).map fun x : ℕ => (x : ℤ)))
    (hG : ∀ k < (sr2lakqnRsC lay).length, ν (G + k) = sr2lakqnDg lay c k)
    (hPW : ∀ i < lay.dIn, ν (PWA + i) = ((sr2lakqbPw lay (sr2lagTbOf lay c) i).val : ℤ))
    (hFR : Sr2lcDigitsAt ν FR pre) (hlt : ∀ x ∈ pre, x < sr2lagRad lay)
    (F : ℕ → ℕ) (hF : ∀ x < LEN, ν (OLD + x) = F x)
    (hW0 : ν WS = (((sr2lakqnWPOf lay (sr2lagTbOf lay c) pre β).ORb : ℕ) : ℤ)) (hW1 : ν (WS + 1) = (((sr2lakqnWPOf lay (sr2lagTbOf lay c) pre β).ODb : ℕ) : ℤ))
    (hW2 : ν (WS + 2) = ((sr2lakqnB (sr2lakqnWPOf lay (sr2lagTbOf lay c) pre β).eqO : ℕ) : ℤ))
    (hνμ : ∀ x, (x < WS ∨ WS + 3 ≤ x) → ν x = μ x)
    (hLw : LAY + (sr2lakqLay lay).length ≤ WS) (hCw : CT + (sr2lakqnCT nb tys a).length ≤ WS)
    (hGw : G + (sr2lakqnRsC lay).length ≤ WS) (hPWw : PWA + lay.dIn ≤ WS)
    (hFRw : FR + pre.length ≤ WS)
    (hWS : WS + 3 * sr2lakqnNC (lay.ty β) ≤ LAW)
    (hLAW : LAW + sr2lakqnSpan (lay.ty β) + 1 ≤ OLD) (hOLD : OLD + LEN ≤ NEW)
    (hsp : NEW + LEN + 2 * ((a (lay.blkTy β)).natAbs * sr2lakqnSpan (lay.ty β)) ≤ lim.space)
    (hwW : ((sr2lakqnWsW (sr2lakqnWPOf lay (sr2lagTbOf lay c) pre β) (sr2lagRad lay)
      (lay.off (·.nF) β * lay.dX) (sr2lagOffP lay + lay.off (·.rho) β * lay.dIn) : ℕ) : ℤ) +
      lim.space ≤ lim.word)
    (haaw : ((2 * (a (lay.blkTy β)).natAbs : ℕ) : ℤ) + lim.space ≤ lim.word)
    (hWE : sr2lakqnPR (lay.ty β) * ∏ k ∈ range (sr2lakqnNC (lay.ty β)),
      sr2lakqnEW (sr2lakqnWsE (sr2lakqnWPOf lay (sr2lagTbOf lay c) pre β)) k ≤ WE)
    (hWEw : (WE : ℤ) + lim.space ≤ lim.word)
    (hWC : ∀ y, sr2lakqdCv F (sr2lakqbLaw lay (sr2lagTbOf lay c) pre β) (fun s => (((((a (lay.blkTy β)).natAbs * sr2lakqnSpan (lay.ty β)) : ℕ) : ℤ) + (-a (lay.blkTy β)) * s).toNat) LEN (sr2lakqnSpan (lay.ty β) + 1) y ≤ WC)
    (hWCw : (WC : ℤ) + lim.space ≤ lim.word)
    (hPRw : (sr2lakqnPR (lay.ty β) : ℤ) ≤ lim.word) (hd : d + 5 < lim.depth) :
    Meets lim P iBe d [(CT : ℤ), (LAY : ℤ), (β : ℤ), (G : ℤ), (FR : ℤ), (pre.length : ℤ),
        (PWA : ℤ), (POW : ℤ), 0, (WS : ℤ), (LAW : ℤ), (OLD : ℤ), (LEN : ℤ), (NEW : ℤ),
        ((sr2lagOffFF lay + (sr2lagTbOf lay c).lsR * sr2lagFFW lay : ℕ) : ℤ),
        ((sr2lagOffFF lay + (sr2lagTbOf lay c).lsD * sr2lagFFW lay : ℕ) : ℤ),
        (sr2lakqnB (decide ((sr2lagTbOf lay c).lsD = (sr2lagTbOf lay c).lsR)) : ℤ),
        ((LAY + 28 + 18 * β) : ℤ), ((CT + 18 * lay.blkTy β) : ℤ),
        ((sr2lagRad lay / Nat.factorial (lay.ty β).nF : ℕ) : ℤ),
        ((sr2lagRad lay / Nat.factorial (lay.ty β).nO : ℕ) : ℤ),
        ((sr2lagRad lay / 272 : ℕ) : ℤ),
        2 * (((if a (lay.blkTy β) < 0 then 1 else 0 : ℕ) : ℕ) : ℤ) * (((a (lay.blkTy β)).natAbs : ℕ) : ℤ) -
          (((a (lay.blkTy β)).natAbs : ℕ) : ℤ), 0,
        (((lay.dZ + lay.dX + lay.RT + lay.TP : ℕ) : ℤ)), ((lay.RT + lay.TP + lay.RL + lay.SP + lay.AP) : ℤ), ((G + (lay.dZ + lay.dX + lay.RT + lay.TP) + lay.RL + lay.SP + lay.off (·.ap) β) : ℤ),
        ((G + lay.dZ + lay.dX + lay.RT + lay.off (·.tp) β) : ℤ), ((G + (lay.dZ + lay.dX + lay.RT + lay.TP) + lay.RL) : ℤ)] ν
      (sr2lakqnBlkT (sr2lakqnWPOf lay (sr2lagTbOf lay c) pre β) (sr2lagRad lay) (sr2lakqnPR (lay.ty β)) (sr2lakqnNC (lay.ty β))
        (sr2lakqnSpan (lay.ty β)) LEN ((a (lay.blkTy β)).natAbs * sr2lakqnSpan (lay.ty β)) + 600)
      fun r μ' => r = 0 ∧ (∀ y < LEN + 2 * ((a (lay.blkTy β)).natAbs * sr2lakqnSpan (lay.ty β)), μ' (NEW + y) =
          (sr2lakqdCv F (sr2lakqbLaw lay (sr2lagTbOf lay c) pre β) (fun s => (((((a (lay.blkTy β)).natAbs * sr2lakqnSpan (lay.ty β)) : ℕ) : ℤ) + (-a (lay.blkTy β)) * s).toNat) LEN (sr2lakqnSpan (lay.ty β) + 1) y : ℤ)) ∧
        ∀ x, (x < WS ∨ (LAW + sr2lakqnSpan (lay.ty β) + 1 ≤ x ∧ x < NEW) ∨
          NEW + LEN + 2 * ((a (lay.blkTy β)).natAbs * sr2lakqnSpan (lay.ty β)) ≤ x) → μ' x = μ x := by
  have hsw := hstd.space_le
  have hlen := sr2lakqn_rsC_len lay
  have hLl := sr2lakqk_lay_len lay
  have hCl := sr2lakqn_ct_length nb tys a
  obtain ⟨hoA, hoT, hoJ⟩ := sr2lakqn_bcl_arith lay hβ
  have hCO : 18 * nb ≤ sr2lakqnCO nb tys nb := Nat.le_add_right _ _
  obtain ⟨hRF, hRO, hR272⟩ := sr2lakqn_rad_fact lay hβ
  obtain ⟨hX1, hX2, hX3⟩ := sr2lakqn_wsW_ge (sr2lakqnWPOf lay (sr2lagTbOf lay c) pre β)
    (sr2lagRad lay) (lay.off (·.nF) β * lay.dX) (sr2lagOffP lay + lay.off (·.rho) β * lay.dIn)
  obtain ⟨hL1, hL2, -, -, -, -, -, hL11, hL12, hL13, -, hL17⟩ := sr2lakqn_hdr_facts hLAY
  obtain ⟨-, hB1, hB3, hB4, -, -, hB16, -⟩ := sr2lakqn_blk_facts hLAY hβ
  obtain ⟨hT0, hT1, hT2, hT3, hT4, hT5, hT6, hT7, hT8, hT9, hT10, hT11, hT12, -, -, -, -, hT17⟩ :=
    sr2lakqn_row_facts hCT hg hty
  obtain ⟨hdec, htab, hTB⟩ := sr2lakqn_tab_facts hCT hg hty
  obtain ⟨mAR, mAD, mTR, mTD, mSR, mSD, mX⟩ := sr2lakqn_bcl_dig lay pre c hβ hG
  have hnC : sr2lakqnNC (lay.ty β) = (sr2lakqnWsE (sr2lakqnWPOf lay (sr2lagTbOf lay c) pre β)).length := by
    rw [← sr2lakqn_ws_enc, List.length_map, sr2lakqn_ws_length]; rfl
  have hNC := sr2lakqn_nC_pos (lay.ty β)
  have b1 : ∀ (b : Bool), (if b then 1 else 0 : ℕ) < 17 := fun b => by split_ifs <;> omega
  have hlaw : ∀ σ, sr2lakqnLw (fun v k => (sr2lakqbDec (sr2lakqbRs (lay.ty β)) v).getD k 0)
      (fun v => sr2lakqbTab (lay.ty β) (sr2lakqbDec (sr2lakqbRs (lay.ty β)) v))
      (sr2lakqnEK (sr2lakqnWsE (sr2lakqnWPOf lay (sr2lagTbOf lay c) pre β))) (sr2lakqnEX (sr2lakqnWsE (sr2lakqnWPOf lay (sr2lagTbOf lay c) pre β))) (sr2lakqnEW (sr2lakqnWsE (sr2lakqnWPOf lay (sr2lagTbOf lay c) pre β)))
      (sr2lakqnNC (lay.ty β)) (sr2lakqnPR (lay.ty β)) σ = (sr2lakqbLaw lay (sr2lagTbOf lay c) pre β) σ :=
    fun σ => sr2lakqn_blk_law lay (sr2lagTbOf lay c) pre β σ
  have hlawF : (sr2lakqnLw (fun v k => (sr2lakqbDec (sr2lakqbRs (lay.ty β)) v).getD k 0)
      (fun v => sr2lakqbTab (lay.ty β) (sr2lakqbDec (sr2lakqbRs (lay.ty β)) v))
      (sr2lakqnEK (sr2lakqnWsE (sr2lakqnWPOf lay (sr2lagTbOf lay c) pre β))) (sr2lakqnEX (sr2lakqnWsE (sr2lakqnWPOf lay (sr2lagTbOf lay c) pre β))) (sr2lakqnEW (sr2lakqnWsE (sr2lakqnWPOf lay (sr2lagTbOf lay c) pre β)))
      (sr2lakqnNC (lay.ty β)) (sr2lakqnPR (lay.ty β))) = (sr2lakqbLaw lay (sr2lagTbOf lay c) pre β) := funext hlaw
  have hA := sr2lakqn_step_A (a (lay.blkTy β))
  have hAabs : |2 * (((if a (lay.blkTy β) < 0 then 1 else 0 : ℕ) : ℕ) : ℤ) * (((a (lay.blkTy β)).natAbs : ℕ) : ℤ) -
      (((a (lay.blkTy β)).natAbs : ℕ) : ℤ)| = (((a (lay.blkTy β)).natAbs : ℕ) : ℤ) := by
    rw [hA, abs_neg, Int.natCast_natAbs]
  have hspan := sr2lakqn_tab_le (lay.ty β)
  have hBlk := sr2lakqnBlk_meets (d := d + 1) hblk hws henum hconv hfr hcst hfl hdl hjl hform hdiv
    hstd (sr2lakqnWPOf lay (sr2lagTbOf lay c) pre β) (FR := FR) (DXA := G + lay.dZ) (APRA := (G + (lay.dZ + lay.dX + lay.RT + lay.TP) + lay.RL + lay.SP + lay.off (·.ap) β)) (APDA := (G + (lay.dZ + lay.dX + lay.RT + lay.TP) + lay.RL + lay.SP + lay.off (·.ap) β) + (lay.RT + lay.TP + lay.RL + lay.SP + lay.AP))
    (TPRA := (G + lay.dZ + lay.dX + lay.RT + lay.off (·.tp) β)) (TPDA := (G + lay.dZ + lay.dX + lay.RT + lay.off (·.tp) β) + (lay.RT + lay.TP + lay.RL + lay.SP + lay.AP)) (SPRA := (G + (lay.dZ + lay.dX + lay.RT + lay.TP) + lay.RL)) (SPDA := (G + (lay.dZ + lay.dX + lay.RT + lay.TP) + lay.RL) + (lay.RT + lay.TP + lay.RL + lay.SP + lay.AP))
    (PWA := PWA) (WS := WS) (Rb := sr2lagRad lay) (MJ := lay.SP)
    (DEC := CT + sr2lakqnCO nb tys (lay.blkTy β))
    (TAB := CT + (sr2lakqnCO nb tys (lay.blkTy β) + sr2lakqnPR (lay.ty β) * sr2lakqnNC (lay.ty β)))
    (PR := sr2lakqnPR (lay.ty β)) (nC := sr2lakqnNC (lay.ty β)) (LAW := LAW)
    (SPAN := sr2lakqnSpan (lay.ty β)) (OLD := OLD) (LEN := LEN) (SH := ((a (lay.blkTy β)).natAbs * sr2lakqnSpan (lay.ty β))) (NEW := NEW)
    (WE := WE) (WC := WC)
    (A := 2 * (((if a (lay.blkTy β) < 0 then 1 else 0 : ℕ) : ℕ) : ℤ) * (((a (lay.blkTy β)).natAbs : ℕ) : ℤ) -
      (((a (lay.blkTy β)).natAbs : ℕ) : ℤ))
    rfl rfl
    (fun j hj => by rw [hFR j hj]; show _ = ((pre.getD j 0 : ℕ) : ℤ); rw [List.getD_eq_getElem _ _ hj])
    (fun j hj => by
      show pre.getD j 0 ≤ _; rw [List.getD_eq_getElem _ _ hj]; exact (hlt _ (List.getElem_mem _)).le)
    mX (fun i => Nat.mod_lt _ (by norm_num)) mAR mAD mTR mTD
    (fun _ _ => ⟨b1 _, b1 _⟩) (fun _ _ => ⟨b1 _, b1 _⟩) mSR mSD
    (fun m _ => ⟨ZMod.val_lt (sr2lagSPd lay (sr2lagTbOf lay c).lsR m), ZMod.val_lt (sr2lagSPd lay (sr2lagTbOf lay c).lsD m)⟩)
    (by show lay.off (·.nJ) β + (lay.ty β).nJ ≤ lay.dX + lay.SP; clear * - hoJ hJT; omega)
    hPW (fun i => ZMod.val_lt (sr2lakqbPw lay (sr2lagTbOf lay c) i)) hnC
    (Or.inl hFRw) (Or.inl (by (try dsimp only [sr2lakqnWPOf] at *); clear * - hGw hlen; omega)) (Or.inl (by (try dsimp only [sr2lakqnWPOf] at *); clear * - hGw hlen hoA; omega))
    (Or.inl (by (try dsimp only [sr2lakqnWPOf] at *); clear * - hGw hlen hoA; omega)) (Or.inl (by (try dsimp only [sr2lakqnWPOf] at *); clear * - hGw hlen hoT; omega))
    (Or.inl (by (try dsimp only [sr2lakqnWPOf] at *); clear * - hGw hlen hoT; omega)) (Or.inl (by (try dsimp only [sr2lakqnWPOf] at *); clear * - hGw hlen; omega))
    (Or.inl (by (try dsimp only [sr2lakqnWPOf] at *); clear * - hGw hlen; omega)) (Or.inl hPWw)
    (by (try dsimp only [sr2lakqnWPOf] at *); clear * - hFRw hWS hLAW hOLD hsp; omega) (by (try dsimp only [sr2lakqnWPOf] at *); clear * - hGw hlen hWS hLAW hOLD hsp; omega)
    (by (try dsimp only [sr2lakqnWPOf] at *); clear * - hGw hlen hoA hWS hLAW hOLD hsp; omega)
    (by (try dsimp only [sr2lakqnWPOf] at *); clear * - hGw hlen hoA hWS hLAW hOLD hsp; omega)
    (by (try dsimp only [sr2lakqnWPOf] at *); clear * - hGw hlen hoT hWS hLAW hOLD hsp; omega)
    (by (try dsimp only [sr2lakqnWPOf] at *); clear * - hGw hlen hoT hWS hLAW hOLD hsp; omega)
    (by (try dsimp only [sr2lakqnWPOf] at *); clear * - hGw hlen hWS hLAW hOLD hsp; omega) (by (try dsimp only [sr2lakqnWPOf] at *); clear * - hGw hlen hWS hLAW hOLD hsp; omega)
    (by (try dsimp only [sr2lakqnWPOf] at *); clear * - hPWw hWS hLAW hOLD hsp; omega) hwW
    (fun v k => (sr2lakqbDec (sr2lakqbRs (lay.ty β)) v).getD k 0)
    (fun v => sr2lakqbTab (lay.ty β) (sr2lakqbDec (sr2lakqbRs (lay.ty β)) v))
    hdec htab (fun v _ => hspan _) (sr2lakqn_wsE_w1 _ hRF hRO hR272)
    (by (try dsimp only [sr2lakqnWPOf] at *); clear * - hTB hCw hCl; omega) (by (try dsimp only [sr2lakqnWPOf] at *); clear * - hTB hCw hCl; omega) hWS hWE hWEw F hF
    (Or.inr hLAW) hOLD (by (try dsimp only [sr2lakqnWPOf] at *); clear * - hLAW hOLD; omega)
    (by rw [hAabs]; push_cast; exact le_rfl) hsp
    (by rw [hlawF, hA]; exact hWC) hWCw
    (by
      rw [hAabs]
      have h0 : (0 : ℤ) ≤ (((a (lay.blkTy β)).natAbs : ℕ) : ℤ) := Int.natCast_nonneg _
      have h1 : (0 : ℤ) ≤ (lim.space : ℤ) := Int.natCast_nonneg _
      rw [Nat.cast_mul, Nat.cast_ofNat] at haaw; linarith) hPRw (by omega)
  refine (sr2lakqnBcE_meets hbe hstd (sr2lakqnWPOf lay (sr2lagTbOf lay c) pre β) (TR := (CT + 18 * lay.blkTy β)) (RB := (LAY + 28 + 18 * β)) (it := ∑ i ∈ range β, sr2lagFW lay i)
    (FFR := sr2lagOffFF lay + (sr2lagTbOf lay c).lsR * sr2lagFFW lay)
    (FFD := sr2lagOffFF lay + (sr2lagTbOf lay c).lsD * sr2lagFFW lay)
    hT0 hT1 hT2 hT3 hT4 hT5 hT6 hT7 hT8 hT9 hT10 hT11 hT12 hT17 hL1 hL2 hL11 hL12 hL13 hL17
    hB1 hB3 hB4 hB16 hW0 hW1 hW2 rfl rfl
    (by (try dsimp only [sr2lakqnWPOf] at *); clear * - hCw hCl hCO hg hsw hsp hWS hLAW hOLD; omega)
    (by (try dsimp only [sr2lakqnWPOf] at *); clear * - hLw hLl hsw hsp hWS hLAW hOLD; omega)
    (by (try dsimp only [sr2lakqnWPOf] at *); clear * - hLw hLl hβ hsw hsp hWS hLAW hOLD; omega)
    (by (try dsimp only [sr2lakqnWPOf] at *); clear * - hsw hsp hWS hLAW hOLD hNC; omega) (by (try dsimp only [sr2lakqnWPOf] at *); clear * - hGw hlen hsw hsp hWS hLAW hOLD; omega)
    (by (try dsimp only [sr2lakqnWPOf] at *); clear * - hGw hlen hoA hsw hsp hWS hLAW hOLD; omega)
    (by (try dsimp only [sr2lakqnWPOf] at *); clear * - hGw hlen hoT hsw hsp hWS hLAW hOLD; omega)
    (by (try dsimp only [sr2lakqnWPOf] at *); clear * - hGw hlen hsw hsp hWS hLAW hOLD; omega)
    (by (try dsimp only [sr2lakqnWPOf] at *); clear * - hTB hCw hCl hsw hsp hWS hLAW hOLD; omega) (Nat.le_add_right _ _)
    (by (try dsimp only [sr2lakqnWPOf] at *); clear * - hX2 hwW; push_cast at hwW ⊢; omega)
    (by (try dsimp only [sr2lakqnWPOf] at *); clear * - hX3 hwW; push_cast at hwW ⊢; omega) (by omega) hBlk).mono le_rfl ?_
  rintro r μ' ⟨rfl, r', -, hN, hfr⟩
  refine ⟨rfl, fun y hy => ?_, fun x hx => ?_⟩
  · rw [hN y hy, hlawF, hA]
  · rw [hfr x (by (try dsimp only [sr2lakqnWPOf] at *); clear * - hx hLAW; omega), hνμ x (by (try dsimp only [sr2lakqnWPOf] at *); clear * - hx hWS hLAW hOLD hNC; omega)]

end L0


/-- The time of block `β` of a code. -/
def sr2lakqnBcLT (w : Sr2lakqnWP) (Rb PR nC SPAN LEN SH : ℕ) : ℕ :=
  sr2lakqnBlkT w Rb PR nC SPAN LEN SH + 600 + sr2lakqnKeyT w.ap w.tp +
    srDivNatSteps w.R (Nat.factorial w.nF) + srDivNatSteps w.R (Nat.factorial w.nO) +
    srDivNatSteps w.R 272 + 500 + 400

section L

variable {lim : Limits} {P : Program} {p iBb iBe iKey iDot iDiv iBlk iWs iEnum iConv iFr iCst iFL
  iDL iJL iForm d : ℕ}

set_option maxHeartbeats 40000000 in
/-- **Block `β` of code `c`.** -/
theorem sr2lakqnBcL_meets (hp : P[p]? = some (sr2lakqnBcBody iBb))
    (hbb : P[iBb]? = some (sr2lakqnBbBody iKey iDiv iBe)) (hbe : P[iBe]? = some (sr2lakqnBeBody iBlk))
    (hkey : P[iKey]? = some (sr2lakqnKeyBody iDot)) (hdot : P[iDot]? = some sr2lakqdDotBody)
    (hblk : P[iBlk]? = some (sr2lakqnBlkBody iWs iEnum iConv))
    (hws : P[iWs]? = some (sr2lakqnWsBody iFr iCst iFL iDL iJL))
    (henum : P[iEnum]? = some sr2lakqnEnumBody) (hconv : P[iConv]? = some sr2lakqdConvBody)
    (hfr : P[iFr]? = some (sr2lakqnFrBody iDiv)) (hcst : P[iCst]? = some sr2lakqnCstBody)
    (hfl : P[iFL]? = some (sr2lakqnFLBody iForm)) (hdl : P[iDL]? = some sr2lakqnDLBody)
    (hjl : P[iJL]? = some (sr2lakqnJLBody iForm)) (hform : P[iForm]? = some (sr2lakqnFormBody iDiv))
    (hdiv : P[iDiv]? = some srDivNatBody) (hstd : Std lim)
    (lay : Sr2lakLay) (nb : ℕ) (tys : ℕ → Sr2lakTy) (a : ℕ → ℤ) (pre : List ℕ) (c β : ℕ)
    {μ : ℕ → ℤ} {CT LAY G FR PWA POW WS LAW OLD LEN NEW NP WE WC : ℕ}
    (hβ : β < lay.nB) (hg : lay.blkTy β < nb) (htys : lay.tys = tys)
    (hJT : lay.JT ≤ lay.dX + lay.SP)
    (hLAY : Seg μ LAY (sr2lakqLay lay))
    (hCT : Seg μ CT ((sr2lakqnCT nb tys a).map fun x : ℕ => (x : ℤ)))
    (hG : ∀ k < (sr2lakqnRsC lay).length, μ (G + k) = sr2lakqnDg lay c k)
    (hPW : ∀ i < lay.dIn, μ (PWA + i) = ((sr2lakqbPw lay (sr2lagTbOf lay c) i).val : ℤ))
    (hPOW : ∀ i < NP, μ (POW + i) = ((2 ^ i : ℕ) : ℤ)) (hNP : (lay.ty β).ap + (lay.ty β).tp < NP)
    (hFR : Sr2lcDigitsAt μ FR pre) (hlt : ∀ x ∈ pre, x < sr2lagRad lay)
    (F : ℕ → ℕ) (hF : ∀ x < LEN, μ (OLD + x) = F x)
    (hLw : LAY + (sr2lakqLay lay).length ≤ WS) (hCw : CT + (sr2lakqnCT nb tys a).length ≤ WS)
    (hGP : G + (sr2lakqnRsC lay).length ≤ POW) (hPWw : PWA + lay.dIn ≤ WS)
    (hPOWw : POW + NP ≤ WS) (hFRw : FR + pre.length ≤ WS)
    (hWS : WS + 3 * sr2lakqnNC (lay.ty β) ≤ LAW)
    (hLAW : LAW + sr2lakqnSpan (lay.ty β) + 1 ≤ OLD) (hOLD : OLD + LEN ≤ NEW)
    (hsp : NEW + LEN + 2 * ((a (lay.blkTy β)).natAbs * sr2lakqnSpan (lay.ty β)) ≤ lim.space)
    (hwW : ((sr2lakqnWsW (sr2lakqnWPOf lay (sr2lagTbOf lay c) pre β) (sr2lagRad lay)
      (lay.off (·.nF) β * lay.dX) (sr2lagOffP lay + lay.off (·.rho) β * lay.dIn) : ℕ) : ℤ) +
      lim.space ≤ lim.word)
    (hKw : ((sr2lagOffOF lay + sr2lagOFoff lay β + 2 ^ ((lay.ty β).ap + (lay.ty β).tp) *
      (1 + (lay.ty β).nO) + 2 ^ ((lay.ty β).ap + (lay.ty β).tp) : ℕ) : ℤ) + lim.space ≤ lim.word)
    (haaw : ((2 * (a (lay.blkTy β)).natAbs : ℕ) : ℤ) + lim.space ≤ lim.word)
    (hWE : sr2lakqnPR (lay.ty β) * ∏ k ∈ range (sr2lakqnNC (lay.ty β)),
      sr2lakqnEW (sr2lakqnWsE (sr2lakqnWPOf lay (sr2lagTbOf lay c) pre β)) k ≤ WE)
    (hWEw : (WE : ℤ) + lim.space ≤ lim.word)
    (hWC : ∀ y, sr2lakqdCv F (sr2lakqbLaw lay (sr2lagTbOf lay c) pre β)
      (fun s => (((a (lay.blkTy β)).natAbs * sr2lakqnSpan (lay.ty β) : ℕ) +
        (-a (lay.blkTy β)) * s).toNat) LEN (sr2lakqnSpan (lay.ty β) + 1) y ≤ WC)
    (hWCw : (WC : ℤ) + lim.space ≤ lim.word)
    (hPRw : (sr2lakqnPR (lay.ty β) : ℤ) ≤ lim.word) (hd : d + 8 < lim.depth) :
    Meets lim P p d [(CT : ℤ), (LAY : ℤ), (β : ℤ), (G : ℤ), (FR : ℤ), (pre.length : ℤ),
        (PWA : ℤ), (POW : ℤ), 0, (WS : ℤ), (LAW : ℤ), (OLD : ℤ), (LEN : ℤ), (NEW : ℤ),
        ((sr2lagOffFF lay + (sr2lagTbOf lay c).lsR * sr2lagFFW lay : ℕ) : ℤ),
        ((sr2lagOffFF lay + (sr2lagTbOf lay c).lsD * sr2lagFFW lay : ℕ) : ℤ),
        (sr2lakqnB (decide ((sr2lagTbOf lay c).lsD = (sr2lagTbOf lay c).lsR)) : ℤ)] μ
      (sr2lakqnBcLT (sr2lakqnWPOf lay (sr2lagTbOf lay c) pre β) (sr2lagRad lay)
        (sr2lakqnPR (lay.ty β)) (sr2lakqnNC (lay.ty β)) (sr2lakqnSpan (lay.ty β)) LEN
        ((a (lay.blkTy β)).natAbs * sr2lakqnSpan (lay.ty β)))
      fun _ μ' =>
        (∀ y < LEN + 2 * ((a (lay.blkTy β)).natAbs * sr2lakqnSpan (lay.ty β)), μ' (NEW + y) =
          (sr2lakqdCv F (sr2lakqbLaw lay (sr2lagTbOf lay c) pre β)
            (fun s => (((a (lay.blkTy β)).natAbs * sr2lakqnSpan (lay.ty β) : ℕ) +
              (-a (lay.blkTy β)) * s).toNat) LEN (sr2lakqnSpan (lay.ty β) + 1) y : ℤ)) ∧
        ∀ x, (x < WS ∨ (LAW + sr2lakqnSpan (lay.ty β) + 1 ≤ x ∧ x < NEW) ∨
          NEW + LEN + 2 * ((a (lay.blkTy β)).natAbs * sr2lakqnSpan (lay.ty β)) ≤ x) →
          μ' x = μ x := by
  have hsw := hstd.space_le
  have hlen := sr2lakqn_rsC_len lay
  have hLl := sr2lakqk_lay_len lay
  have hCl := sr2lakqn_ct_length nb tys a
  obtain ⟨hoA, hoT, -⟩ := sr2lakqn_bcl_arith lay hβ
  have hCO : 18 * nb ≤ sr2lakqnCO nb tys nb := Nat.le_add_right _ _
  have hty : lay.ty β = tys (lay.blkTy β) := by rw [← htys]; rfl
  have hNC := sr2lakqn_nC_pos (lay.ty β)
  obtain ⟨hX1, -, -⟩ := sr2lakqn_wsW_ge (sr2lakqnWPOf lay (sr2lagTbOf lay c) pre β)
    (sr2lagRad lay) (lay.off (·.nF) β * lay.dX) (sr2lagOffP lay + lay.off (·.rho) β * lay.dIn)
  obtain ⟨hL1, hL2, hL3, hL4, hL5, hL6, hL7, -, -, -, hL15, hL17⟩ := sr2lakqn_hdr_facts hLAY
  obtain ⟨hB0, -, -, -, hB5, hB8, -, hB17⟩ := sr2lakqn_blk_facts hLAY hβ
  obtain ⟨-, hT1, -, hT3, hT4, hT5, -, -, -, -, -, -, -, hT13, hT14, hT15, hT16, -⟩ :=
    sr2lakqn_row_facts hCT hg hty
  obtain ⟨mAR, mAD, mTR, mTD, -, -, -⟩ := sr2lakqn_bcl_dig lay pre c hβ hG
  obtain ⟨kR, kD, kB⟩ := sr2lakqn_bcl_key lay pre c hβ
  have b1 : ∀ (b : Bool), (if b then 1 else 0 : ℕ) ≤ 1 := fun b => by split_ifs <;> omega
  -- the memory after the keys
  set ν := sr2lakqnArr (sr2lakqnK3 (sr2lagOffOF lay + sr2lagOFoff lay β + sr2lakqnKap (sr2lakqnWPOf lay (sr2lagTbOf lay c) pre β).apR (sr2lakqnWPOf lay (sr2lagTbOf lay c) pre β).tpR (lay.ty β).ap (lay.ty β).tp * (1 + (lay.ty β).nO))
    (sr2lagOffOF lay + sr2lagOFoff lay β + sr2lakqnKap (sr2lakqnWPOf lay (sr2lagTbOf lay c) pre β).apD (sr2lakqnWPOf lay (sr2lagTbOf lay c) pre β).tpD (lay.ty β).ap (lay.ty β).tp * (1 + (lay.ty β).nO))
    (if sr2lakqnKap (sr2lakqnWPOf lay (sr2lagTbOf lay c) pre β).apR (sr2lakqnWPOf lay (sr2lagTbOf lay c) pre β).tpR (lay.ty β).ap (lay.ty β).tp = sr2lakqnKap (sr2lakqnWPOf lay (sr2lagTbOf lay c) pre β).apD (sr2lakqnWPOf lay (sr2lagTbOf lay c) pre β).tpD (lay.ty β).ap (lay.ty β).tp then 1 else 0)) WS 3 μ with hν
  have hνl : ∀ x < WS, ν x = μ x := fun x hx => sr2lakqn_arr_out _ _ _ _ _ (Or.inl hx)
  have hνh : ∀ x, WS + 3 ≤ x → ν x = μ x := fun x hx => sr2lakqn_arr_out _ _ _ _ _ (Or.inr hx)
  have hE := sr2lakqnBcLE_meets (d := d + 2) (POW := POW) hbe hblk hws henum hconv hfr hcst hfl hdl
    hjl hform hdiv hstd lay nb tys a pre c β (μ := μ) (ν := ν) (WE := WE) (WC := WC) hβ hg hty hJT
    (fun i hi => by
      rw [hνl (LAY + i) (by have := hi; clear * - this hLw; omega)]
      exact hLAY i hi)
    (fun i hi => by
      rw [hνl (CT + i) (by have := hi; simp only [List.length_map] at this; clear * - this hCw; omega)]
      exact hCT i hi)
    (fun k hk => by rw [hνl (G + k) (by clear * - hk hGP hPOWw; omega)]; exact hG k hk)
    (fun i hi => by rw [hνl (PWA + i) (by clear * - hi hPWw; omega)]; exact hPW i hi)
    (fun i hi => by rw [hνl (FR + i) (by clear * - hi hFRw; omega)]; exact hFR i hi) hlt F
    (fun x hx => by rw [hνh (OLD + x) (by clear * - hWS hLAW hNC; omega)]; exact hF x hx)
    (by
      rw [hν]
      have := sr2lakqn_arr_in (sr2lakqnK3 (sr2lagOffOF lay + sr2lagOFoff lay β + sr2lakqnKap (sr2lakqnWPOf lay (sr2lagTbOf lay c) pre β).apR (sr2lakqnWPOf lay (sr2lagTbOf lay c) pre β).tpR (lay.ty β).ap (lay.ty β).tp * (1 + (lay.ty β).nO))
        (sr2lagOffOF lay + sr2lagOFoff lay β + sr2lakqnKap (sr2lakqnWPOf lay (sr2lagTbOf lay c) pre β).apD (sr2lakqnWPOf lay (sr2lagTbOf lay c) pre β).tpD (lay.ty β).ap (lay.ty β).tp * (1 + (lay.ty β).nO))
        (if sr2lakqnKap (sr2lakqnWPOf lay (sr2lagTbOf lay c) pre β).apR (sr2lakqnWPOf lay (sr2lagTbOf lay c) pre β).tpR (lay.ty β).ap (lay.ty β).tp = sr2lakqnKap (sr2lakqnWPOf lay (sr2lagTbOf lay c) pre β).apD (sr2lakqnWPOf lay (sr2lagTbOf lay c) pre β).tpD (lay.ty β).ap (lay.ty β).tp then 1 else 0)) WS 3 μ 0 (by norm_num)
      rw [Nat.add_zero] at this; rw [this, kR]; rfl)
    (by
      rw [hν, sr2lakqn_arr_in _ WS 3 μ 1 (by norm_num), kD]; rfl)
    (by
      rw [hν, sr2lakqn_arr_in _ WS 3 μ 2 (by norm_num), kB]; rfl)
    (fun x hx => by rcases hx with hx | hx; exacts [hνl x hx, hνh x hx])
    hLw hCw (by clear * - hGP hPOWw; omega) hPWw hFRw hWS hLAW hOLD hsp hwW haaw hWE hWEw hWC hWCw
    hPRw (by omega)
  have hB := sr2lakqnBcB_meets (d := d + 1) hbb hkey hdot hdiv hstd (μ := μ)
    (RB := (LAY + 28 + 18 * β)) (TR := (CT + 18 * lay.blkTy β)) (PSR := lay.dZ + lay.dX + lay.RT + lay.TP) (DEL := (lay.RT + lay.TP + lay.RL + lay.SP + lay.AP))
    (APRA := (G + (lay.dZ + lay.dX + lay.RT + lay.TP) + lay.RL + lay.SP + lay.off (·.ap) β)) (TPRA := (G + lay.dZ + lay.dX + lay.RT + lay.off (·.tp) β)) (SPRA := (G + (lay.dZ + lay.dX + lay.RT + lay.TP) + lay.RL)) (R := sr2lagRad lay)
    (fF := Nat.factorial (lay.ty β).nF) (fO := Nat.factorial (lay.ty β).nO) (ap := (lay.ty β).ap) (tp := (lay.ty β).tp)
    (OW := 1 + (lay.ty β).nO) (aa := (a (lay.blkTy β)).natAbs) (ng := if a (lay.blkTy β) < 0 then 1 else 0)
    (OffOF := sr2lagOffOF lay) (OFoff := sr2lagOFoff lay β)
    (sr2lakqnWPOf lay (sr2lagTbOf lay c) pre β).apR (sr2lakqnWPOf lay (sr2lagTbOf lay c) pre β).tpR (sr2lakqnWPOf lay (sr2lagTbOf lay c) pre β).apD (sr2lakqnWPOf lay (sr2lagTbOf lay c) pre β).tpD
    hL15 hL17 hB17 hT1 hT3 hT4 hT5 hT13 hT14 hT15 hT16
    (by clear * - hLw hLl; omega) (by clear * - hLw hLl hβ; omega)
    (by clear * - hCw hCl hCO hg; omega)
    (Nat.factorial_pos _) (Nat.factorial_pos _) (by split_ifs <;> omega)
    mAR mTR mAD mTD (fun _ => b1 _) (fun _ => b1 _) (fun _ => b1 _) (fun _ => b1 _)
    (fun i hi => hPOW i (by clear * - hi hNP; omega))
    (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      right
      rcases hx with rfl | rfl | rfl | rfl <;> (clear * - hGP hPOWw hNP hlen hoA hoT; omega))
    (Or.inr (by clear * - hPOWw hNP; omega))
    (by clear * - hGP hPOWw hNP hlen hoA hWS hLAW hOLD hsp; omega)
    (by clear * - hGP hPOWw hNP hlen hoT hWS hLAW hOLD hsp; omega)
    (by clear * - hPOWw hNP hWS hLAW hOLD hsp; omega)
    (by clear * - hWS hLAW hOLD hsp hNC; omega) hKw
    (by
      have h0 : (0 : ℤ) ≤ (lim.space : ℤ) := Int.natCast_nonneg _
      have : sr2lagRad lay + Nat.factorial (lay.ty β).nF + Nat.factorial (lay.ty β).nO + 273 ≤
          sr2lakqnWsW (sr2lakqnWPOf lay (sr2lagTbOf lay c) pre β) (sr2lagRad lay) (lay.off (·.nF) β * lay.dX)
            (sr2lagOffP lay + lay.off (·.rho) β * lay.dIn) := by
        clear * - hX1; dsimp only [sr2lakqnWPOf] at hX1 ⊢; omega
      have h2 := Int.ofNat_le.2 this
      linarith)
    haaw (by omega) hE
  refine (sr2lakqnBcA_meets hp hstd (RB := (LAY + 28 + 18 * β)) (TR := (CT + 18 * lay.blkTy β)) (g := (lay.blkTy β))
    (dX := lay.dX) (dZ := lay.dZ) (AP := lay.AP) (SP := lay.SP) (RL := lay.RL) (TP := lay.TP)
    (RT := lay.RT) (offap := lay.off (·.ap) β) (offtp := lay.off (·.tp) β)
    rfl rfl rfl rfl rfl rfl hL1 hL2 hL3 hL4 hL5 hL6 hL7 hB0 hB5 hB8
    (by clear * - hLw hLl hβ hWS hLAW hOLD hsp; omega)
    (by clear * - hCw hCl hCO hg hWS hLAW hOLD hsp; omega)
    (by clear * - hGP hPOWw hlen hoA hWS hLAW hOLD hsp; omega)
    (by clear * - hGP hPOWw hlen hoT hWS hLAW hOLD hsp; omega) (by omega) hB).mono le_rfl ?_
  rintro r μ' ⟨rfl, r1, -, r2, -, hP⟩
  exact hP

end L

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
# W16(a) affine kind RAM, class tests: the block loop of one code (`ModSr2LayAffineKindRamQNBl`)

Prefix `sr2lakqn` (E4c/E4d). `sr2lakqnBlBody iBc` runs the per-block caller `iBc` for
`β = 0, …, nB − 1` on fresh DP areas: block `β` reads `OLD_β = DP + Off β` (length `Len β`) and
writes `NEW_β = OLD_{β+1} = OLD_β + Len β` (length `Len (β+1) = Len β + 2 Sh β`, with
`Sh β = M(CT + 18 M(LAY + 28 + 18 β) + 17)`, the shift field of the type row). It returns the
address `DP + Off nB` of the last area. The contract **`sr2lakqnBl_meets`** is generic in the
per-block step (any procedure that maps area `β` with values `D β` to area `β+1` with values
`D (β+1)` and keeps the memory below `WS`).

Args: `0 CT, 1 LAY, 2 G, 3 FR, 4 LP, 5 PWA, 6 POW, 7 WS, 8 LAW, 9 (unused), 10 FFR, 11 FFD,
12 BF, 13 nB, 14 (0: counter), 15 DP (OLD), 16 (1: LEN), 17 (0: sink)`.
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

set_option linter.unusedSimpArgs false

/-- The length of DP area `j`: `1 + Σ_{i<j} 2 Sh i`. -/
def sr2lakqnLenB (Sh : ℕ → ℕ) (j : ℕ) : ℕ := 1 + ∑ i ∈ range j, 2 * Sh i

/-- The offset of DP area `j`: `Σ_{i<j} Len i`. -/
def sr2lakqnOffB (Sh : ℕ → ℕ) (j : ℕ) : ℕ := ∑ i ∈ range j, sr2lakqnLenB Sh i

theorem sr2lakqn_lenB_succ (Sh : ℕ → ℕ) (j : ℕ) :
    sr2lakqnLenB Sh (j + 1) = sr2lakqnLenB Sh j + 2 * Sh j := by
  unfold sr2lakqnLenB; rw [sum_range_succ]; ring

theorem sr2lakqn_offB_succ (Sh : ℕ → ℕ) (j : ℕ) :
    sr2lakqnOffB Sh (j + 1) = sr2lakqnOffB Sh j + sr2lakqnLenB Sh j := by
  unfold sr2lakqnOffB; rw [sum_range_succ]

theorem sr2lakqn_offB_mono (Sh : ℕ → ℕ) {i j : ℕ} (h : i ≤ j) :
    sr2lakqnOffB Sh i + sr2lakqnLenB Sh i ≤ sr2lakqnOffB Sh j + sr2lakqnLenB Sh j := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => rw [sr2lakqn_offB_succ, sr2lakqn_lenB_succ]; omega


/-! ## The DP link -/

theorem sr2lakqn_X_le (lay : Sr2lakLay) (a : ℕ → ℤ) (β : ℕ) {σ : ℕ}
    (hσ : σ ≤ sr2lakqdSp lay β) : sr2lakqdX lay a β σ ≤ 2 * sr2lakqdSh lay a β := by
  unfold sr2lakqdX sr2lakqdSh
  rw [Int.toNat_le]
  have h1 : -(|a β| * (σ : ℤ)) ≤ a β * σ := by
    rw [← neg_mul]; exact mul_le_mul_of_nonneg_right (neg_abs_le _) (Int.natCast_nonneg _)
  have h2 : |a β| * (σ : ℤ) ≤ |a β| * (sr2lakqdSp lay β : ℤ) :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast hσ) (abs_nonneg _)
  push_cast
  linarith

theorem sr2lakqn_LB_zero (lay : Sr2lakLay) (a : ℕ → ℤ) (lawB : ℕ → ℕ → ℕ) (j t : ℕ)
    (ht : 2 * sr2lakqdSh lay a j < t) : sr2lakqdLB lay a lawB j t = 0 := by
  unfold sr2lakqdLB
  refine sum_eq_zero fun σ hσ => ?_
  have := sr2lakqn_X_le lay a j (Nat.lt_succ_iff.1 (mem_range.1 hσ))
  rw [if_neg (by omega)]

/-- **One DP step** with the block law `lawB β`: the convolution of the area of length
`Len β` is `Law_{β+1}`. -/
theorem sr2lakqn_dp_step (lay : Sr2lakLay) (a : ℕ → ℤ) (lawB : ℕ → ℕ → ℕ) (β y : ℕ) :
    sr2lakqdCv (sr2lakqdLaw (sr2lakqdLB lay a lawB) β) (lawB β)
        (fun s => (((sr2lakqdSh lay a β : ℕ) : ℤ) + (-a β) * s).toNat)
        (sr2lakqnLenB (sr2lakqdSh lay a) β) (sr2lakqdSp lay β + 1) y =
      sr2lakqdLaw (sr2lakqdLB lay a lawB) (β + 1) y := by
  have hX : (fun s : ℕ => (((sr2lakqdSh lay a β : ℕ) : ℤ) + (-a β) * s).toNat) =
      sr2lakqdX lay a β := by
    funext s; unfold sr2lakqdX; congr 1; ring
  rw [hX]
  refine (sr2lakqd_law_succ_cv _ β _ _ _ _ (fun t => rfl) (fun x hx => ?_) y).symm
  refine sr2lakqd_law_zero _ (fun i => 2 * sr2lakqdSh lay a i)
    (fun j t ht => sr2lakqn_LB_zero lay a lawB j t ht) β x ?_
  unfold sr2lakqnLenB at hx; omega

/-- **The block loop of one code.** -/
def sr2lakqnBlBody (iBc : ℕ) : Stmt :=
  Stmt.for 14 (v 13) (
    .call iBc [v 0, v 1, v 14, v 2, v 3, v 4, v 5, v 6, k 0, v 7, v 8, v 15, v 16, v 15 +' v 16,
      v 10, v 11, v 12] 17 ;;
    .set 15 (v 15 +' v 16) ;;
    .set 16 (v 16 +' k 2 *' M (v 0 +' k 18 *' M (v 1 +' k 28 +' k 18 *' v 14) +' k 17))) ;;
  .set 0 (v 15)

/-- The time of the block loop, for a per-block bound `BT`. -/
def sr2lakqnBlT (nB BT : ℕ) : ℕ := nB * (BT + 250) + 100

section L

variable {lim : Limits} {P : Program} {p iBc d : ℕ}

set_option maxHeartbeats 16000000 in
theorem sr2lakqnBl_meets (hp : P[p]? = some (sr2lakqnBlBody iBc)) (hstd : Std lim)
    {μ : ℕ → ℤ} {CT LAY G FR LP PWA POW WS LAW DP FFR FFD BF nB BT : ℕ} (gB Sh : ℕ → ℕ)
    (D : ℕ → ℕ → ℕ)
    (hgB : ∀ β < nB, μ (LAY + 28 + 18 * β) = gB β)
    (hSh : ∀ β < nB, μ (CT + 18 * gB β + 17) = Sh β)
    (hgW : ∀ β < nB, LAY + 28 + 18 * β < WS) (hShW : ∀ β < nB, CT + 18 * gB β + 17 < WS)
    (hD0 : ∀ x < sr2lakqnLenB Sh 0, μ (DP + x) = D 0 x)
    (hsp : DP + sr2lakqnOffB Sh nB + sr2lakqnLenB Sh nB ≤ lim.space)
    (hWS : WS ≤ DP)
    (hstep : ∀ β < nB, ∀ μ' : ℕ → ℤ, (∀ x < WS, μ' x = μ x) →
      (∀ x < sr2lakqnLenB Sh β, μ' (DP + sr2lakqnOffB Sh β + x) = D β x) →
      Meets lim P iBc (d + 1) [(CT : ℤ), (LAY : ℤ), (β : ℤ), (G : ℤ), (FR : ℤ), (LP : ℤ),
          (PWA : ℤ), (POW : ℤ), 0, (WS : ℤ), (LAW : ℤ),
          ((DP + sr2lakqnOffB Sh β : ℕ) : ℤ), ((sr2lakqnLenB Sh β : ℕ) : ℤ),
          ((DP + sr2lakqnOffB Sh β : ℕ) : ℤ) + ((sr2lakqnLenB Sh β : ℕ) : ℤ),
          (FFR : ℤ), (FFD : ℤ), (BF : ℤ)] μ' BT
        fun _ μ'' => (∀ x < WS, μ'' x = μ' x) ∧
          ∀ y < sr2lakqnLenB Sh (β + 1),
            μ'' (DP + sr2lakqnOffB Sh β + sr2lakqnLenB Sh β + y) = D (β + 1) y)
    (hd : d + 1 < lim.depth) :
    Meets lim P p d [(CT : ℤ), (LAY : ℤ), (G : ℤ), (FR : ℤ), (LP : ℤ), (PWA : ℤ), (POW : ℤ),
        (WS : ℤ), (LAW : ℤ), 0, (FFR : ℤ), (FFD : ℤ), (BF : ℤ), (nB : ℤ), 0, (DP : ℤ), 1, 0] μ
      (sr2lakqnBlT nB BT) fun r μ' => r = ((DP + sr2lakqnOffB Sh nB : ℕ) : ℤ) ∧
        (∀ x < WS, μ' x = μ x) ∧
        ∀ y < sr2lakqnLenB Sh nB, μ' (DP + sr2lakqnOffB Sh nB + y) = D nB y := by
  refine Meets.of_body hp ?_
  unfold sr2lakqnBlBody sr2lakqnBlT
  have hsw := hstd.space_le
  have hc100 := hstd.const_le
  have hmono : ∀ j ≤ nB, DP + sr2lakqnOffB Sh j + sr2lakqnLenB Sh j ≤ lim.space := fun j hj => by
    have := sr2lakqn_offB_mono Sh hj; omega
  have hnB : nB ≤ lim.space := by
    have h1 : ∀ j, j ≤ sr2lakqnOffB Sh j := fun j => by
      induction j with
      | zero => exact Nat.zero_le _
      | succ j ih => rw [sr2lakqn_offB_succ]; unfold sr2lakqnLenB at *; omega
    have := h1 nB; omega
  set Lf : ℕ → ℤ → List ℤ := fun j s => [(CT : ℤ), (LAY : ℤ), (G : ℤ), (FR : ℤ), (LP : ℤ),
    (PWA : ℤ), (POW : ℤ), (WS : ℤ), (LAW : ℤ), 0, (FFR : ℤ), (FFD : ℤ), (BF : ℤ), (nB : ℤ),
    (j : ℤ), ((DP + sr2lakqnOffB Sh j : ℕ) : ℤ), ((sr2lakqnLenB Sh j : ℕ) : ℤ), s] with hLf
  set Inv : ℕ → (ℕ → ℤ) → Prop := fun j μ' => (∀ x < WS, μ' x = μ x) ∧
    ∀ x < sr2lakqnLenB Sh j, μ' (DP + sr2lakqnOffB Sh j + x) = D j x with hInv
  refine Ends.next _ (Ends.for (fun j σ => ∃ s μ', σ = ⟨frame (Lf j s), μ'⟩ ∧ Inv j μ') nB
    (BT + 240) ?_ ?_ ?_ ?_ (by omega) le_rfl) ?_
  · -- start
    refine ⟨0, μ, ?_, fun x _ => rfl, fun x hx => by
      rw [show sr2lakqnOffB Sh 0 = 0 from rfl, Nat.add_zero]; exact hD0 x hx⟩
    simp only [State.mk.injEq, and_true, hLf]
    funext i
    simp only [Function.update_apply, frame]
    rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;>
      simp [sr2lakqnOffB, sr2lakqnLenB]
  · -- one round
    rintro j σ hj - ⟨s, μ', rfl, hlow, hD⟩
    have hm := hstep j hj μ' hlow hD
    have hj1 := hmono (j + 1) hj
    have hj0 := hmono j hj.le
    rw [sr2lakqn_offB_succ, sr2lakqn_lenB_succ] at hj1
    refine Ends.callToThen hm ?_ ?_ (by omega) ?_
    · rintro r μ'' ⟨hlow', hD'⟩
      have e1 : μ'' (LAY + 28 + 18 * j) = gB j := by
        rw [hlow' _ (hgW j hj), hlow _ (hgW j hj), hgB j hj]
      have e2 : μ'' (CT + 18 * gB j + 17) = Sh j := by
        rw [hlow' _ (hShW j hj), hlow _ (hShW j hj), hSh j hj]
      have e1' : μ'' ((LAY : ℤ) + 28 + 18 * (j : ℤ)).toNat = gB j := by
        rw [show ((LAY : ℤ) + 28 + 18 * (j : ℤ)).toNat = LAY + 28 + 18 * j by omega, e1]
      have e2' : μ'' ((CT : ℤ) + 18 * ((gB j : ℕ) : ℤ) + 17).toNat = Sh j := by
        rw [show ((CT : ℤ) + 18 * ((gB j : ℕ) : ℤ) + 17).toNat = CT + 18 * gB j + 17 by omega, e2]
      have hgs := hgW j hj
      have hss := hShW j hj
      have hL1 := sr2lakqn_lenB_succ Sh j
      have hO1 := sr2lakqn_offB_succ Sh j
      refine Ends.setToThen ((DP + sr2lakqnOffB Sh (j + 1) : ℕ) : ℤ) ?_ ?_ ?_
      · refine Ends.setTo ((sr2lakqnLenB Sh (j + 1) : ℕ) : ℤ) ?_ ?_ ?_
        · refine ⟨by simp [frame, setLocal, hLf], r, μ'', ?_, fun x hx => (hlow' x hx).trans (hlow x hx),
            fun x hx => ?_⟩
          · simp only [State.mk.injEq, and_true]
            rw [update_frame_setLocal]
            (try congr 1); (try simp [setLocal, hLf])
          · rw [hO1, ← Nat.add_assoc]; exact hD' x hx
        · simp [Limits.Addr, abs_le, frame, setLocal, hLf, e1', e2', hL1] <;> omega
        · simp [Expr.cost] <;> omega
      · simp [Limits.Addr, abs_le, frame, setLocal, hLf, hO1] <;> omega
      · simp [Expr.cost] <;> omega
    · refine ⟨?_, ?_⟩
      · intro e he
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl <;> simp [Expr.Safe, frame, hLf, abs_le] <;> omega
      · simp [Expr.val, frame, hLf]
    · simp [Expr.cost]; omega
  · -- done
    rintro σ - ⟨s, μ', rfl, hlow, hD⟩
    refine Ends.setTo ((DP + sr2lakqnOffB Sh nB : ℕ) : ℤ) ?_ ?_ ?_
    · simp only [frame, setLocal, hLf]
      exact ⟨by simp, hlow, hD⟩
    · simp [Limits.Addr, abs_le, frame, hLf]
    · have : nB * (1 + (BT + 240) + 7) + 2 * nB = nB * (BT + 250) := by ring
      simp [Expr.cost]; omega
  · -- bound
    rintro j σ - - ⟨s, μ', rfl, -⟩
    simp [frame, hLf]
  · have : nB * (1 + (BT + 240) + 7) + 2 * nB = nB * (BT + 250) := by ring
    simp [Expr.cost]; omega

end L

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
# W16(a) affine kind RAM, class tests: affine fills and block sums (`ModSr2LayAffineKindRamQNAff`)

* `sr2lakqnAffBody`, args `[OUT, n, s, r, q]`: writes `OUT[i] = it i` for `i < n`, where
  `it 0 = s`, `it (i+1) = r · it i + q` (`sr2lakqnIt`), and returns `it n`
  (**`sr2lakqnAff_meets`**). Constant fills (`r = 1, q = 0`), arithmetic progressions
  (`r = 1, q = 1`) and geometric ones (`q = 0`).
* `sr2lakqnEsBody`, args `[LAY, X, Y, nB]`: returns `Σ_{β<nB} M(X + Y·M(LAY + 28 + 18β))`
  (**`sr2lakqnEs_meets`**), a sum of a type-table column over the blocks.
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

set_option linter.unusedSimpArgs false

/-- The affine iteration `it 0 = s`, `it (i+1) = r · it i + q`. -/
def sr2lakqnIt (r q s : ℕ) : ℕ → ℕ
  | 0 => s
  | i + 1 => r * sr2lakqnIt r q s i + q

/-- Args `[OUT, n, s, r, q]`; local `5 i`; the current value in local `2`. -/
def sr2lakqnAffBody : Stmt :=
  Stmt.for 5 (v 1) (.store (v 0 +' v 5) (v 2) ;; .set 2 (v 3 *' v 2 +' v 4)) ;; .set 0 (v 2)

/-- Time of the fill. -/
def sr2lakqnAffT (n : ℕ) : ℕ := 30 * n + 20

section Aff

variable {lim : Limits} {P : Program} {p d : ℕ}

set_option maxHeartbeats 4000000 in
/-- **The affine fill meets** its contract. -/
theorem sr2lakqnAff_meets (hp : P[p]? = some sr2lakqnAffBody) (hstd : Std lim) {μ : ℕ → ℤ}
    {OUT n s r q : ℕ} (hsp : OUT + n ≤ lim.space)
    (hw : ∀ j ≤ n, ((sr2lakqnIt r q s j : ℕ) : ℤ) ≤ lim.word)
    (hr : (r : ℤ) ≤ lim.word) (hq : (q : ℤ) ≤ lim.word) :
    Meets lim P p d [(OUT : ℤ), (n : ℤ), (s : ℤ), (r : ℤ), (q : ℤ)] μ (sr2lakqnAffT n)
      fun res μ' => res = ((sr2lakqnIt r q s n : ℕ) : ℤ) ∧
        μ' = sr2lakqnArr (sr2lakqnIt r q s) OUT n μ := by
  refine Meets.of_body hp ?_
  unfold sr2lakqnAffBody sr2lakqnAffT
  have hsw := hstd.space_le
  have hnW : (n : ℤ) ≤ lim.word := by
    have : (n : ℤ) ≤ lim.space := by exact_mod_cast (show n ≤ lim.space by omega)
    omega
  set Lf : ℕ → List ℤ := fun j => [(OUT : ℤ), (n : ℤ), ((sr2lakqnIt r q s j : ℕ) : ℤ), (r : ℤ),
    (q : ℤ), (j : ℤ)] with hLf
  refine Ends.next (n * 30 + 6) (Ends.for (fun j σ =>
      σ = ⟨frame (Lf j), sr2lakqnArr (sr2lakqnIt r q s) OUT j μ⟩) n 18 ?st ?rd ?dn ?bd hnW
      (by simp only [Expr.cost]; omega)) (by omega)
  case st =>
    simp only [State.mk.injEq, sr2lakqn_arr_zero, and_true, hLf]
    funext i
    simp only [frame, Function.update_apply]
    rcases i with _ | _ | _ | _ | _ | _ | i <;> simp [sr2lakqnIt]
  case bd => rintro j σ - - rfl; simp [hLf]
  case dn =>
    rintro σ - rfl
    have := hw n le_rfl
    exact Ends.setLast ⟨by simp [hLf], rfl⟩ (by light_side [hLf])
      (by simp only [Expr.cost]; omega)
  case rd =>
    rintro j σ hj - rfl
    have h1 := hw j hj.le
    have h2 := hw (j + 1) hj
    simp only [sr2lakqnIt] at h2
    have h0 : (0 : ℤ) ≤ (r : ℤ) * ((sr2lakqnIt r q s j : ℕ) : ℤ) := by positivity
    have h3 : (r : ℤ) * ((sr2lakqnIt r q s j : ℕ) : ℤ) + q ≤ lim.word := by exact_mod_cast h2
    have a1 : ((OUT : ℤ) + (j : ℤ)).toNat = OUT + j := by omega
    light_store (OUT + j) ((sr2lakqnIt r q s j : ℕ) : ℤ) using a1, hLf
    light_set (((r * sr2lakqnIt r q s j + q : ℕ) : ℕ) : ℤ) using hLf
    refine ⟨by simp [hLf], ?_⟩
    simp only [State.mk.injEq]
    constructor
    · funext i
      simp only [frame, Function.update_apply, hLf, setLocal]
      rcases i with _ | _ | _ | _ | _ | _ | i <;> simp [sr2lakqnIt]
    · have := sr2lakqn_arr_succ (sr2lakqnIt r q s) OUT j μ
      exact this

end Aff

/-! ## Block sums -/

/-- Args `[LAY, X, Y, nB]`; locals `4 acc, 5 β`. -/
def sr2lakqnEsBody : Stmt :=
  .set 4 (k 0) ;;
  Stmt.for 5 (v 3) (.set 4 (v 4 +' M (v 1 +' v 2 *' M (v 0 +' k 28 +' k 18 *' v 5)))) ;;
  .set 0 (v 4)

/-- Time of the block sum. -/
def sr2lakqnEsT (n : ℕ) : ℕ := 40 * n + 20

section Es

variable {lim : Limits} {P : Program} {p d : ℕ}

set_option maxHeartbeats 4000000 in
/-- **The block sum meets** its contract. -/
theorem sr2lakqnEs_meets (hp : P[p]? = some sr2lakqnEsBody) (hstd : Std lim) {μ : ℕ → ℤ}
    {LAY X Y nB W : ℕ} (gB h : ℕ → ℕ)
    (hgB : ∀ β < nB, μ (LAY + 28 + 18 * β) = gB β) (hh : ∀ β < nB, μ (X + Y * gB β) = h β)
    (hs1 : LAY + 28 + 18 * nB ≤ lim.space) (hs2 : ∀ β < nB, X + Y * gB β < lim.space)
    (hW : ∑ β ∈ range nB, h β ≤ W) (hWw : (W : ℤ) + lim.space ≤ lim.word) :
    Meets lim P p d [(LAY : ℤ), (X : ℤ), (Y : ℤ), (nB : ℤ)] μ (sr2lakqnEsT nB) fun r μ' =>
      r = ((∑ β ∈ range nB, h β : ℕ) : ℤ) ∧ μ' = μ := by
  refine Meets.of_body hp ?_
  unfold sr2lakqnEsBody sr2lakqnEsT
  have hsw := hstd.space_le
  have hpart : ∀ j ≤ nB, ∑ i ∈ range j, h i ≤ W := fun j hj =>
    le_trans (sum_le_sum_of_subset (range_subset_range.2 hj)) hW
  have hnW : (nB : ℤ) ≤ lim.word := by
    have : (nB : ℤ) ≤ lim.space := by exact_mod_cast (show nB ≤ lim.space by omega)
    omega
  refine Ends.setToThen 0 ?_ (by light_side) (by light_time)
  refine Ends.next (nB * 35 + 6) (Ends.for (fun j σ => σ = ⟨frame [(LAY : ℤ), (X : ℤ), (Y : ℤ),
      (nB : ℤ), ((∑ i ∈ range j, h i : ℕ) : ℤ), (j : ℤ)], μ⟩) nB 27 ?st ?rd ?dn ?bd hnW
      (by simp only [Expr.cost]; omega)) (by simp only [Expr.cost]; omega)
  case st =>
    simp only [State.mk.injEq, and_true]
    funext i
    simp only [frame, Function.update_apply, setLocal]
    rcases i with _ | _ | _ | _ | _ | _ | i <;> simp
  case bd => rintro j σ - - rfl; simp
  case dn =>
    rintro σ - rfl
    exact Ends.setLast ⟨by simp, rfl⟩ (by light_side) (by simp only [Expr.cost]; omega)
  case rd =>
    rintro j σ hj - rfl
    have h1 := hgB j hj
    have h2 := hh j hj
    have hs3 := hs2 j hj
    have hs1 := hpart (j + 1) hj
    rw [sum_range_succ] at hs1
    obtain ⟨S0, hS0⟩ : ∃ S0, ∑ i ∈ range j, h i = S0 := ⟨_, rfl⟩
    obtain ⟨g, hg⟩ : ∃ g, gB j = g := ⟨_, rfl⟩
    obtain ⟨hv, hhv⟩ : ∃ hv, h j = hv := ⟨_, rfl⟩
    rw [hS0, hhv] at hs1
    rw [hg] at h1 h2 hs3
    rw [hhv] at h2
    have hcW : (S0 : ℤ) + (hv : ℤ) ≤ W := by exact_mod_cast hs1
    have a1 : ((LAY : ℤ) + 28 + 18 * (j : ℤ)).toNat = LAY + 28 + 18 * j := by omega
    have a2 : ((X : ℤ) + (Y : ℤ) * (g : ℤ)).toNat = X + Y * g := by
      rw [show (X : ℤ) + (Y : ℤ) * (g : ℤ) = ((X + Y * g : ℕ) : ℤ) by push_cast; ring]; omega
    have hYg : (0 : ℤ) ≤ (Y : ℤ) * (g : ℤ) := by positivity
    have hYg2 : (Y : ℤ) * (g : ℤ) < lim.space := by
      have : ((X + Y * g : ℕ) : ℤ) < lim.space := by exact_mod_cast hs3
      push_cast at this; omega
    have hb : (18 : ℤ) * j + 28 + LAY < lim.space := by
      have : LAY + 28 + 18 * j < lim.space := by omega
      omega
    have hc := hstd.const_le
    refine Ends.setLast ⟨by simp, ?_⟩ ?_ (by simp only [Expr.cost]; omega)
    · simp only [State.mk.injEq, and_true]
      funext i
      simp only [frame, Function.update_apply, Expr.val, Op.eval, Nat.cast_ofNat, a1, h1, a2, h2]
      rcases i with _ | _ | _ | _ | _ | _ | i <;> simp [sum_range_succ, hS0, hhv, a1, h1, a2, h2]
    · simp only [Expr.Safe, Expr.val, Op.eval, frame, List.getD_cons_succ, List.getD_cons_zero,
        Limits.Addr, true_and, abs_le, Nat.cast_ofNat, a1, h1, a2, h2]
      have h0 : (0 : ℤ) ≤ (hv : ℤ) := by positivity
      constructorm* _ ∧ _ <;> first | trivial | omega

end Es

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
# W16(a) affine kind RAM, class tests: table math (`ModSr2LayAffineKindRamQNTabM`)

Run-length lists `sr2lakqnRLE`, their entries and
prefix products, the radices `RsC`/`RsS`/`RsT` as run-length lists, the iterates of `Aff`, and the
segment step `sr2lakqn_seg_step` (one `Aff` fill extends a table invariant).
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

/-- The run-length list. -/
def sr2lakqnRLE : List (ℕ × ℕ) → List ℕ
  | [] => []
  | (m, a) :: t => List.replicate m a ++ sr2lakqnRLE t

theorem sr2lakqn_rle_append : ∀ (l1 l2 : List (ℕ × ℕ)),
    sr2lakqnRLE (l1 ++ l2) = sr2lakqnRLE l1 ++ sr2lakqnRLE l2
  | [], _ => rfl
  | (m, a) :: t, l2 => by
    simp only [List.cons_append, sr2lakqnRLE, sr2lakqn_rle_append t l2, List.append_assoc]

theorem sr2lakqn_rle_getD (pre post : List (ℕ × ℕ)) (m a j d : ℕ) (hj : j < m) :
    (sr2lakqnRLE (pre ++ (m, a) :: post)).getD ((sr2lakqnRLE pre).length + j) d = a := by
  rw [sr2lakqn_rle_append, List.getD_append_right _ _ _ _ (by omega), Nat.add_sub_cancel_left]
  simp only [sr2lakqnRLE]
  rw [List.getD_append _ _ _ _ (by simpa using hj)]
  simp [List.getD_eq_getElem?_getD, hj]

theorem sr2lakqn_rle_pp (pre post : List (ℕ × ℕ)) (m a j : ℕ) (hj : j ≤ m) :
    ((sr2lakqnRLE (pre ++ (m, a) :: post)).take ((sr2lakqnRLE pre).length + j)).prod =
      (sr2lakqnRLE pre).prod * a ^ j := by
  rw [sr2lakqn_rle_append, List.take_append, List.take_of_length_le (by omega), List.prod_append,
    Nat.add_sub_cancel_left]
  simp only [sr2lakqnRLE]
  rw [List.take_append_of_le_length (by simpa using hj), List.take_replicate, List.prod_replicate,
    min_eq_left hj]

theorem sr2lakqn_rle_len (l : List (ℕ × ℕ)) :
    (sr2lakqnRLE l).length = (l.map Prod.fst).sum := by
  induction l with
  | nil => rfl
  | cons x t ih => obtain ⟨m, a⟩ := x; simp [sr2lakqnRLE, ih]

theorem sr2lakqn_rle_prod (l : List (ℕ × ℕ)) :
    (sr2lakqnRLE l).prod = (l.map fun x => x.2 ^ x.1).prod := by
  induction l with
  | nil => rfl
  | cons x t ih => obtain ⟨m, a⟩ := x; simp [sr2lakqnRLE, ih, List.prod_replicate]

section Lay

variable (lay : Sr2lakLay)

/-- The code radices as a run-length list. -/
def sr2lakqnRsCL : List (ℕ × ℕ) :=
  [(lay.dZ, 17), (lay.dX, 17), (lay.RT, 2), (lay.TP, 2), (lay.RL, 2), (lay.SP, 17), (lay.AP, 2),
    (lay.RT, 2), (lay.TP, 2), (lay.RL, 2), (lay.SP, 17), (lay.AP, 2)]

theorem sr2lakqn_rsC_rle : sr2lakqnRsC lay = sr2lakqnRLE (sr2lakqnRsCL lay) := by
  simp only [sr2lakqnRsC, sr2lakqnRsT, sr2lakqnRsS, sr2lakqnRsCL, sr2lakqnRLE, List.append_nil,
    List.append_assoc]

theorem sr2lakqn_rsS_rle :
    sr2lakqnRsS lay = sr2lakqnRLE [(lay.RL, 2), (lay.SP, 17), (lay.AP, 2)] := by
  simp [sr2lakqnRsS, sr2lakqnRLE]

theorem sr2lakqn_rsT_rle : sr2lakqnRsT lay = sr2lakqnRLE [(lay.RT, 2), (lay.TP, 2)] := by
  simp [sr2lakqnRsT, sr2lakqnRLE]

end Lay

/-! ## Aff iterates -/

theorem sr2lakqn_it_geo (r s : ℕ) : ∀ j, sr2lakqnIt r 0 s j = s * r ^ j
  | 0 => by simp [sr2lakqnIt]
  | j + 1 => by rw [sr2lakqnIt, sr2lakqn_it_geo r s j, pow_succ]; ring

theorem sr2lakqn_it_lin (s : ℕ) : ∀ j, sr2lakqnIt 1 1 s j = s + j
  | 0 => by simp [sr2lakqnIt]
  | j + 1 => by rw [sr2lakqnIt, sr2lakqn_it_lin s j]; ring

theorem sr2lakqn_it_const (s j : ℕ) : sr2lakqnIt 1 0 s j = s := by
  rw [sr2lakqn_it_geo]; simp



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

ram_light_side_override
ram_light_flat_override


/-!
# W16(a) affine kind RAM, class tests: table writers (`ModSr2LayAffineKindRamQNTopW`)

Prefix `sr2lakqnt`. `sr2lakqntRun_meets`: one `Aff` call extends a table invariant by a run.
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

section Run

variable {lim : Limits} {P : Program} {p d : ℕ}

/-- **One run** of an affine fill extends the table `t` from `S` to `S + n` entries. -/
theorem sr2lakqntRun_meets (hp : P[p]? = some sr2lakqnAffBody) (hstd : Std lim) {μ : ℕ → ℤ}
    {OUT S n s r q : ℕ} {t : ℕ → ℕ} (inv : ∀ i < S, μ (OUT + i) = (t i : ℤ))
    (ht : ∀ j < n, sr2lakqnIt r q s j = t (S + j)) (hsp : OUT + S + n ≤ lim.space)
    (hw : ∀ j ≤ n, ((sr2lakqnIt r q s j : ℕ) : ℤ) ≤ lim.word)
    (hr : (r : ℤ) ≤ lim.word) (hq : (q : ℤ) ≤ lim.word) :
    Meets lim P p d [((OUT + S : ℕ) : ℤ), (n : ℤ), (s : ℤ), (r : ℤ), (q : ℤ)] μ (sr2lakqnAffT n)
      fun res μ' => res = ((sr2lakqnIt r q s n : ℕ) : ℤ) ∧
        (∀ i < S + n, μ' (OUT + i) = (t i : ℤ)) ∧
        ∀ x, (x < OUT + S ∨ OUT + S + n ≤ x) → μ' x = μ x := by
  refine (sr2lakqnAff_meets (OUT := OUT + S) hp hstd hsp hw hr hq).mono le_rfl
    fun res μ' ⟨h1, h2⟩ => ⟨h1, ?_, ?_⟩
  · intro i hi
    subst h2
    by_cases hiS : i < S
    · rw [sr2lakqn_arr_out _ _ _ _ _ (Or.inl (by omega))]; exact inv i hiS
    · have := sr2lakqn_arr_in (sr2lakqnIt r q s) (OUT + S) n μ (i - S) (by omega)
      rw [show OUT + S + (i - S) = OUT + i by omega] at this
      rw [this, ht _ (by omega), show S + (i - S) = i by omega]
  · intro x hx
    subst h2
    exact sr2lakqn_arr_out _ _ _ _ _ (by omega)

end Run


/-! ## The radix table `RS` and the zero digits `G` -/

/-- Args `[LAY, RS, G]`; locals `3 dX, 4 dZ, 5 AP, 6 SP, 7 RL, 8 TP, 9 RT, 10 ptr, 11 ret, 12 nG`.
`aff` is the address of `sr2lakqnAffBody`. -/
def sr2lakqntRsBody (aff : ℕ) : Stmt :=
  .set 3 (M (v 0 +' k 1)) ;; .set 4 (M (v 0 +' k 2)) ;; .set 5 (M (v 0 +' k 3)) ;;
  .set 6 (M (v 0 +' k 4)) ;; .set 7 (M (v 0 +' k 5)) ;; .set 8 (M (v 0 +' k 6)) ;;
  .set 9 (M (v 0 +' k 7)) ;; .set 10 (v 1) ;;
  .call aff [v 10, v 4, k 17, k 1, k 0] 11 ;; .set 10 (v 10 +' v 4) ;;
  .call aff [v 10, v 3, k 17, k 1, k 0] 11 ;; .set 10 (v 10 +' v 3) ;;
  .call aff [v 10, v 9, k 2, k 1, k 0] 11 ;; .set 10 (v 10 +' v 9) ;;
  .call aff [v 10, v 8, k 2, k 1, k 0] 11 ;; .set 10 (v 10 +' v 8) ;;
  .call aff [v 10, v 7, k 2, k 1, k 0] 11 ;; .set 10 (v 10 +' v 7) ;;
  .call aff [v 10, v 6, k 17, k 1, k 0] 11 ;; .set 10 (v 10 +' v 6) ;;
  .call aff [v 10, v 5, k 2, k 1, k 0] 11 ;; .set 10 (v 10 +' v 5) ;;
  .call aff [v 10, v 9, k 2, k 1, k 0] 11 ;; .set 10 (v 10 +' v 9) ;;
  .call aff [v 10, v 8, k 2, k 1, k 0] 11 ;; .set 10 (v 10 +' v 8) ;;
  .call aff [v 10, v 7, k 2, k 1, k 0] 11 ;; .set 10 (v 10 +' v 7) ;;
  .call aff [v 10, v 6, k 17, k 1, k 0] 11 ;; .set 10 (v 10 +' v 6) ;;
  .call aff [v 10, v 5, k 2, k 1, k 0] 11 ;; .set 10 (v 10 +' v 5) ;;
  .set 12 (v 10 -' v 1) ;;
  .call aff [v 2, v 12, k 0, k 1, k 0] 11 ;; .set 0 (k 0)

/-- The time of the `RS`/`G` writer. -/
def sr2lakqntRsT (nG : ℕ) : ℕ := 60 * nG + 1000

theorem sr2lakqntRs_step (pre post : List (ℕ × ℕ)) (m a : ℕ) :
    ∀ j < m, sr2lakqnIt 1 0 a j =
      (sr2lakqnRLE (pre ++ (m, a) :: post)).getD ((sr2lakqnRLE pre).length + j) 1 := by
  intro j hj
  rw [sr2lakqn_it_const, sr2lakqn_rle_getD _ _ _ _ _ _ hj]


theorem sr2lakqntRs_ht (lay : Sr2lakLay) (pre post : List (ℕ × ℕ)) (m a S : ℕ)
    (hS : (sr2lakqnRLE pre).length = S) (hfull : sr2lakqnRsCL lay = pre ++ (m, a) :: post) :
    ∀ j < m, sr2lakqnIt 1 0 a j = (sr2lakqnRsC lay).getD (S + j) 1 := by
  intro j hj
  rw [← hS, sr2lakqn_rsC_rle, hfull]
  exact sr2lakqntRs_step pre post m a j hj

theorem sr2lakqntRs_len (lay : Sr2lakLay) :
    (sr2lakqnRsC lay).length = lay.dZ + lay.dX + 2 * (lay.RT + lay.TP) +
      2 * (lay.RL + lay.SP + lay.AP) := by
  rw [sr2lakqn_rsC_rle, sr2lakqn_rle_len]; simp [sr2lakqnRsCL]; ring

section Rs

variable {lim : Limits} {P : Program} {p aff d : ℕ}

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem sr2lakqntRs_meets (hp : P[p]? = some (sr2lakqntRsBody aff))
    (hA : P[aff]? = some sr2lakqnAffBody) (hstd : Std lim) {μ : ℕ → ℤ} {LAY RS G : ℕ}
    (lay : Sr2lakLay)
    (hH1 : μ (LAY + 1) = lay.dX) (hH2 : μ (LAY + 2) = lay.dZ) (hH3 : μ (LAY + 3) = lay.AP)
    (hH4 : μ (LAY + 4) = lay.SP) (hH5 : μ (LAY + 5) = lay.RL) (hH6 : μ (LAY + 6) = lay.TP)
    (hH7 : μ (LAY + 7) = lay.RT) (hsL : LAY + 8 ≤ lim.space)
    (hRG : RS + (sr2lakqnRsC lay).length ≤ G) (hsG : G + (sr2lakqnRsC lay).length ≤ lim.space)
    (hd : d + 1 < lim.depth) :
    Meets lim P p d [(LAY : ℤ), (RS : ℤ), (G : ℤ)] μ (sr2lakqntRsT (sr2lakqnRsC lay).length)
      fun r μ' => r = 0 ∧
        (∀ i < (sr2lakqnRsC lay).length, μ' (RS + i) = (((sr2lakqnRsC lay).getD i 1 : ℕ) : ℤ)) ∧
        (∀ i < (sr2lakqnRsC lay).length, μ' (G + i) = 0) ∧
        ∀ x, (x < RS ∨ RS + (sr2lakqnRsC lay).length ≤ x) →
          (x < G ∨ G + (sr2lakqnRsC lay).length ≤ x) → μ' x = μ x := by
  refine Meets.of_body hp ?_
  unfold sr2lakqntRsBody sr2lakqntRsT
  have hsw := hstd.space_le
  have hc100 := hstd.const_le
  have a1 : ((LAY : ℤ) + 1).toNat = LAY + 1 := by omega
  have a2 : ((LAY : ℤ) + 2).toNat = LAY + 2 := by omega
  have a3 : ((LAY : ℤ) + 3).toNat = LAY + 3 := by omega
  have a4 : ((LAY : ℤ) + 4).toNat = LAY + 4 := by omega
  have a5 : ((LAY : ℤ) + 5).toNat = LAY + 5 := by omega
  have a6 : ((LAY : ℤ) + 6).toNat = LAY + 6 := by omega
  have a7 : ((LAY : ℤ) + 7).toNat = LAY + 7 := by omega
  have hlen := sr2lakqntRs_len lay
  clear hp
  light_set ((lay.dX : ℕ) : ℤ) using a1, hH1
  light_set ((lay.dZ : ℕ) : ℤ) using a2, hH2
  light_set ((lay.AP : ℕ) : ℤ) using a3, hH3
  light_set ((lay.SP : ℕ) : ℤ) using a4, hH4
  light_set ((lay.RL : ℕ) : ℤ) using a5, hH5
  light_set ((lay.TP : ℕ) : ℤ) using a6, hH6
  light_set ((lay.RT : ℕ) : ℤ) using a7, hH7
  light_set (RS : ℤ)
  have hw1 : ∀ (a n : ℕ), a ≤ 17 → ∀ j ≤ n, ((sr2lakqnIt 1 0 a j : ℕ) : ℤ) ≤ lim.word := by
    intro a n ha j _; rw [sr2lakqn_it_const]; omega
  light_call (sr2lakqntRun_meets (d := d + 1) (OUT := RS) (S := 0) (n := lay.dZ) (s := 17)
    (r := 1) (q := 0) (t := fun i => (sr2lakqnRsC lay).getD i 1) hA
    hstd (fun i hi => absurd hi (by omega))
    (sr2lakqntRs_ht lay [] _ lay.dZ 17 0 rfl rfl) (by omega) (hw1 _ _ (by omega))
    (by omega) (by omega)) using sr2lakqnAffT with r1 μ1 ⟨h1, i1, f1⟩
  obtain rfl : r1 = 17 := by rw [h1, sr2lakqn_it_const]; rfl
  light_set (((RS + lay.dZ : ℕ)) : ℤ) using sr2lakqnAffT
  have F1 : ∀ x, (x < RS ∨ RS + lay.dZ ≤ x) → μ1 x = μ x := fun x hx => f1 x (by omega)
  have I1 : ∀ i < lay.dZ, μ1 (RS + i) = (((sr2lakqnRsC lay).getD i 1 : ℕ) : ℤ) := fun i hi => i1 i (by omega)
  light_call (sr2lakqntRun_meets (d := d + 1) (OUT := RS) (S := lay.dZ) (n := lay.dX) (s := 17) (r := 1) (q := 0)
    (t := fun i => (sr2lakqnRsC lay).getD i 1) hA hstd (fun i hi => by simpa using I1 i hi)
    (sr2lakqntRs_ht lay [(lay.dZ, 17)] [(lay.RT, 2), (lay.TP, 2), (lay.RL, 2), (lay.SP, 17), (lay.AP, 2), (lay.RT, 2), (lay.TP, 2), (lay.RL, 2), (lay.SP, 17), (lay.AP, 2)] lay.dX 17 (lay.dZ) (by simp [sr2lakqnRLE] <;> omega) rfl) (by omega) (hw1 _ _ (by omega))
    (by omega) (by omega)) using sr2lakqnAffT with r2 μ2 ⟨h2, i2, f2⟩
  obtain rfl : r2 = 17 := by rw [h2, sr2lakqn_it_const]; rfl
  light_set (((RS + (lay.dZ + lay.dX) : ℕ)) : ℤ) using sr2lakqnAffT
  have F2 : ∀ x, (x < RS ∨ RS + (lay.dZ + lay.dX) ≤ x) → μ2 x = μ x := fun x hx => by
    rw [f2 x (by omega), F1 x (by omega)]
  have I2 : ∀ i < lay.dZ + lay.dX, μ2 (RS + i) = (((sr2lakqnRsC lay).getD i 1 : ℕ) : ℤ) := fun i hi => by simpa using i2 i hi
  light_call (sr2lakqntRun_meets (d := d + 1) (OUT := RS) (S := (lay.dZ + lay.dX)) (n := lay.RT) (s := 2) (r := 1) (q := 0)
    (t := fun i => (sr2lakqnRsC lay).getD i 1) hA hstd (fun i hi => by simpa using I2 i hi)
    (sr2lakqntRs_ht lay [(lay.dZ, 17), (lay.dX, 17)] [(lay.TP, 2), (lay.RL, 2), (lay.SP, 17), (lay.AP, 2), (lay.RT, 2), (lay.TP, 2), (lay.RL, 2), (lay.SP, 17), (lay.AP, 2)] lay.RT 2 ((lay.dZ + lay.dX)) (by simp [sr2lakqnRLE] <;> omega) rfl) (by omega) (hw1 _ _ (by omega))
    (by omega) (by omega)) using sr2lakqnAffT with r3 μ3 ⟨h3, i3, f3⟩
  obtain rfl : r3 = 2 := by rw [h3, sr2lakqn_it_const]; rfl
  light_set (((RS + ((lay.dZ + lay.dX) + lay.RT) : ℕ)) : ℤ) using sr2lakqnAffT
  have F3 : ∀ x, (x < RS ∨ RS + ((lay.dZ + lay.dX) + lay.RT) ≤ x) → μ3 x = μ x := fun x hx => by
    rw [f3 x (by omega), F2 x (by omega)]
  have I3 : ∀ i < (lay.dZ + lay.dX) + lay.RT, μ3 (RS + i) = (((sr2lakqnRsC lay).getD i 1 : ℕ) : ℤ) := fun i hi => by simpa using i3 i hi
  light_call (sr2lakqntRun_meets (d := d + 1) (OUT := RS) (S := ((lay.dZ + lay.dX) + lay.RT)) (n := lay.TP) (s := 2) (r := 1) (q := 0)
    (t := fun i => (sr2lakqnRsC lay).getD i 1) hA hstd (fun i hi => by simpa using I3 i hi)
    (sr2lakqntRs_ht lay [(lay.dZ, 17), (lay.dX, 17), (lay.RT, 2)] [(lay.RL, 2), (lay.SP, 17), (lay.AP, 2), (lay.RT, 2), (lay.TP, 2), (lay.RL, 2), (lay.SP, 17), (lay.AP, 2)] lay.TP 2 (((lay.dZ + lay.dX) + lay.RT)) (by simp [sr2lakqnRLE] <;> omega) rfl) (by omega) (hw1 _ _ (by omega))
    (by omega) (by omega)) using sr2lakqnAffT with r4 μ4 ⟨h4, i4, f4⟩
  obtain rfl : r4 = 2 := by rw [h4, sr2lakqn_it_const]; rfl
  light_set (((RS + (((lay.dZ + lay.dX) + lay.RT) + lay.TP) : ℕ)) : ℤ) using sr2lakqnAffT
  have F4 : ∀ x, (x < RS ∨ RS + (((lay.dZ + lay.dX) + lay.RT) + lay.TP) ≤ x) → μ4 x = μ x := fun x hx => by
    rw [f4 x (by omega), F3 x (by omega)]
  have I4 : ∀ i < ((lay.dZ + lay.dX) + lay.RT) + lay.TP, μ4 (RS + i) = (((sr2lakqnRsC lay).getD i 1 : ℕ) : ℤ) := fun i hi => by simpa using i4 i hi
  light_call (sr2lakqntRun_meets (d := d + 1) (OUT := RS) (S := (((lay.dZ + lay.dX) + lay.RT) + lay.TP)) (n := lay.RL) (s := 2) (r := 1) (q := 0)
    (t := fun i => (sr2lakqnRsC lay).getD i 1) hA hstd (fun i hi => by simpa using I4 i hi)
    (sr2lakqntRs_ht lay [(lay.dZ, 17), (lay.dX, 17), (lay.RT, 2), (lay.TP, 2)] [(lay.SP, 17), (lay.AP, 2), (lay.RT, 2), (lay.TP, 2), (lay.RL, 2), (lay.SP, 17), (lay.AP, 2)] lay.RL 2 ((((lay.dZ + lay.dX) + lay.RT) + lay.TP)) (by simp [sr2lakqnRLE] <;> omega) rfl) (by omega) (hw1 _ _ (by omega))
    (by omega) (by omega)) using sr2lakqnAffT with r5 μ5 ⟨h5, i5, f5⟩
  obtain rfl : r5 = 2 := by rw [h5, sr2lakqn_it_const]; rfl
  light_set (((RS + ((((lay.dZ + lay.dX) + lay.RT) + lay.TP) + lay.RL) : ℕ)) : ℤ) using sr2lakqnAffT
  have F5 : ∀ x, (x < RS ∨ RS + ((((lay.dZ + lay.dX) + lay.RT) + lay.TP) + lay.RL) ≤ x) → μ5 x = μ x := fun x hx => by
    rw [f5 x (by omega), F4 x (by omega)]
  have I5 : ∀ i < (((lay.dZ + lay.dX) + lay.RT) + lay.TP) + lay.RL, μ5 (RS + i) = (((sr2lakqnRsC lay).getD i 1 : ℕ) : ℤ) := fun i hi => by simpa using i5 i hi
  light_call (sr2lakqntRun_meets (d := d + 1) (OUT := RS) (S := ((((lay.dZ + lay.dX) + lay.RT) + lay.TP) + lay.RL)) (n := lay.SP) (s := 17) (r := 1) (q := 0)
    (t := fun i => (sr2lakqnRsC lay).getD i 1) hA hstd (fun i hi => by simpa using I5 i hi)
    (sr2lakqntRs_ht lay [(lay.dZ, 17), (lay.dX, 17), (lay.RT, 2), (lay.TP, 2), (lay.RL, 2)] [(lay.AP, 2), (lay.RT, 2), (lay.TP, 2), (lay.RL, 2), (lay.SP, 17), (lay.AP, 2)] lay.SP 17 (((((lay.dZ + lay.dX) + lay.RT) + lay.TP) + lay.RL)) (by simp [sr2lakqnRLE] <;> omega) rfl) (by omega) (hw1 _ _ (by omega))
    (by omega) (by omega)) using sr2lakqnAffT with r6 μ6 ⟨h6, i6, f6⟩
  obtain rfl : r6 = 17 := by rw [h6, sr2lakqn_it_const]; rfl
  light_set (((RS + (((((lay.dZ + lay.dX) + lay.RT) + lay.TP) + lay.RL) + lay.SP) : ℕ)) : ℤ) using sr2lakqnAffT
  have F6 : ∀ x, (x < RS ∨ RS + (((((lay.dZ + lay.dX) + lay.RT) + lay.TP) + lay.RL) + lay.SP) ≤ x) → μ6 x = μ x := fun x hx => by
    rw [f6 x (by omega), F5 x (by omega)]
  have I6 : ∀ i < ((((lay.dZ + lay.dX) + lay.RT) + lay.TP) + lay.RL) + lay.SP, μ6 (RS + i) = (((sr2lakqnRsC lay).getD i 1 : ℕ) : ℤ) := fun i hi => by simpa using i6 i hi
  light_call (sr2lakqntRun_meets (d := d + 1) (OUT := RS) (S := (((((lay.dZ + lay.dX) + lay.RT) + lay.TP) + lay.RL) + lay.SP)) (n := lay.AP) (s := 2) (r := 1) (q := 0)
    (t := fun i => (sr2lakqnRsC lay).getD i 1) hA hstd (fun i hi => by simpa using I6 i hi)
    (sr2lakqntRs_ht lay [(lay.dZ, 17), (lay.dX, 17), (lay.RT, 2), (lay.TP, 2), (lay.RL, 2), (lay.SP, 17)] [(lay.RT, 2), (lay.TP, 2), (lay.RL, 2), (lay.SP, 17), (lay.AP, 2)] lay.AP 2 ((((((lay.dZ + lay.dX) + lay.RT) + lay.TP) + lay.RL) + lay.SP)) (by simp [sr2lakqnRLE] <;> omega) rfl) (by omega) (hw1 _ _ (by omega))
    (by omega) (by omega)) using sr2lakqnAffT with r7 μ7 ⟨h7, i7, f7⟩
  obtain rfl : r7 = 2 := by rw [h7, sr2lakqn_it_const]; rfl
  light_set (((RS + ((((((lay.dZ + lay.dX) + lay.RT) + lay.TP) + lay.RL) + lay.SP) + lay.AP) : ℕ)) : ℤ) using sr2lakqnAffT
  have F7 : ∀ x, (x < RS ∨ RS + ((((((lay.dZ + lay.dX) + lay.RT) + lay.TP) + lay.RL) + lay.SP) + lay.AP) ≤ x) → μ7 x = μ x := fun x hx => by
    rw [f7 x (by omega), F6 x (by omega)]
  have I7 : ∀ i < (((((lay.dZ + lay.dX) + lay.RT) + lay.TP) + lay.RL) + lay.SP) + lay.AP, μ7 (RS + i) = (((sr2lakqnRsC lay).getD i 1 : ℕ) : ℤ) := fun i hi => by simpa using i7 i hi
  light_call (sr2lakqntRun_meets (d := d + 1) (OUT := RS) (S := ((((((lay.dZ + lay.dX) + lay.RT) + lay.TP) + lay.RL) + lay.SP) + lay.AP)) (n := lay.RT) (s := 2) (r := 1) (q := 0)
    (t := fun i => (sr2lakqnRsC lay).getD i 1) hA hstd (fun i hi => by simpa using I7 i hi)
    (sr2lakqntRs_ht lay [(lay.dZ, 17), (lay.dX, 17), (lay.RT, 2), (lay.TP, 2), (lay.RL, 2), (lay.SP, 17), (lay.AP, 2)] [(lay.TP, 2), (lay.RL, 2), (lay.SP, 17), (lay.AP, 2)] lay.RT 2 (((((((lay.dZ + lay.dX) + lay.RT) + lay.TP) + lay.RL) + lay.SP) + lay.AP)) (by simp [sr2lakqnRLE] <;> omega) rfl) (by omega) (hw1 _ _ (by omega))
    (by omega) (by omega)) using sr2lakqnAffT with r8 μ8 ⟨h8, i8, f8⟩
  obtain rfl : r8 = 2 := by rw [h8, sr2lakqn_it_const]; rfl
  light_set (((RS + (((((((lay.dZ + lay.dX) + lay.RT) + lay.TP) + lay.RL) + lay.SP) + lay.AP) + lay.RT) : ℕ)) : ℤ) using sr2lakqnAffT
  have F8 : ∀ x, (x < RS ∨ RS + (((((((lay.dZ + lay.dX) + lay.RT) + lay.TP) + lay.RL) + lay.SP) + lay.AP) + lay.RT) ≤ x) → μ8 x = μ x := fun x hx => by
    rw [f8 x (by omega), F7 x (by omega)]
  have I8 : ∀ i < ((((((lay.dZ + lay.dX) + lay.RT) + lay.TP) + lay.RL) + lay.SP) + lay.AP) + lay.RT, μ8 (RS + i) = (((sr2lakqnRsC lay).getD i 1 : ℕ) : ℤ) := fun i hi => by simpa using i8 i hi
  light_call (sr2lakqntRun_meets (d := d + 1) (OUT := RS) (S := (((((((lay.dZ + lay.dX) + lay.RT) + lay.TP) + lay.RL) + lay.SP) + lay.AP) + lay.RT)) (n := lay.TP) (s := 2) (r := 1) (q := 0)
    (t := fun i => (sr2lakqnRsC lay).getD i 1) hA hstd (fun i hi => by simpa using I8 i hi)
    (sr2lakqntRs_ht lay [(lay.dZ, 17), (lay.dX, 17), (lay.RT, 2), (lay.TP, 2), (lay.RL, 2), (lay.SP, 17), (lay.AP, 2), (lay.RT, 2)] [(lay.RL, 2), (lay.SP, 17), (lay.AP, 2)] lay.TP 2 ((((((((lay.dZ + lay.dX) + lay.RT) + lay.TP) + lay.RL) + lay.SP) + lay.AP) + lay.RT)) (by simp [sr2lakqnRLE] <;> omega) rfl) (by omega) (hw1 _ _ (by omega))
    (by omega) (by omega)) using sr2lakqnAffT with r9 μ9 ⟨h9, i9, f9⟩
  obtain rfl : r9 = 2 := by rw [h9, sr2lakqn_it_const]; rfl
  light_set (((RS + ((((((((lay.dZ + lay.dX) + lay.RT) + lay.TP) + lay.RL) + lay.SP) + lay.AP) + lay.RT) + lay.TP) : ℕ)) : ℤ) using sr2lakqnAffT
  have F9 : ∀ x, (x < RS ∨ RS + ((((((((lay.dZ + lay.dX) + lay.RT) + lay.TP) + lay.RL) + lay.SP) + lay.AP) + lay.RT) + lay.TP) ≤ x) → μ9 x = μ x := fun x hx => by
    rw [f9 x (by omega), F8 x (by omega)]
  have I9 : ∀ i < (((((((lay.dZ + lay.dX) + lay.RT) + lay.TP) + lay.RL) + lay.SP) + lay.AP) + lay.RT) + lay.TP, μ9 (RS + i) = (((sr2lakqnRsC lay).getD i 1 : ℕ) : ℤ) := fun i hi => by simpa using i9 i hi
  light_call (sr2lakqntRun_meets (d := d + 1) (OUT := RS) (S := ((((((((lay.dZ + lay.dX) + lay.RT) + lay.TP) + lay.RL) + lay.SP) + lay.AP) + lay.RT) + lay.TP)) (n := lay.RL) (s := 2) (r := 1) (q := 0)
    (t := fun i => (sr2lakqnRsC lay).getD i 1) hA hstd (fun i hi => by simpa using I9 i hi)
    (sr2lakqntRs_ht lay [(lay.dZ, 17), (lay.dX, 17), (lay.RT, 2), (lay.TP, 2), (lay.RL, 2), (lay.SP, 17), (lay.AP, 2), (lay.RT, 2), (lay.TP, 2)] [(lay.SP, 17), (lay.AP, 2)] lay.RL 2 (((((((((lay.dZ + lay.dX) + lay.RT) + lay.TP) + lay.RL) + lay.SP) + lay.AP) + lay.RT) + lay.TP)) (by simp [sr2lakqnRLE] <;> omega) rfl) (by omega) (hw1 _ _ (by omega))
    (by omega) (by omega)) using sr2lakqnAffT with r10 μ10 ⟨h10, i10, f10⟩
  obtain rfl : r10 = 2 := by rw [h10, sr2lakqn_it_const]; rfl
  light_set (((RS + (((((((((lay.dZ + lay.dX) + lay.RT) + lay.TP) + lay.RL) + lay.SP) + lay.AP) + lay.RT) + lay.TP) + lay.RL) : ℕ)) : ℤ) using sr2lakqnAffT
  have F10 : ∀ x, (x < RS ∨ RS + (((((((((lay.dZ + lay.dX) + lay.RT) + lay.TP) + lay.RL) + lay.SP) + lay.AP) + lay.RT) + lay.TP) + lay.RL) ≤ x) → μ10 x = μ x := fun x hx => by
    rw [f10 x (by omega), F9 x (by omega)]
  have I10 : ∀ i < ((((((((lay.dZ + lay.dX) + lay.RT) + lay.TP) + lay.RL) + lay.SP) + lay.AP) + lay.RT) + lay.TP) + lay.RL, μ10 (RS + i) = (((sr2lakqnRsC lay).getD i 1 : ℕ) : ℤ) := fun i hi => by simpa using i10 i hi
  light_call (sr2lakqntRun_meets (d := d + 1) (OUT := RS) (S := (((((((((lay.dZ + lay.dX) + lay.RT) + lay.TP) + lay.RL) + lay.SP) + lay.AP) + lay.RT) + lay.TP) + lay.RL)) (n := lay.SP) (s := 17) (r := 1) (q := 0)
    (t := fun i => (sr2lakqnRsC lay).getD i 1) hA hstd (fun i hi => by simpa using I10 i hi)
    (sr2lakqntRs_ht lay [(lay.dZ, 17), (lay.dX, 17), (lay.RT, 2), (lay.TP, 2), (lay.RL, 2), (lay.SP, 17), (lay.AP, 2), (lay.RT, 2), (lay.TP, 2), (lay.RL, 2)] [(lay.AP, 2)] lay.SP 17 ((((((((((lay.dZ + lay.dX) + lay.RT) + lay.TP) + lay.RL) + lay.SP) + lay.AP) + lay.RT) + lay.TP) + lay.RL)) (by simp [sr2lakqnRLE] <;> omega) rfl) (by omega) (hw1 _ _ (by omega))
    (by omega) (by omega)) using sr2lakqnAffT with r11 μ11 ⟨h11, i11, f11⟩
  obtain rfl : r11 = 17 := by rw [h11, sr2lakqn_it_const]; rfl
  light_set (((RS + ((((((((((lay.dZ + lay.dX) + lay.RT) + lay.TP) + lay.RL) + lay.SP) + lay.AP) + lay.RT) + lay.TP) + lay.RL) + lay.SP) : ℕ)) : ℤ) using sr2lakqnAffT
  have F11 : ∀ x, (x < RS ∨ RS + ((((((((((lay.dZ + lay.dX) + lay.RT) + lay.TP) + lay.RL) + lay.SP) + lay.AP) + lay.RT) + lay.TP) + lay.RL) + lay.SP) ≤ x) → μ11 x = μ x := fun x hx => by
    rw [f11 x (by omega), F10 x (by omega)]
  have I11 : ∀ i < (((((((((lay.dZ + lay.dX) + lay.RT) + lay.TP) + lay.RL) + lay.SP) + lay.AP) + lay.RT) + lay.TP) + lay.RL) + lay.SP, μ11 (RS + i) = (((sr2lakqnRsC lay).getD i 1 : ℕ) : ℤ) := fun i hi => by simpa using i11 i hi
  light_call (sr2lakqntRun_meets (d := d + 1) (OUT := RS) (S := ((((((((((lay.dZ + lay.dX) + lay.RT) + lay.TP) + lay.RL) + lay.SP) + lay.AP) + lay.RT) + lay.TP) + lay.RL) + lay.SP)) (n := lay.AP) (s := 2) (r := 1) (q := 0)
    (t := fun i => (sr2lakqnRsC lay).getD i 1) hA hstd (fun i hi => by simpa using I11 i hi)
    (sr2lakqntRs_ht lay [(lay.dZ, 17), (lay.dX, 17), (lay.RT, 2), (lay.TP, 2), (lay.RL, 2), (lay.SP, 17), (lay.AP, 2), (lay.RT, 2), (lay.TP, 2), (lay.RL, 2), (lay.SP, 17)] [] lay.AP 2 (((((((((((lay.dZ + lay.dX) + lay.RT) + lay.TP) + lay.RL) + lay.SP) + lay.AP) + lay.RT) + lay.TP) + lay.RL) + lay.SP)) (by simp [sr2lakqnRLE] <;> omega) rfl) (by omega) (hw1 _ _ (by omega))
    (by omega) (by omega)) using sr2lakqnAffT with r12 μ12 ⟨h12, i12, f12⟩
  obtain rfl : r12 = 2 := by rw [h12, sr2lakqn_it_const]; rfl
  light_set (((RS + (((((((((((lay.dZ + lay.dX) + lay.RT) + lay.TP) + lay.RL) + lay.SP) + lay.AP) + lay.RT) + lay.TP) + lay.RL) + lay.SP) + lay.AP) : ℕ)) : ℤ) using sr2lakqnAffT
  have F12 : ∀ x, (x < RS ∨ RS + (((((((((((lay.dZ + lay.dX) + lay.RT) + lay.TP) + lay.RL) + lay.SP) + lay.AP) + lay.RT) + lay.TP) + lay.RL) + lay.SP) + lay.AP) ≤ x) → μ12 x = μ x := fun x hx => by
    rw [f12 x (by omega), F11 x (by omega)]
  have I12 : ∀ i < ((((((((((lay.dZ + lay.dX) + lay.RT) + lay.TP) + lay.RL) + lay.SP) + lay.AP) + lay.RT) + lay.TP) + lay.RL) + lay.SP) + lay.AP, μ12 (RS + i) = (((sr2lakqnRsC lay).getD i 1 : ℕ) : ℤ) := fun i hi => by simpa using i12 i hi
  have hS12 : (((((((((((lay.dZ + lay.dX) + lay.RT) + lay.TP) + lay.RL) + lay.SP) + lay.AP) + lay.RT) + lay.TP) + lay.RL) + lay.SP) + lay.AP) = (sr2lakqnRsC lay).length := by omega
  light_set (((((((((((((lay.dZ + lay.dX) + lay.RT) + lay.TP) + lay.RL) + lay.SP) + lay.AP) + lay.RT) + lay.TP) + lay.RL) + lay.SP) + lay.AP) : ℕ) : ℤ) using sr2lakqnAffT
  light_call (sr2lakqntRun_meets (d := d + 1) (OUT := G) (S := 0) (n := (((((((((((lay.dZ + lay.dX) + lay.RT) + lay.TP) + lay.RL) + lay.SP) + lay.AP) + lay.RT) + lay.TP) + lay.RL) + lay.SP) + lay.AP)) (s := 0) (r := 1)
    (q := 0) (t := fun _ => 0) hA hstd (fun i hi => absurd hi (by omega))
    (fun j hj => by rw [sr2lakqn_it_const]) (by omega) (hw1 0 _ (by omega))
    (by omega) (by omega)) using sr2lakqnAffT with r13 μ13 ⟨h13, i13, f13⟩
  obtain rfl : r13 = 0 := by rw [h13, sr2lakqn_it_const]; rfl
  light_set (0 : ℤ) using sr2lakqnAffT
  refine ⟨rfl, fun i hi => ?_, fun i hi => ?_, fun x hx1 hx2 => ?_⟩
  · show μ13 (RS + i) = _
    rw [f13 _ (by omega), I12 i (by omega)]
  · show μ13 (G + i) = _
    simpa using i13 i (by omega)
  · show μ13 x = _
    rw [f13 x (by omega), F12 x (by omega)]

end Rs

/-! ## The prefix-product tables `PPS`, `PPT` -/

theorem sr2lakqntPP_pos (l : List (ℕ × ℕ)) (hl : ∀ x ∈ l, 0 < x.2) :
    0 < (sr2lakqnRLE l).prod := by
  rw [sr2lakqn_rle_prod]
  exact List.prod_pos (fun y hy => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
    exact Nat.pow_pos (hl x hx))

theorem sr2lakqntPP_ht (full pre post : List (ℕ × ℕ)) (m a S : ℕ)
    (hS : (sr2lakqnRLE pre).length = S) (hfull : full = pre ++ (m, a) :: post) :
    ∀ j < m, sr2lakqnIt a 0 (sr2lakqnRLE pre).prod j =
      sr2lakqnPP (sr2lakqnRLE full) (S + j) := by
  intro j hj
  rw [sr2lakqn_it_geo, sr2lakqnPP, ← hS, hfull, sr2lakqn_rle_pp _ _ _ _ _ hj.le]

theorem sr2lakqntPP_le (pre post : List (ℕ × ℕ)) (m a j : ℕ) (hj : j ≤ m)
    (hpos : ∀ x ∈ pre ++ (m, a) :: post, 0 < x.2) :
    (sr2lakqnRLE pre).prod * a ^ j ≤ (sr2lakqnRLE (pre ++ (m, a) :: post)).prod := by
  have ha : 0 < a := hpos (m, a) (by simp)
  have hpre : 0 < (sr2lakqnRLE pre).prod :=
    sr2lakqntPP_pos pre fun x hx => hpos x (by simp [hx])
  have hpost : 0 < (sr2lakqnRLE post).prod :=
    sr2lakqntPP_pos post fun x hx => hpos x (by simp [hx])
  rw [sr2lakqn_rle_append]
  simp only [sr2lakqnRLE, List.prod_append, List.prod_replicate]
  calc (sr2lakqnRLE pre).prod * a ^ j ≤ (sr2lakqnRLE pre).prod * a ^ m :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right ha hj)
    _ ≤ (sr2lakqnRLE pre).prod * (a ^ m * (sr2lakqnRLE post).prod) :=
        Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ hpost)
    _ = _ := by ring

/-- Args `[LAY, PPS, PPT]`; locals as `sr2lakqntRsBody`, `13 s`. -/
def sr2lakqntPpBody (aff : ℕ) : Stmt :=
  .set 3 (M (v 0 +' k 1)) ;; .set 4 (M (v 0 +' k 2)) ;; .set 5 (M (v 0 +' k 3)) ;;
  .set 6 (M (v 0 +' k 4)) ;; .set 7 (M (v 0 +' k 5)) ;; .set 8 (M (v 0 +' k 6)) ;;
  .set 9 (M (v 0 +' k 7)) ;; .set 10 (v 1) ;; .set 13 (k 1) ;;
  .call aff [v 10, v 7, v 13, k 2, k 0] 13 ;; .set 10 (v 10 +' v 7) ;;
  .call aff [v 10, v 6, v 13, k 17, k 0] 13 ;; .set 10 (v 10 +' v 6) ;;
  .call aff [v 10, v 5, v 13, k 2, k 0] 13 ;; .set 10 (v 10 +' v 5) ;;
  .set 10 (v 2) ;; .set 13 (k 1) ;;
  .call aff [v 10, v 9, v 13, k 2, k 0] 13 ;; .set 10 (v 10 +' v 9) ;;
  .call aff [v 10, v 8, v 13, k 2, k 0] 13 ;; .set 0 (k 0)

/-- The time of the `PP` writer. -/
def sr2lakqntPpT (nS nT : ℕ) : ℕ := 100 * (nS + nT) + 3000

theorem sr2lakqntPP_w (pre post : List (ℕ × ℕ)) (m a j : ℕ) {W : ℤ} (hj : j ≤ m)
    (hpos : ∀ x ∈ pre ++ (m, a) :: post, 0 < x.2)
    (hW : ((sr2lakqnRLE (pre ++ (m, a) :: post)).prod : ℤ) ≤ W) :
    ((sr2lakqnIt a 0 (sr2lakqnRLE pre).prod j : ℕ) : ℤ) ≤ W := by
  rw [sr2lakqn_it_geo]
  exact le_trans (by exact_mod_cast sr2lakqntPP_le pre post m a j hj hpos) hW

section Pp

variable {lim : Limits} {P : Program} {p aff d : ℕ}

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem sr2lakqntPp_meets (hp : P[p]? = some (sr2lakqntPpBody aff))
    (hA : P[aff]? = some sr2lakqnAffBody) (hstd : Std lim) {μ : ℕ → ℤ} {LAY PPS PPT : ℕ}
    (lay : Sr2lakLay)
    (hH1 : μ (LAY + 1) = lay.dX) (hH2 : μ (LAY + 2) = lay.dZ) (hH3 : μ (LAY + 3) = lay.AP)
    (hH4 : μ (LAY + 4) = lay.SP) (hH5 : μ (LAY + 5) = lay.RL) (hH6 : μ (LAY + 6) = lay.TP)
    (hH7 : μ (LAY + 7) = lay.RT) (hsL : LAY + 8 ≤ lim.space)
    (hPP : PPS + (lay.RL + lay.SP + lay.AP) ≤ PPT)
    (hsT : PPT + (lay.RT + lay.TP) ≤ lim.space)
    (hWS : (lay.labS : ℤ) ≤ lim.word) (hWT : (lay.labT : ℤ) ≤ lim.word)
    (hd : d + 1 < lim.depth) :
    Meets lim P p d [(LAY : ℤ), (PPS : ℤ), (PPT : ℤ)] μ
      (sr2lakqntPpT (lay.RL + lay.SP + lay.AP) (lay.RT + lay.TP))
      fun r μ' => r = 0 ∧
        (∀ i < lay.RL + lay.SP + lay.AP, μ' (PPS + i) = ((sr2lakqnPP (sr2lakqnRsS lay) i : ℕ) : ℤ)) ∧
        (∀ i < lay.RT + lay.TP, μ' (PPT + i) = ((sr2lakqnPP (sr2lakqnRsT lay) i : ℕ) : ℤ)) ∧
        ∀ x, (x < PPS ∨ PPS + (lay.RL + lay.SP + lay.AP) ≤ x) →
          (x < PPT ∨ PPT + (lay.RT + lay.TP) ≤ x) → μ' x = μ x := by
  refine Meets.of_body hp ?_
  unfold sr2lakqntPpBody sr2lakqntPpT
  have hsw := hstd.space_le
  have hc100 := hstd.const_le
  have a1 : ((LAY : ℤ) + 1).toNat = LAY + 1 := by omega
  have a2 : ((LAY : ℤ) + 2).toNat = LAY + 2 := by omega
  have a3 : ((LAY : ℤ) + 3).toNat = LAY + 3 := by omega
  have a4 : ((LAY : ℤ) + 4).toNat = LAY + 4 := by omega
  have a5 : ((LAY : ℤ) + 5).toNat = LAY + 5 := by omega
  have a6 : ((LAY : ℤ) + 6).toNat = LAY + 6 := by omega
  have a7 : ((LAY : ℤ) + 7).toNat = LAY + 7 := by omega
  have eS := sr2lakqn_rsS_rle lay
  have eT := sr2lakqn_rsT_rle lay
  have pS := sr2lakqn_rsS_prod lay
  have pT := sr2lakqn_rsT_prod lay
  have hWS' : ((sr2lakqnRLE [(lay.RL, 2), (lay.SP, 17), (lay.AP, 2)]).prod : ℤ) ≤ lim.word := by
    rw [← eS, pS]; exact hWS
  have hWT' : ((sr2lakqnRLE [(lay.RT, 2), (lay.TP, 2)]).prod : ℤ) ≤ lim.word := by
    rw [← eT, pT]; exact hWT
  have posS : ∀ x ∈ [(lay.RL, 2), (lay.SP, 17), (lay.AP, 2)], 0 < x.2 := by simp
  have posT : ∀ x ∈ [(lay.RT, 2), (lay.TP, 2)], 0 < x.2 := by simp
  clear hp
  light_set ((lay.dX : ℕ) : ℤ) using a1, hH1
  light_set ((lay.dZ : ℕ) : ℤ) using a2, hH2
  light_set ((lay.AP : ℕ) : ℤ) using a3, hH3
  light_set ((lay.SP : ℕ) : ℤ) using a4, hH4
  light_set ((lay.RL : ℕ) : ℤ) using a5, hH5
  light_set ((lay.TP : ℕ) : ℤ) using a6, hH6
  light_set ((lay.RT : ℕ) : ℤ) using a7, hH7
  light_set (PPS : ℤ)
  light_set (1 : ℤ)
  light_call (sr2lakqntRun_meets (d := d + 1) (OUT := PPS) (S := 0) (n := lay.RL) (s := 1) (r := 2) (q := 0)
    (t := fun i => sr2lakqnPP (sr2lakqnRLE [(lay.RL, 2), (lay.SP, 17), (lay.AP, 2)]) i) hA hstd (fun i hi => absurd hi (by omega))
    (sr2lakqntPP_ht [(lay.RL, 2), (lay.SP, 17), (lay.AP, 2)] [] [(lay.SP, 17), (lay.AP, 2)] lay.RL 2 (0) (by simp [sr2lakqnRLE] <;> omega) rfl) (by omega)
    (fun j hj => sr2lakqntPP_w [] [(lay.SP, 17), (lay.AP, 2)] lay.RL 2 j hj posS hWS') (by omega) (by omega)) using sr2lakqnAffT with rS1 μS1 ⟨hS1, iS1, fS1⟩
  obtain rfl : rS1 = (((sr2lakqnRLE [(lay.RL, 2)]).prod : ℕ) : ℤ) := by
    rw [hS1, sr2lakqn_it_geo]; simp [sr2lakqnRLE] <;> ring
  light_set (((PPS + (lay.RL) : ℕ)) : ℤ) using sr2lakqnAffT
  have FS1 : ∀ x, (x < PPS ∨ PPS + (lay.RL) ≤ x) → μS1 x = μ x := fun x hx => by
    rw [fS1 x (by omega)]
  have IS1 : ∀ i < lay.RL, μS1 (PPS + i) = ((sr2lakqnPP (sr2lakqnRLE [(lay.RL, 2), (lay.SP, 17), (lay.AP, 2)]) i : ℕ) : ℤ) := fun i hi => iS1 i (by omega)
  light_call (sr2lakqntRun_meets (d := d + 1) (OUT := PPS) (S := (lay.RL)) (n := lay.SP) (s := (sr2lakqnRLE [(lay.RL, 2)]).prod) (r := 17) (q := 0)
    (t := fun i => sr2lakqnPP (sr2lakqnRLE [(lay.RL, 2), (lay.SP, 17), (lay.AP, 2)]) i) hA hstd (fun i hi => by simpa using IS1 i hi)
    (sr2lakqntPP_ht [(lay.RL, 2), (lay.SP, 17), (lay.AP, 2)] [(lay.RL, 2)] [(lay.AP, 2)] lay.SP 17 ((lay.RL)) (by simp [sr2lakqnRLE] <;> omega) rfl) (by omega)
    (fun j hj => sr2lakqntPP_w [(lay.RL, 2)] [(lay.AP, 2)] lay.SP 17 j hj posS hWS') (by omega) (by omega)) using sr2lakqnAffT with rS2 μS2 ⟨hS2, iS2, fS2⟩
  obtain rfl : rS2 = (((sr2lakqnRLE [(lay.RL, 2), (lay.SP, 17)]).prod : ℕ) : ℤ) := by
    rw [hS2, sr2lakqn_it_geo]; simp [sr2lakqnRLE] <;> ring
  light_set (((PPS + ((lay.RL) + lay.SP) : ℕ)) : ℤ) using sr2lakqnAffT
  have FS2 : ∀ x, (x < PPS ∨ PPS + ((lay.RL) + lay.SP) ≤ x) → μS2 x = μ x := fun x hx => by
    rw [fS2 x (by omega) , FS1 x (by omega)]
  have IS2 : ∀ i < (lay.RL) + lay.SP, μS2 (PPS + i) = ((sr2lakqnPP (sr2lakqnRLE [(lay.RL, 2), (lay.SP, 17), (lay.AP, 2)]) i : ℕ) : ℤ) := fun i hi => iS2 i (by omega)
  light_call (sr2lakqntRun_meets (d := d + 1) (OUT := PPS) (S := ((lay.RL) + lay.SP)) (n := lay.AP) (s := (sr2lakqnRLE [(lay.RL, 2), (lay.SP, 17)]).prod) (r := 2) (q := 0)
    (t := fun i => sr2lakqnPP (sr2lakqnRLE [(lay.RL, 2), (lay.SP, 17), (lay.AP, 2)]) i) hA hstd (fun i hi => by simpa using IS2 i hi)
    (sr2lakqntPP_ht [(lay.RL, 2), (lay.SP, 17), (lay.AP, 2)] [(lay.RL, 2), (lay.SP, 17)] [] lay.AP 2 (((lay.RL) + lay.SP)) (by simp [sr2lakqnRLE] <;> omega) rfl) (by omega)
    (fun j hj => sr2lakqntPP_w [(lay.RL, 2), (lay.SP, 17)] [] lay.AP 2 j hj posS hWS') (by omega) (by omega)) using sr2lakqnAffT with rS3 μS3 ⟨hS3, iS3, fS3⟩
  obtain rfl : rS3 = (((sr2lakqnRLE [(lay.RL, 2), (lay.SP, 17), (lay.AP, 2)]).prod : ℕ) : ℤ) := by
    rw [hS3, sr2lakqn_it_geo]; simp [sr2lakqnRLE] <;> ring
  light_set (((PPS + (((lay.RL) + lay.SP) + lay.AP) : ℕ)) : ℤ) using sr2lakqnAffT
  have FS3 : ∀ x, (x < PPS ∨ PPS + (((lay.RL) + lay.SP) + lay.AP) ≤ x) → μS3 x = μ x := fun x hx => by
    rw [fS3 x (by omega) , FS2 x (by omega)]
  have IS3 : ∀ i < ((lay.RL) + lay.SP) + lay.AP, μS3 (PPS + i) = ((sr2lakqnPP (sr2lakqnRLE [(lay.RL, 2), (lay.SP, 17), (lay.AP, 2)]) i : ℕ) : ℤ) := fun i hi => iS3 i (by omega)
  light_set (PPT : ℤ) using sr2lakqnAffT
  light_set (1 : ℤ) using sr2lakqnAffT
  light_call (sr2lakqntRun_meets (d := d + 1) (OUT := PPT) (S := 0) (n := lay.RT) (s := 1) (r := 2) (q := 0)
    (t := fun i => sr2lakqnPP (sr2lakqnRLE [(lay.RT, 2), (lay.TP, 2)]) i) hA hstd (fun i hi => absurd hi (by omega))
    (sr2lakqntPP_ht [(lay.RT, 2), (lay.TP, 2)] [] [(lay.TP, 2)] lay.RT 2 (0) (by simp [sr2lakqnRLE] <;> omega) rfl) (by omega)
    (fun j hj => sr2lakqntPP_w [] [(lay.TP, 2)] lay.RT 2 j hj posT hWT') (by omega) (by omega)) using sr2lakqnAffT with rT1 μT1 ⟨hT1, iT1, fT1⟩
  obtain rfl : rT1 = (((sr2lakqnRLE [(lay.RT, 2)]).prod : ℕ) : ℤ) := by
    rw [hT1, sr2lakqn_it_geo]; simp [sr2lakqnRLE] <;> ring
  light_set (((PPT + (lay.RT) : ℕ)) : ℤ) using sr2lakqnAffT
  have FT1 : ∀ x, (x < PPT ∨ PPT + (lay.RT) ≤ x) → μT1 x = μS3 x := fun x hx => by
    rw [fT1 x (by omega)]
  have IT1 : ∀ i < lay.RT, μT1 (PPT + i) = ((sr2lakqnPP (sr2lakqnRLE [(lay.RT, 2), (lay.TP, 2)]) i : ℕ) : ℤ) := fun i hi => iT1 i (by omega)
  light_call (sr2lakqntRun_meets (d := d + 1) (OUT := PPT) (S := (lay.RT)) (n := lay.TP) (s := (sr2lakqnRLE [(lay.RT, 2)]).prod) (r := 2) (q := 0)
    (t := fun i => sr2lakqnPP (sr2lakqnRLE [(lay.RT, 2), (lay.TP, 2)]) i) hA hstd (fun i hi => by simpa using IT1 i hi)
    (sr2lakqntPP_ht [(lay.RT, 2), (lay.TP, 2)] [(lay.RT, 2)] [] lay.TP 2 ((lay.RT)) (by simp [sr2lakqnRLE] <;> omega) rfl) (by omega)
    (fun j hj => sr2lakqntPP_w [(lay.RT, 2)] [] lay.TP 2 j hj posT hWT') (by omega) (by omega)) using sr2lakqnAffT with rT2 μT2 ⟨hT2, iT2, fT2⟩
  obtain rfl : rT2 = (((sr2lakqnRLE [(lay.RT, 2), (lay.TP, 2)]).prod : ℕ) : ℤ) := by
    rw [hT2, sr2lakqn_it_geo]; simp [sr2lakqnRLE] <;> ring
  have FT2 : ∀ x, (x < PPT ∨ PPT + ((lay.RT) + lay.TP) ≤ x) → μT2 x = μS3 x := fun x hx => by
    rw [fT2 x (by omega) , FT1 x (by omega)]
  have IT2 : ∀ i < (lay.RT) + lay.TP, μT2 (PPT + i) = ((sr2lakqnPP (sr2lakqnRLE [(lay.RT, 2), (lay.TP, 2)]) i : ℕ) : ℤ) := fun i hi => iT2 i (by omega)
  light_set (0 : ℤ) using sr2lakqnAffT
  refine ⟨rfl, fun i hi => ?_, fun i hi => ?_, fun x hx1 hx2 => ?_⟩
  · show μT2 (PPS + i) = _
    rw [FT2 (PPS + i) (by omega), IS3 i hi, eS]
  · show μT2 (PPT + i) = _
    rw [IT2 i hi, eT]
  · show μT2 x = _
    rw [FT2 x (by omega), FS3 x (by omega)]

end Pp

/-- Args `[LAY, PA]`; locals as `sr2lakqntRsBody`, `14 PTR`, `15 PSR`. -/
def sr2lakqntPaBody (aff : ℕ) : Stmt :=
  .set 3 (M (v 0 +' k 1)) ;; .set 4 (M (v 0 +' k 2)) ;; .set 5 (M (v 0 +' k 3)) ;;
  .set 6 (M (v 0 +' k 4)) ;; .set 7 (M (v 0 +' k 5)) ;; .set 8 (M (v 0 +' k 6)) ;;
  .set 9 (M (v 0 +' k 7)) ;; .set 10 (v 1) ;; .set 14 (v 4 +' v 3) ;;
  .set 15 (v 14 +' v 8 +' v 9) ;;
  .call aff [v 10, v 3, v 4, k 1, k 1] 11 ;; .set 10 (v 10 +' v 3) ;;
  .call aff [v 10, v 4, k 0, k 1, k 1] 11 ;; .set 10 (v 10 +' v 4) ;;
  .call aff [v 10, v 5, v 15 +' v 7 +' v 6, k 1, k 1] 11 ;; .set 10 (v 10 +' v 5) ;;
  .call aff [v 10, v 6, v 15 +' v 7, k 1, k 1] 11 ;; .set 10 (v 10 +' v 6) ;;
  .call aff [v 10, v 7, v 15, k 1, k 1] 11 ;; .set 10 (v 10 +' v 7) ;;
  .call aff [v 10, v 8, v 14 +' v 9, k 1, k 1] 11 ;; .set 10 (v 10 +' v 8) ;;
  .call aff [v 10, v 9, v 14, k 1, k 1] 11 ;; .set 0 (k 0)

/-- The time of the `PA` writer. -/
def sr2lakqntPaT (n : ℕ) : ℕ := 100 * n + 3000

section Pa

variable {lim : Limits} {P : Program} {p aff d : ℕ}

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem sr2lakqntPa_meets (hp : P[p]? = some (sr2lakqntPaBody aff))
    (hA : P[aff]? = some sr2lakqnAffBody) (hstd : Std lim) {μ : ℕ → ℤ} {LAY PA : ℕ}
    (lay : Sr2lakLay)
    (hH1 : μ (LAY + 1) = lay.dX) (hH2 : μ (LAY + 2) = lay.dZ) (hH3 : μ (LAY + 3) = lay.AP)
    (hH4 : μ (LAY + 4) = lay.SP) (hH5 : μ (LAY + 5) = lay.RL) (hH6 : μ (LAY + 6) = lay.TP)
    (hH7 : μ (LAY + 7) = lay.RT) (hsL : LAY + 8 ≤ lim.space)
    (hsA : PA + lay.dIn ≤ lim.space) (hsG : (sr2lakqnRsC lay).length ≤ lim.space)
    (hd : d + 1 < lim.depth) :
    Meets lim P p d [(LAY : ℤ), (PA : ℤ)] μ (sr2lakqntPaT lay.dIn)
      fun r μ' => r = 0 ∧
        (∀ i < lay.dIn, μ' (PA + i) = ((sr2lakqnPwA lay i : ℕ) : ℤ)) ∧
        ∀ x, (x < PA ∨ PA + lay.dIn ≤ x) → μ' x = μ x := by
  refine Meets.of_body hp ?_
  unfold sr2lakqntPaBody sr2lakqntPaT
  have hsw := hstd.space_le
  have hc100 := hstd.const_le
  have a1 : ((LAY : ℤ) + 1).toNat = LAY + 1 := by omega
  have a2 : ((LAY : ℤ) + 2).toNat = LAY + 2 := by omega
  have a3 : ((LAY : ℤ) + 3).toNat = LAY + 3 := by omega
  have a4 : ((LAY : ℤ) + 4).toNat = LAY + 4 := by omega
  have a5 : ((LAY : ℤ) + 5).toNat = LAY + 5 := by omega
  have a6 : ((LAY : ℤ) + 6).toNat = LAY + 6 := by omega
  have a7 : ((LAY : ℤ) + 7).toNat = LAY + 7 := by omega
  have hdI : lay.dIn = lay.dX + lay.dZ + (lay.AP + lay.SP + lay.RL) + (lay.TP + lay.RT) := rfl
  have hlen := sr2lakqntRs_len lay
  clear hp
  light_set ((lay.dX : ℕ) : ℤ) using a1, hH1
  light_set ((lay.dZ : ℕ) : ℤ) using a2, hH2
  light_set ((lay.AP : ℕ) : ℤ) using a3, hH3
  light_set ((lay.SP : ℕ) : ℤ) using a4, hH4
  light_set ((lay.RL : ℕ) : ℤ) using a5, hH5
  light_set ((lay.TP : ℕ) : ℤ) using a6, hH6
  light_set ((lay.RT : ℕ) : ℤ) using a7, hH7
  light_set (PA : ℤ)
  light_set ((lay.dZ + lay.dX : ℕ) : ℤ) using sr2lakqnAffT
  light_set ((lay.dZ + lay.dX + (lay.RT + lay.TP) : ℕ) : ℤ) using sr2lakqnAffT
  light_call (sr2lakqntRun_meets (d := d + 1) (OUT := PA) (S := 0) (n := lay.dX) (s := lay.dZ) (r := 1) (q := 1)
    (t := fun i => sr2lakqnPwA lay i) hA hstd (fun i hi => absurd hi (by omega))
    (fun j hj => by
      rw [sr2lakqn_it_lin]
      unfold sr2lakqnPwA sr2lakqnLCPos sr2lakqnPSR sr2lakqnPTR sr2lakqnPX
      split_ifs <;> omega) (by omega)
    (fun j hj => by rw [sr2lakqn_it_lin]; omega) (by omega) (by omega)) using sr2lakqnAffT with r1 μ1 ⟨h1, i1, f1⟩
  light_set (((PA + (lay.dX) : ℕ)) : ℤ) using sr2lakqnAffT
  have F1 : ∀ x, (x < PA ∨ PA + (lay.dX) ≤ x) → μ1 x = μ x := fun x hx => by
    rw [f1 x (by omega)]
  have I1 : ∀ i < lay.dX, μ1 (PA + i) = ((sr2lakqnPwA lay i : ℕ) : ℤ) := fun i hi => i1 i (by omega)
  light_call (sr2lakqntRun_meets (d := d + 1) (OUT := PA) (S := (lay.dX)) (n := lay.dZ) (s := 0) (r := 1) (q := 1)
    (t := fun i => sr2lakqnPwA lay i) hA hstd (fun i hi => I1 i hi)
    (fun j hj => by
      rw [sr2lakqn_it_lin]
      unfold sr2lakqnPwA sr2lakqnLCPos sr2lakqnPSR sr2lakqnPTR sr2lakqnPX
      split_ifs <;> omega) (by omega)
    (fun j hj => by rw [sr2lakqn_it_lin]; omega) (by omega) (by omega)) using sr2lakqnAffT with r2 μ2 ⟨h2, i2, f2⟩
  light_set (((PA + ((lay.dX) + lay.dZ) : ℕ)) : ℤ) using sr2lakqnAffT
  have F2 : ∀ x, (x < PA ∨ PA + ((lay.dX) + lay.dZ) ≤ x) → μ2 x = μ x := fun x hx => by
    rw [f2 x (by omega), F1 x (by omega)]
  have I2 : ∀ i < (lay.dX) + lay.dZ, μ2 (PA + i) = ((sr2lakqnPwA lay i : ℕ) : ℤ) := fun i hi => i2 i (by omega)
  light_call (sr2lakqntRun_meets (d := d + 1) (OUT := PA) (S := ((lay.dX) + lay.dZ)) (n := lay.AP) (s := (lay.dZ + lay.dX + (lay.RT + lay.TP)) + lay.RL + lay.SP) (r := 1) (q := 1)
    (t := fun i => sr2lakqnPwA lay i) hA hstd (fun i hi => I2 i hi)
    (fun j hj => by
      rw [sr2lakqn_it_lin]
      unfold sr2lakqnPwA sr2lakqnLCPos sr2lakqnPSR sr2lakqnPTR sr2lakqnPX
      split_ifs <;> omega) (by omega)
    (fun j hj => by rw [sr2lakqn_it_lin]; omega) (by omega) (by omega)) using sr2lakqnAffT with r3 μ3 ⟨h3, i3, f3⟩
  light_set (((PA + (((lay.dX) + lay.dZ) + lay.AP) : ℕ)) : ℤ) using sr2lakqnAffT
  have F3 : ∀ x, (x < PA ∨ PA + (((lay.dX) + lay.dZ) + lay.AP) ≤ x) → μ3 x = μ x := fun x hx => by
    rw [f3 x (by omega), F2 x (by omega)]
  have I3 : ∀ i < ((lay.dX) + lay.dZ) + lay.AP, μ3 (PA + i) = ((sr2lakqnPwA lay i : ℕ) : ℤ) := fun i hi => i3 i (by omega)
  light_call (sr2lakqntRun_meets (d := d + 1) (OUT := PA) (S := (((lay.dX) + lay.dZ) + lay.AP)) (n := lay.SP) (s := (lay.dZ + lay.dX + (lay.RT + lay.TP)) + lay.RL) (r := 1) (q := 1)
    (t := fun i => sr2lakqnPwA lay i) hA hstd (fun i hi => I3 i hi)
    (fun j hj => by
      rw [sr2lakqn_it_lin]
      unfold sr2lakqnPwA sr2lakqnLCPos sr2lakqnPSR sr2lakqnPTR sr2lakqnPX
      split_ifs <;> omega) (by omega)
    (fun j hj => by rw [sr2lakqn_it_lin]; omega) (by omega) (by omega)) using sr2lakqnAffT with r4 μ4 ⟨h4, i4, f4⟩
  light_set (((PA + ((((lay.dX) + lay.dZ) + lay.AP) + lay.SP) : ℕ)) : ℤ) using sr2lakqnAffT
  have F4 : ∀ x, (x < PA ∨ PA + ((((lay.dX) + lay.dZ) + lay.AP) + lay.SP) ≤ x) → μ4 x = μ x := fun x hx => by
    rw [f4 x (by omega), F3 x (by omega)]
  have I4 : ∀ i < (((lay.dX) + lay.dZ) + lay.AP) + lay.SP, μ4 (PA + i) = ((sr2lakqnPwA lay i : ℕ) : ℤ) := fun i hi => i4 i (by omega)
  light_call (sr2lakqntRun_meets (d := d + 1) (OUT := PA) (S := ((((lay.dX) + lay.dZ) + lay.AP) + lay.SP)) (n := lay.RL) (s := (lay.dZ + lay.dX + (lay.RT + lay.TP))) (r := 1) (q := 1)
    (t := fun i => sr2lakqnPwA lay i) hA hstd (fun i hi => I4 i hi)
    (fun j hj => by
      rw [sr2lakqn_it_lin]
      unfold sr2lakqnPwA sr2lakqnLCPos sr2lakqnPSR sr2lakqnPTR sr2lakqnPX
      split_ifs <;> omega) (by omega)
    (fun j hj => by rw [sr2lakqn_it_lin]; omega) (by omega) (by omega)) using sr2lakqnAffT with r5 μ5 ⟨h5, i5, f5⟩
  light_set (((PA + (((((lay.dX) + lay.dZ) + lay.AP) + lay.SP) + lay.RL) : ℕ)) : ℤ) using sr2lakqnAffT
  have F5 : ∀ x, (x < PA ∨ PA + (((((lay.dX) + lay.dZ) + lay.AP) + lay.SP) + lay.RL) ≤ x) → μ5 x = μ x := fun x hx => by
    rw [f5 x (by omega), F4 x (by omega)]
  have I5 : ∀ i < ((((lay.dX) + lay.dZ) + lay.AP) + lay.SP) + lay.RL, μ5 (PA + i) = ((sr2lakqnPwA lay i : ℕ) : ℤ) := fun i hi => i5 i (by omega)
  light_call (sr2lakqntRun_meets (d := d + 1) (OUT := PA) (S := (((((lay.dX) + lay.dZ) + lay.AP) + lay.SP) + lay.RL)) (n := lay.TP) (s := (lay.dZ + lay.dX) + lay.RT) (r := 1) (q := 1)
    (t := fun i => sr2lakqnPwA lay i) hA hstd (fun i hi => I5 i hi)
    (fun j hj => by
      rw [sr2lakqn_it_lin]
      unfold sr2lakqnPwA sr2lakqnLCPos sr2lakqnPSR sr2lakqnPTR sr2lakqnPX
      split_ifs <;> omega) (by omega)
    (fun j hj => by rw [sr2lakqn_it_lin]; omega) (by omega) (by omega)) using sr2lakqnAffT with r6 μ6 ⟨h6, i6, f6⟩
  light_set (((PA + ((((((lay.dX) + lay.dZ) + lay.AP) + lay.SP) + lay.RL) + lay.TP) : ℕ)) : ℤ) using sr2lakqnAffT
  have F6 : ∀ x, (x < PA ∨ PA + ((((((lay.dX) + lay.dZ) + lay.AP) + lay.SP) + lay.RL) + lay.TP) ≤ x) → μ6 x = μ x := fun x hx => by
    rw [f6 x (by omega), F5 x (by omega)]
  have I6 : ∀ i < (((((lay.dX) + lay.dZ) + lay.AP) + lay.SP) + lay.RL) + lay.TP, μ6 (PA + i) = ((sr2lakqnPwA lay i : ℕ) : ℤ) := fun i hi => i6 i (by omega)
  light_call (sr2lakqntRun_meets (d := d + 1) (OUT := PA) (S := ((((((lay.dX) + lay.dZ) + lay.AP) + lay.SP) + lay.RL) + lay.TP)) (n := lay.RT) (s := (lay.dZ + lay.dX)) (r := 1) (q := 1)
    (t := fun i => sr2lakqnPwA lay i) hA hstd (fun i hi => I6 i hi)
    (fun j hj => by
      rw [sr2lakqn_it_lin]
      unfold sr2lakqnPwA sr2lakqnLCPos sr2lakqnPSR sr2lakqnPTR sr2lakqnPX
      split_ifs <;> omega) (by omega)
    (fun j hj => by rw [sr2lakqn_it_lin]; omega) (by omega) (by omega)) using sr2lakqnAffT with r7 μ7 ⟨h7, i7, f7⟩
  have F7 : ∀ x, (x < PA ∨ PA + (((((((lay.dX) + lay.dZ) + lay.AP) + lay.SP) + lay.RL) + lay.TP) + lay.RT) ≤ x) → μ7 x = μ x := fun x hx => by
    rw [f7 x (by omega), F6 x (by omega)]
  have I7 : ∀ i < ((((((lay.dX) + lay.dZ) + lay.AP) + lay.SP) + lay.RL) + lay.TP) + lay.RT, μ7 (PA + i) = ((sr2lakqnPwA lay i : ℕ) : ℤ) := fun i hi => i7 i (by omega)
  light_set (0 : ℤ) using sr2lakqnAffT
  refine ⟨rfl, fun i hi => ?_, fun x hx => ?_⟩
  · show μ7 (PA + i) = _
    exact I7 i (by omega)
  · show μ7 x = _
    exact F7 x (by omega)

end Pa

/-! ## The product of a table -/

/-- Args `[A, n]`; locals `2 acc, 3 i`. -/
def sr2lakqntProdBody : Stmt :=
  .set 2 (k 1) ;; Stmt.for 3 (v 1) (.set 2 (v 2 *' M (v 0 +' v 3))) ;; .set 0 (v 2)

/-- Time of the product. -/
def sr2lakqntProdT (n : ℕ) : ℕ := 40 * n + 20

section Prod

variable {lim : Limits} {P : Program} {p d : ℕ}

set_option maxHeartbeats 4000000 in
/-- **The product of a table meets** its contract. -/
theorem sr2lakqntProd_meets (hp : P[p]? = some sr2lakqntProdBody) (hstd : Std lim)
    {μ : ℕ → ℤ} {A n W : ℕ} (f : ℕ → ℕ) (hf : ∀ i < n, μ (A + i) = f i)
    (hs : A + n ≤ lim.space) (hW : ∏ i ∈ range n, f i ≤ W) (hf0 : ∀ i < n, 0 < f i)
    (hWw : (W : ℤ) + lim.space ≤ lim.word) :
    Meets lim P p d [(A : ℤ), (n : ℤ)] μ (sr2lakqntProdT n) fun r μ' =>
      r = ((∏ i ∈ range n, f i : ℕ) : ℤ) ∧ μ' = μ := by
  refine Meets.of_body hp ?_
  unfold sr2lakqntProdBody sr2lakqntProdT
  have hsw := hstd.space_le
  have hpart : ∀ j ≤ n, ∏ i ∈ range j, f i ≤ W := fun j hj => by
    refine le_trans (Nat.le_of_dvd (Finset.prod_pos (fun i hi => hf0 i (mem_range.1 hi))) ?_) hW
    exact Finset.prod_dvd_prod_of_subset _ _ _ (range_subset_range.2 hj)
  have hnW : (n : ℤ) ≤ lim.word := by
    have : (n : ℤ) ≤ lim.space := by exact_mod_cast (show n ≤ lim.space by omega)
    omega
  refine Ends.setToThen 1 ?_ (by light_side) (by light_time)
  refine Ends.next (n * 35 + 6) (Ends.for (fun j σ => σ = ⟨frame [(A : ℤ), (n : ℤ),
      ((∏ i ∈ range j, f i : ℕ) : ℤ), (j : ℤ)], μ⟩) n 27 ?st ?rd ?dn ?bd hnW
      (by simp only [Expr.cost]; omega)) (by simp only [Expr.cost]; omega)
  case st =>
    simp only [State.mk.injEq, and_true]
    funext i
    simp only [frame, Function.update_apply, setLocal]
    rcases i with _ | _ | _ | _ | i <;> simp
  case bd => rintro j σ - - rfl; simp
  case dn =>
    rintro σ - rfl
    exact Ends.setLast ⟨by simp, rfl⟩ (by light_side) (by simp only [Expr.cost]; omega)
  case rd =>
    rintro j σ hj - rfl
    have h1 := hf j hj
    have h2 := hpart (j + 1) hj
    rw [prod_range_succ] at h2
    obtain ⟨S0, hS0⟩ : ∃ S0, ∏ i ∈ range j, f i = S0 := ⟨_, rfl⟩
    obtain ⟨g, hg⟩ : ∃ g, f j = g := ⟨_, rfl⟩
    rw [hS0, hg] at h2
    rw [hg] at h1
    have hcW : (S0 : ℤ) * (g : ℤ) ≤ W := by exact_mod_cast h2
    have a1 : ((A : ℤ) + (j : ℤ)).toNat = A + j := by omega
    have hc := hstd.const_le
    refine Ends.setLast ⟨by simp, ?_⟩ ?_ (by simp only [Expr.cost]; omega)
    · simp only [State.mk.injEq, and_true]
      funext i
      simp only [frame, Function.update_apply, Expr.val, Op.eval, Nat.cast_ofNat, a1, h1]
      rcases i with _ | _ | _ | _ | i <;> simp [prod_range_succ, hS0, hg, a1, h1]
    · simp only [Expr.Safe, Expr.val, Op.eval, frame, List.getD_cons_succ, List.getD_cons_zero,
        Limits.Addr, true_and, abs_le, Nat.cast_ofNat, a1, h1, hS0]
      have h0 : (0 : ℤ) ≤ (S0 : ℤ) * (g : ℤ) := by positivity
      constructorm* _ ∧ _ <;> first | trivial | omega

end Prod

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
# W16(a) affine kind RAM, class tests: the writer stage (`ModSr2LayAffineKindRamQNTopC`)

Prefix `sr2lakqnt`. `sr2lakqntWBody b` (args `[LAY, CT, RS, G, PPS, PPT, PA]`) runs the constant
table writer (`P[b+32]`), the `RS`/`G` writer (`P[b+28]`), the prefix products (`P[b+29]`) and the
`pw` position table (`P[b+30]`); `aff = b+21`. **`sr2lakqntW_meets`** gives all these tables.
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

/-- The writer stage. -/
def sr2lakqntWBody (b : ℕ) : Stmt :=
  .call (b + 32) [v 1] 7 ;; .call (b + 28) [v 0, v 2, v 3] 7 ;;
  .call (b + 29) [v 0, v 4, v 5] 7 ;; .call (b + 30) [v 0, v 6] 7 ;; .set 0 (k 0)

/-- The time of the writer stage. -/
def sr2lakqntWT (nCT nG nS nT dIn : ℕ) : ℕ :=
  5 * nCT + sr2lakqntRsT nG + sr2lakqntPpT nS nT + sr2lakqntPaT dIn + 200

section W

variable {lim : Limits} {P : Program} {p b d : ℕ}

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem sr2lakqntW_meets (hp : P[p]? = some (sr2lakqntWBody b)) (l : List ℕ)
    (hct : P[b + 32]? = some (sr2lkrcBody l)) (hrs : P[b + 28]? = some (sr2lakqntRsBody (b + 21)))
    (hpp : P[b + 29]? = some (sr2lakqntPpBody (b + 21)))
    (hpa : P[b + 30]? = some (sr2lakqntPaBody (b + 21)))
    (hA : P[b + 21]? = some sr2lakqnAffBody) (hstd : Std lim) {μ : ℕ → ℤ}
    {LAY CT RS G PPS PPT PA : ℕ} (lay : Sr2lakLay) (hlay : Seg μ LAY (sr2lakqLay lay))
    (hLC : LAY + 8 ≤ CT) (hCR : CT + l.length ≤ RS)
    (hRG : RS + (sr2lakqnRsC lay).length ≤ G) (hGP : G + (sr2lakqnRsC lay).length ≤ PPS)
    (hPP : PPS + (lay.RL + lay.SP + lay.AP) ≤ PPT)
    (hPT : PPT + (lay.RT + lay.TP) ≤ PA) (hsA : PA + lay.dIn ≤ lim.space)
    (hl : ∀ x ∈ l, (x : ℤ) ≤ lim.word)
    (hWS : (lay.labS : ℤ) ≤ lim.word) (hWT : (lay.labT : ℤ) ≤ lim.word)
    (hd : d + 2 < lim.depth) :
    Meets lim P p d [(LAY : ℤ), (CT : ℤ), (RS : ℤ), (G : ℤ), (PPS : ℤ), (PPT : ℤ), (PA : ℤ)] μ
      (sr2lakqntWT l.length (sr2lakqnRsC lay).length (lay.RL + lay.SP + lay.AP)
        (lay.RT + lay.TP) lay.dIn)
      fun r μ' => r = 0 ∧ Seg μ' CT (l.map fun x : ℕ => (x : ℤ)) ∧
        (∀ i < (sr2lakqnRsC lay).length, μ' (RS + i) = (((sr2lakqnRsC lay).getD i 1 : ℕ) : ℤ)) ∧
        (∀ i < (sr2lakqnRsC lay).length, μ' (G + i) = 0) ∧
        (∀ i < lay.RL + lay.SP + lay.AP, μ' (PPS + i) = ((sr2lakqnPP (sr2lakqnRsS lay) i : ℕ) : ℤ)) ∧
        (∀ i < lay.RT + lay.TP, μ' (PPT + i) = ((sr2lakqnPP (sr2lakqnRsT lay) i : ℕ) : ℤ)) ∧
        (∀ i < lay.dIn, μ' (PA + i) = ((sr2lakqnPwA lay i : ℕ) : ℤ)) ∧
        ∀ x, (x < CT ∨ CT + l.length ≤ x) → (x < RS ∨ RS + (sr2lakqnRsC lay).length ≤ x) →
          (x < G ∨ G + (sr2lakqnRsC lay).length ≤ x) →
          (x < PPS ∨ PPS + (lay.RL + lay.SP + lay.AP) ≤ x) →
          (x < PPT ∨ PPT + (lay.RT + lay.TP) ≤ x) → (x < PA ∨ PA + lay.dIn ≤ x) → μ' x = μ x := by
  refine Meets.of_body hp ?_
  unfold sr2lakqntWBody sr2lakqntWT
  have hsw := hstd.space_le
  have hh : ∀ i < 28, μ (LAY + i) = (((sr2lakqHdr lay).getD i 0 : ℕ) : ℤ) :=
    fun i hi => sr2lakqep_hdr hlay hi
  have hH1 : μ (LAY + 1) = lay.dX := by rw [hh 1 (by norm_num)]; rfl
  have hH2 : μ (LAY + 2) = lay.dZ := by rw [hh 2 (by norm_num)]; rfl
  have hH3 : μ (LAY + 3) = lay.AP := by rw [hh 3 (by norm_num)]; rfl
  have hH4 : μ (LAY + 4) = lay.SP := by rw [hh 4 (by norm_num)]; rfl
  have hH5 : μ (LAY + 5) = lay.RL := by rw [hh 5 (by norm_num)]; rfl
  have hH6 : μ (LAY + 6) = lay.TP := by rw [hh 6 (by norm_num)]; rfl
  have hH7 : μ (LAY + 7) = lay.RT := by rw [hh 7 (by norm_num)]; rfl
  have hsL : LAY + 8 ≤ lim.space := by omega
  have hlen := sr2lakqntRs_len lay
  have hdI : lay.dIn = lay.dX + lay.dZ + (lay.AP + lay.SP + lay.RL) + (lay.TP + lay.RT) := rfl
  clear hp
  light_call (sr2lkrc_meets (dp := d + 1) hct (A := CT) (by omega) hsw hl) using sr2lakqntRsT
    with r1 μ1 ⟨h1, f1⟩
  have hd1 : ∀ i < 8, μ1 (LAY + i) = μ (LAY + i) := fun i hi => f1 _ (Or.inl (by omega))
  light_call (sr2lakqntRs_meets (d := d + 1) hrs hA hstd lay (by rw [hd1 1 (by omega)]; exact hH1)
    (by rw [hd1 2 (by omega)]; exact hH2) (by rw [hd1 3 (by omega)]; exact hH3)
    (by rw [hd1 4 (by omega)]; exact hH4) (by rw [hd1 5 (by omega)]; exact hH5)
    (by rw [hd1 6 (by omega)]; exact hH6) (by rw [hd1 7 (by omega)]; exact hH7)
    hsL hRG (by omega) (by omega)) using sr2lakqntRsT with r2 μ2 ⟨_, iR, iG, f2⟩
  have hd2 : ∀ i < 8, μ2 (LAY + i) = μ (LAY + i) := fun i hi => by
    rw [f2 _ (Or.inl (by omega)) (Or.inl (by omega)), hd1 i hi]
  light_call (sr2lakqntPp_meets (d := d + 1) hpp hA hstd lay (by rw [hd2 1 (by omega)]; exact hH1)
    (by rw [hd2 2 (by omega)]; exact hH2) (by rw [hd2 3 (by omega)]; exact hH3)
    (by rw [hd2 4 (by omega)]; exact hH4) (by rw [hd2 5 (by omega)]; exact hH5)
    (by rw [hd2 6 (by omega)]; exact hH6) (by rw [hd2 7 (by omega)]; exact hH7)
    hsL hPP (by omega) hWS hWT (by omega)) using sr2lakqntRsT with r3 μ3 ⟨_, iPS, iPT, f3⟩
  have hd3 : ∀ i < 8, μ3 (LAY + i) = μ (LAY + i) := fun i hi => by
    rw [f3 _ (Or.inl (by omega)) (Or.inl (by omega)), hd2 i hi]
  light_call (sr2lakqntPa_meets (d := d + 1) hpa hA hstd lay (by rw [hd3 1 (by omega)]; exact hH1)
    (by rw [hd3 2 (by omega)]; exact hH2) (by rw [hd3 3 (by omega)]; exact hH3)
    (by rw [hd3 4 (by omega)]; exact hH4) (by rw [hd3 5 (by omega)]; exact hH5)
    (by rw [hd3 6 (by omega)]; exact hH6) (by rw [hd3 7 (by omega)]; exact hH7)
    hsL hsA (by omega) (by omega)) using sr2lakqntRsT with r4 μ4 ⟨_, iPA, f4⟩
  light_set (0 : ℤ) using sr2lakqntRsT
  refine ⟨rfl, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_,
    fun i hi => ?_, fun x h1 h2 h3 h4 h5 h6 => ?_⟩
  · simp only [List.length_map] at hi
    show μ4 (CT + i) = _
    rw [f4 _ (Or.inl (by omega)), f3 _ (Or.inl (by omega)) (Or.inl (by omega)),
      f2 _ (Or.inl (by omega)) (Or.inl (by omega))]
    have := h1 i (by simpa using hi)
    simpa [List.getElem_map] using this
  · show μ4 (RS + i) = _
    rw [f4 _ (Or.inl (by omega)), f3 _ (Or.inl (by omega)) (Or.inl (by omega))]
    exact iR i hi
  · show μ4 (G + i) = _
    rw [f4 _ (Or.inl (by omega)), f3 _ (Or.inl (by omega)) (Or.inl (by omega))]
    exact iG i hi
  · show μ4 (PPS + i) = _
    rw [f4 _ (Or.inl (by omega))]
    exact iPS i hi
  · show μ4 (PPT + i) = _
    rw [f4 _ (Or.inl (by omega))]
    exact iPT i hi
  · show μ4 (PA + i) = _
    exact iPA i hi
  · show μ4 x = _
    rw [f4 x (by omega), f3 x (by omega) (by omega), f2 x (by omega) (by omega), f1 x (by omega)]

end W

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
# W16(a) affine kind RAM, class tests: the block loop of one code (`ModSr2LayAffineKindRamQNBlL`)

* `Sr2lakqnLib P b`: the library procedures at `P[b+1] … P[b+23]` (division, dot product, the
  per-block caller and everything below it, the block loop, `pw`, the odometer, the exponent
  table, the affine fill, the block sum, the equality test). `sr2lakqnLibL b` is that code, `sr2lakqn_lib_of`.
* `Sr2lakqnBW`: the word conditions of the blocks of one code.
* **`sr2lakqnBlL_meets`**: the block loop `P[b+17]` for code `c` returns `DP + Off nB`, where the
  area holds `Law nB = sr2lakqdLaw (sr2lakqdLB lay a' (sr2lakqbLaw lay (TbOf c) pre)) nB`
  (`a' β = a (blkTy β)`), and keeps the memory below `WS`.
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

/-! ## 1. The library -/

/-- Equality test, args `[x, y]`: returns `[x = y]`. -/
def sr2lakqnEqBody : Stmt :=
  .set 2 (k 0) ;; .ite (v 0 =' v 1) (.set 2 (k 1)) .skip ;; .set 0 (v 2)

theorem sr2lakqnEq_meets {lim : Limits} {P : Program} {p d : ℕ}
    (hp : P[p]? = some sr2lakqnEqBody) (hstd : Std lim) {μ : ℕ → ℤ} {x y : ℕ}
    (hx : (x : ℤ) ≤ lim.word) (hy : (y : ℤ) ≤ lim.word) :
    Meets lim P p d [(x : ℤ), (y : ℤ)] μ 30 fun r μ' =>
      r = (sr2lakqnB (decide (x = y)) : ℤ) ∧ μ' = μ := by
  refine Meets.of_body hp ?_
  unfold sr2lakqnEqBody
  have hc100 := hstd.const_le
  light_set (0 : ℤ)
  light_if h1 h2 : x = y
  · light_set (1 : ℤ)
    light_set (1 : ℤ)
    exact ⟨by simp [sr2lakqnB, h1], rfl⟩
  · light_set (0 : ℤ)
    exact ⟨by simp [sr2lakqnB, h2], rfl⟩

/-- The library code at `P[b+1] … P[b+22]`. -/
def sr2lakqnLibL (b : ℕ) : List Stmt :=
  [srDivNatBody, sr2lakqdDotBody, sr2lakqnBcBody (b + 4), sr2lakqnBbBody (b + 6) (b + 1) (b + 5),
    sr2lakqnBeBody (b + 7), sr2lakqnKeyBody (b + 2), sr2lakqnBlkBody (b + 8) (b + 9) (b + 10),
    sr2lakqnWsBody (b + 11) (b + 12) (b + 13) (b + 14) (b + 15), sr2lakqnEnumBody,
    sr2lakqdConvBody, sr2lakqnFrBody (b + 1), sr2lakqnCstBody, sr2lakqnFLBody (b + 16),
    sr2lakqnDLBody, sr2lakqnJLBody (b + 16), sr2lakqnFormBody (b + 1), sr2lakqnBlBody (b + 3),
    sr2lakqnPwBody, sr2lakqnIncBody, sr2lakqdExpBody (b + 1), sr2lakqnAffBody, sr2lakqnEsBody,
    sr2lakqnEqBody]

/-- The library procedures placed at `b + 1, …, b + 22`. -/
structure Sr2lakqnLib (P : Program) (b : ℕ) : Prop where
  div : P[b + 1]? = some srDivNatBody
  dot : P[b + 2]? = some sr2lakqdDotBody
  bc : P[b + 3]? = some (sr2lakqnBcBody (b + 4))
  bb : P[b + 4]? = some (sr2lakqnBbBody (b + 6) (b + 1) (b + 5))
  be : P[b + 5]? = some (sr2lakqnBeBody (b + 7))
  key : P[b + 6]? = some (sr2lakqnKeyBody (b + 2))
  blk : P[b + 7]? = some (sr2lakqnBlkBody (b + 8) (b + 9) (b + 10))
  ws : P[b + 8]? = some (sr2lakqnWsBody (b + 11) (b + 12) (b + 13) (b + 14) (b + 15))
  enum : P[b + 9]? = some sr2lakqnEnumBody
  conv : P[b + 10]? = some sr2lakqdConvBody
  fr : P[b + 11]? = some (sr2lakqnFrBody (b + 1))
  cst : P[b + 12]? = some sr2lakqnCstBody
  fl : P[b + 13]? = some (sr2lakqnFLBody (b + 16))
  dl : P[b + 14]? = some sr2lakqnDLBody
  jl : P[b + 15]? = some (sr2lakqnJLBody (b + 16))
  form : P[b + 16]? = some (sr2lakqnFormBody (b + 1))
  bl : P[b + 17]? = some (sr2lakqnBlBody (b + 3))
  pw : P[b + 18]? = some sr2lakqnPwBody
  inc : P[b + 19]? = some sr2lakqnIncBody
  exp : P[b + 20]? = some (sr2lakqdExpBody (b + 1))
  aff : P[b + 21]? = some sr2lakqnAffBody
  es : P[b + 22]? = some sr2lakqnEsBody
  eq : P[b + 23]? = some sr2lakqnEqBody

theorem sr2lakqn_libL_length (b : ℕ) : (sr2lakqnLibL b).length = 23 := rfl

theorem sr2lakqn_lib_of {P : Program} {b : ℕ}
    (h : ∀ j < 23, P[b + 1 + j]? = (sr2lakqnLibL b)[j]?) : Sr2lakqnLib P b := by
  have e : ∀ j < 23, P[b + (j + 1)]? = (sr2lakqnLibL b)[j]? := fun j hj => by
    rw [← h j hj, show b + 1 + j = b + (j + 1) by omega]
  exact ⟨e 0 (by norm_num), e 1 (by norm_num), e 2 (by norm_num), e 3 (by norm_num),
    e 4 (by norm_num), e 5 (by norm_num), e 6 (by norm_num), e 7 (by norm_num), e 8 (by norm_num),
    e 9 (by norm_num), e 10 (by norm_num), e 11 (by norm_num), e 12 (by norm_num),
    e 13 (by norm_num), e 14 (by norm_num), e 15 (by norm_num), e 16 (by norm_num),
    e 17 (by norm_num), e 18 (by norm_num), e 19 (by norm_num), e 20 (by norm_num),
    e 21 (by norm_num), e 22 (by norm_num)⟩

/-! ## 2. The block coefficients and the DP laws of a code -/

/-- The coefficient of block `β`: `a (blkTy β)`. -/
def sr2lakqnAB (lay : Sr2lakLay) (a : ℕ → ℤ) (β : ℕ) : ℤ := a (lay.blkTy β)

/-- The DP law of code `c` after `β` blocks. -/
def sr2lakqnLwC (lay : Sr2lakLay) (a : ℕ → ℤ) (pre : List ℕ) (c : ℕ) : ℕ → ℕ → ℕ :=
  sr2lakqdLaw (sr2lakqdLB lay (sr2lakqnAB lay a) (sr2lakqbLaw lay (sr2lagTbOf lay c) pre))

/-- The shift of block `β` as stored in the type row. -/
theorem sr2lakqn_sh_eq (lay : Sr2lakLay) (a : ℕ → ℤ) (β : ℕ) :
    sr2lakqdSh lay (sr2lakqnAB lay a) β = (a (lay.blkTy β)).natAbs * sr2lakqnSpan (lay.ty β) :=
  rfl

/-- **The word conditions** of the blocks of code `c`. -/
structure Sr2lakqnBW (lim : Limits) (lay : Sr2lakLay) (a : ℕ → ℤ) (pre : List ℕ) (c WE WC : ℕ) :
    Prop where
  ws : ∀ β < lay.nB, ((sr2lakqnWsW (sr2lakqnWPOf lay (sr2lagTbOf lay c) pre β) (sr2lagRad lay)
      (lay.off (·.nF) β * lay.dX) (sr2lagOffP lay + lay.off (·.rho) β * lay.dIn) : ℕ) : ℤ) +
      lim.space ≤ lim.word
  key : ∀ β < lay.nB, ((sr2lagOffOF lay + sr2lagOFoff lay β + 2 ^ ((lay.ty β).ap + (lay.ty β).tp) *
      (1 + (lay.ty β).nO) + 2 ^ ((lay.ty β).ap + (lay.ty β).tp) : ℕ) : ℤ) + lim.space ≤ lim.word
  aa : ∀ β < lay.nB, ((2 * (a (lay.blkTy β)).natAbs : ℕ) : ℤ) + lim.space ≤ lim.word
  we : ∀ β < lay.nB, sr2lakqnPR (lay.ty β) * ∏ k ∈ range (sr2lakqnNC (lay.ty β)),
      sr2lakqnEW (sr2lakqnWsE (sr2lakqnWPOf lay (sr2lagTbOf lay c) pre β)) k ≤ WE
  wew : (WE : ℤ) + lim.space ≤ lim.word
  wc : ∀ β < lay.nB, ∀ y, sr2lakqnLwC lay a pre c (β + 1) y ≤ WC
  wcw : (WC : ℤ) + lim.space ≤ lim.word
  pr : ∀ β < lay.nB, (sr2lakqnPR (lay.ty β) : ℤ) ≤ lim.word

/-- The time of block `β` of code `c`. -/
noncomputable def sr2lakqnBcLTc (lay : Sr2lakLay) (a : ℕ → ℤ) (pre : List ℕ) (c β : ℕ) : ℕ :=
  sr2lakqnBcLT (sr2lakqnWPOf lay (sr2lagTbOf lay c) pre β) (sr2lagRad lay)
    (sr2lakqnPR (lay.ty β)) (sr2lakqnNC (lay.ty β)) (sr2lakqnSpan (lay.ty β))
    (sr2lakqnLenB (sr2lakqdSh lay (sr2lakqnAB lay a)) β)
    ((a (lay.blkTy β)).natAbs * sr2lakqnSpan (lay.ty β))

/-! ## 3. The block loop of a code -/

section L

variable {lim : Limits} {P : Program} {b d : ℕ}

set_option maxHeartbeats 40000000 in
/-- **The block loop of code `c`.** -/
theorem sr2lakqnBlL_meets (hL : Sr2lakqnLib P b) (hstd : Std lim)
    (lay : Sr2lakLay) (nb : ℕ) (tys : ℕ → Sr2lakTy) (a : ℕ → ℤ) (pre : List ℕ) (c : ℕ)
    {μ : ℕ → ℤ} {CT LAY G FR PWA POW WS LAW DP NP WE WC BT : ℕ}
    (hg : ∀ β < lay.nB, lay.blkTy β < nb) (htys : lay.tys = tys)
    (hJT : lay.JT ≤ lay.dX + lay.SP)
    (hLAY : Seg μ LAY (sr2lakqLay lay))
    (hCT : Seg μ CT ((sr2lakqnCT nb tys a).map fun x : ℕ => (x : ℤ)))
    (hG : ∀ k < (sr2lakqnRsC lay).length, μ (G + k) = sr2lakqnDg lay c k)
    (hPW : ∀ i < lay.dIn, μ (PWA + i) = ((sr2lakqbPw lay (sr2lagTbOf lay c) i).val : ℤ))
    (hPOW : ∀ i < NP, μ (POW + i) = ((2 ^ i : ℕ) : ℤ))
    (hNP : ∀ β < lay.nB, (lay.ty β).ap + (lay.ty β).tp < NP)
    (hFR : Sr2lcDigitsAt μ FR pre) (hlt : ∀ x ∈ pre, x < sr2lagRad lay)
    (hD0 : μ DP = 1)
    (hLw : LAY + (sr2lakqLay lay).length ≤ WS) (hCw : CT + (sr2lakqnCT nb tys a).length ≤ WS)
    (hGP : G + (sr2lakqnRsC lay).length ≤ POW) (hPWw : PWA + lay.dIn ≤ WS)
    (hPOWw : POW + NP ≤ WS) (hFRw : FR + pre.length ≤ WS)
    (hWS : ∀ β < lay.nB, WS + 3 * sr2lakqnNC (lay.ty β) ≤ LAW)
    (hLAW : ∀ β < lay.nB, LAW + sr2lakqnSpan (lay.ty β) + 1 ≤ DP) (hWSD : WS ≤ DP)
    (hsp : DP + sr2lakqnOffB (sr2lakqdSh lay (sr2lakqnAB lay a)) lay.nB +
      sr2lakqnLenB (sr2lakqdSh lay (sr2lakqnAB lay a)) lay.nB ≤ lim.space)
    (hW : Sr2lakqnBW lim lay a pre c WE WC)
    (hBT : ∀ β < lay.nB, sr2lakqnBcLTc lay a pre c β ≤ BT)
    (hd : d + 10 < lim.depth) :
    Meets lim P (b + 17) d [(CT : ℤ), (LAY : ℤ), (G : ℤ), (FR : ℤ), (pre.length : ℤ), (PWA : ℤ),
        (POW : ℤ), (WS : ℤ), (LAW : ℤ), 0,
        ((sr2lagOffFF lay + (sr2lagTbOf lay c).lsR * sr2lagFFW lay : ℕ) : ℤ),
        ((sr2lagOffFF lay + (sr2lagTbOf lay c).lsD * sr2lagFFW lay : ℕ) : ℤ),
        (sr2lakqnB (decide ((sr2lagTbOf lay c).lsD = (sr2lagTbOf lay c).lsR)) : ℤ),
        (lay.nB : ℤ), 0, (DP : ℤ), 1, 0] μ
      (sr2lakqnBlT lay.nB BT) fun r μ' =>
        r = ((DP + sr2lakqnOffB (sr2lakqdSh lay (sr2lakqnAB lay a)) lay.nB : ℕ) : ℤ) ∧
        (∀ x < WS, μ' x = μ x) ∧
        ∀ y < sr2lakqnLenB (sr2lakqdSh lay (sr2lakqnAB lay a)) lay.nB,
          μ' (DP + sr2lakqnOffB (sr2lakqdSh lay (sr2lakqnAB lay a)) lay.nB + y) =
            sr2lakqnLwC lay a pre c lay.nB y := by
  set Sh := sr2lakqdSh lay (sr2lakqnAB lay a) with hSh
  have hLl := sr2lakqk_lay_len lay
  have hCl := sr2lakqn_ct_length nb tys a
  have hCO : 18 * nb ≤ sr2lakqnCO nb tys nb := Nat.le_add_right _ _
  refine sr2lakqnBl_meets (iBc := b + 3) hL.bl hstd lay.blkTy Sh (sr2lakqnLwC lay a pre c)
    (fun β hβ => (sr2lakqn_blk_facts hLAY hβ).1)
    (fun β hβ => by
      have := (sr2lakqn_row_facts hCT (hg β hβ) (show lay.ty β = tys (lay.blkTy β) by
        rw [← htys]; rfl)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
      rw [this, hSh, sr2lakqn_sh_eq])
    (fun β hβ => by clear * - hβ hLw hLl; omega)
    (fun β hβ => by have := hg β hβ; clear * - this hCw hCl hCO; omega)
    (fun x hx => by
      have hx0 : x = 0 := by unfold sr2lakqnLenB at hx; simpa using hx
      subst hx0
      rw [Nat.add_zero, hD0]; rfl)
    hsp hWSD ?_ (by omega)
  intro β hβ μ' hlow hDβ
  have hgβ := hg β hβ
  have hO1 := sr2lakqn_offB_succ Sh β
  have hL1 := sr2lakqn_lenB_succ Sh β
  have hmono := sr2lakqn_offB_mono Sh (show β + 1 ≤ lay.nB by omega)
  rw [hO1, hL1] at hmono
  have hShβ : Sh β = (a (lay.blkTy β)).natAbs * sr2lakqnSpan (lay.ty β) := rfl
  have hLAWβ := hLAW β hβ
  have hWSβ := hWS β hβ
  have e13 : ((DP + sr2lakqnOffB Sh β : ℕ) : ℤ) + ((sr2lakqnLenB Sh β : ℕ) : ℤ) =
      ((DP + sr2lakqnOffB Sh β + sr2lakqnLenB Sh β : ℕ) : ℤ) := by push_cast; ring
  rw [e13]
  have hstep := fun y => sr2lakqn_dp_step lay (sr2lakqnAB lay a)
    (sr2lakqbLaw lay (sr2lagTbOf lay c) pre) β y
  have hm := sr2lakqnBcL_meets (p := b + 3) (iBb := b + 4) (iBe := b + 5) (iKey := b + 6)
    (iDot := b + 2) (iBlk := b + 7) (iWs := b + 8) (iEnum := b + 9) (iConv := b + 10)
    (iFr := b + 11) (iCst := b + 12) (iFL := b + 13) (iDL := b + 14) (iJL := b + 15)
    (iForm := b + 16) (iDiv := b + 1) (d := d + 1) hL.bc hL.bb hL.be hL.key hL.dot hL.blk hL.ws
    hL.enum hL.conv hL.fr hL.cst hL.fl hL.dl hL.jl hL.form hL.div hstd lay nb tys a pre c β
    (μ := μ') (CT := CT) (LAY := LAY) (G := G) (FR := FR) (PWA := PWA) (POW := POW) (WS := WS)
    (LAW := LAW) (OLD := DP + sr2lakqnOffB Sh β) (LEN := sr2lakqnLenB Sh β)
    (NEW := DP + sr2lakqnOffB Sh β + sr2lakqnLenB Sh β) (NP := NP) (WE := WE) (WC := WC)
    hβ hgβ htys hJT
    (fun i hi => by rw [hlow _ (by clear * - hi hLw; omega)]; exact hLAY i hi)
    (fun i hi => by
      rw [hlow _ (by simp only [List.length_map] at hi; clear * - hi hCw; omega)]; exact hCT i hi)
    (fun k hk => by rw [hlow _ (by clear * - hk hGP hPOWw; omega)]; exact hG k hk)
    (fun i hi => by rw [hlow _ (by clear * - hi hPWw; omega)]; exact hPW i hi)
    (fun i hi => by rw [hlow _ (by clear * - hi hPOWw; omega)]; exact hPOW i hi)
    (hNP β hβ)
    (fun s hs => by rw [hlow _ (by clear * - hs hFRw; omega)]; exact hFR s hs) hlt
    (sr2lakqnLwC lay a pre c β) hDβ hLw hCw hGP hPWw hPOWw hFRw hWSβ
    (by clear * - hLAWβ; omega) le_rfl
    (by rw [← hShβ]; clear * - hmono hsp; omega)
    (hW.ws β hβ) (hW.key β hβ) (hW.aa β hβ) (hW.we β hβ) hW.wew
    (fun y => by
      have := hstep y
      rw [show (((sr2lakqdSh lay (sr2lakqnAB lay a) β : ℕ) : ℤ)) =
        (((a (lay.blkTy β)).natAbs * sr2lakqnSpan (lay.ty β) : ℕ) : ℤ) from rfl] at this
      unfold sr2lakqnLwC
      rw [show sr2lakqnSpan (lay.ty β) + 1 = sr2lakqdSp lay β + 1 from rfl,
        show sr2lakqnAB lay a β = a (lay.blkTy β) from rfl] at *
      rw [this]
      exact hW.wc β hβ y)
    hW.wcw (hW.pr β hβ) (by omega)
  refine (hm.mono (hBT β hβ) ?_)
  rintro r μ'' ⟨hnew, hfr⟩
  refine ⟨fun x hx => hfr x (Or.inl hx), fun y hy => ?_⟩
  rw [hL1] at hy
  rw [hnew y (by rw [← hShβ]; exact hy)]
  have := hstep y
  unfold sr2lakqnLwC
  rw [← this]
  rfl

end L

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
# W16(a) affine kind RAM, class tests: the body of one code in the class (`ModSr2LayAffineKindRamQNPcB`)

`sr2lakqnPcBBody b` runs, for a code of the
class: the fixed-frame bases `FFR = OffFF + lsR·FFW`, `FFD = OffFF + lsD·FFW`, `BF = [lsD = lsR]`,
the `pw` vector (`sr2lakqnPw`), the weight `M + labS·labT·μ(lsD, ltD)`, `DP[0] := 1`, the block
loop, the dot product with the exponent table, and returns `weight · Σ_x EXP[x]·LAW[x]`.
The contract **`sr2lakqnPcB_meets`** takes the block loop as a hypothesis (CPS).

Args (28): `0 CT, 1 LAY, 2 G, 3 FR, 4 LP, 5 PWA, 6 POW, 7 WS, 8 LAW, 9 DP, 10 MT, 11 PPS,
12 PPT, 13 PA, 14 EXP, 15 XM1, 16 p, 17 lsR, 18 lsD, 19 ltR, 20 ltD, 21 zk, 22 zx, 23 b1, 24 b2,
25 dZ+dX, 26 nT, 27 nS`. Locals: `28 FFR, 29 FFD, 30 BF, 31 sink, 32 weight, 33 LAST, 34 S`.
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

/-- The body of a code of the class. -/
def sr2lakqnPcBBody (b : ℕ) : Stmt :=
  .set 28 (M (v 1 +' k 14) +' v 17 *' M (v 1 +' k 20)) ;;
  .set 29 (M (v 1 +' k 14) +' v 18 *' M (v 1 +' k 20)) ;;
  .call (b + 23) [v 18, v 17] 30 ;;
  .call (b + 18) [M (v 1 +' k 11), v 25, v 13, v 2, v 26 +' v 27, v 5] 31 ;;
  .set 32 (M (v 10 +' M (v 1 +' k 18) *' M (v 1 +' k 19)) +'
    M (v 1 +' k 18) *' M (v 1 +' k 19) *' M (v 10 +' v 18 *' M (v 1 +' k 19) +' v 20)) ;;
  .store (v 9) (k 1) ;;
  .call (b + 17) [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, k 0, v 28, v 29, v 30, M (v 1), k 0,
    v 9, k 1, k 0] 33 ;;
  .call (b + 2) [v 14, v 33, v 15] 34 ;;
  .set 0 (v 32 *' v 34)

/-- The memory before the block loop. -/
def sr2lakqnPcMem (μ : ℕ → ℤ) (n0 DEL : ℕ) (g pa : ℕ → ℕ) (PWA dIn DP : ℕ) : ℕ → ℤ :=
  Function.update (sr2lakqnArr (sr2lakqnGv n0 DEL g pa) PWA dIn μ) DP 1

/-- The time of the body, given the block loop time. -/
def sr2lakqnPcBT (dIn XM1 TBl : ℕ) : ℕ :=
  sr2lakqnPwT dIn + TBl + sr2lakqdDotT XM1 + 400

section B

variable {lim : Limits} {P : Program} {q b d : ℕ}

set_option maxHeartbeats 16000000 in
theorem sr2lakqnPcB_meets (hp : P[q]? = some (sr2lakqnPcBBody b))
    (hL : Sr2lakqnLib P b) (hstd : Std lim) {μ : ℕ → ℤ}
    {CT LAY G FR LP PWA POW WS LAW DP MT PPS PPT PA EXP XM1 pp lsR lsD ltR ltD zk zx b1 b2 o nT
      nS : ℕ}
    {nB dIn OffFF labS labT FFW M mu0 K LAST TBl WD : ℕ} (g pa ex lw : ℕ → ℕ)
    (hH0 : μ LAY = nB) (hH11 : μ (LAY + 11) = dIn) (hH14 : μ (LAY + 14) = OffFF)
    (hH18 : μ (LAY + 18) = labS) (hH19 : μ (LAY + 19) = labT) (hH20 : μ (LAY + 20) = FFW)
    (hM : μ (MT + labS * labT) = M) (hmu : μ (MT + lsD * labT + ltD) = mu0)
    (hGk : ∀ k < K, μ (G + k) = g k) (hg17 : ∀ k < K, g k < 17)
    (hPA : ∀ i < dIn, μ (PA + i) = pa i) (hpa : ∀ i < dIn, pa i < K)
    (hpaD : ∀ i < dIn, o ≤ i → pa i + (nT + nS) < K)
    (hEX : ∀ x < XM1, μ (EXP + x) = ex x)
    (hdG : G + K ≤ PWA ∨ PWA + dIn ≤ G) (hdP : PA + dIn ≤ PWA ∨ PWA + dIn ≤ PA)
    (hdE : EXP + XM1 ≤ PWA ∨ PWA + dIn ≤ EXP)
    (hdL : LAY + 21 ≤ PWA ∨ PWA + dIn ≤ LAY)
    (hdM : MT + labS * labT + 1 ≤ PWA ∨ PWA + dIn ≤ MT)
    (hGw : G + K ≤ WS) (hPAw : PA + dIn ≤ WS) (hPWw : PWA + dIn ≤ WS) (hEw : EXP + XM1 ≤ WS)
    (hLw : LAY + 21 ≤ WS) (hMw : MT + labS * labT + 1 ≤ WS) (hWD : WS ≤ DP)
    (hlsD : lsD < labS) (hltD : ltD < labT)
    (hsp : DP < lim.space) (hlw : ((lsR + lsD : ℕ) : ℤ) ≤ lim.word)
    (hFw : ((OffFF + lsR * FFW + OffFF + lsD * FFW : ℕ) : ℤ) + lim.space ≤ lim.word)
    (hWw : ((M + labS * labT * mu0 + labS * labT : ℕ) : ℤ) ≤ lim.word)
    (hDw : ((nT + nS + o : ℕ) : ℤ) ≤ lim.word)
    (hSW : ∑ x ∈ range XM1, ex x * lw x ≤ WD) (hWDw : (WD : ℤ) + lim.space ≤ lim.word)
    (hRw : (((M + labS * labT * mu0) * ∑ x ∈ range XM1, ex x * lw x : ℕ) : ℤ) ≤ lim.word)
    (hBl : Meets lim P (b + 17) (d + 1) [(CT : ℤ), (LAY : ℤ), (G : ℤ), (FR : ℤ), (LP : ℤ),
        (PWA : ℤ), (POW : ℤ), (WS : ℤ), (LAW : ℤ), 0, ((OffFF + lsR * FFW : ℕ) : ℤ),
        ((OffFF + lsD * FFW : ℕ) : ℤ), (sr2lakqnB (decide (lsD = lsR)) : ℤ), (nB : ℤ), 0,
        (DP : ℤ), 1, 0] (sr2lakqnPcMem μ o (nT + nS) g pa PWA dIn DP) TBl fun r μ' =>
          r = (LAST : ℤ) ∧ (∀ x < WS, μ' x = sr2lakqnPcMem μ o (nT + nS) g pa PWA dIn DP x) ∧
          (∀ y < XM1, μ' (LAST + y) = lw y) ∧ LAST + XM1 ≤ lim.space)
    (hd : d + 2 < lim.depth) :
    Meets lim P q d [(CT : ℤ), (LAY : ℤ), (G : ℤ), (FR : ℤ), (LP : ℤ), (PWA : ℤ), (POW : ℤ),
        (WS : ℤ), (LAW : ℤ), (DP : ℤ), (MT : ℤ), (PPS : ℤ), (PPT : ℤ), (PA : ℤ), (EXP : ℤ),
        (XM1 : ℤ), (pp : ℤ), (lsR : ℤ), (lsD : ℤ), (ltR : ℤ), (ltD : ℤ), (zk : ℤ), (zx : ℤ),
        (b1 : ℤ), (b2 : ℤ), (o : ℤ), (nT : ℤ), (nS : ℤ)] μ (sr2lakqnPcBT dIn XM1 TBl)
      fun r μ' => r = (((M + labS * labT * mu0) * ∑ x ∈ range XM1, ex x * lw x : ℕ) : ℤ) ∧
        ∀ x < WS, (x < PWA ∨ PWA + dIn ≤ x) → μ' x = μ x := by
  refine Meets.of_body hp ?_
  unfold sr2lakqnPcBBody sr2lakqnPcBT
  have hsw := hstd.space_le
  have hc100 := hstd.const_le
  have a0 : ((LAY : ℤ)).toNat = LAY := by omega
  have a11 : ((LAY : ℤ) + 11).toNat = LAY + 11 := by omega
  have a14 : ((LAY : ℤ) + 14).toNat = LAY + 14 := by omega
  have a18 : ((LAY : ℤ) + 18).toNat = LAY + 18 := by omega
  have a19 : ((LAY : ℤ) + 19).toNat = LAY + 19 := by omega
  have a20 : ((LAY : ℤ) + 20).toNat = LAY + 20 := by omega
  have hFF0 : (0 : ℤ) ≤ (lsR : ℤ) * FFW := by positivity
  have hFF1 : (0 : ℤ) ≤ (lsD : ℤ) * FFW := by positivity
  have hFw' : ((OffFF : ℤ) + lsR * FFW) + (OffFF + lsD * FFW) + lim.space ≤ lim.word := by
    push_cast at hFw; linarith
  clear hp
  light_set ((OffFF + lsR * FFW : ℕ) : ℤ) using a14, a20, hH14, hH20
  light_set ((OffFF + lsD * FFW : ℕ) : ℤ) using a14, a20, hH14, hH20
  light_call (sr2lakqnEq_meets (d := d + 1) (x := lsD) (y := lsR) hL.eq hstd
    (by push_cast at hlw; omega) (by push_cast at hlw; omega)) with r1 μ1 ⟨rfl, hμ1⟩
  subst μ1
  have hsG : G + K ≤ lim.space := by omega
  have hsP : PA + dIn ≤ lim.space := by omega
  have hsO : PWA + dIn ≤ lim.space := by omega
  have hDw' : ((nT + nS : ℕ) : ℤ) ≤ lim.word := by push_cast at hDw ⊢; omega
  have hn0 : (o : ℤ) ≤ lim.word := by push_cast at hDw; omega
  light_call (sr2lakqnPw_meets (d := d + 1) (n := dIn) (n0 := o) (PA := PA) (G := G)
    (DEL := nT + nS) (OUT := PWA) (K := K) hL.pw hstd g pa hGk hg17 hPA hpa hpaD hdG hdP hsG hsP
    hsO hDw' hn0) using a11, hH11 with r2 μ2 ⟨rfl, rfl⟩
  set μ2 := sr2lakqnArr (sr2lakqnGv o (nT + nS) g pa) PWA dIn μ with hμ2
  have e2 : ∀ x, (x < PWA ∨ PWA + dIn ≤ x) → μ2 x = μ x := fun x hx =>
    sr2lakqn_arr_out _ _ _ _ _ hx
  have g0 : μ2 LAY = nB := by rw [e2 _ (by omega), hH0]
  have g18 : μ2 (LAY + 18) = labS := by rw [e2 _ (by omega), hH18]
  have g19 : μ2 (LAY + 19) = labT := by rw [e2 _ (by omega), hH19]
  have gM : μ2 (MT + labS * labT) = M := by rw [e2 _ (by omega), hM]
  have hlsD' : lsD * labT + ltD < labS * labT := by
    have : lsD * labT + ltD < (lsD + 1) * labT := by rw [Nat.succ_mul]; omega
    have : (lsD + 1) * labT ≤ labS * labT := Nat.mul_le_mul_right _ hlsD
    omega
  have gmu : μ2 (MT + lsD * labT + ltD) = mu0 := by rw [e2 _ (by omega), hmu]
  have aM : ((MT : ℤ) + (labS : ℤ) * (labT : ℤ)).toNat = MT + labS * labT := by
    rw [show (MT : ℤ) + (labS : ℤ) * (labT : ℤ) = ((MT + labS * labT : ℕ) : ℤ) by push_cast; ring]
    exact Int.toNat_natCast _
  have amu : ((MT : ℤ) + (lsD : ℤ) * (labT : ℤ) + (ltD : ℤ)).toNat = MT + lsD * labT + ltD := by
    rw [show (MT : ℤ) + (lsD : ℤ) * (labT : ℤ) + (ltD : ℤ) = ((MT + lsD * labT + ltD : ℕ) : ℤ) by
      push_cast; ring]
    exact Int.toNat_natCast _
  have gM' : μ2 ((MT : ℤ) + (labS : ℤ) * (labT : ℤ)).toNat = M := by rw [aM, gM]
  have gmu' : μ2 ((MT : ℤ) + (lsD : ℤ) * (labT : ℤ) + (ltD : ℤ)).toNat = mu0 := by rw [amu, gmu]
  have hST : (0 : ℤ) ≤ (labS : ℤ) * labT := by positivity
  have hSTm : (0 : ℤ) ≤ (labS : ℤ) * labT * mu0 := by positivity
  have hDL : (0 : ℤ) ≤ (lsD : ℤ) * labT := by positivity
  have hDL2 : (lsD : ℤ) * labT + ltD < (labS : ℤ) * labT := by exact_mod_cast hlsD'
  have hMw : (MT : ℤ) + labS * labT + 1 ≤ lim.space := by
    have : MT + labS * labT + 1 ≤ lim.space := by omega
    exact_mod_cast this
  push_cast at hWw
  light_set (((M + labS * labT * mu0 : ℕ) : ℕ) : ℤ) using a18, a19, g18, g19, gM', gmu'
  light_store DP (1 : ℤ)
  have hpm : Function.update μ2 DP 1 = sr2lakqnPcMem μ o (nT + nS) g pa PWA dIn DP := rfl
  rw [hpm]
  have g0' : sr2lakqnPcMem μ o (nT + nS) g pa PWA dIn DP LAY = nB := by
    unfold sr2lakqnPcMem; rw [Function.update_of_ne (by omega)]; exact g0
  light_call hBl using a0, g0' with r4 μ4 ⟨rfl, hlow4, hlw4, hsp4⟩
  have hex4 : ∀ x < XM1, μ4 (EXP + x) = ex x := fun x hx => by
    rw [hlow4 _ (by omega)]
    unfold sr2lakqnPcMem
    rw [Function.update_of_ne (by omega), sr2lakqn_arr_out _ _ _ _ _ (by omega), hEX x hx]
  light_call (sr2lakqdDot_meets (d := d + 1) (A := EXP) (B := LAST) (n := XM1) (W := WD) hL.dot
    hstd ex lw hex4 hlw4 (by omega) hsp4 hSW hWDw) with r5 μ5 ⟨rfl, rfl⟩
  have hRw' : ((M + labS * labT * mu0 : ℕ) : ℤ) * ((∑ x ∈ range XM1, ex x * lw x : ℕ) : ℤ) ≤
      lim.word := by rw [← Nat.cast_mul]; exact hRw
  have hRw'' := hRw
  push_cast at hRw''
  have hR0 : (0 : ℤ) ≤ ((M + labS * labT * mu0 : ℕ) : ℤ) * ((∑ x ∈ range XM1, ex x * lw x : ℕ) : ℤ) :=
    by positivity
  have hR0' : (0 : ℤ) ≤ ((M : ℤ) + labS * labT * mu0) * ∑ x ∈ range XM1, (ex x : ℤ) * (lw x : ℤ) :=
    by positivity
  light_set (((M + labS * labT * mu0 : ℕ) : ℤ) * ((∑ x ∈ range XM1, ex x * lw x : ℕ) : ℤ))
  refine ⟨?_, fun x hx hx' => ?_⟩
  · simp [frame, setLocal]
  dsimp only
  rw [hlow4 x hx]
  unfold sr2lakqnPcMem
  rw [Function.update_of_ne (by omega), sr2lakqn_arr_out _ _ _ _ _ hx']

end B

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
# W16(a) affine kind RAM, class tests: the class test of one code (`ModSr2LayAffineKindRamQNPcA`)

`sr2lakqnPcABody b` computes, from the code digits
at `G` and the prefix-product tables `PPS` (source labels) and `PPT` (target labels), the labels
`lsR, lsD, ltR, ltD` and the digit square sums `zk, zx` of `dk, dx` (six dot products), the bits
`b1 = [lsD = lsR]·[zx = 0]`, `b2 = [ltD = ltR]·[zk = 0]`, and then: returns `0` if `b1 b2 = 1`
(the own description), else calls the body `P[b+24]` (`sr2lakqnPcBBody`) if `b1 = p`, else
returns `0`. Contract **`sr2lakqnPcA_meets`** (CPS on the body).

Args (17): `0 CT, 1 LAY, 2 G, 3 FR, 4 LP, 5 PWA, 6 POW, 7 WS, 8 LAW, 9 DP, 10 MT, 11 PPS,
12 PPT, 13 PA, 14 EXP, 15 XM1, 16 p`. Locals `17 lsR, 18 lsD, 19 ltR, 20 ltD, 21 zk, 22 zx,
23 b1, 24 b2, 25 dZ+dX, 26 nT = RT+TP, 27 nS = RL+SP+AP, 28 temp`.
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

/-- The class test of one code. -/
def sr2lakqnPcABody (b : ℕ) : Stmt :=
  .set 25 (M (v 1 +' k 2) +' M (v 1 +' k 1)) ;;
  .set 26 (M (v 1 +' k 7) +' M (v 1 +' k 6)) ;;
  .set 27 (M (v 1 +' k 5) +' M (v 1 +' k 4) +' M (v 1 +' k 3)) ;;
  .call (b + 2) [v 2 +' v 25 +' v 26, v 11, v 27] 17 ;;
  .call (b + 2) [v 2 +' v 25 +' v 26 +' v 26 +' v 27, v 11, v 27] 18 ;;
  .call (b + 2) [v 2 +' v 25, v 12, v 26] 19 ;;
  .call (b + 2) [v 2 +' v 25 +' v 26 +' v 27, v 12, v 26] 20 ;;
  .call (b + 2) [v 2, v 2, M (v 1 +' k 2)] 21 ;;
  .call (b + 2) [v 2 +' M (v 1 +' k 2), v 2 +' M (v 1 +' k 2), M (v 1 +' k 1)] 22 ;;
  .call (b + 23) [v 18, v 17] 23 ;;
  .call (b + 23) [v 22, k 0] 28 ;;
  .set 23 (v 23 *' v 28) ;;
  .call (b + 23) [v 20, v 19] 24 ;;
  .call (b + 23) [v 21, k 0] 28 ;;
  .set 24 (v 24 *' v 28) ;;
  .call (b + 26) [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9, v 10, v 11, v 12, v 13,
    v 14, v 15, v 16, v 17, v 18, v 19, v 20, v 21, v 22, v 23, v 24, v 25, v 26, v 27] 0

/-- The branch on the class bits (a fresh frame). -/
def sr2lakqnPcCBody (b : ℕ) : Stmt :=
  .ite (v 23 *' v 24 =' k 1) (.set 0 (k 0))
    (.ite (v 23 =' v 16)
      (.call (b + 24) [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9, v 10, v 11, v 12, v 13,
        v 14, v 15, v 16, v 17, v 18, v 19, v 20, v 21, v 22, v 23, v 24, v 25, v 26, v 27] 0)
      (.set 0 (k 0)))

/-- The time of the class test, given the body time. -/
def sr2lakqnPcAT (dZ dX nT nS TB : ℕ) : ℕ := TB + 25 * (2 * nS + 2 * nT + dZ + dX) + 900

section C

variable {lim : Limits} {P : Program} {q b d : ℕ}

set_option maxHeartbeats 8000000 in
theorem sr2lakqnPcC_meets (hp : P[q]? = some (sr2lakqnPcCBody b)) (hstd : Std lim)
    {μ : ℕ → ℤ} {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 pp x17 x18 x19 x20 x21
      x22 b1 b2 x25 x26 x27 TB VAL : ℕ} {R : (ℕ → ℤ) → Prop}
    (hb1 : b1 ≤ 1) (hb2 : b2 ≤ 1) (hpw : (pp : ℤ) ≤ lim.word) (hR0 : R μ)
    (hB : ¬ b1 * b2 = 1 → b1 = pp →
      Meets lim P (b + 24) (d + 1) [(x0 : ℤ), (x1 : ℤ), (x2 : ℤ), (x3 : ℤ), (x4 : ℤ), (x5 : ℤ),
        (x6 : ℤ), (x7 : ℤ), (x8 : ℤ), (x9 : ℤ), (x10 : ℤ), (x11 : ℤ), (x12 : ℤ), (x13 : ℤ),
        (x14 : ℤ), (x15 : ℤ), (pp : ℤ), (x17 : ℤ), (x18 : ℤ), (x19 : ℤ), (x20 : ℤ), (x21 : ℤ),
        (x22 : ℤ), (b1 : ℤ), (b2 : ℤ), (x25 : ℤ), (x26 : ℤ), (x27 : ℤ)] μ TB
        fun r μ' => r = (VAL : ℤ) ∧ R μ')
    (hd : d + 1 < lim.depth) :
    Meets lim P q d [(x0 : ℤ), (x1 : ℤ), (x2 : ℤ), (x3 : ℤ), (x4 : ℤ), (x5 : ℤ),
        (x6 : ℤ), (x7 : ℤ), (x8 : ℤ), (x9 : ℤ), (x10 : ℤ), (x11 : ℤ), (x12 : ℤ), (x13 : ℤ),
        (x14 : ℤ), (x15 : ℤ), (pp : ℤ), (x17 : ℤ), (x18 : ℤ), (x19 : ℤ), (x20 : ℤ), (x21 : ℤ),
        (x22 : ℤ), (b1 : ℤ), (b2 : ℤ), (x25 : ℤ), (x26 : ℤ), (x27 : ℤ)] μ (TB + 50)
      fun r μ' => r = (if ¬ b1 * b2 = 1 ∧ b1 = pp then (VAL : ℤ) else 0) ∧ R μ' := by
  refine Meets.of_body hp ?_
  unfold sr2lakqnPcCBody
  have hc100 := hstd.const_le
  have hm12 : (b1 : ℤ) * (b2 : ℤ) = ((b1 * b2 : ℕ) : ℤ) := by push_cast; ring
  have hm12l : b1 * b2 ≤ 1 := by nlinarith
  clear hp
  light_if h1 h2 : (b1 : ℤ) * (b2 : ℤ) = 1
  · light_set (0 : ℤ)
    have h1' : b1 * b2 = 1 := by exact_mod_cast h1
    exact ⟨by rw [if_neg (fun h => h.1 h1')]; simp [frame, setLocal], hR0⟩
  · have h2' : ¬ b1 * b2 = 1 := fun h => h2 (by exact_mod_cast h)
    light_if h3 h4 : b1 = pp
    · light_call (hB h2' h3) with r μ' ⟨rfl, hR⟩
      exact ⟨by rw [if_pos ⟨h2', h3⟩]; simp [frame, setLocal], hR⟩
    · light_set (0 : ℤ)
      exact ⟨by rw [if_neg (fun h => h4 h.2)]; simp [frame, setLocal], hR0⟩

end C

section A

variable {lim : Limits} {P : Program} {q b d : ℕ}

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem sr2lakqnPcA_meets (hp : P[q]? = some (sr2lakqnPcABody b)) (hL : Sr2lakqnLib P b)
    (hpc : P[b + 26]? = some (sr2lakqnPcCBody b))
    (hstd : Std lim) {μ : ℕ → ℤ}
    {CT LAY G FR LP PWA POW WS LAW DP MT PPS PPT PA EXP XM1 pp : ℕ}
    {dX dZ AP SP RL TP RT WD TB VAL : ℕ} (g pS pT : ℕ → ℕ) {R : (ℕ → ℤ) → Prop}
    (hH1 : μ (LAY + 1) = dX) (hH2 : μ (LAY + 2) = dZ) (hH3 : μ (LAY + 3) = AP)
    (hH4 : μ (LAY + 4) = SP) (hH5 : μ (LAY + 5) = RL) (hH6 : μ (LAY + 6) = TP)
    (hH7 : μ (LAY + 7) = RT)
    (hG : ∀ k < dZ + dX + 2 * (RT + TP) + 2 * (RL + SP + AP), μ (G + k) = g k)
    (hPS : ∀ i < RL + SP + AP, μ (PPS + i) = pS i) (hPT : ∀ i < RT + TP, μ (PPT + i) = pT i)
    (hsL : LAY + 8 ≤ lim.space)
    (hsG : G + (dZ + dX + 2 * (RT + TP) + 2 * (RL + SP + AP)) ≤ lim.space)
    (hsS : PPS + (RL + SP + AP) ≤ lim.space) (hsT : PPT + (RT + TP) ≤ lim.space)
    (hWD : (∑ i ∈ range (RL + SP + AP), g (dZ + dX + (RT + TP) + i) * pS i) +
      (∑ i ∈ range (RL + SP + AP), g (dZ + dX + (RT + TP) + (RT + TP) + (RL + SP + AP) + i) * pS i) +
      (∑ i ∈ range (RT + TP), g (dZ + dX + i) * pT i) +
      (∑ i ∈ range (RT + TP), g (dZ + dX + (RT + TP) + (RL + SP + AP) + i) * pT i) +
      (∑ i ∈ range dZ, g i * g i) + (∑ i ∈ range dX, g (dZ + i) * g (dZ + i)) ≤ WD)
    (hWDw : (WD : ℤ) + lim.space ≤ lim.word) (hpw : (pp : ℤ) ≤ lim.word)
    (hR0 : R μ)
    (hB : ∀ (lsR lsD ltR ltD zk zx b1 b2 : ℕ),
      lsR = ∑ i ∈ range (RL + SP + AP), g (dZ + dX + (RT + TP) + i) * pS i →
      lsD = ∑ i ∈ range (RL + SP + AP),
        g (dZ + dX + (RT + TP) + (RT + TP) + (RL + SP + AP) + i) * pS i →
      ltR = ∑ i ∈ range (RT + TP), g (dZ + dX + i) * pT i →
      ltD = ∑ i ∈ range (RT + TP), g (dZ + dX + (RT + TP) + (RL + SP + AP) + i) * pT i →
      zk = ∑ i ∈ range dZ, g i * g i → zx = ∑ i ∈ range dX, g (dZ + i) * g (dZ + i) →
      b1 = sr2lakqnB (decide (lsD = lsR)) * sr2lakqnB (decide (zx = 0)) →
      b2 = sr2lakqnB (decide (ltD = ltR)) * sr2lakqnB (decide (zk = 0)) →
      ¬ b1 * b2 = 1 → b1 = pp →
      Meets lim P (b + 24) (d + 2) [(CT : ℤ), (LAY : ℤ), (G : ℤ), (FR : ℤ), (LP : ℤ), (PWA : ℤ),
        (POW : ℤ), (WS : ℤ), (LAW : ℤ), (DP : ℤ), (MT : ℤ), (PPS : ℤ), (PPT : ℤ), (PA : ℤ),
        (EXP : ℤ), (XM1 : ℤ), (pp : ℤ), (lsR : ℤ), (lsD : ℤ), (ltR : ℤ), (ltD : ℤ), (zk : ℤ),
        (zx : ℤ), (b1 : ℤ), (b2 : ℤ), ((dZ + dX : ℕ) : ℤ), ((RT + TP : ℕ) : ℤ),
        ((RL + SP + AP : ℕ) : ℤ)] μ TB fun r μ' => r = (VAL : ℤ) ∧ R μ')
    (hd : d + 3 < lim.depth) :
    Meets lim P q d [(CT : ℤ), (LAY : ℤ), (G : ℤ), (FR : ℤ), (LP : ℤ), (PWA : ℤ), (POW : ℤ),
        (WS : ℤ), (LAW : ℤ), (DP : ℤ), (MT : ℤ), (PPS : ℤ), (PPT : ℤ), (PA : ℤ), (EXP : ℤ),
        (XM1 : ℤ), (pp : ℤ)] μ (sr2lakqnPcAT dZ dX (RT + TP) (RL + SP + AP) TB)
      fun r μ' => (∃ (b1 b2 : ℕ),
        b1 = sr2lakqnB (decide ((∑ i ∈ range (RL + SP + AP),
          g (dZ + dX + (RT + TP) + (RT + TP) + (RL + SP + AP) + i) * pS i) =
            ∑ i ∈ range (RL + SP + AP), g (dZ + dX + (RT + TP) + i) * pS i)) *
          sr2lakqnB (decide ((∑ i ∈ range dX, g (dZ + i) * g (dZ + i)) = 0)) ∧
        b2 = sr2lakqnB (decide ((∑ i ∈ range (RT + TP),
          g (dZ + dX + (RT + TP) + (RL + SP + AP) + i) * pT i) =
            ∑ i ∈ range (RT + TP), g (dZ + dX + i) * pT i)) *
          sr2lakqnB (decide ((∑ i ∈ range dZ, g i * g i) = 0)) ∧
        r = if ¬ b1 * b2 = 1 ∧ b1 = pp then (VAL : ℤ) else 0) ∧ R μ' := by
  refine Meets.of_body hp ?_
  unfold sr2lakqnPcABody sr2lakqnPcAT
  have hsw := hstd.space_le
  have hc100 := hstd.const_le
  have a1 : ((LAY : ℤ) + 1).toNat = LAY + 1 := by omega
  have a2 : ((LAY : ℤ) + 2).toNat = LAY + 2 := by omega
  have a3 : ((LAY : ℤ) + 3).toNat = LAY + 3 := by omega
  have a4 : ((LAY : ℤ) + 4).toNat = LAY + 4 := by omega
  have a5 : ((LAY : ℤ) + 5).toNat = LAY + 5 := by omega
  have a6 : ((LAY : ℤ) + 6).toNat = LAY + 6 := by omega
  have a7 : ((LAY : ℤ) + 7).toNat = LAY + 7 := by omega
  set nS := RL + SP + AP with hnS
  set nT := RT + TP with hnT
  set o := dZ + dX with ho
  obtain ⟨lsR, hlsR⟩ : ∃ x, x = ∑ i ∈ range nS, g (o + nT + i) * pS i := ⟨_, rfl⟩
  obtain ⟨lsD, hlsD⟩ : ∃ x, x = ∑ i ∈ range nS, g (o + nT + nT + nS + i) * pS i := ⟨_, rfl⟩
  obtain ⟨ltR, hltR⟩ : ∃ x, x = ∑ i ∈ range nT, g (o + i) * pT i := ⟨_, rfl⟩
  obtain ⟨ltD, hltD⟩ : ∃ x, x = ∑ i ∈ range nT, g (o + nT + nS + i) * pT i := ⟨_, rfl⟩
  obtain ⟨zk, hzk⟩ : ∃ x, x = ∑ i ∈ range dZ, g i * g i := ⟨_, rfl⟩
  obtain ⟨zx, hzx⟩ : ∃ x, x = ∑ i ∈ range dX, g (dZ + i) * g (dZ + i) := ⟨_, rfl⟩
  rw [← hlsR, ← hlsD, ← hltR, ← hltD, ← hzk, ← hzx] at hWD
  rw [← hlsR, ← hlsD, ← hltR, ← hltD, ← hzk, ← hzx]
  clear hp
  light_set ((o : ℕ) : ℤ) using a1, a2, hH1, hH2
  light_set ((nT : ℕ) : ℤ) using a6, a7, hH6, hH7
  light_set ((nS : ℕ) : ℤ) using a3, a4, a5, hH3, hH4, hH5
  have hKG : G + (o + nT + nT + nS + nS) ≤ lim.space := by omega
  light_call (sr2lakqdDot_meets (d := d + 1) (A := G + o + nT) (B := PPS) (n := nS) (W := WD)
    hL.dot hstd (fun i => g (o + nT + i)) pS
    (fun i hi => by rw [show G + o + nT + i = G + (o + nT + i) by ring]; exact hG _ (by omega))
    hPS (by omega) hsS (by rw [← hlsR]; omega) hWDw) using sr2lakqdDotT with r1 μ1 ⟨h1, rfl⟩
  obtain rfl : r1 = (lsR : ℤ) := by rw [h1, hlsR]
  light_call (sr2lakqdDot_meets (d := d + 1) (A := G + o + nT + nT + nS) (B := PPS) (n := nS)
    (W := WD) hL.dot hstd (fun i => g (o + nT + nT + nS + i)) pS
    (fun i hi => by
      rw [show G + o + nT + nT + nS + i = G + (o + nT + nT + nS + i) by ring]
      exact hG _ (by omega))
    hPS (by omega) hsS (by rw [← hlsD]; omega) hWDw) using sr2lakqdDotT with r2 μ2 ⟨h2, rfl⟩
  obtain rfl : r2 = (lsD : ℤ) := by rw [h2, hlsD]
  light_call (sr2lakqdDot_meets (d := d + 1) (A := G + o) (B := PPT) (n := nT) (W := WD)
    hL.dot hstd (fun i => g (o + i)) pT
    (fun i hi => by rw [show G + o + i = G + (o + i) by ring]; exact hG _ (by omega))
    hPT (by omega) hsT (by rw [← hltR]; omega) hWDw) using sr2lakqdDotT with r3 μ3 ⟨h3, rfl⟩
  obtain rfl : r3 = (ltR : ℤ) := by rw [h3, hltR]
  light_call (sr2lakqdDot_meets (d := d + 1) (A := G + o + nT + nS) (B := PPT) (n := nT)
    (W := WD) hL.dot hstd (fun i => g (o + nT + nS + i)) pT
    (fun i hi => by
      rw [show G + o + nT + nS + i = G + (o + nT + nS + i) by ring]; exact hG _ (by omega))
    hPT (by omega) hsT (by rw [← hltD]; omega) hWDw) using sr2lakqdDotT with r4 μ4 ⟨h4, rfl⟩
  obtain rfl : r4 = (ltD : ℤ) := by rw [h4, hltD]
  light_call (sr2lakqdDot_meets (d := d + 1) (A := G) (B := G) (n := dZ) (W := WD)
    hL.dot hstd g g (fun i hi => hG _ (by omega)) (fun i hi => hG _ (by omega))
    (by omega) (by omega) (by rw [← hzk]; omega) hWDw) using a2, hH2, sr2lakqdDotT with r5 μ5 ⟨h5, rfl⟩
  obtain rfl : r5 = (zk : ℤ) := by rw [h5, hzk]
  light_call (sr2lakqdDot_meets (d := d + 1) (A := G + dZ) (B := G + dZ) (n := dX) (W := WD)
    hL.dot hstd (fun i => g (dZ + i)) (fun i => g (dZ + i))
    (fun i hi => by rw [Nat.add_assoc]; exact hG _ (by omega))
    (fun i hi => by rw [Nat.add_assoc]; exact hG _ (by omega))
    (by omega) (by omega) (by rw [← hzx]; omega) hWDw) using a1, a2, hH1, hH2, sr2lakqdDotT with r6 μ6 ⟨h6, rfl⟩
  obtain rfl : r6 = (zx : ℤ) := by rw [h6, hzx]
  have hWDl : (WD : ℤ) ≤ lim.word := by omega
  have hb : ∀ x : Bool, sr2lakqnB x ≤ 1 := fun x => by unfold sr2lakqnB; split_ifs <;> omega
  light_call (sr2lakqnEq_meets (d := d + 1) (x := lsD) (y := lsR) hL.eq hstd
    (by push_cast; omega) (by push_cast; omega)) using sr2lakqdDotT with r7 μ7 ⟨rfl, rfl⟩
  have hx1 := hb (decide (lsD = lsR))
  generalize hE1 : sr2lakqnB (decide (lsD = lsR)) = E1 at hx1 ⊢
  light_call (sr2lakqnEq_meets (d := d + 1) (x := zx) (y := 0) hL.eq hstd
    (by push_cast; omega) (by push_cast; omega)) using sr2lakqdDotT with r8 μ8 ⟨rfl, rfl⟩
  have hx2 := hb (decide (zx = 0))
  generalize hE2 : sr2lakqnB (decide (zx = 0)) = E2 at hx2 ⊢
  obtain ⟨b1, hb1⟩ : ∃ x, x = E1 * E2 := ⟨_, rfl⟩
  have hb1' : (E1 : ℤ) * (E2 : ℤ) = (b1 : ℤ) := by rw [hb1]; push_cast; ring
  have hb1l : b1 ≤ 1 := by rw [hb1]; nlinarith
  light_set (b1 : ℤ) using hb1', sr2lakqdDotT
  light_call (sr2lakqnEq_meets (d := d + 1) (x := ltD) (y := ltR) hL.eq hstd
    (by push_cast; omega) (by push_cast; omega)) using sr2lakqdDotT with r9 μ9 ⟨rfl, rfl⟩
  have hx3 := hb (decide (ltD = ltR))
  generalize hE3 : sr2lakqnB (decide (ltD = ltR)) = E3 at hx3 ⊢
  light_call (sr2lakqnEq_meets (d := d + 1) (x := zk) (y := 0) hL.eq hstd
    (by push_cast; omega) (by push_cast; omega)) using sr2lakqdDotT with r10 μ10 ⟨rfl, rfl⟩
  have hx4 := hb (decide (zk = 0))
  generalize hE4 : sr2lakqnB (decide (zk = 0)) = E4 at hx4 ⊢
  obtain ⟨b2, hb2⟩ : ∃ x, x = E3 * E4 := ⟨_, rfl⟩
  have hb2' : (E3 : ℤ) * (E4 : ℤ) = (b2 : ℤ) := by rw [hb2]; push_cast; ring
  have hb2l : b2 ≤ 1 := by rw [hb2]; nlinarith
  light_set (b2 : ℤ) using hb2', sr2lakqdDotT
  have hm12l : b1 * b2 ≤ 1 := by nlinarith
  have hb1e : b1 = sr2lakqnB (decide (lsD = lsR)) * sr2lakqnB (decide (zx = 0)) := by
    rw [hb1, hE1, hE2]
  have hb2e : b2 = sr2lakqnB (decide (ltD = ltR)) * sr2lakqnB (decide (zk = 0)) := by
    rw [hb2, hE3, hE4]
  clear hE1 hE2 hE3 hE4 hb1' hb2'
  light_call (sr2lakqnPcC_meets (d := d + 1) (b := b) (TB := TB) (VAL := VAL) hpc hstd hb1l hb2l
    hpw hR0 (fun h2 h3 => hB lsR lsD ltR ltD zk zx b1 b2 hlsR hlsD hltR hltD hzk hzx hb1e hb2e h2 h3)
    (by omega)) using sr2lakqdDotT with r μ' ⟨rfl, hR⟩
  exact ⟨⟨b1, b2, hb1, hb2, rfl⟩, hR⟩

end A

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
# W16(a) affine kind RAM, class tests: the math of one code (`ModSr2LayAffineKindRamQNPcM`)

* `sr2lakqn_ltR_dot`: the label `ltR` as a dot product of code digits (siblings of
  `sr2lakqn_lsR_dot`, `sr2lakqn_lsD_dot`, `sr2lakqn_ltD_dot` in `QNCode`).
* `sr2lakqn_dk_zero`, `sr2lakqn_dx_zero`: `dk = 0`, `dx = 0` iff the square sums of their code
  digits vanish.
* **`sr2lakqn_in_iff`**: the class test as the RAM computes it:
  `sr2lattIn lay p c ↔ ¬ b1 b2 = 1 ∧ b1 = p`, `b1 = [lsD = lsR][dx = 0]`,
  `b2 = [ltD = ltR][dk = 0]`.
* `sr2lakqnCV`: the value of code `c`; `sr2lakqn_V_sum`: `sr2lakqdV` is their sum.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

section M

variable (lay : Sr2lakLay)

theorem sr2lakqn_ltR_dot (c : ℕ) :
    (sr2lagTbOf lay c).ltR = ∑ i ∈ range (lay.RT + lay.TP),
      sr2lakqnDg lay c (sr2lakqnPTR lay + i) * sr2lakqnPP (sr2lakqnRsT lay) i := by
  conv_lhs => rw [sr2lakqn_val_dot (sr2lakqnRsT lay) (sr2lagTbOf lay c).ltR
    (by rw [sr2lakqn_rsT_prod]; exact sr2lakqn_ltR_lt lay c)]
  rw [sr2lakqn_rsT_length]
  refine sum_congr rfl fun i hi => by rw [sr2lakqn_dg_tR lay c i (by simpa using hi)]

theorem sr2lakqn_sq_zero (f : ℕ → ℕ) (n : ℕ) :
    ∑ i ∈ range n, f i * f i = 0 ↔ ∀ i < n, f i = 0 := by
  rw [sum_eq_zero_iff]
  refine ⟨fun h i hi => ?_, fun h i hi => ?_⟩
  · have := h i (mem_range.2 hi); simpa using this
  · rw [h i (mem_range.1 hi)]; simp

theorem sr2lakqn_zero_iff {x n : ℕ} (hx : x < 17 ^ n) :
    x = 0 ↔ ∀ i < n, x / 17 ^ i % 17 = 0 := by
  refine ⟨fun h i _ => by simp [h], fun h => ?_⟩
  have hv := sr2lakqn_val_dot (List.replicate n 17) x (by rw [sr2lakqn_prod_rep]; exact hx)
  rw [hv, List.length_replicate]
  refine sum_eq_zero fun i hi => ?_
  rw [sr2lakqn_dec_rep _ _ _ _ (mem_range.1 hi), h i (mem_range.1 hi), zero_mul]

theorem sr2lakqn_dk_zero (c : ℕ) :
    (sr2lagTbOf lay c).dk = 0 ↔ ∑ i ∈ range lay.dZ, sr2lakqnDg lay c i * sr2lakqnDg lay c i = 0 := by
  have hx : (sr2lagTbOf lay c).dk < 17 ^ lay.dZ := Nat.mod_lt _ (by positivity)
  rw [sr2lakqn_sq_zero, sr2lakqn_zero_iff hx]
  refine forall_congr' fun i => imp_congr_right fun hi => ?_
  rw [sr2lakqn_dg_dk lay c i hi]

theorem sr2lakqn_dx_zero (c : ℕ) :
    (sr2lagTbOf lay c).dx = 0 ↔
      ∑ i ∈ range lay.dX, sr2lakqnDg lay c (lay.dZ + i) * sr2lakqnDg lay c (lay.dZ + i) = 0 := by
  have hx : (sr2lagTbOf lay c).dx < 17 ^ lay.dX := Nat.mod_lt _ (by positivity)
  rw [sr2lakqn_sq_zero, sr2lakqn_zero_iff hx]
  refine forall_congr' fun i => imp_congr_right fun hi => ?_
  rw [show lay.dZ + i = sr2lakqnPX lay + i from rfl, sr2lakqn_dg_dx lay c i hi]

/-- **The class test** as the RAM computes it. -/
theorem sr2lakqn_in_iff (p c : ℕ) :
    sr2lattIn lay p c ↔
      ¬ (sr2lakqnB (decide ((sr2lagTbOf lay c).lsD = (sr2lagTbOf lay c).lsR)) *
          sr2lakqnB (decide ((sr2lagTbOf lay c).dx = 0)) *
        (sr2lakqnB (decide ((sr2lagTbOf lay c).ltD = (sr2lagTbOf lay c).ltR)) *
          sr2lakqnB (decide ((sr2lagTbOf lay c).dk = 0))) = 1) ∧
      sr2lakqnB (decide ((sr2lagTbOf lay c).lsD = (sr2lagTbOf lay c).lsR)) *
          sr2lakqnB (decide ((sr2lagTbOf lay c).dx = 0)) = p := by
  unfold sr2lattIn sr2lagTbOK sr2lattPop
  by_cases h1 : (sr2lagTbOf lay c).lsD = (sr2lagTbOf lay c).lsR <;>
  by_cases h2 : (sr2lagTbOf lay c).dx = 0 <;>
  by_cases h3 : (sr2lagTbOf lay c).ltD = (sr2lagTbOf lay c).ltR <;>
  by_cases h4 : (sr2lagTbOf lay c).dk = 0 <;>
  simp [sr2lakqnB, h1, h2, h3, h4]

/-- **The value of code `c`** of the class `p`. -/
noncomputable def sr2lakqnCV (a : ℕ → ℤ) (d E p M : ℕ) (mu : ℕ → ℕ → ℕ) (pre : List ℕ) (c : ℕ) :
    ℕ :=
  if sr2lattIn lay p c then
    (M + lay.labS * lay.labT * mu (sr2lagTbOf lay c).lsD (sr2lagTbOf lay c).ltD) *
      sr2lakqdS lay (sr2lakqnAB lay a) d E (sr2lakqbLaw lay (sr2lagTbOf lay c) pre)
  else 0


/-- The sum of one code from the last DP area. -/
theorem sr2lakqn_S_eq (a : ℕ → ℤ) (d E : ℕ) (pre : List ℕ) (c : ℕ) :
    sr2lakqdS lay (sr2lakqnAB lay a) d E (sr2lakqbLaw lay (sr2lagTbOf lay c) pre) =
      ∑ x ∈ range (sr2lakqdXM lay (sr2lakqnAB lay a) + 1),
        2 ^ sr2lakqdE d (sr2lakqdD0 lay (sr2lakqnAB lay a) d E) x *
          sr2lakqnLwC lay a pre c lay.nB x := rfl

theorem sr2lakqn_lenB_XM (a : ℕ → ℤ) :
    sr2lakqnLenB (sr2lakqdSh lay (sr2lakqnAB lay a)) lay.nB =
      sr2lakqdXM lay (sr2lakqnAB lay a) + 1 := by
  unfold sr2lakqnLenB sr2lakqdXM; omega

end M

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
# W16(a) affine kind RAM, class tests: one code (`ModSr2LayAffineKindRamQNPc`)

**`sr2lakqnPc_meets`**: the class test of one code
(`P[b+25] = sr2lakqnPcABody b`, body `P[b+24] = sr2lakqnPcBBody b`) returns the value
`sr2lakqnCV … c` of code `c < NTb` and changes, below `WS`, only the `pw` area `PWA`.

The interface (also for the top loop):
* `Sr2lakqnAd`: the addresses of the tables and areas;
* `Sr2lakqnTabs`: the tables in memory (layout record, constant table, prefix products of the
  label radices, `pw` positions, powers of two, exponent table, mass table, prefix digits);
* `Sr2lakqnOrd`: the order of the areas;
* `Sr2lakqnCW`: the word conditions of one code.
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

/-! ## 1. The interface -/

/-- The addresses. -/
structure Sr2lakqnAd : Type where
  CT : ℕ
  LAY : ℕ
  MT : ℕ
  FR : ℕ
  G : ℕ
  PPS : ℕ
  PPT : ℕ
  PA : ℕ
  PWA : ℕ
  POW : ℕ
  EXP : ℕ
  WS : ℕ
  LAW : ℕ
  DP : ℕ
  NP : ℕ

section Ifc

variable (lay : Sr2lakLay) (nb : ℕ) (tys : ℕ → Sr2lakTy) (a : ℕ → ℤ) (dd E M : ℕ)
  (mu : ℕ → ℕ → ℕ) (pre : List ℕ) (A : Sr2lakqnAd)

/-- The bound `XM + 1` of the DP areas. -/
def sr2lakqnXM1 : ℕ := sr2lakqdXM lay (sr2lakqnAB lay a) + 1

/-- The type conditions. -/
structure Sr2lakqnTy : Prop where
  g : ∀ β < lay.nB, lay.blkTy β < nb
  tys : lay.tys = tys
  jt : lay.JT ≤ lay.dX + lay.SP

/-- **The tables in memory.** -/
structure Sr2lakqnTabs (μ : ℕ → ℤ) : Prop where
  lays : Seg μ A.LAY (sr2lakqLay lay)
  ct : Seg μ A.CT ((sr2lakqnCT nb tys a).map fun x : ℕ => (x : ℤ))
  pps : ∀ i < lay.RL + lay.SP + lay.AP, μ (A.PPS + i) = sr2lakqnPP (sr2lakqnRsS lay) i
  ppt : ∀ i < lay.RT + lay.TP, μ (A.PPT + i) = sr2lakqnPP (sr2lakqnRsT lay) i
  pa : ∀ i < lay.dIn, μ (A.PA + i) = sr2lakqnPwA lay i
  pow : ∀ i < A.NP, μ (A.POW + i) = ((2 ^ i : ℕ) : ℤ)
  exp : ∀ x < sr2lakqnXM1 lay a, μ (A.EXP + x) =
    ((2 ^ sr2lakqdE dd (sr2lakqdD0 lay (sr2lakqnAB lay a) dd E) x : ℕ) : ℤ)
  mt : ∀ ls < lay.labS, ∀ lt < lay.labT, μ (A.MT + ls * lay.labT + lt) = mu ls lt
  mm : μ (A.MT + lay.labS * lay.labT) = M
  fr : Sr2lcDigitsAt μ A.FR pre

/-- **The order of the areas.** -/
structure Sr2lakqnOrd (lim : Limits) : Prop where
  lyo : A.LAY + (sr2lakqLay lay).length ≤ A.PWA
  mt : A.MT + lay.labS * lay.labT + 1 ≤ A.PWA
  fr : A.FR + pre.length ≤ A.PWA
  ct : A.CT + (sr2lakqnCT nb tys a).length ≤ A.PWA
  g : A.G + (sr2lakqnRsC lay).length ≤ A.PWA
  pps : A.PPS + (lay.RL + lay.SP + lay.AP) ≤ A.PWA
  ppt : A.PPT + (lay.RT + lay.TP) ≤ A.PWA
  pa : A.PA + lay.dIn ≤ A.PWA
  pwa : A.PWA + lay.dIn ≤ A.POW
  pow : A.POW + A.NP ≤ A.EXP
  exp : A.EXP + sr2lakqnXM1 lay a ≤ A.WS
  ws : ∀ β < lay.nB, A.WS + 3 * sr2lakqnNC (lay.ty β) ≤ A.LAW
  law : ∀ β < lay.nB, A.LAW + sr2lakqnSpan (lay.ty β) + 1 ≤ A.DP
  wsd : A.WS ≤ A.DP
  sp : A.DP + sr2lakqnOffB (sr2lakqdSh lay (sr2lakqnAB lay a)) lay.nB +
    sr2lakqnLenB (sr2lakqdSh lay (sr2lakqnAB lay a)) lay.nB ≤ lim.space
  np : ∀ β < lay.nB, (lay.ty β).ap + (lay.ty β).tp < A.NP

/-- The sum of code `c`. -/
noncomputable def sr2lakqnSc (c : ℕ) : ℕ :=
  sr2lakqdS lay (sr2lakqnAB lay a) dd E (sr2lakqbLaw lay (sr2lagTbOf lay c) pre)

/-- **The word conditions of code `c`.** -/
structure Sr2lakqnCW (lim : Limits) (p c WE WC : ℕ) : Prop where
  bw : Sr2lakqnBW lim lay a pre c WE WC
  ff : ((sr2lagOffFF lay + (sr2lagTbOf lay c).lsR * sr2lagFFW lay + sr2lagOffFF lay +
    (sr2lagTbOf lay c).lsD * sr2lagFFW lay : ℕ) : ℤ) + lim.space ≤ lim.word
  wt : ((M + lay.labS * lay.labT * mu (sr2lagTbOf lay c).lsD (sr2lagTbOf lay c).ltD +
    lay.labS * lay.labT : ℕ) : ℤ) ≤ lim.word
  dl : ((lay.RT + lay.TP + (lay.RL + lay.SP + lay.AP) + (lay.dZ + lay.dX) : ℕ) : ℤ) ≤ lim.word
  wd : (((sr2lagTbOf lay c).lsR + (sr2lagTbOf lay c).lsD + (sr2lagTbOf lay c).ltR +
    (sr2lagTbOf lay c).ltD + 289 * (lay.dZ + lay.dX) : ℕ) : ℤ) + lim.space ≤ lim.word
  s : ((sr2lakqnSc lay a dd E pre c : ℕ) : ℤ) + lim.space ≤ lim.word
  r : (((M + lay.labS * lay.labT * mu (sr2lagTbOf lay c).lsD (sr2lagTbOf lay c).ltD) *
    sr2lakqnSc lay a dd E pre c : ℕ) : ℤ) ≤ lim.word
  p : (p : ℤ) ≤ lim.word

/-- The time of code `c`, for a block bound `BT`. -/
def sr2lakqnPcT (BT : ℕ) : ℕ :=
  sr2lakqnPcAT lay.dZ lay.dX (lay.RT + lay.TP) (lay.RL + lay.SP + lay.AP)
    (sr2lakqnPcBT lay.dIn (sr2lakqnXM1 lay a) (sr2lakqnBlT lay.nB BT))

end Ifc

/-! ## 2. Small facts -/

section F

variable (lay : Sr2lakLay)

theorem sr2lakqn_pwA_lt {i : ℕ} (hi : i < lay.dIn) :
    sr2lakqnPwA lay i < (sr2lakqnRsC lay).length ∧
      (lay.dZ + lay.dX ≤ i → sr2lakqnPwA lay i + sr2lakqnDel lay < (sr2lakqnRsC lay).length) := by
  have hd : lay.dIn = lay.dX + lay.dZ + (lay.AP + lay.SP + lay.RL) + (lay.TP + lay.RT) := rfl
  rw [sr2lakqn_rsC_len]
  unfold sr2lakqnPwA sr2lakqnLCPos sr2lakqnPSR sr2lakqnPTR sr2lakqnPX sr2lakqnDel
  constructor
  · split_ifs <;> omega
  · intro h; split_ifs <;> omega

theorem sr2lakqn_dg17 (c k : ℕ) : sr2lakqnDg lay c k < 17 := sr2lakqn_dg_lt17 lay c k

theorem sr2lakqn_sq_le (f : ℕ → ℕ) (n : ℕ) (hf : ∀ i, f i < 17) :
    ∑ i ∈ range n, f i * f i ≤ 289 * n := by
  calc ∑ i ∈ range n, f i * f i ≤ ∑ _i ∈ range n, 289 :=
        sum_le_sum fun i _ => by have := hf i; nlinarith
    _ = 289 * n := by simp [mul_comm]

end F

/-! ## 3. One code -/

section Pc

variable {lim : Limits} {P : Program} {b dp : ℕ}

set_option maxHeartbeats 40000000 in
/-- **One code of the class test.** -/
theorem sr2lakqnPc_meets (hpa : P[b + 25]? = some (sr2lakqnPcABody b))
    (hpb : P[b + 24]? = some (sr2lakqnPcBBody b)) (hpc : P[b + 26]? = some (sr2lakqnPcCBody b))
    (hL : Sr2lakqnLib P b) (hstd : Std lim)
    (lay : Sr2lakLay) (nb : ℕ) (tys : ℕ → Sr2lakTy) (a : ℕ → ℤ) (dd E p M : ℕ)
    (mu : ℕ → ℕ → ℕ) (pre : List ℕ) (A : Sr2lakqnAd) (c : ℕ) {μ : ℕ → ℤ} {WE WC BT : ℕ}
    (hc : c < sr2lagNTb lay) (hty : Sr2lakqnTy lay nb tys) (hlt : ∀ x ∈ pre, x < sr2lagRad lay)
    (hT : Sr2lakqnTabs lay nb tys a dd E M mu pre A μ)
    (hG : ∀ k < (sr2lakqnRsC lay).length, μ (A.G + k) = sr2lakqnDg lay c k)
    (hO : Sr2lakqnOrd lay nb tys a pre A lim) (hW : Sr2lakqnCW lay a dd E M mu pre lim p c WE WC)
    (hBT : ∀ β < lay.nB, sr2lakqnBcLTc lay a pre c β ≤ BT) (hd : dp + 15 < lim.depth) :
    Meets lim P (b + 25) dp [(A.CT : ℤ), (A.LAY : ℤ), (A.G : ℤ), (A.FR : ℤ), (pre.length : ℤ),
        (A.PWA : ℤ), (A.POW : ℤ), (A.WS : ℤ), (A.LAW : ℤ), (A.DP : ℤ), (A.MT : ℤ), (A.PPS : ℤ),
        (A.PPT : ℤ), (A.PA : ℤ), (A.EXP : ℤ), ((sr2lakqnXM1 lay a : ℕ) : ℤ), (p : ℤ)] μ
      (sr2lakqnPcT lay a BT) fun r μ' =>
        r = ((sr2lakqnCV lay a dd E p M mu pre c : ℕ) : ℤ) ∧
        ∀ x < A.WS, (x < A.PWA ∨ A.PWA + lay.dIn ≤ x) → μ' x = μ x := by
  have hsw := hstd.space_le
  obtain ⟨hL1, hL2, hL3, hL4, hL5, hL6, hL7, hL11, -, -, -, -⟩ := sr2lakqn_hdr_facts hT.lays
  have hL0 : μ A.LAY = ((lay.nB : ℕ) : ℤ) := by
    have := sr2lakqep_hdr hT.lays (i := 0) (by norm_num); rw [Nat.add_zero] at this
    rw [this]; rfl
  have hL14 : μ (A.LAY + 14) = ((sr2lagOffFF lay : ℕ) : ℤ) := by
    rw [sr2lakqep_hdr hT.lays (by norm_num)]; rfl
  have hL18 : μ (A.LAY + 18) = ((lay.labS : ℕ) : ℤ) := by
    rw [sr2lakqep_hdr hT.lays (by norm_num)]; rfl
  have hL19 : μ (A.LAY + 19) = ((lay.labT : ℕ) : ℤ) := by
    rw [sr2lakqep_hdr hT.lays (by norm_num)]; rfl
  have hL20 : μ (A.LAY + 20) = ((sr2lagFFW lay : ℕ) : ℤ) := by
    rw [sr2lakqep_hdr hT.lays (by norm_num)]; rfl
  have hRsC := sr2lakqn_rsC_len lay
  have hLl := sr2lakqk_lay_len lay
  have hO1 := hO.sp
  have hLen1 : 1 ≤ sr2lakqnLenB (sr2lakqdSh lay (sr2lakqnAB lay a)) lay.nB := by
    unfold sr2lakqnLenB; omega
  have hXM := sr2lakqn_lenB_XM lay a
  have hX1 : sr2lakqnXM1 lay a = sr2lakqnLenB (sr2lakqdSh lay (sr2lakqnAB lay a)) lay.nB := by
    rw [hXM]; rfl
  have hlsD := sr2lakqn_lsD_lt lay c hc
  have hltD := sr2lakqn_ltD_lt lay c
  -- the dot products
  have eR : ∑ i ∈ range (lay.RL + lay.SP + lay.AP),
      sr2lakqnDg lay c (lay.dZ + lay.dX + (lay.RT + lay.TP) + i) *
        sr2lakqnPP (sr2lakqnRsS lay) i = (sr2lagTbOf lay c).lsR := (sr2lakqn_lsR_dot lay c).symm
  have eD : ∑ i ∈ range (lay.RL + lay.SP + lay.AP),
      sr2lakqnDg lay c (lay.dZ + lay.dX + (lay.RT + lay.TP) + (lay.RT + lay.TP) +
        (lay.RL + lay.SP + lay.AP) + i) * sr2lakqnPP (sr2lakqnRsS lay) i = (sr2lagTbOf lay c).lsD := by
    rw [sr2lakqn_lsD_dot lay c hc]
    refine sum_congr rfl fun i _ => ?_
    unfold sr2lakqnPSD; congr 2; ring
  have etR : ∑ i ∈ range (lay.RT + lay.TP), sr2lakqnDg lay c (lay.dZ + lay.dX + i) *
      sr2lakqnPP (sr2lakqnRsT lay) i = (sr2lagTbOf lay c).ltR := (sr2lakqn_ltR_dot lay c).symm
  have etD : ∑ i ∈ range (lay.RT + lay.TP),
      sr2lakqnDg lay c (lay.dZ + lay.dX + (lay.RT + lay.TP) + (lay.RL + lay.SP + lay.AP) + i) *
        sr2lakqnPP (sr2lakqnRsT lay) i = (sr2lagTbOf lay c).ltD := (sr2lakqn_ltD_dot lay c).symm
  have hq1 := sr2lakqn_sq_le (sr2lakqnDg lay c) lay.dZ (sr2lakqn_dg17 lay c)
  have hq2 := sr2lakqn_sq_le (fun i => sr2lakqnDg lay c (lay.dZ + i)) lay.dX
    (fun i => sr2lakqn_dg17 lay c _)
  have hwd := hW.wd
  have hWD : (∑ i ∈ range (lay.RL + lay.SP + lay.AP),
      sr2lakqnDg lay c (lay.dZ + lay.dX + (lay.RT + lay.TP) + i) * sr2lakqnPP (sr2lakqnRsS lay) i) +
      (∑ i ∈ range (lay.RL + lay.SP + lay.AP), sr2lakqnDg lay c (lay.dZ + lay.dX + (lay.RT + lay.TP) +
        (lay.RT + lay.TP) + (lay.RL + lay.SP + lay.AP) + i) * sr2lakqnPP (sr2lakqnRsS lay) i) +
      (∑ i ∈ range (lay.RT + lay.TP), sr2lakqnDg lay c (lay.dZ + lay.dX + i) *
        sr2lakqnPP (sr2lakqnRsT lay) i) +
      (∑ i ∈ range (lay.RT + lay.TP), sr2lakqnDg lay c (lay.dZ + lay.dX + (lay.RT + lay.TP) +
        (lay.RL + lay.SP + lay.AP) + i) * sr2lakqnPP (sr2lakqnRsT lay) i) +
      (∑ i ∈ range lay.dZ, sr2lakqnDg lay c i * sr2lakqnDg lay c i) +
      (∑ i ∈ range lay.dX, sr2lakqnDg lay c (lay.dZ + i) * sr2lakqnDg lay c (lay.dZ + i)) ≤
      (sr2lagTbOf lay c).lsR + (sr2lagTbOf lay c).lsD + (sr2lagTbOf lay c).ltR + (sr2lagTbOf lay c).ltD + 289 * (lay.dZ + lay.dX) := by
    rw [eR, eD, etR, etD]; omega
  have hPWAsp : A.PWA + lay.dIn ≤ lim.space := by
    have := hO.pwa; have := hO.pow; have := hO.exp; have := hO.wsd; have := hO.sp; omega
  refine Meets.mono (sr2lakqnPcA_meets (q := b + 25) (b := b) (d := dp) hpa hL hpc hstd (sr2lakqnDg lay c)
    (sr2lakqnPP (sr2lakqnRsS lay)) (sr2lakqnPP (sr2lakqnRsT lay))
    (R := fun μ' => ∀ x < A.WS, (x < A.PWA ∨ A.PWA + lay.dIn ≤ x) → μ' x = μ x)
    (VAL := (M + lay.labS * lay.labT * mu (sr2lagTbOf lay c).lsD (sr2lagTbOf lay c).ltD) * sr2lakqnSc lay a dd E pre c)
    (TB := sr2lakqnPcBT lay.dIn (sr2lakqnXM1 lay a) (sr2lakqnBlT lay.nB BT))
    hL1 hL2 hL3 hL4 hL5 hL6 hL7 (fun k hk => hG k (by rw [hRsC]; exact hk)) hT.pps hT.ppt
    (by have := hO.lyo; omega) (by have := hO.g; omega) (by have := hO.pps; omega)
    (by have := hO.ppt; omega) hWD (by push_cast at hwd ⊢; omega) hW.p (fun x _ _ => rfl)
    ?hB (by omega)) le_rfl ?post
  case post =>
    rintro r μ' ⟨⟨b1, b2, hb1, hb2, hr⟩, hR⟩
    refine ⟨?_, hR⟩
    have s5 : decide ((∑ i ∈ range lay.dX, sr2lakqnDg lay c (lay.dZ + i) *
        sr2lakqnDg lay c (lay.dZ + i)) = 0) = decide ((sr2lagTbOf lay c).dx = 0) :=
      decide_eq_decide.2 (sr2lakqn_dx_zero lay c).symm
    have s6 : decide ((∑ i ∈ range lay.dZ, sr2lakqnDg lay c i * sr2lakqnDg lay c i) = 0) =
        decide ((sr2lagTbOf lay c).dk = 0) := decide_eq_decide.2 (sr2lakqn_dk_zero lay c).symm
    rw [eR, eD, s5] at hb1
    rw [etR, etD, s6] at hb2
    have hin := sr2lakqn_in_iff lay p c
    rw [← hb1, ← hb2] at hin
    rw [hr]
    unfold sr2lakqnCV
    by_cases h : sr2lattIn lay p c
    · rw [if_pos (hin.1 h), if_pos h]; rfl
    · rw [if_neg (fun h' => h (hin.2 h')), if_neg h]; rfl
  case hB =>
    intro lsR' lsD' ltR' ltD' zk zx b1 b2 e1 e2 e3 e4 e5 e6 _ _ _ _
    rw [eR] at e1; rw [eD] at e2; rw [etR] at e3; rw [etD] at e4
    subst e1 e2 e3 e4 e5 e6
    have hSc : (∑ x ∈ range (sr2lakqnXM1 lay a),
        2 ^ sr2lakqdE dd (sr2lakqdD0 lay (sr2lakqnAB lay a) dd E) x *
          sr2lakqnLwC lay a pre c lay.nB x) = sr2lakqnSc lay a dd E pre c :=
      (sr2lakqn_S_eq lay a dd E pre c).symm
    set ν := sr2lakqnPcMem μ (lay.dZ + lay.dX) (lay.RT + lay.TP + (lay.RL + lay.SP + lay.AP))
      (sr2lakqnDg lay c) (sr2lakqnPwA lay) A.PWA lay.dIn A.DP with hνd
    have hν : ∀ x, x < A.WS → (x < A.PWA ∨ A.PWA + lay.dIn ≤ x) → ν x = μ x := by
      intro x h1 h2
      rw [hνd]; unfold sr2lakqnPcMem
      rw [Function.update_of_ne (by have := hO.wsd; omega), sr2lakqn_arr_out _ _ _ _ _ h2]
    have o1 := hO.lyo; have o2 := hO.mt; have o3 := hO.fr; have o4 := hO.ct; have o5 := hO.g
    have o6 := hO.pps; have o7 := hO.ppt; have o8 := hO.pa; have o9 := hO.pwa
    have o10 := hO.pow; have o11 := hO.exp; have o12 := hO.wsd
    have hBl := sr2lakqnBlL_meets (b := b) (d := dp + 3) hL hstd lay nb tys a pre c (μ := ν)
      (CT := A.CT) (LAY := A.LAY) (G := A.G) (FR := A.FR) (PWA := A.PWA) (POW := A.POW)
      (WS := A.WS) (LAW := A.LAW) (DP := A.DP) (NP := A.NP) (WE := WE) (WC := WC) (BT := BT)
      hty.g hty.tys hty.jt
      (fun i hi => by rw [hν _ (by omega) (Or.inl (by omega))]; exact hT.lays i hi)
      (fun i hi => by
        have hi' := hi; simp only [List.length_map] at hi'
        rw [hν _ (by omega) (Or.inl (by omega))]; exact hT.ct i hi)
      (fun k hk => by rw [hν _ (by omega) (Or.inl (by omega))]; exact hG k hk)
      (fun i hi => by
        rw [hνd]; unfold sr2lakqnPcMem
        rw [Function.update_of_ne (by omega), sr2lakqn_arr_in _ _ _ _ _ hi]
        congr 1
        have := sr2lakqn_wp_pw lay pre c (β := 0) hi
        rw [show (sr2lakqbPw lay (sr2lagTbOf lay c) i).val = (sr2lakqnWPOf lay (sr2lagTbOf lay c) pre 0).pw i from rfl, this,
          Nat.add_comm lay.dX lay.dZ]
        rfl)
      (fun i hi => by rw [hν _ (by omega) (Or.inr (by omega))]; exact hT.pow i hi)
      hO.np
      (fun s hs => by rw [hν _ (by omega) (Or.inl (by omega))]; exact hT.fr s hs) hlt
      (by rw [hνd]; unfold sr2lakqnPcMem; rw [Function.update_self])
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hO.ws hO.law hO.wsd hO.sp
      hW.bw hBT (by omega)
    have hww := hW.wd
    refine Meets.mono (sr2lakqnPcB_meets (q := b + 24) (b := b) (d := dp + 2) hpb hL hstd
      (sr2lakqnDg lay c) (sr2lakqnPwA lay)
      (fun x => 2 ^ sr2lakqdE dd (sr2lakqdD0 lay (sr2lakqnAB lay a) dd E) x)
      (sr2lakqnLwC lay a pre c lay.nB) (K := (sr2lakqnRsC lay).length)
      (LAST := A.DP + sr2lakqnOffB (sr2lakqdSh lay (sr2lakqnAB lay a)) lay.nB)
      (TBl := sr2lakqnBlT lay.nB BT) (WD := sr2lakqnSc lay a dd E pre c) (nB := lay.nB)
      (mu0 := mu (sr2lagTbOf lay c).lsD (sr2lagTbOf lay c).ltD)
      hL0 hL11 hL14 hL18 hL19 hL20 hT.mm (hT.mt _ hlsD _ hltD) hG
      (fun k _ => sr2lakqn_dg17 lay c k) hT.pa (fun i hi => (sr2lakqn_pwA_lt lay hi).1)
      (fun i hi h => (sr2lakqn_pwA_lt lay hi).2 h) hT.exp (Or.inl o5) (Or.inl o8)
      (Or.inr (by omega)) (Or.inl (by omega)) (Or.inl o2) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) o12 hlsD hltD (by omega)
      (by push_cast at hww ⊢; omega) hW.ff hW.wt hW.dl (le_of_eq hSc) hW.s
      (by rw [hSc]; exact hW.r)
      (hBl.mono le_rfl fun r μ' ⟨h1, h2, h3⟩ =>
        ⟨h1, h2, fun y hy => h3 y (hX1 ▸ hy), by rw [hX1]; exact hO.sp⟩)
      (by omega)) le_rfl ?_
    rintro r μ' ⟨hr, hfr⟩
    exact ⟨by rw [hr, hSc], hfr⟩

end Pc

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
# W16(a) affine kind RAM, class tests: the loop over the codes (`ModSr2LayAffineKindRamQNTl`)

`sr2lakqnTlBody b` runs the class test of one code
(`P[b+25]`) for `c = 0, …, NTb − 1`, sums the values, and steps the odometer `G` (radices at `RS`)
with `sr2lakqnInc` (`P[b+19]`). **`sr2lakqnTl_meets`**: it returns
`Σ_{c<NTb} sr2lakqnCV … c = sr2lakqdV …` (`sr2lakqn_V_sum`) and changes, below `WS`, only the
`pw` area and the digits `G`.

Args (20): `0 CT, 1 LAY, 2 G, 3 FR, 4 LP, 5 PWA, 6 POW, 7 WS, 8 LAW, 9 DP, 10 MT, 11 PPS,
12 PPT, 13 PA, 14 EXP, 15 XM1, 16 p, 17 RS, 18 nG, 19 NTb`; locals `20 acc, 21 c, 22 sink`.
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

/-- The loop over the codes. -/
def sr2lakqnTlBody (b : ℕ) : Stmt :=
  .set 20 (k 0) ;;
  Stmt.for 21 (v 19) (
    .call (b + 25) [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9, v 10, v 11, v 12, v 13,
      v 14, v 15, v 16] 22 ;;
    .set 20 (v 20 +' v 22) ;;
    .call (b + 19) [v 2, v 17, v 18] 22) ;;
  .set 0 (v 20)

/-- The time of the loop. -/
def sr2lakqnTlT (NTb PcT nG : ℕ) : ℕ := NTb * (PcT + sr2lakqnIncT nG + 60) + 30

theorem sr2lakqn_dec_zero : ∀ (rs : List ℕ) (k : ℕ), (sr2lakqbDec rs 0).getD k 0 = 0
  | [], k => by simp [sr2lakqbDec]
  | r :: rs, 0 => by simp [sr2lakqbDec]
  | r :: rs, k + 1 => by
    simp only [sr2lakqbDec, Nat.zero_div, List.getD_cons_succ]
    exact sr2lakqn_dec_zero rs k

section Tabs

variable {lay : Sr2lakLay} {nb : ℕ} {tys : ℕ → Sr2lakTy} {a : ℕ → ℤ} {dd E M : ℕ}
  {mu : ℕ → ℕ → ℕ} {pre : List ℕ} {A : Sr2lakqnAd} {lim : Limits}

/-- The order of the tables around the digits `G` (radices at `RS`). -/
structure Sr2lakqnOrdG (lay : Sr2lakLay) (nb : ℕ) (tys : ℕ → Sr2lakTy) (a : ℕ → ℤ)
    (pre : List ℕ) (A : Sr2lakqnAd) (RS : ℕ) : Prop where
  lyo : A.LAY + (sr2lakqLay lay).length ≤ A.CT
  mt : A.MT + lay.labS * lay.labT + 1 ≤ A.CT
  fr : A.FR + pre.length ≤ A.CT
  ct : A.CT + (sr2lakqnCT nb tys a).length ≤ RS
  rs : RS + (sr2lakqnRsC lay).length ≤ A.G
  g : A.G + (sr2lakqnRsC lay).length ≤ A.PPS
  pps : A.PPS + (lay.RL + lay.SP + lay.AP) ≤ A.PPT
  ppt : A.PPT + (lay.RT + lay.TP) ≤ A.PA

/-- Memory kept outside the `pw` area and the digits. -/
def sr2lakqnKeep (A : Sr2lakqnAd) (dIn nG : ℕ) (μ μ' : ℕ → ℤ) : Prop :=
  ∀ x, x < A.WS → (x < A.PWA ∨ A.PWA + dIn ≤ x) → (x < A.G ∨ A.G + nG ≤ x) → μ' x = μ x

theorem sr2lakqn_tabs_keep (hT : Sr2lakqnTabs lay nb tys a dd E M mu pre A μ)
    (hO : Sr2lakqnOrd lay nb tys a pre A lim) (hOG : Sr2lakqnOrdG lay nb tys a pre A RS)
    {μ' : ℕ → ℤ} (hk : sr2lakqnKeep A lay.dIn (sr2lakqnRsC lay).length μ μ') :
    Sr2lakqnTabs lay nb tys a dd E M mu pre A μ' := by
  have o1 := hO.pwa; have o2 := hO.pow; have o3 := hO.exp; have o4 := hO.pa
  have g1 := hOG.lyo; have g2 := hOG.mt; have g3 := hOG.fr; have g4 := hOG.ct; have g5 := hOG.rs
  have g6 := hOG.g; have g7 := hOG.pps; have g8 := hOG.ppt
  have hL := sr2lakqk_lay_len lay
  refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_,
    fun i hi => ?_, fun x hx => ?_, fun ls hls lt hlt => ?_, ?_, fun s hs => ?_⟩
  · rw [hk _ (by omega) (Or.inl (by omega)) (Or.inl (by omega))]; exact hT.lays i hi
  · have hi' := hi; simp only [List.length_map] at hi'
    rw [hk _ (by omega) (Or.inl (by omega)) (Or.inl (by omega))]; exact hT.ct i hi
  · rw [hk _ (by omega) (Or.inl (by omega)) (Or.inr (by omega))]; exact hT.pps i hi
  · rw [hk _ (by omega) (Or.inl (by omega)) (Or.inr (by omega))]; exact hT.ppt i hi
  · rw [hk _ (by omega) (Or.inl (by omega)) (Or.inr (by omega))]; exact hT.pa i hi
  · rw [hk _ (by omega) (Or.inr (by omega)) (Or.inr (by omega))]; exact hT.pow i hi
  · rw [hk _ (by omega) (Or.inr (by omega)) (Or.inr (by omega))]; exact hT.exp x hx
  · have : ls * lay.labT + lt < lay.labS * lay.labT := by
      have : ls * lay.labT + lt < (ls + 1) * lay.labT := by rw [Nat.succ_mul]; omega
      have : (ls + 1) * lay.labT ≤ lay.labS * lay.labT := Nat.mul_le_mul_right _ hls
      omega
    rw [hk _ (by omega) (Or.inl (by omega)) (Or.inl (by omega))]; exact hT.mt ls hls lt hlt
  · rw [hk _ (by omega) (Or.inl (by omega)) (Or.inl (by omega))]; exact hT.mm
  · rw [hk _ (by have := hs; omega) (Or.inl (by omega)) (Or.inl (by omega))]; exact hT.fr s hs

end Tabs

section Tl

variable {lim : Limits} {P : Program} {q b dp : ℕ}

set_option maxRecDepth 20000 in
set_option maxHeartbeats 40000000 in
/-- **The loop over the codes.** -/
theorem sr2lakqnTl_meets (hp : P[q]? = some (sr2lakqnTlBody b))
    (hpa : P[b + 25]? = some (sr2lakqnPcABody b)) (hpb : P[b + 24]? = some (sr2lakqnPcBBody b))
    (hpc : P[b + 26]? = some (sr2lakqnPcCBody b))
    (hL : Sr2lakqnLib P b) (hstd : Std lim)
    (lay : Sr2lakLay) (nb : ℕ) (tys : ℕ → Sr2lakTy) (a : ℕ → ℤ) (dd E p M : ℕ)
    (mu : ℕ → ℕ → ℕ) (pre : List ℕ) (A : Sr2lakqnAd) (RS : ℕ) {μ : ℕ → ℤ} {WE WC BT V : ℕ}
    (hty : Sr2lakqnTy lay nb tys) (hlt : ∀ x ∈ pre, x < sr2lagRad lay)
    (hT : Sr2lakqnTabs lay nb tys a dd E M mu pre A μ)
    (hRS : ∀ i < (sr2lakqnRsC lay).length, μ (RS + i) = (((sr2lakqnRsC lay).getD i 1 : ℕ) : ℤ))
    (hG0 : ∀ k < (sr2lakqnRsC lay).length, μ (A.G + k) = 0)
    (hO : Sr2lakqnOrd lay nb tys a pre A lim) (hOG : Sr2lakqnOrdG lay nb tys a pre A RS)
    (hW : ∀ c < sr2lagNTb lay, Sr2lakqnCW lay a dd E M mu pre lim p c WE WC)
    (hBT : ∀ c < sr2lagNTb lay, ∀ β < lay.nB, sr2lakqnBcLTc lay a pre c β ≤ BT)
    (hV : ∑ c ∈ range (sr2lagNTb lay), sr2lakqnCV lay a dd E p M mu pre c ≤ V)
    (hVw : (V : ℤ) + lim.space ≤ lim.word) (hNw : (sr2lagNTb lay : ℤ) ≤ lim.word)
    (h17 : (17 : ℤ) + lim.space ≤ lim.word) (hd : dp + 17 < lim.depth) :
    Meets lim P q dp [(A.CT : ℤ), (A.LAY : ℤ), (A.G : ℤ), (A.FR : ℤ), (pre.length : ℤ),
        (A.PWA : ℤ), (A.POW : ℤ), (A.WS : ℤ), (A.LAW : ℤ), (A.DP : ℤ), (A.MT : ℤ), (A.PPS : ℤ),
        (A.PPT : ℤ), (A.PA : ℤ), (A.EXP : ℤ), ((sr2lakqnXM1 lay a : ℕ) : ℤ), (p : ℤ), (RS : ℤ),
        ((sr2lakqnRsC lay).length : ℤ), (sr2lagNTb lay : ℤ)] μ
      (sr2lakqnTlT (sr2lagNTb lay) (sr2lakqnPcT lay a BT) (sr2lakqnRsC lay).length)
      fun r μ' => r = ((∑ c ∈ range (sr2lagNTb lay), sr2lakqnCV lay a dd E p M mu pre c : ℕ) : ℤ) ∧
        sr2lakqnKeep A lay.dIn (sr2lakqnRsC lay).length μ μ' := by
  refine Meets.of_body hp ?_
  unfold sr2lakqnTlBody sr2lakqnTlT
  have hsw := hstd.space_le
  have hc100 := hstd.const_le
  set NT := sr2lagNTb lay with hNT
  set nG := (sr2lakqnRsC lay).length with hnG
  set CV := sr2lakqnCV lay a dd E p M mu pre with hCV
  have hpart : ∀ j ≤ NT, ∑ c ∈ range j, CV c ≤ V := fun j hj =>
    le_trans (sum_le_sum_of_subset (range_subset_range.2 hj)) hV
  have o1 := hO.pwa; have o2 := hO.pow; have o3 := hO.exp; have o4 := hO.pa
  have g4 := hOG.ct; have g5 := hOG.rs; have g6 := hOG.g; have g7 := hOG.pps
  have g8 := hOG.ppt
  set Lf : ℕ → ℤ → List ℤ := fun j s => [(A.CT : ℤ), (A.LAY : ℤ), (A.G : ℤ), (A.FR : ℤ),
    (pre.length : ℤ), (A.PWA : ℤ), (A.POW : ℤ), (A.WS : ℤ), (A.LAW : ℤ), (A.DP : ℤ), (A.MT : ℤ),
    (A.PPS : ℤ), (A.PPT : ℤ), (A.PA : ℤ), (A.EXP : ℤ), ((sr2lakqnXM1 lay a : ℕ) : ℤ), (p : ℤ),
    (RS : ℤ), (nG : ℤ), (NT : ℤ), ((∑ c ∈ range j, CV c : ℕ) : ℤ), (j : ℤ), s] with hLf
  set Inv : ℕ → (ℕ → ℤ) → Prop := fun j μ' => sr2lakqnKeep A lay.dIn nG μ μ' ∧
    ∀ k < nG, μ' (A.G + k) = sr2lakqnDg lay j k with hInv
  refine Ends.setToThen 0 ?_ (by light_side) (by light_time)
  refine Ends.next _ (Ends.for (fun j σ => ∃ s μ', σ = ⟨frame (Lf j s), μ'⟩ ∧ Inv j μ') NT
    (sr2lakqnPcT lay a BT + sr2lakqnIncT nG + 50) ?_ ?_ ?_ ?_ hNw le_rfl) ?_
  · -- start
    refine ⟨0, μ, ?_, fun x _ _ _ => rfl, fun k hk => by
      rw [hG0 k hk]; unfold sr2lakqnDg; rw [sr2lakqn_dec_zero]; rfl⟩
    simp only [State.mk.injEq, and_true, hLf]
    funext i
    simp only [Function.update_apply, frame]
    rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;> simp
  · -- one round
    rintro j σ hj - ⟨s, μ', rfl, hk, hGj⟩
    have hTj := sr2lakqn_tabs_keep hT hO hOG hk
    have hPc := sr2lakqnPc_meets (dp := dp + 1) hpa hpb hpc hL hstd lay nb tys a dd E p M mu pre A j
      (μ := μ') hj hty hlt hTj hGj hO (hW j hj) (hBT j hj) (by omega)
    light_call hPc using hLf with r μ1 ⟨rfl, hk1⟩
    have hs1 := hpart (j + 1) hj
    rw [sum_range_succ] at hs1
    have hsum : ((∑ c ∈ range j, CV c : ℕ) : ℤ) + ((CV j : ℕ) : ℤ) =
        ((∑ c ∈ range (j + 1), CV c : ℕ) : ℤ) := by rw [sum_range_succ]; push_cast; ring
    have hs1' : ((∑ c ∈ range j, CV c : ℕ) : ℤ) + ((CV j : ℕ) : ℤ) ≤ V := by
      exact_mod_cast hs1
    have hs0 : (0 : ℤ) ≤ ((CV j : ℕ) : ℤ) := Int.natCast_nonneg _
    have hs1'' : ((∑ c ∈ range j, CV c : ℕ) : ℤ) + ((sr2lakqnCV lay a dd E p M mu pre j : ℕ) : ℤ) ≤ V := hs1'
    have hs0'' : (0 : ℤ) ≤ ((sr2lakqnCV lay a dd E p M mu pre j : ℕ) : ℤ) := Int.natCast_nonneg _
    have hs1p := hs1''
    push_cast at hs1p
    have hs1u : ((∑ c ∈ range j, sr2lakqnCV lay a dd E p M mu pre c : ℕ) : ℤ) +
        ((sr2lakqnCV lay a dd E p M mu pre j : ℕ) : ℤ) ≤ V := hs1'
    have hs1v := hs1u
    push_cast at hs1v
    have hsumu : ((∑ c ∈ range j, sr2lakqnCV lay a dd E p M mu pre c : ℕ) : ℤ) +
        ((sr2lakqnCV lay a dd E p M mu pre j : ℕ) : ℤ) =
        ((∑ c ∈ range (j + 1), sr2lakqnCV lay a dd E p M mu pre c : ℕ) : ℤ) := hsum
    have hcs : (∑ x ∈ range j, ((CV x : ℕ) : ℤ)) =
        ((∑ c ∈ range j, sr2lakqnCV lay a dd E p M mu pre c : ℕ) : ℤ) := by push_cast; rfl
    have hcs' : (∑ x ∈ range (j + 1), ((CV x : ℕ) : ℤ)) =
        ((∑ c ∈ range (j + 1), sr2lakqnCV lay a dd E p M mu pre c : ℕ) : ℤ) := by push_cast; rfl
    have hcs'' : (∑ x ∈ range (j + 1), ((CV x : ℕ) : ℤ)) =
        ((∑ c ∈ range (j + 1), CV c : ℕ) : ℤ) := by push_cast; rfl
    have hcs3 : (∑ x ∈ range j, ((CV x : ℕ) : ℤ)) =
        ((∑ c ∈ range j, CV c : ℕ) : ℤ) := by push_cast; rfl
    light_set ((∑ c ∈ range (j + 1), CV c : ℕ) : ℤ) using hLf, hsum
    have hG1 : ∀ i < nG, μ1 (A.G + i) = sr2lakqnDg lay j i := fun i hi => by
      rw [hk1 _ (by omega) (Or.inl (by omega))]; exact hGj i hi
    have hR1 : ∀ i < nG, μ1 (RS + i) = (((sr2lakqnRsC lay).getD i 1 : ℕ) : ℤ) := fun i hi => by
      rw [hk1 _ (by omega) (Or.inl (by omega)), hk _ (by omega) (Or.inl (by omega))
        (Or.inl (by omega))]
      exact hRS i hi
    have hsp : A.PWA + lay.dIn ≤ lim.space := by
      have := hO.pwa; have := hO.pow; have := hO.exp; have := hO.wsd; have := hO.sp; omega
    have hInc := sr2lakqnInc_meets (dp := dp + 1) (G := A.G) (RS := RS) (len := nG) (W := 17)
      hL.inc hstd (μ := μ1) (sr2lakqnDg lay j) (fun i => (sr2lakqnRsC lay).getD i 1) hG1 hR1
      (fun i hi => sr2lakqn_dg_lt lay j i hi)
      (fun i hi => sr2lakqn_rsC_le lay _ (by
        rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi))
      (Or.inl g5) (by omega) (by omega) h17
    light_call hInc using hLf with r2 μ2 ⟨rfl, rfl⟩
    refine ⟨by simp [frame, setLocal, hLf], 0, sr2lakqnIncMem μ1 A.G (sr2lakqnDg lay j)
      (fun i => (sr2lakqnRsC lay).getD i 1) nG, ?_, ?_, ?_⟩
    · simp only [State.mk.injEq, and_true]
      rw [update_frame_setLocal]
      (try congr 1); (try simp [setLocal, hLf])
    · intro x h1 h2 h3
      unfold sr2lakqnIncMem
      rw [if_neg (by omega), hk1 x h1 h2, hk x h1 h2 h3]
    · intro k hk'
      unfold sr2lakqnIncMem
      rw [if_pos ⟨by omega, by omega⟩, show A.G + k - A.G = k by omega]
      unfold sr2lakqnDg
      rw [sr2lakqn_dec_succ _ _ _ (sr2lakqn_rsC_pos lay) hk']
  · -- done
    rintro σ - ⟨s, μ', rfl, hk, -⟩
    refine Ends.setTo ((∑ c ∈ range NT, CV c : ℕ) : ℤ) ?_ ?_ ?_
    · simp only [frame, setLocal, hLf]
      exact ⟨by simp, hk⟩
    · simp [Limits.Addr, abs_le, frame, hLf]
    · simp [Expr.cost]; refine Nat.le_sub_of_add_le ?_; ring_nf; omega
  · -- bound
    rintro j σ - - ⟨s, μ', rfl, -⟩
    simp [frame, hLf]
  · simp only [Expr.cost]; refine Nat.le_sub_of_add_le ?_; ring_nf; omega

end Tl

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
# W16(a) affine kind RAM, class tests: the prologue sums (`ModSr2LayAffineKindRamQNTopP`)

Prefix `sr2lakqnt`. **`sr2lakqntSS_meets`**: `Es` over the constant-table column 17 returns
`Σ_β Sh β = Σ_β |a_β| Sp β` (`sr2lakqdSh`), memory unchanged.
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

theorem sr2lakqnt_lay_len (lay : Sr2lakLay) :
    (sr2lakqLay lay).length = 28 + 18 * lay.nB := by
  unfold sr2lakqLay
  simp only [List.length_map, List.length_append, sr2lakqHdr_length, List.length_flatMap,
    sr2lakqBlk_length, List.map_const', List.sum_replicate, List.length_range, smul_eq_mul]
  unfold sr2lakqHW sr2lakqBW; ring

section SS

variable {lim : Limits} {P : Program} {p d : ℕ}

theorem sr2lakqntSS_meets (hp : P[p]? = some sr2lakqnEsBody) (hstd : Std lim) {μ : ℕ → ℤ}
    {LAY CT : ℕ} {nb : ℕ} {tys : ℕ → Sr2lakTy} {a : ℕ → ℤ} (lay : Sr2lakLay)
    (hty : Sr2lakqnTy lay nb tys) (hlay : Seg μ LAY (sr2lakqLay lay))
    (hct : Seg μ CT ((sr2lakqnCT nb tys a).map fun x : ℕ => (x : ℤ)))
    (hCT : CT + (sr2lakqnCT nb tys a).length ≤ lim.space)
    (hL : LAY + (sr2lakqLay lay).length ≤ lim.space)
    (hW : ((∑ β ∈ range lay.nB, sr2lakqdSh lay (sr2lakqnAB lay a) β : ℕ) : ℤ) + lim.space ≤
      lim.word) :
    Meets lim P p d [(LAY : ℤ), ((CT + 17 : ℕ) : ℤ), 18, (lay.nB : ℤ)] μ (sr2lakqnEsT lay.nB)
      fun r μ' => r = ((∑ β ∈ range lay.nB, sr2lakqdSh lay (sr2lakqnAB lay a) β : ℕ) : ℤ) ∧
        μ' = μ := by
  have hl28 := sr2lakqk_lay_len lay
  have hLen : (sr2lakqnCT nb tys a).length = sr2lakqnCO nb tys nb := sr2lakqn_ct_length nb tys a
  have hco : 18 * nb ≤ sr2lakqnCO nb tys nb := by unfold sr2lakqnCO; omega
  have hgB : ∀ β < lay.nB, μ (LAY + 28 + 18 * β) = ((lay.blkTy β : ℕ) : ℤ) := fun β hβ => by
    have := sr2lakqn_blkM hlay hβ (e := 0) (by norm_num)
    rw [Nat.add_zero] at this; rw [this]; rfl
  have hh : ∀ β < lay.nB, μ (CT + 17 + 18 * lay.blkTy β) =
      ((sr2lakqdSh lay (sr2lakqnAB lay a) β : ℕ) : ℤ) := fun β hβ => by
    have hg := hty.g β hβ
    have := sr2lakqn_ct_rowM hct hg (j := 17) (by norm_num)
    rw [show CT + 17 + 18 * lay.blkTy β = CT + 18 * lay.blkTy β + 17 by ring, this]
    have e1 : lay.ty β = tys (lay.blkTy β) := by unfold Sr2lakLay.ty; rw [hty.tys]
    unfold sr2lakqdSh sr2lakqdSp sr2lakqnAB
    rw [e1]
    simp [sr2lakqnRow, sr2lakqnSpan, Sr2lakTy.nO]
  refine (sr2lakqnEs_meets (p := p) (d := d) hp hstd (LAY := LAY) (X := CT + 17) (Y := 18)
    (nB := lay.nB) (W := ∑ β ∈ range lay.nB, sr2lakqdSh lay (sr2lakqnAB lay a) β)
    (fun β => lay.blkTy β) (fun β => sr2lakqdSh lay (sr2lakqnAB lay a) β) (μ := μ)
    ?_ ?_ ?_ ?_ le_rfl hW)
  · exact hgB
  · exact hh
  · have := sr2lakqnt_lay_len lay; omega
  · intro β hβ
    have hg := hty.g β hβ
    have : lay.blkTy β < nb := hg
    have h1 : 18 * lay.blkTy β + 18 ≤ 18 * nb := by omega
    omega

end SS

/-! ## The exponent cap `E` -/

/-- The per-type column of `E`: `⌈|u_g|⌉ · 17 (nF + nO)`. -/
noncomputable def sr2lakqntEG (nb : ℕ) (tys : ℕ → Sr2lakTy) (U : ℕ → ℚ) : List ℕ :=
  (List.range nb).map fun g => ⌈|U g|⌉₊ * (17 * ((tys g).nF + (tys g).nO))

section EE

variable {lim : Limits} {P : Program} {p d : ℕ}

theorem sr2lakqntE_meets (hp : P[p]? = some sr2lakqnEsBody) (hstd : Std lim) {μ : ℕ → ℤ}
    {LAY EG : ℕ} {nb : ℕ} {tys : ℕ → Sr2lakTy} {U : ℕ → ℚ} (lay : Sr2lakLay)
    (hty : Sr2lakqnTy lay nb tys) (hlay : Seg μ LAY (sr2lakqLay lay))
    (heg : Seg μ EG ((sr2lakqntEG nb tys U).map fun x : ℕ => (x : ℤ)))
    (hEG : EG + nb ≤ lim.space) (hL : LAY + (sr2lakqLay lay).length ≤ lim.space)
    (hW : ((sr2lakqEmax lay U : ℕ) : ℤ) + lim.space ≤ lim.word) :
    Meets lim P p d [(LAY : ℤ), (EG : ℤ), 1, (lay.nB : ℤ)] μ (sr2lakqnEsT lay.nB)
      fun r μ' => r = ((sr2lakqEmax lay U : ℕ) : ℤ) ∧ μ' = μ := by
  have hgB : ∀ β < lay.nB, μ (LAY + 28 + 18 * β) = ((lay.blkTy β : ℕ) : ℤ) := fun β hβ => by
    have := sr2lakqn_blkM hlay hβ (e := 0) (by norm_num)
    rw [Nat.add_zero] at this; rw [this]; rfl
  have hh : ∀ β < lay.nB, μ (EG + 1 * lay.blkTy β) =
      ((⌈|U (lay.blkTy β)|⌉₊ * (17 * ((lay.ty β).nF + (lay.ty β).nO)) : ℕ) : ℤ) := fun β hβ => by
    have hg : lay.blkTy β < nb := hty.g β hβ
    have hl : lay.blkTy β < (sr2lakqntEG nb tys U).length := by simp [sr2lakqntEG, hg]
    have e1 : lay.ty β = tys (lay.blkTy β) := by unfold Sr2lakLay.ty; rw [hty.tys]
    rw [Nat.one_mul, heg _ (by simpa using hl)]
    simp [sr2lakqntEG, e1, hg]
  refine (sr2lakqnEs_meets (p := p) (d := d) hp hstd (LAY := LAY) (X := EG) (Y := 1)
    (nB := lay.nB) (W := sr2lakqEmax lay U) (fun β => lay.blkTy β)
    (fun β => ⌈|U (lay.blkTy β)|⌉₊ * (17 * ((lay.ty β).nF + (lay.ty β).nO))) (μ := μ)
    ?_ ?_ ?_ ?_ (le_of_eq rfl) hW)
  · exact hgB
  · exact hh
  · have := sr2lakqnt_lay_len lay; omega
  · intro β hβ
    have hg : lay.blkTy β < nb := hty.g β hβ
    omega

end EE

/-! ## The exponent range -/

theorem sr2lakqnt_a_le (u : ℚ) (d : ℕ) : (⌊u * d⌋).natAbs ≤ d * ⌈|u|⌉₊ := by
  have hc : |u| ≤ (⌈|u|⌉₊ : ℚ) := Nat.le_ceil _
  have hd : (0 : ℚ) ≤ d := Nat.cast_nonneg _
  have h1 : |u * d| ≤ (⌈|u|⌉₊ : ℚ) * d := by
    rw [abs_mul, abs_of_nonneg hd]; exact mul_le_mul_of_nonneg_right hc hd
  have h2 := abs_le.1 h1
  have h3 : ⌊u * d⌋ ≤ ((⌈|u|⌉₊ * d : ℕ) : ℤ) := by
    have := (Int.floor_le (u * d)).trans h2.2
    exact_mod_cast this
  have h4 : -((⌈|u|⌉₊ * d : ℕ) : ℤ) ≤ ⌊u * d⌋ := by
    apply Int.le_floor.2
    push_cast
    linarith
  have : (⌈|u|⌉₊ * d : ℕ) = d * ⌈|u|⌉₊ := Nat.mul_comm _ _
  omega

theorem sr2lakqnt_exp_lt (dd E SS x : ℕ) (hd : 1 ≤ dd) (hS : SS ≤ dd * E) (hx : x < 2 * SS + 1) :
    sr2lakqdE dd (dd * E - SS) x < 2 * E + 2 := by
  unfold sr2lakqdE
  apply Nat.div_lt_of_lt_mul
  have e : dd * (2 * E + 2) = 2 * (dd * E) + 2 * dd := by ring
  rw [e]
  omega

theorem sr2lakqnt_ss_le {nb : ℕ} {tys : ℕ → Sr2lakTy} {a : ℕ → ℤ} {U : ℕ → ℚ} {dd : ℕ}
    (lay : Sr2lakLay) (hty : Sr2lakqnTy lay nb tys)
    (ha : ∀ g < nb, (a g).natAbs ≤ dd * ⌈|U g|⌉₊) :
    ∑ β ∈ range lay.nB, sr2lakqdSh lay (sr2lakqnAB lay a) β ≤ dd * sr2lakqEmax lay U := by
  unfold sr2lakqEmax
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun β hβ => ?_
  have hg : lay.blkTy β < nb := hty.g β (Finset.mem_range.1 hβ)
  unfold sr2lakqdSh sr2lakqdSp sr2lakqnAB
  calc (a (lay.blkTy β)).natAbs * (17 * ((lay.ty β).nF + (lay.ty β).nO))
      ≤ (dd * ⌈|U (lay.blkTy β)|⌉₊) * (17 * ((lay.ty β).nF + (lay.ty β).nO)) :=
        Nat.mul_le_mul_right _ (ha _ hg)
    _ = _ := by ring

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

ram_light_side_override
ram_light_flat_override


/-!
# W16(a) affine kind RAM, class tests: the top body (`ModSr2LayAffineKindRamQNTopB`)

Prefix `sr2lakqnt`. `sr2lakqntBody b nb tys a dd p Wap NCm SPm` (args `[|pre|, FR, LAY, MT, SC]`)
reads the header, lays out the areas from `SC` (CT, EG, RS, G, PPS, PPT, PA, PWA, POW, EXP, WS, LAW,
DP), writes the tables, computes `SS, E, D0, XM1, NP, NTb`, and calls the loop `Tl` at `b + 27`.
Program layout: `b+1..b+26` library + Pc, `b+27` Tl, `b+28..30` Rs/Pp/Pa, `b+31` Prod,
`b+32` lkrc (CT), `b+33` lkrc (EG), `b+34` writer stage.
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

/-- The top body. Locals: `5 nB, 6 dX, 7 dZ, 8 AP, 9 SP, 10 RL, 11 TP, 12 RT, 13 dIn, 14 nG,
15 EG, 16 RS, 17 G, 18 PPS, 19 PPT, 20 PA, 21 PWA, 22 SS, 23 E, 24 D0, 25 XM1, 26 NP, 27 POW,
28 EXP, 29 WS, 30 LAW, 31 DP, 32 NTb, 33 sink`. -/
noncomputable def sr2lakqntBody (b nb : ℕ) (tys : ℕ → Sr2lakTy) (a : ℕ → ℤ)
    (dd p Wap NCm SPm : ℕ) : Stmt :=
  .set 5 (M (v 2)) ;; .set 6 (M (v 2 +' k 1)) ;; .set 7 (M (v 2 +' k 2)) ;;
  .set 8 (M (v 2 +' k 3)) ;; .set 9 (M (v 2 +' k 4)) ;; .set 10 (M (v 2 +' k 5)) ;;
  .set 11 (M (v 2 +' k 6)) ;; .set 12 (M (v 2 +' k 7)) ;; .set 13 (M (v 2 +' k 11)) ;;
  .set 14 (v 7 +' v 6 +' k 2 *' ((v 12 +' v 11) +' (v 10 +' v 9 +' v 8))) ;;
  .set 15 (v 4 +' k (sr2lakqnCT nb tys a).length) ;;
  .set 16 (v 15 +' k nb) ;; .set 17 (v 16 +' v 14) ;; .set 18 (v 17 +' v 14) ;;
  .set 19 (v 18 +' (v 10 +' v 9 +' v 8)) ;; .set 20 (v 19 +' (v 12 +' v 11)) ;;
  .set 21 (v 20 +' v 13) ;;
  .call (b + 34) [v 2, v 4, v 16, v 17, v 18, v 19, v 20] 33 ;;
  .call (b + 33) [v 15] 33 ;;
  .call (b + 22) [v 2, v 4 +' k 17, k 18, v 5] 22 ;;
  .call (b + 22) [v 2, v 15, k 1, v 5] 23 ;;
  .set 24 (k dd *' v 23 -' v 22) ;; .set 25 (k 2 *' v 22 +' k 1) ;;
  .set 26 (k 2 *' v 23 +' k (2 + Wap)) ;; .set 27 (v 21 +' v 13) ;;
  .call (b + 21) [v 27, v 26, k 1, k 2, k 0] 33 ;;
  .set 28 (v 27 +' v 26) ;;
  .call (b + 20) [v 27, v 24, k dd, v 25, v 28] 33 ;;
  .set 29 (v 28 +' v 25) ;; .set 30 (v 29 +' k (3 * NCm)) ;; .set 31 (v 30 +' k (SPm + 1)) ;;
  .call (b + 31) [v 16, v 14] 32 ;;
  .call (b + 27) [v 4, v 2, v 17, v 1, v 0, v 21, v 27, v 29, v 30, v 31, v 3, v 18, v 19, v 20,
    v 28, v 25, k p, v 16, v 14, v 32] 33 ;;
  .set 0 (v 33)

/-- The time of the top body. -/
def sr2lakqntT (nCT nb nG nS nT dIn NP XM1 D0 dd NTb PcT nB : ℕ) : ℕ :=
  sr2lakqntWT nCT nG nS nT dIn + 5 * nb + 2 * sr2lakqnEsT nB + sr2lakqnAffT NP +
    sr2lakqdExpT D0 dd XM1 + sr2lakqntProdT nG + sr2lakqnTlT NTb PcT nG + 1000

/-- The addresses of the areas. -/
def sr2lakqntAd (lay : Sr2lakLay) (nCT nb NP XM1 NCm SPm LAY MT FR SC : ℕ) : Sr2lakqnAd where
  CT := SC
  LAY := LAY
  MT := MT
  FR := FR
  G := SC + nCT + nb + (sr2lakqnRsC lay).length
  PPS := SC + nCT + nb + 2 * (sr2lakqnRsC lay).length
  PPT := SC + nCT + nb + 2 * (sr2lakqnRsC lay).length + (lay.RL + lay.SP + lay.AP)
  PA := SC + nCT + nb + 2 * (sr2lakqnRsC lay).length + (lay.RL + lay.SP + lay.AP) +
    (lay.RT + lay.TP)
  PWA := SC + nCT + nb + 2 * (sr2lakqnRsC lay).length + (lay.RL + lay.SP + lay.AP) +
    (lay.RT + lay.TP) + lay.dIn
  POW := SC + nCT + nb + 2 * (sr2lakqnRsC lay).length + (lay.RL + lay.SP + lay.AP) +
    (lay.RT + lay.TP) + 2 * lay.dIn
  EXP := SC + nCT + nb + 2 * (sr2lakqnRsC lay).length + (lay.RL + lay.SP + lay.AP) +
    (lay.RT + lay.TP) + 2 * lay.dIn + NP
  WS := SC + nCT + nb + 2 * (sr2lakqnRsC lay).length + (lay.RL + lay.SP + lay.AP) +
    (lay.RT + lay.TP) + 2 * lay.dIn + NP + XM1
  LAW := SC + nCT + nb + 2 * (sr2lakqnRsC lay).length + (lay.RL + lay.SP + lay.AP) +
    (lay.RT + lay.TP) + 2 * lay.dIn + NP + XM1 + 3 * NCm
  DP := SC + nCT + nb + 2 * (sr2lakqnRsC lay).length + (lay.RL + lay.SP + lay.AP) +
    (lay.RT + lay.TP) + 2 * lay.dIn + NP + XM1 + 3 * NCm + (SPm + 1)
  NP := NP


/-- The word facts of the top body. -/
structure Sr2lakqntWd (lim : Limits) (lay : Sr2lakLay) (nb : ℕ) (tys : ℕ → Sr2lakTy) (a : ℕ → ℤ)
    (U : ℕ → ℚ) (dd p Wap NCm SPm W0 : ℕ) : Prop where
  w0 : (W0 : ℤ) + lim.space ≤ lim.word
  ct : ∀ x ∈ sr2lakqnCT nb tys a, x ≤ W0
  eg : ∀ x ∈ sr2lakqntEG nb tys U, x ≤ W0
  nct : (sr2lakqnCT nb tys a).length ≤ W0
  fnb : nb ≤ W0
  fdd : dd ≤ W0
  fp : p ≤ W0
  wap : 2 + Wap ≤ W0
  nc : 3 * NCm ≤ W0
  sp : SPm + 1 ≤ W0
  ls : lay.labS ≤ W0
  lt : lay.labT ≤ W0
  pw : 2 ^ (2 * sr2lakqEmax lay U + 2 + Wap) ≤ W0
  ex : sr2lakqdD0 lay (sr2lakqnAB lay a) dd (sr2lakqEmax lay U) + sr2lakqnXM1 lay a + 2 * dd + 1 ≤ W0
  nt : sr2lagNTb lay ≤ W0
  e : sr2lakqEmax lay U ≤ W0
  ss : ∑ β ∈ range lay.nB, sr2lakqdSh lay (sr2lakqnAB lay a) β ≤ W0
  de : dd * sr2lakqEmax lay U ≤ W0

theorem sr2lakqnt_xm1 (lay : Sr2lakLay) (a : ℕ → ℤ) :
    sr2lakqnXM1 lay a = 2 * (∑ β ∈ range lay.nB, sr2lakqdSh lay (sr2lakqnAB lay a) β) + 1 := by
  unfold sr2lakqnXM1 sr2lakqdXM; rw [Finset.mul_sum]

theorem sr2lakqnt_prod_getD (l : List ℕ) : ∏ i ∈ range l.length, l.getD i 1 = l.prod := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.length_cons, Finset.prod_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero, ih, List.prod_cons]; ring

section Top

variable {lim : Limits} {P : Program} {b d : ℕ}

set_option maxRecDepth 20000 in
set_option maxHeartbeats 64000000 in
theorem sr2lakqnt_meets {nb : ℕ} {tys : ℕ → Sr2lakTy} {a : ℕ → ℤ} {U : ℕ → ℚ}
    {dd p Wap NCm SPm : ℕ}
    (hp : P[b]? = some (sr2lakqntBody b nb tys a dd p Wap NCm SPm))
    (hL : Sr2lakqnLib P b) (hpa : P[b + 25]? = some (sr2lakqnPcABody b))
    (hpb : P[b + 24]? = some (sr2lakqnPcBBody b)) (hpc : P[b + 26]? = some (sr2lakqnPcCBody b))
    (hTl : P[b + 27]? = some (sr2lakqnTlBody b))
    (hRs : P[b + 28]? = some (sr2lakqntRsBody (b + 21)))
    (hPp : P[b + 29]? = some (sr2lakqntPpBody (b + 21)))
    (hPa : P[b + 30]? = some (sr2lakqntPaBody (b + 21)))
    (hPr : P[b + 31]? = some sr2lakqntProdBody)
    (hct : P[b + 32]? = some (sr2lkrcBody (sr2lakqnCT nb tys a)))
    (heg : P[b + 33]? = some (sr2lkrcBody (sr2lakqntEG nb tys U)))
    (hW : P[b + 34]? = some (sr2lakqntWBody b)) (hstd : Std lim)
    {μ : ℕ → ℤ} {LAY MT FR SC : ℕ} (lay : Sr2lakLay) {M : ℕ} (mu : ℕ → ℕ → ℕ) (pre : List ℕ)
    {WE WC BT V W0 : ℕ}
    (hty : Sr2lakqnTy lay nb tys) (hlt : ∀ x ∈ pre, x < sr2lagRad lay) (hdd : 1 ≤ dd)
    (ha : ∀ g < nb, (a g).natAbs ≤ dd * ⌈|U g|⌉₊)
    (hWap : ∀ β < lay.nB, (lay.ty β).ap + (lay.ty β).tp ≤ Wap)
    (hNC : ∀ β < lay.nB, sr2lakqnNC (lay.ty β) ≤ NCm)
    (hSP : ∀ β < lay.nB, sr2lakqnSpan (lay.ty β) ≤ SPm)
    (hlay : Seg μ LAY (sr2lakqLay lay))
    (hmt : ∀ ls < lay.labS, ∀ lt < lay.labT, μ (MT + ls * lay.labT + lt) = mu ls lt)
    (hmm : μ (MT + lay.labS * lay.labT) = M) (hfr : Sr2lcDigitsAt μ FR pre)
    (hsc1 : LAY + (sr2lakqLay lay).length ≤ SC) (hsc2 : MT + lay.labS * lay.labT + 1 ≤ SC)
    (hsc3 : FR + pre.length ≤ SC)
    (hsp : (sr2lakqntAd lay (sr2lakqnCT nb tys a).length nb (2 * sr2lakqEmax lay U + 2 + Wap)
        (sr2lakqnXM1 lay a) NCm SPm LAY MT FR SC).DP +
        sr2lakqnOffB (sr2lakqdSh lay (sr2lakqnAB lay a)) lay.nB +
        sr2lakqnLenB (sr2lakqdSh lay (sr2lakqnAB lay a)) lay.nB ≤ lim.space)
    (hWd : Sr2lakqntWd lim lay nb tys a U dd p Wap NCm SPm W0)
    (hW' : ∀ c < sr2lagNTb lay, Sr2lakqnCW lay a dd (sr2lakqEmax lay U) M mu pre lim p c WE WC)
    (hBT : ∀ c < sr2lagNTb lay, ∀ β < lay.nB, sr2lakqnBcLTc lay a pre c β ≤ BT)
    (hV : ∑ c ∈ range (sr2lagNTb lay), sr2lakqnCV lay a dd (sr2lakqEmax lay U) p M mu pre c ≤ V)
    (hVw : (V : ℤ) + lim.space ≤ lim.word) (h17 : (17 : ℤ) + lim.space ≤ lim.word)
    (hd : d + 20 < lim.depth) :
    Meets lim P b d [(pre.length : ℤ), (FR : ℤ), (LAY : ℤ), (MT : ℤ), (SC : ℤ)] μ
      (sr2lakqntT (sr2lakqnCT nb tys a).length nb (sr2lakqnRsC lay).length
        (lay.RL + lay.SP + lay.AP) (lay.RT + lay.TP) lay.dIn (2 * sr2lakqEmax lay U + 2 + Wap)
        (sr2lakqnXM1 lay a)
        (sr2lakqdD0 lay (sr2lakqnAB lay a) dd (sr2lakqEmax lay U)) dd (sr2lagNTb lay)
        (sr2lakqnPcT lay a BT) lay.nB)
      fun r μ' => r = ((∑ c ∈ range (sr2lagNTb lay),
          sr2lakqnCV lay a dd (sr2lakqEmax lay U) p M mu pre c : ℕ) : ℤ) ∧ ∀ x < SC, μ' x = μ x := by
  refine Meets.of_body hp ?_
  unfold sr2lakqntBody sr2lakqntT
  have hsw := hstd.space_le
  have hc100 := hstd.const_le
  have hh : ∀ i < 28, μ (LAY + i) = (((sr2lakqHdr lay).getD i 0 : ℕ) : ℤ) :=
    fun i hi => sr2lakqep_hdr hlay hi
  have hH0 : μ LAY = lay.nB := by
    have := hh 0 (by norm_num); rw [Nat.add_zero] at this; rw [this]; rfl
  have hH1 : μ (LAY + 1) = lay.dX := by rw [hh 1 (by norm_num)]; rfl
  have hH2 : μ (LAY + 2) = lay.dZ := by rw [hh 2 (by norm_num)]; rfl
  have hH3 : μ (LAY + 3) = lay.AP := by rw [hh 3 (by norm_num)]; rfl
  have hH4 : μ (LAY + 4) = lay.SP := by rw [hh 4 (by norm_num)]; rfl
  have hH5 : μ (LAY + 5) = lay.RL := by rw [hh 5 (by norm_num)]; rfl
  have hH6 : μ (LAY + 6) = lay.TP := by rw [hh 6 (by norm_num)]; rfl
  have hH7 : μ (LAY + 7) = lay.RT := by rw [hh 7 (by norm_num)]; rfl
  have hH11 : μ (LAY + 11) = lay.dIn := by rw [hh 11 (by norm_num)]; rfl
  have hlen := sr2lakqn_rsC_length lay
  have hdI : lay.dIn = lay.dX + lay.dZ + (lay.AP + lay.SP + lay.RL) + (lay.TP + lay.RT) := rfl
  have hL28 := sr2lakqnt_lay_len lay
  simp only [sr2lakqntAd] at hsp
  have a1 : ((LAY : ℤ) + 1).toNat = LAY + 1 := by omega
  have a2 : ((LAY : ℤ) + 2).toNat = LAY + 2 := by omega
  have a3 : ((LAY : ℤ) + 3).toNat = LAY + 3 := by omega
  have a4 : ((LAY : ℤ) + 4).toNat = LAY + 4 := by omega
  have a5 : ((LAY : ℤ) + 5).toNat = LAY + 5 := by omega
  have a6 : ((LAY : ℤ) + 6).toNat = LAY + 6 := by omega
  have a7 : ((LAY : ℤ) + 7).toNat = LAY + 7 := by omega
  have a11 : ((LAY : ℤ) + 11).toNat = LAY + 11 := by omega
  obtain ⟨EGa, hEG⟩ : ∃ n, n = SC + (sr2lakqnCT nb tys a).length := ⟨_, rfl⟩
  obtain ⟨RSa, hRS⟩ : ∃ n, n = EGa + nb := ⟨_, rfl⟩
  obtain ⟨Ga, hGa⟩ : ∃ n, n = RSa + (sr2lakqnRsC lay).length := ⟨_, rfl⟩
  obtain ⟨PPSa, hPPS⟩ : ∃ n, n = Ga + (sr2lakqnRsC lay).length := ⟨_, rfl⟩
  obtain ⟨PPTa, hPPT⟩ : ∃ n, n = PPSa + (lay.RL + lay.SP + lay.AP) := ⟨_, rfl⟩
  obtain ⟨PAa, hPA⟩ : ∃ n, n = PPTa + (lay.RT + lay.TP) := ⟨_, rfl⟩
  obtain ⟨PWAa, hPWA⟩ : ∃ n, n = PAa + lay.dIn := ⟨_, rfl⟩
  have hsp1 : PWAa + lay.dIn ≤ lim.space := by omega
  light_set (lay.nB : ℤ) using hH0
  light_set (lay.dX : ℤ) using a1, hH1
  light_set (lay.dZ : ℤ) using a2, hH2
  light_set (lay.AP : ℤ) using a3, hH3
  light_set (lay.SP : ℤ) using a4, hH4
  light_set (lay.RL : ℤ) using a5, hH5
  light_set (lay.TP : ℤ) using a6, hH6
  light_set (lay.RT : ℤ) using a7, hH7
  light_set (lay.dIn : ℤ) using a11, hH11
  light_set ((sr2lakqnRsC lay).length : ℤ) using hlen
  light_set (EGa : ℤ) using hEG
  light_set (RSa : ℤ) using hRS
  light_set (Ga : ℤ) using hGa
  light_set (PPSa : ℤ) using hPPS
  light_set (PPTa : ℤ) using hPPT
  light_set (PAa : ℤ) using hPA
  light_set (PWAa : ℤ) using hPWA
  have hW0 := hWd.w0
  have hCTl : ∀ x ∈ sr2lakqnCT nb tys a, (x : ℤ) ≤ lim.word := fun x hx => by
    have := hWd.ct x hx; omega
  have hEGl : ∀ x ∈ sr2lakqntEG nb tys U, (x : ℤ) ≤ lim.word := fun x hx => by
    have := hWd.eg x hx; omega
  have hlS : (lay.labS : ℤ) ≤ lim.word := by have := hWd.ls; omega
  have hlT : (lay.labT : ℤ) ≤ lim.word := by have := hWd.lt; omega
  have hEGlen : (sr2lakqntEG nb tys U).length = nb := by simp [sr2lakqntEG]
  light_call (sr2lakqntW_meets (d := d + 1) hW (sr2lakqnCT nb tys a) hct hRs hPp hPa hL.aff hstd
    (LAY := LAY) (CT := SC) (RS := RSa) (G := Ga) (PPS := PPSa) (PPT := PPTa) (PA := PAa) lay hlay
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hCTl hlS hlT
    (by omega))
    with r1 μ1 ⟨h1, c1, iR, iG, iPS, iPT, iPA, f1⟩
  have F1 : ∀ x, (x < SC ∨ (SC + (sr2lakqnCT nb tys a).length ≤ x ∧ x < RSa) ∨ PWAa ≤ x) →
      μ1 x = μ x := fun x hx => f1 x (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega)
  have hlay1 : Seg μ1 LAY (sr2lakqLay lay) := fun i hi => by
    rw [F1 _ (Or.inl (by omega))]; exact hlay i hi
  light_call (sr2lkrc_meets (dp := d + 1) heg (A := EGa) (l := sr2lakqntEG nb tys U) (μ := μ1)
    (by omega) hsw hEGl) using hEGlen with r2 μ2 ⟨c2, f2⟩
  have F2 : ∀ x, (x < EGa ∨ EGa + nb ≤ x) → μ2 x = μ1 x := fun x hx => by
    rw [hEGlen] at f2; exact f2 x hx
  have hlay2 : Seg μ2 LAY (sr2lakqLay lay) := fun i hi => by
    rw [F2 _ (Or.inl (by omega)), F1 _ (Or.inl (by omega))]; exact hlay i hi
  have hct2 : Seg μ2 SC ((sr2lakqnCT nb tys a).map fun x : ℕ => (x : ℤ)) := fun i hi => by
    simp only [List.length_map] at hi
    rw [F2 _ (Or.inl (by omega))]; exact c1 i (by simpa using hi)
  have heg2 : Seg μ2 EGa ((sr2lakqntEG nb tys U).map fun x : ℕ => (x : ℤ)) := c2
  obtain ⟨SS, hSSd⟩ : ∃ s, s = ∑ β ∈ range lay.nB, sr2lakqdSh lay (sr2lakqnAB lay a) β :=
    ⟨_, rfl⟩
  have hSSw : ((∑ β ∈ range lay.nB, sr2lakqdSh lay (sr2lakqnAB lay a) β : ℕ) : ℤ) + lim.space ≤
      lim.word := by have := hWd.ss; omega
  have hEw : ((sr2lakqEmax lay U : ℕ) : ℤ) + lim.space ≤ lim.word := by have := hWd.e; omega
  have hxm1 : sr2lakqnXM1 lay a = 2 * SS + 1 := by rw [sr2lakqnt_xm1, hSSd]
  have hSle : SS ≤ dd * sr2lakqEmax lay U := by rw [hSSd]; exact sr2lakqnt_ss_le lay hty ha
  have hD0 : sr2lakqdD0 lay (sr2lakqnAB lay a) dd (sr2lakqEmax lay U) + SS =
      dd * sr2lakqEmax lay U := by
    unfold sr2lakqdD0; rw [← hSSd]; omega
  light_call (sr2lakqntSS_meets (d := d + 1) hL.es hstd (LAY := LAY) (CT := SC) lay hty hlay2
    hct2 (by omega) (by omega) hSSw) with r3 μ3 ⟨h3, rfl⟩
  rw [← hSSd] at h3
  subst h3
  light_call (sr2lakqntE_meets (d := d + 1) hL.es hstd (LAY := LAY) (EG := EGa) lay hty hlay2
    heg2 (by omega) (by omega) hEw) with r4 μ4 ⟨h4, rfl⟩
  subst h4
  have hK1 := hWd.fdd; have hK2 := hWd.fp; have hK3 := hWd.wap; have hK4 := hWd.nc
  have hK5 := hWd.sp
  have hdE : ((dd : ℤ) * ((sr2lakqEmax lay U : ℕ) : ℤ)) ≤ lim.word := by
    have h := hWd.de; have : ((dd * sr2lakqEmax lay U : ℕ) : ℤ) ≤ lim.word := by omega
    push_cast at this; exact this
  have hNPw : 2 * sr2lakqEmax lay U + 2 + Wap ≤ W0 := by
    have := hWd.pw; have := Nat.lt_two_pow_self (n := 2 * sr2lakqEmax lay U + 2 + Wap); omega
  light_set ((sr2lakqdD0 lay (sr2lakqnAB lay a) dd (sr2lakqEmax lay U) : ℕ) : ℤ) using hD0
  light_set ((sr2lakqnXM1 lay a : ℕ) : ℤ) using hxm1
  light_set (((2 * sr2lakqEmax lay U + 2 + Wap : ℕ)) : ℤ)
  obtain ⟨POWa, hPOW⟩ : ∃ n, n = PWAa + lay.dIn := ⟨_, rfl⟩
  obtain ⟨EXPa, hEXP⟩ : ∃ n, n = POWa + (2 * sr2lakqEmax lay U + 2 + Wap) := ⟨_, rfl⟩
  light_set (POWa : ℤ) using hPOW
  have hgeo : ∀ j ≤ 2 * sr2lakqEmax lay U + 2 + Wap,
      ((sr2lakqnIt 2 0 1 j : ℕ) : ℤ) ≤ lim.word := fun j hj => by
    rw [sr2lakqn_it_geo, one_mul]
    have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) hj
    have := hWd.pw
    omega
  light_call (sr2lakqnAff_meets (d := d + 1) hL.aff hstd (OUT := POWa)
    (n := 2 * sr2lakqEmax lay U + 2 + Wap) (s := 1) (r := 2) (q := 0) (μ := μ4)
    (by omega) hgeo (by omega) (by omega)) using hEGlen with r5 μ5 ⟨h5, h5m⟩
  have hlow5 : ∀ x, x < POWa → μ5 x = μ4 x := fun x hx => by
    rw [h5m]; exact sr2lakqn_arr_out _ _ _ _ _ (Or.inl hx)
  light_set (EXPa : ℤ) using hEXP
  have hdE0 : sr2lakqdD0 lay (sr2lakqnAB lay a) dd (sr2lakqEmax lay U) =
      dd * sr2lakqEmax lay U - SS := by unfold sr2lakqdD0; rw [hSSd]
  have hpow5 : ∀ e < 2 * sr2lakqEmax lay U + 2 + Wap, μ5 (POWa + e) = ((2 ^ e : ℕ) : ℤ) :=
    fun e he => by
      rw [h5m, sr2lakqn_arr_in _ _ _ _ _ he, sr2lakqn_it_geo, one_mul]
  have hne : ∀ x < sr2lakqnXM1 lay a, sr2lakqdE dd (sr2lakqdD0 lay (sr2lakqnAB lay a) dd
      (sr2lakqEmax lay U)) x < 2 * sr2lakqEmax lay U + 2 + Wap := fun x hx => by
    rw [hdE0]
    have := sr2lakqnt_exp_lt dd (sr2lakqEmax lay U) SS x hdd hSle (by omega)
    omega
  light_call (sr2lakqdExp_meets (dp := d + 1) (iDiv := b + 1) hL.exp hL.div hstd (POW := POWa)
    (OUT := EXPa) (ne := 2 * sr2lakqEmax lay U + 2 + Wap) hdd hpow5 hne (by omega) (by omega)
    (by have := hWd.ex; omega) (by omega)) with r6 μ6 ⟨h6, e6, f6⟩
  have hlow6 : ∀ x, x < EXPa → μ6 x = μ5 x := fun x hx => f6 x (Or.inl hx)
  obtain ⟨WSa, hWS⟩ : ∃ n, n = EXPa + sr2lakqnXM1 lay a := ⟨_, rfl⟩
  obtain ⟨LAWa, hLAW⟩ : ∃ n, n = WSa + 3 * NCm := ⟨_, rfl⟩
  obtain ⟨DPa, hDP⟩ : ∃ n, n = LAWa + (SPm + 1) := ⟨_, rfl⟩
  light_set (WSa : ℤ) using hWS
  light_set (LAWa : ℤ) using hLAW
  light_set (DPa : ℤ) using hDP
  have G6 : ∀ x, x < POWa → μ6 x = μ4 x := fun x hx => by
    rw [hlow6 x (by omega), hlow5 x hx]
  have G6' : ∀ x, x < SC → μ6 x = μ x := fun x hx => by
    rw [G6 x (by omega), F2 x (Or.inl (by omega)), F1 x (Or.inl hx)]
  have hRS6 : ∀ i < (sr2lakqnRsC lay).length,
      μ6 (RSa + i) = (((sr2lakqnRsC lay).getD i 1 : ℕ) : ℤ) := fun i hi => by
    rw [G6 _ (by omega), F2 _ (Or.inr (by omega))]; exact iR i hi
  have hG6 : ∀ i < (sr2lakqnRsC lay).length, μ6 (Ga + i) = 0 := fun i hi => by
    rw [G6 _ (by omega), F2 _ (Or.inr (by omega))]; exact iG i hi
  have hPS6 : ∀ i < lay.RL + lay.SP + lay.AP,
      μ6 (PPSa + i) = ((sr2lakqnPP (sr2lakqnRsS lay) i : ℕ) : ℤ) := fun i hi => by
    rw [G6 _ (by omega), F2 _ (Or.inr (by omega))]; exact iPS i hi
  have hPT6 : ∀ i < lay.RT + lay.TP,
      μ6 (PPTa + i) = ((sr2lakqnPP (sr2lakqnRsT lay) i : ℕ) : ℤ) := fun i hi => by
    rw [G6 _ (by omega), F2 _ (Or.inr (by omega))]; exact iPT i hi
  have hPA6 : ∀ i < lay.dIn, μ6 (PAa + i) = ((sr2lakqnPwA lay i : ℕ) : ℤ) := fun i hi => by
    rw [G6 _ (by omega), F2 _ (Or.inr (by omega))]; exact iPA i hi
  have hCT6 : Seg μ6 SC ((sr2lakqnCT nb tys a).map fun x : ℕ => (x : ℤ)) := fun i hi => by
    simp only [List.length_map] at hi
    rw [G6 _ (by omega), F2 _ (Or.inl (by omega))]; exact c1 i (by simpa using hi)
  have hlay6 : Seg μ6 LAY (sr2lakqLay lay) := fun i hi => by
    rw [G6' _ (by omega)]; exact hlay i hi
  have hpow6 : ∀ i < 2 * sr2lakqEmax lay U + 2 + Wap, μ6 (POWa + i) = ((2 ^ i : ℕ) : ℤ) :=
    fun i hi => by rw [hlow6 _ (by omega)]; exact hpow5 i hi
  have hNTw : ((sr2lagNTb lay : ℕ) : ℤ) + lim.space ≤ lim.word := by have := hWd.nt; omega
  light_call (sr2lakqntProd_meets (d := d + 1) hPr hstd (μ := μ6) (A := RSa)
    (n := (sr2lakqnRsC lay).length) (W := sr2lagNTb lay) (fun i => (sr2lakqnRsC lay).getD i 1)
    hRS6 (by omega) (le_of_eq ((sr2lakqnt_prod_getD _).trans (sr2lakqn_rsC_prod lay)))
    (fun i hi => by
      rw [List.getD_eq_getElem _ _ hi]; exact sr2lakqn_rsC_pos lay _ (List.getElem_mem hi))
    hNTw) with r7 μ7 ⟨h7, h7m⟩
  have h7' : r7 = ((sr2lagNTb lay : ℕ) : ℤ) := by
    rw [h7]; congr 1; exact (sr2lakqnt_prod_getD _).trans (sr2lakqn_rsC_prod lay)
  subst h7'
  have h7m' : μ6 = μ7 := h7m.symm
  subst h7m'
  have hNw : ((sr2lagNTb lay : ℕ) : ℤ) ≤ lim.word := by have := hWd.nt; omega
  obtain ⟨A, hAdef⟩ : ∃ A, A = sr2lakqntAd lay (sr2lakqnCT nb tys a).length nb
      (2 * sr2lakqEmax lay U + 2 + Wap) (sr2lakqnXM1 lay a) NCm SPm LAY MT FR SC := ⟨_, rfl⟩
  have hA : A.CT = SC ∧ A.LAY = LAY ∧ A.MT = MT ∧ A.FR = FR ∧ A.G = Ga ∧ A.PPS = PPSa ∧
      A.PPT = PPTa ∧ A.PA = PAa ∧ A.PWA = PWAa ∧ A.POW = POWa ∧ A.EXP = EXPa ∧ A.WS = WSa ∧
      A.LAW = LAWa ∧ A.DP = DPa ∧ A.NP = 2 * sr2lakqEmax lay U + 2 + Wap := by
    rw [hAdef]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp only [sr2lakqntAd] <;> omega
  obtain ⟨hA1, hA2, hA3, hA4, hA5, hA6, hA7, hA8, hA9, hA10, hA11, hA12, hA13, hA14, hA15⟩ := hA
  have hmtlt : ∀ ls < lay.labS, ∀ lt < lay.labT, ls * lay.labT + lt < lay.labS * lay.labT :=
    fun ls hls lt hlt => by
      have : ls * lay.labT + lt < (ls + 1) * lay.labT := by rw [Nat.succ_mul]; omega
      have : (ls + 1) * lay.labT ≤ lay.labS * lay.labT := Nat.mul_le_mul_right _ hls
      omega
  have hT : Sr2lakqnTabs lay nb tys a dd (sr2lakqEmax lay U) M mu pre A μ6 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hA2]; exact hlay6
    · rw [hA1]; exact hCT6
    · intro i hi; rw [hA6]; exact hPS6 i hi
    · intro i hi; rw [hA7]; exact hPT6 i hi
    · intro i hi; rw [hA8]; exact hPA6 i hi
    · intro i hi; rw [hA15] at hi; rw [hA10]; exact hpow6 i hi
    · intro x hx; rw [hA11]; exact e6 x (by omega)
    · intro ls hls lt hlt
      have := hmtlt ls hls lt hlt
      rw [hA3, G6' _ (by omega)]; exact hmt ls hls lt hlt
    · rw [hA3, G6' _ (by omega)]; exact hmm
    · intro s hs; rw [hA4, G6' _ (by omega)]; exact hfr s hs
  have hO : Sr2lakqnOrd lay nb tys a pre A lim := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals first | omega | skip
    · intro β hβ; have := hNC β hβ; omega
    · intro β hβ; have := hSP β hβ; omega
    · intro β hβ; have := hWap β hβ; omega
  have hOG : Sr2lakqnOrdG lay nb tys a pre A RSa := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
  light_call (sr2lakqnTl_meets (q := b + 27) (b := b) (dp := d + 1) hTl hpa hpb hpc hL hstd lay
    nb tys a dd (sr2lakqEmax lay U) p M mu pre A RSa (μ := μ6) (WE := WE) (WC := WC) (BT := BT)
    (V := V) hty hlt hT hRS6 (fun k hk => by rw [hA5]; exact hG6 k hk) hO hOG hW' hBT hV hVw hNw
    h17 (by omega)) using hA1 with r8 μ8 ⟨h8, k8⟩
  light_set r8
  refine ⟨h8, fun x hx => ?_⟩
  show μ8 x = _
  rw [k8 x (by omega) (by omega) (by omega)]
  exact G6' x hx

end Top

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
# W16(a) affine kind RAM, class tests: mass bounds (`ModSr2LayAffineKindRamQNXm`)

Prefix `sr2lakqnx`. Math only: the total mass of a block law is at most `PR * Π EW`, the DP law
values are at most `Wm^j`, and the code sum `S_c` is at most `(XM+1) 2^(2E+1) Wm^nB`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

theorem sr2lakqnx_ev_le (o : Sr2lakqbOm) (v : ℕ) : o.ev v ≤ sr2lakqnWs o := by
  cases o with
  | unif m => simp [Sr2lakqbOm.ev, sr2lakqnWs]
  | pt x w => simp only [Sr2lakqbOm.ev, sr2lakqnWs]; split_ifs <;> omega

theorem sr2lakqnx_dec_length (rs : List ℕ) (v : ℕ) : (sr2lakqbDec rs v).length = rs.length := by
  induction rs generalizing v with
  | nil => rfl
  | cons r rs ih => simp [sr2lakqbDec, ih]

theorem sr2lakqnx_zip_prod_le (Os : List Sr2lakqbOm) (ds : List ℕ) (hl : Os.length = ds.length) :
    (List.zipWith Sr2lakqbOm.ev Os ds).prod ≤ (Os.map sr2lakqnWs).prod := by
  induction Os generalizing ds with
  | nil => simp
  | cons o Os ih =>
    cases ds with
    | nil => simp at hl
    | cons d ds =>
      simp only [List.length_cons, add_left_inj] at hl
      simp only [List.zipWith_cons_cons, List.prod_cons, List.map_cons]
      exact Nat.mul_le_mul (sr2lakqnx_ev_le o d) (ih ds hl)

theorem sr2lakqnx_prod_ew (L : List (ℕ × ℕ × ℕ)) :
    ∏ k ∈ range L.length, sr2lakqnEW L k = (L.map fun x => x.2.2).prod := by
  induction L with
  | nil => simp
  | cons x L ih =>
    rw [List.length_cons, Finset.prod_range_succ']
    simp only [sr2lakqnEW, List.getD_cons_succ, List.getD_cons_zero] at ih ⊢
    rw [ih]; simp [mul_comm]

/-- **The mass of a block law**: at most `PR * Π EW`. -/
theorem sr2lakqnx_law_mass (lay : Sr2lakLay) (τ : Sr2lagTb) (pre : List ℕ) (β m : ℕ) :
    ∑ σ ∈ range m, sr2lakqbLaw lay τ pre β σ ≤ sr2lakqnPR (lay.ty β) *
      ∏ k ∈ range (sr2lakqnNC (lay.ty β)),
        sr2lakqnEW (sr2lakqnWsE (sr2lakqnWPOf lay τ pre β)) k := by
  have hlen := sr2lakqn_ws_length lay τ pre β
  have hE : (sr2lakqnWsE (sr2lakqnWPOf lay τ pre β)).length = sr2lakqnNC (lay.ty β) := by
    rw [← sr2lakqn_ws_enc, List.length_map, hlen]; rfl
  rw [← hE, sr2lakqnx_prod_ew, ← sr2lakqn_ws_enc, List.map_map]
  have hw : ((fun x : ℕ × ℕ × ℕ => x.2.2) ∘ sr2lakqnEnc) = sr2lakqnWs := rfl
  rw [hw]
  unfold sr2lakqbLaw
  rw [Finset.sum_comm]
  calc ∑ v ∈ range (sr2lakqbRs (lay.ty β)).prod, ∑ σ ∈ range m,
        (if sr2lakqbTab (lay.ty β) (sr2lakqbDec (sr2lakqbRs (lay.ty β)) v) = σ then
          (List.zipWith Sr2lakqbOm.ev (sr2lakqbWs lay τ pre β)
            (sr2lakqbDec (sr2lakqbRs (lay.ty β)) v)).prod else 0)
      ≤ ∑ _v ∈ range (sr2lakqbRs (lay.ty β)).prod, ((sr2lakqbWs lay τ pre β).map sr2lakqnWs).prod := by
        refine Finset.sum_le_sum fun v _ => ?_
        rw [Finset.sum_ite_eq]
        split_ifs
        · exact sr2lakqnx_zip_prod_le _ _ (by rw [sr2lakqnx_dec_length, hlen])
        · exact Nat.zero_le _
    _ = _ := by simp [sr2lakqnPR]

/-- The DP laws are bounded by `Wm^j`. -/
theorem sr2lakqnx_dp_le (lay : Sr2lakLay) (a : ℕ → ℤ) (lawB : ℕ → ℕ → ℕ) (Wm J : ℕ)
    (hm : ∀ β < J, ∀ m, ∑ σ ∈ range m, lawB β σ ≤ Wm) (j y : ℕ) (hj : j ≤ J) :
    sr2lakqdLaw (sr2lakqdLB lay a lawB) j y ≤ Wm ^ j := by
  induction j generalizing y with
  | zero => simp only [sr2lakqdLaw, pow_zero]; split_ifs <;> omega
  | succ j ih =>
    simp only [sr2lakqdLaw]
    have hjJ : j < J := by omega
    have hLB : ∑ t ∈ range (y + 1), sr2lakqdLB lay a lawB j t ≤ Wm := by
      unfold sr2lakqdLB
      rw [Finset.sum_comm]
      calc ∑ σ ∈ range (sr2lakqdSp lay j + 1), ∑ t ∈ range (y + 1),
            (if sr2lakqdX lay a j σ = t then lawB j σ else 0)
          ≤ ∑ σ ∈ range (sr2lakqdSp lay j + 1), lawB j σ := by
            refine Finset.sum_le_sum fun σ _ => ?_
            rw [Finset.sum_ite_eq]; split_ifs <;> omega
        _ ≤ Wm := hm j hjJ _
    calc ∑ t ∈ range (y + 1), sr2lakqdLaw (sr2lakqdLB lay a lawB) j (y - t) *
          sr2lakqdLB lay a lawB j t
        ≤ ∑ t ∈ range (y + 1), Wm ^ j * sr2lakqdLB lay a lawB j t :=
          Finset.sum_le_sum fun t _ => Nat.mul_le_mul_right _ (ih _ (by omega))
      _ = Wm ^ j * ∑ t ∈ range (y + 1), sr2lakqdLB lay a lawB j t := by rw [Finset.mul_sum]
      _ ≤ Wm ^ j * Wm := Nat.mul_le_mul_left _ hLB
      _ = Wm ^ (j + 1) := by rw [pow_succ]

/-- **The code sum**: `S ≤ (XM + 1) 2^(2E+1) Wm^nB` if the shifts sum to at most `dd E`. -/
theorem sr2lakqnx_S_le (lay : Sr2lakLay) (a : ℕ → ℤ) (dd E : ℕ) (hd : 1 ≤ dd)
    (hS : ∑ β ∈ range lay.nB, sr2lakqdSh lay (sr2lakqnAB lay a) β ≤ dd * E)
    (lawB : ℕ → ℕ → ℕ) (Wm : ℕ) (hm : ∀ β < lay.nB, ∀ m, ∑ σ ∈ range m, lawB β σ ≤ Wm) :
    sr2lakqdS lay (sr2lakqnAB lay a) dd E lawB ≤
      (sr2lakqdXM lay (sr2lakqnAB lay a) + 1) * 2 ^ (2 * E + 1) * Wm ^ lay.nB := by
  unfold sr2lakqdS
  have hXM : sr2lakqdXM lay (sr2lakqnAB lay a) =
      2 * ∑ β ∈ range lay.nB, sr2lakqdSh lay (sr2lakqnAB lay a) β := by
    unfold sr2lakqdXM; rw [Finset.mul_sum]
  calc ∑ x ∈ range (sr2lakqdXM lay (sr2lakqnAB lay a) + 1),
        2 ^ sr2lakqdE dd (sr2lakqdD0 lay (sr2lakqnAB lay a) dd E) x *
          sr2lakqdLaw (sr2lakqdLB lay (sr2lakqnAB lay a) lawB) lay.nB x
      ≤ ∑ _x ∈ range (sr2lakqdXM lay (sr2lakqnAB lay a) + 1), 2 ^ (2 * E + 1) * Wm ^ lay.nB := by
        refine Finset.sum_le_sum fun x hx => ?_
        have hx' := Finset.mem_range.1 hx
        have h1 : sr2lakqdE dd (sr2lakqdD0 lay (sr2lakqnAB lay a) dd E) x < 2 * E + 2 :=
          sr2lakqnt_exp_lt dd E _ x hd hS (by omega)
        refine Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) (by omega)) ?_
        exact sr2lakqnx_dp_le lay _ lawB Wm lay.nB hm _ _ le_rfl
    _ = _ := by simp [mul_assoc]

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
# W16(a) affine kind RAM, class tests: time bounds (`ModSr2LayAffineKindRamQNXt`)

Prefix `sr2lakqnx`. If all sizes are at most `m`, the block time is at most `60000 (m+1)^3` and the
top time is at most `100000 (NTb+1) (m+1)^4`.
-/
namespace APSPResearch.Modular.SharedRows

open Finset

theorem sr2lakqnx_blk_le (w : Sr2lakqnWP) {Rb PR nC SPAN LEN SH m : ℕ}
    (hnF : w.nF ≤ m) (hnO : w.nO ≤ m) (hap : w.ap ≤ m) (htp : w.tp ≤ m) (hnJ : w.nJ ≤ m)
    (hrho : w.rho ≤ m) (hdX : w.dX ≤ m) (hdIn : w.dIn ≤ m)
    (hRb : Rb ≤ m) (hPR : PR ≤ m) (hnC : nC ≤ m) (hSP : SPAN ≤ m) (hLEN : LEN ≤ m) (hSH : SH ≤ m) :
    sr2lakqnBlkT w Rb PR nC SPAN LEN SH ≤ 50000 * (m + 1) ^ 3 := by
  have h1 : sr2lakqnBlkT w Rb PR nC SPAN LEN SH ≤
      sr2lakqnBlkT { w with nF := m, nO := m, ap := m, tp := m, nJ := m, rho := m, dX := m, dIn := m }
        m m m m m m := by
    unfold sr2lakqnBlkT sr2lakqnWsT sr2lakqnEnumT sr2lakqdConvT sr2lakqnFrT sr2lakqnCstT
      sr2lakqnFLT sr2lakqnDLT sr2lakqnJLT
    gcongr
  refine h1.trans ?_
  unfold sr2lakqnBlkT sr2lakqnWsT sr2lakqnEnumT sr2lakqdConvT sr2lakqnFrT sr2lakqnCstT
      sr2lakqnFLT sr2lakqnDLT sr2lakqnJLT
  simp only []
  nlinarith [Nat.zero_le m, Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3)]

theorem sr2lakqnx_bclt_le (w : Sr2lakqnWP) {Rb PR nC SPAN LEN SH m : ℕ}
    (hnF : w.nF ≤ m) (hnO : w.nO ≤ m) (hap : w.ap ≤ m) (htp : w.tp ≤ m) (hnJ : w.nJ ≤ m)
    (hrho : w.rho ≤ m) (hdX : w.dX ≤ m) (hdIn : w.dIn ≤ m) (hR : w.R ≤ m)
    (hRb : Rb ≤ m) (hPR : PR ≤ m) (hnC : nC ≤ m) (hSP : SPAN ≤ m) (hLEN : LEN ≤ m) (hSH : SH ≤ m) :
    sr2lakqnBcLT w Rb PR nC SPAN LEN SH ≤ 60000 * (m + 1) ^ 3 := by
  have h1 := sr2lakqnx_blk_le w hnF hnO hap htp hnJ hrho hdX hdIn hRb hPR hnC hSP hLEN hSH
  have d1 : srDivNatSteps w.R (Nat.factorial w.nF) ≤ 30 * m + 35 := by
    unfold srDivNatSteps; have := (Nat.div_le_self w.R (Nat.factorial w.nF)); omega
  have d2 : srDivNatSteps w.R (Nat.factorial w.nO) ≤ 30 * m + 35 := by
    unfold srDivNatSteps; have := (Nat.div_le_self w.R (Nat.factorial w.nO)); omega
  have d3 : srDivNatSteps w.R 272 ≤ 30 * m + 35 := by
    unfold srDivNatSteps; have := (Nat.div_le_self w.R 272); omega
  have k1 : sr2lakqnKeyT w.ap w.tp ≤ 100 * m + 440 := by
    unfold sr2lakqnKeyT sr2lakqdDotT; omega
  unfold sr2lakqnBcLT
  have : (m + 1) ^ 3 = m ^ 3 + 3 * m ^ 2 + 3 * m + 1 := by ring
  nlinarith [Nat.zero_le m, Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3)]

set_option maxHeartbeats 4000000 in
theorem sr2lakqnx_T_le {nCT nb nG nS nT dIn NP XM1 D0 dd NTb nB dZ dX m : ℕ}
    (hnCT : nCT ≤ m) (hnb : nb ≤ m) (hnG : nG ≤ m) (hnS : nS ≤ m) (hnT : nT ≤ m)
    (hdIn : dIn ≤ m) (hNP : NP ≤ m) (hXM1 : XM1 ≤ m) (hD0 : D0 ≤ m) (hdd : dd ≤ m)
    (hnB : nB ≤ m) (hdZ : dZ ≤ m) (hdX : dX ≤ m) :
    sr2lakqntT nCT nb nG nS nT dIn NP XM1 D0 dd NTb
      (sr2lakqnPcAT dZ dX nT nS (sr2lakqnPcBT dIn XM1 (sr2lakqnBlT nB (60000 * (m + 1) ^ 3)))) nB ≤
      100000 * (NTb + 1) * (m + 1) ^ 4 := by
  have hu : 1 ≤ m + 1 := by omega
  have e3 : (m + 1) ^ 3 = m ^ 3 + 3 * m ^ 2 + 3 * m + 1 := by ring
  have e4 : (m + 1) ^ 4 = m ^ 4 + 4 * m ^ 3 + 6 * m ^ 2 + 4 * m + 1 := by ring
  have hBl : sr2lakqnBlT nB (60000 * (m + 1) ^ 3) ≤ 61000 * (m + 1) ^ 4 := by
    unfold sr2lakqnBlT
    have : nB * (60000 * (m + 1) ^ 3 + 250) ≤ m * (60000 * (m + 1) ^ 3 + 250) :=
      Nat.mul_le_mul_right _ hnB
    nlinarith [Nat.zero_le m, Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4)]
  have hPcB : sr2lakqnPcBT dIn XM1 (sr2lakqnBlT nB (60000 * (m + 1) ^ 3)) ≤ 62000 * (m + 1) ^ 4 := by
    unfold sr2lakqnPcBT sr2lakqnPwT sr2lakqdDotT
    nlinarith [Nat.zero_le m, Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4)]
  have hPcA : sr2lakqnPcAT dZ dX nT nS (sr2lakqnPcBT dIn XM1 (sr2lakqnBlT nB (60000 * (m + 1) ^ 3))) ≤
      63000 * (m + 1) ^ 4 := by
    unfold sr2lakqnPcAT
    nlinarith [Nat.zero_le m, Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4)]
  set PcT := sr2lakqnPcAT dZ dX nT nS (sr2lakqnPcBT dIn XM1 (sr2lakqnBlT nB (60000 * (m + 1) ^ 3)))
  have hTl : sr2lakqnTlT NTb PcT nG ≤ 64000 * (NTb + 1) * (m + 1) ^ 4 := by
    unfold sr2lakqnTlT sr2lakqnIncT
    have : NTb * (PcT + (60 * nG + 20) + 60) ≤ NTb * (63000 * (m + 1) ^ 4 + 60 * m + 80) :=
      Nat.mul_le_mul_left _ (by omega)
    nlinarith [Nat.zero_le m, Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4),
      Nat.zero_le NTb, Nat.zero_le (NTb * m), Nat.zero_le (NTb * m ^ 2), Nat.zero_le (NTb * m ^ 3),
      Nat.zero_le (NTb * m ^ 4)]
  have hExp : sr2lakqdExpT D0 dd XM1 ≤ 1000 * (m + 1) ^ 2 := by
    unfold sr2lakqdExpT
    have : XM1 * (30 * (D0 + XM1 + dd) + 70) ≤ m * (30 * (m + m + m) + 70) :=
      Nat.mul_le_mul hXM1 (by omega)
    nlinarith [Nat.zero_le m, Nat.zero_le (m ^ 2)]
  have hW : sr2lakqntWT nCT nG nS nT dIn ≤ 10000 * (m + 1) := by
    unfold sr2lakqntWT sr2lakqntRsT sr2lakqntPpT sr2lakqntPaT; omega
  unfold sr2lakqntT sr2lakqnEsT sr2lakqnAffT sr2lakqntProdT
  have h2 : (m + 1) ^ 2 ≤ (m + 1) ^ 4 := Nat.pow_le_pow_right hu (by norm_num)
  have h1 : (m + 1) ≤ (m + 1) ^ 4 := by simpa using Nat.pow_le_pow_right hu (show 1 ≤ 4 by norm_num)
  have hN : (m + 1) ^ 4 ≤ (NTb + 1) * (m + 1) ^ 4 := Nat.le_mul_of_pos_left _ (by omega)
  nlinarith [Nat.zero_le m, Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 4)]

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
# W16(a) affine kind RAM, class tests: the value link (`ModSr2LayAffineKindRamQNXv`)

Prefix `sr2lakqnx`. The class value `sr2lakqValC` is the sum of the code values `sr2lakqnCV` of the
coefficient map `sr2lakqdA L p` (the generic value uses `sr2lakqdAB`, which agrees for `β < nB`).
-/

namespace APSPResearch.Modular.SharedRows

open Finset

section Cong

variable {lay : Sr2lakLay} {a₁ a₂ : ℕ → ℤ} (h : ∀ β < lay.nB, a₁ β = a₂ β)
include h

theorem sr2lakqnx_cong_sh {β : ℕ} (hβ : β < lay.nB) :
    sr2lakqdSh lay a₁ β = sr2lakqdSh lay a₂ β := by
  unfold sr2lakqdSh; rw [h β hβ]

theorem sr2lakqnx_cong_xm : sr2lakqdXM lay a₁ = sr2lakqdXM lay a₂ := by
  unfold sr2lakqdXM
  exact sum_congr rfl fun β hβ => by rw [sr2lakqnx_cong_sh h (mem_range.1 hβ)]

theorem sr2lakqnx_cong_d0 (d E : ℕ) : sr2lakqdD0 lay a₁ d E = sr2lakqdD0 lay a₂ d E := by
  unfold sr2lakqdD0
  rw [sum_congr rfl fun β hβ => sr2lakqnx_cong_sh h (mem_range.1 hβ)]

theorem sr2lakqnx_cong_lb (lawB : ℕ → ℕ → ℕ) {β : ℕ} (hβ : β < lay.nB) (t : ℕ) :
    sr2lakqdLB lay a₁ lawB β t = sr2lakqdLB lay a₂ lawB β t := by
  unfold sr2lakqdLB
  refine sum_congr rfl fun σ _ => ?_
  have : sr2lakqdX lay a₁ β σ = sr2lakqdX lay a₂ β σ := by
    unfold sr2lakqdX; rw [sr2lakqnx_cong_sh h hβ, h β hβ]
  rw [this]

theorem sr2lakqnx_cong_law (lawB : ℕ → ℕ → ℕ) :
    ∀ j ≤ lay.nB, sr2lakqdLaw (sr2lakqdLB lay a₁ lawB) j = sr2lakqdLaw (sr2lakqdLB lay a₂ lawB) j
  | 0, _ => rfl
  | j + 1, hj => by
    have ih := sr2lakqnx_cong_law lawB j (by omega)
    funext x
    simp only [sr2lakqdLaw]
    refine sum_congr rfl fun t _ => ?_
    rw [ih, sr2lakqnx_cong_lb h lawB (by omega : j < lay.nB) t]

theorem sr2lakqnx_cong_s (d E : ℕ) (lawB : ℕ → ℕ → ℕ) :
    sr2lakqdS lay a₁ d E lawB = sr2lakqdS lay a₂ d E lawB := by
  unfold sr2lakqdS
  rw [sr2lakqnx_cong_xm h, sr2lakqnx_cong_d0 h, sr2lakqnx_cong_law h lawB lay.nB le_rfl]

end Cong

section Val

variable (L : Sr2LaySpec) (n p : ℕ) (η : ℚ) (N : ℕ) (es : List ℕ) {numR numI numJ w nP : ℕ}
  (inst : SrListInst numR numI numJ w) (π : Fin numJ → Fin nP) (pre : List ℕ)

theorem sr2lakqnx_ab_eq (β : ℕ) (hβ : β < (sr2lakLay L n η N es).nB) :
    sr2lakqdAB L p (sr2lakLay L n η N es) β =
      sr2lakqnAB (sr2lakLay L n η N es) (sr2lakqdA L p) β := by
  unfold sr2lakqdAB sr2lakqnAB
  rw [if_pos (sr2lakro_blkTy_lt L n η N es β hβ)]

theorem sr2lakqnx_val_eq (hlen : pre.length ≤ sr2lagND (sr2lakLay L n η N es))
    (hlt : ∀ x ∈ pre, x < sr2lagRad (sr2lakLay L n η N es)) :
    sr2lakqValC L n p η N es numR numI numJ w nP inst π pre =
      ∑ c ∈ range (sr2lagNTb (sr2lakLay L n η N es)),
        sr2lakqnCV (sr2lakLay L n η N es) (sr2lakqdA L p) (sr2lakqdDen L p)
          (sr2lakqEmax (sr2lakLay L n η N es) (sr2laktrU L p)) p (max 1 (sr2lattMuTot inst))
          (sr2lattMu (sr2lakLay L n η N es) inst π) pre c := by
  have h := sr2lakqb_valC_eq L n p η N es inst π pre hlen hlt
  have h1 : sr2lakqValC L n p η N es numR numI numJ w nP inst π pre =
      sr2lakqdValC sr2lakqbLaw L n p η N es inst π pre := by
    unfold sr2lakqValC sr2lakqA
    rw [← h, Nat.floor_natCast]
  rw [h1]
  unfold sr2lakqdValC sr2lakqdV sr2lakqnCV
  refine sum_congr rfl fun c _ => ?_
  have := sr2lakqnx_cong_s (lay := sr2lakLay L n η N es) (a₁ := sr2lakqdAB L p (sr2lakLay L n η N es))
    (a₂ := sr2lakqnAB (sr2lakLay L n η N es) (sr2lakqdA L p))
    (fun β hβ => sr2lakqnx_ab_eq L n p η N es β hβ) (sr2lakqdDen L p)
    (sr2lakqEmax (sr2lakLay L n η N es) (sr2laktrU L p))
    (sr2lakqbLaw (sr2lakLay L n η N es) (sr2lagTbOf (sr2lakLay L n η N es) c) pre)
  rw [this]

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
# W16(a) affine kind RAM, point data: the widths `srcW`, `tgtW` (`ModSr2LayAffineKindRamFrPtsPtC`)

Prefix `sr2lakptPC`.

The constants of the outer / rpre bins are `US = LAY[21]`, `UT = LAY[24]`, `srcW = 2^US·2^OS·2^FS·labS`
(`LAY[21,22,23,18]`), `tgtW = 2^UT·2^OT·2^FT·labT` (`LAY[24,25,26,19]`). `US`, `UT` are plain loads
(`M (M(CTX+2) + 21)`), done in the top body. This file: the expression procedure `sr2lakptPCWE kU kO kF kL`
(args `[CTX, PB]`, value `2^LAY[kU]·2^LAY[kO]·2^LAY[kF]·LAY[kL]`), with the word bound in sum form.
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset Sr2lnkrexE

/-- The width expression (env `[CTX, PB]`; `v 2 = LAY`). -/
def sr2lakptPCWE (kU kO kF kL : ℕ) : Sr2lnkrexE :=
  lett (ld (add (v 0) (c 2))) <|
  mul (mul (mul (pow2 (ld (add (v 2) (c kU)))) (pow2 (ld (add (v 2) (c kO)))))
    (pow2 (ld (add (v 2) (c kF))))) (ld (add (v 2) (c kL)))

theorem sr2lakptPC_dep (kU kO kF kL : ℕ) : 2 + sr2lnkrexDep (sr2lakptPCWE kU kO kF kL) ≤ 60 := by
  simp only [sr2lakptPCWE, sr2lnkrexDep]
  omega

/-- The time of the width expression. -/
def sr2lakptPCT (a b g : ℕ) : ℕ := 1000 + 30 * (a + b + g)

/-- The word bound (above the space). -/
def sr2lakptPCK (a b g d : ℕ) : ℕ := 2 ^ a * 2 ^ b * 2 ^ g * d + 2 ^ a * 2 ^ b * 2 ^ g +
  2 ^ a * 2 ^ b + 2 ^ a + 2 ^ b + 2 ^ g + a + b + g + d + 100

section Val

variable {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ}

theorem sr2lakptPC_val {CTX LAY kU kO kF kL a b g d : ℕ}
    (hC2 : ν (CTX + 2) = (LAY : ℤ)) (hCP : CTX + 3 ≤ PB) (hLP : LAY + 28 ≤ PB) (hPS : PB ≤ S)
    (hkU : kU < 28) (hkO : kO < 28) (hkF : kF < 28) (hkL : kL < 28)
    (hU : ν (LAY + kU) = (a : ℤ)) (hO : ν (LAY + kO) = (b : ℤ)) (hF : ν (LAY + kF) = (g : ℤ))
    (hL : ν (LAY + kL) = (d : ℤ)) (hW : ((S + sr2lakptPCK a b g d : ℕ) : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν (sr2lakptPCWE kU kO kF kL) [CTX, PB]
      (2 ^ a * 2 ^ b * 2 ^ g * d) (sr2lakptPCT a b g) := by
  have hWn : ∀ x : ℕ, x ≤ S + sr2lakptPCK a b g d → (x : ℤ) ≤ W := fun x hx =>
    le_trans (by exact_mod_cast hx) hW
  have p1 : 0 < 2 ^ a := by positivity
  have p2 : 0 < 2 ^ b := by positivity
  have p3 : 0 < 2 ^ g := by positivity
  have hlt : ∀ n : ℕ, n < 2 ^ n := fun n => Nat.lt_two_pow_self
  have GLy := Sr2lnkrexG.ldv (Sr2lnkrexG.add (Sr2lnkrexG.vat (W := W) (S := S) (PB := PB) (D := D)
      (ν := ν) (env := [CTX, PB]) (k := 0) (y := CTX) (by simp) (by simp)
      (hWn _ (by omega))) (Sr2lnkrexG.c (hWn 2 (by unfold sr2lakptPCK; omega))) (hWn _ (by omega)))
      (by omega) (Or.inl (by omega)) hC2 (hWn _ (by omega))
  have rd : ∀ k y : ℕ, k < 28 → ν (LAY + k) = (y : ℤ) → y ≤ S + sr2lakptPCK a b g d →
      Sr2lnkrexG W S PB D ν (ld (add (v 2) (c k))) [CTX, PB, LAY] y 100 := fun k y hk hν hy => by
    have := Sr2lnkrexG.ldv (Sr2lnkrexG.add (Sr2lnkrexG.vat (W := W) (S := S) (PB := PB) (D := D)
      (ν := ν) (env := [CTX, PB] ++ [LAY]) (k := 2) (y := LAY) (by simp) (by simp)
      (hWn _ (by omega))) (Sr2lnkrexG.c (n := k) (hWn _ (by omega))) (hWn _ (by omega)))
      (by omega) (Or.inl (by omega)) hν (hWn y hy)
    exact this.mono (by omega)
  have G1 := Sr2lnkrexG.pow2 (rd kU a hkU hU (by unfold sr2lakptPCK; omega))
    (hWn _ (by have := hlt a; unfold sr2lakptPCK; omega))
  have G2 := Sr2lnkrexG.pow2 (rd kO b hkO hO (by unfold sr2lakptPCK; omega))
    (hWn _ (by have := hlt b; unfold sr2lakptPCK; omega))
  have G3 := Sr2lnkrexG.pow2 (rd kF g hkF hF (by unfold sr2lakptPCK; omega))
    (hWn _ (by have := hlt g; unfold sr2lakptPCK; omega))
  have G4 := rd kL d hkL hL (by unfold sr2lakptPCK; omega)
  have h12 : 2 ^ a * 2 ^ b ≤ sr2lakptPCK a b g d := by unfold sr2lakptPCK; omega
  have h123 : 2 ^ a * 2 ^ b * 2 ^ g ≤ sr2lakptPCK a b g d := by unfold sr2lakptPCK; omega
  have h1234 : 2 ^ a * 2 ^ b * 2 ^ g * d ≤ sr2lakptPCK a b g d := by unfold sr2lakptPCK; omega
  have G12 := Sr2lnkrexG.mul G1 G2 (hWn _ (by omega))
  have G123 := Sr2lnkrexG.mul G12 G3 (hWn _ (by omega))
  have G1234 := Sr2lnkrexG.mul G123 G4 (hWn _ (by omega))
  refine (Sr2lnkrexG.lett GLy G1234).mono ?_
  unfold sr2lakptPCT
  omega

end Val

/-- Time of the width procedure. -/
def sr2lakptPCTM (a b g : ℕ) : ℕ := sr2lakptPCT a b g + 30

/-- **The width procedure**: args `[CTX, PB]`, returns `2^LAY[kU]·2^LAY[kO]·2^LAY[kF]·LAY[kL]`. -/
theorem sr2lakptPC_meets {lim : Limits} {P : Program} {dp p iDiv iPow iLog : ℕ} {kU kO kF kL : ℕ}
    (hp : P[p]? = some (sr2lnkrexBody 2 1 iDiv iPow iLog (sr2lakptPCWE kU kO kF kL)))
    (hdiv : P[iDiv]? = some srDivNatBody) (hpow : P[iPow]? = some paPow2Body)
    (hlog : P[iLog]? = some srLog2Body) {μ : ℕ → ℤ} {CTX PB LAY a b g d : ℕ}
    (hC2 : μ (CTX + 2) = (LAY : ℤ)) (hCP : CTX + 3 ≤ PB) (hLP : LAY + 28 ≤ PB) (hPS : PB ≤ lim.space)
    (hkU : kU < 28) (hkO : kO < 28) (hkF : kF < 28) (hkL : kL < 28)
    (hU : μ (LAY + kU) = (a : ℤ)) (hO : μ (LAY + kO) = (b : ℤ)) (hF : μ (LAY + kF) = (g : ℤ))
    (hL : μ (LAY + kL) = (d : ℤ))
    (hsp : PB + 60 ≤ lim.space) (hW : ((lim.space + sr2lakptPCK a b g d : ℕ) : ℤ) ≤ lim.word)
    (hd : dp < lim.depth) :
    Meets lim P p dp [(CTX : ℤ), (PB : ℤ)] μ (sr2lakptPCTM a b g)
      fun res μ' => res = ((2 ^ a * 2 ^ b * 2 ^ g * d : ℕ) : ℤ) ∧ ∀ a' < PB, μ' a' = μ a' := by
  have hsw : (lim.space : ℤ) ≤ lim.word :=
    le_trans (by exact_mod_cast (show lim.space ≤ lim.space + sr2lakptPCK a b g d by omega)) hW
  have hout : ∀ a', a' < PB → sr2lnkrtEdIn PB [(CTX : ℤ), (PB : ℤ)] μ a' = μ a' := fun a' ha =>
    sr2lnkrtEd_in_out (Or.inl ha)
  have G := sr2lakptPC_val (W := lim.word) (S := lim.space) (PB := PB) (D := 60)
    (ν := sr2lnkrtEdIn PB [(CTX : ℤ), (PB : ℤ)] μ) (CTX := CTX) (LAY := LAY) (kU := kU) (kO := kO)
    (kF := kF) (kL := kL) (a := a) (b := b) (g := g) (d := d)
    (by rw [hout _ (by omega)]; exact hC2) hCP hLP hPS hkU hkO hkF hkL
    (by rw [hout _ (by omega)]; exact hU) (by rw [hout _ (by omega)]; exact hO)
    (by rw [hout _ (by omega)]; exact hF) (by rw [hout _ (by omega)]; exact hL) hW
  have hm := sr2lnkrex_meets (lim := lim) (dp := dp) (p := p) (na := 2) (pb := 1) (PB := PB)
    (D := 60) hp hdiv hpow hlog (args := [(CTX : ℤ), (PB : ℤ)]) (μ := μ) rfl (by norm_num)
    rfl (by have := sr2lakptPC_dep kU kO kF kL; omega) hsp hsw hd
    (by intro a ha; simp at ha; rcases ha with rfl | rfl <;> positivity)
    (by simpa using G.2.1)
  have e : ([(CTX : ℤ), (PB : ℤ)].map Int.toNat) = [CTX, PB] := by simp
  rw [e] at hm
  refine hm.mono ?_ fun res μ' ⟨h1, h2⟩ => ⟨?_, fun a' ha => h2 a' (by omega)⟩
  · have := G.2.2; unfold sr2lakptPCTM; omega
  · rw [h1, G.1]


/-! ## The size of `RepsX`: `RKA[2^(17 mF)]` -/

/-- The expression `RKA[2^(17·mF)]` (env `[CTX, PB]`; `v 2 = LAY`, `CTX[10] = RKA`). -/
def sr2lakptPCRE : Sr2lnkrexE :=
  lett (ld (add (v 0) (c 2))) <|
  ld (add (ld (add (v 0) (c 10))) (pow2 (mul (c 17) (ld (add (v 2) (c 8))))))

theorem sr2lakptPCR_dep : 2 + sr2lnkrexDep sr2lakptPCRE ≤ 60 := by
  simp only [sr2lakptPCRE, sr2lnkrexDep]
  omega

/-- The time of the `RKA[NCF]` expression. -/
def sr2lakptPCRT (m : ℕ) : ℕ := 1000 + 30 * (17 * m)

/-- The word bound of the `RKA[NCF]` expression (above the space). -/
def sr2lakptPCRK (m cnt : ℕ) : ℕ := 2 ^ (17 * m) + 17 * m + cnt + 400

section ValR

variable {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ}

theorem sr2lakptPCR_val {CTX LAY RKA m cnt : ℕ}
    (hC2 : ν (CTX + 2) = (LAY : ℤ)) (hC10 : ν (CTX + 10) = (RKA : ℤ)) (hCP : CTX + 11 ≤ PB)
    (hLP : LAY + 28 ≤ PB) (hPS : PB ≤ S) (hm : ν (LAY + 8) = (m : ℤ))
    (hRK : ν (RKA + 2 ^ (17 * m)) = (cnt : ℤ)) (hRP : RKA + 2 ^ (17 * m) < PB)
    (hW : ((S + sr2lakptPCRK m cnt : ℕ) : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν sr2lakptPCRE [CTX, PB] cnt (sr2lakptPCRT m) := by
  have hWn : ∀ x : ℕ, x ≤ S + sr2lakptPCRK m cnt → (x : ℤ) ≤ W := fun x hx =>
    le_trans (by exact_mod_cast hx) hW
  have hlt : 17 * m < 2 ^ (17 * m) := Nat.lt_two_pow_self
  have GLy := Sr2lnkrexG.ldv (Sr2lnkrexG.add (Sr2lnkrexG.vat (W := W) (S := S) (PB := PB) (D := D)
      (ν := ν) (env := [CTX, PB]) (k := 0) (y := CTX) (by simp) (by simp)
      (hWn _ (by omega))) (Sr2lnkrexG.c (hWn 2 (by unfold sr2lakptPCRK; omega))) (hWn _ (by omega)))
      (by omega) (Or.inl (by omega)) hC2 (hWn _ (by omega))
  have GR := Sr2lnkrexG.ldv (Sr2lnkrexG.add (Sr2lnkrexG.vat (W := W) (S := S) (PB := PB) (D := D)
      (ν := ν) (env := [CTX, PB] ++ [LAY]) (k := 0) (y := CTX) (by simp) (by simp)
      (hWn _ (by omega))) (Sr2lnkrexG.c (hWn 10 (by unfold sr2lakptPCRK; omega))) (hWn _ (by omega)))
      (by omega) (Or.inl (by omega)) hC10 (hWn _ (by omega))
  have Gm := Sr2lnkrexG.ldv (Sr2lnkrexG.add (Sr2lnkrexG.vat (W := W) (S := S) (PB := PB) (D := D)
      (ν := ν) (env := [CTX, PB] ++ [LAY]) (k := 2) (y := LAY) (by simp) (by simp)
      (hWn _ (by omega))) (Sr2lnkrexG.c (hWn 8 (by unfold sr2lakptPCRK; omega))) (hWn _ (by omega)))
      (by omega) (Or.inl (by omega)) hm (hWn _ (by unfold sr2lakptPCRK; omega))
  have G17 := Sr2lnkrexG.mul (Sr2lnkrexG.c (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
    (env := [CTX, PB] ++ [LAY]) (n := 17) (hWn _ (by unfold sr2lakptPCRK; omega))) Gm
    (hWn _ (by unfold sr2lakptPCRK; omega))
  have Gp := Sr2lnkrexG.pow2 G17 (hWn _ (by unfold sr2lakptPCRK; omega))
  have Gs := Sr2lnkrexG.add GR Gp (hWn _ (by omega))
  have Gl := Sr2lnkrexG.ldv Gs (by omega) (Or.inl hRP) hRK (hWn _ (by unfold sr2lakptPCRK; omega))
  refine (Sr2lnkrexG.lett GLy Gl).mono ?_
  unfold sr2lakptPCRT
  omega

end ValR

/-- Time of the `RKA[NCF]` procedure. -/
def sr2lakptPCRTM (m : ℕ) : ℕ := sr2lakptPCRT m + 30

/-- **The `|RepsX|` procedure**: args `[CTX, PB]`, returns `RKA[2^(17 mF)]`. -/
theorem sr2lakptPCR_meets {lim : Limits} {P : Program} {dp p iDiv iPow iLog : ℕ}
    (hp : P[p]? = some (sr2lnkrexBody 2 1 iDiv iPow iLog sr2lakptPCRE))
    (hdiv : P[iDiv]? = some srDivNatBody) (hpow : P[iPow]? = some paPow2Body)
    (hlog : P[iLog]? = some srLog2Body) {μ : ℕ → ℤ} {CTX PB LAY RKA m cnt : ℕ}
    (hC2 : μ (CTX + 2) = (LAY : ℤ)) (hC10 : μ (CTX + 10) = (RKA : ℤ)) (hCP : CTX + 11 ≤ PB)
    (hLP : LAY + 28 ≤ PB) (hPS : PB ≤ lim.space) (hm : μ (LAY + 8) = (m : ℤ))
    (hRK : μ (RKA + 2 ^ (17 * m)) = (cnt : ℤ)) (hRP : RKA + 2 ^ (17 * m) < PB)
    (hsp : PB + 60 ≤ lim.space) (hW : ((lim.space + sr2lakptPCRK m cnt : ℕ) : ℤ) ≤ lim.word)
    (hd : dp < lim.depth) :
    Meets lim P p dp [(CTX : ℤ), (PB : ℤ)] μ (sr2lakptPCRTM m)
      fun res μ' => res = (cnt : ℤ) ∧ ∀ a' < PB, μ' a' = μ a' := by
  have hsw : (lim.space : ℤ) ≤ lim.word :=
    le_trans (by exact_mod_cast (show lim.space ≤ lim.space + sr2lakptPCRK m cnt by omega)) hW
  have hout : ∀ a', a' < PB → sr2lnkrtEdIn PB [(CTX : ℤ), (PB : ℤ)] μ a' = μ a' := fun a' ha =>
    sr2lnkrtEd_in_out (Or.inl ha)
  have G := sr2lakptPCR_val (W := lim.word) (S := lim.space) (PB := PB) (D := 60)
    (ν := sr2lnkrtEdIn PB [(CTX : ℤ), (PB : ℤ)] μ) (CTX := CTX) (LAY := LAY) (RKA := RKA)
    (m := m) (cnt := cnt)
    (by rw [hout _ (by omega)]; exact hC2) (by rw [hout _ (by omega)]; exact hC10) hCP hLP hPS
    (by rw [hout _ (by omega)]; exact hm) (by rw [hout _ hRP]; exact hRK) hRP hW
  have hm' := sr2lnkrex_meets (lim := lim) (dp := dp) (p := p) (na := 2) (pb := 1) (PB := PB)
    (D := 60) hp hdiv hpow hlog (args := [(CTX : ℤ), (PB : ℤ)]) (μ := μ) rfl (by norm_num)
    rfl (by have := sr2lakptPCR_dep; omega) hsp hsw hd
    (by intro a ha; simp at ha; rcases ha with rfl | rfl <;> positivity)
    (by simpa using G.2.1)
  have e : ([(CTX : ℤ), (PB : ℤ)].map Int.toNat) = [CTX, PB] := by simp
  rw [e] at hm'
  refine hm'.mono ?_ fun res μ' ⟨h1, h2⟩ => ⟨?_, fun a' ha => h2 a' (by omega)⟩
  · have := G.2.2; unfold sr2lakptPCRTM; omega
  · rw [h1, G.1]

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# W16(a) affine kind RAM, point data: the local keys, math (`ModSr2LayAffineKindRamFrPtsKbM`)

Prefix `sr2lakptKbM`. Numeric forms of the pieces of `sr2lagKeyB`:
* `sr2lakptKbM_OSblk`: `OSblk a β = a / 2^US / 2^{off oS β} % 2^{oS}`;
* `sr2lakptKbM_APblk`: `APblk ls β = ls / (2^RL·17^SP) / 2^{off ap β} % 2^{ap}`;
* `sr2lakptKbM_Mval`: `(M x b m).val` as `if m < dX then xv m else (bv (m − dX) +
  Σ_{i<dX} (D(OffT + (m − dX)·dX + i) % 17)·xv i) % 17`;
* `sr2lakptKbM_SPd`: `(SPd ls d).val = ls / 2^RL % 17^SP / 17^d % 17`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

theorem sr2lakptKbM_bits (x k n : ℕ) :
    sr2lagBits n (fun i => x.testBit (k + i)) = x / 2 ^ k % 2 ^ n := by
  rw [← sr2lalb_bits_eq_mod]
  apply sr2lalb_bits_congr
  intro i _
  rw [Nat.testBit_div_two_pow, Nat.add_comm]

section M

variable {lay : Sr2lakLay}

theorem sr2lakptKbM_OSblk (a β : ℕ) :
    sr2lagOSblk lay a β = a / 2 ^ lay.US / 2 ^ lay.off (·.oS) β % 2 ^ (lay.ty β).oS := by
  rw [sr2lgpi_OSblk_eq, ← sr2lakptKbM_bits]; rfl

theorem sr2lakptKbM_APblk (ls β : ℕ) :
    sr2lagAPblk lay ls β =
      ls / (2 ^ lay.RL * 17 ^ lay.SP) / 2 ^ lay.off (·.ap) β % 2 ^ (lay.ty β).ap := by
  rw [sr2lgpi_APblk_eq, ← sr2lakptKbM_bits]; rfl

theorem sr2lakptKbM_SPd (ls d : ℕ) :
    (sr2lagSPd lay ls d).val = ls / 2 ^ lay.RL % 17 ^ lay.SP / 17 ^ d % 17 := by
  unfold sr2lagSPd
  rw [ZMod.val_natCast, Nat.mod_mod]

theorem sr2lakptKbM_Mval (φ : Sr2lakDig lay) (x : Fin lay.dX → ZMod 17) (b : ℕ → ZMod 17)
    (xv bv : ℕ → ℕ) (hx : ∀ l (h : l < lay.dX), (x ⟨l, h⟩).val = xv l)
    (hb : ∀ d, (b d).val = bv d) (m : ℕ) :
    (sr2lagM φ x b m).val = if m < lay.dX then xv m else
      (bv (m - lay.dX) + ∑ i ∈ range lay.dX,
        sr2lagD φ (sr2lagOffT lay + (m - lay.dX) * lay.dX + i) % 17 * xv i) % 17 := by
  unfold sr2lagM
  split_ifs with h
  · exact hx m h
  · have e : b (m - lay.dX) + ∑ i : Fin lay.dX, sr2lagT φ (m - lay.dX) i * x i =
        ((bv (m - lay.dX) + ∑ i ∈ range lay.dX,
          sr2lagD φ (sr2lagOffT lay + (m - lay.dX) * lay.dX + i) % 17 * xv i : ℕ) : ZMod 17) := by
      push_cast
      rw [← Fin.sum_univ_eq_sum_range (fun i => ((sr2lagD φ
        (sr2lagOffT lay + (m - lay.dX) * lay.dX + i) % 17 : ℕ) : ZMod 17) * ((xv i : ℕ) : ZMod 17))]
      congr 1
      · rw [← hb, ZMod.natCast_zmod_val]
      · refine sum_congr rfl fun i _ => ?_
        rw [← hx i i.isLt, ZMod.natCast_zmod_val]
        rfl
    rw [e, ZMod.val_natCast]

end M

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
# W16(a) affine kind RAM, point data: the local keys, the block expression (`ModSr2LayAffineKindRamFrPtsKbB`)

Prefix `sr2lakptKbB`. The value and time of `sr2lakptKbBE` (the key of a non-dense block) at the
environment `[nc, OUT, PB, CTX, β, r, LAY, blk, τ]`: `sr2lakptKbN lay β a xv dv`.
-/

namespace APSPResearch.Modular.SharedRows

open Light Finset Sr2lnkrexE

/-- Digit sums, `range` form. -/
theorem sr2lakptKb_enc_lt' (f : ℕ → ℕ) (k : ℕ) (hf : ∀ c, c < k → f c < 17) :
    ∑ c ∈ range k, f c * 17 ^ c < 17 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, pow_succ]
    have h1 := ih (fun c hc => hf c (by omega))
    have := Nat.mul_le_mul_right (17 ^ k) (Nat.le_of_lt_succ (hf k (by omega)))
    omega


section Val

variable {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ}

/-- Long division with every number at most `X`. -/
theorem sr2lakptKbB_ldiv {env : List ℕ} {ℓ : ℕ} {a b : Sr2lnkrexE} {x y ta tb X : ℕ}
    (hℓ : env.length = ℓ) (ha : Sr2lnkrexG W S PB D ν a env x ta)
    (hb : Sr2lnkrexG W S PB D ν b (env ++ [x]) y tb) (hy : 1 ≤ y) (hxX : x ≤ X) (hyX : y ≤ X)
    (hW : ((32 * X + 64 : ℕ) : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν (sr2lnkrexmLdiv ℓ a b) env (x / y)
      (ta + tb + sr2lnkrexmLdT X X) := by
  have h := Sr2lnkrexG.ldiv hℓ ha hb hy (le_trans (by exact_mod_cast (by omega : 16 * (x + y + 2) ≤
    32 * X + 64)) hW)
  exact h.mono (by have := sr2lnkrexm_ldT_mono hxX hyX; omega)

/-- Long remainder with every number at most `X`. -/
theorem sr2lakptKbB_lmd {env : List ℕ} {ℓ : ℕ} {a b : Sr2lnkrexE} {x y ta tb X : ℕ}
    (hℓ : env.length = ℓ) (ha : Sr2lnkrexG W S PB D ν a env x ta)
    (hb : Sr2lnkrexG W S PB D ν b (env ++ [x]) y tb) (hy : 1 ≤ y) (hxX : x ≤ X) (hyX : y ≤ X)
    (hW : ((32 * X + 64 : ℕ) : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν (sr2lnkrexmLmd ℓ a b) env (x % y)
      (ta + tb + sr2lnkrexmLdT X X + 150) := by
  have h := Sr2lnkrexG.lmd hℓ ha hb hy (le_trans (by exact_mod_cast (by omega : 16 * (x + y + 2) ≤
    32 * X + 64)) hW)
  exact h.mono (by have := sr2lnkrexm_ldT_mono hxX hyX; omega)

/-- `2^x` of a value with `2^x ≤ X`. -/
theorem sr2lakptKbB_pow2 {env : List ℕ} {a : Sr2lnkrexE} {x ta X Xc : ℕ}
    (ha : Sr2lnkrexG W S PB D ν a env x ta) (hxc : x ≤ Xc) (hX : 2 ^ x ≤ X)
    (hW : ((2 * X + 1 : ℕ) : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν (pow2 a) env (2 ^ x) (ta + 50 + 30 * Xc) := by
  have hx : x < 2 ^ x := Nat.lt_two_pow_self
  have h := Sr2lnkrexG.pow2 ha (le_trans (by exact_mod_cast (by omega : 2 ^ x + x + 1 ≤ 2 * X + 1))
    hW)
  exact h.mono (by omega)


set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
/-- Levels `10 ..= 16` of the key body (the value `a` is already in slot `9`): the env `e17` and
the time. The slots `4, 5, 7, 8` are not read. -/
theorem sr2lakptKbB_head' {lay : Sr2lakLay} {nc OUT CTX β r a LAY X Xc : ℕ}
    (hlay : Seg ν LAY (sr2lakqLay lay)) (hLP : LAY + (28 + 18 * lay.nB) ≤ PB) (hPS : PB ≤ S)
    (hXa : a ≤ X)
    (hp10c : 2 ^ (lay.US + lay.OS + lay.FS) ≤ X) (hlab : lay.labS ≤ X) (hp14c : 17 ^ lay.SP ≤ X)
    (hp15c : 2 ^ lay.RL ≤ X) (hX : 1 ≤ X) (hXc : Xc ≤ X)
    (hxe10 : lay.US + lay.OS + lay.FS ≤ Xc) (hxe15 : lay.RL ≤ Xc) (hxe14 : lay.SP ≤ Xc)
    (hW : ((S + 64 * X + 400 : ℕ) : ℤ) ≤ W) (blk τ : ℕ) (rest : Sr2lnkrexE) (y t : ℕ)
    (hrest : Sr2lnkrexG W S PB D ν rest
      [nc, OUT, PB, CTX, β, r, LAY, blk, τ, a, 2 ^ (lay.US + lay.OS + lay.FS),
        a / 2 ^ (lay.US + lay.OS + lay.FS), lay.labS, a / 2 ^ (lay.US + lay.OS + lay.FS) % lay.labS,
        17 ^ lay.SP, 2 ^ lay.RL,
        a / 2 ^ (lay.US + lay.OS + lay.FS) % lay.labS / 2 ^ lay.RL % 17 ^ lay.SP] y t) :
    Sr2lnkrexG W S PB D ν
      (lett (pow2 (add (add (ld (add (v 6) (c 21))) (ld (add (v 6) (c 22)))) (ld (add (v 6) (c 23))))) <|
      lett (sr2lnkrexmLdiv 11 (v 9) (v 10)) <|
      lett (ld (add (v 6) (c 18))) <|
      lett (Sr2lnkrexE.lt (v 12) (c 1) (v 11) (sr2lnkrexmLmd 13 (v 11) (v 12))) <|
      lett (sr2lakptKbP (ld (add (v 6) (c 4)))) <|
      lett (pow2 (ld (add (v 6) (c 5)))) <|
      lett (sr2lnkrexmLmd 16 (sr2lnkrexmLdiv 16 (v 13) (v 15)) (v 14)) <| rest)
      [nc, OUT, PB, CTX, β, r, LAY, blk, τ, a] y
      (sr2lnkrexmLdT X X * 6 + t + 2900 + 300 * Xc) := by
  have hp10 := hp10c
  have hp14 := hp14c
  have hp15 := hp15c
  have hWn : ∀ x : ℕ, x ≤ S + 64 * X + 400 → (x : ℤ) ≤ W := fun x hx =>
    le_trans (by exact_mod_cast hx) hW
  have hW32 : ((32 * X + 64 : ℕ) : ℤ) ≤ W := hWn _ (by omega)
  have hW2 : ((2 * X + 1 : ℕ) : ℤ) ≤ W := hWn _ (by omega)
  have rH : ∀ e < 28, ν (LAY + e) = (((sr2lakqHdr lay).getD e 0 : ℕ) : ℤ) := fun e he =>
    sr2lakqk_seg_hdr hlay he
  have hUS : lay.US + lay.OS + lay.FS < 2 ^ (lay.US + lay.OS + lay.FS) :=
    Nat.lt_two_pow_self
  have hSP : lay.SP < 17 ^ lay.SP := Nat.lt_pow_self (by norm_num)
  have hRL : lay.RL < 2 ^ lay.RL := Nat.lt_two_pow_self
  have hp17 : 0 < 17 ^ lay.SP := by positivity
  have hp2 : 0 < 2 ^ lay.RL := by positivity
  have hp1 : 0 < 2 ^ (lay.US + lay.OS + lay.FS) := by positivity
  have hq : a / 2 ^ (lay.US + lay.OS + lay.FS) ≤ a := Nat.div_le_self _ _
  have rd : ∀ (env : List ℕ) (k o y : ℕ) (b : ℕ), k < env.length → env.getD k 0 = b →
      ν (b + o) = y → b + o < PB → y ≤ X →
      Sr2lnkrexG W S PB D ν (ld (add (v k) (c o))) env y 60 :=
    fun env k o y b hk hb hν hP hy =>
      sr2lakptKb_rd hk hb hν hP hPS (hWn S (by omega)) (hWn y (by omega))
  have vt : ∀ (env : List ℕ) (k y : ℕ), k < env.length → env.getD k 0 = y → y ≤ X →
      Sr2lnkrexG W S PB D ν (v k) env y 15 :=
    fun env k y hk hy hX' => Sr2lnkrexG.vat hk hy (hWn _ (by omega))
  -- level 10
  set e10 : List ℕ := [nc, OUT, PB, CTX, β, r, LAY, blk, τ, a] with he10
  have rd10 : ∀ (k : ℕ) (z : ℕ), k < 28 → ν (LAY + k) = (z : ℤ) → z ≤ X →
      Sr2lnkrexG W S PB D ν (ld (add (v 6) (c k))) e10 z 60 := fun k z hk hν hz =>
    rd e10 6 k z LAY (by simp [he10]) (by simp [he10]) hν (by omega) hz
  have G10 := sr2lakptKbB_pow2 (X := X) (Xc := Xc) (Sr2lnkrexG.add (Sr2lnkrexG.add
    (rd10 21 lay.US (by norm_num) (by rw [rH 21 (by norm_num)]; rfl) (by omega))
    (rd10 22 lay.OS (by norm_num) (by rw [rH 22 (by norm_num)]; rfl) (by omega)) (hWn _ (by omega)))
    (rd10 23 lay.FS (by norm_num) (by rw [rH 23 (by norm_num)]; rfl) (by omega)) (hWn _ (by omega)))
    hxe10 hp10c hW2
  -- level 11
  set e11 := e10 ++ [2 ^ (lay.US + lay.OS + lay.FS)] with he11
  have G11 := sr2lakptKbB_ldiv (X := X) (ℓ := 11) (by simp [he11, he10])
    (vt e11 9 a (by simp [he11, he10]) (by simp [he11, he10]) hXa)
    (vt (e11 ++ [a]) 10 (2 ^ (lay.US + lay.OS + lay.FS)) (by simp [he11, he10])
      (by simp [he11, he10]) hp10) (by omega) hXa hp10 hW32
  -- level 12
  set e12 := e11 ++ [a / 2 ^ (lay.US + lay.OS + lay.FS)] with he12
  have G12 := rd e12 6 18 lay.labS LAY (by simp [he12, he11, he10]) (by simp [he12, he11, he10])
    (by rw [rH 18 (by norm_num)]; rfl) (by omega) hlab
  -- level 13
  set e13 := e12 ++ [lay.labS] with he13
  have G13 := Sr2lnkrexG.lt (p := v 11) (q := sr2lnkrexmLmd 13 (v 11) (v 12))
    (vt e13 12 lay.labS (by simp [he13, he12, he11, he10]) (by simp [he13, he12, he11, he10]) hlab)
    (Sr2lnkrexG.c (n := 1) (hWn 1 (by omega)) (env := e13))
    (vp := a / 2 ^ (lay.US + lay.OS + lay.FS)) (tp := 15)
    (fun _ => vt e13 11 (a / 2 ^ (lay.US + lay.OS + lay.FS)) (by simp [he13, he12, he11, he10])
      (by simp [he13, he12, he11, he10]) (by omega))
    (vq := a / 2 ^ (lay.US + lay.OS + lay.FS) % lay.labS) (tq := 15 + 15 + sr2lnkrexmLdT X X + 150)
    (fun hnl => by
      have h := sr2lakptKbB_lmd (X := X) (ℓ := 13) (by simp [he13, he12, he11, he10])
        (vt e13 11 (a / 2 ^ (lay.US + lay.OS + lay.FS)) (by simp [he13, he12, he11, he10])
          (by simp [he13, he12, he11, he10]) (by omega))
        (vt (e13 ++ [a / 2 ^ (lay.US + lay.OS + lay.FS)]) 12 lay.labS
          (by simp [he13, he12, he11, he10]) (by simp [he13, he12, he11, he10]) hlab)
        (by omega) (by omega) hlab hW32
      exact h)
  have hG13v : (if lay.labS < 1 then a / 2 ^ (lay.US + lay.OS + lay.FS) else
      a / 2 ^ (lay.US + lay.OS + lay.FS) % lay.labS) =
      a / 2 ^ (lay.US + lay.OS + lay.FS) % lay.labS := by
    split_ifs with h
    · have : lay.labS = 0 := by omega
      rw [this, Nat.mod_zero]
    · rfl
  rw [hG13v] at G13
  set ls := a / 2 ^ (lay.US + lay.OS + lay.FS) % lay.labS with hls
  have hlsX : ls ≤ X := by have := Nat.mod_le (a / 2 ^ (lay.US + lay.OS + lay.FS)) lay.labS; omega
  -- level 14
  set e14 := e13 ++ [ls] with he14
  have G14 := sr2lakptKb_p17 (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := e14)
    (rd e14 6 4 lay.SP LAY (by simp [he14, he13, he12, he11, he10])
      (by simp [he14, he13, he12, he11, he10]) (by rw [rH 4 (by norm_num)]; rfl) (by omega)
      (by omega)) (hWn _ (by omega))
  -- level 15
  set e15 := e14 ++ [17 ^ lay.SP] with he15
  have G15 := sr2lakptKbB_pow2 (X := X) (Xc := Xc) (env := e15)
    (rd e15 6 5 lay.RL LAY (by simp [he15, he14, he13, he12, he11, he10])
      (by simp [he15, he14, he13, he12, he11, he10]) (by rw [rH 5 (by norm_num)]; rfl) (by omega)
      (by omega)) hxe15 hp15c hW2
  -- level 16
  set e16 := e15 ++ [2 ^ lay.RL] with he16
  have G16a := sr2lakptKbB_ldiv (X := X) (ℓ := 16) (by simp [he16, he15, he14, he13, he12, he11, he10])
    (vt e16 13 ls (by simp [he16, he15, he14, he13, he12, he11, he10])
      (by simp [he16, he15, he14, he13, he12, he11, he10]) hlsX)
    (vt (e16 ++ [ls]) 15 (2 ^ lay.RL) (by simp [he16, he15, he14, he13, he12, he11, he10])
      (by simp [he16, he15, he14, he13, he12, he11, he10]) hp15) (by omega) hlsX hp15 hW32
  have hlsd : ls / 2 ^ lay.RL ≤ X := le_trans (Nat.div_le_self _ _) hlsX
  have G16 := sr2lakptKbB_lmd (X := X) (ℓ := 16) (by simp [he16, he15, he14, he13, he12, he11, he10])
    G16a (vt (e16 ++ [ls / 2 ^ lay.RL]) 14 (17 ^ lay.SP)
      (by simp [he16, he15, he14, he13, he12, he11, he10])
      (by simp [he16, he15, he14, he13, he12, he11, he10]) hp14) (by omega) hlsd hp14 hW32
  have G := Sr2lnkrexG.lett G10 (Sr2lnkrexG.lett G11 (Sr2lnkrexG.lett G12
    (Sr2lnkrexG.lett G13 (Sr2lnkrexG.lett G14 (Sr2lnkrexG.lett G15 (Sr2lnkrexG.lett G16 hrest))))))
  refine G.mono ?_
  omega



set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
/-- Levels `9 ..= 16` of the key body: the env `e17` and the time. -/
theorem sr2lakptKbB_head {lay : Sr2lakLay} {nc OUT CTX β r a LAY X Xc : ℕ}
    (hlay : Seg ν LAY (sr2lakqLay lay)) (hLP : LAY + (28 + 18 * lay.nB) ≤ PB) (hPS : PB ≤ S)
    (hCa : ν (CTX + 1) = a) (hCP : CTX + 1 < PB) (hXa : a ≤ X)
    (hp10c : 2 ^ (lay.US + lay.OS + lay.FS) ≤ X) (hlab : lay.labS ≤ X) (hp14c : 17 ^ lay.SP ≤ X)
    (hp15c : 2 ^ lay.RL ≤ X) (hX : 1 ≤ X) (hXc : Xc ≤ X)
    (hxe10 : lay.US + lay.OS + lay.FS ≤ Xc) (hxe15 : lay.RL ≤ Xc) (hxe14 : lay.SP ≤ Xc)
    (hW : ((S + 64 * X + 400 : ℕ) : ℤ) ≤ W) (blk τ : ℕ) (rest : Sr2lnkrexE) (y t : ℕ)
    (hrest : Sr2lnkrexG W S PB D ν rest
      [nc, OUT, PB, CTX, β, r, LAY, blk, τ, a, 2 ^ (lay.US + lay.OS + lay.FS),
        a / 2 ^ (lay.US + lay.OS + lay.FS), lay.labS, a / 2 ^ (lay.US + lay.OS + lay.FS) % lay.labS,
        17 ^ lay.SP, 2 ^ lay.RL,
        a / 2 ^ (lay.US + lay.OS + lay.FS) % lay.labS / 2 ^ lay.RL % 17 ^ lay.SP] y t) :
    Sr2lnkrexG W S PB D ν
      (lett (ld (add (v 3) (c 1))) <|
      lett (pow2 (add (add (ld (add (v 6) (c 21))) (ld (add (v 6) (c 22)))) (ld (add (v 6) (c 23))))) <|
      lett (sr2lnkrexmLdiv 11 (v 9) (v 10)) <|
      lett (ld (add (v 6) (c 18))) <|
      lett (Sr2lnkrexE.lt (v 12) (c 1) (v 11) (sr2lnkrexmLmd 13 (v 11) (v 12))) <|
      lett (sr2lakptKbP (ld (add (v 6) (c 4)))) <|
      lett (pow2 (ld (add (v 6) (c 5)))) <|
      lett (sr2lnkrexmLmd 16 (sr2lnkrexmLdiv 16 (v 13) (v 15)) (v 14)) <| rest)
      [nc, OUT, PB, CTX, β, r, LAY, blk, τ] y
      (sr2lnkrexmLdT X X * 6 + t + 3000 + 300 * Xc) := by
  have hWn : ∀ x : ℕ, x ≤ S + 64 * X + 400 → (x : ℤ) ≤ W := fun x hx =>
    le_trans (by exact_mod_cast hx) hW
  have G9 := sr2lakptKb_rd (D := D) (env := [nc, OUT, PB, CTX, β, r, LAY, blk, τ]) (k := 3) (b := CTX) (o := 1)
    (by simp) (by simp) hCa hCP hPS (hWn S (by omega)) (hWn a (by omega))
  have H := sr2lakptKbB_head' (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (lay := lay) (nc := nc)
    (OUT := OUT) (CTX := CTX) (β := β) (r := r) (a := a) (LAY := LAY) (X := X) (Xc := Xc)
    hlay hLP hPS hXa hp10c hlab hp14c hp15c hX hXc hxe10 hxe15 hxe14 hW blk τ rest y t hrest
  exact (Sr2lnkrexG.lett G9 H).mono (by omega)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
/-- Levels `17 ..= 24` of the key body. -/
theorem sr2lakptKbB_mid {lay : Sr2lakLay} {nc OUT CTX β r a LAY FR kC X Xc CXb MTa : ℕ}
    (hlay : Seg ν LAY (sr2lakqLay lay)) (hβ : β < lay.nB) (hτT : lay.blkTy β < lay.nTy)
    (hLP : LAY + (28 + 18 * lay.nB) ≤ PB) (hPS : PB ≤ S)
    (hC3 : ν (CTX + 3) = FR) (hCk : ν (CTX + kC) = CXb) (hC7 : ν (CTX + 7) = MTa)
    (hCP : CTX + 8 ≤ PB) (hkC : CTX + kC < PB)
    (hXa : a ≤ X) (hlab : lay.labS ≤ X) (hp14c : 17 ^ lay.SP ≤ X) (hp15c : 2 ^ lay.RL ≤ X)
    (hpm : 2 ^ lay.RL * 17 ^ lay.SP ≤ X) (hX : 1 ≤ X) (hXc : Xc ≤ X)
    (hpUS : 2 ^ lay.US ≤ X) (hpoS : 2 ^ lay.off (·.oS) β ≤ X) (hpoS' : 2 ^ (lay.ty β).oS ≤ X)
    (hpoa : 2 ^ lay.off (·.ap) β ≤ X) (hpap : 2 ^ (lay.ty β).ap ≤ X)
    (heUS : lay.US ≤ Xc) (heoS : lay.off (·.oS) β ≤ Xc) (heoS' : (lay.ty β).oS ≤ Xc)
    (heoa : lay.off (·.ap) β ≤ Xc) (heap : (lay.ty β).ap ≤ Xc)
    (hKXc : sr2lakptKbK lay ≤ Xc) (hnJ : (lay.ty β).nJ ≤ X) (hoJ : lay.off (·.nJ) β ≤ X) (hdX : lay.dX ≤ X)
    (hrX : r ≤ X) (hFR : FR ≤ S) (hOT : sr2lagOffT lay ≤ X) (hXB : CXb + r * lay.dX ≤ S) (hMT : MTa ≤ S)
    (hW : ((S + 64 * X + 400 : ℕ) : ℤ) ≤ W) (rest : Sr2lnkrexE) (y t : ℕ)
    (hrest : Sr2lnkrexG W S PB D ν rest
      [nc, OUT, PB, CTX, β, r, LAY, LAY + (28 + 18 * β), lay.blkTy β, a, 2 ^ (lay.US + lay.OS + lay.FS),
        a / 2 ^ (lay.US + lay.OS + lay.FS), lay.labS, a / 2 ^ (lay.US + lay.OS + lay.FS) % lay.labS,
        17 ^ lay.SP, 2 ^ lay.RL,
        a / 2 ^ (lay.US + lay.OS + lay.FS) % lay.labS / 2 ^ lay.RL % 17 ^ lay.SP,
        a / 2 ^ lay.US / 2 ^ lay.off (·.oS) β % 2 ^ (lay.ty β).oS,
        a / 2 ^ (lay.US + lay.OS + lay.FS) % lay.labS / (2 ^ lay.RL * 17 ^ lay.SP) /
          2 ^ lay.off (·.ap) β % 2 ^ (lay.ty β).ap,
        (lay.ty β).nJ, lay.off (·.nJ) β, lay.dX, FR + sr2lagOffT lay, CXb + r * lay.dX, MTa] y t) :
    Sr2lnkrexG W S PB D ν
      (lett (sr2lnkrexmLmd 17 (sr2lnkrexmLdiv 17 (sr2lnkrexmLdiv 17 (v 9) (pow2 (ld (add (v 6) (c 21)))))
        (pow2 (ld (add (v 7) (c 13))))) (pow2 (tab (sr2lakptTab lay (·.oS)) (v 8)))) <|
      lett (sr2lnkrexmLmd 18 (sr2lnkrexmLdiv 18 (sr2lnkrexmLdiv 18 (v 13) (mul (v 15) (v 14)))
        (pow2 (ld (add (v 7) (c 5))))) (pow2 (tab (sr2lakptTab lay (·.ap)) (v 8)))) <|
      lett (tab (sr2lakptTab lay (·.nJ)) (v 8)) <|
      lett (ld (add (v 7) (c 4))) <|
      lett (ld (add (v 6) (c 1))) <|
      lett (add (ld (add (v 3) (c 3))) (ld (add (v 6) (c 13)))) <|
      lett (add (ld (add (v 3) (c kC))) (mul (v 5) (v 21))) <|
      lett (ld (add (v 3) (c 7))) <| rest)
      [nc, OUT, PB, CTX, β, r, LAY, LAY + (28 + 18 * β), lay.blkTy β, a, 2 ^ (lay.US + lay.OS + lay.FS),
        a / 2 ^ (lay.US + lay.OS + lay.FS), lay.labS, a / 2 ^ (lay.US + lay.OS + lay.FS) % lay.labS,
        17 ^ lay.SP, 2 ^ lay.RL,
        a / 2 ^ (lay.US + lay.OS + lay.FS) % lay.labS / 2 ^ lay.RL % 17 ^ lay.SP] y
      (sr2lnkrexmLdT X X * 7 + t + 6000 + 600 * Xc) := by
  have hp14 := hp14c
  have hp15 := hp15c
  have hKX := le_trans hKXc hXc
  have hWn : ∀ x : ℕ, x ≤ S + 64 * X + 400 → (x : ℤ) ≤ W := fun x hx =>
    le_trans (by exact_mod_cast hx) hW
  have hW32 : ((32 * X + 64 : ℕ) : ℤ) ≤ W := hWn _ (by omega)
  have hW2 : ((2 * X + 1 : ℕ) : ℤ) ≤ W := hWn _ (by omega)
  have hpUS' := hpUS
  have hpoS_ := hpoS
  have hpoS'_ := hpoS'
  have hpoa_ := hpoa
  have hpap_ := hpap
  have rH : ∀ e < 28, ν (LAY + e) = (((sr2lakqHdr lay).getD e 0 : ℕ) : ℤ) := fun e he =>
    sr2lakqk_seg_hdr hlay he
  have rB : ∀ e < 18, ν (LAY + (28 + 18 * β) + e) = (((sr2lakqBlk lay β).getD e 0 : ℕ) : ℤ) :=
    fun e he => by rw [show LAY + (28 + 18 * β) + e = LAY + (28 + 18 * β + e) by omega]
                   exact sr2lakqk_seg_blk hlay hβ he
  have hnT : lay.nTy ≤ Xc := by unfold sr2lakptKbK at hKXc; omega
  have hp1 : 0 < 2 ^ lay.RL := by positivity
  have hp2 : 0 < 17 ^ lay.SP := by positivity
  have hp3 : 0 < 2 ^ lay.RL * 17 ^ lay.SP := by positivity
  have hp4 : 0 < 2 ^ lay.US := by positivity
  have hp5 : 0 < 2 ^ lay.off (·.oS) β := by positivity
  have hp6 : 0 < 2 ^ (lay.ty β).oS := by positivity
  have hp7 : 0 < 2 ^ lay.off (·.ap) β := by positivity
  have hp8 : 0 < 2 ^ (lay.ty β).ap := by positivity
  have rd : ∀ (env : List ℕ) (k o y : ℕ) (b : ℕ), k < env.length → env.getD k 0 = b →
      ν (b + o) = y → b + o < PB → y ≤ X →
      Sr2lnkrexG W S PB D ν (ld (add (v k) (c o))) env y 60 :=
    fun env k o y b hk hb hν hP hy =>
      sr2lakptKb_rd hk hb hν hP hPS (hWn S (by omega)) (hWn y (by omega))
  have vt : ∀ (env : List ℕ) (k y : ℕ), k < env.length → env.getD k 0 = y → y ≤ X →
      Sr2lnkrexG W S PB D ν (v k) env y 15 :=
    fun env k y hk hy hX' => Sr2lnkrexG.vat hk hy (hWn _ (by omega))
  have rdA : ∀ (env : List ℕ) (k o y : ℕ) (b : ℕ), k < env.length → env.getD k 0 = b →
      ν (b + o) = y → b + o < PB → y ≤ S →
      Sr2lnkrexG W S PB D ν (ld (add (v k) (c o))) env y 60 :=
    fun env k o y b hk hb hν hP hy =>
      sr2lakptKb_rd hk hb hν hP hPS (hWn S (by omega)) (hWn y (by omega))
  have tabG : ∀ (f : Sr2lakTy → ℕ), (∀ τ, f τ ≤ τ.oS + τ.ap + τ.nJ + 1) → ∀ (env : List ℕ),
      8 < env.length → env.getD 8 0 = lay.blkTy β →
      Sr2lnkrexG W S PB D ν (tab (sr2lakptTab lay f) (v 8)) env (f (lay.ty β))
        (15 + 15 * (lay.nTy + 1)) := fun f hf env hl h8 => by
    have h := Sr2lnkrexG.tab (Sr2lnkrexG.vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
      (env := env) (k := 8) (y := lay.blkTy β) hl h8 (hWn _ (by omega)))
      (fun y hy => hWn _ (by have := sr2lakptKb_K lay f hf y hy; omega))
      (by rw [sr2lakpt_tab_len]; exact hWn _ (by omega))
    rw [sr2lakpt_tab_get lay f hτT, sr2lakpt_tab_len] at h
    exact h
  have P2rd : ∀ (env : List ℕ) (k o b z : ℕ), k < env.length → env.getD k 0 = b →
      ν (b + o) = (z : ℤ) → b + o < PB → z ≤ Xc → 2 ^ z ≤ X →
      Sr2lnkrexG W S PB D ν (pow2 (ld (add (v k) (c o)))) env (2 ^ z) (60 + 50 + 30 * Xc) :=
    fun env k o b z hk hb hν hP hze hz => by
      have hz' : z < 2 ^ z := Nat.lt_two_pow_self
      exact sr2lakptKbB_pow2 (X := X) (Xc := Xc) (rd env k o z b hk hb hν hP (by omega)) hze hz hW2
  have hUS' : lay.US + lay.OS + lay.FS < 2 ^ (lay.US + lay.OS + lay.FS) := Nat.lt_two_pow_self
  have hUSl : lay.US < 2 ^ lay.US := Nat.lt_two_pow_self
  set e17 : List ℕ := [nc, OUT, PB, CTX, β, r, LAY, LAY + (28 + 18 * β), lay.blkTy β, a,
    2 ^ (lay.US + lay.OS + lay.FS), a / 2 ^ (lay.US + lay.OS + lay.FS), lay.labS,
    a / 2 ^ (lay.US + lay.OS + lay.FS) % lay.labS, 17 ^ lay.SP, 2 ^ lay.RL,
    a / 2 ^ (lay.US + lay.OS + lay.FS) % lay.labS / 2 ^ lay.RL % 17 ^ lay.SP] with he17
  -- level 17
  have G17a := sr2lakptKbB_ldiv (X := X) (ℓ := 17) (by simp [he17])
    (vt e17 9 a (by simp [he17]) (by simp [he17]) hXa)
    (P2rd (e17 ++ [a]) 6 21 LAY lay.US (by simp [he17]) (by simp [he17])
      (by rw [rH 21 (by norm_num)]; rfl) (by omega) heUS hpUS) (by omega) hXa hpUS' hW32
  have hq1 : a / 2 ^ lay.US ≤ X := le_trans (Nat.div_le_self _ _) hXa
  have G17b := sr2lakptKbB_ldiv (X := X) (ℓ := 17) (by simp [he17]) G17a
    (P2rd (e17 ++ [a / 2 ^ lay.US]) 7 13 (LAY + (28 + 18 * β)) (lay.off (·.oS) β) (by simp [he17])
      (by simp [he17]) (by rw [rB 13 (by norm_num)]; rfl) (by omega) heoS hpoS) (by omega) hq1 hpoS_ hW32
  have hq2 : a / 2 ^ lay.US / 2 ^ lay.off (·.oS) β ≤ X := le_trans (Nat.div_le_self _ _) hq1
  have T17 := tabG (·.oS) (fun τ => by show τ.oS ≤ _; omega) (e17 ++ [a / 2 ^ lay.US / 2 ^ lay.off (·.oS) β])
    (by simp [he17]) (by simp [he17])
  have G17c := sr2lakptKbB_pow2 (X := X) (Xc := Xc) T17 heoS' hpoS' hW2
  have G17 := sr2lakptKbB_lmd (X := X) (ℓ := 17) (by simp [he17]) G17b G17c (by omega) hq2 hpoS'_ hW32
  set e18 := e17 ++ [a / 2 ^ lay.US / 2 ^ lay.off (·.oS) β % 2 ^ (lay.ty β).oS] with he18
  -- level 18
  set ls := a / 2 ^ (lay.US + lay.OS + lay.FS) % lay.labS with hls
  have hlsX : ls ≤ X := by
    have := Nat.mod_le (a / 2 ^ (lay.US + lay.OS + lay.FS)) lay.labS
    have := Nat.div_le_self a (2 ^ (lay.US + lay.OS + lay.FS)); omega
  have M18 := Sr2lnkrexG.mul (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := e18 ++ [ls])
    (vt (e18 ++ [ls]) 15 (2 ^ lay.RL) (by simp [he18, he17]) (by simp [he18, he17]) hp15)
    (vt (e18 ++ [ls]) 14 (17 ^ lay.SP) (by simp [he18, he17]) (by simp [he18, he17]) hp14)
    (hWn _ (by omega))
  have G18a := sr2lakptKbB_ldiv (X := X) (ℓ := 18) (by simp [he18, he17])
    (vt e18 13 ls (by simp [he18, he17]) (by simp [he18, he17]) hlsX) M18 (by omega) hlsX hpm hW32
  have hr1 : ls / (2 ^ lay.RL * 17 ^ lay.SP) ≤ X := le_trans (Nat.div_le_self _ _) hlsX
  have G18b := sr2lakptKbB_ldiv (X := X) (ℓ := 18) (by simp [he18, he17]) G18a
    (P2rd (e18 ++ [ls / (2 ^ lay.RL * 17 ^ lay.SP)]) 7 5 (LAY + (28 + 18 * β)) (lay.off (·.ap) β)
      (by simp [he18, he17]) (by simp [he18, he17]) (by rw [rB 5 (by norm_num)]; rfl) (by omega) heoa hpoa)
    (by omega) hr1 hpoa_ hW32
  have hr2 : ls / (2 ^ lay.RL * 17 ^ lay.SP) / 2 ^ lay.off (·.ap) β ≤ X :=
    le_trans (Nat.div_le_self _ _) hr1
  have T18 := tabG (·.ap) (fun τ => by show τ.ap ≤ _; omega)
    (e18 ++ [ls / (2 ^ lay.RL * 17 ^ lay.SP) / 2 ^ lay.off (·.ap) β]) (by simp [he18, he17])
    (by simp [he18, he17])
  have G18c := sr2lakptKbB_pow2 (X := X) (Xc := Xc) T18 heap hpap hW2
  have G18 := sr2lakptKbB_lmd (X := X) (ℓ := 18) (by simp [he18, he17]) G18b G18c (by omega) hr2 hpap_ hW32
  set e19 := e18 ++ [ls / (2 ^ lay.RL * 17 ^ lay.SP) / 2 ^ lay.off (·.ap) β % 2 ^ (lay.ty β).ap]
    with he19
  -- level 19: nJ
  have G19 := tabG (·.nJ) (fun τ => by show τ.nJ ≤ _; omega) e19 (by simp [he19, he18, he17])
    (by simp [he19, he18, he17])
  set e20 := e19 ++ [(lay.ty β).nJ] with he20
  -- levels 20 ..= 24
  have G20 := rd e20 7 4 (lay.off (·.nJ) β) (LAY + (28 + 18 * β)) (by simp [he20, he19, he18, he17])
    (by simp [he20, he19, he18, he17]) (by rw [rB 4 (by norm_num)]; rfl) (by omega) hoJ
  set e21 := e20 ++ [lay.off (·.nJ) β] with he21
  have G21 := rd e21 6 1 lay.dX LAY (by simp [he21, he20, he19, he18, he17])
    (by simp [he21, he20, he19, he18, he17]) (by rw [rH 1 (by norm_num)]; rfl) (by omega) hdX
  set e22 := e21 ++ [lay.dX] with he22
  have G22 := Sr2lnkrexG.add (rdA e22 3 3 FR CTX (by simp [he22, he21, he20, he19, he18, he17])
    (by simp [he22, he21, he20, he19, he18, he17]) hC3 (by omega) hFR)
    (rd e22 6 13 (sr2lagOffT lay) LAY (by simp [he22, he21, he20, he19, he18, he17])
      (by simp [he22, he21, he20, he19, he18, he17]) (by rw [rH 13 (by norm_num)]; rfl) (by omega) hOT)
    (hWn _ (by omega))
  set e23 := e22 ++ [FR + sr2lagOffT lay] with he23
  have G23 := Sr2lnkrexG.add (rdA e23 3 kC CXb CTX (by simp [he23, he22, he21, he20, he19, he18, he17])
    (by simp [he23, he22, he21, he20, he19, he18, he17]) hCk hkC (by omega))
    (Sr2lnkrexG.mul (vt e23 5 r (by simp [he23, he22, he21, he20, he19, he18, he17])
      (by simp [he23, he22, he21, he20, he19, he18, he17]) (by omega))
      (vt e23 21 lay.dX (by simp [he23, he22, he21, he20, he19, he18, he17])
        (by simp [he23, he22, he21, he20, he19, he18, he17]) hdX) (hWn _ (by omega)))
    (hWn _ (by omega))
  set e24 := e23 ++ [CXb + r * lay.dX] with he24
  have G24 := rdA e24 3 7 MTa CTX (by simp [he24, he23, he22, he21, he20, he19, he18, he17])
    (by simp [he24, he23, he22, he21, he20, he19, he18, he17]) hC7 (by omega) hMT
  have G := Sr2lnkrexG.lett G17 (Sr2lnkrexG.lett G18 (Sr2lnkrexG.lett G19 (Sr2lnkrexG.lett G20
    (Sr2lnkrexG.lett G21 (Sr2lnkrexG.lett G22 (Sr2lnkrexG.lett G23 (Sr2lnkrexG.lett G24 hrest)))))))
  refine G.mono ?_
  omega



/-- The per-type table read at the block type. -/
theorem sr2lakptKbB_tab {lay : Sr2lakLay} {β X : ℕ} (hτT : lay.blkTy β < lay.nTy)
    (hKX : sr2lakptKbK lay ≤ X) (hW : ((S + 64 * X + 400 : ℕ) : ℤ) ≤ W)
    (f : Sr2lakTy → ℕ) (hf : ∀ τ, f τ ≤ τ.oS + τ.ap + τ.nJ + 1) (env : List ℕ)
    (hl : 8 < env.length) (h8 : env.getD 8 0 = lay.blkTy β) :
    Sr2lnkrexG W S PB D ν (tab (sr2lakptTab lay f) (v 8)) env (f (lay.ty β))
      (15 + 15 * (lay.nTy + 1)) := by
  have hWn : ∀ x : ℕ, x ≤ S + 64 * X + 400 → (x : ℤ) ≤ W := fun x hx =>
    le_trans (by exact_mod_cast hx) hW
  have hnT : lay.nTy ≤ X := by unfold sr2lakptKbK at hKX; omega
  have h := Sr2lnkrexG.tab (Sr2lnkrexG.vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
    (env := env) (k := 8) (y := lay.blkTy β) hl h8 (hWn _ (by omega)))
    (fun y hy => hWn _ (by have := sr2lakptKb_K lay f hf y hy; omega))
    (by rw [sr2lakpt_tab_len]; exact hWn _ (by omega))
  rw [sr2lakpt_tab_get lay f hτT, sr2lakpt_tab_len] at h
  exact h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
/-- **Level 25**: the key of a non-dense block. -/
theorem sr2lakptKbB_fin {lay : Sr2lakLay} {nc OUT CTX β r a LAY blk τ E10 q11 labS ls p14 p15 lsp
      osb apb nJ oJ dX TB XB MT X Xc n NT : ℕ} {xv dv : ℕ → ℕ}
    (hτ : τ = lay.blkTy β) (hτT : lay.blkTy β < lay.nTy) (hKXc : sr2lakptKbK lay ≤ Xc)
    (hXc : Xc ≤ X)
    (hPS : PB ≤ S) (hnJd : nJ = (lay.ty β).nJ)
    (hosb : osb ≤ X) (hapb : apb ≤ X) (hnJXc : nJ ≤ Xc) (hpap : 2 ^ (lay.ty β).ap ≤ X)
    (heap : (lay.ty β).ap ≤ Xc)
    (hfin : (osb * 2 ^ (lay.ty β).ap + apb + 1) * 17 ^ nJ ≤ X) (hX : 1 ≤ X)
    (hx : ∀ i < dX, ν (XB + i) = (xv i : ℤ)) (hxl : ∀ i < dX, xv i < 17)
    (hd : ∀ j < NT, ν (TB + j) = (dv j : ℤ)) (hdS : ∀ j < NT, dv j ≤ S)
    (hmt : ∀ j < NT, ν (MT + dv j) = ((dv j % 17 : ℕ) : ℤ)) (hma : ∀ j < NT, MT + dv j < PB)
    (hNT : ∀ cc < nJ, dX ≤ oJ + cc → (oJ + cc - dX) * dX + dX ≤ NT)
    (hxa : XB + dX ≤ PB) (hta : TB + NT ≤ PB)
    (hlsp : lsp ≤ X) (h17m : ∀ cc < nJ, dX ≤ oJ + cc → 17 ^ (oJ + cc - dX) ≤ X)
    (hdX : 289 * dX + 100 ≤ X) (hmX : oJ + nJ ≤ X) (hmn : oJ + nJ ≤ n) (hmS : oJ + nJ ≤ S)
    (hdXS : dX ≤ S) (hW : ((S + 64 * X + 400 : ℕ) : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν
      (add (mul (add (mul (v 17) (pow2 (tab (sr2lakptTab lay (·.ap)) (v 8)))) (v 18))
        (sr2lakptKbP (v 19))) (red .sum (v 19) (c 0) (mul sr2lakptKbJE (sr2lakptKbP (v 25)))))
      [nc, OUT, PB, CTX, β, r, LAY, blk, τ, a, E10, q11, labS, ls, p14, p15, lsp, osb, apb, nJ, oJ,
        dX, TB, XB, MT]
      ((osb * 2 ^ (lay.ty β).ap + apb) * 17 ^ nJ +
        ∑ cc ∈ range nJ, sr2lakptKbJ xv dv lsp dX (oJ + cc) * 17 ^ cc)
      (5000 + 600 * Xc + nJ * (sr2lakptKbTc X dX n + 50)) := by
  have hKX := le_trans hKXc hXc
  have hnJX := le_trans hnJXc hXc
  have hpapX := hpap
  have hWn : ∀ x : ℕ, x ≤ S + 64 * X + 400 → (x : ℤ) ≤ W := fun x hx =>
    le_trans (by exact_mod_cast hx) hW
  have hW2 : ((2 * X + 1 : ℕ) : ℤ) ≤ W := hWn _ (by omega)
  set e : List ℕ := [nc, OUT, PB, CTX, β, r, LAY, blk, τ, a, E10, q11, labS, ls, p14, p15, lsp,
    osb, apb, nJ, oJ, dX, TB, XB, MT] with he
  have hp17 : 0 < 17 ^ nJ := by positivity
  have hp2 : 0 < 2 ^ (lay.ty β).ap := by positivity
  have h17X : 17 ^ nJ ≤ X := le_trans (Nat.le_mul_of_pos_left _ (by omega)) hfin
  have hnJl : nJ < 17 ^ nJ := Nat.lt_pow_self (by norm_num)
  have hnT : lay.nTy ≤ Xc := by unfold sr2lakptKbK at hKXc; omega
  have hosbp : osb * 2 ^ (lay.ty β).ap ≤ X := by
    have h1 : osb * 2 ^ (lay.ty β).ap ≤ (osb * 2 ^ (lay.ty β).ap + apb + 1) * 17 ^ nJ :=
      le_trans (by omega) (Nat.le_mul_of_pos_right _ hp17)
    omega
  have vt : ∀ (env : List ℕ) (k y : ℕ), k < env.length → env.getD k 0 = y → y ≤ X →
      Sr2lnkrexG W S PB D ν (v k) env y 15 :=
    fun env k y hk hy hX' => Sr2lnkrexG.vat hk hy (hWn _ (by omega))
  have Gt := sr2lakptKbB_tab (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (β := β) hτT hKX hW
    (·.ap) (fun τ => by show τ.ap ≤ _; omega) e (by simp [he]) (by simp [he, hτ])
  have Gp := sr2lakptKbB_pow2 (X := X) (Xc := Xc) Gt heap hpap hW2
  have Gm1 := Sr2lnkrexG.mul (vt e 17 osb (by simp [he]) (by simp [he]) hosb) Gp (hWn _ (by omega))
  have Ga := Sr2lnkrexG.add Gm1 (vt e 18 apb (by simp [he]) (by simp [he]) hapb) (hWn _ (by
    have : (osb * 2 ^ (lay.ty β).ap + apb) * 1 ≤ (osb * 2 ^ (lay.ty β).ap + apb) * 17 ^ nJ :=
      Nat.mul_le_mul_left _ hp17
    omega))
  have GP := sr2lakptKb_p17 (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (env := e)
    (vt e 19 nJ (by simp [he]) (by simp [he]) hnJX) (hWn _ (by omega))
  have hAB : (osb * 2 ^ (lay.ty β).ap + apb) * 17 ^ nJ + 17 ^ nJ ≤ X := by
    have : (osb * 2 ^ (lay.ty β).ap + apb + 1) * 17 ^ nJ =
        (osb * 2 ^ (lay.ty β).ap + apb) * 17 ^ nJ + 17 ^ nJ := by ring
    omega
  have Gm2 := Sr2lnkrexG.mul Ga GP (hWn _ (by omega))
  have hJl : ∀ cc, cc < nJ → sr2lakptKbJ xv dv lsp dX (oJ + cc) < 17 := fun cc hcc => by
    unfold sr2lakptKbJ; split_ifs with h
    · exact hxl _ h
    · exact Nat.mod_lt _ (by norm_num)
  have hsum : ∑ cc ∈ range nJ, sr2lakptKbJ xv dv lsp dX (oJ + cc) * 17 ^ cc < 17 ^ nJ :=
    sr2lakptKb_enc_lt' (fun cc => sr2lakptKbJ xv dv lsp dX (oJ + cc)) nJ hJl
  have Gs := Sr2lnkrexG.sum (fun cc => sr2lakptKbJ xv dv lsp dX (oJ + cc) * 17 ^ cc)
    (vt e 19 nJ (by simp [he]) (by simp [he]) hnJX)
    (by have := hWn (nJ + 1) (by omega); push_cast at this; exact this)
    (fun j hj => by
      have hl : (e ++ [j]).length = 26 := by simp [he]
      have g : ∀ k y, k < 25 → e.getD k 0 = y → (e ++ [j]).getD k 0 = y := fun k y hk hy => by
        rw [List.getD_append _ _ _ _ (by simp [he]; omega)]; exact hy
      refine sr2lakptKb_J (e := e ++ [j]) (cc := j) (NT := NT) (X := X) (n := n) hl
        (g 16 lsp (by omega) (by simp [he])) (g 20 oJ (by omega) (by simp [he]))
        (g 21 dX (by omega) (by simp [he])) (g 22 TB (by omega) (by simp [he]))
        (g 23 XB (by omega) (by simp [he])) (g 24 MT (by omega) (by simp [he]))
        (by simp [he]) hx hxl hd hdS hmt hma (hNT j hj) hxa hta hPS hlsp (h17m j hj) ?_ hdX
        (by omega) (by omega) (by omega) hdXS hW
      have : 17 ^ (j + 1) ≤ 17 ^ nJ := Nat.pow_le_pow_right (by norm_num) hj
      omega)
    (hWn _ (by omega))
  have Gf := Sr2lnkrexG.add Gm2 Gs (hWn _ (by omega))
  refine Gf.mono ?_
  have hmul : nJ * (sr2lakptKbTc X dX n + 50) = nJ * (sr2lakptKbTc X dX n + 50) := rfl
  omega



/-- The time of the key body. -/
def sr2lakptKbBTX (Xc X dX n nJ : ℕ) : ℕ :=
  sr2lnkrexmLdT X X * 13 + 14000 + 1500 * Xc + (5000 + 600 * Xc + nJ * (sr2lakptKbTc X dX n + 50))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
/-- **The key of a non-dense block** (`sr2lakptKbBE`): value `sr2lakptKbN`. -/
theorem sr2lakptKbB_val {lay : Sr2lakLay} {nc OUT CTX β r a LAY FR kC X Xc CXb MTa n NT : ℕ}
    {xv dv : ℕ → ℕ}
    (hlay : Seg ν LAY (sr2lakqLay lay)) (hβ : β < lay.nB) (hτT : lay.blkTy β < lay.nTy)
    (hLP : LAY + (28 + 18 * lay.nB) ≤ PB) (hPS : PB ≤ S)
    (hCa : ν (CTX + 1) = a) (hC3 : ν (CTX + 3) = FR) (hCk : ν (CTX + kC) = CXb)
    (hC7 : ν (CTX + 7) = MTa) (hCP : CTX + 8 ≤ PB) (hkC : CTX + kC < PB)
    (hXa : a ≤ X) (hp10 : 2 ^ (lay.US + lay.OS + lay.FS) ≤ X) (hlab : lay.labS ≤ X)
    (hp14 : 17 ^ lay.SP ≤ X) (hp15 : 2 ^ lay.RL ≤ X) (hpm : 2 ^ lay.RL * 17 ^ lay.SP ≤ X)
    (hX : 1 ≤ X) (hXc : Xc ≤ X) (hpUS : 2 ^ lay.US ≤ X) (hpoS : 2 ^ lay.off (·.oS) β ≤ X)
    (hpoS' : 2 ^ (lay.ty β).oS ≤ X) (hpoa : 2 ^ lay.off (·.ap) β ≤ X)
    (hpap : 2 ^ (lay.ty β).ap ≤ X)
    (hxe10 : lay.US + lay.OS + lay.FS ≤ Xc) (hxe15 : lay.RL ≤ Xc) (hxe14 : lay.SP ≤ Xc)
    (heUS : lay.US ≤ Xc) (heoS : lay.off (·.oS) β ≤ Xc) (heoS' : (lay.ty β).oS ≤ Xc)
    (heoa : lay.off (·.ap) β ≤ Xc) (heap : (lay.ty β).ap ≤ Xc) (hKX : sr2lakptKbK lay ≤ Xc) (hnJ : (lay.ty β).nJ ≤ Xc)
    (hoJ : lay.off (·.nJ) β ≤ X) (hdX : lay.dX ≤ X) (hrX : r ≤ X) (hFR : FR ≤ S)
    (hOT : sr2lagOffT lay ≤ X) (hXB : CXb + r * lay.dX ≤ S) (hMT : MTa ≤ S)
    (hfin : (a / 2 ^ lay.US / 2 ^ lay.off (·.oS) β % 2 ^ (lay.ty β).oS * 2 ^ (lay.ty β).ap +
      a / 2 ^ (lay.US + lay.OS + lay.FS) % lay.labS / (2 ^ lay.RL * 17 ^ lay.SP) /
        2 ^ lay.off (·.ap) β % 2 ^ (lay.ty β).ap + 1) * 17 ^ (lay.ty β).nJ ≤ X)
    (hx : ∀ i < lay.dX, ν (CXb + r * lay.dX + i) = (xv i : ℤ)) (hxl : ∀ i < lay.dX, xv i < 17)
    (hd : ∀ j < NT, ν (FR + sr2lagOffT lay + j) = (dv j : ℤ)) (hdS : ∀ j < NT, dv j ≤ S)
    (hmt : ∀ j < NT, ν (MTa + dv j) = ((dv j % 17 : ℕ) : ℤ)) (hma : ∀ j < NT, MTa + dv j < PB)
    (hNT : ∀ cc < (lay.ty β).nJ, lay.dX ≤ lay.off (·.nJ) β + cc →
      (lay.off (·.nJ) β + cc - lay.dX) * lay.dX + lay.dX ≤ NT)
    (hxa : CXb + r * lay.dX + lay.dX ≤ PB) (hta : FR + sr2lagOffT lay + NT ≤ PB)
    (h17m : ∀ cc < (lay.ty β).nJ, lay.dX ≤ lay.off (·.nJ) β + cc →
      17 ^ (lay.off (·.nJ) β + cc - lay.dX) ≤ X)
    (hdX' : 289 * lay.dX + 100 ≤ X) (hmX : lay.off (·.nJ) β + (lay.ty β).nJ ≤ X)
    (hmn : lay.off (·.nJ) β + (lay.ty β).nJ ≤ n) (hmS : lay.off (·.nJ) β + (lay.ty β).nJ ≤ S)
    (hdXS : lay.dX ≤ S) (hW : ((S + 64 * X + 400 : ℕ) : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν (sr2lakptKbBE lay kC)
      [nc, OUT, PB, CTX, β, r, LAY, LAY + (28 + 18 * β), lay.blkTy β]
      (sr2lakptKbN lay β a xv dv) (sr2lakptKbBTX Xc X lay.dX n (lay.ty β).nJ) := by
  have hq1 : a / 2 ^ (lay.US + lay.OS + lay.FS) % lay.labS ≤ X :=
    le_trans (Nat.mod_le _ _) (le_trans (Nat.div_le_self _ _) hXa)
  have hosb : a / 2 ^ lay.US / 2 ^ lay.off (·.oS) β % 2 ^ (lay.ty β).oS ≤ X :=
    le_trans (Nat.mod_le _ _) (le_trans (Nat.div_le_self _ _) (le_trans (Nat.div_le_self _ _) hXa))
  have hapb : a / 2 ^ (lay.US + lay.OS + lay.FS) % lay.labS / (2 ^ lay.RL * 17 ^ lay.SP) /
      2 ^ lay.off (·.ap) β % 2 ^ (lay.ty β).ap ≤ X :=
    le_trans (Nat.mod_le _ _) (le_trans (Nat.div_le_self _ _) (le_trans (Nat.div_le_self _ _) hq1))
  have hlsp : a / 2 ^ (lay.US + lay.OS + lay.FS) % lay.labS / 2 ^ lay.RL % 17 ^ lay.SP ≤ X :=
    le_trans (Nat.mod_le _ _) (le_trans (Nat.div_le_self _ _) hq1)
  have hp17 : 0 < 17 ^ (lay.ty β).nJ := by positivity
  have h17X : 17 ^ (lay.ty β).nJ ≤ X := le_trans (Nat.le_mul_of_pos_left _ (by omega)) hfin
  have hnJl : (lay.ty β).nJ < 17 ^ (lay.ty β).nJ := Nat.lt_pow_self (by norm_num)
  have Gfin := sr2lakptKbB_fin (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (nc := nc) (OUT := OUT)
    (CTX := CTX) (β := β) (r := r) (a := a) (LAY := LAY) (blk := LAY + (28 + 18 * β))
    (τ := lay.blkTy β) (E10 := 2 ^ (lay.US + lay.OS + lay.FS))
    (q11 := a / 2 ^ (lay.US + lay.OS + lay.FS)) (labS := lay.labS)
    (ls := a / 2 ^ (lay.US + lay.OS + lay.FS) % lay.labS) (p14 := 17 ^ lay.SP) (p15 := 2 ^ lay.RL)
    (lsp := a / 2 ^ (lay.US + lay.OS + lay.FS) % lay.labS / 2 ^ lay.RL % 17 ^ lay.SP)
    (osb := a / 2 ^ lay.US / 2 ^ lay.off (·.oS) β % 2 ^ (lay.ty β).oS)
    (apb := a / 2 ^ (lay.US + lay.OS + lay.FS) % lay.labS / (2 ^ lay.RL * 17 ^ lay.SP) /
      2 ^ lay.off (·.ap) β % 2 ^ (lay.ty β).ap)
    (nJ := (lay.ty β).nJ) (oJ := lay.off (·.nJ) β) (dX := lay.dX) (TB := FR + sr2lagOffT lay)
    (XB := CXb + r * lay.dX) (MT := MTa) (X := X) (Xc := Xc) (n := n) (NT := NT) (xv := xv) (dv := dv)
    rfl hτT hKX hXc hPS rfl hosb hapb hnJ hpap heap hfin hX hx hxl hd hdS hmt hma hNT hxa hta hlsp h17m
    hdX' hmX hmn hmS hdXS hW
  have Gmid := sr2lakptKbB_mid (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (nc := nc)
    (OUT := OUT) (CTX := CTX) (β := β) (r := r) (a := a) (LAY := LAY) (FR := FR) (kC := kC)
    (X := X) (Xc := Xc) (CXb := CXb) (MTa := MTa) hlay hβ hτT hLP hPS hC3 hCk hC7 hCP hkC hXa hlab hp14 hp15
    hpm hX hXc hpUS hpoS hpoS' hpoa hpap heUS heoS heoS' heoa heap hKX (le_trans hnJ hXc) hoJ hdX hrX hFR hOT hXB hMT hW _ _ _ Gfin
  have Ghead := sr2lakptKbB_head (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (nc := nc)
    (OUT := OUT) (CTX := CTX) (β := β) (r := r) (a := a) (LAY := LAY) (X := X) (Xc := Xc) hlay hLP hPS hCa
    (by omega) hXa hp10 hlab hp14 hp15 hX hXc hxe10 hxe15 hxe14 hW (LAY + (28 + 18 * β)) (lay.blkTy β) _ _ _ Gmid
  refine Ghead.mono ?_
  unfold sr2lakptKbBTX
  omega

end Val


section Bridge

variable {lay : Sr2lakLay} (φ : Sr2lakDig lay)

/-- The `CX` digits as numbers. -/
def sr2lakptKbB_xv (v a : ℕ) (i : ℕ) : ℕ :=
  if h : i < lay.dX then (sr2lagCX φ (sr2lagU φ v a) ⟨i, h⟩).val else 0

/-- The frame digits (the `T` matrix region). -/
def sr2lakptKbB_dv (j : ℕ) : ℕ := sr2lagD φ (sr2lagOffT lay + j)

/-- **The key is `sr2lakptKbN`**. -/
theorem sr2lakptKbB_keyB (v a β : ℕ) :
    sr2lagKeyB φ v a β = sr2lakptKbN lay β a (sr2lakptKbB_xv φ v a) (sr2lakptKbB_dv φ) := by
  unfold sr2lagKeyB sr2lakptKbN sr2lagEnc17 sr2lagLabS
  rw [sr2lakptKbM_OSblk, sr2lakptKbM_APblk, ← pow_add, ← pow_add]
  congr 1
  refine sum_congr rfl fun cc _ => ?_
  congr 1
  unfold sr2lagJ
  rw [sr2lakptKbM_Mval φ _ _ (sr2lakptKbB_xv φ v a)
    (fun d => a / 2 ^ (lay.US + lay.OS + lay.FS) % lay.labS / 2 ^ lay.RL % 17 ^ lay.SP / 17 ^ d % 17)
    (fun l h => by simp [sr2lakptKbB_xv, h]) (fun d => sr2lakptKbM_SPd _ _)]
  unfold sr2lakptKbJ sr2lakptKbB_dv
  simp only [add_assoc]

end Bridge


section Outer

variable {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ}

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
/-- **The key expression** `sr2lakptKbE` (env `[nc, OUT, PB, CTX, β]`): `0` at dense blocks, else
the value of the block body, which is the hypothesis `hB`. -/
theorem sr2lakptKbB_outer {lay : Sr2lakLay} {nc OUT CTX β l₁ l₂ nP LAY kC X Xc T y : ℕ}
    (hlay : Seg ν LAY (sr2lakqLay lay)) (hβ : β < lay.nB) (hτT : lay.blkTy β < lay.nTy)
    (hLP : LAY + (28 + 18 * lay.nB) ≤ PB) (hPS : PB ≤ S)
    (hC0 : ν CTX = l₁) (hC1 : ν (CTX + 1) = l₂) (hC2 : ν (CTX + 2) = LAY)
    (hC18 : ν (CTX + 18) = nP) (hCP : CTX + 19 ≤ PB) (hKXc : sr2lakptKbK lay ≤ Xc) (hXc : Xc ≤ X)
    (hl1 : l₁ ≤ X) (hl2 : l₂ ≤ X) (hnP : nP ≤ X) (hLX : LAY ≤ S) (hβX : β ≤ X)
    (hpr : l₁ * nP + l₂ ≤ X) (hlb : LAY + (28 + 18 * β) ≤ S) (hX : 1 ≤ X)
    (hW : ((S + 64 * X + 400 : ℕ) : ℤ) ≤ W)
    (hB : (¬ (lay.ty β).dense) → Sr2lnkrexG W S PB D ν (sr2lakptKbBE lay kC)
      [nc, OUT, PB, CTX, β, l₁ * nP + l₂, LAY, LAY + (28 + 18 * β), lay.blkTy β] y T) :
    Sr2lnkrexG W S PB D ν (sr2lakptKbE lay kC) [nc, OUT, PB, CTX, β]
      (if (lay.ty β).dense then 0 else y) (T + 1000 + 100 * Xc) := by
  have hKX := le_trans hKXc hXc
  have hWn : ∀ x : ℕ, x ≤ S + 64 * X + 400 → (x : ℤ) ≤ W := fun x hx =>
    le_trans (by exact_mod_cast hx) hW
  have rB0 : ν (LAY + (28 + 18 * β)) = (lay.blkTy β : ℤ) := by
    have := sr2lakqk_seg_blk hlay hβ (e := 0) (by norm_num)
    simpa [sr2lakqBlk] using this
  have rd : ∀ (env : List ℕ) (k o y : ℕ) (b : ℕ), k < env.length → env.getD k 0 = b →
      ν (b + o) = y → b + o < PB → y ≤ X →
      Sr2lnkrexG W S PB D ν (ld (add (v k) (c o))) env y 60 :=
    fun env k o y b hk hb hν hP hy =>
      sr2lakptKb_rd hk hb hν hP hPS (hWn S (by omega)) (hWn y (by omega))
  have vt : ∀ (env : List ℕ) (k y : ℕ), k < env.length → env.getD k 0 = y → y ≤ X →
      Sr2lnkrexG W S PB D ν (v k) env y 15 :=
    fun env k y hk hy hX' => Sr2lnkrexG.vat hk hy (hWn _ (by omega))
  have rdA : ∀ (env : List ℕ) (k o y : ℕ) (b : ℕ), k < env.length → env.getD k 0 = b →
      ν (b + o) = y → b + o < PB → y ≤ S →
      Sr2lnkrexG W S PB D ν (ld (add (v k) (c o))) env y 60 :=
    fun env k o y b hk hb hν hP hy =>
      sr2lakptKb_rd hk hb hν hP hPS (hWn S (by omega)) (hWn y (by omega))
  have vtA : ∀ (env : List ℕ) (k y : ℕ), k < env.length → env.getD k 0 = y → y ≤ S →
      Sr2lnkrexG W S PB D ν (v k) env y 15 :=
    fun env k y hk hy hX' => Sr2lnkrexG.vat hk hy (hWn _ (by omega))
  have hnT : lay.nTy ≤ Xc := by unfold sr2lakptKbK at hKXc; omega
  set e5 : List ℕ := [nc, OUT, PB, CTX, β] with he5
  have Gl1 := Sr2lnkrexG.ldv (x := CTX) (Sr2lnkrexG.vat (W := W) (S := S) (PB := PB) (D := D) (ν := ν)
    (env := e5) (k := 3) (y := CTX) (by simp [he5]) (by simp [he5]) (hWn _ (by omega)))
    (by omega) (Or.inl (by omega)) hC0 (hWn _ (by omega))
  have G5 := Sr2lnkrexG.add (Sr2lnkrexG.mul Gl1 (rd e5 3 18 nP CTX (by simp [he5]) (by simp [he5])
    hC18 (by omega) hnP) (hWn _ (by omega))) (rd e5 3 1 l₂ CTX (by simp [he5]) (by simp [he5]) hC1
    (by omega) hl2) (hWn _ (by omega))
  set e6 := e5 ++ [l₁ * nP + l₂] with he6
  have G6 := rdA e6 3 2 LAY CTX (by simp [he6, he5]) (by simp [he6, he5]) hC2 (by omega) hLX
  set e7 := e6 ++ [LAY] with he7
  have G7 := Sr2lnkrexG.add (vtA e7 6 LAY (by simp [he7, he6, he5]) (by simp [he7, he6, he5]) hLX)
    (Sr2lnkrexG.add (Sr2lnkrexG.c (n := 28) (hWn _ (by omega)))
      (Sr2lnkrexG.mul (Sr2lnkrexG.c (n := 18) (hWn _ (by omega)))
        (vt e7 4 β (by simp [he7, he6, he5]) (by simp [he7, he6, he5]) hβX) (hWn _ (by omega)))
      (hWn _ (by omega))) (hWn _ (by omega))
  set e8 := e7 ++ [LAY + (28 + 18 * β)] with he8
  have G8 := Sr2lnkrexG.ldv (x := LAY + (28 + 18 * β))
    (vtA e8 7 (LAY + (28 + 18 * β)) (by simp [he8, he7, he6, he5]) (by simp [he8, he7, he6, he5]) hlb)
    (by omega) (Or.inl (by omega)) rB0 (hWn _ (by omega))
  set e9 := e8 ++ [lay.blkTy β] with he9
  have hDn : ∀ τ : Sr2lakTy, sr2lakptKbDn τ ≤ τ.oS + τ.ap + τ.nJ + 1 := fun τ => by
    unfold sr2lakptKbDn; split_ifs <;> omega
  have Gt := sr2lakptKbB_tab (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (β := β) hτT hKX hW
    sr2lakptKbDn hDn e9 (by simp [he9, he8, he7, he6, he5]) (by simp [he9, he8, he7, he6, he5])
  have Geq := Sr2lnkrexG.eq (p := c 0) (q := sr2lakptKbBE lay kC) (vp := 0) (tp := 10)
    Gt (Sr2lnkrexG.c (n := 1) (hWn _ (by omega)) (env := e9))
    (fun _ => Sr2lnkrexG.c (n := 0) (hWn _ (by omega)))
    (fun hne => hB (fun hd => hne (by unfold sr2lakptKbDn; rw [if_pos hd])))
  have hv : (if sr2lakptKbDn (lay.ty β) = 1 then 0 else y) = (if (lay.ty β).dense then 0 else y) := by
    unfold sr2lakptKbDn
    by_cases hd : (lay.ty β).dense <;> simp [hd]
  rw [hv] at Geq
  have G := Sr2lnkrexG.lett G5 (Sr2lnkrexG.lett G6 (Sr2lnkrexG.lett G7 (Sr2lnkrexG.lett G8 Geq)))
  refine G.mono ?_
  omega

end Outer


section Cap

/-- Per-block constants of the key expression. -/
def sr2lakptKbQ (lay : Sr2lakLay) (β : ℕ) : ℕ :=
  2 ^ lay.off (·.oS) β + 2 ^ (lay.ty β).oS + 2 ^ lay.off (·.ap) β + 2 ^ (lay.ty β).ap +
    (lay.ty β).nJ + lay.off (·.nJ) β + 17 ^ (lay.off (·.nJ) β + (lay.ty β).nJ) +
    2 ^ (lay.ty β).oS * 2 ^ (lay.ty β).ap * 17 ^ (lay.ty β).nJ

/-- **The constant bounding every number of the key expression** (it must be at most `space`). -/
def sr2lakptKbCap (lay : Sr2lakLay) : ℕ :=
  (∑ β ∈ range lay.nB, sr2lakptKbQ lay β) + 2 ^ (lay.US + lay.OS + lay.FS) + 2 ^ lay.US +
    lay.labS + 17 ^ lay.SP + 2 ^ lay.RL * 17 ^ lay.SP + 2 ^ lay.RL + 289 * lay.dX + 100 +
    sr2lagOffT lay + lay.SP * lay.dX + sr2lakptKbK lay + 1 + lay.dX

/-- **The time constant of the key expression**: every `pow2` exponent, loop count and table length
(layout-only, polylogarithmic; the value bound is `sr2lakptKbCap`). -/
def sr2lakptKbCapT (lay : Sr2lakLay) : ℕ :=
  (lay.US + lay.OS + lay.FS) + lay.AP + lay.RL + lay.SP + lay.JT + lay.nB + 289 * lay.dX + 100 + sr2lakptKbK lay + 1 + lay.dX

theorem sr2lakptKbQ_le (lay : Sr2lakLay) {β : ℕ} (hβ : β < lay.nB) :
    sr2lakptKbQ lay β ≤ sr2lakptKbCap lay := by
  have := single_le_sum (f := sr2lakptKbQ lay) (fun _ _ => Nat.zero_le _) (mem_range.2 hβ)
  have h1 : 0 < 2 ^ (lay.US + lay.OS + lay.FS) := by positivity
  have h2 : 0 < 2 ^ lay.US := by positivity
  have h3 : 0 < 17 ^ lay.SP := by positivity
  have h4 : 0 < 2 ^ lay.RL * 17 ^ lay.SP := by positivity
  have h5 : 0 < 2 ^ lay.RL := by positivity
  unfold sr2lakptKbCap; omega

theorem sr2lakptKbB_finb (osb apb oS ap nJ : ℕ) (h1 : osb < 2 ^ oS) (h2 : apb < 2 ^ ap) :
    (osb * 2 ^ ap + apb + 1) * 17 ^ nJ ≤ 2 ^ oS * 2 ^ ap * 17 ^ nJ := by
  apply Nat.mul_le_mul_right
  have : (osb + 1) * 2 ^ ap ≤ 2 ^ oS * 2 ^ ap := Nat.mul_le_mul_right _ h1
  nlinarith

end Cap


section FVal

variable {W : ℤ} {S PB D : ℕ} {ν : ℕ → ℤ}

/-- Digits are below the radix. -/
theorem sr2lakptKbB_D_lt {lay : Sr2lakLay} (φ : Sr2lakDig lay) (i : ℕ) :
    sr2lagD φ i < sr2lagRad lay := by
  unfold sr2lagD
  split_ifs with h
  · exact (φ ⟨i, h⟩).isLt
  · unfold sr2lagRad; have := Nat.factorial_pos lay.nmax; omega

/-- The time of the fill expression. -/
def sr2lakptKbETX (lay : Sr2lakLay) (Xc B : ℕ) : ℕ :=
  sr2lakptKbBTX Xc B lay.dX Xc Xc + 1000 + 100 * Xc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
/-- **The value of the KB expression** at the point `(l₁, l₂)` and block `β`. -/
theorem sr2lakptKbF_val {lay : Sr2lakLay} (φ : Sr2lakDig lay)
    {nc OUT CTX β l₁ l₂ n₁ n₂ nP LAY FR MT kC CXP R B Xc : ℕ}
    (hlay : Seg ν LAY (sr2lakqLay lay)) (hβ : β < lay.nB)
    (hty : ∀ β < lay.nB, lay.blkTy β < lay.nTy)
    (hLP : LAY + (28 + 18 * lay.nB) ≤ PB) (hPS : PB ≤ S)
    (hC0 : ν CTX = l₁) (hC1 : ν (CTX + 1) = l₂) (hC2 : ν (CTX + 2) = LAY) (hC3 : ν (CTX + 3) = FR)
    (hC7 : ν (CTX + 7) = MT) (hC18 : ν (CTX + 18) = nP) (hCk : ν (CTX + kC) = CXP)
    (hCP : CTX + 40 ≤ PB) (hkC : kC < 40) (hl1 : l₁ < n₁) (hl2 : l₂ < n₂) (hn2 : n₂ = nP)
    (hnn : n₁ * n₂ ≤ S)
    (hfr : ∀ i < sr2lagND lay, ν (FR + i) = (sr2lagD φ i : ℤ))
    (hmt : ∀ i < R, ν (MT + i) = ((i % 17 : ℕ) : ℤ))
    (hcx : ∀ v < n₁, ∀ a < n₂, ∀ i (h : i < lay.dX),
      ν (CXP + (v * n₂ + a) * lay.dX + i) = ((sr2lagCX φ (sr2lagU φ v a) ⟨i, h⟩).val : ℤ))
    (hFRP : FR + sr2lagND lay ≤ PB) (hMTP : MT + R ≤ PB) (hR : sr2lagRad lay ≤ R)
    (hCXP : CXP + n₁ * n₂ * lay.dX ≤ PB) (hJT : lay.JT ≤ lay.dX + lay.SP)
    (hCap : sr2lakptKbCap lay ≤ B) (hCapT : sr2lakptKbCapT lay ≤ Xc) (hXc : Xc ≤ B)
    (hBn : n₁ * n₂ ≤ B) (hBS : B ≤ S)
    (hND : sr2lagND lay + lay.nB ≤ B)
    (hW : ((S + 64 * B + 400 : ℕ) : ℤ) ≤ W) :
    Sr2lnkrexG W S PB D ν (sr2lakptKbE lay kC) [nc, OUT, PB, CTX, β]
      (sr2lakptK lay φ l₁ l₂ β) (sr2lakptKbETX lay Xc B) := by
  subst hn2
  have hτT := hty β hβ
  have hQ := sr2lakptKbQ_le lay hβ
  have hAr : lay.off (·.nJ) β + (lay.ty β).nJ ≤ lay.JT := by
    have e1 := sr2lakpt_off_succ lay (·.nJ) β
    have e2 := sr2lakpt_off_mono lay (·.nJ) (show β + 1 ≤ lay.nB by omega)
    unfold Sr2lakLay.JT Sr2lakLay.tot; omega
  have hAo : lay.off (·.oS) β + (lay.ty β).oS ≤ lay.OS := by
    have e1 := sr2lakpt_off_succ lay (·.oS) β
    have e2 := sr2lakpt_off_mono lay (·.oS) (show β + 1 ≤ lay.nB by omega)
    unfold Sr2lakLay.OS Sr2lakLay.tot; omega
  have hAp : lay.off (·.ap) β + (lay.ty β).ap ≤ lay.AP := by
    have e1 := sr2lakpt_off_succ lay (·.ap) β
    have e2 := sr2lakpt_off_mono lay (·.ap) (show β + 1 ≤ lay.nB by omega)
    unfold Sr2lakLay.AP Sr2lakLay.tot; omega
  have hCT : sr2lakptKbCapT lay = (lay.US + lay.OS + lay.FS) + lay.AP + lay.RL + lay.SP + lay.JT + lay.nB + 289 * lay.dX + 100 +
      sr2lakptKbK lay + 1 + lay.dX := rfl
  have hn2p : n₂ * 1 ≤ n₁ * n₂ := by nlinarith
  have hn1p : n₁ ≤ n₁ * n₂ := by nlinarith
  have hr : l₁ * n₂ + l₂ < n₁ * n₂ := by nlinarith
  have hrdX : (l₁ * n₂ + l₂ + 1) * lay.dX ≤ n₁ * n₂ * lay.dX := Nat.mul_le_mul_right _ hr
  have hrdX2 : (l₁ * n₂ + l₂) * lay.dX + lay.dX ≤ n₁ * n₂ * lay.dX := by
    have := hrdX; rw [Nat.add_mul, one_mul] at this; exact this
  have hNDe : sr2lagOffT lay + lay.SP * lay.dX ≤ sr2lagND lay := by
    unfold sr2lagND sr2lagOffOF sr2lagOffFF; omega
  have hp1 : 0 < 2 ^ (lay.US + lay.OS + lay.FS) := by positivity
  have hp2 : 0 < 2 ^ lay.US := by positivity
  have hp3 : 0 < 17 ^ lay.SP := by positivity
  have hp4 : 0 < 2 ^ lay.RL * 17 ^ lay.SP := by positivity
  have hp5 : 0 < 2 ^ lay.RL := by positivity
  have hp6 : 0 < 2 ^ lay.off (·.oS) β := by positivity
  have hp7 : 0 < 2 ^ (lay.ty β).oS := by positivity
  have hp8 : 0 < 2 ^ lay.off (·.ap) β := by positivity
  have hp9 : 0 < 2 ^ (lay.ty β).ap := by positivity
  have hp10 : 0 < 17 ^ (lay.off (·.nJ) β + (lay.ty β).nJ) := by positivity
  have hp11 : 0 < 2 ^ (lay.ty β).oS * 2 ^ (lay.ty β).ap * 17 ^ (lay.ty β).nJ := by positivity
  have hCap' : sr2lakptKbCap lay = sr2lakptKbCap lay := rfl
  have hQd : sr2lakptKbQ lay β = 2 ^ lay.off (·.oS) β + 2 ^ (lay.ty β).oS + 2 ^ lay.off (·.ap) β +
      2 ^ (lay.ty β).ap + (lay.ty β).nJ + lay.off (·.nJ) β +
      17 ^ (lay.off (·.nJ) β + (lay.ty β).nJ) +
      2 ^ (lay.ty β).oS * 2 ^ (lay.ty β).ap * 17 ^ (lay.ty β).nJ := rfl
  have hCd : sr2lakptKbCap lay = (∑ β ∈ range lay.nB, sr2lakptKbQ lay β) +
      2 ^ (lay.US + lay.OS + lay.FS) + 2 ^ lay.US + lay.labS + 17 ^ lay.SP +
      2 ^ lay.RL * 17 ^ lay.SP + 2 ^ lay.RL + 289 * lay.dX + 100 + sr2lagOffT lay +
      lay.SP * lay.dX + sr2lakptKbK lay + 1 + lay.dX := rfl
  have hfin := sr2lakptKbB_finb
    (l₂ / 2 ^ lay.US / 2 ^ lay.off (·.oS) β % 2 ^ (lay.ty β).oS)
    (l₂ / 2 ^ (lay.US + lay.OS + lay.FS) % lay.labS / (2 ^ lay.RL * 17 ^ lay.SP) /
      2 ^ lay.off (·.ap) β % 2 ^ (lay.ty β).ap) (lay.ty β).oS (lay.ty β).ap (lay.ty β).nJ
    (Nat.mod_lt _ hp7) (Nat.mod_lt _ hp9)
  have hfin' := le_trans hfin (le_trans (by omega : 2 ^ (lay.ty β).oS * 2 ^ (lay.ty β).ap *
    17 ^ (lay.ty β).nJ ≤ sr2lakptKbCap lay) hCap)
  have hdv : ∀ j, sr2lakptKbB_dv φ j < sr2lagRad lay := fun j => sr2lakptKbB_D_lt φ _
  have hl2S : l₂ ≤ B := by omega
  have hB := sr2lakptKbB_val (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (nc := nc) (OUT := OUT)
    (CTX := CTX) (β := β) (r := l₁ * n₂ + l₂) (a := l₂) (LAY := LAY) (FR := FR) (kC := kC) (X := B) (Xc := Xc)
    (CXb := CXP) (MTa := MT) (n := Xc) (NT := lay.SP * lay.dX)
    (xv := sr2lakptKbB_xv φ l₁ l₂) (dv := sr2lakptKbB_dv φ)
    hlay hβ hτT hLP hPS hC1 hC3 hCk hC7 (by omega) (by omega) hl2S (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hfin'
    (fun i hi => by rw [hcx l₁ hl1 l₂ hl2 i hi]; simp [sr2lakptKbB_xv, hi])
    (fun i hi => by unfold sr2lakptKbB_xv; rw [dif_pos hi]; exact ZMod.val_lt _)
    (fun j hj => by
      have := hfr (sr2lagOffT lay + j) (by omega)
      rw [show FR + sr2lagOffT lay + j = FR + (sr2lagOffT lay + j) by omega]; exact this)
    (fun j hj => by have := hdv j; omega)
    (fun j hj => by
      have h1 := hdv j
      exact hmt (sr2lakptKbB_dv φ j) (by omega))
    (fun j hj => by have := hdv j; omega)
    (fun cc hcc hge => by
      have h1 : lay.off (·.nJ) β + cc - lay.dX < lay.SP := by omega
      have := Nat.mul_le_mul_right lay.dX (show lay.off (·.nJ) β + cc - lay.dX + 1 ≤ lay.SP by omega)
      rw [Nat.add_mul, one_mul] at this; exact this)
    (by omega) (by omega)
    (fun cc hcc hge => by
      have : 17 ^ (lay.off (·.nJ) β + cc - lay.dX) ≤ 17 ^ (lay.off (·.nJ) β + (lay.ty β).nJ) :=
        Nat.pow_le_pow_right (by norm_num) (by omega)
      omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) hW
  have hO := sr2lakptKbB_outer (W := W) (S := S) (PB := PB) (D := D) (ν := ν) (nc := nc) (OUT := OUT)
    (CTX := CTX) (β := β) (l₁ := l₁) (l₂ := l₂) (nP := n₂) (LAY := LAY) (kC := kC) (X := B) (Xc := Xc)
    (T := sr2lakptKbBTX Xc B lay.dX Xc (lay.ty β).nJ) (y := sr2lakptKbN lay β l₂
      (sr2lakptKbB_xv φ l₁ l₂) (sr2lakptKbB_dv φ))
    hlay hβ hτT hLP hPS hC0 hC1 hC2 hC18 (by omega) (by omega) hXc (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) hW (fun _ => hB)
  have hK : sr2lakptK lay φ l₁ l₂ β = if (lay.ty β).dense then 0 else
      sr2lakptKbN lay β l₂ (sr2lakptKbB_xv φ l₁ l₂) (sr2lakptKbB_dv φ) := by
    unfold sr2lakptK; rw [sr2lakptKbB_keyB]
  rw [hK]
  refine hO.mono ?_
  unfold sr2lakptKbETX sr2lakptKbBTX
  have hnJS : (lay.ty β).nJ ≤ Xc := by omega
  have := Nat.mul_le_mul_right (sr2lakptKbTc B lay.dX Xc + 50) hnJS
  omega

end FVal


set_option maxHeartbeats 8000000 in
/-- **The `KB` fill**: `TAB[(l₁·n₂ + l₂)·nB + β] = sr2lakptK lay φ l₁ l₂ β`. -/
theorem sr2lakptKb_fill {lay : Sr2lakLay} (φ : Sr2lakDig lay) {lim : Limits} {P : Program}
    {p iX iE iDiv iPow iLog d : ℕ}
    (hp : P[p]? = some (sr2lkrf2Body iX)) (hX : P[iX]? = some (sr2lakrfxBody iE))
    {kC : ℕ}
    (hE : P[iE]? = some (sr2lnkrexBody 5 2 iDiv iPow iLog (sr2lakptKbE lay kC)))
    (hdiv : P[iDiv]? = some srDivNatBody) (hpow : P[iPow]? = some paPow2Body)
    (hlog : P[iLog]? = some srLog2Body)
    {μ : ℕ → ℤ} {n1 n2 TAB PB CTX LAY FR MT CXP R B Xc : ℕ}
    (hC2 : μ (CTX + 2) = (LAY : ℤ)) (hC3 : μ (CTX + 3) = (FR : ℤ)) (hC7 : μ (CTX + 7) = (MT : ℤ))
    (hC18 : μ (CTX + 18) = (n2 : ℤ)) (hCk : μ (CTX + kC) = (CXP : ℤ))
    (hlay : Seg μ LAY (sr2lakqLay lay))
    (hfr : ∀ i < sr2lagND lay, μ (FR + i) = (sr2lagD φ i : ℤ))
    (hmt : ∀ i < R, μ (MT + i) = ((i % 17 : ℕ) : ℤ))
    (hcx : ∀ v < n1, ∀ a < n2, ∀ i (h : i < lay.dX),
      μ (CXP + (v * n2 + a) * lay.dX + i) = ((sr2lagCX φ (sr2lagU φ v a) ⟨i, h⟩).val : ℤ))
    (hty : ∀ β < lay.nB, lay.blkTy β < lay.nTy)
    (hout : ∀ a, (CTX + 2 ≤ a ∧ a < CTX + 40) ∨ (LAY ≤ a ∧ a < LAY + (28 + 18 * lay.nB)) ∨
      (FR ≤ a ∧ a < FR + sr2lagND lay) ∨ (MT ≤ a ∧ a < MT + R) ∨
      (CXP ≤ a ∧ a < CXP + n1 * n2 * lay.dX) → Sr2lakptPfOut CTX TAB (n1 * n2 * lay.nB) PB a)
    (hCT : CTX + 2 ≤ TAB ∨ TAB + n1 * n2 * lay.nB ≤ CTX) (hCS2 : CTX + 40 ≤ PB)
    (hTP : TAB + n1 * n2 * lay.nB ≤ PB) (hLP : LAY + (28 + 18 * lay.nB) ≤ PB)
    (hFP : FR + sr2lagND lay ≤ PB) (hMP : MT + R ≤ PB) (hCX : CXP + n1 * n2 * lay.dX ≤ PB)
    (hkC : kC < 40) (hkC2 : 2 ≤ kC) (hR : sr2lagRad lay ≤ R) (hJT : lay.JT ≤ lay.dX + lay.SP)
    (hsp : PB + 60 ≤ lim.space) (hnn : n1 * n2 ≤ lim.space)
    (hCap : sr2lakptKbCap lay ≤ B) (hCapT : sr2lakptKbCapT lay ≤ Xc) (hXc : Xc ≤ B)
    (hBn : n1 * n2 ≤ B) (hBS : B ≤ lim.space)
    (hND : sr2lagND lay + lay.nB ≤ B)
    (hW : ((lim.space + 64 * B + 400 : ℕ) : ℤ) ≤ lim.word) (hd : d + 2 < lim.depth) :
    Meets lim P p d [(n1 : ℤ), (n2 : ℤ), (lay.nB : ℤ), (TAB : ℤ), (PB : ℤ), (CTX : ℤ)] μ
      (sr2lkrf2T n1 n2 lay.nB (sr2lakptKbETX lay Xc B)) fun res μ' => res = 0 ∧
      (∀ l₁ < n1, ∀ l₂ < n2, ∀ β < lay.nB,
        μ' (TAB + (l₁ * n2 + l₂) * lay.nB + β) = (sr2lakptK lay φ l₁ l₂ β : ℤ)) ∧
      ∀ a, Sr2lakptPfOut CTX TAB (n1 * n2 * lay.nB) PB a → μ' a = μ a := by
  have hsw : (lim.space : ℤ) ≤ lim.word :=
    le_trans (by exact_mod_cast (show lim.space ≤ lim.space + 64 * B + 400 by omega)) hW
  exact sr2lakptPf_meets (μ := μ) (D := 60) (f := fun l₁ l₂ β => sr2lakptK lay φ l₁ l₂ β)
    hp hX hE hdiv hpow hlog hCT (by omega) hTP (sr2lakptKb_dep lay kC) hsp hnn hsw hd
    fun l₁ hl₁ l₂ hl₂ β hβ ν hag hν0 hν1 => by
      have hS : ∀ a, (CTX + 2 ≤ a ∧ a < CTX + 40) ∨ (LAY ≤ a ∧ a < LAY + (28 + 18 * lay.nB)) ∨
          (FR ≤ a ∧ a < FR + sr2lagND lay) ∨ (MT ≤ a ∧ a < MT + R) ∨
          (CXP ≤ a ∧ a < CXP + n1 * n2 * lay.dX) → ν a = μ a :=
        fun a ha => hag a (hout a ha)
      have hlay' : Seg ν LAY (sr2lakqLay lay) := by
        intro i hi
        rw [hS (LAY + i) (Or.inr (Or.inl ⟨by omega, by
          have := sr2lakqk_lay_len lay; omega⟩))]
        exact hlay i hi
      refine sr2lakptKbF_val φ (ν := ν) (nc := lay.nB) (OUT := TAB + (l₁ * n2 + l₂) * lay.nB)
        (l₁ := l₁) (l₂ := l₂) (n₁ := n1) (n₂ := n2) (nP := n2) hlay' hβ hty (by omega) (by omega)
        hν0 hν1 (by rw [hS (CTX + 2) (Or.inl ⟨by omega, by omega⟩), hC2])
        (by rw [hS (CTX + 3) (Or.inl ⟨by omega, by omega⟩), hC3])
        (by rw [hS (CTX + 7) (Or.inl ⟨by omega, by omega⟩), hC7])
        (by rw [hS (CTX + 18) (Or.inl ⟨by omega, by omega⟩), hC18])
        (by rw [hS (CTX + kC) (Or.inl ⟨by omega, by omega⟩), hCk]) hCS2 hkC hl₁ hl₂ rfl hnn
        (fun i hi => by
          rw [hS (FR + i) (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))]; exact hfr i hi)
        (fun i hi => by
          rw [hS (MT + i) (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))))]; exact hmt i hi)
        (fun v hv a ha i hi => by
          have hlt : (v * n2 + a) * lay.dX + i < n1 * n2 * lay.dX := by
            have h1 : v * n2 + a < n1 * n2 := by nlinarith
            have h2 : (v * n2 + a + 1) * lay.dX ≤ n1 * n2 * lay.dX := Nat.mul_le_mul_right _ h1
            rw [Nat.add_mul, one_mul] at h2; omega
          rw [hS (CXP + (v * n2 + a) * lay.dX + i)
            (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))))]
          exact hcx v hv a ha i hi)
        hFP hMP hR hCX hJT hCap hCapT hXc hBn hBS hND hW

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
# W16(a) affine kind RAM, point data: the local frame key and the omitted frame address
(`ModSr2LayAffineKindRamFrPtsPtKp`)

Prefix `sr2lakptPKp`. Numeric forms: `TPblk lt β = lt / 2^RT / 2^{off tp β} % 2^tp`,
`Kap ls lt β = APblk·2^tp + TPblk`, `Kap < 2^(ap+tp)`, and the omitted frame address bound
`OFix β κ + 1 + q < ND` (`q < nO`, `κ < 2^(ap+tp)`).
-/

namespace APSPResearch.Modular.SharedRows

open Finset

section Kp

variable {lay : Sr2lakLay}

theorem sr2lakptPKp_TPblk (lt β : ℕ) :
    sr2lagTPblk lay lt β = lt / 2 ^ lay.RT / 2 ^ lay.off (·.tp) β % 2 ^ (lay.ty β).tp := by
  rw [sr2lgpi_TPblk_eq, ← sr2lakptKbM_bits]
  rfl

theorem sr2lakptPKp_TPblk_lt (lt β : ℕ) : sr2lagTPblk lay lt β < 2 ^ (lay.ty β).tp := by
  rw [sr2lakptPKp_TPblk]; exact Nat.mod_lt _ (by positivity)

theorem sr2lakptPKp_APblk_lt (ls β : ℕ) : sr2lagAPblk lay ls β < 2 ^ (lay.ty β).ap := by
  rw [sr2lakptKbM_APblk]; exact Nat.mod_lt _ (by positivity)


theorem sr2lakptPKp_Kap_lt (ls lt β : ℕ) :
    sr2lagKap (lay := lay) ls lt β < 2 ^ ((lay.ty β).ap + (lay.ty β).tp) := by
  unfold sr2lagKap
  have h1 := sr2lakptPKp_APblk_lt (lay := lay) ls β
  have h2 := sr2lakptPKp_TPblk_lt (lay := lay) lt β
  rw [pow_add]
  calc _ < (sr2lagAPblk lay ls β + 1) * 2 ^ (lay.ty β).tp := by
        rw [Nat.add_mul, one_mul]; omega
    _ ≤ 2 ^ (lay.ty β).ap * 2 ^ (lay.ty β).tp := Nat.mul_le_mul_right _ h1

theorem sr2lakptPKp_OFoff_succ (β : ℕ) :
    sr2lagOFoff lay (β + 1) = sr2lagOFoff lay β +
      2 ^ ((lay.ty β).ap + (lay.ty β).tp) * sr2lagOW lay β := by
  unfold sr2lagOFoff
  rw [sum_range_succ]

theorem sr2lakptPKp_OFoff_mono {a b : ℕ} (h : a ≤ b) : sr2lagOFoff lay a ≤ sr2lagOFoff lay b := by
  unfold sr2lagOFoff
  exact sum_le_sum_of_subset (range_subset_range.2 h)

/-- The omitted frame address and its orientation digits are inside the digit vector. -/
theorem sr2lakptPKp_ofix {β κ q : ℕ} (hβ : β < lay.nB) (hκ : κ < 2 ^ ((lay.ty β).ap + (lay.ty β).tp))
    (hq : q < (lay.ty β).nO) : sr2lagOFix lay β κ + 1 + q < sr2lagND lay := by
  have h1 := sr2lakptPKp_OFoff_succ (lay := lay) β
  have h2 := sr2lakptPKp_OFoff_mono (lay := lay) (show β + 1 ≤ lay.nB by omega)
  have h3 : sr2lagOW lay β = 1 + (lay.ty β).nO := rfl
  have h4 : (κ + 1) * sr2lagOW lay β ≤ 2 ^ ((lay.ty β).ap + (lay.ty β).tp) * sr2lagOW lay β :=
    Nat.mul_le_mul_right _ hκ
  rw [Nat.add_mul, one_mul] at h4
  unfold sr2lagOFix sr2lagND
  omega

end Kp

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
# Dense wTups: the forbidden and padding widths (`ModSr2LayVisKindDenseRamTuD3`)

Prefix `sr2lvkdtuD`. For the dense geometry `G = sr2lvkdGeoOf L W N es`, at `xs` in the domain:
* `sr2lvkdtuD_ffo`: `2^(FF + FO) ≤ N^(B − w − k)` (`room : B ≥ w + k + f + o`);
* `sr2lvkdtuD_mm`: `2^((NF − FF) + (NO − FO)) ≤ N^R`.
-/

namespace APSPResearch.Modular.SharedRows

open Finset

section Geo

variable {S : Sr2NodeSpec} {L : Sr2LaySpec} (hL : Sr2LaySpecOK S L) {W : Fin L.nb → Sr2VisWord}
  (hW : ∀ j, Sr2VisCoreOK sr2LSlack sr2LBillCap (L.blk j) (W j)) {N : ℕ} {es : List ℕ}
  (hdom : S.dom (sr2lvkdXs N es))
include hL hW hdom

theorem sr2lvkdtuD_Bwk_eq :
    (S.st (sr2lvkdXs N es)).B - S.w (sr2lvkdXs N es) - L.k (sr2lvkdXs N es) =
      L.mix (sr2lvkdXs N es) (fun j => (L.blk j).s.B - (L.blk j).w - (W j).k) := by
  rw [hL.st _ hdom, hL.w _ hdom, sr2lvkdecx_k_eq hL hW hdom]
  unfold Sr2LaySpec.st Sr2LaySpec.mix
  simp only [mul_sub, sum_sub_distrib]

theorem sr2lvkdtuD_Bwk_nonneg :
    0 ≤ (S.st (sr2lvkdXs N es)).B - S.w (sr2lvkdXs N es) - L.k (sr2lvkdXs N es) := by
  rw [sr2lvkdtuD_Bwk_eq hL hW hdom]
  refine sr2lvkdecx_mix_nonneg hL hdom fun j => ?_
  have := (hW j).room; have := (hW j).f_pos; have := sr2LSlack_pos
  have ho : 0 ≤ (W j).o := by
    rcases (hW j).o_pos with h | h
    · rw [h]
    · linarith
  have hk := (hW j).key
  linarith

theorem sr2lvkdtuD_ffo_q :
    (((sr2lvkdGeoOf L W N es).FF + (sr2lvkdGeoOf L W N es).FO : ℕ) : ℚ) ≤
      ((S.st (sr2lvkdXs N es)).B - S.w (sr2lvkdXs N es) - L.k (sr2lvkdXs N es)) *
        Nat.log2 N := by
  have hsum : (((sr2lvkdGeoOf L W N es).FF + (sr2lvkdGeoOf L W N es).FO : ℕ) : ℚ) ≤
      ∑ j, L.lam (sr2lvkdXs N es) j * ((L.blk j).s.B - (L.blk j).w - (W j).k) *
        (Nat.log2 N : ℚ) := by
    unfold Sr2lvkdGeo.FF Sr2lvkdGeo.FO
    rw [Nat.cast_add, Nat.cast_sum, Nat.cast_sum, ← Finset.sum_add_distrib]
    refine sum_le_sum fun j _ => ?_
    have hl := hL.lam_nonneg _ hdom j
    have hf := (hW j).f_pos
    have ho : 0 ≤ (W j).o := by
      rcases (hW j).o_pos with h | h
      · rw [h]
      · have := sr2LSlack_pos; linarith
    have hr := (hW j).room
    have hkey := (hW j).key
    have hσ := sr2LSlack_pos
    have hfo : (W j).f + (W j).o ≤ (L.blk j).s.B - (L.blk j).w - (W j).k := by linarith
    have a1 := sr2lvkdecs_fl (Nat.log2 N) hl (show 0 ≤ (W j).f by linarith)
    have a2 := sr2lvkdecs_fl (Nat.log2 N) hl ho
    have hn : (0 : ℚ) ≤ Nat.log2 N := Nat.cast_nonneg _
    simp only [sr2lvkdGeoOf]
    calc _ ≤ L.lam (sr2lvkdXs N es) j * (W j).f * (Nat.log2 N : ℚ) +
          L.lam (sr2lvkdXs N es) j * (W j).o * (Nat.log2 N : ℚ) := add_le_add a1 a2
      _ = L.lam (sr2lvkdXs N es) j * ((W j).f + (W j).o) * (Nat.log2 N : ℚ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfo hl) hn
  refine hsum.trans (le_of_eq ?_)
  rw [sr2lvkdtuD_Bwk_eq hL hW hdom]
  unfold Sr2LaySpec.mix
  rw [Finset.sum_mul]

theorem sr2lvkdtuD_ffo (hN : 1 ≤ N) :
    ((2 ^ ((sr2lvkdGeoOf L W N es).FF + (sr2lvkdGeoOf L W N es).FO) : ℕ) : ℝ) ≤
      (N : ℝ) ^ (((S.st (sr2lvkdXs N es)).B - S.w (sr2lvkdXs N es) - L.k (sr2lvkdXs N es) : ℚ) : ℝ) := by
  have h := sr2lvkdtuD_ffo_q hL hW hdom
  have h0 := sr2lvkdtuD_Bwk_nonneg hL hW hdom
  have e : ((2 ^ ((sr2lvkdGeoOf L W N es).FF + (sr2lvkdGeoOf L W N es).FO) : ℕ) : ℝ) =
      (2 : ℝ) ^ ((sr2lvkdGeoOf L W N es).FF + (sr2lvkdGeoOf L W N es).FO) := by push_cast; rfl
  rw [e]
  refine sr2lvkdecs_two_pow hN (by exact_mod_cast h0) ?_
  have := Rat.cast_le (K := ℝ) |>.2 h
  push_cast at this ⊢
  linarith

/-- The padding exponent: `(NF − FF) + (NO − FO) ≤ R log₂ N`. -/
theorem sr2lvkdtuD_mm_q :
    ((((sr2lvkdGeoOf L W N es).NF - (sr2lvkdGeoOf L W N es).FF) +
      ((sr2lvkdGeoOf L W N es).NO - (sr2lvkdGeoOf L W N es).FO) : ℕ) : ℚ) ≤
      (S.st (sr2lvkdXs N es)).R * Nat.log2 N := by
  have eF : (sr2lvkdGeoOf L W N es).NF - (sr2lvkdGeoOf L W N es).FF =
      ∑ j, (sr2lvkdGeoOf L W N es).mF j := by
    unfold Sr2lvkdGeo.NF Sr2lvkdGeo.FF Sr2lvkdGeo.wF
    rw [Finset.sum_add_distrib]; omega
  have eO : (sr2lvkdGeoOf L W N es).NO - (sr2lvkdGeoOf L W N es).FO =
      ∑ j, (sr2lvkdGeoOf L W N es).mO j := by
    unfold Sr2lvkdGeo.NO Sr2lvkdGeo.FO Sr2lvkdGeo.wO
    rw [Finset.sum_add_distrib]; omega
  rw [eF, eO, Nat.cast_add, Nat.cast_sum, Nat.cast_sum, ← Finset.sum_add_distrib,
    hL.st _ hdom]
  unfold Sr2LaySpec.st Sr2LaySpec.mix
  simp only
  rw [Finset.sum_mul]
  refine sum_le_sum fun j _ => ?_
  have hl := hL.lam_nonneg _ hdom j
  have hm := (hW j).m_pos; have hr := (hW j).n_pos; have hσ := sr2LSlack_pos
  have hn : (0 : ℚ) ≤ Nat.log2 N := Nat.cast_nonneg _
  have a1 := sr2lvkdecs_fl (Nat.log2 N) hl (show 0 ≤ (W j).m by linarith)
  have a2 := sr2lvkdecs_fl (Nat.log2 N) hl (show 0 ≤ (L.blk j).s.R - (W j).m by linarith)
  simp only [sr2lvkdGeoOf]
  calc _ ≤ _ := add_le_add a1 a2
    _ = _ := by ring

theorem sr2lvkdtuD_mm (hN : 1 ≤ N) :
    ((2 ^ (((sr2lvkdGeoOf L W N es).NF - (sr2lvkdGeoOf L W N es).FF) +
      ((sr2lvkdGeoOf L W N es).NO - (sr2lvkdGeoOf L W N es).FO)) : ℕ) : ℝ) ≤
      (N : ℝ) ^ (((S.st (sr2lvkdXs N es)).R : ℚ) : ℝ) := by
  have h := sr2lvkdtuD_mm_q hL hW hdom
  have h0 := sr2lvkdecx_R_nonneg hL hW hdom
  have e : ((2 ^ (((sr2lvkdGeoOf L W N es).NF - (sr2lvkdGeoOf L W N es).FF) +
      ((sr2lvkdGeoOf L W N es).NO - (sr2lvkdGeoOf L W N es).FO)) : ℕ) : ℝ) =
      (2 : ℝ) ^ (((sr2lvkdGeoOf L W N es).NF - (sr2lvkdGeoOf L W N es).FF) +
      ((sr2lvkdGeoOf L W N es).NO - (sr2lvkdGeoOf L W N es).FO)) := by push_cast; rfl
  rw [e]
  refine sr2lvkdecs_two_pow hN (by exact_mod_cast h0) ?_
  have := Rat.cast_le (K := ℝ) |>.2 h
  push_cast at this ⊢
  linarith

end Geo

end APSPResearch.Modular.SharedRows

end
end

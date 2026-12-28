module

public import Submission.M13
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
# PP-N3: the evaluator (`ppEval_meets`)

The statement needs the extra hypothesis `hBv : Bv ≤ lim.word` (otherwise the pointwise product of two
cells bounded only by `Bv` can overflow when the level lists are empty); it is proved here as
`ppEval_meets'`.
-/

namespace APSPResearch
namespace Modular

open Light ThreeSumApsp

theorem ppApply_congr (As : List PpMat) {v w : ℕ → ℤ} (h : ∀ y < ppXs As, v y = w y) (r : ℕ) :
    ppApply As v r = ppApply As w r := by
  unfold ppApply
  exact Finset.sum_congr rfl fun x hx => by rw [h x (Finset.mem_range.1 hx)]

theorem ppStage_congr (As : List PpMat) (hpos : ∀ A ∈ As, 1 ≤ A.R ∧ 1 ≤ A.X) (j : ℕ)
    {v w : ℕ → ℤ} (h : ∀ y < ppXs As, v y = w y) (i : ℕ) :
    ppStage As j v i = ppStage As j w i := by
  unfold ppStage
  refine Finset.sum_congr rfl fun x hx => ?_
  have hd : 0 < ppXs (As.drop j) := ppXs_drop_pos hpos
  have : x * ppXs (As.drop j) + i % ppXs (As.drop j) < ppXs As := by
    have h1 := ppLtMul' (Finset.mem_range.1 hx) (Nat.mod_lt i hd)
    have h2 : ppXs As = ppXs (As.take j) * ppXs (As.drop j) := by
      rw [← ppXs_append, List.take_append_drop]
    omega
  rw [h _ this]

macro "ev_ha" : tactic => `(tactic| (simp only [List.mem_cons, List.not_mem_nil, or_false,
  forall_eq_or_imp, forall_eq, Expr.Safe, Expr.val, frame, setLocal, Op.eval, List.getD_cons_succ,
  List.getD_cons_zero, List.map_cons, List.map_nil, Nat.cast_ofNat, List.cons.injEq] <;> and_intros <;>
  first | trivial | rfl | omega | (simp only [abs_le]; and_intros <;> omega)))

section
variable {lim : Limits} {P : Program} {d : ℕ}

/-- The pointwise product loop. -/
theorem ev_loop {N : ℕ → ℤ} {nl dL dR dO a b out S Tsz fr : ℕ} (c10 : ℤ) (X Y : ℕ → ℤ)
    (hX : ∀ i < Tsz, N (fr + i) = X i) (hY : ∀ i < Tsz, N (fr + Tsz + i) = Y i)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hfr : fr + 2 * Tsz ≤ lim.space)
    (hb : ∀ i < Tsz, |X i * Y i| ≤ lim.word) :
    Ends lim P d (Stmt.for 11 (v 8)
      (.store (v 9 +' v 11) (Light.M (v 9 +' v 11) *' Light.M (v 9 +' v 8 +' v 11))))
      ⟨frame [(nl : ℤ), dL, dR, dO, a, b, out, S, Tsz, fr, c10], N⟩ (23 * Tsz + 6)
      (fun σ' => ∃ M', σ' = ⟨frame (setLocal [(nl : ℤ), dL, dR, dO, a, b, out, S, Tsz, fr, c10] 11
          (Tsz : ℤ)), M'⟩ ∧ (∀ c < fr, M' c = N c) ∧ ∀ i < Tsz, M' (fr + i) = X i * Y i) := by
  have hTw : (Tsz : ℤ) ≤ lim.word := by
    have : (Tsz : ℤ) ≤ lim.space := by exact_mod_cast (by omega : Tsz ≤ lim.space)
    omega
  refine Ends.forScratch (i := 11) [] (fun t M' =>
      (∀ c < fr, M' c = N c) ∧ (∀ i < Tsz, M' (fr + Tsz + i) = Y i) ∧
      (∀ i < Tsz, M' (fr + i) = if i < t then X i * Y i else X i)) Tsz 15
    ⟨fun c _ => rfl, hY, fun i hi => by simp [hX i hi]⟩ ?round ?done ?bound
    (by simp [Stmt.assigns]) (by simp) hTw (by simp only [Expr.cost]; omega)
  case round =>
    intro t loc' M' ht ⟨hM1, hM2, hM3⟩
    simp only [refreshLocals]
    have hx : M' (fr + t) = X t := by rw [hM3 t ht]; simp
    have hy := hM2 t ht
    have c1 : ((fr : ℤ) + (t : ℤ)).toNat = fr + t := by omega
    have c2 : ((fr : ℤ) + (Tsz : ℤ) + (t : ℤ)).toNat = fr + Tsz + t := by omega
    refine Ends.storeTo (fr + t) (X t * Y t) ⟨fun c hc => ?_, fun i hi => ?_, fun i hi => ?_⟩ ?_
      (by light_time)
    · dsimp only
      rw [Function.update_of_ne (by omega)]; exact hM1 c hc
    · dsimp only
      rw [Function.update_of_ne (by omega)]; exact hM2 i hi
    · dsimp only
      by_cases h : i = t
      · subst h; rw [Function.update_self]; simp
      · rw [Function.update_of_ne (by omega), hM3 i hi]
        by_cases h2 : i < t
        · simp [h2, show i < t + 1 by omega]
        · simp [h2, show ¬ i < t + 1 by omega]
    · simp only [Expr.Gives, Expr.Safe, Expr.val, frame, setLocal, Op.eval, List.getD_cons_succ,
        List.getD_cons_zero, Limits.Addr, Nat.cast_ofNat, Nat.cast_one, c1, c2, hx, hy]
      have hbt := hb t ht
      have : fr + t < lim.space := by omega
      have : (fr : ℤ) + t < lim.space := by exact_mod_cast this
      have : fr + Tsz + t < lim.space := by omega
      have : (fr : ℤ) + Tsz + t < lim.space := by exact_mod_cast this
      have : (fr : ℤ) + Tsz ≤ lim.word := by omega
      and_intros <;> first | trivial | rfl | omega | (simp only [abs_le]; and_intros <;> omega) | exact hbt | (push_cast; omega)
  case done =>
    intro loc' M' ⟨hM1, hM2, hM3⟩
    exact ⟨M', by simp, hM1, fun i hi => by rw [hM3 i hi]; simp [hi]⟩
  case bound =>
    intros
    simp [Expr.Gives, Expr.Safe, Expr.val, frame, setLocal]

theorem krH_mk {μ μ' : ℕ → ℤ} {As : List PpMat} {us : List ℕ} {desc src dst S fr fr' Bt Bv : ℕ}
    (hdesc : Seg μ desc (ppDesc As us)) (htab : PpTables μ As us)
    (hpos : ∀ A ∈ As, 1 ≤ A.R ∧ 1 ≤ A.X) (hS : ∀ j ≤ As.length, ppStageSize As j ≤ S)
    (hbt : ∀ A ∈ As, ∀ r < A.R, ∀ x < A.X, |A.get r x| ≤ Bt)
    (hbv : ∀ j ≤ As.length, ∀ i < ppStageSize As j, |ppStage As j (fun y => μ' (src + y)) i| ≤ Bv)
    (hword : ∀ A ∈ As, (((A.X + 1) * Bt * Bv : ℕ) : ℤ) ≤ lim.word)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hdescb : desc + 3 * As.length ≤ fr)
    (htabb : ∀ l (h : l < As.length) (h' : l < us.length), us[l] + As[l].R * As[l].X ≤ fr)
    (hμ : ∀ c < fr, μ' c = μ c) (hfr : fr ≤ fr')
    (hsrc : src + ppXs As ≤ fr') (hdst : dst + ppRs As ≤ fr') (hap : Apart src (ppXs As) dst (ppRs As))
    (hcells : fr' + As.length + 1 + 2 * S ≤ lim.space) :
    KrH lim μ' As us desc src dst S fr' Bt Bv := by
  have hus : us.length = As.length := htab.1
  refine ⟨?_, ⟨hus, fun l h h' => ⟨?_, (htab.2 l h h').2⟩⟩, hpos, hS, hbt, hbv, hword, hsw,
    by omega, fun l h h' => by have := htabb l h h'; omega, hsrc, hdst, hap, hcells⟩
  · intro i hi
    have := ppDesc_length As us hus
    rw [hμ _ (by omega)]; exact hdesc i hi
  · intro i hi
    have hl := (htab.2 l h h').2
    have := htabb l h h'
    rw [hμ _ (by omega)]; exact (htab.2 l h h').1 i hi

theorem ppEval_meets' {lim : Limits} {P : Program} {d p pk pm : ℕ}
    (hp : P[p]? = some (ppEvalBody pk)) (hk : P[pk]? = some (ppKronBody pm))
    (hm : P[pm]? = some ppModeBody)
    {μ : ℕ → ℤ} (Ls Rs Os : List PpMat) (uL uR uO : List ℕ)
    {dL dR dO a b out S Tsz fr : ℕ} (Bt Bv : ℕ)
    (hlen : Rs.length = Ls.length ∧ Os.length = Ls.length)
    (hT : ppRs Ls = Tsz ∧ ppRs Rs = Tsz ∧ ppXs Os = Tsz)
    (hdL : Seg μ dL (ppDesc Ls uL)) (hdR : Seg μ dR (ppDesc Rs uR)) (hdO : Seg μ dO (ppDesc Os uO))
    (htL : PpTables μ Ls uL) (htR : PpTables μ Rs uR) (htO : PpTables μ Os uO)
    (hpos : ∀ A ∈ Ls ++ Rs ++ Os, 1 ≤ A.R ∧ 1 ≤ A.X)
    (hS : ∀ j ≤ Ls.length, ppStageSize Ls j ≤ S ∧ ppStageSize Rs j ≤ S ∧ ppStageSize Os j ≤ S)
    (hbt : ∀ A ∈ Ls ++ Rs ++ Os, ∀ r < A.R, ∀ x < A.X, |A.get r x| ≤ Bt)
    (hbv : ∀ j ≤ Ls.length,
      (∀ i < ppStageSize Ls j, |ppStage Ls j (fun y => μ (a + y)) i| ≤ Bv) ∧
      (∀ i < ppStageSize Rs j, |ppStage Rs j (fun y => μ (b + y)) i| ≤ Bv) ∧
      (∀ i < ppStageSize Os j, |ppStage Os j (fun t => ppApply Ls (fun y => μ (a + y)) t *
          ppApply Rs (fun y => μ (b + y)) t) i| ≤ Bv))
    (hword : ∀ A ∈ Ls ++ Rs ++ Os, (((A.X + 1) * Bt * Bv : ℕ) : ℤ) ≤ lim.word)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hBv : (Bv : ℤ) ≤ lim.word)
    (hdescb : dL + 3 * Ls.length ≤ fr ∧ dR + 3 * Ls.length ≤ fr ∧ dO + 3 * Ls.length ≤ fr)
    (htabb : (∀ l (h : l < Ls.length) (h' : l < uL.length), uL[l] + Ls[l].R * Ls[l].X ≤ fr) ∧
      (∀ l (h : l < Rs.length) (h' : l < uR.length), uR[l] + Rs[l].R * Rs[l].X ≤ fr) ∧
      (∀ l (h : l < Os.length) (h' : l < uO.length), uO[l] + Os[l].R * Os[l].X ≤ fr))
    (hab : a + ppXs Ls ≤ fr ∧ b + ppXs Rs ≤ fr) (hout : out + ppRs Os ≤ fr)
    (hcells : fr + 2 * Tsz + Ls.length + 1 + 2 * S ≤ lim.space) (hd : d + 1 < lim.depth) :
    Meets lim P p d [(Ls.length : ℤ), dL, dR, dO, a, b, out, S, Tsz, fr] μ (ppEvalTime Ls Rs Os)
      fun _ μ' => (∀ z < ppRs Os, μ' (out + z) =
          ppEvalOut Ls Rs Os (fun y => μ (a + y)) (fun y => μ (b + y)) z) ∧
        KeptBut μ μ' fr out (ppRs Os) := by
  obtain ⟨hTL, hTR, hTO⟩ := hT
  obtain ⟨hlR, hlO⟩ := hlen
  have hposL : ∀ A ∈ Ls, 1 ≤ A.R ∧ 1 ≤ A.X := fun A h => hpos A (by simp [h])
  have hposR : ∀ A ∈ Rs, 1 ≤ A.R ∧ 1 ≤ A.X := fun A h => hpos A (by simp [h])
  have hposO : ∀ A ∈ Os, 1 ≤ A.R ∧ 1 ≤ A.X := fun A h => hpos A (by simp [h])
  have hbtL : ∀ A ∈ Ls, ∀ r < A.R, ∀ x < A.X, |A.get r x| ≤ Bt := fun A h => hbt A (by simp [h])
  have hbtR : ∀ A ∈ Rs, ∀ r < A.R, ∀ x < A.X, |A.get r x| ≤ Bt := fun A h => hbt A (by simp [h])
  have hbtO : ∀ A ∈ Os, ∀ r < A.R, ∀ x < A.X, |A.get r x| ≤ Bt := fun A h => hbt A (by simp [h])
  have hwL : ∀ A ∈ Ls, (((A.X + 1) * Bt * Bv : ℕ) : ℤ) ≤ lim.word := fun A h => hword A (by simp [h])
  have hwR : ∀ A ∈ Rs, (((A.X + 1) * Bt * Bv : ℕ) : ℤ) ≤ lim.word := fun A h => hword A (by simp [h])
  have hwO : ∀ A ∈ Os, (((A.X + 1) * Bt * Bv : ℕ) : ℤ) ≤ lim.word := fun A h => hword A (by simp [h])
  have hS0 := fun j hj => (hS j hj)
  have hspw : (lim.space : ℤ) ≤ lim.word := hsw
  have hTs : Tsz ≤ lim.space := by omega
  have hfrs : fr + 2 * Tsz ≤ lim.space := by omega
  have hfrw : ((fr + 2 * Tsz : ℕ) : ℤ) ≤ lim.word := by omega
  -- the three kron hypotheses
  have H1 : KrH lim μ Ls uL dL a fr S (fr + 2 * Tsz) Bt Bv :=
    krH_mk (μ := μ) hdL htL hposL (fun j hj => (hS j hj).1) hbtL (fun j hj => (hbv j hj).1) hwL hsw
      (by omega) htabb.1 (fun _ _ => rfl) (by omega) (by omega) (by omega) (Or.inl hab.1)
      (by omega)
  apply Meets.of_body hp
  unfold ppEvalBody ppEvalTime
  refine Ends.callToThen (ppKron_meets' hk hm Ls uL Bt Bv H1 hd) (fun r1 μ1 hR1 => ?_) ?_ (by omega)
    (by light_time)
  · obtain ⟨hR1a, hR1b⟩ := hR1
    have hμ1 : ∀ c < fr, μ1 c = μ c := fun c hc => hR1b c ⟨by omega, Or.inl hc⟩
    have hbR : ∀ j ≤ Rs.length, ∀ i < ppStageSize Rs j,
        |ppStage Rs j (fun y => μ1 (b + y)) i| ≤ Bv := by
      intro j hj i hi
      rw [ppStage_congr Rs hposR j (w := fun y => μ (b + y)) (fun y hy => hμ1 _ (by omega)) i]
      exact (hbv j (by omega)).2.1 i hi
    have H2 : KrH lim μ1 Rs uR dR b (fr + Tsz) S (fr + 2 * Tsz) Bt Bv :=
      krH_mk (μ := μ) hdR htR hposR (fun j hj => (hS j (by omega)).2.1) hbtR hbR hwR hsw
        (by omega) htabb.2.1 hμ1 (by omega) (by omega) (by omega) (Or.inl (by omega)) (by omega)
    refine Ends.callToThen (ppKron_meets' hk hm Rs uR Bt Bv H2 hd) (fun r2 μ2 hR2 => ?_) ?_
      (by omega) (by light_time)
    · obtain ⟨hR2a, hR2b⟩ := hR2
      have hμ2 : ∀ c < fr, μ2 c = μ c := fun c hc =>
        (hR2b c ⟨by omega, Or.inl (by omega)⟩).trans (hμ1 c hc)
      have hX : ∀ i < Tsz, μ2 (fr + i) = ppApply Ls (fun y => μ (a + y)) i := fun i hi => by
        rw [hR2b (fr + i) ⟨by omega, Or.inl (by omega)⟩, hR1a i (by omega)]
      have hY : ∀ i < Tsz, μ2 (fr + Tsz + i) = ppApply Rs (fun y => μ (b + y)) i := fun i hi => by
        rw [hR2a i (by omega)]
        exact ppApply_congr Rs (fun y hy => hμ1 _ (by omega)) i
      have hb : ∀ i < Tsz, |ppApply Ls (fun y => μ (a + y)) i * ppApply Rs (fun y => μ (b + y)) i|
          ≤ lim.word := fun i hi => by
        have h := (hbv 0 (by omega)).2.2 i (by rw [ppStageSize_zero]; omega)
        rw [(ppStage_spec_done Os hposO _).1 i (by omega)] at h
        exact le_trans h hBv
      have e : setLocal (setLocal [(Ls.length : ℤ), dL, dR, dO, a, b, out, S, Tsz, fr] 10 r1) 10 r2 =
          [(Ls.length : ℤ), dL, dR, dO, a, b, out, S, Tsz, fr, r2] := rfl
      rw [e]
      refine Ends.pieceThen (ev_loop (nl := Ls.length) (dL := dL) (dR := dR) (dO := dO) (a := a)
        (b := b) (out := out) (S := S) (Tsz := Tsz) (fr := fr) (N := μ2) r2
        (fun i => ppApply Ls (fun y => μ (a + y)) i) (fun i => ppApply Rs (fun y => μ (b + y)) i)
        hX hY hsw hfrs hb) ?_ (by light_time)
      rintro σ' ⟨μ3, rfl, hL1, hL2⟩
      have hμ3 : ∀ c < fr, μ3 c = μ c := fun c hc => (hL1 c hc).trans (hμ2 c hc)
      have hbO : ∀ j ≤ Os.length, ∀ i < ppStageSize Os j,
          |ppStage Os j (fun y => μ3 (fr + y)) i| ≤ Bv := by
        intro j hj i hi
        rw [ppStage_congr Os hposO j (w := fun t => ppApply Ls (fun y => μ (a + y)) t *
          ppApply Rs (fun y => μ (b + y)) t) (fun y hy => hL2 y (by omega)) i]
        exact (hbv j (by omega)).2.2 i hi
      have H3 : KrH lim μ3 Os uO dO fr out S (fr + 2 * Tsz) Bt Bv :=
        krH_mk (μ := μ) hdO htO hposO (fun j hj => (hS j (by omega)).2.2) hbtO hbO hwO hsw
          (by omega) htabb.2.2 hμ3 (by omega) (by omega) (by omega) (Or.inr (by omega)) (by omega)
      refine Ends.callTo (ppKron_meets' hk hm Os uO Bt Bv H3 hd) (fun r3 μ4 hR3 => ?_) (by ev_ha)
        (by omega) (by light_time)
      obtain ⟨hR3a, hR3b⟩ := hR3
      dsimp only
      refine ⟨fun z hz => ?_, fun c ⟨hc, ho⟩ => ?_⟩
      · rw [hR3a z hz]
        exact ppApply_congr Os (fun y hy => hL2 y (by omega)) z
      · rw [hR3b c ⟨by omega, ho⟩, hμ3 c hc]
    · ev_ha
  · ev_ha

theorem ppEval_meets_done : stub_pi% @ppEval_meets.stmt := @ppEval_meets'

end

end Modular
end APSPResearch

end
end

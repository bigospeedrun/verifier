module

public import Submission.M119
import all Submission.M119
public import Submission.M127
import all Submission.M127
public import Submission.M13
public import Submission.M139
public import Submission.M140
public import Submission.M142
public import Submission.M144
public import Submission.M147
import all Submission.M147
public import Submission.M162
public import Submission.M163
import all Submission.M163
public import Submission.M166
public import Submission.M167
public import Submission.M170
public import Submission.M172
public import Submission.M184
public import Submission.M186
public import Submission.M188
public import Submission.M189
public import Submission.M190
public import Submission.M191
public import Submission.M192
public import Submission.M193
import all Submission.M193
public import Submission.M196
public import Submission.M200
public import Submission.M350
public import Submission.M352
public import Submission.M353
public import Submission.M354
public import Submission.M367
public import Submission.M373
public import Submission.M376
public import Submission.M67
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


set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace APSPResearch.Modular.SharedRows
open Light

theorem sr2lakat32_dims_mono {lay : Sr2lakLay} {nP B B' : ℕ} (h : Sr2lakat21Dims lay nP B) (hB : B ≤ B') :
    Sr2lakat21Dims lay nP B' :=
  ⟨h.UT.trans hB, h.OT.trans hB, h.FT.trans hB, h.US.trans hB, h.OS.trans hB, h.FS.trans hB, h.dX.trans hB, h.dZ.trans hB, h.labS.trans hB, h.labT.trans hB, h.NTb.trans hB, h.wt.trans hB, h.np.trans hB, h.p2UT.trans hB, h.p2US.trans hB, h.p17X.trans hB, h.p17Z.trans hB, h.p2T.trans hB, h.p2S.trans hB, h.p2Tl.trans hB, h.p2Sl.trans hB, h.ntbwt.trans hB, h.qlen.trans hB, h.nB.trans hB⟩

theorem sr2lakat32_need {nd : List ℕ → Need} (h : PolyNeedN nd) :
    ∃ s k, ∀ ps, Sr2lakat31NeedLe (nd ps) (polyBound s k ps) := by
  obtain ⟨s, k, hs⟩ := h
  refine ⟨s + 4, k, fun ps => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hs ps
  have hp : 1 ≤ polyBound s k ps := Light.one_le_polyBound s k ps
  have e : polyBound (s + 4) k ps = 16 * polyBound s k ps := by unfold polyBound; rw [pow_add]; ring
  unfold Sr2lakat31NeedLe
  rw [e]
  refine ⟨?_, ?_, ?_⟩ <;> omega

theorem sr2lakat32_head_le (ps : List ℕ) : ps.getD 0 0 + 1 ≤ (ps.map (· + 1)).prod := by
  cases ps with
  | nil => simp
  | cons a t =>
    have := Light.one_le_polyBound 0 1 t
    simp only [polyBound, pow_zero, one_mul, pow_one] at this
    simp only [List.getD_cons_zero, List.map_cons, List.prod_cons]
    nlinarith

theorem sr2lakat32_pb_head_pb (s k : ℕ) (ps : List ℕ) : polyBound s k [ps.getD 0 0] ≤ polyBound s k ps := by
  simp only [polyBound, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (sr2lakat32_head_le ps) _)

theorem sr2lakat32_pb_head (s k : ℕ) (ps : List ℕ) : polyBound s k [ps.getD 0 0] ≤ sr2lkrwBnd (2 ^ s) k ps := by
  simp only [polyBound, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, sr2lkrwBnd]
  have : ps.getD 0 0 + 1 ≤ sr2lkrwSum ps := by unfold sr2lkrwSum; omega
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left this _)

theorem sr2lakat32_pb_ps (s k N numR numI numJ w : ℕ) :
    polyBound s k (sr2lkrwPs N numR numI numJ w) ≤ sr2lkrwBnd (2 ^ s) (5 * k) (sr2lkrwPs N numR numI numJ w) := by
  unfold sr2lkrwBnd polyBound
  have hS : sr2lkrwSum (sr2lkrwPs N numR numI numJ w) = N + numR + numI + numJ + 2 ^ w + 1 := by
    simp [sr2lkrwSum, sr2lkrwPs]
  rw [hS]
  simp only [sr2lkrwPs, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  generalize 2 ^ w = x
  have h5 := sr2pk_prod5_le N numR numI numJ x
  calc _ ≤ 2 ^ s * ((N + numR + numI + numJ + x + 1) ^ 5) ^ k := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h5 _)
    _ = _ := by rw [← pow_mul]

theorem sr2lakat32_need_mono {nd : Need} {a b : ℕ} (h : Sr2lakat31NeedLe nd a) (hab : a ≤ b) :
    Sr2lakat31NeedLe nd b := by
  unfold Sr2lakat31NeedLe at *; omega

theorem sr2lakat32_Cn_le (a Cn : ℕ) : Cn ≤ 2 ^ 20 * sr2lakat22Zb a Cn := by
  unfold sr2lakat22Zb
  have h1 : Cn + 1 ≤ (Cn + 1) ^ 12 := Nat.le_self_pow (by norm_num) _
  have h2 : (Cn + 1) ^ 12 ≤ 17 ^ (12 * a + 12) * (Cn + 1) ^ 12 :=
    Nat.le_mul_of_pos_left _ (by positivity)
  have h3 : 17 ^ (12 * a + 12) * (Cn + 1) ^ 12 ≤ 2 ^ 20 * (17 ^ (12 * a + 12) * (Cn + 1) ^ 12) :=
    Nat.le_mul_of_pos_left _ (by positivity)
  omega

theorem sr2lakat32_room (cD dD cC dC cG dG cE dE cT dT D1 D2 : ℕ) :
    ∃ A e : ℕ, ∀ (Z N Cn ZbV : ℕ), 1 ≤ Z → N ≤ Z → Cn ≤ cC * N ^ dC → ZbV ≤ cC * N ^ dC →
      D1 + ZbV + D2 + 108 + cT * Z ^ dT + cG * Z ^ dG + 8 * (cD * Z ^ dD + Z + Cn + 1) ^ 5
        + (cG + 1) * Z ^ (dG + 1) + (cE + 1) * Z ^ (dE + 1) + (cT + 1) * Z ^ (dT + 1) ≤ A * Z ^ e := by
  refine ⟨D1 + D2 + 108 + cC + cT + cG + 8 * (cD + cC + 2) ^ 5 + (cG + 1) + (cE + 1) + (cT + 1),
    5 * (dC + dD + dG + dE + dT + 2), fun Z N Cn ZbV hZ hN hCn hZb => ?_⟩
  set e := 5 * (dC + dD + dG + dE + dT + 2) with he
  have hp : ∀ j, j ≤ e → Z ^ j ≤ Z ^ e := fun j hj => Nat.pow_le_pow_right hZ hj
  have h0 : 1 ≤ Z ^ e := Nat.one_le_pow _ _ hZ
  have hNd : N ^ dC ≤ Z ^ dC := Nat.pow_le_pow_left hN _
  have hCZ : Cn ≤ cC * Z ^ dC := hCn.trans (Nat.mul_le_mul_left _ hNd)
  have hZbZ : ZbV ≤ cC * Z ^ dC := hZb.trans (Nat.mul_le_mul_left _ hNd)
  have eD1 : D1 ≤ D1 * Z ^ e := Nat.le_mul_of_pos_right _ h0
  have eD2 : D2 ≤ D2 * Z ^ e := Nat.le_mul_of_pos_right _ h0
  have e108 : 108 ≤ 108 * Z ^ e := Nat.le_mul_of_pos_right _ h0
  have eZb : ZbV ≤ cC * Z ^ e := hZbZ.trans (Nat.mul_le_mul_left _ (hp _ (by omega)))
  have eT : cT * Z ^ dT ≤ cT * Z ^ e := Nat.mul_le_mul_left _ (hp _ (by omega))
  have eG : cG * Z ^ dG ≤ cG * Z ^ e := Nat.mul_le_mul_left _ (hp _ (by omega))
  have eG1 : (cG + 1) * Z ^ (dG + 1) ≤ (cG + 1) * Z ^ e := Nat.mul_le_mul_left _ (hp _ (by omega))
  have eE1 : (cE + 1) * Z ^ (dE + 1) ≤ (cE + 1) * Z ^ e := Nat.mul_le_mul_left _ (hp _ (by omega))
  have eT1 : (cT + 1) * Z ^ (dT + 1) ≤ (cT + 1) * Z ^ e := Nat.mul_le_mul_left _ (hp _ (by omega))
  have e5 : 8 * (cD * Z ^ dD + Z + Cn + 1) ^ 5 ≤ 8 * (cD + cC + 2) ^ 5 * Z ^ e := by
    set m := dC + dD + 1 with hm
    have i1 : cD * Z ^ dD ≤ cD * Z ^ m := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hZ (by omega))
    have i2 : Z ≤ Z ^ m := by
      calc Z = Z ^ 1 := (pow_one Z).symm
        _ ≤ Z ^ m := Nat.pow_le_pow_right hZ (by omega)
    have i3 : cC * Z ^ dC ≤ cC * Z ^ m := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hZ (by omega))
    have i4 : 1 ≤ Z ^ m := Nat.one_le_pow _ _ hZ
    have i5 : cD * Z ^ dD + Z + Cn + 1 ≤ (cD + cC + 2) * Z ^ m := by nlinarith
    calc 8 * (cD * Z ^ dD + Z + Cn + 1) ^ 5 ≤ 8 * ((cD + cC + 2) * Z ^ m) ^ 5 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left i5 _)
      _ = 8 * (cD + cC + 2) ^ 5 * Z ^ (5 * m) := by rw [mul_pow, ← pow_mul]; ring
      _ ≤ 8 * (cD + cC + 2) ^ 5 * Z ^ e := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hZ (by omega))
  calc _ ≤ D1 * Z ^ e + cC * Z ^ e + D2 * Z ^ e + 108 * Z ^ e + cT * Z ^ e + cG * Z ^ e +
        8 * (cD + cC + 2) ^ 5 * Z ^ e + (cG + 1) * Z ^ e + (cE + 1) * Z ^ e + (cT + 1) * Z ^ e := by omega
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


/-! # AT32b (prefix `sr2lakat32`): the constants + facts (`sr2lakat32_core`), then the final theorem (see below). -/
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch.Modular.SharedRows
open Light

set_option maxHeartbeats 8000000 in
theorem sr2lakat32_core {S : Sr2NodeSpec} {L : Sr2LaySpec} {n : ℕ} (m : ℕ)
    (hk : L.kind = .affine) (hL : Sr2LaySpecOK S L) (hset : Sr2StepSetup S L) (hF : Sr2StepFBound S)
    (hbig : (8 : ℚ) ≤ sr2lakBw L n * sr2LSlack) (hBig : Sr2lakBig L n)
    (Q' : Sr2lakat18Parts0 S L n) (hT : Q'.Tgb = sr2lakat27Tgb S L n 0) :
    ∃ cG dG cT dT : ℚ → ℕ, ∃ hcG : (∀ η, sr2lake0Np L + 2 ≤ cG η),
      ∀ η : ℚ, 0 < η → η ≤ sr2lakEmax L → ∃ N0 s k : ℕ,
        Sr2lakat18Facts { Q' with cG := cG, dG := dG, cT := cT, dT := dT, hcG := hcG } m η N0 s k := by
  have hbw : 1 ≤ sr2lakBw L n := by
    by_contra h
    have h0 : sr2lakBw L n = 0 := by omega
    rw [h0] at hbig; norm_num at hbig
  obtain ⟨cD, dD0, hcD1, hdimsA⟩ := sr2lakat21_dims hk hL n hset hF hbig
  have hZ1 : ∀ ps : List ℕ, 1 ≤ sr2lkrwSum ps := fun ps => by simp [sr2lkrwSum]
  have hper : ∀ η : ℚ, ∃ N0w cC dC sL kL sR kR sE kE : ℕ, 0 < η → η ≤ sr2lakEmax L →
      (1 ≤ N0w ∧ ∀ N es, N0w ≤ N → S.dom (es.map (srExchRate N)) → Sr2lakat27bWidth S L n η N es 0 cC dC) ∧
      (∀ ps, Sr2lakat31NeedLe (Q'.QL.need η [ps.getD 0 0]) (polyBound sL kL ps)) ∧
      (∀ ps, (Q'.QL.need η [ps.getD 0 0]).cells ≤ sr2lkrwBnd (2 ^ sL) kL ps) ∧
      (∀ ps, Sr2lakat31NeedLe (Q'.relNeed η ps) (polyBound sR kR ps)) ∧
      (∀ N numR numI numJ w, (Q'.relNeed η (sr2lkrwPs N numR numI numJ w)).cells ≤
        sr2lkrwBnd (2 ^ sR) (5 * kR) (sr2lkrwPs N numR numI numJ w)) ∧
      (∀ ps, Sr2lakat31NeedLe (Q'.pkE.need η ps) (polyBound sE kE ps)) := by
    intro η
    by_cases h : 0 < η ∧ η ≤ sr2lakEmax L
    · obtain ⟨hη, hηm⟩ := h
      obtain ⟨N0w, cC, dC, hN0w, hW⟩ := sr2lakat27b_width hk hL n hset hF hbw hbig 0 hη hηm
      obtain ⟨sL, kL, hnL⟩ := sr2lakat32_need (Q'.QL.hneed η hη)
      obtain ⟨sR, kR, hnR⟩ := sr2lakat32_need (Q'.hrneed η hη)
      obtain ⟨sE, kE, hnE⟩ := sr2lakat32_need (Q'.pkE.hneed η hη)
      refine ⟨N0w, cC, dC, sL, kL, sR, kR, sE, kE, fun _ _ => ⟨⟨hN0w, hW⟩, ?_, ?_, hnR, ?_, hnE⟩⟩
      · exact fun ps => sr2lakat32_need_mono (hnL [ps.getD 0 0]) (sr2lakat32_pb_head_pb _ _ _)
      · exact fun ps => (hnL [ps.getD 0 0]).2.1.trans (sr2lakat32_pb_head _ _ _)
      · exact fun N numR numI numJ w => (hnR _).2.1.trans (sr2lakat32_pb_ps _ _ _ _ _ _ _)
    · exact ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, fun hη hηm => absurd ⟨hη, hηm⟩ h⟩
  choose N0w cC dC sL kL sR kR sE kE hp using hper
  obtain ⟨cG, dG, cT, dT, hc⟩ := sr2lakat21_consts L cD (dD0 + 1)
    (fun η => max (3 * cC η) cD) (fun η => max (dC η) (dD0 + 1))
    (fun η => 100 * (cD + cC η + 1) ^ 2 + (2 ^ sL η + 2 ^ sR η))
    (fun η => 2 * max (dD0 + 1) (dC η) + (kL η + 5 * kR η))
  refine ⟨cG, dG, cT, dT, fun η => (hc η).1, fun η hη hηm => ?_⟩
  obtain ⟨hcNp, hcc, hdd, hcG0, hdG0, hcT0, hdT0⟩ := hc η
  obtain ⟨⟨hN0w1, hW⟩, hnL, hNLp, hnR, hNRp, hnE⟩ := hp η hη hηm
  set Q : Sr2lakat18Parts0 S L n :=
    { Q' with cG := cG, dG := dG, cT := cT, dT := dT, hcG := fun η => (hc η).1 } with hQ
  obtain ⟨A, e, hA⟩ := sr2lakat32_room cD (dD0 + 1) (cC η) (dC η) (Q.cG η) (Q.dG η) (sr2lakat18cE Q η)
    (sr2lakat18dE Q η) (Q.cT η) (Q.dT η) sr2lakat22D sr2lake6P17D
  obtain ⟨s0, hb⟩ := sr2lakat19_facts_basic
  have hbs := hb (s0 + A * 32 ^ e + sL η + sR η + sE η) (2 + e + kL η + kR η + kE η) (by omega) (by omega)
  have hNLt : ∀ ps, (Q.QL.need η [ps.getD 0 0]).cells ≤ sr2lkrwBnd (Q.cT η) (Q.dT η) ps := by
    intro ps
    refine (hNLp ps).trans ((sr2lakat21_bnd_mono ?_ ?_ ps))
    · show 2 ^ sL η ≤ cT η; linarith [Nat.zero_le (100 * (cD + cC η + 1) ^ 2), Nat.zero_le (2 ^ sR η)]
    · show kL η ≤ dT η; omega
  have hNRt : ∀ N numR numI numJ w, (Q.relNeed η (sr2lkrwPs N numR numI numJ w)).cells ≤
      sr2lkrwBnd (Q.cT η) (Q.dT η) (sr2lkrwPs N numR numI numJ w) := by
    intro N numR numI numJ w
    refine (hNRp N numR numI numJ w).trans ((sr2lakat21_bnd_mono ?_ ?_ _))
    · show 2 ^ sR η ≤ cT η; linarith [Nat.zero_le (100 * (cD + cC η + 1) ^ 2), Nat.zero_le (2 ^ sL η)]
    · show 5 * kR η ≤ dT η; omega
  refine ⟨max (2 ^ (sr2lakat13l0 L n + 1)) (max (Q.pkE.N0 η) (N0w η)), s0 + A * 32 ^ e + sL η + sR η + sE η,
    2 + e + kL η + kR η + kE η, ?_, hbs.1, hbs.2, ?_⟩
  · exact le_trans (Nat.one_le_two_pow) (le_max_left _ _)
  refine sr2lakat31_prep Q hk hL hset hF hbig hBig hη hηm _ _ _ cD (dD0 + 1) (cC η) (dC η)
    (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _)) hbs.1 (by omega)
    (by show cD ≤ cG η; exact hcc) (by show dD0 + 1 ≤ dG η; exact le_trans (le_max_right _ _) hdG0) ?_ ?_
    ⟨(le_max_left _ _).trans hcG0, (le_max_left _ _).trans hdG0⟩
    (by show 100 * (cD + cC η + 1) ^ 2 ≤ cT η; linarith [Nat.zero_le (2 ^ sL η + 2 ^ sR η)])
    (by show 2 * max (dD0 + 1) (dC η) ≤ dT η
        have : 2 * max (dD0 + 1) (dC η) + (kL η + 5 * kR η) ≤ dT η := hdT0
        omega)
    (by intro N es; rw [hT]) hNLt hNRt ?_ ?_ ?_ ?_
  · intro N hN es lim numR numI numJ w nP inst μ csr π POOL SLOTS BASE hPre φ
    refine sr2lakat32_dims_mono (hdimsA hη hηm hN hPre φ) (Nat.mul_le_mul_left _ ?_)
    exact Nat.pow_le_pow_right (hZ1 _) (Nat.le_succ _)
  · intro N es hN hdom
    have hW' := hW N es (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hN)) hdom
    exact (sr2lakat32_Cn_le _ _).trans hW'.Zb
  · intro ps
    exact sr2lakat32_need_mono (hnL ps) (polyBound_mono (by omega) (by omega) ps)
  · intro ps
    exact sr2lakat32_need_mono (hnR ps) (polyBound_mono (by omega) (by omega) ps)
  · intro ps
    exact sr2lakat32_need_mono (hnE ps) (polyBound_mono (by omega) (by omega) ps)
  · intro N es numR numI numJ w hN hdom
    have hW' := hW N es (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hN)) hdom
    have hNZ : N ≤ sr2lkrwSum (sr2lkrwPs N numR numI numJ w) := by simp [sr2lkrwSum]; generalize 2 ^ w = x; omega
    have h1 := hA (sr2lkrwSum (sr2lkrwPs N numR numI numJ w)) N (sr2lakat27Cn S L n η N es 0)
      (2 ^ 20 * sr2lakat22Zb (sr2lakat27a S L n η N es 0) (sr2lakat27Cn S L n η N es 0)) (hZ1 _) hNZ
      ((sr2lakat32_Cn_le _ _).trans hW'.Zb) hW'.Zb
    refine h1.trans ((sr2lakat19_pl A e _).trans (polyBound_mono ?_ ?_ _))
    · have : 1 ≤ 32 ^ e := Nat.one_le_pow _ _ (by norm_num)
      omega
    · omega

set_option maxHeartbeats 8000000 in
theorem sr2lake2_tu_done : stub_pi% @sr2lake2_tu.stmt := by
  intro S L hk hL hset m har hF hlam hbd
  obtain ⟨n1, h1⟩ := sr2lake2_ed_done S L hk hL hset har hF hlam hbd
  obtain ⟨n3, h3⟩ := sr2lake0_layw_done S L hk hL hset har hlam hbd
  obtain ⟨n4, h4⟩ := sr2lake4_rel_done S L hk hL hset har hlam hbd
  obtain ⟨n5, h5⟩ := sr2laktr_math_done S L hk hL hset har hlam hbd
  obtain ⟨n6, h6⟩ := sr2lakzw_bw24 hk hL
  refine ⟨max n1 (max n3 (max n4 (max n5 n6))), fun n hn hBig => ?_⟩
  have hn1 : n ≥ n1 := le_trans (le_max_left _ _) hn
  have hn3 : n ≥ n3 := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hn4 : n ≥ n4 :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hn
  have hn5 : n ≥ n5 :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_max_right _ _)))) hn
  have hn6 : n ≥ n6 :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_max_right _ _)))) hn
  obtain ⟨pkE⟩ := h1 n hn1 hBig
  obtain ⟨QL⟩ := h3 n hn3 hBig
  obtain ⟨relCode, relNeed, relT, hrneed, hrspec, hrshape⟩ := h4 n hn4 hBig
  have hbig : (8 : ℚ) ≤ sr2lakBw L n * sr2LSlack := by have := h6 n hn6; linarith
  have hbw : 1 ≤ sr2lakBw L n := by
    by_contra h
    have h0 : sr2lakBw L n = 0 := by omega
    rw [h0] at hbig; norm_num at hbig
  let Q0 : Sr2lakat18Parts0 S L n :=
    ⟨pkE, QL, relCode, relNeed, relT, hrneed, hrspec, hrshape, sr2lakat27Tgb S L n 0,
      sr2lakat27_cost hk hL n hset hF hbw hbig 0, fun _ => sr2lake0Np L + 2, fun _ => 0, fun _ => 0, fun _ => 0,
      fun _ => le_rfl⟩
  obtain ⟨cG, dG, cT, dT, hcG, hfa⟩ := sr2lakat32_core m hk hL hset hF hbig hBig Q0 rfl
  exact sr2lakat18_pkg
    ⟨{ Q0 with cG := cG, dG := dG, cT := cT, dT := dT, hcG := hcG }, fun η hη hηm => hfa η hη hηm⟩
    hk hL hset hF har hbig hBig (h5 n hn5 hBig)

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section
namespace APSPResearch.Modular.SharedRows
theorem sr2lakd_ram_done : stub_pi% @sr2lakd_ram.stmt := by
  intro S L hk hL hset m har hF hlam hbd
  obtain ⟨Pl, il, CL, KL, needL, hpl, hl⟩ := sr2lakrz_lam hlam
  obtain ⟨n1, h1⟩ := sr2lakqc_proc_done S L hk hL hset har hlam hbd 0 (by norm_num)
  obtain ⟨n2, h2⟩ := sr2lakqc_proc_done S L hk hL hset har hlam hbd 1 (by norm_num)
  obtain ⟨n3, h3⟩ := sr2lakqx_proc_done S L hk hL hset har hlam hbd
  obtain ⟨n4, h4⟩ := sr2lakqk_proc_done S L hk hL hset har hlam hbd
  obtain ⟨n5, h5⟩ := sr2lakqi_proc_done S L hk hL hset har hlam hbd
  obtain ⟨n6, h6⟩ := sr2lake0_layw_done S L hk hL hset har hlam hbd
  obtain ⟨n7, h7⟩ := sr2lake0_mass_done S L hk hL hset har hlam hbd
  obtain ⟨n8, h8⟩ := sr2lake2_fr_done S L hk hL hset har hF hlam hbd
  obtain ⟨n9, h9⟩ := sr2lake2_ed_done S L hk hL hset har hF hlam hbd
  obtain ⟨n10, h10⟩ := sr2lake2_tu_done S L hk hL hset har hF hlam hbd
  obtain ⟨n11, h11⟩ := sr2lakrk_bw_big hk hL
  refine ⟨n1 + n2 + n3 + n4 + n5 + n6 + n7 + n8 + n9 + n10 + n11, fun n hn hbig => ?_⟩
  obtain ⟨QC0⟩ := h1 n (by omega) hbig
  obtain ⟨QC1⟩ := h2 n (by omega) hbig
  obtain ⟨QX⟩ := h3 n (by omega) hbig
  obtain ⟨QK⟩ := h4 n (by omega) hbig
  obtain ⟨QI⟩ := h5 n (by omega) hbig
  obtain ⟨QL⟩ := h6 n (by omega) hbig
  obtain ⟨QM⟩ := h7 n (by omega) hbig
  obtain ⟨QF⟩ := h8 n (by omega) hbig
  obtain ⟨QE⟩ := h9 n (by omega) hbig
  obtain ⟨QT⟩ := h10 n (by omega) hbig
  have hbw := h11 n (by omega)
  have QC : ∀ p < 2, Sr2lakqProc S L n (sr2lakqValC L n p) := fun p hp => by
    interval_cases p
    · exact QC0
    · exact QC1
  obtain ⟨QP⟩ := sr2lake0_pe_done S L hk hL hset har hlam hbd n hbig hbw QC QX QK QI QL QM
  let I : Sr2lake2In S L n m := ⟨Pl, il, CL, KL, needL, hpl, hl, QP, QF, QE, QT⟩
  exact ⟨{ ram := fun η hη hηm => (sr2lake2Parts hk hL har I η hη hηm).kindRam m har
           cost := fun η hη hηm => sr2lakec_parts_cost hk hL har hbd hbw I η hη hηm }⟩
end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section
namespace APSPResearch.Modular.SharedRows
theorem sr2lakas_TR_done : stub_pi% @sr2lakas_TR.stmt := by
  intro S L hk hL hset m har hF hlam hbd
  obtain ⟨n0, hM⟩ := sr2laktr_math_done S L hk hL hset har hlam hbd
  obtain ⟨n1, hR⟩ := sr2lakd_ram_done S L hk hL hset har hF hlam hbd
  refine ⟨max n0 n1, fun n hn hBig => ⟨sr2laktrDn, sr2laktrT L n, ?_, ?_⟩⟩
  · exact hM n ((le_max_left _ _).trans hn) hBig
  · exact hR n ((le_max_right _ _).trans hn) hBig
end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section
namespace APSPResearch.Modular.SharedRows
theorem sr2la_kind_done : stub_pi% @sr2la_kind.stmt := by
  intro S L hk hL hset m har hF hlam hbd
  obtain ⟨n0, hC⟩ := sr2lakas_C_done S L hk hL hset har hF hlam hbd
  obtain ⟨n1, hB⟩ := sr2lakrb_big hk hL
  obtain ⟨n2, hTR⟩ := sr2lakas_TR_done S L hk hL hset har hF hlam hbd
  set n := max n0 (max n1 n2)
  have hBig : Sr2lakBig L n := hB _ ((le_max_left _ _).trans (le_max_right _ _))
  obtain ⟨Dn, T, hT, ⟨R⟩⟩ := hTR n ((le_max_right _ _).trans (le_max_right _ _)) hBig
  exact sr2laka_kind_of_obl hk hL har n hBig Dn T (hC _ (le_max_left _ _) Dn T) hT R
end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section
namespace APSPResearch.Modular.SharedRows
/-- **W16(a) core.** -/
theorem sr2la_core (S : Sr2NodeSpec) (L : Sr2LaySpec) (b : ℕ → ℕ → List ℚ → ℚ)
    (wc : ℕ → ℕ → List ℕ → List ℕ → ℚ) (hk : L.kind = .affine) (hL : Sr2LaySpecOK S L)
    (hset : Sr2StepSetup S L) {m : ℕ} (har : Sr2Arity S m) (hF : Sr2StepFBound S)
    (hlam : Sr2LamImpl S L m) (hbd : Sr2DomBd S) :
    ∃ menu : List (List IncFactor × ℕ), (∀ s ∈ menu, ∀ f ∈ s.1, Sr2laMenuFactor L f) ∧
      (IncProdRate menu → Sr2LayCore S L b wc) := by
  obtain ⟨K, hK⟩ := sr2la_kind_done S L hk hL hset har hF hlam hbd
  exact sr2la_core_of_kind hK (sr2lc_core_done K b wc (sr2la_setup_bounds hset))
end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section
namespace APSPResearch.Modular.SharedRows
/-- **W16(a).** -/
theorem sr2st_layout_affine_done : stub_pi% @sr2st_layout_affine.stmt := by
  intro S L b wc hk hL hset m har hF hlam hbd
  obtain ⟨menu, hmenu, hcore⟩ := sr2la_core S L b wc hk hL hset har hF hlam hbd
  exact ⟨menu, fun _ s hs f hf => sr2la_menuFactor_ok hL (hmenu s hs f hf), hcore⟩
end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section
namespace APSPResearch.Modular.SharedRows
theorem sr2lvkp_ram_done : stub_pi% @sr2lvkp_ram.stmt := by
  intro S L hL hset m har hF hlam hbd W hW hcap hproj
  obtain ⟨Pl, il, CL, KL, needL, hpl, hl⟩ := sr2lvkdk_lam hlam
  obtain ⟨QP⟩ := sr2lvkpa_pe_done S L hL hset har hF hlam hbd W hW hcap hproj
  obtain ⟨QF⟩ := sr2lvkpa_fr_done S L hL hset har hF hlam hbd W hW hcap hproj
  obtain ⟨QE⟩ := sr2lvkpa_ed_done S L hL hset har hF hlam hbd W hW hcap hproj
  obtain ⟨QT⟩ := sr2lvkpa_tu_done S L hL hset har hF hlam hbd W hW hcap hproj
  let I : Sr2lvkpaIn S L W m := ⟨Pl, il, CL, KL, needL, hpl, hl, QP, QF, QE, QT⟩
  exact ⟨{ ram := fun η hη hηm => (sr2lvkpaParts hL har I η hη hηm).kindRam m har
           cost := fun η hη hηm => sr2lvkpac_parts_cost hL har hbd I η hη hηm }⟩
end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section
namespace APSPResearch.Modular.SharedRows
/-- **The projected visible kind data** from the two halves. -/
theorem sr2lvkp_data_done : stub_pi% @sr2lvkp_data.stmt := by
  intro S L hL hset m har hF hlam hbd W hW hcap hproj
  obtain ⟨M, hMk, hMe⟩ := sr2lvkp_math_done S L hL hset har hF W hW hcap hproj
  obtain ⟨R⟩ := sr2lvkp_ram_done S L hL hset har hF hlam hbd W hW hcap hproj
  exact sr2lvkp_data_of_parts har (sr2lvkp_menu_ok L W) M (by rw [hMk, hMe]; exact R)
end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section
namespace APSPResearch.Modular.SharedRows
theorem sr2lvk_data_done (S : Sr2NodeSpec) (L : Sr2LaySpec) (hL : Sr2LaySpecOK S L)
    (hset : Sr2StepSetup S L) {m : ℕ} (har : Sr2Arity S m) (hF : Sr2StepFBound S) (hlam : Sr2LamImpl S L m) (hbd : Sr2DomBd S) (W : Fin L.nb → Sr2VisWord)
    (hW : ∀ j, Sr2VisCoreOK sr2LSlack sr2LBillCap (L.blk j) (W j))
    (hcap : ∀ j, min (W j).m (W j).f + (if (W j).o = 0 then 0 else
      min ((L.blk j).s.R - (W j).m) (W j).o) ≤ sr2stCrossCap (L.blk j)) :
    ∃ K : Sr2lcKindData S L, ∀ s ∈ K.menu, ∀ f ∈ s.1, Sr2lvcMenuFactor L W f := by
  by_cases h : ∀ j, (W j).proj = none
  · exact sr2lvkd_data_done S L hL hset har hF hlam hbd W hW hcap h
  · push_neg at h
    exact sr2lvkp_data_done S L hL hset har hF hlam hbd W hW hcap h
end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section
namespace APSPResearch.Modular.SharedRows
/-- **The generic visible core, engine part**: the visible kind data (`sr2lvk_data`,
ModSr2LayVisKind) through the shared layout core (`sr2lc_core`, ModSr2LayCoreStubs). -/
theorem sr2lvc_coreMenu (S : Sr2NodeSpec) (L : Sr2LaySpec) (b : ℕ → ℕ → List ℚ → ℚ)
    (wc : ℕ → ℕ → List ℕ → List ℕ → ℚ) (hL : Sr2LaySpecOK S L) (hset : Sr2StepSetup S L)
    {m : ℕ} (har : Sr2Arity S m) (hF : Sr2StepFBound S) (hlam : Sr2LamImpl S L m) (hbd : Sr2DomBd S)
    (W : Fin L.nb → Sr2VisWord) (hW : ∀ j, Sr2VisCoreOK sr2LSlack sr2LBillCap (L.blk j) (W j))
    (hcap : ∀ j, min (W j).m (W j).f + (if (W j).o = 0 then 0 else
      min ((L.blk j).s.R - (W j).m) (W j).o) ≤ sr2stCrossCap (L.blk j)) :
    ∃ menu : List (List IncFactor × ℕ), (∀ s ∈ menu, ∀ f ∈ s.1, Sr2lvcMenuFactor L W f) ∧
      (IncProdRate menu → Sr2LayCore S L b wc) := by
  obtain ⟨K, hK⟩ := sr2lvk_data_done S L hL hset har hF hlam hbd W hW hcap
  exact ⟨K.menu, hK, sr2lc_core_done K b wc (sr2lvc_widths hset)⟩
/-- **The generic visible core** (W16 visible / menu / fixed / terminal): a layout spec whose
blocks are visible words in the sense of `Sr2VisCoreOK` has its layout rate, for any intercepts
`b` and child orders `wc`. -/
theorem sr2lvc_core (S : Sr2NodeSpec) (L : Sr2LaySpec) (b : ℕ → ℕ → List ℚ → ℚ)
    (wc : ℕ → ℕ → List ℕ → List ℕ → ℚ) (hL : Sr2LaySpecOK S L) (hset : Sr2StepSetup S L)
    {m : ℕ} (har : Sr2Arity S m) (hF : Sr2StepFBound S) (hlam : Sr2LamImpl S L m) (hbd : Sr2DomBd S)
    (W : Fin L.nb → Sr2VisWord) (hW : ∀ j, Sr2VisCoreOK sr2LSlack sr2LBillCap (L.blk j) (W j))
    (hcap : ∀ j, min (W j).m (W j).f + (if (W j).o = 0 then 0 else
      min ((L.blk j).s.R - (W j).m) (W j).o) ≤ sr2stCrossCap (L.blk j))
    (hgate : Sr2VisGateOK L W) : Sr2LayoutRate S L b wc := by
  obtain ⟨menu, hmenu, hcore⟩ := sr2lvc_coreMenu S L b wc hL hset har hF hlam hbd W hW hcap
  exact ⟨menu, fun _ s hs f hf => sr2lvc_menuFactor_ok hW hgate (hmenu s hs f hf), hcore⟩
end APSPResearch.Modular.SharedRows

end
end

section

set_option lincert true
set_option omega.gen true
set_option omegadecide true
set_option ringshrink true
set_option linreal true
@[expose] public section
namespace APSPResearch.Modular.SharedRows
/-- **W16(c). Fixed-only visible layout.** -/
theorem sr2st_layout_fixed_done : stub_pi% @sr2st_layout_fixed.stmt := by
  intro S L b wc hk hL hset m har hF hlam hbd
  have hj : ∀ j, (L.blk j).lrec.kind = .fixed := fun j =>
    ((hL.kind j).resolve_right fun h => by rw [hk] at h; exact absurd h.1 (by decide)).trans hk
  refine sr2lvc_core S L b wc hL hset har hF hlam hbd (fun j => sr2lfWord (L.blk j))
    (fun j => (sr2lf_coreOK (hj j) (hL.blk j)).1) (fun j => ?_)
    (sr2lvc_gateOK_of_none fun j => (sr2lf_coreOK (hj j) (hL.blk j)).2)
  have h := hj j
  revert h
  unfold sr2lfWord sr2stCrossCap
  cases (L.blk j).lrec <;> simp [Sr2LayRec.kind, sr2lfOfFixed] <;>
    first | exact le_rfl | (intro h; split_ifs at h)
end APSPResearch.Modular.SharedRows

end
end

section

set_option lincert true
set_option omega.gen true
set_option omegadecide true
set_option ringshrink true
@[expose] public section
namespace APSPResearch.Modular.SharedRows
/-- **W16. Visible (unprojected) layout.** -/
theorem sr2st_layout_visible_done : stub_pi% @sr2st_layout_visible.stmt := by
  intro S L b wc hk hL hset m har hF hlam hbd
  refine sr2lvc_core S L b wc hL hset har hF hlam hbd (fun j => sr2lvVisWord (L.blk j)) (fun j => ?_)
    (fun j => ?_) ?_
  · obtain ⟨v, loss, hr, _⟩ := sr2lv_rec hk hL j
    exact sr2lv_coreOK hr (hL.blk j)
  · obtain ⟨v, loss, hr, _⟩ := sr2lv_rec hk hL j
    exact sr2lv_cap hr
  · apply sr2lvc_gateOK_of_none
    intro j
    obtain ⟨v, loss, hr, hp⟩ := sr2lv_rec hk hL j
    simp only [sr2lvVisWord, hr, Sr2VisWord.ofWord, hp]
/-- **Any spec of visible records** (projected or not, mixed freely) has its layout rate from the
core. -/
theorem sr2lv_rate_of_recs (S : Sr2NodeSpec) (L : Sr2LaySpec) (b : ℕ → ℕ → List ℚ → ℚ)
    (wc : ℕ → ℕ → List ℕ → List ℕ → ℚ) (hL : Sr2LaySpecOK S L) (hset : Sr2StepSetup S L)
    {m : ℕ} (har : Sr2Arity S m) (hF : Sr2StepFBound S) (hlam : Sr2LamImpl S L m) (hbd : Sr2DomBd S)
    (hrec : ∀ j, ∃ v loss, (L.blk j).lrec = .visible v loss) : Sr2LayoutRate S L b wc := by
  refine sr2lvc_core S L b wc hL hset har hF hlam hbd (fun j => sr2lvVisWord (L.blk j)) (fun j => ?_)
    (fun j => ?_) (sr2lv_gateOK hL hrec)
  · obtain ⟨v, loss, hr⟩ := hrec j
    exact sr2lv_coreOK hr (hL.blk j)
  · obtain ⟨v, loss, hr⟩ := hrec j
    exact sr2lv_cap hr
end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section
namespace APSPResearch.Modular.SharedRows
/-- **W16(b). Projected visible layout with a menu string.** -/
theorem sr2st_layout_menu_done : stub_pi% @sr2st_layout_menu.stmt := by
  intro S L b wc hk hL hset m har hF hlam hbd
  exact sr2lv_rate_of_recs S L b wc hL hset har hF hlam hbd (sr2lm_recs hk hL)
end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section
namespace APSPResearch.Modular.SharedRows
/-- **W16(f). Terminal formula layout.** -/
theorem sr2st_layout_terminal_done : stub_pi% @sr2st_layout_terminal.stmt := by
  intro S L b wc hk hL hset m har hF hlam hbd
  have hj : ∀ j, (L.blk j).lrec.kind = .terminal := fun j =>
    ((hL.kind j).resolve_right fun h => by rw [hk] at h; exact absurd h.1 (by decide)).trans hk
  refine sr2lvc_core S L b wc hL hset har hF hlam hbd (fun j => sr2ltWord (L.blk j))
    (fun j => (sr2lt_coreOK (hj j) (hL.blk j)).1) (fun j => ?_)
    (sr2lvc_gateOK_of_none fun j => (sr2lt_coreOK (hj j) (hL.blk j)).2)
  have h := hj j
  revert h
  unfold sr2ltWord sr2stCrossCap
  cases (L.blk j).lrec <;> simp [Sr2LayRec.kind, Sr2VisWord.ofWord] <;>
    first | exact le_rfl | (intro h; split_ifs at h)
end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section
namespace APSPResearch.Modular.SharedRows
/-- Dispatch on the layout kind. -/
theorem sr2st_layout_of_kind {S : Sr2NodeSpec} {L : Sr2LaySpec} (b : ℕ → ℕ → List ℚ → ℚ)
    (wc : ℕ → ℕ → List ℕ → List ℕ → ℚ) (hL : Sr2LaySpecOK S L) (hset : Sr2StepSetup S L)
    {m : ℕ} (har : Sr2Arity S m) (hF : Sr2StepFBound S) (hlam : Sr2LamImpl S L m) (hbd : Sr2DomBd S) :
    Sr2LayoutRate S L b wc := by
  cases hk : L.kind
  · exact sr2st_layout_affine_done S L b wc hk hL hset har hF hlam hbd
  · exact sr2st_layout_visible_done S L b wc hk hL hset har hF hlam hbd
  · exact sr2st_layout_menu_done S L b wc hk hL hset har hF hlam hbd
  · exact sr2st_layout_fixed_done S L b wc hk hL hset har hF hlam hbd
  · exact sr2st_layout_nested_done S L b wc hk hL hset har hF hlam hbd
  · exact sr2st_layout_terminal_done S L b wc hk hL hset har hF hlam hbd
/-- **C3: the generic step.** One product level, given the kids' node rates, the
incidence-product native and the six-cone bridge, gives the parent's node rate. -/
theorem sr2st_step_rate {S : Sr2NodeSpec} {n : ℕ} {kids : Fin n → Sr2NodeSpec}
    (D : Sr2StepData S kids) (hk : ∀ i, SrNodeRate2 (kids i)) (hI : Sr2IncProdOK)
    (hS : Sr2SixConeOK) : SrNodeRate2 S := by
  obtain ⟨menu, hmenu, hcore⟩ :=
    sr2st_layout_of_kind D.b (sr2stWc kids D.route) D.hL D.hsetup D.har D.hFle D.hlam D.hbd
  have hIP : IncProdRate menu := hI menu (hmenu hS)
  exact sr2st_node_of_band_done D.har D.hspec D.hsetup D.hFle D.hbd <|
    sr2st_band_of_cap_done D.har D.hspec D.hsetup D.hFle D.hbd <|
    sr2st_cap_of_tally_done D.har D.hspec D.hsetup D.hFle D.hbd <| sr2st_tally_of_layout_done D.har D.hL D.hsetup (hcore hIP)
      (sr2st_corr_of_kids_done D.hL D.hsetup D.hret D.hroute D.himpl D.har D.hkar D.hkspec hk D.hbd D.hkbd)
/-- The step obligation of `Sr2SchedTree.OK` (`.step S n kids`) from step data on the kids'
specs. -/
theorem sr2st_stepOK {S : Sr2NodeSpec} {n : ℕ} {kids : Fin n → Sr2SchedTree}
    (D : Sr2StepData S fun i => (kids i).spec) :
    (∀ i : Fin n, SrNodeRate2 (kids i).spec) → Sr2IncProdOK → Sr2SixConeOK → SrNodeRate2 S :=
  sr2st_step_rate D
/-- A step node is OK once its step data is given and its kids are OK. -/
theorem sr2st_tree_step_ok {S : Sr2NodeSpec} {n : ℕ} {kids : Fin n → Sr2SchedTree}
    (D : Sr2StepData S fun i => (kids i).spec) (hk : ∀ i, (kids i).OK) :
    (Sr2SchedTree.step S n kids).OK :=
  ⟨sr2st_stepOK D, hk⟩
end APSPResearch.Modular.SharedRows

end
end

section

set_option lincert true
set_option omega.gen true
set_option omegadecide true
set_option ringshrink true
set_option linreal true
@[expose] public section
namespace APSPResearch.Modular.SharedRows
section
variable {P : Sr2fthPair}
theorem sr2fth_TTree_OK (H : Sr2fthPairOK P) (hN : Sr2fthNum P) (hcap : Sr2CapBridgeOK) :
    (sr2fthTTree P).OK :=
  sr2st_tree_step_ok (kids := sr2fthTKids P) (sr2fthTData H hN hcap) fun i => by
    fin_cases i; exact sr2fth_termLeaf_direct H
theorem sr2fth_VTree_OK (H : Sr2fthPairOK P) (hbig : Sr2fthBig P) (hN : Sr2fthNum P)
    (hcap : Sr2CapBridgeOK) {a : Fin 2 → ℕ} (ha : Sr2fthComb P a) : (sr2fthVTree P a).OK :=
  sr2st_tree_step_ok (kids := sr2fthVKids P) (sr2fthVData H hbig hN hcap ha) fun i => by
    fin_cases i
    · exact sr2fth_TTree_OK H hN hcap
    · exact sr2fth_VLeaf_direct H hbig
end
section
variable {f : Fin 6} {grouped : Bool} {a0 a1 : Sr2HighAnchor} {Pp : ℕ → Sr2fthPair} {np : ℕ}
/-- Facts of every root kid: arity, exponent program, bounded domain, OK tree. -/
theorem sr2fth_rootKid_facts (H : Sr2fthRootFam f grouped a0 a1 Pp np) (hcap : Sr2CapBridgeOK)
    (hN : ∀ p < np, Sr2fthNum (Pp p)) (hnp : 0 < np) {Kb : ℕ} (i : Fin (sr2fthNK np Kb + 1)) :
    (∃ m, Sr2Arity (sr2fthRootKid Pp Kb i.val).spec m ∧
      Sr2SpecImpl (sr2fthRootKid Pp Kb i.val).spec m) ∧
    Sr2DomBd (sr2fthRootKid Pp Kb i.val).spec ∧ (sr2fthRootKid Pp Kb i.val).OK := by
  have hM : 1 ≤ np * (Kb * Kb + 1) := Nat.mul_pos hnp (by positivity)
  have hi : i.val < np * (Kb * Kb + 1) := by
    have h := i.isLt; unfold sr2fthNK at h; omega
  have hp : i.val / (Kb * Kb + 1) < np := by
    rw [Nat.div_lt_iff_lt_mul (by positivity : 0 < Kb * Kb + 1)]; exact hi
  have PH := H.pair _ hp
  unfold sr2fthRootKid
  split_ifs with h1 h2
  · exact ⟨⟨2, sr2fth_RL_arity _, sr2fth_RL_specImpl PH⟩, sr2fth_RL_domBd PH,
      sr2fth_rootLeaf_direct PH (H.big _ hp)⟩
  · exact ⟨⟨3, sr2fth_V_arity _ _, sr2fth_V_specImpl PH _⟩, sr2fth_V_domBd PH _,
      sr2fth_VTree_OK PH (H.big _ hp) (hN _ hp) hcap h2⟩
  · exact ⟨⟨0, sr2fth_E_arity 0, sr2fth_E_specImpl 0⟩, sr2fth_E_domBd, sr2fth_E_direct⟩
/-- Step data of the nested root. -/
noncomputable def sr2fthRootData (H : Sr2fthRootFam f grouped a0 a1 Pp np)
    (hcap : Sr2CapBridgeOK) (hN : ∀ p < np, Sr2fthNum (Pp p)) (hnp : 0 < np) {Kb : ℕ}
    (hK : ∀ p < np, ∀ j, (Pp p).nr j ≤ Kb + 1)
    (hrc : Sr2fthCross (sr2fthRootL grouped a0 a1 Pp np)) :
    Sr2StepData (sr2fsFamSpec f)
      fun i : Fin (sr2fthNK np Kb + 1) => (sr2fthRootKid Pp Kb i.val).spec where
  L := sr2fthRootL grouped a0 a1 Pp np
  hL := sr2fth_root_laySpecOK H hrc
  hsetup := sr2fth_root_setup H
  b := sr2fthRootB grouped a0 a1 Pp np
  hret := sr2fth_root_ret H
  route := sr2frRoute (sr2fthRootRT Pp np Kb).homT
  hroute := sr2fth_root_routeOK H hK
  himpl := sr2fr_routeImpl _
  m := 1
  har := sr2fth_fam_arity f
  kar := fun i => Classical.choose (sr2fth_rootKid_facts H hcap hN hnp i).1
  hkar := fun i => (Classical.choose_spec (sr2fth_rootKid_facts H hcap hN hnp i).1).1
  hspec := sr2fth_fam_specImpl f
  hlam := sr2fl_root_lamImpl (sr2fth_root_laySpecOK H hrc)
  hkspec := fun i => (Classical.choose_spec (sr2fth_rootKid_facts H hcap hN hnp i).1).2
  hbd := sr2fth_fam_domBd f
  hkbd := fun i => (sr2fth_rootKid_facts H hcap hN hnp i).2.1
  hFle := sr2fth_root_Fle f
/-- **A high family tree is OK** from the root facts and the per-pair numeric facts. -/
theorem sr2fth_famTreeOK (H : Sr2fthRootFam f grouped a0 a1 Pp np) (hcap : Sr2CapBridgeOK)
    (hN : ∀ p < np, Sr2fthNum (Pp p)) (hnp : 0 < np) {Kb : ℕ}
    (hK : ∀ p < np, ∀ j, (Pp p).nr j ≤ Kb + 1) (hrc : Sr2fthCross (sr2fthRootL grouped a0 a1 Pp np)) : Sr2FamTreeOK f :=
  ⟨.step (sr2fsFamSpec f) (sr2fthNK np Kb + 1) fun i => sr2fthRootKid Pp Kb i.val, rfl,
    sr2st_tree_step_ok (kids := fun i => sr2fthRootKid Pp Kb i.val)
      (sr2fthRootData H hcap hN hnp hK hrc) fun i => (sr2fth_rootKid_facts H hcap hN hnp i).2.2⟩
end
end APSPResearch.Modular.SharedRows

end
end

section

set_option lincert true
set_option omega.gen true
set_option omegadecide true
set_option ringshrink true
set_option linreal true
@[expose] public section
namespace APSPResearch.Modular.SharedRows
open Finset
section LN
variable {L : Sr2LaySpec}
/-- **An LN node is an OK tree.** -/
theorem sr2ftm_LN_treeOK {dom : List ℚ → Prop} {L : Sr2LaySpec} {m : ℕ}
    {lamE : Fin L.nb → Sr2fteE} (H : Sr2ftmLN L) (hcap : Sr2CapBridgeOK)
    (hlam : Sr2ftmLamE dom L m lamE) (hc : ∀ xs, dom xs → Sr2ftConvex (L.lam xs))
    (hbd : Sr2DomBd (sr2ftSpec dom L)) (hF : ∀ j, sr2fsF (L.blk j).s ≤ 3) :
    (sr2ftmLNTree dom L m).OK := by
  have hL := sr2ft_laySpecOK (dom := dom) (H.blocksOK hcap) hc
  have har : ∀ xs, dom xs → xs.length = m := fun xs hx => (hlam xs hx).1
  have hkids : (fun i => (![Sr2SchedTree.direct (sr2ftmDcl m (sr2ftSpec dom L) L 0)] i).spec) =
      ![sr2ftmDcl m (sr2ftSpec dom L) L 0] := by
    funext i; fin_cases i; rfl
  refine sr2st_tree_step_ok (kids := ![.direct (sr2ftmDcl m (sr2ftSpec dom L) L 0)])
    { L := L
      hL := hL
      hsetup := H.setup hc
      b := sr2ftmB L
      hret := sr2ftm_ret L
      route := sr2ftmLNRoute m L.nb
      hroute := by rw [hkids]; exact H.routeOK hc har
      himpl := sr2fr_routeImpl _
      m := m
      har := (sr2ftmSpecE hlam).arity
      kar := fun _ => m + 1
      hkar := fun i => by fin_cases i; exact sr2ftm_dcl_arity m _ L 0
      hspec := (sr2ftmSpecE hlam).specImpl hbd
      hlam := sr2fte_lamImpl lamE hbd hL fun xs hx j =>
        (hlam xs hx).2 (sr2fsRho xs) (fun _ _ => rfl) j
      hkspec := fun i => by
        fin_cases i; exact sr2ftm_dcl_specImpl hlam 0 (sr2ftm_dcl_domBd' hc hbd)
      hbd := hbd
      hkbd := fun i => by fin_cases i; exact sr2ftm_dcl_domBd' hc hbd
      hFle := sr2ftm_Fle hc hF } fun i => ?_
  fin_cases i; exact sr2ftm_dcl_direct m _ L 0
end LN
end APSPResearch.Modular.SharedRows

end
end

section

set_option lincert true
set_option omega.gen true
set_option omegadecide true
set_option ringshrink true
set_option linreal true
@[expose] public section
namespace APSPResearch.Modular.SharedRows
open Finset
section
variable {dom : List ℚ → Prop} {L : Sr2LaySpec} {D : Sr2ftfxD L} {m : ℕ}
end
section
variable {dom : List ℚ → Prop} {L : Sr2LaySpec} {D : Sr2ftfxD L} {m : ℕ}
  {lamE : Fin L.nb → Sr2fteE}
theorem Sr2ftfxFacts.treeOK (H : Sr2ftfxFacts dom L D m lamE) (hcap : Sr2CapBridgeOK) :
    (sr2ftfxNTree dom L D m).OK := by
  have hbdS : Sr2DomBd (sr2ftSpec dom L) := H.bd
  have hKlam := sr2ftfx_lamE H.grid H.conv H.lam (D := D)
  have hKbd : Sr2DomBd (sr2ftSpec (sr2ftfxDom L D m dom) (sr2ftfxL L D m)) :=
    sr2ftfx_domBd H.conv H.bd
  have hkids : (fun i => (![sr2ftmLNTree (sr2ftfxDom L D m dom) (sr2ftfxL L D m) (m + L.nb),
      Sr2SchedTree.direct (sr2ftmDcl m (sr2ftSpec dom L) L 0)] i).spec) =
      ![sr2ftSpec (sr2ftfxDom L D m dom) (sr2ftfxL L D m), sr2ftmDcl m (sr2ftSpec dom L) L 0] := by
    funext i; fin_cases i <;> rfl
  refine sr2st_tree_step_ok
    (kids := ![sr2ftmLNTree (sr2ftfxDom L D m dom) (sr2ftfxL L D m) (m + L.nb),
      .direct (sr2ftmDcl m (sr2ftSpec dom L) L 0)])
    { L := L
      hL := H.hL
      hsetup := H.setup
      b := sr2ftmB L
      hret := sr2ftm_ret L
      route := sr2frRoute (sr2ftfxRT lamE (fun j => D.top j - (L.blk j).s.G) m L.nb D.sw).homT
      hroute := by rw [hkids]; exact H.routeOK
      himpl := sr2fr_routeImpl _
      m := m
      har := (sr2ftmSpecE H.lam).arity
      kar := ![m + L.nb, m + 1]
      hkar := fun i => by
        fin_cases i
        · exact (sr2ftmSpecE hKlam).arity
        · exact sr2ftm_dcl_arity m _ L 0
      hspec := (sr2ftmSpecE H.lam).specImpl hbdS
      hlam := sr2fte_lamImpl lamE hbdS H.hL fun xs hx j =>
        (H.lam xs hx).2 (sr2fsRho xs) (fun _ _ => rfl) j
      hkspec := fun i => by
        fin_cases i
        · exact (sr2ftmSpecE hKlam).specImpl hKbd
        · exact sr2ftm_dcl_specImpl H.lam 0 (sr2ftm_dcl_domBd' H.conv hbdS)
      hbd := hbdS
      hkbd := fun i => by
        fin_cases i
        · exact hKbd
        · exact sr2ftm_dcl_domBd' H.conv hbdS
      hFle := sr2ftm_Fle H.conv H.F } fun i => ?_
  fin_cases i
  · refine sr2ftm_LN_treeOK H.LN hcap hKlam (fun ys hy => sr2ftfx_convex H.grid H.conv hy) hKbd
      fun i => ?_
    refine Fin.addCases (fun k => ?_) (fun j => ?_) i
    · refine Fin.addCases (fun j => ?_) (fun j => ?_) k
      · simp only [Fin.append_left]; exact H.FG j
      · simp only [Fin.append_left, Fin.append_right]; exact H.FM j
    · simp only [Fin.append_right]; exact H.FT j
  · exact sr2ftm_dcl_direct m _ L 0
end
end APSPResearch.Modular.SharedRows

end
end

section

set_option lincert true
set_option omega.gen true
set_option omegadecide true
set_option ringshrink true
set_option linreal true
@[expose] public section
namespace APSPResearch.Modular.SharedRows
open Finset
section
variable (pw : ℚ × ℚ) (inner : Sr2Inner) (a0 a1 : Sr2TurnAnchor) (sg0 sg1 : Sr2fttSegT)
  (fw : Fin 4 → Sr2FixedWord)
end
section
variable {pw : ℚ × ℚ} {inner : Sr2Inner} {a0 a1 : Sr2TurnAnchor} {sg0 sg1 : Sr2fttSegT}
  {fw : Fin 4 → Sr2FixedWord}
/-- **A fixed segment is an OK tree.** -/
theorem Sr2ftfxH.treeOK (H : Sr2ftfxH pw inner a0 a1 sg0 sg1 fw) (hcap : Sr2CapBridgeOK) :
    (sr2ftfxTree pw inner a0 a1 sg0 sg1 fw).OK :=
  (H.facts hcap).treeOK hcap
end
end APSPResearch.Modular.SharedRows

end
end

section

set_option lincert true
set_option omega.gen true
set_option omegadecide true
set_option ringshrink true
set_option linreal true
@[expose] public section
namespace APSPResearch.Modular.SharedRows
open Finset Sr2fteE
section
variable {a0 a1 : Sr2TurnAnchor} {br : List Sr2Mode} {n : ℕ}
end
section
variable {f : Fin 6} {pw : ℚ × ℚ} {br : List Sr2Mode} {inner : Sr2Inner}
  {a0 a1 : Sr2TurnAnchor}
end
section
variable {f : Fin 6} {pw : ℚ × ℚ} {br : List Sr2Mode} {inner : Sr2Inner}
  {a0 a1 : Sr2TurnAnchor} {n : ℕ}
/-- **A turn family has an OK tree** once each of its `n` segments has one. -/
theorem sr2ftr_famTreeOK (hcap : Sr2CapBridgeOK) (hk : (srCert2Fam f).kind = .turn pw br inner a0 a1)
    (H : Sr2ftTurnFam f pw br inner a0 a1) (hn : br.length = n)
    (hcross : ∀ j, ((sr2ftTurnRootL pw a0 a1).blk j).s.G +
      sr2stCrossCap ((sr2ftTurnRootL pw a0 a1).blk j) + sr2LSlack ≤
        ((sr2ftTurnRootL pw a0 a1).blk j).s.A)
    (T : Fin n → Sr2SchedTree)
    (hT : ∀ j : Fin n, (T j).spec = sr2fttSegSpec pw inner a0 a1 (sr2fttSg a0 br j)
      (sr2fttSg a1 br j) ∧ (T j).OK) : Sr2FamTreeOK f := by
  have _ := hcap
  let kids : Fin (n + 1) → Sr2SchedTree := fun i =>
    if h : i.val < n then T ⟨i, h⟩ else .direct (sr2fttTailSpec f a0 a1)
  have hks : (fun i => (kids i).spec) = sr2ftrKids f pw inner a0 a1 br n := by
    funext i
    simp only [kids, sr2ftrKids]
    split_ifs with h
    · exact (hT _).1
    · rfl
  have hL := sr2ft_turnRoot_laySpecOK H hcross
  have h01 : a1.x - a0.x ≠ 0 := by have := H.lt; rw [H.x0, H.x1]; linarith
  have Hseg : ∀ i : Fin (n + 1), i.val < n →
      Sr2fttSegH pw inner a0 a1 (sr2fttSg a0 br i) (sr2fttSg a1 br i) :=
    fun i h => sr2ftt_segH hk H (by omega)
  let D : Sr2StepData (sr2fsFamSpec f) (sr2ftrKids f pw inner a0 a1 br n) :=
    { L := sr2ftTurnRootL pw a0 a1
      hL := hL
      hsetup := sr2ft_turnRoot_setup H
      b := sr2fttB (sr2ftTurnRootL pw a0 a1)
      hret := sr2ftt_ret fun xs hx => by
        obtain ⟨x, rfl, -⟩ := hx; exact (sr2ft_turnRoot_interp H x).2.2
      route := sr2frRoute (sr2ftrChain a0 a1 br n n 0).homT
      hroute := sr2ftr_routeOK hk H hn
      himpl := sr2fr_routeImpl _
      m := 1
      har := sr2fth_fam_arity f
      kar := fun _ => 2
      hkar := fun i => by
        unfold sr2ftrKids
        split_ifs with h
        · exact (sr2ftmSpecE (sr2ftsg_lamE (Hseg i h))).arity
        · exact (sr2ftrTailE H).arity
      hspec := sr2fth_fam_specImpl f
      hlam := sr2fte_lamImpl (sr2ftrLamE a0 a1) (sr2fth_fam_domBd f) hL fun xs hx j => by
        obtain ⟨x, rfl, -⟩ := hx
        have dT : (sr2ftsgT a0 a1).Df (sr2fsRho [x]) := ⟨⟨trivial, trivial⟩, trivial, h01⟩
        fin_cases j
        · exact ⟨⟨trivial, dT⟩, rfl⟩
        · exact ⟨dT, rfl⟩
      hkspec := fun i => by
        unfold sr2ftrKids
        split_ifs with h
        · exact (sr2ftmSpecE (sr2ftsg_lamE (Hseg i h))).specImpl (sr2ftsg_domBd (Hseg i h))
        · exact (sr2ftrTailE H).specImpl (sr2ftr_tail_domBd f a0 a1)
      hbd := sr2fth_fam_domBd f
      hkbd := fun i => by
        unfold sr2ftrKids
        split_ifs with h
        · exact sr2ftsg_domBd (Hseg i h)
        · exact sr2ftr_tail_domBd f a0 a1
      hFle := sr2fth_root_Fle f }
  refine ⟨.step (sr2fsFamSpec f) (n + 1) kids, rfl, sr2st_tree_step_ok (hks ▸ D) fun i => ?_⟩
  simp only [kids]
  split_ifs with h
  · exact (hT _).2
  · exact sr2ftt_tail_direct H
end
end APSPResearch.Modular.SharedRows

end
end

section

set_option lincert true
set_option omega.gen true
set_option omegadecide true
set_option ringshrink true
set_option linreal true
@[expose] public section
namespace APSPResearch.Modular.SharedRows
open Finset
section
variable (L : Sr2LaySpec) (D : Sr2ftpD L) (m : ℕ)
end
section
variable {L : Sr2LaySpec} {D : Sr2ftpD L} {m : ℕ}
/-- **A pair layout is an OK tree.** -/
theorem sr2ftp_treeOK {dom : List ℚ → Prop} {lamE : Fin L.nb → Sr2fteE}
    (HN : Sr2ftmLN (sr2ftpL L D m)) (hcap : Sr2CapBridgeOK) (hlam : Sr2ftmLamE dom L m lamE)
    (hc : ∀ xs, dom xs → Sr2ftConvex (L.lam xs))
    (hbd : ∃ B : ℚ, ∀ xs, dom xs → ∀ x ∈ xs, x ≤ B)
    (hF0 : ∀ j, sr2fsF (D.b0 j).s ≤ 3) (hF1 : ∀ j, sr2fsF (D.b1 j).s ≤ 3) :
    (sr2ftpTree L D m dom).OK := by
  refine sr2ftm_LN_treeOK HN hcap (sr2ftp_lamE hlam) (fun ys hy => sr2ftp_convex hc hy)
    (sr2ftp_domBd hc hbd) fun i => ?_
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp only [sr2ftpL, Fin.append_left]; exact hF0 j
  · simp only [sr2ftpL, Fin.append_right]; exact hF1 j
end
end APSPResearch.Modular.SharedRows

end
end

section

set_option lincert true
set_option omega.gen true
set_option omegadecide true
set_option ringshrink true
set_option linreal true
@[expose] public section
namespace APSPResearch.Modular.SharedRows
open Finset
section
variable {dom : List ℚ → Prop} {L : Sr2LaySpec} {D : Sr2ftpD L} {m : ℕ}
end
section
variable {dom : List ℚ → Prop} {L : Sr2LaySpec} {D : Sr2ftpD L} {m : ℕ}
  {lamE : Fin L.nb → Sr2fteE} {q : Fin L.nb → ℚ}
theorem Sr2ftmdFacts.treeOK (H : Sr2ftmdFacts dom L D m lamE q) (hcap : Sr2CapBridgeOK) :
    (sr2ftmdTree dom L D m).OK := by
  have hbdS : Sr2DomBd (sr2ftSpec dom L) := H.bd
  have hkids : (fun i => (![sr2ftpTree L D m dom,
      Sr2SchedTree.direct (sr2ftmDcl m (sr2ftSpec dom L) L 0)] i).spec) =
      ![sr2ftSpec (sr2ftpDom L D m dom) (sr2ftpL L D m), sr2ftmDcl m (sr2ftSpec dom L) L 0] := by
    funext i; fin_cases i <;> rfl
  refine sr2st_tree_step_ok (kids := ![sr2ftpTree L D m dom, .direct (sr2ftmDcl m (sr2ftSpec dom L) L 0)])
    { L := L
      hL := H.hL
      hsetup := H.setup
      b := sr2ftmB L
      hret := sr2ftm_ret L
      route := sr2frRoute (sr2ftmdRT lamE q m L.nb D.sw).homT
      hroute := by rw [hkids]; exact H.routeOK
      himpl := sr2fr_routeImpl _
      m := m
      har := (sr2ftmSpecE H.lam).arity
      kar := ![m + 1, m + 1]
      hkar := fun i => by
        fin_cases i
        · exact (sr2ftmSpecE (sr2ftp_lamE (D := D) H.lam)).arity
        · exact sr2ftm_dcl_arity m _ L 0
      hspec := (sr2ftmSpecE H.lam).specImpl hbdS
      hlam := sr2fte_lamImpl lamE hbdS H.hL fun xs hx j =>
        (H.lam xs hx).2 (sr2fsRho xs) (fun _ _ => rfl) j
      hkspec := fun i => by
        fin_cases i
        · exact (sr2ftmSpecE (sr2ftp_lamE (D := D) H.lam)).specImpl (sr2ftp_domBd H.conv H.bd)
        · exact sr2ftm_dcl_specImpl H.lam 0 (sr2ftm_dcl_domBd' H.conv hbdS)
      hbd := hbdS
      hkbd := fun i => by
        fin_cases i
        · exact sr2ftp_domBd H.conv H.bd
        · exact sr2ftm_dcl_domBd' H.conv hbdS
      hFle := sr2ftm_Fle H.conv H.F } fun i => ?_
  fin_cases i
  · exact sr2ftp_treeOK H.LN hcap H.lam H.conv H.bd H.F0 H.F1
  · exact sr2ftm_dcl_direct m _ L 0
end
end APSPResearch.Modular.SharedRows

end
end

section

set_option lincert true
set_option omega.gen true
set_option omegadecide true
set_option ringshrink true
set_option linreal true
@[expose] public section
namespace APSPResearch.Modular.SharedRows
open Finset Sr2fteE
section
variable (a0 a1 : Sr2TurnAnchor) (sg0 sg1 : Sr2fttSegT)
end
section
variable {pw : ℚ × ℚ} {inner : Sr2Inner} {a0 a1 : Sr2TurnAnchor} {sg0 sg1 : Sr2fttSegT}
/-- **A last segment is an OK tree** (a node of last products). -/
theorem sr2ftsg_last_treeOK (hcap : Sr2CapBridgeOK) (H : Sr2fttSegH pw inner a0 a1 sg0 sg1)
    (hterm : sg0.2.2.1.term = .last)
    (hcross : ∀ j, ((sr2fttSegL pw inner a0 a1 sg0 sg1).blk j).s.G +
      sr2stCrossCap ((sr2fttSegL pw inner a0 a1 sg0 sg1).blk j) + sr2LSlack ≤
        ((sr2fttSegL pw inner a0 a1 sg0 sg1).blk j).s.A)
    (hF : ∀ j, sr2fsF ((sr2fttSegL pw inner a0 a1 sg0 sg1).blk j).s ≤ 3) :
    (sr2ftmLNTree (sr2fttSegDom a0 a1 sg0 sg1) (sr2fttSegL pw inner a0 a1 sg0 sg1) 2).OK := by
  have HN : Sr2ftmLN (sr2fttSegL pw inner a0 a1 sg0 sg1) := by
    refine ⟨show 0 < 4 by norm_num, by simp [hterm, sr2fttKind], by simp [hterm, sr2fttNp],
      fun _ => by simp [hterm, sr2fttNAlt], fun j => by simp [hterm, sr2fttNAlt], fun j => ?_,
      fun j => (H.facts j).sub, hcross⟩
    have hl := H.logs j
    rw [hterm] at hl
    obtain ⟨ww, vv, hw⟩ := sr2ftsg_last_word hl
    rw [sr2ftsg_blk, hw]
    exact ⟨vv, rfl⟩
  exact sr2ftm_LN_treeOK HN hcap (sr2ftsg_lamE H) (sr2ftt_segL_convex H) (sr2ftsg_domBd H) hF
end
section
variable {pw : ℚ × ℚ} {inner : Sr2Inner} {a0 a1 : Sr2TurnAnchor} {sg0 sg1 : Sr2fttSegT}
variable {mw : Fin 4 → Sr2MaskedWord}
/-- **A masked segment is an OK tree.** -/
theorem Sr2ftsgMH.treeOK (H : Sr2ftsgMH pw inner a0 a1 sg0 sg1 mw) (hcap : Sr2CapBridgeOK) :
    (sr2ftmdTree (sr2fttSegDom a0 a1 sg0 sg1) (sr2fttSegL pw inner a0 a1 sg0 sg1)
      (sr2ftsgMD pw inner a0 a1 sg0 sg1 mw) 2).OK :=
  (H.facts hcap).treeOK hcap
end
end APSPResearch.Modular.SharedRows

end
end

section

set_option lincert true
set_option omega.gen true
set_option omegadecide true
set_option ringshrink true
set_option linreal true
@[expose] public section
namespace APSPResearch.Modular.SharedRows
open Finset Sr2fteE
section
variable {pw : ℚ × ℚ} {inner : Sr2Inner} {a0 a1 : Sr2TurnAnchor} {sg0 sg1 : Sr2fttSegT}
variable {vw : Fin 4 → Sr2ftvsW}
/-- **A visible segment is an OK tree.** -/
theorem Sr2ftvsH.treeOK (H : Sr2ftvsH pw inner a0 a1 sg0 sg1 vw) (hcap : Sr2CapBridgeOK) :
    (sr2ftmdTree (sr2fttSegDom a0 a1 sg0 sg1) (sr2fttSegL pw inner a0 a1 sg0 sg1)
      (sr2ftvsD pw inner a0 a1 sg0 sg1 vw) 2).OK :=
  (H.facts hcap).treeOK hcap
end
end APSPResearch.Modular.SharedRows

end
end

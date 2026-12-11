import Submission.M100
import Submission.M128
import Submission.M32
import Submission.M37
import Submission.M4
import Submission.M6
import Submission.M77
import Submission.M85
import Submission.M91
import Submission.M97
import Submission.M98

set_option autoImplicit true
set_option maxHeartbeats 800000

/-! ### merged from `FrontierH2_Q3_RowKeyAreaProof` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3: the row-key area, proof
-/

set_option linter.style.haveILetI false
set_option maxHeartbeats 1600000

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

/-- `a+1 ≤ W` for every menu entry. -/
theorem h2q3rka_aW (M : H2MMenu) (π : Fin M.entries.length) :
    (M.entries.get π).base.a+1 ≤ (M.entries.get π).base.W := by
  set e := M.entries.get π with he
  obtain ⟨t, -, hi, hk, -, hrk, hr, -⟩ := h2q3cc_tile M π
  rw [← he] at hi hk hrk hr
  have hk1 : (1 : ℝ) < e.base.k := by exact_mod_cast e.base.hk
  have h1 : (t.rows : ℝ)*e.base.k ≤ e.base.rank := by
    rw [hi]; exact_mod_cast e.base.hLeft
  have h2 : (t.rows : ℝ)*e.base.k ≤ (e.base.k : ℝ)^e.base.W := h1.trans e.base.hRank
  rw [hr, hk] at h2
  have h3 : (e.base.k : ℝ)^(e.base.a+1) ≤ (e.base.k : ℝ)^e.base.W := by
    rw [Real.rpow_add (by linarith), Real.rpow_one]; exact h2
  exact (Real.rpow_le_rpow_left_iff hk1).1 h3

/-- The per-group arithmetic. -/
theorem h2q3rka_group (R C κ : ℕ) (hκ : 1 ≤ κ) (hC : 0 < C) (a b W X : ℝ) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (haW : a+1 ≤ W) (hX : 1 ≤ X) :
    (R : ℝ)*κ*X ≤ 2*(((R ⌈/⌉ ⌊(κ : ℝ)^a⌋₊)*(C ⌈/⌉ ⌊(κ : ℝ)^b⌋₊)*
      ⌊X*(κ : ℝ)^W⌋₊ : ℕ) : ℝ) := by
  have hκR : (1 : ℝ) ≤ κ := by exact_mod_cast hκ
  have hpa := h2q3ctp_floor_pos κ hκ a ha
  have hpb := h2q3ctp_floor_pos κ hκ b hb
  have h1 : R ≤ ⌊(κ : ℝ)^a⌋₊*(R ⌈/⌉ ⌊(κ : ℝ)^a⌋₊) := (ceilDiv_le_iff_le_mul hpa).1 le_rfl
  have h2 : C ≤ ⌊(κ : ℝ)^b⌋₊*(C ⌈/⌉ ⌊(κ : ℝ)^b⌋₊) := (ceilDiv_le_iff_le_mul hpb).1 le_rfl
  have hc2 : 1 ≤ (C ⌈/⌉ ⌊(κ : ℝ)^b⌋₊) := by
    by_contra h
    have : (C ⌈/⌉ ⌊(κ : ℝ)^b⌋₊) = 0 := by omega
    rw [this] at h2; omega
  set c1 := (R ⌈/⌉ ⌊(κ : ℝ)^a⌋₊) with hc1
  set c2 := (C ⌈/⌉ ⌊(κ : ℝ)^b⌋₊) with hc2'
  have hRR : (R : ℝ) ≤ (κ : ℝ)^a*c1 := by
    have : (R : ℝ) ≤ ⌊(κ : ℝ)^a⌋₊*c1 := by exact_mod_cast h1
    exact this.trans (mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity)) (by positivity))
  have hκa : (1 : ℝ) ≤ (κ : ℝ)^a := Real.one_le_rpow hκR ha
  have hKW : (κ : ℝ)^a*κ ≤ (κ : ℝ)^W := by
    calc (κ : ℝ)^a*κ = (κ : ℝ)^(a+1) := by rw [Real.rpow_add (by linarith), Real.rpow_one]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hκR haW
  have hXW : 1 ≤ X*(κ : ℝ)^W := by
    have : (1 : ℝ) ≤ (κ : ℝ)^W := Real.one_le_rpow hκR (by linarith)
    nlinarith
  have hf1 : 1 ≤ ⌊X*(κ : ℝ)^W⌋₊ := Nat.floor_pos.2 hXW
  have hf2 : X*(κ : ℝ)^W < ⌊X*(κ : ℝ)^W⌋₊+1 := Nat.lt_floor_add_one _
  have hf1R : (1 : ℝ) ≤ ⌊X*(κ : ℝ)^W⌋₊ := by exact_mod_cast hf1
  have hc1R : (0 : ℝ) ≤ c1 := by positivity
  have hc2R : (1 : ℝ) ≤ c2 := by exact_mod_cast hc2
  push_cast
  have hX0 : 0 ≤ X := by linarith
  calc (R : ℝ)*κ*X ≤ ((κ : ℝ)^a*c1)*κ*X := by gcongr
    _ = c1*(X*((κ : ℝ)^a*κ)) := by ring
    _ ≤ c1*(X*(κ : ℝ)^W) := by gcongr
    _ ≤ c1*(2*⌊X*(κ : ℝ)^W⌋₊) := mul_le_mul_of_nonneg_left (by linarith) hc1R
    _ ≤ 2*((c1*c2)*⌊X*(κ : ℝ)^W⌋₊) := by
        have : (0 : ℝ) ≤ c1*⌊X*(κ : ℝ)^W⌋₊ := by positivity
        nlinarith

open Classical in
/-- Tiles chosen per group. -/
def h2q3rka_tiles (M : H2MMenu) {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
    {D : H2ADict x hp} (O : H2MOwner D) (g : Fin O.groups) : ℕ :=
  if h : O.entry g < M.entries.length then
    (O.rows g ⌈/⌉ ⌊(O.keys g : ℝ)^(M.entries.get ⟨O.entry g, h⟩).base.a⌋₊)*
      (D.cols ⌈/⌉ ⌊(O.keys g : ℝ)^(M.entries.get ⟨O.entry g, h⟩).base.b⌋₊)
  else 0

open Classical in
/-- Fuel chosen per group. -/
def h2q3rka_fuel (M : H2MMenu) {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
    {D : H2ADict x hp} (O : H2MOwner D) (g : Fin O.groups) : ℕ :=
  if h : O.entry g < M.entries.length then
    ⌊((2 : ℝ)^(2*mid x hp : ℕ))^(M.entries.get ⟨O.entry g, h⟩).base.δ*
      (O.keys g : ℝ)^(M.entries.get ⟨O.entry g, h⟩).base.W⌋₊
  else 0

theorem h2q3rka_tiles_eq (M : H2MMenu) {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
    {D : H2ADict x hp} (O : H2MOwner D) (g : Fin O.groups) (π : Fin M.entries.length)
    (hπ : O.entry g = π.val) :
    h2q3rka_tiles M O g = (O.rows g ⌈/⌉ ⌊(O.keys g : ℝ)^(M.entries.get π).base.a⌋₊)*
      (D.cols ⌈/⌉ ⌊(O.keys g : ℝ)^(M.entries.get π).base.b⌋₊) := by
  have h : O.entry g < M.entries.length := hπ ▸ π.isLt
  have : (⟨O.entry g, h⟩ : Fin M.entries.length) = π := Fin.ext hπ
  unfold h2q3rka_tiles
  rw [dif_pos h, this]

theorem h2q3rka_fuel_eq (M : H2MMenu) {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
    {D : H2ADict x hp} (O : H2MOwner D) (g : Fin O.groups) (π : Fin M.entries.length)
    (hπ : O.entry g = π.val) :
    h2q3rka_fuel M O g = ⌊((2 : ℝ)^(2*mid x hp : ℕ))^(M.entries.get π).base.δ*
      (O.keys g : ℝ)^(M.entries.get π).base.W⌋₊ := by
  have h : O.entry g < M.entries.length := hπ ▸ π.isLt
  have : (⟨O.entry g, h⟩ : Fin M.entries.length) = π := Fin.ext hπ
  unfold h2q3rka_fuel
  rw [dif_pos h, this]

theorem h2q3rka_poly (c : ℕ) : ∃ C : ℝ, 1 ≤ C ∧ ∀ m : ℕ,
    25^c*((m : ℝ)+1)^c ≤ C*(2 : ℝ)^((16/10^12 : ℝ)*m) := by
  obtain ⟨M₀, hM₀⟩ := h2Q3_poly_le_two_pow (25^c) c (s := 16/10^12) (by norm_num)
  have hP0 : (0 : ℝ) ≤ 25^c*((M₀ : ℝ)+1)^c := by positivity
  refine ⟨1+25^c*((M₀ : ℝ)+1)^c, by linarith, fun m => ?_⟩
  have h2 : (1 : ℝ) ≤ (2 : ℝ)^((16/10^12 : ℝ)*m) :=
    Real.one_le_rpow (by norm_num) (by positivity)
  have hP : (0 : ℝ) ≤ 25^c*((M₀ : ℝ)+1)^c := by positivity
  by_cases hm : M₀ ≤ m
  · have := hM₀ m hm
    nlinarith
  · push_neg at hm
    have hmR : ((m : ℝ)+1) ≤ (M₀ : ℝ)+1 := by
      have : (m : ℝ) ≤ M₀ := by exact_mod_cast hm.le
      linarith
    have : 25^c*((m : ℝ)+1)^c ≤ 25^c*((M₀ : ℝ)+1)^c :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hmR _) (by positivity)
    nlinarith

theorem h2Q3_rowKeyArea_proof (M : H2MMenu) (c : ℕ) : ∃ K : ℕ,
    ∀ (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (D : H2ADict x hp) (O : H2MOwner D),
      h2Regular M.N (foldedScratchOracleTask.pars x) → H2MInventory M O → 0 < D.cols →
      (∑ g, (O.rows g : ℝ)*O.keys g)*((2 : ℝ)^(2*mid x hp : ℕ))^((1 : ℝ)/(5*10^11))*
          ((h2QSites x hp : ℝ)+1)^c ≤
        K*((h2Env (foldedScratchOracleTask.pars x) : ℝ)+1) := by
  obtain ⟨K₀, hK₀⟩ := h2q3c_denseEnv M (fun _ => 1) (fun _ => zero_le_one)
  obtain ⟨C, hC1, hC⟩ := h2q3rka_poly c
  refine ⟨⌈C*(2*K₀)⌉₊, fun x _ hp D O hreg hInv hcols => ?_⟩
  set Dm : ℝ := (2 : ℝ)^(2*mid x hp : ℕ) with hDm
  have hDm1 : (1 : ℝ) ≤ Dm := by rw [hDm]; exact one_le_pow₀ (by norm_num)
  have hI := hInv hreg
  have hdense := hK₀ x hp D O (h2q3rka_tiles M O) (h2q3rka_fuel M O) hreg hInv (by
    intro g π hπ
    have hkpos := ((hI.2.1 π).1 g hπ).1
    refine ⟨(h2q3rka_tiles_eq M O g π hπ).le, ?_⟩
    rw [h2q3rka_fuel_eq M O g π hπ, one_mul]
    exact Nat.floor_le (by positivity))
  -- the per-group lower bound
  have hgrp : ∀ g, (O.rows g : ℝ)*O.keys g*Dm^((1:ℝ)/10^11) ≤
      2*((h2q3rka_tiles M O g*h2q3rka_fuel M O g : ℕ) : ℝ) := by
    intro g
    have hlt : O.entry g < M.entries.length := hI.1 g
    set π : Fin M.entries.length := ⟨O.entry g, hlt⟩ with hπdef
    have hπ : O.entry g = π.val := rfl
    have hkpos := ((hI.2.1 π).1 g hπ).1
    have hδ := M.hδmin (M.entries.get π) (List.get_mem _ _)
    have hX : 1 ≤ Dm^(M.entries.get π).base.δ := Real.one_le_rpow hDm1 (by linarith)
    have hmono : Dm^((1:ℝ)/10^11) ≤ Dm^(M.entries.get π).base.δ :=
      Real.rpow_le_rpow_of_exponent_le hDm1 (by simpa using hδ)
    have hg := h2q3rka_group (O.rows g) D.cols (O.keys g) hkpos hcols
      (M.entries.get π).base.a (M.entries.get π).base.b (M.entries.get π).base.W
      (Dm^(M.entries.get π).base.δ) (M.entries.get π).base.ha (M.entries.get π).base.hb
      (h2q3rka_aW M π) hX
    rw [h2q3rka_tiles_eq M O g π hπ, h2q3rka_fuel_eq M O g π hπ]
    refine le_trans ?_ hg
    exact mul_le_mul_of_nonneg_left hmono (by positivity)
  have hsum : (∑ g, (O.rows g : ℝ)*O.keys g)*Dm^((1:ℝ)/10^11) ≤
      2*(K₀*((h2Env (foldedScratchOracleTask.pars x) : ℝ)+1)) := by
    rw [Finset.sum_mul]
    have h1 : ∑ g, (O.rows g : ℝ)*O.keys g*Dm^((1:ℝ)/10^11) ≤
        ∑ g, 2*((h2q3rka_tiles M O g*h2q3rka_fuel M O g : ℕ) : ℝ) :=
      Finset.sum_le_sum fun g _ => hgrp g
    rw [← Finset.mul_sum] at h1
    have h2 : ((∑ g, h2q3rka_tiles M O g*h2q3rka_fuel M O g : ℕ) : ℝ) ≤
        (K₀ : ℝ)*((h2Env (foldedScratchOracleTask.pars x) : ℝ)+1) := by
      exact_mod_cast hdense
    push_cast at h1 h2
    linarith
  -- polylog absorption
  have hSites := h2Q3_sites_le x hp
  set u : ℝ := (h2QSites x hp : ℝ)+1 with hu
  have hu0 : 0 ≤ u := by positivity
  have hu25 : u ≤ 25*((mid x hp : ℝ)+1) := by
    rw [hu]; nlinarith [(Nat.cast_nonneg (mid x hp) : (0 : ℝ) ≤ mid x hp)]
  have huc : u^c ≤ C*(2 : ℝ)^((16/10^12 : ℝ)*(mid x hp : ℕ)) := by
    refine le_trans ?_ (hC (mid x hp))
    calc u^c ≤ (25*((mid x hp : ℝ)+1))^c := pow_le_pow_left₀ hu0 hu25 _
      _ = _ := by rw [mul_pow]
  have hDm8 : Dm^((8:ℝ)/10^12) = (2 : ℝ)^((16/10^12 : ℝ)*(mid x hp : ℕ)) := by
    rw [hDm, h2Q3_Dm_rpow]; congr 1; ring
  have hsplit : Dm^((1:ℝ)/(5*10^11))*Dm^((8:ℝ)/10^12) = Dm^((1:ℝ)/10^11) := by
    rw [← Real.rpow_add (by linarith)]; congr 1; norm_num
  have hS0 : 0 ≤ ∑ g, (O.rows g : ℝ)*O.keys g := Finset.sum_nonneg fun g _ => by positivity
  have hD2 : 0 ≤ Dm^((1:ℝ)/(5*10^11)) := by positivity
  have hEnv : (0 : ℝ) ≤ K₀*((h2Env (foldedScratchOracleTask.pars x) : ℝ)+1) := by positivity
  calc (∑ g, (O.rows g : ℝ)*O.keys g)*Dm^((1:ℝ)/(5*10^11))*u^c
      ≤ (∑ g, (O.rows g : ℝ)*O.keys g)*Dm^((1:ℝ)/(5*10^11))*
          (C*Dm^((8:ℝ)/10^12)) := by
        rw [hDm8]; exact mul_le_mul_of_nonneg_left huc (by positivity)
    _ = C*((∑ g, (O.rows g : ℝ)*O.keys g)*Dm^((1:ℝ)/10^11)) := by
        rw [← hsplit]; ring
    _ ≤ C*(2*(K₀*((h2Env (foldedScratchOracleTask.pars x) : ℝ)+1))) :=
        mul_le_mul_of_nonneg_left hsum (by linarith)
    _ = (C*(2*K₀))*((h2Env (foldedScratchOracleTask.pars x) : ℝ)+1) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.le_ceil _) (by positivity)

theorem h2Q3_rowKeyArea_done : type_of% @h2Q3_rowKeyArea := @h2Q3_rowKeyArea_proof

end
end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_OwnersSelMcostMain` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# Proof of `h2q3nsel_cost`
-/

set_option linter.style.haveILetI false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

theorem h2q3nsc_reqs_pos (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (N : ℕ)
    (hR : h2Regular (max N 2) (foldedScratchOracleTask.pars x)) : 1 ≤ h2QReqs x hp := by
  obtain ⟨hN, hs, -, -⟩ := hR
  have hn2 : 2 ≤ x.n := le_trans (le_max_right _ _) hN
  have hS : x.s = fullFoldWitnessBlock x.n := hs
  have hS0 : 0 < x.s := by
    rw [hS]; exact (fullFoldWitnessBlock_bounds (by omega : 1 ≤ x.n)).2.2.1
  have hlen : 0 < x.len := by
    rw [h2q3km_len_eq x]
    unfold walshNativeBlockCount
    exact Nat.mul_pos (Nat.mul_pos (Nat.div_pos (by omega) hS0) (by omega)) (by omega)
  unfold h2QReqs runs
  exact Nat.mul_pos hlen (Nat.succ_pos _)

theorem h2q3nsel_cost_done : type_of% @h2q3nsel_cost := by
  intro C Q Nb M ε ps hH
  obtain ⟨Kabs, Nabs, habs⟩ := h2q3nsc_absorb (Q.F+3)
  obtain ⟨Krk, hrk⟩ := h2Q3_rowKeyArea_done M 6
  refine ⟨⌈h2q3nscB1 C*Krk+(23+2*24^Q.F)*Kabs⌉₊,
    max 2 (max Nabs (max Q.N (max Nb M.N))), ?_⟩
  intro lim x _ hp hn source plan b hb mem live k hRec hreg
  have hregA : h2Regular Nabs (foldedScratchOracleTask.pars x) := h2Regular_mono (by omega) hreg
  have hreg' : h2Regular (max Q.N (max Nb M.N)) (foldedScratchOracleTask.pars x) :=
    h2Regular_mono (by omega) hreg
  have hregM : h2Regular M.N (foldedScratchOracleTask.pars x) := h2Regular_mono (by omega) hreg
  have hreg2 : h2Regular (max 0 2) (foldedScratchOracleTask.pars x) :=
    h2Regular_mono (by omega) hreg
  have hR1 := h2q3nsc_reqs_pos x hp 0 hreg2
  obtain ⟨hFQ, hSz, hNh, hUM, hcols, hcard, hInv⟩ := h2q3nsc_facts hH k hRec hreg'
  obtain ⟨hreq, gs, hinj, hkeys, hrows⟩ := h2q3nsc_link k hRec
  have hInv' := hInv hreq
  have hat := h2q3nsm_atoms k hRec
  dsimp only at hat
  obtain ⟨hF0, hFS, hT0, hL, hT1, hnm, hnS, hng, hP, hrowsum, hkeysle⟩ := hat
  have hpos : ∀ s, 1 ≤ k.keysOf mem s := fun s => by
    rw [hkeys s]; exact h2Q3Owner_keys_pos C k.o.G k.o.sel k.o.smp hreq k.o.entC (gs s)
  have hm2 := h2q3nsc_two_m_le x hp
  have hτ0 : Fin k.o.T := ⟨0, hT0⟩
  obtain ⟨-, -, -, -, hLn⟩ := h2q3nsm_base_facts k.o hRec.1
  have hnmax : k.o.nmax+2 ≤ 11*(h2QSites x hp+1) := by
    have h1 := hSz.2.2.2 hτ0
    have h2 := hSz.2.1 hτ0
    rw [h2] at h1
    have := (hLn hτ0).2
    omega
  have hTr := h2Q3_T_le k.o.G hSz hcard
  have hother := h2q3nsc_other (h2QReqs x hp) (h2QSites x hp) k.o.F k.o.T k.o.nmax (mid x hp)
    hR1 hFS (by omega) hnmax hTr
  have hbody := h2q3nsc_body (fun s => k.rows s) (fun s => k.keysOf mem s)
    (fun g => (h2Q3Owner C k.o.G k.o.sel k.o.smp hreq k.o.entC).rows g)
    (fun g => (h2Q3Owner C k.o.G k.o.sel k.o.smp hreq k.o.entC).keys g) gs hinj hkeys hrows hpos
    (h2Q3NCtxW k.o) (h2Q3NScanW k.o)
  have hcoef := h2q3nsc_coef hH k hRec hreg'
  have hrk' := hrk x hp k.o.D (h2Q3Owner C k.o.G k.o.sel k.o.smp hreq k.o.entC) hregM hInv' hcols
  have habs' := habs x hp hregA
  unfold h2Q3NSelWork
  simp only [hcols, ite_true]
  generalize hZ : h2Q3NCtxW k.o+h2Q3NScanW k.o+1 = Z at hbody hcoef
  generalize hAn : ∑ g, (h2Q3Owner C k.o.G k.o.sel k.o.smp hreq k.o.entC).rows g*
    (h2Q3Owner C k.o.G k.o.sel k.o.smp hreq k.o.entC).keys g = An at hbody
  generalize hBd : ∑ s, k.rows s*(h2Q3NCtxW k.o+k.keysOf mem s*h2Q3NScanW k.o+1) = Bd at hbody ⊢
  have hnat : (h2QReqs x hp+1)*(Nat.log 2 (h2QReqs x hp)+1)*(k.o.F+1)*(h2QSites x hp+1)*(k.o.nmax+2)+
      Bd+k.o.T*(h2QSites x hp+k.o.F+1)+1 ≤
      ((h2QReqs x hp+1)*(Nat.log 2 (h2QReqs x hp)+1)*(k.o.F+1)*(h2QSites x hp+1)*(k.o.nmax+2)+
        k.o.T*(h2QSites x hp+k.o.F+1)+1)+Z*An := by omega
  refine (Nat.cast_le (α := ℝ)).mp ?_
  have hc1 := (Nat.cast_le (α := ℝ)).mpr hnat
  refine hc1.trans ?_
  rw [Nat.cast_add]
  have hEnv0 : (0 : ℝ) ≤ (h2Env (foldedScratchOracleTask.pars x) : ℝ) := Nat.cast_nonneg _
  have hother' := hother.trans (le_of_eq (by rw [hFQ]))
  have hAr : ((An : ℕ) : ℝ) = ∑ g, ((h2Q3Owner C k.o.G k.o.sel k.o.smp hreq k.o.entC).rows g : ℝ)*
      (h2Q3Owner C k.o.G k.o.sel k.o.smp hreq k.o.entC).keys g := by
    rw [← hAn]; push_cast; rfl
  have hA0 : (0 : ℝ) ≤ (An : ℕ) := Nat.cast_nonneg _
  have hZA := h2q3nsc_zA (Z : ℕ) (An : ℕ) (h2q3nscB1 C) ((h2QSites x hp : ℝ)+1)
    (((2 : ℝ)^(2*mid x hp : ℕ))^((1 : ℝ)/(5*10^11)))
    ((Krk : ℝ)*((h2Env (foldedScratchOracleTask.pars x) : ℝ)+1)) (h2q3nscB1_nonneg C) hA0 hcoef
    (by rw [hAr]; exact hrk')
  have hK : h2q3nscB1 C*Krk+(23+2*24^Q.F)*Kabs ≤
      (⌈h2q3nscB1 C*Krk+(23+2*24^Q.F)*Kabs⌉₊ : ℝ) := Nat.le_ceil _
  have hfin := h2q3nsc_fin _ _ (h2q3nscB1 C) (23+2*24^Q.F) Krk Kabs _ _ hEnv0
    (hother'.trans (mul_le_mul_of_nonneg_left habs' (add_nonneg (by norm_num)
      (mul_nonneg (by norm_num) (pow_nonneg (by norm_num) _))))) hZA hK
  refine le_trans (le_of_eq (by rw [Nat.cast_add, Nat.cast_mul])) (hfin.trans (le_of_eq ?_))
  push_cast
  rfl

end

end Frontier
end APSPResearch

#print axioms APSPResearch.Frontier.h2q3nsel_cost_done

end

/-! ### merged from `FrontierH2_Q3_SamplesMathCostB` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# Samples math: the instance-level real bound

`h2Q3S_work_real`: `h2Q3SmpWork ≤ K·(m+1)^k·2^{(11/32) ε m}` from `Sized`, `UnitMatches`
and `|c|/F ≤ ε/64`.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix

noncomputable section

/-- The constants of the real bound. -/
def h2Q3SCostGamma (cc : ℝ) (F ℓ : ℕ) : ℝ :=
  ((F:ℝ)+1)*(ℓ+1) + (cc+ℓ+5)^3 + 2*ℓ*(ℓ+1)*(cc+ℓ+5)^(ℓ+2)

def h2Q3SCostK (cc : ℝ) (F ℓ : ℕ) : ℝ :=
  2*24^F*25*((F:ℝ)+1) + 23^(ℓ*F)*24^F*F*h2Q3SCostGamma cc F ℓ*2^(11*(cc+3))

def h2Q3SCostk (F ℓ : ℕ) : ℕ := ℓ*F+F+ℓ+3

theorem h2Q3S_term_real (cc : ℝ) (hcc : 0 ≤ cc) (F ℓ N : ℕ) (a : ℝ) (ha : 1 ≤ a)
    (h1 : (N : ℝ)+ℓ+1 ≤ (cc+ℓ+5)*a) (h2 : (N : ℝ)+2 ≤ (cc+ℓ+5)*a) :
    ((h2Q3SCostTerm F ℓ N : ℕ) : ℝ) ≤ h2Q3SCostGamma cc F ℓ*a^(ℓ+3)*(1250 : ℝ)^N := by
  have hℓ : (0 : ℝ) ≤ ℓ := Nat.cast_nonneg _
  have hF : (0 : ℝ) ≤ F := Nat.cast_nonneg _
  have hβ : 0 ≤ cc+ℓ+5 := by linarith
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have hp1 : (1 : ℝ) ≤ (1250 : ℝ)^N := one_le_pow₀ (by norm_num)
  have ha0 : 0 < a := by linarith
  have haℓ : a ≤ a^(ℓ+3) := by
    calc a = a^1 := (pow_one _).symm
      _ ≤ a^(ℓ+3) := pow_le_pow_right₀ ha (by omega)
  have ha3 : a^3 ≤ a^(ℓ+3) := pow_le_pow_right₀ ha (by omega)
  have haℓ1 : a^(ℓ+2) ≤ a^(ℓ+3) := pow_le_pow_right₀ ha (by omega)
  have haone : 1 ≤ a^(ℓ+3) := one_le_pow₀ ha
  unfold h2Q3SCostTerm h2Q3SCostGamma
  push_cast
  have t1 : ((F:ℝ)+1)*(ℓ+1) ≤ ((F:ℝ)+1)*(ℓ+1)*a^(ℓ+3)*1250^N := by
    have : 1 ≤ a^(ℓ+3)*1250^N := one_le_mul_of_one_le_of_one_le haone hp1
    nlinarith [mul_nonneg (add_nonneg hF zero_le_one) (add_nonneg hℓ zero_le_one)]
  have t2 : ((N:ℝ)+ℓ+1)^3 ≤ (cc+ℓ+5)^3*a^(ℓ+3)*1250^N := by
    calc ((N:ℝ)+ℓ+1)^3 ≤ ((cc+ℓ+5)*a)^3 := pow_le_pow_left₀ (by positivity) h1 _
      _ = (cc+ℓ+5)^3*a^3 := mul_pow _ _ _
      _ ≤ (cc+ℓ+5)^3*a^(ℓ+3) := mul_le_mul_of_nonneg_left ha3 (by positivity)
      _ ≤ (cc+ℓ+5)^3*a^(ℓ+3)*1250^N := by
          have := mul_nonneg (pow_nonneg hβ 3) (pow_nonneg ha0.le (ℓ+3))
          nlinarith
  have t3 : 2*(ℓ:ℝ)*(ℓ+1)*((N:ℝ)+2)^(ℓ+2)*1250^N ≤
      2*ℓ*(ℓ+1)*(cc+ℓ+5)^(ℓ+2)*a^(ℓ+3)*1250^N := by
    have : ((N:ℝ)+2)^(ℓ+2) ≤ (cc+ℓ+5)^(ℓ+2)*a^(ℓ+3) := by
      calc ((N:ℝ)+2)^(ℓ+2) ≤ ((cc+ℓ+5)*a)^(ℓ+2) := pow_le_pow_left₀ (by positivity) h2 _
        _ = (cc+ℓ+5)^(ℓ+2)*a^(ℓ+2) := mul_pow _ _ _
        _ ≤ _ := mul_le_mul_of_nonneg_left haℓ1 (by positivity)
    have h0 : 0 ≤ 2*(ℓ:ℝ)*(ℓ+1)*1250^N := by positivity
    calc 2*(ℓ:ℝ)*(ℓ+1)*((N:ℝ)+2)^(ℓ+2)*1250^N = (2*ℓ*(ℓ+1)*1250^N)*((N:ℝ)+2)^(ℓ+2) := by ring
      _ ≤ (2*ℓ*(ℓ+1)*1250^N)*((cc+ℓ+5)^(ℓ+2)*a^(ℓ+3)) := mul_le_mul_of_nonneg_left this h0
      _ = _ := by ring
  nlinarith [t1, t2, t3]

/-- The sites of a unit are at most `|c|+2+2m|c|/F`. -/
theorem h2Q3S_n_real (C : MixCert) {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
    {D : H2ADict x hp} {hc : D.AnchorsCapped} {F T : ℕ} (G : H2MGeom D hc F T)
    (hSized : G.Sized) (hUM : ∀ τ, UnitMatches C (G.fam τ) D.anchor) (hFpos : (0 : ℝ) < F)
    (τ : Fin T) (f : Fin F) :
    (((G.fam τ).U f).n : ℝ) ≤ |(C.g.c : ℝ)|+2+2*(mid x hp : ℝ)*(|(C.g.c : ℝ)|/F) := by
  obtain ⟨hLen,-,-,hN,hH⟩ := hUM τ
  set m : ℝ := (mid x hp : ℝ) with hm
  set cc : ℝ := |(C.g.c : ℝ)| with hcc
  have hcc0 : 0 ≤ cc := abs_nonneg _
  have hm0' : 0 ≤ m := by rw [hm]; positivity
  have hmass : ((G.fam τ).mass : ℝ) = 2*m := by
    rw [hSized.2.1 τ]
    push_cast
    ring
  have hh : (((G.fam τ).U f).h : ℝ) ≤ 2*m/F+1 := by
    have hs : ∑ _f' : Fin F, (((G.fam τ).U f).h : ℝ) ≤
        ∑ f' : Fin F, ((((G.fam τ).U f').h : ℝ)+1) :=
      Finset.sum_le_sum fun f' _ => by exact_mod_cast hH f f'
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one] at hs
    have hm' : ∑ f' : Fin F, (((G.fam τ).U f').h : ℝ) = 2*m := by
      rw [← hmass]
      unfold Mix.UnitFam.mass
      push_cast
      rfl
    rw [hm'] at hs
    rw [div_add_one hFpos.ne', le_div_iff₀ hFpos]
    linarith
  exact umfix_n_upper (((G.fam τ).U f).n : ℝ) (C.g.c : ℝ) ((G.fam τ).mass : ℝ) m F hFpos hm0' hmass (hN f)

theorem h2Q3S_work_real (C : MixCert) {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
    {D : H2ADict x hp} {hc : D.AnchorsCapped} {F T : ℕ} (G : H2MGeom D hc F T) (NC : ℕ)
    (hI : @Fintype.card D.I D.fin ≤ h2QSites x hp) (hSized : G.Sized)
    (hUM : ∀ τ, UnitMatches C (G.fam τ) D.anchor) (hNC : ∀ τ, h2Q3NC (G.fam τ) = NC)
    (hFpos : (0 : ℝ) < F) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hcF : |(C.g.c : ℝ)|/F ≤ ε/64) :
    (h2Q3SmpWork G NC : ℝ) ≤ h2Q3SCostK |(C.g.c : ℝ)| F C.g.sizes.length *
      ((mid x hp : ℝ)+1)^(h2Q3SCostk F C.g.sizes.length) * (2 : ℝ)^((11/32)*ε*(mid x hp : ℝ)) := by
  set cc : ℝ := |(C.g.c : ℝ)| with hcc
  set ℓ : ℕ := C.g.sizes.length with hℓ
  set m : ℝ := (mid x hp : ℝ) with hm
  have hcc0 : 0 ≤ cc := abs_nonneg _
  have hm0 : 0 ≤ m := Nat.cast_nonneg _
  set a : ℝ := m+1 with ha
  have ha1 : 1 ≤ a := by linarith
  set ν : ℝ := cc+2+2*m*(cc/F) with hν
  have hν0 : 0 ≤ ν := by
    have : 0 ≤ cc/F := div_nonneg hcc0 hFpos.le
    positivity
  set N : ℕ := ⌈ν⌉₊ with hN
  have hNν : (N : ℝ) ≤ ν+1 := (Nat.ceil_lt_add_one hν0).le
  have hn : ∀ τ f, ((G.fam τ).U f).n ≤ N := fun τ f => by
    have h1 := h2Q3S_n_real C G hSized hUM hFpos τ f
    have h2 : (((G.fam τ).U f).n : ℝ) ≤ (N : ℝ) := h1.trans (Nat.le_ceil ν)
    exact_mod_cast h2
  have hL : ∀ τ, (G.fam τ).L+1 ≤ ℓ := fun τ => (hUM τ).1.le
  have hwork := h2Q3S_work_tight G NC ℓ N hn hL
  have hcF1 : cc/F ≤ 1/64 := hcF.trans (by linarith)
  have hmcF : m*(cc/F) ≤ m*(ε/64) := mul_le_mul_of_nonneg_left hcF hm0
  have h32 : 2*m*(cc/F) ≤ m/32 := by nlinarith
  have hℓ0 : (0 : ℝ) ≤ ℓ := Nat.cast_nonneg _
  have h5 : (0 : ℝ) ≤ m*(cc+ℓ+4) := mul_nonneg hm0 (by positivity)
  have h6 : (cc+ℓ+5)*a = (cc+ℓ+5)*m+(cc+ℓ+5) := by rw [ha]; ring
  have hNa : (N : ℝ)+ℓ+1 ≤ (cc+ℓ+5)*a := by
    rw [h6]
    nlinarith [hν, hNν, h32, h5, hm0]
  have hNa2 : (N : ℝ)+2 ≤ (cc+ℓ+5)*a := by
    rw [h6]
    nlinarith [hν, hNν, h32, h5, hm0]
  have hterm := h2Q3S_term_real cc hcc0 F ℓ N a ha1 hNa hNa2
  -- the exponential
  have h1250 : (1250 : ℝ)^N ≤ (2 : ℝ)^(11*(cc+3))*(2 : ℝ)^((11/32)*ε*m) := by
    have h1 : (1250 : ℝ)^N ≤ ((2 : ℝ)^(11 : ℕ))^N :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) _
    have h1' : (1250 : ℝ)^N ≤ (2 : ℝ)^(((11*N : ℕ) : ℝ)) := by
      rw [Real.rpow_natCast, pow_mul]; exact h1
    refine h1'.trans ?_
    rw [← Real.rpow_add (by norm_num)]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    push_cast
    have : 2*m*(cc/F) ≤ 2*m*(ε/64) := by nlinarith
    nlinarith
  set Z : ℝ := (2 : ℝ)^((11/32)*ε*m) with hZ
  have hZ1 : 1 ≤ Z := Real.one_le_rpow (by norm_num) (by positivity)
  set P : ℝ := (2 : ℝ)^(11*(cc+3)) with hP
  have hP0 : 0 < P := by positivity
  have hγ : 0 ≤ h2Q3SCostGamma cc F ℓ := by unfold h2Q3SCostGamma; positivity
  have hT := h2Q3_T_le G hSized hI
  have hSs := h2Q3_sites_le x hp
  have hTa : (T : ℝ) ≤ (24*a)^F := by rw [ha, hm]; exact hT
  have hT0 : (0 : ℝ) ≤ T := Nat.cast_nonneg _
  have hSa : ((h2QSites x hp : ℕ) : ℝ)+1 ≤ 25*a := by
    have : ((h2QSites x hp : ℕ) : ℝ) ≤ 24*a := by rw [ha, hm]; exact hSs
    linarith
  have hNCT : (NC : ℝ)*T ≤ (23*a)^(ℓ*F)*(24*a)^F := by
    rcases Nat.eq_zero_or_pos T with h0 | hTp
    · subst h0; simp; positivity
    · have h1 := h2Q3_ncls_le C G hSized hUM ⟨0, hTp⟩
      have h2 : (NC : ℝ) ≤ (23*a)^(ℓ*F) := by
        rw [← hNC ⟨0, hTp⟩]
        refine le_trans (le_of_eq ?_) h1
        simp only [h2Q3NC, Mix.UnitFam.Cls, Fintype.card_fun, Fintype.card_fin]
        push_cast
        rw [← pow_mul, mul_comm]
      exact mul_le_mul h2 hTa hT0 (by positivity)
  have hwork' : (h2Q3SmpWork G NC : ℝ) ≤ ((T : ℝ)+1)*(((h2QSites x hp : ℕ) : ℝ)+1)*((F : ℝ)+1) +
      (NC : ℝ)*(T*F*((h2Q3SCostTerm F ℓ N : ℕ) : ℝ)) := by exact_mod_cast hwork
  have hterm' : ((h2Q3SCostTerm F ℓ N : ℕ) : ℝ) ≤ h2Q3SCostGamma cc F ℓ*a^(ℓ+3)*(P*Z) :=
    hterm.trans (mul_le_mul_of_nonneg_left h1250 (by positivity))
  have hF0 : (0 : ℝ) ≤ F := Nat.cast_nonneg _
  have h24 : (1 : ℝ) ≤ (24*a)^F := one_le_pow₀ (by linarith)
  have hk : h2Q3SCostk F ℓ = ℓ*F+F+ℓ+3 := rfl
  -- first term
  have hfirst : ((T : ℝ)+1)*(((h2QSites x hp : ℕ) : ℝ)+1)*((F : ℝ)+1) ≤
      (2*24^F*25*((F:ℝ)+1))*a^(h2Q3SCostk F ℓ)*Z := by
    have h1 : (T : ℝ)+1 ≤ 2*(24*a)^F := by linarith
    have h2 : (((h2QSites x hp : ℕ) : ℝ)+1)*((F : ℝ)+1) ≤ 25*a*((F : ℝ)+1) :=
      mul_le_mul_of_nonneg_right hSa (by positivity)
    have h3 : a^(F+1) ≤ a^(h2Q3SCostk F ℓ) := pow_le_pow_right₀ ha1 (by unfold h2Q3SCostk; omega)
    calc ((T : ℝ)+1)*(((h2QSites x hp : ℕ) : ℝ)+1)*((F : ℝ)+1)
        = ((T : ℝ)+1)*((((h2QSites x hp : ℕ) : ℝ)+1)*((F : ℝ)+1)) := by ring
      _ ≤ (2*(24*a)^F)*(25*a*((F : ℝ)+1)) :=
          mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = (2*24^F*25*((F:ℝ)+1))*a^(F+1) := by rw [mul_pow]; ring
      _ ≤ (2*24^F*25*((F:ℝ)+1))*a^(h2Q3SCostk F ℓ) :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
      _ ≤ _ := by
          have h0 : 0 ≤ (2*24^F*25*((F:ℝ)+1))*a^(h2Q3SCostk F ℓ) := by positivity
          calc _ = (2*24^F*25*((F:ℝ)+1))*a^(h2Q3SCostk F ℓ)*1 := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_left hZ1 h0
  have hsecond : (NC : ℝ)*(T*F*((h2Q3SCostTerm F ℓ N : ℕ) : ℝ)) ≤
      (23^(ℓ*F)*24^F*F*h2Q3SCostGamma cc F ℓ*P)*a^(h2Q3SCostk F ℓ)*Z := by
    have e1 : (NC : ℝ)*(T*F*((h2Q3SCostTerm F ℓ N : ℕ) : ℝ)) =
        ((NC : ℝ)*T)*(F*((h2Q3SCostTerm F ℓ N : ℕ) : ℝ)) := by ring
    have h1 : (F : ℝ)*((h2Q3SCostTerm F ℓ N : ℕ) : ℝ) ≤ F*(h2Q3SCostGamma cc F ℓ*a^(ℓ+3)*(P*Z)) :=
      mul_le_mul_of_nonneg_left hterm' hF0
    have h2 : (NC : ℝ)*T*(F*((h2Q3SCostTerm F ℓ N : ℕ) : ℝ)) ≤
        ((23*a)^(ℓ*F)*(24*a)^F)*(F*(h2Q3SCostGamma cc F ℓ*a^(ℓ+3)*(P*Z))) :=
      mul_le_mul hNCT h1 (by positivity) (by positivity)
    rw [e1]
    refine h2.trans (le_of_eq ?_)
    rw [hk, mul_pow, mul_pow]
    ring
  refine (hwork'.trans (add_le_add hfirst hsecond)).trans (le_of_eq ?_)
  unfold h2Q3SCostK
  ring

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_SamplesMathCostC` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# Samples math: `h2Q3S_cost`
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix

noncomputable section

theorem h2Q3S_four_mid_le (x : OracleInst) [NeZero x.p] (hp : 0 < x.p)
    (hS : x.s = fullFoldWitnessBlock x.n) (hp2 : 2 ≤ x.p) (hpn : (x.p : ℝ) ≤
      (x.n : ℝ)^(fullFoldWitnessBlockExponent+1/10^14)) (hn1 : 1 ≤ x.n) :
    (4 : ℝ)^(mid x hp) ≤ 32*x.n := by
  have h0 := h2Q3S_four_mid x hp
  have hb := fullFoldWitnessBlock_bounds hn1
  rw [← hS] at hb
  obtain ⟨-,hb2,hb3,-⟩ := hb
  have hnr : (1 : ℝ) ≤ x.n := by exact_mod_cast hn1
  have hs1 : (1 : ℝ) ≤ x.s := by exact_mod_cast hb3
  have hp2r : (2 : ℝ) ≤ x.p := by exact_mod_cast hp2
  have h1 : ((4^(mid x hp) : ℕ) : ℝ) ≤ 4*(((x.s : ℝ)+1)*((x.p : ℝ)+1)) := by exact_mod_cast h0
  have h2 : ((x.s : ℝ)+1)*((x.p : ℝ)+1) ≤ 4*((x.s : ℝ)*x.p) := by nlinarith
  have hE : fullFoldWitnessBlockExponent = 4460277595135337/100000000000000000 := rfl
  have h3 : (x.n : ℝ)^fullFoldWitnessBlockExponent*(x.n : ℝ)^(fullFoldWitnessBlockExponent+1/10^14)
      ≤ x.n := by
    rw [← Real.rpow_add (by linarith)]
    calc (x.n : ℝ)^(fullFoldWitnessBlockExponent+(fullFoldWitnessBlockExponent+1/10^14))
        ≤ (x.n : ℝ)^(1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hnr (by rw [hE]; norm_num)
      _ = x.n := Real.rpow_one _
  have hpow0 : 0 ≤ (x.n : ℝ)^fullFoldWitnessBlockExponent := by positivity
  have h4 : (x.s : ℝ)*x.p ≤ 2*(x.n : ℝ)^fullFoldWitnessBlockExponent*
      (x.n : ℝ)^(fullFoldWitnessBlockExponent+1/10^14) :=
    mul_le_mul hb2 hpn (by positivity) (by positivity)
  have h5 : (4 : ℝ)^(mid x hp) = ((4^(mid x hp) : ℕ) : ℝ) := by push_cast; ring
  rw [h5]
  have h6 : 0 ≤ (x.n : ℝ)^fullFoldWitnessBlockExponent*
      (x.n : ℝ)^(fullFoldWitnessBlockExponent+1/10^14) := by positivity
  nlinarith

theorem h2Q3S_cost_done : type_of% @h2Q3S_cost := by
  intro C ε F hε hε1 hFε
  unfold h2Q3MargConst at hFε
  set cc : ℝ := |(C.g.c : ℝ)| with hcc
  have hcc0 : 0 ≤ cc := abs_nonneg _
  have hFpos : (0 : ℝ) < F := by
    rcases Nat.eq_zero_or_pos F with h | h
    · rw [h] at hFε
      simp only [CharP.cast_eq_zero, mul_zero] at hFε
      linarith
    · exact_mod_cast h
  have hcF : cc/F ≤ ε/64 := by
    rw [div_le_iff₀ hFpos]
    nlinarith
  set ℓ : ℕ := C.g.sizes.length with hℓ
  set K : ℝ := h2Q3SCostK cc F ℓ with hK
  obtain ⟨M₀, hM₀⟩ := h2Q3_poly_le_two_pow K (h2Q3SCostk F ℓ) (s := ε/4) (by linarith)
  obtain ⟨N1, hN1⟩ := h2Q3_mid_large M₀
  refine ⟨32, max N1 2, ?_⟩
  intro x _ hp D hc T G NC hI hSized hUM hNC hReg
  set pars := foldedScratchOracleTask.pars x with hpars
  obtain ⟨hNn, hSblk, hp2, hpn⟩ := hReg
  have hS : x.s = fullFoldWitnessBlock x.n := hSblk
  have hNn' : max N1 2 ≤ x.n := hNn
  have hnN1 : N1 ≤ x.n := by omega
  have hn2 : 2 ≤ x.n := by omega
  have hmM := hN1 x hp hnN1 hS
  have hwr := h2Q3S_work_real C G NC hI hSized hUM hNC hFpos ε hε (by linarith) hcF
  have hp2' : 2 ≤ x.p := hp2
  have hpn' : (x.p : ℝ) ≤ (x.n : ℝ)^(fullFoldWitnessBlockExponent+1/10^14) := hpn
  have h4 := h2Q3S_four_mid_le x hp hS hp2' hpn' (by omega)
  set m : ℝ := (mid x hp : ℝ) with hm
  have hm0 : 0 ≤ m := Nat.cast_nonneg _
  have hpoly := hM₀ (mid x hp) hmM
  have hkk : (K*(m+1)^(h2Q3SCostk F ℓ)) ≤ (2 : ℝ)^(ε/4*m) := hpoly
  have hZ : (2 : ℝ)^((11/32)*ε*m) ≥ 0 := by positivity
  have hcomb : (h2Q3SmpWork G NC : ℝ) ≤ (2 : ℝ)^(ε*m) := by
    refine hwr.trans ?_
    calc K*(m+1)^(h2Q3SCostk F ℓ)*(2 : ℝ)^((11/32)*ε*m) ≤
        (2 : ℝ)^(ε/4*m)*(2 : ℝ)^((11/32)*ε*m) := mul_le_mul_of_nonneg_right hkk hZ
      _ = (2 : ℝ)^(ε/4*m+(11/32)*ε*m) := (Real.rpow_add (by norm_num) _ _).symm
      _ ≤ (2 : ℝ)^(ε*m) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith)
  have h2m : (2 : ℝ)^m ≤ 32*x.n := by
    have h1 : (2 : ℝ)^m ≤ (4 : ℝ)^(mid x hp) := by
      rw [hm, Real.rpow_natCast]
      calc (2 : ℝ)^(mid x hp) ≤ (2^2 : ℝ)^(mid x hp) :=
            pow_le_pow_left₀ (by norm_num) (by norm_num) _
        _ = _ := by norm_num
    exact h1.trans h4
  have hnr : (1 : ℝ) ≤ 32*x.n := by
    have : (1 : ℝ) ≤ x.n := by exact_mod_cast (by omega : 1 ≤ x.n)
    linarith
  have hpow : (2 : ℝ)^(ε*m) ≤ 32*x.n := by
    calc (2 : ℝ)^(ε*m) = ((2 : ℝ)^m)^ε := by
          rw [← Real.rpow_mul (by norm_num)]; ring_nf
      _ ≤ (32*(x.n : ℝ))^ε := Real.rpow_le_rpow (by positivity) h2m hε.le
      _ ≤ (32*(x.n : ℝ))^(1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hnr (by linarith)
      _ = _ := Real.rpow_one _
  have hEnv : x.n ≤ h2Env pars := by
    have h1 := h2EnvU_le pars
    unfold h2EnvU at h1
    have h3 : x.n ≤ parN pars^2*(Nat.log 2 (parU pars+1)+1) := by
      have : parN pars ≤ parN pars^2 := Nat.le_self_pow (by norm_num) _
      exact (le_trans this (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)) : _)
    exact le_trans h3 h1
  have hfin : (h2Q3SmpWork G NC : ℝ) ≤ 32*(x.n : ℝ) := hcomb.trans hpow
  have hn' : (h2Q3SmpWork G NC) ≤ 32*x.n := by exact_mod_cast hfin
  calc h2Q3SmpWork G NC ≤ 32*x.n := hn'
    _ ≤ 32*(h2Env pars+1) := Nat.mul_le_mul_left _ (by omega)

end

end Frontier
end APSPResearch

#print axioms APSPResearch.Frontier.h2Q3S_cost_done

end

/-! ### merged from `FrontierH2_Q3_MargMathCost` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# Proof of `h2Q3M_cost`

STATUS (marg math stubs): `h2Q3M_cost_done` proved here. `h2Q3M_caps`: conjuncts 1-5 proved as `h2q3mm_caps5` (FrontierH2_Q3_MargMathCaps5; with CapsF atoms, CapsW arithmetic, Ws workspace); conjunct 6 (Σ keys·cols ≤ polyBound 64 32 [n]) is NOT derivable from `o.Rec` (reported to main). Proved every-input
blocks are `FrontierH2_Q3_MargMathTot` (key totals), `...Vol1` (per-class pieces), `...Vol2`
(`h2q3mm_margWork_le`: margWork <= Ncl*3*M^3*(tags*cols)). Still to do: class workspace bound
(`h2Q3MWs <= 2^((4l+40)(S+1))`), FillCells/FillWork assembly with `h2q3nsmPB` (OwnersSelMcaps*),
the other four conjuncts as in `h2q3nsel_caps_done`. `h2Q3M_value_done` proved in FrontierH2_Q3_MargMathValue (core: MargMathVal1 profile membership + erased shells, Val2 the 0/1 matrix, Rad mixed-radix injectivity, Val3 class identity).

The marg work is `KM·(env+1)` by the hypothesis `H2Q3OMargCost`; the records `ng ≤ Σ keys`
(`h2Q3Owner_keys_pos`, `cols ≥ 1`) are charged to its keys term; `(L+2)^3 ≤ (|sizes|+1)^3`;
the rest `T·NC·(F(L+1)+1)+T(S+F+1)+1` is polynomial in the site count and absorbed by
`h2q3nsc_absorb`.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix

noncomputable section

theorem h2q3mm_marg {C : MixCert} {Q : H2MDictReq} {Nb : ℕ} {M : H2MMenu} {ε : ℝ} {KM N₀ : ℕ}
    (hMC : H2Q3OMargCost C Q.Cp Q.Cs M Q.F Q.Nh ε KM N₀) (hU : Q.U = M.U) (hη : Q.η = ε/4)
    {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {D : H2ADict x hp} {hc : D.AnchorsCapped}
    {F T : ℕ} (G : H2MGeom D hc F T) (hF : F = Q.F) (hI : @Fintype.card D.I D.fin ≤ h2QSites x hp)
    (hS : G.Sized) (hNh : ∀ τ f, Q.Nh ≤ ((G.fam τ).U f).h)
    (hUM : ∀ τ, UnitMatches C (G.fam τ) D.anchor) (hPack : H2MDictPack Q.U Q.Cp Q.Cs Q.η D)
    (sel : Sel C G) (entC : ∀ τ, (G.fam τ).Cls → ℕ) (smp : SmpAll C G sel)
    (hPol : H2Q3OPolGood C Nb M ε G sel entC) (hSmp : H2Q3OSmpGood C Nb G sel smp)
    (hreg : h2Regular (max Q.N (max Nb (max M.N N₀))) (foldedScratchOracleTask.pars x))
    (hreq : ∀ z, D.request z < D.tags) :
    h2Q3MargWork C G sel smp (h2Q3Owner C G sel smp hreq entC) ≤
      KM*(h2Env (foldedScratchOracleTask.pars x)+1) := by
  subst hF
  rw [hU, hη] at hPack
  have hNb : h2Regular Nb (foldedScratchOracleTask.pars x) :=
    h2Regular_mono (le_trans (le_max_left _ _) (le_max_right _ _)) hreg
  have hMN : h2Regular (max M.N N₀) (foldedScratchOracleTask.pars x) :=
    h2Regular_mono (by omega) hreg
  exact hMC D hc hI G hS hNh hUM hPack sel (fun τ c hv => (hPol hNb τ c hv).1) smp
    (fun τ => hSmp.2.2 hNb τ) entC (fun τ c hv => (hPol hNb τ c hv).2) hreq hMN

/-- `ng ≤ Σ_g keys`. -/
theorem h2q3mm_ng_le {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
    {D : H2ADict x hp} {hc : D.AnchorsCapped} {F T : ℕ} (G : H2MGeom D hc F T) (sel : Sel C G)
    (smp : SmpAll C G sel) (hreq : ∀ z, D.request z < D.tags) (entC : ∀ τ, (G.fam τ).Cls → ℕ)
    {ng : ℕ} (gs : Fin ng → Fin (h2Q3Owner C G sel smp hreq entC).groups)
    (hinj : Function.Injective gs) :
    ng ≤ ∑ g, (h2Q3Owner C G sel smp hreq entC).keys g := by
  classical
  calc ng = ∑ _s : Fin ng, 1 := by simp
    _ ≤ ∑ s, (h2Q3Owner C G sel smp hreq entC).keys (gs s) :=
        Finset.sum_le_sum fun s _ => h2Q3Owner_keys_pos C G sel smp hreq entC (gs s)
    _ = ∑ g ∈ Finset.univ.image gs, (h2Q3Owner C G sel smp hreq entC).keys g :=
        (Finset.sum_image fun a _ b _ h => hinj h).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.subset_univ _)

theorem h2Q3M_cost_done : type_of% @h2Q3M_cost := by
  intro C Q Nb M ε ps hε hε1 hFε
  obtain ⟨KS, NS, hKS⟩ := h2Q3S_cost_done C ε Q.F hε hε1 hFε
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, ℓ = C.g.sizes.length := ⟨_, rfl⟩
  obtain ⟨Kabs, Nabs, habs⟩ := h2q3nsc_absorb (Q.F+Q.F*ℓ+1)
  obtain ⟨Kz, hKz⟩ : ∃ Kz : ℕ, Kz = 24^Q.F*11^(Q.F*ℓ)*(ℓ+1)+2*24^Q.F+1 := ⟨_, rfl⟩
  refine ⟨(ℓ+1)^3+1+Kz*Kabs+KS, max NS (max 2 Nabs), ?_⟩
  intro KM N₀ hMC hU hη lim x _ hp hn source plan b hb mem live o hRec hreg
  have hregQ : h2Regular Q.N (foldedScratchOracleTask.pars x) :=
    h2Regular_mono (by omega) hreg
  have hregNb : h2Regular Nb (foldedScratchOracleTask.pars x) := h2Regular_mono (by omega) hreg
  have hregA : h2Regular Nabs (foldedScratchOracleTask.pars x) := h2Regular_mono (by omega) hreg
  have hreg2 : h2Regular (max 0 2) (foldedScratchOracleTask.pars x) :=
    h2Regular_mono (by omega) hreg
  have hR1 := h2q3nsc_reqs_pos x hp 0 hreg2
  obtain ⟨hF, hSz, hNh, hUM, hPack, hcard, hcols, hT0, hL, hnmax⟩ := h2q3mm_facts o hRec hregQ
  obtain ⟨-, hcap, -, hLn0⟩ := h2q3mmF0_base_facts o hRec
  obtain ⟨-, -, -, -, -, hPol, -, hSmp, hRt, hNC⟩ := hRec
  have hinj : Function.Injective o.gs := hRt.1
  have hX := h2q3mm_marg hMC hU hη o.G hF hcard hSz hNh hUM hPack o.sel o.entC o.smp
    hPol hSmp (h2Regular_mono (by omega) hreg) o.hreq
  set E := h2Env (foldedScratchOracleTask.pars x)+1 with hE
  have hcolsK : ∑ g, (h2Q3Owner C o.G o.sel o.smp o.hreq o.entC).keys g ≤
      h2Q3MargWork C o.G o.sel o.smp (h2Q3Owner C o.G o.sel o.smp o.hreq o.entC) := by
    unfold h2Q3MargWork
    refine le_trans ?_ (Nat.le_add_left _ _)
    have h1 : 1 ≤ (o.F+1)*o.D.cols := Nat.mul_pos (Nat.succ_pos _) hcols
    calc _ = (∑ g, (h2Q3Owner C o.G o.sel o.smp o.hreq o.entC).keys g)*1 := (mul_one _).symm
      _ ≤ (∑ g, (h2Q3Owner C o.G o.sel o.smp o.hreq o.entC).keys g)*((o.F+1)*o.D.cols) :=
          Nat.mul_le_mul_left _ h1
      _ = _ := by ring
  have hng := (h2q3mm_ng_le o.G o.sel o.smp o.hreq o.entC o.gs hinj).trans hcolsK
  have hTr := h2Q3_T_le o.G hSz hcard
  have hm2 := h2q3nsc_two_m_le x hp
  have hrest := h2q3mm_rest o.T o.NC o.F o.L ℓ o.nmax (mid x hp) (h2QSites x hp) hTr
    (by omega) hcap.1 (by rw [hℓ]; exact hL) hnmax hNC
  have habs' := habs x hp hregA
  have hreqR : (1 : ℝ) ≤ h2QReqs x hp := by exact_mod_cast hR1
  have hlogR : (1 : ℝ) ≤ ((Nat.log 2 (h2QReqs x hp) : ℕ) : ℝ)+1 := by
    have : (0 : ℝ) ≤ Nat.log 2 (h2QReqs x hp) := Nat.cast_nonneg _
    linarith
  have hY : (0 : ℝ) ≤ ((h2QSites x hp : ℝ)+1)^(Q.F+Q.F*ℓ+1) := by positivity
  have hZR : ((o.T*o.NC*(o.F*(o.L+1)+1)+o.T*(h2QSites x hp+o.F+1)+1 : ℕ) : ℝ) ≤
      ((Kz*Kabs : ℕ) : ℝ)*(E : ℝ) := by
    rw [hF] at hrest ⊢
    refine hrest.trans ?_
    have h1 : ((h2QSites x hp : ℝ)+1)^(Q.F+Q.F*ℓ+1) ≤
        (h2QReqs x hp : ℝ)*(((h2QSites x hp : ℝ)+1)^(Q.F+Q.F*ℓ+1)*
          (((Nat.log 2 (h2QReqs x hp) : ℕ) : ℝ)+1)) := by
      have := mul_le_mul hreqR (le_mul_of_one_le_right hY hlogR) hY (by positivity)
      linarith
    have h2 : (h2QReqs x hp : ℝ)*(((h2QSites x hp : ℝ)+1)^(Q.F+Q.F*ℓ+1)*
          (((Nat.log 2 (h2QReqs x hp) : ℕ) : ℝ)+1)) ≤ Kabs*(E : ℝ) := by
      simpa [hE] using habs'
    have hKz0 : (0 : ℝ) ≤ (24^Q.F*11^(Q.F*ℓ)*(ℓ+1)+2*24^Q.F+1 : ℝ) := by positivity
    have := mul_le_mul_of_nonneg_left (h1.trans h2) hKz0
    have e : ((Kz*Kabs : ℕ) : ℝ) = (24^Q.F*11^(Q.F*ℓ)*(ℓ+1)+2*24^Q.F+1 : ℝ)*Kabs := by
      rw [Nat.cast_mul, hKz]; push_cast; ring
    rw [e]; linarith
  have hZ : o.T*o.NC*(o.F*(o.L+1)+1)+o.T*(h2QSites x hp+o.F+1)+1 ≤ Kz*Kabs*E := by
    exact_mod_cast hZR
  have hSW : h2Q3SmpWork o.G o.NC ≤ KS*E := by
    have hNCu : ∀ τ, h2Q3NC (o.G.fam τ) = o.NC := fun τ => by
      unfold h2Q3NC; rw [(hLn0 τ).1, (hLn0 τ).2, hNC]
    have hreg' : h2Regular NS (foldedScratchOracleTask.pars x) := h2Regular_mono (by omega) hreg
    generalize Q.F = F' at hKS hF
    subst hF
    exact hKS o.D o.hc o.G o.NC hcard hSz hUM hNCu hreg'
  have hL3 : (o.L+2)^3 ≤ (ℓ+1)^3 := Nat.pow_le_pow_left (by rw [hℓ]; omega) 3
  unfold h2Q3MFillWork
  have e1 : (o.L+2)^3*h2Q3MargWork C o.G o.sel o.smp o.O ≤ (ℓ+1)^3*(KM*E) :=
    Nat.mul_le_mul hL3 hX
  have hX' : h2Q3MargWork C o.G o.sel o.smp o.O ≤ KM*E := hX
  have hng' : o.ng ≤ KM*E := hng.trans hX'
  have hk : ((ℓ+1)^3+1+Kz*Kabs+KS)*(KM+1)*E ≥ (ℓ+1)^3*(KM*E)+KM*E+Kz*Kabs*E+KS*E := by
    have e : ((ℓ+1)^3+1+Kz*Kabs+KS)*(KM+1)*E = ((ℓ+1)^3+1+Kz*Kabs+KS)*(KM*E)+
        ((ℓ+1)^3*E+E+Kz*Kabs*E+KS*E) := by ring
    rw [e]
    have := Nat.zero_le (((ℓ+1)^3+1+Kz*Kabs+KS)*(KM*E))
    have h1 : (ℓ+1)^3*(KM*E)+KM*E ≤ ((ℓ+1)^3+1+Kz*Kabs+KS)*(KM*E) := by
      have : ((ℓ+1)^3+1+Kz*Kabs+KS)*(KM*E) = (ℓ+1)^3*(KM*E)+KM*E+(Kz*Kabs+KS)*(KM*E) := by ring
      omega
    omega
  omega

end

end Frontier
end APSPResearch

#print axioms APSPResearch.Frontier.h2Q3M_cost_done

end

/-! ### merged from `FrontierH2_Mix_Pack` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# `h2Mix_pack`: packing into the corrected inventory

Per entry `π` and per group `((τ,c,g'),t)` of the owner:
* keys: `≤ Dm^(Z_c+ε) ≤ Dm^(Z_π)` (`ClassCounts`, `Dominates`); invalid classes have one key.
* volume: `tags · Σ_{τ,c} V(τ,c)`, with `V ≤ count·Dm^(U+B+σ-μ)` where `μ = min(ε, 1e-11)`.
  For valid classes this is `ClassCounts` with `Dominates`; for invalid ones it is `hJunk`.
  Then `tags·count·Dm^U ≤ 2·Cs·reqs·p·Dm^(η-G)` (`H2MDictPack`), and
  `2·T·#cls ≤ Dm^(μ-η)` for large mass.
* rows: `rows_sum_le` with at most `#cls·Dm^(U+R+σ-ε)` groups of `π` per route.
* columns: `Z·b+gap ≤ U` (`hZb`), and `Dm^gap ≥ 2`.
* incidences: `len·runs·#cls·Dm^(rate-ε)`, with `len ≤ 2n^(3-b₀)` and `Dm ≤ 8n^(b₀+phase)`
  (`pack_incidence`).
-/

namespace APSPResearch.Frontier
open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open scoped BigOperators
open Classical
noncomputable section

theorem pack_list_min {α : Type*} (l : List α) (f : α → ℝ) (h : ∀ a ∈ l, 0 < f a) :
    ∃ g > 0, ∀ a ∈ l, g ≤ f a := by
  induction l with
  | nil => exact ⟨1, one_pos, fun a ha => (List.not_mem_nil ha).elim⟩
  | cons b l ih =>
    obtain ⟨g, hg, hl⟩ := ih fun a ha => h a (List.mem_cons_of_mem _ ha)
    refine ⟨min g (f b), lt_min hg (h b List.mem_cons_self), fun a ha => ?_⟩
    rcases List.mem_cons.1 ha with rfl | ha
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (hl a ha)

/-- The finite gaps of a menu. -/
theorem pack_gaps (M : H2MMenu) (ε : ℝ) (hlen : 0 < M.entries.length)
    (hrate : M.rate = savedHighSparseReadBudget+4*ε) :
    (∃ g > 0, ∀ e ∈ M.entries, e.base.Z*e.base.b+g ≤ M.U) ∧ 4*ε < 1/10^10 := by
  refine ⟨?_, ?_⟩
  · obtain ⟨g, hg, hl⟩ := pack_list_min M.entries (fun e => M.U-e.base.Z*e.base.b)
      fun e he => sub_pos.2 (M.hZb e he)
    exact ⟨g, hg, fun e he => by linarith [hl e he]⟩
  · have he := List.get_mem M.entries ⟨0, hlen⟩
    have h := M.hReserve _ he
    have h1 := (M.entries.get ⟨0, hlen⟩).base.hδ
    have h2 := (M.entries.get ⟨0, hlen⟩).hσ
    rw [hrate] at h
    linarith

/-- **Class facts.** For a class `(τ,c)` with entry `π`: keys, volume and routes, against
the entry's reserves. Valid classes use `ClassCounts` and `Dominates`; invalid classes have
one key and no routes, and sit at entry `0` (`hJunk`). -/
theorem pack_class (C : MixCert) {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {D : H2ADict x hp}
    {hc : D.AnchorsCapped} {F T : ℕ} (G : H2MGeom D hc F T) (sel : Sel C G)
    (smp : SmpAll C G sel) (M : H2MMenu) (ε : ℝ) (hε : 0 < ε) (entryOf : ClassRate → ℕ)
    (hSized : G.Sized)
    (hcnt : ∀ τ c, (G.fam τ).ValidCls D.anchor c →
      ClassCounts C (G.fam τ) D.anchor (sel τ) (smp τ) c ε)
    (hdom : ∀ τ c, (G.fam τ).ValidCls D.anchor c →
      ∃ h : entryOf (classRate C (G.fam τ) (sel τ c) c) < M.entries.length,
        Dominates ε M.U M.rate (M.entries.get ⟨_, h⟩) (classRate C (G.fam τ) (sel τ c) c))
    (τ : Fin T) (c : (G.fam τ).Cls) (π : Fin M.entries.length)
    (hπ : (if (G.fam τ).ValidCls D.anchor c then entryOf (classRate C (G.fam τ) (sel τ c) c)
      else 0) = π.val) :
    (∀ g', ((cSys C G sel smp τ c).keys g' : ℝ) ≤
      ((2:ℝ)^(2*mid x hp))^(M.entries.get π).base.Z) ∧
    (∑ g', ((cSys C G sel smp τ c).keys g' : ℝ)) ≤ (D.count : ℝ)*
      ((2:ℝ)^(2*mid x hp))^(M.U+(M.entries.get π).base.B+(M.entries.get π).σ-min ε (1/10^11)) ∧
    (∀ q, (((cSys C G sel smp τ c).route q).card : ℝ) ≤
      ((2:ℝ)^(2*mid x hp))^(M.U+(M.entries.get π).base.R+(M.entries.get π).σ-ε)) ∧
    (∀ q, (((cSys C G sel smp τ c).route q).card : ℝ) ≤ ((2:ℝ)^(2*mid x hp))^(M.rate-ε)) := by
  have hDm1 : (1:ℝ) ≤ (2:ℝ)^(2*mid x hp) := one_le_pow₀ one_le_two
  have hμ1 : min ε (1/10^11) ≤ ε := min_le_left _ _
  have hμ2 : min ε (1/10^11) ≤ 1/10^11 := min_le_right _ _
  have hcnt1 : (1:ℝ) ≤ D.count := by exact_mod_cast H2ADict.count_pos D
  by_cases hv : (G.fam τ).ValidCls D.anchor c
  · rw [if_pos hv] at hπ
    obtain ⟨h1, h2, h3⟩ := hcnt τ c hv
    obtain ⟨hlt, hD⟩ := hdom τ c hv
    have hπ' : (⟨_, hlt⟩ : Fin M.entries.length) = π := Fin.ext hπ
    rw [hπ'] at hD
    obtain ⟨d1, d2, d3, -, d5⟩ := hD
    have hm : (2:ℝ)^(G.fam τ).mass = (2:ℝ)^(2*mid x hp) := by rw [hSized.2.1 τ]
    rw [hm] at h1 h2 h3
    have hbc : ((G.fam τ).baseCount D.anchor : ℝ) ≤ D.count := by
      exact_mod_cast hSized.2.2.1 τ
    refine ⟨fun g' => (h1 g').trans
        (Real.rpow_le_rpow_of_exponent_le hDm1 (by linarith)), ?_, fun q => (h3 q).trans
        (Real.rpow_le_rpow_of_exponent_le hDm1 (by linarith)), fun q => (h3 q).trans
        (Real.rpow_le_rpow_of_exponent_le hDm1 (by linarith))⟩
    refine h2.trans (mul_le_mul hbc (Real.rpow_le_rpow_of_exponent_le hDm1 (by linarith))
      (by positivity) (by positivity))
  · rw [if_neg hv] at hπ
    obtain ⟨hV, hR⟩ := cSys_invalid C G sel smp τ c hv
    have hlen : 0 < M.entries.length := lt_of_le_of_lt (Nat.zero_le _) π.isLt
    have hπ0 : π = ⟨0, hlen⟩ := Fin.ext hπ.symm
    have hJ := M.hJunk hlen
    rw [← hπ0] at hJ
    have hZ := (M.entries.get π).base.hZ
    refine ⟨fun g' => ?_, ?_, fun q => ?_, fun q => ?_⟩
    · have := Finset.single_le_sum (f := fun g => ((cSys C G sel smp τ c).keys g : ℝ))
        (fun g _ => Nat.cast_nonneg _) (Finset.mem_univ g')
      rw [hV] at this
      exact this.trans (Real.one_le_rpow hDm1 hZ)
    · rw [hV]
      have : (1:ℝ) ≤ ((2:ℝ)^(2*mid x hp))^(M.U+(M.entries.get π).base.B+(M.entries.get π).σ-
          min ε (1/10^11)) := Real.one_le_rpow hDm1 (by linarith)
      nlinarith
    · rw [hR q]; simp only [Finset.card_empty, Nat.cast_zero]; positivity
    · rw [hR q]; simp only [Finset.card_empty, Nat.cast_zero]; positivity

theorem toOwner_route_entry_card {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {D : H2ADict x hp}
    (S : Mix.MixSys (Fin (x.len*runs x hp)) D.Base) (entry tag : S.G → ℕ) (O : H2MOwner D)
    (hO : O = toOwner S entry tag) (z : Fin (x.len*runs x hp)) (π : ℕ) :
    ((O.route z).filter (· ∈ Finset.univ.filter (fun g => O.entry g = π))).card =
      ((S.route z).filter (fun a => entry a = π)).card := by
  subst hO
  have : ((toOwner S entry tag).route z).filter
      (· ∈ Finset.univ.filter (fun g => (toOwner S entry tag).entry g = π)) =
      ((S.route z).filter (fun a => entry a = π)).map (Fintype.equivFin S.G).toEmbedding := by
    ext g
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hg, he⟩
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 hg
      exact Finset.mem_map.2 ⟨a, Finset.mem_filter.2 ⟨ha, (congrArg entry ((Fintype.equivFin S.G).symm_apply_apply a)).symm.trans he⟩, rfl⟩
    · intro hg
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 hg
      exact ⟨Finset.mem_map_of_mem _ (Finset.mem_filter.1 ha).1,
        (congrArg entry ((Fintype.equivFin S.G).symm_apply_apply a)).trans
          (Finset.mem_filter.1 ha).2⟩
  rw [this]
  exact Finset.card_map _

theorem pack_card_cls {F : ℕ} (fam : Mix.UnitFam F) (K : ℕ) (hK : fam.nmax+1 ≤ K) :
    (Fintype.card fam.Cls : ℝ) ≤ (K : ℝ)^(F*(fam.L+1)) := by
  have e : Fintype.card fam.Cls = ((fam.nmax+1)^(fam.L+1))^F := by
    simp [Mix.UnitFam.Cls]
  rw [e, ← pow_mul, mul_comm (fam.L+1)]
  push_cast
  exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast hK) _

/-- **`h2Mix_pack`.** -/
theorem h2Mix_pack_done : type_of% @h2Mix_pack := by
  intro C Cp Cs ε hε M entryOf F hF hlen hrate hCsE
  obtain ⟨⟨gZ, hgZ, hZb⟩, hε4⟩ := pack_gaps M ε hlen hrate
  have hμη : ε/4 < min ε (1/10^11) := lt_min (by linarith) (by linarith)
  have hrate0 : 0 ≤ M.rate := by rw [hrate]; linarith [menu_budgets_nonneg.2.1]
  have hrowC := M.hRowC
  obtain ⟨N1, hN1⟩ := pack_absorb 2 ((F-1)+F*C.g.sizes.length) (min ε (1/10^11)-ε/4)
    (by linarith)
  obtain ⟨N2, hN2⟩ := pack_absorb (2*max Cp 1) (1+F*C.g.sizes.length) ε hε
  obtain ⟨N3, hN3⟩ := pack_absorb (2*8^M.rate/M.rowC) (1+F*C.g.sizes.length) ε hε
  obtain ⟨N4, hN4⟩ := pack_absorb 2 0 gZ hgZ
  refine ⟨max N1 (max N2 (max N3 N4)), ?_⟩
  intro x _ hp D hc T G hreq hSz hh hU hP sel smp hsmp hgood hcnt hdom hreg
  intro Dm reqs
  obtain ⟨hn2, hlenn, hDmn⟩ := pack_incidence hp hreg
  -- a request exists, so a partition exists and the mass is large
  have hs0 : 0 < x.s := by
    obtain ⟨-, hs, -, -⟩ := hreg
    have e : x.s = rationalPowerBlockSize x.n 4460277595135337 100000000000000000 := hs
    rw [e]; exact Nat.succ_pos _
  have hlen0 : 0 < x.len*runs x hp := by
    have h1 : 0 < (x.n+x.s-1)/x.s := Nat.div_pos (by omega) hs0
    have h2 : 0 < x.n*x.n := by positivity
    have : 0 < x.len := Nat.mul_pos h1 h2
    exact Nat.mul_pos this (Nat.succ_pos _)
  set m := 2*mid x hp with hm
  have hmN : max N1 (max N2 (max N3 N4)) ≤ m := by
    let τ0 := G.pick (D.query ⟨0, hlen0⟩)
    have e1 : (G.fam τ0).mass = m := hSz.2.1 τ0
    have e2 : ((G.fam τ0).U ⟨0, hF⟩).h ≤ (G.fam τ0).mass :=
      Finset.single_le_sum (f := fun f => ((G.fam τ0).U f).h) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ _)
    have := hh τ0 ⟨0, hF⟩
    omega
  have hDm0 : (0:ℝ) < Dm := by positivity
  have hDm1 : (1:ℝ) ≤ Dm := one_le_pow₀ one_le_two
  have hDmr : ∀ y : ℝ, Dm^y = (2:ℝ)^(y*m) := by
    intro y
    show ((2:ℝ)^(2*mid x hp))^y = _
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), hm]
    push_cast; ring_nf
  -- sizes
  have hK0 : (1:ℝ) ≤ ((11*m+3 : ℕ) : ℝ) := by
    have : 1 ≤ 11*m+3 := by omega
    exact_mod_cast this
  have hT : (T : ℝ) ≤ ((11*m+3 : ℕ) : ℝ)^(F-1) := by
    refine hSz.1.trans (pow_le_pow_left₀ (by positivity) ?_ _)
    refine max_le hK0 ?_
    exact_mod_cast pack_I_le D
  have hcls : ∀ τ, (Fintype.card (G.fam τ).Cls : ℝ) ≤ ((11*m+3 : ℕ) : ℝ)^(F*C.g.sizes.length) := by
    intro τ
    rw [← (hU τ).1]
    refine pack_card_cls _ _ ?_
    have := hSz.2.2.2 τ
    rw [hSz.2.1 τ] at this
    omega
  have hruns : (runs x hp : ℝ) ≤ ((11*m+3 : ℕ) : ℝ) := by exact_mod_cast pack_runs_le hp
  -- absorptions
  have A1 := hN1 m (le_of_max_le_left hmN)
  have A2 := hN2 m (le_of_max_le_left (le_of_max_le_right hmN))
  have A3 := hN3 m (le_of_max_le_left (le_of_max_le_right (le_of_max_le_right hmN)))
  have A4 := hN4 m (le_of_max_le_right (le_of_max_le_right (le_of_max_le_right hmN)))
  rw [← hDmr] at A1 A2 A3 A4
  -- dictionary packing
  obtain ⟨hc1, hc2, htc, hpairs, hvol, -⟩ := hP
  have hcols : (0:ℝ) < D.cols := lt_of_lt_of_le (by positivity) hc1
  obtain ⟨Kc, hKc⟩ : ∃ Kc : ℝ, Kc = ((11*m+3 : ℕ) : ℝ)^(F*C.g.sizes.length) := ⟨_, rfl⟩
  have hKc0 : 0 ≤ Kc := by rw [hKc]; positivity
  have hclsK : ∀ τ, (Fintype.card (G.fam τ).Cls : ℝ) ≤ Kc := fun τ => hKc ▸ hcls τ
  -- the entry of a class is in range
  have hentry : ∀ τ (c : (G.fam τ).Cls), (if (G.fam τ).ValidCls D.anchor c then
      entryOf (classRate C (G.fam τ) (sel τ c) c) else 0) < M.entries.length := by
    intro τ c
    split_ifs with hv
    · exact (hdom τ c hv).1
    · exact hlen
  set K11 : ℝ := ((11*m+3 : ℕ) : ℝ) with hK11
  have hKc1 : K11^(1+F*C.g.sizes.length) = K11*Kc := by
    rw [hKc, pow_add, pow_one]
  have hTK : 2*((T : ℝ)*Kc) ≤ Dm^(min ε (1/10^11)-ε/4) := by
    refine le_trans ?_ A1
    rw [pow_add, ← hKc]
    have := mul_le_mul_of_nonneg_right hT hKc0
    linarith
  have hc1' : Dm^M.U/2 ≤ (D.cols : ℝ) := hc1
  have hvol' : (D.tags : ℝ)*D.cols*D.count ≤
      Cs*reqs*x.p*Dm^(ε/4-savedHighProductPrimeGain) := hvol
  have hpairs' : (((Finset.univ : Finset (Fin (x.len*runs x hp))).image
      (fun z => (D.query z, D.request z))).card : ℝ) ≤ Cp*reqs*(runs x hp : ℝ)/D.cols := hpairs
  have hreqs0 : 0 ≤ reqs := Nat.cast_nonneg _
  -- tags of the owner system
  have htagS : ∀ z (a : (ownerSys C G sel smp hreq).G),
      a ∈ (ownerSys C G sel smp hreq).route z → D.request z = a.2.val := by
    intro z a ha
    have : a.2 ∈ ({(⟨D.request z, hreq z⟩ : Fin D.tags)} : Finset _) :=
      (Finset.mem_product.1 ha).2
    rw [Finset.mem_singleton.1 this]
  -- a class's share of a route, under an indicator of its entry
  have hroute : ∀ z (Ψ : ℝ) (P : (ownerSys C G sel smp hreq).G → Prop) [DecidablePred P] (hΨ : 0 ≤ Ψ),
      (∀ τ c (g' : (cSys C G sel smp τ c).G) (t : Fin D.tags),
          P ((⟨τ, c, g'⟩, t) : OG C G sel smp) →
        (((cSys C G sel smp τ c).route (G.qword τ (D.query z))).card : ℝ) ≤ Ψ) →
      (∀ τ c (g' : (cSys C G sel smp τ c).G) t t', P ((⟨τ, c, g'⟩, t) : OG C G sel smp) →
        ∀ g'' : (cSys C G sel smp τ c).G, P ((⟨τ, c, g''⟩, t') : OG C G sel smp)) →
      (((ownerSys C G sel smp hreq).route z).filter P).card ≤ Kc*Ψ := by
    intro z Ψ P _ hΨ hcls' hP
    rw [Finset.card_filter]
    push_cast
    refine le_trans (le_of_eq (ownerSys_route_sum C G sel smp hreq z
      (fun a => if P a then (1:ℝ) else 0))) ?_
    refine le_trans (Finset.sum_le_sum (g := fun _ => Ψ) fun c _ => ?_) ?_
    · by_cases hc' : ∃ g', P ((⟨G.pick (D.query z), c, g'⟩, ⟨D.request z, hreq z⟩) : OG C G sel smp)
      · obtain ⟨g0, hg0⟩ := hc'
        have hall := fun g'' t' => hP _ c g0 _ t' hg0 g''
        refine le_trans (le_of_eq ?_) (hcls' _ c g0 _ hg0)
        rw [Finset.card_eq_sum_ones, Nat.cast_sum]
        refine Finset.sum_congr rfl fun g' _ => ?_
        rw [Nat.cast_one]
        exact if_pos (hall g' _)
      · push_neg at hc'
        exact le_trans (le_of_eq (Finset.sum_eq_zero fun g' _ => if_neg (hc' g'))) hΨ
    · rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
      exact mul_le_mul_of_nonneg_right (hclsK _) hΨ
  set O := toOwner (ownerSys C G sel smp hreq) (entryFn C G sel smp hreq entryOf)
    (fun g => g.2.val) with hO
  refine ⟨?_, fun π => ?_, ?_⟩
  · -- entries in range
    intro g
    show entryFn C G sel smp hreq entryOf ((Fintype.equivFin _).symm g) < _
    generalize (Fintype.equivFin (ownerSys C G sel smp hreq).G).symm g = g0
    rcases g0 with ⟨⟨τ, c, g'⟩, t⟩
    exact hentry τ c
  · intro e
    refine ⟨?_, ?_, ?_, ?_, hc2⟩
    · -- keys
      intro g hg
      change entryFn C G sel smp hreq entryOf ((Fintype.equivFin _).symm g) = π.val at hg
      show 0 < (ownerSys C G sel smp hreq).keys ((Fintype.equivFin _).symm g) ∧
        ((ownerSys C G sel smp hreq).keys ((Fintype.equivFin _).symm g) : ℝ) ≤ Dm^e.base.Z
      generalize (Fintype.equivFin (ownerSys C G sel smp hreq).G).symm g = g0 at hg ⊢
      rcases g0 with ⟨⟨τ, c, g'⟩, t⟩
      obtain ⟨k1, -, -, -⟩ := pack_class C G sel smp M ε hε entryOf hSz hcnt hdom τ c π hg
      exact ⟨cSys_keys_pos C G sel smp τ c g', k1 g'⟩
    · -- volume
      rw [hO, toOwner_keys_sum]
      have hX0 : 0 ≤ (D.count : ℝ)*Dm^(M.U+e.base.B+e.σ-min ε (1/10^11)) := by positivity
      have hclass : ∀ (t : Fin D.tags) (τ : Fin T) (c : (G.fam τ).Cls),
          (∑ g' : (cSys C G sel smp τ c).G,
            (if entryFn C G sel smp hreq entryOf ((⟨τ, c, g'⟩, t) : OG C G sel smp) = π.val then
              ((cSys C G sel smp τ c).keys g' : ℝ) else 0)) ≤
            (D.count : ℝ)*Dm^(M.U+e.base.B+e.σ-min ε (1/10^11)) := by
        intro t τ c
        by_cases hE : (if (G.fam τ).ValidCls D.anchor c then
            entryOf (classRate C (G.fam τ) (sel τ c) c) else 0) = π.val
        · refine le_trans (le_of_eq (Finset.sum_congr rfl fun g' _ => if_pos hE)) ?_
          exact (pack_class C G sel smp M ε hε entryOf hSz hcnt hdom τ c π hE).2.1
        · exact le_trans (le_of_eq (Finset.sum_eq_zero fun g' _ => if_neg hE)) hX0
      refine le_trans (le_of_eq (ownerSys_sum C G sel smp hreq (fun g0 =>
        if entryFn C G sel smp hreq entryOf g0 = π.val then
          ((ownerSys C G sel smp hreq).keys g0 : ℝ) else 0))) ?_
      refine le_trans (Finset.sum_le_sum fun t _ => Finset.sum_le_sum fun τ _ =>
        Finset.sum_le_sum fun c _ => hclass t τ c) ?_
      refine le_trans (Finset.sum_le_sum fun t _ => Finset.sum_le_sum fun τ _ =>
        (show _ ≤ Kc*((D.count : ℝ)*Dm^(M.U+e.base.B+e.σ-min ε (1/10^11))) by
          rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
          exact mul_le_mul_of_nonneg_right (hclsK τ) hX0)) ?_
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fin]
      rw [hCsE e (List.get_mem _ _)]
      have r1 : Dm^(M.U+e.base.B+e.σ-min ε (1/10^11)) =
          Dm^M.U*Dm^(e.base.B+e.σ-min ε (1/10^11)) := by
        rw [← Real.rpow_add hDm0]; congr 1; ring
      have r2 : Dm^(e.σ-savedHighProductPrimeGain)*Dm^e.base.B =
          Dm^(min ε (1/10^11)-ε/4)*(Dm^(ε/4-savedHighProductPrimeGain)*
            Dm^(e.base.B+e.σ-min ε (1/10^11))) := by
        rw [← Real.rpow_add hDm0, ← Real.rpow_add hDm0, ← Real.rpow_add hDm0]; congr 1; ring
      have hW : 0 ≤ Cs*reqs*x.p*Dm^(ε/4-savedHighProductPrimeGain) :=
        le_trans (by positivity) hvol'
      have hu : (D.tags : ℝ)*D.count*Dm^M.U ≤ 2*(Cs*reqs*x.p*Dm^(ε/4-savedHighProductPrimeGain)) := by
        have : (D.tags : ℝ)*D.count*Dm^M.U ≤ D.tags*D.count*(2*D.cols) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        linarith
      have hb : 0 ≤ Dm^(e.base.B+e.σ-min ε (1/10^11)) := by positivity
      calc (D.tags : ℝ)*(T*(Kc*(D.count*Dm^(M.U+e.base.B+e.σ-min ε (1/10^11)))))
          = ((T : ℝ)*Kc)*(((D.tags : ℝ)*D.count*Dm^M.U)*Dm^(e.base.B+e.σ-min ε (1/10^11))) := by
            rw [r1]; ring
        _ ≤ ((T : ℝ)*Kc)*((2*(Cs*reqs*x.p*Dm^(ε/4-savedHighProductPrimeGain)))*
              Dm^(e.base.B+e.σ-min ε (1/10^11))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hu hb)
              (mul_nonneg (Nat.cast_nonneg _) hKc0)
        _ = (2*((T : ℝ)*Kc))*((Cs*reqs*x.p*Dm^(ε/4-savedHighProductPrimeGain))*
              Dm^(e.base.B+e.σ-min ε (1/10^11))) := by ring
        _ ≤ Dm^(min ε (1/10^11)-ε/4)*((Cs*reqs*x.p*Dm^(ε/4-savedHighProductPrimeGain))*
              Dm^(e.base.B+e.σ-min ε (1/10^11))) :=
            mul_le_mul_of_nonneg_right hTK (mul_nonneg hW hb)
        _ = Cs*reqs*x.p*Dm^(e.σ-savedHighProductPrimeGain)*Dm^e.base.B := by
            rw [show Cs*reqs*(x.p : ℝ)*Dm^(e.σ-savedHighProductPrimeGain)*Dm^e.base.B =
              Cs*reqs*x.p*(Dm^(e.σ-savedHighProductPrimeGain)*Dm^e.base.B) by ring, r2]; ring
    · -- rows
      refine le_trans (rows_sum_le O _ (Kc*Dm^(M.U+e.base.R+e.σ-ε)) ?_ ?_ ?_) ?_
      · intro z g hg
        obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 hg
        show D.request z = ((Fintype.equivFin _).symm ((Fintype.equivFin _) a)).2.val
        rw [Equiv.symm_apply_apply]; exact htagS z a ha
      · intro z z' hq hr
        show Finset.map _ ((ownerSys C G sel smp hreq).route z) =
          Finset.map _ ((ownerSys C G sel smp hreq).route z')
        rw [ownerSys_route_eq C G sel smp hreq z z' hq hr]
      · intro z
        refine le_trans (le_of_eq (congrArg (Nat.cast : ℕ → ℝ) (toOwner_route_entry_card
          (ownerSys C G sel smp hreq) (entryFn C G sel smp hreq entryOf) (fun g => g.2.val) O hO z
            π.val))) ?_
        exact hroute z _ (fun a => entryFn C G sel smp hreq entryOf a = π.val) (by positivity)
          (fun τ c g' t hE => (pack_class C G sel smp M ε hε entryOf hSz hcnt hdom τ c π hE).2.2.1 _)
          (fun _ _ _ _ _ h _ => h)
      · have hP0 : (0:ℝ) ≤ ((Finset.univ.image fun z : Fin (x.len*runs x hp) =>
          (D.query z, D.request z)).card : ℝ) := Nat.cast_nonneg _
        generalize ((Finset.univ.image fun z : Fin (x.len*runs x hp) =>
          (D.query z, D.request z)).card : ℝ) = Pc at hpairs' hP0 ⊢
        have hQ0 : 0 ≤ reqs*(runs x hp : ℝ) := mul_nonneg hreqs0 (Nat.cast_nonneg _)
        have hPc : Pc*D.cols ≤ max Cp 1*(reqs*runs x hp) := by
          have h1 := (le_div_iff₀ hcols).1 hpairs'
          have h2 : Cp*(reqs*runs x hp) ≤ max Cp 1*(reqs*runs x hp) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) hQ0
          linarith
        have hu2 : Pc*Dm^M.U ≤ 2*(max Cp 1*(reqs*runs x hp)) := by
          have : Pc*Dm^M.U ≤ Pc*(2*D.cols) := mul_le_mul_of_nonneg_left (by linarith) hP0
          linarith
        have hA2 : 2*max Cp 1*((runs x hp : ℝ)*Kc) ≤ Dm^ε := by
          refine le_trans ?_ A2
          rw [hKc1]
          have h1 : (runs x hp : ℝ)*Kc ≤ K11*Kc := mul_le_mul_of_nonneg_right hruns hKc0
          have h2 : (0:ℝ) ≤ 2*max Cp 1 := by have := le_max_right Cp 1; linarith
          have := mul_le_mul_of_nonneg_left h1 h2
          linarith
        have r1 : Dm^(M.U+e.base.R+e.σ-ε) = Dm^M.U*Dm^(e.base.R+e.σ-ε) := by
          rw [← Real.rpow_add hDm0]; congr 1; ring
        have r2 : Dm^e.σ*Dm^e.base.R = Dm^ε*Dm^(e.base.R+e.σ-ε) := by
          rw [← Real.rpow_add hDm0, ← Real.rpow_add hDm0]; congr 1; ring
        have hr0 : 0 ≤ Dm^(e.base.R+e.σ-ε) := by positivity
        calc Pc*(Kc*Dm^(M.U+e.base.R+e.σ-ε)) = Kc*(Pc*Dm^M.U)*Dm^(e.base.R+e.σ-ε) := by
              rw [r1]; ring
          _ ≤ Kc*(2*(max Cp 1*(reqs*runs x hp)))*Dm^(e.base.R+e.σ-ε) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu2 hKc0) hr0
          _ = (2*max Cp 1*((runs x hp : ℝ)*Kc))*(reqs*Dm^(e.base.R+e.σ-ε)) := by ring
          _ ≤ Dm^ε*(reqs*Dm^(e.base.R+e.σ-ε)) :=
              mul_le_mul_of_nonneg_right hA2 (mul_nonneg hreqs0 hr0)
          _ = reqs*Dm^e.σ*Dm^e.base.R := by rw [mul_assoc reqs, r2]; ring
    · -- columns
      have hz := hZb e (List.get_mem _ _)
      have A4' : (2:ℝ) ≤ Dm^gZ := by simpa using A4
      calc Dm^(e.base.Z*e.base.b) ≤ Dm^(M.U-gZ) :=
            Real.rpow_le_rpow_of_exponent_le hDm1 (by linarith)
        _ = Dm^M.U/Dm^gZ := Real.rpow_sub hDm0 _ _
        _ ≤ Dm^M.U/2 := div_le_div_of_nonneg_left (by positivity) two_pos A4'
        _ ≤ D.cols := hc1
  · -- incidences
    have hz : ∀ z, (((O.route z).card : ℕ) : ℝ) ≤ Kc*Dm^(M.rate-ε) := by
      intro z
      have e1 : (O.route z).card = ((ownerSys C G sel smp hreq).route z).card := by
        rw [hO]; exact Finset.card_map _
      have e2 : ((ownerSys C G sel smp hreq).route z).card =
          (((ownerSys C G sel smp hreq).route z).filter (fun _ => True)).card := by
        rw [Finset.filter_true_of_mem fun _ _ => trivial]
      rw [e1, e2]
      exact hroute z _ (fun _ => True) (by positivity)
        (fun τ c g' t _ => (pack_class C G sel smp M ε hε entryOf hSz hcnt hdom τ c
          ⟨_, hentry τ c⟩ rfl).2.2.2 _)
        (fun _ _ _ _ _ _ _ => trivial)
    rw [Nat.cast_sum]
    refine le_trans (Finset.sum_le_sum fun z _ => hz z) ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hn0 : (0:ℝ) < x.n := by exact_mod_cast (by omega : 0 < x.n)
    have hR : Dm^M.rate ≤ 8^M.rate*(x.n:ℝ)^((fullFoldWitnessBlockExponent+
        h2Phase (foldedScratchOracleTask.pars x))*M.rate) := by
      calc Dm^M.rate ≤ (8*(x.n:ℝ)^(fullFoldWitnessBlockExponent+
            h2Phase (foldedScratchOracleTask.pars x)))^M.rate :=
            Real.rpow_le_rpow hDm0.le hDmn hrate0
        _ = _ := by rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hn0.le]
    have hA3 : 2*8^M.rate*(K11*Kc) ≤ M.rowC*Dm^ε := by
      have := A3
      rw [hKc1, div_mul_eq_mul_div, div_le_iff₀ hrowC] at this
      linarith
    have hE0 : 0 < Dm^ε := by positivity
    unfold savedHighSparseIncidenceExponent
    rw [Real.rpow_add hn0, Real.rpow_sub hDm0, Nat.cast_mul]
    have hN1 : 0 ≤ (x.n:ℝ)^(3-fullFoldWitnessBlockExponent) := by positivity
    have hN2 : 0 ≤ (x.n:ℝ)^((fullFoldWitnessBlockExponent+
        h2Phase (foldedScratchOracleTask.pars x))*M.rate) := by positivity
    have key : (x.len:ℝ)*runs x hp*(Kc*Dm^M.rate) ≤ (M.rowC*Dm^ε)*
        ((x.n:ℝ)^(3-fullFoldWitnessBlockExponent)*(x.n:ℝ)^((fullFoldWitnessBlockExponent+
          h2Phase (foldedScratchOracleTask.pars x))*M.rate)) := by
      calc (x.len:ℝ)*runs x hp*(Kc*Dm^M.rate)
          ≤ (2*(x.n:ℝ)^(3-fullFoldWitnessBlockExponent))*K11*(Kc*(8^M.rate*
              (x.n:ℝ)^((fullFoldWitnessBlockExponent+
                h2Phase (foldedScratchOracleTask.pars x))*M.rate))) := by
            apply mul_le_mul (mul_le_mul hlenn hruns (Nat.cast_nonneg _) (by positivity))
              (mul_le_mul_of_nonneg_left hR hKc0) (mul_nonneg hKc0 (by positivity))
            have : (0:ℝ) ≤ K11 := by linarith
            positivity
        _ = (2*8^M.rate*(K11*Kc))*((x.n:ℝ)^(3-fullFoldWitnessBlockExponent)*
              (x.n:ℝ)^((fullFoldWitnessBlockExponent+
                h2Phase (foldedScratchOracleTask.pars x))*M.rate)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hA3 (mul_nonneg hN1 hN2)
    calc (x.len:ℝ)*runs x hp*(Kc*(Dm^M.rate/Dm^ε))
        = (x.len:ℝ)*runs x hp*(Kc*Dm^M.rate)/Dm^ε := by ring
      _ ≤ (M.rowC*Dm^ε)*((x.n:ℝ)^(3-fullFoldWitnessBlockExponent)*(x.n:ℝ)^((fullFoldWitnessBlockExponent+
          h2Phase (foldedScratchOracleTask.pars x))*M.rate))/Dm^ε :=
          div_le_div_of_nonneg_right key hE0.le
      _ = _ := by field_simp

end
end APSPResearch.Frontier

#print axioms APSPResearch.Frontier.pack_gaps
#print axioms APSPResearch.Frontier.pack_class
#print axioms APSPResearch.Frontier.pack_card_cls
#print axioms APSPResearch.Frontier.h2Mix_pack_done

end

/-! ### merged from `FrontierH2_Q3_OwnerDecPack` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch.Frontier
open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open scoped BigOperators
open Classical
noncomputable section

/-- **Class facts.** For a class `(τ,c)` with entry `π`: keys, volume and routes, against
the entry's reserves. Valid classes use `ClassCounts` and `Dominates`; invalid classes have
one key and no routes, and sit at entry `0` (`hJunk`). -/
theorem pack_class_dec (C : MixCert) {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {D : H2ADict x hp}
    {hc : D.AnchorsCapped} {F T : ℕ} (G : H2MGeom D hc F T) (sel : Sel C G)
    (smp : SmpAll C G sel) (M : H2MMenu) (ε : ℝ) (hε : 0 < ε) (entC : ∀ τ, (G.fam τ).Cls → ℕ)
    (hSized : G.Sized)
    (hcnt : ∀ τ c, (G.fam τ).ValidCls D.anchor c →
      ClassCounts C (G.fam τ) D.anchor (sel τ) (smp τ) c ε)
    (hdom : ∀ τ c, (G.fam τ).ValidCls D.anchor c →
      ∃ h : entC τ c < M.entries.length,
        Dominates ε M.U M.rate (M.entries.get ⟨_, h⟩) (classRate C (G.fam τ) (sel τ c) c))
    (τ : Fin T) (c : (G.fam τ).Cls) (π : Fin M.entries.length)
    (hπ : (if (G.fam τ).ValidCls D.anchor c then entC τ c
      else 0) = π.val) :
    (∀ g', ((cSys C G sel smp τ c).keys g' : ℝ) ≤
      ((2:ℝ)^(2*mid x hp))^(M.entries.get π).base.Z) ∧
    (∑ g', ((cSys C G sel smp τ c).keys g' : ℝ)) ≤ (D.count : ℝ)*
      ((2:ℝ)^(2*mid x hp))^(M.U+(M.entries.get π).base.B+(M.entries.get π).σ-min ε (1/10^11)) ∧
    (∀ q, (((cSys C G sel smp τ c).route q).card : ℝ) ≤
      ((2:ℝ)^(2*mid x hp))^(M.U+(M.entries.get π).base.R+(M.entries.get π).σ-ε)) ∧
    (∀ q, (((cSys C G sel smp τ c).route q).card : ℝ) ≤ ((2:ℝ)^(2*mid x hp))^(M.rate-ε)) := by
  have hDm1 : (1:ℝ) ≤ (2:ℝ)^(2*mid x hp) := one_le_pow₀ one_le_two
  have hμ1 : min ε (1/10^11) ≤ ε := min_le_left _ _
  have hμ2 : min ε (1/10^11) ≤ 1/10^11 := min_le_right _ _
  have hcnt1 : (1:ℝ) ≤ D.count := by exact_mod_cast H2ADict.count_pos D
  by_cases hv : (G.fam τ).ValidCls D.anchor c
  · rw [if_pos hv] at hπ
    obtain ⟨h1, h2, h3⟩ := hcnt τ c hv
    obtain ⟨hlt, hD⟩ := hdom τ c hv
    have hπ' : (⟨_, hlt⟩ : Fin M.entries.length) = π := Fin.ext hπ
    rw [hπ'] at hD
    obtain ⟨d1, d2, d3, -, d5⟩ := hD
    have hm : (2:ℝ)^(G.fam τ).mass = (2:ℝ)^(2*mid x hp) := by rw [hSized.2.1 τ]
    rw [hm] at h1 h2 h3
    have hbc : ((G.fam τ).baseCount D.anchor : ℝ) ≤ D.count := by
      exact_mod_cast hSized.2.2.1 τ
    refine ⟨fun g' => (h1 g').trans
        (Real.rpow_le_rpow_of_exponent_le hDm1 (by linarith)), ?_, fun q => (h3 q).trans
        (Real.rpow_le_rpow_of_exponent_le hDm1 (by linarith)), fun q => (h3 q).trans
        (Real.rpow_le_rpow_of_exponent_le hDm1 (by linarith))⟩
    refine h2.trans (mul_le_mul hbc (Real.rpow_le_rpow_of_exponent_le hDm1 (by linarith))
      (by positivity) (by positivity))
  · rw [if_neg hv] at hπ
    obtain ⟨hV, hR⟩ := cSys_invalid C G sel smp τ c hv
    have hlen : 0 < M.entries.length := lt_of_le_of_lt (Nat.zero_le _) π.isLt
    have hπ0 : π = ⟨0, hlen⟩ := Fin.ext hπ.symm
    have hJ := M.hJunk hlen
    rw [← hπ0] at hJ
    have hZ := (M.entries.get π).base.hZ
    refine ⟨fun g' => ?_, ?_, fun q => ?_, fun q => ?_⟩
    · have := Finset.single_le_sum (f := fun g => ((cSys C G sel smp τ c).keys g : ℝ))
        (fun g _ => Nat.cast_nonneg _) (Finset.mem_univ g')
      rw [hV] at this
      exact this.trans (Real.one_le_rpow hDm1 hZ)
    · rw [hV]
      have : (1:ℝ) ≤ ((2:ℝ)^(2*mid x hp))^(M.U+(M.entries.get π).base.B+(M.entries.get π).σ-
          min ε (1/10^11)) := Real.one_le_rpow hDm1 (by linarith)
      nlinarith
    · rw [hR q]; simp only [Finset.card_empty, Nat.cast_zero]; positivity
    · rw [hR q]; simp only [Finset.card_empty, Nat.cast_zero]; positivity


theorem h2Mix_pack_dec_done : type_of% @h2Mix_pack_dec := by
  intro C Cp Cs ε hε M F hF hlen hrate hCsE
  obtain ⟨⟨gZ, hgZ, hZb⟩, hε4⟩ := pack_gaps M ε hlen hrate
  have hμη : ε/4 < min ε (1/10^11) := lt_min (by linarith) (by linarith)
  have hrate0 : 0 ≤ M.rate := by rw [hrate]; linarith [menu_budgets_nonneg.2.1]
  have hrowC := M.hRowC
  obtain ⟨N1, hN1⟩ := pack_absorb 2 ((F-1)+F*C.g.sizes.length) (min ε (1/10^11)-ε/4)
    (by linarith)
  obtain ⟨N2, hN2⟩ := pack_absorb (2*max Cp 1) (1+F*C.g.sizes.length) ε hε
  obtain ⟨N3, hN3⟩ := pack_absorb (2*8^M.rate/M.rowC) (1+F*C.g.sizes.length) ε hε
  obtain ⟨N4, hN4⟩ := pack_absorb 2 0 gZ hgZ
  refine ⟨max N1 (max N2 (max N3 N4)), ?_⟩
  intro x _ hp D hc T G hreq hSz hh hU hP sel smp hsmp hgood hcnt entC hdom hreg
  intro Dm reqs
  unfold h2Q3Owner
  obtain ⟨hn2, hlenn, hDmn⟩ := pack_incidence hp hreg
  -- a request exists, so a partition exists and the mass is large
  have hs0 : 0 < x.s := by
    obtain ⟨-, hs, -, -⟩ := hreg
    have e : x.s = rationalPowerBlockSize x.n 4460277595135337 100000000000000000 := hs
    rw [e]; exact Nat.succ_pos _
  have hlen0 : 0 < x.len*runs x hp := by
    have h1 : 0 < (x.n+x.s-1)/x.s := Nat.div_pos (by omega) hs0
    have h2 : 0 < x.n*x.n := by positivity
    have : 0 < x.len := Nat.mul_pos h1 h2
    exact Nat.mul_pos this (Nat.succ_pos _)
  set m := 2*mid x hp with hm
  have hmN : max N1 (max N2 (max N3 N4)) ≤ m := by
    let τ0 := G.pick (D.query ⟨0, hlen0⟩)
    have e1 : (G.fam τ0).mass = m := hSz.2.1 τ0
    have e2 : ((G.fam τ0).U ⟨0, hF⟩).h ≤ (G.fam τ0).mass :=
      Finset.single_le_sum (f := fun f => ((G.fam τ0).U f).h) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ _)
    have := hh τ0 ⟨0, hF⟩
    omega
  have hDm0 : (0:ℝ) < Dm := by positivity
  have hDm1 : (1:ℝ) ≤ Dm := one_le_pow₀ one_le_two
  have hDmr : ∀ y : ℝ, Dm^y = (2:ℝ)^(y*m) := by
    intro y
    show ((2:ℝ)^(2*mid x hp))^y = _
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), hm]
    push_cast; ring_nf
  -- sizes
  have hK0 : (1:ℝ) ≤ ((11*m+3 : ℕ) : ℝ) := by
    have : 1 ≤ 11*m+3 := by omega
    exact_mod_cast this
  have hT : (T : ℝ) ≤ ((11*m+3 : ℕ) : ℝ)^(F-1) := by
    refine hSz.1.trans (pow_le_pow_left₀ (by positivity) ?_ _)
    refine max_le hK0 ?_
    exact_mod_cast pack_I_le D
  have hcls : ∀ τ, (Fintype.card (G.fam τ).Cls : ℝ) ≤ ((11*m+3 : ℕ) : ℝ)^(F*C.g.sizes.length) := by
    intro τ
    rw [← (hU τ).1]
    refine pack_card_cls _ _ ?_
    have := hSz.2.2.2 τ
    rw [hSz.2.1 τ] at this
    omega
  have hruns : (runs x hp : ℝ) ≤ ((11*m+3 : ℕ) : ℝ) := by exact_mod_cast pack_runs_le hp
  -- absorptions
  have A1 := hN1 m (le_of_max_le_left hmN)
  have A2 := hN2 m (le_of_max_le_left (le_of_max_le_right hmN))
  have A3 := hN3 m (le_of_max_le_left (le_of_max_le_right (le_of_max_le_right hmN)))
  have A4 := hN4 m (le_of_max_le_right (le_of_max_le_right (le_of_max_le_right hmN)))
  rw [← hDmr] at A1 A2 A3 A4
  -- dictionary packing
  obtain ⟨hc1, hc2, htc, hpairs, hvol, -⟩ := hP
  have hcols : (0:ℝ) < D.cols := lt_of_lt_of_le (by positivity) hc1
  obtain ⟨Kc, hKc⟩ : ∃ Kc : ℝ, Kc = ((11*m+3 : ℕ) : ℝ)^(F*C.g.sizes.length) := ⟨_, rfl⟩
  have hKc0 : 0 ≤ Kc := by rw [hKc]; positivity
  have hclsK : ∀ τ, (Fintype.card (G.fam τ).Cls : ℝ) ≤ Kc := fun τ => hKc ▸ hcls τ
  -- the entry of a class is in range
  have hentry : ∀ τ (c : (G.fam τ).Cls), (if (G.fam τ).ValidCls D.anchor c then
      entC τ c else 0) < M.entries.length := by
    intro τ c
    split_ifs with hv
    · exact (hdom τ c hv).1
    · exact hlen
  set K11 : ℝ := ((11*m+3 : ℕ) : ℝ) with hK11
  have hKc1 : K11^(1+F*C.g.sizes.length) = K11*Kc := by
    rw [hKc, pow_add, pow_one]
  have hTK : 2*((T : ℝ)*Kc) ≤ Dm^(min ε (1/10^11)-ε/4) := by
    refine le_trans ?_ A1
    rw [pow_add, ← hKc]
    have := mul_le_mul_of_nonneg_right hT hKc0
    linarith
  have hc1' : Dm^M.U/2 ≤ (D.cols : ℝ) := hc1
  have hvol' : (D.tags : ℝ)*D.cols*D.count ≤
      Cs*reqs*x.p*Dm^(ε/4-savedHighProductPrimeGain) := hvol
  have hpairs' : (((Finset.univ : Finset (Fin (x.len*runs x hp))).image
      (fun z => (D.query z, D.request z))).card : ℝ) ≤ Cp*reqs*(runs x hp : ℝ)/D.cols := hpairs
  have hreqs0 : 0 ≤ reqs := Nat.cast_nonneg _
  -- tags of the owner system
  have htagS : ∀ z (a : (ownerSys C G sel smp hreq).G),
      a ∈ (ownerSys C G sel smp hreq).route z → D.request z = a.2.val := by
    intro z a ha
    have : a.2 ∈ ({(⟨D.request z, hreq z⟩ : Fin D.tags)} : Finset _) :=
      (Finset.mem_product.1 ha).2
    rw [Finset.mem_singleton.1 this]
  -- a class's share of a route, under an indicator of its entry
  have hroute : ∀ z (Ψ : ℝ) (P : (ownerSys C G sel smp hreq).G → Prop) [DecidablePred P] (hΨ : 0 ≤ Ψ),
      (∀ τ c (g' : (cSys C G sel smp τ c).G) (t : Fin D.tags),
          P ((⟨τ, c, g'⟩, t) : OG C G sel smp) →
        (((cSys C G sel smp τ c).route (G.qword τ (D.query z))).card : ℝ) ≤ Ψ) →
      (∀ τ c (g' : (cSys C G sel smp τ c).G) t t', P ((⟨τ, c, g'⟩, t) : OG C G sel smp) →
        ∀ g'' : (cSys C G sel smp τ c).G, P ((⟨τ, c, g''⟩, t') : OG C G sel smp)) →
      (((ownerSys C G sel smp hreq).route z).filter P).card ≤ Kc*Ψ := by
    intro z Ψ P _ hΨ hcls' hP
    rw [Finset.card_filter]
    push_cast
    refine le_trans (le_of_eq (ownerSys_route_sum C G sel smp hreq z
      (fun a => if P a then (1:ℝ) else 0))) ?_
    refine le_trans (Finset.sum_le_sum (g := fun _ => Ψ) fun c _ => ?_) ?_
    · by_cases hc' : ∃ g', P ((⟨G.pick (D.query z), c, g'⟩, ⟨D.request z, hreq z⟩) : OG C G sel smp)
      · obtain ⟨g0, hg0⟩ := hc'
        have hall := fun g'' t' => hP _ c g0 _ t' hg0 g''
        refine le_trans (le_of_eq ?_) (hcls' _ c g0 _ hg0)
        rw [Finset.card_eq_sum_ones, Nat.cast_sum]
        refine Finset.sum_congr rfl fun g' _ => ?_
        rw [Nat.cast_one]
        exact if_pos (hall g' _)
      · push_neg at hc'
        exact le_trans (le_of_eq (Finset.sum_eq_zero fun g' _ => if_neg (hc' g'))) hΨ
    · rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
      exact mul_le_mul_of_nonneg_right (hclsK _) hΨ
  set O := toOwner (ownerSys C G sel smp hreq) (h2Q3EntryFn C G sel smp hreq entC)
    (fun g => g.2.val) with hO
  refine ⟨?_, fun π => ?_, ?_⟩
  · -- entries in range
    intro g
    show h2Q3EntryFn C G sel smp hreq entC ((Fintype.equivFin _).symm g) < _
    generalize (Fintype.equivFin (ownerSys C G sel smp hreq).G).symm g = g0
    rcases g0 with ⟨⟨τ, c, g'⟩, t⟩
    exact hentry τ c
  · intro e
    refine ⟨?_, ?_, ?_, ?_, hc2⟩
    · -- keys
      intro g hg
      change h2Q3EntryFn C G sel smp hreq entC ((Fintype.equivFin _).symm g) = π.val at hg
      show 0 < (ownerSys C G sel smp hreq).keys ((Fintype.equivFin _).symm g) ∧
        ((ownerSys C G sel smp hreq).keys ((Fintype.equivFin _).symm g) : ℝ) ≤ Dm^e.base.Z
      generalize (Fintype.equivFin (ownerSys C G sel smp hreq).G).symm g = g0 at hg ⊢
      rcases g0 with ⟨⟨τ, c, g'⟩, t⟩
      obtain ⟨k1, -, -, -⟩ := pack_class_dec C G sel smp M ε hε entC hSz hcnt hdom τ c π hg
      exact ⟨cSys_keys_pos C G sel smp τ c g', k1 g'⟩
    · -- volume
      rw [hO, toOwner_keys_sum]
      have hX0 : 0 ≤ (D.count : ℝ)*Dm^(M.U+e.base.B+e.σ-min ε (1/10^11)) := by positivity
      have hclass : ∀ (t : Fin D.tags) (τ : Fin T) (c : (G.fam τ).Cls),
          (∑ g' : (cSys C G sel smp τ c).G,
            (if h2Q3EntryFn C G sel smp hreq entC ((⟨τ, c, g'⟩, t) : OG C G sel smp) = π.val then
              ((cSys C G sel smp τ c).keys g' : ℝ) else 0)) ≤
            (D.count : ℝ)*Dm^(M.U+e.base.B+e.σ-min ε (1/10^11)) := by
        intro t τ c
        by_cases hE : (if (G.fam τ).ValidCls D.anchor c then
            entC τ c else 0) = π.val
        · refine le_trans (le_of_eq (Finset.sum_congr rfl fun g' _ => if_pos hE)) ?_
          exact (pack_class_dec C G sel smp M ε hε entC hSz hcnt hdom τ c π hE).2.1
        · exact le_trans (le_of_eq (Finset.sum_eq_zero fun g' _ => if_neg hE)) hX0
      refine le_trans (le_of_eq (ownerSys_sum C G sel smp hreq (fun g0 =>
        if h2Q3EntryFn C G sel smp hreq entC g0 = π.val then
          ((ownerSys C G sel smp hreq).keys g0 : ℝ) else 0))) ?_
      refine le_trans (Finset.sum_le_sum fun t _ => Finset.sum_le_sum fun τ _ =>
        Finset.sum_le_sum fun c _ => hclass t τ c) ?_
      refine le_trans (Finset.sum_le_sum fun t _ => Finset.sum_le_sum fun τ _ =>
        (show _ ≤ Kc*((D.count : ℝ)*Dm^(M.U+e.base.B+e.σ-min ε (1/10^11))) by
          rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
          exact mul_le_mul_of_nonneg_right (hclsK τ) hX0)) ?_
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fin]
      rw [hCsE e (List.get_mem _ _)]
      have r1 : Dm^(M.U+e.base.B+e.σ-min ε (1/10^11)) =
          Dm^M.U*Dm^(e.base.B+e.σ-min ε (1/10^11)) := by
        rw [← Real.rpow_add hDm0]; congr 1; ring
      have r2 : Dm^(e.σ-savedHighProductPrimeGain)*Dm^e.base.B =
          Dm^(min ε (1/10^11)-ε/4)*(Dm^(ε/4-savedHighProductPrimeGain)*
            Dm^(e.base.B+e.σ-min ε (1/10^11))) := by
        rw [← Real.rpow_add hDm0, ← Real.rpow_add hDm0, ← Real.rpow_add hDm0]; congr 1; ring
      have hW : 0 ≤ Cs*reqs*x.p*Dm^(ε/4-savedHighProductPrimeGain) :=
        le_trans (by positivity) hvol'
      have hu : (D.tags : ℝ)*D.count*Dm^M.U ≤ 2*(Cs*reqs*x.p*Dm^(ε/4-savedHighProductPrimeGain)) := by
        have : (D.tags : ℝ)*D.count*Dm^M.U ≤ D.tags*D.count*(2*D.cols) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        linarith
      have hb : 0 ≤ Dm^(e.base.B+e.σ-min ε (1/10^11)) := by positivity
      calc (D.tags : ℝ)*(T*(Kc*(D.count*Dm^(M.U+e.base.B+e.σ-min ε (1/10^11)))))
          = ((T : ℝ)*Kc)*(((D.tags : ℝ)*D.count*Dm^M.U)*Dm^(e.base.B+e.σ-min ε (1/10^11))) := by
            rw [r1]; ring
        _ ≤ ((T : ℝ)*Kc)*((2*(Cs*reqs*x.p*Dm^(ε/4-savedHighProductPrimeGain)))*
              Dm^(e.base.B+e.σ-min ε (1/10^11))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hu hb)
              (mul_nonneg (Nat.cast_nonneg _) hKc0)
        _ = (2*((T : ℝ)*Kc))*((Cs*reqs*x.p*Dm^(ε/4-savedHighProductPrimeGain))*
              Dm^(e.base.B+e.σ-min ε (1/10^11))) := by ring
        _ ≤ Dm^(min ε (1/10^11)-ε/4)*((Cs*reqs*x.p*Dm^(ε/4-savedHighProductPrimeGain))*
              Dm^(e.base.B+e.σ-min ε (1/10^11))) :=
            mul_le_mul_of_nonneg_right hTK (mul_nonneg hW hb)
        _ = Cs*reqs*x.p*Dm^(e.σ-savedHighProductPrimeGain)*Dm^e.base.B := by
            rw [show Cs*reqs*(x.p : ℝ)*Dm^(e.σ-savedHighProductPrimeGain)*Dm^e.base.B =
              Cs*reqs*x.p*(Dm^(e.σ-savedHighProductPrimeGain)*Dm^e.base.B) by ring, r2]; ring
    · -- rows
      refine le_trans (rows_sum_le O _ (Kc*Dm^(M.U+e.base.R+e.σ-ε)) ?_ ?_ ?_) ?_
      · intro z g hg
        obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 hg
        show D.request z = ((Fintype.equivFin _).symm ((Fintype.equivFin _) a)).2.val
        rw [Equiv.symm_apply_apply]; exact htagS z a ha
      · intro z z' hq hr
        show Finset.map _ ((ownerSys C G sel smp hreq).route z) =
          Finset.map _ ((ownerSys C G sel smp hreq).route z')
        rw [ownerSys_route_eq C G sel smp hreq z z' hq hr]
      · intro z
        refine le_trans (le_of_eq (congrArg (Nat.cast : ℕ → ℝ) (toOwner_route_entry_card
          (ownerSys C G sel smp hreq) (h2Q3EntryFn C G sel smp hreq entC) (fun g => g.2.val) O hO z
            π.val))) ?_
        exact hroute z _ (fun a => h2Q3EntryFn C G sel smp hreq entC a = π.val) (by positivity)
          (fun τ c g' t hE => (pack_class_dec C G sel smp M ε hε entC hSz hcnt hdom τ c π hE).2.2.1 _)
          (fun _ _ _ _ _ h _ => h)
      · have hP0 : (0:ℝ) ≤ ((Finset.univ.image fun z : Fin (x.len*runs x hp) =>
          (D.query z, D.request z)).card : ℝ) := Nat.cast_nonneg _
        generalize ((Finset.univ.image fun z : Fin (x.len*runs x hp) =>
          (D.query z, D.request z)).card : ℝ) = Pc at hpairs' hP0 ⊢
        have hQ0 : 0 ≤ reqs*(runs x hp : ℝ) := mul_nonneg hreqs0 (Nat.cast_nonneg _)
        have hPc : Pc*D.cols ≤ max Cp 1*(reqs*runs x hp) := by
          have h1 := (le_div_iff₀ hcols).1 hpairs'
          have h2 : Cp*(reqs*runs x hp) ≤ max Cp 1*(reqs*runs x hp) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) hQ0
          linarith
        have hu2 : Pc*Dm^M.U ≤ 2*(max Cp 1*(reqs*runs x hp)) := by
          have : Pc*Dm^M.U ≤ Pc*(2*D.cols) := mul_le_mul_of_nonneg_left (by linarith) hP0
          linarith
        have hA2 : 2*max Cp 1*((runs x hp : ℝ)*Kc) ≤ Dm^ε := by
          refine le_trans ?_ A2
          rw [hKc1]
          have h1 : (runs x hp : ℝ)*Kc ≤ K11*Kc := mul_le_mul_of_nonneg_right hruns hKc0
          have h2 : (0:ℝ) ≤ 2*max Cp 1 := by have := le_max_right Cp 1; linarith
          have := mul_le_mul_of_nonneg_left h1 h2
          linarith
        have r1 : Dm^(M.U+e.base.R+e.σ-ε) = Dm^M.U*Dm^(e.base.R+e.σ-ε) := by
          rw [← Real.rpow_add hDm0]; congr 1; ring
        have r2 : Dm^e.σ*Dm^e.base.R = Dm^ε*Dm^(e.base.R+e.σ-ε) := by
          rw [← Real.rpow_add hDm0, ← Real.rpow_add hDm0]; congr 1; ring
        have hr0 : 0 ≤ Dm^(e.base.R+e.σ-ε) := by positivity
        calc Pc*(Kc*Dm^(M.U+e.base.R+e.σ-ε)) = Kc*(Pc*Dm^M.U)*Dm^(e.base.R+e.σ-ε) := by
              rw [r1]; ring
          _ ≤ Kc*(2*(max Cp 1*(reqs*runs x hp)))*Dm^(e.base.R+e.σ-ε) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu2 hKc0) hr0
          _ = (2*max Cp 1*((runs x hp : ℝ)*Kc))*(reqs*Dm^(e.base.R+e.σ-ε)) := by ring
          _ ≤ Dm^ε*(reqs*Dm^(e.base.R+e.σ-ε)) :=
              mul_le_mul_of_nonneg_right hA2 (mul_nonneg hreqs0 hr0)
          _ = reqs*Dm^e.σ*Dm^e.base.R := by rw [mul_assoc reqs, r2]; ring
    · -- columns
      have hz := hZb e (List.get_mem _ _)
      have A4' : (2:ℝ) ≤ Dm^gZ := by simpa using A4
      calc Dm^(e.base.Z*e.base.b) ≤ Dm^(M.U-gZ) :=
            Real.rpow_le_rpow_of_exponent_le hDm1 (by linarith)
        _ = Dm^M.U/Dm^gZ := Real.rpow_sub hDm0 _ _
        _ ≤ Dm^M.U/2 := div_le_div_of_nonneg_left (by positivity) two_pos A4'
        _ ≤ D.cols := hc1
  · -- incidences
    have hz : ∀ z, (((O.route z).card : ℕ) : ℝ) ≤ Kc*Dm^(M.rate-ε) := by
      intro z
      have e1 : (O.route z).card = ((ownerSys C G sel smp hreq).route z).card := by
        rw [hO]; exact Finset.card_map _
      have e2 : ((ownerSys C G sel smp hreq).route z).card =
          (((ownerSys C G sel smp hreq).route z).filter (fun _ => True)).card := by
        rw [Finset.filter_true_of_mem fun _ _ => trivial]
      rw [e1, e2]
      exact hroute z _ (fun _ => True) (by positivity)
        (fun τ c g' t _ => (pack_class_dec C G sel smp M ε hε entC hSz hcnt hdom τ c
          ⟨_, hentry τ c⟩ rfl).2.2.2 _)
        (fun _ _ _ _ _ _ _ => trivial)
    rw [Nat.cast_sum]
    refine le_trans (Finset.sum_le_sum fun z _ => hz z) ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hn0 : (0:ℝ) < x.n := by exact_mod_cast (by omega : 0 < x.n)
    have hR : Dm^M.rate ≤ 8^M.rate*(x.n:ℝ)^((fullFoldWitnessBlockExponent+
        h2Phase (foldedScratchOracleTask.pars x))*M.rate) := by
      calc Dm^M.rate ≤ (8*(x.n:ℝ)^(fullFoldWitnessBlockExponent+
            h2Phase (foldedScratchOracleTask.pars x)))^M.rate :=
            Real.rpow_le_rpow hDm0.le hDmn hrate0
        _ = _ := by rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hn0.le]
    have hA3 : 2*8^M.rate*(K11*Kc) ≤ M.rowC*Dm^ε := by
      have := A3
      rw [hKc1, div_mul_eq_mul_div, div_le_iff₀ hrowC] at this
      linarith
    have hE0 : 0 < Dm^ε := by positivity
    unfold savedHighSparseIncidenceExponent
    rw [Real.rpow_add hn0, Real.rpow_sub hDm0, Nat.cast_mul]
    have hN1 : 0 ≤ (x.n:ℝ)^(3-fullFoldWitnessBlockExponent) := by positivity
    have hN2 : 0 ≤ (x.n:ℝ)^((fullFoldWitnessBlockExponent+
        h2Phase (foldedScratchOracleTask.pars x))*M.rate) := by positivity
    have key : (x.len:ℝ)*runs x hp*(Kc*Dm^M.rate) ≤ (M.rowC*Dm^ε)*
        ((x.n:ℝ)^(3-fullFoldWitnessBlockExponent)*(x.n:ℝ)^((fullFoldWitnessBlockExponent+
          h2Phase (foldedScratchOracleTask.pars x))*M.rate)) := by
      calc (x.len:ℝ)*runs x hp*(Kc*Dm^M.rate)
          ≤ (2*(x.n:ℝ)^(3-fullFoldWitnessBlockExponent))*K11*(Kc*(8^M.rate*
              (x.n:ℝ)^((fullFoldWitnessBlockExponent+
                h2Phase (foldedScratchOracleTask.pars x))*M.rate))) := by
            apply mul_le_mul (mul_le_mul hlenn hruns (Nat.cast_nonneg _) (by positivity))
              (mul_le_mul_of_nonneg_left hR hKc0) (mul_nonneg hKc0 (by positivity))
            have : (0:ℝ) ≤ K11 := by linarith
            positivity
        _ = (2*8^M.rate*(K11*Kc))*((x.n:ℝ)^(3-fullFoldWitnessBlockExponent)*
              (x.n:ℝ)^((fullFoldWitnessBlockExponent+
                h2Phase (foldedScratchOracleTask.pars x))*M.rate)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hA3 (mul_nonneg hN1 hN2)
    calc (x.len:ℝ)*runs x hp*(Kc*(Dm^M.rate/Dm^ε))
        = (x.len:ℝ)*runs x hp*(Kc*Dm^M.rate)/Dm^ε := by ring
      _ ≤ (M.rowC*Dm^ε)*((x.n:ℝ)^(3-fullFoldWitnessBlockExponent)*(x.n:ℝ)^((fullFoldWitnessBlockExponent+
          h2Phase (foldedScratchOracleTask.pars x))*M.rate))/Dm^ε :=
          div_le_div_of_nonneg_right key hE0.le
      _ = _ := by field_simp

end
end APSPResearch.Frontier

#print axioms APSPResearch.Frontier.h2Mix_pack_dec_done

end

/-! ### merged from `FrontierH2_C2L_Tools` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# Tools for the C2L phases: load coverage of straight-line code

* `OracleWordLoadsIn.straight`: a straight-line block covers its loads if each load's pointer,
  evaluated in `effects (l.take k) m`, lies in the region (the "load table" of the block).
* `OracleWordLoadsIn.one`: a single non-load step.
* `OracleWordLoadsIn.relayRegs`: the `[load r 77, add 77 77 80]` row-relay pattern.
-/

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam

theorem OracleWordLoadsIn.zero {w : ℕ} {P : List EndStatement.Instr} {S : Set ℤ} (c : Cfg w) :
    OracleWordLoadsIn P S 0 c :=
  fun _ _ hk => absurd hk (Nat.not_lt_zero _)

/-- One step whose instruction is not a load (or whose load is covered). -/
theorem OracleWordLoadsIn.one {w : ℕ} {P : List EndStatement.Instr} {S : Set ℤ} {c : Cfg w}
    (h : ∀ i j, P.getD c.pc .reject = .load i j → (c.mem j).toInt ∈ S) :
    OracleWordLoadsIn P S 1 c := by
  intro k d hk hd
  obtain rfl : k = 0 := by omega
  obtain rfl := hd
  exact h

/-- A straight-line block: its loads, with pointers read in the memory reached so far. -/
theorem OracleWordLoadsIn.straight {w : ℕ} {P : List EndStatement.Instr} {S : Set ℤ}
    (l : List EndStatement.Instr) (pc : ℕ) (m : ℤ → BitVec w) (hcode : CodeAt P pc l)
    (hl : ∀ i ∈ l, Straight i)
    (h : ∀ k < l.length, ∀ i j, l[k]? = some (.load i j) → ((effects (l.take k) m) j).toInt ∈ S) :
    OracleWordLoadsIn P S l.length ⟨pc,m⟩ := by
  induction l generalizing pc m with
  | nil => exact OracleWordLoadsIn.zero _
  | cons ins l ih =>
    obtain ⟨hi,hl'⟩ := List.forall_mem_cons.1 hl
    have hFirst : OracleWordLoadsIn P S 1 ⟨pc,m⟩ := by
      refine OracleWordLoadsIn.one fun i j hij => ?_
      have hh := hcode.head
      simp only at hij
      rw [hij] at hh
      exact h 0 (by simp) i j (by simp [hh])
    have hStep : Steps P 1 ⟨pc,m⟩ ⟨pc+1,effect ins m⟩ := by
      simpa using steps_straight [ins] pc m (hcode.left (l₁ := [ins]) (l₂ := l)) (by simpa using hi)
    have hRest := ih (pc+1) (effect ins m) hcode.tail hl' (fun k hk i j hij => by
      have := h (k+1) (by simp; omega) i j (by simpa using hij)
      simpa using this)
    have := hFirst.trans hStep hRest
    simpa [Nat.add_comm] using this

/-- The row-relay pattern: each pair loads through the cursor in cell 77 and advances it. -/
theorem OracleWordLoadsIn.relayRegs {w : ℕ} {P : List EndStatement.Instr} (R : List ℤ)
    (hR : ∀ r ∈ R, r ≠ 77 ∧ r ≠ 80) (pc : ℕ) (m : ℤ → BitVec w) (p : ℤ)
    (hcode : CodeAt P pc (R.flatMap fun r => [.load r 77, .add 77 77 80]))
    (hw : 0 < w) (hp : 0 ≤ p) (htop : p+R.length < (2 : ℤ)^(w-1))
    (h77 : m 77 = BitVec.ofInt w p) (h80 : m 80 = 1) :
    OracleWordLoadsIn P (Set.Ico p (p+R.length))
      (R.flatMap fun r => [EndStatement.Instr.load r 77, .add 77 77 80]).length ⟨pc,m⟩ := by
  induction R generalizing pc m p with
  | nil => exact OracleWordLoadsIn.zero _
  | cons r rs ih =>
    obtain ⟨⟨hr77,hr80⟩,hrs⟩ := List.forall_mem_cons.1 hR
    have hcode' : CodeAt P pc ([.load r 77, .add 77 77 80] ++
        rs.flatMap fun r => [EndStatement.Instr.load r 77, .add 77 77 80]) := by
      simpa using hcode
    have hpos : (0 : ℤ) < 2^(w-1) := by positivity
    have hget : (m 77).toInt = p := by
      rw [h77,BitVec.toInt_ofInt_eq_self hw (by simp at htop; omega) (by simp at htop; omega)]
    have hPair : OracleWordLoadsIn P (Set.Ico p (p+(r::rs).length)) 2 ⟨pc,m⟩ := by
      have := OracleWordLoadsIn.straight (S := Set.Ico p (p+(r::rs).length))
        [.load r 77, .add 77 77 80] pc m hcode'.left
        (by simp [Straight]) (fun k hk i j hij => by
          have hk' : k = 0 ∨ k = 1 := by simp at hk; omega
          rcases hk' with rfl | rfl
          · simp at hij
            obtain ⟨-,rfl⟩ := hij
            simp only [List.take_zero,effects_nil,hget]
            simp
          · simp at hij)
      simpa using this
    set m' := effects [EndStatement.Instr.load r 77, .add 77 77 80] m with hm'
    have hSteps : Steps P 2 ⟨pc,m⟩ ⟨pc+2,m'⟩ :=
      steps_straight [.load r 77, .add 77 77 80] pc m hcode'.left (by simp [Straight])
    have h77' : m' 77 = BitVec.ofInt w (p+1) := by
      simp [hm',effects,effect,hr77.symm,h77,hr80.symm,h80,BitVec.ofInt_add]
    have h80' : m' 80 = 1 := by
      simp [hm',effects,effect,Function.update_apply,hr80.symm,h80]
    have hRest := ih hrs (pc+2) m' (p+1) (by simpa using hcode'.right) (by omega)
      (by simp at htop ⊢; omega) h77' h80'
    have hAll := hPair.trans hSteps (hRest.mono (by
      intro z hz
      simp only [Set.mem_Ico,List.length_cons,Nat.cast_add,Nat.cast_one] at hz ⊢
      omega))
    have hLen : (List.flatMap (fun r => [EndStatement.Instr.load r 77, .add 77 77 80]) (r::rs)).length =
        2+(List.flatMap (fun r => [EndStatement.Instr.load r 77, .add 77 77 80]) rs).length := by
      simp; omega
    rw [hLen]
    exact hAll

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_C2L_Relay` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam

theorem relay_explicit : selectorTileDispatchRelay =
    [.one 1, .load 46 20, .add 2 1 1, .add 3 2 1, .add 3 3 3, .add 2 2 2, .add 2 2 2, .add 2 2 2,
     .sub 2 2 1, .add 20 20 2, .load 47 20, .add 20 20 2, .add 20 20 3, .load 48 20,
     .sub 20 20 1, .load 54 20, .sub 20 20 1, .load 53 20, .sub 20 20 1, .load 52 20,
     .sub 20 20 1, .load 51 20, .sub 20 20 1, .load 50 20, .sub 20 20 1, .load 49 20] := rfl

theorem relay_straight : ∀ i ∈ selectorTileDispatchRelay, Straight i := by
  rw [relay_explicit]
  intro i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> trivial

theorem frontierH2_C2L_relay_done : type_of% @APSPResearch.Frontier.frontierH2_C2L_relay := by
  intro w before after m p hw hp hend hptr
  have hcode : CodeAt (before ++ selectorTileDispatchRelay ++ after) before.length
      selectorTileDispatchRelay := by
    refine ⟨after, ?_⟩
    simp
  have hone : (1#w) = BitVec.ofInt w 1 := by simp
  have h15 : (1#w + 1#w + (1#w + 1#w) + (1#w + 1#w + (1#w + 1#w)) +
      (1#w + 1#w + (1#w + 1#w) + (1#w + 1#w + (1#w + 1#w))) - 1#w) = BitVec.ofInt w 15 := by
    rw [hone]
    simp only [BitVec.sub_eq_add_neg,← BitVec.ofInt_neg,← BitVec.ofInt_add]
    rfl
  have h6 : (1#w + 1#w + 1#w + (1#w + 1#w + 1#w)) = BitVec.ofInt w 6 := by
    rw [hone]
    simp only [← BitVec.ofInt_add]
    rfl
  have hdec (q : ℤ) (h1 : p ≤ q) (h2 : q ≤ p+36) : (BitVec.ofInt w q).toInt = q :=
    BitVec.toInt_ofInt_eq_self hw (by omega) (by omega)
  have key := OracleWordLoadsIn.straight (S := h2Low ∪ Set.Icc p (p+36))
    selectorTileDispatchRelay before.length m hcode relay_straight (by
      intro k hk i j hij
      have fin (k : ℕ) (c : ℤ) (hc0 : 0 ≤ c) (hc : c ≤ 36)
          (e : effects (List.take k selectorTileDispatchRelay) m 20 = BitVec.ofInt w (p+c)) :
          (effects (List.take k selectorTileDispatchRelay) m 20).toInt ∈ h2Low ∪ Set.Icc p (p+36) := by
        rw [e, hdec _ (by omega) (by omega)]
        right; constructor <;> omega
      have hk' : k < 26 := by simpa using hk
      rw [relay_explicit] at hij
      interval_cases k <;> simp at hij <;> obtain ⟨-, rfl⟩ := hij
      · refine fin _ 0 (by omega) (by omega) ?_
        simp [relay_explicit, effects, effect, Function.update_apply, hptr]
        try simp only [h15, h6]
        try simp only [hone, BitVec.sub_eq_add_neg, ← BitVec.ofInt_neg, ← BitVec.ofInt_add]
        try (congr 1; omega)
      · refine fin _ 15 (by omega) (by omega) ?_
        simp [relay_explicit, effects, effect, Function.update_apply, hptr]
        try simp only [h15, h6]
        try simp only [hone, BitVec.sub_eq_add_neg, ← BitVec.ofInt_neg, ← BitVec.ofInt_add]
        try (congr 1; omega)
      · refine fin _ 36 (by omega) (by omega) ?_
        simp [relay_explicit, effects, effect, Function.update_apply, hptr]
        try simp only [h15, h6]
        try simp only [hone, BitVec.sub_eq_add_neg, ← BitVec.ofInt_neg, ← BitVec.ofInt_add]
        try (congr 1; omega)
      · refine fin _ 35 (by omega) (by omega) ?_
        simp [relay_explicit, effects, effect, Function.update_apply, hptr]
        try simp only [h15, h6]
        try simp only [hone, BitVec.sub_eq_add_neg, ← BitVec.ofInt_neg, ← BitVec.ofInt_add]
        try (congr 1; omega)
      · refine fin _ 34 (by omega) (by omega) ?_
        simp [relay_explicit, effects, effect, Function.update_apply, hptr]
        try simp only [h15, h6]
        try simp only [hone, BitVec.sub_eq_add_neg, ← BitVec.ofInt_neg, ← BitVec.ofInt_add]
        try (congr 1; omega)
      · refine fin _ 33 (by omega) (by omega) ?_
        simp [relay_explicit, effects, effect, Function.update_apply, hptr]
        try simp only [h15, h6]
        try simp only [hone, BitVec.sub_eq_add_neg, ← BitVec.ofInt_neg, ← BitVec.ofInt_add]
        try (congr 1; omega)
      · refine fin _ 32 (by omega) (by omega) ?_
        simp [relay_explicit, effects, effect, Function.update_apply, hptr]
        try simp only [h15, h6]
        try simp only [hone, BitVec.sub_eq_add_neg, ← BitVec.ofInt_neg, ← BitVec.ofInt_add]
        try (congr 1; omega)
      · refine fin _ 31 (by omega) (by omega) ?_
        simp [relay_explicit, effects, effect, Function.update_apply, hptr]
        try simp only [h15, h6]
        try simp only [hone, BitVec.sub_eq_add_neg, ← BitVec.ofInt_neg, ← BitVec.ofInt_add]
        try (congr 1; omega)
      · refine fin _ 30 (by omega) (by omega) ?_
        simp [relay_explicit, effects, effect, Function.update_apply, hptr]
        try simp only [h15, h6]
        try simp only [hone, BitVec.sub_eq_add_neg, ← BitVec.ofInt_neg, ← BitVec.ofInt_add]
        try (congr 1; omega))
  simpa using key

#print axioms frontierH2_C2L_relay_done

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_C2L_LoadTools` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# Load-coverage tools for the C2L leaf phases

`RunLoads P S n c d`: an exact run of `n` steps from `c` to `d` in which every executed load
reads a cell of `S`. Straight-line blocks and single steps compose with `RunLoads.trans`.
-/

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam

theorem step_straight' {w : ℕ} {P : List EndStatement.Instr} {pc : ℕ} {m : ℤ → BitVec w}
    {i : EndStatement.Instr} (h : P.getD pc .reject = i) (hi : Straight i) :
    step P ⟨pc,m⟩ = .inl ⟨pc+1,effect i m⟩ := by
  cases i <;> simp only [Straight] at hi <;>
    simp only [step,h,effect] <;> congr 2 <;> funext x <;> simp [Function.update_apply]

theorem step_bltz' {w : ℕ} {P : List EndStatement.Instr} {pc : ℕ} {m : ℤ → BitVec w}
    {i : ℤ} {l : ℕ} (h : P.getD pc .reject = .bltz i l) :
    step P ⟨pc,m⟩ = .inl ⟨if (m i).toInt < 0 then l else pc+1,m⟩ := by
  simp only [step,List.getD_eq_getElem?_getD] at h ⊢
  rw [h]

/-- An exact run, every load of which reads a cell of `S`. -/
def RunLoads {w : ℕ} (P : List EndStatement.Instr) (S : Set ℤ) (n : ℕ) (c d : Cfg w) : Prop :=
  Steps P n c d ∧ OracleWordLoadsIn P S n c

theorem RunLoads.refl {w : ℕ} (P : List EndStatement.Instr) (S : Set ℤ) (c : Cfg w) :
    RunLoads P S 0 c c :=
  ⟨rfl,fun k d hk => absurd hk (Nat.not_lt_zero _)⟩

theorem RunLoads.trans {w : ℕ} {P : List EndStatement.Instr} {S : Set ℤ} {n k : ℕ}
    {c d e : Cfg w} (h₁ : RunLoads P S n c d) (h₂ : RunLoads P S k d e) :
    RunLoads P S (n+k) c e :=
  ⟨h₁.1.trans h₂.1,h₁.2.trans h₁.1 h₂.2⟩

theorem RunLoads.single {w : ℕ} {P : List EndStatement.Instr} {S : Set ℤ} {c d : Cfg w}
    (hs : step P c = .inl d)
    (hl : ∀ i j, P.getD c.pc .reject = .load i j → (c.mem j).toInt ∈ S) :
    RunLoads P S 1 c d := by
  refine ⟨⟨d,hs,rfl⟩,?_⟩
  intro k d' hk hd i j hij
  obtain rfl : k = 0 := by omega
  obtain rfl : c = d' := hd
  exact hl i j hij

theorem RunLoads.cast_pos {w : ℕ} {P : List EndStatement.Instr} {S : Set ℤ} {n p p' : ℕ}
    {c : Cfg w} {m : ℤ → BitVec w} (h : RunLoads P S n c ⟨p,m⟩) (hp : p = p') :
    RunLoads P S n c ⟨p',m⟩ := hp ▸ h

theorem RunLoads.cast_count {w : ℕ} {P : List EndStatement.Instr} {S : Set ℤ} {n n' : ℕ}
    {c d : Cfg w} (h : RunLoads P S n c d) (hn : n = n') : RunLoads P S n' c d := hn ▸ h

/-- An exact run is a run of any extension, and so is its load coverage. -/
theorem RunLoads.append {w : ℕ} {P : List EndStatement.Instr} {S : Set ℤ} {n : ℕ}
    {c d : Cfg w} (A : List EndStatement.Instr) (h : RunLoads P S n c d) :
    RunLoads (P ++ A) S n c d :=
  ⟨steps_append A h.1,OracleWordLoadsIn.append A h.1 h.2⟩

theorem codeAt_mid (before seg after : List EndStatement.Instr) :
    CodeAt (before ++ seg ++ after) before.length seg := by
  refine ⟨after,?_⟩
  simp [List.drop_append]

/-- A straight-line block: the run, and the loads it makes, in terms of the memory before each
load. -/
theorem runLoads_straight {w : ℕ} {P : List EndStatement.Instr} {S : Set ℤ}
    (l : List EndStatement.Instr) (pc : ℕ) (m : ℤ → BitVec w) (hcode : CodeAt P pc l)
    (hl : ∀ i ∈ l, Straight i)
    (hS : ∀ (k : ℕ) (hk : k < l.length) (i j : ℤ), l[k] = .load i j →
      ((effects (l.take k) m) j).toInt ∈ S) :
    RunLoads P S l.length ⟨pc,m⟩ ⟨pc+l.length,effects l m⟩ :=
  ⟨steps_straight l pc m hcode hl,
    OracleWordLoadsIn.straight l pc m hcode hl (fun k hk i j hij =>
      hS k hk i j (by simpa [List.getElem?_eq_getElem hk] using hij))⟩

/-- Loads of a straight-line block that contains none. -/
theorem runLoads_straight_noLoad {w : ℕ} {P : List EndStatement.Instr} {S : Set ℤ}
    (l : List EndStatement.Instr) (pc : ℕ) (m : ℤ → BitVec w) (hcode : CodeAt P pc l)
    (hl : ∀ i ∈ l, Straight i) (hn : ∀ i j, EndStatement.Instr.load i j ∉ l) :
    RunLoads P S l.length ⟨pc,m⟩ ⟨pc+l.length,effects l m⟩ :=
  runLoads_straight l pc m hcode hl (fun k hk i j h => absurd (h ▸ List.getElem_mem hk) (hn i j))

/-- Iterating a body that returns to its entry; two final exit tests that make no load. -/
theorem runLoads_iter {w : ℕ} {P : List EndStatement.Instr} {S : Set ℤ} (pc len count : ℕ)
    (inv : ℕ → (ℤ → BitVec w) → Prop)
    (hstep : ∀ j < count, ∀ mem, inv j mem → ∃ next, inv (j+1) next ∧
      RunLoads P S len ⟨pc,mem⟩ ⟨pc,next⟩)
    (hexit : ∀ mem, inv count mem → ∃ next, RunLoads P S 2 ⟨pc,mem⟩ next) :
    ∀ mem, inv 0 mem → ∃ next, RunLoads P S (len*count+2) ⟨pc,mem⟩ next := by
  have key : ∀ (remaining j : ℕ), j+remaining = count → ∀ mem, inv j mem →
      ∃ next, RunLoads P S (len*remaining+2) ⟨pc,mem⟩ next := by
    intro remaining
    induction remaining with
    | zero =>
      intro j hj mem hm
      obtain rfl : j = count := by omega
      exact hexit mem hm
    | succ r ih =>
      intro j hj mem hm
      obtain ⟨next,hn,hrun⟩ := hstep j (by omega) mem hm
      obtain ⟨res,hres⟩ := ih (j+1) (by omega) next hn
      refine ⟨res,(hrun.trans hres).cast_count ?_⟩
      rw [Nat.mul_succ]; omega
  exact fun mem hm => key count 0 (by omega) mem hm

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_C2L_Gather` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# C2L / gather: load coverage of `selectorTilePrepareAndGather`

The 20 setup instructions make no load. The gather loop loads `ids+j` and `offsets+request j`
(plus the two exit tests).
-/

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam

/-- The gather loop. -/
theorem gatherLoop_loads {w : ℕ} {P : List EndStatement.Instr} {S : Set ℤ} (pc : ℕ)
    (hcode : CodeAt P pc (selectorGatherReadLoop pc)) (count : ℕ) (m : ℤ → BitVec w)
    (ids offsets dst : ℤ) (request : ℕ → ℤ)
    (hw : 0 < w) (hcountFit : (count : ℤ) ≤ 2^(w-1))
    (hids : 20 ≤ ids) (hdst : 20 ≤ dst)
    (hiEnd : ids+count < 2^(w-1)) (hdEnd : dst+count < 2^(w-1))
    (hiApart : ids+count ≤ dst ∨ dst+count ≤ ids)
    (hrow : ∀ j < count, m (ids+j) = BitVec.ofInt w (request j))
    (hoffAddr : ∀ j < count, 20 ≤ offsets+request j ∧ offsets+request j < 2^(w-1))
    (h10 : m 10 = BitVec.ofInt w ids) (h11 : m 11 = BitVec.ofInt w offsets)
    (h13 : m 13 = BitVec.ofInt w dst) (h14 : m 14 = BitVec.ofInt w (-(count : ℤ)))
    (h15 : (m 15).toInt < 0) (h19 : m 19 = BitVec.ofInt w 1)
    (hS : ∀ j < count, ids+j ∈ S ∧ offsets+request j ∈ S) :
    OracleWordLoadsIn P S (10*count+2) ⟨pc,m⟩ := by
  have hc : CodeAt P pc ([.bltz 14 (pc+2)] ++ ([.bltz 15 (pc+11)] ++ (selectorGatherReadWord ++
      ([.add 10 10 19, .add 13 13 19, .add 14 14 19] ++ [.bltz 15 pc])))) := by
    simpa [selectorGatherReadLoop] using hcode
  have h0 : P.getD pc .reject = .bltz 14 (pc+2) := (hc.left).head
  have h1 : P.getD (pc+1) .reject = .bltz 15 (pc+11) := by
    simpa using hc.right.head
  have hW : CodeAt P (pc+2) selectorGatherReadWord := by
    simpa using hc.right.right.left
  have hA : CodeAt P (pc+7) [.add 10 10 19, .add 13 13 19, .add 14 14 19] := by
    have := hc.right.right.right.left
    simpa [selectorGatherReadWord, Nat.add_assoc] using this
  have hB : P.getD (pc+10) .reject = .bltz 15 pc := by
    have := (hc.right.right.right.right).head
    simpa [selectorGatherReadWord, Nat.add_assoc] using this
  have hpow : (0 : ℤ) < 2^(w-1) := by positivity
  let inv := fun (j : ℕ) (mem : ℤ → BitVec w) =>
    mem 10 = BitVec.ofInt w (ids+j) ∧ mem 11 = BitVec.ofInt w offsets ∧
    mem 13 = BitVec.ofInt w (dst+j) ∧ mem 14 = BitVec.ofInt w ((j : ℤ)-count) ∧
    mem 15 = m 15 ∧ mem 19 = BitVec.ofInt w 1 ∧
    ∀ k < count, mem (ids+k) = BitVec.ofInt w (request k)
  have hinit : inv 0 m := by
    refine ⟨by simpa using h10, h11, by simpa using h13, by simpa using h14, rfl, h19, hrow⟩
  refine (runLoads_iter (P := P) (S := S) (w := w) pc 10 count inv ?_ ?_ m hinit).elim
    (fun _ h => h.2)
  · intro j hj mem hm
    obtain ⟨hm10,hm11,hm13,hm14,hm15,hm19,hmrow⟩ := hm
    obtain ⟨hS1,hS2⟩ := hS j hj
    obtain ⟨hl,hu⟩ := hoffAddr j hj
    have hjc : (j : ℤ) < count := by exact_mod_cast hj
    have hcnt : (mem 14).toInt < 0 := by
      rw [hm14, BitVec.toInt_ofInt_eq_self hw (by omega) (by omega)]; omega
    have hc10 : (mem 10).toInt = ids+j := by
      rw [hm10, BitVec.toInt_ofInt_eq_self hw (by omega) (by omega)]
    have R1 : RunLoads P S 1 ⟨pc,mem⟩ ⟨pc+2,mem⟩ := by
      refine (RunLoads.single (c := ⟨pc,mem⟩) (d := ⟨pc+2,mem⟩) ?_ ?_)
      · rw [step_bltz' h0]; simp [hcnt]
      · intro i j' h; simp only at h; rw [h0] at h; cases h
    have hreq : mem (ids+j) = BitVec.ofInt w (request j) := hmrow j hj
    have hbr : BitVec.ofInt w offsets + BitVec.ofInt w (request j) =
        BitVec.ofInt w (offsets+request j) := (BitVec.ofInt_add _ _).symm
    have R2 : RunLoads P S 5 ⟨pc+2,mem⟩ ⟨pc+2+5,effects selectorGatherReadWord mem⟩ := by
      have := runLoads_straight (P := P) (S := S) selectorGatherReadWord (pc+2) mem hW
        (by simp [selectorGatherReadWord, Straight]) (fun k hk i j' hij => ?_)
      · exact this
      · have hk' : k < 5 := by simpa [selectorGatherReadWord] using hk
        have e2 : effects (selectorGatherReadWord.take 2) mem 18 =
            BitVec.ofInt w (offsets+request j) := by
          simp [selectorGatherReadWord, effects, effect, hc10, hreq, hm11, hbr]
        interval_cases k <;> simp [selectorGatherReadWord] at hij <;> obtain ⟨rfl,rfl⟩ := hij
        · simp only [List.take, effects_nil, hc10]; exact hS1
        · rw [e2, BitVec.toInt_ofInt_eq_self hw (by omega) (by omega)]; exact hS2
    have hadr : (BitVec.ofInt w (dst+j)).toInt = dst+j :=
      BitVec.toInt_ofInt_eq_self hw (by omega) (by omega)
    have hframe : ∀ z : ℤ, z ≠ 18 → z ≠ dst+j →
        effects selectorGatherReadWord mem z = mem z := by
      intro z h18 hz
      simp [selectorGatherReadWord, effects, effect, Function.update_apply, hc10, hreq, hm11,
        hm13, hbr, hadr, h18, hz]
    generalize effects selectorGatherReadWord mem = mem2 at R2 hframe
    have f10 : mem2 10 = mem 10 := hframe 10 (by decide) (by omega)
    have f11 : mem2 11 = mem 11 := hframe 11 (by decide) (by omega)
    have f13 : mem2 13 = mem 13 := hframe 13 (by decide) (by omega)
    have f14 : mem2 14 = mem 14 := hframe 14 (by decide) (by omega)
    have f15 : mem2 15 = mem 15 := hframe 15 (by decide) (by omega)
    have f19 : mem2 19 = mem 19 := hframe 19 (by decide) (by omega)
    have fk (k : ℕ) (hk : k < count) : mem2 (ids+k) = mem (ids+k) :=
      hframe _ (by omega) (by omega)
    have R3 : RunLoads P S 3 ⟨pc+7,mem2⟩
        ⟨pc+7+3,effects [.add 10 10 19, .add 13 13 19, .add 14 14 19] mem2⟩ := by
      have := runLoads_straight_noLoad (P := P) (S := S)
        [.add 10 10 19, .add 13 13 19, .add 14 14 19] (pc+7) mem2 hA (by simp [Straight])
        (by simp)
      exact this
    generalize hnext : effects [.add 10 10 19, .add 13 13 19, .add 14 14 19] mem2 = next at R3
    have hn10 : next 10 = mem2 10 + mem2 19 := by
      rw [← hnext]; simp [effects, effect, Function.update_apply]
    have hn13 : next 13 = mem2 13 + mem2 19 := by
      rw [← hnext]; simp [effects, effect, Function.update_apply]
    have hn14 : next 14 = mem2 14 + mem2 19 := by
      rw [← hnext]; simp [effects, effect, Function.update_apply]
    have hnf (z : ℤ) (h10 : z ≠ 10) (h13 : z ≠ 13) (h14 : z ≠ 14) : next z = mem2 z := by
      rw [← hnext]; simp [effects, effect, Function.update_apply, h10, h13, h14]
    have hn15 : (next 15).toInt < 0 := by
      rw [hnf 15 (by decide) (by decide) (by decide), f15, hm15]; exact h15
    have R4 : RunLoads P S 1 ⟨pc+7+3,next⟩ ⟨pc,next⟩ := by
      refine RunLoads.single (c := ⟨pc+7+3,next⟩) (d := ⟨pc,next⟩) ?_ ?_
      · rw [show pc+7+3 = pc+10 by omega, step_bltz' hB]; simp [hn15]
      · intro i j' h; simp only [show pc+7+3 = pc+10 by omega] at h; rw [hB] at h; cases h
    refine ⟨next,?_,?_⟩
    · refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
      · rw [hn10, f10, f19, hm10, hm19, ← BitVec.ofInt_add]; push_cast; congr 1; ring
      · rw [hnf 11 (by decide) (by decide) (by decide), f11, hm11]
      · rw [hn13, f13, f19, hm13, hm19, ← BitVec.ofInt_add]; push_cast; congr 1; ring
      · rw [hn14, f14, f19, hm14, hm19, ← BitVec.ofInt_add]; push_cast; congr 1; ring
      · rw [hnf 15 (by decide) (by decide) (by decide), f15, hm15]
      · rw [hnf 19 (by decide) (by decide) (by decide), f19, hm19]
      · intro k hk
        rw [hnf _ (by omega) (by omega) (by omega), fk k hk, hmrow k hk]
    · exact (R1.trans R2 |>.trans R3 |>.trans R4)
  · intro mem hm
    obtain ⟨hm10,hm11,hm13,hm14,hm15,hm19,hmrow⟩ := hm
    have hcnt : (mem 14).toInt = 0 := by
      rw [hm14]; simp
    refine ⟨⟨pc+11,mem⟩,?_⟩
    have R1 : RunLoads P S 1 ⟨pc,mem⟩ ⟨pc+1,mem⟩ := by
      refine RunLoads.single (c := ⟨pc,mem⟩) (d := ⟨pc+1,mem⟩) ?_ ?_
      · rw [step_bltz' h0]; simp [hcnt]
      · intro i j' h; simp only at h; rw [h0] at h; cases h
    have R2 : RunLoads P S 1 ⟨pc+1,mem⟩ ⟨pc+11,mem⟩ := by
      refine RunLoads.single (c := ⟨pc+1,mem⟩) (d := ⟨pc+11,mem⟩) ?_ ?_
      · rw [step_bltz' h1, if_pos (by rw [hm15]; exact h15)]
      · intro i j' h; simp only at h; rw [h1] at h; cases h
    exact R1.trans R2


private def straightNoLoad : EndStatement.Instr → Bool
  | .one _ | .add _ _ _ | .sub _ _ _ | .mul _ _ _ | .store _ _ => true
  | _ => false

private theorem prepareBatch_straight :
    ∀ i ∈ selectorTilePrepareBatch, Straight i ∧ ∀ a b, i ≠ .load a b := by
  have hCheck : (selectorTilePrepareBatch.all straightNoLoad) = true := by decide +kernel
  intro i hi
  have := List.all_eq_true.mp hCheck i hi
  cases i <;> simp [straightNoLoad] at this <;> simp [Straight]

theorem frontierH2_C2L_gather_proof : H2C2LGather := by
  intro w d b before after m ids offsets tile request offset state mail hids hiEnd hiApart hrow
    hoff hoffAddr hrowApart hoffApart hsource
  set e := before.length with he
  set P := before ++ selectorTilePrepareAndGather e ++ after with hP
  have hpow : (0 : ℤ) < 2^(w-1) := by positivity
  have hw : 0 < w := d.word
  let S : Set ℤ := h2Low ∪ {z | ∃ j < b.count, z = ids+j ∨ z = offsets+request j}
  have hc : CodeAt P e (selectorTilePrepareBatch ++ selectorGatherReadLoop (e+20)) :=
    codeAt_mid before (selectorTilePrepareAndGather e) after
  have hcB : CodeAt P e selectorTilePrepareBatch := hc.left
  have hcL : CodeAt P (e+20) (selectorGatherReadLoop (e+20)) := by
    simpa using hc.right
  -- stage 1
  obtain ⟨mid,hs1,hb,hg,hframe⟩ := steps_of_segment (before := before)
    (seg := selectorTilePrepareBatch) (F := 20) (m := m)
    (Q := fun next => SelectorTileBatchHeader b next ∧ SelectorTileGatherHeader b ids offsets tile next ∧
      ∀ x : ℤ, (x < 10 ∨ 16 ≤ x) → x ≠ 19 → (x < 65 ∨ 77 ≤ x) → next x = m x)
    (fun after' t => by
      obtain ⟨next,he',hh⟩ := selectorTilePrepareBatch_continue b before after' m t ids offsets tile
        state mail
      exact ⟨next,he',hh⟩)
  have hs1' : Steps P 20 ⟨e,m⟩ ⟨e+20,mid⟩ := by
    have := steps_append (selectorGatherReadLoop (e+20) ++ after) hs1
    rw [show before ++ selectorTilePrepareBatch ++ (selectorGatherReadLoop (e+20) ++ after) = P by
      simp [hP, selectorTilePrepareAndGather, List.append_assoc]] at this
    simpa using this
  have L1 : OracleWordLoadsIn P S 20 ⟨e,m⟩ := by
    have := (runLoads_straight_noLoad (P := P) (S := S) selectorTilePrepareBatch e m hcB
      (fun i hi => (prepareBatch_straight i hi).1)
      (fun a b' h => (prepareBatch_straight _ h).2 a b' rfl)).2
    simpa using this
  have hreqLow := b.requestLower
  have hrange := b.resultLower
  have hword := b.addressUpper
  have hstateLow := b.stateLower
  have preserve (x : ℤ) (hx : 20 ≤ x) (ha : x < 65 ∨ 77 ≤ x) : mid x = m x :=
    hframe x (Or.inr (by omega)) (by omega) ha
  have L2 : OracleWordLoadsIn P S (10*b.count+2) ⟨e+20,mid⟩ := by
    refine gatherLoop_loads (e+20) hcL b.count mid ids offsets b.requests request hw
      (by omega) hids (by omega) hiEnd (by omega) hiApart
      (fun j hj => (preserve _ (by omega) (hrowApart j hj)).trans (hrow j hj))
      (fun j hj => ⟨(hoffAddr j hj).1,(hoffAddr j hj).2.1⟩)
      hg.ids hg.offsets hg.requests hg.count hg.jump hg.unit ?_
    intro j hj
    exact ⟨Or.inr ⟨j,hj,Or.inl rfl⟩,Or.inr ⟨j,hj,Or.inr rfl⟩⟩
  have hall := L1.trans hs1' L2
  have hn : 20 + (10*b.count+2) = (10*b.count+2)+20 := by omega
  rw [hn] at hall
  exact hall

theorem frontierH2_C2L_gather_done : type_of% @frontierH2_C2L_gather :=
  frontierH2_C2L_gather_proof

end Frontier
end APSPResearch

#print axioms APSPResearch.Frontier.frontierH2_C2L_gather_done

end

/-! ### merged from `FrontierH2_C2L_Pointwise` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam

theorem pointwiseRAM_explicit (e : ℕ) : selectorPointwiseRAM e =
    [.bltz 3 (e+2), .bltz 7 (e+11),
     .load 5 0, .load 6 1, .mul 5 5 6, .store 2 5,
     .add 0 0 4, .add 1 1 4, .add 2 2 4, .add 3 3 4, .bltz 7 e] := rfl

theorem pointwiseBlock_straight : ∀ i ∈ ([.load 5 0, .load 6 1, .mul 5 5 6, .store 2 5,
     .add 0 0 4, .add 1 1 4, .add 2 2 4, .add 3 3 4] : List EndStatement.Instr), Straight i := by
  intro i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> trivial

theorem pointwise_loop {w : ℕ} (hw : 0 < w) (P : List EndStatement.Instr) (e : ℕ)
    (hcode : CodeAt P e (selectorPointwiseRAM e)) :
    ∀ (n : ℕ) (m : ℤ → BitVec w) (l r out : ℤ),
      m 0 = BitVec.ofInt w l → m 1 = BitVec.ofInt w r → m 2 = BitVec.ofInt w out →
      m 3 = BitVec.ofInt w (-(n : ℤ)) → m 4 = 1 → (m 7).toInt < 0 →
      8 ≤ l → 8 ≤ r → 8 ≤ out →
      l+n < (2 : ℤ)^(w-1) → r+n < (2 : ℤ)^(w-1) → out+n < (2 : ℤ)^(w-1) →
      OracleWordLoadsIn P (Set.Ico l (l+n) ∪ Set.Ico r (r+n)) (10*n+2) ⟨e,m⟩ := by
  intro n
  have hpos : (0 : ℤ) < 2^(w-1) := by positivity
  rw [pointwiseRAM_explicit] at hcode
  have c0 : P.getD e .reject = .bltz 3 (e+2) := hcode.head
  have c1 : CodeAt P (e+1) [.bltz 7 (e+11)] := by
    have := hcode.tail
    exact this.left (l₂ := _)
  have cB : CodeAt P (e+2) [.load 5 0, .load 6 1, .mul 5 5 6, .store 2 5,
     .add 0 0 4, .add 1 1 4, .add 2 2 4, .add 3 3 4] := by
    have := hcode.tail.tail
    exact this.left (l₂ := _)
  have c10 : P.getD (e+10) .reject = .bltz 7 e := by
    have h' : CodeAt P e ([.bltz 3 (e+2), .bltz 7 (e+11),
     .load 5 0, .load 6 1, .mul 5 5 6, .store 2 5,
     .add 0 0 4, .add 1 1 4, .add 2 2 4, .add 3 3 4] ++ [.bltz 7 e]) := by simpa using hcode
    exact (h'.right).head
  have c1h : P.getD (e+1) .reject = .bltz 7 (e+11) := c1.head
  have stepB : ∀ (pc t : ℕ) (mm : ℤ → BitVec w) (i : ℤ), P.getD pc .reject = .bltz i t →
      step P ⟨pc,mm⟩ = .inl ⟨if (mm i).toInt < 0 then t else pc+1, mm⟩ := by
    intro pc t mm i h
    simp only [step, h]
  induction n with
  | zero =>
    intro m l r out h0 h1 h2 h3 h4 h7 hl hr ho hel her heo
    have hn : ¬ (m 3).toInt < 0 := by simp [h3]
    have s0 : step P ⟨e,m⟩ = .inl ⟨e+1,m⟩ := by rw [stepB _ _ _ _ c0]; simp [hn]
    have a0 : OracleWordLoadsIn P (Set.Ico l (l+((0:ℕ):ℤ)) ∪ Set.Ico r (r+((0:ℕ):ℤ))) 1 ⟨e,m⟩ :=
      OracleWordLoadsIn.one (fun i j h => by simp only at h; rw [c0] at h; cases h)
    have a1 : OracleWordLoadsIn P (Set.Ico l (l+((0:ℕ):ℤ)) ∪ Set.Ico r (r+((0:ℕ):ℤ))) 1 ⟨e+1,m⟩ :=
      OracleWordLoadsIn.one (fun i j h => by simp only at h; rw [c1h] at h; cases h)
    simpa using a0.trans ⟨_,s0,rfl⟩ a1
  | succ n ih =>
    intro m l r out h0 h1 h2 h3 h4 h7 hl hr ho hel her heo
    have hdec (q : ℤ) (h1 : -2^(w-1) ≤ q) (h2 : q < 2^(w-1)) : (BitVec.ofInt w q).toInt = q :=
      BitVec.toInt_ofInt_eq_self hw (by omega) (by omega)
    have hc : (m 3).toInt < 0 := by
      rw [h3, hdec (-((n+1:ℕ):ℤ)) (by push_cast; omega) (by push_cast; omega)]
      omega
    have hn : (1 : ℤ) ≤ (n+1 : ℕ) := by omega
    have s0 : step P ⟨e,m⟩ = .inl ⟨e+2,m⟩ := by rw [stepB _ _ _ _ c0]; simp [hc]
    have a0 : OracleWordLoadsIn P (Set.Ico l (l+((n+1:ℕ):ℤ)) ∪ Set.Ico r (r+((n+1:ℕ):ℤ))) 1 ⟨e,m⟩ :=
      OracleWordLoadsIn.one (fun i j h => by simp only at h; rw [c0] at h; cases h)
    have aB : OracleWordLoadsIn P (Set.Ico l (l+((n+1:ℕ):ℤ)) ∪ Set.Ico r (r+((n+1:ℕ):ℤ))) 8 ⟨e+2,m⟩ := by
      refine OracleWordLoadsIn.straight (l := [.load 5 0, .load 6 1, .mul 5 5 6, .store 2 5,
        .add 0 0 4, .add 1 1 4, .add 2 2 4, .add 3 3 4]) (e+2) m cB pointwiseBlock_straight ?_
      intro k hk i j hij
      simp only [List.length_cons, List.length_nil] at hk
      interval_cases k <;> simp at hij <;> obtain ⟨-, rfl⟩ := hij
      · simp [effects, h0, hdec l (by omega) (by omega)]
      · simp [effects, effect, Function.update_apply, h1, hdec r (by omega) (by omega)]
    set m' := effects [EndStatement.Instr.load 5 0, .load 6 1, .mul 5 5 6, .store 2 5,
        .add 0 0 4, .add 1 1 4, .add 2 2 4, .add 3 3 4] m with hm'
    have hSteps : Steps P 8 ⟨e+2,m⟩ ⟨e+2+8,m'⟩ :=
      steps_straight (P := P) _ (e+2) m cB pointwiseBlock_straight
    have ho2 : (m 2).toInt = out := by rw [h2]; exact hdec out (by omega) (by omega)
    have hone : (1#w) = BitVec.ofInt w 1 := by simp
    have dl := hdec l (by omega) (by omega)
    have dr := hdec r (by omega) (by omega)
    have dout := hdec out (by omega) (by omega)
    have hne : ∀ k : ℤ, k < 8 → ¬ (k = out) := fun k hk => by omega
    have n0 := hne 0 (by decide)
    have n1 := hne 1 (by decide)
    have n2 := hne 2 (by decide)
    have n3 := hne 3 (by decide)
    have n4 := hne 4 (by decide)
    have n5 := hne 5 (by decide)
    have n6 := hne 6 (by decide)
    have n7 := hne 7 (by decide)
    have lr5 : ¬ (r = 5) := by omega
    have ll5 : ¬ (l = 5) := by omega
    have m0 : m' 0 = BitVec.ofInt w (l+1) := by
      simp [hm', effects, effect, Function.update_apply, h0, h1, h2, h4, -BitVec.toInt_ofInt,
        dl, dr, dout, n0, n1, n2, n3, n4, n5, n6, n7, lr5, ll5]
      rw [hone, ← BitVec.ofInt_add]
    have m1 : m' 1 = BitVec.ofInt w (r+1) := by
      simp [hm', effects, effect, Function.update_apply, h0, h1, h2, h4, -BitVec.toInt_ofInt,
        dl, dr, dout, n0, n1, n2, n3, n4, n5, n6, n7, lr5, ll5]
      rw [hone, ← BitVec.ofInt_add]
    have m2 : m' 2 = BitVec.ofInt w (out+1) := by
      simp [hm', effects, effect, Function.update_apply, h0, h1, h2, h4, -BitVec.toInt_ofInt,
        dl, dr, dout, n0, n1, n2, n3, n4, n5, n6, n7, lr5, ll5]
      rw [hone, ← BitVec.ofInt_add]
    have m3 : m' 3 = BitVec.ofInt w (-(n : ℤ)) := by
      simp [hm', effects, effect, Function.update_apply, h0, h1, h2, h3, h4, -BitVec.toInt_ofInt,
        dl, dr, dout, n0, n1, n2, n3, n4, n5, n6, n7, lr5, ll5]
      rw [hone, ← BitVec.ofInt_add]
      congr 1; push_cast; omega
    have m4 : m' 4 = 1 := by
      simp [hm', effects, effect, Function.update_apply, h0, h1, h2, h4, -BitVec.toInt_ofInt,
        dl, dr, dout, n0, n1, n2, n3, n4, n5, n6, n7, lr5, ll5]
    have m7 : (m' 7).toInt < 0 := by
      simpa [hm', effects, effect, Function.update_apply, h0, h1, h2, h4, -BitVec.toInt_ofInt,
        dl, dr, dout, n0, n1, n2, n3, n4, n5, n6, n7, lr5, ll5] using h7
    have s2 : step P ⟨e+2+8,m'⟩ = .inl ⟨e,m'⟩ := by
      rw [stepB _ _ _ _ c10]; simp [m7]
    have aE : OracleWordLoadsIn P (Set.Ico l (l+((n+1:ℕ):ℤ)) ∪ Set.Ico r (r+((n+1:ℕ):ℤ))) 1
        ⟨e+2+8,m'⟩ :=
      OracleWordLoadsIn.one (fun i j h => by simp only at h; rw [show e+2+8 = e+10 from rfl, c10] at h; cases h)
    have aR := (ih m' (l+1) (r+1) (out+1) m0 m1 m2 m3 m4 m7 (by omega) (by omega) (by omega)
      (by push_cast at hel ⊢; omega) (by push_cast at her ⊢; omega) (by push_cast at heo ⊢; omega)).mono
      (S' := Set.Ico l (l+((n+1:ℕ):ℤ)) ∪ Set.Ico r (r+((n+1:ℕ):ℤ))) (by
        intro z hz
        simp only [Set.mem_union, Set.mem_Ico] at hz ⊢
        push_cast
        omega)
    have := a0.trans ⟨_,s0,rfl⟩ (aB.trans hSteps (aE.trans ⟨_,s2,rfl⟩ aR))
    have hlen : 1 + (8 + (1 + (10 * n + 2))) = 10 * (n + 1) + 2 := by omega
    rwa [hlen] at this

theorem pointwiseFromDescriptor_explicit (entry : ℕ) (d : ℤ) :
    selectorPointwiseFromDescriptor entry d =
    [.sub 6 1 1, .add 0 d 6, .add 1 (d+1) 6, .add 2 (d+2) 6, .add 3 (d+3) 6, .add 4 (d+4) 6,
     .add 7 (d+5) 6] ++ selectorPointwiseRAM (entry+7) := rfl

theorem frontierH2_C2L_pointwise_done : type_of% @APSPResearch.Frontier.frontierH2_C2L_pointwise := by
  intro w before after m descriptor l r out n hw hd hl hr ho hc hu hj hL hR hO heL heR heO hsL hsR
  rw [pointwiseFromDescriptor_explicit]
  set P := before ++ ([.sub 6 1 1, .add 0 descriptor 6, .add 1 (descriptor+1) 6,
      .add 2 (descriptor+2) 6, .add 3 (descriptor+3) 6, .add 4 (descriptor+4) 6,
      .add 7 (descriptor+5) 6] ++ selectorPointwiseRAM (before.length+7)) ++ after with hP
  have hall : CodeAt P before.length ([.sub 6 1 1, .add 0 descriptor 6, .add 1 (descriptor+1) 6,
      .add 2 (descriptor+2) 6, .add 3 (descriptor+3) 6, .add 4 (descriptor+4) 6,
      .add 7 (descriptor+5) 6] ++ selectorPointwiseRAM (before.length+7)) := ⟨after, by simp [hP]⟩
  have cS := hall.left (l₂ := selectorPointwiseRAM (before.length+7))
  have cR := hall.right
  simp only [List.length_cons, List.length_nil] at cR
  have hstr : ∀ i ∈ ([.sub 6 1 1, .add 0 descriptor 6, .add 1 (descriptor+1) 6, .add 2 (descriptor+2) 6,
      .add 3 (descriptor+3) 6, .add 4 (descriptor+4) 6, .add 7 (descriptor+5) 6] :
      List EndStatement.Instr), Straight i := by
    intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> trivial
  set mid := effects ([.sub 6 1 1, .add 0 descriptor 6, .add 1 (descriptor+1) 6,
      .add 2 (descriptor+2) 6, .add 3 (descriptor+3) 6, .add 4 (descriptor+4) 6,
      .add 7 (descriptor+5) 6] : List EndStatement.Instr) m with hmid
  have hsteps : Steps P 7 ⟨before.length,m⟩ ⟨before.length+7,mid⟩ := steps_straight (P := P)
    _ before.length m cS hstr
  have hr₁ : ∀ k : ℤ, 0 ≤ k → ∀ q : ℤ, q < 8 → descriptor+k ≠ q := by
    intro k hk q hq; omega
  have hr₁' : ∀ q : ℤ, q < 8 → descriptor ≠ q := by intro q hq; omega
  have hz : (BitVec.ofInt w 0 : BitVec w) = 0 := rfl
  have hm₀ : mid 0 = BitVec.ofInt w l := by
    simp [hmid, effects, effect, Function.update_apply, hr₁, hr₁', hl]
  have hm₁ : mid 1 = BitVec.ofInt w r := by
    simp [hmid, effects, effect, Function.update_apply, hr₁, hr₁', hr]
  have hm₂ : mid 2 = BitVec.ofInt w out := by
    simp [hmid, effects, effect, Function.update_apply, hr₁, hr₁', ho]
  have hm₃ : mid 3 = BitVec.ofInt w (-(n : ℤ)) := by
    simp [hmid, effects, effect, Function.update_apply, hr₁, hr₁', hc]
  have hm₄ : mid 4 = 1 := by
    simp [hmid, effects, effect, Function.update_apply, hr₁, hr₁', hu]
  have hm₇ : (mid 7).toInt < 0 := by
    simpa [hmid, effects, effect, Function.update_apply, hr₁, hr₁'] using hj
  have hloop := pointwise_loop hw P (before.length+7) (by simpa using cR) n mid l r out
    hm₀ hm₁ hm₂ hm₃ hm₄ hm₇ hL hR hO heL heR heO
  have hset : OracleWordLoadsIn P
      (h2Low ∪ h2PointwiseRegion descriptor l r out n) 7 ⟨before.length,m⟩ := by
    have := OracleWordLoadsIn.straight (S := h2Low ∪ h2PointwiseRegion descriptor l r out n)
      _ before.length m cS hstr (by
        intro k hk i j hij
        simp only [List.length_cons, List.length_nil] at hk
        interval_cases k <;> simp at hij)
    simpa using this
  have := hset.trans hsteps (hloop.mono (by
    intro z hz
    right
    simp only [h2PointwiseRegion, Set.mem_union, Set.mem_Ico] at hz ⊢
    omega))
  rwa [show 7 + (10*n+2) = 10*n+9 by omega] at this

#print axioms frontierH2_C2L_pointwise_done

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_C2L_BatchRead` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam

theorem br_step_bltz' {w : ℕ} {P : List EndStatement.Instr} {pc t : ℕ} {mm : ℤ → BitVec w} {i : ℤ}
    (h : P.getD pc .reject = .bltz i t) :
    step P ⟨pc,mm⟩ = .inl ⟨if (mm i).toInt < 0 then t else pc+1, mm⟩ := by
  simp only [step, h]

/-- pc stays at or after `e` when all jump targets do. -/
theorem steps_pc_ge {w : ℕ} {P : List EndStatement.Instr} {e : ℕ}
    (hjump : ∀ pc i t, e ≤ pc → P.getD pc .reject = .bltz i t → e ≤ t) {n : ℕ} {c c' : Cfg w}
    (hc : e ≤ c.pc) (h : Steps P n c c') : e ≤ c'.pc := by
  induction n generalizing c with
  | zero => obtain rfl := h; exact hc
  | succ n ih =>
    obtain ⟨c₁,hs,hr⟩ := h
    refine ih ?_ hr
    unfold step at hs
    cases he : P.getD c.pc .reject with
    | bltz i l =>
      rw [he] at hs
      obtain rfl := Sum.inl.inj hs
      dsimp only
      split
      · exact hjump _ _ _ hc he
      · omega
    | accept | reject => rw [he] at hs; cases hs
    | one | add | sub | mul | load | store =>
      rw [he] at hs
      obtain rfl := Sum.inl.inj hs
      dsimp only
      omega

theorem getD_mem_seg {before seg : List EndStatement.Instr} {pc : ℕ} (h1 : before.length ≤ pc)
    (h2 : pc < (before ++ seg).length) :
    (before ++ seg).getD pc .reject ∈ seg := by
  rw [List.getD_eq_getElem?_getD,List.getElem?_append_right h1]
  have : pc - before.length < seg.length := by simp at h2; omega
  rw [List.getElem?_eq_getElem this,Option.getD_some]
  exact List.getElem_mem _

/-- A run through a block without loads has no loads to cover. -/
theorem loadsIn_noLoad {w : ℕ} (before seg : List EndStatement.Instr) (S : Set ℤ)
    (hjump : ∀ i t, EndStatement.Instr.bltz i t ∈ seg → before.length ≤ t)
    (hnl : ∀ i j, EndStatement.Instr.load i j ∉ seg) {F : ℕ} {m : ℤ → BitVec w} {c' : Cfg w}
    (h : Steps (before ++ seg) F ⟨before.length,m⟩ c') :
    OracleWordLoadsIn (before ++ seg) S F ⟨before.length,m⟩ := by
  intro k d hk hd i j hij
  exfalso
  have hge : before.length ≤ d.pc := by
    refine steps_pc_ge (e := before.length) ?_ (le_refl _) hd
    intro pc i t hpc hh
    by_cases hlt : pc < (before ++ seg).length
    · refine hjump i t ?_
      have := getD_mem_seg hpc hlt
      rwa [hh] at this
    · have hNone := List.getElem?_eq_none (l := before ++ seg) (i := pc) (by omega)
      rw [List.getD_eq_getElem?_getD,hNone,Option.getD_none] at hh
      cases hh
  have hlt : d.pc < (before ++ seg).length := by
    obtain ⟨d',hd',hRest⟩ := steps_split (k := F-k) (show Steps (before ++ seg) (k+(F-k)) _ c' by
      rw [show k+(F-k) = F by omega]; exact h)
    obtain rfl : d' = d := steps_unique hd' hd
    rw [show F-k = (F-k-1)+1 by omega] at hRest
    obtain ⟨d₁,hs,-⟩ := hRest
    by_contra! hn
    have hNone := List.getElem?_eq_none (l := before ++ seg) (i := d'.pc) hn
    simp [step,List.getD_eq_getElem?_getD,hNone] at hs
  have := getD_mem_seg hge hlt
  rw [hij] at this
  exact hnl i j this

/-- An exact segment run (from a continuation lemma) located by `CodeAt`. -/
theorem steps_of_codeAt_segment {w : ℕ} {P seg : List EndStatement.Instr} {e F : ℕ}
    {m : ℤ → BitVec w} {Q : (ℤ → BitVec w) → Prop} (hcode : CodeAt P e seg) (hne : seg ≠ [])
    (h : ∀ (before after : List EndStatement.Instr), before.length = e → ∀ t : ℕ, ∃ next,
      EndStatement.exec (before ++ seg ++ after) (t+F) before.length m =
        EndStatement.exec (before ++ seg ++ after) t (before.length+seg.length) next ∧ Q next) :
    ∃ next, Steps P F ⟨e,m⟩ ⟨e+seg.length,next⟩ ∧ Q next := by
  obtain ⟨r,hr⟩ := hcode
  have hlen : e < P.length := by
    by_contra! hn
    rw [List.drop_of_length_le hn] at hr
    exact hne (List.append_eq_nil_iff.mp hr).1
  have hP : P = P.take e ++ seg ++ r := by
    rw [List.append_assoc,hr,List.take_append_drop]
  have hbl : (P.take e).length = e := by simp; omega
  obtain ⟨next,hS,hQ⟩ := steps_of_segment (before := P.take e) (seg := seg) (F := F) (m := m) (Q := Q)
    (fun after t => by
      obtain ⟨next,h1,h2⟩ := h (P.take e) after hbl t
      exact ⟨next,h1,h2⟩)
  rw [hbl] at hS
  refine ⟨next,?_,hQ⟩
  rw [hP]
  exact steps_append r hS

theorem steps_one' {w : ℕ} {P : List EndStatement.Instr} {c c' : Cfg w} (h : step P c = .inl c') :
    Steps P 1 c c' := ⟨c',h,rfl⟩

theorem steps_comp {w : ℕ} {P : List EndStatement.Instr} {a b : ℕ} {c d f : Cfg w}
    (h₁ : Steps P a c d) (h₂ : Steps P b d f) : Steps P (a+b) c f := by
  induction a generalizing c with
  | zero => obtain rfl := h₁; simpa using h₂
  | succ a ih =>
    obtain ⟨c₁,hs,hr⟩ := h₁
    rw [Nat.add_right_comm]
    exact ⟨c₁,hs,ih hr⟩

theorem codeAt_slice {P L : List EndStatement.Instr} {e : ℕ} (h : CodeAt P e L) (i k : ℕ)
    (hi : i ≤ L.length) : CodeAt P (e+i) ((L.drop i).take k) := by
  obtain ⟨r,hr⟩ := h
  refine ⟨(L.drop i).drop k ++ r,?_⟩
  rw [← List.drop_drop,← hr,List.drop_append_of_le_length hi,← List.append_assoc,
    List.take_append_drop]

theorem loadsIn_straight_noLoad {w : ℕ} {P : List EndStatement.Instr} {S : Set ℤ}
    (l : List EndStatement.Instr) (pc : ℕ) (m : ℤ → BitVec w) (hcode : CodeAt P pc l)
    (hl : ∀ i ∈ l, Straight i) (hnl : ∀ i j, EndStatement.Instr.load i j ∉ l) :
    OracleWordLoadsIn P S l.length ⟨pc,m⟩ :=
  OracleWordLoadsIn.straight l pc m hcode hl (fun k hk i j hij => by
    exfalso
    exact hnl i j (List.mem_of_getElem? hij))

theorem loopBlock_explicit (e : ℕ) : wordDivisionLoopBlock e =
    [.bltz 6 (e+2), .bltz 8 (e+13), .load 2 7, .add 0 0 0, .sub 3 1 2,
    .bltz 3 (e+11), .add 0 0 4, .add 1 3 5, .add 7 7 4, .add 6 6 4,
    .bltz 8 e, .bltz 8 (e+12), .bltz 8 (e+8)] := rfl

theorem loop_iter {w : ℕ} {P : List EndStatement.Instr} {e : ℕ}
    (hcode : CodeAt P e (wordDivisionLoopBlock e)) (S : Set ℤ) (s : ℤ → BitVec w)
    (hc : (s 6).toInt < 0) (hj : (s 8).toInt < 0) (hp : (s 7).toInt ∈ S) :
    ∃ s', Steps P 10 ⟨e,s⟩ ⟨e,s'⟩ ∧ OracleWordLoadsIn P S 10 ⟨e,s⟩ ∧ s' 4 = s 4 ∧ s' 5 = s 5 ∧
      s' 6 = s 6 + s 4 ∧ s' 7 = s 7 + s 4 ∧ s' 8 = s 8 := by
  rw [loopBlock_explicit] at hcode
  have g0 : P.getD e .reject = .bltz 6 (e+2) := hcode.head
  have step0 : step P ⟨e,s⟩ = .inl ⟨e+2,s⟩ := by rw [br_step_bltz' g0]; simp [hc]
  have cA : CodeAt P (e+2) [.load 2 7, .add 0 0 0, .sub 3 1 2] := by
    simpa using codeAt_slice hcode 2 3 (by simp)
  have gB : P.getD (e+5) .reject = .bltz 3 (e+11) := by
    have := codeAt_slice hcode 5 1 (by simp)
    exact (by simpa using this : CodeAt P (e+5) [.bltz 3 (e+11)]).head
  have gE : P.getD (e+10) .reject = .bltz 8 e := by
    have := codeAt_slice hcode 10 1 (by simp)
    exact (by simpa using this : CodeAt P (e+10) [.bltz 8 e]).head
  have g11 : P.getD (e+11) .reject = .bltz 8 (e+12) := by
    have := codeAt_slice hcode 11 1 (by simp)
    exact (by simpa using this : CodeAt P (e+11) [.bltz 8 (e+12)]).head
  have g12 : P.getD (e+12) .reject = .bltz 8 (e+8) := by
    have := codeAt_slice hcode 12 1 (by simp)
    exact (by simpa using this : CodeAt P (e+12) [.bltz 8 (e+8)]).head
  have strA : ∀ i ∈ ([.load 2 7, .add 0 0 0, .sub 3 1 2] : List EndStatement.Instr), Straight i := by
    intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl|rfl|rfl <;> trivial
  set sA := effects ([.load 2 7, .add 0 0 0, .sub 3 1 2] : List EndStatement.Instr) s with hsA
  have stA : Steps P 3 ⟨e+2,s⟩ ⟨e+5,sA⟩ := steps_straight _ (e+2) s cA strA
  have ldA : OracleWordLoadsIn P S 3 ⟨e+2,s⟩ := by
    have := OracleWordLoadsIn.straight (S := S) _ (e+2) s cA strA (by
      intro k hk i j hij
      simp only [List.length_cons, List.length_nil] at hk
      interval_cases k <;> simp at hij
      obtain ⟨-, rfl⟩ := hij
      simpa using hp)
    simpa using this
  have a4 : sA 4 = s 4 := by simp [hsA, effects, effect, Function.update_apply]
  have a5 : sA 5 = s 5 := by simp [hsA, effects, effect, Function.update_apply]
  have a6 : sA 6 = s 6 := by simp [hsA, effects, effect, Function.update_apply]
  have a7 : sA 7 = s 7 := by simp [hsA, effects, effect, Function.update_apply]
  have a8 : sA 8 = s 8 := by simp [hsA, effects, effect, Function.update_apply]
  have ld1 (pc : ℕ) (mm : ℤ → BitVec w) (hh : ∀ i j, P.getD pc .reject ≠ .load i j) :
      OracleWordLoadsIn P S 1 ⟨pc,mm⟩ := OracleWordLoadsIn.one (fun i j h => absurd h (hh i j))
  have l0 : OracleWordLoadsIn P S 1 ⟨e,s⟩ := ld1 _ _ (by simp only [g0]; intro i j h; cases h)
  have lB : OracleWordLoadsIn P S 1 ⟨e+5,sA⟩ := ld1 _ _ (by simp only [gB]; intro i j h; cases h)
  have lE : ∀ mm : ℤ → BitVec w, OracleWordLoadsIn P S 1 ⟨e+10,mm⟩ :=
    fun mm => ld1 _ _ (by simp only [gE]; intro i j h; cases h)
  have l11 : ∀ mm : ℤ → BitVec w, OracleWordLoadsIn P S 1 ⟨e+11,mm⟩ :=
    fun mm => ld1 _ _ (by simp only [g11]; intro i j h; cases h)
  have l12 : ∀ mm : ℤ → BitVec w, OracleWordLoadsIn P S 1 ⟨e+12,mm⟩ :=
    fun mm => ld1 _ _ (by simp only [g12]; intro i j h; cases h)
  have hsj : (sA 8).toInt < 0 := by rw [a8]; exact hj
  by_cases hsk : (sA 3).toInt < 0
  · -- skipped digit
    have sB : step P ⟨e+5,sA⟩ = .inl ⟨e+11,sA⟩ := by rw [br_step_bltz' gB]; simp [hsk]
    have s11 : step P ⟨e+11,sA⟩ = .inl ⟨e+12,sA⟩ := by rw [br_step_bltz' g11]; simp [hsj]
    have s12 : step P ⟨e+12,sA⟩ = .inl ⟨e+8,sA⟩ := by rw [br_step_bltz' g12]; simp [hsj]
    have cC : CodeAt P (e+8) [.add 7 7 4, .add 6 6 4] := by
      simpa using codeAt_slice hcode 8 2 (by simp)
    have strC : ∀ i ∈ ([.add 7 7 4, .add 6 6 4] : List EndStatement.Instr), Straight i := by
      intro i hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl|rfl <;> trivial
    set sC := effects ([.add 7 7 4, .add 6 6 4] : List EndStatement.Instr) sA with hsC
    have stC : Steps P 2 ⟨e+8,sA⟩ ⟨e+10,sC⟩ := steps_straight _ (e+8) sA cC strC
    have ldC : OracleWordLoadsIn P S 2 ⟨e+8,sA⟩ :=
      loadsIn_straight_noLoad (S := S) _ (e+8) sA cC strC (by simp)
    have c8 : sC 8 = sA 8 := by simp [hsC, effects, effect, Function.update_apply]
    have sE : step P ⟨e+10,sC⟩ = .inl ⟨e,sC⟩ := by
      rw [br_step_bltz' gE]; simp [c8, hsj]
    refine ⟨sC,?_,?_,?_,?_,?_,?_,?_⟩
    · have := steps_comp (steps_one' step0) (steps_comp stA (steps_comp (steps_one' sB)
        (steps_comp (steps_one' s11) (steps_comp (steps_one' s12) (steps_comp stC (steps_one' sE)))))) 
      simpa using this
    · have := (l0.trans (steps_one' step0) (ldA.trans stA (lB.trans (steps_one' sB) ((l11 _).trans (steps_one' s11)
        ((l12 _).trans (steps_one' s12) (ldC.trans stC (lE _)))))))
      simpa using this
    · simp [hsC, effects, effect, Function.update_apply, a4]
    · simp [hsC, effects, effect, Function.update_apply, a5]
    · simp [hsC, effects, effect, Function.update_apply, a6, a4]
    · simp [hsC, effects, effect, Function.update_apply, a7, a4]
    · simp [hsC, effects, effect, Function.update_apply, a8]
  · have sB : step P ⟨e+5,sA⟩ = .inl ⟨e+6,sA⟩ := by rw [br_step_bltz' gB]; simp [hsk]
    have cD : CodeAt P (e+6) [.add 0 0 4, .add 1 3 5, .add 7 7 4, .add 6 6 4] := by
      simpa using codeAt_slice hcode 6 4 (by simp)
    have strD : ∀ i ∈ ([.add 0 0 4, .add 1 3 5, .add 7 7 4, .add 6 6 4] : List EndStatement.Instr),
        Straight i := by
      intro i hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl|rfl|rfl|rfl <;> trivial
    set sD := effects ([.add 0 0 4, .add 1 3 5, .add 7 7 4, .add 6 6 4] : List EndStatement.Instr) sA
      with hsD
    have stD : Steps P 4 ⟨e+6,sA⟩ ⟨e+10,sD⟩ := steps_straight _ (e+6) sA cD strD
    have ldD : OracleWordLoadsIn P S 4 ⟨e+6,sA⟩ :=
      loadsIn_straight_noLoad (S := S) _ (e+6) sA cD strD (by simp)
    have d8 : sD 8 = sA 8 := by simp [hsD, effects, effect, Function.update_apply]
    have sE : step P ⟨e+10,sD⟩ = .inl ⟨e,sD⟩ := by
      rw [br_step_bltz' gE]; simp [d8, hsj]
    refine ⟨sD,?_,?_,?_,?_,?_,?_,?_⟩
    · have := steps_comp (steps_one' step0) (steps_comp stA (steps_comp (steps_one' sB)
        (steps_comp stD (steps_one' sE))))
      simpa using this
    · have := (l0.trans (steps_one' step0) (ldA.trans stA (lB.trans (steps_one' sB)
        (ldD.trans stD (lE _)))))
      simpa using this
    · simp [hsD, effects, effect, Function.update_apply, a4]
    · simp [hsD, effects, effect, Function.update_apply, a5]
    · simp [hsD, effects, effect, Function.update_apply, a6, a4]
    · simp [hsD, effects, effect, Function.update_apply, a7, a4]
    · simp [hsD, effects, effect, Function.update_apply, a8]

theorem loopBlock_loadsIn {w : ℕ} (hw : 0 < w) {P : List EndStatement.Instr} {e : ℕ}
    (hcode : CodeAt P e (wordDivisionLoopBlock e)) (S : Set ℤ) (R : ℕ)
    (hcont : ∀ s' : ℤ → BitVec w, (s' 8).toInt < 0 → OracleWordLoadsIn P S R ⟨e+13,s'⟩) :
    ∀ (k : ℕ) (s : ℤ → BitVec w) (T : ℤ), s 4 = BitVec.ofInt w 1 → s 6 = BitVec.ofInt w (-(k : ℤ)) →
      s 7 = BitVec.ofInt w T → (s 8).toInt < 0 → 0 ≤ T → T+k < (2 : ℤ)^(w-1) →
      (∀ i : ℕ, i < k → T+i ∈ S) → OracleWordLoadsIn P S (10*k+2+R) ⟨e,s⟩ := by
  intro k
  have hpos : (0 : ℤ) < 2^(w-1) := by positivity
  induction k with
  | zero =>
    intro s T h4 h6 h7 h8 hT hTk hS
    rw [loopBlock_explicit] at hcode
    have g0 : P.getD e .reject = .bltz 6 (e+2) := hcode.head
    have g1 : P.getD (e+1) .reject = .bltz 8 (e+13) := by
      have := codeAt_slice hcode 1 1 (by simp)
      exact (by simpa using this : CodeAt P (e+1) [.bltz 8 (e+13)]).head
    have h6' : ¬ (s 6).toInt < 0 := by
      rw [h6]; simp
    have s0 : step P ⟨e,s⟩ = .inl ⟨e+1,s⟩ := by rw [br_step_bltz' g0]; simp [h6']
    have s1 : step P ⟨e+1,s⟩ = .inl ⟨e+13,s⟩ := by rw [br_step_bltz' g1]; simp [h8]
    have l0 : OracleWordLoadsIn P S 1 ⟨e,s⟩ :=
      OracleWordLoadsIn.one (fun i j h => by simp only [g0] at h; cases h)
    have l1 : OracleWordLoadsIn P S 1 ⟨e+1,s⟩ :=
      OracleWordLoadsIn.one (fun i j h => by simp only [g1] at h; cases h)
    have := l0.trans (steps_one' s0) (l1.trans (steps_one' s1) (hcont s h8))
    rwa [show 1 + (1 + R) = 10*0+2+R by omega] at this
  | succ k ih =>
    intro s T h4 h6 h7 h8 hT hTk hS
    have hc : (s 6).toInt < 0 := by
      rw [h6, BitVec.toInt_ofInt_eq_self hw (by push_cast; omega) (by push_cast; omega)]
      push_cast; omega
    have hp : (s 7).toInt = T := by
      rw [h7, BitVec.toInt_ofInt_eq_self hw (by omega) (by push_cast at hTk; omega)]
    obtain ⟨s',hst,hld,e4,-,e6,e7,e8⟩ := loop_iter hcode S s hc h8 (by
      rw [hp]; simpa using hS 0 (by omega))
    have := hld.trans hst (ih s' (T+1) (by rw [e4]; exact h4)
      (by rw [e6,h6,h4,← BitVec.ofInt_add]; congr 1; push_cast; omega)
      (by rw [e7,h7,h4,← BitVec.ofInt_add])
      (by rw [e8]; exact h8) (by omega) (by push_cast at hTk ⊢; omega)
      (fun i hi => by
        have := hS (i+1) (by omega)
        rwa [show T+((i+1 : ℕ) : ℤ) = T+1+i by push_cast; ring] at this))
    rwa [show 10 + (10*k+2+R) = 10*(k+1)+2+R by omega] at this

theorem br_codeAt_getD {P L : List EndStatement.Instr} {e i : ℕ} (h : CodeAt P e L)
    (hi : i < L.length) : P.getD (e+i) .reject = L.getD i .reject := by
  obtain ⟨r,hr⟩ := h
  rw [List.getD_eq_getElem?_getD,List.getD_eq_getElem?_getD]
  have : P[e+i]? = (P.drop e)[i]? := by rw [List.getElem?_drop]
  rw [this,← hr,List.getElem?_append_left hi]

theorem restore_loadsIn {w : ℕ} {P : List EndStatement.Instr} {e : ℕ} (S : Set ℤ)
    (hcode : CodeAt P e (wordDivisionRestoreBlock e)) (s : ℤ → BitVec w) (h8 : (s 8).toInt < 0) :
    OracleWordLoadsIn P S 3 ⟨e,s⟩ := by
  have hb : wordDivisionRestoreBlock e = [.bltz 9 (e+3), .bltz 8 (e+2), .bltz 8 (e+5), .sub 0 5 0,
    .bltz 8 (e+5)] := rfl
  rw [hb] at hcode
  have g0 : P.getD e .reject = .bltz 9 (e+3) := hcode.head
  have g1 : P.getD (e+1) .reject = .bltz 8 (e+2) := br_codeAt_getD hcode (i := 1) (by simp)
  have g2 : P.getD (e+2) .reject = .bltz 8 (e+5) := br_codeAt_getD hcode (i := 2) (by simp)
  have g3 : P.getD (e+3) .reject = .sub 0 5 0 := br_codeAt_getD hcode (i := 3) (by simp)
  have g4 : P.getD (e+4) .reject = .bltz 8 (e+5) := br_codeAt_getD hcode (i := 4) (by simp)
  have nl (pc : ℕ) (mm : ℤ → BitVec w) (hh : ∀ i j, P.getD pc .reject ≠ .load i j) :
      OracleWordLoadsIn P S 1 ⟨pc,mm⟩ := OracleWordLoadsIn.one (fun i j h => absurd h (hh i j))
  have n0 := nl e s (by simp only [g0]; intro i j h; cases h)
  by_cases h9 : (s 9).toInt < 0
  · have s0 : step P ⟨e,s⟩ = .inl ⟨e+3,s⟩ := by rw [br_step_bltz' g0]; simp [h9]
    have c3 : CodeAt P (e+3) [.sub 0 5 0] := by
      have := codeAt_slice hcode 3 1 (by simp)
      simpa using this
    have st3 : Steps P 1 ⟨e+3,s⟩ ⟨e+3+1,effects [.sub 0 5 0] s⟩ := by
      simpa using steps_straight (P := P) [.sub 0 5 0] (e+3) s c3 (by simp [Straight])
    have n3 := nl (e+3) s (by simp only [g3]; intro i j h; cases h)
    set s3 := effects [EndStatement.Instr.sub 0 5 0] s with hs3
    have h83 : (s3 8).toInt < 0 := by simpa [hs3, effects, effect, Function.update_apply] using h8
    have s4 : step P ⟨e+3+1,s3⟩ = .inl ⟨e+5,s3⟩ := by rw [br_step_bltz' g4]; simp [h83]
    have n4 := nl (e+3+1) s3 (by simp only [g4]; intro i j h; cases h)
    exact n0.trans (steps_one' s0) (n3.trans st3 n4)
  · have s0 : step P ⟨e,s⟩ = .inl ⟨e+1,s⟩ := by rw [br_step_bltz' g0]; simp [h9]
    have s1 : step P ⟨e+1,s⟩ = .inl ⟨e+2,s⟩ := by rw [br_step_bltz' g1]; simp [h8]
    have n1 := nl (e+1) s (by simp only [g1]; intro i j h; cases h)
    have n2 := nl (e+2) s (by simp only [g2]; intro i j h; cases h)
    exact n0.trans (steps_one' s0) (n1.trans (steps_one' s1) n2)

/-- A load-free segment, run exactly, with no loads to cover. -/
theorem noLoad_segment {w : ℕ} {P seg : List EndStatement.Instr} {e F : ℕ}
    {m : ℤ → BitVec w} {Q : (ℤ → BitVec w) → Prop} (hcode : CodeAt P e seg) (hne : seg ≠ [])
    (hjump : ∀ i t, EndStatement.Instr.bltz i t ∈ seg → e ≤ t)
    (hnl : ∀ i j, EndStatement.Instr.load i j ∉ seg)
    (h : ∀ (before after : List EndStatement.Instr), before.length = e → ∀ t : ℕ, ∃ next,
      EndStatement.exec (before ++ seg ++ after) (t+F) before.length m =
        EndStatement.exec (before ++ seg ++ after) t (before.length+seg.length) next ∧ Q next) :
    ∃ next, Steps P F ⟨e,m⟩ ⟨e+seg.length,next⟩ ∧ Q next ∧
      ∀ S : Set ℤ, OracleWordLoadsIn P S F ⟨e,m⟩ := by
  obtain ⟨r,hr⟩ := hcode
  have hlen : e < P.length := by
    by_contra! hn
    rw [List.drop_of_length_le hn] at hr
    exact hne (List.append_eq_nil_iff.mp hr).1
  have hP : P = P.take e ++ seg ++ r := by
    rw [List.append_assoc,hr,List.take_append_drop]
  have hbl : (P.take e).length = e := by simp; omega
  obtain ⟨next,hS,hQ⟩ := steps_of_segment (before := P.take e) (seg := seg) (F := F) (m := m) (Q := Q)
    (fun after t => by
      obtain ⟨next,h1,h2⟩ := h (P.take e) after hbl t
      exact ⟨next,h1,h2⟩)
  rw [hbl] at hS
  refine ⟨next,?_,hQ,fun S => ?_⟩
  · rw [hP]
    exact steps_append r hS
  · have hS' : Steps (P.take e ++ seg) F ⟨(P.take e).length,m⟩ ⟨(P.take e).length+seg.length,next⟩ := by
      rw [hbl]; exact hS
    have := loadsIn_noLoad (P.take e) seg S (by rw [hbl]; exact hjump) hnl hS'
    rw [hbl] at this
    rw [hP]
    exact OracleWordLoadsIn.append r hS this

theorem decode_explicit (E : ℕ) (desc : ℤ) : selectorTileDecode E desc =
    [.sub 9 9 9, .add 0 9 9, .add 1 desc 9, .add 2 (desc+1) 9, .add 3 (desc+2) 9, .add 4 (desc+3) 9,
     .add 5 9 9, .add 6 (desc+2) 9, .add 7 (desc+4) 9, .add 8 (desc+5) 9] ++
    ([.load 1 1] ++ (wordDivisionMagnitudeBlock (E+11) ++ (wordDivisionBuildBlock (E+17) ++
      (wordDivisionRewind ++ (wordDivisionLoopBlock (E+26) ++ wordDivisionRestoreBlock (E+39)))))) := by
  simp only [selectorTileDecode, wordDivisionSigned, wordDivisionUnsigned, List.append_assoc]
  rfl

theorem decode_loadsIn {w : ℕ} (hw : 0 < w) {P : List EndStatement.Instr} {E : ℕ}
    (desc source table : ℤ) (d bits : ℕ) (m : ℤ → BitVec w)
    (hcode : CodeAt P E (selectorTileDecode E desc)) (hdesc : 10 ≤ desc)
    (hSrc : m desc = BitVec.ofInt w source) (hsource : 10 ≤ source)
    (hsourceWord : source < (2 : ℤ)^(w-1))
    (hD : m (desc+1) = BitVec.ofInt w d) (hN : m (desc+2) = BitVec.ofInt w (-(bits : ℤ)))
    (hOne : m (desc+3) = 1) (hT : m (desc+4) = BitVec.ofInt w (table+bits-1))
    (hJump : (m (desc+5)).toInt < 0) (hn : (bits : ℤ) ≤ (2 : ℤ)^(w-1))
    (ha : 10 ≤ table) (ha' : table+bits < (2 : ℤ)^(w-1)) :
    OracleWordLoadsIn P ({source} ∪ Set.Ico table (table+bits)) (16*bits+24) ⟨E,m⟩ := by
  have hpos : (0 : ℤ) < 2^(w-1) := by positivity
  rw [decode_explicit] at hcode
  set S : Set ℤ := {source} ∪ Set.Ico table (table+bits) with hS
  have cS := hcode.left
  have hr1 := hcode.right
  simp only [List.length_cons, List.length_nil] at hr1
  have cL : CodeAt P (E+10) [EndStatement.Instr.load 1 1] := (hr1.left (l₂ := _)).cast_pos (by omega)
  have hr2 : CodeAt P (E+11) (wordDivisionMagnitudeBlock (E+11) ++
      (wordDivisionBuildBlock (E+17) ++
        (wordDivisionRewind ++ (wordDivisionLoopBlock (E+26) ++ wordDivisionRestoreBlock (E+39))))) :=
    hr1.right.cast_pos (by simp)
  have cM : CodeAt P (E+11) (wordDivisionMagnitudeBlock (E+11)) := hr2.left
  have hr3 : CodeAt P (E+17) (wordDivisionBuildBlock (E+17) ++
        (wordDivisionRewind ++ (wordDivisionLoopBlock (E+26) ++ wordDivisionRestoreBlock (E+39)))) :=
    hr2.right.cast_pos (by simp [wordDivisionMagnitudeBlock])
  have cB : CodeAt P (E+17) (wordDivisionBuildBlock (E+17)) := hr3.left
  have hr4 : CodeAt P (E+24) (wordDivisionRewind ++
        (wordDivisionLoopBlock (E+26) ++ wordDivisionRestoreBlock (E+39))) :=
    hr3.right.cast_pos (by simp [wordDivisionBuildBlock])
  have cW : CodeAt P (E+24) wordDivisionRewind := hr4.left
  have hr5 : CodeAt P (E+26) (wordDivisionLoopBlock (E+26) ++ wordDivisionRestoreBlock (E+39)) :=
    hr4.right.cast_pos (by simp [wordDivisionRewind])
  have cP : CodeAt P (E+26) (wordDivisionLoopBlock (E+26)) := hr5.left
  have cR : CodeAt P (E+39) (wordDivisionRestoreBlock (E+39)) :=
    hr5.right.cast_pos (by simp [wordDivisionLoopBlock])
  -- setup
  have strS : ∀ i ∈ ([.sub 9 9 9, .add 0 9 9, .add 1 desc 9, .add 2 (desc+1) 9, .add 3 (desc+2) 9,
      .add 4 (desc+3) 9, .add 5 9 9, .add 6 (desc+2) 9, .add 7 (desc+4) 9, .add 8 (desc+5) 9] :
      List EndStatement.Instr), Straight i := by
    intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> trivial
  set mid := effects ([.sub 9 9 9, .add 0 9 9, .add 1 desc 9, .add 2 (desc+1) 9, .add 3 (desc+2) 9,
      .add 4 (desc+3) 9, .add 5 9 9, .add 6 (desc+2) 9, .add 7 (desc+4) 9, .add 8 (desc+5) 9] :
      List EndStatement.Instr) m with hmid
  have stS : Steps P 10 ⟨E,m⟩ ⟨E+10,mid⟩ := steps_straight _ E m cS strS
  have ldS : OracleWordLoadsIn P S 10 ⟨E,m⟩ :=
    loadsIn_straight_noLoad (S := S) _ E m cS strS (by simp)
  have hr₁ : ∀ k : ℤ, 0 ≤ k → ∀ q : ℤ, q < 10 → desc+k ≠ q := by intro k hk q hq; omega
  have hr₀ : ∀ q : ℤ, q < 10 → desc ≠ q := by intro q hq; omega
  have m9 : mid 9 = 0 := by simp [hmid, effects, effect, Function.update_apply]
  have m0 : mid 0 = 0 := by simp [hmid, effects, effect, Function.update_apply]
  have m5 : mid 5 = 0 := by simp [hmid, effects, effect, Function.update_apply]
  have m1 : mid 1 = BitVec.ofInt w source := by
    simp [hmid, effects, effect, Function.update_apply, hr₁, hr₀, hSrc]
  have m2 : mid 2 = BitVec.ofInt w d := by
    simp [hmid, effects, effect, Function.update_apply, hr₁, hr₀, hD]
  have m3 : mid 3 = BitVec.ofInt w (-(bits : ℤ)) := by
    simp [hmid, effects, effect, Function.update_apply, hr₁, hr₀, hN]
  have m4 : mid 4 = BitVec.ofInt w 1 := by
    simp [hmid, effects, effect, Function.update_apply, hr₁, hr₀, hOne]
  have m6 : mid 6 = BitVec.ofInt w (-(bits : ℤ)) := by
    simp [hmid, effects, effect, Function.update_apply, hr₁, hr₀, hN]
  have m7 : mid 7 = BitVec.ofInt w (table+bits-1) := by
    simp [hmid, effects, effect, Function.update_apply, hr₁, hr₀, hT]
  have m8 : (mid 8).toInt < 0 := by
    simpa [hmid, effects, effect, Function.update_apply, hr₁, hr₀] using hJump
  have mout (z : ℤ) (hz : 10 ≤ z) : mid z = m z := by
    simp [hmid, effects, effect, Function.update_apply, show z ≠ 0 by omega, show z ≠ 1 by omega,
      show z ≠ 2 by omega, show z ≠ 3 by omega, show z ≠ 4 by omega, show z ≠ 5 by omega,
      show z ≠ 6 by omega, show z ≠ 7 by omega, show z ≠ 8 by omega, show z ≠ 9 by omega]
  -- the load
  have hsrc : (mid 1).toInt = source := by
    rw [m1, BitVec.toInt_ofInt_eq_self hw (by omega) hsourceWord]
  have ldL : OracleWordLoadsIn P S 1 ⟨E+10,mid⟩ := by
    refine OracleWordLoadsIn.one (fun i j h => ?_)
    have g : P.getD (E+10) .reject = .load 1 1 := cL.head
    simp only at h
    rw [g] at h
    obtain ⟨-,rfl⟩ := by simpa using h
    rw [hsrc]; exact Or.inl rfl
  set ready := effects [EndStatement.Instr.load 1 1] mid with hready
  have stL : Steps P 1 ⟨E+10,mid⟩ ⟨E+10+1,ready⟩ :=
    steps_straight (P := P) [.load 1 1] (E+10) mid cL (by simp [Straight])
  have r1 : ready 1 = m source := by
    simp [hready, effects, effect, hsrc, mout source hsource]
  have rr (z : ℤ) (hz : z ≠ 1) : ready z = mid z := by
    simp [hready, effects, effect, Function.update_apply, hz]
  -- magnitude block
  have hx1 : ready 1 = BitVec.ofInt w (m source).toInt := by rw [r1]; exact (BitVec.ofInt_toInt).symm
  have hr5 : ready 5 = 0 := by rw [rr 5 (by decide), m5]
  have hr8 : (ready 8).toInt < 0 := by rw [rr 8 (by decide)]; exact m8
  obtain ⟨magS,stM,hmagS,ldM⟩ := noLoad_segment (P := P) (e := E+11) (F := 4) (m := ready)
    (Q := fun next => next = fun a => if a = 1 then BitVec.ofInt w (m source).toInt.natAbs
      else if a = 9 then ready 1 else ready a) cM (by simp [wordDivisionMagnitudeBlock])
    (by
      intro i t h
      simp [wordDivisionMagnitudeBlock] at h
      omega)
    (by intro i j h; simp [wordDivisionMagnitudeBlock] at h)
    (by
      intro before after hbl t
      rw [← hbl]
      refine ⟨_, ?_, rfl⟩
      have := wordDivisionMagnitudeBlock_continue before after ready (m source).toInt t hw hr5 hr8 hx1
        (BitVec.le_toInt _) (BitVec.toInt_lt)
      simpa [wordDivisionMagnitudeBlock] using this)
  subst hmagS
  set magS : ℤ → BitVec w := fun a => if a = 1 then BitVec.ofInt w (m source).toInt.natAbs
      else if a = 9 then ready 1 else ready a with hmagdef
  have g2 : magS 2 = BitVec.ofInt w d := by simp [hmagdef, rr 2 (by decide), m2]
  have g3 : magS 3 = BitVec.ofInt w (-(bits : ℤ)) := by simp [hmagdef, rr 3 (by decide), m3]
  have g4 : magS 4 = BitVec.ofInt w 1 := by simp [hmagdef, rr 4 (by decide), m4]
  have g5 : magS 5 = 0 := by simp [hmagdef, rr 5 (by decide), m5]
  have g6 : magS 6 = BitVec.ofInt w (-(bits : ℤ)) := by simp [hmagdef, rr 6 (by decide), m6]
  have g7 : magS 7 = BitVec.ofInt w (table+bits-1) := by simp [hmagdef, rr 7 (by decide), m7]
  have g8 : (magS 8).toInt < 0 := by simpa [hmagdef, rr 8 (by decide)] using m8
  -- build block
  have hlast : table+bits-1 < (2 : ℤ)^(w-1) := by omega
  have hbs : ∀ i < bits, let s := (wordDivisionBuildNext^[i]) magS
      (s 6).toInt < 0 ∧ (s 8).toInt < 0 ∧ 9 ≤ (s 7).toInt := by
    intro i hi
    obtain ⟨-,-,h6,h7,h8,-⟩ := wordDivisionBuild_prefix magS (table+bits-1) d bits i hw g2 g4 g6 g7
      (by omega) hlast hi.le
    dsimp only
    have hi' : (i : ℤ) < bits := by exact_mod_cast hi
    rw [h6, h7, h8, BitVec.toInt_ofInt_eq_self hw (by omega) (by omega),
      BitVec.toInt_ofInt_eq_self hw (by omega) (by omega)]
    exact ⟨by omega, g8, by omega⟩
  have hbstop : let s := (wordDivisionBuildNext^[bits]) magS
      0 ≤ (s 6).toInt ∧ (s 8).toInt < 0 := by
    obtain ⟨-,-,h6,-,h8,-⟩ := wordDivisionBuild_prefix magS (table+bits-1) d bits bits hw g2 g4 g6 g7
      (by omega) hlast le_rfl
    dsimp only
    rw [h6, h8, sub_self, BitVec.toInt_ofInt_eq_self hw (by omega) hpos]
    exact ⟨le_rfl, g8⟩
  obtain ⟨built,stB,hbuilt,ldB⟩ := noLoad_segment (P := P) (e := E+17) (F := 6*bits+2) (m := magS)
    (Q := fun next => next = (wordDivisionBuildNext^[bits]) magS) cB
    (by simp [wordDivisionBuildBlock])
    (by
      intro i t h
      simp [wordDivisionBuildBlock] at h
      omega)
    (by intro i j h; simp [wordDivisionBuildBlock] at h)
    (by
      intro before after hbl t
      rw [← hbl]
      refine ⟨_, ?_, rfl⟩
      have := wordDivisionBuildBlock_continue before after magS bits t hbs hbstop
      simpa [wordDivisionBuildBlock] using this)
  subst hbuilt
  set bd : ℤ → BitVec w := (wordDivisionBuildNext^[bits]) magS with hbd
  have hold (z : ℤ) (hz : z ≤ 9) (h2 : z ≠ 2) (h6 : z ≠ 6) (h7 : z ≠ 7) : bd z = magS z :=
    wordDivisionBuild_preserve_register magS (table+bits-1) z d bits bits hw g2 g4 g6 g7
      (by omega) hlast le_rfl (Or.inl (by omega)) h2 h6 h7
  obtain ⟨-,-,-,hb7,hb8,-⟩ := wordDivisionBuild_prefix magS (table+bits-1) d bits bits hw g2 g4 g6 g7
    (by omega) hlast le_rfl
  rw [show table+(bits : ℤ)-1-bits = table-1 by ring] at hb7
  have b3 : bd 3 = BitVec.ofInt w (-(bits : ℤ)) := (hold 3 (by decide) (by decide) (by decide) (by decide)).trans g3
  have b4 : bd 4 = BitVec.ofInt w 1 := (hold 4 (by decide) (by decide) (by decide) (by decide)).trans g4
  have b5 : bd 5 = 0 := (hold 5 (by decide) (by decide) (by decide) (by decide)).trans g5
  have b8 : (bd 8).toInt < 0 := by
    show ((wordDivisionBuildNext^[bits]) magS 8).toInt < 0
    rw [hb8]; exact g8
  -- rewind
  have strW : ∀ i ∈ ([.add 6 3 5, .add 7 7 4] : List EndStatement.Instr), Straight i := by
    intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl|rfl <;> trivial
  have cW' : CodeAt P (E+24) [.add 6 3 5, .add 7 7 4] := cW
  set rw' := effects ([.add 6 3 5, .add 7 7 4] : List EndStatement.Instr) bd with hrw
  have stW : Steps P 2 ⟨E+24,bd⟩ ⟨E+24+2,rw'⟩ := steps_straight _ (E+24) bd cW' strW
  have ldW : OracleWordLoadsIn P S 2 ⟨E+24,bd⟩ :=
    loadsIn_straight_noLoad (S := S) _ (E+24) bd cW' strW (by simp)
  have w4 : rw' 4 = BitVec.ofInt w 1 := by simp [hrw, effects, effect, Function.update_apply, b4]
  have w6 : rw' 6 = BitVec.ofInt w (-(bits : ℤ)) := by
    simp [hrw, effects, effect, Function.update_apply, b3, b5]
  have w7 : rw' 7 = BitVec.ofInt w table := by
    have hb7' : bd 7 = BitVec.ofInt w (table-1) := hb7
    simp [hrw, effects, effect, Function.update_apply, hb7', b4]
    rw [show (1#w) = BitVec.ofInt w 1 by simp, ← BitVec.ofInt_add]
    congr 1; omega
  have w8 : (rw' 8).toInt < 0 := by simpa [hrw, effects, effect, Function.update_apply] using b8
  -- loop and restore
  have ldP := loopBlock_loadsIn hw cP S 3 (fun s' h8 => restore_loadsIn S cR s' h8) bits rw' table
    w4 w6 w7 w8 (by omega) (by omega) (fun i hi => Or.inr ⟨by omega, by omega⟩)
  have := ldS.trans stS (ldL.trans stL ((ldM S).trans stM ((ldB S).trans stB (ldW.trans stW ldP))))
  rwa [show 10 + (1 + (4 + (6*bits+2 + (2 + (10*bits+2+3))))) = 16*bits+24 by omega] at this

theorem batchRead_explicit (e : ℕ) (state : ℤ) : selectorTileBatchRead e state =
    [.bltz (state+2) (e+2), .bltz (state+4) (e+52), .load (state+6) state] ++
    (selectorTileDecode (e+3) (state+6) ++
    [.store (state+1) 0, .add state state (state+3),
     .add (state+1) (state+1) (state+3), .add (state+2) (state+2) (state+3),
     .bltz (state+4) e]) := by
  simp only [selectorTileBatchRead, List.append_assoc]

theorem batch_iter {w : ℕ} {d : SelectorTileBatchReadDivisor w} (b : SelectorTileBatch d)
    {P : List EndStatement.Instr} {e : ℕ}
    (hcode : CodeAt P e (selectorTileBatchRead e b.state)) (m : ℤ → BitVec w) (j : ℕ)
    (hj : j < b.count) (h : b.Ready m j) :
    ∃ next, Steps P (16*d.bits+31) ⟨e,m⟩ ⟨e,next⟩ ∧ b.Ready next (j+1) ∧
      OracleWordLoadsIn P (h2Low ∪ h2BatchRegion b) (16*d.bits+31) ⟨e,m⟩ := by
  have hpow : 0 < (2 : ℤ)^(w-1) := by positivity
  have hreq : (m b.state).toInt = b.requests+j := by
    rw [h.reqPtr,BitVec.toInt_ofInt_eq_self d.word] <;>
      have := b.addressUpper <;> have := b.resultLower <;>
      have := b.requestLower <;> have := b.stateLower <;> omega
  have hout : (m (b.state+1)).toInt = b.results+j := by
    rw [h.outPtr,BitVec.toInt_ofInt_eq_self d.word] <;>
      have := b.addressUpper <;> have := b.resultLower <;>
      have := b.requestLower <;> have := b.stateLower <;> omega
  have hcount : (m (b.state+2)).toInt < 0 := by
    rw [h.counter,BitVec.toInt_ofInt_eq_self d.word] <;>
      have := b.addressUpper <;> have := b.resultLower <;>
      have := b.requestLower <;> have := b.stateLower <;> omega
  have hsrcS := b.sourceOutsideState j hj
  have hsrcR := b.sourceOutsideResults j hj
  have ho := b.resultLower
  have hr := b.requestLower
  have hsl := b.stateLower
  rw [batchRead_explicit] at hcode
  have g0 : P.getD e .reject = .bltz (b.state+2) (e+2) := hcode.head
  have g1 : P.getD (e+1) .reject = .bltz (b.state+4) (e+52) :=
    br_codeAt_getD hcode (i := 1) (by simp)
  have g2 : P.getD (e+2) .reject = .load (b.state+6) b.state :=
    br_codeAt_getD hcode (i := 2) (by simp)
  have hr1 : CodeAt P (e+3) (selectorTileDecode (e+3) (b.state+6) ++
    [.store (b.state+1) 0, .add b.state b.state (b.state+3),
     .add (b.state+1) (b.state+1) (b.state+3), .add (b.state+2) (b.state+2) (b.state+3),
     .bltz (b.state+4) e]) := hcode.right.cast_pos (by simp)
  have cD : CodeAt P (e+3) (selectorTileDecode (e+3) (b.state+6)) := hr1.left
  have cT : CodeAt P (e+47) [.store (b.state+1) 0, .add b.state b.state (b.state+3),
     .add (b.state+1) (b.state+1) (b.state+3), .add (b.state+2) (b.state+2) (b.state+3),
     .bltz (b.state+4) e] := hr1.right.cast_pos (by simp [selectorTileDecode_length])
  have c3 : CodeAt P e [.bltz (b.state+2) (e+2), .bltz (b.state+4) (e+52), .load (b.state+6) b.state] :=
    hcode.left
  have cLd : CodeAt P (e+2) [.load (b.state+6) b.state] := by
    simpa using codeAt_slice c3 2 1 (by simp)
  -- first two steps
  have s0 : step P ⟨e,m⟩ = .inl ⟨e+2,m⟩ := by rw [br_step_bltz' g0, if_pos hcount]
  have ldB0 : OracleWordLoadsIn P (h2Low ∪ h2BatchRegion b) 1 ⟨e,m⟩ :=
    OracleWordLoadsIn.one (fun i j h => by simp only [g0] at h; cases h)
  -- the load
  set m' : ℤ → BitVec w := Function.update m (b.state+6) (m (b.requests+j)) with hm'
  have stLd : Steps P 1 ⟨e+2,m⟩ ⟨e+2+1,m'⟩ := by
    have := steps_straight (P := P) [.load (b.state+6) b.state] (e+2) m cLd (by simp [Straight])
    simp only [effects, effect, List.foldl_cons, List.foldl_nil] at this
    rw [hreq] at this
    exact this
  have ldLd : OracleWordLoadsIn P (h2Low ∪ h2BatchRegion b) 1 ⟨e+2,m⟩ := by
    refine OracleWordLoadsIn.one (fun i j' h' => ?_)
    simp only at h'
    rw [g2] at h'
    obtain ⟨-,rfl⟩ := by simpa using h'
    rw [hreq]
    simp only [h2BatchRegion, Set.mem_union, Set.mem_Ico]
    right; left; left; left; right
    constructor <;> omega
  -- decode
  have hread (z : ℤ) (hz : z ≠ b.state+6) : m' z = m z := Function.update_of_ne hz ..
  have hdec : OracleWordLoadsIn P (h2Low ∪ h2BatchRegion b) (16*d.bits+24) ⟨e+3,m'⟩ := by
    have := decode_loadsIn d.word (P := P) (E := e+3) (b.state+6) (b.source j) d.table
      d.divisor d.bits m' cD (by omega) (by simp [hm', h.request j hj]) (b.sourceFrame j hj).1
      (b.sourceWord j hj)
      (by simpa [hm',show b.state+6+1 = b.state+7 by omega,show b.state+7 ≠ b.state+6 by omega] using
        h.division.divisor)
      (by simpa [hm',show b.state+6+2 = b.state+8 by omega,show b.state+8 ≠ b.state+6 by omega] using
        h.division.bits)
      (by simpa [hm',show b.state+6+3 = b.state+9 by omega,show b.state+9 ≠ b.state+6 by omega] using
        h.division.unit)
      (by simpa [hm',show b.state+6+4 = b.state+10 by omega,show b.state+10 ≠ b.state+6 by omega] using
        h.division.table)
      (by simpa [hm',show b.state+6+5 = b.state+11 by omega,show b.state+11 ≠ b.state+6 by omega] using
        h.division.jump)
      d.bitsFit d.tableLower d.tableUpper
    refine this.mono ?_
    intro z hz
    simp only [h2BatchRegion, Set.mem_union, Set.mem_singleton_iff, Set.mem_Ico] at hz ⊢
    rcases hz with rfl | hz
    · right; left; right; exact ⟨j, hj, rfl⟩
    · right; right; exact hz
  have hsrcNe : b.source j ≠ b.state+6 := by omega
  obtain ⟨mid,stD,hval,hframe2⟩ := steps_of_codeAt_segment (P := P) (e := e+3) (F := 16*d.bits+24)
    (m := m') (Q := fun next => (next 0).toInt = b.value j ∧
      ∀ z, (z < 0 ∨ 10 ≤ z) → (z < d.table ∨ d.table+d.bits ≤ z) → next z = m' z)
    cD (by simp [selectorTileDecode_length, selectorTileDecode]) (by
      intro before after hbl t
      rw [← hbl]
      obtain ⟨next,he,hv,hf⟩ := selectorTileDecode_continue_frame before after m' (b.state+6)
        (b.source j) d.table ((d.divisor : ℤ)*b.value j) (b.value j) d.divisor d.bits t d.word
        (by omega) (by simp [hm', h.request j hj]) (b.sourceFrame j hj).1 (b.sourceWord j hj)
        ((hread _ hsrcNe).trans (h.scaled j hj))
        (by simpa [hm',show b.state+6+1 = b.state+7 by omega,show b.state+7 ≠ b.state+6 by omega] using
          h.division.divisor)
        (by simpa [hm',show b.state+6+2 = b.state+8 by omega,show b.state+8 ≠ b.state+6 by omega] using
          h.division.bits)
        (by simpa [hm',show b.state+6+3 = b.state+9 by omega,show b.state+9 ≠ b.state+6 by omega] using
          h.division.unit)
        (by simpa [hm',show b.state+6+4 = b.state+10 by omega,show b.state+10 ≠ b.state+6 by omega] using
          h.division.table)
        (by simpa [hm',show b.state+6+5 = b.state+11 by omega,show b.state+11 ≠ b.state+6 by omega] using
          h.division.jump)
        rfl d.divisorPos (b.valueBits j hj) d.bitsFit d.tableLower d.tableUpper (b.scaledWord j hj)
        d.tableFit
      exact ⟨next,by simpa [selectorTileDecode_length] using he,hv,hf⟩)
  have hsame (z : ℤ) (hz : z < 0 ∨ d.Protected z) (hne : z ≠ b.state+6) : mid z = m z := by
    have hbound : z < 0 ∨ 10 ≤ z := hz.imp id And.left
    have htable : z < d.table ∨ d.table+d.bits ≤ z := by
      rcases hz with hneg | hp
      · exact Or.inl (by have := d.tableLower; omega)
      · exact hp.2
    exact (hframe2 z hbound htable).trans (hread z hne)
  have hregs (k : ℤ) (hk0 : 0 ≤ k) (hk5 : k ≤ 4) : mid (b.state+k) = m (b.state+k) :=
    hsame _ (Or.inr (b.stateFrame _ (by omega) (by omega))) (by omega)
  have hptr : (mid (b.state+1)).toInt = b.results+j := by
    rw [hregs 1 (by decide) (by decide), hout]
  have hu : mid (b.state+3) = 1 := by rw [hregs 3 (by decide) (by decide), h.unit]
  have hjm : (mid (b.state+4)).toInt < 0 := by
    rw [hregs 4 (by decide) (by decide)]; exact h.jump
  have hm0 : mid b.state = m b.state := by simpa using hregs 0 (by decide) (by decide)
  -- the tail
  have cT4 : CodeAt P (e+47) [.store (b.state+1) 0, .add b.state b.state (b.state+3),
     .add (b.state+1) (b.state+1) (b.state+3), .add (b.state+2) (b.state+2) (b.state+3)] :=
    cT.left (l₂ := [.bltz (b.state+4) e])
  have strT : ∀ i ∈ ([.store (b.state+1) 0, .add b.state b.state (b.state+3),
     .add (b.state+1) (b.state+1) (b.state+3), .add (b.state+2) (b.state+2) (b.state+3)] :
     List EndStatement.Instr), Straight i := by
    intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl|rfl|rfl|rfl <;> trivial
  set nxt := effects ([.store (b.state+1) 0, .add b.state b.state (b.state+3),
     .add (b.state+1) (b.state+1) (b.state+3), .add (b.state+2) (b.state+2) (b.state+3)] :
     List EndStatement.Instr) mid with hnxt
  have stT : Steps P 4 ⟨e+47,mid⟩ ⟨e+47+4,nxt⟩ := steps_straight _ (e+47) mid cT4 strT
  have ldT : OracleWordLoadsIn P (h2Low ∪ h2BatchRegion b) 4 ⟨e+47,mid⟩ :=
    loadsIn_straight_noLoad _ (e+47) mid cT4 strT (by simp)
  have gE : P.getD (e+47+4) .reject = .bltz (b.state+4) e := by
    have := br_codeAt_getD cT (i := 4) (by simp)
    simpa using this
  have n1 : (b.state+1 : ℤ) ≠ b.state := by omega
  have o0 : (b.results+j : ℤ) ≠ b.state := by omega
  have o1 : (b.results+j : ℤ) ≠ b.state+1 := by omega
  have o2 : (b.results+j : ℤ) ≠ b.state+2 := by omega
  have o3 : (b.results+j : ℤ) ≠ b.state+3 := by omega
  have o4 : (b.results+j : ℤ) ≠ b.state+4 := by omega
  have nJump : (nxt (b.state+4)).toInt < 0 := by
    simpa [hnxt, effects, effect, Function.update_apply, hptr, hu, hm0,
      show b.state+4 ≠ b.state by omega, show b.state+4 ≠ b.state+1 by omega,
      show b.state+4 ≠ b.state+2 by omega, Ne.symm o4] using hjm
  have sEnd : step P ⟨e+47+4,nxt⟩ = .inl ⟨e,nxt⟩ := by
    rw [br_step_bltz' gE, if_pos nJump]
  have ldEnd : OracleWordLoadsIn P (h2Low ∪ h2BatchRegion b) 1 ⟨e+47+4,nxt⟩ :=
    OracleWordLoadsIn.one (fun i j h => by simp only [gE] at h; cases h)
  have hval' : (nxt (b.results+j)).toInt = b.value j := by
    simpa [hnxt, effects, effect, Function.update_apply, hptr, hu, hm0, o0, o1, o2] using hval
  have hst : nxt b.state = m b.state + 1 := by
    simp [hnxt, effects, effect, Function.update_apply, hptr, hu, hm0, o0.symm, o3.symm, hout, n1,
      show b.state ≠ b.state+2 by omega]
  have h1 : nxt (b.state+1) = m (b.state+1) + 1 := by
    simp [hnxt, effects, effect, Function.update_apply, hptr, hu, hm0, o1.symm, o3.symm, hout, n1, 
      show b.state+1 ≠ b.state+2 by omega, hregs 1 (by decide) (by decide)]
  have h2' : nxt (b.state+2) = m (b.state+2) + 1 := by
    simp [hnxt, effects, effect, Function.update_apply, hptr, hu, hm0, o2.symm, o3.symm, hout,
      show b.state+2 ≠ b.state by omega, show b.state+2 ≠ b.state+1 by omega,
      hregs 2 (by decide) (by decide)]
  have hfr (z : ℤ) (hz : z < 0 ∨ d.Protected z) (h0 : z ≠ b.results+j) (h1' : z ≠ b.state)
      (h2'' : z ≠ b.state+1) (h3 : z ≠ b.state+2) (h6 : z ≠ b.state+6) : nxt z = m z := by
    simpa [hnxt, effects, effect, Function.update_apply, hptr, hu, hm0, h0, h1', h2'', h3] using
      hsame z hz h6
  have stD' : Steps P (16*d.bits+24) ⟨e+3,m'⟩ ⟨e+47,mid⟩ := by
    have h44 := selectorTileDecode_length (e+3) (b.state+6)
    rw [h44] at stD
    exact stD
  have hreg (a : ℤ) (h₀ : 3 ≤ a) (h₁₁ : a ≤ 11) (hne : a ≠ 6) :
      nxt (b.state+a) = m (b.state+a) :=
    hfr _ (Or.inr (b.stateFrame _ (by omega) (by omega))) (by omega) (by omega) (by omega) (by omega)
      (by omega)
  have hstep (z : ℤ) :
      BitVec.ofInt w z + 1 = BitVec.ofInt w (z+1) :=
    (BitVec.ofInt_add z 1).symm
  refine ⟨nxt,?_,⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,?_⟩
  · have := steps_comp (steps_one' s0) (steps_comp stLd (steps_comp stD' (steps_comp stT
      (steps_one' sEnd))))
    rwa [show 1 + (1 + (16*d.bits+24 + (4 + 1))) = 16*d.bits+31 by omega] at this
  · rw [hst,h.reqPtr,hstep]
    congr 1
    omega
  · rw [h1,h.outPtr,hstep]
    congr 1
    omega
  · rw [h2',h.counter,hstep]
    congr 1
    omega
  · rw [hreg 3 (by decide) (by decide) (by decide),h.unit]
  · rw [hreg 4 (by decide) (by decide) (by decide)]
    exact h.jump
  · exact ⟨(hreg 7 (by decide) (by decide) (by decide)).trans h.division.divisor,
      (hreg 8 (by decide) (by decide) (by decide)).trans h.division.bits,
      (hreg 9 (by decide) (by decide) (by decide)).trans h.division.unit,
      (hreg 10 (by decide) (by decide) (by decide)).trans h.division.table,
      by rw [hreg 11 (by decide) (by decide) (by decide)]; exact h.division.jump⟩
  · intro k hk
    rw [hfr _ (Or.inr (b.requestFrame k hk)) (by omega) (by omega) (by omega) (by omega) (by omega)]
    exact h.request k hk
  · intro k hk
    have hs := b.sourceOutsideState k hk
    have ht := b.sourceOutsideResults k hk
    rw [hfr _ (Or.inr (b.sourceFrame k hk)) (by omega) (by omega) (by omega) (by omega) (by omega)]
    exact h.scaled k hk
  · intro k hk
    by_cases heq : k = j
    · subst k
      exact hval'
    · rw [hfr _ (Or.inr (b.resultFrame k (by omega))) (by omega) (by omega) (by omega) (by omega)
        (by omega)]
      exact h.output k (by omega)
  · have := ldB0.trans (steps_one' s0) (ldLd.trans stLd (hdec.trans stD' (ldT.trans stT ldEnd)))
    rwa [show 1 + (1 + (16*d.bits+24 + (4 + 1))) = 16*d.bits+31 by omega] at this

theorem batch_run {w : ℕ} {d : SelectorTileBatchReadDivisor w} (b : SelectorTileBatch d)
    {P : List EndStatement.Instr} {e : ℕ}
    (hcode : CodeAt P e (selectorTileBatchRead e b.state)) :
    ∀ (r j : ℕ), j + r = b.count → ∀ m : ℤ → BitVec w, b.Ready m j →
      OracleWordLoadsIn P (h2Low ∪ h2BatchRegion b) ((16*d.bits+31)*r+2) ⟨e,m⟩ := by
  intro r
  induction r with
  | zero =>
    intro j hj m h
    have hjc : j = b.count := by omega
    subst hjc
    have g0 : P.getD e .reject = .bltz (b.state+2) (e+2) := by
      have := hcode
      rw [batchRead_explicit] at this
      exact this.head
    have g1 : P.getD (e+1) .reject = .bltz (b.state+4) (e+52) := by
      have := hcode
      rw [batchRead_explicit] at this
      exact br_codeAt_getD this (i := 1) (by simp)
    have hc : ¬ (m (b.state+2)).toInt < 0 := by
      rw [h.counter]; simp
    have s0 : step P ⟨e,m⟩ = .inl ⟨e+1,m⟩ := by rw [br_step_bltz' g0, if_neg hc]
    have s1 : step P ⟨e+1,m⟩ = .inl ⟨e+52,m⟩ := by rw [br_step_bltz' g1, if_pos h.jump]
    have l0 : OracleWordLoadsIn P (h2Low ∪ h2BatchRegion b) 1 ⟨e,m⟩ :=
      OracleWordLoadsIn.one (fun i j h => by simp only [g0] at h; cases h)
    have l1 : OracleWordLoadsIn P (h2Low ∪ h2BatchRegion b) 1 ⟨e+1,m⟩ :=
      OracleWordLoadsIn.one (fun i j h => by simp only [g1] at h; cases h)
    simpa using l0.trans (steps_one' s0) l1
  | succ r ih =>
    intro j hj m h
    obtain ⟨next,hst,hnext,hld⟩ := batch_iter b hcode m j (by omega) h
    have := hld.trans hst (ih (j+1) (by omega) next hnext)
    rwa [show 16*d.bits+31 + ((16*d.bits+31)*r+2) = (16*d.bits+31)*(r+1)+2 by ring] at this

theorem frontierH2_C2L_batchRead_done : type_of% @APSPResearch.Frontier.frontierH2_C2L_batchRead := by
  intro w d b before after m h
  have hcode : CodeAt (before ++ selectorTileBatchRead before.length b.state ++ after) before.length
      (selectorTileBatchRead before.length b.state) := ⟨after, by simp⟩
  exact batch_run b hcode b.count 0 (by omega) m h

#print axioms frontierH2_C2L_batchRead_done

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_C2L_Core` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / C2L glue: the rectangular tile core (`frontierH2_C2L_core`)

Replays `selectorRectangularTileCore_continue` on exact runs: left transform, right transform,
pointwise pass, output transform. Each segment is covered by `H2C2LTransform` or
`H2C2LPointwise`; the runs come from `SelectorTilePhase.run` and
`selectorPointwiseFromDescriptor_continue` through `steps_of_segment`.
-/

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam

/-- Exact run of one transform phase, with the postconditions used by the core. -/
private theorem phase_steps {w a b : ℕ} {c : SelectorGeneratorConfig w a b} (p : SelectorTilePhase c)
    (weight : Fin a → Fin b → ℤ) (input : ℕ → ℤ) (before : List EndStatement.Instr)
    (m : ℤ → BitVec w) (hs : p.StaticReady weight m) (hi : p.InputReady input m) :
    ∃ next, Steps (before ++ selectorTransformFromDescriptor before.length p.pointer) (p.fuel weight)
        ⟨before.length,m⟩ ⟨before.length+296,next⟩ ∧
      p.OutputReady weight input next ∧ (∀ x, p.Protected x → next x = m x) := by
  obtain ⟨next,hSteps,hQ⟩ := steps_of_segment (before := before)
    (seg := selectorTransformFromDescriptor before.length p.pointer) (F := p.fuel weight) (m := m)
    (Q := fun next => p.OutputReady weight input next ∧ (∀ x, p.Protected x → next x = m x))
    (fun after t => by
      obtain ⟨next,he,ho,hp,-,-⟩ := p.run weight input before after m t hs hi
      exact ⟨next,by simpa using he,ho,hp⟩)
  exact ⟨next,by simpa using hSteps,hQ⟩

theorem frontierH2_C2L_core_done : type_of% @APSPResearch.Frontier.frontierH2_C2L_core := by
  intro hT hP w i k j r cL cR cO pL pR pO f inputL inputR inputO before after m prodDesc
    leftOut rightOut prodOut prodLen hLeft hInputL hRightSetup hProducts hOutputSetup
  let left := fun t p => f.leftWeight t (finProdFinEquiv.symm p)
  let right := fun t p => f.rightWeight t (finProdFinEquiv.symm p)
  let output := fun p t => f.outputWeight (finProdFinEquiv.symm p) t
  have hw : 0 < w := by have := cL.wordWidth; omega
  let e := before.length
  let leftCode := selectorTransformFromDescriptor e pL.pointer
  let rightCode := selectorTransformFromDescriptor (e+296) pR.pointer
  let prodCode := selectorPointwiseFromDescriptor (e+592) prodDesc
  let outCode := selectorTransformFromDescriptor (e+610) pO.pointer
  let b₁ := before ++ leftCode
  let b₂ := b₁ ++ rightCode
  let b₃ := b₂ ++ prodCode
  let P := before ++ selectorRectangularTileCore e ⟨pL.pointer,pR.pointer,prodDesc,pO.pointer⟩ ++ after
  have hb₁ : b₁.length = e+296 := by simp [b₁,leftCode,e]
  have hb₂ : b₂.length = e+592 := by simp [b₂,hb₁,rightCode]
  have hb₃ : b₃.length = e+610 := by simp [b₃,hb₂,prodCode]
  have hP₀ : before ++ leftCode ++ (rightCode ++ prodCode ++ outCode ++ after) = P := by
    simp only [P,selectorRectangularTileCore,List.append_assoc,leftCode,rightCode,prodCode,outCode,e]
  have hP₁ : b₁ ++ selectorTransformFromDescriptor b₁.length pR.pointer ++
      (prodCode ++ outCode ++ after) = P := by
    rw [hb₁]
    simp only [P,b₁,selectorRectangularTileCore,List.append_assoc,leftCode,prodCode,
      outCode,e]
  have hP₂ : b₂ ++ selectorPointwiseFromDescriptor b₂.length prodDesc ++ (outCode ++ after) = P := by
    rw [hb₂]
    simp only [P,b₁,b₂,selectorRectangularTileCore,List.append_assoc,leftCode,rightCode,
      outCode,e]
  have hP₃ : b₃ ++ selectorTransformFromDescriptor b₃.length pO.pointer ++ after = P := by
    rw [hb₃]
    simp only [P,b₁,b₂,b₃,selectorRectangularTileCore,List.append_assoc,leftCode,rightCode,prodCode,
      e]
  -- left transform
  obtain ⟨mL,sL,hvalsL,hframeL⟩ := phase_steps pL left inputL before m hLeft hInputL
  have sL' : Steps P (pL.fuel left) ⟨e,m⟩ ⟨b₁.length,mL⟩ := by
    have := steps_append (rightCode ++ prodCode ++ outCode ++ after) sL
    rw [hP₀] at this
    rw [hb₁]
    exact this
  have cL' : OracleWordLoadsIn P (h2Low ∪ h2PhaseRegion pL) (pL.fuel left) ⟨e,m⟩ := by
    have := hT pL left inputL before (rightCode ++ prodCode ++ outCode ++ after) m hLeft hInputL
    rw [hP₀] at this
    exact this
  -- right transform
  obtain ⟨hstaticR,hinputR⟩ := hRightSetup mL hframeL
  obtain ⟨mR,sR,hvalsR,hframeR⟩ := phase_steps pR right inputR b₁ mL hstaticR hinputR
  have sR' : Steps P (pR.fuel right) ⟨b₁.length,mL⟩ ⟨b₂.length,mR⟩ := by
    have := steps_append (prodCode ++ outCode ++ after) sR
    rw [hP₁] at this
    rw [show b₂.length = b₁.length+296 by rw [hb₂,hb₁]]
    exact this
  have cR' : OracleWordLoadsIn P (h2Low ∪ h2PhaseRegion pR) (pR.fuel right) ⟨b₁.length,mL⟩ := by
    have := hT pR right inputR b₁ (prodCode ++ outCode ++ after) mL hstaticR hinputR
    rw [hP₁] at this
    exact this
  -- pointwise
  obtain ⟨hprod,hmul,hstaticO⟩ := hProducts mL mR hvalsL hframeL hvalsR hframeR
  have hlL : (8 : ℤ) ≤ leftOut := by exact_mod_cast hprod.leftLower
  have hlR : (8 : ℤ) ≤ rightOut := by exact_mod_cast hprod.rightLower
  have hlO : (8 : ℤ) ≤ prodOut := by exact_mod_cast hprod.outputLower
  have haL : (leftOut : ℤ)+prodLen ≤ prodOut ∨ (prodOut : ℤ)+prodLen ≤ leftOut :=
    hprod.leftApart.imp (by exact_mod_cast ·) (by exact_mod_cast ·)
  have haR : (rightOut : ℤ)+prodLen ≤ prodOut ∨ (prodOut : ℤ)+prodLen ≤ rightOut :=
    hprod.rightApart.imp (by exact_mod_cast ·) (by exact_mod_cast ·)
  obtain ⟨mP,sP,hvalsP,hframeP⟩ := steps_of_segment (before := b₂)
    (seg := selectorPointwiseFromDescriptor b₂.length prodDesc) (F := 10*prodLen+9) (m := mR)
    (Q := fun next => (∀ i : ℕ, i < prodLen →
        next ((prodOut : ℤ)+i) = mR ((leftOut : ℤ)+i)*mR ((rightOut : ℤ)+i)) ∧
      ∀ x : ℤ, (x < 0 ∨ 8 ≤ x) → (x < prodOut ∨ (prodOut : ℤ)+prodLen ≤ x) → next x = mR x)
    (fun after' t => by
      obtain ⟨next,he,hv,hf⟩ := selectorPointwiseFromDescriptor_continue b₂ after' mR prodDesc
        leftOut rightOut prodOut prodLen t hw hprod.descLower hprod.leftPtr hprod.rightPtr
        hprod.outputPtr hprod.count hprod.unit hprod.jump hlL hlR hlO hprod.leftWord hprod.rightWord
        hprod.outputWord haL haR
      exact ⟨next,by simpa using he,hv,hf⟩)
  have sP' : Steps P (10*prodLen+9) ⟨b₂.length,mR⟩ ⟨b₃.length,mP⟩ := by
    have := steps_append (outCode ++ after) sP
    rw [hP₂] at this
    rw [show b₃.length = b₂.length+(selectorPointwiseFromDescriptor b₂.length prodDesc).length by
      simp [hb₃,hb₂]]
    exact this
  have cP' : OracleWordLoadsIn P (h2Low ∪ h2PointwiseRegion prodDesc leftOut rightOut prodOut prodLen)
      (10*prodLen+9) ⟨b₂.length,mR⟩ := by
    have := hP b₂ (outCode ++ after) mR prodDesc leftOut rightOut prodOut prodLen hw
      (by exact_mod_cast hprod.descLower) hprod.leftPtr hprod.rightPtr hprod.outputPtr hprod.count
      hprod.unit hprod.jump hlL hlR hlO hprod.leftWord hprod.rightWord hprod.outputWord haL haR
    rw [hP₂] at this
    exact this
  -- output transform
  obtain ⟨hstaticO',hinO⟩ := hOutputSetup mR mP hstaticO
    (fun i hi => (hvalsP i hi).trans (hmul i hi)) (fun x hx => hframeP x (Or.inr hx))
  have cO' : OracleWordLoadsIn P (h2Low ∪ h2PhaseRegion pO) (pO.fuel output) ⟨b₃.length,mP⟩ := by
    have := hT pO output inputO b₃ after mP hstaticO' hinO
    rw [hP₃] at this
    exact this
  -- assemble
  let S := h2Low ∪ h2PhaseRegion pL ∪ h2PhaseRegion pR ∪ h2PhaseRegion pO ∪
    h2PointwiseRegion prodDesc leftOut rightOut prodOut prodLen
  have hAll : OracleWordLoadsIn P S
      (pL.fuel left + (pR.fuel right + ((10*prodLen+9) + pO.fuel output))) ⟨e,m⟩ :=
    (cL'.mono ?_).trans sL' ((cR'.mono ?_).trans sR' ((cP'.mono ?_).trans sP' (cO'.mono ?_)))
  · change OracleWordLoadsIn P S _ ⟨e,m⟩
    rw [show pL.fuel left + pR.fuel right + (10*prodLen+9) + pO.fuel output =
      pL.fuel left + (pR.fuel right + ((10*prodLen+9) + pO.fuel output)) by omega]
    exact hAll
  · rintro z (hz|hz)
    · exact Or.inl (Or.inl (Or.inl (Or.inl hz)))
    · exact Or.inl (Or.inl (Or.inl (Or.inr hz)))
  · rintro z (hz|hz)
    · exact Or.inl (Or.inl (Or.inl (Or.inl hz)))
    · exact Or.inl (Or.inl (Or.inr hz))
  · rintro z (hz|hz)
    · exact Or.inl (Or.inl (Or.inl (Or.inl hz)))
    · exact Or.inr hz
  · rintro z (hz|hz)
    · exact Or.inl (Or.inl (Or.inl (Or.inl hz)))
    · exact Or.inl (Or.inr hz)

#print axioms frontierH2_C2L_core_done

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_C2L_dispatch` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# C2L phase 10 (dispatch glue): `frontierH2_C2L_dispatch_done : H2C2LKernel → H2C2LDispatch`

Replays `selectorTileScheduledDispatch_fromCells` at the level of exact runs:
* prologue (5 instructions, no loads), exact via `steps_of_segment` on
  `selectorTileBatchDispatchInit_continue`;
* each row: head branch, the 22-instruction row relay (loads through the cursor, inside the
  descriptor table; `OracleWordLoadsIn.relayRegs`), the count test, the branch, then the kernel
  (`H2C2LKernel`, exact via `steps_of_segment` on `runRelayed`) or the skip, and the tail;
* the exit (two branches).
The loop invariant `H2Inv` is the `Prepared`/cursor part of the invariant of
`selectorTileScheduledDispatch_continue`.
-/

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam

def h2RelayRegs : List ℤ := [20,55,56,57,58,59,60,61,62,63,64]

def h2RelayCode : List EndStatement.Instr :=
  h2RelayRegs.flatMap fun r => [.load r 77, .add 77 77 80]

def h2Pre : List EndStatement.Instr :=
  selectorTileBatchDispatchInit h2BaseCell h2CountCell ++ [.bltz 78 7,.bltz 79 1083]

def h2RawMid : List EndStatement.Instr := [.sub 31 31 31,.sub 31 31 60,.bltz 31 33,.bltz 79 1081]

def h2Post : List EndStatement.Instr := [.add 78 78 80,.bltz 79 5]

theorem h2Raw_split :
    h2Raw = h2Pre ++ h2RelayCode ++ h2RawMid ++ selectorTileRuntimeBatchScatter 33 ++ h2Post := by
  rfl

theorem h2RelayCode_eq : selectorBatchRowRelay = h2RelayCode := rfl

theorem codeAt_middle (A l B : List EndStatement.Instr) : CodeAt (A ++ l ++ B) A.length l :=
  ⟨B,by simp⟩

theorem h2Pre_length : h2Pre.length = 7 := rfl
theorem h2RelayCode_length : h2RelayCode.length = 22 := rfl
theorem h2Mid_length : h2RawMid.length = 4 := rfl

theorem h2Raw_codeInit : CodeAt h2Raw 0 (selectorTileBatchDispatchInit h2BaseCell h2CountCell) := by
  have h := codeAt_middle [] (selectorTileBatchDispatchInit h2BaseCell h2CountCell)
    ([.bltz 78 7,.bltz 79 1083] ++ h2RelayCode ++ h2RawMid ++ selectorTileRuntimeBatchScatter 33 ++ h2Post)
  rw [h2Raw_split]; simpa only [h2Pre,List.append_assoc,List.nil_append,List.length_nil] using h

theorem h2Raw_codeHead : CodeAt h2Raw 5 [.bltz 78 7,.bltz 79 1083] := by
  have h := codeAt_middle (selectorTileBatchDispatchInit h2BaseCell h2CountCell) [.bltz 78 7,.bltz 79 1083]
    (h2RelayCode ++ h2RawMid ++ selectorTileRuntimeBatchScatter 33 ++ h2Post)
  rw [h2Raw_split]
  simpa only [h2Pre,List.append_assoc] using h.cast_pos (show _ = 5 from rfl)

theorem h2Raw_codeRelay : CodeAt h2Raw 7 h2RelayCode := by
  have h := codeAt_middle h2Pre h2RelayCode (h2RawMid ++ selectorTileRuntimeBatchScatter 33 ++ h2Post)
  rw [h2Raw_split]
  exact (by simpa only [List.append_assoc] using h : CodeAt _ _ _).cast_pos h2Pre_length

theorem h2Raw_codeMid : CodeAt h2Raw 29 h2RawMid := by
  have h := codeAt_middle (h2Pre ++ h2RelayCode) h2RawMid (selectorTileRuntimeBatchScatter 33 ++ h2Post)
  rw [h2Raw_split]
  exact (by simpa only [List.append_assoc] using h : CodeAt _ _ _).cast_pos
    (by rw [List.length_append,h2Pre_length,h2RelayCode_length])

theorem h2Raw_codePost : CodeAt h2Raw 1081 h2Post := by
  have h := codeAt_middle (h2Pre ++ h2RelayCode ++ h2RawMid ++ selectorTileRuntimeBatchScatter 33) h2Post []
  rw [h2Raw_split]
  exact (by simpa only [List.append_nil] using h : CodeAt _ _ _).cast_pos
    (by simp only [List.length_append,h2Pre_length,h2RelayCode_length,h2Mid_length,
      selectorTileRuntimeBatchScatter_length])

theorem steps_bltz_any {w : ℕ} {P rest : List EndStatement.Instr} {pc l : ℕ} {c : ℤ} (m : ℤ → BitVec w)
    (hcode : CodeAt P pc (.bltz c l :: rest)) :
    Steps P 1 ⟨pc,m⟩ ⟨if (m c).toInt < 0 then l else pc+1,m⟩ :=
  ⟨_,by unfold step; rw [hcode.head],rfl⟩

/-- An exact run with covered loads. -/
def H2Seg {w : ℕ} (P : List EndStatement.Instr) (S : Set ℤ) (n : ℕ) (c c' : Cfg w) : Prop :=
  Steps P n c c' ∧ OracleWordLoadsIn P S n c

theorem H2Seg.trans {w : ℕ} {P : List EndStatement.Instr} {S : Set ℤ} {n n' : ℕ} {c c' c'' : Cfg w}
    (h : H2Seg P S n c c') (h' : H2Seg P S n' c' c'') : H2Seg P S (n+n') c c'' :=
  ⟨h.1.trans h'.1,h.2.trans h.1 h'.2⟩

theorem H2Seg.cast {w : ℕ} {P : List EndStatement.Instr} {S : Set ℤ} {n n' : ℕ} {c c' : Cfg w}
    (h : H2Seg P S n c c') (hn : n = n') : H2Seg P S n' c c' := hn ▸ h

/-- A branch step. -/
theorem H2Seg.bltz {w : ℕ} {P rest : List EndStatement.Instr} {S : Set ℤ} {pc l : ℕ} {c : ℤ}
    (m : ℤ → BitVec w) (hcode : CodeAt P pc (.bltz c l :: rest)) :
    H2Seg P S 1 ⟨pc,m⟩ ⟨if (m c).toInt < 0 then l else pc+1,m⟩ :=
  ⟨steps_bltz_any m hcode,OracleWordLoadsIn.one fun i j h => by
    rw [hcode.head] at h; cases h⟩

/-- A straight-line block without loads. -/
theorem H2Seg.noLoads {w : ℕ} {P : List EndStatement.Instr} {S : Set ℤ} (l : List EndStatement.Instr)
    (pc : ℕ) (m : ℤ → BitVec w) (hcode : CodeAt P pc l) (hl : ∀ i ∈ l, Straight i)
    (hno : ∀ i ∈ l, ∀ a b, i ≠ .load a b) :
    H2Seg P S l.length ⟨pc,m⟩ ⟨pc+l.length,effects l m⟩ :=
  ⟨steps_straight l pc m hcode hl,OracleWordLoadsIn.straight l pc m hcode hl
    (fun _k _ i j hk => absurd rfl (hno _ (List.mem_of_getElem? hk) i j))⟩

/-! ## Pieces of one round -/

theorem h2_relaySeg {w : ℕ} (hw : 0 < w) (S : Set ℤ) (M : ℤ → BitVec w) (row : ℤ)
    (hrow : 81 ≤ row) (htop : row+11 < (2 : ℤ)^(w-1))
    (h77 : M 77 = BitVec.ofInt w row) (h80 : M 80 = 1) (hS : Set.Ico row (row+11) ⊆ S) :
    ∃ relayed, H2Seg h2Raw S 22 ⟨7,M⟩ ⟨29,relayed⟩ ∧
      relayed 77 = BitVec.ofInt w (row+11) ∧ relayed 20 = M row ∧
      (∀ k : Fin 10, relayed (55+k.val) = M (row+k.val+1)) ∧
      (∀ z : ℤ, z ≠ 77 → z ≠ 20 → (z < 55 ∨ 65 ≤ z) → relayed z = M z) := by
  obtain ⟨relayed,hSteps,h1,h2,h3,h4⟩ := steps_of_segment (before := h2Pre) (seg := h2RelayCode)
    (F := 22) (m := M) (Q := fun next => next 77 = BitVec.ofInt w (row+11) ∧ next 20 = M row ∧
      (∀ k : Fin 10, next (55+k.val) = M (row+k.val+1)) ∧
      (∀ z : ℤ, z ≠ 77 → z ≠ 20 → (z < 55 ∨ 65 ≤ z) → next z = M z)) (fun after t => by
      obtain ⟨next,he,q⟩ := selectorBatchRowRelay_continue h2Pre after M row t hw hrow htop h77 h80
      rw [h2RelayCode_eq] at he
      exact ⟨next,by rw [h2RelayCode_length]; exact he,q⟩)
  have hSteps' := steps_append (h2RawMid ++ selectorTileRuntimeBatchScatter 33 ++ h2Post) hSteps
  rw [h2Pre_length,h2RelayCode_length] at hSteps'
  have hProg : h2Pre ++ h2RelayCode ++ (h2RawMid ++ selectorTileRuntimeBatchScatter 33 ++ h2Post) = h2Raw := by
    rw [h2Raw_split]; simp only [List.append_assoc]
  rw [hProg] at hSteps'
  have hLoads := OracleWordLoadsIn.relayRegs h2RelayRegs (by decide) 7 M row h2Raw_codeRelay hw
    (by omega) (by simpa [h2RelayRegs] using htop) h77 h80
  refine ⟨relayed,⟨hSteps',?_⟩,h1,h2,h3,h4⟩
  exact (hLoads.mono (fun z hz => hS (by simpa [h2RelayRegs] using hz)) :)

theorem h2_kernelSeg {w : ℕ} (hK : H2C2LKernel) (S : Set ℤ) (J : SelectorTileScheduledJob w)
    (M ready : ℤ → BitVec w) (row : ℤ) (hP : J.Prepared M row)
    (hR : SelectorTileBatchRowReady M ready row) (hS : h2JobRegion J row ⊆ S) :
    ∃ out, H2Seg h2Raw S J.fuel ⟨33,ready⟩ ⟨1081,out⟩ ∧ SelectorTileBatchControlFrame ready out ∧
      (∀ z : ℤ, 81 ≤ z → J.b.RuntimeCallerCell J.p.start z →
        out z = M z + BitVec.ofInt w (J.contribution z)) := by
  have hb : (h2Pre ++ h2RelayCode ++ h2RawMid).length = 33 := by
    simp only [List.length_append,h2Pre_length,h2RelayCode_length,h2Mid_length]
  obtain ⟨out,hSteps,hctl,hout⟩ := steps_of_segment (before := h2Pre ++ h2RelayCode ++ h2RawMid)
    (seg := selectorTileRuntimeBatchScatter 33) (F := J.fuel) (m := ready)
    (Q := fun out => SelectorTileBatchControlFrame ready out ∧
      (∀ z : ℤ, 81 ≤ z → J.b.RuntimeCallerCell J.p.start z →
        out z = M z + BitVec.ofInt w (J.contribution z))) (fun after t => by
      obtain ⟨next,he,hc,ho,-⟩ := J.runRelayed (h2Pre ++ h2RelayCode ++ h2RawMid) after M ready row t hP hR
      rw [hb] at he
      rw [hb,selectorTileRuntimeBatchScatter_length]
      exact ⟨next,he,hc,ho⟩)
  have hSteps' := steps_append h2Post hSteps
  rw [hb,selectorTileRuntimeBatchScatter_length,← h2Raw_split] at hSteps'
  have hLoads := hK J (h2Pre ++ h2RelayCode ++ h2RawMid) h2Post M ready row hP hR
  rw [hb,← h2Raw_split] at hLoads
  exact ⟨out,⟨hSteps',hLoads.mono hS⟩,hctl,hout⟩

theorem h2_tailSeg {w : ℕ} (S : Set ℤ) (out : ℤ → BitVec w) (hjump : (out 79).toInt < 0) :
    H2Seg h2Raw S 2 ⟨1081,out⟩ ⟨5,selectorBatchAdvance out⟩ := by
  have h1 := H2Seg.noLoads (S := S) [.add 78 78 80] 1081 out
    (h2Raw_codePost.left (l₁ := [.add 78 78 80]) (l₂ := [.bltz 79 5])) (by simp [Straight])
    (by simp)
  have hAdv : effects [EndStatement.Instr.add 78 78 80] out = selectorBatchAdvance out := rfl
  rw [hAdv] at h1
  have h79 : (selectorBatchAdvance out 79).toInt < 0 := by
    rw [selectorBatchAdvance,Function.update_of_ne (by decide : (79 : ℤ) ≠ 78)]; exact hjump
  have h2 := H2Seg.bltz (S := S) (selectorBatchAdvance out)
    (h2Raw_codePost.right (l₁ := [.add 78 78 80]) (l₂ := [.bltz 79 5]))
  simp only [h79,ite_true] at h2
  exact h1.trans h2

/-! ## One round -/

/-- Loop invariant at the head (pc 5) before row `j`. -/
def H2Inv {w : ℕ} (jobs : ℕ → SelectorTileScheduledJob w) (base : ℤ) (total j : ℕ)
    (M : ℤ → BitVec w) : Prop :=
  (∀ k, j ≤ k → k < total → (jobs k).Prepared M (base+11*(k : ℤ))) ∧
    SelectorTileBatchDispatchCursor M base total j

theorem h2_inv_step {w : ℕ} {jobs : ℕ → SelectorTileScheduledJob w} {base : ℤ} {total j : ℕ}
    {M out : ℤ → BitVec w} (hInv : H2Inv jobs base total j M)
    (hkeep : ∀ k, j < k → k < total → ∀ z, (jobs k).ReadCell (base+11*(k : ℤ)) z → out z = M z)
    (h77 : out 77 = BitVec.ofInt w (base+11*(j : ℤ)+11))
    (h78 : out 78 = M 78) (h79 : out 79 = M 79) (h80 : out 80 = M 80)
    (hHigh : ∀ k, j < k → k < total → ∀ z, (jobs k).ReadCell (base+11*(k : ℤ)) z → 81 ≤ z) :
    H2Inv jobs base total (j+1) (selectorBatchAdvance out) := by
  have hc := hInv.2
  refine ⟨fun k hk hk' => (hInv.1 k (by omega) hk').transport fun z hz => ?_,⟨?_,?_,?_,?_⟩⟩
  · have := hHigh k (by omega) hk' z hz
    rw [selectorBatchAdvance,Function.update_of_ne (by omega)]
    exact hkeep k (by omega) hk' z hz
  · rw [selectorBatchAdvance,Function.update_of_ne (by decide : (77 : ℤ) ≠ 78),h77]
    congr 1
    push_cast
    ring
  · rw [selectorBatchAdvance,Function.update_self,h78,h80,hc.remaining,hc.unit,
      ← show BitVec.ofInt w 1 = 1 from rfl,← BitVec.ofInt_add]
    congr 1
    push_cast
    ring
  · rw [selectorBatchAdvance,Function.update_of_ne (by decide : (79 : ℤ) ≠ 78),h79]
    exact hc.jump
  · rw [selectorBatchAdvance,Function.update_of_ne (by decide : (80 : ℤ) ≠ 78),h80]
    exact hc.unit

theorem h2_round {w : ℕ} (hK : H2C2LKernel) (hw : 0 < w) (jobs : ℕ → SelectorTileScheduledJob w)
    (base : ℤ) (total : ℕ) (tracked : Set ℤ) (layout : SelectorTileScheduledLayout jobs base total tracked)
    (j : ℕ) (hj : j < total) (M : ℤ → BitVec w) (hInv : H2Inv jobs base total j M) :
    ∃ M', H2Seg h2Raw (h2Footprint jobs total base tracked)
        (selectorBatchDispatchCharge (jobs j).b.count (jobs j).fuel) ⟨5,M⟩ ⟨5,M'⟩ ∧
      H2Inv jobs base total (j+1) M' := by
  set S := h2Footprint jobs total base tracked with hSdef
  set row := base+11*(j : ℤ) with hrowDef
  set J := jobs j with hJ
  have hP : J.Prepared M row := hInv.1 j le_rfl hj
  have hc := hInv.2
  have hBase := layout.baseLower
  have hTop := layout.tableTop
  have hpos : (0 : ℤ) < 2^(w-1) := by positivity
  have hTotal : (total : ℤ) < 2^(w-1) := by omega
  have h78neg : (M 78).toInt < 0 := by
    rw [hc.remaining,BitVec.toInt_ofInt_eq_self hw (by omega) (by omega)]
    omega
  -- head
  have hHead := H2Seg.bltz (S := S) M h2Raw_codeHead
  simp only [h78neg,ite_true] at hHead
  -- relay
  obtain ⟨relayed,hRelay,r77,r20,rmail,rframe⟩ := h2_relaySeg hw S M row (by omega) (by omega)
    hc.cursor hc.unit (fun z hz => by
      simp only [Set.mem_Ico] at hz
      exact Or.inl (Or.inl (Or.inr ⟨by omega,by omega⟩)))
  -- test
  have hTest := H2Seg.noLoads (S := S) [.sub 31 31 31,.sub 31 31 60] 29 relayed
    (h2Raw_codeMid.left (l₁ := [.sub 31 31 31,.sub 31 31 60]) (l₂ := [.bltz 31 33,.bltz 79 1081]))
    (by simp [Straight]) (by simp)
  set ready := effects [EndStatement.Instr.sub 31 31 31,.sub 31 31 60] relayed with hready
  have hready31 : ready 31 = -relayed 60 := by
    simp [hready,effects,effect]
  have hreadyOther (z : ℤ) (hz : z ≠ 31) : ready z = relayed z := by
    simp [hready,effects,effect,hz]
  have hRR : SelectorTileBatchRowReady M ready row := by
    refine ⟨(hreadyOther 77 (by decide)).trans r77,(hreadyOther 20 (by decide)).trans r20,
      fun k => (hreadyOther _ (by omega)).trans (rmail k),fun z h77 h20 h31 hz => ?_⟩
    exact (hreadyOther z h31).trans (rframe z h77 h20 hz)
  have hctl (x : ℤ) (hl : 78 ≤ x) (hh : x ≤ 80) : ready x = M x :=
    hRR.frame x (by omega) (by omega) (by omega) (Or.inr (by omega))
  have hcount : (ready 31).toInt = -(J.b.count : ℤ) := by
    have h60 : relayed 60 = M (row+6) := by
      have := rmail ⟨5,by decide⟩
      simpa [show row+5+1 = row+6 by ring] using this
    have hle := J.batchCount_le_word
    rw [hready31,h60,selectorTileBatchRowWords_count hP.descriptor,← BitVec.ofInt_neg,
      BitVec.toInt_ofInt_eq_self hw (by omega) (by omega)]
  have hBranchCode := h2Raw_codeMid.right (l₁ := [.sub 31 31 31,.sub 31 31 60])
    (l₂ := [.bltz 31 33,.bltz 79 1081])
  have hBranch := H2Seg.bltz (S := S) ready hBranchCode
  have hj79 : (M 79).toInt < 0 := hc.jump
  -- keep facts for later rows
  have hHigh : ∀ k, j < k → k < total → ∀ z, (jobs k).ReadCell (base+11*(k : ℤ)) z → 81 ≤ z :=
    fun k _ hk' z hz => layout.futureHigh k hk' z hz
  have hPre : H2Seg h2Raw S (1+22+2) ⟨5,M⟩ ⟨31,ready⟩ := (hHead.trans hRelay).trans hTest
  by_cases hn : J.b.count = 0
  · -- empty row
    have hnot : ¬ (ready 31).toInt < 0 := by rw [hcount,hn]; simp
    simp only [hnot,ite_false] at hBranch
    have hSkip := H2Seg.bltz (S := S) ready hBranchCode.tail
    have hr79 : (ready 79).toInt < 0 := by rw [hctl 79 (by decide) (by decide)]; exact hj79
    simp only [hr79,ite_true] at hSkip
    have hTail := h2_tailSeg S ready hr79
    refine ⟨_,((((hPre.trans hBranch).trans hSkip).trans hTail).cast ?_),?_⟩
    · simp [selectorBatchDispatchCharge,hn]
    · refine h2_inv_step hInv (fun k hjk hk z hz => ?_) ((hreadyOther 77 (by decide)).trans
        (by rw [r77])) (hctl 78 (by decide) (by decide)) (hctl 79 (by decide) (by decide))
        (hctl 80 (by decide) (by decide)) hHigh
      have := hHigh k hjk hk z hz
      exact hRR.frame z (by omega) (by omega) (by omega) (Or.inr (by omega))
  · -- nonempty row
    have hneg : (ready 31).toInt < 0 := by rw [hcount]; omega
    simp only [hneg,ite_true] at hBranch
    have hJS : h2JobRegion J row ⊆ S := by
      rintro z (hz | hz)
      · exact Or.inl (Or.inl (Or.inl hz))
      · exact Or.inr ⟨j,hj,hz⟩
    obtain ⟨out,hKer,hframe,hout⟩ := h2_kernelSeg hK S J M ready row hP hRR hJS
    have ho (x : ℤ) (hl : 78 ≤ x) (hh : x ≤ 80) : out x = M x :=
      (hframe x (by omega) hh).trans (hctl x hl hh)
    have ho79 : (out 79).toInt < 0 := by rw [ho 79 (by decide) (by decide)]; exact hj79
    have hTail := h2_tailSeg S out ho79
    refine ⟨_,((((hPre.trans hBranch).trans hKer).trans hTail).cast ?_),?_⟩
    · simp [selectorBatchDispatchCharge,hn]; omega
    · refine h2_inv_step hInv (fun k hjk hk z hz => ?_)
        ((hframe 77 (by decide) (by decide)).trans ((hreadyOther 77 (by decide)).trans
          (by rw [r77])))
        (ho 78 (by decide) (by decide)) (ho 79 (by decide) (by decide))
        (ho 80 (by decide) (by decide)) hHigh
      have hzHigh := hHigh k hjk hk z hz
      obtain ⟨hcell,htarget⟩ := layout.futureProtected j k hjk hk hn z hz
      rw [hout z hzHigh hcell,J.contribution_eq_zero z htarget]
      simp

/-! ## The whole run -/

theorem h2_rounds {w : ℕ} (hK : H2C2LKernel) (hw : 0 < w) (jobs : ℕ → SelectorTileScheduledJob w)
    (base : ℤ) (total : ℕ) (tracked : Set ℤ) (layout : SelectorTileScheduledLayout jobs base total tracked) :
    ∀ r j (M : ℤ → BitVec w), j+r = total → H2Inv jobs base total j M →
      ∃ M', H2Seg h2Raw (h2Footprint jobs total base tracked)
        ((∑ k ∈ Finset.Ico j total, selectorBatchDispatchCharge (jobs k).b.count (jobs k).fuel)+2)
        ⟨5,M⟩ ⟨1083,M'⟩ := by
  intro r
  induction r with
  | zero =>
    intro j M hj hInv
    obtain rfl : j = total := by omega
    have hc := hInv.2
    have hpos : (0 : ℤ) < 2^(w-1) := by positivity
    have h78 : ¬ (M 78).toInt < 0 := by
      rw [hc.remaining,BitVec.toInt_ofInt_eq_self hw (by simp) (by simp)]
      simp
    have h1 := H2Seg.bltz (S := h2Footprint jobs j base tracked) M h2Raw_codeHead
    simp only [h78,ite_false] at h1
    have h2 := H2Seg.bltz (S := h2Footprint jobs j base tracked) M h2Raw_codeHead.tail
    simp only [hc.jump,ite_true] at h2
    exact ⟨M,(h1.trans h2).cast (by simp)⟩
  | succ r ih =>
    intro j M hj hInv
    have hlt : j < total := by omega
    obtain ⟨M',hRound,hInv'⟩ := h2_round hK hw jobs base total tracked layout j hlt M hInv
    obtain ⟨M'',hRest⟩ := ih (j+1) M' (by omega) hInv'
    refine ⟨M'',(hRound.trans hRest).cast ?_⟩
    rw [Finset.sum_eq_sum_Ico_succ_bot hlt]
    ring

/-- (C2L-dispatch) -/
theorem frontierH2_C2L_dispatch_done (hK : H2C2LKernel) : H2C2LDispatch := by
  intro w hw jobs base total tracked layout m hb hc hPrep
  set S := h2Footprint jobs total base tracked
  have hBase : h2BaseCell < 77 ∨ 80 < h2BaseCell := Or.inr (by simp [h2BaseCell])
  have hCount : h2CountCell < 77 ∨ 80 < h2CountCell := Or.inr (by simp [h2CountCell])
  obtain ⟨ready,hSteps,hcur,hframe⟩ := steps_of_segment (before := [])
    (seg := selectorTileBatchDispatchInit h2BaseCell h2CountCell) (F := 5) (m := m)
    (Q := fun next => SelectorTileBatchDispatchCursor next base total 0 ∧
      (∀ z : ℤ, z < 77 ∨ 80 < z → next z = m z)) (fun after t => by
      obtain ⟨next,he,q⟩ := selectorTileBatchDispatchInit_continue [] after m h2BaseCell h2CountCell
        base total t hw hBase hCount hb hc
      exact ⟨next,by simpa using he,q⟩)
  have hSteps' := steps_append
    ([.bltz 78 7,.bltz 79 1083] ++ h2RelayCode ++ h2RawMid ++ selectorTileRuntimeBatchScatter 33 ++ h2Post) hSteps
  have hProg : [] ++ selectorTileBatchDispatchInit h2BaseCell h2CountCell ++
      ([.bltz 78 7,.bltz 79 1083] ++ h2RelayCode ++ h2RawMid ++ selectorTileRuntimeBatchScatter 33 ++ h2Post) =
      h2Raw := by
    rw [h2Raw_split]; simp only [h2Pre,List.append_assoc,List.nil_append]
  rw [hProg] at hSteps'
  have hInitCode : selectorTileBatchDispatchInit h2BaseCell h2CountCell =
      [.one 80,.sub 79 79 79,.sub 78 79 101,.add 77 100 79,.sub 79 79 80] := rfl
  have hInitLoads := (H2Seg.noLoads (S := S) (selectorTileBatchDispatchInit h2BaseCell h2CountCell) 0 m
    h2Raw_codeInit (by rw [hInitCode]; simp [Straight]) (by rw [hInitCode]; simp)).2
  have hPro : H2Seg h2Raw S 5 ⟨0,m⟩ ⟨5,ready⟩ := ⟨by simpa using hSteps',hInitLoads⟩
  have hInv0 : H2Inv jobs base total 0 ready := by
    refine ⟨fun k _ hk => (hPrep k hk).transport fun z hz => ?_,hcur⟩
    have := layout.futureHigh k hk z hz
    exact hframe z (Or.inr (by omega))
  obtain ⟨M',hAll⟩ := h2_rounds hK hw jobs base total tracked layout total 0 ready (by omega) hInv0
  have := (hPro.trans hAll).2
  rw [Nat.Ico_zero_eq_range,show ∀ x : ℕ, 5+(x+2) = 7+x from fun x => by omega] at this
  exact this

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_C2L_Kernel` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# C2L phase 9 (kernel glue): `frontierH2_C2L_kernel_done`

Replays `SelectorTileScheduledJob.runRelayed` (→ `runBatchScatterRuntime` → `runBatchRuntime`)
on exact runs. The kernel `selectorTileRuntimeBatchScatter e` is split into
relay (26) · prepare-and-gather (31) · tile core (906) · batch read (52) · mailbox scatter (33).
The first three runs are exact through `steps_of_segment` on `relay_packed`,
`selectorTilePrepareAndGather_continue` and `selectorRectangularTileCore_layout_continue`; the run up
to the scatter is exact through `runBatchRuntime`. Each segment's loads come from the leaf/glue
coverage statements and are placed in `h2JobRegion`.
-/

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam

/-- A coverage statement plus a continuation lemma give an exact covered run of a segment. -/
theorem h2k_seg {w : ℕ} {P B seg A : List EndStatement.Instr} (hP : B ++ seg ++ A = P)
    {S : Set ℤ} {F : ℕ} {m : ℤ → BitVec w} {Q : (ℤ → BitVec w) → Prop}
    (hcont : ∀ after t, ∃ next, EndStatement.exec (B ++ seg ++ after) (t+F) B.length m =
      EndStatement.exec (B ++ seg ++ after) t (B.length+seg.length) next ∧ Q next)
    (hload : OracleWordLoadsIn (B ++ seg ++ A) S F ⟨B.length,m⟩) :
    ∃ next, H2Seg P S F ⟨B.length,m⟩ ⟨B.length+seg.length,next⟩ ∧ Q next := by
  obtain ⟨next,hs,hq⟩ := steps_of_segment hcont
  subst hP
  exact ⟨next,⟨steps_append A hs,hload⟩,hq⟩

/-! ## Regions -/

/-- The arena cells of one job (the arena clause of `h2JobRegion`). -/
def h2ArenaCells (p : SelectorTileArena) : Set ℤ := {z | (p.start : ℤ) ≤ z ∧ z ≤ p.endAddress}

private theorem h2k_pairs_lt {a b : ℕ} (i : Fin a) (j : Fin b) : i.val*b+j.val < a*b := by
  have hi : i.val+1 ≤ a := i.isLt
  have hh := Nat.mul_le_mul_right b hi
  rw [Nat.add_mul,one_mul] at hh
  have hj := j.isLt
  omega

theorem h2EvalRegion_sub {w a b : ℕ} (c : SelectorGeneratorConfig w a b)
    (fp : SelectorTransformFootprint c) (lo hi : ℤ)
    (hIn : lo ≤ fp.inputLo ∧ (fp.inputHi : ℤ) ≤ hi)
    (hCoef : lo ≤ c.coefficient ∧ c.coefficient+((a*b : ℕ) : ℤ) ≤ hi)
    (hWork : lo ≤ fp.workLo ∧ (fp.workHi : ℤ) ≤ hi)
    (hTab : lo ≤ c.power ∧ c.offset+c.depth ≤ hi)
    (hStack : lo ≤ c.stack ∧ c.records+6*(1+2*(b : ℤ))*(SelectorBuildTask.visitFuel a b c.depth) ≤ hi)
    (hZero : lo ≤ c.zero ∧ c.zero ≤ hi) (hTemp : lo ≤ c.temp ∧ c.temp ≤ hi) :
    h2EvalRegion c fp ⊆ Set.Icc lo hi := by
  intro z hz
  simp only [h2EvalRegion,Set.mem_union,Set.mem_Ico,Set.mem_ofPred_eq,Set.mem_insert_iff,
    Set.mem_singleton_iff] at hz
  rcases hz with ((((hz|⟨i,j,rfl⟩)|hz)|hz)|hz)|hz|hz
  · exact ⟨by omega,by omega⟩
  · have := h2k_pairs_lt i j
    have h' : ((i.val*b+j.val : ℕ) : ℤ) < ((a*b : ℕ) : ℤ) := by exact_mod_cast this
    push_cast at h' hCoef
    have h0 : (0 : ℤ) ≤ (i.val : ℤ)*b := by positivity
    constructor <;> omega
  · exact ⟨by omega,by omega⟩
  · exact ⟨by omega,by omega⟩
  · exact ⟨by omega,by omega⟩
  · exact ⟨by omega,by omega⟩
  · exact ⟨by omega,by omega⟩

/-- The arena's address chain, unfolded to its definition. -/
macro "h2k_arena" : tactic => `(tactic| ((try simp only [SelectorTileArena.endAddress,SelectorTileArena.records,
  SelectorTileArena.stack,SelectorTileArena.offset,SelectorTileArena.space,SelectorTileArena.power,
  SelectorTileArena.outputWork,SelectorTileArena.products,SelectorTileArena.rightWork,
  SelectorTileArena.leftWork,SelectorTileArena.rightInput,SelectorTileArena.leftInput,
  SelectorTileMetadataLayout.limit,SelectorTileArena.metadata,SelectorTileArena.outCoef,
  SelectorTileArena.rightCoef,SelectorTileArena.leftCoef,SelectorTileArena.zero,SelectorTileArena.temp,
  SelectorTileArena.reserve]) <;> omega))

private theorem h2k_traceEnd (a b n base : ℕ) :
    base+selectorTraceOffset a b n+a^n = base+selectorTraceSpace a b n := by
  cases n <;> simp [selectorTraceSpace,selectorTraceOffset,Nat.add_assoc]

theorem h2_leftPhaseRegion {w : ℕ} (p : SelectorTileArena) (h : p.Fits w) :
    h2PhaseRegion (p.leftPhase h) ⊆ h2ArenaCells p := by
  rintro z (hz|hz)
  · have hd : (p.leftPhase h).descriptor = p.metadata.start+1 := rfl
    simp only [Set.mem_Ico,hd] at hz
    have h1 : p.start ≤ p.metadata.start := by h2k_arena
    have h2 : p.metadata.start+15 ≤ p.endAddress := by h2k_arena
    exact ⟨by push_cast at hz; omega,by push_cast at hz; omega⟩
  · have e1 : (p.leftConfig h).coefficient = ((p.leftCoef : ℕ) : ℤ) := rfl
    have e2 : (p.leftConfig h).power = ((p.power : ℕ) : ℤ) := rfl
    have e3 : (p.leftConfig h).offset = ((p.offset : ℕ) : ℤ) := rfl
    have e4 : (p.leftConfig h).depth = p.depth := rfl
    have e5 : (p.leftConfig h).stack = ((p.stack : ℕ) : ℤ) := rfl
    have e6 : (p.leftConfig h).records = ((p.records : ℕ) : ℤ) := rfl
    have e7 : (p.leftConfig h).zero = ((p.start : ℕ) : ℤ) := rfl
    have e8 : (p.leftConfig h).temp = ((p.start+1 : ℕ) : ℤ) := rfl
    have f1 : (p.leftPhase h).footprint.inputLo = p.leftInput := rfl
    have f2 : (p.leftPhase h).footprint.inputHi = p.leftInput+p.leftWidth^p.depth := rfl
    have f3 : (p.leftPhase h).footprint.workLo = p.leftWork := rfl
    have f4 : (p.leftPhase h).footprint.workHi = p.leftWork+selectorTraceSpace p.rank p.leftWidth p.depth := rfl
    refine h2EvalRegion_sub _ _ p.start p.endAddress ?_ ?_ ?_ ?_ ?_ ?_ ?_ hz <;>
      (try simp only [e1,e2,e3,e4,e5,e6,e7,e8,f1,f2,f3,f4]) <;> constructor <;> norm_cast <;> h2k_arena

theorem h2_rightPhaseRegion {w : ℕ} (p : SelectorTileArena) (h : p.Fits w) :
    h2PhaseRegion (p.rightPhase h) ⊆ h2ArenaCells p := by
  rintro z (hz|hz)
  · have hd : (p.rightPhase h).descriptor = p.metadata.start+16 := rfl
    simp only [Set.mem_Ico,hd] at hz
    have h1 : p.start ≤ p.metadata.start := by h2k_arena
    have h2 : p.metadata.start+30 ≤ p.endAddress := by h2k_arena
    exact ⟨by push_cast at hz; omega,by push_cast at hz; omega⟩
  · have e1 : (p.rightConfig h).coefficient = ((p.rightCoef : ℕ) : ℤ) := rfl
    have e2 : (p.rightConfig h).power = ((p.power : ℕ) : ℤ) := rfl
    have e3 : (p.rightConfig h).offset = ((p.offset : ℕ) : ℤ) := rfl
    have e4 : (p.rightConfig h).depth = p.depth := rfl
    have e5 : (p.rightConfig h).stack = ((p.stack : ℕ) : ℤ) := rfl
    have e6 : (p.rightConfig h).records = ((p.records : ℕ) : ℤ) := rfl
    have e7 : (p.rightConfig h).zero = ((p.start : ℕ) : ℤ) := rfl
    have e8 : (p.rightConfig h).temp = ((p.start+1 : ℕ) : ℤ) := rfl
    have f1 : (p.rightPhase h).footprint.inputLo = p.rightInput := rfl
    have f2 : (p.rightPhase h).footprint.inputHi = p.rightInput+p.rightWidth^p.depth := rfl
    have f3 : (p.rightPhase h).footprint.workLo = p.rightWork := rfl
    have f4 : (p.rightPhase h).footprint.workHi = p.rightWork+selectorTraceSpace p.rank p.rightWidth p.depth := rfl
    refine h2EvalRegion_sub _ _ p.start p.endAddress ?_ ?_ ?_ ?_ ?_ ?_ ?_ hz <;>
      (try simp only [e1,e2,e3,e4,e5,e6,e7,e8,f1,f2,f3,f4]) <;> constructor <;> norm_cast <;> h2k_arena

theorem h2_outputPhaseRegion {w : ℕ} (p : SelectorTileArena) (h : p.Fits w) :
    h2PhaseRegion (p.outputPhase h) ⊆ h2ArenaCells p := by
  rintro z (hz|hz)
  · have hd : (p.outputPhase h).descriptor = p.metadata.start+37 := rfl
    simp only [Set.mem_Ico,hd] at hz
    have h1 : p.start ≤ p.metadata.start := by h2k_arena
    have h2 : p.metadata.start+51 ≤ p.endAddress := by h2k_arena
    exact ⟨by push_cast at hz; omega,by push_cast at hz; omega⟩
  · have e1 : (p.outputConfig h).coefficient = ((p.outCoef : ℕ) : ℤ) := rfl
    have e2 : (p.outputConfig h).power = ((p.power : ℕ) : ℤ) := rfl
    have e3 : (p.outputConfig h).offset = ((p.offset : ℕ) : ℤ) := rfl
    have e4 : (p.outputConfig h).depth = p.depth := rfl
    have e5 : (p.outputConfig h).stack = ((p.stack : ℕ) : ℤ) := rfl
    have e6 : (p.outputConfig h).records = ((p.records : ℕ) : ℤ) := rfl
    have e7 : (p.outputConfig h).zero = ((p.start : ℕ) : ℤ) := rfl
    have e8 : (p.outputConfig h).temp = ((p.start+1 : ℕ) : ℤ) := rfl
    have f1 : (p.outputPhase h).footprint.inputLo = p.products := rfl
    have f2 : (p.outputPhase h).footprint.inputHi = p.products+p.rank^p.depth := rfl
    have f3 : (p.outputPhase h).footprint.workLo = p.outputWork := rfl
    have f4 : (p.outputPhase h).footprint.workHi = p.outputWork+selectorTraceSpace p.outWidth p.rank p.depth := rfl
    refine h2EvalRegion_sub _ _ p.start p.endAddress ?_ ?_ ?_ ?_ ?_ ?_ ?_ hz <;>
      (try simp only [e1,e2,e3,e4,e5,e6,e7,e8,f1,f2,f3,f4]) <;> constructor <;> norm_cast <;> h2k_arena

theorem h2_pointwiseRegion {w : ℕ} (p : SelectorTileArena) (h : p.Fits w) :
    h2PointwiseRegion 49 (p.leftPhase h).outputStart (p.rightPhase h).outputStart p.products
      (p.rank^(p.leftConfig h).depth) ⊆ h2Low ∪ h2ArenaCells p := by
  have e4 : (p.leftConfig h).depth = p.depth := rfl
  have eL : (p.leftPhase h).outputStart+p.rank^p.depth = p.rightWork := by
    change p.leftWork+selectorTraceOffset p.rank p.leftWidth p.depth+p.rank^p.depth = _
    rw [h2k_traceEnd]; rfl
  have eR : (p.rightPhase h).outputStart+p.rank^p.depth = p.products := by
    change p.rightWork+selectorTraceOffset p.rank p.rightWidth p.depth+p.rank^p.depth = _
    rw [h2k_traceEnd]; rfl
  have lL : p.leftWork ≤ (p.leftPhase h).outputStart := Nat.le_add_right _ _
  have lR : p.rightWork ≤ (p.rightPhase h).outputStart := Nat.le_add_right _ _
  have c1 : p.start ≤ p.leftWork := by h2k_arena
  have c2 : p.products ≤ p.endAddress := by h2k_arena
  have c3 : p.products+p.rank^p.depth ≤ p.endAddress := by h2k_arena
  have c4 : p.rightWork ≤ p.products := by h2k_arena
  rw [e4]
  rintro z (((hz|hz)|hz)|hz) <;> simp only [Set.mem_Ico] at hz
  · exact Or.inl ⟨by omega,by omega⟩
  all_goals right; constructor <;> omega

/-! ## The tile core under a layout -/

/-- `H2C2LCore` under the hypotheses of `selectorRectangularTileCore_layout_continue` (its proof,
with the coverage statement in place of the continuation). -/
theorem h2k_coreLayout (hC : H2C2LCore) {w i k j r : ℕ}
    {cL : SelectorGeneratorConfig w r (i*k)} {cR : SelectorGeneratorConfig w r (k*j)}
    {cO : SelectorGeneratorConfig w (i*j) r}
    (pL : SelectorTilePhase cL) (pR : SelectorTilePhase cR) (pO : SelectorTilePhase cO)
    (layout : SelectorRectangularTileLayout pL pR pO)
    (f : RectangularBilinearFormula ℤ (Fin i) (Fin k) (Fin j) (Fin r))
    (inputL inputR : ℕ → ℤ)
    (before after : List EndStatement.Instr) (m : ℤ → BitVec w)
    (hLeft : pL.StaticReady (fun t p => f.leftWeight t (finProdFinEquiv.symm p)) m)
    (hInputL : pL.InputReady inputL m)
    (hRight : pR.StaticReady (fun t p => f.rightWeight t (finProdFinEquiv.symm p)) m)
    (hInputR : pR.InputReady inputR m)
    (hOutput : pO.StaticReady (fun p t => f.outputWeight (finProdFinEquiv.symm p) t) m)
    (hProductDesc : SelectorMetadataLoaded m layout.productDesc
      (selectorProductDescriptorWords pL.outputStart pR.outputStart layout.productArray (r^cL.depth))) :
    OracleWordLoadsIn
      (before ++ selectorRectangularTileCore before.length
        ⟨pL.pointer,pR.pointer,layout.productDesc,pO.pointer⟩ ++ after)
      (h2Low ∪ h2PhaseRegion pL ∪ h2PhaseRegion pR ∪ h2PhaseRegion pO ∪
        h2PointwiseRegion layout.productDesc pL.outputStart pR.outputStart layout.productArray (r^cL.depth))
      (pL.fuel (fun t p => f.leftWeight t (finProdFinEquiv.symm p)) +
        pR.fuel (fun t p => f.rightWeight t (finProdFinEquiv.symm p)) + (10*r^cL.depth+9) +
        pO.fuel (fun p t => f.outputWeight (finProdFinEquiv.symm p) t))
      ⟨before.length,m⟩ := by
  let weightL := fun t p => f.leftWeight t (finProdFinEquiv.symm p)
  let weightR := fun t p => f.rightWeight t (finProdFinEquiv.symm p)
  let inputO := selectorTileProductInput pL pR weightL weightR inputL inputR layout.sameDepth layout.productArray
  refine hC pL pR pO f inputL inputR inputO before after m
    layout.productDesc pL.outputStart pR.outputStart layout.productArray (r^cL.depth) hLeft hInputL ?_ ?_ ?_
  · intro mL frame
    have preserve (x : ℕ) (hl : layout.staticLow ≤ x) (hh : x < layout.staticHigh) : mL x = m x :=
      frame x (layout.leftProtects.protect hl hh)
    exact ⟨hRight.transportTables layout.rightStatic (frame _ layout.rightPointer) preserve,
      fun x hx => (preserve x (layout.rightInput x hx).1 (layout.rightInput x hx).2).trans (hInputR x hx)⟩
  · intro mL mR hL frameL hR frameR
    have preserve (x : ℕ) (hl : layout.staticLow ≤ x) (hh : x < layout.staticHigh) : mR x = m x :=
      (frameR x (layout.rightProtects.protect hl hh)).trans (frameL x (layout.leftProtects.protect hl hh))
    have hdesc : SelectorMetadataLoaded mR layout.productDesc
        (selectorProductDescriptorWords pL.outputStart pR.outputStart layout.productArray (r^cL.depth)) := by
      intro j
      have hj : j.val < 6 := by simpa only [selectorProductDescriptorWords_length] using j.isLt
      have hf : mR ((layout.productDesc:ℤ)+j.val) = m ((layout.productDesc:ℤ)+j.val) := by
        rw [← Nat.cast_add]
        exact (frameR _ (layout.productDescRight j.val hj)).trans
          (frameL _ (layout.productDescLeft j.val hj))
      exact hf.trans (hProductDesc j)
    refine ⟨layout.productGeometry.ready (by have h := cL.wordWidth; omega) hdesc,?_,
      hOutput.transportTables layout.outputStatic
        ((frameR _ layout.outputPointerRight).trans (frameL _ layout.outputPointerLeft)) preserve⟩
    intro i hi
    let index : Fin (r^cL.depth) := ⟨i,hi⟩
    have hLeftLane (j : Fin (r^cL.depth)) : pR.Protected (pL.outputStart+j.val) :=
      layout.leftRankProtected.protect (by omega) (by have h := j.isLt; omega)
    have he := selectorTileProductValues pL pR weightL weightR inputL inputR mL mR
      layout.sameDepth hL hR frameR hLeftLane index
    rw [show inputO (layout.productArray+i) =
      pL.valueAt weightL inputL index *
        pR.valueAt weightR inputR (Fin.cast (congrArg (fun n : ℕ => r^n) layout.sameDepth.symm) index)
      from selectorTileProductInput_at pL pR weightL weightR inputL inputR layout.sameDepth layout.productArray index]
    exact he
  · intro mR mP hstatic hproducts hframe
    have preserve (x : ℕ) (hl : layout.staticLow ≤ x) (hh : x < layout.staticHigh) : mP x = mR x := by
      have hlo := layout.leftProtects.lower
      have hp : (8:ℤ) ≤ x := by exact_mod_cast (show 8 ≤ x by omega)
      have h := layout.productApartStatic
      have hx : x < layout.productArray ∨ layout.productArray+r^cL.depth ≤ x := by omega
      exact hframe x hp (hx.imp (by exact_mod_cast ·) (by push_cast; exact_mod_cast ·))
    have hptr : mP pO.pointer = mR pO.pointer :=
      hframe _ (by have h := pO.pointerLower; omega)
        (layout.outputPointerAway.imp (by exact_mod_cast ·) (by push_cast; exact_mod_cast ·))
    refine ⟨hstatic.transportTables layout.outputStatic hptr preserve,?_⟩
    intro x hx
    change pO.footprint.inputLo ≤ x ∧ x < pO.footprint.inputHi at hx
    rw [layout.outputInputLow,layout.outputInputHigh] at hx
    let i := x-layout.productArray
    have hi : i < r^cL.depth := by dsimp [i]; omega
    have he : layout.productArray+i = x := by dsimp [i]; omega
    have he' := hproducts i hi
    rwa [← Nat.cast_add,he] at he'

/-! ## Membership in a job region -/

section JobRegion
variable {w : ℕ} (J : SelectorTileScheduledJob w) (row : ℤ)

theorem h2Job_low {z : ℤ} (h : z ∈ h2Low) : z ∈ h2JobRegion J row := Or.inl h
theorem h2Job_read {z : ℤ} (h : J.ReadCell row z) : z ∈ h2JobRegion J row := Or.inr (Or.inl h)
theorem h2Job_arena {z : ℤ} (h : z ∈ h2ArenaCells J.p) : z ∈ h2JobRegion J row :=
  Or.inr (Or.inr (Or.inl h))
theorem h2Job_batch {z : ℤ} (h1 : J.b.state ≤ z) (h2 : z < J.b.results+J.b.count) :
    z ∈ h2JobRegion J row := Or.inr (Or.inr (Or.inr (Or.inl ⟨h1,h2⟩)))
theorem h2Job_table {z : ℤ} (h1 : J.d.table ≤ z) (h2 : z < J.d.table+J.d.bits) :
    z ∈ h2JobRegion J row := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1,h2⟩))))
theorem h2Job_source {i : ℕ} (hi : i < J.b.count) : J.b.source i ∈ h2JobRegion J row :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨i,hi,Or.inl rfl⟩))))
theorem h2Job_target {i : ℕ} (hi : i < J.b.count) :
    J.scatter.base+J.request i ∈ h2JobRegion J row :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨i,hi,Or.inr rfl⟩))))

theorem h2Job_batchRegion : h2Low ∪ h2BatchRegion J.b ⊆ h2JobRegion J row := by
  have h1 := J.b.requestLower
  have h2 := J.b.resultLower
  rintro z (hz|(((((hz|hz)|hz)|⟨i,hi,rfl⟩)|hz)))
  · exact h2Job_low J row hz
  · simp only [Set.mem_Ico] at hz; exact h2Job_batch J row (by omega) (by omega)
  · simp only [Set.mem_Ico] at hz; exact h2Job_batch J row (by omega) (by omega)
  · simp only [Set.mem_Ico] at hz; exact h2Job_batch J row (by omega) (by omega)
  · exact h2Job_source J row hi
  · simp only [Set.mem_Ico] at hz; exact h2Job_table J row hz.1 hz.2

theorem h2Job_scatterRegion :
    h2Low ∪ h2ScatterRegion J.scatter.desc J.ids J.b.results J.scatter.base J.b.count J.request ⊆
      h2JobRegion J row := by
  have h1 := J.b.requestLower
  have h2 := J.b.resultLower
  have h3 := J.b.stateLower
  rintro z (hz|((((hz|hz)|hz)|⟨i,hi,rfl⟩)))
  · exact h2Job_low J row hz
  · simp only [Set.mem_Ico] at hz
    have := h2Job_read J row (SelectorTileScheduledJob.ReadCell.scatter (J := J) (row := row)
      ⟨(z-J.scatter.desc).toNat,by omega⟩)
    simpa [Int.toNat_of_nonneg (show 0 ≤ z-J.scatter.desc by omega)] using this
  · simp only [Set.mem_Ico] at hz
    have := h2Job_read J row (SelectorTileScheduledJob.ReadCell.ids (J := J) (row := row)
      (z-J.ids).toNat (by omega))
    simpa [Int.toNat_of_nonneg (show 0 ≤ z-J.ids by omega)] using this
  · simp only [Set.mem_Ico] at hz
    exact h2Job_batch J row (by omega) (by omega)
  · exact h2Job_target J row hi

theorem h2Job_gatherRegion :
    h2Low ∪ {z | ∃ j < J.b.count, z = J.ids+j ∨ z = J.offsets+J.request j} ⊆ h2JobRegion J row := by
  rintro z (hz|⟨j,hj,rfl|rfl⟩)
  · exact h2Job_low J row hz
  · exact h2Job_read J row (.ids j hj)
  · exact h2Job_read J row (.offsets j hj)

end JobRegion

/-- Copy of the private `SelectorTileBatch.Prepared.transport` (SelectorTileBatchLayout). -/
theorem h2k_preparedTransport {w : ℕ} {d : SelectorTileBatchReadDivisor w}
    (b : SelectorTileBatch d) {m next : ℤ → BitVec w} (hp : b.Prepared m)
    (hstate : ∀ k : ℕ, k < 12 → next (b.state+k) = m (b.state+k))
    (hrequests : ∀ k : ℕ, k < b.count → next (b.requests+k) = m (b.requests+k))
    (hscaled : ∀ k : ℕ, k < b.count → next (b.source k) =
      BitVec.ofInt w ((d.divisor : ℤ)*b.value k)) :
    b.Ready next 0 := by
  have hcell (k : ℤ) (hk : 0 ≤ k) (hlt : k < 12) : next (b.state+k) = m (b.state+k) := by
    have hk' : k.toNat < 12 := by omega
    simpa only [Int.toNat_of_nonneg hk] using hstate k.toNat hk'
  refine ⟨?_,?_,?_,?_,?_,?_,?_,hscaled,by omega⟩
  · simpa using (hcell 0 (by decide) (by decide)).trans (by simpa using hp.reqPtr)
  · simpa using (hcell 1 (by decide) (by decide)).trans hp.outPtr
  · simpa using (hcell 2 (by decide) (by decide)).trans hp.counter
  · exact (hcell 3 (by decide) (by decide)).trans hp.unit
  · rw [hcell 4 (by decide) (by decide)]
    exact hp.jump
  · exact ⟨(hcell 7 (by decide) (by decide)).trans hp.division.divisor,
      (hcell 8 (by decide) (by decide)).trans hp.division.bits,
      (hcell 9 (by decide) (by decide)).trans hp.division.unit,
      (hcell 10 (by decide) (by decide)).trans hp.division.table,
      by rw [hcell 11 (by decide) (by decide)]; exact hp.division.jump⟩
  · intro j hj
    exact (hrequests j hj).trans (hp.request j hj)

/-! ## The kernel -/

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
/-- (C2L-kernel) -/
theorem frontierH2_C2L_kernel_done (hR : H2C2LRelay) (hG : H2C2LGather) (hC : H2C2LCore)
    (hB : H2C2LBatchRead) (hS : H2C2LScatter) : H2C2LKernel := by
  intro w J before after m ready row hp hr
  have relayHigh (x : ℤ) (hx : 81 ≤ x) : ready x = m x :=
    hr.frame x (by omega) (by omega) (by omega) (Or.inr (by omega))
  -- the preamble of `runRelayed`
  obtain ⟨hmeta,mail,hptr⟩ := hr.unpack hp.descriptor
  have hpstart := J.arenaLower
  have hw3 := J.h.width
  have hw : 0 < w := by omega
  have htop := J.h.top
  have hstartEnd := J.p.start_le_endAddress
  have hleft : (81 : ℤ) ≤ J.p.leftCoef := by
    change (81 : ℤ) ≤ (J.p.start+2 : ℕ)
    omega
  have hright : (81 : ℤ) ≤ J.p.rightCoef := by
    have h : J.p.leftCoef ≤ J.p.rightCoef := Nat.le_add_right _ _
    omega
  have hout : (81 : ℤ) ≤ J.p.outCoef := by
    have h : J.p.rightCoef ≤ J.p.outCoef := Nat.le_add_right _ _
    omega
  have hmetadata : (81 : ℤ) ≤ J.p.metadata.start := by
    have h : J.p.outCoef ≤ J.p.metadata.start := Nat.le_add_right _ _
    omega
  have hrelayedMeta : SelectorMetadataLoaded ready J.p.metadata.start (J.p.packedMetadata J.h) :=
    fun i => (relayHigh _ (by omega)).trans (hp.metadata i)
  have hinputL (x : ℕ) (hx : (J.p.leftPhase J.h).footprint.readable x) :
      ready x = BitVec.ofInt w (J.inputL x) := by
    have hl : (81 : ℤ) ≤ J.p.leftInput := by
      have h : J.p.metadata.start ≤ J.p.leftInput := by
        simp [SelectorTileArena.leftInput,SelectorTileMetadataLayout.limit]
      omega
    have hx' : J.p.leftInput ≤ x := hx.1
    exact (relayHigh _ (by omega)).trans (hp.inputL x hx)
  have hinputR (x : ℕ) (hx : (J.p.rightPhase J.h).footprint.readable x) :
      ready x = BitVec.ofInt w (J.inputR x) := by
    have h : J.p.metadata.start ≤ J.p.leftInput := by
      simp [SelectorTileArena.leftInput,SelectorTileMetadataLayout.limit]
    have h' : J.p.leftInput ≤ J.p.rightInput := Nat.le_add_right _ _
    have hx' : J.p.rightInput ≤ x := hx.1
    exact (relayHigh _ (by omega)).trans (hp.inputR x hx)
  have hid := J.idsLower
  have hdesc := J.scatterLower
  have hs : J.scatter.Loaded ready :=
    ⟨hptr,(relayHigh _ hdesc).trans hp.scatterIds,
      (relayHigh _ (by omega)).trans hp.scatterResults,
      (relayHigh _ (by omega)).trans hp.scatterBase,
      (relayHigh _ (by omega)).trans hp.scatterCount,
      (relayHigh _ (by omega)).trans hp.scatterJump,
      (relayHigh _ (by omega)).trans hp.scatterUnit⟩
  have hCoef (x a b c : ℕ) (hx : (81 : ℤ) ≤ x) :
      (81 : ℤ) ≤ (x : ℤ)+a*b+c := by
    have h₀ : (0 : ℤ) ≤ (a : ℤ)*b := by positivity
    omega
  have hcoefL := fun i j => (relayHigh _ (hCoef _ _ _ _ hleft)).trans (hp.coefL i j)
  have hcoefR := fun i j => (relayHigh _ (hCoef _ _ _ _ hright)).trans (hp.coefR i j)
  have hcoefO := fun i j => (relayHigh _ (hCoef _ _ _ _ hout)).trans (hp.coefO i j)
  have hrowR (j : ℕ) (hj : j < J.b.count) : ready (J.ids+j) = BitVec.ofInt w (J.request j) :=
    (relayHigh _ (by omega)).trans (hp.ids j hj)
  have hoffR (j : ℕ) (hj : j < J.b.count) :
      ready (J.offsets+J.request j) = BitVec.ofInt w (J.offset j) :=
    (relayHigh _ (J.offsetsAddr j hj).1).trans (hp.offsets j hj)
  have hstate := J.state
  have hReqLow := J.b.requestLower
  have hResLow := J.b.resultLower
  have hReqEnd := J.reqEnd
  have hStart : 55 ≤ J.p.start := by omega
  -- the program
  set S := h2JobRegion J row with hSdef
  set e := before.length with he
  let c1 := selectorTileDispatchRelay
  let c2 := selectorTilePrepareAndGather (e+26)
  let c3 := selectorRectangularTileCore (e+57) selectorRuntimeTileDispatch
  let c4 := selectorTileBatchRead (e+963) 65
  let c5 := selectorMailboxScatter (e+1015)
  set P := before ++ selectorTileRuntimeBatchScatter e ++ after with hPdef
  have hK : selectorTileRuntimeBatchScatter e = c1 ++ c2 ++ c3 ++ c4 ++ c5 := by
    simp only [selectorTileRuntimeBatchScatter,selectorTileRuntimeBatch,selectorRectangularTileBatchRead,
      List.flatten_cons,List.flatten_nil,List.append_nil,List.append_assoc,c1,c2,c3,c4,c5]
  have hB2 : (before ++ c1).length = e+26 := by simp [c1,e]
  have hB3 : (before ++ c1 ++ c2).length = e+57 := by rw [List.length_append,hB2]; simp [c2]
  have hB4 : (before ++ c1 ++ c2 ++ c3).length = e+963 := by rw [List.length_append,hB3]; simp [c3]
  have hB5 : (before ++ c1 ++ c2 ++ c3 ++ c4).length = e+1015 := by
    rw [List.length_append,hB4]; simp [c4]
  have hc1len : c1.length = 26 := by simp [c1]
  -- segment 1: the metadata relay
  have hq36 : (J.p.metadata.start : ℤ)+36 < 2^(w-1) := by
    have : J.p.metadata.start+36 ≤ J.p.endAddress := by h2k_arena
    omega
  have hS1 : h2Low ∪ Set.Icc (J.p.metadata.start : ℤ) (J.p.metadata.start+36) ⊆ S := by
    have h1 : J.p.start ≤ J.p.metadata.start := by h2k_arena
    have h2 : J.p.metadata.start+36 ≤ J.p.endAddress := by h2k_arena
    rintro z (hz|hz)
    · exact h2Job_low J row hz
    · exact h2Job_arena J row ⟨by have := hz.1; omega,by have := hz.2; omega⟩
  obtain ⟨mid,H1,hL1,hR1,hO1,hProd1,hfR,-⟩ := h2k_seg (P := P) (B := before) (seg := c1)
    (A := c2 ++ c3 ++ c4 ++ c5 ++ after) (S := S) (F := 26) (m := ready)
    (by rw [hPdef,hK]; simp only [List.append_assoc])
    (fun after' t => by
      obtain ⟨next,hex,q⟩ := J.p.relay_packed J.h before after' ready t hStart hmeta hrelayedMeta
      refine ⟨next,?_,q⟩
      rw [hc1len]; exact hex)
    ((hR before _ ready J.p.metadata.start hw (by omega) hq36 hmeta).mono hS1)
  rw [hc1len] at H1
  -- segment 2: batch setup and gather
  have mailMid : SelectorTileBatchMailbox J.b J.ids J.offsets J.tile mid :=
    ⟨(hfR 55 (by decide)).trans mail.ids,(hfR 56 (by decide)).trans mail.offsets,
      (hfR 57 (by decide)).trans mail.tile,(hfR 58 (by decide)).trans mail.requests,
      (hfR 59 (by decide)).trans mail.results,(hfR 60 (by decide)).trans mail.count,
      (hfR 61 (by decide)).trans mail.divisor,(hfR 62 (by decide)).trans mail.bits,
      (hfR 63 (by decide)).trans mail.table⟩
  have hrowM (j : ℕ) (hj : j < J.b.count) : mid (J.ids+j) = BitVec.ofInt w (J.request j) :=
    (hfR _ (by omega)).trans (hrowR j hj)
  have hoffM (j : ℕ) (hj : j < J.b.count) :
      mid (J.offsets+J.request j) = BitVec.ofInt w (J.offset j) :=
    (hfR _ (by have := (J.offsetsAddr j hj).1; omega)).trans (hoffR j hj)
  have hoffA (j : ℕ) (hj : j < J.b.count) : 20 ≤ J.offsets+J.request j ∧
      J.offsets+J.request j < (2 : ℤ)^(w-1) ∧
      (J.offsets+J.request j < J.b.requests ∨ J.b.requests+J.b.count ≤ J.offsets+J.request j) :=
    ⟨by have h := (J.offsetsAddr j hj).1; omega,(J.offsetsAddr j hj).2⟩
  have hrowA (j : ℕ) (_ : j < J.b.count) : J.ids+j < 65 ∨ (77 : ℤ) ≤ J.ids+j := Or.inr (by omega)
  have hoffApart (j : ℕ) (hj : j < J.b.count) :
      J.offsets+J.request j < 65 ∨ (77 : ℤ) ≤ J.offsets+J.request j :=
    Or.inr (by have h := (J.offsetsAddr j hj).1; omega)
  obtain ⟨gathered,H2,hPrepared,hfG,-⟩ := h2k_seg (P := P) (B := before ++ c1)
    (seg := selectorTilePrepareAndGather (before ++ c1).length) (A := c3 ++ c4 ++ c5 ++ after)
    (S := S) (F := (10*J.b.count+2)+20) (m := mid)
    (by rw [hB2,hPdef,hK]; simp only [List.append_assoc,c2])
    (fun after' t => by
      obtain ⟨next,hex,q⟩ := selectorTilePrepareAndGather_continue J.b (before ++ c1) after' mid t
        J.ids J.offsets J.tile J.request J.offset J.state mailMid (by omega) J.idsEnd J.idsApart
        hrowM hoffM hoffA hrowA hoffApart J.gatherSource
      refine ⟨next,?_,q⟩
      rw [selectorTilePrepareAndGather_length,← Nat.add_assoc]; exact hex)
    ((hG J.b (before ++ c1) _ mid J.ids J.offsets J.tile J.request J.offset J.state mailMid
      (by omega) J.idsEnd J.idsApart hrowM hoffM hoffA hrowA hoffApart J.gatherSource).mono
      (h2Job_gatherRegion J row))
  rw [hB2,selectorTilePrepareAndGather_length] at H2
  -- segment 3: the tile core
  have hCtl (x : ℤ) (hx : 46 ≤ x) (hx' : x < 55) : gathered x = mid x :=
    hfG x (by omega) (Or.inl (by omega)) (Or.inl (by omega))
  have hgL := (hCtl 46 (by decide) (by decide)).trans hL1
  have hgR := (hCtl 47 (by decide) (by decide)).trans hR1
  have hgO := (hCtl 48 (by decide) (by decide)).trans hO1
  have hgProd : SelectorMetadataLoaded gathered 49
      (selectorProductDescriptorWords (J.p.leftPhase J.h).outputStart
        (J.p.rightPhase J.h).outputStart J.p.products (J.p.rank^J.p.depth)) := by
    intro i
    have hi : (i.val:ℤ) < 6 := by
      have h : i.val < 6 := by simpa only [selectorProductDescriptorWords_length] using i.isLt
      exact_mod_cast h
    exact (hCtl _ (by omega) (by omega)).trans (hProd1 i)
  have hFrame (z : ℤ) (hz : (J.p.start:ℤ) ≤ z) : gathered z = ready z :=
    (hfG z (by omega) (Or.inr (by omega)) (Or.inr (by omega))).trans (hfR z (by omega))
  obtain ⟨hLs,hRs,hOs,_,hInL,hInR⟩ := J.p.launchInputs_transport J.h _ _ _ J.inputL J.inputR
    hrelayedMeta hcoefL hcoefR hcoefO hinputL hinputR hFrame
  let pL' := (J.p.leftPhase J.h).withPointer 46 (by decide)
  let pR' := (J.p.rightPhase J.h).withPointer 47 (by decide)
  let pO' := (J.p.outputPhase J.h).withPointer 48 (by decide)
  let lay := J.p.fixedDispatchLayout J.h hStart
  have hL' : pL'.StaticReady _ gathered := hLs.withPointer 46 (by decide) hgL
  have hR' : pR'.StaticReady _ gathered := hRs.withPointer 47 (by decide) hgR
  have hO' : pO'.StaticReady _ gathered := hOs.withPointer 48 (by decide) hgO
  have hS3 : h2Low ∪ h2PhaseRegion pL' ∪ h2PhaseRegion pR' ∪ h2PhaseRegion pO' ∪
      h2PointwiseRegion lay.productDesc pL'.outputStart pR'.outputStart lay.productArray
        (J.p.rank^(J.p.leftConfig J.h).depth) ⊆ S := by
    rintro z ((((hz|hz)|hz)|hz)|hz)
    · exact h2Job_low J row hz
    · exact h2Job_arena J row (h2_leftPhaseRegion J.p J.h hz)
    · exact h2Job_arena J row (h2_rightPhaseRegion J.p J.h hz)
    · exact h2Job_arena J row (h2_outputPhaseRegion J.p J.h hz)
    · rcases h2_pointwiseRegion J.p J.h hz with hz|hz
      · exact h2Job_low J row hz
      · exact h2Job_arena J row hz
  obtain ⟨out,H3,hOutReady,hframeCore,-,-⟩ := h2k_seg (P := P) (B := before ++ c1 ++ c2)
    (seg := selectorRectangularTileCore (before ++ c1 ++ c2).length
      ⟨pL'.pointer,pR'.pointer,lay.productDesc,pO'.pointer⟩) (A := c4 ++ c5 ++ after)
    (S := S) (m := gathered)
    (by rw [hB3,hPdef,hK]; simp only [List.append_assoc]; rfl)
    (fun after' t => by
      obtain ⟨next,hex,q⟩ := selectorRectangularTileCore_layout_continue pL' pR' pO' lay J.F.formula
        J.inputL J.inputR (before ++ c1 ++ c2) after' gathered t hL' hInL hR' hInR hO' hgProd
      refine ⟨next,?_,q⟩
      rw [selectorRectangularTileCore_length]; exact hex)
    ((h2k_coreLayout hC pL' pR' pO' lay J.F.formula J.inputL J.inputR (before ++ c1 ++ c2) _ gathered
      hL' hInL hR' hInR hO' hgProd).mono hS3)
  rw [hB3,selectorRectangularTileCore_length] at H3
  -- segment 4: the batch reader (its start state)
  obtain ⟨hpL,hpR,hpO,hpProd⟩ := J.p.protects_prefix J.h (lo := 46) le_rfl
  have hPres (x : ℤ) (hlo : 46 ≤ x) (hhi : x < J.p.start) : out x = gathered x := by
    have hx0 : 0 ≤ x := by omega
    have hx : ((x.toNat : ℕ) : ℤ) = x := Int.toNat_of_nonneg hx0
    have hl : 46 ≤ x.toNat := by omega
    have hh : x.toNat < J.p.start := by omega
    have := hframeCore x.toNat (hpL.protect hl hh) (hpR.protect hl hh) (hpO.protect hl hh)
      (Or.inl (by change x.toNat < J.p.products; omega))
    rwa [hx] at this
  have hReady : J.b.Ready out 0 := h2k_preparedTransport J.b hPrepared
    (fun k hk => hPres _ (by omega) (by omega)) (fun k hk => hPres _ (by omega) (by omega))
    (fun a ha => by
      rw [J.source a ha,J.scale,J.value a ha]
      exact J.F.tileOutput_exact _ pO' _ out J.A J.B hOutReady
        (J.p.productInput_aligned J.h J.F J.inputL J.inputR J.A J.B J.packL J.packR) (J.rows a) (J.cols a))
  have L4 := (hB J.b (before ++ c1 ++ c2 ++ c3) (c5 ++ after) out hReady).mono (h2Job_batchRegion J row)
  rw [hB4,hstate] at L4
  have hP4 : before ++ c1 ++ c2 ++ c3 ++ selectorTileBatchRead (e+963) 65 ++ (c5 ++ after) = P := by
    rw [hPdef,hK]; simp only [List.append_assoc,c4]
  rw [hP4] at L4
  -- segments 1–4 as one exact run (`runBatchRuntime`)
  let F4 := 26+((10*J.b.count+2)+20)+J.p.runtimeCoreFuel J.h J.F+((16*J.d.bits+31)*J.b.count+2)
  obtain ⟨nx,hRun,hvals,hkeep⟩ := steps_of_segment (before := before) (seg := selectorTileRuntimeBatch e)
    (F := F4) (m := ready)
    (Q := fun next => (∀ a : ℕ, a < J.b.count → (next (J.b.results+a)).toInt = (J.A*J.B) (J.rows a) (J.cols a)) ∧
      (∀ z : ℤ, 55 ≤ z → z < J.p.start → J.d.Protected z → (z < 65 ∨ 77 ≤ z) →
        (z < J.b.requests ∨ J.b.requests+J.b.count ≤ z) →
        (z < J.b.results ∨ J.b.results+J.b.count ≤ z) → next z = ready z))
    (fun after' t => by
      obtain ⟨next,hex,hv,hf,-,-,-⟩ := J.p.runBatchRuntime J.h J.F J.b J.inputL J.inputR
        J.A J.B J.rows J.cols before after' ready t J.ids J.offsets J.tile J.request J.offset
        hrelayedMeta hmeta hcoefL hcoefR hcoefO hinputL hinputR J.state J.reqEnd mail (by omega)
        J.idsEnd J.idsApart hrowR hoffR
        (fun j hj => ⟨by have h := (J.offsetsAddr j hj).1; omega,(J.offsetsAddr j hj).2⟩)
        (fun j hj => Or.inr (by omega))
        (fun j hj => Or.inr (by have h := (J.offsetsAddr j hj).1; omega))
        J.gatherSource J.scale J.source J.value J.packL J.packR
      refine ⟨next,?_,hv,hf⟩
      rw [selectorTileRuntimeBatch_length,show t+F4 = t+((16*J.d.bits+31)*J.b.count+2+
        J.p.runtimeCoreFuel J.h J.F)+((10*J.b.count+2)+20)+26 by simp only [F4]; ring]
      exact hex)
  have hP5 : before ++ selectorTileRuntimeBatch e ++ (c5 ++ after) = P := by
    rw [hPdef]; simp only [selectorTileRuntimeBatchScatter,List.append_assoc,c5]
  have hRunP := steps_append (c5 ++ after) hRun
  rw [hP5,selectorTileRuntimeBatch_length] at hRunP
  -- segment 5: the mailbox scatter
  have keep (z : ℤ) (hz : J.b.RuntimeCallerCell J.p.start z) : nx z = ready z :=
    hkeep z hz.1 hz.2.1 hz.2.2.1 hz.2.2.2.1 hz.2.2.2.2.1 hz.2.2.2.2.2
  have lower (z : ℤ) (hz : J.b.RuntimeCallerCell J.p.start z) : 46 ≤ z := by
    have hl := hz.1
    omega
  have upper (z : ℤ) (hz : J.b.RuntimeCallerCell J.p.start z) : z < 2^(w-1) := by
    have hh := hz.2.1
    omega
  have hDescEnd : J.scatter.desc+6 < (2 : ℤ)^(w-1) := by
    have hlast := (J.scatter.descriptor 5 (by decide)).2.1
    norm_num at hlast
    omega
  have L5 := (hS (before ++ selectorTileRuntimeBatch e) after J.b.count nx J.scatter.desc J.ids
    J.b.results J.scatter.base J.request (fun j => (J.A*J.B) (J.rows j) (J.cols j)) hw
    J.batchCount_le_word (by omega) (by omega) J.idsEnd J.b.addressUpper
    (fun j hj => (keep _ (J.scatter.idsProtected j hj)).trans (hrowR j hj))
    (fun j hj => by rw [← hvals j hj,BitVec.ofInt_toInt])
    (fun j hj => ⟨lower _ (J.scatter.targetProtected j hj),upper _ (J.scatter.targetProtected j hj)⟩)
    (fun j hj => ⟨J.scatter.apartIds j hj,(J.scatter.targetProtected j hj).2.2.2.2.2⟩)
    (by omega) hDescEnd (upper _ J.scatter.mailbox) ((keep _ J.scatter.mailbox).trans hs.mailbox)
    ((show nx J.scatter.desc = ready J.scatter.desc by
      simpa using keep _ (J.scatter.descriptor 0 (by decide))).trans hs.ids)
    ((keep _ (J.scatter.descriptor 1 (by decide))).trans hs.results)
    ((keep _ (J.scatter.descriptor 2 (by decide))).trans hs.base)
    ((keep _ (J.scatter.descriptor 3 (by decide))).trans hs.count)
    ((keep _ (J.scatter.descriptor 4 (by decide))).trans hs.jump)
    ((keep _ (J.scatter.descriptor 5 (by decide))).trans hs.unit)).mono (h2Job_scatterRegion J row)
  have hlen5 : (before ++ selectorTileRuntimeBatch e).length = e+1015 := by
    simp [selectorTileRuntimeBatch_length,e]
  rw [hlen5] at L5
  have hP5' : before ++ selectorTileRuntimeBatch e ++ selectorMailboxScatter (e+1015) ++ after = P := by
    rw [hPdef]; simp only [selectorTileRuntimeBatchScatter,List.append_assoc]
  rw [hP5'] at L5
  -- composition
  have H3' := H3.cast (show _ = J.p.runtimeCoreFuel J.h J.F from rfl)
  have H123 := (H1.trans H2).trans H3'
  have L1234 := H123.2.trans H123.1 L4
  have hAll := L1234.trans hRunP L5
  have hfuel : 26+((10*J.b.count+2)+20)+J.p.runtimeCoreFuel J.h J.F+((16*J.d.bits+31)*J.b.count+2)+
      (11*J.b.count+23) = J.fuel := by
    simp only [SelectorTileScheduledJob.fuel]; ring
  rw [hfuel] at hAll
  exact hAll

end Frontier
end APSPResearch
end

/-! ### merged from `FrontierH2_C2L_EvalTools` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# Generic lifting for the C2L evaluator phase

* `RunLoads.ofSegment`: an existing continuation lemma for a code segment `X` (stated for every
  `before` of the right length and every `after`) gives an exact run of `X` *inside any program
  that holds `X` at that position*. The run never leaves `X`, so if `X` has no `load` its loads
  are covered by every region. The proof runs the lemma with `before` made of `reject`s: a run
  can then never be at a position before `X`.
* `RunLoads.bltz_taken`, `RunLoads.bltz_next`: one branch.
* `RunLoads.regOps`: straight register operations (`SelectorRegisterOp`), with their loads.
-/

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam

/-! ## Reading code -/

theorem codeAt_getD {P X : List EndStatement.Instr} {e pc : ℕ} (h : CodeAt P e X)
    (h₁ : e ≤ pc) (h₂ : pc < e+X.length) :
    P.getD pc .reject = X.getD (pc-e) .reject := by
  obtain ⟨R,hR⟩ := h
  have hx : (P.drop e)[pc-e]? = X[pc-e]? := by
    rw [← hR,List.getElem?_append_left (by omega)]
  rw [List.getElem?_drop,show e+(pc-e) = pc by omega] at hx
  simp only [List.getD_eq_getElem?_getD,hx]

theorem codeAt_sub {P A X B : List EndStatement.Instr} {pc : ℕ} (h : CodeAt P pc (A ++ X ++ B)) :
    CodeAt P (pc+A.length) X :=
  (CodeAt.right (l₁ := A) (l₂ := X ++ B) (by simpa [List.append_assoc] using h)).left

theorem codeAt_of_eq {P before X after : List EndStatement.Instr} {e : ℕ}
    (hP : before ++ X ++ after = P) (he : before.length = e) : CodeAt P e X := by
  subst hP he
  exact codeAt_mid before X after

private theorem rejects_getD_lt (e pc : ℕ) (X : List EndStatement.Instr) (h : pc < e) :
    (List.replicate e EndStatement.Instr.reject ++ X).getD pc .reject = .reject := by
  have hl : pc < (List.replicate e EndStatement.Instr.reject).length := by simpa using h
  rw [List.getD_eq_getElem?_getD,List.getElem?_append_left hl]
  simp [h]

private theorem rejects_getD_ge (e pc : ℕ) (X : List EndStatement.Instr) (h : e ≤ pc) :
    (List.replicate e EndStatement.Instr.reject ++ X).getD pc .reject = X.getD (pc-e) .reject := by
  have hl : (List.replicate e EndStatement.Instr.reject).length ≤ pc := by simpa using h
  rw [List.getD_eq_getElem?_getD,List.getElem?_append_right hl]
  simp [List.getD_eq_getElem?_getD]

/-- A step of `rejects ++ X` is at a position of `X`. -/
private theorem rejects_step_pos {w : ℕ} {e : ℕ} {X : List EndStatement.Instr} {c c₁ : Cfg w}
    (hs : step (List.replicate e EndStatement.Instr.reject ++ X) c = .inl c₁) :
    e ≤ c.pc ∧ c.pc < e+X.length := by
  constructor
  · by_contra hlt
    have h := rejects_getD_lt e c.pc X (by omega)
    rw [step_reject h] at hs
    cases hs
  · by_contra hge
    have hNone : (List.replicate e EndStatement.Instr.reject ++ X)[c.pc]? = none :=
      List.getElem?_eq_none (by simp; omega)
    have h : (List.replicate e EndStatement.Instr.reject ++ X).getD c.pc .reject = .reject := by
      simp [List.getD_eq_getElem?_getD,hNone]
    rw [step_reject h] at hs
    cases hs

private theorem rejects_step_eq {w : ℕ} {P X : List EndStatement.Instr} {e : ℕ} (hcode : CodeAt P e X)
    {c c₁ : Cfg w} (hs : step (List.replicate e EndStatement.Instr.reject ++ X) c = .inl c₁) :
    step P c = .inl c₁ := by
  obtain ⟨h₁,h₂⟩ := rejects_step_pos hs
  have hg : P.getD c.pc .reject =
      (List.replicate e EndStatement.Instr.reject ++ X).getD c.pc .reject := by
    rw [codeAt_getD hcode h₁ h₂,rejects_getD_ge e c.pc X h₁]
  unfold step at hs ⊢
  rw [hg]
  exact hs

private theorem rejects_steps {w : ℕ} {P X : List EndStatement.Instr} {e : ℕ} (hcode : CodeAt P e X)
    {n : ℕ} {c d : Cfg w} (h : Steps (List.replicate e EndStatement.Instr.reject ++ X) n c d) :
    Steps P n c d := by
  induction n generalizing c with
  | zero => exact h
  | succ n ih =>
    obtain ⟨c₁,hs,hr⟩ := h
    exact ⟨c₁,rejects_step_eq hcode hs,ih hr⟩

/-- Every configuration of a run of `rejects ++ X` that takes a further step is in `X`. -/
private theorem rejects_loads {w : ℕ} {P X : List EndStatement.Instr} {e : ℕ} (hcode : CodeAt P e X)
    (hX : ∀ i j, EndStatement.Instr.load i j ∉ X) (S : Set ℤ)
    {n : ℕ} {c d : Cfg w} (h : Steps (List.replicate e EndStatement.Instr.reject ++ X) n c d) :
    OracleWordLoadsIn P S n c := by
  intro k d' hk hd i j hij
  obtain ⟨d₁,hd₁,hRest⟩ := steps_split (k := n-k) (show Steps _ (k+(n-k)) c d by
    rw [show k+(n-k) = n by omega]; exact h)
  obtain rfl : d₁ = d' := steps_unique (rejects_steps hcode hd₁) hd
  rw [show n-k = (n-k-1)+1 by omega] at hRest
  obtain ⟨d₂,hs,-⟩ := hRest
  obtain ⟨h₁,h₂⟩ := rejects_step_pos hs
  rw [codeAt_getD hcode h₁ h₂] at hij
  have hmem : X.getD (d₁.pc-e) .reject ∈ X := by
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (by omega),Option.getD_some]
    exact List.getElem_mem _
  rw [hij] at hmem
  exact absurd hmem (hX i j)

/-- **Segment lifting.** A continuation lemma for the segment `X` at position `e` (for every
`before` of length `e` and every `after`) gives an exact run of `X` in any program holding `X`
at `e`; the lemma's postcondition holds of its final memory. -/
theorem steps_ofSegment {w : ℕ} {P X : List EndStatement.Instr} {e F : ℕ}
    {m : ℤ → BitVec w} {Q : (ℤ → BitVec w) → Prop} (hcode : CodeAt P e X)
    (h : ∀ before after : List EndStatement.Instr, before.length = e → ∀ t, ∃ next,
      EndStatement.exec (before ++ X ++ after) (t+F) e m =
        EndStatement.exec (before ++ X ++ after) t (e+X.length) next ∧ Q next) :
    ∃ next, Steps P F ⟨e,m⟩ ⟨e+X.length,next⟩ ∧ Q next ∧
      ∀ S, (∀ i j, EndStatement.Instr.load i j ∉ X) → OracleWordLoadsIn P S F ⟨e,m⟩ := by
  have hlen : (List.replicate e EndStatement.Instr.reject).length = e := by simp
  obtain ⟨next,hs,hq⟩ := steps_of_segment (before := List.replicate e EndStatement.Instr.reject)
    (seg := X) (F := F) (m := m) (Q := Q) (by
      intro after t
      rw [hlen]
      exact h _ after hlen t)
  rw [hlen] at hs
  exact ⟨next,rejects_steps hcode hs,hq,fun S hX => rejects_loads hcode hX S hs⟩

/-- Segment lifting for a segment without loads. -/
theorem RunLoads.ofSegment {w : ℕ} {P X : List EndStatement.Instr} (S : Set ℤ) {e F : ℕ}
    {m : ℤ → BitVec w} {Q : (ℤ → BitVec w) → Prop} (hcode : CodeAt P e X)
    (hX : ∀ i j, EndStatement.Instr.load i j ∉ X)
    (h : ∀ before after : List EndStatement.Instr, before.length = e → ∀ t, ∃ next,
      EndStatement.exec (before ++ X ++ after) (t+F) e m =
        EndStatement.exec (before ++ X ++ after) t (e+X.length) next ∧ Q next) :
    ∃ next, RunLoads P S F ⟨e,m⟩ ⟨e+X.length,next⟩ ∧ Q next := by
  obtain ⟨next,hs,hq,hl⟩ := steps_ofSegment hcode h
  exact ⟨next,⟨hs,hl S hX⟩,hq⟩

/-- Load-freedom of a code segment, checked by evaluation (`by rfl`, also for symbolic jump
targets). -/
def instrIsLoad : EndStatement.Instr → Bool
  | .load _ _ => true
  | _ => false

theorem noLoad_of_all {X : List EndStatement.Instr} (h : X.all (fun x => !instrIsLoad x) = true) :
    ∀ i j, EndStatement.Instr.load i j ∉ X := by
  intro i j hm
  have := List.all_eq_true.mp h _ hm
  simp [instrIsLoad] at this

/-! ## Branches -/

theorem RunLoads.bltz_taken {w : ℕ} {P : List EndStatement.Instr} (S : Set ℤ) {pc l : ℕ} {i : ℤ}
    {m : ℤ → BitVec w} (hcode : CodeAt P pc [.bltz i l]) (h : (m i).toInt < 0) :
    RunLoads P S 1 ⟨pc,m⟩ ⟨l,m⟩ := by
  refine RunLoads.single ?_ (fun a b hab => by rw [hcode.head] at hab; cases hab)
  rw [step_bltz' hcode.head]; simp [h]

theorem RunLoads.bltz_next {w : ℕ} {P : List EndStatement.Instr} (S : Set ℤ) {pc l : ℕ} {i : ℤ}
    {m : ℤ → BitVec w} (hcode : CodeAt P pc [.bltz i l]) (h : ¬(m i).toInt < 0) :
    RunLoads P S 1 ⟨pc,m⟩ ⟨pc+1,m⟩ := by
  refine RunLoads.single ?_ (fun a b hab => by rw [hcode.head] at hab; cases hab)
  rw [step_bltz' hcode.head]; simp [h]

/-! ## Register operations -/

theorem SelectorRegisterOp.straight (op : SelectorRegisterOp) : Straight op.instr := by
  cases op <;> trivial

theorem SelectorRegisterOp.effect_instr {w : ℕ} (op : SelectorRegisterOp) (m : ℤ → BitVec w) :
    effect op.instr m = op.apply m := by
  cases op <;> rfl

theorem SelectorRegisterOp.effects_map {w : ℕ} (ops : List SelectorRegisterOp) (m : ℤ → BitVec w) :
    effects (ops.map SelectorRegisterOp.instr) m = ops.foldl SelectorRegisterOp.apply m := by
  induction ops generalizing m with
  | nil => rfl
  | cons op ops ih => simp [SelectorRegisterOp.effect_instr,ih]

/-- Straight register operations, with a load table in terms of the memory reached so far. -/
theorem RunLoads.regOps {w : ℕ} {P : List EndStatement.Instr} {S : Set ℤ}
    (ops : List SelectorRegisterOp) (pc : ℕ) (m : ℤ → BitVec w)
    (hcode : CodeAt P pc (ops.map SelectorRegisterOp.instr))
    (hS : ∀ (k : ℕ) (hk : k < ops.length) (d r : ℤ), ops[k] = .load d r →
      (((ops.take k).foldl SelectorRegisterOp.apply m) r).toInt ∈ S) :
    RunLoads P S ops.length ⟨pc,m⟩ ⟨pc+ops.length,ops.foldl SelectorRegisterOp.apply m⟩ := by
  have h := runLoads_straight (S := S) (ops.map SelectorRegisterOp.instr) pc m hcode
    (by simp only [List.mem_map]; rintro _ ⟨op,-,rfl⟩; exact SelectorRegisterOp.straight op)
    (fun k hk i j hij => by
      have hk' : k < ops.length := by simpa using hk
      have hop : ops[k] = .load i j := by
        simp only [List.getElem_map] at hij
        cases hc : ops[k] <;> rw [hc] at hij <;> simp [SelectorRegisterOp.instr] at hij
        obtain ⟨rfl,rfl⟩ := hij
        rfl
      have := hS k hk' i j hop
      rwa [← List.map_take,SelectorRegisterOp.effects_map])
  simpa [SelectorRegisterOp.effects_map] using h

/-- Register operations without loads. -/
theorem RunLoads.regOps_noLoad {w : ℕ} {P : List EndStatement.Instr} (S : Set ℤ)
    (ops : List SelectorRegisterOp) (pc : ℕ) (m : ℤ → BitVec w)
    (hcode : CodeAt P pc (ops.map SelectorRegisterOp.instr))
    (hn : ∀ op ∈ ops, ∀ d r, op ≠ .load d r) :
    RunLoads P S ops.length ⟨pc,m⟩ ⟨pc+ops.length,ops.foldl SelectorRegisterOp.apply m⟩ :=
  RunLoads.regOps ops pc m hcode (fun k hk d r h =>
    absurd h (hn _ (List.getElem_mem hk) d r))

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_C2L_Eval_Driver` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# C2L-eval: the generator's handlers as exact runs with covered loads

Each lemma replays one `selectorTraversalDriver_*` continuation lemma of
`SelectorTraversalDriver.lean` on an exact run (`RunLoads`), in any program that holds the
driver at position `e`. The facts about the final memory are those of the original lemma.
Loads: the stack pops (`fetch`), the power-table read (`outputGate`) and the space/offset-table
reads (`child`, `outputLive`).
-/

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam

set_option linter.unusedSimpArgs false

/-! ## Driver layout -/

def drvPowerOps : List SelectorRegisterOp := [.add 28 42 23, .load 43 28]
def drvEnterRegs : List ℤ := [41,23,24,2,2,2,1,23,24,25,26,2]
def drvEnterOps : List SelectorRegisterOp := [.sub 23 23 1]
def drvChildRegs : List ℤ := [22,23,24,25,26,27,2,23,36,37,38,2]
def drvChildOps : List SelectorRegisterOp :=
  selectorPrepareDepth ++ selectorPrepareChild ++ [.add 27 27 1]

def drvBlocks (e : ℕ) : List (List EndStatement.Instr) :=
  [selectorTaskGuard 21 20 (e+3), [.bltz 4 (e+189)],
   selectorStackPopWords selectorStackTaskRegs.reverse, selectorStackDispatch (e+107) (e+151),
   drvPowerOps.map SelectorRegisterOp.instr, selectorTaskGuard 25 43 (e+24), [.bltz 4 e],
   selectorPrepareDepth.map SelectorRegisterOp.instr, selectorOutputHandler (e+28),
   selectorOutputAdvance (e+79), selectorStackPushWords selectorStackTaskRegs, [.bltz 4 e],
   selectorTaskGuard 23 1 (e+135), drvEnterOps.map SelectorRegisterOp.instr,
   selectorStackPushWords drvEnterRegs, [.bltz 4 e], selectorVisitLeafHandler, [.bltz 4 e],
   selectorTaskGuard 27 33 (e+154), [.bltz 4 e], drvChildOps.map SelectorRegisterOp.instr,
   selectorStackPushWords drvChildRegs, [.bltz 4 e]]

set_option maxRecDepth 100000 in
theorem drv_flatten (e : ℕ) : selectorTraversalDriver e = (drvBlocks e).flatten := rfl

theorem codeAt_flatten_get {P : List EndStatement.Instr} {e : ℕ} {L : List (List EndStatement.Instr)}
    (h : CodeAt P e L.flatten) (i : ℕ) (hi : i < L.length) :
    CodeAt P (e+(L.take i).flatten.length) L[i] := by
  have hL : L.flatten = (L.take i).flatten ++ L[i] ++ (L.drop (i+1)).flatten := by
    conv_lhs => rw [← List.take_append_drop i L]
    rw [List.flatten_append,List.drop_eq_getElem_cons hi,List.flatten_cons,List.append_assoc]
  rw [hL] at h
  exact codeAt_sub h

/-- Positions of the driver's blocks. -/
structure DrvCode (P : List EndStatement.Instr) (e : ℕ) : Prop where
  guard : CodeAt P e (selectorTaskGuard 21 20 (e+3))
  exit : CodeAt P (e+2) [.bltz 4 (e+189)]
  pop : CodeAt P (e+3) (selectorStackPopWords selectorStackTaskRegs.reverse)
  dispatch : CodeAt P (e+15) (selectorStackDispatch (e+107) (e+151))
  power : CodeAt P (e+19) (drvPowerOps.map SelectorRegisterOp.instr)
  outGuard : CodeAt P (e+21) (selectorTaskGuard 25 43 (e+24))
  outEnd : CodeAt P (e+23) [.bltz 4 e]
  outDepth : CodeAt P (e+24) (selectorPrepareDepth.map SelectorRegisterOp.instr)
  outHandler : CodeAt P (e+28) (selectorOutputHandler (e+28))
  outAdvance : CodeAt P (e+79) (selectorOutputAdvance (e+79))
  outPush : CodeAt P (e+94) (selectorStackPushWords selectorStackTaskRegs)
  outJump : CodeAt P (e+106) [.bltz 4 e]
  visitGuard : CodeAt P (e+107) (selectorTaskGuard 23 1 (e+135))
  enterOps : CodeAt P (e+109) (drvEnterOps.map SelectorRegisterOp.instr)
  enterPush : CodeAt P (e+110) (selectorStackPushWords drvEnterRegs)
  enterJump : CodeAt P (e+134) [.bltz 4 e]
  leaf : CodeAt P (e+135) selectorVisitLeafHandler
  leafJump : CodeAt P (e+150) [.bltz 4 e]
  childGuard : CodeAt P (e+151) (selectorTaskGuard 27 33 (e+154))
  childEnd : CodeAt P (e+153) [.bltz 4 e]
  childOps : CodeAt P (e+154) (drvChildOps.map SelectorRegisterOp.instr)
  childPush : CodeAt P (e+164) (selectorStackPushWords drvChildRegs)
  childJump : CodeAt P (e+188) [.bltz 4 e]

set_option maxHeartbeats 1000000 in
theorem DrvCode.of {P : List EndStatement.Instr} {e : ℕ}
    (h : CodeAt P e (selectorTraversalDriver e)) : DrvCode P e := by
  rw [drv_flatten] at h
  have g := fun i hi => codeAt_flatten_get h i hi
  have hlen : (drvBlocks e).length = 23 := rfl
  have off (i : ℕ) (k : ℕ) (hi : i < 23) (hk : ((drvBlocks e).take i).flatten.length = k) :
      CodeAt P (e+k) (drvBlocks e)[i] := by
    have := g i (by rw [hlen]; exact hi)
    rwa [hk] at this
  exact ⟨off 0 0 (by decide) (by simp [drvBlocks,selectorTaskGuard,selectorStackTaskRegs,selectorStackDispatch,drvPowerOps,selectorPrepareDepth,selectorOutputHandler,selectorPrepareOutput,selectorEmitDotProgram_length,selectorOutputAdvance,selectorPrepareCarry,selectorRankCarry,selectorCommitCarry,drvEnterOps,drvEnterRegs,selectorVisitLeafHandler,selectorPrepareLeaf,selectorEmitLeaf_length,drvChildOps,selectorPrepareChild,drvChildRegs]),
    off 1 2 (by decide) (by simp [drvBlocks,selectorTaskGuard,selectorStackTaskRegs,selectorStackDispatch,drvPowerOps,selectorPrepareDepth,selectorOutputHandler,selectorPrepareOutput,selectorEmitDotProgram_length,selectorOutputAdvance,selectorPrepareCarry,selectorRankCarry,selectorCommitCarry,drvEnterOps,drvEnterRegs,selectorVisitLeafHandler,selectorPrepareLeaf,selectorEmitLeaf_length,drvChildOps,selectorPrepareChild,drvChildRegs]),
    off 2 3 (by decide) (by simp [drvBlocks,selectorTaskGuard,selectorStackTaskRegs,selectorStackDispatch,drvPowerOps,selectorPrepareDepth,selectorOutputHandler,selectorPrepareOutput,selectorEmitDotProgram_length,selectorOutputAdvance,selectorPrepareCarry,selectorRankCarry,selectorCommitCarry,drvEnterOps,drvEnterRegs,selectorVisitLeafHandler,selectorPrepareLeaf,selectorEmitLeaf_length,drvChildOps,selectorPrepareChild,drvChildRegs]),
    off 3 15 (by decide) (by simp [drvBlocks,selectorTaskGuard,selectorStackTaskRegs,selectorStackDispatch,drvPowerOps,selectorPrepareDepth,selectorOutputHandler,selectorPrepareOutput,selectorEmitDotProgram_length,selectorOutputAdvance,selectorPrepareCarry,selectorRankCarry,selectorCommitCarry,drvEnterOps,drvEnterRegs,selectorVisitLeafHandler,selectorPrepareLeaf,selectorEmitLeaf_length,drvChildOps,selectorPrepareChild,drvChildRegs]),
    off 4 19 (by decide) (by simp [drvBlocks,selectorTaskGuard,selectorStackTaskRegs,selectorStackDispatch,drvPowerOps,selectorPrepareDepth,selectorOutputHandler,selectorPrepareOutput,selectorEmitDotProgram_length,selectorOutputAdvance,selectorPrepareCarry,selectorRankCarry,selectorCommitCarry,drvEnterOps,drvEnterRegs,selectorVisitLeafHandler,selectorPrepareLeaf,selectorEmitLeaf_length,drvChildOps,selectorPrepareChild,drvChildRegs]),
    off 5 21 (by decide) (by simp [drvBlocks,selectorTaskGuard,selectorStackTaskRegs,selectorStackDispatch,drvPowerOps,selectorPrepareDepth,selectorOutputHandler,selectorPrepareOutput,selectorEmitDotProgram_length,selectorOutputAdvance,selectorPrepareCarry,selectorRankCarry,selectorCommitCarry,drvEnterOps,drvEnterRegs,selectorVisitLeafHandler,selectorPrepareLeaf,selectorEmitLeaf_length,drvChildOps,selectorPrepareChild,drvChildRegs]),
    off 6 23 (by decide) (by simp [drvBlocks,selectorTaskGuard,selectorStackTaskRegs,selectorStackDispatch,drvPowerOps,selectorPrepareDepth,selectorOutputHandler,selectorPrepareOutput,selectorEmitDotProgram_length,selectorOutputAdvance,selectorPrepareCarry,selectorRankCarry,selectorCommitCarry,drvEnterOps,drvEnterRegs,selectorVisitLeafHandler,selectorPrepareLeaf,selectorEmitLeaf_length,drvChildOps,selectorPrepareChild,drvChildRegs]),
    off 7 24 (by decide) (by simp [drvBlocks,selectorTaskGuard,selectorStackTaskRegs,selectorStackDispatch,drvPowerOps,selectorPrepareDepth,selectorOutputHandler,selectorPrepareOutput,selectorEmitDotProgram_length,selectorOutputAdvance,selectorPrepareCarry,selectorRankCarry,selectorCommitCarry,drvEnterOps,drvEnterRegs,selectorVisitLeafHandler,selectorPrepareLeaf,selectorEmitLeaf_length,drvChildOps,selectorPrepareChild,drvChildRegs]),
    off 8 28 (by decide) (by simp [drvBlocks,selectorTaskGuard,selectorStackTaskRegs,selectorStackDispatch,drvPowerOps,selectorPrepareDepth,selectorOutputHandler,selectorPrepareOutput,selectorEmitDotProgram_length,selectorOutputAdvance,selectorPrepareCarry,selectorRankCarry,selectorCommitCarry,drvEnterOps,drvEnterRegs,selectorVisitLeafHandler,selectorPrepareLeaf,selectorEmitLeaf_length,drvChildOps,selectorPrepareChild,drvChildRegs]),
    off 9 79 (by decide) (by simp [drvBlocks,selectorTaskGuard,selectorStackTaskRegs,selectorStackDispatch,drvPowerOps,selectorPrepareDepth,selectorOutputHandler,selectorPrepareOutput,selectorEmitDotProgram_length,selectorOutputAdvance,selectorPrepareCarry,selectorRankCarry,selectorCommitCarry,drvEnterOps,drvEnterRegs,selectorVisitLeafHandler,selectorPrepareLeaf,selectorEmitLeaf_length,drvChildOps,selectorPrepareChild,drvChildRegs]),
    off 10 94 (by decide) (by simp [drvBlocks,selectorTaskGuard,selectorStackTaskRegs,selectorStackDispatch,drvPowerOps,selectorPrepareDepth,selectorOutputHandler,selectorPrepareOutput,selectorEmitDotProgram_length,selectorOutputAdvance,selectorPrepareCarry,selectorRankCarry,selectorCommitCarry,drvEnterOps,drvEnterRegs,selectorVisitLeafHandler,selectorPrepareLeaf,selectorEmitLeaf_length,drvChildOps,selectorPrepareChild,drvChildRegs]),
    off 11 106 (by decide) (by simp [drvBlocks,selectorTaskGuard,selectorStackTaskRegs,selectorStackDispatch,drvPowerOps,selectorPrepareDepth,selectorOutputHandler,selectorPrepareOutput,selectorEmitDotProgram_length,selectorOutputAdvance,selectorPrepareCarry,selectorRankCarry,selectorCommitCarry,drvEnterOps,drvEnterRegs,selectorVisitLeafHandler,selectorPrepareLeaf,selectorEmitLeaf_length,drvChildOps,selectorPrepareChild,drvChildRegs]),
    off 12 107 (by decide) (by simp [drvBlocks,selectorTaskGuard,selectorStackTaskRegs,selectorStackDispatch,drvPowerOps,selectorPrepareDepth,selectorOutputHandler,selectorPrepareOutput,selectorEmitDotProgram_length,selectorOutputAdvance,selectorPrepareCarry,selectorRankCarry,selectorCommitCarry,drvEnterOps,drvEnterRegs,selectorVisitLeafHandler,selectorPrepareLeaf,selectorEmitLeaf_length,drvChildOps,selectorPrepareChild,drvChildRegs]),
    off 13 109 (by decide) (by simp [drvBlocks,selectorTaskGuard,selectorStackTaskRegs,selectorStackDispatch,drvPowerOps,selectorPrepareDepth,selectorOutputHandler,selectorPrepareOutput,selectorEmitDotProgram_length,selectorOutputAdvance,selectorPrepareCarry,selectorRankCarry,selectorCommitCarry,drvEnterOps,drvEnterRegs,selectorVisitLeafHandler,selectorPrepareLeaf,selectorEmitLeaf_length,drvChildOps,selectorPrepareChild,drvChildRegs]),
    off 14 110 (by decide) (by simp [drvBlocks,selectorTaskGuard,selectorStackTaskRegs,selectorStackDispatch,drvPowerOps,selectorPrepareDepth,selectorOutputHandler,selectorPrepareOutput,selectorEmitDotProgram_length,selectorOutputAdvance,selectorPrepareCarry,selectorRankCarry,selectorCommitCarry,drvEnterOps,drvEnterRegs,selectorVisitLeafHandler,selectorPrepareLeaf,selectorEmitLeaf_length,drvChildOps,selectorPrepareChild,drvChildRegs]),
    off 15 134 (by decide) (by simp [drvBlocks,selectorTaskGuard,selectorStackTaskRegs,selectorStackDispatch,drvPowerOps,selectorPrepareDepth,selectorOutputHandler,selectorPrepareOutput,selectorEmitDotProgram_length,selectorOutputAdvance,selectorPrepareCarry,selectorRankCarry,selectorCommitCarry,drvEnterOps,drvEnterRegs,selectorVisitLeafHandler,selectorPrepareLeaf,selectorEmitLeaf_length,drvChildOps,selectorPrepareChild,drvChildRegs]),
    off 16 135 (by decide) (by simp [drvBlocks,selectorTaskGuard,selectorStackTaskRegs,selectorStackDispatch,drvPowerOps,selectorPrepareDepth,selectorOutputHandler,selectorPrepareOutput,selectorEmitDotProgram_length,selectorOutputAdvance,selectorPrepareCarry,selectorRankCarry,selectorCommitCarry,drvEnterOps,drvEnterRegs,selectorVisitLeafHandler,selectorPrepareLeaf,selectorEmitLeaf_length,drvChildOps,selectorPrepareChild,drvChildRegs]),
    off 17 150 (by decide) (by simp [drvBlocks,selectorTaskGuard,selectorStackTaskRegs,selectorStackDispatch,drvPowerOps,selectorPrepareDepth,selectorOutputHandler,selectorPrepareOutput,selectorEmitDotProgram_length,selectorOutputAdvance,selectorPrepareCarry,selectorRankCarry,selectorCommitCarry,drvEnterOps,drvEnterRegs,selectorVisitLeafHandler,selectorPrepareLeaf,selectorEmitLeaf_length,drvChildOps,selectorPrepareChild,drvChildRegs]),
    off 18 151 (by decide) (by simp [drvBlocks,selectorTaskGuard,selectorStackTaskRegs,selectorStackDispatch,drvPowerOps,selectorPrepareDepth,selectorOutputHandler,selectorPrepareOutput,selectorEmitDotProgram_length,selectorOutputAdvance,selectorPrepareCarry,selectorRankCarry,selectorCommitCarry,drvEnterOps,drvEnterRegs,selectorVisitLeafHandler,selectorPrepareLeaf,selectorEmitLeaf_length,drvChildOps,selectorPrepareChild,drvChildRegs]),
    off 19 153 (by decide) (by simp [drvBlocks,selectorTaskGuard,selectorStackTaskRegs,selectorStackDispatch,drvPowerOps,selectorPrepareDepth,selectorOutputHandler,selectorPrepareOutput,selectorEmitDotProgram_length,selectorOutputAdvance,selectorPrepareCarry,selectorRankCarry,selectorCommitCarry,drvEnterOps,drvEnterRegs,selectorVisitLeafHandler,selectorPrepareLeaf,selectorEmitLeaf_length,drvChildOps,selectorPrepareChild,drvChildRegs]),
    off 20 154 (by decide) (by simp [drvBlocks,selectorTaskGuard,selectorStackTaskRegs,selectorStackDispatch,drvPowerOps,selectorPrepareDepth,selectorOutputHandler,selectorPrepareOutput,selectorEmitDotProgram_length,selectorOutputAdvance,selectorPrepareCarry,selectorRankCarry,selectorCommitCarry,drvEnterOps,drvEnterRegs,selectorVisitLeafHandler,selectorPrepareLeaf,selectorEmitLeaf_length,drvChildOps,selectorPrepareChild,drvChildRegs]),
    off 21 164 (by decide) (by simp [drvBlocks,selectorTaskGuard,selectorStackTaskRegs,selectorStackDispatch,drvPowerOps,selectorPrepareDepth,selectorOutputHandler,selectorPrepareOutput,selectorEmitDotProgram_length,selectorOutputAdvance,selectorPrepareCarry,selectorRankCarry,selectorCommitCarry,drvEnterOps,drvEnterRegs,selectorVisitLeafHandler,selectorPrepareLeaf,selectorEmitLeaf_length,drvChildOps,selectorPrepareChild,drvChildRegs]),
    off 22 188 (by decide) (by simp [drvBlocks,selectorTaskGuard,selectorStackTaskRegs,selectorStackDispatch,drvPowerOps,selectorPrepareDepth,selectorOutputHandler,selectorPrepareOutput,selectorEmitDotProgram_length,selectorOutputAdvance,selectorPrepareCarry,selectorRankCarry,selectorCommitCarry,drvEnterOps,drvEnterRegs,selectorVisitLeafHandler,selectorPrepareLeaf,selectorEmitLeaf_length,drvChildOps,selectorPrepareChild,drvChildRegs])⟩


/-! ## Generic pieces -/

/-- The signed test `[sub 28 left right, bltz 28 yes]`. -/
theorem RunLoads.guard {w : ℕ} {P : List EndStatement.Instr} (S : Set ℤ) {pc yes : ℕ}
    {left right l r : ℤ} {m : ℤ → BitVec w} (hcode : CodeAt P pc (selectorTaskGuard left right yes))
    (hw : 0 < w) (hlo : -((2:ℤ)^(w-1)) ≤ l-r) (hhi : l-r < (2:ℤ)^(w-1))
    (hl : m left = BitVec.ofInt w l) (hr : m right = BitVec.ofInt w r) :
    RunLoads P S 2 ⟨pc,m⟩
      ⟨if l < r then yes else pc+2,Function.update m 28 (BitVec.ofInt w (l-r))⟩ := by
  have hc : CodeAt P pc ([.sub 28 left right] ++ [.bltz 28 yes]) := hcode
  have hv : m left-m right = BitVec.ofInt w (l-r) := by
    rw [hl,hr,BitVec.sub_eq_add_neg,Int.sub_eq_add_neg,BitVec.ofInt_add,BitVec.ofInt_neg]
  have h1 : RunLoads P S 1 ⟨pc,m⟩ ⟨pc+1,Function.update m 28 (BitVec.ofInt w (l-r))⟩ := by
    have := runLoads_straight_noLoad (S := S) [.sub 28 left right] pc m hc.left
      (by simp [Straight]) (by simp)
    simpa [effects,effect,hv] using this
  have hd : (Function.update m 28 (BitVec.ofInt w (l-r)) 28).toInt = l-r := by
    rw [Function.update_self,BitVec.toInt_ofInt_eq_self hw hlo hhi]
  have hb : CodeAt P (pc+1) [.bltz 28 yes] := by simpa using hc.right
  by_cases hlr : l < r
  · have h2 := RunLoads.bltz_taken S hb (by rw [hd]; omega)
    simpa [hlr] using h1.trans h2
  · have h2 := RunLoads.bltz_next S hb (by rw [hd]; omega)
    simpa [hlr,Nat.add_assoc] using h1.trans h2

/-- Push the registers `regs` and jump with the negative constant in cell 4. -/
theorem RunLoads.pushJump {w : ℕ} {P : List EndStatement.Instr} (S : Set ℤ) {pc target : ℕ}
    (regs : List ℤ) (mid : ℤ → BitVec w) (p : ℤ) (payload : List ℕ)
    (hpush : CodeAt P pc (selectorStackPushWords regs))
    (hjmp : CodeAt P (pc+2*regs.length) [.bltz 4 target])
    (hw : 0 < w) (hp : 44 ≤ p) (hend : p+regs.length < (2:ℤ)^(w-1))
    (hregs : ∀ r ∈ regs, r < 44 ∧ r ≠ 20)
    (hdata : regs.map mid = payload.map (fun x : ℕ => BitVec.ofInt w (x:ℤ)))
    (hptr : mid 20 = BitVec.ofInt w p) (hone : mid 1 = 1) (hjump : (mid 4).toInt < 0) :
    RunLoads P S (2*regs.length+1) ⟨pc,mid⟩ ⟨target,selectorPushWordsState mid p regs⟩ ∧
    selectorPushWordsState mid p regs 20 = BitVec.ofInt w (p+regs.length) ∧
    SelectorStackData (selectorPushWordsState mid p regs) p payload ∧
    ∀ x : ℤ, x ≠ 20 → (x < p ∨ p+regs.length ≤ x) → selectorPushWordsState mid p regs x = mid x := by
  obtain ⟨-,hptr',hframe⟩ := selectorStackPushWords_continue [] [] mid regs p 0 hw (by omega) hend hptr hone
  obtain ⟨res,hrun,rfl⟩ := RunLoads.ofSegment (Q := fun n => n = selectorPushWordsState mid p regs)
    S hpush (by intro i j; simp [selectorStackPushWords,selectorStackPush]) (fun B A hB t => by
      obtain ⟨h1,-,-⟩ := selectorStackPushWords_continue B A mid regs p t hw (by omega) hend hptr hone
      refine ⟨_,?_,rfl⟩
      rw [hB] at h1
      simpa using h1)
  have hj' : (selectorPushWordsState mid p regs 4).toInt < 0 := by
    rw [hframe 4 (by decide) (Or.inl (by omega))]; exact hjump
  have hlen : (selectorStackPushWords regs).length = 2*regs.length := by simp
  refine ⟨?_,hptr',?_,hframe⟩
  · have := hrun.trans (RunLoads.bltz_taken S (hlen ▸ hjmp) hj')
    simpa using this
  · intro j
    have hh := congrArg List.length hdata
    simp only [List.length_map] at hh
    have hk : j.val < regs.length := by rw [hh]; exact j.isLt
    let k : Fin regs.length := ⟨j.val, hk⟩
    have hslot := selectorPushWordsState_data mid p regs k hregs hp
    have hval := congrArg (fun l : List (BitVec w) => l[j.val]?) hdata
    have hj := j.isLt
    simp only [List.getElem?_map,List.getElem?_eq_getElem hj,List.getElem?_eq_getElem hk,
      Option.map_some,Option.some.injEq] at hval
    exact hslot.trans hval

/-- Stack pops through the cursor in cell 20 read exactly the popped cells. -/
theorem popWords_loadsIn {w : ℕ} (hw : 0 < w) (regs : List ℤ)
    (hregs : ∀ r ∈ regs, r ≠ 20 ∧ r ≠ 1) (P : List EndStatement.Instr) (pc : ℕ)
    (m : ℤ → BitVec w) (p : ℤ) (hcode : CodeAt P pc (selectorStackPopWords regs))
    (hp : 21+(regs.length : ℤ) ≤ p) (hend : p < (2 : ℤ)^(w-1))
    (hptr : m 20 = BitVec.ofInt w p) (hone : m 1 = 1) :
    OracleWordLoadsIn P (Set.Ico (p-regs.length) p) (selectorStackPopWords regs).length ⟨pc,m⟩ := by
  induction regs generalizing pc m p with
  | nil => exact OracleWordLoadsIn.zero _
  | cons r rs ih =>
    obtain ⟨⟨hr20,hr1⟩,hrs⟩ := List.forall_mem_cons.1 hregs
    have hcode' : CodeAt P pc ([.sub 20 20 1, .load r 20] ++ selectorStackPopWords rs) := by
      simpa [selectorStackPopWords,selectorStackPop] using hcode
    have hpos : (0 : ℤ) < 2^(w-1) := by positivity
    simp only [List.length_cons,Nat.cast_add,Nat.cast_one] at hp
    have hdec : m 20 - m 1 = BitVec.ofInt w (p-1) := by
      rw [hptr,hone,BitVec.sub_eq_add_neg,Int.sub_eq_add_neg,BitVec.ofInt_add,BitVec.ofInt_neg]
      rfl
    have hget : (m 20 - m 1).toInt = p-1 := by
      rw [hdec,BitVec.toInt_ofInt_eq_self hw (by omega) (by omega)]
    have hPair : OracleWordLoadsIn P (Set.Ico (p-((r::rs).length : ℕ)) p) 2 ⟨pc,m⟩ := by
      have := OracleWordLoadsIn.straight (S := Set.Ico (p-((r::rs).length : ℕ)) p)
        [.sub 20 20 1, .load r 20] pc m hcode'.left
        (by simp [Straight]) (fun k hk i j hij => by
          have hk' : k = 0 ∨ k = 1 := by simp at hk; omega
          rcases hk' with rfl | rfl
          · simp at hij
          · simp at hij
            obtain ⟨-,rfl⟩ := hij
            simp only [List.take,effects,List.foldl,effect,Function.update_self,hget]
            simp only [Set.mem_Ico,List.length_cons,Nat.cast_add,Nat.cast_one]
            omega)
      simpa using this
    set m' := effects [EndStatement.Instr.sub 20 20 1, .load r 20] m with hm'
    have hSteps : Steps P 2 ⟨pc,m⟩ ⟨pc+2,m'⟩ :=
      steps_straight [.sub 20 20 1, .load r 20] pc m hcode'.left (by simp [Straight])
    have h20 : m' 20 = BitVec.ofInt w (p-1) := by
      simp [hm',effects,effect,Function.update_apply,hr20.symm,hdec]
    have h1 : m' 1 = 1 := by
      simp [hm',effects,effect,Function.update_apply,hr1.symm,hone]
    have hRest := ih hrs (pc+2) m' (p-1) (by simpa using hcode'.right) (by omega) (by omega) h20 h1
    have hAll := hPair.trans hSteps (hRest.mono (by
      intro z hz
      simp only [Set.mem_Ico,List.length_cons,Nat.cast_add,Nat.cast_one] at hz ⊢
      omega))
    have hLen : (selectorStackPopWords (r::rs)).length = 2+(selectorStackPopWords rs).length := by
      simp; omega
    rw [hLen]
    exact hAll

/-! ## Handlers -/

variable {w : ℕ} {P : List EndStatement.Instr} {e : ℕ}

theorem drv_empty_run (S : Set ℤ) (hD : DrvCode P e) (m : ℤ → BitVec w) (p : ℤ)
    (hw : 0 < w) (hbase : m 21 = BitVec.ofInt w p) (hptr : m 20 = BitVec.ofInt w p)
    (hjump : (m 4).toInt < 0) :
    RunLoads P S 3 ⟨e,m⟩ ⟨e+189,Function.update m 28 0⟩ := by
  have hpos : (0 : ℤ) < 2^(w-1) := by positivity
  have h1 := RunLoads.guard S hD.guard hw (by rw [sub_self]; omega) (by rwa [sub_self]) hbase hptr
  have hz : BitVec.ofInt w (p-p) = 0 := by simp
  simp only [lt_irrefl,ite_false,hz] at h1
  have h2 := RunLoads.bltz_taken S hD.exit (m := Function.update m 28 0)
    (by rwa [Function.update_of_ne (by decide : (4:ℤ) ≠ 28)])
  exact h1.trans h2

theorem drv_fetch_run (S : Set ℤ) (hD : DrvCode P e)
    (m : ℤ → BitVec w) (s p : ℤ) (tag : Fin 3)
    (hw : 3 ≤ w) (hbase : 44 ≤ s) (hdepth : s+6 ≤ p)
    (hfit : p < (2:ℤ)^(w-1)) (h₁ : m 1 = 1)
    (hs : m 21 = BitVec.ofInt w s) (hp : m 20 = BitVec.ofInt w p)
    (htag : m (p-6) = BitVec.ofInt w tag.val) (hS : Set.Ico (p-6) p ⊆ S) :
    ∃ next, RunLoads P S (if tag.val = 0 then 16 else 18) ⟨e,m⟩
        ⟨if tag.val = 0 then e+107 else if tag.val = 1 then e+151 else e+19,next⟩ ∧
      next 20 = BitVec.ofInt w (p-6) ∧
      (∀ j : Fin 6, next (22+j.val) = m (p-6+j.val)) ∧
      (∀ x : ℤ, x ≠ 20 → x ≠ 28 → (x < 22 ∨ 28 ≤ x) → next x = m x) := by
  have hpos : (0 : ℤ) < 2^(w-1) := by positivity
  let regs := selectorStackTaskRegs.reverse
  let mid := Function.update m 28 (BitVec.ofInt w (s-p))
  have hlen : regs.length = 6 := rfl
  have hregs (r : ℤ) (hr : r ∈ regs) : 22 ≤ r ∧ r < 28 := by
    simp [regs,selectorStackTaskRegs] at hr
    rcases hr with h|h|h|h|h|h <;> omega
  -- the stack test
  have hg := RunLoads.guard S hD.guard (by omega) (by omega) (by omega) hs hp
  have hsp : s < p := by omega
  simp only [hsp,ite_true] at hg
  -- the pops
  have hmid20 : mid 20 = BitVec.ofInt w p := by simpa [mid] using hp
  have hmid1 : mid 1 = 1 := by simpa [mid] using h₁
  obtain ⟨-,hptr,hframe⟩ := selectorStackPopWords_continue [] [] mid regs p 0 (by omega)
    (by rw [hlen]; omega) hfit hmid20 hmid1
    (fun r hr => ⟨by have h := hregs r hr; omega,by have h := hregs r hr; omega⟩)
  obtain ⟨popped,hpopSteps,rfl,-⟩ := steps_ofSegment (Q := fun n => n = selectorPopWordsState mid p regs)
    hD.pop (fun B A hB t => by
      obtain ⟨h1,-,-⟩ := selectorStackPopWords_continue B A mid regs p t (by omega)
        (by rw [hlen]; omega) hfit hmid20 hmid1
        (fun r hr => ⟨by have h := hregs r hr; omega,by have h := hregs r hr; omega⟩)
      refine ⟨_,?_,rfl⟩
      rw [hB] at h1
      simpa [regs] using h1)
  have hpopLoads := popWords_loadsIn (by omega) regs
    (fun r hr => ⟨by have h := hregs r hr; omega,by have h := hregs r hr; omega⟩) P (e+3) mid p
    hD.pop (by rw [hlen]; omega) hfit hmid20 hmid1
  have hpop : RunLoads P S 12 ⟨e+3,mid⟩ ⟨e+15,selectorPopWordsState mid p regs⟩ :=
    ⟨by simpa [regs,selectorStackTaskRegs] using hpopSteps,
     by simpa [regs,selectorStackTaskRegs] using hpopLoads.mono (by
      intro z hz; apply hS; simp only [Set.mem_Ico,hlen] at hz ⊢; push_cast at hz; omega)⟩
  let popped := selectorPopWordsState mid p regs
  have hdata (j : Fin 6) : popped (22+j.val) = m (p-6+j.val) := by
    have hnodup : regs.Nodup := by decide
    have hreg (r : ℤ) (hr : r ∈ regs) : r < 44 ∧ r ≠ 20 := by
      have h := hregs r hr
      omega
    have hh : 44+(regs.length:ℤ) ≤ p := by rw [hlen]; omega
    let k : Fin regs.length := ⟨5-j.val, by rw [hlen]; omega⟩
    have hr : regs.get k = (22:ℤ)+j.val := by fin_cases j <;> rfl
    have hk : (k.val:ℤ) = 5-j.val := by
      have hle : j.val ≤ 5 := by omega
      dsimp [k]
      exact Int.ofNat_sub hle
    have hi : p-1-(k.val:ℤ) = p-6+j.val := by rw [hk]; omega
    have hx : p-6+(j.val:ℤ) ≠ 28 := by omega
    simpa only [popped,hr,hi,mid,Function.update_of_ne hx] using
      selectorPopWordsState_data mid p regs k hnodup hreg hh
  have htag' : popped 22 = BitVec.ofInt w tag.val := by
    have h : popped 22 = m (p-6) := by simpa using hdata ⟨0,by decide⟩
    exact h.trans htag
  have h₁' : popped 1 = 1 := (hframe 1 (by decide) (fun hr => by have h := hregs 1 hr; omega)).trans hmid1
  have hp20 : popped 20 = BitVec.ofInt w (p-6) := by simpa [hlen] using hptr
  have hpf (x : ℤ) (hx₁ : x ≠ 20) (hx₂ : x ≠ 28) (hx₃ : x < 22 ∨ 28 ≤ x) : popped x = m x :=
    (hframe x hx₁ (fun h => by have hh := hregs x h; omega)).trans (Function.update_of_ne hx₂ _ _)
  -- the dispatch
  have hdisp : CodeAt P (e+15) (selectorTaskGuard 22 1 (e+107) ++ selectorTaskGuard 28 1 (e+151)) :=
    hD.dispatch
  have hg1 := RunLoads.guard S hdisp.left (l := tag.val) (r := 1) (by omega) (by omega)
    (by have := tag.isLt; omega) htag' (by rw [h₁']; rfl)
  have hfinal (next : ℤ → BitVec w) (hn : ∀ x : ℤ, x ≠ 28 → next x = popped x) :
      next 20 = BitVec.ofInt w (p-6) ∧ (∀ j : Fin 6, next (22+j.val) = m (p-6+j.val)) ∧
      (∀ x : ℤ, x ≠ 20 → x ≠ 28 → (x < 22 ∨ 28 ≤ x) → next x = m x) := by
    refine ⟨(hn 20 (by decide)).trans hp20,fun j => ?_,fun x h1 h2 h3 => (hn x h2).trans (hpf x h1 h2 h3)⟩
    have hj : (j.val : ℤ) < 6 := by exact_mod_cast j.isLt
    exact (hn _ (by omega)).trans (hdata j)
  have hpre := hg.trans hpop
  by_cases h0 : tag.val = 0
  · have hlt : ((tag.val:ℕ):ℤ) < 1 := by omega
    simp only [hlt,ite_true] at hg1
    refine ⟨Function.update popped 28 (BitVec.ofInt w ((tag.val:ℤ)-1)),?_,
      hfinal _ (fun x hx => Function.update_of_ne hx _ _)⟩
    simpa [h0] using hpre.trans hg1
  · have hlt : ¬((tag.val:ℕ):ℤ) < 1 := by omega
    simp only [hlt,ite_false] at hg1
    let m₁ := Function.update popped 28 (BitVec.ofInt w ((tag.val:ℤ)-1))
    have hg2 := RunLoads.guard S (m := m₁) (by simpa using hdisp.right) (l := (tag.val:ℤ)-1) (r := 1)
      (by omega) (by omega) (by have := tag.isLt; omega) (by simp [m₁]) (by
        simp only [m₁,Function.update_of_ne (by decide : (1:ℤ) ≠ 28),h₁']; rfl)
    have hn (x : ℤ) (hx : x ≠ 28) :
        Function.update m₁ 28 (BitVec.ofInt w ((tag.val:ℤ)-1-1)) x = popped x := by
      simp [m₁,Function.update_of_ne hx]
    by_cases h1 : tag.val = 1
    · have hlt' : (tag.val:ℤ)-1 < 1 := by omega
      simp only [hlt',ite_true] at hg2
      refine ⟨_,?_,hfinal _ hn⟩
      simpa [h0,h1,Nat.add_assoc,selectorTaskGuard] using hpre.trans (hg1.trans hg2)
    · have hlt' : ¬((tag.val:ℤ)-1 < 1) := by omega
      simp only [hlt',ite_false] at hg2
      refine ⟨_,?_,hfinal _ hn⟩
      simpa [h0,h1,Nat.add_assoc,selectorTaskGuard] using hpre.trans (hg1.trans hg2)


theorem drv_enter_run (S : Set ℤ) (hD : DrvCode P e)
    (m : ℤ → BitVec w) (n base ib stride : ℕ) (p : ℤ)
    (hw : 0 < w) (hp : 44 ≤ p) (hend : p+12 < (2:ℤ)^(w-1))
    (hnfit : (n:ℤ) < (2:ℤ)^(w-1))
    (hptr : m 20 = BitVec.ofInt w p) (h₁ : m 1 = 1) (h₂ : m 2 = 0)
    (hjump : (m 4).toInt < 0) (htag : m 41 = 2)
    (hn : m 23 = BitVec.ofInt w (n+1:ℕ)) (hbase : m 24 = BitVec.ofInt w base)
    (hib : m 25 = BitVec.ofInt w ib) (hstride : m 26 = BitVec.ofInt w stride) :
    ∃ result, RunLoads P S 28 ⟨e+107,m⟩ ⟨e,result⟩ ∧
      result 20 = BitVec.ofInt w (p+12) ∧
      SelectorStackData result p ((SelectorBuildTask.outputs n base 0 0 0).words ++
        (SelectorBuildTask.children n base ib stride 0).words) ∧
      ∀ x : ℤ, x ≠ 20 → x ≠ 23 → x ≠ 28 → (x < p ∨ p+12 ≤ x) → result x = m x := by
  have hpos : (0:ℤ) < 2^(w-1) := by positivity
  have hn' : m 23 = BitVec.ofInt w ((n:ℤ)+1) := by exact_mod_cast hn
  have hg := RunLoads.guard S hD.visitGuard (l := (n:ℤ)+1) (r := 1) hw (by omega) (by omega) hn' h₁
  have hne : ¬((n:ℤ)+1 < 1) := by omega
  simp only [hne,ite_false] at hg
  set g := Function.update m 28 (BitVec.ofInt w ((n:ℤ)+1-1)) with hgdef
  have hkeep (x : ℤ) (hx : x ≠ 28) : g x = m x := Function.update_of_ne hx _ _
  have hops := RunLoads.regOps_noLoad S drvEnterOps (e+109) g hD.enterOps (by
    intro op hop d r; simp [drvEnterOps] at hop; subst hop; simp)
  let mid := drvEnterOps.foldl SelectorRegisterOp.apply g
  have hmid (x : ℤ) (hx : x ≠ 23) (hx' : x ≠ 28) : mid x = m x := by
    simp [mid,drvEnterOps,SelectorRegisterOp.apply,hx,hkeep x hx']
  have hn'' : mid 23 = BitVec.ofInt w n := by
    change g 23 - g 1 = _
    rw [hkeep 23 (by decide),hkeep 1 (by decide),hn,h₁,Nat.cast_add,Nat.cast_one,BitVec.ofInt_add]
    change BitVec.ofInt w n + 1 - 1 = _
    rw [BitVec.add_sub_cancel]
  let payload := (SelectorBuildTask.outputs n base 0 0 0).words ++
      (SelectorBuildTask.children n base ib stride 0).words
  have hdata : drvEnterRegs.map mid = payload.map (fun x : ℕ => BitVec.ofInt w (x:ℤ)) := by
    have h41 := hmid 41 (by decide) (by decide)
    have h24 := hmid 24 (by decide) (by decide)
    have h25 := hmid 25 (by decide) (by decide)
    have h26 := hmid 26 (by decide) (by decide)
    have h1 := hmid 1 (by decide) (by decide)
    have h2 := hmid 2 (by decide) (by decide)
    simp [drvEnterRegs,payload,SelectorBuildTask.words,hn'',h41,h24,h25,h26,h1,h2,h₁,h₂,hbase,hib,
      hstride,htag]
  have hregs (r : ℤ) (hr : r ∈ drvEnterRegs) : r < 44 ∧ r ≠ 20 := by
    simp [drvEnterRegs] at hr
    rcases hr with h|h|h|h|h|h|h <;> omega
  obtain ⟨hpush,hptr',hfields,hf⟩ := RunLoads.pushJump S drvEnterRegs mid p payload hD.enterPush
    (by simpa [drvEnterRegs] using hD.enterJump) hw hp (by simpa [drvEnterRegs] using hend) hregs hdata
    ((hmid 20 (by decide) (by decide)).trans hptr) ((hmid 1 (by decide) (by decide)).trans h₁)
    (by rw [hmid 4 (by decide) (by decide)]; exact hjump)
  refine ⟨_,?_,by simpa [drvEnterRegs] using hptr',hfields,?_⟩
  · have := hg.trans (hops.trans hpush)
    simpa [drvEnterOps,drvEnterRegs] using this
  · intro x h20 h23 h28 hout
    exact (hf x h20 (by simpa [drvEnterRegs] using hout)).trans (hmid x h23 h28)

theorem drv_child_run (S : Set ℤ) (hD : DrvCode P e)
    (m : ℤ → BitVec w) (a b n base ib stride d : ℕ) (p spaceTable offsetTable : ℤ)
    (hw : 0 < w) (hp : 44 ≤ p) (hend : p+12 < (2:ℤ)^(w-1)) (hd : d < b)
    (hbfit : (b:ℤ) ≤ (2:ℤ)^(w-1))
    (hsp : 30 < spaceTable+n ∧ spaceTable+n < (2:ℤ)^(w-1))
    (hof : 30 < offsetTable+n ∧ offsetTable+n < (2:ℤ)^(w-1))
    (hst : m 31 = BitVec.ofInt w spaceTable) (hot : m 32 = BitVec.ofInt w offsetTable)
    (hspace : m (spaceTable+n) = BitVec.ofInt w (selectorTraceSpace a b n))
    (hoffset : m (offsetTable+n) = BitVec.ofInt w (selectorTraceOffset a b n))
    (hptr : m 20 = BitVec.ofInt w p) (h₁ : m 1 = 1) (h₂ : m 2 = 0)
    (hjump : (m 4).toInt < 0) (htag : m 22 = 1) (hb : m 33 = BitVec.ofInt w b)
    (hn : m 23 = BitVec.ofInt w n) (hbase : m 24 = BitVec.ofInt w base)
    (hib : m 25 = BitVec.ofInt w ib) (hstride : m 26 = BitVec.ofInt w stride)
    (hdigit : m 27 = BitVec.ofInt w d) (hS : spaceTable+n ∈ S ∧ offsetTable+n ∈ S) :
    ∃ result, RunLoads P S 37 ⟨e+151,m⟩ ⟨e,result⟩ ∧
      result 20 = BitVec.ofInt w (p+12) ∧
      SelectorStackData result p ((SelectorBuildTask.children n base ib stride (d+1)).words ++
        (SelectorBuildTask.visit n (selectorTraceChildBase a b n base ⟨d,hd⟩) (ib+stride*d)
          (stride*b)).words) ∧
      ∀ x : ℤ, x ≠ 20 → x ≠ 27 → x ≠ 28 → x ≠ 29 → x ≠ 30 → x ≠ 36 → x ≠ 37 → x ≠ 38 →
        (x < p ∨ p+12 ≤ x) → result x = m x := by
  have hpos : (0:ℤ) < 2^(w-1) := by positivity
  have hlt : (d:ℤ) < b := by exact_mod_cast hd
  have hg := RunLoads.guard S hD.childGuard (l := (d:ℤ)) (r := (b:ℤ)) hw (by omega) (by omega)
    hdigit hb
  simp only [hlt,ite_true] at hg
  set g := Function.update m 28 (BitVec.ofInt w ((d:ℤ)-b)) with hgdef
  have hkeep (x : ℤ) (hx : x ≠ 28) : g x = m x := Function.update_of_ne hx _ _
  have eSpace : (g 31 + g 23).toInt = spaceTable+n := by
    rw [hkeep 31 (by decide),hkeep 23 (by decide),hst,hn,← BitVec.ofInt_add,
      BitVec.toInt_ofInt_eq_self hw (by omega) hsp.2]
  have eOffset : (g 32 + g 23).toInt = offsetTable+n := by
    rw [hkeep 32 (by decide),hkeep 23 (by decide),hot,hn,← BitVec.ofInt_add,
      BitVec.toInt_ofInt_eq_self hw (by omega) hof.2]
  have hops := RunLoads.regOps (S := S) drvChildOps (e+154) g hD.childOps (by
    intro k hk dd r hop
    simp only [drvChildOps,selectorPrepareDepth,selectorPrepareChild,List.cons_append,
      List.nil_append,List.length_cons,List.length_nil] at hk hop
    interval_cases k <;> simp at hop
    · obtain ⟨rfl,rfl⟩ := hop
      simpa [drvChildOps,selectorPrepareDepth,SelectorRegisterOp.apply,eSpace] using hS.1
    · obtain ⟨rfl,rfl⟩ := hop
      simpa [drvChildOps,selectorPrepareDepth,SelectorRegisterOp.apply,Function.update_apply,eOffset] using hS.2)
  let depth := selectorPrepareDepth.foldl SelectorRegisterOp.apply g
  let child := selectorPrepareChild.foldl SelectorRegisterOp.apply depth
  let mid := drvChildOps.foldl SelectorRegisterOp.apply g
  obtain ⟨hs',_,hf⟩ := selectorPrepareDepth_regs a b n spaceTable offsetTable g hw hsp hof
    ((hkeep 23 (by decide)).trans hn) ((hkeep 31 (by decide)).trans hst)
    ((hkeep 32 (by decide)).trans hot) ((hkeep _ (by omega)).trans hspace)
    ((hkeep _ (by omega)).trans hoffset)
  have hdepth (x : ℤ) (h28 : x ≠ 28) (h29 : x ≠ 29) (h30 : x ≠ 30) : depth x = m x :=
    (hf x h28 h29 h30).trans (hkeep x h28)
  obtain ⟨hcb,hci,hcs,hcf⟩ := selectorPrepareChild_regs depth a b n base ib stride d hd
    ((hdepth 24 (by decide) (by decide) (by decide)).trans hbase)
    ((hdepth 25 (by decide) (by decide) (by decide)).trans hib)
    ((hdepth 26 (by decide) (by decide) (by decide)).trans hstride)
    ((hdepth 27 (by decide) (by decide) (by decide)).trans hdigit) hs'
    ((hdepth 33 (by decide) (by decide) (by decide)).trans hb)
  have hchild (x : ℤ) (h28 : x ≠ 28) (h29 : x ≠ 29) (h30 : x ≠ 30)
      (h36 : x ≠ 36) (h37 : x ≠ 37) (h38 : x ≠ 38) : child x = m x :=
    (hcf x h36 h37 h38).trans (hdepth x h28 h29 h30)
  have hmid : mid = Function.update child 27 (child 27+child 1) := by
    simp [mid,child,depth,drvChildOps,List.foldl_append,SelectorRegisterOp.apply]
  have hkeep' (x : ℤ) (h27 : x ≠ 27) (h28 : x ≠ 28) (h29 : x ≠ 29) (h30 : x ≠ 30)
      (h36 : x ≠ 36) (h37 : x ≠ 37) (h38 : x ≠ 38) : mid x = m x := by
    rw [hmid,Function.update_of_ne h27,hchild x h28 h29 h30 h36 h37 h38]
  have hd' : mid 27 = BitVec.ofInt w (d+1:ℕ) := by
    rw [hmid,Function.update_self,hchild 27 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      hchild 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      hdigit,h₁,Nat.cast_add,BitVec.ofInt_add]
    rfl
  let payload := (SelectorBuildTask.children n base ib stride (d+1)).words ++
      (SelectorBuildTask.visit n (selectorTraceChildBase a b n base ⟨d,hd⟩) (ib+stride*d) (stride*b)).words
  have hdata : drvChildRegs.map mid = payload.map (fun x : ℕ => BitVec.ofInt w (x:ℤ)) := by
    have hw₃₆ : mid 36 = BitVec.ofInt w (selectorTraceChildBase a b n base ⟨d,hd⟩) := by
      rw [hmid,Function.update_of_ne (by decide : (36:ℤ) ≠ 27)]; exact hcb
    have hw₃₇ : mid 37 = BitVec.ofInt w (ib+stride*d:ℕ) := by
      rw [hmid,Function.update_of_ne (by decide : (37:ℤ) ≠ 27)]; exact hci
    have hw₃₈ : mid 38 = BitVec.ofInt w (stride*b:ℕ) := by
      rw [hmid,Function.update_of_ne (by decide : (38:ℤ) ≠ 27)]; exact hcs
    have k22 := hkeep' 22 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have k23 := hkeep' 23 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have k24 := hkeep' 24 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have k25 := hkeep' 25 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have k26 := hkeep' 26 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have k2 := hkeep' 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    simp [drvChildRegs,payload,SelectorBuildTask.words,hd',hw₃₆,hw₃₇,hw₃₈,k22,k23,k24,k25,k26,k2,
      htag,hn,hbase,hib,hstride,h₂]
    norm_cast
  have hregs (r : ℤ) (hr : r ∈ drvChildRegs) : r < 44 ∧ r ≠ 20 := by
    simp [drvChildRegs] at hr
    rcases hr with h|h|h|h|h|h|h|h|h|h <;> omega
  obtain ⟨hpush,hptr',hfields,hf'⟩ := RunLoads.pushJump S drvChildRegs mid p payload hD.childPush
    (by simpa [drvChildRegs] using hD.childJump) hw hp (by simpa [drvChildRegs] using hend) hregs hdata
    ((hkeep' 20 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hptr)
    ((hkeep' 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h₁)
    (by rw [hkeep' 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
        exact hjump)
  refine ⟨_,?_,by simpa [drvChildRegs] using hptr',hfields,?_⟩
  · have := hg.trans (hops.trans hpush)
    simpa [drvChildOps,drvChildRegs,selectorPrepareDepth,selectorPrepareChild] using this
  · intro x h20 h27 h28 h29 h30 h36 h37 h38 hout
    exact (hf' x h20 (by simpa [drvChildRegs] using hout)).trans (hkeep' x h27 h28 h29 h30 h36 h37 h38)

set_option maxRecDepth 100000 in
theorem selectorVisitLeafHandler_noLoad :
    ∀ i j, EndStatement.Instr.load i j ∉ selectorVisitLeafHandler := noLoad_of_all (by rfl)

set_option maxRecDepth 100000 in
theorem selectorOutputHandler_noLoad (e : ℕ) :
    ∀ i j, EndStatement.Instr.load i j ∉ selectorOutputHandler e := noLoad_of_all (by rfl)

set_option maxRecDepth 100000 in
theorem selectorOutputAdvance_noLoad (e : ℕ) :
    ∀ i j, EndStatement.Instr.load i j ∉ selectorOutputAdvance e := noLoad_of_all (by rfl)

theorem drv_leaf_run (S : Set ℤ) (hD : DrvCode P e)
    (m : ℤ → BitVec w) (p dst src zero : ℤ)
    (hw : 0 < w) (hp : 12 ≤ p) (hend : p+6 < (2:ℤ)^(w-1))
    (hptr : m 0 = BitVec.ofInt w p) (h₁ : m 1 = 1) (h₂ : m 2 = 0)
    (hjump : (m 4).toInt < 0) (hn : m 23 = 0)
    (hdst : m 24 = BitVec.ofInt w dst) (hsrc : m 25 = BitVec.ofInt w src)
    (hz : m 35 = BitVec.ofInt w zero) :
    ∃ result, RunLoads P S 18 ⟨e+107,m⟩ ⟨e,result⟩ ∧
      result 0 = BitVec.ofInt w (p+6) ∧ (selectorLeafRecord dst src zero).Loaded result p ∧
      ∀ x : ℤ, x ≠ 0 → x ≠ 7 → x ≠ 8 → x ≠ 10 → x ≠ 28 →
        (x < p ∨ p+6 ≤ x) → result x = m x := by
  have hpos : (0:ℤ) < 2^(w-1) := by positivity
  have hg := RunLoads.guard S hD.visitGuard (l := 0) (r := 1) hw (by omega) (by omega) hn h₁
  simp only [show (0:ℤ) < 1 by decide,ite_true] at hg
  set mid := Function.update m 28 (BitVec.ofInt w (0-1)) with hmid
  have hkeep (x : ℤ) (hx : x ≠ 28) : mid x = m x := Function.update_of_ne hx _ _
  obtain ⟨result,hrun,hptr',hdata,hf⟩ := RunLoads.ofSegment (Q := fun result =>
      result 0 = BitVec.ofInt w (p+6) ∧ (selectorLeafRecord dst src zero).Loaded result p ∧
      ∀ x : ℤ, x ≠ 0 → x ≠ 7 → x ≠ 8 → x ≠ 10 → (x < p ∨ p+6 ≤ x) → result x = mid x)
    S hD.leaf selectorVisitLeafHandler_noLoad (fun B A hB t => by
      obtain ⟨r,h1,h2⟩ := selectorVisitLeafHandler_continue B A mid p dst src zero t hw hp hend
        ((hkeep 0 (by decide)).trans hptr) ((hkeep 1 (by decide)).trans h₁)
        ((hkeep 2 (by decide)).trans h₂) ((hkeep 24 (by decide)).trans hdst)
        ((hkeep 25 (by decide)).trans hsrc) ((hkeep 35 (by decide)).trans hz)
      refine ⟨r,?_,h2⟩
      rw [hB] at h1
      simpa [selectorVisitLeafHandler,selectorPrepareLeaf,selectorEmitLeaf_length] using h1)
  have hj' : (result 4).toInt < 0 := by
    rw [hf 4 (by decide) (by decide) (by decide) (by decide) (Or.inl (by omega)),hkeep 4 (by decide)]
    exact hjump
  have hlen : selectorVisitLeafHandler.length = 15 := by
    simp [selectorVisitLeafHandler,selectorPrepareLeaf,selectorEmitLeaf_length]
  have hb := RunLoads.bltz_taken S (by simpa [hlen] using hD.leafJump) hj'
  refine ⟨result,?_,hptr',hdata,?_⟩
  · have := hg.trans (hrun.trans hb)
    simpa [hlen] using this
  · intro x hx₁ hx₂ hx₃ hx₄ hx₅ hout
    exact (hf x hx₁ hx₂ hx₃ hx₄ hout).trans (hkeep x hx₅)

theorem drv_endChildren_run (S : Set ℤ) (hD : DrvCode P e)
    (m : ℤ → BitVec w) (b d : ℕ) (hw : 0 < w)
    (hd : b ≤ d) (hfit : (d:ℤ)-b < (2:ℤ)^(w-1))
    (hjump : (m 4).toInt < 0) (hb : m 33 = BitVec.ofInt w b)
    (hdigit : m 27 = BitVec.ofInt w d) :
    RunLoads P S 3 ⟨e+151,m⟩ ⟨e,Function.update m 28 (BitVec.ofInt w ((d:ℤ)-b))⟩ := by
  have hpos : (0:ℤ) < 2^(w-1) := by positivity
  have hg := RunLoads.guard S hD.childGuard (l := (d:ℤ)) (r := (b:ℤ)) hw (by omega) hfit hdigit hb
  have hlt : ¬((d:ℤ) < b) := by omega
  simp only [hlt,ite_false] at hg
  have hb' := RunLoads.bltz_taken S hD.childEnd (m := Function.update m 28 (BitVec.ofInt w ((d:ℤ)-b)))
    (by rwa [Function.update_of_ne (by decide : (4:ℤ) ≠ 28)])
  simpa using hg.trans hb'

theorem drv_outputGate_run (S : Set ℤ) (hD : DrvCode P e)
    (m : ℤ → BitVec w) (a n index : ℕ) (powTable : ℤ)
    (hw : 0 < w) (hpf : 43 < powTable+n ∧ powTable+n < (2:ℤ)^(w-1))
    (hlo : -((2:ℤ)^(w-1)) ≤ (index:ℤ)-(a^(n+1):ℕ))
    (hhi : (index:ℤ)-(a^(n+1):ℕ) < (2:ℤ)^(w-1))
    (hjump : (m 4).toInt < 0) (hn : m 23 = BitVec.ofInt w n)
    (hindex : m 25 = BitVec.ofInt w index) (hpt : m 42 = BitVec.ofInt w powTable)
    (hpow : m (powTable+n) = BitVec.ofInt w (a^(n+1):ℕ)) (hS : powTable+n ∈ S) :
    RunLoads P S (if index < a^(n+1) then 4 else 5) ⟨e+19,m⟩
      ⟨if index < a^(n+1) then e+24 else e,
       Function.update (Function.update m 43 (BitVec.ofInt w (a^(n+1):ℕ)))
        28 (BitVec.ofInt w ((index:ℤ)-(a^(n+1):ℕ)))⟩ := by
  have hpos : (0:ℤ) ≤ 2^(w-1) := by positivity
  have hd : (m 42 + m 23).toInt = powTable+n := by
    rw [hpt,hn,← BitVec.ofInt_add,BitVec.toInt_ofInt_eq_self hw (by omega) hpf.2]
  have hops := RunLoads.regOps (S := S) drvPowerOps (e+19) m hD.power (by
    intro k hk dd r hop
    simp only [drvPowerOps,List.length_cons,List.length_nil] at hk hop
    interval_cases k <;> simp at hop
    obtain ⟨rfl,rfl⟩ := hop
    simpa [drvPowerOps,SelectorRegisterOp.apply,hd] using hS)
  let mid := drvPowerOps.foldl SelectorRegisterOp.apply m
  have hm : mid = Function.update (Function.update m 28 (m 42+m 23)) 43
      (BitVec.ofInt w (a^(n+1):ℕ)) := by
    have hm' : mid = Function.update (Function.update m 28 (m 42+m 23)) 43
        ((Function.update m 28 (m 42+m 23)) ((m 42+m 23).toInt)) := rfl
    rw [hm',hd,Function.update_of_ne (by omega : powTable+n ≠ 28),hpow]
  have h43 : mid 43 = BitVec.ofInt w (a^(n+1):ℕ) := by rw [hm,Function.update_self]
  have hmid (x : ℤ) (hx : x ≠ 28) (hy : x ≠ 43) : mid x = m x := by
    rw [hm,Function.update_of_ne hy,Function.update_of_ne hx]
  have hg := RunLoads.guard S hD.outGuard (m := mid) (l := (index:ℤ)) (r := ((a^(n+1):ℕ):ℤ)) hw hlo hhi
    ((hmid 25 (by decide) (by decide)).trans hindex) h43
  have hnxt : Function.update mid 28 (BitVec.ofInt w ((index:ℤ)-(a^(n+1):ℕ))) =
      Function.update (Function.update m 43 (BitVec.ofInt w (a^(n+1):ℕ)))
        28 (BitVec.ofInt w ((index:ℤ)-(a^(n+1):ℕ))) := by
    rw [hm]
    funext x
    by_cases hx : x = 28 <;> by_cases hx' : x = 43 <;> simp [hx,hx']
  rw [hnxt] at hg
  have hcast : ((index:ℤ) < ((a^(n+1):ℕ):ℤ)) ↔ index < a^(n+1) := by exact_mod_cast Iff.rfl
  by_cases h : index < a^(n+1)
  · have h' : (index:ℤ) < ((a^(n+1):ℕ):ℤ) := hcast.mpr h
    simp only [h',ite_true] at hg
    simpa [h,drvPowerOps] using hops.trans hg
  · have h' : ¬((index:ℤ) < ((a^(n+1):ℕ):ℤ)) := fun hh => h (hcast.mp hh)
    simp only [h',ite_false] at hg
    have hj : ((Function.update (Function.update m 43 (BitVec.ofInt w (a^(n+1):ℕ)))
        28 (BitVec.ofInt w ((index:ℤ)-(a^(n+1):ℕ)))) 4).toInt < 0 := by
      rwa [Function.update_of_ne (by decide : (4:ℤ) ≠ 28),Function.update_of_ne (by decide : (4:ℤ) ≠ 43)]
    have hb := RunLoads.bltz_taken S hD.outEnd hj
    simpa [h,drvPowerOps] using hops.trans (hg.trans hb)


private theorem loaded_transfer {r : SelectorRecord} {p : ℤ} {m m' : ℤ → BitVec w}
    (h : r.Loaded m p) (hf : ∀ x : ℤ, p ≤ x → x < p+6 → m' x = m x) : r.Loaded m' p := by
  unfold SelectorRecord.Loaded at h ⊢
  rw [hf p (by omega) (by omega),hf (p+1) (by omega) (by omega),
    hf (p+2) (by omega) (by omega),hf (p+3) (by omega) (by omega),
    hf (p+4) (by omega) (by omega),hf (p+5) (by omega) (by omega)]
  exact h

theorem drv_outputLive_run (S : Set ℤ) (hD : DrvCode P e)
    (m : ℤ → BitVec w) (a b n base index head tail : ℕ)
    (p stack temp coeff spaceTable offsetTable : ℤ)
    (hi : index < a^(n+1)) (hh : head < a) (hw : 0 < w) (ha' : (a:ℤ) ≤ (2:ℤ)^(w-1))
    (hstack : 44 ≤ stack) (hsep : stack+6 ≤ p) (hend : p+6+12*(b:ℤ) < (2:ℤ)^(w-1))
    (hsp : 30 < spaceTable+n ∧ spaceTable+n < (2:ℤ)^(w-1))
    (hof : 30 < offsetTable+n ∧ offsetTable+n < (2:ℤ)^(w-1))
    (hst : m 31 = BitVec.ofInt w spaceTable) (hot : m 32 = BitVec.ofInt w offsetTable)
    (hspace : m (spaceTable+n) = BitVec.ofInt w (selectorTraceSpace a b n))
    (hoffset : m (offsetTable+n) = BitVec.ofInt w (selectorTraceOffset a b n))
    (hrp : m 0 = BitVec.ofInt w p) (hsptr : m 20 = BitVec.ofInt w stack)
    (h₁ : m 1 = 1) (h₂ : m 2 = 0) (hjump : (m 4).toInt < 0) (htemp : m 5 = BitVec.ofInt w temp)
    (htag : m 22 = 2) (hn : m 23 = BitVec.ofInt w n) (hbase : m 24 = BitVec.ofInt w base)
    (hindex : m 25 = BitVec.ofInt w index) (hhead : m 26 = BitVec.ofInt w head)
    (htail : m 27 = BitVec.ofInt w tail) (hb : m 33 = BitVec.ofInt w b)
    (hcoeff : m 34 = BitVec.ofInt w coeff) (ha : m 39 = BitVec.ofInt w a)
    (hS : spaceTable+n ∈ S ∧ offsetTable+n ∈ S) :
    let dst : ℤ := selectorTraceAddress a b (n+1) base ⟨index,hi⟩
    let src : ℤ := (base+selectorTraceOffset a b n+tail : ℕ)
    let rank := selectorNextRank a head tail
    let advance := if head+1 < a then 12 else 15
    ∃ result, RunLoads P S (29*b+40+advance) ⟨e+24,m⟩ ⟨e,result⟩ ∧
      result 0 = BitVec.ofInt w (p+6+12*(b:ℤ)) ∧ result 20 = BitVec.ofInt w (stack+6) ∧
      SelectorStackData result stack (SelectorBuildTask.outputs n base (index+1) rank.1 rank.2).words ∧
      (selectorClearRecord dst).Loaded result p ∧
      (∀ i : Fin b, selectorRecordsLoaded result (p+6+12*(i.val:ℤ))
        (selectorMaddRecords temp (coeff+head*b+i.val) (src+i.val*selectorTraceSpace a b n) dst)) ∧
      (∀ x : ℤ, ((x < 0 ∨ 44 ≤ x) ∨ x ∈ [1,2,4,5,21,31,32,33,34,35,39,41,42]) → (x < stack ∨ stack+6 ≤ x) →
        (x < p ∨ p+6+12*(b:ℤ) ≤ x) → result x = m x) := by
  intro dst src rank advance
  have hpos : (0:ℤ) ≤ 2^(w-1) := by positivity
  have hp : 44 ≤ p := by omega
  have eSpace : (m 31 + m 23).toInt = spaceTable+n := by
    rw [hst,hn,← BitVec.ofInt_add,BitVec.toInt_ofInt_eq_self hw (by omega) hsp.2]
  have eOffset : (m 32 + m 23).toInt = offsetTable+n := by
    rw [hot,hn,← BitVec.ofInt_add,BitVec.toInt_ofInt_eq_self hw (by omega) hof.2]
  have hprep := RunLoads.regOps (S := S) selectorPrepareDepth (e+24) m hD.outDepth (by
    intro k hk dd r hop
    simp only [selectorPrepareDepth,List.length_cons,List.length_nil] at hk hop
    interval_cases k <;> simp at hop
    · obtain ⟨rfl,rfl⟩ := hop
      simpa [selectorPrepareDepth,SelectorRegisterOp.apply,eSpace] using hS.1
    · obtain ⟨rfl,rfl⟩ := hop
      simpa [selectorPrepareDepth,SelectorRegisterOp.apply,Function.update_apply,eOffset] using hS.2)
  let setup := selectorPrepareDepth.foldl SelectorRegisterOp.apply m
  obtain ⟨hs,ho,hf⟩ := selectorPrepareDepth_regs a b n spaceTable offsetTable m hw hsp hof
    hn hst hot hspace hoffset
  have hsetup (x : ℤ) (hx : x ≠ 28) (hy : x ≠ 29) (hz : x ≠ 30) : setup x = m x := hf x hx hy hz
  have hohlen : (selectorOutputHandler (e+28)).length = 51 := by
    simp [selectorOutputHandler,selectorPrepareOutput,selectorEmitDotProgram_length]
  obtain ⟨dot,hdotRun,hrp',hc,hm,hdframe⟩ := RunLoads.ofSegment (Q := fun result =>
      result 0 = BitVec.ofInt w (p+6+12*(b:ℤ)) ∧
      (selectorClearRecord dst).Loaded result p ∧
      (∀ i : Fin b, selectorRecordsLoaded result (p+6+12*(i.val:ℤ))
        (selectorMaddRecords temp (coeff+head*b+i.val)
          (src+i.val*selectorTraceSpace a b n) dst)) ∧
      ∀ x : ℤ, x ≠ 0 → x ≠ 3 → x ≠ 6 → x ≠ 7 → x ≠ 8 → x ≠ 9 →
        (x < p ∨ p+6+12*(b:ℤ) ≤ x) → result x = setup x)
    S hD.outHandler (selectorOutputHandler_noLoad (e+28)) (fun B A hB t => by
      obtain ⟨r,h1,h2⟩ := selectorOutputHandler_continue B A setup a b n base index head tail p temp coeff
        t hi hw (by omega) hend
        ((hsetup 0 (by decide) (by decide) (by decide)).trans hrp)
        ((hsetup 1 (by decide) (by decide) (by decide)).trans h₁)
        ((hsetup 2 (by decide) (by decide) (by decide)).trans h₂)
        (by rwa [hsetup 4 (by decide) (by decide) (by decide)])
        ((hsetup 5 (by decide) (by decide) (by decide)).trans htemp)
        ((hsetup 24 (by decide) (by decide) (by decide)).trans hbase)
        ((hsetup 25 (by decide) (by decide) (by decide)).trans hindex)
        ((hsetup 26 (by decide) (by decide) (by decide)).trans hhead)
        ((hsetup 27 (by decide) (by decide) (by decide)).trans htail) hs ho
        ((hsetup 33 (by decide) (by decide) (by decide)).trans hb)
        ((hsetup 34 (by decide) (by decide) (by decide)).trans hcoeff)
      refine ⟨r,?_,h2⟩
      rw [hB] at h1
      rw [hohlen]
      exact h1)
  have hsmall (x : ℤ) (hx : x < 44) (h0 : x ≠ 0) (h3 : x ≠ 3) (h6 : x ≠ 6) (h7 : x ≠ 7)
      (h8 : x ≠ 8) (h9 : x ≠ 9) (h28 : x ≠ 28) (h29 : x ≠ 29) (h30 : x ≠ 30) : dot x = m x :=
    (hdframe x h0 h3 h6 h7 h8 h9 (Or.inl (by omega))).trans (hsetup x h28 h29 h30)
  have m1 : dot 1 = 1 := (hsmall 1 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)).trans h₁
  have m2 : dot 2 = 0 := (hsmall 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)).trans h₂
  have m4 : (dot 4).toInt < 0 := by
    rw [hsmall 4 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact hjump
  have m39 : dot 39 = BitVec.ofInt w a := (hsmall 39 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)).trans ha
  have m25 := (hsmall 25 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide)).trans hindex
  have m26 := (hsmall 26 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide)).trans hhead
  have m27 := (hsmall 27 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide)).trans htail
  have hoalen : (selectorOutputAdvance (e+79)).length = 15 := by
    simp [selectorOutputAdvance,selectorPrepareCarry,selectorRankCarry,selectorCommitCarry]
  obtain ⟨carried,hcaRun,hidx,hhead',htail',hcframe⟩ := RunLoads.ofSegment (Q := fun result =>
      result 25 = BitVec.ofInt w ((index:ℤ)+1) ∧ result 26 = BitVec.ofInt w rank.1 ∧
      result 27 = BitVec.ofInt w rank.2 ∧
      ∀ x : ℤ, x ≠ 10 → x ≠ 11 → x ≠ 12 → x ≠ 13 → x ≠ 14 →
        x ≠ 25 → x ≠ 26 → x ≠ 27 → result x = dot x)
    (F := 8+(if head+1 < a then 4 else 7))
    S hD.outAdvance (selectorOutputAdvance_noLoad (e+79)) (fun B A hB t => by
      obtain ⟨r,h1,h2⟩ := selectorOutputAdvance_continue B A dot a index head tail t hw ha' hh m1 m2 m39
        m25 m26 m27
      refine ⟨r,?_,h2⟩
      rw [hB] at h1
      rw [hoalen]
      exact h1)
  have hcarried (x : ℤ) (hx₁ : x ≠ 10) (hx₂ : x ≠ 11) (hx₃ : x ≠ 12)
      (hx₄ : x ≠ 13) (hx₅ : x ≠ 14) (hx₆ : x ≠ 25) (hx₇ : x ≠ 26) (hx₈ : x ≠ 27) :
      carried x = dot x := hcframe x hx₁ hx₂ hx₃ hx₄ hx₅ hx₆ hx₇ hx₈
  have hfixed (x : ℤ) (hx : x = 20 ∨ x = 22 ∨ x = 23 ∨ x = 24) : carried x = m x := by
    rcases hx with h|h|h|h <;> subst x <;>
      (rw [hcarried _ (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide)]; exact hsmall _ (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide))
  let payload := (SelectorBuildTask.outputs n base (index+1) rank.1 rank.2).words
  have hfields : selectorStackTaskRegs.map carried = payload.map (fun x : ℕ => BitVec.ofInt w (x:ℤ)) := by
    simp [selectorStackTaskRegs,payload,SelectorBuildTask.words,hidx,hhead',htail',rank,
      hfixed 22 (by decide),hfixed 23 (by decide),hfixed 24 (by decide),htag,hn,hbase]
    norm_cast
  have hregs (r : ℤ) (hr : r ∈ selectorStackTaskRegs) : r < 44 ∧ r ≠ 20 := by
    simp [selectorStackTaskRegs] at hr
    rcases hr with h|h|h|h|h|h <;> omega
  have hc1 : carried 1 = 1 := (hcarried 1 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)).trans m1
  have hc4 : (carried 4).toInt < 0 := by
    rw [hcarried 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact m4
  have hcsp : carried 20 = BitVec.ofInt w stack := (hfixed 20 (by decide)).trans hsptr
  obtain ⟨hpush,hps,hpayload,hpframe⟩ := RunLoads.pushJump S selectorStackTaskRegs carried stack
    payload hD.outPush (by simpa [selectorStackTaskRegs] using hD.outJump) hw hstack
    (by simp [selectorStackTaskRegs]; omega) hregs hfields hcsp hc1 hc4
  let result := selectorPushWordsState carried stack selectorStackTaskRegs
  have hrecord (x : ℤ) (hx : p ≤ x) : result x = dot x := by
    exact (hpframe x (by omega) (Or.inr (by simp [selectorStackTaskRegs]; omega))).trans
      (hcarried x (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
  have hrp'' : result 0 = BitVec.ofInt w (p+6+12*(b:ℤ)) := by
    change selectorPushWordsState carried stack selectorStackTaskRegs 0 = _
    rw [hpframe 0 (by decide) (Or.inl (by omega)),hcarried 0 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact hrp'
  refine ⟨result,?_,hrp'',by simpa [selectorStackTaskRegs,result] using hps,hpayload,?_,?_,?_⟩
  · have := hprep.trans (hdotRun.trans (hcaRun.trans hpush))
    have hcost : selectorPrepareDepth.length+(29*b+23+(8+(if head+1 < a then 4 else 7)+
        (2*selectorStackTaskRegs.length+1))) = 29*b+40+advance := by
      simp only [advance,selectorPrepareDepth,selectorStackTaskRegs,List.length_cons,List.length_nil]
      split <;> omega
    rw [hcost] at this
    simpa [selectorPrepareDepth,hohlen,hoalen] using this
  · exact loaded_transfer hc (fun x hx _ => hrecord x hx)
  · intro i j
    exact loaded_transfer (hm i j) (fun x hx _ => hrecord x (by
      have hi : (0:ℤ) ≤ i.val := by positivity
      have hj : (0:ℤ) ≤ j.val := by positivity
      omega))
  · intro x hx hs' hr
    have hx' : x ≠ 0 ∧ x ≠ 3 ∧ x ≠ 6 ∧ x ≠ 7 ∧ x ≠ 8 ∧ x ≠ 9 ∧
        x ≠ 10 ∧ x ≠ 11 ∧ x ≠ 12 ∧ x ≠ 13 ∧ x ≠ 14 ∧ x ≠ 20 ∧
        x ≠ 25 ∧ x ≠ 26 ∧ x ≠ 27 ∧ x ≠ 28 ∧ x ≠ 29 ∧ x ≠ 30 := by
      simp at hx
      rcases hx with h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> omega
    exact (hpframe x (by omega) (by simpa [selectorStackTaskRegs] using hs')).trans
      ((hcarried x (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega)).trans
        ((hdframe x (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hr).trans
          (hsetup x (by omega) (by omega) (by omega))))

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_C2L_Eval` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# C2L-eval sub-skeleton: loads of the transform evaluator

`selectorTransformEvaluator e` (265 instructions) is

* `selectorTransformInit e` (46 instructions, no load): depth tables, registers, first frame;
* `selectorTraversalDriver (e+46)` (189 instructions): the record generator. Its loads are the
  stack pops (`[c.stack, c.records)`) and the depth-table reads (`c.power+n`, `c.space+n`,
  `c.offset+n`, `n < c.depth`);
* three register operations (no load);
* `selectorInterpreter (e+238)` (27 instructions): reads the record stream
  (`[c.records, c.records+6*len)`) and the two sources of each record.

Parts (each proved in its own file):
* `H2C2LEvalGen`     — generator loads (`FrontierH2_C2L_Eval_Gen.lean`);
* `H2C2LEvalInterp`  — interpreter loads (`FrontierH2_C2L_Eval_Interp.lean`);
* `H2C2LEvalSources` — sources of the generated records lie in `h2EvalRegion`
  (`FrontierH2_C2L_Eval_Sources.lean`).

`frontierH2_C2L_eval_of_parts` assembles them (init by `RunLoads.ofSegment`, the generator's
exact run by `steps_ofSegment` on `SelectorGeneratorConfig.generate`); the final theorem
`frontierH2_C2L_eval_done` is in `FrontierH2_C2L_Eval_Done.lean`.
-/

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam

/-- Generator: every load of the record generator reads a stack cell or a depth-table cell. -/
def H2C2LEvalGen : Prop :=
  ∀ {w a b : ℕ} (c : SelectorGeneratorConfig w a b) (weight : Fin a → Fin b → ℤ)
    (P : List EndStatement.Instr) (e : ℕ) (m : ℤ → BitVec w) (base inputBase inputStride : ℕ)
    (S : Set ℤ), CodeAt P e (selectorTraversalDriver e) →
    SelectorStackLoaded m c.stack (c.initialTasks base inputBase inputStride) →
    c.Registers m → c.Tables m → m 0 = BitVec.ofInt w c.records →
    c.records+6*(1+2*(b:ℤ))*(SelectorBuildTask.visitFuel a b c.depth) < (2:ℤ)^(w-1) →
    Set.Ico c.stack c.records ⊆ S →
    (∀ n : ℕ, n < c.depth → c.power+n ∈ S ∧ c.space+n ∈ S ∧ c.offset+n ∈ S) →
    OracleWordLoadsIn P S (c.generatorFuel weight base inputBase inputStride) ⟨e,m⟩

/-- Interpreter: every load reads a record word or a record source. -/
def H2C2LEvalInterp : Prop :=
  ∀ {w : ℕ} (P : List EndStatement.Instr) (pc : ℕ) (records : List SelectorRecord)
    (m : ℤ → BitVec w) (p : ℤ) (S : Set ℤ), CodeAt P pc (selectorInterpreter pc) →
    0 < w → 12 ≤ p → p+6*(records.length : ℤ) < (2 : ℤ)^(w-1) →
    m 0 = BitVec.ofInt w p → m 1 = 1 → m 2 = BitVec.ofInt w (-(records.length : ℤ)) →
    (m 3).toInt < 0 → (∀ r ∈ records, r.Fits w) → selectorRecordsLoaded m p records →
    (∀ r ∈ records, ¬(p ≤ r.dst ∧ r.dst < p+6*(records.length : ℤ))) →
    Set.Ico p (p+6*(records.length : ℤ)) ⊆ S → (∀ r ∈ records, r.left ∈ S ∧ r.right ∈ S) →
    OracleWordLoadsIn P S (26*records.length+2) ⟨pc,m⟩

/-- Sources: both sources of every generated record lie in the evaluator region. -/
def H2C2LEvalSources : Prop :=
  ∀ {w a b : ℕ} (c : SelectorGeneratorConfig w a b) (fp : SelectorTransformFootprint c)
    (weight : Fin a → Fin b → ℤ) (base inputBase inputStride : ℕ),
    (fp.workLo ≤ base ∧ base+selectorTraceSpace a b c.depth ≤ fp.workHi) →
    (fp.inputLo ≤ inputBase ∧ selectorInputLimit b c.depth inputBase inputStride < fp.inputHi) →
    ∀ r ∈ c.generatedRecords weight base inputBase inputStride,
      r.left ∈ h2EvalRegion c fp ∧ r.right ∈ h2EvalRegion c fp

/-! ## Static facts -/

set_option maxRecDepth 100000 in
theorem selectorTransformInit_noLoad (e : ℕ) :
    ∀ i j, EndStatement.Instr.load i j ∉ selectorTransformInit e :=
  noLoad_of_all (by rfl)

/-- The emission makes at most `1+2b` records per visited task. -/
theorem selectorTraversalEmission_length_le {a b : ℕ} {O : Type} (weight : Fin a → Fin b → ℤ)
    (emit : SelectorBuildTask → List O) (K : ℕ) (hK : ∀ task, (emit task).length ≤ K) :
    ∀ (budget : ℕ) (tasks : List SelectorBuildTask),
      (selectorTraversalEmission weight emit budget tasks).length ≤ K*budget := by
  intro budget
  induction budget with
  | zero => intro tasks; simp [selectorTraversalEmission]
  | succ n ih =>
    intro tasks
    cases tasks with
    | nil => simp [selectorTraversalEmission]
    | cons task rest =>
      simp only [selectorTraversalEmission,List.length_append]
      have h₁ := hK task
      have h₂ := ih ((task.step weight).2++rest)
      rw [Nat.mul_succ]
      omega

theorem generatedRecords_length_le {w a b : ℕ} (c : SelectorGeneratorConfig w a b)
    (weight : Fin a → Fin b → ℤ) (base inputBase inputStride : ℕ) :
    (c.generatedRecords weight base inputBase inputStride).length ≤
      (1+2*b)*SelectorBuildTask.visitFuel a b c.depth :=
  selectorTraversalEmission_length_le weight c.emit (1+2*b) c.emit_length_le _ _

/-! ## Assembly -/

private def evalRegs : List SelectorRegisterOp := [.add 0 44 2, .add 3 4 2, .add 2 45 2]

private theorem selectorTransformEvaluator_split (e : ℕ) :
    selectorTransformEvaluator e = selectorTransformInit e ++ selectorTraversalDriver (e+46) ++
      evalRegs.map SelectorRegisterOp.instr ++ selectorInterpreter (e+46+192) := by
  simp only [selectorTransformEvaluator,List.append_assoc]
  rfl

theorem frontierH2_C2L_eval_of_parts (hG : H2C2LEvalGen) (hI : H2C2LEvalInterp)
    (hSrc : H2C2LEvalSources) : H2C2LEval := by
  intro w a b c layout fp weight before after m base inputBase inputStride input args hreserve
    hzero hwork hinput _hin _hcoeff
  set e := before.length with he
  set P := before ++ selectorTransformEvaluator e ++ after with hP
  set S := h2Low ∪ h2EvalRegion c fp with hS
  have hw := c.wordWidth
  have hlow := c.stackLow
  have hhigh := c.stackHigh
  have hPower := layout.powerLow
  have hSpace := layout.spaceStart
  have hOffset := layout.offsetStart
  have hStackStart := layout.stackStart
  have hnonneg : 0 ≤ 6*(1+2*(b:ℤ))*(SelectorBuildTask.visitFuel a b c.depth) := by positivity
  have hrec : c.records < (2:ℤ)^(w-1) := by omega
  -- code positions
  have hEv : CodeAt P e (selectorTransformInit e ++ selectorTraversalDriver (e+46) ++
      evalRegs.map SelectorRegisterOp.instr ++ selectorInterpreter (e+46+192)) := by
    rw [← selectorTransformEvaluator_split]
    exact codeAt_mid before _ after
  have hInitCode : CodeAt P e (selectorTransformInit e) := hEv.left.left.left
  have hDrvCode : CodeAt P (e+46) (selectorTraversalDriver (e+46)) := by
    simpa [selectorTransformInit_length] using hEv.left.left.right
  have hRegCode : CodeAt P (e+46+189) (evalRegs.map SelectorRegisterOp.instr) := by
    simpa [selectorTransformInit_length,selectorTraversalDriver_length,Nat.add_assoc] using
      hEv.left.right
  have hIntCode : CodeAt P (e+46+192) (selectorInterpreter (e+46+192)) := by
    simpa [selectorTransformInit_length,selectorTraversalDriver_length,evalRegs,Nat.add_assoc]
      using hEv.right
  -- initialization
  have hstk : c.stack+6 < (2:ℤ)^(w-1) := by omega
  obtain ⟨mid,hRunInit,hStack',hRegs,hTables,hCursor,hBase,hCount⟩ :=
    RunLoads.ofSegment (Q := fun next =>
      SelectorStackLoaded next c.stack (c.initialTasks base inputBase inputStride) ∧
      c.Registers next ∧ c.Tables next ∧ next 0 = BitVec.ofInt w c.records ∧
      next 44 = BitVec.ofInt w c.records ∧
      next 45 = BitVec.ofInt w (-(SelectorGeneratorConfig.recordCount a b c.depth:ℤ)))
      S hInitCode (selectorTransformInit_noLoad e) (fun B A hB t => by
        obtain ⟨next,h1,h2,h3,h4,h5,h6,h7,-⟩ :=
          selectorTransformInit_continue c layout B A m base inputBase inputStride t args hstk hzero
        refine ⟨next,?_,h2,h3,h4,h5,h6,h7⟩
        rw [hB] at h1
        simpa [selectorTransformInit_length] using h1)
  -- generator
  have hStackS : Set.Ico c.stack c.records ⊆ S := by
    intro z hz
    refine Or.inr (Or.inl (Or.inr ?_))
    simp only [Set.mem_Ico] at hz ⊢
    omega
  have hTableS : ∀ n : ℕ, n < c.depth → c.power+n ∈ S ∧ c.space+n ∈ S ∧ c.offset+n ∈ S := by
    intro n hn
    have hn' : (n:ℤ) < c.depth := by exact_mod_cast hn
    refine ⟨Or.inr (Or.inl (Or.inl (Or.inr ?_))),Or.inr (Or.inl (Or.inl (Or.inr ?_))),
      Or.inr (Or.inl (Or.inl (Or.inr ?_)))⟩ <;> simp only [Set.mem_Ico] <;> omega
  have hGenLoads := hG c weight P (e+46) mid base inputBase inputStride S hDrvCode hStack' hRegs
    hTables hCursor hreserve hStackS hTableS
  set rs := c.generatedRecords weight base inputBase inputStride with hrs
  obtain ⟨generated,hGenSteps,⟨hState,hGenFrame⟩,-⟩ := steps_ofSegment (Q := fun next =>
      c.State [] rs next ∧ (∀ x : ℤ, (x < 0 ∨ 44 ≤ x) → (x < c.stack ∨
        c.records+6*(1+2*(b:ℤ))*(SelectorBuildTask.visitFuel a b c.depth) ≤ x) → next x = mid x))
    hDrvCode (fun B A hB t => by
      obtain ⟨next,h1,h2,h3⟩ := SelectorGeneratorConfig.generate c weight B A mid base inputBase
        inputStride t hStack' hRegs hTables hCursor hreserve
      refine ⟨next,?_,h2,h3⟩
      rw [hB] at h1
      simpa [selectorTraversalDriver_length] using h1)
  -- register preparation
  have hRegRun := RunLoads.regOps_noLoad S evalRegs (e+46+189) generated hRegCode (by
    intro op hop d r
    simp [evalRegs] at hop
    rcases hop with rfl|rfl|rfl <;> simp)
  set ready := evalRegs.foldl SelectorRegisterOp.apply generated with hready
  have hz : generated 2 = 0 := hState.registers 2 0 (by simp [SelectorGeneratorConfig.fixed])
  have hReady (x : ℤ) (h0 : x ≠ 0) (h2 : x ≠ 2) (h3 : x ≠ 3) : ready x = generated x := by
    simp [hready,evalRegs,SelectorRegisterOp.apply,h0,h2,h3]
  have hm44 : generated 44 = BitVec.ofInt w c.records :=
    (hGenFrame 44 (Or.inr le_rfl) (Or.inl (by omega))).trans hBase
  have hm45 : generated 45 = BitVec.ofInt w (-(rs.length:ℤ)) := by
    rw [hrs,c.generatedRecords_length]
    exact (hGenFrame 45 (Or.inr (by omega)) (Or.inl (by omega))).trans hCount
  have hr0 : ready 0 = BitVec.ofInt w c.records := by
    simp [hready,evalRegs,SelectorRegisterOp.apply,hz,hm44]
  have hr2 : ready 2 = BitVec.ofInt w (-(rs.length:ℤ)) := by
    simp [hready,evalRegs,SelectorRegisterOp.apply,hz,hm45]
  have hr1 : ready 1 = 1 := (hReady 1 (by decide) (by decide) (by decide)).trans
    (hState.registers 1 1 (by simp [SelectorGeneratorConfig.fixed]))
  have hr3 : (ready 3).toInt < 0 := by
    have hpos : (0:ℤ) < 2^(w-1) := by positivity
    have h4 := hState.registers 4 (-1) (by simp [SelectorGeneratorConfig.fixed])
    have : ready 3 = generated 4 := by simp [hready,evalRegs,SelectorRegisterOp.apply,hz]
    rw [this,h4,BitVec.toInt_ofInt_eq_self (by omega) (by omega) (by omega)]
    decide
  have hzs : c.zero < c.stack := by omega
  obtain ⟨-,hrecord,-⟩ := fp.initial_admissible weight base inputBase inputStride hzero.1 hzs hrec
    hwork hinput
  have hend : c.records+6*(rs.length:ℤ) < (2:ℤ)^(w-1) := by
    simpa [SelectorGeneratorConfig.cursor,SelectorGeneratorConfig.pending] using hState.reserve
  have hstream : selectorRecordsLoaded ready c.records rs := by
    intro i
    have h := hState.loaded i
    unfold SelectorRecord.Loaded at h ⊢
    have hi : (0:ℤ) ≤ i.val := by positivity
    rw [hReady _ (by omega) (by omega) (by omega),hReady (c.records+6*i.val+1) (by omega) (by omega)
      (by omega),hReady (c.records+6*i.val+2) (by omega) (by omega) (by omega),
      hReady (c.records+6*i.val+3) (by omega) (by omega) (by omega),
      hReady (c.records+6*i.val+4) (by omega) (by omega) (by omega),
      hReady (c.records+6*i.val+5) (by omega) (by omega) (by omega)]
    exact h
  have hcount := generatedRecords_length_le c weight base inputBase inputStride
  have hRecS : Set.Ico c.records (c.records+6*(rs.length:ℤ)) ⊆ S := by
    intro z hz
    have hc : (rs.length:ℤ) ≤ (1+2*(b:ℤ))*(SelectorBuildTask.visitFuel a b c.depth) := by
      exact_mod_cast hcount
    refine Or.inr (Or.inl (Or.inr ?_))
    simp only [Set.mem_Ico] at hz ⊢
    constructor
    · omega
    · nlinarith
  have hIntLoads := hI P (e+46+192) rs ready c.records S hIntCode (by omega) (by omega) hend hr0 hr1
    hr2 hr3 (fun r hr => (hrecord r hr).1)
    hstream (fun r hr h => (not_le.mpr (hrecord r hr).2) h.1) hRecS
    (fun r hr => ⟨Or.inr (hSrc c fp weight base inputBase inputStride hwork hinput r hr).1,
      Or.inr (hSrc c fp weight base inputBase inputStride hwork hinput r hr).2⟩)
  -- composition
  have h₁ := hRunInit.2.trans hRunInit.1 (hGenLoads.trans hGenSteps
    (hRegRun.2.trans hRegRun.1 (by simpa [evalRegs,Nat.add_assoc] using hIntLoads)))
  have hFuel : 15*c.depth+32+(c.generatorFuel weight base inputBase inputStride+
      (evalRegs.length+(26*rs.length+2))) = selectorTransformFuel c weight base inputBase inputStride := by
    simp only [selectorTransformFuel,evalRegs,List.length_cons,List.length_nil,hrs,
      c.generatedRecords_length]
    omega
  rw [← hFuel]
  simpa [selectorTransformInit_length,selectorTraversalDriver_length,Nat.add_assoc] using h₁

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_C2L_Eval_Gen` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# C2L-eval part `H2C2LEvalGen`: loads of the record generator

Exact-run (`RunLoads`) replay of `SelectorTraversalLoop` (`*_loaded`) and of
`SelectorGeneratorConfig.step/finish/generate`, with the load sites of every step:
stack pops in `[c.stack, c.records)` and depth-table reads at `c.power+n`, `c.space+n`,
`c.offset+n` (`n < c.depth`).
-/

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam

set_option linter.unusedSimpArgs false

variable {w : ℕ} {P : List EndStatement.Instr} {e : ℕ}

theorem drv_fetch_loaded (S : Set ℤ) (hD : DrvCode P e)
    (m : ℤ → BitVec w) (stack : ℤ) (task : SelectorBuildTask) (rest : List SelectorBuildTask)
    (hw : 3 ≤ w) (hbase : 44 ≤ stack)
    (hfit : stack+6*(rest.length:ℤ)+6 < (2:ℤ)^(w-1))
    (h₁ : m 1 = 1) (hs : m 21 = BitVec.ofInt w stack)
    (hstack : SelectorStackLoaded m stack (task::rest))
    (hS : Set.Ico (stack+6*(rest.length:ℤ)) (stack+6*(rest.length:ℤ)+6) ⊆ S) :
    ∃ next, RunLoads P S task.fetchCost ⟨e,m⟩ ⟨task.handler e,next⟩ ∧
      SelectorStackLoaded next stack rest ∧
      SelectorStackData (fun x => next (22+x)) 0 task.words ∧
      (∀ x : ℤ, x ≠ 20 → x ≠ 28 → (x < 22 ∨ 28 ≤ x) → next x = m x) := by
  obtain ⟨hp,hr,ht⟩ := selectorStackLoaded_split m stack task rest hstack
  let addr := stack+6*(rest.length:ℤ)
  have htag : m (addr+6-6) = BitVec.ofInt w task.tag.val := by
    have h := ht ⟨0, by rw [SelectorBuildTask.words_length]; decide⟩
    have he : task.words.get ⟨0, by rw [SelectorBuildTask.words_length]; decide⟩ = task.tag.val := by
      cases task <;> rfl
    rw [he] at h
    simpa [addr] using h
  obtain ⟨next,he,hp',hdata,hframe⟩ := drv_fetch_run S hD m stack
    (addr+6) task.tag hw hbase (by dsimp [addr]; omega) hfit h₁ hs hp htag
    (by intro z hz; apply hS; simp only [Set.mem_Ico] at hz ⊢; dsimp [addr] at hz; omega)
  refine ⟨next,?_,⟨?_,?_⟩,?_,hframe⟩
  · cases task <;> simpa [SelectorBuildTask.tag,SelectorBuildTask.fetchCost,SelectorBuildTask.handler] using he
  · simpa [addr] using hp'
  · intro i
    have hx : 44 ≤ stack+(i.val:ℤ) := by omega
    exact (hframe _ (by omega) (by omega) (Or.inr (by omega))).trans (hr i)
  · intro i
    let j : Fin 6 := i.cast task.words_length
    have hv := hdata j
    have hw' := ht i
    have haddr : addr+6-6+(j.val:ℤ) = stack+6*(rest.length:ℤ)+i.val := by simp [addr,j]
    rw [haddr] at hv
    simpa [j] using hv.trans hw'

theorem drv_enter_loaded {a b : ℕ} (weight : Fin a → Fin b → ℤ) (S : Set ℤ) (hD : DrvCode P e)
    (m : ℤ → BitVec w)
    (stack : ℤ) (n base ib stride : ℕ) (rest : List SelectorBuildTask)
    (hw : 3 ≤ w) (hbase : 44 ≤ stack)
    (hfit : stack+6*(rest.length:ℤ)+12 < (2:ℤ)^(w-1))
    (hnfit : (n:ℤ) < (2:ℤ)^(w-1))
    (h₁ : m 1 = 1) (h₂ : m 2 = 0) (hs : m 21 = BitVec.ofInt w stack)
    (hjump : (m 4).toInt < 0) (htag : m 41 = 2)
    (hstack : SelectorStackLoaded m stack (.visit (n+1) base ib stride::rest))
    (hS : Set.Ico (stack+6*(rest.length:ℤ)) (stack+6*(rest.length:ℤ)+6) ⊆ S) :
    let fresh := ((SelectorBuildTask.visit (n+1) base ib stride).step weight).2
    ∃ next, RunLoads P S 44 ⟨e,m⟩ ⟨e,next⟩ ∧
      SelectorStackLoaded next stack (fresh++rest) ∧
      (∀ x : ℤ, ((x < 0 ∨ 44 ≤ x) ∨ x ∈ [0,1,2,4,5,21,31,32,33,34,35,39,41,42]) →
        (x < stack ∨ stack+6*(rest.length:ℤ)+12 ≤ x) → next x = m x) := by
  let task := SelectorBuildTask.visit (n+1) base ib stride
  let p := stack+6*(rest.length:ℤ)
  obtain ⟨mid,hf,hm,hd,hframe⟩ := drv_fetch_loaded S hD m stack
    task rest hw hbase (by omega) h₁ hs hstack hS
  have hm1 : mid 1 = 1 := (hframe 1 (by decide) (by decide) (Or.inl (by decide))).trans h₁
  have hm2 : mid 2 = 0 := (hframe 2 (by decide) (by decide) (Or.inl (by decide))).trans h₂
  have hj : (mid 4).toInt < 0 := by
    rw [hframe 4 (by decide) (by decide) (Or.inl (by decide))]
    exact hjump
  have ht : mid 41 = 2 := (hframe 41 (by decide) (by decide) (Or.inr (by decide))).trans htag
  have hd23 : mid 23 = BitVec.ofInt w (n+1:ℕ) := hd ⟨1,by rw [task.words_length]; decide⟩
  have hd24 : mid 24 = BitVec.ofInt w base := hd ⟨2,by rw [task.words_length]; decide⟩
  have hd25 : mid 25 = BitVec.ofInt w ib := hd ⟨3,by rw [task.words_length]; decide⟩
  have hd26 : mid 26 = BitVec.ofInt w stride := hd ⟨4,by rw [task.words_length]; decide⟩
  obtain ⟨next,he,hptr,hpayload,hend⟩ := drv_enter_run S hD mid
    n base ib stride p (by omega) (by dsimp [p]; omega) hfit hnfit
    hm.1 hm1 hm2 hj ht hd23 hd24 hd25 hd26
  let fresh := ((SelectorBuildTask.visit (n+1) base ib stride).step weight).2
  have hpush : SelectorStackData next p (selectorStackWords fresh) := by
    change SelectorStackData next p ((SelectorBuildTask.outputs n base 0 0 0).words ++
      (SelectorBuildTask.children n base ib stride 0).words)
    exact hpayload
  refine ⟨next,?_,?_,?_⟩
  · exact (hf.trans he).cast_count rfl
  · apply selectorStackLoaded_replace next stack fresh rest
    · exact hptr
    · apply selectorStackData_transport stack _ hm.2
      intro x hxl hxh
      rw [selectorStackWords_length] at hxh
      exact hend x (by omega) (by omega) (by omega) (Or.inl (by dsimp [p]; push_cast at hxh; omega))
    · exact hpush
  · intro x hx ho
    have h : x ≠ 20 ∧ x ≠ 23 ∧ x ≠ 28 ∧ (x < 22 ∨ 28 ≤ x) := by
      simp at hx
      rcases hx with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> omega
    exact (hend x (by omega) (by omega) (by omega) (by dsimp [p]; omega)).trans
      (hframe x (by omega) (by omega) h.2.2.2)

theorem drv_child_loaded {a b : ℕ} (weight : Fin a → Fin b → ℤ) (S : Set ℤ) (hD : DrvCode P e)
    (m : ℤ → BitVec w)
    (stack spaceTable offsetTable : ℤ) (n base ib stride digit : ℕ) (rest : List SelectorBuildTask)
    (hw : 3 ≤ w) (hbase : 44 ≤ stack)
    (hfit : stack+6*(rest.length:ℤ)+12 < (2:ℤ)^(w-1))
    (hdigit : digit < b) (hbfit : (b:ℤ) ≤ (2:ℤ)^(w-1))
    (hsp : 44 ≤ spaceTable+n ∧ spaceTable+n < (2:ℤ)^(w-1))
    (hof : 44 ≤ offsetTable+n ∧ offsetTable+n < (2:ℤ)^(w-1))
    (hst : m 31 = BitVec.ofInt w spaceTable) (hot : m 32 = BitVec.ofInt w offsetTable)
    (hspace : m (spaceTable+n) = BitVec.ofInt w (selectorTraceSpace a b n))
    (hoffset : m (offsetTable+n) = BitVec.ofInt w (selectorTraceOffset a b n))
    (h₁ : m 1 = 1) (h₂ : m 2 = 0) (hs : m 21 = BitVec.ofInt w stack)
    (hjump : (m 4).toInt < 0) (hb : m 33 = BitVec.ofInt w b)
    (hstack : SelectorStackLoaded m stack (.children n base ib stride digit::rest))
    (hS : Set.Ico (stack+6*(rest.length:ℤ)) (stack+6*(rest.length:ℤ)+6) ⊆ S)
    (hT : spaceTable+n ∈ S ∧ offsetTable+n ∈ S) :
    let fresh := ((SelectorBuildTask.children n base ib stride digit).step weight).2
    ∃ next, RunLoads P S 55 ⟨e,m⟩ ⟨e,next⟩ ∧
      SelectorStackLoaded next stack (fresh++rest) ∧
      (∀ x : ℤ, ((x < 0 ∨ 44 ≤ x) ∨ x ∈ [0,1,2,4,5,21,31,32,33,34,35,39,41,42]) →
        (x < stack ∨ stack+6*(rest.length:ℤ)+12 ≤ x) → next x = m x) := by
  let task := SelectorBuildTask.children n base ib stride digit
  let p := stack+6*(rest.length:ℤ)
  obtain ⟨mid,hf,hm,hd,hframe⟩ := drv_fetch_loaded S hD m stack
    task rest hw hbase (by omega) h₁ hs hstack hS
  have hm1 : mid 1 = 1 := (hframe 1 (by decide) (by decide) (Or.inl (by decide))).trans h₁
  have hm2 : mid 2 = 0 := (hframe 2 (by decide) (by decide) (Or.inl (by decide))).trans h₂
  have hj : (mid 4).toInt < 0 := by
    rw [hframe 4 (by decide) (by decide) (Or.inl (by decide))]
    exact hjump
  have hm31 : mid 31 = BitVec.ofInt w spaceTable :=
    (hframe 31 (by decide) (by decide) (Or.inr (by decide))).trans hst
  have hm32 : mid 32 = BitVec.ofInt w offsetTable :=
    (hframe 32 (by decide) (by decide) (Or.inr (by decide))).trans hot
  have hm33 : mid 33 = BitVec.ofInt w b := (hframe 33 (by decide) (by decide) (Or.inr (by decide))).trans hb
  have hd22 : mid 22 = 1 := hd ⟨0,by rw [task.words_length]; decide⟩
  have hd23 : mid 23 = BitVec.ofInt w n := hd ⟨1,by rw [task.words_length]; decide⟩
  have hd24 : mid 24 = BitVec.ofInt w base := hd ⟨2,by rw [task.words_length]; decide⟩
  have hd25 : mid 25 = BitVec.ofInt w ib := hd ⟨3,by rw [task.words_length]; decide⟩
  have hd26 : mid 26 = BitVec.ofInt w stride := hd ⟨4,by rw [task.words_length]; decide⟩
  have hd27 : mid 27 = BitVec.ofInt w digit := hd ⟨5,by rw [task.words_length]; decide⟩
  obtain ⟨next,he,hptr,hpayload,hend⟩ := drv_child_run S hD mid
    a b n base ib stride digit p spaceTable offsetTable (by omega) (by dsimp [p]; omega)
    hfit hdigit hbfit ⟨by omega,hsp.2⟩ ⟨by omega,hof.2⟩ hm31 hm32
    ((hframe _ (by omega) (by omega) (Or.inr (by omega))).trans hspace)
    ((hframe _ (by omega) (by omega) (Or.inr (by omega))).trans hoffset)
    hm.1 hm1 hm2 hj hd22 hm33 hd23 hd24 hd25 hd26 hd27 hT
  let fresh := ((SelectorBuildTask.children n base ib stride digit).step weight).2
  have hfresh : fresh = [.visit n (selectorTraceChildBase a b n base ⟨digit,hdigit⟩)
        (ib+stride*digit) (stride*b), .children n base ib stride (digit+1)] := by
    simp [fresh,SelectorBuildTask.step,hdigit]
  have hpush : SelectorStackData next p (selectorStackWords fresh) := by
    rw [hfresh]
    exact hpayload
  refine ⟨next,(hf.trans he).cast_count rfl,?_,?_⟩
  · apply selectorStackLoaded_replace next stack fresh rest
    · rwa [hfresh]
    · apply selectorStackData_transport stack _ hm.2
      intro x hxl hxh
      rw [selectorStackWords_length] at hxh
      exact hend x (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (Or.inl (by dsimp [p]; push_cast at hxh; omega))
    · exact hpush
  · intro x hx ho
    have h : x ≠ 20 ∧ x ≠ 27 ∧ x ≠ 28 ∧ x ≠ 29 ∧ x ≠ 30 ∧ x ≠ 36 ∧ x ≠ 37 ∧ x ≠ 38 ∧
        (x < 22 ∨ 28 ≤ x) := by
      simp at hx
      rcases hx with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> omega
    exact (hend x (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by dsimp [p]; omega)).trans (hframe x (by omega) (by omega) h.2.2.2.2.2.2.2.2)

theorem drv_leaf_loaded (S : Set ℤ) (hD : DrvCode P e)
    (m : ℤ → BitVec w) (stack p zero : ℤ) (base ib stride : ℕ) (rest : List SelectorBuildTask)
    (hw : 3 ≤ w) (hbase : 44 ≤ stack)
    (hfit : stack+6*(rest.length:ℤ)+6 ≤ p) (hend : p+6 < (2:ℤ)^(w-1))
    (h₁ : m 1 = 1) (h₂ : m 2 = 0) (hs : m 21 = BitVec.ofInt w stack)
    (hjump : (m 4).toInt < 0) (hp : m 0 = BitVec.ofInt w p) (hz : m 35 = BitVec.ofInt w zero)
    (hstack : SelectorStackLoaded m stack (.visit 0 base ib stride::rest))
    (hS : Set.Ico (stack+6*(rest.length:ℤ)) (stack+6*(rest.length:ℤ)+6) ⊆ S) :
    ∃ next, RunLoads P S 34 ⟨e,m⟩ ⟨e,next⟩ ∧
      SelectorStackLoaded next stack rest ∧
      next 0 = BitVec.ofInt w (p+6) ∧
      (selectorLeafRecord base ib zero).Loaded next p ∧
      (∀ x : ℤ, ((x < 0 ∨ 44 ≤ x) ∨ x ∈ [1,2,4,5,21,31,32,33,34,35,39,41,42]) →
        (x < p ∨ p+6 ≤ x) → next x = m x) := by
  let task := SelectorBuildTask.visit 0 base ib stride
  obtain ⟨mid,hf,hm,hd,hframe⟩ := drv_fetch_loaded S hD m stack
    task rest hw hbase (by omega) h₁ hs hstack hS
  have hm1 : mid 1 = 1 := (hframe 1 (by decide) (by decide) (Or.inl (by decide))).trans h₁
  have hm2 : mid 2 = 0 := (hframe 2 (by decide) (by decide) (Or.inl (by decide))).trans h₂
  have hj : (mid 4).toInt < 0 := by
    rw [hframe 4 (by decide) (by decide) (Or.inl (by decide))]
    exact hjump
  have hm0 : mid 0 = BitVec.ofInt w p := (hframe 0 (by decide) (by decide) (Or.inl (by decide))).trans hp
  have hm35 : mid 35 = BitVec.ofInt w zero := (hframe 35 (by decide) (by decide) (Or.inr (by decide))).trans hz
  have hd23 : mid 23 = 0 := hd ⟨1,by rw [task.words_length]; decide⟩
  have hd24 : mid 24 = BitVec.ofInt w base := hd ⟨2,by rw [task.words_length]; decide⟩
  have hd25 : mid 25 = BitVec.ofInt w ib := hd ⟨3,by rw [task.words_length]; decide⟩
  obtain ⟨next,he,hptr,hrec,hend'⟩ := drv_leaf_run S hD mid p base ib zero
    (by omega) (by omega) hend hm0 hm1 hm2 hj hd23 hd24 hd25 hm35
  refine ⟨next,(hf.trans he).cast_count rfl,⟨?_,?_⟩,hptr,hrec,?_⟩
  · rw [hend' 20 (by decide) (by decide) (by decide) (by decide) (by decide) (Or.inl (by omega))]
    exact hm.1
  · apply selectorStackData_transport stack _ hm.2
    intro x hxl hxh
    rw [selectorStackWords_length] at hxh
    have hxp : x < p := by push_cast at hxh; omega
    exact hend' x (by omega) (by omega) (by omega) (by omega) (by omega) (Or.inl hxp)
  · intro x hx ho
    have h : x ≠ 0 ∧ x ≠ 7 ∧ x ≠ 8 ∧ x ≠ 10 ∧ x ≠ 20 ∧ x ≠ 28 ∧ (x < 22 ∨ 28 ≤ x) := by
      simp at hx
      rcases hx with h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> omega
    exact (hend' x (by omega) (by omega) (by omega) (by omega) (by omega) ho).trans
      (hframe x (by omega) (by omega) h.2.2.2.2.2.2)

theorem drv_endChildren_loaded {a b : ℕ} (weight : Fin a → Fin b → ℤ) (S : Set ℤ) (hD : DrvCode P e)
    (m : ℤ → BitVec w) (stack : ℤ) (n base ib stride digit : ℕ) (rest : List SelectorBuildTask)
    (hw : 3 ≤ w) (hbase : 44 ≤ stack)
    (hfit : stack+6*(rest.length:ℤ)+6 < (2:ℤ)^(w-1))
    (hdigit : b ≤ digit) (hdfit : (digit:ℤ)-b < (2:ℤ)^(w-1))
    (h₁ : m 1 = 1) (hs : m 21 = BitVec.ofInt w stack)
    (hjump : (m 4).toInt < 0) (hb : m 33 = BitVec.ofInt w b)
    (hstack : SelectorStackLoaded m stack (.children n base ib stride digit::rest))
    (hS : Set.Ico (stack+6*(rest.length:ℤ)) (stack+6*(rest.length:ℤ)+6) ⊆ S) :
    ∃ next, RunLoads P S 21 ⟨e,m⟩ ⟨e,next⟩ ∧
      SelectorStackLoaded next stack (((SelectorBuildTask.children n base ib stride digit).step weight).2++rest) ∧
      (∀ x : ℤ, ((x < 0 ∨ 44 ≤ x) ∨ x ∈ [0,1,2,4,5,21,31,32,33,34,35,39,41,42]) → next x = m x) := by
  let task := SelectorBuildTask.children n base ib stride digit
  obtain ⟨mid,hf,hm,hd,hframe⟩ := drv_fetch_loaded S hD m stack
    task rest hw hbase hfit h₁ hs hstack hS
  have hj : (mid 4).toInt < 0 := by
    rw [hframe 4 (by decide) (by decide) (Or.inl (by decide))]
    exact hjump
  have hm33 : mid 33 = BitVec.ofInt w b := (hframe 33 (by decide) (by decide) (Or.inr (by decide))).trans hb
  have hd27 : mid 27 = BitVec.ofInt w digit := hd ⟨5,by rw [task.words_length]; decide⟩
  have he := drv_endChildren_run S hD mid b digit (by omega) hdigit hdfit hj hm33 hd27
  let next := Function.update mid 28 (BitVec.ofInt w ((digit:ℤ)-b))
  have hn : ¬digit < b := by omega
  refine ⟨next,(hf.trans he).cast_count rfl,?_,?_⟩
  · simp only [SelectorBuildTask.step,hn]
    refine ⟨hm.1,?_⟩
    apply selectorStackData_transport stack _ hm.2
    intro x hxl _
    exact Function.update_of_ne (by omega) _ _
  · intro x hx
    have hx' : x ≠ 20 ∧ x ≠ 28 ∧ (x < 22 ∨ 28 ≤ x) := by
      simp at hx
      rcases hx with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> omega
    exact (Function.update_of_ne hx'.2.1 _ _).trans (hframe x hx'.1 hx'.2.1 hx'.2.2)

theorem drv_outputGate_loaded {a : ℕ} (S : Set ℤ) (hD : DrvCode P e)
    (m : ℤ → BitVec w)
    (stack powTable : ℤ) (n base index head tail : ℕ) (rest : List SelectorBuildTask)
    (hw : 3 ≤ w) (hbase : 44 ≤ stack)
    (hfit : stack+6*(rest.length:ℤ)+6 < (2:ℤ)^(w-1))
    (hpf : 44 ≤ powTable+n ∧ powTable+n < (2:ℤ)^(w-1))
    (hlo : -((2:ℤ)^(w-1)) ≤ (index:ℤ)-(a^(n+1):ℕ))
    (hhi : (index:ℤ)-(a^(n+1):ℕ) < (2:ℤ)^(w-1))
    (h₁ : m 1 = 1) (hs : m 21 = BitVec.ofInt w stack)
    (hjump : (m 4).toInt < 0) (hpt : m 42 = BitVec.ofInt w powTable)
    (hpow : m (powTable+n) = BitVec.ofInt w (a^(n+1):ℕ))
    (hstack : SelectorStackLoaded m stack (.outputs n base index head tail::rest))
    (hS : Set.Ico (stack+6*(rest.length:ℤ)) (stack+6*(rest.length:ℤ)+6) ⊆ S)
    (hT : powTable+n ∈ S) :
    let target := if index < a^(n+1) then e+24 else e
    let cost := if index < a^(n+1) then 22 else 23
    ∃ next, RunLoads P S cost ⟨e,m⟩ ⟨target,next⟩ ∧
      SelectorStackLoaded next stack rest ∧
      SelectorStackData (fun x => next (22+x)) 0 (SelectorBuildTask.outputs n base index head tail).words ∧
      (∀ x : ℤ, ((x < 0 ∨ 44 ≤ x) ∨ x ∈ [0,1,2,4,5,21,31,32,33,34,35,39,41,42]) → next x = m x) := by
  let task := SelectorBuildTask.outputs n base index head tail
  obtain ⟨mid,hf,hm,hd,hframe⟩ := drv_fetch_loaded S hD m stack
    task rest hw hbase hfit h₁ hs hstack hS
  have hj : (mid 4).toInt < 0 := by
    rw [hframe 4 (by decide) (by decide) (Or.inl (by decide))]
    exact hjump
  have hm42 : mid 42 = BitVec.ofInt w powTable :=
    (hframe 42 (by decide) (by decide) (Or.inr (by decide))).trans hpt
  have hd23 : mid 23 = BitVec.ofInt w n := hd ⟨1,by rw [task.words_length]; decide⟩
  have hd25 : mid 25 = BitVec.ofInt w index := hd ⟨3,by rw [task.words_length]; decide⟩
  have he := drv_outputGate_run S hD mid a n index powTable
    (by omega) ⟨by omega,hpf.2⟩ hlo hhi hj hd23 hd25 hm42
    ((hframe _ (by omega) (by omega) (Or.inr (by omega))).trans hpow) hT
  let next := Function.update (Function.update mid 43 (BitVec.ofInt w (a^(n+1):ℕ)))
    28 (BitVec.ofInt w ((index:ℤ)-(a^(n+1):ℕ)))
  have hn (x : ℤ) (h28 : x ≠ 28) (h43 : x ≠ 43) : next x = mid x := by
    simp [next,h28,h43]
  refine ⟨next,?_,⟨?_,?_⟩,?_,?_⟩
  · have := hf.trans he
    by_cases hi : index < a^(n+1)
    · simp only [hi,ite_true] at this ⊢
      exact this.cast_count rfl
    · simp only [hi,ite_false] at this ⊢
      exact this.cast_count rfl
  · rw [hn 20 (by decide) (by decide)]
    exact hm.1
  · apply selectorStackData_transport stack _ hm.2
    intro x hxl _
    exact hn x (by omega) (by omega)
  · intro i
    have hi : (i.val:ℤ) < 6 := by
      have hh : i.val < 6 := by simpa only [SelectorBuildTask.words_length] using i.isLt
      exact_mod_cast hh
    exact (hn _ (by omega) (by omega)).trans (hd i)
  · intro x hx
    have hx' : x ≠ 20 ∧ x ≠ 28 ∧ x ≠ 43 ∧ (x < 22 ∨ 28 ≤ x) := by
      simp at hx
      rcases hx with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> omega
    exact (hn x hx'.2.1 hx'.2.2.1).trans (hframe x hx'.1 hx'.2.1 hx'.2.2.2)

theorem drv_outputLive_loaded {a b : ℕ} (weight : Fin a → Fin b → ℤ) (S : Set ℤ) (hD : DrvCode P e)
    (m : ℤ → BitVec w)
    (stack p temp coeff powTable spaceTable offsetTable : ℤ)
    (n base index head tail : ℕ) (rest : List SelectorBuildTask)
    (hw : 3 ≤ w) (hbase : 44 ≤ stack)
    (hfit : stack+6*(rest.length:ℤ)+6 ≤ p)
    (hend : p+6+12*(b:ℤ) < (2:ℤ)^(w-1))
    (hi : index < a^(n+1)) (hh : head < a)
    (ha' : (a:ℤ) ≤ (2:ℤ)^(w-1)) (hpowfit : (a^(n+1):ℕ) ≤ (2:ℤ)^(w-1))
    (hpf : 44 ≤ powTable+n ∧ powTable+n < (2:ℤ)^(w-1))
    (hsp : 44 ≤ spaceTable+n ∧ spaceTable+n < (2:ℤ)^(w-1))
    (hof : 44 ≤ offsetTable+n ∧ offsetTable+n < (2:ℤ)^(w-1))
    (hpt : m 42 = BitVec.ofInt w powTable) (hst : m 31 = BitVec.ofInt w spaceTable)
    (hot : m 32 = BitVec.ofInt w offsetTable)
    (hpow : m (powTable+n) = BitVec.ofInt w (a^(n+1):ℕ))
    (hspace : m (spaceTable+n) = BitVec.ofInt w (selectorTraceSpace a b n))
    (hoffset : m (offsetTable+n) = BitVec.ofInt w (selectorTraceOffset a b n))
    (h₁ : m 1 = 1) (h₂ : m 2 = 0) (hs : m 21 = BitVec.ofInt w stack)
    (hjump : (m 4).toInt < 0) (hrp : m 0 = BitVec.ofInt w p) (htemp : m 5 = BitVec.ofInt w temp)
    (hc : m 34 = BitVec.ofInt w coeff) (hb : m 33 = BitVec.ofInt w b) (ha : m 39 = BitVec.ofInt w a)
    (hstack : SelectorStackLoaded m stack (.outputs n base index head tail::rest))
    (hS : Set.Ico (stack+6*(rest.length:ℤ)) (stack+6*(rest.length:ℤ)+6) ⊆ S)
    (hT : powTable+n ∈ S ∧ spaceTable+n ∈ S ∧ offsetTable+n ∈ S) :
    let task := SelectorBuildTask.outputs n base index head tail
    let dst : ℤ := selectorTraceAddress a b (n+1) base ⟨index,hi⟩
    let src : ℤ := (base+selectorTraceOffset a b n+tail : ℕ)
    ∃ next, RunLoads P S (selectorTraversalStepCost a b task) ⟨e,m⟩ ⟨e,next⟩ ∧
      SelectorStackLoaded next stack ((task.step weight).2++rest) ∧
      next 0 = BitVec.ofInt w (p+6+12*(b:ℤ)) ∧
      (selectorClearRecord dst).Loaded next p ∧
      (∀ i : Fin b, selectorRecordsLoaded next (p+6+12*(i.val:ℤ))
        (selectorMaddRecords temp (coeff+head*b+i.val) (src+i.val*selectorTraceSpace a b n) dst)) ∧
      (∀ x : ℤ, ((x < 0 ∨ 44 ≤ x) ∨ x ∈ [1,2,4,5,21,31,32,33,34,35,39,41,42]) →
        (x < stack ∨ stack+6*(rest.length:ℤ)+6 ≤ x) →
        (x < p ∨ p+6+12*(b:ℤ) ≤ x) → next x = m x) := by
  let task := SelectorBuildTask.outputs n base index head tail
  let advance := if head+1 < a then 12 else 15
  let pStack := stack+6*(rest.length:ℤ)
  have hlt : (index:ℤ) < (a^(n+1):ℕ) := by exact_mod_cast hi
  have hpos : (0:ℤ) < 2^(w-1) := by positivity
  obtain ⟨mid,hf,hm,hd,hframe⟩ := drv_outputGate_loaded S hD m
    stack powTable n base index head tail rest hw hbase (by omega) hpf
    (by omega) (by omega) h₁ hs hjump hpt hpow hstack hS hT.1
  have hj : (mid 4).toInt < 0 := by rw [hframe 4 (Or.inr (by decide))]; exact hjump
  have hd22 : mid 22 = 2 := hd ⟨0,by rw [task.words_length]; decide⟩
  have hd23 : mid 23 = BitVec.ofInt w n := hd ⟨1,by rw [task.words_length]; decide⟩
  have hd24 : mid 24 = BitVec.ofInt w base := hd ⟨2,by rw [task.words_length]; decide⟩
  have hd25 : mid 25 = BitVec.ofInt w index := hd ⟨3,by rw [task.words_length]; decide⟩
  have hd26 : mid 26 = BitVec.ofInt w head := hd ⟨4,by rw [task.words_length]; decide⟩
  have hd27 : mid 27 = BitVec.ofInt w tail := hd ⟨5,by rw [task.words_length]; decide⟩
  obtain ⟨next,he,hpr,hs',hdata,hclear,hterms,hfr⟩ :=
    drv_outputLive_run S hD mid a b n base index head tail p pStack temp
      coeff spaceTable offsetTable hi hh (by omega) ha' (by dsimp [pStack]; omega) hfit hend
      ⟨by omega,hsp.2⟩ ⟨by omega,hof.2⟩
      ((hframe 31 (Or.inr (by decide))).trans hst) ((hframe 32 (Or.inr (by decide))).trans hot)
      ((hframe _ (Or.inl (Or.inr hsp.1))).trans hspace) ((hframe _ (Or.inl (Or.inr hof.1))).trans hoffset)
      ((hframe 0 (Or.inr (by decide))).trans hrp) hm.1
      ((hframe 1 (Or.inr (by decide))).trans h₁) ((hframe 2 (Or.inr (by decide))).trans h₂) hj
      ((hframe 5 (Or.inr (by decide))).trans htemp) hd22 hd23 hd24 hd25 hd26 hd27
      ((hframe 33 (Or.inr (by decide))).trans hb) ((hframe 34 (Or.inr (by decide))).trans hc)
      ((hframe 39 (Or.inr (by decide))).trans ha) hT.2
  let fresh := (task.step weight).2
  have hfresh : fresh = [.outputs n base (index+1)
      (selectorNextRank a head tail).1 (selectorNextRank a head tail).2] := by
    simp [fresh,task,SelectorBuildTask.step,hi,hh]
  refine ⟨next,?_,?_,hpr,hclear,hterms,?_⟩
  · have hf' : RunLoads P S 22 ⟨e,m⟩ ⟨e+24,mid⟩ := by simpa [hi] using hf
    refine (hf'.trans he).cast_count ?_
    simp [task,selectorTraversalStepCost,hi]
    split <;> omega
  · apply selectorStackLoaded_replace next stack fresh rest
    · rwa [hfresh]
    · apply selectorStackData_transport stack _ hm.2
      intro x hxl hxh
      rw [selectorStackWords_length] at hxh
      have hxp : x < pStack := by dsimp [pStack]; push_cast at hxh; omega
      exact hfr x (Or.inl (by omega)) (Or.inl hxp) (Or.inl (by dsimp [pStack] at hxp; omega))
    · rw [hfresh]
      exact hdata
  · intro x hx hstack' hp'
    have hx' : (x < 0 ∨ 44 ≤ x) ∨ x ∈ [0,1,2,4,5,21,31,32,33,34,35,39,41,42] := by
      rcases hx with h|h
      · exact Or.inl h
      · exact Or.inr (List.mem_cons_of_mem _ h)
    exact (hfr x hx (by dsimp [pStack]; omega) hp').trans (hframe x hx')

theorem drv_endOutputs_loaded {a b : ℕ} (weight : Fin a → Fin b → ℤ) (S : Set ℤ) (hD : DrvCode P e)
    (m : ℤ → BitVec w)
    (stack powTable : ℤ) (n base index head tail : ℕ) (rest : List SelectorBuildTask)
    (hw : 3 ≤ w) (hbase : 44 ≤ stack)
    (hfit : stack+6*(rest.length:ℤ)+6 < (2:ℤ)^(w-1))
    (hpf : 44 ≤ powTable+n ∧ powTable+n < (2:ℤ)^(w-1))
    (hindex : a^(n+1) ≤ index) (hhi : (index:ℤ)-(a^(n+1):ℕ) < (2:ℤ)^(w-1))
    (h₁ : m 1 = 1) (hs : m 21 = BitVec.ofInt w stack)
    (hjump : (m 4).toInt < 0) (hpt : m 42 = BitVec.ofInt w powTable)
    (hpow : m (powTable+n) = BitVec.ofInt w (a^(n+1):ℕ))
    (hstack : SelectorStackLoaded m stack (.outputs n base index head tail::rest))
    (hS : Set.Ico (stack+6*(rest.length:ℤ)) (stack+6*(rest.length:ℤ)+6) ⊆ S)
    (hT : powTable+n ∈ S) :
    ∃ next, RunLoads P S 23 ⟨e,m⟩ ⟨e,next⟩ ∧
      SelectorStackLoaded next stack (((SelectorBuildTask.outputs n base index head tail).step weight).2++rest) ∧
      (∀ x : ℤ, ((x < 0 ∨ 44 ≤ x) ∨ x ∈ [0,1,2,4,5,21,31,32,33,34,35,39,41,42]) → next x = m x) := by
  have hpos : (0:ℤ) ≤ 2^(w-1) := by positivity
  have hini : ((a^(n+1):ℕ):ℤ) ≤ index := by exact_mod_cast hindex
  obtain ⟨next,he,hs',_,hf⟩ := drv_outputGate_loaded S hD m
    stack powTable n base index head tail rest hw hbase hfit hpf (by omega) hhi h₁ hs hjump hpt hpow hstack
    hS hT
  have hn : ¬index < a^(n+1) := by omega
  refine ⟨next,by simpa [hn] using he,?_,hf⟩
  simpa [SelectorBuildTask.step,hn] using hs'


/-! ## Generator steps -/

namespace GenRun

open SelectorGeneratorConfig

open private SelectorGeneratorConfig.State.next stable_register loaded_frame wordLimit_pos leftFit liveFit
  from Submission.M31

variable {a b : ℕ}

theorem step_run {c : SelectorGeneratorConfig w a b} {task : SelectorBuildTask}
    {rest : List SelectorBuildTask} {records : List SelectorRecord} {m : ℤ → BitVec w}
    (weight : Fin a → Fin b → ℤ) (S : Set ℤ) (hD : DrvCode P e)
    (hSS : Set.Ico c.stack c.records ⊆ S)
    (hST : ∀ n : ℕ, n < c.depth → c.power+n ∈ S ∧ c.space+n ∈ S ∧ c.offset+n ∈ S)
    (h : c.State (task::rest) records m) :
    ∃ next, c.State ((task.step weight).2++rest) (records++c.emit task) next ∧
      RunLoads P S (selectorTraversalStepCost a b task) ⟨e,m⟩ ⟨e,next⟩ := by
  let p := c.cursor records
  let Q := (2:ℤ)^(w-1)
  have hpos : 0 < Q := wordLimit_pos w
  have hp : c.records ≤ p := le_add_of_nonneg_right (by positivity)
  have hl := c.stackLow
  have hh := c.stackHigh
  have hw := c.wordWidth
  have hvalid := h.valid task List.mem_cons_self
  have hbounded := h.bounded task List.mem_cons_self
  have hr := h.registers
  have h1 : m 1 = 1 := hr 1 1 (by simp [fixed])
  have h2 : m 2 = 0 := hr 2 0 (by simp [fixed])
  have hj : (m 4).toInt < 0 := by
    rw [hr 4 (-1) (by simp [fixed]),BitVec.toInt_ofInt_eq_self (by omega)
      (show -Q ≤ -1 by omega) (show -1 < Q by omega)]
    decide
  have hs : m 21 = BitVec.ofInt w c.stack := hr 21 _ (by simp [fixed])
  have hb : m 33 = BitVec.ofInt w b := hr 33 _ (by simp [fixed])
  have hpow : m 42 = BitVec.ofInt w c.power := hr 42 _ (by simp [fixed])
  have hspace : m 31 = BitVec.ofInt w c.space := hr 31 _ (by simp [fixed])
  have hoffset : m 32 = BitVec.ofInt w c.offset := hr 32 _ (by simp [fixed])
  have hc : m 34 = BitVec.ofInt w c.coefficient := hr 34 _ (by simp [fixed])
  have ha : m 39 = BitVec.ofInt w a := hr 39 _ (by simp [fixed])
  have htemp : m 5 = BitVec.ofInt w c.temp := hr 5 _ (by simp [fixed])
  have hzero : m 35 = BitVec.ofInt w c.zero := hr 35 _ (by simp [fixed])
  have htag : m 41 = 2 := hr 41 2 (by simp [fixed])
  have hcharge : p+6+12*(b:ℤ) < Q := by
    have hr := h.reserve
    have he := selectorTraversalRemainingFuel_cons weight task rest hvalid
    have hn : 1 ≤ pending a b (task::rest) := by rw [pending,← he]; omega
    have hn' : 1 ≤ (pending a b (task::rest):ℤ) := by exact_mod_cast hn
    have hm := mul_le_mul_of_nonneg_left hn' (by positivity : 0 ≤ 6*(1+2*(b:ℤ)))
    simp only [mul_one] at hm
    change p+6*(1+2*(b:ℤ))*(pending a b (task::rest):ℤ) < Q at hr
    omega
  have hstackEnd : c.stack+6*(rest.length:ℤ)+6 ≤ c.records := by
    have hs' := selectorStackBudget_length h.stackBudget
    have hlen : ((task::rest).length:ℤ) ≤ 2*(c.depth:ℤ)+1 := by exact_mod_cast hs'
    simp only [List.length_cons,Nat.cast_add,Nat.cast_one] at hlen
    omega
  have hSf : Set.Ico (c.stack+6*(rest.length:ℤ)) (c.stack+6*(rest.length:ℤ)+6) ⊆ S := by
    intro z hz
    apply hSS
    simp only [Set.mem_Ico] at hz ⊢
    have h0 : (0:ℤ) ≤ 6*(rest.length:ℤ) := by positivity
    omega
  have htop : c.stack+6*(rest.length:ℤ)+6 < Q := by omega
  have hnextEnd : c.stack+6*(rest.length:ℤ)+6*((task.step weight).2.length:ℤ) ≤ c.records := by
    have hs' := selectorStackBudget_length (selectorStackBudget_step weight task rest h.stackBudget)
    have hlen : (((task.step weight).2++rest).length:ℤ) ≤ 2*(c.depth:ℤ)+1 := by exact_mod_cast hs'
    simp only [List.length_append,Nat.cast_add] at hlen
    omega
  have hf (x : ℤ)
      (hx : x ∈ ([1,2,4,5,21,31,32,33,34,35,39,41,42] : List ℤ) ∨
        44 ≤ x ∧ (x < c.stack ∨ c.records ≤ x)) :
      ((x < 0 ∨ 44 ≤ x) ∨ x ∈ ([1,2,4,5,21,31,32,33,34,35,39,41,42] : List ℤ)) ∧
      (x < c.stack ∨ c.records ≤ x) := by
    rcases hx with hx|⟨hx,hx'⟩
    · refine ⟨Or.inr hx,Or.inl ?_⟩
      simp at hx
      rcases hx with he|he|he|he|he|he|he|he|he|he|he|he|he <;> omega
    · exact ⟨Or.inl (Or.inr hx),hx'⟩
  have hfn (x : ℤ)
      (hx : (x < 0 ∨ 44 ≤ x) ∨ x ∈ ([1,2,4,5,21,31,32,33,34,35,39,41,42] : List ℤ)) :
      (x < 0 ∨ 44 ≤ x) ∨ x ∈ ([0,1,2,4,5,21,31,32,33,34,35,39,41,42] : List ℤ) :=
    hx.imp id (List.mem_cons_of_mem _)
  have hno (next : ℤ → BitVec w) (hemit : c.emit task = [])
      (hstack' : SelectorStackLoaded next c.stack ((task.step weight).2++rest))
      (hfr : ∀ x, ((x < 0 ∨ 44 ≤ x) ∨ x ∈ ([0,1,2,4,5,21,31,32,33,34,35,39,41,42] : List ℤ)) →
        (x < c.stack ∨ c.records ≤ x) → next x = m x) :
      c.State ((task.step weight).2++rest) (records++c.emit task) next := by
    apply SelectorGeneratorConfig.State.next weight h hstack'
    · rw [hemit]
      have hh0 := hfr 0 (Or.inr (by decide)) (Or.inl (by omega))
      simpa [hh0] using h.cursor
    · rw [hemit]
      intro i
      exact i.elim0
    · intro x hx _
      exact hfr x (hfn x (hf x hx).1) (hf x hx).2
  cases task with
  | visit n base ib stride =>
    cases n with
    | zero =>
      obtain ⟨next,he,hstack',hptr',hrec,hfr⟩ := drv_leaf_loaded S hD m
        c.stack p c.zero base ib stride rest hw hl (by omega) (by omega) h1 h2 hs hj h.cursor hzero h.stack hSf
      refine ⟨next,?_,he⟩
      apply SelectorGeneratorConfig.State.next weight h hstack'
      · exact hptr'
      · intro j
        fin_cases j
        change (selectorLeafRecord (base:ℤ) (ib:ℤ) c.zero).Loaded next (p+6*(0:ℤ))
        simpa only [mul_zero,add_zero] using hrec
      · intro x hx hxp
        exact hfr x (hf x hx).1 (Or.inl hxp)
    | succ n =>
      have hn : (n:ℤ) < Q := by
        have hnd : n < c.depth := hbounded
        have hnd' : (n:ℤ) < c.depth := by exact_mod_cast hnd
        exact hnd'.trans c.depthFit
      have hend : c.stack+6*(rest.length:ℤ)+12 ≤ c.records := hnextEnd
      obtain ⟨next,he,hstack',hfr⟩ := drv_enter_loaded weight S hD m
        c.stack n base ib stride rest hw hl (by omega) hn h1 h2 hs hj htag h.stack hSf
      refine ⟨next,hno next rfl hstack' ?_,he⟩
      intro x hx hx'
      exact hfr x hx (by omega)
  | children n base ib stride digit =>
    obtain ⟨hn,hd⟩ := hbounded
    by_cases hlt : digit < b
    · obtain ⟨_,hst,hot⟩ := h.tables n hn
      have hsa := c.spaceAddress n hn
      have hoa := c.offsetAddress n hn
      have hend : c.stack+6*(rest.length:ℤ)+12 ≤ c.records := by
        simpa [SelectorBuildTask.step,hlt] using hnextEnd
      obtain ⟨next,he,hstack',hfr⟩ := drv_child_loaded weight S hD m
        c.stack c.space c.offset n base ib stride digit rest hw hl (by omega) hlt c.baseFit
        ⟨hsa.1,by omega⟩ ⟨hoa.1,by omega⟩ hspace hoffset hst hot h1 h2 hs hj hb h.stack hSf
        ⟨(hST n hn).2.1,(hST n hn).2.2⟩
      refine ⟨next,hno next rfl hstack' ?_,?_⟩
      · intro x hx hx'
        exact hfr x hx (by omega)
      · exact he.cast_count (by simp [selectorTraversalStepCost,hlt])
    · have heq : digit = b := by omega
      obtain ⟨next,he,hstack',hfr⟩ := drv_endChildren_loaded weight S hD m
        c.stack n base ib stride digit rest hw hl htop (by omega) (by rw [heq]; omega) h1 hs hj hb h.stack hSf
      refine ⟨next,hno next rfl hstack' (fun x hx _ => hfr x hx),?_⟩
      exact he.cast_count (by simp [selectorTraversalStepCost,hlt])
  | outputs n base index head tail =>
    obtain ⟨hn,hi⟩ := hbounded
    obtain ⟨hpt,hst,hot⟩ := h.tables n hn
    have hpa := c.powerAddress n hn
    have hsa := c.spaceAddress n hn
    have hoa := c.offsetAddress n hn
    by_cases hlt : index < a^(n+1)
    · have hhead : head < a := hvalid.1
      have hafit : (a:ℤ) ≤ Q := (leftFit c).resolve_right (by omega)
      obtain ⟨next,he,hstack',hptr',hreset,hterms,hfr⟩ :=
        drv_outputLive_loaded weight S hD m c.stack p c.temp c.coefficient
          c.power c.space c.offset n base index head tail rest hw hl (by omega) hcharge
          hlt hhead hafit (liveFit c n hn) ⟨hpa.1,by omega⟩ ⟨hsa.1,by omega⟩ ⟨hoa.1,by omega⟩
          hpow hspace hoffset hpt hst hot h1 h2 hs hj h.cursor htemp hc hb ha h.stack hSf (hST n hn)
      refine ⟨next,?_,he⟩
      apply SelectorGeneratorConfig.State.next weight h hstack'
      · have hemit : (c.emit (.outputs n base index head tail)).length = 1+2*b := by
          simp [emit,hlt]
        rw [hemit]
        push_cast
        (convert hptr' using 2; ring)
      · simp only [emit,dif_pos hlt,dot]
        apply selectorPositionalDotRecords_loaded _ _ _ _ _ _ hreset
        intro j
        have hsrc : ((base+selectorTraceOffset a b n+tail+j.val*selectorTraceSpace a b n:ℕ):ℤ) =
            ((base+selectorTraceOffset a b n+tail:ℕ):ℤ)+j.val*selectorTraceSpace a b n := by
          push_cast
          ring
        simpa only [hsrc] using hterms j
      · intro x hx hxp
        exact hfr x (hf x hx).1 (by have h := (hf x hx).2; omega) (Or.inl hxp)
    · have heq : index = a^(n+1) := by omega
      obtain ⟨next,he,hstack',hfr⟩ := drv_endOutputs_loaded weight S hD m
        c.stack c.power n base index head tail rest hw hl htop ⟨hpa.1,by omega⟩
        (by omega) (by rw [heq]; omega) h1 hs hj hpow hpt h.stack hSf (hST n hn).1
      refine ⟨next,hno next (by simp [emit,hlt]) hstack' (fun x hx _ => hfr x hx),?_⟩
      exact he.cast_count (by simp [selectorTraversalStepCost,hlt])

theorem finish_run {c : SelectorGeneratorConfig w a b} (S : Set ℤ) (hD : DrvCode P e)
    (records : List SelectorRecord) (m : ℤ → BitVec w) (h : c.State [] records m) :
    ∃ next, c.State [] records next ∧ RunLoads P S 3 ⟨e,m⟩ ⟨e+189,next⟩ := by
  let next := Function.update m 28 (0:BitVec w)
  have hw := c.wordWidth
  have hs : m 21 = BitVec.ofInt w c.stack := h.registers 21 _ (by simp [fixed])
  have hp : m 20 = BitVec.ofInt w c.stack := by simpa using h.stack.1
  have hj : (m 4).toInt < 0 := by
    have hpos : (0:ℤ) < 2^(w-1) := wordLimit_pos w
    rw [h.registers 4 (-1) (by simp [fixed]),
      BitVec.toInt_ofInt_eq_self (by omega) (by omega) (by omega)]
    decide
  have he := drv_empty_run S hD m c.stack (by omega) hs hp hj
  refine ⟨next,⟨⟨by simpa [next] using hp,fun i => i.elim0⟩,h.stackBudget,h.valid,h.bounded,?_,?_,?_,?_,
    h.reserve⟩,he⟩
  · intro x v hx
    have hh := stable_register hx
    have hn : x ≠ 28 := by
      simp at hh
      rcases hh with ht|ht|ht|ht|ht|ht|ht|ht|ht|ht|ht|ht|ht <;> omega
    exact (Function.update_of_ne hn _ _).trans (h.registers x v hx)
  · intro n hn
    obtain ⟨hp,hsp,ho⟩ := h.tables n hn
    have hpa := (c.powerAddress n hn).1
    have hsa := (c.spaceAddress n hn).1
    have hoa := (c.offsetAddress n hn).1
    exact ⟨(Function.update_of_ne (by omega) _ _).trans hp,
      (Function.update_of_ne (by omega) _ _).trans hsp,
      (Function.update_of_ne (by omega) _ _).trans ho⟩
  · exact (Function.update_of_ne (by decide : (0:ℤ) ≠ 28) _ _).trans h.cursor
  · apply loaded_frame c.records records h.loaded
    intro x hx _
    have hr := c.stackHigh
    have hl := c.stackLow
    exact Function.update_of_ne (by omega) _ _

end GenRun

theorem genLoop_run {a b : ℕ} {O : Type} (weight : Fin a → Fin b → ℤ) (S : Set ℤ)
    (State : List SelectorBuildTask → List O → (ℤ → BitVec w) → Prop)
    (emit : SelectorBuildTask → List O) (stepCost : SelectorBuildTask → ℕ)
    (hstep : ∀ task rest emitted m, State (task::rest) emitted m →
      ∃ next, State ((task.step weight).2++rest) (emitted++emit task) next ∧
        RunLoads P S (stepCost task) ⟨e,m⟩ ⟨e,next⟩)
    (hexit : ∀ emitted m, State [] emitted m →
      ∃ next, State [] emitted next ∧ RunLoads P S 3 ⟨e,m⟩ ⟨e+189,next⟩)
    (budget : ℕ) (tasks : List SelectorBuildTask) (emitted : List O)
    (m : ℤ → BitVec w) (hstart : State tasks emitted m)
    (hfin : (SelectorBuildTask.run weight budget tasks).2 = []) :
    ∃ next, State [] (emitted++selectorTraversalEmission weight emit budget tasks) next ∧
      RunLoads P S (selectorTraversalRunCost weight stepCost budget tasks) ⟨e,m⟩ ⟨e+189,next⟩ := by
  induction budget generalizing tasks emitted m with
  | zero =>
    have hnil : tasks = [] := hfin
    subst tasks
    obtain ⟨next,hs,he⟩ := hexit emitted m hstart
    exact ⟨next,by simpa [selectorTraversalEmission] using hs,he⟩
  | succ budget ih =>
    cases tasks with
    | nil =>
      obtain ⟨next,hs,he⟩ := hexit emitted m hstart
      exact ⟨next,by simpa [selectorTraversalEmission] using hs,he⟩
    | cons task rest =>
      obtain ⟨mid,hmid,he⟩ := hstep task rest emitted m hstart
      obtain ⟨next,hstate,hend⟩ := ih _ _ _ hmid hfin
      refine ⟨next,?_,?_⟩
      · simpa [selectorTraversalEmission,List.append_assoc] using hstate
      · exact (he.trans hend).cast_count (by simp [selectorTraversalRunCost])

theorem frontierH2_C2L_eval_gen_proof : H2C2LEvalGen := by
  intro w a b c weight P e m base inputBase inputStride S hcode hstack hregs htab hcursor hreserve hSS hST
  have hD := DrvCode.of hcode
  let tasks := c.initialTasks base inputBase inputStride
  let fuel := SelectorBuildTask.visitFuel a b c.depth
  have hvalid : ∀ task ∈ tasks, task.Valid a := by
    simp [tasks,SelectorGeneratorConfig.initialTasks,SelectorBuildTask.Valid]
  have hbound : ∀ task ∈ tasks, task.bounded a b c.depth := by
    simp [tasks,SelectorGeneratorConfig.initialTasks,SelectorBuildTask.bounded]
  have hm : c.State tasks [] m := by
    refine ⟨hstack,selectorStackBudget_start c.depth base inputBase inputStride,hvalid,hbound,hregs,htab,?_,?_,?_⟩
    · simpa [SelectorGeneratorConfig.cursor] using hcursor
    · intro i
      exact i.elim0
    · simpa [tasks,SelectorGeneratorConfig.initialTasks,SelectorGeneratorConfig.pending,
        SelectorGeneratorConfig.cursor,SelectorBuildTask.fuel] using hreserve
  have hp : SelectorGeneratorConfig.pending a b tasks ≤ fuel := by
    simp [tasks,SelectorGeneratorConfig.initialTasks,SelectorGeneratorConfig.pending,fuel,SelectorBuildTask.fuel]
  have hr := SelectorBuildTask.run_eq_reference weight c.positive tasks fuel hvalid hp
  have hf : (SelectorBuildTask.run weight fuel tasks).2 = [] := by
    rw [hr]
  obtain ⟨next,-,he⟩ := genLoop_run weight S c.State c.emit (selectorTraversalStepCost a b)
    (fun task rest rs st h => GenRun.step_run weight S hD hSS hST h)
    (fun rs st h => GenRun.finish_run S hD rs st h) fuel tasks [] m hm hf
  exact he.2

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_C2L_Eval_Interp` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# C2L-eval part `H2C2LEvalInterp`: loads of the record interpreter

Exact-run replay of `selectorInterpreter_continue`. Each iteration reads the six record words
through the cursor in cell 0 (`[p, p+6)`) and the two sources (`load 5 5`, `load 6 6`).
-/

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam

open private selectorStraightStep selectorRecordFields selectorRecordALU selectorRecordFields_fold
  selectorRecordReadState selectorInterpreterStep from Submission.M31

/-- Field reads `[load r 0, add 0 0 1]` through the cursor in cell 0 (unit in cell 1). -/
theorem OracleWordLoadsIn.relayCursor {w : ℕ} {P : List EndStatement.Instr} (R : List ℤ)
    (hR : ∀ r ∈ R, r ≠ 0 ∧ r ≠ 1) (pc : ℕ) (m : ℤ → BitVec w) (p : ℤ)
    (hcode : CodeAt P pc (R.flatMap fun r => [.load r 0, .add 0 0 1]))
    (hw : 0 < w) (hp : 0 ≤ p) (htop : p+R.length < (2 : ℤ)^(w-1))
    (h0 : m 0 = BitVec.ofInt w p) (h1 : m 1 = 1) :
    OracleWordLoadsIn P (Set.Ico p (p+R.length))
      (R.flatMap fun r => [EndStatement.Instr.load r 0, .add 0 0 1]).length ⟨pc,m⟩ := by
  induction R generalizing pc m p with
  | nil => exact OracleWordLoadsIn.zero _
  | cons r rs ih =>
    obtain ⟨⟨hr0,hr1⟩,hrs⟩ := List.forall_mem_cons.1 hR
    have hcode' : CodeAt P pc ([.load r 0, .add 0 0 1] ++
        rs.flatMap fun r => [EndStatement.Instr.load r 0, .add 0 0 1]) := by
      simpa using hcode
    have hpos : (0 : ℤ) < 2^(w-1) := by positivity
    have hget : (m 0).toInt = p := by
      rw [h0,BitVec.toInt_ofInt_eq_self hw (by simp at htop; omega) (by simp at htop; omega)]
    have hPair : OracleWordLoadsIn P (Set.Ico p (p+(r::rs).length)) 2 ⟨pc,m⟩ := by
      have := OracleWordLoadsIn.straight (S := Set.Ico p (p+(r::rs).length))
        [.load r 0, .add 0 0 1] pc m hcode'.left
        (by simp [Straight]) (fun k hk i j hij => by
          have hk' : k = 0 ∨ k = 1 := by simp at hk; omega
          rcases hk' with rfl | rfl
          · simp at hij
            obtain ⟨-,rfl⟩ := hij
            simp only [List.take_zero,effects_nil,hget]
            simp
          · simp at hij)
      simpa using this
    set m' := effects [EndStatement.Instr.load r 0, .add 0 0 1] m with hm'
    have hSteps : Steps P 2 ⟨pc,m⟩ ⟨pc+2,m'⟩ :=
      steps_straight [.load r 0, .add 0 0 1] pc m hcode'.left (by simp [Straight])
    have h0' : m' 0 = BitVec.ofInt w (p+1) := by
      simp [hm',effects,effect,hr0.symm,h0,hr1.symm,h1,BitVec.ofInt_add]
    have h1' : m' 1 = 1 := by
      simp [hm',effects,effect,Function.update_apply,hr1.symm,h1]
    have hRest := ih hrs (pc+2) m' (p+1) (by simpa using hcode'.right) (by omega)
      (by simp at htop ⊢; omega) h0' h1'
    have hAll := hPair.trans hSteps (hRest.mono (by
      intro z hz
      simp only [Set.mem_Ico,List.length_cons,Nat.cast_add,Nat.cast_one] at hz ⊢
      omega))
    have hLen : (List.flatMap (fun r => [EndStatement.Instr.load r 0, .add 0 0 1]) (r::rs)).length =
        2+(List.flatMap (fun r => [EndStatement.Instr.load r 0, .add 0 0 1]) rs).length := by
      simp; omega
    rw [hLen]
    exact hAll

private theorem fields_eq : selectorRecordFields =
    ([4,5,6,7,8,9] : List ℤ).flatMap (fun r => [EndStatement.Instr.load r 0, .add 0 0 1]) := rfl

private theorem effects_fields {w : ℕ} (m : ℤ → BitVec w) :
    effects selectorRecordFields m = selectorRecordFields.foldl selectorStraightStep m := rfl

private theorem effects_alu {w : ℕ} (m : ℤ → BitVec w) :
    effects selectorRecordALU m = selectorRecordALU.foldl selectorStraightStep m := rfl

private theorem body_eq : selectorInterpreterBody = selectorRecordFields ++ selectorRecordALU := rfl

private theorem step_eq {w : ℕ} (m : ℤ → BitVec w) :
    selectorInterpreterStep m =
      selectorRecordALU.foldl selectorStraightStep (selectorRecordFields.foldl selectorStraightStep m) := by
  show selectorInterpreterBody.foldl selectorStraightStep m = _
  rw [body_eq,List.foldl_append]

/-- One interpreter iteration (26 steps): branch, body, count, jump back. -/
theorem interp_iter_run {w : ℕ} {P : List EndStatement.Instr} (S : Set ℤ) {pc : ℕ}
    (hcode : CodeAt P pc (selectorInterpreter pc)) (r : SelectorRecord) (p : ℤ)
    (m : ℤ → BitVec w) (hw : 0 < w) (hf : r.Fits w)
    (hp : 12 ≤ p) (hp' : p+6 < (2 : ℤ)^(w-1))
    (hptr : m 0 = BitVec.ofInt w p) (hone : m 1 = 1) (hload : r.Loaded m p)
    (hc : (m 2).toInt < 0) (hj : ((selectorInterpreterStep m) 3).toInt < 0)
    (hS : Set.Ico p (p+6) ⊆ S) (hlr : r.left ∈ S ∧ r.right ∈ S) :
    RunLoads P S 26 ⟨pc,m⟩ ⟨pc,selectorInterpreterTick m⟩ := by
  have hpos : (0 : ℤ) < 2^(w-1) := by positivity
  have hcode' : CodeAt P pc ([.bltz 2 (pc+2), .bltz 3 (pc+27)] ++ selectorRecordFields ++
      (selectorRecordALU ++ [.add 2 2 1, .bltz 3 pc])) := by
    simpa [selectorInterpreter,body_eq,List.append_assoc] using hcode
  have hb0 : CodeAt P pc [.bltz 2 (pc+2)] := by
    have := hcode'.left.left
    exact this.left (l₂ := [.bltz 3 (pc+27)])
  have h1 := RunLoads.bltz_taken S hb0 hc
  -- fields
  have hF : CodeAt P (pc+2) selectorRecordFields := by simpa using codeAt_sub hcode'
  have hlenF : selectorRecordFields.length = 12 := by rw [fields_eq]; rfl
  have hFsteps := steps_straight selectorRecordFields (pc+2) m hF (by
    rw [fields_eq]; simp [Straight])
  have hFloads := OracleWordLoadsIn.relayCursor [4,5,6,7,8,9] (by simp) (pc+2) m p
    (by rw [← fields_eq]; exact hF) hw (by omega) (by simp; omega) hptr hone
  have hFrun : RunLoads P S 12 ⟨pc+2,m⟩ ⟨pc+2+12,selectorRecordReadState r p m⟩ := by
    have hmem : effects selectorRecordFields m = selectorRecordReadState r p m := by
      rw [effects_fields]
      exact selectorRecordFields_fold r p m hw hp hp' hptr hone hload
    rw [hmem,hlenF] at hFsteps
    refine ⟨hFsteps,?_⟩
    have := hFloads.mono (S' := S) (by
      intro z hz; apply hS; simp only [Set.mem_Ico] at hz ⊢; simp at hz; omega)
    simpa [fields_eq] using this
  -- ALU
  let rs := selectorRecordReadState r p m
  have hA : CodeAt P (pc+2+12) selectorRecordALU := by
    have := (codeAt_sub (A := [.bltz 2 (pc+2), .bltz 3 (pc+27)] ++ selectorRecordFields)
      (X := selectorRecordALU) (B := [.add 2 2 1, .bltz 3 pc])
      (by simpa [List.append_assoc] using hcode'))
    simpa [hlenF,Nat.add_assoc] using this
  have hdec (a : ℤ) (ha : 12 ≤ a) (ha' : a < (2 : ℤ)^(w-1)) : (BitVec.ofInt w a).toInt = a :=
    BitVec.toInt_ofInt_eq_self hw (by omega) ha'
  have h5 : rs 5 = BitVec.ofInt w r.left := by simp [rs,selectorRecordReadState]
  have h6 : rs 6 = BitVec.ofInt w r.right := by simp [rs,selectorRecordReadState]
  have hArun := runLoads_straight (S := S) selectorRecordALU (pc+2+12) rs hA
    (by simp [selectorRecordALU,Straight]) (by
      intro k hk i j hop
      simp only [selectorRecordALU,List.length_cons,List.length_nil] at hk
      interval_cases k <;> simp [selectorRecordALU] at hop
      · obtain ⟨rfl,rfl⟩ := hop
        simpa [effects,h5,hdec r.left hf.2.2.1 hf.2.2.2.1] using hlr.1
      · obtain ⟨rfl,rfl⟩ := hop
        simpa [selectorRecordALU,effects,effect,Function.update_apply,h6,hdec r.right hf.2.2.2.2.1 hf.2.2.2.2.2] using hlr.2)
  have hstep : effects selectorRecordALU rs = selectorInterpreterStep m := by
    rw [effects_alu,step_eq]
    congr 1
    exact (selectorRecordFields_fold r p m hw hp hp' hptr hone hload).symm
  rw [hstep] at hArun
  -- count and jump
  let s := selectorInterpreterStep m
  have hT : CodeAt P (pc+25) [.add 2 2 1, .bltz 3 pc] := by
    have := (codeAt_sub (A := [.bltz 2 (pc+2), .bltz 3 (pc+27)] ++ selectorRecordFields ++ selectorRecordALU)
      (X := [.add 2 2 1, .bltz 3 pc]) (B := []) (by simpa [List.append_assoc] using hcode'))
    simpa [hlenF,selectorRecordALU] using this
  have hT2 : CodeAt P (pc+25) ([.add 2 2 1] ++ [.bltz 3 pc]) := hT
  have hadd := runLoads_straight_noLoad (S := S) [.add 2 2 1] (pc+25) s hT2.left
    (by simp [Straight]) (by simp)
  have htick : effects [EndStatement.Instr.add 2 2 1] s = selectorInterpreterTick m := rfl
  rw [htick] at hadd
  have hj' : (selectorInterpreterTick m 3).toInt < 0 := by
    simpa [selectorInterpreterTick,Function.update_of_ne (by decide : (3:ℤ) ≠ 2)] using hj
  have hjmp := RunLoads.bltz_taken S (m := selectorInterpreterTick m) (by simpa using hT2.right) hj'
  have := h1.trans (hFrun.trans (hArun.trans (hadd.trans hjmp)))
  simpa [selectorRecordALU,Nat.add_assoc] using this

theorem interp_stop_run {w : ℕ} {P : List EndStatement.Instr} (S : Set ℤ) {pc : ℕ}
    (hcode : CodeAt P pc (selectorInterpreter pc)) (m : ℤ → BitVec w)
    (hc : 0 ≤ (m 2).toInt) (hj : (m 3).toInt < 0) :
    RunLoads P S 2 ⟨pc,m⟩ ⟨pc+27,m⟩ := by
  have hb : CodeAt P pc ([.bltz 2 (pc+2)] ++ [.bltz 3 (pc+27)]) := by
    have h' : CodeAt P pc ([.bltz 2 (pc+2), .bltz 3 (pc+27)] ++
        (selectorInterpreterBody ++ [.add 2 2 1, .bltz 3 pc])) := by
      simpa [selectorInterpreter,List.append_assoc] using hcode
    exact h'.left
  have h1 := RunLoads.bltz_next S hb.left (m := m) (by omega)
  have h2 := RunLoads.bltz_taken S (by simpa using hb.right) hj
  exact h1.trans h2

theorem frontierH2_C2L_eval_interp_proof : H2C2LEvalInterp := by
  intro w P pc records m p S hcode hw hp hend hptr hone hcount hjump hfit hloaded hdisjoint hS hsrc
  suffices h : ∃ next, RunLoads P S (26*records.length+2) ⟨pc,m⟩ ⟨pc+27,next⟩ by
    obtain ⟨_,h⟩ := h
    exact h.2
  induction records generalizing p m with
  | nil =>
    have hc : m 2 = 0 := by simpa using hcount
    have hcs : 0 ≤ (m 2).toInt := by simp [hc]
    exact ⟨m,by simpa using interp_stop_run S hcode m hcs hjump⟩
  | cons r rs ih =>
    let n := rs.length
    have hEnd : p+6*((n : ℤ)+1) < (2 : ℤ)^(w-1) := by
      simpa only [n,List.length_cons,Nat.cast_succ] using hend
    have hcnt : m 2 = BitVec.ofInt w (-((n : ℤ)+1)) := by
      simpa only [n,List.length_cons,Nat.cast_succ] using hcount
    have hcs : (m 2).toInt < 0 := by
      rw [hcnt, BitVec.toInt_ofInt_eq_self hw (by omega) (by omega)]
      omega
    have hf := hfit r List.mem_cons_self
    have hload : r.Loaded m p := by
      simpa [selectorRecordsLoaded] using hloaded ⟨0,Nat.succ_pos _⟩
    let next := selectorInterpreterTick m
    obtain ⟨hnext₀,hnext₁,hnext₂,hnext₃,hdata⟩ :=
      selectorInterpreterStep_spec r p m hw hf hp (by omega) hptr hone hload
    have hn (x : ℤ) (hx : x < 0 ∨ 12 ≤ x) : next x = r.apply m x := by
      simpa (disch := omega) only [next,selectorInterpreterTick,Function.update_of_ne] using hdata x hx
    have hptr' : next 0 = BitVec.ofInt w (p+6) := by
      simpa only [next,selectorInterpreterTick,Function.update_of_ne (by decide : (0 : ℤ) ≠ 2)] using hnext₀
    have hone' : next 1 = 1 := by
      simpa only [next,selectorInterpreterTick,Function.update_of_ne (by decide : (1 : ℤ) ≠ 2)] using hnext₁
    have hcount' : next 2 = BitVec.ofInt w (-(rs.length : ℤ)) := by
      simp only [next,selectorInterpreterTick,Function.update_self,hnext₂,hnext₁,hcnt]
      change BitVec.ofInt w (-((n : ℤ)+1)) + BitVec.ofInt w 1 = _
      rw [← BitVec.ofInt_add]
      congr 1
      simp only [n]
      omega
    have hjs : ((selectorInterpreterStep m) 3).toInt < 0 := by
      have h3 : selectorInterpreterStep m 3 = m 3 := hnext₃
      rwa [h3]
    have hjump' : (next 3).toInt < 0 := by
      simpa only [next,selectorInterpreterTick,Function.update_of_ne (by decide : (3 : ℤ) ≠ 2)] using hjs
    have hloaded' : selectorRecordsLoaded next (p+6) rs := by
      intro i
      let q := p+6+6*(i.val : ℤ)
      have hh : (rs.get i).Loaded m q := by
        have hi := hloaded i.succ
        change (rs.get i).Loaded m (p+6*((i.succ).val : ℤ)) at hi
        have he : p+6*((i.succ).val : ℤ) = q := by simp [q]; omega
        rwa [he] at hi
      have hframe (x : ℤ) (hx₁ : q ≤ x) (hx₂ : x < q+6) : next x = m x := by
        have hi := i.isLt
        have hi' : (i.val : ℤ) < n := by exact_mod_cast hi
        rw [hn x (by dsimp [q] at hx₁; omega)]
        apply Function.update_of_ne
        intro he
        have hm := hdisjoint r List.mem_cons_self
        simp only [List.length_cons,Nat.cast_succ] at hm
        dsimp [q,n] at *
        omega
      simpa (disch := omega) only [SelectorRecord.Loaded, hframe] using hh
    have hf' (r' : SelectorRecord) (hr' : r' ∈ rs) : r'.Fits w := hfit r' (by simp [hr'])
    have hdisjoint' (r' : SelectorRecord) (hr' : r' ∈ rs) :
        ¬(p+6 ≤ r'.dst ∧ r'.dst < (p+6)+6*(rs.length : ℤ)) := by
      have h := hdisjoint r' (by simp [hr'])
      simp only [List.length_cons,Nat.cast_succ] at h
      omega
    have hS' : Set.Ico (p+6) (p+6+6*(rs.length : ℤ)) ⊆ S := by
      intro z hz; apply hS; simp only [Set.mem_Ico,List.length_cons,Nat.cast_succ] at hz ⊢; omega
    have hS₀ : Set.Ico p (p+6) ⊆ S := by
      intro z hz; apply hS; simp only [Set.mem_Ico,List.length_cons,Nat.cast_succ] at hz ⊢
      have : (0:ℤ) ≤ n := by positivity
      omega
    have hsrc' : ∀ r' ∈ rs, r'.left ∈ S ∧ r'.right ∈ S := fun r' hr' => hsrc r' (by simp [hr'])
    have hiter := interp_iter_run S hcode r p m hw hf hp (by omega) hptr hone hload hcs hjs hS₀
      (hsrc r List.mem_cons_self)
    obtain ⟨fin,hrest⟩ := ih next (p+6) (by omega) (by dsimp [n] at hEnd; omega)
        hptr' hone' hcount' hjump' hf' hloaded' hdisjoint' hS' hsrc'
    exact ⟨fin,(hiter.trans hrest).cast_count (by simp; ring)⟩

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_C2L_Eval_Sources` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# C2L-eval part `H2C2LEvalSources`: record sources lie in `h2EvalRegion`

Membership version of `SelectorTransformFootprint.task_record_fits`: a leaf reads an input
cell and the zero cell; a node reset reads its destination (work area); a multiply-add reads a
coefficient, a work cell, its destination and the temporary cell.
-/

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam

open private SelectorWorkWithin selectorOutputSourceWithin selectorOutputDestWithin
  from Submission.M32

variable {w a b : ℕ}

private theorem task_record_sources {c : SelectorGeneratorConfig w a b}
    (fp : SelectorTransformFootprint c)
    (task : SelectorBuildTask) (hv : task.Valid a)
    (hw : SelectorTaskFootprint a b fp.workLo fp.workHi fp.inputLo fp.inputHi task)
    (r : SelectorRecord) (hr : r ∈ c.emit task) :
    r.left ∈ h2EvalRegion c fp ∧ r.right ∈ h2EvalRegion c fp := by
  have hWork (x : ℕ) (hl : fp.workLo ≤ x) (hh : x < fp.workHi) : (x:ℤ) ∈ h2EvalRegion c fp := by
    unfold h2EvalRegion
    refine Or.inl (Or.inl (Or.inl (Or.inr ⟨by exact_mod_cast hl,by exact_mod_cast hh⟩)))
  have hTemp : c.temp ∈ h2EvalRegion c fp := by
    unfold h2EvalRegion; exact Or.inr (by simp)
  have hZero : c.zero ∈ h2EvalRegion c fp := by
    unfold h2EvalRegion; exact Or.inr (by simp)
  cases task with
  | visit n base ib stride =>
    cases n with
    | zero =>
      have hr' : r = selectorLeafRecord base ib c.zero := by simpa [SelectorGeneratorConfig.emit] using hr
      subst r
      have hin : (ib:ℤ) ∈ h2EvalRegion c fp := by
        have h1 := hw.2.1
        have h2 : ib < fp.inputHi := by simpa [selectorInputLimit] using hw.2.2
        unfold h2EvalRegion
        exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨by exact_mod_cast h1,by exact_mod_cast h2⟩))))
      exact ⟨hin,hZero⟩
    | succ => simp [SelectorGeneratorConfig.emit] at hr
  | children => simp [SelectorGeneratorConfig.emit] at hr
  | outputs n base index head tail =>
    by_cases hi : index < a^(n+1)
    · let dest := selectorTraceAddress a b (n+1) base ⟨index,hi⟩
      have hDest := selectorOutputDestWithin (b := b) hi hw
      have hd := hWork dest hDest.1 hDest.2
      simp only [SelectorGeneratorConfig.emit,dif_pos hi,SelectorGeneratorConfig.dot,
        selectorPositionalDotRecords,List.mem_cons] at hr
      rcases hr with hr|hr
      · subst r
        exact ⟨hd,hd⟩
      · simp only [selectorPositionalMaddRecords,List.mem_flatten,List.mem_ofFn] at hr
        obtain ⟨_,⟨j,rfl⟩,hr⟩ := hr
        have hh : head < a := hv.1
        have hSrc := selectorOutputSourceWithin hi hh hv.2 hw j
        have hs := hWork _ hSrc.1 hSrc.2
        have hc : c.coefficient+(head:ℤ)*b+j.val ∈ h2EvalRegion c fp := by
          unfold h2EvalRegion
          exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨⟨head,hh⟩,j,rfl⟩))))
        simp only [selectorMaddRecords,List.mem_cons,List.mem_nil_iff,or_false] at hr
        rcases hr with hr|hr
        · subst r
          exact ⟨hc,by simpa using hs⟩
        · subst r
          exact ⟨hd,hTemp⟩
    · simp [SelectorGeneratorConfig.emit,hi] at hr

private theorem emission_sources {c : SelectorGeneratorConfig w a b}
    (fp : SelectorTransformFootprint c)
    (weight : Fin a → Fin b → ℤ) (budget : ℕ) (tasks : List SelectorBuildTask)
    (hv : ∀ task ∈ tasks, task.Valid a)
    (hw : ∀ task ∈ tasks, SelectorTaskFootprint a b fp.workLo fp.workHi fp.inputLo fp.inputHi task) :
    ∀ r ∈ selectorTraversalEmission weight c.emit budget tasks,
      r.left ∈ h2EvalRegion c fp ∧ r.right ∈ h2EvalRegion c fp := by
  induction budget generalizing tasks with
  | zero => simp [selectorTraversalEmission]
  | succ n ih =>
    cases tasks with
    | nil => simp [selectorTraversalEmission]
    | cons task rest =>
      intro r hr
      have hv' := hv task List.mem_cons_self
      have hw' := hw task List.mem_cons_self
      simp only [selectorTraversalEmission,List.mem_append] at hr
      rcases hr with hr|hr
      · exact task_record_sources fp task hv' hw' r hr
      · apply ih _ ?_ ?_ r hr
        · intro q hq
          rcases List.mem_append.mp hq with hq|hq
          · exact SelectorBuildTask.step_preserves_valid weight c.positive task hv' q hq
          · exact hv q (List.mem_cons_of_mem _ hq)
        · intro q hq
          rcases List.mem_append.mp hq with hq|hq
          · exact selectorTaskFootprint_step weight task hw' q hq
          · exact hw q (List.mem_cons_of_mem _ hq)

theorem frontierH2_C2L_eval_sources_proof : H2C2LEvalSources := by
  intro w a b c fp weight base inputBase inputStride hwork hinput
  apply emission_sources fp weight
  · simp [SelectorGeneratorConfig.initialTasks,SelectorBuildTask.Valid]
  · simp only [SelectorGeneratorConfig.initialTasks,List.mem_cons,List.mem_nil_iff,or_false,forall_eq]
    exact ⟨hwork,hinput⟩

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_C2L_Eval_Done` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# C2L-eval: the transform evaluator reads only `h2Low ∪ h2EvalRegion`
-/

namespace APSPResearch
namespace Frontier

theorem frontierH2_C2L_eval_done : type_of% @APSPResearch.Frontier.frontierH2_C2L_eval :=
  frontierH2_C2L_eval_of_parts frontierH2_C2L_eval_gen_proof frontierH2_C2L_eval_interp_proof
    frontierH2_C2L_eval_sources_proof

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_C3FoldParts` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / C3f: sub-skeleton of the fold loop `frontierH2_C3_fold`

The loop `h2FoldBody` (arguments `[hi, stage, width, zp]`, local 4 the counter `c`, local 5 the run
sum) adds staging cell `stage+c` to slab cell `hi+zl c`. A run is a maximal block of equal table
entries; since the table is nondecreasing, each slab cell gets exactly one flush (the last cell of
its run, where `c+1 = width` or `zl (c+1) ≠ zl c`).

The invariant before counter `c` (`h2c3fMem`, `h2c3fPend`): every slab cell `hi+z`, `z < slab`,
other than the current run's `hi+zl c`, holds `mem (hi+z)` plus its staging cells `c' < c`; the
current run's cell is untouched and the run sum holds the run's cells `c' < c`. At `c = width`
there is no current run.

| part | content | size |
|---|---|---|
| `h2c3f_step` (native) | one round of the loop body, from the invariant at `c` to the one at `c+1`, within `60` steps | S–M |
| `h2c3f_noFlush` (math) | `c+1 < width`, `zl (c+1) = zl c`: the run sum grows by `stage+c`, the memory is unchanged | S |
| `h2c3f_flush` (math) | otherwise: the run sum restarts at `0`, cell `hi+zl c` gains the whole run | S |
| `h2c3f_runBound` (math) | `|run sum + stage c| ≤ width·B` and the full-run identity | S |
| `h2c3f_init`, `h2c3f_final` (math) | the invariant at `0` is `mem`; at `width` it is the postcondition | S |

All parts are proved. The composition `frontierH2_C3_fold_of_parts` (file `FrontierH2_C3Fold`) runs the loop by
induction on the rounds left.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

/-! ## The loop and its invariant -/

/-- The body of the fold loop. -/
def h2c3fBody : Stmt :=
  .set 5 (v 5 +' M (v 1 +' v 4)) ;;
  .ite (v 4 +' k 1 <' v 2)
    (.ite (M (v 3 +' v 4 +' k 1) =' M (v 3 +' v 4)) .skip h2FoldFlush)
    h2FoldFlush ;;
  .set 4 (v 4 +' k 1)

theorem h2FoldBody_eq :
    h2FoldBody = (.set 4 (k 0) ;; .set 5 (k 0) ;; .while (v 4 <' v 2) h2c3fBody ;; .set 0 (k 0)) :=
  rfl

/-- The run sum before counter `c`: the staging cells `c' < c` of the current run. -/
def h2c3fPend (mem : ℕ → ℤ) (stage width : ℕ) (zl : ℕ → ℕ) (c : ℕ) : ℤ :=
  if c < width then ∑ c' ∈ (Finset.range c).filter (fun c' => zl c' = zl c), mem (stage+c') else 0

/-- The memory before counter `c`: every slab cell `hi+z` (`z < slab`) other than the current
run's has gained its staging cells `c' < c`. -/
def h2c3fMem (mem : ℕ → ℤ) (hi stage width slab : ℕ) (zl : ℕ → ℕ) (c : ℕ) : ℕ → ℤ := fun a =>
  if hi ≤ a ∧ a < hi+slab ∧ ¬ (c < width ∧ zl c = a-hi) then
    mem a+∑ c' ∈ (Finset.range c).filter (fun c' => zl c' = a-hi), mem (stage+c')
  else mem a

/-- The locals before counter `c` with run sum `pend`. -/
def h2c3fLoc (hi stage width zp c : ℕ) (pend : ℤ) : ℕ → ℤ :=
  Function.update (Function.update (frame [(hi : ℤ),stage,width,zp]) 4 (c : ℤ)) 5 pend

/-- The state before counter `c`. -/
def h2c3fState (mem : ℕ → ℤ) (hi stage width zp slab : ℕ) (zl : ℕ → ℕ) (c : ℕ) : State :=
  ⟨h2c3fLoc hi stage width zp c (h2c3fPend mem stage width zl c),
    h2c3fMem mem hi stage width slab zl c⟩

/-- The hypotheses of `frontierH2_C3_fold`, bundled. -/
structure H2C3FOk (lim : Limits) (mem : ℕ → ℤ) (live : Set ℤ) (hi stage width zp slab B : ℕ)
    (zl : ℕ → ℕ) : Prop where
  apart : hi+slab ≤ zp
  tab : zp+width ≤ stage
  fit : stage+width ≤ lim.space
  space : (lim.space : ℤ) ≤ lim.word
  hiLive : oracleLightDenseSpan live hi slab
  stageLive : oracleLightDenseSpan live stage width
  tabLive : oracleLightDenseSpan live zp width
  zlv : ∀ c < width, mem (zp+c) = zl c ∧ zl c < slab
  mono : ∀ c c', c ≤ c' → c' < width → zl c ≤ zl c'
  cell : ∀ c < width, |mem (stage+c)| ≤ (B : ℤ)
  bound : ((width*B : ℕ) : ℤ) ≤ lim.word
  word : ∀ z < slab, |mem (hi+z)+∑ c ∈ (Finset.range width).filter (fun c => zl c = z),
    mem (stage+c)| ≤ lim.word

/-! ## Math parts -/

/-- The run sum with the current cell. -/
private theorem h2c3f_pendSucc {mem : ℕ → ℤ} {stage width : ℕ} {zl : ℕ → ℕ} {c : ℕ} (hc : c < width) :
    h2c3fPend mem stage width zl c+mem (stage+c) =
      ∑ c' ∈ (Finset.range (c+1)).filter (fun c' => zl c' = zl c), mem (stage+c') := by
  rw [Finset.range_add_one, Finset.filter_insert, if_pos rfl,
    Finset.sum_insert (by simp), h2c3fPend, if_pos hc]
  ring

private theorem h2c3f_sumSucc (f : ℕ → ℤ) (zl : ℕ → ℕ) (c z : ℕ) (h : zl c ≠ z) :
    ∑ c' ∈ (Finset.range (c+1)).filter (fun c' => zl c' = z), f c' =
      ∑ c' ∈ (Finset.range c).filter (fun c' => zl c' = z), f c' := by
  rw [Finset.range_add_one, Finset.filter_insert, if_neg h]

private theorem h2c3f_sumEmpty (f : ℕ → ℤ) (zl : ℕ → ℕ) (n z : ℕ) (h : ∀ c' < n, zl c' < z) :
    ∑ c' ∈ (Finset.range n).filter (fun c' => zl c' = z), f c' = 0 := by
  apply Finset.sum_eq_zero
  intro c' hc'
  simp only [Finset.mem_filter, Finset.mem_range] at hc'
  have := h c' hc'.1
  omega


/-- (math) The invariant at `0`. -/
theorem h2c3f_init (mem : ℕ → ℤ) (hi stage width slab : ℕ) (zl : ℕ → ℕ) :
    h2c3fMem mem hi stage width slab zl 0 = mem ∧ h2c3fPend mem stage width zl 0 = 0 := by
  refine ⟨funext fun a => ?_, ?_⟩
  · simp [h2c3fMem]
  · simp [h2c3fPend]

/-- (math) The invariant at `width` is the postcondition. -/
theorem h2c3f_final (mem : ℕ → ℤ) (hi stage width slab : ℕ) (zl : ℕ → ℕ) :
    (∀ z < slab, h2c3fMem mem hi stage width slab zl width (hi+z) =
      mem (hi+z)+∑ c ∈ (Finset.range width).filter (fun c => zl c = z), mem (stage+c)) ∧
    (∀ a, (a < hi ∨ hi+slab ≤ a) → h2c3fMem mem hi stage width slab zl width a = mem a) := by
  refine ⟨fun z hz => ?_, fun a ha => ?_⟩
  · simp only [h2c3fMem]
    rw [if_pos (by refine ⟨by omega, by omega, by omega⟩), Nat.add_sub_cancel_left]
  · simp only [h2c3fMem]
    rw [if_neg (by omega)]

/-- (math) Inside a run (`zl (c+1) = zl c`): the run sum grows by `stage+c` and the memory is
unchanged. -/
theorem h2c3f_noFlush {mem : ℕ → ℤ} {hi stage width slab : ℕ} {zl : ℕ → ℕ} {c : ℕ}
    (hc : c+1 < width) (hz : zl (c+1) = zl c) :
    h2c3fPend mem stage width zl (c+1) = h2c3fPend mem stage width zl c+mem (stage+c) ∧
    h2c3fMem mem hi stage width slab zl (c+1) = h2c3fMem mem hi stage width slab zl c := by
  refine ⟨?_, funext fun a => ?_⟩
  · rw [h2c3f_pendSucc (by omega), h2c3fPend, if_pos hc, hz]
  · simp only [h2c3fMem, hz]
    by_cases hA : hi ≤ a ∧ a < hi+slab ∧ ¬ (c+1 < width ∧ zl c = a-hi)
    · have hB : hi ≤ a ∧ a < hi+slab ∧ ¬ (c < width ∧ zl c = a-hi) := by
        refine ⟨hA.1, hA.2.1, fun h => hA.2.2 ⟨hc, h.2⟩⟩
      rw [if_pos hA, if_pos hB, h2c3f_sumSucc _ _ _ _ (fun h => hA.2.2 ⟨hc, h⟩)]
    · have hB : ¬ (hi ≤ a ∧ a < hi+slab ∧ ¬ (c < width ∧ zl c = a-hi)) := by
        rintro ⟨h1, h2, h3⟩
        exact hA ⟨h1, h2, fun h => h3 ⟨by omega, h.2⟩⟩
      rw [if_neg hA, if_neg hB]

/-- (math) At the end of a run (`c+1 = width` or `zl (c+1) ≠ zl c`): the run sum restarts, the
run's slab cell was untouched and gains the run sum. -/
theorem h2c3f_flush {mem : ℕ → ℤ} {hi stage width slab : ℕ} {zl : ℕ → ℕ} {c : ℕ}
    (hc : c < width) (hs : zl c < slab) (hmono : ∀ c c', c ≤ c' → c' < width → zl c ≤ zl c')
    (hend : ¬ (c+1 < width ∧ zl (c+1) = zl c)) :
    h2c3fPend mem stage width zl (c+1) = 0 ∧
    h2c3fMem mem hi stage width slab zl c (hi+zl c) = mem (hi+zl c) ∧
    h2c3fMem mem hi stage width slab zl (c+1) =
      Function.update (h2c3fMem mem hi stage width slab zl c) (hi+zl c)
        (mem (hi+zl c)+(h2c3fPend mem stage width zl c+mem (stage+c))) := by
  -- after the run, every earlier cell is below the next key
  have hlt : c+1 < width → ∀ c' < c+1, zl c' < zl (c+1) := by
    intro h c' hc'
    have h1 := hmono c' c (by omega) hc
    have h2 := hmono c (c+1) (by omega) h
    have h3 : zl (c+1) ≠ zl c := fun e => hend ⟨h, e⟩
    omega
  refine ⟨?_, ?_, funext fun a => ?_⟩
  · unfold h2c3fPend
    split_ifs with h
    · exact h2c3f_sumEmpty _ _ _ _ (hlt h)
    · rfl
  · simp only [h2c3fMem]
    rw [if_neg (by simp; omega)]
  · by_cases ha : a = hi+zl c
    · subst ha
      rw [Function.update_self]
      simp only [h2c3fMem]
      rw [if_pos ⟨by omega, by omega, by rw [Nat.add_sub_cancel_left]; exact hend⟩,
        Nat.add_sub_cancel_left, h2c3f_pendSucc hc]
    · rw [Function.update_of_ne ha]
      simp only [h2c3fMem]
      by_cases hK : c+1 < width ∧ zl (c+1) = a-hi
      · -- `a` is the next run's cell: untouched before and after
        by_cases hA : hi ≤ a ∧ a < hi+slab
        · rw [if_neg (by tauto), if_pos ⟨hA.1, hA.2, fun h => ha (by omega)⟩,
            h2c3f_sumEmpty _ _ _ _ (fun c' hc' => by have := hlt hK.1 c' (by omega); omega)]
          ring
        · rw [if_neg (by tauto), if_neg (by tauto)]
      · by_cases hA : hi ≤ a ∧ a < hi+slab
        · rw [if_pos ⟨hA.1, hA.2, hK⟩, if_pos ⟨hA.1, hA.2, fun h => ha (by omega)⟩,
            h2c3f_sumSucc _ _ _ _ (fun h => ha (by omega))]
        · rw [if_neg (by tauto), if_neg (by tauto)]

/-- (math) The run sum with the current cell is a partial sum of at most `width` cells, and at
the end of a run it is the whole run. -/
theorem h2c3f_runBound {mem : ℕ → ℤ} {stage width B : ℕ} {zl : ℕ → ℕ} {c : ℕ} (hc : c < width)
    (hcell : ∀ c < width, |mem (stage+c)| ≤ (B : ℤ))
    (hmono : ∀ c c', c ≤ c' → c' < width → zl c ≤ zl c') :
    |h2c3fPend mem stage width zl c+mem (stage+c)| ≤ ((width*B : ℕ) : ℤ) ∧
    (¬ (c+1 < width ∧ zl (c+1) = zl c) →
      h2c3fPend mem stage width zl c+mem (stage+c) =
        ∑ c' ∈ (Finset.range width).filter (fun c' => zl c' = zl c), mem (stage+c')) := by
  rw [h2c3f_pendSucc hc]
  refine ⟨?_, fun hend => ?_⟩
  · calc _ ≤ ∑ c' ∈ (Finset.range (c+1)).filter (fun c' => zl c' = zl c), |mem (stage+c')| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ c' ∈ (Finset.range (c+1)).filter (fun c' => zl c' = zl c), (B : ℤ) := by
          apply Finset.sum_le_sum
          intro c' hc'
          simp only [Finset.mem_filter, Finset.mem_range] at hc'
          exact hcell c' (by omega)
      _ = (((Finset.range (c+1)).filter (fun c' => zl c' = zl c)).card : ℤ)*B := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((c+1 : ℕ) : ℤ)*B := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)
      _ ≤ _ := by
          push_cast
          have : ((c : ℤ)+1) ≤ width := by exact_mod_cast hc
          nlinarith [show (0 : ℤ) ≤ B by positivity]
  · have hsplit : (Finset.range width).filter (fun c' => zl c' = zl c) =
        (Finset.range (c+1)).filter (fun c' => zl c' = zl c) := by
      ext c'
      simp only [Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨?_, h2⟩
        by_contra hc'
        have hc1 : c+1 < width := by omega
        have e1 := hmono (c+1) c' (by omega) h1
        have e2 := hmono c (c+1) (by omega) hc1
        have e3 : zl (c+1) ≠ zl c := fun e => hend ⟨hc1, e⟩
        omega
      · rintro ⟨h1, h2⟩
        exact ⟨by omega, h2⟩
    rw [hsplit]

/-! ## Native part -/

private theorem h2c3f_cast {lim : Limits} {P : Program} {d : ℕ} {s : Stmt} {σ σ' τ : State}
    {t t' : ℕ} {r r' : Set ℤ} (h : OracleNativeInitializedExec lim P d s σ σ' t r r')
    (hσ : σ' = τ) (ht : t = t') : OracleNativeInitializedExec lim P d s σ τ t' r r' :=
  hσ ▸ ht ▸ h

private theorem h2c3f_cast' {lim : Limits} {P : Program} {d : ℕ} {s : Stmt} {σ σ' τ : State}
    {t t' : ℕ} {r r' r'' : Set ℤ} (h : OracleNativeInitializedExec lim P d s σ σ' t r r')
    (hσ : σ' = τ) (ht : t = t') (hr : r' = r'') : OracleNativeInitializedExec lim P d s σ τ t' r r'' :=
  hσ ▸ ht ▸ hr ▸ h


/-- (native, proved) One round of the loop body, from the invariant at `c < width` to the one at
`c+1`, within `60` steps. Reads: the run's staging cell, the table at `c` and `c+1`, the slab cell
`hi+zl c`; writes at most the slab cell `hi+zl c`. -/
theorem h2c3f_step {lim : Limits} {P : Program} {d : ℕ} {mem : ℕ → ℤ} {live : Set ℤ}
    {hi stage width zp slab B : ℕ} {zl : ℕ → ℕ}
    (h : H2C3FOk lim mem live hi stage width zp slab B zl) {c : ℕ} (hc : c < width)
    (r : Set ℤ) (hr : live ⊆ r) :
    ∃ (t : ℕ) (r' : Set ℤ), t ≤ 60 ∧
      OracleNativeInitializedExec lim P d h2c3fBody (h2c3fState mem hi stage width zp slab zl c)
        (h2c3fState mem hi stage width zp slab zl (c+1)) t r r' := by
  obtain ⟨hApart, hTab, hFit, hSpace, hHiL, hStL, hTabL, hzlv, hmono, hcell, hbound, hword⟩ := h
  obtain ⟨hzm, hzc⟩ := hzlv c hc
  obtain ⟨hpx, hrun⟩ := h2c3f_runBound (B := B) hc hcell hmono
  set p := h2c3fPend mem stage width zl c with hp
  set x := mem (stage+c) with hx
  set m0 := h2c3fMem mem hi stage width slab zl c with hm0
  set L0 := h2c3fLoc hi stage width zp c p with hL0
  have hsw : (stage+width : ℤ) ≤ lim.word := by
    have : ((stage+width : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast hFit
    push_cast at this; omega
  have hsp : ((stage+width : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast hFit
  have mOut : ∀ a, (a < hi ∨ hi+slab ≤ a) → m0 a = mem a := by
    intro a ha; simp only [hm0, h2c3fMem]; rw [if_neg (by omega)]
  have mSt : m0 (stage+c) = x := mOut _ (by omega)
  have mZ : m0 (zp+c) = zl c := by rw [mOut _ (by omega)]; exact hzm
  have l0 : L0 0 = hi := by simp [hL0, h2c3fLoc, frame, Function.update]
  have l1 : L0 1 = stage := by simp [hL0, h2c3fLoc, frame, Function.update]
  have l2 : L0 2 = width := by simp [hL0, h2c3fLoc, frame, Function.update]
  have l3 : L0 3 = zp := by simp [hL0, h2c3fLoc, frame, Function.update]
  have l4 : L0 4 = c := by simp [hL0, h2c3fLoc, frame, Function.update]
  have l5 : L0 5 = p := by simp [hL0, h2c3fLoc, frame, Function.update]
  have rSt : ((stage+c : ℕ) : ℤ) ∈ r := hr (by have := hStL c (by omega) (by omega); push_cast; exact this)
  have rZ : ((zp+c : ℕ) : ℤ) ∈ r := hr (by have := hTabL c (by omega) (by omega); push_cast; exact this)
  have rHi : ((hi+zl c : ℕ) : ℤ) ∈ r := hr (by have := hHiL (zl c) (by omega) (by omega); push_cast; exact this)
  -- the first set
  have hS1 : OracleNativeInitializedExec lim P d (.set 5 (v 5 +' M (v 1 +' v 4))) ⟨L0, m0⟩
      ⟨Function.update L0 5 (p+x), m0⟩ 7 r r := by
    refine h2c3f_cast (OracleNativeInitializedExec.set ?_ ?_) ?_ rfl
    · refine ⟨trivial, ⟨⟨trivial, trivial, ?_⟩, ?_⟩, ?_⟩
      · simp only [Expr.val, Op.eval, l1, l4]; rw [abs_of_nonneg (by omega)]; omega
      · simp only [Expr.val, Op.eval, l1, l4]; constructor <;> push_cast <;> omega
      · simp only [Expr.val, Op.eval, l1, l4, l5]
        rw [show ((stage : ℤ)+c).toNat = stage+c by omega, mSt]
        push_cast at hpx; omega
    · refine ⟨trivial, ⟨trivial, trivial⟩, ?_⟩
      simp only [Expr.val, Op.eval, l1, l4]; push_cast at rSt; exact rSt
    · simp only [Expr.val, Op.eval, l1, l4, l5]
      rw [show ((stage : ℤ)+c).toNat = stage+c by omega, mSt]
  set L1 := Function.update L0 5 (p+x) with hL1
  have k0 : L1 0 = hi := by simp [hL1, Function.update_apply, l0]
  have k1 : L1 1 = stage := by simp [hL1, Function.update_apply, l1]
  have k2 : L1 2 = width := by simp [hL1, Function.update_apply, l2]
  have k3 : L1 3 = zp := by simp [hL1, Function.update_apply, l3]
  have k4 : L1 4 = c := by simp [hL1, Function.update_apply, l4]
  have k5 : L1 5 = p+x := by simp [hL1]
  have hW1 : (1 : ℤ) ≤ lim.word := by omega
  -- the table read at `c`
  have vZ : (M (v 3 +' v 4)).val ⟨L1, m0⟩ = zl c := by
    simp only [Expr.val, Op.eval, k3, k4]
    rw [show ((zp : ℤ)+c).toNat = zp+c by omega, mZ]
  have sZ : (M (v 3 +' v 4)).Safe lim ⟨L1, m0⟩ := by
    refine ⟨⟨trivial, trivial, ?_⟩, ?_⟩
    · simp only [Expr.val, Op.eval, k3, k4]; rw [abs_of_nonneg (by omega)]; omega
    · simp only [Expr.val, Op.eval, k3, k4]; constructor <;> push_cast at hsp ⊢ <;> omega
  have dZ : OracleNativeExpressionReads ⟨L1, m0⟩ r (M (v 3 +' v 4)) := by
    refine ⟨⟨trivial, trivial⟩, ?_⟩
    simp only [Expr.val, Op.eval, k3, k4]; push_cast at rZ; exact rZ
  -- the flush at the end of a run
  have hFl : ¬ (c+1 < width ∧ zl (c+1) = zl c) →
      OracleNativeInitializedExec lim P d h2FoldFlush ⟨L1, m0⟩
        ⟨Function.update L1 5 (h2c3fPend mem stage width zl (c+1)),
          h2c3fMem mem hi stage width slab zl (c+1)⟩ 18 r (insert ((hi+zl c : ℕ) : ℤ) r) := by
    intro hend
    obtain ⟨hP, hMc, hM⟩ := h2c3f_flush (mem := mem) (hi := hi) (stage := stage) (slab := slab)
      hc hzc hmono hend
    have vA : (v 0 +' M (v 3 +' v 4)).val ⟨L1, m0⟩ = ((hi+zl c : ℕ) : ℤ) := by
      simp only [Expr.val, Op.eval] at vZ ⊢; rw [vZ, k0]; push_cast; ring
    have tA : (((hi+zl c : ℕ) : ℤ)).toNat = hi+zl c := by simp
    have hWd := hword (zl c) hzc
    rw [← hrun hend] at hWd
    have vE : (M (v 0 +' M (v 3 +' v 4)) +' v 5).val ⟨L1, m0⟩ = mem (hi+zl c)+(p+x) := by
      simp only [Expr.val, Op.eval] at vA ⊢; rw [vA, tA, k5, hm0, hMc]
    have sA : (v 0 +' M (v 3 +' v 4)).Safe lim ⟨L1, m0⟩ := by
      refine ⟨trivial, sZ, ?_⟩
      rw [← Expr.val, vA]; rw [abs_of_nonneg (by omega)]; push_cast; omega
    have aA : lim.Addr ((v 0 +' M (v 3 +' v 4)).val ⟨L1, m0⟩) := by
      rw [vA]; constructor <;> push_cast <;> omega
    have hSt := OracleNativeInitializedExec.store (P := P) (d := d) (r := r) sA
      (e := M (v 0 +' M (v 3 +' v 4)) +' v 5)
      ⟨⟨sA, aA⟩, trivial, by rw [← Expr.val, vE]; exact hWd⟩ aA ⟨trivial, dZ⟩
      ⟨⟨⟨trivial, dZ⟩, by rw [vA]; exact rHi⟩, trivial⟩
    have hK := OracleNativeInitializedExec.set (lim := lim) (P := P) (d := d)
      (σ := ⟨L1, Function.update m0 (hi+zl c) (mem (hi+zl c)+(p+x))⟩) (x := 5) (e := k 0)
      (r := insert ((hi+zl c : ℕ) : ℤ) r) (by show ((0 : ℕ) : ℤ) ≤ lim.word; omega) trivial
    refine h2c3f_cast (OracleNativeInitializedExec.seq (h2c3f_cast' hSt ?_ rfl (by rw [vA])) hK) ?_ ?_
    · rw [vA, vE, tA]
    · simp only [Expr.val, hP, Nat.cast_zero]; rw [hM]
    · simp [Expr.cost]
  -- the branch
  have hIte : ∃ t r', t ≤ 36 ∧ OracleNativeInitializedExec lim P d
      (.ite (v 4 +' k 1 <' v 2) (.ite (M (v 3 +' v 4 +' k 1) =' M (v 3 +' v 4)) .skip h2FoldFlush)
        h2FoldFlush) ⟨L1, m0⟩
      ⟨Function.update L1 5 (h2c3fPend mem stage width zl (c+1)),
        h2c3fMem mem hi stage width slab zl (c+1)⟩ t r r' := by
    have sC : (v 4 +' k 1 <' v 2).Safe lim ⟨L1, m0⟩ := by
      refine ⟨⟨trivial, by show ((1 : ℕ) : ℤ) ≤ lim.word; exact_mod_cast hW1, ?_⟩, trivial⟩
      simp only [Expr.val, Op.eval, k4]; rw [abs_of_nonneg (by omega)]; omega
    have dC : OracleNativeConditionReads ⟨L1, m0⟩ r (v 4 +' k 1 <' v 2) :=
      ⟨⟨trivial, trivial⟩, trivial⟩
    by_cases hlt : c+1 < width
    · have hC : (v 4 +' k 1 <' v 2).Holds ⟨L1, m0⟩ := by
        simp only [Cond.Holds, Expr.val, Op.eval, k4, k2]; push_cast; omega
      have vZ1 : (M (v 3 +' v 4 +' k 1)).val ⟨L1, m0⟩ = zl (c+1) := by
        simp only [Expr.val, Op.eval, k3, k4]
        rw [show ((zp : ℤ)+c+((1 : ℕ) : ℤ)).toNat = zp+(c+1) by push_cast; omega,
          mOut _ (by omega)]
        exact (hzlv (c+1) hlt).1
      have sE : (M (v 3 +' v 4 +' k 1) =' M (v 3 +' v 4)).Safe lim ⟨L1, m0⟩ := by
        refine ⟨⟨⟨⟨trivial, trivial, ?_⟩, by show ((1 : ℕ) : ℤ) ≤ lim.word; exact_mod_cast hW1, ?_⟩,
          ?_⟩, sZ⟩
        · simp only [Expr.val, Op.eval, k3, k4]; rw [abs_of_nonneg (by omega)]; omega
        · simp only [Expr.val, Op.eval, k3, k4]; rw [abs_of_nonneg (by push_cast; omega)]
          push_cast; omega
        · simp only [Expr.val, Op.eval, k3, k4]; constructor <;> push_cast at hsp ⊢ <;> omega
      have rZ1 : ((zp+(c+1) : ℕ) : ℤ) ∈ r :=
        hr (by have := hTabL (c+1) (by omega) (by push_cast; omega); push_cast at this ⊢; exact this)
      have dE : OracleNativeConditionReads ⟨L1, m0⟩ r (M (v 3 +' v 4 +' k 1) =' M (v 3 +' v 4)) := by
        refine ⟨⟨⟨⟨trivial, trivial⟩, trivial⟩, ?_⟩, dZ⟩
        simp only [Expr.val, Op.eval, k3, k4]; push_cast at rZ1; rw [← add_assoc] at rZ1; exact rZ1
      by_cases hz : zl (c+1) = zl c
      · obtain ⟨hP, hM⟩ := h2c3f_noFlush (mem := mem) (hi := hi) (stage := stage) (slab := slab)
          hlt hz
        refine ⟨_, r, ?_, OracleNativeInitializedExec.iteTrue sC hC dC
          (OracleNativeInitializedExec.iteTrue sE ?_ dE (h2c3f_cast OracleNativeInitializedExec.skip ?_ rfl))⟩
        · simp [Cond.cost, Expr.cost]
        · simp only [Cond.Holds]; rw [vZ1, vZ, hz]
        · rw [hP, hM, hL1, Function.update_idem]
      · refine ⟨_, _, ?_, OracleNativeInitializedExec.iteTrue sC hC dC
          (OracleNativeInitializedExec.iteFalse sE ?_ dE (hFl (fun h => hz h.2)))⟩
        · simp [Cond.cost, Expr.cost]
        · simp only [Cond.Holds]; rw [vZ1, vZ]; exact_mod_cast hz
    · have hC : ¬ (v 4 +' k 1 <' v 2).Holds ⟨L1, m0⟩ := by
        simp only [Cond.Holds, Expr.val, Op.eval, k4, k2]; push_cast; omega
      exact ⟨_, _, by simp [Cond.cost, Expr.cost],
        OracleNativeInitializedExec.iteFalse sC hC dC (hFl (fun h => hlt h.1))⟩
  obtain ⟨t2, r2, ht2, hE2⟩ := hIte
  set P' := h2c3fPend mem stage width zl (c+1)
  have hS4 := OracleNativeInitializedExec.set (lim := lim) (P := P) (d := d)
    (σ := ⟨Function.update L1 5 P', h2c3fMem mem hi stage width slab zl (c+1)⟩) (x := 4)
    (e := v 4 +' k 1) (r := r2)
    ⟨trivial, by show ((1 : ℕ) : ℤ) ≤ lim.word; exact_mod_cast hW1, by
      simp only [Expr.val, Op.eval, Function.update_apply, k4]; simp
      rw [abs_of_nonneg (by omega)]; omega⟩ ⟨trivial, trivial⟩
  refine ⟨7+(t2+4), r2, by omega, ?_⟩
  refine OracleNativeInitializedExec.seq hS1 (OracleNativeInitializedExec.seq hE2
    (h2c3f_cast hS4 ?_ (by simp [Expr.cost])))
  simp only [h2c3fState, State.mk.injEq, and_true]
  funext i
  simp only [Expr.val, Op.eval, Function.update_apply, k4, hL1, hL0, h2c3fLoc]
  split_ifs <;> first | rfl | (subst_vars; simp_all) | omega

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_C3Fold` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / C3f: the fold loop from its parts

`frontierH2_C3_fold_of_parts : type_of% @frontierH2_C3_fold` runs `h2FoldBody` with the parts of
`FrontierH2_C3FoldParts`: the two initial sets, the loop by induction on the rounds left
(`h2c3f_step` per round, `≤ 64` steps with the test), and the final set.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

theorem h2c3f_loop {lim : Limits} {P : Program} {d : ℕ} {mem : ℕ → ℤ} {live : Set ℤ}
    {hi stage width zp slab B : ℕ} {zl : ℕ → ℕ}
    (h : H2C3FOk lim mem live hi stage width zp slab B zl) :
    ∀ n c : ℕ, c+n = width → ∀ r : Set ℤ, live ⊆ r →
      ∃ (t : ℕ) (r' : Set ℤ), t ≤ 64*n+4 ∧
        OracleNativeInitializedExec lim P d (.while (v 4 <' v 2) h2c3fBody)
          (h2c3fState mem hi stage width zp slab zl c)
          (h2c3fState mem hi stage width zp slab zl width) t r r' := by
  intro n
  induction n with
  | zero =>
    intro c hc r _
    have hcw : c = width := by omega
    subst hcw
    refine ⟨_,r,le_refl _,?_⟩
    have h0 := OracleNativeInitializedExec.whileFalse (lim := lim) (P := P) (d := d)
      (σ := h2c3fState mem hi stage c zp slab zl c) (c := v 4 <' v 2) (s := h2c3fBody) (r := r)
      (by simp [Cond.Safe,Expr.Safe])
      (by simp [Cond.Holds,Expr.val,h2c3fState,h2c3fLoc,frame,Function.update])
      (by simp [OracleNativeConditionReads,OracleNativeExpressionReads])
    simpa [Cond.cost,Expr.cost] using h0
  | succ n ih =>
    intro c hc r hr
    have hcw : c < width := by omega
    obtain ⟨t₁,r₁,ht₁,hE₁⟩ := h2c3f_step (P := P) (d := d) h hcw r hr
    obtain ⟨t₂,r₂,ht₂,hE₂⟩ := ih (c+1) (by omega) r₁ (hr.trans hE₁.keeps)
    have hS : (v 4 <' v 2).Safe lim (h2c3fState mem hi stage width zp slab zl c) := by
      simp [Cond.Safe,Expr.Safe]
    have hH : (v 4 <' v 2).Holds (h2c3fState mem hi stage width zp slab zl c) := by
      simp [Cond.Holds,Expr.val,h2c3fState,h2c3fLoc,frame,Function.update]
      exact_mod_cast hcw
    have hW := OracleNativeInitializedExec.whileTrue hS hH
      (by simp [OracleNativeConditionReads,OracleNativeExpressionReads]) hE₁ hE₂
    refine ⟨_,r₂,?_,hW⟩
    simp only [Cond.cost,Expr.cost]
    omega

/-- (composition) The fold loop from its parts. -/
theorem frontierH2_C3_fold_of_parts : type_of% @frontierH2_C3_fold := by
  intro lim P d mem live hi stage width zp slab B zl hApart hTab hFit hSpace hHiLive hStageLive
    hTabLive hZl hMono hCell hB hWord
  have h : H2C3FOk lim mem live hi stage width zp slab B zl :=
    ⟨hApart,hTab,hFit,hSpace,hHiLive,hStageLive,hTabLive,hZl,hMono,hCell,hB,hWord⟩
  have hw0 : (0 : ℤ) ≤ lim.word := by
    have : (0 : ℤ) ≤ lim.space := by positivity
    omega
  obtain ⟨hInitM,hInitP⟩ := h2c3f_init mem hi stage width slab zl
  obtain ⟨hFinIn,hFinOut⟩ := h2c3f_final mem hi stage width slab zl
  let σ₀ : State := ⟨frame [(hi : ℤ),stage,width,zp],mem⟩
  have hs0 : ∀ σ : State, (Expr.const 0).Safe lim σ := fun σ => by
    show ((0 : ℕ) : ℤ) ≤ lim.word
    simpa using hw0
  have hE1 := OracleNativeInitializedExec.set (lim := lim) (P := P) (d := d) (x := 4)
    (σ := σ₀) (e := Expr.const 0) (r := live) (hs0 _) trivial
  have hE2 := OracleNativeInitializedExec.set (lim := lim) (P := P) (d := d) (x := 5)
    (σ := { σ₀ with loc := Function.update σ₀.loc 4 ((Expr.const 0).val σ₀) })
    (e := Expr.const 0) (r := live) (hs0 _) trivial
  have hEq : ({ ({ σ₀ with loc := Function.update σ₀.loc 4 ((Expr.const 0).val σ₀) } : State) with
      loc := Function.update (Function.update σ₀.loc 4 ((Expr.const 0).val σ₀)) 5
        ((Expr.const 0).val ({ σ₀ with loc := Function.update σ₀.loc 4 ((Expr.const 0).val σ₀) } : State)) } : State) =
      h2c3fState mem hi stage width zp slab zl 0 := by
    simp only [h2c3fState,h2c3fLoc,hInitM,hInitP,Expr.val]
    rfl
  rw [hEq] at hE2
  obtain ⟨tL,rL,htL,hL⟩ := h2c3f_loop (P := P) (d := d) h width 0 (by omega) live le_rfl
  have hE4 := OracleNativeInitializedExec.set (lim := lim) (P := P) (d := d) (x := 0)
    (σ := h2c3fState mem hi stage width zp slab zl width) (e := Expr.const 0) (r := rL) (hs0 _) trivial
  have hExec := OracleNativeInitializedExec.seq hE1 (OracleNativeInitializedExec.seq hE2
    (OracleNativeInitializedExec.seq hL hE4))
  rw [← h2FoldBody_eq] at hExec
  refine ⟨_,_,rL,?_,hExec,?_,?_⟩
  · simp only [h2FoldTime,Expr.cost]
    omega
  · intro z hz
    exact hFinIn z hz
  · intro z hz
    exact hFinOut z hz

theorem frontierH2_C3_fold_done : type_of% @frontierH2_C3_fold := frontierH2_C3_fold_of_parts

end

end Frontier
end APSPResearch

#print axioms APSPResearch.Frontier.frontierH2_C3_fold_of_parts

end

/-! ### merged from `FrontierH2_Q3_CsrTilesParts` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `jobs`: the parts of the math part `h2q3cj_tiles`

`h2q3cj_tiles` (JC → `H2Q3CJobsP`) splits as the L2 emit-tiles math (`FrontierL2_Build_EmitTiles*`,
the model for every part): the width constant and the arithmetic facts, the placed jobs, then one
part per conjunct of `H2Q3CJobsP` from `H2Q3CTHyp`. The ghost tiles are
`T = h2q3ctTiles I M w jobs`, `sOf = h2q3ctSOf`, `rb = h2q3ctRb`, `cb = h2q3ctCb`,
`cell = h2q3ctCell`, `zl = h2q3cjZl I`, `bank = h2q3cjBank S`.

| part | content | model | size |
|---|---|---|---|
| `h2q3ct_ctx` | a width constant `W` with `H2Q3CTCtx` on every JC input: `w = W·(log₂ n+2)` is wide enough for the region, the divisor `scale^d`, the values (`A` is `0/1`, `|B| ≤` bank bound, `|A·B| ≤ inner^d·max|B|`), and the word size `4·4^w ≤ word` from the input limits | `L2ETCtx.hi/div/signed`, `l2wWLow` | M–L |
| `h2q3ct_job` | the job constructor: for each `j < total` a `SelectorTileScheduledJob w` with `H2Q3CTJobAt` (as `l2etJob`: explicit divisor, batch, scatter; the frame fields from the layout order `requests < stage < base < bank < ids < scatter words < table < arena`) | `FrontierL2_Build_EmitTilesJob` | L |
| `h2q3ct_pure` | `H2QTilePure M.tiles T lim`: spec and descriptor words signed, coefficient words of the menu action, prepared/job cells in `[128, hi)`, descriptor cells pairwise disjoint and apart from the data cells, data consistency (`μ` = the operands, ids and the common offsets bank; the bank is consistent since compact cells are distinct) | `L2ETCtx.pure`, `…Cells`, `…Data`, `…Words` | L |
| `h2q3ct_lay` | `H2Q3CLay W T x hp`: width bounds, `width = Σ counts`, staging window apart from the job cells, the scheduled layout, `hi−lo ≤ h2Q3CRegion T` | `L2ETCtx.lay`, `…Hi` | M–L |
| `h2q3ct_plan` | `H2Q3CPlanAt`: the job table (JC), `H2Q3CJobs` (entry, shape, depth `log_inner keys+1`; per group `≤ ⌈rows/⌊keys^a⌋⌉·⌈cols/⌊keys^b⌋⌉` jobs from `inner^d > keys` and `inner = k ≥ 2`; `Σ counts = Σ |route z|`), counts and the unique job of an incidence | `…Count` | M |
| `h2q3ct_compact` | `H2Q3CCompact`: the job fields from `JobAt`; `h2q3cjCell` is injective on the stream into `[0, width)` and `h2q3cjZl ∘ h2q3cjCell = request` (stable counting sort); `zl` nondecreasing below the slab | — | M |
| `h2q3ct_lists` | `∃ qPtr oPtr, H2Q3CListsAt`: JC's lists, the fold table and the spec words (`h2q3cjSpecWords = h2QSpecWords` of the placed job) | `…Words` | S–M |
| `h2q3ct_caps` | for each `W`: the space cap `R` (cells, region) and the off-regular clock `gC`, from `Σ|rl z|`, `Σ keys·cols ≤ polyBound 64 32` and the grid size | `L2W` caps | M |

Word size (for `h2q3ct_ctx`): `4·4^w+4·2^w+16 ≤ lim.word` with `w = W·(log₂ n+2)` is not implied
by JC; it is the hypothesis `h2q3ctWordNeed W pars ≤ lim.word` (`24·(4(n+1))^{2W}`, polynomial), taken
from the jobs stage's `need.word` (`H2Q3CTCtx`'s word conjunct follows by `h2q3ctWordNeed_ge`).
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

/-- (ctx, math M–L) A width constant with the arithmetic facts on every JC input. -/
theorem h2q3ct_ctx (M : H2MMenu) (ps : PlanStage) : ∃ W : ℕ,
    ∀ (lim : Limits) (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n)
      (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ) (hb : b < plan.shiftsL.length*plan.shiftsR.length)
      (mem : ℕ → ℤ) (live : Set ℤ) (r fr : ℕ) (I : H2Q3CIn x hp) (rr frr jp lt zt spc : ℕ),
      (h2q3ctWordNeed W (foldedScratchOracleTask.pars x) : ℤ) ≤ lim.word →
      H2Q3CJCAt W M ps lim x hp hn source plan b hb mem live r fr I rr frr jp lt zt spc →
      H2Q3CTCtx I M (h2q3cjW W x) lim mem := by
  sorry

/-- (job, math L) The placed jobs. -/
theorem h2q3ct_job {W : ℕ} {M : H2MMenu} {ps : PlanStage} {lim : Limits} {x : OracleInst}
    [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n} {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ}
    {hb : b < plan.shiftsL.length*plan.shiftsR.length} {mem : ℕ → ℤ} {live : Set ℤ} {r fr : ℕ}
    {I : H2Q3CIn x hp} {rr frr jp lt zt spc : ℕ}
    (h : H2Q3CJCAt W M ps lim x hp hn source plan b hb mem live r fr I rr frr jp lt zt spc)
    (hC : H2Q3CTCtx I M (h2q3cjW W x) lim mem) :
    ∃ jobs : ℕ → SelectorTileScheduledJob (h2q3cjW W x),
      ∀ j (hj : j < (h2q3cjJobs I M).length),
        H2Q3CTJobAt I M (h2q3cjW W x) mem j (h2q3cjJobs I M)[j] (jobs j) := by
  sorry

section Format

variable {W : ℕ} {M : H2MMenu} {ps : PlanStage} {lim : Limits} {x : OracleInst}
  [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n} {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ}
  {hb : b < plan.shiftsL.length*plan.shiftsR.length} {mem : ℕ → ℤ} {live : Set ℤ} {r fr : ℕ}
  {I : H2Q3CIn x hp} {rr frr jp lt zt spc : ℕ} {jobs : ℕ → SelectorTileScheduledJob (h2q3cjW W x)}

/-- (pure, math L) The pure tile facts. -/
theorem h2q3ct_pure
    (h : H2Q3CTHyp W M ps lim x hp hn source plan b hb mem live r fr I rr frr jp lt zt spc jobs) :
    H2QTilePure M.tiles (h2q3ctTiles I M (h2q3cjW W x) jobs) lim := by
  sorry

/-- (lay, math M–L) The code-level layout facts. -/
theorem h2q3ct_lay
    (h : H2Q3CTHyp W M ps lim x hp hn source plan b hb mem live r fr I rr frr jp lt zt spc jobs) :
    H2Q3CLay W (h2q3ctTiles I M (h2q3cjW W x) jobs) x hp := by
  sorry

/-- (plan, math M) The job table and the job decision facts. -/
theorem h2q3ct_plan
    (h : H2Q3CTHyp W M ps lim x hp hn source plan b hb mem live r fr I rr frr jp lt zt spc jobs) :
    H2Q3CPlanAt M I.O I.gs I.il (h2q3ctTiles I M (h2q3cjW W x) jobs)
      (h2q3ctSOf I M (h2q3cjW W x) jobs) (h2q3ctRb I M) (h2q3ctCb I M) mem live jp r := by
  sorry

/-- (compact, math M) The compact scatter facts. -/
theorem h2q3ct_compact
    (h : H2Q3CTHyp W M ps lim x hp hn source plan b hb mem live r fr I rr frr jp lt zt spc jobs) :
    H2Q3CCompact I.D I.hc I.O I.gs I.slot I.valPtr I.rw I.il (h2q3ctTiles I M (h2q3cjW W x) jobs)
      (h2q3ctSOf I M (h2q3cjW W x) jobs) (h2q3ctRb I M) (h2q3ctCb I M) (h2q3ctCell I M)
      (h2q3cjZl I) (h2q3cjBank (h2q3cjShapes I M)) mem := by
  sorry

/-- (lists, math S–M) The request and offset lists, the fold table and the spec words. -/
theorem h2q3ct_lists
    (h : H2Q3CTHyp W M ps lim x hp hn source plan b hb mem live r fr I rr frr jp lt zt spc jobs) :
    ∃ qPtr oPtr : ℕ → ℕ, H2Q3CListsAt (h2q3ctTiles I M (h2q3cjW W x) jobs) (h2q3cjZl I) qPtr oPtr
      mem live lt zt spc r := by
  sorry

end Format

/-- (caps, math M) The space cap and the off-regular clock, for every width constant. -/
theorem h2q3ct_caps (M : H2MMenu) (ps : PlanStage) (W : ℕ) :
    ∃ (s k : ℕ) (R : List ℕ → ℕ) (_ : ∀ pars, R pars ≤ polyBound s k pars) (gC : List ℕ → ℕ),
      ∀ (lim : Limits) (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n)
        (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ)
        (hb : b < plan.shiftsL.length*plan.shiftsR.length) (mem : ℕ → ℤ) (live : Set ℤ) (r fr : ℕ)
        (I : H2Q3CIn x hp) (rr frr jp lt zt spc : ℕ)
        (jobs : ℕ → SelectorTileScheduledJob (h2q3cjW W x)),
        H2Q3CTHyp W M ps lim x hp hn source plan b hb mem live r fr I rr frr jp lt zt spc jobs →
        let T := h2q3ctTiles I M (h2q3cjW W x) jobs
        h2QTileCells T ≤ R (foldedScratchOracleTask.pars x) ∧
        9+20*T.total+(T.hi-T.lo) ≤ R (foldedScratchOracleTask.pars x) ∧
        (¬ h2Regular M.N (foldedScratchOracleTask.pars x) →
          7+(∑ j ∈ Finset.range T.total, selectorBatchDispatchCharge (T.jobs j).b.count (T.jobs j).fuel)+
            h2QTileTime T+h2QDenseTime T+T.width ≤ gC (foldedScratchOracleTask.pars x)) := by
  sorry

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_CsrTiles` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `jobs`: `h2q3cj_tiles` from its parts

The width constant of `h2q3ct_ctx`, the caps of `h2q3ct_caps` for it, the placed jobs of
`h2q3ct_job`, and one format part per conjunct of `H2Q3CJobsP`.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

/-- (composition) JC gives `H2Q3CJobsP` for the constants of the parts. -/
theorem h2q3cj_tiles_of_parts (M : H2MMenu) (ps : PlanStage) :
    ∃ (W s k : ℕ) (R : List ℕ → ℕ) (_ : ∀ pars, R pars ≤ polyBound s k pars) (gC : List ℕ → ℕ),
      ∀ (lim : Limits) (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n)
        (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ)
        (hb : b < plan.shiftsL.length*plan.shiftsR.length) (mem : ℕ → ℤ) (live : Set ℤ) (r fr : ℕ),
        (h2q3ctWordNeed W (foldedScratchOracleTask.pars x) : ℤ) ≤ lim.word →
        H2Q3CJC W M ps lim x hp hn source plan b hb mem live r fr →
        H2Q3CJobsP W R gC M ps lim x hp hn source plan b hb mem live r fr := by
  obtain ⟨W, hW⟩ := h2q3ct_ctx M ps
  obtain ⟨s, k, R, hR, gC, hCap⟩ := h2q3ct_caps M ps W
  refine ⟨W, s, k, R, hR, gC, ?_⟩
  intro lim x _ hp hn source plan b hb mem live r fr hWd hJC
  obtain ⟨I, rr, frr, jp, lt, zt, spc, hAt⟩ := hJC
  have hC := hW lim x hp hn source plan b hb mem live r fr I rr frr jp lt zt spc hWd hAt
  obtain ⟨jobs, hJobs⟩ := h2q3ct_job hAt hC
  have hH : H2Q3CTHyp W M ps lim x hp hn source plan b hb mem live r fr I rr frr jp lt zt spc jobs :=
    ⟨hAt, hC, hJobs⟩
  obtain ⟨qPtr, oPtr, hL⟩ := h2q3ct_lists hH
  obtain ⟨hcells, hregion, hoff⟩ :=
    hCap lim x hp hn source plan b hb mem live r fr I rr frr jp lt zt spc jobs hH
  have hAt' := hAt
  obtain ⟨hSeg, hSpan, hfrr, hr6, hI, -⟩ := hAt'
  obtain ⟨hRS, hRSpan, hfro, hrr3, hOwned, hRows⟩ := hI
  exact ⟨rr, frr, I.ro, I.fro, I.rd, I.frd, I.ng, I.grp, I.rOff, I.aOff, I.rowT, jp, I.D, I.hc, I.F,
    I.Tp, I.G, I.O, I.gs, I.slot, I.valPtr, I.rl, I.sk, I.rPtr, I.aPtr, I.rw, I.il, I.wPtr, I.iPtr,
    h2q3ctTiles I M (h2q3cjW W x) jobs, h2q3ctSOf I M (h2q3cjW W x) jobs, h2q3ctRb I M,
    h2q3ctCb I M, lt, zt, spc, h2q3cjBank (h2q3cjShapes I M), h2q3ctCell I M, h2q3cjZl I, qPtr, oPtr,
    hSeg, hSpan, hfrr, hr6, hRS, hRSpan, hfro, hrr3, hOwned, hRows, h2q3ct_plan hH,
    h2q3ct_compact hH, hL, h2q3ct_pure hH, h2q3ct_lay hH, hcells, hregion, hoff⟩

/-- Strengthen the stage's `need.word` to `max _ (wn pars)` and weaken the postcondition using
`wn pars ≤ lim.word`. -/
def H2QStage.withWord {Pre Post Post' : H2QPred} (S : H2QStage Pre Post) (wn : List ℕ → ℕ)
    (hwn : ∃ s k, ∀ pars, wn pars ≤ polyBound s k pars)
    (f : ∀ (lim : Limits) (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n)
      (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ) (hb : b < plan.shiftsL.length*plan.shiftsR.length)
      (mem : ℕ → ℤ) (live : Set ℤ) (r fr : ℕ), (wn (foldedScratchOracleTask.pars x) : ℤ) ≤ lim.word →
      Post lim x hp hn source plan b hb mem live r fr → Post' lim x hp hn source plan b hb mem live r fr) :
    H2QStage Pre Post' where
  lib := S.lib
  entry := S.entry
  K := S.K
  N := S.N
  g := S.g
  need pars := { S.need pars with word := max (S.need pars).word (wn pars) }
  need_poly := by
    obtain ⟨s₁,k₁,h₁⟩ := S.need_poly
    obtain ⟨s₂,k₂,h₂⟩ := hwn
    refine ⟨max s₁ s₂,max k₁ k₂,fun pars => ?_⟩
    have m₁ := polyBound_mono (le_max_left s₁ s₂) (le_max_left k₁ k₂) pars
    have m₂ := polyBound_mono (le_max_right s₁ s₂) (le_max_right k₁ k₂) pars
    obtain ⟨a₁,b₁,c₁⟩ := h₁ pars
    have := h₂ pars
    refine ⟨?_,?_,?_⟩ <;> simp only [] <;> omega
  spec base P hInst lim d x _ hp hn source plan b hb mem live r fr hPre hNeed := by
    have hW := hNeed.word
    simp only [] at hW
    have hS : (S.need (foldedScratchOracleTask.pars x)).Ok lim fr d :=
      ⟨le_trans (by exact_mod_cast le_max_left _ _) hW,hNeed.cells,hNeed.space,hNeed.depth⟩
    have hw : (wn (foldedScratchOracleTask.pars x) : ℤ) ≤ lim.word :=
      le_trans (by exact_mod_cast le_max_right _ _) hW
    obtain ⟨body,hBody,out,t,live',r',fr',ht,hExec,hRet,hFr,hR,hFr',hRec,hLive,hKeep,hPost⟩ :=
      S.spec base P hInst lim d x hp hn source plan b hb mem live r fr hPre hS
    exact ⟨body,hBody,out,t,live',r',fr',ht,hExec,hRet,hFr,hR,hFr',hRec,hLive,hKeep,
      f lim x hp hn source plan b hb out.mem live' r' fr' hw hPost⟩

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_CsrTilesCompact` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `jobs` tiles: `h2q3ct_compact`

The compact scatter facts: the job fields from `H2Q3CTJobAt`, the stable counting sort of the
incidence stream (`FrontierH2_Q3_CsrTilesSort`).
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

section Compact

variable {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (I : H2Q3CIn x hp) (M : H2MMenu)

theorem h2q3ctc_F : h2q3cjF I = (List.finRange I.ng).flatMap fun s => (I.il s).map fun p => p.1.val :=
  rfl

theorem h2q3ctc_pos (s : Fin I.ng) (t : ℕ) :
    h2q3cjPos I s t = h2q3csOff (List.finRange I.ng) Fin.val (fun s => (I.il s).length) s + t := by
  rfl

theorem h2q3ctc_F_get (s : Fin I.ng) (t : ℕ) (ht : t < (I.il s).length) :
    (h2q3cjF I)[h2q3cjPos I s t]? = some ((I.il s)[t]).1.val := by
  rw [h2q3ctc_pos, h2q3ctc_F]
  rw [h2q3cs_off_get (List.finRange I.ng) Fin.val (fun s => (I.il s).length)
    (fun s => (I.il s).map fun p => p.1.val) (by simp) (List.pairwise_lt_finRange _) s
    (List.mem_finRange s) t ht]
  simp [ht]

theorem h2q3ctc_pos_lt (s : Fin I.ng) (t : ℕ) (ht : t < (I.il s).length) :
    h2q3cjPos I s t < (h2q3cjF I).length := by
  have := h2q3ctc_F_get I s t ht
  exact (List.getElem?_eq_some_iff.mp this).1

theorem h2q3ctc_pos_inj (s s' : Fin I.ng) (t t' : ℕ) (ht : t < (I.il s).length)
    (ht' : t' < (I.il s').length) (h : h2q3cjPos I s t = h2q3cjPos I s' t') : s = s' ∧ t = t' := by
  rw [h2q3ctc_pos, h2q3ctc_pos] at h
  have hl := List.pairwise_lt_finRange I.ng
  rcases lt_trichotomy s.val s'.val with hlt | heq | hgt
  · have := h2q3cs_off_lt (List.finRange I.ng) Fin.val (fun s => (I.il s).length) hl s s'
      (List.mem_finRange s) (List.mem_finRange s') hlt
    omega
  · have hs : s = s' := Fin.ext heq
    subst hs; exact ⟨rfl, by omega⟩
  · have := h2q3cs_off_lt (List.finRange I.ng) Fin.val (fun s => (I.il s).length) hl s' s
      (List.mem_finRange s') (List.mem_finRange s) hgt
    omega

open Classical in
theorem h2q3ctc_A_eq (q : Fin I.ng × ℕ × ℕ) (n : ℕ) (hn : n = q.2.1*h2q3cjR I M q.1) (u c : ℕ) :
    h2q3ctA I M q u c =
      if h : n+u < (I.rw q.1).length then
        if c < I.O.keys (I.gs q.1) ∧ ∃ β ∈ I.D.anchors I.hc ((I.rw q.1).get ⟨n+u,h⟩),
            I.O.owner ((I.rw q.1).get ⟨n+u,h⟩) β = I.gs q.1 ∧
            ((I.slot (I.gs q.1)) (I.O.key (I.gs q.1) β)).val = c
        then 1 else 0
      else 0 := by
  subst hn; rfl

theorem h2q3ctc_jobs_nodup : (h2q3cjJobs I M).Nodup := by
  unfold h2q3cjJobs
  rw [List.nodup_flatMap]
  refine ⟨fun s _ => ?_, ?_⟩
  · rw [List.nodup_flatMap]
    refine ⟨fun rb _ => ?_, ?_⟩
    · exact (List.nodup_range).map (fun a b h => by simpa using h)
    · refine (List.nodup_range).imp ?_
      intro a b hab
      intro q h1 h2
      simp only [List.mem_map, List.mem_range] at h1 h2
      obtain ⟨c1, -, rfl⟩ := h1
      obtain ⟨c2, -, h⟩ := h2
      simp at h
      exact hab h.1.symm
  · refine (List.nodup_finRange I.ng).imp ?_
    intro a b hab q h1 h2
    simp only [List.mem_flatMap, List.mem_map, List.mem_range] at h1 h2
    obtain ⟨rb, -, cb, -, rfl⟩ := h1
    obtain ⟨rb', -, cb', -, h⟩ := h2
    simp at h
    exact hab h.1.symm

theorem h2q3ctc_idx_mem (q : Fin I.ng × ℕ × ℕ) (t : ℕ) :
    t ∈ h2q3cjIdx I M q ↔ ∃ h : t < (I.il q.1).length,
      (I.il q.1)[t].2/h2q3cjR I M q.1 = q.2.1 ∧ I.D.job (I.il q.1)[t].1/h2q3cjC I M q.1 = q.2.2 := by
  unfold h2q3cjIdx
  rw [List.mem_filter, List.mem_range]
  constructor
  · rintro ⟨h, hp⟩
    refine ⟨h, ?_⟩
    simpa [List.getElem?_eq_getElem h] using hp
  · rintro ⟨h, hp⟩
    refine ⟨h, ?_⟩
    simpa [List.getElem?_eq_getElem h] using hp

theorem h2q3ctc_idx_nodup (q : Fin I.ng × ℕ × ℕ) : (h2q3cjIdx I M q).Nodup :=
  List.nodup_range.filter _

theorem h2q3ctc_inc (q : Fin I.ng × ℕ × ℕ) (i : ℕ) (hi : i < (h2q3cjIdx I M q).length) :
    ∃ t, (h2q3cjIdx I M q)[i]? = some t ∧ ∃ ht : t < (I.il q.1).length,
      h2q3cjInc I M q i = some ((I.il q.1)[t]) ∧ h2q3cjCellOf I M q i =
        h2q3cjCell I (h2q3cjPos I q.1 t) ∧
        (I.il q.1)[t].2/h2q3cjR I M q.1 = q.2.1 ∧ I.D.job (I.il q.1)[t].1/h2q3cjC I M q.1 = q.2.2 := by
  have hget : (h2q3cjIdx I M q)[i]? = some (h2q3cjIdx I M q)[i] := List.getElem?_eq_getElem hi
  have hmem : (h2q3cjIdx I M q)[i] ∈ h2q3cjIdx I M q := List.getElem_mem hi
  obtain ⟨ht, h1, h2⟩ := (h2q3ctc_idx_mem I M q _).mp hmem
  refine ⟨_, hget, ht, ?_, ?_, h1, h2⟩
  · unfold h2q3cjInc
    rw [hget]; simp [List.getElem?_eq_getElem ht]
  · unfold h2q3cjCellOf
    simp [List.getElem?_eq_getElem hi]

theorem h2q3ctc_zl (k : ℕ) (hk : k < (h2q3cjF I).length) :
    ∃ hc : h2q3cjCell I k < (h2q3cjF I).length, h2q3cjZl I (h2q3cjCell I k) = (h2q3cjF I)[k] := by
  obtain ⟨-, a2, hc, he⟩ := h2q3cs_cell_range (h2q3cjF I) k hk
  have hl : h2q3csCell (h2q3cjF I) k < (h2q3cjF I).length := by
    rw [← h2q3cs_length]; exact hc
  refine ⟨hl, ?_⟩
  show (h2q3csSort (h2q3cjF I)).getD (h2q3csCell (h2q3cjF I) k) 0 = _
  rw [List.getD_eq_getElem _ _ hc, he]

theorem h2q3ctc_list_get (hrow : ∀ s, ∀ p ∈ I.il s, p.2 < (I.rw s).length) (q : Fin I.ng × ℕ × ℕ)
    (R C : ℕ) (hR : R = h2q3cjR I M q.1) (hC : C = h2q3cjC I M q.1) :
    ((I.il q.1).filter fun p => decide (p.2/R = q.2.1 ∧ I.D.job p.1/C = q.2.2)).length =
      (h2q3cjIdx I M q).length := by
  subst hR hC
  have := congrArg List.length (h2q3cs_idx_map (I.il q.1)
    (fun p => decide (p.2/h2q3cjR I M q.1 = q.2.1 ∧ I.D.job p.1/h2q3cjC I M q.1 = q.2.2)))
  simpa [h2q3cjIdx] using this.symm

theorem h2q3ctc_bind_aux {α : Type} (A : List ℕ) (B l : List α) (i : ℕ)
    (h : A[i]?.map (fun t => l[t]?) = B[i]?.map some) : (A[i]? >>= fun t => l[t]?) = B[i]? := by
  cases hA : A[i]? <;> cases hB : B[i]? <;> simp_all

theorem h2q3ctc_inc_list (q : Fin I.ng × ℕ × ℕ) (R C : ℕ) (hR : R = h2q3cjR I M q.1)
    (hC : C = h2q3cjC I M q.1) (i : ℕ) :
    h2q3cjInc I M q i =
      ((I.il q.1).filter fun p => decide (p.2/R = q.2.1 ∧ I.D.job p.1/C = q.2.2))[i]? := by
  subst hR hC
  have := congrArg (fun l => l[i]?) (h2q3cs_idx_map (I.il q.1)
    (fun p => decide (p.2/h2q3cjR I M q.1 = q.2.1 ∧ I.D.job p.1/h2q3cjC I M q.1 = q.2.2)))
  simp only [List.getElem?_map] at this
  exact h2q3ctc_bind_aux _ _ _ i this

theorem h2q3ctc_inj (q q' : Fin I.ng × ℕ × ℕ) (i i' : ℕ) (hi : i < (h2q3cjIdx I M q).length)
    (hi' : i' < (h2q3cjIdx I M q').length)
    (h : h2q3cjCellOf I M q i = h2q3cjCellOf I M q' i') : q = q' ∧ i = i' := by
  obtain ⟨t, hg, ht, -, hc, h1, h2⟩ := h2q3ctc_inc I M q i hi
  obtain ⟨t', hg', ht', -, hc', h1', h2'⟩ := h2q3ctc_inc I M q' i' hi'
  rw [hc, hc'] at h
  have hp1 := h2q3ctc_pos_lt I q.1 t ht
  have hp2 := h2q3ctc_pos_lt I q'.1 t' ht'
  have hk : h2q3cjPos I q.1 t = h2q3cjPos I q'.1 t' := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · exact h2q3cs_cell_inj (h2q3cjF I) _ _ hp1 hp2 hlt h
    · exact h2q3cs_cell_inj (h2q3cjF I) _ _ hp2 hp1 hlt h.symm
  obtain ⟨hs, htt⟩ := h2q3ctc_pos_inj I _ _ _ _ ht ht' hk
  obtain ⟨s, rb, cb⟩ := q
  obtain ⟨s', rb', cb'⟩ := q'
  simp only at hs
  subst hs
  subst htt
  simp only at h1 h2 h1' h2' hg hg'
  have e1 : rb = rb' := by rw [← h1, h1']
  have e2 : cb = cb' := by rw [← h2, h2']
  subst e1 e2
  refine ⟨rfl, ?_⟩
  have hnd := h2q3ctc_idx_nodup I M (s, rb, cb)
  have a1 := List.getElem?_eq_getElem hi
  have a2 := List.getElem?_eq_getElem hi'
  rw [hg] at a1; rw [hg'] at a2
  exact (hnd.getElem_inj_iff (hi := hi) (hj := hi')).mp
    ((Option.some.inj a1).symm.trans (Option.some.inj a2))

end Compact

section Main

variable {W : ℕ} {M : H2MMenu} {ps : PlanStage} {lim : Limits} {x : OracleInst}
  [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n} {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ}
  {hb : b < plan.shiftsL.length*plan.shiftsR.length} {mem : ℕ → ℤ} {live : Set ℤ} {r fr : ℕ}
  {I : H2Q3CIn x hp} {rr frr jp lt zt spc : ℕ} {jobs : ℕ → SelectorTileScheduledJob (h2q3cjW W x)}

theorem h2q3ctc_main
    (h : H2Q3CTHyp W M ps lim x hp hn source plan b hb mem live r fr I rr frr jp lt zt spc jobs) :
    H2Q3CCompact I.D I.hc I.O I.gs I.slot I.valPtr I.rw I.il (h2q3ctTiles I M (h2q3cjW W x) jobs)
      (h2q3ctSOf I M (h2q3cjW W x) jobs) (h2q3ctRb I M) (h2q3ctCb I M) (h2q3ctCell I M)
      (h2q3cjZl I) (h2q3cjBank (h2q3cjShapes I M)) mem := by
  obtain ⟨hAt, hC, hJobs⟩ := h
  have hI := hAt.2.2.2.2.1
  have hrow := h2q3ctb_row_lt I hI
  have hjob := h2q3ctb_job_lt I hI
  refine ⟨fun j => ?_, ?_, rfl, ?_, ?_⟩
  · obtain ⟨jv, hj0⟩ := j
    have hj : jv < (h2q3cjJobs I M).length := hj0
    obtain ⟨hpJ, -, htab, hdiv, hbits, hreq, hres, hcnt, hids, hoff, htile, hdesc, hscat, hrows, hA, hB⟩ :=
      hJobs jv hj
    have hR : ((jobs jv).p.rows)^((jobs jv).p.depth) = h2q3cjR I M ((h2q3cjJobs I M)[jv]).1 := by
      rw [hpJ]; rfl
    have hCc : ((jobs jv).p.cols)^((jobs jv).p.depth) = h2q3cjC I M ((h2q3cjJobs I M)[jv]).1 := by
      rw [hpJ]; rfl
    have hRb : h2q3ctRb I M jv = ((h2q3cjJobs I M)[jv]).2.1 := by
      simp [h2q3ctRb, hj]
    have hCb : h2q3ctCb I M jv = ((h2q3cjJobs I M)[jv]).2.2 := by
      simp [h2q3ctCb, hj]
    refine ⟨hscat, hoff, ?_, ?_, ?_, ?_⟩
    · show (jobs jv).p.leftInput = (jobs jv).p.metadata.start+51
      rfl
    · intro i hi
      have hL : h2Q3CJobList I.D I.il (h2q3ctTiles I M (h2q3cjW W x) jobs)
          (h2q3ctSOf I M (h2q3cjW W x) jobs) (h2q3ctRb I M) (h2q3ctCb I M) ⟨jv, hj0⟩ =
          (I.il ((h2q3cjJobs I M)[jv]).1).filter fun p => decide (
            p.2/h2q3cjR I M ((h2q3cjJobs I M)[jv]).1 = ((h2q3cjJobs I M)[jv]).2.1 ∧
            I.D.job p.1/h2q3cjC I M ((h2q3cjJobs I M)[jv]).1 = ((h2q3cjJobs I M)[jv]).2.2) := by
        unfold h2Q3CJobList
        refine List.filter_congr fun p _ => ?_
        show decide (p.2/(jobs jv).p.rows^(jobs jv).p.depth = h2q3ctRb I M jv ∧
          I.D.job p.1/(jobs jv).p.cols^(jobs jv).p.depth = h2q3ctCb I M jv) = _
        rw [hR, hCc, hRb, hCb]
      have hInc := h2q3ctc_inc_list I M ((h2q3cjJobs I M)[jv]) _ _ rfl rfl
      have hidx := (h2q3ctc_list_get I M hrow ((h2q3cjJobs I M)[jv]) _ _ rfl rfl)
      have hi' : i < (h2q3cjIdx I M ((h2q3cjJobs I M)[jv])).length := by
        rw [← hidx, ← hL]; exact hi
      obtain ⟨t, -, ht, hinc, hcell, h1, h2⟩ := h2q3ctc_inc I M ((h2q3cjJobs I M)[jv]) i hi'
      have hget : (h2Q3CJobList I.D I.il (h2q3ctTiles I M (h2q3cjW W x) jobs)
          (h2q3ctSOf I M (h2q3cjW W x) jobs) (h2q3ctRb I M) (h2q3ctCb I M) ⟨jv, hj0⟩).get ⟨i, hi⟩ =
          (I.il ((h2q3cjJobs I M)[jv]).1)[t] := by
        have h3 : (h2Q3CJobList I.D I.il (h2q3ctTiles I M (h2q3cjW W x) jobs)
          (h2q3ctSOf I M (h2q3cjW W x) jobs) (h2q3ctRb I M) (h2q3ctCb I M) ⟨jv, hj0⟩)[i]? =
            some ((I.il ((h2q3cjJobs I M)[jv]).1)[t]) := by
          rw [hL, ← hInc, hinc]
        rw [List.getElem?_eq_getElem hi] at h3
        simpa using h3
      have hcnt' : i < (h2q3ctSh I M ((h2q3cjJobs I M)[jv])).c := by
        show i < (h2q3cjIdx I M ((h2q3cjJobs I M)[jv])).length
        exact hi'
      obtain ⟨hreq', p, hinc', -, hrw, hcl⟩ := hrows i hcnt'
      have hpp : p = (I.il ((h2q3cjJobs I M)[jv]).1)[t] := by
        rw [hinc] at hinc'; exact (Option.some.inj hinc').symm
      subst hpp
      have hF := h2q3ctc_F_get I ((h2q3cjJobs I M)[jv]).1 t ht
      have hpos := h2q3ctc_pos_lt I ((h2q3cjJobs I M)[jv]).1 t ht
      have hFk : (h2q3cjF I)[h2q3cjPos I ((h2q3cjJobs I M)[jv]).1 t] =
          ((I.il ((h2q3cjJobs I M)[jv]).1)[t]).1.val := by
        have := List.getElem?_eq_getElem hpos
        rw [this] at hF; exact Option.some.inj hF
      obtain ⟨hlt, hzl⟩ := h2q3ctc_zl I _ hpos
      have hw : h2q3cjWidth (h2q3cjShapes I M) = (h2q3cjF I).length :=
        h2q3ctb_cnt_sum I M hrow hjob
      have hcell' : h2q3ctCell I M jv i = h2q3cjCell I (h2q3cjPos I ((h2q3cjJobs I M)[jv]).1 t) := by
        simp [h2q3ctCell, hj, hcell]
      rw [hget]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · refine hrw.trans ?_
        show _ = _ % (jobs jv).p.rows ^ (jobs jv).p.depth
        rw [hR]
      · refine hcl.trans ?_
        show _ = _ % (jobs jv).p.cols ^ (jobs jv).p.depth
        rw [hCc]
      · show (jobs jv).request i = (h2q3ctCell I M jv i : ℤ)
        rw [hreq', hcell', hcell]
      · show h2q3ctCell I M jv i < h2q3cjWidth (h2q3cjShapes I M)
        rw [hcell', hw]; exact hlt
      · show h2q3cjZl I (h2q3ctCell I M jv i) = _
        rw [hcell', hzl, hFk]
    · intro u c
      refine (hA u c).trans ?_
      exact h2q3ctc_A_eq I M _ _ (by rw [← hR, hRb]; rfl) _ _
    · intro c v
      refine (hB c v).trans ?_
      dsimp only [h2q3ctTiles, h2q3ctSOf]
      simp only [h2q3ctB, hCc, hCb]
      rfl
  · intro j hj j' hj' i hi i' hi' hcell
    have hj0 : j < (h2q3cjJobs I M).length := hj
    have hj0' : j' < (h2q3cjJobs I M).length := hj'
    have hc1 : i < (h2q3cjIdx I M ((h2q3cjJobs I M)[j])).length := by
      have := (hJobs j hj0).2.2.2.2.2.2.2.1
      have h' : i < (jobs j).b.count := hi
      rw [this] at h'; exact h'
    have hc2 : i' < (h2q3cjIdx I M ((h2q3cjJobs I M)[j'])).length := by
      have := (hJobs j' hj0').2.2.2.2.2.2.2.1
      have h' : i' < (jobs j').b.count := hi'
      rw [this] at h'; exact h'
    have e : h2q3cjCellOf I M ((h2q3cjJobs I M)[j]) i = h2q3cjCellOf I M ((h2q3cjJobs I M)[j']) i' := by
      have e1 : h2q3ctCell I M j i = h2q3cjCellOf I M ((h2q3cjJobs I M)[j]) i := by
        simp [h2q3ctCell, hj0]
      have e2 : h2q3ctCell I M j' i' = h2q3cjCellOf I M ((h2q3cjJobs I M)[j']) i' := by
        simp [h2q3ctCell, hj0']
      rw [← e1, ← e2]; exact hcell
    obtain ⟨hq, hii⟩ := h2q3ctc_inj I M _ _ i i' hc1 hc2 e
    exact ⟨(h2q3ctc_jobs_nodup I M).getElem_inj_iff.mp hq, hii⟩
  · intro c hc
    have hw : h2q3cjWidth (h2q3cjShapes I M) = (h2q3cjF I).length :=
      h2q3ctb_cnt_sum I M hrow hjob
    have hc' : c < (h2q3cjF I).length := by rw [← hw]; exact hc
    have hc'' : c < (h2q3csSort (h2q3cjF I)).length := by rw [h2q3cs_length]; exact hc'
    show (h2q3csSort (h2q3cjF I)).getD c 0 < slabWidth x hp
    rw [List.getD_eq_getElem _ _ hc'']
    have hmem : (h2q3csSort (h2q3cjF I))[c] ∈ h2q3cjF I :=
      (h2q3cs_perm _).mem_iff.mp (List.getElem_mem hc'')
    obtain ⟨s, -, hm2⟩ := List.mem_flatMap.mp
      (show (h2q3csSort (h2q3cjF I))[c] ∈ (List.finRange I.ng).flatMap
        (fun s => (I.il s).map fun p => p.1.val) from hmem)
    obtain ⟨p, -, hp'⟩ := List.mem_map.mp hm2
    rw [← hp']
    exact p.1.isLt
  · intro c c' hcc hc'
    have hw : h2q3cjWidth (h2q3cjShapes I M) = (h2q3cjF I).length :=
      h2q3ctb_cnt_sum I M hrow hjob
    have hc2 : c' < (h2q3csSort (h2q3cjF I)).length := by rw [h2q3cs_length, ← hw]; exact hc'
    have hc1 : c < (h2q3csSort (h2q3cjF I)).length := by omega
    show (h2q3csSort (h2q3cjF I)).getD c 0 ≤ (h2q3csSort (h2q3cjF I)).getD c' 0
    rw [List.getD_eq_getElem _ _ hc1, List.getD_eq_getElem _ _ hc2]
    rcases Nat.eq_or_lt_of_le hcc with rfl | hlt
    · exact le_rfl
    · exact Nat.le_of_lt_succ (Nat.lt_succ_of_le (List.pairwise_iff_getElem.mp (h2q3cs_sorted _) c c' hc1 hc2 hlt))

end Main

/-- (compact) -/
theorem h2q3ct_compact_done : type_of% @h2q3ct_compact := by
  intro W M ps lim x _ hp hn source plan b hb mem live r fr I rr frr jp lt zt spc jobs h
  exact h2q3ctc_main h

#print axioms h2q3ct_compact_done

end

end Frontier
end APSPResearch

end

/-! ### merged from `FrontierH2_Q3_CsrTilesPlanFacts` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `jobs` tiles: the facts of the rows' format used by the plan

Extraction from `I.At` (owner tables and rows), then `|rw s| ≤ rows (gs s)` and
`Σ_s |il s| = Σ_z |route z|`.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

section Facts

variable {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (I : H2Q3CIn x hp) {M : H2MMenu}
  {ps : PlanStage} {lim : Limits} {hn : 0 < x.n} {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ}
  {hb : b < plan.shiftsL.length*plan.shiftsR.length} {mem : ℕ → ℤ} {live : Set ℤ} {rr frr : ℕ}

/-- The facts of `H2MTabsAt'` the plan uses. -/
theorem h2q3ctp_tabs (h : I.At M ps lim hn source plan b hb mem live rr frr) :
    Function.Injective I.gs ∧ (∀ s, 0 < I.O.keys (I.gs s)) ∧
    (∀ z, (I.rl z).Nodup ∧ ∀ g, g ∈ I.O.route z ↔ ∃ s ∈ I.rl z, I.gs s = g) := by
  obtain ⟨-, -, -, -, ⟨-, -, -, -, -, -, -, hT⟩, -⟩ := h
  obtain ⟨hinj, -, -, -, -, -, -, -, hz, -, -, -, -, -, hk, -⟩ := hT
  exact ⟨hinj, hk, fun z => ⟨(hz z).2.2.2.2.1, (hz z).2.2.2.2.2⟩⟩

/-- The facts of `H2Q3CRowsAt'` the plan uses. -/
theorem h2q3ctp_rows (h : I.At M ps lim hn source plan b hb mem live rr frr) (s : Fin I.ng) :
    ((I.rw s).map I.D.query).Nodup ∧ (I.il s).Nodup ∧ (∀ z, s ∈ I.rl z ↔ ∃ i, (z, i) ∈ I.il s) ∧
    (∀ i < (I.rw s).length, ∃ p ∈ I.il s, p.2 = i) ∧
    ∀ p ∈ I.il s, ∃ h : p.2 < (I.rw s).length,
      I.D.query ((I.rw s).get ⟨p.2, h⟩) = I.D.query p.1 ∧ s ∈ I.rl ((I.rw s).get ⟨p.2, h⟩) := by
  obtain ⟨-, -, -, -, -, hR⟩ := h
  obtain ⟨-, -, hs⟩ := hR
  obtain ⟨-, -, -, -, -, -, -, h1, h2, h3, h4, h5⟩ := hs s
  exact ⟨h1, h2, h3, h4, h5⟩

open Classical in
theorem h2q3ctp_rw_le (h : I.At M ps lim hn source plan b hb mem live rr frr) (s : Fin I.ng) :
    (I.rw s).length ≤ I.O.rows (I.gs s) := by
  obtain ⟨-, -, hrt⟩ := h2q3ctp_tabs I h
  obtain ⟨hnd, -, -, hcov, hback⟩ := h2q3ctp_rows I h s
  rw [← List.length_map (f := I.D.query), ← List.toFinset_card_of_nodup hnd]
  unfold H2MOwner.rows
  apply Finset.card_le_card
  intro q hq
  rw [List.mem_toFinset, List.mem_map] at hq
  obtain ⟨z, hz, rfl⟩ := hq
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hz
  rw [Finset.mem_image]
  refine ⟨_, ?_, rfl⟩
  obtain ⟨p, hp, hpi⟩ := hcov i hi
  obtain ⟨hlt, -, hs⟩ := hback p hp
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [(hrt _).2]
  refine ⟨s, ?_, rfl⟩
  have : (I.rw s).get ⟨p.2, hlt⟩ = (I.rw s)[i] := by simp [hpi]
  rwa [this] at hs

open Classical in
theorem h2q3ctp_il_len (h : I.At M ps lim hn source plan b hb mem live rr frr) (s : Fin I.ng) :
    (I.il s).length = (Finset.univ.filter fun z => s ∈ I.rl z).card := by
  obtain ⟨hnd, hil, hiff, -, hback⟩ := h2q3ctp_rows I h s
  have hinj : ∀ p ∈ I.il s, ∀ p' ∈ I.il s, p.1 = p'.1 → p = p' := by
    intro p hp p' hp' h1
    obtain ⟨hl, hq, -⟩ := hback p hp
    obtain ⟨hl', hq', -⟩ := hback p' hp'
    have hq2 : I.D.query ((I.rw s).get ⟨p.2, hl⟩) = I.D.query ((I.rw s).get ⟨p'.2, hl'⟩) := by
      rw [hq, hq', h1]
    have := (List.nodup_iff_injective_get.1 hnd)
    have h3 := @this ⟨p.2, by simpa using hl⟩ ⟨p'.2, by simpa using hl'⟩ (by simpa using hq2)
    have h4 : p.2 = p'.2 := by simpa using congrArg Fin.val h3
    exact Prod.ext h1 h4
  have hmap : ((I.il s).map (·.1)).Nodup := List.Nodup.map_on hinj hil
  rw [← List.length_map (f := (·.1)), ← List.toFinset_card_of_nodup hmap]
  congr 1
  ext z
  simp only [List.mem_toFinset, List.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
    hiff]
  constructor
  · rintro ⟨p, hp, rfl⟩; exact ⟨p.2, hp⟩
  · rintro ⟨i, hi⟩; exact ⟨_, hi, rfl⟩

open Classical in
theorem h2q3ctp_il_sum (h : I.At M ps lim hn source plan b hb mem live rr frr) :
    ∑ s, (I.il s).length = ∑ z, (I.O.route z).card := by
  obtain ⟨hinj, -, hrt⟩ := h2q3ctp_tabs I h
  simp only [h2q3ctp_il_len I h, Finset.card_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  have h1 : I.O.route z = (Finset.univ.filter fun s => s ∈ I.rl z).image I.gs := by
    ext g; simp [(hrt z).2]
  rw [h1, Finset.card_image_of_injective _ hinj, ← Finset.card_filter]

end Facts

end
end Frontier
end APSPResearch

end

-- ported by pkg/scripts/port.py

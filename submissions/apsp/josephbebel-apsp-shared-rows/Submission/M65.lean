module

public import Submission.M13
public meta import Submission.M3
public import Submission.M50
public import Submission.M51
public import Submission.M64
public meta import Submission.M8
set_option autoImplicit true
set_option maxHeartbeats 800000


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
# PP-NT: the act procedure, phase 4 (scatter, evaluate, gather)
-/

namespace APSPResearch
namespace Modular

open Light ThreeSumApsp Finset

/-! ## Constants of phase 4 -/

def pqtX (a : SelectorArenaMenuAction) (c : PpConv) : ℕ := a.rank + 2 * c.b
def pqtV0 (x : PolyProdInst) : ℕ := (x.d₁ * x.d₂ * x.L + x.d₂ * x.d₃ * x.L) * x.Bd
def pqtBv (a : SelectorArenaMenuAction) (c : PpConv) (x : PolyProdInst) (n m : ℕ) : ℕ :=
  (pqtX a c * pqtBt a c) ^ (3 * (n + m)) * (pqtV0 x + 1) ^ 2
def pqtD (a : SelectorArenaMenuAction) (c : PpConv) (n m : ℕ) : ℕ :=
  a.formula.scale.toNat ^ n * c.scale.toNat ^ m
def pqtDt (a : SelectorArenaMenuAction) (c : PpConv) (x : PolyProdInst) (n m : ℕ) : ℕ :=
  80 * Nat.size ((2 * c.b - 1) ^ m * pqtBv a c x n m) + 80
def pqtW4 (a : SelectorArenaMenuAction) (c : PpConv) (x : PolyProdInst) (n m : ℕ) : ℕ :=
  (pqtX a c + 1) * pqtBt a c * pqtBv a c x n m + (2 * (2 * c.b - 1) ^ m + 2) * pqtBv a c x n m +
    pqtD a c n m + 2

def pqtT4 (a : SelectorArenaMenuAction) (c : PpConv) (x : PolyProdInst) (n m : ℕ) : ℕ :=
  ppScatterTime x.d₁ x.d₂ x.L (a.rows ^ n * a.inner ^ n * c.b ^ m) +
  ppScatterTime x.d₂ x.d₃ x.L (a.inner ^ n * a.cols ^ n * c.b ^ m) +
  ppEvalTime (ppLs a c n m) (ppRsL a c n m) (ppOs a c n m) +
  ppGatherTime x.d₁ x.d₃ x.L ((2 * c.b - 1) ^ m) (pqtDt a c x n m) + 200

theorem pqt_Pre_keep {x : PolyProdInst} {μ μ' : ℕ → ℤ} {fr : ℕ} (h : x.Pre μ fr)
    (hk : ∀ z < fr, μ' z = μ z) : x.Pre μ' fr := by
  have hA := h.belowA; have hB := h.belowB; have hC := h.belowC
  refine ⟨h.L_pos, h.lenA, h.lenB, h.segA.congr fun i hi => hk _ ?_,
    h.segB.congr fun i hi => hk _ ?_, h.bdA, h.bdB, hA, hB, hC⟩
  · rw [h.lenA] at hi; omega
  · rw [h.lenB] at hi; omega

theorem pqt_mats_props (a : SelectorArenaMenuAction) (c : PpConv) (n m : ℕ)
    (hdims : 2 ≤ a.rows ∧ 2 ≤ a.inner ∧ 2 ≤ a.cols ∧ a.rows * a.inner ≤ a.rank ∧
      a.inner * a.cols ≤ a.rank ∧ a.rows * a.cols ≤ a.rank) :
    ∀ A ∈ ppLs a c n m ++ ppRsL a c n m ++ ppOs a c n m,
      (1 ≤ A.R ∧ 1 ≤ A.X) ∧ A.X ≤ pqtX a c ∧ (A.R ≤ pqtX a c) ∧
      ∀ r x, |A.get r x| ≤ (pqtBt a c : ℤ) := by
  obtain ⟨hr, hw, hcc, hRI, hRJ, hRO⟩ := hdims
  have hb := c.two_le
  have h4 : 4 ≤ a.rows * a.inner := Nat.mul_le_mul hr hw
  have h5 : 4 ≤ a.inner * a.cols := Nat.mul_le_mul hw hcc
  have h6 : 4 ≤ a.rows * a.cols := Nat.mul_le_mul hr hcc
  intro A hA
  have hmem : A ∈ [ppSelU a, ppSelV a, ppSelW a, c.Um, c.Vm, c.Wm] := by
    simp only [List.mem_append, ppLs, ppRsL, ppOs] at hA
    rcases hA with (hA | hA) | hA <;> rcases pqt_mem_rep (List.mem_append.2 hA) with rfl | rfl <;> simp
  refine ⟨?_, ?_, ?_, pqt_mats_le a c A hmem⟩ <;>
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [ppSelU, ppSelV, ppSelW, PpConv.Um, PpConv.Vm, PpConv.Wm, ppMatOf, pqtX] <;> omega

theorem pqt_bv_le (K V j N : ℕ) (hK : 1 ≤ K) (hj : j ≤ N) :
    K ^ j * V ≤ K ^ (3 * N) * (V + 1) ^ 2 ∧ K ^ j * (K ^ N * V) ^ 2 ≤ K ^ (3 * N) * (V + 1) ^ 2 := by
  have a1 : K ^ j ≤ K ^ N := Nat.pow_le_pow_right hK hj
  have a2 : K ^ N ≤ K ^ (3 * N) := Nat.pow_le_pow_right hK (by omega)
  have a3 : V ≤ (V + 1) ^ 2 := by nlinarith
  have a4 : K ^ j * (K ^ N * V) ^ 2 = K ^ j * K ^ N * K ^ N * (V * V) := by ring
  have a5 : K ^ (3 * N) = K ^ N * K ^ N * K ^ N := by rw [← pow_add, ← pow_add]; ring_nf
  constructor
  · exact Nat.mul_le_mul (a1.trans a2) a3
  · rw [a4, a5]
    refine Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul a1 le_rfl) le_rfl) (by nlinarith)

set_option maxHeartbeats 4000000 in
theorem pqt_phase4 {lim : Limits} {P : Program} {d : ℕ} {μ : ℕ → ℤ}
    (a : SelectorArenaMenuAction) (c : PpConv) (x : PolyProdInst) (n m fr : ℕ) (r : ℤ)
    (hScat : P[5]? = some ppScatterBody) (hEval : P[1]? = some (ppEvalBody 2))
    (hKron : P[2]? = some (ppKronBody 3)) (hMode : P[3]? = some ppModeBody)
    (hGath : P[6]? = some (ppGatherBody 7)) (hDiv : P[7]? = some ppDivBody)
    (hdims : 2 ≤ a.rows ∧ 2 ≤ a.inner ∧ 2 ≤ a.cols ∧ a.rows * a.inner ≤ a.rank ∧
      a.inner * a.cols ≤ a.rank ∧ a.rows * a.cols ≤ a.rank)
    (h1 : x.d₁ ≤ a.rows ^ n) (h2 : x.d₂ ≤ a.inner ^ n) (h3 : x.d₃ ≤ a.cols ^ n)
    (hLm : x.L ≤ c.b ^ m)
    (hpre : x.Pre μ fr) (hwords : Seg μ (fr + 2) (ppWords a c)) (hF : PqtTabFacts a c n m fr μ)
    (hW : ((pqtW4 a c x n m : ℕ) : ℤ) ≤ lim.word) (hsw : (lim.space : ℤ) ≤ lim.word)
    (hsp : (pqtLay a c n m fr).fe + 4 * (a.rank ^ n * (2 * c.b - 1) ^ m) + (n + m) +
      2 * Nat.size ((2 * (2 * c.b - 1) ^ m + 2) * pqtBv a c x n m) + 4 ≤ lim.space)
    (hd : d + 4 < lim.depth) :
    Ends lim P d ppActRun ⟨frame (pqtL2 a c x n m fr ++ [r]), μ⟩ (pqtT4 a c x n m)
      fun σ' => Seg σ'.mem x.c (polyProdList x) ∧
        KeptBut μ σ'.mem fr x.c (x.d₁ * x.d₃ * (2 * x.L - 1)) := by
  obtain ⟨hr, hw, hcc, hRI, hRJ, hRO⟩ := hdims
  have hb := c.two_le
  have hL1 := hpre.L_pos
  have hbA := hpre.belowA; have hbB := hpre.belowB; have hbC := hpre.belowC
  obtain ⟨y, hy⟩ : ∃ y, y = pqtLay a c n m fr := ⟨_, rfl⟩
  have eR : y.dR = y.dL + 3 * (n + m) := by rw [hy]; rfl
  have eO : y.dO = y.dR + 3 * (n + m) := by rw [hy]; rfl
  have eIa : y.TIa = y.dO + 3 * (n + m) := by rw [hy]; rfl
  have eKa : y.TKa = y.TIa + a.rows ^ n := by rw [hy]; rfl
  have eKb : y.TKb = y.TKa + a.inner ^ n := by rw [hy]; rfl
  have eJb : y.TJb = y.TKb + a.inner ^ n := by rw [hy]; rfl
  have eI : y.TI = y.TJb + a.cols ^ n := by rw [hy]; rfl
  have eJ : y.TJ = y.TI + a.rows ^ n := by rw [hy]; rfl
  have ec : y.col = y.TJ + a.cols ^ n := by rw [hy]; rfl
  have epa : y.pa = y.col + (2 * c.b - 1) ^ m := by rw [hy]; rfl
  have epb : y.pb = y.pa + a.rows ^ n * a.inner ^ n * c.b ^ m := by rw [hy]; rfl
  have eres : y.res = y.pb + a.inner ^ n * a.cols ^ n * c.b ^ m := by rw [hy]; rfl
  have efe : y.fe = y.res + a.rank ^ n * (2 * c.b - 1) ^ m := by rw [hy]; rfl
  have hdL : y.dL = fr + ppOffEnd a c := by rw [hy]; rfl
  have enm : y.nm = n + m := by rw [hy]; rfl
  have hL2 : pqtL2 a c x n m fr = pqtL0 x n fr ++ pqtPw a c n m ++ y.toList := by rw [hy]; rfl
  rw [← hy] at hsp
  obtain ⟨FdL, FdR, FdO, FTIa, FTKa, FTKb, FTJb, FTI, FTJ, Fcol⟩ := hF
  rw [← hy] at FdL FdR FdO FTIa FTKa FTKb FTJb FTI FTJ Fcol
  have hoff : 2 ≤ ppOffSV a ∧ ppOffSV a ≤ ppOffSW a ∧ ppOffSW a ≤ ppOffTU a ∧
      ppOffTU a ≤ ppOffTV a c ∧ ppOffTV a c ≤ ppOffTW a c ∧ ppOffTW a c ≤ ppOffEnd a c := by
    simp only [ppOffSV, ppOffSW, ppOffTU, ppOffTV, ppOffTW, ppOffEnd]; omega
  have pr : 1 ≤ a.rows ^ n := Nat.one_le_pow _ _ (by omega)
  have pw : 1 ≤ a.inner ^ n := Nat.one_le_pow _ _ (by omega)
  have pc : 1 ≤ a.cols ^ n := Nat.one_le_pow _ _ (by omega)
  have pb : 1 ≤ c.b ^ m := Nat.one_le_pow _ _ (by omega)
  have pF : 1 ≤ (2 * c.b - 1) ^ m := Nat.one_le_pow _ _ (by omega)
  have pR : a.rows ^ n * a.inner ^ n ≤ a.rank ^ n := by
    rw [← mul_pow]; exact Nat.pow_le_pow_left hRI _
  have pR2 : a.inner ^ n * a.cols ^ n ≤ a.rank ^ n := by
    rw [← mul_pow]; exact Nat.pow_le_pow_left hRJ _
  have pR3 : a.rows ^ n * a.cols ^ n ≤ a.rank ^ n := by
    rw [← mul_pow]; exact Nat.pow_le_pow_left hRO _
  have pbF : c.b ^ m ≤ (2 * c.b - 1) ^ m := Nat.pow_le_pow_left (by omega) _
  have s1 : 1 ≤ a.rows ^ n * a.inner ^ n * c.b ^ m := Nat.one_le_iff_ne_zero.2 (by positivity)
  have s2 : 1 ≤ a.inner ^ n * a.cols ^ n * c.b ^ m := Nat.one_le_iff_ne_zero.2 (by positivity)
  have hspw : ∀ z : ℕ, z ≤ lim.space → (z : ℤ) ≤ lim.word :=
    fun z h => le_trans (Nat.cast_le.2 h) hsw
  have hlen : (pqtL2 a c x n m fr).length = 34 := pqtL2_length a c x n m fr
  have hd1L : x.d₁ * x.d₂ * x.L ≤ a.rows ^ n * a.inner ^ n * c.b ^ m :=
    Nat.mul_le_mul (Nat.mul_le_mul h1 h2) hLm
  have hd2L : x.d₂ * x.d₃ * x.L ≤ a.inner ^ n * a.cols ^ n * c.b ^ m :=
    Nat.mul_le_mul (Nat.mul_le_mul h2 h3) hLm
  have hfe : y.fe ≤ lim.space := by omega
  have k1 := hspw (a.rows ^ n * a.inner ^ n)
    (le_trans (Nat.le_mul_of_pos_right _ (show 0 < c.b ^ m by omega)) (by omega))
  have k2 := hspw (a.rows ^ n * a.inner ^ n * c.b ^ m) (by omega)
  have k3 := hspw (a.inner ^ n * a.cols ^ n)
    (le_trans (Nat.le_mul_of_pos_right _ (show 0 < c.b ^ m by omega)) (by omega))
  have k4 := hspw (a.inner ^ n * a.cols ^ n * c.b ^ m) (by omega)
  have k5 := hspw (a.rank ^ n * (2 * c.b - 1) ^ m) (by omega)
  push_cast at k1 k2 k3 k4 k5
  have hlen' : (pqtL0 x n fr ++ pqtPw a c n m ++ y.toList).length = 34 := by rw [← hL2]; exact hlen
  rw [hL2]
  unfold ppActRun pqtT4
  -- scatter of A
  refine Ends.callToThen (ppScatter_meets_done (d := d + 1) (p := 5) hScat (μ := μ) (d₁ := x.d₁)
    (d₂ := x.d₂) (L := x.L) (src := x.a) (TI := y.TIa) (TK := y.TKa) (bm := c.b ^ m) (dst := y.pa)
    (size := a.rows ^ n * a.inner ^ n * c.b ^ m)
    (ppSpread a.rows (a.rows * a.inner) a.inner n) (ppSpread a.inner (a.rows * a.inner) 1 n) pb
    ⟨by omega, by omega, by omega⟩ (fun i hi => FTIa i (by omega)) (fun k hk => FTKa k (by omega))
    (pqt_fit (by omega) (by omega) hLm) (pqt_inj (by omega) (by omega) hLm h1 h2) hsw
    (by omega) (by omega) (by omega) (by omega) ⟨by omega, by omega, by omega⟩) ?_
    (by pqt_args) (by omega) (by simp only [Expr.cost, List.map, List.sum_cons, List.sum_nil]; omega)
  rintro r1 μ1 ⟨hS1, hso1⟩
  rw [pqt_set34' _ hlen']
  -- scatter of B
  refine Ends.callToThen (ppScatter_meets_done (d := d + 1) (p := 5) hScat (μ := μ1) (d₁ := x.d₂)
    (d₂ := x.d₃) (L := x.L) (src := x.b) (TI := y.TKb) (TK := y.TJb) (bm := c.b ^ m) (dst := y.pb)
    (size := a.inner ^ n * a.cols ^ n * c.b ^ m)
    (ppSpread a.inner (a.inner * a.cols) a.cols n) (ppSpread a.cols (a.inner * a.cols) 1 n) pb
    ⟨by omega, by omega, by omega⟩
    (fun i hi => by rw [hso1 _ (Or.inl (by omega))]; exact FTKb i (by omega))
    (fun k hk => by rw [hso1 _ (Or.inl (by omega))]; exact FTJb k (by omega))
    (pqt_fit (by omega) (by omega) hLm) (pqt_inj (by omega) (by omega) hLm h2 h3) hsw
    (by omega) (by omega) (by omega) (by omega) ⟨by omega, by omega, by omega⟩) ?_
    (by pqt_args) (by omega) (by simp only [Expr.cost, List.map, List.sum_cons, List.sum_nil]; omega)
  rintro r2 μ2 ⟨hS2, hso2⟩
  rw [pqt_set34' _ hlen']
  have keep2 : ∀ z < y.pa, μ2 z = μ z := fun z hz => by
    rw [hso2 z (Or.inl (by omega)), hso1 z (Or.inl hz)]
  -- the evaluator
  obtain ⟨tSU, tSV, tSW, tTU, tTV, tTW⟩ := pqt_words_seg hwords
  have kp : ∀ z, z < y.pa → ∀ {l : List ℤ}, z + l.length ≤ y.pa → Seg μ z l → Seg μ2 z l :=
    fun z _ l hz h => h.congr fun i hi => keep2 _ (by omega)
  have lSU := pqt_selU_len a; have lSV := pqt_selV_len a; have lSW := pqt_selW_len a
  have lTU := pqt_Um_len c; have lTV := pqt_Vm_len c; have lTW := pqt_Wm_len c
  have oSV : ppOffSV a = 2 + (ppSelU a).M.length := rfl
  have oSW : ppOffSW a = ppOffSV a + (ppSelV a).M.length := rfl
  have oTU : ppOffTU a = ppOffSW a + (ppSelW a).M.length := rfl
  have oTV : ppOffTV a c = ppOffTU a + c.Um.M.length := rfl
  have oTW : ppOffTW a c = ppOffTV a c + c.Vm.M.length := rfl
  have oE : ppOffEnd a c = ppOffTW a c + c.Wm.M.length := rfl
  have hMP := pqt_mats_props a c n m ⟨hr, hw, hcc, hRI, hRJ, hRO⟩
  have lenL : (ppLs a c n m).length = n + m := by simp [ppLs]
  have XsL : ppXs (ppLs a c n m) = a.rows ^ n * a.inner ^ n * c.b ^ m := by
    rw [ppLs, pqt_Xs_rep]; simp [ppSelU, PpConv.Um, ppMatOf, mul_pow]
  have XsR : ppXs (ppRsL a c n m) = a.inner ^ n * a.cols ^ n * c.b ^ m := by
    rw [ppRsL, pqt_Xs_rep]; simp [ppSelV, PpConv.Vm, ppMatOf, mul_pow]
  have RsL : ppRs (ppLs a c n m) = a.rank ^ n * (2 * c.b - 1) ^ m := by
    rw [ppLs, pqt_Rs_rep]; simp [ppSelU, PpConv.Um, ppMatOf]
  have RsR : ppRs (ppRsL a c n m) = a.rank ^ n * (2 * c.b - 1) ^ m := by
    rw [ppRsL, pqt_Rs_rep]; simp [ppSelV, PpConv.Vm, ppMatOf]
  have XsO : ppXs (ppOs a c n m) = a.rank ^ n * (2 * c.b - 1) ^ m := by
    rw [ppOs, pqt_Xs_rep]; simp [ppSelW, PpConv.Wm, ppMatOf]
  have RsO : ppRs (ppOs a c n m) = (a.rows * a.cols) ^ n * (2 * c.b - 1) ^ m := by
    rw [ppOs, pqt_Rs_rep]; simp [ppSelW, PpConv.Wm, ppMatOf]
  have RsO' : ppRs (ppOs a c n m) ≤ a.rank ^ n * (2 * c.b - 1) ^ m := by
    rw [RsO, mul_pow]; exact Nat.mul_le_mul_right _ pR3
  have mL : ∀ A ∈ ppLs a c n m, A ∈ ppLs a c n m ++ ppRsL a c n m ++ ppOs a c n m :=
    fun A h => List.mem_append_left _ (List.mem_append_left _ h)
  have mR : ∀ A ∈ ppRsL a c n m, A ∈ ppLs a c n m ++ ppRsL a c n m ++ ppOs a c n m :=
    fun A h => List.mem_append_left _ (List.mem_append_right _ h)
  have mO : ∀ A ∈ ppOs a c n m, A ∈ ppLs a c n m ++ ppRsL a c n m ++ ppOs a c n m :=
    fun A h => List.mem_append_right _ h
  have hK1 : 1 ≤ pqtX a c * pqtBt a c :=
    Nat.one_le_iff_ne_zero.2 (by unfold pqtX pqtBt; positivity)
  have hv0 : ∀ i < ppXs (ppLs a c n m), |μ2 (y.pa + i)| ≤ (pqtV0 x : ℤ) := by
    intro i hi; rw [XsL] at hi
    rw [hso2 _ (Or.inl (by omega)), hS1 i hi]
    refine (pqt_scatter_abs _ _ _ _ _ _ _ x.Bd (fun t ht => ?_) i).trans ?_
    · have ht' : t < x.A.length := by rw [hpre.lenA]; exact ht
      rw [hpre.segA t ht']; exact hpre.bdA _ (List.getElem_mem ht')
    · exact Nat.cast_le.2 (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))
  have hv0' : ∀ i < ppXs (ppRsL a c n m), |μ2 (y.pb + i)| ≤ (pqtV0 x : ℤ) := by
    intro i hi; rw [XsR] at hi
    rw [hS2 i hi]
    refine (pqt_scatter_abs _ _ _ _ _ _ _ x.Bd (fun t ht => ?_) i).trans ?_
    · have ht' : t < x.B.length := by rw [hpre.lenB]; exact ht
      rw [hso1 _ (Or.inl (by omega)), hpre.segB t ht']; exact hpre.bdB _ (List.getElem_mem ht')
    · exact Nat.cast_le.2 (Nat.mul_le_mul_right _ (Nat.le_add_left _ _))
  have hap : ∀ t < ppXs (ppOs a c n m),
      |ppApply (ppLs a c n m) (fun y' => μ2 (y.pa + y')) t *
        ppApply (ppRsL a c n m) (fun y' => μ2 (y.pb + y')) t| ≤
        (((pqtX a c * pqtBt a c) ^ (n + m) * pqtV0 x) ^ 2 : ℕ) := by
    intro t ht
    rw [XsO, ← RsL] at ht
    have e1 := ppApply_abs_le _ (fun A h => (hMP A (mL A h)).1) (pqtBt a c) (pqtX a c)
      (fun A h => (hMP A (mL A h)).2.1) (fun A h => (hMP A (mL A h)).2.2.2) _ _ hv0 t ht
    have e2 := ppApply_abs_le _ (fun A h => (hMP A (mR A h)).1) (pqtBt a c) (pqtX a c)
      (fun A h => (hMP A (mR A h)).2.1) (fun A h => (hMP A (mR A h)).2.2.2) _ _ hv0' t
      (by rw [RsR, ← RsL]; exact ht)
    have lR : (ppRsL a c n m).length = n + m := by simp [ppRsL]
    rw [lenL] at e1; rw [lR] at e2
    rw [abs_mul, sq]; push_cast
    exact mul_le_mul e1 (by push_cast at e2; exact e2) (abs_nonneg _) (by positivity)
  have hbvE : ∀ j ≤ (ppLs a c n m).length,
      (∀ i < ppStageSize (ppLs a c n m) j,
        |ppStage (ppLs a c n m) j (fun y' => μ2 (y.pa + y')) i| ≤ pqtBv a c x n m) ∧
      (∀ i < ppStageSize (ppRsL a c n m) j,
        |ppStage (ppRsL a c n m) j (fun y' => μ2 (y.pb + y')) i| ≤ pqtBv a c x n m) ∧
      (∀ i < ppStageSize (ppOs a c n m) j, |ppStage (ppOs a c n m) j (fun t =>
        ppApply (ppLs a c n m) (fun y' => μ2 (y.pa + y')) t *
          ppApply (ppRsL a c n m) (fun y' => μ2 (y.pb + y')) t) i| ≤ pqtBv a c x n m) := by
    intro j hj
    rw [lenL] at hj
    have B := pqt_bv_le _ (pqtV0 x) j (n + m) hK1 hj
    have lR : (ppRsL a c n m).length = n + m := by simp [ppRsL]
    have lO : (ppOs a c n m).length = n + m := by simp [ppOs]
    refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => ?_⟩
    · refine (ppStage_abs_le _ (fun A h => (hMP A (mL A h)).1) (pqtBt a c) (pqtX a c)
        (fun A h => (hMP A (mL A h)).2.1) (fun A h => (hMP A (mL A h)).2.2.2) _ _ hv0 j
        (by omega) i hi).trans ?_
      unfold pqtBv; exact_mod_cast B.1
    · refine (ppStage_abs_le _ (fun A h => (hMP A (mR A h)).1) (pqtBt a c) (pqtX a c)
        (fun A h => (hMP A (mR A h)).2.1) (fun A h => (hMP A (mR A h)).2.2.2) _ _ hv0' j
        (by omega) i hi).trans ?_
      unfold pqtBv; exact_mod_cast B.1
    · refine (ppStage_abs_le _ (fun A h => (hMP A (mO A h)).1) (pqtBt a c) (pqtX a c)
        (fun A h => (hMP A (mO A h)).2.1) (fun A h => (hMP A (mO A h)).2.2.2) _ _ hap j
        (by omega) i hi).trans ?_
      unfold pqtBv; exact_mod_cast B.2
  have hBvW : pqtBv a c x n m ≤ pqtW4 a c x n m := by
    have : pqtBv a c x n m ≤ (2 * (2 * c.b - 1) ^ m + 2) * pqtBv a c x n m :=
      Nat.le_mul_of_pos_left _ (by omega)
    unfold pqtW4; omega
  have hXW : ∀ A ∈ ppLs a c n m ++ ppRsL a c n m ++ ppOs a c n m,
      (((A.X + 1) * pqtBt a c * pqtBv a c x n m : ℕ) : ℤ) ≤ lim.word := fun A hA => by
    refine le_trans (Nat.cast_le.2 ?_) hW
    have : (A.X + 1) * pqtBt a c * pqtBv a c x n m ≤ (pqtX a c + 1) * pqtBt a c * pqtBv a c x n m :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by have := (hMP A hA).2.1; omega))
    unfold pqtW4; omega
  refine Ends.callToThen (ppEval_meets_done (d := d + 1) (p := 1) hEval hKron hMode (μ := μ2)
    (ppLs a c n m) (ppRsL a c n m) (ppOs a c n m)
    (List.replicate n (fr + 2) ++ List.replicate m (fr + ppOffTU a))
    (List.replicate n (fr + ppOffSV a) ++ List.replicate m (fr + ppOffTV a c))
    (List.replicate n (fr + ppOffSW a) ++ List.replicate m (fr + ppOffTW a c))
    (dL := y.dL) (dR := y.dR) (dO := y.dO) (a := y.pa) (b := y.pb) (out := y.res)
    (S := a.rank ^ n * (2 * c.b - 1) ^ m) (Tsz := a.rank ^ n * (2 * c.b - 1) ^ m) (fr := y.fe)
    (pqtBt a c) (pqtBv a c x n m)
    (by simp [ppLs, ppRsL, ppOs]) ⟨RsL, RsR, XsO⟩
    (ppDesc_rep_seg (A₁ := ppSelU a) (A₂ := c.Um) fun i hi => by
      rw [keep2 _ (by omega)]; exact FdL i hi)
    (ppDesc_rep_seg (A₁ := ppSelV a) (A₂ := c.Vm) fun i hi => by
      rw [keep2 _ (by omega)]; exact FdR i hi)
    (ppDesc_rep_seg (A₁ := ppSelW a) (A₂ := c.Wm) fun i hi => by
      rw [keep2 _ (by omega)]; exact FdO i hi)
    (pqt_tables_rep n m (kp _ (by omega) (by omega) tSU) lSU (kp _ (by omega) (by omega) tTU) lTU)
    (pqt_tables_rep n m (kp _ (by omega) (by omega) tSV) lSV (kp _ (by omega) (by omega) tTV) lTV)
    (pqt_tables_rep n m (kp _ (by omega) (by omega) tSW) lSW (kp _ (by omega) (by omega) tTW) lTW)
    (fun A hA => (hMP A hA).1)
    (fun j _ => ⟨pqt_stage_rep _ _ n m _ _ j (by simp [ppSelU, ppMatOf]; omega)
        (by simp [PpConv.Um, ppMatOf]; omega),
      pqt_stage_rep _ _ n m _ _ j (by simp [ppSelV, ppMatOf]; omega)
        (by simp [PpConv.Vm, ppMatOf]; omega),
      pqt_stage_rep _ _ n m _ _ j (by simp [ppSelW, ppMatOf]; omega)
        (by simp [PpConv.Wm, ppMatOf])⟩)
    (fun A hA r _ x _ => (hMP A hA).2.2.2 r x)
    hbvE hXW hsw (le_trans (Nat.cast_le.2 hBvW) hW)
    ⟨by omega, by omega, by omega⟩
    ⟨pqt_tabb_rep (by omega) (by omega), pqt_tabb_rep (by omega) (by omega),
      pqt_tabb_rep (by omega) (by omega)⟩
    ⟨by omega, by omega⟩ (by omega) (by omega) (by omega)) ?_
    (by pqt_args) (by omega) (by simp only [Expr.cost, List.map, List.sum_cons, List.sum_nil]; omega)
  rintro r3 μ3 ⟨hE, hk3⟩
  rw [pqt_set34' _ hlen']
  -- the gather
  have keep3 : ∀ z < y.pa, μ3 z = μ z := fun z hz => by
    rw [hk3 z ⟨by omega, Or.inl (by omega)⟩, keep2 z hz]
  have hfitG : ∀ i < x.d₁, ∀ j < x.d₃,
      (ppSpread a.rows (a.rows * a.cols) a.cols n i + ppSpread a.cols (a.rows * a.cols) 1 n j) *
        (2 * c.b - 1) ^ m + (2 * c.b - 1) ^ m ≤ ppRs (ppOs a c n m) := fun i _ j _ => by
    rw [RsO, ← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ (ppPair_lt (by omega) (by omega) i j)
  have hbvG : ∀ z < ppRs (ppOs a c n m), |μ3 (y.res + z)| ≤ (pqtBv a c x n m : ℤ) := by
    intro z hz
    rw [hE z hz]
    have lO : (ppOs a c n m).length = n + m := by simp [ppOs]
    have e := ppApply_abs_le _ (fun A h => (hMP A (mO A h)).1) (pqtBt a c) (pqtX a c)
      (fun A h => (hMP A (mO A h)).2.1) (fun A h => (hMP A (mO A h)).2.2.2) _ _ hap z hz
    rw [lO] at e
    refine e.trans ?_
    have B := pqt_bv_le _ (pqtV0 x) (n + m) (n + m) hK1 le_rfl
    unfold pqtBv; exact_mod_cast B.2
  have hDz : ((pqtD a c n m : ℕ) : ℤ) = a.formula.scale ^ n * c.scale ^ m := by
    unfold pqtD; push_cast
    rw [Int.toNat_of_nonneg a.formula.scale_pos.le, Int.toNat_of_nonneg c.scale_pos.le]
  have hD1 : 1 ≤ pqtD a c n m := by
    have : (0 : ℤ) < (pqtD a c n m : ℤ) := by
      rw [hDz]; exact mul_pos (pow_pos a.formula.scale_pos _) (pow_pos c.scale_pos _)
    omega
  have hG : ∀ i < x.d₁, ∀ j < x.d₃, ∀ e < 2 * x.L - 1,
      ppGather (ppSpread a.rows (a.rows * a.cols) a.cols n) (ppSpread a.cols (a.rows * a.cols) 1 n)
        (ppSpread (2 * c.b - 1) c.b 1 m) ((2 * c.b - 1) ^ m) (fun y' => μ3 (y.res + y')) i j e =
        (pqtD a c n m : ℤ) * polyProdCoeff x i j e := by
    intro i hi j hj e he
    rw [pqt_gather_congr _ _ _ _ (ppRs (ppOs a c n m)) i j e (hfitG i hi j hj)
      (r' := ppEvalOut (ppLs a c n m) (ppRsL a c n m) (ppOs a c n m)
        (ppScatter x.d₁ x.d₂ x.L (ppSpread a.rows (a.rows * a.inner) a.inner n)
          (ppSpread a.inner (a.rows * a.inner) 1 n) (c.b ^ m) (fun t => x.A.getD t 0))
        (ppScatter x.d₂ x.d₃ x.L (ppSpread a.inner (a.inner * a.cols) a.cols n)
          (ppSpread a.cols (a.inner * a.cols) 1 n) (c.b ^ m) (fun t => x.B.getD t 0)))]
    · rw [ppPoly_correct_done a c n m x ⟨hr, hw, hcc⟩ h1 h2 h3 hLm hL1 i j e hi hj he, hDz]
    · intro z hz
      rw [hE z hz]
      refine pqt_evalOut_congr _ _ _ (fun t ht => ?_) (fun t ht => ?_) z
      · rw [XsL] at ht
        rw [hso2 _ (Or.inl (by omega)), hS1 t ht]
        refine pqt_scatter_congr _ _ _ _ _ _ (fun u hu => ?_) t
        have hu' : u < x.A.length := by rw [hpre.lenA]; exact hu
        rw [hpre.segA.getD hu' 0]
      · rw [XsR] at ht
        rw [hS2 t ht]
        refine pqt_scatter_congr _ _ _ _ _ _ (fun u hu => ?_) t
        have hu' : u < x.B.length := by rw [hpre.lenB]; exact hu
        rw [hso1 _ (Or.inl (by omega)), hpre.segB.getD hu' 0]
  have k6 : |max a.formula.scale 0| ^ n * |max c.scale 0| ^ m ≤ lim.word := by
    rw [max_eq_left a.formula.scale_pos.le, max_eq_left c.scale_pos.le,
      abs_of_pos a.formula.scale_pos, abs_of_pos c.scale_pos, ← hDz]
    exact le_trans (Nat.cast_le.2 (by unfold pqtW4; omega)) hW
  have hDz' : max a.formula.scale 0 ^ n * max c.scale 0 ^ m = ((pqtD a c n m : ℕ) : ℤ) := by
    rw [max_eq_left a.formula.scale_pos.le, max_eq_left c.scale_pos.le, hDz]
  refine Ends.callToThen (ppGather_meets_done (d := d + 1) (p := 6) (pd := 7) hGath hDiv (μ := μ3)
    (d₁ := x.d₁) (d₃ := x.d₃) (L := x.L) (TI := y.TI) (TJ := y.TJ) (col := y.col)
    (Fm := (2 * c.b - 1) ^ m) (res := y.res) (rsz := ppRs (ppOs a c n m)) (out := x.c)
    (D := pqtD a c n m) (fr := y.fe)
    (ppSpread a.rows (a.rows * a.cols) a.cols n) (ppSpread a.cols (a.rows * a.cols) 1 n)
    (ppSpread (2 * c.b - 1) c.b 1 m) (pqtBv a c x n m) (pqtDt a c x n m) hL1 hD1 pF
    (fun i hi => by rw [keep3 _ (by omega)]; exact FTI i (by omega))
    (fun j hj => by rw [keep3 _ (by omega)]; exact FTJ j (by omega))
    (fun g hg => by rw [keep3 _ (by omega)]; exact Fcol g hg)
    hfitG hbvG
    (fun i hi j hj e he => by rw [hG i hi j hj e he]; exact Dvd.intro _ rfl)
    (fun i hi j hj e he => by
      unfold ppDivTime pqtDt
      have := pqt_gather_abs (ppSpread a.rows (a.rows * a.cols) a.cols n)
        (ppSpread a.cols (a.rows * a.cols) 1 n) (ppSpread (2 * c.b - 1) c.b 1 m)
        ((2 * c.b - 1) ^ m) (fun y' => μ3 (y.res + y')) (pqtBv a c x n m) _ hbvG i j e
        (hfitG i hi j hj)
      have h' : (ppGather (ppSpread a.rows (a.rows * a.cols) a.cols n)
          (ppSpread a.cols (a.rows * a.cols) 1 n) (ppSpread (2 * c.b - 1) c.b 1 m)
          ((2 * c.b - 1) ^ m) (fun y' => μ3 (y.res + y')) i j e).natAbs ≤
          (2 * c.b - 1) ^ m * pqtBv a c x n m := by
        rw [← Int.natCast_natAbs] at this
        exact_mod_cast this
      have := Nat.size_le_size (le_trans (Nat.div_le_self _ (pqtD a c n m)) h')
      omega)
    (le_trans (Nat.cast_le.2 (by unfold pqtW4; omega)) hW) hsw
    ⟨by omega, by omega, by omega, by omega, by omega⟩
    ⟨Or.inl (by omega), Or.inl (by omega), Or.inl (by omega), Or.inl (by omega)⟩
    (by omega) (by omega)) ?_
    (by pqt_args) (by omega) (by simp only [Expr.cost, List.map, List.sum_cons, List.sum_nil]; omega)
  rintro r4 μ4 ⟨hO, hk4⟩
  refine Ends.setTo 0 ⟨pqt_out_seg x fun i hi j hj e he => ?_, fun z hz => ?_⟩
    (by light_side) (by light_time)
  · dsimp only
    rw [hO i hi j hj e he, hG i hi j hj e he]
    exact Int.mul_ediv_cancel_left _ (by omega)
  · dsimp only
    rw [hk4 z ⟨by omega, hz.2⟩, keep3 z (by omega)]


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
# PP-NT: the act procedure (all four phases)
-/

namespace APSPResearch
namespace Modular

open Light ThreeSumApsp

/-- The word need of an act with selector power `n`. -/
def pqtWA (a : SelectorArenaMenuAction) (c : PpConv) (x : PolyProdInst) (n : ℕ) : ℕ :=
  pqtW1 a c x n (Nat.clog c.b x.L) + pqtW3 a c n (Nat.clog c.b x.L) +
  pqtW4 a c x n (Nat.clog c.b x.L) + pqtBt a c + (n + x.d₁ + x.d₂ + x.d₃ + x.L + x.Bd + 3)

/-- The cells of an act above its free pointer. -/
def pqtCA (a : SelectorArenaMenuAction) (c : PpConv) (x : PolyProdInst) (n : ℕ) : ℕ :=
  (pqtLay a c n (Nat.clog c.b x.L) 0).fe +
  4 * (a.rank ^ n * (2 * c.b - 1) ^ Nat.clog c.b x.L) + (n + Nat.clog c.b x.L) +
  2 * Nat.size ((2 * (2 * c.b - 1) ^ Nat.clog c.b x.L + 2) * pqtBv a c x n (Nat.clog c.b x.L)) + 4

/-- The time of an act. -/
def pqtTA (a : SelectorArenaMenuAction) (c : PpConv) (x : PolyProdInst) (n : ℕ) : ℕ :=
  pqtT1 a c x n (Nat.clog c.b x.L) + 120 + pqtT3 a c n (Nat.clog c.b x.L) +
  pqtT4 a c x n (Nat.clog c.b x.L)

theorem pqtLay_fe (a : SelectorArenaMenuAction) (c : PpConv) (n m fr : ℕ) :
    (pqtLay a c n m fr).fe = fr + (pqtLay a c n m 0).fe := by
  simp only [pqtLay]; omega

/-- The procedures used by an act. -/
structure PqtProcs (P : Program) : Prop where
  eval : P[1]? = some (ppEvalBody 2)
  kron : P[2]? = some (ppKronBody 3)
  mode : P[3]? = some ppModeBody
  digit : P[4]? = some ppDigitBody
  scat : P[5]? = some ppScatterBody
  gath : P[6]? = some (ppGatherBody 7)
  div : P[7]? = some ppDivBody
  clog : P[8]? = some ppClogBody
  pow : P[9]? = some ppPowBody
  desc : P[10]? = some ppDescBody

theorem pqt_act_meets {lim : Limits} {P : Program} {d pAct pInst : ℕ} {μ : ℕ → ℤ}
    (a : SelectorArenaMenuAction) (c : PpConv) (x : PolyProdInst) (n fr : ℕ)
    (hAct : P[pAct]? = some (ppActBody a c pInst))
    (hInst : P[pInst]? = some (selectorArenaInstallCoefficientsBody (ppWords a c)))
    (hP : PqtProcs P)
    (hdims : 2 ≤ a.rows ∧ 2 ≤ a.inner ∧ 2 ≤ a.cols ∧ a.rows * a.inner ≤ a.rank ∧
      a.inner * a.cols ≤ a.rank ∧ a.rows * a.cols ≤ a.rank)
    (h1 : x.d₁ ≤ a.rows ^ n) (h2 : x.d₂ ≤ a.inner ^ n) (h3 : x.d₃ ≤ a.cols ^ n)
    (hpre : x.Pre μ fr)
    (hW : ((pqtWA a c x n : ℕ) : ℤ) ≤ lim.word) (hsw : (lim.space : ℤ) ≤ lim.word)
    (hsp : fr + pqtCA a c x n ≤ lim.space) (hd : d + 4 < lim.depth) :
    Meets lim P pAct d (pqtL0 x n fr) μ (pqtTA a c x n)
      fun _ μ' => Seg μ' x.c (polyProdList x) ∧
        KeptBut μ μ' fr x.c (x.d₁ * x.d₃ * (2 * x.L - 1)) := by
  obtain ⟨hr, hw, hcc, hRI, hRJ, hRO⟩ := hdims
  have hb := c.two_le
  have h4 : 4 ≤ a.rows * a.inner := Nat.mul_le_mul hr hw
  have hR1 : 1 ≤ a.rank := by omega
  unfold pqtWA at hW
  unfold pqtCA at hsp
  set m := Nat.clog c.b x.L with hm
  have hLm : x.L ≤ c.b ^ m := Nat.le_pow_clog (by omega) _
  have hle : ∀ z : ℕ, z ≤ _ → (z : ℤ) ≤ lim.word := fun z h => le_trans (Nat.cast_le.2 h) hW
  have hfe := pqtLay_fe a c n m fr
  have hfe0 : fr + (pqtLay a c n m 0).fe ≤ lim.space := by omega
  have hoff : (pqtLay a c n m 0).dL = ppOffEnd a c := by simp [pqtLay]
  have hdLfr : (pqtLay a c n m fr).dL = fr + ppOffEnd a c := by simp [pqtLay]
  have hfeL : (pqtLay a c n m 0).dL ≤ (pqtLay a c n m 0).fe := by simp only [pqtLay]; omega
  have hwl : 2 + (ppWords a c).length = ppOffEnd a c := by
    simp only [ppWords, List.length_append, ppOffEnd, ppOffTW, ppOffTV, ppOffTU, ppOffSW, ppOffSV]
    omega
  have hbA := hpre.belowA; have hbB := hpre.belowB; have hbC := hpre.belowC
  have hspw : ∀ z : ℕ, z ≤ lim.space → (z : ℤ) ≤ lim.word :=
    fun z h => le_trans (Nat.cast_le.2 h) hsw
  have hnw : ((n + x.d₁ + x.d₂ + x.d₃ + x.L + x.Bd : ℕ) : ℤ) ≤ lim.word :=
    hle (n + x.d₁ + x.d₂ + x.d₃ + x.L + x.Bd) (by omega)
  refine Meets.of_body hAct ?_
  unfold ppActBody pqtTA
  refine Ends.seq (pqtT1 a c x n m) (120 + pqtT3 a c n m + pqtT4 a c x n m) (Ends.mono (pqt_phase1 a c x n fr hInst hP.clog hP.pow
    ⟨hr, hw, hcc, hR1⟩
    (by have := a.formula.scale_pos; omega) (by have := c.scale_pos; omega)
    (hle (pqtW1 a c x n m) (by omega))
    (fun z hz => (pqt_word_le hz).trans (hle _ (by omega))) hsw (by omega)
    (hspw _ (by omega)) hnw (by omega)) le_rfl ?_) (by simp only [hm]; omega)
  rintro σ1 ⟨μ1, rfl, hseg1, hso1⟩
  refine Ends.seq 120 (pqtT3 a c n m + pqtT4 a c x n m) (Ends.mono (pqt_phase2 (μ := μ1) a c x n m fr
    (by omega) hsw (hle 3 (by omega))) le_rfl ?_) (by omega)
  rintro σ2 rfl
  refine Ends.seq (pqtT3 a c n m) (pqtT4 a c x n m) (Ends.mono (pqt_phase3 (μ := μ1) a c x n m fr hP.desc hP.digit
    ⟨hr, hw, hcc, hR1⟩ (hle (pqtW3 a c n m) (by omega)) hsw (by omega) (by omega))
    le_rfl ?_) le_rfl
  rintro σ3 ⟨r, μ3, rfl, hag, hF⟩
  have keep : ∀ z < fr, μ3 z = μ z := fun z hz => by
    rw [hag z (Or.inl (by omega)), hso1 z (Or.inl (by omega))]
  refine Ends.mono (pqt_phase4 (μ := μ3) a c x n m fr r hP.scat hP.eval hP.kron hP.mode hP.gath
    hP.div ⟨hr, hw, hcc, hRI, hRJ, hRO⟩ h1 h2 h3 hLm (pqt_Pre_keep hpre keep)
    (hseg1.congr fun i hi => hag _ (Or.inl (by omega))) hF (hle (pqtW4 a c x n m) (by omega)) hsw
    (by omega) (by omega)) le_rfl ?_
  rintro σ4 ⟨hseg, hkb⟩
  exact ⟨hseg, fun z hz => by rw [hkb z hz, keep z hz.1]⟩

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
# PP-NT: selection of the cheapest action and dispatch
-/

namespace APSPResearch
namespace Modular

open Light ThreeSumApsp

theorem pqt_frame_setLocal_twice (l : List ℤ) (x : ℕ) (z z' : ℤ) :
    frame (setLocal (setLocal l x z) x z') = frame (setLocal l x z') := by
  funext y; simp only [frame_setLocal]; split_ifs <;> rfl

theorem pqt_frame_setLocal_self (l : List ℤ) (x : ℕ) :
    frame (setLocal l x (frame l x)) = frame l := by
  funext y; simp only [frame_setLocal]; split_ifs with h <;> simp [h]

/-- The arguments of an act, read from the top frame. -/
def pqtActArgs : List Expr := [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 16, v 8]

theorem pqt_chain {lim : Limits} {P : Program} {d : ℕ} {μ : ℕ → ℤ} {T : ℕ} {Q : State → Prop}
    (cnt : ℕ) (hcw : (cnt : ℤ) ≤ lim.word) :
    ∀ (pAct i : ℕ) (l : List ℤ), i < cnt → frame l 15 = i →
      (∀ z : ℤ, Ends lim P d (.call (pAct + i) pqtActArgs 17) ⟨frame (setLocal l 15 z), μ⟩ T Q) →
      Ends lim P d (ppChain pAct cnt) ⟨frame l, μ⟩ (T + 10 * cnt) Q := by
  induction cnt with
  | zero => intro _ _ _ h; omega
  | succ cnt ih =>
    intro pAct i l hi hl hcall
    cases cnt with
    | zero =>
      obtain rfl : i = 0 := by omega
      have := hcall (frame l 15)
      rw [pqt_frame_setLocal_self] at this
      exact Ends.mono this (by omega) fun _ h => h
    | succ cnt =>
      have hw : ((cnt + 1 : ℕ) : ℤ) ≤ lim.word := by push_cast at hcw ⊢; omega
      show Ends lim P d (.ite (v 15 =' k 0) (.call pAct pqtActArgs 17)
        (.set 15 (v 15 -' k 1) ;; ppChain (pAct + 1) (cnt + 1))) _ _ _
      have hl' : l.getD 15 0 = i := hl
      have hl'' : l[15]?.getD 0 = (i : ℤ) := by simpa [frame] using hl
      have hcw' := hcw
      push_cast at hcw'
      refine Ends.iteLast (fun hc => ?_) (fun hc => ?_) ?_ (by simp [Cond.cost, Expr.cost]; omega)
      · have h0 : i = 0 := by
          simp only [Cond.Holds, Expr.val, hl] at hc; omega
        subst h0
        have := hcall (frame l 15)
        rw [pqt_frame_setLocal_self] at this
        exact Ends.mono this (by simp [Cond.cost, Expr.cost]; omega) fun _ h => h
      · have h0 : i ≠ 0 := by
          intro h; subst h; apply hc; show frame l 15 = ((0 : ℕ) : ℤ); exact hl
        refine Ends.setToThen ((i - 1 : ℕ) : ℤ) ?_ ?_ (by simp [Cond.cost, Expr.cost]; omega)
        · refine Ends.mono (ih hw (pAct + 1) (i - 1) _ (by omega) (by rw [frame_setLocal]; simp)
            fun z => ?_) (by simp [Cond.cost, Expr.cost]; omega) fun _ h => h
          rw [pqt_frame_setLocal_twice, show pAct + 1 + (i - 1) = pAct + i by omega]
          exact hcall z
        · simp [Expr.Gives, Expr.Safe, Expr.val, Op.eval, Limits.Addr, abs_le, frame, hl']
          and_intros <;> push_cast <;> omega
      · simp [Cond.Safe, Expr.Safe, Expr.val, Op.eval, Limits.Addr, abs_le, frame, hl']
        and_intros <;> push_cast <;> omega

/-! ## The cost block -/

/-- The top arguments. -/
def pqtT0 (x : PolyProdInst) (fr : ℕ) : List ℤ :=
  [(x.d₁ : ℤ), x.d₂, x.d₃, x.L, x.Bd, x.a, x.b, x.c, fr]

def pqtCostW (a : SelectorArenaMenuAction) (x : PolyProdInst) : ℕ :=
  a.rows * (x.d₁ + 1) + a.inner * (x.d₂ + 1) + a.cols * (x.d₃ + 1) +
  (a.rank ^ ppN a x.d₁ x.d₂ x.d₃ + a.rank + ppN a x.d₁ x.d₂ x.d₃ + 1)

def pqtCostT (a : SelectorArenaMenuAction) (x : PolyProdInst) : ℕ :=
  ppClogTime a.rows x.d₁ + ppClogTime a.inner x.d₂ + ppClogTime a.cols x.d₃ +
  ppPowTime (ppN a x.d₁ x.d₂ x.d₃) + 60

theorem pqt_costBlock {lim : Limits} {P : Program} {d : ℕ} {μ : ℕ → ℤ}
    (a : SelectorArenaMenuAction) (x : PolyProdInst) (fr : ℕ) (g9 g10 g11 g12 g13 b i p : ℤ)
    (hClog : P[8]? = some ppClogBody) (hPow : P[9]? = some ppPowBody)
    (hdims : 2 ≤ a.rows ∧ 2 ≤ a.inner ∧ 2 ≤ a.cols ∧ 1 ≤ a.rank)
    (hW : ((pqtCostW a x : ℕ) : ℤ) ≤ lim.word) (hd : d < lim.depth) :
    Ends lim P d (ppCostBlock a) ⟨frame (pqtT0 x fr ++ [g9, g10, g11, g12, g13, b, i, p]), μ⟩
      (pqtCostT a x) fun σ' => σ' = ⟨frame (pqtT0 x fr ++ [(Nat.clog a.rows x.d₁ : ℤ),
        Nat.clog a.inner x.d₂, Nat.clog a.cols x.d₃, ppN a x.d₁ x.d₂ x.d₃,
        ((a.rank ^ ppN a x.d₁ x.d₂ x.d₃ : ℕ) : ℤ), b, i, p]), μ⟩ := by
  obtain ⟨hr, hw, hc, hR⟩ := hdims
  have hle : ∀ z : ℕ, z ≤ pqtCostW a x → (z : ℤ) ≤ lim.word :=
    fun z h => le_trans (Nat.cast_le.2 h) hW
  have k1 := hle (a.rows * (x.d₁ + 1)) (by unfold pqtCostW; omega)
  have k2 := hle (a.inner * (x.d₂ + 1)) (by unfold pqtCostW; omega)
  have k3 := hle (a.cols * (x.d₃ + 1)) (by unfold pqtCostW; omega)
  have k4 := hle (a.rank ^ ppN a x.d₁ x.d₂ x.d₃ + a.rank + ppN a x.d₁ x.d₂ x.d₃ + 1)
    (by unfold pqtCostW; omega)
  have m1 : x.d₁ ≤ a.rows * (x.d₁ + 1) := by nlinarith
  have m2 : x.d₂ ≤ a.inner * (x.d₂ + 1) := by nlinarith
  have m3 : x.d₃ ≤ a.cols * (x.d₃ + 1) := by nlinarith
  have m4 : a.rows ≤ a.rows * (x.d₁ + 1) := Nat.le_mul_of_pos_right _ (by omega)
  have m5 : a.inner ≤ a.inner * (x.d₂ + 1) := Nat.le_mul_of_pos_right _ (by omega)
  have m6 : a.cols ≤ a.cols * (x.d₃ + 1) := Nat.le_mul_of_pos_right _ (by omega)
  have c1 : Nat.clog a.rows x.d₁ ≤ x.d₁ :=
    (Nat.clog_le_iff_le_pow (by omega)).2 (Nat.lt_pow_self (by omega : 1 < a.rows)).le
  have c2 : Nat.clog a.inner x.d₂ ≤ x.d₂ :=
    (Nat.clog_le_iff_le_pow (by omega)).2 (Nat.lt_pow_self (by omega : 1 < a.inner)).le
  have c3 : Nat.clog a.cols x.d₃ ≤ x.d₃ :=
    (Nat.clog_le_iff_le_pow (by omega)).2 (Nat.lt_pow_self (by omega : 1 < a.cols)).le
  have hN : ppN a x.d₁ x.d₂ x.d₃ = max (max (Nat.clog a.rows x.d₁) (Nat.clog a.inner x.d₂))
      (Nat.clog a.cols x.d₃) := by unfold ppN; rw [max_assoc]
  have hNle : ppN a x.d₁ x.d₂ x.d₃ ≤ x.d₁ + x.d₂ + x.d₃ := by rw [hN]; omega
  have q1 := hle a.rows (le_trans m4 (by unfold pqtCostW; omega))
  have q2 := hle a.inner (le_trans m5 (by unfold pqtCostW; omega))
  have q3 := hle a.cols (le_trans m6 (by unfold pqtCostW; omega))
  have q4 := hle x.d₁ (le_trans m1 (by unfold pqtCostW; omega))
  have q5 := hle x.d₂ (le_trans m2 (by unfold pqtCostW; omega))
  have q6 := hle x.d₃ (le_trans m3 (by unfold pqtCostW; omega))
  have q7 := hle a.rank (by unfold pqtCostW; omega)
  have q8 := hle (ppN a x.d₁ x.d₂ x.d₃) (by unfold pqtCostW; omega)
  push_cast at k1 k2 k3 k4
  unfold ppCostBlock pqtCostT
  refine Ends.callToThen (ppClog_meets (d := d + 1) hClog (base := a.rows) (dd := x.d₁) hr
    (by push_cast; exact k1)) ?_ (by simp [pqtT0, frame]; omega) hd (by simp only [ppClogTime, Expr.cost, List.map, List.sum_cons, List.sum_nil]; omega)
  rintro r μ2 ⟨rfl, hμ⟩
  subst μ2
  refine Ends.callToThen (ppClog_meets (d := d + 1) hClog (base := a.inner) (dd := x.d₂) hw
    (by push_cast; exact k2)) ?_ (by simp [pqtT0, frame]; omega) hd (by simp only [ppClogTime, Expr.cost, List.map, List.sum_cons, List.sum_nil]; omega)
  rintro r μ2 ⟨rfl, hμ⟩
  subst μ2
  refine Ends.callToThen (ppClog_meets (d := d + 1) hClog (base := a.cols) (dd := x.d₃) hc
    (by push_cast; exact k3)) ?_ (by simp [pqtT0, frame]; omega) hd (by simp only [ppClogTime, Expr.cost, List.map, List.sum_cons, List.sum_nil]; omega)
  rintro r μ2 ⟨rfl, hμ⟩
  subst μ2
  simp only [pqtT0, List.cons_append, List.nil_append, setLocal]
  set c9 := Nat.clog a.rows x.d₁ with hc9
  set c10 := Nat.clog a.inner x.d₂ with hc10
  set c11 := Nat.clog a.cols x.d₃ with hc11
  refine Ends.setToThen (c9 : ℤ) ?_ (by simp [Expr.Gives, Expr.Safe, Expr.val, frame])
    (by simp [Expr.cost]; omega)
  simp only [setLocal]
  have K2 : ∀ v12 : ℕ, v12 = max (max c9 c10) c11 → ∀ T',
      ppPowTime (ppN a x.d₁ x.d₂ x.d₃) + 10 ≤ T' →
      Ends lim P d (.call 9 [k a.rank, v 12] 13)
        ⟨frame [(x.d₁ : ℤ), x.d₂, x.d₃, x.L, x.Bd, x.a, x.b, x.c, fr, c9, c10, c11, v12, g13, b, i, p],
          μ⟩ T' fun σ' => σ' = ⟨frame (pqtT0 x fr ++ [(c9 : ℤ), c10, c11, ppN a x.d₁ x.d₂ x.d₃,
            ((a.rank ^ ppN a x.d₁ x.d₂ x.d₃ : ℕ) : ℤ), b, i, p]), μ⟩ := by
    intro v12 hv T' hT'
    rw [← hN] at hv; subst hv
    refine pqt_powLast hPow (base := a.rank) (e := ppN a x.d₁ x.d₂ x.d₃) hR
      (by push_cast; exact k4) (by simp [frame]; omega) hd
      (by simp only [Expr.cost, List.map, List.sum_cons, List.sum_nil]; omega) ?_
    simp [setLocal, pqtT0]
  have K1 : ∀ v12 : ℕ, v12 = max c9 c10 → ∀ T', ppPowTime (ppN a x.d₁ x.d₂ x.d₃) + 20 ≤ T' →
      Ends lim P d (.ite (v 12 <' v 11) (.set 12 (v 11)) .skip ;; .call 9 [k a.rank, v 12] 13)
        ⟨frame [(x.d₁ : ℤ), x.d₂, x.d₃, x.L, x.Bd, x.a, x.b, x.c, fr, c9, c10, c11, v12, g13, b, i, p],
          μ⟩ T' fun σ' => σ' = ⟨frame (pqtT0 x fr ++ [(c9 : ℤ), c10, c11, ppN a x.d₁ x.d₂ x.d₃,
            ((a.rank ^ ppN a x.d₁ x.d₂ x.d₃ : ℕ) : ℤ), b, i, p]), μ⟩ := by
    intro v12 hv T' hT'
    refine Ends.iteThen (fun hcnd => ?_) (fun hcnd => ?_) (by simp [Cond.Safe, Expr.Safe, Expr.val, frame, abs_le] <;> omega)
      (by simp [Cond.cost, Expr.cost]; omega)
    · have hlt : v12 < c11 := by simpa [Cond.Holds, Expr.val, frame] using hcnd
      refine Ends.setToThen (c11 : ℤ) ?_ (by simp [Expr.Gives, Expr.Safe, Expr.val, frame])
        (by simp [Expr.cost]; omega)
      simp only [setLocal]
      exact K2 c11 (by omega) _ (by simp [Cond.cost, Expr.cost]; omega)
    · have hlt : ¬ v12 < c11 := by simpa [Cond.Holds, Expr.val, frame] using hcnd
      exact Ends.skipThen (K2 v12 (by omega) _ (by simp [Cond.cost, Expr.cost]; omega))
  refine Ends.iteThen (fun hcnd => ?_) (fun hcnd => ?_) (by simp [Cond.Safe, Expr.Safe, Expr.val, frame, abs_le] <;> omega)
    (by simp [Cond.cost, Expr.cost]; omega)
  · have hlt : c9 < c10 := by simpa [Cond.Holds, Expr.val, frame] using hcnd
    refine Ends.setToThen (c10 : ℤ) ?_ (by simp [Expr.Gives, Expr.Safe, Expr.val, frame])
      (by simp [Expr.cost]; omega)
    simp only [setLocal]
    exact K1 c10 (by omega) _ (by simp only [Cond.cost, Expr.cost, pqtCostT, List.map, List.sum_cons, List.sum_nil]; omega)
  · have hlt : ¬ c9 < c10 := by simpa [Cond.Holds, Expr.val, frame] using hcnd
    exact Ends.skipThen (K1 c9 (by omega) _ (by simp only [Cond.cost, Expr.cost, pqtCostT, List.map, List.sum_cons, List.sum_nil]; omega))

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
# PP-NT: the top procedure (selection invariant, dispatch)

`ppTopBody` runs on the 9-local frame `pqtT0 x fr`; since `frame (l ++ replicate 8 0) = frame l`,
this is the padded 17-local frame of `pqt_costBlock`, so no extra padding body is needed and the
program is `ppProg pl` itself.
-/

namespace APSPResearch
namespace Modular

open Light ThreeSumApsp

/-! ## The minimum -/

theorem pqt_minList_mem : ∀ l : List ℕ, l ≠ [] → ppMinList l ∈ l
  | [], h => (h rfl).elim
  | [x], _ => by simp [ppMinList]
  | x :: y :: ys, _ => by
    have ih := pqt_minList_mem (y :: ys) (by simp)
    show min x (ppMinList (y :: ys)) ∈ x :: y :: ys
    rcases min_choice x (ppMinList (y :: ys)) with h | h <;> rw [h]
    · simp
    · exact List.mem_cons_of_mem _ ih

theorem pqt_minList_le : ∀ l : List ℕ, ∀ z ∈ l, ppMinList l ≤ z
  | [], z, h => by simp at h
  | [x], z, h => by simp at h; simp [ppMinList, h]
  | x :: y :: ys, z, h => by
    have ih := pqt_minList_le (y :: ys)
    show min x (ppMinList (y :: ys)) ≤ z
    rcases List.mem_cons.1 h with rfl | h
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (ih z h)

theorem pqt_minList_eq (l : List ℕ) (y : ℕ) (hy : y ∈ l) (hle : ∀ z ∈ l, y ≤ z) :
    ppMinList l = y :=
  le_antisymm (pqt_minList_le l y hy) (hle _ (pqt_minList_mem l (List.ne_nil_of_mem hy)))

/-- The cost of an action on an instance. -/
def pqtCf (a : SelectorArenaMenuAction) (x : PolyProdInst) : ℕ := a.rank ^ ppN a x.d₁ x.d₂ x.d₃

theorem pqt_cost_eq (pl : PpPlan) (x : PolyProdInst) (j : ℕ) (hj : j < pl.acts.length)
    (hle : ∀ a ∈ pl.acts, pqtCf pl.acts[j] x ≤ pqtCf a x) :
    ppCost pl x.d₁ x.d₂ x.d₃ = pqtCf pl.acts[j] x := by
  unfold ppCost
  refine pqt_minList_eq _ _ (List.mem_map.2 ⟨pl.acts[j], List.getElem_mem hj, rfl⟩) ?_
  intro z hz
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hz
  exact hle a ha

/-! ## The program -/

theorem pqt_prog_act (pl : PpPlan) (R : Program) {t : ℕ} (ht : t < pl.acts.length) :
    (ppProg pl ++ R)[11 + t]? =
      some (ppActBody pl.acts[t] pl.conv (11 + pl.acts.length + t)) := by
  unfold ppProg
  rw [List.append_assoc, List.append_assoc, List.getElem?_append_right (by simp),
    List.getElem?_append_left (by simp; omega)]
  simp [ht]

theorem pqt_prog_inst (pl : PpPlan) (R : Program) {t : ℕ} (ht : t < pl.acts.length) :
    (ppProg pl ++ R)[11 + pl.acts.length + t]? =
      some (selectorArenaInstallCoefficientsBody (ppWords pl.acts[t] pl.conv)) := by
  unfold ppProg
  rw [List.append_assoc, List.append_assoc, List.getElem?_append_right (by simp <;> omega),
    List.getElem?_append_right (by simp <;> omega), List.getElem?_append_left (by simp; omega)]
  simp [show 11 + pl.acts.length + t - 11 - pl.acts.length = t by omega, ht]

theorem pqt_prog_procs (pl : PpPlan) (R : Program) : PqtProcs (ppProg pl ++ R) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rfl


/-! ## The selection loop -/

theorem pqt_T0_set (x : PolyProdInst) (fr j : ℕ) (l : List ℤ) (z : ℤ) :
    setLocal (pqtT0 x fr ++ l) (9 + j) z = pqtT0 x fr ++ setLocal l j z :=
  pqt_setLocal_append (pqtT0 x fr) l j z

/-- What the selection blocks leave: locals 14–16 hold the cost, index and power of a minimizer
among the old best and the actions seen. -/
def PqtSelPost (x : PolyProdInst) (fr : ℕ) (μ : ℕ → ℤ) (as : List SelectorArenaMenuAction)
    (t best idx pow : ℕ) (σ : State) : Prop :=
  ∃ (h9 h10 h11 h12 h13 : ℤ) (best' idx' pow' : ℕ),
    σ = ⟨frame (pqtT0 x fr ++ [h9, h10, h11, h12, h13, (best' : ℤ), (idx' : ℤ), (pow' : ℤ)]), μ⟩ ∧
    best' ≤ best ∧ (∀ a ∈ as, best' ≤ pqtCf a x) ∧
    ((best' = best ∧ idx' = idx ∧ pow' = pow) ∨
      ∃ j, ∃ hj : j < as.length, best' = pqtCf as[j] x ∧ idx' = t + j ∧
        pow' = ppN as[j] x.d₁ x.d₂ x.d₃)

theorem pqt_selBlocks {lim : Limits} {P : Program} {d : ℕ} {μ : ℕ → ℤ} (x : PolyProdInst)
    (fr : ℕ) (hClog : P[8]? = some ppClogBody) (hPow : P[9]? = some ppPowBody)
    (hd : d < lim.depth) :
    ∀ (as : List SelectorArenaMenuAction) (t : ℕ) (g9 g10 g11 g12 g13 : ℤ) (best idx pow : ℕ),
      (∀ a ∈ as, (2 ≤ a.rows ∧ 2 ≤ a.inner ∧ 2 ≤ a.cols ∧ 1 ≤ a.rank) ∧
        ((pqtCostW a x : ℕ) : ℤ) ≤ lim.word) →
      ((t + as.length : ℕ) : ℤ) ≤ lim.word → ((best : ℕ) : ℤ) ≤ lim.word →
      Ends lim P d (ppSelBlocks t as)
        ⟨frame (pqtT0 x fr ++ [g9, g10, g11, g12, g13, (best : ℤ), (idx : ℤ), (pow : ℤ)]), μ⟩
        (as.map fun a => pqtCostT a x + 40).sum (PqtSelPost x fr μ as t best idx pow) := by
  intro as
  induction as with
  | nil =>
    intro t g9 g10 g11 g12 g13 best idx pow _ _ _
    exact Ends.skip ⟨g9, g10, g11, g12, g13, best, idx, pow, rfl, le_rfl, by simp,
      Or.inl ⟨rfl, rfl, rfl⟩⟩
  | cons a as ih =>
    intro t g9 g10 g11 g12 g13 best idx pow has ht hb
    obtain ⟨hdims, hW⟩ := has a (List.mem_cons_self ..)
    have has' : ∀ a ∈ as, _ := fun a' h => has a' (List.mem_cons_of_mem _ h)
    have ht' : ((t + 1 + as.length : ℕ) : ℤ) ≤ lim.word := by
      simp only [List.length_cons] at ht; push_cast at ht ⊢; omega
    have hcw : ((a.rank ^ ppN a x.d₁ x.d₂ x.d₃ : ℕ) : ℤ) ≤ lim.word :=
      le_trans (Nat.cast_le.2 (by unfold pqtCostW; omega)) hW
    have htw : ((t : ℕ) : ℤ) ≤ lim.word := le_trans (Nat.cast_le.2 (by simp)) ht
    show Ends lim P d (ppCostBlock a ;; (.ite (v 13 <' v 14)
      (.set 14 (v 13) ;; .set 15 (k t) ;; .set 16 (v 12)) .skip ;; ppSelBlocks (t + 1) as)) _ _ _
    simp only [List.map_cons, List.sum_cons]
    refine Ends.seq (pqtCostT a x) (40 + (as.map fun a => pqtCostT a x + 40).sum)
      ((pqt_costBlock a x fr g9 g10 g11 g12 g13 best idx pow hClog hPow hdims hW hd).mono le_rfl
        ?_) (by omega)
    rintro σ rfl
    set N := ppN a x.d₁ x.d₂ x.d₃ with hN
    set cst := a.rank ^ N with hcst
    have hpost : ∀ (best' idx' pow' : ℕ) (σ : State),
        PqtSelPost x fr μ as (t + 1) best' idx' pow' σ →
        ((best' = cst ∧ idx' = t ∧ pow' = N ∧ cst < best) ∨
          (best' = best ∧ idx' = idx ∧ pow' = pow ∧ best ≤ cst)) →
        PqtSelPost x fr μ (a :: as) t best idx pow σ := by
      rintro best' idx' pow' σ ⟨h9, h10, h11, h12, h13, b'', i'', p'', rfl, hle, hall, hor⟩ hcase
      refine ⟨h9, h10, h11, h12, h13, b'', i'', p'', rfl, ?_, ?_, ?_⟩
      · rcases hcase with ⟨rfl, -, -, hlt⟩ | ⟨rfl, -, -, -⟩ <;> omega
      · intro a' ha'
        rcases List.mem_cons.1 ha' with rfl | ha'
        · show b'' ≤ cst
          rcases hcase with ⟨rfl, -, -, -⟩ | ⟨rfl, -, -, hle'⟩ <;> omega
        · exact hall a' ha'
      · rcases hor with ⟨rfl, rfl, rfl⟩ | ⟨j, hj, h1, h2, h3⟩
        · rcases hcase with ⟨rfl, rfl, rfl, -⟩ | h
          · exact Or.inr ⟨0, by simp, by simp [pqtCf, hcst, hN], by simp, by simp [hN]⟩
          · exact Or.inl ⟨h.1, h.2.1, h.2.2.1⟩
        · exact Or.inr ⟨j + 1, by simp; omega, by simpa using h1, by omega, by simpa using h3⟩
    refine Ends.iteThen (fun hc => ?_) (fun hc => ?_)
      (by simp [Cond.Safe, Expr.Safe, Expr.val, frame, pqtT0, abs_le] <;> omega)
      (by simp [Cond.cost, Expr.cost] <;> omega)
    · have hlt : cst < best := by
        simp [Cond.Holds, Expr.val, frame, pqtT0] at hc; exact_mod_cast hc
      refine Ends.seqAssoc (Ends.setToThen (cst : ℤ) ?_
        (by simp [Expr.Gives, Expr.Safe, Expr.val, frame, pqtT0]) (by simp [Expr.cost]; omega))
      rw [show (14 : ℕ) = 9 + 5 from rfl, pqt_T0_set]
      simp only [setLocal]
      refine Ends.seqAssoc (Ends.setToThen ((t : ℕ) : ℤ) ?_
        (by simp [Expr.Gives, Expr.Safe, Expr.val, abs_le]; omega) (by simp [Expr.cost]; omega))
      rw [show (15 : ℕ) = 9 + 6 from rfl, pqt_T0_set]
      simp only [setLocal]
      refine Ends.setToThen ((N : ℕ) : ℤ) ?_
        (by simp [Expr.Gives, Expr.Safe, Expr.val, frame, pqtT0]) (by simp [Expr.cost]; omega)
      rw [show (16 : ℕ) = 9 + 7 from rfl, pqt_T0_set]
      simp only [setLocal]
      refine Ends.mono (ih (t + 1) _ _ _ _ _ cst t N has' ht' hcw) (by simp [Cond.cost, Expr.cost]; omega)
        fun σ h => hpost cst t N σ h (Or.inl ⟨rfl, rfl, rfl, hlt⟩)
    · have hlt : ¬ cst < best := by
        simp [Cond.Holds, Expr.val, frame, pqtT0] at hc; exact_mod_cast not_lt.2 hc
      refine Ends.skipThen (Ends.mono (ih (t + 1) _ _ _ _ _ best idx pow has' ht' hb)
        (by simp [Cond.cost, Expr.cost]; omega)
        fun σ h => hpost best idx pow σ h (Or.inr ⟨rfl, rfl, rfl, by omega⟩))

/-! ## The top body -/

/-- The selection and dispatch time (without the act). -/
def pqtSelT (pl : PpPlan) (x : PolyProdInst) : ℕ :=
  (pl.acts.map fun a => pqtCostT a x + 40).sum + 10 * pl.acts.length + 100

theorem pqt_dims_le {a : SelectorArenaMenuAction} {N : ℕ} (x : PolyProdInst)
    (hdims : 2 ≤ a.rows ∧ 2 ≤ a.inner ∧ 2 ≤ a.cols) (hN : N = ppN a x.d₁ x.d₂ x.d₃) :
    x.d₁ ≤ a.rows ^ N ∧ x.d₂ ≤ a.inner ^ N ∧ x.d₃ ≤ a.cols ^ N := by
  obtain ⟨hr, hw, hc⟩ := hdims
  subst hN
  refine ⟨(Nat.le_pow_clog (by omega) _).trans (Nat.pow_le_pow_right (by omega) ?_),
    (Nat.le_pow_clog (by omega) _).trans (Nat.pow_le_pow_right (by omega) ?_),
    (Nat.le_pow_clog (by omega) _).trans (Nat.pow_le_pow_right (by omega) ?_)⟩ <;>
    simp only [ppN] <;> omega

theorem pqt_top {lim : Limits} {R : Program} {d : ℕ} {μ : ℕ → ℤ} (pl : PpPlan)
    (x : PolyProdInst) (fr T : ℕ) (hpre : x.Pre μ fr)
    (hW : ∀ a ∈ pl.acts, ((pqtCostW a x : ℕ) : ℤ) ≤ lim.word ∧
      ((pqtWA a pl.conv x (ppN a x.d₁ x.d₂ x.d₃) : ℕ) : ℤ) ≤ lim.word)
    (hlen : ((pl.acts.length : ℕ) : ℤ) ≤ lim.word)
    (hsp : ∀ a ∈ pl.acts, fr + pqtCA a pl.conv x (ppN a x.d₁ x.d₂ x.d₃) ≤ lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hd : d + 6 ≤ lim.depth)
    (hT : ∀ j (hj : j < pl.acts.length), ppCost pl x.d₁ x.d₂ x.d₃ = pqtCf pl.acts[j] x →
      pqtSelT pl x + pqtTA pl.acts[j] pl.conv x (ppN pl.acts[j] x.d₁ x.d₂ x.d₃) ≤ T) :
    Ends lim (ppProg pl ++ R) d (ppTopBody pl.acts) ⟨frame (pqtT0 x fr), μ⟩ T
      (fun σ' => polyProdTask.Post x μ fr (σ'.loc 0) σ'.mem) := by
  have hP := pqt_prog_procs pl R
  have hdim : ∀ a ∈ pl.acts, 2 ≤ a.rows ∧ 2 ≤ a.inner ∧ 2 ≤ a.cols ∧ 1 ≤ a.rank := by
    intro a ha
    obtain ⟨h1, h2, h3, h4, -, -⟩ := pl.dims a ha
    exact ⟨h1, h2, h3, by nlinarith⟩
  -- a minimizer exists, so the selection time fits
  have hsel : pqtSelT pl x ≤ T := by
    have hm := pqt_minList_mem (pl.acts.map fun a => pqtCf a x) (by simpa using pl.acts_ne)
    obtain ⟨a, ha, hae⟩ := List.mem_map.1 hm
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ha
    exact le_trans (Nat.le_add_right _ _) (hT j hj (by
      show ppMinList (pl.acts.map fun a => pqtCf a x) = _; exact hae.symm))
  have hd' : d < lim.depth := by omega
  -- the chosen action
  have hchain : ∀ (h9 h10 h11 h12 h13 : ℤ) (best' idx' pow' : ℕ) (hi : idx' < pl.acts.length),
      pow' = ppN pl.acts[idx'] x.d₁ x.d₂ x.d₃ → ppCost pl x.d₁ x.d₂ x.d₃ = pqtCf pl.acts[idx'] x →
      Ends lim (ppProg pl ++ R) d (ppChain 11 pl.acts.length ;; .set 0 (k 0))
        ⟨frame (pqtT0 x fr ++ [h9, h10, h11, h12, h13, (best' : ℤ), (idx' : ℤ), (pow' : ℤ)]), μ⟩
        (T - (pqtSelT pl x - 10 * pl.acts.length - 60))
        (fun σ' => polyProdTask.Post x μ fr (σ'.loc 0) σ'.mem) := by
    intro h9 h10 h11 h12 h13 best' idx' pow' hi hpow hcost
    have hTj := hT idx' hi hcost
    set a := pl.acts[idx'] with ha_def
    have ha : a ∈ pl.acts := List.getElem_mem hi
    obtain ⟨hd1, hd2, hd3⟩ := pqt_dims_le x ⟨(hdim a ha).1, (hdim a ha).2.1, (hdim a ha).2.2.1⟩ hpow
    have hact := pqt_act_meets (d := d + 1) (pAct := 11 + idx') (pInst := 11 + pl.acts.length + idx')
      a pl.conv x pow' fr (pqt_prog_act pl R hi) (pqt_prog_inst pl R hi) hP (pl.dims a ha)
      hd1 hd2 hd3 hpre (by rw [hpow]; exact (hW a ha).2) hsw (by rw [hpow]; exact hsp a ha)
      (by omega)
    refine Ends.seq (10 * pl.acts.length + (12 + pqtTA a pl.conv x pow')) 10 ?_ ?_
    · refine Ends.mono (pqt_chain (T := 12 + pqtTA a pl.conv x pow') pl.acts.length hlen 11 idx' _ hi (by simp [frame, pqtT0])
        fun z => ?_) (by omega) fun _ h => h
      refine Ends.callTo hact (fun r μ' hR => ?_) ?_ (by omega)
        (by simp [pqtActArgs, Expr.cost])
      · exact Ends.setTo 0 hR (by simp; omega) (by simp [Expr.cost])
      · rw [show (15 : ℕ) = 9 + 6 from rfl, pqt_T0_set]
        simp [pqtActArgs, pqtL0, pqtT0, Expr.Safe, Expr.val, frame, setLocal]
    · subst hpow
      unfold pqtSelT at hTj ⊢
      omega
  obtain ⟨a, as, hacts⟩ : ∃ a as, pl.acts = a :: as := List.exists_cons_of_ne_nil pl.acts_ne
  have ha : a ∈ pl.acts := hacts ▸ List.mem_cons_self ..
  have has : ∀ a' ∈ as, (2 ≤ a'.rows ∧ 2 ≤ a'.inner ∧ 2 ≤ a'.cols ∧ 1 ≤ a'.rank) ∧
      ((pqtCostW a' x : ℕ) : ℤ) ≤ lim.word := fun a' h' => by
    have : a' ∈ pl.acts := hacts ▸ List.mem_cons_of_mem _ h'
    exact ⟨hdim a' this, (hW a' this).1⟩
  have hsum : (pl.acts.map fun a => pqtCostT a x + 40).sum =
      pqtCostT a x + 40 + (as.map fun a => pqtCostT a x + 40).sum := by rw [hacts]; simp
  have hlen' : ((1 + as.length : ℕ) : ℤ) ≤ lim.word := by
    rw [hacts] at hlen; simpa [add_comm] using hlen
  have htop : ppTopBody pl.acts = (ppCostBlock a ;; .set 14 (v 13) ;; .set 15 (k 0) ;;
      .set 16 (v 12) ;; ppSelBlocks 1 as ;; ppChain 11 pl.acts.length ;; .set 0 (k 0)) := by
    rw [hacts]; rfl
  rw [htop, ← frame_append_zeros (pqtT0 x fr) 8]
  show Ends _ _ _ _ ⟨frame (pqtT0 x fr ++ [0, 0, 0, 0, 0, ((0 : ℕ) : ℤ), ((0 : ℕ) : ℤ),
    ((0 : ℕ) : ℤ)]), μ⟩ _ _
  have hselT := hsel
  unfold pqtSelT at hselT
  rw [hsum] at hselT
  refine Ends.seq (pqtCostT a x) (T - pqtCostT a x)
    ((pqt_costBlock a x fr 0 0 0 0 0 0 0 0 hP.clog hP.pow (hdim a ha) (hW a ha).1 hd').mono
      le_rfl ?_) (by omega)
  rintro σ rfl
  set N := ppN a x.d₁ x.d₂ x.d₃ with hN
  have hcw : ((a.rank ^ N : ℕ) : ℤ) ≤ lim.word :=
    le_trans (Nat.cast_le.2 (by unfold pqtCostW; rw [← hN]; omega)) (hW a ha).1
  refine Ends.setToThen ((a.rank ^ N : ℕ) : ℤ) ?_
    (by simp [Expr.Gives, Expr.Safe, Expr.val, frame, pqtT0]) (by simp [Expr.cost]; omega)
  rw [show (14 : ℕ) = 9 + 5 from rfl, pqt_T0_set]
  simp only [setLocal]
  refine Ends.setToThen ((0 : ℕ) : ℤ) ?_
    (by simp [Expr.Gives, Expr.Safe, Expr.val, abs_le]; omega) (by simp [Expr.cost]; omega)
  rw [show (15 : ℕ) = 9 + 6 from rfl, pqt_T0_set]
  simp only [setLocal]
  refine Ends.setToThen ((N : ℕ) : ℤ) ?_
    (by simp [Expr.Gives, Expr.Safe, Expr.val, frame, pqtT0]) (by simp [Expr.cost]; omega)
  rw [show (16 : ℕ) = 9 + 7 from rfl, pqt_T0_set]
  simp only [setLocal]
  refine Ends.seq (as.map fun a => pqtCostT a x + 40).sum
    (T - (pqtSelT pl x - 10 * pl.acts.length - 60))
    ((pqt_selBlocks x fr hP.clog hP.pow hd' as 1 _ _ _ _ _ (a.rank ^ N) 0 N has hlen' hcw).mono
      le_rfl ?_) (by unfold pqtSelT; rw [hsum]; simp only [Expr.cost]; omega)
  rintro σ ⟨h9, h10, h11, h12, h13, best', idx', pow', rfl, hle, hall, hor⟩
  have hall' : ∀ a' ∈ pl.acts, best' ≤ pqtCf a' x := by
    intro a' h'
    rw [hacts] at h'
    rcases List.mem_cons.1 h' with rfl | h'
    · exact hle
    · exact hall a' h'
  obtain ⟨hi, hb, hpw⟩ : ∃ hi : idx' < pl.acts.length, best' = pqtCf pl.acts[idx'] x ∧
      pow' = ppN pl.acts[idx'] x.d₁ x.d₂ x.d₃ := by
    rcases hor with ⟨rfl, rfl, rfl⟩ | ⟨j, hj, h1, rfl, h3⟩
    · have h0 : 0 < pl.acts.length := by rw [hacts]; simp
      refine ⟨h0, ?_, ?_⟩ <;> simp [hacts, pqtCf, hN]
    · have h0 : 1 + j < pl.acts.length := by rw [hacts]; simp; omega
      refine ⟨h0, ?_, ?_⟩
      · rw [h1]; simp [hacts, add_comm]
      · rw [h3]; simp [hacts, add_comm]
  exact hchain h9 h10 h11 h12 h13 best' idx' pow' hi hpw
    (pqt_cost_eq pl x idx' hi fun a' h' => hb ▸ hall' a' h')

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
# PP-NT: the time bound

`pqtSelT pl x + pqtTA a c x n ≤ K · (ppLog² · rank^n · (2b−1)^m + 1)` for the chosen action.
Everything is bounded by `W = Λ² · (R · F)` with `Λ = ppLog`, `R = rank^n`, `F = (2b−1)^m`.
-/

namespace APSPResearch
namespace Modular

open Light

/-! ## Generic Kronecker time -/

theorem pqt_stage_split (As : List PpMat) (j : ℕ) (hj : j < As.length) :
    ppRs (As.take j) * (As.getD j ⟨0, 0, []⟩).X * ppXs (As.drop (j + 1)) = ppStageSize As j ∧
    ppRs (As.take j) * (As.getD j ⟨0, 0, []⟩).R * ppXs (As.drop (j + 1)) =
      ppStageSize As (j + 1) := by
  rw [List.getD_eq_getElem _ _ hj]
  constructor
  · simp only [ppStageSize, List.drop_eq_getElem_cons hj, ppXs, List.map_cons, List.prod_cons]
    ring
  · simp only [ppStageSize, List.take_add_one, List.getElem?_eq_getElem hj, Option.toList_some,
      ppRs, List.map_append, List.prod_append, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, mul_one]

theorem pqt_modeTime_le {P X Q R K S : ℕ} (h1 : P * R * Q ≤ S) (hX : X ≤ K) (hR : 1 ≤ R)
    (hQ : 1 ≤ Q) : ppModeTime P X Q R ≤ 40 * (S * K) + 100 * S + 20 := by
  unfold ppModeTime
  have e : P * (R * (Q * (40 * X + 60) + 20) + 20) + 20 =
      40 * (P * R * Q * X) + 60 * (P * R * Q) + 20 * (P * R) + 20 * P + 20 := by ring
  have a1 : P * R * Q * X ≤ S * K := Nat.mul_le_mul h1 hX
  have a2 : P * R ≤ P * R * Q := Nat.le_mul_of_pos_right _ hQ
  have a3 : P ≤ P * R := Nat.le_mul_of_pos_right _ hR
  omega

theorem pqt_kronTime_le (As : List PpMat) (K S : ℕ)
    (hpos : ∀ A ∈ As, 1 ≤ A.R ∧ 1 ≤ A.X ∧ A.X ≤ K)
    (hS : ∀ j ≤ As.length, ppStageSize As j ≤ S) :
    ppKronTime As ≤ As.length * (40 * (S * K) + 100 * S + 160) + 20 * S + 100 := by
  unfold ppKronTime
  have hsum : (∑ j ∈ Finset.range As.length,
      (ppModeTime (ppRs (As.take j)) (As.getD j ⟨0, 0, []⟩).X (ppXs (As.drop (j + 1)))
        (As.getD j ⟨0, 0, []⟩).R + 100)) ≤ As.length * (40 * (S * K) + 100 * S + 120) := by
    have := Finset.sum_le_card_nsmul (Finset.range As.length) (fun j =>
      ppModeTime (ppRs (As.take j)) (As.getD j ⟨0, 0, []⟩).X (ppXs (As.drop (j + 1)))
        (As.getD j ⟨0, 0, []⟩).R + 100) (40 * (S * K) + 100 * S + 120) (fun j hj => by
      have hj := Finset.mem_range.1 hj
      obtain ⟨-, h2⟩ := pqt_stage_split As j hj
      have hm : As.getD j ⟨0, 0, []⟩ ∈ As := by
        rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj
      obtain ⟨hR, -, hX⟩ := hpos _ hm
      have hQ : 1 ≤ ppXs (As.drop (j + 1)) := by
        unfold ppXs
        exact Nat.one_le_iff_ne_zero.2 (List.prod_ne_zero (by
          intro h0
          obtain ⟨A, hA, hA0⟩ := List.mem_map.1 h0
          have := (hpos A (List.mem_of_mem_drop hA)).2.1
          omega))
      have := pqt_modeTime_le (h2.le.trans (hS _ (by omega))) hX hR hQ
      omega)
    simpa [smul_eq_mul] using this
  have hRs : ppRs As ≤ S := by
    have := hS As.length le_rfl
    simpa [ppStageSize, ppXs] using this
  have : As.length * (40 * (S * K) + 100 * S + 120) + 40 * As.length =
      As.length * (40 * (S * K) + 100 * S + 160) := by ring
  omega

/-! ## Abstract bounds by `M · W` -/

theorem pqt_W_facts {Λ R F W : ℕ} (hW : W = Λ ^ 2 * (R * F)) (hΛ : 1 ≤ Λ) (hR : 1 ≤ R)
    (hF : 1 ≤ F) : Λ * (R * F) ≤ W ∧ Λ * R ≤ W ∧ Λ * F ≤ W ∧ R * F ≤ W ∧ Λ ≤ W ∧ R ≤ W ∧
      F ≤ W ∧ 1 ≤ W := by
  have hΛ2 : Λ ≤ Λ ^ 2 := by nlinarith
  have hRF : R ≤ R * F := Nat.le_mul_of_pos_right _ hF
  have hFR : F ≤ R * F := Nat.le_mul_of_pos_left _ hR
  have h1 : Λ * (R * F) ≤ W := hW ▸ Nat.mul_le_mul_right _ hΛ2
  have h2 : R * F ≤ Λ * (R * F) := Nat.le_mul_of_pos_left _ hΛ
  have h3 : Λ * R ≤ Λ * (R * F) := Nat.mul_le_mul_left _ hRF
  have h4 : Λ * F ≤ Λ * (R * F) := Nat.mul_le_mul_left _ hFR
  have h5 : Λ ≤ Λ * R := Nat.le_mul_of_pos_right _ hR
  omega

theorem pqt_digit_bnd {B k Λ Z M W : ℕ} (hk : k + 1 ≤ 2 * Λ) (hB : B ≤ M) (hZ : B ^ k ≤ Z)
    (hΛZ : Λ * Z ≤ W) (hM : 1 ≤ M) (hW : 1 ≤ W) : ppDigitTime B k ≤ 200 * (M * W) := by
  unfold ppDigitTime
  have hWM : W ≤ M * W := Nat.le_mul_of_pos_left _ hM
  calc 40 * (k + 1) * (B + 1) * B ^ k + 40 ≤ 40 * (2 * Λ) * (M + 1) * Z + 40 := by gcongr
    _ = 80 * (M * (Λ * Z)) + 80 * (Λ * Z) + 40 := by ring
    _ ≤ 80 * (M * W) + 80 * W + 40 := by gcongr
    _ ≤ 200 * (M * W) := by omega

theorem pqt_scatter_bnd {d₁ d₂ L s Z M W : ℕ} (hs : s ≤ Z) (h3 : d₁ * d₂ * L ≤ Z)
    (h2 : d₁ * d₂ ≤ Z) (h1 : d₁ ≤ Z) (hZ : Z ≤ W) (hM : 1 ≤ M) (hW : 1 ≤ W) :
    ppScatterTime d₁ d₂ L s ≤ 140 * (M * W) := by
  unfold ppScatterTime
  have e : d₁ * (d₂ * (40 * L + 20) + 20) = 40 * (d₁ * d₂ * L) + 20 * (d₁ * d₂) + 20 * d₁ := by
    ring
  have hWM : W ≤ M * W := Nat.le_mul_of_pos_left _ hM
  omega

theorem pqt_kron_bnd {len Λ S K M W : ℕ} (hlen : len ≤ 2 * Λ) (hK : K ≤ M) (hΛS : Λ * S ≤ W)
    (hΛ : Λ ≤ W) (hS : S ≤ W) (hM : 1 ≤ M) (hW : 1 ≤ W) :
    len * (40 * (S * K) + 100 * S + 160) + 20 * S + 100 ≤ 720 * (M * W) := by
  have hWM : W ≤ M * W := Nat.le_mul_of_pos_left _ hM
  calc len * (40 * (S * K) + 100 * S + 160) + 20 * S + 100
      ≤ (2 * Λ) * (40 * (S * M) + 100 * S + 160) + 20 * S + 100 := by gcongr
    _ = 80 * (M * (Λ * S)) + 200 * (Λ * S) + 320 * Λ + 20 * S + 100 := by ring
    _ ≤ 80 * (M * W) + 200 * W + 320 * W + 20 * W + 100 := by gcongr
    _ ≤ 720 * (M * W) := by omega

theorem pqt_gather_bnd {d₁ d₃ L F R Dt Λ M W : ℕ} (h13 : d₁ * d₃ ≤ R) (h1 : d₁ ≤ R) (hL : L ≤ F)
    (hDt : Dt ≤ 1760 * (M * Λ)) (hRF : R ≤ R * F) (hΛRF : Λ * (R * F) ≤ W) (hU : R * F ≤ W)
    (hM : 1 ≤ M) (hW : 1 ≤ W) : ppGatherTime d₁ d₃ L F Dt ≤ 4000 * (M * W) := by
  unfold ppGatherTime
  have hWM : W ≤ M * W := Nat.le_mul_of_pos_left _ hM
  have e : d₁ * (d₃ * (60 * (2 * L) + 60 * F + 2 * L * (Dt + 40) + 100) + 20) + 20 =
      (d₁ * d₃) * (200 * L + 60 * F + 2 * (L * Dt) + 100) + 20 * d₁ + 20 := by ring
  have k1 : (d₁ * d₃) * (200 * L + 60 * F + 2 * (L * Dt) + 100) ≤
      R * (200 * F + 60 * F + 2 * (F * (1760 * (M * Λ))) + 100) := by gcongr
  have e2 : R * (200 * F + 60 * F + 2 * (F * (1760 * (M * Λ))) + 100) =
      260 * (R * F) + 3520 * (M * (Λ * (R * F))) + 100 * R := by ring
  have k2 : M * (Λ * (R * F)) ≤ M * W := Nat.mul_le_mul_left _ hΛRF
  omega

/-! ## The logarithm -/

theorem pqt_lam (x : PolyProdInst) :
    x.d₁ + x.d₂ + x.d₃ + x.L + x.Bd + 2 < 2 ^ ppLog [x.d₁, x.d₂, x.d₃, x.L, x.Bd] ∧
      1 ≤ ppLog [x.d₁, x.d₂, x.d₃, x.L, x.Bd] := by
  refine ⟨?_, by unfold ppLog; omega⟩
  have := Nat.lt_pow_succ_log_self (by omega : 1 < 2) (x.d₁ + x.d₂ + x.d₃ + x.L + x.Bd + 2)
  simpa [ppLog, List.sum_cons, add_assoc] using this

theorem pqt_clog_lam {B y Λ : ℕ} (hB : 2 ≤ B) (hy : y < 2 ^ Λ) : Nat.clog B y ≤ Λ :=
  (Nat.clog_le_iff_le_pow (by omega)).2 (hy.le.trans (Nat.pow_le_pow_left hB Λ))

/-- The master constant of an action. -/
def pqtM (a : SelectorArenaMenuAction) (c : PpConv) : ℕ :=
  pqtX a c * pqtBt a c + (ppWords a c).length

theorem pqt_M_facts (a : SelectorArenaMenuAction) (c : PpConv) :
    pqtX a c * pqtBt a c ≤ pqtM a c ∧ a.rank + 2 * c.b ≤ pqtM a c ∧
      (ppWords a c).length ≤ pqtM a c ∧ 1 ≤ pqtM a c := by
  have hb := c.two_le
  have hBt : 1 ≤ pqtBt a c := by unfold pqtBt; omega
  have : pqtX a c ≤ pqtX a c * pqtBt a c := Nat.le_mul_of_pos_right _ hBt
  unfold pqtM; unfold pqtX at this ⊢; omega

theorem pqt_Dt_le (a : SelectorArenaMenuAction) (c : PpConv) (x : PolyProdInst) (n m Λ : ℕ)
    (hΛ : 1 ≤ Λ) (hx : x.d₁ + x.d₂ + x.d₃ + x.L + x.Bd + 2 < 2 ^ Λ) (hn : n ≤ Λ) (hm : m ≤ Λ) :
    pqtDt a c x n m ≤ 1760 * (pqtM a c * Λ) := by
  unfold pqtDt
  obtain ⟨hXB, hRB, -, hM1⟩ := pqt_M_facts a c
  have hb := c.two_le
  have hMΛ : 1 ≤ pqtM a c * Λ := le_trans (by norm_num) (Nat.mul_le_mul hM1 hΛ)
  suffices hs : Nat.size ((2 * c.b - 1) ^ m * pqtBv a c x n m) ≤ 21 * (pqtM a c * Λ) by omega
  apply Nat.size_le.2
  obtain ⟨Y, hY⟩ : ∃ Y, Y = 2 ^ Λ := ⟨_, rfl⟩
  rw [← hY] at hx
  have hd1 : x.d₁ ≤ Y := by omega
  have hd2 : x.d₂ ≤ Y := by omega
  have hd3 : x.d₃ ≤ Y := by omega
  have hdL : x.L ≤ Y := by omega
  have hdB : x.Bd ≤ Y := by omega
  have hY1 : 1 ≤ Y := by omega
  have hV : pqtV0 x + 1 ≤ 2 ^ (4 * Λ + 2) := by
    have e : 2 ^ (4 * Λ + 2) = 4 * (Y * Y * Y * Y) := by
      rw [hY, show 4 * Λ + 2 = Λ * 4 + 2 by ring, pow_add, pow_mul]; ring
    have k1 : x.d₁ * x.d₂ * x.L ≤ Y * Y * Y := Nat.mul_le_mul (Nat.mul_le_mul hd1 hd2) hdL
    have k2 : x.d₂ * x.d₃ * x.L ≤ Y * Y * Y := Nat.mul_le_mul (Nat.mul_le_mul hd2 hd3) hdL
    have k3 : (x.d₁ * x.d₂ * x.L + x.d₂ * x.d₃ * x.L) * x.Bd ≤ (Y * Y * Y + Y * Y * Y) * Y :=
      Nat.mul_le_mul (by omega) hdB
    have k4 : 1 ≤ Y * Y * Y * Y := Nat.one_le_iff_ne_zero.2 (by positivity)
    unfold pqtV0
    rw [e]
    have : (Y * Y * Y + Y * Y * Y) * Y = 2 * (Y * Y * Y * Y) := by ring
    omega
  have hXB2 : pqtX a c * pqtBt a c < 2 ^ (pqtX a c * pqtBt a c) := Nat.lt_two_pow_self
  have hb2 : 2 * c.b - 1 ≤ 2 ^ (2 * c.b) := (Nat.lt_two_pow_self).le.trans' (by omega)
  have p1 : (2 * c.b - 1) ^ m ≤ 2 ^ (2 * c.b * Λ) := by
    calc (2 * c.b - 1) ^ m ≤ (2 ^ (2 * c.b)) ^ m := Nat.pow_le_pow_left hb2 _
      _ = 2 ^ (2 * c.b * m) := by rw [← pow_mul]
      _ ≤ 2 ^ (2 * c.b * Λ) := Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left _ hm)
  have p2 : (pqtX a c * pqtBt a c) ^ (3 * (n + m)) ≤ 2 ^ (pqtX a c * pqtBt a c * (6 * Λ)) := by
    calc (pqtX a c * pqtBt a c) ^ (3 * (n + m))
        ≤ (2 ^ (pqtX a c * pqtBt a c)) ^ (3 * (n + m)) := Nat.pow_le_pow_left hXB2.le _
      _ = 2 ^ (pqtX a c * pqtBt a c * (3 * (n + m))) := by rw [← pow_mul]
      _ ≤ 2 ^ (pqtX a c * pqtBt a c * (6 * Λ)) :=
        Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left _ (by omega))
  have p3 : (pqtV0 x + 1) ^ 2 ≤ 2 ^ ((4 * Λ + 2) * 2) := by
    rw [pow_mul]; exact Nat.pow_le_pow_left hV _
  have hprod : (2 * c.b - 1) ^ m * pqtBv a c x n m ≤
      2 ^ (2 * c.b * Λ + pqtX a c * pqtBt a c * (6 * Λ) + (4 * Λ + 2) * 2) := by
    unfold pqtBv
    rw [pow_add, pow_add, ← mul_assoc]
    exact Nat.mul_le_mul (Nat.mul_le_mul p1 p2) p3
  refine lt_of_le_of_lt hprod (Nat.pow_lt_pow_right (by omega) ?_)
  have q1 : 2 * c.b * Λ ≤ pqtM a c * Λ := Nat.mul_le_mul_right _ (by omega)
  have q2 : pqtX a c * pqtBt a c * Λ ≤ pqtM a c * Λ := Nat.mul_le_mul_right _ hXB
  have q3 : Λ ≤ pqtM a c * Λ := Nat.le_mul_of_pos_left _ hM1
  have e : pqtX a c * pqtBt a c * (6 * Λ) = 6 * (pqtX a c * pqtBt a c * Λ) := by ring
  omega

/-! ## The act time -/

theorem pqt_TA_le (a : SelectorArenaMenuAction) (c : PpConv) (x : PolyProdInst) (n Λ : ℕ)
    (hdims : 2 ≤ a.rows ∧ 2 ≤ a.inner ∧ 2 ≤ a.cols ∧ a.rows * a.inner ≤ a.rank ∧
      a.inner * a.cols ≤ a.rank ∧ a.rows * a.cols ≤ a.rank)
    (hΛ : 1 ≤ Λ) (hx : x.d₁ + x.d₂ + x.d₃ + x.L + x.Bd + 2 < 2 ^ Λ) (hn : n ≤ Λ)
    (h1 : x.d₁ ≤ a.rows ^ n) (h2 : x.d₂ ≤ a.inner ^ n) (h3 : x.d₃ ≤ a.cols ^ n) :
    pqtTA a c x n ≤
      10000 * (pqtM a c * (Λ ^ 2 * (a.rank ^ n * (2 * c.b - 1) ^ Nat.clog c.b x.L))) := by
  obtain ⟨hr, hw, hcc, hRI, hRJ, hRO⟩ := hdims
  have hb := c.two_le
  obtain ⟨hXB, hRB, hwB, hM1⟩ := pqt_M_facts a c
  obtain ⟨m, hm⟩ : ∃ m, m = Nat.clog c.b x.L := ⟨_, rfl⟩
  have hmΛ : m ≤ Λ := hm ▸ pqt_clog_lam hb (by omega)
  have hLm : x.L ≤ c.b ^ m := hm ▸ Nat.le_pow_clog (by omega) _
  have hDt := pqt_Dt_le a c x n m Λ hΛ hx hn hmΛ
  obtain ⟨R, hR⟩ : ∃ R, R = a.rank ^ n := ⟨_, rfl⟩
  obtain ⟨F, hF⟩ : ∃ F, F = (2 * c.b - 1) ^ m := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W, W = Λ ^ 2 * (R * F) := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M, M = pqtM a c := ⟨_, rfl⟩
  rw [← hm, ← hR, ← hF, ← hW, ← hM]
  rw [← hM] at hXB hRB hwB hM1 hDt
  have hR1 : 1 ≤ R := hR ▸ Nat.one_le_pow _ _ (by have := Nat.mul_le_mul hr hw; omega)
  have hF1 : 1 ≤ F := hF ▸ Nat.one_le_pow _ _ (by omega)
  obtain ⟨w1, w2, w3, w4, w5, w6, w7, w8⟩ := pqt_W_facts hW hΛ hR1 hF1
  have hWM : W ≤ M * W := Nat.le_mul_of_pos_left _ hM1
  have hMW : M ≤ M * W := Nat.le_mul_of_pos_right _ w8
  have q1 : 1 ≤ a.rows * a.inner := le_trans (by norm_num) (Nat.mul_le_mul hr hw)
  have q2 : 1 ≤ a.inner * a.cols := le_trans (by norm_num) (Nat.mul_le_mul hw hcc)
  have q3 : 1 ≤ a.rows * a.cols := le_trans (by norm_num) (Nat.mul_le_mul hr hcc)
  have hrk : ∀ B, B ≤ a.rank → B ^ n ≤ R := fun B hB => hR ▸ Nat.pow_le_pow_left hB n
  have hrow : a.rows ≤ a.rank := le_trans (Nat.le_mul_of_pos_right _ (by omega)) hRI
  have hinn : a.inner ≤ a.rank := le_trans (Nat.le_mul_of_pos_left _ (by omega)) hRI
  have hcol : a.cols ≤ a.rank := le_trans (Nat.le_mul_of_pos_left _ (by omega)) hRJ
  have hbF : c.b ^ m ≤ F := hF ▸ Nat.pow_le_pow_left (by omega) m
  have hRF : R ≤ R * F := Nat.le_mul_of_pos_right _ hF1
  have pRI : a.rows ^ n * a.inner ^ n ≤ R := by rw [← mul_pow]; exact hrk _ hRI
  have pRJ : a.inner ^ n * a.cols ^ n ≤ R := by rw [← mul_pow]; exact hrk _ hRJ
  have pRO : a.rows ^ n * a.cols ^ n ≤ R := by rw [← mul_pow]; exact hrk _ hRO
  -- phase 1
  have t1 : pqtT1 a c x n m ≤ 469 * (M * W) := by
    unfold pqtT1 ppClogTime ppPowTime
    rw [← hm]
    omega
  -- phase 3
  have t3 : pqtT3 a c n m ≤ 2300 * (M * W) := by
    unfold pqtT3 ppDescTime
    have dR := pqt_digit_bnd (k := n) (Λ := Λ) (by omega) (by omega : a.rows ≤ M)
      (hrk _ hrow) w2 hM1 w8
    have dI := pqt_digit_bnd (k := n) (Λ := Λ) (by omega) (by omega : a.inner ≤ M)
      (hrk _ hinn) w2 hM1 w8
    have dC := pqt_digit_bnd (k := n) (Λ := Λ) (by omega) (by omega : a.cols ≤ M)
      (hrk _ hcol) w2 hM1 w8
    have dT := pqt_digit_bnd (k := m) (Λ := Λ) (by omega) (by omega : 2 * c.b - 1 ≤ M)
      hF.symm.le w3 hM1 w8
    omega
  -- phase 4
  have hd1R : x.d₁ ≤ R := h1.trans (hrk _ hrow)
  have t4 : pqtT4 a c x n m ≤ 6800 * (M * W) := by
    unfold pqtT4
    rw [← hF]
    have s1 := pqt_scatter_bnd (d₁ := x.d₁) (d₂ := x.d₂) (L := x.L)
      (s := a.rows ^ n * a.inner ^ n * c.b ^ m) (Z := R * F)
      (Nat.mul_le_mul pRI hbF)
      (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) hLm |>.trans (Nat.mul_le_mul pRI hbF))
      ((Nat.mul_le_mul h1 h2).trans (pRI.trans hRF)) (hd1R.trans hRF) w4 hM1 w8
    have s2 := pqt_scatter_bnd (d₁ := x.d₂) (d₂ := x.d₃) (L := x.L)
      (s := a.inner ^ n * a.cols ^ n * c.b ^ m) (Z := R * F)
      (Nat.mul_le_mul pRJ hbF)
      (Nat.mul_le_mul (Nat.mul_le_mul h2 h3) hLm |>.trans (Nat.mul_le_mul pRJ hbF))
      ((Nat.mul_le_mul h2 h3).trans (pRJ.trans hRF)) ((h2.trans (hrk _ hinn)).trans hRF) w4 hM1 w8
    have g := pqt_gather_bnd (d₁ := x.d₁) (d₃ := x.d₃) (L := x.L) (F := F)
      ((Nat.mul_le_mul h1 h3).trans pRO) hd1R (hLm.trans hbF) hDt hRF w1 w4 hM1 w8
    have hK : ∀ A₁ A₂ : PpMat, A₁.R ≤ a.rank ∧ A₁.X ≤ a.rank → 1 ≤ A₁.R ∧ 1 ≤ A₁.X →
        A₂.R ≤ 2 * c.b - 1 ∧ A₂.X ≤ 2 * c.b - 1 → 1 ≤ A₂.R ∧ 1 ≤ A₂.X →
        ppKronTime (List.replicate n A₁ ++ List.replicate m A₂) ≤ 720 * (M * W) := by
      intro A₁ A₂ k1 p1 k2 p2
      have := pqt_kronTime_le (List.replicate n A₁ ++ List.replicate m A₂) (pqtX a c) (R * F)
        (fun A hA => by
          rcases pqt_mem_rep hA with rfl | rfl
          · exact ⟨p1.1, p1.2, by unfold pqtX; omega⟩
          · exact ⟨p2.1, p2.2, by unfold pqtX; omega⟩)
        (fun j _ => (pqt_stage_rep A₁ A₂ n m _ _ j k1 k2).trans (by rw [hR, hF]))
      refine this.trans (pqt_kron_bnd (by simp; omega) (by unfold pqtX; omega) w1 w5 w4 hM1 w8)
    have eL := hK (ppSelU a) c.Um
      ⟨le_rfl, by simp [ppSelU, ppMatOf]; omega⟩ ⟨by simp [ppSelU, ppMatOf]; omega,
        by simp only [ppSelU, ppMatOf]; omega⟩
      ⟨le_rfl, by simp [PpConv.Um, ppMatOf]; omega⟩ ⟨by simp [PpConv.Um, ppMatOf]; omega,
        by simp [PpConv.Um, ppMatOf]; omega⟩
    have eR := hK (ppSelV a) c.Vm
      ⟨le_rfl, by simp [ppSelV, ppMatOf]; omega⟩ ⟨by simp [ppSelV, ppMatOf]; omega,
        by simp only [ppSelV, ppMatOf]; omega⟩
      ⟨le_rfl, by simp [PpConv.Vm, ppMatOf]; omega⟩ ⟨by simp [PpConv.Vm, ppMatOf]; omega,
        by simp [PpConv.Vm, ppMatOf]; omega⟩
    have eO := hK (ppSelW a) c.Wm
      ⟨by simp [ppSelW, ppMatOf]; omega, le_rfl⟩ ⟨by simp only [ppSelW, ppMatOf]; omega,
        by simp [ppSelW, ppMatOf]; omega⟩
      ⟨le_rfl, by simp [PpConv.Wm, ppMatOf]⟩ ⟨by simp [PpConv.Wm, ppMatOf]; omega,
        by simp [PpConv.Wm, ppMatOf]; omega⟩
    have hRs : ppRs (ppLs a c n m) = R * F := by
      unfold ppLs; rw [pqt_Rs_rep, hR, hF]; rfl
    unfold ppEvalTime
    rw [hRs]
    unfold ppLs ppRsL ppOs
    omega
  unfold pqtTA
  rw [← hm]
  omega

/-! ## Selection time and the total -/

theorem pqt_ppN_le (a : SelectorArenaMenuAction) (x : PolyProdInst) (Λ : ℕ)
    (hdims : 2 ≤ a.rows ∧ 2 ≤ a.inner ∧ 2 ≤ a.cols)
    (hx : x.d₁ + x.d₂ + x.d₃ + x.L + x.Bd + 2 < 2 ^ Λ) :
    Nat.clog a.rows x.d₁ ≤ Λ ∧ Nat.clog a.inner x.d₂ ≤ Λ ∧ Nat.clog a.cols x.d₃ ≤ Λ ∧
      ppN a x.d₁ x.d₂ x.d₃ ≤ Λ := by
  have c1 := pqt_clog_lam (y := x.d₁) (Λ := Λ) hdims.1 (by omega)
  have c2 := pqt_clog_lam (y := x.d₂) (Λ := Λ) hdims.2.1 (by omega)
  have c3 := pqt_clog_lam (y := x.d₃) (Λ := Λ) hdims.2.2 (by omega)
  exact ⟨c1, c2, c3, by unfold ppN; omega⟩

theorem pqt_costT_le (a : SelectorArenaMenuAction) (x : PolyProdInst) (Λ : ℕ)
    (hdims : 2 ≤ a.rows ∧ 2 ≤ a.inner ∧ 2 ≤ a.cols) (hΛ : 1 ≤ Λ)
    (hx : x.d₁ + x.d₂ + x.d₃ + x.L + x.Bd + 2 < 2 ^ Λ) : pqtCostT a x ≤ 220 * Λ := by
  obtain ⟨c1, c2, c3, c4⟩ := pqt_ppN_le a x Λ hdims hx
  unfold pqtCostT ppClogTime ppPowTime
  omega

theorem pqt_selT_le (pl : PpPlan) (x : PolyProdInst) (Λ : ℕ) (hΛ : 1 ≤ Λ)
    (hx : x.d₁ + x.d₂ + x.d₃ + x.L + x.Bd + 2 < 2 ^ Λ) :
    pqtSelT pl x ≤ (270 * pl.acts.length + 100) * Λ := by
  unfold pqtSelT
  have := List.sum_le_card_nsmul (pl.acts.map fun a => pqtCostT a x + 40) (260 * Λ) (by
    intro y hy
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hy
    obtain ⟨h1, h2, h3, -⟩ := pl.dims a ha
    have := pqt_costT_le a x Λ ⟨h1, h2, h3⟩ hΛ hx
    omega)
  simp only [List.length_map, smul_eq_mul] at this
  have e : (270 * pl.acts.length + 100) * Λ =
      pl.acts.length * (260 * Λ) + 10 * (pl.acts.length * Λ) + 100 * Λ := by ring
  have : pl.acts.length ≤ pl.acts.length * Λ := Nat.le_mul_of_pos_right _ hΛ
  omega

/-- The time constant of the plan. -/
def pqtK (pl : PpPlan) : ℕ :=
  270 * pl.acts.length + 100 + 10000 * (pl.acts.map fun a => pqtM a pl.conv).sum

theorem pqt_time_total (pl : PpPlan) (x : PolyProdInst) (j : ℕ) (hj : j < pl.acts.length)
    (hcost : ppCost pl x.d₁ x.d₂ x.d₃ = pqtCf pl.acts[j] x) :
    pqtSelT pl x + pqtTA pl.acts[j] pl.conv x (ppN pl.acts[j] x.d₁ x.d₂ x.d₃) ≤
      ppTime pl (pqtK pl) [x.d₁, x.d₂, x.d₃, x.L, x.Bd] := by
  obtain ⟨hx, hΛ⟩ := pqt_lam x
  obtain ⟨Λ, hΛd⟩ : ∃ Λ, Λ = ppLog [x.d₁, x.d₂, x.d₃, x.L, x.Bd] := ⟨_, rfl⟩
  rw [← hΛd] at hx hΛ
  set a := pl.acts[j] with ha_def
  have ha : a ∈ pl.acts := List.getElem_mem hj
  have hdims := pl.dims a ha
  obtain ⟨-, -, -, hn⟩ := pqt_ppN_le a x Λ ⟨hdims.1, hdims.2.1, hdims.2.2.1⟩ hx
  obtain ⟨h1, h2, h3⟩ := pqt_dims_le x ⟨hdims.1, hdims.2.1, hdims.2.2.1⟩ rfl
  have hTA := pqt_TA_le a pl.conv x _ Λ hdims hΛ hx hn h1 h2 h3
  have hsel := pqt_selT_le pl x Λ hΛ hx
  unfold ppTime
  simp only [List.getD_cons_zero, List.getD_cons_succ]
  rw [← hΛd, hcost]
  unfold pqtCf
  obtain ⟨R, hR⟩ : ∃ R, R = a.rank ^ ppN a x.d₁ x.d₂ x.d₃ := ⟨_, rfl⟩
  obtain ⟨F, hF⟩ : ∃ F, F = (2 * pl.conv.b - 1) ^ Nat.clog pl.conv.b x.L := ⟨_, rfl⟩
  rw [← hR, ← hF] at hTA ⊢
  have hb := pl.conv.two_le
  have hR1 : 1 ≤ R := hR ▸ Nat.one_le_pow _ _ (by
    have := Nat.mul_le_mul hdims.1 hdims.2.1; have := hdims.2.2.2.1; omega)
  have hF1 : 1 ≤ F := hF ▸ Nat.one_le_pow _ _ (by omega)
  obtain ⟨W, hW⟩ : ∃ W, W = Λ ^ 2 * (R * F) := ⟨_, rfl⟩
  rw [← hW] at hTA ⊢
  obtain ⟨-, -, -, -, w5, -, -, -⟩ := pqt_W_facts hW hΛ hR1 hF1
  have hM : pqtM a pl.conv ≤ (pl.acts.map fun a => pqtM a pl.conv).sum :=
    List.le_sum_of_mem (List.mem_map.2 ⟨a, ha, rfl⟩)
  have k1 : pqtM a pl.conv * W ≤ (pl.acts.map fun a => pqtM a pl.conv).sum * W :=
    Nat.mul_le_mul_right _ hM
  have k2 : (270 * pl.acts.length + 100) * Λ ≤ (270 * pl.acts.length + 100) * W :=
    Nat.mul_le_mul_left _ w5
  have e : pqtK pl * (W + 1) = (270 * pl.acts.length + 100) * W +
      10000 * ((pl.acts.map fun a => pqtM a pl.conv).sum * W) + pqtK pl := by
    unfold pqtK; ring
  rw [e]
  omega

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
# PP-NT: the need is polynomial

`PqtPB f`: `f ps ≤ C · G^k` with `G = Π (p + 1)`.  Closed under `+`, `*`, constants, parameters,
constant powers, `Nat.size`, and `B ^ e` with `e ≤ j · (log₂ G + 1)` (`PqtLin e`); the selector
power `ppN` and the Toom power `clog b L` are `PqtLin`.
-/

namespace APSPResearch
namespace Modular

open Light

/-- `G = Π (p + 1)`. -/
def pqtG (ps : List ℕ) : ℕ := (ps.map (· + 1)).prod

theorem pqtG_pos (ps : List ℕ) : 1 ≤ pqtG ps := by
  unfold pqtG
  exact Nat.one_le_iff_ne_zero.2 (List.prod_ne_zero (by simp))

theorem pqtG_getD (ps : List ℕ) (i : ℕ) : ps.getD i 0 + 1 ≤ pqtG ps := by
  unfold pqtG
  induction ps generalizing i with
  | nil => simp
  | cons p ps ih =>
    have h1 := pqtG_pos ps
    unfold pqtG at h1
    cases i with
    | zero => simp only [List.getD_cons_zero, List.map_cons, List.prod_cons]; nlinarith
    | succ i =>
      simp only [List.getD_cons_succ, List.map_cons, List.prod_cons]
      have := ih i; nlinarith

/-- Polynomially bounded in `G`. -/
def PqtPB (f : List ℕ → ℕ) : Prop := ∃ C k : ℕ, ∀ ps, f ps ≤ C * pqtG ps ^ k

/-- Logarithmically bounded in `G`. -/
def PqtLin (e : List ℕ → ℕ) : Prop := ∃ j : ℕ, ∀ ps, e ps ≤ j * (Nat.log 2 (pqtG ps) + 1)

theorem PqtPB.const (c : ℕ) : PqtPB fun _ => c := ⟨c, 0, fun _ => by simp⟩

theorem PqtPB.par (i : ℕ) : PqtPB fun ps => ps.getD i 0 :=
  ⟨1, 1, fun ps => by have := pqtG_getD ps i; simp only [pow_one, one_mul]; omega⟩

theorem PqtPB.mono {f g : List ℕ → ℕ} (hg : PqtPB g) (h : ∀ ps, f ps ≤ g ps) : PqtPB f := by
  obtain ⟨C, k, hC⟩ := hg
  exact ⟨C, k, fun ps => (h ps).trans (hC ps)⟩

theorem pqtG_pow_le (ps : List ℕ) {k k' : ℕ} (h : k ≤ k') : pqtG ps ^ k ≤ pqtG ps ^ k' :=
  Nat.pow_le_pow_right (pqtG_pos ps) h

theorem PqtPB.add {f g : List ℕ → ℕ} (hf : PqtPB f) (hg : PqtPB g) :
    PqtPB fun ps => f ps + g ps := by
  obtain ⟨C₁, k₁, h₁⟩ := hf
  obtain ⟨C₂, k₂, h₂⟩ := hg
  refine ⟨C₁ + C₂, k₁ + k₂, fun ps => ?_⟩
  show f ps + g ps ≤ (C₁ + C₂) * pqtG ps ^ (k₁ + k₂)
  have a1 := Nat.mul_le_mul_left C₁ (pqtG_pow_le ps (by omega : k₁ ≤ k₁ + k₂))
  have a2 := Nat.mul_le_mul_left C₂ (pqtG_pow_le ps (by omega : k₂ ≤ k₁ + k₂))
  have := h₁ ps; have := h₂ ps
  rw [add_mul]; omega

theorem PqtPB.mul {f g : List ℕ → ℕ} (hf : PqtPB f) (hg : PqtPB g) :
    PqtPB fun ps => f ps * g ps := by
  obtain ⟨C₁, k₁, h₁⟩ := hf
  obtain ⟨C₂, k₂, h₂⟩ := hg
  refine ⟨C₁ * C₂, k₁ + k₂, fun ps => ?_⟩
  calc f ps * g ps ≤ (C₁ * pqtG ps ^ k₁) * (C₂ * pqtG ps ^ k₂) := Nat.mul_le_mul (h₁ ps) (h₂ ps)
    _ = C₁ * C₂ * pqtG ps ^ (k₁ + k₂) := by rw [pow_add]; ring

theorem PqtPB.pow {f : List ℕ → ℕ} (hf : PqtPB f) (j : ℕ) : PqtPB fun ps => f ps ^ j := by
  induction j with
  | zero => simpa using PqtPB.const 1
  | succ j ih => simpa [pow_succ] using ih.mul hf

theorem PqtPB.sub {f : List ℕ → ℕ} (hf : PqtPB f) (c : ℕ) : PqtPB fun ps => f ps - c :=
  hf.mono fun _ => Nat.sub_le _ _

theorem PqtPB.size {f : List ℕ → ℕ} (hf : PqtPB f) : PqtPB fun ps => Nat.size (f ps) :=
  hf.mono fun _ => Nat.size_le.2 Nat.lt_two_pow_self

theorem PqtPB.max {f g : List ℕ → ℕ} (hf : PqtPB f) (hg : PqtPB g) :
    PqtPB fun ps => max (f ps) (g ps) :=
  (hf.add hg).mono fun _ => by omega

theorem PqtPB.ofLin {e : List ℕ → ℕ} (he : PqtLin e) : PqtPB e := by
  obtain ⟨j, hj⟩ := he
  refine ⟨2 * j, 1, fun ps => (hj ps).trans ?_⟩
  have h1 : Nat.log 2 (pqtG ps) ≤ pqtG ps := Nat.log_le_self _ _
  have h2 := pqtG_pos ps
  rw [pow_one]
  calc j * (Nat.log 2 (pqtG ps) + 1) ≤ j * (2 * pqtG ps) := Nat.mul_le_mul_left _ (by omega)
    _ = 2 * j * pqtG ps := by ring

theorem PqtPB.expo (B : ℕ) {e : List ℕ → ℕ} (he : PqtLin e) : PqtPB fun ps => B ^ e ps := by
  obtain ⟨j, hj⟩ := he
  refine ⟨2 ^ (B * j), B * j, fun ps => ?_⟩
  have hG : pqtG ps < 2 ^ (Nat.log 2 (pqtG ps) + 1) :=
    Nat.lt_pow_succ_log_self (by norm_num) _
  have h2 : 2 ^ (Nat.log 2 (pqtG ps) + 1) ≤ 2 * pqtG ps := by
    rw [pow_succ]
    have := Nat.pow_log_le_self 2 (Nat.one_le_iff_ne_zero.1 (pqtG_pos ps))
    omega
  calc B ^ e ps ≤ (2 ^ B) ^ e ps := Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
    _ ≤ (2 ^ B) ^ (j * (Nat.log 2 (pqtG ps) + 1)) :=
        Nat.pow_le_pow_right (Nat.one_le_two_pow) (hj ps)
    _ = (2 ^ (Nat.log 2 (pqtG ps) + 1)) ^ (B * j) := by rw [← pow_mul, ← pow_mul]; ring_nf
    _ ≤ (2 * pqtG ps) ^ (B * j) := Nat.pow_le_pow_left h2 _
    _ = 2 ^ (B * j) * pqtG ps ^ (B * j) := mul_pow _ _ _

theorem PqtLin.const (c : ℕ) : PqtLin fun _ => c := ⟨c, fun _ => by nlinarith⟩

theorem PqtLin.add {e f : List ℕ → ℕ} (he : PqtLin e) (hf : PqtLin f) :
    PqtLin fun ps => e ps + f ps := by
  obtain ⟨j, hj⟩ := he
  obtain ⟨j', hj'⟩ := hf
  exact ⟨j + j', fun ps => by
    show e ps + f ps ≤ _
    have := hj ps; have := hj' ps; rw [add_mul]; omega⟩

theorem PqtLin.cmul (c : ℕ) {e : List ℕ → ℕ} (he : PqtLin e) : PqtLin fun ps => c * e ps := by
  obtain ⟨j, hj⟩ := he
  exact ⟨c * j, fun ps => by rw [mul_assoc]; exact Nat.mul_le_mul_left _ (hj ps)⟩

theorem PqtLin.clog {B : ℕ} (hB : 2 ≤ B) (i : ℕ) : PqtLin fun ps => Nat.clog B (ps.getD i 0) := by
  refine ⟨1, fun ps => ?_⟩
  rw [one_mul]
  have hG : pqtG ps < 2 ^ (Nat.log 2 (pqtG ps) + 1) :=
    Nat.lt_pow_succ_log_self (by norm_num) _
  have := pqtG_getD ps i
  exact pqt_clog_lam hB (by omega)

theorem PqtLin.selN {a : SelectorArenaMenuAction} (h : 2 ≤ a.rows ∧ 2 ≤ a.inner ∧ 2 ≤ a.cols) :
    PqtLin fun ps => ppN a (ps.getD 0 0) (ps.getD 1 0) (ps.getD 2 0) := by
  obtain ⟨j₁, h₁⟩ := PqtLin.clog h.1 0
  obtain ⟨j₂, h₂⟩ := PqtLin.clog h.2.1 1
  obtain ⟨j₃, h₃⟩ := PqtLin.clog h.2.2 2
  refine ⟨j₁ + j₂ + j₃, fun ps => ?_⟩
  have e1 : Nat.clog a.rows (ps.getD 0 0) ≤ j₁ * (Nat.log 2 (pqtG ps) + 1) := h₁ ps
  have e2 : Nat.clog a.inner (ps.getD 1 0) ≤ j₂ * (Nat.log 2 (pqtG ps) + 1) := h₂ ps
  have e3 : Nat.clog a.cols (ps.getD 2 0) ≤ j₃ * (Nat.log 2 (pqtG ps) + 1) := h₃ ps
  show ppN a (ps.getD 0 0) (ps.getD 1 0) (ps.getD 2 0) ≤ _
  unfold ppN
  rw [add_mul, add_mul]
  omega

/-! ## The need of the solver -/

/-- The instance of a parameter list (addresses and words are irrelevant to the need). -/
def pqtXp (ps : List ℕ) : PolyProdInst :=
  ⟨ps.getD 0 0, ps.getD 1 0, ps.getD 2 0, ps.getD 3 0, ps.getD 4 0, 0, 0, 0, [], []⟩

/-- The selector power of an action on a parameter list. -/
def pqtNp (a : SelectorArenaMenuAction) (ps : List ℕ) : ℕ :=
  ppN a (ps.getD 0 0) (ps.getD 1 0) (ps.getD 2 0)

def pqtNeed (pl : PpPlan) (ps : List ℕ) : Need :=
  ⟨(pl.acts.map fun a => pqtCostW a (pqtXp ps) + pqtWA a pl.conv (pqtXp ps) (pqtNp a ps)).sum +
      pl.acts.length,
    (pl.acts.map fun a => pqtCA a pl.conv (pqtXp ps) (pqtNp a ps)).sum, 6⟩

macro "pqt_lin" : tactic => `(tactic| repeat' (first
  | with_reducible exact PqtLin.const _
  | with_reducible assumption
  | with_reducible apply PqtLin.add
  | with_reducible apply PqtLin.cmul))

macro "pqt_pb" : tactic => `(tactic| repeat' (first
  | with_reducible exact PqtPB.const _
  | with_reducible exact PqtPB.par _
  | (with_reducible apply PqtPB.ofLin; with_reducible assumption)
  | with_reducible apply PqtPB.add
  | with_reducible apply PqtPB.mul
  | with_reducible apply PqtPB.sub
  | with_reducible apply PqtPB.max
  | with_reducible apply PqtPB.size
  | with_reducible apply PqtPB.pow
  | (with_reducible apply PqtPB.expo; pqt_lin; done)))

theorem pqt_pb_act (a : SelectorArenaMenuAction) (c : PpConv)
    (hdims : 2 ≤ a.rows ∧ 2 ≤ a.inner ∧ 2 ≤ a.cols) :
    PqtPB (fun ps => pqtCostW a (pqtXp ps) + pqtWA a c (pqtXp ps) (pqtNp a ps)) ∧
      PqtPB (fun ps => pqtCA a c (pqtXp ps) (pqtNp a ps)) := by
  have hn : PqtLin fun ps => ppN a (ps.getD 0 0) (ps.getD 1 0) (ps.getD 2 0) := PqtLin.selN hdims
  have hm : PqtLin fun ps => Nat.clog c.b (ps.getD 3 0) := PqtLin.clog c.two_le 3
  constructor
  · simp only [pqtCostW, pqtWA, pqtW1, pqtW3, pqtW4, pqtDg, pqtBv, pqtV0, pqtD, pqtXp, pqtNp]
    pqt_pb
  · simp only [pqtCA, pqtLay, pqtBv, pqtV0, pqtXp, pqtNp]
    pqt_pb

theorem PqtPB.listSum {α : Type} (l : List α) (f : α → List ℕ → ℕ) (h : ∀ a ∈ l, PqtPB (f a)) :
    PqtPB fun ps => (l.map fun a => f a ps).sum := by
  induction l with
  | nil => simpa using PqtPB.const 0
  | cons a l ih =>
    simpa using (h a (List.mem_cons_self ..)).add (ih fun b hb => h b (List.mem_cons_of_mem _ hb))

theorem pqt_pb_le {f : List ℕ → ℕ} (hf : PqtPB f) :
    ∃ s k : ℕ, ∀ s' k' : ℕ, s ≤ s' → k ≤ k' → ∀ ps, f ps ≤ polyBound s' k' ps := by
  obtain ⟨C, k, hC⟩ := hf
  refine ⟨C, k, fun s' k' hs hk ps => (hC ps).trans ?_⟩
  show C * pqtG ps ^ k ≤ 2 ^ s' * pqtG ps ^ k'
  exact Nat.mul_le_mul ((Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_right (by norm_num) hs))
    (pqtG_pow_le ps hk)

theorem pqt_needPoly (pl : PpPlan) : PolyNeedN (pqtNeed pl) := by
  have hw : PqtPB fun ps => (pqtNeed pl ps).word := by
    refine (PqtPB.add (PqtPB.listSum pl.acts _ fun a ha => ?_) (PqtPB.const _)).mono
      fun ps => le_rfl
    obtain ⟨h1, h2, h3, -⟩ := pl.dims a ha
    exact (pqt_pb_act a pl.conv ⟨h1, h2, h3⟩).1
  have hc : PqtPB fun ps => (pqtNeed pl ps).cells := by
    refine (PqtPB.listSum pl.acts _ fun a ha => ?_).mono fun ps => le_rfl
    obtain ⟨h1, h2, h3, -⟩ := pl.dims a ha
    exact (pqt_pb_act a pl.conv ⟨h1, h2, h3⟩).2
  obtain ⟨s₁, k₁, h₁⟩ := pqt_pb_le hw
  obtain ⟨s₂, k₂, h₂⟩ := pqt_pb_le hc
  obtain ⟨s₃, k₃, h₃⟩ := pqt_pb_le (PqtPB.const 6)
  refine ⟨s₁ + s₂ + s₃, k₁ + k₂ + k₃, fun ps => ⟨h₁ _ _ (by omega) (by omega) ps,
    h₂ _ _ (by omega) (by omega) ps, ?_⟩⟩
  exact h₃ _ _ (by omega) (by omega) ps

end Modular
end APSPResearch

end
end

section

@[expose] public section


/-!
# PP-NT `ppNative_exists_done` and R3′-N1 `modPolyProd_rate_done`

The solver is `ppProg pl` at entry 0 (`ppTopBody`, selection of a cheapest action and dispatch),
with time constant `pqtK pl` and need `pqtNeed pl` (`ModPqTNeed`).
-/

namespace APSPResearch
namespace Modular

open Light

theorem ppNative_exists_done : stub_pi% @ppNative_exists.stmt := by
  intro pl
  refine ⟨pqtK pl, ppProg pl, 0, pqtNeed pl, ⟨ppTopBody pl.acts, rfl, ?_⟩, pqt_needPoly pl⟩
  intro R lim d x μ fr hpre hok
  have hW : (((pl.acts.map fun a => pqtCostW a x + pqtWA a pl.conv x (ppN a x.d₁ x.d₂ x.d₃)).sum +
      pl.acts.length : ℕ) : ℤ) ≤ lim.word := hok.word
  have hC : fr + (pl.acts.map fun a => pqtCA a pl.conv x (ppN a x.d₁ x.d₂ x.d₃)).sum ≤
      lim.space := hok.cells
  have hD : d + 6 ≤ lim.depth := hok.depth
  have hle : ∀ z : ℕ, z ≤ (pl.acts.map fun a => pqtCostW a x +
      pqtWA a pl.conv x (ppN a x.d₁ x.d₂ x.d₃)).sum + pl.acts.length → (z : ℤ) ≤ lim.word :=
    fun z hz => le_trans (Nat.cast_le.2 hz) hW
  refine pqt_top pl x fr _ hpre (fun a ha => ?_) (hle _ (by omega)) (fun a ha => ?_) hok.space hD
    (fun j hj hc => pqt_time_total pl x j hj hc)
  · have := List.le_sum_of_mem (List.mem_map.2 ⟨a, ha, rfl⟩ :
      pqtCostW a x + pqtWA a pl.conv x (ppN a x.d₁ x.d₂ x.d₃) ∈
        pl.acts.map fun a => pqtCostW a x + pqtWA a pl.conv x (ppN a x.d₁ x.d₂ x.d₃))
    exact ⟨hle _ (by omega), hle _ (by omega)⟩
  · have := List.le_sum_of_mem (List.mem_map.2 ⟨a, ha, rfl⟩ :
      pqtCA a pl.conv x (ppN a x.d₁ x.d₂ x.d₃) ∈
        pl.acts.map fun a => pqtCA a pl.conv x (ppN a x.d₁ x.d₂ x.d₃))
    omega

theorem modPolyProd_rate_done : stub_pi% @modPolyProd_rate.stmt :=
  fun S hS => modPolyProd_rate_of_parts ppPlan_exists_done ppNative_exists_done ppTime_rate_done S hS

end Modular
end APSPResearch

end
end

section

@[expose] public section


/-!
# IP-N: the native solver of `incProdTask` (definitions, `ModIpN*`)

Program `ipProg pl` (indices):

| idx | body |
|---|---|
| 0 | `ipTopBody pl.ents` — degenerate cases, effective `t`, entry selection, dispatch |
| 1–3 | `ppEvalBody 2`, `ppKronBody 3`, `ppModeBody` (shared Kronecker evaluator) |
| 4 | `ipExtBody` — extend a position table by one digit group |
| 5–10 | `ppScatterBody`, `ppGatherBody 7`, `ppDivBody`, `ppClogBody`, `ppPowBody`, `ppDescBody` |
| 11 | `ipZeroBody` — zero fill |
| 12, 13 | `ipPokePhiBody`, `ipPoke1Body` — sparse fills of the trivial formula's tables |
| 14 | `ipQRBody` — `t / s` |
| 15 | `ipCoreBody conv` — the whole product with levels `F^q G^r Toom^m` |
| 16 | installer of the Toom words |
| 17 + j | installer of entry `j`'s words `U.M ++ V.M ++ W.M` |

**Trivial formula** `G` of one block: rank `R = |A|·|B|`, `U(r,x) = [x = r / |B|]`,
`V(r,y) = [y = r % |B|]`, `W(z,r) = ipnBlk d φ (r / |B|) (r % |B|) z` (`φ` the table `Φ` read
from memory).  Built at runtime by address tables (`ipExtBody` chains) and pokes.

**Position tables**: `TX[i] = Σ_l xblock_l(i) · Xs^l` for the task index `i` of a `t`-tuple
(built by four `ipExtBody` calls, least significant group first); likewise `TY`, `TZ`.  The
scatter/gather use `d₂ = 1` / `d₃ = 1` with the zero cell `TX[0]`.
-/

namespace APSPResearch
namespace Modular

open Light

/-! ## Small procedures -/

/-- `ext(base, mult, coef, n, T, s₀)`: for `l < n`, `p < base - 1`, `i < s`:
`T[(p+1)·s + i] = T[i] + (p+1)·coef·mult^l`, `s ← s·base`.  Returns the final size
`s₀ · base^n`.  Locals 6 `s`, 7 `w`, 8 `l`, 9 `p`, 10 `i`. -/
def ipExtBody : Stmt :=
  .set 6 (v 5) ;; .set 7 (v 2) ;;
  Stmt.for 8 (v 3)
    (Stmt.for 9 (v 0 -' k 1)
      (Stmt.for 10 (v 6)
        (.store (v 4 +' (v 9 +' k 1) *' v 6 +' v 10) (M (v 4 +' v 10) +' (v 9 +' k 1) *' v 7))) ;;
     .set 6 (v 6 *' v 0) ;; .set 7 (v 7 *' v 1)) ;;
  .set 0 (v 6)

/-- `zero(dst, n)`. Local 2. -/
def ipZeroBody : Stmt := Stmt.for 2 (v 1) (.store (v 0 +' v 2) (k 0))

/-- `poke(dst, n, A, P, src)`: `dst[A[i]] ← e` for `i < n`. Local 5. -/
def ipPokeBody (e : Expr) : Stmt := Stmt.for 5 (v 1) (.store (v 0 +' M (v 2 +' v 5)) e)

def ipPokePhiBody : Stmt := ipPokeBody (M (v 4 +' M (v 3 +' v 5)))
def ipPoke1Body : Stmt := ipPokeBody (k 1)

/-- `qr(t, s)` for `s ≥ 1`: returns `t / s`. Locals 2 `q`, 3 remainder. -/
def ipQRBody : Stmt :=
  .set 2 (k 0) ;; .set 3 (v 0) ;;
  .while (v 1 <' v 3 +' k 1) (.set 3 (v 3 -' v 1) ;; .set 2 (v 2 +' k 1)) ;;
  .set 0 (v 2)

/-! ## The core: levels `F^q G^r Toom^m` -/

/-- The Toom words, in installation order. -/
def ipToomWords (c : PpConv) : List ℤ := c.Um.M ++ c.Vm.M ++ c.Wm.M

/-- Offsets (from the core's `fr`) of the Toom tables and the end of the installed words. -/
def ipOffTV (c : PpConv) : ℕ := 2 + c.Um.M.length
def ipOffTW (c : PpConv) : ℕ := ipOffTV c + c.Vm.M.length
def ipOffEnd (c : PpConv) : ℕ := ipOffTW c + c.Wm.M.length

/-- Core, phase 1: Toom tables, `q`, `r`, `m`, block sizes and powers (locals 24–42).
Args: 0 BC, 1 AB, 2 AC, 3 ACU, 4 ABU, 5 CU, 6 t, 7 L, 8 Bd, 9 f, 10 a, 11 b, 12 c, 13 s,
14 RF, 15 XF, 16 YF, 17 ZF, 18 scF, 19 szF, 20 uF, 21 vF, 22 wF, 23 fr. -/
def ipCPow (c : PpConv) : Stmt :=
  .call 16 [v 23] 24 ;;
  .call 14 [v 6, v 13] 24 ;;
  .set 25 (v 6 -' v 24 *' v 13) ;;
  .call 8 [k c.b, v 7] 26 ;;
  .set 27 (v 1 *' v 2 *' v 3 *' v 4) ;;
  .set 28 (v 0 *' v 1 *' v 4) ;;
  .set 29 (v 0 *' v 2 *' v 3 *' v 5) ;;
  .set 30 (v 27 *' v 28) ;;
  .set 31 (v 30) ;;
  .ite (v 31 <' v 29) (.set 31 (v 29)) .skip ;;
  .call 9 [v 27, v 6] 32 ;;
  .call 9 [v 28, v 6] 33 ;;
  .call 9 [v 29, v 6] 34 ;;
  .call 9 [k c.b, v 26] 35 ;;
  .call 9 [k (2 * c.b - 1), v 26] 36 ;;
  .call 9 [k c.scale.toNat, v 26] 37 ;;
  .call 9 [v 14, v 24] 38 ;;
  .call 9 [v 30, v 25] 39 ;;
  .call 9 [v 18, v 24] 40 ;;
  .call 9 [v 19, v 24] 41 ;;
  .call 9 [v 31, v 25] 42

/-- Core, phase 2: the layout (locals 43–64). -/
def ipCLay (c : PpConv) : Stmt :=
  .set 43 (v 24 +' v 25 +' v 26) ;;
  .set 44 (v 23 +' k (ipOffEnd c)) ;;
  .set 45 (v 44 +' k 3 *' v 43) ;;
  .set 46 (v 45 +' k 3 *' v 43) ;;
  .set 47 (v 46 +' k 3 *' v 43) ;;
  .set 48 (v 47 +' v 30 *' v 27) ;;
  .set 49 (v 48 +' v 30 *' v 28) ;;
  .set 50 (v 49 +' v 29 *' v 30) ;;
  .set 51 (v 50 +' v 30) ;;
  .set 52 (v 51 +' v 30) ;;
  .set 53 (v 52 +' v 0 *' v 1 *' v 2 *' v 3 *' v 4 *' v 5) ;;
  .set 54 (v 53 +' v 0 *' v 1 *' v 2 *' v 3 *' v 4 *' v 5) ;;
  .set 55 (v 54 +' v 32) ;;
  .set 56 (v 55 +' v 33) ;;
  .set 57 (v 56 +' v 34) ;;
  .set 58 (v 57 +' v 36) ;;
  .set 59 (v 58 +' v 32 *' v 35) ;;
  .set 60 (v 59 +' v 33 *' v 35) ;;
  .set 61 (v 60 +' v 34 *' v 36) ;;
  .set 62 (v 38 *' v 39 *' v 36) ;;
  .set 63 (v 41 *' v 42 *' v 36) ;;
  .set 64 (v 40 *' v 37)

/-- A chain of `ext` calls on the table at `eT`; the running size is kept in local `x`. -/
def ipExtCalls (x : ℕ) (eT : Expr) : List (Expr × Expr × Expr × Expr) → Stmt
  | [] => .skip
  | (eb, em, ec, en) :: ds => .call 4 [eb, em, ec, en, eT, v x] x ;; ipExtCalls x eT ds

/-- Build a position table: `T[0] = 0`, size 1, then the extensions. -/
def ipTab (x : ℕ) (eT : Expr) (ds : List (Expr × Expr × Expr × Expr)) : Stmt :=
  .store eT (k 0) ;; .set x (k 1) ;; ipExtCalls x eT ds

/-- The extension descriptors (`base, mult, coef, n`) of the tables. -/
def ipDsAU : List (Expr × Expr × Expr × Expr) :=
  [(v 28, k 1, v 27, k 1), (v 27, k 1, v 28 *' v 27 +' k 1, k 1)]
def ipDsAV : List (Expr × Expr × Expr × Expr) :=
  [(v 28, k 1, v 28 +' k 1, k 1), (v 27, k 1, v 28 *' v 28, k 1)]
def ipDsAW : List (Expr × Expr × Expr × Expr) :=
  [(v 5, k 1, v 30, k 1), (v 4, k 1, v 28 +' k 1, k 1),
   (v 3, k 1, v 5 *' v 30 +' v 4 *' v 28, k 1),
   (v 2, k 1, v 3 *' v 5 *' v 30 +' v 3 *' v 4 *' v 28, k 1),
   (v 1, k 1, v 2 *' v 3 *' v 4 *' v 28 +' v 4, k 1),
   (v 0, k 1, v 2 *' v 3 *' v 5 *' v 30 +' v 1 *' v 4, k 1)]
def ipDsPW : List (Expr × Expr × Expr × Expr) :=
  [(v 5, k 1, k 1, k 1), (v 4, k 1, v 5, k 1), (v 3, k 1, v 4 *' v 5, k 1),
   (v 2, k 1, k 0, k 1), (v 1, k 1, k 0, k 1), (v 0, k 1, k 0, k 1)]
def ipDsTX : List (Expr × Expr × Expr × Expr) :=
  [(v 4, v 27, k 1, v 6), (v 3, v 27, v 4, v 6), (v 2, v 27, v 3 *' v 4, v 6),
   (v 1, v 27, v 2 *' v 3 *' v 4, v 6)]
def ipDsTY : List (Expr × Expr × Expr × Expr) :=
  [(v 4, v 28, k 1, v 6), (v 1, v 28, v 4, v 6), (v 0, v 28, v 1 *' v 4, v 6)]
def ipDsTZ : List (Expr × Expr × Expr × Expr) :=
  [(v 5, v 29, k 1, v 6), (v 3, v 29, v 5, v 6), (v 2, v 29, v 3 *' v 5, v 6),
   (v 0, v 29, v 2 *' v 3 *' v 5, v 6)]
def ipDsCol (c : PpConv) : List (Expr × Expr × Expr × Expr) :=
  [(k (2 * c.b - 1), k c.b, k 1, v 26)]

/-- Core, phase 3a: address and position tables (scratch local 65). -/
def ipCTab (c : PpConv) : Stmt :=
  ipTab 65 (v 50) ipDsAU ;; ipTab 65 (v 51) ipDsAV ;; ipTab 65 (v 52) ipDsAW ;;
  ipTab 65 (v 53) ipDsPW ;; ipTab 65 (v 54) ipDsTX ;; ipTab 65 (v 55) ipDsTY ;;
  ipTab 65 (v 56) ipDsTZ ;; ipTab 65 (v 57) (ipDsCol c)

/-- Core, phase 3b: the trivial formula's tables. -/
def ipCTriv : Stmt :=
  .call 11 [v 47, v 30 *' v 27] 65 ;;
  .call 13 [v 47, v 30, v 50, v 50, v 50] 65 ;;
  .call 11 [v 48, v 30 *' v 28] 65 ;;
  .call 13 [v 48, v 30, v 51, v 51, v 51] 65 ;;
  .call 11 [v 49, v 29 *' v 30] 65 ;;
  .call 12 [v 49, v 0 *' v 1 *' v 2 *' v 3 *' v 4 *' v 5, v 52, v 53, v 9] 65

/-- Core, phase 3c: the descriptor arrays (`F^q G^r`, then `Toom^m`). -/
def ipCDesc (c : PpConv) : Stmt :=
  .call 10 [v 44, v 24, v 15, v 14, v 20, v 25, v 27, v 30, v 47] 65 ;;
  .call 10 [v 44 +' k 3 *' (v 24 +' v 25), v 26, k c.b, k (2 * c.b - 1), v 23 +' k 2,
    k 0, k 0, k 0, k 0] 65 ;;
  .call 10 [v 45, v 24, v 16, v 14, v 21, v 25, v 28, v 30, v 48] 65 ;;
  .call 10 [v 45 +' k 3 *' (v 24 +' v 25), v 26, k c.b, k (2 * c.b - 1),
    v 23 +' k (ipOffTV c), k 0, k 0, k 0, k 0] 65 ;;
  .call 10 [v 46, v 24, v 14, v 17, v 22, v 25, v 30, v 29, v 49] 65 ;;
  .call 10 [v 46 +' k 3 *' (v 24 +' v 25), v 26, k (2 * c.b - 1), k (2 * c.b - 1),
    v 23 +' k (ipOffTW c), k 0, k 0, k 0, k 0] 65

/-- Core, phase 4: scatter both operands, evaluate, gather. -/
def ipCRun : Stmt :=
  .call 5 [v 32, k 1, v 7, v 10, v 54, v 54, v 35, v 58, v 32 *' v 35] 65 ;;
  .call 5 [v 33, k 1, v 7, v 11, v 55, v 55, v 35, v 59, v 33 *' v 35] 65 ;;
  .call 1 [v 43, v 44, v 45, v 46, v 58, v 59, v 60, v 63, v 62, v 61] 65 ;;
  .call 6 [v 34, k 1, v 7, v 56, v 56, v 57, v 36, v 60, v 12, v 64, v 61] 65 ;;
  .set 0 (k 0)

/-- **Core** `core(BC, AB, AC, ACU, ABU, CU, t, L, Bd, f, a, b, c, s, RF, XF, YF, ZF, scF, szF,
uF, vF, wF, fr)`: `q = t / s` levels of the entry formula `F` (tables at `uF, vF, wF`),
`r = t % s` trivial levels, `m = clog b L` Toom levels. -/
def ipCoreBody (c : PpConv) : Stmt :=
  ipCPow c ;; ipCLay c ;; ipCTab c ;; ipCTriv ;; ipCDesc c ;; ipCRun

/-! ## The top: degenerate cases, selection, dispatch -/

/-- The words of an entry, in installation order. -/
def ipEntWords (e : IpEnt) : List ℤ := e.F.U.M ++ e.F.V.M ++ e.F.W.M

/-- An entry whose table can be compared (nonnegative values, the right length). -/
def ipCmpOK (e : IpEnt) : Prop :=
  e.Φ.length = e.d.ACU * e.d.ABU * e.d.CU ∧ ∀ z ∈ e.Φ, 0 ≤ z

instance (e : IpEnt) : Decidable (ipCmpOK e) := by unfold ipCmpOK; infer_instance

/-- Squared difference of an expression and a constant. -/
def ipSq (a : Expr) (n : ℕ) : Expr := (a -' k n) *' (a -' k n)

/-- Mismatch of the dimensions (args 0–5) with `e.d`. -/
def ipDimDiff (d : ShareDims) : Expr :=
  ipSq (v 0) d.BC +' ipSq (v 1) d.AB +' ipSq (v 2) d.AC +' ipSq (v 3) d.ACU +'
    ipSq (v 4) d.ABU +' ipSq (v 5) d.CU

/-- Accumulate the mismatch of `Φ` (at arg 9) with the constant table, from cell `i`. -/
def ipPhiCmp : ℕ → List ℤ → Stmt
  | _, [] => .skip
  | i, z :: zs => .set 23 (v 23 +' ipSq (M (v 9 +' k i)) z.toNat) ;; ipPhiCmp (i + 1) zs

/-- Selection block of entry `j` (`N` entries): if nothing was selected yet and `e` matches,
select `j` (local 22). -/
def ipSelBlock (N j : ℕ) (e : IpEnt) : Stmt :=
  if ipCmpOK e then
    .ite (v 22 =' k N)
      (.set 23 (ipDimDiff e.d) ;;
       .ite (v 23 =' k 0)
         (.set 23 (k 0) ;; ipPhiCmp 0 e.Φ ;; .ite (v 23 =' k 0) (.set 22 (k j)) .skip) .skip)
      .skip
  else .skip

def ipSelBlocks (N : ℕ) : ℕ → List IpEnt → Stmt
  | _, [] => .skip
  | j, e :: es => ipSelBlock N j e ;; ipSelBlocks N (j + 1) es

/-- The arguments of the core for entry `e` (top locals 15–21 hold `d'`, `t'`). -/
def ipEntArgs (e : IpEnt) : List Expr :=
  [v 15, v 16, v 17, v 18, v 19, v 20, v 21, v 7, v 8, v 9, v 10, v 11, v 12,
    k e.s, k e.F.U.R, k e.F.U.X, k e.F.V.X, k e.F.W.R, k e.F.s.toNat, k e.size,
    v 13 +' k 2, v 13 +' k (2 + e.F.U.M.length), v 13 +' k (2 + e.F.U.M.length + e.F.V.M.length),
    v 13 +' k (2 + (ipEntWords e).length)]

/-- The arguments of the core off the menu (`s = t' + 1`, so `q = 0`). -/
def ipOffArgs : List Expr :=
  [v 15, v 16, v 17, v 18, v 19, v 20, v 21, v 7, v 8, v 9, v 10, v 11, v 12,
    v 21 +' k 1, k 1, k 1, k 1, k 1, k 1, k 1, v 13, v 13, v 13, v 13]

/-- Dispatch on local 22: entries `j, j+1, …` (installer `17 + j`), then off the menu. -/
def ipDisp : ℕ → List IpEnt → Stmt
  | _, [] => .call 15 ipOffArgs 26
  | j, e :: es => .ite (v 22 =' k 0) (.call (17 + j) [v 13] 26 ;; .call 15 (ipEntArgs e) 26)
      (.set 22 (v 22 -' k 1) ;; ipDisp (j + 1) es)

/-- Zero dimension and `t ≥ 1`: the output is zero (`Zs^t (2L-1)` cells). -/
def ipZeroBranch : Stmt :=
  .set 24 (v 0 *' v 2 *' v 3 *' v 5) ;;
  .ite (v 24 =' k 0) .skip
    ((.ite (v 24 =' k 1) (.set 25 (k 1)) (.call 9 [v 24, v 6] 25)) ;;
     .call 11 [v 12, v 25 *' (v 7 +' v 7 -' k 1)] 26)

/-- `t ≥ 1`, all dimensions positive: effective `t`, selection, dispatch. -/
def ipNormBranch (es : List IpEnt) : Stmt :=
  .set 15 (v 0) ;; .set 16 (v 1) ;; .set 17 (v 2) ;; .set 18 (v 3) ;; .set 19 (v 4) ;;
  .set 20 (v 5) ;; .set 21 (v 6) ;;
  .ite (v 14 =' k 1) (.set 21 (k 1)) .skip ;;
  .set 22 (k es.length) ;;
  ipSelBlocks es.length 0 es ;;
  ipDisp 0 es

/-- `t = 0`: the core on all-one dimensions, off the menu. -/
def ipT0Branch : Stmt :=
  .set 15 (k 1) ;; .set 16 (k 1) ;; .set 17 (k 1) ;; .set 18 (k 1) ;; .set 19 (k 1) ;;
  .set 20 (k 1) ;; .set 21 (k 0) ;;
  .call 15 ipOffArgs 26

/-- **Top** `top(BC, AB, AC, ACU, ABU, CU, t, L, Bd, f, a, b, c, fr)`. -/
def ipTopBody (es : List IpEnt) : Stmt :=
  .set 14 (v 0 *' v 1 *' v 2 *' v 3 *' v 4 *' v 5) ;;
  .ite (k 0 <' v 6)
    (.ite (v 14 =' k 0) ipZeroBranch (ipNormBranch es))
    ipT0Branch ;;
  .set 0 (k 0)

/-- **The program.** -/
def ipProg (pl : IpPlan) : Program :=
  [ipTopBody pl.ents, ppEvalBody 2, ppKronBody 3, ppModeBody, ipExtBody, ppScatterBody,
    ppGatherBody 7, ppDivBody, ppClogBody, ppPowBody, ppDescBody, ipZeroBody, ipPokePhiBody,
    ipPoke1Body, ipQRBody, ipCoreBody pl.conv,
    selectorArenaInstallCoefficientsBody (ipToomWords pl.conv)] ++
  pl.ents.map (fun e => selectorArenaInstallCoefficientsBody (ipEntWords e))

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
# IP-N: small procedures (`zero`, `poke`, `qr`)
-/

namespace APSPResearch
namespace Modular

open Light ThreeSumApsp

def ipZeroTime (n : ℕ) : ℕ := 20 * n + 20
def ipPokeTime (n : ℕ) : ℕ := 30 * n + 20
def ipQRTime (t s : ℕ) : ℕ := 20 * (t / s) + 20

theorem ipZero_meets {lim : Limits} {P : Program} {d p : ℕ} (hp : P[p]? = some ipZeroBody)
    {μ : ℕ → ℤ} {dst n : ℕ} (hsw : (lim.space : ℤ) ≤ lim.word) (hsp : dst + n ≤ lim.space) :
    Meets lim P p d [(dst : ℤ), n] μ (ipZeroTime n)
      fun _ μ' => (∀ i < n, μ' (dst + i) = 0) ∧ SameOutside μ μ' dst n := by
  apply Meets.of_body hp
  unfold ipZeroBody ipZeroTime
  have hnw : (n : ℤ) ≤ lim.word := by
    have : (n : ℤ) ≤ lim.space := by exact_mod_cast (by omega)
    omega
  refine Ends.mono (Ends.for (fun j σ => σ = ⟨frame [(dst : ℤ), n, (j : ℤ)],
      wrote μ dst (fun _ => 0) j⟩) n 5 ?start ?round ?done ?bound hnw le_rfl) ?hT (fun _ h => h)
  case start =>
    simp only [State.mk.injEq, wrote_zero, and_true]
    funext y; rcases y with _ | _ | _ | y <;> simp [frame, Function.update]
  case round =>
    rintro j σ hj - rfl
    have a1 : ((dst : ℤ) + (j : ℤ)).toNat = dst + j := by
      rw [← Nat.cast_add]; exact Int.toNat_natCast _
    refine Ends.storeLast ?_ ?_ (by simp only [Expr.cost]; omega)
    · refine ⟨by simp [frame], ?_⟩
      simp only [State.mk.injEq]
      refine ⟨?_, ?_⟩
      · funext y; rcases y with _ | _ | _ | y <;> simp [frame, Function.update]
      · simp only [Expr.val, frame, Op.eval, List.getD_cons_succ, List.getD_cons_zero, a1]
        rw [← wrote_succ]; rfl
    · simp only [Expr.Safe, Expr.val, frame, Op.eval, List.getD_cons_succ, List.getD_cons_zero,
        Limits.Addr, true_and]
      have : ((dst : ℤ) + j) < lim.space := by exact_mod_cast (by omega : dst + j < lim.space)
      refine ⟨abs_le.2 ⟨by omega, by omega⟩, by omega, by omega, this⟩
  case done =>
    rintro σ - rfl
    exact ⟨fun i hi => wrote_done (μ := μ) (dst := dst) (f := fun _ => 0) hi,
      sameOutside_wrote (μ := μ) (f := fun _ => 0) le_rfl⟩
  case bound =>
    rintro j σ - - rfl
    exact ⟨trivial, by simp [frame]⟩
  case hT => simp only [Expr.cost]; omega

/-! ## Pokes -/

/-- Memory after the first `j` pokes. -/
def ipPk (μ : ℕ → ℤ) (dst : ℕ) (gA : ℕ → ℕ) (val : ℕ → ℤ) : ℕ → ℕ → ℤ
  | 0 => μ
  | j + 1 => Function.update (ipPk μ dst gA val j) (dst + gA j) (val j)

theorem ipPk_out {μ : ℕ → ℤ} {dst : ℕ} {gA : ℕ → ℕ} {val : ℕ → ℤ} :
    ∀ j a, (∀ i < j, a ≠ dst + gA i) → ipPk μ dst gA val j a = μ a
  | 0, _, _ => rfl
  | j + 1, a, h => by
    rw [ipPk, Function.update_of_ne (h j (by omega)), ipPk_out j a fun i hi => h i (by omega)]

theorem ipPk_in {μ : ℕ → ℤ} {dst : ℕ} {gA : ℕ → ℕ} {val : ℕ → ℤ} {n : ℕ}
    (hinj : ∀ i < n, ∀ i' < n, gA i = gA i' → i = i') :
    ∀ j ≤ n, ∀ i < j, ipPk μ dst gA val j (dst + gA i) = val i
  | 0, _, i, hi => by omega
  | j + 1, hj, i, hi => by
    rw [ipPk]
    by_cases h : i = j
    · subst h; rw [Function.update_self]
    · rw [Function.update_of_ne (fun h' => h (hinj i (by omega) j (by omega) (by omega))),
        ipPk_in hinj j (by omega) i (by omega)]

theorem ipPk_same {μ : ℕ → ℤ} {dst size : ℕ} {gA : ℕ → ℕ} {val : ℕ → ℤ} {n : ℕ}
    (hfit : ∀ i < n, gA i < size) : ∀ j ≤ n, SameOutside μ (ipPk μ dst gA val j) dst size :=
  fun j hj a ha => ipPk_out j a fun i hi h => by unfold Outside at ha; have := hfit i (by omega); omega

/-- A generic poke loop. -/
theorem ipPoke_meets {lim : Limits} {P : Program} {d p : ℕ} {e : Expr}
    (hp : P[p]? = some (ipPokeBody e))
    {μ : ℕ → ℤ} {dst n A Pa src size : ℕ} (gA : ℕ → ℕ) (val : ℕ → ℤ)
    (hA : ∀ i < n, μ (A + i) = gA i) (hfit : ∀ i < n, gA i < size)
    (hinj : ∀ i < n, ∀ i' < n, gA i = gA i' → i = i')
    (hap : A + n ≤ dst ∨ dst + size ≤ A)
    (hec : e.cost ≤ 7)
    (he : ∀ i < n, ∀ μ' : ℕ → ℤ, SameOutside μ μ' dst size →
      e.Safe lim ⟨frame [(dst : ℤ), n, A, Pa, src, i], μ'⟩ ∧
        e.val ⟨frame [(dst : ℤ), n, A, Pa, src, i], μ'⟩ = val i)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hsp : dst + size ≤ lim.space) (hAs : A + n ≤ lim.space) :
    Meets lim P p d [(dst : ℤ), n, A, Pa, src] μ (ipPokeTime n)
      fun _ μ' => (∀ i < n, μ' (dst + gA i) = val i) ∧
        (∀ y, (∀ i < n, gA i ≠ y) → μ' (dst + y) = μ (dst + y)) ∧ SameOutside μ μ' dst size := by
  apply Meets.of_body hp
  unfold ipPokeBody ipPokeTime
  have hnw : (n : ℤ) ≤ lim.word := by
    have : (n : ℤ) ≤ lim.space := by exact_mod_cast (by omega)
    omega
  refine Ends.mono (Ends.for (fun j σ => σ = ⟨frame [(dst : ℤ), n, A, Pa, src, (j : ℤ)],
      ipPk μ dst gA val j⟩) n 15 ?start ?round ?done ?bound hnw le_rfl) ?hT (fun _ h => h)
  case start =>
    simp only [State.mk.injEq]
    refine ⟨?_, rfl⟩
    funext y; rcases y with _ | _ | _ | _ | _ | _ | y <;> simp [frame, Function.update]
  case round =>
    rintro j σ hj - rfl
    have hso := ipPk_same (μ := μ) (dst := dst) (gA := gA) (val := val) hfit j hj.le
    have rA : ipPk μ dst gA val j (A + j) = gA j := by
      rw [hso (A + j) (by unfold Outside; omega), hA j hj]
    have a1 : ((A : ℤ) + (j : ℤ)).toNat = A + j := by
      rw [← Nat.cast_add]; exact Int.toNat_natCast _
    have a2 : ((dst : ℤ) + ((gA j : ℕ) : ℤ)).toNat = dst + gA j := by
      rw [← Nat.cast_add]; exact Int.toNat_natCast _
    obtain ⟨hes, hev⟩ := he j hj _ hso
    refine Ends.storeLast ?_ ?_ (by simp only [Expr.cost]; omega)
    · refine ⟨by simp [frame], ?_⟩
      simp only [State.mk.injEq]
      refine ⟨?_, ?_⟩
      · funext y; rcases y with _ | _ | _ | _ | _ | _ | y <;> simp [frame, Function.update]
      · simp only [Expr.val, frame, Op.eval, List.getD_cons_succ, List.getD_cons_zero, a1, rA, a2]
        rw [ipPk, hev]
    · have h1 : ((A : ℤ) + j) < lim.space := by exact_mod_cast (by omega : A + j < lim.space)
      have h2 : ((dst : ℤ) + (gA j : ℕ)) < lim.space := by
        exact_mod_cast (by have := hfit j hj; omega : dst + gA j < lim.space)
      simp only [Expr.Safe, Expr.val, frame, Op.eval, List.getD_cons_succ, List.getD_cons_zero,
        Limits.Addr, true_and, a1, rA]
      exact ⟨⟨⟨abs_le.2 ⟨by omega, by omega⟩, by omega, h1⟩, abs_le.2 ⟨by omega, by omega⟩⟩,
        hes, by omega, h2⟩
  case done =>
    rintro σ - rfl
    exact ⟨fun i hi => ipPk_in hinj n le_rfl i hi,
      fun y hy => ipPk_out n _ fun i hi h => hy i hi (by omega), ipPk_same hfit n le_rfl⟩
  case bound =>
    rintro j σ - - rfl
    exact ⟨trivial, by simp [frame]⟩
  case hT => simp only [Expr.cost]; omega

/-! ## Quotient -/

theorem ipQR_meets {lim : Limits} {P : Program} {d p : ℕ} (hp : P[p]? = some ipQRBody)
    {μ : ℕ → ℤ} {t s : ℕ} (hs : 1 ≤ s) (hw : ((t + s + 1 : ℕ) : ℤ) ≤ lim.word) :
    Meets lim P p d [(t : ℤ), s] μ (ipQRTime t s) fun r μ' => r = ((t / s : ℕ) : ℤ) ∧ μ' = μ := by
  apply Meets.of_body hp
  unfold ipQRBody ipQRTime
  set q := t / s with hq
  have hqs : q * s ≤ t := Nat.div_mul_le_self t s
  push_cast at hw
  refine Ends.setToThen 0 ?_ (by light_side) (by simp only [Expr.cost]; omega)
  refine Ends.setToThen t ?_ (by light_side) (by simp only [Expr.cost]; omega)
  simp only [setLocal]
  rw [show ((t : ℤ)) = (t : ℤ) - ((0 : ℕ) : ℤ) * s by simp]
  have hw1 : (1 : ℤ) ≤ lim.word := by omega
  refine Ends.next (q * 14 + 6) (Ends.whileBlock (fun j σ =>
      σ = ⟨frame [(t : ℤ), s, (j : ℤ), (t : ℤ) - j * s], μ⟩) q
      (by simp) ?round ?done (by simp only [Cond.cost, Expr.cost, Stmt.blockCost]; omega))
    (by simp only [Cond.cost, Expr.cost, Stmt.blockCost]; omega)
  case round =>
    rintro j σ hj rfl
    have hjs : (j + 1) * s ≤ t := le_trans (Nat.mul_le_mul_right _ hj) hqs
    have hjs' : ((j : ℤ) + 1) * s ≤ t := by exact_mod_cast hjs
    have hj0 : (0 : ℤ) ≤ j * s := by positivity
    have hjw : (j : ℤ) + 1 ≤ t := by
      have : j + 1 ≤ (j + 1) * s := Nat.le_mul_of_pos_right _ (by omega)
      exact_mod_cast (by omega : j + 1 ≤ t)
    refine ⟨⟨trivial, ⟨trivial, hw1, ?_⟩⟩, ?_, ?_⟩
    · simp only [Expr.val, frame, Op.eval, List.getD_cons_succ, List.getD_cons_zero]
      rw [abs_le]; constructor <;> push_cast <;> nlinarith
    · simp only [Cond.Holds, Expr.val, frame, Op.eval, List.getD_cons_succ, List.getD_cons_zero]
      push_cast; nlinarith
    · refine ⟨⟨⟨trivial, trivial, ?_⟩, ⟨trivial, hw1, ?_⟩⟩, ?_⟩
      · simp only [Expr.val, frame, Op.eval, List.getD_cons_succ, List.getD_cons_zero]
        rw [abs_le]; constructor <;> push_cast <;> nlinarith
      · simp only [Stmt.after, Expr.val, frame, Op.eval, List.getD_cons_succ, List.getD_cons_zero,
          Function.update]
        simp
        rw [abs_le]; constructor <;> omega
      · simp only [Stmt.after, Expr.val, Op.eval, State.mk.injEq, and_true]
        funext y; rcases y with _ | _ | _ | _ | y <;> simp [frame, Function.update] <;> ring
  case done =>
    rintro σ rfl
    refine ⟨⟨trivial, ⟨trivial, hw1, ?_⟩⟩, ?_, ?_⟩
    · simp only [Expr.val, frame, Op.eval, List.getD_cons_succ, List.getD_cons_zero]
      have : (0 : ℤ) ≤ q * s := by positivity
      have : ((q : ℤ) * s) ≤ t := by exact_mod_cast hqs
      rw [abs_le]; constructor <;> push_cast <;> nlinarith
    · simp only [Cond.Holds, Expr.val, frame, Op.eval, List.getD_cons_succ, List.getD_cons_zero]
      have : t - q * s < s := by
        have := Nat.mod_lt t (show 0 < s by omega)
        have := Nat.div_add_mod t s
        rw [hq, mul_comm]; omega
      have : ((t : ℤ) - q * s) < s := by
        have h' : ((t - q * s : ℕ) : ℤ) < s := by exact_mod_cast this
        push_cast [Nat.cast_sub hqs] at h'; exact h'
      omega
    · refine Ends.setTo (q : ℤ) ?_ (by light_side) (by simp only [Expr.cost]; omega)
      simp [frame]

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
# IP-N: `ipExtBody` (extend a table by one digit group) and chains of extensions

`ext(base, mult, coef, n, T, s₀)` turns the table `f` on `[0, s₀)` into
`i ↦ f (i % s₀) + ppSpread base mult coef n (i / s₀)` on `[0, s₀ · base^n)`.  Unlike
`ppDigitBody` it allows `base = 1`.
-/

namespace APSPResearch
namespace Modular

open Light ThreeSumApsp

/-- The table after `l` levels of an extension. -/
def ipExtS (f : ℕ → ℕ) (s₀ base mult coef l : ℕ) (i : ℕ) : ℕ :=
  f (i % s₀) + ppSpread base mult coef l (i / s₀)

def ipExtTime (base n s₀ : ℕ) : ℕ := 60 * (n + 1) * (base + 1) * (s₀ * base ^ n) + 60

theorem ipExtS_step {f : ℕ → ℕ} {s₀ b m c l dg i : ℕ} (hs : 1 ≤ s₀) (hb : 1 ≤ b) (hdg : dg < b)
    (hi : i < s₀ * b ^ l) :
    ipExtS f s₀ b m c (l + 1) (dg * (s₀ * b ^ l) + i) = ipExtS f s₀ b m c l i + dg * c * m ^ l := by
  unfold ipExtS
  have e1 : (dg * (s₀ * b ^ l) + i) % s₀ = i % s₀ := by
    rw [show dg * (s₀ * b ^ l) + i = i + (dg * b ^ l) * s₀ by ring, Nat.add_mul_mod_self_right]
  have e2 : (dg * (s₀ * b ^ l) + i) / s₀ = dg * b ^ l + i / s₀ := by
    rw [show dg * (s₀ * b ^ l) + i = i + (dg * b ^ l) * s₀ by ring, Nat.add_mul_div_right _ _ hs]
    ring
  have hi' : i / s₀ < b ^ l := Nat.div_lt_of_lt_mul hi
  rw [e1, e2]
  have := ppSpread_step (m := m) (c := c) hb hdg hi'
  have h2 : ppSpread b m c (l + 1) (dg * b ^ l + i / s₀) = ppSpread b m c l (i / s₀) + dg * c * m ^ l := by
    exact_mod_cast this
  rw [h2]; ring

theorem ipExtS_low {f : ℕ → ℕ} {s₀ b m c l i : ℕ} (hs : 1 ≤ s₀) (hb : 1 ≤ b) (hi : i < s₀ * b ^ l) :
    ipExtS f s₀ b m c (l + 1) i = ipExtS f s₀ b m c l i := by
  have := ipExtS_step (f := f) (m := m) (c := c) (dg := 0) hs hb (by omega) hi
  simpa using this

theorem ipExtS_le {f : ℕ → ℕ} {s₀ b m c l i Bf : ℕ} (hs : 1 ≤ s₀) (hb : 1 ≤ b)
    (hf : ∀ j < s₀, f j ≤ Bf) : ipExtS f s₀ b m c l i ≤ Bf + l * (b * c * (m + 1) ^ l) := by
  unfold ipExtS
  have := hf (i % s₀) (Nat.mod_lt _ (by omega))
  have := ppSpread_le (m := m) (c := c) (l := l) (i := i / s₀) hb
  omega

/-- The memory read and the cell write of one inner round. -/
theorem ipExt_inner {lim : Limits} {P : Program} {d : ℕ} {μ : ℕ → ℤ} {f : ℕ → ℕ}
    {base mult coef n T s₀ l dg i W : ℕ} (hs : 1 ≤ s₀) (hb : 1 ≤ base) (hl : l < n)
    (hdg : dg + 1 < base)
    (hi : i < s₀ * base ^ l) (hW : ((W : ℕ) : ℤ) ≤ lim.word) (hsw : (lim.space : ℤ) ≤ lim.word)
    (hsp : T + s₀ * base ^ n ≤ lim.space)
    (hWs : ∀ i', ipExtS f s₀ base mult coef (l + 1) i' ≤ W) (hWc : base * (coef * mult ^ l) ≤ W)
    (a8 : ℤ) :
    Ends lim P d (.store (v 4 +' (v 9 +' k 1) *' v 6 +' v 10) (M (v 4 +' v 10) +' (v 9 +' k 1) *' v 7))
      ⟨frame [(base : ℤ), mult, coef, n, T, s₀, ((s₀ * base ^ l : ℕ) : ℤ),
        ((coef * mult ^ l : ℕ) : ℤ), a8, dg, i],
        wrote μ T (fun t => (ipExtS f s₀ base mult coef (l + 1) t : ℤ))
          ((dg + 1) * (s₀ * base ^ l) + i)⟩ 20
      (fun σ' => σ'.mem =
        wrote μ T (fun t => (ipExtS f s₀ base mult coef (l + 1) t : ℤ))
          ((dg + 1) * (s₀ * base ^ l) + (i + 1))) := by
  set Bl := s₀ * base ^ l with hBl
  set Cl := coef * mult ^ l with hCl
  set S : ℕ → ℤ := fun t => (ipExtS f s₀ base mult coef (l + 1) t : ℤ)
  have hBl1 : (dg + 1) * Bl + i < s₀ * base ^ n :=
    calc (dg + 1) * Bl + i < (dg + 1) * Bl + Bl := by omega
      _ = (dg + 2) * Bl := by ring
      _ ≤ base * Bl := Nat.mul_le_mul_right _ (by omega)
      _ = s₀ * base ^ (l + 1) := by rw [hBl, pow_succ]; ring
      _ ≤ s₀ * base ^ n := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hl)
  have hread : wrote μ T S ((dg + 1) * Bl + i) (T + i) = ipExtS f s₀ base mult coef l i := by
    rw [wrote_done (by nlinarith)]
    simp only [S]
    exact_mod_cast ipExtS_low hs hb hi
  have hval : S ((dg + 1) * Bl + i) = ipExtS f s₀ base mult coef l i + ((dg + 1 : ℕ) : ℤ) * Cl := by
    simp only [S, hCl]
    rw [ipExtS_step hs hb hdg hi]
    push_cast; ring
  have a1 : ((T : ℤ) + ((dg : ℤ) + 1) * (Bl : ℤ) + (i : ℤ)).toNat = T + ((dg + 1) * Bl + i) := by
    rw [show ((T : ℤ) + ((dg : ℤ) + 1) * Bl + i) = ((T + ((dg + 1) * Bl + i) : ℕ) : ℤ) by
      push_cast; ring]
    exact Int.toNat_natCast _
  have a2 : ((T : ℤ) + (i : ℤ)).toNat = T + i := by
    rw [← Nat.cast_add]; exact Int.toNat_natCast _
  refine Ends.storeLast ?_ ?_ (by light_time)
  · simp only [Expr.val, frame, Op.eval, List.getD_cons_succ, List.getD_cons_zero, Nat.cast_one, a1, a2, hread]
    have : ((ipExtS f s₀ base mult coef l i : ℕ) : ℤ) + ((dg : ℤ) + 1) * (Cl : ℤ) =
        S ((dg + 1) * Bl + i) := by rw [hval]; push_cast; ring
    rw [this, wrote_succ]
    rfl
  · simp only [Expr.Safe, Expr.val, frame, Op.eval, List.getD_cons_succ, List.getD_cons_zero,
      Limits.Addr, Nat.cast_one, a2, hread, true_and]
    have key : ∀ z : ℤ, 0 ≤ z → z ≤ W → |z| ≤ lim.word := fun z h0 h1 =>
      abs_le.2 ⟨by omega, by omega⟩
    have z1 : ((T : ℤ) + ((dg : ℤ) + 1) * Bl + i) < lim.space := by
      have : T + ((dg + 1) * Bl + i) < lim.space := by omega
      push_cast at this ⊢; linarith
    have z2 : ((dg : ℤ) + 1) * Bl ≤ (dg + 1) * Bl + i := by omega
    have z3 : (0 : ℤ) ≤ ((dg : ℤ) + 1) * Bl := by positivity
    have z4 : ((dg : ℤ) + 1) * Cl ≤ W := by
      have : (dg + 1) * Cl ≤ W := le_trans (Nat.mul_le_mul_right _ (by omega)) hWc
      exact_mod_cast this
    have z5 : ((ipExtS f s₀ base mult coef l i : ℕ) : ℤ) + ((dg : ℤ) + 1) * Cl ≤ W := by
      have := hWs ((dg + 1) * Bl + i)
      have h := hval
      simp only [S] at h
      push_cast at h ⊢
      have : ((ipExtS f s₀ base mult coef (l + 1) ((dg + 1) * Bl + i) : ℕ) : ℤ) ≤ W := by
        exact_mod_cast this
      push_cast at this
      linarith
    have z6 : (0 : ℤ) ≤ ((dg : ℤ) + 1) * Cl := by positivity
    have z7 : (T : ℤ) + i < lim.space := by
      have : T + i < lim.space := by omega
      exact_mod_cast this
    have kS : ∀ z : ℤ, 0 ≤ z → z < lim.space → |z| ≤ lim.word := fun z h0 h1 =>
      abs_le.2 ⟨by omega, by omega⟩
    have z9 : (dg : ℤ) + 1 < lim.space := by
      have : dg + 1 ≤ (dg + 1) * Bl := Nat.le_mul_of_pos_right _ (by positivity)
      have : dg + 1 < lim.space := by omega
      exact_mod_cast this
    have w1 : (1 : ℤ) ≤ lim.word := by omega
    have w2 := kS _ (by positivity) z9
    exact ⟨⟨⟨⟨⟨w1, w2⟩, kS _ z3 (by omega)⟩, kS _ (by positivity) (by omega)⟩,
      kS _ (by positivity) z1⟩, ⟨⟨kS _ (by positivity) z7, by positivity, z7⟩,
      ⟨⟨w1, w2⟩, key _ z6 z4⟩, key _ (by positivity) z5⟩, by positivity, z1⟩

theorem ipExt_meets {lim : Limits} {P : Program} {d p : ℕ} (hp : P[p]? = some ipExtBody)
    {μ : ℕ → ℤ} {base mult coef n T s₀ Bf : ℕ} (f : ℕ → ℕ) (hs : 1 ≤ s₀) (hb : 1 ≤ base)
    (hT : ∀ i < s₀, μ (T + i) = f i) (hf : ∀ i < s₀, f i ≤ Bf)
    (hword : ((Bf + (n + 1) * (base * coef * (mult + 1) ^ n) : ℕ) : ℤ) ≤ lim.word)
    (hnb : ((n + base : ℕ) : ℤ) ≤ lim.word)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hsp : T + s₀ * base ^ n ≤ lim.space) :
    Meets lim P p d [(base : ℤ), mult, coef, n, T, s₀] μ (ipExtTime base n s₀)
      fun r μ' => r = ((s₀ * base ^ n : ℕ) : ℤ) ∧
        (∀ i < s₀ * base ^ n, μ' (T + i) = ipExtS f s₀ base mult coef n i) ∧
        SameOutside μ μ' T (s₀ * base ^ n) := by
  set W := Bf + (n + 1) * (base * coef * (mult + 1) ^ n) with hWdef
  set S : ℕ → ℕ → ℤ := fun l t => (ipExtS f s₀ base mult coef l t : ℤ)
  have hWs : ∀ l ≤ n, ∀ t, ipExtS f s₀ base mult coef l t ≤ W := by
    intro l hl t
    refine le_trans (ipExtS_le hs hb hf) ?_
    have : l * (base * coef * (mult + 1) ^ l) ≤ (n + 1) * (base * coef * (mult + 1) ^ n) :=
      Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hl))
    omega
  have hWc : ∀ l ≤ n, base * (coef * mult ^ l) ≤ W := by
    intro l hl
    have : base * coef * mult ^ l ≤ base * coef * (mult + 1) ^ n :=
      Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left (by omega) _).trans
        (Nat.pow_le_pow_right (by omega) hl))
    have : base * coef * (mult + 1) ^ n ≤ (n + 1) * (base * coef * (mult + 1) ^ n) :=
      Nat.le_mul_of_pos_left _ (by omega)
    rw [← mul_assoc]; omega
  have hWw : ((W : ℕ) : ℤ) ≤ lim.word := hword
  have hBn1 : 1 ≤ base ^ n := Nat.one_le_pow _ _ (by omega)
  have hBl : ∀ l ≤ n, s₀ * base ^ l ≤ s₀ * base ^ n := fun l hl =>
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hl)
  have hs1 : s₀ ≤ s₀ * base ^ n := Nat.le_mul_of_pos_right _ (by omega)
  have hnw : (n : ℤ) ≤ lim.word := by push_cast at hnb; omega
  have hbw : ((base - 1 : ℕ) : ℤ) ≤ lim.word := by push_cast at hnb; omega
  have hcw : (coef : ℤ) ≤ lim.word := by
    have : coef ≤ W := le_trans (by
      have := Nat.mul_le_mul (Nat.le_refl (base * coef)) (Nat.one_le_pow n (mult + 1) (by omega))
      have : coef ≤ base * coef := Nat.le_mul_of_pos_left _ (by omega)
      have : base * coef * (mult + 1) ^ n ≤ (n + 1) * (base * coef * (mult + 1) ^ n) :=
        Nat.le_mul_of_pos_left _ (by omega)
      nlinarith) (le_refl W)
    have : (coef : ℤ) ≤ W := by exact_mod_cast this
    omega
  have hw1 : (1 : ℤ) ≤ lim.word := by
    have : (1 : ℤ) ≤ lim.space := by exact_mod_cast (show 1 ≤ lim.space by omega)
    omega
  obtain ⟨b', rfl⟩ : ∃ b', base = b' + 1 := ⟨base - 1, by omega⟩
  set X := s₀ * (b' + 1) ^ n with hX
  set B := 28 * X * (b' + 1) + 16 * (b' + 1) + 16 with hB
  have htot : n * (1 + B + 7) + 1 + 5 + 12 ≤ ipExtTime (b' + 1) n s₀ := by
    show n * (1 + B + 7) + 1 + 5 + 12 ≤ 60 * (n + 1) * (b' + 1 + 1) * X + 60
    have hX1 : 1 ≤ X := Nat.one_le_iff_ne_zero.2 (by positivity)
    have hmain : n * (1 + B + 7) ≤ n * (60 * (b' + 1 + 1) * X) := by
      apply Nat.mul_le_mul_left
      rw [hB]
      nlinarith
    have e : 60 * (n + 1) * (b' + 1 + 1) * X = n * (60 * (b' + 1 + 1) * X) + 60 * (b' + 1 + 1) * X := by
      ring
    have : 60 ≤ 60 * (b' + 1 + 1) * X := by nlinarith
    omega
  apply Meets.of_body hp
  unfold ipExtBody
  refine Ends.setToThen s₀ ?_ (by light_side) (by unfold ipExtTime; simp only [Expr.cost]; omega)
  refine Ends.setToThen coef ?_ (by light_side) (by unfold ipExtTime; simp only [Expr.cost]; omega)
  simp only [setLocal]
  refine Ends.next (n * (1 + B + 7) + 1 + 5) (Ends.for (fun l σ => ∃ a9 a10 : ℤ, σ = ⟨frame
      [((b' + 1 : ℕ) : ℤ), (mult : ℤ), (coef : ℤ), (n : ℤ), (T : ℤ), (s₀ : ℤ),
        ((s₀ * (b' + 1) ^ l : ℕ) : ℤ), ((coef * mult ^ l : ℕ) : ℤ), (l : ℤ), a9, a10],
      wrote μ T (S l) (s₀ * (b' + 1) ^ l)⟩) n B ?start ?round ?done ?bound hnw (le_refl _)) ?hT
  case start =>
    refine ⟨0, 0, ?_⟩
    simp only [State.mk.injEq]
    constructor
    · funext y
      rcases y with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | y <;> simp [frame, Function.update]
    · funext a
      unfold wrote
      split_ifs with ha
      · simp only [S, pow_zero, mul_one] at ha ⊢
        have := hT (a - T) (by omega)
        rw [show T + (a - T) = a by omega] at this
        rw [this]
        simp [ipExtS, Nat.mod_eq_of_lt (show a - T < s₀ by omega),
          Nat.div_eq_of_lt (show a - T < s₀ by omega), ppSpread]
      · rfl
  case round =>
    rintro l σ hl - ⟨a9, a10, rfl⟩
    set Bl := s₀ * (b' + 1) ^ l with hBl'
    have hBlB : Bl ≤ X := hBl l hl.le
    have hBlw : ((Bl : ℕ) : ℤ) ≤ lim.word := by
      have : (Bl : ℤ) ≤ lim.space := by exact_mod_cast (show Bl ≤ lim.space by omega)
      omega
    have hb'w : ((b' : ℕ) : ℤ) ≤ lim.word := by simpa using hbw
    have hMid : b' * (28 * Bl + 16) + 8 + 8 ≤ B := by
      have := Nat.mul_le_mul (show b' ≤ b' + 1 by omega)
        (show 28 * Bl + 16 ≤ 28 * X + 16 by omega)
      have e : (b' + 1) * (28 * X + 16) = 28 * X * (b' + 1) + 16 * (b' + 1) := by ring
      omega
    refine Ends.next (b' * (28 * Bl + 16) + 8)
      (Ends.forScratch [10] (fun dg M => M = wrote μ T (S (l + 1)) ((dg + 1) * Bl)) b'
        (28 * Bl + 6) ?ms ?mr ?md ?mb (by simp) (by simp) hb'w ?mt) (by omega)
    case ms =>
      rw [zero_add, one_mul]
      exact wrote_congr fun i hi => by
        simp only [S]; exact_mod_cast (ipExtS_low hs (by omega) hi).symm
    case mb =>
      intro j l10 M _ _
      simp only [refreshLocals, setLocal]
      refine ⟨by simp [abs_le] <;> omega, by simp⟩
    case mt =>
      simp only [Expr.cost]
      nlinarith
    case mr =>
      intro dg l10 M hdg hM
      simp only [refreshLocals, setLocal]
      refine Ends.forScratch [] (fun i M' => M' = wrote μ T (S (l + 1)) ((dg + 1) * Bl + i)) Bl 20
        (by rw [hM, add_zero]) ?ir ?id ?ib (by simp) (by simp) hBlw (by simp only [Expr.cost]; omega)
      case ir =>
        intro i l11 M2 hi hM2
        simp only [refreshLocals, setLocal]
        rw [hM2]
        exact ipExt_inner hs (by omega) hl (by omega) hi hWw hsw hsp (hWs (l + 1) hl)
          (hWc l hl.le) _
      case id =>
        intro l11 M2 hM2
        rw [hM2]; ring_nf
      case ib =>
        intro j l11 M2 _ _
        simp only [refreshLocals, setLocal]
        exact ⟨by simp, by simp⟩
    case md =>
      intro l10 M hM
      simp only [refreshLocals, setLocal]
      have hBl1 : s₀ * (b' + 1) ^ (l + 1) ≤ X := hBl (l + 1) hl
      have hc1 : coef * mult ^ (l + 1) ≤ W :=
        le_trans (Nat.le_mul_of_pos_left _ (by omega)) (hWc (l + 1) hl)
      refine Ends.setToThen ((s₀ * (b' + 1) ^ (l + 1) : ℕ) : ℤ) ?_ ?_ (by simp only [Expr.cost]; omega)
      · refine Ends.setTo ((coef * mult ^ (l + 1) : ℕ) : ℤ) ?_ ?_ (by simp only [Expr.cost]; omega)
        · simp only [setLocal]
          refine ⟨by simp [frame], ↑b', l10 10, ?_⟩
          simp only [State.mk.injEq]
          constructor
          · funext y
            rcases y with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | y <;>
              simp [frame, Function.update]
          · rw [hM]; congr 1; rw [hBl']; ring
        · have : ((coef * mult ^ (l + 1) : ℕ) : ℤ) ≤ lim.word := by
            have : ((coef * mult ^ (l + 1) : ℕ) : ℤ) ≤ W := by exact_mod_cast hc1
            omega
          simp only [Expr.Gives, Expr.Safe, Expr.val, frame, Op.eval, List.getD_cons_succ,
            List.getD_cons_zero, true_and, setLocal]
          have e : ((coef * mult ^ l : ℕ) : ℤ) * (mult : ℤ) = ((coef * mult ^ (l + 1) : ℕ) : ℤ) := by
            push_cast; ring
          rw [e]
          exact ⟨abs_le.2 ⟨by omega, this⟩, rfl⟩
      · have : ((s₀ * (b' + 1) ^ (l + 1) : ℕ) : ℤ) ≤ lim.word := by
          have : ((s₀ * (b' + 1) ^ (l + 1) : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast (by omega)
          omega
        simp only [Expr.Gives, Expr.Safe, Expr.val, frame, Op.eval, List.getD_cons_succ,
          List.getD_cons_zero, true_and]
        have e : ((Bl : ℕ) : ℤ) * ((b' + 1 : ℕ) : ℤ) = ((s₀ * (b' + 1) ^ (l + 1) : ℕ) : ℤ) := by
          rw [hBl']; push_cast; ring
        rw [e]
        exact ⟨abs_le.2 ⟨by omega, this⟩, rfl⟩
  case done =>
    rintro σ - ⟨a9, a10, rfl⟩
    refine Ends.setTo ((s₀ * (b' + 1) ^ n : ℕ) : ℤ) ?_ (by light_side) (by simp only [Expr.cost]; omega)
    refine ⟨by simp [setLocal, frame, hX], fun i hi => ?_, ?_⟩
    swap
    · exact sameOutside_wrote (μ := μ) (f := S n) le_rfl
    show wrote μ T (S n) (s₀ * (b' + 1) ^ n) (T + i) = _
    rw [wrote_done hi]
  case bound =>
    rintro j σ - - ⟨a9, a10, rfl⟩
    exact ⟨by simp, by simp⟩
  case hT =>
    simp only [Expr.cost]
    omega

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
# IP-N: chains of `ext` calls (`ipTab`)

A table is built by `T[0] = 0` and a list of extensions `(base, mult, coef, n)`; the running size
is kept in a scratch local.  The result is `ipExtF vs (fun _ => 0) 1`.
-/

namespace APSPResearch
namespace Modular

open Light ThreeSumApsp

/-- The table after a list of extensions. -/
def ipExtF : List (ℕ × ℕ × ℕ × ℕ) → (ℕ → ℕ) → ℕ → (ℕ → ℕ)
  | [], f, _ => f
  | (b, m, c, n) :: vs, f, s => ipExtF vs (ipExtS f s b m c n) (s * b ^ n)

/-- Its size. -/
def ipExtSz : List (ℕ × ℕ × ℕ × ℕ) → ℕ → ℕ
  | [], s => s
  | (b, _, _, n) :: vs, s => ipExtSz vs (s * b ^ n)

/-- The word budget of a chain. -/
def ipTabW : List (ℕ × ℕ × ℕ × ℕ) → ℕ
  | [] => 0
  | (b, m, c, n) :: vs => (n + b + (n + 1) * (b * c * (m + 1) ^ n)) + ipTabW vs

/-- The time of a chain started at size `s`. -/
def ipExtCallsTime : List (ℕ × ℕ × ℕ × ℕ) → ℕ → ℕ
  | [], _ => 0
  | (b, _, _, n) :: vs, s => 110 + ipExtTime b n s + ipExtCallsTime vs (s * b ^ n)

def ipTabTime (vs : List (ℕ × ℕ × ℕ × ℕ)) : ℕ := 30 + ipExtCallsTime vs 1

theorem ipExtSz_ge : ∀ (vs : List (ℕ × ℕ × ℕ × ℕ)) (s : ℕ), (∀ q ∈ vs, 1 ≤ q.1) → s ≤ ipExtSz vs s
  | [], _, _ => le_rfl
  | (b, m, c, n) :: vs, s, h => by
    have hb : 1 ≤ b := h (b, m, c, n) (by simp)
    have := ipExtSz_ge vs (s * b ^ n) fun q hq => h q (by simp [hq])
    have : s ≤ s * b ^ n := Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero (by positivity))
    simp only [ipExtSz]; omega

theorem ip_setLocal_last (L : List ℤ) (a b : ℤ) : setLocal (L ++ [a]) L.length b = L ++ [b] := by
  have := pqt_setLocal_append L [a] 0 b
  simpa using this


/-- Values of the expressions of a chain step, independent of the scratch local and memory. -/
def IpChainVals (lim : Limits) (L : List ℤ) (q : Expr × Expr × Expr × Expr) (w : ℕ × ℕ × ℕ × ℕ) :
    Prop :=
  ∀ (z : ℤ) (μ' : ℕ → ℤ),
    (∀ e ∈ [q.1, q.2.1, q.2.2.1, q.2.2.2], e.Safe lim ⟨frame (L ++ [z]), μ'⟩) ∧
      [q.1, q.2.1, q.2.2.1, q.2.2.2].map (·.val ⟨frame (L ++ [z]), μ'⟩) =
        [(w.1 : ℤ), (w.2.1 : ℤ), (w.2.2.1 : ℤ), (w.2.2.2 : ℤ)] ∧
      q.1.cost + q.2.1.cost + q.2.2.1.cost + q.2.2.2.cost ≤ 80

theorem ipExtCalls_ends {lim : Limits} {P : Program} {d : ℕ} (hp : P[4]? = some ipExtBody)
    (L : List ℤ) {eT : Expr} {T : ℕ}
    (heT : ∀ (z : ℤ) (μ' : ℕ → ℤ), eT.Safe lim ⟨frame (L ++ [z]), μ'⟩ ∧
      eT.val ⟨frame (L ++ [z]), μ'⟩ = T ∧ eT.cost ≤ 20)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hd : d < lim.depth) :
    ∀ (ds : List (Expr × Expr × Expr × Expr)) (vs : List (ℕ × ℕ × ℕ × ℕ)) (f : ℕ → ℕ)
      (s Bf : ℕ) (μ : ℕ → ℤ),
      List.Forall₂ (IpChainVals lim L) ds vs → (∀ q ∈ vs, 1 ≤ q.1) → 1 ≤ s →
      (∀ i < s, μ (T + i) = f i) → (∀ i < s, f i ≤ Bf) →
      (((Bf + ipTabW vs : ℕ) : ℤ) ≤ lim.word) → T + ipExtSz vs s ≤ lim.space →
      Ends lim P d (ipExtCalls L.length eT ds) ⟨frame (L ++ [(s : ℤ)]), μ⟩ (ipExtCallsTime vs s)
        fun σ' => ∃ μ', σ' = ⟨frame (L ++ [(ipExtSz vs s : ℤ)]), μ'⟩ ∧
          (∀ i < ipExtSz vs s, μ' (T + i) = ipExtF vs f s i) ∧
          SameOutside μ μ' T (ipExtSz vs s)
  | [], [], f, s, Bf, μ, _, _, _, hT, _, _, _ => by
    simp only [ipExtSz, ipExtF]
    exact Ends.skip ⟨μ, rfl, fun i hi => by rw [hT i hi], fun _ _ => rfl⟩
  | (eb, em, ec, en) :: ds, (b, m, c, n) :: vs, f, s, Bf, μ, h2, hb, hs, hT, hf, hW, hsp => by
    rcases List.forall₂_cons.1 h2 with ⟨hq, h2⟩
    have hb1 : 1 ≤ b := hb (b, m, c, n) (by simp)
    have hbs : ∀ q ∈ vs, 1 ≤ q.1 := fun q hq => hb q (by simp [hq])
    have hge := ipExtSz_ge vs (s * b ^ n) hbs
    simp only [ipExtSz, ipTabW, ipExtF, ipExtCallsTime] at hsp hW hge ⊢
    obtain ⟨hqs, hqv, hqc⟩ := hq (s : ℤ) μ
    dsimp only at hqs hqv hqc
    obtain ⟨hTs, hTv, hTc⟩ := heT (s : ℤ) μ
    have hnX : n * (b * c * (m + 1) ^ n) ≤ (n + 1) * (b * c * (m + 1) ^ n) :=
      Nat.mul_le_mul_right _ (Nat.le_succ n)
    have hW1 : ((Bf + (n + 1) * (b * c * (m + 1) ^ n) : ℕ) : ℤ) ≤ lim.word :=
      le_trans (Nat.cast_le.2 (by omega)) hW
    have hW2 : ((n + b : ℕ) : ℤ) ≤ lim.word := le_trans (Nat.cast_le.2 (by omega)) hW
    have hW3 : ((Bf + n * (b * c * (m + 1) ^ n) + ipTabW vs : ℕ) : ℤ) ≤ lim.word :=
      le_trans (Nat.cast_le.2 (by omega)) hW
    unfold ipExtCalls
    refine Ends.callToThen (ipExt_meets (d := d + 1) hp f hs hb1 hT hf hW1 hW2 hsw (by omega)) ?_
      ?_ hd ?_
    · rintro r μ1 ⟨rfl, hF, hso⟩
      rw [ip_setLocal_last]
      have hs' : 1 ≤ s * b ^ n := Nat.one_le_iff_ne_zero.2 (by positivity)
      refine Ends.mono (ipExtCalls_ends hp L heT hsw hd ds vs _ (s * b ^ n)
        (Bf + n * (b * c * (m + 1) ^ n)) μ1 h2 hbs hs' hF
        (fun i _ => ipExtS_le hs hb1 hf) hW3 hsp) ?_ ?_
      · simp only [List.map, Expr.cost, List.sum_cons, List.sum_nil]; omega
      · rintro σ' ⟨μ2, rfl, hF2, hso2⟩
        exact ⟨μ2, rfl, hF2, fun a ha => by
          rw [hso2 a (by unfold Outside at *; omega), hso a (by unfold Outside at *; omega)]⟩
    · refine ⟨?_, ?_⟩
      · intro e he
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl
        · exact hqs _ (by simp)
        · exact hqs _ (by simp)
        · exact hqs _ (by simp)
        · exact hqs _ (by simp)
        · exact hTs
        · trivial
      · simp only [List.map_cons, List.map_nil, List.cons.injEq] at hqv ⊢
        refine ⟨hqv.1, hqv.2.1, hqv.2.2.1, hqv.2.2.2.1, hTv, ?_, trivial⟩
        simp [Expr.val, frame, List.getD_append_right]
    · simp only [List.map, Expr.cost, List.sum_cons, List.sum_nil]; omega

theorem ipTab_ends {lim : Limits} {P : Program} {d : ℕ} (hp : P[4]? = some ipExtBody)
    (L : List ℤ) {eT : Expr} {T : ℕ} (z0 : ℤ) {μ : ℕ → ℤ}
    (heT : ∀ (z : ℤ) (μ' : ℕ → ℤ), eT.Safe lim ⟨frame (L ++ [z]), μ'⟩ ∧
      eT.val ⟨frame (L ++ [z]), μ'⟩ = T ∧ eT.cost ≤ 20)
    (ds : List (Expr × Expr × Expr × Expr)) (vs : List (ℕ × ℕ × ℕ × ℕ))
    (h2 : List.Forall₂ (IpChainVals lim L) ds vs) (hb : ∀ q ∈ vs, 1 ≤ q.1)
    (hW : ((ipTabW vs : ℕ) : ℤ) ≤ lim.word) (hsp : T + ipExtSz vs 1 ≤ lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hd : d < lim.depth) :
    Ends lim P d (ipTab L.length eT ds) ⟨frame (L ++ [z0]), μ⟩ (ipTabTime vs)
      fun σ' => ∃ μ', σ' = ⟨frame (L ++ [(ipExtSz vs 1 : ℤ)]), μ'⟩ ∧
        (∀ i < ipExtSz vs 1, μ' (T + i) = ipExtF vs (fun _ => 0) 1 i) ∧
        SameOutside μ μ' T (ipExtSz vs 1) := by
  have hge := ipExtSz_ge vs 1 hb
  obtain ⟨hTs, hTv, hTc⟩ := heT z0 μ
  unfold ipTab ipTabTime
  refine Ends.storeThen ?_ ⟨hTs, by simp [Expr.Safe]; omega, ?_⟩ (by simp only [Expr.cost]; omega)
  · simp only [hTv, Int.toNat_natCast]
    refine Ends.setToThen 1 ?_ (by light_side) (by simp only [Expr.cost]; omega)
    rw [ip_setLocal_last]
    refine Ends.mono (ipExtCalls_ends hp L heT hsw hd ds vs (fun _ => 0) 1 0 _ h2 hb le_rfl
      (fun i hi => by simp at hi; subst hi; simp [Expr.val]) (fun _ _ => le_rfl)
      (by simpa using hW) hsp) (by simp only [Expr.cost]; omega) ?_
    rintro σ' ⟨μ2, rfl, hF2, hso2⟩
    refine ⟨μ2, rfl, hF2, fun a ha => ?_⟩
    rw [hso2 a ha]
    unfold Outside at ha
    rw [Function.update_of_ne (by omega)]
  · simp only [Limits.Addr, hTv]; constructor <;> omega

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
# IP-N: block indices (encode/decode) and the block tensor on encoded indices
-/

namespace APSPResearch
namespace Modular

open Finset

/-- The block tensor with `Φ` given as a function. -/
def ipnBlk (d : ShareDims) (φ : ℕ → ℤ) (x y z : ℕ) : ℤ :=
  if x / d.ABU / d.ACU / d.AC = y / d.ABU % d.AB ∧
      x / d.ABU / d.ACU % d.AC = z / d.CU / d.ACU % d.AC ∧
      y / d.ABU / d.AB = z / d.CU / d.ACU / d.AC ∧
      x / d.ABU % d.ACU = z / d.CU % d.ACU ∧ x % d.ABU = y % d.ABU then
    φ ((x / d.ABU % d.ACU * d.ABU + x % d.ABU) * d.CU + z % d.CU)
  else 0

theorem ipBlockT_eq_nBlk (d : ShareDims) (Φ : List ℤ) :
    ipBlockT d Φ = ipnBlk d (fun i => Φ.getD i 0) := rfl

/-- Encoded block indices. -/
def ipXb (d : ShareDims) (ab ac acu abu : ℕ) : ℕ := ((ab * d.AC + ac) * d.ACU + acu) * d.ABU + abu
def ipYb (d : ShareDims) (bc ab abu : ℕ) : ℕ := (bc * d.AB + ab) * d.ABU + abu
def ipZb (d : ShareDims) (bc ac acu cu : ℕ) : ℕ := ((bc * d.AC + ac) * d.ACU + acu) * d.CU + cu

theorem ip_pdiv {a b Q : ℕ} (hb : b < Q) : (a * Q + b) / Q = a := by
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hb, zero_add]

theorem ip_pmod {a b Q : ℕ} (hb : b < Q) : (a * Q + b) % Q = b := by
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb]

theorem ip_plt {a b A Q : ℕ} (ha : a < A) (hb : b < Q) : a * Q + b < A * Q :=
  calc a * Q + b < a * Q + Q := by omega
    _ = (a + 1) * Q := by ring
    _ ≤ A * Q := Nat.mul_le_mul_right _ ha

section
variable (d : ShareDims)

theorem ipXb_lt {ab ac acu abu : ℕ} (h1 : ab < d.AB) (h2 : ac < d.AC) (h3 : acu < d.ACU)
    (h4 : abu < d.ABU) : ipXb d ab ac acu abu < ipXs d := by
  unfold ipXb ipXs
  exact ip_plt (ip_plt (ip_plt h1 h2) h3) h4

theorem ipYb_lt {bc ab abu : ℕ} (h1 : bc < d.BC) (h2 : ab < d.AB) (h3 : abu < d.ABU) :
    ipYb d bc ab abu < ipYs d := by
  unfold ipYb ipYs
  exact ip_plt (ip_plt h1 h2) h3

theorem ipZb_lt {bc ac acu cu : ℕ} (h1 : bc < d.BC) (h2 : ac < d.AC) (h3 : acu < d.ACU)
    (h4 : cu < d.CU) : ipZb d bc ac acu cu < ipZs d := by
  unfold ipZb ipZs
  exact ip_plt (ip_plt (ip_plt h1 h2) h3) h4

/-- Decoding the encoded indices. -/
theorem ipXb_dec {ab ac acu abu : ℕ} (h2 : ac < d.AC) (h3 : acu < d.ACU) (h4 : abu < d.ABU) :
    ipXb d ab ac acu abu / d.ABU / d.ACU / d.AC = ab ∧
    ipXb d ab ac acu abu / d.ABU / d.ACU % d.AC = ac ∧
    ipXb d ab ac acu abu / d.ABU % d.ACU = acu ∧ ipXb d ab ac acu abu % d.ABU = abu := by
  unfold ipXb
  simp only [ip_pdiv h4, ip_pmod h4, ip_pdiv h3, ip_pmod h3, ip_pdiv h2, ip_pmod h2, and_self]

theorem ipYb_dec {bc ab abu : ℕ} (h2 : ab < d.AB) (h3 : abu < d.ABU) :
    ipYb d bc ab abu / d.ABU / d.AB = bc ∧ ipYb d bc ab abu / d.ABU % d.AB = ab ∧
    ipYb d bc ab abu % d.ABU = abu := by
  unfold ipYb
  simp only [ip_pdiv h3, ip_pmod h3, ip_pdiv h2, ip_pmod h2, and_self]

theorem ipZb_dec {bc ac acu cu : ℕ} (h2 : ac < d.AC) (h3 : acu < d.ACU) (h4 : cu < d.CU) :
    ipZb d bc ac acu cu / d.CU / d.ACU / d.AC = bc ∧
    ipZb d bc ac acu cu / d.CU / d.ACU % d.AC = ac ∧
    ipZb d bc ac acu cu / d.CU % d.ACU = acu ∧ ipZb d bc ac acu cu % d.CU = cu := by
  unfold ipZb
  simp only [ip_pdiv h4, ip_pmod h4, ip_pdiv h3, ip_pmod h3, ip_pdiv h2, ip_pmod h2, and_self]

/-- Every index is an encoded one. -/
theorem ipXb_enc (x : ℕ) :
    x = ipXb d (x / d.ABU / d.ACU / d.AC) (x / d.ABU / d.ACU % d.AC) (x / d.ABU % d.ACU)
      (x % d.ABU) := by
  unfold ipXb
  rw [Nat.div_add_mod' (x / d.ABU / d.ACU) d.AC, Nat.div_add_mod' (x / d.ABU) d.ACU,
    Nat.div_add_mod' x d.ABU]

theorem ipYb_enc (y : ℕ) : y = ipYb d (y / d.ABU / d.AB) (y / d.ABU % d.AB) (y % d.ABU) := by
  unfold ipYb
  rw [Nat.div_add_mod' (y / d.ABU) d.AB, Nat.div_add_mod' y d.ABU]

theorem ipZb_enc (z : ℕ) :
    z = ipZb d (z / d.CU / d.ACU / d.AC) (z / d.CU / d.ACU % d.AC) (z / d.CU % d.ACU)
      (z % d.CU) := by
  unfold ipZb
  rw [Nat.div_add_mod' (z / d.CU / d.ACU) d.AC, Nat.div_add_mod' (z / d.CU) d.ACU,
    Nat.div_add_mod' z d.CU]

theorem ipXs_comp {x : ℕ} (hx : x < ipXs d) : x / d.ABU / d.ACU / d.AC < d.AB := by
  unfold ipXs at hx
  apply Nat.div_lt_of_lt_mul; apply Nat.div_lt_of_lt_mul; apply Nat.div_lt_of_lt_mul
  calc x < d.AB * d.AC * d.ACU * d.ABU := hx
    _ = d.ABU * (d.ACU * (d.AC * d.AB)) := by ring

theorem ipYs_comp {y : ℕ} (hy : y < ipYs d) : y / d.ABU / d.AB < d.BC := by
  unfold ipYs at hy
  apply Nat.div_lt_of_lt_mul; apply Nat.div_lt_of_lt_mul
  calc y < d.BC * d.AB * d.ABU := hy
    _ = d.ABU * (d.AB * d.BC) := by ring


/-- **The block tensor on encoded indices.** -/
theorem ipnBlk_enc (φ : ℕ → ℤ) {ab ac acu abu bc' ab' abu' bc ac' acu' cu : ℕ}
    (hac : ac < d.AC) (hacu : acu < d.ACU) (habu : abu < d.ABU) (hab' : ab' < d.AB)
    (habu' : abu' < d.ABU) (hac' : ac' < d.AC) (hacu' : acu' < d.ACU) (hcu : cu < d.CU) :
    ipnBlk d φ (ipXb d ab ac acu abu) (ipYb d bc' ab' abu') (ipZb d bc ac' acu' cu) =
      if ab = ab' ∧ ac = ac' ∧ bc' = bc ∧ acu = acu' ∧ abu = abu' then
        φ ((acu * d.ABU + abu) * d.CU + cu) else 0 := by
  obtain ⟨x1, x2, x3, x4⟩ := ipXb_dec d (ab := ab) hac hacu habu
  obtain ⟨y1, y2, y3⟩ := ipYb_dec d (bc := bc') hab' habu'
  obtain ⟨z1, z2, z3, z4⟩ := ipZb_dec d (bc := bc) hac' hacu' hcu
  unfold ipnBlk
  rw [x1, x2, x3, x4, y1, y2, y3, z1, z2, z3, z4]

end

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
# IP-N: the trivial formula `G` of one block and its runtime tables

`G` has rank `R = Xs·Ys`; `U(r,x) = [x = r / Ys]`, `V(r,y) = [y = r % Ys]`,
`W(z,r) = ipnBlk d φ (r / Ys) (r % Ys) z`.  The tables are a zero fill followed by a poke at the
address tables `AU`, `AV`, `AW` (values `1`, `1`, `φ (PW i)`).
-/

namespace APSPResearch
namespace Modular

open Finset Light

/-! ## Chains of one-digit extensions -/


/-- The value of a chain of one-digit extensions (beyond the initial table). -/
def ipX1 : List (ℕ × ℕ × ℕ × ℕ) → ℕ → ℕ → ℕ
  | [], _, _ => 0
  | (b, _, c, _) :: vs, s, i => i / s % b * c + ipX1 vs (s * b) i

theorem ip_digit_lo (B r i x : ℕ) (hi : i < r) : x % B ^ r / B ^ i % B = x / B ^ i % B := by
  rw [show B ^ r = B ^ i * B ^ (r - i) by rw [← pow_add]; congr 1; omega,
    Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ (dvd_pow_self B (by omega))]

theorem ipn_spread_mod (b m c n x : ℕ) : ppSpread b m c n (x % b ^ n) = ppSpread b m c n x := by
  unfold ppSpread
  exact Finset.sum_congr rfl fun l hl => by rw [ip_digit_lo _ _ _ _ (Finset.mem_range.1 hl)]

/-- The value of a chain of extensions beyond the initial table. -/
def ipXn : List (ℕ × ℕ × ℕ × ℕ) → ℕ → ℕ → ℕ
  | [], _, _ => 0
  | (b, m, c, n) :: vs, s, i => ppSpread b m c n (i / s % b ^ n) + ipXn vs (s * b ^ n) i

theorem ipExtF_eq : ∀ (vs : List (ℕ × ℕ × ℕ × ℕ)) (f : ℕ → ℕ) (s i : ℕ),
    (∀ j, f j = f (j % s)) → ipExtF vs f s i = f (i % s) + ipXn vs s i
  | [], f, s, i, hf => by simp [ipExtF, ipXn, ← hf]
  | (b, m, c, n) :: vs, f, s, i, hf => by
    simp only [ipExtF, ipXn]
    rw [ipExtF_eq vs _ (s * b ^ n) i fun j => by
      simp only [ipExtS, Nat.mod_mul_right_mod, Nat.mod_mul_right_div_self, ipn_spread_mod]]
    simp only [ipExtS, Nat.mod_mul_right_mod, Nat.mod_mul_right_div_self]
    ring

theorem ipXn_one : ∀ (vs : List (ℕ × ℕ × ℕ × ℕ)) (s i : ℕ),
    (∀ q ∈ vs, q.2.2.2 = 1) → ipXn vs s i = ipX1 vs s i
  | [], s, i, _ => rfl
  | (b, m, c, n) :: vs, s, i, h => by
    have hn : n = 1 := h (b, m, c, n) (by simp)
    subst hn
    simp only [ipXn, ipX1, pow_one]
    rw [ipXn_one vs _ i fun q hq => h q (by simp [hq])]
    simp [ppSpread, Nat.mod_mod]

theorem ipExtF_one (vs : List (ℕ × ℕ × ℕ × ℕ)) (i : ℕ) (h : ∀ q ∈ vs, q.2.2.2 = 1) :
    ipExtF vs (fun _ => 0) 1 i = ipX1 vs 1 i := by
  rw [ipExtF_eq _ _ _ _ fun _ => rfl, ipXn_one _ _ _ h, zero_add]


/-! ## The formula -/

section
variable (d : ShareDims)

def ipGU : PpMat := ppMatOf (ipXs d * ipYs d) (ipXs d) fun r x => if x = r / ipYs d then 1 else 0
def ipGV : PpMat := ppMatOf (ipXs d * ipYs d) (ipYs d) fun r y => if y = r % ipYs d then 1 else 0
def ipGW (φ : ℕ → ℤ) : PpMat :=
  ppMatOf (ipZs d) (ipXs d * ipYs d) fun z r => ipnBlk d φ (r / ipYs d) (r % ipYs d) z

/-- **The trivial formula** (scale 1). -/
def ipGF (φ : ℕ → ℤ) : PpFormula := ⟨ipGU d, ipGV d, ipGW d φ, 1, ipnBlk d φ⟩

theorem ipGF_ok (φ : ℕ → ℤ) : (ipGF d φ).Ok := by
  refine ⟨rfl, rfl, fun x hx y hy z hz => ?_⟩
  change x < ipXs d at hx
  change y < ipYs d at hy
  change z < ipZs d at hz
  change ∑ t ∈ range (ipXs d * ipYs d), (ipGW d φ).get z t * (ipGU d).get t x * (ipGV d).get t y =
    1 * ipnBlk d φ x y z
  have hY : 0 < ipYs d := by omega
  have hlt : x * ipYs d + y < ipXs d * ipYs d := ip_plt hx hy
  rw [sum_eq_single_of_mem (x * ipYs d + y) (mem_range.2 hlt)]
  · simp only [ipGW, ipGU, ipGV, ppMatOf_get, ip_pdiv hy, ip_pmod hy]
    simp [hz, hlt, hx, hy]
  · intro t ht hne
    simp only [ipGU, ipGV, ppMatOf_get]
    have ht := mem_range.1 ht
    by_cases h1 : x = t / ipYs d
    · by_cases h2 : y = t % ipYs d
      · exfalso; apply hne; rw [h1, h2, Nat.div_add_mod']
      · simp [h2]
    · simp [h1]

end

/-! ## The address tables -/

def ipVsAU (d : ShareDims) : List (ℕ × ℕ × ℕ × ℕ) :=
  [(ipYs d, 1, ipXs d, 1), (ipXs d, 1, ipYs d * ipXs d + 1, 1)]
def ipVsAV (d : ShareDims) : List (ℕ × ℕ × ℕ × ℕ) :=
  [(ipYs d, 1, ipYs d + 1, 1), (ipXs d, 1, ipYs d * ipYs d, 1)]
def ipVsAW (d : ShareDims) : List (ℕ × ℕ × ℕ × ℕ) :=
  [(d.CU, 1, ipXs d * ipYs d, 1), (d.ABU, 1, ipYs d + 1, 1),
   (d.ACU, 1, d.CU * (ipXs d * ipYs d) + d.ABU * ipYs d, 1),
   (d.AC, 1, d.ACU * d.CU * (ipXs d * ipYs d) + d.ACU * d.ABU * ipYs d, 1),
   (d.AB, 1, d.AC * d.ACU * d.ABU * ipYs d + d.ABU, 1),
   (d.BC, 1, d.AC * d.ACU * d.CU * (ipXs d * ipYs d) + d.AB * d.ABU, 1)]
def ipVsPW (d : ShareDims) : List (ℕ × ℕ × ℕ × ℕ) :=
  [(d.CU, 1, 1, 1), (d.ABU, 1, d.CU, 1), (d.ACU, 1, d.ABU * d.CU, 1), (d.AC, 1, 0, 1),
   (d.AB, 1, 0, 1), (d.BC, 1, 0, 1)]

/-- All six dimensions are positive. -/
def IpnPos (d : ShareDims) : Prop :=
  1 ≤ d.BC ∧ 1 ≤ d.AB ∧ 1 ≤ d.AC ∧ 1 ≤ d.ACU ∧ 1 ≤ d.ABU ∧ 1 ≤ d.CU

/-- The number of six-tuples. -/
def ipN6 (d : ShareDims) : ℕ := d.BC * d.AB * d.AC * d.ACU * d.ABU * d.CU

/-- The six-tuple index (`cu` least significant). -/
def ip6 (d : ShareDims) (bc ab ac acu abu cu : ℕ) : ℕ :=
  ((((bc * d.AB + ab) * d.AC + ac) * d.ACU + acu) * d.ABU + abu) * d.CU + cu

section
variable {d : ShareDims} (hd : IpnPos d)
include hd

theorem ipXs_pos : 1 ≤ ipXs d := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hd
  unfold ipXs; exact Nat.one_le_iff_ne_zero.2 (by positivity)
theorem ipYs_pos : 1 ≤ ipYs d := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hd
  unfold ipYs; exact Nat.one_le_iff_ne_zero.2 (by positivity)
theorem ipZs_pos : 1 ≤ ipZs d := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hd
  unfold ipZs; exact Nat.one_le_iff_ne_zero.2 (by positivity)

theorem ipAU_val (i : ℕ) (hi : i < ipXs d * ipYs d) :
    ipExtF (ipVsAU d) (fun _ => 0) 1 i = i * ipXs d + i / ipYs d := by
  have hX := ipXs_pos hd; have hY := ipYs_pos hd
  rw [ipExtF_one _ i (by simp [ipVsAU])]
  simp only [ipVsAU, ipX1, Nat.div_one, one_mul, zero_add]
  have h1 : i / ipYs d < ipXs d := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hi)
  rw [Nat.mod_eq_of_lt h1]
  have := Nat.div_add_mod i (ipYs d)
  nlinarith

theorem ipAV_val (i : ℕ) (hi : i < ipXs d * ipYs d) :
    ipExtF (ipVsAV d) (fun _ => 0) 1 i = i * ipYs d + i % ipYs d := by
  have hX := ipXs_pos hd; have hY := ipYs_pos hd
  rw [ipExtF_one _ i (by simp [ipVsAV])]
  simp only [ipVsAV, ipX1, Nat.div_one, one_mul, zero_add]
  have h1 : i / ipYs d < ipXs d := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hi)
  rw [Nat.mod_eq_of_lt h1]
  have := Nat.div_add_mod i (ipYs d)
  nlinarith

theorem ip6_lt {bc ab ac acu abu cu : ℕ} (h1 : bc < d.BC) (h2 : ab < d.AB) (h3 : ac < d.AC)
    (h4 : acu < d.ACU) (h5 : abu < d.ABU) (h6 : cu < d.CU) :
    ip6 d bc ab ac acu abu cu < ipN6 d := by
  unfold ip6 ipN6
  exact ip_plt (ip_plt (ip_plt (ip_plt (ip_plt h1 h2) h3) h4) h5) h6

/-- The six components of a tuple index. -/
theorem ip6_dec {bc ab ac acu abu cu : ℕ} (h1 : bc < d.BC) (h2 : ab < d.AB) (h3 : ac < d.AC)
    (h4 : acu < d.ACU) (h5 : abu < d.ABU) (h6 : cu < d.CU) :
    ip6 d bc ab ac acu abu cu % d.CU = cu ∧
    ip6 d bc ab ac acu abu cu / d.CU % d.ABU = abu ∧
    ip6 d bc ab ac acu abu cu / (d.CU * d.ABU) % d.ACU = acu ∧
    ip6 d bc ab ac acu abu cu / (d.CU * d.ABU * d.ACU) % d.AC = ac ∧
    ip6 d bc ab ac acu abu cu / (d.CU * d.ABU * d.ACU * d.AC) % d.AB = ab ∧
    ip6 d bc ab ac acu abu cu / (d.CU * d.ABU * d.ACU * d.AC * d.AB) % d.BC = bc := by
  simp only [← Nat.div_div_eq_div_mul]
  unfold ip6
  simp only [ip_pdiv h6, ip_pmod h6, ip_pdiv h5, ip_pmod h5, ip_pdiv h4, ip_pmod h4, ip_pdiv h3,
    ip_pmod h3, ip_pdiv h2, ip_pmod h2, Nat.mod_eq_of_lt h1, and_self]

theorem ip6_enc (i : ℕ) (hi : i < ipN6 d) :
    ∃ bc ab ac acu abu cu, bc < d.BC ∧ ab < d.AB ∧ ac < d.AC ∧ acu < d.ACU ∧ abu < d.ABU ∧
      cu < d.CU ∧ i = ip6 d bc ab ac acu abu cu := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hd
  unfold ipN6 at hi
  refine ⟨i / d.CU / d.ABU / d.ACU / d.AC / d.AB, i / d.CU / d.ABU / d.ACU / d.AC % d.AB,
    i / d.CU / d.ABU / d.ACU % d.AC, i / d.CU / d.ABU % d.ACU, i / d.CU % d.ABU, i % d.CU,
    ?_, Nat.mod_lt _ (by omega), Nat.mod_lt _ (by omega), Nat.mod_lt _ (by omega),
    Nat.mod_lt _ (by omega), Nat.mod_lt _ (by omega), ?_⟩
  · apply Nat.div_lt_of_lt_mul; apply Nat.div_lt_of_lt_mul; apply Nat.div_lt_of_lt_mul
    apply Nat.div_lt_of_lt_mul; apply Nat.div_lt_of_lt_mul
    calc i < d.BC * d.AB * d.AC * d.ACU * d.ABU * d.CU := hi
      _ = _ := by ring
  · unfold ip6
    rw [Nat.div_add_mod' (i / d.CU / d.ABU / d.ACU / d.AC) d.AB,
      Nat.div_add_mod' (i / d.CU / d.ABU / d.ACU) d.AC, Nat.div_add_mod' (i / d.CU / d.ABU) d.ACU,
      Nat.div_add_mod' (i / d.CU) d.ABU, Nat.div_add_mod' i d.CU]

theorem ipPW_val {bc ab ac acu abu cu : ℕ} (h1 : bc < d.BC) (h2 : ab < d.AB) (h3 : ac < d.AC)
    (h4 : acu < d.ACU) (h5 : abu < d.ABU) (h6 : cu < d.CU) :
    ipExtF (ipVsPW d) (fun _ => 0) 1 (ip6 d bc ab ac acu abu cu) = (acu * d.ABU + abu) * d.CU + cu := by
  obtain ⟨p1, p2, p3, p4, p5, p6⟩ := hd
  rw [ipExtF_one _ _ (by simp [ipVsPW])]
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := ip6_dec ⟨p1, p2, p3, p4, p5, p6⟩ h1 h2 h3 h4 h5 h6
  simp only [ipVsPW, ipX1, Nat.div_one, one_mul, zero_add, e1, e2, e3, e4, e5, e6]
  ring

theorem ipAW_val {bc ab ac acu abu cu : ℕ} (h1 : bc < d.BC) (h2 : ab < d.AB) (h3 : ac < d.AC)
    (h4 : acu < d.ACU) (h5 : abu < d.ABU) (h6 : cu < d.CU) :
    ipExtF (ipVsAW d) (fun _ => 0) 1 (ip6 d bc ab ac acu abu cu) =
      ipZb d bc ac acu cu * (ipXs d * ipYs d) + (ipXb d ab ac acu abu * ipYs d + ipYb d bc ab abu) := by
  obtain ⟨p1, p2, p3, p4, p5, p6⟩ := hd
  rw [ipExtF_one _ _ (by simp [ipVsAW])]
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := ip6_dec ⟨p1, p2, p3, p4, p5, p6⟩ h1 h2 h3 h4 h5 h6
  simp only [ipVsAW, ipX1, Nat.div_one, one_mul, zero_add, e1, e2, e3, e4, e5, e6]
  unfold ipZb ipXb ipYb ipYs
  ring

end

/-! ## Zero fill, then poke: the table is a given list -/

theorem ip_pokeSeg {μ1 μ2 : ℕ → ℤ} {dst size n : ℕ} {gA : ℕ → ℕ} {val : ℕ → ℤ} {Ml : List ℤ}
    (hlen : Ml.length = size) (hz : ∀ i < size, μ1 (dst + i) = 0)
    (hin : ∀ i < n, μ2 (dst + gA i) = val i)
    (hout : ∀ y, (∀ i < n, gA i ≠ y) → μ2 (dst + y) = μ1 (dst + y))
    (hM1 : ∀ i < n, Ml.getD (gA i) 0 = val i)
    (hM2 : ∀ y < size, Ml.getD y 0 ≠ 0 → ∃ i < n, gA i = y) : Seg μ2 dst Ml := by
  intro y hy
  rw [← List.getD_eq_getElem _ 0 hy]
  by_cases h : ∃ i < n, gA i = y
  · obtain ⟨i, hi, rfl⟩ := h
    rw [hin i hi, hM1 i hi]
  · rw [hout y fun i hi h' => h ⟨i, hi, h'⟩, hz y (by omega)]
    by_contra hne
    exact h (hM2 y (by omega) (Ne.symm hne))

theorem ppMatOf_getD (R X : ℕ) (f : ℕ → ℕ → ℤ) {y : ℕ} (hy : y < R * X) :
    (ppMatOf R X f).M.getD y 0 = f (y / X) (y % X) := by
  simp [ppMatOf, List.getD_eq_getElem?_getD, List.getElem?_range hy]

theorem ppMatOf_len' (R X : ℕ) (f : ℕ → ℕ → ℤ) : (ppMatOf R X f).M.length = R * X := by
  simp [ppMatOf]

section
variable {d : ShareDims} (hd : IpnPos d)
include hd

/-- The `U` table from its poke. -/
theorem ipGU_seg {μ1 μ2 : ℕ → ℤ} {dst : ℕ}
    (hz : ∀ i < ipXs d * ipYs d * ipXs d, μ1 (dst + i) = 0)
    (hin : ∀ i < ipXs d * ipYs d, μ2 (dst + ipExtF (ipVsAU d) (fun _ => 0) 1 i) = 1)
    (hout : ∀ y, (∀ i < ipXs d * ipYs d, ipExtF (ipVsAU d) (fun _ => 0) 1 i ≠ y) →
      μ2 (dst + y) = μ1 (dst + y)) :
    Seg μ2 dst (ipGU d).M := by
  have hX := ipXs_pos hd; have hY := ipYs_pos hd
  refine ip_pokeSeg (ppMatOf_len' _ _ _) hz hin hout (fun i hi => ?_) (fun y hy hne => ?_)
  · rw [ipAU_val hd i hi]
    have h1 : i / ipYs d < ipXs d := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hi)
    rw [ipGU, ppMatOf_getD _ _ _ (ip_plt hi h1), ip_pdiv h1, ip_pmod h1, if_pos rfl]
  · rw [ipGU, ppMatOf_getD _ _ _ hy] at hne
    have h0 : y % ipXs d = y / ipXs d / ipYs d := by by_contra h; exact hne (if_neg h)
    have hi : y / ipXs d < ipXs d * ipYs d := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hy)
    refine ⟨y / ipXs d, hi, ?_⟩
    rw [ipAU_val hd _ hi, ← h0, Nat.div_add_mod']

theorem ipGV_seg {μ1 μ2 : ℕ → ℤ} {dst : ℕ}
    (hz : ∀ i < ipXs d * ipYs d * ipYs d, μ1 (dst + i) = 0)
    (hin : ∀ i < ipXs d * ipYs d, μ2 (dst + ipExtF (ipVsAV d) (fun _ => 0) 1 i) = 1)
    (hout : ∀ y, (∀ i < ipXs d * ipYs d, ipExtF (ipVsAV d) (fun _ => 0) 1 i ≠ y) →
      μ2 (dst + y) = μ1 (dst + y)) :
    Seg μ2 dst (ipGV d).M := by
  have hX := ipXs_pos hd; have hY := ipYs_pos hd
  refine ip_pokeSeg (ppMatOf_len' _ _ _) hz hin hout (fun i hi => ?_) (fun y hy hne => ?_)
  · rw [ipAV_val hd i hi]
    have h1 : i % ipYs d < ipYs d := Nat.mod_lt _ (by omega)
    rw [ipGV, ppMatOf_getD _ _ _ (ip_plt hi h1), ip_pdiv h1, ip_pmod h1, if_pos rfl]
  · rw [ipGV, ppMatOf_getD _ _ _ hy] at hne
    have h0 : y % ipYs d = y / ipYs d % ipYs d := by by_contra h; exact hne (if_neg h)
    have hi : y / ipYs d < ipXs d * ipYs d := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hy)
    refine ⟨y / ipYs d, hi, ?_⟩
    rw [ipAV_val hd _ hi, ← h0, Nat.div_add_mod']

/-- Injectivity of `AU`, `AV` (from the decodings). -/
theorem ipAU_inj (i i' : ℕ) (hi : i < ipXs d * ipYs d) (hi' : i' < ipXs d * ipYs d)
    (h : ipExtF (ipVsAU d) (fun _ => 0) 1 i = ipExtF (ipVsAU d) (fun _ => 0) 1 i') : i = i' := by
  have hY := ipYs_pos hd
  rw [ipAU_val hd i hi, ipAU_val hd i' hi'] at h
  have h1 : i / ipYs d < ipXs d := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hi)
  have h1' : i' / ipYs d < ipXs d := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hi')
  have := congrArg (· / ipXs d) h
  simp only [ip_pdiv h1, ip_pdiv h1'] at this
  exact this

theorem ipAV_inj (i i' : ℕ) (hi : i < ipXs d * ipYs d) (hi' : i' < ipXs d * ipYs d)
    (h : ipExtF (ipVsAV d) (fun _ => 0) 1 i = ipExtF (ipVsAV d) (fun _ => 0) 1 i') : i = i' := by
  have hY := ipYs_pos hd
  rw [ipAV_val hd i hi, ipAV_val hd i' hi'] at h
  have := congrArg (· / ipYs d) h
  simp only [ip_pdiv (Nat.mod_lt i (by omega : 0 < ipYs d)),
    ip_pdiv (Nat.mod_lt i' (by omega : 0 < ipYs d))] at this
  exact this

theorem ipAU_lt (i : ℕ) (hi : i < ipXs d * ipYs d) :
    ipExtF (ipVsAU d) (fun _ => 0) 1 i < ipXs d * ipYs d * ipXs d := by
  rw [ipAU_val hd i hi]
  exact ip_plt hi (Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hi))

theorem ipAV_lt (i : ℕ) (hi : i < ipXs d * ipYs d) :
    ipExtF (ipVsAV d) (fun _ => 0) 1 i < ipXs d * ipYs d * ipYs d := by
  have hY := ipYs_pos hd
  rw [ipAV_val hd i hi]
  exact ip_plt hi (Nat.mod_lt _ (by omega))

/-- `AW` on tuples, decoded. -/
theorem ipAW_dec {bc ab ac acu abu cu : ℕ} (h1 : bc < d.BC) (h2 : ab < d.AB) (h3 : ac < d.AC)
    (h4 : acu < d.ACU) (h5 : abu < d.ABU) (h6 : cu < d.CU) :
    ipExtF (ipVsAW d) (fun _ => 0) 1 (ip6 d bc ab ac acu abu cu) / (ipXs d * ipYs d) =
      ipZb d bc ac acu cu ∧
    ipExtF (ipVsAW d) (fun _ => 0) 1 (ip6 d bc ab ac acu abu cu) % (ipXs d * ipYs d) / ipYs d =
      ipXb d ab ac acu abu ∧
    ipExtF (ipVsAW d) (fun _ => 0) 1 (ip6 d bc ab ac acu abu cu) % (ipXs d * ipYs d) % ipYs d =
      ipYb d bc ab abu ∧
    ipExtF (ipVsAW d) (fun _ => 0) 1 (ip6 d bc ab ac acu abu cu) < ipZs d * (ipXs d * ipYs d) := by
  have hx := ipXb_lt d h2 h3 h4 h5
  have hy := ipYb_lt d h1 h2 h5
  have hz := ipZb_lt d h1 h3 h4 h6
  have hr : ipXb d ab ac acu abu * ipYs d + ipYb d bc ab abu < ipXs d * ipYs d := ip_plt hx hy
  rw [ipAW_val hd h1 h2 h3 h4 h5 h6, ip_pdiv hr, ip_pmod hr, ip_pdiv hy, ip_pmod hy]
  exact ⟨rfl, rfl, rfl, ip_plt hz hr⟩

theorem ipAW_inj (i i' : ℕ) (hi : i < ipN6 d) (hi' : i' < ipN6 d)
    (h : ipExtF (ipVsAW d) (fun _ => 0) 1 i = ipExtF (ipVsAW d) (fun _ => 0) 1 i') : i = i' := by
  obtain ⟨bc, ab, ac, acu, abu, cu, h1, h2, h3, h4, h5, h6, rfl⟩ := ip6_enc hd i hi
  obtain ⟨bc', ab', ac', acu', abu', cu', h1', h2', h3', h4', h5', h6', rfl⟩ := ip6_enc hd i' hi'
  obtain ⟨a1, a2, a3, -⟩ := ipAW_dec hd h1 h2 h3 h4 h5 h6
  obtain ⟨b1, b2, b3, -⟩ := ipAW_dec hd h1' h2' h3' h4' h5' h6'
  rw [h] at a1 a2 a3
  rw [a1] at b1; rw [a2] at b2; rw [a3] at b3
  obtain ⟨x1, x2, x3, x4⟩ := ipXb_dec d (ab := ab) h3 h4 h5
  obtain ⟨y1, y2, y3⟩ := ipYb_dec d (bc := bc) h2 h5
  obtain ⟨z1, z2, z3, z4⟩ := ipZb_dec d (bc := bc) h3 h4 h6
  rw [b1] at z1 z2 z3 z4; rw [b2] at x1 x2 x3 x4; rw [b3] at y1 y2 y3
  obtain ⟨x1', x2', x3', x4'⟩ := ipXb_dec d (ab := ab') h3' h4' h5'
  obtain ⟨y1', -, -⟩ := ipYb_dec d (bc := bc') h2' h5'
  obtain ⟨-, -, -, z4'⟩ := ipZb_dec d (bc := bc') h3' h4' h6'
  rw [x1'] at x1; rw [x2'] at x2; rw [x3'] at x3; rw [x4'] at x4; rw [y1'] at y1; rw [z4'] at z4
  subst x1 x2 x3 x4 y1 z4
  rfl

/-- The `W` table from its poke. -/
theorem ipGW_seg {μ1 μ2 : ℕ → ℤ} {dst : ℕ} (φ : ℕ → ℤ)
    (hz : ∀ i < ipZs d * (ipXs d * ipYs d), μ1 (dst + i) = 0)
    (hin : ∀ i < ipN6 d, μ2 (dst + ipExtF (ipVsAW d) (fun _ => 0) 1 i) =
      φ (ipExtF (ipVsPW d) (fun _ => 0) 1 i))
    (hout : ∀ y, (∀ i < ipN6 d, ipExtF (ipVsAW d) (fun _ => 0) 1 i ≠ y) →
      μ2 (dst + y) = μ1 (dst + y)) :
    Seg μ2 dst (ipGW d φ).M := by
  have hX := ipXs_pos hd; have hY := ipYs_pos hd
  refine ip_pokeSeg (ppMatOf_len' _ _ _) hz hin hout (fun i hi => ?_) (fun y hy hne => ?_)
  · obtain ⟨bc, ab, ac, acu, abu, cu, h1, h2, h3, h4, h5, h6, rfl⟩ := ip6_enc hd i hi
    obtain ⟨a1, a2, a3, a4⟩ := ipAW_dec hd h1 h2 h3 h4 h5 h6
    rw [ipGW, ppMatOf_getD _ _ _ a4, a1, a2, a3, ipPW_val hd h1 h2 h3 h4 h5 h6,
      ipnBlk_enc d φ h3 h4 h5 h2 h5 h3 h4 h6, if_pos ⟨rfl, rfl, rfl, rfl, rfl⟩]
  · rw [ipGW, ppMatOf_getD _ _ _ hy] at hne
    set z := y / (ipXs d * ipYs d)
    set r := y % (ipXs d * ipYs d)
    have hz' : z < ipZs d := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hy)
    have hr : r < ipXs d * ipYs d := Nat.mod_lt _ (by positivity)
    have hx : r / ipYs d < ipXs d := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hr)
    have hyy : r % ipYs d < ipYs d := Nat.mod_lt _ (by omega)
    obtain ⟨p1, p2, p3, p4, p5, p6⟩ := hd
    -- the components
    set x := r / ipYs d
    set w := r % ipYs d
    have hc : x / d.ABU / d.ACU / d.AC = w / d.ABU % d.AB ∧
        x / d.ABU / d.ACU % d.AC = z / d.CU / d.ACU % d.AC ∧
        w / d.ABU / d.AB = z / d.CU / d.ACU / d.AC ∧
        x / d.ABU % d.ACU = z / d.CU % d.ACU ∧ x % d.ABU = w % d.ABU := by
      by_contra hc; apply hne; unfold ipnBlk; rw [if_neg hc]
    obtain ⟨c1, c2, c3, c4, c5⟩ := hc
    have hab := ipXs_comp d hx
    have hbc := ipYs_comp d hyy
    refine ⟨ip6 d (w / d.ABU / d.AB) (x / d.ABU / d.ACU / d.AC) (x / d.ABU / d.ACU % d.AC)
      (x / d.ABU % d.ACU) (x % d.ABU) (z % d.CU),
      ip6_lt ⟨p1, p2, p3, p4, p5, p6⟩ hbc hab (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega))
        (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)), ?_⟩
    rw [ipAW_val ⟨p1, p2, p3, p4, p5, p6⟩ hbc hab (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega))
      (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega))]
    have ez : ipZb d (w / d.ABU / d.AB) (x / d.ABU / d.ACU % d.AC) (x / d.ABU % d.ACU) (z % d.CU)
        = z := by rw [c2, c3, c4]; exact (ipZb_enc d z).symm
    have ex : ipXb d (x / d.ABU / d.ACU / d.AC) (x / d.ABU / d.ACU % d.AC) (x / d.ABU % d.ACU)
        (x % d.ABU) = x := (ipXb_enc d x).symm
    have ey : ipYb d (w / d.ABU / d.AB) (x / d.ABU / d.ACU / d.AC) (x % d.ABU) = w := by
      rw [c1, c5]; exact (ipYb_enc d w).symm
    rw [ez, ex, ey, Nat.div_add_mod', Nat.div_add_mod']

theorem ipAW_lt (i : ℕ) (hi : i < ipN6 d) :
    ipExtF (ipVsAW d) (fun _ => 0) 1 i < ipZs d * (ipXs d * ipYs d) := by
  obtain ⟨bc, ab, ac, acu, abu, cu, h1, h2, h3, h4, h5, h6, rfl⟩ := ip6_enc hd i hi
  exact (ipAW_dec hd h1 h2 h3 h4 h5 h6).2.2.2

theorem ipPW_lt (i : ℕ) (hi : i < ipN6 d) :
    ipExtF (ipVsPW d) (fun _ => 0) 1 i < d.ACU * d.ABU * d.CU := by
  obtain ⟨bc, ab, ac, acu, abu, cu, h1, h2, h3, h4, h5, h6, rfl⟩ := ip6_enc hd i hi
  rw [ipPW_val hd h1 h2 h3 h4 h5 h6]
  exact ip_plt (ip_plt h4 h5) h6

end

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
# IP-N: the core, phase 1 (Toom tables, `q`, `r`, `m`, sizes and powers)
-/

namespace APSPResearch
namespace Modular

open Light ThreeSumApsp

/-- The arguments of the core. -/
structure IpCA : Type where
  d : ShareDims
  t : ℕ
  L : ℕ
  Bd : ℕ
  f : ℕ
  a : ℕ
  b : ℕ
  c : ℕ
  s : ℕ
  RF : ℕ
  XF : ℕ
  YF : ℕ
  ZF : ℕ
  scF : ℕ
  szF : ℕ
  uF : ℕ
  vF : ℕ
  wF : ℕ
  fr : ℕ

namespace IpCA
variable (A : IpCA) (c : PpConv)

def nq : ℕ := A.t / A.s
def r : ℕ := A.t % A.s
def m : ℕ := Nat.clog c.b A.L
def RG : ℕ := ipXs A.d * ipYs A.d
def Mx : ℕ := max A.RG (ipZs A.d)

def L0 : List ℤ :=
  [(A.d.BC : ℤ), A.d.AB, A.d.AC, A.d.ACU, A.d.ABU, A.d.CU, A.t, A.L, A.Bd, A.f, A.a, A.b, A.c,
    A.s, A.RF, A.XF, A.YF, A.ZF, A.scF, A.szF, A.uF, A.vF, A.wF, A.fr]

/-- Locals 24–42. -/
def pw : List ℤ :=
  [(A.nq : ℤ), A.r, A.m c, ipXs A.d, ipYs A.d, ipZs A.d, A.RG, A.Mx,
    ((ipXs A.d ^ A.t : ℕ) : ℤ), ((ipYs A.d ^ A.t : ℕ) : ℤ), ((ipZs A.d ^ A.t : ℕ) : ℤ),
    ((c.b ^ A.m c : ℕ) : ℤ), (((2 * c.b - 1) ^ A.m c : ℕ) : ℤ),
    ((c.scale.toNat ^ A.m c : ℕ) : ℤ), ((A.RF ^ A.nq : ℕ) : ℤ), ((A.RG ^ A.r : ℕ) : ℤ),
    ((A.scF ^ A.nq : ℕ) : ℤ), ((A.szF ^ A.nq : ℕ) : ℤ), ((A.Mx ^ A.r : ℕ) : ℤ)]

/-- The word need of phase 1. -/
def W1 : ℕ :=
  (A.t + A.s + 1) + c.b * (A.L + 1) +
  (ipXs A.d ^ A.t + ipXs A.d + A.t + 1) + (ipYs A.d ^ A.t + ipYs A.d + A.t + 1) +
  (ipZs A.d ^ A.t + ipZs A.d + A.t + 1) + (c.b ^ A.m c + c.b + A.m c + 1) +
  ((2 * c.b - 1) ^ A.m c + (2 * c.b - 1) + A.m c + 1) +
  (c.scale.toNat ^ A.m c + c.scale.toNat + A.m c + 1) + (A.RF ^ A.nq + A.RF + A.nq + 1) +
  (A.RG ^ A.r + A.RG + A.r + 1) + (A.scF ^ A.nq + A.scF + A.nq + 1) +
  (A.szF ^ A.nq + A.szF + A.nq + 1) + (A.Mx ^ A.r + A.Mx + A.r + 1)

/-- The time of phase 1. -/
def T1 : ℕ :=
  9 * (ipToomWords c).length + ipQRTime A.t A.s + ppClogTime c.b A.L + 3 * ppPowTime A.t +
    3 * ppPowTime (A.m c) + 3 * ppPowTime A.nq + 2 * ppPowTime A.r + 400

end IpCA

section
variable {lim : Limits} {P : Program} {d : ℕ}

theorem ipn_qrThen {l : List ℤ} {x : ℕ} {et es : Expr} {rest : Stmt} {μ : ℕ → ℤ} {T : ℕ}
    {Q : State → Prop} {t s : ℕ} (hp : P[14]? = some ipQRBody) (hs : 1 ≤ s)
    (hw : ((t + s + 1 : ℕ) : ℤ) ≤ lim.word)
    (ha : (∀ a ∈ [et, es], a.Safe lim ⟨frame l, μ⟩) ∧
      [et, es].map (·.val ⟨frame l, μ⟩) = [(t : ℤ), (s : ℤ)])
    (hd : d < lim.depth) (hT : ([et, es].map Expr.cost).sum + 2 + ipQRTime t s ≤ T)
    (h : Ends lim P d rest ⟨frame (setLocal l x ((t / s : ℕ) : ℤ)), μ⟩
      (T - (([et, es].map Expr.cost).sum + 2 + ipQRTime t s)) Q) :
    Ends lim P d (.call 14 [et, es] x ;; rest) ⟨frame l, μ⟩ T Q :=
  Ends.callToThen (ipQR_meets (d := d + 1) hp hs hw)
    (fun r μ' ⟨hr, hμ⟩ => by subst hr; subst hμ; exact h) ha hd hT

theorem ipn_setLocal_len (l : List ℤ) (z : ℤ) : setLocal l l.length z = l ++ [z] := by
  have := pqt_setLocal_append l [] 0 z
  simpa using this

theorem ipn_maxThen {l : List ℤ} (hl : l.length = 31) {a b : ℕ} (ha : frame l 30 = a)
    (hb : frame l 29 = b) {rest : Stmt} {μ : ℕ → ℤ} {T : ℕ} {Q : State → Prop} (hT : 20 ≤ T)
    (h : Ends lim P d rest ⟨frame (l ++ [((max a b : ℕ) : ℤ)]), μ⟩ (T - 20) Q) :
    Ends lim P d (.set 31 (v 30) ;; .ite (v 31 <' v 29) (.set 31 (v 29)) .skip ;; rest)
      ⟨frame l, μ⟩ T Q := by
  have hfa : ∀ (z : ℤ), ∀ i < 31, frame (l ++ [z]) i = frame l i := fun z i hi => by
    simp only [frame]; rw [List.getD_append _ _ _ _ (by omega)]
  have e0 : ∀ z : ℤ, setLocal l 31 z = l ++ [z] := fun z => by rw [← hl]; exact ipn_setLocal_len l z
  refine Ends.setToThen (a : ℤ) ?_ ⟨trivial, ha⟩ (by simp only [Expr.cost]; omega)
  rw [e0]
  have h31 : frame (l ++ [(a : ℤ)]) 31 = a := by
    simp [frame, List.getD_append_right, hl]
  have h29 : frame (l ++ [(a : ℤ)]) 29 = b := by rw [hfa _ 29 (by omega), hb]
  refine Ends.iteThen (fun hlt => ?_) (fun hlt => ?_) (by simp [Cond.Safe, Expr.Safe])
    (by simp only [Cond.cost, Expr.cost]; omega)
  · simp only [Cond.Holds, Expr.val, h31, h29] at hlt
    have hm : max a b = b := max_eq_right (by exact_mod_cast hlt.le)
    refine Ends.setToThen (b : ℤ) ?_ ⟨trivial, h29⟩ (by simp only [Cond.cost, Expr.cost]; omega)
    have e : setLocal (l ++ [(a : ℤ)]) 31 (b : ℤ) = l ++ [(b : ℤ)] := by
      have := pqt_setLocal_append l [(a : ℤ)] 0 (b : ℤ)
      rw [hl] at this; simpa using this
    rw [e, ← hm]
    exact h.mono (by simp only [Cond.cost, Expr.cost]; omega) fun _ h => h
  · simp only [Cond.Holds, Expr.val, h31, h29, not_lt] at hlt
    have hm : max a b = a := max_eq_left (by exact_mod_cast hlt)
    refine Ends.skipThen ?_
    rw [← hm]
    exact h.mono (by simp only [Cond.cost, Expr.cost]; omega) fun _ h => h

end

theorem ipn_phase1 {lim : Limits} {P : Program} {d : ℕ} {μ : ℕ → ℤ} (A : IpCA) (c : PpConv)
    (hInst : P[16]? = some (selectorArenaInstallCoefficientsBody (ipToomWords c)))
    (hQR : P[14]? = some ipQRBody) (hClog : P[8]? = some ppClogBody)
    (hPow : P[9]? = some ppPowBody) (hpos : IpnPos A.d) (hs : 1 ≤ A.s) (hRF : 1 ≤ A.RF)
    (hscF : 1 ≤ A.scF) (hszF : 1 ≤ A.szF)
    (hW : ((A.W1 c : ℕ) : ℤ) ≤ lim.word) (hWords : ∀ z ∈ ipToomWords c, |z| ≤ lim.word)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hRoom : A.fr + 2 + (ipToomWords c).length ≤ lim.space)
    (hd : d < lim.depth) :
    Ends lim P d (ipCPow c) ⟨frame A.L0, μ⟩ (A.T1 c)
      fun σ' => ∃ μ', σ' = ⟨frame (A.L0 ++ A.pw c), μ'⟩ ∧
        Seg μ' (A.fr + 2) (ipToomWords c) ∧ SameOutside μ μ' (A.fr + 2) (ipToomWords c).length := by
  have hb := c.two_le
  have hcs : 1 ≤ c.scale.toNat := by have := c.scale_pos; omega
  obtain ⟨p1, p2, p3, p4, p5, p6⟩ := hpos
  have hX := ipXs_pos ⟨p1, p2, p3, p4, p5, p6⟩
  have hY := ipYs_pos ⟨p1, p2, p3, p4, p5, p6⟩
  have hZ := ipZs_pos ⟨p1, p2, p3, p4, p5, p6⟩
  have hRG : 1 ≤ A.RG := Nat.one_le_iff_ne_zero.2 (by unfold IpCA.RG; positivity)
  have hMx : 1 ≤ A.Mx := le_trans hRG (le_max_left _ _)
  have hle : ∀ y : ℕ, y ≤ A.W1 c → (y : ℤ) ≤ lim.word := fun y h => le_trans (Nat.cast_le.2 h) hW
  have hpw : ∀ {base e : ℕ}, base ^ e + base + e + 1 ≤ A.W1 c →
      ((base ^ e + base + e + 1 : ℕ) : ℤ) ≤ lim.word := fun h => hle _ h
  -- the sizes fit
  have kX : (ipXs A.d : ℤ) ≤ lim.word := hle _ (by unfold IpCA.W1; omega)
  have kY : (ipYs A.d : ℤ) ≤ lim.word := hle _ (by unfold IpCA.W1; omega)
  have kZ : (ipZs A.d : ℤ) ≤ lim.word := hle _ (by unfold IpCA.W1; omega)
  have kRG : (A.RG : ℤ) ≤ lim.word := hle _ (by unfold IpCA.W1; omega)
  have kMx : (A.Mx : ℤ) ≤ lim.word := hle _ (by unfold IpCA.W1; omega)
  have kt : (A.t : ℤ) ≤ lim.word := hle _ (by unfold IpCA.W1; omega)
  have kb : (c.b : ℤ) ≤ lim.word := hle _ (by unfold IpCA.W1; omega)
  have kcs : (c.scale.toNat : ℤ) ≤ lim.word := hle _ (by unfold IpCA.W1; omega)
  have kcs' : c.scale ≤ lim.word := le_trans (Int.self_le_toNat c.scale) kcs
  unfold ipCPow IpCA.T1
  have hIT := selectorArenaInstallCoefficientsTime_le (ipToomWords c)
  refine Ends.callToThen (selectorArenaInstallCoefficients_meets (d := d + 1) (ipToomWords c)
    hInst hRoom hsw hWords) ?_ (by simp [IpCA.L0, frame]) hd (by simp [IpCA.L0]; omega)
  rintro r0 μ1 ⟨hseg, hso⟩
  simp only [IpCA.L0, setLocal]
  refine ipn_qrThen hQR hs (hle (A.t + A.s + 1) (by unfold IpCA.W1; omega)) (by simp [frame]) hd
    (by simp only [List.map, Expr.cost, List.sum_cons, List.sum_nil, Cond.cost, ppPowTime, ipQRTime, ppClogTime]; omega) ?_
  simp only [setLocal]
  -- r
  have hqs : A.t / A.s * A.s ≤ A.t := Nat.div_mul_le_self _ _
  have hr : ((A.t : ℤ) - ((A.t / A.s : ℕ) : ℤ) * (A.s : ℤ)) = ((A.t % A.s : ℕ) : ℤ) := by
    have := Nat.div_add_mod A.t A.s
    push_cast [Nat.mod_def]
    rw [Nat.cast_sub (by rw [mul_comm]; exact hqs)]; push_cast; ring
  refine Ends.setToThen ((A.t % A.s : ℕ) : ℤ) ?_ ?_ (by simp only [List.map, Expr.cost, List.sum_cons, List.sum_nil, Cond.cost, ppPowTime, ipQRTime, ppClogTime]; omega)
  swap
  · refine ⟨?_, ?_⟩
    · simp only [Expr.Safe, Expr.val, frame, Op.eval, List.getD_cons_succ, List.getD_cons_zero,
        true_and]
      have h1 : ((A.t / A.s : ℕ) : ℤ) * (A.s : ℤ) ≤ A.t := by exact_mod_cast hqs
      have h0 : (0 : ℤ) ≤ ((A.t / A.s : ℕ) : ℤ) * (A.s : ℤ) := by positivity
      rw [hr]
      have h2 : ((A.t % A.s : ℕ) : ℤ) ≤ A.t := by exact_mod_cast Nat.mod_le _ _
      exact ⟨abs_le.2 ⟨by omega, by omega⟩, abs_le.2 ⟨by omega, by omega⟩⟩
    · simp only [Expr.val, frame, Op.eval, List.getD_cons_succ, List.getD_cons_zero]
      exact hr
  simp only [setLocal]
  -- clog
  refine Ends.callToThen (ppClog_meets (d := d + 1) hClog (base := c.b) (dd := A.L) hb
    (hle (c.b * (A.L + 1)) (by unfold IpCA.W1; omega))) ?_ (by simp [frame]; push_cast; omega) hd
    (by simp only [List.map, Expr.cost, List.sum_cons, List.sum_nil, Cond.cost, ppPowTime, ipQRTime, ppClogTime]; omega)
  rintro r2 μ2 ⟨rfl, rfl⟩
  simp only [setLocal]
  -- the sizes
  have bX1 : A.d.AB * A.d.AC ≤ ipXs A.d := by
    unfold ipXs; exact le_trans (Nat.le_mul_of_pos_right _ (by omega)) (Nat.le_mul_of_pos_right _ (by omega))
  have bX2 : A.d.AB * A.d.AC * A.d.ACU ≤ ipXs A.d := by unfold ipXs; exact Nat.le_mul_of_pos_right _ (by omega)
  have bY1 : A.d.BC * A.d.AB ≤ ipYs A.d := by unfold ipYs; exact Nat.le_mul_of_pos_right _ (by omega)
  have bZ1 : A.d.BC * A.d.AC ≤ ipZs A.d := by
    unfold ipZs; exact le_trans (Nat.le_mul_of_pos_right _ (by omega)) (Nat.le_mul_of_pos_right _ (by omega))
  have bZ2 : A.d.BC * A.d.AC * A.d.ACU ≤ ipZs A.d := by unfold ipZs; exact Nat.le_mul_of_pos_right _ (by omega)
  have zX1 : ((A.d.AB : ℤ) * A.d.AC) ≤ lim.word := le_trans (by exact_mod_cast bX1) kX
  have zX2 : ((A.d.AB : ℤ) * A.d.AC * A.d.ACU) ≤ lim.word := le_trans (by exact_mod_cast bX2) kX
  have zY1 : ((A.d.BC : ℤ) * A.d.AB) ≤ lim.word := le_trans (by exact_mod_cast bY1) kY
  have zZ1 : ((A.d.BC : ℤ) * A.d.AC) ≤ lim.word := le_trans (by exact_mod_cast bZ1) kZ
  have zZ2 : ((A.d.BC : ℤ) * A.d.AC * A.d.ACU) ≤ lim.word := le_trans (by exact_mod_cast bZ2) kZ
  have zX : ((A.d.AB : ℤ) * A.d.AC * A.d.ACU * A.d.ABU) ≤ lim.word := by
    have := kX; unfold ipXs at this; push_cast at this; exact this
  have zY : ((A.d.BC : ℤ) * A.d.AB * A.d.ABU) ≤ lim.word := by
    have := kY; unfold ipYs at this; push_cast at this; exact this
  have zZ : ((A.d.BC : ℤ) * A.d.AC * A.d.ACU * A.d.CU) ≤ lim.word := by
    have := kZ; unfold ipZs at this; push_cast at this; exact this
  have zRG : ((ipXs A.d : ℤ) * ipYs A.d) ≤ lim.word := by
    have := kRG; unfold IpCA.RG at this; push_cast at this; exact this
  refine Ends.setToThen (ipXs A.d : ℤ) ?_ ⟨?_, ?_⟩ (by simp only [List.map, Expr.cost, List.sum_cons, List.sum_nil, Cond.cost, ppPowTime, ipQRTime, ppClogTime]; omega)
  rotate_left
  · simp only [Expr.Safe, Expr.val, frame, Op.eval, List.getD_cons_succ, List.getD_cons_zero,
      true_and]
    and_intros <;> (rw [abs_of_nonneg (by positivity)]; assumption)
  · simp [Expr.val, frame, Op.eval, ipXs]
  simp only [setLocal]
  refine Ends.setToThen (ipYs A.d : ℤ) ?_ ⟨?_, ?_⟩ (by simp only [List.map, Expr.cost, List.sum_cons, List.sum_nil, Cond.cost, ppPowTime, ipQRTime, ppClogTime]; omega)
  rotate_left
  · simp only [Expr.Safe, Expr.val, frame, Op.eval, List.getD_cons_succ, List.getD_cons_zero,
      true_and]
    and_intros <;> (rw [abs_of_nonneg (by positivity)]; assumption)
  · simp [Expr.val, frame, Op.eval, ipYs]
  simp only [setLocal]
  refine Ends.setToThen (ipZs A.d : ℤ) ?_ ⟨?_, ?_⟩ (by simp only [List.map, Expr.cost, List.sum_cons, List.sum_nil, Cond.cost, ppPowTime, ipQRTime, ppClogTime]; omega)
  rotate_left
  · simp only [Expr.Safe, Expr.val, frame, Op.eval, List.getD_cons_succ, List.getD_cons_zero,
      true_and]
    and_intros <;> (rw [abs_of_nonneg (by positivity)]; assumption)
  · simp [Expr.val, frame, Op.eval, ipZs]
  simp only [setLocal]
  refine Ends.setToThen (A.RG : ℤ) ?_ ⟨?_, ?_⟩ (by simp only [List.map, Expr.cost, List.sum_cons, List.sum_nil, Cond.cost, ppPowTime, ipQRTime, ppClogTime]; omega)
  rotate_left
  · simp only [Expr.Safe, Expr.val, frame, Op.eval, List.getD_cons_succ, List.getD_cons_zero,
      true_and]
    rw [abs_of_nonneg (by positivity)]; assumption
  · simp [Expr.val, frame, Op.eval, IpCA.RG]
  simp only [setLocal]
  refine ipn_maxThen (a := A.RG) (b := ipZs A.d) (by simp) (by simp [frame]) (by simp [frame]) (by simp only [List.map, Expr.cost, List.sum_cons, List.sum_nil, Cond.cost, ppPowTime, ipQRTime, ppClogTime]; omega) ?_
  -- the powers
  refine pqt_powThen hPow (base := ipXs A.d) (e := A.t) hX (hpw (by unfold IpCA.W1; omega))
    (by simp [frame]) hd (by simp only [List.map, Expr.cost, List.sum_cons, List.sum_nil, Cond.cost, ppPowTime, ipQRTime, ppClogTime]; omega) ?_
  simp only [setLocal, List.cons_append, List.nil_append]
  refine pqt_powThen hPow (base := ipYs A.d) (e := A.t) hY (hpw (by unfold IpCA.W1; omega))
    (by simp [frame]) hd (by simp only [List.map, Expr.cost, List.sum_cons, List.sum_nil, Cond.cost, ppPowTime, ipQRTime, ppClogTime]; omega) ?_
  simp only [setLocal, List.cons_append, List.nil_append]
  refine pqt_powThen hPow (base := ipZs A.d) (e := A.t) hZ (hpw (by unfold IpCA.W1; omega))
    (by simp [frame]) hd (by simp only [List.map, Expr.cost, List.sum_cons, List.sum_nil, Cond.cost, ppPowTime, ipQRTime, ppClogTime]; omega) ?_
  simp only [setLocal, List.cons_append, List.nil_append]
  refine pqt_powThen hPow (base := c.b) (e := A.m c) (by omega) (hpw (by unfold IpCA.W1; omega))
    (by simp [frame, IpCA.m]; exact hle _ (by unfold IpCA.W1; omega)) hd
    (by simp only [List.map, Expr.cost, List.sum_cons, List.sum_nil, Cond.cost, ppPowTime, ipQRTime, ppClogTime]; omega) ?_
  simp only [setLocal, List.cons_append, List.nil_append]
  refine pqt_powThen hPow (base := 2 * c.b - 1) (e := A.m c) (by omega)
    (hpw (by unfold IpCA.W1; omega))
    (by simp [frame, IpCA.m]; exact_mod_cast hle (2 * c.b - 1) (by unfold IpCA.W1; omega)) hd
    (by simp only [List.map, Expr.cost, List.sum_cons, List.sum_nil, Cond.cost, ppPowTime, ipQRTime, ppClogTime]; omega) ?_
  simp only [setLocal, List.cons_append, List.nil_append]
  refine pqt_powThen hPow (base := c.scale.toNat) (e := A.m c) hcs (hpw (by unfold IpCA.W1; omega))
    (by simp [frame, IpCA.m]; omega) hd
    (by simp only [List.map, Expr.cost, List.sum_cons, List.sum_nil, Cond.cost, ppPowTime, ipQRTime, ppClogTime]; omega) ?_
  simp only [setLocal, List.cons_append, List.nil_append]
  refine pqt_powThen hPow (base := A.RF) (e := A.nq) hRF (hpw (by unfold IpCA.W1; omega))
    (by simp [frame, IpCA.nq]) hd (by simp only [List.map, Expr.cost, List.sum_cons, List.sum_nil, Cond.cost, ppPowTime, ipQRTime, ppClogTime]; omega) ?_
  simp only [setLocal, List.cons_append, List.nil_append]
  refine pqt_powThen hPow (base := A.RG) (e := A.r) hRG (hpw (by unfold IpCA.W1; omega))
    (by simp [frame, IpCA.r, IpCA.RG]) hd (by simp only [List.map, Expr.cost, List.sum_cons, List.sum_nil, Cond.cost, ppPowTime, ipQRTime, ppClogTime]; omega) ?_
  simp only [setLocal, List.cons_append, List.nil_append]
  refine pqt_powThen hPow (base := A.scF) (e := A.nq) hscF (hpw (by unfold IpCA.W1; omega))
    (by simp [frame, IpCA.nq]) hd (by simp only [List.map, Expr.cost, List.sum_cons, List.sum_nil, Cond.cost, ppPowTime, ipQRTime, ppClogTime]; omega) ?_
  simp only [setLocal, List.cons_append, List.nil_append]
  refine pqt_powThen hPow (base := A.szF) (e := A.nq) hszF (hpw (by unfold IpCA.W1; omega))
    (by simp [frame, IpCA.nq]) hd (by simp only [List.map, Expr.cost, List.sum_cons, List.sum_nil, Cond.cost, ppPowTime, ipQRTime, ppClogTime]; omega) ?_
  simp only [setLocal, List.cons_append, List.nil_append]
  refine pqt_powLast hPow (base := A.Mx) (e := A.r) hMx (hpw (by unfold IpCA.W1; omega))
    (by simp [frame, IpCA.r, IpCA.Mx]) hd (by simp only [List.map, Expr.cost, List.sum_cons, List.sum_nil, Cond.cost, ppPowTime, ipQRTime, ppClogTime]; omega) ?_
  exact ⟨_, by simp [setLocal, IpCA.pw, IpCA.nq, IpCA.r, IpCA.m, IpCA.RG, IpCA.Mx], hseg, hso⟩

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
# IP-N: the core, phase 2 (the layout, locals 43–64)
-/

namespace APSPResearch
namespace Modular

open Light ThreeSumApsp

namespace IpCA
variable (A : IpCA) (c : PpConv)

def nl : ℕ := A.nq + A.r + A.m c
def dL : ℕ := A.fr + ipOffEnd c
def dR : ℕ := A.dL c + 3 * A.nl c
def dO : ℕ := A.dR c + 3 * A.nl c
def GU : ℕ := A.dO c + 3 * A.nl c
def GV : ℕ := A.GU c + A.RG * ipXs A.d
def GW : ℕ := A.GV c + A.RG * ipYs A.d
def AU : ℕ := A.GW c + ipZs A.d * A.RG
def AV : ℕ := A.AU c + A.RG
def AW : ℕ := A.AV c + A.RG
def PW : ℕ := A.AW c + ipN6 A.d
def TX : ℕ := A.PW c + ipN6 A.d
def TY : ℕ := A.TX c + ipXs A.d ^ A.t
def TZ : ℕ := A.TY c + ipYs A.d ^ A.t
def colT : ℕ := A.TZ c + ipZs A.d ^ A.t
def pa : ℕ := A.colT c + (2 * c.b - 1) ^ A.m c
def pb : ℕ := A.pa c + ipXs A.d ^ A.t * c.b ^ A.m c
def res : ℕ := A.pb c + ipYs A.d ^ A.t * c.b ^ A.m c
def feT : ℕ := A.res c + ipZs A.d ^ A.t * (2 * c.b - 1) ^ A.m c
def Tsz : ℕ := A.RF ^ A.nq * A.RG ^ A.r * (2 * c.b - 1) ^ A.m c
def Sz : ℕ := A.szF ^ A.nq * A.Mx ^ A.r * (2 * c.b - 1) ^ A.m c
def Dv : ℕ := A.scF ^ A.nq * c.scale.toNat ^ A.m c

/-- Locals 43–64. -/
def layL : List ℤ :=
  [(A.nl c : ℤ), A.dL c, A.dR c, A.dO c, A.GU c, A.GV c, A.GW c, A.AU c, A.AV c, A.AW c, A.PW c,
    A.TX c, A.TY c, A.TZ c, A.colT c, A.pa c, A.pb c, A.res c, A.feT c, A.Tsz c, A.Sz c, A.Dv c]

def L2 : List ℤ := A.L0 ++ A.pw c ++ A.layL c

end IpCA

set_option maxHeartbeats 4000000 in
theorem ipn_phase2 {lim : Limits} {P : Program} {d : ℕ} {μ : ℕ → ℤ} (A : IpCA) (c : PpConv)
    (hpos : IpnPos A.d) (hsp : A.feT c ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word)
    (hTsz : ((A.Tsz c : ℕ) : ℤ) ≤ lim.word) (hSz : ((A.Sz c : ℕ) : ℤ) ≤ lim.word)
    (hDv : ((A.Dv c : ℕ) : ℤ) ≤ lim.word) (h3 : (3 : ℤ) ≤ lim.word)
    (hoff : (ipOffEnd c : ℤ) ≤ lim.word) :
    Ends lim P d (ipCLay c) ⟨frame (A.L0 ++ A.pw c), μ⟩ 200
      fun σ' => σ' = ⟨frame (A.L2 c), μ⟩ := by
  obtain ⟨p1, p2, p3, p4, p5, p6⟩ := hpos
  have hb := c.two_le
  have hfe : ((A.feT c : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast hsp) hsw
  -- the partial products of `N6`
  have n1 : A.d.BC * A.d.AB ≤ ipN6 A.d := by
    unfold ipN6
    calc A.d.BC * A.d.AB ≤ A.d.BC * A.d.AB * A.d.AC := Nat.le_mul_of_pos_right _ (by omega)
      _ ≤ A.d.BC * A.d.AB * A.d.AC * A.d.ACU := Nat.le_mul_of_pos_right _ (by omega)
      _ ≤ A.d.BC * A.d.AB * A.d.AC * A.d.ACU * A.d.ABU := Nat.le_mul_of_pos_right _ (by omega)
      _ ≤ _ := Nat.le_mul_of_pos_right _ (by omega)
  have n2 : A.d.BC * A.d.AB * A.d.AC ≤ ipN6 A.d := by
    unfold ipN6
    calc A.d.BC * A.d.AB * A.d.AC ≤ A.d.BC * A.d.AB * A.d.AC * A.d.ACU :=
          Nat.le_mul_of_pos_right _ (by omega)
      _ ≤ A.d.BC * A.d.AB * A.d.AC * A.d.ACU * A.d.ABU := Nat.le_mul_of_pos_right _ (by omega)
      _ ≤ _ := Nat.le_mul_of_pos_right _ (by omega)
  have n3 : A.d.BC * A.d.AB * A.d.AC * A.d.ACU ≤ ipN6 A.d := by
    unfold ipN6
    calc A.d.BC * A.d.AB * A.d.AC * A.d.ACU ≤ A.d.BC * A.d.AB * A.d.AC * A.d.ACU * A.d.ABU :=
          Nat.le_mul_of_pos_right _ (by omega)
      _ ≤ _ := Nat.le_mul_of_pos_right _ (by omega)
  have n4 : A.d.BC * A.d.AB * A.d.AC * A.d.ACU * A.d.ABU ≤ ipN6 A.d := by
    unfold ipN6; exact Nat.le_mul_of_pos_right _ (by omega)
  have hFm : 1 ≤ (2 * c.b - 1) ^ A.m c := Nat.one_le_pow _ _ (by omega)
  have t1 : A.RF ^ A.nq * A.RG ^ A.r ≤ A.Tsz c := by
    unfold IpCA.Tsz; exact Nat.le_mul_of_pos_right _ (by omega)
  have t2 : A.szF ^ A.nq * A.Mx ^ A.r ≤ A.Sz c := by
    unfold IpCA.Sz; exact Nat.le_mul_of_pos_right _ (by omega)
  have hlay : A.feT c = A.fr + ipOffEnd c + 9 * A.nl c + A.RG * ipXs A.d + A.RG * ipYs A.d +
      ipZs A.d * A.RG + 2 * A.RG + 2 * ipN6 A.d + ipXs A.d ^ A.t + ipYs A.d ^ A.t +
      ipZs A.d ^ A.t + (2 * c.b - 1) ^ A.m c + ipXs A.d ^ A.t * c.b ^ A.m c +
      ipYs A.d ^ A.t * c.b ^ A.m c + ipZs A.d ^ A.t * (2 * c.b - 1) ^ A.m c := by
    simp only [IpCA.feT, IpCA.res, IpCA.pb, IpCA.pa, IpCA.colT, IpCA.TZ, IpCA.TY, IpCA.TX, IpCA.PW,
      IpCA.AW, IpCA.AV, IpCA.AU, IpCA.GW, IpCA.GV, IpCA.GU, IpCA.dO, IpCA.dR, IpCA.dL]
    ring
  rw [hlay] at hfe
  have k := fun (n : ℕ) (h : n ≤ A.feT c) => (le_trans (Nat.cast_le.2 h) (by
    exact_mod_cast hsp) : (n : ℤ) ≤ lim.space)
  simp only [IpCA.nl, ipN6] at hfe n1 n2 n3 n4
  push_cast at hfe
  have z1 : (A.d.BC : ℤ) * A.d.AB ≤ (A.d.BC : ℤ) * A.d.AB * A.d.AC * A.d.ACU * A.d.ABU * A.d.CU := by
    exact_mod_cast n1
  have z2 : (A.d.BC : ℤ) * A.d.AB * A.d.AC ≤
      (A.d.BC : ℤ) * A.d.AB * A.d.AC * A.d.ACU * A.d.ABU * A.d.CU := by exact_mod_cast n2
  have z3 : (A.d.BC : ℤ) * A.d.AB * A.d.AC * A.d.ACU ≤
      (A.d.BC : ℤ) * A.d.AB * A.d.AC * A.d.ACU * A.d.ABU * A.d.CU := by exact_mod_cast n3
  have z4 : (A.d.BC : ℤ) * A.d.AB * A.d.AC * A.d.ACU * A.d.ABU ≤
      (A.d.BC : ℤ) * A.d.AB * A.d.AC * A.d.ACU * A.d.ABU * A.d.CU := by exact_mod_cast n4
  clear n1 n2 n3 n4
  have hb1 : 1 ≤ 2 * c.b - 1 := by omega
  -- nonnegativity of the product atoms
  have q1 : (0 : ℤ) ≤ (A.RG : ℤ) * (ipXs A.d : ℤ) := by positivity
  have q2 : (0 : ℤ) ≤ (A.RG : ℤ) * (ipYs A.d : ℤ) := by positivity
  have q3 : (0 : ℤ) ≤ (ipZs A.d : ℤ) * (A.RG : ℤ) := by positivity
  have q4 : (0 : ℤ) ≤ (A.d.BC : ℤ) * A.d.AB := by positivity
  have q5 : (0 : ℤ) ≤ (A.d.BC : ℤ) * A.d.AB * A.d.AC := by positivity
  have q6 : (0 : ℤ) ≤ (A.d.BC : ℤ) * A.d.AB * A.d.AC * A.d.ACU := by positivity
  have q7 : (0 : ℤ) ≤ (A.d.BC : ℤ) * A.d.AB * A.d.AC * A.d.ACU * A.d.ABU := by positivity
  have q8 : (0 : ℤ) ≤ (A.d.BC : ℤ) * A.d.AB * A.d.AC * A.d.ACU * A.d.ABU * A.d.CU := by
    positivity
  have q9 : (0 : ℤ) ≤ (ipXs A.d : ℤ) ^ A.t := by positivity
  have q10 : (0 : ℤ) ≤ (ipYs A.d : ℤ) ^ A.t := by positivity
  have q11 : (0 : ℤ) ≤ (ipZs A.d : ℤ) ^ A.t := by positivity
  have q12 : (0 : ℤ) ≤ ((2 * c.b - 1 : ℕ) : ℤ) ^ A.m c := by positivity
  have q13 : (0 : ℤ) ≤ (ipXs A.d : ℤ) ^ A.t * (c.b : ℤ) ^ A.m c := by positivity
  have q14 : (0 : ℤ) ≤ (ipYs A.d : ℤ) ^ A.t * (c.b : ℤ) ^ A.m c := by positivity
  have q15 : (0 : ℤ) ≤ (ipZs A.d : ℤ) ^ A.t * ((2 * c.b - 1 : ℕ) : ℤ) ^ A.m c := by positivity
  have q16 : (0 : ℤ) ≤ (A.RF : ℤ) ^ A.nq * (A.RG : ℤ) ^ A.r := by positivity
  have q17 : (0 : ℤ) ≤ (A.RF : ℤ) ^ A.nq * (A.RG : ℤ) ^ A.r * ((2 * c.b - 1 : ℕ) : ℤ) ^ A.m c := by
    positivity
  have q18 : (0 : ℤ) ≤ (A.szF : ℤ) ^ A.nq * (A.Mx : ℤ) ^ A.r := by positivity
  have q19 : (0 : ℤ) ≤ (A.szF : ℤ) ^ A.nq * (A.Mx : ℤ) ^ A.r * ((2 * c.b - 1 : ℕ) : ℤ) ^ A.m c := by
    positivity
  have q20 : (0 : ℤ) ≤ (A.scF : ℤ) ^ A.nq * (c.scale.toNat : ℤ) ^ A.m c := by positivity
  simp only [IpCA.Tsz, IpCA.Sz, IpCA.Dv] at hTsz hSz hDv t1 t2
  push_cast at hTsz hSz hDv
  have z5 : (A.RF : ℤ) ^ A.nq * (A.RG : ℤ) ^ A.r ≤
      (A.RF : ℤ) ^ A.nq * (A.RG : ℤ) ^ A.r * ((2 * c.b - 1 : ℕ) : ℤ) ^ A.m c := by exact_mod_cast t1
  have z6 : (A.szF : ℤ) ^ A.nq * (A.Mx : ℤ) ^ A.r ≤
      (A.szF : ℤ) ^ A.nq * (A.Mx : ℤ) ^ A.r * ((2 * c.b - 1 : ℕ) : ℤ) ^ A.m c := by exact_mod_cast t2
  clear t1 t2 hsp hlay
  refine Ends.block ⟨?_, ?_⟩ (by simp only [ipCLay, Stmt.blockCost, Expr.cost]; omega)
  · simp only [ipCLay, Stmt.BlockSafe, Stmt.after, Expr.Safe, Expr.val, Op.eval,
      update_frame_setLocal, IpCA.L0, IpCA.pw, List.cons_append, List.nil_append, setLocal, frame,
      List.getD_cons_succ, List.getD_cons_zero, abs_le]
    push_cast
    and_intros <;> first | trivial | omega
  · simp only [ipCLay, Stmt.after, Expr.val, Op.eval, update_frame_setLocal, IpCA.L0, IpCA.pw,
      List.cons_append, List.nil_append, setLocal, frame, List.getD_cons_succ,
      List.getD_cons_zero, IpCA.L2, IpCA.layL, State.mk.injEq, and_true]
    simp only [IpCA.nl, IpCA.dL, IpCA.dR, IpCA.dO, IpCA.GU, IpCA.GV, IpCA.GW, IpCA.AU, IpCA.AV,
      IpCA.AW, IpCA.PW, IpCA.TX, IpCA.TY, IpCA.TZ, IpCA.colT, IpCA.pa, IpCA.pb, IpCA.res, IpCA.feT,
      IpCA.Tsz, IpCA.Sz, IpCA.Dv, ipN6]
    push_cast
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
# IP-N: the core, phase 3b (the trivial formula's tables: zero fill, then pokes)
-/

namespace APSPResearch
namespace Modular

open Light ThreeSumApsp

theorem ipn_setLocal_last (L : List ℤ) (a b : ℤ) : setLocal (L ++ [a]) L.length b = L ++ [b] := by
  simpa using pqt_setLocal_append L [a] 0 b

theorem ipn_L2_len (A : IpCA) (c : PpConv) : (A.L2 c).length = 65 := by
  simp [IpCA.L2, IpCA.L0, IpCA.pw, IpCA.layL]

theorem ipn_setLocal65 (A : IpCA) (c : PpConv) (a b : ℤ) :
    setLocal (A.L2 c ++ [a]) 65 b = A.L2 c ++ [b] := by
  rw [← ipn_L2_len A c]; exact ipn_setLocal_last _ a b

namespace IpCA
variable (A : IpCA) (c : PpConv)

def T3b : ℕ :=
  ipZeroTime (A.RG * ipXs A.d) + ipZeroTime (A.RG * ipYs A.d) + ipZeroTime (ipZs A.d * A.RG) +
    2 * ipPokeTime A.RG + ipPokeTime (ipN6 A.d) + 200

end IpCA

theorem ipn_phase3b {lim : Limits} {P : Program} {d : ℕ} {μ : ℕ → ℤ} (A : IpCA) (c : PpConv)
    (z0 : ℤ) (hp11 : P[11]? = some ipZeroBody) (hp12 : P[12]? = some ipPokePhiBody)
    (hp13 : P[13]? = some ipPoke1Body) (hpos : IpnPos A.d) (φ : ℕ → ℤ)
    (hAU : ∀ i < A.RG, μ (A.AU c + i) = ipExtF (ipVsAU A.d) (fun _ => 0) 1 i)
    (hAV : ∀ i < A.RG, μ (A.AV c + i) = ipExtF (ipVsAV A.d) (fun _ => 0) 1 i)
    (hAW : ∀ i < ipN6 A.d, μ (A.AW c + i) = ipExtF (ipVsAW A.d) (fun _ => 0) 1 i)
    (hPW : ∀ i < ipN6 A.d, μ (A.PW c + i) = ipExtF (ipVsPW A.d) (fun _ => 0) 1 i)
    (hΦ : ∀ i < A.d.ACU * A.d.ABU * A.d.CU, μ (A.f + i) = φ i)
    (hf : A.f + A.d.ACU * A.d.ABU * A.d.CU ≤ A.GU c)
    (hsp : A.feT c ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word) (hd : d < lim.depth) :
    Ends lim P d ipCTriv ⟨frame (A.L2 c ++ [z0]), μ⟩ A.T3b
      fun σ' => ∃ z μ', σ' = ⟨frame (A.L2 c ++ [z]), μ'⟩ ∧ Seg μ' (A.GU c) (ipGU A.d).M ∧
        Seg μ' (A.GV c) (ipGV A.d).M ∧ Seg μ' (A.GW c) (ipGW A.d φ).M ∧
        SameOutside μ μ' (A.GU c) (A.AU c - A.GU c) := by
  have hp := hpos
  obtain ⟨p1, p2, p3, p4, p5, p6⟩ := hp
  have hX := ipXs_pos hpos; have hY := ipYs_pos hpos; have hZ := ipZs_pos hpos
  have hRG : A.RG = ipXs A.d * ipYs A.d := rfl
  -- the layout
  have lGV : A.GV c = A.GU c + A.RG * ipXs A.d := rfl
  have lGW : A.GW c = A.GV c + A.RG * ipYs A.d := rfl
  have lAU : A.AU c = A.GW c + ipZs A.d * A.RG := rfl
  have lAV : A.AV c = A.AU c + A.RG := rfl
  have lAW : A.AW c = A.AV c + A.RG := rfl
  have lPW : A.PW c = A.AW c + ipN6 A.d := rfl
  have lTX : A.TX c = A.PW c + ipN6 A.d := rfl
  have hfe : A.TX c ≤ A.feT c := by
    simp only [IpCA.feT, IpCA.res, IpCA.pb, IpCA.pa, IpCA.colT, IpCA.TZ, IpCA.TY]; omega
  have hspw : ((A.feT c : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast hsp) hsw
  have hNle : A.TX c ≤ lim.space := le_trans hfe hsp
  have hw1 : (1 : ℤ) ≤ lim.word := by
    have : (A.GU c : ℤ) ≤ lim.word := le_trans (by exact_mod_cast (by omega : A.GU c ≤ A.feT c)) hspw
    have : 1 ≤ A.RG := Nat.one_le_iff_ne_zero.2 (by rw [hRG]; positivity)
    have : (1 : ℤ) ≤ A.RG := by exact_mod_cast this
    have : ((A.AU c + A.RG : ℕ) : ℤ) ≤ lim.word :=
      le_trans (by exact_mod_cast (by omega : A.AU c + A.RG ≤ A.feT c)) hspw
    push_cast at this; omega
  -- the products fit in a word
  have kGU : ((A.RG : ℤ) * (ipXs A.d : ℤ)) ≤ lim.word :=
    le_trans (by exact_mod_cast (by omega : A.RG * ipXs A.d ≤ A.feT c)) hspw
  have kGV : ((A.RG : ℤ) * (ipYs A.d : ℤ)) ≤ lim.word :=
    le_trans (by exact_mod_cast (by omega : A.RG * ipYs A.d ≤ A.feT c)) hspw
  have kGW : ((ipZs A.d : ℤ) * (A.RG : ℤ)) ≤ lim.word :=
    le_trans (by exact_mod_cast (by omega : ipZs A.d * A.RG ≤ A.feT c)) hspw
  have hN6 : ipN6 A.d ≤ A.feT c := by omega
  have kN : ∀ n : ℕ, n ≤ ipN6 A.d → (n : ℤ) ≤ lim.word := fun n h =>
    le_trans (by exact_mod_cast (le_trans h hN6)) hspw
  have m1 : A.d.BC * A.d.AB ≤ A.d.BC * A.d.AB * A.d.AC := Nat.le_mul_of_pos_right _ (by omega)
  have m2 : A.d.BC * A.d.AB * A.d.AC ≤ A.d.BC * A.d.AB * A.d.AC * A.d.ACU :=
    Nat.le_mul_of_pos_right _ (by omega)
  have m3 : A.d.BC * A.d.AB * A.d.AC * A.d.ACU ≤ A.d.BC * A.d.AB * A.d.AC * A.d.ACU * A.d.ABU :=
    Nat.le_mul_of_pos_right _ (by omega)
  have m4 : A.d.BC * A.d.AB * A.d.AC * A.d.ACU * A.d.ABU ≤ ipN6 A.d := by
    unfold ipN6; exact Nat.le_mul_of_pos_right _ (by omega)
  have kN1 : (A.d.BC : ℤ) * A.d.AB ≤ lim.word := by
    have := kN _ (by omega : A.d.BC * A.d.AB ≤ ipN6 A.d); push_cast at this; exact this
  have kN2 : (A.d.BC : ℤ) * A.d.AB * A.d.AC ≤ lim.word := by
    have := kN _ (by omega : A.d.BC * A.d.AB * A.d.AC ≤ ipN6 A.d); push_cast at this; exact this
  have kN3 : (A.d.BC : ℤ) * A.d.AB * A.d.AC * A.d.ACU ≤ lim.word := by
    have := kN _ (by omega : A.d.BC * A.d.AB * A.d.AC * A.d.ACU ≤ ipN6 A.d)
    push_cast at this; exact this
  have kN4 : (A.d.BC : ℤ) * A.d.AB * A.d.AC * A.d.ACU * A.d.ABU ≤ lim.word := by
    have := kN _ m4; push_cast at this; exact this
  have kN5 : (A.d.BC : ℤ) * A.d.AB * A.d.AC * A.d.ACU * A.d.ABU * A.d.CU ≤ lim.word := by
    have := kN (ipN6 A.d) le_rfl; unfold ipN6 at this; push_cast at this; exact this
  unfold ipCTriv IpCA.T3b
  -- zero GU
  refine Ends.callToThen (ipZero_meets (d := d + 1) (dst := A.GU c) (n := A.RG * ipXs A.d) hp11 hsw
    (by omega)) ?_ ?_ hd (by simp only [List.map, Expr.cost, List.sum_cons, List.sum_nil]; omega)
  swap
  · refine ⟨?_, ?_⟩
    · simp [frame, IpCA.L2, IpCA.L0, IpCA.pw, IpCA.layL, Expr.Safe, abs_mul]
      exact kGU
    · simp [frame, IpCA.L2, IpCA.L0, IpCA.pw, IpCA.layL, Expr.val]
  rintro r1 μ1 ⟨hz1, hs1⟩
  rw [ipn_setLocal65]
  have o1 : ∀ b, (b < A.GU c ∨ A.GU c + A.RG * ipXs A.d ≤ b) → μ1 b = μ b := fun b hb => hs1 b hb
  -- poke GU
  refine Ends.callToThen (ipPoke_meets (d := d + 1) (e := k 1) hp13 (dst := A.GU c) (n := A.RG)
    (A := A.AU c) (Pa := A.AU c) (src := A.AU c) (size := A.RG * ipXs A.d)
    (ipExtF (ipVsAU A.d) (fun _ => 0) 1) (fun _ => 1)
    (fun i hi => by rw [o1 _ (by omega), hAU i hi]) (fun i hi => ipAU_lt hpos i hi)
    (fun i hi i' hi' h => ipAU_inj hpos i i' hi hi' h) (Or.inr (by omega)) (by simp [Expr.cost])
    (fun i _ μ' _ => ⟨by simp [Expr.Safe]; exact hw1, by simp [Expr.val]⟩) hsw (by omega)
    (by omega)) ?_ (by simp [frame, IpCA.L2, IpCA.L0, IpCA.pw, IpCA.layL]) hd (by simp only [List.map, Expr.cost, List.sum_cons, List.sum_nil]; omega)
  rintro r2 μ2 ⟨hin2, hout2, hs2⟩
  rw [ipn_setLocal65]
  have segU : Seg μ2 (A.GU c) (ipGU A.d).M := ipGU_seg hpos hz1 hin2 hout2
  have o2 : ∀ b, (b < A.GU c ∨ A.GU c + A.RG * ipXs A.d ≤ b) → μ2 b = μ b := fun b hb => by
    rw [hs2 b hb, o1 b hb]
  -- zero GV
  refine Ends.callToThen (ipZero_meets (d := d + 1) (dst := A.GV c) (n := A.RG * ipYs A.d) hp11
    hsw (by omega)) ?_ ⟨?_, (by simp [frame, IpCA.L2, IpCA.L0, IpCA.pw, IpCA.layL])⟩ hd (by simp only [List.map, Expr.cost, List.sum_cons, List.sum_nil]; omega)
  swap
  · simp [frame, IpCA.L2, IpCA.L0, IpCA.pw, IpCA.layL, Expr.Safe, abs_mul]; exact kGV
  rintro r3 μ3 ⟨hz3, hs3⟩
  rw [ipn_setLocal65]
  have o3 : ∀ b, (b < A.GU c ∨ A.GV c + A.RG * ipYs A.d ≤ b) → μ3 b = μ b := fun b hb => by
    rw [hs3 b (by omega), o2 b (by omega)]
  -- poke GV
  refine Ends.callToThen (ipPoke_meets (d := d + 1) (e := k 1) hp13 (dst := A.GV c) (n := A.RG)
    (A := A.AV c) (Pa := A.AV c) (src := A.AV c) (size := A.RG * ipYs A.d)
    (ipExtF (ipVsAV A.d) (fun _ => 0) 1) (fun _ => 1)
    (fun i hi => by rw [o3 _ (by omega), hAV i hi]) (fun i hi => ipAV_lt hpos i hi)
    (fun i hi i' hi' h => ipAV_inj hpos i i' hi hi' h) (Or.inr (by omega)) (by simp [Expr.cost])
    (fun i _ μ' _ => ⟨by simp [Expr.Safe]; exact hw1, by simp [Expr.val]⟩) hsw (by omega)
    (by omega)) ?_ (by simp [frame, IpCA.L2, IpCA.L0, IpCA.pw, IpCA.layL]) hd (by simp only [List.map, Expr.cost, List.sum_cons, List.sum_nil]; omega)
  rintro r4 μ4 ⟨hin4, hout4, hs4⟩
  rw [ipn_setLocal65]
  have segV : Seg μ4 (A.GV c) (ipGV A.d).M := ipGV_seg hpos hz3 hin4 hout4
  have o4 : ∀ b, (b < A.GU c ∨ A.GV c + A.RG * ipYs A.d ≤ b) → μ4 b = μ b := fun b hb => by
    rw [hs4 b (by omega), o3 b hb]
  -- zero GW
  refine Ends.callToThen (ipZero_meets (d := d + 1) (dst := A.GW c) (n := ipZs A.d * A.RG) hp11
    hsw (by omega)) ?_ ⟨?_, (by simp [frame, IpCA.L2, IpCA.L0, IpCA.pw, IpCA.layL])⟩ hd (by simp only [List.map, Expr.cost, List.sum_cons, List.sum_nil]; omega)
  swap
  · simp [frame, IpCA.L2, IpCA.L0, IpCA.pw, IpCA.layL, Expr.Safe, abs_mul]; exact kGW
  rintro r5 μ5 ⟨hz5, hs5⟩
  rw [ipn_setLocal65]
  have o5 : ∀ b, (b < A.GU c ∨ A.AU c ≤ b) → μ5 b = μ b := fun b hb => by
    rw [hs5 b (by omega), o4 b (by omega)]
  -- poke GW with Φ
  have hpw : ∀ i < ipN6 A.d, ipExtF (ipVsPW A.d) (fun _ => 0) 1 i < A.d.ACU * A.d.ABU * A.d.CU :=
    fun i hi => ipPW_lt hpos i hi
  refine Ends.callTo (ipPoke_meets (d := d + 1) (e := M (v 4 +' M (v 3 +' v 5))) hp12
    (dst := A.GW c) (n := ipN6 A.d) (A := A.AW c) (Pa := A.PW c) (src := A.f)
    (size := ipZs A.d * A.RG) (ipExtF (ipVsAW A.d) (fun _ => 0) 1)
    (fun i => φ (ipExtF (ipVsPW A.d) (fun _ => 0) 1 i))
    (fun i hi => by rw [o5 _ (by omega), hAW i hi]) (fun i hi => by
      have := ipAW_lt hpos i hi; rw [mul_comm (ipZs A.d)]; simpa [IpCA.RG, mul_comm] using this)
    (fun i hi i' hi' h => ipAW_inj hpos i i' hi hi' h) (Or.inr (by omega)) (by simp [Expr.cost])
    (fun i hi μ' hμ' => ?_) hsw (by omega) (by omega)) ?_ ?_ hd (by simp only [List.map, Expr.cost, List.sum_cons, List.sum_nil]; omega)
  · -- the value read from `Φ`
    have hp_i := hpw i hi
    have e1 : μ' (A.PW c + i) = ipExtF (ipVsPW A.d) (fun _ => 0) 1 i := by
      rw [hμ' _ (by omega), o5 _ (by omega), hPW i hi]
    have e2 : μ' (A.f + ipExtF (ipVsPW A.d) (fun _ => 0) 1 i) =
        φ (ipExtF (ipVsPW A.d) (fun _ => 0) 1 i) := by
      rw [hμ' _ (by omega), o5 _ (by omega), hΦ _ hp_i]
    have a1 : ((A.PW c + i : ℕ) : ℤ) < lim.space := by exact_mod_cast (by omega : A.PW c + i < lim.space)
    have a2 : ((A.f + ipExtF (ipVsPW A.d) (fun _ => 0) 1 i : ℕ) : ℤ) < lim.space := by
      exact_mod_cast (by omega : A.f + ipExtF (ipVsPW A.d) (fun _ => 0) 1 i < lim.space)
    have ww : ((lim.space : ℕ) : ℤ) ≤ lim.word := hsw
    push_cast at a1 a2
    simp only [Expr.Safe, Expr.val, frame, Op.eval, List.getD_cons_succ, List.getD_cons_zero,
      true_and, Limits.Addr]
    have e1' : μ' ((A.PW c : ℤ) + (i : ℤ)).toNat = ipExtF (ipVsPW A.d) (fun _ => 0) 1 i := by
      rw [show ((A.PW c : ℤ) + (i : ℤ)).toNat = A.PW c + i by omega]; exact e1
    rw [e1']
    rw [show ((A.f : ℤ) + (ipExtF (ipVsPW A.d) (fun _ => 0) 1 i : ℤ)).toNat =
      A.f + ipExtF (ipVsPW A.d) (fun _ => 0) 1 i by omega, e2]
    refine ⟨⟨⟨⟨abs_le.2 ⟨by omega, by omega⟩, by omega, a1⟩, abs_le.2 ⟨by omega, by omega⟩⟩, by omega,
      a2⟩, rfl⟩
  · rintro r6 μ6 ⟨hin6, hout6, hs6⟩
    have segW : Seg μ6 (A.GW c) (ipGW A.d φ).M := by
      refine ipGW_seg hpos φ (μ1 := μ5) ?_ hin6 hout6
      intro i hi; exact hz5 i (by simpa [IpCA.RG] using hi)
    refine ⟨r6, μ6, by rw [ipn_setLocal65], ?_, ?_, segW, ?_⟩
    · refine Seg.congr segU fun i hi => ?_
      simp only [ipGU, ppMatOf_len', ← hRG] at hi
      rw [hs6 _ (by omega), hs5 _ (by omega), hs4 _ (by omega), hs3 _ (by omega)]
    · refine Seg.congr segV fun i hi => ?_
      simp only [ipGV, ppMatOf_len', ← hRG] at hi
      rw [hs6 _ (by omega), hs5 _ (by omega)]
    · intro b hb
      rw [hs6 b (by omega), o5 b (by omega)]
  · refine ⟨?_, (by simp [frame, IpCA.L2, IpCA.L0, IpCA.pw, IpCA.layL, ipN6])⟩
    intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl <;>
      simp [frame, IpCA.L2, IpCA.L0, IpCA.pw, IpCA.layL, Expr.Safe, abs_mul] <;>
      first | exact kN1 | exact kN2 | exact kN3 | exact kN4 | exact kN5 | omega | skip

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
# IP-N: the target tensor of `F^q G^r` is the `t`-th power of the block tensor
-/

namespace APSPResearch
namespace Modular

open Finset

theorem ip_prod_range_mul {M : Type*} [CommMonoid M] (a b : ℕ) (f : ℕ → M) :
    ∏ i ∈ range (a * b), f i = ∏ l ∈ range a, ∏ j ∈ range b, f (l * b + j) := by
  induction a with
  | zero => simp
  | succ a ih => rw [Nat.succ_mul, prod_range_add, ih, prod_range_succ]

theorem ip_sum_range_mul {M : Type*} [AddCommMonoid M] (a b : ℕ) (f : ℕ → M) :
    ∑ i ∈ range (a * b), f i = ∑ l ∈ range a, ∑ j ∈ range b, f (l * b + j) := by
  induction a with
  | zero => simp
  | succ a ih => rw [Nat.succ_mul, sum_range_add, ih, sum_range_succ]

/-- Digit `j` of digit `l` in base `B^s` is digit `l·s + j` in base `B`. -/
theorem ip_digit_pow (B s l j x : ℕ) (hj : j < s) :
    x / (B ^ s) ^ l % B ^ s / B ^ j % B = x / B ^ (l * s + j) % B := by
  rw [← pow_mul, show B ^ s = B ^ j * B ^ (s - j) by rw [← pow_add]; congr 1; omega,
    Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ (dvd_pow_self B (by omega)),
    Nat.div_div_eq_div_mul, ← pow_add, show s * l + j = l * s + j by ring]

theorem ip_digit_hi (B r i x : ℕ) : x / B ^ r / B ^ i % B = x / B ^ (r + i) % B := by
  rw [Nat.div_div_eq_div_mul, ← pow_add]

theorem ip_div_lt {x A r n : ℕ} (hx : x < A ^ (n + r)) (hA : 1 ≤ A) : x / A ^ r < A ^ n := by
  apply Nat.div_lt_of_lt_mul
  rwa [← pow_add, add_comm]

/-- The `t`-th power of the block tensor on base digits. -/
def ipPowN (d : ShareDims) (φ : ℕ → ℤ) (t x y z : ℕ) : ℤ :=
  ∏ i ∈ range t, ipnBlk d φ (x / ipXs d ^ i % ipXs d) (y / ipYs d ^ i % ipYs d)
    (z / ipZs d ^ i % ipZs d)

/-- **The target of `F^q G^r`.** -/
theorem ipT3_pow {d : ShareDims} (hd : IpnPos d) (Φ : List ℤ) (F : PpFormula) (q s r : ℕ)
    (hF : 1 ≤ q → F.U.X = ipXs d ^ s ∧ F.V.X = ipYs d ^ s ∧ F.W.R = ipZs d ^ s ∧
      F.T = ipPowT d Φ s)
    {x y z : ℕ} (hx : x < ipXs d ^ (q * s + r)) (hy : y < ipYs d ^ (q * s + r))
    (hz : z < ipZs d ^ (q * s + r)) :
    ppT3 (List.replicate q F ++ List.replicate r (ipGF d fun i => Φ.getD i 0)) x y z =
      ipPowN d (fun i => Φ.getD i 0) (q * s + r) x y z := by
  have hX := ipXs_pos hd; have hY := ipYs_pos hd; have hZ := ipZs_pos hd
  set G := ipGF d fun i => Φ.getD i 0
  have hGU : G.U.X = ipXs d := rfl
  have hGV : G.V.X = ipYs d := rfl
  have hGW : G.W.R = ipZs d := rfl
  have hGpos : PpFPos (List.replicate r G) := fun f hf => by
    rw [List.eq_of_mem_replicate hf]; exact ⟨hX, hY, hZ⟩
  rw [ppT3_append _ _ hGpos, ppTX_rep, ppTY_rep, ppTZ_rep, hGU, hGV, hGW,
    ppT3_rep G hX hY hZ, if_pos ⟨Nat.mod_lt _ (by positivity), Nat.mod_lt _ (by positivity),
      Nat.mod_lt _ (by positivity)⟩]
  unfold ipPowN
  rw [add_comm (q * s) r, prod_range_add]
  have hlo : ∏ l ∈ range r, G.T (x % ipXs d ^ r / G.U.X ^ l % G.U.X)
      (y % ipYs d ^ r / G.V.X ^ l % G.V.X) (z % ipZs d ^ r / G.W.R ^ l % G.W.R) =
      ∏ i ∈ range r, ipnBlk d (fun i => Φ.getD i 0) (x / ipXs d ^ i % ipXs d)
        (y / ipYs d ^ i % ipYs d) (z / ipZs d ^ i % ipZs d) :=
    prod_congr rfl fun i hi => by
      rw [hGU, hGV, hGW, ip_digit_lo _ _ _ _ (mem_range.1 hi), ip_digit_lo _ _ _ _ (mem_range.1 hi),
        ip_digit_lo _ _ _ _ (mem_range.1 hi)]
      rfl
  rw [hlo, mul_comm]
  congr 1
  have hx' := ip_div_lt hx hX
  have hy' := ip_div_lt hy hY
  have hz' := ip_div_lt hz hZ
  rcases Nat.eq_zero_or_pos q with hq | hq
  · subst hq
    simp only [zero_mul, Nat.lt_one_iff, pow_zero] at hx' hy' hz'
    simp [ppT3, hx', hy', hz']
  obtain ⟨hU, hV, hW, hT⟩ := hF hq
  have hU1 : 1 ≤ F.U.X := hU ▸ Nat.one_le_pow _ _ hX
  have hV1 : 1 ≤ F.V.X := hV ▸ Nat.one_le_pow _ _ hY
  have hW1 : 1 ≤ F.W.R := hW ▸ Nat.one_le_pow _ _ hZ
  rw [ppT3_rep F hU1 hV1 hW1, if_pos ⟨by rw [hU, ← pow_mul, mul_comm]; exact hx',
    by rw [hV, ← pow_mul, mul_comm]; exact hy', by rw [hW, ← pow_mul, mul_comm]; exact hz'⟩,
    ip_prod_range_mul]
  refine prod_congr rfl fun l _ => ?_
  rw [hT, hU, hV, hW]
  unfold ipPowT
  refine prod_congr rfl fun j hj => ?_
  rw [ipBlockT_eq_nBlk, ip_digit_pow _ _ _ _ _ (mem_range.1 hj),
    ip_digit_pow _ _ _ _ _ (mem_range.1 hj), ip_digit_pow _ _ _ _ _ (mem_range.1 hj),
    ip_digit_hi, ip_digit_hi, ip_digit_hi]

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
# IP-N: position tables of the task's `t`-tuples and the kernel at positions

The table `TX` maps the task index `((ab·AC^t + ac)·ACU^t + acu)·ABU^t + abu` to the base-`Xs`
number whose digit `l` is the block index of the digits `l` of the four tuples.
-/

namespace APSPResearch
namespace Modular

open Finset

section
variable (d : ShareDims) (t : ℕ)

def ipVsTX : List (ℕ × ℕ × ℕ × ℕ) :=
  [(d.ABU, ipXs d, 1, t), (d.ACU, ipXs d, d.ABU, t), (d.AC, ipXs d, d.ACU * d.ABU, t),
   (d.AB, ipXs d, d.AC * d.ACU * d.ABU, t)]
def ipVsTY : List (ℕ × ℕ × ℕ × ℕ) :=
  [(d.ABU, ipYs d, 1, t), (d.AB, ipYs d, d.ABU, t), (d.BC, ipYs d, d.AB * d.ABU, t)]
def ipVsTZ : List (ℕ × ℕ × ℕ × ℕ) :=
  [(d.CU, ipZs d, 1, t), (d.ACU, ipZs d, d.CU, t), (d.AC, ipZs d, d.ACU * d.CU, t),
   (d.BC, ipZs d, d.AC * d.ACU * d.CU, t)]

/-- Positions of tuples. -/
def ipPX (ab ac acu abu : ℕ) : ℕ :=
  ∑ l ∈ range t, ipXb d (ab / d.AB ^ l % d.AB) (ac / d.AC ^ l % d.AC) (acu / d.ACU ^ l % d.ACU)
    (abu / d.ABU ^ l % d.ABU) * ipXs d ^ l
def ipPY (bc ab abu : ℕ) : ℕ :=
  ∑ l ∈ range t, ipYb d (bc / d.BC ^ l % d.BC) (ab / d.AB ^ l % d.AB) (abu / d.ABU ^ l % d.ABU) *
    ipYs d ^ l
def ipPZ (bc ac acu cu : ℕ) : ℕ :=
  ∑ l ∈ range t, ipZb d (bc / d.BC ^ l % d.BC) (ac / d.AC ^ l % d.AC) (acu / d.ACU ^ l % d.ACU)
    (cu / d.CU ^ l % d.CU) * ipZs d ^ l

theorem ipTX_val {ab ac acu abu : ℕ} (hab : ab < d.AB ^ t) (hac : ac < d.AC ^ t)
    (hacu : acu < d.ACU ^ t) (habu : abu < d.ABU ^ t) :
    ipExtF (ipVsTX d t) (fun _ => 0) 1 (((ab * d.AC ^ t + ac) * d.ACU ^ t + acu) * d.ABU ^ t + abu)
      = ipPX d t ab ac acu abu := by
  rw [ipExtF_eq _ _ _ _ fun _ => rfl]
  simp only [ipVsTX, ipXn, one_mul, Nat.div_one, ← Nat.div_div_eq_div_mul, ip_pdiv habu,
    ip_pmod habu, ip_pdiv hacu, ip_pmod hacu, ip_pdiv hac, ip_pmod hac, Nat.mod_eq_of_lt hab,
    Nat.mod_one, zero_add, add_zero]
  unfold ppSpread ipPX ipXb
  rw [← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun l _ => ?_
  ring

theorem ipTY_val {bc ab abu : ℕ} (hbc : bc < d.BC ^ t) (hab : ab < d.AB ^ t)
    (habu : abu < d.ABU ^ t) :
    ipExtF (ipVsTY d t) (fun _ => 0) 1 ((bc * d.AB ^ t + ab) * d.ABU ^ t + abu) =
      ipPY d t bc ab abu := by
  rw [ipExtF_eq _ _ _ _ fun _ => rfl]
  simp only [ipVsTY, ipXn, one_mul, Nat.div_one, ← Nat.div_div_eq_div_mul, ip_pdiv habu,
    ip_pmod habu, ip_pdiv hab, ip_pmod hab, Nat.mod_eq_of_lt hbc, Nat.mod_one, zero_add, add_zero]
  unfold ppSpread ipPY ipYb
  rw [← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun l _ => ?_
  ring

theorem ipTZ_val {bc ac acu cu : ℕ} (hbc : bc < d.BC ^ t) (hac : ac < d.AC ^ t)
    (hacu : acu < d.ACU ^ t) (hcu : cu < d.CU ^ t) :
    ipExtF (ipVsTZ d t) (fun _ => 0) 1 (((bc * d.AC ^ t + ac) * d.ACU ^ t + acu) * d.CU ^ t + cu)
      = ipPZ d t bc ac acu cu := by
  rw [ipExtF_eq _ _ _ _ fun _ => rfl]
  simp only [ipVsTZ, ipXn, one_mul, Nat.div_one, ← Nat.div_div_eq_div_mul, ip_pdiv hcu,
    ip_pmod hcu, ip_pdiv hacu, ip_pmod hacu, ip_pdiv hac, ip_pmod hac, Nat.mod_eq_of_lt hbc,
    Nat.mod_one, zero_add, add_zero]
  unfold ppSpread ipPZ ipZb
  rw [← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun l _ => ?_
  ring

variable {d}
variable (hd : IpnPos d)
include hd

theorem ipPX_lt (ab ac acu abu : ℕ) : ipPX d t ab ac acu abu < ipXs d ^ t := by
  obtain ⟨p1, p2, p3, p4, p5, p6⟩ := hd
  exact ppDig_sum_lt _ fun l _ => ipXb_lt d (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega))
    (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega))

theorem ipPY_lt (bc ab abu : ℕ) : ipPY d t bc ab abu < ipYs d ^ t := by
  obtain ⟨p1, p2, p3, p4, p5, p6⟩ := hd
  exact ppDig_sum_lt _ fun l _ => ipYb_lt d (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega))
    (Nat.mod_lt _ (by omega))

theorem ipPZ_lt (bc ac acu cu : ℕ) : ipPZ d t bc ac acu cu < ipZs d ^ t := by
  obtain ⟨p1, p2, p3, p4, p5, p6⟩ := hd
  exact ppDig_sum_lt _ fun l _ => ipZb_lt d (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega))
    (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega))

theorem ipPX_dig (ab ac acu abu : ℕ) {l : ℕ} (hl : l < t) :
    ipPX d t ab ac acu abu / ipXs d ^ l % ipXs d =
      ipXb d (ab / d.AB ^ l % d.AB) (ac / d.AC ^ l % d.AC) (acu / d.ACU ^ l % d.ACU)
        (abu / d.ABU ^ l % d.ABU) := by
  obtain ⟨p1, p2, p3, p4, p5, p6⟩ := hd
  exact ppDig_sum_digit _ (fun l _ => ipXb_lt d (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega))
    (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega))) l hl

theorem ipPY_dig (bc ab abu : ℕ) {l : ℕ} (hl : l < t) :
    ipPY d t bc ab abu / ipYs d ^ l % ipYs d =
      ipYb d (bc / d.BC ^ l % d.BC) (ab / d.AB ^ l % d.AB) (abu / d.ABU ^ l % d.ABU) := by
  obtain ⟨p1, p2, p3, p4, p5, p6⟩ := hd
  exact ppDig_sum_digit _ (fun l _ => ipYb_lt d (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega))
    (Nat.mod_lt _ (by omega))) l hl

theorem ipPZ_dig (bc ac acu cu : ℕ) {l : ℕ} (hl : l < t) :
    ipPZ d t bc ac acu cu / ipZs d ^ l % ipZs d =
      ipZb d (bc / d.BC ^ l % d.BC) (ac / d.AC ^ l % d.AC) (acu / d.ACU ^ l % d.ACU)
        (cu / d.CU ^ l % d.CU) := by
  obtain ⟨p1, p2, p3, p4, p5, p6⟩ := hd
  exact ppDig_sum_digit _ (fun l _ => ipZb_lt d (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega))
    (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega))) l hl

/-- **The kernel at positions.** -/
theorem ipPowN_pos (φ : ℕ → ℤ) {ab ac acu abu bc' ab' abu' bc ac' acu' cu : ℕ}
    (hab : ab < d.AB ^ t) (hac : ac < d.AC ^ t) (hacu : acu < d.ACU ^ t) (habu : abu < d.ABU ^ t)
    (hbc' : bc' < d.BC ^ t) (hab' : ab' < d.AB ^ t) (habu' : abu' < d.ABU ^ t)
    (hbc : bc < d.BC ^ t) (hac' : ac' < d.AC ^ t) (hacu' : acu' < d.ACU ^ t) :
    ipPowN d φ t (ipPX d t ab ac acu abu) (ipPY d t bc' ab' abu') (ipPZ d t bc ac' acu' cu) =
      if ab = ab' ∧ ac = ac' ∧ bc' = bc ∧ acu = acu' ∧ abu = abu' then
        ∏ l ∈ range t, φ ((acu / d.ACU ^ l % d.ACU * d.ABU + abu / d.ABU ^ l % d.ABU) * d.CU +
          cu / d.CU ^ l % d.CU)
      else 0 := by
  have hd' := hd
  obtain ⟨p1, p2, p3, p4, p5, p6⟩ := hd'
  unfold ipPowN
  rw [prod_congr rfl fun l hl => by
    rw [ipPX_dig t hd _ _ _ _ (mem_range.1 hl), ipPY_dig t hd _ _ _ (mem_range.1 hl),
      ipPZ_dig t hd _ _ _ _ (mem_range.1 hl),
      ipnBlk_enc d φ (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega))
        (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega))
        (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega))]]
  rw [prod_ite_zero]
  congr 1
  simp only [mem_range]
  apply propext
  rw [← ppDig_eq_iff hab hab', ← ppDig_eq_iff hac hac', ← ppDig_eq_iff hbc' hbc,
    ← ppDig_eq_iff hacu hacu', ← ppDig_eq_iff habu habu']
  constructor
  · intro h
    exact ⟨fun l hl => (h l hl).1, fun l hl => (h l hl).2.1, fun l hl => (h l hl).2.2.1,
      fun l hl => (h l hl).2.2.2.1, fun l hl => (h l hl).2.2.2.2⟩
  · rintro ⟨h1, h2, h3, h4, h5⟩ l hl
    exact ⟨h1 l hl, h2 l hl, h3 l hl, h4 l hl, h5 l hl⟩

end

end Modular
end APSPResearch

end
end

section

@[expose] public section


/-!
# IP-N: the core, phase 3a (address and position tables, scratch local 65)
-/

namespace APSPResearch
namespace Modular

open Light ThreeSumApsp

theorem ipn_tabThen {lim : Limits} {P : Program} {d : ℕ} (hp : P[4]? = some ipExtBody)
    (L : List ℤ) {eT : Expr} {T : ℕ} (z0 : ℤ) {μ : ℕ → ℤ} {rest : Stmt} {Tt : ℕ}
    {Q : State → Prop}
    (heT : ∀ (z : ℤ) (μ' : ℕ → ℤ), eT.Safe lim ⟨frame (L ++ [z]), μ'⟩ ∧
      eT.val ⟨frame (L ++ [z]), μ'⟩ = T ∧ eT.cost ≤ 20)
    (ds : List (Expr × Expr × Expr × Expr)) (vs : List (ℕ × ℕ × ℕ × ℕ))
    (h2 : List.Forall₂ (IpChainVals lim L) ds vs) (hb : ∀ q ∈ vs, 1 ≤ q.1)
    (hW : ((ipTabW vs : ℕ) : ℤ) ≤ lim.word) (hsp : T + ipExtSz vs 1 ≤ lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hd : d < lim.depth) (hT : ipTabTime vs ≤ Tt)
    (h : ∀ μ', (∀ i < ipExtSz vs 1, μ' (T + i) = (ipExtF vs (fun _ => 0) 1 i : ℤ)) →
      SameOutside μ μ' T (ipExtSz vs 1) →
      Ends lim P d rest ⟨frame (L ++ [(ipExtSz vs 1 : ℤ)]), μ'⟩ (Tt - ipTabTime vs) Q) :
    Ends lim P d (ipTab L.length eT ds ;; rest) ⟨frame (L ++ [z0]), μ⟩ Tt Q :=
  Ends.next _ ((ipTab_ends hp L z0 heT ds vs h2 hb hW hsp hsw hd).mono le_rfl
    fun _ ⟨μ', e, h1, h3⟩ => e ▸ h μ' h1 h3) hT

namespace IpCA
variable (A : IpCA) (c : PpConv)

/-- The descriptor values of the eight tables. -/
def vsCol : List (ℕ × ℕ × ℕ × ℕ) := [(2 * c.b - 1, c.b, 1, A.m c)]

/-- The word need of phase 3a. -/
def W3 : ℕ :=
  ipTabW (ipVsAU A.d) + ipTabW (ipVsAV A.d) + ipTabW (ipVsAW A.d) + ipTabW (ipVsPW A.d) +
    ipTabW (ipVsTX A.d A.t) + ipTabW (ipVsTY A.d A.t) + ipTabW (ipVsTZ A.d A.t) +
    ipTabW (A.vsCol c)

def T3 : ℕ :=
  ipTabTime (ipVsAU A.d) + ipTabTime (ipVsAV A.d) + ipTabTime (ipVsAW A.d) +
    ipTabTime (ipVsPW A.d) + ipTabTime (ipVsTX A.d A.t) + ipTabTime (ipVsTY A.d A.t) +
    ipTabTime (ipVsTZ A.d A.t) + ipTabTime (A.vsCol c)

end IpCA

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
# IP-N: correctness of the core's arithmetic (scatter, evaluate `F^q G^r Toom^m`, gather)
-/

namespace APSPResearch
namespace Modular

open Finset

/-- The level list of the core. -/
def ipFs (d : ShareDims) (φ : ℕ → ℤ) (F : PpFormula) (q r : ℕ) (c : PpConv) (m : ℕ) :
    List PpFormula :=
  List.replicate q F ++ List.replicate r (ipGF d φ) ++ List.replicate m (ppToomF c)

def ipTXf (d : ShareDims) (t : ℕ) : ℕ → ℕ := ipExtF (ipVsTX d t) (fun _ => 0) 1
def ipTYf (d : ShareDims) (t : ℕ) : ℕ → ℕ := ipExtF (ipVsTY d t) (fun _ => 0) 1
def ipTZf (d : ShareDims) (t : ℕ) : ℕ → ℕ := ipExtF (ipVsTZ d t) (fun _ => 0) 1

theorem ipTXf_zero (d : ShareDims) (t : ℕ) : ipTXf d t 0 = 0 := by
  rw [ipTXf, ipExtF_eq _ _ _ _ fun _ => rfl]; simp [ipVsTX, ipXn, ppSpread]
theorem ipTYf_zero (d : ShareDims) (t : ℕ) : ipTYf d t 0 = 0 := by
  rw [ipTYf, ipExtF_eq _ _ _ _ fun _ => rfl]; simp [ipVsTY, ipXn, ppSpread]
theorem ipTZf_zero (d : ShareDims) (t : ℕ) : ipTZf d t 0 = 0 := by
  rw [ipTZf, ipExtF_eq _ _ _ _ fun _ => rfl]; simp [ipVsTZ, ipXn, ppSpread]

theorem ip_sum3 {M : Type*} [AddCommMonoid M] (a b c : ℕ) (f : ℕ → M) :
    ∑ i ∈ range (a * b * c), f i =
      ∑ x ∈ range a, ∑ y ∈ range b, ∑ z ∈ range c, f ((x * b + y) * c + z) := by
  rw [ip_sum_range_mul]
  refine (sum_congr rfl fun l _ => rfl).trans ?_
  rw [ip_sum_range_mul]

theorem ip_sum4 {M : Type*} [AddCommMonoid M] (a b c e : ℕ) (f : ℕ → M) :
    ∑ i ∈ range (a * b * c * e), f i =
      ∑ x ∈ range a, ∑ y ∈ range b, ∑ z ∈ range c, ∑ w ∈ range e,
        f (((x * b + y) * c + z) * e + w) := by
  rw [ip_sum_range_mul, ip_sum3]

/-- The inner collapse (fixed `X` tuple and `e₁`). -/
theorem ip_inner {nBC nAB nABU L : ℕ} {ab ac acu abu ac0 acu0 bc0 e e₁ : ℕ} (h3 : bc0 < nBC)
    (hab : ab < nAB) (habu : abu < nABU) (Ph : ℤ) (B : ℕ → ℕ → ℕ → ℕ → ℤ) :
    ∑ bc' ∈ range nBC, ∑ ab' ∈ range nAB, ∑ abu' ∈ range nABU, ∑ e₂ ∈ range L,
      (if ab = ab' ∧ ac = ac0 ∧ bc' = bc0 ∧ acu = acu0 ∧ abu = abu' then Ph else 0) *
        (if e₁ + e₂ = e then 1 else 0) * B bc' ab' abu' e₂ =
      if ac = ac0 ∧ acu = acu0 then
        Ph * (if e₁ ≤ e ∧ e - e₁ < L then B bc0 ab abu (e - e₁) else 0) else 0 := by
  by_cases hc : ac = ac0 ∧ acu = acu0
  · rw [if_pos hc]
    obtain ⟨rfl, rfl⟩ := hc
    rw [sum_eq_single_of_mem bc0 (mem_range.2 h3) fun bc' _ hne => by simp [hne]]
    rw [sum_eq_single_of_mem ab (mem_range.2 hab) fun ab' _ hne => by simp [Ne.symm hne]]
    rw [sum_eq_single_of_mem abu (mem_range.2 habu) fun abu' _ hne => by simp [Ne.symm hne]]
    simp only [and_self, if_true, true_and]
    by_cases he : e₁ ≤ e ∧ e - e₁ < L
    · rw [if_pos he, sum_eq_single_of_mem (e - e₁) (mem_range.2 he.2) fun e₂ _ hne => by
        rw [if_neg (by omega)]; ring]
      rw [if_pos (by omega)]; ring
    · rw [if_neg he, mul_zero]
      refine sum_eq_zero fun e₂ he₂ => ?_
      rw [if_neg (by have := mem_range.1 he₂; omega)]; ring
  · rw [if_neg hc]
    refine sum_eq_zero fun bc' _ => sum_eq_zero fun ab' _ => sum_eq_zero fun abu' _ =>
      sum_eq_zero fun e₂ _ => ?_
    rw [if_neg (by tauto)]; ring

/-- **The collapse.** -/
theorem ip_collapse {nAB nAC nACU nABU nBC L : ℕ} {ac0 acu0 bc0 e : ℕ} (h1 : ac0 < nAC)
    (h2 : acu0 < nACU) (h3 : bc0 < nBC) (Ph : ℕ → ℕ → ℤ) (A : ℕ → ℕ → ℕ → ℕ → ℕ → ℤ)
    (B : ℕ → ℕ → ℕ → ℕ → ℤ) :
    ∑ ab ∈ range nAB, ∑ ac ∈ range nAC, ∑ acu ∈ range nACU, ∑ abu ∈ range nABU,
      ∑ e₁ ∈ range L,
        (∑ bc' ∈ range nBC, ∑ ab' ∈ range nAB, ∑ abu' ∈ range nABU, ∑ e₂ ∈ range L,
          (if ab = ab' ∧ ac = ac0 ∧ bc' = bc0 ∧ acu = acu0 ∧ abu = abu' then Ph acu abu else 0) *
            (if e₁ + e₂ = e then 1 else 0) * B bc' ab' abu' e₂) * A ab ac acu abu e₁ =
      ∑ ab ∈ range nAB, ∑ abu ∈ range nABU, Ph acu0 abu *
        ∑ e₁ ∈ range L, if e₁ ≤ e ∧ e - e₁ < L then
          A ab ac0 acu0 abu e₁ * B bc0 ab abu (e - e₁) else 0 := by
  refine sum_congr rfl fun ab hab => ?_
  rw [sum_congr rfl fun ac _ => sum_congr rfl fun acu _ => sum_congr rfl fun abu habu =>
    sum_congr rfl fun e₁ _ => by
      rw [ip_inner h3 (mem_range.1 hab) (mem_range.1 habu) (Ph acu abu) B]]
  rw [sum_eq_single_of_mem ac0 (mem_range.2 h1) fun ac _ hne => by simp [hne]]
  rw [sum_eq_single_of_mem acu0 (mem_range.2 h2) fun acu _ hne => by simp [hne]]
  refine sum_congr rfl fun abu _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun e₁ _ => ?_
  simp only [and_self, if_true]
  split_ifs <;> ring

section
variable {d : ShareDims} (hd : IpnPos d)
include hd

theorem ipTX_dec (t i : ℕ) (hi : i < d.AB ^ t * d.AC ^ t * d.ACU ^ t * d.ABU ^ t) :
    ipTXf d t i < ipXs d ^ t := by
  obtain ⟨p1, p2, p3, p4, p5, p6⟩ := hd
  have hp : ∀ D, 1 ≤ D → 0 < D ^ t := fun D h => pow_pos (by omega) _
  rw [ipTXf, ← Nat.div_add_mod' i (d.ABU ^ t), ← Nat.div_add_mod' (i / d.ABU ^ t) (d.ACU ^ t),
    ← Nat.div_add_mod' (i / d.ABU ^ t / d.ACU ^ t) (d.AC ^ t)]
  rw [ipTX_val d t ?_ (Nat.mod_lt _ (hp _ p3)) (Nat.mod_lt _ (hp _ p4)) (Nat.mod_lt _ (hp _ p5))]
  · exact ipPX_lt t ⟨p1, p2, p3, p4, p5, p6⟩ _ _ _ _
  · apply Nat.div_lt_of_lt_mul; apply Nat.div_lt_of_lt_mul; apply Nat.div_lt_of_lt_mul
    calc i < d.AB ^ t * d.AC ^ t * d.ACU ^ t * d.ABU ^ t := hi
      _ = _ := by ring

theorem ipTY_dec (t i : ℕ) (hi : i < d.BC ^ t * d.AB ^ t * d.ABU ^ t) :
    ipTYf d t i < ipYs d ^ t := by
  obtain ⟨p1, p2, p3, p4, p5, p6⟩ := hd
  have hp : ∀ D, 1 ≤ D → 0 < D ^ t := fun D h => pow_pos (by omega) _
  rw [ipTYf, ← Nat.div_add_mod' i (d.ABU ^ t), ← Nat.div_add_mod' (i / d.ABU ^ t) (d.AB ^ t)]
  rw [ipTY_val d t ?_ (Nat.mod_lt _ (hp _ p2)) (Nat.mod_lt _ (hp _ p5))]
  · exact ipPY_lt t ⟨p1, p2, p3, p4, p5, p6⟩ _ _ _
  · apply Nat.div_lt_of_lt_mul; apply Nat.div_lt_of_lt_mul
    calc i < d.BC ^ t * d.AB ^ t * d.ABU ^ t := hi
      _ = _ := by ring

theorem ipTZ_dec (t i : ℕ) (hi : i < d.BC ^ t * d.AC ^ t * d.ACU ^ t * d.CU ^ t) :
    ipTZf d t i < ipZs d ^ t := by
  obtain ⟨p1, p2, p3, p4, p5, p6⟩ := hd
  have hp : ∀ D, 1 ≤ D → 0 < D ^ t := fun D h => pow_pos (by omega) _
  rw [ipTZf, ← Nat.div_add_mod' i (d.CU ^ t), ← Nat.div_add_mod' (i / d.CU ^ t) (d.ACU ^ t),
    ← Nat.div_add_mod' (i / d.CU ^ t / d.ACU ^ t) (d.AC ^ t)]
  rw [ipTZ_val d t ?_ (Nat.mod_lt _ (hp _ p3)) (Nat.mod_lt _ (hp _ p4)) (Nat.mod_lt _ (hp _ p6))]
  · exact ipPZ_lt t ⟨p1, p2, p3, p4, p5, p6⟩ _ _ _ _
  · apply Nat.div_lt_of_lt_mul; apply Nat.div_lt_of_lt_mul; apply Nat.div_lt_of_lt_mul
    calc i < d.BC ^ t * d.AC ^ t * d.ACU ^ t * d.CU ^ t := hi
      _ = _ := by ring

end

/-- The hypotheses on the entry formula (only used when `q ≥ 1`). -/
def IpFHyp (d : ShareDims) (Φ : List ℤ) (F : PpFormula) (q s : ℕ) : Prop :=
  1 ≤ q → F.Ok ∧ F.U.X = ipXs d ^ s ∧ F.V.X = ipYs d ^ s ∧ F.W.R = ipZs d ^ s ∧
    F.T = ipPowT d Φ s

theorem ipF_dims {d : ShareDims} {Φ : List ℤ} {F : PpFormula} {q s : ℕ} (hF : IpFHyp d Φ F q s) :
    F.U.X ^ q = ipXs d ^ (s * q) ∧ F.V.X ^ q = ipYs d ^ (s * q) ∧
      F.W.R ^ q = ipZs d ^ (s * q) := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · simp
  · obtain ⟨-, hU, hV, hW, -⟩ := hF hq
    rw [hU, hV, hW, ← pow_mul, ← pow_mul, ← pow_mul]
    exact ⟨rfl, rfl, rfl⟩

set_option maxHeartbeats 2000000 in
/-- **Core correctness.** -/
theorem ipCore_correct {d : ShareDims} (hd : IpnPos d) (x : IncProdInst) (hxd : x.d = d)
    (F : PpFormula) (q s r : ℕ) (ht : x.t = q * s + r) (hF : IpFHyp d x.Φ F q s)
    (c : PpConv) (m : ℕ) (hL : x.L ≤ c.b ^ m) (hL1 : 1 ≤ x.L)
    (j e : ℕ) (hj : j < x.nBC * x.nAC * x.nACU * x.nCU) (he : e < 2 * x.L - 1) :
    ppGather (ipTZf d x.t) (ipTZf d x.t) (ppSpread (2 * c.b - 1) c.b 1 m) ((2 * c.b - 1) ^ m)
      (ppEvalOut ((ipFs d (fun i => x.Φ.getD i 0) F q r c m).map PpFormula.U)
        ((ipFs d (fun i => x.Φ.getD i 0) F q r c m).map PpFormula.V)
        ((ipFs d (fun i => x.Φ.getD i 0) F q r c m).map PpFormula.W)
        (ppScatter (x.nAB * x.nAC * x.nACU * x.nABU) 1 x.L (ipTXf d x.t) (ipTXf d x.t) (c.b ^ m)
          fun i => x.X.getD i 0)
        (ppScatter (x.nBC * x.nAB * x.nABU) 1 x.L (ipTYf d x.t) (ipTYf d x.t) (c.b ^ m)
          fun i => x.Y.getD i 0)) j 0 e =
      F.s ^ q * c.scale ^ m * incProdCoeff x (j / x.nCU / x.nACU / x.nAC)
        (j / x.nCU / x.nACU % x.nAC) (j / x.nCU % x.nACU) (j % x.nCU) e := by
  subst hxd
  set d := x.d
  set t := x.t
  have hd' := hd
  obtain ⟨p1, p2, p3, p4, p5, p6⟩ := hd'
  have hb := c.two_le
  have hX := ipXs_pos hd; have hY := ipYs_pos hd; have hZ := ipZs_pos hd
  set φ : ℕ → ℤ := fun i => x.Φ.getD i 0
  set G := ipGF d φ
  set FG := List.replicate q F ++ List.replicate r G
  set Fs := ipFs d φ F q r c m with hFs
  have hFs' : Fs = FG ++ List.replicate m (ppToomF c) := rfl
  have hp : ∀ D, 1 ≤ D → 0 < D ^ t := fun D h => pow_pos (by omega) _
  have hbm : 0 < c.b ^ m := pow_pos (by omega) _
  have hFm : 0 < (2 * c.b - 1) ^ m := pow_pos (by omega) _
  obtain ⟨hFU, hFV, hFW⟩ := ipF_dims hF
  -- sizes
  have hTX : ppTX Fs = ipXs d ^ t * c.b ^ m := by
    rw [hFs', ppTX_append, ppTX_append, ppTX_rep, ppTX_rep, ppTX_rep, hFU, ht,
      show (ppToomF c).U.X = c.b from rfl, show G.U.X = ipXs d from rfl, ← pow_add, mul_comm s q]
  have hTY : ppTY Fs = ipYs d ^ t * c.b ^ m := by
    rw [hFs', ppTY_append, ppTY_append, ppTY_rep, ppTY_rep, ppTY_rep, hFV, ht,
      show (ppToomF c).V.X = c.b from rfl, show G.V.X = ipYs d from rfl, ← pow_add, mul_comm s q]
  have hTZ : ppTZ Fs = ipZs d ^ t * (2 * c.b - 1) ^ m := by
    rw [hFs', ppTZ_append, ppTZ_append, ppTZ_rep, ppTZ_rep, ppTZ_rep, hFW, ht,
      show (ppToomF c).W.R = (2 * c.b - 1) from rfl, show G.W.R = ipZs d from rfl, ← pow_add, mul_comm s q]
  have hOk : ∀ f ∈ Fs, f.Ok := by
    intro f hf
    rcases List.mem_append.1 hf with h | h
    · rcases List.mem_append.1 h with h | h
      · have hq : 1 ≤ q := by
          rcases q with _ | q
          · simp at h
          · omega
        rw [List.eq_of_mem_replicate h]; exact (hF hq).1
      · rw [List.eq_of_mem_replicate h]; exact ipGF_ok d φ
    · rw [List.eq_of_mem_replicate h]; exact ppToomF_ok c
  have hsc : (Fs.map PpFormula.s).prod = F.s ^ q * c.scale ^ m := by
    simp [hFs, ipFs, List.map_replicate, List.prod_replicate, G, ipGF, ppToomF]
  -- the output tuple
  set bc0 := j / x.nCU / x.nACU / x.nAC
  set ac0 := j / x.nCU / x.nACU % x.nAC
  set acu0 := j / x.nCU % x.nACU
  set cu0 := j % x.nCU
  have hbc0 : bc0 < d.BC ^ t := by
    apply Nat.div_lt_of_lt_mul; apply Nat.div_lt_of_lt_mul; apply Nat.div_lt_of_lt_mul
    calc j < x.nBC * x.nAC * x.nACU * x.nCU := hj
      _ = _ := by simp only [IncProdInst.nBC, IncProdInst.nAC, IncProdInst.nACU, IncProdInst.nCU]; ring
  have hac0 : ac0 < d.AC ^ t := Nat.mod_lt _ (hp _ p3)
  have hacu0 : acu0 < d.ACU ^ t := Nat.mod_lt _ (hp _ p4)
  have hcu0 : cu0 < d.CU ^ t := Nat.mod_lt _ (hp _ p6)
  have hjz : ipTZf d t j = ipPZ d t bc0 ac0 acu0 cu0 := by
    rw [← ipTZ_val d t hbc0 hac0 hacu0 hcu0]
    congr 1
    simp only [bc0, ac0, acu0, cu0, IncProdInst.nAC, IncProdInst.nACU, IncProdInst.nCU]
    rw [Nat.div_add_mod', Nat.div_add_mod', Nat.div_add_mod']
  set pz := ipPZ d t bc0 ac0 acu0 cu0
  have hpz : pz < ipZs d ^ t := ipPZ_lt t hd _ _ _ _
  -- the evaluator through the bilinear identity
  have hres : ∀ g < (2 * c.b - 1) ^ m, ∀ A' B' : ℕ → ℤ,
      ppEvalOut (Fs.map PpFormula.U) (Fs.map PpFormula.V) (Fs.map PpFormula.W) A' B'
        (pz * (2 * c.b - 1) ^ m + g) =
      (F.s ^ q * c.scale ^ m) * ∑ x' ∈ range (ppTX Fs), ∑ y' ∈ range (ppTY Fs),
        ppT3 Fs x' y' (pz * (2 * c.b - 1) ^ m + g) * A' x' * B' y' := by
    intro g hg A' B'
    have hz : pz * (2 * c.b - 1) ^ m + g < ppRs (Fs.map PpFormula.W) := by
      change _ < ppTZ Fs
      rw [hTZ]
      exact ppPosLt hpz hg le_rfl
    rw [ppEvalOut_bilinear_done Fs hOk _ _ _ hz, hsc]
    try rfl
  -- the kernel
  have hK : ∀ i' < x.nAB * x.nAC * x.nACU * x.nABU, ∀ e₁ < x.L,
      ∀ k' < x.nBC * x.nAB * x.nABU, ∀ e₂ < x.L,
      ∑ g ∈ range ((2 * c.b - 1) ^ m), (if ppSpread (2 * c.b - 1) c.b 1 m g = e then
        ppT3 Fs (ipTXf d t i' * c.b ^ m + e₁) (ipTYf d t k' * c.b ^ m + e₂)
          (pz * (2 * c.b - 1) ^ m + g) else 0) =
        ipPowN d φ t (ipTXf d t i') (ipTYf d t k') pz * (if e₁ + e₂ = e then 1 else 0) := by
    intro i' hi' e₁ he₁ k' hk' e₂ he₂
    have he₁' : e₁ < c.b ^ m := by omega
    have he₂' : e₂ < c.b ^ m := by omega
    have hTpos : PpFPos (List.replicate m (ppToomF c)) := by
      intro f hf; rw [List.eq_of_mem_replicate hf]
      exact ⟨show 1 ≤ c.b by omega, show 1 ≤ c.b by omega, show 1 ≤ 2 * c.b - 1 by omega⟩
    rw [sum_congr rfl fun g hg => by
      rw [hFs', ppT3_append _ _ hTpos, ppTX_rep, ppTY_rep, ppTZ_rep,
        show (ppToomF c).U.X = c.b from rfl, show (ppToomF c).V.X = c.b from rfl,
        show (ppToomF c).W.R = 2 * c.b - 1 from rfl,
        ppPairDiv he₁', ppPairMod he₁', ppPairDiv he₂', ppPairMod he₂',
        ppPairDiv (mem_range.1 hg), ppPairMod (mem_range.1 hg)]]
    have hxt : ipTXf d t i' < ipXs d ^ (q * s + r) := ht ▸ ipTX_dec hd t i' (by
      simpa [IncProdInst.nAB, IncProdInst.nAC, IncProdInst.nACU, IncProdInst.nABU] using hi')
    have hyt : ipTYf d t k' < ipYs d ^ (q * s + r) := ht ▸ ipTY_dec hd t k' (by
      simpa [IncProdInst.nBC, IncProdInst.nAB, IncProdInst.nABU] using hk')
    have hzt : pz < ipZs d ^ (q * s + r) := ht ▸ hpz
    rw [ipT3_pow hd x.Φ F q s r (fun hq => (hF hq).2) hxt hyt hzt, ← ht]
    rw [← ppToom_T3 c m e₁ e₂ e he₁' he₂', mul_sum]
    refine sum_congr rfl fun g _ => ?_
    split_ifs <;> first | rfl | (rw [mul_zero])
  -- assemble
  unfold ppGather
  rw [hjz, ipTZf_zero, add_zero]
  rw [sum_congr rfl fun g hg => by rw [hres g (mem_range.1 hg)]]
  refine (ppAssemble _ _ _ _ _ _ _ _ _).trans ?_
  refine congrArg (fun u : ℤ => F.s ^ q * c.scale ^ m * u) ?_
  rw [ppScatter_sum (X := ppTX Fs)]
  swap
  · intro i' hi' k hk e₁ he₁
    rw [hTX]
    have hk0 : k = 0 := by omega
    subst hk0
    rw [ipTXf_zero, add_zero]
    exact ppPosLt (ipTX_dec hd t i' (by
      simpa [IncProdInst.nAB, IncProdInst.nAC, IncProdInst.nACU, IncProdInst.nABU] using hi'))
      he₁ hL
  simp only [sum_range_one, mul_one, add_zero, ipTXf_zero]
  rw [sum_congr rfl fun i' hi' => sum_congr rfl fun e₁ he₁ => by
    rw [ppScatter_sum (X := ppTY Fs) _ _ _ _ _ _ _ _ (fun k' hk' k hk e₂ he₂ => by
      rw [hTY]
      have hk0 : k = 0 := by omega
      subst hk0
      rw [ipTYf_zero, add_zero]
      exact ppPosLt (ipTY_dec hd t k' (by
        simpa [IncProdInst.nBC, IncProdInst.nAB, IncProdInst.nABU] using hk')) he₂ hL)]]
  simp only [sum_range_one, mul_one, add_zero, ipTYf_zero]
  rw [sum_congr rfl fun i' hi' => sum_congr rfl fun e₁ he₁ => by
    rw [sum_congr rfl fun k' hk' => sum_congr rfl fun e₂ he₂ => by
      rw [hK i' (mem_range.1 hi') e₁ (mem_range.1 he₁) k' (mem_range.1 hk') e₂ (mem_range.1 he₂)]]]
  -- reindex both sums by tuples and apply the kernel
  simp only [IncProdInst.nAB, IncProdInst.nAC, IncProdInst.nACU, IncProdInst.nABU,
    IncProdInst.nBC, IncProdInst.nCU] at hbc0 hac0 hacu0 hcu0 ⊢
  rw [ip_sum4]
  rw [sum_congr rfl fun ab hab => sum_congr rfl fun ac hac => sum_congr rfl fun acu hacu =>
    sum_congr rfl fun abu habu => sum_congr rfl fun e₁ he₁ => by
      simp only [ipTXf]
      rw [ipTX_val d t (mem_range.1 hab) (mem_range.1 hac) (mem_range.1 hacu)
        (mem_range.1 habu), ip_sum3, sum_congr rfl fun bc' hbc' => sum_congr rfl fun ab' hab' => sum_congr rfl
        fun abu' habu' => sum_congr rfl fun e₂ he₂ => by
          simp only [ipTYf]
          rw [ipTY_val d t (mem_range.1 hbc') (mem_range.1 hab') (mem_range.1 habu'),
            ipPowN_pos t hd φ (mem_range.1 hab) (mem_range.1 hac) (mem_range.1 hacu)
              (mem_range.1 habu) (mem_range.1 hbc') (mem_range.1 hab') (mem_range.1 habu')
              hbc0 hac0 hacu0]]]
  refine (ip_collapse hac0 hacu0 hbc0
    (fun acu abu => ∏ l ∈ range t, φ ((acu / d.ACU ^ l % d.ACU * d.ABU + abu / d.ABU ^ l % d.ABU)
      * d.CU + cu0 / d.CU ^ l % d.CU))
    (fun ab ac acu abu e₁ =>
      x.X.getD ((((ab * d.AC ^ t + ac) * d.ACU ^ t + acu) * d.ABU ^ t + abu) * x.L + e₁) 0)
    (fun bc ab abu e₂ => x.Y.getD (((bc * d.AB ^ t + ab) * d.ABU ^ t + abu) * x.L + e₂) 0)).trans ?_
  rfl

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
# IP-N: the core, phase 3a (address and position tables): descriptor values
-/

namespace APSPResearch
namespace Modular

open Light ThreeSumApsp

theorem ipn_tabW_ge (b m c n : ℕ) (vs : List (ℕ × ℕ × ℕ × ℕ)) (hb : 1 ≤ b) :
    b ≤ ipTabW ((b, m, c, n) :: vs) ∧ c ≤ ipTabW ((b, m, c, n) :: vs) ∧
      n ≤ ipTabW ((b, m, c, n) :: vs) ∧ ipTabW vs ≤ ipTabW ((b, m, c, n) :: vs) := by
  simp only [ipTabW]
  have h1 : 1 ≤ (m + 1) ^ n := Nat.one_le_pow _ _ (by omega)
  have h2 : c ≤ b * c * (m + 1) ^ n := by
    calc c ≤ b * c := Nat.le_mul_of_pos_left _ (by omega)
      _ ≤ _ := Nat.le_mul_of_pos_right _ (by omega)
  have h3 : b * c * (m + 1) ^ n ≤ (n + 1) * (b * c * (m + 1) ^ n) := Nat.le_mul_of_pos_left _ (by omega)
  omega

theorem ipn_tabW_mem : ∀ (vs : List (ℕ × ℕ × ℕ × ℕ)) (q : ℕ × ℕ × ℕ × ℕ), q ∈ vs → 1 ≤ q.1 →
    q.1 ≤ ipTabW vs ∧ q.2.2.1 ≤ ipTabW vs ∧ q.2.2.2 ≤ ipTabW vs
  | [], _, h, _ => by simp at h
  | (b, m, c, n) :: vs, q, h, hq => by
    rcases List.mem_cons.1 h with rfl | h
    · obtain ⟨a1, a2, a3, -⟩ := ipn_tabW_ge b m c n vs hq
      exact ⟨a1, a2, a3⟩
    · obtain ⟨a1, a2, a3⟩ := ipn_tabW_mem vs q h hq
      have : ipTabW vs ≤ ipTabW ((b, m, c, n) :: vs) := by simp only [ipTabW]; omega
      exact ⟨a1.trans this, a2.trans this, a3.trans this⟩

theorem ipn_tabW_w {lim : Limits} (vs : List (ℕ × ℕ × ℕ × ℕ)) (hw : ((ipTabW vs : ℕ) : ℤ) ≤ lim.word)
    (q : ℕ × ℕ × ℕ × ℕ) (h : q ∈ vs) (hq : 1 ≤ q.1) :
    ((q.1 : ℕ) : ℤ) ≤ lim.word ∧ ((q.2.2.1 : ℕ) : ℤ) ≤ lim.word ∧ ((q.2.2.2 : ℕ) : ℤ) ≤ lim.word := by
  obtain ⟨a1, a2, a3⟩ := ipn_tabW_mem vs q h hq
  exact ⟨le_trans (by exact_mod_cast a1) hw, le_trans (by exact_mod_cast a2) hw,
    le_trans (by exact_mod_cast a3) hw⟩

theorem ipn_L2_frame (A : IpCA) (c : PpConv) (z : ℤ) (i : ℕ) (hi : i < 65) :
    frame (A.L2 c ++ [z]) i = (A.L2 c).getD i 0 := by
  simp only [frame]; rw [List.getD_append _ _ _ _ (by rw [ipn_L2_len]; exact hi)]


theorem ipn_lm {a b : ℤ} (ha : 0 ≤ a) (hb : 1 ≤ b) : a ≤ a * b := le_mul_of_one_le_right ha hb

/-- Integer facts on the dimensions. -/
theorem ipn_zpos {d : ShareDims} (hpos : IpnPos d) :
    (1 : ℤ) ≤ d.BC ∧ (1 : ℤ) ≤ d.AB ∧ (1 : ℤ) ≤ d.AC ∧ (1 : ℤ) ≤ d.ACU ∧ (1 : ℤ) ≤ d.ABU ∧
      (1 : ℤ) ≤ d.CU ∧ (1 : ℤ) ≤ ipXs d ∧ (1 : ℤ) ≤ ipYs d ∧ (1 : ℤ) ≤ ipZs d := by
  obtain ⟨p1, p2, p3, p4, p5, p6⟩ := hpos
  have hX := ipXs_pos ⟨p1, p2, p3, p4, p5, p6⟩
  have hY := ipYs_pos ⟨p1, p2, p3, p4, p5, p6⟩
  have hZ := ipZs_pos ⟨p1, p2, p3, p4, p5, p6⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact_mod_cast (by assumption)

macro "ipn_cv_close" : tactic => `(tactic| (and_intros <;>
  (try rw [abs_of_nonneg (by positivity)]) <;> first | assumption | linarith))

theorem ipn_cv_AU {lim : Limits} (A : IpCA) (c : PpConv) (hpos : IpnPos A.d)
    (hw : ((ipTabW (ipVsAU A.d) : ℕ) : ℤ) ≤ lim.word) :
    List.Forall₂ (IpChainVals lim (A.L2 c)) ipDsAU (ipVsAU A.d) := by
  have hX := ipXs_pos hpos; have hY := ipYs_pos hpos
  obtain ⟨z1, z2, z3, z4, z5, z6, zX, zY, zZ⟩ := ipn_zpos hpos
  have k1 := (ipn_tabW_w _ hw (ipXs A.d, 1, ipYs A.d * ipXs A.d + 1, 1) (by simp [ipVsAU]) hX).2.1
  push_cast at k1
  have k0 : (0 : ℤ) ≤ ipYs A.d * ipXs A.d := by positivity
  refine List.Forall₂.cons ?_ (List.Forall₂.cons ?_ List.Forall₂.nil) <;> intro z μ' <;>
    simp [Expr.Safe, Expr.val, Expr.cost, IpCA.L2, IpCA.L0, IpCA.pw, IpCA.layL, IpCA.RG] <;>
    ipn_cv_close

theorem ipn_cv_AV {lim : Limits} (A : IpCA) (c : PpConv) (hpos : IpnPos A.d)
    (hw : ((ipTabW (ipVsAV A.d) : ℕ) : ℤ) ≤ lim.word) :
    List.Forall₂ (IpChainVals lim (A.L2 c)) ipDsAV (ipVsAV A.d) := by
  have hX := ipXs_pos hpos; have hY := ipYs_pos hpos
  obtain ⟨z1, z2, z3, z4, z5, z6, zX, zY, zZ⟩ := ipn_zpos hpos
  have k1 := (ipn_tabW_w _ hw (ipYs A.d, 1, ipYs A.d + 1, 1) (by simp [ipVsAV]) hY).2.1
  have k2 := (ipn_tabW_w _ hw (ipXs A.d, 1, ipYs A.d * ipYs A.d, 1) (by simp [ipVsAV]) hX).2.1
  push_cast at k1 k2
  refine List.Forall₂.cons ?_ (List.Forall₂.cons ?_ List.Forall₂.nil) <;> intro z μ' <;>
    simp [Expr.Safe, Expr.val, Expr.cost, IpCA.L2, IpCA.L0, IpCA.pw, IpCA.layL, IpCA.RG] <;>
    ipn_cv_close

theorem ipn_cv_AW {lim : Limits} (A : IpCA) (c : PpConv) (hpos : IpnPos A.d)
    (hw : ((ipTabW (ipVsAW A.d) : ℕ) : ℤ) ≤ lim.word) :
    List.Forall₂ (IpChainVals lim (A.L2 c)) ipDsAW (ipVsAW A.d) := by
  have hX := ipXs_pos hpos; have hY := ipYs_pos hpos
  obtain ⟨p1, p2, p3, p4, p5, p6⟩ := hpos
  obtain ⟨z1, z2, z3, z4, z5, z6, zX, zY, zZ⟩ := ipn_zpos ⟨p1, p2, p3, p4, p5, p6⟩
  have k1 := (ipn_tabW_w _ hw _ (List.mem_cons_self ..) p6).2.1
  have k2 := (ipn_tabW_w _ hw (A.d.ABU, 1, ipYs A.d + 1, 1) (by simp [ipVsAW]) p5).2.1
  have k3 := (ipn_tabW_w _ hw (A.d.ACU, 1, A.d.CU * (ipXs A.d * ipYs A.d) + A.d.ABU * ipYs A.d, 1)
    (by simp [ipVsAW]) p4).2.1
  have k4 := (ipn_tabW_w _ hw (A.d.AC, 1, A.d.ACU * A.d.CU * (ipXs A.d * ipYs A.d) +
    A.d.ACU * A.d.ABU * ipYs A.d, 1) (by simp [ipVsAW]) p3).2.1
  have k5 := (ipn_tabW_w _ hw (A.d.AB, 1, A.d.AC * A.d.ACU * A.d.ABU * ipYs A.d + A.d.ABU, 1)
    (by simp [ipVsAW]) p2).2.1
  have k6 := (ipn_tabW_w _ hw (A.d.BC, 1, A.d.AC * A.d.ACU * A.d.CU * (ipXs A.d * ipYs A.d) +
    A.d.AB * A.d.ABU, 1) (by simp [ipVsAW]) p1).2.1
  push_cast at k1 k2 k3 k4 k5 k6
  have q1 : (0 : ℤ) ≤ (ipXs A.d : ℤ) * ipYs A.d := by positivity
  have r1 := ipn_lm (a := (A.d.CU : ℤ)) (by positivity) (one_le_mul_of_one_le_of_one_le zX zY)
  have r2 := ipn_lm (a := (A.d.ABU : ℤ)) (by positivity) zY
  have r3 := ipn_lm (a := (A.d.ACU : ℤ)) (by positivity) z6
  have r4 := ipn_lm (a := (A.d.ACU : ℤ) * A.d.CU) (by positivity) (one_le_mul_of_one_le_of_one_le zX zY)
  have r5 := ipn_lm (a := (A.d.ACU : ℤ)) (by positivity) z5
  have r6 := ipn_lm (a := (A.d.ACU : ℤ) * A.d.ABU) (by positivity) zY
  have r7 := ipn_lm (a := (A.d.AC : ℤ)) (by positivity) z4
  have r8 := ipn_lm (a := (A.d.AC : ℤ) * A.d.ACU) (by positivity) z5
  have r9 := ipn_lm (a := (A.d.AC : ℤ) * A.d.ACU * A.d.ABU) (by positivity) zY
  have r10 := ipn_lm (a := (A.d.AC : ℤ) * A.d.ACU) (by positivity) z6
  have r11 := ipn_lm (a := (A.d.AC : ℤ) * A.d.ACU * A.d.CU) (by positivity)
    (one_le_mul_of_one_le_of_one_le zX zY)
  have r12 := ipn_lm (a := (A.d.AB : ℤ)) (by positivity) z5
  have s1 : (0 : ℤ) ≤ A.d.AB * A.d.ABU := by positivity
  have hw1 : (1 : ℤ) ≤ lim.word := by linarith
  have s2 : (0 : ℤ) ≤ A.d.ABU * ipYs A.d := by positivity
  have s3 : (0 : ℤ) ≤ A.d.CU * (ipXs A.d * ipYs A.d) := by positivity
  have s4 : (0 : ℤ) ≤ A.d.ACU * A.d.ABU * ipYs A.d := by positivity
  have s5 : (0 : ℤ) ≤ A.d.ACU * A.d.CU * (ipXs A.d * ipYs A.d) := by positivity
  have s6 : (0 : ℤ) ≤ A.d.AC * A.d.ACU * A.d.CU * (ipXs A.d * ipYs A.d) := by positivity
  have s7 : (0 : ℤ) ≤ A.d.AC * A.d.ACU * A.d.ABU * ipYs A.d := by positivity
  refine List.Forall₂.cons ?_ (List.Forall₂.cons ?_ (List.Forall₂.cons ?_ (List.Forall₂.cons ?_
    (List.Forall₂.cons ?_ (List.Forall₂.cons ?_ List.Forall₂.nil))))) <;> intro z μ' <;>
    simp [Expr.Safe, Expr.val, Expr.cost, IpCA.L2, IpCA.L0, IpCA.pw, IpCA.layL, IpCA.RG] <;>
    ipn_cv_close

theorem ipn_cv_PW {lim : Limits} (A : IpCA) (c : PpConv) (hpos : IpnPos A.d)
    (hw : ((ipTabW (ipVsPW A.d) : ℕ) : ℤ) ≤ lim.word) :
    List.Forall₂ (IpChainVals lim (A.L2 c)) ipDsPW (ipVsPW A.d) := by
  obtain ⟨p1, p2, p3, p4, p5, p6⟩ := hpos
  obtain ⟨z1, z2, z3, z4, z5, z6, zX, zY, zZ⟩ := ipn_zpos ⟨p1, p2, p3, p4, p5, p6⟩
  have k1 := (ipn_tabW_w _ hw _ (List.mem_cons_self ..) p6).2.1
  have k3 := (ipn_tabW_w _ hw (A.d.ACU, 1, A.d.ABU * A.d.CU, 1) (by simp [ipVsPW]) p4).2.1
  push_cast at k1 k3
  have hw1 : (1 : ℤ) ≤ lim.word := by linarith
  refine List.Forall₂.cons ?_ (List.Forall₂.cons ?_ (List.Forall₂.cons ?_ (List.Forall₂.cons ?_
    (List.Forall₂.cons ?_ (List.Forall₂.cons ?_ List.Forall₂.nil))))) <;> intro z μ' <;>
    simp [Expr.Safe, Expr.val, Expr.cost, IpCA.L2, IpCA.L0, IpCA.pw, IpCA.layL, IpCA.RG] <;>
    ipn_cv_close

theorem ipn_cv_TX {lim : Limits} (A : IpCA) (c : PpConv) (hpos : IpnPos A.d)
    (hw : ((ipTabW (ipVsTX A.d A.t) : ℕ) : ℤ) ≤ lim.word) :
    List.Forall₂ (IpChainVals lim (A.L2 c)) ipDsTX (ipVsTX A.d A.t) := by
  obtain ⟨p1, p2, p3, p4, p5, p6⟩ := hpos
  obtain ⟨z1, z2, z3, z4, z5, z6, zX, zY, zZ⟩ := ipn_zpos ⟨p1, p2, p3, p4, p5, p6⟩
  have k1 := (ipn_tabW_w _ hw _ (List.mem_cons_self ..) p5).2.1
  have k3 := (ipn_tabW_w _ hw (A.d.AC, ipXs A.d, A.d.ACU * A.d.ABU, A.t) (by simp [ipVsTX]) p3).2.1
  have k4 := (ipn_tabW_w _ hw (A.d.AB, ipXs A.d, A.d.AC * A.d.ACU * A.d.ABU, A.t)
    (by simp [ipVsTX]) p2).2.1
  push_cast at k1 k3 k4
  have hw1 : (1 : ℤ) ≤ lim.word := by linarith
  have r1 := ipn_lm (a := (A.d.AC : ℤ) * A.d.ACU) (by positivity) z5
  refine List.Forall₂.cons ?_ (List.Forall₂.cons ?_ (List.Forall₂.cons ?_ (List.Forall₂.cons ?_
    List.Forall₂.nil))) <;> intro z μ' <;>
    simp [Expr.Safe, Expr.val, Expr.cost, IpCA.L2, IpCA.L0, IpCA.pw, IpCA.layL, IpCA.RG] <;>
    ipn_cv_close

theorem ipn_cv_TY {lim : Limits} (A : IpCA) (c : PpConv) (hpos : IpnPos A.d)
    (hw : ((ipTabW (ipVsTY A.d A.t) : ℕ) : ℤ) ≤ lim.word) :
    List.Forall₂ (IpChainVals lim (A.L2 c)) ipDsTY (ipVsTY A.d A.t) := by
  obtain ⟨p1, p2, p3, p4, p5, p6⟩ := hpos
  obtain ⟨z1, z2, z3, z4, z5, z6, zX, zY, zZ⟩ := ipn_zpos ⟨p1, p2, p3, p4, p5, p6⟩
  have k1 := (ipn_tabW_w _ hw _ (List.mem_cons_self ..) p5).2.1
  have k3 := (ipn_tabW_w _ hw (A.d.BC, ipYs A.d, A.d.AB * A.d.ABU, A.t) (by simp [ipVsTY]) p1).2.1
  push_cast at k1 k3
  have hw1 : (1 : ℤ) ≤ lim.word := by linarith
  refine List.Forall₂.cons ?_ (List.Forall₂.cons ?_ (List.Forall₂.cons ?_
    List.Forall₂.nil)) <;> intro z μ' <;>
    simp [Expr.Safe, Expr.val, Expr.cost, IpCA.L2, IpCA.L0, IpCA.pw, IpCA.layL, IpCA.RG] <;>
    ipn_cv_close

theorem ipn_cv_TZ {lim : Limits} (A : IpCA) (c : PpConv) (hpos : IpnPos A.d)
    (hw : ((ipTabW (ipVsTZ A.d A.t) : ℕ) : ℤ) ≤ lim.word) :
    List.Forall₂ (IpChainVals lim (A.L2 c)) ipDsTZ (ipVsTZ A.d A.t) := by
  obtain ⟨p1, p2, p3, p4, p5, p6⟩ := hpos
  obtain ⟨z1, z2, z3, z4, z5, z6, zX, zY, zZ⟩ := ipn_zpos ⟨p1, p2, p3, p4, p5, p6⟩
  have k1 := (ipn_tabW_w _ hw _ (List.mem_cons_self ..) p6).2.1
  have k3 := (ipn_tabW_w _ hw (A.d.AC, ipZs A.d, A.d.ACU * A.d.CU, A.t) (by simp [ipVsTZ]) p3).2.1
  have k4 := (ipn_tabW_w _ hw (A.d.BC, ipZs A.d, A.d.AC * A.d.ACU * A.d.CU, A.t)
    (by simp [ipVsTZ]) p1).2.1
  push_cast at k1 k3 k4
  have hw1 : (1 : ℤ) ≤ lim.word := by linarith
  have r1 := ipn_lm (a := (A.d.AC : ℤ) * A.d.ACU) (by positivity) z6
  refine List.Forall₂.cons ?_ (List.Forall₂.cons ?_ (List.Forall₂.cons ?_ (List.Forall₂.cons ?_
    List.Forall₂.nil))) <;> intro z μ' <;>
    simp [Expr.Safe, Expr.val, Expr.cost, IpCA.L2, IpCA.L0, IpCA.pw, IpCA.layL, IpCA.RG] <;>
    ipn_cv_close

theorem ipn_cv_Col {lim : Limits} (A : IpCA) (c : PpConv)
    (hw : ((ipTabW (A.vsCol c) : ℕ) : ℤ) ≤ lim.word) :
    List.Forall₂ (IpChainVals lim (A.L2 c)) (ipDsCol c) (A.vsCol c) := by
  have hb := c.two_le
  have k1 := ipn_tabW_w _ hw _ (List.mem_cons_self ..) (by simp; omega)
  simp only [IpCA.vsCol] at k1
  obtain ⟨k1, k2, -⟩ := k1
  have k3 : ((c.b : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast (by omega : c.b ≤ 2 * c.b - 1)) k1
  refine List.Forall₂.cons ?_ List.Forall₂.nil
  intro z μ'
  simp [Expr.Safe, Expr.val, Expr.cost, IpCA.L2, IpCA.L0, IpCA.pw, IpCA.layL, IpCA.vsCol] <;>
    ipn_cv_close

/-! ## Sizes of the eight tables -/

theorem ipn_szAU (d : ShareDims) : ipExtSz (ipVsAU d) 1 = ipXs d * ipYs d := by
  simp [ipExtSz, ipVsAU]; ring
theorem ipn_szAV (d : ShareDims) : ipExtSz (ipVsAV d) 1 = ipXs d * ipYs d := by
  simp [ipExtSz, ipVsAV]; ring
theorem ipn_szAW (d : ShareDims) : ipExtSz (ipVsAW d) 1 = ipN6 d := by
  simp [ipExtSz, ipVsAW, ipN6]; ring
theorem ipn_szPW (d : ShareDims) : ipExtSz (ipVsPW d) 1 = ipN6 d := by
  simp [ipExtSz, ipVsPW, ipN6]; ring
theorem ipn_szTX (d : ShareDims) (t : ℕ) : ipExtSz (ipVsTX d t) 1 = ipXs d ^ t := by
  simp [ipExtSz, ipVsTX, ipXs, mul_pow]; ring
theorem ipn_szTY (d : ShareDims) (t : ℕ) : ipExtSz (ipVsTY d t) 1 = ipYs d ^ t := by
  simp [ipExtSz, ipVsTY, ipYs, mul_pow]; ring
theorem ipn_szTZ (d : ShareDims) (t : ℕ) : ipExtSz (ipVsTZ d t) 1 = ipZs d ^ t := by
  simp [ipExtSz, ipVsTZ, ipZs, mul_pow]; ring
theorem ipn_szCol (A : IpCA) (c : PpConv) : ipExtSz (A.vsCol c) 1 = (2 * c.b - 1) ^ A.m c := by
  simp [ipExtSz, IpCA.vsCol]

theorem ipn_colF (A : IpCA) (c : PpConv) (i : ℕ) :
    ipExtF (A.vsCol c) (fun _ => 0) 1 i = ppSpread (2 * c.b - 1) c.b 1 (A.m c) i := by
  simp [ipExtF, IpCA.vsCol, ipExtS]

theorem ipn_vsb_pos {d : ShareDims} (hpos : IpnPos d) (t : ℕ) (c : PpConv) (A : IpCA) :
    (∀ q ∈ ipVsAU d, 1 ≤ q.1) ∧ (∀ q ∈ ipVsAV d, 1 ≤ q.1) ∧ (∀ q ∈ ipVsAW d, 1 ≤ q.1) ∧
      (∀ q ∈ ipVsPW d, 1 ≤ q.1) ∧ (∀ q ∈ ipVsTX d t, 1 ≤ q.1) ∧ (∀ q ∈ ipVsTY d t, 1 ≤ q.1) ∧
      (∀ q ∈ ipVsTZ d t, 1 ≤ q.1) ∧ (∀ q ∈ A.vsCol c, 1 ≤ q.1) := by
  have hX := ipXs_pos hpos; have hY := ipYs_pos hpos
  obtain ⟨p1, p2, p3, p4, p5, p6⟩ := hpos
  have hb := c.two_le
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro q hq <;>
    simp [ipVsAU, ipVsAV, ipVsAW, ipVsPW, ipVsTX, ipVsTY, ipVsTZ, IpCA.vsCol] at hq <;>
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> simp <;> omega

/-- What phase 3a leaves: the eight tables. -/
def IpTabs (A : IpCA) (c : PpConv) (μ' : ℕ → ℤ) : Prop :=
  (∀ i < A.RG, μ' (A.AU c + i) = ipExtF (ipVsAU A.d) (fun _ => 0) 1 i) ∧
  (∀ i < A.RG, μ' (A.AV c + i) = ipExtF (ipVsAV A.d) (fun _ => 0) 1 i) ∧
  (∀ i < ipN6 A.d, μ' (A.AW c + i) = ipExtF (ipVsAW A.d) (fun _ => 0) 1 i) ∧
  (∀ i < ipN6 A.d, μ' (A.PW c + i) = ipExtF (ipVsPW A.d) (fun _ => 0) 1 i) ∧
  (∀ i < ipXs A.d ^ A.t, μ' (A.TX c + i) = ipTXf A.d A.t i) ∧
  (∀ i < ipYs A.d ^ A.t, μ' (A.TY c + i) = ipTYf A.d A.t i) ∧
  (∀ i < ipZs A.d ^ A.t, μ' (A.TZ c + i) = ipTZf A.d A.t i) ∧
  (∀ i < (2 * c.b - 1) ^ A.m c, μ' (A.colT c + i) = ppSpread (2 * c.b - 1) c.b 1 (A.m c) i)

set_option maxHeartbeats 2000000 in
theorem ipn_phase3a {lim : Limits} {P : Program} {d : ℕ} {μ : ℕ → ℤ} (A : IpCA) (c : PpConv)
    (z0 : ℤ) (hp4 : P[4]? = some ipExtBody) (hpos : IpnPos A.d)
    (hW : ((A.W3 c : ℕ) : ℤ) ≤ lim.word) (hsp : A.feT c ≤ lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hd : d < lim.depth) :
    Ends lim P d (ipCTab c) ⟨frame (A.L2 c ++ [z0]), μ⟩ (A.T3 c)
      fun σ' => ∃ z μ', σ' = ⟨frame (A.L2 c ++ [z]), μ'⟩ ∧ IpTabs A c μ' ∧
        SameOutside μ μ' (A.AU c) (A.pa c - A.AU c) := by
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩ := ipn_vsb_pos hpos A.t c A
  have hwk : ∀ n : ℕ, n ≤ A.W3 c → (n : ℤ) ≤ lim.word := fun n h =>
    le_trans (by exact_mod_cast h) hW
  have w1 := hwk (ipTabW (ipVsAU A.d)) (by unfold IpCA.W3; omega)
  have w2 := hwk (ipTabW (ipVsAV A.d)) (by unfold IpCA.W3; omega)
  have w3 := hwk (ipTabW (ipVsAW A.d)) (by unfold IpCA.W3; omega)
  have w4 := hwk (ipTabW (ipVsPW A.d)) (by unfold IpCA.W3; omega)
  have w5 := hwk (ipTabW (ipVsTX A.d A.t)) (by unfold IpCA.W3; omega)
  have w6 := hwk (ipTabW (ipVsTY A.d A.t)) (by unfold IpCA.W3; omega)
  have w7 := hwk (ipTabW (ipVsTZ A.d A.t)) (by unfold IpCA.W3; omega)
  have w8 := hwk (ipTabW (A.vsCol c)) (by unfold IpCA.W3; omega)
  have lAV : A.AV c = A.AU c + A.RG := rfl
  have lAW : A.AW c = A.AV c + A.RG := rfl
  have lPW : A.PW c = A.AW c + ipN6 A.d := rfl
  have lTX : A.TX c = A.PW c + ipN6 A.d := rfl
  have lTY : A.TY c = A.TX c + ipXs A.d ^ A.t := rfl
  have lTZ : A.TZ c = A.TY c + ipYs A.d ^ A.t := rfl
  have lcol : A.colT c = A.TZ c + ipZs A.d ^ A.t := rfl
  have lpa : A.pa c = A.colT c + (2 * c.b - 1) ^ A.m c := rfl
  have hpa : A.pa c ≤ A.feT c := by
    simp only [IpCA.feT, IpCA.res, IpCA.pb]; omega
  have hRG : A.RG = ipXs A.d * ipYs A.d := rfl
  have hL := ipn_L2_len A c
  have hv : ∀ (j : ℕ) (hj : j < 65) (z : ℤ) (μ' : ℕ → ℤ),
      (v j).Safe lim ⟨frame (A.L2 c ++ [z]), μ'⟩ ∧
        (v j).val ⟨frame (A.L2 c ++ [z]), μ'⟩ = (A.L2 c).getD j 0 ∧ (v j).cost ≤ 20 :=
    fun j hj z μ' => ⟨trivial, ipn_L2_frame A c z j hj, by simp [Expr.cost]⟩
  have e50 : (A.L2 c).getD 50 0 = ((A.AU c : ℕ) : ℤ) := by
    simp [IpCA.L2, IpCA.L0, IpCA.pw, IpCA.layL]
  have e51 : (A.L2 c).getD 51 0 = ((A.AV c : ℕ) : ℤ) := by
    simp [IpCA.L2, IpCA.L0, IpCA.pw, IpCA.layL]
  have e52 : (A.L2 c).getD 52 0 = ((A.AW c : ℕ) : ℤ) := by
    simp [IpCA.L2, IpCA.L0, IpCA.pw, IpCA.layL]
  have e53 : (A.L2 c).getD 53 0 = ((A.PW c : ℕ) : ℤ) := by
    simp [IpCA.L2, IpCA.L0, IpCA.pw, IpCA.layL]
  have e54 : (A.L2 c).getD 54 0 = ((A.TX c : ℕ) : ℤ) := by
    simp [IpCA.L2, IpCA.L0, IpCA.pw, IpCA.layL]
  have e55 : (A.L2 c).getD 55 0 = ((A.TY c : ℕ) : ℤ) := by
    simp [IpCA.L2, IpCA.L0, IpCA.pw, IpCA.layL]
  have e56 : (A.L2 c).getD 56 0 = ((A.TZ c : ℕ) : ℤ) := by
    simp [IpCA.L2, IpCA.L0, IpCA.pw, IpCA.layL]
  have e57 : (A.L2 c).getD 57 0 = ((A.colT c : ℕ) : ℤ) := by
    simp [IpCA.L2, IpCA.L0, IpCA.pw, IpCA.layL]
  have hT := fun (j : ℕ) (hj : j < 65) (T : ℕ) (e : (A.L2 c).getD j 0 = ((T : ℕ) : ℤ)) z μ' =>
    (⟨(hv j hj z μ').1, (hv j hj z μ').2.1.trans e, (hv j hj z μ').2.2⟩ :
      (v j).Safe lim ⟨frame (A.L2 c ++ [z]), μ'⟩ ∧
        (v j).val ⟨frame (A.L2 c ++ [z]), μ'⟩ = T ∧ (v j).cost ≤ 20)
  unfold ipCTab IpCA.T3
  rw [← hL]
  refine ipn_tabThen hp4 (A.L2 c) z0 (hT 50 (by norm_num) _ e50) _ _ (ipn_cv_AU A c hpos w1) b1 w1
    (by rw [ipn_szAU]; omega) hsw hd (by omega) fun μ1 h1 o1 => ?_
  rw [ipn_szAU] at h1 o1
  refine ipn_tabThen hp4 (A.L2 c) _ (hT 51 (by norm_num) _ e51) _ _ (ipn_cv_AV A c hpos w2) b2 w2
    (by rw [ipn_szAV]; omega) hsw hd (by omega) fun μ2 h2 o2 => ?_
  rw [ipn_szAV] at h2 o2
  refine ipn_tabThen hp4 (A.L2 c) _ (hT 52 (by norm_num) _ e52) _ _ (ipn_cv_AW A c hpos w3) b3 w3
    (by rw [ipn_szAW]; omega) hsw hd (by omega) fun μ3 h3 o3 => ?_
  rw [ipn_szAW] at h3 o3
  refine ipn_tabThen hp4 (A.L2 c) _ (hT 53 (by norm_num) _ e53) _ _ (ipn_cv_PW A c hpos w4) b4 w4
    (by rw [ipn_szPW]; omega) hsw hd (by omega) fun μ4 h4 o4 => ?_
  rw [ipn_szPW] at h4 o4
  refine ipn_tabThen hp4 (A.L2 c) _ (hT 54 (by norm_num) _ e54) _ _ (ipn_cv_TX A c hpos w5) b5 w5
    (by rw [ipn_szTX]; omega) hsw hd (by omega) fun μ5 h5 o5 => ?_
  rw [ipn_szTX] at h5 o5
  refine ipn_tabThen hp4 (A.L2 c) _ (hT 55 (by norm_num) _ e55) _ _ (ipn_cv_TY A c hpos w6) b6 w6
    (by rw [ipn_szTY]; omega) hsw hd (by omega) fun μ6 h6 o6 => ?_
  rw [ipn_szTY] at h6 o6
  refine ipn_tabThen hp4 (A.L2 c) _ (hT 56 (by norm_num) _ e56) _ _ (ipn_cv_TZ A c hpos w7) b7 w7
    (by rw [ipn_szTZ]; omega) hsw hd (by omega) fun μ7 h7 o7 => ?_
  rw [ipn_szTZ] at h7 o7
  refine Ends.skipLast ?_
  refine ipn_tabThen (rest := .skip) hp4 (A.L2 c) _ (hT 57 (by norm_num) _ e57) _ _
    (ipn_cv_Col A c w8) b8 w8 (by rw [ipn_szCol]; omega) hsw hd (by omega) fun μ8 h8 o8 => ?_
  rw [ipn_szCol] at h8 o8
  refine Ends.skip ⟨_, μ8, rfl, ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_,
    fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_⟩, fun a ha => ?_⟩
  · rw [o8 _ (by unfold Outside; omega), o7 _ (by unfold Outside; omega),
      o6 _ (by unfold Outside; omega), o5 _ (by unfold Outside; omega),
      o4 _ (by unfold Outside; omega), o3 _ (by unfold Outside; omega),
      o2 _ (by unfold Outside; omega)]; exact h1 i hi
  · rw [o8 _ (by unfold Outside; omega), o7 _ (by unfold Outside; omega),
      o6 _ (by unfold Outside; omega), o5 _ (by unfold Outside; omega),
      o4 _ (by unfold Outside; omega), o3 _ (by unfold Outside; omega)]; exact h2 i hi
  · rw [o8 _ (by unfold Outside; omega), o7 _ (by unfold Outside; omega),
      o6 _ (by unfold Outside; omega), o5 _ (by unfold Outside; omega),
      o4 _ (by unfold Outside; omega)]; exact h3 i hi
  · rw [o8 _ (by unfold Outside; omega), o7 _ (by unfold Outside; omega),
      o6 _ (by unfold Outside; omega), o5 _ (by unfold Outside; omega)]; exact h4 i hi
  · rw [o8 _ (by unfold Outside; omega), o7 _ (by unfold Outside; omega),
      o6 _ (by unfold Outside; omega)]; exact h5 i hi
  · rw [o8 _ (by unfold Outside; omega), o7 _ (by unfold Outside; omega)]; exact h6 i hi
  · rw [o8 _ (by unfold Outside; omega)]; exact h7 i hi
  · rw [h8 i hi, ipn_colF]
  · unfold Outside at ha
    rw [o8 _ (by unfold Outside; omega), o7 _ (by unfold Outside; omega),
      o6 _ (by unfold Outside; omega), o5 _ (by unfold Outside; omega),
      o4 _ (by unfold Outside; omega), o3 _ (by unfold Outside; omega),
      o2 _ (by unfold Outside; omega), o1 _ (by unfold Outside; omega)]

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
# IP-N: the core, phase 3c (the descriptor arrays)
-/

namespace APSPResearch
namespace Modular

open Light ThreeSumApsp

namespace IpCA
variable (A : IpCA) (c : PpConv)

def T3c : ℕ := 3 * ppDescTime A.nq A.r + 3 * ppDescTime (A.m c) 0 + 300

/-- The word need of phase 3c. -/
def W3c : ℕ := A.XF + A.YF + A.ZF + A.RF + 2 * A.RG + ipXs A.d + ipYs A.d + ipZs A.d + 4 * c.b + 10

/-- What phase 3c leaves: the six descriptor pieces. -/
def Descs (μ' : ℕ → ℤ) : Prop :=
  (∀ i < 3 * (A.nq + A.r), μ' (A.dL c + i) = ppDescWord A.nq A.XF A.RF A.uF (ipXs A.d) A.RG (A.GU c) i) ∧
  (∀ i < 3 * (A.m c + 0), μ' (A.dL c + 3 * (A.nq + A.r) + i) =
    ppDescWord (A.m c) c.b (2 * c.b - 1) (A.fr + 2) 0 0 0 i) ∧
  (∀ i < 3 * (A.nq + A.r), μ' (A.dR c + i) = ppDescWord A.nq A.YF A.RF A.vF (ipYs A.d) A.RG (A.GV c) i) ∧
  (∀ i < 3 * (A.m c + 0), μ' (A.dR c + 3 * (A.nq + A.r) + i) =
    ppDescWord (A.m c) c.b (2 * c.b - 1) (A.fr + ipOffTV c) 0 0 0 i) ∧
  (∀ i < 3 * (A.nq + A.r), μ' (A.dO c + i) = ppDescWord A.nq A.RF A.ZF A.wF A.RG (ipZs A.d) (A.GW c) i) ∧
  (∀ i < 3 * (A.m c + 0), μ' (A.dO c + 3 * (A.nq + A.r) + i) =
    ppDescWord (A.m c) (2 * c.b - 1) (2 * c.b - 1) (A.fr + ipOffTW c) 0 0 0 i)

end IpCA

macro "ipn_wclose" : tactic => `(tactic| ((try and_intros) <;>
  (try rw [abs_of_nonneg (by positivity)]) <;> (try push_cast) <;> first | assumption | omega | linarith))

set_option maxHeartbeats 4000000 in
theorem ipn_phase3c {lim : Limits} {P : Program} {d : ℕ} {μ : ℕ → ℤ} (A : IpCA) (c : PpConv)
    (z0 : ℤ) (hp10 : P[10]? = some ppDescBody)
    (hW : ((A.W3c c : ℕ) : ℤ) ≤ lim.word) (hu : A.uF ≤ A.fr ∧ A.vF ≤ A.fr ∧ A.wF ≤ A.fr)
    (hsp : A.feT c ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word) (hd : d < lim.depth) :
    Ends lim P d (ipCDesc c) ⟨frame (A.L2 c ++ [z0]), μ⟩ (A.T3c c)
      fun σ' => ∃ z μ', σ' = ⟨frame (A.L2 c ++ [z]), μ'⟩ ∧ A.Descs c μ' ∧
        SameOutside μ μ' (A.dL c) (9 * A.nl c) := by
  have hb := c.two_le
  have lR : A.dR c = A.dL c + 3 * A.nl c := rfl
  have lO : A.dO c = A.dR c + 3 * A.nl c := rfl
  have lGU : A.GU c = A.dO c + 3 * A.nl c := rfl
  have lL : A.dL c = A.fr + ipOffEnd c := rfl
  have lnl : A.nl c = A.nq + A.r + A.m c := rfl
  have lTV : ipOffTV c ≤ ipOffEnd c := by simp only [ipOffEnd, ipOffTW]; omega
  have lTW : ipOffTW c ≤ ipOffEnd c := by simp only [ipOffEnd]; omega
  have l2 : 2 ≤ ipOffTV c := by simp only [ipOffTV]; omega
  have hGU : A.GW c ≤ A.feT c := by
    simp only [IpCA.feT, IpCA.res, IpCA.pb, IpCA.pa, IpCA.colT, IpCA.TZ, IpCA.TY, IpCA.TX, IpCA.PW,
      IpCA.AW, IpCA.AV, IpCA.AU]; omega
  have lGV : A.GV c = A.GU c + A.RG * ipXs A.d := rfl
  have lGW : A.GW c = A.GV c + A.RG * ipYs A.d := rfl
  have hspw : ∀ n : ℕ, n ≤ lim.space → (n : ℤ) ≤ lim.word := fun n h =>
    le_trans (by exact_mod_cast h) hsw
  have hww : ∀ n : ℕ, n ≤ A.W3c c → (n : ℤ) ≤ lim.word := fun n h =>
    le_trans (by exact_mod_cast h) hW
  have kGU := hspw (A.GU c) (by omega)
  have kGV := hspw (A.GV c) (by omega)
  have kGW := hspw (A.GW c) (by omega)
  have kfr2 := hspw (A.fr + 2) (by omega)
  have kTV := hspw (A.fr + ipOffTV c) (by omega)
  have kTW := hspw (A.fr + ipOffTW c) (by omega)
  have kuF := hspw A.uF (by omega)
  have kvF := hspw A.vF (by omega)
  have kwF := hspw A.wF (by omega)
  have kdL := hspw (A.dL c + 3 * (A.nq + A.r)) (by omega)
  have kdR := hspw (A.dR c + 3 * (A.nq + A.r)) (by omega)
  have kdO := hspw (A.dO c + 3 * (A.nq + A.r)) (by omega)
  have kE := hspw (ipOffEnd c) (by omega)
  have kTV' := hspw (ipOffTV c) (by omega)
  have kTW' := hspw (ipOffTW c) (by omega)
  have v1 := hww (A.XF + A.RF + ipXs A.d + A.RG + 3) (by unfold IpCA.W3c; omega)
  have v2 := hww (A.YF + A.RF + ipYs A.d + A.RG + 3) (by unfold IpCA.W3c; omega)
  have v3 := hww (A.RF + A.ZF + A.RG + ipZs A.d + 3) (by unfold IpCA.W3c; omega)
  have v4 := hww (c.b + (2 * c.b - 1) + 0 + 0 + 3) (by unfold IpCA.W3c; omega)
  have v5 := hww ((2 * c.b - 1) + (2 * c.b - 1) + 0 + 0 + 3) (by unfold IpCA.W3c; omega)
  have kb := hww c.b (by unfold IpCA.W3c; omega)
  have kb2 := hww (2 * c.b - 1) (by unfold IpCA.W3c; omega)
  push_cast at kdL kdR kdO kfr2 kTV kTW
  have k3 : (3 : ℤ) * ((A.nq : ℤ) + A.r) ≤ lim.word := by
    have : (A.dL c : ℤ) ≥ 0 := by positivity
    linarith
  unfold ipCDesc IpCA.T3c
  -- dL, F^q G^r
  refine Ends.callToThen (ppDesc_meets (d := d + 1) hp10 (dst := A.dL c) (n := A.nq) (X₁ := A.XF)
    (R₁ := A.RF) (u₁ := A.uF) (m := A.r) (X₂ := ipXs A.d) (R₂ := A.RG) (u₂ := A.GU c) v1 kuF kGU hsw
    (by omega)) ?_ ?_ hd (by simp only [List.map, Expr.cost, List.sum_cons, List.sum_nil]; omega)
  rotate_left
  · constructor
    · intro e he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> trivial
    · simp [Expr.val, ipn_L2_frame, IpCA.L2, IpCA.L0, IpCA.pw, IpCA.layL]
  rintro r1 μ1 ⟨h1, o1⟩
  rw [ipn_setLocal65]
  -- dL, Toom
  refine Ends.callToThen (ppDesc_meets (d := d + 1) hp10 (dst := A.dL c + 3 * (A.nq + A.r))
    (n := A.m c) (X₁ := c.b) (R₁ := 2 * c.b - 1) (u₁ := A.fr + 2) (m := 0) (X₂ := 0) (R₂ := 0)
    (u₂ := 0) v4 kfr2 (by simp; omega) hsw (by omega)) ?_ ?_ hd
    (by simp only [List.map, Expr.cost, List.sum_cons, List.sum_nil]; omega)
  rotate_left
  · constructor
    · intro e he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [Expr.Safe, Expr.val, IpCA.L2, IpCA.L0, IpCA.pw, IpCA.layL] <;> ipn_wclose
    · simp [Expr.val, IpCA.L2, IpCA.L0, IpCA.pw, IpCA.layL, IpCA.m]
  rintro r2 μ2 ⟨h2, o2⟩
  rw [ipn_setLocal65]
  -- dR
  refine Ends.callToThen (ppDesc_meets (d := d + 1) hp10 (dst := A.dR c) (n := A.nq) (X₁ := A.YF)
    (R₁ := A.RF) (u₁ := A.vF) (m := A.r) (X₂ := ipYs A.d) (R₂ := A.RG) (u₂ := A.GV c) v2 kvF kGV hsw
    (by omega)) ?_ ?_ hd (by simp only [List.map, Expr.cost, List.sum_cons, List.sum_nil]; omega)
  rotate_left
  · constructor
    · intro e he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> trivial
    · simp [Expr.val, IpCA.L2, IpCA.L0, IpCA.pw, IpCA.layL]
  rintro r3 μ3 ⟨h3, o3⟩
  rw [ipn_setLocal65]
  refine Ends.callToThen (ppDesc_meets (d := d + 1) hp10 (dst := A.dR c + 3 * (A.nq + A.r))
    (n := A.m c) (X₁ := c.b) (R₁ := 2 * c.b - 1) (u₁ := A.fr + ipOffTV c) (m := 0) (X₂ := 0)
    (R₂ := 0) (u₂ := 0) v4 kTV (by simp; omega) hsw (by omega)) ?_ ?_ hd
    (by simp only [List.map, Expr.cost, List.sum_cons, List.sum_nil]; omega)
  rotate_left
  · constructor
    · intro e he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [Expr.Safe, Expr.val, IpCA.L2, IpCA.L0, IpCA.pw, IpCA.layL] <;> ipn_wclose
    · simp [Expr.val, IpCA.L2, IpCA.L0, IpCA.pw, IpCA.layL, IpCA.m]
  rintro r4 μ4 ⟨h4, o4⟩
  rw [ipn_setLocal65]
  -- dO
  refine Ends.callToThen (ppDesc_meets (d := d + 1) hp10 (dst := A.dO c) (n := A.nq) (X₁ := A.RF)
    (R₁ := A.ZF) (u₁ := A.wF) (m := A.r) (X₂ := A.RG) (R₂ := ipZs A.d) (u₂ := A.GW c) v3 kwF kGW hsw
    (by omega)) ?_ ?_ hd (by simp only [List.map, Expr.cost, List.sum_cons, List.sum_nil]; omega)
  rotate_left
  · constructor
    · intro e he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> trivial
    · simp [Expr.val, IpCA.L2, IpCA.L0, IpCA.pw, IpCA.layL]
  rintro r5 μ5 ⟨h5, o5⟩
  rw [ipn_setLocal65]
  refine Ends.callTo (ppDesc_meets (d := d + 1) hp10 (dst := A.dO c + 3 * (A.nq + A.r))
    (n := A.m c) (X₁ := 2 * c.b - 1) (R₁ := 2 * c.b - 1) (u₁ := A.fr + ipOffTW c) (m := 0) (X₂ := 0)
    (R₂ := 0) (u₂ := 0) v5 kTW (by simp; omega) hsw (by omega)) ?_ ?_ hd
    (by simp only [List.map, Expr.cost, List.sum_cons, List.sum_nil]; omega)
  · rintro r6 μ6 ⟨h6, o6⟩
    rw [ipn_setLocal65]
    have hO : ∀ {μa μb : ℕ → ℤ} {T n : ℕ}, SameOutside μa μb T n → ∀ a, (a < T ∨ T + n ≤ a) →
        μb a = μa a := fun h a ha => h a ha
    refine ⟨r6, μ6, rfl, ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_,
      fun i hi => ?_, fun i hi => ?_⟩, fun a ha => ?_⟩
    · rw [hO o6 _ (by omega), hO o5 _ (by omega), hO o4 _ (by omega), hO o3 _ (by omega),
        hO o2 _ (by omega)]; exact h1 i hi
    · rw [hO o6 _ (by omega), hO o5 _ (by omega), hO o4 _ (by omega), hO o3 _ (by omega)]
      exact h2 i hi
    · rw [hO o6 _ (by omega), hO o5 _ (by omega), hO o4 _ (by omega)]; exact h3 i hi
    · rw [hO o6 _ (by omega), hO o5 _ (by omega)]; exact h4 i hi
    · rw [hO o6 _ (by omega)]; exact h5 i hi
    · exact h6 i hi
    · unfold Outside at ha
      rw [hO o6 _ (by omega), hO o5 _ (by omega), hO o4 _ (by omega), hO o3 _ (by omega),
        hO o2 _ (by omega), hO o1 _ (by omega)]
  · constructor
    · intro e he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [Expr.Safe, Expr.val, IpCA.L2, IpCA.L0, IpCA.pw, IpCA.layL] <;> ipn_wclose
    · simp [Expr.val, IpCA.L2, IpCA.L0, IpCA.pw, IpCA.layL, IpCA.m]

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
# IP-N: the position tables `TX`, `TY` are injective (needed by the scatter)
-/

namespace APSPResearch
namespace Modular

open Finset

theorem ipn_digits_eq {B : ℕ} (hB : 1 ≤ B) :
    ∀ (t x y : ℕ), x < B ^ t → y < B ^ t → (∀ l < t, x / B ^ l % B = y / B ^ l % B) → x = y
  | 0, x, y, hx, hy, _ => by simp at hx hy; omega
  | t + 1, x, y, hx, hy, h => by
    have h0 := h 0 (by omega)
    simp only [pow_zero, Nat.div_one] at h0
    have hq : x / B = y / B := by
      refine ipn_digits_eq hB t (x / B) (y / B) ?_ ?_ fun l hl => ?_
      · exact Nat.div_lt_of_lt_mul (by rw [← pow_succ']; exact hx)
      · exact Nat.div_lt_of_lt_mul (by rw [← pow_succ']; exact hy)
      · have := h (l + 1) (by omega)
        rwa [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, ← pow_succ']
    rw [← Nat.div_add_mod x B, ← Nat.div_add_mod y B, hq, h0]

section
variable {d : ShareDims} (hd : IpnPos d)
include hd

theorem ipTXf_inj (t i i' : ℕ) (hi : i < d.AB ^ t * d.AC ^ t * d.ACU ^ t * d.ABU ^ t)
    (hi' : i' < d.AB ^ t * d.AC ^ t * d.ACU ^ t * d.ABU ^ t) (h : ipTXf d t i = ipTXf d t i') :
    i = i' := by
  have hd' := hd
  obtain ⟨p1, p2, p3, p4, p5, p6⟩ := hd'
  have hp : ∀ D, 1 ≤ D → 0 < D ^ t := fun D h => pow_pos (by omega) _
  have hb : ∀ j, j < d.AB ^ t * d.AC ^ t * d.ACU ^ t * d.ABU ^ t →
      j / d.ABU ^ t / d.ACU ^ t / d.AC ^ t < d.AB ^ t := fun j hj => by
    apply Nat.div_lt_of_lt_mul; apply Nat.div_lt_of_lt_mul; apply Nat.div_lt_of_lt_mul
    calc j < d.AB ^ t * d.AC ^ t * d.ACU ^ t * d.ABU ^ t := hj
      _ = _ := by ring
  have enc : ∀ j, j = ((j / d.ABU ^ t / d.ACU ^ t / d.AC ^ t * d.AC ^ t + j / d.ABU ^ t / d.ACU ^ t %
      d.AC ^ t) * d.ACU ^ t + j / d.ABU ^ t % d.ACU ^ t) * d.ABU ^ t + j % d.ABU ^ t := fun j => by
    rw [Nat.div_add_mod' (j / d.ABU ^ t / d.ACU ^ t) (d.AC ^ t),
      Nat.div_add_mod' (j / d.ABU ^ t) (d.ACU ^ t), Nat.div_add_mod' j (d.ABU ^ t)]
  rw [ipTXf, enc i, enc i', ipTX_val d t (hb i hi) (Nat.mod_lt _ (hp _ p3))
    (Nat.mod_lt _ (hp _ p4)) (Nat.mod_lt _ (hp _ p5)), ipTX_val d t (hb i' hi')
    (Nat.mod_lt _ (hp _ p3)) (Nat.mod_lt _ (hp _ p4)) (Nat.mod_lt _ (hp _ p5))] at h
  have hdig : ∀ l < t, _ := fun l hl => congrArg (· / ipXs d ^ l % ipXs d) h
  have key : ∀ l < t,
      i / d.ABU ^ t / d.ACU ^ t / d.AC ^ t / d.AB ^ l % d.AB =
        i' / d.ABU ^ t / d.ACU ^ t / d.AC ^ t / d.AB ^ l % d.AB ∧
      i / d.ABU ^ t / d.ACU ^ t % d.AC ^ t / d.AC ^ l % d.AC =
        i' / d.ABU ^ t / d.ACU ^ t % d.AC ^ t / d.AC ^ l % d.AC ∧
      i / d.ABU ^ t % d.ACU ^ t / d.ACU ^ l % d.ACU = i' / d.ABU ^ t % d.ACU ^ t / d.ACU ^ l % d.ACU ∧
      i % d.ABU ^ t / d.ABU ^ l % d.ABU = i' % d.ABU ^ t / d.ABU ^ l % d.ABU := fun l hl => by
    have e := hdig l hl
    rw [ipPX_dig t hd _ _ _ _ hl, ipPX_dig t hd _ _ _ _ hl] at e
    have a := ipXb_dec d (ab := i / d.ABU ^ t / d.ACU ^ t / d.AC ^ t / d.AB ^ l % d.AB)
      (Nat.mod_lt _ (by omega : 0 < d.AC)) (Nat.mod_lt _ (by omega : 0 < d.ACU))
      (Nat.mod_lt _ (by omega : 0 < d.ABU))
      (ac := i / d.ABU ^ t / d.ACU ^ t % d.AC ^ t / d.AC ^ l % d.AC)
      (acu := i / d.ABU ^ t % d.ACU ^ t / d.ACU ^ l % d.ACU)
      (abu := i % d.ABU ^ t / d.ABU ^ l % d.ABU)
    have b := ipXb_dec d (ab := i' / d.ABU ^ t / d.ACU ^ t / d.AC ^ t / d.AB ^ l % d.AB)
      (Nat.mod_lt _ (by omega : 0 < d.AC)) (Nat.mod_lt _ (by omega : 0 < d.ACU))
      (Nat.mod_lt _ (by omega : 0 < d.ABU))
      (ac := i' / d.ABU ^ t / d.ACU ^ t % d.AC ^ t / d.AC ^ l % d.AC)
      (acu := i' / d.ABU ^ t % d.ACU ^ t / d.ACU ^ l % d.ACU)
      (abu := i' % d.ABU ^ t / d.ABU ^ l % d.ABU)
    rw [e] at a
    exact ⟨a.1.symm.trans b.1, a.2.1.symm.trans b.2.1, a.2.2.1.symm.trans b.2.2.1,
      a.2.2.2.symm.trans b.2.2.2⟩
  have e1 := ipn_digits_eq p2 t _ _ (hb i hi) (hb i' hi') fun l hl => (key l hl).1
  have e2 := ipn_digits_eq p3 t _ _ (Nat.mod_lt _ (hp _ p3)) (Nat.mod_lt _ (hp _ p3))
    fun l hl => (key l hl).2.1
  have e3 := ipn_digits_eq p4 t _ _ (Nat.mod_lt _ (hp _ p4)) (Nat.mod_lt _ (hp _ p4))
    fun l hl => (key l hl).2.2.1
  have e4 := ipn_digits_eq p5 t _ _ (Nat.mod_lt _ (hp _ p5)) (Nat.mod_lt _ (hp _ p5))
    fun l hl => (key l hl).2.2.2
  rw [enc i, enc i', e1, e2, e3, e4]

theorem ipTYf_inj (t i i' : ℕ) (hi : i < d.BC ^ t * d.AB ^ t * d.ABU ^ t)
    (hi' : i' < d.BC ^ t * d.AB ^ t * d.ABU ^ t) (h : ipTYf d t i = ipTYf d t i') :
    i = i' := by
  have hd' := hd
  obtain ⟨p1, p2, p3, p4, p5, p6⟩ := hd'
  have hp : ∀ D, 1 ≤ D → 0 < D ^ t := fun D h => pow_pos (by omega) _
  have hb : ∀ j, j < d.BC ^ t * d.AB ^ t * d.ABU ^ t →
      j / d.ABU ^ t / d.AB ^ t < d.BC ^ t := fun j hj => by
    apply Nat.div_lt_of_lt_mul; apply Nat.div_lt_of_lt_mul
    calc j < d.BC ^ t * d.AB ^ t * d.ABU ^ t := hj
      _ = _ := by ring
  have enc : ∀ j, j = (j / d.ABU ^ t / d.AB ^ t * d.AB ^ t + j / d.ABU ^ t % d.AB ^ t) *
      d.ABU ^ t + j % d.ABU ^ t := fun j => by
    rw [Nat.div_add_mod' (j / d.ABU ^ t) (d.AB ^ t), Nat.div_add_mod' j (d.ABU ^ t)]
  rw [ipTYf, enc i, enc i', ipTY_val d t (hb i hi) (Nat.mod_lt _ (hp _ p2))
    (Nat.mod_lt _ (hp _ p5)), ipTY_val d t (hb i' hi') (Nat.mod_lt _ (hp _ p2))
    (Nat.mod_lt _ (hp _ p5))] at h
  have hdig : ∀ l < t, _ := fun l hl => congrArg (· / ipYs d ^ l % ipYs d) h
  have key : ∀ l < t,
      i / d.ABU ^ t / d.AB ^ t / d.BC ^ l % d.BC = i' / d.ABU ^ t / d.AB ^ t / d.BC ^ l % d.BC ∧
      i / d.ABU ^ t % d.AB ^ t / d.AB ^ l % d.AB = i' / d.ABU ^ t % d.AB ^ t / d.AB ^ l % d.AB ∧
      i % d.ABU ^ t / d.ABU ^ l % d.ABU = i' % d.ABU ^ t / d.ABU ^ l % d.ABU := fun l hl => by
    have e := hdig l hl
    rw [ipPY_dig t hd _ _ _ hl, ipPY_dig t hd _ _ _ hl] at e
    have a := ipYb_dec d (bc := i / d.ABU ^ t / d.AB ^ t / d.BC ^ l % d.BC)
      (Nat.mod_lt _ (by omega : 0 < d.AB)) (Nat.mod_lt _ (by omega : 0 < d.ABU))
      (ab := i / d.ABU ^ t % d.AB ^ t / d.AB ^ l % d.AB)
      (abu := i % d.ABU ^ t / d.ABU ^ l % d.ABU)
    have b := ipYb_dec d (bc := i' / d.ABU ^ t / d.AB ^ t / d.BC ^ l % d.BC)
      (Nat.mod_lt _ (by omega : 0 < d.AB)) (Nat.mod_lt _ (by omega : 0 < d.ABU))
      (ab := i' / d.ABU ^ t % d.AB ^ t / d.AB ^ l % d.AB)
      (abu := i' % d.ABU ^ t / d.ABU ^ l % d.ABU)
    rw [e] at a
    exact ⟨a.1.symm.trans b.1, a.2.1.symm.trans b.2.1, a.2.2.symm.trans b.2.2⟩
  have e1 := ipn_digits_eq p1 t _ _ (hb i hi) (hb i' hi') fun l hl => (key l hl).1
  have e2 := ipn_digits_eq p2 t _ _ (Nat.mod_lt _ (hp _ p2)) (Nat.mod_lt _ (hp _ p2))
    fun l hl => (key l hl).2.1
  have e3 := ipn_digits_eq p5 t _ _ (Nat.mod_lt _ (hp _ p5)) (Nat.mod_lt _ (hp _ p5))
    fun l hl => (key l hl).2.2
  rw [enc i, enc i', e1, e2, e3]

end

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
# IP-N: the core, phase 4 helpers (three kinds of levels: `F^q G^r Toom^m`)
-/

namespace APSPResearch
namespace Modular

open Light ThreeSumApsp Finset

/-- Three blocks of copies. -/
abbrev ipnRep3 {α : Type} (q r m : ℕ) (a b c : α) : List α :=
  List.replicate q a ++ List.replicate r b ++ List.replicate m c

theorem ipn_rep3_len {α : Type} (q r m : ℕ) (a b c : α) : (ipnRep3 q r m a b c).length = q + r + m := by
  simp [ipnRep3]; omega

theorem ipn_rep3_map {α β : Type} (f : α → β) (q r m : ℕ) (a b c : α) :
    (ipnRep3 q r m a b c).map f = ipnRep3 q r m (f a) (f b) (f c) := by
  simp [ipnRep3, List.map_replicate]

theorem ipn_rep3_prod (q r m : ℕ) (a b c : ℕ) : (ipnRep3 q r m a b c).prod = a ^ q * b ^ r * c ^ m := by
  simp [ipnRep3, List.prod_append, List.prod_replicate]; ring

theorem ipn_rep3_mem {α : Type} {q r m : ℕ} {a b c x : α} (h : x ∈ ipnRep3 q r m a b c) :
    (1 ≤ q ∧ x = a) ∨ (1 ≤ r ∧ x = b) ∨ (1 ≤ m ∧ x = c) := by
  simp only [ipnRep3, List.mem_append, List.mem_replicate] at h
  rcases h with (⟨h1, rfl⟩ | ⟨h1, rfl⟩) | ⟨h1, rfl⟩
  · exact Or.inl ⟨by omega, rfl⟩
  · exact Or.inr (Or.inl ⟨by omega, rfl⟩)
  · exact Or.inr (Or.inr ⟨by omega, rfl⟩)

theorem ipn_rep3_get {α : Type} (q r m : ℕ) (a b c : α) (l : ℕ) (h : l < (ipnRep3 q r m a b c).length) :
    (ipnRep3 q r m a b c)[l] = if l < q then a else if l < q + r then b else c := by
  simp only [ipnRep3]
  by_cases h1 : l < q + r
  · rw [List.getElem_append_left (by simpa using h1)]
    by_cases h2 : l < q
    · rw [List.getElem_append_left (by simpa using h2)]; simp [h2]
    · rw [List.getElem_append_right (by simpa using h2)]; simp [h2, h1]
  · rw [List.getElem_append_right (by simpa using h1)]
    simp [h1, show ¬ l < q by omega]

theorem ipn_desc_append : ∀ (l1 l2 : List PpMat) (u1 u2 : List ℕ), l1.length = u1.length →
    ppDesc (l1 ++ l2) (u1 ++ u2) = ppDesc l1 u1 ++ ppDesc l2 u2
  | [], l2, [], u2, _ => by simp [ppDesc]
  | A :: l1, l2, u :: u1, u2, h => by
    simp only [List.cons_append, ppDesc, List.append_assoc]
    rw [ipn_desc_append l1 l2 u1 u2 (by simpa using h)]
  | [], _, _ :: _, _, h => by simp at h
  | _ :: _, _, [], _, h => by simp at h

theorem ipn_desc_len : ∀ (l : List PpMat) (u : List ℕ), l.length = u.length →
    (ppDesc l u).length = 3 * l.length
  | [], [], _ => by simp [ppDesc]
  | A :: l, u :: us, h => by
    simp only [ppDesc, List.length_append, List.length_cons]
    rw [ipn_desc_len l us (by simpa using h)]; simp; ring
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

theorem ipn_seg_append {μ : ℕ → ℤ} {a : ℕ} {l1 l2 : List ℤ} (h1 : Seg μ a l1)
    (h2 : Seg μ (a + l1.length) l2) : Seg μ a (l1 ++ l2) := by
  intro i hi
  by_cases h : i < l1.length
  · rw [List.getElem_append_left h]; exact h1 i h
  · rw [List.getElem_append_right (by omega)]
    have := h2 (i - l1.length) (by simp at hi; omega)
    rw [← this]; congr 1; omega

theorem ipn_descWord_congr (q X1 R1 X1' R1' u1 X2 R2 u2 : ℕ) (h : q = 0 ∨ (X1 = X1' ∧ R1 = R1')) :
    ppDescWord q X1 R1 u1 X2 R2 u2 = ppDescWord q X1' R1' u1 X2 R2 u2 := by
  rcases h with rfl | ⟨rfl, rfl⟩
  · funext i; simp [ppDescWord]
  · rfl

/-- The descriptor array of three blocks, from the words of two calls. -/
theorem ipn_desc3_seg {μ : ℕ → ℤ} {dst q r m : ℕ} {A1 A2 A3 : PpMat} {u1 u2 u3 : ℕ}
    (h1 : ∀ i < 3 * (q + r), μ (dst + i) = ppDescWord q A1.X A1.R u1 A2.X A2.R u2 i)
    (h2 : ∀ i < 3 * (m + 0), μ (dst + 3 * (q + r) + i) = ppDescWord m A3.X A3.R u3 0 0 0 i) :
    Seg μ dst (ppDesc (ipnRep3 q r m A1 A2 A3) (ipnRep3 q r m u1 u2 u3)) := by
  have s1 := ppDesc_rep_seg (A₁ := A1) (A₂ := A2) (u₁ := u1) (u₂ := u2) h1
  have s2 := ppDesc_rep_seg (n := m) (m := 0) (A₁ := A3) (A₂ := ⟨0, 0, []⟩) (u₁ := u3) (u₂ := 0)
    (dst := dst + 3 * (q + r)) h2
  simp only [List.replicate_zero, List.append_nil] at s2
  simp only [ipnRep3]
  rw [ipn_desc_append _ _ _ _ (by simp)]
  refine ipn_seg_append s1 ?_
  rw [ipn_desc_len _ _ (by simp)]
  simpa using s2

/-- Tables of three blocks. -/
theorem ipn_tables3 {μ : ℕ → ℤ} {A1 A2 A3 : PpMat} {u1 u2 u3 : ℕ} (q r m : ℕ)
    (h1 : 1 ≤ q → Seg μ u1 A1.M ∧ A1.M.length = A1.R * A1.X)
    (h2 : 1 ≤ r → Seg μ u2 A2.M ∧ A2.M.length = A2.R * A2.X)
    (h3 : 1 ≤ m → Seg μ u3 A3.M ∧ A3.M.length = A3.R * A3.X) :
    PpTables μ (ipnRep3 q r m A1 A2 A3) (ipnRep3 q r m u1 u2 u3) := by
  refine ⟨by simp, fun l h h' => ?_⟩
  rw [ipn_rep3_get _ _ _ _ _ _ l h, ipn_rep3_get _ _ _ _ _ _ l h']
  simp only [ipn_rep3_len] at h
  split_ifs with a b
  · exact h1 (by omega)
  · exact h2 (by omega)
  · exact h3 (by omega)

theorem ipn_tabb3 {A1 A2 A3 : PpMat} {u1 u2 u3 F q r m : ℕ} (h1 : 1 ≤ q → u1 + A1.R * A1.X ≤ F)
    (h2 : 1 ≤ r → u2 + A2.R * A2.X ≤ F) (h3 : 1 ≤ m → u3 + A3.R * A3.X ≤ F) :
    ∀ l (h : l < (ipnRep3 q r m A1 A2 A3).length) (h' : l < (ipnRep3 q r m u1 u2 u3).length),
      (ipnRep3 q r m u1 u2 u3)[l] + (ipnRep3 q r m A1 A2 A3)[l].R *
        (ipnRep3 q r m A1 A2 A3)[l].X ≤ F := by
  intro l h h'
  rw [ipn_rep3_get _ _ _ _ _ _ l h, ipn_rep3_get _ _ _ _ _ _ l h']
  simp only [ipn_rep3_len] at h
  split_ifs with a b
  · exact h1 (by omega)
  · exact h2 (by omega)
  · exact h3 (by omega)

theorem ipn_stage3 (A1 A2 A3 : PpMat) (q r m K1 K2 K3 j : ℕ) (h1 : 1 ≤ q → A1.R ≤ K1 ∧ A1.X ≤ K1)
    (h2 : 1 ≤ r → A2.R ≤ K2 ∧ A2.X ≤ K2) (h3 : 1 ≤ m → A3.R ≤ K3 ∧ A3.X ≤ K3) :
    ppStageSize (ipnRep3 q r m A1 A2 A3) j ≤ K1 ^ q * K2 ^ r * K3 ^ m := by
  refine (pqt_stage_le _ j).trans ?_
  rw [ipn_rep3_map, ipn_rep3_prod]
  have e : ∀ (n K : ℕ) (A : PpMat), (1 ≤ n → A.R ≤ K ∧ A.X ≤ K) → max A.R A.X ^ n ≤ K ^ n :=
    fun n K A h => by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp
      · exact Nat.pow_le_pow_left (max_le (h hn).1 (h hn).2) _
  exact Nat.mul_le_mul (Nat.mul_le_mul (e q K1 A1 h1) (e r K2 A2 h2)) (e m K3 A3 h3)

theorem ipn_pow_cond {a b n : ℕ} (h : 1 ≤ n → a = b) : a ^ n = b ^ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [h hn]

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
# IP-N: the core, phase 4 (scatter, scatter, evaluate, gather)
-/

namespace APSPResearch
namespace Modular

open Light ThreeSumApsp Finset

namespace IpCA
variable (A : IpCA) (c : PpConv) (F : PpFormula) (φ : ℕ → ℤ)

def Fm : ℕ := (2 * c.b - 1) ^ A.m c

/-- The level list of the core. -/
def Fs : List PpFormula := ipFs A.d φ F A.nq A.r c (A.m c)

/-- Scatter value bound. -/
def V0 : ℕ := (ipXs A.d ^ A.t * A.L + ipYs A.d ^ A.t * A.L) * A.Bd

/-- The value bound of the evaluator. -/
def Bv : ℕ :=
  ipnBeta ipnMB ((A.Fs c F φ).map PpFormula.U) * ipnBeta ipnMB ((A.Fs c F φ).map PpFormula.V) *
    ipnBeta ipnMB ((A.Fs c F φ).map PpFormula.W) * (A.V0 + 1) ^ 2

/-- A uniform entry bound. -/
def Bt : ℕ :=
  ipnMB F.U + ipnMB F.V + ipnMB F.W + ipnMB (ipGU A.d) + ipnMB (ipGV A.d) +
    (if 1 ≤ A.r then ipnMB (ipGW A.d φ) else 0) +
    ipnMB c.Um + ipnMB c.Vm + ipnMB c.Wm

/-- A bound of the input sizes of all levels. -/
def Xmax : ℕ := A.szF + A.Mx + 2 * c.b

def Dt : ℕ := 80 * Nat.size (A.Fm c * A.Bv c F φ) + 80

/-- The word need of phase 4. -/
def W4 : ℕ := (A.Xmax c + 1) * A.Bt c F φ * A.Bv c F φ + (2 * A.Fm c + 2) * A.Bv c F φ + A.Dv c + 2

/-- The cells of phase 4 above `feT`. -/
def C4 : ℕ := 2 * A.Tsz c + A.nl c + 1 + 2 * A.Sz c + 2 * Nat.size ((2 * A.Fm c + 2) * A.Bv c F φ) + 2

def T4 : ℕ :=
  ppScatterTime (ipXs A.d ^ A.t) 1 A.L (ipXs A.d ^ A.t * c.b ^ A.m c) +
  ppScatterTime (ipYs A.d ^ A.t) 1 A.L (ipYs A.d ^ A.t * c.b ^ A.m c) +
  ppEvalTime ((A.Fs c F φ).map PpFormula.U) ((A.Fs c F φ).map PpFormula.V)
    ((A.Fs c F φ).map PpFormula.W) +
  ppGatherTime (ipZs A.d ^ A.t) 1 A.L (A.Fm c) (A.Dt c F φ) + 200

end IpCA

/-- The facts on the entry formula that phase 4 uses (vacuous when `q = 0`). -/
def IpnFFacts (A : IpCA) (F : PpFormula) (μ : ℕ → ℤ) : Prop :=
  1 ≤ A.nq → F.U.R = A.RF ∧ F.U.X = A.XF ∧ F.V.X = A.YF ∧ F.W.R = A.ZF ∧ F.s = (A.scF : ℤ) ∧
    F.U.R ≤ A.szF ∧ F.U.X ≤ A.szF ∧ F.V.X ≤ A.szF ∧ F.W.R ≤ A.szF ∧
    F.U.M.length = F.U.R * F.U.X ∧ F.V.M.length = F.V.R * F.V.X ∧
    F.W.M.length = F.W.R * F.W.X ∧ Seg μ A.uF F.U.M ∧ Seg μ A.vF F.V.M ∧ Seg μ A.wF F.W.M ∧
    A.uF + F.U.M.length ≤ A.fr ∧ A.vF + F.V.M.length ≤ A.fr ∧ A.wF + F.W.M.length ≤ A.fr

theorem ipn_nX (x : IncProdInst) : x.nAB * x.nAC * x.nACU * x.nABU = ipXs x.d ^ x.t := by
  simp [IncProdInst.nAB, IncProdInst.nAC, IncProdInst.nACU, IncProdInst.nABU, ipXs, mul_pow]
theorem ipn_nY (x : IncProdInst) : x.nBC * x.nAB * x.nABU = ipYs x.d ^ x.t := by
  simp [IncProdInst.nBC, IncProdInst.nAB, IncProdInst.nABU, ipYs, mul_pow]
theorem ipn_nZ (x : IncProdInst) : x.nBC * x.nAC * x.nACU * x.nCU = ipZs x.d ^ x.t := by
  simp [IncProdInst.nBC, IncProdInst.nAC, IncProdInst.nACU, IncProdInst.nCU, ipZs, mul_pow]

theorem ipn_scat_fit {f : ℕ → ℕ} {n bm L : ℕ} (hf : ∀ i < n, f i < n) (h0 : f 0 = 0) (hL : L ≤ bm) :
    ∀ i < n, ∀ k < 1, ∀ e < L, (f i + f k) * bm + e < n * bm := by
  intro i hi k hk e he
  have hk0 : k = 0 := by omega
  subst hk0
  rw [h0, add_zero]
  calc f i * bm + e < f i * bm + bm := by omega
    _ = (f i + 1) * bm := by ring
    _ ≤ n * bm := Nat.mul_le_mul_right _ (hf i hi)

theorem ipn_scat_inj {f : ℕ → ℕ} {n bm L : ℕ} (hinj : ∀ i < n, ∀ i' < n, f i = f i' → i = i')
    (h0 : f 0 = 0) (hL : L ≤ bm) :
    ∀ i < n, ∀ k < 1, ∀ e < L, ∀ i' < n, ∀ k' < 1, ∀ e' < L,
      (f i + f k) * bm + e = (f i' + f k') * bm + e' → i = i' ∧ k = k' ∧ e = e' := by
  intro i hi k hk e he i' hi' k' hk' e' he' h
  have hk0 : k = 0 := by omega
  have hk0' : k' = 0 := by omega
  subst hk0 hk0'
  rw [h0, add_zero, add_zero] at h
  have hb : 0 < bm := by omega
  have h1 : (f i * bm + e) / bm = (f i' * bm + e') / bm := by rw [h]
  have h2 : (f i * bm + e) % bm = (f i' * bm + e') % bm := by rw [h]
  rw [show f i * bm + e = e + bm * f i by ring, show f i' * bm + e' = e' + bm * f i' by ring,
    Nat.add_mul_div_left _ _ hb, Nat.add_mul_div_left _ _ hb, Nat.div_eq_of_lt (by omega),
    Nat.div_eq_of_lt (by omega)] at h1
  rw [show f i * bm + e = e + bm * f i by ring, show f i' * bm + e' = e' + bm * f i' by ring,
    Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)] at h2
  exact ⟨hinj i hi i' hi' (by omega), rfl, h2⟩

theorem ipn_out_seg {μ : ℕ → ℤ} (x : IncProdInst)
    (h : ∀ j < x.nBC * x.nAC * x.nACU * x.nCU, ∀ e < 2 * x.L - 1,
      μ (x.c + j * (2 * x.L - 1) + e) = incProdCoeff x (j / x.nCU / x.nACU / x.nAC)
        (j / x.nCU / x.nACU % x.nAC) (j / x.nCU % x.nACU) (j % x.nCU) e) :
    Seg μ x.c (incProdList x) := by
  intro k hk
  simp only [incProdList, List.length_map, List.length_range, IncProdInst.lenZ] at hk
  simp only [incProdList, List.getElem_map, List.getElem_range]
  set E := 2 * x.L - 1
  have hE : 0 < E := by
    rcases Nat.eq_zero_or_pos E with h0 | h0
    · rw [h0, mul_zero] at hk; omega
    · exact h0
  have hq : k / E < x.nBC * x.nAC * x.nACU * x.nCU := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hk)
  rw [← h (k / E) hq (k % E) (Nat.mod_lt _ hE), Nat.add_assoc, Nat.div_add_mod' k E]

/-- The level lists as three blocks. -/
theorem ipn_FsU (d : ShareDims) (φ : ℕ → ℤ) (F : PpFormula) (q r : ℕ) (c : PpConv) (m : ℕ) :
    (ipFs d φ F q r c m).map PpFormula.U = ipnRep3 q r m F.U (ipGU d) c.Um := by
  simp [ipFs, ipnRep3, List.map_replicate]; rfl
theorem ipn_FsV (d : ShareDims) (φ : ℕ → ℤ) (F : PpFormula) (q r : ℕ) (c : PpConv) (m : ℕ) :
    (ipFs d φ F q r c m).map PpFormula.V = ipnRep3 q r m F.V (ipGV d) c.Vm := by
  simp [ipFs, ipnRep3, List.map_replicate]; rfl
theorem ipn_FsW (d : ShareDims) (φ : ℕ → ℤ) (F : PpFormula) (q r : ℕ) (c : PpConv) (m : ℕ) :
    (ipFs d φ F q r c m).map PpFormula.W = ipnRep3 q r m F.W (ipGW d φ) c.Wm := by
  simp [ipFs, ipnRep3, List.map_replicate]; rfl

theorem ipn_rs3 (q r m : ℕ) (A1 A2 A3 : PpMat) :
    ppRs (ipnRep3 q r m A1 A2 A3) = A1.R ^ q * A2.R ^ r * A3.R ^ m := by
  unfold ppRs; rw [ipn_rep3_map, ipn_rep3_prod]
theorem ipn_xs3 (q r m : ℕ) (A1 A2 A3 : PpMat) :
    ppXs (ipnRep3 q r m A1 A2 A3) = A1.X ^ q * A2.X ^ r * A3.X ^ m := by
  unfold ppXs; rw [ipn_rep3_map, ipn_rep3_prod]

theorem ipnBeta_pos (bt : PpMat → ℕ) (As : List PpMat) (h : ∀ A ∈ As, 1 ≤ A.X * bt A) :
    1 ≤ ipnBeta bt As := by
  have := ipnBeta_take_le bt As h 0
  simpa [ipnBeta] using this

theorem ipnMB_pos (A : PpMat) : 1 ≤ ipnMB A := by unfold ipnMB; omega

theorem ipn_mem9 {α : Type} {q r m : ℕ} {a1 a2 a3 b1 b2 b3 c1 c2 c3 A : α}
    (h : A ∈ ipnRep3 q r m a1 a2 a3 ++ ipnRep3 q r m b1 b2 b3 ++ ipnRep3 q r m c1 c2 c3) :
    (1 ≤ q ∧ (A = a1 ∨ A = b1 ∨ A = c1)) ∨ (1 ≤ r ∧ (A = a2 ∨ A = b2 ∨ A = c2)) ∨
      (1 ≤ m ∧ (A = a3 ∨ A = b3 ∨ A = c3)) := by
  rw [List.mem_append, List.mem_append] at h
  rcases h with (h | h) | h <;> rcases ipn_rep3_mem h with ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ <;>
    simp_all

theorem ipn_bv_le (KL KR KO V : ℕ) (h1 : 1 ≤ KL) (h2 : 1 ≤ KR) (h3 : 1 ≤ KO) :
    KL * V ≤ KL * KR * KO * (V + 1) ^ 2 ∧ KR * V ≤ KL * KR * KO * (V + 1) ^ 2 ∧
      KO * (KL * V * (KR * V)) ≤ KL * KR * KO * (V + 1) ^ 2 := by
  have a : V ≤ (V + 1) ^ 2 := by nlinarith
  have b : V * V ≤ (V + 1) ^ 2 := by nlinarith
  have c1 : KL ≤ KL * KR * KO := by
    calc KL ≤ KL * KR := Nat.le_mul_of_pos_right _ (by omega)
      _ ≤ KL * KR * KO := Nat.le_mul_of_pos_right _ (by omega)
  have c2 : KR ≤ KL * KR * KO := by
    calc KR ≤ KL * KR := Nat.le_mul_of_pos_left _ (by omega)
      _ ≤ KL * KR * KO := Nat.le_mul_of_pos_right _ (by omega)
  refine ⟨Nat.mul_le_mul c1 a, Nat.mul_le_mul c2 a, ?_⟩
  calc KO * (KL * V * (KR * V)) = KL * KR * KO * (V * V) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ b

macro "ipn_args" : tactic => `(tactic| (refine ⟨?_, ?_⟩ <;>
  simp [List.forall_mem_cons, Expr.Safe, Expr.val, frame, IpCA.L2, IpCA.L0, IpCA.pw, IpCA.layL,
    Op.eval, Limits.Addr, abs_le] <;> (try push_cast) <;> (try and_intros) <;> (try omega) <;>
    (try rfl)))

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
# IP-N: the core, phase 4 (scatter, scatter, evaluate, gather)
-/

namespace APSPResearch
namespace Modular

open Light ThreeSumApsp Finset

set_option maxHeartbeats 16000000 in
theorem ipn_phase4 {lim : Limits} {P : Program} {d : ℕ} {μ : ℕ → ℤ} (A : IpCA) (c : PpConv)
    (F : PpFormula) (x : IncProdInst) (z : ℤ)
    (hScat : P[5]? = some ppScatterBody) (hEval : P[1]? = some (ppEvalBody 2))
    (hKron : P[2]? = some (ppKronBody 3)) (hMode : P[3]? = some ppModeBody)
    (hGath : P[6]? = some (ppGatherBody 7)) (hDiv : P[7]? = some ppDivBody)
    (hpos : IpnPos A.d) (hs : 1 ≤ A.s) (hRF : 1 ≤ A.RF) (hscF : 1 ≤ A.scF)
    (hx : x.d = A.d ∧ x.t = A.t ∧ x.L = A.L ∧ x.a = A.a ∧ x.b = A.b ∧ x.c = A.c ∧ x.Bd = A.Bd)
    (hL1 : 1 ≤ A.L) (hlenX : x.X.length = x.lenX) (hlenY : x.Y.length = x.lenY)
    (hsegX : Seg μ A.a x.X) (hsegY : Seg μ A.b x.Y)
    (hbdX : ∀ v ∈ x.X, |v| ≤ A.Bd) (hbdY : ∀ v ∈ x.Y, |v| ≤ A.Bd)
    (hbelow : A.a + x.lenX ≤ A.fr ∧ A.b + x.lenY ≤ A.fr ∧ A.c + x.lenZ ≤ A.fr)
    (hF : IpFHyp A.d x.Φ F A.nq A.s) (hFA : IpnFFacts A F μ)
    (hToom : Seg μ (A.fr + 2) (ipToomWords c))
    (hGU : Seg μ (A.GU c) (ipGU A.d).M) (hGV : Seg μ (A.GV c) (ipGV A.d).M)
    (hGW : Seg μ (A.GW c) (ipGW A.d (fun i => x.Φ.getD i 0)).M)
    (hTabs : IpTabs A c μ) (hDescs : A.Descs c μ)
    (hW : ((A.W4 c F (fun i => x.Φ.getD i 0) : ℕ) : ℤ) ≤ lim.word)
    (hsw : (lim.space : ℤ) ≤ lim.word)
    (hsp : A.feT c + A.C4 c F (fun i => x.Φ.getD i 0) ≤ lim.space) (hd : d + 3 ≤ lim.depth) :
    Ends lim P d ipCRun ⟨frame (A.L2 c ++ [z]), μ⟩ (A.T4 c F (fun i => x.Φ.getD i 0))
      fun σ' => Seg σ'.mem A.c (incProdList x) ∧ KeptBut μ σ'.mem (A.pa c) A.c x.lenZ := by
  obtain ⟨hxd, hxt, hxL, hxa, hxb, hxc, hxB⟩ := hx
  set φ : ℕ → ℤ := fun i => x.Φ.getD i 0 with hφ
  have hb := c.two_le
  have hX := ipXs_pos hpos; have hY := ipYs_pos hpos; have hZ := ipZs_pos hpos
  obtain ⟨p1, p2, p3, p4, p5, p6⟩ := hpos
  set q := A.nq with hq
  set r := A.r with hr
  set m := A.m c with hm
  have ht : A.t = q * A.s + r := (Nat.div_add_mod' A.t A.s).symm
  have hRG : A.RG = ipXs A.d * ipYs A.d := rfl
  have hRG1 : 1 ≤ A.RG := by rw [hRG]; exact Nat.one_le_iff_ne_zero.2 (by positivity)
  have hXRG : ipXs A.d ≤ A.RG := by rw [hRG]; exact Nat.le_mul_of_pos_right _ (by omega)
  have hYRG : ipYs A.d ≤ A.RG := by rw [hRG]; exact Nat.le_mul_of_pos_left _ (by omega)
  have hMx1 : A.RG ≤ A.Mx := le_max_left _ _
  have hMx2 : ipZs A.d ≤ A.Mx := le_max_right _ _
  -- sizes
  set Xt := ipXs A.d ^ A.t with hXt
  set Yt := ipYs A.d ^ A.t with hYt
  set Zt := ipZs A.d ^ A.t with hZt
  set bm := c.b ^ m with hbm
  set Fm := (2 * c.b - 1) ^ m with hFm
  have eFm : A.Fm c = Fm := rfl
  have hXt1 : 1 ≤ Xt := Nat.one_le_pow _ _ (by omega)
  have hYt1 : 1 ≤ Yt := Nat.one_le_pow _ _ (by omega)
  have hZt1 : 1 ≤ Zt := Nat.one_le_pow _ _ (by omega)
  have hbm1 : 1 ≤ bm := Nat.one_le_pow _ _ (by omega)
  have hFm1 : 1 ≤ Fm := Nat.one_le_pow _ _ (by omega)
  have hbF : bm ≤ Fm := Nat.pow_le_pow_left (by omega) _
  have hLb : A.L ≤ bm := Nat.le_pow_clog (by omega) _
  have hlX : x.lenX = Xt * A.L := by
    unfold IncProdInst.lenX; rw [ipn_nX, hxd, hxt, hxL]
  have hlY : x.lenY = Yt * A.L := by
    unfold IncProdInst.lenY; rw [ipn_nY, hxd, hxt, hxL]
  have hlZ : x.lenZ = Zt * (2 * A.L - 1) := by
    unfold IncProdInst.lenZ; rw [ipn_nZ, hxd, hxt, hxL]
  -- layout
  have lTY : A.TY c = A.TX c + Xt := rfl
  have lTZ : A.TZ c = A.TY c + Yt := rfl
  have lcol : A.colT c = A.TZ c + Zt := rfl
  have lpa : A.pa c = A.colT c + Fm := rfl
  have lpb : A.pb c = A.pa c + Xt * bm := rfl
  have lres : A.res c = A.pb c + Yt * bm := rfl
  have lfe : A.feT c = A.res c + Zt * Fm := rfl
  have lR : A.dR c = A.dL c + 3 * A.nl c := rfl
  have lO : A.dO c = A.dR c + 3 * A.nl c := rfl
  have lGU : A.GU c = A.dO c + 3 * A.nl c := rfl
  have lL : A.dL c = A.fr + ipOffEnd c := rfl
  have lnl : A.nl c = q + r + m := rfl
  have lGV : A.GV c = A.GU c + A.RG * ipXs A.d := rfl
  have lGW : A.GW c = A.GV c + A.RG * ipYs A.d := rfl
  have lAU : A.AU c = A.GW c + ipZs A.d * A.RG := rfl
  have lAV : A.AV c = A.AU c + A.RG := rfl
  have lAW : A.AW c = A.AV c + A.RG := rfl
  have lPW : A.PW c = A.AW c + ipN6 A.d := rfl
  have lTX : A.TX c = A.PW c + ipN6 A.d := rfl
  have lE : ipOffEnd c = ipOffTW c + c.Wm.M.length := rfl
  have lTW : ipOffTW c = ipOffTV c + c.Vm.M.length := rfl
  have lTV : ipOffTV c = 2 + c.Um.M.length := rfl
  have lUm : c.Um.M.length = (2 * c.b - 1) * c.b := ppMatOf_len' _ _ _
  have lVm : c.Vm.M.length = (2 * c.b - 1) * c.b := ppMatOf_len' _ _ _
  have lWm : c.Wm.M.length = (2 * c.b - 1) * (2 * c.b - 1) := ppMatOf_len' _ _ _
  have hfeS : A.feT c ≤ lim.space := by omega
  have hspw : ∀ n : ℕ, n ≤ lim.space → (n : ℤ) ≤ lim.word := fun n h =>
    le_trans (by exact_mod_cast h) hsw
  have hL2 := ipn_L2_len A c
  have hpos : IpnPos A.d := ⟨p1, p2, p3, p4, p5, p6⟩
  obtain ⟨tAU, tAV, tAW, tPW, tTX, tTY, tTZ, tCol⟩ := hTabs
  have eX : Xt = A.d.AB ^ A.t * A.d.AC ^ A.t * A.d.ACU ^ A.t * A.d.ABU ^ A.t := by
    simp [hXt, ipXs, mul_pow]
  have eY : Yt = A.d.BC ^ A.t * A.d.AB ^ A.t * A.d.ABU ^ A.t := by simp [hYt, ipYs, mul_pow]
  have eZ : Zt = A.d.BC ^ A.t * A.d.AC ^ A.t * A.d.ACU ^ A.t * A.d.CU ^ A.t := by
    simp [hZt, ipZs, mul_pow]
  have hTXlt : ∀ i < Xt, ipTXf A.d A.t i < Xt := fun i hi => ipTX_dec hpos A.t i (eX ▸ hi)
  have hTYlt : ∀ i < Yt, ipTYf A.d A.t i < Yt := fun i hi => ipTY_dec hpos A.t i (eY ▸ hi)
  have hTZlt : ∀ i < Zt, ipTZf A.d A.t i < Zt := fun i hi => ipTZ_dec hpos A.t i (eZ ▸ hi)
  have hTXinj : ∀ i < Xt, ∀ i' < Xt, ipTXf A.d A.t i = ipTXf A.d A.t i' → i = i' :=
    fun i hi i' hi' h => ipTXf_inj hpos A.t i i' (eX ▸ hi) (eX ▸ hi') h
  have hTYinj : ∀ i < Yt, ∀ i' < Yt, ipTYf A.d A.t i = ipTYf A.d A.t i' → i = i' :=
    fun i hi i' hi' h => ipTYf_inj hpos A.t i i' (eY ▸ hi) (eY ▸ hi') h
  have hTX0 := ipTXf_zero A.d A.t
  have hTY0 := ipTYf_zero A.d A.t
  have hTZ0 := ipTZf_zero A.d A.t
  have hXbm : bm ≤ Xt * bm := Nat.le_mul_of_pos_left _ (by omega)
  have hYbm : bm ≤ Yt * bm := Nat.le_mul_of_pos_left _ (by omega)
  have hZF : Fm ≤ Zt * Fm := Nat.le_mul_of_pos_left _ (by omega)
  have hXL : Xt * A.L ≤ Xt * bm := Nat.mul_le_mul_left _ hLb
  have hYL : Yt * A.L ≤ Yt * bm := Nat.mul_le_mul_left _ hLb
  obtain ⟨hbA, hbB, hbC⟩ := hbelow
  have hfrL : A.fr + 2 ≤ A.dL c := by rw [lL, lE, lTW, lTV]; omega
  -- the levels
  set Ls := ipnRep3 q r m F.U (ipGU A.d) c.Um with hLs
  set Rs := ipnRep3 q r m F.V (ipGV A.d) c.Vm with hRs
  set Os := ipnRep3 q r m F.W (ipGW A.d φ) c.Wm with hOs
  have eLs : (A.Fs c F φ).map PpFormula.U = Ls := ipn_FsU _ _ _ _ _ _ _
  have eRs : (A.Fs c F φ).map PpFormula.V = Rs := ipn_FsV _ _ _ _ _ _ _
  have eOs : (A.Fs c F φ).map PpFormula.W = Os := ipn_FsW _ _ _ _ _ _ _
  -- the entry formula
  have fF : 1 ≤ q → F.Ok ∧ F.U.X = ipXs A.d ^ A.s ∧ F.V.X = ipYs A.d ^ A.s ∧
      F.W.R = ipZs A.d ^ A.s ∧ F.T = ipPowT A.d x.Φ A.s := hF
  have fUR : 1 ≤ q → F.U.R = A.RF := fun h => (hFA h).1
  have fUX : 1 ≤ q → F.U.X = A.XF := fun h => (hFA h).2.1
  have fVX : 1 ≤ q → F.V.X = A.YF := fun h => (hFA h).2.2.1
  have fWR : 1 ≤ q → F.W.R = A.ZF := fun h => (hFA h).2.2.2.1
  have fVR : 1 ≤ q → F.V.R = A.RF := fun h => ((fF h).1.1).trans (fUR h)
  have fWX : 1 ≤ q → F.W.X = A.RF := fun h => ((fF h).1.2.1).trans (fUR h)
  have pUX : (F.U.X) ^ q = (ipXs A.d ^ A.s) ^ q := ipn_pow_cond fun h => (fF h).2.1
  have pVX : (F.V.X) ^ q = (ipYs A.d ^ A.s) ^ q := ipn_pow_cond fun h => (fF h).2.2.1
  have pWR : (F.W.R) ^ q = (ipZs A.d ^ A.s) ^ q := ipn_pow_cond fun h => (fF h).2.2.2.1
  have pUR : (F.U.R) ^ q = A.RF ^ q := ipn_pow_cond fUR
  have pVR : (F.V.R) ^ q = A.RF ^ q := ipn_pow_cond fVR
  have pWX : (F.W.X) ^ q = A.RF ^ q := ipn_pow_cond fWX
  have eXt : (ipXs A.d ^ A.s) ^ q * ipXs A.d ^ r = Xt := by
    rw [hXt, ← pow_mul, ← pow_add, ht, mul_comm A.s q]
  have eYt : (ipYs A.d ^ A.s) ^ q * ipYs A.d ^ r = Yt := by
    rw [hYt, ← pow_mul, ← pow_add, ht, mul_comm A.s q]
  have eZt : (ipZs A.d ^ A.s) ^ q * ipZs A.d ^ r = Zt := by
    rw [hZt, ← pow_mul, ← pow_add, ht, mul_comm A.s q]
  have sLR : ppRs Ls = A.Tsz c := by
    rw [hLs, ipn_rs3, pUR]; rfl
  have sRR : ppRs Rs = A.Tsz c := by
    rw [hRs, ipn_rs3, pVR]; rfl
  have sOX : ppXs Os = A.Tsz c := by
    rw [hOs, ipn_xs3, pWX]; rfl
  have sLX : ppXs Ls = Xt * bm := by
    rw [hLs, ipn_xs3, pUX, ← eXt]; rfl
  have sRX : ppXs Rs = Yt * bm := by
    rw [hRs, ipn_xs3, pVX, ← eYt]; rfl
  have sOR : ppRs Os = Zt * Fm := by
    rw [hOs, ipn_rs3, pWR, ← eZt]; rfl
  have hlenL : Ls.length = A.nl c := by rw [hLs, ipn_rep3_len, lnl]
  -- positivity and sizes of the levels
  have hposAll : ∀ M ∈ Ls ++ Rs ++ Os, 1 ≤ M.R ∧ 1 ≤ M.X := by
    intro M hM
    have hs1 : 1 ≤ ipXs A.d ^ A.s := Nat.one_le_pow _ _ (by omega)
    have hs2 : 1 ≤ ipYs A.d ^ A.s := Nat.one_le_pow _ _ (by omega)
    have hs3 : 1 ≤ ipZs A.d ^ A.s := Nat.one_le_pow _ _ (by omega)
    rcases ipn_mem9 hM with ⟨hq1, h | h | h⟩ | ⟨hr1, h | h | h⟩ | ⟨hm1, h | h | h⟩ <;> subst h
    · rw [fUR hq1, (fF hq1).2.1]; omega
    · rw [fVR hq1, (fF hq1).2.2.1]; omega
    · rw [fWX hq1, (fF hq1).2.2.2.1]; omega
    · show 1 ≤ A.RG ∧ 1 ≤ ipXs A.d; omega
    · show 1 ≤ A.RG ∧ 1 ≤ ipYs A.d; omega
    · show 1 ≤ ipZs A.d ∧ 1 ≤ A.RG; omega
    · show 1 ≤ 2 * c.b - 1 ∧ 1 ≤ c.b; omega
    · show 1 ≤ 2 * c.b - 1 ∧ 1 ≤ c.b; omega
    · show 1 ≤ 2 * c.b - 1 ∧ 1 ≤ 2 * c.b - 1; omega
  have hS : ∀ j ≤ Ls.length, ppStageSize Ls j ≤ A.Sz c ∧ ppStageSize Rs j ≤ A.Sz c ∧
      ppStageSize Os j ≤ A.Sz c := by
    intro j _
    have g1 : (ipGU A.d).R ≤ A.Mx ∧ (ipGU A.d).X ≤ A.Mx := by
      show A.RG ≤ A.Mx ∧ ipXs A.d ≤ A.Mx; omega
    have g2 : (ipGV A.d).R ≤ A.Mx ∧ (ipGV A.d).X ≤ A.Mx := by
      show A.RG ≤ A.Mx ∧ ipYs A.d ≤ A.Mx; omega
    have g3 : (ipGW A.d φ).R ≤ A.Mx ∧ (ipGW A.d φ).X ≤ A.Mx := by
      show ipZs A.d ≤ A.Mx ∧ A.RG ≤ A.Mx; omega
    refine ⟨ipn_stage3 _ _ _ q r m A.szF A.Mx (2 * c.b - 1) j (fun h => ⟨(hFA h).2.2.2.2.2.1,
        (hFA h).2.2.2.2.2.2.1⟩) (fun _ => g1) (fun _ => by show 2 * c.b - 1 ≤ 2 * c.b - 1 ∧ c.b ≤ 2 * c.b - 1; omega),
      ipn_stage3 _ _ _ q r m A.szF A.Mx (2 * c.b - 1) j (fun h => ⟨(by rw [fVR h, ← fUR h]; exact (hFA h).2.2.2.2.2.1),
        (hFA h).2.2.2.2.2.2.2.1⟩) (fun _ => g2)
        (fun _ => by show 2 * c.b - 1 ≤ 2 * c.b - 1 ∧ c.b ≤ 2 * c.b - 1; omega),
      ipn_stage3 _ _ _ q r m A.szF A.Mx (2 * c.b - 1) j (fun h => ⟨(hFA h).2.2.2.2.2.2.2.2.1,
        (by rw [fWX h, ← fUR h]; exact (hFA h).2.2.2.2.2.1)⟩) (fun _ => g3)
        (fun _ => by show 2 * c.b - 1 ≤ 2 * c.b - 1 ∧ 2 * c.b - 1 ≤ 2 * c.b - 1; omega)⟩
  set Bv := A.Bv c F φ with hBvdef
  have hW4e : A.W4 c F φ = (A.Xmax c + 1) * A.Bt c F φ * Bv + (2 * Fm + 2) * Bv + A.Dv c + 2 := rfl
  have hC4e : A.C4 c F φ = 2 * A.Tsz c + A.nl c + 1 + 2 * A.Sz c +
      2 * Nat.size ((2 * Fm + 2) * Bv) + 2 := rfl
  have hDte : A.Dt c F φ = 80 * Nat.size (Fm * Bv) + 80 := rfl
  have hXbmW : (ipXs A.d : ℤ) ^ A.t * (c.b : ℤ) ^ A.m c ≤ lim.word := by
    have := hspw (Xt * bm) (by omega)
    simpa [hXt, hbm, hm] using this
  have hYbmW : (ipYs A.d : ℤ) ^ A.t * (c.b : ℤ) ^ A.m c ≤ lim.word := by
    have := hspw (Yt * bm) (by omega)
    simpa [hYt, hbm, hm] using this
  unfold ipCRun
  rw [show A.T4 c F φ = ppScatterTime Xt 1 A.L (Xt * bm) + ppScatterTime Yt 1 A.L (Yt * bm) +
    ppEvalTime Ls Rs Os + ppGatherTime Zt 1 A.L Fm (A.Dt c F φ) + 200 from by
      rw [← eLs, ← eRs, ← eOs]; rfl]
  -- scatter of X
  refine Ends.callToThen (ppScatter_meets_done (d := d + 1) (p := 5) hScat (μ := μ) (d₁ := Xt)
    (d₂ := 1) (L := A.L) (src := A.a) (TI := A.TX c) (TK := A.TX c) (bm := bm) (dst := A.pa c)
    (size := Xt * bm) (ipTXf A.d A.t) (ipTXf A.d A.t) hbm1 ⟨by omega, by omega, by omega⟩
    (fun i hi => tTX i hi) (fun k hk => tTX k (by omega)) (ipn_scat_fit hTXlt hTX0 hLb)
    (ipn_scat_inj hTXinj hTX0 hLb) hsw (by rw [mul_one]; omega) (by omega) (by omega) (by omega)
    ⟨Or.inl (by rw [mul_one]; omega), Or.inl (by omega), Or.inl (by omega)⟩) ?_
    (by ipn_args) (by omega) (by simp only [Expr.cost, List.map, List.sum_cons, List.sum_nil]; omega)
  rintro r1 μ1 ⟨hS1, hso1⟩
  rw [ipn_setLocal65]
  -- scatter of Y
  refine Ends.callToThen (ppScatter_meets_done (d := d + 1) (p := 5) hScat (μ := μ1) (d₁ := Yt)
    (d₂ := 1) (L := A.L) (src := A.b) (TI := A.TY c) (TK := A.TY c) (bm := bm) (dst := A.pb c)
    (size := Yt * bm) (ipTYf A.d A.t) (ipTYf A.d A.t) hbm1 ⟨by omega, by omega, by omega⟩
    (fun i hi => by rw [hso1 _ (Or.inl (by omega))]; exact tTY i hi)
    (fun k hk => by rw [hso1 _ (Or.inl (by omega))]; exact tTY k (by omega))
    (ipn_scat_fit hTYlt hTY0 hLb)
    (ipn_scat_inj hTYinj hTY0 hLb) hsw (by rw [mul_one]; omega) (by omega) (by omega) (by omega)
    ⟨Or.inl (by rw [mul_one]; omega), Or.inl (by omega), Or.inl (by omega)⟩) ?_
    (by ipn_args) (by omega) (by simp only [Expr.cost, List.map, List.sum_cons, List.sum_nil]; omega)
  rintro r2 μ2 ⟨hS2, hso2⟩
  rw [ipn_setLocal65]
  have keep2 : ∀ a < A.pa c, μ2 a = μ a := fun a ha => by
    rw [hso2 a (Or.inl (by omega)), hso1 a (Or.inl ha)]
  -- descriptors
  obtain ⟨dL1, dL2, dR1, dR2, dO1, dO2⟩ := hDescs
  have hdL : Seg μ2 (A.dL c) (ppDesc Ls (ipnRep3 q r m A.uF (A.GU c) (A.fr + 2))) := by
    refine ipn_desc3_seg (fun i hi => ?_) (fun i hi => ?_)
    · rw [keep2 _ (by omega), dL1 i hi]
      exact congrFun (ipn_descWord_congr _ _ _ _ _ _ _ _ _ (by
        rcases Nat.eq_zero_or_pos q with h | h
        · exact Or.inl h
        · exact Or.inr ⟨(fUX h).symm, (fUR h).symm⟩)) i
    · rw [keep2 _ (by omega), dL2 i hi] <;> rfl
  have hdR : Seg μ2 (A.dR c) (ppDesc Rs (ipnRep3 q r m A.vF (A.GV c) (A.fr + ipOffTV c))) := by
    refine ipn_desc3_seg (fun i hi => ?_) (fun i hi => ?_)
    · rw [keep2 _ (by omega), dR1 i hi]
      exact congrFun (ipn_descWord_congr _ _ _ _ _ _ _ _ _ (by
        rcases Nat.eq_zero_or_pos q with h | h
        · exact Or.inl h
        · exact Or.inr ⟨(fVX h).symm, (fVR h).symm⟩)) i
    · rw [keep2 _ (by omega), dR2 i hi] <;> rfl
  have hdO : Seg μ2 (A.dO c) (ppDesc Os (ipnRep3 q r m A.wF (A.GW c) (A.fr + ipOffTW c))) := by
    refine ipn_desc3_seg (fun i hi => ?_) (fun i hi => ?_)
    · rw [keep2 _ (by omega), dO1 i hi]
      exact congrFun (ipn_descWord_congr _ _ _ _ _ _ _ _ _ (by
        rcases Nat.eq_zero_or_pos q with h | h
        · exact Or.inl h
        · exact Or.inr ⟨(fWX h).symm, (fWR h).symm⟩)) i
    · rw [keep2 _ (by omega), dO2 i hi] <;> rfl
  -- tables
  have hTW := hToom
  unfold ipToomWords at hTW
  simp only [seg_append, List.length_append] at hTW
  obtain ⟨⟨tU, tV⟩, tW⟩ := hTW
  have kp : ∀ (a : ℕ) (l : List ℤ), a + l.length ≤ A.pa c → Seg μ a l → Seg μ2 a l :=
    fun a l hl h i hi => by rw [keep2 _ (by omega)]; exact h i hi
  have lGUl : (ipGU A.d).M.length = A.RG * ipXs A.d := ppMatOf_len' _ _ _
  have lGVl : (ipGV A.d).M.length = A.RG * ipYs A.d := ppMatOf_len' _ _ _
  have lGWl : (ipGW A.d φ).M.length = ipZs A.d * A.RG := ppMatOf_len' _ _ _
  have htL : PpTables μ2 Ls (ipnRep3 q r m A.uF (A.GU c) (A.fr + 2)) := by
    refine ipn_tables3 q r m (fun h => ⟨kp _ _ (by have := (hFA h).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; omega) (hFA h).2.2.2.2.2.2.2.2.2.2.2.2.1, (hFA h).2.2.2.2.2.2.2.2.2.1⟩)
      (fun _ => ⟨kp _ _ (by omega) hGU, ppMatOf_len' _ _ _⟩)
      (fun _ => ⟨kp _ _ (by omega) tU, ppMatOf_len' _ _ _⟩)
  have htR : PpTables μ2 Rs (ipnRep3 q r m A.vF (A.GV c) (A.fr + ipOffTV c)) := by
    refine ipn_tables3 q r m (fun h => ⟨kp _ _ (by have := (hFA h).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; omega) (hFA h).2.2.2.2.2.2.2.2.2.2.2.2.2.1, (hFA h).2.2.2.2.2.2.2.2.2.2.1⟩)
      (fun _ => ⟨kp _ _ (by omega) hGV, ppMatOf_len' _ _ _⟩)
      (fun _ => ⟨kp _ _ (by omega) (by rw [lTV]; simpa [Nat.add_assoc] using tV),
        ppMatOf_len' _ _ _⟩)
  have htO : PpTables μ2 Os (ipnRep3 q r m A.wF (A.GW c) (A.fr + ipOffTW c)) := by
    refine ipn_tables3 q r m (fun h => ⟨kp _ _ (by have := (hFA h).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2; omega) (hFA h).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, (hFA h).2.2.2.2.2.2.2.2.2.2.2.1⟩)
      (fun _ => ⟨kp _ _ (by omega) hGW, ppMatOf_len' _ _ _⟩)
      (fun _ => ⟨kp _ _ (by omega) (by rw [lTW, lTV]; simpa [Nat.add_assoc] using tW),
        ppMatOf_len' _ _ _⟩)
  have htabb : (∀ l (h : l < Ls.length) (h' : l < (ipnRep3 q r m A.uF (A.GU c) (A.fr + 2)).length),
        (ipnRep3 q r m A.uF (A.GU c) (A.fr + 2))[l] + Ls[l].R * Ls[l].X ≤ A.feT c) ∧
      (∀ l (h : l < Rs.length) (h' : l < (ipnRep3 q r m A.vF (A.GV c) (A.fr + ipOffTV c)).length),
        (ipnRep3 q r m A.vF (A.GV c) (A.fr + ipOffTV c))[l] + Rs[l].R * Rs[l].X ≤ A.feT c) ∧
      (∀ l (h : l < Os.length) (h' : l < (ipnRep3 q r m A.wF (A.GW c) (A.fr + ipOffTW c)).length),
        (ipnRep3 q r m A.wF (A.GW c) (A.fr + ipOffTW c))[l] + Os[l].R * Os[l].X ≤ A.feT c) := by
    refine ⟨ipn_tabb3 (fun h => ?_) (fun _ => ?_) (fun _ => ?_),
      ipn_tabb3 (fun h => ?_) (fun _ => ?_) (fun _ => ?_),
      ipn_tabb3 (fun h => ?_) (fun _ => ?_) (fun _ => ?_)⟩
    · have := (hFA h).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; have := (hFA h).2.2.2.2.2.2.2.2.2.1; omega
    · show A.GU c + A.RG * ipXs A.d ≤ A.feT c; omega
    · show A.fr + 2 + (2 * c.b - 1) * c.b ≤ A.feT c; omega
    · have := (hFA h).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; have := (hFA h).2.2.2.2.2.2.2.2.2.2.1; omega
    · show A.GV c + A.RG * ipYs A.d ≤ A.feT c; omega
    · show A.fr + ipOffTV c + (2 * c.b - 1) * c.b ≤ A.feT c; omega
    · have := (hFA h).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2; have := (hFA h).2.2.2.2.2.2.2.2.2.2.2.1; omega
    · show A.GW c + ipZs A.d * A.RG ≤ A.feT c; omega
    · show A.fr + ipOffTW c + (2 * c.b - 1) * (2 * c.b - 1) ≤ A.feT c; omega
  -- value bounds
  set V0 := A.V0 with hV0
  set KL := ipnBeta ipnMB Ls with hKL
  set KR := ipnBeta ipnMB Rs with hKR
  set KO := ipnBeta ipnMB Os with hKO
  have eBv : Bv = KL * KR * KO * (V0 + 1) ^ 2 := by
    rw [hBvdef]; unfold IpCA.Bv; rw [eLs, eRs, eOs]
  have pX : ∀ M ∈ Ls ++ Rs ++ Os, 1 ≤ M.X * ipnMB M := fun M hM =>
    Nat.mul_le_mul (hposAll M hM).2 (ipnMB_pos M)
  have mL : ∀ M ∈ Ls, M ∈ Ls ++ Rs ++ Os := fun M h => List.mem_append_left _ (List.mem_append_left _ h)
  have mR : ∀ M ∈ Rs, M ∈ Ls ++ Rs ++ Os := fun M h => List.mem_append_left _ (List.mem_append_right _ h)
  have mO : ∀ M ∈ Os, M ∈ Ls ++ Rs ++ Os := fun M h => List.mem_append_right _ h
  have KL1 : 1 ≤ KL := ipnBeta_pos _ _ fun M h => pX M (mL M h)
  have KR1 : 1 ≤ KR := ipnBeta_pos _ _ fun M h => pX M (mR M h)
  have KO1 : 1 ≤ KO := ipnBeta_pos _ _ fun M h => pX M (mO M h)
  obtain ⟨bvL, bvR, bvO⟩ := ipn_bv_le KL KR KO V0 KL1 KR1 KO1
  have hsrcX : ∀ t < Xt * 1 * A.L, |μ (A.a + t)| ≤ A.Bd := fun t ht => by
    have ht' : t < x.X.length := by rw [hlenX, hlX]; simpa using ht
    rw [hsegX t ht']; exact_mod_cast hbdX _ (List.getElem_mem ht')
  have hsrcY : ∀ t < Yt * 1 * A.L, |μ1 (A.b + t)| ≤ A.Bd := fun t ht => by
    have ht' : t < x.Y.length := by rw [hlenY, hlY]; simpa using ht
    rw [hso1 _ (Or.inl (by rw [hlY] at hbB; simp at ht; omega)), hsegY t ht']
    exact_mod_cast hbdY _ (List.getElem_mem ht')
  have hV0X : Xt * 1 * A.L * A.Bd ≤ V0 := by
    rw [show V0 = (Xt * A.L + Yt * A.L) * A.Bd from rfl, mul_one, add_mul]; omega
  have hV0Y : Yt * 1 * A.L * A.Bd ≤ V0 := by
    rw [show V0 = (Xt * A.L + Yt * A.L) * A.Bd from rfl, mul_one, add_mul]; omega
  have hv0 : ∀ i < ppXs Ls, |μ2 (A.pa c + i)| ≤ (V0 : ℤ) := by
    intro i hi; rw [sLX] at hi
    rw [hso2 _ (Or.inl (by omega)), hS1 i hi]
    exact (pqt_scatter_abs _ _ _ _ _ _ _ A.Bd hsrcX i).trans (by exact_mod_cast hV0X)
  have hv0' : ∀ i < ppXs Rs, |μ2 (A.pb c + i)| ≤ (V0 : ℤ) := by
    intro i hi; rw [sRX] at hi
    rw [hS2 i hi]
    exact (pqt_scatter_abs _ _ _ _ _ _ _ A.Bd hsrcY i).trans (by exact_mod_cast hV0Y)
  have hapB : ∀ t < ppXs Os, |ppApply Ls (fun y => μ2 (A.pa c + y)) t *
      ppApply Rs (fun y => μ2 (A.pb c + y)) t| ≤ ((KL * V0 * (KR * V0) : ℕ) : ℤ) := by
    intro t ht
    rw [sOX, ← sLR] at ht
    have e1 := ipnApply_abs_le Ls (fun M h => hposAll M (mL M h)) ipnMB (fun M _ r x => ipnMB_get M r x)
      _ _ hv0 t ht
    have e2 := ipnApply_abs_le Rs (fun M h => hposAll M (mR M h)) ipnMB (fun M _ r x => ipnMB_get M r x)
      _ _ hv0' t (by rw [sRR, ← sLR]; exact ht)
    rw [abs_mul]; push_cast at e1 e2 ⊢
    exact mul_le_mul e1 e2 (abs_nonneg _) (by positivity)
  have hbvE : ∀ j ≤ Ls.length,
      (∀ i < ppStageSize Ls j, |ppStage Ls j (fun y => μ2 (A.pa c + y)) i| ≤ Bv) ∧
      (∀ i < ppStageSize Rs j, |ppStage Rs j (fun y => μ2 (A.pb c + y)) i| ≤ Bv) ∧
      (∀ i < ppStageSize Os j, |ppStage Os j (fun t => ppApply Ls (fun y => μ2 (A.pa c + y)) t *
          ppApply Rs (fun y => μ2 (A.pb c + y)) t) i| ≤ Bv) := by
    intro j hj
    have lR : Rs.length = Ls.length := by simp [hLs, hRs]
    have lO : Os.length = Ls.length := by simp [hLs, hOs]
    refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => ?_⟩
    · refine (ipnStage_abs_le Ls (fun M h => hposAll M (mL M h)) ipnMB
        (fun M _ r x => ipnMB_get M r x) _ _ hv0 j hj i hi).trans ?_
      rw [eBv]; exact_mod_cast le_trans (Nat.mul_le_mul_right _
        (ipnBeta_take_le _ _ (fun M h => pX M (mL M h)) j)) bvL
    · refine (ipnStage_abs_le Rs (fun M h => hposAll M (mR M h)) ipnMB
        (fun M _ r x => ipnMB_get M r x) _ _ hv0' j (by omega) i hi).trans ?_
      rw [eBv]; exact_mod_cast le_trans (Nat.mul_le_mul_right _
        (ipnBeta_take_le _ _ (fun M h => pX M (mR M h)) j)) bvR
    · refine (ipnStage_abs_le Os (fun M h => hposAll M (mO M h)) ipnMB
        (fun M _ r x => ipnMB_get M r x) _ _ hapB j (by omega) i hi).trans ?_
      rw [eBv]; exact_mod_cast le_trans (Nat.mul_le_mul_right _
        (ipnBeta_take_le _ _ (fun M h => pX M (mO M h)) j)) bvO
  -- word bounds
  have hWk : ∀ n : ℕ, n ≤ A.W4 c F φ → (n : ℤ) ≤ lim.word := fun n h =>
    le_trans (by exact_mod_cast h) hW
  have hbt : ∀ M ∈ Ls ++ Rs ++ Os, ∀ r < M.R, ∀ x < M.X, |M.get r x| ≤ (A.Bt c F φ : ℤ) := by
    intro M hM r' _ x' _
    refine (ipnMB_get M r' x').trans (Nat.cast_le.2 ?_)
    rcases ipn_mem9 hM with ⟨_, h | h | h⟩ | ⟨hr1, h | h | h⟩ | ⟨_, h | h | h⟩ <;> subst h <;>
      unfold IpCA.Bt <;> (try rw [if_pos (by omega : 1 ≤ A.r)]) <;> omega
  have hXm : ∀ M ∈ Ls ++ Rs ++ Os, M.X ≤ A.Xmax c := by
    intro M hM
    unfold IpCA.Xmax
    rcases ipn_mem9 hM with ⟨hq1, h | h | h⟩ | ⟨_, h | h | h⟩ | ⟨_, h | h | h⟩ <;> subst h
    · have := (hFA hq1).2.2.2.2.2.2.1; omega
    · have := (hFA hq1).2.2.2.2.2.2.2.1; omega
    · rw [fWX hq1, ← fUR hq1]; have := (hFA hq1).2.2.2.2.2.1; omega
    · simp only [ipGU, ppMatOf]; omega
    · simp only [ipGV, ppMatOf]; omega
    · simp only [ipGW, ppMatOf]; rw [← hRG]; omega
    · simp only [PpConv.Um, ppMatOf]; omega
    · simp only [PpConv.Vm, ppMatOf]; omega
    · simp only [PpConv.Wm, ppMatOf]; omega
  have hword : ∀ M ∈ Ls ++ Rs ++ Os, (((M.X + 1) * A.Bt c F φ * Bv : ℕ) : ℤ) ≤ lim.word := by
    intro M hM
    refine hWk _ ?_
    rw [hW4e]
    have := Nat.mul_le_mul_right Bv (Nat.mul_le_mul_right (A.Bt c F φ) (Nat.add_le_add_right (hXm M hM) 1))
    omega
  have hBvw : (Bv : ℤ) ≤ lim.word := hWk _ (by
    rw [hW4e]
    have : Bv ≤ (2 * Fm + 2) * Bv := Nat.le_mul_of_pos_left _ (by omega)
    omega)
  -- the evaluator
  refine Ends.callToThen (ppEval_meets_done (d := d + 1) (p := 1) hEval hKron hMode (μ := μ2)
    Ls Rs Os (ipnRep3 q r m A.uF (A.GU c) (A.fr + 2))
    (ipnRep3 q r m A.vF (A.GV c) (A.fr + ipOffTV c))
    (ipnRep3 q r m A.wF (A.GW c) (A.fr + ipOffTW c))
    (dL := A.dL c) (dR := A.dR c) (dO := A.dO c) (a := A.pa c) (b := A.pb c) (out := A.res c)
    (S := A.Sz c) (Tsz := A.Tsz c) (fr := A.feT c) (A.Bt c F φ) Bv
    ⟨by simp [hLs, hRs], by simp [hLs, hOs]⟩ ⟨sLR, sRR, sOX⟩ hdL hdR hdO htL htR htO hposAll hS hbt
    hbvE hword hsw hBvw ⟨by rw [hlenL]; omega, by rw [hlenL]; omega, by rw [hlenL]; omega⟩ htabb
    ⟨by rw [sLX]; omega, by rw [sRX]; omega⟩ (by rw [sOR]; omega) (by rw [hlenL]; omega)
    (by omega)) ?_ (by ipn_args) (by omega)
    (by simp only [Expr.cost, List.map, List.sum_cons, List.sum_nil]; omega)
  rintro r3 μ3 ⟨hE, hk3⟩
  rw [ipn_setLocal65]
  have keep3 : ∀ a < A.pa c, μ3 a = μ a := fun a ha => by
    rw [hk3 a ⟨by omega, Or.inl (by omega)⟩, keep2 a ha]
  have hfitG : ∀ i < Zt, ∀ j < 1, (ipTZf A.d A.t i + ipTZf A.d A.t j) * Fm + Fm ≤ ppRs Os := by
    intro i hi j hj
    have hj0 : j = 0 := by omega
    subst hj0
    rw [hTZ0, add_zero, sOR, ← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ (hTZlt i hi)
  have hbvG : ∀ y < ppRs Os, |μ3 (A.res c + y)| ≤ (Bv : ℤ) := by
    intro y hy
    rw [hE y hy]
    have e := ipnApply_abs_le Os (fun M h => hposAll M (mO M h)) ipnMB
      (fun M _ r x => ipnMB_get M r x) _ _ hapB y hy
    refine e.trans ?_
    rw [eBv]; exact_mod_cast bvO
  have hDz : ((A.Dv c : ℕ) : ℤ) = F.s ^ q * c.scale ^ m := by
    unfold IpCA.Dv; push_cast
    rw [Int.toNat_of_nonneg c.scale_pos.le]
    congr 1
    rcases Nat.eq_zero_or_pos q with h | h
    · have h' : A.nq = 0 := h
      rw [h', h, pow_zero, pow_zero]
    · rw [(hFA h).2.2.2.2.1]
  have hD1 : 1 ≤ A.Dv c := by
    unfold IpCA.Dv
    have : 1 ≤ c.scale.toNat := by have := c.scale_pos; omega
    exact Nat.one_le_iff_ne_zero.2 (by positivity)
  have hG : ∀ j < Zt, ∀ e < 2 * A.L - 1,
      ppGather (ipTZf A.d A.t) (ipTZf A.d A.t) (ppSpread (2 * c.b - 1) c.b 1 m) Fm
        (fun y => μ3 (A.res c + y)) j 0 e =
        (A.Dv c : ℤ) * incProdCoeff x (j / x.nCU / x.nACU / x.nAC) (j / x.nCU / x.nACU % x.nAC)
          (j / x.nCU % x.nACU) (j % x.nCU) e := by
    intro j hj e he
    rw [pqt_gather_congr _ _ _ _ (ppRs Os) j 0 e (hfitG j hj 0 (by omega))
      (r' := ppEvalOut Ls Rs Os
        (ppScatter Xt 1 A.L (ipTXf A.d A.t) (ipTXf A.d A.t) bm fun i => x.X.getD i 0)
        (ppScatter Yt 1 A.L (ipTYf A.d A.t) (ipTYf A.d A.t) bm fun i => x.Y.getD i 0))]
    · have hcc := ipCore_correct hpos x hxd F q A.s r (by rw [hxt]; exact ht) hF c m
        (by rw [hxL]; exact hLb) (by rw [hxL]; exact hL1) j e (by rw [ipn_nZ, hxd, hxt]; exact hj)
        (by rw [hxL]; exact he)
      rw [ipn_FsU, ipn_FsV, ipn_FsW, ipn_nX, ipn_nY, hxd, hxt, hxL] at hcc
      rw [hcc, hDz]
    · intro y hy
      rw [hE y hy]
      refine pqt_evalOut_congr _ _ _ (fun t ht => ?_) (fun t ht => ?_) y
      · rw [sLX] at ht
        rw [hso2 _ (Or.inl (by omega)), hS1 t ht]
        refine pqt_scatter_congr _ _ _ _ _ _ (fun u hu => ?_) t
        have hu' : u < x.X.length := by rw [hlenX, hlX]; simpa using hu
        rw [hsegX.getD hu' 0]
      · rw [sRX] at ht
        rw [hS2 t ht]
        refine pqt_scatter_congr _ _ _ _ _ _ (fun u hu => ?_) t
        have hu' : u < x.Y.length := by rw [hlenY, hlY]; simpa using hu
        have hu2 : A.b + u < A.pa c := by rw [hlY] at hbB; simp at hu; omega
        rw [hso1 _ (Or.inl hu2), hsegY.getD hu' 0]
  -- the gather
  refine Ends.callToThen (ppGather_meets_done (d := d + 1) (p := 6) (pd := 7) hGath hDiv (μ := μ3)
    (d₁ := Zt) (d₃ := 1) (L := A.L) (TI := A.TZ c) (TJ := A.TZ c) (col := A.colT c) (Fm := Fm)
    (res := A.res c) (rsz := ppRs Os) (out := A.c) (D := A.Dv c) (fr := A.feT c)
    (ipTZf A.d A.t) (ipTZf A.d A.t) (ppSpread (2 * c.b - 1) c.b 1 m) Bv (A.Dt c F φ) hL1 hD1 hFm1
    (fun i hi => by rw [keep3 _ (by omega)]; exact tTZ i hi)
    (fun j hj => by rw [keep3 _ (by omega)]; exact tTZ j (by omega))
    (fun g hg => by rw [keep3 _ (by omega)]; exact tCol g hg)
    hfitG hbvG
    (fun i hi j hj e he => by
      have : j = 0 := by omega
      subst this; rw [hG i hi e he]; exact Dvd.intro _ rfl)
    (fun i hi j hj e he => by
      rw [hDte]; unfold ppDivTime
      have := pqt_gather_abs (ipTZf A.d A.t) (ipTZf A.d A.t) (ppSpread (2 * c.b - 1) c.b 1 m) Fm
        (fun y => μ3 (A.res c + y)) Bv _ hbvG i j e (hfitG i hi j hj)
      have h' : (ppGather (ipTZf A.d A.t) (ipTZf A.d A.t) (ppSpread (2 * c.b - 1) c.b 1 m) Fm
          (fun y => μ3 (A.res c + y)) i j e).natAbs ≤ Fm * Bv := by
        rw [← Int.natCast_natAbs] at this
        exact_mod_cast this
      have := Nat.size_le_size (le_trans (Nat.div_le_self _ (A.Dv c)) h')
      omega)
    (hWk _ (by rw [hW4e]; omega)) hsw
    ⟨by omega, by omega, by omega, by rw [sOR]; omega, by rw [mul_one, ← hlZ]; omega⟩
    ⟨Or.inl (by rw [mul_one, ← hlZ]; omega), Or.inl (by rw [mul_one, ← hlZ]; omega),
      Or.inl (by rw [mul_one, ← hlZ]; omega), Or.inl (by rw [mul_one, ← hlZ]; omega)⟩
    (by omega) (by omega)) ?_ (by ipn_args) (by omega)
    (by simp only [Expr.cost, List.map, List.sum_cons, List.sum_nil]; omega)
  rintro r4 μ4 ⟨hO, hk4⟩
  refine Ends.setTo 0 ⟨?_, fun a ha => ?_⟩ (by light_side) (by light_time)
  · dsimp only
    rw [← hxc]
    refine ipn_out_seg x fun j hj e he => ?_
    rw [ipn_nZ, hxd, hxt] at hj
    rw [hxL] at he ⊢
    have := hO j hj 0 (by omega) e he
    simp only [mul_one, add_zero] at this
    rw [hxc, this, hG j hj e he]
    exact Int.mul_ediv_cancel_left _ (by omega)
  · dsimp only
    obtain ⟨ha1, ha2⟩ := ha
    rw [hk4 a ⟨by omega, by rw [mul_one, ← hlZ]; exact ha2⟩, keep3 a ha1]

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
# IP-N: the core procedure (index 15), phases 1–4 composed
-/

namespace APSPResearch
namespace Modular

open Light ThreeSumApsp Finset

/-- The procedures the core uses. -/
structure IpnProcs (P : Program) (c : PpConv) : Prop where
  eval : P[1]? = some (ppEvalBody 2)
  kron : P[2]? = some (ppKronBody 3)
  mode : P[3]? = some ppModeBody
  ext : P[4]? = some ipExtBody
  scat : P[5]? = some ppScatterBody
  gath : P[6]? = some (ppGatherBody 7)
  div : P[7]? = some ppDivBody
  clog : P[8]? = some ppClogBody
  pow : P[9]? = some ppPowBody
  desc : P[10]? = some ppDescBody
  zero : P[11]? = some ipZeroBody
  pokePhi : P[12]? = some ipPokePhiBody
  poke1 : P[13]? = some ipPoke1Body
  qr : P[14]? = some ipQRBody
  core : P[15]? = some (ipCoreBody c)
  inst : P[16]? = some (selectorArenaInstallCoefficientsBody (ipToomWords c))

theorem ipnProcs_prog (pl : IpPlan) (R : Program) : IpnProcs (ipProg pl ++ R) pl.conv := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [ipProg, List.getElem?_append_left]

theorem ipn_frame_pad (l : List ℤ) : frame l = frame (l ++ [0]) := by
  funext i
  simp only [frame]
  rcases Nat.lt_or_ge i l.length with h | h
  · rw [List.getD_append _ _ _ _ h]
  · rw [List.getD_eq_default _ _ h]
    rcases Nat.lt_or_ge i (l ++ [0]).length with h' | h'
    · rw [List.getD_eq_getElem _ _ h', List.getElem_append_right h]
      simp
    · rw [List.getD_eq_default _ _ h']

theorem ipnMB_mem (A : PpMat) {z : ℤ} (hz : z ∈ A.M) : |z| ≤ (ipnMB A : ℤ) := by
  unfold ipnMB
  have h1 : z.natAbs ≤ (A.M.map Int.natAbs).sum :=
    List.le_sum_of_mem (List.mem_map.2 ⟨z, hz, rfl⟩)
  rw [← Int.natCast_natAbs]
  exact_mod_cast Nat.le_succ_of_le h1

/-- The part of `IncProdInst.Pre` the core uses (no binarity, no split). -/
structure IpnPre (x : IncProdInst) (μ : ℕ → ℤ) (fr : ℕ) : Prop where
  L_pos : 1 ≤ x.L
  lenΦ : x.Φ.length = x.lenΦ
  lenX : x.X.length = x.lenX
  lenY : x.Y.length = x.lenY
  segΦ : Seg μ x.f x.Φ
  segX : Seg μ x.a x.X
  segY : Seg μ x.b x.Y
  bdX : ∀ v ∈ x.X, |v| ≤ x.Bd
  bdY : ∀ v ∈ x.Y, |v| ≤ x.Bd
  belowΦ : x.f + x.lenΦ ≤ fr
  belowX : x.a + x.lenX ≤ x.c
  belowY : x.b + x.lenY ≤ x.c
  belowZ : x.c + x.lenZ ≤ fr

theorem IncProdInst.Pre.ipn {x : IncProdInst} {μ : ℕ → ℤ} {fr fr' : ℕ} (h : x.Pre μ fr)
    (hfr : fr ≤ fr') : IpnPre x μ fr' :=
  ⟨h.L_pos, h.lenΦ, h.lenX, h.lenY, h.segΦ, h.segX, h.segY, h.bdX, h.bdY, (by have := h.belowΦ; have := h.belowZ; omega), h.belowX,
    h.belowY, le_trans h.belowZ hfr⟩

namespace IpCA
variable (A : IpCA) (c : PpConv) (F : PpFormula) (φ : ℕ → ℤ)

/-- The time of the core. -/
def Tc : ℕ := A.T1 c + 200 + A.T3 c + A.T3b + A.T3c c + A.T4 c F φ

/-- The word need of the core. -/
def Wc : ℕ := A.W1 c + A.W3 c + A.W3c c + A.W4 c F φ + A.Tsz c + A.Sz c + A.Dv c + ipOffEnd c + 3 +
  ipnMB c.Um + ipnMB c.Vm + ipnMB c.Wm

end IpCA

theorem ipn_tabs_keep {A : IpCA} {c : PpConv} {μ μ' : ℕ → ℤ}
    (h : ∀ z, A.AU c ≤ z → z < A.pa c → μ' z = μ z) (ht : IpTabs A c μ) : IpTabs A c μ' := by
  obtain ⟨tAU, tAV, tAW, tPW, tTX, tTY, tTZ, tCol⟩ := ht
  have lAV : A.AV c = A.AU c + A.RG := rfl
  have lAW : A.AW c = A.AV c + A.RG := rfl
  have lPW : A.PW c = A.AW c + ipN6 A.d := rfl
  have lTX : A.TX c = A.PW c + ipN6 A.d := rfl
  have lTY : A.TY c = A.TX c + ipXs A.d ^ A.t := rfl
  have lTZ : A.TZ c = A.TY c + ipYs A.d ^ A.t := rfl
  have lcol : A.colT c = A.TZ c + ipZs A.d ^ A.t := rfl
  have lpa : A.pa c = A.colT c + (2 * c.b - 1) ^ A.m c := rfl
  refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_,
    fun i hi => ?_, fun i hi => ?_, fun i hi => ?_⟩
  · rw [h _ (by omega) (by omega)]; exact tAU i hi
  · rw [h _ (by omega) (by omega)]; exact tAV i hi
  · rw [h _ (by omega) (by omega)]; exact tAW i hi
  · rw [h _ (by omega) (by omega)]; exact tPW i hi
  · rw [h _ (by omega) (by omega)]; exact tTX i hi
  · rw [h _ (by omega) (by omega)]; exact tTY i hi
  · rw [h _ (by omega) (by omega)]; exact tTZ i hi
  · rw [h _ (by omega) (by omega)]; exact tCol i hi

theorem ipn_ffacts_keep {A : IpCA} {F : PpFormula} {μ μ' : ℕ → ℤ}
    (h : ∀ z < A.fr, μ' z = μ z) (hF : IpnFFacts A F μ) : IpnFFacts A F μ' := by
  intro hq
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, sU, sV, sW, b1, b2, b3⟩ := hF hq
  exact ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12,
    fun i hi => by rw [h _ (by omega)]; exact sU i hi,
    fun i hi => by rw [h _ (by omega)]; exact sV i hi,
    fun i hi => by rw [h _ (by omega)]; exact sW i hi, b1, b2, b3⟩


set_option maxHeartbeats 4000000 in
/-- **The core.** -/
theorem ipn_core_meets {lim : Limits} {P : Program} {d : ℕ} {μ : ℕ → ℤ} (A : IpCA) (c : PpConv)
    (F : PpFormula) (x : IncProdInst) (hP : IpnProcs P c)
    (hpos : IpnPos A.d) (hs : 1 ≤ A.s) (hRF : 1 ≤ A.RF) (hscF : 1 ≤ A.scF) (hszF : 1 ≤ A.szF)
    (hx : x.d = A.d ∧ x.t = A.t ∧ x.L = A.L ∧ x.Bd = A.Bd ∧ x.f = A.f ∧ x.a = A.a ∧ x.b = A.b ∧
      x.c = A.c)
    (hpre : IpnPre x μ A.fr)
    (hF : IpFHyp A.d x.Φ F A.nq A.s) (hFA : IpnFFacts A F μ)
    (hu : A.uF ≤ A.fr ∧ A.vF ≤ A.fr ∧ A.wF ≤ A.fr)
    (hW : ((A.Wc c F (fun i => x.Φ.getD i 0) : ℕ) : ℤ) ≤ lim.word)
    (hsw : (lim.space : ℤ) ≤ lim.word)
    (hsp : A.feT c + A.C4 c F (fun i => x.Φ.getD i 0) ≤ lim.space) (hd : d + 3 ≤ lim.depth) :
    Meets lim P 15 d A.L0 μ (A.Tc c F (fun i => x.Φ.getD i 0))
      fun _ μ' => Seg μ' A.c (incProdList x) ∧ KeptBut μ μ' A.fr A.c x.lenZ := by
  obtain ⟨hxd, hxt, hxL, hxB, hxf, hxa, hxb, hxc⟩ := hx
  set φ : ℕ → ℤ := fun i => x.Φ.getD i 0 with hφ
  have hb := c.two_le
  have hX := ipXs_pos hpos; have hY := ipYs_pos hpos; have hZ := ipZs_pos hpos
  have hle : ∀ z : ℕ, z ≤ A.Wc c F φ → (z : ℤ) ≤ lim.word := fun z h =>
    le_trans (Nat.cast_le.2 h) hW
  have hspw : ∀ z : ℕ, z ≤ lim.space → (z : ℤ) ≤ lim.word :=
    fun z h => le_trans (Nat.cast_le.2 h) hsw
  have hWe : A.Wc c F φ = A.W1 c + A.W3 c + A.W3c c + A.W4 c F φ + A.Tsz c + A.Sz c + A.Dv c +
      ipOffEnd c + 3 + ipnMB c.Um + ipnMB c.Vm + ipnMB c.Wm := rfl
  have hfeS : A.feT c ≤ lim.space := by omega
  -- the layout facts
  have lE : ipOffEnd c = ipOffTW c + c.Wm.M.length := rfl
  have lTW : ipOffTW c = ipOffTV c + c.Vm.M.length := rfl
  have lTV : ipOffTV c = 2 + c.Um.M.length := rfl
  have lTlen : (ipToomWords c).length = c.Um.M.length + c.Vm.M.length + c.Wm.M.length := by
    simp [ipToomWords]; omega
  have lL : A.dL c = A.fr + ipOffEnd c := rfl
  have lR : A.dR c = A.dL c + 3 * A.nl c := rfl
  have lO : A.dO c = A.dR c + 3 * A.nl c := rfl
  have lGU : A.GU c = A.dO c + 3 * A.nl c := rfl
  have lGV : A.GV c = A.GU c + A.RG * ipXs A.d := rfl
  have lGW : A.GW c = A.GV c + A.RG * ipYs A.d := rfl
  have lAU : A.AU c = A.GW c + ipZs A.d * A.RG := rfl
  have lAV : A.AV c = A.AU c + A.RG := rfl
  have lAW : A.AW c = A.AV c + A.RG := rfl
  have lPW : A.PW c = A.AW c + ipN6 A.d := rfl
  have lTX : A.TX c = A.PW c + ipN6 A.d := rfl
  have lTY : A.TY c = A.TX c + ipXs A.d ^ A.t := rfl
  have lTZ : A.TZ c = A.TY c + ipYs A.d ^ A.t := rfl
  have lcol : A.colT c = A.TZ c + ipZs A.d ^ A.t := rfl
  have lpa : A.pa c = A.colT c + (2 * c.b - 1) ^ A.m c := rfl
  have lpb : A.pb c = A.pa c + ipXs A.d ^ A.t * c.b ^ A.m c := rfl
  have lres : A.res c = A.pb c + ipYs A.d ^ A.t * c.b ^ A.m c := rfl
  have lfe : A.feT c = A.res c + ipZs A.d ^ A.t * (2 * c.b - 1) ^ A.m c := rfl
  have hbA := hpre.belowX; have hbB := hpre.belowY; have hbC := hpre.belowZ
  have hbΦ := hpre.belowΦ
  have hlΦ : x.lenΦ = A.d.ACU * A.d.ABU * A.d.CU := by rw [IncProdInst.lenΦ, hxd]
  have hlX := hpre.lenX; have hlY := hpre.lenY; have hlP := hpre.lenΦ
  have hWords : ∀ z ∈ ipToomWords c, |z| ≤ lim.word := by
    intro z hz
    simp only [ipToomWords, List.mem_append] at hz
    rcases hz with (h | h) | h
    · exact (ipnMB_mem _ h).trans (hle _ (by omega))
    · exact (ipnMB_mem _ h).trans (hle _ (by omega))
    · exact (ipnMB_mem _ h).trans (hle _ (by omega))
  refine Meets.of_body hP.core ?_
  unfold ipCoreBody
  -- phase 1
  refine Ends.seq (A.T1 c) (200 + A.T3 c + A.T3b + A.T3c c + A.T4 c F φ)
    (Ends.mono (ipn_phase1 A c hP.inst hP.qr hP.clog hP.pow hpos hs hRF hscF hszF
      (hle _ (by omega)) hWords hsw (by omega) (by omega)) le_rfl ?_)
    (by unfold IpCA.Tc; omega)
  rintro σ1 ⟨μ1, rfl, hseg1, hso1⟩
  -- phase 2
  refine Ends.seq 200 (A.T3 c + A.T3b + A.T3c c + A.T4 c F φ)
    (Ends.mono (ipn_phase2 (μ := μ1) A c hpos hfeS hsw (hle _ (by omega)) (hle _ (by omega))
      (hle _ (by omega)) (hle 3 (by omega)) (hle _ (by omega))) le_rfl ?_) (by omega)
  rintro σ2 rfl
  rw [ipn_frame_pad (A.L2 c)]
  -- phase 3a
  refine Ends.seq (A.T3 c) (A.T3b + A.T3c c + A.T4 c F φ)
    (Ends.mono (ipn_phase3a (μ := μ1) A c 0 hP.ext hpos (hle _ (by omega)) hfeS hsw (by omega))
      le_rfl ?_) (by omega)
  rintro σ3 ⟨z3, μ3, rfl, htabs, hso3⟩
  have keep3 : ∀ z < A.fr + 2, μ3 z = μ z := fun z hz => by
    rw [hso3 z (Or.inl (by omega)), hso1 z (Or.inl hz)]
  have htabs' := htabs
  obtain ⟨tAU, tAV, tAW, tPW, -, -, -, -⟩ := htabs'
  -- phase 3b
  refine Ends.seq A.T3b (A.T3c c + A.T4 c F φ)
    (Ends.mono (ipn_phase3b (μ := μ3) A c z3 hP.zero hP.pokePhi hP.poke1 hpos φ tAU tAV tAW tPW
      (fun i hi => by
        have hi' : i < x.Φ.length := by rw [hlP, hlΦ]; exact hi
        rw [keep3 _ (by omega), ← hxf, hpre.segΦ.getD hi' 0])
      (by omega) hfeS hsw (by omega)) le_rfl ?_) (by omega)
  rintro σ4 ⟨z4, μ4, rfl, sGU, sGV, sGW, hso4⟩
  -- phase 3c
  refine Ends.seq (A.T3c c) (A.T4 c F φ)
    (Ends.mono (ipn_phase3c (μ := μ4) A c z4 hP.desc (hle _ (by omega)) hu hfeS hsw (by omega))
      le_rfl ?_) (by omega)
  rintro σ5 ⟨z5, μ5, rfl, hdesc, hso5⟩
  have keep5 : ∀ z < A.fr + 2, μ5 z = μ z := fun z hz => by
    rw [hso5 z (Or.inl (by omega)), hso4 z (Or.inl (by omega)), keep3 z hz]
  have keepT : ∀ z < A.dL c, μ5 z = μ1 z := fun z hz => by
    rw [hso5 z (Or.inl hz), hso4 z (Or.inl (by omega)), hso3 z (Or.inl (by omega))]
  -- phase 4
  refine Ends.mono (ipn_phase4 (μ := μ5) A c F x z5 hP.scat hP.eval hP.kron hP.mode hP.gath hP.div
    hpos hs hRF hscF ⟨hxd, hxt, hxL, hxa, hxb, hxc, hxB⟩ (by rw [← hxL]; exact hpre.L_pos)
    hlX hlY
    (fun i hi => by rw [keep5 _ (by omega), ← hxa]; exact hpre.segX i hi)
    (fun i hi => by rw [keep5 _ (by omega), ← hxb]; exact hpre.segY i hi)
    (fun v hv => by rw [← hxB]; exact hpre.bdX v hv)
    (fun v hv => by rw [← hxB]; exact hpre.bdY v hv)
    ⟨by omega, by omega, by omega⟩ hF
    (ipn_ffacts_keep (fun z hz => keep5 z (by omega)) hFA)
    (fun i hi => by rw [keepT _ (by simp only [lTlen] at hi; omega)]; exact hseg1 i hi)
    (fun i hi => by
      have : i < A.RG * ipXs A.d := by rw [← ppMatOf_len' (A.RG) (ipXs A.d)]; exact hi
      rw [hso5 _ (Or.inr (by omega))]; exact sGU i hi)
    (fun i hi => by
      have : i < A.RG * ipYs A.d := by rw [← ppMatOf_len' (A.RG) (ipYs A.d)]; exact hi
      rw [hso5 _ (Or.inr (by omega))]; exact sGV i hi)
    (fun i hi => by
      have : i < ipZs A.d * A.RG := by rw [← ppMatOf_len' (ipZs A.d) (A.RG)]; exact hi
      rw [hso5 _ (Or.inr (by omega))]; exact sGW i hi)
    (ipn_tabs_keep (fun z h1 h2 => by
      rw [hso5 z (Or.inr (by omega)), hso4 z (Or.inr (by omega))]) htabs)
    hdesc (hle (A.W4 c F φ) (by omega)) hsw hsp hd) le_rfl ?_
  rintro σ6 ⟨hseg, hkb⟩
  exact ⟨hseg, fun z hz => by rw [hkb z ⟨by omega, hz.2⟩, keep5 z (by omega)]⟩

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
# IP-N: the top's instance changes (t = 0, all dimensions one, a zero dimension)
-/

namespace APSPResearch
namespace Modular

open Light ThreeSumApsp Finset

/-- All dimensions one. -/
def ipnOnes : ShareDims := ⟨1, 1, 1, 1, 1, 1⟩

/-- `t = 0`: the output does not depend on the dimensions or on `Φ`. -/
theorem ipn_list_t0 (x : IncProdInst) (ht : x.t = 0) (l : List ℤ) :
    incProdList x = incProdList { x with d := ipnOnes, Φ := l } ∧
      x.lenZ = ({ x with d := ipnOnes, Φ := l } : IncProdInst).lenZ := by
  have hl : x.lenZ = ({ x with d := ipnOnes, Φ := l } : IncProdInst).lenZ := by
    simp [IncProdInst.lenZ, IncProdInst.nBC, IncProdInst.nAC, IncProdInst.nACU,
      IncProdInst.nCU, ht]
  refine ⟨?_, hl⟩
  unfold incProdList
  rw [← hl]
  refine List.map_congr_left fun k _ => ?_
  simp [incProdCoeff, incPhi, IncProdInst.nAB, IncProdInst.nAC, IncProdInst.nACU,
    IncProdInst.nABU, IncProdInst.nCU, IncProdInst.nBC, ht]

theorem ipn_incDigit_one (v i : ℕ) : incDigit 1 v i = 0 := by simp [incDigit, Nat.mod_one]

/-- All dimensions one and `t ≥ 1` with a binary `Φ`: `t` may be replaced by `1`. -/
theorem ipn_list_t1 (x : IncProdInst) (hd : x.d = ipnOnes) (ht : 1 ≤ x.t)
    (hΦ : x.Φ.getD 0 0 = 0 ∨ x.Φ.getD 0 0 = 1) :
    incProdList x = incProdList { x with t := 1 } ∧
      x.lenZ = ({ x with t := 1 } : IncProdInst).lenZ := by
  have hl : x.lenZ = ({ x with t := 1 } : IncProdInst).lenZ := by
    simp [IncProdInst.lenZ, IncProdInst.nBC, IncProdInst.nAC, IncProdInst.nACU,
      IncProdInst.nCU, hd, ipnOnes]
  have hphi : ∀ acu abu cu, incPhi x acu abu cu = incPhi { x with t := 1 } acu abu cu := by
    intro acu abu cu
    simp only [incPhi, hd, ipnOnes, ipn_incDigit_one, mul_one, add_zero, prod_const, card_range]
    rcases hΦ with h | h <;> rw [h]
    · rw [zero_pow (by omega)]; simp
    · simp
  refine ⟨?_, hl⟩
  unfold incProdList
  rw [← hl]
  refine List.map_congr_left fun k _ => ?_
  simp only [incProdCoeff, hphi]
  simp [IncProdInst.nAB, IncProdInst.nAC, IncProdInst.nACU, IncProdInst.nABU, IncProdInst.nCU,
    IncProdInst.nBC, hd, ipnOnes]

/-- A zero dimension and `t ≥ 1`: the output is zero. -/
theorem ipn_list_zero (x : IncProdInst) (ht : 1 ≤ x.t)
    (h0 : x.d.BC * x.d.AB * x.d.AC * x.d.ACU * x.d.ABU * x.d.CU = 0) :
    incProdList x = List.replicate x.lenZ 0 := by
  by_cases hab : x.d.AB = 0 ∨ x.d.ABU = 0
  · unfold incProdList
    rw [List.eq_replicate_iff]
    refine ⟨by simp, fun z hz => ?_⟩
    obtain ⟨k, -, rfl⟩ := List.mem_map.1 hz
    rcases hab with h | h
    · simp [incProdCoeff, IncProdInst.nAB, h, zero_pow (by omega : x.t ≠ 0)]
    · simp [incProdCoeff, IncProdInst.nABU, h, zero_pow (by omega : x.t ≠ 0)]
  · have hz : x.lenZ = 0 := by
      push_neg at hab
      have : x.d.BC * x.d.AC * x.d.ACU * x.d.CU = 0 := by
        rcases Nat.eq_zero_or_pos (x.d.BC * x.d.AC * x.d.ACU * x.d.CU) with h | h
        · exact h
        · exfalso
          have : 0 < x.d.BC * x.d.AB * x.d.AC * x.d.ACU * x.d.ABU * x.d.CU := by
            have h1 := Nat.pos_of_ne_zero hab.1
            have h2 := Nat.pos_of_ne_zero hab.2
            have e : x.d.BC * x.d.AB * x.d.AC * x.d.ACU * x.d.ABU * x.d.CU =
                (x.d.BC * x.d.AC * x.d.ACU * x.d.CU) * (x.d.AB * x.d.ABU) := by ring
            rw [e]; positivity
          omega
      simp only [IncProdInst.lenZ, IncProdInst.nBC, IncProdInst.nAC, IncProdInst.nACU,
        IncProdInst.nCU, ← mul_pow, this, zero_pow (by omega : x.t ≠ 0), zero_mul]
    unfold incProdList
    rw [hz]; rfl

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
# IP-N: the top frame and the zero branch
-/

namespace APSPResearch
namespace Modular

open Light ThreeSumApsp Finset

/-- The top's arguments with the free pointer (locals 0–13). -/
def ipnT0 (x : IncProdInst) (fr : ℕ) : List ℤ :=
  [(x.d.BC : ℤ), x.d.AB, x.d.AC, x.d.ACU, x.d.ABU, x.d.CU, x.t, x.L, x.Bd, x.f, x.a, x.b, x.c, fr]



theorem ipn_T0_set (x : IncProdInst) (fr j : ℕ) (l : List ℤ) (z : ℤ) :
    setLocal (ipnT0 x fr ++ l) (14 + j) z = ipnT0 x fr ++ setLocal l j z :=
  pqt_setLocal_append (ipnT0 x fr) l j z

/-- What every branch of the top leaves (before the final `set 0`). -/
def IpnTopQ (x : IncProdInst) (μ : ℕ → ℤ) (fr : ℕ) (σ : State) : Prop :=
  ∃ (l : List ℤ) (μ' : ℕ → ℤ), σ = ⟨frame l, μ'⟩ ∧ Seg μ' x.c (incProdList x) ∧
    KeptBut μ μ' fr x.c x.lenZ

/-- The product of the four output dimensions. -/
def ipnZ1 (x : IncProdInst) : ℕ := x.d.BC * x.d.AC * x.d.ACU * x.d.CU

/-- A bound of all partial products of the dimensions. -/
def ipnDD (x : IncProdInst) : ℕ :=
  (x.d.BC + 1) * (x.d.AB + 1) * (x.d.AC + 1) * (x.d.ACU + 1) * (x.d.ABU + 1) * (x.d.CU + 1)

/-- The words of the zero branch. -/
def ipnZW (x : IncProdInst) : ℕ :=
  ipnDD x + (ipnZ1 x ^ x.t + ipnZ1 x + x.t + 1) + ipnZ1 x ^ x.t * (2 * x.L) + 2 * x.L + 2

/-- The time of the zero branch. -/
def ipnZT (x : IncProdInst) : ℕ :=
  (if 2 ≤ ipnZ1 x then ppPowTime x.t else 0) + ipZeroTime (x.lenZ) + 100

theorem ipn_lenZ (x : IncProdInst) : x.lenZ = ipnZ1 x ^ x.t * (2 * x.L - 1) := by
  simp only [IncProdInst.lenZ, IncProdInst.nBC, IncProdInst.nAC, IncProdInst.nACU,
    IncProdInst.nCU, ipnZ1, mul_pow]

theorem ipnDD_ge (x : IncProdInst) :
    x.d.BC * x.d.AC ≤ ipnDD x ∧ x.d.BC * x.d.AC * x.d.ACU ≤ ipnDD x ∧ ipnZ1 x ≤ ipnDD x ∧
    x.d.BC * x.d.AB ≤ ipnDD x ∧ x.d.BC * x.d.AB * x.d.AC ≤ ipnDD x ∧
    x.d.BC * x.d.AB * x.d.AC * x.d.ACU ≤ ipnDD x ∧
    x.d.BC * x.d.AB * x.d.AC * x.d.ACU * x.d.ABU ≤ ipnDD x ∧
    x.d.BC * x.d.AB * x.d.AC * x.d.ACU * x.d.ABU * x.d.CU ≤ ipnDD x := by
  set a := x.d.BC; set b := x.d.AB; set c := x.d.AC; set e := x.d.ACU; set f := x.d.ABU
  set g := x.d.CU
  have hD : ipnDD x = (a + 1) * (b + 1) * (c + 1) * (e + 1) * (f + 1) * (g + 1) := rfl
  have h1 : a * c ≤ (a + 1) * (c + 1) := Nat.mul_le_mul (by omega) (by omega)
  have h2 : a * c * e ≤ (a + 1) * (c + 1) * (e + 1) := Nat.mul_le_mul h1 (by omega)
  have h3 : a * c * e * g ≤ (a + 1) * (c + 1) * (e + 1) * (g + 1) := Nat.mul_le_mul h2 (by omega)
  have k1 : a * b ≤ (a + 1) * (b + 1) := Nat.mul_le_mul (by omega) (by omega)
  have k2 : a * b * c ≤ (a + 1) * (b + 1) * (c + 1) := Nat.mul_le_mul k1 (by omega)
  have k3 : a * b * c * e ≤ (a + 1) * (b + 1) * (c + 1) * (e + 1) := Nat.mul_le_mul k2 (by omega)
  have k4 : a * b * c * e * f ≤ (a + 1) * (b + 1) * (c + 1) * (e + 1) * (f + 1) :=
    Nat.mul_le_mul k3 (by omega)
  have k5 : a * b * c * e * f * g ≤ (a + 1) * (b + 1) * (c + 1) * (e + 1) * (f + 1) * (g + 1) :=
    Nat.mul_le_mul k4 (by omega)
  have e1 : (a + 1) * (c + 1) ≤ ipnDD x := by
    rw [hD]
    calc (a + 1) * (c + 1) ≤ (a + 1) * (c + 1) * ((b + 1) * (e + 1) * (f + 1) * (g + 1)) :=
          Nat.le_mul_of_pos_right _ (by positivity)
      _ = _ := by ring
  have e2 : (a + 1) * (c + 1) * (e + 1) ≤ ipnDD x := by
    rw [hD]
    calc (a + 1) * (c + 1) * (e + 1) ≤
          (a + 1) * (c + 1) * (e + 1) * ((b + 1) * (f + 1) * (g + 1)) :=
          Nat.le_mul_of_pos_right _ (by positivity)
      _ = _ := by ring
  have e3 : (a + 1) * (c + 1) * (e + 1) * (g + 1) ≤ ipnDD x := by
    rw [hD]
    calc (a + 1) * (c + 1) * (e + 1) * (g + 1) ≤
          (a + 1) * (c + 1) * (e + 1) * (g + 1) * ((b + 1) * (f + 1)) :=
          Nat.le_mul_of_pos_right _ (by positivity)
      _ = _ := by ring
  have f1 : (a + 1) * (b + 1) * (c + 1) * (e + 1) * (f + 1) ≤ ipnDD x := by
    rw [hD]; exact Nat.le_mul_of_pos_right _ (by omega)
  have f2 : (a + 1) * (b + 1) * (c + 1) * (e + 1) ≤ (a + 1) * (b + 1) * (c + 1) * (e + 1) * (f + 1) :=
    Nat.le_mul_of_pos_right _ (by omega)
  have f3 : (a + 1) * (b + 1) * (c + 1) ≤ (a + 1) * (b + 1) * (c + 1) * (e + 1) :=
    Nat.le_mul_of_pos_right _ (by omega)
  have f4 : (a + 1) * (b + 1) ≤ (a + 1) * (b + 1) * (c + 1) := Nat.le_mul_of_pos_right _ (by omega)
  have hZ : ipnZ1 x = a * c * e * g := rfl
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by rw [hD]; exact k5⟩

set_option maxHeartbeats 4000000 in
theorem ipn_zeroBranch {lim : Limits} {P : Program} {d : ℕ} {μ : ℕ → ℤ} (x : IncProdInst)
    (fr : ℕ) (hpre : x.Pre μ fr) (ht : 1 ≤ x.t)
    (h0 : x.d.BC * x.d.AB * x.d.AC * x.d.ACU * x.d.ABU * x.d.CU = 0)
    (hP9 : P[9]? = some ppPowBody) (hP11 : P[11]? = some ipZeroBody)
    (hW : ((ipnZW x : ℕ) : ℤ) ≤ lim.word) (hsw : (lim.space : ℤ) ≤ lim.word)
    (hsp : fr ≤ lim.space) (hd : d < lim.depth) :
    Ends lim P d ipZeroBranch ⟨frame (ipnT0 x fr ++ [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]), μ⟩
      (ipnZT x) (IpnTopQ x μ fr) := by
  obtain ⟨g1, g2, g3, -, -, -, -, -⟩ := ipnDD_ge x
  have hle : ∀ z : ℕ, z ≤ ipnZW x → (z : ℤ) ≤ lim.word := fun z h =>
    le_trans (Nat.cast_le.2 h) hW
  have hWe : ipnZW x = ipnDD x + (ipnZ1 x ^ x.t + ipnZ1 x + x.t + 1) +
      ipnZ1 x ^ x.t * (2 * x.L) + 2 * x.L + 2 := rfl
  have hZ : ipnZ1 x = x.d.BC * x.d.AC * x.d.ACU * x.d.CU := rfl
  have hlZ := ipn_lenZ x
  have hbZ := hpre.belowZ
  have hL1 := hpre.L_pos
  have hlist := ipn_list_zero x ht h0
  have hT100 : 100 ≤ ipnZT x := by unfold ipnZT; omega
  have hZTe : ipnZT x = (if 2 ≤ ipnZ1 x then ppPowTime x.t else 0) + ipZeroTime x.lenZ + 100 := rfl
  unfold ipZeroBranch
  have hw1 : (x.d.BC : ℤ) * x.d.AC ≤ lim.word := by
    have := hle _ (by omega : x.d.BC * x.d.AC ≤ ipnZW x); push_cast at this; exact this
  have hw2 : (x.d.BC : ℤ) * x.d.AC * x.d.ACU ≤ lim.word := by
    have := hle _ (by omega : x.d.BC * x.d.AC * x.d.ACU ≤ ipnZW x); push_cast at this; exact this
  have hw3 : (x.d.BC : ℤ) * x.d.AC * x.d.ACU * x.d.CU ≤ lim.word := by
    have := hle _ (by omega : ipnZ1 x ≤ ipnZW x); push_cast [hZ] at this; exact this
  refine Ends.setToThen ((ipnZ1 x : ℕ) : ℤ) ?_
    (by refine ⟨?_, ?_⟩ <;> simp [Expr.Safe, Expr.val, frame, ipnT0, abs_le, Op.eval] <;>
          (try push_cast) <;> (try and_intros) <;> (try omega) <;> simp [hZ])
    (by simp [Expr.cost]; omega)
  rw [show (24 : ℕ) = 14 + 10 from rfl, ipn_T0_set]
  simp only [setLocal]
  refine Ends.ite (ipnZT x - 20) (by simp [Cond.Safe, Expr.Safe, frame, ipnT0, abs_le]; omega)
    (fun hc => ?_) (fun hc => ?_) (by simp [Cond.cost, Expr.cost]; omega)
  · have hz : ipnZ1 x = 0 := by
      simp [Cond.Holds, Expr.val, frame, ipnT0] at hc; exact_mod_cast hc
    have hl0 : x.lenZ = 0 := by rw [hlZ, hz, zero_pow (by omega), zero_mul]
    refine Ends.skip ⟨_, μ, rfl, ?_, fun _ _ => rfl⟩
    rw [hlist, hl0]; intro i hi; simp at hi
  · have hz : ipnZ1 x ≠ 0 := by
      intro h; apply hc; simp [Cond.Holds, Expr.val, frame, ipnT0, h]
    have hpw1 : 1 ≤ ipnZ1 x ^ x.t := Nat.one_le_pow _ _ (by omega)
    have hw4 : ((ipnZ1 x ^ x.t * (2 * x.L - 1) : ℕ) : ℤ) ≤ lim.word :=
      hle _ (by have := Nat.mul_le_mul_left (ipnZ1 x ^ x.t) (by omega : 2 * x.L - 1 ≤ 2 * x.L); omega)
    have hw5 : ((2 * x.L : ℕ) : ℤ) ≤ lim.word := hle _ (by omega)
    have fin : ∀ (z25 : ℤ) (T' : ℕ), z25 = ((ipnZ1 x ^ x.t : ℕ) : ℤ) → ipZeroTime x.lenZ + 40 ≤ T' →
        Ends lim P d (.call 11 [v 12, v 25 *' (v 7 +' v 7 -' k 1)] 26)
          ⟨frame (ipnT0 x fr ++ [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (ipnZ1 x : ℤ), z25, 0]), μ⟩ T'
          (IpnTopQ x μ fr) := by
      intro z25 T' hz25 hT'
      refine Ends.callTo (ipZero_meets (d := d + 1) hP11 (dst := x.c) (n := x.lenZ) hsw (by omega))
        (fun r μ' ⟨hzero, hso⟩ => ⟨_, μ', rfl, ?_, fun z hz => hso z hz.2⟩) ?_ hd
        (by simp [Expr.cost]; omega)
      · rw [hlist]; intro i hi
        simp only [List.length_replicate] at hi
        rw [hzero i hi, List.getElem_replicate]
      · have hc2 : (((2 * x.L - 1 : ℕ)) : ℤ) = x.L + x.L - 1 := by omega
        have hLL : |(x.L : ℤ) + x.L - 1| = x.L + x.L - 1 := abs_of_nonneg (by omega)
        have hw4' : ((ipnZ1 x : ℕ) : ℤ) ^ x.t * ((x.L : ℤ) + x.L - 1) ≤ lim.word := by
          rw [← hc2]; push_cast at hw4; exact hw4
        have hEq : ((ipnZ1 x : ℕ) : ℤ) ^ x.t * ((x.L : ℤ) + x.L - 1) = (x.lenZ : ℤ) := by
          rw [hlZ, Nat.cast_mul, Nat.cast_pow, hc2]
        rw [hz25]
        refine ⟨?_, ?_⟩ <;> simp [Expr.Safe, Expr.val, frame, ipnT0, abs_le, Op.eval, hLL, hEq] <;>
          (try push_cast at hw4 hw5 ⊢) <;> (try and_intros) <;> (try omega)
    refine Ends.iteThen (fun hc1 => ?_) (fun hc1 => ?_)
      (by simp [Cond.Safe, Expr.Safe, frame, ipnT0, abs_le]; omega)
      (by simp [Cond.cost, Expr.cost]; omega)
    · have h1 : ipnZ1 x = 1 := by
        simp [Cond.Holds, Expr.val, frame, ipnT0] at hc1; exact_mod_cast hc1
      refine Ends.setToThen 1 ?_ (by simp [Expr.Gives, Expr.Safe, Expr.val]; omega)
        (by simp [Expr.cost]; omega)
      rw [show (25 : ℕ) = 14 + 11 from rfl, ipn_T0_set]
      simp only [setLocal]
      exact fin 1 _ (by rw [h1, one_pow]; rfl) (by simp [Expr.cost, Cond.cost]; omega)
    · have h2 : 2 ≤ ipnZ1 x := by
        have hne1 : ipnZ1 x ≠ 1 := fun h => hc1 (by simp [Cond.Holds, Expr.val, frame, ipnT0, h])
        omega
      have hZTe2 : ipnZT x = ppPowTime x.t + ipZeroTime x.lenZ + 100 := by
        rw [hZTe, if_pos h2]
      have hpw : ((ipnZ1 x ^ x.t + ipnZ1 x + x.t + 1 : ℕ) : ℤ) ≤ lim.word := hle _ (by omega)
      refine Ends.callToThen (ppPow_meets (d := d + 1) hP9 (base := ipnZ1 x) (e := x.t)
        (by omega) hpw) (fun r μ' ⟨hr, hμ⟩ => ?_) ?_ hd (by simp [Expr.cost]; omega)
      · subst hμ hr
        rw [show (25 : ℕ) = 14 + 11 from rfl, ipn_T0_set]
        simp only [setLocal]
        exact fin _ _ rfl (by simp [Expr.cost, Cond.cost]; omega)
      · refine ⟨?_, ?_⟩ <;> simp [Expr.Safe, Expr.val, frame, ipnT0, abs_le] <;> (try omega)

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
# IP-N: the `t = 0` branch (the core on all-one dimensions, off the menu)
-/

namespace APSPResearch
namespace Modular

open Light ThreeSumApsp Finset

/-- The dummy entry formula of the off-menu calls (`q = 0`, never read). -/
def ipnF0 : PpFormula :=
  ⟨⟨1, 1, []⟩, ⟨1, 1, []⟩, ⟨1, 1, []⟩, 1, fun _ _ _ => 0⟩

/-- The core arguments off the menu, at dimensions `d'` and power `t'`. -/
def ipnAOff (d' : ShareDims) (t' : ℕ) (x : IncProdInst) (fr : ℕ) : IpCA :=
  ⟨d', t', x.L, x.Bd, x.f, x.a, x.b, x.c, t' + 1, 1, 1, 1, 1, 1, 1, fr, fr, fr, fr⟩

/-- The instance the `t = 0` core call solves. -/
def ipnX0 (x : IncProdInst) (μ : ℕ → ℤ) : IncProdInst := { x with d := ipnOnes, Φ := [μ x.f] }

theorem ipnOnes_pos : IpnPos ipnOnes := by
  simp [IpnPos, ipnOnes]

/-- The time of the `t = 0` branch. -/
def ipnT0T (c : PpConv) (x : IncProdInst) (μ : ℕ → ℤ) (fr : ℕ) : ℕ :=
  (ipnAOff ipnOnes 0 x fr).Tc c ipnF0 (fun i => (ipnX0 x μ).Φ.getD i 0) + 200

set_option maxHeartbeats 4000000 in
theorem ipn_t0Branch {lim : Limits} {P : Program} {d : ℕ} {μ : ℕ → ℤ} (c : PpConv)
    (x : IncProdInst) (fr : ℕ) (p14 : ℤ) (hpre : x.Pre μ fr) (ht : x.t = 0) (hP : IpnProcs P c)
    (hW : (((ipnAOff ipnOnes 0 x fr).Wc c ipnF0 (fun i => (ipnX0 x μ).Φ.getD i 0) : ℕ) : ℤ) ≤
      lim.word)
    (hsw : (lim.space : ℤ) ≤ lim.word)
    (hsp : (ipnAOff ipnOnes 0 x fr).feT c +
      (ipnAOff ipnOnes 0 x fr).C4 c ipnF0 (fun i => (ipnX0 x μ).Φ.getD i 0) ≤ lim.space)
    (hd : d + 4 ≤ lim.depth) :
    Ends lim P d ipT0Branch
      ⟨frame (ipnT0 x fr ++ [p14, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]), μ⟩ (ipnT0T c x μ fr)
      (IpnTopQ x μ fr) := by
  set A := ipnAOff ipnOnes 0 x fr with hA
  have hL := hpre.L_pos
  have hbZ := hpre.belowZ
  have hbΦ := hpre.belowΦ
  obtain ⟨hlist, hlZ⟩ := ipn_list_t0 x ht [μ x.f]
  have hlZ1 : 1 ≤ x.lenZ := by
    rw [ipn_lenZ, ht, pow_zero, one_mul]; omega
  have hpre' : IpnPre (ipnX0 x μ) μ A.fr := by
    refine ⟨hpre.L_pos, rfl, ?_, ?_, fun i hi => ?_, hpre.segX, hpre.segY, hpre.bdX, hpre.bdY,
      ?_, ?_, ?_, ?_⟩
    · show x.X.length = _
      rw [hpre.lenX]; simp [ipnX0, IncProdInst.lenX, IncProdInst.nAB, IncProdInst.nAC,
        IncProdInst.nACU, IncProdInst.nABU, ht]
    · show x.Y.length = _
      rw [hpre.lenY]; simp [ipnX0, IncProdInst.lenY, IncProdInst.nBC, IncProdInst.nAB,
        IncProdInst.nABU, ht]
    · simp [ipnX0] at hi; subst hi; simp [ipnX0]
    · show x.f + 1 * 1 * 1 ≤ fr
      have : x.f ≤ x.c := le_trans (Nat.le_add_right _ _) hbΦ
      omega
    · have := hpre.belowX
      have e : (ipnX0 x μ).lenX = x.lenX := by
        simp [ipnX0, IncProdInst.lenX, IncProdInst.nAB, IncProdInst.nAC, IncProdInst.nACU,
          IncProdInst.nABU, ht]
      show x.a + _ ≤ x.c
      rw [e]; omega
    · have := hpre.belowY
      have e : (ipnX0 x μ).lenY = x.lenY := by
        simp [ipnX0, IncProdInst.lenY, IncProdInst.nBC, IncProdInst.nAB, IncProdInst.nABU, ht]
      show x.b + _ ≤ x.c
      rw [e]; omega
    · show x.c + (ipnX0 x μ).lenZ ≤ fr
      have : (ipnX0 x μ).lenZ = x.lenZ := hlZ.symm
      omega
  have hcore := ipn_core_meets (d := d + 1) A c ipnF0 (ipnX0 x μ) hP ipnOnes_pos le_rfl le_rfl
    le_rfl le_rfl ⟨rfl, ht, rfl, rfl, rfl, rfl, rfl, rfl⟩ hpre' (fun h => absurd h (by simp [A,
      ipnAOff, IpCA.nq])) (fun h => absurd h (by simp [A, ipnAOff, IpCA.nq]))
    ⟨le_rfl, le_rfl, le_rfl⟩ hW hsw hsp (by omega)
  have hfrfe : fr ≤ A.feT c := by
    show A.fr ≤ A.feT c
    simp only [IpCA.feT, IpCA.res, IpCA.pb, IpCA.pa, IpCA.colT, IpCA.TZ, IpCA.TY, IpCA.TX,
      IpCA.PW, IpCA.AW, IpCA.AV, IpCA.AU, IpCA.GW, IpCA.GV, IpCA.GU, IpCA.dO, IpCA.dR, IpCA.dL]
    omega
  have hfrw : (fr : ℤ) ≤ lim.word := le_trans (Nat.cast_le.2 (by omega : fr ≤ lim.space)) hsw
  have h1w : (1 : ℤ) ≤ lim.word := by
    refine le_trans ?_ (le_trans (Nat.cast_le.2 (by unfold IpCA.Wc; omega :
      3 ≤ A.Wc c ipnF0 (fun i => (ipnX0 x μ).Φ.getD i 0))) hW)
    norm_num
  have hTe : ipnT0T c x μ fr = A.Tc c ipnF0 (fun i => (ipnX0 x μ).Φ.getD i 0) + 200 := rfl
  rw [hTe]
  unfold ipT0Branch
  refine Ends.setToThen 1 ?_ (by simp [Expr.Gives, Expr.Safe, Expr.val, abs_le]; omega)
    (by simp [Expr.cost])
  rw [show (15 : ℕ) = 14 + 1 from rfl, ipn_T0_set]; simp only [setLocal]
  refine Ends.setToThen 1 ?_ (by simp [Expr.Gives, Expr.Safe, Expr.val, abs_le]; omega)
    (by simp [Expr.cost])
  rw [show (16 : ℕ) = 14 + 2 from rfl, ipn_T0_set]; simp only [setLocal]
  refine Ends.setToThen 1 ?_ (by simp [Expr.Gives, Expr.Safe, Expr.val, abs_le]; omega)
    (by simp [Expr.cost])
  rw [show (17 : ℕ) = 14 + 3 from rfl, ipn_T0_set]; simp only [setLocal]
  refine Ends.setToThen 1 ?_ (by simp [Expr.Gives, Expr.Safe, Expr.val, abs_le]; omega)
    (by simp [Expr.cost])
  rw [show (18 : ℕ) = 14 + 4 from rfl, ipn_T0_set]; simp only [setLocal]
  refine Ends.setToThen 1 ?_ (by simp [Expr.Gives, Expr.Safe, Expr.val, abs_le]; omega)
    (by simp [Expr.cost])
  rw [show (19 : ℕ) = 14 + 5 from rfl, ipn_T0_set]; simp only [setLocal]
  refine Ends.setToThen 1 ?_ (by simp [Expr.Gives, Expr.Safe, Expr.val, abs_le]; omega)
    (by simp [Expr.cost])
  rw [show (20 : ℕ) = 14 + 6 from rfl, ipn_T0_set]; simp only [setLocal]
  refine Ends.setToThen 0 ?_ (by simp [Expr.Gives, Expr.Safe, Expr.val, abs_le]; omega)
    (by simp [Expr.cost])
  rw [show (21 : ℕ) = 14 + 7 from rfl, ipn_T0_set]; simp only [setLocal]
  refine Ends.callTo hcore (fun r μ' ⟨hseg, hk⟩ => ⟨_, μ', rfl, ?_, ?_⟩) ?_ (by omega)
    (by simp only [ipOffArgs, List.map, Expr.cost, List.sum_cons, List.sum_nil]; omega)
  · rw [hlist]; exact hseg
  · rw [hlZ]; exact hk
  · refine ⟨?_, ?_⟩ <;>
      simp [ipOffArgs, IpCA.L0, A, ipnAOff, ipnOnes, Expr.Safe, Expr.val, frame, ipnT0, abs_le,
        Op.eval, Limits.Addr] <;> omega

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
# IP-N: the normal branch (`t ≥ 1`, all dimensions positive)

Proves `ipn_normBranch`: setup of locals 15–22 (with `t' = ipTeff x.d x.t`),
selection loop `ipSelBlocks`, and dispatch `ipDisp` (both on-menu and off-menu).
-/

namespace APSPResearch
namespace Modular

open Light ThreeSumApsp Finset

/-! ## Program lookups and entry normalization predicate -/


theorem ipnProg_inst (pl : IpPlan) (R : Program) {j : ℕ} (hj : j < pl.ents.length) :
    (ipProg pl ++ R)[17 + j]? =
      some (selectorArenaInstallCoefficientsBody (ipEntWords pl.ents[j])) := by
  unfold ipProg
  rw [List.append_assoc, List.getElem?_append_right (by simp),
    List.getElem?_append_left (by simp; omega)]
  simp [hj]

/-- An entry whose three formula matrices have exact length `R * X`. -/
def IpnEntNorm (e : IpEnt) : Prop :=
  e.F.U.M.length = e.F.U.R * e.F.U.X ∧ e.F.V.M.length = e.F.V.R * e.F.V.X ∧
    e.F.W.M.length = e.F.W.R * e.F.W.X

/-! ## Selection bounds and helpers -/

/-- Word bound for comparing `d` against `e` via `ipDimDiff`. -/
def ipnDimDiffW (d e : ShareDims) : ℕ :=
  (d.BC + e.BC + 1) ^ 2 + (d.AB + e.AB + 1) ^ 2 + (d.AC + e.AC + 1) ^ 2 +
    (d.ACU + e.ACU + 1) ^ 2 + (d.ABU + e.ABU + 1) ^ 2 + (d.CU + e.CU + 1) ^ 2

/-- Word bound for comparing `Φ` against a binary table via `ipPhiCmp`. -/
def ipnPhiW (Φ : List ℤ) : ℕ := (Φ.map fun z => (z.toNat + 1) ^ 2).sum + Φ.length + 1

/-- Word bound for all selection blocks. -/
def ipnSelW (es : List IpEnt) (x : IncProdInst) : ℕ :=
  (es.map fun e => ipnDimDiffW x.d e.d + ipnPhiW e.Φ).sum + es.length + x.t + 2

/-- Time bound for `ipSelBlocks`. -/
def ipnSelT (es : List IpEnt) : ℕ := (es.map fun e => 20 * e.Φ.length + 120).sum

/-- Core arguments for an on-menu entry `e` at effective power `t'`. -/
def ipnAEnt (e : IpEnt) (t' : ℕ) (x : IncProdInst) (fr : ℕ) : IpCA :=
  ⟨x.d, t', x.L, x.Bd, x.f, x.a, x.b, x.c, e.s, e.F.U.R, e.F.U.X, e.F.V.X, e.F.W.R,
    e.F.s.toNat, e.size, fr + 2, fr + 2 + e.F.U.M.length,
    fr + 2 + e.F.U.M.length + e.F.V.M.length, fr + 2 + (ipEntWords e).length⟩

/-- Word bound for installing and running entry `e`. -/
def ipnEntW (e : IpEnt) (c : PpConv) (t' : ℕ) (x : IncProdInst) (fr : ℕ) : ℕ :=
  (ipnAEnt e t' x fr).Wc c e.F (fun i => x.Φ.getD i 0) +
    ipnMB e.F.U + ipnMB e.F.V + ipnMB e.F.W + (ipEntWords e).length +
    e.s + e.F.U.R + e.F.U.X + e.F.V.X + e.F.W.R + e.F.s.toNat + e.size + 4

/-- Time bound for installing and running entry `e`. -/
def ipnEntT (e : IpEnt) (c : PpConv) (t' : ℕ) (x : IncProdInst) (fr : ℕ) : ℕ :=
  9 * (ipEntWords e).length + (ipnAEnt e t' x fr).Tc c e.F (fun i => x.Φ.getD i 0) + 120

/-- Time bound for the off-menu core call at effective power `t'`. -/
def ipnOffT (c : PpConv) (t' : ℕ) (x : IncProdInst) (fr : ℕ) : ℕ :=
  (ipnAOff x.d t' x fr).Tc c ipnF0 (fun i => x.Φ.getD i 0) + 120


theorem ipn_sq_nat_le (a b : ℕ) : |((a : ℤ) - (b : ℤ))| ≤ (a + b : ℕ) ∧
    |((a : ℤ) - (b : ℤ)) * ((a : ℤ) - (b : ℤ))| ≤ ((a + b) ^ 2 : ℕ) := by
  have h1 : |((a : ℤ) - (b : ℤ))| ≤ (a + b : ℕ) := by
    rw [abs_le]; push_cast; omega
  refine ⟨h1, ?_⟩
  rw [abs_mul, sq]
  exact_mod_cast mul_le_mul h1 h1 (abs_nonneg _) (Nat.cast_nonneg _)

theorem ipn_sq_le_one (a b : ℕ) : (a + b) ^ 2 ≤ (a + b + 1) ^ 2 ∧
    a + b ≤ (a + b + 1) ^ 2 ∧ a ≤ (a + b + 1) ^ 2 ∧ b ≤ (a + b + 1) ^ 2 := by
  have h1 : a + b ≤ a + b + 1 := by omega
  have h2 : a + b + 1 ≤ (a + b + 1) ^ 2 := Nat.le_self_pow (by omega) _
  have h3 : (a + b) ^ 2 ≤ (a + b + 1) ^ 2 := Nat.pow_le_pow_left h1 2
  omega

theorem ipn_sq_safe {lim : Limits} {σ : State} {e : Expr} {a b : ℕ}
    (he : e.Gives lim σ (a : ℤ)) (hb : (b : ℤ) ≤ lim.word)
    (hsub : |((a : ℤ) - (b : ℤ))| ≤ lim.word)
    (hsq : ((a : ℤ) - (b : ℤ)) * ((a : ℤ) - (b : ℤ)) ≤ lim.word) :
    (ipSq e b).Safe lim σ := by
  have hnn : 0 ≤ ((a : ℤ) - (b : ℤ)) * ((a : ℤ) - (b : ℤ)) := mul_self_nonneg _
  simp only [ipSq, Expr.Safe, Expr.val, Op.eval, he.2]
  exact ⟨⟨he.1, hb, hsub⟩, ⟨he.1, hb, hsub⟩, by rw [abs_of_nonneg hnn]; exact hsq⟩

/-- Evaluating `ipDimDiff` on the top frame gives a nonnegative integer `D` which is `0` iff `x.d = e`. -/
theorem ipn_dimDiff_gives {lim : Limits} {μ : ℕ → ℤ} (x : IncProdInst) (fr : ℕ) (l : List ℤ)
    (e : ShareDims) (hW : ((ipnDimDiffW x.d e : ℕ) : ℤ) ≤ lim.word) :
    ∃ D : ℕ, (ipDimDiff e).Gives lim ⟨frame (ipnT0 x fr ++ l), μ⟩ (D : ℤ) ∧
      (D = 0 ↔ x.d = e) ∧ D ≤ ipnDimDiffW x.d e := by
  set t0 := ((x.d.BC : ℤ) - e.BC) * ((x.d.BC : ℤ) - e.BC)
  set t1 := ((x.d.AB : ℤ) - e.AB) * ((x.d.AB : ℤ) - e.AB)
  set t2 := ((x.d.AC : ℤ) - e.AC) * ((x.d.AC : ℤ) - e.AC)
  set t3 := ((x.d.ACU : ℤ) - e.ACU) * ((x.d.ACU : ℤ) - e.ACU)
  set t4 := ((x.d.ABU : ℤ) - e.ABU) * ((x.d.ABU : ℤ) - e.ABU)
  set t5 := ((x.d.CU : ℤ) - e.CU) * ((x.d.CU : ℤ) - e.CU)
  have hn0 : 0 ≤ t0 := mul_self_nonneg _
  have hn1 : 0 ≤ t1 := mul_self_nonneg _
  have hn2 : 0 ≤ t2 := mul_self_nonneg _
  have hn3 : 0 ≤ t3 := mul_self_nonneg _
  have hn4 : 0 ≤ t4 := mul_self_nonneg _
  have hn5 : 0 ≤ t5 := mul_self_nonneg _
  have s0 := ipn_sq_nat_le x.d.BC e.BC; have q0 := ipn_sq_le_one x.d.BC e.BC
  have s1 := ipn_sq_nat_le x.d.AB e.AB; have q1 := ipn_sq_le_one x.d.AB e.AB
  have s2 := ipn_sq_nat_le x.d.AC e.AC; have q2 := ipn_sq_le_one x.d.AC e.AC
  have s3 := ipn_sq_nat_le x.d.ACU e.ACU; have q3 := ipn_sq_le_one x.d.ACU e.ACU
  have s4 := ipn_sq_nat_le x.d.ABU e.ABU; have q4 := ipn_sq_le_one x.d.ABU e.ABU
  have s5 := ipn_sq_nat_le x.d.CU e.CU; have q5 := ipn_sq_le_one x.d.CU e.CU
  have hD_nn : 0 ≤ t0 + t1 + t2 + t3 + t4 + t5 := by omega
  set D : ℕ := (t0 + t1 + t2 + t3 + t4 + t5).toNat with hD_def
  have hD_cast : (D : ℤ) = t0 + t1 + t2 + t3 + t4 + t5 := Int.toNat_of_nonneg hD_nn
  have hb0 : t0 ≤ ((x.d.BC + e.BC + 1) ^ 2 : ℕ) := by
    have := s0.2; rw [abs_of_nonneg hn0] at this; exact_mod_cast this.trans (Nat.cast_le.2 q0.1)
  have hb1 : t1 ≤ ((x.d.AB + e.AB + 1) ^ 2 : ℕ) := by
    have := s1.2; rw [abs_of_nonneg hn1] at this; exact_mod_cast this.trans (Nat.cast_le.2 q1.1)
  have hb2 : t2 ≤ ((x.d.AC + e.AC + 1) ^ 2 : ℕ) := by
    have := s2.2; rw [abs_of_nonneg hn2] at this; exact_mod_cast this.trans (Nat.cast_le.2 q2.1)
  have hb3 : t3 ≤ ((x.d.ACU + e.ACU + 1) ^ 2 : ℕ) := by
    have := s3.2; rw [abs_of_nonneg hn3] at this; exact_mod_cast this.trans (Nat.cast_le.2 q3.1)
  have hb4 : t4 ≤ ((x.d.ABU + e.ABU + 1) ^ 2 : ℕ) := by
    have := s4.2; rw [abs_of_nonneg hn4] at this; exact_mod_cast this.trans (Nat.cast_le.2 q4.1)
  have hb5 : t5 ≤ ((x.d.CU + e.CU + 1) ^ 2 : ℕ) := by
    have := s5.2; rw [abs_of_nonneg hn5] at this; exact_mod_cast this.trans (Nat.cast_le.2 q5.1)
  have hWe : ((ipnDimDiffW x.d e : ℕ) : ℤ) =
      ((x.d.BC + e.BC + 1) ^ 2 : ℕ) + ((x.d.AB + e.AB + 1) ^ 2 : ℕ) +
      ((x.d.AC + e.AC + 1) ^ 2 : ℕ) + ((x.d.ACU + e.ACU + 1) ^ 2 : ℕ) +
      ((x.d.ABU + e.ABU + 1) ^ 2 : ℕ) + ((x.d.CU + e.CU + 1) ^ 2 : ℕ) := by
    unfold ipnDimDiffW; push_cast; rfl
  have hDW : D ≤ ipnDimDiffW x.d e := by
    have : (D : ℤ) ≤ (ipnDimDiffW x.d e : ℕ) := by rw [hD_cast, hWe]; omega
    exact Nat.cast_le.1 this
  refine ⟨D, ⟨?_, ?_⟩, ?_, hDW⟩
  · have hle : ∀ n : ℕ, n ≤ ipnDimDiffW x.d e → (n : ℤ) ≤ lim.word :=
      fun n hn => le_trans (Nat.cast_le.2 hn) hW
    have hwl : ∀ z : ℤ, 0 ≤ z → z ≤ (ipnDimDiffW x.d e : ℕ) → |z| ≤ lim.word :=
      fun z h0 h1 => by rw [abs_of_nonneg h0]; exact le_trans h1 hW
    have h0w : (x.d.BC + e.BC + 1) ^ 2 ≤ ipnDimDiffW x.d e := by unfold ipnDimDiffW; omega
    have h1w : (x.d.AB + e.AB + 1) ^ 2 ≤ ipnDimDiffW x.d e := by unfold ipnDimDiffW; omega
    have h2w : (x.d.AC + e.AC + 1) ^ 2 ≤ ipnDimDiffW x.d e := by unfold ipnDimDiffW; omega
    have h3w : (x.d.ACU + e.ACU + 1) ^ 2 ≤ ipnDimDiffW x.d e := by unfold ipnDimDiffW; omega
    have h4w : (x.d.ABU + e.ABU + 1) ^ 2 ≤ ipnDimDiffW x.d e := by unfold ipnDimDiffW; omega
    have h5w : (x.d.CU + e.CU + 1) ^ 2 ≤ ipnDimDiffW x.d e := by unfold ipnDimDiffW; omega
    have hs0 : (ipSq (v 0) e.BC).Safe lim ⟨frame (ipnT0 x fr ++ l), μ⟩ :=
      ipn_sq_safe ⟨trivial, by simp [Expr.val, frame, ipnT0]⟩ (hle _ (q0.2.2.2.trans h0w))
        (s0.1.trans (hle _ (q0.2.1.trans h0w))) (hb0.trans (hle _ h0w))
    have hs1 : (ipSq (v 1) e.AB).Safe lim ⟨frame (ipnT0 x fr ++ l), μ⟩ :=
      ipn_sq_safe ⟨trivial, by simp [Expr.val, frame, ipnT0]⟩ (hle _ (q1.2.2.2.trans h1w))
        (s1.1.trans (hle _ (q1.2.1.trans h1w))) (hb1.trans (hle _ h1w))
    have hs2 : (ipSq (v 2) e.AC).Safe lim ⟨frame (ipnT0 x fr ++ l), μ⟩ :=
      ipn_sq_safe ⟨trivial, by simp [Expr.val, frame, ipnT0]⟩ (hle _ (q2.2.2.2.trans h2w))
        (s2.1.trans (hle _ (q2.2.1.trans h2w))) (hb2.trans (hle _ h2w))
    have hs3 : (ipSq (v 3) e.ACU).Safe lim ⟨frame (ipnT0 x fr ++ l), μ⟩ :=
      ipn_sq_safe ⟨trivial, by simp [Expr.val, frame, ipnT0]⟩ (hle _ (q3.2.2.2.trans h3w))
        (s3.1.trans (hle _ (q3.2.1.trans h3w))) (hb3.trans (hle _ h3w))
    have hs4 : (ipSq (v 4) e.ABU).Safe lim ⟨frame (ipnT0 x fr ++ l), μ⟩ :=
      ipn_sq_safe ⟨trivial, by simp [Expr.val, frame, ipnT0]⟩ (hle _ (q4.2.2.2.trans h4w))
        (s4.1.trans (hle _ (q4.2.1.trans h4w))) (hb4.trans (hle _ h4w))
    have hs5 : (ipSq (v 5) e.CU).Safe lim ⟨frame (ipnT0 x fr ++ l), μ⟩ :=
      ipn_sq_safe ⟨trivial, by simp [Expr.val, frame, ipnT0]⟩ (hle _ (q5.2.2.2.trans h5w))
        (s5.1.trans (hle _ (q5.2.1.trans h5w))) (hb5.trans (hle _ h5w))
    have hv0 : (ipSq (v 0) e.BC).val ⟨frame (ipnT0 x fr ++ l), μ⟩ = t0 := by
      simp [ipSq, Expr.val, frame, ipnT0, Op.eval, t0]
    have hv1 : (ipSq (v 1) e.AB).val ⟨frame (ipnT0 x fr ++ l), μ⟩ = t1 := by
      simp [ipSq, Expr.val, frame, ipnT0, Op.eval, t1]
    have hv2 : (ipSq (v 2) e.AC).val ⟨frame (ipnT0 x fr ++ l), μ⟩ = t2 := by
      simp [ipSq, Expr.val, frame, ipnT0, Op.eval, t2]
    have hv3 : (ipSq (v 3) e.ACU).val ⟨frame (ipnT0 x fr ++ l), μ⟩ = t3 := by
      simp [ipSq, Expr.val, frame, ipnT0, Op.eval, t3]
    have hv4 : (ipSq (v 4) e.ABU).val ⟨frame (ipnT0 x fr ++ l), μ⟩ = t4 := by
      simp [ipSq, Expr.val, frame, ipnT0, Op.eval, t4]
    have hv5 : (ipSq (v 5) e.CU).val ⟨frame (ipnT0 x fr ++ l), μ⟩ = t5 := by
      simp [ipSq, Expr.val, frame, ipnT0, Op.eval, t5]
    unfold ipDimDiff
    refine ⟨⟨⟨⟨⟨hs0, hs1, ?_⟩, hs2, ?_⟩, hs3, ?_⟩, hs4, ?_⟩, hs5, ?_⟩
    all_goals simp only [Expr.val, Op.eval, hv0, hv1, hv2, hv3, hv4, hv5]
    all_goals exact hwl _ (by omega) (by rw [hWe]; omega)
  · simp [ipDimDiff, ipSq, Expr.val, frame, ipnT0, Op.eval, hD_cast, t0, t1, t2, t3, t4, t5]
  · constructor
    · intro h0
      have hs0 : t0 + t1 + t2 + t3 + t4 + t5 = 0 := by omega
      have e0 : t0 = 0 := by omega
      have e1 : t1 = 0 := by omega
      have e2 : t2 = 0 := by omega
      have e3 : t3 = 0 := by omega
      have e4 : t4 = 0 := by omega
      have e5 : t5 = 0 := by omega
      have f0 : x.d.BC = e.BC := by
        have := mul_self_eq_zero.1 e0; omega
      have f1 : x.d.AB = e.AB := by
        have := mul_self_eq_zero.1 e1; omega
      have f2 : x.d.AC = e.AC := by
        have := mul_self_eq_zero.1 e2; omega
      have f3 : x.d.ACU = e.ACU := by
        have := mul_self_eq_zero.1 e3; omega
      have f4 : x.d.ABU = e.ABU := by
        have := mul_self_eq_zero.1 e4; omega
      have f5 : x.d.CU = e.CU := by
        have := mul_self_eq_zero.1 e5; omega
      cases xd : x.d; cases e
      simp_all
    · intro hEq
      subst hEq
      have : t0 + t1 + t2 + t3 + t4 + t5 = 0 := by
        simp [t0, t1, t2, t3, t4, t5]
      omega

/-- Running `ipPhiCmp i zs` accumulates `∑ (μ(x.f + i + k) - zs[k])^2` into local 23. -/
theorem ipn_phiCmp {lim : Limits} {P : Program} {d : ℕ} {μ : ℕ → ℤ} (x : IncProdInst) (fr : ℕ)
    (hsw : (lim.space : ℤ) ≤ lim.word) :
    ∀ (zs : List ℤ) (i : ℕ) (p14 p15 p16 p17 p18 p19 p20 p21 p22 : ℤ) (acc : ℕ),
      (∀ k < zs.length, x.f + i + k < lim.space ∧ (μ (x.f + i + k) = 0 ∨ μ (x.f + i + k) = 1)) →
      (∀ z ∈ zs, 0 ≤ z) →
      ((acc + (zs.map fun z => (z.toNat + 1) ^ 2).sum + i + zs.length + 1 : ℕ) : ℤ) ≤ lim.word →
      Ends lim P d (ipPhiCmp i zs)
        ⟨frame (ipnT0 x fr ++ [p14, p15, p16, p17, p18, p19, p20, p21, p22, (acc : ℤ), 0, 0, 0]),
          μ⟩ (20 * zs.length)
        fun σ' => ∃ acc' : ℕ,
          σ' = ⟨frame (ipnT0 x fr ++
            [p14, p15, p16, p17, p18, p19, p20, p21, p22, (acc' : ℤ), 0, 0, 0]), μ⟩ ∧
          (acc' = 0 ↔ acc = 0 ∧ ∀ k (hk : k < zs.length), μ (x.f + i + k) = zs[k]) ∧
          acc' ≤ acc + (zs.map fun z => (z.toNat + 1) ^ 2).sum := by
  intro zs
  induction zs with
  | nil =>
    intro i p14 p15 p16 p17 p18 p19 p20 p21 p22 acc _ _ _
    exact Ends.skip ⟨acc, rfl, by simp, by simp⟩
  | cons z zs ih =>
    intro i p14 p15 p16 p17 p18 p19 p20 p21 p22 acc hμ hnn hW
    have hz0 : 0 ≤ z := hnn z (List.mem_cons_self ..)
    have hzs0 : ∀ w ∈ zs, 0 ≤ w := fun w hw => hnn w (List.mem_cons_of_mem _ hw)
    have hz_eq : (z.toNat : ℤ) = z := Int.toNat_of_nonneg hz0
    obtain ⟨haddr, hbin⟩ := hμ 0 (by simp)
    rw [add_zero] at haddr hbin
    set diff : ℤ := μ (x.f + i) - z
    have hdiff_abs : |diff| ≤ (z.toNat + 1 : ℕ) := by
      rw [abs_le]; push_cast [diff, hz_eq]; rcases hbin with h | h <;> omega
    have hsq_nn : 0 ≤ diff * diff := mul_self_nonneg diff
    have hsq_le : diff * diff ≤ ((z.toNat + 1) ^ 2 : ℕ) := by
      have h1 : |diff * diff| ≤ ((z.toNat + 1) ^ 2 : ℕ) := by
        rw [abs_mul, sq]
        exact_mod_cast mul_le_mul hdiff_abs hdiff_abs (abs_nonneg _) (Nat.cast_nonneg _)
      rwa [abs_of_nonneg hsq_nn] at h1
    set sqN : ℕ := (diff * diff).toNat
    have hsqN_cast : (sqN : ℤ) = diff * diff := Int.toNat_of_nonneg hsq_nn
    have hsqN_le : sqN ≤ (z.toNat + 1) ^ 2 := by exact_mod_cast (hsqN_cast ▸ hsq_le)
    have hacc1 : acc + sqN + (zs.map fun w => (w.toNat + 1) ^ 2).sum + (i + 1) + zs.length + 1 ≤
        acc + ((z :: zs).map fun w => (w.toNat + 1) ^ 2).sum + i + (z :: zs).length + 1 := by
      simp only [List.map_cons, List.sum_cons, List.length_cons]; omega
    have hle : ∀ n : ℕ, n ≤ acc + ((z :: zs).map fun w => (w.toNat + 1) ^ 2).sum + i +
        (z :: zs).length + 1 → (n : ℤ) ≤ lim.word := fun n hn => le_trans (Nat.cast_le.2 hn) hW
    have hzW : (z.toNat : ℤ) ≤ lim.word := by
      have : z.toNat ≤ (z.toNat + 1) ^ 2 :=
        (by omega : z.toNat ≤ z.toNat + 1).trans (Nat.le_self_pow (by omega) _)
      exact hle _ (by simp only [List.map_cons, List.sum_cons]; omega)
    have hiW : (i : ℤ) ≤ lim.word := hle _ (by omega)
    have hfiW : ((x.f + i : ℕ) : ℤ) ≤ lim.word := le_trans (Nat.cast_le.2 (by omega)) hsw
    have hdiffW : |diff| ≤ lim.word := by
      have : z.toNat + 1 ≤ (z.toNat + 1) ^ 2 := Nat.le_self_pow (by omega) _
      exact le_trans hdiff_abs (hle _ (by simp only [List.map_cons, List.sum_cons]; omega))
    have hsqW : diff * diff ≤ lim.word := le_trans hsq_le
      (hle _ (by simp only [List.map_cons, List.sum_cons]; omega))
    have haccW : ((acc + sqN : ℕ) : ℤ) ≤ lim.word :=
      hle _ (by simp only [List.map_cons, List.sum_cons]; omega)
    show Ends lim P d (.set 23 (v 23 +' ipSq (M (v 9 +' k i)) z.toNat) ;; ipPhiCmp (i + 1) zs)
      _ (20 * (zs.length + 1)) _
    refine Ends.setToThen ((acc + sqN : ℕ) : ℤ) ?_ ?_ (by simp [ipSq, Expr.cost]; omega)
    · rw [show (23 : ℕ) = 14 + 9 from rfl, ipn_T0_set]
      simp only [setLocal]
      refine Ends.mono (ih (i + 1) p14 p15 p16 p17 p18 p19 p20 p21 p22 (acc + sqN)
        (fun k hk => by
          have := hμ (k + 1) (by simp; omega)
          rwa [show x.f + (i + 1) + k = x.f + i + (k + 1) by omega])
        hzs0 (le_trans (Nat.cast_le.2 hacc1) hW)) (by simp [ipSq, Expr.cost]; omega) ?_
      rintro σ ⟨acc', rfl, hiff, hbd⟩
      refine ⟨acc', rfl, ?_, by simp only [List.map_cons, List.sum_cons]; omega⟩
      rw [hiff]
      constructor
      · rintro ⟨h0, hrest⟩
        have ha0 : acc = 0 := by omega
        have hsq0 : sqN = 0 := by omega
        have hdiff0 : diff = 0 := mul_self_eq_zero.1 (by omega)
        refine ⟨ha0, fun k hk => ?_⟩
        cases k with
        | zero => simp [diff] at hdiff0 ⊢; omega
        | succ k =>
          have := hrest k (by simp at hk; omega)
          simpa [show x.f + (i + 1) + k = x.f + i + (k + 1) by omega] using this
      · rintro ⟨rfl, hall⟩
        have h0 := hall 0 (by simp)
        rw [add_zero] at h0
        have hsq0 : sqN = 0 := by
          have : diff = 0 := by simp [diff, h0]
          have : diff * diff = 0 := by rw [this]; ring
          omega
        refine ⟨by omega, fun k hk => ?_⟩
        have := hall (k + 1) (by simp; omega)
        simpa [show x.f + (i + 1) + k = x.f + i + (k + 1) by omega] using this
    · have haddr_nat : ((x.f : ℤ) + (i : ℤ)).toNat = x.f + i := by omega
      have haddr_ok : Limits.Addr lim ((x.f : ℤ) + (i : ℤ)) := ⟨by omega, by omega⟩
      refine ⟨?_, ?_⟩
      · have hfi_abs : |(x.f : ℤ) + (i : ℤ)| ≤ lim.word := by
          rw [abs_of_nonneg (by omega)]; exact_mod_cast hfiW
        have hM_safe : (M (v 9 +' k i)).Safe lim
            ⟨frame (ipnT0 x fr ++ [p14, p15, p16, p17, p18, p19, p20, p21, p22, (acc : ℤ), 0, 0, 0]), μ⟩ := by
          simp only [Expr.Safe, Expr.val, frame, ipnT0, Op.eval,
            List.cons_append, List.getD_cons_zero, List.getD_cons_succ, true_and]
          exact ⟨⟨hiW, hfi_abs⟩, haddr_ok⟩
        have hsub_safe : ((M (v 9 +' k i)) -' k z.toNat).Safe lim
            ⟨frame (ipnT0 x fr ++ [p14, p15, p16, p17, p18, p19, p20, p21, p22, (acc : ℤ), 0, 0, 0]), μ⟩ := by
          refine ⟨hM_safe, hzW, ?_⟩
          simp only [Expr.val, frame, ipnT0, Op.eval, List.cons_append, List.getD_cons_zero,
            List.getD_cons_succ, haddr_nat, hz_eq]
          exact hdiffW
        refine ⟨trivial, ⟨hsub_safe, hsub_safe, ?_⟩, ?_⟩
        · simp only [Expr.val, frame, ipnT0, Op.eval, List.cons_append, List.getD_cons_zero,
            List.getD_cons_succ, haddr_nat, hz_eq]
          rw [abs_of_nonneg hsq_nn]; exact hsqW
        · simp only [ipSq, Expr.val, frame, ipnT0, Op.eval, List.cons_append, List.nil_append,
            List.getD_cons_zero, List.getD_cons_succ, haddr_nat, hz_eq]
          rw [show (μ (x.f + i) - z) * (μ (x.f + i) - z) = (sqN : ℤ) from hsqN_cast.symm,
            abs_of_nonneg (by omega)]
          push_cast at haccW; exact haccW
      · simp [ipSq, Expr.val, frame, ipnT0, Op.eval, haddr_nat, hz_eq, ← hsqN_cast, diff]

/-- One selection block `ipSelBlock N j e`. -/
theorem ipn_selBlock {lim : Limits} {P : Program} {d : ℕ} {μ : ℕ → ℤ} (x : IncProdInst) (fr : ℕ)
    (hpre : x.Pre μ fr) (hsp : fr ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word)
    (N j sel : ℕ) (e : IpEnt) (p14 p15 p16 p17 p18 p19 p20 p21 acc : ℤ)
    (hj : j < N) (hW : ((ipnDimDiffW x.d e.d + ipnPhiW e.Φ + N + 1 : ℕ) : ℤ) ≤ lim.word) :
    Ends lim P d (ipSelBlock N j e)
      ⟨frame (ipnT0 x fr ++ [p14, p15, p16, p17, p18, p19, p20, p21, (sel : ℤ), acc, 0, 0, 0]),
        μ⟩ (20 * e.Φ.length + 120)
      fun σ' => ∃ (sel' : ℕ) (acc' : ℤ),
        σ' = ⟨frame (ipnT0 x fr ++
          [p14, p15, p16, p17, p18, p19, p20, p21, (sel' : ℤ), acc', 0, 0, 0]), μ⟩ ∧
        ((sel = N ∧ e.d = x.d ∧ e.Φ = x.Φ ∧ sel' = j) ∨
          (sel' = sel ∧ (sel ≠ N ∨ ¬ (e.d = x.d ∧ e.Φ = x.Φ)))) := by
  have hle : ∀ n : ℕ, n ≤ ipnDimDiffW x.d e.d + ipnPhiW e.Φ + N + 1 → (n : ℤ) ≤ lim.word :=
    fun n hn => le_trans (Nat.cast_le.2 hn) hW
  unfold ipSelBlock
  by_cases hok : ipCmpOK e
  · rw [if_pos hok]
    refine Ends.ite (20 * e.Φ.length + 110)
      (by simp [Cond.Safe, Expr.Safe, frame, ipnT0, abs_le]; exact hle N (by omega))
      (fun hc => ?_) (fun hc => ?_) (by simp [Cond.cost, Expr.cost]; omega)
    · have hselN : sel = N := by
        simp [Cond.Holds, Expr.val, frame, ipnT0] at hc; exact_mod_cast hc
      obtain ⟨D, hDg, hD0, hDW⟩ := ipn_dimDiff_gives (μ := μ) x fr
        [p14, p15, p16, p17, p18, p19, p20, p21, (sel : ℤ), acc, 0, 0, 0] e.d
        (hle _ (by omega))
      have hcostD : (ipDimDiff e.d).cost ≤ 60 := by
        simp [ipDimDiff, ipSq, Expr.cost]
      refine Ends.setToThen (D : ℤ) ?_ hDg (by omega)
      rw [show (23 : ℕ) = 14 + 9 from rfl, ipn_T0_set]; simp only [setLocal]
      refine Ends.ite (20 * e.Φ.length + 40)
        (by simp [Cond.Safe, Expr.Safe, frame, ipnT0, abs_le]; exact hle 0 (by omega))
        (fun hcD => ?_) (fun hcD => ?_) (by simp [Cond.cost, Expr.cost]; omega)
      · have hDeq : x.d = e.d := hD0.1 (by
          simp [Cond.Holds, Expr.val, frame, ipnT0] at hcD; exact_mod_cast hcD)
        refine Ends.setToThen (0 : ℤ) ?_
          (by simp [Expr.Gives, Expr.Safe, Expr.val]; exact hle 0 (by omega))
          (by simp [Expr.cost])
        rw [ipn_T0_set]; simp only [setLocal]
        have hlenEq : x.Φ.length = e.Φ.length := by
          rw [hpre.lenΦ, IncProdInst.lenΦ, hDeq, hok.1]
        have hcmp := ipn_phiCmp (P := P) (d := d) (μ := μ) x fr hsw e.Φ 0
          p14 p15 p16 p17 p18 p19 p20 p21 (sel : ℤ) 0
          (fun k hk => by
            have hk' : k < x.Φ.length := hlenEq ▸ hk
            have hbΦ := hpre.belowΦ; have hbZ := hpre.belowZ
            have hΦlen := hpre.lenΦ
            refine ⟨by omega, ?_⟩
            rw [add_zero, hpre.segΦ k hk']
            exact hpre.binΦ _ (List.getElem_mem hk'))
          hok.2 (hle _ (by unfold ipnPhiW; omega))
        refine Ends.seq (20 * e.Φ.length) 20 (Ends.mono hcmp le_rfl ?_) (by simp [Expr.cost])
        rintro σ ⟨acc', rfl, hiff, -⟩
        refine Ends.ite 10
          (by simp [Cond.Safe, Expr.Safe]; exact hle 0 (by omega))
          (fun hcP => ?_) (fun hcP => ?_) (by simp [Cond.cost, Expr.cost])
        · have ha0 : acc' = 0 := by
            simp [Cond.Holds, Expr.val, frame, ipnT0] at hcP; exact_mod_cast hcP
          have hΦeq : x.Φ = e.Φ := by
            refine List.ext_getElem hlenEq fun k hk1 hk2 => ?_
            have h1 := (hiff.1 ha0).2 k hk2
            rw [add_zero, hpre.segΦ k hk1] at h1
            exact h1
          refine Ends.setTo (j : ℤ) ?_
            (by simp [Expr.Gives, Expr.Safe, Expr.val]; exact hle j (by omega))
            (by simp [Expr.cost])
          rw [show (22 : ℕ) = 14 + 8 from rfl, ipn_T0_set]; simp only [setLocal]
          exact ⟨j, (acc' : ℤ), rfl, Or.inl ⟨hselN, hDeq.symm, hΦeq.symm, rfl⟩⟩
        · have hne : acc' ≠ 0 := by
            intro h; apply hcP; simp [Cond.Holds, Expr.val, frame, ipnT0, h]
          refine Ends.skip ⟨sel, (acc' : ℤ), rfl, Or.inr ⟨rfl, Or.inr fun ⟨_, hΦeq⟩ => ?_⟩⟩
          apply hne; apply hiff.2
          refine ⟨rfl, fun k hk => ?_⟩
          have hk' : k < x.Φ.length := hlenEq ▸ hk
          rw [add_zero, hpre.segΦ k hk']
          simp [hΦeq]
      · have hne : x.d ≠ e.d := fun h => hcD (by
          have : D = 0 := hD0.2 h
          simp [Cond.Holds, Expr.val, frame, ipnT0, this])
        exact Ends.skip ⟨sel, (D : ℤ), rfl, Or.inr ⟨rfl, Or.inr fun h => hne h.1.symm⟩⟩
    · have hne : sel ≠ N := fun h => hc (by simp [Cond.Holds, Expr.val, frame, ipnT0, h])
      exact Ends.skip ⟨sel, acc, rfl, Or.inr ⟨rfl, Or.inl hne⟩⟩
  · rw [if_neg hok]
    refine Ends.skip ⟨sel, acc, rfl, Or.inr ⟨rfl, Or.inr fun ⟨hd, hΦ⟩ => hok ?_⟩⟩
    refine ⟨by rw [hΦ, hpre.lenΦ, IncProdInst.lenΦ, hd], fun z hz => ?_⟩
    rw [hΦ] at hz
    rcases hpre.binΦ z hz with rfl | rfl <;> omega

/-- Selection loop `ipSelBlocks N j es`. -/
theorem ipn_selBlocks {lim : Limits} {P : Program} {d : ℕ} {μ : ℕ → ℤ} (x : IncProdInst) (fr : ℕ)
    (hpre : x.Pre μ fr) (hsp : fr ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word) (N : ℕ) :
    ∀ (es : List IpEnt) (j sel : ℕ) (p14 p15 p16 p17 p18 p19 p20 p21 acc : ℤ),
      j + es.length ≤ N →
      (((es.map fun e => ipnDimDiffW x.d e.d + ipnPhiW e.Φ).sum + N + 1 : ℕ) : ℤ) ≤ lim.word →
      Ends lim P d (ipSelBlocks N j es)
        ⟨frame (ipnT0 x fr ++ [p14, p15, p16, p17, p18, p19, p20, p21, (sel : ℤ), acc, 0, 0, 0]),
          μ⟩ (ipnSelT es)
        fun σ' => ∃ (sel' : ℕ) (acc' : ℤ),
          σ' = ⟨frame (ipnT0 x fr ++
            [p14, p15, p16, p17, p18, p19, p20, p21, (sel' : ℤ), acc', 0, 0, 0]), μ⟩ ∧
          ((sel = N ∧ ∃ k, ∃ hk : k < es.length, sel' = j + k ∧ es[k].d = x.d ∧ es[k].Φ = x.Φ) ∨
            (sel' = sel ∧ (sel ≠ N ∨ ∀ e ∈ es, ¬ (e.d = x.d ∧ e.Φ = x.Φ)))) := by
  intro es
  induction es with
  | nil =>
    intro j sel p14 p15 p16 p17 p18 p19 p20 p21 acc _ _
    exact Ends.skip ⟨sel, acc, rfl, Or.inr ⟨rfl, Or.inr (by simp)⟩⟩
  | cons e es ih =>
    intro j sel p14 p15 p16 p17 p18 p19 p20 p21 acc hlen hW
    simp only [ipSelBlocks, ipnSelT, List.map_cons, List.sum_cons]
    have hW1 : ((ipnDimDiffW x.d e.d + ipnPhiW e.Φ + N + 1 : ℕ) : ℤ) ≤ lim.word :=
      le_trans (Nat.cast_le.2 (by simp only [List.map_cons, List.sum_cons]; omega)) hW
    have hW2 : (((es.map fun e' => ipnDimDiffW x.d e'.d + ipnPhiW e'.Φ).sum + N + 1 : ℕ) : ℤ) ≤
        lim.word :=
      le_trans (Nat.cast_le.2 (by simp only [List.map_cons, List.sum_cons]; omega)) hW
    refine Ends.seq (20 * e.Φ.length + 120) (ipnSelT es)
      (Ends.mono (ipn_selBlock x fr hpre hsp hsw N j sel e p14 p15 p16 p17 p18 p19 p20 p21 acc
        (by simp at hlen; omega) hW1) le_rfl ?_) le_rfl
    rintro σ ⟨sel1, acc1, rfl, h1⟩
    refine Ends.mono (ih (j + 1) sel1 p14 p15 p16 p17 p18 p19 p20 p21 acc1
      (by simp at hlen; omega) hW2) le_rfl ?_
    rintro σ' ⟨sel2, acc2, rfl, h2⟩
    refine ⟨sel2, acc2, rfl, ?_⟩
    rcases h1 with ⟨rfl, hd, hΦ, rfl⟩ | ⟨rfl, hne⟩
    · rcases h2 with ⟨hjN, -⟩ | ⟨rfl, -⟩
      · exfalso; simp at hlen; omega
      · exact Or.inl ⟨rfl, 0, by simp, by simp, hd, hΦ⟩
    · rcases h2 with ⟨rfl, k, hk, rfl, hd, hΦ⟩ | ⟨rfl, hne2⟩
      · exact Or.inl ⟨rfl, k + 1, by simp; omega, by omega, hd, hΦ⟩
      · refine Or.inr ⟨rfl, ?_⟩
        rcases hne with hne | hne
        · exact Or.inl hne
        · rcases hne2 with hne2 | hne2
          · exact Or.inl hne2
          · refine Or.inr fun e' he' => ?_
            rcases List.mem_cons.1 he' with rfl | he'
            · exact hne
            · exact hne2 e' he'

/-! ## Dispatch `ipDisp` -/

theorem ipn_disp {lim : Limits} {P : Program} {d : ℕ} {μ : ℕ → ℤ} {T : ℕ} {Q : State → Prop} :
    ∀ (es : List IpEnt) (j sel : ℕ) (l : List ℤ),
      sel ≤ es.length → frame l 22 = (sel : ℤ) → ((es.length : ℕ) : ℤ) ≤ lim.word →
      (∀ (h : sel < es.length) (z : ℤ),
        Ends lim P d (.call (17 + (j + sel)) [v 13] 26 ;; .call 15 (ipEntArgs es[sel]) 26)
          ⟨frame (setLocal l 22 z), μ⟩ T Q) →
      (sel = es.length → ∀ z : ℤ,
        Ends lim P d (.call 15 ipOffArgs 26) ⟨frame (setLocal l 22 z), μ⟩ T Q) →
      Ends lim P d (ipDisp j es) ⟨frame l, μ⟩ (T + 10 * es.length) Q := by
  intro es
  induction es with
  | nil =>
    intro j sel l hsel hl _ _ hoff
    have hs0 : sel = 0 := by simp at hsel; exact hsel
    have h := hoff hs0 (frame l 22)
    rw [pqt_frame_setLocal_self] at h
    exact Ends.mono h (by simp) fun _ hx => hx
  | cons e es ih =>
    intro j sel l hsel hl hlen hon hoff
    show Ends lim P d (.ite (v 22 =' k 0) (.call (17 + j) [v 13] 26 ;; .call 15 (ipEntArgs e) 26)
      (.set 22 (v 22 -' k 1) ;; ipDisp (j + 1) es)) ⟨frame l, μ⟩ (T + 10 * (es.length + 1)) Q
    have hselW : (sel : ℤ) ≤ lim.word := le_trans (Nat.cast_le.2 hsel) hlen
    have h1W : (1 : ℤ) ≤ lim.word :=
      le_trans (Nat.cast_le.2 (by simp : 1 ≤ (e :: es).length)) hlen
    refine Ends.iteLast (fun hc => ?_) (fun hc => ?_)
      (by simp [Cond.Safe, Expr.Safe, Expr.val, hl, abs_le]; omega)
      (by simp [Cond.cost, Expr.cost]; omega)
    · have hs0 : sel = 0 := by
        simp only [Cond.Holds, Expr.val, hl] at hc; exact_mod_cast hc
      subst hs0
      have h := hon (by simp) (frame l 22)
      rw [pqt_frame_setLocal_self] at h
      exact Ends.mono (by simpa [Nat.add_zero] using h) (by simp [Cond.cost, Expr.cost]; omega)
        fun _ hx => hx
    · have hs0 : sel ≠ 0 := fun h => hc (by simp only [Cond.Holds, Expr.val, hl, h])
      refine Ends.setToThen ((sel - 1 : ℕ) : ℤ) ?_
        (by
          have hsub : ((sel - 1 : ℕ) : ℤ) = (sel : ℤ) - 1 := Nat.cast_sub (by omega)
          refine ⟨?_, ?_⟩
          · simp only [Expr.Safe, Expr.val, hl, Op.eval, Nat.cast_one, true_and]
            exact ⟨h1W, by rw [← hsub, abs_of_nonneg (Nat.cast_nonneg _)]; omega⟩
          · simp only [Expr.val, hl, Op.eval, Nat.cast_one, hsub])
        (by simp [Cond.cost, Expr.cost]; omega)
      refine Ends.mono (ih (j + 1) (sel - 1) (setLocal l 22 ((sel - 1 : ℕ) : ℤ))
        (by simp at hsel; omega) (by rw [frame_setLocal]; simp)
        (le_trans (Nat.cast_le.2 (by simp : es.length ≤ (e :: es).length)) hlen)
        (fun hlt z => by
          rw [pqt_frame_setLocal_twice, show j + 1 + (sel - 1) = j + sel by omega]
          have hlt' : sel < (e :: es).length := by simp; omega
          have heq : (e :: es)[sel]'hlt' = es[sel - 1]'hlt := by
            cases sel with
            | zero => omega
            | succ k => rfl
          simpa [heq] using hon hlt' z)
        (fun heq z => by
          rw [pqt_frame_setLocal_twice]
          exact hoff (by simp; omega) z))
        (by simp [Cond.cost, Expr.cost]; omega) fun _ hx => hx

/-! ## Effective instance and entry call helpers -/

theorem ipn_pos_of_prod_ne_zero {d : ShareDims}
    (h : d.BC * d.AB * d.AC * d.ACU * d.ABU * d.CU ≠ 0) : IpnPos d := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · by_contra hc; have h0 : d.BC = 0 := by omega
    exact h (by simp [h0])
  · by_contra hc; have h0 : d.AB = 0 := by omega
    exact h (by simp [h0])
  · by_contra hc; have h0 : d.AC = 0 := by omega
    exact h (by simp [h0])
  · by_contra hc; have h0 : d.ACU = 0 := by omega
    exact h (by simp [h0])
  · by_contra hc; have h0 : d.ABU = 0 := by omega
    exact h (by simp [h0])
  · by_contra hc; have h0 : d.CU = 0 := by omega
    exact h (by simp [h0])

theorem ipn_ones_iff {d : ShareDims} (hpos : IpnPos d) :
    d.BC * d.AB * d.AC * d.ACU * d.ABU * d.CU = 1 ↔ d = ipnOnes := by
  obtain ⟨p1, p2, p3, p4, p5, p6⟩ := hpos
  constructor
  · intro h
    have h1 : d.BC = 1 := by
      by_contra hc; have : 2 ≤ d.BC := by omega
      have : 2 ≤ d.BC * d.AB * d.AC * d.ACU * d.ABU * d.CU := by
        calc 2 ≤ d.BC := this
          _ = d.BC * 1 * 1 * 1 * 1 * 1 := by ring
          _ ≤ d.BC * d.AB * d.AC * d.ACU * d.ABU * d.CU := by gcongr
      omega
    have h2 : d.AB = 1 := by
      by_contra hc; have : 2 ≤ d.AB := by omega
      have : 2 ≤ d.BC * d.AB * d.AC * d.ACU * d.ABU * d.CU := by
        calc 2 ≤ 1 * d.AB * 1 * 1 * 1 * 1 := by omega
          _ ≤ d.BC * d.AB * d.AC * d.ACU * d.ABU * d.CU := by gcongr
      omega
    have h3 : d.AC = 1 := by
      by_contra hc; have : 2 ≤ d.AC := by omega
      have : 2 ≤ d.BC * d.AB * d.AC * d.ACU * d.ABU * d.CU := by
        calc 2 ≤ 1 * 1 * d.AC * 1 * 1 * 1 := by omega
          _ ≤ d.BC * d.AB * d.AC * d.ACU * d.ABU * d.CU := by gcongr
      omega
    have h4 : d.ACU = 1 := by
      by_contra hc; have : 2 ≤ d.ACU := by omega
      have : 2 ≤ d.BC * d.AB * d.AC * d.ACU * d.ABU * d.CU := by
        calc 2 ≤ 1 * 1 * 1 * d.ACU * 1 * 1 := by omega
          _ ≤ d.BC * d.AB * d.AC * d.ACU * d.ABU * d.CU := by gcongr
      omega
    have h5 : d.ABU = 1 := by
      by_contra hc; have : 2 ≤ d.ABU := by omega
      have : 2 ≤ d.BC * d.AB * d.AC * d.ACU * d.ABU * d.CU := by
        calc 2 ≤ 1 * 1 * 1 * 1 * d.ABU * 1 := by omega
          _ ≤ d.BC * d.AB * d.AC * d.ACU * d.ABU * d.CU := by gcongr
      omega
    have h6 : d.CU = 1 := by
      by_contra hc; have : 2 ≤ d.CU := by omega
      have : 2 ≤ d.BC * d.AB * d.AC * d.ACU * d.ABU * d.CU := by
        calc 2 ≤ 1 * 1 * 1 * 1 * 1 * d.CU := by omega
          _ ≤ d.BC * d.AB * d.AC * d.ACU * d.ABU * d.CU := by gcongr
      omega
    cases d; simp_all [ipnOnes]
  · intro h; subst h; rfl

theorem ipn_teff_eq {d : ShareDims} {t : ℕ} (hpos : IpnPos d) (ht : 1 ≤ t) :
    ipTeff d t = if d.BC * d.AB * d.AC * d.ACU * d.ABU * d.CU = 1 then 1 else t := by
  unfold ipTeff
  by_cases h1 : d.BC * d.AB * d.AC * d.ACU * d.ABU * d.CU = 1
  · have hd := (ipn_ones_iff hpos).1 h1
    rw [if_pos h1, if_pos (by rw [hd]; simp [ipnOnes]), Nat.min_eq_right ht]
  · have hd : d ≠ ipnOnes := fun h => h1 ((ipn_ones_iff hpos).2 h)
    rw [if_neg h1, if_neg]
    intro ⟨a, b, c, e, f, g⟩
    apply hd; cases d; simp_all [ipnOnes]

theorem ipn_eff_inst {x : IncProdInst} {μ : ℕ → ℤ} {fr fr' : ℕ}
    (hpre : x.Pre μ fr) (hfr : fr ≤ fr') (hpos : IpnPos x.d) (ht : 1 ≤ x.t) :
    let x' : IncProdInst := { x with t := ipTeff x.d x.t }
    incProdList x = incProdList x' ∧ x.lenZ = x'.lenZ ∧ IpnPre x' μ fr' := by
  intro x'
  by_cases h1 : x.d = ipnOnes
  · have ht' : ipTeff x.d x.t = 1 := by
      rw [ipn_teff_eq hpos ht, if_pos ((ipn_ones_iff hpos).2 h1)]
    have hx' : x' = { x with t := 1 } := by simp [x', ht']
    have hΦ0 : x.Φ.getD 0 0 = 0 ∨ x.Φ.getD 0 0 = 1 := by
      have hlen : 0 < x.Φ.length := by rw [hpre.lenΦ, IncProdInst.lenΦ, h1]; simp [ipnOnes]
      rw [List.getD_eq_getElem _ _ hlen]
      exact hpre.binΦ _ (List.getElem_mem hlen)
    obtain ⟨hlist, hlZ⟩ := ipn_list_t1 x h1 ht hΦ0
    have hlX : x'.lenX = x.lenX := by
      simp [hx', IncProdInst.lenX, IncProdInst.nAB, IncProdInst.nAC, IncProdInst.nACU,
        IncProdInst.nABU, h1, ipnOnes]
    have hlY : x'.lenY = x.lenY := by
      simp [hx', IncProdInst.lenY, IncProdInst.nBC, IncProdInst.nAB, IncProdInst.nABU, h1, ipnOnes]
    rw [hx']
    refine ⟨hlist, hlZ, ⟨hpre.L_pos, hpre.lenΦ, ?_, ?_, hpre.segΦ, hpre.segX, hpre.segY,
      hpre.bdX, hpre.bdY, ?_, ?_, ?_, ?_⟩⟩
    · show x.X.length = ({ x with t := 1 } : IncProdInst).lenX
      rw [← hx', hlX]; exact hpre.lenX
    · show x.Y.length = ({ x with t := 1 } : IncProdInst).lenY
      rw [← hx', hlY]; exact hpre.lenY
    · show x.f + ({ x with t := 1 } : IncProdInst).lenΦ ≤ fr'
      have := hpre.belowΦ; have := hpre.belowZ
      show x.f + x.lenΦ ≤ fr'; omega
    · show x.a + ({ x with t := 1 } : IncProdInst).lenX ≤ x.c
      rw [← hx', hlX]; exact hpre.belowX
    · show x.b + ({ x with t := 1 } : IncProdInst).lenY ≤ x.c
      rw [← hx', hlY]; exact hpre.belowY
    · show x.c + ({ x with t := 1 } : IncProdInst).lenZ ≤ fr'
      rw [← hlZ]; exact le_trans hpre.belowZ hfr
  · have ht' : ipTeff x.d x.t = x.t := by
      rw [ipn_teff_eq hpos ht, if_neg (fun h => h1 ((ipn_ones_iff hpos).1 h))]
    have hx' : x' = x := by simp [x', ht']
    rw [hx']
    exact ⟨rfl, rfl, hpre.ipn hfr⟩

/-! ## On-menu and off-menu call lemmas -/

theorem ipn_entWords_len (e : IpEnt) :
    (ipEntWords e).length = e.F.U.M.length + e.F.V.M.length + e.F.W.M.length := by
  simp [ipEntWords, add_assoc]

theorem ipn_ent_call {lim : Limits} {R : Program} {d : ℕ} {μ : ℕ → ℤ} (pl : IpPlan)
    (x : IncProdInst) (fr : ℕ) (hpre : x.Pre μ fr) (hpos : IpnPos x.d) (ht : 1 ≤ x.t)
    (j : ℕ) (hj : j < pl.ents.length) (hok : pl.ents[j].Ok) (hnorm : IpnEntNorm pl.ents[j])
    (hdEq : pl.ents[j].d = x.d) (hΦEq : pl.ents[j].Φ = x.Φ)
    (p14 acc z22 : ℤ)
    (hW : ((ipnEntW pl.ents[j] pl.conv (ipTeff x.d x.t) x fr : ℕ) : ℤ) ≤ lim.word)
    (hsw : (lim.space : ℤ) ≤ lim.word)
    (hsp : (ipnAEnt pl.ents[j] (ipTeff x.d x.t) x fr).feT pl.conv +
      (ipnAEnt pl.ents[j] (ipTeff x.d x.t) x fr).C4 pl.conv pl.ents[j].F
        (fun i => x.Φ.getD i 0) ≤ lim.space)
    (hd : d + 4 ≤ lim.depth) :
    Ends lim (ipProg pl ++ R) d
      (.call (17 + j) [v 13] 26 ;; .call 15 (ipEntArgs pl.ents[j]) 26)
      ⟨frame (ipnT0 x fr ++ [p14, (x.d.BC : ℤ), x.d.AB, x.d.AC, x.d.ACU, x.d.ABU, x.d.CU,
        (ipTeff x.d x.t : ℤ), z22, acc, 0, 0, 0]), μ⟩
      (ipnEntT pl.ents[j] pl.conv (ipTeff x.d x.t) x fr) (IpnTopQ x μ fr) := by
  set e := pl.ents[j] with he_def
  set t' := ipTeff x.d x.t with ht'_def
  set A := ipnAEnt e t' x fr with hA_def
  set x' : IncProdInst := { x with t := t' } with hx'_def
  obtain ⟨hs, hFOk, hFs_pos, hUR, hUX, hVX, hWR, hFT⟩ := hok
  obtain ⟨hUL, hVL, hWL⟩ := hnorm
  have hP := ipnProcs_prog pl R
  have hInst := ipnProg_inst pl R hj
  have hle : ∀ n : ℕ, n ≤ ipnEntW e pl.conv t' x fr → (n : ℤ) ≤ lim.word :=
    fun n hn => le_trans (Nat.cast_le.2 hn) hW
  have hWe : ipnEntW e pl.conv t' x fr =
      A.Wc pl.conv e.F (fun i => x.Φ.getD i 0) +
      ipnMB e.F.U + ipnMB e.F.V + ipnMB e.F.W + (ipEntWords e).length +
      e.s + e.F.U.R + e.F.U.X + e.F.V.X + e.F.W.R + e.F.s.toNat + e.size + 4 := rfl
  have hfrfe : A.fr ≤ A.feT pl.conv := by
    simp only [IpCA.feT, IpCA.res, IpCA.pb, IpCA.pa, IpCA.colT, IpCA.TZ, IpCA.TY, IpCA.TX,
      IpCA.PW, IpCA.AW, IpCA.AV, IpCA.AU, IpCA.GW, IpCA.GV, IpCA.GU, IpCA.dO, IpCA.dR, IpCA.dL]
    omega
  have hRoom : fr + 2 + (ipEntWords e).length ≤ lim.space := by
    show A.fr ≤ lim.space; omega
  have hWords : ∀ z ∈ ipEntWords e, |z| ≤ lim.word := by
    intro z hz
    simp only [ipEntWords, List.mem_append] at hz
    rcases hz with (h | h) | h
    · exact (ipnMB_mem _ h).trans (hle _ (by omega))
    · exact (ipnMB_mem _ h).trans (hle _ (by omega))
    · exact (ipnMB_mem _ h).trans (hle _ (by omega))
  have hIT := selectorArenaInstallCoefficientsTime_le (ipEntWords e)
  have hTe : ipnEntT e pl.conv t' x fr =
      9 * (ipEntWords e).length + A.Tc pl.conv e.F (fun i => x.Φ.getD i 0) + 120 := rfl
  rw [hTe]
  refine Ends.callToThen (selectorArenaInstallCoefficients_meets (d := d + 1) (ipEntWords e)
    hInst hRoom hsw hWords) ?_ (by simp [frame, ipnT0]) (by omega) (by simp [Expr.cost]; omega)
  rintro r0 μ1 ⟨hseg1, hso1⟩
  obtain ⟨hlist, hlZ, hpre'⟩ := ipn_eff_inst hpre (fr' := A.fr) (by show fr ≤ fr + 2 + (ipEntWords e).length; omega) hpos ht
  have hpre1 : IpnPre x' μ1 A.fr := by
    have hkeep : ∀ z < fr, μ1 z = μ z := fun z hz => hso1 z (Or.inl (by omega))
    refine ⟨hpre'.L_pos, hpre'.lenΦ, hpre'.lenX, hpre'.lenY, ?_, ?_, ?_,
      hpre'.bdX, hpre'.bdY, hpre'.belowΦ, hpre'.belowX, hpre'.belowY, hpre'.belowZ⟩
    · intro i hi
      have hlenΦ : x'.Φ.length = x.lenΦ := hpre.lenΦ
      have hbΦ := hpre.belowΦ; have hbZ := hpre.belowZ
      rw [hkeep _ (by show x'.f + i < fr; change x.f + i < fr; omega)]
      exact hpre'.segΦ i hi
    · intro i hi
      have hlenX : x'.lenX = x'.X.length := hpre'.lenX.symm
      have hbX := hpre'.belowX; have hbZ := hpre.belowZ
      rw [hkeep _ (by show x'.a + i < fr; change x.a + i < fr; change x.a + x'.lenX ≤ x.c at hbX; omega)]
      exact hpre'.segX i hi
    · intro i hi
      have hlenY : x'.lenY = x'.Y.length := hpre'.lenY.symm
      have hbY := hpre'.belowY; have hbZ := hpre.belowZ
      rw [hkeep _ (by show x'.b + i < fr; change x.b + i < fr; change x.b + x'.lenY ≤ x.c at hbY; omega)]
      exact hpre'.segY i hi
  have hFHyp : IpFHyp A.d x'.Φ e.F A.nq A.s := fun _ =>
    ⟨hFOk, by change e.F.U.X = ipXs x.d ^ e.s; rw [hUX, hdEq],
      by change e.F.V.X = ipYs x.d ^ e.s; rw [hVX, hdEq],
      by change e.F.W.R = ipZs x.d ^ e.s; rw [hWR, hdEq],
      by change e.F.T = ipPowT x.d x.Φ e.s; rw [hFT, hdEq, hΦEq]⟩
  have hFFacts : IpnFFacts A e.F μ1 := by
    intro _
    have hEL := ipn_entWords_len e
    have hsegU : Seg μ1 (fr + 2) e.F.U.M := fun i hi => by
      have := hseg1 i (by simp [ipEntWords]; omega)
      simpa [ipEntWords, List.append_assoc, List.getElem_append_left hi] using this
    have hsegV : Seg μ1 (fr + 2 + e.F.U.M.length) e.F.V.M := fun i hi => by
      have h1 := hseg1 (e.F.U.M.length + i) (by simp [ipEntWords]; omega)
      rw [add_assoc]
      refine h1.trans ?_
      have h2 : (e.F.U.M ++ (e.F.V.M ++ e.F.W.M))[e.F.U.M.length + i]'(by simp; omega) = e.F.V.M[i] := by
        rw [List.getElem_append_right (by omega)]
        simp [List.getElem_append_left hi]
      simpa [ipEntWords, List.append_assoc] using h2
    have hsegW : Seg μ1 (fr + 2 + e.F.U.M.length + e.F.V.M.length) e.F.W.M := fun i hi => by
      have h1 := hseg1 (e.F.U.M.length + e.F.V.M.length + i) (by simp [ipEntWords]; omega)
      have hidx : fr + 2 + e.F.U.M.length + e.F.V.M.length + i =
          fr + 2 + (e.F.U.M.length + e.F.V.M.length + i) := by omega
      rw [hidx]
      refine h1.trans ?_
      have h2 : ((e.F.U.M ++ e.F.V.M) ++ e.F.W.M)[e.F.U.M.length + e.F.V.M.length + i]'(by simp; omega) =
          e.F.W.M[i] := by
        rw [List.getElem_append_right (by simp)]
        simp
      simpa [ipEntWords] using h2
    refine ⟨rfl, rfl, rfl, rfl, (Int.toNat_of_nonneg (by omega)).symm,
      le_max_left _ _, by rw [hUX]; exact (le_max_left _ _).trans (le_max_right _ _),
      by rw [hVX]; exact ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _),
      by rw [hWR]; exact ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _),
      hUL, hVL, hWL, hsegU, hsegV, hsegW,
      by show fr + 2 + e.F.U.M.length ≤ fr + 2 + (ipEntWords e).length; omega,
      by show fr + 2 + e.F.U.M.length + e.F.V.M.length ≤ fr + 2 + (ipEntWords e).length; omega,
      by show fr + 2 + e.F.U.M.length + e.F.V.M.length + e.F.W.M.length ≤ fr + 2 + (ipEntWords e).length; omega⟩
  have hscF : 1 ≤ A.scF := by show 1 ≤ e.F.s.toNat; omega
  have hszF : 1 ≤ A.szF := le_trans hUR (le_max_left _ _)
  have hEL := ipn_entWords_len e
  have hcore := ipn_core_meets (d := d + 1) A pl.conv e.F x' hP hpos hs hUR hscF hszF
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hpre1 hFHyp hFFacts
    ⟨by show fr + 2 ≤ fr + 2 + (ipEntWords e).length; omega,
     by show fr + 2 + e.F.U.M.length ≤ fr + 2 + (ipEntWords e).length; omega,
     by show fr + 2 + e.F.U.M.length + e.F.V.M.length ≤ fr + 2 + (ipEntWords e).length; omega⟩
    (by change ((A.Wc pl.conv e.F (fun i => x.Φ.getD i 0) : ℕ) : ℤ) ≤ lim.word; exact hle _ (by omega))
    hsw hsp (by omega)
  have hspw : ∀ n : ℕ, n ≤ lim.space → (n : ℤ) ≤ lim.word :=
    fun n hn => le_trans (Nat.cast_le.2 hn) hsw
  have hTc_eq : A.Tc pl.conv e.F (fun i => x'.Φ.getD i 0) =
      A.Tc pl.conv e.F (fun i => x.Φ.getD i 0) := rfl
  refine Ends.callTo hcore (fun r μ' ⟨hseg', hkb'⟩ => ⟨_, μ', rfl, ?_, ?_⟩) ?_ (by omega)
    (by
      rw [hTc_eq]
      simp only [ipEntArgs, List.map, Expr.cost, List.sum_cons, List.sum_nil]; omega)
  · rw [hlist]; exact hseg'
  · intro z hz
    rw [hkb' z ⟨by show z < fr + 2 + (ipEntWords e).length; omega, by rw [← hlZ]; exact hz.2⟩,
      hso1 z (Or.inl (by omega))]
  · rw [show (26 : ℕ) = 14 + 12 from rfl, ipn_T0_set]; simp only [setLocal]
    refine ⟨?_, ?_⟩
    · simp only [ipEntArgs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, Expr.Safe, Expr.val, frame, ipnT0, Op.eval, List.cons_append,
        List.getD_cons_zero, List.getD_cons_succ, true_and]
      have hfr_add : ∀ k : ℕ, k ≤ 2 + (ipEntWords e).length →
          ((k : ℤ) ≤ lim.word ∧ |(fr : ℤ) + (k : ℤ)| ≤ lim.word) := fun k hk =>
        ⟨hle k (by omega), by rw [abs_of_nonneg (by omega)]; exact_mod_cast hspw (fr + k) (by omega)⟩
      exact ⟨hle _ (by omega), hle _ (by omega), hle _ (by omega), hle _ (by omega),
        hle _ (by omega), hle _ (by omega), hle _ (by omega),
        hfr_add 2 (by omega), hfr_add (2 + e.F.U.M.length) (by omega),
        hfr_add (2 + e.F.U.M.length + e.F.V.M.length) (by omega),
        hfr_add (2 + (ipEntWords e).length) (by omega)⟩
    · simp [ipEntArgs, IpCA.L0, A, ipnAEnt, Expr.val, frame, ipnT0, Op.eval, add_assoc]

theorem ipn_off_call {lim : Limits} {P : Program} {d : ℕ} {μ : ℕ → ℤ} (c : PpConv)
    (x : IncProdInst) (fr : ℕ) (hpre : x.Pre μ fr) (hpos : IpnPos x.d) (ht : 1 ≤ x.t)
    (hP : IpnProcs P c) (p14 acc z22 : ℤ)
    (hW : (((ipnAOff x.d (ipTeff x.d x.t) x fr).Wc c ipnF0 (fun i => x.Φ.getD i 0) : ℕ) : ℤ) ≤
      lim.word)
    (hsw : (lim.space : ℤ) ≤ lim.word)
    (hsp : (ipnAOff x.d (ipTeff x.d x.t) x fr).feT c +
      (ipnAOff x.d (ipTeff x.d x.t) x fr).C4 c ipnF0 (fun i => x.Φ.getD i 0) ≤ lim.space)
    (hd : d + 4 ≤ lim.depth) :
    Ends lim P d (.call 15 ipOffArgs 26)
      ⟨frame (ipnT0 x fr ++ [p14, (x.d.BC : ℤ), x.d.AB, x.d.AC, x.d.ACU, x.d.ABU, x.d.CU,
        (ipTeff x.d x.t : ℤ), z22, acc, 0, 0, 0]), μ⟩
      (ipnOffT c (ipTeff x.d x.t) x fr) (IpnTopQ x μ fr) := by
  set t' := ipTeff x.d x.t with ht'_def
  set A := ipnAOff x.d t' x fr with hA_def
  set x' : IncProdInst := { x with t := t' } with hx'_def
  obtain ⟨hlist, hlZ, hpre'⟩ := ipn_eff_inst hpre le_rfl hpos ht
  have hnq0 : A.nq = 0 := Nat.div_eq_of_lt (by simp [A, ipnAOff])
  have hcore := ipn_core_meets (d := d + 1) A c ipnF0 x' hP hpos (by simp [A, ipnAOff]) le_rfl
    le_rfl le_rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hpre'
    (fun h => absurd h (by omega)) (fun h => absurd h (by omega))
    ⟨le_rfl, le_rfl, le_rfl⟩ hW hsw hsp (by omega)
  have hle : ∀ n : ℕ, n ≤ A.Wc c ipnF0 (fun i => x.Φ.getD i 0) → (n : ℤ) ≤ lim.word :=
    fun n hn => le_trans (Nat.cast_le.2 hn) hW
  have ht1W : ((t' + 1 : ℕ) : ℤ) ≤ lim.word := by
    have : t' + 1 ≤ A.W1 c := by unfold IpCA.W1; simp [A, ipnAOff]; omega
    exact hle _ (by unfold IpCA.Wc; omega)
  have h1W : (1 : ℤ) ≤ lim.word := hle 1 (by unfold IpCA.Wc; omega)
  have hTe : ipnOffT c t' x fr = A.Tc c ipnF0 (fun i => x.Φ.getD i 0) + 120 := rfl
  rw [hTe]
  have hTc_eq : A.Tc c ipnF0 (fun i => x'.Φ.getD i 0) =
      A.Tc c ipnF0 (fun i => x.Φ.getD i 0) := rfl
  refine Ends.callTo hcore (fun r μ' ⟨hseg, hkb⟩ => ⟨_, μ', rfl, ?_, ?_⟩) ?_ (by omega)
    (by
      rw [hTc_eq]
      simp only [ipOffArgs, List.map, Expr.cost, List.sum_cons, List.sum_nil]; omega)
  · rw [hlist]; exact hseg
  · rw [hlZ]; exact hkb
  · refine ⟨?_, ?_⟩
    · simp only [ipOffArgs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, Expr.Safe, Expr.val, frame, ipnT0, Op.eval, List.cons_append, List.nil_append,
        List.getD_cons_zero, List.getD_cons_succ, true_and, and_true]
      exact ⟨⟨h1W, by rw [abs_of_nonneg (by omega)]; push_cast at ht1W; omega⟩,
        h1W, h1W, h1W, h1W, h1W, h1W⟩
    · simp [ipOffArgs, IpCA.L0, A, ipnAOff, Expr.val, frame, ipnT0, Op.eval]

/-! ## The normal branch `ipNormBranch` -/

set_option maxHeartbeats 4000000 in
theorem ipn_normBranch {lim : Limits} {R : Program} {d : ℕ} {μ : ℕ → ℤ} (pl : IpPlan)
    (x : IncProdInst) (fr T : ℕ) (hpre : x.Pre μ fr) (ht : 1 ≤ x.t)
    (hpos_prod : x.d.BC * x.d.AB * x.d.AC * x.d.ACU * x.d.ABU * x.d.CU ≠ 0)
    (hval : pl.Valid) (hnorm : ∀ e ∈ pl.ents, IpnEntNorm e)
    (hWsel : ((ipnSelW pl.ents x : ℕ) : ℤ) ≤ lim.word)
    (hWent : ∀ e ∈ pl.ents, ((ipnEntW e pl.conv (ipTeff x.d x.t) x fr : ℕ) : ℤ) ≤ lim.word)
    (hWoff : (((ipnAOff x.d (ipTeff x.d x.t) x fr).Wc pl.conv ipnF0
      (fun i => x.Φ.getD i 0) : ℕ) : ℤ) ≤ lim.word)
    (hsw : (lim.space : ℤ) ≤ lim.word)
    (hsp_fr : fr ≤ lim.space)
    (hsp_ent : ∀ e ∈ pl.ents,
      (ipnAEnt e (ipTeff x.d x.t) x fr).feT pl.conv +
      (ipnAEnt e (ipTeff x.d x.t) x fr).C4 pl.conv e.F (fun i => x.Φ.getD i 0) ≤ lim.space)
    (hsp_off : (ipnAOff x.d (ipTeff x.d x.t) x fr).feT pl.conv +
      (ipnAOff x.d (ipTeff x.d x.t) x fr).C4 pl.conv ipnF0 (fun i => x.Φ.getD i 0) ≤ lim.space)
    (hd : d + 4 ≤ lim.depth)
    (hTent : ∀ j (hj : j < pl.ents.length), pl.ents[j].d = x.d → pl.ents[j].Φ = x.Φ →
      ipnSelT pl.ents + 10 * pl.ents.length + 100 +
        ipnEntT pl.ents[j] pl.conv (ipTeff x.d x.t) x fr ≤ T)
    (hToff : (∀ e ∈ pl.ents, ¬ (e.d = x.d ∧ e.Φ = x.Φ)) →
      ipnSelT pl.ents + 10 * pl.ents.length + 100 +
        ipnOffT pl.conv (ipTeff x.d x.t) x fr ≤ T) :
    Ends lim (ipProg pl ++ R) d (ipNormBranch pl.ents)
      ⟨frame (ipnT0 x fr ++ [((x.d.BC * x.d.AB * x.d.AC * x.d.ACU * x.d.ABU * x.d.CU : ℕ) : ℤ),
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]), μ⟩ T (IpnTopQ x μ fr) := by
  have hpos := ipn_pos_of_prod_ne_zero hpos_prod
  have hP := ipnProcs_prog pl R
  set p14 : ℕ := x.d.BC * x.d.AB * x.d.AC * x.d.ACU * x.d.ABU * x.d.CU with hp14
  set t' : ℕ := ipTeff x.d x.t with ht'_def
  have hle_sel : ∀ n : ℕ, n ≤ ipnSelW pl.ents x → (n : ℤ) ≤ lim.word :=
    fun n hn => le_trans (Nat.cast_le.2 hn) hWsel
  have h1W : (1 : ℤ) ≤ lim.word := hle_sel 1 (by unfold ipnSelW; omega)
  have hNW : ((pl.ents.length : ℕ) : ℤ) ≤ lim.word := hle_sel _ (by unfold ipnSelW; omega)
  have hSelT_le : ipnSelT pl.ents + 10 * pl.ents.length + 100 ≤ T := by
    by_cases h : ∃ e ∈ pl.ents, e.d = x.d ∧ e.Φ = x.Φ
    · obtain ⟨e, he, hd', hΦ'⟩ := h
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he
      exact le_trans (Nat.le_add_right _ _) (hTent j hj hd' hΦ')
    · push_neg at h
      exact le_trans (Nat.le_add_right _ _) (hToff fun e he ⟨hd', hΦ'⟩ => h e he hd' hΦ')
  unfold ipNormBranch
  -- sets 15..21
  refine Ends.setToThen (x.d.BC : ℤ) ?_ (by simp [Expr.Gives, Expr.Safe, Expr.val, frame, ipnT0])
    (by simp [Expr.cost]; omega)
  rw [show (15 : ℕ) = 14 + 1 from rfl, ipn_T0_set]; simp only [setLocal]
  refine Ends.setToThen (x.d.AB : ℤ) ?_ (by simp [Expr.Gives, Expr.Safe, Expr.val, frame, ipnT0])
    (by simp [Expr.cost]; omega)
  rw [show (16 : ℕ) = 14 + 2 from rfl, ipn_T0_set]; simp only [setLocal]
  refine Ends.setToThen (x.d.AC : ℤ) ?_ (by simp [Expr.Gives, Expr.Safe, Expr.val, frame, ipnT0])
    (by simp [Expr.cost]; omega)
  rw [show (17 : ℕ) = 14 + 3 from rfl, ipn_T0_set]; simp only [setLocal]
  refine Ends.setToThen (x.d.ACU : ℤ) ?_ (by simp [Expr.Gives, Expr.Safe, Expr.val, frame, ipnT0])
    (by simp [Expr.cost]; omega)
  rw [show (18 : ℕ) = 14 + 4 from rfl, ipn_T0_set]; simp only [setLocal]
  refine Ends.setToThen (x.d.ABU : ℤ) ?_ (by simp [Expr.Gives, Expr.Safe, Expr.val, frame, ipnT0])
    (by simp [Expr.cost]; omega)
  rw [show (19 : ℕ) = 14 + 5 from rfl, ipn_T0_set]; simp only [setLocal]
  refine Ends.setToThen (x.d.CU : ℤ) ?_ (by simp [Expr.Gives, Expr.Safe, Expr.val, frame, ipnT0])
    (by simp [Expr.cost]; omega)
  rw [show (20 : ℕ) = 14 + 6 from rfl, ipn_T0_set]; simp only [setLocal]
  refine Ends.setToThen (x.t : ℤ) ?_ (by simp [Expr.Gives, Expr.Safe, Expr.val, frame, ipnT0])
    (by simp [Expr.cost]; omega)
  rw [show (21 : ℕ) = 14 + 7 from rfl, ipn_T0_set]; simp only [setLocal]
  -- after ite (v 14 =' k 1), local 21 holds t'
  have after_t' : ∀ T' : ℕ, ipnSelT pl.ents + 10 * pl.ents.length + 50 ≤ T' →
      (∀ j (hj : j < pl.ents.length), pl.ents[j].d = x.d → pl.ents[j].Φ = x.Φ →
        ipnSelT pl.ents + 10 * pl.ents.length + 50 +
          ipnEntT pl.ents[j] pl.conv t' x fr ≤ T') →
      ((∀ e ∈ pl.ents, ¬ (e.d = x.d ∧ e.Φ = x.Φ)) →
        ipnSelT pl.ents + 10 * pl.ents.length + 50 + ipnOffT pl.conv t' x fr ≤ T') →
      Ends lim (ipProg pl ++ R) d
        (.set 22 (k pl.ents.length) ;; ipSelBlocks pl.ents.length 0 pl.ents ;; ipDisp 0 pl.ents)
        ⟨frame (ipnT0 x fr ++ [(p14 : ℤ), x.d.BC, x.d.AB, x.d.AC, x.d.ACU, x.d.ABU, x.d.CU,
          (t' : ℤ), 0, 0, 0, 0, 0]), μ⟩ T' (IpnTopQ x μ fr) := by
    intro T' hT' hTe' hTo'
    refine Ends.setToThen (pl.ents.length : ℤ) ?_
      (by simp [Expr.Gives, Expr.Safe, Expr.val, abs_le]; exact hNW)
      (by simp [Expr.cost]; omega)
    rw [show (22 : ℕ) = 14 + 8 from rfl, ipn_T0_set]; simp only [setLocal]
    refine Ends.seq (ipnSelT pl.ents) (T' - ipnSelT pl.ents - 10)
      (Ends.mono (ipn_selBlocks x fr hpre hsp_fr hsw pl.ents.length pl.ents 0 pl.ents.length
        (p14 : ℤ) x.d.BC x.d.AB x.d.AC x.d.ACU x.d.ABU x.d.CU (t' : ℤ) 0
        (by omega) (hle_sel _ (by unfold ipnSelW; omega))) le_rfl ?_)
      (by simp [Expr.cost]; omega)
    rintro σ ⟨sel', acc', rfl, hsel⟩
    rcases hsel with ⟨-, k, hk, rfl, hdEq, hΦEq⟩ | ⟨rfl, hne⟩
    · simp only [Nat.zero_add]
      refine Ends.mono (ipn_disp (T := ipnEntT pl.ents[k] pl.conv t' x fr) pl.ents 0 k _ (by omega)
        (by simp [frame, ipnT0]) hNW
        (fun hlt z => by
          rw [Nat.zero_add, show (22 : ℕ) = 14 + 8 from rfl, ipn_T0_set]; simp only [setLocal]
          rw [ht'_def]
          exact ipn_ent_call pl x fr hpre hpos ht k hlt (hval _ (List.getElem_mem hlt))
            (hnorm _ (List.getElem_mem hlt)) hdEq hΦEq (p14 : ℤ) acc' z
            (hWent _ (List.getElem_mem hlt)) hsw (hsp_ent _ (List.getElem_mem hlt)) hd)
        (fun heq => by omega))
        (by have := hTe' k hk hdEq hΦEq; change ipnEntT pl.ents[k] pl.conv t' x fr + 10 * pl.ents.length ≤ _; omega)
        fun _ hx => hx
    · have hnone : ∀ e ∈ pl.ents, ¬ (e.d = x.d ∧ e.Φ = x.Φ) := by
        rcases hne with hne | hne
        · exact absurd rfl hne
        · exact hne
      refine Ends.mono (ipn_disp pl.ents 0 pl.ents.length _ le_rfl
        (by simp [frame, ipnT0]) hNW
        (fun hlt => by omega)
        (fun _ z => by
          rw [show (22 : ℕ) = 14 + 8 from rfl, ipn_T0_set]; simp only [setLocal]
          exact ipn_off_call pl.conv x fr hpre hpos ht hP (p14 : ℤ) acc' z hWoff hsw hsp_off hd))
        (by have := hTo' hnone; change ipnOffT pl.conv t' x fr + 10 * pl.ents.length ≤ _; omega)
        fun _ hx => hx
  refine Ends.iteThen (fun hc => ?_) (fun hc => ?_)
    (by simp [Cond.Safe, Expr.Safe]; exact h1W)
    (by simp [Cond.cost, Expr.cost]; omega)
  · have h1 : p14 = 1 := by simp [Cond.Holds, Expr.val, frame, ipnT0] at hc; exact_mod_cast hc
    have ht1 : t' = 1 := by rw [ht'_def, ipn_teff_eq hpos ht, if_pos h1]
    refine Ends.setToThen (1 : ℤ) ?_
      (by simp [Expr.Gives, Expr.Safe, Expr.val]; exact h1W)
      (by simp [Expr.cost]; omega)
    rw [ipn_T0_set]; simp only [setLocal]
    rw [show (1 : ℤ) = (t' : ℤ) by rw [ht1]; rfl]
    exact after_t' _ (by simp [Cond.cost, Expr.cost]; omega)
      (fun j hj hd' hΦ' => by have := hTent j hj hd' hΦ'; simp [Cond.cost, Expr.cost]; omega)
      (fun h => by have := hToff h; simp [Cond.cost, Expr.cost]; omega)
  · have hne : p14 ≠ 1 := fun h => hc (by simp [Cond.Holds, Expr.val, frame, ipnT0, h])
    have htt : t' = x.t := by rw [ht'_def, ipn_teff_eq hpos ht, if_neg hne]
    refine Ends.skipThen ?_
    rw [show (x.t : ℤ) = (t' : ℤ) by rw [htt]]
    exact after_t' _ (by simp [Cond.cost, Expr.cost]; omega)
      (fun j hj hd' hΦ' => by have := hTent j hj hd' hΦ'; simp [Cond.cost, Expr.cost]; omega)
      (fun h => by have := hToff h; simp [Cond.cost, Expr.cost]; omega)

end Modular
end APSPResearch

end
end

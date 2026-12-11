import Submission.M32
import Submission.M37
import Submission.M39
import Submission.M4
import Submission.M43
import Submission.M44
import Submission.M45
import Submission.M62
import Submission.M66
import Submission.M68
import Submission.M70

set_option autoImplicit true
set_option maxHeartbeats 800000

/-! ### merged from `OracleWalshAxisTranslationBudget` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light APSP.PriceCertificate Filter
open scoped Matrix

/-- A shared binary translation cover lists each selected shift at most once. -/
theorem walshTranslationList_length_alphabet {M k : ℕ} (good : Finset (WalshBandBlock M k))
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2)) (cap requestBits : ℕ)
    (hgood : ∀ Q ∈ good, goodRestriction (binaryLocatorIndex M k Q) Γ = true) :
    (walshTranslationList good Γ cap requestBits).length ≤ 2^M := by
  unfold walshTranslationList binaryTranslationCover
  simpa only [Fintype.card_fun, Fintype.card_fin, ZMod.card] using
    (translationCover_length_le_alphabet (binaryColumnCandidates M) (0 : Fin M → ZMod 2)
      (mem_binaryColumnCandidates M)
      (fun q shift => binaryTranslationGood (binaryLocatorIndex M k q.1) Γ 0
        (walshVectorEquiv M q.2) cap shift)
      (binaryBallVolume M cap) (translationCoverRounds (2^M) (binaryBallVolume M cap) requestBits)
      (walshTranslationRequests good) (binaryBallVolume_pos M cap)
      (fun q hq => (binaryTranslationGood_card (binaryLocatorIndex M k q.1) Γ
        (hgood q.1 (Finset.mem_product.mp hq).1) 0 (walshVectorEquiv M q.2) cap).ge))


/-- Complementation sends every vector above the half-weight cap into
the ball. Thus at least half the vectors are available as translations. -/
theorem binaryBallVolume_half_lower (n cap : ℕ) (hcap : n/2 ≤ cap) :
    2^n ≤ 2*binaryBallVolume n cap := by
  let ball := (Finset.univ : Finset (Fin n → ZMod 2)).filter (fun x => binaryWeight x ≤ cap)
  let flip : (Fin n → ZMod 2) ≃ (Fin n → ZMod 2) := Equiv.addRight (fun _ => 1)
  have hFlip (x : Fin n → ZMod 2) : binaryWeight (flip x)+binaryWeight x = n := by
    unfold binaryWeight
    have hEq : (Finset.univ.filter fun j => flip x j ≠ 0) =
        (Finset.univ.filter fun j => ¬(x j ≠ 0)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not]
      change x j+1 ≠ 0 ↔ x j = 0
      have hzero : (0 : ZMod 2)+1 ≠ 0 ↔ (0 : ZMod 2) = 0 := by decide
      have hone : (1 : ZMod 2)+1 ≠ 0 ↔ (1 : ZMod 2) = 0 := by decide
      generalize x j = a
      fin_cases a <;> first | exact hzero | exact hone
    rw [hEq, Nat.add_comm]
    simpa using Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
      (fun j => x j ≠ 0)
  have hCover : (Finset.univ : Finset (Fin n → ZMod 2)) ⊆ ball ∪ ball.map flip.symm.toEmbedding := by
    intro x _
    apply Finset.mem_union.mpr
    by_cases hx : binaryWeight x ≤ cap
    · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx⟩)
    · refine Or.inr (Finset.mem_map.mpr ⟨flip x,?_,flip.symm_apply_apply x⟩)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by have := hFlip x; omega⟩
  have h := (Finset.card_le_card hCover).trans (Finset.card_union_le _ _)
  simpa [ball, binaryBallVolume, Fintype.card_fun, ZMod.card, two_mul] using h

/-- A half-weight translation cover takes at most three greedy rounds
per bit of the initial request count. -/
theorem walshTranslationList_length_half {M k : ℕ} (good : Finset (WalshBandBlock M k))
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2)) {cap requestBits : ℕ}
    (hcap : M/2 ≤ cap) :
    (walshTranslationList good Γ cap requestBits).length ≤ 3*requestBits := by
  have hv := binaryBallVolume_pos M cap
  have hball := binaryBallVolume_half_lower M cap hcap
  have hdiv : 2^M / binaryBallVolume M cap ≤ 2 := by
    apply Nat.le_of_lt_succ
    apply (Nat.div_lt_iff_lt_mul hv).mpr
    omega
  apply (walshTranslationList_length good Γ cap requestBits).trans
  unfold translationCoverRounds
  exact Nat.mul_le_mul_right _ (by omega)

theorem walshTranslationPairCount_half {M k : ℕ} (good : Finset (WalshBandBlock M k))
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2)) {capL capR bitsL bitsR : ℕ}
    (hL : M/2 ≤ capL) (hR : M/2 ≤ capR) :
    (walshTranslationList good Γ capL bitsL).length*
      (walshTranslationList good Γ capR bitsR).length ≤ 9*bitsL*bitsR := by
  calc
    _ ≤ (3*bitsL)*(3*bitsR) := Nat.mul_le_mul
      (walshTranslationList_length_half good Γ hL) (walshTranslationList_length_half good Γ hR)
    _ = _ := by ring

private theorem walshGoodMaskCount_le {M k : ℕ} (good : Finset (WalshBandBlock M k)) :
    good.card ≤ 2^M*2^k := by
  classical
  have ht : good.card ≤ Fintype.card (Finset (Fin (M+k))) := by
    apply Finset.card_le_card_of_injOn (f := fun (Q : WalshBandBlock M k) => Q.val)
      (t := Finset.univ)
    · simp
    · intro x _ y _ equal
      exact Subtype.ext equal
  simpa only [Fintype.card_finset, Fintype.card_fin, pow_add] using ht


/-- A linear bit budget suffices to cover all genuine request addresses,
and its two shared half-weight lists have only quadratically many pairs. -/
theorem walshTranslationPairCount_canonical_half {M k : ℕ}
    (good : Finset (WalshBandBlock M k)) (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2))
    (hgood : ∀ Q ∈ good, goodRestriction (binaryLocatorIndex M k Q) Γ = true) :
    let bits := 2*M+k+1
    let shifts := walshTranslationList good Γ (M/2) bits
    shifts.length^2 ≤ 9*bits^2 ∧
      ∀ Q ∈ good, ∀ address : Fin M → Bool, ∃ s ∈ shifts,
        binaryTranslationGood (binaryLocatorIndex M k Q) Γ 0
          (walshVectorEquiv M address) (M/2) s = true := by
  intro bits shifts
  have hCount : good.card*2^M < 2^bits := by
    calc
      _ ≤ (2^M*2^k)*2^M := Nat.mul_le_mul_right _ (walshGoodMaskCount_le good)
      _ = 2^(2*M+k) := by rw [two_mul, pow_add, pow_add]; ring
      _ < _ := by
        change 2^(2*M+k) < 2^(2*M+k+1)
        rw [pow_succ]
        have : 0 < (2 : ℕ)^(2*M+k) := by positivity
        omega
  refine ⟨?_,fun Q hQ address => walshTranslationList_covers good Γ _ _ hCount hgood Q hQ address⟩
  simpa only [pow_two, Nat.mul_assoc] using
    (walshTranslationPairCount_half (bitsL := bits) (bitsR := bits) good Γ
      (show M/2 ≤ M/2 from le_rfl) (show M/2 ≤ M/2 from le_rfl))

/-- Fuel for both ordinal tables, allowing an additional fixed dispatch cost. -/
def walshTwoAxisTranslationTime (M lenL lenR : ℕ) : ℕ :=
  walshAxisTranslationTime M lenL+walshAxisTranslationTime M lenR+50

theorem walshTwoAxisTranslationTime_le {M lenL lenR L : ℕ}
    (hM : M ≤ L) (hL : 1 ≤ L) :
    walshTwoAxisTranslationTime M lenL lenR ≤
      2500*(2^M)*(lenL+lenR+1)*L^2 := by
  have hML : M*M ≤ L*L := Nat.mul_le_mul hM hM
  have hLL : L ≤ L*L := by simpa using Nat.mul_le_mul_left L hL
  have hL2 : 1 ≤ L^2 := by rw [pow_two]; omega
  have hbase : 120*M^2+650*M+720 ≤ 1490*L^2 := by rw [pow_two,pow_two]; omega
  have hstep : 80*M+130 ≤ 210*L^2 := by rw [pow_two]; omega
  have hs := Nat.mul_le_mul_left (lenL+lenR) hstep
  have hcore : 120*M^2+650*M+720+(lenL+lenR)*(80*M+130) ≤
      1490*L^2 + (lenL+lenR)*(210*L^2) := Nat.add_le_add hbase hs
  have h220 : 220 ≤ 220*(2^M)*L^2 := by
    have hp : 1 ≤ (2 : ℕ)^M := Nat.succ_le_of_lt (by positivity)
    simpa using Nat.mul_le_mul (Nat.mul_le_mul_left 220 hp) hL2
  unfold walshTwoAxisTranslationTime
  rw [walshAxisTranslationTime_exact,walshAxisTranslationTime_exact]
  calc
    _ = 2^M*(120*M^2+650*M+720+(lenL+lenR)*(80*M+130))+220 := by ring
    _ ≤ 2^M*(1490*L^2+(lenL+lenR)*(210*L^2))+220*(2^M)*L^2 :=
      Nat.add_le_add (Nat.mul_le_mul_left _ hcore) h220
    _ ≤ 2500*(2^M)*(lenL+lenR+1)*L^2 := by
      have h := Nat.mul_le_mul_right ((2^M)*L^2)
        (show 1710+(lenL+lenR)*210 ≤ 2500*(lenL+lenR+1) by omega)
      convert h using 1 <;> ring

/-- Actual unit-packed middle widths bound the two-axis fuel with an
explicit factor in the native trial dimensions. -/
theorem walshUnitTwoAxisTranslationTime_le {x : Light.Filter2.OracleInst} {index k : ℕ}
    (hp : 0 < x.p) (hn : 1 ≤ x.n) (hs : 0 < x.s) (hsn : x.s ≤ x.n)
    (hpn : x.p ≤ x.n^2) (good : Finset (WalshBandBlock
      (oracleUnitPackedLayout x index hp).middleBits k))
    (Γ : Matrix (Fin (oracleUnitPackedLayout x index hp).middleBits)
      (Fin ((oracleUnitPackedLayout x index hp).middleBits+k)) (ZMod 2))
    (cap requestBits : ℕ)
    (hgood : ∀ Q ∈ good, goodRestriction
      (binaryLocatorIndex (oracleUnitPackedLayout x index hp).middleBits k Q) Γ = true) :
    walshTwoAxisTranslationTime (oracleUnitPackedLayout x index hp).middleBits
      (walshTranslationList good Γ cap requestBits).length
      (walshTranslationList good Γ cap requestBits).length ≤
      270000*x.s*x.p*(Nat.log 2 x.n+1)^2 := by
  let M := (oracleUnitPackedLayout x index hp).middleBits
  let shifts := (walshTranslationList good Γ cap requestBits).length
  let L := Nat.log 2 x.n+1
  have hM : M ≤ 3*L := by
    have hpow : x.n^3 ≤ 2^(3*L) := by
      rw [Nat.mul_comm 3 L, pow_mul]
      exact Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide : 1 < 2) x.n).le 3
    have hnp : x.s*x.p ≤ x.n^3 := by
      calc
        _ ≤ x.n*x.n^2 := Nat.mul_le_mul hsn hpn
        _ = _ := by ring
    change Nat.clog 4 (x.s*x.p) ≤ 3*L
    exact (Nat.clog_le_iff_le_pow (by decide : 1 < 4)).mpr
      ((hnp.trans hpow).trans (Nat.pow_le_pow_left (by decide : 2 ≤ 4) _))
  have hL : 1 ≤ 3*L := by dsimp [L]; omega
  have hShift : shifts ≤ 2^M := walshTranslationList_length_alphabet good Γ cap requestBits hgood
  have hShiftSum : shifts+shifts+1 ≤ 3*(2^M) := by
    have hpow : 0 < (2 : ℕ)^M := by positivity
    omega
  have hwidth : 2^M*2^M ≤ 4*x.s*x.p :=
    (oracleUnitPackedLayout_volume (index := index) (by omega) hs hp).2.le
  change walshTwoAxisTranslationTime M shifts shifts ≤ 270000*x.s*x.p*L^2
  calc
    _ ≤ 2500*(2^M)*(shifts+shifts+1)*(3*L)^2 := walshTwoAxisTranslationTime_le hM hL
    _ ≤ 2500*(2^M)*(3*(2^M))*(3*L)^2 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hShiftSum)
    _ = 67500*(2^M*2^M)*L^2 := by ring
    _ ≤ 67500*(4*x.s*x.p)*L^2 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hwidth)
    _ = _ := by ring

/-- For the genuine translated band, the shared cover selects exactly
one pair of shifts for each original middle coordinate. -/
theorem walshCanonicalTranslation_uniquePair {M k : ℕ}
    (good : Finset (WalshBandBlock M k))
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2)) (QL QR : WalshBandBlock M k)
    (hQL : QL ∈ good) (hQR : QR ∈ good) (cap requestBits : ℕ)
    (hsize : good.card * 2^M < 2^requestBits)
    (hgood : ∀ Q ∈ good, goodRestriction (binaryLocatorIndex M k Q) Γ = true)
    (original : FoldMiddle M) :
    let shifts := walshTranslationList good Γ cap requestBits
    ∃! pair : Fin shifts.length × Fin shifts.length,
      walshKeepTranslation Γ QL QR shifts shifts pair.1 pair.2 cap cap
        (walshMiddleShift (shifts.get pair.1) original.1,
         walshMiddleShift (shifts.get pair.2) original.2) = true := by
  let shifts := walshTranslationList good Γ cap requestBits
  let test (Q : WalshBandBlock M k) (q : Fin M → Bool) (shift : Fin M → ZMod 2) :=
    binaryTranslationGood (binaryLocatorIndex M k Q) Γ 0 (walshVectorEquiv M q) cap shift
  have hlt (Q : WalshBandBlock M k) (hQ : Q ∈ good) (word : Fin M → Bool) :
      walshTranslationOrdinal shifts (test Q) word < shifts.length := by
    obtain ⟨shift, hmem, htest⟩ :=
      walshTranslationList_covers good Γ cap requestBits hsize hgood Q hQ word
    exact List.findIdx_lt_length_of_exists ⟨shift,hmem,htest⟩
  let i : Fin shifts.length := ⟨walshTranslationOrdinal shifts (test QL) original.1, hlt QL hQL _⟩
  let j : Fin shifts.length := ⟨walshTranslationOrdinal shifts (test QR) original.2, hlt QR hQR _⟩
  have heq (a b : Fin shifts.length) :
      walshKeepTranslation Γ QL QR shifts shifts a b cap cap
        (walshMiddleShift (shifts.get a) original.1,
         walshMiddleShift (shifts.get b) original.2) =
      decide (i.val = a.val ∧ j.val = b.val) := by
    rw [walshKeepTranslation_ordinals]
    simp [i,j,test]
  change ∃! pair : Fin shifts.length × Fin shifts.length,
    walshKeepTranslation Γ QL QR shifts shifts pair.1 pair.2 cap cap
      (walshMiddleShift (shifts.get pair.1) original.1,
       walshMiddleShift (shifts.get pair.2) original.2) = true
  refine ⟨(i,j),?_,?_⟩
  · exact (heq i j).trans (by simp)
  · intro pair hp
    rw [heq pair.1 pair.2, decide_eq_true_eq] at hp
    exact Prod.ext (Fin.ext hp.1.symm) (Fin.ext hp.2.symm)

/-- Charge the actual padded middle width and deterministic shift-list
length at every prime phase. The fixed positive allowance absorbs the
squared logarithm. This charge is per pair of restrictions. -/
theorem walshWitnessTwoAxisTranslationTime_le (cutoff gapBits : ℕ)
    (hcut : 2 ≤ cutoff) (hgap : 1 ≤ gapBits) (δ : ℝ) (hδ : 0 < δ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
      ∀ (x : Light.Filter2.OracleInst) (hp : 0 < x.p) (factors : List ℕ),
      x.n = n → 0 < x.s → x.s ≤ fullFoldWitnessBlock n →
      x.p ≤ factors.prod → factors.length ≤ fullFoldWitnessPrimeRounds →
      (∀ q ∈ factors, q ∈ foldedPrimePoolList
        (foldedPrimePoolStart cutoff gapBits (fullFoldWitnessBlock n) fullFoldWitnessPrimeRounds)) →
      ∀ (index k cap requestBits : ℕ),
        let M := (oracleUnitPackedLayout x index hp).middleBits
        ∀ (good : Finset (WalshBandBlock M k)) (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2)),
        (∀ Q ∈ good, goodRestriction (binaryLocatorIndex M k Q) Γ = true) →
        let shifts := (walshTranslationList good Γ cap requestBits).length
        let phase := fullFoldWitnessBlockExponent * (factors.length : ℝ) / fullFoldWitnessPrimeRounds
        (walshTwoAxisTranslationTime M shifts shifts : ℝ) ≤
          K*(n : ℝ)^(fullFoldWitnessBlockExponent+phase+δ) := by
  let A := (4*cutoff+144*gapBits : ℝ)^fullFoldWitnessPrimeRounds
  let D : ℝ := (2/Real.log 2)^2
  have hA : 0 ≤ A := by unfold A; positivity
  have hD : 0 ≤ D := by unfold D; positivity
  refine ⟨540000*A*D, by positivity, ?_⟩
  have hlog := (isLittleO_log_rpow_rpow_atTop 2 hδ).eventuallyLE
  have hlogNat := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually hlog
  have hlarge := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop A)
  filter_upwards [hlogNat, hlarge, eventually_ge_atTop (2 : ℕ)] with n hsmall hAlarge hn
  intro x hp factors hx hs hblock hmodulus hlen hpool index k cap requestBits M good Γ hgood shifts phase
  have hn1 : 1 ≤ n := by omega
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hpos : (0 : ℝ) < n := zero_lt_one.trans_le hnR
  have hsBound := fullFoldWitnessBlock_bounds hn1
  have hsn : x.s ≤ x.n := by rw [hx]; exact hblock.trans hsBound.2.2.2
  have hpn : x.p ≤ x.n^2 := by
    rw [hx]
    exact walshWitnessTrialModulus_le_sq hn1 hcut hgap hAlarge factors hmodulus hlen hpool
  have fuel := walshUnitTwoAxisTranslationTime_le hp (by omega) hs hsn hpn good Γ cap requestBits hgood
  change walshTwoAxisTranslationTime M shifts shifts ≤ _ at fuel
  have hsR : (x.s : ℝ) ≤ 2*(n : ℝ)^fullFoldWitnessBlockExponent :=
    (by exact_mod_cast hblock : (x.s : ℝ) ≤ fullFoldWitnessBlock n).trans hsBound.2.1
  obtain ⟨_,hprod⟩ := oracleWalshWitnessModulus_fixedPrefactor hn1 hcut hgap factors hlen hpool
  have hpR : (x.p : ℝ) ≤ A*(n : ℝ)^phase :=
    (by exact_mod_cast hmodulus : (x.p : ℝ) ≤ factors.prod).trans hprod
  have hnlog : Real.log n ^ 2 ≤ (n : ℝ)^δ := by
    apply (le_abs_self _).trans
    simpa [Real.rpow_two, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hpos.le δ)] using hsmall
  have hLlog : ((Nat.log 2 n+1 : ℕ) : ℝ) ≤ 2/Real.log 2*Real.log n := by
    have h := equalityStageBudget_log_le (degree := 1) hn (show n ≤ n^1 by simp)
    norm_num at h ⊢
    exact h
  have hLsq : (((Nat.log 2 n+1 : ℕ) : ℝ))^2 ≤ D*(n : ℝ)^δ := by
    calc
      _ ≤ (2/Real.log 2*Real.log n)^2 := pow_le_pow_left₀ (by positivity) hLlog 2
      _ = D*Real.log n^2 := by unfold D; ring
      _ ≤ D*(n : ℝ)^δ := mul_le_mul_of_nonneg_left hnlog hD
  rw [hx] at fuel
  calc
    _ ≤ 270000*(x.s : ℝ)*x.p*(((Nat.log 2 n+1 : ℕ) : ℝ))^2 := by exact_mod_cast fuel
    _ ≤ 270000*(2*(n : ℝ)^fullFoldWitnessBlockExponent)*(A*(n : ℝ)^phase)*(D*(n : ℝ)^δ) := by
      gcongr
    _ = _ := by rw [Real.rpow_add hpos,Real.rpow_add hpos]; ring

/-- Even rebuilding the two axes independently for every ordered pair
of good restrictions stays within the padded volume bound. -/
theorem walshUnitAllAxisTranslationsTime_le {x : Light.Filter2.OracleInst} {index : ℕ}
    (hp : 0 < x.p) (hn : 1 ≤ x.n) (hs : 0 < x.s) (hsn : x.s ≤ x.n)
    (hpn : x.p ≤ x.n^2) :
    let layout := oracleUnitPackedLayout x index hp
    let M := layout.middleBits
    let k := layout.outerBits
    ∀ (good : Finset (WalshBandBlock M k)) (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2))
      (cap requestBits : ℕ),
    (∀ Q ∈ good, goodRestriction (binaryLocatorIndex M k Q) Γ = true) →
    let shifts := (walshTranslationList good Γ cap requestBits).length
    good.card^2*walshTwoAxisTranslationTime M shifts shifts ≤
      17280000*x.n^2*x.s^2*x.p^3*(Nat.log 2 x.n+1)^2 := by
  intro layout M k good Γ cap requestBits hgood shifts
  have hfuel := walshUnitTwoAxisTranslationTime_le hp hn hs hsn hpn good Γ cap requestBits hgood
  change walshTwoAxisTranslationTime M shifts shifts ≤ _ at hfuel
  have hcard := walshGoodMaskCount_le good
  obtain ⟨hOuter,hMiddle⟩ := oracleUnitPackedLayout_volume (index := index) (by omega) hs hp
  change 2^k < 2*x.n*oracleUnitSide x.p at hOuter
  change 2^M*2^M < 4*x.s*x.p at hMiddle
  have hSide := (oracleUnitSide_bounds hp).2.2.2.le
  have hOuterSq : (2^k)^2 ≤ 16*x.n^2*x.p := calc
    _ ≤ (2*x.n*oracleUnitSide x.p)^2 := Nat.pow_le_pow_left hOuter.le 2
    _ = 4*x.n^2*(oracleUnitSide x.p)^2 := by ring
    _ ≤ 4*x.n^2*(4*x.p) := Nat.mul_le_mul_left _ (by simpa only [pow_two] using hSide)
    _ = _ := by ring
  have hCardSq : good.card^2 ≤ 64*x.n^2*x.s*x.p^2 := calc
    _ ≤ (2^M*2^k)^2 := Nat.pow_le_pow_left hcard 2
    _ = (2^M*2^M)*(2^k)^2 := by ring
    _ ≤ (4*x.s*x.p)*(16*x.n^2*x.p) := Nat.mul_le_mul hMiddle.le hOuterSq
    _ = _ := by ring
  calc
    _ ≤ (64*x.n^2*x.s*x.p^2)*(270000*x.s*x.p*(Nat.log 2 x.n+1)^2) :=
      Nat.mul_le_mul hCardSq hfuel
    _ = _ := by ring

/-- Summing over all ordered restriction pairs costs at most
(n^{2+2b+3t+delta}) at prime phase (t). -/
theorem walshWitnessAllAxisTranslationsTime_le (cutoff gapBits : ℕ)
    (hcut : 2 ≤ cutoff) (hgap : 1 ≤ gapBits) (δ : ℝ) (hδ : 0 < δ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
      ∀ (x : Light.Filter2.OracleInst) (hp : 0 < x.p) (factors : List ℕ),
      x.n = n → 0 < x.s → x.s ≤ fullFoldWitnessBlock n →
      x.p ≤ factors.prod → factors.length ≤ fullFoldWitnessPrimeRounds →
      (∀ q ∈ factors, q ∈ foldedPrimePoolList
        (foldedPrimePoolStart cutoff gapBits (fullFoldWitnessBlock n) fullFoldWitnessPrimeRounds)) →
      ∀ (index cap requestBits : ℕ),
        let layout := oracleUnitPackedLayout x index hp
        let M := layout.middleBits
        let k := layout.outerBits
        ∀ (good : Finset (WalshBandBlock M k)) (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2)),
        (∀ Q ∈ good, goodRestriction (binaryLocatorIndex M k Q) Γ = true) →
        let shifts := (walshTranslationList good Γ cap requestBits).length
        let phase := fullFoldWitnessBlockExponent * (factors.length : ℝ) / fullFoldWitnessPrimeRounds
        ((good.card^2*walshTwoAxisTranslationTime M shifts shifts : ℕ) : ℝ) ≤
          K*(n : ℝ)^(2+2*fullFoldWitnessBlockExponent+3*phase+δ) := by
  let A := (4*cutoff+144*gapBits : ℝ)^fullFoldWitnessPrimeRounds
  let D : ℝ := (2/Real.log 2)^2
  have hA : 0 ≤ A := by unfold A; positivity
  have hD : 0 ≤ D := by unfold D; positivity
  refine ⟨69120000*A^3*D, by positivity, ?_⟩
  have hlog := (isLittleO_log_rpow_rpow_atTop 2 hδ).eventuallyLE
  have hlogNat := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually hlog
  have hlarge := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop A)
  filter_upwards [hlogNat, hlarge, eventually_ge_atTop (2 : ℕ)] with n hsmall hAlarge hn
  intro x hp factors hx hs hblock hmodulus hlen hpool index cap requestBits layout M k good Γ hgood shifts phase
  have hn1 : 1 ≤ n := by omega
  have hpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hsBound := fullFoldWitnessBlock_bounds hn1
  have hsn : x.s ≤ x.n := by rw [hx]; exact hblock.trans hsBound.2.2.2
  have hpn : x.p ≤ x.n^2 := by
    rw [hx]
    exact walshWitnessTrialModulus_le_sq hn1 hcut hgap hAlarge factors hmodulus hlen hpool
  have fuel := walshUnitAllAxisTranslationsTime_le (index := index) hp (by omega) hs hsn hpn
    good Γ cap requestBits hgood
  change good.card^2*walshTwoAxisTranslationTime M shifts shifts ≤ _ at fuel
  have hsR : (x.s : ℝ) ≤ 2*(n : ℝ)^fullFoldWitnessBlockExponent :=
    (by exact_mod_cast hblock : (x.s : ℝ) ≤ fullFoldWitnessBlock n).trans hsBound.2.1
  obtain ⟨_,hprod⟩ := oracleWalshWitnessModulus_fixedPrefactor hn1 hcut hgap factors hlen hpool
  have hpR : (x.p : ℝ) ≤ A*(n : ℝ)^phase :=
    (by exact_mod_cast hmodulus : (x.p : ℝ) ≤ factors.prod).trans hprod
  have hnlog : Real.log n ^ 2 ≤ (n : ℝ)^δ := by
    apply (le_abs_self _).trans
    simpa [Real.rpow_two, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hpos.le δ)] using hsmall
  have hLlog : ((Nat.log 2 n+1 : ℕ) : ℝ) ≤ 2/Real.log 2*Real.log n := by
    have h := equalityStageBudget_log_le (degree := 1) hn (show n ≤ n^1 by simp)
    norm_num at h ⊢
    exact h
  have hLsq : (((Nat.log 2 n+1 : ℕ) : ℝ))^2 ≤ D*(n : ℝ)^δ := by
    calc
      _ ≤ (2/Real.log 2*Real.log n)^2 := pow_le_pow_left₀ (by positivity) hLlog 2
      _ = D*Real.log n^2 := by unfold D; ring
      _ ≤ D*(n : ℝ)^δ := mul_le_mul_of_nonneg_left hnlog hD
  rw [hx] at fuel
  calc
    _ ≤ 17280000*(n : ℝ)^2*(x.s : ℝ)^2*(x.p : ℝ)^3*(((Nat.log 2 n+1 : ℕ) : ℝ))^2 := by
      exact_mod_cast fuel
    _ ≤ 17280000*(n : ℝ)^2*(2*(n : ℝ)^fullFoldWitnessBlockExponent)^2*
      (A*(n : ℝ)^phase)^3*(D*(n : ℝ)^δ) := by gcongr
    _ = _ := by
      have hExp :
          (2+2*fullFoldWitnessBlockExponent+3*phase+δ : ℝ) =
            ((2 : ℝ)+fullFoldWitnessBlockExponent*2)+phase*3+δ := by ring
      rw [hExp, Real.rpow_add hpos, Real.rpow_add hpos, Real.rpow_add hpos, Real.rpow_two,
        mul_pow, mul_pow]
      have hTwo : ((n : ℝ)^fullFoldWitnessBlockExponent)^2 =
          (n : ℝ)^(fullFoldWitnessBlockExponent*2) := by
        simpa only [Nat.cast_ofNat] using
          (Real.rpow_mul_natCast hpos.le fullFoldWitnessBlockExponent 2).symm
      have hThree : ((n : ℝ)^phase)^3 = (n : ℝ)^(phase*3) := by
        simpa only [Nat.cast_ofNat] using (Real.rpow_mul_natCast hpos.le phase 3).symm
      rw [hTwo,hThree]
      ring

/-- The worst prime phase leaves ample room for the translation-table
preprocessing even if both axes are recomputed per restriction pair. -/
theorem walshAllAxisTranslationRate_le (phase : ℝ)
    (hphase : phase ≤ fullFoldWitnessBlockExponent) :
    2+2*fullFoldWitnessBlockExponent+3*phase+1/100 ≤ (9 : ℝ)/4 := by
  unfold fullFoldWitnessBlockExponent at hphase ⊢
  linarith

theorem walshAllAxisTranslationRate_le_saved (phase : ℝ)
    (hphase0 : 0 ≤ phase) (hphase : phase ≤ fullFoldWitnessBlockExponent) :
    2+2*fullFoldWitnessBlockExponent+3*phase+1/100 ≤
      3-(savedFullFoldPhaseSavings phase).get ⟨7, by simp [savedFullFoldPhaseSavings]⟩-
        fullFoldWitnessBlockExponent/fullFoldWitnessPrimeRounds := by
  have hbudget := savedHighEncoder_volumeExponent hphase0
  have hrate :
      2+2*fullFoldWitnessBlockExponent+3*phase+1/100+
        fullFoldWitnessBlockExponent/fullFoldWitnessPrimeRounds ≤ (9 : ℝ)/4 := by
    norm_num [fullFoldWitnessBlockExponent, fullFoldWitnessPrimeRounds] at hphase ⊢
    linarith
  linarith only [hbudget, hrate]

end APSPResearch

end

/-! ### merged from `OracleWalshAxisOrdinalPointers` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

/-- The native route contains the sorted good-mask rank at offset one.
Read both ranks before writing the pair of ordinal-table pointers. -/
def walshPhysicalAxisPointersBody : Stmt :=
  .set 6 (v 2 +' M (v 0 +' k 1) *' v 4) ;;
  .set 7 (v 3 +' M (v 1 +' k 1) *' v 4) ;;
  .store (v 5) (v 6) ;;
  .store (v 5 +' k 1) (v 7) ;;
  .set 0 (k 0)

def walshPhysicalAxisPointersTime : ℕ := 57

theorem walshPhysicalAxisPointers_meets {lim : Limits} {P : Program}
    {d entry routeL routeR baseL baseR width maskL maskR dst : ℕ}
    {μ : ℕ → ℤ}
    (he : P[entry]? = some walshPhysicalAxisPointersBody)
    (hRouteL : routeL+2 ≤ lim.space) (hRouteR : routeR+2 ≤ lim.space)
    (hDst : dst+2 ≤ lim.space) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hMaskL : μ (routeL+1) = (maskL : ℤ))
    (hMaskR : μ (routeR+1) = (maskR : ℤ))
    (hWidth : width ≤ lim.space) (hML : maskL ≤ lim.space) (hMR : maskR ≤ lim.space)
    (hL : baseL+maskL*width ≤ lim.space)
    (hR : baseR+maskR*width ≤ lim.space) :
    Meets lim P entry d [routeL,routeR,baseL,baseR,width,dst,0,0] μ walshPhysicalAxisPointersTime
      (fun ret out => ret = 0 ∧
        out dst = ((baseL+maskL*width : ℕ) : ℤ) ∧
        out (dst+1) = ((baseR+maskR*width : ℕ) : ℤ) ∧
        SameOutside μ out dst 2) := by
  have hWidthZ : (width : ℤ) ≤ lim.word := (Int.ofNat_le.mpr hWidth).trans hSpace
  have hMLZ : (maskL : ℤ) ≤ lim.word := (Int.ofNat_le.mpr hML).trans hSpace
  have hMRZ : (maskR : ℤ) ≤ lim.word := (Int.ofNat_le.mpr hMR).trans hSpace
  have hLZ : (baseL : ℤ)+(maskL : ℤ)*width ≤ lim.word := by
    exact_mod_cast (Int.ofNat_le.mpr hL).trans hSpace
  have hRZ : (baseR : ℤ)+(maskR : ℤ)*width ≤ lim.word := by
    exact_mod_cast (Int.ofNat_le.mpr hR).trans hSpace
  have hMulL : 0 ≤ (maskL : ℤ)*width := by positivity
  have hMulR : 0 ≤ (maskR : ℤ)*width := by positivity
  have hAddrL : ((routeL : ℤ)+1).toNat = routeL+1 := by omega
  have hAddrR : ((routeR : ℤ)+1).toNat = routeR+1 := by omega
  apply Meets.of_body he
  unfold walshPhysicalAxisPointersBody walshPhysicalAxisPointersTime
  light_set ((baseL+maskL*width : ℕ) : ℤ) using hMaskL,hAddrL,Nat.cast_add,Nat.cast_mul
  light_set ((baseR+maskR*width : ℕ) : ℤ) using hMaskR,hAddrR,Nat.cast_add,Nat.cast_mul
  light_store dst ((baseL+maskL*width : ℕ) : ℤ) using Nat.cast_add,Nat.cast_mul
  light_store (dst+1) ((baseR+maskR*width : ℕ) : ℤ) using Nat.cast_add,Nat.cast_mul
  refine Ends.setTo 0 ?_ (by light_side) (by light_time)
  refine ⟨rfl,by simp,by simp,?_⟩
  intro z hz
  unfold Outside at hz
  dsimp only
  rw [Function.update_of_ne (by omega),Function.update_of_ne (by omega)]

/-- Store the existing per-mask ordinal tables in sorted good-catalog order. -/
def WalshPhysicalAxisOrdinalCatalogLoaded {M k : ℕ} (mem : ℕ → ℤ)
    (base : ℕ) (good : Finset (WalshBandBlock M k))
    (shifts : List (Fin M → ZMod 2))
    (accept : ↥good → (Fin M → Bool) → (Fin M → ZMod 2) → Bool) : Prop :=
  ∀ Q, WalshTranslationTableLoaded mem (base+(selectorPhysicalGoodRank good Q).val*2^M)
    shifts (accept Q)

theorem WalshPhysicalAxisOrdinalCatalogLoaded.frame {M k base dst len : ℕ}
    {μ out : ℕ → ℤ} {good : Finset (WalshBandBlock M k)}
    {shifts : List (Fin M → ZMod 2)}
    {accept : ↥good → (Fin M → Bool) → (Fin M → ZMod 2) → Bool}
    (hCatalog : WalshPhysicalAxisOrdinalCatalogLoaded μ base good shifts accept)
    (hKeep : SameOutside μ out dst len) (hSep : Apart base (good.card*2^M) dst len) :
    WalshPhysicalAxisOrdinalCatalogLoaded out base good shifts accept := by
  intro Q word
  rw [← hCatalog Q word]
  apply hKeep
  have hQ := (selectorPhysicalGoodRank good Q).isLt
  have hWord := (walshWordIndex M word).isLt
  have hUpper := Nat.mul_le_mul_right (2^M) hQ
  rw [Nat.succ_mul] at hUpper
  unfold Apart at hSep
  unfold Outside
  omega

/-- The raw route ranks select the two authenticated translation tables.
The pointer writes preserve both loaded ordinal catalogs. -/
theorem walshPhysicalAxisPointers_loaded_meets {lim : Limits} {P : Program}
    {d entry routeL routeR baseL baseR dst M k : ℕ} {μ : ℕ → ℤ}
    {good : Finset (WalshBandBlock M k)} (QL QR : ↥good)
    {shiftsL shiftsR : List (Fin M → ZMod 2)}
    {acceptL acceptR : ↥good → (Fin M → Bool) → (Fin M → ZMod 2) → Bool}
    (he : P[entry]? = some walshPhysicalAxisPointersBody)
    (hRouteL : routeL+2 ≤ lim.space) (hRouteR : routeR+2 ≤ lim.space)
    (hDst : dst+2 ≤ lim.space) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hMaskL : μ (routeL+1) = ((selectorPhysicalGoodRank good QL).val : ℤ))
    (hMaskR : μ (routeR+1) = ((selectorPhysicalGoodRank good QR).val : ℤ))
    (hRegionL : baseL+good.card*2^M ≤ lim.space)
    (hRegionR : baseR+good.card*2^M ≤ lim.space)
    (hSepL : Apart baseL (good.card*2^M) dst 2)
    (hSepR : Apart baseR (good.card*2^M) dst 2)
    (hLoadedL : WalshPhysicalAxisOrdinalCatalogLoaded μ baseL good shiftsL acceptL)
    (hLoadedR : WalshPhysicalAxisOrdinalCatalogLoaded μ baseR good shiftsR acceptR) :
    let ptrL := baseL+(selectorPhysicalGoodRank good QL).val*2^M
    let ptrR := baseR+(selectorPhysicalGoodRank good QR).val*2^M
    Meets lim P entry d [routeL,routeR,baseL,baseR,((2^M : ℕ) : ℤ),dst,0,0] μ
      walshPhysicalAxisPointersTime (fun ret out => ret = 0 ∧
        out dst = (ptrL : ℤ) ∧ out (dst+1) = (ptrR : ℤ) ∧
        WalshTranslationTableLoaded out ptrL shiftsL (acceptL QL) ∧
        WalshTranslationTableLoaded out ptrR shiftsR (acceptR QR) ∧
        SameOutside μ out dst 2) := by
  let width : ℕ := 2^M
  have hWidthPos : 0 < width := by positivity
  have hRankL := (selectorPhysicalGoodRank good QL).isLt
  have hRankR := (selectorPhysicalGoodRank good QR).isLt
  have hWidth : width ≤ good.card*width := by
    simpa using Nat.mul_le_mul_right width (show 1 ≤ good.card by omega)
  have hCard : good.card ≤ good.card*width := by
    simpa using Nat.mul_le_mul_left good.card hWidthPos
  change baseL+good.card*width ≤ lim.space at hRegionL
  have hLimWidth : width ≤ lim.space := by omega
  have hLimRankL : (selectorPhysicalGoodRank good QL).val ≤ lim.space := by omega
  have hLimRankR : (selectorPhysicalGoodRank good QR).val ≤ lim.space := by omega
  have hPtrL : baseL+(selectorPhysicalGoodRank good QL).val*width ≤ lim.space :=
    (Nat.add_le_add_left (Nat.mul_le_mul_right width hRankL.le) baseL).trans hRegionL
  have hPtrR : baseR+(selectorPhysicalGoodRank good QR).val*width ≤ lim.space :=
    (Nat.add_le_add_left (Nat.mul_le_mul_right width hRankR.le) baseR).trans hRegionR
  refine (walshPhysicalAxisPointers_meets he hRouteL hRouteR hDst hSpace hMaskL hMaskR
    hLimWidth hLimRankL hLimRankR hPtrL hPtrR).mono le_rfl ?_
  intro ret out h
  obtain ⟨hRet,hLeft,hRight,hFrame⟩ := h
  exact ⟨hRet,hLeft,hRight,hLoadedL.frame hFrame hSepL QL,
    hLoadedR.frame hFrame hSepR QR,hFrame⟩

end APSPResearch

end

/-! ### merged from `SelectorLowCartesianGeneratedWords` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light APSP.PriceCertificate

/-- Generate the two logical-to-physical maps and their scatter arguments
from the actual masks, then produce the Cartesian raw words. -/
def selectorLowCartesianGeneratedWordsBody (pSetup pWords : ℕ) : Stmt :=
  .set 19 (v 14 +' k 3 *' v 11) ;;
  .call pSetup [v 12,v 13,v 6,v 14,v 15,v 16,v 9,v 10,v 17,v 18] 20 ;;
  .call pWords [v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8,v 9,v 10,v 11,v 19] 0

theorem selectorLowCartesianGeneratedWords_meets
    {lim : Limits} {P : Program}
    {d entry pSetup pLocator pMaskBits pLists pWords pPack pDecode pDivmod pMod pQuot
      pUnpack pScatter pJob M k a V fr powers bits arena ranks srcN srcO dstN dstO
      rankBits : ℕ} {μ : ℕ → ℤ}
    (ha : a < 4^k*3^k) (i : Fin (4^M)) (o : Fin M → Fin 3)
    (QN QO : WalshBandBlock M k)
    (he : P[entry]? = some (selectorLowCartesianGeneratedWordsBody pSetup pWords))
    (hSetup : P[pSetup]? = some (selectorLowCartesianRawSetupBody pLocator))
    (hLocator : P[pLocator]? = some (walshPackedMaskLocatorBody pMaskBits pLists))
    (hMaskBits : P[pMaskBits]? = some walshPackedSelectorBitsBody)
    (hLists : P[pLists]? = some walshMaskLocatorListsBody)
    (hWords : P[pWords]? = some (selectorLowCartesianRawWordsBody pPack pDecode))
    (hPack : P[pPack]? = some (selectorLowCartesianPackBody pDivmod))
    (hDecode : P[pDecode]? = some (selectorLowCartesianUnpackScatterBody pUnpack pScatter))
    (hUnpack : P[pUnpack]? = some (selectorLowRadixUnpackBody pDivmod))
    (hDiv : P[pDivmod]? = some (selectorNatDivmodBody pMod pQuot))
    (hMod : P[pMod]? = some emodBody) (hQuot : P[pQuot]? = some exactQuotientBody)
    (hScatter : P[pScatter]? = some (walshRawSelectorSweepBody pJob))
    (hJob : P[pJob]? = some selectorLowCartesianRawScatterJob)
    (hDepth : d+4 < lim.depth)
    (hPre : Emod.Pre lim (3^k) V fr)
    (hPreN : Emod.Pre lim 4 V fr) (hPreO : Emod.Pre lim 3 V fr)
    (hRank : a ≤ V) (hSize : 4^(M+k) ≤ V)
    (hRankBits : 2*(M+k) ≤ rankBits) (hBits : 2*(M+k) ≤ bits)
    (hMax : ((3^k : ℕ) : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hMax4 : (4 : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hPowers : Seg μ powers (powList 2 bits))
    (hArena : arena+3*(M+k)+6 ≤ fr) (hPowSep : Apart powers bits arena (3*(M+k)+6))
    (hLayout : SelectorLowCartesianRawLayout (M+k) fr bits ranks srcN srcO dstN dstO
      (arena+(M+k)) (arena+2*(M+k)) (arena+3*(M+k)) powers) :
    let w := lowRunJoinOuter ((selectorLowWordRank 4 M).symm i,o)
        (selectorLowSharedOuterWordAt k a)
    Meets lim P entry d
      [a,i.val,(selectorLowWordRank 3 M o).val,((4^k : ℕ) : ℤ),((3^k : ℕ) : ℤ),fr,
        powers,bits,ranks,srcN,srcO,M+k,
        (walshWordIndex (M+k) (fun j => decide (j ∈ QN.val))).val,
        (walshWordIndex (M+k) (fun j => decide (j ∈ QO.val))).val,
        arena,M,k,dstN,dstO] μ
      (selectorLowCartesianRawSetupTime M k+selectorLowCartesianPackTime k a bits+
        selectorLowCartesianUnpackScatterTime (M+k) rankBits bits+180)
      (fun ret out => ret = 0 ∧
        (∀ j : Fin (M+k), out (dstN+j.val) = ((w.1 ((binaryLocatorIndex M k QN).symm j)).val : ℤ)) ∧
        (∀ j : Fin (M+k), out (dstO+j.val) = ((w.2 ((binaryLocatorIndex M k QO).symm j)).val : ℤ)) ∧
        ∀ z < fr, Outside arena (3*(M+k)+6) z → Outside ranks 2 z →
          Outside srcN (M+k) z → Outside srcO (M+k) z →
          Outside dstN (M+k) z → Outside dstO (M+k) z → out z = μ z) := by
  intro w
  have hBound := hLayout.1
  have hFr : fr ≤ lim.space := by have := hPre.free; omega
  have hSpace := hPre.space
  have hn : M+k ≤ bits := by omega
  have hPowN : powers+(M+k) ≤ lim.space :=
    (Nat.add_le_add_left hn _).trans ((hBound powers bits (by simp)).trans hFr)
  have hPowSepN : Apart powers (M+k) arena (3*(M+k)+6) := by
    unfold Apart at hPowSep ⊢
    omega
  have hB1 : 1 ≤ (2 : ℤ)^bits := one_le_pow₀ (by decide)
  have hTwo : ((2^(M+k) : ℕ) : ℤ) ≤ lim.word := by
    have ht : ((2^(M+k) : ℕ) : ℤ) ≤ (2:ℤ)^bits := by
      exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) hn
    omega
  have hbN := hBound srcN (M+k) (by simp)
  have hbO := hBound srcO (M+k) (by simp)
  have htN := hBound dstN (M+k) (by simp)
  have htO := hBound dstO (M+k) (by simp)
  have hRankW := hPre.word
  have hV : (V : ℤ) ≤ lim.word := by
    have : (0 : ℤ) ≤ ((3^k : ℕ) : ℤ) := by positivity
    omega
  have hFour : ((4^(M+k) : ℕ) : ℤ) ≤ lim.word := (by exact_mod_cast hSize :
    ((4^(M+k) : ℕ) : ℤ) ≤ V).trans hV
  have hThree : ((3^(M+k) : ℕ) : ℤ) ≤ lim.word := by
    have : (3 : ℕ)^(M+k) ≤ 4^(M+k) := Nat.pow_le_pow_left (by decide) _
    exact (by exact_mod_cast this : ((3^(M+k) : ℕ) : ℤ) ≤ ((4^(M+k) : ℕ) : ℤ)).trans hFour
  have hi : ((i.val : ℕ) : ℤ) ≤ lim.word := by
    have hi' := i.isLt.le.trans (Nat.pow_le_pow_right (by decide : 0 < 4) (Nat.le_add_right M k))
    exact (by exact_mod_cast hi' : ((i.val : ℕ) : ℤ) ≤ ((4^(M+k) : ℕ) : ℤ)).trans hFour
  have ho : ((selectorLowWordRank 3 M o).val : ℤ) ≤ lim.word := by
    have ho' := (selectorLowWordRank 3 M o).isLt.le.trans
      (Nat.pow_le_pow_right (by decide : 0 < 3) (Nat.le_add_right M k))
    exact (by exact_mod_cast ho' : ((selectorLowWordRank 3 M o).val : ℤ) ≤
      ((3^(M+k) : ℕ) : ℤ)).trans hThree
  have hPower4 : ((4^k : ℕ) : ℤ) ≤ lim.word :=
    (by exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 4) (Nat.le_add_left k M) :
      ((4^k : ℕ) : ℤ) ≤ ((4^(M+k) : ℕ) : ℤ)).trans hFour
  have hPower3 : ((3^k : ℕ) : ℤ) ≤ lim.word :=
    (by exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 3) (Nat.le_add_left k M) :
      ((3^k : ℕ) : ℤ) ≤ ((3^(M+k) : ℕ) : ℤ)).trans hThree
  have hPowInput (j : ℕ) (hj : j < M+k) : μ (powers+j) = ((2^j : ℕ) : ℤ) := by
    have hj' : j < (powList 2 bits).length := by rw [length_powList]; omega
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj'] using hPowers j hj'
  have hRun := selectorLowCartesianRawSetup_meets (d := d+1) QN QO hSetup hLocator
    hMaskBits hLists (by omega) hPowInput hPowN (hArena.trans hFr) hPowSepN hSpace
    (by omega) (by omega : (srcN : ℤ) ≤ lim.word) (by omega : (srcO : ℤ) ≤ lim.word)
    (by omega : (dstN : ℤ) ≤ lim.word) (by omega : (dstO : ℤ) ≤ lim.word) hTwo
  have hMaskN := (walshWordIndex (M+k) (fun j => decide (j ∈ QN.val))).isLt
  have hMaskO := (walshWordIndex (M+k) (fun j => decide (j ∈ QO.val))).isLt
  have hArenaZ : (arena : ℤ)+3*((M : ℤ)+k) ≤ lim.word := by omega
  have hRankAddr := hBound ranks 2 (by simp)
  have hPowFull := hBound powers bits (by simp)
  apply Meets.of_body he
  unfold selectorLowCartesianGeneratedWordsBody
  light_set ((arena+3*(M+k) : ℕ) : ℤ) using Nat.cast_add,Nat.cast_mul
  light_call hRun using Nat.cast_add with ret mem hPost
  obtain ⟨rfl,hCtx,hLocN,hLocO,hFrame⟩ := hPost
  have hcEq : arena+(M+k)+(M+k)+(M+k) = arena+3*(M+k) := by omega
  have hoEq : arena+(M+k)+(M+k) = arena+2*(M+k) := by omega
  rw [hcEq,hoEq] at hCtx
  rw [hoEq] at hLocO
  have hPow' : Seg mem powers (powList 2 bits) := by
    apply hPowers.congr
    intro j hj
    rw [length_powList] at hj
    exact hFrame _ (by unfold Apart at hPowSep; unfold Outside; omega)
  have hWordsRun := selectorLowCartesianPhysicalWords_meets (d := d+1) ha i o QN QO
    hWords hPack hDecode hUnpack hDiv hMod hQuot hScatter hJob (by omega)
    hPre hPreN hPreO hRank hSize hRankBits hBits hMax hMax4 hPow' hCtx hLocN hLocO hLayout
  dsimp only at hWordsRun
  light_call hWordsRun using Nat.cast_add with ret out hPost
  obtain ⟨rfl,hnOut,hoOut,hKeep⟩ := hPost
  exact ⟨rfl,hnOut,hoOut,fun z hz ha hR hN hO hDN hDO =>
    (hKeep z hz hR hN hO hDN hDO).trans (hFrame z ha)⟩

end APSPResearch

end

/-! ### merged from `SelectorLowNativeCartesianMeta` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light APSP.PriceCertificate

/-- Project two authenticated native routes to their bands, actual packed
masks, and per-axis translation-ordinal table bases. Runtime catalog order is
the physical good-mask rank, the quotient stored at native-route offset one. -/
def selectorLowNativeCartesianMetaBody : Stmt :=
  .set 7 (M (v 0)) ;;
  .set 8 (M (v 1)) ;;
  .set 9 (M (v 0 +' k 1)) ;;
  .set 10 (M (v 1 +' k 1)) ;;
  .set 11 (M (v 2 +' v 9)) ;;
  .set 12 (M (v 2 +' v 10)) ;;
  .set 13 (v 3 +' v 9 *' v 5) ;;
  .set 14 (v 4 +' v 10 *' v 5) ;;
  .store (v 6) (v 7) ;;
  .store (v 6 +' k 1) (v 8) ;;
  .store (v 6 +' k 2) (v 11) ;;
  .store (v 6 +' k 3) (v 12) ;;
  .store (v 6 +' k 4) (v 13) ;;
  .store (v 6 +' k 5) (v 14) ;;
  .set 0 (k 0)

def selectorLowNativeCartesianMetaTime : ℕ := 160

def selectorLowNativeCartesianMetaWords (bandL bandR maskL maskR ptrL ptrR : ℕ) : List ℤ :=
  [bandL,bandR,maskL,maskR,ptrL,ptrR]

theorem selectorLowNativeCartesianMeta_meets {lim : Limits} {P : Program}
    {d entry routeL routeR masks baseL baseR dst M k bandL bandR : ℕ} {μ : ℕ → ℤ}
    (good : Finset (WalshBandBlock M k)) (QL QR : ↥good)
    (he : P[entry]? = some selectorLowNativeCartesianMetaBody)
    (hRouteL : routeL+2 ≤ lim.space) (hRouteR : routeR+2 ≤ lim.space)
    (hDst : dst+6 ≤ lim.space) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hMaskRegion : masks+good.card ≤ lim.space)
    (hRegionL : baseL+good.card*2^M ≤ lim.space)
    (hRegionR : baseR+good.card*2^M ≤ lim.space)
    (hBandsL : μ routeL = (bandL : ℤ)) (hBandsR : μ routeR = (bandR : ℤ))
    (_hFitL : (bandL : ℤ) ≤ lim.word) (_hFitR : (bandR : ℤ) ≤ lim.word)
    (hMaskL : μ (routeL+1) = ((selectorPhysicalGoodRank good QL).val : ℤ))
    (hMaskR : μ (routeR+1) = ((selectorPhysicalGoodRank good QR).val : ℤ))
    (hLoadMask : ∀ Q : ↥good, μ (masks+(selectorPhysicalGoodRank good Q).val) =
      (selectorPhysicalGoodMask Q.val : ℤ))
    (hWord : ((2^(M+k) : ℕ) : ℤ) ≤ lim.word) :
    let ptrL := baseL+(selectorPhysicalGoodRank good QL).val*2^M
    let ptrR := baseR+(selectorPhysicalGoodRank good QR).val*2^M
    let words := selectorLowNativeCartesianMetaWords bandL bandR
      (selectorPhysicalGoodMask QL.val) (selectorPhysicalGoodMask QR.val) ptrL ptrR
    Meets lim P entry d [routeL,routeR,masks,baseL,baseR,((2^M : ℕ) : ℤ),dst]
      μ selectorLowNativeCartesianMetaTime (fun ret out => ret = 0 ∧
        (∀ i : Fin 6, out (dst+i.val) = words[i.val]'(by simpa only [words,
          selectorLowNativeCartesianMetaWords, List.length_cons, List.length_nil] using i.isLt)) ∧
        SameOutside μ out dst 6) := by
  intro ptrL ptrR words
  let l := (selectorPhysicalGoodRank good QL).val
  let r := (selectorPhysicalGoodRank good QR).val
  let width := (2 : ℕ)^M
  let ml := selectorPhysicalGoodMask QL.val
  let mr := selectorPhysicalGoodMask QR.val
  have hl : l < good.card := (selectorPhysicalGoodRank good QL).isLt
  have hr : r < good.card := (selectorPhysicalGoodRank good QR).isLt
  have hmL : ml < 2^(M+k) := (walshWordIndex (M+k) (fun j => decide (j ∈ QL.val.val))).isLt
  have hmR : mr < 2^(M+k) := (walshWordIndex (M+k) (fun j => decide (j ∈ QR.val.val))).isLt
  have hWidth : width ≤ good.card*width := by
    simpa using Nat.mul_le_mul_right width (show 1 ≤ good.card by omega)
  have hMulL := Nat.mul_le_mul_right width hl.le
  have hMulR := Nat.mul_le_mul_right width hr.le
  have hLptr : ptrL = baseL+l*width := rfl
  have hRptr : ptrR = baseR+r*width := rfl
  change baseL+good.card*width ≤ lim.space at hRegionL
  change baseR+good.card*width ≤ lim.space at hRegionR
  have hLp : (baseL : ℤ)+(l : ℤ)*width ≤ lim.word := by
    exact_mod_cast (Int.ofNat_le.mpr ((Nat.add_le_add_left hMulL _).trans hRegionL)).trans hSpace
  have hRp : (baseR : ℤ)+(r : ℤ)*width ≤ lim.word := by
    exact_mod_cast (Int.ofNat_le.mpr ((Nat.add_le_add_left hMulR _).trans hRegionR)).trans hSpace
  have hML := hLoadMask QL
  have hMR := hLoadMask QR
  change μ (masks+l) = (ml : ℤ) at hML
  change μ (masks+r) = (mr : ℤ) at hMR
  change μ (routeL+1) = (l : ℤ) at hMaskL
  change μ (routeR+1) = (r : ℤ) at hMaskR
  have hMaskL' : μ ((routeL : ℤ)+1).toNat = (l : ℤ) := by
    rwa [show ((routeL : ℤ)+1).toNat = routeL+1 by omega]
  have hMaskR' : μ ((routeR : ℤ)+1).toNat = (r : ℤ) := by
    rwa [show ((routeR : ℤ)+1).toNat = routeR+1 by omega]
  have hMl' : μ ((masks : ℤ)+(l : ℤ)).toNat = (ml : ℤ) := by
    rwa [← Nat.cast_add,Int.toNat_natCast]
  have hMr' : μ ((masks : ℤ)+(r : ℤ)).toNat = (mr : ℤ) := by
    rwa [← Nat.cast_add,Int.toNat_natCast]
  have hNonnegL : 0 ≤ (l : ℤ)*width := by positivity
  have hNonnegR : 0 ≤ (r : ℤ)*width := by positivity
  have hLp' : (baseL : ℤ)+(l : ℤ)*(2 : ℤ)^M ≤ lim.word := by
    simpa only [width,Nat.cast_pow,Nat.cast_ofNat] using hLp
  have hRp' : (baseR : ℤ)+(r : ℤ)*(2 : ℤ)^M ≤ lim.word := by
    simpa only [width,Nat.cast_pow,Nat.cast_ofNat] using hRp
  have hNonnegL' : 0 ≤ (l : ℤ)*(2 : ℤ)^M := by positivity
  have hNonnegR' : 0 ≤ (r : ℤ)*(2 : ℤ)^M := by positivity
  apply Meets.of_body he
  unfold selectorLowNativeCartesianMetaBody selectorLowNativeCartesianMetaTime
  light_set (bandL : ℤ) using hBandsL
  light_set (bandR : ℤ) using hBandsR
  light_set (l : ℤ) using hMaskL,hMaskL'
  light_set (r : ℤ) using hMaskR,hMaskR'
  light_set (ml : ℤ) using hML,hMl'
  light_set (mr : ℤ) using hMR,hMr'
  light_set (ptrL : ℤ) using hLptr,width,Nat.cast_add,Nat.cast_mul,Nat.cast_pow
  light_set (ptrR : ℤ) using hRptr,width,Nat.cast_add,Nat.cast_mul,Nat.cast_pow
  light_store dst (bandL : ℤ)
  light_store (dst+1) (bandR : ℤ) using Nat.cast_add
  light_store (dst+2) (ml : ℤ) using Nat.cast_add
  light_store (dst+3) (mr : ℤ) using Nat.cast_add
  light_store (dst+4) (ptrL : ℤ) using Nat.cast_add
  light_store (dst+5) (ptrR : ℤ) using Nat.cast_add
  light_set 0
  refine ⟨rfl,?_,?_⟩
  · intro i
    fin_cases i <;> simp [words,selectorLowNativeCartesianMetaWords,ml,mr]
  · intro z hz
    unfold Outside at hz
    have hNe (t : ℕ) (ht : t < 6) : z ≠ dst+t := by omega
    have h0 : z ≠ dst := by omega
    simp only [Function.update_of_ne h0,Function.update_of_ne (hNe 1 (by decide)),
      Function.update_of_ne (hNe 2 (by decide)),Function.update_of_ne (hNe 3 (by decide)),
      Function.update_of_ne (hNe 4 (by decide)),Function.update_of_ne (hNe 5 (by decide))]

/-- Write the existing six-word phase metadata from a decoded phase and
the adjacent pair of masks returned by the native catalog lookup. -/
def selectorLowNativeMaskPairMetaBody : Stmt :=
  .set 6 (M (v 0 +' k 2)) ;;
  .set 7 (M (v 0 +' k 3)) ;;
  .set 8 (M (v 0 +' k 4)) ;;
  .set 9 (M (v 1)) ;;
  .set 10 (M (v 1 +' k 1)) ;;
  .set 11 (v 2 +' v 7 *' v 4) ;;
  .set 12 (v 3 +' v 8 *' v 4) ;;
  .store (v 5) (v 6) ;;
  .store (v 5 +' k 1) (v 6) ;;
  .store (v 5 +' k 2) (v 9) ;;
  .store (v 5 +' k 3) (v 10) ;;
  .store (v 5 +' k 4) (v 11) ;;
  .store (v 5 +' k 5) (v 12) ;;
  .set 0 (k 0)

theorem selectorLowNativeMaskPairMeta_meets
    {lim : Limits} {P : Program} {μ : ℕ → ℤ}
    {d entry phase pair baseL baseR dst M band rankL rankR maskL maskR count : ℕ}
    (he : P[entry]? = some selectorLowNativeMaskPairMetaBody)
    (hPhase : phase+5 ≤ lim.space) (hPair : pair+2 ≤ lim.space)
    (hDst : dst+6 ≤ lim.space) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hRegionL : baseL+count*2^M ≤ lim.space)
    (hRegionR : baseR+count*2^M ≤ lim.space)
    (hL : rankL < count) (hR : rankR < count)
    (hBand : μ (phase+2) = (band : ℤ))
    (hRankL : μ (phase+3) = (rankL : ℤ)) (hRankR : μ (phase+4) = (rankR : ℤ))
    (hMaskL : μ pair = (maskL : ℤ)) (hMaskR : μ (pair+1) = (maskR : ℤ))
    (hBandWord : (band : ℤ) ≤ lim.word)
    (hMaskWordL : (maskL : ℤ) ≤ lim.word) (hMaskWordR : (maskR : ℤ) ≤ lim.word) :
    let ptrL := baseL+rankL*2^M
    let ptrR := baseR+rankR*2^M
    let words := selectorLowNativeCartesianMetaWords band band maskL maskR ptrL ptrR
    Meets lim P entry d [phase,pair,baseL,baseR,((2^M : ℕ) : ℤ),dst] μ 160
      (fun ret out => ret = 0 ∧ Seg out dst words ∧ SameOutside μ out dst 6) := by
  intro ptrL ptrR words
  let width := (2 : ℕ)^M
  have hWidth : width ≤ count*width := by
    simpa using Nat.mul_le_mul_right width (show 1 ≤ count by omega)
  have hCount : count ≤ count*width := by
    simpa using Nat.mul_le_mul_left count (Nat.succ_le_of_lt (show 0 < width by positivity))
  have hWidthWord : ((2^M : ℕ) : ℤ) ≤ lim.word := by
    change baseL+count*width ≤ lim.space at hRegionL
    change (width : ℤ) ≤ lim.word
    omega
  have hRankWordL : (rankL : ℤ) ≤ lim.word := by
    change baseL+count*width ≤ lim.space at hRegionL
    omega
  have hRankWordR : (rankR : ℤ) ≤ lim.word := by
    change baseR+count*width ≤ lim.space at hRegionR
    omega
  have hLp : (baseL : ℤ)+(rankL : ℤ)*(2 : ℤ)^M ≤ lim.word := by
    exact_mod_cast (Int.ofNat_le.mpr ((Nat.add_le_add_left
      (Nat.mul_le_mul_right (2^M) hL.le) _).trans hRegionL)).trans hSpace
  have hRp : (baseR : ℤ)+(rankR : ℤ)*(2 : ℤ)^M ≤ lim.word := by
    exact_mod_cast (Int.ofNat_le.mpr ((Nat.add_le_add_left
      (Nat.mul_le_mul_right (2^M) hR.le) _).trans hRegionR)).trans hSpace
  have hLpNat : (baseL : ℤ)+(rankL : ℤ)*((2^M : ℕ) : ℤ) ≤ lim.word := by
    simpa only [Nat.cast_pow,Nat.cast_ofNat] using hLp
  have hRpNat : (baseR : ℤ)+(rankR : ℤ)*((2^M : ℕ) : ℤ) ≤ lim.word := by
    simpa only [Nat.cast_pow,Nat.cast_ofNat] using hRp
  have hNonnegLNat : 0 ≤ (rankL : ℤ)*((2^M : ℕ) : ℤ) := by positivity
  have hNonnegRNat : 0 ≤ (rankR : ℤ)*((2^M : ℕ) : ℤ) := by positivity
  have hPtrL : (ptrL : ℤ) = (baseL : ℤ)+(rankL : ℤ)*((2^M : ℕ) : ℤ) := by
    dsimp [ptrL]
  have hPtrR : (ptrR : ℤ) = (baseR : ℤ)+(rankR : ℤ)*((2^M : ℕ) : ℤ) := by
    dsimp [ptrR]
  have hLoad (p j : ℕ) : ((p : ℤ)+j).toNat = p+j := by
    rw [← Nat.cast_add,Int.toNat_natCast]
  have hBand' : μ ((phase : ℤ)+2).toNat = (band : ℤ) := (congrArg μ (hLoad phase 2)).trans hBand
  have hRankL' : μ ((phase : ℤ)+3).toNat = (rankL : ℤ) := (congrArg μ (hLoad phase 3)).trans hRankL
  have hRankR' : μ ((phase : ℤ)+4).toNat = (rankR : ℤ) := (congrArg μ (hLoad phase 4)).trans hRankR
  have hMaskR' : μ ((pair : ℤ)+1).toNat = (maskR : ℤ) := (congrArg μ (hLoad pair 1)).trans hMaskR
  have hNonnegL : 0 ≤ (rankL : ℤ)*(2 : ℤ)^M := by positivity
  have hNonnegR : 0 ≤ (rankR : ℤ)*(2 : ℤ)^M := by positivity
  apply Meets.of_body he
  unfold selectorLowNativeMaskPairMetaBody
  light_set (band : ℤ) using hBand'
  light_set (rankL : ℤ) using hRankL'
  light_set (rankR : ℤ) using hRankR'
  light_set (maskL : ℤ) using hMaskL
  light_set (maskR : ℤ) using hMaskR'
  light_set (ptrL : ℤ) using hPtrL,hLpNat
  light_set (ptrR : ℤ) using hPtrR,hRpNat
  light_store dst (band : ℤ)
  light_store (dst+1) (band : ℤ) using Nat.cast_add
  light_store (dst+2) (maskL : ℤ) using Nat.cast_add
  light_store (dst+3) (maskR : ℤ) using Nat.cast_add
  light_store (dst+4) (ptrL : ℤ) using Nat.cast_add
  light_store (dst+5) (ptrR : ℤ) using Nat.cast_add
  light_set 0
  refine ⟨rfl,?_,?_⟩
  · intro j hj
    have hj' : j < 6 := by simpa [words,selectorLowNativeCartesianMetaWords] using hj
    interval_cases j <;> simp [words,selectorLowNativeCartesianMetaWords]
  · intro z hz
    unfold Outside at hz
    have hNe (j : ℕ) (hj : j < 6) : z ≠ dst+j := by omega
    have h0 : z ≠ dst := by omega
    simp only [Function.update_of_ne h0,Function.update_of_ne (hNe 1 (by decide)),
      Function.update_of_ne (hNe 2 (by decide)),Function.update_of_ne (hNe 3 (by decide)),
      Function.update_of_ne (hNe 4 (by decide)),Function.update_of_ne (hNe 5 (by decide))]

/-- Install the source-gated reader pointers in the native phase metadata.
The active side is indexed later by source-mask rank. The opposite side
uses the constant row for the current translation ordinal. -/
def selectorLowSourceGatedMetaPointersBody (right : Bool) : Stmt :=
  .set 5 (v 3 +' v 4 *' v 1) ;;
  .store (v 0 +' k 4) (if right then v 5 else v 2) ;;
  .store (v 0 +' k 5) (if right then v 2 else v 5) ;;
  .set 0 (k 0)

theorem selectorLowSourceGatedMetaPointers_meets
    {lim : Limits} {P : Program} {d entry dst width active constant shift : ℕ}
    {μ : ℕ → ℤ} (right : Bool)
    (he : P[entry]? = some (selectorLowSourceGatedMetaPointersBody right))
    (hDst : dst+6 ≤ lim.space) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (_hActive : active ≤ lim.space) (hConstant : constant+shift*width ≤ lim.space) :
    Meets lim P entry d [dst,width,active,constant,shift] μ 48
      (fun ret out => ret = 0 ∧
        out (dst+4) = ((if right then constant+shift*width else active : ℕ) : ℤ) ∧
        out (dst+5) = ((if right then active else constant+shift*width : ℕ) : ℤ) ∧
        SameOutside μ out (dst+4) 2) := by
  have hRow : (constant : ℤ)+(shift : ℤ)*(width : ℤ) ≤ lim.word :=
    (by exact_mod_cast hConstant : (constant : ℤ)+(shift : ℤ)*(width : ℤ) ≤ lim.space).trans hSpace
  have hProd : 0 ≤ (shift : ℤ)*(width : ℤ) := by positivity
  have hRowCast : ((constant+shift*width : ℕ) : ℤ) =
      (constant : ℤ)+(shift : ℤ)*(width : ℤ) := by push_cast; rfl
  apply Meets.of_body he
  cases right <;> unfold selectorLowSourceGatedMetaPointersBody
  all_goals light_set ((constant+shift*width : ℕ) : ℤ) using hRowCast,hRow
  · light_store (dst+4) (active : ℤ) using Nat.cast_add
    light_store (dst+5) ((constant+shift*width : ℕ) : ℤ) using Nat.cast_add
    light_set 0
    refine ⟨rfl,?_,by simp,?_⟩
    · simp
    · intro z hz
      unfold Outside at hz
      simp [Function.update_of_ne (show z ≠ dst+4 by omega),
        Function.update_of_ne (show z ≠ dst+5 by omega)]
  · light_store (dst+4) ((constant+shift*width : ℕ) : ℤ) using Nat.cast_add
    light_store (dst+5) (active : ℤ) using Nat.cast_add
    light_set 0
    refine ⟨rfl,?_,by simp,?_⟩
    · simp
    · intro z hz
      unfold Outside at hz
      simp [Function.update_of_ne (show z ≠ dst+4 by omega),
        Function.update_of_ne (show z ≠ dst+5 by omega)]

/-- The pointer patch preserves the bands and masks consumed by reader-context setup. -/
theorem selectorLowSourceGatedMetaPointers_segment
    {μ out : ℕ → ℤ} {dst width active constant shift bandL bandR maskL maskR oldL oldR : ℕ}
    (right : Bool)
    (hBefore : Seg μ dst (selectorLowNativeCartesianMetaWords bandL bandR maskL maskR oldL oldR))
    (hL : out (dst+4) = ((if right then constant+shift*width else active : ℕ) : ℤ))
    (hR : out (dst+5) = ((if right then active else constant+shift*width : ℕ) : ℤ))
    (hFrame : SameOutside μ out (dst+4) 2) :
    Seg out dst (selectorLowNativeCartesianMetaWords bandL bandR maskL maskR
      (if right then constant+shift*width else active)
      (if right then active else constant+shift*width)) := by
  intro j hj
  have hj' : j < 6 := by simpa [selectorLowNativeCartesianMetaWords] using hj
  have hKeep (j : ℕ) (hj : j < 4) : out (dst+j) = μ (dst+j) :=
    hFrame _ (Or.inl (by omega))
  interval_cases j
  all_goals first
    | exact hL
    | exact hR
    | rw [hKeep _ (by decide)]; exact hBefore _ (by simp [selectorLowNativeCartesianMetaWords])

end APSPResearch

end

/-! ### merged from `SelectorLowNativeReaderContext` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

/-- The low phase supplies geometry, pointers and the two enumerated
translation ordinals. Only the band and the two per-mask table bases
are read from the six-word projection of the native routes. -/
def selectorLowNativeReaderContextInputs
    (ctx natives normal opposite M k maskCtx gamma xi bandWidth route arena blocks block
      bands stride lookupCtx routeCtx shiftTableL shiftTableR powers i j routeFr decodePowers bits : ℕ)
    (right : Bool) : List ℤ :=
  [ctx,natives,normal,opposite,M,k,((M+k : ℕ) : ℤ),((4^k : ℕ) : ℤ),((2^k : ℕ) : ℤ),
    ((2^M : ℕ) : ℤ),maskCtx,gamma,xi,bandWidth,route,arena,walshLocatorBitWord right,
    blocks,block,bands,stride,lookupCtx,routeCtx,shiftTableL,shiftTableR,powers,i,j,routeFr,
    decodePowers,bits]

private def selectorLowNativeReaderContextExprs : List Expr :=
  [v 2,v 6,v 10,v 12,v 3,v 5,M (v 1 +' v 16),v 13,
    v 7,v 8,v 14,v 15,v 16,v 17,v 18,v 19,v 20,v 7,v 8,k 0,k 0,v 21,v 13,v 11,
    v 12,v 2,v 3,v 4,v 5,v 6,v 9,v 16,v 22,v 23,v 24,v 25,M (v 1 +' k 4),
    M (v 1 +' k 5),v 26,v 27,v 28,v 29,v 30]

def selectorLowNativeReaderContextBody (pWrite : ℕ) : Stmt :=
  .call pWrite (v 0 :: selectorLowNativeReaderContextExprs) 0

def selectorLowNativeReaderContextTime : ℕ := 290

theorem selectorLowNativeReaderContext_meets
    {lim : Limits} {P : Program} {d entry pWrite ctx natives normal opposite M k maskCtx
      gamma xi bandWidth route arena blocks block bands stride lookupCtx routeCtx
      shiftTableL shiftTableR powers i j routeFr decodePowers bits bandL bandR maskL maskR ptrL ptrR : ℕ}
    {μ : ℕ → ℤ} (right : Bool)
    (he : P[entry]? = some (selectorLowNativeReaderContextBody pWrite))
    (hWrite : P[pWrite]? = some walshLocatorPhysicalContextWriteBody)
    (hDepth : d < lim.depth)
    (hDst : ctx+43 ≤ lim.space) (hMeta : natives+6 ≤ lim.space)
    (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hLoad : ∀ j : Fin 6, μ (natives+j.val) =
      (selectorLowNativeCartesianMetaWords bandL bandR maskL maskR ptrL ptrR)[j.val]'(by
        simpa only [selectorLowNativeCartesianMetaWords,List.length_cons,List.length_nil] using j.isLt))
    (hBandL : (bandL : ℤ) ≤ lim.word) (hBandR : (bandR : ℤ) ≤ lim.word)
    (hPtrL : (ptrL : ℤ) ≤ lim.word) (hPtrR : (ptrR : ℤ) ≤ lim.word)
    (hInputFit : ∀ z ∈ selectorLowNativeReaderContextInputs ctx natives normal opposite M k
      maskCtx gamma xi bandWidth route arena blocks block bands stride lookupCtx routeCtx
      shiftTableL shiftTableR powers i j routeFr decodePowers bits right, |z| ≤ lim.word) :
    let args := walshLocatorPhysicalArgs normal opposite M k maskCtx gamma xi
      (if right then bandR else bandL) bandWidth route arena right.toNat blocks block bands stride
      lookupCtx routeCtx shiftTableL shiftTableR powers ptrL ptrR i j routeFr decodePowers bits right
    Meets lim P entry d (selectorLowNativeReaderContextInputs ctx natives normal opposite M k
      maskCtx gamma xi bandWidth route arena blocks block bands stride lookupCtx routeCtx
      shiftTableL shiftTableR powers i j routeFr decodePowers bits right) μ selectorLowNativeReaderContextTime
      (fun _ out => Seg out ctx args ∧ SameOutside μ out ctx 43) := by
  intro args
  let loc := selectorLowNativeReaderContextInputs ctx natives normal opposite M k
    maskCtx gamma xi bandWidth route arena blocks block bands stride lookupCtx routeCtx
    shiftTableL shiftTableR powers i j routeFr decodePowers bits right
  let st := State.mk (frame loc) μ
  have hWord0 : 0 ≤ lim.word := by omega
  have hVar (i : ℕ) : (v i).Safe lim st ∧ |(v i).val st| ≤ lim.word := by
    refine ⟨trivial,?_⟩
    change |frame loc i| ≤ lim.word
    unfold frame
    rw [List.getD_eq_getElem?_getD]
    cases hi : loc[i]? with
    | none => simpa using hWord0
    | some x =>
      simp only [Option.getD_some]
      have hx := List.mem_of_getElem? hi
      exact hInputFit x hx
  have h0 : μ natives = (bandL : ℤ) := by
    simpa [selectorLowNativeCartesianMetaWords] using hLoad ⟨0,by decide⟩
  have h1 : μ (natives+1) = (bandR : ℤ) := hLoad ⟨1,by decide⟩
  have h4 : μ (natives+4) = (ptrL : ℤ) := hLoad ⟨4,by decide⟩
  have h5 : μ (natives+5) = (ptrR : ℤ) := hLoad ⟨5,by decide⟩
  have hz1 : ((natives : ℤ)+1).toNat = natives+1 := by omega
  have hz4 : ((natives : ℤ)+4).toNat = natives+4 := by omega
  have hz5 : ((natives : ℤ)+5).toNat = natives+5 := by omega
  have hReadBand : (Expr.load (v 1 +' v 16)).Safe lim st ∧
      |(Expr.load (v 1 +' v 16)).val st| ≤ lim.word := by
    cases right <;> light_side [st,loc,selectorLowNativeReaderContextInputs,walshLocatorBitWord,
      h0,h1,hz1]
  have hReadL : (Expr.load (v 1 +' Expr.const 4)).Safe lim st ∧
      |(Expr.load (v 1 +' Expr.const 4)).val st| ≤ lim.word := by
    light_side [st,loc,selectorLowNativeReaderContextInputs,h4,hz4]
  have hReadR : (Expr.load (v 1 +' Expr.const 5)).Safe lim st ∧
      |(Expr.load (v 1 +' Expr.const 5)).val st| ≤ lim.word := by
    light_side [st,loc,selectorLowNativeReaderContextInputs,h5,hz5]
  have hConst : (Expr.const 0).Safe lim st ∧ |(Expr.const 0).val st| ≤ lim.word := by
    simp [Expr.Safe,Expr.val,hWord0]
  have hSafe : ∀ e ∈ v 0 :: selectorLowNativeReaderContextExprs, e.Safe lim st ∧ |e.val st| ≤ lim.word := by
    intro e he'
    simp only [selectorLowNativeReaderContextExprs,List.mem_cons,List.not_mem_nil,or_false] at he'
    rcases he' with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      first | exact hVar _ | exact hConst | exact hReadBand | exact hReadL | exact hReadR
  have hArgs : (v 0 :: selectorLowNativeReaderContextExprs).map (fun e => e.val st) =
      (ctx : ℤ)::args := by
    cases right <;> simp [args,st,loc,selectorLowNativeReaderContextInputs,selectorLowNativeReaderContextExprs,
      walshLocatorPhysicalArgs,walshLocatorBitWord,Expr.val,Op.eval,h0,h1,h4,h5,hz1,hz4,hz5]
  have hFits : ∀ x ∈ args, |x| ≤ lim.word := by
    intro x hx
    have hx' : x ∈ (v 0 :: selectorLowNativeReaderContextExprs).map (fun e => e.val st) := by
      rw [hArgs]
      exact List.mem_cons_of_mem _ hx
    obtain ⟨e,he',rfl⟩ := List.mem_map.mp hx'
    exact (hSafe e he').2
  have hRun := walshLocatorPhysicalContextWrite_meets (d := d+1) args (by rfl)
    hWrite hDst hSpace hFits (μ := μ)
  apply Meets.of_body he
  unfold selectorLowNativeReaderContextBody selectorLowNativeReaderContextTime
  refine Ends.callTo hRun (fun _ _ h => h) ⟨fun e hm => (hSafe e hm).1,hArgs⟩ hDepth ?_
  decide +kernel

end APSPResearch

end

/-! ### merged from `SelectorLowNativeReaderSetup` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

/-- Project the native routes once. Then materialize the reader context
for a chosen side of the current block and translation pair. -/
def selectorLowNativeReaderSetupBody (pNative pContext : ℕ) : Stmt :=
  .call pNative ([31,32,33,34,35,9,1].map v) 36 ;;
  .call pContext ((List.range 31).map v) 0

def selectorLowNativeReaderSetupTime : ℕ :=
  selectorLowNativeCartesianMetaTime+selectorLowNativeReaderContextTime+60

theorem selectorLowNativeReaderSetup_meets
    {lim : Limits} {P : Program}
    {d entry pNative pContext pWrite ctx natives normal opposite M k maskCtx
      gamma xi bandWidth route arena blocks block bands stride lookupCtx routeCtx
      shiftTableL shiftTableR powers i j routeFr decodePowers bits bandL bandR
      routeL routeR masks baseL baseR : ℕ} {μ : ℕ → ℤ}
    (good : Finset (WalshBandBlock M k)) (QL QR : ↥good) (right : Bool)
    (he : P[entry]? = some (selectorLowNativeReaderSetupBody pNative pContext))
    (hNative : P[pNative]? = some selectorLowNativeCartesianMetaBody)
    (hContext : P[pContext]? = some (selectorLowNativeReaderContextBody pWrite))
    (hWrite : P[pWrite]? = some walshLocatorPhysicalContextWriteBody)
    (hDepth : d+1 < lim.depth)
    (hDst : ctx+43 ≤ lim.space) (hMeta : natives+6 ≤ lim.space)
    (hApart : Apart natives 6 ctx 43) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hRouteL : routeL+2 ≤ lim.space) (hRouteR : routeR+2 ≤ lim.space)
    (hMaskRegion : masks+good.card ≤ lim.space)
    (hRegionL : baseL+good.card*2^M ≤ lim.space)
    (hRegionR : baseR+good.card*2^M ≤ lim.space)
    (hBandsL : μ routeL = (bandL : ℤ)) (hBandsR : μ routeR = (bandR : ℤ))
    (hFitL : (bandL : ℤ) ≤ lim.word) (hFitR : (bandR : ℤ) ≤ lim.word)
    (hMaskL : μ (routeL+1) = ((selectorPhysicalGoodRank good QL).val : ℤ))
    (hMaskR : μ (routeR+1) = ((selectorPhysicalGoodRank good QR).val : ℤ))
    (hLoadMask : ∀ Q : ↥good, μ (masks+(selectorPhysicalGoodRank good Q).val) =
      (selectorPhysicalGoodMask Q.val : ℤ))
    (hWord : ((2^(M+k) : ℕ) : ℤ) ≤ lim.word)
    (hInputFit : ∀ z ∈ selectorLowNativeReaderContextInputs ctx natives normal opposite M k
      maskCtx gamma xi bandWidth route arena blocks block bands stride lookupCtx routeCtx
      shiftTableL shiftTableR powers i j routeFr decodePowers bits right, |z| ≤ lim.word) :
    let ptrL := baseL+(selectorPhysicalGoodRank good QL).val*2^M
    let ptrR := baseR+(selectorPhysicalGoodRank good QR).val*2^M
    let args := walshLocatorPhysicalArgs normal opposite M k maskCtx gamma xi
      (if right then bandR else bandL) bandWidth route arena right.toNat blocks block bands stride
      lookupCtx routeCtx shiftTableL shiftTableR powers ptrL ptrR i j routeFr decodePowers bits right
    let loc := selectorLowNativeReaderContextInputs ctx natives normal opposite M k
      maskCtx gamma xi bandWidth route arena blocks block bands stride lookupCtx routeCtx
      shiftTableL shiftTableR powers i j routeFr decodePowers bits right
    Meets lim P entry d (loc ++ ([routeL,routeR,masks,baseL,baseR] : List ℤ))
      μ selectorLowNativeReaderSetupTime (fun _ out =>
        Seg out ctx args ∧
        out (natives+2) = (selectorPhysicalGoodMask QL.val : ℤ) ∧
        out (natives+3) = (selectorPhysicalGoodMask QR.val : ℤ) ∧
        ∀ z, Outside natives 6 z → Outside ctx 43 z → out z = μ z) := by
  intro ptrL ptrR args loc
  let extra : List ℤ := [routeL,routeR,masks,baseL,baseR]
  have hLoc : loc.length = 31 := rfl
  let σ := State.mk (frame (loc++extra)) μ
  have hFirst := selectorLowNativeCartesianMeta_meets (d := d+1) good QL QR hNative
    hRouteL hRouteR hMeta hSpace hMaskRegion hRegionL hRegionR hBandsL hBandsR
    hFitL hFitR hMaskL hMaskR hLoadMask hWord
  have hPL : (ptrL : ℤ) ≤ lim.word := by
    have hle := Nat.mul_le_mul_right (2^M) (selectorPhysicalGoodRank good QL).isLt.le
    exact (Int.ofNat_le.mpr ((Nat.add_le_add_left hle _).trans hRegionL)).trans hSpace
  have hPR : (ptrR : ℤ) ≤ lim.word := by
    have hle := Nat.mul_le_mul_right (2^M) (selectorPhysicalGoodRank good QR).isLt.le
    exact (Int.ofNat_le.mpr ((Nat.add_le_add_left hle _).trans hRegionR)).trans hSpace
  have hFr (j : ℕ) (hj : j < 31) : frame (loc++extra) j = frame loc j := by
    have hj' : j < loc.length := by omega
    simp [frame,List.getD_eq_getElem?_getD,List.getElem?_append,hj']
  have hExt (j : ℕ) : frame (loc++extra) (31+j) = frame extra j := by
    simp [frame,List.getD_eq_getElem?_getD,List.getElem?_append,hLoc,
      show ¬ 31+j < 31 by omega]
  have hNArgs : ([31,32,33,34,35,9,1].map v).map (fun e => e.val σ) =
      ([routeL,routeR,masks,baseL,baseR,((2^M : ℕ) : ℤ),natives] : List ℤ) := by
    simp only [σ,Expr.val,List.map_cons,List.map_nil]
    rw [show (32 : ℕ) = 31+1 by decide,show (33 : ℕ) = 31+2 by decide,
      show (34 : ℕ) = 31+3 by decide,show (35 : ℕ) = 31+4 by decide,
      show (31 : ℕ) = 31+0 by decide]
    simp only [hExt,hFr 9 (by decide),hFr 1 (by decide)]
    rfl
  apply Meets.of_body he
  unfold selectorLowNativeReaderSetupBody selectorLowNativeReaderSetupTime
  refine Ends.callToThen hFirst ?_ ?_ (by omega) (by light_time)
  · intro ret mid ⟨_,hLoad,hFrame⟩
    have hSecond := selectorLowNativeReaderContext_meets (d := d+1) (μ := mid)
      right hContext hWrite (by omega) hDst hMeta hSpace hLoad hFitL hFitR hPL hPR hInputFit
    have hCost : ((List.range 31).map (Expr.cost ∘ v)).sum = 31 := by decide +kernel
    refine Ends.callTo hSecond ?_ ?_ (by omega) ?_
    · intro _ out ⟨hContextSeg,hFrameOut⟩
      have hOutside (x : ℕ) (hx : x < 6) : Outside ctx 43 (natives+x) := by
        unfold Outside
        unfold Apart at hApart
        omega
      refine ⟨hContextSeg,?_,?_,fun z hz₁ hz₂ => (hFrameOut z hz₂).trans (hFrame z hz₁)⟩
      · exact (hFrameOut _ (hOutside 2 (by decide))).trans (hLoad ⟨2,by decide⟩)
      · exact (hFrameOut _ (hOutside 3 (by decide))).trans (hLoad ⟨3,by decide⟩)
    · constructor
      · intro e he
        obtain ⟨j,_,rfl⟩ := List.mem_map.mp he
        trivial
      · rw [List.map_map]
        change (List.range 31).map (frame (setLocal (loc++extra) 36 ret)) = loc
        have hVal (j : ℕ) (hj : j < 31) :
            frame (setLocal (loc++extra) 36 ret) j = frame loc j := by
          rw [frame_setLocal,if_neg (show j ≠ 36 by omega),hFr j hj]
        calc
          _ = (List.range 31).map (frame loc) := by
            apply List.map_congr_left
            intro j hj
            exact hVal j (List.mem_range.mp hj)
          _ = loc := by
            apply List.ext_getElem
            · simp [hLoc]
            · intro j _ hj
              rw [List.getElem_map,List.getElem_range]
              simp only [frame,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj,Option.getD_some]
    · simp only [List.map_map,hCost]
      decide +kernel
  · constructor
    · intro e he
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp he
      trivial
    · exact hNArgs

/-- Patch the phase metadata using the inactive side's translation ordinal,
then materialize the source-gated reader context. -/
def selectorLowSourceGatedReaderSetupBody (pPatch pContext : ℕ) (right : Bool) : Stmt :=
  .call pPatch ([1,9,31,32,if right then 26 else 27].map v) 33 ;;
  .call pContext ((List.range 31).map v) 0

def selectorLowSourceGatedReaderSetupTime : ℕ :=
  48 + selectorLowNativeReaderContextTime + 60

theorem selectorLowSourceGatedReaderSetup_meets
    {lim : Limits} {P : Program}
    {d entry pPatch pContext pWrite ctx natives normal opposite M k maskCtx
      gamma xi bandWidth route arena blocks block bands stride lookupCtx routeCtx
      shiftTableL shiftTableR powers i j routeFr decodePowers bits bandL bandR
      active constant maskL maskR oldL oldR : ℕ} {μ : ℕ → ℤ}
    (right : Bool)
    (he : P[entry]? = some (selectorLowSourceGatedReaderSetupBody pPatch pContext right))
    (hPatch : P[pPatch]? = some (selectorLowSourceGatedMetaPointersBody right))
    (hContext : P[pContext]? = some (selectorLowNativeReaderContextBody pWrite))
    (hWrite : P[pWrite]? = some walshLocatorPhysicalContextWriteBody)
    (hDepth : d+1 < lim.depth)
    (hDst : ctx+43 ≤ lim.space) (hMeta : natives+6 ≤ lim.space)
    (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hBefore : Seg μ natives (selectorLowNativeCartesianMetaWords bandL bandR maskL maskR oldL oldR))
    (hBandL : (bandL : ℤ) ≤ lim.word) (hBandR : (bandR : ℤ) ≤ lim.word)
    (hActive : active ≤ lim.space)
    (hConstant : constant+(if right then i else j)*2^M ≤ lim.space)
    (hInputFit : ∀ z ∈ selectorLowNativeReaderContextInputs ctx natives normal opposite M k
      maskCtx gamma xi bandWidth route arena blocks block bands stride lookupCtx routeCtx
      shiftTableL shiftTableR powers i j routeFr decodePowers bits right, |z| ≤ lim.word) :
    let row := constant+(if right then i else j)*2^M
    let ptrL := if right then row else active
    let ptrR := if right then active else row
    let args := walshLocatorPhysicalArgs normal opposite M k maskCtx gamma xi
      (if right then bandR else bandL) bandWidth route arena right.toNat blocks block bands stride
      lookupCtx routeCtx shiftTableL shiftTableR powers ptrL ptrR i j routeFr decodePowers bits right
    let loc := selectorLowNativeReaderContextInputs ctx natives normal opposite M k
      maskCtx gamma xi bandWidth route arena blocks block bands stride lookupCtx routeCtx
      shiftTableL shiftTableR powers i j routeFr decodePowers bits right
    Meets lim P entry d (loc ++ ([active,constant] : List ℤ))
      μ selectorLowSourceGatedReaderSetupTime (fun _ out =>
        Seg out ctx args ∧ ∀ z, Outside (natives+4) 2 z → Outside ctx 43 z → out z = μ z) := by
  intro row ptrL ptrR args loc
  let extra : List ℤ := [active,constant]
  have hLoc : loc.length = 31 := rfl
  let σ := State.mk (frame (loc++extra)) μ
  have hFirst := selectorLowSourceGatedMetaPointers_meets (d := d+1) (μ := μ)
    right hPatch hMeta hSpace hActive hConstant
  have hPL : (ptrL : ℤ) ≤ lim.word := by
    have h : ptrL ≤ lim.space := by cases right <;> simpa [ptrL,row] using (by assumption : _)
    exact (Int.ofNat_le.mpr h).trans hSpace
  have hPR : (ptrR : ℤ) ≤ lim.word := by
    have h : ptrR ≤ lim.space := by cases right <;> simpa [ptrR,row] using (by assumption : _)
    exact (Int.ofNat_le.mpr h).trans hSpace
  have hFr (z : ℕ) (hz : z < 31) : frame (loc++extra) z = frame loc z := by
    have hz' : z < loc.length := by omega
    simp [frame,List.getD_eq_getElem?_getD,List.getElem?_append,hz']
  have hPatchArgs : ([1,9,31,32,if right then 26 else 27].map v).map (fun e => e.val σ) =
      ([natives,((2^M : ℕ) : ℤ),active,constant,(if right then i else j : ℕ)] : List ℤ) := by
    cases right <;> rfl
  apply Meets.of_body he
  unfold selectorLowSourceGatedReaderSetupBody selectorLowSourceGatedReaderSetupTime
  refine Ends.callToThen hFirst ?_ ?_ (by omega) ?_
  · intro ret mid ⟨_,hL,hR,hFrame⟩
    have hSeg := selectorLowSourceGatedMetaPointers_segment right hBefore hL hR hFrame
    have hLoad (z : Fin 6) := hSeg z.val (by simpa [selectorLowNativeCartesianMetaWords] using z.isLt)
    have hSecond := selectorLowNativeReaderContext_meets (d := d+1) (μ := mid)
      right hContext hWrite (by omega) hDst hMeta hSpace hLoad hBandL hBandR hPL hPR hInputFit
    refine Ends.callTo hSecond ?_ ?_ (by omega) ?_
    · intro _ out ⟨hContextSeg,hFrameOut⟩
      exact ⟨hContextSeg,fun z hz₁ hz₂ => (hFrameOut z hz₂).trans (hFrame z hz₁)⟩
    · constructor
      · intro e he
        obtain ⟨z,_,rfl⟩ := List.mem_map.mp he
        trivial
      · rw [List.map_map]
        change (List.range 31).map (frame (setLocal (loc++extra) 33 ret)) = loc
        calc
          _ = (List.range 31).map (frame loc) := by
            apply List.map_congr_left
            intro z hz
            have hz' := List.mem_range.mp hz
            rw [frame_setLocal,if_neg (show z ≠ 33 by omega),hFr z hz']
          _ = loc := by
            apply List.ext_getElem
            · simp [hLoc]
            · intro z _ hz
              rw [List.getElem_map,List.getElem_range]
              simp only [frame,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hz,Option.getD_some]
    · simp only [List.map_map]
      cases right <;> decide +kernel
  · exact ⟨by
      intro e he
      obtain ⟨z,_,rfl⟩ := List.mem_map.mp he
      trivial,hPatchArgs⟩
  · cases right <;> decide +kernel

end APSPResearch

end

/-! ### merged from `SelectorLowNativeRoutePair` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light APSP.PriceCertificate

/-- Decode the two native endpoint ranks with the physical sorted-band
router. Each result carries the band, actual sorted mask index and both
ordinary labels in the router's existing order. -/
def selectorLowNativeRoutePairBody (pRoute : ℕ) : Stmt :=
  .call pRoute [v 0,v 2,v 3,v 4,v 5,v 6,v 7] 9 ;;
  .call pRoute [v 1,v 2,v 3,v 4,v 5,v 6,v 8] 0 ;;
  .set 0 (k 0)

def selectorLowNativeRoutePairTime (rankL rankR width labels bits : ℕ) : ℕ :=
  selectorBandRouteTime rankL width labels bits+selectorBandRouteTime rankR width labels bits+65

noncomputable def selectorLowNativeRouteSuffix {M k : ℕ}
    (good : Finset (WalshBandBlock M k)) (hw : 0 < selectorPhysicalBandWidth good) (rank : ℕ) :
    SelectorPhysicalSuffix good :=
  (selectorPhysicalSortedSuffixRank good).symm
    ⟨rank%selectorPhysicalBandWidth good,Nat.mod_lt _ hw⟩

noncomputable def selectorLowNativeRouteWords {M k : ℕ}
    (good : Finset (WalshBandBlock M k)) (hw : 0 < selectorPhysicalBandWidth good) (rank : ℕ) : List ℤ :=
  let suffix := selectorLowNativeRouteSuffix good hw rank
  [((rank/selectorPhysicalBandWidth good : ℕ) : ℤ),
    (selectorPhysicalGoodRank good suffix.1).val,
    (walshWordIndex k suffix.2.1).val,(walshWordIndex k suffix.2.2).val]

theorem selectorLowNativeRoutePair_meets
    {lim : Limits} {P : Program}
    {d entry pRoute pDivmod pMod pQuot M k rankL rankR V fr powers bits routeL routeR : ℕ}
    {μ : ℕ → ℤ}
    (good : Finset (WalshBandBlock M k)) (hw : 0 < selectorPhysicalBandWidth good)
    (he : P[entry]? = some (selectorLowNativeRoutePairBody pRoute))
    (hRoute : P[pRoute]? = some (selectorBandRouteBody pDivmod))
    (hDiv : P[pDivmod]? = some (selectorNatDivmodBody pMod pQuot))
    (hm : P[pMod]? = some emodBody) (hq : P[pQuot]? = some exactQuotientBody)
    (hDepth : d+2 < lim.depth)
    (hWidth : Emod.Pre lim (selectorPhysicalBandWidth good) V fr)
    (hLabels : Emod.Pre lim (2^k) V fr)
    (hrankL : rankL ≤ V) (hrankR : rankR ≤ V)
    (hbitsL : rankL < 2^bits) (hbitsR : rankR < 2^bits)
    (hmaxW : (selectorPhysicalBandWidth good : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hmaxL : (2 : ℤ)^k*(2 : ℤ)^bits ≤ lim.word)
    (hpow : Seg μ powers (powList 2 bits)) (hregion : powers+bits ≤ fr)
    (hDstL : routeL+4 ≤ fr) (hDstR : routeR+4 ≤ fr)
    (hSepL : Apart powers bits routeL 4) (hSepR : Apart powers bits routeR 4)
    (hSep : Apart routeL 4 routeR 4) :
    Meets lim P entry d
      [rankL,rankR,selectorPhysicalBandWidth good,((2^k : ℕ) : ℤ),fr,powers,bits,routeL,routeR]
      μ (selectorLowNativeRoutePairTime rankL rankR (selectorPhysicalBandWidth good) (2^k) bits)
      (fun ret out => ret = 0 ∧
        Seg out routeL (selectorLowNativeRouteWords good hw rankL) ∧
        Seg out routeR (selectorLowNativeRouteWords good hw rankR) ∧
        ∀ z < fr, Outside routeL 4 z → Outside routeR 4 z → out z = μ z) := by
  have hFree := hWidth.free
  have hSpace := hWidth.space
  have hWord := hWidth.word
  have hWordL := hLabels.word
  have hPos : (0 : ℤ) ≤ ((2^k : ℕ) : ℤ) := by positivity
  have hRunL := selectorBandRoute_sorted_meets (d := d+1) good hw hRoute hDiv hm hq
    (by omega) hWidth hLabels hrankL hbitsL hmaxW hmaxL hpow hregion hDstL hSepL
  apply Meets.of_body he
  unfold selectorLowNativeRoutePairBody selectorLowNativeRoutePairTime
  light_call hRunL with ret mem hPost
  obtain ⟨hbL,hqL,hnL,hfL,hKeepL⟩ := hPost
  have hpow' : Seg mem powers (powList 2 bits) := by
    apply hpow.congr
    intro j hj
    rw [length_powList] at hj
    apply hKeepL _ (by omega)
    unfold Outside
    unfold Apart at hSepL
    omega
  have hRunR := selectorBandRoute_sorted_meets (d := d+1) good hw hRoute hDiv hm hq
    (by omega) hWidth hLabels hrankR hbitsR hmaxW hmaxL hpow' hregion hDstR hSepR
  light_call hRunR with ret out hPost
  obtain ⟨hbR,hqR,hnR,hfR,hKeepR⟩ := hPost
  light_set 0
  have hL (j : ℕ) (hj : j < 4) : out (routeL+j) = mem (routeL+j) := by
    apply hKeepR _ (by omega)
    unfold Outside
    unfold Apart at hSep
    omega
  refine ⟨rfl,?_,?_,fun z hz hzl hzr => (hKeepR z hz hzr).trans (hKeepL z hz hzl)⟩
  · intro j hj
    have hj' : j < 4 := hj
    change out (routeL+j) = _
    rw [hL j hj']
    interval_cases j
    · exact hbL
    · exact hqL
    · exact hnL
    · exact hfL
  · intro j hj
    have hj' : j < 4 := hj
    interval_cases j
    · exact hbR
    · exact hqR
    · exact hnR
    · exact hfR

end APSPResearch

end

/-! ### merged from `SelectorLowBuiltCartesianInput` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light ThreeSumApsp APSP.PriceCertificate

/-- The shared-context input uses the existing private-transform entry
with a Cartesian cell job in its dense sweep. -/
structure SelectorLowCartesianInputCode (P : Program) (entry : ℕ) where
  read : ℕ
  transform : ℕ
  job : ℕ
  operand : ℕ
  pow : ℕ
  driver : ℕ
  layer : ℕ
  stage : ℕ
  hEntry : P[entry]? = some (selectorLowPrivateInputBody read transform)
  hRead : P[read]? = some (walshDenseSweepBody job)
  hJob : P[job]? = some (selectorLowOperandRowJobBody operand)
  hTransform : P[transform]? = some (selectorLowPrivateInitBody pow driver)
  hPow : P[pow]? = some powTableBody
  hDriver : P[driver]? = some (selectorLowPrivateDriverBody layer)
  hLayer : P[layer]? = some (selectorLowPrivateLayerBody stage)
  hStage : P[stage]? = some selectorLowPrivateStageBody

/-- Supply the actual private-input contract using one shared context
for each base-four row. Each Cartesian cell reader may use scratch above
the protected prefix. -/
theorem selectorLowBuiltCartesianInput_meets {lim : Limits} {P : Program}
    {d pInput M k context base stride a : ℕ} {μ : ℕ → ℤ}
    (inputCode : SelectorLowCartesianInputCode P pInput)
    (raw : AlignedRawHalf M k → ℤ) (opposite : Fin M → Fin 3) (keep : ℕ → Prop)
    (L : SelectorLowPackedRootLayout lim M k context base stride
      (selectorLowGeneratedContextKeep keep context (4^k*3^k)) raw opposite)
    (fuel : ℕ → ℕ)
    (hDepth : d+9 < lim.depth)
    (hSrc : L.src+4^M ≤ L.fr) (hDst : L.dst+4^M ≤ L.fr) (hPow : L.powers+M ≤ L.fr)
    (hRoute : (selectorLowPrivateBuffers L.rsrc L.rdst M).1+3^M ≤ L.fr)
    (hFr : L.fr ≤ lim.space) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hSep : Apart L.src (4^M) L.dst (4^M))
    (hSP : Apart L.src (4^M) L.powers M) (hDP : Apart L.dst (4^M) L.powers M)
    (hRS : Apart (selectorLowPrivateBuffers L.rsrc L.rdst M).1 (3^M) L.src (4^M))
    (hRD : Apart (selectorLowPrivateBuffers L.rsrc L.rdst M).1 (3^M) L.dst (4^M))
    (hRP : Apart (selectorLowPrivateBuffers L.rsrc L.rdst M).1 (3^M) L.powers M)
    (hCtx : ∀ a < 4^k*3^k, L.descriptors a+18 ≤ L.fr)
    (hCtxSep : ∀ a < 4^k*3^k, Apart (L.descriptors a) 18 L.src (4^M))
    (hCtxKeep : ∀ a < 4^k*3^k, ∀ j < 18, keep (L.descriptors a+j))
    (hFuel : ∀ a < 4^k*3^k, fuel a+115 ≤ L.fuel a)
    (ha : a < 4^k*3^k)
    (hOperand : ∀ i < 4^M, ∀ mem,
      (∀ x, keep x → mem x = μ x) →
      Meets lim P inputCode.operand (d+9) (selectorLowOperandRowArgs μ (L.descriptors a) i)
        mem (fuel a) (fun ret out =>
          ret = selectorLowRawBlock raw opposite (selectorLowSharedOuterWordAt k a) i ∧
          Kept mem out L.fr)) :
    ∀ mid,
      (∀ i, keep i → mid i = μ i) →
      Meets lim P pInput (d+6)
        [L.descriptors a,L.src,L.dst,L.powers,M,((4^M : ℕ) : ℤ)] mid
        (selectorLowPrivateInputTime M (L.fuel a))
        (fun ret out => ret = ((selectorLowPrivateBuffers L.src L.dst M).1 : ℤ) ∧
          (∀ j < 3^M, out ((selectorLowPrivateBuffers L.src L.dst M).1+j) = L.z a j) ∧
          (∀ j < 3^M, out ((selectorLowPrivateBuffers L.rsrc L.rdst M).1+j) =
            mid ((selectorLowPrivateBuffers L.rsrc L.rdst M).1+j)) ∧
          ∀ i < L.fr, Outside L.src (4^M) i → Outside L.dst (4^M) i →
            Outside L.powers M i → out i = mid i) := by
  intro mid hMid
  let rawAt := selectorLowRawBlock raw opposite (selectorLowSharedOuterWordAt k a)
  have hRaw (i : ℕ) (hi : i < 4^M) : |rawAt i| ≤ (L.rawBound : ℤ) := by
    rw [show rawAt i = _ from dif_pos hi]
    exact L.hRaw _
  have hFit : ((3^M*L.rawBound : ℕ) : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr (Nat.le_mul_of_pos_left _ (show 0 < (3 : ℕ)^M by positivity))).trans
      L.hWordBudget
  have hRun := selectorLowCartesianPrivateInput_meets (d := d+6) (μ := mid) (fuel := fuel a)
    rawAt (fun _ => True) inputCode.hEntry inputCode.hRead inputCode.hJob inputCode.hTransform
    inputCode.hPow inputCode.hDriver inputCode.hLayer inputCode.hStage (by omega)
    hSrc hDst hPow (hCtx a ha) (hCtxSep a ha) (fun _ _ => trivial) (fun _ _ _ => trivial)
    hSep hSP hDP hFr hSpace hRaw hFit ?_
  · refine selectorLowPrivateInput_onBuffer rawAt (L.z a) hRoute hRS hRD hRP ?_ ?_
    · intro j
      rw [selectorLowRawBlock_transform]
      exact L.hZ a ha j
    · refine hRun.mono ?_ ?_
      · unfold selectorLowPrivateInputTime walshDenseSweepTime walshWeightedReadJobTime
        gcongr
        exact hFuel a ha
      · intro ret out h
        exact ⟨h.1,h.2.1,fun z hz hs hd hp => h.2.2 z hz hs hd hp trivial⟩
  · intro i hi mem hFrame
    have hReadArgs : selectorLowOperandRowArgs mid (L.descriptors a) i =
        selectorLowOperandRowArgs μ (L.descriptors a) i := by
      unfold selectorLowOperandRowArgs
      apply List.map_congr_left
      intro j hj
      have hj' := List.mem_range.mp hj
      by_cases h : j = 1
      · simp [h]
      · have hOff : (if j = 0 then 0 else j-1) < 18 := by split <;> omega
        simp only [h,ite_false]
        exact hMid _ (hCtxKeep a ha _ hOff)
    rw [hReadArgs]
    refine (hOperand i hi mem ?_).mono le_rfl ?_
    · intro x hx
      have h := L.hFrame x (Or.inl (Or.inl hx))
      exact (hFrame x h.1 h.2.1 trivial).trans (hMid x hx)
    · intro ret out h
      exact ⟨h.1,fun z hz _ => h.2 z hz⟩

/-- The root sweep may pass an outer rank in its first input slot.
All rows then reuse the same context, including the saved outer field,
with the original root-sweep frame and fuel interface. -/
theorem selectorLowBuiltSharedCartesianInput_meets {lim : Limits} {P : Program}
    {d entry pInput M k context base stride ctx : ℕ} {μ : ℕ → ℤ}
    (inputCode : SelectorLowCartesianInputCode P pInput)
    (raw : AlignedRawHalf M k → ℤ) (opposite : Fin M → Fin 3) (keep : ℕ → Prop)
    (L : SelectorLowPackedRootLayout lim M k context base stride
      (selectorLowGeneratedContextKeep keep context (4^k*3^k)) raw opposite)
    (fuel : ℕ → ℕ)
    (he : P[entry]? = some (selectorLowCartesianSharedInputBody pInput))
    (hDepth : d+10 < lim.depth)
    (hSrc : L.src+4^M ≤ L.fr) (hDst : L.dst+4^M ≤ L.fr) (hPow : L.powers+M ≤ L.fr)
    (hRoute : (selectorLowPrivateBuffers L.rsrc L.rdst M).1+3^M ≤ L.fr)
    (hFr : L.fr ≤ lim.space) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hSep : Apart L.src (4^M) L.dst (4^M))
    (hSP : Apart L.src (4^M) L.powers M) (hDP : Apart L.dst (4^M) L.powers M)
    (hRS : Apart (selectorLowPrivateBuffers L.rsrc L.rdst M).1 (3^M) L.src (4^M))
    (hRD : Apart (selectorLowPrivateBuffers L.rsrc L.rdst M).1 (3^M) L.dst (4^M))
    (hRP : Apart (selectorLowPrivateBuffers L.rsrc L.rdst M).1 (3^M) L.powers M)
    (hCtx : ctx+18 = L.src) (hCtxKeep : ∀ j < 18, keep (ctx+j))
    (hCtxDst : Outside L.dst (4^M) ctx) (hCtxWord : |μ ctx| ≤ lim.word)
    (hDescriptor : ∀ a < 4^k*3^k, L.descriptors a = a)
    (hFuel : ∀ a < 4^k*3^k, fuel a+165 ≤ L.fuel a)
    (hOperand : ∀ (a : ℕ), a < 4^k*3^k → ∀ i < 4^M, ∀ mem,
      (∀ x, keep x → x ≠ ctx → mem x = μ x) →
      Meets lim P inputCode.operand (d+10)
        ((a : ℤ) :: (selectorLowOperandRowArgs μ ctx i).drop 1)
        mem (fuel a) (fun ret out =>
          ret = selectorLowRawBlock raw opposite (selectorLowSharedOuterWordAt k a) i ∧
          Kept mem out L.fr)) :
    ∀ a < 4^k*3^k, ∀ mid,
      (∀ i, keep i → mid i = μ i) →
      Meets lim P entry (d+6)
        [L.descriptors a,L.src,L.dst,L.powers,M,((4^M : ℕ) : ℤ)] mid
        (selectorLowPrivateInputTime M (L.fuel a))
        (fun ret out => ret = ((selectorLowPrivateBuffers L.src L.dst M).1 : ℤ) ∧
          (∀ j < 3^M, out ((selectorLowPrivateBuffers L.src L.dst M).1+j) = L.z a j) ∧
          (∀ j < 3^M, out ((selectorLowPrivateBuffers L.rsrc L.rdst M).1+j) =
            mid ((selectorLowPrivateBuffers L.rsrc L.rdst M).1+j)) ∧
          ∀ i < L.fr, Outside L.src (4^M) i → Outside L.dst (4^M) i →
            Outside L.powers M i → out i = mid i) := by
  intro a ha mid hMid
  have hCtxFr : ctx+18 ≤ L.fr := by
    rw [hCtx]
    exact (Nat.le_add_right _ _).trans hSrc
  have hCtxFit : ctx+18 ≤ lim.space := hCtxFr.trans hFr
  have hCtxSpace : ctx ≤ lim.space := (Nat.le_add_right _ _).trans hCtxFit
  let ready := {L with
    descriptors := fun _ => ctx
    fuel := fun b => fuel b+115
    hDesc := fun _ _ => hCtxSpace}
  have hCtxOut : Outside (selectorLowPrivateBuffers L.src L.dst M).1 (3^M) ctx := by
    rcases selectorLowPrivateBuffers_cases L.src L.dst M with h | h <;> rw [h]
    · unfold Outside
      omega
    · have hPow := Nat.pow_le_pow_left (by decide : (3 : ℕ) ≤ 4) M
      unfold Outside at hCtxDst ⊢
      omega
  have hCtxKept : keep ctx := by simpa using hCtxKeep 0 (by decide)
  have hRank : (a : ℤ) ≤ lim.word := by
    have hRows := L.hRows
    exact (Int.ofNat_le.mpr (by omega : a ≤ lim.space)).trans hSpace
  have hCell (j : ℕ) (hj : j < 4^M) (mem : ℕ → ℤ)
      (hMem : ∀ x, keep x → mem x = Function.update μ ctx (a : ℤ) x) :
      Meets lim P inputCode.operand (d+10)
        (selectorLowOperandRowArgs (Function.update μ ctx (a : ℤ)) ctx j) mem (fuel a)
        (fun ret out => ret = selectorLowRawBlock raw opposite (selectorLowSharedOuterWordAt k a) j ∧
          Kept mem out L.fr) := by
    rw [selectorLowOperandRowArgs_update_outer]
    exact hOperand a ha j hj mem (fun x hx hne => by
      rw [hMem x hx,Function.update_of_ne hne])
  have hMid' (x : ℕ) (hx : keep x) :
      Function.update mid ctx (a : ℤ) x = Function.update μ ctx (a : ℤ) x := by
    by_cases h : x = ctx
    · subst x
      simp
    · simpa only [Function.update_of_ne h] using hMid x hx
  have hRun := selectorLowBuiltCartesianInput_meets (d := d+1) (a := a) inputCode
    raw opposite keep ready fuel (by omega) hSrc hDst hPow hRoute hFr hSpace hSep
    hSP hDP hRS hRD hRP (fun _ _ => hCtxFr)
    (fun _ _ => by change Apart ctx 18 L.src (4^M); unfold Apart; omega)
    (fun _ _ => hCtxKeep) (fun _ _ => le_rfl) ha hCell (Function.update mid ctx (a : ℤ)) hMid'
  have hShared := selectorLowCartesianSharedInput_onBuffer_meets (d := d+6)
    (a := a) (L.z a) he (by omega) hCtx ((Nat.le_add_right _ _).trans (hSrc.trans hFr)) hSpace hRank (by rwa [hMid _ hCtxKept]) hCtxOut hRun
  rw [hDescriptor a ha]
  refine hShared.mono ?_ (fun _ _ h => h)
  unfold selectorLowPrivateInputTime walshDenseSweepTime walshWeightedReadJobTime
  have hCost : (fuel a+115+65+40)+50 ≤ L.fuel a+65+40 := by
    have := hFuel a ha
    omega
  have hCells : 1 ≤ (4 : ℕ)^M := Nat.one_le_pow M 4 (by decide)
  have hExtra : 50 ≤ (4 : ℕ)^M*50 := by simpa using Nat.mul_le_mul_right 50 hCells
  change (4^M*(fuel a+115+65+40)+25+selectorLowPrivateInitTime M+50)+50 ≤ _
  have hCharge := Nat.mul_le_mul_left ((4 : ℕ)^M) hCost
  rw [Nat.mul_add] at hCharge
  omega

/-- Generate root argument rows, build the roots through the shared Cartesian input,
and evaluate the canonical coefficient jobs. -/
theorem selectorLowBuiltCartesianCanonicalBatch_meets {lim : Limits} {P : Program}
    {d entry pContext pRow pBatch pJobs pJob context base stride jobs dst count M k pInput ctx : ℕ} {μ : ℕ → ℤ}
    (right : Bool) (raw : AlignedRawHalf M k → ℤ) (opposite : Fin M → Fin 3)
    (rootCode : SelectorLowPackedRootCode P) (jobCode : SelectorLowCanonicalJobCode P)
    (request : Fin count → SelectorLowCanonicalJobSpec M k) (keep : ℕ → Prop)
    (L : SelectorLowPackedRootLayout lim M k context base stride
      (selectorLowGeneratedContextKeep keep context (4^k*3^k)) raw opposite)
    (A : SelectorLowCanonicalJobArena lim k
      (selectorLowCanonicalBatchKeep (selectorLowGeneratedContextKeep keep context (4^k*3^k))
        base ((4^k*3^k)*(2^M*stride)) dst count))
    (he : P[entry]? = some (selectorLowContextCanonicalBatchBody pContext pBatch))
    (hContext : P[pContext]? = some (selectorLowOuterContextBody pRow))
    (hContextRow : P[pRow]? = some selectorLowOuterContextRowBody)
    (hBatch : P[pBatch]? = some (selectorLowSharedRootsBatchBody rootCode.bins pJobs))
    (hContextKeep : ∀ i, keep i → Outside context (11*(4^k*3^k)) i)
    (hContextDst : Apart context (11*(4^k*3^k)) dst count)
    (hDescriptor : ∀ a < 4^k*3^k, L.descriptors a = a)
    (inputCode : SelectorLowCartesianInputCode P pInput)
    (fuel : ℕ → ℕ)
    (hSharedInput : P[rootCode.input]? = some (selectorLowCartesianSharedInputBody pInput))
    (hSrc : L.src+4^M ≤ L.fr) (hDst : L.dst+4^M ≤ L.fr) (hPow : L.powers+M ≤ L.fr)
    (hRoute : (selectorLowPrivateBuffers L.rsrc L.rdst M).1+3^M ≤ L.fr)
    (hFr : L.fr ≤ lim.space)
    (hSep : Apart L.src (4^M) L.dst (4^M))
    (hSP : Apart L.src (4^M) L.powers M) (hDP : Apart L.dst (4^M) L.powers M)
    (hRS : Apart (selectorLowPrivateBuffers L.rsrc L.rdst M).1 (3^M) L.src (4^M))
    (hRD : Apart (selectorLowPrivateBuffers L.rsrc L.rdst M).1 (3^M) L.dst (4^M))
    (hRP : Apart (selectorLowPrivateBuffers L.rsrc L.rdst M).1 (3^M) L.powers M)
    (hCtx : ctx+18 = L.src) (hCtxKeep : ∀ j < 18, keep (ctx+j))
    (hCtxDst : Outside L.dst (4^M) ctx) (hCtxWord : |μ ctx| ≤ lim.word)
    (hFuel : ∀ a < 4^k*3^k, fuel a+165 ≤ L.fuel a)
    (hOperand : ∀ (a : ℕ), a < 4^k*3^k → ∀ i < 4^M, ∀ mem,
      (∀ x, keep x → x ≠ ctx → mem x = μ x) →
      Meets lim P inputCode.operand (d+10)
        ((a : ℤ) :: (selectorLowOperandRowArgs μ ctx i).drop 1)
        mem (fuel a) (fun ret out =>
          ret = selectorLowRawBlock raw opposite (selectorLowSharedOuterWordAt k a) i ∧
          Kept mem out L.fr))
    (hJobs : P[pJobs]? = some (selectorLowOuterBlocksBody pJob))
    (hJob : P[pJob]? = some (selectorLowSharedRootJobBody jobCode.derived))
    (hDepth : d+11 < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word) (hSmall : (19 : ℤ) ≤ lim.word)
    (hJobsFit : jobs+19*count ≤ lim.space) (hDstJobs : dst+count ≤ lim.space)
    (hRoot : base+(4^k*3^k)*(2^M*stride) ≤ lim.space)
    (hRootDst : Apart base ((4^k*3^k)*(2^M*stride)) dst count)
    (hKeepDst : ∀ j < count, ¬ keep (dst+j))
    (hOpp : ∀ i, lowRunPrivateOpposite right (request i).channel = opposite)
    (hDegree : ∀ i, (request i).degree < stride)
    (hTerms : ∀ i, (request i).terms ≤ A.capacity)
    (hSum : ∀ i, (request i).SumFits lim right raw)
    (hSrcJobs : ∀ i, (request i).src+4*(k+k) ≤ lim.space)
    (hSrcFlags : ∀ i, Apart (request i).src (4*(k+k)) A.flags (4*(k+k)))
    (hSourceKeep : ∀ i, ∀ j < 4*(k+k), keep ((request i).src+j))
    (hRecordKeep : ∀ i : Fin count, ∀ j < 19, keep (jobs+19*i.val+j))
    (hData : ∀ i, ∀ j : Fin (k+k), Seg μ ((request i).src+4*j.val)
      (selectorLowCoordinateFourBits (selectorLowCoordinateWindowSource (request i).inside
        (request i).cap (request i).group (request i).slot (SelectorLowCanonicalJobSpec.order j))))
    (hRow : ∀ i : Fin count, Seg μ (jobs+19*i.val) (A.args (request i) right base stride)) :
    Meets lim P entry d
      [context,base,((4^k*3^k : ℕ) : ℤ),((2^M*stride : ℕ) : ℤ),jobs,dst,count,
        L.rsrc,L.rdst,M,stride,0,1,L.src,L.dst,L.powers,((4^M : ℕ) : ℤ),((3^M : ℕ) : ℤ)] μ
      (115*(4^k*3^k)+(L.time+((155*(k+k)+55)*(∑ i : Fin count, (request i).terms)+
        count*(1220*(k+k)+805)+5)+40)+80)
      (fun _ out => (∀ i : Fin count, out (dst+i.val) = (request i).value right raw) ∧
        SelectorLowSharedRootsLoaded right raw opposite base stride out ∧
        ∀ z, keep z → out z = μ z) := by
  have hInput := selectorLowBuiltSharedCartesianInput_meets inputCode raw opposite keep L fuel
    hSharedInput (by omega) hSrc hDst hPow hRoute hFr hSpace hSep hSP hDP hRS hRD hRP
    hCtx hCtxKeep hCtxDst hCtxWord hDescriptor hFuel hOperand
  exact selectorLowBuiltContextCanonicalBatch_meets right raw opposite rootCode jobCode request keep
    L A he hContext hContextRow hBatch hContextKeep hContextDst
    (fun a ha => by simpa using hDescriptor a ha) hInput hJobs hJob hDepth hSpace hSmall
    hJobsFit hDstJobs hRoot hRootDst hKeepDst hOpp hDegree hTerms hSum hSrcJobs hSrcFlags
    hSourceKeep hRecordKeep hData hRow


/-- Identify the 18-word row record with the Cartesian producer's ABI.
The outer rank is supplied by the sweep and the private rank by its inner loop. -/
theorem selectorLowOperandRowArgs_of_tail {μ : ℕ → ℤ} {ctx : ℕ}
    (a i : ℕ) (args : List ℤ)
    (h : (List.range 17).map (fun j => μ (ctx+1+j)) = args) :
    (a : ℤ) :: (selectorLowOperandRowArgs μ ctx i).drop 1 =
      (a : ℤ) :: (i : ℤ) :: args := by
  rw [← h]
  rfl

/-- Turn the physical Cartesian operand into the private sweep's aligned
raw cell, retaining the protected prefix across both executable calls. -/
theorem selectorLowAlignedCartesianOperand_meets {lim : Limits} {P : Program}
    {d entry pWords pRead M k a fr wordsFr powers bits ranks srcN srcO scatterCtx
      dstN dstO weightPowers readerCtx rankBits maskLevels : ℕ} {μ mem : ℕ → ℤ} {ctx : ℕ}
    (readerExtra : ℕ) (i : Fin (4^M)) (o : Fin M → Fin 3) (QN QO : WalshBandBlock M k)
    (right : Bool) (run : ℤ) (good : Finset (WalshBandBlock M k))
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2))
    (Ξ : Matrix (Fin k) (Fin (M+k)) (ZMod 2)) (band : WalshBandTransform ℤ M k)
    (he : P[entry]? = some (selectorLowCartesianOperandBody pWords pRead))
    (hDepth : d < lim.depth)
    (hScratch : ∀ z < fr, z < wordsFr ∧ Outside ranks 2 z ∧ Outside srcN (M+k) z ∧
      Outside srcO (M+k) z ∧ Outside dstN (M+k) z ∧ Outside dstO (M+k) z)
    (hTail : (List.range 17).map (fun j => μ (ctx+1+j)) =
      ([((selectorLowWordRank 3 M o).val : ℤ),((4^k : ℕ) : ℤ),((3^k : ℕ) : ℤ),wordsFr,
        powers,bits,ranks,srcN,srcO,M+k,scatterCtx,dstN,dstO,
        walshLocatorBitWord right,run,weightPowers,readerCtx] : List ℤ)) :
    let w := lowRunJoinOuter ((selectorLowWordRank 4 M).symm i,o)
      (selectorLowSharedOuterWordAt k a)
    let normal := w.1 ∘ (binaryLocatorIndex M k QN).symm
    let opposite := w.2 ∘ (binaryLocatorIndex M k QO).symm
    (Meets lim P pWords (d+1)
      [a,i.val,(selectorLowWordRank 3 M o).val,((4^k : ℕ) : ℤ),((3^k : ℕ) : ℤ),wordsFr,
        powers,bits,ranks,srcN,srcO,M+k,scatterCtx] mem
      (selectorLowCartesianPackTime k a bits+
        selectorLowCartesianUnpackScatterTime (M+k) rankBits bits+80)
      (fun _ out =>
        (∀ j : Fin (M+k), out (dstN+j.val) = ((normal j).val : ℤ)) ∧
        (∀ j : Fin (M+k), out (dstO+j.val) = ((opposite j).val : ℤ)) ∧
        ∀ z < wordsFr, Outside ranks 2 z → Outside srcN (M+k) z → Outside srcO (M+k) z →
          Outside dstN (M+k) z → Outside dstO (M+k) z → out z = mem z)) →
    (∀ mid,
      (∀ j : Fin (M+k), mid (dstN+j.val) = ((normal j).val : ℤ)) →
      (∀ j : Fin (M+k), mid (dstO+j.val) = ((opposite j).val : ℤ)) →
      Kept mem mid fr →
      Meets lim P pRead (d+1)
        [dstN,dstO,((M+k : ℕ) : ℤ),walshLocatorBitWord right,run,weightPowers,readerCtx]
        mid (walshConcreteLocatorWeightedTime M k maskLevels bits+readerExtra)
        (fun ret out => ret = walshGlobalOperand right good Γ Ξ band run normal opposite ∧
          Kept mid out fr)) →
    Meets lim P entry d ((a : ℤ) :: (selectorLowOperandRowArgs μ ctx i.val).drop 1)
      mem (selectorLowCartesianOperandTime M k a rankBits bits maskLevels+readerExtra)
      (fun ret out => ret = selectorLowRawBlock (selectorLowAlignedRaw right run good Γ Ξ band QN QO)
        o (selectorLowSharedOuterWordAt k a) i.val ∧ Kept mem out fr) := by
  intro w normal opposite hWords hRead
  rw [selectorLowOperandRowArgs_of_tail a i.val _ hTail]
  rw [← selectorLowRawBlock_aligned i.isLt right run good Γ Ξ band QN QO o]
  exact selectorLowCartesianOperand_meets readerExtra i o QN QO right run
    (walshGlobalOperand right good Γ Ξ band run normal opposite) (fun z => z < fr)
    he hDepth hScratch hWords hRead

/-- Run the fixed raw word producer and pass its two physical buffers to the
weighted reader, using locators shared across the sweep. -/
theorem selectorLowAlignedCartesianPhysicalOperand_meets {lim : Limits} {P : Program}
    {d entry pWords pRead M k a fr wordsFr powers bits ranks srcN srcO scatterCtx
      dstN dstO weightPowers readerCtx rankBits maskLevels V locN locO
      pPack pDecode pDivmod pMod pQuot pUnpack pScatter pJob : ℕ} {μ mem : ℕ → ℤ} {ctx : ℕ}
    (readerExtra : ℕ) (i : Fin (4^M)) (o : Fin M → Fin 3) (QN QO : WalshBandBlock M k)
    (right : Bool) (run : ℤ) (good : Finset (WalshBandBlock M k))
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2))
    (Ξ : Matrix (Fin k) (Fin (M+k)) (ZMod 2)) (band : WalshBandTransform ℤ M k)
    (he : P[entry]? = some (selectorLowCartesianOperandBody pWords pRead))
    (ha : a < 4^k*3^k)
    (hDepth : d+4 < lim.depth)
    (hWordsEntry : P[pWords]? = some (selectorLowCartesianRawWordsBody pPack pDecode))
    (hPack : P[pPack]? = some (selectorLowCartesianPackBody pDivmod))
    (hDecode : P[pDecode]? = some (selectorLowCartesianUnpackScatterBody pUnpack pScatter))
    (hUnpack : P[pUnpack]? = some (selectorLowRadixUnpackBody pDivmod))
    (hDiv : P[pDivmod]? = some (selectorNatDivmodBody pMod pQuot))
    (hMod : P[pMod]? = some emodBody) (hQuot : P[pQuot]? = some exactQuotientBody)
    (hScatter : P[pScatter]? = some (walshRawSelectorSweepBody pJob))
    (hJob : P[pJob]? = some selectorLowCartesianRawScatterJob)
    (hPre : Emod.Pre lim (3^k) V wordsFr)
    (hPreN : Emod.Pre lim 4 V wordsFr) (hPreO : Emod.Pre lim 3 V wordsFr)
    (hRank : a ≤ V) (hSize : 4^(M+k) ≤ V)
    (hRankBits : 2*(M+k) ≤ rankBits) (hBits : 2*(M+k) ≤ bits)
    (hMax : ((3^k : ℕ) : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hMax4 : (4 : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hPowers : Seg mem powers (powList 2 bits))
    (hc : ∀ j : Fin 6, mem (scatterCtx+j.val) =
      ([srcN,srcO,locN,locO,dstN,dstO][j.val] : ℤ))
    (hLocN : ∀ j : Fin (M+k), mem (locN+j.val) =
      ((binaryLocatorIndex M k QN (finSumFinEquiv.symm j)).val : ℤ))
    (hLocO : ∀ j : Fin (M+k), mem (locO+j.val) =
      ((binaryLocatorIndex M k QO (finSumFinEquiv.symm j)).val : ℤ))
    (hLayout : SelectorLowCartesianRawLayout (M+k) wordsFr bits ranks srcN srcO
      dstN dstO locN locO scatterCtx powers)
    (hScratch : ∀ z < fr, z < wordsFr ∧ Outside ranks 2 z ∧ Outside srcN (M+k) z ∧
      Outside srcO (M+k) z ∧ Outside dstN (M+k) z ∧ Outside dstO (M+k) z)
    (hTail : (List.range 17).map (fun j => μ (ctx+1+j)) =
      ([((selectorLowWordRank 3 M o).val : ℤ),((4^k : ℕ) : ℤ),((3^k : ℕ) : ℤ),wordsFr,
        powers,bits,ranks,srcN,srcO,M+k,scatterCtx,dstN,dstO,
        walshLocatorBitWord right,run,weightPowers,readerCtx] : List ℤ)) :
    let w := lowRunJoinOuter ((selectorLowWordRank 4 M).symm i,o)
      (selectorLowSharedOuterWordAt k a)
    let normal := w.1 ∘ (binaryLocatorIndex M k QN).symm
    let opposite := w.2 ∘ (binaryLocatorIndex M k QO).symm
    (∀ mid,
      (∀ j : Fin (M+k), mid (dstN+j.val) = ((normal j).val : ℤ)) →
      (∀ j : Fin (M+k), mid (dstO+j.val) = ((opposite j).val : ℤ)) →
      Kept mem mid fr →
      Meets lim P pRead (d+1)
        [dstN,dstO,((M+k : ℕ) : ℤ),walshLocatorBitWord right,run,weightPowers,readerCtx]
        mid (walshConcreteLocatorWeightedTime M k maskLevels bits+readerExtra)
        (fun ret out => ret = walshGlobalOperand right good Γ Ξ band run normal opposite ∧
          Kept mid out fr)) →
    Meets lim P entry d ((a : ℤ) :: (selectorLowOperandRowArgs μ ctx i.val).drop 1)
      mem (selectorLowCartesianOperandTime M k a rankBits bits maskLevels+readerExtra)
      (fun ret out => ret = selectorLowRawBlock (selectorLowAlignedRaw right run good Γ Ξ band QN QO)
        o (selectorLowSharedOuterWordAt k a) i.val ∧ Kept mem out fr) := by
  intro w normal opposite hRead
  have hWords := selectorLowCartesianPhysicalWords_meets (d := d+1) ha i o QN QO
    hWordsEntry hPack hDecode hUnpack hDiv hMod hQuot hScatter hJob (by omega)
    hPre hPreN hPreO hRank hSize hRankBits hBits hMax hMax4 hPowers hc hLocN hLocO hLayout
  exact selectorLowAlignedCartesianOperand_meets readerExtra i o QN QO right run good Γ Ξ band
    he (by omega) hScratch hTail
    (hWords.mono le_rfl (fun _ _ h => h.2)) hRead

/-- Build a Cartesian raw cell and read its phase-local operand. -/
theorem selectorLowPhaseCartesianOperand_meets {lim : Limits} {P : Program}
    {d entry pWords pRead M k a fr wordsFr powers bits ranks srcN srcO scatterCtx
      dstN dstO weightPowers readerCtx rankBits V locN locO
      pPack pDecode pDivmod pMod pQuot pUnpack pScatter pJob : ℕ} {μ mem : ℕ → ℤ} {ctx : ℕ}
    (i : Fin (4^M)) (o : Fin M → Fin 3) (QN QO : WalshBandBlock M k)
    (right : Bool) (run : ℤ)
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2))
    (Ξ : Matrix (Fin k) (Fin (M+k)) (ZMod 2)) (band : WalshBandTransform ℤ M k)
    (he : P[entry]? = some (selectorLowCartesianOperandBody pWords pRead))
    (ha : a < 4^k*3^k)
    (hDepth : d+4 < lim.depth)
    (hWordsEntry : P[pWords]? = some (selectorLowCartesianRawWordsBody pPack pDecode))
    (hPack : P[pPack]? = some (selectorLowCartesianPackBody pDivmod))
    (hDecode : P[pDecode]? = some (selectorLowCartesianUnpackScatterBody pUnpack pScatter))
    (hUnpack : P[pUnpack]? = some (selectorLowRadixUnpackBody pDivmod))
    (hDiv : P[pDivmod]? = some (selectorNatDivmodBody pMod pQuot))
    (hMod : P[pMod]? = some emodBody) (hQuot : P[pQuot]? = some exactQuotientBody)
    (hScatter : P[pScatter]? = some (walshRawSelectorSweepBody pJob))
    (hJob : P[pJob]? = some selectorLowCartesianRawScatterJob)
    (hPre : Emod.Pre lim (3^k) V wordsFr)
    (hPreN : Emod.Pre lim 4 V wordsFr) (hPreO : Emod.Pre lim 3 V wordsFr)
    (hRank : a ≤ V) (hSize : 4^(M+k) ≤ V)
    (hRankBits : 2*(M+k) ≤ rankBits) (hBits : 2*(M+k) ≤ bits)
    (hMax : ((3^k : ℕ) : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hMax4 : (4 : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hPowers : Seg mem powers (powList 2 bits))
    (hc : ∀ j : Fin 6, mem (scatterCtx+j.val) =
      ([srcN,srcO,locN,locO,dstN,dstO][j.val] : ℤ))
    (hLocN : ∀ j : Fin (M+k), mem (locN+j.val) =
      ((binaryLocatorIndex M k QN (finSumFinEquiv.symm j)).val : ℤ))
    (hLocO : ∀ j : Fin (M+k), mem (locO+j.val) =
      ((binaryLocatorIndex M k QO (finSumFinEquiv.symm j)).val : ℤ))
    (hLayout : SelectorLowCartesianRawLayout (M+k) wordsFr bits ranks srcN srcO
      dstN dstO locN locO scatterCtx powers)
    (hScratch : ∀ z < fr, z < wordsFr ∧ Outside ranks 2 z ∧ Outside srcN (M+k) z ∧
      Outside srcO (M+k) z ∧ Outside dstN (M+k) z ∧ Outside dstO (M+k) z)
    (hTail : (List.range 17).map (fun j => μ (ctx+1+j)) =
      ([((selectorLowWordRank 3 M o).val : ℤ),((4^k : ℕ) : ℤ),((3^k : ℕ) : ℤ),wordsFr,
        powers,bits,ranks,srcN,srcO,M+k,scatterCtx,dstN,dstO,
        walshLocatorBitWord right,run,weightPowers,readerCtx] : List ℤ)) :
    let w := lowRunJoinOuter ((selectorLowWordRank 4 M).symm i,o)
      (selectorLowSharedOuterWordAt k a)
    let normal := w.1 ∘ (binaryLocatorIndex M k QN).symm
    let opposite := w.2 ∘ (binaryLocatorIndex M k QO).symm
    (∀ mid,
      (∀ j : Fin (M+k), mid (dstN+j.val) = ((normal j).val : ℤ)) →
      (∀ j : Fin (M+k), mid (dstO+j.val) = ((opposite j).val : ℤ)) →
      Kept mem mid fr →
      Meets lim P pRead (d+1)
        [dstN,dstO,((M+k : ℕ) : ℤ),walshLocatorBitWord right,run,weightPowers,readerCtx]
        mid (walshNativeLocatorWeightedTime M k bits)
        (fun ret out => ret = walshGlobalOperand right {QN} Γ Ξ band run normal opposite ∧
          Kept mid out fr)) →
    Meets lim P entry d ((a : ℤ) :: (selectorLowOperandRowArgs μ ctx i.val).drop 1)
      mem (selectorLowCartesianOperandTime M k a rankBits bits 0)
      (fun ret out => ret = selectorLowRawBlock (selectorLowAlignedRaw right run {QN} Γ Ξ band QN QO)
        o (selectorLowSharedOuterWordAt k a) i.val ∧ Kept mem out fr) := by
  intro w normal opposite hRead
  have hWords := selectorLowCartesianPhysicalWords_meets (d := d+1) ha i o QN QO
    hWordsEntry hPack hDecode hUnpack hDiv hMod hQuot hScatter hJob (by omega)
    hPre hPreN hPreO hRank hSize hRankBits hBits hMax hMax4 hPowers hc hLocN hLocO hLayout
  exact selectorLowAlignedCartesianOperand_meets 0 i o QN QO right run {QN} Γ Ξ band
    he (by omega) hScratch hTail
    (hWords.mono le_rfl (fun _ _ h => h.2)) (fun mid hN hO hKeep =>
      (hRead mid hN hO hKeep).mono_time (walshNativeLocatorWeightedTime_le M k bits))

set_option maxHeartbeats 1000000 in
/-- Execute both the physical word generator and the concrete weighted reader. -/
theorem selectorLowConcreteCartesianOperand_meets {lim : Limits} {P : Program}
    {d entry pWords pRead M k a fr wordsFr powers bits ranks srcN srcO scatterCtx
      dstN dstO weightPowers readerCtx rankBits maskLevels V locN locO
      pPack pDecode pDivmod pMod pQuot pUnpack pScatter pJob
      gamma xi routeCtx leftTable rightTable lookupCtx base route arena side blocks block bands bandIndex
      stride shiftTableL shiftTableR routeFr decodePowers readerV maskCtx maskCount maskKeys maskPowers
      maskPayload capL capR readerPowers : ℕ} {μ mem : ℕ → ℤ} {ctx : ℕ}
    (i : Fin (4^M)) (o : Fin M → Fin 3) (QN QO : WalshBandBlock M k)
    (right : Bool) (run : ℤ) (good : Finset (WalshBandBlock M k))
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2))
    (Ξ : Matrix (Fin k) (Fin (M+k)) (ZMod 2)) (table : WalshBandTransform ℤ M k)
    (QL QR : WalshBandBlock M k)
    (shiftsL shiftsR : List (Fin M → ZMod 2)) (translationL : Fin shiftsL.length)
    (translationR : Fin shiftsR.length)
    (readerCode : SelectorLowConcreteOperandCode P pRead)
    (he : P[entry]? = some (selectorLowCartesianOperandBody pWords pRead))
    (ha : a < 4^k*3^k)
    (hDepth : d+10 < lim.depth)
    (hWordsEntry : P[pWords]? = some (selectorLowCartesianRawWordsBody pPack pDecode))
    (hPack : P[pPack]? = some (selectorLowCartesianPackBody pDivmod))
    (hDecode : P[pDecode]? = some (selectorLowCartesianUnpackScatterBody pUnpack pScatter))
    (hUnpack : P[pUnpack]? = some (selectorLowRadixUnpackBody pDivmod))
    (hDiv : P[pDivmod]? = some (selectorNatDivmodBody pMod pQuot))
    (hMod : P[pMod]? = some emodBody) (hQuot : P[pQuot]? = some exactQuotientBody)
    (hScatter : P[pScatter]? = some (walshRawSelectorSweepBody pJob))
    (hJob : P[pJob]? = some selectorLowCartesianRawScatterJob)
    (hPre : Emod.Pre lim (3^k) V wordsFr)
    (hPreN : Emod.Pre lim 4 V wordsFr) (hPreO : Emod.Pre lim 3 V wordsFr)
    (hRank : a ≤ V) (hSize : 4^(M+k) ≤ V)
    (hRankBits : 2*(M+k) ≤ rankBits) (hBits : 2*(M+k) ≤ bits)
    (hMax : ((3^k : ℕ) : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hMax4 : (4 : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hPowers : Seg mem powers (powList 2 bits))
    (hc : ∀ j : Fin 6, mem (scatterCtx+j.val) =
      ([srcN,srcO,locN,locO,dstN,dstO][j.val] : ℤ))
    (hLocN : ∀ j : Fin (M+k), mem (locN+j.val) =
      ((binaryLocatorIndex M k QN (finSumFinEquiv.symm j)).val : ℤ))
    (hLocO : ∀ j : Fin (M+k), mem (locO+j.val) =
      ((binaryLocatorIndex M k QO (finSumFinEquiv.symm j)).val : ℤ))
    (hLayout : SelectorLowCartesianRawLayout (M+k) wordsFr bits ranks srcN srcO
      dstN dstO locN locO scatterCtx powers)
    (hScratch : ∀ z < fr, z < wordsFr ∧ Outside ranks 2 z ∧ Outside srcN (M+k) z ∧
      Outside srcO (M+k) z ∧ Outside dstN (M+k) z ∧ Outside dstO (M+k) z)
    (hTail : (List.range 17).map (fun j => μ (ctx+1+j)) =
      ([((selectorLowWordRank 3 M o).val : ℤ),((4^k : ℕ) : ℤ),((3^k : ℕ) : ℤ),wordsFr,
        powers,bits,ranks,srcN,srcO,M+k,scatterCtx,dstN,dstO,
        walshLocatorBitWord right,run,weightPowers,readerCtx] : List ℤ))
    (readΓ : ∀ (a : Fin M) (b : Fin (M+k)), mem (gamma+a.val*(M+k)+b.val) = ((Γ a b).val : ℤ))
    (readΞ : ∀ (a : Fin k) (b : Fin (M+k)), mem (xi+a.val*(M+k)+b.val) = ((Ξ a b).val : ℤ))
    (readNormal : dstN+(M+k) ≤ lim.space) (readOpp : dstO+(M+k) ≤ lim.space)
    (readGamma : gamma+M*(M+k) ≤ lim.space) (readXi : xi+k*(M+k) ≤ lim.space)
    (readSpace : (lim.space : ℤ) ≤ lim.word) (readFour : 4 ≤ lim.word)
    (readInnerPow : ((2^M*2^M : ℕ) : ℤ) ≤ lim.word)
    (readOuterPow : ((2^k : ℕ) : ℤ) ≤ lim.word)
    (readPowers : ∀ r < M, mem (readerPowers+r) = ((2^r : ℕ) : ℤ))
    (readPowersRegion : readerPowers+M ≤ lim.space)
    (readLeftRegion : leftTable+2^M ≤ lim.space) (readRightRegion : rightTable+2^M ≤ lim.space)
    (readLenL : (shiftsL.length : ℤ) ≤ lim.word) (readLenR : (shiftsR.length : ℤ) ≤ lim.word)
    (readLeft : WalshTranslationTableLoaded mem leftTable shiftsL
      (fun q shift => binaryTranslationGood (binaryLocatorIndex M k QL) Γ 0
        (walshVectorEquiv M q) capL shift))
    (readRight : WalshTranslationTableLoaded mem rightTable shiftsR
      (fun q shift => binaryTranslationGood (binaryLocatorIndex M k QR) Γ 0
        (walshVectorEquiv M q) capR shift))
    (readLookup : lookupCtx+3 ≤ lim.space)
    (readRouteRegion : routeCtx+10 ≤ lim.space)
    (readRegion : base+(2^M*2^M)*selectorPhysicalBandWidth good ≤ lim.space)
    (readLoaded : WalshPhysicalBandTableLoaded mem base good table)
    (readValue : ∀ (Q : ↥good) n f middle, |table Q.val n f middle| ≤ lim.word)
    (readRoute : route+3 ≤ lim.space)
    (readBandBase : base = arena+((side*blocks+block)*bands+bandIndex)*stride)
    (readArgBounds : ∀ a ∈ ([arena,side,blocks,block,bands,bandIndex,stride,4^k,2^k,
      selectorPhysicalBandWidth good] : List ℕ), (a : ℤ) ≤ lim.word)
    (readLookupArgs : ∀ a ∈ ([gamma,xi,dstN,dstO,M,k,M+k,2^M,routeCtx] : List ℕ),
      (a : ℤ) ≤ lim.word)
    (readGroup : (((side*blocks+block)*bands+bandIndex : ℕ) : ℤ) ≤ lim.word)
    (readBlocks : ((side*blocks+block : ℕ) : ℤ) ≤ lim.word)
    (readReadPrefix : dstN+(M+k) ≤ min lookupCtx routeCtx ∧ dstO+(M+k) ≤ min lookupCtx routeCtx ∧
      gamma+M*(M+k) ≤ min lookupCtx routeCtx ∧ xi+k*(M+k) ≤ min lookupCtx routeCtx ∧ readerPowers+M ≤ min lookupCtx routeCtx ∧
      leftTable+2^M ≤ min lookupCtx routeCtx ∧ rightTable+2^M ≤ min lookupCtx routeCtx)
    (readRouteDataSep : Apart route 3 routeCtx 10)
    (readTableRouteSep : Apart base ((2^M*2^M)*selectorPhysicalBandWidth good) routeCtx 10)
    (readRouteFr : fr ≤ routeCtx) (readLookupFr : fr ≤ lookupCtx)
    (readShiftLRegion : shiftTableL+shiftsL.length ≤ lim.space)
    (readShiftRRegion : shiftTableR+shiftsR.length ≤ lim.space)
    (readShiftL : ∀ a : Fin shiftsL.length, mem (shiftTableL+a.val) =
      ((walshWordIndex M (fun r => walshBitEquiv.symm (shiftsL.get a r))).val : ℤ))
    (readShiftR : ∀ b : Fin shiftsR.length, mem (shiftTableR+b.val) =
      ((walshWordIndex M (fun r => walshBitEquiv.symm (shiftsR.get b r))).val : ℤ))
    (readRouteSep : Apart routeCtx 10 lookupCtx 3)
    (readTableSep : Apart base ((2^M*2^M)*selectorPhysicalBandWidth good) lookupCtx 3)
    (readDecodeFr : route+4 ≤ routeFr) (readSavedFr : fr ≤ route)
    (readDecodeWidth : Emod.Pre lim (selectorPhysicalBandWidth good) readerV routeFr)
    (readDecodeLabels : Emod.Pre lim (2^k) readerV routeFr)
    (readMaxW : (selectorPhysicalBandWidth good : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (readMaxL : (2 : ℤ)^k*(2 : ℤ)^bits ≤ lim.word)
    (readDecodePow : Seg mem decodePowers (powList 2 bits))
    (readDecodeRegion : decodePowers+bits ≤ routeFr) (readDecodeSep : Apart decodePowers bits route 4)
    (readBeforeRoute :
      dstN+(M+k) ≤ route ∧ dstO+(M+k) ≤ route ∧
      gamma+M*(M+k) ≤ route ∧ xi+k*(M+k) ≤ route ∧ readerPowers+M ≤ route ∧
      leftTable+2^M ≤ route ∧ rightTable+2^M ≤ route ∧
      shiftTableL+shiftsL.length ≤ route ∧ shiftTableR+shiftsR.length ≤ route ∧
      base+(2^M*2^M)*selectorPhysicalBandWidth good ≤ route)
    (readMaskCtx : maskCtx+5 ≤ lim.space)
    (readMaskCap : ((2^(M+k) : ℕ) : ℤ) ≤ lim.word)
    (readMask0 : mem maskCtx = (maskLevels : ℤ))
    (readMask1 : mem (maskCtx+1) = (maskCount : ℤ))
    (readMask2 : mem (maskCtx+2) = (maskKeys : ℤ))
    (readMask3 : mem (maskCtx+3) = (maskPowers : ℤ))
    (readMask4 : mem (maskCtx+4) = (maskPayload : ℤ))
    (readMaskMono : ∀ a b, a ≤ b → b < maskCount → mem (maskKeys+a) ≤ mem (maskKeys+b))
    (readMaskLevels : maskCount < 2^maskLevels)
    (readMaskLevelFit : (maskLevels : ℤ) ≤ lim.word)
    (readMaskFit : (maskCount+2^maskLevels : ℕ) ≤ lim.word)
    (readMaskKeys : maskKeys+maskCount ≤ lim.space)
    (readMaskPay : maskPayload+maskCount ≤ lim.space)
    (readMaskPowers : maskPowers+maskLevels ≤ lim.space)
    (readMaskPow : ∀ a < maskLevels, mem (maskPowers+a) = ((2^a : ℕ) : ℤ))
    (readMaskKeysFit : ∀ a < maskCount, |mem (maskKeys+a)| ≤ lim.word)
    (readMaskPayFit : ∀ a < maskCount, |mem (maskPayload+a)| ≤ lim.word)
    (readMaskSound : ∀ a < maskCount, ∃ Q : ↥good,
      mem (maskKeys+a) = selectorFiniteMaskKey Q.val.val ∧
      mem (maskPayload+a) = ((selectorPhysicalGoodRank good Q).val : ℤ)+1)
    (readMaskComplete : ∀ Q : ↥good, ∃ a < maskCount,
      mem (maskKeys+a) = selectorFiniteMaskKey Q.val.val)
    (readContextFit : readerCtx+43 ≤ lim.space) (readLarge : (43 : ℤ) ≤ lim.word)
    (readWeightPow : ∀ a ≤ M+k, mem (weightPowers+a) = (2 : ℤ)^a)
    (readWeightRegion : weightPowers+(M+k)+1 ≤ fr) (readFr : fr ≤ lim.space)
    (readRun : |run| ≤ lim.word) (readWeight : (2 : ℤ)^(M+k) ≤ lim.word)
    (hReadPrefixFits : ∀ p n, (p,n) ∈ selectorLowConcreteOperandReadRegions
      gamma xi readerPowers leftTable rightTable base (selectorPhysicalBandWidth good) shiftTableL
      shiftTableR shiftsL.length shiftsR.length decodePowers bits maskCtx maskKeys maskPayload maskCount
      maskPowers maskLevels readerCtx weightPowers M k → p+n ≤ fr) :
    let w := lowRunJoinOuter ((selectorLowWordRank 4 M).symm i,o)
      (selectorLowSharedOuterWordAt k a)
    let normal := w.1 ∘ (binaryLocatorIndex M k QN).symm
    let opposite := w.2 ∘ (binaryLocatorIndex M k QO).symm
    let frequency := walshRawAddress Ξ opposite 1
    let masked := walshMaskBand (walshTranslatedBand table (shiftsL.get translationL) (shiftsR.get translationR))
      (walshKeepTranslation Γ QL QR shiftsL shiftsR translationL translationR capL capR)
    let args := walshLocatorPhysicalArgs dstN dstO M k maskCtx gamma xi bandIndex
      (selectorPhysicalBandWidth good) route arena side blocks block bands stride lookupCtx routeCtx
      shiftTableL shiftTableR readerPowers leftTable rightTable translationL.val translationR.val routeFr decodePowers bits right
    Seg mem readerCtx args →
    (∀ (hc : (alignedNormalPrivate normal).card = M)
      (hg : (⟨alignedNormalPrivate normal,hc⟩ : WalshBandBlock M k) ∈ good),
      let rank := bandIndex*selectorPhysicalBandWidth good+
        (selectorPhysicalSortedSuffixRank good
          (walshAcceptedNormalSuffix good normal hc hg frequency)).val
      rank ≤ readerV ∧ rank < 2^bits ∧ (rank : ℤ) ≤ lim.word) →
    (walshGlobalGood good normal →
      |((2 : ℤ)^(alignedNormalRare normal).card *
        walshGlobalRead right good Γ Ξ masked normal opposite)| ≤ lim.word) →

    Meets lim P entry d ((a : ℤ) :: (selectorLowOperandRowArgs μ ctx i.val).drop 1)
      mem (selectorLowCartesianOperandTime M k a rankBits bits maskLevels)
      (fun ret out => ret = selectorLowRawBlock (selectorLowAlignedRaw right run good Γ Ξ masked QN QO)
        o (selectorLowSharedOuterWordAt k a) i.val ∧ Kept mem out fr) := by
  intro w normal opposite frequency masked args hLoad hRanks hOutput
  refine selectorLowAlignedCartesianPhysicalOperand_meets 0 i o QN QO right run good Γ Ξ masked
    he ha (by omega) hWordsEntry hPack hDecode hUnpack hDiv hMod hQuot hScatter hJob
    hPre hPreN hPreO hRank hSize hRankBits hBits hMax hMax4 hPowers hc hLocN hLocO hLayout
    hScratch hTail ?_
  intro mid hN hO hPreserved
  refine selectorLowConcreteOperand_of_frame_meets (μ := mem) (mem := mid)
    right run good table Γ Ξ normal opposite QL QR shiftsL shiftsR translationL translationR
    capL capR readerCode (by omega) hN hO
    readΓ readΞ readNormal readOpp readGamma readXi readSpace readFour readInnerPow
    readOuterPow readPowers readPowersRegion readLeftRegion readRightRegion readLenL readLenR readLeft readRight
    readLookup readRouteRegion readRegion readLoaded readValue readRoute readBandBase readArgBounds readLookupArgs
    readGroup readBlocks readReadPrefix readRouteDataSep readTableRouteSep readRouteFr readLookupFr readShiftLRegion readShiftRRegion
    readShiftL readShiftR readRouteSep readTableSep readDecodeFr readSavedFr readDecodeWidth readDecodeLabels readMaxW
    readMaxL readDecodePow readDecodeRegion readDecodeSep readBeforeRoute readMaskCtx readMaskCap readMask0 readMask1
    readMask2 readMask3 readMask4 readMaskMono readMaskLevels readMaskLevelFit readMaskFit readMaskKeys readMaskPay
    readMaskPowers readMaskPow readMaskKeysFit readMaskPayFit readMaskSound readMaskComplete readContextFit readLarge readWeightPow
    readWeightRegion readFr readRun readWeight
    (selectorWalshPhysicalContextFrame_of_seg rfl hLoad) hRanks hOutput ?_
  intro p n hRegion off hOff
  exact hPreserved (p+off) (by have := hReadPrefixFits p n hRegion; omega)


set_option maxHeartbeats 1000000 in
theorem selectorLowNativeCartesianOperand_meets {lim : Limits} {P : Program}
    {d entry pWords pRead M k a fr wordsFr powers bits ranks srcN srcO scatterCtx
      dstN dstO weightPowers readerCtx rankBits V locN locO
      pPack pDecode pDivmod pMod pQuot pUnpack pScatter pJob
      gamma xi routeCtx leftTable rightTable lookupCtx base route arena side blocks block bands bandIndex
      stride shiftTableL shiftTableR routeFr decodePowers readerV maskCtx capL capR readerPowers : ℕ} {μ mem : ℕ → ℤ} {ctx : ℕ}
    (i : Fin (4^M)) (o : Fin M → Fin 3) (QN QO : WalshBandBlock M k)
    (right : Bool) (run : ℤ) (good : Finset (WalshBandBlock M k))
    (order : ↥good ≃ Fin good.card) (hQN : QN ∈ good)
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2))
    (Ξ : Matrix (Fin k) (Fin (M+k)) (ZMod 2)) (table : WalshBandTransform ℤ M k)
    (QL QR : WalshBandBlock M k)
    (shiftsL shiftsR : List (Fin M → ZMod 2)) (translationL : Fin shiftsL.length)
    (translationR : Fin shiftsR.length)
    (readerCode : SelectorLowNativeOperandCode P pRead)
    (he : P[entry]? = some (selectorLowCartesianOperandBody pWords pRead))
    (ha : a < 4^k*3^k)
    (hDepth : d+10 < lim.depth)
    (hWordsEntry : P[pWords]? = some (selectorLowCartesianRawWordsBody pPack pDecode))
    (hPack : P[pPack]? = some (selectorLowCartesianPackBody pDivmod))
    (hDecode : P[pDecode]? = some (selectorLowCartesianUnpackScatterBody pUnpack pScatter))
    (hUnpack : P[pUnpack]? = some (selectorLowRadixUnpackBody pDivmod))
    (hDiv : P[pDivmod]? = some (selectorNatDivmodBody pMod pQuot))
    (hMod : P[pMod]? = some emodBody) (hQuot : P[pQuot]? = some exactQuotientBody)
    (hScatter : P[pScatter]? = some (walshRawSelectorSweepBody pJob))
    (hJob : P[pJob]? = some selectorLowCartesianRawScatterJob)
    (hPre : Emod.Pre lim (3^k) V wordsFr)
    (hPreN : Emod.Pre lim 4 V wordsFr) (hPreO : Emod.Pre lim 3 V wordsFr)
    (hRank : a ≤ V) (hSize : 4^(M+k) ≤ V)
    (hRankBits : 2*(M+k) ≤ rankBits) (hBits : 2*(M+k) ≤ bits)
    (hMax : ((3^k : ℕ) : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hMax4 : (4 : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hPowers : Seg mem powers (powList 2 bits))
    (hc : ∀ j : Fin 6, mem (scatterCtx+j.val) =
      ([srcN,srcO,locN,locO,dstN,dstO][j.val] : ℤ))
    (hLocN : ∀ j : Fin (M+k), mem (locN+j.val) =
      ((binaryLocatorIndex M k QN (finSumFinEquiv.symm j)).val : ℤ))
    (hLocO : ∀ j : Fin (M+k), mem (locO+j.val) =
      ((binaryLocatorIndex M k QO (finSumFinEquiv.symm j)).val : ℤ))
    (hLayout : SelectorLowCartesianRawLayout (M+k) wordsFr bits ranks srcN srcO
      dstN dstO locN locO scatterCtx powers)
    (hScratch : ∀ z < fr, z < wordsFr ∧ Outside ranks 2 z ∧ Outside srcN (M+k) z ∧
      Outside srcO (M+k) z ∧ Outside dstN (M+k) z ∧ Outside dstO (M+k) z)
    (hTail : (List.range 17).map (fun j => μ (ctx+1+j)) =
      ([((selectorLowWordRank 3 M o).val : ℤ),((4^k : ℕ) : ℤ),((3^k : ℕ) : ℤ),wordsFr,
        powers,bits,ranks,srcN,srcO,M+k,scatterCtx,dstN,dstO,
        walshLocatorBitWord right,run,weightPowers,readerCtx] : List ℤ))
    (readΓ : ∀ (a : Fin M) (b : Fin (M+k)), mem (gamma+a.val*(M+k)+b.val) = ((Γ a b).val : ℤ))
    (readΞ : ∀ (a : Fin k) (b : Fin (M+k)), mem (xi+a.val*(M+k)+b.val) = ((Ξ a b).val : ℤ))
    (readNormal : dstN+(M+k) ≤ lim.space) (readOpp : dstO+(M+k) ≤ lim.space)
    (readGamma : gamma+M*(M+k) ≤ lim.space) (readXi : xi+k*(M+k) ≤ lim.space)
    (readSpace : (lim.space : ℤ) ≤ lim.word) (readFour : 4 ≤ lim.word)
    (readInnerPow : ((2^M*2^M : ℕ) : ℤ) ≤ lim.word)
    (readOuterPow : ((2^k : ℕ) : ℤ) ≤ lim.word)
    (readPowers : ∀ r < M, mem (readerPowers+r) = ((2^r : ℕ) : ℤ))
    (readPowersRegion : readerPowers+M ≤ lim.space)
    (readLeftRegion : leftTable+2^M ≤ lim.space) (readRightRegion : rightTable+2^M ≤ lim.space)
    (readLenL : (shiftsL.length : ℤ) ≤ lim.word) (readLenR : (shiftsR.length : ℤ) ≤ lim.word)
    (readLeft : WalshTranslationTableLoaded mem leftTable shiftsL
      (fun q shift => binaryTranslationGood (binaryLocatorIndex M k QL) Γ 0
        (walshVectorEquiv M q) capL shift))
    (readRight : WalshTranslationTableLoaded mem rightTable shiftsR
      (fun q shift => binaryTranslationGood (binaryLocatorIndex M k QR) Γ 0
        (walshVectorEquiv M q) capR shift))
    (readLookup : lookupCtx+3 ≤ lim.space)
    (readRouteRegion : routeCtx+10 ≤ lim.space)
    (readRegion : base+(2^M*2^M)*selectorPhysicalBandWidth good ≤ lim.space)
    (readLoaded : WalshPhysicalBandTableLoadedOf mem base order table)
    (readValue : ∀ (Q : ↥good) n f middle, |table Q.val n f middle| ≤ lim.word)
    (readRoute : route+3 ≤ lim.space)
    (readBandBase : base = arena+((side*blocks+block)*bands+bandIndex)*stride)
    (readArgBounds : ∀ a ∈ ([arena,side,blocks,block,bands,bandIndex,stride,4^k,2^k,
      selectorPhysicalBandWidth good] : List ℕ), (a : ℤ) ≤ lim.word)
    (readLookupArgs : ∀ a ∈ ([gamma,xi,dstN,dstO,M,k,M+k,2^M,routeCtx] : List ℕ),
      (a : ℤ) ≤ lim.word)
    (readGroup : (((side*blocks+block)*bands+bandIndex : ℕ) : ℤ) ≤ lim.word)
    (readBlocks : ((side*blocks+block : ℕ) : ℤ) ≤ lim.word)
    (readReadPrefix : dstN+(M+k) ≤ min lookupCtx routeCtx ∧ dstO+(M+k) ≤ min lookupCtx routeCtx ∧
      gamma+M*(M+k) ≤ min lookupCtx routeCtx ∧ xi+k*(M+k) ≤ min lookupCtx routeCtx ∧ readerPowers+M ≤ min lookupCtx routeCtx ∧
      leftTable+2^M ≤ min lookupCtx routeCtx ∧ rightTable+2^M ≤ min lookupCtx routeCtx)
    (readRouteDataSep : Apart route 3 routeCtx 10)
    (readTableRouteSep : Apart base ((2^M*2^M)*selectorPhysicalBandWidth good) routeCtx 10)
    (readRouteFr : fr ≤ routeCtx) (readLookupFr : fr ≤ lookupCtx)
    (readShiftLRegion : shiftTableL+shiftsL.length ≤ lim.space)
    (readShiftRRegion : shiftTableR+shiftsR.length ≤ lim.space)
    (readShiftL : ∀ a : Fin shiftsL.length, mem (shiftTableL+a.val) =
      ((walshWordIndex M (fun r => walshBitEquiv.symm (shiftsL.get a r))).val : ℤ))
    (readShiftR : ∀ b : Fin shiftsR.length, mem (shiftTableR+b.val) =
      ((walshWordIndex M (fun r => walshBitEquiv.symm (shiftsR.get b r))).val : ℤ))
    (readRouteSep : Apart routeCtx 10 lookupCtx 3)
    (readTableSep : Apart base ((2^M*2^M)*selectorPhysicalBandWidth good) lookupCtx 3)
    (readDecodeFr : route+4 ≤ routeFr) (readSavedFr : fr ≤ route)
    (readDecodeWidth : Emod.Pre lim (selectorPhysicalBandWidth good) readerV routeFr)
    (readDecodeLabels : Emod.Pre lim (2^k) readerV routeFr)
    (readMaxW : (selectorPhysicalBandWidth good : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (readMaxL : (2 : ℤ)^k*(2 : ℤ)^bits ≤ lim.word)
    (readDecodePow : Seg mem decodePowers (powList 2 bits))
    (readDecodeRegion : decodePowers+bits ≤ routeFr) (readDecodeSep : Apart decodePowers bits route 4)
    (readBeforeRoute :
      dstN+(M+k) ≤ route ∧ dstO+(M+k) ≤ route ∧
      gamma+M*(M+k) ≤ route ∧ xi+k*(M+k) ≤ route ∧ readerPowers+M ≤ route ∧
      leftTable+2^M ≤ route ∧ rightTable+2^M ≤ route ∧
      shiftTableL+shiftsL.length ≤ route ∧ shiftTableR+shiftsR.length ≤ route ∧
      base+(2^M*2^M)*selectorPhysicalBandWidth good ≤ route)
    (readMaskCtx : maskCtx+2 ≤ lim.space)
    (readMaskCap : ((2^(M+k) : ℕ) : ℤ) ≤ lim.word)
    (readPhase : Seg mem maskCtx (walshFixedPhaseMaskFields order ⟨QN,hQN⟩))
    (readPhaseKeyWord : |selectorFiniteMaskKey QN.val| ≤ lim.word)
    (readPhaseRankWord : ((order ⟨QN,hQN⟩).val : ℤ)+1 ≤ lim.word)
    (readContextFit : readerCtx+43 ≤ lim.space) (readLarge : (43 : ℤ) ≤ lim.word)
    (readWeightPow : ∀ a ≤ M+k, mem (weightPowers+a) = (2 : ℤ)^a)
    (readWeightRegion : weightPowers+(M+k)+1 ≤ fr) (readFr : fr ≤ lim.space)
    (readRun : |run| ≤ lim.word) (readWeight : (2 : ℤ)^(M+k) ≤ lim.word)
    (hReadPrefixFits : ∀ p n, (p,n) ∈ selectorLowNativeOperandReadRegions
      gamma xi readerPowers leftTable rightTable base (selectorPhysicalBandWidth good) shiftTableL
      shiftTableR shiftsL.length shiftsR.length decodePowers bits maskCtx readerCtx weightPowers M k → p+n ≤ fr) :
    let w := lowRunJoinOuter ((selectorLowWordRank 4 M).symm i,o)
      (selectorLowSharedOuterWordAt k a)
    let normal := w.1 ∘ (binaryLocatorIndex M k QN).symm
    let opposite := w.2 ∘ (binaryLocatorIndex M k QO).symm
    let frequency := walshRawAddress Ξ opposite 1
    let masked := walshMaskBand (walshTranslatedBand table (shiftsL.get translationL) (shiftsR.get translationR))
      (walshKeepTranslation Γ QL QR shiftsL shiftsR translationL translationR capL capR)
    let args := walshLocatorPhysicalArgs dstN dstO M k maskCtx gamma xi bandIndex
      (selectorPhysicalBandWidth good) route arena side blocks block bands stride lookupCtx routeCtx
      shiftTableL shiftTableR readerPowers leftTable rightTable translationL.val translationR.val routeFr decodePowers bits right
    Seg mem readerCtx args →
    (∀ (hc : (alignedNormalPrivate normal).card = M)
      (hg : (⟨alignedNormalPrivate normal,hc⟩ : WalshBandBlock M k) = QN),
      let rank := bandIndex*selectorPhysicalBandWidth good+
        (selectorPhysicalSuffixRankOf order
          (walshAcceptedNormalSuffix good normal hc (hg.symm ▸ hQN) frequency)).val
      rank ≤ readerV ∧ rank < 2^bits ∧ (rank : ℤ) ≤ lim.word) →
    (walshGlobalGood {QN} normal →
      |((2 : ℤ)^(alignedNormalRare normal).card *
        walshGlobalRead right {QN} Γ Ξ masked normal opposite)| ≤ lim.word) →

    Meets lim P entry d ((a : ℤ) :: (selectorLowOperandRowArgs μ ctx i.val).drop 1)
      mem (selectorLowCartesianOperandTime M k a rankBits bits 0)
      (fun ret out => ret = selectorLowRawBlock (selectorLowAlignedRaw right run {QN} Γ Ξ masked QN QO)
        o (selectorLowSharedOuterWordAt k a) i.val ∧ Kept mem out fr) := by
  intro w normal opposite frequency masked args hLoad hRanks hOutput
  have hKeyWord : |selectorFiniteMaskKey (alignedNormalPrivate normal)| ≤ lim.word := by
    let digit (i : ℕ) : ℕ :=
      if h : i < M+k then if ⟨i,h⟩ ∈ alignedNormalPrivate normal then 1 else 0 else 0
    have hKey := selectorKeyRank_lt (fun _ => 2) digit (M+k)
      (fun i hi => by simp only [digit,dif_pos hi]; split <;> decide)
    rw [selectorBinaryKeySpace] at hKey
    change |(selectorKeyRank (fun _ => 2) digit (M+k) : ℤ)| ≤ lim.word
    rw [abs_of_nonneg (by positivity)]
    exact (Nat.cast_le.mpr hKey.le).trans readMaskCap
  refine selectorLowPhaseCartesianOperand_meets i o QN QO right run Γ Ξ masked
    he ha (by omega) hWordsEntry hPack hDecode hUnpack hDiv hMod hQuot hScatter hJob
    hPre hPreN hPreO hRank hSize hRankBits hBits hMax hMax4 hPowers hc hLocN hLocO hLayout
    hScratch hTail ?_
  intro mid hN hO hPreserved
  refine selectorLowNativeOperand_of_frame_meets (μ := mem) (mem := mid)
    right run good order table ⟨QN,hQN⟩ Γ Ξ normal opposite QL QR shiftsL shiftsR translationL translationR
    capL capR readerCode (by omega) hN hO
    readΓ readΞ readNormal readOpp readGamma readXi readSpace readFour readInnerPow
    readOuterPow readPowers readPowersRegion readLeftRegion readRightRegion readLenL readLenR readLeft readRight
    readLookup readRouteRegion readRegion readLoaded readValue readRoute readBandBase readArgBounds readLookupArgs
    readGroup readBlocks readReadPrefix readRouteDataSep readTableRouteSep readRouteFr readLookupFr readShiftLRegion readShiftRRegion
    readShiftL readShiftR readRouteSep readTableSep readDecodeFr readSavedFr readDecodeWidth readDecodeLabels readMaxW
    readMaxL readDecodePow readDecodeRegion readDecodeSep readBeforeRoute readMaskCtx readMaskCap
    (walshFixedPhaseMaskFields_get order ⟨QN,hQN⟩ readPhase).1
    (walshFixedPhaseMaskFields_get order ⟨QN,hQN⟩ readPhase).2
    readPhaseKeyWord hKeyWord readPhaseRankWord readContextFit readLarge readWeightPow
    readWeightRegion readFr readRun readWeight
    (selectorWalshPhysicalContextFrame_of_seg rfl hLoad) hRanks hOutput ?_
  intro p n hRegion off hOff
  exact hPreserved (p+off) (by have := hReadPrefixFits p n hRegion; omega)


/-- With the exact shared Cartesian cell budget, root generation is
charged to the base-four input volume times a squared logarithm.
The counted coefficient jobs retain their separate support charge. -/
theorem selectorLowCartesianCanonicalBatch_time_le
    {lim : Limits} {M k context base count n rankBits bits maskLevels
      rankScale bitScale maskScale : ℕ}
    {keep : ℕ → Prop} {raw : AlignedRawHalf M k → ℤ}
    {opposite : Fin M → Fin 3}
    (L : SelectorLowPackedRootLayout lim M k context base (M+1) keep raw opposite)
    (readerExtra : ℕ) (request : Fin count → SelectorLowCanonicalJobSpec M k)
    (hM : M ≤ 3*(Nat.log 2 n+1)) (hk : k ≤ 3*(Nat.log 2 n+1))
    (hRankBits : rankBits ≤ rankScale*(Nat.log 2 n+1))
    (hBits : bits ≤ bitScale*(Nat.log 2 n+1))
    (hMask : maskLevels ≤ maskScale*(Nat.log 2 n+1))
    (hFuel : ∀ a < 4^k*3^k,
      L.fuel a ≤ selectorLowCartesianOperandTime M k a rankBits bits maskLevels+(165+readerExtra)) :
    115*(4^k*3^k)+(L.time+((155*(k+k)+55)*(∑ i : Fin count, (request i).terms)+
      count*(1220*(k+k)+805)+5)+40)+80 ≤
      (4^M*(4^k*3^k))*((13773+516*rankScale+593*bitScale+140*maskScale)*
        (Nat.log 2 n+1)^2+(1380+readerExtra))+
      (155*(k+k)+55)*(∑ i : Fin count, (request i).terms)+
      count*(1220*(k+k)+805)+130 := by
  have hRoot := L.context_time_uniform_le
    ((13773+516*rankScale+593*bitScale+140*maskScale)*(Nat.log 2 n+1)^2+(165+readerExtra))
    (fun a ha => (hFuel a ha).trans (Nat.add_le_add_right
      (selectorLowCartesianOperandTime_le ha hM hk hRankBits hBits hMask) (165+readerExtra)))
  have hRoot' := hRoot
  rw [show (13773+516*rankScale+593*bitScale+140*maskScale)*(Nat.log 2 n+1)^2+
      (165+readerExtra)+1215 =
      (13773+516*rankScale+593*bitScale+140*maskScale)*(Nat.log 2 n+1)^2+
      (1380+readerExtra) by ring] at hRoot' 
  omega


/-- Sum the executable root cost over the scheduled calls for one phase.
The volume bound supplies the phase-specific combinatorial estimate. -/
theorem selectorLowCartesianRootPhaseFuel_saved {Job : Type*}
    (C : ℝ) (hC : 0 ≤ C) (rankScale bitScale maskScale readerExtra : ℕ) :
    let K := ((13773+516*rankScale+593*bitScale+140*maskScale+1385+readerExtra : ℕ) : ℝ)
      * C * (2/Real.log 2)^2
    ∀ᶠ n : ℕ in Filter.atTop,
      ∀ (calls : Finset Job) (M k rootTime : Job → ℕ) (x saving : ℝ),
        0 ≤ x → x ≤ ((4460277595135337/10^17 : ℚ) : ℝ) →
        saving ∈ savedFullFoldPhaseSavings x →
        (∀ j ∈ calls, rootTime j ≤
          (4^(M j)*(4^(k j)*3^(k j)))*((13773+516*rankScale+593*bitScale+140*maskScale)*
            (Nat.log 2 n+1)^2+(1380+readerExtra))+5) →
        (∑ j ∈ calls, ((4^(M j)*(4^(k j)*3^(k j)) : ℕ) : ℝ)) ≤ C*(n : ℝ)^(3-saving) →
        (∑ j ∈ calls, (rootTime j : ℝ)) ≤ K*(n : ℝ)^(3-saving+1/10^13) ∧
        (∑ j ∈ calls, (rootTime j : ℝ)) ≤ K*(n : ℝ)^(29913519478954/10^13 : ℝ) := by
  let A := 13773+516*rankScale+593*bitScale+140*maskScale
  let B : ℝ := (2/Real.log 2)^2
  have hLog := (isLittleO_log_rpow_rpow_atTop (2 : ℝ)
    (show (0 : ℝ) < 1/10^13 by norm_num)).eventuallyLE
  have hLogNat := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually hLog
  dsimp only
  filter_upwards [hLogNat, Filter.eventually_ge_atTop (2 : ℕ)] with n hSmall hn
  intro calls M k rootTime x saving hx hxb hs hTime hVol
  let L := Nat.log 2 n+1
  let volume (j : Job) := 4^(M j)*(4^(k j)*3^(k j))
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hnPos : (0 : ℝ) < n := zero_lt_one.trans_le hnR
  have hLogSquared : (Real.log (n : ℝ))^2 ≤ (n : ℝ)^(1/10^13 : ℝ) := by
    apply (le_abs_self _).trans
    simpa [Real.rpow_two, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hnPos.le _)]
      using hSmall
  have hL : (L : ℝ) ≤ 2/Real.log 2*Real.log n := by
    have h := equalityStageBudget_log_le (degree := 1) hn (show n ≤ n^1 by simp)
    norm_num [L] at h ⊢
    exact h
  have hScale : (L : ℝ)^2 ≤ B*(n : ℝ)^(1/10^13 : ℝ) := calc
    _ ≤ (2/Real.log 2*Real.log n)^2 := pow_le_pow_left₀ (by positivity) hL 2
    _ = B*(Real.log n)^2 := by dsimp [B]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hLogSquared (by positivity)
  have hOne : 1 ≤ L^2 := Nat.succ_le_of_lt (by dsimp [L]; positivity)
  have hSingle (j : Job) (hj : j ∈ calls) : rootTime j ≤ (A+1385+readerExtra)*L^2*volume j := by
    have hv : 1 ≤ volume j := Nat.succ_le_of_lt (by dsimp [volume]; positivity)
    have hp : 1 ≤ L^2*volume j := Nat.mul_le_mul hOne hv
    calc
      _ ≤ volume j*(A*L^2+(1380+readerExtra))+5 := hTime j hj
      _ ≤ volume j*(A*L^2+(1380+readerExtra)*L^2)+5*(L^2*volume j) := by
        exact Nat.add_le_add (Nat.mul_le_mul_left _
          (Nat.add_le_add_left (by simpa using Nat.mul_le_mul_left (1380+readerExtra) hOne) _))
          (by simpa using Nat.mul_le_mul_left 5 hp)
      _ = _ := by ring
  have hFuel : (∑ j ∈ calls, (rootTime j : ℝ)) ≤
      ((A+1385+readerExtra : ℕ) : ℝ)*C*B*(n : ℝ)^(3-saving+1/10^13) := calc
    _ ≤ ∑ j ∈ calls, ((A+1385+readerExtra : ℕ) : ℝ)*(L : ℝ)^2*(volume j : ℝ) := by
      exact Finset.sum_le_sum fun j hj => by exact_mod_cast hSingle j hj
    _ = ((A+1385+readerExtra : ℕ) : ℝ)*(L : ℝ)^2*(∑ j ∈ calls, (volume j : ℝ)) := by
      rw [Finset.mul_sum]
    _ ≤ ((A+1385+readerExtra : ℕ) : ℝ)*(B*(n : ℝ)^(1/10^13 : ℝ))*(C*(n : ℝ)^(3-saving)) := by
      gcongr
    _ = _ := by rw [Real.rpow_add hnPos]; ring
  refine ⟨hFuel, hFuel.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))⟩
  apply Real.rpow_le_rpow_of_exponent_le hnR
  linarith only [savedFullFoldPhaseSavings_lower x hx hxb saving hs]


/-- Count a root schedule indexed by its side, block, physical band,
ordered mask pair, and copy index. The band width cancels one mask
factor and the base-four outer rank factor. -/
theorem selectorLowCartesianRootVolume_le_of_schedule
    {Job : Type*} (calls : Finset Job) {M k blocks bands masks copies outer : ℕ}
    (index : ↥calls → Fin 2 × Fin blocks × Fin bands × Fin masks × Fin masks × Fin copies)
    (hIndex : Function.Injective index)
    (hBand : bands*(masks*4^k) ≤ outer) :
    (∑ _j ∈ calls, 4^M*(4^k*3^k)) ≤ 2*blocks*outer*(masks*3^k)*4^M*copies := by
  have hCount := Fintype.card_le_of_injective index hIndex
  simp only [Fintype.card_coe, Fintype.card_prod, Fintype.card_fin] at hCount
  calc
    _ = calls.card*(4^M*(4^k*3^k)) := by simp [nsmul_eq_mul]
    _ ≤ (2*(blocks*(bands*(masks*(masks*copies)))))*(4^M*(4^k*3^k)) :=
      Nat.mul_le_mul_right _ hCount
    _ = bands*(masks*4^k)*(2*blocks*(masks*3^k)*4^M*copies) := by ring
    _ ≤ outer*(2*blocks*(masks*3^k)*4^M*copies) := Nat.mul_le_mul_right _ hBand
    _ = _ := by ring

/-- The complete ordered-pair count can use a coarser rate than the
analytic root ledger when its remaining dimension and copy factor
cost at most the displayed power. -/
theorem selectorLowCartesianRootCoarseRate_le
    (phase : ℝ) (hphase : phase ≤ fullFoldWitnessBlockExponent) :
    2-fullFoldWitnessBlockExponent+phase/2+
      (fullFoldWitnessBlockExponent+phase)*(111/10 : ℝ) ≤
      29913519478954/10^13-1/10^12 := by
  norm_num [fullFoldWitnessBlockExponent] at hphase ⊢
  linarith


/-- The padded-grid root volume has rate 11.05, with the channel cutoff
and the number of copies per channel retained as explicit factors. -/
theorem selectorLowCartesianRootVolume_grid_le
    {Job : Type*} (calls : Finset Job) {g blocks bands extra outer cutoff : ℕ}
    (hg : 0 < g) (good : Finset (WalshBandBlock (1000*g) (9107*g)))
    (index : ↥calls → Fin 2 × Fin blocks × Fin bands × Fin good.card × Fin good.card ×
      Fin ((lowRunChannels (1000*g) cutoff).card*extra))
    (hIndex : Function.Injective index)
    (hBand : bands*selectorPhysicalBandWidth good ≤ outer)
    (hCut : 0 < cutoff) (hHalf : cutoff-1 ≤ 1000*g)
    (hRatio : ((cutoff-1 : ℕ) : ℝ)/(2*(1000*g) : ℕ) ≤
      (8024864471460624/10^17 : ℝ)) :
    (∑ _j ∈ calls, ((4^(1000*g)*(4^(9107*g)*3^(9107*g)) : ℕ) : ℝ)) ≤
      (2*blocks*outer*cutoff*extra : ℝ)*((4 : ℝ)^(1000*g))^(221/20 : ℝ) := by
  let D := (4 : ℝ)^(1000*g)
  have hD : 1 ≤ D := one_le_pow₀ (by norm_num)
  have hDpos : 0 < D := zero_lt_one.trans_le hD
  have hVol := selectorLowCartesianRootVolume_le_of_schedule (M := 1000*g) calls index hIndex hBand
  have hDim := selectorCartesianRootDimension_grid_le hg good
  have hChannels := selectorLowChannels_le_entropyRate (1000*g) cutoff _ hCut hHalf
    (by norm_num) hRatio
  rw [show (2 : ℝ)^(2*(1000*g) : ℕ) = D by dsimp [D]; rw [pow_mul]; norm_num] at hChannels
  change _ ≤ (cutoff : ℝ)*D^(binomialEntropy 1 (8024864471460624/10^17)) at hChannels
  have hCopies : (((lowRunChannels (1000*g) cutoff).card*extra : ℕ) : ℝ) ≤
      ((cutoff : ℝ)*D^(41/100 : ℝ))*extra := by
    push_cast
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    refine hChannels.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    apply Real.rpow_le_rpow_of_exponent_le hD
    have he := savedFullFoldLowEntropy_upper
    norm_num at he ⊢
    linarith
  calc
    _ ≤ (2*blocks*outer : ℝ)*((good.card*3^(9107*g)*4^(1000*g) : ℕ) : ℝ)*
        (((lowRunChannels (1000*g) cutoff).card*extra : ℕ) : ℝ) := by
      exact_mod_cast (by simpa only [Nat.mul_assoc] using hVol :
        (∑ _j ∈ calls, 4^(1000*g)*(4^(9107*g)*3^(9107*g))) ≤
          2*blocks*outer*(good.card*3^(9107*g)*4^(1000*g))*
            ((lowRunChannels (1000*g) cutoff).card*extra))
    _ ≤ (2*blocks*outer : ℝ)*D^(266/25 : ℝ)*(((cutoff : ℝ)*D^(41/100 : ℝ))*extra) := by
      gcongr
    _ = _ := by
      rw [show (2*(blocks : ℝ)*outer)*D^(266/25 : ℝ)*((cutoff*D^(41/100 : ℝ))*extra) =
        (2*blocks*outer*cutoff*extra)*(D^(266/25 : ℝ)*D^(41/100 : ℝ)) by ring, ← Real.rpow_add hDpos]
      norm_num [D]


/-- Instantiate the copy factor with the two canonical half-weight
translation ordinals, retaining their exact polynomial cost. -/
theorem selectorLowCartesianRootVolume_translated_grid_le
    {Job : Type*} (calls : Finset Job) {g blocks bands outer cutoff : ℕ}
    (hg : 0 < g) (good : Finset (WalshBandBlock (1000*g) (9107*g)))
    (Γ : Matrix (Fin (1000*g)) (Fin (1000*g+9107*g)) (ZMod 2))
    (hgood : ∀ Q ∈ good, goodRestriction (binaryLocatorIndex (1000*g) (9107*g) Q) Γ = true)
    (hBand : bands*selectorPhysicalBandWidth good ≤ outer)
    (hCut : 0 < cutoff) (hHalf : cutoff-1 ≤ 1000*g)
    (hRatio : ((cutoff-1 : ℕ) : ℝ)/(2*(1000*g) : ℕ) ≤ (8024864471460624/10^17 : ℝ)) :
    let bits := 2*(1000*g)+9107*g+1
    let shifts := walshTranslationList good Γ ((1000*g)/2) bits
    ∀ (index : ↥calls → Fin 2 × Fin blocks × Fin bands × Fin good.card × Fin good.card ×
        Fin ((lowRunChannels (1000*g) cutoff).card*shifts.length^2)),
      Function.Injective index →
      (∑ _j ∈ calls, ((4^(1000*g)*(4^(9107*g)*3^(9107*g)) : ℕ) : ℝ)) ≤
        (2*blocks*outer*cutoff*(9*bits^2) : ℝ)*((4 : ℝ)^(1000*g))^(221/20 : ℝ) := by
  intro bits shifts index hIndex
  have hCopies : shifts.length^2 ≤ 9*bits^2 :=
    (walshTranslationPairCount_canonical_half good Γ hgood).1
  have hVolume := selectorLowCartesianRootVolume_grid_le calls hg good index hIndex hBand hCut hHalf hRatio
  have hCopiesR : (shifts.length : ℝ)^2 ≤ 9*(bits : ℝ)^2 := by exact_mod_cast hCopies
  refine hVolume.trans ?_
  push_cast
  gcongr


/-- Lift an entire translated root schedule to the saved endpoint.
The fifth power of the logarithm accounts for the cutoff, two translation
ordinals, and two powers in the executable cell cost. -/
theorem selectorLowCartesianTranslatedRootPhaseFuel_saved {Job : Type*}
    (B N A : ℝ) (hB : 0 ≤ B) (hN : 0 ≤ N) (hA : 0 ≤ A) (cellConstant : ℕ) :
    let K := (72*36^2 : ℝ)*cellConstant*B*N*A^(221/20 : ℝ)*(2/Real.log 2)^5
    ∀ᶠ n : ℕ in Filter.atTop,
      ∀ (calls : Finset Job) (rootTime : Job → ℕ) (phase : ℝ)
        (g blocks bands outer cutoff : ℕ) (good : Finset (WalshBandBlock (1000*g) (9107*g)))
        (Γ : Matrix (Fin (1000*g)) (Fin (1000*g+9107*g)) (ZMod 2)),
        let bits := 2*(1000*g)+9107*g+1
        let shifts := walshTranslationList good Γ ((1000*g)/2) bits
        ∀ (index : ↥calls → Fin 2 × Fin blocks × Fin bands × Fin good.card × Fin good.card ×
            Fin ((lowRunChannels (1000*g) cutoff).card*shifts.length^2)),
          Function.Injective index →
          (∀ Q ∈ good, goodRestriction (binaryLocatorIndex (1000*g) (9107*g) Q) Γ = true) →
          bands*selectorPhysicalBandWidth good ≤ outer →
          0 < g → 1000*g ≤ 3*(Nat.log 2 n+1) →
          0 < cutoff → cutoff-1 ≤ 1000*g →
          ((cutoff-1 : ℕ) : ℝ)/(2*(1000*g) : ℕ) ≤ (8024864471460624/10^17 : ℝ) →
          0 ≤ phase → phase ≤ fullFoldWitnessBlockExponent →
          (blocks : ℝ) ≤ B*(n : ℝ)^(1-fullFoldWitnessBlockExponent) →
          (outer : ℝ) ≤ N*(n : ℝ)^(1+phase/2) →
          (4 : ℝ)^(1000*g) ≤ A*(n : ℝ)^(fullFoldWitnessBlockExponent+phase) →
          (∀ j ∈ calls, rootTime j ≤
            cellConstant*(Nat.log 2 n+1)^2*(4^(1000*g)*(4^(9107*g)*3^(9107*g)))) →
          (∑ j ∈ calls, (rootTime j : ℝ)) ≤ K*(n : ℝ)^(29913519478954/10^13 : ℝ) := by
  have hLog := (isLittleO_log_rpow_rpow_atTop (5 : ℝ)
    (show (0 : ℝ) < 1/10^12 by norm_num)).eventuallyLE
  have hLogNat := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually hLog
  dsimp only
  filter_upwards [hLogNat, Filter.eventually_ge_atTop (2 : ℕ)] with n hSmall hn
  intro calls rootTime phase g blocks bands outer cutoff good Γ index hIndex hGood hBand hg hG
    hCut hHalf hRatio hphase0 hphase hBlocks hOuter hDim hTime
  let b := fullFoldWitnessBlockExponent
  let L := Nat.log 2 n+1
  let bits := 2*(1000*g)+9107*g+1
  let D := (4 : ℝ)^(1000*g)
  let rate := 2-b+phase/2+(b+phase)*(221/20 : ℝ)
  let C := (72*36^2 : ℝ)*cellConstant*B*N*A^(221/20 : ℝ)
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hnPos : (0 : ℝ) < n := zero_lt_one.trans_le hnR
  have hBits : (bits : ℝ) ≤ 36*(L : ℝ) := by
    exact_mod_cast (show bits ≤ 36*L by dsimp [bits,L] at *; omega)
  have hCutoff : (cutoff : ℝ) ≤ 4*(L : ℝ) := by
    exact_mod_cast (show cutoff ≤ 4*L by dsimp [L] at *; omega)
  have hVol := selectorLowCartesianRootVolume_translated_grid_le calls hg good Γ hGood
    hBand hCut hHalf hRatio index hIndex
  have hPower : D^(221/20 : ℝ) ≤ A^(221/20 : ℝ)*(n : ℝ)^((b+phase)*(221/20 : ℝ)) := by
    calc
      _ ≤ (A*(n : ℝ)^(b+phase))^(221/20 : ℝ) :=
        Real.rpow_le_rpow (by positivity) hDim (by norm_num)
      _ = _ := by rw [Real.mul_rpow hA (by positivity), Real.rpow_mul hnPos.le]
  have hFuel : (∑ j ∈ calls, (rootTime j : ℝ)) ≤ C*(L : ℝ)^5*(n : ℝ)^rate := calc
    _ ≤ ∑ j ∈ calls, (cellConstant : ℝ)*(L : ℝ)^2*
        ((4^(1000*g)*(4^(9107*g)*3^(9107*g)) : ℕ) : ℝ) := by
      exact Finset.sum_le_sum fun j hj => by exact_mod_cast hTime j hj
    _ ≤ (cellConstant : ℝ)*(L : ℝ)^2*(2*blocks*outer*cutoff*(9*(bits : ℝ)^2)*D^(221/20 : ℝ)) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left hVol (by positivity)
    _ ≤ (cellConstant : ℝ)*(L : ℝ)^2*(2*(B*(n : ℝ)^(1-b))*(N*(n : ℝ)^(1+phase/2))*
        (4*(L : ℝ))*(9*(36*(L : ℝ))^2)*(A^(221/20 : ℝ)*(n : ℝ)^((b+phase)*(221/20 : ℝ)))) := by
      gcongr
    _ = _ := by
      rw [show (n : ℝ)^rate = (n : ℝ)^(1-b)*(n : ℝ)^(1+phase/2)*
          (n : ℝ)^((b+phase)*(221/20 : ℝ)) by
        rw [← Real.rpow_add hnPos, ← Real.rpow_add hnPos]; congr 1; dsimp [rate]; ring]
      dsimp [C]
      ring
  have hLogPow : (Real.log (n : ℝ))^5 ≤ (n : ℝ)^(1/10^12 : ℝ) := by
    apply (le_abs_self _).trans
    simpa [Real.rpow_natCast, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hnPos.le _)] using hSmall
  have hL : (L : ℝ) ≤ 2/Real.log 2*Real.log n := by
    have h := equalityStageBudget_log_le (degree := 1) hn (show n ≤ n^1 by simp)
    norm_num [L] at h ⊢
    exact h
  have hRate : rate+1/10^12 ≤ (29913519478954/10^13 : ℝ) := by
    have h := selectorLowCartesianRootCoarseRate_le phase hphase
    have hb : 0 ≤ b := by norm_num [b, fullFoldWitnessBlockExponent]
    have hcomp := mul_le_mul_of_nonneg_left (by norm_num : (221/20 : ℝ) ≤ 111/10)
      (add_nonneg hb hphase0)
    dsimp [rate,b] at *
    linarith
  calc
    _ ≤ C*(L : ℝ)^5*(n : ℝ)^rate := hFuel
    _ ≤ C*(2/Real.log 2*Real.log n)^5*(n : ℝ)^rate := by gcongr
    _ = C*(2/Real.log 2)^5*(Real.log n)^5*(n : ℝ)^rate := by rw [mul_pow]; ring
    _ ≤ C*(2/Real.log 2)^5*(n : ℝ)^(1/10^12 : ℝ)*(n : ℝ)^rate := by
      have hC : 0 ≤ C := by dsimp [C]; positivity
      gcongr
    _ = C*(2/Real.log 2)^5*(n : ℝ)^(rate+1/10^12) := by
      rw [Real.rpow_add hnPos rate (1/10^12 : ℝ)]
      ring
    _ ≤ _ := by
      have hC : 0 ≤ C := by dsimp [C]; positivity
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hnR hRate) (by positivity)


/-- Use the native packed dimensions and charge the last padded band.
The remaining call-index hypothesis identifies each executable call
with one side, block, band, mask pair, channel, and translation pair. -/
theorem selectorLowCartesianNativeRootPhaseFuel_saved {Job : Type*}
    (A : ℝ) (hA : 0 ≤ A) (cellConstant : ℕ) :
    let C := 2*(4 : ℝ)^1000*A
    let K := (72*36^2 : ℝ)*cellConstant*2*(4*A^(1/2 : ℝ))*C^(221/20 : ℝ)*
      (2/Real.log 2)^5
    ∀ᶠ n : ℕ in Filter.atTop,
      ∀ (x : Light.Filter2.OracleInst) (hp : 0 < x.p) (index cutoff : ℕ) (phase : ℝ),
        x.n = n → 1 < x.p → x.s = fullFoldWitnessBlock n →
        0 ≤ phase → phase ≤ fullFoldWitnessBlockExponent →
        (x.p : ℝ) ≤ A*(n : ℝ)^phase →
        let layout := oracleUnitPackedLayout x index hp
        let g := selectorPhysicalBandCount layout.middleBits 1000
        let M := 1000*g
        let k := 9107*g
        let outer := x.n*layout.side
        let bits := 2*M+k+1
        ∀ (good : Finset (WalshBandBlock M k)) (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2)),
          let W := selectorPhysicalBandWidth good
          let bands := selectorPhysicalBandCount outer W
          let shifts := walshTranslationList good Γ (M/2) bits
          ∀ (calls : Finset Job) (rootTime : Job → ℕ)
            (route : ↥calls → Fin 2 × Fin (walshNativeBlockCount x.n x.s) × Fin bands ×
              Fin good.card × Fin good.card × Fin ((lowRunChannels M cutoff).card*shifts.length^2)),
            Function.Injective route →
            (∀ Q ∈ good, goodRestriction (binaryLocatorIndex M k Q) Γ = true) →
            0 < W → W ≤ outer →
            0 < cutoff → cutoff-1 ≤ M →
            ((cutoff-1 : ℕ) : ℝ)/(2*M : ℕ) ≤ (8024864471460624/10^17 : ℝ) →
            (∀ j ∈ calls, rootTime j ≤ cellConstant*(Nat.log 2 n+1)^2*(4^M*(4^k*3^k))) →
            (∑ j ∈ calls, (rootTime j : ℝ)) ≤ K*(n : ℝ)^(29913519478954/10^13 : ℝ) := by
  intro C K
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hPref : ∀ᶠ n : ℕ in Filter.atTop, C ≤ (n : ℝ) :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (Filter.eventually_ge_atTop C)
  filter_upwards [selectorLowCartesianTranslatedRootPhaseFuel_saved (Job := Job)
    2 (4*A^(1/2 : ℝ)) C (by norm_num) (by positivity) hC cellConstant,
    hPref, Filter.eventually_ge_atTop (1 : ℕ)] with n hBound hLarge hn
  intro x hp index cutoff phase hnEq hp' hs hphase0 hphase hUpper layout g M k outer bits
    good Γ W bands shifts calls rootTime route hRoute hGood hW hFit hCut hHalf hRatio hTime
  subst n
  have hs0 : 0 < x.s := by rw [hs]; exact (fullFoldWitnessBlock_bounds hn).2.2.1
  have hRawBits : 0 < layout.middleBits := by
    change 0 < Nat.clog 4 (x.s*x.p)
    apply (Nat.lt_clog_iff_pow_lt (by decide : 1 < 4)).mpr
    simpa using hp'.trans_le (by simpa using Nat.mul_le_mul_right x.p hs0)
  have hg : 0 < g := by
    have hh := (selectorPhysicalBandCount_pad (N := layout.middleBits) (by decide : 0 < 1000)).1
    change layout.middleBits ≤ g*1000 at hh
    omega
  have hPad : bands*W ≤ 2*outer := by
    have hh := (selectorPhysicalBandCount_pad (N := outer) hW).2
    change bands*W < outer+W at hh
    omega
  have hMiddle : M ≤ 3*(Nat.log 2 x.n+1) := by
    have h := selectorPhysicalGrid_witnessBits_le (index := index) hp hn hs phase A hA hUpper hphase hLarge
    change M ≤ Nat.log 2 x.n+1 at h
    omega
  have hBlocks : (walshNativeBlockCount x.n x.s : ℝ) ≤
      2*(x.n : ℝ)^(1-fullFoldWitnessBlockExponent) := by
    rw [hs]
    exact selectorWitnessBlockCount_le hn
  have hOuter : ((2*outer : ℕ) : ℝ) ≤ (4*A^(1/2 : ℝ))*(x.n : ℝ)^(1+phase/2) := by
    have h := selectorPhysicalOuter_witnessVolume_le (index := index) hp hn phase A hA hUpper
    change (outer : ℝ) ≤ _ at h
    rw [Nat.cast_mul, Nat.cast_ofNat]
    exact (mul_le_mul_of_nonneg_left h (by norm_num)).trans_eq (by ring)
  exact hBound calls rootTime phase g (walshNativeBlockCount x.n x.s) bands (2*outer) cutoff
    good Γ route hRoute hGood hPad hg hMiddle hCut hHalf hRatio hphase0 hphase hBlocks hOuter
    (selectorPhysicalGrid_witnessVolume_le (index := index) hp hn hs phase A hA hUpper) hTime


private def selectorLowCartesianPhaseArg (j : ℕ) : Expr :=
  if j = 5 then v 2 else M (v 3 +' k j)

/-- Load one root phase's batch arguments. The sweep supplies the actual
output address in the coefficient destination slot. -/
def selectorLowCartesianPhaseJobBody (pBatch : ℕ) : Stmt :=
  .set 3 (v 0 +' k 18 *' v 1) ;;
  .call pBatch ((List.range 18).map selectorLowCartesianPhaseArg) 0

def selectorLowCartesianPhaseJobArgs (μ : ℕ → ℤ) (table row dst : ℕ) : List ℤ :=
  (List.range 18).map fun j => if j = 5 then (dst : ℤ) else μ (table+18*row+j)

theorem selectorLowCartesianPhaseJob_meets {lim : Limits} {P : Program}
    {d entry pBatch table row dst fuel : ℕ} {μ : ℕ → ℤ} {post : ℤ → (ℕ → ℤ) → Prop}
    (he : P[entry]? = some (selectorLowCartesianPhaseJobBody pBatch))
    (hDepth : d < lim.depth) (hRow : table+18*row+18 ≤ lim.space)
    (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hRun : Meets lim P pBatch (d+1) (selectorLowCartesianPhaseJobArgs μ table row dst) μ fuel post) :
    Meets lim P entry d [table,row,dst] μ (fuel+165) post := by
  let addr := table+18*row
  have hAddr : (addr : ℤ) = (table : ℤ)+18*row := by simp [addr,Nat.cast_add,Nat.cast_mul]
  have hSafe (j : ℕ) (hj : j < 18) :
      (selectorLowCartesianPhaseArg j).Safe lim ⟨frame [table,row,dst,addr],μ⟩ := by
    by_cases h : j = 5
    · simp [selectorLowCartesianPhaseArg,h,Expr.Safe]
    · simp [selectorLowCartesianPhaseArg,h,Expr.Safe,Limits.Addr,abs_le]
      dsimp [addr]
      omega
  have hRead (j : ℕ) :
      (selectorLowCartesianPhaseArg j).val ⟨frame [table,row,dst,addr],μ⟩ =
        if j = 5 then (dst : ℤ) else μ (table+18*row+j) := by
    by_cases h : j = 5
    · simp [selectorLowCartesianPhaseArg,h,Expr.val]
    · simp only [selectorLowCartesianPhaseArg,h,ite_false,Expr.val,Op.eval]
      change μ ((addr : ℤ)+(j : ℤ)).toNat = _
      rw [← Nat.cast_add,Int.toNat_natCast]
  have hArgsCost : (List.map (Expr.cost ∘ selectorLowCartesianPhaseArg) (List.range 18)).sum ≤ 135 := by
    decide +kernel
  apply Meets.of_body he
  unfold selectorLowCartesianPhaseJobBody
  light_set (addr : ℤ) using hAddr
  refine Ends.callTo hRun (fun _ _ h => h) ?_ hDepth ?_
  · constructor
    · intro e he
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp he
      exact hSafe j (List.mem_range.mp hj)
    · unfold selectorLowCartesianPhaseJobArgs
      rw [List.map_map]
      exact List.map_congr_left (fun j _ => hRead j)
  · simp only [List.map_map, Expr.cost]
    omega

/-- Sweep the phase records once in their supplied order and reuse the
same root scratch across calls. The packed coefficient outputs from
all preceding phases remain live. -/
theorem selectorLowCartesianPhaseSchedule_meets {lim : Limits} {P : Program}
    {entry pJob pBatch d table base count width : ℕ} {μ : ℕ → ℤ}
    (cell : ℕ → ℕ → ℤ) (keep : ℕ → Prop) (cost : ℕ → ℕ)
    (he : P[entry]? = some (selectorLowOuterBlocksBody pJob))
    (hJob : P[pJob]? = some (selectorLowCartesianPhaseJobBody pBatch))
    (hDepth : d+1 < lim.depth)
    (hTable : table+18*count ≤ lim.space)
    (hOutput : base+count*width ≤ lim.space)
    (hCount : (count : ℤ) ≤ lim.word) (hWidth : (width : ℤ) ≤ lim.word)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hOne : (1 : ℤ) ≤ lim.word)
    (hKeepTable : ∀ row < count, ∀ j < 18, keep (table+18*row+j))
    (hBatch : ∀ row < count, ∀ mid,
      (∀ z, keep z → mid z = μ z) →
      Meets lim P pBatch (d+2) (selectorLowCartesianPhaseJobArgs μ table row (base+row*width))
        mid (cost row)
        (fun _ out => (∀ i < width, out (base+row*width+i) = cell row i) ∧
          ∀ i, (keep i ∨ base ≤ i ∧ i < base+row*width) → out i = mid i)) :
    Meets lim P entry d [table,base,count,width,0] μ
      ((∑ row ∈ Finset.range count, (cost row+220))+5)
      (fun _ out => (∀ row < count, ∀ i < width, out (base+row*width+i) = cell row i) ∧
        ∀ i, keep i → out i = μ i) := by
  have hEnd : ((base+count*width : ℕ) : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr hOutput).trans hSpace
  simpa only [Nat.add_assoc] using
    (selectorLowOuterBlocks_meets cell keep (fun row => cost row+165)
      he (by omega) hCount hWidth hEnd hOne (by
        intro row hRow mid hMid
        have hAddr := Nat.mul_le_mul_left 18 (Nat.succ_le_of_lt hRow)
        rw [Nat.mul_succ] at hAddr
        have hArgs : selectorLowCartesianPhaseJobArgs mid table row (base+row*width) =
            selectorLowCartesianPhaseJobArgs μ table row (base+row*width) := by
          unfold selectorLowCartesianPhaseJobArgs
          apply List.map_congr_left
          intro j hj
          split
          · rfl
          · exact hMid _ (hKeepTable row hRow j (List.mem_range.mp hj))
        apply selectorLowCartesianPhaseJob_meets hJob (by omega) (by omega) hSpace
        rw [hArgs]
        exact hBatch row hRow mid hMid))


/-- The linear sweep uses the product order of sides, blocks, bands,
ordered masks, and the packed channel and translation coordinate. -/
def selectorLowCartesianPhaseRank (blocks bands masks copies : ℕ) :
    (Fin 2 × Fin blocks × Fin bands × Fin masks × Fin masks × Fin copies) ≃
      Fin (2*(blocks*(bands*(masks*(masks*copies))))) :=
  (Equiv.prodCongr (Equiv.refl _) (
    (Equiv.prodCongr (Equiv.refl _) (
      (Equiv.prodCongr (Equiv.refl _) (
        (Equiv.prodCongr (Equiv.refl _) finProdFinEquiv).trans finProdFinEquiv
      )).trans finProdFinEquiv
    )).trans finProdFinEquiv
  )).trans finProdFinEquiv

/-- One coordinate is reserved for each channel and each ordered pair of
translation ordinals, using the same product rank as the phase sweep. -/
def selectorLowCartesianPhaseCopyRank (channels shifts : ℕ) :
    (Fin channels × Fin shifts × Fin shifts) ≃ Fin (channels*shifts^2) :=
  ((Equiv.prodCongr (Equiv.refl _) finProdFinEquiv).trans finProdFinEquiv).trans
    (finCongr (by rw [pow_two]))


/-- Unpacking uses five quotient/remainder splits. The formulas are
valid for every actual phase rank, including singleton axes. -/
theorem selectorLowCartesianPhaseRank_decode {blocks bands masks copies : ℕ}
    (r : Fin (2*(blocks*(bands*(masks*(masks*copies)))))) :
    let p := (selectorLowCartesianPhaseRank blocks bands masks copies).symm r
    let maskPair := masks*(masks*copies)
    p.1.val = r.val/(blocks*(bands*maskPair)) ∧
    p.2.1.val = r.val%(blocks*(bands*maskPair))/(bands*maskPair) ∧
    p.2.2.1.val = r.val%(blocks*(bands*maskPair))%(bands*maskPair)/maskPair ∧
    p.2.2.2.1.val = r.val%(blocks*(bands*maskPair))%(bands*maskPair)%maskPair/(masks*copies) ∧
    p.2.2.2.2.1.val = r.val%(blocks*(bands*maskPair))%(bands*maskPair)%maskPair%(masks*copies)/copies ∧
    p.2.2.2.2.2.val = r.val%(blocks*(bands*maskPair))%(bands*maskPair)%maskPair%(masks*copies)%copies := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem selectorLowCartesianPhaseCopyRank_decode {channels shifts : ℕ} (r : Fin (channels*shifts^2)) :
    let p := (selectorLowCartesianPhaseCopyRank channels shifts).symm r
    p.1.val = r.val/(shifts*shifts) ∧
    p.2.1.val = r.val%(shifts*shifts)/shifts ∧
    p.2.2.val = r.val%(shifts*shifts)%shifts := by
  exact ⟨rfl,rfl,rfl⟩


/-- Decode from most to least significant coordinate. The quotient is
the next coordinate and the remainder is the next packed suffix. -/
def selectorLowPhaseDecodeBody (pDivmod : ℕ) : Stmt :=
  .store (v 6) (v 0) ;;
  .for 8 (v 7)
    (.call pDivmod [v 0,M (v 1 +' v 8),v 2,v 3,v 4,v 6] 9 ;;
     .set 0 (M (v 6)) ;;
     .store (v 5 +' v 8) (v 9)) ;;
  .set 0 (k 0)

def selectorLowPhaseDecodeSuffix (divisor : ℕ → ℕ) (rank : ℕ) : ℕ → ℕ
  | 0 => rank
  | j+1 => selectorLowPhaseDecodeSuffix divisor rank j % divisor j

private theorem selectorLowPhaseDecodeSuffix_le (divisor : ℕ → ℕ) (rank j : ℕ) :
    selectorLowPhaseDecodeSuffix divisor rank j ≤ rank := by
  induction j with
  | zero => exact le_rfl
  | succ j ih => exact (Nat.mod_le _ _).trans ih

def selectorLowPhaseDecodeTime (count rankBits bits : ℕ) : ℕ :=
  count*(43*rankBits+29*bits+200)+30

theorem selectorLowPhaseDecode_meets
    {lim : Limits} {P : Program}
    {d entry pDivmod pMod pQuot rank rankBits fr powers bits dst count divisors V : ℕ}
    {μ : ℕ → ℤ} (divisor : ℕ → ℕ)
    (he : P[entry]? = some (selectorLowPhaseDecodeBody pDivmod))
    (hDiv : P[pDivmod]? = some (selectorNatDivmodBody pMod pQuot))
    (hMod : P[pMod]? = some emodBody) (hQuot : P[pQuot]? = some exactQuotientBody)
    (hDepth : d+1 < lim.depth)
    (hPre : ∀ j < count, Emod.Pre lim (divisor j) V fr)
    (hRank : rank ≤ V) (hRankBits : rank < 2^rankBits) (hBits : rank < 2^bits)
    (hMax : ∀ j < count, (divisor j : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hPowers : Seg μ powers (powList 2 bits)) (hPowerFit : powers+bits ≤ fr)
    (hDivisors : ∀ j < count, μ (divisors+j) = (divisor j : ℤ))
    (hDivisorFit : divisors+count ≤ fr) (hDst : dst+count+1 ≤ fr)
    (hPowerSep : Apart powers bits dst (count+1))
    (hDivisorSep : Apart divisors count dst (count+1))
    (hFr : fr ≤ lim.space) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hWord : (rank : ℤ) ≤ lim.word) :
    Meets lim P entry d [rank,divisors,fr,powers,bits,dst,((dst+count : ℕ) : ℤ),count] μ
      (selectorLowPhaseDecodeTime count rankBits bits)
      (fun _ out =>
        (∀ j < count, out (dst+j) = ((selectorLowPhaseDecodeSuffix divisor rank j/divisor j : ℕ) : ℤ)) ∧
        out (dst+count) = (selectorLowPhaseDecodeSuffix divisor rank count : ℤ) ∧
        ∀ z < fr, Outside dst (count+1) z → out z = μ z) := by
  let suffix := selectorLowPhaseDecodeSuffix divisor rank
  let state (j : ℕ) (digit : ℤ) (mem : ℕ → ℤ) :=
    State.mk (frame [suffix j,divisors,fr,powers,bits,dst,((dst+count : ℕ) : ℤ),count,j,digit]) mem
  let Inv := fun j σ => ∃ digit mem, σ = state j digit mem ∧
    (∀ i < j, mem (dst+i) = ((suffix i/divisor i : ℕ) : ℤ)) ∧
    mem (dst+count) = (suffix j : ℤ) ∧
    ∀ z < fr, Outside dst (count+1) z → mem z = μ z
  have hc : (count : ℤ) ≤ lim.word := by omega
  apply Meets.of_body he
  unfold selectorLowPhaseDecodeBody selectorLowPhaseDecodeTime
  light_store (dst+count) (rank : ℤ)
  refine Ends.next (count*(43*rankBits+29*bits+200)+20)
    (Ends.for Inv count (43*rankBits+29*bits+190) ?_ ?_ ?_ ?_ hc ?_) ?_
  · refine ⟨0,Function.update μ (dst+count) (rank : ℤ),?_,?_,by simp [suffix,selectorLowPhaseDecodeSuffix],?_⟩
    · simp [state,suffix,selectorLowPhaseDecodeSuffix,update_frame_setLocal,setLocal]
      exact (frame_append_zeros [↑rank,↑divisors,↑fr,↑powers,↑bits,↑dst,↑(dst+count),↑count,0] 1).symm
    · omega
    · intro z _ ho
      rw [Function.update_of_ne (by unfold Outside at ho; omega)]
  · rintro j σ hj _ ⟨digit,mem,rfl,hDone,hRem,hFrame⟩
    have hPow : Seg mem powers (powList 2 bits) := by
      apply hPowers.congr
      intro i hi
      rw [length_powList] at hi
      exact hFrame _ (by omega) (by unfold Outside; unfold Apart at hPowerSep; omega)
    have hDivisor : mem (divisors+j) = (divisor j : ℤ) :=
      (hFrame _ (by omega) (by unfold Outside; unfold Apart at hDivisorSep; omega)).trans (hDivisors j hj)
    have hS := selectorLowPhaseDecodeSuffix_le divisor rank j
    have hRun := selectorNatDivmod_meets (d := d+1) (μ := mem) (dst := dst+count)
      hDiv hMod hQuot hDepth (hPre j hj) (hS.trans hRank)
      ((Nat.div_le_self ..).trans_lt (hS.trans_lt hBits)) (hMax j hj)
      hPow hPowerFit (by omega)
    have hjTime : selectorNatDivmodTime (selectorLowPhaseDecodeSuffix divisor rank j) (divisor j) bits ≤ 43*rankBits+29*bits+80 := by
      have hr : emodRounds (selectorLowPhaseDecodeSuffix divisor rank j) (divisor j) ≤ rankBits := by
        rw [emodRounds,Nat.size_le]
        exact (Nat.div_le_self _ _).trans_lt (hS.trans_lt hRankBits)
      unfold selectorNatDivmodTime emodTime exactQuotientTime
      omega
    have hQuotWord : ((selectorLowPhaseDecodeSuffix divisor rank j/divisor j : ℕ) : ℤ) ≤ lim.word := by
      exact (Int.ofNat_le.mpr ((Nat.div_le_self ..).trans hS)).trans hWord
    have hRemainderWord : ((suffix (j+1) : ℕ) : ℤ) ≤ lim.word :=
      (Int.ofNat_le.mpr (selectorLowPhaseDecodeSuffix_le divisor rank (j+1))).trans hWord
    light_call hRun using state,suffix,hDivisor,Nat.cast_add with ret out hPost
    obtain ⟨rfl,hStored,hKeep⟩ := hPost
    have hStep : out (dst+count) = (suffix (j+1) : ℤ) := hStored
    light_set (suffix (j+1) : ℤ) using state,hStep
    light_store (dst+j) ((selectorLowPhaseDecodeSuffix divisor rank j/divisor j : ℕ) : ℤ) using state,suffix,Nat.cast_add
    refine ⟨?_,((suffix j/divisor j : ℕ) : ℤ),
      Function.update out (dst+j) ((suffix j/divisor j : ℕ) : ℤ),?_,?_,?_,?_⟩
    · simp [setLocal,frame]
    · simp [state,suffix,update_frame_setLocal,setLocal,Nat.cast_add]
    · intro i hi
      by_cases hij : i = j
      · subst i
        simp
      · rw [Function.update_of_ne (by omega),hKeep _ (by omega) (by omega)]
        exact hDone i (by omega)
    · rw [Function.update_of_ne (by omega)]
      exact hStep
    · intro z hz ho
      unfold Outside at ho
      rw [Function.update_of_ne (by omega),hKeep _ hz (by omega)]
      exact hFrame z hz ho
  · rintro _ _ ⟨digit,mem,rfl,hDone,hRem,hFrame⟩
    exact Ends.setTo 0 ⟨hDone,hRem,hFrame⟩ (by light_side [state]) (by light_time)
  · rintro _ _ _ _ ⟨digit,mem,rfl,_,_,_⟩
    light_side [state]
  · light_time
  · light_time


/-- Suffix divisors for the six phase coordinates and the two splits of
the final packed channel and translation coordinate. -/
def selectorLowCartesianPhaseDivisors (blocks bands masks channels shifts : ℕ) : List ℕ :=
  let copies := channels*shifts^2
  let tail := masks*(masks*copies)
  [blocks*(bands*tail),bands*tail,tail,masks*copies,copies,shifts*shifts,shifts]

theorem selectorLowCartesianPhaseDecode_values {blocks bands masks channels shifts : ℕ}
    (r : Fin (2*(blocks*(bands*(masks*(masks*(channels*shifts^2)))))))
    (dst : ℕ) (out : ℕ → ℤ) :
    let divisors := fun j => (selectorLowCartesianPhaseDivisors blocks bands masks channels shifts)[j]?.getD 1
    let suffix := selectorLowPhaseDecodeSuffix divisors r.val
    let p := (selectorLowCartesianPhaseRank blocks bands masks (channels*shifts^2)).symm r
    let c := (selectorLowCartesianPhaseCopyRank channels shifts).symm p.2.2.2.2.2
    (∀ j < 7, out (dst+j) = ((suffix j/divisors j : ℕ) : ℤ)) →
    out (dst+7) = (suffix 7 : ℤ) →
    Seg out dst [p.1.val,p.2.1.val,p.2.2.1.val,p.2.2.2.1.val,p.2.2.2.2.1.val,
      c.1.val,c.2.1.val,c.2.2.val] := by
  intro divisors suffix p c hDigits hLast j hj
  have hJ : j < 8 := hj
  have hCase : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨
      j = 5 ∨ j = 6 ∨ j = 7 := by omega
  rcases hCase with h | h | h | h | h | h | h | h <;> subst j
  · exact hDigits 0 (by decide)
  · exact hDigits 1 (by decide)
  · exact hDigits 2 (by decide)
  · exact hDigits 3 (by decide)
  · exact hDigits 4 (by decide)
  · exact hDigits 5 (by decide)
  · exact hDigits 6 (by decide)
  · exact hLast


/-- The concrete seven splits produce the exact eight-word phase record
used by the ranked Cartesian sweep. -/
theorem selectorLowCartesianPhaseDecode_meets
    {lim : Limits} {P : Program}
    {d entry pDivmod pMod pQuot rankBits fr powers bits dst divisors V blocks bands masks channels shifts : ℕ}
    {μ : ℕ → ℤ}
    (r : Fin (2*(blocks*(bands*(masks*(masks*(channels*shifts^2)))))))
    (he : P[entry]? = some (selectorLowPhaseDecodeBody pDivmod))
    (hDiv : P[pDivmod]? = some (selectorNatDivmodBody pMod pQuot))
    (hMod : P[pMod]? = some emodBody) (hQuot : P[pQuot]? = some exactQuotientBody)
    (hDepth : d+1 < lim.depth)
    :
    let divisor := fun j => (selectorLowCartesianPhaseDivisors blocks bands masks channels shifts)[j]?.getD 1
    ∀ (hPre : ∀ j < 7, Emod.Pre lim (divisor j) V fr)
    (hRank : r.val ≤ V) (hRankBits : r.val < 2^rankBits) (hBits : r.val < 2^bits)
    (hMax : ∀ j < 7, (divisor j : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hPowers : Seg μ powers (powList 2 bits)) (hPowerFit : powers+bits ≤ fr)
    (hDivisors : ∀ j < 7, μ (divisors+j) = (divisor j : ℤ))
    (hDivisorFit : divisors+7 ≤ fr) (hDst : dst+7+1 ≤ fr)
    (hPowerSep : Apart powers bits dst (7+1))
    (hDivisorSep : Apart divisors 7 dst (7+1))
    (hFr : fr ≤ lim.space) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hWord : (r.val : ℤ) ≤ lim.word) ,
    let p := (selectorLowCartesianPhaseRank blocks bands masks (channels*shifts^2)).symm r
    let c := (selectorLowCartesianPhaseCopyRank channels shifts).symm p.2.2.2.2.2
    Meets lim P entry d [r.val,divisors,fr,powers,bits,dst,((dst+7 : ℕ) : ℤ),7] μ
      (selectorLowPhaseDecodeTime 7 rankBits bits)
      (fun _ out =>
        Seg out dst [p.1.val,p.2.1.val,p.2.2.1.val,p.2.2.2.1.val,p.2.2.2.2.1.val,
          c.1.val,c.2.1.val,c.2.2.val] ∧
        ∀ z < fr, Outside dst 8 z → out z = μ z) := by
  intro divisor hPre hRank hRankBits hBits hMax hPowers hPowerFit hDivisors hDivisorFit hDst
    hPowerSep hDivisorSep hFr hSpace hWord p c
  refine (selectorLowPhaseDecode_meets divisor he hDiv hMod hQuot hDepth hPre hRank hRankBits
    hBits hMax hPowers hPowerFit hDivisors hDivisorFit hDst hPowerSep hDivisorSep hFr hSpace
    hWord).mono le_rfl ?_
  intro _ out ⟨hDigits,hLast,hFrame⟩
  exact ⟨selectorLowCartesianPhaseDecode_values r dst out hDigits hLast,hFrame⟩

/-- For the executable dense range, the call-index hypothesis of the
translated volume bound follows from mixed-radix decoding. -/
theorem selectorLowCartesianDensePhaseVolume_le
    {g blocks bands outer cutoff : ℕ}
    (hg : 0 < g) (good : Finset (WalshBandBlock (1000*g) (9107*g)))
    (Γ : Matrix (Fin (1000*g)) (Fin (1000*g+9107*g)) (ZMod 2))
    (hgood : ∀ Q ∈ good, goodRestriction (binaryLocatorIndex (1000*g) (9107*g) Q) Γ = true)
    (hBand : bands*selectorPhysicalBandWidth good ≤ outer)
    (hCut : 0 < cutoff) (hHalf : cutoff-1 ≤ 1000*g)
    (hRatio : ((cutoff-1 : ℕ) : ℝ)/(2*(1000*g) : ℕ) ≤ (8024864471460624/10^17 : ℝ)) :
    let bits := 2*(1000*g)+9107*g+1
    let shifts := walshTranslationList good Γ ((1000*g)/2) bits
    let copies := (lowRunChannels (1000*g) cutoff).card*shifts.length^2
    let count := 2*(blocks*(bands*(good.card*(good.card*copies))))
    (∑ _j ∈ Finset.range count, ((4^(1000*g)*(4^(9107*g)*3^(9107*g)) : ℕ) : ℝ)) ≤
      (2*blocks*outer*cutoff*(9*bits^2) : ℝ)*((4 : ℝ)^(1000*g))^(221/20 : ℝ) := by
  intro bits shifts copies count
  let rank := selectorLowCartesianPhaseRank blocks bands good.card copies
  have hIndex : Function.Injective
      (fun j : ↥(Finset.univ : Finset (Fin count)) => rank.symm j.val) :=
    rank.symm.injective.comp Subtype.val_injective
  have hVol := selectorLowCartesianRootVolume_translated_grid_le
    (Finset.univ : Finset (Fin count)) hg good Γ hgood hBand hCut hHalf hRatio _ hIndex
  simpa only [Finset.sum_const, Finset.card_range, Finset.card_univ, Fintype.card_fin] using hVol


/-- Words consumed by the phase callback after decoding the loop rank. -/
def selectorLowCartesianRankWords {blocks bands masks channels shifts : ℕ}
    (r : Fin (2*(blocks*(bands*(masks*(masks*(channels*shifts^2))))))) : List ℤ :=
  let p := (selectorLowCartesianPhaseRank blocks bands masks (channels*shifts^2)).symm r
  let c := (selectorLowCartesianPhaseCopyRank channels shifts).symm p.2.2.2.2.2
  [p.1.val,p.2.1.val,p.2.2.1.val,p.2.2.2.1.val,p.2.2.2.2.1.val,c.1.val,c.2.1.val,c.2.2.val]

/-- Decode into a single scratch record and pass it to the phase entry.
The sweep's output pointer is passed through separately. -/
def selectorLowRankedPhaseJobBody (pDecode pPhase : ℕ) : Stmt :=
  .set 4 (M (v 0 +' k 4)) ;;
  .call pDecode [v 1,M (v 0),M (v 0 +' k 1),M (v 0 +' k 2),M (v 0 +' k 3),
    v 4,v 4 +' k 7,k 7] 5 ;;
  .call pPhase [v 0,v 4,v 2] 0

theorem selectorLowRankedPhaseJob_meets {lim : Limits} {P : Program}
    {d entry pDecode pPhase cfg rank dst divisors fr powers bits record decodeFuel phaseFuel : ℕ}
    {μ : ℕ → ℤ} (words : List ℤ) (keep : ℕ → Prop) (post : ℤ → (ℕ → ℤ) → Prop)
    (he : P[entry]? = some (selectorLowRankedPhaseJobBody pDecode pPhase))
    (hDepth : d < lim.depth)
    (hCfg : cfg+5 ≤ lim.space)
    (hRecord : record+8 ≤ lim.space)
    (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hSmall : (7 : ℤ) ≤ lim.word)
    (hFields : Seg μ cfg [divisors,fr,powers,bits,record])
    (hDecode : Meets lim P pDecode (d+1)
      [rank,divisors,fr,powers,bits,record,((record+7 : ℕ) : ℤ),7] μ decodeFuel
      (fun _ out => Seg out record words ∧ ∀ z, keep z → out z = μ z))
    (hPhase : ∀ mid, Seg mid record words → (∀ z, keep z → mid z = μ z) →
      Meets lim P pPhase (d+1) [cfg,record,dst] mid phaseFuel post) :
    Meets lim P entry d [cfg,rank,dst] μ (decodeFuel+phaseFuel+135) post := by
  have hLoad (j : ℕ) (hj : j < 5) :
      μ ((cfg : ℤ)+j).toNat = ([divisors,fr,powers,bits,record] : List ℤ)[j]'hj := by
    rw [← Nat.cast_add, Int.toNat_natCast]
    exact hFields j hj
  have h0 : μ cfg = (divisors : ℤ) := by
    have hz := hFields 0 (by change 0 < 5; decide)
    change μ (cfg+0) = (divisors : ℤ) at hz
    simpa only [Nat.add_zero] using hz
  have h1 : μ ((cfg : ℤ)+1).toNat = (fr : ℤ) := hLoad 1 (by decide)
  have h2 : μ ((cfg : ℤ)+2).toNat = (powers : ℤ) := hLoad 2 (by change 2 < 5; decide)
  have h3 : μ ((cfg : ℤ)+3).toNat = (bits : ℤ) := hLoad 3 (by change 3 < 5; decide)
  have h4 : μ ((cfg : ℤ)+4).toNat = (record : ℤ) := hLoad 4 (by decide)
  have h1N : μ (cfg+1) = (fr : ℤ) := hFields 1 (by change 1 < 5; decide)
  have h2N : μ (cfg+2) = (powers : ℤ) := hFields 2 (by change 2 < 5; decide)
  have h3N : μ (cfg+3) = (bits : ℤ) := hFields 3 (by change 3 < 5; decide)
  apply Meets.of_body he
  unfold selectorLowRankedPhaseJobBody
  light_set (record : ℤ) using h4
  light_call hDecode using h0,h1,h2,h3,h1N,h2N,h3N,Nat.cast_add with ret mid hPost
  exact Ends.callTo (hPhase mid hPost.1 hPost.2) (fun _ _ h => h)
    (by light_side) hDepth (by light_time)


/-- Visit the full ranked schedule, decoding each phase in one common
record. Only the geometric phase callback remains as a subroutine. -/
theorem selectorLowRankedPhaseSchedule_meets {lim : Limits} {P : Program}
    {d entry pJob pDecode pPhase pDivmod pMod pQuot cfg base width fr powers bits record
      divisors rankBits V blocks bands masks channels shifts : ℕ} {μ : ℕ → ℤ}
    (cell : ℕ → ℕ → ℤ) (keep : ℕ → Prop) (phaseFuel : ℕ → ℕ)
    (he : P[entry]? = some (selectorLowOuterBlocksBody pJob))
    (hJob : P[pJob]? = some (selectorLowRankedPhaseJobBody pDecode pPhase))
    (hDecode : P[pDecode]? = some (selectorLowPhaseDecodeBody pDivmod))
    (hDiv : P[pDivmod]? = some (selectorNatDivmodBody pMod pQuot))
    (hMod : P[pMod]? = some emodBody) (hQuot : P[pQuot]? = some exactQuotientBody)
    (hDepth : d+3 < lim.depth)
    (hCfg : cfg+5 ≤ lim.space) (hRecord : record+8 ≤ fr)
    (hPowerFit : powers+bits ≤ fr) (hDivisorFit : divisors+7 ≤ fr)
    (hPowerSep : Apart powers bits record 8) (hDivisorSep : Apart divisors 7 record 8)
    (hFr : fr ≤ lim.space) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hSmall : (7 : ℤ) ≤ lim.word)
    (hKeep : ∀ z, keep z → z < fr ∧ Outside record 8 z)
    (hInputs : ∀ mid, (∀ z, keep z → mid z = μ z) →
      Seg mid cfg [divisors,fr,powers,bits,record] ∧ Seg mid powers (powList 2 bits) ∧
      ∀ j < 7, mid (divisors+j) =
        (((selectorLowCartesianPhaseDivisors blocks bands masks channels shifts)[j]?.getD 1 : ℕ) : ℤ))
    (hPre : ∀ j < 7, Emod.Pre lim
      ((selectorLowCartesianPhaseDivisors blocks bands masks channels shifts)[j]?.getD 1) V fr)
    (hMax : ∀ j < 7,
      (((selectorLowCartesianPhaseDivisors blocks bands masks channels shifts)[j]?.getD 1 : ℕ) : ℤ)*
        (2 : ℤ)^bits ≤ lim.word) :
    let count : ℕ := 2*(blocks*(bands*(masks*(masks*(channels*shifts^2)))))
    (count : ℤ) ≤ lim.word → (width : ℤ) ≤ lim.word →
    count ≤ V+1 → count ≤ 2^bits → count ≤ 2^rankBits →
    base+count*width ≤ fr → Apart base (count*width) record 8 →
    (∀ (r : Fin count) (mem mid : ℕ → ℤ),
      (∀ z, keep z → mem z = μ z) →
      Seg mid record (selectorLowCartesianRankWords r) →
      (∀ z, (keep z ∨ base ≤ z ∧ z < base+r.val*width) → mid z = mem z) →
      Meets lim P pPhase (d+2) [cfg,record,((base+r.val*width : ℕ) : ℤ)] mid (phaseFuel r.val)
        (fun _ out => (∀ i < width, out (base+r.val*width+i) = cell r.val i) ∧
          ∀ z, (keep z ∨ base ≤ z ∧ z < base+r.val*width) → out z = mem z)) →
    Meets lim P entry d [cfg,base,count,width,0] μ
      ((∑ j ∈ Finset.range count, (selectorLowPhaseDecodeTime 7 rankBits bits+phaseFuel j+190))+5)
      (fun _ out => (∀ j < count, ∀ i < width, out (base+j*width+i) = cell j i) ∧
        ∀ z, keep z → out z = μ z) := by
  intro count hCount hWidth hV hBits hRankBits hOut hApart hPhase
  have hEnd : ((base+count*width : ℕ) : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr (hOut.trans hFr)).trans hSpace
  simpa only [Nat.add_assoc] using
    (selectorLowOuterBlocks_meets cell keep
      (fun j => selectorLowPhaseDecodeTime 7 rankBits bits+phaseFuel j+135)
      he (by omega) hCount hWidth hEnd (by omega) (by
        intro j hj mem hMem
        let r : Fin count := ⟨j,hj⟩
        let live := fun z => keep z ∨ base ≤ z ∧ z < base+j*width
        obtain ⟨hFields,hPow,hDivisors⟩ := hInputs mem hMem
        have hRun := selectorLowCartesianPhaseDecode_meets r hDecode hDiv hMod hQuot
          (by omega) hPre (by change j ≤ V; omega) (hj.trans_le hRankBits) (hj.trans_le hBits)
          hMax hPow hPowerFit hDivisors hDivisorFit hRecord hPowerSep hDivisorSep hFr hSpace
          (by change (j : ℤ) ≤ lim.word; omega)
        have hSave (z : ℕ) (hz : live z) : z < fr ∧ Outside record 8 z := by
          rcases hz with h | ⟨hl,hr⟩
          · exact hKeep z h
          · have hSpan := Nat.mul_le_mul_right width hj.le
            unfold Apart at hApart
            exact ⟨by omega,by unfold Outside; omega⟩
        refine selectorLowRankedPhaseJob_meets (selectorLowCartesianRankWords r) live _
          hJob (by omega) hCfg (hRecord.trans hFr) hSpace hSmall hFields
          (hRun.mono le_rfl (fun _ out ho =>
            ⟨ho.1,fun z hz => ho.2 z (hSave z hz).1 (hSave z hz).2⟩)) ?_
        intro mid hWords hSaved
        exact hPhase r mem mid hMem hWords hSaved))


/-- Construct the two route headers used by the metadata reader directly
from the decoded phase. The selected side uses the phase band. Both
headers carry that band because the reader consults just the selected one. -/
def selectorLowRankedPhaseMetaBody (pMeta : ℕ) : Stmt :=
  .set 7 (M (v 0 +' k 2)) ;;
  .set 8 (M (v 0 +' k 3)) ;;
  .set 9 (M (v 0 +' k 4)) ;;
  .store (v 1) (v 7) ;;
  .store (v 1 +' k 1) (v 8) ;;
  .store (v 1 +' k 2) (v 7) ;;
  .store (v 1 +' k 3) (v 9) ;;
  .call pMeta [v 1,v 1 +' k 2,v 2,v 3,v 4,v 5,v 6] 0

theorem selectorLowRankedPhaseMeta_meets
    {lim : Limits} {P : Program}
    {d entry pMeta phase route masks baseL baseR dst M k band : ℕ} {μ : ℕ → ℤ}
    (good : Finset (WalshBandBlock M k)) (QL QR : ↥good)
    (he : P[entry]? = some (selectorLowRankedPhaseMetaBody pMeta))
    (hMeta : P[pMeta]? = some selectorLowNativeCartesianMetaBody)
    (hDepth : d < lim.depth)
    (hPhase : phase+8 ≤ lim.space) (hRoute : route+4 ≤ lim.space)
    (hDst : dst+6 ≤ lim.space) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hMaskRegion : masks+good.card ≤ lim.space)
    (hRegionL : baseL+good.card*2^M ≤ lim.space)
    (hRegionR : baseR+good.card*2^M ≤ lim.space)
    (hBand : μ (phase+2) = (band : ℤ)) (hBandFit : (band : ℤ) ≤ lim.word)
    (hLeft : μ (phase+3) = ((selectorPhysicalGoodRank good QL).val : ℤ))
    (hRight : μ (phase+4) = ((selectorPhysicalGoodRank good QR).val : ℤ))
    (hLoadMask : ∀ Q : ↥good, μ (masks+(selectorPhysicalGoodRank good Q).val) =
      (selectorPhysicalGoodMask Q.val : ℤ))
    (hMaskSep : Apart masks good.card route 4)
    (hWord : ((2^(M+k) : ℕ) : ℤ) ≤ lim.word) :
    let ptrL := baseL+(selectorPhysicalGoodRank good QL).val*2^M
    let ptrR := baseR+(selectorPhysicalGoodRank good QR).val*2^M
    let words := selectorLowNativeCartesianMetaWords band band
      (selectorPhysicalGoodMask QL.val) (selectorPhysicalGoodMask QR.val) ptrL ptrR
    Meets lim P entry d [phase,route,masks,baseL,baseR,((2^M : ℕ) : ℤ),dst] μ
      (selectorLowNativeCartesianMetaTime+90)
      (fun ret out => ret = 0 ∧ Seg out dst words ∧
        ∀ z, Outside route 4 z → Outside dst 6 z → out z = μ z) := by
  intro ptrL ptrR words
  let l := (selectorPhysicalGoodRank good QL).val
  let r := (selectorPhysicalGoodRank good QR).val
  have hl := (selectorPhysicalGoodRank good QL).isLt
  have hr := (selectorPhysicalGoodRank good QR).isLt
  change l < good.card at hl
  change r < good.card at hr
  have hlw : (l : ℤ) ≤ lim.word := by omega
  have hrw : (r : ℤ) ≤ lim.word := by omega
  have hLoad (j : ℕ) : ((phase : ℤ)+j).toNat = phase+j := by
    rw [← Nat.cast_add,Int.toNat_natCast]
  have hBandZ : μ ((phase : ℤ)+2).toNat = (band : ℤ) := (congrArg μ (hLoad 2)).trans hBand
  have hLeftZ : μ ((phase : ℤ)+3).toNat = (l : ℤ) := (congrArg μ (hLoad 3)).trans hLeft
  have hRightZ : μ ((phase : ℤ)+4).toNat = (r : ℤ) := (congrArg μ (hLoad 4)).trans hRight
  let mid := Function.update (Function.update (Function.update (Function.update μ
    route (band : ℤ)) (route+1) (l : ℤ)) (route+2) (band : ℤ)) (route+3) (r : ℤ)
  have hKeep (z : ℕ) (hz : Outside route 4 z) : mid z = μ z := by
    unfold Outside at hz
    have h0 : z ≠ route := by omega
    have hn (i : ℕ) (hi : i < 4) : z ≠ route+i := by omega
    simp only [mid,Function.update_of_ne h0,Function.update_of_ne (hn 1 (by decide)),
      Function.update_of_ne (hn 2 (by decide)),Function.update_of_ne (hn 3 (by decide))]
  have h0 : mid route = (band : ℤ) := by simp [mid,Function.update_of_ne (show route ≠ route+1 by omega),
    Function.update_of_ne (show route ≠ route+2 by omega),Function.update_of_ne (show route ≠ route+3 by omega)]
  have h1 : mid (route+1) = (l : ℤ) := by simp [mid,
    Function.update_of_ne (show route+1 ≠ route+2 by omega),
    Function.update_of_ne (show route+1 ≠ route+3 by omega)]
  have h2 : mid (route+2) = (band : ℤ) := by simp [mid,
    Function.update_of_ne (show route+2 ≠ route+3 by omega)]
  have h3 : mid (route+2+1) = (r : ℤ) := by simp [mid, Nat.add_assoc]
  have hRun := selectorLowNativeCartesianMeta_meets (μ := mid) (d := d+1) good QL QR
    hMeta (by omega) (by omega) hDst hSpace hMaskRegion hRegionL hRegionR h0 h2 hBandFit hBandFit
    h1 h3 (fun Q => by
      have hQ := (selectorPhysicalGoodRank good Q).isLt
      rw [hKeep _ (by unfold Apart at hMaskSep; unfold Outside; omega)]
      exact hLoadMask Q) hWord
  apply Meets.of_body he
  unfold selectorLowRankedPhaseMetaBody
  light_set (band : ℤ) using hBandZ
  light_set (l : ℤ) using hLeftZ
  light_set (r : ℤ) using hRightZ
  light_store route (band : ℤ)
  light_store (route+1) (l : ℤ) using Nat.cast_add
  light_store (route+2) (band : ℤ) using Nat.cast_add
  light_store (route+3) (r : ℤ) using Nat.cast_add
  refine Ends.callTo hRun ?_ (by light_side [mid,Nat.cast_add]) hDepth (by light_time)
  intro ret out ⟨hRet,hWords,hFrame⟩
  refine ⟨hRet,?_,fun z hz hd => (hFrame z hd).trans (hKeep z hz)⟩
  intro j hj
  have hj' : j < 6 := hj
  exact hWords ⟨j,hj'⟩

/-- Generate the weighted reader context from a decoded dense phase. -/
def selectorLowRankedReaderSetupBody (pNative pContext : ℕ) : Stmt :=
  .call pNative ([31,32,33,34,35,9,1].map v) 36 ;;
  .call pContext ((List.range 31).map v) 0

def selectorLowRankedReaderSetupTime : ℕ :=
  selectorLowNativeCartesianMetaTime+90+selectorLowNativeReaderContextTime+60

theorem selectorLowRankedReaderSetup_meets
    {lim : Limits} {P : Program}
    {d entry pNative pMeta pContext pWrite ctx natives normal opposite M k maskCtx
      gamma xi bandWidth route arena blocks block bands stride lookupCtx routeCtx
      shiftTableL shiftTableR powers i j routeFr decodePowers bits band
      phase routeScratch masks baseL baseR : ℕ} {μ : ℕ → ℤ}
    (good : Finset (WalshBandBlock M k)) (QL QR : ↥good) (right : Bool)
    (he : P[entry]? = some (selectorLowRankedReaderSetupBody pNative pContext))
    (hNative : P[pNative]? = some (selectorLowRankedPhaseMetaBody pMeta))
    (hMetaCode : P[pMeta]? = some selectorLowNativeCartesianMetaBody)
    (hContext : P[pContext]? = some (selectorLowNativeReaderContextBody pWrite))
    (hWrite : P[pWrite]? = some walshLocatorPhysicalContextWriteBody)
    (hDepth : d+1 < lim.depth)
    (hDst : ctx+43 ≤ lim.space) (hMeta : natives+6 ≤ lim.space)
    (hApart : Apart natives 6 ctx 43) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hPhase : phase+8 ≤ lim.space) (hRouteScratch : routeScratch+4 ≤ lim.space)
    (hMaskRegion : masks+good.card ≤ lim.space)
    (hRegionL : baseL+good.card*2^M ≤ lim.space)
    (hRegionR : baseR+good.card*2^M ≤ lim.space)
    (hBand : μ (phase+2) = (band : ℤ)) (hBandFit : (band : ℤ) ≤ lim.word)
    (hMaskL : μ (phase+3) = ((selectorPhysicalGoodRank good QL).val : ℤ))
    (hMaskR : μ (phase+4) = ((selectorPhysicalGoodRank good QR).val : ℤ))
    (hMaskSep : Apart masks good.card routeScratch 4)
    (hLoadMask : ∀ Q : ↥good, μ (masks+(selectorPhysicalGoodRank good Q).val) =
      (selectorPhysicalGoodMask Q.val : ℤ))
    (hWord : ((2^(M+k) : ℕ) : ℤ) ≤ lim.word)
    (hInputFit : ∀ z ∈ selectorLowNativeReaderContextInputs ctx natives normal opposite M k
      maskCtx gamma xi bandWidth route arena blocks block bands stride lookupCtx routeCtx
      shiftTableL shiftTableR powers i j routeFr decodePowers bits right, |z| ≤ lim.word) :
    let ptrL := baseL+(selectorPhysicalGoodRank good QL).val*2^M
    let ptrR := baseR+(selectorPhysicalGoodRank good QR).val*2^M
    let args := walshLocatorPhysicalArgs normal opposite M k maskCtx gamma xi
      band bandWidth route arena right.toNat blocks block bands stride
      lookupCtx routeCtx shiftTableL shiftTableR powers ptrL ptrR i j routeFr decodePowers bits right
    let loc := selectorLowNativeReaderContextInputs ctx natives normal opposite M k
      maskCtx gamma xi bandWidth route arena blocks block bands stride lookupCtx routeCtx
      shiftTableL shiftTableR powers i j routeFr decodePowers bits right
    Meets lim P entry d (loc ++ ([phase,routeScratch,masks,baseL,baseR] : List ℤ))
      μ selectorLowRankedReaderSetupTime (fun _ out =>
        Seg out ctx args ∧
        out (natives+2) = (selectorPhysicalGoodMask QL.val : ℤ) ∧
        out (natives+3) = (selectorPhysicalGoodMask QR.val : ℤ) ∧
        ∀ z, Outside routeScratch 4 z → Outside natives 6 z → Outside ctx 43 z → out z = μ z) := by
  intro ptrL ptrR args loc
  let extra : List ℤ := [phase,routeScratch,masks,baseL,baseR]
  have hLoc : loc.length = 31 := rfl
  let σ := State.mk (frame (loc++extra)) μ
  have hFirst := selectorLowRankedPhaseMeta_meets (d := d+1) good QL QR hNative hMetaCode
    (by omega) hPhase hRouteScratch hMeta hSpace hMaskRegion hRegionL hRegionR
    hBand hBandFit hMaskL hMaskR hLoadMask hMaskSep hWord
  have hPL : (ptrL : ℤ) ≤ lim.word := by
    have hle := Nat.mul_le_mul_right (2^M) (selectorPhysicalGoodRank good QL).isLt.le
    exact (Int.ofNat_le.mpr ((Nat.add_le_add_left hle _).trans hRegionL)).trans hSpace
  have hPR : (ptrR : ℤ) ≤ lim.word := by
    have hle := Nat.mul_le_mul_right (2^M) (selectorPhysicalGoodRank good QR).isLt.le
    exact (Int.ofNat_le.mpr ((Nat.add_le_add_left hle _).trans hRegionR)).trans hSpace
  have hFr (j : ℕ) (hj : j < 31) : frame (loc++extra) j = frame loc j := by
    have hj' : j < loc.length := by omega
    simp [frame,List.getD_eq_getElem?_getD,List.getElem?_append,hj']
  have hExt (j : ℕ) : frame (loc++extra) (31+j) = frame extra j := by
    simp [frame,List.getD_eq_getElem?_getD,List.getElem?_append,hLoc,
      show ¬ 31+j < 31 by omega]
  have hNArgs : ([31,32,33,34,35,9,1].map v).map (fun e => e.val σ) =
      ([phase,routeScratch,masks,baseL,baseR,((2^M : ℕ) : ℤ),natives] : List ℤ) := by
    simp only [σ,Expr.val,List.map_cons,List.map_nil]
    rw [show (32 : ℕ) = 31+1 by decide,show (33 : ℕ) = 31+2 by decide,
      show (34 : ℕ) = 31+3 by decide,show (35 : ℕ) = 31+4 by decide,
      show (31 : ℕ) = 31+0 by decide]
    simp only [hExt,hFr 9 (by decide),hFr 1 (by decide)]
    rfl
  apply Meets.of_body he
  unfold selectorLowRankedReaderSetupBody selectorLowRankedReaderSetupTime
  refine Ends.callToThen hFirst ?_ ?_ (by omega) (by light_time)
  · intro ret mid ⟨_,hLoad,hFrame⟩
    have hSecond := selectorLowNativeReaderContext_meets (d := d+1) (μ := mid)
      right hContext hWrite (by omega) hDst hMeta hSpace (fun z => hLoad z.val z.isLt) hBandFit hBandFit hPL hPR hInputFit
    simp only [ite_self] at hSecond
    have hCost : ((List.range 31).map (Expr.cost ∘ v)).sum = 31 := by decide +kernel
    refine Ends.callTo hSecond ?_ ?_ (by omega) ?_
    · intro _ out ⟨hContextSeg,hFrameOut⟩
      have hOutside (x : ℕ) (hx : x < 6) : Outside ctx 43 (natives+x) := by
        unfold Outside
        unfold Apart at hApart
        omega
      refine ⟨hContextSeg,?_,?_,fun z hr hz₁ hz₂ => (hFrameOut z hz₂).trans (hFrame z hr hz₁)⟩
      · exact (hFrameOut _ (hOutside 2 (by decide))).trans (hLoad 2 (by change 2 < 6; decide))
      · exact (hFrameOut _ (hOutside 3 (by decide))).trans (hLoad 3 (by change 3 < 6; decide))
    · constructor
      · intro e he
        obtain ⟨j,_,rfl⟩ := List.mem_map.mp he
        trivial
      · rw [List.map_map]
        change (List.range 31).map (frame (setLocal (loc++extra) 36 ret)) = loc
        have hVal (j : ℕ) (hj : j < 31) :
            frame (setLocal (loc++extra) 36 ret) j = frame loc j := by
          rw [frame_setLocal,if_neg (show j ≠ 36 by omega),hFr j hj]
        calc
          _ = (List.range 31).map (frame loc) := by
            apply List.map_congr_left
            intro j hj
            exact hVal j (List.mem_range.mp hj)
          _ = loc := by
            apply List.ext_getElem
            · simp [hLoc]
            · intro j _ hj
              rw [List.getElem_map,List.getElem_range]
              simp only [frame,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj,Option.getD_some]
    · simp only [List.map_map,hCost]
      decide +kernel
  · constructor
    · intro e he
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp he
      trivial
    · exact hNArgs

/-- Use the ranked reader context to generate the shared locator arrays. -/
def selectorLowRankedPhysicalPhaseSetupBody (pReader pLocators : ℕ) : Stmt :=
  .call pReader ((List.range 36).map v) 39 ;;
  .call pLocators [M (v 1 +' k 2),M (v 1 +' k 3),v 29,v 36,v 4,v 5,v 37,v 38,v 2,v 3] 0 ;;
  .set 0 (k 0)

/-- Initialize the ranked phase and replace the reader's two query-mask
pointers with the catalog pointers used by the source-gated batch. -/
def selectorLowRankedSourceGatedPhaseSetupBody (pPhase pPatch : ℕ) (right : Bool) : Stmt :=
  .call pPhase ((List.range 39).map v) 41 ;;
  .call pPatch [v 0 +' k 32,v 9,v 39,v 40,if right then v 26 else v 27] 0

theorem selectorLowRankedSourceGatedPhaseSetup_meets
    {lim : Limits} {P : Program} {d entry pPhase pPatch fuel ctx width active constant shift : ℕ}
    {mem : ℕ → ℤ} (phase : List ℤ) (right : Bool)
    (ready : (ℕ → ℤ) → Prop)
    (he : P[entry]? = some (selectorLowRankedSourceGatedPhaseSetupBody pPhase pPatch right))
    (hPatch : P[pPatch]? = some (selectorLowSourceGatedMetaPointersBody right))
    (hDepth : d < lim.depth) (hLen : phase.length = 39)
    (hCtxArg : frame phase 0 = (ctx : ℤ)) (hWidthArg : frame phase 9 = (width : ℤ))
    (hShiftArg : frame phase (if right then 26 else 27) = (shift : ℤ))
    (hCtx : ctx+43 ≤ lim.space) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hActive : active ≤ lim.space) (hConstant : constant+shift*width ≤ lim.space)
    (hPhase : Meets lim P pPhase (d+1) phase mem fuel (fun _ out => ready out)) :
    Meets lim P entry d (phase ++ ([active,constant] : List ℤ)) mem (fuel+110)
      (fun ret out => ret = 0 ∧ ∃ mid, ready mid ∧
        out (ctx+36) = ((if right then constant+shift*width else active : ℕ) : ℤ) ∧
        out (ctx+37) = ((if right then active else constant+shift*width : ℕ) : ℤ) ∧
        SameOutside mid out (ctx+36) 2) := by
  let all := phase ++ ([active,constant] : List ℤ)
  have hFr (j : ℕ) (hj : j < 39) : frame all j = frame phase j := by
    have hj' : j < phase.length := by omega
    simp [all,frame,List.getD_eq_getElem?_getD,List.getElem?_append,hj']
  have hFr39 : frame all 39 = (active : ℤ) := by
    simp [all,frame,List.getD_eq_getElem?_getD,List.getElem?_append,hLen]
  have hFr40 : frame all 40 = (constant : ℤ) := by
    simp [all,frame,List.getD_eq_getElem?_getD,List.getElem?_append,hLen]
  apply Meets.of_body he
  unfold selectorLowRankedSourceGatedPhaseSetupBody
  refine Ends.callToThen hPhase ?_ ?_ hDepth ?_
  · intro ret mid hReady
    have hRun := selectorLowSourceGatedMetaPointers_meets (d := d+1) (μ := mid)
      (dst := ctx+32) right hPatch (by omega) hSpace hActive hConstant
    have hFr' (j : ℕ) (hj : j < 41) : frame (setLocal all 41 ret) j = frame all j := by
      rw [frame_setLocal,if_neg (show j ≠ 41 by omega)]
    have hShift : frame (setLocal all 41 ret) (if right then 26 else 27) = (shift : ℤ) := by
      have hj : (if right then 26 else 27 : ℕ) < 39 := by cases right <;> decide
      rw [hFr' _ (by omega),hFr _ hj,hShiftArg]
    refine Ends.callTo hRun ?_ ?_ hDepth ?_
    · intro _ out ⟨hRet,hL,hR,hFrame⟩
      exact ⟨by simpa only [frame_setLocal,ite_true] using hRet,mid,hReady,hL,hR,hFrame⟩
    · have hCtx' : frame (setLocal all 41 ret) 0 = (ctx : ℤ) := by
        rw [hFr' _ (by decide),hFr _ (by decide),hCtxArg]
      have hWidth' : frame (setLocal all 41 ret) 9 = (width : ℤ) := by
        rw [hFr' _ (by decide),hFr _ (by decide),hWidthArg]
      have hActive' := (hFr' 39 (by decide)).trans hFr39
      have hConstant' := (hFr' 40 (by decide)).trans hFr40
      constructor
      · intro e he
        simp only [List.mem_cons,List.not_mem_nil,or_false] at he
        rcases he with rfl|rfl|rfl|rfl|rfl
        · simp only [Expr.Safe,Expr.val,Op.eval]
          rw [hCtx']
          norm_num [abs_of_nonneg (show 0 ≤ (ctx : ℤ)+32 by positivity)]
          omega
        · trivial
        · trivial
        · trivial
        · cases right <;> trivial
      · change [frame (setLocal all 41 ret) 0 + 32,frame (setLocal all 41 ret) 9,
          frame (setLocal all 41 ret) 39,frame (setLocal all 41 ret) 40,
          (if right then v 26 else v 27).val _] = _
        have hShiftVal : (if right then v 26 else v 27).val
            ⟨frame (setLocal all 41 ret),mid⟩ = (shift : ℤ) := by
          cases right <;> exact hShift
        rw [hCtx',hWidth',hActive',hConstant',hShiftVal,Nat.cast_add]
        rfl
    · have hCost : ((List.range 39).map (Expr.cost ∘ v)).sum = 39 := by decide +kernel
      cases right <;> simp only [Bool.false_eq_true,ite_false,ite_true,List.map_map,hCost] <;>
        light_time
  · constructor
    · intro e h
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp h
      trivial
    · rw [List.map_map]
      change (List.range 39).map (frame all) = phase
      calc
        _ = (List.range 39).map (frame phase) := by
          apply List.map_congr_left
          intro j hj
          exact hFr j (List.mem_range.mp hj)
        _ = phase := by
          apply List.ext_getElem
          · simp [hLen]
          · intro j _ hj
            rw [List.getElem_map,List.getElem_range]
            simp only [frame,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj,Option.getD_some]
  · have hCost : ((List.range 39).map (Expr.cost ∘ v)).sum = 39 := by decide +kernel
    simp only [List.map_map,hCost]
    omega

def selectorLowRankedPhysicalPhaseSetupTime (rankFuel M k : ℕ) : ℕ :=
  rankFuel+selectorLowCartesianRawSetupTime M k+130

theorem selectorLowRankedPhysicalPhaseSetup_meets
    {lim : Limits} {P : Program}
    {d entry pReader pLocators pLocator pBits pLists fr rankFuel
      natives ctx routeScratch powers arena M k srcN srcO dstN dstO : ℕ}
    {mem : ℕ → ℤ} (phase readerArgs : List ℤ)
    (hLen : phase.length = 36) (hReadLen : readerArgs.length = 43)
    (QN QO : WalshBandBlock M k)
    (he : P[entry]? = some (selectorLowRankedPhysicalPhaseSetupBody pReader pLocators))
    (hSetupCode : P[pLocators]? = some (selectorLowCartesianRawSetupBody pLocator))
    (hLocator : P[pLocator]? = some (walshPackedMaskLocatorBody pBits pLists))
    (hB : P[pBits]? = some walshPackedSelectorBitsBody)
    (hL : P[pLists]? = some walshMaskLocatorListsBody)
    (hDepth : d+2 < lim.depth)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hFr : fr ≤ lim.space) (hOne : 1 ≤ lim.word)
    (hNatives : frame phase 1 = (natives : ℤ))
    (hDstNArg : frame phase 2 = (dstN : ℤ)) (hDstOArg : frame phase 3 = (dstO : ℤ))
    (hMArg : frame phase 4 = (M : ℤ)) (hkArg : frame phase 5 = (k : ℤ))
    (hPowersArg : frame phase 29 = (powers : ℤ))
    (hNativeRegion : natives+6 ≤ fr)
    (hPowersRegion : powers+(M+k) ≤ fr)
    (hArenaRegion : arena+3*(M+k)+6 ≤ fr)
    (hSrcN : srcN+(M+k) ≤ fr) (hSrcO : srcO+(M+k) ≤ fr)
    (hDstN : dstN+(M+k) ≤ fr) (hDstO : dstO+(M+k) ≤ fr)
    (hPowSeparate : ∀ base len, (base,len) ∈ [(routeScratch,4),(natives,6),(ctx,43),
        (arena,3*(M+k)+6)] → Apart powers (M+k) base len)
    (hKeepLabels : Apart ctx 43 arena (3*(M+k)+6))
    (hKeepMasks : Apart natives 6 arena (3*(M+k)+6))
    (hPowers : ∀ j < M+k, mem (powers+j) = ((2^j : ℕ) : ℤ))
    (hWord : ((2^(M+k) : ℕ) : ℤ) ≤ lim.word)
    (hFound :
      Meets lim P pReader (d+1) phase
        mem rankFuel (fun _ out =>
          Seg out ctx readerArgs ∧
          out (natives+2) = (selectorPhysicalGoodMask QN : ℤ) ∧
          out (natives+3) = (selectorPhysicalGoodMask QO : ℤ) ∧
          ∀ z, Outside routeScratch 4 z → Outside natives 6 z →
            Outside ctx 43 z → out z = mem z)) :
    let n := M+k
    let locN := arena+n
    let locO := locN+n
    let scatter := locO+n
    Meets lim P entry d
      (phase ++ ([arena,srcN,srcO] : List ℤ)) mem
      (selectorLowRankedPhysicalPhaseSetupTime rankFuel M k) (fun ret out =>
        ret = 0 ∧ Seg out ctx readerArgs ∧
        (∀ j : Fin 6, out (scatter+j.val) =
          ([srcN,srcO,locN,locO,dstN,dstO][j.val] : ℤ)) ∧
        (∀ j : Fin n, out (locN+j.val) =
          ((binaryLocatorIndex M k QN (finSumFinEquiv.symm j)).val : ℤ)) ∧
        (∀ j : Fin n, out (locO+j.val) =
          ((binaryLocatorIndex M k QO (finSumFinEquiv.symm j)).val : ℤ)) ∧
        out (natives+2) = (selectorPhysicalGoodMask QN : ℤ) ∧
        out (natives+3) = (selectorPhysicalGoodMask QO : ℤ) ∧
        ∀ z < fr, Outside routeScratch 4 z → Outside natives 6 z →
          Outside ctx 43 z → Outside arena (3*n+6) z → out z = mem z) := by
  intro n locN locO scatter
  let all := phase ++ ([arena,srcN,srcO] : List ℤ)
  have hFrPhase (i : ℕ) (hi : i < 36) : frame all i = frame phase i := by
    have hi' : i < phase.length := by omega
    simp only [all,frame,List.getD_eq_getElem?_getD,List.getElem?_append,hi',ite_true]
  have hFrTail (j : ℕ) : frame all (36+j) = frame ([arena,srcN,srcO] : List ℤ) j := by
    simp [all,frame,List.getD_eq_getElem?_getD,List.getElem?_append,hLen,
      show ¬ 36+j < 36 by omega]
  have hF1 := (hFrPhase 1 (by decide)).trans hNatives
  have hF2 := (hFrPhase 2 (by decide)).trans hDstNArg
  have hF3 := (hFrPhase 3 (by decide)).trans hDstOArg
  have hF4 := (hFrPhase 4 (by decide)).trans hMArg
  have hF5 := (hFrPhase 5 (by decide)).trans hkArg
  have hF29 := (hFrPhase 29 (by decide)).trans hPowersArg
  have hF36 : frame all 36 = (arena : ℤ) := hFrTail 0
  have hF37 : frame all 37 = (srcN : ℤ) := hFrTail 1
  have hF38 : frame all 38 = (srcO : ℤ) := hFrTail 2
  have hCost : ((List.range 36).map (Expr.cost ∘ v)).sum = 36 := by decide +kernel
  apply Meets.of_body he
  unfold selectorLowRankedPhysicalPhaseSetupBody selectorLowRankedPhysicalPhaseSetupTime
  refine Ends.callToThen hFound ?_ ?_ (by omega) ?_
  · intro ret mid ⟨hReader,hMaskN,hMaskO,hKeep⟩
    have hOutside (base len j : ℕ) (hj : j < n) (h : Apart powers n base len) :
        Outside base len (powers+j) := by unfold Apart at h; unfold Outside; omega
    have hPowers' (j : ℕ) (hj : j < n) : mid (powers+j) = ((2^j : ℕ) : ℤ) := by
      rw [hKeep _
        (hOutside _ _ _ hj (hPowSeparate routeScratch 4 (by simp)))
        (hOutside _ _ _ hj (hPowSeparate natives 6 (by simp)))
        (hOutside _ _ _ hj (hPowSeparate ctx 43 (by simp)))]
      exact hPowers j hj
    have hRun := selectorLowCartesianRawSetup_meets (d := d+1) (μ := mid)
      (arena := arena) (srcN := srcN) (srcO := srcO) (dstN := dstN) (dstO := dstO)
      QN QO hSetupCode hLocator hB hL (by omega) hPowers'
      (hPowersRegion.trans hFr) (hArenaRegion.trans hFr)
      (hPowSeparate arena (3*n+6) (by simp [n])) hSpace hOne
      (by omega) (by omega) (by omega) (by omega) hWord
    have hMaskN' : mid ((natives : ℤ)+2).toNat = (selectorPhysicalGoodMask QN : ℤ) := by
      rwa [show ((natives : ℤ)+2).toNat = natives+2 by omega]
    have hMaskO' : mid ((natives : ℤ)+3).toNat = (selectorPhysicalGoodMask QO : ℤ) := by
      rwa [show ((natives : ℤ)+3).toNat = natives+3 by omega]
    have hFrKeep (i : ℕ) (hi : i ≠ 39) : frame (setLocal all 39 ret) i = frame all i := by
      rw [frame_setLocal,if_neg hi]
    have ha : frame (setLocal all 39 ret) 1 = (natives : ℤ) := (hFrKeep _ (by decide)).trans hF1
    have hb₁ : frame (setLocal all 39 ret) 2 = (dstN : ℤ) := (hFrKeep _ (by decide)).trans hF2
    have hb₂ : frame (setLocal all 39 ret) 3 = (dstO : ℤ) := (hFrKeep _ (by decide)).trans hF3
    have hc₁ : frame (setLocal all 39 ret) 4 = (M : ℤ) := (hFrKeep _ (by decide)).trans hF4
    have hc₂ : frame (setLocal all 39 ret) 5 = (k : ℤ) := (hFrKeep _ (by decide)).trans hF5
    have hp : frame (setLocal all 39 ret) 29 = (powers : ℤ) := (hFrKeep _ (by decide)).trans hF29
    have hq₁ : frame (setLocal all 39 ret) 36 = (arena : ℤ) := (hFrKeep _ (by decide)).trans hF36
    have hq₂ : frame (setLocal all 39 ret) 37 = (srcN : ℤ) := (hFrKeep _ (by decide)).trans hF37
    have hq₃ : frame (setLocal all 39 ret) 38 = (srcO : ℤ) := (hFrKeep _ (by decide)).trans hF38
    refine Ends.callToThen hRun ?_ ?_ (by omega) ?_
    · intro r out ⟨_,hScatter,hLocN,hLocO,hFrame⟩
      refine Ends.setTo 0 ⟨?_,?_,hScatter,hLocN,hLocO,?_,?_,?_⟩
        (by simp [Expr.Safe]; omega) ?_
      · change frame (setLocal (setLocal (setLocal all 39 ret) 0 r) 0 0) 0 = 0
        rw [frame_setLocal,if_pos rfl]
      · apply hReader.congr
        intro j hj
        exact hFrame _ (by rw [hReadLen] at hj; unfold Apart at hKeepLabels; unfold Outside; omega)
      · exact (hFrame _ (by unfold Apart at hKeepMasks; unfold Outside; omega)).trans hMaskN
      · exact (hFrame _ (by unfold Apart at hKeepMasks; unfold Outside; omega)).trans hMaskO
      · exact fun z _ hrs hnm hct har => (hFrame z har).trans (hKeep z hrs hnm hct)
      · simp only [List.map_map,hCost]
        light_time
    · constructor
      · intro e he
        simp only [List.mem_cons,List.not_mem_nil,or_false] at he
        rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
        · change (True ∧ (2 : ℤ) ≤ lim.word ∧ |frame (setLocal all 39 ret) 1+2| ≤ lim.word) ∧
            0 ≤ frame (setLocal all 39 ret) 1+2 ∧ frame (setLocal all 39 ret) 1+2 < lim.space
          rw [ha]
          simp only [true_and,abs_le]
          omega
        · change (True ∧ (3 : ℤ) ≤ lim.word ∧ |frame (setLocal all 39 ret) 1+3| ≤ lim.word) ∧
            0 ≤ frame (setLocal all 39 ret) 1+3 ∧ frame (setLocal all 39 ret) 1+3 < lim.space
          rw [ha]
          simp only [true_and,abs_le]
          omega
        all_goals trivial
      · simp only [List.map_cons,List.map_nil,Expr.val,Op.eval]
        change [mid (frame (setLocal all 39 ret) 1+2).toNat,
          mid (frame (setLocal all 39 ret) 1+3).toNat,frame (setLocal all 39 ret) 29,
          frame (setLocal all 39 ret) 36,frame (setLocal all 39 ret) 4,frame (setLocal all 39 ret) 5,
          frame (setLocal all 39 ret) 37,frame (setLocal all 39 ret) 38,
          frame (setLocal all 39 ret) 2,frame (setLocal all 39 ret) 3] = _
        rw [ha,hb₁,hb₂,hc₁,hc₂,hp,hq₁,hq₂,hq₃,hMaskN',hMaskO']
        rfl
    · simp only [List.map_map,hCost]
      light_time
  · constructor
    · intro e h
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
      trivial
    · rw [List.map_map]
      change (List.range 36).map (frame all) = phase
      calc
        _ = (List.range 36).map (frame phase) :=
          List.map_congr_left (fun i hi => hFrPhase i (List.mem_range.mp hi))
        _ = phase := by
          apply List.ext_getElem
          · simp [hLen]
          · intro i _ hi
            rw [List.getElem_map,List.getElem_range]
            simp only [frame,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi,Option.getD_some]
  · simp only [List.map_map,hCost]
    omega

/-- Start with the decoded phase and build all physical reader inputs. -/
theorem selectorLowRankedPhysicalSetupConcrete_meets
    {lim : Limits} {P : Program}
    {d entry pReader pNative pMeta pContext pWrite ctx natives dstN dstO M k maskCtx
      gamma xi bandWidth route arena blocks block bands stride lookupCtx routeCtx
      shiftTableL shiftTableR powers i j routeFr decodePowers bits band
      phase routeScratch masks baseL baseR fr scatterArena srcN srcO
      pLocators pLocator pBits pLists : ℕ} {μ : ℕ → ℤ}
    (good : Finset (WalshBandBlock M k)) (QL QR : ↥good) (right : Bool)
    (he : P[entry]? = some (selectorLowRankedPhysicalPhaseSetupBody pReader pLocators))
    (hReader : P[pReader]? = some (selectorLowRankedReaderSetupBody pNative pContext))
    (hNative : P[pNative]? = some (selectorLowRankedPhaseMetaBody pMeta))
    (hMetaCode : P[pMeta]? = some selectorLowNativeCartesianMetaBody)
    (hContext : P[pContext]? = some (selectorLowNativeReaderContextBody pWrite))
    (hWrite : P[pWrite]? = some walshLocatorPhysicalContextWriteBody)
    (hDepth : d+2 < lim.depth)
    (hDst : ctx+43 ≤ lim.space) (hMeta : natives+6 ≤ lim.space)
    (hApart : Apart natives 6 ctx 43) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hPhase : phase+8 ≤ lim.space) (hRouteScratch : routeScratch+4 ≤ lim.space)
    (hMaskRegion : masks+good.card ≤ lim.space)
    (hRegionL : baseL+good.card*2^M ≤ lim.space)
    (hRegionR : baseR+good.card*2^M ≤ lim.space)
    (hBand : μ (phase+2) = (band : ℤ)) (hBandFit : (band : ℤ) ≤ lim.word)
    (hMaskL : μ (phase+3) = ((selectorPhysicalGoodRank good QL).val : ℤ))
    (hMaskR : μ (phase+4) = ((selectorPhysicalGoodRank good QR).val : ℤ))
    (hMaskSep : Apart masks good.card routeScratch 4)
    (hLoadMask : ∀ Q : ↥good, μ (masks+(selectorPhysicalGoodRank good Q).val) =
      (selectorPhysicalGoodMask Q.val : ℤ))
    (hWord : ((2^(M+k) : ℕ) : ℤ) ≤ lim.word)
    (hSetupCode : P[pLocators]? = some (selectorLowCartesianRawSetupBody pLocator))
    (hLocator : P[pLocator]? = some (walshPackedMaskLocatorBody pBits pLists))
    (hB : P[pBits]? = some walshPackedSelectorBitsBody)
    (hL : P[pLists]? = some walshMaskLocatorListsBody)
    (hFr : fr ≤ lim.space) (hOne : 1 ≤ lim.word)
    (hNativeRegion : natives+6 ≤ fr)
    (hLocatorPowersRegion : decodePowers+(M+k) ≤ fr)
    (hArenaRegion : scatterArena+3*(M+k)+6 ≤ fr)
    (hSrcN : srcN+(M+k) ≤ fr) (hSrcO : srcO+(M+k) ≤ fr)
    (hDstN : dstN+(M+k) ≤ fr) (hDstO : dstO+(M+k) ≤ fr)
    (hPowSeparate : ∀ base len, (base,len) ∈ [(routeScratch,4),(natives,6),(ctx,43),
        (scatterArena,3*(M+k)+6)] → Apart decodePowers (M+k) base len)
    (hKeepLabels : Apart ctx 43 scatterArena (3*(M+k)+6))
    (hKeepMasks : Apart natives 6 scatterArena (3*(M+k)+6))
    (hLocatorPowers : ∀ j < M+k, μ (decodePowers+j) = ((2^j : ℕ) : ℤ))
    (hInputFit : ∀ z ∈ selectorLowNativeReaderContextInputs ctx natives dstN dstO M k
      maskCtx gamma xi bandWidth route arena blocks block bands stride lookupCtx routeCtx
      shiftTableL shiftTableR powers i j routeFr decodePowers bits right, |z| ≤ lim.word) :
    let ptrL := baseL+(selectorPhysicalGoodRank good QL).val*2^M
    let ptrR := baseR+(selectorPhysicalGoodRank good QR).val*2^M
    let args := walshLocatorPhysicalArgs dstN dstO M k maskCtx gamma xi
      band bandWidth route arena right.toNat blocks block bands stride
      lookupCtx routeCtx shiftTableL shiftTableR powers ptrL ptrR i j routeFr decodePowers bits right
    let loc := selectorLowNativeReaderContextInputs ctx natives dstN dstO M k
      maskCtx gamma xi bandWidth route arena blocks block bands stride lookupCtx routeCtx
      shiftTableL shiftTableR powers i j routeFr decodePowers bits right
    let n := M+k
    let locN := scatterArena+n
    let locO := locN+n
    let scatter := locO+n
    Meets lim P entry d
      ((loc ++ ([phase,routeScratch,masks,baseL,baseR] : List ℤ)) ++
        ([scatterArena,srcN,srcO] : List ℤ)) μ
      (selectorLowRankedPhysicalPhaseSetupTime selectorLowRankedReaderSetupTime M k) (fun ret out =>
        ret = 0 ∧ Seg out ctx args ∧
        (∀ j : Fin 6, out (scatter+j.val) =
          ([srcN,srcO,locN,locO,dstN,dstO][j.val] : ℤ)) ∧
        (∀ j : Fin n, out (locN+j.val) =
          ((binaryLocatorIndex M k QL.val (finSumFinEquiv.symm j)).val : ℤ)) ∧
        (∀ j : Fin n, out (locO+j.val) =
          ((binaryLocatorIndex M k QR.val (finSumFinEquiv.symm j)).val : ℤ)) ∧
        out (natives+2) = (selectorPhysicalGoodMask QL.val : ℤ) ∧
        out (natives+3) = (selectorPhysicalGoodMask QR.val : ℤ) ∧
        ∀ z < fr, Outside routeScratch 4 z → Outside natives 6 z →
          Outside ctx 43 z → Outside scatterArena (3*n+6) z → out z = μ z) := by
  intro ptrL ptrR args loc n locN locO scatter
  have hInit := selectorLowRankedReaderSetup_meets (d := d+1) good QL QR right hReader
    hNative hMetaCode hContext hWrite (by omega) hDst hMeta hApart hSpace hPhase hRouteScratch
    hMaskRegion hRegionL hRegionR hBand hBandFit hMaskL hMaskR hMaskSep hLoadMask hWord hInputFit
  exact selectorLowRankedPhysicalPhaseSetup_meets
    (loc ++ ([phase,routeScratch,masks,baseL,baseR] : List ℤ)) args rfl rfl QL.val QR.val
    he hSetupCode hLocator hB hL hDepth hSpace hFr hOne rfl rfl rfl rfl rfl rfl
    hNativeRegion hLocatorPowersRegion hArenaRegion hSrcN hSrcO hDstN hDstO hPowSeparate
    hKeepLabels hKeepMasks hLocatorPowers hWord hInit


/-- The reader header uses the decoded side, block, and translation
ordinals. Its phase pointer refers to the shared decoded record. -/
def selectorLowPhaseHeaderField (j : ℕ) : Option ℕ :=
  match j with
  | 16 => some 0
  | 18 => some 1
  | 26 => some 6
  | 27 => some 7
  | _ => none

private def selectorLowPhaseHeaderExpr (j : ℕ) : Expr :=
  if j = 31 then v 1 else
    match selectorLowPhaseHeaderField j with
    | some off => M (v 1 +' k off)
    | none => M (v 0 +' k (5+j))

def selectorLowPhaseHeaderArgs (μ : ℕ → ℤ) (cfg record : ℕ) : List ℤ :=
  (List.range 39).map fun j => if j = 31 then (record : ℤ) else
    match selectorLowPhaseHeaderField j with
    | some off => μ (record+off)
    | none => μ (cfg+5+j)

/-- Dispatch the physical initializer and then the batch for this phase.
The rank decoder and the output cursor use the same ABI. -/
def selectorLowInitializedPhaseBody (pSetup pBatch : ℕ) : Stmt :=
  .call pSetup ((List.range 39).map selectorLowPhaseHeaderExpr) 3 ;;
  .call pBatch [v 0,v 1,v 2] 0

private theorem selectorLowPhaseHeaderField_lt {j off : ℕ}
    (h : selectorLowPhaseHeaderField j = some off) : off < 8 := by
  unfold selectorLowPhaseHeaderField at h
  split at h <;> simp_all <;> omega

theorem selectorLowInitializedPhase_meets {lim : Limits} {P : Program}
    {d entry pSetup pBatch cfg record dst setupFuel batchFuel : ℕ} {μ : ℕ → ℤ}
    (ready : (ℕ → ℤ) → Prop) (post : ℤ → (ℕ → ℤ) → Prop)
    (he : P[entry]? = some (selectorLowInitializedPhaseBody pSetup pBatch))
    (hDepth : d < lim.depth) (hCfg : cfg+44 ≤ lim.space)
    (hRecord : record+8 ≤ lim.space) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hSetup : Meets lim P pSetup (d+1) (selectorLowPhaseHeaderArgs μ cfg record) μ setupFuel
      (fun _ out => ready out))
    (hBatch : ∀ mid, ready mid → Meets lim P pBatch (d+1) [cfg,record,dst] mid batchFuel post) :
    Meets lim P entry d [cfg,record,dst] μ (setupFuel+batchFuel+345) post := by
  have hSafe (j : ℕ) (hj : j < 39) :
      (selectorLowPhaseHeaderExpr j).Safe lim ⟨frame [cfg,record,dst],μ⟩ := by
    unfold selectorLowPhaseHeaderExpr
    split
    · trivial
    · split
      · rename_i off h
        have ho := selectorLowPhaseHeaderField_lt h
        simp [Expr.Safe,Limits.Addr,abs_le]
        omega
      · simp [Expr.Safe,Limits.Addr,abs_le]
        omega
  have hRead (j : ℕ) : (selectorLowPhaseHeaderExpr j).val ⟨frame [cfg,record,dst],μ⟩ =
      if j = 31 then (record : ℤ) else
        match selectorLowPhaseHeaderField j with
        | some off => μ (record+off)
        | none => μ (cfg+5+j) := by
    unfold selectorLowPhaseHeaderExpr
    split
    · rfl
    · split
      · rename_i off _
        change μ ((record : ℤ)+off).toNat = _
        rw [← Nat.cast_add,Int.toNat_natCast]
      · change μ ((cfg : ℤ)+(5+j : ℕ)).toNat = _
        rw [← Nat.cast_add,Int.toNat_natCast,Nat.add_assoc]
  have hCost : ((List.range 39).map (Expr.cost ∘ selectorLowPhaseHeaderExpr)).sum ≤ 315 := by
    decide +kernel
  apply Meets.of_body he
  unfold selectorLowInitializedPhaseBody
  refine Ends.callToThen hSetup ?_ ?_ hDepth ?_
  · intro ret mid hReady
    exact Ends.callTo (hBatch mid hReady) (fun _ _ h => h)
      (by light_side) hDepth (by light_time)
  · constructor
    · intro e he
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp he
      exact hSafe j (List.mem_range.mp hj)
    · unfold selectorLowPhaseHeaderArgs
      rw [List.map_map]
      exact List.map_congr_left (fun j _ => hRead j)
  · simp only [List.map_map]
    omega

/-- Select active and constant catalogs using the side in the decoded phase
header. The extra words are the active left/right and constant left/right bases. -/
def selectorLowSourceGatedPhaseBranchBody (pLeft pRight : ℕ) : Stmt :=
  .ite (v 16 =' k 1)
    (.call pRight (((List.range 39).map v) ++ [v 40,v 41]) 0)
    (.call pLeft (((List.range 39).map v) ++ [v 39,v 42]) 0)

theorem selectorLowSourceGatedPhaseBranch_meets
    {lim : Limits} {P : Program} {d entry pLeft pRight fuel activeL activeR constantL constantR : ℕ}
    {mem : ℕ → ℤ} (phase : List ℤ) (right : Bool) (ready : (ℕ → ℤ) → Prop)
    (he : P[entry]? = some (selectorLowSourceGatedPhaseBranchBody pLeft pRight))
    (hLen : phase.length = 39) (hSide : frame phase 16 = walshLocatorBitWord right)
    (hOne : 1 ≤ lim.word) (hDepth : d < lim.depth)
    (hRun : Meets lim P (if right then pRight else pLeft) (d+1)
      (phase ++ ([(if right then activeR else activeL : ℕ),
        (if right then constantL else constantR : ℕ)] : List ℤ))
      mem fuel (fun _ out => ready out)) :
    Meets lim P entry d (phase ++ ([activeL,activeR,constantL,constantR] : List ℤ))
      mem (fuel+55) (fun _ out => ready out) := by
  let tail : List ℤ := [activeL,activeR,constantL,constantR]
  let all := phase ++ tail
  have hFr (j : ℕ) (hj : j < 39) : frame all j = frame phase j := by
    have hj' : j < phase.length := by omega
    simp [all,frame,List.getD_eq_getElem?_getD,List.getElem?_append,hj']
  have hHeader : (List.range 39).map (frame all) = phase := by
    calc
      _ = (List.range 39).map (frame phase) := by
        apply List.map_congr_left
        intro j hj
        exact hFr j (List.mem_range.mp hj)
      _ = phase := by
        apply List.ext_getElem
        · simp [hLen]
        · intro j _ hj
          rw [List.getElem_map,List.getElem_range]
          simp only [frame,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj,Option.getD_some]
  have hFrTail (j : ℕ) : frame all (39+j) = frame tail j := by
    simp [all,frame,List.getD_eq_getElem?_getD,List.getElem?_append,hLen,show ¬ 39+j < 39 by omega]
  have hSide' : frame all 16 = walshLocatorBitWord right := (hFr 16 (by decide)).trans hSide
  have hCost : ((List.range 39).map (Expr.cost ∘ v)).sum = 39 := by decide +kernel
  apply Meets.of_body he
  unfold selectorLowSourceGatedPhaseBranchBody
  refine Ends.iteLast ?_ ?_ ?_ ?_
  · intro ht
    have hr : right = true := by
      change frame all 16 = 1 at ht
      cases right <;> simp_all [walshLocatorBitWord]
    subst right
    refine Ends.callTo hRun (fun _ _ h => h) ?_ hDepth ?_
    · constructor
      · intro e he
        rcases List.mem_append.mp he with h | h
        · obtain ⟨j,_,rfl⟩ := List.mem_map.mp h
          trivial
        · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
          rcases h with rfl|rfl <;> trivial
      · rw [List.map_append,List.map_map]
        change (List.range 39).map (frame all) ++ [frame all (39+1),frame all (39+2)] = _
        rw [hHeader,hFrTail,hFrTail]
        rfl
    · simp only [List.map_append,List.map_map,List.sum_append,hCost]
      light_time
  · intro hf
    have hr : right = false := by
      change ¬ frame all 16 = 1 at hf
      cases right <;> simp_all [walshLocatorBitWord]
    subst right
    refine Ends.callTo hRun (fun _ _ h => h) ?_ hDepth ?_
    · constructor
      · intro e he
        rcases List.mem_append.mp he with h | h
        · obtain ⟨j,_,rfl⟩ := List.mem_map.mp h
          trivial
        · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
          rcases h with rfl|rfl <;> trivial
      · rw [List.map_append,List.map_map]
        change (List.range 39).map (frame all) ++ [frame all (39+0),frame all (39+3)] = _
        rw [hHeader,hFrTail,hFrTail]
        rfl
    · simp only [List.map_append,List.map_map,List.sum_append,hCost]
      light_time
  · simp [Cond.Safe,Expr.Safe,hOne]
  · light_time

/-- Catalog pointers live immediately after the packed occupied-phase
configuration. They are passed in the branch routine's header order. -/
def selectorLowSourceGatedPhaseHeaderArgs (μ : ℕ → ℤ) (cfg record : ℕ) : List ℤ :=
  selectorLowPhaseHeaderArgs μ cfg record ++ [82,83,84,85].map (fun off => μ (cfg+off))

def selectorLowSourceGatedInitializedPhaseBody (pSetup pBatch : ℕ) : Stmt :=
  .call pSetup (((List.range 39).map selectorLowPhaseHeaderExpr) ++
    [82,83,84,85].map (fun off => M (v 0 +' k off))) 3 ;;
  .call pBatch [v 0,v 1,v 2] 0

theorem selectorLowSourceGatedInitializedPhase_meets {lim : Limits} {P : Program}
    {d entry pSetup pBatch cfg record dst setupFuel batchFuel : ℕ} {μ : ℕ → ℤ}
    (ready : (ℕ → ℤ) → Prop) (post : ℤ → (ℕ → ℤ) → Prop)
    (he : P[entry]? = some (selectorLowSourceGatedInitializedPhaseBody pSetup pBatch))
    (hDepth : d < lim.depth) (hCfg : cfg+44 ≤ lim.space)
    (hCatalogs : cfg+86 ≤ lim.space) (hRecord : record+8 ≤ lim.space) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hSetup : Meets lim P pSetup (d+1) (selectorLowSourceGatedPhaseHeaderArgs μ cfg record) μ setupFuel
      (fun _ out => ready out))
    (hBatch : ∀ mid, ready mid → Meets lim P pBatch (d+1) [cfg,record,dst] mid batchFuel post) :
    Meets lim P entry d [cfg,record,dst] μ (setupFuel+batchFuel+385) post := by
  have hSafe (j : ℕ) (hj : j < 39) :
      (selectorLowPhaseHeaderExpr j).Safe lim ⟨frame [cfg,record,dst],μ⟩ := by
    unfold selectorLowPhaseHeaderExpr
    split
    · trivial
    · split
      · rename_i off h
        have ho := selectorLowPhaseHeaderField_lt h
        simp [Expr.Safe,Limits.Addr,abs_le]
        omega
      · simp [Expr.Safe,Limits.Addr,abs_le]
        omega
  have hRead (j : ℕ) : (selectorLowPhaseHeaderExpr j).val ⟨frame [cfg,record,dst],μ⟩ =
      if j = 31 then (record : ℤ) else
        match selectorLowPhaseHeaderField j with
        | some off => μ (record+off)
        | none => μ (cfg+5+j) := by
    unfold selectorLowPhaseHeaderExpr
    split
    · rfl
    · split
      · rename_i off _
        change μ ((record : ℤ)+off).toNat = _
        rw [← Nat.cast_add,Int.toNat_natCast]
      · change μ ((cfg : ℤ)+(5+j : ℕ)).toNat = _
        rw [← Nat.cast_add,Int.toNat_natCast,Nat.add_assoc]
  have hCost : ((List.range 39).map (Expr.cost ∘ selectorLowPhaseHeaderExpr)).sum ≤ 315 := by
    decide +kernel
  have hCatRead (j : ℕ) : (M (v 0 +' k j)).val ⟨frame [cfg,record,dst],μ⟩ = μ (cfg+j) := by
    change μ ((cfg : ℤ)+(j : ℤ)).toNat = _
    rw [← Nat.cast_add,Int.toNat_natCast]
  have hCatCost : ([82,83,84,85].map (Expr.cost ∘ fun j => M (v 0 +' k j))).sum ≤ 32 := by
    decide +kernel
  apply Meets.of_body he
  unfold selectorLowSourceGatedInitializedPhaseBody
  refine Ends.callToThen hSetup ?_ ?_ hDepth ?_
  · intro ret mid hReady
    exact Ends.callTo (hBatch mid hReady) (fun _ _ h => h)
      (by light_side) hDepth (by light_time)
  · constructor
    · intro e he
      rcases List.mem_append.mp he with h | h
      · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
        exact hSafe j (List.mem_range.mp hj)
      · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
        have hj' : j ≤ 85 := by simp at hj; omega
        simp [Expr.Safe,Limits.Addr,abs_le]
        omega
    · unfold selectorLowSourceGatedPhaseHeaderArgs selectorLowPhaseHeaderArgs
      rw [List.map_append,List.map_map,List.map_map]
      exact congrArg₂ List.append (List.map_congr_left (fun j _ => hRead j))
        (List.map_congr_left (fun j _ => hCatRead j))
  · simp only [List.map_append,List.sum_append,List.map_map]
    omega

/-- Charge the actual source-gated initialization and packed batch calls
with the cost of loading their dispatcher arguments. -/
theorem selectorLowSourceGatedInitializedPhase_time_le
    {lim : Limits} {P : Program}
    {d t pSetup pBatch cfg record dst setupFuel batchFuel : ℕ}
    {μ : ℕ → ℤ} {out : State} {setup batch : Stmt}
    (hSetup : P[pSetup]? = some setup) (hBatch : P[pBatch]? = some batch)
    (h : Exec lim P d (selectorLowSourceGatedInitializedPhaseBody pSetup pBatch)
      ⟨frame [cfg,record,dst],μ⟩ out t)
    (hSetupTime : ∀ after work, Exec lim P (d+1) setup
      ⟨frame (selectorLowSourceGatedPhaseHeaderArgs μ cfg record),μ⟩ after work → work ≤ setupFuel)
    (hBatchTime : ∀ (before after : State) work, Exec lim P (d+1) batch
      ⟨frame [cfg,record,dst],before.mem⟩ after work → work ≤ batchFuel) :
    t ≤ setupFuel+batchFuel+385 := by
  let a := State.mk (frame [cfg,record,dst]) μ
  let args := ((List.range 39).map selectorLowPhaseHeaderExpr) ++
    [82,83,84,85].map (fun off => M (v 0 +' k off))
  have hArgs : args.map (·.val a) = selectorLowSourceGatedPhaseHeaderArgs μ cfg record := by
    unfold args selectorLowSourceGatedPhaseHeaderArgs selectorLowPhaseHeaderArgs
    rw [List.map_append,List.map_map,List.map_map]
    apply congrArg₂ List.append
    · apply List.map_congr_left
      intro j _
      simp only [Function.comp_apply]
      unfold selectorLowPhaseHeaderExpr
      split
      · rfl
      · split
        · rename_i off _
          change μ ((record : ℤ)+(off : ℤ)).toNat = _
          rw [← Nat.cast_add,Int.toNat_natCast]
        · change μ ((cfg : ℤ)+((5+j : ℕ) : ℤ)).toNat = _
          rw [← Nat.cast_add,Int.toNat_natCast,Nat.add_assoc]
    · apply List.map_congr_left
      intro off _
      change μ ((cfg : ℤ)+(off : ℤ)).toNat = _
      rw [← Nat.cast_add,Int.toNat_natCast]
  unfold selectorLowSourceGatedInitializedPhaseBody at h
  cases h with | seq hFirst hSecond =>
  cases hFirst with | @call _ _ mid _ _ _ _ firstTime _ hCode _ hFirst =>
  rw [hSetup,Option.some.injEq] at hCode
  subst_vars
  have hFirstBound := hSetupTime mid firstTime (by
    change Exec lim P (d+1) _ ⟨frame (args.map (·.val a)),μ⟩ mid firstTime at hFirst
    rwa [hArgs] at hFirst)
  cases hSecond with | @call _ _ final _ _ _ _ secondTime _ hCode _ hSecond =>
  rw [hBatch,Option.some.injEq] at hCode
  subst_vars
  have hSecondBound := hBatchTime mid final secondTime
    (by simpa [frame,Expr.val,Function.update_of_ne] using hSecond)
  have hCost : (args.map Expr.cost).sum ≤ 360 := by decide +kernel
  change (args.map Expr.cost).sum + 2 + firstTime + (5 + secondTime) ≤ _
  omega

/-- Substitute a ranked initializer's exact header. The four changing
fields and the record pointer are read from their dedicated inputs. -/
theorem selectorLowPhaseHeaderArgs_eq {μ : ℕ → ℤ} {cfg record : ℕ}
    (header : List ℤ) (hLen : header.length = 39)
    (hPtr : header[31]? = some (record : ℤ))
    (hFixed : ∀ j < 39, j ≠ 31 → selectorLowPhaseHeaderField j = none →
      header[j]? = some (μ (cfg+5+j)))
    (hFields : ∀ j off, j < 39 → selectorLowPhaseHeaderField j = some off →
      header[j]? = some (μ (record+off))) :
    selectorLowPhaseHeaderArgs μ cfg record = header := by
  apply List.ext_getElem
  · simp [selectorLowPhaseHeaderArgs,hLen]
  · intro j hj hr
    have hj' : j < 39 := by omega
    simp only [selectorLowPhaseHeaderArgs,List.getElem_map,List.getElem_range]
    have hGet := List.getElem?_eq_getElem hr
    split
    · rename_i h
      subst j
      exact Option.some.inj (hPtr.symm.trans hGet)
    · rename_i h
      split
      · rename_i off ho
        exact Option.some.inj ((hFields j off hj' ho).symm.trans hGet)
      · rename_i ho
        exact Option.some.inj ((hFixed j hj' h ho).symm.trans hGet)


/-- Connect the decoded phase record to the physical initializer's exact
header, leaving only the shared geometry fields to the configuration. -/
theorem selectorLowRankedPhysicalHeader_eq
    {blocks bands masks channels shifts cfg record ctx natives dstN dstO M k maskCtx gamma xi
      bandWidth route arena stride lookupCtx routeCtx shiftTableL shiftTableR powers routeFr
      decodePowers bits routeScratch catalog baseL baseR scatterArena srcN srcO : ℕ} {μ : ℕ → ℤ}
    (r : Fin (2*(blocks*(bands*(masks*(masks*(channels*shifts^2)))))))
    (hDecoded : Seg μ record (selectorLowCartesianRankWords r)) :
    let p := (selectorLowCartesianPhaseRank blocks bands masks (channels*shifts^2)).symm r
    let c := (selectorLowCartesianPhaseCopyRank channels shifts).symm p.2.2.2.2.2
    let right := decide (p.1.val = 1)
    let loc := selectorLowNativeReaderContextInputs ctx natives dstN dstO M k maskCtx gamma xi
      bandWidth route arena blocks p.2.1.val bands stride lookupCtx routeCtx shiftTableL shiftTableR
      powers c.2.1.val c.2.2.val routeFr decodePowers bits right
    let header := (loc ++ ([record,routeScratch,catalog,baseL,baseR] : List ℤ)) ++
      ([scatterArena,srcN,srcO] : List ℤ)
    (∀ j < 39, j ≠ 31 → selectorLowPhaseHeaderField j = none →
      header[j]? = some (μ (cfg+5+j))) →
    selectorLowPhaseHeaderArgs μ cfg record = header := by
  intro p c right loc header hFixed
  have hSide : walshLocatorBitWord right = (p.1.val : ℤ) := by
    dsimp [right,walshLocatorBitWord]
    have hp := p.1.isLt
    change p.1.val < 2 at hp
    by_cases h : p.1.val = 1
    · simp [h]
    · have hz : p.1.val = 0 := by omega
      simp [hz]
  apply selectorLowPhaseHeaderArgs_eq header rfl rfl hFixed
  intro j off _ h
  unfold selectorLowPhaseHeaderField at h
  split at h
  · have hOff : off = 0 := Option.some.inj h.symm
    subst off
    have hGet : μ (record+0) = (p.1.val : ℤ) := hDecoded 0 (by change 0 < 8; decide)
    change some (walshLocatorBitWord right) = some (μ (record+0))
    rw [hSide,hGet]
  · have hOff : off = 1 := Option.some.inj h.symm
    subst off
    exact congrArg some (hDecoded 1 (by change 1 < 8; decide)).symm
  · have hOff : off = 6 := Option.some.inj h.symm
    subst off
    exact congrArg some (hDecoded 6 (by change 6 < 8; decide)).symm
  · have hOff : off = 7 := Option.some.inj h.symm
    subst off
    exact congrArg some (hDecoded 7 (by change 7 < 8; decide)).symm
  · contradiction


/-- The configured batch row follows the five decoder words and the
39 initializer fields. The reused loader inserts the output cursor. -/
def selectorLowConfiguredBatchBody (pJob : ℕ) : Stmt :=
  .call pJob [v 0 +' k 44,k 0,v 2] 0

theorem selectorLowConfiguredBatch_meets {lim : Limits} {P : Program}
    {d entry pJob pBatch cfg record dst fuel : ℕ} {μ : ℕ → ℤ}
    {post : ℤ → (ℕ → ℤ) → Prop}
    (he : P[entry]? = some (selectorLowConfiguredBatchBody pJob))
    (hJob : P[pJob]? = some (selectorLowCartesianPhaseJobBody pBatch))
    (hDepth : d+1 < lim.depth) (hCfg : cfg+62 ≤ lim.space) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hRun : Meets lim P pBatch (d+2) (selectorLowCartesianPhaseJobArgs μ (cfg+44) 0 dst)
      μ fuel post) :
    Meets lim P entry d [cfg,record,dst] μ (fuel+190) post := by
  have hLoad := selectorLowCartesianPhaseJob_meets hJob (by omega)
    (by simpa using hCfg) hSpace hRun
  apply Meets.of_body he
  unfold selectorLowConfiguredBatchBody
  exact Ends.callTo hLoad (fun _ _ h => h)
    (by light_side [Nat.cast_add]) (by omega) (by light_time)

theorem selectorLowCartesianPhaseJobArgs_of_row {μ : ℕ → ℤ} {table dst : ℕ}
    (row : List ℤ) (hLen : row.length = 18) (hRow : Seg μ table row) :
    selectorLowCartesianPhaseJobArgs μ table 0 dst = row.set 5 (dst : ℤ) := by
  apply List.ext_getElem
  · simp [selectorLowCartesianPhaseJobArgs,hLen]
  · intro j hj hr
    have hj' : j < row.length := by simpa using hr
    simp only [selectorLowCartesianPhaseJobArgs,List.getElem_map,List.getElem_range,
      Nat.mul_zero,Nat.add_zero,List.getElem_set]
    by_cases h : j = 5
    · simp [h]
    · simpa only [if_neg h, if_neg (Ne.symm h)] using hRow j hj'


/-- Execute the concrete root producer and canonical coefficient batch
through the ranked phase callback ABI. -/
theorem selectorLowConfiguredCartesianCanonicalBatch_meets {lim : Limits} {P : Program}
    {d entry pLoad pCanonical cfg record pContext pRow pBatch pJobs pJob context base stride jobs dst count M k pInput ctx : ℕ} {μ : ℕ → ℤ}
    (right : Bool) (raw : AlignedRawHalf M k → ℤ) (opposite : Fin M → Fin 3)
    (rootCode : SelectorLowPackedRootCode P) (jobCode : SelectorLowCanonicalJobCode P)
    (request : Fin count → SelectorLowCanonicalJobSpec M k) (keep : ℕ → Prop)
    (L : SelectorLowPackedRootLayout lim M k context base stride
      (selectorLowGeneratedContextKeep keep context (4^k*3^k)) raw opposite)
    (A : SelectorLowCanonicalJobArena lim k
      (selectorLowCanonicalBatchKeep (selectorLowGeneratedContextKeep keep context (4^k*3^k))
        base ((4^k*3^k)*(2^M*stride)) dst count))
    (he : P[entry]? = some (selectorLowConfiguredBatchBody pLoad))
    (hLoad : P[pLoad]? = some (selectorLowCartesianPhaseJobBody pCanonical))
    (hCanonical : P[pCanonical]? = some (selectorLowContextCanonicalBatchBody pContext pBatch))
    (hCfg : cfg+62 ≤ lim.space)
    (hContext : P[pContext]? = some (selectorLowOuterContextBody pRow))
    (hContextRow : P[pRow]? = some selectorLowOuterContextRowBody)
    (hBatch : P[pBatch]? = some (selectorLowSharedRootsBatchBody rootCode.bins pJobs))
    (hContextKeep : ∀ i, keep i → Outside context (11*(4^k*3^k)) i)
    (hContextDst : Apart context (11*(4^k*3^k)) dst count)
    (hDescriptor : ∀ a < 4^k*3^k, L.descriptors a = a)
    (inputCode : SelectorLowCartesianInputCode P pInput)
    (fuel : ℕ → ℕ)
    (hSharedInput : P[rootCode.input]? = some (selectorLowCartesianSharedInputBody pInput))
    (hSrc : L.src+4^M ≤ L.fr) (hDst : L.dst+4^M ≤ L.fr) (hPow : L.powers+M ≤ L.fr)
    (hRoute : (selectorLowPrivateBuffers L.rsrc L.rdst M).1+3^M ≤ L.fr)
    (hFr : L.fr ≤ lim.space)
    (hSep : Apart L.src (4^M) L.dst (4^M))
    (hSP : Apart L.src (4^M) L.powers M) (hDP : Apart L.dst (4^M) L.powers M)
    (hRS : Apart (selectorLowPrivateBuffers L.rsrc L.rdst M).1 (3^M) L.src (4^M))
    (hRD : Apart (selectorLowPrivateBuffers L.rsrc L.rdst M).1 (3^M) L.dst (4^M))
    (hRP : Apart (selectorLowPrivateBuffers L.rsrc L.rdst M).1 (3^M) L.powers M)
    (hCtx : ctx+18 = L.src) (hCtxKeep : ∀ j < 18, keep (ctx+j))
    (hCtxDst : Outside L.dst (4^M) ctx) (hCtxWord : |μ ctx| ≤ lim.word)
    (hFuel : ∀ a < 4^k*3^k, fuel a+165 ≤ L.fuel a)
    (hOperand : ∀ (a : ℕ), a < 4^k*3^k → ∀ i < 4^M, ∀ mem,
      (∀ x, keep x → x ≠ ctx → mem x = μ x) →
      Meets lim P inputCode.operand (d+12)
        ((a : ℤ) :: (selectorLowOperandRowArgs μ ctx i).drop 1)
        mem (fuel a) (fun ret out =>
          ret = selectorLowRawBlock raw opposite (selectorLowSharedOuterWordAt k a) i ∧
          Kept mem out L.fr))
    (hJobs : P[pJobs]? = some (selectorLowOuterBlocksBody pJob))
    (hJob : P[pJob]? = some (selectorLowSharedRootJobBody jobCode.derived))
    (hDepth : d+13 < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word) (hSmall : (19 : ℤ) ≤ lim.word)
    (hJobsFit : jobs+19*count ≤ lim.space) (hDstJobs : dst+count ≤ lim.space)
    (hRoot : base+(4^k*3^k)*(2^M*stride) ≤ lim.space)
    (hRootDst : Apart base ((4^k*3^k)*(2^M*stride)) dst count)
    (hKeepDst : ∀ j < count, ¬ keep (dst+j))
    (hOpp : ∀ i, lowRunPrivateOpposite right (request i).channel = opposite)
    (hDegree : ∀ i, (request i).degree < stride)
    (hTerms : ∀ i, (request i).terms ≤ A.capacity)
    (hSum : ∀ i, (request i).SumFits lim right raw)
    (hSrcJobs : ∀ i, (request i).src+4*(k+k) ≤ lim.space)
    (hSrcFlags : ∀ i, Apart (request i).src (4*(k+k)) A.flags (4*(k+k)))
    (hSourceKeep : ∀ i, ∀ j < 4*(k+k), keep ((request i).src+j))
    (hRecordKeep : ∀ i : Fin count, ∀ j < 19, keep (jobs+19*i.val+j))
    (hData : ∀ i, ∀ j : Fin (k+k), Seg μ ((request i).src+4*j.val)
      (selectorLowCoordinateFourBits (selectorLowCoordinateWindowSource (request i).inside
        (request i).cap (request i).group (request i).slot (SelectorLowCanonicalJobSpec.order j))))
    (hRow : ∀ i : Fin count, Seg μ (jobs+19*i.val) (A.args (request i) right base stride))
    (hConfig : Seg μ (cfg+44)
      [context,base,((4^k*3^k : ℕ) : ℤ),((2^M*stride : ℕ) : ℤ),jobs,0,count,
        L.rsrc,L.rdst,M,stride,0,1,L.src,L.dst,L.powers,((4^M : ℕ) : ℤ),((3^M : ℕ) : ℤ)]) :
    Meets lim P entry d [cfg,record,dst] μ
      (115*(4^k*3^k)+(L.time+((155*(k+k)+55)*(∑ i : Fin count, (request i).terms)+
        count*(1220*(k+k)+805)+5)+40)+80+190)
      (fun _ out => (∀ i : Fin count, out (dst+i.val) = (request i).value right raw) ∧
        SelectorLowSharedRootsLoaded right raw opposite base stride out ∧
        ∀ z, keep z → out z = μ z) := by
  refine selectorLowConfiguredBatch_meets he hLoad (by omega) hCfg hSpace ?_
  rw [selectorLowCartesianPhaseJobArgs_of_row _ rfl hConfig]
  exact selectorLowBuiltCartesianCanonicalBatch_meets right raw opposite rootCode jobCode request keep
    L A hCanonical hContext hContextRow hBatch hContextKeep hContextDst hDescriptor inputCode fuel
    hSharedInput hSrc hDst hPow hRoute hFr hSep hSP hDP hRS hRD hRP hCtx hCtxKeep hCtxDst hCtxWord
    hFuel hOperand hJobs hJob (by omega) hSpace hSmall hJobsFit hDstJobs hRoot hRootDst hKeepDst
    hOpp hDegree hTerms hSum hSrcJobs hSrcFlags hSourceKeep hRecordKeep hData hRow


/-- Install a phase's coefficient job span in the shared batch row. -/
def selectorLowConfigureBatchJobsBody : Stmt :=
  .store (v 0 +' k 48) (v 1) ;;
  .store (v 0 +' k 50) (v 2) ;;
  .set 0 (k 0)

theorem selectorLowConfigureBatchJobs_meets {lim : Limits} {P : Program}
    {d entry cfg jobs count : ℕ} {μ : ℕ → ℤ}
    (row : List ℤ)
    (he : P[entry]? = some selectorLowConfigureBatchJobsBody)
    (hCfg : cfg+62 ≤ lim.space) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hJobs : (jobs : ℤ) ≤ lim.word) (hCount : (count : ℤ) ≤ lim.word)
    (hLen : row.length = 18) (hRow : Seg μ (cfg+44) row) :
    Meets lim P entry d [cfg,jobs,count] μ 30
      (fun ret out => ret = 0 ∧ Seg out (cfg+44) ((row.set 4 (jobs : ℤ)).set 6 (count : ℤ)) ∧
        ∀ z, z ≠ cfg+48 → z ≠ cfg+50 → out z = μ z) := by
  apply Meets.of_body he
  unfold selectorLowConfigureBatchJobsBody
  light_store (cfg+48) (jobs : ℤ) using Nat.cast_add
  light_store (cfg+50) (count : ℤ) using Nat.cast_add
  light_set 0
  refine ⟨rfl,?_,?_⟩
  swap
  · intro z hj hc
    change Function.update (Function.update μ (cfg+48) (jobs : ℤ)) (cfg+50) (count : ℤ) z = _
    rw [Function.update_of_ne hc,Function.update_of_ne hj]
  intro j hj
  have hj' : j < row.length := by simpa using hj
  change Function.update (Function.update μ (cfg+48) (jobs : ℤ)) (cfg+50) (count : ℤ) (cfg+44+j) = _
  simp only [List.getElem_set]
  by_cases h6 : j = 6
  · subst j
    simp [show cfg+44+6 = cfg+50 by omega]
  · by_cases h4 : j = 4
    · subst j
      simp [Function.update_of_ne (show cfg+44+4 ≠ cfg+50 by omega),
        show cfg+44+4 = cfg+48 by omega]
    · rw [Function.update_of_ne (by omega),Function.update_of_ne (by omega)]
      simpa only [if_neg (Ne.symm h6),if_neg (Ne.symm h4)] using hRow j hj'

/-- After configuring the job span, dispatch the existing batch loader.
The destination is still the ranked sweep's output cursor. -/
def selectorLowConfiguredJobsBatchBody (pConfig pBatch : ℕ) : Stmt :=
  .call pConfig [v 0,v 3,v 4] 5 ;;
  .call pBatch [v 0,v 1,v 2] 0

theorem selectorLowConfiguredJobsBatch_meets {lim : Limits} {P : Program}
    {d entry pConfig pBatch cfg record dst jobs count fuel : ℕ} {μ : ℕ → ℤ}
    (row : List ℤ) (keep : ℕ → Prop) (post : ℤ → (ℕ → ℤ) → Prop)
    (he : P[entry]? = some (selectorLowConfiguredJobsBatchBody pConfig pBatch))
    (hConfig : P[pConfig]? = some selectorLowConfigureBatchJobsBody)
    (hDepth : d < lim.depth)
    (hCfg : cfg+62 ≤ lim.space) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hJobs : (jobs : ℤ) ≤ lim.word) (hCount : (count : ℤ) ≤ lim.word)
    (hLen : row.length = 18) (hRow : Seg μ (cfg+44) row)
    (hKeep : ∀ z, keep z → z ≠ cfg+48 ∧ z ≠ cfg+50)
    (hBatch : ∀ mid, Seg mid (cfg+44) ((row.set 4 (jobs : ℤ)).set 6 (count : ℤ)) →
      (∀ z, keep z → mid z = μ z) →
      Meets lim P pBatch (d+1) [cfg,record,dst] mid fuel post) :
    Meets lim P entry d [cfg,record,dst,jobs,count] μ (fuel+65) post := by
  have hInit := selectorLowConfigureBatchJobs_meets (d := d+1) row hConfig
    hCfg hSpace hJobs hCount hLen hRow
  apply Meets.of_body he
  unfold selectorLowConfiguredJobsBatchBody
  light_call hInit with ret mid hPost
  obtain ⟨_,hRow',hFrame⟩ := hPost
  exact Ends.callTo (hBatch mid hRow' (fun z hz => hFrame z (hKeep z hz).1 (hKeep z hz).2))
    (fun _ _ h => h) (by light_side) hDepth (by light_time)


/-- Route requests to occupied phases using the verified stable counting
sort. The callback receives the variable-length slice of request IDs. -/
def selectorLowSortPhaseRequestsBody (pSort pVisit : ℕ) : Stmt :=
  .call pSort [v 0,v 1,v 2,v 3,v 4,v 5] 7 ;;
  .call pVisit [v 4,v 5,v 2,v 6] 0

theorem selectorLowSortPhaseRequests_meets {lim : Limits} {P : Program}
    {d entry pRoute pSort pVisit pTile n source ids keys phases offsets cfg protect : ℕ}
    {μ : ℕ → ℤ} (keyOf work : ℕ → ℕ) (progress : ℕ → (ℕ → ℤ) → Prop)
    (he : P[entry]? = some (selectorLowSortPhaseRequestsBody pRoute pVisit))
    (hRoute : P[pRoute]? = some (selectorRequestBucketsBody pSort))
    (hSort : P[pSort]? = some countSortBody)
    (hVisit : P[pVisit]? = some (selectorVisitBucketsBody pTile))
    (hKeys : ∀ i < n, μ (keys+i) = (keyOf i : ℤ))
    (hKey : ∀ i < n, keyOf i < phases)
    (hSource : source+n ≤ lim.space) (hIDs : ids+n ≤ lim.space)
    (hKeyFit : keys+n ≤ lim.space) (hOffsets : offsets+(phases+1) ≤ lim.space)
    (hSI : Apart source n ids n) (hSK : Apart source n keys n)
    (hSO : Apart source n offsets (phases+1))
    (hIK : Apart ids n keys n) (hIO : Apart ids n offsets (phases+1))
    (hKO : Apart keys n offsets (phases+1))
    (hPS : protect ≤ source) (hPI : protect ≤ ids) (hPO : protect ≤ offsets)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hOne : 1 ≤ lim.word)
    (hDepth : d+1 < lim.depth)
    (hStart : ∀ mem, Kept μ mem protect → progress 0 mem)
    (hEmpty : ∀ i < phases, ∀ mem, progress i mem →
      cntEq keyOf i n = 0 → progress (i+1) mem)
    (hPhase : ∀ i < phases, ∀ mem, progress i mem → 0 < cntEq keyOf i n →
      (∀ j < cntEq keyOf i n, ∃! r, r < n ∧ keyOf r = i ∧
        sortPos keyOf n r = cntLt keyOf i n+j ∧
        mem (ids+(cntLt keyOf i n+j)) = (r : ℤ)) →
      Meets lim P pTile (d+2)
        [cfg,i,((ids+cntLt keyOf i n : ℕ) : ℤ),((cntEq keyOf i n : ℕ) : ℤ)]
        mem (work i) (fun _ out => progress (i+1) out ∧
          ∀ z, (ids ≤ z ∧ z < ids+n) ∨ (offsets ≤ z ∧ z < offsets+phases+1) →
            out z = mem z)) :
    Meets lim P entry d [n,source,ids,keys,phases,offsets,cfg] μ
      (13*n+countSortTime n phases+35+
        selectorVisitBucketsTime phases (fun i => cntLt keyOf i n) work+45)
      (fun _ out => progress phases out ∧
        (∀ i ≤ phases, out (offsets+i) = (cntLt keyOf i n : ℤ)) ∧
        ∀ i < n, out (ids+sortPos keyOf n i) = (i : ℤ)) := by
  have hSorted := selectorRequestBuckets_meets (d := d+1) hRoute hSort hKeys hKey
    hSource hIDs hKeyFit hOffsets hSI hSK hSO hIK hIO hKO hPS hPI hPO hSpace hOne (by omega)
  apply Meets.of_body he
  unfold selectorLowSortPhaseRequestsBody
  light_call hSorted with ret mid hSortedPost
  obtain ⟨hPlaced,hStarts,_,hKept⟩ := hSortedPost
  let inv (i : ℕ) (mem : ℕ → ℤ) := progress i mem ∧
    (∀ j ≤ phases, mem (offsets+j) = (cntLt keyOf j n : ℤ)) ∧
    ∀ j < n, mem (ids+sortPos keyOf n j) = (j : ℤ)
  have hRun := selectorVisitSortedBuckets_meets (d := d+1) keyOf work inv hVisit
    ⟨hStart mid hKept,hStarts,hPlaced⟩ hKey (fun _ _ _ h => h.2.1)
    (fun _ _ _ h => h.2.2) (by omega) hIDs hSpace (by omega)
    (fun i hi mem h hz => ⟨hEmpty i hi mem h.1 hz,h.2⟩) (by
      intro i hi mem h hNonempty hSlice
      refine (hPhase i hi mem h.1 hNonempty hSlice).mono le_rfl ?_
      intro _ out ⟨hOut,hFrame⟩
      refine ⟨hOut,fun j hj => (hFrame _ (Or.inr ⟨by omega,by omega⟩)).trans (h.2.1 j hj),?_⟩
      intro j hj
      have hPos := sortPos_lt (kf := keyOf) hj
      exact (hFrame _ (Or.inl ⟨by omega,by omega⟩)).trans (h.2.2 j hj))
  exact Ends.callTo hRun (fun _ _ h => h) (by light_side) (by omega) (by light_time)


/-- Include the sorting and empty-phase scan in the phase ledger. The
per-request charge is paid once and root startup only at occupied ranks. -/
theorem selectorLowSortPhaseRequestsTime_le (keyOf work startup : ℕ → ℕ)
    {n phases : ℕ} (perRequest : ℕ)
    (hkeys : ∀ i < n, keyOf i < phases)
    (hwork : ∀ i < phases, 0 < cntEq keyOf i n →
      work i ≤ startup i+perRequest*cntEq keyOf i n) :
    13*n+countSortTime n phases+35+
      selectorVisitBucketsTime phases (fun i => cntLt keyOf i n) work+45 ≤
      (∑ i ∈ Finset.range phases, if 0 < cntEq keyOf i n then startup i else 0)+
        (perRequest+81)*n+138*phases+142 := by
  have h := selectorVisitSortedBucketsTime_le keyOf work startup perRequest hkeys hwork
  unfold countSortTime
  rw [Nat.add_mul]
  omega


/-- Gather the 19-word coefficient job rows for the request IDs in one
phase bucket. Each row keeps its pointers to the shared source data. -/
def selectorLowGatherPhaseJobsBody (pCopy : ℕ) : Stmt :=
  .for 4 (v 1)
    (.call pCopy [v 2 +' k 19 *' M (v 0 +' v 4),v 3 +' k 19 *' v 4,k 19] 5) ;;
  .set 0 (k 0)

set_option maxHeartbeats 1000000 in
def selectorLowGatherPhaseJobsTime (count : ℕ) : ℕ :=
  count*(copyTime 19+65)+20

set_option maxHeartbeats 1000000 in
theorem selectorLowGatherPhaseJobs_meets {lim : Limits} {P : Program}
    {d entry pCopy ids count source total dst : ℕ} {μ : ℕ → ℤ}
    (request : ℕ → ℕ) (row : ℕ → List ℤ)
    (he : P[entry]? = some (selectorLowGatherPhaseJobsBody pCopy))
    (hCopy : P[pCopy]? = some copyBody)
    (hDepth : d < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hSmall : (19 : ℤ) ≤ lim.word)
    (hIds : ids+count ≤ lim.space) (hSource : source+19*total ≤ lim.space)
    (hDst : dst+19*count ≤ lim.space)
    (hIdsSep : Apart ids count dst (19*count))
    (hSourceSep : Apart source (19*total) dst (19*count))
    (hInput : ∀ j < count, request j < total ∧ μ (ids+j) = (request j : ℤ))
    (hRows : ∀ i < total, (row i).length = 19 ∧ Seg μ (source+19*i) (row i)) :
    Meets lim P entry d [ids,count,source,dst] μ (selectorLowGatherPhaseJobsTime count)
      (fun _ out => (∀ j < count, Seg out (dst+19*j) (row (request j))) ∧
        SameOutside μ out dst (19*count)) := by
  let inv (i : ℕ) (mem : ℕ → ℤ) :=
    (∀ j < i, Seg mem (dst+19*j) (row (request j))) ∧ SameOutside μ mem dst (19*count)
  have hCount : (count : ℤ) ≤ lim.word := by omega
  apply Meets.of_body he
  unfold selectorLowGatherPhaseJobsBody selectorLowGatherPhaseJobsTime
  refine Ends.next (count*(copyTime 19+65)+10)
    (Ends.forScratch [5] inv count (copyTime 19+55)
      ⟨fun _ hj => (Nat.not_lt_zero _ hj).elim,SameOutside.refl⟩ ?_ ?_ ?_
      (by simp) (by simp) hCount ?_) ?_
  · intro j loc mem hj hInv
    obtain ⟨hr,hId⟩ := hInput j hj
    obtain ⟨hLen,hRow⟩ := hRows _ hr
    have hIdNat : mem (ids+j) = (request j : ℤ) :=
      (hInv.2 _ (by unfold Outside; unfold Apart at hIdsSep; omega)).trans hId
    have hIdInt : mem ((ids : ℤ)+j).toNat = (request j : ℤ) := by
      rw [← Nat.cast_add,Int.toNat_natCast,hIdNat]
    have hRun := copy_meets (d := d+1) (μ := mem) (src := source+19*request j)
      (dst := dst+19*j) (n := 19) hCopy hSpace (by omega) (by omega)
      (by unfold Apart at *; omega)
    refine Ends.callTo hRun ?_ (by light_side [hIdNat,hIdInt,Nat.cast_add,Nat.cast_mul])
      hDepth (by light_time)
    intro _ out ⟨hWritten,hFrame⟩
    refine ⟨?_,fun z hz => (hFrame z (by unfold Outside at *; omega)).trans (hInv.2 z hz)⟩
    intro i hi
    by_cases h : i = j
    · subst i
      intro off hoff
      have ho : off < 19 := by omega
      change out (dst+19*j+off) = _
      rw [hWritten _ ho,hInv.2 _ (by unfold Outside; unfold Apart at hSourceSep; omega)]
      exact hRow off hoff
    · apply (hInv.1 i (by omega)).congr
      intro off hOff
      have hLenI := (hRows _ (hInput i (by omega)).1).1
      exact hFrame _ (by unfold Outside; omega)
  · intro loc mem h
    exact Ends.setTo 0 h (by light_side) (by light_time)
  · intros
    light_side
  · simp only [Expr.cost]
    have h := Nat.mul_le_mul_left count
      (show 1+(copyTime 19+55)+7 ≤ copyTime 19+65 by omega)
    omega
  · light_time


/-- Gather the sorted slice into the shared job arena, then hand the exact
span to the configured batch. -/
def selectorLowGatheredPhaseBatchBody (pGather pBatch : ℕ) : Stmt :=
  .call pGather [v 3,v 4,v 5,v 6] 7 ;;
  .call pBatch [v 0,v 1,v 2,v 6,v 4] 0

theorem selectorLowGatheredPhaseBatch_meets {lim : Limits} {P : Program}
    {d entry pGather pCopy pBatch ids count source total jobs cfg record dst batchFuel : ℕ} {μ : ℕ → ℤ}
    (request : ℕ → ℕ) (row : ℕ → List ℤ) (post : ℤ → (ℕ → ℤ) → Prop)
    (he : P[entry]? = some (selectorLowGatheredPhaseBatchBody pGather pBatch))
    (hGather : P[pGather]? = some (selectorLowGatherPhaseJobsBody pCopy))
    (hCopy : P[pCopy]? = some copyBody)
    (hDepth : d+1 < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hSmall : (19 : ℤ) ≤ lim.word)
    (hIds : ids+count ≤ lim.space) (hSource : source+19*total ≤ lim.space)
    (hDst : jobs+19*count ≤ lim.space)
    (hIdsSep : Apart ids count jobs (19*count))
    (hSourceSep : Apart source (19*total) jobs (19*count))
    (hInput : ∀ j < count, request j < total ∧ μ (ids+j) = (request j : ℤ))
    (hRows : ∀ i < total, (row i).length = 19 ∧ Seg μ (source+19*i) (row i))
    (hBatch : ∀ mid, (∀ j < count, Seg mid (jobs+19*j) (row (request j))) →
      SameOutside μ mid jobs (19*count) →
      Meets lim P pBatch (d+1) [cfg,record,dst,jobs,count] mid batchFuel post) :
    Meets lim P entry d [cfg,record,dst,ids,count,source,jobs] μ
      (selectorLowGatherPhaseJobsTime count+batchFuel+45) post := by
  have hRun := selectorLowGatherPhaseJobs_meets (d := d+1) request row hGather hCopy
    (by omega) hSpace hSmall hIds hSource hDst hIdsSep hSourceSep hInput hRows
  apply Meets.of_body he
  unfold selectorLowGatheredPhaseBatchBody
  light_call hRun with ret mid hPost
  exact Ends.callTo (hBatch mid hPost.1 hPost.2) (fun _ _ h => h)
    (by light_side) (by omega) (by light_time)


/-- Install the current nonempty bucket's slice. Its output occupies the
same positions in the sorted output array as the slice in the ID array. -/
def selectorLowBucketRankedPhaseBody (pRanked : ℕ) : Stmt :=
  .store (v 0 +' k 62) (v 2) ;;
  .store (v 0 +' k 63) (v 3) ;;
  .set 4 (v 2 -' M (v 0 +' k 64)) ;;
  .call pRanked [v 0,v 1,M (v 0 +' k 65) +' v 4] 0

theorem selectorLowBucketRankedPhase_meets {lim : Limits} {P : Program}
    {d entry pRanked cfg rank ids output start count total fuel : ℕ} {μ : ℕ → ℤ}
    (post : ℤ → (ℕ → ℤ) → Prop)
    (he : P[entry]? = some (selectorLowBucketRankedPhaseBody pRanked))
    (hDepth : d < lim.depth)
    (hCfg : cfg+66 ≤ lim.space) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hIDs : ids+total ≤ lim.space) (hOutput : output+total ≤ lim.space)
    (hSpan : start+count ≤ total)
    (hIDsBase : μ (cfg+64) = (ids : ℤ)) (hOutBase : μ (cfg+65) = (output : ℤ))
    (hRun : ∀ mid, mid (cfg+62) = ((ids+start : ℕ) : ℤ) → mid (cfg+63) = (count : ℤ) →
      (∀ z, z ≠ cfg+62 → z ≠ cfg+63 → mid z = μ z) →
      Meets lim P pRanked (d+1) [cfg,rank,((output+start : ℕ) : ℤ)] mid fuel post) :
    Meets lim P entry d [cfg,rank,((ids+start : ℕ) : ℤ),count] μ (fuel+80) post := by
  let mid := Function.update (Function.update μ (cfg+62) ((ids+start : ℕ) : ℤ)) (cfg+63) (count : ℤ)
  have hKeep (z : ℕ) (h1 : z ≠ cfg+62) (h2 : z ≠ cfg+63) : mid z = μ z := by
    simp only [mid,Function.update_of_ne h1,Function.update_of_ne h2]
  have hId : mid (cfg+62) = ((ids+start : ℕ) : ℤ) := by
    simp [mid,Function.update_of_ne (show cfg+62 ≠ cfg+63 by omega)]
  have hCount : mid (cfg+63) = (count : ℤ) := Function.update_self ..
  have hRead (j : ℕ) (hj : 64 ≤ j) : mid ((cfg : ℤ)+j).toNat = μ (cfg+j) := by
    rw [← Nat.cast_add,Int.toNat_natCast,hKeep _ (by omega) (by omega)]
  have hIdsZ : mid ((cfg : ℤ)+64).toNat = (ids : ℤ) := (hRead 64 le_rfl).trans hIDsBase
  have hOutZ : mid ((cfg : ℤ)+65).toNat = (output : ℤ) := (hRead 65 (by decide)).trans hOutBase
  have hIdsN : mid (cfg+64) = (ids : ℤ) := (hKeep _ (by omega) (by omega)).trans hIDsBase
  have hOutN : mid (cfg+65) = (output : ℤ) := (hKeep _ (by omega) (by omega)).trans hOutBase
  dsimp only [mid] at hIdsZ hOutZ hIdsN hOutN
  push_cast at hIdsZ hOutZ hIdsN hOutN
  apply Meets.of_body he
  unfold selectorLowBucketRankedPhaseBody
  light_store (cfg+62) ((ids+start : ℕ) : ℤ) using Nat.cast_add
  light_store (cfg+63) (count : ℤ) using Nat.cast_add
  light_set (start : ℤ) using mid,hIdsZ,hIdsN,Nat.cast_add
  exact Ends.callTo (hRun mid hId hCount hKeep) (fun _ _ h => h)
    (by light_side [mid,hOutZ,hOutN,Nat.cast_add]) hDepth (by light_time)

/-- Use the saved bucket slice to gather the canonical job rows, then
call the configured batch. The two arena addresses are shared inputs. -/
def selectorLowBucketGatheredBatchBody (pGathered : ℕ) : Stmt :=
  .call pGathered [v 0,v 1,v 2,M (v 0 +' k 62),M (v 0 +' k 63),
    M (v 0 +' k 66),M (v 0 +' k 67)] 0

theorem selectorLowBucketGatheredBatch_meets {lim : Limits} {P : Program}
    {d entry pGathered cfg record dst ids count source jobs fuel : ℕ} {μ : ℕ → ℤ}
    {post : ℤ → (ℕ → ℤ) → Prop}
    (he : P[entry]? = some (selectorLowBucketGatheredBatchBody pGathered))
    (hDepth : d < lim.depth) (hCfg : cfg+68 ≤ lim.space)
    (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hIds : μ (cfg+62) = (ids : ℤ)) (hCount : μ (cfg+63) = (count : ℤ))
    (hSource : μ (cfg+66) = (source : ℤ)) (hJobs : μ (cfg+67) = (jobs : ℤ))
    (hRun : Meets lim P pGathered (d+1) [cfg,record,dst,ids,count,source,jobs] μ fuel post) :
    Meets lim P entry d [cfg,record,dst] μ (fuel+55) post := by
  have hCast (j : ℕ) : μ ((cfg : ℤ)+j).toNat = μ (cfg+j) := by
    rw [← Nat.cast_add,Int.toNat_natCast]
  have hIdsZ : μ ((cfg : ℤ)+62).toNat = (ids : ℤ) := (hCast 62).trans hIds
  have hCountZ : μ ((cfg : ℤ)+63).toNat = (count : ℤ) := (hCast 63).trans hCount
  have hSourceZ : μ ((cfg : ℤ)+66).toNat = (source : ℤ) := (hCast 66).trans hSource
  have hJobsZ : μ ((cfg : ℤ)+67).toNat = (jobs : ℤ) := (hCast 67).trans hJobs
  apply Meets.of_body he
  unfold selectorLowBucketGatheredBatchBody
  exact Ends.callTo hRun (fun _ _ h => h)
    (by light_side [hIdsZ,hCountZ,hSourceZ,hJobsZ,hIds,hCount,hSource,hJobs]) hDepth (by light_time)


/-- Restore original request order using the retained stable-sort IDs. -/
def selectorLowRestoreRequestOrderBody : Stmt :=
  .for 4 (v 1) (.store (v 3 +' M (v 0 +' v 4)) (M (v 2 +' v 4))) ;;
  .set 0 (k 0)

theorem selectorLowRestoreRequestOrder_meets {lim : Limits} {P : Program}
    {d entry ids n source dst : ℕ} {μ : ℕ → ℤ}
    (keyOf : ℕ → ℕ) (value : ℕ → ℤ)
    (he : P[entry]? = some selectorLowRestoreRequestOrderBody)
    (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hIds : ids+n ≤ lim.space) (hSource : source+n ≤ lim.space) (hDst : dst+n ≤ lim.space)
    (hIdsSep : Apart ids n dst n) (hSourceSep : Apart source n dst n)
    (hPlaced : ∀ i < n, μ (ids+sortPos keyOf n i) = (i : ℤ))
    (hValue : ∀ i < n, μ (source+sortPos keyOf n i) = value i)
    (hWord : ∀ i < n, |value i| ≤ lim.word) :
    Meets lim P entry d [ids,n,source,dst] μ (45*n+20)
      (fun _ out => (∀ i < n, out (dst+i) = value i) ∧ SameOutside μ out dst n) := by
  let inv (j : ℕ) (mem : ℕ → ℤ) :=
    (∀ i < n, sortPos keyOf n i < j → mem (dst+i) = value i) ∧ SameOutside μ mem dst n
  have hn : (n : ℤ) ≤ lim.word := by omega
  apply Meets.of_body he
  unfold selectorLowRestoreRequestOrderBody
  refine Ends.next (45*n+10) (Ends.forScratch [] inv n 35
    ⟨fun _ _ h => (Nat.not_lt_zero _ h).elim,SameOutside.refl⟩ ?_ ?_ ?_
    (by simp) (by simp) hn ?_) ?_
  · intro j loc mem hj hInv
    obtain ⟨i,hi,hPos⟩ := exists_sortPos_eq keyOf hj
    have hAddr : mem (ids+j) = (i : ℤ) := by
      rw [hInv.2 _ (by unfold Apart at hIdsSep; unfold Outside; omega),← hPos]
      exact hPlaced i hi
    have hVal : mem (source+j) = value i := by
      rw [hInv.2 _ (by unfold Apart at hSourceSep; unfold Outside; omega),← hPos]
      exact hValue i hi
    have hAddrZ : mem ((ids : ℤ)+j).toNat = (i : ℤ) := by
      rw [← Nat.cast_add,Int.toNat_natCast,hAddr]
    have hValZ : mem ((source : ℤ)+j).toNat = value i := by
      rw [← Nat.cast_add,Int.toNat_natCast,hVal]
    have hFit := hWord i hi
    light_store (dst+i) (value i) using hAddr,hVal,hAddrZ,hValZ,Nat.cast_add,hFit
    refine ⟨?_,hInv.2.write (by unfold Outside; omega) _⟩
    intro q hq hqPos
    by_cases h : q = i
    · subst q
      exact Function.update_self ..
    · have hEarlier : sortPos keyOf n q < j := by
        by_contra! hle
        have heq : sortPos keyOf n q = sortPos keyOf n i := by omega
        exact h (eq_of_sortPos_eq (kf := keyOf) hq hi heq)
      change Function.update mem (dst+i) (value i) (dst+q) = _
      rw [Function.update_of_ne (by omega)]
      exact hInv.1 q hq hEarlier
  · intro loc mem h
    exact Ends.setTo 0 ⟨fun i hi => h.1 i hi (sortPos_lt (kf := keyOf) hi),h.2⟩
      (by light_side) (by light_time)
  · intros
    light_side
  · simp only [Expr.cost]
    omega
  · light_time


/-- Run occupied phases in sorted order and return the coefficients in
original request order. -/
def selectorLowSortPhaseRestoreBody (pGrouped pRestore : ℕ) : Stmt :=
  .call pGrouped [v 0,v 1,v 2,v 3,v 4,v 5,v 6] 9 ;;
  .call pRestore [v 2,v 0,v 7,v 8] 0

theorem selectorLowSortPhaseRestore_meets {lim : Limits} {P : Program}
    {d entry pGrouped pRestore pRoute pSort pVisit pTile n source ids keys phases offsets cfg protect sorted output : ℕ}
    {μ : ℕ → ℤ} (keyOf work : ℕ → ℕ) (value : ℕ → ℤ) (progress : ℕ → (ℕ → ℤ) → Prop)
    (he : P[entry]? = some (selectorLowSortPhaseRestoreBody pGrouped pRestore))
    (hGrouped : P[pGrouped]? = some (selectorLowSortPhaseRequestsBody pRoute pVisit))
    (hRestore : P[pRestore]? = some selectorLowRestoreRequestOrderBody)
    (hRoute : P[pRoute]? = some (selectorRequestBucketsBody pSort))
    (hSort : P[pSort]? = some countSortBody)
    (hVisit : P[pVisit]? = some (selectorVisitBucketsBody pTile))
    (hKeys : ∀ i < n, μ (keys+i) = (keyOf i : ℤ))
    (hKey : ∀ i < n, keyOf i < phases)
    (hSource : source+n ≤ lim.space) (hIDs : ids+n ≤ lim.space)
    (hKeyFit : keys+n ≤ lim.space) (hOffsets : offsets+(phases+1) ≤ lim.space)
    (hSI : Apart source n ids n) (hSK : Apart source n keys n)
    (hSO : Apart source n offsets (phases+1))
    (hIK : Apart ids n keys n) (hIO : Apart ids n offsets (phases+1))
    (hKO : Apart keys n offsets (phases+1))
    (hPS : protect ≤ source) (hPI : protect ≤ ids) (hPO : protect ≤ offsets)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hOne : 1 ≤ lim.word)
    (hDepth : d+2 < lim.depth)
    (hStart : ∀ mem, Kept μ mem protect → progress 0 mem)
    (hEmpty : ∀ i < phases, ∀ mem, progress i mem →
      cntEq keyOf i n = 0 → progress (i+1) mem)
    (hPhase : ∀ i < phases, ∀ mem, progress i mem → 0 < cntEq keyOf i n →
      (∀ j < cntEq keyOf i n, ∃! r, r < n ∧ keyOf r = i ∧
        sortPos keyOf n r = cntLt keyOf i n+j ∧
        mem (ids+(cntLt keyOf i n+j)) = (r : ℤ)) →
      Meets lim P pTile (d+3)
        [cfg,i,((ids+cntLt keyOf i n : ℕ) : ℤ),((cntEq keyOf i n : ℕ) : ℤ)]
        mem (work i) (fun _ out => progress (i+1) out ∧
          ∀ z, (ids ≤ z ∧ z < ids+n) ∨ (offsets ≤ z ∧ z < offsets+phases+1) →
            out z = mem z))

    (hSorted : sorted+n ≤ lim.space) (hOutput : output+n ≤ lim.space)
    (hIdsOutput : Apart ids n output n) (hSortedOutput : Apart sorted n output n)
    (hValues : ∀ mem, progress phases mem → ∀ i < n, mem (sorted+sortPos keyOf n i) = value i)
    (hWord : ∀ i < n, |value i| ≤ lim.word) :
    Meets lim P entry d [n,source,ids,keys,phases,offsets,cfg,sorted,output] μ
      (13*n+countSortTime n phases+35+
        selectorVisitBucketsTime phases (fun i => cntLt keyOf i n) work+45+(45*n+20)+45)
      (fun _ out => ∀ i < n, out (output+i) = value i) := by
  have hGroup := selectorLowSortPhaseRequests_meets (d := d+1) keyOf work progress hGrouped
    hRoute hSort hVisit hKeys hKey hSource hIDs hKeyFit hOffsets
    hSI hSK hSO hIK hIO hKO hPS hPI hPO hSpace hOne (by omega) hStart hEmpty hPhase
  apply Meets.of_body he
  unfold selectorLowSortPhaseRestoreBody
  light_call hGroup with ret mid hPost
  obtain ⟨hProgress,_,hPlaced⟩ := hPost
  have hRun := selectorLowRestoreRequestOrder_meets (d := d+1) keyOf value hRestore hSpace
    hIDs hSorted hOutput hIdsOutput hSortedOutput hPlaced (hValues mid hProgress) hWord
  exact Ends.callTo hRun (fun _ _ h => h.1) (by light_side) (by omega) (by light_time)


/-- Form a counting-sort key in the same mixed-radix order as the
ranked phase decoder. -/
def selectorLowCartesianPhaseKeyBody : Stmt :=
  .set 0 (v 0 *' v 8 +' v 1) ;;
  .set 0 (v 0 *' v 9 +' v 2) ;;
  .set 0 (v 0 *' v 10 +' v 3) ;;
  .set 0 (v 0 *' v 10 +' v 4) ;;
  .set 0 (v 0 *' v 11 +' v 5) ;;
  .set 0 (v 0 *' v 12 +' v 6) ;;
  .set 0 (v 0 *' v 12 +' v 7)

theorem selectorLowCartesianPhaseKey_meets {lim : Limits} {P : Program}
    {d entry blocks bands masks channels shifts : ℕ} {μ : ℕ → ℤ}
    (side : Fin 2) (block : Fin blocks) (band : Fin bands) (left right : Fin masks)
    (channel : Fin channels) (i j : Fin shifts)
    (he : P[entry]? = some selectorLowCartesianPhaseKeyBody)
    (hWord : ((2*(blocks*(bands*(masks*(masks*(channels*shifts^2))))) : ℕ) : ℤ) ≤ lim.word) :
    let copy := selectorLowCartesianPhaseCopyRank channels shifts (channel,i,j)
    let key := selectorLowCartesianPhaseRank blocks bands masks (channels*shifts^2)
      (side,block,band,left,right,copy)
    Meets lim P entry d [side.val,block.val,band.val,left.val,right.val,channel.val,i.val,j.val,
        blocks,bands,masks,channels,shifts] μ 80
      (fun ret out => ret = (key.val : ℤ) ∧ out = μ) := by
  intro copy key
  let r1 := side.val*blocks+block.val
  let r2 := r1*bands+band.val
  let r3 := r2*masks+left.val
  let r4 := r3*masks+right.val
  let r5 := r4*channels+channel.val
  let r6 := r5*shifts+i.val
  let r7 := r6*shifts+j.val
  have hRank : key.val = r7 := by
    simp [key,copy,selectorLowCartesianPhaseRank,selectorLowCartesianPhaseCopyRank,
      finProdFinEquiv,pow_two,r1,r2,r3,r4,r5,r6,r7] <;> ring
  have hFinal : (r7 : ℤ) ≤ lim.word := by
    rw [← hRank]
    exact (Int.ofNat_le.mpr key.isLt.le).trans hWord
  have hFit6 : (r6 : ℤ) ≤ lim.word := by
    have hPos : 1 ≤ shifts := Nat.succ_le_of_lt (Nat.zero_lt_of_lt j.isLt)
    have hLe : r6 ≤ r7 := by
      unfold r7
      exact (by simpa using Nat.mul_le_mul_left r6 hPos : r6 ≤ r6*shifts).trans
        (Nat.le_add_right _ _)
    exact (Int.ofNat_le.mpr hLe).trans hFinal
  have hFit5 : (r5 : ℤ) ≤ lim.word := by
    have hPos : 1 ≤ shifts := Nat.succ_le_of_lt (Nat.zero_lt_of_lt i.isLt)
    have hLe : r5 ≤ r6 := by
      unfold r6
      exact (by simpa using Nat.mul_le_mul_left r5 hPos : r5 ≤ r5*shifts).trans
        (Nat.le_add_right _ _)
    exact (Int.ofNat_le.mpr hLe).trans hFit6
  have hFit4 : (r4 : ℤ) ≤ lim.word := by
    have hPos : 1 ≤ channels := Nat.succ_le_of_lt (Nat.zero_lt_of_lt channel.isLt)
    have hLe : r4 ≤ r5 := by
      unfold r5
      exact (by simpa using Nat.mul_le_mul_left r4 hPos : r4 ≤ r4*channels).trans
        (Nat.le_add_right _ _)
    exact (Int.ofNat_le.mpr hLe).trans hFit5
  have hFit3 : (r3 : ℤ) ≤ lim.word := by
    have hPos : 1 ≤ masks := Nat.succ_le_of_lt (Nat.zero_lt_of_lt right.isLt)
    have hLe : r3 ≤ r4 := by
      unfold r4
      exact (by simpa using Nat.mul_le_mul_left r3 hPos : r3 ≤ r3*masks).trans
        (Nat.le_add_right _ _)
    exact (Int.ofNat_le.mpr hLe).trans hFit4
  have hFit2 : (r2 : ℤ) ≤ lim.word := by
    have hPos : 1 ≤ masks := Nat.succ_le_of_lt (Nat.zero_lt_of_lt left.isLt)
    have hLe : r2 ≤ r3 := by
      unfold r3
      exact (by simpa using Nat.mul_le_mul_left r2 hPos : r2 ≤ r2*masks).trans
        (Nat.le_add_right _ _)
    exact (Int.ofNat_le.mpr hLe).trans hFit3
  have hFit1 : (r1 : ℤ) ≤ lim.word := by
    have hPos : 1 ≤ bands := Nat.succ_le_of_lt (Nat.zero_lt_of_lt band.isLt)
    have hLe : r1 ≤ r2 := by
      unfold r2
      exact (by simpa using Nat.mul_le_mul_left r1 hPos : r1 ≤ r1*bands).trans
        (Nat.le_add_right _ _)
    exact (Int.ofNat_le.mpr hLe).trans hFit2
  apply Meets.of_body he
  unfold selectorLowCartesianPhaseKeyBody
  have hStep1 : (r1 : ℤ) = (side.val : ℤ)*blocks+block.val := by simp [r1,Nat.cast_add,Nat.cast_mul]
  have hProd1 : (side.val : ℤ)*blocks ≤ lim.word := by
    have := hFit1
    have : 0 ≤ (block.val : ℤ) := by positivity
    omega
  light_set (r1 : ℤ) using hStep1,hProd1
  have hStep2 : (r2 : ℤ) = (r1 : ℤ)*bands+band.val := by simp [r2,Nat.cast_add,Nat.cast_mul]
  have hProd2 : (r1 : ℤ)*bands ≤ lim.word := by
    have := hFit2
    have : 0 ≤ (band.val : ℤ) := by positivity
    omega
  light_set (r2 : ℤ) using hStep2,hProd2
  have hStep3 : (r3 : ℤ) = (r2 : ℤ)*masks+left.val := by simp [r3,Nat.cast_add,Nat.cast_mul]
  have hProd3 : (r2 : ℤ)*masks ≤ lim.word := by
    have := hFit3
    have : 0 ≤ (left.val : ℤ) := by positivity
    omega
  light_set (r3 : ℤ) using hStep3,hProd3
  have hStep4 : (r4 : ℤ) = (r3 : ℤ)*masks+right.val := by simp [r4,Nat.cast_add,Nat.cast_mul]
  have hProd4 : (r3 : ℤ)*masks ≤ lim.word := by
    have := hFit4
    have : 0 ≤ (right.val : ℤ) := by positivity
    omega
  light_set (r4 : ℤ) using hStep4,hProd4
  have hStep5 : (r5 : ℤ) = (r4 : ℤ)*channels+channel.val := by simp [r5,Nat.cast_add,Nat.cast_mul]
  have hProd5 : (r4 : ℤ)*channels ≤ lim.word := by
    have := hFit5
    have : 0 ≤ (channel.val : ℤ) := by positivity
    omega
  light_set (r5 : ℤ) using hStep5,hProd5
  have hStep6 : (r6 : ℤ) = (r5 : ℤ)*shifts+i.val := by simp [r6,Nat.cast_add,Nat.cast_mul]
  have hProd6 : (r5 : ℤ)*shifts ≤ lim.word := by
    have := hFit6
    have : 0 ≤ (i.val : ℤ) := by positivity
    omega
  light_set (r6 : ℤ) using hStep6,hProd6
  have hStep7 : (r7 : ℤ) = (r6 : ℤ)*shifts+j.val := by simp [r7,Nat.cast_add,Nat.cast_mul]
  have hProd7 : (r6 : ℤ)*shifts ≤ lim.word := by
    have := hFinal
    have : 0 ≤ (j.val : ℤ) := by positivity
    omega
  exact Ends.setTo (r7 : ℤ) ⟨by simp [frame_setLocal,hRank],rfl⟩
    (by light_side [hStep7,hProd7]) (by light_time)


private def selectorLowPhaseKeyRowExpr (j : ℕ) : Expr := M (v 10 +' k j)

/-- Generate one counting-sort key for each authenticated request row.
The five radices are shared by all rows. -/
def selectorLowCartesianPhaseKeysBody (pKey : ℕ) : Stmt :=
  .for 8 (v 0)
    (.set 10 (v 1 +' k 8 *' v 8) ;;
     .call pKey (((List.range 8).map selectorLowPhaseKeyRowExpr) ++ ([3,4,5,6,7].map v)) 9 ;;
     .store (v 2 +' v 8) (v 9)) ;;
  .set 0 (k 0)


def selectorLowCartesianPhaseKeyOf {blocks bands masks channels shifts : ℕ}
    (p : Fin 2 × Fin blocks × Fin bands × Fin masks × Fin masks × Fin channels × Fin shifts × Fin shifts) : ℕ :=
  let c := selectorLowCartesianPhaseCopyRank channels shifts p.2.2.2.2.2
  (selectorLowCartesianPhaseRank blocks bands masks (channels*shifts^2)
    (p.1,p.2.1,p.2.2.1,p.2.2.2.1,p.2.2.2.2.1,c)).val

theorem selectorLowCartesianPhaseKeyOf_lt {blocks bands masks channels shifts : ℕ}
    (p : Fin 2 × Fin blocks × Fin bands × Fin masks × Fin masks × Fin channels × Fin shifts × Fin shifts) :
    selectorLowCartesianPhaseKeyOf p < 2*(blocks*(bands*(masks*(masks*(channels*shifts^2))))) :=
  (selectorLowCartesianPhaseRank blocks bands masks (channels*shifts^2)
    (p.1,p.2.1,p.2.2.1,p.2.2.2.1,p.2.2.2.2.1,
      selectorLowCartesianPhaseCopyRank channels shifts p.2.2.2.2.2)).isLt

theorem selectorLowCartesianPhaseKeys_meets {lim : Limits} {P : Program}
    {d entry pKey count records keys blocks bands masks channels shifts : ℕ} {μ : ℕ → ℤ}
    (phaseOf : ℕ → Fin 2 × Fin blocks × Fin bands × Fin masks × Fin masks ×
      Fin channels × Fin shifts × Fin shifts)
    (he : P[entry]? = some (selectorLowCartesianPhaseKeysBody pKey))
    (hKey : P[pKey]? = some selectorLowCartesianPhaseKeyBody)
    (hDepth : d < lim.depth)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hSmall : (8 : ℤ) ≤ lim.word)
    (hRecord : records+8*count ≤ lim.space) (hKeys : keys+count ≤ lim.space)
    (hApart : Apart records (8*count) keys count)
    (hWord : ((2*(blocks*(bands*(masks*(masks*(channels*shifts^2))))) : ℕ) : ℤ) ≤ lim.word)
    (hRows : ∀ j < count, let p := phaseOf j
      Seg μ (records+8*j) [p.1.val,p.2.1.val,p.2.2.1.val,p.2.2.2.1.val,p.2.2.2.2.1.val,
        p.2.2.2.2.2.1.val,p.2.2.2.2.2.2.1.val,p.2.2.2.2.2.2.2.val]) :
    let keyOf := selectorLowCartesianPhaseKeyOf ∘ phaseOf
    Meets lim P entry d [count,records,keys,blocks,bands,masks,channels,shifts] μ (205*count+20)
      (fun _ out =>
        (∀ j < count, out (keys+j) = (keyOf j : ℤ)) ∧ SameOutside μ out keys count) := by
  intro keyOf
  let inv (j : ℕ) (mem : ℕ → ℤ) :=
    (∀ i < j, mem (keys+i) = (keyOf i : ℤ)) ∧ SameOutside μ mem keys count
  have hCount : (count : ℤ) ≤ lim.word := by omega
  apply Meets.of_body he
  unfold selectorLowCartesianPhaseKeysBody
  refine Ends.next (205*count+10) (Ends.forScratch [9,10] inv count 195
    ⟨fun _ hi => (Nat.not_lt_zero _ hi).elim,SameOutside.refl⟩ ?_ ?_ ?_
    (by simp) (by simp) hCount ?_) ?_
  · intro j loc mem hj hInv
    let p := phaseOf j
    let row : List ℤ := [p.1.val,p.2.1.val,p.2.2.1.val,p.2.2.2.1.val,p.2.2.2.2.1.val,
      p.2.2.2.2.2.1.val,p.2.2.2.2.2.2.1.val,p.2.2.2.2.2.2.2.val]
    let addr := records+8*j
    have hAddr : (addr : ℤ) = (records : ℤ)+8*j := by simp [addr,Nat.cast_add,Nat.cast_mul]
    have hRow : Seg mem addr row := by
      apply (hRows j hj).congr
      intro i hi
      have hi' : i < 8 := hi
      exact hInv.2 _ (by unfold Outside; unfold Apart at hApart; omega)
    have hKeyWord : (keyOf j : ℤ) ≤ lim.word := by
      apply le_trans _ hWord
      exact Int.ofNat_le.mpr ((selectorLowCartesianPhaseRank blocks bands masks
        (channels*shifts^2) (p.1,p.2.1,p.2.2.1,p.2.2.2.1,p.2.2.2.2.1,
          selectorLowCartesianPhaseCopyRank channels shifts p.2.2.2.2.2)).isLt.le)
    have hRun := selectorLowCartesianPhaseKey_meets (μ := mem) (d := d+1)
      p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2.1
      p.2.2.2.2.2.2.2 hKey hWord
    change Meets lim P pKey (d+1) (row++([blocks,bands,masks,channels,shifts] : List ℤ))
      mem 80 (fun ret out => ret = (keyOf j : ℤ) ∧ out = mem) at hRun
    have hCost : ((List.range 8).map (Expr.cost ∘ selectorLowPhaseKeyRowExpr)).sum ≤ 64 := by
      decide +kernel
    have hRadixCost : ([3,4,5,6,7].map (Expr.cost ∘ v)).sum = 5 := by decide +kernel
    have hAddrCost : (v 1 +' k 8 *' v 8).cost ≤ 10 := by decide
    light_set (addr : ℤ) using hAddr
    refine Ends.callToThen hRun ?_ ?_ hDepth ?_
    · intro ret out ⟨hRet,hMem⟩
      subst out
      light_store (keys+j) (keyOf j : ℤ) using hRet,Nat.cast_add
      refine ⟨?_,hInv.2.write (by unfold Outside; omega) _⟩
      intro i hi
      by_cases hij : i = j
      · subst i
        exact Function.update_self ..
      · change Function.update mem (keys+j) (keyOf j : ℤ) (keys+i) = _
        rw [Function.update_of_ne (by omega)]
        exact hInv.1 i (by omega)
    · constructor
      · intro e he
        rw [List.mem_append] at he
        rcases he with he | he
        · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp he
          have hi' := List.mem_range.mp hi
          simp [selectorLowPhaseKeyRowExpr,Expr.Safe,Limits.Addr,abs_le,addr]
          omega
        · obtain ⟨i,_,rfl⟩ := List.mem_map.mp he
          trivial
      · simp only [List.map_append,List.map_map]
        have hRead : (List.range 8).map (fun i =>
            (selectorLowPhaseKeyRowExpr i).val
              ⟨frame (setLocal (setLocal (refreshLocals
                [count,records,keys,blocks,bands,masks,channels,shifts] loc [9,10]) 8 j) 10 addr),mem⟩) =
            row := by
          apply List.ext_getElem
          · rfl
          · intro i _ hi
            rw [List.getElem_map,List.getElem_range]
            change mem ((addr : ℤ)+i).toNat = row[i]
            rw [← Nat.cast_add,Int.toNat_natCast]
            exact hRow i hi
        exact congrArg₂ List.append hRead rfl
    · simp only [List.map_append,List.sum_append,List.map_map,hRadixCost]
      omega
  · intro loc mem hi
    exact Ends.setTo 0 hi (by light_side) (by light_time)
  · intros
    light_side
  · simp only [Expr.cost]
    have h := Nat.mul_le_mul_left count (show 1+195+7 ≤ 205 by decide)
    omega
  · light_time


/-- Produce the routing keys once, then group, execute, and restore the
coefficient outputs to request order. -/
def selectorLowEncodeSortPhaseBody (pKeys pSorted : ℕ) : Stmt :=
  .call pKeys [v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7] 15 ;;
  .call pSorted [v 0,v 8,v 9,v 2,v 10,v 11,v 12,v 13,v 14] 0

theorem selectorLowEncodeSortPhase_meets {lim : Limits} {P : Program}
    {d entry pKeys pKey pSorted pGrouped pRestore pRoute pSort pVisit pTile n source ids keys phases offsets cfg protect sorted output records blocks bands masks channels shifts : ℕ}
    {μ : ℕ → ℤ} (phaseOf : ℕ → Fin 2 × Fin blocks × Fin bands × Fin masks × Fin masks ×
      Fin channels × Fin shifts × Fin shifts)
    (work : ℕ → ℕ) (value : ℕ → ℤ) (progress : ℕ → (ℕ → ℤ) → Prop)
    (he : P[entry]? = some (selectorLowEncodeSortPhaseBody pKeys pSorted))
    (hKeysCode : P[pKeys]? = some (selectorLowCartesianPhaseKeysBody pKey))
    (hKeyCode : P[pKey]? = some selectorLowCartesianPhaseKeyBody)
    (hSortedCode : P[pSorted]? = some (selectorLowSortPhaseRestoreBody pGrouped pRestore))
    (hGrouped : P[pGrouped]? = some (selectorLowSortPhaseRequestsBody pRoute pVisit))
    (hRestore : P[pRestore]? = some selectorLowRestoreRequestOrderBody)
    (hRoute : P[pRoute]? = some (selectorRequestBucketsBody pSort))
    (hSort : P[pSort]? = some countSortBody)
    (hVisit : P[pVisit]? = some (selectorVisitBucketsBody pTile))
    (hPhases : phases = 2*(blocks*(bands*(masks*(masks*(channels*shifts^2))))))
    (hPhasesWord : (phases : ℤ) ≤ lim.word)
    (hRecordsFit : records+8*n ≤ lim.space) (hRecordsSep : Apart records (8*n) keys n)
    (hProtectKeys : protect ≤ keys) (hSmall : (8 : ℤ) ≤ lim.word)
    (hRows : ∀ j < n, let p := phaseOf j
      Seg μ (records+8*j) [p.1.val,p.2.1.val,p.2.2.1.val,p.2.2.2.1.val,p.2.2.2.2.1.val,
        p.2.2.2.2.2.1.val,p.2.2.2.2.2.2.1.val,p.2.2.2.2.2.2.2.val])
    (hSource : source+n ≤ lim.space) (hIDs : ids+n ≤ lim.space)
    (hKeyFit : keys+n ≤ lim.space) (hOffsets : offsets+(phases+1) ≤ lim.space)
    (hSI : Apart source n ids n) (hSK : Apart source n keys n)
    (hSO : Apart source n offsets (phases+1))
    (hIK : Apart ids n keys n) (hIO : Apart ids n offsets (phases+1))
    (hKO : Apart keys n offsets (phases+1))
    (hPS : protect ≤ source) (hPI : protect ≤ ids) (hPO : protect ≤ offsets)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hOne : 1 ≤ lim.word)
    (hDepth : d+3 < lim.depth)
    (hStart : ∀ mem, Kept μ mem protect → progress 0 mem)
    :
    let keyOf := selectorLowCartesianPhaseKeyOf ∘ phaseOf
    ∀ (hEmpty : ∀ i < phases, ∀ mem, progress i mem →
      cntEq keyOf i n = 0 → progress (i+1) mem)
    (hPhase : ∀ i < phases, ∀ mem, progress i mem → 0 < cntEq keyOf i n →
      (∀ j < cntEq keyOf i n, ∃! r, r < n ∧ keyOf r = i ∧
        sortPos keyOf n r = cntLt keyOf i n+j ∧
        mem (ids+(cntLt keyOf i n+j)) = (r : ℤ)) →
      Meets lim P pTile (d+4)
        [cfg,i,((ids+cntLt keyOf i n : ℕ) : ℤ),((cntEq keyOf i n : ℕ) : ℤ)]
        mem (work i) (fun _ out => progress (i+1) out ∧
          ∀ z, (ids ≤ z ∧ z < ids+n) ∨ (offsets ≤ z ∧ z < offsets+phases+1) →
            out z = mem z))

    (hSorted : sorted+n ≤ lim.space) (hOutput : output+n ≤ lim.space)
    (hIdsOutput : Apart ids n output n) (hSortedOutput : Apart sorted n output n)
    (hValues : ∀ mem, progress phases mem → ∀ i < n, mem (sorted+sortPos keyOf n i) = value i)
    (hWord : ∀ i < n, |value i| ≤ lim.word),
    Meets lim P entry d [n,records,keys,blocks,bands,masks,channels,shifts,
        source,ids,phases,offsets,cfg,sorted,output] μ
      (205*n+20+(13*n+countSortTime n phases+35+
        selectorVisitBucketsTime phases (fun i => cntLt keyOf i n) work+45+(45*n+20)+45)+50)
      (fun _ out => ∀ i < n, out (output+i) = value i) := by
  intro keyOf hEmpty hPhase hSorted hOutput hIdsOutput hSortedOutput hValues hWord
  have hPhaseWord : ((2*(blocks*(bands*(masks*(masks*(channels*shifts^2))))) : ℕ) : ℤ)
      ≤ lim.word := by rwa [← hPhases]
  have hEncode := selectorLowCartesianPhaseKeys_meets (d := d+1) phaseOf hKeysCode hKeyCode
    (by omega) hSpace hSmall hRecordsFit hKeyFit hRecordsSep hPhaseWord hRows
  apply Meets.of_body he
  unfold selectorLowEncodeSortPhaseBody
  light_call hEncode with ret mid hPost
  obtain ⟨hKeys,hFrame⟩ := hPost
  have hRank (i : ℕ) (_ : i < n) : keyOf i < phases := hPhases ▸
    selectorLowCartesianPhaseKeyOf_lt (phaseOf i)
  have hInit : ∀ out, Kept mid out protect → progress 0 out := by
    intro out hOut
    apply hStart
    intro z hz
    exact (hOut z hz).trans (hFrame z (Or.inl (by omega)))
  have hRun := selectorLowSortPhaseRestore_meets (d := d+1) keyOf work value progress hSortedCode
    hGrouped hRestore hRoute hSort hVisit hKeys hRank hSource hIDs hKeyFit hOffsets
    hSI hSK hSO hIK hIO hKO hPS hPI hPO hSpace hOne (by omega) hInit hEmpty hPhase
    hSorted hOutput hIdsOutput hSortedOutput hValues hWord
  exact Ends.callTo hRun (fun _ _ h => h) (by light_side) (by omega) (by light_time)


/-- Route one low request after native rank decoding. The two loaded
ordinal tables determine the translation fields of its phase row. -/
def selectorLowNativePhaseRowBody : Stmt :=
  .set 10 (M (v 1 +' k 1)) ;;
  .set 11 (M (v 2 +' k 1)) ;;
  .set 12 (M (v 15)) ;;
  .set 13 (M (v 3 +' v 10 *' v 5 +' v 8)) ;;
  .set 14 (M (v 4 +' v 11 *' v 5 +' v 9)) ;;
  .store (v 0) (v 16) ;;
  .store (v 0 +' k 1) (v 6) ;;
  .store (v 0 +' k 2) (v 12) ;;
  .store (v 0 +' k 3) (v 10) ;;
  .store (v 0 +' k 4) (v 11) ;;
  .store (v 0 +' k 5) (v 7) ;;
  .store (v 0 +' k 6) (v 13) ;;
  .store (v 0 +' k 7) (v 14) ;;
  .set 0 (k 0)

theorem selectorLowNativePhaseRow_meets {lim : Limits} {P : Program}
    {d entry dst routeL routeR baseL baseR M k rankL rankR block channel : ℕ} {μ : ℕ → ℤ}
    (good : Finset (WalshBandBlock M k)) (hw : 0 < selectorPhysicalBandWidth good)
    (right : Bool) (shifts : List (Fin M → ZMod 2))
    (acceptL acceptR : ↥good → (Fin M → Bool) → (Fin M → ZMod 2) → Bool)
    (wordL wordR : Fin M → Bool)
    (he : P[entry]? = some selectorLowNativePhaseRowBody)
    (hDst : dst+8 ≤ lim.space) (hRouteL : routeL+4 ≤ lim.space) (hRouteR : routeR+4 ≤ lim.space)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hSmall : 7 ≤ lim.word)
    (hFitL : baseL+good.card*2^M ≤ lim.space) (hFitR : baseR+good.card*2^M ≤ lim.space)
    (hLength : (shifts.length : ℤ) ≤ lim.word) (hBlock : (block : ℤ) ≤ lim.word)
    (hChannel : (channel : ℤ) ≤ lim.word) (hRankL : (rankL : ℤ) ≤ lim.word)
    (hRankR : (rankR : ℤ) ≤ lim.word)
    (hLoadedL : WalshPhysicalAxisOrdinalCatalogLoaded μ baseL good shifts acceptL)
    (hLoadedR : WalshPhysicalAxisOrdinalCatalogLoaded μ baseR good shifts acceptR)
    (hRouteWordsL : Seg μ routeL (selectorLowNativeRouteWords good hw rankL))
    (hRouteWordsR : Seg μ routeR (selectorLowNativeRouteWords good hw rankR)) :
    let QL := (selectorLowNativeRouteSuffix good hw rankL).1
    let QR := (selectorLowNativeRouteSuffix good hw rankR).1
    let l := (selectorPhysicalGoodRank good QL).val
    let r := (selectorPhysicalGoodRank good QR).val
    let band := (if right then rankR else rankL)/selectorPhysicalBandWidth good
    let i := walshTranslationOrdinal shifts (acceptL QL) wordL
    let j := walshTranslationOrdinal shifts (acceptR QR) wordR
    i < shifts.length → j < shifts.length →
    Meets lim P entry d
      [dst,routeL,routeR,baseL,baseR,((2^M : ℕ) : ℤ),block,channel,
        (walshWordIndex M wordL).val,(walshWordIndex M wordR).val,0,0,0,0,0,
        (if right then routeR else routeL : ℕ),walshLocatorBitWord right] μ 155
      (fun _ out =>
        Seg out dst [walshLocatorBitWord right,block,band,l,r,channel,i,j] ∧
        SameOutside μ out dst 8) := by
  intro QL QR l r band i j hi hj
  let width := (2 : ℕ)^M
  let wL := (walshWordIndex M wordL).val
  let wR := (walshWordIndex M wordR).val
  have hl : l < good.card := (selectorPhysicalGoodRank good QL).isLt
  have hr : r < good.card := (selectorPhysicalGoodRank good QR).isLt
  have hwL : wL < width := (walshWordIndex M wordL).isLt
  have hwR : wR < width := (walshWordIndex M wordR).isLt
  have hIndexL : l*width+wL < good.card*width := by
    have h := Nat.mul_le_mul_right width (Nat.succ_le_of_lt hl)
    rw [Nat.succ_mul] at h
    omega
  have hIndexR : r*width+wR < good.card*width := by
    have h := Nat.mul_le_mul_right width (Nat.succ_le_of_lt hr)
    rw [Nat.succ_mul] at h
    omega
  have hWordL : (baseL : ℤ)+(l : ℤ)*width+wL < lim.space := by
    exact_mod_cast (show baseL+l*width+wL < lim.space by
      change baseL+good.card*width ≤ lim.space at hFitL
      omega)
  have hWordR : (baseR : ℤ)+(r : ℤ)*width+wR < lim.space := by
    exact_mod_cast (show baseR+r*width+wR < lim.space by
      change baseR+good.card*width ≤ lim.space at hFitR
      omega)
  have hL : μ (routeL+1) = (l : ℤ) := hRouteWordsL 1 (by change 1 < 4; decide)
  have hR : μ (routeR+1) = (r : ℤ) := hRouteWordsR 1 (by change 1 < 4; decide)
  have hLZ : μ ((routeL : ℤ)+1).toNat = (l : ℤ) := by
    rwa [show ((routeL : ℤ)+1).toNat = routeL+1 by omega]
  have hRZ : μ ((routeR : ℤ)+1).toNat = (r : ℤ) := by
    rwa [show ((routeR : ℤ)+1).toNat = routeR+1 by omega]
  have hBand : μ (if right then routeR else routeL) = (band : ℤ) := by
    cases right
    · have h := hRouteWordsL 0 (by change 0 < 4; decide)
      simpa [selectorLowNativeRouteWords,band] using h
    · have h := hRouteWordsR 0 (by change 0 < 4; decide)
      simpa [selectorLowNativeRouteWords,band] using h
  have hBandWord : (band : ℤ) ≤ lim.word := by
    have hb : (band : ℤ) ≤ (if right then (rankR : ℤ) else rankL) := by
      cases right <;> exact_mod_cast Nat.div_le_self _ _
    cases right <;> omega
  have hOrdL : μ ((baseL : ℤ)+(l : ℤ)*width+wL).toNat = (i : ℤ) := by
    rw [← Nat.cast_mul,← Nat.cast_add,← Nat.cast_add,Int.toNat_natCast]
    exact hLoadedL QL wordL
  have hOrdR : μ ((baseR : ℤ)+(r : ℤ)*width+wR).toNat = (j : ℤ) := by
    rw [← Nat.cast_mul,← Nat.cast_add,← Nat.cast_add,Int.toNat_natCast]
    exact hLoadedR QR wordR
  have hiWord : (i : ℤ) ≤ lim.word := by omega
  have hjWord : (j : ℤ) ≤ lim.word := by omega
  have hBound : good.card ≤ good.card*width := by
    have hp : 1 ≤ width := Nat.succ_le_of_lt (by dsimp [width]; positivity)
    simpa using Nat.mul_le_mul_left good.card hp
  change baseL+good.card*width ≤ lim.space at hFitL
  have hLeftWord : (l : ℤ) ≤ lim.word := by omega
  have hRightWord : (r : ℤ) ≤ lim.word := by omega
  have hBandZ : μ (if right then (routeR : ℤ) else routeL).toNat = (band : ℤ) := by
    cases right <;> simpa using hBand
  have hChooseZ : (if right then (routeR : ℤ) else routeL) < lim.space := by
    cases right <;> simp <;> omega
  have hSide : |walshLocatorBitWord right| ≤ lim.word := by
    cases right <;> simp [walshLocatorBitWord] <;> omega
  have hChosen : (if right then routeR else routeL : ℕ) < lim.space := by
    cases right <;> simp <;> omega
  have hMulL : 0 ≤ (l : ℤ)*(2 : ℤ)^M := by positivity
  have hMulR : 0 ≤ (r : ℤ)*(2 : ℤ)^M := by positivity
  dsimp only [width,wL,wR] at hOrdL hOrdR hWordL hWordR
  push_cast at hOrdL hOrdR hWordL hWordR
  apply Meets.of_body he
  unfold selectorLowNativePhaseRowBody
  light_set (l : ℤ) using hL,hLZ
  light_set (r : ℤ) using hR,hRZ
  light_set (band : ℤ) using hBand,hBandZ,hChooseZ
  light_set (i : ℤ) using hOrdL,hWordL,width,wL
  light_set (j : ℤ) using hOrdR,hWordR,width,wR
  light_store dst (walshLocatorBitWord right) using walshLocatorBitWord
  light_store (dst+1) (block : ℤ) using Nat.cast_add
  light_store (dst+2) (band : ℤ) using Nat.cast_add
  light_store (dst+3) (l : ℤ) using Nat.cast_add
  light_store (dst+4) (r : ℤ) using Nat.cast_add
  light_store (dst+5) (channel : ℤ) using Nat.cast_add
  light_store (dst+6) (i : ℤ) using Nat.cast_add
  light_store (dst+7) (j : ℤ) using Nat.cast_add
  light_set 0
  refine ⟨?_,?_⟩
  · intro off hoff
    have ho : off < 8 := hoff
    interval_cases off <;> simp [Function.update_of_ne]
  · intro z hz
    unfold Outside at hz
    have h0 : z ≠ dst := by omega
    have hn (off : ℕ) (ho : off < 8) : z ≠ dst+off := by omega
    simp only [Function.update_of_ne h0,Function.update_of_ne (hn 1 (by decide)),
      Function.update_of_ne (hn 2 (by decide)),Function.update_of_ne (hn 3 (by decide)),
      Function.update_of_ne (hn 4 (by decide)),Function.update_of_ne (hn 5 (by decide)),
      Function.update_of_ne (hn 6 (by decide)),Function.update_of_ne (hn 7 (by decide))]


/-- Decode both endpoint ranks before emitting the corresponding low
phase row. The translation tables are shared across all requests. -/
def selectorLowNativeRouteRowBody (pPair pRow : ℕ) : Stmt :=
  .call pPair [v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8] 19 ;;
  .call pRow [v 9,v 7,v 8,v 10,v 11,v 12,v 13,v 14,v 15,v 16,
    k 0,k 0,k 0,k 0,k 0,v 17,v 18] 0

theorem selectorLowNativeRouteRow_meets {lim : Limits} {P : Program}
    {d entry pPair pRow pRoute pDivmod pMod pQuot M k rankL rankR V fr powers bits
      routeL routeR dst baseL baseR block channel : ℕ} {μ : ℕ → ℤ}
    (good : Finset (WalshBandBlock M k)) (hw : 0 < selectorPhysicalBandWidth good)
    (right : Bool) (shifts : List (Fin M → ZMod 2))
    (acceptL acceptR : ↥good → (Fin M → Bool) → (Fin M → ZMod 2) → Bool)
    (wordL wordR : Fin M → Bool)
    (he : P[entry]? = some (selectorLowNativeRouteRowBody pPair pRow))
    (hPair : P[pPair]? = some (selectorLowNativeRoutePairBody pRoute))
    (hRow : P[pRow]? = some selectorLowNativePhaseRowBody)
    (hRoute : P[pRoute]? = some (selectorBandRouteBody pDivmod))
    (hDiv : P[pDivmod]? = some (selectorNatDivmodBody pMod pQuot))
    (hMod : P[pMod]? = some emodBody) (hQuot : P[pQuot]? = some exactQuotientBody)
    (hDepth : d+3 < lim.depth)
    (hWidth : Emod.Pre lim (selectorPhysicalBandWidth good) V fr)
    (hLabels : Emod.Pre lim (2^k) V fr)
    (hRankL : rankL ≤ V) (hRankR : rankR ≤ V)
    (hBitsL : rankL < 2^bits) (hBitsR : rankR < 2^bits)
    (hMaxW : (selectorPhysicalBandWidth good : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hMaxL : (2 : ℤ)^k*(2 : ℤ)^bits ≤ lim.word)
    (hPow : Seg μ powers (powList 2 bits)) (hPowFit : powers+bits ≤ fr)
    (hRouteL : routeL+4 ≤ fr) (hRouteR : routeR+4 ≤ fr)
    (hPowL : Apart powers bits routeL 4) (hPowR : Apart powers bits routeR 4)
    (hRouteSep : Apart routeL 4 routeR 4)
    (hDst : dst+8 ≤ fr)
    (hFitL : baseL+good.card*2^M ≤ fr) (hFitR : baseR+good.card*2^M ≤ fr)
    (hKeepTables : ∀ base ∈ ([baseL,baseR] : List ℕ),
      Apart base (good.card*2^M) routeL 4 ∧ Apart base (good.card*2^M) routeR 4)
    (hLength : (shifts.length : ℤ) ≤ lim.word) (hBlock : (block : ℤ) ≤ lim.word)
    (hChannel : (channel : ℤ) ≤ lim.word)
    (hLoadedL : WalshPhysicalAxisOrdinalCatalogLoaded μ baseL good shifts acceptL)
    (hLoadedR : WalshPhysicalAxisOrdinalCatalogLoaded μ baseR good shifts acceptR) :
    let QL := (selectorLowNativeRouteSuffix good hw rankL).1
    let QR := (selectorLowNativeRouteSuffix good hw rankR).1
    let l := (selectorPhysicalGoodRank good QL).val
    let r := (selectorPhysicalGoodRank good QR).val
    let band := (if right then rankR else rankL)/selectorPhysicalBandWidth good
    let i := walshTranslationOrdinal shifts (acceptL QL) wordL
    let j := walshTranslationOrdinal shifts (acceptR QR) wordR
    i < shifts.length → j < shifts.length →
    Meets lim P entry d
      [rankL,rankR,selectorPhysicalBandWidth good,((2^k : ℕ) : ℤ),fr,powers,bits,routeL,routeR,
        dst,baseL,baseR,((2^M : ℕ) : ℤ),block,channel,(walshWordIndex M wordL).val,
        (walshWordIndex M wordR).val,(if right then routeR else routeL : ℕ),walshLocatorBitWord right] μ
      (selectorLowNativeRoutePairTime rankL rankR (selectorPhysicalBandWidth good) (2^k) bits+215)
      (fun _ out =>
        Seg out dst [walshLocatorBitWord right,block,band,l,r,channel,i,j] ∧
        ∀ z < fr, Outside routeL 4 z → Outside routeR 4 z → Outside dst 8 z → out z = μ z) := by
  intro QL QR l r band i j hi hj
  have hFr : fr ≤ lim.space := by have := hWidth.free; omega
  have hBudget := hWidth.word
  have hRun := selectorLowNativeRoutePair_meets (d := d+1) good hw hPair hRoute hDiv hMod hQuot
    (by omega) hWidth hLabels hRankL hRankR hBitsL hBitsR hMaxW hMaxL hPow hPowFit
    hRouteL hRouteR hPowL hPowR hRouteSep
  apply Meets.of_body he
  unfold selectorLowNativeRouteRowBody
  light_call hRun with ret mid hPost
  obtain ⟨_,hLeft,hRight,hFrame⟩ := hPost
  have hKeepTable (base : ℕ) (hb : base ∈ ([baseL,baseR] : List ℕ))
      (hFit : base+good.card*2^M ≤ fr) (Q : ↥good) (word : Fin M → Bool) :
      mid (base+(selectorPhysicalGoodRank good Q).val*2^M+(walshWordIndex M word).val) =
      μ (base+(selectorPhysicalGoodRank good Q).val*2^M+(walshWordIndex M word).val) := by
    have hQR := Nat.mul_le_mul_right (2^M) (Nat.succ_le_of_lt (selectorPhysicalGoodRank good Q).isLt)
    rw [Nat.succ_mul] at hQR
    have hW := (walshWordIndex M word).isLt
    obtain ⟨hL,hR⟩ := hKeepTables base hb
    unfold Apart at hL hR
    apply hFrame <;> first | omega | (unfold Outside; omega)
  have hLoadedL' : WalshPhysicalAxisOrdinalCatalogLoaded mid baseL good shifts acceptL := by
    intro Q word
    exact (hKeepTable baseL (by simp) hFitL Q word).trans (hLoadedL Q word)
  have hLoadedR' : WalshPhysicalAxisOrdinalCatalogLoaded mid baseR good shifts acceptR := by
    intro Q word
    exact (hKeepTable baseR (by simp) hFitR Q word).trans (hLoadedR Q word)
  have hEmit := selectorLowNativePhaseRow_meets (d := d+1) good hw right shifts acceptL acceptR
    wordL wordR hRow (hDst.trans hFr) (hRouteL.trans hFr) (hRouteR.trans hFr)
    hWidth.space (by omega) (hFitL.trans hFr) (hFitR.trans hFr) hLength hBlock hChannel
    (by omega) (by omega) hLoadedL' hLoadedR' hLeft hRight hi hj
  exact Ends.callTo hEmit
    (fun _ out h => ⟨h.1,fun z hz hl hr hd => (h.2 z hd).trans (hFrame z hz hl hr)⟩)
    (by light_side) (by omega) (by light_time)

/-- Load both endpoint ranks from the packed trial request table before
dispatching the route-row emitter. -/
def selectorLowNativeRouteRowFromTableBody (pRanked : ℕ) : Stmt :=
  .call pRanked ([M (v 17 +' v 19),M (v 18 +' v 19)] ++ (List.range 17).map v) 0

theorem selectorLowNativeRouteRowFromTable_meets
    {lim : Limits} {P : Program}
    {d entry pRanked index left right fr fuel : ℕ}
    {x : Light.Filter2.OracleInst} {μ mem : ℕ → ℤ} [NeZero x.p]
    (layout : OraclePackedLayout x index) (phase : List ℤ) (hLen : phase.length = 17)
    (post : ℤ → (ℕ → ℤ) → Prop)
    (he : P[entry]? = some (selectorLowNativeRouteRowFromTableBody pRanked))
    (hDepth : d < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hLeft : left+x.n*x.n ≤ lim.space) (hRight : right+x.n*x.n ≤ lim.space)
    (hPre : x.Pre μ fr) (hn : 0 < x.n)
    (hTable : OracleRequestTablePrefix μ mem x.ab left right x.p layout.side x.n fr (x.n*x.n)) :
    let pair := oracleFoldPair x index
    let pos := layout.positions μ hn
    (Meets lim P pRanked (d+1)
      (([(finProdFinEquiv pos.1).val,(finProdFinEquiv pos.2).val] : List ℤ) ++ phase)
      mem fuel post) →
    Meets lim P entry d (phase ++ ([left,right,pair] : List ℤ)) mem (fuel+45) post := by
  intro pair pos hRanked
  let tailArgs : List ℤ := [left,right,pair]
  let loc := phase++tailArgs
  let st := State.mk (frame loc) mem
  have hPair : pair < x.n*x.n := Nat.mod_lt _ (Nat.mul_pos hn hn)
  obtain ⟨hInL,hInR⟩ := oracleRequestTable_readout layout hPre hn hTable
  simp only [layout.outerEmbed_rank] at hInL hInR
  change mem (left+pair) = (↑(finProdFinEquiv pos.1).val : ℤ) at hInL
  change mem (right+pair) = (↑(finProdFinEquiv pos.2).val : ℤ) at hInR
  have hOld (j : ℕ) (hj : j < 17) : frame loc j = frame phase j := by
    have hj' : j < phase.length := by omega
    simp only [loc,frame,List.getD_eq_getElem?_getD,List.getElem?_append,hj',ite_true]
  have hNew (j : ℕ) : frame loc (17+j) = frame tailArgs j := by
    simp [loc,frame,List.getD_eq_getElem?_getD,List.getElem?_append,hLen,
      show ¬ 17+j < 17 by omega]
  have hL : frame loc 17 = (left : ℤ) := hNew 0
  have hR : frame loc 18 = (right : ℤ) := hNew 1
  have hP : frame loc 19 = (pair : ℤ) := hNew 2
  have hA : (List.range 17).map (frame loc) = phase := by
    calc
      _ = (List.range 17).map (frame phase) :=
        List.map_congr_left (fun j hj => hOld j (List.mem_range.mp hj))
      _ = phase := by
        apply List.ext_getElem
        · simp [hLen]
        · intro j _ hj
          rw [List.getElem_map,List.getElem_range]
          simp only [frame,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj,Option.getD_some]
  have hReadL : mem ((left : ℤ)+(pair : ℤ)).toNat = ((finProdFinEquiv pos.1).val : ℤ) := by
    rwa [← Nat.cast_add,Int.toNat_natCast]
  have hReadR : mem ((right : ℤ)+(pair : ℤ)).toNat = ((finProdFinEquiv pos.2).val : ℤ) := by
    rwa [← Nat.cast_add,Int.toNat_natCast]
  have hReadSafeL : (M (v 17 +' v 19)).Safe lim st := by
    change (True ∧ True ∧ |frame loc 17+frame loc 19| ≤ lim.word) ∧
      0 ≤ frame loc 17+frame loc 19 ∧ frame loc 17+frame loc 19 < lim.space
    rw [hL,hP]
    simp only [true_and,abs_le]
    omega
  have hReadSafeR : (M (v 18 +' v 19)).Safe lim st := by
    change (True ∧ True ∧ |frame loc 18+frame loc 19| ≤ lim.word) ∧
      0 ≤ frame loc 18+frame loc 19 ∧ frame loc 18+frame loc 19 < lim.space
    rw [hR,hP]
    simp only [true_and,abs_le]
    omega
  apply Meets.of_body he
  unfold selectorLowNativeRouteRowFromTableBody
  refine Ends.callTo hRanked ?_ ?_ hDepth ?_
  · intro r out h
    change post (frame (setLocal loc 0 r) 0) out
    rw [frame_setLocal, if_pos rfl]
    exact h
  · constructor
    · intro e he'
      rcases List.mem_append.mp he' with h|h
      · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
        rcases h with rfl|rfl
        · exact hReadSafeL
        · exact hReadSafeR
      · obtain ⟨j,_,rfl⟩ := List.mem_map.mp h
        trivial
    · simp only [List.map_append,List.map_map,List.map_cons,List.map_nil]
      change [mem (frame loc 17+frame loc 19).toNat,
        mem (frame loc 18+frame loc 19).toNat] ++ (List.range 17).map (frame loc) = _
      rw [hA,hL,hR,hP,hReadL,hReadR]
  · have hc : (([M (v 17 +' v 19),M (v 18 +' v 19)] ++
        (List.range 17).map v).map Expr.cost).sum = 25 := by decide +kernel
    rw [hc]
    omega


/-- Use the actual packed request-table ranks in the native phase row. -/
theorem selectorLowNativePackedRouteRow_meets {lim : Limits} {P : Program}
    {d entry pRouteRow index leftTable rightTable inputFr pPair pRow pRoute pDivmod pMod pQuot M k rankL rankR V fr powers bits
      routeL routeR dst baseL baseR block channel : ℕ} {x : Light.Filter2.OracleInst} {μ mem : ℕ → ℤ} [NeZero x.p]
    (layout : OraclePackedLayout x index)
    (good : Finset (WalshBandBlock M k)) (hw : 0 < selectorPhysicalBandWidth good)
    (right : Bool) (shifts : List (Fin M → ZMod 2))
    (acceptL acceptR : ↥good → (Fin M → Bool) → (Fin M → ZMod 2) → Bool)
    (wordL wordR : Fin M → Bool)
    (he : P[entry]? = some (selectorLowNativeRouteRowFromTableBody pRouteRow))
    (hRouteRow : P[pRouteRow]? = some (selectorLowNativeRouteRowBody pPair pRow))
    (hPair : P[pPair]? = some (selectorLowNativeRoutePairBody pRoute))
    (hRow : P[pRow]? = some selectorLowNativePhaseRowBody)
    (hRoute : P[pRoute]? = some (selectorBandRouteBody pDivmod))
    (hDiv : P[pDivmod]? = some (selectorNatDivmodBody pMod pQuot))
    (hMod : P[pMod]? = some emodBody) (hQuot : P[pQuot]? = some exactQuotientBody)
    (hDepth : d+4 < lim.depth)
    (hWidth : Emod.Pre lim (selectorPhysicalBandWidth good) V fr)
    (hLabels : Emod.Pre lim (2^k) V fr)
    (hRankL : rankL ≤ V) (hRankR : rankR ≤ V)
    (hBitsL : rankL < 2^bits) (hBitsR : rankR < 2^bits)
    (hMaxW : (selectorPhysicalBandWidth good : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hMaxL : (2 : ℤ)^k*(2 : ℤ)^bits ≤ lim.word)
    (hPow : Seg mem powers (powList 2 bits)) (hPowFit : powers+bits ≤ fr)
    (hRouteL : routeL+4 ≤ fr) (hRouteR : routeR+4 ≤ fr)
    (hPowL : Apart powers bits routeL 4) (hPowR : Apart powers bits routeR 4)
    (hRouteSep : Apart routeL 4 routeR 4)
    (hDst : dst+8 ≤ fr)
    (hFitL : baseL+good.card*2^M ≤ fr) (hFitR : baseR+good.card*2^M ≤ fr)
    (hKeepTables : ∀ base ∈ ([baseL,baseR] : List ℕ),
      Apart base (good.card*2^M) routeL 4 ∧ Apart base (good.card*2^M) routeR 4)
    (hLength : (shifts.length : ℤ) ≤ lim.word) (hBlock : (block : ℤ) ≤ lim.word)
    (hChannel : (channel : ℤ) ≤ lim.word)
    (hLoadedL : WalshPhysicalAxisOrdinalCatalogLoaded mem baseL good shifts acceptL)
    (hPre : x.Pre μ inputFr) (hn : 0 < x.n)
    (hLeftTable : leftTable+x.n*x.n ≤ lim.space) (hRightTable : rightTable+x.n*x.n ≤ lim.space)
    (hTable : OracleRequestTablePrefix μ mem x.ab leftTable rightTable x.p layout.side x.n inputFr
      (x.n*x.n))
    (hRankTableL : rankL = (finProdFinEquiv (layout.positions μ hn).1).val)
    (hRankTableR : rankR = (finProdFinEquiv (layout.positions μ hn).2).val)
    (hLoadedR : WalshPhysicalAxisOrdinalCatalogLoaded mem baseR good shifts acceptR) :
    let QL := (selectorLowNativeRouteSuffix good hw rankL).1
    let QR := (selectorLowNativeRouteSuffix good hw rankR).1
    let l := (selectorPhysicalGoodRank good QL).val
    let r := (selectorPhysicalGoodRank good QR).val
    let band := (if right then rankR else rankL)/selectorPhysicalBandWidth good
    let i := walshTranslationOrdinal shifts (acceptL QL) wordL
    let j := walshTranslationOrdinal shifts (acceptR QR) wordR
    i < shifts.length → j < shifts.length →
    Meets lim P entry d
      (([selectorPhysicalBandWidth good,((2^k : ℕ) : ℤ),fr,powers,bits,routeL,routeR,
        dst,baseL,baseR,((2^M : ℕ) : ℤ),block,channel,(walshWordIndex M wordL).val,
        (walshWordIndex M wordR).val,(if right then routeR else routeL : ℕ),walshLocatorBitWord right] : List ℤ)
        ++ ([leftTable,rightTable,oracleFoldPair x index] : List ℤ)) mem
      (selectorLowNativeRoutePairTime rankL rankR (selectorPhysicalBandWidth good) (2^k) bits+215+45)
      (fun _ out =>
        Seg out dst [walshLocatorBitWord right,block,band,l,r,channel,i,j] ∧
        ∀ z < fr, Outside routeL 4 z → Outside routeR 4 z → Outside dst 8 z → out z = mem z) := by
  intro QL QR l r band i j hi hj
  have hRun := selectorLowNativeRouteRow_meets (d := d+1) good hw right shifts acceptL acceptR
    wordL wordR hRouteRow hPair hRow hRoute hDiv hMod hQuot (by omega) hWidth hLabels
    hRankL hRankR hBitsL hBitsR hMaxW hMaxL hPow hPowFit hRouteL hRouteR hPowL hPowR
    hRouteSep hDst hFitL hFitR hKeepTables hLength hBlock hChannel hLoadedL hLoadedR hi hj
  refine selectorLowNativeRouteRowFromTable_meets layout _ rfl _ he (by omega) hWidth.space
    hLeftTable hRightTable hPre hn hTable ?_
  rw [← hRankTableL, ← hRankTableR]
  exact hRun

private def selectorLowRouteRowArg (j : ℕ) : Expr :=
  if j = 7 then v 2 else M (v 3 +' k j)

/-- Load one packed routing request. The sweep supplies its row output
address in the native router's destination slot. -/
def selectorLowRouteRowJobBody (pRoute : ℕ) : Stmt :=
  .set 3 (v 0 +' k 20 *' v 1) ;;
  .call pRoute ((List.range 20).map selectorLowRouteRowArg) 0

def selectorLowRouteRowJobArgs (μ : ℕ → ℤ) (table row dst : ℕ) : List ℤ :=
  (List.range 20).map fun j => if j = 7 then (dst : ℤ) else μ (table+20*row+j)

theorem selectorLowRouteRowJob_meets {lim : Limits} {P : Program}
    {d entry pRoute table row dst fuel : ℕ} {μ : ℕ → ℤ} {post : ℤ → (ℕ → ℤ) → Prop}
    (he : P[entry]? = some (selectorLowRouteRowJobBody pRoute))
    (hDepth : d < lim.depth) (hRow : table+20*row+20 ≤ lim.space)
    (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hRun : Meets lim P pRoute (d+1) (selectorLowRouteRowJobArgs μ table row dst) μ fuel post) :
    Meets lim P entry d [table,row,dst] μ (fuel+185) post := by
  let addr := table+20*row
  have hAddr : (addr : ℤ) = (table : ℤ)+20*row := by simp [addr,Nat.cast_add,Nat.cast_mul]
  have hSafe (j : ℕ) (hj : j < 20) :
      (selectorLowRouteRowArg j).Safe lim ⟨frame [table,row,dst,addr],μ⟩ := by
    by_cases h : j = 7
    · simp [selectorLowRouteRowArg,h,Expr.Safe]
    · simp [selectorLowRouteRowArg,h,Expr.Safe,Limits.Addr,abs_le]
      dsimp [addr]
      omega
  have hRead (j : ℕ) :
      (selectorLowRouteRowArg j).val ⟨frame [table,row,dst,addr],μ⟩ =
        if j = 7 then (dst : ℤ) else μ (table+20*row+j) := by
    by_cases h : j = 7
    · simp [selectorLowRouteRowArg,h,Expr.val]
    · simp only [selectorLowRouteRowArg,h,ite_false,Expr.val,Op.eval]
      change μ ((addr : ℤ)+(j : ℤ)).toNat = _
      rw [← Nat.cast_add,Int.toNat_natCast]
  have hArgsCost : (List.map (Expr.cost ∘ selectorLowRouteRowArg) (List.range 20)).sum ≤ 150 := by
    decide +kernel
  apply Meets.of_body he
  unfold selectorLowRouteRowJobBody
  light_set (addr : ℤ) using hAddr
  refine Ends.callTo hRun (fun _ _ h => h) ?_ hDepth ?_
  · constructor
    · intro e he
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp he
      exact hSafe j (List.mem_range.mp hj)
    · unfold selectorLowRouteRowJobArgs
      rw [List.map_map]
      exact List.map_congr_left (fun j _ => hRead j)
  · simp only [List.map_map, Expr.cost]
    omega


/-- Emit one authenticated eight-word phase row for each routed
incidence, with shared routing scratch and no changes to earlier rows. -/
theorem selectorLowNativeRouteRows_meets {lim : Limits} {P : Program}
    {d entry pJob pRoute table dst count : ℕ} {μ : ℕ → ℤ}
    (rows : ℕ → List ℤ) (keep : ℕ → Prop) (fuel : ℕ → ℕ)
    (he : P[entry]? = some (selectorLowOuterBlocksBody pJob))
    (hJob : P[pJob]? = some (selectorLowRouteRowJobBody pRoute))
    (hDepth : d+1 < lim.depth)
    (hTable : table+20*count ≤ lim.space) (hDst : dst+8*count ≤ lim.space)
    (hCount : (count : ℤ) ≤ lim.word) (hSmall : (8 : ℤ) ≤ lim.word)
    (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hKeepTable : ∀ j < count, ∀ i < 20, keep (table+20*j+i))
    (hLength : ∀ j < count, (rows j).length = 8)
    (hRoute : ∀ j < count, ∀ mid, (∀ z, keep z → mid z = μ z) →
      Meets lim P pRoute (d+2) (selectorLowRouteRowJobArgs μ table j (dst+8*j))
        mid (fuel j) (fun _ out => Seg out (dst+8*j) (rows j) ∧
          ∀ z, (keep z ∨ dst ≤ z ∧ z < dst+8*j) → out z = mid z)) :
    Meets lim P entry d [table,dst,count,8,0] μ
      ((∑ j ∈ Finset.range count, (fuel j+240))+5)
      (fun _ out => (∀ j < count, Seg out (dst+8*j) (rows j)) ∧
        ∀ z, keep z → out z = μ z) := by
  let cell (j i : ℕ) : ℤ := (rows j)[i]?.getD 0
  have hEnd : ((dst+count*8 : ℕ) : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr (by simpa only [Nat.mul_comm count 8] using hDst)).trans hSpace
  have hSweep := selectorLowOuterBlocks_meets (d := d) (count := count) (base := dst)
    (context := table) (width := 8) (μ := μ) cell keep (fun j => fuel j+185)
    he (by omega) hCount hSmall hEnd (by omega) (by
      intro j hj mid hMid
      have hAddr := Nat.mul_le_mul_left 20 (Nat.succ_le_of_lt hj)
      rw [Nat.mul_succ] at hAddr
      have hArgs : selectorLowRouteRowJobArgs mid table j (dst+j*8) =
          selectorLowRouteRowJobArgs μ table j (dst+8*j) := by
        rw [Nat.mul_comm j 8]
        unfold selectorLowRouteRowJobArgs
        apply List.map_congr_left
        intro i hi
        split
        · rfl
        · exact hMid _ (hKeepTable j hj i (List.mem_range.mp hi))
      apply selectorLowRouteRowJob_meets hJob (by omega) (by omega) hSpace
      rw [hArgs]
      refine (hRoute j hj mid hMid).mono le_rfl ?_
      intro _ out h
      refine ⟨?_,?_⟩
      · intro i hi
        simpa only [Nat.mul_comm j 8,cell,List.getElem?_eq_getElem (by rw [hLength j hj]; exact hi),
          Option.getD_some] using h.1 i (by rw [hLength j hj]; exact hi)
      · simpa only [Nat.mul_comm j 8] using h.2)
  refine hSweep.mono (by simpa only [Nat.add_assoc] using (le_rfl :
    (∑ j ∈ Finset.range count, (fuel j+240))+5 ≤ _)) ?_
  intro _ out h
  refine ⟨?_,h.2⟩
  intro j hj i hi
  have hi' : i < 8 := by simpa only [hLength j hj] using hi
  simpa only [Nat.mul_comm j 8,cell,List.getElem?_eq_getElem hi,Option.getD_some] using h.1 j hj i hi'


/-- Generate routed phase rows and run the coefficient pipeline on those
rows. The route callback takes a single request's packed input record. -/
def selectorLowRouteEncodeSortPhaseBody (pRows pEncoded : ℕ) : Stmt :=
  .call pRows [v 15,v 1,v 0,k 8,k 0] 16 ;;
  .call pEncoded ((List.range 15).map v) 0

theorem selectorLowRouteEncodeSortPhase_meets {lim : Limits} {P : Program}
    {d entry pRows pRouteJob pNativeRoute pEncoded pKeys pKey pSorted pGrouped pRestore pRoute pSort pVisit pTile n source ids keys phases offsets cfg protect sorted output records blocks bands masks channels shifts routeTable : ℕ}
    {μ : ℕ → ℤ} (phaseOf : ℕ → Fin 2 × Fin blocks × Fin bands × Fin masks × Fin masks ×
      Fin channels × Fin shifts × Fin shifts)
    (work routeFuel : ℕ → ℕ) (keep : ℕ → Prop) (value : ℕ → ℤ) (progress : ℕ → (ℕ → ℤ) → Prop)
    (he : P[entry]? = some (selectorLowRouteEncodeSortPhaseBody pRows pEncoded))
    (hEncoded : P[pEncoded]? = some (selectorLowEncodeSortPhaseBody pKeys pSorted))
    (hRowsCode : P[pRows]? = some (selectorLowOuterBlocksBody pRouteJob))
    (hRouteJob : P[pRouteJob]? = some (selectorLowRouteRowJobBody pNativeRoute))
    (hKeysCode : P[pKeys]? = some (selectorLowCartesianPhaseKeysBody pKey))
    (hKeyCode : P[pKey]? = some selectorLowCartesianPhaseKeyBody)
    (hSortedCode : P[pSorted]? = some (selectorLowSortPhaseRestoreBody pGrouped pRestore))
    (hGrouped : P[pGrouped]? = some (selectorLowSortPhaseRequestsBody pRoute pVisit))
    (hRestore : P[pRestore]? = some selectorLowRestoreRequestOrderBody)
    (hRoute : P[pRoute]? = some (selectorRequestBucketsBody pSort))
    (hSort : P[pSort]? = some countSortBody)
    (hVisit : P[pVisit]? = some (selectorVisitBucketsBody pTile))
    (hPhases : phases = 2*(blocks*(bands*(masks*(masks*(channels*shifts^2))))))
    (hPhasesWord : (phases : ℤ) ≤ lim.word)
    (hRecordsFit : records+8*n ≤ lim.space) (hRecordsSep : Apart records (8*n) keys n)
    (hProtectKeys : protect ≤ keys) (hSmall : (8 : ℤ) ≤ lim.word)
    (hRouteTable : routeTable+20*n ≤ lim.space)
    (hKeepTable : ∀ j < n, ∀ k < 20, keep (routeTable+20*j+k))
    (hKeepPrefix : ∀ z < protect, keep z)
    (hNative : ∀ j < n, ∀ mid, (∀ z, keep z → mid z = μ z) →
      let p := phaseOf j
      Meets lim P pNativeRoute (d+3) (selectorLowRouteRowJobArgs μ routeTable j (records+8*j))
        mid (routeFuel j) (fun _ out =>
          Seg out (records+8*j) [p.1.val,p.2.1.val,p.2.2.1.val,p.2.2.2.1.val,
            p.2.2.2.2.1.val,p.2.2.2.2.2.1.val,p.2.2.2.2.2.2.1.val,p.2.2.2.2.2.2.2.val] ∧
          ∀ z, (keep z ∨ records ≤ z ∧ z < records+8*j) → out z = mid z))
    (hSource : source+n ≤ lim.space) (hIDs : ids+n ≤ lim.space)
    (hKeyFit : keys+n ≤ lim.space) (hOffsets : offsets+(phases+1) ≤ lim.space)
    (hSI : Apart source n ids n) (hSK : Apart source n keys n)
    (hSO : Apart source n offsets (phases+1))
    (hIK : Apart ids n keys n) (hIO : Apart ids n offsets (phases+1))
    (hKO : Apart keys n offsets (phases+1))
    (hPS : protect ≤ source) (hPI : protect ≤ ids) (hPO : protect ≤ offsets)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hOne : 1 ≤ lim.word)
    (hDepth : d+4 < lim.depth)
    (hStart : ∀ mem, Kept μ mem protect → progress 0 mem)
    :
    let keyOf := selectorLowCartesianPhaseKeyOf ∘ phaseOf
    ∀ (hEmpty : ∀ i < phases, ∀ mem, progress i mem →
      cntEq keyOf i n = 0 → progress (i+1) mem)
    (hPhase : ∀ i < phases, ∀ mem, progress i mem → 0 < cntEq keyOf i n →
      (∀ j < cntEq keyOf i n, ∃! r, r < n ∧ keyOf r = i ∧
        sortPos keyOf n r = cntLt keyOf i n+j ∧
        mem (ids+(cntLt keyOf i n+j)) = (r : ℤ)) →
      Meets lim P pTile (d+5)
        [cfg,i,((ids+cntLt keyOf i n : ℕ) : ℤ),((cntEq keyOf i n : ℕ) : ℤ)]
        mem (work i) (fun _ out => progress (i+1) out ∧
          ∀ z, (ids ≤ z ∧ z < ids+n) ∨ (offsets ≤ z ∧ z < offsets+phases+1) →
            out z = mem z))

    (hSorted : sorted+n ≤ lim.space) (hOutput : output+n ≤ lim.space)
    (hIdsOutput : Apart ids n output n) (hSortedOutput : Apart sorted n output n)
    (hValues : ∀ mem, progress phases mem → ∀ i < n, mem (sorted+sortPos keyOf n i) = value i)
    (hWord : ∀ i < n, |value i| ≤ lim.word),
    Meets lim P entry d [n,records,keys,blocks,bands,masks,channels,shifts,
        source,ids,phases,offsets,cfg,sorted,output,routeTable] μ
      (((∑ j ∈ Finset.range n, (routeFuel j+240))+5) +
        (205*n+20+(13*n+countSortTime n phases+35+
        selectorVisitBucketsTime phases (fun i => cntLt keyOf i n) work+45+(45*n+20)+45)+50)+65)
      (fun _ out => ∀ i < n, out (output+i) = value i) := by
  intro keyOf hEmpty hPhase hSorted hOutput hIdsOutput hSortedOutput hValues hWord
  let rows (j : ℕ) : List ℤ :=
    let p := phaseOf j
    [p.1.val,p.2.1.val,p.2.2.1.val,p.2.2.2.1.val,p.2.2.2.2.1.val,p.2.2.2.2.2.1.val,
      p.2.2.2.2.2.2.1.val,p.2.2.2.2.2.2.2.val]
  have hCount : (n : ℤ) ≤ lim.word := by omega
  have hProduce := selectorLowNativeRouteRows_meets (d := d+1) rows keep routeFuel hRowsCode
    hRouteJob (by omega) hRouteTable hRecordsFit hCount hSmall hSpace hKeepTable
    (fun _ _ => rfl) hNative
  apply Meets.of_body he
  unfold selectorLowRouteEncodeSortPhaseBody
  light_call hProduce with ret mid hPost
  obtain ⟨hRows,hPreserved⟩ := hPost
  have hInit : ∀ out, Kept mid out protect → progress 0 out := by
    intro out hOut
    apply hStart
    intro z hz
    exact (hOut z hz).trans (hPreserved z (hKeepPrefix z hz))
  have hRun := selectorLowEncodeSortPhase_meets (d := d+1) phaseOf work value progress hEncoded
    hKeysCode hKeyCode hSortedCode hGrouped hRestore hRoute hSort hVisit hPhases hPhasesWord
    hRecordsFit hRecordsSep hProtectKeys hSmall hRows hSource hIDs hKeyFit hOffsets
    hSI hSK hSO hIK hIO hKO hPS hPI hPO hSpace hOne (by omega) hInit hEmpty hPhase
    hSorted hOutput hIdsOutput hSortedOutput hValues hWord
  refine Ends.callTo hRun (fun _ _ h => h) ?_ (by omega) ?_
  · constructor
    · intro e h
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp h
      trivial
    · rfl
  · have hCost : ((List.range 15).map (Expr.cost ∘ v)).sum = 15 := by decide +kernel
    have hFirstCost : ([v 15,v 1,v 0,k 8,k 0].map Expr.cost).sum = 5 := by decide +kernel
    simp only [List.map_map,hCost,hFirstCost,keyOf]
    omega


/-- The actual packed-table route uses six Euclidean splits. Its fuel is
linear in the address and quotient-table bit lengths. -/
theorem selectorLowNativePackedRouteRowTime_le {rankL rankR width labels bits rankBits : ℕ}
    (hL : rankL < 2^rankBits) (hR : rankR < 2^rankBits) :
    selectorLowNativeRoutePairTime rankL rankR width labels bits+215+45 ≤
      258*rankBits+174*bits+977 := by
  have hl := selectorBandRouteTime_le (width := width) (labels := labels) (bits := bits) hL
  have hr := selectorBandRouteTime_le (width := width) (labels := labels) (bits := bits) hR
  unfold selectorLowNativeRoutePairTime
  omega

/-- The full low dispatch loop charges each incidence once for routing,
sorting, key generation, and restoration. Proving the root and coefficient
costs for the occupied phases is separate from this bookkeeping. -/
theorem selectorLowRouteEncodeSortPhaseTime_le (keyOf work startup routeFuel : ℕ → ℕ)
    {n phases rankBits bits : ℕ} (perRequest : ℕ)
    (hKeys : ∀ i < n, keyOf i < phases)
    (hRoute : ∀ j < n, routeFuel j ≤ 258*rankBits+174*bits+977)
    (hWork : ∀ i < phases, 0 < cntEq keyOf i n →
      work i ≤ startup i+perRequest*cntEq keyOf i n) :
    (((∑ j ∈ Finset.range n, (routeFuel j+240))+5) +
      (205*n+20+(13*n+countSortTime n phases+35+
        selectorVisitBucketsTime phases (fun i => cntLt keyOf i n) work+45+(45*n+20)+45)+50)+65) ≤
      (∑ i ∈ Finset.range phases, if 0 < cntEq keyOf i n then startup i else 0)+
        (perRequest+258*rankBits+174*bits+1548)*n+138*phases+347 := by
  have hSort := selectorLowSortPhaseRequestsTime_le keyOf work startup perRequest hKeys hWork
  have hSum : (∑ j ∈ Finset.range n, (routeFuel j+240)) ≤
      (258*rankBits+174*bits+1217)*n := by
    calc
      _ ≤ ∑ _j ∈ Finset.range n, (258*rankBits+174*bits+1217) :=
        Finset.sum_le_sum fun j hj => by
          have h := hRoute j (Finset.mem_range.mp hj)
          omega
      _ = _ := by simp [nsmul_eq_mul,Nat.mul_comm]
  simp only [Nat.add_mul] at hSort hSum ⊢
  omega


/-- Emit the phase row for an explicitly scheduled translation pair.
The two ordinal fields index phase copies. The coefficient reader
applies their first-accept gates to the underlying middle terms. -/
def selectorLowNativePhaseCopyRowBody : Stmt :=
  .set 9 (M (v 1 +' k 1)) ;;
  .set 10 (M (v 2 +' k 1)) ;;
  .set 11 (M (v 5)) ;;
  .store (v 0) (v 6) ;;
  .store (v 0 +' k 1) (v 3) ;;
  .store (v 0 +' k 2) (v 11) ;;
  .store (v 0 +' k 3) (v 9) ;;
  .store (v 0 +' k 4) (v 10) ;;
  .store (v 0 +' k 5) (v 4) ;;
  .store (v 0 +' k 6) (v 7) ;;
  .store (v 0 +' k 7) (v 8) ;;
  .set 0 (k 0)

theorem selectorLowNativePhaseCopyRow_meets {lim : Limits} {P : Program}
    {d entry dst routeL routeR M k rankL rankR blocks bands channels shifts : ℕ} {μ : ℕ → ℤ}
    (good : Finset (WalshBandBlock M k)) (hw : 0 < selectorPhysicalBandWidth good)
    (right : Bool) (block : Fin blocks) (channel : Fin channels) (i j : Fin shifts)
    (he : P[entry]? = some selectorLowNativePhaseCopyRowBody)
    (hDst : dst+8 ≤ lim.space) (hRouteL : routeL+4 ≤ lim.space) (hRouteR : routeR+4 ≤ lim.space)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hSmall : 7 ≤ lim.word)
    (hBlocks : (blocks : ℤ) ≤ lim.word) (hBands : (bands : ℤ) ≤ lim.word)
    (hMasks : (good.card : ℤ) ≤ lim.word)
    (hChannels : (channels : ℤ) ≤ lim.word) (hShifts : (shifts : ℤ) ≤ lim.word)
    (hBand : (if right then rankR else rankL)/selectorPhysicalBandWidth good < bands)
    (hRouteWordsL : Seg μ routeL (selectorLowNativeRouteWords good hw rankL))
    (hRouteWordsR : Seg μ routeR (selectorLowNativeRouteWords good hw rankR)) :
    let QL := (selectorLowNativeRouteSuffix good hw rankL).1
    let QR := (selectorLowNativeRouteSuffix good hw rankR).1
    let l := (selectorPhysicalGoodRank good QL).val
    let r := (selectorPhysicalGoodRank good QR).val
    let band := (if right then rankR else rankL)/selectorPhysicalBandWidth good
    Meets lim P entry d
      [dst,routeL,routeR,block.val,channel.val,(if right then routeR else routeL : ℕ),
        walshLocatorBitWord right,i.val,j.val] μ 120
      (fun _ out =>
        Seg out dst [walshLocatorBitWord right,block.val,band,l,r,channel.val,i.val,j.val] ∧
        SameOutside μ out dst 8) := by
  intro QL QR l r band
  have hl : l < good.card := (selectorPhysicalGoodRank good QL).isLt
  have hr : r < good.card := (selectorPhysicalGoodRank good QR).isLt
  have hb : band < bands := hBand
  have hL : μ (routeL+1) = (l : ℤ) := hRouteWordsL 1 (by change 1 < 4; decide)
  have hR : μ (routeR+1) = (r : ℤ) := hRouteWordsR 1 (by change 1 < 4; decide)
  have hLZ : μ ((routeL : ℤ)+1).toNat = (l : ℤ) := by
    rwa [show ((routeL : ℤ)+1).toNat = routeL+1 by omega]
  have hRZ : μ ((routeR : ℤ)+1).toNat = (r : ℤ) := by
    rwa [show ((routeR : ℤ)+1).toNat = routeR+1 by omega]
  have hBandRead : μ (if right then routeR else routeL) = (band : ℤ) := by
    cases right
    · have h := hRouteWordsL 0 (by change 0 < 4; decide)
      simpa [selectorLowNativeRouteWords,band] using h
    · have h := hRouteWordsR 0 (by change 0 < 4; decide)
      simpa [selectorLowNativeRouteWords,band] using h
  have hBandZ : μ (if right then (routeR : ℤ) else routeL).toNat = (band : ℤ) := by
    cases right <;> simpa using hBandRead
  have hChooseZ : (if right then (routeR : ℤ) else routeL) < lim.space := by
    cases right <;> simp <;> omega
  have hSide : |walshLocatorBitWord right| ≤ lim.word := by
    cases right <;> simp [walshLocatorBitWord] <;> omega
  have hBlock := block.isLt
  have hChannel := channel.isLt
  have hi := i.isLt
  have hj := j.isLt
  apply Meets.of_body he
  unfold selectorLowNativePhaseCopyRowBody
  light_set (l : ℤ) using hL,hLZ
  light_set (r : ℤ) using hR,hRZ
  light_set (band : ℤ) using hBandRead,hBandZ,hChooseZ
  light_store dst (walshLocatorBitWord right)
  light_store (dst+1) (block.val : ℤ) using Nat.cast_add
  light_store (dst+2) (band : ℤ) using Nat.cast_add
  light_store (dst+3) (l : ℤ) using Nat.cast_add
  light_store (dst+4) (r : ℤ) using Nat.cast_add
  light_store (dst+5) (channel.val : ℤ) using Nat.cast_add
  light_store (dst+6) (i.val : ℤ) using Nat.cast_add
  light_store (dst+7) (j.val : ℤ) using Nat.cast_add
  light_set 0
  refine ⟨?_,?_⟩
  · intro off hoff
    have ho : off < 8 := hoff
    interval_cases off <;> simp [Function.update_of_ne]
  · intro z hz
    unfold Outside at hz
    have h0 : z ≠ dst := by omega
    have hn (off : ℕ) (ho : off < 8) : z ≠ dst+off := by omega
    simp only [Function.update_of_ne h0,Function.update_of_ne (hn 1 (by decide)),
      Function.update_of_ne (hn 2 (by decide)),Function.update_of_ne (hn 3 (by decide)),
      Function.update_of_ne (hn 4 (by decide)),Function.update_of_ne (hn 5 (by decide)),
      Function.update_of_ne (hn 6 (by decide)),Function.update_of_ne (hn 7 (by decide))]


/-- Emit one row for each right ordinal at a fixed left ordinal. -/
def selectorLowTranslationStripBody (pRow : ℕ) : Stmt :=
  .for 9 (v 8)
    (.call pRow [v 0 +' k 8 *' v 9,v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 9] 10) ;;
  .set 0 (k 0)

theorem selectorLowTranslationStrip_meets {lim : Limits} {P : Program}
    {d entry pRow dst routeL routeR M k rankL rankR blocks bands channels shifts : ℕ} {μ : ℕ → ℤ}
    (good : Finset (WalshBandBlock M k)) (hw : 0 < selectorPhysicalBandWidth good)
    (right : Bool) (block : Fin blocks) (channel : Fin channels) (i : Fin shifts)
    (he : P[entry]? = some (selectorLowTranslationStripBody pRow))
    (hRow : P[pRow]? = some selectorLowNativePhaseCopyRowBody)
    (hDepth : d < lim.depth)
    (hDst : dst+8*shifts ≤ lim.space) (hRouteL : routeL+4 ≤ lim.space) (hRouteR : routeR+4 ≤ lim.space)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hSmall : 7 ≤ lim.word)
    (hBlocks : (blocks : ℤ) ≤ lim.word) (hBands : (bands : ℤ) ≤ lim.word)
    (hMasks : (good.card : ℤ) ≤ lim.word)
    (hChannels : (channels : ℤ) ≤ lim.word) (hShifts : (shifts : ℤ) ≤ lim.word)
    (hBand : (if right then rankR else rankL)/selectorPhysicalBandWidth good < bands)
    (hSepL : Apart routeL 4 dst (8*shifts)) (hSepR : Apart routeR 4 dst (8*shifts))
    (hRouteWordsL : Seg μ routeL (selectorLowNativeRouteWords good hw rankL))
    (hRouteWordsR : Seg μ routeR (selectorLowNativeRouteWords good hw rankR)) :
    let QL := (selectorLowNativeRouteSuffix good hw rankL).1
    let QR := (selectorLowNativeRouteSuffix good hw rankR).1
    let l := (selectorPhysicalGoodRank good QL).val
    let r := (selectorPhysicalGoodRank good QR).val
    let band := (if right then rankR else rankL)/selectorPhysicalBandWidth good
    Meets lim P entry d
      [dst,routeL,routeR,block.val,channel.val,(if right then routeR else routeL : ℕ),
        walshLocatorBitWord right,i.val,shifts] μ (180*shifts+20)
      (fun _ out =>
        (∀ j : Fin shifts, Seg out (dst+8*j.val)
          [walshLocatorBitWord right,block.val,band,l,r,channel.val,i.val,j.val]) ∧
        SameOutside μ out dst (8*shifts)) := by
  intro QL QR l r band
  let words (j : Fin shifts) : List ℤ :=
    [walshLocatorBitWord right,block.val,band,l,r,channel.val,i.val,j.val]
  let inv (a : ℕ) (mem : ℕ → ℤ) :=
    (∀ j : Fin shifts, j.val < a → Seg mem (dst+8*j.val) (words j)) ∧
      SameOutside μ mem dst (8*shifts)
  apply Meets.of_body he
  unfold selectorLowTranslationStripBody
  refine Ends.next (180*shifts+10) (Ends.forScratch [10] inv shifts 170
    ⟨fun _ h => (Nat.not_lt_zero _ h).elim,SameOutside.refl⟩ ?_ ?_ ?_
    (by simp) (by simp) hShifts ?_) ?_
  · intro j loc mem hj hInv
    let q : Fin shifts := ⟨j,hj⟩
    have hL : Seg mem routeL (selectorLowNativeRouteWords good hw rankL) := by
      apply hRouteWordsL.congr
      intro a ha
      have ha' : a < 4 := ha
      exact hInv.2 _ (by unfold Outside; unfold Apart at hSepL; omega)
    have hR : Seg mem routeR (selectorLowNativeRouteWords good hw rankR) := by
      apply hRouteWordsR.congr
      intro a ha
      have ha' : a < 4 := ha
      exact hInv.2 _ (by unfold Outside; unfold Apart at hSepR; omega)
    have hRun := selectorLowNativePhaseCopyRow_meets (d := d+1) good hw right block channel i q hRow
      (dst := dst+8*j) (by omega) hRouteL hRouteR hSpace hSmall hBlocks hBands hMasks hChannels
      hShifts hBand hL hR
    refine Ends.callTo hRun ?_ (by light_side [q,Nat.cast_add,Nat.cast_mul]) hDepth (by light_time)
    intro ret out ⟨hWritten,hFrame⟩
    refine ⟨?_,fun z hz => (hFrame z (by unfold Outside at *; omega)).trans (hInv.2 z hz)⟩
    intro t ht
    by_cases h : t = q
    · simpa only [h,words] using hWritten
    · have htj : t.val < j := by
        have hne := Fin.val_ne_of_ne h
        change t.val ≠ j at hne
        omega
      apply (hInv.1 t htj).congr
      intro off hOff
      have hOff' : off < 8 := hOff
      exact hFrame _ (by unfold Outside; omega)
  · intro loc mem h
    exact Ends.setTo 0 ⟨fun j => h.1 j j.isLt,h.2⟩ (by light_side) (by light_time)
  · intros
    light_side
  · simp only [Expr.cost]
    have h := Nat.mul_le_mul_left shifts (show 1+170+7 ≤ 180 by decide)
    omega
  · light_time


/-- Enumerate the full ordered pair of translation ordinals, in the
same row-major order used by the phase copy rank. -/
def selectorLowTranslationPairsBody (pStrip : ℕ) : Stmt :=
  .for 8 (v 7)
    (.call pStrip [v 0 +' k 8 *' v 7 *' v 8,v 1,v 2,v 3,v 4,v 5,v 6,v 8,v 7] 9) ;;
  .set 0 (k 0)

theorem selectorLowTranslationPairs_meets {lim : Limits} {P : Program}
    {d entry pStrip pRow dst routeL routeR M k rankL rankR blocks bands channels shifts : ℕ} {μ : ℕ → ℤ}
    (good : Finset (WalshBandBlock M k)) (hw : 0 < selectorPhysicalBandWidth good)
    (right : Bool) (block : Fin blocks) (channel : Fin channels) 
    (he : P[entry]? = some (selectorLowTranslationPairsBody pStrip))
    (hStrip : P[pStrip]? = some (selectorLowTranslationStripBody pRow))
    (hRow : P[pRow]? = some selectorLowNativePhaseCopyRowBody)
    (hDepth : d+1 < lim.depth)
    (hDst : dst+8*shifts*shifts ≤ lim.space) (hRouteL : routeL+4 ≤ lim.space) (hRouteR : routeR+4 ≤ lim.space)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hSmall : 7 ≤ lim.word)
    (hBlocks : (blocks : ℤ) ≤ lim.word) (hBands : (bands : ℤ) ≤ lim.word)
    (hMasks : (good.card : ℤ) ≤ lim.word)
    (hChannels : (channels : ℤ) ≤ lim.word) (hShifts : (shifts : ℤ) ≤ lim.word)
    (hBand : (if right then rankR else rankL)/selectorPhysicalBandWidth good < bands)
    (hSepL : Apart routeL 4 dst (8*shifts*shifts)) (hSepR : Apart routeR 4 dst (8*shifts*shifts))
    (hRouteWordsL : Seg μ routeL (selectorLowNativeRouteWords good hw rankL))
    (hRouteWordsR : Seg μ routeR (selectorLowNativeRouteWords good hw rankR)) :
    let QL := (selectorLowNativeRouteSuffix good hw rankL).1
    let QR := (selectorLowNativeRouteSuffix good hw rankR).1
    let l := (selectorPhysicalGoodRank good QL).val
    let r := (selectorPhysicalGoodRank good QR).val
    let band := (if right then rankR else rankL)/selectorPhysicalBandWidth good
    Meets lim P entry d
      [dst,routeL,routeR,block.val,channel.val,(if right then routeR else routeL : ℕ),
        walshLocatorBitWord right,shifts] μ ((180*shifts+70)*shifts+20)
      (fun _ out =>
        (∀ i j : Fin shifts, Seg out (dst+8*(i.val*shifts+j.val))
          [walshLocatorBitWord right,block.val,band,l,r,channel.val,i.val,j.val]) ∧
        SameOutside μ out dst (8*shifts*shifts)) := by
  intro QL QR l r band
  let width := 8*shifts
  change Apart routeL 4 dst (width*shifts) at hSepL
  change Apart routeR 4 dst (width*shifts) at hSepR
  let words (i j : Fin shifts) : List ℤ :=
    [walshLocatorBitWord right,block.val,band,l,r,channel.val,i.val,j.val]
  let inv (a : ℕ) (mem : ℕ → ℤ) :=
    (∀ i j : Fin shifts, i.val < a → Seg mem (dst+width*i.val+8*j.val) (words i j)) ∧
      SameOutside μ mem dst (width*shifts)
  apply Meets.of_body he
  unfold selectorLowTranslationPairsBody
  refine Ends.next ((180*shifts+70)*shifts+10) (Ends.forScratch [9] inv shifts (180*shifts+60)
    ⟨fun _ _ h => (Nat.not_lt_zero _ h).elim,SameOutside.refl⟩ ?_ ?_ ?_
    (by simp) (by simp) hShifts ?_) ?_
  · intro j loc mem hj hInv
    let q : Fin shifts := ⟨j,hj⟩
    let addr := dst+width*j
    have hStep := Nat.mul_le_mul_left width (Nat.succ_le_of_lt hj)
    rw [Nat.mul_succ] at hStep
    have hDst' : dst+width*shifts ≤ lim.space := hDst
    have hFit : addr+width ≤ lim.space := by dsimp only [addr]; omega
    have hEnd : addr+width ≤ dst+width*shifts := by dsimp only [addr]; omega
    have hL : Seg mem routeL (selectorLowNativeRouteWords good hw rankL) := by
      apply hRouteWordsL.congr
      intro a ha
      have ha' : a < 4 := ha
      exact hInv.2 _ (by unfold Outside; unfold Apart at hSepL; exact (by omega))
    have hR : Seg mem routeR (selectorLowNativeRouteWords good hw rankR) := by
      apply hRouteWordsR.congr
      intro a ha
      have ha' : a < 4 := ha
      exact hInv.2 _ (by unfold Outside; unfold Apart at hSepR; exact (by omega))
    have hSubL : Apart routeL 4 addr width := by unfold Apart at *; dsimp only [addr]; omega
    have hSubR : Apart routeR 4 addr width := by unfold Apart at *; dsimp only [addr]; omega
    have hRun := selectorLowTranslationStrip_meets (μ := mem) (d := d+1) (dst := addr)
      good hw right block channel q hStrip hRow (by omega) hFit hRouteL hRouteR hSpace hSmall
      hBlocks hBands hMasks hChannels hShifts hBand hSubL hSubR hL hR
    have hWidthFit : width ≤ lim.space := by
      have hWidthLe := Nat.le_mul_of_pos_left width (show 0 < shifts by omega)
      rw [Nat.mul_comm shifts width] at hWidthLe
      exact hWidthLe.trans (by omega)
    have hWidthWord : (8 : ℤ)*shifts ≤ lim.word := by
      have h := (Int.ofNat_le.mpr hWidthFit).trans hSpace
      simpa only [width,Nat.cast_mul,Nat.cast_ofNat] using h
    have hAddrWord : (dst : ℤ)+8*(shifts : ℤ)*j ≤ lim.word := by
      have h := (Int.ofNat_le.mpr (show addr ≤ lim.space by omega)).trans hSpace
      simpa only [addr,width,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] using h
    have hOffsetNonneg : 0 ≤ (8 : ℤ)*shifts*j := by positivity
    refine Ends.callTo hRun ?_ (by light_side [addr,width,q,Nat.cast_add,Nat.cast_mul]) (by omega)
      (by light_time)
    intro ret out ⟨hWritten,hFrame⟩
    refine ⟨?_,fun z hz => (hFrame z (by unfold Outside at *; dsimp only [addr] at *; omega)).trans
      (hInv.2 z hz)⟩
    intro t u ht
    by_cases h : t = q
    · simpa only [h,words,addr] using hWritten u
    · have htj : t.val < j := by
        have hn := Fin.val_ne_of_ne h
        change t.val ≠ j at hn
        omega
      have hBefore := Nat.mul_le_mul_left width (Nat.succ_le_of_lt htj)
      rw [Nat.mul_succ] at hBefore
      have hOffset := Nat.mul_le_mul_left 8 (Nat.succ_le_of_lt u.isLt)
      rw [Nat.mul_succ] at hOffset
      apply (hInv.1 t u htj).congr
      intro a ha
      have ha' : a < 8 := ha
      exact hFrame _ (by unfold Outside; dsimp only [addr,width] at *; omega)
  · intro loc mem h
    refine Ends.setTo 0 ⟨?_,h.2⟩ (by light_side) (by light_time)
    intro i j
    rw [show dst+8*(i.val*shifts+j.val) = dst+width*i.val+8*j.val by dsimp [width]; ring]
    exact h.1 i j i.isLt
  · intros
    light_side
  · simp only [Expr.cost]
    have h := Nat.mul_le_mul_left shifts (show 1+(180*shifts+60)+7 ≤ 180*shifts+70 by omega)
    rw [Nat.mul_comm shifts (180*shifts+70)] at h
    omega
  · light_time

end APSPResearch

end

/-! ### merged from `OracleWalshRegionalCount` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

/-- Count a raw symbol at the selected positions of a loaded region mask. -/
def walshRegionalCountBody : Stmt :=
  .for 5 (v 2)
    (.ite (M (v 1 +' v 5) =' k 1)
      (.ite (M (v 0 +' v 5) =' v 3) (.set 4 (v 4 +' k 1)) .skip)
      .skip) ;;
  .set 0 (v 4)

def walshRegionalCountTime (len : ℕ) : ℕ := 55*len+20

def walshRegionalCount (word : ℕ → ℕ) (region : ℕ → Bool) (symbol len : ℕ) : ℕ :=
  ((Finset.range len).filter (fun j => region j = true ∧ word j = symbol)).card

theorem walshRegionalCount_succ (word : ℕ → ℕ) (region : ℕ → Bool) (symbol j : ℕ) :
    walshRegionalCount word region symbol (j+1) =
      walshRegionalCount word region symbol j + if region j = true ∧ word j = symbol then 1 else 0 := by
  simp only [walshRegionalCount,Finset.card_filter,Finset.sum_range_succ]

theorem walshRegionalCount_meets {lim : Limits} {P : Program}
    {d entry ptr mask len symbol : ℕ} {μ : ℕ → ℤ}
    (word : ℕ → ℕ) (region : ℕ → Bool)
    (he : P[entry]? = some walshRegionalCountBody)
    (hRead : ∀ j < len, μ (ptr+j) = (word j : ℤ))
    (hFit : ∀ j < len, (word j : ℤ) ≤ lim.word)
    (hRegion : ∀ j < len, μ (mask+j) = walshLocatorBitWord (region j))
    (hPtr : ptr+len ≤ lim.space) (hMask : mask+len ≤ lim.space)
    (hSpace : (lim.space : ℤ) ≤ lim.word)
    (_hSymbol : (symbol : ℤ) ≤ lim.word) (hOne : 1 ≤ lim.word) :
    Meets lim P entry d [ptr,mask,len,symbol] μ (walshRegionalCountTime len) (fun ret out =>
      ret = (walshRegionalCount word region symbol len : ℤ) ∧ out = μ) := by
  let state := fun j count => State.mk (frame [ptr,mask,len,symbol,count,j]) μ
  apply Meets.of_body he
  unfold walshRegionalCountBody walshRegionalCountTime
  refine Ends.next (55*len+10)
    (Ends.for (fun j σ => σ = state j (walshRegionalCount word region symbol j)) len 45
      ?_ ?_ ?_ ?_ (by omega) ?_) ?_
  · change (⟨Function.update (frame [ptr,mask,len,symbol]) 5 0, μ⟩ : State) = state 0 0
    congr 1
    funext i
    have hframe := frame_append_zeros [↑ptr,↑mask,↑len,↑symbol] 2
    rw [Function.update_apply]
    by_cases hi : i = 5
    · subst i
      rfl
    · simpa [state,hi] using congrFun hframe.symm i
  · rintro j σ hj _ rfl
    have hval := hRead j hj
    have hbit := hRegion j hj
    have hw := hFit j hj
    have hc : walshRegionalCount word region symbol j ≤ j :=
      (Finset.card_filter_le _ _).trans_eq (Finset.card_range _)
    have hAddr (base : ℕ) : ((base : ℤ)+(j : ℤ)).toNat = base+j := by omega
    have hBitW : -lim.word ≤ walshLocatorBitWord (region j) ∧
        walshLocatorBitWord (region j) ≤ lim.word := by
      cases region j <;> simp [walshLocatorBitWord] <;> omega
    refine Ends.iteLast ?_ ?_ (by light_side [state,hAddr,hbit]) (by light_time)
    · intro h
      have hr : region j = true := by
        cases hb : region j <;> simp [state,Cond.Holds,Expr.val,frame,hbit,walshLocatorBitWord,hb] at h ⊢
      refine Ends.iteLast ?_ ?_ (by light_side [state,hAddr,hval]) (by light_time)
      · intro hw'
        have hv : word j = symbol := by
          simpa [state,Cond.Holds,Expr.val,frame,hval] using hw'
        refine Ends.setTo ((walshRegionalCount word region symbol j : ℤ)+1) ?_
          (by light_side [state]) (by light_time)
        simp [state,setLocal,update_frame_setLocal,walshRegionalCount_succ,hr,hv]
      · intro hw'
        have hv : word j ≠ symbol := by
          simpa [state,Cond.Holds,Expr.val,frame,hval] using hw'
        exact Ends.skip (by simp [state,update_frame_setLocal,setLocal,walshRegionalCount_succ,hv])
    · intro h
      have hr : region j ≠ true := by
        cases hb : region j <;> simp [state,Cond.Holds,Expr.val,frame,hbit,walshLocatorBitWord,hb] at h ⊢
      exact Ends.skip (by simp [state,update_frame_setLocal,setLocal,walshRegionalCount_succ,hr])
  · rintro _ _ rfl
    have hc : walshRegionalCount word region symbol len ≤ len :=
      (Finset.card_filter_le _ _).trans_eq (Finset.card_range _)
    exact Ends.setTo (walshRegionalCount word region symbol len) ⟨rfl,rfl⟩ (by light_side [state]) (by light_time)
  · rintro _ _ _ _ rfl
    light_side [state]
  · light_time
  · light_time

/-- Match the numeric mask-and-symbol count to the regional rare-set
intersection used by the mathematical crop. -/
theorem walshRegionalCount_eq_card {len alphabet : ℕ}
    (word : Fin len → Fin alphabet) (symbol : Fin alphabet) (sites : Finset (Fin len)) :
    walshRegionalCount (fun j => if hj : j < len then (word ⟨j,hj⟩).val else 0)
      (fun j => if hj : j < len then decide (⟨j,hj⟩ ∈ sites) else false) symbol.val len =
      ((Finset.univ.filter (fun j => word j = symbol)) ∩ sites).card := by
  classical
  unfold walshRegionalCount
  have hSet : ((Finset.univ.filter (fun j => word j = symbol)) ∩ sites) =
      Finset.univ.filter (fun j => word j = symbol ∧ j ∈ sites) := by
    ext j
    simp
  rw [hSet,Finset.card_filter,Finset.card_filter]
  rw [← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro j _
  simp [Fin.val_eq_val,and_comm]

/-- Test the normal and opposite rare caps against the same loaded
physical region. The two operand orientations can pass different caps. -/
def walshRegionalCapBody (pCount : ℕ) : Stmt :=
  .call pCount [v 0,v 2,v 3,k 3] 6 ;;
  .call pCount [v 1,v 2,v 3,k 2] 7 ;;
  .ite (v 4 <' v 6) (.set 0 (k 0))
    (.ite (v 5 <' v 7) (.set 0 (k 0)) (.set 0 (k 1)))

def walshRegionalCapTime (len : ℕ) : ℕ := 2*walshRegionalCountTime len+65

theorem walshRegionalCap_meets {lim : Limits} {P : Program}
    {d entry pCount normalPtr oppositePtr mask len normalCap oppositeCap : ℕ} {μ : ℕ → ℤ}
    (normal : Fin len → Fin 4) (opposite : Fin len → Fin 3) (sites : Finset (Fin len))
    (he : P[entry]? = some (walshRegionalCapBody pCount))
    (hCount : P[pCount]? = some walshRegionalCountBody)
    (hDepth : d < lim.depth)
    (hN : ∀ j : Fin len, μ (normalPtr+j.val) = (normal j).val)
    (hO : ∀ j : Fin len, μ (oppositePtr+j.val) = (opposite j).val)
    (hMask : ∀ j : Fin len, μ (mask+j.val) = walshLocatorBitWord (decide (j ∈ sites)))
    (hNRoom : normalPtr+len ≤ lim.space) (hORoom : oppositePtr+len ≤ lim.space)
    (hMaskRoom : mask+len ≤ lim.space) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (_hNormalCap : (normalCap : ℤ) ≤ lim.word) (_hOppositeCap : (oppositeCap : ℤ) ≤ lim.word)
    (hFour : 4 ≤ lim.word) :
    Meets lim P entry d [normalPtr,oppositePtr,mask,len,normalCap,oppositeCap] μ (walshRegionalCapTime len)
      (fun ret out => ret = (if (alignedNormalRare normal ∩ sites).card ≤ normalCap ∧
          (alignedOppositeRare opposite ∩ sites).card ≤ oppositeCap then (1 : ℤ) else 0) ∧ out = μ) := by
  let bitmap (i : ℕ) := if hi : i < len then decide (⟨i,hi⟩ ∈ sites) else false
  let normalWord (i : ℕ) := if hi : i < len then (normal ⟨i,hi⟩).val else 0
  let oppositeWord (i : ℕ) := if hi : i < len then (opposite ⟨i,hi⟩).val else 0
  have hR (i : ℕ) (hi : i < len) : μ (mask+i) = walshLocatorBitWord (bitmap i) := by
    simpa only [bitmap,dif_pos hi] using hMask ⟨i,hi⟩
  have hRunN := walshRegionalCount_meets (d := d+1) (symbol := 3) normalWord bitmap hCount
    (fun i hi => by simpa only [normalWord,dif_pos hi] using hN ⟨i,hi⟩)
    (fun i hi => by
      have h := (normal ⟨i,hi⟩).isLt
      simp only [normalWord,dif_pos hi]
      omega) hR hNRoom hMaskRoom hSpace (by omega) (by omega)
  have hRunO := walshRegionalCount_meets (d := d+1) (symbol := 2) oppositeWord bitmap hCount
    (fun i hi => by simpa only [oppositeWord,dif_pos hi] using hO ⟨i,hi⟩)
    (fun i hi => by
      have h := (opposite ⟨i,hi⟩).isLt
      simp only [oppositeWord,dif_pos hi]
      omega) hR hORoom hMaskRoom hSpace (by omega) (by omega)
  have hNRare : walshRegionalCount normalWord bitmap 3 len = (alignedNormalRare normal ∩ sites).card :=
    walshRegionalCount_eq_card normal (3 : Fin 4) sites
  have hORare : walshRegionalCount oppositeWord bitmap 2 len = (alignedOppositeRare opposite ∩ sites).card :=
    walshRegionalCount_eq_card opposite (2 : Fin 3) sites
  have hNBound : (alignedNormalRare normal ∩ sites).card ≤ len :=
    (Finset.card_le_univ _).trans_eq (Fintype.card_fin len)
  have hOBound : (alignedOppositeRare opposite ∩ sites).card ≤ len :=
    (Finset.card_le_univ _).trans_eq (Fintype.card_fin len)
  apply Meets.of_body he
  unfold walshRegionalCapBody walshRegionalCapTime
  light_call hRunN using hNRare with nret mid hN'
  obtain ⟨hN',rfl⟩ := hN'
  subst nret
  light_call hRunO using hORare with oret out hO'
  obtain ⟨hO',rfl⟩ := hO'
  subst oret
  rw [hNRare,hORare]
  refine Ends.iteLast ?_ ?_ (by light_side) (by light_time)
  · intro h
    have hn : normalCap < (alignedNormalRare normal ∩ sites).card := by
      simpa [Cond.Holds,Expr.val,frame,setLocal] using h
    exact Ends.setTo 0 ⟨by simp [Nat.not_le_of_lt hn],rfl⟩ (by light_side) (by light_time)
  · intro h
    have hn : (alignedNormalRare normal ∩ sites).card ≤ normalCap := by
      simpa [Cond.Holds,Expr.val,frame,setLocal,not_lt] using h
    refine Ends.iteLast ?_ ?_ (by light_side) (by light_time)
    · intro h
      have ho : oppositeCap < (alignedOppositeRare opposite ∩ sites).card := by
        simpa [Cond.Holds,Expr.val,frame,setLocal] using h
      exact Ends.setTo 0 ⟨by simp [Nat.not_le_of_lt ho],rfl⟩ (by light_side) (by light_time)
    · intro h
      have ho : (alignedOppositeRare opposite ∩ sites).card ≤ oppositeCap := by
        simpa [Cond.Holds,Expr.val,frame,setLocal,not_lt] using h
      exact Ends.setTo 1 ⟨by simp [hn,ho],rfl⟩ (by light_side) (by light_time)

end APSPResearch

end

/-! ### merged from `SelectorLowScalarPhasePair` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Polynomial

/-- Assemble one scalar request/copy pair from matched side reads. -/
noncomputable def selectorLowPairedScalarPhaseRead {R : Type*} [CommRing R]
    (sites cutoff channelSize : ℕ) (read : Bool → ℕ → R) : R :=
  ∑ degree ∈ Finset.range cutoff,
    if channelSize ≤ degree then
      (lowRunResidualWeight sites degree cutoff : R) *
        ∑ i ∈ Finset.range (degree-channelSize+1),
          read false i * read true (degree-channelSize-i)
    else 0

open Classical in
theorem selectorLowPairedScalarPhaseRead_sum {R : Type*} [CommRing R] {M k : ℕ}
    (factors : LowRunFactors R M k) (cutoff : ℕ) (hc : cutoff ≤ Fintype.card (LowRunSite M)) :
    lowRunNumerator factors cutoff =
      ∑ channel ∈ lowRunChannels M cutoff,
        selectorLowPairedScalarPhaseRead (Fintype.card (LowRunSite M)) cutoff channel.card
          (fun side i => (lowRunChannelPolynomial side
            (if side then factors.right else factors.left) channel).coeff i) := by
  rw [lowRunNumerator_eq factors cutoff hc]
  unfold selectorLowPairedScalarPhaseRead
  rw [Finset.sum_comm (s := lowRunChannels M cutoff)]
  apply Finset.sum_congr rfl
  intro degree hd
  have hdr := Finset.mem_range.mp hd
  rw [lowRunResidualPolynomial_coeff_sum factors degree cutoff hdr,Finset.mul_sum,← Finset.sum_filter]
  have hSet : (lowRunChannels M cutoff).filter (fun s => s.card ≤ degree) =
      (Finset.univ : Finset (LowRunSite M)).powerset.filter (fun s => s.card ≤ degree) := by
    ext s
    simp only [lowRunChannels,Finset.mem_filter,Finset.mem_powerset,Finset.subset_univ,true_and]
    exact ⟨And.right,fun hs => ⟨hs.trans_lt hdr,hs⟩⟩
  rw [hSet]
  rfl

open Classical in
/-- Restore the two scalar outputs of each copy to their common key and
contract complementary degrees. Only materialized channel degrees are read. -/
theorem selectorLowScalarTranslationIncidence_packed
    {R : Type*} [CommRing R] {M k shiftsL shiftsR copies : ℕ}
    (factors : Fin shiftsL → Fin shiftsR → LowRunFactors R M k)
    (cutoff : ℕ) (hc : cutoff ≤ Fintype.card (LowRunSite M))
    (rank : (↥(lowRunChannels M cutoff)) × Fin shiftsL × Fin shiftsR ≃ Fin copies)
    (read : Fin copies → Bool → ℕ → R)
    (hRead : ∀ (w : (↥(lowRunChannels M cutoff)) × Fin shiftsL × Fin shiftsR)
      (side : Bool) (i : ℕ), i < cutoff-w.1.val.card →
      let f := factors w.2.1 w.2.2
      read (rank w) side i = (lowRunChannelPolynomial side
        (if side then f.right else f.left) w.1.val).coeff i) :
    (∑ i : Fin shiftsL, ∑ j : Fin shiftsR, lowRunNumerator (factors i j) cutoff) =
      ∑ c : Fin copies, selectorLowPairedScalarPhaseRead (Fintype.card (LowRunSite M))
        cutoff (rank.symm c).1.val.card (read c) := by
  let T (i : Fin shiftsL) (j : Fin shiftsR) (channel : Finset (LowRunSite M)) :=
    selectorLowPairedScalarPhaseRead (Fintype.card (LowRunSite M)) cutoff channel.card
      (fun side d => (lowRunChannelPolynomial side
        (if side then (factors i j).right else (factors i j).left) channel).coeff d)
  let channels := lowRunChannels M cutoff
  simp_rw [selectorLowPairedScalarPhaseRead_sum _ cutoff hc]
  calc
    _ = ∑ i : Fin shiftsL, ∑ channel ∈ channels, ∑ j : Fin shiftsR, T i j channel := by
      apply Finset.sum_congr rfl
      intro i _
      exact Finset.sum_comm
    _ = ∑ channel ∈ channels, ∑ i : Fin shiftsL, ∑ j : Fin shiftsR, T i j channel :=
      Finset.sum_comm
    _ = ∑ w : (↥channels) × Fin shiftsL × Fin shiftsR, T w.2.1 w.2.2 w.1.val := by
      simp only [Fintype.sum_prod_type]
      exact (Finset.sum_coe_sort channels (fun channel => ∑ i : Fin shiftsL,
        ∑ j : Fin shiftsR, T i j channel)).symm
    _ = _ := by
      apply Fintype.sum_equiv rank
      intro w
      rw [Equiv.symm_apply_apply]
      unfold T selectorLowPairedScalarPhaseRead
      apply Finset.sum_congr rfl
      intro degree hd
      by_cases hCard : w.1.val.card ≤ degree
      · rw [if_pos hCard,if_pos hCard]
        congr 1
        apply Finset.sum_congr rfl
        intro i hi
        have hi := Finset.mem_range.mp hi
        have hd := Finset.mem_range.mp hd
        have hf : i < cutoff-w.1.val.card := by omega
        have ht : degree-w.1.val.card-i < cutoff-w.1.val.card := by omega
        rw [hRead w false i hf,hRead w true (degree-w.1.val.card-i) ht]
      · rw [if_neg hCard,if_neg hCard]

end APSPResearch

end

/-! ### merged from `SelectorLowMatchedScalarCopy` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Polynomial

/-- The two restored operands are both in increasing degree order.
At target degree count−1, the right address therefore runs backwards. -/
def selectorLowAntiDiagonalDotBody : Stmt :=
  .set 3 (k 0) ;;
  .for 4 (v 2) (.set 3 (v 3 +' M (v 0 +' v 4) *' M (v 1 -' v 4))) ;;
  .set 0 (v 3)

def selectorLowAntiDiagonalDotTime (count : ℕ) : ℕ := 48*count+25

theorem selectorLowAntiDiagonalDot_meets
    {lim : Limits} {P : Program} {d entry left rightLast count : ℕ} {μ : ℕ → ℤ}
    (he : P[entry]? = some selectorLowAntiDiagonalDotBody)
    (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hLeft : left+count ≤ lim.space) (hRight : rightLast < lim.space)
    (hCount : count ≤ rightLast+1)
    (hInputs : ∀ i < count, |μ (left+i)| ≤ lim.word ∧ |μ (rightLast-i)| ≤ lim.word)
    (hAcc : (∑ i ∈ Finset.range count, |μ (left+i)*μ (rightLast-i)|) ≤ lim.word) :
    Meets lim P entry d [left,rightLast,count] μ (selectorLowAntiDiagonalDotTime count)
      (fun ret out => ret = ∑ i ∈ Finset.range count, μ (left+i)*μ (rightLast-i) ∧ out = μ) := by
  let term (j : ℕ) := μ (left+j)*μ (rightLast-j)
  let total (j : ℕ) := ∑ i ∈ Finset.range j, term i
  have hTotal (j : ℕ) (hj : j ≤ count) : |total j| ≤ lim.word :=
    (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_subset_range.mpr hj) (fun i _ _ => abs_nonneg (term i))).trans hAcc)
  have hTerm (j : ℕ) (hj : j < count) : |term j| ≤ lim.word :=
    (Finset.single_le_sum (fun i _ => abs_nonneg (term i)) (Finset.mem_range.mpr hj)).trans hAcc
  have hCountWord : (count : ℤ) ≤ lim.word := by omega
  let Inv (j : ℕ) (σ : State) := σ = ⟨frame [left,rightLast,count,total j,j],μ⟩
  apply Meets.of_body he
  unfold selectorLowAntiDiagonalDotBody selectorLowAntiDiagonalDotTime
  light_set (0 : ℤ)
  refine Ends.next (48*count+10)
    ((Ends.for (Q := Inv count) Inv count 38 ?_ ?_ ?_ ?_ hCountWord ?_).mono le_rfl ?_)
    (by light_time)
  · simp [Inv,total,update_frame_setLocal]
  · intro j σ hj _ hInv
    subst σ
    have hL : ((left : ℤ)+(j : ℤ)).toNat = left+j := by omega
    have hR : ((rightLast : ℤ)-(j : ℤ)).toNat = rightLast-j := by omega
    have hStep : total (j+1) = total j + μ (left+j)*μ (rightLast-j) := Finset.sum_range_succ _ _
    obtain ⟨hl,hr⟩ := hInputs j hj
    have hlW := abs_le.mp hl
    have hrW := abs_le.mp hr
    have hsum0 := abs_le.mp (hTotal j hj.le)
    have hsum1 := abs_le.mp (hTotal (j+1) (by omega))
    have ht := abs_le.mp (hTerm j hj)
    dsimp only [term] at ht
    light_set (total (j+1)) using hStep,hL,hR,term
    simp [Inv,update_frame_setLocal,setLocal]
  · exact fun _ _ h => h
  · intro j σ _ _ h
    subst σ
    light_side
  · light_time
  · intro σ h
    subst σ
    have hw := abs_le.mp (hTotal count le_rfl)
    exact Ends.setTo (total count) ⟨rfl,rfl⟩ (by light_side) (by light_time)

/-- Contract the rows of one translated channel; the supplied weight
base points directly at the first surviving residual weight. -/
def selectorLowMatchedScalarCopyBody (pDot : ℕ) : Stmt :=
  .set 4 (k 0) ;;
  .for 5 (v 2)
    (.call pDot [v 0,v 1 +' v 5,v 5 +' k 1] 6 ;;
     .set 4 (v 4 +' M (v 3 +' v 5) *' v 6)) ;;
  .set 0 (v 4)

def selectorLowMatchedScalarCopyTime (len : ℕ) : ℕ :=
  len*(selectorLowAntiDiagonalDotTime len+75)+25

def selectorLowMatchedScalarCopySum (μ : ℕ → ℤ) (left right weights len : ℕ) : ℤ :=
  ∑ j ∈ Finset.range len, μ (weights+j) *
    ∑ i ∈ Finset.range (j+1), μ (left+i)*μ (right+(j-i))

theorem selectorLowMatchedScalarCopy_meets
    {lim : Limits} {P : Program} {d entry pDot left right weights len : ℕ} {μ : ℕ → ℤ}
    (he : P[entry]? = some (selectorLowMatchedScalarCopyBody pDot))
    (hDot : P[pDot]? = some selectorLowAntiDiagonalDotBody)
    (hDepth : d < lim.depth)
    (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hL : left+len ≤ lim.space) (hR : right+len ≤ lim.space) (hW : weights+len ≤ lim.space)
    (hRead : ∀ i < len, |μ (left+i)| ≤ lim.word ∧ |μ (right+i)| ≤ lim.word ∧
      |μ (weights+i)| ≤ lim.word)
    (hDotFit : ∀ j < len, (∑ i ∈ Finset.range (j+1), |μ (left+i)*μ (right+(j-i))|) ≤ lim.word)
    (hAcc : (∑ j ∈ Finset.range len, |μ (weights+j)| *
      (∑ i ∈ Finset.range (j+1), |μ (left+i)*μ (right+(j-i))|)) ≤ lim.word) :
    Meets lim P entry d [left,right,len,weights] μ (selectorLowMatchedScalarCopyTime len)
      (fun ret out => ret = selectorLowMatchedScalarCopySum μ left right weights len ∧ out = μ) := by
  let dot (j : ℕ) := ∑ i ∈ Finset.range (j+1), μ (left+i)*μ (right+(j-i))
  let absDot (j : ℕ) := ∑ i ∈ Finset.range (j+1), |μ (left+i)*μ (right+(j-i))|
  let term (j : ℕ) := μ (weights+j)*dot j
  let bound (j : ℕ) := |μ (weights+j)| * absDot j
  let total (j : ℕ) := ∑ t ∈ Finset.range j, term t
  have hAbs (j : ℕ) : |dot j| ≤ absDot j := Finset.abs_sum_le_sum_abs _ _
  have hBD (j : ℕ) : 0 ≤ bound j :=
    mul_nonneg (abs_nonneg _) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have hTerm (j : ℕ) : |term j| ≤ bound j := by
    dsimp [term,bound]
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hAbs j) (abs_nonneg _)
  have hTotal (j : ℕ) (hj : j ≤ len) : |total j| ≤ lim.word := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply (Finset.sum_le_sum (fun i _ => hTerm i)).trans
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr hj)
      (fun i _ _ => hBD i)).trans hAcc
  have hEach (j : ℕ) (hj : j < len) : |term j| ≤ lim.word :=
    (hTerm j).trans ((Finset.single_le_sum (fun i _ => hBD i) (Finset.mem_range.mpr hj)).trans hAcc)
  let Inv (j : ℕ) (σ : State) := ∃ scratch : ℤ,
    σ = ⟨frame [left,right,len,weights,total j,j,scratch],μ⟩
  have hLen : (len : ℤ) ≤ lim.word := by omega
  apply Meets.of_body he
  unfold selectorLowMatchedScalarCopyBody selectorLowMatchedScalarCopyTime
  light_set 0
  refine Ends.next (len*(selectorLowAntiDiagonalDotTime len+75)+10)
    (Ends.for Inv len (selectorLowAntiDiagonalDotTime len+65) ?_ ?_ ?_ ?_ hLen ?_) ?_
  · refine ⟨0,?_⟩
    simp only [total,Finset.range_zero,Finset.sum_empty,update_frame_setLocal,setLocal]
    exact congrArg (fun loc => State.mk loc μ)
      (frame_append_zeros [↑left,↑right,↑len,↑weights,0,0] 1).symm
  · rintro j σ hj _ ⟨scratch,rfl⟩
    have hIndex (i : ℕ) (hi : i < j+1) : right+j-i = right+(j-i) := by omega
    have hAbsEq : (∑ i ∈ Finset.range (j+1), |μ (left+i)*μ (right+j-i)|) = absDot j :=
      Finset.sum_congr rfl (fun i hi => by rw [hIndex i (Finset.mem_range.mp hi)])
    have hDotEq : (∑ i ∈ Finset.range (j+1), μ (left+i)*μ (right+j-i)) = dot j :=
      Finset.sum_congr rfl (fun i hi => by rw [hIndex i (Finset.mem_range.mp hi)])
    have hDotRun := selectorLowAntiDiagonalDot_meets (d := d+1) (μ := μ)
      (left := left) (rightLast := right+j) (count := j+1) hDot hSpace
      (by omega) (by omega) (by omega)
      (fun i hi => ⟨(hRead i (by omega)).1,by rw [hIndex i hi]; exact (hRead (j-i) (by omega)).2.1⟩)
      (hAbsEq.trans_le (hDotFit j hj))
    have hDot' : Meets lim P pDot (d+1) [left,((right+j : ℕ) : ℤ),((j+1 : ℕ) : ℤ)] μ
        (selectorLowAntiDiagonalDotTime len) (fun ret mem => ret = dot j ∧ mem = μ) :=
      hDotRun.mono (by unfold selectorLowAntiDiagonalDotTime; omega)
        (fun _ _ h => ⟨h.1.trans hDotEq,h.2⟩)
    have hD : |dot j| ≤ lim.word := (hAbs j).trans (hDotFit j hj)
    have hWeight := (hRead j hj).2.2
    have hWord0 := abs_le.mp (hTotal j hj.le)
    have hWord1 := abs_le.mp (hTotal (j+1) (by omega))
    have hTerm' := abs_le.mp (hEach j hj)
    dsimp only [term] at hTerm'
    have hStep : total (j+1) = total j + μ (weights+j)*dot j := Finset.sum_range_succ _ _
    have hMem : μ ((weights : ℤ)+(j : ℤ)).toNat = μ (weights+j) := by
      rw [← Nat.cast_add,Int.toNat_natCast]
    light_call hDot' using Inv,Nat.cast_add with ret mem hPost
    obtain ⟨hRet,rfl⟩ := hPost
    change ret = dot j at hRet
    subst ret
    light_set (total (j+1)) using hStep,hMem
    refine ⟨rfl,dot j,?_⟩
    simp [update_frame_setLocal,setLocal]
  · rintro _ _ ⟨scratch,rfl⟩
    have hw := abs_le.mp (hTotal len le_rfl)
    exact Ends.setTo (total len) ⟨rfl,rfl⟩ (by light_side) (by light_time)
  · rintro _ _ _ _ ⟨scratch,rfl⟩
    light_side
  · light_time
  · light_time

end APSPResearch

end

/-! ### merged from `SelectorLowMatchedScalarBatch` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Polynomial

/-- Left and right coefficients of each restored copy share a pair of
adjacent width-cutoff rows. Smaller channels leave trailing cells unused. -/
def selectorLowMatchedScalarBatchBody (pCopy : ℕ) : Stmt :=
  .set 6 (k 0) ;;
  .for 7 (v 2)
    (.set 8 (v 0 +' k 2 *' v 7 *' v 1) ;;
     .set 9 (M (v 4 +' v 7)) ;;
     .call pCopy [v 8,v 8 +' v 3,v 1 -' v 9,v 5 +' v 9] 10 ;;
     .set 6 (v 6 +' v 10)) ;;
  .set 0 (v 6)

def selectorLowMatchedScalarBatchTime (copies cutoff : ℕ) : ℕ :=
  copies*(selectorLowMatchedScalarCopyTime cutoff+80)+25

def selectorLowScalarMatchedRow (rows cutoff copy : ℕ) (side : Bool) : ℕ :=
  rows+2*copy*cutoff+(if side then cutoff else 0)

theorem selectorLowMatchedScalarBatch_meets
    {lim : Limits} {P : Program} {d entry pCopy pDot rows cutoff copies sizes weights : ℕ}
    {μ : ℕ → ℤ} (card : ℕ → ℕ)
    (he : P[entry]? = some (selectorLowMatchedScalarBatchBody pCopy))
    (hCopy : P[pCopy]? = some (selectorLowMatchedScalarCopyBody pDot))
    (hDot : P[pDot]? = some selectorLowAntiDiagonalDotBody)
    (hDepth : d+1 < lim.depth)
    (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hRows : rows+2*copies*cutoff ≤ lim.space)
    (hSizes : sizes+copies ≤ lim.space) (hWeights : weights+cutoff ≤ lim.space)
    (hCard : ∀ j < copies, card j < cutoff ∧ μ (sizes+j) = (card j : ℤ))
    (hRead : ∀ j < copies, ∀ i < cutoff-card j,
      |μ (selectorLowScalarMatchedRow rows cutoff j false+i)| ≤ lim.word ∧
      |μ (selectorLowScalarMatchedRow rows cutoff j true+i)| ≤ lim.word ∧
      |μ (weights+card j+i)| ≤ lim.word)
    (hDotFit : ∀ j < copies, ∀ t < cutoff-card j,
      (∑ i ∈ Finset.range (t+1), |μ (selectorLowScalarMatchedRow rows cutoff j false+i)*
        μ (selectorLowScalarMatchedRow rows cutoff j true+(t-i))|) ≤ lim.word)
    (hCopyFit : ∀ j < copies,
      (∑ t ∈ Finset.range (cutoff-card j), |μ (weights+card j+t)| *
        (∑ i ∈ Finset.range (t+1), |μ (selectorLowScalarMatchedRow rows cutoff j false+i)*
          μ (selectorLowScalarMatchedRow rows cutoff j true+(t-i))|)) ≤ lim.word)
    (hAcc : (∑ j ∈ Finset.range copies, |selectorLowMatchedScalarCopySum μ
      (selectorLowScalarMatchedRow rows cutoff j false) (selectorLowScalarMatchedRow rows cutoff j true)
      (weights+card j) (cutoff-card j)|) ≤ lim.word) :
    Meets lim P entry d [rows,cutoff,copies,cutoff,sizes,weights] μ
      (selectorLowMatchedScalarBatchTime copies cutoff) (fun ret out =>
        ret = (∑ j ∈ Finset.range copies, selectorLowMatchedScalarCopySum μ
          (selectorLowScalarMatchedRow rows cutoff j false) (selectorLowScalarMatchedRow rows cutoff j true)
          (weights+card j) (cutoff-card j)) ∧ out = μ) := by
  let L (j : ℕ) := selectorLowScalarMatchedRow rows cutoff j false
  let R (j : ℕ) := selectorLowScalarMatchedRow rows cutoff j true
  let value (j : ℕ) := selectorLowMatchedScalarCopySum μ (L j) (R j) (weights+card j) (cutoff-card j)
  let total (j : ℕ) := ∑ t ∈ Finset.range j, value t
  have hTotal (j : ℕ) (hj : j ≤ copies) : |total j| ≤ lim.word :=
    (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_subset_range.mpr hj) (fun i _ _ => abs_nonneg (value i))).trans hAcc)
  have hValue (j : ℕ) (hj : j < copies) : |value j| ≤ lim.word :=
    (Finset.single_le_sum (fun i _ => abs_nonneg (value i)) (Finset.mem_range.mpr hj)).trans hAcc
  let Inv (j : ℕ) (σ : State) := ∃ a b c : ℤ,
    σ = ⟨frame [rows,cutoff,copies,cutoff,sizes,weights,total j,j,a,b,c],μ⟩
  have hCopies : (copies : ℤ) ≤ lim.word := by omega
  apply Meets.of_body he
  unfold selectorLowMatchedScalarBatchBody selectorLowMatchedScalarBatchTime
  light_set 0
  refine Ends.next (copies*(selectorLowMatchedScalarCopyTime cutoff+80)+10)
    (Ends.for Inv copies (selectorLowMatchedScalarCopyTime cutoff+70) ?_ ?_ ?_ ?_ hCopies ?_) ?_
  · refine ⟨0,0,0,?_⟩
    simp only [total,Finset.range_zero,Finset.sum_empty,update_frame_setLocal,setLocal]
    exact congrArg (fun loc => State.mk loc μ)
      (frame_append_zeros [↑rows,↑cutoff,↑copies,↑cutoff,↑sizes,↑weights,0,0] 3).symm
  · rintro j σ hj _ ⟨a,b,c,rfl⟩
    obtain ⟨hC,hCell⟩ := hCard j hj
    have hStep := Nat.mul_le_mul_right cutoff (show 2*j+2 ≤ 2*copies by omega)
    rw [Nat.add_mul] at hStep
    have hCpos : 0 < cutoff := by omega
    have hProd : 2*j ≤ 2*j*cutoff := Nat.le_mul_of_pos_right _ hCpos
    have hL' : L j = rows+2*j*cutoff := by rfl
    have hR' : R j = L j+cutoff := by rfl
    have hFit : R j+cutoff ≤ lim.space := by omega
    have hProdFit : (2 : ℤ)*(j : ℤ) ≤ lim.word := by omega
    have hMulFit : (2 : ℤ)*(j : ℤ)*cutoff ≤ lim.word := by
      have h : 2*j*cutoff ≤ lim.space := by omega
      exact (by exact_mod_cast h : (2 : ℤ)*(j : ℤ)*cutoff ≤ lim.space).trans hSpace
    have hMulNonneg : 0 ≤ (2 : ℤ)*(j : ℤ)*cutoff := by positivity
    have hAddrFit : (rows : ℤ)+2*(j : ℤ)*cutoff ≤ lim.word := by
      have h : rows+2*j*cutoff ≤ lim.space := by omega
      exact (by exact_mod_cast h : (rows : ℤ)+2*(j : ℤ)*cutoff ≤ lim.space).trans hSpace
    have hCast : ((sizes : ℤ)+(j : ℤ)).toNat = sizes+j := by omega
    have hCutCast : ((cutoff-card j : ℕ) : ℤ) = (cutoff : ℤ)-card j :=
      Nat.cast_sub (by omega)
    have hCall := selectorLowMatchedScalarCopy_meets (d := d+1) (μ := μ)
      hCopy hDot (by omega) hSpace
      (by omega : L j+(cutoff-card j) ≤ lim.space)
      (by omega : R j+(cutoff-card j) ≤ lim.space)
      (by omega : weights+card j+(cutoff-card j) ≤ lim.space)
      (hRead j hj) (hDotFit j hj) (hCopyFit j hj)
    have hCall' := hCall.mono
      (by
        unfold selectorLowMatchedScalarCopyTime selectorLowAntiDiagonalDotTime
        gcongr
        all_goals omega : _ ≤ selectorLowMatchedScalarCopyTime cutoff)
      (fun _ _ h => h)
    have hValueFit := abs_le.mp (hValue j hj)
    have hTotal0 := abs_le.mp (hTotal j hj.le)
    have hTotal1 := abs_le.mp (hTotal (j+1) (by omega))
    have hStep' : total (j+1) = total j+value j := Finset.sum_range_succ _ _
    light_set (L j : ℤ) using Inv,hL',Nat.cast_add,Nat.cast_mul
    light_set (card j : ℤ) using hCell,hCast
    light_call hCall' using Nat.cast_add,hR',hCutCast with ret mem hPost
    obtain ⟨hRet,rfl⟩ := hPost
    change ret = value j at hRet
    subst ret
    light_set (total (j+1)) using hStep'
    refine ⟨rfl,(L j : ℤ),(card j : ℤ),value j,?_⟩
    simp [update_frame_setLocal,setLocal]
  · rintro _ _ ⟨a,b,c,rfl⟩
    have hw := abs_le.mp (hTotal copies le_rfl)
    exact Ends.setTo (total copies) ⟨rfl,rfl⟩ (by light_side) (by light_time)
  · rintro _ _ _ _ ⟨a,b,c,rfl⟩
    light_side
  · light_time
  · light_time

end APSPResearch

end

/-! ### merged from `SelectorLowTranslationIncidence` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open APSP.PriceCertificate Polynomial

/-- The first accepting shift is defined at each original middle word. -/
def selectorLowMiddleShiftOrdinal {M : ℕ} (shifts : List (Fin M → ZMod 2))
    (accept : (Fin M → Bool) → (Fin M → ZMod 2) → Bool)
    (cover : ∀ q, ∃ t ∈ shifts, accept q t = true) (q : Fin M → Bool) : Fin shifts.length :=
  ⟨walshTranslationOrdinal shifts accept q, by
    obtain ⟨t,ht,hAccept⟩ := cover q
    exact List.findIdx_lt_length_of_exists ⟨t,ht,hAccept⟩⟩

/-- One original middle entry occurs in exactly one translated copy.
The two axis ordinals are independent and the translated address is
computed only after those ordinals have been chosen. -/
theorem selectorLowMiddleTranslation_unique {M k : ℕ}
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2)) (QL QR : WalshBandBlock M k)
    (shiftsL shiftsR : List (Fin M → ZMod 2)) (capL capR : ℕ)
    (q : FoldMiddle M)
    (i : Fin shiftsL.length) (j : Fin shiftsR.length) :
    let testL := fun w t => binaryTranslationGood (binaryLocatorIndex M k QL) Γ 0
      (walshVectorEquiv M w) capL t
    let testR := fun w t => binaryTranslationGood (binaryLocatorIndex M k QR) Γ 0
      (walshVectorEquiv M w) capR t
    walshKeepTranslation Γ QL QR shiftsL shiftsR i j capL capR
      (walshMiddleShift (shiftsL.get i) q.1, walshMiddleShift (shiftsR.get j) q.2) = true ↔
      i.val = walshTranslationOrdinal shiftsL testL q.1 ∧
      j.val = walshTranslationOrdinal shiftsR testR q.2 := by
  dsimp only
  rw [walshKeepTranslation_ordinals]
  simp only [Equiv.symm_apply_apply, decide_eq_true_eq]
  exact and_congr eq_comm eq_comm

theorem selectorLowMiddleTranslation_existsUnique {M k : ℕ}
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2)) (QL QR : WalshBandBlock M k)
    (shiftsL shiftsR : List (Fin M → ZMod 2)) (capL capR : ℕ)
    (q : FoldMiddle M)
    (coverL : ∀ w, ∃ s ∈ shiftsL, binaryTranslationGood (binaryLocatorIndex M k QL) Γ 0
      (walshVectorEquiv M w) capL s = true)
    (coverR : ∀ w, ∃ s ∈ shiftsR, binaryTranslationGood (binaryLocatorIndex M k QR) Γ 0
      (walshVectorEquiv M w) capR s = true) :
    ∃! ij : Fin shiftsL.length × Fin shiftsR.length,
      walshKeepTranslation Γ QL QR shiftsL shiftsR ij.1 ij.2 capL capR
        (walshMiddleShift (shiftsL.get ij.1) q.1, walshMiddleShift (shiftsR.get ij.2) q.2) = true := by
  let i := selectorLowMiddleShiftOrdinal shiftsL _ coverL q.1
  let j := selectorLowMiddleShiftOrdinal shiftsR _ coverR q.2
  refine ⟨(i,j),(selectorLowMiddleTranslation_unique Γ QL QR shiftsL shiftsR capL capR q i j).mpr
    ⟨rfl,rfl⟩,?_⟩
  intro p hp
  obtain ⟨hL,hR⟩ := (selectorLowMiddleTranslation_unique Γ QL QR shiftsL shiftsR capL capR q p.1 p.2).mp hp
  exact Prod.ext (Fin.ext hL) (Fin.ext hR)

open Classical in
/-- A channel copy contributes every needed split degree and cyclic
coefficient. The formal degree rule is independent of the middle
translation assignment. -/
noncomputable def selectorLowTranslationChannelRead {q M k : ℕ} [NeZero q]
    (factors : LowRunFactors (AddMonoidAlgebra ℤ (ZMod q)) M k)
    (cutoff : ℕ) (ell : ZMod q) (channel : Finset (LowRunSite M)) : ℤ :=
  ∑ degree ∈ Finset.range cutoff,
    if channel.card ≤ degree then
      lowRunResidualWeight (Fintype.card (LowRunSite M)) degree cutoff *
        ∑ i ∈ Finset.range (degree-channel.card+1),
          ∑ u : ZMod q,
            ((lowRunChannelPolynomial false factors.left channel).coeff i).coeff u *
              ((lowRunChannelPolynomial true factors.right channel).coeff (degree-channel.card-i)).coeff (ell-u)
    else 0

open Classical in
theorem selectorLowTranslationChannelRead_sum {q M k : ℕ} [NeZero q]
    (factors : LowRunFactors (AddMonoidAlgebra ℤ (ZMod q)) M k)
    (cutoff : ℕ) (hc : cutoff ≤ Fintype.card (LowRunSite M)) (ell : ZMod q) :
    ((lowRunNumerator factors cutoff).coeff ell) =
      ∑ channel ∈ lowRunChannels M cutoff, selectorLowTranslationChannelRead factors cutoff ell channel := by
  rw [lowRunNumerator_reconstruct factors cutoff hc ell
    (fun c i u => ((lowRunChannelPolynomial false factors.left c).coeff i).coeff u)
    (fun c i u => ((lowRunChannelPolynomial true factors.right c).coeff i).coeff u)
    (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl)]
  rw [show (∑ channel ∈ lowRunChannels M cutoff, selectorLowTranslationChannelRead factors cutoff ell channel) =
    ∑ degree ∈ Finset.range cutoff, ∑ channel ∈ lowRunChannels M cutoff,
      if channel.card ≤ degree then
        lowRunResidualWeight (Fintype.card (LowRunSite M)) degree cutoff *
          ∑ i ∈ Finset.range (degree-channel.card+1),
            ∑ u : ZMod q, ((lowRunChannelPolynomial false factors.left channel).coeff i).coeff u *
              ((lowRunChannelPolynomial true factors.right channel).coeff (degree-channel.card-i)).coeff (ell-u)
        else 0 by unfold selectorLowTranslationChannelRead; rw [Finset.sum_comm]]
  apply Finset.sum_congr rfl
  intro degree hd
  have hdr := Finset.mem_range.mp hd
  rw [Finset.mul_sum]
  rw [← Finset.sum_filter]
  have hSet : (lowRunChannels M cutoff).filter (fun s => s.card ≤ degree) =
      (Finset.univ : Finset (LowRunSite M)).powerset.filter (fun s => s.card ≤ degree) := by
    ext s
    simp only [lowRunChannels,Finset.mem_filter,Finset.mem_powerset,Finset.subset_univ,true_and]
    exact ⟨And.right,fun hs => ⟨hs.trans_lt hdr,hs⟩⟩
  rw [hSet]

open Classical in
/-- For an endpoint request, every channel and ordered shift pair in
the phase grid has its own read contribution. The first-accept gate
inside each operand accounts for the middle incidences. -/
theorem selectorLowTranslationIncidence_sum {q M k shiftsL shiftsR : ℕ} [NeZero q]
    (factors : Fin shiftsL → Fin shiftsR → LowRunFactors (AddMonoidAlgebra ℤ (ZMod q)) M k)
    (cutoff : ℕ) (hc : cutoff ≤ Fintype.card (LowRunSite M)) (ell : ZMod q) :
    (∑ i : Fin shiftsL, ∑ j : Fin shiftsR, lowRunNumerator (factors i j) cutoff).coeff ell =
      ∑ w : (↥(lowRunChannels M cutoff)) × Fin shiftsL × Fin shiftsR,
        selectorLowTranslationChannelRead (factors w.2.1 w.2.2) cutoff ell w.1.val := by
  simp only [AddMonoidAlgebra.coeff_sum,Finsupp.finsetSum_apply,
    selectorLowTranslationChannelRead_sum _ cutoff hc ell]
  simp only [Fintype.sum_prod_type]
  let T (i : Fin shiftsL) (j : Fin shiftsR) (channel : Finset (LowRunSite M)) :=
    selectorLowTranslationChannelRead (factors i j) cutoff ell channel
  let channels := lowRunChannels M cutoff
  change (∑ i : Fin shiftsL, ∑ j : Fin shiftsR, ∑ channel ∈ channels, T i j channel) =
    ∑ channel : ↥channels, ∑ i : Fin shiftsL, ∑ j : Fin shiftsR, T i j channel.val
  calc
    _ = ∑ i : Fin shiftsL, ∑ channel ∈ channels, ∑ j : Fin shiftsR, T i j channel := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
    _ = ∑ channel ∈ channels, ∑ i : Fin shiftsL, ∑ j : Fin shiftsR, T i j channel :=
      Finset.sum_comm
    _ = _ := (Finset.sum_coe_sort channels (fun channel => ∑ i : Fin shiftsL,
      ∑ j : Fin shiftsR, T i j channel)).symm

/-- Read both sides at one packed phase-copy key and multiply the matched
entries before summing. The side coordinate belongs to storage and
execution, but the product uses a common phase-copy coordinate. -/
noncomputable def selectorLowPairedPhaseRead {q : ℕ} [NeZero q]
    (sites cutoff channelSize : ℕ) (ell : ZMod q)
    (read : Bool → ℕ → ZMod q → ℤ) : ℤ :=
  ∑ degree ∈ Finset.range cutoff,
    if channelSize ≤ degree then
      lowRunResidualWeight sites degree cutoff *
        ∑ i ∈ Finset.range (degree-channelSize+1),
          ∑ u : ZMod q, read false i u * read true (degree-channelSize-i) (ell-u)
    else 0

open Classical in
/-- The existing packed phase-copy rank may be used directly when
dispatching the left and right reads. The read premises require only
the degrees that were materialized for this particular channel. -/
theorem selectorLowTranslationIncidence_packed {q M k shiftsL shiftsR copies : ℕ} [NeZero q]
    (factors : Fin shiftsL → Fin shiftsR → LowRunFactors (AddMonoidAlgebra ℤ (ZMod q)) M k)
    (cutoff : ℕ) (hc : cutoff ≤ Fintype.card (LowRunSite M)) (ell : ZMod q)
    (rank : (↥(lowRunChannels M cutoff)) × Fin shiftsL × Fin shiftsR ≃ Fin copies)
    (read : Fin copies → Bool → ℕ → ZMod q → ℤ)
    (hRead : ∀ (w : (↥(lowRunChannels M cutoff)) × Fin shiftsL × Fin shiftsR)
      (side : Bool) (i : ℕ) (u : ZMod q), i < cutoff-w.1.val.card →
      let f := factors w.2.1 w.2.2
      read (rank w) side i u =
        lowRunChannelObserve i u (lowRunChannelPolynomial side
          (if side then f.right else f.left) w.1.val)) :
    (∑ i : Fin shiftsL, ∑ j : Fin shiftsR, lowRunNumerator (factors i j) cutoff).coeff ell =
      ∑ c : Fin copies, selectorLowPairedPhaseRead (Fintype.card (LowRunSite M))
        cutoff (rank.symm c).1.val.card ell (read c) := by
  rw [selectorLowTranslationIncidence_sum factors cutoff hc ell]
  apply Fintype.sum_equiv rank
  intro w
  rw [Equiv.symm_apply_apply]
  unfold selectorLowTranslationChannelRead selectorLowPairedPhaseRead
  apply Finset.sum_congr rfl
  intro degree hd
  by_cases hCard : w.1.val.card ≤ degree
  · rw [if_pos hCard,if_pos hCard]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    have hi := Finset.mem_range.mp hi
    have hd := Finset.mem_range.mp hd
    have hf : i < cutoff-w.1.val.card := by omega
    have ht : degree-w.1.val.card-i < cutoff-w.1.val.card := by omega
    apply Finset.sum_congr rfl
    intro u _
    rw [hRead w false i u hf,hRead w true (degree-w.1.val.card-i) (ell-u) ht]
    rfl
  · rw [if_neg hCard,if_neg hCard]

end APSPResearch

end

/-! ### merged from `SelectorLowSparseSlotKey` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

theorem selectorLowPackedCoordinateLane_eq_sum (bit : ℕ → Bool) (dim : ℕ) :
    selectorLowPackedCoordinateLane bit dim =
      ∑ i : Fin dim, if bit i.val then 2^(dim-(i.val+1)) else 0 := by
  induction dim generalizing bit with
  | zero => simp [selectorLowPackedCoordinateLane,selectorKeyRank]
  | succ dim ih =>
    rw [selectorLowPackedCoordinateLane_cons,ih,Fin.sum_univ_succ]
    simp only [Fin.val_zero,Fin.val_succ]
    have h0 : dim+1-(0+1) = dim := by omega
    have hs (i : Fin dim) : dim+1-(i.val.succ+1) = dim-(i.val+1) := by omega
    simp only [h0,hs]

/-- The sparse inventory may list the slot's sites in any injective order. -/
theorem selectorLowSparseSlotKey_eq {dim count : ℕ} (site : Fin count ↪ Fin dim) :
    (∑ j : Fin count, 2^(dim-((site j).val+1))) =
      selectorLowPackedCoordinateLane (fun i => decide (∃ j, (site j).val=i)) dim := by
  rw [selectorLowPackedCoordinateLane_eq_sum]
  classical
  let weight (i : Fin dim) : ℕ := 2^(dim-(i.val+1))
  have hSet : (Finset.univ : Finset (Fin count)).map site =
      (Finset.univ : Finset (Fin dim)).filter (fun i => decide (∃ j, (site j).val=i.val)) := by
    ext i
    simp only [Finset.mem_map,Finset.mem_univ,true_and,Finset.mem_filter,decide_eq_true_eq]
    exact exists_congr (fun j => Fin.ext_iff)
  change (∑ j : Fin count, weight (site j)) =
    ∑ i : Fin dim, if decide (∃ j, (site j).val=i.val) then weight i else 0
  rw [← Finset.sum_map (Finset.univ : Finset (Fin count)) site weight,hSet,Finset.sum_filter]

/-- Sum the powers corresponding to the sparse position list. ABI
`[sites,count,dim,powers]`; all inputs remain unchanged. -/
def selectorLowSparseSlotKeyBody : Stmt :=
  .for 5 (v 1) (
    .set 6 (M (v 0 +' v 5)) ;;
    .set 4 (v 4 +' M (v 3 +' (v 2 -' k 1 -' v 6)))) ;;
  .set 0 (v 4)

def selectorLowSparseSlotKeyTime (count : ℕ) : ℕ := 45*count+20

theorem selectorLowSparseSlotKey_meets {lim : Limits} {P : Program}
    {d entry sites count dim powers : ℕ} {μ : ℕ → ℤ}
    (site : Fin count ↪ Fin dim)
    (he : P[entry]? = some selectorLowSparseSlotKeyBody)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hSmall : (1 : ℤ) ≤ lim.word)
    (hSites : sites+count ≤ lim.space) (hPowers : powers+dim ≤ lim.space)
    (hFit : ((2^dim : ℕ) : ℤ) ≤ lim.word)
    (hSitesRead : ∀ j : Fin count, μ (sites+j.val) = ((site j).val : ℤ))
    (hPower : ∀ j < dim, μ (powers+j) = ((2^j : ℕ) : ℤ)) :
    Meets lim P entry d [sites,count,dim,powers] μ (selectorLowSparseSlotKeyTime count)
      (fun ret out => ret = ((selectorLowPackedCoordinateLane
        (fun i => decide (∃ j, (site j).val=i)) dim : ℕ) : ℤ) ∧ out = μ) := by
  classical
  let pos (j : ℕ) := if hj : j < count then (site ⟨j,hj⟩).val else 0
  let weight (j : ℕ) : ℕ := 2^(dim-(pos j+1))
  let pref (j : ℕ) : ℕ := ∑ i ∈ Finset.range j, weight i
  let args (j : ℕ) (last : ℤ) : List ℤ := [sites,count,dim,powers,pref j,j,last]
  let Inv (j : ℕ) (σ : State) := ∃ (last : ℤ), σ = ⟨frame (args j last),μ⟩
  have hCountWord : (count : ℤ) ≤ lim.word := by omega
  have hDimWord : (dim : ℤ) ≤ lim.word := by omega
  have hFinal : pref count =
      selectorLowPackedCoordinateLane (fun i => decide (∃ j, (site j).val=i)) dim := by
    rw [← selectorLowSparseSlotKey_eq site]
    unfold pref
    rw [← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro i _
    simp [weight,pos,i.isLt]
  have hPref (j : ℕ) (hj : j≤count) : (pref j : ℤ) ≤ lim.word := by
    have hl : pref j ≤ pref count := by
      exact Finset.sum_le_sum_of_subset (Finset.range_mono hj)
    rw [hFinal] at hl
    exact (Int.ofNat_le.mpr (hl.trans (selectorLowPackedCoordinateLane_lt _ _).le)).trans hFit
  apply Meets.of_body he
  unfold selectorLowSparseSlotKeyBody selectorLowSparseSlotKeyTime
  refine Ends.pieceThen (T₁ := 45*count+10)
    (Ends.for (Q := Inv count) Inv count 35 ?_ ?_ ?_ ?_ hCountWord ?_) ?_ ?_
  · refine ⟨0,?_⟩
    rw [show args 0 0 = ([sites,count,dim,powers] : List ℤ) ++ [0,0,0] by simp [args,pref]]
    rw [update_frame_setLocal]
    congr 1
    change frame ([sites,count,dim,powers,0,0] : List ℤ) =
      frame (([sites,count,dim,powers,0,0] : List ℤ) ++ [0])
    exact (frame_append_zeros [sites,count,dim,powers,0,0] 1).symm
  · intro j σ hj _ hInv
    obtain ⟨last,rfl⟩ := hInv
    have hPos : pos j < dim := by simp [pos,hj]
    have hSite : μ (sites+j) = (pos j : ℤ) := by simpa [pos,hj] using hSitesRead ⟨j,hj⟩
    let exp := dim-(pos j+1)
    have hExp : exp < dim := by dsimp [exp]; omega
    have hExpZ : (dim : ℤ)-1-(pos j : ℤ) = (exp : ℤ) := by dsimp [exp]; omega
    have hAddr : ((sites : ℤ)+(j : ℤ)).toNat = sites+j := by omega
    have hPowerAddr : ((powers : ℤ)+(exp : ℤ)).toNat = powers+exp := by omega
    have hRead := hPower exp hExp
    have hPowWord : ((2^exp : ℕ) : ℤ) ≤ lim.word :=
      (Nat.cast_le.mpr (Nat.pow_le_pow_right (by decide) hExp.le)).trans hFit
    have hOld := hPref j hj.le
    have hNew := hPref (j+1) (by omega)
    have hStep : (pref (j+1) : ℤ) = (pref j : ℤ)+((2^exp : ℕ) : ℤ) := by
      exact_mod_cast (Finset.sum_range_succ weight j)
    have hAdd : (pref j : ℤ)+((2^exp : ℕ) : ℤ) ≤ lim.word := by rwa [← hStep]
    have hPowNonneg : (0 : ℤ) ≤ 2^exp := by positivity
    have hAddZ : (pref j : ℤ)+(2 : ℤ)^exp ≤ lim.word := by
      exact_mod_cast hAdd
    have hStepZ : (pref (j+1) : ℤ) = (pref j : ℤ)+(2 : ℤ)^exp := by
      exact_mod_cast hStep
    light_set (pos j : ℤ) using args,hAddr,hSite
    refine Ends.setTo (pref (j+1) : ℤ) ?_
      (by light_side [args,hExpZ,hPowerAddr,hRead,hStep,hStepZ]) (by light_time)
    refine ⟨rfl,(pos j : ℤ),?_⟩
    simp [args,update_frame_setLocal,setLocal]
  · intro σ _ h
    exact h
  · intro j σ _ _ h
    obtain ⟨last,rfl⟩ := h
    light_side [args]
  · simp only [Expr.cost]
    omega
  · intro σ h
    obtain ⟨last,rfl⟩ := h
    have hBound := hPref count le_rfl
    exact Ends.setTo (pref count : ℤ) ⟨by change (pref count : ℤ) = _; exact_mod_cast hFinal,rfl⟩
      (by light_side [args]) (by light_time)
  · light_time

/-- Flatten the selected window coordinates directly into the binary
key's ambient order. The finite bijection may be supplied by a sparse
subset visitor. -/
def selectorLowSparseSlotSites {k count : ℕ} {inside : Fin k ⊕ Fin k → Prop}
    {cap : ℕ} (slot : LowWindowCoordinate {i // inside i} cap)
    (enumerate : Fin count ≃ ↥slot.val) : Fin count ↪ Fin (k+k) :=
  enumerate.toEmbedding.trans
    ((Function.Embedding.subtype _).trans ((Function.Embedding.subtype _).trans
      finSumFinEquiv.toEmbedding))

theorem selectorLowSparseSlotSites_exact {k count : ℕ} (inside : Fin k ⊕ Fin k → Prop)
    [DecidablePred inside] (cap : ℕ) (group : LowWindowMixedGroup inside)
    (slot : LowWindowCoordinate {i // inside i} cap)
    (enumerate : Fin count ≃ ↥slot.val) (i : ℕ) :
    decide (∃ j, ((selectorLowSparseSlotSites slot enumerate) j).val=i) =
      (selectorLowPackedWindowSourceFields inside cap group slot i).2.1 := by
  by_cases hi : i < k+k
  · let coord := finSumFinEquiv.symm (⟨i,hi⟩ : Fin (k+k))
    have hc (j : Fin count) :
        ((selectorLowSparseSlotSites slot enumerate) j).val=i ↔
          ((enumerate j).val.val : Fin k ⊕ Fin k) = coord := by
      change (finSumFinEquiv (enumerate j).val.val : Fin (k+k)).val=i ↔ _
      constructor
      · intro h
        exact (finSumFinEquiv.symm_apply_eq).2 (Fin.ext h).symm |>.symm
      · intro h
        rw [h]
        exact congrArg Fin.val (finSumFinEquiv.apply_symm_apply (⟨i,hi⟩ : Fin (k+k)))
    by_cases hin : inside coord
    · have hm : (∃ j, (enumerate j).val.val = coord) ↔ (⟨coord,hin⟩ : {i // inside i}) ∈ slot.val := by
        constructor
        · rintro ⟨j,hj⟩
          have heq : (enumerate j).val = ⟨coord,hin⟩ := Subtype.ext hj
          exact heq ▸ (enumerate j).property
        · intro h
          obtain ⟨j,hj⟩ := enumerate.surjective ⟨⟨coord,hin⟩,h⟩
          exact ⟨j,congrArg (fun x : ↥slot.val => x.val.val) hj⟩
      have hPred := (exists_congr hc).trans hm
      simp [selectorLowPackedWindowSourceFields,selectorLowCoordinateWindowSource,hi,← show
        finSumFinEquiv.symm (⟨i,hi⟩ : Fin (k+k)) = coord from rfl,hin,hPred,coord]
    · have hn : ¬ ∃ j, ((selectorLowSparseSlotSites slot enumerate) j).val=i := by
        rintro ⟨j,hj⟩
        exact hin ((hc j).mp hj ▸ (enumerate j).val.property)
      have hin' : ¬ inside (finSumFinEquiv.symm (⟨i,hi⟩ : Fin (k+k))) := hin
      simp [selectorLowPackedWindowSourceFields,selectorLowCoordinateWindowSource,hi,hin',hn]
  · have hn : ¬ ∃ j, ((selectorLowSparseSlotSites slot enumerate) j).val=i := by
      rintro ⟨j,hj⟩
      exact hi (hj ▸ ((selectorLowSparseSlotSites slot enumerate) j).isLt)
    simp [selectorLowPackedWindowSourceFields,hi,hn]

/-- The streamed subset's key is exactly the second key required by the
packed low job source loader. -/
theorem selectorLowCanonicalSparseSlotKey_meets {lim : Limits} {P : Program}
    {d entry sites count k powers : ℕ} {μ : ℕ → ℤ}
    (inside : Fin k ⊕ Fin k → Prop) [DecidablePred inside] (cap : ℕ)
    (group : LowWindowMixedGroup inside)
    (slot : LowWindowCoordinate {i // inside i} cap) (enumerate : Fin count ≃ ↥slot.val)
    (he : P[entry]? = some selectorLowSparseSlotKeyBody)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hSmall : (1 : ℤ) ≤ lim.word)
    (hSites : sites+count ≤ lim.space) (hPowers : powers+(k+k) ≤ lim.space)
    (hFit : ((2^(k+k) : ℕ) : ℤ) ≤ lim.word)
    (hSitesRead : ∀ j : Fin count, μ (sites+j.val) = (((selectorLowSparseSlotSites slot enumerate) j).val : ℤ))
    (hPower : ∀ j < k+k, μ (powers+j) = ((2^j : ℕ) : ℤ)) :
    Meets lim P entry d [sites,count,((k+k : ℕ) : ℤ),powers] μ (selectorLowSparseSlotKeyTime count)
      (fun ret out => ret = (selectorLowPackedWindowSourceKeys inside cap group slot)[1]?.getD 0 ∧
        out = μ) := by
  refine (selectorLowSparseSlotKey_meets (selectorLowSparseSlotSites slot enumerate)
    he hSpace hSmall hSites hPowers hFit hSitesRead hPower).mono le_rfl ?_
  intro ret out h
  refine ⟨?_,h.2⟩
  have heq := funext (selectorLowSparseSlotSites_exact inside cap group slot enumerate)
  rw [h.1,heq]
  rfl

end APSPResearch

end

/-! ### merged from `SelectorLowMatchedScalarBudget` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

/-- Charge the contraction of the restored coefficient vectors once per
copy, including channel cardinality loads and calls to the inner dot. -/
theorem selectorLowMatchedScalarBatchTime_le (copies cutoff : ℕ) :
    selectorLowMatchedScalarBatchTime copies cutoff ≤
      105*copies*(cutoff+1)^2+25 := by
  have hCopy : selectorLowMatchedScalarCopyTime cutoff+80 ≤ 105*(cutoff+1)^2 := by
    unfold selectorLowMatchedScalarCopyTime selectorLowAntiDiagonalDotTime
    nlinarith only [Nat.zero_le cutoff, Nat.zero_le (cutoff*cutoff)]
  unfold selectorLowMatchedScalarBatchTime
  calc
    _ ≤ copies*(105*(cutoff+1)^2)+25 :=
      Nat.add_le_add_right (Nat.mul_le_mul_left copies hCopy) 25
    _ = _ := by ring

/-- Exactly one scalar job is charged to each copy and each cyclic residue. -/
theorem selectorLowMatchedScalarBatchTime_cyclic_le
    {q copies jobs : ℕ} [NeZero q] (rank : Fin copies × ZMod q ≃ Fin jobs)
    (cutoff : ℕ) :
    selectorLowMatchedScalarBatchTime jobs cutoff ≤
      105*(copies*q)*(cutoff+1)^2+25 := by
  have h := Fintype.card_congr rank
  rw [Fintype.card_prod,Fintype.card_fin,ZMod.card,Fintype.card_fin] at h
  rw [← h]
  exact selectorLowMatchedScalarBatchTime_le (copies*q) cutoff

/-- Total postprocessing for one folded low request, including both
preparation passes and the final contraction. -/
theorem selectorLowCyclicReadoutTime_le (copies q width : ℕ) (hq : 0 < q) :
    (copies*(40*q+140)+20)+(copies*(q*(120*width+215)+150)+20)+
      selectorLowMatchedScalarBatchTime (copies*q) width+65 ≤
      650*(copies*q)*(width+1)^2+130 := by
  have hW : width+1 ≤ (width+1)^2 := by nlinarith [Nat.zero_le width]
  have hOne : 1 ≤ (width+1)^2 := by nlinarith [Nat.zero_le width]
  have hCore : 40*q+140+(q*(120*width+215)+150) ≤ 545*q*(width+1)^2 := by
    have hBase : 40*q+140+(q*(120*width+215)+150) ≤ q*(120*width+545) := by
      calc
        _ = q*(120*width+255)+290 := by ring
        _ ≤ q*(120*width+255)+q*290 := by omega
        _ = _ := by ring
    have hLocal : 120*width+545 ≤ 545*(width+1)^2 := by
      nlinarith only [hW,hOne,Nat.zero_le width]
    exact hBase.trans ((Nat.mul_le_mul_left q hLocal).trans_eq (by ring))
  calc
    _ ≤ (copies*(40*q+140)+20)+(copies*(q*(120*width+215)+150)+20)+
      (105*(copies*q)*(width+1)^2+25)+65 := by
        gcongr
        exact selectorLowMatchedScalarBatchTime_le _ _
    _ = copies*(40*q+140+(q*(120*width+215)+150))+
      105*(copies*q)*(width+1)^2+130 := by ring
    _ ≤ copies*(545*q*(width+1)^2)+105*(copies*q)*(width+1)^2+130 :=
      by gcongr
    _ = _ := by ring

open Classical in
/-- Use the exact channel catalog and translation counts to charge the
entire request. The cyclic factor occurs once in the leading term. -/
theorem selectorLowCyclicReadoutTime_grid_le {M cutoff copies shiftsL shiftsR q : ℕ}
    (rank : (↥(lowRunChannels M cutoff)) × Fin shiftsL × Fin shiftsR ≃ Fin copies)
    (hq : 0 < q) :
    (copies*(40*q+140)+20)+(copies*(q*(120*cutoff+215)+150)+20)+
      selectorLowMatchedScalarBatchTime (copies*q) cutoff+65 ≤
      650*((lowRunChannels M cutoff).card*shiftsL*shiftsR*q)*(cutoff+1)^2+130 := by
  have h := Fintype.card_congr rank
  simp only [Fintype.card_prod,Fintype.card_coe,Fintype.card_fin] at h
  simp only [Nat.mul_assoc, h]
  simpa only [Nat.mul_assoc] using selectorLowCyclicReadoutTime_le copies q cutoff hq

end APSPResearch

end

/-! ### merged from `SelectorLowChannelWordBound` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Polynomial

private theorem selectorLowLinearFactor_coeff_abs_le (a b B : ℤ) (p : ℤ[X])
    (hB : 0 ≤ B) (hab : |a|+|b| ≤ 2)
    (hp : ∀ i, |p.coeff i| ≤ B) (i : ℕ) :
    |((C a+X*C b)*p).coeff i| ≤ 2*B := by
  rw [add_mul,coeff_add,coeff_C_mul,mul_assoc]
  cases i with
  | zero =>
    rw [coeff_X_mul_zero,add_zero,abs_mul]
    have ha : |a| ≤ 2 := by have := abs_nonneg b; omega
    exact mul_le_mul ha (hp _) (abs_nonneg _) (by norm_num)
  | succ i =>
    rw [coeff_X_mul,coeff_C_mul]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul]
    calc
      _ ≤ |a| * B + |b| * B := add_le_add
        (mul_le_mul_of_nonneg_left (hp _) (abs_nonneg _))
        (mul_le_mul_of_nonneg_left (hp _) (abs_nonneg _))
      _ = (|a|+|b|)*B := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hab hB

theorem selectorLowLinearProduct_coeff_abs_le {ι : Type*} [DecidableEq ι]
    (sites : Finset ι) (a b : ι → ℤ) (hab : ∀ i ∈ sites, |a i|+|b i| ≤ 2) (degree : ℕ) :
    |(∏ i ∈ sites, (C (a i)+X*C (b i))).coeff degree| ≤ (2 : ℤ)^sites.card := by
  induction sites using Finset.induction_on generalizing degree with
  | empty =>
    rw [Finset.prod_empty,Finset.card_empty,pow_zero,coeff_one]
    split <;> norm_num
  | @insert i sites hi ih =>
    rw [Finset.prod_insert hi,Finset.card_insert_of_notMem hi,pow_succ, mul_comm _ (2 : ℤ)]
    exact selectorLowLinearFactor_coeff_abs_le _ _ _ _ (by positivity)
      (hab _ (Finset.mem_insert_self ..))
      (fun d => ih (fun j hj => hab _ (Finset.mem_insert_of_mem hj)) d) degree

private def deltaInt {n : ℕ} (a i : Fin n) : ℤ := if i = a then 1 else 0

private def normalCoeffs (rare : Bool) (a : Fin 4) : ℤ × ℤ :=
  if rare then (deltaInt a 3,0) else
    (alignedNormalForm none (deltaInt a),deltaInt a 2)

private def oppositeCoeffs (rare : Bool) (a : Fin 3) : ℤ × ℤ :=
  if rare then (deltaInt a 2,0) else (alignedOppositeForm none (deltaInt a),0)

private theorem normalCoeffs_fit (rare : Bool) (a : Fin 4) :
    |(normalCoeffs rare a).1|+|(normalCoeffs rare a).2| ≤ 2 := by
  cases rare <;> fin_cases a <;> decide

private theorem oppositeCoeffs_fit (rare : Bool) (a : Fin 3) :
    |(oppositeCoeffs rare a).1|+|(oppositeCoeffs rare a).2| ≤ 2 := by
  cases rare <;> fin_cases a <;> decide

private theorem normalCoeffs_eq (rare : Bool) (a : Fin 4) :
    C (normalCoeffs rare a).1+X*C (normalCoeffs rare a).2 =
      alignedChannelNormal rare (deltaInt a) := by
  cases rare <;> simp [normalCoeffs,alignedChannelNormal,alignedChannelForms]

private theorem oppositeCoeffs_eq (rare : Bool) (a : Fin 3) :
    C (oppositeCoeffs rare a).1+X*C (oppositeCoeffs rare a).2 =
      alignedChannelOpposite rare (deltaInt a) := by
  cases rare <;> simp [oppositeCoeffs,alignedChannelOpposite,alignedChannelForms]

/-- The magnitude of a full-fold channel coefficient is bounded by
the raw operand magnitude times a fixed factor per inner site and word. -/
theorem selectorLowRunChannelCoeff_abs_le {M k : ℕ}
    (right : Bool) (operand : AlignedRawHalf M k → ℤ)
    (channel : Finset (LowRunSite M)) (degree : ℕ) (B : ℤ)
    (hOperand : ∀ a, |operand a| ≤ B) :
    |(lowRunChannelPolynomial right operand channel).coeff degree| ≤
      (Fintype.card (AlignedRawHalf M k) : ℤ)*B*2^(2*M) := by
  let swap : LowRunSite M → Bool := Sum.elim (fun _ => false) (fun _ => true)
  let coeffs (a : AlignedRawHalf M k) (i : LowRunSite M) :=
    if swap i = right then normalCoeffs (decide (i ∈ channel)) (a.1 (.inl (Sum.elim id id i)))
    else oppositeCoeffs (decide (i ∈ channel)) (a.2 (.inl (Sum.elim id id i)))
  let term (a : AlignedRawHalf M k) :=
    ∏ i : LowRunSite M, (C (coeffs a i).1+X*C (coeffs a i).2)
  have hPoly : lowRunChannelPolynomial right operand channel = ∑ a, C (operand a)*term a := by
    unfold lowRunChannelPolynomial
    apply Finset.sum_congr rfl
    intro a _
    congr 1
    apply Finset.prod_congr rfl
    intro i _
    change (if swap i = right then
      alignedChannelNormal (decide (i ∈ channel)) (deltaInt (a.1 (.inl (Sum.elim id id i))))
      else alignedChannelOpposite (decide (i ∈ channel)) (deltaInt (a.2 (.inl (Sum.elim id id i))))) = _
    by_cases h : swap i = right
    · simp only [if_pos h,term,coeffs,normalCoeffs_eq]
    · simp only [if_neg h,term,coeffs,oppositeCoeffs_eq]
  have hTerm (a : AlignedRawHalf M k) : |(term a).coeff degree| ≤ (2 : ℤ)^(2*M) := by
    have h := selectorLowLinearProduct_coeff_abs_le (Finset.univ : Finset (LowRunSite M))
      (fun i => (coeffs a i).1) (fun i => (coeffs a i).2)
      (fun i _ => by
        by_cases h : swap i = right
        · simp only [coeffs,if_pos h]; exact normalCoeffs_fit _ _
        · simp only [coeffs,if_neg h]; exact oppositeCoeffs_fit _ _) degree
    simpa [term,LowRunSite,Fintype.card_sum,two_mul] using h
  rw [hPoly]
  simp only [finsetSum_coeff,coeff_C_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _a : AlignedRawHalf M k, B*2^(2*M) := by
      apply Finset.sum_le_sum
      intro a _
      rw [abs_mul]
      exact mul_le_mul (hOperand a) (hTerm a) (abs_nonneg _) ((abs_nonneg _).trans (hOperand a))
    _ = _ := by simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]; ring

/-- Cropping only zeros entries of the globally indexed raw band. -/
theorem selectorWalshRegionalOperand_abs_le
    {M k : ℕ} {Region : Type*} (reverse : Bool)
    (good : Finset (WalshBandBlock M k))
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2))
    (Ξ : Matrix (Fin k) (Fin (M+k)) (ZMod 2))
    (band : WalshBandTransform ℤ M k) (run : ℤ)
    (regions : Finset Region) (sites : Region → Finset (Fin (M+k)))
    (normalCap oppositeCap : Region → ℕ) (B : ℤ) (hB : 0 ≤ B)
    (hBand : ∀ Q normal freq h, |band Q normal freq h| ≤ B)
    (w : WalshOperandWords (M+k)) :
    |walshRegionalCrop regions sites normalCap oppositeCap
        (fun v => walshGlobalOperand reverse good Γ Ξ band run v.1 v.2) w| ≤ (2 : ℤ)^(M+k)*B := by
  have hNonneg : 0 ≤ (2 : ℤ)^(M+k)*B := by positivity
  unfold walshRegionalCrop
  split
  · dsimp only
    unfold walshGlobalOperand
    split
    · have hRead : |walshGlobalRead reverse good Γ Ξ band w.1 w.2| ≤ B := by
        unfold walshGlobalRead
        split
        · dsimp only
          split
          · exact hBand _ _ _ _
          · simpa using hB
        · simpa using hB
      have hCard : (alignedNormalRare w.1).card ≤ M+k := by
        simpa using Finset.card_le_card (s := alignedNormalRare w.1)
          (Finset.subset_univ (alignedNormalRare w.1))
      rw [abs_mul,abs_pow,abs_of_nonneg (by norm_num : (0 : ℤ) ≤ 2)]
      exact mul_le_mul (pow_le_pow_right₀ (by norm_num) hCard) hRead (abs_nonneg _)
        (by positivity)
    · simpa using hNonneg
  · simpa using hNonneg

private theorem outerNormal_abs_le (label : Bool × Bool) (a : Fin 4) :
    |alignedNormalForm (some label) (deltaInt a)| ≤ (1 : ℤ) := by
  obtain ⟨x,y⟩ := label
  cases x <;> cases y <;> fin_cases a <;> decide

private theorem outerOpposite_abs_le (label : Bool × Bool) (a : Fin 3) :
    |alignedOppositeForm (some label) (deltaInt a)| ≤ (1 : ℤ) := by
  obtain ⟨x,y⟩ := label
  cases x <;> cases y <;> fin_cases a <;> decide

/-- The outer selector forms are signed bits on raw words. They do not
increase the bound inherited from the cropped and scaled band. -/
theorem selectorLowRunRawFactors_abs_le {M k : ℕ}
    (left right : (Fin (M+k) → Fin 4) → (Fin (M+k) → Fin 3) → ℤ)
    (QL QR : WalshBandBlock M k)
    (normalL normalR signsL signsR : Fin k → Bool) (B : ℤ)
    (hL : ∀ a b, |left a b| ≤ B) (hR : ∀ a b, |right a b| ≤ B) :
    let factors := lowRunRawFactors left right QL QR normalL normalR signsL signsR
    ∀ a, |factors.left a| ≤ B ∧ |factors.right a| ≤ B := by
  intro factors a
  have hProd (normal other sign otherSign : Fin k → Bool) :
      |(∏ j : Fin k, alignedNormalForm (some (normal j,sign j))
          (deltaInt (a.1 (.inr j)))) *
        ∏ j : Fin k, alignedOppositeForm (some (other j,otherSign j))
          (deltaInt (a.2 (.inr j)))| ≤ (1 : ℤ) := by
    rw [abs_mul]
    have hN : |∏ j : Fin k, alignedNormalForm (some (normal j,sign j))
        (deltaInt (a.1 (.inr j)))| ≤ (1 : ℤ) := by
      rw [Finset.abs_prod]
      simpa using Finset.prod_le_prod (s := Finset.univ) (fun _ _ => abs_nonneg _)
        (fun j _ => outerNormal_abs_le (normal j,sign j) (a.1 (.inr j)))
    have hO : |∏ j : Fin k, alignedOppositeForm (some (other j,otherSign j))
        (deltaInt (a.2 (.inr j)))| ≤ (1 : ℤ) := by
      rw [Finset.abs_prod]
      simpa using Finset.prod_le_prod (s := Finset.univ) (fun _ _ => abs_nonneg _)
        (fun j _ => outerOpposite_abs_le (other j,otherSign j) (a.2 (.inr j)))
    exact (mul_le_mul hN hO (abs_nonneg _) (by norm_num)).trans_eq (by norm_num)
  have hNonneg : 0 ≤ B := (abs_nonneg _).trans (hL (fun _ => 0) (fun _ => 0))
  constructor
  · dsimp only [factors,lowRunRawFactors]
    rw [abs_mul]
    exact (mul_le_mul (hL _ _) (hProd normalL normalR signsL signsR) (abs_nonneg _)
      hNonneg).trans_eq (mul_one B)
  · dsimp only [factors,lowRunRawFactors]
    rw [abs_mul]
    exact (mul_le_mul (hR _ _) (hProd normalR normalL signsR signsL) (abs_nonneg _)
      hNonneg).trans_eq (mul_one B)

/-- Translation is a permutation, and every mask gate either
preserves or zeros its input before the Walsh transform. -/
theorem selectorWalshMaskedTranslatedBand_abs_le {M k : ℕ}
    (band : WalshBandTransform ℤ M k) (s t : Fin M → ZMod 2)
    (keep : ((Fin M → Bool) × (Fin M → Bool)) → Bool) (B : ℕ)
    (hBand : ∀ Q n f h, |band Q n f h| ≤ (B : ℤ)) :
    ∀ Q n f h, |walshTransformBand (walshMaskBand (walshTranslatedBand band s t) keep) Q n f h| ≤
      ((2^k*B : ℕ) : ℤ) := by
  intro Q n f h
  unfold walshTransformBand
  apply walshCoefficient_abs_le
  intro a
  unfold walshMaskBand
  split
  · exact hBand _ _ _ _
  · simp

/-- The RAM's route-masked cache has the same magnitude ceiling as
the ordinary Walsh transform, regardless of which routes are present. -/
theorem selectorWalshCachedRegionalCatalogBand_abs_le {M k blocks : ℕ}
    (band : WalshBandTransform ℤ M k) (block : Fin blocks → WalshBandBlock M k)
    (slot : WalshBandBlock M k → Option (Fin blocks))
    (routesL routesR : Vector (Option ℕ) (2^M))
    (shiftsL shiftsR : List (Fin M → ZMod 2)) (i : Fin shiftsL.length) (j : Fin shiftsR.length)
    (B : ℕ) (hBand : ∀ Q n f h, |band Q n f h| ≤ (B : ℤ)) :
    ∀ Q n f h, |walshCachedRegionalCatalogBand band block slot routesL routesR shiftsL shiftsR i j Q n f h| ≤
      ((2^k*B : ℕ) : ℤ) := by
  intro Q n f h
  unfold walshCachedRegionalCatalogBand
  split
  · simp
  · simp only [alignedVector_get_ofFn,walshCachedRegionalOperandTable,Equiv.symm_apply_apply,
      walshOperandTable_get]
    exact selectorWalshMaskedTranslatedBand_abs_le band (shiftsL.get i) (shiftsR.get j)
      (walshCachedTranslationMask routesL routesR shiftsL shiftsR i j) B hBand _ _ _ _

/-- A closed coefficient ceiling for the full-fold regional readout,
expressed using only the original band magnitude and locator dimensions. -/
theorem selectorLowRegionalChannelCoeff_abs_le {M k blocks : ℕ} {Region : Type*}
    (good : Finset (WalshBandBlock M k))
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2))
    (Ξ : Matrix (Fin k) (Fin (M+k)) (ZMod 2))
    (left right : WalshBandTransform ℤ M k) (QL QR : WalshBandBlock M k)
    (block : Fin blocks → WalshBandBlock M k) (slot : WalshBandBlock M k → Option (Fin blocks))
    (routesL routesR : Vector (Option ℕ) (2^M))
    (shiftsL shiftsR : List (Fin M → ZMod 2)) (i : Fin shiftsL.length) (j : Fin shiftsR.length)
    (regions : Finset Region) (sites : Region → Finset (Fin (M+k))) (capL capR : Region → ℕ)
    (normalL normalR signsL signsR : Fin k → Bool) (run : ℤ)
    (B : ℕ) (hL : ∀ Q n f h, |left Q n f h| ≤ (B : ℤ))
    (hR : ∀ Q n f h, |right Q n f h| ≤ (B : ℤ))
    (channel : Finset (LowRunSite M)) (degree : ℕ) (phaseMasks : Bool := false) :
    let l := walshRegionalCrop regions sites capL capR (fun w =>
      walshGlobalOperand false (if phaseMasks then {QL} else good) Γ Ξ
        (walshCachedRegionalCatalogBand left block slot routesL routesR shiftsL shiftsR i j) run w.1 w.2)
    let r := walshRegionalCrop regions sites capR capL (fun w =>
      walshGlobalOperand true (if phaseMasks then {QR} else good) Γ Ξ
        (walshTransformBand (walshTranslatedBand right (shiftsL.get i) (shiftsR.get j))) run w.1 w.2)
    let factors := lowRunRawFactors (fun a b => l (a,b)) (fun a b => r (a,b))
      QL QR normalL normalR signsL signsR
    let bound := (12 : ℤ)^(M+k)*((2 : ℤ)^(M+k)*((2^k*B : ℕ) : ℤ))*2^(2*M)
    |(lowRunChannelPolynomial false factors.left channel).coeff degree| ≤ bound ∧
    |(lowRunChannelPolynomial true factors.right channel).coeff degree| ≤ bound := by
  intro l r factors bound
  have hBT : (0 : ℤ) ≤ ((2^k*B : ℕ) : ℤ) := by positivity
  have hl := selectorWalshCachedRegionalCatalogBand_abs_le left block slot routesL routesR
    shiftsL shiftsR i j B hL
  have hr (Q : WalshBandBlock M k) (n f : Fin k → Bool) (h : (Fin M → Bool) × (Fin M → Bool)) :
      |walshTransformBand (walshTranslatedBand right (shiftsL.get i) (shiftsR.get j)) Q n f h| ≤
        ((2^k*B : ℕ) : ℤ) := by
    unfold walshTransformBand
    exact walshCoefficient_abs_le _ f (fun a => hR _ _ _ _)
  have hf := selectorLowRunRawFactors_abs_le (fun a b => l (a,b)) (fun a b => r (a,b))
    QL QR normalL normalR signsL signsR ((2 : ℤ)^(M+k)*((2^k*B : ℕ) : ℤ))
    (fun a b => selectorWalshRegionalOperand_abs_le false (if phaseMasks then {QL} else good) Γ Ξ _ run _ _ _ _ _ hBT hl (a,b))
    (fun a b => selectorWalshRegionalOperand_abs_le true (if phaseMasks then {QR} else good) Γ Ξ _ run _ _ _ _ _ hBT hr (a,b))
  have hc : (Fintype.card (AlignedRawHalf M k) : ℤ) = (12 : ℤ)^(M+k) := by
    simp only [AlignedRawHalf,Fintype.card_prod,Fintype.card_fun,Fintype.card_sum,Fintype.card_fin]
    push_cast
    rw [← mul_pow]
    norm_num
  constructor
  · simpa only [bound,hc] using
      selectorLowRunChannelCoeff_abs_le false factors.left channel degree _ (fun a => (hf a).1)
  · simpa only [bound,hc] using
      selectorLowRunChannelCoeff_abs_le true factors.right channel degree _ (fun a => (hf a).2)

/-- The closed regional ceiling uses only linearly many bits in
the locator dimension and the original input word width. -/
theorem selectorLowRegionalChannelWord_le {M k B bits : ℕ}
    (hDim : M+k ≤ bits) (hBand : B ≤ 2^bits) :
    (12 : ℤ)^(M+k)*((2 : ℤ)^(M+k)*((2^k*B : ℕ) : ℤ))*2^(2*M) ≤
      (2 : ℤ)^(8*bits) := by
  have hBase : (12 : ℤ)^(M+k) ≤ (2 : ℤ)^(4*(M+k)) := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have hB : (B : ℤ) ≤ (2 : ℤ)^bits := by exact_mod_cast hBand
  push_cast
  calc
    _ ≤ (2 : ℤ)^(4*(M+k))*(2^(M+k)*(2^k*2^bits))*2^(2*M) := by gcongr
    _ = (2 : ℤ)^(4*(M+k)+(M+k)+k+bits+2*M) := by
      simp only [pow_add]
      ring
    _ ≤ (2 : ℤ)^(8*bits) := pow_le_pow_right₀ (by norm_num) (by omega)

/-- With logarithmic-size geometry and input words, the whole batch
satisfies the coefficient, weight, and accumulator word budgets at once. -/
theorem selectorLowRegionalBatchWord_le {M k inputBound jobs cutoff bits : ℕ}
    (hDim : M+k ≤ bits) (hInput : inputBound ≤ 2^bits)
    (hJobs : jobs ≤ 2^bits) (hCutoff : cutoff ≤ 2^bits) :
    let B := (12 : ℤ)^(M+k)*((2 : ℤ)^(M+k)*((2^k*inputBound : ℕ) : ℤ))*2^(2*M)
    let W := (2 : ℤ)^(2*M)
    B ≤ (2 : ℤ)^(21*bits) ∧ W ≤ (2 : ℤ)^(21*bits) ∧
      (cutoff : ℤ)*B^2 ≤ (2 : ℤ)^(21*bits) ∧
      (cutoff : ℤ)^2*W*B^2 ≤ (2 : ℤ)^(21*bits) ∧
      (jobs : ℤ)*((cutoff : ℤ)^2*W*B^2) ≤ (2 : ℤ)^(21*bits) := by
  intro B W
  have hB : B ≤ (2 : ℤ)^(8*bits) := selectorLowRegionalChannelWord_le hDim hInput
  have hB0 : 0 ≤ B := by dsimp only [B]; positivity
  have hW : W ≤ (2 : ℤ)^(2*bits) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hC : (cutoff : ℤ) ≤ (2 : ℤ)^bits := by exact_mod_cast hCutoff
  have hJ : (jobs : ℤ) ≤ (2 : ℤ)^bits := by exact_mod_cast hJobs
  refine ⟨hB.trans (pow_le_pow_right₀ (by norm_num) (by omega)),
    hW.trans (pow_le_pow_right₀ (by norm_num) (by omega)),?_,?_,?_⟩
  · calc
      _ ≤ (2 : ℤ)^bits*((2 : ℤ)^(8*bits))^2 := by gcongr
      _ ≤ (2 : ℤ)^(21*bits) := by
        rw [← pow_mul,← pow_add]
        exact pow_le_pow_right₀ (by norm_num) (by omega)
  · calc
      _ ≤ ((2 : ℤ)^bits)^2*(2 : ℤ)^(2*bits)*((2 : ℤ)^(8*bits))^2 := by gcongr
      _ ≤ (2 : ℤ)^(21*bits) := by
        simp only [← pow_mul,← pow_add]
        exact pow_le_pow_right₀ (by norm_num) (by omega)
  · calc
      _ ≤ (2 : ℤ)^bits*(((2 : ℤ)^bits)^2*(2 : ℤ)^(2*bits)*((2 : ℤ)^(8*bits))^2) := by gcongr
      _ = (2 : ℤ)^(21*bits) := by
        simp only [← pow_mul,← pow_add]
        congr 1
        omega

end APSPResearch

end

/-! ### merged from `SelectorLowFoldedReadoutBudget` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light.Filter2 APSP.PriceCertificate Filter

/-- The full-fold scheduled cutoff keeps degrees at most floor(2 M v). -/
def selectorLowFullFoldCutoff (M : ℕ) : ℕ :=
  2*M*8024864471460624/10^17+1

theorem selectorLowFullFoldCutoff_legal {M : ℕ} (hM : 0 < M) :
    let t := selectorLowFullFoldCutoff M
    0 < t ∧ t-1 ≤ M ∧ t ≤ 2*M ∧
      ((t-1 : ℕ) : ℝ)/(2*M : ℕ) ≤ (8024864471460624/10^17 : ℝ) := by
  intro t
  let z := 2*M*8024864471460624/10^17
  have hZ : z*(10^17) ≤ 2*M*8024864471460624 := Nat.div_mul_le_self _ _
  have hT : t = z+1 := rfl
  have hZM : z ≤ M := by
    norm_num at hZ
    omega
  have hF : ((z : ℕ) : ℝ)*10^17 ≤ 2*(M : ℝ)*8024864471460624 := by exact_mod_cast hZ
  have hPos : (0 : ℝ) < ((2*M : ℕ) : ℝ) := by exact_mod_cast (show 0 < 2*M by omega)
  refine ⟨by omega,by omega,by omega,(div_le_iff₀ hPos).mpr ?_⟩
  rw [show t-1 = z by omega]
  push_cast
  nlinarith only [hF]

/-- This is the charge of both executed preparation passes and the
matched contraction for one endpoint request. -/
def selectorLowWitnessReadoutTime (copies q width : ℕ) : ℕ :=
  (copies*(40*q+140)+20)+(copies*(q*(120*width+215)+150)+20)+
    selectorLowMatchedScalarBatchTime (copies*q) width+65

open Classical in
theorem selectorLowFoldedReadout_gridFuel_le
    {g L : ℕ} (hg : 0 < g) (hL : 1 ≤ L) (hMiddle : 1000*g ≤ 3*L)
    (good : Finset (WalshBandBlock (1000*g) (9107*g)))
    (Γ : Matrix (Fin (1000*g)) (Fin (1000*g+9107*g)) (ZMod 2))
    (hGood : ∀ Q ∈ good, goodRestriction (binaryLocatorIndex (1000*g) (9107*g) Q) Γ = true) :
    let M := 1000*g
    let k := 9107*g
    let cutoff := selectorLowFullFoldCutoff M
    let shifts := walshTranslationList good Γ (M/2) (2*M+k+1)
    let channels := (lowRunChannels M cutoff).card
    selectorLowWitnessReadoutTime (channels*shifts.length^2) 1 cutoff ≤
      200000000*(channels+1)*L^4 := by
  intro M k cutoff shifts channels
  have hT := (selectorLowFullFoldCutoff_legal (M := M) (by dsimp [M]; omega)).2.1
  have hCut : cutoff+1 ≤ 5*L := by change cutoff-1 ≤ M at hT; dsimp only [M] at *; omega
  have hBits : 2*M+k+1 ≤ 36*L := by dsimp [M,k]; omega
  have hShifts : shifts.length^2 ≤ 9*(36*L)^2 :=
    (walshTranslationPairCount_canonical_half good Γ hGood).1.trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hBits _))
  have hWord := selectorLowCyclicReadoutTime_le (channels*shifts.length^2) 1 cutoff (by decide)
  have hPoly : 650*(channels*shifts.length^2)*(cutoff+1)^2 ≤
      650*(channels*(9*(36*L)^2))*(5*L)^2 := by gcongr
  have hOne : 1 ≤ L^4 := Nat.one_le_pow _ _ hL
  calc
    _ ≤ 650*(channels*shifts.length^2)*(cutoff+1)^2+130 := by
      simpa only [selectorLowWitnessReadoutTime,Nat.mul_one] using hWord
    _ ≤ 650*(channels*(9*(36*L)^2))*(5*L)^2+130 := Nat.add_le_add_right hPoly _
    _ = 189540000*channels*L^4+130 := by ring
    _ ≤ _ := by nlinarith only [hOne, Nat.zero_le (channels*L^4)]

open Classical in
/-- Charge one folded readout per scheduled endpoint, after substituting
both the exact translation list and the binary channel entropy. -/
theorem selectorLowFoldedReadout_gridRate_le
    {g n requests : ℕ} (hg : 0 < g) (hn : 2 ≤ n)
    (hMiddle : 1000*g ≤ 3*(Nat.log 2 n+1))
    (good : Finset (WalshBandBlock (1000*g) (9107*g)))
    (Γ : Matrix (Fin (1000*g)) (Fin (1000*g+9107*g)) (ZMod 2))
    (hGood : ∀ Q ∈ good, goodRestriction (binaryLocatorIndex (1000*g) (9107*g) Q) Γ = true)
    (A C phase poolCharge : ℝ) (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hDim : (4 : ℝ)^(1000*g) ≤ A*(n : ℝ)^(fullFoldWitnessBlockExponent+phase))
    (hRequests : (requests : ℝ) ≤ C*(n : ℝ)^(3-fullFoldWitnessBlockExponent-poolCharge)) :
    let ψ := binomialEntropy 1 (8024864471460624/10^17)
    let M := 1000*g
    let cutoff := selectorLowFullFoldCutoff M
    let shifts := walshTranslationList good Γ (M/2) (2*M+9107*g+1)
    let copies := (lowRunChannels M cutoff).card*shifts.length^2
    ((requests*selectorLowWitnessReadoutTime copies 1 cutoff : ℕ) : ℝ) ≤
      (1000000000*C*(2/Real.log 2)^5*A^ψ)*
        (n : ℝ)^((3-fullFoldWitnessBlockExponent-poolCharge)+(fullFoldWitnessBlockExponent+phase)*ψ)*
        (Real.log n)^5 := by
  intro ψ M cutoff shifts copies
  let L := Nat.log 2 n+1
  let c := (lowRunChannels M cutoff).card
  let e := fullFoldWitnessBlockExponent+phase
  let b := 3-fullFoldWitnessBlockExponent-poolCharge
  have hL : 1 ≤ L := by unfold L; omega
  have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hcut := selectorLowFullFoldCutoff_legal (M := M) (by dsimp [M]; omega)
  obtain ⟨ht,htM,_,hr⟩ := hcut
  have hCut : cutoff+1 ≤ 5*L := by change cutoff-1 ≤ M at htM; dsimp only [M] at *; omega
  have hψ : 0 ≤ ψ := by
    unfold ψ binomialEntropy
    simp only [div_one,one_mul]
    apply div_nonneg _ (Real.log_nonneg (by norm_num))
    have h := Real.binEntropy_nonneg (p := (8024864471460624/10^17 : ℝ)) (by norm_num) (by norm_num)
    simpa only [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub,Real.negMulLog,
      neg_mul,sub_eq_add_neg] using h
  have hChan := selectorLowChannels_le_entropyRate M cutoff
    (8024864471460624/10^17) ht htM (by norm_num) hr
  have hFour : (2 : ℝ)^(2*M : ℕ) = 4^M := by rw [pow_mul]; norm_num
  rw [hFour] at hChan
  change (c : ℝ) ≤ (cutoff : ℝ)*((4 : ℝ)^M)^ψ at hChan
  have hOne : 1 ≤ ((4 : ℝ)^M)^ψ := Real.one_le_rpow (one_le_pow₀ (by norm_num)) hψ
  have hChan' : (c : ℝ)+1 ≤ (5*(L : ℝ))*A^ψ*(n : ℝ)^(e*ψ) := by
    calc
      _ ≤ ((cutoff : ℝ)+1)*((4 : ℝ)^M)^ψ := by
        nlinarith only [hChan,hOne]
      _ ≤ (5*(L : ℝ))*(A*(n : ℝ)^e)^ψ := by
        have h := Real.rpow_le_rpow (by positivity : 0 ≤ (4 : ℝ)^M) hDim hψ
        exact mul_le_mul (by exact_mod_cast hCut) h (by positivity) (by positivity)
      _ = _ := by rw [Real.mul_rpow hA (by positivity),Real.rpow_mul hnR.le]; ring
  have hLLog : (L : ℝ) ≤ 2/Real.log 2*Real.log n := by
    have h := equalityStageBudget_log_le (degree := 1) hn (show n ≤ n^1 by simp)
    norm_num [L] at h ⊢
    exact h
  have hFuel : (selectorLowWitnessReadoutTime copies 1 cutoff : ℝ) ≤
      200000000*((c : ℝ)+1)*(L : ℝ)^4 := by
    exact_mod_cast selectorLowFoldedReadout_gridFuel_le hg hL hMiddle good Γ hGood
  rw [Nat.cast_mul]
  calc
    _ ≤ (C*(n : ℝ)^b)*(200000000*((c : ℝ)+1)*(L : ℝ)^4) := by
      exact mul_le_mul hRequests hFuel (by positivity) (by positivity)
    _ ≤ (C*(n : ℝ)^b)*(200000000*(5*(L : ℝ)*A^ψ*(n : ℝ)^(e*ψ))*(L : ℝ)^4) := by
      gcongr
    _ = (1000000000*C*A^ψ)*(n : ℝ)^(b+e*ψ)*(L : ℝ)^5 := by
      rw [Real.rpow_add hnR]
      ring
    _ ≤ (1000000000*C*A^ψ)*(n : ℝ)^(b+e*ψ)*(2/Real.log 2*Real.log n)^5 := by
      gcongr
    _ = _ := by rw [mul_pow]; ring

open Classical in
/-- The full-fold trial uses period one. The exact translated readout for
all block-major requests fits ledger entry 8, with arbitrary positive
eventual slack even when the prime-pool gap bit count grows logarithmically. -/
theorem selectorLowFoldedReadout_witnessFuel_le
    (poolCutoff slots : ℕ) (hCut : 2 ≤ poolCutoff)
    (gapScale δ : ℝ) (hGapScale : 0 ≤ gapScale) (hδ : 0 < δ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
      ∀ (x : OracleInst) (hp : 0 < x.p) (index gapBits requests : ℕ) (factors : List ℕ),
        x.n = n → 1 < x.p → x.s = fullFoldWitnessBlock n →
        1 ≤ gapBits → (gapBits : ℝ) ≤ gapScale*Real.log n →
        x.p ≤ factors.prod → factors.length ≤ fullFoldWitnessPrimeRounds →
        (∀ p ∈ factors, p ∈ foldedPrimePoolList
          (foldedPrimePoolStart poolCutoff gapBits (fullFoldWitnessBlock n) fullFoldWitnessPrimeRounds)) →
        requests ≤ walshNativeBlockCount n (fullFoldWitnessBlock n)*n*n*slots →
        let phase := fullFoldWitnessBlockExponent*(factors.length : ℝ)/fullFoldWitnessPrimeRounds
        let g := selectorPhysicalBandCount (oracleUnitPackedLayout x index hp).middleBits 1000
        let M := 1000*g
        let k := 9107*g
        let cutoff := selectorLowFullFoldCutoff M
        ∀ (good : Finset (WalshBandBlock M k)) (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2)),
          (∀ Q ∈ good, goodRestriction (binaryLocatorIndex M k Q) Γ = true) →
          let shifts := walshTranslationList good Γ (M/2) (2*M+k+1)
          let copies := (lowRunChannels M cutoff).card*shifts.length^2
          ((requests*selectorLowWitnessReadoutTime copies 1 cutoff : ℕ) : ℝ) ≤
            K*(n : ℝ)^(3-(savedFullFoldPhaseSavings phase).get
              ⟨8,by simp [savedFullFoldPhaseSavings]⟩+δ) := by
  let R := fullFoldWitnessPrimeRounds
  let E := min δ 1
  let P : ℝ := 2*(4 : ℝ)^1000*(4*poolCutoff+144*gapScale)^R
  let K : ℝ := 1000000000*(2*slots)*(2/Real.log 2)^5
  have hK : 0 ≤ K := by unfold K; positivity
  have hP : 0 ≤ P := by unfold P; positivity
  have hE : 0 < E := lt_min hδ zero_lt_one
  have hLittle := ((isLittleO_log_rpow_rpow_atTop ((R+5 : ℕ) : ℝ) hE).const_mul_left P).eventuallyLE
  have hLog := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually hLittle
  have hLogOne := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (Real.tendsto_log_atTop.eventually_ge_atTop 1)
  refine ⟨K,hK,?_⟩
  filter_upwards [hLog,hLogOne,eventually_ge_atTop (2 : ℕ)] with n hSmall hLogPos hn
  intro x hp index gapBits requests factors hx hp' hs hGap hGapLog hProd hLen hPool hCount
    phase g M k cutoff good Γ hGood shifts copies
  have hn1 : 1 ≤ n := by omega
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hn0 := zero_lt_one.trans_le hnR
  let A : ℝ := (4*poolCutoff+144*gapBits)^R
  let B : ℝ := 2*(4 : ℝ)^1000*A
  let ψ := binomialEntropy 1 (8024864471460624/10^17)
  have hA : 0 ≤ A := by unfold A; positivity
  have hB : 1 ≤ B := by
    have hCut' : (2 : ℝ) ≤ poolCutoff := by exact_mod_cast hCut
    have hBase : (1 : ℝ) ≤ 4*poolCutoff+144*gapBits := by
      linarith only [hCut', Nat.cast_nonneg (α := ℝ) gapBits]
    have hAP : 1 ≤ A := one_le_pow₀ hBase
    have hFour : (1 : ℝ) ≤ 4^1000 := one_le_pow₀ (by norm_num)
    calc
      1 ≤ (4 : ℝ)^1000*A := by
        simpa only [one_mul] using mul_le_mul hFour hAP (by positivity) (by positivity)
      _ ≤ B := by
        change (4 : ℝ)^1000*A ≤ 2*(4 : ℝ)^1000*A
        rw [mul_assoc]
        exact le_mul_of_one_le_left (by positivity) (by norm_num)
  have hTape : 4*(poolCutoff : ℝ)+144*gapBits ≤ (4*poolCutoff+144*gapScale)*Real.log n := by
    have h := mul_le_mul_of_nonneg_left hLogPos (show (0 : ℝ) ≤ 4*poolCutoff by positivity)
    linarith only [h,hGapLog]
  have hPref : B ≤ P*(Real.log n)^R := by
    calc
      _ ≤ (2*(4 : ℝ)^1000)*(((4*poolCutoff+144*gapScale)*Real.log n)^R) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hTape _) (by positivity)
      _ = _ := by rw [mul_pow]; simp only [P,mul_assoc]
  have hReserve : P*(Real.log n)^(R+5) ≤ (n : ℝ)^E := by
    have hPos : 0 ≤ (n : ℝ)^E := by positivity
    exact (le_abs_self _).trans (by
      simpa only [Real.rpow_natCast,Real.norm_eq_abs,abs_of_nonneg hPos] using hSmall)
  have hLarge : B ≤ n := by
    calc
      _ ≤ P*(Real.log n)^R := hPref
      _ ≤ P*(Real.log n)^(R+5) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hLogPos (by omega)) hP
      _ ≤ (n : ℝ)^E := hReserve
      _ ≤ n := by
        have h := Real.rpow_le_rpow_of_exponent_le hnR (min_le_right δ 1)
        simpa only [Real.rpow_one] using h
  have hUpper : (x.p : ℝ) ≤ A*(n : ℝ)^phase := by
    obtain ⟨_,hf⟩ := oracleWalshWitnessModulus_fixedPrefactor hn1 hCut hGap factors hLen hPool
    exact (by exact_mod_cast hProd : (x.p : ℝ) ≤ factors.prod).trans hf
  have hPhase0 : 0 ≤ phase := by unfold phase fullFoldWitnessBlockExponent; positivity
  have hPhase : phase ≤ fullFoldWitnessBlockExponent := by
    apply (div_le_iff₀ (by norm_num [fullFoldWitnessPrimeRounds] :
      (0 : ℝ) < fullFoldWitnessPrimeRounds)).mpr
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hLen)
      (by unfold fullFoldWitnessBlockExponent; positivity)
  have hs' : x.s = fullFoldWitnessBlock x.n := by simpa only [hx] using hs
  have hn' : 1 ≤ x.n := by simpa only [hx] using hn1
  have hUpper' : (x.p : ℝ) ≤ A*(x.n : ℝ)^phase := by simpa only [hx] using hUpper
  have hLarge' : 2*(4 : ℝ)^1000*A ≤ x.n := by simpa only [hx] using hLarge
  have hBit := selectorPhysicalGrid_witnessBits_le (index := index) hp hn' hs' phase A hA hUpper' hPhase hLarge'
  change M ≤ Nat.log 2 x.n+1 at hBit
  have hM : M ≤ 3*(Nat.log 2 n+1) := by rw [hx] at hBit; omega
  have hs0 : 0 < x.s := by rw [hs]; exact (fullFoldWitnessBlock_bounds hn1).2.2.1
  have hRaw : 0 < (oracleUnitPackedLayout x index hp).middleBits := by
    change 0 < Nat.clog 4 (x.s*x.p)
    apply (Nat.lt_clog_iff_pow_lt (by decide : 1 < 4)).mpr
    simpa using hp'.trans_le (by simpa using Nat.mul_le_mul_right x.p hs0)
  have hg : 0 < g := by
    have hh := (selectorPhysicalBandCount_pad
      (N := (oracleUnitPackedLayout x index hp).middleBits) (by decide : 0 < 1000)).1
    change (oracleUnitPackedLayout x index hp).middleBits ≤ g*1000 at hh
    omega
  have hVolume := selectorPhysicalGrid_witnessVolume_le (index := index) hp hn' hs'
    phase A hA hUpper'
  change (4 : ℝ)^M ≤ B*(x.n : ℝ)^(fullFoldWitnessBlockExponent+phase) at hVolume
  rw [hx] at hVolume
  have hRequests : (requests : ℝ) ≤ (2*(slots : ℝ))*(n : ℝ)^(3-fullFoldWitnessBlockExponent-0) := by
    rw [sub_zero]
    calc
      _ ≤ ((walshNativeBlockCount n (fullFoldWitnessBlock n)*n*n*slots : ℕ) : ℝ) := by exact_mod_cast hCount
      _ ≤ (2*(n : ℝ)^(3-fullFoldWitnessBlockExponent))*slots := by
        rw [Nat.cast_mul]
        apply mul_le_mul_of_nonneg_right (selectorWitnessBlockMajorRequests_le hn1) (by positivity)
      _ = _ := by ring
  have hRun := selectorLowFoldedReadout_gridRate_le hg hn hM good Γ hGood B (2*slots) phase 0
    (zero_le_one.trans hB) (by positivity) hVolume hRequests
  let rate := (3-fullFoldWitnessBlockExponent-0)+(fullFoldWitnessBlockExponent+phase)*ψ
  have hψ : ψ ≤ 1 := by
    simpa only [ψ,Rat.cast_div,Rat.cast_pow,Rat.cast_ofNat] using
      savedFullFoldLowEntropy_upper.le.trans (by norm_num : (40305471/10^8 : ℝ) ≤ 1)
  have hPower : B^ψ*(Real.log n)^5 ≤ (n : ℝ)^δ := by
    calc
      _ ≤ B*(Real.log n)^5 := by
        exact mul_le_mul_of_nonneg_right
          (by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hB hψ) (by positivity)
      _ ≤ (P*(Real.log n)^R)*(Real.log n)^5 :=
        mul_le_mul_of_nonneg_right hPref (by positivity)
      _ = P*(Real.log n)^(R+5) := by rw [pow_add,mul_assoc]
      _ ≤ (n : ℝ)^E := hReserve
      _ ≤ (n : ℝ)^δ := Real.rpow_le_rpow_of_exponent_le hnR (min_le_left δ 1)
  have hRate := selectorLowChannelRate_le_saved phase 0 hPhase0
  change rate ≤ _ at hRate
  calc
    _ ≤ ((K*(n : ℝ)^rate)*(B^ψ*(Real.log n)^5)) := by
      refine hRun.trans_eq ?_
      unfold K
      ring
    _ ≤ (K*(n : ℝ)^rate)*(n : ℝ)^δ := mul_le_mul_of_nonneg_left hPower (by positivity)
    _ = K*(n : ℝ)^(rate+δ) := by rw [Real.rpow_add hn0 rate δ]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hnR (by linarith only [hRate])) hK

/-- Taking half of the certified reserve for the readout's logarithms
still leaves the whole prime-pool exponent and positive slack. -/
theorem selectorLowFoldedReadout_savedRate_le (phase : ℝ)
    (hphase : 0 ≤ phase) (hcap : phase ≤ fullFoldWitnessBlockExponent) :
    3-(savedFullFoldPhaseSavings phase).get ⟨8,by simp [savedFullFoldPhaseSavings]⟩+
      1/(2*10^12) ≤
      29913519478954/10^13-fullFoldWitnessBlockExponent/fullFoldWitnessPrimeRounds := by
  have hcap' : phase ≤ ((4460277595135337/10^17 : ℚ) : ℝ) := by
    norm_num [fullFoldWitnessBlockExponent] at hcap ⊢
    exact hcap
  have hMember : (savedFullFoldPhaseSavings phase).get ⟨8,by simp [savedFullFoldPhaseSavings]⟩ ∈
      savedFullFoldPhaseSavings phase := List.get_mem _ _
  have h := savedFullFoldPhaseSavings_lower phase hphase hcap' _ hMember
  norm_num [fullFoldWitnessBlockExponent,fullFoldWitnessPrimeRounds] at h ⊢
  linarith

open Classical in
/-- The canonical full-fold readout satisfies its word budgets using
the actual channel and translation catalogs. -/
theorem selectorLowFoldedReadout_witnessWord_le
    {g : ℕ} (hg : 0 < g) (inputBits inputBound : ℕ) (hInput : inputBound ≤ 2^inputBits)
    (good : Finset (WalshBandBlock (1000*g) (9107*g)))
    (Γ : Matrix (Fin (1000*g)) (Fin (1000*g+9107*g)) (ZMod 2))
    (hGood : ∀ Q ∈ good, goodRestriction (binaryLocatorIndex (1000*g) (9107*g) Q) Γ = true) :
    let M := 1000*g
    let k := 9107*g
    let cutoff := selectorLowFullFoldCutoff M
    let shifts := walshTranslationList good Γ (M/2) (2*M+k+1)
    let jobs := (lowRunChannels M cutoff).card*shifts.length^2
    let bits := 8*(M+k+1)+inputBits
    let B := (12 : ℤ)^(M+k)*((2 : ℤ)^(M+k)*((2^k*inputBound : ℕ) : ℤ))*2^(2*M)
    let W := (2 : ℤ)^(2*M)
    B ≤ (2 : ℤ)^(21*bits) ∧ W ≤ (2 : ℤ)^(21*bits) ∧
      (cutoff : ℤ)*B^2 ≤ (2 : ℤ)^(21*bits) ∧
      (cutoff : ℤ)^2*W*B^2 ≤ (2 : ℤ)^(21*bits) ∧
      (jobs : ℤ)*((cutoff : ℤ)^2*W*B^2) ≤ (2 : ℤ)^(21*bits) := by
  intro M k cutoff shifts jobs bits B W
  have hM : 0 < M := by dsimp [M]; omega
  have hCut := (selectorLowFullFoldCutoff_legal (M := M) hM).2.2.1
  change cutoff ≤ 2*M at hCut
  have hChan : (lowRunChannels M cutoff).card ≤ 2^(2*M) := by
    unfold lowRunChannels
    calc
      _ ≤ ((Finset.univ : Finset (LowRunSite M)).powerset).card := Finset.card_filter_le _ _
      _ = 2^(2*M) := by simp [LowRunSite,Fintype.card_sum,two_mul]
  have hShift : shifts.length^2 ≤ 9*(2*M+k+1)^2 :=
    (walshTranslationPairCount_canonical_half good Γ hGood).1
  have hScale : 2*M+k+1 ≤ 2^(2*M+k+1) := Nat.lt_two_pow_self.le
  have hJobs : jobs ≤ 2^bits := by
    calc
      jobs ≤ 2^(2*M)*(9*(2*M+k+1)^2) := Nat.mul_le_mul hChan hShift
      _ ≤ 2^(2*M)*(2^4*(2^(2*M+k+1))^2) := by gcongr; norm_num
      _ = 2^(2*M+(4+(2*M+k+1)*2)) := by simp only [← pow_mul,← pow_add]
      _ ≤ 2^bits := Nat.pow_le_pow_right (by decide) (by dsimp [bits]; omega)
  exact selectorLowRegionalBatchWord_le
    (show M+k ≤ bits by dsimp [bits]; omega)
    (hInput.trans (Nat.pow_le_pow_right (by decide) (by dsimp [bits]; omega)))
    hJobs (hCut.trans (Nat.lt_two_pow_self.le.trans
      (Nat.pow_le_pow_right (by decide) (by dsimp [bits]; omega))))

end APSPResearch

end

/-! ### merged from `SelectorHighProductGlobalBits` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Filter APSP.PriceCertificate

/-- Splitting quotient work off the rectangular product preserves exact
multiplicity even when several rows read the same physical coefficient. -/
theorem selectorHighProduct_split {w : ℕ} {G T : Type*}
    (groups : Finset G) (tiles : G → Finset T) (job : G → T → SelectorTileScheduledJob w)
    (leftFuel rightFuel : G → T → ℕ) (qBits : ℕ)
    (hBits : ∀ g ∈ groups, ∀ t ∈ tiles g, (job g t).d.bits ≤ qBits) :
    (∑ g ∈ groups, ∑ t ∈ tiles g, (job g t).productFuel (leftFuel g t) (rightFuel g t)) ≤
      (∑ g ∈ groups, ∑ t ∈ tiles g,
        let J := job g t
        J.descriptorFuel+leftFuel g t+rightFuel g t+J.p.runtimeCoreFuel J.h J.F+101) +
      (16*qBits+52)*(∑ g ∈ groups, ∑ t ∈ tiles g, (job g t).b.count) := by
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro g hg
  apply Finset.sum_le_sum
  intro t ht
  have h := (job g t).productFuel_le (leftFuel g t) (rightFuel g t)
  calc
    _ ≤ _ := h
    _ = (job g t).descriptorFuel+leftFuel g t+rightFuel g t+
        (job g t).p.runtimeCoreFuel (job g t).h (job g t).F+101+
        (16*(job g t).d.bits+52)*(job g t).b.count := by ring
    _ ≤ _ := by gcongr; exact hBits g hg t ht

/-- A materialized row is charged to a route incidence and job column.
Injectivity is on physical rows, so repeated coefficient addresses still
count separately. -/
theorem selectorScheduledRowCount_le {w total incidences columns : ℕ}
    (jobs : ℕ → SelectorTileScheduledJob w)
    (assign : SelectorScheduledRow (total := total) jobs → Fin incidences × Fin columns)
    (hAssign : Function.Injective assign) :
    (∑ j ∈ Finset.range total, (jobs j).b.count) ≤ incidences*columns := by
  have hc := Fintype.card_le_of_injective assign hAssign
  rw [← Fin.sum_univ_eq_sum_range]
  simpa only [SelectorScheduledRow, Fintype.card_sigma, Fintype.card_prod, Fintype.card_fin,
    Fin.sum_univ_eq_sum_range] using hc

/-- A single logarithmic bound on all quotient widths is enough. Charging
one unit per materialized route row accounts for duplicates without any
need to enlarge the rectangular output shape. -/
theorem selectorHighProductGlobalReadFuel_le (degree : ℕ) (C δ : ℝ)
    (_hC : 0 ≤ C) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ (bits rows : ℕ) (rate : ℝ),
      bits ≤ degree*(Nat.log 2 n+1) →
      (rows : ℝ) ≤ C*(n : ℝ)^rate →
      (((16*bits+52)*rows : ℕ) : ℝ) ≤
        ((16*(degree : ℝ)+52)*C*(2/Real.log 2))*(n : ℝ)^(rate+δ) := by
  have hlog := (isLittleO_log_rpow_rpow_atTop 1 hδ).eventuallyLE
  have hlogNat := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually hlog
  filter_upwards [hlogNat,eventually_ge_atTop (2 : ℕ)] with n hnsmall hn
  intro bits rows rate hbits hrows
  let L := Nat.log 2 n+1
  have hLone : 1 ≤ L := by unfold L; omega
  have hpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hsmall : Real.log n ≤ (n : ℝ)^δ :=
    (le_abs_self _).trans (by simpa [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hpos.le _)] using hnsmall)
  have hlogLevel := equalityStageBudget_log_le (degree := 1) hn (show n ≤ n^1 by simp)
  have hL : (L : ℝ) ≤ 2/Real.log 2*Real.log n := by norm_num [L] at hlogLevel ⊢; exact hlogLevel
  have hl : (L : ℝ) ≤ (2/Real.log 2)*(n : ℝ)^δ :=
    hL.trans (mul_le_mul_of_nonneg_left hsmall (by positivity))
  have hb : 16*bits+52 ≤ (16*degree+52)*L := by
    have hbase : 52 ≤ 52*L := by simpa using Nat.mul_le_mul_left 52 hLone
    change bits ≤ degree*L at hbits
    rw [Nat.add_mul, Nat.mul_assoc]
    omega
  calc
    _ ≤ (16*(degree : ℝ)+52)*(L : ℝ)*rows := by exact_mod_cast Nat.mul_le_mul_right rows hb
    _ ≤ (16*(degree : ℝ)+52)*((2/Real.log 2)*(n : ℝ)^δ)*(C*(n : ℝ)^rate) := by gcongr
    _ = _ := by rw [Real.rpow_add hpos]; ring

theorem selectorHighProductGlobalReadFuel_saved (degree : ℕ) (C : ℝ) (hC : 0 ≤ C) :
    ∀ᶠ n : ℕ in atTop, ∀ (bits rows : ℕ) (phase localRate : ℝ),
      0 ≤ phase → localRate ≤ savedHighSparseReadBudget →
      bits ≤ degree*(Nat.log 2 n+1) →
      (rows : ℝ) ≤ C*(n : ℝ)^(savedHighSparseIncidenceExponent phase localRate) →
      (((16*bits+52)*rows : ℕ) : ℝ) ≤
        ((16*(degree : ℝ)+52)*C*(2/Real.log 2))*(n : ℝ)^(savedHighSparsePerTrialReadExponent phase) := by
  filter_upwards [selectorHighProductGlobalReadFuel_le degree C (1/10^13) hC (by norm_num),
    eventually_ge_atTop (1 : ℕ)] with n hbound hn
  intro bits rows phase localRate hphase hRate hbits hrows
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hRate' := savedHighSparseIncidenceExponent_le_read phase localRate (1/10^13) hphase hRate le_rfl
  exact (hbound bits rows _ hbits hrows).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hnR hRate') (by positivity))

/-- Price the rank-powered part of an actual tiled schedule. Selected
rows may share output locations and all quotient widths may be global. -/
theorem selectorHighProductCoreGroupedFuel_le {w : ℕ} {G : Type} {T : Type*}
    (i k j rank : ℕ) (a b W Z δ : ℝ)
    (hk : 1 < k) (hZ : 0 ≤ Z) (hδ : 0 < δ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hW : 0 ≤ W)
    (hs : 0 ≤ W-b-1) (hr : 0 ≤ W-b-a)
    (hLeft : i*k ≤ rank) (hRight : k*j ≤ rank)
    (hOut : i*j ≤ rank) (hRank : (rank : ℝ) ≤ (k : ℝ)^W) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (groups : Finset G) (tiles : G → Finset T)
      (rows inner : G → ℕ) (jobs maxInner : ℕ) (D B R U : ℝ),
      1 ≤ D → 0 < maxInner → (maxInner : ℝ) ≤ D^Z →
      (∀ g ∈ groups, 0 < inner g ∧ inner g ≤ maxInner) →
      D^(Z*b) ≤ jobs → (jobs : ℝ) ≤ D^U →
      (∑ g ∈ groups, (inner g : ℝ)) ≤ D^B →
      (∑ g ∈ groups, (rows g : ℝ)) ≤ D^R →
      (∀ g ∈ groups, (tiles g).card ≤
        (rows g ⌈/⌉ ⌊(inner g : ℝ)^a⌋₊)*(jobs ⌈/⌉ ⌊(inner g : ℝ)^b⌋₊)) →
      ∀ (job : G → T → SelectorTileScheduledJob w) (leftFuel rightFuel : G → T → ℕ),
      (∀ g ∈ groups, ∀ t ∈ tiles g,
        let J := job g t
        J.p.rows = i ∧ J.p.inner = k ∧ J.p.cols = j ∧ J.p.rank = rank ∧
        J.p.depth = (Nat.log k (inner g)).succ ∧
        leftFuel g t ≤ selectorTensorMapGenerateTime i k J.p.depth+565*(i^J.p.depth*k^J.p.depth)+140 ∧
        rightFuel g t ≤ selectorTensorMapGenerateTime k j J.p.depth+565*(k^J.p.depth*j^J.p.depth)+140) →
      (∑ g ∈ groups, ∑ t ∈ tiles g, let J := job g t
        ((J.descriptorFuel+leftFuel g t+rightFuel g t+J.p.runtimeCoreFuel J.h J.F+101 : ℕ) : ℝ)) ≤
        C*(D^(U+B+Z*(W-b-1)+δ)+D^(U+R+Z*(W-b-a)+δ)) := by
  let K := selectorHighProductExtra i k j rank 0
  obtain ⟨A,hA,hCoeff⟩ := selectorArenaPreparedMachineCoeff_le_rpow i k j rank K Z δ hk hZ hδ
  let F := 46*A*(k : ℝ)^W
  have hF : 0 ≤ F := by unfold F; positivity
  refine ⟨8*F,by positivity,?_⟩
  intro groups tiles rows inner jobs maxInner D B R U hD hmaxPos hmaxCap hInner
    hjobs hJobsUpper hBases hRequests hTiles job leftFuel rightFuel hJob
  have hDpos : 0 < D := zero_lt_one.trans_le hD
  let fuel (g : G) : ℕ := ⌊F*D^δ*(inner g : ℝ)^W⌋₊
  have hRealF (g : G) : 0 ≤ F*D^δ*(inner g : ℝ)^W := by positivity
  have hFuel (g : G) : (fuel g : ℝ) ≤ (F*D^δ)*(inner g : ℝ)^W :=
    Nat.floor_le (hRealF g)
  have hSize (g : G) (hg : g ∈ groups) : (inner g : ℝ) ≤ D^Z :=
    (by exact_mod_cast (hInner g hg).2 : (inner g : ℝ) ≤ maxInner).trans hmaxCap
  let cost (g : G) (t : T) : ℕ := let J := job g t
    J.descriptorFuel+leftFuel g t+rightFuel g t+J.p.runtimeCoreFuel J.h J.F+101
  have hCap (g : G) (hg : g ∈ groups) (t : T) (ht : t ∈ tiles g) : cost g t ≤ fuel g := by
    let J := job g t
    obtain ⟨hi,hk',hj,hRank',hDepth,hPackL,hPackR⟩ := hJob g hg t ht
    change J.p.rows = i at hi
    change J.p.inner = k at hk'
    change J.p.cols = j at hj
    change J.p.rank = rank at hRank'
    change J.p.depth = (Nat.log k (inner g)).succ at hDepth
    have hLeft' : J.p.rows*J.p.inner ≤ J.p.rank := by simpa only [hi,hk',hRank'] using hLeft
    have hRight' : J.p.inner*J.p.cols ≤ J.p.rank := by simpa only [hk',hj,hRank'] using hRight
    have hOut' : J.p.rows*J.p.cols ≤ J.p.rank := by simpa only [hi,hj,hRank'] using hOut
    have hRankRate : (J.p.rank : ℝ) ≤ (J.p.inner : ℝ)^W := by simpa only [hRank',hk'] using hRank
    have hBound := J.productCoreFuel_logRate (leftFuel g t) (rightFuel g t) W
      (by simpa only [hk'] using hDepth) (hInner g hg).1 hLeft' hRight' hOut' hW hRankRate
      (by simpa only [hi,hk'] using hPackL) (by simpa only [hk',hj] using hPackR)
    rw [hi,hk',hj,hRank',hDepth] at hBound
    have hMono := selectorArenaPreparedMachineCoeff_mono i k j rank K
      (Nat.succ_le_succ (Nat.log_mono_right (b := k) (hInner g hg).2))
    have hOne := hCoeff D maxInner hD hmaxPos hmaxCap
    have hRate : (cost g t : ℝ) ≤ F*D^δ*(inner g : ℝ)^W := calc
      _ ≤ _ := hBound
      _ ≤ 46*(A*D^δ)*(k : ℝ)^W*(inner g : ℝ)^W := by
        gcongr
        exact (Nat.cast_le.mpr hMono).trans hOne
      _ = _ := by unfold F; ring
    exact (Nat.le_floor_iff (hRealF g)).mpr hRate
  have hsum : (∑ g ∈ groups, ∑ t ∈ tiles g, (cost g t : ℝ)) ≤
      ∑ g ∈ groups, (((rows g ⌈/⌉ ⌊(inner g : ℝ)^a⌋₊)*
        (jobs ⌈/⌉ ⌊(inner g : ℝ)^b⌋₊)*fuel g : ℕ) : ℝ) := by
    apply Finset.sum_le_sum
    intro g hg
    calc
      _ ≤ ∑ _t ∈ tiles g, (fuel g : ℝ) :=
        Finset.sum_le_sum fun t ht => by exact_mod_cast hCap g hg t ht
      _ = ((tiles g).card : ℝ)*(fuel g : ℝ) := by simp
      _ ≤ _ := by exact_mod_cast Nat.mul_le_mul_right (fuel g) (hTiles g hg)
  have hwork := selectorGroupedTileWork_le_schedule groups rows inner fuel jobs a b W
    (F*D^δ) D Z B R ha hb (by positivity) hDpos hs hr
    (fun g hg => (hInner g hg).1) hSize hjobs (fun g _ => hFuel g) hBases hRequests
  change (∑ g ∈ groups, ∑ t ∈ tiles g, (cost g t : ℝ)) ≤ _
  calc
    _ ≤ _ := hsum.trans hwork
    _ ≤ 8*(F*D^δ)*D^U*(D^(B+Z*(W-b-1))+D^(R+Z*(W-b-a))) := by gcongr
    _ = _ := by
      rw [Real.rpow_add hDpos (U+B+Z*(W-b-1)) δ,
        Real.rpow_add hDpos (U+R+Z*(W-b-a)) δ]
      rw [show U+B+Z*(W-b-1) = U+(B+Z*(W-b-1)) by ring,
        show U+R+Z*(W-b-a) = U+(R+Z*(W-b-a)) by ring]
      rw [Real.rpow_add hDpos U,Real.rpow_add hDpos U]
      ring

/-- Exact quotient work for the dispatch table is paid by authenticated
route-incidence/job-column cardinality. The budget must control their
product, since each live physical row is decoded and scattered. -/
theorem selectorScheduledGlobalReadFuel_saved (degree : ℕ) (C : ℝ) (hC : 0 ≤ C) :
    ∀ᶠ n : ℕ in atTop, ∀ (w total incidences columns qBits : ℕ)
      (jobs : ℕ → SelectorTileScheduledJob w)
      (assign : SelectorScheduledRow (total := total) jobs → Fin incidences × Fin columns)
      (phase localRate : ℝ),
      Function.Injective assign →
      0 ≤ phase → localRate ≤ savedHighSparseReadBudget →
      (∀ j < total, (jobs j).d.bits ≤ qBits) →
      qBits ≤ degree*(Nat.log 2 n+1) →
      ((incidences*columns : ℕ) : ℝ) ≤ C*(n : ℝ)^(savedHighSparseIncidenceExponent phase localRate) →
      (∑ j ∈ Finset.range total, (((16*(jobs j).d.bits+52)*(jobs j).b.count : ℕ) : ℝ)) ≤
        ((16*(degree : ℝ)+52)*C*(2/Real.log 2))*(n : ℝ)^(savedHighSparsePerTrialReadExponent phase) := by
  filter_upwards [selectorHighProductGlobalReadFuel_saved degree C hC] with n hbudget
  intro w total incidences columns qBits jobs assign phase localRate
    hAssign hphase hRate hBits hqBits hcount
  have hCard := selectorScheduledRowCount_le jobs assign hAssign
  have hCount : ((∑ j ∈ Finset.range total, (jobs j).b.count : ℕ) : ℝ) ≤
      C*(n : ℝ)^(savedHighSparseIncidenceExponent phase localRate) :=
    (Nat.cast_le.mpr hCard).trans hcount
  have hSum : (∑ j ∈ Finset.range total, (16*(jobs j).d.bits+52)*(jobs j).b.count) ≤
      (16*qBits+52)*(∑ j ∈ Finset.range total, (jobs j).b.count) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j hj
    have hbit := hBits j (Finset.mem_range.mp hj)
    gcongr
  refine (show _ ≤ (((16*qBits+52)*(∑ j ∈ Finset.range total, (jobs j).b.count) : ℕ) : ℝ) by
    exact_mod_cast hSum).trans ?_
  exact hbudget qBits _ phase localRate hphase hRate hqBits hCount

end APSPResearch

end

/-! ### merged from `SelectorCompiledJobPreparation` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Compiler

/-- The compiled preparation sweep reaches the raw entry with every
scheduled job's actual operands and descriptors authenticated in its
machine heap. The proof carries the unused preparation budget forward. -/
theorem selectorCompiledJobPreparation_reserved
    {w : ℕ} (S : Setting w) {depth stack pos dEntry pJob total ptr ids ctx t : ℕ}
    (jobs : ℕ → SelectorTileScheduledJob w) (row work : ℕ → ℕ)
    (mem : ℕ → ℤ) (initial : ℤ → BitVec w) (Stable : (ℕ → ℤ) → Prop)
    (he : S.P[dEntry]? = some (selectorVisitBucketsBody pJob))
    (hStart : Start S depth (selectorVisitBucketsBody pJob)
      ⟨frame [total,ptr,ids,ctx],mem⟩ pos stack initial)
    (hInit : Stable mem)
    (hPtr : ∀ μ, Stable μ → ∀ j ≤ total, μ (ptr+j) = (j : ℤ))
    (hPtrEnd : ptr+total+1 ≤ S.lim.space) (hIdsEnd : ids+total ≤ S.lim.space)
    (hSpace : (S.lim.space : ℤ) ≤ S.lim.word) (hDepth : depth < S.lim.depth)
    (hStep : ∀ j < total, ∀ μ, Stable μ →
      Meets S.lim S.P pJob (depth+1) [ctx,j,((ids+j : ℕ) : ℤ),1] μ (work j) (fun _ out =>
        Stable out ∧ (jobs j).LightPrepared S.lim out (row j) ∧
        ∀ i < j, ∀ z, (jobs i).LightPreparedCell (row i) z → out z = μ z)) :
    let T := (∑ j ∈ Finset.range total, (work j+80))+10
    ∃ (mid : ℤ → BitVec w) (out : State) (slack : ℕ),
      slack ≤ stepsPerStep S.disp*T ∧ Stable out.mem ∧ Framed S.toSizes out stack mid ∧
      (∀ j < total, (jobs j).Prepared mid (row j)) ∧
      EndStatement.exec S.code (t+stepsPerStep S.disp*T) pos initial =
        EndStatement.exec S.code (t+slack) (pos+(selectorVisitBucketsBody pJob).size S.F) mid := by
  obtain ⟨body,hBody,hEnds⟩ :=
    selectorLightJobPipeline_visit_meets jobs row work Stable he hInit hPtr hPtrEnd hIdsEnd hSpace hDepth hStep
  rw [he] at hBody
  cases hBody
  obtain ⟨mid,out,slack,hSlack,⟨hStable,hReady⟩,hFrame,hExec⟩ :=
    oracleCompiledPrefix_reserved (t := t) S hStart hEnds
  exact ⟨mid,out,slack,hSlack,hStable,hFrame,fun j hj => (hReady j hj).raw hFrame,hExec⟩

end APSPResearch

end

-- ported by pkg/scripts/port.py

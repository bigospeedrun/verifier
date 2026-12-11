import Submission.M33
import Submission.M37
import Submission.M4
import Submission.M40
import Submission.M41
import Submission.M42
import Submission.M43
import Submission.M44
import Submission.M6

set_option autoImplicit true
set_option maxHeartbeats 800000

/-! ### merged from `OracleWalshRankRun` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

/-- The compact support array already proves that the operand value is one
at each stored rank. Sum the Walsh signs by indexed reads. -/
def oracleWalshRankRunBody : Stmt :=
  .set 3 (k 0) ;;
  .for 4 (v 2)
    (.set 5 (M (v 0 +' v 4)) ;;
      .set 3 (v 3 +' M (v 1 +' v 5))) ;;
  .set 0 (v 3)

def oracleWalshRankRunTime (len : ℕ) : ℕ := 38*len+20

theorem oracleWalshRankRun_meets
    {lim : Limits} {P : Program} {d entry support signs len capacity : ℕ} {μ : ℕ → ℤ}
    (rank : ℕ → ℕ) (sign : ℕ → ℤ)
    (hentry : P[entry]? = some oracleWalshRankRunBody)
    (hsupport : support+len ≤ lim.space) (hsigns : signs+capacity ≤ lim.space)
    (hspace : (lim.space : ℤ) ≤ lim.word)
    (hranks : ∀ i < len, rank i < capacity ∧ μ (support+i) = (rank i : ℤ))
    (hread : ∀ r < capacity, μ (signs+r) = sign r ∧ |sign r| ≤ 1) :
    Meets lim P entry d [support,signs,len] μ (oracleWalshRankRunTime len) (fun ret mem =>
      ret = ∑ i ∈ Finset.range len, sign (rank i) ∧ mem = μ) := by
  apply Meets.of_body hentry
  let acc (j : ℕ) := ∑ i ∈ Finset.range j, sign (rank i)
  have hacc (j : ℕ) (hj : j ≤ len) : |acc j| ≤ (j : ℤ) := calc
    _ ≤ ∑ i ∈ Finset.range j, |sign (rank i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ Finset.range j, (1 : ℤ) := Finset.sum_le_sum (fun i hi => by
      have hi' := (Finset.mem_range.mp hi).trans_le hj
      exact (hread (rank i) (hranks i hi').1).2)
    _ = _ := by simp
  let Inv (j : ℕ) (σ : State) : Prop :=
    ∃ scratch : ℤ, σ = ⟨frame [support,signs,len,acc j,j,scratch],μ⟩
  have hlen : (len : ℤ) ≤ lim.word := by omega
  unfold oracleWalshRankRunBody oracleWalshRankRunTime
  light_set (0 : ℤ)
  have hloop : Ends lim P d (.for 4 (v 2)
      (.set 5 (M (v 0 +' v 4)) ;; .set 3 (v 3 +' M (v 1 +' v 5))))
      ⟨frame [support,signs,len,0],μ⟩ (38*len+6) (Inv len) := by
    refine Ends.for Inv len 30 ?_ ?_ ?_ ?_ hlen ?_
    · refine ⟨0,?_⟩
      simpa [acc,update_frame_setLocal] using congrArg (fun loc => State.mk loc μ)
        (frame_append_zeros [↑support,↑signs,↑len,(0 : ℤ),0] 1).symm
    · intro j σ hj _ hInv
      obtain ⟨scratch,rfl⟩ := hInv
      obtain ⟨hr,hrank⟩ := hranks j hj
      obtain ⟨hSign,hs⟩ := hread _ hr
      have hs' := abs_le.mp hs
      have ha := abs_le.mp (hacc j (by omega))
      have han := abs_le.mp (hacc (j+1) (by omega))
      have hnext : acc (j+1) = acc j+sign (rank j) := Finset.sum_range_succ _ _
      have hrankz : μ ((support : ℤ)+(j : ℤ)).toNat = (rank j : ℤ) := by
        rw [show ((support : ℤ)+(j : ℤ)).toNat = support+j by omega]
        exact hrank
      have hSignz : μ ((signs : ℤ)+(rank j : ℤ)).toNat = sign (rank j) := by
        rw [show ((signs : ℤ)+(rank j : ℤ)).toNat = signs+rank j by omega]
        exact hSign
      light_set (rank j : ℤ) using hrankz, Nat.cast_add
      light_set (acc (j+1)) using hSignz,hnext,Nat.cast_add
      refine ⟨rfl,(rank j : ℤ),?_⟩
      simp [update_frame_setLocal,setLocal,Nat.cast_add]
    · intro σ _ h
      exact h
    · rintro j σ _ _ ⟨scratch,rfl⟩
      light_side
    · simp [Expr.cost]; omega
  refine Ends.pieceThen hloop ?_ (by light_time)
  rintro σ ⟨scratch,rfl⟩
  have ha := abs_le.mp (hacc len le_rfl)
  light_set (acc len)
  exact ⟨rfl,rfl⟩

/-- A duplicate-free compact support represents a whole Walsh coefficient.
The sign table can be shared by all requests for this frequency. -/
theorem oracleWalshRankRun_coefficient_meets
    {lim : Limits} {P : Program} {d entry support signs len k : ℕ} {μ : ℕ → ℤ}
    (position : Fin len ↪ (Fin k → Bool)) (rank : ℕ → ℕ)
    (freq : Fin k → Bool) (source : (Fin k → Bool) → ℤ)
    (hentry : P[entry]? = some oracleWalshRankRunBody)
    (hsupport : support+len ≤ lim.space) (hsigns : signs+2^k ≤ lim.space)
    (hspace : (lim.space : ℤ) ≤ lim.word)
    (hrank : ∀ i : Fin len, rank i.val = (walshWordIndex k (position i)).val ∧
      μ (support+i.val) = (rank i.val : ℤ))
    (hsign : ∀ i : Fin (2^k), μ (signs+i.val) = binaryWalsh ((walshWordIndex k).symm i) freq)
    (hsource : ∀ a, source a = if a ∈ Finset.univ.map position then 1 else 0) :
    Meets lim P entry d [support,signs,len] μ (oracleWalshRankRunTime len) (fun ret mem =>
      ret = ∑ a, binaryWalsh a freq * source a ∧ mem = μ) := by
  let sign (i : ℕ) : ℤ := if hi : i < 2^k then binaryWalsh ((walshWordIndex k).symm ⟨i,hi⟩) freq else 0
  have hsign' (i : ℕ) (hi : i < 2^k) : μ (signs+i) = sign i ∧ |sign i| ≤ 1 := by
    rw [show sign i = _ from dif_pos hi]
    refine ⟨hsign ⟨i,hi⟩,?_⟩
    unfold binaryWalsh
    rw [Finset.abs_prod]
    simp only [abs_ite,abs_neg,abs_one,ite_self,Finset.prod_const_one,le_refl]
  have hrank' (i : ℕ) (hi : i < len) : rank i < 2^k ∧ μ (support+i) = (rank i : ℤ) := by
    obtain ⟨h₁,h₂⟩ := hrank ⟨i,hi⟩
    exact ⟨h₁ ▸ (walshWordIndex k (position ⟨i,hi⟩)).isLt,h₂⟩
  refine (oracleWalshRankRun_meets rank sign hentry hsupport hsigns hspace hrank' hsign').mono le_rfl ?_
  intro ret mem hpost
  refine ⟨hpost.1.trans ?_,hpost.2⟩
  simp only [hsource,mul_ite,mul_one,mul_zero,← Finset.sum_filter,Finset.filter_mem_eq_inter,
    Finset.univ_inter]
  rw [← Fin.sum_univ_eq_sum_range (fun j => sign (rank j)),Finset.sum_map]
  apply Finset.sum_congr rfl
  intro i _
  have hr := (hrank i).1
  change sign (rank i.val) = binaryWalsh (position i) freq
  rw [hr]
  simp [sign]

/-- The prefix counts of live rows are exactly the consecutive compact
array addresses, even when zero-size rows intervene. -/
theorem oracleCompactLiveRow {size : ℕ → ℕ} (hone : ∀ i, size i ≤ 1) (rows j : ℕ) :
    j < ∑ i ∈ Finset.range rows, size i ↔
      ∃ row < rows, size row = 1 ∧ j = ∑ i ∈ Finset.range row, size i := by
  induction rows with
  | zero => simp
  | succ rows ih =>
    rw [Finset.sum_range_succ]
    constructor
    · intro hj
      by_cases h : j < ∑ i ∈ Finset.range rows, size i
      · obtain ⟨r,hr,hs,he⟩ := ih.mp h
        exact ⟨r,by omega,hs,he⟩
      · have hs := hone rows
        exact ⟨rows,by omega,by omega,by omega⟩
    · rintro ⟨r,hr,hs,he⟩
      by_cases h : r < rows
      · have hk := ih.mpr ⟨r,h,hs,he⟩
        omega
      · have hr' : r=rows := by omega
        subst r
        omega

private theorem oracleCompactPrefix_injective {size : ℕ → ℕ} {i j : ℕ}
    (hi : size i = 1) (hj : size j = 1)
    (eq : (∑ r ∈ Finset.range i, size r) = ∑ r ∈ Finset.range j, size r) : i = j := by
  rcases lt_trichotomy i j with h | h | h
  · have hle : ∑ r ∈ Finset.range (i+1), size r ≤ ∑ r ∈ Finset.range j, size r :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_subset_range.mpr (by omega)) (fun _ _ _ => Nat.zero_le _)
    rw [Finset.sum_range_succ] at hle
    omega
  · exact h
  · have hle : ∑ r ∈ Finset.range (j+1), size r ≤ ∑ r ∈ Finset.range i, size r :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_subset_range.mpr (by omega)) (fun _ _ _ => Nat.zero_le _)
    rw [Finset.sum_range_succ] at hle
    omega

/-- The generator's prefix address map has no holes and no repeated live row.
This reindexing applies to BC and AC because each emits at most one rank per
row when the modulus is at least the digit side. -/
noncomputable def oracleCompactLiveEquiv (size : ℕ → ℕ) (rows : ℕ) (hone : ∀ i, size i ≤ 1) :
    {row : Fin rows // size row.val = 1} ≃ Fin (∑ i ∈ Finset.range rows, size i) :=
  Equiv.ofBijective
    (fun row => ⟨∑ i ∈ Finset.range row.val.val, size i,
      (oracleCompactLiveRow hone rows _).2 ⟨row.val.val,row.val.isLt,row.property,rfl⟩⟩)
    ⟨fun a b h => Subtype.ext (Fin.ext (oracleCompactPrefix_injective
      a.property b.property (congrArg Fin.val h))),
      fun j => by
        obtain ⟨r,hr,hs,he⟩ := (oracleCompactLiveRow hone rows j.val).1 j.isLt
        exact ⟨⟨⟨r,hr⟩,hs⟩,Fin.ext he.symm⟩⟩

open Light.Filter2 in
/-- Consume the compact ABI of either sparse row emitter. The source
certificate states which packed coordinates are live. The sign lookup
then requires no expansion into per-term residue triples. -/
theorem oracleWalshRankRun_rows_meets
    {x : OracleInst} {index : ℕ} {lim : Limits} {P : Program} {d entry support signs : ℕ}
    (layout : OraclePackedLayout x index) (seed : ℕ → ℕ)
    (freq : Fin layout.outerBits → Bool)
    (source : (Fin layout.outerBits → Bool) → ℤ) {μ : ℕ → ℤ}
    (hp : 0 < x.p) (hone : ∀ i, oracleSparseDigitCount layout.side x.p (seed i) ≤ 1)
    (hentry : P[entry]? = some oracleWalshRankRunBody)
    (hsigns : signs+2^layout.outerBits ≤ lim.space)
    (hspace : (lim.space : ℤ) ≤ lim.word)
    (hsign : ∀ i : Fin (2^layout.outerBits),
      μ (signs+i.val) = binaryWalsh ((walshWordIndex layout.outerBits).symm i) freq)
    (hsource : ∀ a, source a = if ∃ row : Fin x.n, ∃ digit : Fin layout.side,
      oracleSparseDigitCount layout.side x.p (seed row.val) = 1 ∧
      digit.val = seed row.val ∧ a = layout.outerEmbed (row,digit) then 1 else 0)
    (hsupport : support+(∑ i ∈ Finset.range x.n, oracleSparseDigitCount layout.side x.p (seed i)) ≤ lim.space)
    (hread : ∀ row < x.n, ∀ j < oracleSparseDigitCount layout.side x.p (seed row),
      μ (support+(∑ i ∈ Finset.range row, oracleSparseDigitCount layout.side x.p (seed i))+j) =
        ((row*layout.side+oracleSparseDigit x.p (seed row) j : ℕ) : ℤ)) :
    let len := ∑ i ∈ Finset.range x.n, oracleSparseDigitCount layout.side x.p (seed i)
    Meets lim P entry d [support,signs,len] μ (oracleWalshRankRunTime len) (fun ret mem =>
      ret = ∑ a, binaryWalsh a freq * source a ∧ mem = μ) := by
  classical
  dsimp only
  let size (i : ℕ) := oracleSparseDigitCount layout.side x.p (seed i)
  let len := ∑ i ∈ Finset.range x.n, size i
  let E := oracleCompactLiveEquiv size x.n hone
  let digit (row : {r : Fin x.n // size r.val = 1}) : Fin layout.side :=
    ⟨seed row.val.val, by
      have hzero : 0 < size row.val.val := by rw [row.property]; decide
      have hlt := (oracleSparseDigit_lt_iff hp).2 hzero
      simpa [oracleSparseDigit] using hlt⟩
  let address : {r : Fin x.n // size r.val = 1} ↪ (Fin layout.outerBits → Bool) :=
    ⟨fun row => layout.outerEmbed (row.val,digit row), fun a b h =>
      Subtype.ext (congrArg Prod.fst (layout.outerEmbed.injective h))⟩
  let position : Fin len ↪ (Fin layout.outerBits → Bool) := E.symm.toEmbedding.trans address
  let rank (i : ℕ) : ℕ := if hi : i < len then (walshWordIndex layout.outerBits (position ⟨i,hi⟩)).val else 0
  have hRank (i : Fin len) : rank i.val = (walshWordIndex layout.outerBits (position i)).val ∧
      μ (support+i.val) = (rank i.val : ℤ) := by
    have hh : rank i.val = (walshWordIndex layout.outerBits (position i)).val := dif_pos i.isLt
    refine ⟨hh,?_⟩
    let row := E.symm i
    have he : E row = i := E.apply_symm_apply i
    have heVal : (∑ j ∈ Finset.range row.val.val, size j) = i.val := congrArg Fin.val he
    have hj : 0 < size row.val.val := by rw [row.property]; decide
    have hword := hread row.val.val row.val.isLt 0 hj
    change μ (support+(∑ j ∈ Finset.range row.val.val, size j)+0) =
      ((row.val.val*layout.side+oracleSparseDigit x.p (seed row.val.val) 0 : ℕ) : ℤ) at hword
    have hAddress : (walshWordIndex layout.outerBits (position i)).val =
       (seed row.val.val)+layout.side*row.val.val :=
      layout.outerEmbed_rank (row.val,digit row)
    rw [heVal,Nat.add_zero] at hword
    rw [hh,hAddress,hword]
    simp [oracleSparseDigit,Nat.add_comm,Nat.mul_comm]
  have hSource (a : Fin layout.outerBits → Bool) :
      source a = if a ∈ Finset.univ.map position then 1 else 0 := by
    rw [hsource a]
    congr 1
    rw [Finset.mem_map]
    apply propext
    constructor
    · rintro ⟨row,dig,hs,hd,rfl⟩
      let r : {r : Fin x.n // size r.val = 1} := ⟨row,hs⟩
      refine ⟨E r,Finset.mem_univ _,?_⟩
      change layout.outerEmbed ((E.symm (E r)).val,digit (E.symm (E r))) = _
      rw [E.symm_apply_apply]
      congr 1
      exact Prod.ext rfl (Fin.ext hd.symm)
    · rintro ⟨i,_,rfl⟩
      exact ⟨(E.symm i).val,digit (E.symm i),(E.symm i).property,rfl,rfl⟩
  exact oracleWalshRankRun_coefficient_meets position rank freq source hentry hsupport hsigns
    hspace hRank hsign hSource

open Light.Filter2 in
/-- The AC characteristic-support certificate comes from the genuine
modular operand and the cached inverse, including padded outer positions. -/
theorem oracleWalshRightRows_source
    {x : OracleInst} {index operand : ℕ} [NeZero x.p] (layout : OraclePackedLayout x index)
    (h : FoldMiddle layout.middleBits)
    (t : FullFoldWalshRequest.blockIndices x index × ZMod x.p)
    (hmid : layout.middleDecode h = some t)
    {μ cache : ℕ → ℤ} (inverse : ℤ)
    (unit : (ZMod x.p)ˣ) (hunit : (unit : ZMod x.p) = layout.side)
    (hinverse : (inverse : ZMod x.p) = ((unit⁻¹ : (ZMod x.p)ˣ) : ZMod x.p))
    (hone : layout.side ≤ x.p)
    (hcache : ∀ k < x.n*x.n, cache (operand+k) = (-μ (x.ac+k)) % (x.p : ℤ))
    (a : Fin layout.outerBits → Bool) :
    let seed := oracleSparseRightRowSeed cache operand x.n t.1.val x.p t.2.val inverse
    layout.right μ h a = if ∃ row : Fin x.n, ∃ digit : Fin layout.side,
      oracleSparseDigitCount layout.side x.p (seed row.val) = 1 ∧
      digit.val = seed row.val ∧ a = layout.outerEmbed (row,digit) then 1 else 0 := by
  dsimp only
  let seed := oracleSparseRightRowSeed cache operand x.n t.1.val x.p t.2.val inverse
  let size row := oracleSparseDigitCount layout.side x.p (seed row)
  have hsize (row : ℕ) : size row ≤ 1 := by
    unfold size oracleSparseDigitCount
    split_ifs with hseed
    · rw [Nat.div_eq_of_lt (show layout.side-1-seed row < x.p by omega)]
    · omega
  have hdecode (r : Fin x.n × Fin layout.side) :
      layout.outerDecode a = some r ↔ layout.outerEmbed r = a :=
    decodeWalshAddress_correct _ _ layout.outerFits r a
  have hbinary : layout.right μ h a = 0 ∨ layout.right μ h a = 1 := by
    unfold OraclePackedLayout.right fullFoldWalshRightOperand
    rw [hmid]
    cases ha : layout.outerDecode a with
    | none => exact Or.inl rfl
    | some v =>
      dsimp only
      split <;> simp
  have hsupport : layout.right μ h a ≠ 0 ↔
      ∃ row : Fin x.n, ∃ digit : Fin layout.side, size row.val = 1 ∧ digit.val = seed row.val ∧
        a = layout.outerEmbed (row,digit) := by
    constructor
    · intro hNZ
      cases ha : layout.outerDecode a with
      | none =>
        exact (hNZ (by simp [OraclePackedLayout.right,fullFoldWalshRightOperand,ha])).elim
      | some v =>
        let r := v.1
        let d := v.2
        have ha' : a = layout.outerEmbed (r,d) := ((hdecode (r,d)).1 ha).symm
        rw [ha'] at hNZ
        obtain ⟨j,hj,hval⟩ :=
          (oracleSparseRightPackedNonzero_iff layout h t hmid r d inverse unit hunit hinverse hcache).1 hNZ
        change j < size r.val at hj
        have hr := hsize r.val
        have hzero : j = 0 := by omega
        subst j
        exact ⟨r,d,by omega,by simpa only [oracleSparseDigit,Nat.mul_zero,Nat.add_zero,seed] using hval.symm,ha'⟩
    · rintro ⟨r,d,hSz,hDig,rfl⟩
      apply (oracleSparseRightPackedNonzero_iff layout h t hmid r d inverse unit hunit hinverse hcache).2
      refine ⟨0,?_,?_⟩
      · have hz : 0 < size r.val := by omega
        exact hz
      · simpa only [oracleSparseDigit,Nat.mul_zero,Nat.add_zero,seed] using hDig.symm
  change layout.right μ h a = if ∃ row : Fin x.n, ∃ digit : Fin layout.side,
    size row.val = 1 ∧ digit.val = seed row.val ∧ a = layout.outerEmbed (row,digit) then 1 else 0
  split_ifs with ha
  · rcases hbinary with hb | hb
    · exact ((hsupport.mpr ha) hb).elim
    · exact hb
  · by_contra hnz
    exact ha (hsupport.mp hnz)

open Light.Filter2 in
/-- The BC characteristic-support certificate comes from the genuine
modular operand cache, including padded outer positions. -/
theorem oracleWalshLeftRows_source
    {x : OracleInst} {index operand : ℕ} [NeZero x.p] (layout : OraclePackedLayout x index)
    (h : FoldMiddle layout.middleBits)
    (t : FullFoldWalshRequest.blockIndices x index × ZMod x.p)
    (hmid : layout.middleDecode h = some t)
    {μ cache : ℕ → ℤ}
    (hone : layout.side ≤ x.p)
    (hcache : ∀ k < x.n*x.n, cache (operand+k) = μ (x.bc+k) % (x.p : ℤ))
    (a : Fin layout.outerBits → Bool) :
    let seed := oracleSparseLeftRowSeed cache operand x.n t.1.val x.p t.2.val
    layout.left μ h a = if ∃ row : Fin x.n, ∃ digit : Fin layout.side,
      oracleSparseDigitCount layout.side x.p (seed row.val) = 1 ∧
      digit.val = seed row.val ∧ a = layout.outerEmbed (row,digit) then 1 else 0 := by
  dsimp only
  let seed := oracleSparseLeftRowSeed cache operand x.n t.1.val x.p t.2.val
  let size row := oracleSparseDigitCount layout.side x.p (seed row)
  have hsize (row : ℕ) : size row ≤ 1 := by
    unfold size oracleSparseDigitCount
    split_ifs with hseed
    · rw [Nat.div_eq_of_lt (show layout.side-1-seed row < x.p by omega)]
    · omega
  have hdecode (r : Fin x.n × Fin layout.side) :
      layout.outerDecode a = some r ↔ layout.outerEmbed r = a :=
    decodeWalshAddress_correct _ _ layout.outerFits r a
  have hbinary : layout.left μ h a = 0 ∨ layout.left μ h a = 1 := by
    unfold OraclePackedLayout.left fullFoldWalshLeftOperand
    rw [hmid]
    cases ha : layout.outerDecode a with
    | none => exact Or.inl rfl
    | some v =>
      dsimp only
      split <;> simp
  have hExact (r : Fin x.n) (d : Fin layout.side) :
      layout.left μ h (layout.outerEmbed (r,d)) ≠ 0 ↔
        ∃ j < size r.val, oracleSparseDigit x.p (seed r.val) j = d.val := by
    have hout : layout.outerDecode (layout.outerEmbed (r,d)) = some (r,d) :=
      (decodeWalshAddress_correct _ _ layout.outerFits _ _).2 rfl
    have hread := oraclePackedLeft_readResidues layout hcache h (layout.outerEmbed (r,d))
    rw [hmid,hout] at hread
    dsimp only at hread
    rw [hread]
    simp only [ne_eq,ite_eq_right_iff,one_ne_zero,imp_false,not_not]
    have hh := oracleSparseLeftRowSeed_support (p := x.p) (side := layout.side) (μ := cache) (operand := operand)
      (n := x.n) (middle := t.1.val) (row := r.val) (digit := d.val) (target := (t.2.val : ℤ))
    have hcast : ((t.2.val : ℤ) : ZMod x.p) = t.2 := by simp
    rw [hcast] at hh
    exact (and_iff_right d.isLt).symm.trans hh
  have hsupport : layout.left μ h a ≠ 0 ↔
      ∃ row : Fin x.n, ∃ digit : Fin layout.side, size row.val = 1 ∧ digit.val = seed row.val ∧
        a = layout.outerEmbed (row,digit) := by
    constructor
    · intro hNZ
      cases ha : layout.outerDecode a with
      | none =>
        exact (hNZ (by simp [OraclePackedLayout.left,fullFoldWalshLeftOperand,ha])).elim
      | some v =>
        let r := v.1
        let d := v.2
        have ha' : a = layout.outerEmbed (r,d) := ((hdecode (r,d)).1 ha).symm
        rw [ha'] at hNZ
        obtain ⟨j,hj,hval⟩ :=
          (hExact r d).1 hNZ
        change j < size r.val at hj
        have hr := hsize r.val
        have hzero : j = 0 := by omega
        subst j
        exact ⟨r,d,by omega,by simpa only [oracleSparseDigit,Nat.mul_zero,Nat.add_zero,seed] using hval.symm,ha'⟩
    · rintro ⟨r,d,hSz,hDig,rfl⟩
      apply (hExact r d).2
      refine ⟨0,?_,?_⟩
      · have hz : 0 < size r.val := by omega
        exact hz
      · simpa only [oracleSparseDigit,Nat.mul_zero,Nat.add_zero,seed] using hDig.symm
  change layout.left μ h a = if ∃ row : Fin x.n, ∃ digit : Fin layout.side,
    size row.val = 1 ∧ digit.val = seed row.val ∧ a = layout.outerEmbed (row,digit) then 1 else 0
  split_ifs with ha
  · rcases hbinary with hb | hb
    · exact ((hsupport.mpr ha) hb).elim
    · exact hb
  · by_contra hnz
    exact ha (hsupport.mp hnz)

end APSPResearch

end

/-! ### merged from `OracleWalshLeftEncoder` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

/-- Set the selected cells of an initialized indicator array. The source
rank list is disjoint from the destination, so it may be streamed. -/
def walshSupportScatterBody : Stmt :=
  .for 3 (v 1) (.store (v 2 +' M (v 0 +' v 3)) (k 1)) ;;
  .set 0 (k 0)

def walshSupportScatterTime (len : ℕ) : ℕ := 27*len+20

theorem walshSupportScatter_meets
    {lim : Limits} {P : Program} {d entry support len dst capacity : ℕ} {μ : ℕ → ℤ}
    (rank : ℕ → ℕ) (he : P[entry]? = some walshSupportScatterBody)
    (hspace : (lim.space : ℤ) ≤ lim.word) (hword : (1 : ℤ) ≤ lim.word)
    (hSrc : support+len ≤ lim.space) (hDst : dst+capacity ≤ lim.space)
    (hSep : Apart support len dst capacity)
    (hread : ∀ j < len, rank j < capacity ∧ μ (support+j) = (rank j : ℤ))
    (hzero : ∀ i < capacity, μ (dst+i) = 0) :
    Meets lim P entry d [support,len,dst] μ (walshSupportScatterTime len) (fun _ mem =>
      (∀ i < capacity, mem (dst+i) = if ∃ j < len, rank j = i then 1 else 0) ∧
      SameOutside μ mem dst capacity) := by
  classical
  apply Meets.of_body he
  let Inv (j : ℕ) (mem : ℕ → ℤ) :=
    (∀ i < capacity, mem (dst+i) = if ∃ k < j, rank k = i then 1 else 0) ∧
    SameOutside μ mem dst capacity
  have hLen : (len : ℤ) ≤ lim.word := by omega
  unfold walshSupportScatterBody walshSupportScatterTime
  refine Ends.next (27*len+10) (Ends.forScratch [] Inv len 17
    ⟨by simpa using hzero,SameOn.refl⟩ ?_ ?_ (by intros; light_side)
    (by simp) (by simp) hLen ?_) ?_
  · intro j loc mem hj hInv
    obtain ⟨hWritten,hKeep⟩ := hInv
    obtain ⟨hr,hRead⟩ := hread j hj
    have hVal : mem ((support : ℤ)+(j : ℤ)).toNat = (rank j : ℤ) := by
      rw [show ((support : ℤ)+(j : ℤ)).toNat = support+j by omega]
      rw [hKeep _ (by unfold Outside Apart at *; omega),hRead]
    have hValNat : mem (support+j) = (rank j : ℤ) := by
      rw [show support+j = ((support : ℤ)+(j : ℤ)).toNat by omega,hVal]
    light_store (dst+rank j) (1 : ℤ) using Nat.cast_add,hVal,hValNat
    refine ⟨?_,?_⟩
    · intro i hi
      dsimp only
      by_cases h : rank j=i
      · rw [h,Function.update_self]
        rw [if_pos (show ∃ k < j+1, rank k=i from ⟨j,by omega,h⟩)]
      · rw [Function.update_of_ne (by omega),hWritten _ hi]
        have eq : (∃ k < j+1, rank k=i) ↔ ∃ k < j, rank k=i := by
          constructor
          · rintro ⟨k,hk,he⟩
            have hk' : k < j := by
              by_contra hn
              have heq : k=j := by omega
              exact h (heq ▸ he)
            exact ⟨k,hk',he⟩
          · rintro ⟨k,hk,he⟩
            exact ⟨k,by omega,he⟩
        simp only [eq]
    · exact hKeep.write (by unfold Outside; omega) _
  · intro loc mem h
    exact Ends.setTo 0 h (by light_side) (by light_time)
  · simp only [Expr.cost]
    omega
  · light_time

/-- Initialize a dense Walsh vector from compact support ranks and transform
it in place. Powers are initialized by the verified transform entry. -/
def walshEncodeSupportBody (pFill pScatter pTransform : ℕ) : Stmt :=
  .call pFill [v 2,v 5,k 0] 6 ;;
  .call pScatter [v 0,v 1,v 2] 6 ;;
  .call pTransform [v 2,v 3,v 4] 0

def walshEncodeSupportTime (len bits : ℕ) : ℕ :=
  fillTime (2^bits)+walshSupportScatterTime len+walshButterflyInitTime bits+35

theorem walshEncodeSupport_meets
    {lim : Limits} {P : Program}
    {d entry pFill pScatter pTransform pPow pLoop pStage pBlock support len arena bits powers : ℕ}
    {μ : ℕ → ℤ} (rank : ℕ → ℕ) (source : (Fin bits → Bool) → ℤ)
    (hEntry : P[entry]? = some (walshEncodeSupportBody pFill pScatter pTransform))
    (hFill : P[pFill]? = some fillBody)
    (hScatter : P[pScatter]? = some walshSupportScatterBody)
    (hTransform : P[pTransform]? = some (walshButterflyInitBody pPow pLoop))
    (hPow : P[pPow]? = some powTableBody)
    (hLoop : P[pLoop]? = some (walshButterflyLoopBody pStage))
    (hStage : P[pStage]? = some (walshButterflyStageBody pBlock))
    (hBlock : P[pBlock]? = some walshButterflyBlockBody)
    (hDepth : d+3 < lim.depth) (hTwo : (2 : ℤ) ≤ lim.word)
    (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hSrc : support+len ≤ lim.space) (hArena : arena+2^bits ≤ lim.space)
    (hPowSpace : powers+bits ≤ lim.space)
    (hApart : Apart support len arena (2^bits)) (hSep : Apart arena (2^bits) powers bits)
    (hRead : ∀ j < len, rank j < 2^bits ∧ μ (support+j) = (rank j : ℤ))
    (hSource : ∀ a, source a = if ∃ j < len, rank j = (walshWordIndex bits a).val then 1 else 0) :
    Meets lim P entry d [support,len,arena,bits,powers,((2^bits : ℕ) : ℤ)]
      μ (walshEncodeSupportTime len bits) (fun ret mem =>
        ret = ((2^bits : ℕ) : ℤ) ∧
        (∀ p : Fin bits → Bool, mem (arena+(walshWordIndex bits p).val) = ∑ a, binaryWalsh a p * source a) ∧
        Seg mem powers (powList 2 bits) ∧ SameOutside2 μ mem arena (2^bits) powers bits) := by
  apply Meets.of_body hEntry
  have hf := fill_meets (d := d+1) (x := 0) (μ := μ) hFill hSpace hArena
  unfold walshEncodeSupportBody walshEncodeSupportTime
  light_call hf with ret mem hpost
  obtain ⟨hZero,hKeep⟩ := hpost
  have hz (i : ℕ) (hi : i < 2^bits) : mem (arena+i) = 0 := by
    rw [hZero.get (by simpa using hi),List.getElem_replicate]
  have hr (j : ℕ) (hj : j < len) : rank j < 2^bits ∧ mem (support+j) = (rank j : ℤ) := by
    rw [hKeep _ (by unfold Outside Apart at *; omega)]
    exact hRead j hj
  have hs := walshSupportScatter_meets (d := d+1) rank hScatter hSpace (by omega) hSrc hArena hApart hr hz
  light_call hs using walshSupportScatterTime with ret out hpost
  obtain ⟨hIndicator,hKeepOut⟩ := hpost
  have hBound : ∀ i < 2^bits, |out (arena+i)| ≤ (1 : ℤ) := by
    intro i hi
    rw [hIndicator i hi]
    split <;> simp
  have hWord : ((2^bits*1 : ℕ) : ℤ) ≤ lim.word := by rw [Nat.mul_one]; omega
  have ht := walshTransform_meets (d := d+1) (B := 1) hTransform hPow hLoop hStage hBlock hDepth hTwo
    hSpace hArena hPowSpace hSep hWord hBound
  refine Ends.callTo ht ?_ (by light_side) (by omega) (by light_time [walshSupportScatterTime])
  intro result mem' hpost
  obtain ⟨hRet,hCoeff,hPower,hFinalKeep⟩ := hpost
  refine ⟨hRet,?_,hPower,?_⟩
  · intro p
    dsimp only
    rw [hCoeff (walshWordIndex bits p)]
    simp only [walshAddressValue,walshButterfly_get]
    apply Finset.sum_congr rfl
    intro a _
    rw [hIndicator _ (walshWordIndex bits a).isLt,hSource a]
  · intro i hi
    exact (hFinalKeep i hi).trans ((hKeepOut i hi.1).trans (hKeep i hi.1))

open Light.Filter2 in
/-- Convert the compact row producer's address specification to the
scatterer's rank specification, including exact coverage of outer padding. -/
theorem walshEncodeSupport_rows_spec
    {x : OracleInst} {index support : ℕ} (layout : OraclePackedLayout x index)
    (seed : ℕ → ℕ) (source : (Fin layout.outerBits → Bool) → ℤ) {mem : ℕ → ℤ}
    (hp : 0 < x.p) (hone : ∀ i, oracleSparseDigitCount layout.side x.p (seed i) ≤ 1)
    (hSource : ∀ a, source a = if ∃ row : Fin x.n, ∃ digit : Fin layout.side,
      oracleSparseDigitCount layout.side x.p (seed row.val) = 1 ∧
      digit.val = seed row.val ∧ a = layout.outerEmbed (row,digit) then 1 else 0)
    (hread : ∀ row < x.n, ∀ j < oracleSparseDigitCount layout.side x.p (seed row),
      mem (support+(∑ i ∈ Finset.range row, oracleSparseDigitCount layout.side x.p (seed i))+j) =
        ((row*layout.side+oracleSparseDigit x.p (seed row) j : ℕ) : ℤ)) :
    let len := ∑ i ∈ Finset.range x.n, oracleSparseDigitCount layout.side x.p (seed i)
    let rank (j : ℕ) := (mem (support+j)).toNat
    (∀ j < len, rank j < 2^layout.outerBits ∧ mem (support+j) = (rank j : ℤ)) ∧
    (∀ a, source a = if ∃ j < len, rank j = (walshWordIndex layout.outerBits a).val then 1 else 0) := by
  classical
  dsimp only
  let size (i : ℕ) := oracleSparseDigitCount layout.side x.p (seed i)
  let count (r : ℕ) := ∑ i ∈ Finset.range r, size i
  let rank (j : ℕ) := (mem (support+j)).toNat
  have haddress (r : Fin x.n) (hLive : size r.val = 1) :
      ∃ digit : Fin layout.side, digit.val = seed r.val ∧
        mem (support+count r.val) = ((walshWordIndex layout.outerBits (layout.outerEmbed (r,digit))).val : ℤ) := by
    have hj : 0 < size r.val := by omega
    have hb : seed r.val < layout.side := by
      simpa only [oracleSparseDigit,Nat.mul_zero,Nat.add_zero] using (oracleSparseDigit_lt_iff hp).2 hj
    let dig : Fin layout.side := ⟨seed r.val,hb⟩
    refine ⟨dig,rfl,?_⟩
    have hm := hread r.val r.isLt 0 hj
    change mem (support+count r.val+0) = _ at hm
    rw [layout.outerEmbed_rank (r,dig)]
    simpa [dig,oracleSparseDigit,Nat.add_comm,Nat.mul_comm] using hm
  refine ⟨?_,?_⟩
  · intro j hj
    obtain ⟨row,hr,hs,hj'⟩ := (oracleCompactLiveRow hone x.n j).1 hj
    change j = count row at hj'
    obtain ⟨digit,_,hw⟩ := haddress ⟨row,hr⟩ hs
    subst j
    rw [hw,Int.toNat_natCast]
    exact ⟨(walshWordIndex _ _).isLt,rfl⟩
  · intro a
    rw [hSource a]
    congr 1
    apply propext
    constructor
    · rintro ⟨r,dig,hs,hd,rfl⟩
      obtain ⟨other,ho,hw⟩ := haddress r hs
      have hd' : other = dig := Fin.ext (ho.trans hd.symm)
      subst other
      refine ⟨count r.val,(oracleCompactLiveRow hone x.n _).2 ⟨r.val,r.isLt,hs,rfl⟩,?_⟩
      rw [hw,Int.toNat_natCast]
    · rintro ⟨j,hj,hrank⟩
      obtain ⟨row,hr,hs,hj'⟩ := (oracleCompactLiveRow hone x.n j).1 hj
      change j = count row at hj'
      obtain ⟨digit,hD,hw⟩ := haddress ⟨row,hr⟩ hs
      change (mem (support+j)).toNat = _ at hrank
      rw [hj',hw,Int.toNat_natCast] at hrank
      refine ⟨⟨row,hr⟩,digit,hs,hD,?_⟩
      exact (walshWordIndex layout.outerBits).injective (Fin.ext hrank.symm)

/-- From an authentic BC cache column, produce every frequency of one
packed Walsh source. The live support length is passed directly between
the two procedures. -/
def walshLeftEncoderBody (pRows pEncode : ℕ) : Stmt :=
  .call pRows [v 0,v 1,v 2,v 3,v 4,v 5,v 6] 11 ;;
  .call pEncode [v 5,v 11,v 7,v 8,v 9,v 10] 0

def walshLeftEncoderTime (n bits : ℕ) : ℕ :=
  160*n+25+walshEncodeSupportTime n bits+30

open Light.Filter2 in
theorem walshLeftEncoder_meets
    {lim : Limits} {P : Program}
    {d entry pRows pRow pSeed pEmit pEncode pFill pScatter pTransform pPow pLoop pStage pBlock : ℕ}
    {x : OracleInst} {index operand support arena powers : ℕ} [NeZero x.p]
    (layout : OraclePackedLayout x index) (h : FoldMiddle layout.middleBits)
    (t : FullFoldWalshRequest.blockIndices x index × ZMod x.p)
    {μ cache : ℕ → ℤ}
    (hEntry : P[entry]? = some (walshLeftEncoderBody pRows pEncode))
    (hRows : P[pRows]? = some (oracleSparseLeftRowsBody pRow))
    (hRow : P[pRow]? = some (oracleSparseLeftSupportBody pSeed pEmit))
    (hSeed : P[pSeed]? = some oracleSparseLeftSeedBody)
    (hEmit : P[pEmit]? = some oracleSparseDigitEmitBody)
    (hEncode : P[pEncode]? = some (walshEncodeSupportBody pFill pScatter pTransform))
    (hFill : P[pFill]? = some fillBody)
    (hScatter : P[pScatter]? = some walshSupportScatterBody)
    (hTransform : P[pTransform]? = some (walshButterflyInitBody pPow pLoop))
    (hPow : P[pPow]? = some powTableBody)
    (hLoop : P[pLoop]? = some (walshButterflyLoopBody pStage))
    (hStage : P[pStage]? = some (walshButterflyStageBody pBlock))
    (hBlock : P[pBlock]? = some walshButterflyBlockBody)
    (hDepth : d+4 < lim.depth) (hTwo : (2 : ℤ) ≤ lim.word) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hmiddle : layout.middleDecode h = some t) (hside : layout.side ≤ x.p)
    (hOperand : operand+x.n*x.n ≤ lim.space) (hSupport : support+x.n ≤ lim.space)
    (hArena : arena+2^layout.outerBits ≤ lim.space) (hPowSpace : powers+layout.outerBits ≤ lim.space)
    (hApart : Apart support x.n arena (2^layout.outerBits))
    (hOpApart : Apart operand (x.n*x.n) support x.n)
    (hSep : Apart arena (2^layout.outerBits) powers layout.outerBits)
    (hWord : ((x.n*layout.side+x.p : ℕ) : ℤ) ≤ lim.word)
    (hCache : ∀ i < x.n*x.n, cache (operand+i) = μ (x.bc+i) % (x.p : ℤ)) :
    Meets lim P entry d [operand,x.n,t.1.val,t.2.val,x.p,support,layout.side,arena,layout.outerBits,
        powers,((2^layout.outerBits : ℕ) : ℤ)] cache (walshLeftEncoderTime x.n layout.outerBits)
      (fun ret mem =>
        ret = ((2^layout.outerBits : ℕ) : ℤ) ∧
        (∀ p : Fin layout.outerBits → Bool, mem (arena+(walshWordIndex layout.outerBits p).val) =
          ∑ a, binaryWalsh a p * layout.left μ h a) ∧
        Seg mem powers (powList 2 layout.outerBits) ∧
        SameOutside3 cache mem support x.n arena (2^layout.outerBits) powers layout.outerBits) := by
  apply Meets.of_body hEntry
  let bits := layout.outerBits
  let seed := oracleSparseLeftRowSeed cache operand x.n t.1.val x.p t.2.val
  let size (i : ℕ) := oracleSparseDigitCount layout.side x.p (seed i)
  let len := ∑ i ∈ Finset.range x.n, size i
  have hp : 0 < x.p := Nat.pos_of_ne_zero (NeZero.ne _)
  have hMid : t.1.val < x.n := Finset.mem_range.mp (Finset.mem_filter.mp t.1.property).1
  have hTarget : 0 ≤ (t.2.val : ℤ) ∧ (t.2.val : ℤ) < (x.p : ℤ) :=
    ⟨by positivity,by exact_mod_cast ZMod.val_lt t.2⟩
  have hRaw (i : ℕ) (hi : i < x.n*x.n) :
      0 ≤ cache (operand+i) ∧ cache (operand+i) < (x.p : ℤ) := by
    rw [hCache i hi]
    exact ⟨Int.emod_nonneg _ (by omega),Int.emod_lt_of_pos _ (by omega)⟩
  have hrowExec := oracleSparseLeftRows_meets (d := d+1) (p := x.p) (side := layout.side)
    (middle := t.1.val) (μ := cache) (t.2.val : ℤ) hRows hRow hSeed hEmit (by omega)
    hMid hside hOperand hSupport hOpApart hSpace hWord hTarget hRaw
  unfold walshLeftEncoderBody walshLeftEncoderTime
  light_call hrowExec with ret mem hPost
  obtain ⟨hRet,hRead,hFrame⟩ := hPost
  change ret = (len : ℤ) at hRet
  have hone (i : ℕ) : size i ≤ 1 := by
    unfold size oracleSparseDigitCount
    split_ifs with hl
    · rw [Nat.div_eq_of_lt (show layout.side-1-seed i < x.p by omega)]
    · omega
  have hLen : len ≤ x.n := calc
    _ ≤ ∑ _i ∈ Finset.range x.n, 1 := Finset.sum_le_sum (fun i _ => hone i)
    _ = x.n := by simp
  have hSource := oracleWalshLeftRows_source layout h t hmiddle hside hCache
  obtain ⟨hRank,hCharacteristic⟩ :=
    walshEncodeSupport_rows_spec layout seed (layout.left μ h) hp hone hSource hRead
  have hSrc : support+len ≤ lim.space := by omega
  have hApart' : Apart support len arena (2^bits) := by unfold Apart at *; dsimp [bits]; omega
  have hTransformExec := walshEncodeSupport_meets (d := d+1) (fun j => (mem (support+j)).toNat)
    (layout.left μ h) hEncode hFill hScatter hTransform hPow hLoop hStage hBlock hDepth hTwo hSpace
    hSrc hArena hPowSpace hApart' hSep hRank hCharacteristic
  have hTime : walshEncodeSupportTime len layout.outerBits ≤ walshEncodeSupportTime x.n layout.outerBits := by
    unfold walshEncodeSupportTime walshSupportScatterTime
    omega
  refine Ends.callTo hTransformExec ?_ (by light_side [hRet,bits]) (by omega)
    (by light_time [bits,hTime])
  rintro result out ⟨hr,hc,hpOut,hkeep⟩
  refine ⟨hr,hc,hpOut,?_⟩
  intro i hi
  have hOuter : Outside support len i := by
    have hs := hi.1
    unfold Outside at *
    omega
  exact (hkeep i hi.2).trans (hFrame i hOuter)

end APSPResearch

end

/-! ### merged from `OracleWalshRightTransform` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2

/-- Compute the authentic AC support and transform its dense indicator in place. -/
def oracleWalshRightEncodeBody (pRows pEncode : ℕ) : Stmt :=
  .call pRows [v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8] 13 ;;
  .call pEncode [v 7,v 13,v 9,v 10,v 11,v 12] 0

def oracleWalshRightEncodeTime (n p bits : ℕ) : ℕ :=
  n*(oracleSparseRightSeedTime p+170)+25+walshEncodeSupportTime n bits+70

set_option maxHeartbeats 1000000 in
theorem oracleWalshRightEncode_meets
    {x : OracleInst} {index : ℕ} [NeZero x.p] (layout : OraclePackedLayout x index)
    (h : FoldMiddle layout.middleBits) (t : FullFoldWalshRequest.blockIndices x index × ZMod x.p)
    (hmid : layout.middleDecode h = some t)
    {source μ : ℕ → ℤ} (inverse : ℤ) (unit : (ZMod x.p)ˣ)
    (hunit : (unit : ZMod x.p) = layout.side)
    (hinverse : (inverse : ZMod x.p) = ((unit⁻¹ : (ZMod x.p)ˣ) : ZMod x.p))
    {lim : Limits} {P : Program} {d entry pRows pRow pSeed pEmit pMod pEncode pFill
      pScatter pTransform pPow pLoop pStage pBlock cache support arena powers fr : ℕ}
    (he : P[entry]? = some (oracleWalshRightEncodeBody pRows pEncode))
    (hRows : P[pRows]? = some (oracleSparseRightRowsBody pRow))
    (hRow : P[pRow]? = some (oracleSparseRightSupportBody pSeed pEmit))
    (hSeed : P[pSeed]? = some (oracleSparseRightSeedBody pMod))
    (hEmit : P[pEmit]? = some oracleSparseDigitEmitBody)
    (hMod : P[pMod]? = some emodBody)
    (hEncode : P[pEncode]? = some (walshEncodeSupportBody pFill pScatter pTransform))
    (hFill : P[pFill]? = some fillBody)
    (hScatter : P[pScatter]? = some walshSupportScatterBody)
    (hTransform : P[pTransform]? = some (walshButterflyInitBody pPow pLoop))
    (hPow : P[pPow]? = some powTableBody)
    (hLoop : P[pLoop]? = some (walshButterflyLoopBody pStage))
    (hStage : P[pStage]? = some (walshButterflyStageBody pBlock))
    (hBlock : P[pBlock]? = some walshButterflyBlockBody)
    (hDepth : d+4 < lim.depth) (hTwo : (2 : ℤ) ≤ lim.word)
    (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hModPre : Emod.Pre lim x.p (x.p*x.p) fr)
    (hSide : layout.side ≤ x.p)
    (hCache : cache+x.n*x.n ≤ fr) (hSupport : support+x.n ≤ fr) (hFr : fr ≤ lim.space)
    (hArena : arena+2^layout.outerBits ≤ lim.space) (hPowSpace : powers+layout.outerBits ≤ lim.space)
    (hCS : Apart cache (x.n*x.n) support x.n)
    (hSA : Apart support x.n arena (2^layout.outerBits))
    (hAP : Apart arena (2^layout.outerBits) powers layout.outerBits)
    (hWord : ((x.n*layout.side+x.p : ℕ) : ℤ) ≤ lim.word)
    (hInverseFit : 0 ≤ inverse ∧ inverse < (x.p : ℤ))
    (hCacheValues : ∀ k < x.n*x.n, μ (cache+k) = (-source (x.ac+k)) % (x.p : ℤ)) :
    Meets lim P entry d [cache,x.n,t.1.val,t.2.val,inverse,x.p,fr,support,layout.side,
      arena,layout.outerBits,powers,((2^layout.outerBits : ℕ) : ℤ)] μ
      (oracleWalshRightEncodeTime x.n x.p layout.outerBits) (fun ret out =>
        ret = ((2^layout.outerBits : ℕ) : ℤ) ∧
        (∀ freq, out (arena+(walshWordIndex layout.outerBits freq).val) =
          ∑ a, binaryWalsh a freq * layout.right source h a) ∧
        Seg out powers (powList 2 layout.outerBits) ∧
        (∀ i < fr, Outside support x.n i → Outside arena (2^layout.outerBits) i →
          Outside powers layout.outerBits i → out i = μ i)) := by
  classical
  let seed := oracleSparseRightRowSeed μ cache x.n t.1.val x.p t.2.val inverse
  let size row := oracleSparseDigitCount layout.side x.p (seed row)
  let len := ∑ row ∈ Finset.range x.n, size row
  have hsize (row : ℕ) : size row ≤ 1 := by
    unfold size oracleSparseDigitCount
    split_ifs with hs
    · rw [Nat.div_eq_of_lt (show layout.side-1-seed row < x.p by omega)]
    · omega
  have hlen : len ≤ x.n := by
    unfold len
    calc
      _ ≤ ∑ _ ∈ Finset.range x.n, 1 := Finset.sum_le_sum (fun row _ => hsize row)
      _ = _ := by simp
  have hCacheFit (i : ℕ) (hi : i < x.n*x.n) : 0 ≤ μ (cache+i) ∧ μ (cache+i) < (x.p : ℤ) := by
    rw [hCacheValues i hi]
    exact ⟨Int.emod_nonneg _ (by exact_mod_cast (NeZero.ne x.p)),
      Int.emod_lt_of_pos _ (by exact_mod_cast (NeZero.pos x.p))⟩
  have hTarg : 0 ≤ (t.2.val : ℤ) ∧ (t.2.val : ℤ) < (x.p : ℤ) :=
    ⟨by positivity,by exact_mod_cast ZMod.val_lt t.2⟩
  have hMid : t.1.val < x.n := Finset.mem_range.mp (Finset.mem_filter.mp t.1.property).1
  apply Meets.of_body he
  unfold oracleWalshRightEncodeBody oracleWalshRightEncodeTime
  refine Ends.callToThen
    (oracleSparseRightRows_meets (t.2.val : ℤ) inverse hRows hRow hSeed hEmit hMod
      (by omega) hModPre hMid hSide hCache hSupport hCS hWord hTarg hInverseFit hCacheFit)
      ?_ ?_ (by omega) ?_
  · rintro ret mem ⟨hrt,hRead,hFrame⟩
    change KeptBut μ mem fr support len at hFrame
    change ret = (len : ℤ) at hrt
    subst ret
    let rank' (i : ℕ) := (mem (support+i)).toNat
    obtain ⟨hRank,hSrc⟩ := walshEncodeSupport_rows_spec (support := support)
      layout seed (layout.right source h) (NeZero.pos x.p) hsize
      (oracleWalshRightRows_source layout h t hmid inverse unit hunit hinverse hSide hCacheValues)
      hRead
    have hSep : Apart support len arena (2^layout.outerBits) := by
      unfold Apart at *
      omega
    have hTime : walshEncodeSupportTime len layout.outerBits ≤ walshEncodeSupportTime x.n layout.outerBits := by
      unfold walshEncodeSupportTime walshSupportScatterTime
      omega
    refine Ends.callTo (walshEncodeSupport_meets rank' (layout.right source h) hEncode hFill
      hScatter hTransform hPow hLoop hStage hBlock (by omega) hTwo hSpace
      (by omega) hArena hPowSpace hSep hAP hRank hSrc) ?_ ?_ (by omega) ?_
    · rintro ret out ⟨hre,hVal,hPowOut,hKeep⟩
      exact ⟨hre,hVal,hPowOut,fun i hi hS hA hP => (hKeep i ⟨hA,hP⟩).trans (hFrame i ⟨hi,by unfold Outside at *; omega⟩)⟩
    · light_side
    · light_time [hTime]
  · light_side
  · light_time

end APSPResearch

end

/-! ### merged from `OracleWalshRightBatch` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2

/-- Each job record contains the native middle vertex and target residue.
The output arenas are consecutive. Support and powers scratch are reused. -/
def walshRightBatchBody (pEncode : ℕ) : Stmt :=
  .for 9 (v 8)
    (.set 10 (v 3 +' k 2 *' v 9) ;;
      .call pEncode [v 0,v 1,M (v 10),M (v 10 +' k 1),v 14,v 2,v 15,v 4,v 5,
        v 6 +' v 11 *' v 9,v 7,v 12,v 11] 13) ;;
  .set 0 (k 0)

def walshRightBatchTime (jobs n p bits : ℕ) : ℕ :=
  jobs*(oracleWalshRightEncodeTime n p bits+70)+20

/-- Verify the concrete job loop independently of how the compact set of
selected middle coordinates is chosen. -/
theorem walshRightBatch_meets
    {lim : Limits} {P : Program}
    {d entry pEncode operand n p descriptor support side output bits jobs powers fr : ℕ} {inverse : ℤ}
    {μ : ℕ → ℤ}
    (middle residue : ℕ → ℕ) (value : ℕ → ℕ → ℤ)
    (hEntry : P[entry]? = some (walshRightBatchBody pEncode))
    (hDepth : d < lim.depth) (hFr : fr ≤ lim.space)
    (_hInverse : |inverse| ≤ lim.word) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hWord : (2 : ℤ) ≤ lim.word)
    (_hStrideW : ((2^bits : ℕ) : ℤ) ≤ lim.word)
    (_hOperandWord : (operand : ℤ) ≤ lim.word) (_hSideWord : (side : ℤ) ≤ lim.word)
    (_hNWord : (n : ℤ) ≤ lim.word) (_hPWord : (p : ℤ) ≤ lim.word)
    (hDesc : descriptor+2*jobs ≤ fr) (hDst : output+jobs*2^bits ≤ fr)
    (_hSupport : support+n ≤ fr) (hPowers : powers+bits ≤ fr)
    (hDescDst : Apart descriptor (2*jobs) output (jobs*2^bits))
    (hDescSupport : Apart descriptor (2*jobs) support n)
    (hDescPowers : Apart descriptor (2*jobs) powers bits)
    (hDstSupport : Apart output (jobs*2^bits) support n)
    (hDstPowers : Apart output (jobs*2^bits) powers bits)
    (hLoad : ∀ j < jobs, μ (descriptor+2*j) = (middle j : ℤ) ∧
      μ (descriptor+2*j+1) = (residue j : ℤ) ∧ middle j < n ∧ residue j < p)
    (hJob : ∀ j < jobs, ∀ mem, (∀ i < fr, Outside output (j*2^bits) i → Outside support n i →
        Outside powers bits i → mem i = μ i) →
      Meets lim P pEncode (d+1)
        [operand,n,middle j,residue j,inverse,p,fr,support,side,output+j*2^bits,bits,powers,((2^bits : ℕ) : ℤ)]
        mem (oracleWalshRightEncodeTime n p bits) (fun _ out =>
          (∀ i < 2^bits, out (output+j*2^bits+i) = value j i) ∧
          (∀ i < fr, Outside support n i → Outside (output+j*2^bits) (2^bits) i →
            Outside powers bits i → out i = mem i))) :
    Meets lim P entry d [operand,n,p,descriptor,support,side,output,bits,jobs,0,0,
        ((2^bits : ℕ) : ℤ),powers,0,inverse,fr] μ (walshRightBatchTime jobs n p bits) (fun _ mem =>
        (∀ j < jobs, ∀ i < 2^bits, mem (output+j*2^bits+i) = value j i) ∧
        (∀ i < fr, Outside output (jobs*2^bits) i → Outside support n i →
          Outside powers bits i → mem i = μ i)) := by
  apply Meets.of_body hEntry
  let stride : ℕ := 2^bits
  let cost := oracleWalshRightEncodeTime n p bits
  let Inv (j : ℕ) (mem : ℕ → ℤ) :=
    (∀ r < j, ∀ i < stride, mem (output+r*stride+i) = value r i) ∧
    (∀ i < fr, Outside output (j*stride) i → Outside support n i →
      Outside powers bits i → mem i = μ i)
  have hJobsW : (jobs : ℤ) ≤ lim.word := by omega
  have hBitsW : (bits : ℤ) ≤ lim.word := by omega
  change output+jobs*stride ≤ fr at hDst
  change Apart descriptor (2*jobs) output (jobs*stride) at hDescDst
  change Apart output (jobs*stride) support n at hDstSupport
  change Apart output (jobs*stride) powers bits at hDstPowers
  unfold walshRightBatchBody walshRightBatchTime
  refine Ends.next (jobs*(cost+70)+10) (Ends.forScratch [10,13] Inv jobs (cost+60)
    ⟨by simp,fun _ _ _ _ _ => rfl⟩ ?_ ?_ (by intros; light_side)
    (by simp) (by simp) hJobsW ?_) ?_
  · intro j loc mem hj hInv
    obtain ⟨hArr,hFrame⟩ := hInv
    let a := descriptor+2*j
    let b := output+j*stride
    have hMul : (j+1)*stride ≤ jobs*stride := Nat.mul_le_mul_right _ (by omega)
    have hb : b+stride ≤ lim.space := by dsimp [b]; rw [Nat.add_mul,Nat.one_mul] at hMul; omega
    have ha : a+1 < fr := by dsimp [a]; omega
    have hCurr : j*stride ≤ jobs*stride := Nat.mul_le_mul_right _ hj.le
    have hFrameA (i : ℕ) (hi : i ≤ 1) : mem (a+i) = μ (a+i) := by
      apply hFrame
      all_goals (unfold Outside Apart at *; dsimp [a]; omega)
    obtain ⟨hm,hr,hMid,hRes⟩ := hLoad j hj
    have hm' : mem a = (middle j : ℤ) := by
      have hh := hFrameA 0 (by omega)
      rw [Nat.add_zero,hm] at hh
      exact hh
    have hr' : mem (a+1) = (residue j : ℤ) := (hFrameA 1 (by omega)).trans hr
    have hrz : mem ((a : ℤ)+1).toNat = (residue j : ℤ) := by
      rw [show ((a : ℤ)+1).toNat = a+1 by omega,hr']
    have he := hJob j hj mem hFrame
    change Meets lim P pEncode (d+1)
      [operand,n,middle j,residue j,inverse,p,fr,support,side,b,bits,powers,stride] mem cost _ at he
    have hcast : (b : ℤ) = (output : ℤ)+(stride : ℤ)*(j : ℤ) := by simp [b,mul_comm]
    have hStrideEq : ((stride : ℕ) : ℤ) = (2 : ℤ)^bits := by simp [stride]
    have hAddrW : (output : ℤ)+(2 : ℤ)^bits*(j : ℤ) ≤ lim.word := by
      have hB : (b : ℤ) ≤ lim.word := by omega
      rw [hcast,hStrideEq] at hB
      exact hB
    have hMul0 : 0 ≤ (2 : ℤ)^bits*(j : ℤ) := by positivity
    have hMulW : (2 : ℤ)^bits*(j : ℤ) ≤ lim.word := by omega
    light_set (a : ℤ) using a,Nat.cast_add,Nat.cast_mul
    refine Ends.callTo he ?_ (by light_side [hm',hr',hrz,hcast,hStrideEq]) hDepth (by light_time)
    intro ret mem' hPost
    obtain ⟨hNew,hKeep⟩ := hPost
    change (∀ i < fr, Outside support n i → Outside b stride i → Outside powers bits i → mem' i = mem i) at hKeep
    refine ⟨?_,?_⟩
    · intro r hr i hi
      dsimp only
      by_cases h : r=j
      · subst r
        exact hNew i hi
      · have hPrior : (r+1)*stride ≤ j*stride := Nat.mul_le_mul_right _ (by omega)
        have hBound : (r+1)*stride ≤ jobs*stride := hPrior.trans
          (Nat.mul_le_mul_right _ hj.le)
        rw [Nat.add_mul,Nat.one_mul] at hPrior hBound
        have hPrev : Outside support n (output+r*stride+i) ∧
            Outside b stride (output+r*stride+i) ∧ Outside powers bits (output+r*stride+i) := by
          unfold Outside Apart at *
          dsimp only [b]
          omega
        rw [hKeep _ (by omega) hPrev.1 hPrev.2.1 hPrev.2.2]
        exact hArr r (by omega) i hi
    · intro i hi hDest hSup hPow
      unfold Outside at hDest
      rw [Nat.add_mul,Nat.one_mul] at hDest
      have hNewBound : j*stride ≤ j*stride+stride := Nat.le_add_right _ _
      exact (hKeep i hi hSup (by unfold Outside; dsimp only [b]; omega) hPow).trans
        (hFrame i hi (by unfold Outside; omega) hSup hPow)
  · intro loc mem h
    exact Ends.setTo 0 h (by light_side) (by light_time [cost])
  · simp only [Expr.cost]
    have hMul := Nat.mul_le_mul_left jobs (show 1+(cost+60)+7 ≤ cost+70 by omega)
    omega
  · light_time [cost]

set_option maxHeartbeats 1000000 in
/-- Run the checked right encoder for every decoded middle job. The cached
AC matrix survives each call while the two scratch arrays are reused. -/
theorem walshRightBatch_encoder_meets
    {x : OracleInst} {index : ℕ} [NeZero x.p] (layout : OraclePackedLayout x index)
    (coord : ℕ → FoldMiddle layout.middleBits)
    (job : ℕ → FullFoldWalshRequest.blockIndices x index × ZMod x.p)
    {source μ : ℕ → ℤ} (inverse : ℤ) (unit : (ZMod x.p)ˣ)
    (hunit : (unit : ZMod x.p) = layout.side)
    (hinverse : (inverse : ZMod x.p) = ((unit⁻¹ : (ZMod x.p)ˣ) : ZMod x.p))
    {lim : Limits} {P : Program} {d entry pEncode pRows pRow pSeed pEmit pMod pDense pFill
      pScatter pTransform pPow pLoop pStage pBlock cache descriptor support output powers jobs fr : ℕ}
    (hEntry : P[entry]? = some (walshRightBatchBody pEncode))
    (hEncode : P[pEncode]? = some (oracleWalshRightEncodeBody pRows pDense))
    (hRows : P[pRows]? = some (oracleSparseRightRowsBody pRow))
    (hRow : P[pRow]? = some (oracleSparseRightSupportBody pSeed pEmit))
    (hSeed : P[pSeed]? = some (oracleSparseRightSeedBody pMod))
    (hEmit : P[pEmit]? = some oracleSparseDigitEmitBody)
    (hMod : P[pMod]? = some emodBody)
    (hDense : P[pDense]? = some (walshEncodeSupportBody pFill pScatter pTransform))
    (hFill : P[pFill]? = some fillBody)
    (hScatter : P[pScatter]? = some walshSupportScatterBody)
    (hTransform : P[pTransform]? = some (walshButterflyInitBody pPow pLoop))
    (hPow : P[pPow]? = some powTableBody)
    (hLoop : P[pLoop]? = some (walshButterflyLoopBody pStage))
    (hStage : P[pStage]? = some (walshButterflyStageBody pBlock))
    (hBlock : P[pBlock]? = some walshButterflyBlockBody)
    (hDepth : d+5 < lim.depth) (hTwo : (2 : ℤ) ≤ lim.word)
    (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hModPre : Emod.Pre lim x.p (x.p*x.p) fr)
    (hSide : layout.side ≤ x.p)
    (hCache : cache+x.n*x.n ≤ fr) (hSupport : support+x.n ≤ fr) (hFr : fr ≤ lim.space)
    (hDesc : descriptor+2*jobs ≤ fr) (hDst : output+jobs*2^layout.outerBits ≤ fr)
    (hPowers : powers+layout.outerBits ≤ fr)
    (hDescDst : Apart descriptor (2*jobs) output (jobs*2^layout.outerBits))
    (hDescSupport : Apart descriptor (2*jobs) support x.n)
    (hDescPowers : Apart descriptor (2*jobs) powers layout.outerBits)
    (hDstSupport : Apart output (jobs*2^layout.outerBits) support x.n)
    (hDstPowers : Apart output (jobs*2^layout.outerBits) powers layout.outerBits)
    (hCacheDst : Apart cache (x.n*x.n) output (jobs*2^layout.outerBits))
    (hCacheSupport : Apart cache (x.n*x.n) support x.n)
    (hCachePowers : Apart cache (x.n*x.n) powers layout.outerBits)
    (hStride : ((2^layout.outerBits : ℕ) : ℤ) ≤ lim.word)
    (hWord : ((x.n*layout.side+x.p : ℕ) : ℤ) ≤ lim.word)
    (hInverseFit : 0 ≤ inverse ∧ inverse < (x.p : ℤ))
    (hLoad : ∀ j < jobs, μ (descriptor+2*j) = ((job j).1.val : ℤ) ∧
      μ (descriptor+2*j+1) = ((job j).2.val : ℤ) ∧ layout.middleDecode (coord j) = some (job j))
    (hCacheValues : ∀ k < x.n*x.n, μ (cache+k) = (-source (x.ac+k)) % (x.p : ℤ)) :
    Meets lim P entry d [cache,x.n,x.p,descriptor,support,layout.side,output,layout.outerBits,
        jobs,0,0,((2^layout.outerBits : ℕ) : ℤ),powers,0,inverse,fr] μ
      (walshRightBatchTime jobs x.n x.p layout.outerBits) (fun _ mem =>
        (∀ j < jobs, ∀ freq, mem (output+j*2^layout.outerBits+(walshWordIndex layout.outerBits freq).val) =
          ∑ a, binaryWalsh a freq * layout.right source (coord j) a) ∧
        (∀ i < fr, Outside output (jobs*2^layout.outerBits) i → Outside support x.n i →
          Outside powers layout.outerBits i → mem i = μ i)) := by
  let value (j i : ℕ) := if hi : i < 2^layout.outerBits then
    ∑ a, binaryWalsh a ((walshWordIndex layout.outerBits).symm ⟨i,hi⟩) *
      layout.right source (coord j) a else 0
  have hSidePos : 0 < layout.side := by
    exact layout.sidePos
  have hNWord : (x.n : ℤ) ≤ lim.word := by
    have hn := Nat.le_mul_of_pos_right x.n hSidePos
    omega
  have hSideWord : (layout.side : ℤ) ≤ lim.word := by omega
  have hPWord : (x.p : ℤ) ≤ lim.word := by omega
  have hInvWord : |inverse| ≤ lim.word := by rw [abs_of_nonneg hInverseFit.1]; omega
  have hLoad' (j : ℕ) (hj : j < jobs) : μ (descriptor+2*j) = ((job j).1.val : ℤ) ∧
      μ (descriptor+2*j+1) = ((job j).2.val : ℤ) ∧ (job j).1.val < x.n ∧ (job j).2.val < x.p := by
    obtain ⟨hm,hr,_⟩ := hLoad j hj
    exact ⟨hm,hr,Finset.mem_range.mp (Finset.mem_filter.mp (job j).1.property).1,ZMod.val_lt _⟩
  refine (walshRightBatch_meets (fun j => (job j).1.val) (fun j => (job j).2.val)
    value hEntry (by omega) hFr hInvWord hSpace hTwo hStride (by omega) hSideWord hNWord hPWord
    hDesc hDst hSupport hPowers hDescDst hDescSupport hDescPowers hDstSupport hDstPowers
    hLoad' ?_).mono le_rfl ?_
  · intro j hj mem hframe
    let stride := 2^layout.outerBits
    let arena := output+j*stride
    change output+jobs*stride ≤ fr at hDst
    change Apart output (jobs*stride) support x.n at hDstSupport
    change Apart output (jobs*stride) powers layout.outerBits at hDstPowers
    change Apart cache (x.n*x.n) output (jobs*stride) at hCacheDst
    change (∀ i < fr, Outside output (j*stride) i → Outside support x.n i →
      Outside powers layout.outerBits i → mem i = μ i) at hframe
    have hUsed : j*stride ≤ jobs*stride := Nat.mul_le_mul_right _ hj.le
    have hUsed' : j*stride+stride ≤ jobs*stride := by
      simpa only [Nat.succ_eq_add_one,Nat.add_mul,Nat.one_mul] using Nat.mul_le_mul_right stride (Nat.succ_le_of_lt hj)
    have hApart : Apart support x.n arena stride := by
      unfold Apart at *
      dsimp [arena]
      omega
    have hApart' : Apart arena stride powers layout.outerBits := by
      unfold Apart at *
      dsimp [arena]
      omega
    have hCacheRead (k : ℕ) (hk : k < x.n*x.n) :
        mem (cache+k) = (-source (x.ac+k)) % (x.p : ℤ) := by
      rw [hframe _ (by omega) (by unfold Outside Apart at *; omega)
        (by unfold Outside Apart at *; omega) (by unfold Outside Apart at *; omega)]
      exact hCacheValues k hk
    have hArena : arena+stride ≤ lim.space := by
      dsimp [arena]
      omega
    refine (oracleWalshRightEncode_meets layout (coord j) (job j) (hLoad j hj).2.2 inverse
      unit hunit hinverse hEncode hRows hRow hSeed hEmit hMod hDense hFill hScatter hTransform
      hPow hLoop hStage hBlock (by omega) hTwo hSpace hModPre hSide hCache hSupport hFr hArena
      (by omega) hCacheSupport hApart hApart' hWord hInverseFit hCacheRead).mono le_rfl ?_
    rintro _ out ⟨_,hVal,_,hFrame⟩
    refine ⟨fun i hi => ?_,hFrame⟩
    simpa [value,hi,arena] using hVal ((walshWordIndex layout.outerBits).symm ⟨i,hi⟩)
  · rintro _ mem ⟨hValues,hFrame⟩
    refine ⟨fun j hj freq => ?_,hFrame⟩
    simpa [value,(walshWordIndex layout.outerBits freq).isLt] using
      hValues j hj _ (walshWordIndex layout.outerBits freq).isLt

end APSPResearch

end

/-! ### merged from `OracleWalshNativeScheduleVolume` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2
open scoped BigOperators

/-- One side of the concrete native schedule visits every vertex/residue
pair once, using the block that contains the vertex. -/
abbrev OracleWalshNativeJob (x : OracleInst) := Fin x.n × ZMod x.p

def oracleWalshNativeIndex (x : OracleInst) (v : Fin x.n) : ℕ :=
  (v.val/x.s)*(x.n*x.n)

theorem oracleWalshNativeBlock {x : OracleInst} (hs : 0 < x.s) (v : Fin x.n) :
    v.val ∈ FullFoldWalshRequest.blockIndices x (oracleWalshNativeIndex x v) := by
  have h := blockMajorWitnessIndex x.n x.s 0 v.val hs (by
    exact Nat.mul_pos (Nat.zero_lt_of_lt v.isLt) (Nat.zero_lt_of_lt v.isLt)) v.isLt
  dsimp only at h
  unfold FullFoldWalshRequest.blockIndices
  apply Finset.mem_filter.mpr
  exact ⟨Finset.mem_range.mpr v.isLt, by
    simpa only [oracleWalshNativeIndex, Nat.zero_add] using h.2.2⟩

/-- The packed address of each scheduled native job genuinely decodes to
that job; no call is assigned to a padded middle address. -/
theorem oracleWalshNativeJob_decodes {x : OracleInst} [NeZero x.p] (hs : 0 < x.s)
    (maxModulus : ℕ) (hm : 0 < maxModulus) (hp : x.p ≤ maxModulus)
    (job : OracleWalshNativeJob x) :
    let layout := oraclePackedLayout x (oracleWalshNativeIndex x job.1) maxModulus hm hp
    let t : FullFoldWalshRequest.blockIndices x (oracleWalshNativeIndex x job.1) × ZMod x.p :=
      (⟨job.1.val, oracleWalshNativeBlock hs job.1⟩, job.2)
    layout.middleDecode (layout.middleEmbed t) = some t := by
  intro layout t
  exact (decodeWalshAddress_correct _ _ layout.middleFits t _).2 rfl

/-- Summed padded transform volumes for one side of the native schedule. -/
def oracleWalshNativeVolume (x : OracleInst) [NeZero x.p] (maxModulus : ℕ)
    (hm : 0 < maxModulus) (hp : x.p ≤ maxModulus) : ℕ :=
  ∑ job : OracleWalshNativeJob x,
    2^(oraclePackedLayout x (oracleWalshNativeIndex x job.1) maxModulus hm hp).outerBits

theorem oracleWalshNativeVolume_eq (x : OracleInst) [NeZero x.p] (maxModulus : ℕ)
    (hm : 0 < maxModulus) (hp : x.p ≤ maxModulus) :
    oracleWalshNativeVolume x maxModulus hm hp =
      x.n*x.p*2^(oraclePackedLayout x 0 maxModulus hm hp).outerBits := by
  unfold oracleWalshNativeVolume
  rw [show (fun job : OracleWalshNativeJob x =>
      (2 : ℕ)^(oraclePackedLayout x (oracleWalshNativeIndex x job.1) maxModulus hm hp).outerBits) =
      (fun _ => (2 : ℕ)^(oraclePackedLayout x 0 maxModulus hm hp).outerBits) by rfl]
  simp [OracleWalshNativeJob, Fintype.card_prod, ZMod.card]

/-- For either side, full native enumeration fits within two outer-padding
copies of the unpadded number of vertex/residue/frequency triples. -/
theorem oracleWalshNativeVolume_le {x : OracleInst} [NeZero x.p] {maxModulus : ℕ}
    (hn : 0 < x.n) (hs : 0 < x.s) (hm : 0 < maxModulus) (hp : x.p ≤ maxModulus) :
    oracleWalshNativeVolume x maxModulus hm hp ≤
      2*x.n^2*maxModulus^2 := by
  let side := (oraclePackedLayout x 0 maxModulus hm hp).side
  have hpad : 2^(oraclePackedLayout x 0 maxModulus hm hp).outerBits ≤ 2*(x.n*side) :=
    (fullFoldAddressShape_overhead x.n x.s maxModulus hn hs hm).2.1.le
  have hside : side ≤ maxModulus :=
    (rationalPowerBlockSize_bounds maxModulus 1 2 hm (by decide) (by decide)).2
  rw [oracleWalshNativeVolume_eq]
  calc
    _ ≤ (x.n*maxModulus)*(2*(x.n*maxModulus)) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ hp)
        (hpad.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hside)))
    _ = _ := by ring

/-- A quadratic modulus volume cap gives exponent 2.1 throughout the
witness phases, independent of the choice of packed side. -/
theorem oracleWalshVolumeRate_of_square {n p volume : ℕ}
    (hn : 0 < n) (hvolume : volume ≤ 2*n^2*p^2)
    (A phase : ℝ) (_hA : 0 ≤ A)
    (hphase : phase ≤ fullFoldWitnessBlockExponent)
    (hmod : (p : ℝ) ≤ A*(n : ℝ)^phase) :
    (volume : ℝ) ≤ 2*A^2*(n : ℝ)^(21/10 : ℝ) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < n := by positivity
  have hpow : (n : ℝ)^(2+2*phase : ℝ) ≤ (n : ℝ)^(21/10 : ℝ) := by
    apply Real.rpow_le_rpow_of_exponent_le hn1
    norm_num [fullFoldWitnessBlockExponent] at hphase ⊢
    linarith
  calc
    _ ≤ 2*(n : ℝ)^2*(p : ℝ)^2 := by
      exact_mod_cast hvolume
    _ ≤ 2*(n : ℝ)^2*(A*(n : ℝ)^phase)^2 := by gcongr
    _ = 2*A^2*(n : ℝ)^(2+2*phase : ℝ) := by
      rw [mul_pow, ← Real.rpow_natCast ((n : ℝ)^phase) 2, ← Real.rpow_mul hnpos.le]
      have he : (n : ℝ)^2 = (n : ℝ)^(2 : ℝ) := (Real.rpow_natCast _ 2).symm
      rw [he, show phase*(2 : ℕ) = 2*phase by norm_num; ring, Real.rpow_add hnpos]
      ring
    _ ≤ _ := by gcongr


/-- All scheduled outer transforms together have exponent at most 2.1
when the packing modulus is at any phase of the saved witness. The modulus
prefactor is kept explicit for the prime-pool ledger. -/
theorem oracleWalshNativeVolume_phase {x : OracleInst} [NeZero x.p] {maxModulus : ℕ}
    (hn : 0 < x.n) (hs : 0 < x.s) (hm : 0 < maxModulus) (hp : x.p ≤ maxModulus)
    (A phase : ℝ) (_hA : 0 ≤ A)
    (hphase : phase ≤ fullFoldWitnessBlockExponent)
    (hmod : (maxModulus : ℝ) ≤ A*(x.n : ℝ)^phase) :
    (oracleWalshNativeVolume x maxModulus hm hp : ℝ) ≤ 2*A^2*(x.n : ℝ)^(21/10 : ℝ) := by
  exact oracleWalshVolumeRate_of_square hn (oracleWalshNativeVolume_le hn hs hm hp)
    A phase _hA hphase hmod

open APSP.PriceCertificate in
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
/-- The native schedule's coarse volume exponent 2.1 fits the high encoder
entry of the saved ledger at every prime phase. -/
theorem savedHighEncoder_volumeExponent {phase : ℝ}
    (h0 : 0 ≤ phase) :
    (9/4 : ℝ) ≤
      3-(savedFullFoldPhaseSavings phase).get ⟨7, by simp [savedFullFoldPhaseSavings]⟩ := by
  let c : ℚ := 10107/1000
  let v : ℚ := 8024864471460624/10^17
  have hg := PriceTreeReplay.primeGain_sound c v (by norm_num [c]) (by norm_num [v]) (by norm_num [v])
  have hgain : PriceTreeReplay.realPrimeGain c v ≤ 1 := by
    apply hg.2.trans
    norm_cast
    decide +kernel
  have hlog : Real.log (9107/1000 : ℝ) ≤ Real.log (10107/1000 : ℝ) :=
    Real.log_le_log (by norm_num) (by norm_num)
  have hlog0 : 0 ≤ Real.log (9107/1000 : ℝ) := Real.log_nonneg (by norm_num)
  have hdiff : 0 ≤ (10107/1000 : ℝ)*Real.log (10107/1000) -
      (9107/1000 : ℝ)*Real.log (9107/1000) := by
    linarith only [mul_le_mul_of_nonneg_left hlog (by norm_num : (0 : ℝ) ≤ 10107/1000), hlog0]
  have hdiv : 0 ≤ ((10107/1000 : ℝ)*Real.log (10107/1000) -
      (9107/1000 : ℝ)*Real.log (9107/1000))/(2*Real.log 2) :=
    div_nonneg hdiff (by positivity)
  have hband : (9107/1000 : ℝ) ≤ savedFullFoldBandRate := by
    unfold savedFullFoldBandRate
    linarith
  have hmult := mul_le_mul_of_nonneg_left (show (8 : ℝ) ≤
      savedFullFoldBandRate-PriceTreeReplay.realPrimeGain c v by linarith)
    (show 0 ≤ fullFoldWitnessBlockExponent+phase by
      unfold fullFoldWitnessBlockExponent; positivity)
  norm_num [savedFullFoldPhaseSavings, fullFoldWitnessBlockExponent, c, v] at hmult ⊢
  linarith only [hmult, h0]

/-- Fixed cutoff and gap constants give a uniform modulus prefactor
over all factor counts in the witness schedule. -/
theorem oracleWalshWitnessModulus_fixedPrefactor {n cutoff gapBits : ℕ}
    (hn : 1 ≤ n) (hcut : 2 ≤ cutoff) (hgap : 1 ≤ gapBits)
    (factors : List ℕ) (hlen : factors.length ≤ fullFoldWitnessPrimeRounds)
    (hpool : ∀ p ∈ factors, p ∈ foldedPrimePoolList
      (foldedPrimePoolStart cutoff gapBits (fullFoldWitnessBlock n) fullFoldWitnessPrimeRounds)) :
    let A := (4*cutoff+144*gapBits : ℝ)^fullFoldWitnessPrimeRounds
    let phase := fullFoldWitnessBlockExponent * (factors.length : ℝ) / fullFoldWitnessPrimeRounds
    phase ≤ fullFoldWitnessBlockExponent ∧ (factors.prod : ℝ) ≤ A*(n : ℝ)^phase := by
  intro A
  let phase := fullFoldWitnessBlockExponent * (factors.length : ℝ) / fullFoldWitnessPrimeRounds
  have hpos : 0 < (fullFoldWitnessPrimeRounds : ℝ) := by
    norm_num [fullFoldWitnessPrimeRounds]
  have hb0 : 0 ≤ fullFoldWitnessBlockExponent := by unfold fullFoldWitnessBlockExponent; positivity
  have hphase : phase ≤ fullFoldWitnessBlockExponent := by
    apply (div_le_iff₀ hpos).mpr
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hlen) hb0
  have hbase : (1 : ℝ) ≤ 4*cutoff+144*gapBits := by
    have hcutR : (2 : ℝ) ≤ cutoff := by exact_mod_cast hcut
    linarith only [hcutR, Nat.cast_nonneg (α := ℝ) gapBits]
  have hA : (4*cutoff+144*gapBits : ℝ)^factors.length ≤ A :=
    pow_le_pow_right₀ hbase hlen
  have hmod := (fullFoldWitnessSchedule_rate hn hcut hgap factors hpool).2.1
  have hmod' : (factors.prod : ℝ) ≤ A*(n : ℝ)^phase :=
    hmod.trans (mul_le_mul_of_nonneg_right hA (by positivity))
  exact ⟨hphase, hmod'⟩

open APSP.PriceCertificate in
/-- For the actual witness prime pool and the one-sided native all-block
call set, the materialized volume has exponent at most 2.1. -/
theorem oracleWalshNativeVolume_witnessRate {x : OracleInst} [NeZero x.p]
    {cutoff gapBits : ℕ} (hn : 1 ≤ x.n) (hs : 0 < x.s)
    (hcut : 2 ≤ cutoff) (hgap : 1 ≤ gapBits)
    (factors : List ℕ) (hm : 0 < factors.prod) (hp : x.p ≤ factors.prod)
    (hlen : factors.length ≤ fullFoldWitnessPrimeRounds)
    (hpool : ∀ p ∈ factors, p ∈ foldedPrimePoolList
      (foldedPrimePoolStart cutoff gapBits (fullFoldWitnessBlock x.n) fullFoldWitnessPrimeRounds)) :
    let A := (4*cutoff+144*gapBits : ℝ)^fullFoldWitnessPrimeRounds
    (oracleWalshNativeVolume x factors.prod hm hp : ℝ) ≤
      (2*A^2)*(x.n : ℝ)^(21/10 : ℝ) := by
  intro A
  obtain ⟨hphase, hmod⟩ := oracleWalshWitnessModulus_fixedPrefactor hn hcut hgap factors hlen hpool
  exact oracleWalshNativeVolume_phase (by omega) hs hm hp A _
    (by unfold A; positivity) hphase hmod

open APSP.PriceCertificate in
/-- For the actual witness prime pool and the one-sided native all-block
call set, the materialized volume meets the saved high encoder rate. -/
theorem oracleWalshNativeVolume_savedHighEncoder {x : OracleInst} [NeZero x.p]
    {cutoff gapBits : ℕ} (hn : 1 ≤ x.n) (hs : 0 < x.s)
    (hcut : 2 ≤ cutoff) (hgap : 1 ≤ gapBits)
    (factors : List ℕ) (hm : 0 < factors.prod) (hp : x.p ≤ factors.prod)
    (hlen : factors.length ≤ fullFoldWitnessPrimeRounds)
    (hpool : ∀ p ∈ factors, p ∈ foldedPrimePoolList
      (foldedPrimePoolStart cutoff gapBits (fullFoldWitnessBlock x.n) fullFoldWitnessPrimeRounds)) :
    let phase := fullFoldWitnessBlockExponent * (factors.length : ℝ) / fullFoldWitnessPrimeRounds
    let A := (4*cutoff+144*gapBits : ℝ)^fullFoldWitnessPrimeRounds
    (oracleWalshNativeVolume x factors.prod hm hp : ℝ) ≤
      (2*A^2)*(x.n : ℝ)^(3-(savedFullFoldPhaseSavings phase).get
        ⟨7, by simp [savedFullFoldPhaseSavings]⟩) := by
  intro phase A
  have hphase0 : 0 ≤ phase := by unfold phase fullFoldWitnessBlockExponent; positivity
  exact (oracleWalshNativeVolume_witnessRate hn hs hcut hgap factors hm hp hlen hpool).trans
    (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn)
        (le_trans (by norm_num : (21/10 : ℝ) ≤ 9/4) (savedHighEncoder_volumeExponent hphase0)))
      (by positivity))

/-- The actual left adapter's BC scan, zero fill and support scatter are
bounded by a constant times the padded outer row width. -/
theorem oracleWalshLeftEncoderTime_split {n bits : ℕ} (hn : n ≤ 2^bits) :
    walshLeftEncoderTime n bits ≤ walshButterflyInitTime bits+316*2^bits := by
  have h1 : 1 ≤ (2 : ℕ)^bits := Nat.succ_le_of_lt (by positivity)
  have hdata := Nat.mul_le_mul_left 187 hn
  have hfixed := Nat.mul_le_mul_left 116 h1
  unfold walshLeftEncoderTime walshEncodeSupportTime walshSupportScatterTime fillTime
  omega

/-- Summing the complete per-job executable left-adapter budgets charges
all support construction in addition to butterfly fuel. -/
theorem oracleWalshNativeLeftFuel_split {x : OracleInst} [NeZero x.p] {maxModulus : ℕ}
    (hm : 0 < maxModulus) (hp : x.p ≤ maxModulus) :
    let bits := fun job : OracleWalshNativeJob x =>
      (oraclePackedLayout x (oracleWalshNativeIndex x job.1) maxModulus hm hp).outerBits
    (∑ job, walshLeftEncoderTime x.n (bits job)) ≤
      (∑ job, walshButterflyInitTime (bits job))+316*oracleWalshNativeVolume x maxModulus hm hp := by
  intro bits
  calc
    _ ≤ ∑ job, (walshButterflyInitTime (bits job)+316*2^(bits job)) := by
      apply Finset.sum_le_sum
      intro job _
      let layout := oraclePackedLayout x (oracleWalshNativeIndex x job.1) maxModulus hm hp
      have hcap : x.n ≤ 2^bits job :=
        (Nat.le_mul_of_pos_right x.n layout.sidePos).trans layout.outerFits
      exact oracleWalshLeftEncoderTime_split hcap
    _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum]; rfl


open APSP.PriceCertificate in
/-- The high-encoder charge depends only on the materialized native row
width and its volume, so it applies to any admissible packed side. -/
theorem oracleWalshNativeLeftBatchFuel_of_volume (C : ℝ) (hC : 1 ≤ C) :
    ∃ K N : ℝ, 0 ≤ K ∧ ∀ (n p bits : ℕ) (phase : ℝ),
      1 ≤ n → 0 < p → N ≤ n → 0 ≤ phase → n ≤ 2^bits →
      ((n*p*2^bits : ℕ) : ℝ) ≤ C*(n : ℝ)^(21/10 : ℝ) →
      ((n*p*(walshLeftEncoderTime n bits+70)+20 : ℕ) : ℝ) ≤
        K*(n : ℝ)^(3-(savedFullFoldPhaseSavings phase).get
          ⟨7, by simp [savedFullFoldPhaseSavings]⟩-
          fullFoldWitnessBlockExponent/fullFoldWitnessPrimeRounds) := by
  obtain ⟨L, hL, hE⟩ := walshEncoderFuel_le_power_eventually (ι := ℕ) C (1/100)
    hC (by norm_num)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hE
  refine ⟨L+406*C, N, by linarith, ?_⟩
  intro n p bits phase hn hp hnx hphase houter hvol
  let jobs := n*p
  have hvol' : (∑ j ∈ Finset.range jobs, ((2^(fun _ : ℕ => bits) j : ℕ) : ℝ)) ≤
      C*(n : ℝ)^(21/10 : ℝ) := by
    simpa [jobs, Nat.cast_mul] using hvol
  have hcompute := hN (n : ℝ) hnx (Finset.range jobs) (fun _ => bits) (21/10)
    (by norm_num) hvol'
  have hcompute' : ((jobs*walshButterflyInitTime bits : ℕ) : ℝ) ≤ L*(n : ℝ)^(211/100 : ℝ) := by
    norm_num at hcompute ⊢
    simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_mul] using hcompute
  have hpos : 0 < jobs := Nat.mul_pos (by omega) hp
  have hconst : 20 ≤ 20*(jobs*2^bits) := by
    simpa using Nat.mul_le_mul_left 20 (Nat.succ_le_of_lt (Nat.mul_pos hpos (by positivity)))
  have hstep := oracleWalshLeftEncoderTime_split houter
  have htotal : jobs*(walshLeftEncoderTime n bits+70)+20 ≤
      jobs*walshButterflyInitTime bits+406*(jobs*2^bits) := by
    calc
      _ ≤ jobs*(walshButterflyInitTime bits+316*2^bits+70)+20 := by gcongr
      _ = jobs*walshButterflyInitTime bits+316*(jobs*2^bits)+70*jobs+20 := by ring
      _ ≤ jobs*walshButterflyInitTime bits+316*(jobs*2^bits)+70*(jobs*2^bits)+20*(jobs*2^bits) := by
        have hjob : jobs ≤ jobs*2^bits := Nat.le_mul_of_pos_right _ (by positivity)
        gcongr
      _ = _ := by ring
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hr := savedHighEncoder_volumeExponent hphase
  have hallow : (211/100 : ℝ) ≤
      3-(savedFullFoldPhaseSavings phase).get ⟨7, by simp [savedFullFoldPhaseSavings]⟩-
        fullFoldWitnessBlockExponent/fullFoldWitnessPrimeRounds := by
    norm_num [fullFoldWitnessBlockExponent, fullFoldWitnessPrimeRounds] at hr ⊢
    linarith only [hr]
  have hvolR : ((jobs*2^bits : ℕ) : ℝ) ≤ C*(n : ℝ)^(211/100 : ℝ) :=
    hvol.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hnR (by norm_num)) (by linarith))
  calc
    _ ≤ ((jobs*walshButterflyInitTime bits : ℕ) : ℝ)+406*((jobs*2^bits : ℕ) : ℝ) := by
      exact_mod_cast htotal
    _ ≤ (L+406*C)*(n : ℝ)^(211/100 : ℝ) := by
      rw [show (L+406*C)*(n : ℝ)^(211/100 : ℝ) =
        L*(n : ℝ)^(211/100 : ℝ)+406*(C*(n : ℝ)^(211/100 : ℝ)) by ring]
      exact add_le_add hcompute' (mul_le_mul_of_nonneg_left hvolR (by norm_num))
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hnR hallow) (by linarith)


open APSP.PriceCertificate in
/-- For the actual native left-call volume, the complete left batch fuel can
pay the trial-pool multiplicity before reaching the saved high encoder
entry. The volume premise is supplied by the witness-rate lemma. -/
theorem oracleWalshNativeLeftBatchFuel_savedTrial (C : ℝ) (hC : 1 ≤ C) :
    ∃ K N : ℝ, 0 ≤ K ∧ ∀ (x : OracleInst) [NeZero x.p]
      (maxModulus : ℕ) (hm : 0 < maxModulus) (hp : x.p ≤ maxModulus)
      (phase : ℝ), 1 ≤ x.n → N ≤ x.n → 0 ≤ phase →
      (oracleWalshNativeVolume x maxModulus hm hp : ℝ) ≤ C*(x.n : ℝ)^(21/10 : ℝ) →
      let bits := (oraclePackedLayout x 0 maxModulus hm hp).outerBits
      ((x.n*x.p*(walshLeftEncoderTime x.n bits+70)+20 : ℕ) : ℝ) ≤
        K*(x.n : ℝ)^(3-(savedFullFoldPhaseSavings phase).get
          ⟨7, by simp [savedFullFoldPhaseSavings]⟩-
          fullFoldWitnessBlockExponent/fullFoldWitnessPrimeRounds) := by
  obtain ⟨K, N, hK, hbudget⟩ := oracleWalshNativeLeftBatchFuel_of_volume C hC
  refine ⟨K, N, hK, ?_⟩
  intro x inst maxModulus hm hp phase hn hnx hphase hvol bits
  let layout := oraclePackedLayout x 0 maxModulus hm hp
  have hfit : x.n ≤ 2^bits :=
    (Nat.le_mul_of_pos_right x.n layout.sidePos).trans layout.outerFits
  rw [oracleWalshNativeVolume_eq] at hvol
  exact hbudget x.n x.p bits phase hn (NeZero.pos _) hnx hphase hfit hvol

open APSP.PriceCertificate in
/-- End-to-end left encoder charge for the one-sided native schedule and
the actual fixed witness prime pool. All materialized-volume premises are
discharged by the schedule's enumerated vertex/residue jobs. -/
theorem oracleWalshNativeLeftBatchFuel_witness (cutoff gapBits : ℕ)
    (hcutoff : 2 ≤ cutoff) (hgap : 1 ≤ gapBits) :
    ∃ K N : ℝ, 0 ≤ K ∧ ∀ (x : OracleInst) [NeZero x.p]
      (factors : List ℕ) (hm : 0 < factors.prod) (hp : x.p ≤ factors.prod),
      1 ≤ x.n → N ≤ x.n → 0 < x.s → factors.length ≤ fullFoldWitnessPrimeRounds →
      (∀ p ∈ factors, p ∈ foldedPrimePoolList
        (foldedPrimePoolStart cutoff gapBits (fullFoldWitnessBlock x.n) fullFoldWitnessPrimeRounds)) →
      let phase := fullFoldWitnessBlockExponent * (factors.length : ℝ) / fullFoldWitnessPrimeRounds
      let bits := (oraclePackedLayout x 0 factors.prod hm hp).outerBits
      ((x.n*x.p*(walshLeftEncoderTime x.n bits+70)+20 : ℕ) : ℝ) ≤
        K*(x.n : ℝ)^(3-(savedFullFoldPhaseSavings phase).get
          ⟨7, by simp [savedFullFoldPhaseSavings]⟩-
          fullFoldWitnessBlockExponent/fullFoldWitnessPrimeRounds) := by
  let A := (4*cutoff+144*gapBits : ℝ)^fullFoldWitnessPrimeRounds
  have hA : 1 ≤ A := by
    apply one_le_pow₀
    have hcut : (2 : ℝ) ≤ cutoff := by exact_mod_cast hcutoff
    linarith only [hcut, Nat.cast_nonneg (α := ℝ) gapBits]
  have hC : 1 ≤ 2*A^2 := by nlinarith [sq_nonneg (A-1)]
  obtain ⟨K, N, hK, hbudget⟩ := oracleWalshNativeLeftBatchFuel_savedTrial _ hC
  refine ⟨K, N, hK, ?_⟩
  intro x inst factors hm hp hn hnx hs hlen hpool phase bits
  have hphase : 0 ≤ phase := by unfold phase fullFoldWitnessBlockExponent; positivity
  exact hbudget x factors.prod hm hp phase hn hnx hphase
    (oracleWalshNativeVolume_witnessRate hn hs hcutoff hgap factors hm hp hlen hpool)


/-- The right seed uses a signed product below p². The packed outer width
bounds its binary division depth whenever p fits in the packed square. -/
theorem oracleWalshRightSeedTime_le_outerBits {p bits : ℕ}
    (hp : p ≤ 2^(2*bits)) :
    oracleSparseRightSeedTime p ≤ 172*bits+146 := by
  have h1 : 1 ≤ (2 : ℕ)^(4*bits) := Nat.succ_le_of_lt (by positivity)
  have hpp : p*p ≤ (2 : ℕ)^(4*bits) := by
    calc
      _ ≤ 2^(2*bits)*2^(2*bits) := Nat.mul_le_mul hp hp
      _ = _ := by rw [← pow_add]; congr 1; omega
  have hsum : p*p+1 ≤ (2 : ℕ)^(4*bits+1) := by rw [pow_succ]; omega
  have hlog := Nat.log_mono_right (b := 2) hsum
  rw [Nat.log_pow (by decide)] at hlog
  unfold oracleSparseRightSeedTime
  omega

/-- The full right batch charge is bounded by four times the corresponding
left charge, including the logarithmic modular seed computation. -/
theorem oracleWalshRightBatchTime_le_left {jobs n p bits : ℕ}
    (hn : n ≤ 2^bits) (hp : p ≤ 2^(2*bits)) :
    walshRightBatchTime jobs n p bits ≤
      4*(jobs*(walshLeftEncoderTime n bits+70)+20) := by
  have hb : 64*(bits*2^bits) ≤ walshButterflyInitTime bits := by
    unfold walshButterflyInitTime walshButterflyLoopTime
    have he : bits*(64*2^bits+110) = 64*(bits*2^bits)+110*bits := by ring
    rw [he]
    omega
  have hseed := oracleWalshRightSeedTime_le_outerBits hp
  have hrate : n*(oracleSparseRightSeedTime p+170) ≤
      3*walshButterflyInitTime bits + 320*n := by
    have hn' := Nat.mul_le_mul_left bits hn
    have hcalc : n*(172*bits+316) = 172*(bits*n)+316*n := by ring
    refine (Nat.mul_le_mul_left n (show oracleSparseRightSeedTime p+170 ≤ 172*bits+316 by omega)).trans ?_
    rw [hcalc]
    omega
  have hprep : walshButterflyInitTime bits ≤ walshEncodeSupportTime n bits := by
    unfold walshEncodeSupportTime
    omega
  have hcall : oracleWalshRightEncodeTime n p bits ≤ 4*walshLeftEncoderTime n bits := by
    unfold oracleWalshRightEncodeTime walshLeftEncoderTime
    omega
  unfold walshRightBatchTime
  calc
    _ ≤ jobs*(4*(walshLeftEncoderTime n bits+70))+20 := by
      exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) _
    _ ≤ _ := by rw [Nat.mul_left_comm jobs 4, Nat.mul_add]; omega

open APSP.PriceCertificate in
/-- End-to-end right encoder charge for the same native witness schedule.
The pool exponent is already reserved in the per-trial charge. -/
theorem oracleWalshNativeRightBatchFuel_witness (cutoff gapBits : ℕ)
    (hcutoff : 2 ≤ cutoff) (hgap : 1 ≤ gapBits) :
    ∃ K N : ℝ, 0 ≤ K ∧ ∀ (x : OracleInst) [NeZero x.p]
      (factors : List ℕ) (hm : 0 < factors.prod) (hp : x.p ≤ factors.prod),
      1 ≤ x.n → N ≤ x.n → 0 < x.s → factors.length ≤ fullFoldWitnessPrimeRounds →
      (∀ p ∈ factors, p ∈ foldedPrimePoolList
        (foldedPrimePoolStart cutoff gapBits (fullFoldWitnessBlock x.n) fullFoldWitnessPrimeRounds)) →
      let phase := fullFoldWitnessBlockExponent * (factors.length : ℝ) / fullFoldWitnessPrimeRounds
      let bits := (oraclePackedLayout x 0 factors.prod hm hp).outerBits
      (walshRightBatchTime (x.n*x.p) x.n x.p bits : ℝ) ≤
        K*(x.n : ℝ)^(3-(savedFullFoldPhaseSavings phase).get
          ⟨7, by simp [savedFullFoldPhaseSavings]⟩-
          fullFoldWitnessBlockExponent/fullFoldWitnessPrimeRounds) := by
  obtain ⟨K, N, hK, hbudget⟩ := oracleWalshNativeLeftBatchFuel_witness cutoff gapBits hcutoff hgap
  refine ⟨4*K, N, by positivity, ?_⟩
  intro x inst factors hm hp hn hnx hs hlen hpool phase bits
  let layout := oraclePackedLayout x 0 factors.prod hm hp
  have hrow : x.n ≤ 2^bits :=
    (Nat.le_mul_of_pos_right x.n layout.sidePos).trans layout.outerFits
  have hside : layout.side ≤ 2^bits :=
    (Nat.le_mul_of_pos_left layout.side (by omega : 0 < x.n)).trans layout.outerFits
  have hsquare : x.p ≤ 2^(2*bits) := by
    rw [two_mul, pow_add]
    exact layout.squareFits.trans (Nat.mul_le_mul hside hside)
  have hc := hbudget x factors hm hp hn hnx hs hlen hpool
  calc
    _ ≤ 4*((x.n*x.p*(walshLeftEncoderTime x.n bits+70)+20 : ℕ) : ℝ) := by
      exact_mod_cast oracleWalshRightBatchTime_le_left (jobs := x.n*x.p) hrow hsquare
    _ ≤ _ := by rw [mul_assoc (4 : ℝ) K]; exact mul_le_mul_of_nonneg_left hc (by norm_num : (0 : ℝ) ≤ 4)


open APSP.PriceCertificate in
/-- Both witness encoder batch charges apply to any packed square with
rounding comparable to its unpadded outer addresses. The geometry uses
the actual trial modulus, so a modularly invertible side has no extra
exponent cost. -/
theorem oracleWalshNativeBatchFuel_of_packedSide (cutoff gapBits : ℕ)
    (hcutoff : 2 ≤ cutoff) (hgap : 1 ≤ gapBits) :
    ∃ K N : ℝ, 0 ≤ K ∧ ∀ (n p side bits : ℕ) (factors : List ℕ),
      1 ≤ n → N ≤ n → 0 < p → 0 < side → side ≤ p → p ≤ side*side →
      n*side ≤ 2^bits → 2^bits ≤ 2*(n*side) →
      p ≤ factors.prod → factors.length ≤ fullFoldWitnessPrimeRounds →
      (∀ q ∈ factors, q ∈ foldedPrimePoolList
        (foldedPrimePoolStart cutoff gapBits (fullFoldWitnessBlock n) fullFoldWitnessPrimeRounds)) →
      let phase := fullFoldWitnessBlockExponent * (factors.length : ℝ) / fullFoldWitnessPrimeRounds
      let rate := 3-(savedFullFoldPhaseSavings phase).get
        ⟨7, by simp [savedFullFoldPhaseSavings]⟩-
        fullFoldWitnessBlockExponent/fullFoldWitnessPrimeRounds
      ((n*p*(walshLeftEncoderTime n bits+70)+20 : ℕ) : ℝ) ≤ K*(n : ℝ)^rate ∧
      (walshRightBatchTime (n*p) n p bits : ℝ) ≤ (4*K)*(n : ℝ)^rate := by
  let A := (4*cutoff+144*gapBits : ℝ)^fullFoldWitnessPrimeRounds
  have hA : 1 ≤ A := by
    apply one_le_pow₀
    have hcut : (2 : ℝ) ≤ cutoff := by exact_mod_cast hcutoff
    linarith only [hcut, Nat.cast_nonneg (α := ℝ) gapBits]
  have hC : 1 ≤ 2*A^2 := by nlinarith [sq_nonneg (A-1)]
  obtain ⟨K, N, hK, hbudget⟩ := oracleWalshNativeLeftBatchFuel_of_volume _ hC
  refine ⟨K, N, hK, ?_⟩
  intro n p side bits factors hn hlarge hp hs hsp hps hwidth hpad hprod hlen hpool phase rate
  obtain ⟨hphase, hmod⟩ := oracleWalshWitnessModulus_fixedPrefactor hn hcutoff hgap factors hlen hpool
  have hphase0 : 0 ≤ phase := by unfold phase fullFoldWitnessBlockExponent; positivity
  have hrow : n ≤ 2^bits := (Nat.le_mul_of_pos_right n hs).trans hwidth
  have hside : side ≤ 2^bits :=
    (Nat.le_mul_of_pos_left side (by omega : 0 < n)).trans hwidth
  have hsq : p ≤ 2^(2*bits) := by
    rw [two_mul, pow_add]
    exact hps.trans (Nat.mul_le_mul hside hside)
  have hvolume : n*p*2^bits ≤ 2*n^2*p^2 := by
    calc
      _ ≤ n*p*(2*(n*p)) :=
        Nat.mul_le_mul_left _ (hpad.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hsp)))
      _ = _ := by ring
  have hv := oracleWalshVolumeRate_of_square (n := n) (p := p) (by omega)
    hvolume A phase (by linarith) hphase ((by exact_mod_cast hprod :
      (p : ℝ) ≤ factors.prod).trans hmod)
  have hleft := hbudget n p bits phase hn hp hlarge hphase0 hrow hv
  refine ⟨hleft, ?_⟩
  calc
    _ ≤ 4*((n*p*(walshLeftEncoderTime n bits+70)+20 : ℕ) : ℝ) := by
      exact_mod_cast oracleWalshRightBatchTime_le_left (jobs := n*p) hrow hsq
    _ ≤ _ := by rw [mul_assoc (4 : ℝ) K]; exact mul_le_mul_of_nonneg_left hleft (by norm_num)

end APSPResearch

end

/-! ### merged from `OracleWalshNativeRead` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2

/-- Block-independent dimensions and the fit proofs needed for every block. -/
structure OracleWalshUniformLayout (x : OracleInst) where
  side : ℕ
  middleBits : ℕ
  outerBits : ℕ
  sidePos : 0 < side
  squareFits : x.p ≤ side*side
  middleFits : ∀ index : ℕ,
    min x.s (x.n-(index/(x.n*x.n))*x.s)*x.p ≤ 2^middleBits*2^middleBits
  outerFits : x.n*side ≤ 2^outerBits

def OracleWalshUniformLayout.atBlock {x : OracleInst} (shape : OracleWalshUniformLayout x)
    (index : ℕ) : OraclePackedLayout x index :=
  ⟨shape.side, shape.middleBits, shape.outerBits, shape.sidePos, shape.squareFits,
    shape.middleFits index, shape.outerFits⟩

/-- A live packed address reads the coefficient stored for its vertex and
residue. The packed block index affects decoding, while the source column
and outer-frequency order depend only on the decoded pair. -/
theorem oracleWalshUniformNativeRead_eq {x : OracleInst} [NeZero x.p]
    (hs : 0 < x.s) {index : ℕ} (shape : OracleWalshUniformLayout x)
    (μ : ℕ → ℤ) (right : Bool)
    (h : FoldMiddle shape.middleBits) (f : Fin shape.outerBits → Bool)
    (table : OracleWalshNativeJob x → (Fin shape.outerBits → Bool) → ℤ)
    (hTable : ∀ (job : OracleWalshNativeJob x)
      (f' : Fin shape.outerBits → Bool),
      let idx := oracleWalshNativeIndex x job.1
      let layout := shape.atBlock idx
      let t : FullFoldWalshRequest.blockIndices x idx × ZMod x.p :=
        (⟨job.1.val, oracleWalshNativeBlock hs job.1⟩, job.2)
      table job f' = ∑ a, binaryWalsh a f' *
        (if right then layout.right μ (layout.middleEmbed t) a
         else layout.left μ (layout.middleEmbed t) a)) :
    let layout := shape.atBlock index
    (∑ a, binaryWalsh a f * (if right then layout.right μ h a else layout.left μ h a)) =
      match layout.middleDecode h with
      | none => 0
      | some t => table (⟨t.1.val, Finset.mem_range.mp (Finset.mem_filter.mp t.1.property).1⟩, t.2) f := by
  intro layout
  cases hd : layout.middleDecode h with
  | none => exact oraclePackedWalshCoefficient_padding layout μ hd right f
  | some t =>
    let v : Fin x.n := ⟨t.1.val, Finset.mem_range.mp (Finset.mem_filter.mp t.1.property).1⟩
    let job : OracleWalshNativeJob x := (v, t.2)
    let idx := oracleWalshNativeIndex x v
    let native := shape.atBlock idx
    let nt : FullFoldWalshRequest.blockIndices x idx × ZMod x.p :=
      (⟨v.val, oracleWalshNativeBlock hs v⟩, t.2)
    have hdecode : native.middleDecode (native.middleEmbed nt) = some nt :=
      (decodeWalshAddress_correct _ _ native.middleFits nt _).2 rfl
    change _ = table job f
    rw [hTable job f]
    apply Finset.sum_congr rfl
    intro a _
    change binaryWalsh a f * _ = binaryWalsh a f *
      (if right then native.right μ (native.middleEmbed nt) a else native.left μ (native.middleEmbed nt) a)
    congr 1
    have hout : native.outerDecode a = layout.outerDecode a := rfl
    cases right <;>
      simp only [Bool.false_eq_true, ite_false, ite_true, OraclePackedLayout.left,
        OraclePackedLayout.right, fullFoldWalshLeftOperand, fullFoldWalshRightOperand,
        hd, hdecode, hout] <;> cases layout.outerDecode a <;> rfl

/-- Rank under the vertex-major descriptor schedule. -/
def oracleWalshNativeRow {x : OracleInst} (job : OracleWalshNativeJob x) : ℕ :=
  job.1.val*x.p+job.2.val

theorem oracleWalshNativeRow_lt {x : OracleInst} [NeZero x.p] (job : OracleWalshNativeJob x) :
    oracleWalshNativeRow job < x.n*x.p := by
  unfold oracleWalshNativeRow
  calc
    _ < job.1.val*x.p+x.p := Nat.add_lt_add_left (ZMod.val_lt job.2) _
    _ = (job.1.val+1)*x.p := by rw [Nat.add_mul, Nat.one_mul]
    _ ≤ _ := Nat.mul_le_mul_right _ job.1.isLt

theorem oracleWalshNativeCoefficientRank_lt {x : OracleInst} [NeZero x.p] {bits : ℕ}
    (job : OracleWalshNativeJob x) (frequency : Fin bits → Bool) :
    walshBatchCoefficientRank (oracleWalshNativeRow job) frequency < (x.n*x.p)*2^bits :=
  walshBatchCoefficientRank_lt (oracleWalshNativeRow_lt job) frequency

/-- A block encoder can write directly to its slice of a shared table.
The block-local offset plus the slice start is the native reader's offset. -/
theorem oracleWalshNativeCoefficientRank_block {x : OracleInst} {index bits : ℕ}
    [NeZero x.p] (t : FullFoldWalshRequest.blockIndices x index × ZMod x.p)
    (f : Fin bits → Bool) :
    let job : OracleWalshNativeJob x :=
      (⟨t.1.val, Finset.mem_range.mp (Finset.mem_filter.mp t.1.property).1⟩, t.2)
    walshBatchCoefficientRank (oracleWalshNativeRow job) f =
      (walshMiddleBlockStart x index*x.p)*2^bits +
      walshBatchCoefficientRank ((OraclePackedLayout.middleRank (x := x) (index := index)) t).val f := by
  intro job
  have hstart : walshMiddleBlockStart x index ≤ t.1.val :=
    (Finset.mem_filter.mp t.1.property).2.1
  have hvertex : walshMiddleBlockStart x index+(t.1.val-walshMiddleBlockStart x index) = t.1.val :=
    Nat.add_sub_of_le hstart
  have hrow : oracleWalshNativeRow job = walshMiddleBlockStart x index*x.p +
      ((OraclePackedLayout.middleRank (x := x) (index := index)) t).val := by
    rw [walshMiddleBlock_rank]
    change t.1.val*x.p+t.2.val = _
    rw [← Nat.add_assoc, ← Nat.add_mul, hvertex]
  rw [hrow]
  unfold walshBatchCoefficientRank
  rw [Nat.add_mul, Nat.add_assoc]

end APSPResearch

end

/-! ### merged from `OracleWalshUnitRead` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2

/-- Every block of one trial shares the same power-of-two digit width. -/
def oracleWalshUnitUniformLayout (x : OracleInst) (hp : 0 < x.p) : OracleWalshUniformLayout x :=
  let base := oracleUnitPackedLayout x 0 hp
  ⟨base.side, base.middleBits, base.outerBits, base.sidePos, base.squareFits,
    fun index => (oracleUnitPackedLayout x index hp).middleFits, base.outerFits⟩

@[simp] theorem oracleWalshUnitUniformLayout_atBlock (x : OracleInst) (hp : 0 < x.p) (index : ℕ) :
    (oracleWalshUnitUniformLayout x hp).atBlock index = oracleUnitPackedLayout x index hp := rfl

/-- The abstract value implemented by one row of the native encoder batch. -/
def oracleWalshUnitNativeCoefficient {x : OracleInst} [NeZero x.p] (hs : 0 < x.s) (hp : 0 < x.p)
    (μ : ℕ → ℤ) (right : Bool) (job : OracleWalshNativeJob x)
    (f : Fin (oracleUnitPackedLayout x 0 hp).outerBits → Bool) : ℤ :=
  let index := oracleWalshNativeIndex x job.1
  let layout := oracleUnitPackedLayout x index hp
  let t : FullFoldWalshRequest.blockIndices x index × ZMod x.p :=
    (⟨job.1.val, oracleWalshNativeBlock hs job.1⟩, job.2)
  ∑ a, binaryWalsh a f * (if right then layout.right μ (layout.middleEmbed t) a
     else layout.left μ (layout.middleEmbed t) a)

/-- The native table order is vertex, residue, then natural Walsh frequency. -/
def oracleWalshFlatIndex (x : OracleInst) [NeZero x.p] (bits : ℕ) :
    (OracleWalshNativeJob x × (Fin bits → Bool)) ≃ Fin (x.n*x.p*2^bits) :=
  ((Equiv.prodCongr (Equiv.refl (Fin x.n)) (ZMod.finEquiv x.p).toEquiv.symm).trans
    finProdFinEquiv).prodCongr (walshWordIndex bits) |>.trans finProdFinEquiv

theorem oracleWalshFlatIndex_val {x : OracleInst} [NeZero x.p] {bits : ℕ}
    (job : OracleWalshNativeJob x) (f : Fin bits → Bool) :
    (oracleWalshFlatIndex x bits (job, f)).val = walshBatchCoefficientRank (oracleWalshNativeRow job) f := by
  change (walshWordIndex bits f).val + 2^bits *
    (((ZMod.finEquiv x.p).toEquiv.symm job.2).val+x.p*job.1.val) = _
  rw [walshMiddleModRank]
  unfold walshBatchCoefficientRank oracleWalshNativeRow
  ring

/-- The value function for an all-block executable encoder controller. -/
def oracleWalshUnitFlatTable {x : OracleInst} [NeZero x.p] (hs : 0 < x.s) (hp : 0 < x.p)
    (source : ℕ → ℤ) (right : Bool) (k : ℕ) : ℤ :=
  let bits := (oracleUnitPackedLayout x 0 hp).outerBits
  if hk : k < x.n*x.p*2^bits then
    let row := (oracleWalshFlatIndex x bits).symm ⟨k,hk⟩
    oracleWalshUnitNativeCoefficient hs hp source right row.1 row.2
  else 0

theorem oracleWalshUnitFlatTable_get {x : OracleInst} [NeZero x.p] (hs : 0 < x.s) (hp : 0 < x.p)
    (source : ℕ → ℤ) (right : Bool) (job : OracleWalshNativeJob x)
    (f : Fin (oracleUnitPackedLayout x 0 hp).outerBits → Bool) :
    oracleWalshUnitFlatTable hs hp source right (walshBatchCoefficientRank (oracleWalshNativeRow job) f) =
      oracleWalshUnitNativeCoefficient hs hp source right job f := by
  rw [← oracleWalshFlatIndex_val job f]
  unfold oracleWalshUnitFlatTable
  rw [dif_pos (oracleWalshFlatIndex x _ (job, f)).isLt]
  rw [Equiv.symm_apply_apply]

/-- The power-of-two layout uses the same native coefficient table for
every block, with absent packed coordinates evaluating to zero. -/
theorem oracleWalshUnitNativeRead_eq {x : OracleInst} [NeZero x.p] (hs : 0 < x.s) {index : ℕ}
    (hp : 0 < x.p) (μ : ℕ → ℤ) (right : Bool)
    (h : FoldMiddle (oracleUnitPackedLayout x index hp).middleBits)
    (f : Fin (oracleUnitPackedLayout x index hp).outerBits → Bool) :
    let layout := oracleUnitPackedLayout x index hp
    (∑ a, binaryWalsh a f * (if right then layout.right μ h a else layout.left μ h a)) =
      match layout.middleDecode h with
      | none => 0
      | some t => oracleWalshUnitNativeCoefficient hs hp μ right
          (⟨t.1.val, Finset.mem_range.mp (Finset.mem_filter.mp t.1.property).1⟩, t.2) f :=
  oracleWalshUniformNativeRead_eq (index := index) hs (oracleWalshUnitUniformLayout x hp) μ right h f
    (oracleWalshUnitNativeCoefficient hs hp μ right) (fun _ _ => rfl)

/-- The block encoder's local coefficient specification equals the global
controller's value at the corresponding output address. -/
theorem oracleWalshUnitFlatTable_block {x : OracleInst} [NeZero x.p] (hs : 0 < x.s) {index : ℕ}
    (hp : 0 < x.p) (source : ℕ → ℤ) (right : Bool)
    (t : FullFoldWalshRequest.blockIndices x index × ZMod x.p)
    (f : Fin (oracleUnitPackedLayout x index hp).outerBits → Bool) :
    let layout := oracleUnitPackedLayout x index hp
    oracleWalshUnitFlatTable hs hp source right
      ((walshMiddleBlockStart x index*x.p)*2^layout.outerBits +
        walshBatchCoefficientRank ((OraclePackedLayout.middleRank (x := x) (index := index)) t).val f) =
      ∑ a, binaryWalsh a f * (if right then layout.right source (layout.middleEmbed t) a
        else layout.left source (layout.middleEmbed t) a) := by
  intro layout
  have hRank := oracleWalshNativeCoefficientRank_block t f
  rw [← hRank]
  let v : Fin x.n := ⟨t.1.val, Finset.mem_range.mp (Finset.mem_filter.mp t.1.property).1⟩
  let job : OracleWalshNativeJob x := (v, t.2)
  have hFlat := oracleWalshUnitFlatTable_get hs hp source right job f
  have hRead := oracleWalshUnitNativeRead_eq hs hp source right (layout.middleEmbed t) f
  have hDecode : layout.middleDecode (layout.middleEmbed t) = some t :=
    (decodeWalshAddress_correct _ _ layout.middleFits t _).2 rfl
  change _ = (match layout.middleDecode (layout.middleEmbed t) with
    | none => 0
    | some u => oracleWalshUnitNativeCoefficient hs hp source right
        (⟨u.1.val, Finset.mem_range.mp (Finset.mem_filter.mp u.1.property).1⟩, u.2) f) at hRead
  rw [hDecode] at hRead
  exact hFlat.trans hRead.symm

/-- A block's contiguous output can be interpreted at every local machine
offset, including in the truncated last block. -/
theorem oracleWalshUnitFlatTable_blockOffset {x : OracleInst} [NeZero x.p] (hs : 0 < x.s)
    {index : ℕ} (hp : 0 < x.p) (source : ℕ → ℤ) (right : Bool) {k : ℕ}
    (hk : k < walshMiddleBlockVertices x index*x.p*2^(oracleUnitPackedLayout x index hp).outerBits) :
    let layout := oracleUnitPackedLayout x index hp
    let width : ℕ := 2^layout.outerBits
    let t := (OraclePackedLayout.middleRank (x := x) (index := index)).symm
      ⟨k/width, (Nat.div_lt_iff_lt_mul (by positivity : 0 < width)).mpr hk⟩
    let f := (walshWordIndex layout.outerBits).symm ⟨k%width, Nat.mod_lt _ (by positivity)⟩
    oracleWalshUnitFlatTable hs hp source right ((walshMiddleBlockStart x index*x.p)*width+k) =
      ∑ a, binaryWalsh a f * (if right then layout.right source (layout.middleEmbed t) a
        else layout.left source (layout.middleEmbed t) a) := by
  intro layout width t f
  have hrank : ((OraclePackedLayout.middleRank (x := x) (index := index)) t).val = k/width := by
    exact congrArg Fin.val (Equiv.apply_symm_apply _ _)
  have hfreq : (walshWordIndex layout.outerBits f).val = k%width := by
    exact congrArg Fin.val (Equiv.apply_symm_apply _ _)
  have hoffset : walshBatchCoefficientRank
      ((OraclePackedLayout.middleRank (x := x) (index := index)) t).val f = k := by
    change ((OraclePackedLayout.middleRank (x := x) (index := index)) t).val * width +
      (walshWordIndex layout.outerBits f).val = k
    rw [hrank,hfreq,Nat.mul_comm,Nat.add_comm,Nat.mod_add_div]
  have hblock := oracleWalshUnitFlatTable_block hs hp source right t f
  rw [hoffset] at hblock
  exact hblock

/-- Completed native block outputs suffice for a selector read from the
shared table. Each block writes directly to its own slice of that table. -/
theorem oracleWalshUnitRead_fromBlockOutputs {x : OracleInst} [NeZero x.p]
    (hs : 0 < x.s) {index base : ℕ} (hp : 0 < x.p) (μ mem : ℕ → ℤ) (right : Bool)
    (h : FoldMiddle (oracleUnitPackedLayout x index hp).middleBits)
    (f : Fin (oracleUnitPackedLayout x index hp).outerBits → Bool)
    (hBlock : ∀ v : Fin x.n,
      let idx := oracleWalshNativeIndex x v
      let layout := oracleUnitPackedLayout x idx hp
      ∀ (t : FullFoldWalshRequest.blockIndices x idx × ZMod x.p)
        (freq : Fin layout.outerBits → Bool),
        mem (base+((walshMiddleBlockStart x idx*x.p)*2^layout.outerBits +
          walshBatchCoefficientRank ((OraclePackedLayout.middleRank (x := x) (index := idx)) t).val freq)) =
          ∑ a, binaryWalsh a freq * (if right then layout.right μ (layout.middleEmbed t) a
            else layout.left μ (layout.middleEmbed t) a)) :
    let layout := oracleUnitPackedLayout x index hp
    (∑ a, binaryWalsh a f * (if right then layout.right μ h a else layout.left μ h a)) =
      match layout.middleDecode h with
      | none => 0
      | some t => mem (base+walshBatchCoefficientRank (t.1.val*x.p+t.2.val) f) := by
  intro layout
  rw [oracleWalshUnitNativeRead_eq hs hp μ right h f]
  cases layout.middleDecode h with
  | none => rfl
  | some t =>
    let v : Fin x.n := ⟨t.1.val, Finset.mem_range.mp (Finset.mem_filter.mp t.1.property).1⟩
    let idx := oracleWalshNativeIndex x v
    let nt : FullFoldWalshRequest.blockIndices x idx × ZMod x.p :=
      (⟨v.val, oracleWalshNativeBlock hs v⟩, t.2)
    let freq : Fin (oracleUnitPackedLayout x idx hp).outerBits → Bool := f
    have hMem := hBlock v nt freq
    have hrank := oracleWalshNativeCoefficientRank_block nt freq
    rw [← hrank] at hMem
    exact hMem.symm

/-- Every executed trial has at least one selected prime. Starting the
sieve at or above three supplies an odd modulus greater than one. -/
theorem oracleWalshTrialModulus_odd {cutoff gapBits blockSize rounds : ℕ} (hgap : 1 ≤ gapBits)
    (factors : List ℕ) (hne : factors ≠ [])
    (hpool : ∀ q ∈ factors,
      q ∈ foldedPrimePoolList (foldedPrimePoolStart cutoff gapBits blockSize rounds)) :
    Odd factors.prod ∧ 1 < factors.prod := by
  let P := foldedPrimePoolStart cutoff gapBits blockSize rounds
  have hP : 3 ≤ P := by
    unfold P foldedPrimePoolStart
    exact (show 3 ≤ 8*gapBits by omega).trans
      ((le_max_left _ _).trans ((le_max_right _ _).trans (Nat.le_pow_clog (by decide) _)))
  have hfactor (q : ℕ) (hq : q ∈ factors) : Odd q ∧ 3 ≤ q := by
    obtain ⟨hprime, hlo, _⟩ := (mem_foldedPrimePoolList (P := P) (by omega)).mp (hpool q hq)
    exact ⟨hprime.odd_of_ne_two (by omega), hP.trans hlo⟩
  have hproduct (xs : List ℕ) (hxs : ∀ q ∈ xs, Odd q ∧ 3 ≤ q) :
      Odd xs.prod ∧ 1 ≤ xs.prod ∧ (xs ≠ [] → 1 < xs.prod) := by
    induction xs with
    | nil => simp
    | cons q qs ih =>
      obtain ⟨hodd, hq⟩ := hxs q (by simp)
      obtain ⟨hrest, hpos, _⟩ := ih (fun r hr => hxs r (by simp [hr]))
      have hmul : q ≤ q*qs.prod := by simpa using Nat.mul_le_mul_left q hpos
      exact ⟨hodd.mul hrest, by simp only [List.prod_cons]; omega,
        fun _ => by simp only [List.prod_cons]; omega⟩
  obtain ⟨hodd, _, hgt⟩ := hproduct factors hfactor
  exact ⟨hodd, hgt hne⟩

end APSPResearch

end

/-! ### merged from `OracleWalshUnitLookupRAM` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2

/-- A vertex equal to `n` denotes a padded middle coordinate. The native
table stores live coefficients in vertex, residue, and frequency order. -/
def walshNativeLookupBody : Stmt :=
  .ite (v 4 <' v 1)
    (.set 0 (M (v 0 +' ((v 4 *' v 2 +' v 5) *' v 3 +' v 6))))
    (.set 0 (k 0))

def walshNativeLookupTime : ℕ := 40

theorem walshNativeLookup_meets
    {lim : Limits} {P : Program} {d entry base n p width vertex residue freq : ℕ} {μ : ℕ → ℤ}
    (he : P[entry]? = some walshNativeLookupBody)
    (hspace : (lim.space : ℤ) ≤ lim.word)
    (hregion : base+(n*p)*width ≤ lim.space)
    (hvertex : vertex ≤ n) (hresidue : residue < p) (hfreq : freq < width)
    (_hwords : (n : ℤ) ≤ lim.word ∧ (p : ℤ) ≤ lim.word ∧ (width : ℤ) ≤ lim.word)
    (hvalue : vertex < n → |μ (base+((vertex*p+residue)*width+freq))| ≤ lim.word) :
    Meets lim P entry d [base,n,p,width,vertex,residue,freq] μ walshNativeLookupTime (fun ret mem =>
      ret = (if vertex < n then μ (base+((vertex*p+residue)*width+freq)) else 0) ∧ mem = μ) := by
  apply Meets.of_body he
  unfold walshNativeLookupBody walshNativeLookupTime
  refine Ends.iteLast ?_ ?_ (by light_side) (by light_time)
  · intro h
    have hvZ : (vertex : ℤ) < n := by simpa [Cond.Holds, Expr.val, frame] using h
    have hv : vertex < n := by exact_mod_cast hvZ
    rw [if_pos hv]
    have hrow : vertex*p+residue < n*p := by
      calc
        _ < vertex*p+p := Nat.add_lt_add_left hresidue _
        _ = (vertex+1)*p := by rw [Nat.add_mul, Nat.one_mul]
        _ ≤ _ := Nat.mul_le_mul_right _ hv
    have hoff : (vertex*p+residue)*width+freq < (n*p)*width := by
      calc
        _ < (vertex*p+residue)*width+width := Nat.add_lt_add_left hfreq _
        _ = (vertex*p+residue+1)*width := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ hrow
    have hww : 1 ≤ width := by omega
    have hrowWord : vertex*p+residue ≤ (vertex*p+residue)*width := by
      simpa using Nat.mul_le_mul_left (vertex*p+residue) hww
    have hoffZ : ((vertex : ℤ)*p+residue)*width+freq < ((n : ℤ)*p)*width := by exact_mod_cast hoff
    have hregZ : (base : ℤ)+((n : ℤ)*p)*width ≤ lim.space := by exact_mod_cast hregion
    have hrowZ : (vertex : ℤ)*p+residue ≤ ((vertex : ℤ)*p+residue)*width := by exact_mod_cast hrowWord
    have hmul0 : 0 ≤ (vertex : ℤ)*p := by positivity
    have hlast0 : 0 ≤ ((vertex : ℤ)*p+residue)*width := by positivity
    have hval := abs_le.mp (hvalue hv)
    have haddr : ((base : ℤ)+(((vertex : ℤ)*p+residue)*width+freq)).toNat =
        base+((vertex*p+residue)*width+freq) := by
      exact (Int.toNat_natCast (base+((vertex*p+residue)*width+freq)))
    exact Ends.setTo (μ (base+((vertex*p+residue)*width+freq))) ⟨rfl,rfl⟩
      (by light_side [Nat.cast_add, Nat.cast_mul, haddr, add_assoc]) (by light_time)
  · intro h
    have hnZ : ¬ (vertex : ℤ) < n := by simpa [Cond.Holds, Expr.val, frame] using h
    have hn : ¬vertex < n := by exact_mod_cast hnZ
    rw [if_neg hn]
    exact Ends.setTo 0 ⟨rfl,rfl⟩ (by light_side) (by light_time)

/-- Read one requested coefficient at the selector's decoded coordinates.
The return value includes the required zero for an absent middle coordinate. -/
theorem walshUnitLookup_meets
    {x : OracleInst} [NeZero x.p] {index : ℕ} (hs : 0 < x.s) (hp : 0 < x.p)
    (source : ℕ → ℤ) (right : Bool)
    (h : FoldMiddle (oracleUnitPackedLayout x index hp).middleBits)
    (f : Fin (oracleUnitPackedLayout x index hp).outerBits → Bool)
    {lim : Limits} {P : Program} {d entry base : ℕ} {mem : ℕ → ℤ}
    (he : P[entry]? = some walshNativeLookupBody) (hspace : (lim.space : ℤ) ≤ lim.word)
    (hregion : base+(x.n*x.p)*2^(oracleUnitPackedLayout x index hp).outerBits ≤ lim.space)
    (hwords : (x.n : ℤ) ≤ lim.word ∧ (x.p : ℤ) ≤ lim.word ∧
      ((2^(oracleUnitPackedLayout x index hp).outerBits : ℕ) : ℤ) ≤ lim.word)
    (hmem : ∀ (job : OracleWalshNativeJob x) freq,
      mem (base+walshBatchCoefficientRank (oracleWalshNativeRow job) freq) =
        oracleWalshUnitNativeCoefficient hs hp source right job freq) :
    let layout := oracleUnitPackedLayout x index hp
    let vertex := (layout.middleDecode h).elim x.n (fun t => t.1.val)
    let residue := (layout.middleDecode h).elim 0 (fun t => t.2.val)
    Meets lim P entry d [base,x.n,x.p,((2^layout.outerBits : ℕ) : ℤ),vertex,residue,
      (walshWordIndex layout.outerBits f).val] mem walshNativeLookupTime (fun ret out =>
        ret = ∑ a, binaryWalsh a f * (if right then layout.right source h a else layout.left source h a) ∧
        out = mem) := by
  intro layout vertex residue
  have hlookup := oracleWalshUnitNativeRead_eq hs hp source right h f
  change (∑ a, binaryWalsh a f * (if right then layout.right source h a else layout.left source h a)) = _ at hlookup
  by_cases hpad : layout.middleDecode h = none
  · have hvertex : vertex = x.n := by simp [vertex, hpad]
    have hresidue : residue = 0 := by simp [residue, hpad]
    rw [hvertex, hresidue, hlookup, hpad]
    simpa using (walshNativeLookup_meets he hspace hregion (vertex := x.n) (residue := 0)
      (freq := (walshWordIndex layout.outerBits f).val) le_rfl hp
      (walshWordIndex _ f).isLt hwords (by simp))
  · obtain ⟨t, ht⟩ := Option.ne_none_iff_exists'.mp hpad
    let v : Fin x.n := ⟨t.1.val, Finset.mem_range.mp (Finset.mem_filter.mp t.1.property).1⟩
    let job : OracleWalshNativeJob x := (v, t.2)
    have hvertex : vertex = v.val := by simp [vertex, ht, v]
    have hresidue : residue = t.2.val := by simp [residue, ht]
    have hread := hmem job f
    have hval : |mem (base+((v.val*x.p+t.2.val)*2^layout.outerBits+(walshWordIndex _ f).val))| ≤
        lim.word := by
      calc
        _ = |oracleWalshUnitNativeCoefficient hs hp source right job f| := congrArg abs hread
        _ ≤ lim.word := by
          let idx := oracleWalshNativeIndex x v
          let native := oracleUnitPackedLayout x idx hp
          let nt : FullFoldWalshRequest.blockIndices x idx × ZMod x.p :=
            (⟨v.val, oracleWalshNativeBlock hs v⟩, t.2)
          let ainput := fun a => if right then native.right source (native.middleEmbed nt) a
            else native.left source (native.middleEmbed nt) a
          have hw := walshCoefficient_abs_le ainput f (B := 1)
            (oraclePackedWalshOperand_abs_le_one native source (native.middleEmbed nt) right)
          have hnative : ((2^native.outerBits : ℕ) : ℤ) ≤ lim.word := hwords.2.2
          rw [Nat.mul_one] at hw
          exact hw.trans hnative
    rw [hvertex, hresidue, hlookup, ht]
    refine (walshNativeLookup_meets he hspace hregion v.isLt.le (ZMod.val_lt t.2)
      (walshWordIndex _ f).isLt hwords (fun _ => hval)).mono le_rfl ?_
    rintro ret out ⟨hre, hOut⟩
    rw [if_pos v.isLt] at hre
    exact ⟨hre.trans hread, hOut⟩

/-- A completed all-block controller establishes exactly the memory
invariant needed by the executable selector lookup. -/
theorem walshUnitLookup_fromFlatTable_meets
    {x : OracleInst} [NeZero x.p] {index : ℕ} (hs : 0 < x.s) (hp : 0 < x.p)
    (source : ℕ → ℤ) (right : Bool)
    (h : FoldMiddle (oracleUnitPackedLayout x index hp).middleBits)
    (f : Fin (oracleUnitPackedLayout x index hp).outerBits → Bool)
    {lim : Limits} {P : Program} {d entry base : ℕ} {mem : ℕ → ℤ}
    (he : P[entry]? = some walshNativeLookupBody) (hspace : (lim.space : ℤ) ≤ lim.word)
    (hregion : base+(x.n*x.p)*2^(oracleUnitPackedLayout x index hp).outerBits ≤ lim.space)
    (hwords : (x.n : ℤ) ≤ lim.word ∧ (x.p : ℤ) ≤ lim.word ∧
      ((2^(oracleUnitPackedLayout x index hp).outerBits : ℕ) : ℤ) ≤ lim.word)
    (hmem : ∀ k < (x.n*x.p)*2^(oracleUnitPackedLayout x index hp).outerBits,
      mem (base+k) = oracleWalshUnitFlatTable hs hp source right k) :
    let layout := oracleUnitPackedLayout x index hp
    let vertex := (layout.middleDecode h).elim x.n (fun t => t.1.val)
    let residue := (layout.middleDecode h).elim 0 (fun t => t.2.val)
    Meets lim P entry d [base,x.n,x.p,((2^layout.outerBits : ℕ) : ℤ),vertex,residue,
      (walshWordIndex layout.outerBits f).val] mem walshNativeLookupTime (fun ret out =>
        ret = ∑ a, binaryWalsh a f * (if right then layout.right source h a else layout.left source h a) ∧
        out = mem) := by
  apply walshUnitLookup_meets hs hp source right h f he hspace hregion hwords
  intro job freq
  exact (hmem _ (oracleWalshNativeCoefficientRank_lt job freq)).trans
    (oracleWalshUnitFlatTable_get hs hp source right job freq)

end APSPResearch

end

/-! ### merged from `OracleWalshLookupDescriptor` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2

/-- Convert a rank in a packed block to the native lookup descriptor.
The sentinel vertex n is used for padded ranks. -/
def walshNativeDescriptor (n start vertices p rank freq : ℕ) : ℕ × ℕ × ℕ :=
  if rank < vertices*p then (start+rank/p, rank%p, freq) else (n, 0, freq)

theorem walshNativeDescriptor_fit {n start vertices p rank freq : ℕ}
    (hspan : start+vertices ≤ n) (hp : 0 < p) :
    let d := walshNativeDescriptor n start vertices p rank freq
    d.1 ≤ n ∧ d.2.1 < p ∧ d.2.2 = freq := by
  dsimp [walshNativeDescriptor]
  split
  · rename_i hr
    have hd := (Nat.div_lt_iff_lt_mul hp).mpr hr
    exact ⟨by omega, Nat.mod_lt _ hp, rfl⟩
  · exact ⟨le_rfl, hp, rfl⟩

/-- The rank in the actual binary middle layout agrees with the rank used
by the block descriptor producer, including the truncated final block. -/
theorem walshNativeDescriptor_decode {x : OracleInst} [NeZero x.p] {index : ℕ}
    (layout : OraclePackedLayout x index) (h : FoldMiddle layout.middleBits)
    (f : Fin layout.outerBits → Bool) :
    walshNativeDescriptor x.n (walshMiddleBlockStart x index)
      (walshMiddleBlockVertices x index) x.p
      (walshMiddleLayout layout.middleBits h).val (walshWordIndex layout.outerBits f).val =
    match layout.middleDecode h with
    | none => (x.n, 0, (walshWordIndex layout.outerBits f).val)
    | some t => (t.1.val, t.2.val, (walshWordIndex layout.outerBits f).val) := by
  let rank := (walshMiddleLayout layout.middleBits h).val
  let start := walshMiddleBlockStart x index
  let vertices := walshMiddleBlockVertices x index
  have hp : 0 < x.p := NeZero.pos _
  unfold OraclePackedLayout.middleDecode decodeWalshAddress
  change walshNativeDescriptor x.n start vertices x.p rank _ =
    match (if hr : rank < vertices*x.p then
      some ((OraclePackedLayout.middleRank (x := x) (index := index)).symm ⟨rank,hr⟩) else none) with
    | none => _
    | some t => _
  by_cases hr : rank < vertices*x.p
  · rw [dif_pos hr, walshNativeDescriptor, if_pos hr]
    let t := (OraclePackedLayout.middleRank (x := x) (index := index)).symm ⟨rank,hr⟩
    have hindex : ((OraclePackedLayout.middleRank (x := x) (index := index)) t).val = rank :=
      congrArg Fin.val (Equiv.apply_symm_apply _ _)
    rw [walshMiddleBlock_rank] at hindex
    have hstart : start ≤ t.1.val := (Finset.mem_filter.mp t.1.property).2.1
    have hres := ZMod.val_lt t.2
    have hquot : rank/x.p = t.1.val-start := by
      rw [← hindex, Nat.add_comm, Nat.add_mul_div_right _ _ hp,
        Nat.div_eq_of_lt hres, zero_add]
    have hmod : rank%x.p = t.2.val := by
      rw [← hindex, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hres]
    change (start+rank/x.p, rank%x.p, _) = (t.1.val, t.2.val, _)
    rw [hquot, hmod, Nat.add_sub_of_le hstart]
  · rw [dif_neg hr, walshNativeDescriptor, if_neg hr]

/-- Descriptor generation for a concrete band read uses the actual
middle and frequency ranks after the two locator maps. -/
def walshBandNativeDescriptor {x : OracleInst} {index : ℕ}
    (layout : OraclePackedLayout x index) (right : Bool)
    (Γ : Matrix (Fin layout.middleBits) (Fin (layout.middleBits+layout.outerBits)) (ZMod 2))
    (Ξ : Matrix (Fin layout.outerBits) (Fin (layout.middleBits+layout.outerBits)) (ZMod 2))
    (normal : Fin (layout.middleBits+layout.outerBits) → Fin 4)
    (opposite : Fin (layout.middleBits+layout.outerBits) → Fin 3) : ℕ × ℕ × ℕ :=
  let h := (walshRawAddress Γ normal 3, walshRawAddress Γ opposite 2)
  let f := walshRawAddress Ξ opposite 1
  walshNativeDescriptor x.n (walshMiddleBlockStart x index) (walshMiddleBlockVertices x index) x.p
    (walshMiddleLayout layout.middleBits (if right then h.swap else h)).val
    (walshWordIndex layout.outerBits f).val

theorem walshBandNativeDescriptor_decode {x : OracleInst} [NeZero x.p] {index : ℕ}
    (layout : OraclePackedLayout x index) (right : Bool)
    (Γ : Matrix (Fin layout.middleBits) (Fin (layout.middleBits+layout.outerBits)) (ZMod 2))
    (Ξ : Matrix (Fin layout.outerBits) (Fin (layout.middleBits+layout.outerBits)) (ZMod 2))
    (normal : Fin (layout.middleBits+layout.outerBits) → Fin 4)
    (opposite : Fin (layout.middleBits+layout.outerBits) → Fin 3) :
    let h := (walshRawAddress Γ normal 3, walshRawAddress Γ opposite 2)
    let f := walshRawAddress Ξ opposite 1
    walshBandNativeDescriptor layout right Γ Ξ normal opposite =
      match layout.middleDecode (if right then h.swap else h) with
      | none => (x.n, 0, (walshWordIndex layout.outerBits f).val)
      | some t => (t.1.val, t.2.val, (walshWordIndex layout.outerBits f).val) :=
  walshNativeDescriptor_decode layout _ _


/-- Decode a packed middle rank and feed the existing native lookup ABI.
The padding branch returns zero before visiting either division routine. -/
def walshRankedNativeLookupBody (pMod pQuot pLookup : ℕ) : Stmt :=
  .ite (v 6 <' v 5 *' v 2)
    (.call pMod [v 6,v 2,v 8] 11 ;;
      .call pQuot [v 6 -' v 11,v 2,v 9,v 10] 12 ;;
      .call pLookup [v 0,v 1,v 2,v 3,v 4 +' v 12,v 11,v 7] 0)
    (.set 0 (k 0))

/-- Compile the packed-rank decoder through the existing verified
remainder and exact quotient programs. The callback receives the decoded
vertex and residue and the untouched natural Walsh frequency rank. -/
theorem walshRankedNativeLookup_meets
    {lim : Limits} {P : Program} {d entry pMod pQuot pLookup
      base n p width start vertices rank freq fr powers bits V fuel : ℕ}
    {μ : ℕ → ℤ} (Q : ℤ → (ℕ → ℤ) → Prop)
    (he : P[entry]? = some (walshRankedNativeLookupBody pMod pQuot pLookup))
    (hm : P[pMod]? = some emodBody) (hq : P[pQuot]? = some exactQuotientBody)
    (hdepth : d < lim.depth) (hmod : Emod.Pre lim p V fr)
    (hrank : rank ≤ V) (hspan : start+vertices ≤ n)
    (hvertices : vertices ≤ 2^bits) (hmax : (p : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hpow : Seg μ powers (powList 2 bits)) (hregion : powers+bits ≤ fr)
    (_hbase : (base : ℤ) ≤ lim.word) (_hn : (n : ℤ) ≤ lim.word)
    (_hwidth : (width : ℤ) ≤ lim.word) (_hfreq : (freq : ℤ) ≤ lim.word)
    (hPad : ¬ rank < vertices*p → Q 0 μ)
    (hLookup : ∀ mem, Kept μ mem fr → rank < vertices*p →
      Meets lim P pLookup (d+1)
        [base,n,p,width,((start+rank/p : ℕ) : ℤ),((rank%p : ℕ) : ℤ),freq] mem fuel Q) :
    Meets lim P entry d [base,n,p,width,start,vertices,rank,freq,fr,powers,bits] μ
      (emodTime rank p+exactQuotientTime bits+fuel+90) Q := by
  apply Meets.of_body he
  have hp : 0 < p := hmod.mod_pos
  have hspace := hmod.space
  have hword := hmod.word
  have hfree := hmod.free
  have hmul : ((vertices : ℤ)*p) ≤ lim.word := by
    have hverticesZ : (vertices : ℤ) ≤ (2 : ℤ)^bits := by exact_mod_cast hvertices
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left hverticesZ (by positivity)).trans hmax
  have hmul0 : 0 ≤ ((vertices : ℤ)*p) := by positivity
  unfold walshRankedNativeLookupBody
  refine Ends.iteLast ?_ ?_ (by light_side) (by light_time)
  · intro hlive
    have hRankZ : (rank : ℤ) < (vertices : ℤ)*p := by
      simpa [Cond.Holds, Expr.val, Op.eval, frame] using hlive
    have hRank : rank < vertices*p := by exact_mod_cast hRankZ
    have hQuot := (Nat.div_lt_iff_lt_mul hp).mpr hRank
    have hax : |(rank : ℤ)| ≤ (V : ℤ) := by
      rw [abs_of_nonneg (by positivity)]
      exact_mod_cast hrank
    have hcall := emod_meets (μ := μ) (d := d+1) hm hmod hax
    light_call hcall using Int.natAbs_natCast with rem mem hpost
    obtain ⟨hrem, hKeep⟩ := hpost
    have hrem' : rem = ((rank%p : ℕ) : ℤ) := by simpa only [Int.natCast_emod] using hrem
    clear hrem
    subst rem
    have hpow' : Seg mem powers (powList 2 bits) := by
      apply hpow.congr
      intro i hi
      rw [length_powList] at hi
      exact hKeep _ (by omega)
    have hsplit : (rank : ℤ) - ((rank%p : ℕ) : ℤ) = (p : ℤ) * ((rank/p : ℕ) : ℤ) := by
      have heq : (p : ℤ)*((rank/p : ℕ) : ℤ)+((rank%p : ℕ) : ℤ) = rank := by
        exact_mod_cast Nat.div_add_mod rank p
      omega
    have hremle : ((rank%p : ℕ) : ℤ) ≤ rank := by exact_mod_cast Nat.mod_le rank p
    have hquotCall := exactQuotient_meets (d := d+1) (scale := p) hq hp
      (hQuot.trans_le hvertices) hpow' (by omega) hspace hmax
    have hsplitZ : (rank : ℤ) - (rank : ℤ)%(p : ℤ) = (p : ℤ) * ((rank : ℤ)/(p : ℤ)) := by
      simpa only [Int.natCast_emod, Int.natCast_ediv] using hsplit
    light_call hquotCall using hsplit,hsplitZ with quot out hpost
    obtain ⟨hquot,rfl⟩ := hpost
    subst quot
    have hvertex : start+rank/p ≤ n := by omega
    have hvertexZ : (start : ℤ)+((rank/p : ℕ) : ℤ) ≤ lim.word := by
      have hh : ((start+rank/p : ℕ) : ℤ) ≤ lim.word := (by exact_mod_cast hvertex : _ ≤ (n : ℤ)).trans _hn
      simpa only [Nat.cast_add] using hh
    have hvertex0 : 0 ≤ (start : ℤ)+((rank : ℤ)/(p : ℤ)) := by positivity
    exact Ends.callTo (hLookup out hKeep hRank) (fun _ _ h => h)
      (by light_side [Nat.cast_add]) hdepth (by light_time)
  · intro hh
    have hnZ : ¬ (rank : ℤ) < (vertices : ℤ)*p := by
      simpa [Cond.Holds, Expr.val, Op.eval, frame] using hh
    have hn : ¬ rank < vertices*p := by exact_mod_cast hnZ
    exact Ends.setTo 0 (hPad hn) (by light_side) (by light_time)


/-- The ranked RAM lookup reads exactly the physical Walsh coefficient from
a completed all-block encoder table, including zero on padded blocks. -/
theorem walshRankedUnitLookup_fromFlatTable_meets
    {x : OracleInst} [NeZero x.p] {index : ℕ} (hs : 0 < x.s) (hp : 0 < x.p)
    (source : ℕ → ℤ) (right : Bool)
    (h : FoldMiddle (oracleUnitPackedLayout x index hp).middleBits)
    (f : Fin (oracleUnitPackedLayout x index hp).outerBits → Bool)
    {lim : Limits} {P : Program} {d entry pMod pQuot pLookup base fr powers bits V : ℕ}
    {μ : ℕ → ℤ}
    (he : P[entry]? = some (walshRankedNativeLookupBody pMod pQuot pLookup))
    (hm : P[pMod]? = some emodBody) (hq : P[pQuot]? = some exactQuotientBody)
    (hl : P[pLookup]? = some walshNativeLookupBody)
    (hdepth : d < lim.depth) (hmod : Emod.Pre lim x.p V fr)
    (hrank : (walshMiddleLayout _ h).val ≤ V)
    (hstart : walshMiddleBlockStart x index ≤ x.n)
    (hvertices : walshMiddleBlockVertices x index ≤ 2^bits)
    (hmax : (x.p : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hpow : Seg μ powers (powList 2 bits)) (hregion : powers+bits ≤ fr)
    (hTableRegion : base+(x.n*x.p)*2^(oracleUnitPackedLayout x index hp).outerBits ≤ fr)
    (hwords : (x.n : ℤ) ≤ lim.word ∧ (x.p : ℤ) ≤ lim.word ∧
      ((2^(oracleUnitPackedLayout x index hp).outerBits : ℕ) : ℤ) ≤ lim.word)
    (hmem : ∀ k < (x.n*x.p)*2^(oracleUnitPackedLayout x index hp).outerBits,
      μ (base+k) = oracleWalshUnitFlatTable hs hp source right k) :
    let layout := oracleUnitPackedLayout x index hp
    let rank := (walshMiddleLayout _ h).val
    let freq := (walshWordIndex _ f).val
    Meets lim P entry d [base,x.n,x.p,((2^layout.outerBits : ℕ) : ℤ),
      walshMiddleBlockStart x index,walshMiddleBlockVertices x index,rank,freq,fr,powers,bits] μ
      (emodTime rank x.p+exactQuotientTime bits+walshNativeLookupTime+90) (fun ret out =>
      ret = ∑ a, binaryWalsh a f * (if right then layout.right source h a else layout.left source h a) ∧
        Kept μ out fr) := by
  intro layout rank freq
  let start := walshMiddleBlockStart x index
  let vertices := walshMiddleBlockVertices x index
  have hspan : start+vertices ≤ x.n := by
    have hh : vertices ≤ x.n - start := min_le_right _ _
    omega
  have hfr := hmod.free
  have hTable : base+(x.n*x.p)*2^layout.outerBits ≤ fr := hTableRegion
  have hspace := hmod.space
  have hdesc := walshNativeDescriptor_decode layout h f
  have hfreq : (freq : ℤ) ≤ lim.word := by
    have hh : freq < 2^layout.outerBits := (walshWordIndex _ f).isLt
    exact (by exact_mod_cast hh.le : (freq : ℤ) ≤ ((2^layout.outerBits : ℕ) : ℤ)).trans hwords.2.2
  have hbase : (base : ℤ) ≤ lim.word := by omega
  apply walshRankedNativeLookup_meets _ he hm hq hdepth hmod hrank hspan hvertices hmax
    hpow hregion hbase hwords.1 hwords.2.2 hfreq
  · intro hpad
    have hnone : layout.middleDecode h = none := by
      unfold OraclePackedLayout.middleDecode decodeWalshAddress
      change (if hr : rank < vertices*x.p then
        some ((OraclePackedLayout.middleRank (x := x) (index := index)).symm ⟨rank, hr⟩) else none) = none
      rw [dif_neg hpad]
    have hval := oracleWalshUnitNativeRead_eq hs hp source right h f
    change (∑ a, binaryWalsh a f * (if right then layout.right source h a else layout.left source h a)) =
      (match layout.middleDecode h with
        | none => 0
        | some t => _) at hval
    rw [hnone] at hval
    exact ⟨hval.symm, fun _ _ => rfl⟩
  · intro mem hkept hlive
    have hm' (k : ℕ) (hk : k < (x.n*x.p)*2^layout.outerBits) :
        mem (base+k) = oracleWalshUnitFlatTable hs hp source right k :=
      (hkept _ (by omega)).trans (hmem k hk)
    have he := walshUnitLookup_fromFlatTable_meets (d := d+1) hs hp source right h f hl hspace
      (by omega) hwords hm'
    have hvertex : (layout.middleDecode h).elim x.n (fun t => t.1.val) = start+rank/x.p := by
      have hh := congrArg Prod.fst hdesc
      rw [walshNativeDescriptor, if_pos hlive] at hh
      cases ht : layout.middleDecode h <;> simpa only [ht, Option.elim] using hh.symm
    have hresidue : (layout.middleDecode h).elim 0 (fun t => t.2.val) = rank%x.p := by
      have hh := congrArg (fun d => d.2.1) hdesc
      rw [walshNativeDescriptor, if_pos hlive] at hh
      cases ht : layout.middleDecode h <;> simpa only [ht, Option.elim] using hh.symm
    dsimp only at he
    rw [hvertex, hresidue] at he
    exact he.mono le_rfl (fun _ _ ⟨hval,rfl⟩ => ⟨hval,hkept⟩)

end APSPResearch

end

/-! ### merged from `SelectorBandRouteRAM` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2

/-- Compute a nonnegative Euclidean quotient and store its remainder in
one caller cell. The existing remainder routine uses scratch above fr. -/
def selectorNatDivmodBody (pMod pQuot : ℕ) : Stmt :=
  .call pMod [v 0,v 1,v 2] 6 ;;
  .call pQuot [v 0 -' v 6,v 1,v 3,v 4] 0 ;;
  .store (v 5) (v 6)

def selectorNatDivmodTime (rank divisor bits : ℕ) : ℕ :=
  emodTime rank divisor+exactQuotientTime bits+35

theorem selectorNatDivmod_meets
    {lim : Limits} {P : Program}
    {d entry pMod pQuot rank divisor fr powers bits dst V : ℕ} {μ : ℕ → ℤ}
    (he : P[entry]? = some (selectorNatDivmodBody pMod pQuot))
    (hm : P[pMod]? = some emodBody) (hq : P[pQuot]? = some exactQuotientBody)
    (hdepth : d < lim.depth) (hmod : Emod.Pre lim divisor V fr)
    (hrank : rank ≤ V) (hbits : rank/divisor < 2^bits)
    (hmax : (divisor : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hpow : Seg μ powers (powList 2 bits)) (hregion : powers+bits ≤ fr)
    (hdst : dst < fr) :
    Meets lim P entry d [rank,divisor,fr,powers,bits,dst] μ
      (selectorNatDivmodTime rank divisor bits) (fun ret out =>
        ret = ((rank/divisor : ℕ) : ℤ) ∧ out dst = ((rank%divisor : ℕ) : ℤ) ∧
        ∀ i < fr, i ≠ dst → out i = μ i) := by
  apply Meets.of_body he
  have hp : 0 < divisor := hmod.mod_pos
  have hspace := hmod.space
  have hword := hmod.word
  have hfree := hmod.free
  have hax : |(rank : ℤ)| ≤ (V : ℤ) := by
    rw [abs_of_nonneg (by positivity)]
    exact_mod_cast hrank
  have hremle : ((rank%divisor : ℕ) : ℤ) ≤ rank := by exact_mod_cast Nat.mod_le rank divisor
  have hsplit : (rank : ℤ) - ((rank%divisor : ℕ) : ℤ) =
      (divisor : ℤ)*((rank/divisor : ℕ) : ℤ) := by
    have heq : (divisor : ℤ)*((rank/divisor : ℕ) : ℤ)+((rank%divisor : ℕ) : ℤ) = rank := by
      exact_mod_cast Nat.div_add_mod rank divisor
    omega
  unfold selectorNatDivmodBody selectorNatDivmodTime
  have hMod := emod_meets (μ := μ) (d := d+1) hm hmod hax
  light_call hMod using Int.natAbs_natCast with rem mem hPost
  obtain ⟨hrem,hKeep⟩ := hPost
  have hrem' : rem = ((rank%divisor : ℕ) : ℤ) := by simpa only [Int.natCast_emod] using hrem
  subst rem
  have hpow' : Seg mem powers (powList 2 bits) := by
    apply hpow.congr
    intro i hi
    rw [length_powList] at hi
    exact hKeep _ (by omega)
  have hQuot := exactQuotient_meets (d := d+1) (scale := divisor) hq hp hbits hpow'
    (by omega) hspace hmax
  have hsplitZ : (rank : ℤ) - (rank : ℤ)%(divisor : ℤ) = (divisor : ℤ)*((rank : ℤ)/(divisor : ℤ)) := by
    simpa only [Int.natCast_emod, Int.natCast_ediv] using hsplit
  light_call hQuot using hsplit,hsplitZ with quot out hPost
  obtain ⟨rfl,rfl⟩ := hPost
  light_store dst ((rank%divisor : ℕ) : ℤ)
  refine ⟨rfl,Function.update_self ..,?_⟩
  intro i hi hne
  change Function.update out dst ((rank%divisor : ℕ) : ℤ) i = μ i
  rw [Function.update_of_ne hne,hKeep i hi]

/-- Decompose an original rank into the physical band and the three
mixed-radix pieces of a local suffix. The fourth output is the support
rank for the band-local Walsh transform. -/
def selectorBandRouteBody (pDivmod : ℕ) : Stmt :=
  .call pDivmod [v 0,v 1,v 3,v 4,v 5,v 6 +' k 3] 7 ;;
  .call pDivmod [M (v 6 +' k 3),v 2,v 3,v 4,v 5,v 6 +' k 3] 8 ;;
  .call pDivmod [v 8,v 2,v 3,v 4,v 5,v 6 +' k 2] 9 ;;
  .store (v 6) (v 7) ;;
  .store (v 6 +' k 1) (v 9) ;;
  .set 0 (k 0)

def selectorBandRouteTime (rank width labels bits : ℕ) : ℕ :=
  selectorNatDivmodTime rank width bits+
    selectorNatDivmodTime (rank%width) labels bits+
    selectorNatDivmodTime (rank%width/labels) labels bits+95

theorem selectorBandRoute_meets
    {lim : Limits} {P : Program}
    {d entry pDivmod pMod pQuot rank width labels fr powers bits dst V : ℕ} {μ : ℕ → ℤ}
    (he : P[entry]? = some (selectorBandRouteBody pDivmod))
    (hDiv : P[pDivmod]? = some (selectorNatDivmodBody pMod pQuot))
    (hm : P[pMod]? = some emodBody) (hq : P[pQuot]? = some exactQuotientBody)
    (hdepth : d+1 < lim.depth)
    (hWidth : Emod.Pre lim width V fr) (hLabels : Emod.Pre lim labels V fr)
    (hrank : rank ≤ V) (hbits : rank < 2^bits)
    (hmaxW : (width : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hmaxL : (labels : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hpow : Seg μ powers (powList 2 bits)) (hregion : powers+bits ≤ fr)
    (hDst : dst+4 ≤ fr) (hSep : Apart powers bits dst 4) :
    Meets lim P entry d [rank,width,labels,fr,powers,bits,dst] μ
      (selectorBandRouteTime rank width labels bits) (fun _ out =>
        out dst = ((rank/width : ℕ) : ℤ) ∧
        out (dst+1) = ((rank%width/labels/labels : ℕ) : ℤ) ∧
        out (dst+2) = ((rank%width/labels%labels : ℕ) : ℤ) ∧
        out (dst+3) = ((rank%width%labels : ℕ) : ℤ) ∧
        ∀ i < fr, Outside dst 4 i → out i = μ i) := by
  apply Meets.of_body he
  have hspace := hWidth.space
  have hword := hWidth.word
  have hfree := hWidth.free
  have hwordL := hLabels.word
  have hRem := Nat.mod_le rank width
  have hLabelQuot := Nat.div_le_self (rank%width) labels
  have hBandQuot := Nat.div_le_self rank width
  have hBandWord : ((rank/width : ℕ) : ℤ) ≤ lim.word := by
    have h : (rank : ℤ) ≤ lim.word := by omega
    exact (show ((rank/width : ℕ) : ℤ) ≤ rank by exact_mod_cast hBandQuot).trans h
  have hKeepP (mem out : ℕ → ℤ) (j : ℕ) (hj : j < 4)
      (hTable : Seg mem powers (powList 2 bits))
      (hKeep : ∀ i < fr, i ≠ dst+j → out i = mem i) : Seg out powers (powList 2 bits) := by
    refine hTable.congr ?_
    intro i hi
    rw [length_powList] at hi
    apply hKeep _ (by omega)
    unfold Apart at hSep
    omega
  unfold selectorBandRouteBody selectorBandRouteTime
  have hFirst := selectorNatDivmod_meets (d := d+1) (μ := μ) hDiv hm hq (by omega) hWidth
    hrank (hBandQuot.trans_lt hbits) hmaxW hpow hregion (by omega : dst+3 < fr)
  light_call hFirst with band m₁ hPost
  obtain ⟨rfl,hRem1,hKeep1⟩ := hPost
  have hPow1 := hKeepP μ m₁ 3 (by decide) hpow hKeep1
  have hRemZ : m₁ ((dst : ℤ)+3).toNat = ((rank%width : ℕ) : ℤ) := by
    convert hRem1 using 2
    omega
  have hSecond := selectorNatDivmod_meets (d := d+1) (μ := m₁) hDiv hm hq (by omega) hLabels
    (hRem.trans hrank) (hLabelQuot.trans_lt (hRem.trans_lt hbits)) hmaxL hPow1 hregion (by omega : dst+3 < fr)
  light_call hSecond using hRemZ with outer m₂ hPost
  obtain ⟨rfl,hRem2,hKeep2⟩ := hPost
  have hPow2 := hKeepP m₁ m₂ 3 (by decide) hPow1 hKeep2
  have hThird := selectorNatDivmod_meets (d := d+1) (μ := m₂) hDiv hm hq (by omega) hLabels
    ((hLabelQuot.trans hRem).trans hrank)
    ((Nat.div_le_self _ _).trans_lt (hLabelQuot.trans_lt (hRem.trans_lt hbits)))
    hmaxL hPow2 hregion (by omega : dst+2 < fr)
  light_call hThird with mask m₃ hPost
  obtain ⟨rfl,hRem3,hKeep3⟩ := hPost
  have hMaskWord : ((rank%width/labels/labels : ℕ) : ℤ) ≤ lim.word := by
    have hLe : rank%width/labels/labels ≤ rank :=
      (Nat.div_le_self _ _).trans (hLabelQuot.trans hRem)
    have h : (rank : ℤ) ≤ lim.word := by omega
    exact (show ((rank%width/labels/labels : ℕ) : ℤ) ≤ rank by exact_mod_cast hLe).trans h
  light_store dst ((rank/width : ℕ) : ℤ)
  light_store (dst+1) ((rank%width/labels/labels : ℕ) : ℤ)
  light_set (0 : ℤ)
  let out := Function.update (Function.update m₃ dst ((rank/width : ℕ) : ℤ))
    (dst+1) ((rank%width/labels/labels : ℕ) : ℤ)
  change out dst = _ ∧ out (dst+1) = _ ∧ out (dst+2) = _ ∧ out (dst+3) = _ ∧ _
  refine ⟨?_,?_,?_,?_,?_⟩
  · simp [out]
  · simp [out]
  · simpa [out,Function.update_of_ne (show dst+2 ≠ dst by omega),
      Function.update_of_ne (show dst+2 ≠ dst+1 by omega)] using hRem3
  · simpa [out,Function.update_of_ne (show dst+3 ≠ dst by omega),
      Function.update_of_ne (show dst+3 ≠ dst+1 by omega),hKeep3 _ (by omega : dst+3 < fr)
        (show dst+3 ≠ dst+2 by omega)] using hRem2
  · intro i hi hOutside
    unfold Outside at hOutside
    change out i = μ i
    unfold out
    rw [Function.update_of_ne (show i ≠ dst+1 by omega),Function.update_of_ne (show i ≠ dst by omega),
      hKeep3 _ hi (by omega),hKeep2 _ hi (by omega),hKeep1 _ hi (by omega)]

/-- Decode a physical band rank using the caller's catalog order. -/
theorem selectorBandRouteOf_meets
    {lim : Limits} {P : Program}
    {d entry pDivmod pMod pQuot rank fr powers bits dst V M k : ℕ} {μ : ℕ → ℤ}
    (good : Finset (WalshBandBlock M k)) (order : ↥good ≃ Fin good.card)
    (hw : 0 < selectorPhysicalBandWidth good)
    (he : P[entry]? = some (selectorBandRouteBody pDivmod))
    (hDiv : P[pDivmod]? = some (selectorNatDivmodBody pMod pQuot))
    (hm : P[pMod]? = some emodBody) (hq : P[pQuot]? = some exactQuotientBody)
    (hdepth : d+1 < lim.depth)
    (hWidth : Emod.Pre lim (selectorPhysicalBandWidth good) V fr)
    (hLabels : Emod.Pre lim (2^k) V fr)
    (hrank : rank ≤ V) (hbits : rank < 2^bits)
    (hmaxW : (selectorPhysicalBandWidth good : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hmaxL : (2 : ℤ)^k*(2 : ℤ)^bits ≤ lim.word)
    (hpow : Seg μ powers (powList 2 bits)) (hregion : powers+bits ≤ fr)
    (hDst : dst+4 ≤ fr) (hSep : Apart powers bits dst 4) :
    let width := selectorPhysicalBandWidth good
    let suffix := (selectorPhysicalSuffixRankOf order).symm ⟨rank%width,Nat.mod_lt _ hw⟩
    Meets lim P entry d [rank,width,((2^k : ℕ) : ℤ),fr,powers,bits,dst] μ
      (selectorBandRouteTime rank width (2^k) bits) (fun _ out =>
        out dst = ((rank/width : ℕ) : ℤ) ∧
        out (dst+1) = (order suffix.1).val ∧
        out (dst+2) = (walshWordIndex k suffix.2.1).val ∧
        out (dst+3) = (walshWordIndex k suffix.2.2).val ∧
        ∀ i < fr, Outside dst 4 i → out i = μ i) := by
  let width := selectorPhysicalBandWidth good
  have hDecode := selectorPhysicalSuffixRankOf_decode order ⟨rank%width,Nat.mod_lt _ hw⟩
  dsimp only at hDecode
  have hPower : (4 : ℕ)^k = 2^k*2^k := by rw [← mul_pow]; rfl
  rw [hPower,Nat.mod_mul_right_div_self,Nat.mod_mul_right_mod] at hDecode
  refine (selectorBandRoute_meets he hDiv hm hq hdepth hWidth hLabels hrank hbits hmaxW
    (by exact_mod_cast hmaxL) hpow hregion hDst hSep).mono le_rfl ?_
  rintro _ out ⟨hBand,hMask,hNormal,hFrequency,hKeep⟩
  rw [Nat.div_div_eq_div_mul] at hMask
  exact ⟨hBand,hMask.trans (congrArg (fun n : ℕ => (n : ℤ)) hDecode.1.symm),
    hNormal.trans (congrArg (fun n : ℕ => (n : ℤ)) hDecode.2.1.symm),
    hFrequency.trans (congrArg (fun n : ℕ => (n : ℤ)) hDecode.2.2.symm),hKeep⟩

theorem selectorBandRoute_sorted_meets
    {lim : Limits} {P : Program}
    {d entry pDivmod pMod pQuot rank fr powers bits dst V M k : ℕ} {μ : ℕ → ℤ}
    (good : Finset (WalshBandBlock M k)) (hw : 0 < selectorPhysicalBandWidth good)
    (he : P[entry]? = some (selectorBandRouteBody pDivmod))
    (hDiv : P[pDivmod]? = some (selectorNatDivmodBody pMod pQuot))
    (hm : P[pMod]? = some emodBody) (hq : P[pQuot]? = some exactQuotientBody)
    (hdepth : d+1 < lim.depth)
    (hWidth : Emod.Pre lim (selectorPhysicalBandWidth good) V fr)
    (hLabels : Emod.Pre lim (2^k) V fr)
    (hrank : rank ≤ V) (hbits : rank < 2^bits)
    (hmaxW : (selectorPhysicalBandWidth good : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hmaxL : (2 : ℤ)^k*(2 : ℤ)^bits ≤ lim.word)
    (hpow : Seg μ powers (powList 2 bits)) (hregion : powers+bits ≤ fr)
    (hDst : dst+4 ≤ fr) (hSep : Apart powers bits dst 4) :
    let width := selectorPhysicalBandWidth good
    let suffix := (selectorPhysicalSortedSuffixRank good).symm ⟨rank%width,Nat.mod_lt _ hw⟩
    Meets lim P entry d [rank,width,((2^k : ℕ) : ℤ),fr,powers,bits,dst] μ
      (selectorBandRouteTime rank width (2^k) bits) (fun _ out =>
        out dst = ((rank/width : ℕ) : ℤ) ∧
        out (dst+1) = (selectorPhysicalGoodRank good suffix.1).val ∧
        out (dst+2) = (walshWordIndex k suffix.2.1).val ∧
        out (dst+3) = (walshWordIndex k suffix.2.2).val ∧
        ∀ i < fr, Outside dst 4 i → out i = μ i) := by
  exact selectorBandRouteOf_meets good (selectorPhysicalGoodRank good) hw he hDiv hm hq
    hdepth hWidth hLabels hrank hbits hmaxW hmaxL hpow hregion hDst hSep

/-- The actual rank-routing cost is linear in the binary address and
quotient table lengths. -/
theorem selectorBandRouteTime_le {rank width labels bits rankBits : ℕ} (hrank : rank < 2^rankBits) :
    selectorBandRouteTime rank width labels bits ≤ 129*rankBits+87*bits+326 := by
  have hRound {value divisor : ℕ} (hv : value ≤ rank) : emodRounds value divisor ≤ rankBits := by
    rw [emodRounds,Nat.size_le]
    exact (Nat.div_le_self _ _).trans_lt (hv.trans_lt hrank)
  have hW := hRound (divisor := width) (le_rfl : rank ≤ rank)
  have hL := hRound (divisor := labels) (Nat.mod_le rank width)
  have hL' := hRound (divisor := labels)
    ((Nat.div_le_self (rank%width) labels).trans (Nat.mod_le rank width))
  unfold selectorBandRouteTime selectorNatDivmodTime emodTime exactQuotientTime
  omega

end APSPResearch

end

/-! ### merged from `FullFoldHostParameters` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

/-- Compute an exact natural power using only local registers. -/
def fullFoldPowerBody : Stmt :=
  .set 2 (k 1) ;;
  .for 3 (v 1) (.set 2 (v 2 *' v 0)) ;;
  .set 0 (v 2)

theorem fullFoldPower_meets {lim : Limits} {P : Program} {p d base exponent : ℕ}
    {μ : ℕ → ℤ}
    (he : P[p]? = some fullFoldPowerBody) (hb : 1 ≤ base)
    (hw : ((base^exponent : ℕ) : ℤ) ≤ lim.word) (hexp : (exponent : ℤ) ≤ lim.word) :
    Meets lim P p d [base,exponent] μ (20*exponent+15)
      (fun ret out => ret = ((base^exponent : ℕ) : ℤ) ∧ out = μ) := by
  apply Meets.of_body he
  let inv (j : ℕ) (σ : State) : Prop :=
    σ = ⟨frame [(base : ℤ),exponent,((base^j : ℕ) : ℤ),j],μ⟩
  have hw' (j : ℕ) (hj : j ≤ exponent) : ((base^j : ℕ) : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr (Nat.pow_le_pow_right hb hj)).trans hw
  have hOne := hw' 0 (Nat.zero_le _)
  simp only [pow_zero,Nat.cast_one] at hOne
  unfold fullFoldPowerBody
  light_set 1
  have hloop : Ends lim P d (.for 3 (v 1) (.set 2 (v 2 *' v 0)))
      ⟨frame [(base : ℤ),exponent,1],μ⟩ (20*exponent+8) (inv exponent) := by
    refine Ends.for inv exponent 10 ?_ ?_ ?_ ?_ hexp ?_
    · simp [inv,update_frame_setLocal,setLocal]
    · intro j σ hj _ hσ
      change σ = _ at hσ
      subst σ
      have hfit := hw' (j+1) (Nat.succ_le_of_lt hj)
      have hf : (base : ℤ)^j * base ≤ lim.word := by simpa only [Nat.cast_pow,pow_succ,Nat.cast_mul] using hfit
      have hf0 : 0 ≤ (base : ℤ)^j * base := by positivity
      light_set (((base^(j+1) : ℕ) : ℤ)) using pow_succ,Nat.cast_mul
      simp [inv,update_frame_setLocal,setLocal,Nat.cast_add]
    · intro σ _ h
      exact h
    · intro j σ _ _ h
      change σ = _ at h
      subst σ
      simp
    · simp [Expr.cost]
      omega
  refine Ends.pieceThen hloop ?_ (by light_time)
  intro σ hσ
  change σ = _ at hσ
  subst σ
  have hFinal := hw' exponent le_rfl
  light_set ((base^exponent : ℕ) : ℤ)
  exact ⟨by simp [frame,setLocal],rfl⟩


/-- Compute the exact rational-power block width with the verified
integer root routine. The only scratch writes are the binary power table. -/
def fullFoldBlockWidthBody (pPower pBits pTable pRoot : ℕ) : Stmt :=
  .call pPower [v 0,v 1] 4 ;;
  .call pBits [v 4] 5 ;;
  .call pTable [v 3,v 5,k 2] 6 ;;
  .call pRoot [v 4,v 2,v 3,v 5] 0

def fullFoldBlockWidthTime (n num den : ℕ) : ℕ :=
  (20*num+15)+blockBitsTime (n^num)+powTableTime (Nat.size (n^num))+
    cutoffRootTime (n^num) den+60

theorem fullFoldBlockWidth_meets {lim : Limits} {P : Program}
    {d entry pPower pBits pTable pRoot pCapped n num den powers : ℕ} {μ : ℕ → ℤ}
    (he : P[entry]? = some (fullFoldBlockWidthBody pPower pBits pTable pRoot))
    (hp : P[pPower]? = some fullFoldPowerBody) (hb : P[pBits]? = some blockBitsBody)
    (ht : P[pTable]? = some powTableBody) (hr : P[pRoot]? = some (cutoffRootBody pCapped))
    (hc : P[pCapped]? = some cappedPowerBody) (hdepth : d+1 < lim.depth)
    (hn : 1 ≤ n) (hden : 0 < den) (hNumWord : (num : ℤ) ≤ lim.word)
    (hDenWord : (den : ℤ) ≤ lim.word)
    (hNWord : (n : ℤ) ≤ lim.word)
    (hspace : powers+Nat.size (n^num) ≤ lim.space) (hw : (lim.space : ℤ) ≤ lim.word)
    (hRootWord : ((n^num : ℕ) : ℤ)*(2*2^Nat.size (n^num)) ≤ lim.word) :
    Meets lim P entry d [n,num,den,powers] μ (fullFoldBlockWidthTime n num den)
      (fun ret out => ret = (rationalPowerBlockSize n num den : ℤ) ∧
        SameOutside μ out powers (Nat.size (n^num))) := by
  let target := n^num
  let bits := Nat.size target
  have hPos : 0 < target := pow_pos (by omega) _
  have hPosZ : (1 : ℤ) ≤ target := Int.ofNat_le.mpr hPos
  have hTwoPow : (1 : ℤ) ≤ 2^bits := one_le_pow₀ (by norm_num)
  have hRoot : (target : ℤ)*(2*2^bits) ≤ lim.word := hRootWord
  have hTwo : (2 : ℤ) ≤ lim.word := by
    have h := mul_nonneg (sub_nonneg.mpr hPosZ) (show (0 : ℤ) ≤ 2^bits by positivity)
    nlinarith only [hRoot,h,hTwoPow]
  have hBitsPower : (2 : ℤ)^bits ≤ lim.word := by
    nlinarith only [hRoot, mul_nonneg (sub_nonneg.mpr hPosZ) (show (0 : ℤ) ≤ 2^bits by positivity),hTwoPow]
  have hTargetWord : (target : ℤ) ≤ lim.word := by
    have h := mul_nonneg (show (0 : ℤ) ≤ target by positivity)
      (show (0 : ℤ) ≤ 2*2^bits-1 by omega)
    nlinarith only [h,hRoot]
  have hBitsWord : (bits : ℤ) ≤ lim.word := by change powers+bits ≤ lim.space at hspace; omega
  have hPowerBound (j : ℕ) (hj : j ≤ bits) : ((2^j : ℕ) : ℤ) ≤ lim.word := by
    have h := Nat.pow_le_pow_right (by decide : 0 < 2) hj
    exact (by exact_mod_cast h : ((2^j : ℕ) : ℤ) ≤ (2 : ℤ)^bits).trans hBitsPower
  apply Meets.of_body he
  unfold fullFoldBlockWidthBody fullFoldBlockWidthTime
  have hpRun := fullFoldPower_meets (d := d+1) (μ := μ) hp hn hTargetWord hNumWord
  light_call hpRun with r mem hp'
  obtain ⟨hpRet,hpMem⟩ := hp'
  subst r
  subst mem
  have hbRun := blockBits_meets (d := d+1) (μ := μ) hb hBitsPower hBitsWord
  light_call hbRun using target with b mem hb'
  obtain ⟨hbRet,hbMem⟩ := hb'
  subst b
  subst mem
  have htRun := powTable_meets (d := d+1) (μ := μ) ht hw hspace hPowerBound
  light_call htRun using bits,target with unused mem ht'
  have hrRun := cutoffRoot_meets (d := d+1) hr hc (by omega) hPos hden ht'.1
    hspace hw hDenWord hRoot
  exact Ends.callTo hrRun (fun _ _ ⟨hRet,rfl⟩ => ⟨hRet,ht'.2⟩) (by light_side [target,bits,Nat.cast_pow])
    (by omega) (by light_time [target,bits])


/-- Compute the divisibility cutoff for a dyadic sieve window. The
binary logarithms stay in registers and division reuses the native routine. -/
def fullFoldGapCutoffBody (pLog pDiv : ℕ) : Stmt :=
  .call pLog [v 0] 6 ;;
  .call pLog [v 1] 7 ;;
  .call pDiv [v 6,v 7,v 2,v 3,v 4,v 5] 0

theorem fullFoldGapCutoff_meets {lim : Limits} {P : Program}
    {d entry pLog pDiv pMod pQuot gap exponent fr powers bits tmp V : ℕ} {μ : ℕ → ℤ}
    (he : P[entry]? = some (fullFoldGapCutoffBody pLog pDiv))
    (hl : P[pLog]? = some log2Body)
    (hDiv : P[pDiv]? = some (selectorNatDivmodBody pMod pQuot))
    (hMod : P[pMod]? = some emodBody) (hQuot : P[pQuot]? = some exactQuotientBody)
    (hDepth : d+1 < lim.depth) (hSmall : (3 : ℤ) ≤ lim.word)
    (hPre : Emod.Pre lim exponent V fr) (hGap : Nat.log 2 gap ≤ V)
    (hGapWord : ((2*gap+2 : ℕ) : ℤ) ≤ lim.word)
    (hFloorWord : ((2*2^exponent+2 : ℕ) : ℤ) ≤ lim.word)
    (hBits : Nat.log (2^exponent) gap < 2^bits)
    (hWord : (exponent : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hPowers : Seg μ powers (powList 2 bits)) (hPowerEnd : powers+bits ≤ fr)
    (hTmp : tmp < fr) :
    Meets lim P entry d [gap,((2^exponent : ℕ) : ℤ),fr,powers,bits,tmp] μ
      (log2Time gap+log2Time (2^exponent)+selectorNatDivmodTime (Nat.log 2 gap) exponent bits+40)
      (fun ret out => ret = (Nat.log (2^exponent) gap : ℤ) ∧
        ∀ i < fr, i ≠ tmp → out i = μ i) := by
  have hEq := Nat.log_pow_left 2 exponent gap
  have hExp : Nat.log 2 (2^exponent) = exponent := Nat.log_pow (by decide) _
  have hg := log2_meets (d := d+1) hl μ hGapWord
  have hf := log2_meets (d := d+1) hl μ hFloorWord
  have hq := selectorNatDivmod_meets (d := d+1) hDiv hMod hQuot (by omega)
    hPre hGap (by rwa [hEq] at hBits) hWord hPowers hPowerEnd hTmp
  apply Meets.of_body he
  unfold fullFoldGapCutoffBody
  light_call hg with gapLog mem hg'
  obtain ⟨hr,hm⟩ := hg'
  subst gapLog
  subst mem
  light_call hf with floorLog mem hf'
  obtain ⟨hr,hm⟩ := hf'
  subst floorLog
  subst mem
  exact Ends.callTo hq (fun _ _ ⟨hRet,_,hKeep⟩ => ⟨by rwa [hEq],hKeep⟩)
    (by light_side [hExp]) (by omega) (by light_time)


/-- Compute and serialize the width, cutoff guard, and dyadic window. -/
def fullFoldSieveParametersBody (pWidth pGuard pCeil : ℕ) : Stmt :=
  .call pWidth [v 0,v 1,v 2,v 3] 9 ;;
  .call pGuard [v 4,v 5,v 9,v 6,v 3,v 7] 10 ;;
  .call pCeil [v 10] 11 ;;
  .store (v 8) (v 9) ;;
  .store (v 8 +' k 1) (v 10) ;;
  .store (v 8 +' k 2) (v 11) ;;
  .set 0 (k 0)

theorem fullFoldSieveParameters_meets {lim : Limits} {P : Program}
    {d entry pWidth pGuard pCeil n num den powers threshold gap rounds inflation dst : ℕ}
    {μ : ℕ → ℤ}
    (he : P[entry]? = some (fullFoldSieveParametersBody pWidth pGuard pCeil))
    (hceil : P[pCeil]? = some dyadicCeilBody)
    (hdepth : d < lim.depth)
    (hArgs : ∀ i ∈ [n,num,den,powers,threshold,gap,rounds,inflation], (i : ℤ) ≤ lim.word)
    (hDst : dst+3 ≤ lim.space) (hw : (lim.space : ℤ) ≤ lim.word) (hTwo : 2 ≤ lim.word)
    (hWidths : let block := rationalPowerBlockSize n num den
      let guard := scheduleCutoffGuard threshold inflation gap block rounds
      (block : ℤ) ≤ lim.word ∧ (guard : ℤ) ≤ lim.word ∧
      (2 : ℤ)^Nat.clog 2 guard ≤ lim.word)
    (hWidth : Meets lim P pWidth (d+1) [n,num,den,powers] μ (fullFoldBlockWidthTime n num den)
      (fun ret out => ret = (rationalPowerBlockSize n num den : ℤ) ∧
        SameOutside μ out powers (Nat.size (n^num))))
    (hGuard : ∀ mem, SameOutside μ mem powers (Nat.size (n^num)) →
      let block := rationalPowerBlockSize n num den
      Meets lim P pGuard (d+1) [threshold,gap,block,rounds,powers,inflation] mem
        (scheduleCutoffGuardTime gap block rounds) (fun ret out =>
          ret = (scheduleCutoffGuard threshold inflation gap block rounds : ℤ) ∧
          SameOutside mem out powers (Nat.size (4*block)))) :
    let block := rationalPowerBlockSize n num den
    let guard := scheduleCutoffGuard threshold inflation gap block rounds
    let floor := 2^Nat.clog 2 guard
    Meets lim P entry d [n,num,den,powers,threshold,gap,rounds,inflation,dst] μ
      (fullFoldBlockWidthTime n num den+scheduleCutoffGuardTime gap block rounds+
        dyadicCeilTime guard+100) fun ret out =>
      ret = 0 ∧ Seg out dst [block,guard,(floor : ℕ)] ∧
      ∀ i, Outside powers (max (Nat.size (n^num)) (Nat.size (4*block))) i →
        Outside dst 3 i → out i = μ i := by
  dsimp only at hWidths ⊢
  let block := rationalPowerBlockSize n num den
  let guard := scheduleCutoffGuard threshold inflation gap block rounds
  let floor : ℕ := 2^Nat.clog 2 guard
  obtain ⟨hBlock,hGWord,hFloor⟩ := hWidths
  have hN := hArgs n (by simp)
  have hNum := hArgs num (by simp)
  have hDen := hArgs den (by simp)
  have hThreshold := hArgs threshold (by simp)
  have hGap := hArgs gap (by simp)
  have hRounds := hArgs rounds (by simp)
  have hInflation := hArgs inflation (by simp)
  have hPowPtr := hArgs powers (by simp)
  apply Meets.of_body he
  unfold fullFoldSieveParametersBody
  light_call hWidth using block,guard with bw mem hW
  obtain ⟨hBw,hKeep⟩ := hW
  subst bw
  have hGuardRun := hGuard mem hKeep
  light_call hGuardRun using block,guard with g mid hG
  obtain ⟨hGVal,hGKeep⟩ := hG
  subst g
  have hCeilRun := dyadicCeil_meets (d := d+1) (μ := mid) hceil hFloor
  light_call hCeilRun using block,guard with f ready hF
  obtain ⟨hFVal,hFMem⟩ := hF
  subst f
  subst ready
  light_store dst (block : ℤ) using block
  light_store (dst+1) (guard : ℤ) using block,guard
  light_store (dst+2) (floor : ℤ) using block,guard,floor,Nat.cast_pow
  refine Ends.setTo 0 ⟨rfl,?_,?_⟩ (by light_side) (by light_time [block,guard])
  · intro j hj
    have hj' : j < 3 := hj
    interval_cases j <;> simp [block,guard,floor]
  · intro i hp hd
    change Outside powers (max (Nat.size (n^num)) (Nat.size (4*block))) i at hp
    have hp₁ : Outside powers (Nat.size (n^num)) i := by
      unfold Outside at *
      omega
    have hp₂ : Outside powers (Nat.size (4*block)) i := by
      unfold Outside at *
      omega
    have hEq := (hGKeep i hp₂).trans (hKeep i hp₁)
    unfold Outside at hd
    simpa only [Function.update_of_ne (by omega : i ≠ dst+2),
      Function.update_of_ne (by omega : i ≠ dst+1),Function.update_of_ne (by omega : i ≠ dst)]
      using hEq

/-- Instantiate both parameter calls with their verified native bodies. -/
theorem fullFoldSieveParameters_native_meets {lim : Limits} {P : Program}
    {d entry pWidth pGuard pCeil pPower pBits pTable pRoot pCapped n num den powers threshold gap rounds inflation dst : ℕ}
    {μ : ℕ → ℤ}
    (he : P[entry]? = some (fullFoldSieveParametersBody pWidth pGuard pCeil))
    (hceil : P[pCeil]? = some dyadicCeilBody)
    (hwidth : P[pWidth]? = some (fullFoldBlockWidthBody pPower pBits pTable pRoot))
    (hguard : P[pGuard]? = some (scheduleCutoffGuardBody pBits pTable pRoot))
    (hp : P[pPower]? = some fullFoldPowerBody) (hb : P[pBits]? = some blockBitsBody)
    (ht : P[pTable]? = some powTableBody) (hr : P[pRoot]? = some (cutoffRootBody pCapped))
    (hc : P[pCapped]? = some cappedPowerBody) (hdepth : d+2 < lim.depth)
    (hn : 1 ≤ n) (hden : 0 < den) (hrPos : 0 < rounds)
    (hspace : powers+Nat.size (n^num) ≤ lim.space)
    (hRootWord : ((n^num : ℕ) : ℤ)*(2*2^Nat.size (n^num)) ≤ lim.word)
    (hFour : 4 ≤ lim.word) (hGapWord : (2 : ℤ)^Nat.size gap ≤ lim.word)
    (hGapBitsWord : (Nat.size gap : ℤ) ≤ lim.word)
    (hBounds : let block := rationalPowerBlockSize n num den
      powers+Nat.size (4*block) ≤ lim.space ∧
      ((4*block : ℕ) : ℤ)*(2*2^Nat.size (4*block)) ≤ lim.word ∧
      ((4*scheduleGapBits inflation gap*rationalPowerBlockSize (4*block) 1 rounds : ℕ) : ℤ)
        ≤ lim.word)
    (hArgs : ∀ i ∈ [n,num,den,powers,threshold,gap,rounds,inflation], (i : ℤ) ≤ lim.word)
    (hDst : dst+3 ≤ lim.space) (hw : (lim.space : ℤ) ≤ lim.word) (hTwo : 2 ≤ lim.word)
    (hFloor : let block := rationalPowerBlockSize n num den
      let guard := scheduleCutoffGuard threshold inflation gap block rounds
      (2 : ℤ)^Nat.clog 2 guard ≤ lim.word) :
    let block := rationalPowerBlockSize n num den
    let guard := scheduleCutoffGuard threshold inflation gap block rounds
    let floor := 2^Nat.clog 2 guard
    Meets lim P entry d [n,num,den,powers,threshold,gap,rounds,inflation,dst] μ
      (fullFoldBlockWidthTime n num den+scheduleCutoffGuardTime gap block rounds+
        dyadicCeilTime guard+100) fun ret out =>
      ret = 0 ∧ Seg out dst [block,guard,(floor : ℕ)] ∧
      ∀ i, Outside powers (max (Nat.size (n^num)) (Nat.size (4*block))) i →
        Outside dst 3 i → out i = μ i := by
  obtain ⟨hGuardSpace,hGuardWord,hProduct⟩ := hBounds
  let block := rationalPowerBlockSize n num den
  let guard := scheduleCutoffGuard threshold inflation gap block rounds
  have hGuard : (guard : ℤ) ≤ lim.word := by
    have h := Nat.le_pow_clog (b := 2) (by decide) guard
    exact (by exact_mod_cast h : (guard : ℤ) ≤ (2 : ℤ)^Nat.clog 2 guard).trans hFloor
  have hBlock : (block : ℤ) ≤ lim.word := by
    change ((4*block : ℕ) : ℤ)*(2*2^Nat.size (4*block)) ≤ lim.word at hGuardWord
    have hPow : (1 : ℤ) ≤ 2^Nat.size (4*block) := one_le_pow₀ (by norm_num)
    have h := mul_le_mul_of_nonneg_left (show (1 : ℤ) ≤ 2*2^Nat.size (4*block) by omega)
      (show (0 : ℤ) ≤ ((4*block : ℕ) : ℤ) by positivity)
    rw [mul_one] at h
    push_cast at h hGuardWord
    omega
  refine fullFoldSieveParameters_meets he hceil (by omega) hArgs hDst hw hTwo
    ⟨hBlock,hGuard,hFloor⟩ ?_ ?_
  · exact fullFoldBlockWidth_meets hwidth hp hb ht hr hc (by omega) hn hden
      (hArgs num (by simp)) (hArgs den (by simp)) (hArgs n (by simp)) hspace hw hRootWord
  · intro mem _
    exact scheduleCutoffGuard_meets hguard hb ht hr hc (by omega) (Nat.succ_pos _) hrPos
      hGuardSpace hw (hArgs rounds (by simp)) hFour hGuardWord hGapWord hGapBitsWord hProduct

end APSPResearch

end

/-! ### merged from `OracleLightOracleEntry` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2 ThreeSumApsp.WordRam

def oracleLightWidthGuard (power n U s modulus : ℕ) : ℕ :=
  (n+U+s+modulus+128)^power

/-- The raw oracle reads this header at virtual cells 83 through 88.
The two preceding words are reserved for the selector dispatcher. -/
def oracleLightHeaderWords (x : OracleInst) : List ℤ :=
  [x.n,x.U,x.s,x.p,((x.n*x.n : ℕ) : ℤ),x.len]

/-- The addresses initialized by the entry before starting the kernel. -/
def oracleLightInputCells (x : OracleInst) : Set ℤ :=
  {z | ∃ i < (oracleLightHeaderWords x).length, z = 83+(i : ℤ)} ∪
  {z | ∃ i < x.AB.length, z = 128+(i : ℤ)} ∪
  {z | ∃ i < x.BC.length, z = 128+(x.n*x.n : ℕ)+(i : ℤ)} ∪
  {z | ∃ i < x.AC.length, z = 128+2*(x.n*x.n : ℕ)+(i : ℤ)}

theorem oracleLightInputCells_tracked {x : OracleInst} {μ prep : ℕ → ℤ}
    {w fr bias bound : ℕ} (hw : 0 < w) (hx : x.toTriInst.Pre μ fr)
    (hU : (x.U : ℤ) < (2 : ℤ)^(w-1))
    (hHeadFit : ∀ a ∈ oracleLightHeaderWords x, a < (2 : ℤ)^(w-1))
    (hHead : Seg prep (bias+83) (oracleLightHeaderWords x))
    (hAB : Seg prep (bias+128) x.AB)
    (hBC : Seg prep (bias+128+x.n*x.n) x.BC)
    (hAC : Seg prep (bias+128+2*(x.n*x.n)) x.AC) :
    OracleWordTrackedHeap bias fr bound (oracleLightInputCells x) prep
      (fun z => BitVec.ofInt w (prep (oracleWordAddress bias z))) := by
  apply oracleWordTrackedHeap_of_signed hw
  have hSigned {a : ℤ} (h : |a| ≤ (x.U : ℤ)) :
      -(2 : ℤ)^(w-1) ≤ a ∧ a < (2 : ℤ)^(w-1) := by
    rw [abs_le] at h
    omega
  have hSeg {a : ℕ} {l : List ℤ} (h : Seg prep (bias+a) l) {i : ℕ}
      (hi : i < l.length) : prep (oracleWordAddress bias ((a : ℤ)+i)) = l[i] := by
    rw [oracleWordAddress_add (by omega : -(bias : ℤ) ≤ (a : ℤ))]
    have ha : oracleWordAddress bias (a : ℤ) = bias+a := by
      unfold oracleWordAddress
      rw [← Int.natCast_add,Int.toNat_natCast]
    rw [ha]
    exact h i hi
  intro z hz _ _
  rcases hz with (((⟨i,hi,rfl⟩ | ⟨i,hi,rfl⟩) | ⟨i,hi,rfl⟩) | ⟨i,hi,rfl⟩)
  · have h := hSeg hHead hi
    change prep (oracleWordAddress bias (83+(i : ℤ))) = _ at h
    rw [h]
    have hm := List.getElem_mem hi
    have hNonneg : ∀ a ∈ oracleLightHeaderWords x, 0 ≤ a := by
      intro a ha
      simp only [oracleLightHeaderWords,List.mem_cons,List.not_mem_nil,or_false] at ha
      rcases ha with h|h|h|h|h|h <;> rw [h] <;> positivity
    exact ⟨(neg_nonpos.mpr (by positivity)).trans (hNonneg _ hm), hHeadFit _ hm⟩
  · have h := hSeg hAB hi
    change prep (oracleWordAddress bias (128+(i : ℤ))) = _ at h
    rw [h]
    exact hSigned (hx.leAB _ (List.getElem_mem hi))
  · have he : ((128+x.n*x.n : ℕ) : ℤ) = 128+(x.n*x.n : ℕ) := by push_cast; ring
    rw [← he, hSeg (by simpa only [Nat.add_assoc] using hBC) hi]
    exact hSigned (hx.leBC _ (List.getElem_mem hi))
  · have he : ((128+2*(x.n*x.n) : ℕ) : ℤ) = 128+2*(x.n*x.n : ℕ) := by push_cast; ring
    rw [← he, hSeg (by simpa only [Nat.add_assoc] using hAC) hi]
    exact hSigned (hx.leAC _ (List.getElem_mem hi))

def oracleLightHeaderBody : Stmt :=
  .store (v 0 +' k 83) (v 1) ;;
  .store (v 0 +' k 84) (v 2) ;;
  .store (v 0 +' k 85) (v 3) ;;
  .store (v 0 +' k 86) (v 4) ;;
  .store (v 0 +' k 87) (v 5) ;;
  .store (v 0 +' k 88) (v 6)

theorem oracleLightHeader_meets {lim : Limits} {P : Program} {entry d bias : ℕ}
    {μ : ℕ → ℤ} (x : OracleInst)
    (he : P[entry]? = some oracleLightHeaderBody)
    (hSpace : bias+89 ≤ lim.space) (hWords : (lim.space : ℤ) ≤ lim.word) :
    Meets lim P entry d ((bias : ℤ) :: oracleLightHeaderWords x) μ 30
      (fun _ out => Seg out (bias+83) (oracleLightHeaderWords x) ∧ Kept μ out (bias+83)) := by
  apply Meets.of_body he
  unfold oracleLightHeaderBody oracleLightHeaderWords
  light_store (bias+83) (x.n : ℤ)
  light_store (bias+84) (x.U : ℤ)
  light_store (bias+85) (x.s : ℤ)
  light_store (bias+86) (x.p : ℤ)
  light_store (bias+87) ((x.n*x.n : ℕ) : ℤ)
  light_store (bias+88) (x.len : ℤ)
  constructor
  · intro i hi
    change i < 6 at hi
    interval_cases i <;> simp
  · intro i hi
    simp only [Function.update_apply,if_neg (show i ≠ bias+83 by omega),
      if_neg (show i ≠ bias+84 by omega),if_neg (show i ≠ bias+85 by omega),
      if_neg (show i ≠ bias+86 by omega),if_neg (show i ≠ bias+87 by omega),
      if_neg (show i ≠ bias+88 by omega)]

/-- Recover the exact raw header words from the native writer, even
after the matrix copies have filled the following arena. -/
theorem oracleLightHeader_raw {w bias lower bound : ℕ} {μ prep : ℕ → ℤ}
    {m : ℤ → BitVec w} (x : OracleInst)
    (hHeader : Seg μ (bias+83) (oracleLightHeaderWords x))
    (hKept : Kept μ prep (bias+128))
    (hHeap : OracleWordHeap bias lower bound prep m) (hLower : lower ≤ bias+83) (hEnd : bias+89 ≤ bound) :
    ∀ i, ∀ hi : i < (oracleLightHeaderWords x).length,
      m (83+(i : ℤ)) = BitVec.ofInt w (oracleLightHeaderWords x)[i] := by
  have hBase : oracleWordAddress bias (83 : ℤ) = bias+83 := by
    unfold oracleWordAddress
    change ((bias : ℤ)+(↑(83 : ℕ) : ℤ)).toNat = _
    rw [← Int.natCast_add,Int.toNat_natCast]
  refine oracleWordHeap_encodedSegment hHeap (by omega) ?_ ?_ ?_
  · rwa [hBase]
  · simpa only [hBase,oracleLightHeaderWords,List.length_cons,List.length_nil] using hEnd
  · rw [hBase]
    exact hHeader.of_kept hKept (by simp [oracleLightHeaderWords])

/-- Candidate virtual arena for a fixed raw counting program. Its
positive addresses contain a small header, the three input matrices,
and the output payload. The rest of the arena is scratch. -/
def oracleLightOracleEntryBody (pPower pCeil pDiv pHeader pBridge power exit : ℕ) : Stmt :=
  .call pPower [v 0 +' v 1 +' v 5 +' v 6 +' k 128,k power] 8 ;;
  .call pCeil [v 8] 9 ;;
  .set 10 (k 2 *' v 9) ;;
  .set 11 (v 7 +' v 9) ;;
  .set 12 (v 11 +' v 9) ;;
  .call pDiv [v 0 +' v 5 -' k 1,v 5] 13 ;;
  .set 14 (v 0 *' v 0) ;;
  .set 15 (v 13 *' v 14) ;;
  .call pHeader [v 11,v 0,v 1,v 5,v 6,v 14,v 15] 16 ;;
  .call pBridge [v 2,v 3,v 4,v 14,v 11 +' k 128,v 11,v 12,v 9,v 10,
    k exit,v 11 +' k 128 +' (k 3 *' v 14),v 7,v 15] 0 ;;
  .skip

def oracleLightOracleEntryTime (power n U s modulus bridgeTime : ℕ) : ℕ :=
  20*power+15+dyadicCeilTime (oracleLightWidthGuard power n U s modulus)+
    tDiv (n+s-1) s+bridgeTime+205

/-- Compute the virtual layout from the actual task arguments and call
the scratch bridge with that exact layout. -/
theorem oracleLightOracleEntry_meets {lim : Limits} {P : Program}
    {entry pPower pCeil pDiv pHeader pBridge power exit d fr bridgeTime : ℕ}
    {μ : ℕ → ℤ} (x : OracleInst)
    (he : P[entry]? = some (oracleLightOracleEntryBody pPower pCeil pDiv pHeader pBridge power exit))
    (hp : P[pPower]? = some fullFoldPowerBody) (hc : P[pCeil]? = some dyadicCeilBody)
    (hDiv : P[pDiv]? = some divBody)
    (hHeader : P[pHeader]? = some oracleLightHeaderBody)
    (hSpaceWord : (lim.space : ℤ) ≤ lim.word)
    (hd : d < lim.depth) (hx : foldedScratchOracleTask.Pre x μ fr)
    (hPower : (power : ℤ) ≤ lim.word) (hExit : (exit : ℤ) ≤ lim.word)
    (hSource : ((x.n+x.U+x.s+x.p+128 : ℕ) : ℤ) ≤ lim.word)
    (hDivWord : ((x.n+x.s-1+x.s+1 : ℕ) : ℤ) ≤ lim.word)
    (hResources : let guard := oracleLightWidthGuard power x.n x.U x.s x.p
      let half : ℕ := 2^Nat.clog 2 guard
      let bound := fr+2*half
      ((2*half : ℕ) : ℤ) ≤ lim.word ∧ (bound : ℤ) ≤ lim.word ∧
        ((fr+half+128+3*(x.n*x.n) : ℕ) : ℤ) ≤ lim.word ∧ (x.len : ℤ) ≤ lim.word)
    (hBridge : let guard := oracleLightWidthGuard power x.n x.U x.s x.p
      let half : ℕ := 2^Nat.clog 2 guard
      let bias := fr+half
      let bound := bias+half
      bias+89 ≤ lim.space ∧
      ∀ ready, Seg ready (bias+83) (oracleLightHeaderWords x) → Kept μ ready fr →
      Meets lim P pBridge (d+1)
        [x.ab,x.bc,x.ac,((x.n*x.n : ℕ) : ℤ),((bias+128 : ℕ) : ℤ),bias,bound,half,
          ((2*half : ℕ) : ℤ),exit,((bias+128+3*(x.n*x.n) : ℕ) : ℤ),fr,x.len]
        ready bridgeTime (foldedScratchOracleTask.Post x μ fr)) :
    Meets lim P entry d (foldedScratchOracleTask.args x ++ [(fr : ℤ)]) μ
      (oracleLightOracleEntryTime power x.n x.U x.s x.p bridgeTime)
      (foldedScratchOracleTask.Post x μ fr) := by
  let g := x.n+x.U+x.s+x.p+128
  let guard := oracleLightWidthGuard power x.n x.U x.s x.p
  let half : ℕ := 2^Nat.clog 2 guard
  let bias := fr+half
  let bound := bias+half
  have hg : 1 ≤ g := by dsimp [g]; omega
  obtain ⟨hHalfWord,hBoundWord,hPayloadWord,hLenWord⟩ := hResources
  change ((2*half : ℕ) : ℤ) ≤ lim.word at hHalfWord
  have hGuard : guard ≤ half := Nat.le_pow_clog (by decide) guard
  have hh : (half : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr (by omega : half ≤ 2*half)).trans hHalfWord
  have hGuardWord : (guard : ℤ) ≤ lim.word := (Int.ofNat_le.mpr hGuard).trans hh
  have hG : (g : ℤ) ≤ lim.word := hSource
  have hPowers := fullFoldPower_meets (μ := μ) (d := d+1) hp hg hGuardWord hPower
  have hs := hx.2.1
  apply Meets.of_body he
  unfold oracleLightOracleEntryBody oracleLightOracleEntryTime
  change Ends lim P d _ ⟨frame [x.n,x.U,x.ab,x.bc,x.ac,x.s,x.p,fr],μ⟩ _ _
  light_call hPowers using g,guard,oracleLightWidthGuard with r mem₁ ⟨hGVal,rfl⟩
  have hGVal' : r = (guard : ℤ) := hGVal
  have hCeil := dyadicCeil_meets (μ := mem₁) (d := d+1) (guard := guard) hc
    (by exact_mod_cast hh)
  have hCeilTime : dyadicCeilTime guard = dyadicCeilTime (oracleLightWidthGuard power x.n x.U x.s x.p) := rfl
  light_call hCeil using hGVal',hGuardWord,hCeilTime with h mem₂ ⟨hHVal,rfl⟩
  have hH' : h = (half : ℤ) := by exact_mod_cast hHVal
  have hBound : (bound : ℤ) ≤ lim.word := by
    have hi : bound = fr+2*half := by dsimp [bound,bias]; omega
    rw [hi]
    exact hBoundWord
  have hBias : (bias : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr (Nat.le_add_right bias half)).trans hBound
  have hPay : ((bias+128+3*(x.n*x.n) : ℕ) : ℤ) ≤ lim.word := hPayloadWord
  have hN : ((x.n*x.n : ℕ) : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr (by omega : x.n*x.n ≤ bias+128+3*(x.n*x.n))).trans hPay
  light_set ((2*half : ℕ) : ℤ) using hH',Nat.cast_mul
  light_set (bias : ℤ) using hH',bias,Nat.cast_add
  light_set (bound : ℤ) using hH',bias,bound,Nat.cast_add
  have hQ := div_meets (μ := mem₂) (d := d+1) (a := x.n+x.s-1) hDiv hs hDivWord
  have hRank : ((x.n+x.s-1 : ℕ) : ℤ) = (x.n : ℤ)+x.s-1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
  light_call hQ using hRank with q mem ⟨hq,rfl⟩
  light_set ((x.n*x.n : ℕ) : ℤ) using Nat.cast_mul
  have hLenZ : (x.len : ℤ) = (((x.n+x.s-1 : ℕ) : ℤ)/x.s)*((x.n : ℤ)*x.n) := by
    simp only [OracleInst.len,Nat.cast_mul,Int.natCast_ediv]
  have hLenFits := hLenWord
  rw [hLenZ] at hLenFits
  light_set (x.len : ℤ) using hq,OracleInst.len,Nat.cast_mul,hLenFits
  have hHalfZ : (2 : ℤ)^Nat.clog 2 (oracleLightWidthGuard power x.n x.U x.s x.p) = (half : ℤ) := by
    simp only [half,guard,Nat.cast_pow,Nat.cast_ofNat]
  have hPayZ : (fr : ℤ)+half+128+3*((x.n : ℤ)*x.n) ≤ lim.word := by
    exact_mod_cast hPayloadWord
  rw [← hHalfZ] at hPayZ
  obtain ⟨hHeadSpace,hBridgeRun⟩ := hBridge
  have hHead := oracleLightHeader_meets (μ := mem) (d := d+1) x hHeader hHeadSpace hSpaceWord
  light_call hHead using oracleLightHeaderWords,bias,half,guard,Nat.cast_add with _ ready ⟨hSeg,hKeep⟩
  have hReady := hBridgeRun ready hSeg (fun i hi => hKeep i (by dsimp only [bias]; omega))
  light_call hReady using guard,half,bias,bound,Nat.cast_add,Nat.cast_mul,hPayZ with r mem hPost
  simpa [foldedScratchOracleTask,frame,setLocal] using hPost

/-- Certified raw execution plus arena headroom at the layout selected by
the native oracle entry. The certificate starts after the header write
and the matrix copies. -/
def OracleLightKernelAt (raw : List EndStatement.Instr) (power fuel : ℕ)
    (x : OracleInst) (fr : ℕ) (μ : ℕ → ℤ) (lim : Limits) : Prop :=
  let guard := oracleLightWidthGuard power x.n x.U x.s x.p
  let w := Nat.clog 2 guard+1
  let half : ℕ := 2^(w-1)
  let modulus : ℕ := 2^w
  let bias := fr+half
  let bound := bias+half
  Emod.Pre lim modulus (modulus^2) bound ∧
    128+3*(x.n*x.n)+x.len ≤ half ∧
    (∀ instr ∈ raw, ∀ a ∈ oracleWordLiteralAddresses instr,
      -(half : ℤ) ≤ a ∧ a < (half : ℤ)) ∧
    ∀ ready, Seg ready (bias+83) (oracleLightHeaderWords x) → Kept μ ready fr →
      OracleLightScratchCertificate (w := w) raw x fr (bias+128) bias bound fuel
        ((128+3*(x.n*x.n) : ℕ) : ℤ) ready

/-- Matrix validity needed by the raw kernel, without any assumptions
about the input arrays' original physical addresses. -/
structure OracleLightMatrixData (x : OracleInst) : Prop where
  lenAB : x.AB.length = x.n*x.n
  lenBC : x.BC.length = x.n*x.n
  lenAC : x.AC.length = x.n*x.n
  absAB : ThreeSumApsp.AbsLe x.AB x.U
  absBC : ThreeSumApsp.AbsLe x.BC x.U
  absAC : ThreeSumApsp.AbsLe x.AC x.U

/-- The raw kernel sees only the header and three packed matrices at
entry. Its proof can quantify over arbitrary values at other addresses. -/
def OracleLightRawInput {w : ℕ} (x : OracleInst) (mem : ℤ → BitVec w) : Prop :=
  (∀ i (hi : i < (oracleLightHeaderWords x).length),
    (mem (83+(i : ℤ))).toInt = (oracleLightHeaderWords x)[i]) ∧
  (∀ i (hi : i < x.AB.length), (mem (128+(i : ℤ))).toInt = x.AB[i]) ∧
  (∀ i (hi : i < x.BC.length),
    (mem (128+(x.n*x.n : ℕ)+(i : ℤ))).toInt = x.BC[i]) ∧
  (∀ i (hi : i < x.AC.length),
    (mem (128+2*(x.n*x.n : ℕ)+(i : ℤ))).toInt = x.AC[i])

/-- The standalone execution obligation for the raw counting kernel. -/
def OracleLightRawExecution (raw : List EndStatement.Instr) (x : OracleInst)
    (w fuel : ℕ) : Prop :=
  ∀ before : ℤ → BitVec w, OracleLightRawInput x before →
      ∃ (after : ℤ → BitVec w) (final : Set ℤ),
        EndStatement.exec (raw ++ [.accept]) (fuel+1) 0 before =
          EndStatement.exec (raw ++ [.accept]) 1 raw.length after ∧
        (∀ n ≤ fuel, Steps raw n (⟨0,before⟩ : Cfg w) ⟨raw.length,after⟩ →
          OracleWordInitializationTrace raw n ⟨0,before⟩ (oracleLightInputCells x) final) ∧
        ∀ i, ∀ hi : i < (cntList x.n x.s x.p x.AB x.BC x.AC).length,
          ((128+3*(x.n*x.n) : ℕ) : ℤ)+(i : ℤ) ∈ final ∧
          (after (((128+3*(x.n*x.n) : ℕ) : ℤ)+(i : ℤ))).toInt =
            (cntList x.n x.s x.p x.AB x.BC x.AC)[i]

/-- Realize the raw input specification from the native header and
matrix loader. The unused arena needs no initialization sweep. -/
theorem oracleLightScratchCertificate_of_rawInput {w : ℕ}
    {raw : List EndStatement.Instr} {x : OracleInst} {fr bias bound fuel : ℕ} {μ : ℕ → ℤ}
    (hw : 0 < w) (hx : x.toTriInst.Pre μ fr) (hBias : fr ≤ bias)
    (hRoom : bias+128+3*(x.n*x.n) ≤ bound)
    (hU : (x.U : ℤ) < (2 : ℤ)^(w-1))
    (hHeadFit : ∀ a ∈ oracleLightHeaderWords x, a < (2 : ℤ)^(w-1))
    (hHead : Seg μ (bias+83) (oracleLightHeaderWords x))
    (hRaw : OracleLightRawExecution raw x w fuel) :
    OracleLightScratchCertificate (w := w) raw x fr (bias+128) bias bound fuel
      ((128+3*(x.n*x.n) : ℕ) : ℤ) μ := by
  intro prep hAB hBC hAC hKept
  have hHead' : Seg prep (bias+83) (oracleLightHeaderWords x) := by
    intro i hi
    have hi' : i < 6 := hi
    exact (hKept _ (by omega)).trans (hHead i hi)
  let before := fun z => BitVec.ofInt w (prep (oracleWordAddress bias z))
  have hHeap : OracleWordTrackedHeap bias fr bound (oracleLightInputCells x) prep before :=
    oracleLightInputCells_tracked hw hx hU hHeadFit hHead' hAB hBC hAC
  have hSeg {a : ℕ} {l : List ℤ} (h : Seg prep (bias+a) l)
      (hIn : ∀ i < l.length, (a : ℤ)+(i : ℤ) ∈ oracleLightInputCells x)
      (hEnd : bias+a+l.length ≤ bound) (i : ℕ) (hi : i < l.length) :
      (before ((a : ℤ)+(i : ℤ))).toInt = l[i] := by
    have ha : oracleWordAddress bias (a : ℤ) = bias+a := by
      unfold oracleWordAddress
      rw [← Int.natCast_add,Int.toNat_natCast]
    have hadd := oracleWordAddress_add (bias := bias) (base := (a : ℤ)) (by omega) i
    rw [ha] at hadd
    have hh := hHeap ((a : ℤ)+(i : ℤ)) (by omega) (by rw [hadd]; omega)
      (by rw [hadd]; omega) (hIn i hi)
    exact hh.symm.trans (hadd ▸ h i hi)
  have hInput : OracleLightRawInput x before := by
    refine ⟨hSeg hHead' (fun i hi => Or.inl (Or.inl (Or.inl ⟨i,hi,rfl⟩))) ?_,
      hSeg (a := 128) hAB (fun i hi => Or.inl (Or.inl (Or.inr ⟨i,hi,rfl⟩))) (by rw [hx.lenAB]; omega),
      ?_,?_⟩
    · change bias+83+6 ≤ bound
      omega
    · have he : ((128+x.n*x.n : ℕ) : ℤ) = 128+(x.n*x.n : ℕ) := by push_cast; ring
      have ha : bias+(128+x.n*x.n) = bias+128+x.n*x.n := by omega
      simpa only [he] using
        hSeg (a := 128+x.n*x.n) (ha ▸ hBC)
          (by rw [he]; exact fun i hi => Or.inl (Or.inr ⟨i,hi,rfl⟩))
          (by rw [hx.lenBC]; omega)
    · have he : ((128+2*(x.n*x.n) : ℕ) : ℤ) = 128+2*(x.n*x.n : ℕ) := by push_cast; ring
      have ha : bias+(128+2*(x.n*x.n)) = bias+128+2*(x.n*x.n) := by omega
      simpa only [he] using
        hSeg (a := 128+2*(x.n*x.n)) (ha ▸ hAC)
          (by rw [he]; exact fun i hi => Or.inr ⟨i,hi,rfl⟩)
          (by rw [hx.lenAC]; omega)
  obtain ⟨after,final,hr,hi,hv⟩ := hRaw before hInput
  exact ⟨before,after,oracleLightInputCells x,final,hHeap,hr,hi,hv⟩

/-- The arena position and the state of scratch memory disappear
from the raw execution obligation at the standard entry. -/
theorem oracleLightKernelAt_of_rawExecution {raw : List EndStatement.Instr}
    {power fuel fr : ℕ} {lim : Limits} {x : OracleInst} {μ : ℕ → ℤ}
    (hp : 1 ≤ power) (hx : foldedScratchOracleTask.Pre x μ fr)
    (hRes : let c := Nat.clog 2 (oracleLightWidthGuard power x.n x.U x.s x.p)
      Emod.Pre lim (2^(c+1)) ((2^(c+1))^2) (fr+2^c+2^c))
    (hFit : 128+3*(x.n*x.n)+x.len ≤ 2^Nat.clog 2 (oracleLightWidthGuard power x.n x.U x.s x.p))
    (hLiteral : let half := 2^Nat.clog 2 (oracleLightWidthGuard power x.n x.U x.s x.p)
      ∀ instr ∈ raw, ∀ a ∈ oracleWordLiteralAddresses instr, -(half : ℤ) ≤ a ∧ a < (half : ℤ))
    (hRun : OracleLightRawExecution raw x
      (Nat.clog 2 (oracleLightWidthGuard power x.n x.U x.s x.p)+1) fuel) :
    OracleLightKernelAt raw power fuel x fr μ lim := by
  let c := Nat.clog 2 (oracleLightWidthGuard power x.n x.U x.s x.p)
  let half : ℕ := 2^c
  have hHalf : (2 : ℤ)^(c+1-1) = (half : ℤ) := by simp [half]
  have hGuard : x.n+x.U+x.s+x.p+128 ≤ half := by
    let base := x.n+x.U+x.s+x.p+128
    calc
      base = base^1 := (pow_one _).symm
      _ ≤ base^power := Nat.pow_le_pow_right (by dsimp [base]; omega) hp
      _ ≤ half := Nat.le_pow_clog (by decide : 1 < 2) (base^power)
  have hFit' : 128+3*(x.n*x.n)+x.len ≤ half := hFit
  refine ⟨hRes,hFit,hLiteral,?_⟩
  intro ready hHead hKept
  have hHead' : Seg ready (fr+half+83) (oracleLightHeaderWords x) := hHead
  have hRoom : fr+half+128+3*(x.n*x.n) ≤ fr+half+half := by omega
  refine oracleLightScratchCertificate_of_rawInput (w := c+1) (bias := fr+half) (bound := fr+half+half) (by omega)
    (hx.1.keep hKept) (by omega) hRoom ?_ ?_ hHead' hRun
  · rw [hHalf]
    exact Int.ofNat_lt.mpr (by omega)
  · intro a ha
    rw [hHalf]
    simp only [oracleLightHeaderWords,List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl|rfl|rfl|rfl|rfl <;> exact Int.ofNat_lt.mpr (by omega)

def oracleLightKernelEntryTime (rawLength power fuel : ℕ) (x : OracleInst) : ℕ :=
  let w := Nat.clog 2 (oracleLightWidthGuard power x.n x.U x.s x.p)+1
  oracleLightOracleEntryTime power x.n x.U x.s x.p
    (oracleLightScratchBridgeTime w rawLength fuel (x.n*x.n) x.len)

/-- A certificate for the raw kernel now gives an execution at the
standard scratch-oracle entry point, including all runtime geometry,
parameter writes, input copies, and output extraction. -/
theorem oracleLightOracleEntry_from_raw {lim : Limits} {P : Program}
    {raw : List EndStatement.Instr} {entry pPower pCeil pDiv pHeader pBridge pLoad pRun
      pCopy pDispatch power fuel d fr : ℕ} {μ : ℕ → ℤ}
    (x : OracleInst) (p : OracleWordProcedures) (hLink : p.Linked P)
    (he : P[entry]? = some (oracleLightOracleEntryBody pPower pCeil pDiv pHeader pBridge power raw.length))
    (hp : P[pPower]? = some fullFoldPowerBody) (hc : P[pCeil]? = some dyadicCeilBody)
    (hDiv : P[pDiv]? = some divBody) (hHeader : P[pHeader]? = some oracleLightHeaderBody)
    (hBridge : P[pBridge]? = some (oracleLightScratchBridgeBody pLoad pRun pCopy))
    (hLoad : P[pLoad]? = some (oracleLightLoadMatricesBody pCopy))
    (hRun : P[pRun]? = some (oracleLightWordUntilBody pDispatch))
    (hDispatch : P[pDispatch]? = some (oracleLightWordDispatchBody p raw))
    (hCopy : P[pCopy]? = some copyBody)
    (hd : d+5 < lim.depth) (hx : foldedScratchOracleTask.Pre x μ fr)
    (hPower : (power : ℤ) ≤ lim.word) (hCode : (raw.length : ℤ) ≤ lim.word)
    (hSource : ((x.n+x.U+x.s+x.p+128 : ℕ) : ℤ) ≤ lim.word)
    (hDivWord : ((x.n+x.s-1+x.s+1 : ℕ) : ℤ) ≤ lim.word)
    (hJump : ∀ i target, EndStatement.Instr.bltz i target ∈ raw → target ≤ raw.length)
    (hNoAccept : EndStatement.Instr.accept ∉ raw)
    (hKernel : OracleLightKernelAt raw power fuel x fr μ lim) :
    Meets lim P entry d (foldedScratchOracleTask.args x ++ [(fr : ℤ)]) μ
      (oracleLightKernelEntryTime raw.length power fuel x) (foldedScratchOracleTask.Post x μ fr) := by
  let guard := oracleLightWidthGuard power x.n x.U x.s x.p
  let w := Nat.clog 2 guard+1
  let half : ℕ := 2^Nat.clog 2 guard
  let modulus : ℕ := 2^w
  let bias := fr+half
  let bound := bias+half
  let N := x.n*x.n
  let outBase : ℕ := 128+3*N
  have hHalf : (2 : ℕ)^(w-1) = half := by simp [w,half]
  have hMod : modulus = 2*half := by
    change (2 : ℕ)^(Nat.clog 2 guard+1) = 2*half
    rw [pow_succ']
  obtain ⟨hPre,hFit,hLiteral,hCert⟩ := hKernel
  change Emod.Pre lim modulus (modulus^2) bound at hPre
  change outBase+x.len ≤ half at hFit
  have hFree := hPre.free
  have hWords := hPre.space
  have hModWord := hPre.word
  have hBound : (bound : ℤ) ≤ lim.word := (Int.ofNat_le.mpr (by omega : bound ≤ lim.space)).trans hWords
  have hBias : (bias : ℤ) ≤ lim.word := (Int.ofNat_le.mpr (Nat.le_add_right bias half)).trans hBound
  have hHalf2 : 2 ≤ half := by dsimp only [outBase] at hFit; omega
  have hw : 1 < w := by
    by_contra! hn
    have he : w-1 = 0 := by omega
    rw [he,pow_zero] at hHalf
    omega
  have hOut : oracleWordAddress bias (outBase : ℤ) = bias+outBase := by
    unfold oracleWordAddress
    rw [← Int.natCast_add,Int.toNat_natCast]
  have hInputSpace : bias+128+3*N ≤ lim.space := by dsimp only [outBase,bound] at *; omega
  have hArgs : ((2*half : ℕ) : ℤ) ≤ lim.word ∧ ((fr+2*half : ℕ) : ℤ) ≤ lim.word ∧
      ((bias+outBase : ℕ) : ℤ) ≤ lim.word ∧ (x.len : ℤ) ≤ lim.word := by
    refine ⟨?_,?_,?_,?_⟩
    · rw [← hMod]; omega
    · dsimp only [bias,bound] at hBound
      push_cast at hBound ⊢
      omega
    · exact (Int.ofNat_le.mpr (by dsimp only [bound]; omega)).trans hBound
    · exact (Int.ofNat_le.mpr (by dsimp only [bound,bias]; omega)).trans hBound
  have hOutAssoc : bias+outBase = bias+128+3*N := by dsimp [outBase]; omega
  have hHeaderSpace : bias+89 ≤ lim.space := by
    dsimp only [outBase] at hFit
    omega
  refine oracleLightOracleEntry_meets x he hp hc hDiv hHeader hWords (by omega) hx hPower
    hCode hSource hDivWord (by rw [hOutAssoc] at hArgs; exact hArgs) ?_
  refine ⟨hHeaderSpace,?_⟩
  intro ready hSeg hKept
  have hStatic : ∀ instr ∈ raw, ∀ a ∈ oracleWordLiteralAddresses instr,
      OracleWordAddressValid bias fr bound a := by
    intro instr hi a ha
    have ⟨hLo,hHi⟩ := hLiteral instr hi a ha
    change -(half : ℤ) ≤ a at hLo
    change a < (half : ℤ) at hHi
    have hz : -(bias : ℤ) ≤ a := by dsimp only [bias]; push_cast; omega
    refine ⟨hz,Int.ofNat_lt.mp ?_,Int.ofNat_le.mp ?_⟩ <;>
      rw [oracleWordAddress_cast hz] <;> dsimp only [bound,bias] <;> push_cast <;> omega
  have h := oracleLightScratchBridge_meets (w := w) (V := modulus^2) (fuel := fuel)
    (outBase := (outBase : ℤ)) (μ := ready) x p hLink hBridge hLoad hRun hDispatch hCopy
    (by omega) hw hPre hBias hCode (fun i t ht => (Int.ofNat_le.mpr (hJump i t ht)).trans hCode)
    (by rw [hHalf]) (by rw [hHalf]) (by rfl) hStatic hNoAccept (hx.1.keep hKept)
    (by dsimp only [bias]; omega) hInputSpace (by omega) (by rw [hOut]; dsimp only [bound]; omega)
    (by rw [hOut]; dsimp only [bias]; omega) (hCert ready hSeg hKept)
  rw [hOut,hOutAssoc] at h
  have hModZ : ((2^w : ℕ) : ℤ) = ((2*half : ℕ) : ℤ) := congrArg (fun k : ℕ => (k : ℤ)) hMod
  rw [hHalf,hModZ] at h
  exact h.mono le_rfl (fun _ _ h => ⟨h.1,h.2.1,hKept.trans h.2.2⟩)

/-- Resources for the embedding, including the remainder routine's table
after the signed virtual arena. -/
def oracleLightKernelNeed (rawLength power : ℕ) (pars : List ℕ) : Need :=
  let n := pars[0]?.getD 0
  let U := pars[1]?.getD 0
  let s := pars[2]?.getD 0
  let p := pars[3]?.getD 0
  let modulus := 2^(Nat.clog 2 (oracleLightWidthGuard power n U s p)+1)
  { word := rawLength + power + n+U+2*s+p+128 + (4*modulus^2+4*modulus+16)
    cells := modulus+Nat.log 2 (modulus^2+1)+2
    depth := 6 }

theorem oracleLightKernelNeed_emod (rawLength power : ℕ) (x : OracleInst)
    {lim : Limits} {fr d : ℕ}
    (h : (oracleLightKernelNeed rawLength power (oracleTask.pars x)).Ok lim fr d) :
    let half := 2^Nat.clog 2 (oracleLightWidthGuard power x.n x.U x.s x.p)
    let modulus := 2^(Nat.clog 2 (oracleLightWidthGuard power x.n x.U x.s x.p)+1)
    Emod.Pre lim modulus (modulus^2) (fr+half+half) := by
  dsimp only
  let half := 2^Nat.clog 2 (oracleLightWidthGuard power x.n x.U x.s x.p)
  let modulus : ℕ := 2^(Nat.clog 2 (oracleLightWidthGuard power x.n x.U x.s x.p)+1)
  have hMod : modulus = 2*half := by simp only [modulus, half, pow_succ']
  have hw := h.word
  have hc := h.cells
  change ((rawLength + power + x.n+x.U+2*x.s+x.p+128 + (4*modulus^2+4*modulus+16) : ℕ) : ℤ) ≤ _ at hw
  change fr + (modulus+Nat.log 2 (modulus^2+1)+2) ≤ _ at hc
  change Emod.Pre lim modulus (modulus^2) (fr+half+half)
  constructor
  · dsimp only [modulus]
    exact Nat.one_le_pow _ _ (by decide)
  · exact h.space
  · have hLe : 4*modulus^2+4*modulus+16 ≤
        rawLength + power + x.n+x.U+2*x.s+x.p+128 + (4*modulus^2+4*modulus+16) :=
      Nat.le_add_left _ _
    exact (by exact_mod_cast hLe : (4 * (modulus^2 : ℕ) + 4 * (modulus : ℕ) + 16 : ℤ) ≤ _).trans hw
  · omega

/-- A fixed linked kernel with a uniform certified raw run implements
the scratch evaluator required by the upstream block-major wrapper. -/
theorem oracleLightOracleEntry_solves_when {P : Program} {raw : List EndStatement.Instr}
    {entry pPower pCeil pDiv pHeader pBridge pLoad pRun pCopy pDispatch power : ℕ}
    {guard : OracleInst → Prop} (p : OracleWordProcedures) (hLink : p.Linked P)
    (he : P[entry]? = some (oracleLightOracleEntryBody pPower pCeil pDiv pHeader pBridge power raw.length))
    (hp : P[pPower]? = some fullFoldPowerBody) (hc : P[pCeil]? = some dyadicCeilBody)
    (hDiv : P[pDiv]? = some divBody) (hHeader : P[pHeader]? = some oracleLightHeaderBody)
    (hBridge : P[pBridge]? = some (oracleLightScratchBridgeBody pLoad pRun pCopy))
    (hLoad : P[pLoad]? = some (oracleLightLoadMatricesBody pCopy))
    (hRun : P[pRun]? = some (oracleLightWordUntilBody pDispatch))
    (hDispatch : P[pDispatch]? = some (oracleLightWordDispatchBody p raw))
    (hCopy : P[pCopy]? = some copyBody)
    (hJump : ∀ i target, EndStatement.Instr.bltz i target ∈ raw → target ≤ raw.length)
    (hNoAccept : EndStatement.Instr.accept ∉ raw)
    (fuel T : List ℕ → ℕ)
    (hTime : ∀ x, oracleLightKernelEntryTime raw.length power (fuel (oracleTask.pars x)) x ≤
      T (oracleTask.pars x))
    (hKernel : ∀ (x : OracleInst) (μ : ℕ → ℤ) (fr : ℕ) (lim : Limits),
      foldedScratchOracleTask.Pre x μ fr → guard x →
      Emod.Pre lim (2^(Nat.clog 2 (oracleLightWidthGuard power x.n x.U x.s x.p)+1))
        ((2^(Nat.clog 2 (oracleLightWidthGuard power x.n x.U x.s x.p)+1))^2)
        (fr+2^Nat.clog 2 (oracleLightWidthGuard power x.n x.U x.s x.p)+
          2^Nat.clog 2 (oracleLightWidthGuard power x.n x.U x.s x.p)) →
      OracleLightKernelAt raw power (fuel (oracleTask.pars x)) x fr μ lim) :
    SolvesN (foldedScratchOracleTaskWhen guard) P entry T (oracleLightKernelNeed raw.length power) := by
  refine ⟨_, he, ?_⟩
  intro R lim d x μ fr ⟨hx,hGuard⟩ hNeed
  have hLink' : p.Linked (P ++ R) := by
    obtain ⟨a,b,c,e,f,g,h,i⟩ := hLink
    exact ⟨getElem?_append_of_eq_some a R, fun op => getElem?_append_of_eq_some (b op) R,
      getElem?_append_of_eq_some c R, getElem?_append_of_eq_some e R,
      getElem?_append_of_eq_some f R, getElem?_append_of_eq_some g R,
      getElem?_append_of_eq_some h R, getElem?_append_of_eq_some i R⟩
  let core := raw.length + power + x.n+x.U+2*x.s+x.p+128
  have hCore : (core : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr (Nat.le_add_right core _)).trans hNeed.word
  have hDivWord : ((x.n+x.s-1+x.s+1 : ℕ) : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr (by dsimp only [core]; omega)).trans hCore
  have hPower : (power : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr (by dsimp only [core]; omega)).trans hCore
  have hCode : (raw.length : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr (by dsimp only [core]; omega)).trans hCore
  have hSource : ((x.n+x.U+x.s+x.p+128 : ℕ) : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr (by dsimp only [core]; omega)).trans hCore
  have hd : d+6 ≤ lim.depth := hNeed.depth
  have hEntry := oracleLightOracleEntry_from_raw x p hLink'
    (getElem?_append_of_eq_some he R) (getElem?_append_of_eq_some hp R)
    (getElem?_append_of_eq_some hc R) (getElem?_append_of_eq_some hDiv R)
    (getElem?_append_of_eq_some hHeader R) (getElem?_append_of_eq_some hBridge R)
    (getElem?_append_of_eq_some hLoad R) (getElem?_append_of_eq_some hRun R)
    (getElem?_append_of_eq_some hDispatch R) (getElem?_append_of_eq_some hCopy R)
    (d := d) (by omega) hx hPower hCode hSource hDivWord hJump hNoAccept
    (hKernel x μ fr lim hx hGuard (oracleLightKernelNeed_emod raw.length power x hNeed))
  obtain ⟨body, hBody, hEnds⟩ := hEntry.mono (hTime x) (fun _ _ h => h)
  have hEq := hBody.symm.trans (getElem?_append_of_eq_some he R)
  simp only [Option.some.injEq] at hEq
  subst body
  exact hEnds
theorem oracleLightOracleEntry_solves {P : Program} {raw : List EndStatement.Instr}
    {entry pPower pCeil pDiv pHeader pBridge pLoad pRun pCopy pDispatch power : ℕ}
    (p : OracleWordProcedures) (hLink : p.Linked P)
    (he : P[entry]? = some (oracleLightOracleEntryBody pPower pCeil pDiv pHeader pBridge power raw.length))
    (hp : P[pPower]? = some fullFoldPowerBody) (hc : P[pCeil]? = some dyadicCeilBody)
    (hDiv : P[pDiv]? = some divBody) (hHeader : P[pHeader]? = some oracleLightHeaderBody)
    (hBridge : P[pBridge]? = some (oracleLightScratchBridgeBody pLoad pRun pCopy))
    (hLoad : P[pLoad]? = some (oracleLightLoadMatricesBody pCopy))
    (hRun : P[pRun]? = some (oracleLightWordUntilBody pDispatch))
    (hDispatch : P[pDispatch]? = some (oracleLightWordDispatchBody p raw))
    (hCopy : P[pCopy]? = some copyBody)
    (hJump : ∀ i target, EndStatement.Instr.bltz i target ∈ raw → target ≤ raw.length)
    (hNoAccept : EndStatement.Instr.accept ∉ raw)
    (fuel T : List ℕ → ℕ)
    (hTime : ∀ x, oracleLightKernelEntryTime raw.length power (fuel (oracleTask.pars x)) x ≤
      T (oracleTask.pars x))
    (hKernel : ∀ (x : OracleInst) (μ : ℕ → ℤ) (fr : ℕ) (lim : Limits),
      foldedScratchOracleTask.Pre x μ fr →
      Emod.Pre lim (2^(Nat.clog 2 (oracleLightWidthGuard power x.n x.U x.s x.p)+1))
        ((2^(Nat.clog 2 (oracleLightWidthGuard power x.n x.U x.s x.p)+1))^2)
        (fr+2^Nat.clog 2 (oracleLightWidthGuard power x.n x.U x.s x.p)+
          2^Nat.clog 2 (oracleLightWidthGuard power x.n x.U x.s x.p)) →
      OracleLightKernelAt raw power (fuel (oracleTask.pars x)) x fr μ lim) :
    SolvesN foldedScratchOracleTask P entry T (oracleLightKernelNeed raw.length power) := by
  obtain ⟨body,hb,hr⟩ := oracleLightOracleEntry_solves_when (guard := fun _ => True)
    p hLink he hp hc hDiv hHeader hBridge hLoad hRun hDispatch hCopy hJump hNoAccept fuel T hTime
    (fun x μ fr lim hx _ => hKernel x μ fr lim hx)
  exact ⟨body,hb,fun R lim d x μ fr hx hNeed => hr R lim d x μ fr ⟨hx,trivial⟩ hNeed⟩


theorem oracleParam_le_prod (pars : List ℕ) (i : ℕ) :
    pars[i]?.getD 0+1 ≤ (pars.map (· + 1)).prod := by
  induction pars generalizing i with
  | nil => simp
  | cons p ps ih =>
    rw [List.map_cons,List.prod_cons]
    cases i with
    | zero =>
      simpa using Nat.le_mul_of_pos_right (p+1)
        (List.prod_pos (by simp))
    | succ i =>
      simpa using (ih i).trans (Nat.le_mul_of_pos_left _ (by omega : 0 < p+1))

private theorem oracleDyadicWidth_le (g : ℕ) (hg : 1 ≤ g) :
    (2 : ℕ)^(Nat.clog 2 g+1) ≤ 4*g := by
  by_cases h : g = 1
  · simp [h]
  · have hh := Nat.pow_pred_clog_lt_self (b := 2) (by decide) (show 1 < g by omega)
    change 2^(Nat.clog 2 g-1) < g at hh
    have hp : Nat.clog 2 g-1+1 = Nat.clog 2 g :=
      Nat.sub_add_cancel (Nat.clog_pos (by decide) (by omega))
    have he : Nat.clog 2 g+1 = (Nat.clog 2 g-1)+2 := by omega
    rw [he,pow_add]
    omega

theorem oracleLightKernelNeed_poly (rawLength power : ℕ) :
    PolyNeedN (oracleLightKernelNeed rawLength power) := by
  let A := 4 * 133^power
  let C := rawLength+power+150+8*A^2+6*A
  let k := 2*power+1
  refine ⟨C,k,fun ps => ?_⟩
  let q := (ps.map (· + 1)).prod
  let n := ps[0]?.getD 0
  let U := ps[1]?.getD 0
  let s := ps[2]?.getD 0
  let p := ps[3]?.getD 0
  let g := oracleLightWidthGuard power n U s p
  let m : ℕ := 2^(Nat.clog 2 g+1)
  have hn : n+1 ≤ q := oracleParam_le_prod ps 0
  have hU : U+1 ≤ q := oracleParam_le_prod ps 1
  have hs : s+1 ≤ q := oracleParam_le_prod ps 2
  have hp : p+1 ≤ q := oracleParam_le_prod ps 3
  have hq : 1 ≤ q := by omega
  have hg : 1 ≤ g := Nat.one_le_pow _ _ (by omega)
  have hm : m ≤ A*q^power := by
    apply (oracleDyadicWidth_le g hg).trans
    have h : n+U+s+p+128 ≤ 133*q := by omega
    dsimp only [g,oracleLightWidthGuard,A]
    rw [mul_assoc, ← mul_pow]
    exact Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left h _)
  have hk : 1 ≤ q^k := Nat.one_le_pow _ _ (by omega)
  have hqk : q ≤ q^k := by
    simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0 < q) (by dsimp [k]; omega : 1 ≤ k)
  have hpk : q^power ≤ q^k := Nat.pow_le_pow_right (by omega) (by dsimp [k]; omega)
  have hmk := hm.trans (Nat.mul_le_mul_left A hpk)
  have hsq : m^2 ≤ A^2*q^k := by
    calc
      m^2 ≤ (A*q^power)^2 := Nat.pow_le_pow_left hm _
      _ = A^2*q^(2*power) := by rw [mul_pow,← pow_mul,Nat.mul_comm power]
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by dsimp [k]; omega))
  have hLog := Nat.log_le_self 2 (m^2+1)
  have hBound : C*q^k ≤ polyBound C k ps :=
    Nat.mul_le_mul_right _ (Nat.le_of_lt (Nat.lt_two_pow_self (n := C)))
  refine ⟨le_trans ?_ hBound,le_trans ?_ hBound,le_trans ?_ hBound⟩
  · change rawLength+power+n+U+2*s+p+128+(4*m^2+4*m+16) ≤ C*q^k
    simp only [C, Nat.add_mul, Nat.mul_assoc]
    nlinarith
  · change m+Nat.log 2 (m^2+1)+2 ≤ C*q^k
    simp only [C, Nat.add_mul, Nat.mul_assoc]
    nlinarith
  · change 6 ≤ C*q^k
    exact (by dsimp [C]; omega : 6 ≤ C).trans (Nat.le_mul_of_pos_right _ (by omega))

/-- Native oracle time as a function of the same four parameters
used by the host's prime schedule. -/
def oracleLightKernelTime (rawLength power : ℕ) (fuel : List ℕ → ℕ)
    (pars : List ℕ) : ℕ :=
  let n := pars[0]?.getD 0
  let U := pars[1]?.getD 0
  let s := pars[2]?.getD 0
  let p := pars[3]?.getD 0
  let w := Nat.clog 2 (oracleLightWidthGuard power n U s p)+1
  let len := (n+s-1)/s*(n*n)
  oracleLightOracleEntryTime power n U s p
    (oracleLightScratchBridgeTime w rawLength (fuel pars) (n*n) len)

theorem oracleLightKernelTime_eq (rawLength power : ℕ) (fuel : List ℕ → ℕ) (x : OracleInst) :
    oracleLightKernelTime rawLength power fuel (oracleTask.pars x) =
      oracleLightKernelEntryTime rawLength power (fuel (oracleTask.pars x)) x := rfl

theorem oracleLightKernel_wrappedTime (rawLength power : ℕ) (fuel : List ℕ → ℕ) (x : OracleInst) :
    let c := Nat.clog 2 (oracleLightWidthGuard power x.n x.U x.s x.p)
    foldedOracleTime (oracleLightKernelTime rawLength power fuel) (oracleTask.pars x) =
      fuel (oracleTask.pars x)*(43*(c+2)+143+4*rawLength) + 48*(x.n*x.n) +
        32*x.len + tDiv (x.n+x.s-1) x.s + 20*power + 12*c + 362 := by
  simp only [foldedOracleTime_eq,oracleLightKernelTime_eq,oracleLightKernelEntryTime,
    oracleLightOracleEntryTime,oracleLightScratchBridgeTime,oracleLightLoadMatricesTime,
    oracleLightWordUntilTime,dyadicCeilTime,copyTime]
  ring

end APSPResearch

end

/-! ### merged from `FullFoldHostEntry` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

/-- Start from the leaderboard all-edges ABI. Write the three schedule
parameters at the first free words, then pass them to the host launcher. -/
def fullFoldHostEntryBody (pParams pLaunch threshold inflation : ℕ) : Stmt :=
  .call pParams [v 0,k 4460277595135337,k 100000000000000000,v 6 +' k 3,
    k threshold,k 3 *' v 1,k 1000000000000,k inflation,v 6] 7 ;;
  .call pLaunch [v 0,v 1,v 2,v 3,v 4,v 5,v 6,M (v 6),M (v 6 +' k 1),M (v 6 +' k 2)] 0

theorem fullFoldHostEntry_meets {lim : Limits} {P : Program}
    {d entry pParams pLaunch fr threshold inflation paramsTime launchTime : ℕ} {μ : ℕ → ℤ}
    (x : Light.Sec3.AEInst)
    (he : P[entry]? = some (fullFoldHostEntryBody pParams pLaunch threshold inflation))
    (hx : x.Pre μ fr) (hdepth : d < lim.depth)
    (hWord : (lim.space : ℤ) ≤ lim.word) (hSpace : fr+3 ≤ lim.space)
    (hConst : (100000000000000000 : ℤ) ≤ lim.word)
    (hArgs : ∀ i ∈ [x.n,3*x.U,threshold,inflation], (i : ℤ) ≤ lim.word)
    (hValues : let s := fullFoldWitnessBlock x.n
      let guard := scheduleCutoffGuard threshold inflation (3*x.U) s fullFoldWitnessPrimeRounds
      (s : ℤ) ≤ lim.word ∧ (guard : ℤ) ≤ lim.word ∧ (2 : ℤ)^Nat.clog 2 guard ≤ lim.word)
    (hParams :
      let s := fullFoldWitnessBlock x.n
      let guard := scheduleCutoffGuard threshold inflation (3*x.U) s fullFoldWitnessPrimeRounds
      let floor : ℕ := 2^Nat.clog 2 guard
      Meets lim P pParams (d+1)
        [x.n,4460277595135337,100000000000000000,((fr+3 : ℕ) : ℤ),
          threshold,((3*x.U : ℕ) : ℤ),fullFoldWitnessPrimeRounds,inflation,fr] μ
        paramsTime fun _ mem =>
          Seg mem fr [s,guard,floor] ∧ Kept μ mem fr)
    (hLaunch : ∀ mem, x.Pre mem fr →
      let s := fullFoldWitnessBlock x.n
      let guard := scheduleCutoffGuard threshold inflation (3*x.U) s fullFoldWitnessPrimeRounds
      let floor : ℕ := 2^Nat.clog 2 guard
      Meets lim P pLaunch (d+1) [x.n,x.U,x.ab,x.bc,x.ac,x.out,fr,s,guard,floor] mem launchTime
        (Light.Sec3.aeTask.Post x mem fr)) :
    Meets lim P entry d (Light.Sec3.aeTask.args x ++ [(fr : ℤ)]) μ
      (paramsTime+launchTime+70) (Light.Sec3.aeTask.Post x μ fr) := by
  let s := fullFoldWitnessBlock x.n
  let guard := scheduleCutoffGuard threshold inflation (3*x.U) s fullFoldWitnessPrimeRounds
  let floor : ℕ := 2^Nat.clog 2 guard
  obtain ⟨hs,hg,hf⟩ := hValues
  have hn := hArgs x.n (by simp)
  have hU := hArgs (3*x.U) (by simp)
  have hT := hArgs threshold (by simp)
  have hI := hArgs inflation (by simp)
  have hab := hx.belowAB
  have hbc := hx.belowBC
  have hac := hx.belowAC
  have hout := hx.belowOut
  apply Meets.of_body he
  change Ends lim P d (fullFoldHostEntryBody pParams pLaunch threshold inflation)
    ⟨frame [x.n,x.U,x.ab,x.bc,x.ac,x.out,fr],μ⟩ _ _
  unfold fullFoldHostEntryBody
  light_call hParams using fullFoldWitnessPrimeRounds,Nat.cast_add,Nat.cast_mul with unused mem hh
  obtain ⟨hSeg,hKeep⟩ := hh
  have hx' : x.Pre mem fr := { hx with toPre := hx.toPre.keep hKeep }
  have hFloor : (floor : ℤ) ≤ lim.word := by simpa only [floor,Nat.cast_pow,Nat.cast_ofNat] using hf
  have h0 : mem fr = (s : ℤ) := by simpa using hSeg 0 (by change 0 < 3; decide)
  have hRaw0 := hSeg 0 (by change 0 < 3; decide)
  have h1 := hSeg 1 (by change 1 < 3; decide)
  have h2 := hSeg 2 (by change 2 < 3; decide)
  simp only [List.getElem_cons_zero,List.getElem_cons_succ, Nat.add_zero] at hRaw0 h1 h2
  have hAddr : ((fr : ℤ)+2).toNat = fr+2 := by omega
  exact Ends.callTo (hLaunch mem hx') (fun _ _ ⟨hAnswer,hFrame⟩ =>
    ⟨hAnswer,fun i hi => (hFrame i hi).trans (hKeep i hi.1)⟩)
    (by light_side [h0,hRaw0,h1,h2,hAddr,s,guard,floor,Nat.cast_pow]) hdepth (by light_time)

/-- Instantiate the entry point with the actual native parameter computation. -/
theorem fullFoldHostEntry_nativeParams_meets {lim : Limits} {P : Program}
    {d entry pParams pLaunch pWidth pGuard pCeil pPower pBits pTable pRoot pCapped fr threshold inflation launchTime : ℕ} {μ : ℕ → ℤ}
    (x : Light.Sec3.AEInst)
    (he : P[entry]? = some (fullFoldHostEntryBody pParams pLaunch threshold inflation))
    (hParams : P[pParams]? = some (fullFoldSieveParametersBody pWidth pGuard pCeil))
    (hWidth : P[pWidth]? = some (fullFoldBlockWidthBody pPower pBits pTable pRoot))
    (hGuard : P[pGuard]? = some (scheduleCutoffGuardBody pBits pTable pRoot))
    (hCeil : P[pCeil]? = some dyadicCeilBody)
    (hp : P[pPower]? = some fullFoldPowerBody) (hb : P[pBits]? = some blockBitsBody)
    (ht : P[pTable]? = some powTableBody) (hr : P[pRoot]? = some (cutoffRootBody pCapped))
    (hc : P[pCapped]? = some cappedPowerBody)
    (hx : x.Pre μ fr) (hdepth : d+3 < lim.depth)
    (hWord : (lim.space : ℤ) ≤ lim.word) (hSpace : fr+3 ≤ lim.space)
    (hConst : (100000000000000000 : ℤ) ≤ lim.word)
    (hArgs : ∀ i ∈ [x.n,3*x.U,threshold,inflation], (i : ℤ) ≤ lim.word)
    (hValues : let s := fullFoldWitnessBlock x.n
      let guard := scheduleCutoffGuard threshold inflation (3*x.U) s fullFoldWitnessPrimeRounds
      (s : ℤ) ≤ lim.word ∧ (guard : ℤ) ≤ lim.word ∧ (2 : ℤ)^Nat.clog 2 guard ≤ lim.word)
    (hBounds : let target := x.n^4460277595135337
      let s := fullFoldWitnessBlock x.n
      fr+3+Nat.size target ≤ lim.space ∧
      ((target : ℕ) : ℤ)*(2*2^Nat.size target) ≤ lim.word ∧
      (2 : ℤ)^Nat.size (3*x.U) ≤ lim.word ∧ (Nat.size (3*x.U) : ℤ) ≤ lim.word ∧
      fr+3+Nat.size (4*s) ≤ lim.space ∧
      ((4*s : ℕ) : ℤ)*(2*2^Nat.size (4*s)) ≤ lim.word ∧
      ((4*scheduleGapBits inflation (3*x.U)*rationalPowerBlockSize (4*s) 1
        fullFoldWitnessPrimeRounds : ℕ) : ℤ) ≤ lim.word)
    (hLaunch : ∀ mem, x.Pre mem fr →
      let s := fullFoldWitnessBlock x.n
      let guard := scheduleCutoffGuard threshold inflation (3*x.U) s fullFoldWitnessPrimeRounds
      let floor : ℕ := 2^Nat.clog 2 guard
      Meets lim P pLaunch (d+1) [x.n,x.U,x.ab,x.bc,x.ac,x.out,fr,s,guard,floor] mem launchTime
        (Light.Sec3.aeTask.Post x mem fr)) :
    let s := fullFoldWitnessBlock x.n
    let guard := scheduleCutoffGuard threshold inflation (3*x.U) s fullFoldWitnessPrimeRounds
    let paramsTime := fullFoldBlockWidthTime x.n 4460277595135337 100000000000000000+
      scheduleCutoffGuardTime (3*x.U) s fullFoldWitnessPrimeRounds+dyadicCeilTime guard+100
    Meets lim P entry d (Light.Sec3.aeTask.args x ++ [(fr : ℤ)]) μ
      (paramsTime+launchTime+70) (Light.Sec3.aeTask.Post x μ fr) := by
  dsimp only
  obtain ⟨hTargetSpace,hTarget,hGap,hGapBits,hBlockSpace,hBlock,hProduct⟩ := hBounds
  have hArgs' : ∀ i ∈ [x.n,4460277595135337,100000000000000000,fr+3,threshold,
      3*x.U,fullFoldWitnessPrimeRounds,inflation], (i : ℤ) ≤ lim.word := by
    have hN := hArgs x.n (by simp)
    have hU := hArgs (3*x.U) (by simp)
    have hT := hArgs threshold (by simp)
    have hI := hArgs inflation (by simp)
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    intro i h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [fullFoldWitnessPrimeRounds,Nat.cast_ofNat,Nat.cast_add] at * <;> omega
  have hSetup := fullFoldSieveParameters_native_meets (d := d+1) (μ := μ)
    hParams hCeil hWidth hGuard hp hb ht hr hc (by omega) hx.n_pos
    (by decide : 0 < 100000000000000000) (by decide : 0 < fullFoldWitnessPrimeRounds)
    hTargetSpace hTarget (by omega) hGap hGapBits
    ⟨hBlockSpace,hBlock,hProduct⟩ hArgs' hSpace hWord (by omega) hValues.2.2
  refine fullFoldHostEntry_meets x he hx (by omega) hWord hSpace hConst hArgs hValues
    (hSetup.mono le_rfl ?_) hLaunch
  rintro _ mem ⟨_,hSeg,hFrame⟩
  exact ⟨hSeg,fun i hi => hFrame i (Or.inl (by omega)) (Or.inl hi)⟩

end APSPResearch

end

/-! ### merged from `FullFoldHostLaunch` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light ThreeSumApsp

/-- Compute the block count and cutoff with a shared binary table, then
reclaim the table and remainder scratch for the host arena. -/
def fullFoldHostLaunchBody (pDiv pCutoff pArena : ℕ) : Stmt :=
  .call pDiv [v 0 +' (v 7 -' k 1),v 7,v 10,v 11,v 12,v 6] 13 ;;
  .call pCutoff [k 3 *' v 1,v 9,v 10,v 11,v 12,v 6] 14 ;;
  .store (v 6) (v 14) ;;
  .call pArena [v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 13,v 8,v 9,v 9,k 999999999999] 0

theorem fullFoldHostLaunch_meets {lim : Limits} {P : Program}
    {d entry pDiv pCutoff pArena fr s guard floor free powers bits divTime cutTime arenaTime : ℕ}
    {μ : ℕ → ℤ} (x : Light.Sec3.AEInst)
    (he : P[entry]? = some (fullFoldHostLaunchBody pDiv pCutoff pArena))
    (hx : x.Pre μ fr) (hs : 1 ≤ s) (hdepth : d < lim.depth)
    (hArgs : ∀ i ∈ [x.n+(s-1),3*x.U,s,guard,floor,fullFoldWitnessGreedyRounds,bits],
      (i : ℤ) ≤ lim.word)
    (hOne : 3 ≤ lim.word) (hw : (lim.space : ℤ) ≤ lim.word)
    (hFree : free ≤ lim.space) (hPowers : fr < powers) (hFit : powers+bits ≤ free)
    (hSeg : Seg μ powers (powList 2 bits))
    (hDiv : Meets lim P pDiv (d+1) [((x.n+(s-1) : ℕ) : ℤ),s,free,powers,bits,fr] μ divTime
      (fun ret out => ret = (((x.n+(s-1))/s : ℕ) : ℤ) ∧
        ∀ i < free, i ≠ fr → out i = μ i))
    (hCut : ∀ mem, Seg mem powers (powList 2 bits) →
      Meets lim P pCutoff (d+1) [((3*x.U : ℕ) : ℤ),floor,free,powers,bits,fr]
        mem cutTime (fun ret out => ret = (Nat.log floor (3*x.U) : ℤ) ∧
          ∀ i < free, i ≠ fr → out i = mem i))
    (hArena : ∀ mem, x.Pre mem fr → mem fr = (Nat.log floor (3*x.U) : ℤ) →
      Meets lim P pArena (d+1)
        [x.n,x.U,x.ab,x.bc,x.ac,x.out,fr,s,((x.n+(s-1))/s : ℕ),guard,floor,floor,
          fullFoldWitnessGreedyRounds] mem arenaTime (Light.Sec3.aeTask.Post x mem fr)) :
    Meets lim P entry d [x.n,x.U,x.ab,x.bc,x.ac,x.out,fr,s,guard,floor,free,powers,bits] μ
      (divTime+cutTime+arenaTime+100) (Light.Sec3.aeTask.Post x μ fr) := by
  let rank := x.n+(s-1)
  let gap := 3*x.U
  let cutoff := Nat.log floor gap
  have hCutLe : cutoff ≤ gap := Nat.log_le_self _ _
  have hBlocks : rank/s ≤ rank := Nat.div_le_self _ _
  have hN := hArgs (x.n+(s-1)) (by simp)
  have hU := hArgs (3*x.U) (by simp)
  have hS := hArgs s (by simp)
  have hG := hArgs guard (by simp)
  have hF := hArgs floor (by simp)
  have hR := hArgs fullFoldWitnessGreedyRounds (by simp)
  have hRounds : (999999999999 : ℤ) ≤ lim.word := by simpa [fullFoldWitnessGreedyRounds,fullFoldWitnessPrimeRounds] using hR
  have hBits := hArgs bits (by simp)
  have hAB := hx.belowAB
  have hBC := hx.belowBC
  have hAC := hx.belowAC
  have hOut := hx.belowOut
  have hSub : ((s-1 : ℕ) : ℤ) = (s : ℤ)-1 := by omega
  apply Meets.of_body he
  unfold fullFoldHostLaunchBody
  light_call hDiv using rank,Nat.cast_add,hSub with k mid hk
  obtain ⟨hkRet,hkKeep⟩ := hk
  subst k
  have hPowSeg' : Seg mid powers (powList 2 bits) := by
    apply hSeg.congr
    intro j hj
    rw [length_powList] at hj
    exact hkKeep _ (by omega) (by omega)
  have hCutRun := hCut mid hPowSeg'
  light_call hCutRun using gap,Nat.cast_mul with c ready hc
  obtain ⟨hcRet,hcKeep⟩ := hc
  subst c
  have hKeep : Kept μ ready fr := by
    intro i hi
    exact (hcKeep i (by omega) (by omega)).trans (hkKeep i (by omega) (by omega))
  let finalMem := Function.update ready fr (cutoff : ℤ)
  have hCutCell : finalMem fr = (cutoff : ℤ) := by simp [finalMem]
  have hKeep' : Kept μ finalMem fr := by
    intro i hi
    simpa only [finalMem,Function.update_of_ne (ne_of_lt hi)] using hKeep i hi
  have hx' : x.Pre finalMem fr := { hx with toPre := hx.toPre.keep hKeep' }
  light_store fr (cutoff : ℤ) using cutoff,gap
  exact Ends.callTo (hArena _ hx' hCutCell) (fun _ _ ⟨hAnswer,hFrame⟩ =>
    ⟨hAnswer,fun i hi => (hFrame i hi).trans (hKeep' i hi.1)⟩)
    (by light_side [fullFoldWitnessGreedyRounds,fullFoldWitnessPrimeRounds,rank]) (by omega) (by light_time)

/-- Supply both quotient calls with their verified native bodies. -/
theorem fullFoldHostLaunch_native_meets {lim : Limits} {P : Program}
    {d entry pDiv pCutoff pArena pLog pMod pQuot fr s guard exponent V free powers bits arenaTime : ℕ}
    {μ : ℕ → ℤ} (x : Light.Sec3.AEInst)
    (he : P[entry]? = some (fullFoldHostLaunchBody pDiv pCutoff pArena))
    (hDiv : P[pDiv]? = some (selectorNatDivmodBody pMod pQuot))
    (hMod : P[pMod]? = some emodBody) (hQuot : P[pQuot]? = some exactQuotientBody)
    (hCut : P[pCutoff]? = some (fullFoldGapCutoffBody pLog pDiv)) (hLog : P[pLog]? = some log2Body)
    (hx : x.Pre μ fr) (hs : 1 ≤ s) (hdepth : d+2 < lim.depth)
    (hArgs : ∀ i ∈ [x.n+(s-1),3*x.U,s,guard,2^exponent,fullFoldWitnessGreedyRounds,bits],
      (i : ℤ) ≤ lim.word)
    (hOne : 3 ≤ lim.word) (hw : (lim.space : ℤ) ≤ lim.word)
    (hFree : free ≤ lim.space) (hPowers : fr < powers) (hFit : powers+bits ≤ free)
    (hSeg : Seg μ powers (powList 2 bits))
    (hPreS : Emod.Pre lim s V free) (hPreE : Emod.Pre lim exponent V free)
    (hRank : x.n+(s-1) ≤ V) (hGap : Nat.log 2 (3*x.U) ≤ V)
    (hRankBits : (x.n+(s-1))/s < 2^bits)
    (hCutBits : Nat.log (2^exponent) (3*x.U) < 2^bits)
    (hSWord : (s : ℤ)*2^bits ≤ lim.word) (hEWord : (exponent : ℤ)*2^bits ≤ lim.word)
    (hGapWord : ((2*(3*x.U)+2 : ℕ) : ℤ) ≤ lim.word)
    (hFloorWord : ((2*2^exponent+2 : ℕ) : ℤ) ≤ lim.word)
    (hArena : ∀ mem, x.Pre mem fr → mem fr = (Nat.log (2^exponent) (3*x.U) : ℤ) →
      Meets lim P pArena (d+1)
        [x.n,x.U,x.ab,x.bc,x.ac,x.out,fr,s,((x.n+(s-1))/s : ℕ),guard,((2^exponent : ℕ) : ℤ),((2^exponent : ℕ) : ℤ),
          fullFoldWitnessGreedyRounds] mem arenaTime (Light.Sec3.aeTask.Post x mem fr)) :
    Meets lim P entry d [x.n,x.U,x.ab,x.bc,x.ac,x.out,fr,s,guard,((2^exponent : ℕ) : ℤ),free,powers,bits] μ
      (selectorNatDivmodTime (x.n+(s-1)) s bits+
        (log2Time (3*x.U)+log2Time (2^exponent)+selectorNatDivmodTime (Nat.log 2 (3*x.U)) exponent bits+40)+
        arenaTime+100) (Light.Sec3.aeTask.Post x μ fr) := by
  have hRem : fr < free := by omega
  refine fullFoldHostLaunch_meets x he hx hs (by omega) hArgs hOne hw hFree hPowers hFit hSeg ?_ ?_ hArena
  · exact (selectorNatDivmod_meets hDiv hMod hQuot (by omega) hPreS hRank hRankBits hSWord
      hSeg hFit hRem).mono le_rfl (fun _ _ ⟨hRet,_,hKeep⟩ => ⟨hRet,hKeep⟩)
  · intro mem hm
    exact fullFoldGapCutoff_meets hCut hLog hDiv hMod hQuot (by omega) hOne hPreE hGap
      hGapWord hFloorWord hCutBits hEWord hm hFit hRem


/-- Build the quotient power table after the three parameter words. The
arena can reclaim this scratch once the launcher has consumed the table. -/
def fullFoldHostLaunchPreparedBody (pBits pTable pLaunch : ℕ) : Stmt :=
  .set 10 ((v 0 +' (v 7 -' k 1)) +' k 3 *' v 1) ;;
  .call pBits [v 10] 11 ;;
  .set 12 (v 6 +' k 3) ;;
  .set 13 (v 12 +' v 11) ;;
  .call pTable [v 12,v 11,k 2] 14 ;;
  .call pLaunch [v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8,v 9,v 13,v 12,v 11] 0

theorem fullFoldHostLaunchPrepared_meets {lim : Limits} {P : Program}
    {d entry pBits pTable pLaunch fr s guard floor launchTime : ℕ}
    {μ : ℕ → ℤ} (x : Light.Sec3.AEInst)
    (he : P[entry]? = some (fullFoldHostLaunchPreparedBody pBits pTable pLaunch))
    (hb : P[pBits]? = some blockBitsBody) (ht : P[pTable]? = some powTableBody)
    (hx : x.Pre μ fr) (hs : 1 ≤ s) (hdepth : d < lim.depth)
    (hArgs : ∀ i ∈ [x.n,3*x.U,s,guard,floor], (i : ℤ) ≤ lim.word)
    (hThree : 3 ≤ lim.word) (hw : (lim.space : ℤ) ≤ lim.word)
    (hBounds : let bits := Nat.size (x.n+(s-1)+3*x.U)
      fr+3+bits ≤ lim.space ∧ (2 : ℤ)^bits ≤ lim.word)
    (hLaunch : ∀ mem, x.Pre mem fr →
      let bits := Nat.size (x.n+(s-1)+3*x.U)
      Seg mem (fr+3) (powList 2 bits) →
      Meets lim P pLaunch (d+1)
        [x.n,x.U,x.ab,x.bc,x.ac,x.out,fr,s,guard,floor,((fr+3+bits : ℕ) : ℤ),((fr+3 : ℕ) : ℤ),bits]
        mem launchTime (Light.Sec3.aeTask.Post x mem fr)) :
    let target := x.n+(s-1)+3*x.U
    Meets lim P entry d [x.n,x.U,x.ab,x.bc,x.ac,x.out,fr,s,guard,floor] μ
      (blockBitsTime target+powTableTime (Nat.size target)+launchTime+100)
      (Light.Sec3.aeTask.Post x μ fr) := by
  let target := x.n+(s-1)+3*x.U
  let bits := Nat.size target
  let powers := fr+3
  let free := powers+bits
  obtain ⟨hSpace,hPow⟩ := hBounds
  change free ≤ lim.space at hSpace
  change (2 : ℤ)^bits ≤ lim.word at hPow
  have hTarget : (target : ℤ) ≤ lim.word :=
    (by exact_mod_cast (Nat.lt_size_self target).le : (target : ℤ) ≤ (2 : ℤ)^bits).trans hPow
  have hBits : (bits : ℤ) ≤ lim.word := by omega
  have hAll (j : ℕ) (hj : j ≤ bits) : ((2^j : ℕ) : ℤ) ≤ lim.word :=
    (by exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) hj :
      ((2^j : ℕ) : ℤ) ≤ (2 : ℤ)^bits).trans hPow
  have hN := hArgs x.n (by simp)
  have hU := hArgs (3*x.U) (by simp)
  have hS := hArgs s (by simp)
  have hG := hArgs guard (by simp)
  have hF := hArgs floor (by simp)
  have hAB := hx.belowAB
  have hBC := hx.belowBC
  have hAC := hx.belowAC
  have hOut := hx.belowOut
  have hSub : ((s-1 : ℕ) : ℤ) = (s : ℤ)-1 := by omega
  apply Meets.of_body he
  unfold fullFoldHostLaunchPreparedBody
  light_set (target : ℤ) using target,Nat.cast_add,Nat.cast_mul,hSub
  have hTimeEq : blockBitsTime target = blockBitsTime (x.n+(s-1)+x.U*3) := by
    simp only [target,Nat.mul_comm 3 x.U]
  have hbRun := blockBits_meets (d := d+1) (μ := μ) hb hPow hBits
  light_call hbRun using target,bits,hTimeEq with b mem hh
  obtain ⟨hbRet,hbMem⟩ := hh
  subst b
  subst mem
  light_set (powers : ℤ) using powers,Nat.cast_add
  light_set (free : ℤ) using free,Nat.cast_add
  have htRun := powTable_meets (d := d+1) (μ := μ) ht hw hSpace hAll
  light_call htRun using powers,bits,target with unused mem hh
  obtain ⟨hSeg,hKeep⟩ := hh
  have hKept : Kept μ mem fr := fun i hi => hKeep i (Or.inl (by omega))
  have hx' : x.Pre mem fr := { hx with toPre := hx.toPre.keep hKept }
  have hRun := hLaunch mem hx' hSeg
  change Meets lim P pLaunch (d+1) [x.n,x.U,x.ab,x.bc,x.ac,x.out,fr,s,guard,floor,free,powers,bits]
    mem launchTime (Light.Sec3.aeTask.Post x mem fr) at hRun
  exact Ends.callTo hRun (fun _ _ ⟨hAnswer,hFrame⟩ =>
    ⟨hAnswer,fun i hi => (hFrame i hi).trans (hKept i hi.1)⟩)
    (by light_side) hdepth (by light_time [target,bits])

/-- The standard launcher supplies its own table and both quotient calls. -/
theorem fullFoldHostLaunchPrepared_native_meets {lim : Limits} {P : Program}
    {d entry pBits pTable pLaunch pDiv pCutoff pArena pLog pMod pQuot V exponent fr s guard arenaTime : ℕ}
    {μ : ℕ → ℤ} (x : Light.Sec3.AEInst)
    (he : P[entry]? = some (fullFoldHostLaunchPreparedBody pBits pTable pLaunch))
    (hb : P[pBits]? = some blockBitsBody) (ht : P[pTable]? = some powTableBody)
    (hLaunch : P[pLaunch]? = some (fullFoldHostLaunchBody pDiv pCutoff pArena))
    (hDiv : P[pDiv]? = some (selectorNatDivmodBody pMod pQuot))
    (hMod : P[pMod]? = some emodBody) (hQuot : P[pQuot]? = some exactQuotientBody)
    (hCut : P[pCutoff]? = some (fullFoldGapCutoffBody pLog pDiv)) (hLog : P[pLog]? = some log2Body)
    (hx : x.Pre μ fr) (hs : 1 ≤ s) (hdepth : d+3 < lim.depth)
    (hArgs : ∀ i ∈ [x.n,3*x.U,s,guard,2^exponent,fullFoldWitnessGreedyRounds], (i : ℤ) ≤ lim.word)
    (hThree : 3 ≤ lim.word) (hw : (lim.space : ℤ) ≤ lim.word)
    (hBounds : let bits := Nat.size (x.n+(s-1)+3*x.U)
      fr+3+bits ≤ lim.space ∧ (2 : ℤ)^bits ≤ lim.word)
    (hQuotBounds : let rank := x.n+(s-1)
      let gap := 3*x.U
      let bits := Nat.size (rank+gap)
      let free := fr+3+bits
      Emod.Pre lim s V free ∧ Emod.Pre lim exponent V free ∧ rank ≤ V ∧ Nat.log 2 gap ≤ V ∧
      (s : ℤ)*2^bits ≤ lim.word ∧ (exponent : ℤ)*2^bits ≤ lim.word ∧
      ((2*gap+2 : ℕ) : ℤ) ≤ lim.word ∧ ((2*2^exponent+2 : ℕ) : ℤ) ≤ lim.word)
    (hArena : ∀ mem, x.Pre mem fr → mem fr = (Nat.log (2^exponent) (3*x.U) : ℤ) →
      Meets lim P pArena (d+2)
        [x.n,x.U,x.ab,x.bc,x.ac,x.out,fr,s,((x.n+(s-1))/s : ℕ),guard,
          ((2^exponent : ℕ) : ℤ),((2^exponent : ℕ) : ℤ),fullFoldWitnessGreedyRounds]
        mem arenaTime (Light.Sec3.aeTask.Post x mem fr)) :
    let target := x.n+(s-1)+3*x.U
    let bits := Nat.size target
    let launchTime := selectorNatDivmodTime (x.n+(s-1)) s bits+
      (log2Time (3*x.U)+log2Time (2^exponent)+selectorNatDivmodTime (Nat.log 2 (3*x.U)) exponent bits+40)+
      arenaTime+100
    Meets lim P entry d [x.n,x.U,x.ab,x.bc,x.ac,x.out,fr,s,guard,((2^exponent : ℕ) : ℤ)] μ
      (blockBitsTime target+powTableTime (Nat.size target)+launchTime+100)
      (Light.Sec3.aeTask.Post x μ fr) := by
  dsimp only
  let rank := x.n+(s-1)
  let gap := 3*x.U
  let bits := Nat.size (rank+gap)
  obtain ⟨hSpace,hPow⟩ := hBounds
  obtain ⟨hPreS,hPreE,hRank,hGap,hMulS,hMulE,hGapWord,hFloorWord⟩ := hQuotBounds
  have hSum : rank+gap < 2^bits := Nat.lt_size_self _
  have hN := hArgs x.n (by simp)
  have hU := hArgs (3*x.U) (by simp)
  have hS := hArgs s (by simp)
  have hG := hArgs guard (by simp)
  have hF := hArgs (2^exponent) (by simp)
  have hR := hArgs fullFoldWitnessGreedyRounds (by simp)
  have hArgs' : ∀ i ∈ [x.n,3*x.U,s,guard,2^exponent], (i : ℤ) ≤ lim.word := by
    simpa only [List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq] using
      (show (x.n : ℤ) ≤ lim.word ∧ ((3*x.U : ℕ) : ℤ) ≤ lim.word ∧ (s : ℤ) ≤ lim.word ∧
        (guard : ℤ) ≤ lim.word ∧ ((2^exponent : ℕ) : ℤ) ≤ lim.word from ⟨hN,hU,hS,hG,hF⟩)
  refine fullFoldHostLaunchPrepared_meets x he hb ht hx hs (by omega) hArgs' hThree hw ⟨hSpace,hPow⟩ ?_
  dsimp only
  intro mem hx' hSeg
  have hRankWord : (rank : ℤ) ≤ lim.word :=
    (by exact_mod_cast (show rank ≤ 2^bits by omega) : (rank : ℤ) ≤ (2 : ℤ)^bits).trans hPow
  have hBitsWord : (bits : ℤ) ≤ lim.word := by change fr+3+bits ≤ lim.space at hSpace; omega
  have hCall : ∀ i ∈ [rank,gap,s,guard,2^exponent,fullFoldWitnessGreedyRounds,bits],
      (i : ℤ) ≤ lim.word := by
    simp only [List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq]
    exact ⟨hRankWord,hU,hS,hG,hF,hR,hBitsWord⟩
  refine fullFoldHostLaunch_native_meets x hLaunch hDiv hMod hQuot hCut hLog hx' hs (by omega)
    hCall hThree hw hSpace (by omega) le_rfl hSeg hPreS hPreE hRank hGap ?_ ?_
    hMulS hMulE hGapWord hFloorWord hArena
  · exact (Nat.div_le_self _ _).trans_lt (by omega : rank < 2^bits)
  · exact (Nat.log_le_self _ _).trans_lt (by omega : gap < 2^bits)

end APSPResearch

end

/-! ### merged from `FullFoldPreparedHost` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2 ThreeSumApsp

/-- Launch the verified all-edges host with native scratch and quotient setup. -/
theorem fullFoldPreparedHost_of_oracle {P₀ R : Program} {lim : Limits}
    {entry pLaunch pTable pDiv pCutoff pArena pLog pMod pQuot V exponent pArenaHost pAuto pCopy pBits pHost pStateInit pStateFill pOuterLoop pOuterStage pInitialized pInit pCeil pSieveInit pSieve pFilter pFill initGuard pStage pUpdate pMark pPrune pMarkBlock pPruneBlock pLoop pRound pTrialScan pRow pChoose pArgmin pSelect pErase pAggr pFinish pOracle pCert pScan pMin pClassify d s cutoff
      time roundTime blocks frame : ℕ} {μ : ℕ → ℤ} {To : List ℕ → ℕ} {need : List ℕ → Need}
    (x : Light.Sec3.AEInst) {floor Q rounds : ℕ} {rate : ℝ}
    (hBlocks : blocks = (x.n+s-1)/s)
    (hentry : (P₀ ++ R)[entry]? = some (fullFoldHostLaunchPreparedBody pBits pTable pLaunch))
    (htablePow : (P₀ ++ R)[pTable]? = some powTableBody)
    (hLaunch : (P₀ ++ R)[pLaunch]? = some (fullFoldHostLaunchBody pDiv pCutoff pArena))
    (hDiv : (P₀ ++ R)[pDiv]? = some (selectorNatDivmodBody pMod pQuot))
    (hMod : (P₀ ++ R)[pMod]? = some emodBody) (hQuot : (P₀ ++ R)[pQuot]? = some exactQuotientBody)
    (hCut : (P₀ ++ R)[pCutoff]? = some (fullFoldGapCutoffBody pLog pDiv))
    (hLog : (P₀ ++ R)[pLog]? = some log2Body)
    (hArena : (P₀ ++ R)[pArena]? = some (fullFoldHostArenaBody pArenaHost))
    (hCutEq : cutoff = Nat.log floor (3*x.U))
    (hRoundEq : rounds = fullFoldWitnessGreedyRounds)
    (hFloorPow : floor = 2^exponent)
    (hScalar : ∀ i ∈ [x.n,3*x.U,s,initGuard,floor,rounds], (i : ℤ) ≤ lim.word)
    (hThree : 3 ≤ lim.word)
    (hBounds : let bits := Nat.size (x.n+(s-1)+3*x.U)
      frame+3+bits ≤ lim.space ∧ (2 : ℤ)^bits ≤ lim.word)
    (hQuotBounds : let rank := x.n+(s-1)
      let gap := 3*x.U
      let bits := Nat.size (rank+gap)
      let free := frame+3+bits
      Emod.Pre lim s V free ∧ Emod.Pre lim exponent V free ∧ rank ≤ V ∧ Nat.log 2 gap ≤ V ∧
      (s : ℤ)*2^bits ≤ lim.word ∧ (exponent : ℤ)*2^bits ≤ lim.word ∧
      ((2*gap+2 : ℕ) : ℤ) ≤ lim.word ∧ ((2*floor+2 : ℕ) : ℤ) ≤ lim.word)
    (hSpace : frame+5*(blocks*(x.n*x.n))+x.n*x.n+6*floor+floor*(x.n*x.n) ≤ lim.space)
    (hhostEntry : (P₀ ++ R)[pArenaHost]? = some (primeEqualityCopyOutBody pAuto pCopy))
    (hcopy : (P₀ ++ R)[pCopy]? = some copyBody)
    (hauto : (P₀ ++ R)[pAuto]? = some (primeEqualityAutoBody pBits pHost))
    (hbits : (P₀ ++ R)[pBits]? = some blockBitsBody)
    (hhost : (P₀ ++ R)[pHost]? = some (primeEqualityHostBody pStateInit pOuterLoop))
    (hstateInit : (P₀ ++ R)[pStateInit]? = some (primeEqualityInitBody pStateFill))
    (hstateFill : (P₀ ++ R)[pStateFill]? = some fillBody)
    (hOuterLoop : (P₀ ++ R)[pOuterLoop]? = some (primeEqualityLoopBody pOuterStage))
    (hOuterStage : (P₀ ++ R)[pOuterStage]? = some (primeInitializedStageBody pInit pInitialized))
    (hxFrame : x.Pre μ frame)
    (hMax : (2 : ℤ)^Nat.size (blocks*(x.n*x.n)) ≤ lim.word)
    (hSize : (Nat.size (blocks*(x.n*x.n)) : ℤ) ≤ lim.word)
    (hInitialized : (P₀ ++ R)[pInitialized]? = some (primeEqualityStageBody pStage pUpdate))
    (hinit : (P₀ ++ R)[pInit]? = some (foldedStageInitFromGuardBody pCeil pSieveInit))
    (hceil : (P₀ ++ R)[pCeil]? = some dyadicCeilBody)
    (hsieveInit : (P₀ ++ R)[pSieveInit]? = some (foldedStageInitBody pSieve pFilter pFill))
    (hsieve : (P₀ ++ R)[pSieve]? = some sieveBody)
    (hfilter : (P₀ ++ R)[pFilter]? = some poolFilterBody)
    (hfill : (P₀ ++ R)[pFill]? = some fillBody)
    (hfloorEq : floor = 2^Nat.clog 2 initGuard)
    (hsize : (4*floor+1 : ℕ) ≤ lim.word)
    (hlive : rounds < Q)
    (hQword : (Q : ℤ) ≤ lim.word)
    (hstage : (P₀ ++ R)[pStage]? = some (primeStageBody pLoop pFinish))
    (hfinish : (P₀ ++ R)[pFinish]? = some (primeFinishBody pOracle pCert))
    (hloop : (P₀ ++ R)[pLoop]? = some (primeGreedyLoopBody pRound))
    (hroundEntry : (P₀ ++ R)[pRound]? = some (primeGreedyRoundBody pTrialScan pChoose))
    (hTrialScan : (P₀ ++ R)[pTrialScan]? = some (primeTrialScanBody pRow))
    (hrow : (P₀ ++ R)[pRow]? = some (primeTrialRowBody pOracle pAggr))
    (haggr : (P₀ ++ R)[pAggr]? = some aggrBody)
    (hchoose : (P₀ ++ R)[pChoose]? = some (primeChooseBody pArgmin pSelect))
    (hargmin : (P₀ ++ R)[pArgmin]? = some argminBody)
    (hselect : (P₀ ++ R)[pSelect]? = some (primeSelectBody pErase))
    (herase : (P₀ ++ R)[pErase]? = some primeEraseBody)
    (hQeq : Q = (foldedPrimePoolList floor).length)
    (hprimeWord : ((2*floor : ℕ) : ℤ) ≤ lim.word)
    (hscoreWord : (((x.n*x.n)*(blocks*s)+(x.n*x.n)+Q+1 : ℕ) : ℤ) ≤ lim.word)
    (haggrWord : ((blocks*s+blocks+1 : ℕ) : ℤ) ≤ lim.word)
    (hTick : ∀ q ≤ Q, q*(time+tAggr (x.n*x.n) blocks+150)+tArgmin (x.n*x.n) q+180 ≤ roundTime)
    (hcert : (P₀ ++ R)[pCert]? = some (finalTrialCertBody pScan pClassify))
    (hscan : (P₀ ++ R)[pScan]? = some (trialMinScanBody pOracle pMin))
    (hmin : (P₀ ++ R)[pMin]? = some trialMinUpdateBody)
    (hclass : (P₀ ++ R)[pClassify]? = some trialClassifyBody)
    (horacle : SolvesN oracleTask P₀ pOracle To need)
    (hdepth : d+13 < lim.depth)
    (hs : 1 ≤ s) (hsN : s ≤ x.n)
    (hneedRound : ∀ m ≤ (2*floor)^rounds, (need [x.n,x.U,s,m]).Ok lim (frame+5*(blocks*(x.n*x.n))+x.n*x.n+6*floor+floor*(x.n*x.n)) (d+14))
    (hneedWin : ∀ m ≤ (2*floor)^(rounds+1), (need [x.n,x.U,s,m]).Ok lim (frame+5*(blocks*(x.n*x.n))+x.n*x.n+6*floor+floor*(x.n*x.n)) (d+11))
    (hneedTrial : ∀ m ≤ (2*floor)^(rounds+1), (need [x.n,x.U,s,m]).Ok lim (frame+5*(blocks*(x.n*x.n))+x.n*x.n+6*floor+floor*(x.n*x.n)) (d+13))
    (htime : ∀ m, FullFoldScheduledModulus floor (rounds+1) m → To [x.n,x.U,s,m] ≤ time)
    (hwords : (lim.space : ℤ) ≤ lim.word) (htwo : 2 ≤ lim.word)
    (hproducts : ((((Q-rounds)+cutoff+1)*(s+1) : ℕ) : ℤ) ≤ lim.word)
    (hcut : cutoff ≤ Q-rounds) (hGap : 3*x.U < floor^(cutoff+1))
    (htrialWord : (((2*floor)^(rounds+1) : ℕ) : ℤ) ≤ lim.word) 
    (hRate : 0 ≤ rate) (hHalf : rate ≤ 1/2)
    (hRatio : (cutoff : ℝ) ≤ rate*(Q-rounds : ℕ)) (hEnough : 4*(s : ℝ)*rate^(rounds+1) ≤ 1)
    (huEntry : (P₀ ++ R)[pUpdate]? = some (equalityUpdateBody pMark pPrune))
    (hmEntry : (P₀ ++ R)[pMark]? = some (equalityMarkAllBody pMarkBlock))
    (hpEntry : (P₀ ++ R)[pPrune]? = some (equalityPruneAllBody pPruneBlock))
    (hmBlock : (P₀ ++ R)[pMarkBlock]? = some equalityMarkBlockBody)
    (hpBlock : (P₀ ++ R)[pPruneBlock]? = some equalityPruneBlockBody)
    (hblocks : (blocks : ℤ) ≤ lim.word) :
    let len := blocks*(x.n*x.n)
    let stageTime := dyadicCeilTime initGuard+foldedStageInitTime floor len+14+
      (((rounds*(roundTime+100)+20)+(time+(trialMinScanTime (Q-rounds) len time+
        trialClassifyTime len+25)+60)+80)+2*(blocks*(45*(x.n*x.n)+80)+20)+100)+80
    let arenaTime := (blockBitsTime len+(fillTime len+fillTime (x.n*x.n)+
      (Nat.log 2 len+1)*(stageTime+70)+115)+45+copyTime (x.n*x.n)+60)+250
    let target := x.n+(s-1)+3*x.U
    let bits := Nat.size target
    let launchTime := selectorNatDivmodTime (x.n+(s-1)) s bits+
      (log2Time (3*x.U)+log2Time floor+selectorNatDivmodTime (Nat.log 2 (3*x.U)) exponent bits+40)+
      arenaTime+100
    Meets lim (P₀ ++ R) entry d [x.n,x.U,x.ab,x.bc,x.ac,x.out,frame,s,initGuard,floor] μ
      (blockBitsTime target+powTableTime (Nat.size target)+launchTime+100)
      (Light.Sec3.aeTask.Post x μ frame) := by
  subst cutoff
  subst rounds
  subst floor
  dsimp only
  refine fullFoldHostLaunchPrepared_native_meets x hentry hbits htablePow hLaunch hDiv hMod hQuot
    hCut hLog hxFrame hs (by omega) hScalar hThree hwords hBounds hQuotBounds ?_
  intro mem hx hCell
  have hBlockEq : blocks = (x.n+(s-1))/s := by
    rw [hBlocks,show x.n+s-1 = x.n+(s-1) by omega]
  have hCutWord : (Nat.log (2^exponent) (3*x.U) : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr (Nat.log_le_self _ _)).trans (hScalar _ (by simp))
  have hArgs : ∀ i ∈ [x.n,x.U,x.ab,x.bc,x.ac,x.out,s,blocks,initGuard,fullFoldWitnessGreedyRounds],
      (i : ℤ) ≤ lim.word := by
    have hn := hScalar x.n (by simp)
    have hu := hScalar (3*x.U) (by simp)
    have hS := hScalar s (by simp)
    have hGuard := hScalar initGuard (by simp)
    have hRounds := hScalar fullFoldWitnessGreedyRounds (by simp)
    have hab := hx.belowAB
    have hbc := hx.belowBC
    have hac := hx.belowAC
    have hout := hx.belowOut
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    intro i hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  rw [← hBlockEq]
  exact fullFoldHostArena_of_oracle x hBlocks hArena hCell hCutWord hArgs hSpace hhostEntry hcopy
    hauto hbits hhost hstateInit hstateFill hOuterLoop hOuterStage hx hMax hSize hInitialized hinit
    hceil hsieveInit hsieve hfilter hfill hfloorEq hsize hlive hQword hstage hfinish hloop hroundEntry
    hTrialScan hrow haggr hchoose hargmin hselect herase hQeq hprimeWord hscoreWord haggrWord hTick
    hcert hscan hmin hclass horacle (by omega) hs hsN hneedRound hneedWin hneedTrial htime hwords
    htwo hproducts hcut hGap htrialWord hRate hHalf hRatio hEnough huEntry hmEntry hpEntry hmBlock
    hpBlock hblocks

end APSPResearch

end

/-! ### merged from `FullFoldNativeEntry` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2 ThreeSumApsp

/-- Run all native host stages from the standard all-edges task ABI. -/
theorem fullFoldNativeEntry_of_oracle {P₀ R : Program} {lim : Limits}
    {entry pPrepared pParams pWidth pGuard pPower pRoot pCapped threshold inflation pLaunch pTable pDiv pCutoff pArena pLog pMod pQuot V exponent pArenaHost pAuto pCopy pBits pHost pStateInit pStateFill pOuterLoop pOuterStage pInitialized pInit pCeil pSieveInit pSieve pFilter pFill initGuard pStage pUpdate pMark pPrune pMarkBlock pPruneBlock pLoop pRound pTrialScan pRow pChoose pArgmin pSelect pErase pAggr pFinish pOracle pCert pScan pMin pClassify d s cutoff
      time roundTime blocks frame : ℕ} {μ : ℕ → ℤ} {To : List ℕ → ℕ} {need : List ℕ → Need}
    (x : Light.Sec3.AEInst) {floor Q rounds : ℕ} {rate : ℝ}
    (hBlocks : blocks = (x.n+s-1)/s)
    (hentry : (P₀ ++ R)[entry]? = some (fullFoldHostEntryBody pParams pPrepared threshold inflation))
    (hPrepared : (P₀ ++ R)[pPrepared]? = some (fullFoldHostLaunchPreparedBody pBits pTable pLaunch))
    (hParams : (P₀ ++ R)[pParams]? = some (fullFoldSieveParametersBody pWidth pGuard pCeil))
    (hWidth : (P₀ ++ R)[pWidth]? = some (fullFoldBlockWidthBody pPower pBits pTable pRoot))
    (hGuard : (P₀ ++ R)[pGuard]? = some (scheduleCutoffGuardBody pBits pTable pRoot))
    (hPower : (P₀ ++ R)[pPower]? = some fullFoldPowerBody)
    (hRoot : (P₀ ++ R)[pRoot]? = some (cutoffRootBody pCapped))
    (hCapped : (P₀ ++ R)[pCapped]? = some cappedPowerBody)
    (hsEq : s = fullFoldWitnessBlock x.n)
    (hGuardEq : initGuard = scheduleCutoffGuard threshold inflation (3*x.U) s fullFoldWitnessPrimeRounds)
    (hExpEq : exponent = Nat.clog 2 initGuard)
    (hConst : (100000000000000000 : ℤ) ≤ lim.word)
    (hThreshold : (threshold : ℤ) ≤ lim.word) (hInflation : (inflation : ℤ) ≤ lim.word)
    (hParamBounds : let target := x.n^4460277595135337
      frame+3+Nat.size target ≤ lim.space ∧
      ((target : ℕ) : ℤ)*(2*2^Nat.size target) ≤ lim.word ∧
      (2 : ℤ)^Nat.size (3*x.U) ≤ lim.word ∧ (Nat.size (3*x.U) : ℤ) ≤ lim.word ∧
      frame+3+Nat.size (4*s) ≤ lim.space ∧
      ((4*s : ℕ) : ℤ)*(2*2^Nat.size (4*s)) ≤ lim.word ∧
      ((4*scheduleGapBits inflation (3*x.U)*rationalPowerBlockSize (4*s) 1
        fullFoldWitnessPrimeRounds : ℕ) : ℤ) ≤ lim.word)
    (htablePow : (P₀ ++ R)[pTable]? = some powTableBody)
    (hLaunch : (P₀ ++ R)[pLaunch]? = some (fullFoldHostLaunchBody pDiv pCutoff pArena))
    (hDiv : (P₀ ++ R)[pDiv]? = some (selectorNatDivmodBody pMod pQuot))
    (hMod : (P₀ ++ R)[pMod]? = some emodBody) (hQuot : (P₀ ++ R)[pQuot]? = some exactQuotientBody)
    (hCut : (P₀ ++ R)[pCutoff]? = some (fullFoldGapCutoffBody pLog pDiv))
    (hLog : (P₀ ++ R)[pLog]? = some log2Body)
    (hArena : (P₀ ++ R)[pArena]? = some (fullFoldHostArenaBody pArenaHost))
    (hCutEq : cutoff = Nat.log floor (3*x.U))
    (hRoundEq : rounds = fullFoldWitnessGreedyRounds)
    (hFloorPow : floor = 2^exponent)
    (hScalar : ∀ i ∈ [x.n,3*x.U,s,initGuard,floor,rounds], (i : ℤ) ≤ lim.word)
    (hThree : 3 ≤ lim.word)
    (hBounds : let bits := Nat.size (x.n+(s-1)+3*x.U)
      frame+3+bits ≤ lim.space ∧ (2 : ℤ)^bits ≤ lim.word)
    (hQuotBounds : let rank := x.n+(s-1)
      let gap := 3*x.U
      let bits := Nat.size (rank+gap)
      let free := frame+3+bits
      Emod.Pre lim s V free ∧ Emod.Pre lim exponent V free ∧ rank ≤ V ∧ Nat.log 2 gap ≤ V ∧
      (s : ℤ)*2^bits ≤ lim.word ∧ (exponent : ℤ)*2^bits ≤ lim.word ∧
      ((2*gap+2 : ℕ) : ℤ) ≤ lim.word ∧ ((2*floor+2 : ℕ) : ℤ) ≤ lim.word)
    (hSpace : frame+5*(blocks*(x.n*x.n))+x.n*x.n+6*floor+floor*(x.n*x.n) ≤ lim.space)
    (hhostEntry : (P₀ ++ R)[pArenaHost]? = some (primeEqualityCopyOutBody pAuto pCopy))
    (hcopy : (P₀ ++ R)[pCopy]? = some copyBody)
    (hauto : (P₀ ++ R)[pAuto]? = some (primeEqualityAutoBody pBits pHost))
    (hbits : (P₀ ++ R)[pBits]? = some blockBitsBody)
    (hhost : (P₀ ++ R)[pHost]? = some (primeEqualityHostBody pStateInit pOuterLoop))
    (hstateInit : (P₀ ++ R)[pStateInit]? = some (primeEqualityInitBody pStateFill))
    (hstateFill : (P₀ ++ R)[pStateFill]? = some fillBody)
    (hOuterLoop : (P₀ ++ R)[pOuterLoop]? = some (primeEqualityLoopBody pOuterStage))
    (hOuterStage : (P₀ ++ R)[pOuterStage]? = some (primeInitializedStageBody pInit pInitialized))
    (hxFrame : x.Pre μ frame)
    (hMax : (2 : ℤ)^Nat.size (blocks*(x.n*x.n)) ≤ lim.word)
    (hSize : (Nat.size (blocks*(x.n*x.n)) : ℤ) ≤ lim.word)
    (hInitialized : (P₀ ++ R)[pInitialized]? = some (primeEqualityStageBody pStage pUpdate))
    (hinit : (P₀ ++ R)[pInit]? = some (foldedStageInitFromGuardBody pCeil pSieveInit))
    (hceil : (P₀ ++ R)[pCeil]? = some dyadicCeilBody)
    (hsieveInit : (P₀ ++ R)[pSieveInit]? = some (foldedStageInitBody pSieve pFilter pFill))
    (hsieve : (P₀ ++ R)[pSieve]? = some sieveBody)
    (hfilter : (P₀ ++ R)[pFilter]? = some poolFilterBody)
    (hfill : (P₀ ++ R)[pFill]? = some fillBody)
    (hfloorEq : floor = 2^Nat.clog 2 initGuard)
    (hsize : (4*floor+1 : ℕ) ≤ lim.word)
    (hlive : rounds < Q)
    (hQword : (Q : ℤ) ≤ lim.word)
    (hstage : (P₀ ++ R)[pStage]? = some (primeStageBody pLoop pFinish))
    (hfinish : (P₀ ++ R)[pFinish]? = some (primeFinishBody pOracle pCert))
    (hloop : (P₀ ++ R)[pLoop]? = some (primeGreedyLoopBody pRound))
    (hroundEntry : (P₀ ++ R)[pRound]? = some (primeGreedyRoundBody pTrialScan pChoose))
    (hTrialScan : (P₀ ++ R)[pTrialScan]? = some (primeTrialScanBody pRow))
    (hrow : (P₀ ++ R)[pRow]? = some (primeTrialRowBody pOracle pAggr))
    (haggr : (P₀ ++ R)[pAggr]? = some aggrBody)
    (hchoose : (P₀ ++ R)[pChoose]? = some (primeChooseBody pArgmin pSelect))
    (hargmin : (P₀ ++ R)[pArgmin]? = some argminBody)
    (hselect : (P₀ ++ R)[pSelect]? = some (primeSelectBody pErase))
    (herase : (P₀ ++ R)[pErase]? = some primeEraseBody)
    (hQeq : Q = (foldedPrimePoolList floor).length)
    (hprimeWord : ((2*floor : ℕ) : ℤ) ≤ lim.word)
    (hscoreWord : (((x.n*x.n)*(blocks*s)+(x.n*x.n)+Q+1 : ℕ) : ℤ) ≤ lim.word)
    (haggrWord : ((blocks*s+blocks+1 : ℕ) : ℤ) ≤ lim.word)
    (hTick : ∀ q ≤ Q, q*(time+tAggr (x.n*x.n) blocks+150)+tArgmin (x.n*x.n) q+180 ≤ roundTime)
    (hcert : (P₀ ++ R)[pCert]? = some (finalTrialCertBody pScan pClassify))
    (hscan : (P₀ ++ R)[pScan]? = some (trialMinScanBody pOracle pMin))
    (hmin : (P₀ ++ R)[pMin]? = some trialMinUpdateBody)
    (hclass : (P₀ ++ R)[pClassify]? = some trialClassifyBody)
    (horacle : SolvesN oracleTask P₀ pOracle To need)
    (hdepth : d+14 < lim.depth)
    (hs : 1 ≤ s) (hsN : s ≤ x.n)
    (hneedRound : ∀ m ≤ (2*floor)^rounds, (need [x.n,x.U,s,m]).Ok lim (frame+5*(blocks*(x.n*x.n))+x.n*x.n+6*floor+floor*(x.n*x.n)) (d+15))
    (hneedWin : ∀ m ≤ (2*floor)^(rounds+1), (need [x.n,x.U,s,m]).Ok lim (frame+5*(blocks*(x.n*x.n))+x.n*x.n+6*floor+floor*(x.n*x.n)) (d+12))
    (hneedTrial : ∀ m ≤ (2*floor)^(rounds+1), (need [x.n,x.U,s,m]).Ok lim (frame+5*(blocks*(x.n*x.n))+x.n*x.n+6*floor+floor*(x.n*x.n)) (d+14))
    (htime : ∀ m, FullFoldScheduledModulus floor (rounds+1) m → To [x.n,x.U,s,m] ≤ time)
    (hwords : (lim.space : ℤ) ≤ lim.word) (htwo : 2 ≤ lim.word)
    (hproducts : ((((Q-rounds)+cutoff+1)*(s+1) : ℕ) : ℤ) ≤ lim.word)
    (hcut : cutoff ≤ Q-rounds) (hGap : 3*x.U < floor^(cutoff+1))
    (htrialWord : (((2*floor)^(rounds+1) : ℕ) : ℤ) ≤ lim.word) 
    (hRate : 0 ≤ rate) (hHalf : rate ≤ 1/2)
    (hRatio : (cutoff : ℝ) ≤ rate*(Q-rounds : ℕ)) (hEnough : 4*(s : ℝ)*rate^(rounds+1) ≤ 1)
    (huEntry : (P₀ ++ R)[pUpdate]? = some (equalityUpdateBody pMark pPrune))
    (hmEntry : (P₀ ++ R)[pMark]? = some (equalityMarkAllBody pMarkBlock))
    (hpEntry : (P₀ ++ R)[pPrune]? = some (equalityPruneAllBody pPruneBlock))
    (hmBlock : (P₀ ++ R)[pMarkBlock]? = some equalityMarkBlockBody)
    (hpBlock : (P₀ ++ R)[pPruneBlock]? = some equalityPruneBlockBody)
    (hblocks : (blocks : ℤ) ≤ lim.word) :
    let len := blocks*(x.n*x.n)
    let stageTime := dyadicCeilTime initGuard+foldedStageInitTime floor len+14+
      (((rounds*(roundTime+100)+20)+(time+(trialMinScanTime (Q-rounds) len time+
        trialClassifyTime len+25)+60)+80)+2*(blocks*(45*(x.n*x.n)+80)+20)+100)+80
    let arenaTime := (blockBitsTime len+(fillTime len+fillTime (x.n*x.n)+
      (Nat.log 2 len+1)*(stageTime+70)+115)+45+copyTime (x.n*x.n)+60)+250
    let target := x.n+(s-1)+3*x.U
    let bits := Nat.size target
    let launchTime := selectorNatDivmodTime (x.n+(s-1)) s bits+
      (log2Time (3*x.U)+log2Time floor+selectorNatDivmodTime (Nat.log 2 (3*x.U)) exponent bits+40)+
      arenaTime+100
    let paramsTime := fullFoldBlockWidthTime x.n 4460277595135337 100000000000000000+
      scheduleCutoffGuardTime (3*x.U) s fullFoldWitnessPrimeRounds+dyadicCeilTime initGuard+100
    Meets lim (P₀ ++ R) entry d (Light.Sec3.aeTask.args x ++ [(frame : ℤ)]) μ
      (paramsTime+(blockBitsTime target+powTableTime (Nat.size target)+launchTime+100)+70)
      (Light.Sec3.aeTask.Post x μ frame) := by
  subst exponent
  subst initGuard
  subst s
  subst floor
  dsimp only
  have hParamArgs : ∀ i ∈ [x.n,3*x.U,threshold,inflation], (i : ℤ) ≤ lim.word := by
    have hn := hScalar x.n (by simp)
    have hu := hScalar (3*x.U) (by simp)
    simp only [List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq]
    exact ⟨hn,hu,hThreshold,hInflation⟩
  have hParamWords :
      let s := fullFoldWitnessBlock x.n
      let guard := scheduleCutoffGuard threshold inflation (3*x.U) s fullFoldWitnessPrimeRounds
      (s : ℤ) ≤ lim.word ∧ (guard : ℤ) ≤ lim.word ∧ (2 : ℤ)^Nat.clog 2 guard ≤ lim.word := by
    dsimp only
    refine ⟨hScalar _ (by simp),hScalar _ (by simp),?_⟩
    exact_mod_cast hScalar _ (by simp : 2^Nat.clog 2 (scheduleCutoffGuard threshold inflation
      (3*x.U) (fullFoldWitnessBlock x.n) fullFoldWitnessPrimeRounds) ∈ _)
  have hParamSpace : frame+3 ≤ lim.space := (Nat.le_add_right ..).trans hParamBounds.1
  refine fullFoldHostEntry_nativeParams_meets x hentry hParams hWidth hGuard hceil hPower hbits
    htablePow hRoot hCapped hxFrame (by omega) hwords hParamSpace hConst hParamArgs
    hParamWords hParamBounds ?_
  dsimp only
  intro mem hx
  exact fullFoldPreparedHost_of_oracle x hBlocks hPrepared htablePow hLaunch hDiv hMod hQuot
    hCut hLog hArena hCutEq hRoundEq rfl hScalar hThree hBounds hQuotBounds hSpace hhostEntry
    hcopy hauto hbits hhost hstateInit hstateFill hOuterLoop hOuterStage hx hMax hSize hInitialized
    hinit hceil hsieveInit hsieve hfilter hfill rfl hsize hlive hQword hstage hfinish hloop
    hroundEntry hTrialScan hrow haggr hchoose hargmin hselect herase hQeq hprimeWord hscoreWord
    haggrWord hTick hcert hscan hmin hclass horacle (by omega) hs hsN hneedRound hneedWin
    hneedTrial htime hwords htwo hproducts hcut hGap htrialWord hRate hHalf hRatio hEnough
    huEntry hmEntry hpEntry hmBlock hpBlock hblocks

end APSPResearch

end

/-! ### merged from `OracleWalshLeftBatch` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

/-- Each job record contains the native middle vertex and target residue.
The output arenas are consecutive. Support and powers scratch are reused. -/
def walshLeftBatchBody (pEncode : ℕ) : Stmt :=
  .for 9 (v 8)
    (.set 10 (v 3 +' k 2 *' v 9) ;;
      .call pEncode [v 0,v 1,M (v 10),M (v 10 +' k 1),v 2,v 4,v 5,
        v 6 +' v 11 *' v 9,v 7,v 12,v 11] 13) ;;
  .set 0 (k 0)

def walshLeftBatchTime (jobs n bits : ℕ) : ℕ :=
  jobs*(walshLeftEncoderTime n bits+70)+20

/-- Verify the concrete job loop independently of how the compact set of
selected middle coordinates is chosen. -/
theorem walshLeftBatch_meets
    {lim : Limits} {P : Program}
    {d entry pEncode operand n p descriptor support side output bits jobs powers : ℕ}
    {μ : ℕ → ℤ}
    (middle residue : ℕ → ℕ) (value : ℕ → ℕ → ℤ)
    (hEntry : P[entry]? = some (walshLeftBatchBody pEncode))
    (hDepth : d < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hWord : (2 : ℤ) ≤ lim.word)
    (_hStrideW : ((2^bits : ℕ) : ℤ) ≤ lim.word)
    (_hOperandWord : (operand : ℤ) ≤ lim.word) (_hSideWord : (side : ℤ) ≤ lim.word)
    (_hNWord : (n : ℤ) ≤ lim.word) (_hPWord : (p : ℤ) ≤ lim.word)
    (hDesc : descriptor+2*jobs ≤ lim.space) (hDst : output+jobs*2^bits ≤ lim.space)
    (_hSupport : support+n ≤ lim.space) (hPowers : powers+bits ≤ lim.space)
    (hDescDst : Apart descriptor (2*jobs) output (jobs*2^bits))
    (hDescSupport : Apart descriptor (2*jobs) support n)
    (hDescPowers : Apart descriptor (2*jobs) powers bits)
    (hDstSupport : Apart output (jobs*2^bits) support n)
    (hDstPowers : Apart output (jobs*2^bits) powers bits)
    (hLoad : ∀ j < jobs, μ (descriptor+2*j) = (middle j : ℤ) ∧
      μ (descriptor+2*j+1) = (residue j : ℤ) ∧ middle j < n ∧ residue j < p)
    (hJob : ∀ j < jobs, ∀ mem, SameOutside3 μ mem output (j*2^bits) support n powers bits →
      Meets lim P pEncode (d+1)
        [operand,n,middle j,residue j,p,support,side,output+j*2^bits,bits,powers,((2^bits : ℕ) : ℤ)]
        mem (walshLeftEncoderTime n bits) (fun _ out =>
          (∀ i < 2^bits, out (output+j*2^bits+i) = value j i) ∧
          SameOutside3 mem out support n (output+j*2^bits) (2^bits) powers bits)) :
    Meets lim P entry d [operand,n,p,descriptor,support,side,output,bits,jobs,0,0,
        ((2^bits : ℕ) : ℤ),powers] μ (walshLeftBatchTime jobs n bits) (fun _ mem =>
        (∀ j < jobs, ∀ i < 2^bits, mem (output+j*2^bits+i) = value j i) ∧
        SameOutside3 μ mem output (jobs*2^bits) support n powers bits) := by
  apply Meets.of_body hEntry
  let stride : ℕ := 2^bits
  let cost := walshLeftEncoderTime n bits
  let Inv (j : ℕ) (mem : ℕ → ℤ) :=
    (∀ r < j, ∀ i < stride, mem (output+r*stride+i) = value r i) ∧
    SameOutside3 μ mem output (j*stride) support n powers bits
  have hJobsW : (jobs : ℤ) ≤ lim.word := by omega
  have hBitsW : (bits : ℤ) ≤ lim.word := by omega
  change output+jobs*stride ≤ lim.space at hDst
  change Apart descriptor (2*jobs) output (jobs*stride) at hDescDst
  change Apart output (jobs*stride) support n at hDstSupport
  change Apart output (jobs*stride) powers bits at hDstPowers
  unfold walshLeftBatchBody walshLeftBatchTime
  refine Ends.next (jobs*(cost+70)+10) (Ends.forScratch [10,13] Inv jobs (cost+60)
    ⟨by simp,fun _ _ => rfl⟩ ?_ ?_ (by intros; light_side)
    (by simp) (by simp) hJobsW ?_) ?_
  · intro j loc mem hj hInv
    obtain ⟨hArr,hFrame⟩ := hInv
    let a := descriptor+2*j
    let b := output+j*stride
    have hMul : (j+1)*stride ≤ jobs*stride := Nat.mul_le_mul_right _ (by omega)
    have hb : b+stride ≤ lim.space := by dsimp [b]; rw [Nat.add_mul,Nat.one_mul] at hMul; omega
    have ha : a+1 < lim.space := by dsimp [a]; omega
    have hCurr : j*stride ≤ jobs*stride := Nat.mul_le_mul_right _ hj.le
    have hFrameA (i : ℕ) (hi : i ≤ 1) : mem (a+i) = μ (a+i) := by
      apply hFrame
      refine ⟨?_,?_,?_⟩ <;> unfold Outside Apart at * <;> dsimp [a] <;> omega
    obtain ⟨hm,hr,hMid,hRes⟩ := hLoad j hj
    have hm' : mem a = (middle j : ℤ) := by
      have hh := hFrameA 0 (by omega)
      rw [Nat.add_zero,hm] at hh
      exact hh
    have hr' : mem (a+1) = (residue j : ℤ) := (hFrameA 1 (by omega)).trans hr
    have hrz : mem ((a : ℤ)+1).toNat = (residue j : ℤ) := by
      rw [show ((a : ℤ)+1).toNat = a+1 by omega,hr']
    have he := hJob j hj mem hFrame
    change Meets lim P pEncode (d+1)
      [operand,n,middle j,residue j,p,support,side,b,bits,powers,stride] mem cost _ at he
    have hcast : (b : ℤ) = (output : ℤ)+(stride : ℤ)*(j : ℤ) := by simp [b,mul_comm]
    have hStrideEq : ((stride : ℕ) : ℤ) = (2 : ℤ)^bits := by simp [stride]
    have hAddrW : (output : ℤ)+(2 : ℤ)^bits*(j : ℤ) ≤ lim.word := by
      have hB : (b : ℤ) ≤ lim.word := by omega
      rw [hcast,hStrideEq] at hB
      exact hB
    have hMul0 : 0 ≤ (2 : ℤ)^bits*(j : ℤ) := by positivity
    have hMulW : (2 : ℤ)^bits*(j : ℤ) ≤ lim.word := by omega
    light_set (a : ℤ) using a,Nat.cast_add,Nat.cast_mul
    refine Ends.callTo he ?_ (by light_side [hm',hr',hrz,hcast,hStrideEq]) hDepth (by light_time)
    intro ret mem' hPost
    obtain ⟨hNew,hKeep⟩ := hPost
    change SameOutside3 mem mem' support n b stride powers bits at hKeep
    refine ⟨?_,?_⟩
    · intro r hr i hi
      dsimp only
      by_cases h : r=j
      · subst r
        exact hNew i hi
      · have hPrior : (r+1)*stride ≤ j*stride := Nat.mul_le_mul_right _ (by omega)
        have hBound : (r+1)*stride ≤ jobs*stride := hPrior.trans
          (Nat.mul_le_mul_right _ hj.le)
        rw [Nat.add_mul,Nat.one_mul] at hPrior hBound
        have hPrev : Outside support n (output+r*stride+i) ∧
            Outside b stride (output+r*stride+i) ∧ Outside powers bits (output+r*stride+i) := by
          unfold Outside Apart at *
          dsimp only [b]
          omega
        rw [hKeep _ hPrev]
        exact hArr r (by omega) i hi
    · intro i hi
      dsimp only
      obtain ⟨hDest,hSup,hPow⟩ := hi
      unfold Outside at hDest
      rw [Nat.add_mul,Nat.one_mul] at hDest
      have hNewBound : j*stride ≤ j*stride+stride := Nat.le_add_right _ _
      exact (hKeep i ⟨hSup,by unfold Outside; dsimp only [b]; omega,hPow⟩).trans
        (hFrame i ⟨by unfold Outside; omega,hSup,hPow⟩)
  · intro loc mem h
    exact Ends.setTo 0 h (by light_side) (by light_time [cost])
  · simp only [Expr.cost]
    have hMul := Nat.mul_le_mul_left jobs (show 1+(cost+60)+7 ≤ cost+70 by omega)
    omega
  · light_time [cost]

open Light.Filter2 in
/-- Instantiate one batch callback using the genuine BC cache. Earlier
jobs may change their outputs and the shared scratch, while the source
operand remains protected. -/
theorem walshLeftBatch_job_meets
    {lim : Limits} {P : Program}
    {d entry pRows pRow pSeed pEmit pEncode pFill pScatter pTransform pPow pLoop pStage pBlock : ℕ}
    {x : OracleInst} {index operand support output powers job : ℕ} [NeZero x.p]
    (layout : OraclePackedLayout x index) (h : FoldMiddle layout.middleBits)
    (t : FullFoldWalshRequest.blockIndices x index × ZMod x.p)
    {μ cache mem : ℕ → ℤ}
    (hEntry : P[entry]? = some (walshLeftEncoderBody pRows pEncode))
    (hRows : P[pRows]? = some (oracleSparseLeftRowsBody pRow))
    (hRow : P[pRow]? = some (oracleSparseLeftSupportBody pSeed pEmit))
    (hSeed : P[pSeed]? = some oracleSparseLeftSeedBody)
    (hEmit : P[pEmit]? = some oracleSparseDigitEmitBody)
    (hEncode : P[pEncode]? = some (walshEncodeSupportBody pFill pScatter pTransform))
    (hFill : P[pFill]? = some fillBody) (hScatter : P[pScatter]? = some walshSupportScatterBody)
    (hTransform : P[pTransform]? = some (walshButterflyInitBody pPow pLoop))
    (hPow : P[pPow]? = some powTableBody)
    (hLoop : P[pLoop]? = some (walshButterflyLoopBody pStage))
    (hStage : P[pStage]? = some (walshButterflyStageBody pBlock))
    (hBlock : P[pBlock]? = some walshButterflyBlockBody)
    (hDepth : d+4 < lim.depth) (hTwo : (2 : ℤ) ≤ lim.word) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hmiddle : layout.middleDecode h = some t) (hside : layout.side ≤ x.p)
    (hOperand : operand+x.n*x.n ≤ lim.space) (hSupport : support+x.n ≤ lim.space)
    (hArena : output+(job+1)*2^layout.outerBits ≤ lim.space)
    (hPowSpace : powers+layout.outerBits ≤ lim.space)
    (hArenaApart : Apart support x.n (output+job*2^layout.outerBits) (2^layout.outerBits))
    (hOpApart : Apart operand (x.n*x.n) support x.n)
    (hOpOut : Apart operand (x.n*x.n) output (job*2^layout.outerBits))
    (hOpPow : Apart operand (x.n*x.n) powers layout.outerBits)
    (hSep : Apart (output+job*2^layout.outerBits) (2^layout.outerBits) powers layout.outerBits)
    (hWord : ((x.n*layout.side+x.p : ℕ) : ℤ) ≤ lim.word)
    (hCache : ∀ i < x.n*x.n, cache (operand+i) = μ (x.bc+i) % (x.p : ℤ))
    (hEntryFrame : SameOutside3 cache mem output (job*2^layout.outerBits) support x.n powers layout.outerBits) :
    Meets lim P entry d [operand,x.n,t.1.val,t.2.val,x.p,support,layout.side,
        output+job*2^layout.outerBits,layout.outerBits,powers,((2^layout.outerBits : ℕ) : ℤ)]
      mem (walshLeftEncoderTime x.n layout.outerBits) (fun _ out =>
        (∀ i : Fin (2^layout.outerBits), out (output+job*2^layout.outerBits+i.val) =
          ∑ a, binaryWalsh a ((walshWordIndex layout.outerBits).symm i) * layout.left μ h a) ∧
        SameOutside3 mem out support x.n (output+job*2^layout.outerBits) (2^layout.outerBits)
          powers layout.outerBits) := by
  have hc (i : ℕ) (hi : i < x.n*x.n) : mem (operand+i) = μ (x.bc+i) % (x.p : ℤ) := by
    rw [hEntryFrame _ (by refine ⟨?_,?_,?_⟩ <;> unfold Apart Outside at * <;> omega)]
    exact hCache i hi
  have ha := hArena
  rw [Nat.add_mul,Nat.one_mul,← Nat.add_assoc] at ha
  refine (walshLeftEncoder_meets layout h t hEntry hRows hRow hSeed hEmit hEncode hFill hScatter
    hTransform hPow hLoop hStage hBlock hDepth hTwo hSpace hmiddle hside hOperand hSupport
    ha hPowSpace hArenaApart hOpApart hSep hWord hc).mono le_rfl ?_
  rintro result out ⟨_,hCoeff,_,hFrame⟩
  refine ⟨?_,hFrame⟩
  intro i
  simpa only [Equiv.apply_symm_apply] using hCoeff ((walshWordIndex layout.outerBits).symm i)

open Light.Filter2 in
/-- Run the genuine left encoder at every loaded selected middle coordinate.
All jobs share the BC cache, digit side, width, and scratch allocation. -/
theorem walshLeftBatch_packed_meets
    {lim : Limits} {P : Program}
    {d entry pSingle pRows pRow pSeed pEmit pEncode pFill pScatter pTransform pPow pLoop pStage pBlock : ℕ}
    {x : OracleInst} {operand descriptor support output powers jobs bits side : ℕ} [NeZero x.p]
    (index : ℕ → ℕ) (layout : ∀ j, OraclePackedLayout x (index j))
    (h : ∀ j, FoldMiddle (layout j).middleBits)
    (t : ∀ j, FullFoldWalshRequest.blockIndices x (index j) × ZMod x.p)
    {μ cache : ℕ → ℤ}
    (hEntry : P[entry]? = some (walshLeftBatchBody pSingle))
    (hSingle : P[pSingle]? = some (walshLeftEncoderBody pRows pEncode))
    (hRows : P[pRows]? = some (oracleSparseLeftRowsBody pRow))
    (hRow : P[pRow]? = some (oracleSparseLeftSupportBody pSeed pEmit))
    (hSeed : P[pSeed]? = some oracleSparseLeftSeedBody)
    (hEmit : P[pEmit]? = some oracleSparseDigitEmitBody)
    (hEncode : P[pEncode]? = some (walshEncodeSupportBody pFill pScatter pTransform))
    (hFill : P[pFill]? = some fillBody) (hScatter : P[pScatter]? = some walshSupportScatterBody)
    (hTransform : P[pTransform]? = some (walshButterflyInitBody pPow pLoop))
    (hPow : P[pPow]? = some powTableBody)
    (hLoop : P[pLoop]? = some (walshButterflyLoopBody pStage))
    (hStage : P[pStage]? = some (walshButterflyStageBody pBlock))
    (hBlock : P[pBlock]? = some walshButterflyBlockBody)
    (hDepth : d+5 < lim.depth) (hTwo : (2 : ℤ) ≤ lim.word) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hGeometry : ∀ j < jobs, (layout j).outerBits = bits ∧ (layout j).side = side)
    (hMiddle : ∀ j < jobs, (layout j).middleDecode (h j) = some (t j)) (hside : side ≤ x.p)
    (hOperand : operand+x.n*x.n ≤ lim.space) (hSupport : support+x.n ≤ lim.space)
    (hPatch : ((2^bits : ℕ) : ℤ) ≤ lim.word)
    (hDesc : descriptor+2*jobs ≤ lim.space) (hDst : output+jobs*2^bits ≤ lim.space)
    (hPowSpace : powers+bits ≤ lim.space)
    (hDescDst : Apart descriptor (2*jobs) output (jobs*2^bits))
    (hDescSup : Apart descriptor (2*jobs) support x.n)
    (hDescPow : Apart descriptor (2*jobs) powers bits)
    (hDstSup : Apart output (jobs*2^bits) support x.n)
    (hDstPow : Apart output (jobs*2^bits) powers bits)
    (hOpSup : Apart operand (x.n*x.n) support x.n)
    (hOpDst : Apart operand (x.n*x.n) output (jobs*2^bits))
    (hOpPow : Apart operand (x.n*x.n) powers bits)
    (hWord : ((x.n*side+x.p : ℕ) : ℤ) ≤ lim.word)
    (hCache : ∀ i < x.n*x.n, cache (operand+i) = μ (x.bc+i) % (x.p : ℤ))
    (hRecords : ∀ j < jobs, cache (descriptor+2*j) = ((t j).1.val : ℤ) ∧
      cache (descriptor+2*j+1) = ((t j).2.val : ℤ)) :
    Meets lim P entry d [operand,x.n,x.p,descriptor,support,side,output,bits,jobs,0,0,
        ((2^bits : ℕ) : ℤ),powers] cache (walshLeftBatchTime jobs x.n bits) (fun _ out =>
        (∀ j < jobs, ∀ i : Fin (2^(layout j).outerBits),
          out (output+j*2^bits+i.val) =
            ∑ a, binaryWalsh a ((walshWordIndex (layout j).outerBits).symm i) *
              (layout j).left μ (h j) a) ∧
        SameOutside3 cache out output (jobs*2^bits) support x.n powers bits) := by
  let value (j i : ℕ) : ℤ := if hi : i < 2^(layout j).outerBits then
    ∑ a, binaryWalsh a ((walshWordIndex (layout j).outerBits).symm ⟨i,hi⟩) *
      (layout j).left μ (h j) a else 0
  have hLoad (j : ℕ) (hj : j < jobs) :
      cache (descriptor+2*j) = ((t j).1.val : ℤ) ∧
      cache (descriptor+2*j+1) = ((t j).2.val : ℤ) ∧ (t j).1.val < x.n ∧ (t j).2.val < x.p := by
    obtain ⟨h₁,h₂⟩ := hRecords j hj
    exact ⟨h₁,h₂,Finset.mem_range.mp (Finset.mem_filter.mp (t j).1.property).1,ZMod.val_lt _⟩
  have hJob (j : ℕ) (hj : j < jobs) (mem : ℕ → ℤ)
      (hframe : SameOutside3 cache mem output (j*2^bits) support x.n powers bits) :
      Meets lim P pSingle (d+1)
        [operand,x.n,(t j).1.val,(t j).2.val,x.p,support,side,output+j*2^bits,bits,powers,((2^bits : ℕ) : ℤ)]
        mem (walshLeftEncoderTime x.n bits) (fun _ out =>
          (∀ i < 2^bits, out (output+j*2^bits+i) = value j i) ∧
          SameOutside3 mem out support x.n (output+j*2^bits) (2^bits) powers bits) := by
    obtain ⟨hb,hs⟩ := hGeometry j hj
    have hB : (j+1)*2^bits ≤ jobs*2^bits := Nat.mul_le_mul_right _ (by omega)
    have hJ : j*2^bits ≤ jobs*2^bits := Nat.mul_le_mul_right _ hj.le
    have hSpan : output+j*2^bits+2^bits ≤ output+jobs*2^bits := by
      rw [Nat.add_mul,Nat.one_mul] at hB
      omega
    have hArena : output+(j+1)*2^(layout j).outerBits ≤ lim.space := by rw [hb]; omega
    have hArenaApart : Apart support x.n (output+j*2^(layout j).outerBits) (2^(layout j).outerBits) := by
      rw [hb]
      unfold Apart at *
      omega
    have hSep : Apart (output+j*2^(layout j).outerBits) (2^(layout j).outerBits) powers (layout j).outerBits := by
      rw [hb]
      unfold Apart at *
      omega
    have hOpOut : Apart operand (x.n*x.n) output (j*2^(layout j).outerBits) := by
      rw [hb]
      unfold Apart at *
      omega
    have he := walshLeftBatch_job_meets (d := d+1) (job := j) (layout j) (h j) (t j) hSingle
      hRows hRow hSeed hEmit hEncode hFill hScatter hTransform hPow hLoop hStage hBlock hDepth hTwo hSpace
      (hMiddle j hj) (by simpa only [hs] using hside) hOperand hSupport hArena
      (by simpa only [hb] using hPowSpace) hArenaApart hOpSup hOpOut
      (by simpa only [hb] using hOpPow) hSep (by simpa only [hs] using hWord) hCache
      (by simpa only [hb] using hframe)
    simp only [hb,hs] at he
    refine he.mono le_rfl ?_
    rintro _ out ⟨hcoeff,hframe⟩
    refine ⟨?_,hframe⟩
    intro i hi
    have hi' : i < 2^(layout j).outerBits := by rwa [hb]
    have hval : value j i = _ := dif_pos hi'
    rw [hval]
    exact hcoeff ⟨i,hi'⟩
  have hnSquare : x.n ≤ x.n*x.n := by
    by_cases h : x.n = 0
    · simp [h]
    · simpa using Nat.mul_le_mul_right x.n (show 1 ≤ x.n by omega)
  refine (walshLeftBatch_meets (fun j => (t j).1.val) (fun j => (t j).2.val) value hEntry
    (by omega) hSpace hTwo hPatch (by omega) (by omega) (by omega) (by omega)
    hDesc hDst hSupport hPowSpace hDescDst hDescSup hDescPow hDstSup hDstPow hLoad hJob).mono le_rfl ?_
  rintro _ out ⟨hcoeff,hframe⟩
  refine ⟨?_,hframe⟩
  intro j hj i
  have hi : i.val < 2^bits := (hGeometry j hj).1 ▸ i.isLt
  rw [hcoeff j hj _ hi]
  exact dif_pos i.isLt

end APSPResearch

end

/-! ### merged from `OracleWalshUnitScheduleVolume` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2 APSP.PriceCertificate

/-- Every vertex/residue job decodes through the new packed shape to its
original address in the block selected by the native schedule. -/
theorem oracleWalshUnitNativeJob_decodes {x : OracleInst} [NeZero x.p]
    (hs : 0 < x.s) (hp : 0 < x.p) (job : OracleWalshNativeJob x) :
    let layout := oracleUnitPackedLayout x (oracleWalshNativeIndex x job.1) hp
    let t : FullFoldWalshRequest.blockIndices x (oracleWalshNativeIndex x job.1) × ZMod x.p :=
      (⟨job.1.val, oracleWalshNativeBlock hs job.1⟩, job.2)
    layout.middleDecode (layout.middleEmbed t) = some t := by
  intro layout t
  exact (decodeWalshAddress_correct _ _ layout.middleFits t _).2 rfl

/-- Every native job has the same packed outer width, including jobs in the
truncated final block. -/
theorem oracleWalshUnitNativeVolume_eq (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) :
    (∑ job : OracleWalshNativeJob x,
      2^(oracleUnitPackedLayout x (oracleWalshNativeIndex x job.1) hp).outerBits) =
    x.n*x.p*2^(oracleUnitPackedLayout x 0 hp).outerBits := by
  change (∑ _job : OracleWalshNativeJob x, 2^(oracleUnitPackedLayout x 0 hp).outerBits) = _
  simp [OracleWalshNativeJob, Fintype.card_prod, ZMod.card]

/-- The power-of-two packing for the actual trial modulus admits the same
native jobs and the same two per-trial exponent charges. Its modular
invertibility is used by the encoder, while its size bounds suffice here. -/
theorem oracleWalshUnitBatchFuel_witness (cutoff gapBits : ℕ)
    (hcutoff : 2 ≤ cutoff) (hgap : 1 ≤ gapBits) :
    ∃ K N : ℝ, 0 ≤ K ∧ ∀ (x : OracleInst) (hp : 0 < x.p) (factors : List ℕ),
      1 ≤ x.n → N ≤ x.n → 0 < x.s →
      x.p ≤ factors.prod → factors.length ≤ fullFoldWitnessPrimeRounds →
      (∀ q ∈ factors, q ∈ foldedPrimePoolList
        (foldedPrimePoolStart cutoff gapBits (fullFoldWitnessBlock x.n) fullFoldWitnessPrimeRounds)) →
      let layout := oracleUnitPackedLayout x 0 hp
      let phase := fullFoldWitnessBlockExponent * (factors.length : ℝ) / fullFoldWitnessPrimeRounds
      let rate := 3-(savedFullFoldPhaseSavings phase).get
        ⟨7, by simp [savedFullFoldPhaseSavings]⟩-
        fullFoldWitnessBlockExponent/fullFoldWitnessPrimeRounds
      (walshLeftBatchTime (x.n*x.p) x.n layout.outerBits : ℝ) ≤
        K*(x.n : ℝ)^rate ∧
      (walshRightBatchTime (x.n*x.p) x.n x.p layout.outerBits : ℝ) ≤ (4*K)*(x.n : ℝ)^rate := by
  obtain ⟨K, N, hK, hbudget⟩ := oracleWalshNativeBatchFuel_of_packedSide cutoff gapBits hcutoff hgap
  refine ⟨K, N, hK, ?_⟩
  intro x hp factors hn hN hs hprod hlen hpool layout phase rate
  have hbound := oracleUnitSide_bounds hp
  have hvolume := oracleUnitPackedLayout_volume (x := x) (index := 0) (by omega) hs hp
  have hpad : 2^layout.outerBits ≤ 2*(x.n*layout.side) := by
    rw [← Nat.mul_assoc]
    exact hvolume.1.le
  exact hbudget x.n x.p layout.side layout.outerBits factors hn hN hp layout.sidePos
    hbound.2.1 layout.squareFits layout.outerFits hpad hprod hlen hpool

end APSPResearch

end

/-! ### merged from `OracleWalshNativeRightBatch` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2

/-- The native block generator returns the job count directly into the
right batch's ABI. No descriptor entries or job count are passed by the caller. -/
def walshNativeRightBatchBody (pPrepare pBatch : ℕ) : Stmt :=
  .call pPrepare [v 0,v 1,v 2,v 3,v 4] 14 ;;
  .call pBatch [v 5,v 2,v 4,v 0,v 6,v 7,v 8,v 9,v 14,k 0,k 0,v 13,v 10,k 0,v 11,v 12] 0

set_option maxHeartbeats 1000000 in
theorem walshNativeRightBatch_meets
    {x : OracleInst} [NeZero x.p] {block : ℕ}
    (layout : OraclePackedLayout x (block*(x.n*x.n)))
    {lim : Limits} {P : Program} {d entry pPrepare pDesc pBatch dst cache support output powers fr : ℕ}
    {μ : ℕ → ℤ} (inverse : ℤ) (Q : ℤ → (ℕ → ℤ) → Prop)
    (hEntry : P[entry]? = some (walshNativeRightBatchBody pPrepare pBatch))
    (hPrepare : P[pPrepare]? = some (walshMiddleNativeBlockBody pDesc))
    (hDesc : P[pDesc]? = some walshMiddleDescriptorsBody)
    (hDepth : d+1 < lim.depth)
    (hN : 0 < x.n) (hLive : block*x.s ≤ x.n)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hTwo : (2 : ℤ) ≤ lim.word)
    (hNW : (x.n : ℤ) ≤ lim.word) (hSW : (x.s : ℤ) ≤ lim.word)
    (hPW : (x.p : ℤ) ≤ lim.word) (hBW : (block : ℤ) ≤ lim.word)
    (_hCacheW : (cache : ℤ) ≤ lim.word) (_hSupportW : (support : ℤ) ≤ lim.word)
    (_hSideW : (layout.side : ℤ) ≤ lim.word) (_hOutputW : (output : ℤ) ≤ lim.word)
    (_hPowersW : (powers : ℤ) ≤ lim.word) (_hFrW : (fr : ℤ) ≤ lim.word)
    (_hBitsW : (layout.outerBits : ℤ) ≤ lim.word)
    (_hStrideW : ((2^layout.outerBits : ℕ) : ℤ) ≤ lim.word) (_hInverseW : |inverse| ≤ lim.word)
    (hFit : dst+2*(walshMiddleBlockVertices x (block*(x.n*x.n))*x.p) ≤ lim.space)
    (hBatch :
      let vertices := walshMiddleBlockVertices x (block*(x.n*x.n))
      let jobs := vertices*x.p
      ∀ mem, SameOutside μ mem dst (2*jobs) →
        (∀ j : Fin jobs,
          let job := (OraclePackedLayout.middleRank (x := x) (index := block*(x.n*x.n))).symm j
          mem (dst+2*j.val) = (job.1.val : ℤ) ∧ mem (dst+2*j.val+1) = (job.2.val : ℤ) ∧
          layout.middleDecode (layout.middleEmbed job) = some job) →
        Meets lim P pBatch (d+1) [cache,x.n,x.p,dst,support,layout.side,output,layout.outerBits,
          jobs,0,0,((2^layout.outerBits : ℕ) : ℤ),powers,0,inverse,fr] mem
          (walshRightBatchTime jobs x.n x.p layout.outerBits) Q) :
    let vertices := walshMiddleBlockVertices x (block*(x.n*x.n))
    Meets lim P entry d [dst,block,x.n,x.s,x.p,cache,support,layout.side,output,layout.outerBits,
      powers,inverse,fr,((2^layout.outerBits : ℕ) : ℤ)] μ
      (walshMiddleDescriptorsTime vertices x.p+45+
        walshRightBatchTime (vertices*x.p) x.n x.p layout.outerBits+40) Q := by
  dsimp only
  let vertices := walshMiddleBlockVertices x (block*(x.n*x.n))
  let jobs := vertices*x.p
  have hJobsW : (jobs : ℤ) ≤ lim.word := by
    change dst+2*jobs ≤ lim.space at hFit
    omega
  apply Meets.of_body hEntry
  unfold walshNativeRightBatchBody
  refine Ends.callToThen
    (walshMiddleNativeBlock_meets layout hPrepare hDesc (by omega) hN hLive
      hSpace hTwo hNW hSW hPW hBW hFit) ?_ ?_ (by omega) ?_
  · rintro ret mem ⟨hrt,hRows,hFrame⟩
    change ret = (jobs : ℤ) at hrt
    subst ret
    exact Ends.callTo (hBatch mem hFrame hRows) (fun _ _ h => h)
      (by light_side [jobs,vertices]) (by omega) (by light_time)
  · light_side
  · light_time

set_option maxHeartbeats 1400000 in
/-- The native right path builds the exact descriptor table and evaluates
all authenticated right coefficients of that block. -/
theorem walshNativeRightBatch_encoder_meets
    {x : OracleInst} [NeZero x.p] {block : ℕ}
    (layout : OraclePackedLayout x (block*(x.n*x.n)))
    {source μ : ℕ → ℤ} (inverse : ℤ) (unit : (ZMod x.p)ˣ)
    (hunit : (unit : ZMod x.p) = layout.side)
    (hinverse : (inverse : ZMod x.p) = ((unit⁻¹ : (ZMod x.p)ˣ) : ZMod x.p))
    {lim : Limits} {P : Program} {d entry pPrepare pDesc pBatch pEncode pRows pRow pSeed pEmit pMod pDense pFill
      pScatter pTransform pPow pLoop pStage pBlock cache descriptor support output powers fr : ℕ}
    (hEntry : P[entry]? = some (walshNativeRightBatchBody pPrepare pBatch))
    (hPrepare : P[pPrepare]? = some (walshMiddleNativeBlockBody pDesc))
    (hDescEntry : P[pDesc]? = some walshMiddleDescriptorsBody)
    (hBatchEntry : P[pBatch]? = some (walshRightBatchBody pEncode))
    (hEncode : P[pEncode]? = some (oracleWalshRightEncodeBody pRows pDense))
    (hRows : P[pRows]? = some (oracleSparseRightRowsBody pRow))
    (hRow : P[pRow]? = some (oracleSparseRightSupportBody pSeed pEmit))
    (hSeed : P[pSeed]? = some (oracleSparseRightSeedBody pMod))
    (hEmit : P[pEmit]? = some oracleSparseDigitEmitBody)
    (hMod : P[pMod]? = some emodBody)
    (hDense : P[pDense]? = some (walshEncodeSupportBody pFill pScatter pTransform))
    (hFill : P[pFill]? = some fillBody)
    (hScatter : P[pScatter]? = some walshSupportScatterBody)
    (hTransform : P[pTransform]? = some (walshButterflyInitBody pPow pLoop))
    (hPow : P[pPow]? = some powTableBody)
    (hLoop : P[pLoop]? = some (walshButterflyLoopBody pStage))
    (hStage : P[pStage]? = some (walshButterflyStageBody pBlock))
    (hBlock : P[pBlock]? = some walshButterflyBlockBody)
    (hDepth : d+6 < lim.depth) (hTwo : (2 : ℤ) ≤ lim.word)
    (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hModPre : Emod.Pre lim x.p (x.p*x.p) fr)
    (hSide : layout.side ≤ x.p)
    (hCache : cache+x.n*x.n ≤ fr) (hSupport : support+x.n ≤ fr) (hFr : fr ≤ lim.space)
    (hS : 0 < x.s) (hLive : block*x.s < x.n)
    (hBW : (block : ℤ) ≤ lim.word) (hSW : (x.s : ℤ) ≤ lim.word)
    (hDesc : descriptor+2*(walshMiddleBlockVertices x (block*(x.n*x.n))*x.p) ≤ fr) (hDst : output+(walshMiddleBlockVertices x (block*(x.n*x.n))*x.p)*2^layout.outerBits ≤ fr)
    (hPowers : powers+layout.outerBits ≤ fr)
    (hDescDst : Apart descriptor (2*(walshMiddleBlockVertices x (block*(x.n*x.n))*x.p)) output ((walshMiddleBlockVertices x (block*(x.n*x.n))*x.p)*2^layout.outerBits))
    (hDescSupport : Apart descriptor (2*(walshMiddleBlockVertices x (block*(x.n*x.n))*x.p)) support x.n)
    (hDescPowers : Apart descriptor (2*(walshMiddleBlockVertices x (block*(x.n*x.n))*x.p)) powers layout.outerBits)
    (hDstSupport : Apart output ((walshMiddleBlockVertices x (block*(x.n*x.n))*x.p)*2^layout.outerBits) support x.n)
    (hDstPowers : Apart output ((walshMiddleBlockVertices x (block*(x.n*x.n))*x.p)*2^layout.outerBits) powers layout.outerBits)
    (hCacheDst : Apart cache (x.n*x.n) output ((walshMiddleBlockVertices x (block*(x.n*x.n))*x.p)*2^layout.outerBits))
    (hCacheDesc : Apart cache (x.n*x.n) descriptor (2*(walshMiddleBlockVertices x (block*(x.n*x.n))*x.p)))
    (hCacheSupport : Apart cache (x.n*x.n) support x.n)
    (hCachePowers : Apart cache (x.n*x.n) powers layout.outerBits)
    (hStride : ((2^layout.outerBits : ℕ) : ℤ) ≤ lim.word)
    (hWord : ((x.n*layout.side+x.p : ℕ) : ℤ) ≤ lim.word)
    (hInverseFit : 0 ≤ inverse ∧ inverse < (x.p : ℤ))
    (hCacheValues : ∀ k < x.n*x.n, μ (cache+k) = (-source (x.ac+k)) % (x.p : ℤ)) :
    let idx := block*(x.n*x.n)
    let vertices := walshMiddleBlockVertices x idx
    let jobs := vertices*x.p
    Meets lim P entry d [descriptor,block,x.n,x.s,x.p,cache,support,layout.side,output,
      layout.outerBits,powers,inverse,fr,((2^layout.outerBits : ℕ) : ℤ)] μ
      (walshMiddleDescriptorsTime vertices x.p+45+walshRightBatchTime jobs x.n x.p layout.outerBits+40)
      (fun _ mem =>
        (∀ j : Fin jobs, ∀ freq, mem (output+j.val*2^layout.outerBits+(walshWordIndex layout.outerBits freq).val) =
          ∑ a, binaryWalsh a freq * layout.right source
            (layout.middleEmbed ((OraclePackedLayout.middleRank (x := x) (index := idx)).symm j)) a) ∧
        (∀ i < fr, Outside descriptor (2*jobs) i → Outside output (jobs*2^layout.outerBits) i →
          Outside support x.n i → Outside powers layout.outerBits i → mem i = μ i)) := by
  classical
  dsimp only
  let idx := block*(x.n*x.n)
  let vertices := walshMiddleBlockVertices x idx
  let jobs := vertices*x.p
  have hN : 0 < x.n := by omega
  have hStart : walshMiddleBlockStart x idx = block*x.s := by
    unfold walshMiddleBlockStart idx
    rw [Nat.mul_div_cancel _ (Nat.mul_pos hN hN)]
  have hJobsPos : 0 < jobs := by
    unfold jobs vertices walshMiddleBlockVertices
    rw [hStart]
    exact Nat.mul_pos (lt_min hS (by omega)) (NeZero.pos x.p)
  let job (j : ℕ) := (OraclePackedLayout.middleRank (x := x) (index := idx)).symm
    (if hj : j < jobs then ⟨j,hj⟩ else ⟨0,hJobsPos⟩)
  have hJob (j : Fin jobs) :
      job j.val = (OraclePackedLayout.middleRank (x := x) (index := idx)).symm j := by
    simp only [job,j.isLt,dif_pos]
    cases j; rfl
  have hNWord : (x.n : ℤ) ≤ lim.word := by
    have hn := Nat.le_mul_of_pos_right x.n layout.sidePos
    omega
  have hPWord : (x.p : ℤ) ≤ lim.word := by omega
  have hSideW : (layout.side : ℤ) ≤ lim.word := by omega
  have hBitsW : (layout.outerBits : ℤ) ≤ lim.word := by omega
  have hInvW : |inverse| ≤ lim.word := by rw [abs_of_nonneg hInverseFit.1]; omega
  refine walshNativeRightBatch_meets (pBatch := pBatch) layout inverse _ hEntry hPrepare hDescEntry
    (by omega) hN hLive.le hSpace hTwo hNWord hSW hPWord hBW (by omega) (by omega)
    hSideW (by omega) (by omega) (by omega) hBitsW hStride hInvW (by omega) ?_
  dsimp only
  intro mem hFrame hLoaded
  have hRows' (j : ℕ) (hj : j < jobs) :
      mem (descriptor+2*j) = ((job j).1.val : ℤ) ∧
      mem (descriptor+2*j+1) = ((job j).2.val : ℤ) ∧
      layout.middleDecode (layout.middleEmbed (job j)) = some (job j) := by
    simpa only [hJob (⟨j,hj⟩ : Fin jobs)] using hLoaded ⟨j,hj⟩
  have hCacheRead (k : ℕ) (hk : k < x.n*x.n) :
      mem (cache+k) = (-source (x.ac+k)) % (x.p : ℤ) := by
    rw [hFrame _ (by unfold Outside Apart at *; omega)]
    exact hCacheValues k hk
  refine (walshRightBatch_encoder_meets layout (fun j => layout.middleEmbed (job j)) job inverse
    unit hunit hinverse hBatchEntry hEncode hRows hRow hSeed hEmit hMod hDense hFill hScatter
    hTransform hPow hLoop hStage hBlock (by omega) hTwo hSpace hModPre hSide hCache hSupport hFr
    hDesc hDst hPowers hDescDst hDescSupport hDescPowers hDstSupport hDstPowers hCacheDst
    hCacheSupport hCachePowers hStride hWord hInverseFit hRows' hCacheRead).mono le_rfl ?_
  rintro _ out ⟨hVal,hKeep⟩
  refine ⟨fun j freq => ?_,?_⟩
  · simpa only [hJob j] using hVal j.val j.isLt freq
  · intro i hi hDescOut hDstOut hSuppOut hPowOut
    exact (hKeep i hi hDstOut hSuppOut hPowOut).trans (hFrame i hDescOut)

end APSPResearch

end

/-! ### merged from `OracleWalshUnitRightBatch` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2

/-- Prepare the inverse's quotient powers, compute the native inverse word,
and pass it to the native right batch in its unchanged ABI. Local eleven
holds the exponent on entry. Locals fourteen and fifteen are the inverse's
power table base and length. -/
def walshUnitRightBatchBody (pPow pInverse pNative : ℕ) : Stmt :=
  .call pPow [v 14,v 15,k 2] 16 ;;
  .call pInverse [v 4,v 11,v 12,v 14,v 15] 16 ;;
  .call pNative [v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8,v 9,v 10,v 16,v 12,v 13] 0

def walshUnitRightBatchTime (p exponent invBits nativeTime : ℕ) : ℕ :=
  powTableTime invBits+oraclePowTwoInverseTime p exponent invBits+nativeTime+65

/-- Call the native batch with an authenticated inverse for its actual
power-of-two digit side. The inverse powers table is the only preparation
write below the shared scratch pointer. -/
theorem walshUnitRightBatch_meets
    {x : OracleInst} {block : ℕ} (hp : 0 < x.p) (hOdd : Odd x.p) (hpOne : 1 < x.p)
    {lim : Limits} {P : Program}
    {d entry pPow pInverse pHalf pMod pQuot pNative descriptor cache support output powers fr
      invPowers invBits nativeTime : ℕ}
    {μ : ℕ → ℤ} (Q : ℤ → (ℕ → ℤ) → Prop)
    (he : P[entry]? = some (walshUnitRightBatchBody pPow pInverse pNative))
    (hpowEntry : P[pPow]? = some powTableBody)
    (hinvEntry : P[pInverse]? = some (oraclePowTwoInverseBody pHalf))
    (hhalf : P[pHalf]? = some (oracleOddHalfBody pMod pQuot))
    (hmodEntry : P[pMod]? = some emodBody) (hquotEntry : P[pQuot]? = some exactQuotientBody)
    (hdepth : d+2 < lim.depth)
    (hmod : Emod.Pre lim 2 x.p fr) (hregion : invPowers+invBits ≤ fr)
    (hfit : x.p ≤ 2^invBits) (hword : (2 : ℤ)*(2 : ℤ)^invBits ≤ lim.word)
    (hexponent : (Nat.clog 4 x.p : ℤ) ≤ lim.word)
    (_hblock : (block : ℤ) ≤ lim.word)
    (_hn : (x.n : ℤ) ≤ lim.word) (_hs : (x.s : ℤ) ≤ lim.word)
    (_hd : descriptor ≤ lim.space) (_hc : cache ≤ lim.space)
    (_hsup : support ≤ lim.space) (_hout : output ≤ lim.space) (_hpow : powers ≤ lim.space)
    (_hbits : ((oracleUnitPackedLayout x (block*(x.n*x.n)) hp).outerBits : ℤ) ≤ lim.word)
    (_hstride : ((2^(oracleUnitPackedLayout x (block*(x.n*x.n)) hp).outerBits : ℕ) : ℤ) ≤ lim.word)
    (hNative :
      let layout := oracleUnitPackedLayout x (block*(x.n*x.n)) hp
      ∀ (inverse : ℤ) (mem : ℕ → ℤ) (unit : (ZMod x.p)ˣ),
        (unit : ZMod x.p) = layout.side →
        (inverse : ZMod x.p) = ((unit⁻¹ : (ZMod x.p)ˣ) : ZMod x.p) →
        (0 ≤ inverse ∧ inverse < (x.p : ℤ)) →
        KeptBut μ mem fr invPowers invBits →
        Meets lim P pNative (d+1)
          [descriptor,block,x.n,x.s,x.p,cache,support,layout.side,output,layout.outerBits,
            powers,inverse,fr,((2^layout.outerBits : ℕ) : ℤ)] mem nativeTime Q) :
    let layout := oracleUnitPackedLayout x (block*(x.n*x.n)) hp
    let exponent := Nat.clog 4 x.p
    Meets lim P entry d [descriptor,block,x.n,x.s,x.p,cache,support,layout.side,output,
        layout.outerBits,powers,exponent,fr,((2^layout.outerBits : ℕ) : ℤ),invPowers,invBits] μ
      (walshUnitRightBatchTime x.p exponent invBits nativeTime) Q := by
  dsimp only
  apply Meets.of_body he
  let layout := oracleUnitPackedLayout x (block*(x.n*x.n)) hp
  let exponent := Nat.clog 4 x.p
  have hspace := hmod.space
  have hfree := hmod.free
  have hup := hmod.word
  have hpowers (j : ℕ) (hj : j ≤ invBits) : ((2^j : ℕ) : ℤ) ≤ lim.word := by
    have hp := Nat.pow_le_pow_right (by decide : 0 < 2) hj
    have hW : ((2^invBits : ℕ) : ℤ) ≤ lim.word := by
      push_cast
      have := show (0 : ℤ) ≤ (2 : ℤ)^invBits by positivity
      omega
    exact (by exact_mod_cast hp : ((2^j : ℕ) : ℤ) ≤ ((2^invBits : ℕ) : ℤ)).trans hW
  have hside : (layout.side : ℤ) ≤ lim.word := by
    have hs := (oracleUnitSide_bounds hp).2.1
    change layout.side ≤ x.p at hs
    omega
  have hPow := powTable_meets (d := d+1) (μ := μ) (dst := invPowers) (L := invBits)
    hpowEntry hspace (by omega) hpowers
  unfold walshUnitRightBatchBody walshUnitRightBatchTime
  light_call hPow using layout,exponent with ret mem hpost
  obtain ⟨hTable,hFrame⟩ := hpost
  have hInv := oraclePowTwoInverse_meets (d := d+1) (μ := mem) (exponent := exponent)
    hinvEntry hhalf hmodEntry hquotEntry hdepth hmod hOdd hpOne hTable hregion hfit hword hexponent
  light_call hInv using layout,exponent with inverse out hpost
  obtain ⟨hNonneg,hReduced,hProduct,hKept⟩ := hpost
  obtain ⟨unit,hUnit,hInverse⟩ := oracleUnitSide_runtime_unit hProduct
  have hPreserved : KeptBut μ out fr invPowers invBits := by
    rintro k ⟨hk,ho⟩
    exact (hKept k hk).trans (hFrame k ho)
  have hN := hNative inverse out unit hUnit hInverse ⟨hNonneg,hReduced⟩ hPreserved
  exact Ends.callTo hN (fun _ _ h => h) (by light_side [layout,exponent]) (by omega) (by light_time [exponent])

set_option maxHeartbeats 1500000 in
theorem walshUnitRightBatch_encoder_meets
    {x : OracleInst} [NeZero x.p] {block : ℕ}
    (hp : 0 < x.p) (hOdd : Odd x.p) (hpOne : 1 < x.p)
    {source μ : ℕ → ℤ}
    {lim : Limits} {P : Program} {d entry pPrepare pDesc pBatch pEncode pRows pRow pSeed pEmit pMod pDense pFill
      pScatter pTransform pPow pLoop pStage pBlock cache descriptor support output powers fr
      pInitPow pInverse pHalf pQuot pNative invPowers invBits : ℕ}
    (hEntry : P[entry]? = some (walshUnitRightBatchBody pInitPow pInverse pNative))
    (hNative : P[pNative]? = some (walshNativeRightBatchBody pPrepare pBatch))
    (hInvPow : P[pInitPow]? = some powTableBody)
    (hInverse : P[pInverse]? = some (oraclePowTwoInverseBody pHalf))
    (hHalf : P[pHalf]? = some (oracleOddHalfBody pMod pQuot))
    (hQuot : P[pQuot]? = some exactQuotientBody)
    (hHalfPre : Emod.Pre lim 2 x.p fr) (hInvRegion : invPowers+invBits ≤ fr)
    (hInvFit : x.p ≤ 2^invBits) (hInvWord : (2 : ℤ)*(2 : ℤ)^invBits ≤ lim.word)
    (hExpWord : (Nat.clog 4 x.p : ℤ) ≤ lim.word)
    (hInvCache : Apart cache (x.n*x.n) invPowers invBits)
    (hPrepare : P[pPrepare]? = some (walshMiddleNativeBlockBody pDesc))
    (hDescEntry : P[pDesc]? = some walshMiddleDescriptorsBody)
    (hBatchEntry : P[pBatch]? = some (walshRightBatchBody pEncode))
    (hEncode : P[pEncode]? = some (oracleWalshRightEncodeBody pRows pDense))
    (hRows : P[pRows]? = some (oracleSparseRightRowsBody pRow))
    (hRow : P[pRow]? = some (oracleSparseRightSupportBody pSeed pEmit))
    (hSeed : P[pSeed]? = some (oracleSparseRightSeedBody pMod))
    (hEmit : P[pEmit]? = some oracleSparseDigitEmitBody)
    (hMod : P[pMod]? = some emodBody)
    (hDense : P[pDense]? = some (walshEncodeSupportBody pFill pScatter pTransform))
    (hFill : P[pFill]? = some fillBody)
    (hScatter : P[pScatter]? = some walshSupportScatterBody)
    (hTransform : P[pTransform]? = some (walshButterflyInitBody pPow pLoop))
    (hPow : P[pPow]? = some powTableBody)
    (hLoop : P[pLoop]? = some (walshButterflyLoopBody pStage))
    (hStage : P[pStage]? = some (walshButterflyStageBody pBlock))
    (hBlock : P[pBlock]? = some walshButterflyBlockBody)
    (hDepth : d+7 < lim.depth) (hTwo : (2 : ℤ) ≤ lim.word)
    (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hModPre : Emod.Pre lim x.p (x.p*x.p) fr)
    (hCache : cache+x.n*x.n ≤ fr) (hSupport : support+x.n ≤ fr) (hFr : fr ≤ lim.space)
    (hS : 0 < x.s) (hLive : block*x.s < x.n)
    (hBW : (block : ℤ) ≤ lim.word) (hSW : (x.s : ℤ) ≤ lim.word)
    (hDesc : descriptor+2*(walshMiddleBlockVertices x (block*(x.n*x.n))*x.p) ≤ fr) (hDst : output+(walshMiddleBlockVertices x (block*(x.n*x.n))*x.p)*2^(oracleUnitPackedLayout x (block*(x.n*x.n)) hp).outerBits ≤ fr)
    (hPowers : powers+(oracleUnitPackedLayout x (block*(x.n*x.n)) hp).outerBits ≤ fr)
    (hDescDst : Apart descriptor (2*(walshMiddleBlockVertices x (block*(x.n*x.n))*x.p)) output ((walshMiddleBlockVertices x (block*(x.n*x.n))*x.p)*2^(oracleUnitPackedLayout x (block*(x.n*x.n)) hp).outerBits))
    (hDescSupport : Apart descriptor (2*(walshMiddleBlockVertices x (block*(x.n*x.n))*x.p)) support x.n)
    (hDescPowers : Apart descriptor (2*(walshMiddleBlockVertices x (block*(x.n*x.n))*x.p)) powers (oracleUnitPackedLayout x (block*(x.n*x.n)) hp).outerBits)
    (hDstSupport : Apart output ((walshMiddleBlockVertices x (block*(x.n*x.n))*x.p)*2^(oracleUnitPackedLayout x (block*(x.n*x.n)) hp).outerBits) support x.n)
    (hDstPowers : Apart output ((walshMiddleBlockVertices x (block*(x.n*x.n))*x.p)*2^(oracleUnitPackedLayout x (block*(x.n*x.n)) hp).outerBits) powers (oracleUnitPackedLayout x (block*(x.n*x.n)) hp).outerBits)
    (hCacheDst : Apart cache (x.n*x.n) output ((walshMiddleBlockVertices x (block*(x.n*x.n))*x.p)*2^(oracleUnitPackedLayout x (block*(x.n*x.n)) hp).outerBits))
    (hCacheDesc : Apart cache (x.n*x.n) descriptor (2*(walshMiddleBlockVertices x (block*(x.n*x.n))*x.p)))
    (hCacheSupport : Apart cache (x.n*x.n) support x.n)
    (hCachePowers : Apart cache (x.n*x.n) powers (oracleUnitPackedLayout x (block*(x.n*x.n)) hp).outerBits)
    (hStride : ((2^(oracleUnitPackedLayout x (block*(x.n*x.n)) hp).outerBits : ℕ) : ℤ) ≤ lim.word)
    (hWord : ((x.n*(oracleUnitPackedLayout x (block*(x.n*x.n)) hp).side+x.p : ℕ) : ℤ) ≤ lim.word)
    (hCacheValues : ∀ k < x.n*x.n, μ (cache+k) = (-source (x.ac+k)) % (x.p : ℤ)) :
    let layout := oracleUnitPackedLayout x (block*(x.n*x.n)) hp
    let idx := block*(x.n*x.n)
    let vertices := walshMiddleBlockVertices x idx
    let jobs := vertices*x.p
    Meets lim P entry d [descriptor,block,x.n,x.s,x.p,cache,support,(oracleUnitPackedLayout x (block*(x.n*x.n)) hp).side,output,
      (oracleUnitPackedLayout x (block*(x.n*x.n)) hp).outerBits,powers,Nat.clog 4 x.p,fr,((2^layout.outerBits : ℕ) : ℤ),invPowers,invBits] μ
      (walshUnitRightBatchTime x.p (Nat.clog 4 x.p) invBits
        (walshMiddleDescriptorsTime vertices x.p+45+walshRightBatchTime jobs x.n x.p layout.outerBits+40))
      (fun _ mem =>
        (∀ j : Fin jobs, ∀ freq, mem (output+j.val*2^(oracleUnitPackedLayout x (block*(x.n*x.n)) hp).outerBits+(walshWordIndex (oracleUnitPackedLayout x (block*(x.n*x.n)) hp).outerBits freq).val) =
          ∑ a, binaryWalsh a freq * layout.right source
            (layout.middleEmbed ((OraclePackedLayout.middleRank (x := x) (index := idx)).symm j)) a) ∧
        (∀ i < fr, Outside descriptor (2*jobs) i → Outside output (jobs*2^(oracleUnitPackedLayout x (block*(x.n*x.n)) hp).outerBits) i →
          Outside support x.n i → Outside powers layout.outerBits i → Outside invPowers invBits i → mem i = μ i)) := by
  dsimp only
  let layout := oracleUnitPackedLayout x (block*(x.n*x.n)) hp
  let bits := layout.outerBits
  have hSide : layout.side ≤ x.p := (oracleUnitSide_bounds hp).2.1
  have hn : (x.n : ℤ) ≤ lim.word := by
    have hnSide := Nat.le_mul_of_pos_right x.n layout.sidePos
    change ((x.n*layout.side+x.p : ℕ) : ℤ) ≤ lim.word at hWord
    omega
  refine walshUnitRightBatch_meets hp hOdd hpOne _ hEntry hInvPow hInverse hHalf hMod hQuot
    (by omega) hHalfPre hInvRegion hInvFit hInvWord hExpWord hBW hn hSW (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) hStride ?_
  dsimp only
  intro inverse mem unit hunit hi hfit hFrame
  have hRead (k : ℕ) (hk : k < x.n*x.n) : mem (cache+k) = (-source (x.ac+k)) % (x.p : ℤ) := by
    rw [hFrame _ ⟨by omega,by unfold Apart Outside at *; omega⟩]
    exact hCacheValues k hk
  refine (walshNativeRightBatch_encoder_meets layout inverse unit hunit hi
    hNative hPrepare hDescEntry hBatchEntry hEncode hRows hRow hSeed hEmit hMod hDense hFill
    hScatter hTransform hPow hLoop hStage hBlock hDepth hTwo hSpace hModPre hSide
    hCache hSupport hFr hS hLive hBW hSW hDesc hDst hPowers hDescDst hDescSupport hDescPowers
    hDstSupport hDstPowers hCacheDst hCacheDesc hCacheSupport hCachePowers hStride hWord hfit hRead).mono le_rfl ?_
  rintro _ out ⟨hVal,hKeep⟩
  refine ⟨hVal,?_⟩
  intro i hi hdesc hdst hs hpw hiP
  exact (hKeep i hi hdesc hdst hs hpw).trans (hFrame i ⟨hi,hiP⟩)

end APSPResearch

end

/-! ### merged from `OracleWalshNativeSetupBudget` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2 APSP.PriceCertificate
open scoped BigOperators

/-- Number of live blocks in the native schedule, counting the truncated
last block exactly once. -/
def walshNativeBlockCount (n s : ℕ) : ℕ := (n+s-1)/s

private theorem walshNativeBlockCount_bounds {n s : ℕ} (hs : 0 < s) :
    n ≤ walshNativeBlockCount n s * s ∧ walshNativeBlockCount n s ≤ n := by
  unfold walshNativeBlockCount
  have hrem := Nat.mod_lt (n+s-1) hs
  have he := Nat.mod_add_div (n+s-1) s
  rw [Nat.mul_comm s] at he
  constructor
  · omega
  · apply Nat.le_of_lt_succ
    apply (Nat.div_lt_iff_lt_mul hs).mpr
    rw [Nat.succ_mul]
    have hmul := Nat.le_mul_of_pos_right n hs
    omega

private theorem sum_nativeBlockVertices_prefix (n s count : ℕ) :
    (∑ block ∈ Finset.range count, min s (n-block*s)) = n-(n-count*s) := by
  induction count with
  | zero => simp
  | succ count ih =>
    rw [Finset.sum_range_succ, ih, Nat.succ_mul]
    have hsub : n-(count*s+s) = (n-count*s)-s := by omega
    rw [hsub]
    omega

/-- The exact sum of native vertices over all runtime block descriptor
calls is n, so all batches together have exactly n·p jobs per side. -/
theorem walshNativeBlockVertices_sum (x : OracleInst) (hn : 0 < x.n) (hs : 0 < x.s) :
    (∑ block ∈ Finset.range (walshNativeBlockCount x.n x.s),
      walshMiddleBlockVertices x (block*(x.n*x.n))) = x.n := by
  have hnn := Nat.mul_pos hn hn
  have he (block : ℕ) : block*(x.n*x.n)/(x.n*x.n) = block := by
    exact Nat.mul_div_cancel _ hnn
  simp only [walshMiddleBlockVertices, walshMiddleBlockStart, he]
  rw [sum_nativeBlockVertices_prefix]
  have h := (walshNativeBlockCount_bounds (n := x.n) hs).1
  omega

/-- At most p bits suffice for the binary tables; a coarse quadratic
bound is enough for the one-time inverse, including both fixed calls. -/
theorem walshNativeInverseSetupTime_le {p : ℕ} (hp : 0 < p) :
    powTableTime (Nat.size p)+oraclePowTwoInverseTime p (Nat.clog 4 p) (Nat.size p)+65 ≤
      400*p^2 := by
  have hs : Nat.size p ≤ p := Nat.size_le.mpr (Nat.lt_two_pow_self (n := p))
  have hl : Nat.log 2 (p+1) ≤ p := by
    have hh := Nat.log_mono_right (b := 2) (Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := p)))
    rwa [Nat.log_pow (by decide)] at hh
  have he : Nat.clog 4 p ≤ p := (Nat.clog_le_iff_le_pow (by decide)).mpr
    ((Nat.lt_two_pow_self (n := p)).le.trans (Nat.pow_le_pow_left (by decide) p))
  have hi : oracleOddHalfTime p (Nat.size p)+30 ≤ 72*p+171 := by
    unfold oracleOddHalfTime exactQuotientTime
    omega
  have hmul := Nat.mul_le_mul he hi
  have hcalc : p*(72*p+171) = 72*p^2+171*p := by ring
  rw [hcalc] at hmul
  have hp2 : p ≤ p^2 := by rw [pow_two]; exact Nat.le_mul_of_pos_right _ hp
  have hp' : 1 ≤ p^2 := by omega
  unfold powTableTime oraclePowTwoInverseTime
  omega


/-- Charge both independent descriptor preparations, their caller overhead
and the fixed startup of each block batch. The actual block job counts
sum to n·p. The allowance per side is 45 for the block descriptor wrapper
and 40 for the native descriptor-to-batch wrapper. -/
theorem walshNativeBlockEncoderFuel_le (x : OracleInst)
    (hn : 0 < x.n) (hs : 0 < x.s) (hp : 0 < x.p) (bits : ℕ) :
    (∑ block ∈ Finset.range (walshNativeBlockCount x.n x.s),
      let vertices := walshMiddleBlockVertices x (block*(x.n*x.n))
      2*(walshMiddleDescriptorsTime vertices x.p+85) +
        walshLeftBatchTime (vertices*x.p) x.n bits +
        walshRightBatchTime (vertices*x.p) x.n x.p bits) ≤
      walshLeftBatchTime (x.n*x.p) x.n bits +
        walshRightBatchTime (x.n*x.p) x.n x.p bits + 400*(x.n*x.p) := by
  let vs := fun block => walshMiddleBlockVertices x (block*(x.n*x.n))
  let C := walshLeftEncoderTime x.n bits+70 + (oracleWalshRightEncodeTime x.n x.p bits+70)
  let count := walshNativeBlockCount x.n x.s
  have hcount : count ≤ x.n := (walshNativeBlockCount_bounds hs).2
  have hsum : (∑ block ∈ Finset.range count, vs block) = x.n :=
    walshNativeBlockVertices_sum x hn hs
  have hnp : x.n ≤ x.n*x.p := Nat.le_mul_of_pos_right _ hp
  calc
    _ = ∑ block ∈ Finset.range count,
        (vs block*(x.p*C+110*x.p+40)+250) := by
      apply Finset.sum_congr rfl
      intro block _
      unfold walshMiddleDescriptorsTime walshLeftBatchTime walshRightBatchTime C
      ring
    _ = x.n*(x.p*C+110*x.p+40)+250*count := by
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, hsum]
      simp [Nat.mul_comm]
    _ ≤ _ := by
      unfold walshLeftBatchTime walshRightBatchTime C
      have hh : x.n*(x.p*(walshLeftEncoderTime x.n bits+70+
          (oracleWalshRightEncodeTime x.n x.p bits+70))+110*x.p+40) =
        x.n*x.p*(walshLeftEncoderTime x.n bits+70)+
          x.n*x.p*(oracleWalshRightEncodeTime x.n x.p bits+70)+110*(x.n*x.p)+40*x.n := by
        ring
      rw [hh]
      omega


/-- Complete native encoder block schedule, including both descriptor
generations, both executable batch calls and one inverse setup per trial. -/
def walshNativeUnitTrialEncoderFuel (x : OracleInst) (hp : 0 < x.p) : ℕ :=
  let bits := (oracleUnitPackedLayout x 0 hp).outerBits
  (∑ block ∈ Finset.range (walshNativeBlockCount x.n x.s),
    let vertices := walshMiddleBlockVertices x (block*(x.n*x.n))
    2*(walshMiddleDescriptorsTime vertices x.p+85) +
      walshLeftBatchTime (vertices*x.p) x.n bits +
      walshRightBatchTime (vertices*x.p) x.n x.p bits) +
    (powTableTime (Nat.size x.p) +
      oraclePowTwoInverseTime x.p (Nat.clog 4 x.p) (Nat.size x.p)+65)

/-- The native encoder setup and the per-block batch calls all fit the exact
saved high encoder budget, with the candidate-pool exponent reserved. -/
theorem walshNativeUnitTrialEncoderFuel_witness (cutoff gapBits : ℕ)
    (hcutoff : 2 ≤ cutoff) (hgap : 1 ≤ gapBits) :
    ∃ K N : ℝ, 0 ≤ K ∧ ∀ (x : OracleInst) (hp : 0 < x.p) (factors : List ℕ),
      1 ≤ x.n → N ≤ x.n → 0 < x.s →
      x.p ≤ factors.prod → factors.length ≤ fullFoldWitnessPrimeRounds →
      (∀ q ∈ factors, q ∈ foldedPrimePoolList
        (foldedPrimePoolStart cutoff gapBits (fullFoldWitnessBlock x.n) fullFoldWitnessPrimeRounds)) →
      let phase := fullFoldWitnessBlockExponent * (factors.length : ℝ) / fullFoldWitnessPrimeRounds
      let rate := 3-(savedFullFoldPhaseSavings phase).get
        ⟨7, by simp [savedFullFoldPhaseSavings]⟩-
        fullFoldWitnessBlockExponent/fullFoldWitnessPrimeRounds
      (walshNativeUnitTrialEncoderFuel x hp : ℝ) ≤ K*(x.n : ℝ)^rate := by
  obtain ⟨K, N, hK, hbudget⟩ := oracleWalshUnitBatchFuel_witness cutoff gapBits hcutoff hgap
  let A := (4*cutoff+144*gapBits : ℝ)^fullFoldWitnessPrimeRounds
  have hA : 0 ≤ A := by unfold A; positivity
  refine ⟨5*K+400*A+400*A^2, N, by positivity, ?_⟩
  intro x hp factors hn hlarge hs hprod hlen hpool phase rate
  let bits := (oracleUnitPackedLayout x 0 hp).outerBits
  obtain ⟨hleft, hright⟩ := hbudget x hp factors hn hlarge hs hprod hlen hpool
  have hnR : (1 : ℝ) ≤ x.n := by exact_mod_cast hn
  have hphase0 : 0 ≤ phase := by unfold phase fullFoldWitnessBlockExponent; positivity
  have hr := savedHighEncoder_volumeExponent hphase0
  have hr2 : (2 : ℝ) ≤ rate := by
    unfold rate
    norm_num [fullFoldWitnessBlockExponent, fullFoldWitnessPrimeRounds] at hr ⊢
    linarith only [hr]
  obtain ⟨hphase, hmod⟩ := oracleWalshWitnessModulus_fixedPrefactor hn hcutoff hgap factors hlen hpool
  have hphase1 : phase ≤ 1 := hphase.trans (by norm_num [fullFoldWitnessBlockExponent])
  have hp1 : (x.p : ℝ) ≤ A*(x.n : ℝ) := by
    calc
      _ ≤ (factors.prod : ℝ) := by exact_mod_cast hprod
      _ ≤ A*(x.n : ℝ)^phase := hmod
      _ ≤ _ := by
        have hmono := Real.rpow_le_rpow_of_exponent_le hnR hphase1
        exact mul_le_mul_of_nonneg_left (by simpa using hmono) hA
  have hpow : (x.n : ℝ)^2 ≤ (x.n : ℝ)^rate := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hnR (by exact_mod_cast hr2)
  have hExtra : 400*(x.n : ℝ)*x.p+400*(x.p : ℝ)^2 ≤
      (400*A+400*A^2)*(x.n : ℝ)^rate := by
    calc
      _ ≤ 400*(x.n : ℝ)*(A*(x.n : ℝ))+400*(A*(x.n : ℝ))^2 := by gcongr
      _ = (400*A+400*A^2)*(x.n : ℝ)^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hpow (by positivity)
  have hperBlock := walshNativeBlockEncoderFuel_le x (by omega) hs hp bits
  have hInverse := walshNativeInverseSetupTime_le hp
  have hsum : walshNativeUnitTrialEncoderFuel x hp ≤
      walshLeftBatchTime (x.n*x.p) x.n bits +
        walshRightBatchTime (x.n*x.p) x.n x.p bits + 400*(x.n*x.p)+400*x.p^2 :=
    Nat.add_le_add hperBlock hInverse
  have hReal : (walshNativeUnitTrialEncoderFuel x hp : ℝ) ≤
      (walshLeftBatchTime (x.n*x.p) x.n bits : ℝ) +
        (walshRightBatchTime (x.n*x.p) x.n x.p bits : ℝ) +
        (400*(x.n : ℝ)*x.p+400*(x.p : ℝ)^2) := by
    exact_mod_cast (by simpa only [Nat.mul_assoc, Nat.add_assoc] using hsum)
  refine hReal.trans ((add_le_add (add_le_add hleft hright) hExtra).trans_eq ?_)
  ring


/-- The same ledger can pay for the inverse wrapper at most once per
native block, should an implementation use that schedule. -/
theorem walshNativeInverseSetup_repeated_witness {x : OracleInst} {cutoff gapBits calls : ℕ}
    (hn : 1 ≤ x.n) (hp : 0 < x.p) (hcutoff : 2 ≤ cutoff) (hgap : 1 ≤ gapBits)
    (factors : List ℕ) (hprod : x.p ≤ factors.prod)
    (hlen : factors.length ≤ fullFoldWitnessPrimeRounds)
    (hpool : ∀ q ∈ factors, q ∈ foldedPrimePoolList
      (foldedPrimePoolStart cutoff gapBits (fullFoldWitnessBlock x.n) fullFoldWitnessPrimeRounds))
    (hcalls : calls ≤ x.n) :
    let phase := fullFoldWitnessBlockExponent * (factors.length : ℝ) / fullFoldWitnessPrimeRounds
    let A := (4*cutoff+144*gapBits : ℝ)^fullFoldWitnessPrimeRounds
    let rate := 3-(savedFullFoldPhaseSavings phase).get
      ⟨7, by simp [savedFullFoldPhaseSavings]⟩-
      fullFoldWitnessBlockExponent/fullFoldWitnessPrimeRounds
    ((calls*(powTableTime (Nat.size x.p) +
      oraclePowTwoInverseTime x.p (Nat.clog 4 x.p) (Nat.size x.p)+65) : ℕ) : ℝ) ≤
      400*A^2*(x.n : ℝ)^rate := by
  intro phase A rate
  have hnR : (1 : ℝ) ≤ x.n := by exact_mod_cast hn
  have hnPos : (0 : ℝ) < x.n := by linarith
  have hA : 0 ≤ A := by unfold A; positivity
  obtain ⟨hphase, hmod⟩ := oracleWalshWitnessModulus_fixedPrefactor hn hcutoff hgap factors hlen hpool
  have hphaseHalf : phase ≤ 1/2 :=
    hphase.trans (by norm_num [fullFoldWitnessBlockExponent])
  have hphase0 : 0 ≤ phase := by unfold phase fullFoldWitnessBlockExponent; positivity
  have hr := savedHighEncoder_volumeExponent hphase0
  have hr2 : (2 : ℝ) ≤ rate := by
    unfold rate
    norm_num [fullFoldWitnessBlockExponent, fullFoldWitnessPrimeRounds] at hr ⊢
    linarith only [hr]
  have hpR : (x.p : ℝ) ≤ A*(x.n : ℝ)^(1/2 : ℝ) := by
    calc
      _ ≤ (factors.prod : ℝ) := by exact_mod_cast hprod
      _ ≤ A*(x.n : ℝ)^phase := hmod
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hnR hphaseHalf) hA
  calc
    _ ≤ (calls : ℝ)*(400*(x.p : ℝ)^2) := by
      exact_mod_cast Nat.mul_le_mul_left calls (walshNativeInverseSetupTime_le hp)
    _ ≤ (x.n : ℝ)*(400*(A*(x.n : ℝ)^(1/2 : ℝ))^2) := by
      have hcallsR : (calls : ℝ) ≤ x.n := by exact_mod_cast hcalls
      gcongr
    _ = 400*A^2*(x.n : ℝ)^2 := by
      rw [mul_pow, ← Real.rpow_natCast ((x.n : ℝ)^(1/2 : ℝ)) 2, ← Real.rpow_mul hnPos.le]
      norm_num
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hnR (by exact_mod_cast hr2)


/-- The common maximum per-block proof budget. The job allowance includes
the batch's per-job bookkeeping. -/
def walshNativeBlockBudget (vertices p jobFuel : ℕ) : ℕ :=
  walshMiddleDescriptorsTime vertices p+45+(vertices*p*jobFuel+20)+40

theorem walshNativeBlockBudget_mono {vertices cap p jobFuel : ℕ} (h : vertices ≤ cap) :
    walshNativeBlockBudget vertices p jobFuel ≤ walshNativeBlockBudget cap p jobFuel := by
  unfold walshNativeBlockBudget walshMiddleDescriptorsTime
  gcongr

/-- For either encoder the actual native block call can use the common
budget at the maximum possible block size. -/
theorem walshMiddleBlockVertices_le_cap (x : OracleInst) (index : ℕ) :
    walshMiddleBlockVertices x index ≤ min x.s x.n :=
  min_le_min_left _ (Nat.sub_le _ _)

/-- Uniform block padding can at most double the number of charged
vertices. For an oversized block, cap by the actual vertex count. -/
theorem walshNativeBlockCount_mul_cap_le {n s : ℕ} (hn : 0 < n) (hs : 0 < s) :
    walshNativeBlockCount n s * min s n ≤ 2*n := by
  unfold walshNativeBlockCount
  by_cases h : s ≤ n
  · rw [min_eq_left h]
    have hh := Nat.div_mul_le_self (n+s-1) s
    omega
  · rw [min_eq_right (by omega)]
    have hb : (n+s-1)/s ≤ 1 := by
      apply Nat.le_of_lt_succ
      apply (Nat.div_lt_iff_lt_mul hs).mpr
      omega
    simpa using (Nat.mul_le_mul_right n hb).trans (by omega : 1*n ≤ 2*n)

/-- The outer controller's actual fixed-budget charge retains a factor two
on the batch work. Its additional descriptor and loop work is linear in
the unpadded number of vertex/residue pairs. -/
theorem walshNativeFixedBlockFuel_le {n s p : ℕ}
    (hn : 0 < n) (hs : 0 < s) (hp : 0 < p) (jobFuel : ℕ) :
    walshNativeBlockCount n s*(walshNativeBlockBudget (min s n) p jobFuel+80)+20 ≤
      2*(n*p*jobFuel+20)+355*(n*p) := by
  let count := walshNativeBlockCount n s
  let cap := min s n
  have hcap : count*cap ≤ 2*n := walshNativeBlockCount_mul_cap_le hn hs
  have hc : count ≤ n := (walshNativeBlockCount_bounds hs).2
  have hnP : n ≤ n*p := Nat.le_mul_of_pos_right _ hp
  have hmult := Nat.mul_le_mul_right (p*jobFuel+55*p+20) hcap
  have hexpand : (2*n)*(p*jobFuel+55*p+20) =
      2*(n*p*jobFuel)+110*(n*p)+40*n := by ring
  rw [hexpand] at hmult
  calc
    _ = (count*cap)*(p*jobFuel+55*p+20)+205*count+20 := by
      unfold walshNativeBlockBudget walshMiddleDescriptorsTime count cap
      ring
    _ ≤ _ := by omega


/-- The canonical quotient is a live, covering block count for the outer
controller. -/
theorem walshNativeBlockCount_live {n s : ℕ} (hs : 0 < s) :
    (∀ block < walshNativeBlockCount n s, block*s < n) ∧
      n ≤ walshNativeBlockCount n s*s := by
  refine ⟨?_, (walshNativeBlockCount_bounds hs).1⟩
  intro block hb
  have hmul := Nat.mul_le_mul_right s (Nat.succ_le_of_lt hb)
  rw [Nat.succ_mul] at hmul
  have hdiv := Nat.div_mul_le_self (n+s-1) s
  change (block*s+s ≤ (n+s-1)/s*s) at hmul
  omega

/-- Both fixed-budget outer controllers plus one inverse preparation.
The right term uses the certified inverse wrapper's exact budget. -/
def walshNativeFixedTrialEncoderFuel (x : OracleInst) (hp : 0 < x.p) : ℕ :=
  let bits := (oracleUnitPackedLayout x 0 hp).outerBits
  let cap := min x.s x.n
  let count := walshNativeBlockCount x.n x.s
  let left := walshNativeBlockBudget cap x.p (walshLeftEncoderTime x.n bits+70)
  let right := walshNativeBlockBudget cap x.p (oracleWalshRightEncodeTime x.n x.p bits+70)
  count*(left+80)+20 +
    walshUnitRightBatchTime x.p (Nat.clog 4 x.p) (Nat.size x.p) (count*(right+80)+20)

theorem walshNativeFixedTrialEncoderFuel_le (x : OracleInst)
    (hn : 0 < x.n) (hs : 0 < x.s) (hp : 0 < x.p) :
    let bits := (oracleUnitPackedLayout x 0 hp).outerBits
    walshNativeFixedTrialEncoderFuel x hp ≤
      2*walshLeftBatchTime (x.n*x.p) x.n bits +
      2*walshRightBatchTime (x.n*x.p) x.n x.p bits + 710*(x.n*x.p) +
      (powTableTime (Nat.size x.p) +
        oraclePowTwoInverseTime x.p (Nat.clog 4 x.p) (Nat.size x.p)+65) := by
  intro bits
  have hl := walshNativeFixedBlockFuel_le hn hs hp (walshLeftEncoderTime x.n bits+70)
  have hr := walshNativeFixedBlockFuel_le hn hs hp (oracleWalshRightEncodeTime x.n x.p bits+70)
  unfold walshNativeFixedTrialEncoderFuel walshUnitRightBatchTime
  simp only [walshLeftBatchTime, walshRightBatchTime]
  change walshNativeBlockCount x.n x.s *
      (walshNativeBlockBudget (min x.s x.n) x.p (walshLeftEncoderTime x.n bits+70)+80)+20 +
    (powTableTime (Nat.size x.p)+oraclePowTwoInverseTime x.p (Nat.clog 4 x.p) (Nat.size x.p)+
      (walshNativeBlockCount x.n x.s *
        (walshNativeBlockBudget (min x.s x.n) x.p (oracleWalshRightEncodeTime x.n x.p bits+70)+80)+20)+65) ≤ _
  omega

/-- Rounding every per-block proof budget to the same maximum still fits
the certified per-trial high-encoder rate, reserving the pool exponent. -/
theorem walshNativeFixedTrialEncoderFuel_witness (cutoff gapBits : ℕ)
    (hcutoff : 2 ≤ cutoff) (hgap : 1 ≤ gapBits) :
    ∃ K N : ℝ, 0 ≤ K ∧ ∀ (x : OracleInst) (hp : 0 < x.p) (factors : List ℕ),
      1 ≤ x.n → N ≤ x.n → 0 < x.s →
      x.p ≤ factors.prod → factors.length ≤ fullFoldWitnessPrimeRounds →
      (∀ q ∈ factors, q ∈ foldedPrimePoolList
        (foldedPrimePoolStart cutoff gapBits (fullFoldWitnessBlock x.n) fullFoldWitnessPrimeRounds)) →
      let phase := fullFoldWitnessBlockExponent * (factors.length : ℝ) / fullFoldWitnessPrimeRounds
      let rate := 3-(savedFullFoldPhaseSavings phase).get
        ⟨7, by simp [savedFullFoldPhaseSavings]⟩-
        fullFoldWitnessBlockExponent/fullFoldWitnessPrimeRounds
      (walshNativeFixedTrialEncoderFuel x hp : ℝ) ≤ K*(x.n : ℝ)^rate := by
  obtain ⟨K, N, hK, hbudget⟩ := oracleWalshUnitBatchFuel_witness cutoff gapBits hcutoff hgap
  let A := (4*cutoff+144*gapBits : ℝ)^fullFoldWitnessPrimeRounds
  have hA : 0 ≤ A := by unfold A; positivity
  refine ⟨10*K+710*A+400*A^2, N, by positivity, ?_⟩
  intro x hp factors hn hlarge hs hprod hlen hpool phase rate
  let bits := (oracleUnitPackedLayout x 0 hp).outerBits
  obtain ⟨hleft, hright⟩ := hbudget x hp factors hn hlarge hs hprod hlen hpool
  have hnR : (1 : ℝ) ≤ x.n := by exact_mod_cast hn
  have hr := savedHighEncoder_volumeExponent (phase := phase)
    (by unfold phase fullFoldWitnessBlockExponent; positivity)
  have hr2 : (2 : ℝ) ≤ rate := by
    unfold rate
    norm_num [fullFoldWitnessBlockExponent, fullFoldWitnessPrimeRounds] at hr ⊢
    linarith only [hr]
  obtain ⟨hphase, hmod⟩ := oracleWalshWitnessModulus_fixedPrefactor hn hcutoff hgap factors hlen hpool
  have hp1 : (x.p : ℝ) ≤ A*(x.n : ℝ) := by
    calc
      _ ≤ (factors.prod : ℝ) := by exact_mod_cast hprod
      _ ≤ A*(x.n : ℝ)^phase := hmod
      _ ≤ _ := by
        have hphase1 : phase ≤ 1 := hphase.trans (by norm_num [fullFoldWitnessBlockExponent])
        have hmono := Real.rpow_le_rpow_of_exponent_le hnR hphase1
        exact mul_le_mul_of_nonneg_left (by simpa using hmono) hA
  have hdesc : 710*((x.n*x.p : ℕ) : ℝ) ≤ (710*A)*(x.n : ℝ)^rate := by
    push_cast
    calc
      _ ≤ 710*((x.n : ℝ)*(A*(x.n : ℝ))) := by gcongr
      _ = (710*A)*(x.n : ℝ)^2 := by ring
      _ ≤ _ := by
        rw [← Real.rpow_natCast (x.n : ℝ) 2]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hnR
          (by exact_mod_cast hr2)) (by positivity)
  have hinv := walshNativeInverseSetup_repeated_witness (calls := 1)
    hn hp hcutoff hgap factors hprod hlen hpool hn
  simp only [Nat.one_mul] at hinv
  have hbound := walshNativeFixedTrialEncoderFuel_le x (by omega) hs hp
  have hReal : (walshNativeFixedTrialEncoderFuel x hp : ℝ) ≤
      2*(walshLeftBatchTime (x.n*x.p) x.n bits : ℝ) +
      2*(walshRightBatchTime (x.n*x.p) x.n x.p bits : ℝ) + 710*((x.n*x.p : ℕ) : ℝ) +
      ((powTableTime (Nat.size x.p) +
        oraclePowTwoInverseTime x.p (Nat.clog 4 x.p) (Nat.size x.p)+65 : ℕ) : ℝ) := by
    exact_mod_cast hbound
  refine hReal.trans ((add_le_add (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left hleft (by norm_num : (0 : ℝ) ≤ 2))
    (mul_le_mul_of_nonneg_left hright (by norm_num : (0 : ℝ) ≤ 2))) hdesc) hinv).trans_eq ?_)
  ring


/-- Any live, covering count supplied to the controller is the same as the
quotient used by the budget. -/
theorem walshNativeBlockCount_eq_of_live_cover {n s blocks : ℕ} (hs : 0 < s)
    (hlive : ∀ j < blocks, j*s < n) (hcover : n ≤ blocks*s) :
    blocks = walshNativeBlockCount n s := by
  obtain ⟨hl, hc⟩ := walshNativeBlockCount_live (n := n) hs
  apply le_antisymm
  · by_contra! h
    have := hlive _ h
    omega
  · by_contra! h
    have := hl _ h
    omega

end APSPResearch

end

/-! ### merged from `OracleWalshRuntimeShape` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2

/-- Grow the main radix power to the smallest one covering the target,
while keeping the power of a second radix at the same exponent. -/
def walshPackingLogBody : Stmt :=
  .set 4 (k 0) ;;
  .set 5 (k 1) ;;
  .set 6 (k 1) ;;
  .while (v 5 <' v 0) (
    .set 5 (v 5 *' v 1) ;;
    .set 6 (v 6 *' v 2) ;;
    .set 4 (v 4 +' k 1)) ;;
  .store (v 3) (v 4) ;;
  .store (v 3 +' k 1) (v 5) ;;
  .store (v 3 +' k 2) (v 6) ;;
  .set 0 (v 6)

def walshPackingLogTime (steps : ℕ) : ℕ := 40*steps+60

set_option maxHeartbeats 1200000 in
theorem walshPackingLog_meets {lim : Limits} {P : Program}
    {d entry target radix secondary dst : ℕ} {μ : ℕ → ℤ}
    (hEntry : P[entry]? = some walshPackingLogBody)
    (hRadix : 1 < radix) (hSecondary : 1 ≤ secondary) (hSecondaryLe : secondary ≤ radix)
    (_hTarget : (target : ℤ) ≤ lim.word) (hRadixWord : (radix : ℤ) ≤ lim.word)
    (hFit : ((radix^Nat.clog radix target : ℕ) : ℤ) ≤ lim.word)
    (hDst : dst+3 ≤ lim.space) (hSpace : (lim.space : ℤ) ≤ lim.word) :
    let bits := Nat.clog radix target
    Meets lim P entry d [target,radix,secondary,dst] μ (walshPackingLogTime bits)
      (fun ret out => ret = ((secondary^bits : ℕ) : ℤ) ∧
        out dst = (bits : ℤ) ∧ out (dst+1) = ((radix^bits : ℕ) : ℤ) ∧
        out (dst+2) = ((secondary^bits : ℕ) : ℤ) ∧ SameOutside μ out dst 3) := by
  dsimp only
  let bits := Nat.clog radix target
  let Inv (j : ℕ) (σ : State) :=
    σ = ⟨frame [target,radix,secondary,dst,j,(radix : ℤ)^j,(secondary : ℤ)^j],μ⟩
  have hAt (j : ℕ) (hj : j ≤ bits) : ((radix^j : ℕ) : ℤ) ≤ lim.word := by
    exact (by exact_mod_cast Nat.pow_le_pow_right (by omega : 0 < radix) hj :
      ((radix^j : ℕ) : ℤ) ≤ ((radix^bits : ℕ) : ℤ)).trans hFit
  have hAt2 (j : ℕ) (hj : j ≤ bits) : ((secondary^j : ℕ) : ℤ) ≤ lim.word := by
    exact (by exact_mod_cast Nat.pow_le_pow_left hSecondaryLe j :
      ((secondary^j : ℕ) : ℤ) ≤ ((radix^j : ℕ) : ℤ)).trans (hAt j hj)
  have hIndex (j : ℕ) (hj : j ≤ bits) : (j : ℤ) ≤ lim.word := by
    have hPow : j ≤ radix^j := Nat.le_of_lt (Nat.lt_pow_self hRadix)
    exact (by exact_mod_cast hPow : (j : ℤ) ≤ ((radix^j : ℕ) : ℤ)).trans (hAt j hj)
  have hSecW : (secondary : ℤ) ≤ lim.word := by omega
  have hTwo : (2 : ℤ) ≤ lim.word := by omega
  apply Meets.of_body hEntry
  unfold walshPackingLogBody walshPackingLogTime
  light_set (0 : ℤ)
  light_set (1 : ℤ)
  light_set (1 : ℤ)
  have hLoop : Ends lim P d
      (.while (v 5 <' v 0) (
        .set 5 (v 5 *' v 1) ;; .set 6 (v 6 *' v 2) ;; .set 4 (v 4 +' k 1)))
      ⟨frame [target,radix,secondary,dst,0,1,1],μ⟩ (40*bits+10) (Inv bits) := by
    refine (Ends.while (Q := Inv bits) Inv bits (fun _ => 30) ?_ ?_ ?_).mono ?_
      (fun _ h => h)
    · simp [Inv]
    · intro j σ hj hσ
      change σ = _ at hσ
      subst σ
      have hGo : radix^j < target := (Nat.lt_clog_iff_pow_lt hRadix).mp hj
      have hb := hAt j hj.le
      have hb' := hAt (j+1) hj
      have hs := hAt2 j hj.le
      have hs' := hAt2 (j+1) hj
      have hn := hIndex j hj.le
      have hn' := hIndex (j+1) hj
      push_cast at hb hb' hs hs'
      have hGoZ : (radix : ℤ)^j < target := by exact_mod_cast hGo
      have hMulW : (radix : ℤ)^j*(radix : ℤ) ≤ lim.word := by simpa only [pow_succ] using hb'
      have hMul2W : (secondary : ℤ)^j*(secondary : ℤ) ≤ lim.word := by simpa only [pow_succ] using hs'
      have hMul0 : 0 ≤ (radix : ℤ)^j*(radix : ℤ) := by positivity
      have hMul20 : 0 ≤ (secondary : ℤ)^j*(secondary : ℤ) := by positivity
      have hb0 : 0 ≤ (radix : ℤ)^j := by positivity
      have hs0 : 0 ≤ (secondary : ℤ)^j := by positivity
      refine ⟨by light_side,by light_side,?_⟩
      light_set ((radix : ℤ)^(j+1)) using pow_succ
      light_set ((secondary : ℤ)^(j+1)) using pow_succ
      light_set ((j+1 : ℕ) : ℤ)
      simp [Inv,setLocal,Nat.cast_add]
    · intro σ h
      change σ = _ at h
      subst σ
      have hStop := Nat.le_pow_clog hRadix target
      have hb := hAt bits le_rfl
      have hStopZ : (target : ℤ) ≤ (radix : ℤ)^bits := by exact_mod_cast hStop
      have hbZ : (radix : ℤ)^bits ≤ lim.word := by exact_mod_cast hb
      have hb0 : 0 ≤ (radix : ℤ)^bits := by positivity
      exact ⟨by light_side,by light_side,rfl⟩
    · simp [Cond.cost,Expr.cost]
      omega
  refine Ends.pieceThen hLoop ?_ (by light_time [bits])
  intro σ h
  change σ = _ at h
  subst σ
  have hb := hAt bits le_rfl
  have hs := hAt2 bits le_rfl
  have hi := hIndex bits le_rfl
  push_cast at hb hs
  have hb0 : 0 ≤ (radix : ℤ)^bits := by positivity
  have hs0 : 0 ≤ (secondary : ℤ)^bits := by positivity
  light_store dst (bits : ℤ)
  light_store (dst+1) ((radix : ℤ)^bits) using Nat.cast_add
  light_store (dst+2) ((secondary : ℤ)^bits) using Nat.cast_add
  light_set ((secondary : ℤ)^bits)
  simp only [Nat.cast_pow]
  refine ⟨rfl,?_,?_,Function.update_self _ _ _,?_⟩
  · rw [Function.update_of_ne (by omega),Function.update_of_ne (by omega),Function.update_self]
  · rw [Function.update_of_ne (by omega),Function.update_self]
  · intro i hi
    unfold Outside at hi
    rw [Function.update_of_ne (by omega),Function.update_of_ne (by omega),Function.update_of_ne (by omega)]

/-- Produce the three contiguous radix records used by a trial:
side exponent/square/side, outer bits/stride, and middle bits/capacity. -/
def walshRuntimeShapeBody (pLog : ℕ) : Stmt :=
  .call pLog [v 2,k 4,k 2,v 3] 4 ;;
  .call pLog [v 0 *' v 4,k 2,k 1,v 3 +' k 3] 5 ;;
  .call pLog [v 1 *' v 2,k 4,k 1,v 3 +' k 6] 5 ;;
  .set 0 (v 4)

def walshRuntimeShapeTime (n s p : ℕ) : ℕ :=
  walshPackingLogTime (Nat.clog 4 p) +
    walshPackingLogTime (Nat.clog 2 (n*oracleUnitSide p)) +
    walshPackingLogTime (Nat.clog 4 (s*p)) + 80

set_option maxHeartbeats 1500000 in
theorem walshRuntimeShape_meets
    {x : OracleInst} {index : ℕ} (hp : 0 < x.p)
    {lim : Limits} {P : Program} {d entry pLog dst : ℕ} {μ : ℕ → ℤ}
    (hEntry : P[entry]? = some (walshRuntimeShapeBody pLog))
    (hLog : P[pLog]? = some walshPackingLogBody)
    (hDepth : d < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hDst : dst+9 ≤ lim.space)
    (_hN : (x.n : ℤ) ≤ lim.word) (_hS : (x.s : ℤ) ≤ lim.word)
    (hSide : ((4^Nat.clog 4 x.p : ℕ) : ℤ) ≤ lim.word)
    (hOuter : ((2^(oracleUnitPackedLayout x index hp).outerBits : ℕ) : ℤ) ≤ lim.word)
    (hMiddle : ((4^(oracleUnitPackedLayout x index hp).middleBits : ℕ) : ℤ) ≤ lim.word) :
    let layout := oracleUnitPackedLayout x index hp
    Meets lim P entry d [x.n,x.s,x.p,dst] μ (walshRuntimeShapeTime x.n x.s x.p)
      (fun ret out => ret = (layout.side : ℤ) ∧ out dst = (Nat.clog 4 x.p : ℤ) ∧
        out (dst+2) = (layout.side : ℤ) ∧ out (dst+3) = (layout.outerBits : ℤ) ∧
        out (dst+4) = ((2^layout.outerBits : ℕ) : ℤ) ∧ out (dst+6) = (layout.middleBits : ℤ) ∧
        SameOutside μ out dst 9) := by
  dsimp only
  let layout := oracleUnitPackedLayout x index hp
  have hPW : (x.p : ℤ) ≤ lim.word := by
    have h := Nat.le_pow_clog (by decide : 1 < (4 : ℕ)) x.p
    omega
  have hOW : ((x.n*layout.side : ℕ) : ℤ) ≤ lim.word := by
    have h := Nat.le_pow_clog (by decide : 1 < (2 : ℕ)) (x.n*layout.side)
    change ((2^Nat.clog 2 (x.n*layout.side) : ℕ) : ℤ) ≤ lim.word at hOuter
    omega
  have hMW : ((x.s*x.p : ℕ) : ℤ) ≤ lim.word := by
    have h := Nat.le_pow_clog (by decide : 1 < (4 : ℕ)) (x.s*x.p)
    change ((4^Nat.clog 4 (x.s*x.p) : ℕ) : ℤ) ≤ lim.word at hMiddle
    omega
  have hFour : (4 : ℤ) ≤ lim.word := by omega
  have hSideWord : (layout.side : ℤ) ≤ lim.word := by
    have h := (oracleUnitSide_bounds hp).2.1
    change oracleUnitSide x.p ≤ x.p at h
    change (oracleUnitSide x.p : ℤ) ≤ lim.word
    omega
  have hSideZ : (4 : ℤ)^Nat.clog 4 x.p ≤ lim.word := by exact_mod_cast hSide
  have hOuterZ : (2 : ℤ)^layout.outerBits ≤ lim.word := by exact_mod_cast hOuter
  have hMiddleZ : (4 : ℤ)^layout.middleBits ≤ lim.word := by exact_mod_cast hMiddle
  change ((x.n*layout.side : ℕ) : ℤ) ≤ lim.word at hOW
  have hOWZ : (x.n : ℤ)*(layout.side : ℤ) ≤ lim.word := by exact_mod_cast hOW
  have hMWZ : (x.s : ℤ)*(x.p : ℤ) ≤ lim.word := by exact_mod_cast hMW
  have hOW0 : 0 ≤ (x.n : ℤ)*(layout.side : ℤ) := by positivity
  have hMW0 : 0 ≤ (x.s : ℤ)*(x.p : ℤ) := by positivity
  apply Meets.of_body hEntry
  unfold walshRuntimeShapeBody walshRuntimeShapeTime
  have hCall := walshPackingLog_meets (d := d+1) (μ := μ) (dst := dst) (secondary := 2) hLog
    (by decide : 1 < (4 : ℕ)) (by decide) (by decide) hPW hFour hSide (by omega) hSpace
  light_call hCall using walshPackingLogTime with ret m1 h1
  obtain ⟨hRet,hBits,_,hSideOut,hFrame1⟩ := h1
  change ret = (layout.side : ℤ) at hRet
  have hLayoutSide : layout.side = oracleUnitSide x.p := rfl
  rw [hLayoutSide] at hOWZ hOW0
  have hCall2 := walshPackingLog_meets (d := d+1) (μ := m1) (secondary := 1)
    (dst := dst+3) hLog (by decide : 1 < (2 : ℕ)) (by decide) (by decide)
    hOW (by omega) hOuter (by omega) hSpace
  light_call hCall2 using hRet,Nat.cast_add,Nat.cast_mul,hLayoutSide with _ m2 h2
  obtain ⟨_,hOuterBits,hOuterPower,_,hFrame2⟩ := h2
  have hCall3 := walshPackingLog_meets (d := d+1) (μ := m2) (secondary := 1)
    (dst := dst+6) hLog (by decide : 1 < (4 : ℕ)) (by decide) (by decide)
    hMW hFour hMiddle (by omega) hSpace
  light_call hCall3 using Nat.cast_add,Nat.cast_mul,hLayoutSide with _ m3 h3
  obtain ⟨_,hMiddleBits,_,_,hFrame3⟩ := h3
  light_set (layout.side : ℤ) using hRet,hLayoutSide
  dsimp only
  have hOutside {i : ℕ} (hi : i < dst+6) : m3 i = m2 i :=
    hFrame3 _ (by unfold Outside; omega)
  have hPrefix {i : ℕ} (hi : i < dst+3) : m2 i = m1 i :=
    hFrame2 _ (by unfold Outside; omega)
  refine ⟨rfl,?_,?_,?_,?_,hMiddleBits,?_⟩
  · exact (hOutside (by omega)).trans ((hPrefix (by omega)).trans hBits)
  · exact (hOutside (by omega)).trans ((hPrefix (by omega)).trans hSideOut)
  · exact (hOutside (by omega)).trans hOuterBits
  · have h := (hOutside (i := dst+4) (by omega)).trans hOuterPower
    exact h
  · intro i hi
    unfold Outside at hi
    exact (hFrame3 _ (by unfold Outside; omega)).trans
      ((hFrame2 _ (by unfold Outside; omega)).trans (hFrame1 _ (by unfold Outside; omega)))

/-- Count the live blocks by consuming their width from the residual
vertex count. The last subtraction may leave a negative residual. -/
def walshRuntimeBlockCountBody : Stmt :=
  .set 2 (k 0) ;;
  .while (k 0 <' v 0) (.set 0 (v 0 -' v 1) ;; .set 2 (v 2 +' k 1)) ;;
  .set 0 (v 2)

def walshRuntimeBlockCountTime (blocks : ℕ) : ℕ := 25*blocks+20

private theorem walshRuntimeBlockCount_le {n s : ℕ} (hPositive : 0 < s) :
    walshNativeBlockCount n s ≤ n := by
  apply Nat.le_of_lt_succ
  change (n+s-1)/s < n+1
  apply (Nat.div_lt_iff_lt_mul hPositive).2
  have hn := Nat.le_mul_of_pos_right n hPositive
  rw [Nat.add_mul,Nat.one_mul]
  omega

set_option maxHeartbeats 1200000 in
theorem walshRuntimeBlockCount_meets {lim : Limits} {P : Program}
    {d entry n s : ℕ} {μ : ℕ → ℤ}
    (hEntry : P[entry]? = some walshRuntimeBlockCountBody)
    (hPositive : 0 < s) (hN : (n : ℤ) ≤ lim.word) (hS : (s : ℤ) ≤ lim.word) :
    let blocks := walshNativeBlockCount n s
    Meets lim P entry d [n,s] μ (walshRuntimeBlockCountTime blocks)
      (fun ret out => ret = (blocks : ℤ) ∧ out = μ) := by
  dsimp only
  let blocks := walshNativeBlockCount n s
  let remaining (j : ℕ) := (n : ℤ)-(j : ℤ)*(s : ℤ)
  let Inv (j : ℕ) (σ : State) := σ = ⟨frame [remaining j,s,j],μ⟩
  have hCover : n ≤ blocks*s := by
    have hr := Nat.mod_lt (n+s-1) hPositive
    have hh := Nat.mod_add_div (n+s-1) s
    change (n+s-1)%s+s*blocks = _ at hh
    rw [Nat.mul_comm s blocks] at hh
    omega
  have hBefore (j : ℕ) (hj : j < blocks) : j*s < n := by
    have hh : (j+1)*s ≤ (n+s-1)/s*s :=
      Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hj)
    rw [Nat.add_mul,Nat.one_mul] at hh
    have h := Nat.div_mul_le_self (n+s-1) s
    omega
  have hCount : blocks ≤ n := walshRuntimeBlockCount_le hPositive
  have hEndLo : -(s : ℤ) ≤ remaining blocks := by
    have hb : blocks*s ≤ n+s-1 := Nat.div_mul_le_self _ _
    have hbZ : (blocks : ℤ)*(s : ℤ) ≤ (n : ℤ)+(s : ℤ) := by
      have h := hb.trans (Nat.sub_le (n+s) 1)
      exact_mod_cast h
    unfold remaining
    omega
  have hOne : (1 : ℤ) ≤ lim.word := by omega
  apply Meets.of_body hEntry
  unfold walshRuntimeBlockCountBody walshRuntimeBlockCountTime
  light_set (0 : ℤ)
  have hLoop : Ends lim P d
      (.while (k 0 <' v 0) (.set 0 (v 0 -' v 1) ;; .set 2 (v 2 +' k 1)))
      ⟨frame [n,s,0],μ⟩ (25*blocks+10) (Inv blocks) := by
    refine (Ends.while (Q := Inv blocks) Inv blocks (fun _ => 17) ?_ ?_ ?_).mono ?_
      (fun _ h => h)
    · simp [Inv,remaining]
    · intro j σ hj hσ
      change σ = _ at hσ
      subst σ
      have hGo : (j : ℤ)*(s : ℤ) < (n : ℤ) := by exact_mod_cast hBefore j hj
      have hProd : 0 ≤ (j : ℤ)*(s : ℤ) := by positivity
      have hCurrent : 0 < remaining j := by unfold remaining; omega
      have hCurrentW : remaining j ≤ lim.word := by unfold remaining; omega
      have hNext : remaining (j+1) = remaining j-(s : ℤ) := by
        simp only [remaining,Nat.cast_add,Nat.cast_one]
        ring
      have hNextW : |remaining (j+1)| ≤ lim.word := by rw [hNext,abs_le]; omega
      refine ⟨by light_side,by light_side,?_⟩
      light_set (remaining (j+1)) using hNext
      light_set ((j+1 : ℕ) : ℤ)
      simp [Inv,setLocal,Nat.cast_add]
    · intro σ hσ
      change σ = _ at hσ
      subst σ
      have hStop : remaining blocks ≤ 0 := by
        have hc : (n : ℤ) ≤ (blocks : ℤ)*(s : ℤ) := by exact_mod_cast hCover
        unfold remaining
        omega
      exact ⟨by light_side,by light_side,rfl⟩
    · simp [Cond.cost,Expr.cost]
      omega
  refine Ends.pieceThen hLoop ?_ (by light_time [blocks])
  intro σ hσ
  change σ = _ at hσ
  subst σ
  light_set (blocks : ℤ)
  exact ⟨rfl,rfl⟩

/-- Append the canonical number of live blocks to the runtime packing record. -/
def walshRuntimeTrialPackingBody (pShape pCount : ℕ) : Stmt :=
  .call pShape [v 0,v 1,v 2,v 3] 4 ;;
  .call pCount [v 0,v 1] 5 ;;
  .store (v 3 +' k 9) (v 5) ;;
  .set 0 (v 4)

set_option maxHeartbeats 1400000 in
theorem walshRuntimeTrialPacking_meets
    {x : OracleInst} {index : ℕ} (hp : 0 < x.p)
    {lim : Limits} {P : Program} {d entry pShape pCount pLog dst : ℕ} {μ : ℕ → ℤ}
    (hEntry : P[entry]? = some (walshRuntimeTrialPackingBody pShape pCount))
    (hShape : P[pShape]? = some (walshRuntimeShapeBody pLog))
    (hCount : P[pCount]? = some walshRuntimeBlockCountBody)
    (hLog : P[pLog]? = some walshPackingLogBody)
    (hDepth : d+1 < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hDst : dst+10 ≤ lim.space) (hPositive : 0 < x.s)
    (hN : (x.n : ℤ) ≤ lim.word) (hS : (x.s : ℤ) ≤ lim.word)
    (hSide : ((4^Nat.clog 4 x.p : ℕ) : ℤ) ≤ lim.word)
    (hOuter : ((2^(oracleUnitPackedLayout x index hp).outerBits : ℕ) : ℤ) ≤ lim.word)
    (hMiddle : ((4^(oracleUnitPackedLayout x index hp).middleBits : ℕ) : ℤ) ≤ lim.word) :
    let layout := oracleUnitPackedLayout x index hp
    let blocks := walshNativeBlockCount x.n x.s
    Meets lim P entry d [x.n,x.s,x.p,dst] μ (walshRuntimeShapeTime x.n x.s x.p +
      walshRuntimeBlockCountTime blocks+50)
      (fun ret out => ret = (layout.side : ℤ) ∧ out dst = (Nat.clog 4 x.p : ℤ) ∧
        out (dst+2) = (layout.side : ℤ) ∧ out (dst+3) = (layout.outerBits : ℤ) ∧
        out (dst+4) = ((2^layout.outerBits : ℕ) : ℤ) ∧ out (dst+6) = (layout.middleBits : ℤ) ∧
        out (dst+9) = (blocks : ℤ) ∧ SameOutside μ out dst 10) := by
  dsimp only
  let blocks := walshNativeBlockCount x.n x.s
  let layout := oracleUnitPackedLayout x index hp
  have hBlocksW : (blocks : ℤ) ≤ lim.word := by
    have h := walshRuntimeBlockCount_le (n := x.n) hPositive
    omega
  have hPW : (x.p : ℤ) ≤ lim.word := by
    have h := Nat.le_pow_clog (by decide : 1 < (4 : ℕ)) x.p
    omega
  have hSideW : (layout.side : ℤ) ≤ lim.word := by
    have h := (oracleUnitSide_bounds hp).2.1
    change (oracleUnitSide x.p : ℤ) ≤ lim.word
    omega
  apply Meets.of_body hEntry
  unfold walshRuntimeTrialPackingBody
  have he := walshRuntimeShape_meets (index := index) (d := d+1) (dst := dst)
    (μ := μ) hp hShape hLog (by omega) hSpace (by omega) hN hS hSide hOuter hMiddle
  light_call he with side m1 h1
  obtain ⟨hRet,hBits,hSideOut,hOuterBits,hOuterStride,hMiddleBits,hFrame⟩ := h1
  change side = (layout.side : ℤ) at hRet
  have hf := walshRuntimeBlockCount_meets (d := d+1) (μ := m1) hCount hPositive hN hS
  light_call hf with count m2 h2
  obtain ⟨hCountRet,rfl⟩ := h2
  change count = (blocks : ℤ) at hCountRet
  light_store (dst+9) (blocks : ℤ) using Nat.cast_add,hCountRet
  light_set (layout.side : ℤ) using hRet
  dsimp only
  refine ⟨rfl,?_,?_,?_,?_,?_,Function.update_self _ _ _,?_⟩
  · rw [Function.update_of_ne (by omega),hBits]
  · rw [Function.update_of_ne (by omega),hSideOut]
  · rw [Function.update_of_ne (by omega),hOuterBits]
  · rw [Function.update_of_ne (by omega),hOuterStride]
  · rw [Function.update_of_ne (by omega),hMiddleBits]
  · intro i hi
    unfold Outside at hi
    exact (Function.update_of_ne (by omega) _ _).trans (hFrame i (by unfold Outside; omega))

end APSPResearch

end

/-! ### merged from `OracleWalshLookupBudget` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2 Filter

/-- Bound the exact lookup fuel by the binary lengths of the middle rank
and of the quotient routine's powers table. -/
theorem walshRankedLookupFuel_binary_le {rank p bits rankBits : ℕ} (hrank : rank < 2^rankBits) :
    emodTime rank p+exactQuotientTime bits+walshNativeLookupTime+90 ≤ 43*rankBits+29*bits+172 := by
  have hround : emodRounds rank p ≤ rankBits := by
    rw [emodRounds, Nat.size_le]
    exact (Nat.div_le_self _ _).trans_lt hrank
  unfold emodTime exactQuotientTime walshNativeLookupTime
  omega

/-- For the actual unit-packed address, middle padding costs less than
a factor four. A squared bound on the trial modulus gives degree five. -/
theorem walshUnitMiddleRank_lt_pow_five {x : OracleInst} {index : ℕ} (hp : 0 < x.p)
    (hn : 2 ≤ x.n) (hs : 0 < x.s) (hsn : x.s ≤ x.n) (hpn : x.p ≤ x.n^2)
    (h : FoldMiddle (oracleUnitPackedLayout x index hp).middleBits) :
    (walshMiddleLayout _ h).val < x.n^5 := by
  have hm := (oracleUnitPackedLayout_volume (index := index) (by omega) hs hp).2
  have hfour : 4 ≤ x.n^2 := Nat.pow_le_pow_left hn 2
  calc
    _ < 2^(oracleUnitPackedLayout x index hp).middleBits *
        2^(oracleUnitPackedLayout x index hp).middleBits := (walshMiddleLayout _ h).isLt
    _ < 4*x.s*x.p := hm
    _ ≤ x.n^2*x.n*x.n^2 := Nat.mul_le_mul (Nat.mul_le_mul hfour hsn) hpn
    _ = _ := by ring

theorem walshUnitLookupPowersBits_le {n : ℕ} : Nat.size n ≤ 5*(Nat.log 2 n+1) := by
  have hsize : Nat.size n ≤ Nat.log 2 n+1 :=
    Nat.size_le.mpr (Nat.lt_pow_succ_log_self (by decide) n)
  omega

/-- The witness pool's modulus bound supplies the polynomial rank guard
uniformly across all trials once the dimension exceeds its fixed prefactor. -/
theorem walshWitnessTrialModulus_le_sq {n p cutoff gapBits : ℕ}
    (hn : 1 ≤ n) (hcut : 2 ≤ cutoff) (hgap : 1 ≤ gapBits)
    (hlarge : (4*cutoff+144*gapBits : ℝ)^fullFoldWitnessPrimeRounds ≤ n)
    (factors : List ℕ) (hp : p ≤ factors.prod) (hlen : factors.length ≤ fullFoldWitnessPrimeRounds)
    (hpool : ∀ q ∈ factors, q ∈ foldedPrimePoolList
      (foldedPrimePoolStart cutoff gapBits (fullFoldWitnessBlock n) fullFoldWitnessPrimeRounds)) :
    p ≤ n^2 := by
  let A := (4*cutoff+144*gapBits : ℝ)^fullFoldWitnessPrimeRounds
  let phase := fullFoldWitnessBlockExponent*(factors.length : ℝ)/fullFoldWitnessPrimeRounds
  obtain ⟨hphase,hmod⟩ := oracleWalshWitnessModulus_fixedPrefactor hn hcut hgap factors hlen hpool
  have hphase1 : phase ≤ 1 := hphase.trans (by norm_num [fullFoldWitnessBlockExponent])
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hpow : (n : ℝ)^phase ≤ n := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hnR hphase1
  have hpR : (p : ℝ) ≤ (n : ℝ)^2 := calc
    _ ≤ (factors.prod : ℝ) := by exact_mod_cast hp
    _ ≤ A*(n : ℝ)^phase := hmod
    _ ≤ (n : ℝ)*(n : ℝ) := mul_le_mul hlarge hpow (Real.rpow_nonneg (by positivity) _) (by positivity)
    _ = _ := by ring
  exact_mod_cast hpR

/-- Packing setup is paid once per trial. The block-count loop dominates
its logarithmic shape computations and the complete setup is linear. -/
theorem walshRuntimeTrialPackingTime_le {n s p : ℕ} (hn : 0 < n) (hs : 0 < s)
    (hsn : s ≤ n) (hp : 0 < p) (hpn : p ≤ n^2) :
    walshRuntimeShapeTime n s p+walshRuntimeBlockCountTime (walshNativeBlockCount n s)+50 ≤
      410*n+690 := by
  let L := Nat.log 2 n+1
  have hpow : n^3 ≤ 2^(3*L) := by
    rw [Nat.mul_comm 3 L, pow_mul]
    exact Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le 3
  have hn1 : 1 ≤ n := by omega
  have hp3 : p ≤ n^3 := hpn.trans (Nat.pow_le_pow_right hn  (by decide : 2 ≤ 3))
  have hnp : n*p ≤ n^3 := by
    calc
      _ ≤ n*n^2 := Nat.mul_le_mul_left n hpn
      _ = n^3 := by ring
  have hside : oracleUnitSide p ≤ p := (oracleUnitSide_bounds hp).2.1
  have hclog {target radix : ℕ} (hr : 2 ≤ radix) (ht : target ≤ n^3) :
      Nat.clog radix target ≤ 3*L :=
    (Nat.clog_le_iff_le_pow (by omega : 1 < radix)).mpr
      ((ht.trans hpow).trans (Nat.pow_le_pow_left hr _))
  have hleft := hclog (by decide : 2 ≤ 4) hp3
  have houter := hclog (by decide : 2 ≤ 2) ((Nat.mul_le_mul_left n hside).trans hnp)
  have hmiddle := hclog (by decide : 2 ≤ 4) ((Nat.mul_le_mul_right p hsn).trans hnp)
  have hcap := walshNativeBlockCount_mul_cap_le hn hs
  have hblocks : walshNativeBlockCount n s ≤ 2*n := by
    have hmin : 1 ≤ min s n := le_min (by omega) hn1
    exact (by simpa using Nat.mul_le_mul_left (walshNativeBlockCount n s) hmin :
      walshNativeBlockCount n s ≤ walshNativeBlockCount n s*min s n).trans hcap
  have hlog := Nat.log_le_self 2 n
  unfold walshRuntimeShapeTime walshPackingLogTime walshRuntimeBlockCountTime
  dsimp [L] at hleft houter hmiddle
  omega

/-- An entire schedule of packed lookups costs its request count times a
logarithmic factor, uniformly over the supplied polynomial rank bound. -/
theorem walshRankedLookupScheduleFuel_log_le {Job : Type*} (calls : Finset Job)
    (rank modulus bits : Job → ℕ) {n degree : ℕ} (hn : 2 ≤ n)
    (hrank : ∀ j ∈ calls, rank j < n^degree)
    (hbits : ∀ j ∈ calls, bits j ≤ degree*(Nat.log 2 n+1)) :
    (∑ j ∈ calls, ((emodTime (rank j) (modulus j)+exactQuotientTime (bits j)+
      walshNativeLookupTime+90 : ℕ) : ℝ)) ≤
      (calls.card : ℝ)*((72*(degree : ℝ)+172)*(2/Real.log 2))*Real.log n := by
  let L := Nat.log 2 n+1
  have hL : 1 ≤ L := by unfold L; omega
  have hcap : n^degree ≤ 2^(degree*L) := by
    rw [Nat.mul_comm degree L, pow_mul]
    exact Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le degree
  have hlog := APSP.PriceCertificate.equalityStageBudget_log_le (degree := 1) hn
    (show n ≤ n^1 by simp)
  have hAlgebra : (72*(degree : ℝ)+172)*(2/Real.log 2 * Real.log n) =
      (72*(degree : ℝ)+172)*(2/Real.log 2)*Real.log n := by ring
  have hsum : (∑ j ∈ calls, ((emodTime (rank j) (modulus j)+exactQuotientTime (bits j)+
      walshNativeLookupTime+90 : ℕ) : ℝ)) ≤
        ∑ _j ∈ calls, (72*(degree : ℝ)+172)*(2/Real.log 2)*Real.log n := by
    apply Finset.sum_le_sum
    intro j hj
    have hcost := walshRankedLookupFuel_binary_le ((hrank j hj).trans_le hcap)
      (p := modulus j) (bits := bits j)
    have hcost' : emodTime (rank j) (modulus j)+exactQuotientTime (bits j)+
      walshNativeLookupTime+90 ≤ (72*degree+172)*L := by
      rw [Nat.add_mul, Nat.mul_assoc]
      have hbits' : bits j ≤ degree*L := hbits j hj
      have hconstant := Nat.mul_le_mul_left 172 hL
      omega
    calc
      _ ≤ (72*(degree : ℝ)+172)*(L : ℝ) := by exact_mod_cast hcost'
      _ ≤ (72*(degree : ℝ)+172)*(2/Real.log 2*Real.log n) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        norm_num [L] at hlog ⊢
        exact hlog
      _ = _ := hAlgebra
  simpa only [Finset.sum_const, nsmul_eq_mul, mul_assoc] using hsum

/-- Transfer a bound on scheduled request counts into a bound on machine
fuel, spending any fixed positive part of the phase's overhead reserve. -/
theorem walshRankedLookupScheduleFuel_le {Job : Type*} (degree : ℕ) (C δ : ℝ)
    (hC : 0 ≤ C) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ (calls : Finset Job) (rank modulus bits : Job → ℕ) (rate : ℝ),
      (∀ j ∈ calls, rank j < n^degree) →
      (∀ j ∈ calls, bits j ≤ degree*(Nat.log 2 n+1)) →
      (calls.card : ℝ) ≤ C*(n : ℝ)^rate →
      (∑ j ∈ calls, ((emodTime (rank j) (modulus j)+exactQuotientTime (bits j)+
        walshNativeLookupTime+90 : ℕ) : ℝ)) ≤
        (C*((72*(degree : ℝ)+172)*(2/Real.log 2)))*(n : ℝ)^(rate+δ) := by
  let D := (72*(degree : ℝ)+172)*(2/Real.log 2)
  have hD : 0 ≤ D := by unfold D; positivity
  have hlog := (isLittleO_log_rpow_rpow_atTop 1 hδ).eventuallyLE
  have hlogNat := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually hlog
  filter_upwards [hlogNat, Filter.eventually_ge_atTop (2 : ℕ)] with n hsmall hn
  intro calls rank modulus bits rate hrank hbits hcount
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hpos : (0 : ℝ) < n := zero_lt_one.trans_le hnR
  have hnlog : Real.log n ≤ (n : ℝ)^δ :=
    (le_abs_self _).trans (by simpa [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hpos.le _)] using hsmall)
  calc
    _ ≤ (calls.card : ℝ)*D*Real.log n := walshRankedLookupScheduleFuel_log_le calls rank modulus bits hn hrank hbits
    _ ≤ (C*(n : ℝ)^rate)*D*(n : ℝ)^δ := by
      apply mul_le_mul (mul_le_mul_of_nonneg_right hcount hD) hnlog (Real.log_nonneg hnR)
      positivity
    _ = (C*D)*(n : ℝ)^(rate+δ) := by rw [Real.rpow_add hpos]; ring

/-- Apply the lookup charge to the actual packed addresses at any witness
prime phase. The remaining input is the selector's request count. -/
theorem walshWitnessUnitLookupScheduleFuel_le {Job : Type*} (cutoff gapBits : ℕ)
    (hcut : 2 ≤ cutoff) (hgap : 1 ≤ gapBits) (C δ : ℝ) (hC : 0 ≤ C) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop,
      ∀ (x : OracleInst) (hp : 0 < x.p) (factors : List ℕ),
        x.n = n → 0 < x.s → x.s ≤ n → x.p ≤ factors.prod → factors.length ≤ fullFoldWitnessPrimeRounds →
        (∀ q ∈ factors, q ∈ foldedPrimePoolList
          (foldedPrimePoolStart cutoff gapBits (fullFoldWitnessBlock n) fullFoldWitnessPrimeRounds)) →
        ∀ (calls : Finset Job) (index : Job → ℕ)
          (middle : ∀ j, FoldMiddle (oracleUnitPackedLayout x (index j) hp).middleBits) (rate : ℝ),
          (calls.card : ℝ) ≤ C*(n : ℝ)^rate →
          (∑ j ∈ calls, ((emodTime (walshMiddleLayout _ (middle j)).val x.p+
            exactQuotientTime (Nat.size n)+walshNativeLookupTime+90 : ℕ) : ℝ)) ≤
            (C*((72*(5 : ℝ)+172)*(2/Real.log 2)))*(n : ℝ)^(rate+δ) := by
  let A := (4*cutoff+144*gapBits : ℝ)^fullFoldWitnessPrimeRounds
  have hlarge := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop A)
  filter_upwards [hlarge, eventually_ge_atTop (2 : ℕ),
    walshRankedLookupScheduleFuel_le (Job := Job) 5 C δ hC hδ] with n hlarge hn hfuel
  intro x hp factors hx hs hsn hmod hlen hpool calls index middle rate hcount
  have hn1 : 1 ≤ n := by omega
  have hmod' := walshWitnessTrialModulus_le_sq hn1 hcut hgap hlarge factors hmod hlen hpool
  refine hfuel calls (fun j => (walshMiddleLayout _ (middle j)).val) (fun _ => x.p)
    (fun _ => Nat.size n) rate ?_ (fun _ _ => walshUnitLookupPowersBits_le) hcount
  intro j _
  rw [← hx]
  exact walshUnitMiddleRank_lt_pow_five hp (by omega) hs (by omega)
    (by simpa only [hx] using hmod') (middle j)

end APSPResearch

end

/-! ### merged from `OracleWalshRankWithSigns` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light ThreeSumApsp Filter2

/-- Generate one frequency's sign table and consume the compact operand ranks. -/
def oracleWalshRankWithSignsBody (pSign pRank : ℕ) : Stmt :=
  .call pSign [v 1,v 3,v 4] 5 ;;
  .call pRank [v 0,v 1,v 2] 0

theorem oracleWalshRankWithSigns_meets
    {x : OracleInst} {index : ℕ} {lim : Limits} {P : Program}
    {d entry pSign pExtend pRank support signs factors : ℕ}
    (layout : OraclePackedLayout x index) (seed : ℕ → ℕ)
    (freq : Fin layout.outerBits → Bool)
    (source : (Fin layout.outerBits → Bool) → ℤ) {μ : ℕ → ℤ}
    (hp : 0 < x.p) (hone : ∀ i, oracleSparseDigitCount layout.side x.p (seed i) ≤ 1)
    (hentry : P[entry]? = some (oracleWalshRankWithSignsBody pSign pRank))
    (hSign : P[pSign]? = some (walshSignTableBody pExtend))
    (hExtend : P[pExtend]? = some walshSignExtendBody)
    (hRank : P[pRank]? = some oracleWalshRankRunBody)
    (hsigns : signs+2^layout.outerBits ≤ lim.space)
    (hfactors : factors+layout.outerBits ≤ lim.space)
    (hsep : Apart factors layout.outerBits signs (2^layout.outerBits))
    (hload : ∀ j : Fin layout.outerBits, μ (factors+j.val) = if freq j then -1 else 1)
    (hspace : (lim.space : ℤ) ≤ lim.word) (hdepth : d+1 < lim.depth)
    (hsource : ∀ a, source a = if ∃ row : Fin x.n, ∃ digit : Fin layout.side,
      oracleSparseDigitCount layout.side x.p (seed row.val) = 1 ∧
      digit.val = seed row.val ∧ a = layout.outerEmbed (row,digit) then 1 else 0)
    (hsupport : support+(∑ i ∈ Finset.range x.n, oracleSparseDigitCount layout.side x.p (seed i)) ≤ lim.space)
    (hkeep : Apart support (∑ i ∈ Finset.range x.n, oracleSparseDigitCount layout.side x.p (seed i))
      signs (2^layout.outerBits))
    (hread : ∀ row < x.n, ∀ j < oracleSparseDigitCount layout.side x.p (seed row),
      μ (support+(∑ i ∈ Finset.range row, oracleSparseDigitCount layout.side x.p (seed i))+j) =
        ((row*layout.side+oracleSparseDigit x.p (seed row) j : ℕ) : ℤ)) :
    let len := ∑ i ∈ Finset.range x.n, oracleSparseDigitCount layout.side x.p (seed i)
    Meets lim P entry d [support,signs,len,factors,layout.outerBits] μ
      (walshSignTableTime layout.outerBits+oracleWalshRankRunTime len+60) fun ret mem =>
        ret = ∑ a, binaryWalsh a freq * source a ∧
          SameOutside μ mem signs (2^layout.outerBits) := by
  dsimp only
  apply Meets.of_body hentry
  unfold oracleWalshRankWithSignsBody
  let size := fun i => oracleSparseDigitCount layout.side x.p (seed i)
  let len := ∑ i ∈ Finset.range x.n, size i
  refine Ends.callToThen (walshSignTable_frequency_meets freq hSign hExtend hdepth
    hsigns hfactors hsep hspace hload) ?_ ?_ (by omega) ?_
  · rintro _ mid ⟨_,hsign,hframe⟩
    have hreads (row : ℕ) (hr : row < x.n) (j : ℕ) (hj : j < size row) :
        mid (support+(∑ i ∈ Finset.range row, size i)+j) =
          ((row*layout.side+oracleSparseDigit x.p (seed row) j : ℕ) : ℤ) := by
      have hstep : (∑ i ∈ Finset.range (row+1), size i) ≤ len :=
        Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
      rw [Finset.sum_range_succ] at hstep
      rw [hframe _ (by unfold Apart at hkeep; change Apart support len signs _ at hkeep; omega)]
      exact hread row hr j hj
    refine Ends.callTo (oracleWalshRankRun_rows_meets layout seed freq source hp hone hRank
      hsigns hspace hsign hsource hsupport hreads) ?_ ?_ (by omega) ?_
    · rintro ret out ⟨hvalue,rfl⟩
      exact ⟨hvalue,hframe⟩
    · light_side [len,size]
    · light_time
  · light_side
  · light_time

/-- Rank the lowest few digits of a fixed Walsh frequency. -/
def walshFrequencyPrefix {bits : ℕ} (freq : Fin bits → Bool) (len : ℕ) : ℕ :=
  ∑ i ∈ Finset.range len, if hi : i < bits then if freq ⟨i,hi⟩ then 2^i else 0 else 0

theorem walshFrequencyPrefix_lt {bits : ℕ} (freq : Fin bits → Bool) (len : ℕ) :
    walshFrequencyPrefix freq len < 2^len := by
  induction len with
  | zero => simp [walshFrequencyPrefix]
  | succ len ih =>
    rw [walshFrequencyPrefix, Finset.sum_range_succ, ← walshFrequencyPrefix, pow_succ, Nat.mul_two]
    split
    · split <;> omega
    · omega

theorem walshFrequencyPrefix_full {bits : ℕ} (freq : Fin bits → Bool) :
    walshFrequencyPrefix freq bits = (walshWordIndex bits freq).val := by
  unfold walshFrequencyPrefix
  simp only [walshWordIndex, Equiv.trans_apply, Equiv.arrowCongr_apply, Equiv.refl_symm,
    Equiv.refl_apply, finFunctionFinEquiv_apply, Function.comp_apply]
  rw [← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i _
  rw [dif_pos i.isLt]
  cases freq i <;> simp [finTwoEquiv]

theorem walshFrequencyPrefix_highBit {bits : ℕ} (freq : Fin bits → Bool)
    (j : Fin bits) :
    (2^j.val ≤ walshFrequencyPrefix freq (j.val+1) ↔ freq j = true) ∧
      walshFrequencyPrefix freq (j.val+1) -
        (if freq j then 2^j.val else 0) = walshFrequencyPrefix freq j.val := by
  have hlt := walshFrequencyPrefix_lt freq j.val
  have hstep : walshFrequencyPrefix freq (j.val+1) =
      walshFrequencyPrefix freq j.val + (if freq j then 2^j.val else 0) := by
    rw [walshFrequencyPrefix, Finset.sum_range_succ, ← walshFrequencyPrefix, dif_pos j.isLt]
  cases h : freq j <;> simp [h, hstep] <;> omega

/-- Test the next high bit, store the corresponding Walsh factor and
return the rank left after removing that bit. -/
def walshFrequencyFactorBody : Stmt :=
  .ite (v 1 ≤' v 0)
    (.store (v 2) (k 0 -' k 1) ;; .set 0 (v 0 -' v 1))
    (.store (v 2) (k 1))

theorem walshFrequencyFactor_meets {lim : Limits} {P : Program}
    {d entry bits dst : ℕ} {μ : ℕ → ℤ} (freq : Fin bits → Bool) (j : Fin bits)
    (hentry : P[entry]? = some walshFrequencyFactorBody)
    (hdst : dst < lim.space) (hword : (lim.space : ℤ) ≤ lim.word)
    (hfit : ((2^bits : ℕ) : ℤ) ≤ lim.word) :
    Meets lim P entry d [walshFrequencyPrefix freq (j.val+1),2^j.val,dst] μ 40 fun ret out =>
      ret = (walshFrequencyPrefix freq j.val : ℤ) ∧
      out = Function.update μ dst (if freq j then -1 else 1) := by
  have hbit := walshFrequencyPrefix_highBit freq j
  have hpow : 2^j.val ≤ 2^bits := Nat.pow_le_pow_right (by decide) j.isLt.le
  have hpow' : 2^(j.val+1) ≤ 2^bits := Nat.pow_le_pow_right (by decide) j.isLt
  have hprefix := (walshFrequencyPrefix_lt freq (j.val+1)).le.trans hpow'
  have hprefixStrict := (walshFrequencyPrefix_lt freq (j.val+1)).trans_le hpow'
  have hprefixWord : (walshFrequencyPrefix freq (j.val+1) : ℤ) ≤ lim.word := by omega
  have hpowWord : ((2^j.val : ℕ) : ℤ) ≤ lim.word := by omega
  have hpowInt : (2 : ℤ)^j.val ≤ lim.word := by exact_mod_cast hpowWord
  have hpowNonneg : (0 : ℤ) ≤ 2^j.val := by positivity
  have hone : 1 ≤ lim.word := by omega
  apply Meets.of_body hentry
  unfold walshFrequencyFactorBody
  refine Ends.iteLast ?_ ?_ (by light_side) (by light_time)
  · intro hc
    have hpZ : ((2^j.val : ℕ) : ℤ) ≤ (walshFrequencyPrefix freq (j.val+1) : ℤ) := by
      simpa [Cond.Holds,Expr.val,frame] using hc
    have hp : 2^j.val ≤ walshFrequencyPrefix freq (j.val+1) := by exact_mod_cast hpZ
    have hf := hbit.1.mp hp
    have hval : (walshFrequencyPrefix freq (j.val+1) : ℤ)-(2^j.val : ℕ) =
        (walshFrequencyPrefix freq j.val : ℤ) := by
      have hn := hbit.2
      simp only [hf, if_true] at hn
      exact_mod_cast (Nat.cast_sub (R := ℤ) hp).symm.trans (congrArg (fun x : ℕ => (x : ℤ)) hn)
    have hvalInt : (walshFrequencyPrefix freq (j.val+1) : ℤ) - (2 : ℤ)^j.val =
        (walshFrequencyPrefix freq j.val : ℤ) := by exact_mod_cast hval
    light_store dst (-1 : ℤ)
    light_set (walshFrequencyPrefix freq j.val : ℤ) using hvalInt
    exact ⟨rfl,by simp [hf]⟩
  · intro hc
    have hnZ : (walshFrequencyPrefix freq (j.val+1) : ℤ) < ((2^j.val : ℕ) : ℤ) := by
      simpa [Cond.Holds,Expr.val,frame] using hc
    have hn : ¬ 2^j.val ≤ walshFrequencyPrefix freq (j.val+1) :=
      Nat.not_le.mpr (by exact_mod_cast hnZ)
    have hf : freq j = false := by
      cases he : freq j
      · rfl
      · exact (hn (hbit.1.mpr he)).elim
    have hret : walshFrequencyPrefix freq (j.val+1) = walshFrequencyPrefix freq j.val := by
      simpa [hf] using hbit.2
    refine Ends.storeTo dst 1 ?_ (by light_side) (by light_time)
    refine ⟨?_,by simp [hf]⟩
    change (walshFrequencyPrefix freq (j.val+1) : ℤ) = _
    exact_mod_cast hret

/-- Expand a packed frequency rank into low-to-high sign factors. The power
table is read in descending order and each output location is written once. -/
def walshFrequencyFactorsBody (pFactor : ℕ) : Stmt :=
  .while (k 0 <' v 3) (
    .set 3 (v 3 -' k 1) ;;
    .call pFactor [v 0,M (v 2 +' v 3),v 1 +' v 3] 0)

theorem walshFrequencyFactors_meets {lim : Limits} {P : Program}
    {d entry pFactor bits dst powers : ℕ} {μ : ℕ → ℤ}
    (freq : Fin bits → Bool)
    (hentry : P[entry]? = some (walshFrequencyFactorsBody pFactor))
    (hFactor : P[pFactor]? = some walshFrequencyFactorBody)
    (hdst : dst+bits ≤ lim.space) (hpowers : powers+bits ≤ lim.space)
    (hsep : Apart dst bits powers bits)
    (hword : (lim.space : ℤ) ≤ lim.word) (hfit : ((2^bits : ℕ) : ℤ) ≤ lim.word)
    (hdepth : d < lim.depth)
    (hpow : ∀ j < bits, μ (powers+j) = ((2^j : ℕ) : ℤ)) :
    Meets lim P entry d [(walshWordIndex bits freq).val,dst,powers,bits] μ (70*bits+10)
      fun ret out => ret = 0 ∧
        (∀ j : Fin bits, out (dst+j.val) = if freq j then -1 else 1) ∧
        SameOutside μ out dst bits := by
  apply Meets.of_body hentry
  unfold walshFrequencyFactorsBody
  let S (r : ℕ) (mem : ℕ → ℤ) : State :=
    ⟨frame [walshFrequencyPrefix freq r,dst,powers,r],mem⟩
  let Inv (done : ℕ) (σ : State) : Prop :=
    ∃ mem, σ = S (bits-done) mem ∧
      (∀ j : Fin bits, bits-done ≤ j.val → mem (dst+j.val) = if freq j then -1 else 1) ∧
      SameOutside μ mem dst bits
  have hone : 1 ≤ lim.word := by
    have hpos : 0 < (2^bits : ℕ) := by positivity
    omega
  refine (Ends.while (Q := Inv bits) Inv bits (fun _ => 60) ?_ ?_ ?_).mono ?_ ?_
  · refine ⟨μ,?_,fun j hj => (Nat.not_le_of_lt j.isLt (by simpa using hj)).elim,fun _ _ => rfl⟩
    simp [S,walshFrequencyPrefix_full]
  · intro done σ hdone hInv
    obtain ⟨mem,rfl,harr,hframe⟩ := hInv
    let j : Fin bits := ⟨bits-done-1,by omega⟩
    have hj : j.val+1 = bits-done := by dsimp [j]; omega
    have hnext : j.val = bits-(done+1) := by dsimp [j]; omega
    have hread : mem (powers+j.val) = ((2^j.val : ℕ) : ℤ) :=
      (hframe _ (by unfold Outside; unfold Apart at hsep; have := j.isLt; omega)).trans
        (hpow _ j.isLt)
    have hreadInt : mem (((powers : ℤ)+(j.val : ℤ)).toNat) = ((2^j.val : ℕ) : ℤ) := by
      rw [show ((powers : ℤ)+(j.val : ℤ)).toNat = powers+j.val by omega,hread]
    have hreadNative : mem (((powers : ℤ)+(j.val : ℤ)).toNat) = (2 : ℤ)^j.val := by
      exact_mod_cast hreadInt
    have hjlt := j.isLt
    have hFactorRun := walshFrequencyFactor_meets (d := d+1) (dst := dst+j.val) (μ := mem) freq j
      hFactor (by omega) hword hfit
    refine ⟨by light_side [S],by light_side [S],?_⟩
    light_set (j.val : ℤ) using S,j
    light_call hFactorRun using S,hj,hreadNative,Nat.cast_add with ret out hret
    obtain ⟨rfl,rfl⟩ := hret
    refine ⟨Function.update mem (dst+j.val) (if freq j then -1 else 1),?_,?_,?_⟩
    · simp [S,setLocal,hnext]
    · intro i hi
      by_cases heq : i = j
      · subst i
        simp
      · rw [Function.update_of_ne (by
          intro haddr
          exact heq (Fin.ext (by omega)))]
        exact harr i (by have hn : i.val ≠ j.val := fun h => heq (Fin.ext h); omega)
    · intro x hx
      rw [Function.update_of_ne (by unfold Outside at hx; omega)]
      exact hframe x hx
  · intro σ h
    obtain ⟨mem,rfl,harr,hframe⟩ := h
    exact ⟨by light_side [S],by light_side [S],⟨mem,rfl,harr,hframe⟩⟩
  · simp only [Cond.cost,Expr.cost]
    simp
    omega
  · rintro _ ⟨mem,rfl,harr,hframe⟩
    exact ⟨by simp [S,frame,walshFrequencyPrefix],fun j => harr j (by omega),hframe⟩

/-- Decode the packed frequency, generate its sign table, then read the
exact sparse coefficient from the compact support array. -/
def oracleWalshRankFromFrequencyBody (pFactors pRun : ℕ) : Stmt :=
  .call pFactors [v 5,v 3,v 6,v 4] 7 ;;
  .call pRun [v 0,v 1,v 2,v 3,v 4] 0

theorem oracleWalshRankFromFrequency_meets
    {x : OracleInst} {index : ℕ} {lim : Limits} {P : Program}
    {d entry pFactors pFactor pRun pSign pExtend pRank support signs factors powers : ℕ}
    (layout : OraclePackedLayout x index) (seed : ℕ → ℕ)
    (freq : Fin layout.outerBits → Bool)
    (source : (Fin layout.outerBits → Bool) → ℤ) {μ : ℕ → ℤ}
    (hp : 0 < x.p) (hone : ∀ i, oracleSparseDigitCount layout.side x.p (seed i) ≤ 1)
    (hentry : P[entry]? = some (oracleWalshRankFromFrequencyBody pFactors pRun))
    (hFactors : P[pFactors]? = some (walshFrequencyFactorsBody pFactor))
    (hFactor : P[pFactor]? = some walshFrequencyFactorBody)
    (hRun : P[pRun]? = some (oracleWalshRankWithSignsBody pSign pRank))
    (hSign : P[pSign]? = some (walshSignTableBody pExtend))
    (hExtend : P[pExtend]? = some walshSignExtendBody)
    (hRank : P[pRank]? = some oracleWalshRankRunBody)
    (hsigns : signs+2^layout.outerBits ≤ lim.space)
    (hfactors : factors+layout.outerBits ≤ lim.space)
    (hsep : Apart factors layout.outerBits signs (2^layout.outerBits))
    (hpowers : powers+layout.outerBits ≤ lim.space)
    (hpowerSep : Apart factors layout.outerBits powers layout.outerBits)
    (hpow : ∀ j < layout.outerBits, μ (powers+j) = ((2^j : ℕ) : ℤ))
    (hkeepFactors : Apart support
      (∑ i ∈ Finset.range x.n, oracleSparseDigitCount layout.side x.p (seed i))
      factors layout.outerBits)
    (hspace : (lim.space : ℤ) ≤ lim.word) (hdepth : d+2 < lim.depth)
    (hsource : ∀ a, source a = if ∃ row : Fin x.n, ∃ digit : Fin layout.side,
      oracleSparseDigitCount layout.side x.p (seed row.val) = 1 ∧
      digit.val = seed row.val ∧ a = layout.outerEmbed (row,digit) then 1 else 0)
    (hsupport : support+(∑ i ∈ Finset.range x.n, oracleSparseDigitCount layout.side x.p (seed i)) ≤ lim.space)
    (hkeep : Apart support (∑ i ∈ Finset.range x.n, oracleSparseDigitCount layout.side x.p (seed i))
      signs (2^layout.outerBits))
    (hread : ∀ row < x.n, ∀ j < oracleSparseDigitCount layout.side x.p (seed row),
      μ (support+(∑ i ∈ Finset.range row, oracleSparseDigitCount layout.side x.p (seed i))+j) =
        ((row*layout.side+oracleSparseDigit x.p (seed row) j : ℕ) : ℤ)) :
    let len := ∑ i ∈ Finset.range x.n, oracleSparseDigitCount layout.side x.p (seed i)
    Meets lim P entry d [support,signs,len,factors,layout.outerBits,
      (walshWordIndex layout.outerBits freq).val,powers] μ
      (70*layout.outerBits+10+walshSignTableTime layout.outerBits+oracleWalshRankRunTime len+120)
      fun ret mem => ret = ∑ a, binaryWalsh a freq * source a ∧
        (∀ z, Outside signs (2^layout.outerBits) z → Outside factors layout.outerBits z → mem z = μ z) := by
  dsimp only
  apply Meets.of_body hentry
  unfold oracleWalshRankFromFrequencyBody
  have hfit : ((2^layout.outerBits : ℕ) : ℤ) ≤ lim.word := by omega
  have hrank := (walshWordIndex layout.outerBits freq).isLt
  let size := fun i => oracleSparseDigitCount layout.side x.p (seed i)
  let len := ∑ i ∈ Finset.range x.n, size i
  refine Ends.callToThen (walshFrequencyFactors_meets freq hFactors hFactor hfactors hpowers
    hpowerSep hspace hfit (by omega) hpow) ?_ ?_ (by omega) ?_
  · rintro _ mid ⟨_,hload,hframe⟩
    have hreads (row : ℕ) (hr : row < x.n) (j : ℕ) (hj : j < size row) :
        mid (support+(∑ i ∈ Finset.range row, size i)+j) =
          ((row*layout.side+oracleSparseDigit x.p (seed row) j : ℕ) : ℤ) := by
      have hstep : (∑ i ∈ Finset.range (row+1), size i) ≤ len :=
        Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
      rw [Finset.sum_range_succ] at hstep
      rw [hframe _ (by unfold Outside; change Apart support len factors _ at hkeepFactors;
                       unfold Apart at hkeepFactors; omega)]
      exact hread row hr j hj
    refine Ends.callTo (oracleWalshRankWithSigns_meets layout seed freq source hp hone hRun
      hSign hExtend hRank hsigns hfactors hsep hload hspace (by omega)
      hsource hsupport hkeep hreads) ?_ ?_ (by omega) ?_
    · rintro _ out ⟨hvalue,hkeepOut⟩
      exact ⟨hvalue,fun z hz hf => (hkeepOut z hz).trans (hframe z hf)⟩
    · light_side [len,size]
    · light_time
  · light_side
  · light_time

/-- Prepare the frequency decoder's power table by successive doubling. -/
def walshFrequencyPowersBody : Stmt :=
  .set 2 (k 0) ;; .set 3 (k 1) ;;
  .while (v 2 <' v 1) (
    .store (v 0 +' v 2) (v 3) ;;
    .set 3 (v 3 +' v 3) ;;
    .set 2 (v 2 +' k 1)) ;;
  .set 0 (v 3)

theorem walshFrequencyPowers_meets {lim : Limits} {P : Program}
    {d entry dst bits : ℕ} {μ : ℕ → ℤ}
    (hentry : P[entry]? = some walshFrequencyPowersBody)
    (hdst : dst+bits ≤ lim.space) (hword : (lim.space : ℤ) ≤ lim.word)
    (hfit : ((2^bits : ℕ) : ℤ) ≤ lim.word) :
    Meets lim P entry d [dst,bits] μ (30*bits+20) fun ret out =>
      ret = ((2^bits : ℕ) : ℤ) ∧
      (∀ j < bits, out (dst+j) = ((2^j : ℕ) : ℤ)) ∧ SameOutside μ out dst bits := by
  let value : ℕ → ℤ := fun j => ((2^j : ℕ) : ℤ)
  let Inv (j : ℕ) (σ : State) : Prop :=
    σ = ⟨frame [dst,bits,j,value j],wrote μ dst value j⟩
  have hpos : 0 < (2^bits : ℕ) := by positivity
  have hone : (1 : ℤ) ≤ lim.word := by omega
  apply Meets.of_body hentry
  unfold walshFrequencyPowersBody
  light_set (0 : ℤ)
  light_set (1 : ℤ)
  have hloop : Ends lim P d
      (.while (v 2 <' v 1) (
        .store (v 0 +' v 2) (v 3) ;;
        .set 3 (v 3 +' v 3) ;;
        .set 2 (v 2 +' k 1)))
      ⟨frame [dst,bits,0,1],μ⟩ (30*bits+10) (Inv bits) := by
    refine (Ends.while (Q := Inv bits) Inv bits (fun _ => 24) ?_ ?_ ?_).mono ?_
      (fun _ h => h)
    · simp [Inv,value,wrote_zero]
    · intro j σ hj hσ
      change σ = _ at hσ
      subst σ
      have hpowNext : (2^(j+1) : ℕ) ≤ 2^bits :=
        Nat.pow_le_pow_right (by decide) hj
      have hvalue : value (j+1) = value j+value j := by
        simp [value,pow_succ,mul_two]
      have hnextWord : value (j+1) ≤ lim.word := by
        unfold value
        omega
      have hcurr : value j+value j ≤ lim.word := hvalue ▸ hnextWord
      have hnonneg : 0 ≤ value j := Nat.cast_nonneg _
      refine ⟨by light_side,by light_side,?_⟩
      light_store (dst+j) (value j) using Nat.cast_add,value
      light_set (value (j+1)) using hvalue
      light_set ((j+1 : ℕ) : ℤ)
      simp [Inv,setLocal,Nat.cast_add,wrote_succ]
    · intro σ h
      change σ = _ at h
      subst σ
      exact ⟨by light_side,by light_side,rfl⟩
    · simp [Cond.cost,Expr.cost]
      omega
  refine Ends.pieceThen hloop ?_ (by light_time)
  intro σ h
  change σ = _ at h
  subst σ
  have hfit' : value bits ≤ lim.word := hfit
  light_set (value bits)
  refine ⟨rfl,fun j hj => ?_,fun j hj => ?_⟩
  · change wrote μ dst value bits (dst+j) = value j
    exact wrote_done hj
  · change wrote μ dst value bits j = μ j
    exact wrote_rest hj

/-- Read all requested compact supports for one frequency using one shared
sign table. The two descriptor arrays supply the support bases and lengths. -/
def oracleWalshRankBatchBody (pRank : ℕ) : Stmt :=
  .for 5 (v 0) (
    .call pRank [M (v 1 +' v 5),v 3,M (v 2 +' v 5)] 6 ;;
    .store (v 4 +' v 5) (v 6)) ;;
  .set 0 (k 0)

/-- The same support batch, with the sum of the individual support costs. -/
theorem oracleWalshRankBatch_meets_sum {lim : Limits} {P : Program}
    {d entry pRank count ptrs lens signs capacity dst : ℕ} {μ : ℕ → ℤ}
    (ptr len : ℕ → ℕ) (rank : ℕ → ℕ → ℕ) (sign : ℕ → ℤ)
    (hentry : P[entry]? = some (oracleWalshRankBatchBody pRank))
    (hRank : P[pRank]? = some oracleWalshRankRunBody)
    (hptr : ∀ i < count, μ (ptrs+i) = (ptr i : ℤ))
    (hlen : ∀ i < count, μ (lens+i) = (len i : ℤ))
    (hcap : ∀ i < count, ptr i+len i ≤ lim.space)
    (hrank : ∀ i < count, ∀ j < len i, rank i j < capacity ∧
      μ (ptr i+j) = (rank i j : ℤ))
    (hSign : ∀ r < capacity, μ (signs+r) = sign r ∧ |sign r| ≤ 1)
    (hptrSpace : ptrs+count ≤ lim.space) (hlenSpace : lens+count ≤ lim.space)
    (hsignSpace : signs+capacity ≤ lim.space) (hdst : dst+count ≤ lim.space)
    (hptrSep : Apart dst count ptrs count) (hlenSep : Apart dst count lens count)
    (hsignSep : Apart dst count signs capacity)
    (hrankSep : ∀ i < count, Apart dst count (ptr i) (len i))
    (hw : (lim.space : ℤ) ≤ lim.word) (hdepth : d < lim.depth) :
    Meets lim P entry d [count,ptrs,lens,signs,dst] μ
      ((∑ i ∈ Finset.range count, (oracleWalshRankRunTime (len i)+50))+20) fun _ out =>
      (∀ i < count, out (dst+i) = ∑ j ∈ Finset.range (len i), sign (rank i j)) ∧
        SameOutside μ out dst count := by
  apply Meets.of_body hentry
  unfold oracleWalshRankBatchBody Stmt.for
  let value := fun i => ∑ j ∈ Finset.range (len i), sign (rank i j)
  have hvalue (i : ℕ) (hi : i < count) : |value i| ≤ (len i : ℤ) := by
    calc
      _ ≤ ∑ j ∈ Finset.range (len i), |sign (rank i j)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j ∈ Finset.range (len i), (1 : ℤ) := by
        apply Finset.sum_le_sum
        intro j hj
        exact (hSign _ (hrank i hi j (Finset.mem_range.mp hj)).1).2
      _ = _ := by simp
  light_set (0 : ℤ)
  let S (i : ℕ) (scratch : ℤ) : State :=
    ⟨frame [count,ptrs,lens,signs,dst,i,scratch],wrote μ dst value i⟩
  let I (i : ℕ) (σ : State) : Prop := ∃ scratch, σ = S i scratch
  have hloop : Ends lim P d (.while (v 5 <' v 0) (
      (.call pRank [M (v 1 +' v 5),v 3,M (v 2 +' v 5)] 6 ;;
        .store (v 4 +' v 5) (v 6)) ;; .set 5 (v 5 +' k 1)))
      ⟨frame [count,ptrs,lens,signs,dst,0],μ⟩
      ((∑ i ∈ Finset.range count, (oracleWalshRankRunTime (len i)+50))+10) (I count) := by
    refine (Ends.while (Q := I count) I count (fun i => oracleWalshRankRunTime (len i)+40)
      ?_ ?_ ?_).mono ?_ (fun _ h => h)
    · refine ⟨0,?_⟩
      dsimp [S]
      rw [wrote_zero]
      exact congrArg (fun loc => State.mk loc μ)
        (frame_append_zeros [↑count,↑ptrs,↑lens,↑signs,↑dst,0] 1).symm
    · intro i σ hi hσ
      obtain ⟨scratch,rfl⟩ := hσ
      have hSrcSep := hrankSep i hi
      have hPtrRead : wrote μ dst value i (ptrs+i) = (ptr i : ℤ) :=
        (wrote_rest (by unfold Apart at hptrSep; omega)).trans (hptr i hi)
      have hLenRead : wrote μ dst value i (lens+i) = (len i : ℤ) :=
        (wrote_rest (by unfold Apart at hlenSep; omega)).trans (hlen i hi)
      have hPtrCast : ((ptrs : ℤ)+(i : ℤ)).toNat = ptrs+i := by omega
      have hLenCast : ((lens : ℤ)+(i : ℤ)).toNat = lens+i := by omega
      have hSupport := hcap i hi
      have hRun := oracleWalshRankRun_meets (d := d+1) (μ := wrote μ dst value i)
        (rank i) sign hRank hSupport hsignSpace hw
        (fun j hj => ⟨(hrank i hi j hj).1,
          (wrote_rest (by unfold Apart at hSrcSep; omega)).trans (hrank i hi j hj).2⟩)
        (fun r hr => ⟨(wrote_rest (by unfold Apart at hsignSep; omega)).trans (hSign r hr).1,
          (hSign r hr).2⟩)
      have hv := hvalue i hi
      refine ⟨by light_side [S],by light_side [S],?_⟩
      refine Ends.next (oracleWalshRankRunTime (len i)+32) ?_ (by omega)
      refine Ends.callToThen hRun ?_ (by light_side [S,hPtrCast,hLenCast,hPtrRead,hLenRead])
        hdepth (by light_time)
      rintro _ _ ⟨rfl,rfl⟩
      refine Ends.storeTo (dst+i) (value i) ?_ (by light_side [S,value,hv,setLocal,Nat.cast_add])
        (by light_time)
      light_set ((i+1 : ℕ) : ℤ) using S,setLocal
      exact ⟨value i,by simp [S,setLocal,Nat.cast_add,wrote_succ,value]⟩
    · intro σ hσ
      obtain ⟨scratch,rfl⟩ := hσ
      exact ⟨by light_side [S],by light_side [S],⟨scratch,rfl⟩⟩
    · simp only [Cond.cost,Expr.cost]
      have hb : (∑ i ∈ Finset.range count, (1+1+1+1+(oracleWalshRankRunTime (len i)+40))) ≤
          ∑ i ∈ Finset.range count, (oracleWalshRankRunTime (len i)+50) := by
        apply Finset.sum_le_sum
        intro i _
        omega
      omega
  refine Ends.pieceThen hloop ?_ (by light_time)
  rintro _ ⟨scratch,rfl⟩
  exact Ends.setTo 0 ⟨fun j hj => wrote_done (μ := μ) (dst := dst) (f := value) hj,
    sameOutside_wrote (μ := μ) (dst := dst) (f := value) (j := count) le_rfl⟩
    (by light_side [S]) (by light_time)

theorem oracleWalshRankBatch_meets {lim : Limits} {P : Program}
    {d entry pRank count ptrs lens signs capacity dst maxLen : ℕ} {μ : ℕ → ℤ}
    (ptr len : ℕ → ℕ) (rank : ℕ → ℕ → ℕ) (sign : ℕ → ℤ)
    (hentry : P[entry]? = some (oracleWalshRankBatchBody pRank))
    (hRank : P[pRank]? = some oracleWalshRankRunBody)
    (hptr : ∀ i < count, μ (ptrs+i) = (ptr i : ℤ))
    (hlen : ∀ i < count, μ (lens+i) = (len i : ℤ))
    (hcap : ∀ i < count, len i ≤ maxLen ∧ ptr i+len i ≤ lim.space)
    (hrank : ∀ i < count, ∀ j < len i, rank i j < capacity ∧
      μ (ptr i+j) = (rank i j : ℤ))
    (hSign : ∀ r < capacity, μ (signs+r) = sign r ∧ |sign r| ≤ 1)
    (hptrSpace : ptrs+count ≤ lim.space) (hlenSpace : lens+count ≤ lim.space)
    (hsignSpace : signs+capacity ≤ lim.space) (hdst : dst+count ≤ lim.space)
    (hptrSep : Apart dst count ptrs count) (hlenSep : Apart dst count lens count)
    (hsignSep : Apart dst count signs capacity)
    (hrankSep : ∀ i < count, Apart dst count (ptr i) (len i))
    (hw : (lim.space : ℤ) ≤ lim.word) (hdepth : d < lim.depth) :
    Meets lim P entry d [count,ptrs,lens,signs,dst] μ
      (count*(oracleWalshRankRunTime maxLen+50)+20) fun _ out =>
      (∀ i < count, out (dst+i) = ∑ j ∈ Finset.range (len i), sign (rank i j)) ∧
        SameOutside μ out dst count := by
  apply Meets.of_body hentry
  unfold oracleWalshRankBatchBody
  let value := fun i => ∑ j ∈ Finset.range (len i), sign (rank i j)
  let T := oracleWalshRankRunTime maxLen+30
  have hvalue (i : ℕ) (hi : i < count) : |value i| ≤ (len i : ℤ) := by
    calc
      _ ≤ ∑ j ∈ Finset.range (len i), |sign (rank i j)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j ∈ Finset.range (len i), (1 : ℤ) := by
        apply Finset.sum_le_sum
        intro j hj
        exact (hSign _ (hrank i hi j (Finset.mem_range.mp hj)).1).2
      _ = _ := by simp
  refine Ends.next (count*(oracleWalshRankRunTime maxLen+50)+10)
    (Ends.forScratch [6] (fun i mem => mem = wrote μ dst value i) count T
      wrote_zero.symm ?_ ?_ ?_ (by simp) (by simp) (by omega) ?_) ?_
  · intro i loc mem hi hm
    subst mem
    obtain ⟨hLenMax,hSupport⟩ := hcap i hi
    have hSrcSep := hrankSep i hi
    have hPtrRead : wrote μ dst value i (ptrs+i) = (ptr i : ℤ) :=
      (wrote_rest (by unfold Apart at hptrSep; omega)).trans (hptr i hi)
    have hLenRead : wrote μ dst value i (lens+i) = (len i : ℤ) :=
      (wrote_rest (by unfold Apart at hlenSep; omega)).trans (hlen i hi)
    have hRun := oracleWalshRankRun_meets (d := d+1) (μ := wrote μ dst value i) (rank i) sign hRank
      hSupport hsignSpace hw
      (fun j hj => ⟨(hrank i hi j hj).1,
        (wrote_rest (by unfold Apart at hSrcSep; omega)).trans (hrank i hi j hj).2⟩)
      (fun r hr => ⟨(wrote_rest (by unfold Apart at hsignSep; omega)).trans (hSign r hr).1,
        (hSign r hr).2⟩)
    have hFuel : oracleWalshRankRunTime (len i) ≤ oracleWalshRankRunTime maxLen := by
      unfold oracleWalshRankRunTime
      omega
    have hVal := hvalue i hi
    refine Ends.callToThen (hRun.mono hFuel (fun _ _ h => h)) ?_
      (by light_side [hPtrRead,hLenRead]) hdepth (by light_time [T]) 
    rintro _ _ ⟨rfl,rfl⟩
    refine Ends.storeTo (dst+i) (value i) ?_ (by light_side [value,hVal,setLocal]) (by light_time)
    exact wrote_succ (μ := μ) (dst := dst) (f := value) (j := i)
  · intro loc mem hm
    subst mem
    exact Ends.setTo 0 ⟨fun j hj => wrote_done (μ := μ) (dst := dst) (f := value) hj,
      sameOutside_wrote (μ := μ) (dst := dst) (f := value) (j := count) le_rfl⟩
      (by light_side) (by light_time)
  · intros
    light_side
  · light_time [T]
  · light_time

/-- Decode one frequency and share the generated signs across the batch. -/
def oracleWalshFrequencyBatchBody (pFactors pSign pBatch : ℕ) : Stmt :=
  .call pFactors [v 7,v 5,v 8,v 6] 9 ;;
  .call pSign [v 3,v 5,v 6] 9 ;;
  .call pBatch [v 0,v 1,v 2,v 3,v 4] 0

theorem oracleWalshFrequencyBatch_meets {lim : Limits} {P : Program}
    {d entry pFactors pFactor pSign pExtend pBatch pRank
      count ptrs lens signs dst factors bits powers : ℕ} {μ : ℕ → ℤ}
    (freq : Fin bits → Bool) (ptr len : ℕ → ℕ) (rank : ℕ → ℕ → ℕ)
    (hentry : P[entry]? = some (oracleWalshFrequencyBatchBody pFactors pSign pBatch))
    (hFactors : P[pFactors]? = some (walshFrequencyFactorsBody pFactor))
    (hFactor : P[pFactor]? = some walshFrequencyFactorBody)
    (hSign : P[pSign]? = some (walshSignTableBody pExtend))
    (hExtend : P[pExtend]? = some walshSignExtendBody)
    (hBatch : P[pBatch]? = some (oracleWalshRankBatchBody pRank))
    (hRank : P[pRank]? = some oracleWalshRankRunBody)
    (hptr : ∀ i < count, μ (ptrs+i) = (ptr i : ℤ))
    (hlen : ∀ i < count, μ (lens+i) = (len i : ℤ))
    (hcap : ∀ i < count, ptr i+len i ≤ lim.space)
    (hrank : ∀ i < count, ∀ j < len i, rank i j < 2^bits ∧
      μ (ptr i+j) = (rank i j : ℤ))
    (hptrSpace : ptrs+count ≤ lim.space) (hlenSpace : lens+count ≤ lim.space)
    (hsignSpace : signs+2^bits ≤ lim.space) (hdst : dst+count ≤ lim.space)
    (hfactorSpace : factors+bits ≤ lim.space) (hpowers : powers+bits ≤ lim.space)
    (hFactorPower : Apart factors bits powers bits) (hFactorSign : Apart factors bits signs (2^bits))
    (hpow : ∀ j < bits, μ (powers+j) = ((2^j : ℕ) : ℤ))
    (hptrSep : Apart dst count ptrs count) (hlenSep : Apart dst count lens count)
    (hsignSep : Apart dst count signs (2^bits))
    (hrankSep : ∀ i < count, Apart dst count (ptr i) (len i))
    (hPtrFactor : Apart ptrs count factors bits) (hLenFactor : Apart lens count factors bits)
    (hPtrSign : Apart ptrs count signs (2^bits)) (hLenSign : Apart lens count signs (2^bits))
    (hRankFactor : ∀ i < count, Apart (ptr i) (len i) factors bits)
    (hRankSign : ∀ i < count, Apart (ptr i) (len i) signs (2^bits))
    (hw : (lim.space : ℤ) ≤ lim.word) (hdepth : d+1 < lim.depth) :
    let sign : ℕ → ℤ := fun r => if hr : r < 2^bits then
      binaryWalsh ((walshWordIndex bits).symm ⟨r,hr⟩) freq else 0
    Meets lim P entry d [count,ptrs,lens,signs,dst,factors,bits,(walshWordIndex bits freq).val,powers] μ
      (70*bits+10+walshSignTableTime bits+(∑ i ∈ Finset.range count, (oracleWalshRankRunTime (len i)+50))+100)
      fun _ out =>
      (∀ i < count, out (dst+i) = ∑ j ∈ Finset.range (len i), sign (rank i j)) ∧
      (∀ z, Outside factors bits z → Outside signs (2^bits) z → Outside dst count z → out z = μ z) := by
  dsimp only
  apply Meets.of_body hentry
  unfold oracleWalshFrequencyBatchBody
  have hfit : ((2^bits : ℕ) : ℤ) ≤ lim.word := by omega
  have hrankFit := (walshWordIndex bits freq).isLt
  refine Ends.callToThen (walshFrequencyFactors_meets freq hFactors hFactor hfactorSpace
    hpowers hFactorPower hw hfit (by omega) hpow) ?_ ?_ (by omega) ?_
  · rintro _ factored ⟨_,hload,hFrameF⟩
    refine Ends.callToThen (walshSignTable_frequency_meets freq hSign hExtend hdepth
      hsignSpace hfactorSpace hFactorSign hw hload) ?_ ?_ (by omega) ?_
    · rintro _ signed ⟨_,hSigns,hFrameS⟩
      let sign : ℕ → ℤ := fun r => if hr : r < 2^bits then
        binaryWalsh ((walshWordIndex bits).symm ⟨r,hr⟩) freq else 0
      have hkeep (base span : ℕ) (hf : Apart base span factors bits)
          (hs : Apart base span signs (2^bits)) (j : ℕ) (hj : j < span) :
          signed (base+j) = μ (base+j) := by
        unfold Apart at hf hs
        exact (hFrameS _ (by unfold Outside; omega)).trans
          (hFrameF _ (by unfold Outside; omega))
      have hSignReads (r : ℕ) (hr : r < 2^bits) :
          signed (signs+r) = sign r ∧ |sign r| ≤ 1 := by
        simp only [sign, dif_pos hr]
        refine ⟨hSigns ⟨r,hr⟩, ?_⟩
        simp [binaryWalsh, Finset.abs_prod, apply_ite]
      refine Ends.callTo (oracleWalshRankBatch_meets_sum ptr len rank sign hBatch hRank
        (fun i hi => (hkeep ptrs count hPtrFactor hPtrSign i hi).trans (hptr i hi))
        (fun i hi => (hkeep lens count hLenFactor hLenSign i hi).trans (hlen i hi)) hcap
        (fun i hi j hj => ⟨(hrank i hi j hj).1,
          (hkeep (ptr i) (len i) (hRankFactor i hi) (hRankSign i hi) j hj).trans
            (hrank i hi j hj).2⟩) hSignReads hptrSpace hlenSpace hsignSpace hdst
        hptrSep hlenSep hsignSep hrankSep hw (by omega)) ?_ ?_ (by omega) ?_
      · rintro _ out ⟨hValues,hEnd⟩
        exact ⟨hValues,fun z hf hs hd => (hEnd z hd).trans ((hFrameS z hs).trans (hFrameF z hf))⟩
      · light_side
      · light_time
    · light_side
    · light_time
  · light_side
  · light_time

/-- Allocate the power table once before entering the schedule. The schedule
receives its base and bit count alongside the caller's descriptor pointer. -/
def oracleWalshPrepareScheduleBody (pPowers pSchedule : ℕ) : Stmt :=
  .call pPowers [v 0,v 1] 3 ;;
  .call pSchedule [v 2,v 0,v 1] 0

theorem oracleWalshPrepareSchedule_meets {lim : Limits} {P : Program}
    {d entry pPowers pSchedule powers bits ctx fuel : ℕ} {μ : ℕ → ℤ}
    (Q : ℤ → (ℕ → ℤ) → Prop)
    (hentry : P[entry]? = some (oracleWalshPrepareScheduleBody pPowers pSchedule))
    (hPowers : P[pPowers]? = some walshFrequencyPowersBody)
    (hpowers : powers+bits ≤ lim.space) (hword : (lim.space : ℤ) ≤ lim.word)
    (hfit : ((2^bits : ℕ) : ℤ) ≤ lim.word) (hctx : (ctx : ℤ) ≤ lim.word)
    (hdepth : d < lim.depth)
    (hSchedule : ∀ mid, (∀ j < bits, mid (powers+j) = ((2^j : ℕ) : ℤ)) →
      SameOutside μ mid powers bits →
      Meets lim P pSchedule (d+1) [ctx,powers,bits] mid fuel Q) :
    Meets lim P entry d [powers,bits,ctx] μ (fuel+30*bits+65) Q := by
  apply Meets.of_body hentry
  unfold oracleWalshPrepareScheduleBody
  refine Ends.callToThen (walshFrequencyPowers_meets (d := d+1) hPowers hpowers hword hfit)
    ?_ ?_ hdepth ?_
  · rintro _ mid ⟨_,htable,hf⟩
    exact Ends.callTo (hSchedule mid htable hf) (by simpa) (by light_side) hdepth (by light_time)
  · light_side
  · light_time

/-- Visit a compact frequency list. The runtime context holds the number
of scheduled frequencies followed by their rank-array address. -/
def oracleWalshVisitFrequenciesBody (pVisit : ℕ) : Stmt :=
  .set 3 (M (v 0)) ;;
  .set 4 (M (v 0 +' k 1)) ;;
  .for 5 (v 3) (.call pVisit [v 0,v 1,v 2,v 5,M (v 4 +' v 5)] 6) ;;
  .set 0 (k 0)

theorem oracleWalshVisitFrequencies_meets {lim : Limits} {P : Program}
    {d entry pVisit ctx powers bits ranks count fuel : ℕ} {μ : ℕ → ℤ}
    (rank : ℕ → ℕ) (inv : ℕ → (ℕ → ℤ) → Prop)
    (hentry : P[entry]? = some (oracleWalshVisitFrequenciesBody pVisit))
    (hcount : μ ctx = (count : ℤ)) (hranks : μ (ctx+1) = (ranks : ℤ))
    (hCtx : ctx+2 ≤ lim.space) (hRSpace : ranks+count ≤ lim.space)
    (hPowers : powers+bits ≤ lim.space) (hfit : ((2^bits : ℕ) : ℤ) ≤ lim.word)
    (hword : (lim.space : ℤ) ≤ lim.word) (hdepth : d < lim.depth)
    (hinit : inv 0 μ)
    (hload : ∀ i < count, ∀ mem, inv i mem → mem (ranks+i) = (rank i : ℤ))
    (hbound : ∀ i < count, rank i < 2^bits)
    (hvisit : ∀ i < count, ∀ mem, inv i mem →
      Meets lim P pVisit (d+1) [ctx,powers,bits,i,rank i] mem fuel
        (fun _ out => inv (i+1) out)) :
    Meets lim P entry d [ctx,powers,bits] μ (count*(fuel+30)+40)
      (fun ret out => ret = 0 ∧ inv count out) := by
  have hone : 1 ≤ lim.word := by omega
  have hcast : ((ctx : ℤ)+1).toNat = ctx+1 := by omega
  apply Meets.of_body hentry
  unfold oracleWalshVisitFrequenciesBody
  light_set (count : ℤ) using hcount
  light_set (ranks : ℤ) using hcast,hranks
  refine Ends.next (count*(fuel+30)+15)
    (Ends.forScratch [6] inv count (fuel+20) hinit ?_ ?_ ?_
      (by simp) (by simp) (by omega) ?_) ?_
  · intro i loc mem hi hm
    have hread := hload i hi mem hm
    have hRank := hbound i hi
    exact Ends.callTo (hvisit i hi mem hm) (fun _ _ h => h)
      (by light_side [hread]) hdepth (by light_time)
  · intro loc mem hm
    exact Ends.setTo 0 ⟨rfl,hm⟩ (by light_side) (by light_time)
  · intros
    light_side
  · light_time
  · light_time

/-- Load the current frequency's batch descriptor. Context field two is the
base of the five-word descriptor rows. -/
def oracleWalshVisitFrequencyBatchBody (pBatch : ℕ) : Stmt :=
  .set 5 (M (v 0 +' k 2) +' k 5 *' v 3) ;;
  .call pBatch [M (v 5),M (v 5 +' k 1),M (v 5 +' k 2),M (v 5 +' k 3),M (v 5 +' k 4),
    M (v 0 +' k 3),v 2,v 4,v 1] 0

theorem oracleWalshVisitFrequencyBatch_meets {lim : Limits} {P : Program}
    {d entry pBatch ctx powers bits table index rank count ptrs lens signs dst factors T : ℕ}
    {μ : ℕ → ℤ} {Q : ℤ → (ℕ → ℤ) → Prop}
    (hentry : P[entry]? = some (oracleWalshVisitFrequencyBatchBody pBatch))
    (hCtx : ctx+4 ≤ lim.space) (hRow : table+5*index+5 ≤ lim.space)
    (hPowers : powers+bits ≤ lim.space) (hfit : ((2^bits : ℕ) : ℤ) ≤ lim.word)
    (hRank : rank < 2^bits) (hWord : (lim.space : ℤ) ≤ lim.word) (hFive : 5 ≤ lim.word)
    (hdepth : d < lim.depth)
    (hTable : μ (ctx+2) = (table : ℤ))
    (hFactors : μ (ctx+3) = (factors : ℤ)) (hFactorsSpace : factors+bits ≤ lim.space)
    (hCount : μ (table+5*index) = (count : ℤ))
    (hPtrs : μ (table+5*index+1) = (ptrs : ℤ))
    (hLens : μ (table+5*index+2) = (lens : ℤ))
    (hSigns : μ (table+5*index+3) = (signs : ℤ))
    (hDst : μ (table+5*index+4) = (dst : ℤ))
    (_hFields : ∀ v ∈ ([count,ptrs,lens,signs,dst] : List ℕ), (v : ℤ) ≤ lim.word)
    (hBatch : Meets lim P pBatch (d+1) [count,ptrs,lens,signs,dst,factors,bits,rank,powers] μ T Q) :
    Meets lim P entry d [ctx,powers,bits,index,rank] μ (T+90) Q := by
  apply Meets.of_body hentry
  unfold oracleWalshVisitFrequencyBatchBody
  have hc2 : ((ctx : ℤ)+2).toNat = ctx+2 := by omega
  have hc3 : ((ctx : ℤ)+3).toNat = ctx+3 := by omega
  let row := table+5*index
  have hRowCast : (row : ℤ) = (table : ℤ)+5*(index : ℤ) := by
    simp [row,Nat.cast_add,Nat.cast_mul]
  have h1 : ((row : ℤ)+1).toNat = row+1 := by omega
  have h2 : ((row : ℤ)+2).toNat = row+2 := by omega
  have h3 : ((row : ℤ)+3).toNat = row+3 := by omega
  have h4 : ((row : ℤ)+4).toNat = row+4 := by omega
  have hrowWord : (row : ℤ) ≤ lim.word := by have h : row+5 ≤ lim.space := hRow; omega
  have hrowSpace : row+5 ≤ lim.space := hRow
  have hNonneg : 0 ≤ (row : ℤ) := Nat.cast_nonneg _
  have hCountW := _hFields count (by simp)
  have hPtrsW := _hFields ptrs (by simp)
  have hLensW := _hFields lens (by simp)
  have hSignsW := _hFields signs (by simp)
  have hDstW := _hFields dst (by simp)
  change μ row = (count : ℤ) at hCount
  change μ (row+1) = (ptrs : ℤ) at hPtrs
  change μ (row+2) = (lens : ℤ) at hLens
  change μ (row+3) = (signs : ℤ) at hSigns
  change μ (row+4) = (dst : ℤ) at hDst
  light_set (row : ℤ) using hc2,hTable,hRowCast
  exact Ends.callTo hBatch (fun _ _ h => h)
    (by light_side [hc3,hFactors,hCount,hPtrs,hLens,hSigns,hDst,h1,h2,h3,h4])
    hdepth (by light_time)

/-- Charge each frequency visit individually using the same executable loop. -/
theorem oracleWalshVisitFrequencies_meets_sum {lim : Limits} {P : Program}
    {d entry pVisit ctx powers bits ranks count : ℕ} {μ : ℕ → ℤ}
    (rank fuel : ℕ → ℕ) (inv : ℕ → (ℕ → ℤ) → Prop)
    (hentry : P[entry]? = some (oracleWalshVisitFrequenciesBody pVisit))
    (hcount : μ ctx = (count : ℤ)) (hranks : μ (ctx+1) = (ranks : ℤ))
    (hCtx : ctx+2 ≤ lim.space) (hRSpace : ranks+count ≤ lim.space)
    (hPowers : powers+bits ≤ lim.space) (hfit : ((2^bits : ℕ) : ℤ) ≤ lim.word)
    (hword : (lim.space : ℤ) ≤ lim.word) (hdepth : d < lim.depth)
    (hinit : inv 0 μ)
    (hload : ∀ i < count, ∀ mem, inv i mem → mem (ranks+i) = (rank i : ℤ))
    (hbound : ∀ i < count, rank i < 2^bits)
    (hvisit : ∀ i < count, ∀ mem, inv i mem →
      Meets lim P pVisit (d+1) [ctx,powers,bits,i,rank i] mem (fuel i)
        (fun _ out => inv (i+1) out)) :
    Meets lim P entry d [ctx,powers,bits] μ ((∑ i ∈ Finset.range count, (fuel i+30))+40)
      (fun ret out => ret = 0 ∧ inv count out) := by
  have hone : 1 ≤ lim.word := by omega
  have hcast : ((ctx : ℤ)+1).toNat = ctx+1 := by omega
  apply Meets.of_body hentry
  unfold oracleWalshVisitFrequenciesBody Stmt.for
  light_set (count : ℤ) using hcount
  light_set (ranks : ℤ) using hcast,hranks
  light_set (0 : ℤ)
  let S (j : ℕ) (scratch : ℤ) (mem : ℕ → ℤ) : State :=
    ⟨frame [ctx,powers,bits,count,ranks,j,scratch],mem⟩
  let I (j : ℕ) (σ : State) := ∃ scratch mem, σ = S j scratch mem ∧ inv j mem
  have hloop : Ends lim P d (.while (v 5 <' v 3)
      (.call pVisit [v 0,v 1,v 2,v 5,M (v 4 +' v 5)] 6 ;; .set 5 (v 5 +' k 1)))
      ⟨frame [ctx,powers,bits,count,ranks,0],μ⟩
      ((∑ i ∈ Finset.range count, (fuel i+30))+10) (I count) := by
    refine (Ends.while (Q := I count) I count (fun i => fuel i+26) ?_ ?_ ?_).mono ?_
      (fun _ h => h)
    · refine ⟨0,μ,?_,hinit⟩
      exact congrArg (fun loc => State.mk loc μ)
        (frame_append_zeros [↑ctx,↑powers,↑bits,↑count,↑ranks,0] 1).symm
    · intro j σ hj hσ
      obtain ⟨scratch,mem,rfl,hm⟩ := hσ
      have hread := hload j hj mem hm
      have hRank := hbound j hj
      have haddr : ((ranks : ℤ)+(j : ℤ)).toNat = ranks+j := by omega
      refine ⟨by light_side [S],by light_side [S],?_⟩
      light_call (hvisit j hj mem hm) using S,hread,haddr with ret out hout
      light_set ((j+1 : ℕ) : ℤ)
      exact ⟨ret,out,by simp [S,setLocal,Nat.cast_add],hout⟩
    · intro σ hσ
      obtain ⟨scratch,mem,rfl,hm⟩ := hσ
      exact ⟨by light_side [S],by light_side [S],⟨scratch,mem,rfl,hm⟩⟩
    · simp only [Cond.cost,Expr.cost]
      have hb : (∑ i ∈ Finset.range count, (1+1+1+1+(fuel i+26))) ≤
          ∑ i ∈ Finset.range count, (fuel i+30) := by
        apply Finset.sum_le_sum
        intro i _
        omega
      omega
  refine Ends.pieceThen hloop ?_ (by light_time)
  rintro _ ⟨scratch,mem,rfl,hm⟩
  exact Ends.setTo 0 ⟨rfl,hm⟩ (by light_side [S]) (by light_time)

/-- Initialize powers once, then traverse the scheduled frequency ranks
with a separate fuel allowance for each visit. -/
theorem oracleWalshPrepareAndVisitFrequencies_meets {lim : Limits} {P : Program}
    {d entry pPowers pSchedule pVisit ctx powers bits ranks count : ℕ} {μ : ℕ → ℤ}
    (rank fuel : ℕ → ℕ) (inv : ℕ → (ℕ → ℤ) → Prop)
    (hentry : P[entry]? = some (oracleWalshPrepareScheduleBody pPowers pSchedule))
    (hPowersProgram : P[pPowers]? = some walshFrequencyPowersBody)
    (hSchedule : P[pSchedule]? = some (oracleWalshVisitFrequenciesBody pVisit))
    (hcount : μ ctx = (count : ℤ)) (hranks : μ (ctx+1) = (ranks : ℤ))
    (hCtx : ctx+2 ≤ lim.space) (hRSpace : ranks+count ≤ lim.space)
    (hPowers : powers+bits ≤ lim.space) (hfit : ((2^bits : ℕ) : ℤ) ≤ lim.word)
    (hword : (lim.space : ℤ) ≤ lim.word) (hdepth : d+1 < lim.depth)
    (hsep : Apart ctx 2 powers bits)
    (hinit : ∀ mem, (∀ j < bits, mem (powers+j) = ((2^j : ℕ) : ℤ)) →
      SameOutside μ mem powers bits → inv 0 mem)
    (hload : ∀ i < count, ∀ mem, inv i mem → mem (ranks+i) = (rank i : ℤ))
    (hbound : ∀ i < count, rank i < 2^bits)
    (hvisit : ∀ i < count, ∀ mem, inv i mem →
      Meets lim P pVisit (d+2) [ctx,powers,bits,i,rank i] mem (fuel i)
        (fun _ out => inv (i+1) out)) :
    Meets lim P entry d [powers,bits,ctx] μ
      ((∑ i ∈ Finset.range count, (fuel i+30))+30*bits+105)
      (fun ret out => ret = 0 ∧ inv count out) := by
  have hctx : (ctx : ℤ) ≤ lim.word := by omega
  refine (oracleWalshPrepareSchedule_meets (fuel := (∑ i ∈ Finset.range count, (fuel i+30))+40)
    _ hentry hPowersProgram hPowers hword hfit hctx
    (by omega) ?_).mono (by omega) (fun _ _ h => h)
  intro mid htable hFrame
  have hCtxKeep (j : ℕ) (hj : j < 2) : mid (ctx+j) = μ (ctx+j) :=
    hFrame _ (by unfold Apart at hsep; unfold Outside; omega)
  have hc : mid ctx = (count : ℤ) := by simpa using (hCtxKeep 0 (by decide)).trans hcount
  have hr := (hCtxKeep 1 (by decide)).trans hranks
  exact oracleWalshVisitFrequencies_meets_sum rank fuel inv hSchedule hc hr hCtx hRSpace
    hPowers hfit hword hdepth (hinit mid htable hFrame) hload hbound hvisit

/-- The frequency traversal pays one table-generation charge per scheduled
frequency, one fixed charge per compact support, and a linear charge in
the total number of live ranks. -/
theorem oracleWalshFrequencySchedule_fuel_eq (bits frequencies : ℕ)
    (supports : ℕ → ℕ) (len : ℕ → ℕ → ℕ) :
    (∑ f ∈ Finset.range frequencies,
      (70*bits+10+walshSignTableTime bits+
        (∑ i ∈ Finset.range (supports f), (oracleWalshRankRunTime (len f i)+50))+100+90+30))
      +30*bits+105 =
      frequencies*(70*bits+walshSignTableTime bits+230) +
        70*(∑ f ∈ Finset.range frequencies, supports f) +
        38*(∑ f ∈ Finset.range frequencies, ∑ i ∈ Finset.range (supports f), len f i) +
        30*bits+105 := by
  have hsupport (f : ℕ) :
      (∑ i ∈ Finset.range (supports f), (oracleWalshRankRunTime (len f i)+50)) =
        70*supports f+38*(∑ i ∈ Finset.range (supports f), len f i) := by
    simp only [oracleWalshRankRunTime, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, Nat.cast_id, Finset.mul_sum]
    ring
  simp only [hsupport]
  have heq (f : ℕ) :
      70*bits+10+walshSignTableTime bits+
        (70*supports f+38*(∑ i ∈ Finset.range (supports f), len f i))+100+90+30 =
      (70*bits+walshSignTableTime bits+230)+
        (70*supports f+38*(∑ i ∈ Finset.range (supports f), len f i)) := by ring
  simp only [heq]
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, Nat.cast_id, Finset.mul_sum]
  ring

end APSPResearch

end

/-! ### merged from `OracleWalshLocatorRankRAM` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light
open scoped Matrix

/-- XOR-fold the column bits whose corresponding word symbols match. -/
def walshLocatorRowParity (word : ℕ → ℕ) (column : ℕ → Bool) (letter : ℕ) : ℕ → Bool
  | 0 => false
  | j+1 => if word j = letter ∧ column j = true then !(walshLocatorRowParity word column letter j)
           else walshLocatorRowParity word column letter j

def walshLocatorBitWord (b : Bool) : ℤ := if b then 1 else 0

/-- Read a row and the raw selector word; toggle only for a matching
symbol in a nonzero matrix column. -/
def walshLocatorParityRowBody : Stmt :=
  .for 5 (v 2)
    (.ite (M (v 1 +' v 5) =' v 3)
      (.ite (M (v 0 +' v 5) =' k 1) (.set 4 (k 1 -' v 4)) .skip) .skip) ;;
  .set 0 (v 4)

def walshLocatorParityRowTime (cols : ℕ) : ℕ := 60*cols+20

theorem walshLocatorParityRow_meets
    {lim : Limits} {P : Program} {d entry ptr row cols letter : ℕ} {μ : ℕ → ℤ}
    (word : ℕ → ℕ) (column : ℕ → Bool)
    (he : P[entry]? = some walshLocatorParityRowBody)
    (hWord : ∀ j < cols, μ (ptr+j) = (word j : ℤ))
    (hRow : ∀ j < cols, μ (row+j) = walshLocatorBitWord (column j))
    (hFit : ∀ j < cols, (word j : ℤ) ≤ lim.word)
    (hPtr : ptr+cols ≤ lim.space) (hSpace : row+cols ≤ lim.space)
    (hSpaceWord : (lim.space : ℤ) ≤ lim.word)
    (_hLetter : (letter : ℤ) ≤ lim.word) (hone : 1 ≤ lim.word) :
    Meets lim P entry d [row,ptr,cols,letter] μ (walshLocatorParityRowTime cols) (fun ret mem =>
      ret = walshLocatorBitWord (walshLocatorRowParity word column letter cols) ∧ mem = μ) := by
  apply Meets.of_body he
  unfold walshLocatorParityRowBody walshLocatorParityRowTime
  let state := fun j b => State.mk (frame [row,ptr,cols,letter,walshLocatorBitWord b,j]) μ
  refine Ends.next (60*cols+10)
    (Ends.for (fun j σ => σ = state j (walshLocatorRowParity word column letter j)) cols 48
      ?_ ?_ ?_ ?_ (by omega) ?_) ?_
  · change (⟨Function.update (frame [row,ptr,cols,letter]) 5 0, μ⟩ : State) = state 0 false
    congr 1
    funext i
    have hframe := frame_append_zeros [↑row,↑ptr,↑cols,↑letter] 2
    rw [Function.update_apply]
    by_cases hi : i = 5
    · subst i
      rfl
    · simpa [state, hi, walshLocatorBitWord] using congrFun hframe.symm i
  · rintro j σ hj _ rfl
    have hW := hWord j hj
    have hR := hRow j hj
    have hF := hFit j hj
    have hWz : μ ((ptr : ℤ)+(j : ℤ)).toNat = (word j : ℤ) := by
      change μ ((ptr+j : ℕ) : ℤ).toNat = _
      simpa only [Int.toNat_natCast] using hW
    have hRz : μ ((row : ℤ)+(j : ℤ)).toNat = walshLocatorBitWord (column j) := by
      change μ ((row+j : ℕ) : ℤ).toNat = _
      simpa only [Int.toNat_natCast] using hR
    have hcol : 0 ≤ walshLocatorBitWord (column j) ∧ walshLocatorBitWord (column j) ≤ 1 := by
      cases column j <;> simp [walshLocatorBitWord]
    let b := walshLocatorRowParity word column letter j
    have hb : 0 ≤ walshLocatorBitWord b ∧ walshLocatorBitWord b ≤ 1 := by
      cases b <;> simp [walshLocatorBitWord]
    refine Ends.iteLast ?_ ?_ (by light_side [state,hWz]) (by light_time)
    · intro hh
      have hmatch' : word j = letter := by
        simpa [state, Cond.Holds, Expr.val, frame, hWz, hW] using hh
      refine Ends.iteLast ?_ ?_ (by light_side [state,hRz]) (by light_time)
      · intro hcoef
        have hc : column j = true := by
          have he : walshLocatorBitWord (column j) = 1 := by
            simpa [state, Cond.Holds, Expr.val, frame, hRz, hR] using hcoef
          cases h : column j <;> simp [h,walshLocatorBitWord] at he ⊢
        refine Ends.setTo (walshLocatorBitWord (!b)) ?_ (by cases hB : walshLocatorRowParity word column letter j <;> light_side [state,b,hB,walshLocatorBitWord]) (by light_time)
        simp [state,setLocal,update_frame_setLocal,walshLocatorRowParity,hmatch',hc,b]
      · intro hcoef
        have hc : column j ≠ true := by
          intro ht
          apply hcoef
          simp [state, Cond.Holds, Expr.val, frame, hR, ht, walshLocatorBitWord]
        refine Ends.skip ?_
        simp [state,update_frame_setLocal,walshLocatorRowParity,hc]
    · intro hh
      have hn : word j ≠ letter := by
        simpa [state, Cond.Holds, Expr.val, frame, hWz, hW] using hh
      refine Ends.skip ?_
      simp [state,update_frame_setLocal,walshLocatorRowParity,hn]
  · rintro _ _ rfl
    exact Ends.setTo (walshLocatorBitWord (walshLocatorRowParity word column letter cols)) ⟨rfl,rfl⟩
      (by cases walshLocatorRowParity word column letter cols <;> light_side [state,walshLocatorBitWord])
      (by light_time)
  · rintro _ _ _ _ rfl
    light_side [state]
  · light_time
  · light_time


/-- Evaluate every binary locator row, accumulating the little-endian
rank with powers generated in registers. -/
def walshLocatorRankBody (pRow : ℕ) : Stmt :=
  .set 6 (k 1) ;;
  .for 7 (v 4)
    (.call pRow [v 0 +' v 7 *' v 2,v 1,v 2,v 3] 8 ;;
      .set 5 (v 5 +' v 8 *' v 6) ;;
      .set 6 (v 6 +' v 6)) ;;
  .set 0 (v 5)

def walshLocatorRankTime (rows cols : ℕ) : ℕ :=
  rows*(walshLocatorParityRowTime cols+55)+30

theorem walshLocatorRank_meets
    {lim : Limits} {P : Program} {d entry pRow matrix ptr rows cols letter : ℕ} {μ : ℕ → ℤ}
    (word : ℕ → ℕ) (column : ℕ → ℕ → Bool) (freq : Fin rows → Bool)
    (he : P[entry]? = some (walshLocatorRankBody pRow))
    (hRowCode : P[pRow]? = some walshLocatorParityRowBody)
    (hDepth : d < lim.depth)
    (hWord : ∀ j < cols, μ (ptr+j) = (word j : ℤ))
    (hMatrix : ∀ i < rows, ∀ j < cols,
      μ (matrix+i*cols+j) = walshLocatorBitWord (column i j))
    (hParity : ∀ i : Fin rows, walshLocatorRowParity word (column i.val) letter cols = freq i)
    (hFit : ∀ j < cols, (word j : ℤ) ≤ lim.word)
    (hPtr : ptr+cols ≤ lim.space) (hSpace : matrix+rows*cols ≤ lim.space)
    (hSpaceWord : (lim.space : ℤ) ≤ lim.word)
    (hLetter : (letter : ℤ) ≤ lim.word)
    (hRows : (rows : ℤ) ≤ lim.word) (hPow : ((2^rows : ℕ) : ℤ) ≤ lim.word) :
    Meets lim P entry d [matrix,ptr,cols,letter,rows] μ (walshLocatorRankTime rows cols)
      (fun ret mem => ret = ((walshWordIndex rows freq).val : ℤ) ∧ mem = μ) := by
  apply Meets.of_body he
  have hOne : 1 ≤ lim.word := by
    have hp : (1 : ℤ) ≤ ((2^rows : ℕ) : ℤ) := by exact_mod_cast Nat.one_le_two_pow
    omega
  let state := fun (i : ℕ) (scratch : ℤ) => State.mk
    (frame [matrix,ptr,cols,letter,rows,walshFrequencyPrefix freq i,((2^i : ℕ) : ℤ),i,scratch]) μ
  let Inv := fun i σ => ∃ scratch, σ = state i scratch
  unfold walshLocatorRankBody walshLocatorRankTime
  light_set (1 : ℤ)
  refine Ends.next (rows*(walshLocatorParityRowTime cols+55)+20)
    (Ends.for Inv rows (walshLocatorParityRowTime cols+43) ?_ ?_ ?_ ?_ hRows ?_) ?_
  · refine ⟨0, ?_⟩
    simp [state,update_frame_setLocal,setLocal,walshFrequencyPrefix]
    exact (frame_append_zeros [↑matrix,↑ptr,↑cols,↑letter,↑rows,0,1,0] 1).symm
  · rintro i σ hi _ ⟨scratch,rfl⟩
    have hn : (i+1)*cols ≤ rows*cols := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul,Nat.one_mul] at hn
    let row := matrix+i*cols
    have hRowSpace : row+cols ≤ lim.space := by dsimp [row]; omega
    have hrowAddr : (row : ℤ) = (matrix : ℤ)+(i : ℤ)*(cols : ℤ) := by simp [row]
    have hMul : (i : ℤ)*(cols : ℤ) ≤ lim.word := by
      have hfit : i*cols ≤ lim.space := by omega
      exact (by exact_mod_cast hfit : (i : ℤ)*(cols : ℤ) ≤ lim.space).trans hSpaceWord
    have hcall := walshLocatorParityRow_meets (d := d+1) word (column i) hRowCode
      hWord (hMatrix i hi) hFit hPtr hRowSpace hSpaceWord hLetter hOne
    light_call hcall using state,hrowAddr with ret mem hpost
    obtain ⟨hret,rfl⟩ := hpost
    rw [hParity ⟨i,hi⟩] at hret
    subst ret
    have hPrefix : walshFrequencyPrefix freq (i+1) =
        walshFrequencyPrefix freq i + if freq ⟨i,hi⟩ then 2^i else 0 := by
      unfold walshFrequencyPrefix
      rw [Finset.sum_range_succ, dif_pos hi]
    have hp' : ((2^(i+1) : ℕ) : ℤ) ≤ lim.word :=
      (by exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (by omega : i+1 ≤ rows) :
        ((2^(i+1) : ℕ) : ℤ) ≤ ((2^rows : ℕ) : ℤ)).trans hPow
    have hbound : (walshFrequencyPrefix freq (i+1) : ℤ) ≤ lim.word :=
      (by exact_mod_cast (walshFrequencyPrefix_lt freq (i+1)).le : _ ≤ ((2^(i+1) : ℕ) : ℤ)).trans hp'
    have hbit : (walshFrequencyPrefix freq (i+1) : ℤ) =
        (walshFrequencyPrefix freq i : ℤ)+walshLocatorBitWord (freq ⟨i,hi⟩)*((2^i : ℕ) : ℤ) := by
      rw [hPrefix]
      cases freq ⟨i,hi⟩ <;> simp [walshLocatorBitWord]
    have hbitBounds : 0 ≤ walshLocatorBitWord (freq ⟨i,hi⟩)*((2^i : ℕ) : ℤ) ∧
        walshLocatorBitWord (freq ⟨i,hi⟩)*((2^i : ℕ) : ℤ) ≤ lim.word := by
      constructor
      · cases freq ⟨i,hi⟩ <;> simp [walshLocatorBitWord]
      · have := Nat.cast_nonneg (α := ℤ) (walshFrequencyPrefix freq i)
        omega
    have hPower : ((2^(i+1) : ℕ) : ℤ) = ((2^i : ℕ) : ℤ)+((2^i : ℕ) : ℤ) := by
      rw [pow_succ, Nat.mul_two, Nat.cast_add]
    have hbitLow : 0 ≤ walshLocatorBitWord (freq ⟨i,hi⟩)*(2 : ℤ)^i := by
      exact_mod_cast hbitBounds.1
    have hbitHigh : walshLocatorBitWord (freq ⟨i,hi⟩)*(2 : ℤ)^i ≤ lim.word := by
      exact_mod_cast hbitBounds.2
    have hbitZ : (walshFrequencyPrefix freq (i+1) : ℤ) =
        (walshFrequencyPrefix freq i : ℤ)+walshLocatorBitWord (freq ⟨i,hi⟩)*(2 : ℤ)^i := by
      exact_mod_cast hbit
    light_set (walshFrequencyPrefix freq (i+1) : ℤ) using state,hbit,hbitZ
    have hPowerFit : (2 : ℤ)^i+(2 : ℤ)^i ≤ lim.word := by
      have hh : (2 : ℤ)^(i+1) ≤ lim.word := by exact_mod_cast hp'
      simpa [pow_succ,mul_two] using hh
    have hPowerNonneg : 0 ≤ (2 : ℤ)^i := by positivity
    light_set ((2^(i+1) : ℕ) : ℤ) using state,hPower
    refine ⟨?_,walshLocatorBitWord (freq ⟨i,hi⟩),?_⟩
    · simp [setLocal]
    · simp [state,update_frame_setLocal,setLocal, Nat.cast_add]
  · rintro _ _ ⟨scratch,rfl⟩
    have hfit : (walshFrequencyPrefix freq rows : ℤ) ≤ lim.word :=
      (by exact_mod_cast (walshFrequencyPrefix_lt freq rows).le : _ ≤ ((2^rows : ℕ) : ℤ)).trans hPow
    refine Ends.setTo (walshFrequencyPrefix freq rows) ⟨?_,rfl⟩ (by light_side [state]) (by light_time)
    simp [setLocal,walshFrequencyPrefix_full]
  · rintro _ _ _ _ ⟨scratch,rfl⟩
    light_side [state]
  · light_time
  · light_time


/-- The XOR computation is the matching-symbol dot product over ZMod 2. -/
theorem walshLocatorRowParity_zmod (word : ℕ → ℕ) (column : ℕ → Bool) (letter j : ℕ) :
    walshBitEquiv (walshLocatorRowParity word column letter j) =
      ∑ i ∈ Finset.range j, if word i = letter then walshBitEquiv (column i) else 0 := by
  induction j with
  | zero => simp [walshLocatorRowParity, walshBitEquiv]
  | succ j ih =>
    rw [walshLocatorRowParity, Finset.sum_range_succ, ← ih]
    by_cases hw : word j = letter
    · cases hc : column j <;>
        cases hb : walshLocatorRowParity word column letter j <;>
        (simp [hw,walshBitEquiv]; try decide)
    · simp [hw]

/-- Store a ZMod 2 entry as the bit tested by the machine. -/
theorem walshLocatorBitWord_val (z : ZMod 2) :
    walshLocatorBitWord (walshBitEquiv.symm z) = (z.val : ℤ) := by
  fin_cases z <;> decide

/-- Run a rectangular binary locator matrix on a raw word stored as its
integer symbols, and return its exact natural Walsh frequency rank. -/
theorem walshLocatorRank_matvec_meets
    {lim : Limits} {P : Program} {d entry pRow matrix ptr rows cols letters : ℕ} {μ : ℕ → ℤ}
    (word : Fin cols → Fin letters) (A : Matrix (Fin rows) (Fin cols) (ZMod 2))
    (letter : Fin letters)
    (he : P[entry]? = some (walshLocatorRankBody pRow))
    (hRowCode : P[pRow]? = some walshLocatorParityRowBody)
    (hDepth : d < lim.depth)
    (hWord : ∀ j : Fin cols, μ (ptr+j.val) = ((word j).val : ℤ))
    (hMatrix : ∀ (i : Fin rows) (j : Fin cols), μ (matrix+i.val*cols+j.val) = ((A i j).val : ℤ))
    (hFit : (letters : ℤ) ≤ lim.word)
    (hPtr : ptr+cols ≤ lim.space) (hSpace : matrix+rows*cols ≤ lim.space)
    (hSpaceWord : (lim.space : ℤ) ≤ lim.word)
    (hRows : (rows : ℤ) ≤ lim.word) (hPow : ((2^rows : ℕ) : ℤ) ≤ lim.word) :
    let address := (walshVectorEquiv rows).symm (A *ᵥ fun j => walshBitEquiv (decide (word j = letter)))
    Meets lim P entry d [matrix,ptr,cols,letter.val,rows] μ (walshLocatorRankTime rows cols)
      (fun ret mem => ret = ((walshWordIndex rows address).val : ℤ) ∧ mem = μ) := by
  intro address
  let w : ℕ → ℕ := fun j => if h : j < cols then (word ⟨j,h⟩).val else 0
  let c : ℕ → ℕ → Bool := fun i j =>
    if hi : i < rows then if hj : j < cols then walshBitEquiv.symm (A ⟨i,hi⟩ ⟨j,hj⟩) else false
    else false
  have hParity (i : Fin rows) : walshLocatorRowParity w (c i.val) letter.val cols = address i := by
    apply walshBitEquiv.injective
    rw [walshLocatorRowParity_zmod, ← Fin.sum_univ_eq_sum_range]
    change _ = (walshVectorEquiv rows address) i
    dsimp only [address]
    rw [Equiv.apply_symm_apply]
    change (∑ j : Fin cols, if w j.val = letter.val then walshBitEquiv (c i.val j.val) else 0) =
      (A *ᵥ fun j => walshBitEquiv (decide (word j = letter))) i
    rw [Matrix.mulVec, dotProduct]
    apply Finset.sum_congr rfl
    intro j _
    have hEq : (word j).val = letter.val ↔ word j = letter := Fin.ext_iff.symm
    have h1 : walshBitEquiv true = 1 := rfl
    have h0 : walshBitEquiv false = 0 := rfl
    by_cases hj : word j = letter <;>
      simp [w,c,i.isLt,j.isLt,hEq,hj,h1,h0]
  exact walshLocatorRank_meets w c address he hRowCode hDepth
    (fun j hj => by simpa [w,hj] using hWord ⟨j,hj⟩)
    (fun i hi j hj => by simpa [c,hi,hj,walshLocatorBitWord_val] using hMatrix ⟨i,hi⟩ ⟨j,hj⟩)
    hParity
    (fun j hj => by simp only [w,dif_pos hj]; have := (word ⟨j,hj⟩).isLt; omega)
    hPtr hSpace hSpaceWord (by have := letter.isLt; omega) hRows hPow


/-- Compute both middle coordinates and the outer frequency from the raw
selector words. Right reads swap the middle coordinates at packing time.
The sink receives its context followed by the packed middle and frequency. -/
def walshBandLocatorRanksBody (pRank pSink : ℕ) : Stmt :=
  .call pRank [v 0,v 2,v 6,k 3,v 4] 10 ;;
  .call pRank [v 0,v 3,v 6,k 2,v 4] 11 ;;
  .call pRank [v 1,v 3,v 6,k 1,v 5] 12 ;;
  .ite (v 8 =' k 1)
    (.call pSink [v 9,v 10 +' v 7 *' v 11,v 12] 0)
    (.call pSink [v 9,v 11 +' v 7 *' v 10,v 12] 0)

theorem walshBandLocatorRanks_meets
    {lim : Limits} {P : Program} {depth entry pRank pRow pSink gamma xi normalPtr oppositePtr M k ctx fuel : ℕ}
    {μ : ℕ → ℤ} {Q : ℤ → (ℕ → ℤ) → Prop}
    (right : Bool)
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2))
    (Ξ : Matrix (Fin k) (Fin (M+k)) (ZMod 2))
    (normal : Fin (M+k) → Fin 4) (opposite : Fin (M+k) → Fin 3)
    (he : P[entry]? = some (walshBandLocatorRanksBody pRank pSink))
    (hRank : P[pRank]? = some (walshLocatorRankBody pRow))
    (hRow : P[pRow]? = some walshLocatorParityRowBody)
    (hDepth : depth+1 < lim.depth)
    (hN : ∀ j : Fin (M+k), μ (normalPtr+j.val) = ((normal j).val : ℤ))
    (hO : ∀ j : Fin (M+k), μ (oppositePtr+j.val) = ((opposite j).val : ℤ))
    (hΓ : ∀ (i : Fin M) (j : Fin (M+k)), μ (gamma+i.val*(M+k)+j.val) = ((Γ i j).val : ℤ))
    (hΞ : ∀ (i : Fin k) (j : Fin (M+k)), μ (xi+i.val*(M+k)+j.val) = ((Ξ i j).val : ℤ))
    (hNormal : normalPtr+(M+k) ≤ lim.space) (hOpp : oppositePtr+(M+k) ≤ lim.space)
    (hGamma : gamma+M*(M+k) ≤ lim.space) (hXi : xi+k*(M+k) ≤ lim.space)
    (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hFour : 4 ≤ lim.word) (_hCtx : (ctx : ℤ) ≤ lim.word)
    (hInnerPow : ((2^M*2^M : ℕ) : ℤ) ≤ lim.word)
    (hOuterPow : ((2^k : ℕ) : ℤ) ≤ lim.word)
    (hSink :
      let h := (walshRawAddress Γ normal 3, walshRawAddress Γ opposite 2)
      let f := walshRawAddress Ξ opposite 1
      Meets lim P pSink (depth+1) [ctx, (walshMiddleLayout M (if right then h.swap else h)).val,
        (walshWordIndex k f).val] μ fuel Q) :
    Meets lim P entry depth [gamma,xi,normalPtr,oppositePtr,M,k,((M+k : ℕ) : ℤ),
      ((2^M : ℕ) : ℤ),walshLocatorBitWord right,ctx] μ
      (2*walshLocatorRankTime M (M+k)+walshLocatorRankTime k (M+k)+fuel+115) Q := by
  apply Meets.of_body he
  have hM : (M : ℤ) ≤ lim.word := by omega
  have hK : (k : ℤ) ≤ lim.word := by omega
  have hMPow : ((2^M : ℕ) : ℤ) ≤ lim.word := by
    have hh : 2^M ≤ (2 : ℕ)^M*2^M := Nat.le_mul_of_pos_right _ (by positivity)
    exact (by exact_mod_cast hh : ((2^M : ℕ) : ℤ) ≤ ((2^M*2^M : ℕ) : ℤ)).trans hInnerPow
  let a := (walshWordIndex M (walshRawAddress Γ normal 3)).val
  let b := (walshWordIndex M (walshRawAddress Γ opposite 2)).val
  let f := (walshWordIndex k (walshRawAddress Ξ opposite 1)).val
  have hA : a < 2^M := (walshWordIndex M _).isLt
  have hB : b < 2^M := (walshWordIndex M _).isLt
  have hF : f < 2^k := (walshWordIndex k _).isLt
  have ha := walshLocatorRank_matvec_meets (d := depth+1) normal Γ 3 hRank hRow (by omega)
    hN hΓ hFour hNormal hGamma hSpace hM hMPow
  have hb := walshLocatorRank_matvec_meets (d := depth+1) opposite Γ 2 hRank hRow (by omega)
    hO hΓ (by omega) hOpp hGamma hSpace hM hMPow
  have hf := walshLocatorRank_matvec_meets (d := depth+1) opposite Ξ 1 hRank hRow (by omega)
    hO hΞ (by omega) hOpp hXi hSpace hK hOuterPow
  change Meets lim P pRank (depth+1) _ μ _ (fun ret mem => ret = (a : ℤ) ∧ mem = μ) at ha
  change Meets lim P pRank (depth+1) _ μ _ (fun ret mem => ret = (b : ℤ) ∧ mem = μ) at hb
  change Meets lim P pRank (depth+1) _ μ _ (fun ret mem => ret = (f : ℤ) ∧ mem = μ) at hf
  have hAfit : (a : ℤ) ≤ lim.word := by omega
  have hBfit : (b : ℤ) ≤ lim.word := by omega
  have hFfit : (f : ℤ) ≤ lim.word := by omega
  have hLeft : b+2^M*a < 2^M*2^M := by
    have hh := Nat.mul_le_mul_left (2^M) (Nat.succ_le_of_lt hA)
    rw [Nat.mul_succ] at hh
    omega
  have hRight : a+2^M*b < 2^M*2^M := by
    have hh := Nat.mul_le_mul_left (2^M) (Nat.succ_le_of_lt hB)
    rw [Nat.mul_succ] at hh
    omega
  have hLeftZ : (b : ℤ)+((2^M : ℕ) : ℤ)*(a : ℤ) ≤ lim.word :=
    (by exact_mod_cast hLeft.le : _ ≤ ((2^M*2^M : ℕ) : ℤ)).trans hInnerPow
  have hRightZ : (a : ℤ)+((2^M : ℕ) : ℤ)*(b : ℤ) ≤ lim.word :=
    (by exact_mod_cast hRight.le : _ ≤ ((2^M*2^M : ℕ) : ℤ)).trans hInnerPow
  have hLeftFit : (b : ℤ)+(2 : ℤ)^M*(a : ℤ) ≤ lim.word := by exact_mod_cast hLeftZ
  have hRightFit : (a : ℤ)+(2 : ℤ)^M*(b : ℤ) ≤ lim.word := by exact_mod_cast hRightZ
  have hLeft0 : 0 ≤ (2 : ℤ)^M*(a : ℤ) := by positivity
  have hRight0 : 0 ≤ (2 : ℤ)^M*(b : ℤ) := by positivity
  unfold walshBandLocatorRanksBody
  light_call ha using walshLocatorBitWord with rA mem hpa
  obtain ⟨hra,hma⟩ := hpa
  subst mem
  subst rA
  light_call hb using walshLocatorBitWord with rB mem hpb
  obtain ⟨hrb,hmb⟩ := hpb
  subst mem
  subst rB
  light_call hf using walshLocatorBitWord with rF mem hpf
  obtain ⟨hrf,hmf⟩ := hpf
  subst mem
  subst rF
  refine Ends.iteLast ?_ ?_ (by cases right <;> light_side [walshLocatorBitWord]) (by light_time)
  · intro hh
    have hr : right = true := by
      cases right <;> simp [Cond.Holds, Expr.val, frame, setLocal, walshLocatorBitWord] at hh ⊢
    have hSink' : Meets lim P pSink (depth+1)
        [ctx,((a+2^M*b : ℕ) : ℤ),f] μ fuel Q := by
      simp only [hr, ite_true] at hSink
      exact hSink
    exact Ends.callTo hSink' (fun _ _ h => h) (by light_side [Nat.cast_add,Nat.cast_mul])
      (by omega) (by light_time)
  · intro hh
    have hr : right = false := by
      cases right <;> simp [Cond.Holds, Expr.val, frame, setLocal, walshLocatorBitWord] at hh ⊢
    have hSink' : Meets lim P pSink (depth+1)
        [ctx,((b+2^M*a : ℕ) : ℤ),f] μ fuel Q := by
      simp only [hr, Bool.false_eq_true, ite_false] at hSink
      exact hSink
    exact Ends.callTo hSink' (fun _ _ h => h) (by light_side [Nat.cast_add,Nat.cast_mul])
      (by omega) (by light_time)


/-- Load static lookup fields from the caller's context while forwarding
the computed middle and frequency ranks directly in registers.
The context is [base, n, p, width, start, vertices, fr, powers, bits]. -/
def walshRankedLookupContextBody (pLookup : ℕ) : Stmt :=
  .call pLookup [M (v 0),M (v 0 +' k 1),M (v 0 +' k 2),M (v 0 +' k 3),
    M (v 0 +' k 4),M (v 0 +' k 5),v 1,v 2,M (v 0 +' k 6),M (v 0 +' k 7),M (v 0 +' k 8)] 0

theorem walshRankedLookupContext_meets
    {lim : Limits} {P : Program} {d entry pLookup ctx rank freq fuel : ℕ}
    {μ : ℕ → ℤ} {Q : ℤ → (ℕ → ℤ) → Prop}
    (he : P[entry]? = some (walshRankedLookupContextBody pLookup))
    (hDepth : d < lim.depth) (hRegion : ctx+9 ≤ lim.space)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (_hEight : 8 ≤ lim.word)
    (_hRank : (rank : ℤ) ≤ lim.word) (_hFreq : (freq : ℤ) ≤ lim.word)
    (hFields : ∀ j < 9, |μ (ctx+j)| ≤ lim.word)
    (hLookup : Meets lim P pLookup (d+1)
      [μ ctx, μ (ctx+1), μ (ctx+2), μ (ctx+3), μ (ctx+4), μ (ctx+5), rank,freq,
        μ (ctx+6), μ (ctx+7), μ (ctx+8)] μ fuel Q) :
    Meets lim P entry d [ctx,rank,freq] μ (fuel+50) Q := by
  apply Meets.of_body he
  unfold walshRankedLookupContextBody
  refine Ends.callTo hLookup (fun _ _ h => h) ?_ hDepth (by light_time)
  have h0 : |μ ctx| ≤ lim.word := by simpa using hFields 0 (by decide)
  have h1 := hFields 1 (by decide)
  have h2 := hFields 2 (by decide)
  have h3 := hFields 3 (by decide)
  have h4 := hFields 4 (by decide)
  have h5 := hFields 5 (by decide)
  have h6 := hFields 6 (by decide)
  have h7 := hFields 7 (by decide)
  have h8 := hFields 8 (by decide)
  have hIndex (z : ℤ) (hz : 0 ≤ z) : ((ctx : ℤ)+z).toNat = ctx+z.toNat := by omega
  light_side [hIndex _ (by decide : (0 : ℤ) ≤ 1), hIndex _ (by decide : (0 : ℤ) ≤ 2),
    hIndex _ (by decide : (0 : ℤ) ≤ 3), hIndex _ (by decide : (0 : ℤ) ≤ 4),
    hIndex _ (by decide : (0 : ℤ) ≤ 5), hIndex _ (by decide : (0 : ℤ) ≤ 6),
    hIndex _ (by decide : (0 : ℤ) ≤ 7), hIndex _ (by decide : (0 : ℤ) ≤ 8)]

end APSPResearch

end

/-! ### merged from `OracleWalshLocatorBudget` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2 Filter

/-- Exact fuel of the three locator maps, context load, and ranked lookup. -/
def walshBandLookupFuel (M k rank p bits : ℕ) : ℕ :=
  2*walshLocatorRankTime M (M+k)+walshLocatorRankTime k (M+k)+
    (emodTime rank p+exactQuotientTime bits+walshNativeLookupTime+90+50)+115

theorem walshBandLookupFuel_logSq_le {n M k rank p bits : ℕ}
    (_hn : 2 ≤ n) (hM : M ≤ 3*(Nat.log 2 n+1)) (hk : k ≤ 3*(Nat.log 2 n+1))
    (hrank : rank < n^5) (hbits : bits ≤ Nat.log 2 n+1) :
    walshBandLookupFuel M k rank p bits ≤ 4586*(Nat.log 2 n+1)^2 := by
  let L := Nat.log 2 n+1
  have hL : 1 ≤ L := by unfold L; omega
  have hcol : M+k ≤ 6*L := by omega
  have hrow : 2*M+k ≤ 9*L := by omega
  have hmul : (2*M+k)*(60*(M+k)+75) ≤ (9*L)*(360*L+75) :=
    Nat.mul_le_mul hrow (by omega)
  have hpow : n^5 ≤ 2^(5*L) := by
    rw [Nat.mul_comm 5 L, pow_mul]
    exact Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le 5
  have hlookup := walshRankedLookupFuel_binary_le (p := p) (bits := bits) (hrank.trans_le hpow)
  have hLsq : L ≤ L^2 := by
    simpa only [pow_two, Nat.mul_one] using Nat.mul_le_mul_left L hL
  have hLsq1 := hL.trans hLsq
  have hbitsL : bits ≤ L := hbits
  change walshBandLookupFuel M k rank p bits ≤ 4586*L^2
  calc
    _ = (2*M+k)*(60*(M+k)+75) +
        (emodTime rank p+exactQuotientTime bits+walshNativeLookupTime+90)+255 := by
      unfold walshBandLookupFuel walshLocatorRankTime walshLocatorParityRowTime
      ring
    _ ≤ (9*L)*(360*L+75)+(43*(5*L)+29*bits+172)+255 :=
      Nat.add_le_add_right (Nat.add_le_add hmul hlookup) _
    _ ≤ _ := by nlinarith only [hLsq, hLsq1, hbitsL]

theorem walshUnitLocatorDim_le {x : OracleInst} {index : ℕ} (hp : 0 < x.p) (_hn : 0 < x.n)
    (hsn : x.s ≤ x.n) (hpn : x.p ≤ x.n^2) :
    let layout := oracleUnitPackedLayout x index hp
    layout.middleBits ≤ 3*(Nat.log 2 x.n+1) ∧ layout.outerBits ≤ 3*(Nat.log 2 x.n+1) := by
  intro layout
  let L := Nat.log 2 x.n+1
  have hpow : x.n^3 ≤ 2^(3*L) := by
    rw [Nat.mul_comm 3 L, pow_mul]
    exact Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide : 1 < 2) x.n).le 3
  have hnp : x.n*x.p ≤ x.n^3 := by
    calc
      _ ≤ x.n*x.n^2 := Nat.mul_le_mul_left x.n hpn
      _ = _ := by ring
  have hside := (oracleUnitSide_bounds hp).2.1
  constructor
  · change Nat.clog 4 (x.s*x.p) ≤ 3*L
    apply (Nat.clog_le_iff_le_pow (by decide : 1 < 4)).mpr
    exact ((Nat.mul_le_mul_right _ hsn).trans (hnp.trans hpow)).trans
      (Nat.pow_le_pow_left (by decide : 2 ≤ 4) _)
  · change Nat.clog 2 (x.n*oracleUnitSide x.p) ≤ 3*L
    exact (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
      ((Nat.mul_le_mul_left _ hside).trans (hnp.trans hpow))

/-- Charge the actual three locator maps and coefficient lookup together.
The available exponent allowance absorbs their squared logarithmic cost. -/
theorem walshUnitBandLookupScheduleFuel_le {Job : Type*} (C δ : ℝ) (hC : 0 ≤ C) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ (x : OracleInst) (hp : 0 < x.p),
      x.n = n → 0 < x.s → x.s ≤ n → x.p ≤ n^2 →
      ∀ (calls : Finset Job) (index : Job → ℕ)
        (middle : ∀ j, FoldMiddle (oracleUnitPackedLayout x (index j) hp).middleBits) (rate : ℝ),
        (calls.card : ℝ) ≤ C*(n : ℝ)^rate →
        (∑ j ∈ calls, (walshBandLookupFuel
          (oracleUnitPackedLayout x (index j) hp).middleBits (oracleUnitPackedLayout x (index j) hp).outerBits
          (walshMiddleLayout _ (middle j)).val x.p (Nat.size n) : ℝ)) ≤
          (C*(4586*(2/Real.log 2)^2))*(n : ℝ)^(rate+δ) := by
  let D : ℝ := 4586*(2/Real.log 2)^2
  have hD : 0 ≤ D := by unfold D; positivity
  have hlog := (isLittleO_log_rpow_rpow_atTop 2 hδ).eventuallyLE
  have hlogNat := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually hlog
  filter_upwards [hlogNat, eventually_ge_atTop (2 : ℕ)] with n hsmall hn
  intro x hp hx hs hsn hpn calls index middle rate hcount
  let L := Nat.log 2 n+1
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hpos : (0 : ℝ) < n := zero_lt_one.trans_le hnR
  have hnonneg : 0 ≤ (n : ℝ)^δ := Real.rpow_nonneg hpos.le _
  have hnlog : Real.log n ^ 2 ≤ (n : ℝ)^δ := by
    apply (le_abs_self _).trans
    simpa [Real.rpow_two, Real.norm_eq_abs, abs_of_nonneg hnonneg] using hsmall
  have hLlog : (L : ℝ) ≤ 2/Real.log 2*Real.log n := by
    have h := APSP.PriceCertificate.equalityStageBudget_log_le (degree := 1) hn (show n ≤ n^1 by simp)
    norm_num [L] at h ⊢
    exact h
  have hLsquared : (L : ℝ)^2 ≤ (2/Real.log 2*Real.log n)^2 :=
    pow_le_pow_left₀ (by positivity) hLlog 2
  have hsize : Nat.size n ≤ L := Nat.size_le.mpr (Nat.lt_pow_succ_log_self (by decide) n)
  have hcall (j : Job) : walshBandLookupFuel
      (oracleUnitPackedLayout x (index j) hp).middleBits (oracleUnitPackedLayout x (index j) hp).outerBits
      (walshMiddleLayout _ (middle j)).val x.p (Nat.size n) ≤ 4586*L^2 := by
    obtain ⟨hm,hk⟩ := walshUnitLocatorDim_le (index := index j) hp (by omega)
      (by simpa only [hx] using hsn) (by simpa only [hx] using hpn)
    rw [hx] at hm hk
    refine walshBandLookupFuel_logSq_le hn hm hk ?_ hsize
    rw [← hx]
    exact walshUnitMiddleRank_lt_pow_five hp (by omega) hs (by omega)
      (by simpa only [hx] using hpn) (middle j)
  calc
    _ ≤ ∑ _j ∈ calls, 4586*(L : ℝ)^2 := Finset.sum_le_sum (fun j _ => by exact_mod_cast hcall j)
    _ = (calls.card : ℝ)*(4586*(L : ℝ)^2) := by simp
    _ ≤ (calls.card : ℝ)*(D*(Real.log n)^2) := by
      rw [show D*(Real.log n)^2 = 4586*(2/Real.log 2*Real.log n)^2 by unfold D; ring]
      gcongr
    _ ≤ (C*(n : ℝ)^rate)*(D*(n : ℝ)^δ) := by gcongr
    _ = (C*D)*(n : ℝ)^(rate+δ) := by rw [Real.rpow_add hpos]; ring

end APSPResearch

end

/-! ### merged from `OracleModulusOne` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2

/-- Every integer satisfies the modulus-one divisibility test. Thus each
block's count is its live vertex extent, independently of the matrices. -/
theorem oracleCntOf_one (n s i : ℕ) (AB BC AC : List ℤ) :
    cntOf n s 1 AB BC AC i = min s (n-(i/(n*n))*s) := by
  let b := i/(n*n)
  have hSet : (Finset.range n).filter
      (fun c => InBlock n s b c ∧ (1 : ℤ) ∣ triSum n AB BC AC (i%(n*n)) c) =
      Finset.Ico (b*s) (min n ((b+1)*s)) := by
    ext c
    simp [InBlock,Finset.mem_Ico]
    omega
  simp only [cntOf,Nat.cast_one]
  rw [hSet,Nat.card_Ico]
  rw [Nat.add_mul,Nat.one_mul]
  change min n (b*s+s)-b*s = min s (n-b*s)
  omega

/-- Write one repeated count, using the existing verified linear pass. -/
def oracleOneFillBody : Stmt :=
  pass 3 (v 0) (v 1) (v 2) ;;
  .set 0 (k 0)

def oracleOneFillTime (count : ℕ) : ℕ := 13*count+15

theorem oracleOneFill_meets {lim : Limits} {P : Program}
    {d entry count dst value : ℕ} {μ : ℕ → ℤ}
    (he : P[entry]? = some oracleOneFillBody)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hDst : dst+count ≤ lim.space)
    (_hValue : (value : ℤ) ≤ lim.word) :
    Meets lim P entry d [count,dst,value] μ (oracleOneFillTime count)
      (fun ret out => ret = 0 ∧ (∀ i < count, out (dst+i) = (value : ℤ)) ∧
        SameOutside μ out dst count) := by
  apply Meets.of_body he
  unfold oracleOneFillBody oracleOneFillTime
  refine Ends.next (13*count+6) ((Ends.pass (c := 3) (x := 0) (y := 1) (e := v 2)
    (T := 13*count+6) (fun _ => (value : ℤ)) (fun i hi => by
      simp [Expr.Safe,Expr.val])
    (Q := fun σ => σ.mem = wrote μ dst (fun _ => (value : ℤ)) count ∧
      σ.loc = Function.update (frame [count,dst,value]) 3 count)
    ⟨rfl,rfl⟩ hSpace hDst rfl rfl).mono le_rfl ?_) (by omega)
  rintro ⟨loc,mem⟩ ⟨rfl,rfl⟩
  rw [update_frame_setLocal]
  exact Ends.setTo 0 ⟨rfl,fun _ hi => wrote_done (μ := μ) (f := fun _ => (value : ℤ)) hi,
    fun _ hi => wrote_rest (μ := μ) (f := fun _ => (value : ℤ)) hi⟩ (by light_side) (by light_time)

/-- Select the live extent of one block and fill its n² entries. -/
def oracleOneBlockBody (pFill : ℕ) : Stmt :=
  .ite (v 2 <' v 3)
    (.call pFill [v 0,v 1,v 2] 0)
    (.call pFill [v 0,v 1,v 3] 0)

theorem oracleOneBlock_meets {lim : Limits} {P : Program}
    {d entry pFill count dst remaining s : ℕ} {μ : ℕ → ℤ}
    (he : P[entry]? = some (oracleOneBlockBody pFill))
    (hFill : P[pFill]? = some oracleOneFillBody) (hDepth : d < lim.depth)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hDst : dst+count ≤ lim.space)
    (hRem : (remaining : ℤ) ≤ lim.word) (hS : (s : ℤ) ≤ lim.word) :
    Meets lim P entry d [count,dst,remaining,s] μ (oracleOneFillTime count+30)
      (fun ret out => ret = 0 ∧
        (∀ i < count, out (dst+i) = ((min s remaining : ℕ) : ℤ)) ∧
        SameOutside μ out dst count) := by
  apply Meets.of_body he
  unfold oracleOneBlockBody
  refine Ends.iteLast ?_ ?_ (by light_side) (by light_time)
  · intro h
    have hh : remaining < s := by
      have h' : (remaining : ℤ) < (s : ℤ) := by simpa [Cond.Holds,Expr.val,frame] using h
      exact_mod_cast h'
    rw [min_eq_right hh.le]
    exact Ends.callTo (oracleOneFill_meets hFill hSpace hDst hRem) (fun _ _ h => h)
      (by light_side) hDepth (by light_time)
  · intro h
    have hh : s ≤ remaining := by
      have h' : ¬ (remaining : ℤ) < (s : ℤ) := by simpa [Cond.Holds,Expr.val,frame] using h
      exact_mod_cast (le_of_not_gt h')
    rw [min_eq_left hh]
    exact Ends.callTo (oracleOneFill_meets hFill hSpace hDst hS) (fun _ _ h => h)
      (by light_side) hDepth (by light_time)

/-- Same ABI as the counting oracle. At modulus one it never reads input
matrix entries and writes one constant row per live middle block. -/
def oracleModulusOneBody (pCount pBlock : ℕ) : Stmt :=
  .call pCount [v 0,v 5] 9 ;;
  .set 10 (v 0 *' v 0) ;;
  .for 11 (v 9) (
    .call pBlock [v 10,v 7 +' v 11 *' v 10,v 0 -' v 11 *' v 5,v 5] 12) ;;
  .set 0 (k 0)

def oracleModulusOneTime (n s : ℕ) : ℕ :=
  let blocks := walshNativeBlockCount n s
  13*(blocks*(n*n))+110*blocks+100

theorem oracleModulusOne_meets {lim : Limits} {P : Program}
    {d entry pCount pBlock pFill fr : ℕ} {x : OracleInst} {μ : ℕ → ℤ}
    (he : P[entry]? = some (oracleModulusOneBody pCount pBlock))
    (hCount : P[pCount]? = some walshRuntimeBlockCountBody)
    (hBlock : P[pBlock]? = some (oracleOneBlockBody pFill))
    (hFill : P[pFill]? = some oracleOneFillBody)
    (hp : x.p = 1) (hPre : x.Pre μ fr)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hFree : fr ≤ lim.space)
    (hOne : 1 ≤ lim.word) (hDepth : d+1 < lim.depth) :
    Meets lim P entry d [x.n,x.U,x.ab,x.bc,x.ac,x.s,x.p,x.cnt,fr] μ
      (oracleModulusOneTime x.n x.s) (oracleTask.Post x μ fr) := by
  let blocks := walshNativeBlockCount x.n x.s
  let width := x.n*x.n
  let count := blocks*width
  let args : List ℤ := [x.n,x.U,x.ab,x.bc,x.ac,x.s,x.p,x.cnt,fr]
  have hs := hPre.s_pos
  have hsn := hPre.s_le
  have hn : 0 < x.n := hs.trans hsn
  have hlive := (walshNativeBlockCount_live (n := x.n) hs).1
  have hCover := (walshNativeBlockCount_live (n := x.n) hs).2
  have hBlocksPos : 0 < blocks := by change x.n ≤ blocks*x.s at hCover; by_contra! h; simp [show blocks = 0 by omega] at hCover; omega
  have hLen : x.len = count := rfl
  have hCap : x.cnt+count ≤ lim.space := by rw [← hLen]; exact hPre.belowCnt.trans hFree
  have hWidth : 0 < width := Nat.mul_pos hn hn
  have hWidthL : width ≤ count := by simpa only [Nat.one_mul] using Nat.mul_le_mul_right width hBlocksPos
  have hBlocksL : blocks ≤ count := by simpa only [Nat.mul_one] using Nat.mul_le_mul_left blocks hWidth
  have hNL : x.n ≤ width := by simpa only [Nat.mul_one] using Nat.mul_le_mul_left x.n hn
  have hNW : (x.n : ℤ) ≤ lim.word := by omega
  have hSW : (x.s : ℤ) ≤ lim.word := by omega
  have hBW : (blocks : ℤ) ≤ lim.word := by omega
  have hWidthW : (width : ℤ) ≤ lim.word := by omega
  let Inv (j : ℕ) (mem : ℕ → ℤ) :=
    (∀ b < j, ∀ i < width, mem (x.cnt+b*width+i) = ((min x.s (x.n-b*x.s) : ℕ) : ℤ)) ∧
    SameOutside μ mem x.cnt count
  apply Meets.of_body he
  unfold oracleModulusOneBody oracleModulusOneTime
  refine Ends.callToThen (walshRuntimeBlockCount_meets (d := d+1) (μ := μ) hCount hs hNW hSW)
    ?_ (by light_side [args]) (by omega) (by light_time [blocks,width,walshRuntimeBlockCountTime])
  rintro _ start ⟨rfl,hsame⟩
  subst start
  have hMul13 : blocks*(13*width) = 13*(blocks*width) := Nat.mul_left_comm _ _ _
  simp only [walshRuntimeBlockCountTime]
  have hWidthW' : (x.n : ℤ)*(x.n : ℤ) ≤ lim.word := by exact_mod_cast hWidthW
  light_set (width : ℤ) using width,Nat.cast_mul
  refine Ends.next (blocks*(oracleOneFillTime width+62)+10)
    (Ends.forScratch [12] Inv blocks (oracleOneFillTime width+54)
      ⟨by simp,SameOn.refl⟩ ?_ ?_ ?_ (by simp) (by simp) hBW ?_) ?_
  · intro j loc mem hj hInv
    have hL : j*x.s < x.n := hlive j hj
    let dst := x.cnt+j*width
    let rem := x.n-j*x.s
    have hEnd : dst+width ≤ x.cnt+count := by
      have h := Nat.mul_le_mul_right width (Nat.succ_le_of_lt hj)
      rw [Nat.succ_mul] at h
      dsimp [dst,count]
      omega
    have hSub : (rem : ℤ) = (x.n : ℤ)-(j : ℤ)*(x.s : ℤ) := by
      dsimp [rem]
      rw [Nat.cast_sub hL.le,Nat.cast_mul]
    have hProd : (j : ℤ)*(x.s : ℤ) ≤ lim.word :=
      (by exact_mod_cast hL.le : (j : ℤ)*(x.s : ℤ) ≤ (x.n : ℤ)).trans hNW
    have hAddr : ((x.cnt : ℤ)+(j : ℤ)*(width : ℤ)) ≤ lim.word := by
      have h : dst ≤ lim.space := by omega
      exact (by exact_mod_cast h : (x.cnt : ℤ)+(j : ℤ)*(width : ℤ) ≤ (lim.space : ℤ)).trans hSpace
    have hMul : (j : ℤ)*(width : ℤ) ≤ lim.word := by omega
    have hRun := oracleOneBlock_meets (d := d+1) (μ := mem) (remaining := rem) hBlock
      hFill (by omega) hSpace (hEnd.trans hCap) (by dsimp [rem]; omega) hSW
    refine Ends.callTo hRun ?_ (by light_side [args,dst,hSub,Nat.cast_add,Nat.cast_mul]) (by omega) (by light_time)
    rintro _ out ⟨_,hRows,hFrame⟩
    have hInv' : Inv (j+1) out := by
      refine ⟨?_,?_⟩
      · intro b hb i hi
        by_cases heq : b = j
        · subst b
          simpa only [dst,rem] using hRows i hi
        · have hB : (b+1)*width ≤ j*width := Nat.mul_le_mul_right _ (by omega)
          rw [Nat.add_mul,Nat.one_mul] at hB
          have hO : Outside dst width (x.cnt+b*width+i) := Or.inl (by dsimp [dst]; omega)
          exact (hFrame _ hO).trans (hInv.1 b (by omega) i hi)
      · intro z hz
        exact (hFrame _ (by unfold Outside at hz ⊢; dsimp [dst] at *; omega)).trans (hInv.2 _ hz)
    exact hInv'
  · intro loc mem hMem
    refine Ends.setTo 0 ?_ (by light_side)
      (by light_time [oracleOneFillTime,Nat.mul_add,hMul13,blocks,width])
    refine ⟨?_,fun i hi => hMem.2 i (hLen ▸ hi.2)⟩
    intro i hi
    have hi' : i < count := by simpa [cntList,count,blocks,width,walshNativeBlockCount] using hi
    have hb : i/width < blocks := (Nat.div_lt_iff_lt_mul hWidth).mpr hi'
    have hj : i%width < width := Nat.mod_lt _ hWidth
    have hSplit : i/width*width+i%width = i := by
      simpa [Nat.mul_comm] using Nat.div_add_mod i width
    have hData := hMem.1 (i/width) hb (i%width) hj
    rw [Nat.add_assoc,hSplit] at hData
    simpa only [cntList,List.getElem_map,List.getElem_range,hp,oracleCntOf_one,width] using hData
  · intro
    light_side
  · simp only [Expr.cost]
    have hm := Nat.mul_le_mul_left blocks (show 1+(oracleOneFillTime width+54)+7 ≤
      oracleOneFillTime width+62 by omega)
    omega
  · light_time [oracleOneFillTime,Nat.mul_add,hMul13,blocks,width]

/-- The initialization's repeated-count writes fit the saved full-fold
endpoint with the same strict margin as the native count-payload copy. -/
theorem oracleModulusOneTime_saved {n s : ℕ} (hn : 1 ≤ n) (hs : 0 < s)
    (hBlock : (n : ℝ)^(4460277595135337/10^17 : ℝ) ≤ 2*(s : ℝ)) :
    (oracleModulusOneTime n s : ℝ) ≤
      864*(n : ℝ)^(29913519478954/10^13-1/10^12 : ℝ) := by
  let blocks := walshNativeBlockCount n s
  let count := blocks*(n*n)
  have hLive := (walshNativeBlockCount_live (n := n) hs).2
  have hB : 1 ≤ blocks := by
    change n ≤ blocks*s at hLive
    by_contra! h
    have h0 : blocks = 0 := by omega
    simp [h0] at hLive
    omega
  have hWidth : 1 ≤ n*n := Nat.mul_le_mul hn hn
  have hLC : blocks ≤ count := by
    simpa only [count,Nat.mul_one] using Nat.mul_le_mul_left blocks hWidth
  have hT : oracleModulusOneTime n s ≤ 16*(16*count+6) := by
    change 13*count+110*blocks+100 ≤ _
    omega
  have hCopy := APSP.PriceCertificate.savedFullFoldCopyWork_le n s hn hs hBlock
  change ((16*count+6 : ℕ) : ℝ) ≤ _ at hCopy
  calc
    _ ≤ (16 : ℝ)*((16*count+6 : ℕ) : ℝ) := by exact_mod_cast hT
    _ ≤ 16*(54*(n : ℝ)^(29913519478954/10^13-1/10^12 : ℝ)) :=
      mul_le_mul_of_nonneg_left hCopy (by norm_num)
    _ = _ := by ring

theorem oracleModulusOneTime_witness {n : ℕ} (hn : 1 ≤ n) :
    (oracleModulusOneTime n (fullFoldWitnessBlock n) : ℝ) ≤
      864*(n : ℝ)^(29913519478954/10^13-1/10^12 : ℝ) := by
  obtain ⟨hLo,_,hPos,_⟩ := fullFoldWitnessBlock_bounds hn
  apply oracleModulusOneTime_saved hn hPos
  unfold fullFoldWitnessBlockExponent at hLo
  have h : (fullFoldWitnessBlock n : ℝ) ≤ 2*(fullFoldWitnessBlock n : ℝ) := by
    have hh : (0 : ℝ) ≤ fullFoldWitnessBlock n := by positivity
    linarith
  norm_num at hLo ⊢
  exact hLo.trans h

/-- Choose the linear modulus-one initialization or the general oracle
without changing the host's original nine-argument ABI. -/
def oracleModulusDispatchBody (pOne pMany : ℕ) : Stmt :=
  .ite (v 6 =' k 1)
    (.call pOne [v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8] 0)
    (.call pMany [v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8] 0)

theorem oracleModulusDispatch_meets {lim : Limits} {P : Program}
    {d entry pOne pMany pCount pBlock pFill fr generalTime : ℕ} {x : OracleInst} {μ : ℕ → ℤ}
    (he : P[entry]? = some (oracleModulusDispatchBody pOne pMany))
    (hOneCode : P[pOne]? = some (oracleModulusOneBody pCount pBlock))
    (hCount : P[pCount]? = some walshRuntimeBlockCountBody)
    (hBlock : P[pBlock]? = some (oracleOneBlockBody pFill))
    (hFill : P[pFill]? = some oracleOneFillBody)
    (hGeneral : 1 < x.p →
      Meets lim P pMany (d+1) [x.n,x.U,x.ab,x.bc,x.ac,x.s,x.p,x.cnt,fr] μ
        generalTime (oracleTask.Post x μ fr))
    (hPre : x.Pre μ fr) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hFree : fr ≤ lim.space) (hOne : 1 ≤ lim.word) (hDepth : d+2 < lim.depth)
    (hArgs : ∀ a ∈ ([x.n,x.U,x.ab,x.bc,x.ac,x.s,x.p,x.cnt,fr] : List ℤ), |a| ≤ lim.word) :
    Meets lim P entry d [x.n,x.U,x.ab,x.bc,x.ac,x.s,x.p,x.cnt,fr] μ
      ((if x.p = 1 then oracleModulusOneTime x.n x.s else generalTime)+35)
      (oracleTask.Post x μ fr) := by
  have hArg (a : ℤ) (ha : a ∈ ([x.n,x.U,x.ab,x.bc,x.ac,x.s,x.p,x.cnt,fr] : List ℤ)) :=
    abs_le.mp (hArgs a ha)
  have hN := hArg x.n (by simp)
  have hU := hArg x.U (by simp)
  have hAB := hArg x.ab (by simp)
  have hBC := hArg x.bc (by simp)
  have hAC := hArg x.ac (by simp)
  have hS := hArg x.s (by simp)
  have hP := hArg x.p (by simp)
  have hCnt := hArg x.cnt (by simp)
  apply Meets.of_body he
  unfold oracleModulusDispatchBody
  refine Ends.iteLast ?_ ?_ (by light_side) (by light_time)
  · intro h
    have hp : x.p = 1 := by
      have hh : (x.p : ℤ) = 1 := by simpa [Cond.Holds,Expr.val,frame] using h
      exact_mod_cast hh
    rw [if_pos hp]
    exact Ends.callTo (oracleModulusOne_meets (d := d+1) hOneCode hCount hBlock hFill hp
      hPre hSpace hFree hOne (by omega)) (fun _ _ h => h) (by light_side) (by omega) (by light_time)
  · intro h
    have hp : x.p ≠ 1 := by
      have hh : (x.p : ℤ) ≠ 1 := by simpa [Cond.Holds,Expr.val,frame] using h
      exact_mod_cast hh
    have hPos := hPre.p_pos
    rw [if_neg hp]
    exact Ends.callTo (hGeneral (by omega : 1 < x.p)) (fun _ _ h => h)
      (by light_side) (by omega) (by light_time)

end APSPResearch

end

/-! ### merged from `OracleLightTraceAgreement` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open ThreeSumApsp.WordRam

private theorem oracleWordWrite_eqOn {w : ℕ} {m ν : ℤ → BitVec w} {ready : Set ℤ}
    (h : Set.EqOn m ν ready) (z : ℤ) (v : BitVec w) :
    Set.EqOn (Function.update m z v) (Function.update ν z v) (insert z ready) := by
  intro a ha
  by_cases he : a = z
  · subst a
    simp
  · have ha' : a ∈ ready := by simpa [he] using ha
    simp [Function.update_of_ne he,h ha']

private theorem oracleWordStep_eqOn {w : ℕ} {raw : List EndStatement.Instr}
    {c next : Cfg w} {ν : ℤ → BitVec w} {ready : Set ℤ}
    (hAgree : Set.EqOn c.mem ν ready)
    (hRead : OracleWordReadsInitialized c.mem ready (raw.getD c.pc .reject))
    (hStep : step raw c = .inl next) :
    ∃ ν' : ℤ → BitVec w,
      step raw (⟨c.pc,ν⟩ : Cfg w) = .inl ⟨next.pc,ν'⟩ ∧
      OracleWordReadsInitialized ν ready (raw.getD c.pc .reject) ∧
      oracleWordInitializedAfter ν ready (raw.getD c.pc .reject) =
        oracleWordInitializedAfter c.mem ready (raw.getD c.pc .reject) ∧
      Set.EqOn next.mem ν' (oracleWordInitializedAfter c.mem ready (raw.getD c.pc .reject)) := by
  have hWrite (z : ℤ) (v : BitVec w) :
      Set.EqOn (fun a => if a = z then v else c.mem a)
        (fun a => if a = z then v else ν a) (insert z ready) := by
    intro a ha
    simpa only [Function.update_apply] using oracleWordWrite_eqOn hAgree z v ha
  cases hI : raw.getD c.pc .reject with
  | accept | reject => simp only [step,hI] at hStep; cases hStep
  | one i =>
    simp only [step,hI,Sum.inl.injEq] at hStep
    subst next
    exact ⟨_,by simp only [step,hI],trivial,rfl,hWrite _ _⟩
  | add i j k | mul i j k =>
    simp only [hI,OracleWordReadsInitialized] at hRead
    have hj := hAgree hRead.1
    have hk := hAgree hRead.2
    simp only [step,hI,Sum.inl.injEq] at hStep
    subst next
    exact ⟨_,by simp only [step,hI,← hj,← hk],hRead,rfl,hWrite _ _⟩
  | sub i j k =>
    simp only [hI,OracleWordReadsInitialized] at hRead
    simp only [step,hI,Sum.inl.injEq] at hStep
    subst next
    rcases hRead with rfl | h
    · refine ⟨(fun a => if a = i then 0#w else ν a),by simp only [step,hI,BitVec.sub_self],Or.inl rfl,rfl,?_⟩
      simpa only [BitVec.sub_self,oracleWordInitializedAfter] using hWrite i (0#w)
    · have hj := hAgree h.1
      have hk := hAgree h.2
      exact ⟨_,by simp only [step,hI,← hj,← hk],Or.inr h,rfl,hWrite _ _⟩
  | load i j =>
    simp only [hI,OracleWordReadsInitialized] at hRead
    have hj := hAgree hRead.1
    have hp := hAgree hRead.2
    simp only [step,hI,Sum.inl.injEq] at hStep
    subst next
    exact ⟨_,by simp only [step,hI,← hj,← hp],
      ⟨hRead.1,by rw [← hj]; exact hRead.2⟩,rfl,hWrite _ _⟩
  | store i j =>
    simp only [hI,OracleWordReadsInitialized] at hRead
    have hi := hAgree hRead.1
    have hj := hAgree hRead.2
    simp only [step,hI,Sum.inl.injEq] at hStep
    subst next
    exact ⟨_,by simp only [step,hI,← hi,← hj],hRead,
      by simp only [oracleWordInitializedAfter,← hi],hWrite _ _⟩
  | bltz i j =>
    simp only [hI,OracleWordReadsInitialized] at hRead
    have hi := hAgree hRead
    simp only [step,hI,Sum.inl.injEq] at hStep
    subst next
    exact ⟨ν,by simp only [step,hI,← hi],hRead,rfl,hAgree⟩

/-- An initialized trace can be transported from a convenient initial
heap to any heap agreeing at its initialized addresses. It reaches
the same exit and agrees on the final initialized set. -/
theorem oracleWordInitializedSteps_eqOn {w : ℕ} {raw : List EndStatement.Instr}
    {n : ℕ} {first last : Cfg w} {ν : ℤ → BitVec w} {ready final : Set ℤ}
    (hAgree : Set.EqOn first.mem ν ready)
    (hRun : Steps raw n first last)
    (hInit : OracleWordInitializationTrace raw n first ready final) :
    ∃ ν' : ℤ → BitVec w,
      Steps raw n ⟨first.pc,ν⟩ ⟨last.pc,ν'⟩ ∧
      OracleWordInitializationTrace raw n ⟨first.pc,ν⟩ ready final ∧
      Set.EqOn last.mem ν' final := by
  induction n generalizing first ν ready with
  | zero =>
    obtain rfl : first = last := hRun
    obtain rfl : ready = final := hInit
    exact ⟨ν,rfl,rfl,hAgree⟩
  | succ n ih =>
    obtain ⟨next,hs,hr⟩ := hRun
    obtain ⟨hRead,hTail⟩ := hInit
    obtain ⟨mid,hStep,hRead',hInit',hAgree'⟩ := oracleWordStep_eqOn hAgree hRead hs
    obtain ⟨out,hSteps,hRest,hOut⟩ := ih hAgree' hr (hTail next hs)
    refine ⟨out,⟨_,hStep,hSteps⟩,⟨hRead',fun c hc => ?_⟩,hOut⟩
    have he : c = ⟨next.pc,mid⟩ := Sum.inl.inj (hc.symm.trans hStep)
    subst c
    change OracleWordInitializationTrace raw n ⟨next.pc,mid⟩
      (oracleWordInitializedAfter ν ready (raw.getD first.pc .reject)) final
    rw [hInit']
    exact hRest

end APSPResearch

end

/-! ### merged from `OracleWalshSelectorTable` -/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2

/-- Selector reads on the shared table. A padded middle coordinate has no
underlying native row and contributes zero. -/
def oracleWalshSelectorTableRead {x : OracleInst} [NeZero x.p] {index : ℕ}
    (hp : 0 < x.p) (mem : ℕ → ℤ) (base : ℕ)
    (h : FoldMiddle (oracleUnitPackedLayout x index hp).middleBits)
    (f : Fin (oracleUnitPackedLayout x index hp).outerBits → Bool) : ℤ :=
  match (oracleUnitPackedLayout x index hp).middleDecode h with
  | none => 0
  | some t => mem (base+walshBatchCoefficientRank (t.1.val*x.p+t.2.val) f)

theorem oracleWalshSelectorTableRead_eq {x : OracleInst} [NeZero x.p] {index : ℕ}
    (hs : 0 < x.s) (hp : 0 < x.p) (source mem : ℕ → ℤ) (base : ℕ) (right : Bool)
    (h : FoldMiddle (oracleUnitPackedLayout x index hp).middleBits)
    (f : Fin (oracleUnitPackedLayout x index hp).outerBits → Bool)
    (hmem : ∀ k < (x.n*x.p)*2^(oracleUnitPackedLayout x index hp).outerBits,
      mem (base+k) = oracleWalshUnitFlatTable hs hp source right k) :
    let layout := oracleUnitPackedLayout x index hp
    oracleWalshSelectorTableRead hp mem base h f =
      ∑ a, binaryWalsh a f * (if right then layout.right source h a else layout.left source h a) := by
  intro layout
  rw [oracleWalshUnitNativeRead_eq hs hp source right h f]
  unfold oracleWalshSelectorTableRead
  cases hdecode : (oracleUnitPackedLayout x index hp).middleDecode h with
  | none => rfl
  | some t =>
    let job : OracleWalshNativeJob x :=
      (⟨t.1.val, Finset.mem_range.mp (Finset.mem_filter.mp t.1.property).1⟩, t.2)
    exact (hmem _ (oracleWalshNativeCoefficientRank_lt job f)).trans
      (oracleWalshUnitFlatTable_get hs hp source right job f)

/-- Substitute the loaded coefficient tables into one aligned raw term.
The same term is used in both the low and the high leaf sums. -/
def oracleWalshSelectorTableContribution {x : OracleInst} [NeZero x.p] {index : ℕ}
    (hp : 0 < x.p) (mem : ℕ → ℤ) (leftBase rightBase : ℕ)
    (q : FullFoldWalshRequest (oracleUnitPackedLayout x index hp).middleBits
      (oracleUnitPackedLayout x index hp).outerBits)
    (pair : AlignedRawHalf (oracleUnitPackedLayout x index hp).middleBits
        (oracleUnitPackedLayout x index hp).outerBits ×
      AlignedRawHalf (oracleUnitPackedLayout x index hp).middleBits
        (oracleUnitPackedLayout x index hp).outerBits) : ℤ :=
  alignedRawPairTerm q.normalL q.normalR q.signsL q.signsR (fun l r =>
    let h := q.middle (alignedRareBits l, alignedRareBits r)
    oracleWalshSelectorTableRead hp mem leftBase h (q.freqL (alignedFrequencyBits r)) *
    oracleWalshSelectorTableRead hp mem rightBase h (q.freqR (alignedFrequencyBits l))) pair.1 pair.2

theorem oracleWalshSelectorTable_contribution {x : OracleInst} [NeZero x.p] {index : ℕ}
    (hs : 0 < x.s) (hp : 0 < x.p) (source mem : ℕ → ℤ) (leftBase rightBase : ℕ)
    (q : FullFoldWalshRequest (oracleUnitPackedLayout x index hp).middleBits
      (oracleUnitPackedLayout x index hp).outerBits)
    (hLeft : q.left = (oracleUnitPackedLayout x index hp).left source)
    (hRight : q.right = (oracleUnitPackedLayout x index hp).right source)
    (hLoadedLeft : ∀ k < (x.n*x.p)*2^(oracleUnitPackedLayout x index hp).outerBits,
      mem (leftBase+k) = oracleWalshUnitFlatTable hs hp source false k)
    (hLoadedRight : ∀ k < (x.n*x.p)*2^(oracleUnitPackedLayout x index hp).outerBits,
      mem (rightBase+k) = oracleWalshUnitFlatTable hs hp source true k)
    (pair : AlignedRawHalf (oracleUnitPackedLayout x index hp).middleBits
        (oracleUnitPackedLayout x index hp).outerBits ×
      AlignedRawHalf (oracleUnitPackedLayout x index hp).middleBits
        (oracleUnitPackedLayout x index hp).outerBits) :
    q.contribution pair = oracleWalshSelectorTableContribution hp mem leftBase rightBase q pair := by
  unfold FullFoldWalshRequest.contribution oracleWalshSelectorTableContribution
  congr 1
  funext l r
  rw [hLeft, hRight]
  dsimp only
  have hLeftRead := oracleWalshSelectorTableRead_eq hs hp source mem leftBase false
    (q.middle (alignedRareBits l, alignedRareBits r)) (q.freqL (alignedFrequencyBits r)) hLoadedLeft
  have hRightRead := oracleWalshSelectorTableRead_eq hs hp source mem rightBase true
    (q.middle (alignedRareBits l, alignedRareBits r)) (q.freqR (alignedFrequencyBits l)) hLoadedRight
  exact congrArg₂ (· * ·) hLeftRead.symm hRightRead.symm

open scoped Classical in
/-- After the two encoder tables are loaded, the signed low and high
contractions formed from table reads yield the scaled modular count. -/
theorem oracleWalshSelectorTable_selected_eq_count {x : OracleInst} [NeZero x.p] {index : ℕ}
    (hs : 0 < x.s) (hp : 0 < x.p) (source mem : ℕ → ℤ) (leftBase rightBase threshold : ℕ)
    (q : FullFoldWalshRequest (oracleUnitPackedLayout x index hp).middleBits
      (oracleUnitPackedLayout x index hp).outerBits)
    (hLeft : q.left = (oracleUnitPackedLayout x index hp).left source)
    (hRight : q.right = (oracleUnitPackedLayout x index hp).right source)
    (hRep : q.Represents x index (oracleUnitPackedLayout x index hp).side)
    (hLoadedLeft : ∀ k < (x.n*x.p)*2^(oracleUnitPackedLayout x index hp).outerBits,
      mem (leftBase+k) = oracleWalshUnitFlatTable hs hp source false k)
    (hLoadedRight : ∀ k < (x.n*x.p)*2^(oracleUnitPackedLayout x index hp).outerBits,
      mem (rightBase+k) = oracleWalshUnitFlatTable hs hp source true k) :
    let layout := oracleUnitPackedLayout x index hp
    let readLeaf := fun leaf => ∑ pair ∈ Finset.univ.filter (fun pair => q.leaf pair = leaf),
      oracleWalshSelectorTableContribution hp mem leftBase rightBase q pair
    (∑ leaf ∈ Finset.univ.filter (fun leaf => (ordinaryLeafSites leaf).card < threshold), readLeaf leaf) +
        alignedHighSavedSum threshold readLeaf =
      (4 : ℤ)^(layout.middleBits+layout.outerBits) *
        (blockMajorModularCount x.n x.s x.p x.AB x.BC x.AC index : ℤ) := by
  intro layout readLeaf
  have hRead : readLeaf = q.leafValue := by
    funext leaf
    unfold readLeaf FullFoldWalshRequest.leafValue
    apply Finset.sum_congr rfl
    intro pair _
    exact (oracleWalshSelectorTable_contribution hs hp source mem leftBase rightBase q
      hLeft hRight hLoadedLeft hLoadedRight pair).symm
  rw [hRead]
  have hw : (0 : ℤ) < layout.side := by exact_mod_cast layout.sidePos
  have ha : (x.p : ℤ) ≤ (layout.side : ℤ)*layout.side := by exact_mod_cast layout.squareFits
  exact q.selected_eq_count x index threshold layout.side layout.side hw ha hRep

end APSPResearch

end

-- ported by pkg/scripts/port.py

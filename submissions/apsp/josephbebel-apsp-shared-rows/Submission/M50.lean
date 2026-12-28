module

public import Submission.M13
public meta import Submission.M3
public import Submission.M38
public import Submission.M49
public meta import Submission.M8
set_option autoImplicit true
set_option maxHeartbeats 800000


section

@[expose] public section


/-!
# R3 / R3′: complete products with polynomial (cyclic) coefficients

Liu Lemma `impl`: a complete product on axes `l,w,c` costs rate `M(l,w,c)` (Uznański's curve,
`matrixCurve`, proved in lean-apsp: `curveIntegerSelector_exists`); cyclic coefficients of order
`n^p` add `p` (Toom block evaluation tensored with the matrix formula).

`polyProdTask` multiplies a `d₁×d₂` by a `d₂×d₃` matrix whose entries are integer polynomials of
length `L` (coefficient arrays), producing the `d₁×d₃` matrix of linear products (length `2L-1`).
Cyclic reduction and reads are done by callers. `PolyProdRate S` is the rate for a fixed finite
list `S` of shapes (a finite menu: one program serves all shapes in `S`).
-/

namespace APSPResearch
namespace Modular

open Filter Light

/-- Polynomial-entry matrix product instance. Entry `(i,k)` of `A` has coefficient `e` at
`(i*d₂+k)*L+e`; likewise `B`; output entry `(i,j)` coefficient `e < 2L-1` at
`(i*d₃+j)*(2L-1)+e`. `Bd` bounds input coefficients (it enters only the word need). -/
structure PolyProdInst : Type where
  d₁ : ℕ
  d₂ : ℕ
  d₃ : ℕ
  L : ℕ
  Bd : ℕ
  a : ℕ
  b : ℕ
  c : ℕ
  A : List ℤ
  B : List ℤ

/-- Output coefficient `e` of entry `(i,j)`. -/
def polyProdCoeff (x : PolyProdInst) (i j e : ℕ) : ℤ :=
  ∑ k ∈ Finset.range x.d₂, ∑ e₁ ∈ Finset.range x.L,
    if e₁ ≤ e ∧ e - e₁ < x.L then
      x.A.getD ((i * x.d₂ + k) * x.L + e₁) 0 * x.B.getD ((k * x.d₃ + j) * x.L + (e - e₁)) 0
    else 0

/-- The output words. -/
def polyProdList (x : PolyProdInst) : List ℤ :=
  (List.range (x.d₁ * x.d₃ * (2 * x.L - 1))).map fun t =>
    polyProdCoeff x (t / (2 * x.L - 1) / x.d₃) (t / (2 * x.L - 1) % x.d₃) (t % (2 * x.L - 1))

structure PolyProdInst.Pre (x : PolyProdInst) (μ : ℕ → ℤ) (fr : ℕ) : Prop where
  L_pos : 1 ≤ x.L
  lenA : x.A.length = x.d₁ * x.d₂ * x.L
  lenB : x.B.length = x.d₂ * x.d₃ * x.L
  segA : Seg μ x.a x.A
  segB : Seg μ x.b x.B
  bdA : ∀ v ∈ x.A, |v| ≤ x.Bd
  bdB : ∀ v ∈ x.B, |v| ≤ x.Bd
  belowA : x.a + x.d₁ * x.d₂ * x.L ≤ x.c
  belowB : x.b + x.d₂ * x.d₃ * x.L ≤ x.c
  belowC : x.c + x.d₁ * x.d₃ * (2 * x.L - 1) ≤ fr

/-- **Polynomial-entry rectangular product.** -/
def polyProdTask : TaskN where
  Inst := PolyProdInst
  pars x := [x.d₁, x.d₂, x.d₃, x.L, x.Bd]
  args x := [x.d₁, x.d₂, x.d₃, x.L, x.Bd, x.a, x.b, x.c]
  Pre := PolyProdInst.Pre
  Post x μ fr _ μ' := Seg μ' x.c (polyProdList x) ∧
    KeptBut μ μ' fr x.c (x.d₁ * x.d₃ * (2 * x.L - 1))

def PolyProdRate (S : List (ℚ × ℚ × ℚ)) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (P : Program) (entry : ℕ) (T : List ℕ → ℕ) (need : List ℕ → Need),
    SolvesN polyProdTask P entry T need ∧ PolyNeedN need ∧
    ∀ s ∈ S, ∀ κ : ℕ, ∃ C : ℝ, ∀ N d₁ d₂ d₃ L Bd : ℕ, 2 ≤ N → Bd ≤ N ^ κ →
      (d₁ : ℝ) ≤ (N : ℝ) ^ (s.1 : ℝ) → (d₂ : ℝ) ≤ (N : ℝ) ^ (s.2.1 : ℝ) →
      (d₃ : ℝ) ≤ (N : ℝ) ^ (s.2.2 : ℝ) →
      (T [d₁, d₂, d₃, L, Bd] : ℝ) ≤
        C * (N : ℝ) ^ (matrixCurve s.1 s.2.1 s.2.2 + ε) * ((L : ℝ) + 1) ^ (1 + ε)


set_option linter.unusedVariables false in
/-- **R3′-N1 polynomial-entry product** (native). Tensor the fixed selector menu of
`rationalCurveSelectorFixedMenu_exists` with the cleared Toom formulas of `modToom_rank`
(recursive block evaluation, exponent `log_b(2b-1)`), evaluate the tensor-power formulas with exact
division by the known scale. **Coarse: needs a second-level native skeleton (est. 15–30k).** -/
def modPolyProd_rate.stmt (S : List (ℚ × ℚ × ℚ))
    (hS : ∀ s ∈ S, 0 < s.1 ∧ 0 < s.2.1 ∧ 0 < s.2.2) (_ : PolyProdRate S) :
    Prop := True

set_option linter.unusedVariables false in
/-- **R3′-N2 complete cyclic counts** (native assembly): operands `EX·z^{X_{ik}}`,
`EY·z^{Y_{kj}}` with `L = q`; the count at `(i,j)` is the sum of the product coefficients at
`Z_{ij}` and `Z_{ij}+q`. Time `n²q` plus one square product (`M(1,1,1) = 9/4`). -/
def modCount_of_polyProd.stmt (h : PolyProdRate [(1, 1, 1)]) (_ : CountRate) :
    Prop := True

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


namespace APSPResearch
namespace Modular

open Light ThreeSumApsp

variable {lim : Limits} {P : Program} {d : ℕ}

/-- The 0/1 value of cell `t` of the monomial operand: one at `(t / q, t % q)` iff the mask is one
and the residue is `t % q`. -/
def bitv (E X : List ℤ) (q t : ℕ) : ℤ :=
  if E.getD (t / q) 0 = 1 ∧ X.getD (t / q) 0 = ((t % q : ℕ) : ℤ) then 1 else 0

/-- Partial operand after `j` entries. -/
def bitvPart (E X : List ℤ) (q j t : ℕ) : ℤ :=
  if t / q < j then bitv E X q t else 0

theorem bitvPart_succ_ne (E X : List ℤ) (q j Xj t : ℕ) (hXj : X.getD j 0 = (Xj : ℤ))
    (ht : t ≠ j * q + Xj) (hXq : Xj < q) :
    bitvPart E X q (j + 1) t = bitvPart E X q j t := by
  unfold bitvPart
  by_cases h1 : t / q < j
  · rw [if_pos h1, if_pos (by omega)]
  · rw [if_neg h1]
    by_cases h2 : t / q < j + 1
    · rw [if_pos h2]
      have h3 : t / q = j := by omega
      unfold bitv
      rw [if_neg]
      rintro ⟨-, h4⟩
      rw [h3, hXj] at h4
      have h5 : Xj = t % q := by exact_mod_cast h4
      apply ht
      have := Nat.div_add_mod' t q
      rw [h3] at this
      omega
    · rw [if_neg h2]

theorem bitvPart_succ_of_not (E X : List ℤ) (q j t : ℕ) (hE : E.getD j 0 ≠ 1) :
    bitvPart E X q (j + 1) t = bitvPart E X q j t := by
  unfold bitvPart
  by_cases h1 : t / q < j
  · rw [if_pos h1, if_pos (by omega)]
  · rw [if_neg h1]
    by_cases h2 : t / q < j + 1
    · rw [if_pos h2]
      have h3 : t / q = j := by omega
      unfold bitv
      rw [if_neg]
      rintro ⟨h4, -⟩
      rw [h3] at h4
      exact hE h4
    · rw [if_neg h2]

def fillBitsBody : Stmt :=
  Stmt.for 5 (v 3) (.ite (M (v 1 +' v 5) =' k 1)
    (.store (v 0 +' v 5 *' v 4 +' M (v 2 +' v 5)) (k 1)) .skip)

theorem fillBits_meets {p : ℕ} (hp : P[p]? = some fillBitsBody) {μ : ℕ → ℤ}
    {base ex x nn q : ℕ} {E X : List ℤ} (hq : 1 ≤ q)
    (hE : Seg μ ex E) (hX : Seg μ x X) (hlE : E.length = nn) (hlX : X.length = nn)
    (hbit : AllBit E) (hin : AllIn X q)
    (hzero : ∀ t < nn * q, μ (base + t) = 0)
    (hexb : ex + nn ≤ base) (hxb : x + nn ≤ base)
    (hw : (lim.space : ℤ) ≤ lim.word) (hc : (100 : ℤ) ≤ lim.word)
    (hsp : base + nn * q ≤ lim.space) :
    Meets lim P p d [(base : ℤ), ex, x, nn, q] μ (60 * nn + 20) fun _ μ' =>
      (∀ t < nn * q, μ' (base + t) = bitv E X q t) ∧ SameOutside μ μ' base (nn * q) := by
  refine .of_body hp ?_
  unfold fillBitsBody
  have hnn : nn ≤ nn * q := Nat.le_mul_of_pos_right _ hq
  refine Ends.forFrame (l := [(base : ℤ), ex, x, nn, q])
    (fun j μ' => ∀ z, μ' z = if base ≤ z ∧ z < base + nn * q then bitvPart E X q j (z - base)
      else μ z) nn ?_ ?round ?done (hT := by simp; omega)
  · intro z
    by_cases h : base ≤ z ∧ z < base + nn * q
    · rw [if_pos h]
      have := hzero (z - base) (by omega)
      rw [show base + (z - base) = z by omega] at this
      simp [bitvPart, this]
    · rw [if_neg h]
  case round =>
    intro j μ' hj hI
    have hEj : μ' (ex + j) = E.getD j 0 := by
      rw [hI, if_neg (by omega)]; exact hE.getD (by omega) 0
    have hXj : μ' (x + j) = X.getD j 0 := by
      rw [hI, if_neg (by omega)]; exact hX.getD (by omega) 0
    have hXin : 0 ≤ X.getD j 0 ∧ X.getD j 0 < q := by
      rw [List.getD_eq_getElem _ _ (by omega)]
      exact hin _ (List.getElem_mem _)
    obtain ⟨hX0, hXq⟩ := hXin
    lift X.getD j 0 to ℕ using hX0 with Xj hXjdef
    have hXjq : Xj < q := by exact_mod_cast hXq
    have hjq : j * q + Xj < nn * q := by nlinarith
    refine Ends.iteLast ?_ ?_ (by light_side [hEj]) (by light_time)
    · intro hc
      have hc' : E.getD j 0 = 1 := by
        simpa [Cond.Holds, Expr.val, hEj, frame, setLocal] using hc
      refine Ends.storeTo (base + j * q + Xj) 1 ⟨rfl, ?_⟩
        ⟨by light_side [hXj], by light_side, by omega⟩ (by light_time)
      intro z
      show Function.update μ' (base + j * q + Xj) 1 z = _
      by_cases hz : z = base + j * q + Xj
      · subst hz
        have h1 : base ≤ base + j * q + Xj ∧ base + j * q + Xj < base + nn * q := ⟨by omega, by omega⟩
        simp only [Function.update_self, if_pos h1]
        have h2 : base + j * q + Xj - base = j * q + Xj := by omega
        rw [h2]
        have h3 : (j * q + Xj) / q = j := by
          rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hXjq]; simp
        have h4 : (j * q + Xj) % q = Xj := by
          rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hXjq]
        unfold bitvPart bitv
        rw [if_pos (by omega), h3, h4, if_pos ⟨hc', hXjdef.symm ▸ rfl⟩]
      · rw [Function.update_of_ne hz, hI z]
        by_cases h1 : base ≤ z ∧ z < base + nn * q
        · rw [if_pos h1, if_pos h1, bitvPart_succ_ne E X q j Xj _ hXjdef.symm (by omega) hXjq]
        · rw [if_neg h1, if_neg h1]
    · intro hc
      refine Ends.skip ⟨rfl, ?_⟩
      have hc' : E.getD j 0 ≠ 1 := by
        simpa [Cond.Holds, Expr.val, hEj, frame, setLocal] using hc
      intro z
      show μ' z = _
      rw [hI z]
      by_cases h1 : base ≤ z ∧ z < base + nn * q
      · rw [if_pos h1, if_pos h1, bitvPart_succ_of_not E X q j _ hc']
      · rw [if_neg h1, if_neg h1]
  case done =>
    intro μ' hI
    refine ⟨fun t ht => ?_, fun z hz => ?_⟩
    · show μ' (base + t) = _
      rw [hI, if_pos ⟨by omega, by omega⟩, Nat.add_sub_cancel_left]
      unfold bitvPart
      rw [if_pos ((Nat.div_lt_iff_lt_mul (by omega)).2 ht)]
    · show μ' z = μ z
      rw [hI, if_neg (by unfold Outside at hz; omega)]

/-- The count read: `cnt[c] := out[c(2q-1)+Z] (+ out[c(2q-1)+Z+q] if Z+1<q)`. -/
def readOutBody : Stmt :=
  Stmt.for 5 (v 3) (.ite (M (v 1 +' v 5) +' k 1 <' v 4)
    (.store (v 0 +' v 5)
      (M (v 2 +' v 5 *' (v 4 +' v 4 -' k 1) +' M (v 1 +' v 5)) +'
        M (v 2 +' v 5 *' (v 4 +' v 4 -' k 1) +' M (v 1 +' v 5) +' v 4)))
    (.store (v 0 +' v 5) (M (v 2 +' v 5 *' (v 4 +' v 4 -' k 1) +' M (v 1 +' v 5)))))

/-- The value written at cell `c`. -/
def readVal (cf : ℕ → ℕ → ℤ) (Zl : List ℤ) (q c : ℕ) : ℤ :=
  cf c (Zl.getD c 0).toNat + if (Zl.getD c 0).toNat + 1 < q then cf c ((Zl.getD c 0).toNat + q) else 0

set_option maxHeartbeats 1600000 in
theorem readOut_meets {p : ℕ} (hp : P[p]? = some readOutBody) {μ : ℕ → ℤ}
    {cnt z out nn q : ℕ} {Zl : List ℤ} (cf : ℕ → ℕ → ℤ) (hq : 1 ≤ q)
    (hZ : Seg μ z Zl) (hlZ : Zl.length = nn) (hin : AllIn Zl q)
    (hout : ∀ c < nn, ∀ e < q + q - 1, μ (out + c * (q + q - 1) + e) = cf c e)
    (hbd : ∀ c < nn, ∀ e < q + q - 1, 2 * |cf c e| ≤ lim.word)
    (hzc : z + nn ≤ cnt) (hco : cnt + nn ≤ out)
    (hw : (lim.space : ℤ) ≤ lim.word) (hc : (100 : ℤ) ≤ lim.word)
    (hsp : out + nn * (q + q - 1) ≤ lim.space) :
    Meets lim P p d [(cnt : ℤ), z, out, nn, q] μ (100 * nn + 20) fun _ μ' =>
      (∀ c < nn, μ' (cnt + c) = readVal cf Zl q c) ∧ SameOutside μ μ' cnt nn := by
  refine .of_body hp ?_
  unfold readOutBody
  have hnnle : nn ≤ nn * (q + q - 1) := Nat.le_mul_of_pos_right _ (by omega)
  refine Ends.forFrame (l := [(cnt : ℤ), z, out, nn, q])
    (fun j μ' => μ' = wrote μ cnt (fun c => readVal cf Zl q c) j) nn wrote_zero.symm ?round ?done
    (hT := by simp; omega)
  case round =>
    rintro j _ hj rfl
    have hZj : wrote μ cnt (fun c => readVal cf Zl q c) j (z + j) = Zl.getD j 0 := by
      rw [wrote_rest (by unfold Outside; omega)]; exact hZ.getD (by omega) 0
    have hZin : 0 ≤ Zl.getD j 0 ∧ Zl.getD j 0 < q := by
      rw [List.getD_eq_getElem _ _ (by omega)]
      exact hin _ (List.getElem_mem _)
    obtain ⟨hZ0, hZq⟩ := hZin
    lift Zl.getD j 0 to ℕ using hZ0 with Zj hZjdef
    have hZjq : Zj < q := by exact_mod_cast hZq
    have hprod : (j : ℤ) * ((q : ℤ) + q - 1) = ((j * (q + q - 1) : ℕ) : ℤ) := by
      push_cast [Nat.cast_sub (by omega : 1 ≤ q + q)]; ring
    have haddr1 : ((out : ℤ) + (j : ℤ) * ((q : ℤ) + q - 1) + Zj).toNat =
        out + j * (q + q - 1) + Zj := by rw [hprod]; norm_cast
    have haddr2 : ((out : ℤ) + (j : ℤ) * ((q : ℤ) + q - 1) + Zj + q).toNat =
        out + j * (q + q - 1) + Zj + q := by rw [hprod]; norm_cast
    have haddr3 : ((out : ℤ) + (j : ℤ) * ((q + q - 1 : ℕ) : ℤ) + Zj).toNat =
        out + j * (q + q - 1) + Zj := by norm_cast
    have haddr4 : ((out : ℤ) + (j : ℤ) * ((q + q - 1 : ℕ) : ℤ) + Zj + q).toNat =
        out + j * (q + q - 1) + Zj + q := by norm_cast
    have hjmZ : (j : ℤ) * ((q + q - 1 : ℕ) : ℤ) + ((q + q - 1 : ℕ) : ℤ) ≤
        (nn : ℤ) * ((q + q - 1 : ℕ) : ℤ) := by exact_mod_cast (by nlinarith : j * (q + q - 1) + (q + q - 1) ≤ nn * (q + q - 1))
    have hspZ : (out : ℤ) + (nn : ℤ) * ((q + q - 1 : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast hsp
    have hnn0 : 0 ≤ (j : ℤ) * ((q + q - 1 : ℕ) : ℤ) := by positivity
    have hjm : j * (q + q - 1) + (q + q - 1) ≤ nn * (q + q - 1) := by nlinarith
    have hv1 : wrote μ cnt (fun c => readVal cf Zl q c) j (out + j * (q + q - 1) + Zj) = cf j Zj := by
      rw [wrote_rest (by unfold Outside; omega)]; exact hout j hj Zj (by omega)
    have hrv : readVal cf Zl q j = cf j Zj + if Zj + 1 < q then cf j (Zj + q) else 0 := by
      unfold readVal; rw [← hZjdef]; simp
    rw [← wrote_succ]
    refine Ends.iteLast ?_ ?_ (by light_side [hZj]) (by light_time)
    · intro hc
      have hc' : Zj + 1 < q := by
        have := (by simpa [Cond.Holds, Expr.val, hZj, frame, setLocal] using hc :
          (Zj : ℤ) + 1 < q)
        exact_mod_cast this
      have hv2 : wrote μ cnt (fun c => readVal cf Zl q c) j (out + j * (q + q - 1) + Zj + q) =
          cf j (Zj + q) := by
        rw [wrote_rest (by unfold Outside; omega)]
        have := hout j hj (Zj + q) (by omega)
        rw [show out + j * (q + q - 1) + Zj + q = out + j * (q + q - 1) + (Zj + q) by omega]
        exact this
      have hb1 := hbd j hj Zj (by omega)
      have hb2 := hbd j hj (Zj + q) (by omega)
      have hsum : |cf j Zj + cf j (Zj + q)| ≤ lim.word := by
        have := abs_add_le (cf j Zj) (cf j (Zj + q)); linarith
      have h1 : |cf j Zj| ≤ lim.word := by linarith [abs_nonneg (cf j Zj)]
      obtain ⟨hs1, hs2⟩ := abs_le.1 hsum
      obtain ⟨hs3, hs4⟩ := abs_le.1 h1
      obtain ⟨hs5, hs6⟩ := abs_le.1 (by linarith [abs_nonneg (cf j (Zj + q))] : |cf j (Zj + q)| ≤ lim.word)
      refine Ends.storeTo (cnt + j) (cf j Zj + cf j (Zj + q)) ⟨?_, ?_⟩
        ⟨by light_side [hZj, hv1, hv2, hprod, haddr1, haddr2, haddr3, haddr4], by light_side [hZj, hv1, hv2, hprod, haddr1, haddr2, haddr3, haddr4], by omega⟩
        (by light_time)
      · rfl
      · rw [hrv, if_pos hc']
    · intro hc
      have hc' : ¬ Zj + 1 < q := by
        intro h
        apply hc
        simp [Cond.Holds, Expr.val, hZj, frame, setLocal]
        exact_mod_cast h
      have hb1 := hbd j hj Zj (by omega)
      have h1 : |cf j Zj| ≤ lim.word := by linarith [abs_nonneg (cf j Zj)]
      obtain ⟨hs3, hs4⟩ := abs_le.1 h1
      refine Ends.storeTo (cnt + j) (cf j Zj) ⟨?_, ?_⟩
        ⟨by light_side [hZj, hv1, hprod, haddr1, haddr3], by light_side [hZj, hv1, hprod, haddr1, haddr3], by omega⟩
        (by light_time)
      · rfl
      · rw [hrv, if_neg hc', add_zero]
  case done =>
    rintro _ rfl
    exact ⟨fun c hc => wrote_done hc, sameOutside_wrote le_rfl⟩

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

/-- The polynomial-product instance of the count: monomial operands, `L = q`. -/
def ppInst (x : CountInst) (a b c : ℕ) : PolyProdInst where
  d₁ := x.n
  d₂ := x.n
  d₃ := x.n
  L := x.q
  Bd := 1
  a := a
  b := b
  c := c
  A := (List.range (x.n * x.n * x.q)).map (bitv x.EX x.X x.q)
  B := (List.range (x.n * x.n * x.q)).map (bitv x.EY x.Y x.q)

theorem getD_mapRange (f : ℕ → ℤ) (m t : ℕ) (h : t < m) :
    ((List.range m).map f).getD t 0 = f t := by
  rw [List.getD_eq_getElem _ _ (by simpa using h)]
  simp

theorem bitv_idx (E X : List ℤ) (q e : ℕ) (hq : e < q) (m : ℕ) :
    bitv E X q (m * q + e) = if E.getD m 0 = 1 ∧ X.getD m 0 = (e : ℤ) then 1 else 0 := by
  unfold bitv
  have h1 : (m * q + e) / q = m := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hq]; simp
  have h2 : (m * q + e) % q = e := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hq]
  rw [h1, h2]

/-- The inner (exponent) sum collapses to a single match. -/
theorem inner_sum (q e a b : ℕ) (ha : a < q) (hb : b < q) (P Q : Prop) [Decidable P] [Decidable Q] :
    (∑ e1 ∈ Finset.range q, if e1 ≤ e ∧ e - e1 < q then
        (if P ∧ (a : ℤ) = (e1 : ℤ) then (1 : ℤ) else 0) *
          (if Q ∧ (b : ℤ) = ((e - e1 : ℕ) : ℤ) then (1 : ℤ) else 0) else 0) =
      if P ∧ Q ∧ a + b = e then 1 else 0 := by
  rw [Finset.sum_eq_single a]
  · by_cases hP : P <;> by_cases hQ : Q <;> by_cases hs : a + b = e
    · have h1 : a ≤ e ∧ e - a < q := ⟨by omega, by omega⟩
      have h2 : b = e - a := by omega
      simp [hP, hQ, hs, h1, h2]
    · by_cases h1 : a ≤ e ∧ e - a < q
      · have h2 : ¬ (b : ℤ) = (e : ℤ) - a := by omega
        simp [hP, hQ, hs, h1, h2]
      · simp [hP, hQ, hs, h1]
    all_goals simp [hP, hQ, hs]
  · intro e1 _ hne
    have : ¬ ((a : ℤ) = (e1 : ℤ)) := fun h => hne (by exact_mod_cast h.symm)
    simp [this]
  · intro h; exact absurd (Finset.mem_range.2 ha) h

theorem getD_allIn {L : List ℤ} {q : ℕ} (h : AllIn L q) (hq : 1 ≤ q) (m : ℕ) :
    0 ≤ L.getD m 0 ∧ L.getD m 0 < q := by
  by_cases hm : m < L.length
  · rw [List.getD_eq_getElem _ _ hm]; exact h _ (List.getElem_mem _)
  · rw [List.getD_eq_default _ _ (by omega)]; exact ⟨le_rfl, by exact_mod_cast hq⟩

theorem ppCoeff_eq (x : CountInst) (a b c : ℕ) (hq : 1 ≤ x.q) (hX : AllIn x.X x.q)
    (hY : AllIn x.Y x.q) {i j : ℕ} (hi : i < x.n) (hj : j < x.n) (e : ℕ) :
    polyProdCoeff (ppInst x a b c) i j e =
      (((Finset.range x.n).filter fun k => mget x.EX x.n i k = 1 ∧ mget x.EY x.n k j = 1 ∧
        mget x.X x.n i k + mget x.Y x.n k j = (e : ℤ)).card : ℤ) := by
  unfold polyProdCoeff
  simp only [ppInst]
  rw [Finset.card_filter]
  push_cast
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k < x.n := Finset.mem_range.1 hk
  obtain ⟨hX0, hXq⟩ := getD_allIn hX hq (i * x.n + k)
  obtain ⟨hY0, hYq⟩ := getD_allIn hY hq (k * x.n + j)
  lift x.X.getD (i * x.n + k) 0 to ℕ using hX0 with Xa hXa
  lift x.Y.getD (k * x.n + j) 0 to ℕ using hY0 with Yb hYb
  have hXa' : Xa < x.q := by exact_mod_cast hXq
  have hYb' : Yb < x.q := by exact_mod_cast hYq
  have hmg1 : mget x.X x.n i k = Xa := by unfold mget; rw [← hXa]
  have hmg2 : mget x.Y x.n k j = Yb := by unfold mget; rw [← hYb]
  rw [hmg1, hmg2]
  have hidx1 : ∀ e1 < x.q, (i * x.n + k) * x.q + e1 < x.n * x.n * x.q := by
    intro e1 he1
    have : i * x.n + k < x.n * x.n := by nlinarith
    nlinarith
  have hidx2 : ∀ e1 < x.q, (k * x.n + j) * x.q + e1 < x.n * x.n * x.q := by
    intro e1 he1
    have : k * x.n + j < x.n * x.n := by nlinarith
    nlinarith
  have step : ∀ e1 ∈ Finset.range x.q,
      (if e1 ≤ e ∧ e - e1 < x.q then
        ((List.range (x.n * x.n * x.q)).map (bitv x.EX x.X x.q)).getD ((i * x.n + k) * x.q + e1) 0 *
          ((List.range (x.n * x.n * x.q)).map (bitv x.EY x.Y x.q)).getD ((k * x.n + j) * x.q + (e - e1)) 0
       else 0) =
      if e1 ≤ e ∧ e - e1 < x.q then
        (if x.EX.getD (i * x.n + k) 0 = 1 ∧ (Xa : ℤ) = (e1 : ℤ) then (1 : ℤ) else 0) *
          (if x.EY.getD (k * x.n + j) 0 = 1 ∧ (Yb : ℤ) = ((e - e1 : ℕ) : ℤ) then (1 : ℤ) else 0)
       else 0 := by
    intro e1 he1
    have he1' := Finset.mem_range.1 he1
    by_cases hc : e1 ≤ e ∧ e - e1 < x.q
    · rw [if_pos hc, if_pos hc, getD_mapRange _ _ _ (hidx1 e1 he1'),
        getD_mapRange _ _ _ (hidx2 (e - e1) hc.2), bitv_idx x.EX x.X x.q e1 he1' (i * x.n + k), bitv_idx x.EY x.Y x.q (e - e1) hc.2 (k * x.n + j), ← hXa, ← hYb]
    · rw [if_neg hc, if_neg hc]
  refine (Finset.sum_congr rfl step).trans ?_
  have := inner_sum x.q e Xa Yb hXa' hYb' (x.EX.getD (i * x.n + k) 0 = 1)
    (x.EY.getD (k * x.n + j) 0 = 1)
  rw [this]
  unfold mget
  by_cases h1 : x.EX.getD (i * x.n + k) 0 = 1 <;> by_cases h2 : x.EY.getD (k * x.n + j) 0 = 1 <;>
    by_cases h3 : Xa + Yb = e <;> simp [h1, h2, h3, ← hXa, ← hYb] <;> omega

theorem cong_cases (q X Y Z : ℤ) (hq : 0 < q) (hX : 0 ≤ X ∧ X < q) (hY : 0 ≤ Y ∧ Y < q)
    (hZ : 0 ≤ Z ∧ Z < q) : (X + Y - Z) % q = 0 ↔ X + Y = Z ∨ X + Y = Z + q := by
  rw [← Int.dvd_iff_emod_eq_zero]
  constructor
  · rintro ⟨m, hm⟩
    have h1 : -1 < m := by
      by_contra h; push_neg at h
      nlinarith
    have h2 : m < 2 := by
      by_contra h; push_neg at h
      nlinarith
    have : m = 0 ∨ m = 1 := by omega
    rcases this with rfl | rfl
    · left; linarith
    · right; linarith
  · rintro (h | h)
    · exact ⟨0, by linarith⟩
    · exact ⟨1, by linarith⟩

theorem countAt_eq (x : CountInst) (a b c : ℕ) (hq : 1 ≤ x.q) (hX : AllIn x.X x.q)
    (hY : AllIn x.Y x.q) (hZ : AllIn x.Z x.q) {i j : ℕ} (hi : i < x.n) (hj : j < x.n) :
    (countAt x i j : ℤ) =
      polyProdCoeff (ppInst x a b c) i j (mget x.Z x.n i j).toNat +
      if (mget x.Z x.n i j).toNat + 1 < x.q then
        polyProdCoeff (ppInst x a b c) i j ((mget x.Z x.n i j).toNat + x.q) else 0 := by
  obtain ⟨hZ0, hZq⟩ := getD_allIn hZ hq (i * x.n + j)
  have hZ0' : 0 ≤ mget x.Z x.n i j := hZ0
  have hZq' : mget x.Z x.n i j < x.q := hZq
  rw [ppCoeff_eq x a b c hq hX hY hi hj, ppCoeff_eq x a b c hq hX hY hi hj]
  unfold countAt
  simp only [Finset.card_filter]
  push_cast
  have hZe : ((mget x.Z x.n i j).toNat : ℤ) = mget x.Z x.n i j := Int.toNat_of_nonneg hZ0'
  rw [hZe]
  by_cases hlt : (mget x.Z x.n i j).toNat + 1 < x.q
  · rw [if_pos hlt, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk => ?_
    obtain ⟨hX0, hXq⟩ := getD_allIn hX hq (i * x.n + k)
    obtain ⟨hY0, hYq⟩ := getD_allIn hY hq (k * x.n + j)
    have hc := cong_cases x.q (mget x.X x.n i k) (mget x.Y x.n k j) (mget x.Z x.n i j)
      (by exact_mod_cast hq) ⟨hX0, hXq⟩ ⟨hY0, hYq⟩ ⟨hZ0', hZq'⟩
    by_cases h1 : mget x.EX x.n i k = 1 <;> by_cases h2 : mget x.EY x.n k j = 1 <;>
      by_cases h3 : mget x.X x.n i k + mget x.Y x.n k j = mget x.Z x.n i j <;>
      by_cases h4 : mget x.X x.n i k + mget x.Y x.n k j = mget x.Z x.n i j + x.q <;>
      simp [h1, h2, h3, h4, hc] <;> omega
  · rw [if_neg hlt, add_zero]
    refine Finset.sum_congr rfl fun k hk => ?_
    obtain ⟨hX0, hXq⟩ := getD_allIn hX hq (i * x.n + k)
    obtain ⟨hY0, hYq⟩ := getD_allIn hY hq (k * x.n + j)
    have hc := cong_cases x.q (mget x.X x.n i k) (mget x.Y x.n k j) (mget x.Z x.n i j)
      (by exact_mod_cast hq) ⟨hX0, hXq⟩ ⟨hY0, hYq⟩ ⟨hZ0', hZq'⟩
    have hnot : ¬ (mget x.X x.n i k + mget x.Y x.n k j = mget x.Z x.n i j + x.q) := by
      have : (mget x.Z x.n i j).toNat + 1 ≥ x.q := by omega
      have e1 : mget x.X x.n i k < x.q := hXq
      have e2 : mget x.Y x.n k j < x.q := hYq
      omega
    by_cases h1 : mget x.EX x.n i k = 1 <;> by_cases h2 : mget x.EY x.n k j = 1 <;>
      by_cases h3 : mget x.X x.n i k + mget x.Y x.n k j = mget x.Z x.n i j <;>
      simp [h1, h2, h3, hnot, hc]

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


namespace APSPResearch
namespace Modular

open Light ThreeSumApsp

variable {lim : Limits} {d : ℕ}

/-- The count host: zero the operand area, write the two monomial operands, one polynomial
product, read two coefficients per cell.  Procedures: `pf` fill, `pb` fillBits, `pr` readOut,
`pe` the product. -/
def countBody (pe pf pb pr : ℕ) : Stmt :=
  .set 9 (v 0 *' v 0) ;; .set 10 (v 9 *' v 1) ;; .set 11 (v 8 +' v 10) ;;
  .set 12 (v 11 +' v 10) ;; .set 13 (v 12 +' v 9 *' (v 1 +' v 1 -' k 1)) ;;
  .set 14 (v 10 +' v 10) ;;
  .call pf [v 8, v 14, k 0] 15 ;;
  .call pb [v 8, v 5, v 2, v 9, v 1] 15 ;;
  .call pb [v 11, v 6, v 3, v 9, v 1] 15 ;;
  .call pe [v 0, v 0, v 0, v 1, k 1, v 8, v 11, v 12, v 13] 15 ;;
  .call pr [v 7, v 4, v 12, v 9, v 1] 15

def countTime (T₀ : List ℕ → ℕ) (ps : List ℕ) : ℕ :=
  T₀ [ps.getD 0 0, ps.getD 0 0, ps.getD 0 0, ps.getD 1 0, 1] +
    600 * (ps.getD 0 0 * ps.getD 0 0 * ps.getD 1 0) + 1000

def countNeed (need₀ : List ℕ → Need) (ps : List ℕ) : Need :=
  let n := ps.getD 0 0
  let q := ps.getD 1 0
  let c := need₀ [n, n, n, q, 1]
  { word := c.word + 100, cells := 4 * (n * n * q) + 10 + c.cells, depth := c.depth + 2 }

set_option maxHeartbeats 4000000 in
theorem count_spec (P₀ R : Program) {pe : ℕ} {T₀ : List ℕ → ℕ} {need₀ : List ℕ → Need}
    (hsol : SolvesN polyProdTask P₀ pe T₀ need₀) (x : CountInst) {μ : ℕ → ℤ} {fr : ℕ}
    (hpre : CountInst.Pre x μ fr)
    (hok : (countNeed need₀ (countTask.pars x)).Ok lim fr d) :
    Ends lim ((P₀ ++ [fillBody, fillBitsBody, readOutBody,
        countBody pe P₀.length (P₀.length + 1) (P₀.length + 2)]) ++ R) d
      (countBody pe P₀.length (P₀.length + 1) (P₀.length + 2))
      ⟨frame (countTask.args x ++ [(fr : ℤ)]), μ⟩ (countTime T₀ (countTask.pars x))
      fun σ' => countTask.Post x μ fr (σ'.loc 0) σ'.mem := by
  obtain ⟨hn1, hq1, lenX, lenY, lenZ, lenEX, lenEY, segX, segY, segZ, segEX, segEY, inX, inY, inZ,
    bitEX, bitEY, bX, bY, bZ, bEX, bEY, bCnt⟩ := hpre
  have hpars : countTask.pars x = [x.n, x.q] := rfl
  rw [hpars] at hok ⊢
  have hword : (((need₀ [x.n, x.n, x.n, x.q, 1]).word + 100 : ℕ) : ℤ) ≤ lim.word := by
    simpa [countNeed] using hok.word
  have hcells : fr + (4 * (x.n * x.n * x.q) + 10 + (need₀ [x.n, x.n, x.n, x.q, 1]).cells) ≤
      lim.space := by simpa [countNeed] using hok.cells
  have hdepth : d + ((need₀ [x.n, x.n, x.n, x.q, 1]).depth + 2) ≤ lim.depth := by
    simpa [countNeed] using hok.depth
  have hspace := hok.space
  obtain ⟨nn, hnn⟩ : ∃ nn, nn = x.n * x.n := ⟨_, rfl⟩
  obtain ⟨nnq, hnnq⟩ : ∃ nnq, nnq = nn * x.q := ⟨_, rfl⟩
  obtain ⟨nm, hnm⟩ : ∃ nm, nm = nn * (x.q + x.q - 1) := ⟨_, rfl⟩
  have hnnZ : (x.n : ℤ) * x.n = nn := by rw [hnn]; push_cast; ring
  have hnnqZ : (nn : ℤ) * x.q = nnq := by rw [hnnq]; push_cast; ring
  have hnmZ : (nn : ℤ) * ((x.q : ℤ) + x.q - 1) = nm := by
    rw [hnm]; push_cast [Nat.cast_sub (by omega : 1 ≤ x.q + x.q)]; ring
  have h1nn : 1 ≤ nn := by rw [hnn]; exact Nat.one_le_iff_ne_zero.2 (by positivity)
  have hnnnnq : nn ≤ nnq := by rw [hnnq]; exact Nat.le_mul_of_pos_right _ (by omega)
  have hnmle : nm ≤ 2 * nnq := by rw [hnm, hnnq]; nlinarith
  have hnmge : nn ≤ nm := by rw [hnm]; exact Nat.le_mul_of_pos_right _ (by omega)
  have hnle : x.n ≤ nn := by rw [hnn]; exact Nat.le_mul_of_pos_right _ (by omega)
  have hcells' : fr + (4 * nnq + 10 + (need₀ [x.n, x.n, x.n, x.q, 1]).cells) ≤ lim.space := by
    rw [hnnq, hnn]; simpa [Nat.mul_assoc] using hcells
  change Ends lim _ d (countBody pe P₀.length (P₀.length + 1) (P₀.length + 2))
    ⟨frame [(x.n : ℤ), x.q, x.x, x.y, x.z, x.ex, x.ey, x.cnt, fr], μ⟩ _ _
  have hqle : x.q ≤ nnq := by rw [hnnq]; exact Nat.le_mul_of_pos_left _ (by omega)
  have hnq : x.n * x.n * x.q = nnq := by rw [hnnq, hnn]
  have htime : countTime T₀ [x.n, x.q] = T₀ [x.n, x.n, x.n, x.q, 1] + 600 * nnq + 1000 := by
    simp [countTime, hnq]
  rw [htime]
  unfold countBody
  light_set (nn : ℤ) using hnnZ
  light_set (nnq : ℤ) using hnnqZ
  light_set ((fr + nnq : ℕ) : ℤ)
  light_set ((fr + nnq + nnq : ℕ) : ℤ)
  light_set ((fr + nnq + nnq + nm : ℕ) : ℤ) using hnmZ
  light_set ((nnq + nnq : ℕ) : ℤ)
  have hw0 : (100 : ℤ) ≤ lim.word := by omega
  have hget : ∀ i, i < 4 → ((P₀ ++ [fillBody, fillBitsBody, readOutBody,
      countBody pe P₀.length (P₀.length + 1) (P₀.length + 2)]) ++ R)[P₀.length + i]? =
      [some fillBody, some fillBitsBody, some readOutBody,
        some (countBody pe P₀.length (P₀.length + 1) (P₀.length + 2))][i]? := by
    intro i hi
    rw [List.getElem?_append_left (by simp; omega)]
    rw [List.getElem?_append_right (by omega)]
    interval_cases i <;> simp
  have hfill : Meets lim ((P₀ ++ [fillBody, fillBitsBody, readOutBody,
      countBody pe P₀.length (P₀.length + 1) (P₀.length + 2)]) ++ R) P₀.length (d + 1)
      [(fr : ℤ), ((nnq + nnq : ℕ) : ℤ), 0] μ (fillTime (nnq + nnq)) fun _ μ' =>
      Seg μ' fr (List.replicate (nnq + nnq) 0) ∧ SameOutside μ μ' fr (nnq + nnq) :=
    fill_meets (by have := hget 0 (by omega); simpa using this) hspace (by omega)
  light_call hfill using fillTime with r μ1 ⟨hseg1, hso1⟩
  have hnnq' : nn * x.q = nnq := hnnq.symm
  have hlenE : x.EX.length = nn := by rw [lenEX, hnn]
  have hlenEY : x.EY.length = nn := by rw [lenEY, hnn]
  have hlenX : x.X.length = nn := by rw [lenX, hnn]
  have hlenY : x.Y.length = nn := by rw [lenY, hnn]
  have hlenZ : x.Z.length = nn := by rw [lenZ, hnn]
  have bX' : x.x + nn ≤ fr := by rw [hnn]; omega
  have bY' : x.y + nn ≤ fr := by rw [hnn]; omega
  have bZ' : x.z + nn ≤ x.cnt := by rw [hnn]; omega
  have bEX' : x.ex + nn ≤ fr := by rw [hnn]; omega
  have bEY' : x.ey + nn ≤ fr := by rw [hnn]; omega
  have bCnt' : x.cnt + nn ≤ fr := by rw [hnn]; omega
  have hkeep1 : ∀ z, z < fr → μ1 z = μ z := fun z hz => hso1 z (Or.inl hz)
  have hfbA : Meets lim ((P₀ ++ [fillBody, fillBitsBody, readOutBody,
      countBody pe P₀.length (P₀.length + 1) (P₀.length + 2)]) ++ R) (P₀.length + 1) (d + 1)
      [(fr : ℤ), x.ex, x.x, nn, x.q] μ1 (60 * nn + 20) fun _ μ' =>
      (∀ t < nn * x.q, μ' (fr + t) = bitv x.EX x.X x.q t) ∧ SameOutside μ1 μ' fr (nn * x.q) :=
    fillBits_meets (by have := hget 1 (by omega); simpa using this) hq1
      (Seg.of_sameOutside segEX hso1 (Or.inl (by omega)))
      (Seg.of_sameOutside segX hso1 (Or.inl (by omega))) hlenE hlenX bitEX inX
      (fun t ht => by rw [hseg1 t (by simp; omega)]; exact List.getElem_replicate ..)
      bEX' bX' hspace (by omega) (by omega)
  light_call hfbA using hnnq' with r μ2 ⟨hA2, hso2⟩
  have hkeep2 : ∀ z, z < fr → μ2 z = μ z := fun z hz => (hso2 z (Or.inl hz)).trans (hkeep1 z hz)
  have hzeroB : ∀ t < nnq, μ2 (fr + nnq + t) = 0 := by
    intro t ht
    rw [hso2 _ (Or.inr (by omega))]
    rw [show fr + nnq + t = fr + (nnq + t) by omega, hseg1 (nnq + t) (by simp; omega)]
    exact List.getElem_replicate ..
  have hfbB : Meets lim ((P₀ ++ [fillBody, fillBitsBody, readOutBody,
      countBody pe P₀.length (P₀.length + 1) (P₀.length + 2)]) ++ R) (P₀.length + 1) (d + 1)
      [((fr + nnq : ℕ) : ℤ), x.ey, x.y, nn, x.q] μ2 (60 * nn + 20) fun _ μ' =>
      (∀ t < nn * x.q, μ' (fr + nnq + t) = bitv x.EY x.Y x.q t) ∧
        SameOutside μ2 μ' (fr + nnq) (nn * x.q) :=
    fillBits_meets (by have := hget 1 (by omega); simpa using this) hq1
      (segEY.congr fun i hi => hkeep2 _ (by omega))
      (segY.congr fun i hi => hkeep2 _ (by omega)) hlenEY hlenY bitEY inY
      (fun t ht => hzeroB t (by omega)) (by omega) (by omega) hspace (by omega) (by omega)
  light_call hfbB using hnnq' with r μ3 ⟨hB3, hso3⟩
  have hnm' : x.n * x.n * (2 * x.q - 1) = nm := by rw [hnm, hnn]; congr 2; omega
  let x' := ppInst x fr (fr + nnq) (fr + nnq + nnq)
  have hAlen : x'.A.length = x.n * x.n * x.q := by simp [x', ppInst]
  have hBlen : x'.B.length = x.n * x.n * x.q := by simp [x', ppInst]
  have hA3 : ∀ t < nnq, μ3 (fr + t) = bitv x.EX x.X x.q t := fun t ht => by
    rw [hso3 _ (Or.inl (by omega))]; exact hA2 t (by omega)
  have hpre' : PolyProdInst.Pre x' μ3 (fr + nnq + nnq + nm) := by
    have hbd : ∀ (E X : List ℤ) (v : ℤ), v ∈ (List.range (x.n * x.n * x.q)).map (bitv E X x.q) →
        |v| ≤ ((1 : ℕ) : ℤ) := by
      intro E X v hv
      obtain ⟨t, -, rfl⟩ := List.mem_map.1 hv
      unfold bitv; split_ifs <;> simp
    refine ⟨hq1, hAlen, hBlen, ?_, ?_, hbd _ _, hbd _ _, ?_, ?_, ?_⟩
    · intro i hi
      have hi' : i < nnq := by rw [hAlen, hnq] at hi; exact hi
      show μ3 (fr + i) = _
      rw [hA3 i hi']
      simp [x', ppInst]
    · intro i hi
      have hi' : i < nnq := by rw [hBlen, hnq] at hi; exact hi
      show μ3 (fr + nnq + i) = _
      rw [hB3 i (by omega)]
      simp [x', ppInst]
    · show fr + x.n * x.n * x.q ≤ fr + nnq + nnq
      omega
    · show fr + nnq + x.n * x.n * x.q ≤ fr + nnq + nnq
      omega
    · show fr + nnq + nnq + x.n * x.n * (2 * x.q - 1) ≤ fr + nnq + nnq + nm
      omega
  have hok' : (need₀ [x'.d₁, x'.d₂, x'.d₃, x'.L, x'.Bd]).Ok lim (fr + nnq + nnq + nm) (d + 1) := by
    refine ⟨?_, ?_, hspace, ?_⟩
    · have : (need₀ [x.n, x.n, x.n, x.q, 1]).word ≤ (need₀ [x.n, x.n, x.n, x.q, 1]).word + 100 :=
        by omega
      exact le_trans (by exact_mod_cast this) hword
    · show fr + nnq + nnq + nm + (need₀ [x.n, x.n, x.n, x.q, 1]).cells ≤ lim.space
      omega
    · show d + 1 + (need₀ [x.n, x.n, x.n, x.q, 1]).depth ≤ lim.depth
      omega
  have hpp : Meets lim _ pe (d + 1) [(x.n : ℤ), x.n, x.n, x.q, ((1 : ℕ) : ℤ), fr,
      ((fr + nnq : ℕ) : ℤ), ((fr + nnq + nnq : ℕ) : ℤ), ((fr + nnq + nnq + nm : ℕ) : ℤ)] μ3 (T₀ [x.n, x.n, x.n, x.q, 1]) _ := hsol.meets ([fillBody, fillBitsBody, readOutBody,
      countBody pe P₀.length (P₀.length + 1) (P₀.length + 2)] ++ R) x' hpre' hok'
  rw [← List.append_assoc] at hpp
  light_call hpp using htime with r μ4 ⟨hseg4, hk4⟩
  have hkeep3 : ∀ z, z < fr → μ3 z = μ z := fun z hz =>
    (hso3 z (Or.inl (by omega))).trans (hkeep2 z hz)
  have hkeep4 : ∀ z, z < fr → μ4 z = μ z := fun z hz =>
    (hk4 z ⟨by show z < fr + nnq + nnq + nm; omega, Or.inl (by show z < fr + nnq + nnq; omega)⟩).trans (hkeep3 z hz)
  let cf : ℕ → ℕ → ℤ := fun c e => polyProdCoeff x' (c / x.n) (c % x.n) e
  have hlen4 : (polyProdList x').length = nm := by
    simp [polyProdList, x', ppInst, hnm']
  have hout : ∀ c < nn, ∀ e < x.q + x.q - 1,
      μ4 (fr + nnq + nnq + c * (x.q + x.q - 1) + e) = cf c e := by
    intro c hc e he
    have hlt : c * (x.q + x.q - 1) + e < nm := by
      have h5 : (c + 1) * (x.q + x.q - 1) ≤ nn * (x.q + x.q - 1) := Nat.mul_le_mul_right _ hc
      rw [Nat.add_mul] at h5
      omega
    have := hseg4 (c * (x.q + x.q - 1) + e) (by rw [hlen4]; exact hlt)
    show μ4 (fr + nnq + nnq + c * (x.q + x.q - 1) + e) = _
    rw [show fr + nnq + nnq + c * (x.q + x.q - 1) + e =
      fr + nnq + nnq + (c * (x.q + x.q - 1) + e) by omega]
    refine this.trans ?_
    have h2 : 2 * x.q - 1 = x.q + x.q - 1 := by omega
    have h3 : (c * (x.q + x.q - 1) + e) / (2 * x.q - 1) = c := by
      rw [h2, Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt he]; simp
    have h4 : (c * (x.q + x.q - 1) + e) % (2 * x.q - 1) = e := by
      rw [h2, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt he]
    simp [polyProdList, x', ppInst, h3, h4, cf]
  have hbd : ∀ c < nn, ∀ e < x.q + x.q - 1, 2 * |cf c e| ≤ lim.word := by
    intro c hc e he
    have hcn : c / x.n < x.n := by
      rw [Nat.div_lt_iff_lt_mul (by omega)]; rw [hnn] at hc; exact hc
    have hcn' : c % x.n < x.n := Nat.mod_lt _ (by omega)
    have := ppCoeff_eq x fr (fr + nnq) (fr + nnq + nnq) hq1 inX inY hcn hcn' e
    have hle : |cf c e| ≤ x.n := by
      show |polyProdCoeff x' (c / x.n) (c % x.n) e| ≤ _
      rw [this, abs_of_nonneg (by positivity)]
      exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)
    have h2 : 2 * (x.n : ℤ) ≤ lim.word := by
      have : 2 * x.n ≤ lim.space := by omega
      have h3 : ((2 * x.n : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast this
      push_cast at h3; omega
    linarith
  have hrd : Meets lim ((P₀ ++ [fillBody, fillBitsBody, readOutBody,
      countBody pe P₀.length (P₀.length + 1) (P₀.length + 2)]) ++ R) (P₀.length + 2) (d + 1)
      [(x.cnt : ℤ), x.z, ((fr + nnq + nnq : ℕ) : ℤ), nn, x.q] μ4 (100 * nn + 20) fun _ μ' =>
      (∀ c < nn, μ' (x.cnt + c) = readVal cf x.Z x.q c) ∧ SameOutside μ4 μ' x.cnt nn :=
    readOut_meets (by have := hget 2 (by omega); simpa using this) cf hq1
      (segZ.congr fun i hi => hkeep4 _ (by omega)) hlenZ inZ
      (fun c hc e he => hout c hc e he) hbd bZ' (by omega) hspace (by omega) (by rw [← hnm]; omega)
  light_call hrd with r μ5 ⟨hR5, hso5⟩
  show Seg μ5 x.cnt (countList x) ∧ KeptBut μ μ5 fr x.cnt (x.n * x.n)
  refine ⟨?_, ?_⟩
  · intro i hi
    have hi' : i < nn := by
      simpa [countList, hnn] using hi
    rw [hR5 i hi']
    simp only [countList, List.getElem_map, List.getElem_range]
    have hcn : i / x.n < x.n := by
      rw [Nat.div_lt_iff_lt_mul (by omega)]; rw [hnn] at hi'; exact hi'
    have hcn' : i % x.n < x.n := Nat.mod_lt _ (by omega)
    rw [countAt_eq x fr (fr + nnq) (fr + nnq + nnq) hq1 inX inY inZ hcn hcn']
    unfold readVal
    have hm : mget x.Z x.n (i / x.n) (i % x.n) = x.Z.getD i 0 := by
      unfold mget; rw [Nat.div_add_mod' ]
    rw [hm]
  · intro z ⟨hz, hout⟩
    have h5 : μ5 z = μ4 z := hso5 z (by rw [hnn]; exact hout)
    rw [h5]
    exact hkeep4 z hz


theorem count_asymp (T₀ : List ℕ → ℕ) (ε : ℝ) (hε : 0 < ε) (C₀ : ℝ)
    (hC : ∀ n q : ℕ, 2 ≤ n → (T₀ [n, n, n, q, 1] : ℝ) ≤
      C₀ * (n : ℝ) ^ ((9 : ℝ) / 4 + ε / 2) * ((q : ℝ) + 1) ^ (1 + ε / 2)) :
    ∃ C : ℝ, ∀ n q : ℕ, 2 ≤ n → 1 ≤ q →
      (countTime T₀ [n, q] : ℝ) ≤ C * (n : ℝ) ^ ((9 : ℝ) / 4 + ε) * (q : ℝ) ^ (1 + ε) := by
  refine ⟨max C₀ 0 * 2 ^ (1 + ε / 2) + 1600, fun n q hn hq => ?_⟩
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hn0 : (0 : ℝ) < n := by linarith
  have hq0 : (0 : ℝ) < q := by linarith
  have h1 := hC n q hn
  -- (q+1)^(1+ε/2) ≤ 2^(1+ε/2) q^(1+ε)
  have hq2 : ((q : ℝ) + 1) ^ (1 + ε / 2) ≤ 2 ^ (1 + ε / 2) * (q : ℝ) ^ (1 + ε) := by
    have : ((q : ℝ) + 1) ≤ 2 * q := by linarith
    calc ((q : ℝ) + 1) ^ (1 + ε / 2) ≤ (2 * (q : ℝ)) ^ (1 + ε / 2) :=
          Real.rpow_le_rpow (by positivity) this (by positivity)
      _ = 2 ^ (1 + ε / 2) * (q : ℝ) ^ (1 + ε / 2) := Real.mul_rpow (by norm_num) hq0.le
      _ ≤ 2 ^ (1 + ε / 2) * (q : ℝ) ^ (1 + ε) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hq1 (by linarith))
            (by positivity)
  have hn2 : (n : ℝ) ^ ((9 : ℝ) / 4 + ε / 2) ≤ (n : ℝ) ^ ((9 : ℝ) / 4 + ε) :=
    Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
  have hnn : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ ((9 : ℝ) / 4 + ε) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by push_cast; linarith)
  have hqq : (q : ℝ) ≤ (q : ℝ) ^ (1 + ε) := by
    calc (q : ℝ) = (q : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hq1 (by linarith)
  have hP : 0 ≤ (n : ℝ) ^ ((9 : ℝ) / 4 + ε) := by positivity
  have hQ : 0 ≤ (q : ℝ) ^ (1 + ε) := by positivity
  have hcd : (countTime T₀ [n, q] : ℝ) = (T₀ [n, n, n, q, 1] : ℝ) + 600 * ((n : ℝ) ^ 2 * q) + 1000 := by
    simp only [countTime, List.getD_cons_zero, List.getD_cons_succ]
    push_cast; ring
  rw [hcd]
  have hT1 : (T₀ [n, n, n, q, 1] : ℝ) ≤ max C₀ 0 * 2 ^ (1 + ε / 2) *
      (n : ℝ) ^ ((9 : ℝ) / 4 + ε) * (q : ℝ) ^ (1 + ε) := by
    calc (T₀ [n, n, n, q, 1] : ℝ) ≤ C₀ * (n : ℝ) ^ ((9 : ℝ) / 4 + ε / 2) * ((q : ℝ) + 1) ^ (1 + ε / 2) := h1
      _ ≤ max C₀ 0 * (n : ℝ) ^ ((9 : ℝ) / 4 + ε) * (2 ^ (1 + ε / 2) * (q : ℝ) ^ (1 + ε)) := by
          apply mul_le_mul _ hq2 (by positivity) (by positivity)
          exact mul_le_mul (le_max_left _ _) hn2 (by positivity) (le_max_right _ _)
      _ = _ := by ring
  have hT2 : 600 * ((n : ℝ) ^ 2 * q) + 1000 ≤ 1600 * ((n : ℝ) ^ ((9 : ℝ) / 4 + ε) * (q : ℝ) ^ (1 + ε)) := by
    have h3 : (n : ℝ) ^ 2 * q ≤ (n : ℝ) ^ ((9 : ℝ) / 4 + ε) * (q : ℝ) ^ (1 + ε) :=
      mul_le_mul hnn hqq hq0.le hP
    have h4 : 1 ≤ (n : ℝ) ^ ((9 : ℝ) / 4 + ε) * (q : ℝ) ^ (1 + ε) := by
      have a1 : 1 ≤ (n : ℝ) ^ ((9 : ℝ) / 4 + ε) := Real.one_le_rpow hn1 (by linarith)
      have a2 : 1 ≤ (q : ℝ) ^ (1 + ε) := Real.one_le_rpow hq1 (by linarith)
      nlinarith
    nlinarith
  nlinarith [hT1, hT2]

theorem one_le_prod_succ (l : List ℕ) : 1 ≤ (l.map (· + 1)).prod := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.prod_cons]; nlinarith

theorem countNeed_poly {need₀ : List ℕ → Need} (h : PolyNeedN need₀) :
    PolyNeedN (countNeed need₀) := by
  obtain ⟨s, k, hb⟩ := h
  refine ⟨s + k + 7, 3 * k + 3, fun ps => ?_⟩
  obtain ⟨n, hn⟩ : ∃ n, n = ps.getD 0 0 := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = ps.getD 1 0 := ⟨_, rfl⟩
  have hcount : countNeed need₀ ps =
      ⟨(need₀ [n, n, n, q, 1]).word + 100, 4 * (n * n * q) + 10 + (need₀ [n, n, n, q, 1]).cells,
        (need₀ [n, n, n, q, 1]).depth + 2⟩ := by
    simp [countNeed, hn, hq]
  obtain ⟨Pr, hPr⟩ : ∃ Pr, Pr = (ps.map (· + 1)).prod := ⟨_, rfl⟩
  have hA : (n + 1) * (q + 1) ≤ Pr := by
    rw [hPr, hn, hq]
    rcases ps with _ | ⟨a, _ | ⟨b, r⟩⟩
    · simp
    · simp
    · have := one_le_prod_succ r
      simp only [List.getD_cons_zero, List.getD_cons_succ, List.map_cons, List.prod_cons]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ this) |>.trans' (by rw [Nat.mul_one])
  have hPr1 : 1 ≤ Pr := by rw [hPr]; exact one_le_prod_succ ps
  have hpb : polyBound (s + k + 7) (3 * k + 3) ps = 2 ^ (s + k + 7) * Pr ^ (3 * k + 3) := by
    simp [polyBound, hPr]
  rw [hcount, hpb]
  obtain ⟨hw, hc, hd⟩ := hb [n, n, n, q, 1]
  have hcal : polyBound s k [n, n, n, q, 1] ≤ 2 ^ (s + k) * Pr ^ (3 * k + 3) := by
    simp only [polyBound, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    have hU : (n + 1) * ((n + 1) * ((n + 1) * ((q + 1) * (1 + 1)))) ≤ 2 * Pr ^ 3 := by
      have h1 : (n + 1) * ((n + 1) * ((n + 1) * (q + 1))) ≤ ((n + 1) * (q + 1)) ^ 3 := by
        have : 1 ≤ (q + 1) := by omega
        have : 1 ≤ (n + 1) := by omega
        calc (n + 1) * ((n + 1) * ((n + 1) * (q + 1))) = (n + 1) * ((n + 1) * ((n + 1) * (q + 1))) * 1 := by ring
          _ ≤ (n + 1) * ((n + 1) * ((n + 1) * (q + 1))) * ((q + 1) * (q + 1)) :=
              Nat.mul_le_mul_left _ (Nat.one_le_iff_ne_zero.2 (by positivity))
          _ = ((n + 1) * (q + 1)) ^ 3 := by ring
      calc (n + 1) * ((n + 1) * ((n + 1) * ((q + 1) * (1 + 1))))
          = 2 * ((n + 1) * ((n + 1) * ((n + 1) * (q + 1)))) := by ring
        _ ≤ 2 * ((n + 1) * (q + 1)) ^ 3 := Nat.mul_le_mul_left _ h1
        _ ≤ 2 * Pr ^ 3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hA 3)
    calc 2 ^ s * ((n + 1) * ((n + 1) * ((n + 1) * ((q + 1) * (1 + 1))))) ^ k
        ≤ 2 ^ s * (2 * Pr ^ 3) ^ k := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hU k)
      _ = 2 ^ (s + k) * Pr ^ (3 * k) := by rw [mul_pow, ← pow_mul, pow_add]; ring
      _ ≤ 2 ^ (s + k) * Pr ^ (3 * k + 3) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hPr1 (by omega))
  have hnnq : n * n * q ≤ Pr ^ (3 * k + 3) := by
    have : n * n * q ≤ Pr ^ 3 := by
      calc n * n * q ≤ (n + 1) * (n + 1) * (q + 1) := by nlinarith
        _ ≤ ((n + 1) * (q + 1)) ^ 3 := by
          have : 1 ≤ (n + 1) * (q + 1) * (q + 1) := Nat.one_le_iff_ne_zero.2 (by positivity)
          calc (n + 1) * (n + 1) * (q + 1) = (n + 1) * (n + 1) * (q + 1) * 1 := by ring
            _ ≤ (n + 1) * (n + 1) * (q + 1) * ((n + 1) * (q + 1) * (q + 1)) := Nat.mul_le_mul_left _ this
            _ = ((n + 1) * (q + 1)) ^ 3 := by ring
        _ ≤ Pr ^ 3 := Nat.pow_le_pow_left hA 3
    exact this.trans (Nat.pow_le_pow_right hPr1 (by omega))
  have hX : 1 ≤ Pr ^ (3 * k + 3) := Nat.one_le_pow _ _ hPr1
  have hY : 1 ≤ 2 ^ (s + k) := Nat.one_le_pow _ _ (by norm_num)
  have h128 : 2 ^ (s + k + 7) = 128 * 2 ^ (s + k) := by rw [pow_add]; ring
  rw [h128]
  generalize Pr ^ (3 * k + 3) = X at *
  generalize 2 ^ (s + k) = Y at *
  have hnn : n * n * q ≤ Y * X := hnnq.trans (Nat.le_mul_of_pos_left _ hY)
  have hYX : 1 ≤ Y * X := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
  rw [Nat.mul_assoc 128 Y X]
  generalize Y * X = Z at *
  refine ⟨?_, ?_, ?_⟩ <;> simp only <;> omega


theorem matrixCurve_one : matrixCurve 1 1 1 = 9 / 4 := by
  unfold matrixCurve rectangularCurve
  norm_num

open Filter in
theorem modCount_of_polyProd_done : stub_pi% @modCount_of_polyProd.stmt := by
  intro h ε hε
  obtain ⟨P₀, pe, T₀, need₀, hsol, hpoly, hbd⟩ := h (ε / 2) (by positivity)
  obtain ⟨C₀, hC₀⟩ := hbd (1, 1, 1) (by simp) 0
  refine ⟨P₀ ++ [fillBody, fillBitsBody, readOutBody,
    countBody pe P₀.length (P₀.length + 1) (P₀.length + 2)], P₀.length + 3, countTime T₀,
    countNeed need₀, ⟨countBody pe P₀.length (P₀.length + 1) (P₀.length + 2), ?_, ?_⟩,
    countNeed_poly hpoly, ?_⟩
  · rw [List.getElem?_append_right (by omega)]
    simp
  · intro R lim d x μ fr hpre hok
    exact count_spec P₀ R hsol x hpre hok
  · intro κ
    obtain ⟨C, hC⟩ := count_asymp T₀ ε hε C₀ (fun n q hn => by
      have := hC₀ n n n n q 1 hn (by simp) (by simp) (by simp) (by simp)
      simpa [matrixCurve_one] using this)
    refine ⟨C, ?_⟩
    filter_upwards [eventually_ge_atTop 2] with n hn q hq1 hqκ
    exact hC n q hn hq1

end Modular
end APSPResearch

end
end

section

@[expose] public section


/-!
# R3′-N1 second-level skeleton: definitions (`ModPp*`)

This file holds only definitions:

* **Generic Kronecker evaluator** (shared with Appendix A IP3/IP4): integer matrices `PpMat`
  (one Kronecker level, `R × X`, row-major), flat Kronecker products `ppKron`, the applied map
  `ppApply`, the stage arrays `ppStage` of the level-by-level algorithm, one mode transform
  `ppModeOut`, the evaluator output `ppEvalOut` (output transform of the pointwise product of
  the two input transforms), and scaled level formulas `PpFormula` with flat target tensors
  `ppT3`.
* **Light bodies** of the evaluator: `ppModeBody` (one mode), `ppKronBody` (all levels through
  a descriptor array, ping-pong buffers), `ppEvalBody` (two input transforms, pointwise product,
  output transform).
* **Polynomial-product layer**: digit tables `ppSpread`, the padded interleaved input layout
  `ppScatter`, the collapsing read `ppGather`, the selector/Toom levels, the plan `PpPlan`
  (finite selector menu + one Toom formula), the explicit time `ppTime`, and the covering
  predicates `PpCovers`, `PpConv.Fine` used by the rate arithmetic.
-/

namespace APSPResearch
namespace Modular

open Light

/-! ## Kronecker levels -/

/-- One Kronecker level: an `R × X` integer matrix, entry `(r,x)` at `r * X + x`. -/
structure PpMat : Type where
  R : ℕ
  X : ℕ
  M : List ℤ

/-- Entry `(r,x)`, zero outside the matrix. -/
def PpMat.get (A : PpMat) (r x : ℕ) : ℤ :=
  if r < A.R ∧ x < A.X then A.M.getD (r * A.X + x) 0 else 0

/-- The matrix of a function on `R × X`. -/
def ppMatOf (R X : ℕ) (f : ℕ → ℕ → ℤ) : PpMat :=
  ⟨R, X, (List.range (R * X)).map fun i => f (i / X) (i % X)⟩

/-- Product of the output sizes. -/
def ppRs (As : List PpMat) : ℕ := (As.map PpMat.R).prod
/-- Product of the input sizes. -/
def ppXs (As : List PpMat) : ℕ := (As.map PpMat.X).prod

/-- The Kronecker product on flat row-major indices; level 0 is the most significant digit. -/
def ppKron : List PpMat → ℕ → ℕ → ℤ
  | [], r, x => if r = 0 ∧ x = 0 then 1 else 0
  | A :: As, r, x => A.get (r / ppRs As) (x / ppXs As) * ppKron As (r % ppRs As) (x % ppXs As)

/-- The Kronecker map applied to a vector. -/
def ppApply (As : List PpMat) (v : ℕ → ℤ) (r : ℕ) : ℤ :=
  ∑ x ∈ Finset.range (ppXs As), ppKron As r x * v x

/-- Stage `j` of the level-by-level algorithm: levels `< j` applied, levels `≥ j` untouched.
Index `i` is `(prefix output digits, suffix input digits)`, row-major. -/
def ppStage (As : List PpMat) (j : ℕ) (v : ℕ → ℤ) (i : ℕ) : ℤ :=
  ∑ x ∈ Finset.range (ppXs (As.take j)),
    ppKron (As.take j) (i / ppXs (As.drop j)) x * v (x * ppXs (As.drop j) + i % ppXs (As.drop j))

/-- Size of stage `j`. -/
def ppStageSize (As : List PpMat) (j : ℕ) : ℕ := ppRs (As.take j) * ppXs (As.drop j)

/-- One mode transform: shape `(P, A.X, Q)` to `(P, A.R, Q)`. -/
def ppModeOut (A : PpMat) (Q : ℕ) (v : ℕ → ℤ) (i : ℕ) : ℤ :=
  ∑ x ∈ Finset.range A.X, A.get (i / Q % A.R) x * v ((i / Q / A.R * A.X + x) * Q + i % Q)

/-- The evaluator: output transform of the pointwise product of the two input transforms. -/
def ppEvalOut (Ls Rs Os : List PpMat) (a b : ℕ → ℤ) (z : ℕ) : ℤ :=
  ppApply Os (fun t => ppApply Ls a t * ppApply Rs b t) z

/-- The descriptor array of a level list: `X, R, table address` per level. -/
def ppDesc : List PpMat → List ℕ → List ℤ
  | A :: As, u :: us => [(A.X : ℤ), A.R, u] ++ ppDesc As us
  | _, _ => []

/-- The tables of a level list lie at the given addresses. -/
def PpTables (μ : ℕ → ℤ) (As : List PpMat) (us : List ℕ) : Prop :=
  us.length = As.length ∧ ∀ l (h : l < As.length) (h' : l < us.length),
    Seg μ us[l] As[l].M ∧ As[l].M.length = As[l].R * As[l].X

/-! ## Scaled level formulas (the bilinear layer) -/

/-- A level formula: left/right input transforms `U` (`R × X`), `V` (`R × Y`), output transform
`W` (`Z × R`), a scale `s`, and the target tensor `T` on `X × Y × Z`. -/
structure PpFormula : Type where
  U : PpMat
  V : PpMat
  W : PpMat
  s : ℤ
  T : ℕ → ℕ → ℕ → ℤ

/-- The level identity: `Σ_t W(z,t) U(t,x) V(t,y) = s · T(x,y,z)`. -/
def PpFormula.Ok (f : PpFormula) : Prop :=
  f.V.R = f.U.R ∧ f.W.X = f.U.R ∧
    ∀ x < f.U.X, ∀ y < f.V.X, ∀ z < f.W.R,
      ∑ t ∈ Finset.range f.U.R, f.W.get z t * f.U.get t x * f.V.get t y = f.s * f.T x y z

/-- The flat Kronecker product of the target tensors. -/
def ppT3 : List PpFormula → ℕ → ℕ → ℕ → ℤ
  | [], x, y, z => if x = 0 ∧ y = 0 ∧ z = 0 then 1 else 0
  | f :: Fs, x, y, z =>
      let X := ppXs (Fs.map PpFormula.U)
      let Y := ppXs (Fs.map PpFormula.V)
      let Z := ppRs (Fs.map PpFormula.W)
      (if x / X < f.U.X ∧ y / Y < f.V.X ∧ z / Z < f.W.R then f.T (x / X) (y / Y) (z / Z) else 0) *
        ppT3 Fs (x % X) (y % Y) (z % Z)

/-! ## Light bodies of the evaluator -/

/-- **One mode transform** `mode(P, X, Q, R, u, src, dst)`:
`dst[(p·R + r)·Q + q] = Σ_{x<X} u[r·X + x] · src[(p·X + x)·Q + q]`. -/
def ppModeBody : Stmt :=
  Stmt.for 7 (v 0) (Stmt.for 8 (v 3) (Stmt.for 9 (v 2)
    (.set 11 (k 0) ;;
     Stmt.for 10 (v 1)
       (.set 11 (v 11 +' M (v 4 +' v 8 *' v 1 +' v 10) *' M (v 5 +' (v 7 *' v 1 +' v 10) *' v 2 +' v 9))) ;;
     .store (v 6 +' (v 7 *' v 3 +' v 8) *' v 2 +' v 9) (v 11))))

def ppModeTime (P X Q R : ℕ) : ℕ := P * (R * (Q * (40 * X + 60) + 20) + 20) + 20

/-- **Kronecker map** `kron(nl, desc, src, dst, S, fr)` through the descriptor array `desc`
(`X, R, u` per level). Suffix products at `fr`, two buffers of size `S` above them; the result
is copied to `dst`. `pm` is the index of `ppModeBody`. -/
def ppKronBody (pm : ℕ) : Stmt :=
  .store (v 5 +' v 0) (k 1) ;;
  Stmt.for 6 (v 0)
    (.store (v 5 +' (v 0 -' k 1 -' v 6))
      (M (v 1 +' k 3 *' (v 0 -' k 1 -' v 6)) *' M (v 5 +' (v 0 -' v 6)))) ;;
  .set 7 (v 2) ;; .set 8 (k 1) ;;
  .set 10 (v 5 +' v 0 +' k 1) ;; .set 11 (v 5 +' v 0 +' k 1 +' v 4) ;;
  Stmt.for 6 (v 0)
    (.call pm [v 8, M (v 1 +' k 3 *' v 6), M (v 5 +' v 6 +' k 1), M (v 1 +' k 3 *' v 6 +' k 1),
        M (v 1 +' k 3 *' v 6 +' k 2), v 7, v 10] 13 ;;
     .set 8 (v 8 *' M (v 1 +' k 3 *' v 6 +' k 1)) ;;
     .set 7 (v 10) ;; .set 12 (v 10) ;; .set 10 (v 11) ;; .set 11 (v 12)) ;;
  Stmt.for 6 (v 8) (.store (v 3 +' v 6) (M (v 7 +' v 6)))

/-- Time of `ppKronBody` on a level list. -/
def ppKronTime (As : List PpMat) : ℕ :=
  (∑ j ∈ Finset.range As.length,
    (ppModeTime (ppRs (As.take j)) (As.getD j ⟨0, 0, []⟩).X (ppXs (As.drop (j + 1)))
      (As.getD j ⟨0, 0, []⟩).R + 100)) + 40 * As.length + 20 * ppRs As + 100

/-- **Evaluator** `eval(nl, dL, dR, dO, a, b, out, S, Tsz, fr)`: `fr[0,Tsz)` ← left transform of
`a`, `fr[Tsz,2Tsz)` ← right transform of `b`, pointwise product into the first, output transform
into `out`. `pk` is the index of `ppKronBody pm`. -/
def ppEvalBody (pk : ℕ) : Stmt :=
  .call pk [v 0, v 1, v 4, v 9, v 7, v 9 +' v 8 +' v 8] 10 ;;
  .call pk [v 0, v 2, v 5, v 9 +' v 8, v 7, v 9 +' v 8 +' v 8] 10 ;;
  Stmt.for 11 (v 8) (.store (v 9 +' v 11) (M (v 9 +' v 11) *' M (v 9 +' v 8 +' v 11))) ;;
  .call pk [v 0, v 3, v 9, v 6, v 7, v 9 +' v 8 +' v 8] 10

def ppEvalTime (Ls Rs Os : List PpMat) : ℕ :=
  ppKronTime Ls + ppKronTime Rs + ppKronTime Os + 30 * ppRs Ls + 100

/-! ## Polynomial-product layer: digit tables, layouts, reads -/

/-- Digit spreading: digit `l` (base `base`, least significant first) of `i` is moved to weight
`coef · mult^l`. Used for the interleaved selector indices and the Toom collapse. -/
def ppSpread (base mult coef n i : ℕ) : ℕ :=
  ∑ l ∈ Finset.range n, i / base ^ l % base * coef * mult ^ l

/-- **Digit table** `digits(base, mult, coef, n, T)`: `T[i] = ppSpread base mult coef n i` for
`i < base^n`, built level by level (`T[p·s + i] = T[i] + p·w`). -/
def ppDigitBody : Stmt :=
  .store (v 4) (k 0) ;; .set 5 (k 1) ;; .set 6 (v 2) ;;
  Stmt.for 7 (v 3)
    (Stmt.for 8 (v 0 -' k 1)
      (Stmt.for 9 (v 5)
        (.store (v 4 +' (v 8 +' k 1) *' v 5 +' v 9) (M (v 4 +' v 9) +' (v 8 +' k 1) *' v 6))) ;;
     .set 5 (v 5 *' v 0) ;; .set 6 (v 6 *' v 1))

def ppDigitTime (base n : ℕ) : ℕ := 40 * (n + 1) * (base + 1) * base ^ n + 40

/-- The padded interleaved operand: entry `(i,k,e)` of the `d₁ × d₂` matrix of length-`L`
polynomials `src` sits at `(TI i + TK k) · bm + e`; everything else is zero. -/
def ppScatter (d₁ d₂ L : ℕ) (TI TK : ℕ → ℕ) (bm : ℕ) (src : ℕ → ℤ) (y : ℕ) : ℤ :=
  ∑ i ∈ Finset.range d₁, ∑ k ∈ Finset.range d₂, ∑ e ∈ Finset.range L,
    if y = (TI i + TK k) * bm + e then src ((i * d₂ + k) * L + e) else 0

/-- **Scatter** `scatter(d₁, d₂, L, src, TI, TK, bm, dst, size)`: zero `dst[0,size)`, then
`dst[(TI[i] + TK[k])·bm + e] = src[(i·d₂ + k)·L + e]`. -/
def ppScatterBody : Stmt :=
  Stmt.for 9 (v 8) (.store (v 7 +' v 9) (k 0)) ;;
  Stmt.for 9 (v 0) (Stmt.for 10 (v 1) (Stmt.for 11 (v 2)
    (.store (v 7 +' (M (v 4 +' v 9) +' M (v 5 +' v 10)) *' v 6 +' v 11)
      (M (v 3 +' (v 9 *' v 1 +' v 10) *' v 2 +' v 11)))))

def ppScatterTime (d₁ d₂ L size : ℕ) : ℕ := 20 * size + d₁ * (d₂ * (40 * L + 20) + 20) + 40

/-- The collapsing read: output coefficient `e` of entry `(i,j)` sums the evaluator results at
`(TI i + TJ j) · Fm + g` over the Toom multi-indices `g` with `col g = e`. -/
def ppGather (TI TJ col : ℕ → ℕ) (Fm : ℕ) (res : ℕ → ℤ) (i j e : ℕ) : ℤ :=
  ∑ g ∈ Finset.range Fm, if col g = e then res ((TI i + TJ j) * Fm + g) else 0

/-- **Exact division** `ediv(x, D, fr)` for `D ≥ 1`, `D ∣ x`: returns `x / D`. Table of
`(D·2^i, 2^i)` pairs at `fr`; greedy subtraction from the top; sign restored. -/
def ppDivBody : Stmt :=
  .set 3 (v 0) ;; .set 8 (k 0) ;;
  .ite (v 0 <' k 0) (.set 3 (k 0 -' v 0) ;; .set 8 (k 1)) .skip ;;
  .set 4 (k 0) ;; .set 5 (v 1) ;; .set 7 (k 1) ;;
  .while (v 5 ≤' v 3)
    (.store (v 2 +' v 4 +' v 4) (v 5) ;; .store (v 2 +' v 4 +' v 4 +' k 1) (v 7) ;;
     .set 5 (v 5 +' v 5) ;; .set 7 (v 7 +' v 7) ;; .set 4 (v 4 +' k 1)) ;;
  .set 6 (k 0) ;;
  .while (k 0 <' v 4)
    (.set 4 (v 4 -' k 1) ;;
     .ite (M (v 2 +' v 4 +' v 4) ≤' v 3)
       (.set 3 (v 3 -' M (v 2 +' v 4 +' v 4)) ;; .set 6 (v 6 +' M (v 2 +' v 4 +' v 4 +' k 1)))
       .skip) ;;
  .ite (v 8 =' k 1) (.set 0 (k 0 -' v 6)) (.set 0 (v 6))

def ppDivTime (a D : ℕ) : ℕ := 80 * Nat.size (a / D) + 80

/-- **Gather** `gather(d₁, d₃, L, TI, TJ, col, Fm, res, out, D, fr)`: for every output entry
`(i,j)` zero its `2L-1` coefficients, add the results whose collapsed index `col g < 2L-1`,
and divide each coefficient exactly by `D` (`pd` is the index of `ppDivBody`). -/
def ppGatherBody (pd : ℕ) : Stmt :=
  Stmt.for 11 (v 0) (Stmt.for 12 (v 1)
    (.set 13 (v 8 +' (v 11 *' v 1 +' v 12) *' (v 2 +' v 2 -' k 1)) ;;
     Stmt.for 14 (v 2 +' v 2 -' k 1) (.store (v 13 +' v 14) (k 0)) ;;
     .set 15 (v 7 +' (M (v 3 +' v 11) +' M (v 4 +' v 12)) *' v 6) ;;
     Stmt.for 14 (v 6)
       (.ite (M (v 5 +' v 14) <' v 2 +' v 2 -' k 1)
         (.store (v 13 +' M (v 5 +' v 14)) (M (v 13 +' M (v 5 +' v 14)) +' M (v 15 +' v 14)))
         .skip) ;;
     Stmt.for 14 (v 2 +' v 2 -' k 1)
       (.call pd [M (v 13 +' v 14), v 9, v 10] 16 ;; .store (v 13 +' v 14) (v 16))))

/-- Time of the gather, given a bound `Dt` on each division's time. -/
def ppGatherTime (d₁ d₃ L Fm Dt : ℕ) : ℕ :=
  d₁ * (d₃ * (60 * (2 * L) + 60 * Fm + 2 * L * (Dt + 40) + 100) + 20) + 20

/-! ## Levels of the polynomial product -/

open APSPResearch in
/-- Left weight of a menu action on natural indices (zero outside). -/
def ppLW (a : SelectorArenaMenuAction) (t p q : ℕ) : ℤ :=
  if h : t < a.rank ∧ p < a.rows ∧ q < a.inner then
    a.formula.formula.leftWeight ⟨t, h.1⟩ (⟨p, h.2.1⟩, ⟨q, h.2.2⟩) else 0

def ppRW (a : SelectorArenaMenuAction) (t q j : ℕ) : ℤ :=
  if h : t < a.rank ∧ q < a.inner ∧ j < a.cols then
    a.formula.formula.rightWeight ⟨t, h.1⟩ (⟨q, h.2.1⟩, ⟨j, h.2.2⟩) else 0

def ppOW (a : SelectorArenaMenuAction) (i j t : ℕ) : ℤ :=
  if h : i < a.rows ∧ j < a.cols ∧ t < a.rank then
    a.formula.formula.outputWeight (⟨i, h.1⟩, ⟨j, h.2.1⟩) ⟨t, h.2.2⟩ else 0

/-- Selector levels: left digit `p·inner + q`, right digit `q·cols + j`, output digit `i·cols + j`. -/
def ppSelU (a : SelectorArenaMenuAction) : PpMat :=
  ppMatOf a.rank (a.rows * a.inner) fun t x => ppLW a t (x / a.inner) (x % a.inner)
def ppSelV (a : SelectorArenaMenuAction) : PpMat :=
  ppMatOf a.rank (a.inner * a.cols) fun t y => ppRW a t (y / a.cols) (y % a.cols)
def ppSelW (a : SelectorArenaMenuAction) : PpMat :=
  ppMatOf (a.rows * a.cols) a.rank fun z t => ppOW a (z / a.cols) (z % a.cols) t

/-- A scaled integer formula for linear convolution of two length-`b` blocks (Toom: evaluation
at `2b-1` points, cleared Lagrange interpolation). `W f t`: output coefficient `f < 2b-1`. -/
structure PpConv : Type where
  b : ℕ
  two_le : 2 ≤ b
  U : ℕ → ℕ → ℤ
  V : ℕ → ℕ → ℤ
  W : ℕ → ℕ → ℤ
  scale : ℤ
  scale_pos : 0 < scale
  coeff : ∀ e₁ < b, ∀ e₂ < b, ∀ f < 2 * b - 1,
    ∑ t ∈ Finset.range (2 * b - 1), W f t * U t e₁ * V t e₂ = if e₁ + e₂ = f then scale else 0

def PpConv.Um (c : PpConv) : PpMat := ppMatOf (2 * c.b - 1) c.b c.U
def PpConv.Vm (c : PpConv) : PpMat := ppMatOf (2 * c.b - 1) c.b c.V
def PpConv.Wm (c : PpConv) : PpMat := ppMatOf (2 * c.b - 1) (2 * c.b - 1) c.W

/-- The three level lists for `n` selector levels and `m` Toom levels. -/
def ppLs (a : SelectorArenaMenuAction) (c : PpConv) (n m : ℕ) : List PpMat :=
  List.replicate n (ppSelU a) ++ List.replicate m c.Um
def ppRsL (a : SelectorArenaMenuAction) (c : PpConv) (n m : ℕ) : List PpMat :=
  List.replicate n (ppSelV a) ++ List.replicate m c.Vm
def ppOs (a : SelectorArenaMenuAction) (c : PpConv) (n m : ℕ) : List PpMat :=
  List.replicate n (ppSelW a) ++ List.replicate m c.Wm

/-! ## Plan, time, covering -/

/-- A plan: a nonempty finite selector menu (one action per requested shape) and one Toom
formula. -/
structure PpPlan : Type where
  acts : List SelectorArenaMenuAction
  conv : PpConv
  acts_ne : acts ≠ []
  dims : ∀ a ∈ acts, 2 ≤ a.rows ∧ 2 ≤ a.inner ∧ 2 ≤ a.cols ∧
    a.rows * a.inner ≤ a.rank ∧ a.inner * a.cols ≤ a.rank ∧ a.rows * a.cols ≤ a.rank

/-- Selector power needed for `d₁ × d₂ × d₃`. -/
def ppN (a : SelectorArenaMenuAction) (d₁ d₂ d₃ : ℕ) : ℕ :=
  max (Nat.clog a.rows d₁) (max (Nat.clog a.inner d₂) (Nat.clog a.cols d₃))

def ppMinList : List ℕ → ℕ
  | [] => 0
  | [x] => x
  | x :: xs => min x (ppMinList xs)

/-- Cost of the cheapest action (the native selection takes the first minimizer). -/
def ppCost (pl : PpPlan) (d₁ d₂ d₃ : ℕ) : ℕ :=
  ppMinList (pl.acts.map fun a => a.rank ^ ppN a d₁ d₂ d₃)

/-- The logarithmic factor: levels, division rounds, selection. -/
def ppLog (ps : List ℕ) : ℕ := Nat.log 2 (ps.sum + 2) + 1

/-- **The explicit time of the native solver**, `ps = [d₁, d₂, d₃, L, Bd]`. -/
def ppTime (pl : PpPlan) (K : ℕ) (ps : List ℕ) : ℕ :=
  K * (ppLog ps ^ 2 * (ppCost pl (ps.getD 0 0) (ps.getD 1 0) (ps.getD 2 0) *
    (2 * pl.conv.b - 1) ^ Nat.clog pl.conv.b (ps.getD 3 0)) + 1)

/-- An action realizes the shape `s = (l,w,c)` at slack `ε`: its dimensions are
`2^{θl}, 2^{θw}, 2^{θc}` and its rank is at most `2^{θ(M(l,w,c)+ε)}`. -/
def PpCovers (a : SelectorArenaMenuAction) (s : ℚ × ℚ × ℚ) (ε : ℝ) : Prop :=
  ∃ θ : ℝ, 0 < θ ∧ (a.rows : ℝ) = 2 ^ (θ * s.1) ∧ (a.inner : ℝ) = 2 ^ (θ * s.2.1) ∧
    (a.cols : ℝ) = 2 ^ (θ * s.2.2) ∧
    (a.rank : ℝ) ≤ 2 ^ (θ * (matrixCurve s.1 s.2.1 s.2.2 + ε))

/-- The Toom block is fine at slack `ε`: `2b-1 ≤ b^{1+ε}`. -/
def PpConv.Fine (c : PpConv) (ε : ℝ) : Prop :=
  ((2 * c.b - 1 : ℕ) : ℝ) ≤ (c.b : ℝ) ^ (1 + ε)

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
`modPolyProd_rate_of_parts` derives
`PolyProdRate S` from the three first-level parts

* `ppPlan_exists` (PP-M8, math): a plan (selector menu + Toom formula) covering every shape;
* `ppNative_exists` (PP-NT, native): a Light solver of `polyProdTask` in time `ppTime pl K`;
* `ppTime_rate` (PP-M7, real arithmetic): `ppTime` is within the rate.
-/

namespace APSPResearch
namespace Modular

open Light Filter

/-! ## First level -/

/-- **PP-M8.** A plan for every finite list of positive shapes. -/
def PpPlanExists : Prop :=
  ∀ S : List (ℚ × ℚ × ℚ), (∀ s ∈ S, 0 < s.1 ∧ 0 < s.2.1 ∧ 0 < s.2.2) →
    ∀ ε : ℝ, 0 < ε → ∃ pl : PpPlan, (∀ s ∈ S, ∃ a ∈ pl.acts, PpCovers a s ε) ∧ pl.conv.Fine ε

/-- **PP-NT.** Every plan has a native solver in time `ppTime pl K`. -/
def PpNativeExists : Prop :=
  ∀ pl : PpPlan, ∃ (K : ℕ) (P : Program) (entry : ℕ) (need : List ℕ → Need),
    SolvesN polyProdTask P entry (ppTime pl K) need ∧ PolyNeedN need

/-- **PP-M7.** The explicit time is within the rate (slack `2ε`). -/
def PpTimeRate : Prop :=
  ∀ (pl : PpPlan) (K : ℕ) (s : ℚ × ℚ × ℚ) (ε : ℝ) (κ : ℕ), 0 < ε →
    (0 < s.1 ∧ 0 < s.2.1 ∧ 0 < s.2.2) → (∃ a ∈ pl.acts, PpCovers a s ε) → pl.conv.Fine ε →
    ∃ C : ℝ, ∀ N d₁ d₂ d₃ L Bd : ℕ, 2 ≤ N → Bd ≤ N ^ κ →
      (d₁ : ℝ) ≤ (N : ℝ) ^ (s.1 : ℝ) → (d₂ : ℝ) ≤ (N : ℝ) ^ (s.2.1 : ℝ) →
      (d₃ : ℝ) ≤ (N : ℝ) ^ (s.2.2 : ℝ) →
      (ppTime pl K [d₁, d₂, d₃, L, Bd] : ℝ) ≤
        C * (N : ℝ) ^ (matrixCurve s.1 s.2.1 s.2.2 + 2 * ε) * ((L : ℝ) + 1) ^ (1 + 2 * ε)

/-- **Composition.** -/
theorem modPolyProd_rate_of_parts (hplan : PpPlanExists) (hnat : PpNativeExists)
    (hrate : PpTimeRate) (S : List (ℚ × ℚ × ℚ))
    (hS : ∀ s ∈ S, 0 < s.1 ∧ 0 < s.2.1 ∧ 0 < s.2.2) : PolyProdRate S := by
  intro ε hε
  obtain ⟨pl, hcov, hfine⟩ := hplan S hS (ε / 2) (by positivity)
  obtain ⟨K, P, entry, need, hsol, hneed⟩ := hnat pl
  refine ⟨P, entry, ppTime pl K, need, hsol, hneed, fun s hs κ => ?_⟩
  obtain ⟨C, hC⟩ := hrate pl K s (ε / 2) κ (by positivity) (hS s hs) (hcov s hs) hfine
  refine ⟨C, fun N d₁ d₂ d₃ L Bd hN hBd h1 h2 h3 => ?_⟩
  have h := hC N d₁ d₂ d₃ L Bd hN hBd h1 h2 h3
  rwa [show 2 * (ε / 2) = ε by ring] at h

/-! ## Second level: the generic Kronecker evaluator (shared with IP3/IP4) -/

set_option linter.unusedVariables false in
/-- **PP-M1.** Stage arithmetic of the level-by-level algorithm. -/
def ppStage_spec.stmt (As : List PpMat) (hpos : ∀ A ∈ As, 1 ≤ A.R ∧ 1 ≤ A.X) (v : ℕ → ℤ) (_ :
    (∀ i < ppXs As, ppStage As 0 v i = v i) ∧
    (∀ j (hj : j < As.length), ∀ i < ppStageSize As (j + 1),
      ppModeOut As[j] (ppXs (As.drop (j + 1))) (ppStage As j v) i = ppStage As (j + 1) v i) ∧
    (∀ i < ppRs As, ppStage As As.length v i = ppApply As v i)) :
    Prop := True

set_option linter.unusedVariables false in
/-- **PP-M2.** Scaled level formulas: the evaluator computes the product of the scales times
the bilinear map of the Kronecker product of the targets. -/
def ppEvalOut_bilinear.stmt (Fs : List PpFormula) (hF : ∀ f ∈ Fs, f.Ok) (a b : ℕ → ℤ) (z : ℕ)
    (hz : z < ppRs (Fs.map PpFormula.W)) (_ :
    ppEvalOut (Fs.map PpFormula.U) (Fs.map PpFormula.V) (Fs.map PpFormula.W) a b z =
      (Fs.map PpFormula.s).prod *
        ∑ x ∈ Finset.range (ppXs (Fs.map PpFormula.U)),
          ∑ y ∈ Finset.range (ppXs (Fs.map PpFormula.V)), ppT3 Fs x y z * a x * b y) :
    Prop := True

set_option linter.unusedVariables false in
/-- **PP-N1.** One mode transform. -/
def ppMode_meets.stmt {lim : Limits} {P : Program} {d p : ℕ} (hp : P[p]? = some ppModeBody)
    {μ : ℕ → ℤ} {Pn Q u src dst : ℕ} (A : PpMat) (Bt Bv : ℕ)
    (hA : Seg μ u A.M) (hAlen : A.M.length = A.R * A.X)
    (hP : 1 ≤ Pn) (hQ : 1 ≤ Q) (hR : 1 ≤ A.R) (hX : 1 ≤ A.X)
    (hbt : ∀ r < A.R, ∀ x < A.X, |A.get r x| ≤ Bt)
    (hbv : ∀ i < Pn * A.X * Q, |μ (src + i)| ≤ Bv)
    (hword : (((A.X + 1) * Bt * Bv : ℕ) : ℤ) ≤ lim.word)
    (hsw : (lim.space : ℤ) ≤ lim.word)
    (hsrc : src + Pn * A.X * Q ≤ lim.space) (htab : u + A.R * A.X ≤ lim.space)
    (hdst : dst + Pn * A.R * Q ≤ lim.space)
    (hap1 : Apart src (Pn * A.X * Q) dst (Pn * A.R * Q))
    (hap2 : Apart u (A.R * A.X) dst (Pn * A.R * Q)) (_ :
    Meets lim P p d [(Pn : ℤ), A.X, Q, A.R, u, src, dst] μ (ppModeTime Pn A.X Q A.R)
      fun _ μ' => (∀ i < Pn * A.R * Q, μ' (dst + i) = ppModeOut A Q (fun j => μ (src + j)) i) ∧
        SameOutside μ μ' dst (Pn * A.R * Q)) :
    Prop := True


set_option linter.unusedVariables false in
/-- **PP-N3.** The evaluator: two input transforms, pointwise product, output transform. -/
def ppEval_meets.stmt {lim : Limits} {P : Program} {d p pk pm : ℕ}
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
    (hcells : fr + 2 * Tsz + Ls.length + 1 + 2 * S ≤ lim.space) (hd : d + 1 < lim.depth) (_ :
    Meets lim P p d [(Ls.length : ℤ), dL, dR, dO, a, b, out, S, Tsz, fr] μ (ppEvalTime Ls Rs Os)
      fun _ μ' => (∀ z < ppRs Os, μ' (out + z) =
          ppEvalOut Ls Rs Os (fun y => μ (a + y)) (fun y => μ (b + y)) z) ∧
        KeptBut μ μ' fr out (ppRs Os)) :
    Prop := True

/-! ## Second level: the polynomial-product layer -/

set_option linter.unusedVariables false in
/-- **PP-N4.** Digit tables. -/
def ppDigit_meets.stmt {lim : Limits} {P : Program} {d p : ℕ} (hp : P[p]? = some ppDigitBody)
    {μ : ℕ → ℤ} {base mult coef n T : ℕ} (hb : 2 ≤ base)
    (hword : (((n + 1) * (base + 1) * (coef + 1) * (mult + 1) ^ (n + 1) * base ^ (n + 1) : ℕ) : ℤ) ≤
      lim.word)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hsp : T + base ^ n ≤ lim.space) (_ :
    Meets lim P p d [(base : ℤ), mult, coef, n, T] μ (ppDigitTime base n)
      fun _ μ' => (∀ i < base ^ n, μ' (T + i) = ppSpread base mult coef n i) ∧
        SameOutside μ μ' T (base ^ n)) :
    Prop := True

set_option linter.unusedVariables false in
/-- **PP-N5.** Zero-filled padded interleaved operand. -/
def ppScatter_meets.stmt {lim : Limits} {P : Program} {d p : ℕ} (hp : P[p]? = some ppScatterBody)
    {μ : ℕ → ℤ} {d₁ d₂ L src TI TK bm dst size : ℕ} (fI fK : ℕ → ℕ)
    (hbm : 1 ≤ bm) (hdim : d₁ ≤ lim.space ∧ d₂ ≤ lim.space ∧ L ≤ lim.space)
    (hI : ∀ i < d₁, μ (TI + i) = fI i) (hK : ∀ k < d₂, μ (TK + k) = fK k)
    (hfit : ∀ i < d₁, ∀ k < d₂, ∀ e < L, (fI i + fK k) * bm + e < size)
    (hinj : ∀ i < d₁, ∀ k < d₂, ∀ e < L, ∀ i' < d₁, ∀ k' < d₂, ∀ e' < L,
      (fI i + fK k) * bm + e = (fI i' + fK k') * bm + e' → i = i' ∧ k = k' ∧ e = e')
    (hsw : (lim.space : ℤ) ≤ lim.word)
    (hsrc : src + d₁ * d₂ * L ≤ lim.space) (hTI : TI + d₁ ≤ lim.space) (hTK : TK + d₂ ≤ lim.space)
    (hdst : dst + size ≤ lim.space)
    (hap : Apart src (d₁ * d₂ * L) dst size ∧ Apart TI d₁ dst size ∧ Apart TK d₂ dst size) (_ :
    Meets lim P p d [(d₁ : ℤ), d₂, L, src, TI, TK, bm, dst, size] μ (ppScatterTime d₁ d₂ L size)
      fun _ μ' => (∀ y < size, μ' (dst + y) =
          ppScatter d₁ d₂ L fI fK bm (fun t => μ (src + t)) y) ∧ SameOutside μ μ' dst size) :
    Prop := True

set_option linter.unusedVariables false in
/-- **PP-N6.** Exact division by `D ≥ 1`. -/
def ppDiv_meets.stmt {lim : Limits} {P : Program} {d p : ℕ} (hp : P[p]? = some ppDivBody)
    {μ : ℕ → ℤ} {x : ℤ} {D fr : ℕ} (hD : 1 ≤ D) (hdvd : (D : ℤ) ∣ x)
    (hword : 2 * |x| + D + 2 ≤ lim.word) (hsw : (lim.space : ℤ) ≤ lim.word)
    (hcells : fr + 2 * Nat.size (x.natAbs / D) + 2 ≤ lim.space) (_ :
    Meets lim P p d [x, D, fr] μ (ppDivTime x.natAbs D)
      fun r μ' => r = x / D ∧ SameOutside μ μ' fr (2 * Nat.size (x.natAbs / D) + 2)) :
    Prop := True

set_option linter.unusedVariables false in
/-- **PP-N7.** Collapsing read with exact division. -/
def ppGather_meets.stmt {lim : Limits} {P : Program} {d p pd : ℕ}
    (hp : P[p]? = some (ppGatherBody pd)) (hdv : P[pd]? = some ppDivBody)
    {μ : ℕ → ℤ} {d₁ d₃ L TI TJ col Fm res rsz out D fr : ℕ} (fI fJ fc : ℕ → ℕ) (Bv Dt : ℕ)
    (hL : 1 ≤ L) (hD : 1 ≤ D) (hFm : 1 ≤ Fm)
    (hI : ∀ i < d₁, μ (TI + i) = fI i) (hJ : ∀ j < d₃, μ (TJ + j) = fJ j)
    (hc : ∀ g < Fm, μ (col + g) = fc g)
    (hfit : ∀ i < d₁, ∀ j < d₃, (fI i + fJ j) * Fm + Fm ≤ rsz)
    (hbv : ∀ y < rsz, |μ (res + y)| ≤ Bv)
    (hdvd : ∀ i < d₁, ∀ j < d₃, ∀ e < 2 * L - 1,
      (D : ℤ) ∣ ppGather fI fJ fc Fm (fun y => μ (res + y)) i j e)
    (hDt : ∀ i < d₁, ∀ j < d₃, ∀ e < 2 * L - 1,
      ppDivTime (ppGather fI fJ fc Fm (fun y => μ (res + y)) i j e).natAbs D ≤ Dt)
    (hword : (((2 * Fm + 2) * Bv + D + 2 : ℕ) : ℤ) ≤ lim.word)
    (hsw : (lim.space : ℤ) ≤ lim.word)
    (hbelow : TI + d₁ ≤ fr ∧ TJ + d₃ ≤ fr ∧ col + Fm ≤ fr ∧ res + rsz ≤ fr ∧
      out + d₁ * d₃ * (2 * L - 1) ≤ fr)
    (hap : Apart out (d₁ * d₃ * (2 * L - 1)) res rsz ∧ Apart out (d₁ * d₃ * (2 * L - 1)) TI d₁ ∧
      Apart out (d₁ * d₃ * (2 * L - 1)) TJ d₃ ∧ Apart out (d₁ * d₃ * (2 * L - 1)) col Fm)
    (hcells : fr + 2 * Nat.size ((2 * Fm + 2) * Bv) + 2 ≤ lim.space) (hd : d < lim.depth) (_ :
    Meets lim P p d [(d₁ : ℤ), d₃, L, TI, TJ, col, Fm, res, out, D, fr] μ
      (ppGatherTime d₁ d₃ L Fm Dt)
      fun _ μ' => (∀ i < d₁, ∀ j < d₃, ∀ e < 2 * L - 1,
          μ' (out + (i * d₃ + j) * (2 * L - 1) + e) =
            ppGather fI fJ fc Fm (fun y => μ (res + y)) i j e / D) ∧
        KeptBut μ μ' fr out (d₁ * d₃ * (2 * L - 1))) :
    Prop := True

set_option linter.unusedVariables false in
/-- **PP-M3.** Integer Toom formulas exist for every block length `b ≥ 2`. -/
def ppConv_exists.stmt (b : ℕ) (hb : 2 ≤ b) (_ : ∃ c : PpConv, c.b = b) :
    Prop := True

set_option linter.unusedVariables false in
/-- **PP-M4.** Correctness of the layout: the collapsed evaluator output at the interleaved
output positions is `scale^n · scale_T^m` times the polynomial product coefficient. -/
def ppPoly_correct.stmt (a : SelectorArenaMenuAction) (c : PpConv) (n m : ℕ) (x : PolyProdInst)
    (hdims : 2 ≤ a.rows ∧ 2 ≤ a.inner ∧ 2 ≤ a.cols)
    (h1 : x.d₁ ≤ a.rows ^ n) (h2 : x.d₂ ≤ a.inner ^ n) (h3 : x.d₃ ≤ a.cols ^ n)
    (hL : x.L ≤ c.b ^ m) (hL1 : 1 ≤ x.L)
    (i j e : ℕ) (hi : i < x.d₁) (hj : j < x.d₃) (he : e < 2 * x.L - 1) (_ :
    ppGather (ppSpread a.rows (a.rows * a.cols) a.cols n) (ppSpread a.cols (a.rows * a.cols) 1 n)
      (ppSpread (2 * c.b - 1) c.b 1 m) ((2 * c.b - 1) ^ m)
      (ppEvalOut (ppLs a c n m) (ppRsL a c n m) (ppOs a c n m)
        (ppScatter x.d₁ x.d₂ x.L (ppSpread a.rows (a.rows * a.inner) a.inner n)
          (ppSpread a.inner (a.rows * a.inner) 1 n) (c.b ^ m) (fun t => x.A.getD t 0))
        (ppScatter x.d₂ x.d₃ x.L (ppSpread a.inner (a.inner * a.cols) a.cols n)
          (ppSpread a.cols (a.inner * a.cols) 1 n) (c.b ^ m) (fun t => x.B.getD t 0)))
      i j e = a.formula.scale ^ n * c.scale ^ m * polyProdCoeff x i j e) :
    Prop := True

set_option linter.unusedVariables false in
def ppPlan_exists.stmt (_ : PpPlanExists) :
    Prop := True

set_option linter.unusedVariables false in
def ppNative_exists.stmt (_ : PpNativeExists) :
    Prop := True

set_option linter.unusedVariables false in
def ppTime_rate.stmt (_ : PpTimeRate) :
    Prop := True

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
# PP-M3: integer Toom formulas (`ppConv_exists`)

Evaluation at `0, …, 2b-2` and Lagrange interpolation (`convolutionTensor_rank_upper`), with the
three coefficient families cleared by their common denominators.
-/

namespace APSPResearch
namespace Modular

theorem ppConv_exists_done : stub_pi% @ppConv_exists.stmt := by
  intro b hb
  obtain ⟨X, Y, Z, h⟩ : ∃ (X : Fin (2 * b - 1) → Fin b → ℚ) (Y : Fin (2 * b - 1) → Fin b → ℚ)
      (Z : Fin (2 * b - 1) → Fin (2 * b - 1) → ℚ),
      ∀ i j k, (∑ t, Z t k * X t i * Y t j) = if i.val + j.val = k.val then 1 else 0 := by
    have := convolutionTensor_rank_upper b b
    rwa [show b + b - 1 = 2 * b - 1 by omega] at this
  let DX := alignedCommonDenominator (Function.uncurry X)
  let DY := alignedCommonDenominator (Function.uncurry Y)
  let DZ := alignedCommonDenominator (Function.uncurry Z)
  let U : ℕ → ℕ → ℤ := fun t e =>
    if h : t < 2 * b - 1 ∧ e < b then alignedClearRationalCoeff DX (X ⟨t, h.1⟩ ⟨e, h.2⟩) else 0
  let V : ℕ → ℕ → ℤ := fun t e =>
    if h : t < 2 * b - 1 ∧ e < b then alignedClearRationalCoeff DY (Y ⟨t, h.1⟩ ⟨e, h.2⟩) else 0
  let W : ℕ → ℕ → ℤ := fun f t =>
    if h : f < 2 * b - 1 ∧ t < 2 * b - 1 then
      alignedClearRationalCoeff DZ (Z ⟨t, h.2⟩ ⟨f, h.1⟩) else 0
  have hDX : (0 : ℤ) < DX := by exact_mod_cast alignedCommonDenominator_pos _
  have hDY : (0 : ℤ) < DY := by exact_mod_cast alignedCommonDenominator_pos _
  have hDZ : (0 : ℤ) < DZ := by exact_mod_cast alignedCommonDenominator_pos _
  refine ⟨⟨b, hb, U, V, W, (DX : ℤ) * DY * DZ, by positivity, ?_⟩, rfl⟩
  intro e₁ he₁ e₂ he₂ f hf
  apply Int.cast_injective (α := ℚ)
  rw [Finset.sum_range (fun t => W f t * U t e₁ * V t e₂)]
  push_cast
  have key : ∀ t : Fin (2 * b - 1),
      ((W f t : ℤ) : ℚ) * (U t e₁ : ℚ) * (V t e₂ : ℚ) =
        ((DX : ℚ) * DY * DZ) * (Z t ⟨f, hf⟩ * X t ⟨e₁, he₁⟩ * Y t ⟨e₂, he₂⟩) := by
    intro t
    simp only [U, V, W, t.isLt, he₁, he₂, hf, and_self, dite_true, Fin.eta]
    have hz := alignedClearRationalCoeff_cast DZ (Z t ⟨f, hf⟩)
      (alignedCommonDenominator_dvd (Function.uncurry Z) (t, ⟨f, hf⟩))
    have hx := alignedClearRationalCoeff_cast DX (X t ⟨e₁, he₁⟩)
      (alignedCommonDenominator_dvd (Function.uncurry X) (t, ⟨e₁, he₁⟩))
    have hy := alignedClearRationalCoeff_cast DY (Y t ⟨e₂, he₂⟩)
      (alignedCommonDenominator_dvd (Function.uncurry Y) (t, ⟨e₂, he₂⟩))
    rw [hz, hx, hy]
    ring
  simp_rw [key]
  rw [← Finset.mul_sum, h ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ⟨f, hf⟩]
  split_ifs <;> simp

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
# PP-M8: plans exist (`ppPlan_exists`)

Each positive shape `(l,w,c)` is realized by the fixed selector action of
`SelectorCurveShape.ofRational (l/w) (c/w) (M(l/w,1,c/w))` at slack `ε/w`; the curve is
homogeneous, so the action covers `(l,w,c)` with `θ = n·inner/w`. The Toom block is `b = 2^k`
with `kε ≥ 1`, so `2b-1 ≤ 2b ≤ b^{1+ε}`.
-/

namespace APSPResearch
namespace Modular

/-- The dimension facts a plan needs of its actions. -/
def PpActDims (a : SelectorArenaMenuAction) : Prop :=
  2 ≤ a.rows ∧ 2 ≤ a.inner ∧ 2 ≤ a.cols ∧
    a.rows * a.inner ≤ a.rank ∧ a.inner * a.cols ≤ a.rank ∧ a.rows * a.cols ≤ a.rank

theorem ppAction_exists (s : ℚ × ℚ × ℚ) (hs : 0 < s.1 ∧ 0 < s.2.1 ∧ 0 < s.2.2)
    (ε : ℝ) (hε : 0 < ε) : ∃ a : SelectorArenaMenuAction, PpCovers a s ε ∧ PpActDims a := by
  obtain ⟨hl, hw, hc⟩ := hs
  set l := s.1
  set w := s.2.1
  set c := s.2.2
  have hlw : 0 < l / w := div_pos hl hw
  have hcw : 0 < c / w := div_pos hc hw
  set ω := matrixCurve ((l / w : ℚ) : ℝ) 1 ((c / w : ℚ) : ℝ)
  obtain ⟨hadm, hrows, hcols⟩ :=
    SelectorCurveShape.ofRational_spec (l / w) (c / w) hlw hcw ω le_rfl
  set sh := SelectorCurveShape.ofRational (l / w) (c / w) ω
  have hw' : (0 : ℝ) < w := by exact_mod_cast hw
  obtain ⟨a, n, hn, har, hai, hac, hrank, hri, hic, hrc⟩ :=
    sh.action_exists hadm (ε / w) (by positivity)
  have hsi : 0 < sh.inner := hadm.2.1
  have hsr : 0 < sh.rows := hadm.1
  have hsc : 0 < sh.cols := hadm.2.2.1
  have hpow : ∀ x : ℕ, ((((2 : ℕ) ^ x) ^ n : ℕ) : ℝ) = (2 : ℝ) ^ ((n : ℝ) * x) := by
    intro x
    push_cast
    rw [← pow_mul, ← Real.rpow_natCast]
    congr 1; push_cast; ring
  have hlq : ((l / w : ℚ) : ℝ) = (l : ℝ) / w := by push_cast; ring
  have hcq : ((c / w : ℚ) : ℝ) = (c : ℝ) / w := by push_cast; ring
  rw [hlq] at hrows
  rw [hcq] at hcols
  refine ⟨a, ?_, ?_⟩
  · refine ⟨(n : ℝ) * sh.inner / w, by positivity, ?_, ?_, ?_, ?_⟩
    · rw [har, hpow, hrows]; congr 1; field_simp; try rfl
    · rw [hai, hpow]; congr 1; field_simp; try rfl
    · rw [hac, hpow, hcols]; congr 1; field_simp; try rfl
    · refine hrank.trans (le_of_eq ?_)
      rw [hai, hpow, ← Real.rpow_mul (by norm_num)]
      congr 1
      have hsm := matrixCurve_smul (w : ℝ) ((l / w : ℚ) : ℝ) 1 ((c / w : ℚ) : ℝ) hw'
        (by exact_mod_cast hlw) one_pos (by exact_mod_cast hcw)
      rw [hlq, hcq] at hsm
      have e1 : (w : ℝ) * ((l : ℝ) / w) = l := by field_simp
      have e2 : (w : ℝ) * ((c : ℝ) / w) = c := by field_simp
      rw [e1, e2, mul_one] at hsm
      have hω : sh.exponent = ω := rfl
      rw [hω, hsm]
      simp only [ω, hlq, hcq]
      field_simp
      try rfl
  · have h2 : ∀ x : ℕ, 0 < x → 2 ≤ (2 ^ x) ^ n := fun x hx =>
      (Nat.one_lt_pow hn.ne' (Nat.one_lt_two_pow hx.ne')).succ_le
    exact ⟨har ▸ h2 _ hsr, hai ▸ h2 _ hsi, hac ▸ h2 _ hsc, hri, hic, hrc⟩

theorem ppActions_exist (S : List (ℚ × ℚ × ℚ)) (hS : ∀ s ∈ S, 0 < s.1 ∧ 0 < s.2.1 ∧ 0 < s.2.2)
    (ε : ℝ) (hε : 0 < ε) : ∃ acts : List SelectorArenaMenuAction,
      (∀ s ∈ S, ∃ a ∈ acts, PpCovers a s ε) ∧ ∀ a ∈ acts, PpActDims a := by
  induction S with
  | nil => exact ⟨[], by simp, by simp⟩
  | cons s S ih =>
    obtain ⟨acts, h1, h2⟩ := ih fun t ht => hS t (List.mem_cons_of_mem s ht)
    obtain ⟨a, ha, hd⟩ := ppAction_exists s (hS s List.mem_cons_self) ε hε
    refine ⟨a :: acts, ?_, ?_⟩
    · intro t ht
      rcases List.mem_cons.1 ht with rfl | ht
      · exact ⟨a, List.mem_cons_self, ha⟩
      · obtain ⟨a', ha', hc'⟩ := h1 t ht
        exact ⟨a', List.mem_cons_of_mem _ ha', hc'⟩
    · intro a' ha'
      rcases List.mem_cons.1 ha' with rfl | ha'
      · exact hd
      · exact h2 a' ha'

theorem ppConv_fine_exists (ε : ℝ) (hε : 0 < ε) : ∃ c : PpConv, c.Fine ε := by
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
  have hk1 : 1 ≤ k := by
    have : (0 : ℝ) < k := (by positivity : (0 : ℝ) < 1 / ε).trans hk
    exact_mod_cast this
  have hb : 2 ≤ 2 ^ k := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk1
  obtain ⟨c, hc⟩ := ppConv_exists_done (2 ^ k) hb
  refine ⟨c, ?_⟩
  unfold PpConv.Fine
  rw [hc]
  have hkε : 1 ≤ (k : ℝ) * ε := by
    have := (div_lt_iff₀ hε).1 hk
    linarith
  have hpos : (0 : ℝ) < ((2 ^ k : ℕ) : ℝ) := by positivity
  rw [Real.rpow_add hpos, Real.rpow_one]
  have h2 : (2 : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) ^ ε := by
    push_cast
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    calc (2 : ℝ) = 2 ^ (1 : ℝ) := (Real.rpow_one 2).symm
      _ ≤ 2 ^ ((k : ℝ) * ε) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hkε
  have hsub : ((2 * 2 ^ k - 1 : ℕ) : ℝ) ≤ 2 * ((2 ^ k : ℕ) : ℝ) := by
    have : 2 * 2 ^ k - 1 ≤ 2 * 2 ^ k := Nat.sub_le _ _
    exact_mod_cast this
  calc ((2 * 2 ^ k - 1 : ℕ) : ℝ) ≤ 2 * ((2 ^ k : ℕ) : ℝ) := hsub
    _ = ((2 ^ k : ℕ) : ℝ) * 2 := by ring
    _ ≤ ((2 ^ k : ℕ) : ℝ) * ((2 ^ k : ℕ) : ℝ) ^ ε := mul_le_mul_of_nonneg_left h2 hpos.le

theorem ppPlan_exists_done : stub_pi% @ppPlan_exists.stmt := by
  intro S hS ε hε
  obtain ⟨acts, h1, h2⟩ := ppActions_exist ((1, 1, 1) :: S)
    (by
      intro s hs
      rcases List.mem_cons.1 hs with rfl | hs
      · norm_num
      · exact hS s hs) ε hε
  obtain ⟨c, hc⟩ := ppConv_fine_exists ε hε
  have hne : acts ≠ [] := by
    obtain ⟨a, ha, _⟩ := h1 (1, 1, 1) List.mem_cons_self
    exact List.ne_nil_of_mem ha
  exact ⟨⟨acts, c, hne, h2⟩, fun s hs => h1 s (List.mem_cons_of_mem _ hs), hc⟩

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
# PP-M1: stage arithmetic of the level-by-level Kronecker algorithm (`ppStage_spec`)
-/

namespace APSPResearch
namespace Modular

theorem ppRs_append (B D : List PpMat) : ppRs (B ++ D) = ppRs B * ppRs D := by
  simp [ppRs, List.map_append, List.prod_append]

theorem ppXs_append (B D : List PpMat) : ppXs (B ++ D) = ppXs B * ppXs D := by
  simp [ppXs, List.map_append, List.prod_append]

@[simp] theorem ppRs_nil : ppRs [] = 1 := rfl
@[simp] theorem ppXs_nil : ppXs [] = 1 := rfl
@[simp] theorem ppRs_cons (A : PpMat) (As : List PpMat) : ppRs (A :: As) = A.R * ppRs As := rfl
@[simp] theorem ppXs_cons (A : PpMat) (As : List PpMat) : ppXs (A :: As) = A.X * ppXs As := rfl

theorem PpMat.get_eq_zero_of {A : PpMat} {r x : ℕ} (h : ¬ (r < A.R ∧ x < A.X)) : A.get r x = 0 := by
  unfold PpMat.get; rw [if_neg h]

theorem ppRs_pos (D : List PpMat) (hpos : ∀ A ∈ D, 1 ≤ A.R ∧ 1 ≤ A.X) : 0 < ppRs D :=
  List.prod_pos fun a ha => by
    obtain ⟨A, hA, rfl⟩ := List.mem_map.1 ha
    exact (hpos A hA).1

theorem ppXs_pos (D : List PpMat) (hpos : ∀ A ∈ D, 1 ≤ A.R ∧ 1 ≤ A.X) : 0 < ppXs D :=
  List.prod_pos fun a ha => by
    obtain ⟨A, hA, rfl⟩ := List.mem_map.1 ha
    exact (hpos A hA).2

/-- The Kronecker product vanishes outside its index ranges. -/
theorem ppKron_support (D : List PpMat) (hpos : ∀ A ∈ D, 1 ≤ A.R ∧ 1 ≤ A.X) (r x : ℕ)
    (h : ¬ (r < ppRs D ∧ x < ppXs D)) : ppKron D r x = 0 := by
  induction D generalizing r x with
  | nil =>
    simp only [ppRs_nil, ppXs_nil, Nat.lt_one_iff] at h
    simp [ppKron, h]
  | cons A D ih =>
    have hpos' : ∀ B ∈ D, 1 ≤ B.R ∧ 1 ≤ B.X := fun B hB => hpos B (List.mem_cons_of_mem _ hB)
    have hR := ppRs_pos D hpos'
    have hX := ppXs_pos D hpos'
    simp only [ppKron]
    by_cases h1 : r / ppRs D < A.R ∧ x / ppXs D < A.X
    · rw [ih hpos', mul_zero]
      intro ⟨h2, h3⟩
      apply h
      simp only [ppRs_cons, ppXs_cons]
      have := Nat.div_add_mod r (ppRs D)
      have := Nat.div_add_mod x (ppXs D)
      constructor <;> nlinarith [h1.1, h1.2]
    · rw [PpMat.get_eq_zero_of h1, zero_mul]

/-- **Kronecker products of concatenated level lists.** -/
theorem ppKron_append (B D : List PpMat) (hpos : ∀ A ∈ D, 1 ≤ A.R ∧ 1 ≤ A.X) (r x : ℕ) :
    ppKron (B ++ D) r x =
      ppKron B (r / ppRs D) (x / ppXs D) * ppKron D (r % ppRs D) (x % ppXs D) := by
  induction B generalizing r x with
  | nil =>
    simp only [List.nil_append, ppKron]
    by_cases h : r < ppRs D ∧ x < ppXs D
    · rw [Nat.div_eq_of_lt h.1, Nat.div_eq_of_lt h.2, Nat.mod_eq_of_lt h.1,
        Nat.mod_eq_of_lt h.2]
      simp
    · rw [ppKron_support D hpos r x h]
      by_cases h' : r / ppRs D = 0 ∧ x / ppXs D = 0
      · exfalso; apply h
        exact ⟨(Nat.div_eq_zero_iff_lt (ppRs_pos D hpos)).1 h'.1,
          (Nat.div_eq_zero_iff_lt (ppXs_pos D hpos)).1 h'.2⟩
      · simp only [ppKron, if_neg h', zero_mul]
  | cons A B ih =>
    rw [List.cons_append]
    simp only [ppKron]
    rw [ih, ppRs_append, ppXs_append]
    have h1 : r / ppRs D / ppRs B = r / (ppRs B * ppRs D) := by
      rw [Nat.div_div_eq_div_mul, mul_comm]
    have h2 : x / ppXs D / ppXs B = x / (ppXs B * ppXs D) := by
      rw [Nat.div_div_eq_div_mul, mul_comm]
    rw [h1, h2, Nat.mod_mul_left_div_self, Nat.mod_mul_left_div_self, Nat.mod_mul_left_mod,
      Nat.mod_mul_left_mod]
    ring

theorem ppSum_range_mul (a b : ℕ) (f : ℕ → ℤ) :
    ∑ z ∈ Finset.range (a * b), f z = ∑ y ∈ Finset.range a, ∑ x ∈ Finset.range b, f (y * b + x) := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]

theorem ppStage_spec_done : stub_pi% @ppStage_spec.stmt := by
  intro As hpos v
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    simp only [ppStage, List.take_zero, List.drop_zero, ppXs_nil, Finset.sum_range_one, ppKron,
      Nat.div_eq_of_lt hi, Nat.mod_eq_of_lt hi]
    simp
  · intro j hj i hi
    set A := As[j]
    set B := As.take j
    set C := As.drop (j + 1)
    have htake : As.take (j + 1) = B ++ [A] := List.take_succ_eq_append_getElem hj
    have hdrop : As.drop j = A :: C := List.drop_eq_getElem_cons hj
    have hAp : 1 ≤ A.R ∧ 1 ≤ A.X := hpos A (List.getElem_mem hj)
    set Q := ppXs C
    have hQ : 0 < Q := ppXs_pos C fun D hD => hpos D (List.mem_of_mem_drop hD)
    unfold ppModeOut ppStage
    rw [htake, hdrop, ppXs_append, ppXs_cons]
    simp only [ppXs_cons, ppXs_nil, mul_one]
    rw [ppSum_range_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y hy => ?_
    have hxA : x < A.X := Finset.mem_range.1 hx
    rw [ppKron_append B [A] (by simpa using hAp)]
    simp only [ppRs_cons, ppRs_nil, mul_one, ppXs_cons, ppXs_nil]
    have hq : i % Q < Q := Nat.mod_lt _ hQ
    -- position arithmetic in stage `j`
    have hlt : x * Q + i % Q < A.X * Q := by nlinarith
    have hre : (i / Q / A.R * A.X + x) * Q + i % Q = (x * Q + i % Q) + i / Q / A.R * (A.X * Q) := by
      ring
    have e1 : ((i / Q / A.R * A.X + x) * Q + i % Q) / (A.X * Q) = i / Q / A.R := by
      rw [hre, Nat.add_mul_div_right _ _ (Nat.mul_pos (by omega) hQ), Nat.div_eq_of_lt hlt, zero_add]
    have e2 : ((i / Q / A.R * A.X + x) * Q + i % Q) % (A.X * Q) = x * Q + i % Q := by
      rw [hre, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]
    rw [e1, e2]
    have e3 : (y * A.X + x) / A.X = y := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hxA, zero_add]
    have e4 : (y * A.X + x) % A.X = x := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hxA]
    rw [e3, e4]
    have hQd : ppXs (List.drop (j + 1) As) = Q := rfl
    have hQc : ppXs C = Q := rfl
    have hB : List.take j As = B := rfl
    simp only [hQd, hQc, hB]
    have hk : ∀ r x, ppKron [A] r x = A.get r x := by intro r x; simp [ppKron, Nat.mod_one]
    rw [hk]
    have e5 : y * (A.X * Q) + (x * Q + i % Q) = (y * A.X + x) * Q + i % Q := by ring
    rw [e5]; ring
  · intro i _
    simp [ppStage, ppApply, Nat.mod_one]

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
# PP-N4: the digit table (`ppDigit_meets`)

Level `l` fills the cells `b^l ≤ t < b^(l+1)` by `T[dg·b^l + i] = T[i] + dg·coef·mult^l`.
-/

namespace APSPResearch
namespace Modular

open Light ThreeSumApsp

theorem ppSpread_step {b m c l dg i : ℕ} (hb : 1 ≤ b) (hdg : dg < b) (hi : i < b ^ l) :
    (ppSpread b m c (l + 1) (dg * b ^ l + i) : ℤ) = ppSpread b m c l i + dg * c * m ^ l := by
  unfold ppSpread
  rw [Finset.sum_range_succ]
  have hpos : 0 < b ^ l := Nat.pos_of_ne_zero (pow_ne_zero _ (by omega))
  have htop : (dg * b ^ l + i) / b ^ l % b = dg := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hi, zero_add,
      Nat.mod_eq_of_lt hdg]
  rw [htop]
  have hlow : ∀ l' ∈ Finset.range l, (dg * b ^ l + i) / b ^ l' % b = i / b ^ l' % b := by
    intro l' hl'
    have hl' := Finset.mem_range.1 hl'
    have hpos' : 0 < b ^ l' := Nat.pos_of_ne_zero (pow_ne_zero _ (by omega))
    have e : dg * b ^ l + i = i + (dg * b ^ (l - l' - 1) * b) * b ^ l' := by
      rw [show l = l' + (l - l' - 1) + 1 by omega]
      rw [show l' + (l - l' - 1) + 1 - l' - 1 = l - l' - 1 by omega]
      ring_nf
    rw [e, Nat.add_mul_div_right _ _ hpos', Nat.add_mul_mod_self_right]
  rw [Finset.sum_congr rfl fun l' hl' => by rw [hlow l' hl']]
  push_cast
  ring

theorem ppSpread_low {b m c l i : ℕ} (hb : 1 ≤ b) (hi : i < b ^ l) :
    ppSpread b m c (l + 1) i = ppSpread b m c l i := by
  have := ppSpread_step (m := m) (c := c) (dg := 0) hb (by omega) hi
  simp only [zero_mul, zero_add, CharP.cast_eq_zero, add_zero] at this
  exact_mod_cast this

theorem ppSpread_le {b m c l i : ℕ} (hb : 1 ≤ b) :
    ppSpread b m c l i ≤ l * (b * c * (m + 1) ^ l) := by
  unfold ppSpread
  have : ∀ l' ∈ Finset.range l, i / b ^ l' % b * c * m ^ l' ≤ b * c * (m + 1) ^ l := by
    intro l' hl'
    have h1 : i / b ^ l' % b ≤ b := (Nat.mod_lt _ (by omega)).le
    have h2 : m ^ l' ≤ (m + 1) ^ l :=
      (Nat.pow_le_pow_left (by omega) _).trans
        (Nat.pow_le_pow_right (by omega) (Finset.mem_range.1 hl').le)
    exact Nat.mul_le_mul (Nat.mul_le_mul_right _ h1) h2
  calc _ ≤ ∑ _l' ∈ Finset.range l, b * c * (m + 1) ^ l := Finset.sum_le_sum this
    _ = _ := by simp

theorem wrote_congr {μ : ℕ → ℤ} {dst j : ℕ} {f g : ℕ → ℤ} (h : ∀ i < j, f i = g i) :
    wrote μ dst f j = wrote μ dst g j := by
  funext a
  unfold wrote
  split_ifs with ha
  · exact h _ (by omega)
  · rfl


/-- The memory read and the cell write of one inner round. -/
theorem ppDigit_inner {lim : Limits} {P : Program} {d : ℕ} {μ : ℕ → ℤ}
    {base mult coef n T l dg i W : ℕ} (hb : 2 ≤ base) (hl : l < n) (hdg : dg + 1 < base)
    (hi : i < base ^ l) (hW : ((W : ℕ) : ℤ) ≤ lim.word) (hsw : (lim.space : ℤ) ≤ lim.word)
    (hsp : T + base ^ n ≤ lim.space)
    (hWs : ∀ i', ppSpread base mult coef (l + 1) i' ≤ W) (hWc : base * (coef * mult ^ l) ≤ W)
    (a7 : ℤ) :
    Ends lim P d (.store (v 4 +' (v 8 +' k 1) *' v 5 +' v 9) (M (v 4 +' v 9) +' (v 8 +' k 1) *' v 6))
      ⟨frame [(base : ℤ), mult, coef, n, T, ((base ^ l : ℕ) : ℤ), ((coef * mult ^ l : ℕ) : ℤ), a7,
        dg, i],
        wrote μ T (fun t => (ppSpread base mult coef (l + 1) t : ℤ)) ((dg + 1) * base ^ l + i)⟩ 20
      (fun σ' => σ'.mem =
        wrote μ T (fun t => (ppSpread base mult coef (l + 1) t : ℤ)) ((dg + 1) * base ^ l + (i + 1))) := by
  set Bl := base ^ l with hBl
  set Cl := coef * mult ^ l with hCl
  set S : ℕ → ℤ := fun t => (ppSpread base mult coef (l + 1) t : ℤ)
  have hBl1 : (dg + 1) * Bl + i < base ^ n :=
    calc (dg + 1) * Bl + i < (dg + 1) * Bl + Bl := by omega
      _ = (dg + 2) * Bl := by ring
      _ ≤ base * Bl := Nat.mul_le_mul_right _ (by omega)
      _ = base ^ (l + 1) := by rw [hBl, pow_succ, mul_comm]
      _ ≤ base ^ n := Nat.pow_le_pow_right (by omega) hl
  have hread : wrote μ T S ((dg + 1) * Bl + i) (T + i) = ppSpread base mult coef l i := by
    rw [wrote_done (by nlinarith)]
    simp only [S]
    exact_mod_cast ppSpread_low (by omega) hi
  have hval : S ((dg + 1) * Bl + i) = ppSpread base mult coef l i + ((dg + 1 : ℕ) : ℤ) * Cl := by
    simp only [S, hCl]
    rw [ppSpread_step (by omega) hdg hi]
    push_cast; ring
  have a1 : ((T : ℤ) + ((dg : ℤ) + 1) * (Bl : ℤ) + (i : ℤ)).toNat = T + ((dg + 1) * Bl + i) := by
    rw [show ((T : ℤ) + ((dg : ℤ) + 1) * Bl + i) = ((T + ((dg + 1) * Bl + i) : ℕ) : ℤ) by
      push_cast; ring]
    exact Int.toNat_natCast _
  have a2 : ((T : ℤ) + (i : ℤ)).toNat = T + i := by
    rw [← Nat.cast_add]; exact Int.toNat_natCast _
  refine Ends.storeLast ?_ ?_ (by light_time)
  · simp only [Expr.val, frame, Op.eval, List.getD_cons_succ, List.getD_cons_zero, Nat.cast_one, a1, a2, hread]
    have : ((ppSpread base mult coef l i : ℕ) : ℤ) + ((dg : ℤ) + 1) * (Cl : ℤ) =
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
    have z5 : ((ppSpread base mult coef l i : ℕ) : ℤ) + ((dg : ℤ) + 1) * Cl ≤ W := by
      have := hWs ((dg + 1) * Bl + i)
      have h := hval
      simp only [S] at h
      push_cast at h ⊢
      have : ((ppSpread base mult coef (l + 1) ((dg + 1) * Bl + i) : ℕ) : ℤ) ≤ W := by
        exact_mod_cast this
      push_cast at this
      linarith
    have z6 : (0 : ℤ) ≤ ((dg : ℤ) + 1) * Cl := by positivity
    have z7 : (T : ℤ) + i < lim.space := by
      have : T + i < lim.space := by omega
      exact_mod_cast this
    have z8 : ((ppSpread base mult coef l i : ℕ) : ℤ) ≤ W := by
      have := hWs i
      rw [ppSpread_low (by omega) hi] at this
      exact_mod_cast this
    have kS : ∀ z : ℤ, 0 ≤ z → z < lim.space → |z| ≤ lim.word := fun z h0 h1 =>
      abs_le.2 ⟨by omega, by omega⟩
    have hbn : base ≤ base ^ n := by
      calc base = base ^ 1 := (pow_one _).symm
        _ ≤ base ^ n := Nat.pow_le_pow_right (by omega) (by omega)
    have z9 : (dg : ℤ) + 1 < lim.space := by
      have : dg + 1 < lim.space := by omega
      exact_mod_cast this
    have w1 : (1 : ℤ) ≤ lim.word := by omega
    have w2 := kS _ (by positivity) z9
    exact ⟨⟨⟨⟨⟨w1, w2⟩, kS _ z3 (by omega)⟩, kS _ (by positivity) (by omega)⟩,
      kS _ (by positivity) z1⟩, ⟨⟨kS _ (by positivity) z7, by positivity, z7⟩,
      ⟨⟨w1, w2⟩, key _ z6 z4⟩, key _ (by positivity) z5⟩, by positivity, z1⟩



theorem ppDigit_meets_done : stub_pi% @ppDigit_meets.stmt := by
  intro lim P d pe hp μ base mult coef n T hb hword hsw hsp
  set W := (n + 1) * (base + 1) * (coef + 1) * (mult + 1) ^ (n + 1) * base ^ (n + 1) with hWdef
  set S : ℕ → ℕ → ℤ := fun l t => (ppSpread base mult coef l t : ℤ)
  have hW' : (n + 1) * (base * coef * (mult + 1) ^ n) ≤ W := by
    have h1 : base * coef * (mult + 1) ^ n ≤ (base + 1) * (coef + 1) * (mult + 1) ^ (n + 1) *
        base ^ (n + 1) := by
      have := Nat.one_le_pow (n + 1) base (by omega)
      have := Nat.pow_le_pow_right (show 1 ≤ mult + 1 by omega) (Nat.le_succ n)
      calc base * coef * (mult + 1) ^ n ≤ (base + 1) * (coef + 1) * (mult + 1) ^ (n + 1) :=
            Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) this
        _ = (base + 1) * (coef + 1) * (mult + 1) ^ (n + 1) * 1 := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
    calc (n + 1) * (base * coef * (mult + 1) ^ n) ≤ (n + 1) * ((base + 1) * (coef + 1) *
          (mult + 1) ^ (n + 1) * base ^ (n + 1)) := Nat.mul_le_mul_left _ h1
      _ = W := by rw [hWdef]; ring
  have hWs : ∀ l ≤ n, ∀ t, ppSpread base mult coef l t ≤ W := by
    intro l hl t
    refine le_trans (ppSpread_le (by omega)) (le_trans ?_ hW')
    exact Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right (by omega) hl))
  have hWc : ∀ l ≤ n, base * (coef * mult ^ l) ≤ W := by
    intro l hl
    refine le_trans ?_ hW'
    rw [← mul_assoc]
    calc base * coef * mult ^ l ≤ base * coef * (mult + 1) ^ n :=
          Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left (by omega) _).trans
            (Nat.pow_le_pow_right (by omega) hl))
      _ ≤ _ := Nat.le_mul_of_pos_left _ (by omega)
  have hWw : ((W : ℕ) : ℤ) ≤ lim.word := hword
  have hBn1 : 1 ≤ base ^ n := Nat.one_le_pow _ _ (by omega)
  have hnB : n < base ^ n := Nat.lt_pow_self (a := base) (n := n) (by omega)
  have hT1 : T < lim.space := by omega
  have hbB : base ≤ base ^ n ∨ n = 0 := by
    rcases Nat.eq_zero_or_pos n with h | h
    · exact Or.inr h
    · exact Or.inl (by
        calc base = base ^ 1 := (pow_one _).symm
          _ ≤ base ^ n := Nat.pow_le_pow_right (by omega) h)
  have hBl : ∀ l ≤ n, base ^ l ≤ base ^ n := fun l hl => Nat.pow_le_pow_right (by omega) hl
  have hnw : (n : ℤ) ≤ lim.word := by
    have : n < lim.space := by omega
    have : (n : ℤ) < lim.space := by exact_mod_cast this
    omega
  have hcw : (coef : ℤ) ≤ lim.word := by
    have := hWc 0 (by omega)
    have : coef ≤ W := le_trans (by simp; exact Nat.le_mul_of_pos_left _ (by omega)) this
    have : (coef : ℤ) ≤ W := by exact_mod_cast this
    omega
  have hw1 : (1 : ℤ) ≤ lim.word := by
    have : (1 : ℤ) ≤ lim.space := by exact_mod_cast (show 1 ≤ lim.space by omega)
    omega
  obtain ⟨b', rfl⟩ : ∃ b', base = b' + 2 := ⟨base - 2, by omega⟩
  set B := 28 * (b' + 2) ^ n * (b' + 2) + 16 * (b' + 2) + 16 with hB
  apply Meets.of_body hp
  unfold ppDigitBody
  have hPT : 40 ≤ ppDigitTime (b' + 2) n := by unfold ppDigitTime; omega
  refine Ends.storeThen ?_ (by light_side) (by simp only [Stmt.blockCost, Expr.cost]; omega)
  refine Ends.setToThen 1 ?_ (by light_side) (by simp only [Expr.cost]; omega)
  refine Ends.setToThen coef ?_ (by light_side) (by simp only [Expr.cost]; omega)
  simp only [setLocal]
  refine Ends.for (fun l σ => ∃ a8 a9 : ℤ, σ = ⟨frame [((b' + 2 : ℕ) : ℤ), (mult : ℤ), (coef : ℤ),
      (n : ℤ), (T : ℤ), (((b' + 2) ^ l : ℕ) : ℤ), ((coef * mult ^ l : ℕ) : ℤ), (l : ℤ), a8, a9],
      wrote μ T (S l) ((b' + 2) ^ l)⟩) n B ?start ?round ?done ?bound hnw ?hT
  case start =>
    refine ⟨0, 0, ?_⟩
    simp only [State.mk.injEq]
    constructor
    · funext y
      rcases y with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | y <;> simp [frame, Function.update]
    · simp only [Expr.val, frame, List.getD_cons_succ, List.getD_cons_zero, Int.toNat_natCast,
        pow_zero]
      rw [show (1 : ℕ) = 0 + 1 from rfl, ← wrote_succ, wrote_zero, add_zero]
      simp [S, ppSpread]
  case round =>
    rintro l σ hl - ⟨a8, a9, rfl⟩
    set Bl := (b' + 2) ^ l with hBl'
    have hBlB : Bl ≤ (b' + 2) ^ n := hBl l hl.le
    have hBlw : ((Bl : ℕ) : ℤ) ≤ lim.word := by
      have : (Bl : ℤ) ≤ lim.space := by exact_mod_cast (show Bl ≤ lim.space by omega)
      omega
    have hbw : ((b' + 1 : ℕ) : ℤ) ≤ lim.word := by
      have : b' + 2 ≤ (b' + 2) ^ n := by rcases hbB with h | h <;> omega
      have : ((b' + 1 : ℕ) : ℤ) < lim.space := by exact_mod_cast (show b' + 1 < lim.space by omega)
      omega
    have hMid : (b' + 1) * (28 * Bl + 16) + 8 + 8 ≤ B := by
      have := Nat.mul_le_mul (show b' + 1 ≤ b' + 2 by omega)
        (show 28 * Bl + 16 ≤ 28 * (b' + 2) ^ n + 16 by omega)
      have e : (b' + 2) * (28 * (b' + 2) ^ n + 16) = 28 * (b' + 2) ^ n * (b' + 2) + 16 * (b' + 2) := by
        ring
      omega
    refine Ends.next ((b' + 1) * (28 * Bl + 16) + 8)
      (Ends.forScratch [9] (fun dg M => M = wrote μ T (S (l + 1)) ((dg + 1) * Bl)) (b' + 1)
        (28 * Bl + 6) ?ms ?mr ?md ?mb (by simp) (by simp) hbw ?mt) (by omega)
    case ms =>
      rw [zero_add, one_mul]
      exact wrote_congr fun i hi => by
        simp only [S]; exact_mod_cast (ppSpread_low (by omega) hi).symm
    case mb =>
      intro j l9 M _ _
      simp only [refreshLocals, setLocal]
      refine ⟨by simp [abs_le] <;> omega, by simp; ring⟩
    case mt =>
      simp only [Expr.cost]
      nlinarith
    case mr =>
      intro dg l9 M hdg hM
      simp only [refreshLocals, setLocal]
      refine Ends.forScratch [] (fun i M' => M' = wrote μ T (S (l + 1)) ((dg + 1) * Bl + i)) Bl 20
        (by rw [hM, add_zero]) ?ir ?id ?ib (by simp) (by simp) hBlw (by simp only [Expr.cost]; omega)
      case ir =>
        intro i l10 M2 hi hM2
        simp only [refreshLocals, setLocal]
        rw [hM2]
        exact ppDigit_inner (by omega) hl (by omega) hi hWw hsw hsp (hWs (l + 1) hl)
          (hWc l hl.le) _
      case id =>
        intro l10 M2 hM2
        rw [hM2]; ring_nf
      case ib =>
        intro j l10 M2 _ _
        simp only [refreshLocals, setLocal]
        exact ⟨by simp, by simp⟩
    case md =>
      intro l9 M hM
      simp only [refreshLocals, setLocal]
      have hBl1 : (b' + 2) ^ (l + 1) ≤ (b' + 2) ^ n := hBl (l + 1) hl
      have hc1 : coef * mult ^ (l + 1) ≤ W :=
        le_trans (Nat.le_mul_of_pos_left _ (by omega)) (hWc (l + 1) hl)
      refine Ends.setToThen (((b' + 2) ^ (l + 1) : ℕ) : ℤ) ?_ ?_ (by simp only [Expr.cost]; omega)
      · refine Ends.setTo ((coef * mult ^ (l + 1) : ℕ) : ℤ) ?_ ?_ (by simp only [Expr.cost]; omega)
        · simp only [setLocal]
          refine ⟨by simp [frame], ↑(b' + 1), l9 9, ?_⟩
          simp only [State.mk.injEq]
          constructor
          · funext y
            rcases y with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | y <;>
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
      · have : (((b' + 2) ^ (l + 1) : ℕ) : ℤ) ≤ lim.word := by
          have : (((b' + 2) ^ (l + 1) : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast (by omega)
          omega
        simp only [Expr.Gives, Expr.Safe, Expr.val, frame, Op.eval, List.getD_cons_succ,
          List.getD_cons_zero, true_and]
        have e : ((Bl : ℕ) : ℤ) * ((b' + 2 : ℕ) : ℤ) = (((b' + 2) ^ (l + 1) : ℕ) : ℤ) := by
          rw [hBl']; push_cast; ring
        rw [e]
        exact ⟨abs_le.2 ⟨by omega, this⟩, rfl⟩
  case done =>
    rintro σ - ⟨a8, a9, rfl⟩
    show (∀ i < (b' + 2) ^ n, wrote μ T (S n) ((b' + 2) ^ n) (T + i) = _) ∧
      SameOutside μ (wrote μ T (S n) ((b' + 2) ^ n)) T ((b' + 2) ^ n)
    refine ⟨fun i hi => ?_, sameOutside_wrote le_rfl⟩
    rw [wrote_done hi]
  case bound =>
    rintro j σ - - ⟨a8, a9, rfl⟩
    exact ⟨by simp, by simp⟩
  case hT =>
    unfold ppDigitTime
    simp only [Expr.cost]
    set X := (b' + 2) ^ n with hX
    have hmain : n * (B + 8) ≤ n * (40 * (b' + 3) * X) := by
      rcases hbB with h | h
      · apply Nat.mul_le_mul_left
        rw [hB]
        nlinarith
      · rw [h]; simp
    have e : 40 * (n + 1) * (b' + 2 + 1) * X = n * (40 * (b' + 3) * X) + 40 * (b' + 3) * X := by
      ring
    have e2 : n * (1 + B + 7) = n * (B + 8) := by ring
    omega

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
# PP-N5: the padded scatter (`ppScatter_meets`)

Statement note: the proof needs `1 ≤ bm` (for `bm = 0`, `d₁ = d₂ = 1`, `L ≥ 1` and huge table
values `fI 0`, `fK 0` the sum `M[TI] + M[TK]` is unsafe).  It is proved here with this extra
hypothesis as `ppScatter_meets'`.
-/

namespace APSPResearch
namespace Modular

open Light ThreeSumApsp

/-- The term of the triple `(i,k,e)`. -/
def ppScT (d₂ L : ℕ) (fI fK : ℕ → ℕ) (bm : ℕ) (src : ℕ → ℤ) (i k e y : ℕ) : ℤ :=
  if y = (fI i + fK k) * bm + e then src ((i * d₂ + k) * L + e) else 0

/-- Partial sum: all triples before `(i,k,e)` in lexicographic order. -/
def ppScG (d₂ L : ℕ) (fI fK : ℕ → ℕ) (bm : ℕ) (src : ℕ → ℤ) (i k e : ℕ) (y : ℕ) : ℤ :=
  (∑ i' ∈ Finset.range i, ∑ k' ∈ Finset.range d₂, ∑ e' ∈ Finset.range L,
      ppScT d₂ L fI fK bm src i' k' e' y) +
    (∑ k' ∈ Finset.range k, ∑ e' ∈ Finset.range L, ppScT d₂ L fI fK bm src i k' e' y) +
    ∑ e' ∈ Finset.range e, ppScT d₂ L fI fK bm src i k e' y

theorem pqLtMul {a A b B : ℕ} (ha : a < A) (hb : b < B) : a * B + b < A * B :=
  calc a * B + b < a * B + B := by omega
    _ = (a + 1) * B := by ring
    _ ≤ A * B := Nat.mul_le_mul_right _ ha

section
variable {d₁ d₂ L : ℕ} {fI fK : ℕ → ℕ} {bm : ℕ} {src : ℕ → ℤ}

theorem ppScG_zero : ppScG d₂ L fI fK bm src 0 0 0 = fun _ => 0 := by
  funext y; simp [ppScG]

theorem ppScG_e_end (i k : ℕ) : ppScG d₂ L fI fK bm src i k L = ppScG d₂ L fI fK bm src i (k + 1) 0 := by
  funext y; simp [ppScG, Finset.sum_range_succ, add_assoc]

theorem ppScG_k_end (i : ℕ) : ppScG d₂ L fI fK bm src i d₂ 0 = ppScG d₂ L fI fK bm src (i + 1) 0 0 := by
  funext y; simp [ppScG, Finset.sum_range_succ]

theorem ppScG_full : ppScG d₂ L fI fK bm src d₁ 0 0 = ppScatter d₁ d₂ L fI fK bm src := by
  funext y; simp [ppScG, ppScatter, ppScT]

theorem ppScG_step (i k e : ℕ) :
    ppScG d₂ L fI fK bm src i k (e + 1) = fun y =>
      ppScG d₂ L fI fK bm src i k e y + ppScT d₂ L fI fK bm src i k e y := by
  funext y; simp [ppScG, Finset.sum_range_succ]; ring

/-- The cell about to be written is still zero. -/
theorem ppScG_pos {d₁ : ℕ}
    (hinj : ∀ i < d₁, ∀ k < d₂, ∀ e < L, ∀ i' < d₁, ∀ k' < d₂, ∀ e' < L,
      (fI i + fK k) * bm + e = (fI i' + fK k') * bm + e' → i = i' ∧ k = k' ∧ e = e')
    {i k e : ℕ} (hi : i < d₁) (hk : k < d₂) (he : e < L) :
    ppScG d₂ L fI fK bm src i k e ((fI i + fK k) * bm + e) = 0 := by
  unfold ppScG ppScT
  have h1 : ∀ i' ∈ Finset.range i, ∀ k' ∈ Finset.range d₂, ∀ e' ∈ Finset.range L,
      (if (fI i + fK k) * bm + e = (fI i' + fK k') * bm + e' then src ((i' * d₂ + k') * L + e') else 0)
        = 0 := by
    intro i' hi' k' hk' e' he'
    rw [if_neg]; intro h
    have := (hinj i hi k hk e he i' (by have := Finset.mem_range.1 hi'; omega)
      k' (Finset.mem_range.1 hk') e' (Finset.mem_range.1 he') h).1
    have := Finset.mem_range.1 hi'; omega
  have h2 : ∀ k' ∈ Finset.range k, ∀ e' ∈ Finset.range L,
      (if (fI i + fK k) * bm + e = (fI i + fK k') * bm + e' then src ((i * d₂ + k') * L + e') else 0)
        = 0 := by
    intro k' hk' e' he'
    rw [if_neg]; intro h
    have := (hinj i hi k hk e he i (hi) k' (by have := Finset.mem_range.1 hk'; omega)
      e' (Finset.mem_range.1 he') h).2.1
    have := Finset.mem_range.1 hk'; omega
  have h3 : ∀ e' ∈ Finset.range e,
      (if (fI i + fK k) * bm + e = (fI i + fK k) * bm + e' then src ((i * d₂ + k) * L + e') else 0)
        = 0 := by
    intro e' he'
    rw [if_neg]; have := Finset.mem_range.1 he'; omega
  rw [Finset.sum_eq_zero fun i' hi' => Finset.sum_eq_zero fun k' hk' =>
      Finset.sum_eq_zero fun e' he' => h1 i' hi' k' hk' e' he',
    Finset.sum_eq_zero fun k' hk' => Finset.sum_eq_zero fun e' he' => h2 k' hk' e' he',
    Finset.sum_eq_zero h3]
  simp


theorem ppScG_update {μ : ℕ → ℤ} {dst size i k e : ℕ} (hz : ppScG d₂ L fI fK bm src i k e ((fI i + fK k) * bm + e) = 0)
    (hlt : (fI i + fK k) * bm + e < size) :
    Function.update (wrote μ dst (ppScG d₂ L fI fK bm src i k e) size)
      (dst + ((fI i + fK k) * bm + e)) (src ((i * d₂ + k) * L + e)) =
      wrote μ dst (ppScG d₂ L fI fK bm src i k (e + 1)) size := by
  funext a
  rw [ppScG_step]
  by_cases h : a = dst + ((fI i + fK k) * bm + e)
  · subst h
    rw [Function.update_self]
    unfold wrote
    rw [if_pos (by omega), Nat.add_sub_cancel_left]
    simp only [hz, zero_add]
    simp [ppScT]
  · rw [Function.update_of_ne h]
    unfold wrote
    by_cases h' : dst ≤ a ∧ a < dst + size
    · rw [if_pos h', if_pos h']
      have : a - dst ≠ (fI i + fK k) * bm + e := by omega
      simp [ppScT, this]
    · rw [if_neg h', if_neg h']

/-- The inner round: one store. -/
theorem ppScatter_cell {lim : Limits} {P : Program} {d : ℕ} {μ : ℕ → ℤ} {src' TI TK dst size : ℕ}
    (hbm : 1 ≤ bm)
    (hI : ∀ i < d₁, μ (TI + i) = fI i) (hK : ∀ k < d₂, μ (TK + k) = fK k)
    (hfit : ∀ i < d₁, ∀ k < d₂, ∀ e < L, (fI i + fK k) * bm + e < size)
    (hinj : ∀ i < d₁, ∀ k < d₂, ∀ e < L, ∀ i' < d₁, ∀ k' < d₂, ∀ e' < L,
      (fI i + fK k) * bm + e = (fI i' + fK k') * bm + e' → i = i' ∧ k = k' ∧ e = e')
    (hsw : (lim.space : ℤ) ≤ lim.word)
    (hsrc : src' + d₁ * d₂ * L ≤ lim.space) (hTI : TI + d₁ ≤ lim.space) (hTK : TK + d₂ ≤ lim.space)
    (hdst : dst + size ≤ lim.space)
    (hap : Apart src' (d₁ * d₂ * L) dst size ∧ Apart TI d₁ dst size ∧ Apart TK d₂ dst size)
    {i k e : ℕ} (hi : i < d₁) (hk : k < d₂) (he : e < L) :
    Ends lim P d (.store (v 7 +' (M (v 4 +' v 9) +' M (v 5 +' v 10)) *' v 6 +' v 11)
      (M (v 3 +' (v 9 *' v 1 +' v 10) *' v 2 +' v 11)))
      ⟨frame [(d₁ : ℤ), d₂, L, src', TI, TK, bm, dst, size, i, k, e],
        wrote μ dst (ppScG d₂ L fI fK bm (fun t => μ (src' + t)) i k e) size⟩ 30
      (fun σ' => σ'.mem = wrote μ dst (ppScG d₂ L fI fK bm (fun t => μ (src' + t)) i k (e + 1)) size) := by
  set M' := wrote μ dst (ppScG d₂ L fI fK bm (fun t => μ (src' + t)) i k e) size
  have hlt := hfit i hi k hk e he
  have hz := ppScG_pos (src := fun t => μ (src' + t)) hinj hi hk he
  have hidx : (i * d₂ + k) * L + e < d₁ * d₂ * L := by
    have h1 : i * d₂ + k < d₁ * d₂ := pqLtMul hi hk
    calc (i * d₂ + k) * L + e < (i * d₂ + k) * L + L := by omega
      _ = (i * d₂ + k + 1) * L := by ring
      _ ≤ d₁ * d₂ * L := Nat.mul_le_mul_right _ (by omega)
  have rI : M' (TI + i) = fI i := by
    simp only [M']
    rw [wrote_rest (by have := hap.2.1; unfold Outside Apart at *; omega), hI i hi]
  have rK : M' (TK + k) = fK k := by
    simp only [M']
    rw [wrote_rest (by have := hap.2.2; unfold Outside Apart at *; omega), hK k hk]
  have rS : M' (src' + ((i * d₂ + k) * L + e)) = μ (src' + ((i * d₂ + k) * L + e)) := by
    simp only [M']
    rw [wrote_rest (by have := hap.1; unfold Outside Apart at *; omega)]
  have hfb : fI i + fK k ≤ (fI i + fK k) * bm := Nat.le_mul_of_pos_right _ hbm
  have hfb' : (fI i + fK k) * bm ≤ (fI i + fK k) * bm + e := Nat.le_add_right _ _
  have a1 : ((TI : ℤ) + (i : ℤ)).toNat = TI + i := by omega
  have a2 : ((TK : ℤ) + (k : ℤ)).toNat = TK + k := by omega
  have a3 : ((src' : ℤ) + ((i : ℤ) * (d₂ : ℤ) + (k : ℤ)) * (L : ℤ) + (e : ℤ)).toNat =
      src' + ((i * d₂ + k) * L + e) := by
    rw [show ((src' : ℤ) + ((i : ℤ) * d₂ + k) * L + e) = ((src' + ((i * d₂ + k) * L + e) : ℕ) : ℤ) by
      push_cast; ring]
    exact Int.toNat_natCast _
  have a4 : ((dst : ℤ) + (((fI i : ℕ) : ℤ) + ((fK k : ℕ) : ℤ)) * (bm : ℤ) + (e : ℤ)).toNat =
      dst + ((fI i + fK k) * bm + e) := by
    rw [show ((dst : ℤ) + (((fI i : ℕ) : ℤ) + ((fK k : ℕ) : ℤ)) * bm + e) =
      ((dst + ((fI i + fK k) * bm + e) : ℕ) : ℤ) by push_cast; ring]
    exact Int.toNat_natCast _
  refine Ends.storeLast ?_ ?_ (by light_time)
  · simp only [Expr.val, frame, Op.eval, List.getD_cons_succ, List.getD_cons_zero, a1, a2, a3, a4,
      rI, rK, rS]
    exact ppScG_update (src := fun t => μ (src' + t)) hz hlt
  · simp only [Expr.Safe, Expr.val, frame, Op.eval, List.getD_cons_succ, List.getD_cons_zero,
      Limits.Addr, a1, a2, a3, a4, rI, rK, rS, true_and]
    have c1 : ((fI i : ℤ) + fK k) * bm = (((fI i + fK k) * bm : ℕ) : ℤ) := by push_cast; ring
    have c2 : (i : ℤ) * d₂ = ((i * d₂ : ℕ) : ℤ) := by push_cast; ring
    have c3 : ((i : ℤ) * d₂ + k) * L = (((i * d₂ + k) * L : ℕ) : ℤ) := by push_cast; ring
    have c4 : (fI i : ℤ) + fK k = ((fI i + fK k : ℕ) : ℤ) := by push_cast; ring
    have c5 : (i : ℤ) * d₂ + k = ((i * d₂ + k : ℕ) : ℤ) := by push_cast; ring
    rw [c1, c2, c3, c4, c5] at *
    have n1 : i * d₂ ≤ i * d₂ + k := by omega
    have n2 : i * d₂ + k ≤ (i * d₂ + k) * L := Nat.le_mul_of_pos_right _ (by omega)
    have n3 : TI + i < lim.space := by omega
    have n4 : TK + k < lim.space := by omega
    simp only [abs_le]
    and_intros <;> omega


theorem ppSc_frame (l : List ℤ) (a b c d e f g h i p q r : ℤ)
    (z : ℤ) (hl : l = [a, b, c, d, e, f, g, h, i, z]) (l1 l2 l3 : ℕ → ℤ) :
    frame (setLocal (refreshLocals (setLocal (refreshLocals (setLocal (refreshLocals l l1
      [10, 11]) 9 p) l2 [11]) 10 q) l3 []) 11 r) = frame [a, b, c, d, e, f, g, h, i, p, q, r] := by
  subst hl
  funext y
  simp only [frame_setLocal, frame_refreshLocals, List.mem_cons, List.not_mem_nil, or_false]
  rcases y with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | y <;> simp [frame]

theorem ppSc_frame0 (a b c d e f g h i z : ℤ) (l0 : ℕ → ℤ) :
    frame (setLocal (refreshLocals [a, b, c, d, e, f, g, h, i] l0 []) 9 z) =
      frame [a, b, c, d, e, f, g, h, i, z] := by
  simp only [refreshLocals, setLocal]

theorem ppScatter_meets'_aux {lim : Limits} {P : Program} {d p : ℕ} (hp : P[p]? = some ppScatterBody)
    {μ : ℕ → ℤ} {d₁ d₂ L src' TI TK bm dst size : ℕ} (fI fK : ℕ → ℕ)
    (hbm : 1 ≤ bm) (hdim : d₁ ≤ lim.space ∧ d₂ ≤ lim.space ∧ L ≤ lim.space)
    (hI : ∀ i < d₁, μ (TI + i) = fI i) (hK : ∀ k < d₂, μ (TK + k) = fK k)
    (hfit : ∀ i < d₁, ∀ k < d₂, ∀ e < L, (fI i + fK k) * bm + e < size)
    (hinj : ∀ i < d₁, ∀ k < d₂, ∀ e < L, ∀ i' < d₁, ∀ k' < d₂, ∀ e' < L,
      (fI i + fK k) * bm + e = (fI i' + fK k') * bm + e' → i = i' ∧ k = k' ∧ e = e')
    (hsw : (lim.space : ℤ) ≤ lim.word)
    (hsrc : src' + d₁ * d₂ * L ≤ lim.space) (hTI : TI + d₁ ≤ lim.space) (hTK : TK + d₂ ≤ lim.space)
    (hdst : dst + size ≤ lim.space)
    (hap : Apart src' (d₁ * d₂ * L) dst size ∧ Apart TI d₁ dst size ∧ Apart TK d₂ dst size) :
    Meets lim P p d [(d₁ : ℤ), d₂, L, src', TI, TK, bm, dst, size] μ (ppScatterTime d₁ d₂ L size)
      fun _ μ' => (∀ y < size, μ' (dst + y) =
          ppScatter d₁ d₂ L fI fK bm (fun t => μ (src' + t)) y) ∧ SameOutside μ μ' dst size := by
  have hsz : (size : ℤ) ≤ lim.word := by
    have : (size : ℤ) ≤ lim.space := by exact_mod_cast (by omega : size ≤ lim.space)
    omega
  apply Meets.of_body hp
  unfold ppScatterBody
  refine Ends.next (size * 20 + 6) ?_ (by simp only [ppScatterTime]; omega)
  refine Ends.forScratch (i := 9) [] (fun j M => M = wrote μ dst (fun _ => 0) j) size 12
    (wrote_zero.symm) ?round ?done ?bound (by simp) (by simp) hsz ?hT
  case round =>
    intro j l0 M hj hM
    rw [ppSc_frame0]
    have a1 : ((dst : ℤ) + (j : ℤ)).toNat = dst + j := by omega
    subst hM
    refine Ends.storeLast ?_ ?_ (by light_time)
    · simp only [Expr.val, frame, Op.eval, List.getD_cons_succ, List.getD_cons_zero, a1]
      rw [← wrote_succ]; rfl
    · simp only [Expr.Safe, Expr.val, frame, Op.eval, List.getD_cons_succ, List.getD_cons_zero,
        Limits.Addr, a1, true_and]
      have : (j : ℤ) < size := by exact_mod_cast hj
      have : (dst : ℤ) + size ≤ lim.space := by exact_mod_cast hdst
      simp only [abs_le]
      and_intros <;> first | omega | (trace_state; fail "x")
  case bound =>
    intros
    simp [Expr.Gives, Expr.Safe, Expr.val, frame, setLocal, refreshLocals]
  case hT => simp only [Expr.cost]; omega
  case done =>
    intro l0 M hM
    rw [ppSc_frame0]
    subst hM
    refine Ends.forScratch (i := 9) [10, 11] (fun i' M' => M' = wrote μ dst (ppScG d₂ L fI fK bm
        (fun t => μ (src' + t)) i' 0 0) size) d₁ (d₂ * (L * 38 + 14) + 6)
      (by rw [ppScG_zero]) ?r1 ?d1 ?b1 (by simp) (by simp) ?w1 ?t1
    case r1 =>
      intro i' l1 M1 hi' hM1
      refine Ends.forScratch (i := 10) [11] (fun k' M' => M' = wrote μ dst (ppScG d₂ L fI fK bm
          (fun t => μ (src' + t)) i' k' 0) size) d₂ (L * 38 + 6) (by rw [hM1]) ?r2 ?d2 ?b2
        (by simp) (by simp) ?w2 ?t2
      case r2 =>
        intro k' l2 M2 hk' hM2
        refine Ends.forScratch (i := 11) [] (fun e' M' => M' = wrote μ dst (ppScG d₂ L fI fK bm
            (fun t => μ (src' + t)) i' k' e') size) L 30 (by rw [hM2]) ?r3 ?d3 ?b3
          (by simp) (by simp) ?w3 ?t3
        case r3 =>
          intro e' l3 M3 he' hM3
          rw [ppSc_frame _ _ _ _ _ _ _ _ _ _ _ _ _ _ rfl, hM3]
          exact ppScatter_cell hbm hI hK hfit hinj hsw hsrc hTI hTK hdst hap hi' hk' he'
        case d3 =>
          intro l3 M3 hM3
          rw [hM3, ppScG_e_end]
        case b3 =>
          intros
          simp [Expr.Gives, Expr.Safe, Expr.val, frame, setLocal, refreshLocals]
        case w3 => have := hdim.2.2; omega
        case t3 => simp only [Expr.cost]; omega
      case d2 =>
        intro l2 M2 hM2
        rw [hM2, ppScG_k_end]
      case b2 =>
        intros
        simp [Expr.Gives, Expr.Safe, Expr.val, frame, setLocal, refreshLocals]
      case w2 => have := hdim.2.1; omega
      case t2 => simp only [Expr.cost]; ring_nf; omega
    case d1 =>
      intro l1 M1 hM1
      subst hM1
      rw [ppScG_full]
      refine ⟨fun y hy => ?_, sameOutside_wrote le_rfl⟩
      show wrote μ dst (ppScatter d₁ d₂ L fI fK bm (fun t => μ (src' + t))) size (dst + y) = _
      rw [wrote_done hy]
    case b1 =>
      intros
      simp [Expr.Gives, Expr.Safe, Expr.val, frame, setLocal, refreshLocals]
    case w1 => have := hdim.1; omega
    case t1 =>
      simp only [ppScatterTime, Expr.cost]
      ring_nf; omega

end

theorem ppScatter_meets_done : stub_pi% @ppScatter_meets.stmt := by
  intro lim P d p hp μ d₁ d₂ L src TI TK bm dst size fI fK hbm hdim hI hK hfit hinj hsw hsrc hTI hTK
    hdst hap
  exact ppScatter_meets'_aux hp fI fK hbm hdim hI hK hfit hinj hsw hsrc hTI hTK hdst hap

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
# PP-N6: exact division (`ppDiv_meets`)
-/

namespace APSPResearch
namespace Modular

open Light ThreeSumApsp

/-- The table loop of `ppDivBody`. -/
def ppDivTableS : Stmt :=
  .while (v 5 ≤' v 3)
    (.store (v 2 +' v 4 +' v 4) (v 5) ;; .store (v 2 +' v 4 +' v 4 +' k 1) (v 7) ;;
     .set 5 (v 5 +' v 5) ;; .set 7 (v 7 +' v 7) ;; .set 4 (v 4 +' k 1))

/-- The subtraction loop of `ppDivBody`. -/
def ppDivReduceS : Stmt :=
  .while (k 0 <' v 4)
    (.set 4 (v 4 -' k 1) ;;
     .ite (M (v 2 +' v 4 +' v 4) ≤' v 3)
       (.set 3 (v 3 -' M (v 2 +' v 4 +' v 4)) ;; .set 6 (v 6 +' M (v 2 +' v 4 +' v 4 +' k 1)))
       .skip)

def ppDivTab (μ μ' : ℕ → ℤ) (D fr i : ℕ) : Prop :=
  (∀ j < i, μ' (fr + 2 * j) = ((D * 2 ^ j : ℕ) : ℤ) ∧ μ' (fr + 2 * j + 1) = ((2 ^ j : ℕ) : ℤ)) ∧
  SameOutside μ μ' fr (2 * i)

theorem ppDiv_mul_le_iff {a D i : ℕ} (hD : 1 ≤ D) : D * 2 ^ i ≤ a ↔ i < Nat.size (a / D) := by
  rw [Nat.lt_size, Nat.le_div_iff_mul_le (by omega), Nat.mul_comm]

theorem ppDiv_size_le {a D : ℕ} (hD : 1 ≤ D) : D * 2 ^ (Nat.size (a / D)) ≤ 2 * a + D := by
  rcases Nat.eq_zero_or_pos (Nat.size (a / D)) with h | h
  · rw [h]; omega
  · have := (ppDiv_mul_le_iff (a := a) hD).2 (show Nat.size (a / D) - 1 < Nat.size (a / D) by omega)
    obtain ⟨k, hk⟩ : ∃ k, Nat.size (a / D) = k + 1 := ⟨_, (Nat.succ_pred_eq_of_pos h).symm⟩
    rw [hk] at this ⊢
    simp only [Nat.add_sub_cancel] at this
    have e : D * 2 ^ (k + 1) = 2 * (D * 2 ^ k) := by ring
    omega


section
variable {lim : Limits} {P : Program} {d : ℕ} {μ : ℕ → ℤ} {x : ℤ} {D fr a : ℕ} {sg : ℤ}

theorem ppDiv_table (hD : 1 ≤ D) (hsw : (lim.space : ℤ) ≤ lim.word)
    (hword : 2 * (a : ℤ) + D + 2 ≤ lim.word) (hcells : fr + 2 * Nat.size (a / D) + 2 ≤ lim.space) :
    Ends lim P d ppDivTableS ⟨frame [x, D, fr, a, 0, D, 0, 1, sg], μ⟩ (34 * Nat.size (a / D) + 6)
      fun σ' => ∃ μ', σ' = ⟨frame [x, D, fr, a, Nat.size (a / D), ((D * 2 ^ Nat.size (a / D) : ℕ) : ℤ),
          0, ((2 ^ Nat.size (a / D) : ℕ) : ℤ), sg], μ'⟩ ∧ ppDivTab μ μ' D fr (Nat.size (a / D)) := by
  have hK := ppDiv_size_le (a := a) hD
  refine Ends.whileConst (fun i σ => ∃ μ',
    σ = ⟨frame [x, D, fr, a, i, ((D * 2 ^ i : ℕ) : ℤ), 0, ((2 ^ i : ℕ) : ℤ), sg], μ'⟩ ∧
      ppDivTab μ μ' D fr i) (Nat.size (a / D)) 28 ?start ?round ?done (by simp [Cond.cost]; omega)
  case start =>
    exact ⟨μ, by simp, fun j hj => absurd hj (by omega), fun _ _ => rfl⟩
  case done =>
    rintro _ ⟨μ', rfl, tab⟩
    have hgt : ¬ D * 2 ^ Nat.size (a / D) ≤ a := fun h =>
      absurd ((ppDiv_mul_le_iff hD).1 h) (lt_irrefl _)
    generalize D * 2 ^ Nat.size (a / D) = t at hgt hK
    refine ⟨by light_side, by simp; omega, μ', rfl, tab⟩
  case round =>
    rintro i _ hi ⟨μ', rfl, tab⟩
    have hle : D * 2 ^ i ≤ a := (ppDiv_mul_le_iff hD).2 hi
    have hnext : D * 2 ^ (i + 1) = D * 2 ^ i + D * 2 ^ i := by ring
    have hnext2 : 2 ^ (i + 1) = 2 ^ i + 2 ^ i := by ring
    have hi2 : 2 ^ i ≤ a := by
      have : 2 ^ i ≤ D * 2 ^ i := Nat.le_mul_of_pos_left _ (by omega)
      omega
    rw [hnext, hnext2]
    generalize ht : D * 2 ^ i = t at hle
    generalize hu : 2 ^ i = u at hi2
    refine ⟨by light_side, by simp; omega, ?_⟩
    obtain ⟨tab1, tab2⟩ := tab
    light_store (fr + 2 * i) t
    light_store (fr + 2 * i + 1) u
    light_set (t + t : ℕ)
    light_set (u + u : ℕ)
    light_set (i + 1 : ℕ)
    refine ⟨Function.update (Function.update μ' (fr + 2 * i) t) (fr + 2 * i + 1) u, ?_, ?_, ?_⟩
    · simp only [setLocal]
    · intro j hj
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h | rfl
      · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
        exact tab1 j h
      · rw [Function.update_of_ne (by omega), Function.update_self, Function.update_self, ht, hu]
        exact ⟨rfl, rfl⟩
    · intro b hb
      unfold Outside at hb
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
      exact tab2 b (by unfold Outside; omega)


theorem ppDiv_reduce (hD : 1 ≤ D) (hsw : (lim.space : ℤ) ≤ lim.word)
    (hword : 2 * (a : ℤ) + D + 2 ≤ lim.word) (hcells : fr + 2 * Nat.size (a / D) + 2 ≤ lim.space)
    {μ' : ℕ → ℤ} {t u : ℤ} (tab : ppDivTab μ μ' D fr (Nat.size (a / D))) :
    Ends lim P d ppDivReduceS ⟨frame [x, D, fr, a, Nat.size (a / D), t, 0, u, sg], μ'⟩
      (39 * Nat.size (a / D) + 4)
      fun σ' => σ' = ⟨frame [x, D, fr, (a % D : ℕ), 0, t, (a / D : ℕ), u, sg], μ'⟩ := by
  have hK := ppDiv_size_le (a := a) hD
  have hgt : a < D * 2 ^ Nat.size (a / D) := not_le.1 fun h =>
    absurd ((ppDiv_mul_le_iff hD).1 h) (lt_irrefl _)
  refine Ends.whileConst (fun i σ => ∃ r q : ℕ,
    σ = ⟨frame [x, D, fr, r, (Nat.size (a / D) - i : ℕ), t, q, u, sg], μ'⟩ ∧
      r < D * 2 ^ (Nat.size (a / D) - i) ∧ r + D * q = a) (Nat.size (a / D)) 35 ?start ?round ?done
    (by simp [Cond.cost]; omega)
  case start => exact ⟨a, 0, by simp, by simpa using hgt, by simp⟩
  case done =>
    rintro _ ⟨r, q, rfl, hr, hrq⟩
    rw [Nat.sub_self] at hr ⊢
    have hra : r = a % D := by
      have : (r + D * q) % D = r % D := by rw [Nat.add_mul_mod_self_left]
      rw [hrq] at this; rw [this, Nat.mod_eq_of_lt (by simpa using hr)]
    have hqa : q = a / D := by
      have : (r + D * q) / D = q := by
        rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by simpa using hr), zero_add]
      rw [hrq] at this; exact this.symm
    subst hra; subst hqa
    refine ⟨by simp [Cond.Safe]; omega, by simp, rfl⟩
  case round =>
    rintro i _ hi ⟨r, q, rfl, hr, hrq⟩
    obtain ⟨c, hc⟩ : ∃ c, Nat.size (a / D) - i = c + 1 := ⟨Nat.size (a / D) - i - 1, by omega⟩
    rw [show Nat.size (a / D) - (i + 1) = c by omega]
    rw [hc] at hr ⊢
    have hc1 : μ' (fr + 2 * c) = ((D * 2 ^ c : ℕ) : ℤ) := (tab.1 c (by omega)).1
    have hc2 : μ' (fr + 2 * c + 1) = ((2 ^ c : ℕ) : ℤ) := (tab.1 c (by omega)).2
    have hle : D * 2 ^ c ≤ a := (ppDiv_mul_le_iff hD).2 (by omega)
    have hqa : D * q ≤ a := by omega
    have hqa' : q ≤ a := le_trans (Nat.le_mul_of_pos_left _ (by omega)) hqa
    have hpa : 2 ^ c ≤ a := le_trans (Nat.le_mul_of_pos_left _ (by omega)) hle
    rw [show D * 2 ^ (c + 1) = D * 2 ^ c + D * 2 ^ c by ring] at hr
    generalize hm : D * 2 ^ c = m at hr hc1 hle
    generalize hp : 2 ^ c = pw at hc2 hpa
    have ha : (((fr : ℤ) + (c : ℤ) + (c : ℤ)).toNat) = fr + 2 * c := by omega
    have ha' : (((fr : ℤ) + (c : ℤ) + (c : ℤ) + 1).toNat) = fr + 2 * c + 1 := by omega
    refine ⟨by light_side, by light_side, ?_⟩
    light_set (c : ℕ)
    refine Ends.iteLast (fun h => ?_) (fun h => ?_)
    · have hmr : m ≤ r := by
        simp [hc1, ha] at h
        omega
      light_set (r - m : ℕ) using hc1, ha
      light_set (q + pw : ℕ) using hc2, ha'
      refine ⟨r - m, q + pw, by simp [setLocal], by omega, ?_⟩
      have : D * (q + pw) = D * q + m := by rw [← hm, ← hp]; ring
      omega
    · have hrm : r < m := by
        simp [hc1, ha] at h
        omega
      exact Ends.skip ⟨r, q, by simp, hrm, hrq⟩


theorem ppDiv_tail (hD : 1 ≤ D) (hsw : (lim.space : ℤ) ≤ lim.word)
    (hword : 2 * (a : ℤ) + D + 2 ≤ lim.word) (hcells : fr + 2 * Nat.size (a / D) + 2 ≤ lim.space)
    (hfin : sg = 1 → x = -(a : ℤ)) (hfin' : sg ≠ 1 → x = a) (hdvd : (D : ℤ) ∣ x) (hsg : sg = 0 ∨ sg = 1) :
    Ends lim P d (.set 4 (k 0) ;; .set 5 (v 1) ;; .set 7 (k 1) ;; ppDivTableS ;; .set 6 (k 0) ;;
      ppDivReduceS ;; .ite (v 8 =' k 1) (.set 0 (k 0 -' v 6)) (.set 0 (v 6)))
      ⟨frame [x, D, fr, a, 0, 0, 0, 0, sg], μ⟩ (80 * Nat.size (a / D) + 60)
      fun σ' => σ'.loc 0 = x / D ∧
        SameOutside μ σ'.mem fr (2 * Nat.size (a / D) + 2) := by
  have hK := ppDiv_size_le (a := a) hD
  light_set (0 : ℕ)
  light_set (D : ℕ)
  light_set (1 : ℕ)
  simp only [setLocal]
  refine Ends.next _ ((ppDiv_table hD hsw hword hcells).mono le_rfl ?_) (by light_time)
  rintro _ ⟨μ', rfl, tab⟩
  light_set (0 : ℕ)
  refine Ends.next _ ((ppDiv_reduce hD hsw hword hcells tab).mono le_rfl ?_) (by light_time)
  rintro _ rfl
  have hso : SameOutside μ μ' fr (2 * Nat.size (a / D) + 2) := fun b hb =>
    tab.2 b (by unfold Outside at hb ⊢; omega)
  have hdq : (D : ℤ) ∣ (a : ℤ) := by
    rcases hsg with h | h
    · have := hfin' (by omega); rw [this] at hdvd; exact hdvd
    · have := hfin h; rw [this] at hdvd; exact (dvd_neg).1 hdvd
  have hq : ((a / D : ℕ) : ℤ) = (a : ℤ) / D := by push_cast; rfl
  have hqw : ((a / D : ℕ) : ℤ) ≤ lim.word := by
    have : a / D ≤ a := Nat.div_le_self _ _
    have : ((a / D : ℕ) : ℤ) ≤ a := by exact_mod_cast this
    omega
  have hqw' : 0 ≤ (a : ℤ) / D ∧ (a : ℤ) / D ≤ lim.word := by
    rw [← hq]; exact ⟨by positivity, hqw⟩
  refine Ends.iteLast (fun h => ?_) (fun h => ?_)
  · have hs1 : sg = 1 := by simpa using h
    refine Ends.setTo (-((a / D : ℕ) : ℤ)) ⟨?_, hso⟩ (by light_side)
    show -((a / D : ℕ) : ℤ) = x / D
    rw [hfin hs1, hq, Int.neg_ediv_of_dvd hdq]
  · have hs1 : sg ≠ 1 := by simpa using h
    refine Ends.setTo ((a / D : ℕ) : ℤ) ⟨?_, hso⟩ (by light_side)
    show ((a / D : ℕ) : ℤ) = x / D
    rw [hfin' hs1, hq]


end

theorem ppDiv_meets_done : stub_pi% @ppDiv_meets.stmt := by
  intro lim P d p hp μ x D fr hD hdvd hword hsw hcells
  refine .of_body hp ?_
  unfold ppDivTime ppDivBody
  have hax : ((x.natAbs : ℕ) : ℤ) = |x| := Int.natCast_natAbs x
  generalize x.natAbs = a at hax hcells ⊢
  have hw : 2 * (a : ℤ) + D + 2 ≤ lim.word := by rw [hax]; exact hword
  have tl := fun sg hf hf' hsg => ppDiv_tail (lim := lim) (P := P) (d := d) (μ := μ) (x := x)
    (sg := sg) hD hsw hw hcells hf hf' hdvd hsg
  light_set (x : ℤ)
  light_set (0 : ℕ)
  refine Ends.iteThen (fun hneg => ?_) (fun hpos => ?_) 
  · have hneg : x < 0 := by simpa using hneg
    rw [abs_of_neg hneg] at hax
    light_set (a : ℕ)
    light_set (1 : ℕ)
    simp only [setLocal]
    exact (tl 1 (fun _ => by omega) (fun h => absurd rfl h) (Or.inr rfl)).mono (by light_time)
      fun _ h => h
  · have hpos : 0 ≤ x := by simpa using hpos
    rw [abs_of_nonneg hpos] at hax
    simp only [setLocal]
    subst hax
    refine Ends.skipThen ?_
    refine (tl 0 (fun h => absurd h (by norm_num)) (fun _ => by omega) (Or.inl rfl)).mono ?_ fun _ h => h
    light_time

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
# PP-N7: the gather (`ppGather_meets`)

Statement note: the proof needs `1 ≤ Fm` (for `Fm = 0` the unused product `(fI i + fJ j) * 0` can
still be unsafe because `fI i` is an arbitrary natural number).  It is proved here with this extra
hypothesis as `ppGather_meets'`.
-/

namespace APSPResearch
namespace Modular

open Light ThreeSumApsp

macro "ga_close" : tactic => `(tactic| (and_intros <;> first | trivial | omega |
  (simp only [abs_le]; push_cast; and_intros <;> omega)))

/-- The locals of the gather body inside entry `(i,j)`. -/
def gaL (d₁ d₃ L TI TJ col Fm rs out D fr i j : ℕ) (c13 c14 c15 c16 : ℤ) : List ℤ :=
  [(d₁ : ℤ), d₃, L, TI, TJ, col, Fm, rs, out, D, fr, i, j, c13, c14, c15, c16]

/-- Partial sum of the first `gg` Toom multi-indices that land on coefficient `e`. -/
def gaS (fI fJ fc : ℕ → ℕ) (Fm : ℕ) (r : ℕ → ℤ) (i j gg e : ℕ) : ℤ :=
  ∑ g ∈ Finset.range gg, if fc g = e then r ((fI i + fJ j) * Fm + g) else 0


theorem gaS_succ {fI fJ fc : ℕ → ℕ} {Fm : ℕ} {r : ℕ → ℤ} {i j gg e : ℕ} :
    gaS fI fJ fc Fm r i j (gg + 1) e =
      gaS fI fJ fc Fm r i j gg e + if fc gg = e then r ((fI i + fJ j) * Fm + gg) else 0 := by
  simp [gaS, Finset.sum_range_succ]

theorem gaS_zero {fI fJ fc : ℕ → ℕ} {Fm : ℕ} {r : ℕ → ℤ} {i j e : ℕ} :
    gaS fI fJ fc Fm r i j 0 e = 0 := by simp [gaS]

theorem gaS_abs_le {fI fJ fc : ℕ → ℕ} {Fm : ℕ} {r : ℕ → ℤ} {i j e Bv : ℕ} :
    ∀ gg, (∀ g < gg, |r ((fI i + fJ j) * Fm + g)| ≤ Bv) →
      |gaS fI fJ fc Fm r i j gg e| ≤ (gg : ℤ) * Bv
  | 0, _ => by simp [gaS]
  | gg + 1, h => by
    rw [gaS_succ]
    have ih := gaS_abs_le (fc := fc) (e := e) gg (fun g hg => h g (by omega))
    have h2 := h gg (by omega)
    have h3 : |if fc gg = e then r ((fI i + fJ j) * Fm + gg) else 0| ≤ Bv := by
      split_ifs
      · exact h2
      · simp
    calc _ ≤ |gaS fI fJ fc Fm r i j gg e| + |if fc gg = e then r ((fI i + fJ j) * Fm + gg) else 0| :=
          abs_add_le _ _
      _ ≤ _ := by push_cast; linarith

/-! ### The memory invariant -/

/-- The out region holds the values `F c` below `base`, and the cells below `fr` outside the out
region are unchanged. -/
def GaCore (μ μ' : ℕ → ℤ) (fr out len : ℕ) (F : ℕ → ℤ) (base : ℕ) : Prop :=
  KeptBut μ μ' fr out len ∧ ∀ c < base, μ' (out + c) = F c


theorem GaCore.store {μ μ' : ℕ → ℤ} {fr out len : ℕ} {F : ℕ → ℤ} {base c' : ℕ} {x : ℤ}
    (h : GaCore μ μ' fr out len F base) (hc : base ≤ c') (hc' : c' < len) :
    GaCore μ (Function.update μ' (out + c') x) fr out len F base := by
  refine ⟨fun b hb => ?_, fun c hc2 => ?_⟩
  · rw [Function.update_of_ne (by obtain ⟨_, hb2⟩ := hb; rcases hb2 with h | h <;> omega)]
    exact h.1 b hb
  · rw [Function.update_of_ne (by omega)]
    exact h.2 c hc2

theorem GaCore.outside {μ μ' μ'' : ℕ → ℤ} {fr out len a n : ℕ} {F : ℕ → ℤ} {base : ℕ}
    (h : GaCore μ μ' fr out len F base) (hs : SameOutside μ' μ'' a n) (ha : fr ≤ a)
    (hout : out + len ≤ fr) (hbase : base ≤ len) : GaCore μ μ'' fr out len F base := by
  refine ⟨fun b hb => ?_, fun c hc => ?_⟩
  · rw [hs b (by obtain ⟨h1, _⟩ := hb; left; omega)]
    exact h.1 b hb
  · rw [hs (out + c) (by
      left
      omega)]
    exact h.2 c hc


section
variable {lim : Limits} {P : Program} {d : ℕ}

/-- Phase 1: zero the `2L-1` cells of the entry. -/
theorem ga_phase1 {μ μ' : ℕ → ℤ} {d₁ d₃ L TI TJ col Fm rs out D fr i j W b len : ℕ} {F : ℕ → ℤ}
    {c14 c15 c16 : ℤ}
    (hsw : (lim.space : ℤ) ≤ lim.word) (hfr : fr + 1 ≤ lim.space)
    (hW : W = 2 * L - 1) (hL : 1 ≤ L) (hbW : b + W ≤ len) (hout : out + len ≤ fr)
    (hc : GaCore μ μ' fr out len F b) :
    Ends lim P d (Stmt.for 14 (v 2 +' v 2 -' k 1) (.store (v 13 +' v 14) (k 0)))
      ⟨frame (gaL d₁ d₃ L TI TJ col Fm rs out D fr i j ((out + b : ℕ) : ℤ) c14 c15 c16), μ'⟩
      (20 * W + 20)
      (fun σ' => ∃ μ'', σ' = ⟨frame (gaL d₁ d₃ L TI TJ col Fm rs out D fr i j ((out + b : ℕ) : ℤ)
          (W : ℤ) c15 c16), μ''⟩ ∧ GaCore μ μ'' fr out len F b ∧ ∀ e < W, μ'' (out + b + e) = 0) := by
  have hWz : (W : ℤ) = 2 * L - 1 := by omega
  have hsp : (W : ℤ) ≤ lim.word := by
    have : (W : ℤ) ≤ lim.space := by exact_mod_cast (by omega : W ≤ lim.space)
    omega
  refine Ends.forScratch (i := 14) [] (fun t M => GaCore μ M fr out len F b ∧
      ∀ e < t, M (out + b + e) = 0) W 5 ⟨hc, fun e he => absurd he (by omega)⟩ ?round ?done ?bound
    (by simp) (by simp) hsp (by simp only [Expr.cost]; omega)
  case round =>
    intro t loc' M ht ⟨hM, hz⟩
    have hlt : b + t < len := by omega
    have hc2 := hM.store (c' := b + t) (x := 0) (by omega) hlt
    refine Ends.storeTo (out + (b + t)) 0 ⟨hc2, fun e he => ?_⟩ ?_ (by light_time)
    · show Function.update M (out + (b + t)) 0 (out + b + e) = 0
      by_cases h : e = t
      · subst h; rw [← Nat.add_assoc, Function.update_self]
      · rw [Function.update_of_ne (by omega)]; exact hz e (by omega)
    · simp only [Expr.Gives, Expr.Safe, Expr.val, frame, setLocal, refreshLocals, gaL, Op.eval,
        Limits.Addr, List.getD_cons_succ, List.getD_cons_zero]
      have : (lim.space : ℤ) ≥ fr + 1 := by exact_mod_cast hfr
      push_cast; simp only [abs_le]; and_intros <;> first | trivial | omega
  case done =>
    intro loc' M hM
    exact ⟨M, by simp [gaL], hM⟩
  case bound =>
    intros
    simp [Expr.Gives, Expr.Safe, Expr.val, frame, setLocal, refreshLocals, gaL]
    have : (lim.space : ℤ) ≥ fr + 1 := by exact_mod_cast hfr
    simp only [abs_le]; omega

/-- Phase 2: accumulate the partial sums. -/
theorem ga_phase2 {μ μ' : ℕ → ℤ} {d₁ d₃ L TI TJ col Fm rs out D fr i j W b len rsz : ℕ} {F : ℕ → ℤ}
    {c14 c16 : ℤ} {fI fJ fc : ℕ → ℕ} {Bv : ℕ}
    (hsw : (lim.space : ℤ) ≤ lim.word) (hfr : fr + 1 ≤ lim.space)
    (hW : W = 2 * L - 1) (hL : 1 ≤ L) (hbW : b + W ≤ len) (hout : out + len ≤ fr)
    (hFm : 1 ≤ Fm)
    (hcolμ : ∀ g < Fm, μ (col + g) = fc g) (hcolb : col + Fm ≤ fr)
    (hapc : Apart out len col Fm) (haps : Apart out len rs rsz) (hresb : rs + rsz ≤ fr)
    (hfit : (fI i + fJ j) * Fm + Fm ≤ rsz)
    (hbv : ∀ y < rsz, |μ (rs + y)| ≤ Bv)
    (hw : ((Fm * Bv : ℕ) : ℤ) ≤ lim.word)
    (hz : GaCore μ μ' fr out len F b ∧ ∀ e < W, μ' (out + b + e) = 0) :
    Ends lim P d (Stmt.for 14 (v 6)
      (.ite (Light.M (v 5 +' v 14) <' v 2 +' v 2 -' k 1)
        (.store (v 13 +' Light.M (v 5 +' v 14)) (Light.M (v 13 +' Light.M (v 5 +' v 14)) +' Light.M (v 15 +' v 14)))
        .skip))
      ⟨frame (gaL d₁ d₃ L TI TJ col Fm rs out D fr i j ((out + b : ℕ) : ℤ) c14
        ((rs + (fI i + fJ j) * Fm : ℕ) : ℤ) c16), μ'⟩
      (43 * Fm + 6)
      (fun σ' => ∃ μ'', σ' = ⟨frame (gaL d₁ d₃ L TI TJ col Fm rs out D fr i j ((out + b : ℕ) : ℤ)
          (Fm : ℤ) ((rs + (fI i + fJ j) * Fm : ℕ) : ℤ) c16), μ''⟩ ∧ GaCore μ μ'' fr out len F b ∧
          ∀ e < W, μ'' (out + b + e) = gaS fI fJ fc Fm (fun y => μ (rs + y)) i j Fm e) := by
  have hsp : (Fm : ℤ) ≤ lim.word := by
    have : (Fm : ℤ) ≤ lim.space := by exact_mod_cast (by omega : Fm ≤ lim.space)
    omega
  have hfs : (fr : ℤ) + 1 ≤ lim.word := by
    have : (lim.space : ℤ) ≥ fr + 1 := by exact_mod_cast hfr
    omega
  refine Ends.forScratch (i := 14) [] (fun gg M => GaCore μ M fr out len F b ∧
      ∀ e < W, M (out + b + e) = gaS fI fJ fc Fm (fun y => μ (rs + y)) i j gg e) Fm 35
    ⟨hz.1, fun e he => by rw [hz.2 e he, gaS_zero]⟩ ?round ?done ?bound
    (by simp) (by simp) hsp (by simp only [Expr.cost]; omega)
  case round =>
    intro g loc' M hg ⟨hM, hS⟩
    simp only [refreshLocals]
    rw [show setLocal (gaL d₁ d₃ L TI TJ col Fm rs out D fr i j ((out + b : ℕ) : ℤ) c14
        ((rs + (fI i + fJ j) * Fm : ℕ) : ℤ) c16) 14 (g : ℤ) = gaL d₁ d₃ L TI TJ col Fm rs out D fr
        i j ((out + b : ℕ) : ℤ) g ((rs + (fI i + fJ j) * Fm : ℕ) : ℤ) c16 by simp [gaL]]
    have hcM : M (col + g) = fc g := by
      rw [hM.1 (col + g) ⟨by omega, by have := hapc; unfold Apart at this; unfold Outside; omega⟩]
      exact hcolμ g hg
    have hy : (fI i + fJ j) * Fm + g < rsz := by omega
    have hrM : M (rs + (fI i + fJ j) * Fm + g) = μ (rs + ((fI i + fJ j) * Fm + g)) := by
      rw [hM.1 _ ⟨by omega, by have := haps; unfold Apart at this; unfold Outside; omega⟩]
      congr 1; ring
    have hrb := hbv _ hy
    have a1 : ((col : ℤ) + (g : ℤ)).toNat = col + g := by omega
    have a2 : (((rs + (fI i + fJ j) * Fm : ℕ) : ℤ) + (g : ℤ)).toNat = rs + (fI i + fJ j) * Fm + g := by omega
    have hlt1 : ∀ h : Cond.Holds ⟨frame (gaL d₁ d₃ L TI TJ col Fm rs out D fr i j ((out + b : ℕ) : ℤ) g
        ((rs + (fI i + fJ j) * Fm : ℕ) : ℤ) c16), M⟩
        (Light.M (v 5 +' v 14) <' v 2 +' v 2 -' k 1), fc g < W := by
      intro h
      simp only [Cond.Holds, Expr.val, frame, gaL, Op.eval, List.getD_cons_succ, List.getD_cons_zero,
        a1, hcM] at h
      omega
    have hge1 : ∀ h : ¬ Cond.Holds ⟨frame (gaL d₁ d₃ L TI TJ col Fm rs out D fr i j ((out + b : ℕ) : ℤ) g
        ((rs + (fI i + fJ j) * Fm : ℕ) : ℤ) c16), M⟩
        (Light.M (v 5 +' v 14) <' v 2 +' v 2 -' k 1), W ≤ fc g := by
      intro h
      simp only [Cond.Holds, Expr.val, frame, gaL, Op.eval, List.getD_cons_succ, List.getD_cons_zero,
        a1, hcM] at h
      omega
    have hsum : |gaS fI fJ fc Fm (fun y => μ (rs + y)) i j g (fc g) +
        μ (rs + ((fI i + fJ j) * Fm + g))| ≤ (Fm : ℤ) * Bv := by
      have h1 := gaS_abs_le (fI := fI) (fJ := fJ) (fc := fc) (Fm := Fm) (r := fun y => μ (rs + y))
        (i := i) (j := j) (e := fc g) (Bv := Bv) g (fun g' hg' => hbv _ (by omega))
      calc _ ≤ |gaS fI fJ fc Fm (fun y => μ (rs + y)) i j g (fc g)| +
            |μ (rs + ((fI i + fJ j) * Fm + g))| := abs_add_le _ _
        _ ≤ (g : ℤ) * Bv + Bv := add_le_add h1 hrb
        _ ≤ (Fm : ℤ) * Bv := by
          have : (g : ℤ) + 1 ≤ Fm := by exact_mod_cast hg
          nlinarith [(Nat.cast_nonneg Bv : (0 : ℤ) ≤ Bv)]
    refine Ends.iteLast (fun h => ?_) (fun h => ?_) ?_ (by light_time)
    · have hl := hlt1 h
      have hcore := hM.store (c' := b + fc g) (x := gaS fI fJ fc Fm (fun y => μ (rs + y)) i j g (fc g) +
        μ (rs + ((fI i + fJ j) * Fm + g))) (by omega) (by omega)
      have hMa : M (out + (b + fc g)) = gaS fI fJ fc Fm (fun y => μ (rs + y)) i j g (fc g) := by
        rw [← Nat.add_assoc]; exact hS _ hl
      have a4 : (((out + b : ℕ) : ℤ) + (fc g : ℤ)).toNat = out + (b + fc g) := by omega
      refine Ends.storeTo (out + (b + fc g)) _ ⟨hcore, fun e he => ?_⟩ ?_ (by light_time)
      · show Function.update M (out + (b + fc g)) _ (out + b + e) = _
        rw [gaS_succ]
        by_cases h : e = fc g
        · subst h; rw [← Nat.add_assoc, Function.update_self]; simp
        · rw [Function.update_of_ne (by omega), hS e he]; simp [Ne.symm h]
      · simp only [Expr.Gives, Expr.Safe, Expr.val, frame, gaL, Op.eval, List.getD_cons_succ,
          List.getD_cons_zero, a1, a2, a4, hcM, Limits.Addr, hMa, hrM]
        have hw' : (Fm : ℤ) * Bv ≤ lim.word := by exact_mod_cast hw
        have habs := abs_le.1 hsum
        have : col + g < fr := by omega
        have : fr < lim.space := by omega
        have : (fr : ℤ) < lim.space := by exact_mod_cast this
        have : rs + (fI i + fJ j) * Fm + g < rs + rsz := by omega
        and_intros <;> first | trivial | (simp only [abs_le]; and_intros <;> omega) | omega
    · have hl := hge1 h
      refine Ends.skip ⟨hM, fun e he => ?_⟩
      show M (out + b + e) = _
      rw [gaS_succ, hS e he, if_neg (by omega), add_zero]
    · simp only [Cond.Safe, Expr.Safe, Expr.val, frame, gaL, Op.eval, List.getD_cons_succ, List.getD_cons_zero, a1, hcM, Limits.Addr]
      have : col + g < fr := by omega
      have : (fr : ℤ) < lim.space := by exact_mod_cast (by omega : fr < lim.space)
      and_intros <;> first | trivial | (simp only [abs_le]; and_intros <;> omega) | omega
  case done =>
    intro loc' M hM
    exact ⟨M, by simp [gaL], hM⟩
  case bound =>
    intros
    simp [Expr.Gives, Expr.Safe, Expr.val, frame, setLocal, refreshLocals, gaL]

/-- Phase 3: divide each coefficient exactly by `D`. -/
theorem ga_phase3 {μ μ' : ℕ → ℤ} {d₁ d₃ L TI TJ col Fm rs out D fr i j W b len rsz pd Dt : ℕ}
    {F : ℕ → ℤ} {c14 c15 c16 : ℤ} {fI fJ fc : ℕ → ℕ} {Bv : ℕ}
    (hdv : P[pd]? = some ppDivBody) (hd : d < lim.depth)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hfr : fr + 1 ≤ lim.space)
    (hW : W = 2 * L - 1) (hL : 1 ≤ L) (hbW : b + W ≤ len) (hout : out + len ≤ fr)
    (hD : 1 ≤ D) (hFm : 1 ≤ Fm)
    (hbv : ∀ y < rsz, |μ (rs + y)| ≤ Bv) (hfit : (fI i + fJ j) * Fm + Fm ≤ rsz)
    (hdvd : ∀ e < W, (D : ℤ) ∣ gaS fI fJ fc Fm (fun y => μ (rs + y)) i j Fm e)
    (hDt : ∀ e < W, ppDivTime (gaS fI fJ fc Fm (fun y => μ (rs + y)) i j Fm e).natAbs D ≤ Dt)
    (hword : (((2 * Fm + 2) * Bv + D + 2 : ℕ) : ℤ) ≤ lim.word)
    (hcells : fr + 2 * Nat.size ((2 * Fm + 2) * Bv) + 2 ≤ lim.space)
    (hz : GaCore μ μ' fr out len F b ∧
      ∀ e < W, μ' (out + b + e) = gaS fI fJ fc Fm (fun y => μ (rs + y)) i j Fm e) :
    Ends lim P d (Stmt.for 14 (v 2 +' v 2 -' k 1)
      (.call pd [Light.M (v 13 +' v 14), v 9, v 10] 16 ;; .store (v 13 +' v 14) (v 16)))
      ⟨frame (gaL d₁ d₃ L TI TJ col Fm rs out D fr i j ((out + b : ℕ) : ℤ) c14 c15 c16), μ'⟩
      (W * (Dt + 32) + 10)
      (fun σ' => GaCore μ σ'.mem fr out len F b ∧
          ∀ e < W, σ'.mem (out + b + e) = gaS fI fJ fc Fm (fun y => μ (rs + y)) i j Fm e / D) := by
  have hsp : (W : ℤ) ≤ lim.word := by
    have : (W : ℤ) ≤ lim.space := by exact_mod_cast (by omega : W ≤ lim.space)
    omega
  have hfs : (fr : ℤ) + 1 ≤ lim.word := by
    have : (lim.space : ℤ) ≥ fr + 1 := by exact_mod_cast hfr
    omega
  have hxb : ∀ e, |gaS fI fJ fc Fm (fun y => μ (rs + y)) i j Fm e| ≤ (Fm : ℤ) * Bv := fun e =>
    gaS_abs_le (fc := fc) (e := e) (Bv := Bv) Fm (fun g hg => hbv _ (by omega))
  refine Ends.forScratch (i := 14) [16] (fun ee M => GaCore μ M fr out len F b ∧
      ∀ e < W, M (out + b + e) = if e < ee then gaS fI fJ fc Fm (fun y => μ (rs + y)) i j Fm e / D
        else gaS fI fJ fc Fm (fun y => μ (rs + y)) i j Fm e) W (Dt + 20)
    ⟨hz.1, fun e he => by simp [hz.2 e he]⟩ ?round ?done ?bound
    (by simp [Stmt.assigns]) (by simp) hsp (by simp only [Expr.cost]; nlinarith)
  case round =>
    intro t loc' M ht ⟨hM, hS⟩
    simp only [refreshLocals]
    rw [show setLocal (setLocal (gaL d₁ d₃ L TI TJ col Fm rs out D fr i j ((out + b : ℕ) : ℤ) c14 c15 c16)
        16 (loc' 16)) 14 (t : ℤ) = gaL d₁ d₃ L TI TJ col Fm rs out D fr i j ((out + b : ℕ) : ℤ) t c15
        (loc' 16) by simp [gaL]]
    set x := gaS fI fJ fc Fm (fun y => μ (rs + y)) i j Fm t with hx
    have hxt : M (out + b + t) = x := by rw [hS t ht, if_neg (by omega)]
    have hxa := hxb t
    have hbs : (Fm : ℤ) * Bv ≤ lim.word := by
      have : ((Fm * Bv : ℕ) : ℤ) ≤ ((2 * Fm + 2) * Bv + D + 2 : ℕ) := by exact_mod_cast (by nlinarith)
      push_cast at this hword ⊢
      omega
    have hw2 : 2 * |x| + D + 2 ≤ lim.word := by
      have : (2 * Fm + 2) * Bv + D + 2 ≤ lim.word := by exact_mod_cast hword
      have h2 : 2 * (Fm * Bv : ℤ) ≤ (2 * Fm + 2) * Bv := by nlinarith [(Nat.cast_nonneg Bv : (0 : ℤ) ≤ Bv)]
      push_cast at this
      linarith
    have hc2 : fr + 2 * Nat.size (x.natAbs / D) + 2 ≤ lim.space := by
      have h1 : x.natAbs / D ≤ (2 * Fm + 2) * Bv := by
        have : (x.natAbs : ℤ) = |x| := Int.natCast_natAbs x
        have h3 : x.natAbs ≤ Fm * Bv := by
          have : ((x.natAbs : ℕ) : ℤ) ≤ ((Fm * Bv : ℕ) : ℤ) := by push_cast; linarith
          exact_mod_cast this
        calc x.natAbs / D ≤ x.natAbs := Nat.div_le_self _ _
          _ ≤ Fm * Bv := h3
          _ ≤ (2 * Fm + 2) * Bv := Nat.mul_le_mul_right _ (by omega)
      have := Nat.size_le_size h1
      omega
    have hmeets := ppDiv_meets_done (lim := lim) (P := P) (d := d + 1) (p := pd) hdv (μ := M) (x := x)
      (D := D) (fr := fr) hD (hdvd t ht) hw2 hsw hc2
    have a1 : (((out + b : ℕ) : ℤ) + (t : ℤ)).toNat = out + b + t := by omega
    have a4 : (((out + b : ℕ) : ℤ) + (t : ℤ)).toNat = out + (b + t) := by omega
    have hDt' : ppDivTime x.natAbs D ≤ Dt := hDt t ht
    refine Ends.callToThen hmeets ?_ ?_ hd (by light_time)
    · rintro r M' ⟨hr, hso⟩
      have hcore := (hM.outside hso le_rfl hout (by omega)).store (c' := b + t) (x := r) (by omega)
        (by omega)
      refine Ends.storeTo (out + (b + t)) r ⟨hcore, fun e he => ?_⟩ ?_ (by light_time)
      · show Function.update M' (out + (b + t)) r (out + b + e) = _
        by_cases h : e = t
        · subst h; rw [← Nat.add_assoc, Function.update_self, hr]; simp [hx]
        · rw [Function.update_of_ne (by omega)]
          have h1 := hso (out + b + e) (by left; omega)
          rw [h1, hS e he]
          by_cases h2 : e < t
          · simp [h2, show e < t + 1 by omega]
          · simp [h2, show ¬ e < t + 1 by omega]
      · simp only [Expr.Gives, Expr.Safe, Expr.val, frame, gaL, Op.eval, List.getD_cons_succ,
          List.getD_cons_zero, setLocal, Limits.Addr, a4]
        have : fr < lim.space := by omega
        have : (fr : ℤ) < lim.space := by exact_mod_cast this
        have : out + (b + t) < fr := by omega
        and_intros <;> first | trivial | omega | (simp only [abs_le]; push_cast; and_intros <;> omega)
    · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, Expr.Safe,
        Expr.val, frame, gaL, Op.eval, List.getD_cons_succ, List.getD_cons_zero, Limits.Addr, a1,
        List.map_cons, List.map_nil, hxt, true_and]
      have : fr < lim.space := by omega
      have : (fr : ℤ) < lim.space := by exact_mod_cast this
      have : out + b + t < fr := by omega
      have hD' : (D : ℤ) ≤ lim.word := by
        have : (D : ℤ) ≤ ((2 * Fm + 2) * Bv + D + 2 : ℕ) := by exact_mod_cast (by omega)
        omega
      and_intros <;> first | trivial | omega | (simp only [abs_le]; push_cast; and_intros <;> omega)
  case done =>
    intro loc' M ⟨hM, hS⟩
    refine ⟨hM, fun e he => ?_⟩
    show M (out + b + e) = _
    rw [hS e he, if_pos he]
  case bound =>
    intros
    simp [Expr.Gives, Expr.Safe, Expr.val, frame, setLocal, refreshLocals, gaL]
    simp only [abs_le]; and_intros <;> omega

/-- The body of one entry `(i,j)` of the gather. -/
def gaEntryS (pd : ℕ) : Stmt :=
  .set 13 (v 8 +' (v 11 *' v 1 +' v 12) *' (v 2 +' v 2 -' k 1)) ;;
  Stmt.for 14 (v 2 +' v 2 -' k 1) (.store (v 13 +' v 14) (k 0)) ;;
  .set 15 (v 7 +' (Light.M (v 3 +' v 11) +' Light.M (v 4 +' v 12)) *' v 6) ;;
  Stmt.for 14 (v 6)
    (.ite (Light.M (v 5 +' v 14) <' v 2 +' v 2 -' k 1)
      (.store (v 13 +' Light.M (v 5 +' v 14)) (Light.M (v 13 +' Light.M (v 5 +' v 14)) +' Light.M (v 15 +' v 14)))
      .skip) ;;
  Stmt.for 14 (v 2 +' v 2 -' k 1)
    (.call pd [Light.M (v 13 +' v 14), v 9, v 10] 16 ;; .store (v 13 +' v 14) (v 16))

theorem ppGatherBody_eq (pd : ℕ) :
    ppGatherBody pd = Stmt.for 11 (v 0) (Stmt.for 12 (v 1) (gaEntryS pd)) := rfl

/-- One entry. -/
theorem ga_entry {μ μ' : ℕ → ℤ} {d₁ d₃ L TI TJ col Fm rs out D fr i j W b len rsz pd Dt : ℕ}
    {F : ℕ → ℤ} {c13 c14 c15 c16 : ℤ} {fI fJ fc : ℕ → ℕ} {Bv : ℕ}
    (hdv : P[pd]? = some ppDivBody) (hd : d < lim.depth)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hfr : fr + 1 ≤ lim.space)
    (hW : W = 2 * L - 1) (hL : 1 ≤ L) (hb : b = (i * d₃ + j) * W) (hbW : b + W ≤ len)
    (hout : out + len ≤ fr) (hD : 1 ≤ D) (hFm : 1 ≤ Fm)
    (hi : i < d₁) (hj : j < d₃)
    (hI : μ (TI + i) = fI i) (hJ : μ (TJ + j) = fJ j) (hTI : TI + d₁ ≤ fr) (hTJ : TJ + d₃ ≤ fr)
    (hapI : Apart out len TI d₁) (hapJ : Apart out len TJ d₃)
    (hcolμ : ∀ g < Fm, μ (col + g) = fc g) (hcolb : col + Fm ≤ fr)
    (hapc : Apart out len col Fm) (haps : Apart out len rs rsz) (hresb : rs + rsz ≤ fr)
    (hfit : (fI i + fJ j) * Fm + Fm ≤ rsz)
    (hbv : ∀ y < rsz, |μ (rs + y)| ≤ Bv)
    (hdvd : ∀ e < W, (D : ℤ) ∣ gaS fI fJ fc Fm (fun y => μ (rs + y)) i j Fm e)
    (hDt : ∀ e < W, ppDivTime (gaS fI fJ fc Fm (fun y => μ (rs + y)) i j Fm e).natAbs D ≤ Dt)
    (hword : (((2 * Fm + 2) * Bv + D + 2 : ℕ) : ℤ) ≤ lim.word)
    (hcells : fr + 2 * Nat.size ((2 * Fm + 2) * Bv) + 2 ≤ lim.space)
    (hF : ∀ e < W, F (b + e) = gaS fI fJ fc Fm (fun y => μ (rs + y)) i j Fm e / D)
    (hc : GaCore μ μ' fr out len F b) :
    Ends lim P d (gaEntryS pd)
      ⟨frame (gaL d₁ d₃ L TI TJ col Fm rs out D fr i j c13 c14 c15 c16), μ'⟩
      (120 * L + 60 * Fm + 2 * L * (Dt + 40) + 80)
      (fun σ' => GaCore μ σ'.mem fr out len F (b + W)) := by
  have hfs : (fr : ℤ) + 1 ≤ lim.word := by
    have : (lim.space : ℤ) ≥ fr + 1 := by exact_mod_cast hfr
    omega
  have hWz : (W : ℤ) = 2 * L - 1 := by omega
  have hW1 : 1 ≤ W := by omega
  have hbn : i * d₃ + j ≤ b := by rw [hb]; exact Nat.le_mul_of_pos_right _ hW1
  have hid : i * d₃ ≤ i * d₃ + j := by omega
  have hbz : ((((i * d₃ : ℕ) : ℤ) + j) * (L + L - 1)) = (b : ℤ) := by rw [hb]; push_cast; rw [hWz]; ring
  have hiz : (i : ℤ) * d₃ = ((i * d₃ : ℕ) : ℤ) := by push_cast; ring
  unfold gaEntryS
  refine Ends.setToThen ((out + b : ℕ) : ℤ) ?_ ?_ (by light_time)
  case refine_2 =>
    simp only [Expr.Gives, Expr.Safe, Expr.val, frame, gaL, Op.eval, List.getD_cons_succ,
      List.getD_cons_zero, Nat.cast_one, hbz, hiz]
    have hbf : b + W ≤ fr := by omega
    have : (fr : ℤ) + 1 ≤ lim.word := hfs
    and_intros <;> first | trivial | omega | (simp only [abs_le]; and_intros <;> omega)
  have hT1 : W * (Dt + 32) + 20 * W ≤ 2 * L * (Dt + 40) + 120 * L := by nlinarith
  rw [show setLocal (gaL d₁ d₃ L TI TJ col Fm rs out D fr i j c13 c14 c15 c16) 13
      (((out + b : ℕ) : ℤ)) = gaL d₁ d₃ L TI TJ col Fm rs out D fr i j ((out + b : ℕ) : ℤ) c14 c15 c16
      by simp [gaL]]
  refine Ends.pieceThen (ga_phase1 (lim := lim) (P := P) (d := d) (d₁ := d₁) (d₃ := d₃) (L := L)
    (TI := TI) (TJ := TJ) (col := col) (Fm := Fm) (rs := rs) (out := out) (D := D) (fr := fr)
    (i := i) (j := j) (W := W) (b := b) (len := len) (F := F) (c14 := c14) (c15 := c15)
    (c16 := c16) hsw hfr hW hL hbW hout hc) ?_ (by light_time)
  rintro σ' ⟨M1, rfl, hc1, hz1⟩
  have hI1 : M1 (TI + i) = fI i := by
    rw [hc1.1 (TI + i) ⟨by omega, by have := hapI; unfold Apart at this; unfold Outside; omega⟩]; exact hI
  have hJ1 : M1 (TJ + j) = fJ j := by
    rw [hc1.1 (TJ + j) ⟨by omega, by have := hapJ; unfold Apart at this; unfold Outside; omega⟩]; exact hJ
  have a1 : ((TI : ℤ) + (i : ℤ)).toNat = TI + i := by omega
  have a2 : ((TJ : ℤ) + (j : ℤ)).toNat = TJ + j := by omega
  have hR1 : fI i + fJ j ≤ (fI i + fJ j) * Fm := Nat.le_mul_of_pos_right _ hFm
  have hprod : ((fI i : ℤ) + fJ j) * Fm = (((fI i + fJ j) * Fm : ℕ) : ℤ) := by push_cast; ring
  refine Ends.setToThen ((rs + (fI i + fJ j) * Fm : ℕ) : ℤ) ?_ ?_ (by light_time)
  case refine_2 =>
    simp only [Expr.Gives, Expr.Safe, Expr.val, frame, gaL, Op.eval, List.getD_cons_succ,
      List.getD_cons_zero, a1, a2, hI1, hJ1, hprod, Limits.Addr]
    have : (fr : ℤ) + 1 ≤ lim.word := hfs
    have : TI + i < fr := by omega
    have : TJ + j < fr := by omega
    have : fr < lim.space := by omega
    have : (fr : ℤ) < lim.space := by exact_mod_cast this
    have : rs + (fI i + fJ j) * Fm < fr := by omega
    ga_close
  rw [show setLocal (gaL d₁ d₃ L TI TJ col Fm rs out D fr i j ((out + b : ℕ) : ℤ) (W : ℤ) c15 c16) 15
      (((rs + (fI i + fJ j) * Fm : ℕ) : ℤ)) = gaL d₁ d₃ L TI TJ col Fm rs out D fr i j
      ((out + b : ℕ) : ℤ) (W : ℤ) ((rs + (fI i + fJ j) * Fm : ℕ) : ℤ) c16 by simp [gaL]]
  have hw : ((Fm * Bv : ℕ) : ℤ) ≤ lim.word := by
    have h1 : Fm * Bv ≤ (2 * Fm + 2) * Bv := Nat.mul_le_mul_right _ (by omega)
    have : ((Fm * Bv : ℕ) : ℤ) ≤ ((2 * Fm + 2) * Bv + D + 2 : ℕ) := by exact_mod_cast (by omega)
    omega
  refine Ends.pieceThen (ga_phase2 (lim := lim) (P := P) (d := d) (d₁ := d₁) (d₃ := d₃) (L := L)
    (TI := TI) (TJ := TJ) (col := col) (Fm := Fm) (rs := rs) (out := out) (D := D) (fr := fr)
    (i := i) (j := j) (W := W) (b := b) (len := len) (rsz := rsz) (F := F) (c14 := (W : ℤ))
    (c16 := c16) (fI := fI) (fJ := fJ) (fc := fc) (Bv := Bv) hsw hfr hW hL hbW hout hFm hcolμ hcolb
    hapc haps hresb hfit hbv hw ⟨hc1, hz1⟩) ?_ (by light_time)
  rintro σ' ⟨M2, rfl, hc2, hS2⟩
  refine Ends.pieceLast (ga_phase3 (lim := lim) (P := P) (d := d) (d₁ := d₁) (d₃ := d₃) (L := L)
    (TI := TI) (TJ := TJ) (col := col) (Fm := Fm) (rs := rs) (out := out) (D := D) (fr := fr)
    (i := i) (j := j) (W := W) (b := b) (len := len) (rsz := rsz) (pd := pd) (Dt := Dt) (F := F)
    (c14 := (Fm : ℤ)) (c15 := ((rs + (fI i + fJ j) * Fm : ℕ) : ℤ)) (c16 := c16) (fI := fI)
    (fJ := fJ) (fc := fc) (Bv := Bv) hdv hd hsw hfr hW hL hbW hout hD hFm hbv hfit hdvd hDt hword
    hcells ⟨hc2, hS2⟩) ?_ (by light_time)
  rintro σ' ⟨hc3, hS3⟩
  refine ⟨hc3.1, fun c hc => ?_⟩
  by_cases hcb : c < b
  · exact hc3.2 c hcb
  · have he : c - b < W := by omega
    have := hS3 (c - b) he
    have h2 : out + b + (c - b) = out + c := by omega
    rw [h2] at this
    rw [this, ← hF (c - b) he]
    congr 1; omega

theorem ga_frame (a b c d e f g h i' j' k : ℤ) (l1 l2 : ℕ → ℤ) (p q : ℕ) :
    frame (setLocal (refreshLocals (setLocal (refreshLocals [a, b, c, d, e, f, g, h, i', j', k] l1
      [12, 13, 14, 15, 16]) 11 (p : ℤ)) l2 [13, 14, 15, 16]) 12 (q : ℤ)) =
    frame [a, b, c, d, e, f, g, h, i', j', k, p, q, l2 13, l2 14, l2 15, l2 16] := by
  funext y
  simp only [frame_setLocal, frame_refreshLocals, List.mem_cons, List.not_mem_nil, or_false]
  rcases y with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | y <;> simp [frame]

/-- The final value of the cell with flat index `c`. -/
def gaFin (fI fJ fc : ℕ → ℕ) (Fm : ℕ) (r : ℕ → ℤ) (D d₃ W : ℕ) (c : ℕ) : ℤ :=
  ppGather fI fJ fc Fm r ((c / W) / d₃) ((c / W) % d₃) (c % W) / D

theorem pqLtMul' {a A b B : ℕ} (ha : a < A) (hb : b < B) : a * B + b < A * B :=
  calc a * B + b < a * B + B := by omega
    _ = (a + 1) * B := by ring
    _ ≤ A * B := Nat.mul_le_mul_right _ ha

theorem gaFlat {d₃ W i j e : ℕ} (hW : 1 ≤ W) (hj : j < d₃) (he : e < W) :
    ((i * d₃ + j) * W + e) / W / d₃ = i ∧ ((i * d₃ + j) * W + e) / W % d₃ = j ∧
      ((i * d₃ + j) * W + e) % W = e := by
  have h1 : ((i * d₃ + j) * W + e) / W = i * d₃ + j := by
    apply Nat.div_eq_of_lt_le
    · omega
    · rw [Nat.add_mul (i * d₃ + j) 1 W]; omega
  have h2 : ((i * d₃ + j) * W + e) % W = e := by
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt he]
  have h3 : (i * d₃ + j) / d₃ = i := by
    apply Nat.div_eq_of_lt_le
    · omega
    · rw [Nat.add_mul i 1 d₃]; omega
  have h4 : (i * d₃ + j) % d₃ = j := by
    rw [Nat.mul_comm i d₃, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
  rw [h1, h2, h3, h4]
  exact ⟨rfl, rfl, rfl⟩

theorem ppGather_meets' {lim : Limits} {P : Program} {d p pd : ℕ}
    (hp : P[p]? = some (ppGatherBody pd)) (hdv : P[pd]? = some ppDivBody)
    {μ : ℕ → ℤ} {d₁ d₃ L TI TJ col Fm res rsz out D fr : ℕ} (fI fJ fc : ℕ → ℕ) (Bv Dt : ℕ)
    (hL : 1 ≤ L) (hD : 1 ≤ D) (hFm : 1 ≤ Fm)
    (hI : ∀ i < d₁, μ (TI + i) = fI i) (hJ : ∀ j < d₃, μ (TJ + j) = fJ j)
    (hc : ∀ g < Fm, μ (col + g) = fc g)
    (hfit : ∀ i < d₁, ∀ j < d₃, (fI i + fJ j) * Fm + Fm ≤ rsz)
    (hbv : ∀ y < rsz, |μ (res + y)| ≤ Bv)
    (hdvd : ∀ i < d₁, ∀ j < d₃, ∀ e < 2 * L - 1,
      (D : ℤ) ∣ ppGather fI fJ fc Fm (fun y => μ (res + y)) i j e)
    (hDt : ∀ i < d₁, ∀ j < d₃, ∀ e < 2 * L - 1,
      ppDivTime (ppGather fI fJ fc Fm (fun y => μ (res + y)) i j e).natAbs D ≤ Dt)
    (hword : (((2 * Fm + 2) * Bv + D + 2 : ℕ) : ℤ) ≤ lim.word)
    (hsw : (lim.space : ℤ) ≤ lim.word)
    (hbelow : TI + d₁ ≤ fr ∧ TJ + d₃ ≤ fr ∧ col + Fm ≤ fr ∧ res + rsz ≤ fr ∧
      out + d₁ * d₃ * (2 * L - 1) ≤ fr)
    (hap : Apart out (d₁ * d₃ * (2 * L - 1)) res rsz ∧ Apart out (d₁ * d₃ * (2 * L - 1)) TI d₁ ∧
      Apart out (d₁ * d₃ * (2 * L - 1)) TJ d₃ ∧ Apart out (d₁ * d₃ * (2 * L - 1)) col Fm)
    (hcells : fr + 2 * Nat.size ((2 * Fm + 2) * Bv) + 2 ≤ lim.space) (hd : d < lim.depth) :
    Meets lim P p d [(d₁ : ℤ), d₃, L, TI, TJ, col, Fm, res, out, D, fr] μ
      (ppGatherTime d₁ d₃ L Fm Dt)
      fun _ μ' => (∀ i < d₁, ∀ j < d₃, ∀ e < 2 * L - 1,
          μ' (out + (i * d₃ + j) * (2 * L - 1) + e) =
            ppGather fI fJ fc Fm (fun y => μ (res + y)) i j e / D) ∧
        KeptBut μ μ' fr out (d₁ * d₃ * (2 * L - 1)) := by
  obtain ⟨hTI, hTJ, hcolb, hresb, houtb⟩ := hbelow
  obtain ⟨haps, hapI, hapJ, hapc⟩ := hap
  have hfr : fr + 1 ≤ lim.space := by omega
  set W := 2 * L - 1 with hW
  have hW1 : 1 ≤ W := by omega
  set len := d₁ * d₃ * W with hlen
  set Te := 120 * L + 60 * Fm + 2 * L * (Dt + 40) + 80 with hTe
  set F := gaFin fI fJ fc Fm (fun y => μ (res + y)) D d₃ W with hFdef
  have hword' : ((d₁ : ℤ)) ≤ lim.word := by
    have : (d₁ : ℤ) ≤ lim.space := by exact_mod_cast (by omega : d₁ ≤ lim.space)
    omega
  have hword'' : ((d₃ : ℤ)) ≤ lim.word := by
    have : (d₃ : ℤ) ≤ lim.space := by exact_mod_cast (by omega : d₃ ≤ lim.space)
    omega
  apply Meets.of_body hp
  rw [ppGatherBody_eq]
  have hflat : ∀ i' < d₁, ∀ j' < d₃, ∀ e < W,
      F ((i' * d₃ + j') * W + e) = ppGather fI fJ fc Fm (fun y => μ (res + y)) i' j' e / D := by
    intro i' hi' j' hj' e he
    obtain ⟨h1, h2, h3⟩ := gaFlat (d₃ := d₃) (W := W) (i := i') (j := j') (e := e) hW1 hj' he
    simp only [hFdef, gaFin, h1, h2, h3]
  have hfin : ∀ i' < d₁, ∀ j' < d₃, (i' * d₃ + j') * W + W ≤ len := by
    intro i' hi' j' hj'
    have : i' * d₃ + j' + 1 ≤ d₁ * d₃ := by
      have := pqLtMul' hi' hj'
      omega
    calc (i' * d₃ + j') * W + W = (i' * d₃ + j' + 1) * W := by ring
      _ ≤ d₁ * d₃ * W := Nat.mul_le_mul_right _ this
  refine Ends.forScratch (i := 11) [12, 13, 14, 15, 16]
    (fun i' M => GaCore μ M fr out len F (i' * d₃ * W)) d₁ (d₃ * (Te + 8) + 6)
    ⟨fun _ _ => rfl, fun c hc => absurd hc (by rw [Nat.zero_mul, Nat.zero_mul]; exact Nat.not_lt_zero _)⟩ ?round ?done ?bound (by simp [gaEntryS, Stmt.assigns])
    (by simp) hword' ?hT
  case round =>
    intro i' loc' M hi' hM
    refine Ends.forScratch (i := 12) [13, 14, 15, 16]
      (fun j' M' => GaCore μ M' fr out len F ((i' * d₃ + j') * W)) d₃ Te
      (by simpa using hM) ?round2 ?done2 ?bound2 (by simp [gaEntryS, Stmt.assigns]) (by simp) hword'' ?hT2
    case round2 =>
      intro j' loc'' M' hj' hM'
      rw [ga_frame]
      have := ga_entry (lim := lim) (P := P) (d := d) (μ := μ) (μ' := M') (d₁ := d₁) (d₃ := d₃)
        (L := L) (TI := TI) (TJ := TJ) (col := col) (Fm := Fm) (rs := res) (out := out) (D := D)
        (fr := fr) (i := i') (j := j') (W := W) (b := (i' * d₃ + j') * W) (len := len) (rsz := rsz)
        (pd := pd) (Dt := Dt) (F := F) (c13 := loc'' 13) (c14 := loc'' 14) (c15 := loc'' 15)
        (c16 := loc'' 16) (fI := fI) (fJ := fJ) (fc := fc) (Bv := Bv) hdv hd hsw hfr hW hL rfl
        (hfin i' hi' j' hj') (by omega) hD hFm hi' hj' (hI i' hi') (hJ j' hj') hTI hTJ hapI hapJ hc
        hcolb hapc haps hresb (hfit i' hi' j' hj') hbv (fun e he => hdvd i' hi' j' hj' e he)
        (fun e he => hDt i' hi' j' hj' e he) hword hcells (fun e he => hflat i' hi' j' hj' e he) hM'
      refine this.mono ?_ ?_
      · omega
      · intro σ' h
        have e1 : (i' * d₃ + (j' + 1)) * W = (i' * d₃ + j') * W + W := by ring
        simpa [e1] using h
    case done2 =>
      intro loc'' M' hM'
      have e1 : (i' * d₃ + d₃) * W = (i' + 1) * d₃ * W := by ring
      simpa [e1] using hM'
    case bound2 =>
      intro j' loc'' M' hj' _
      simp [Expr.Gives, Expr.Safe, Expr.val, frame_setLocal, frame_refreshLocals]
    case hT2 =>
      simp only [Expr.cost]
      have : d₃ * (1 + Te + 7) = d₃ * (Te + 8) := by ring
      omega
  case done =>
    intro loc' M hM
    have hM' : GaCore μ M fr out len F (d₁ * d₃ * W) := hM
    refine ⟨fun i' hi' j' hj' e he => ?_, hM'.1⟩
    have hlt : (i' * d₃ + j') * W + e < len := by have := hfin i' hi' j' hj'; omega
    have := hM'.2 _ hlt
    rw [← Nat.add_assoc] at this
    show M (out + (i' * d₃ + j') * W + e) = _
    rw [this, hflat i' hi' j' hj' e he]
  case bound =>
    intro i' loc' M hi' _
    simp [Expr.Gives, Expr.Safe, Expr.val, frame_setLocal, frame_refreshLocals]
  case hT =>
    simp only [Expr.cost, ppGatherTime]
    have h1 : Te + 8 ≤ 60 * (2 * L) + 60 * Fm + 2 * L * (Dt + 40) + 100 := by simp only [hTe]; omega
    have h2 := Nat.mul_le_mul_left d₃ h1
    have h3 : d₃ * (Te + 8) + 14 ≤ d₃ * (60 * (2 * L) + 60 * Fm + 2 * L * (Dt + 40) + 100) + 20 := by omega
    have h4 := Nat.mul_le_mul_left d₁ h3
    have e : d₁ * (1 + (d₃ * (Te + 8) + 6) + 7) = d₁ * (d₃ * (Te + 8) + 14) := by ring
    omega

theorem ppGather_meets_done : stub_pi% @ppGather_meets.stmt := by
  intro lim P d p pd hp hdv μ d₁ d₃ L TI TJ col Fm res rsz out D fr fI fJ fc Bv Dt hL hD hFm hI hJ hc hfit
    hbv hdvd hDt hword hsw hbelow hap hcells hd
  exact ppGather_meets' hp hdv fI fJ fc Bv Dt hL hD hFm hI hJ hc hfit hbv hdvd hDt hword hsw hbelow hap
    hcells hd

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
# PP-N1: one mode transform (`ppMode_meets`)

The cells of `dst` are written in increasing order of `(p·R + r)·Q + q`, so every loop level
keeps the memory equal to `wrote μ dst tgt idx` for the current linear index.
-/

namespace APSPResearch
namespace Modular

open Light ThreeSumApsp

/-- The hypotheses of `ppMode_meets`. -/
structure PpModeH (lim : Limits) (μ : ℕ → ℤ) (Pn Q u src dst : ℕ) (A : PpMat) (Bt Bv : ℕ) :
    Prop where
  hA : Seg μ u A.M
  hAlen : A.M.length = A.R * A.X
  hP : 1 ≤ Pn
  hQ : 1 ≤ Q
  hR : 1 ≤ A.R
  hX : 1 ≤ A.X
  hbt : ∀ r < A.R, ∀ x < A.X, |A.get r x| ≤ Bt
  hbv : ∀ i < Pn * A.X * Q, |μ (src + i)| ≤ Bv
  hword : (((A.X + 1) * Bt * Bv : ℕ) : ℤ) ≤ lim.word
  hsw : (lim.space : ℤ) ≤ lim.word
  hsrc : src + Pn * A.X * Q ≤ lim.space
  htab : u + A.R * A.X ≤ lim.space
  hdst : dst + Pn * A.R * Q ≤ lim.space
  hap1 : Apart src (Pn * A.X * Q) dst (Pn * A.R * Q)
  hap2 : Apart u (A.R * A.X) dst (Pn * A.R * Q)

/-- The cell values. -/
def ppModeTgt (A : PpMat) (Q : ℕ) (μ : ℕ → ℤ) (src : ℕ) (i : ℕ) : ℤ :=
  ppModeOut A Q (fun j => μ (src + j)) i

/-- The partial sum of cell `(p,r,q)` after `j` terms. -/
def ppModePart (A : PpMat) (Q : ℕ) (μ : ℕ → ℤ) (src p r q j : ℕ) : ℤ :=
  ∑ x ∈ Finset.range j, A.get r x * μ (src + (p * A.X + x) * Q + q)

theorem ppModeTgt_eq (A : PpMat) {Q : ℕ} (μ : ℕ → ℤ) (src : ℕ) {p r q : ℕ} (hr : r < A.R)
    (hq : q < Q) :
    ppModeTgt A Q μ src ((p * A.R + r) * Q + q) = ppModePart A Q μ src p r q A.X := by
  have hQ : 0 < Q := by omega
  have e1 : ((p * A.R + r) * Q + q) / Q = p * A.R + r := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hQ, Nat.div_eq_of_lt hq, zero_add]
  have e2 : ((p * A.R + r) * Q + q) % Q = q := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hq]
  have e3 : (p * A.R + r) % A.R = r := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]
  have e4 : (p * A.R + r) / A.R = p := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hr, zero_add]
  unfold ppModeTgt ppModeOut ppModePart
  rw [e1, e2, e3, e4]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Nat.add_assoc]

theorem ppLtMul {a A b B : ℕ} (ha : a < A) (hb : b < B) : a * B + b < A * B :=
  calc a * B + b < a * B + B := by omega
    _ = (a + 1) * B := by ring
    _ ≤ A * B := Nat.mul_le_mul_right _ ha

section
variable {lim : Limits} {P : Program} {d : ℕ} {μ : ℕ → ℤ} {Pn Q u src dst : ℕ} {A : PpMat}
  {Bt Bv : ℕ}

theorem PpModeH.tab (H : PpModeH lim μ Pn Q u src dst A Bt Bv) {r x : ℕ} (hr : r < A.R)
    (hx : x < A.X) : μ (u + r * A.X + x) = A.get r x := by
  have hi : r * A.X + x < A.M.length := by rw [H.hAlen]; exact ppLtMul hr hx
  rw [Nat.add_assoc, H.hA.getD hi 0]
  unfold PpMat.get
  rw [if_pos ⟨hr, hx⟩]

/-- **The cell:** accumulator loop and store. -/
theorem ppMode_cell (H : PpModeH lim μ Pn Q u src dst A Bt Bv) {p r q : ℕ} (hp : p < Pn)
    (hr : r < A.R) (hq : q < Q) (a₁₀ a₁₁ : ℤ) :
    Ends lim P d (.set 11 (k 0) ;;
      (Stmt.for 10 (v 1)
        (.set 11 (v 11 +' M (v 4 +' v 8 *' v 1 +' v 10) *'
          M (v 5 +' (v 7 *' v 1 +' v 10) *' v 2 +' v 9))) ;;
       .store (v 6 +' (v 7 *' v 3 +' v 8) *' v 2 +' v 9) (v 11)))
      ⟨frame [(Pn : ℤ), A.X, Q, A.R, u, src, dst, p, r, q, a₁₀, a₁₁],
        wrote μ dst (ppModeTgt A Q μ src) ((p * A.R + r) * Q + q)⟩
      (32 * A.X + 21)
      (fun σ' => σ'.mem = wrote μ dst (ppModeTgt A Q μ src) ((p * A.R + r) * Q + q + 1)) := by
  set idx := (p * A.R + r) * Q + q with hidx
  set M' := wrote μ dst (ppModeTgt A Q μ src) idx
  have hRQ : idx < Pn * A.R * Q := by
    have : p * A.R + r < Pn * A.R := ppLtMul hp hr
    calc idx < (p * A.R + r) * Q + Q := by omega
      _ = (p * A.R + r + 1) * Q := by ring
      _ ≤ Pn * A.R * Q := Nat.mul_le_mul_right _ (by omega)
  have hword := H.hword
  have hsw := H.hsw
  have hW0 : (0 : ℤ) ≤ lim.word := le_trans (by positivity) hword
  -- reads of the table and of `src` are unchanged by the writes
  have hreadU : ∀ x < A.X, M' (u + r * A.X + x) = A.get r x := by
    intro x hx
    have hrx : r * A.X + x < A.R * A.X :=
      calc r * A.X + x < r * A.X + A.X := by omega
        _ = (r + 1) * A.X := by ring
        _ ≤ A.R * A.X := Nat.mul_le_mul_right _ hr
    simp only [M']
    rw [wrote_rest (by have := H.hap2; unfold Outside Apart at *; omega), H.tab hr hx]
  have hsrcI : ∀ x < A.X, (p * A.X + x) * Q + q < Pn * A.X * Q := by
    intro x hx
    have : p * A.X + x < Pn * A.X := ppLtMul hp hx
    calc (p * A.X + x) * Q + q < (p * A.X + x) * Q + Q := by omega
      _ = (p * A.X + x + 1) * Q := by ring
      _ ≤ Pn * A.X * Q := Nat.mul_le_mul_right _ (by omega)
  have hreadS : ∀ x < A.X, M' (src + (p * A.X + x) * Q + q) = μ (src + (p * A.X + x) * Q + q) := by
    intro x hx
    have := hsrcI x hx
    simp only [M']
    rw [wrote_rest]
    have := H.hap1; unfold Outside Apart at *; omega
  -- bounds
  have hterm : ∀ x < A.X, |A.get r x * μ (src + (p * A.X + x) * Q + q)| ≤ (Bt : ℤ) * Bv := by
    intro x hx
    rw [abs_mul]
    have h1 := H.hbt r hr x hx
    have h2 : |μ (src + (p * A.X + x) * Q + q)| ≤ Bv := by
      have := H.hbv _ (hsrcI x hx); rwa [← Nat.add_assoc] at this
    exact mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
  have hpart : ∀ j ≤ A.X, |ppModePart A Q μ src p r q j| ≤ (j : ℤ) * (Bt * Bv) := by
    intro j hj
    induction j with
    | zero => simp [ppModePart]
    | succ j ih =>
      unfold ppModePart
      rw [Finset.sum_range_succ]
      have := ih (by omega)
      unfold ppModePart at this
      have := hterm j (by omega)
      calc _ ≤ |∑ x ∈ Finset.range j, A.get r x * μ (src + (p * A.X + x) * Q + q)| +
            |A.get r j * μ (src + (p * A.X + j) * Q + q)| := abs_add_le _ _
        _ ≤ (j : ℤ) * (Bt * Bv) + Bt * Bv := by linarith
        _ = ((j + 1 : ℕ) : ℤ) * (Bt * Bv) := by push_cast; ring
  have hXBB : ((A.X : ℤ) + 1) * (Bt * Bv) ≤ lim.word := by
    have := hword; push_cast at this; linarith [this]
  have hBB0 : (0 : ℤ) ≤ Bt * Bv := by positivity
  have hXw : (A.X : ℤ) ≤ lim.word := by
    have := H.htab; have := H.hR
    have : A.X ≤ A.R * A.X := Nat.le_mul_of_pos_left _ (by omega)
    have : (A.X : ℤ) ≤ lim.space := by exact_mod_cast (by omega : A.X ≤ lim.space)
    linarith
  refine Ends.setToThen 0 ?_ (by light_side) (by light_time)
  simp only [setLocal]
  refine Ends.next (A.X * 32 + 6) (Ends.for (fun j σ => σ =
      ⟨frame [(Pn : ℤ), A.X, Q, A.R, u, src, dst, p, r, q, j, ppModePart A Q μ src p r q j], M'⟩)
      A.X 24 ?start ?round ?done ?bound hXw (by light_time)) (by light_time)
  case start =>
    simp only [update_frame_setLocal, setLocal, ppModePart, Finset.range_zero, Finset.sum_empty,
      Nat.cast_zero]
  case bound =>
    rintro j σ hj - rfl
    exact ⟨by simp, by simp⟩
  case round =>
    rintro j σ hj - rfl
    have hu := hreadU j hj
    have hs := hreadS j hj
    have ht := hterm j hj
    have hpj := hpart j hj.le
    have hpj1 := hpart (j + 1) hj
    have hsucc : ppModePart A Q μ src p r q (j + 1) =
        ppModePart A Q μ src p r q j + A.get r j * μ (src + (p * A.X + j) * Q + q) := by
      unfold ppModePart; rw [Finset.sum_range_succ]
    have hjX : (j : ℤ) + 1 ≤ A.X := by exact_mod_cast hj
    have hpj1w : |ppModePart A Q μ src p r q (j + 1)| ≤ lim.word := by
      have : ((j + 1 : ℕ) : ℤ) * (Bt * Bv) ≤ (A.X + 1) * (Bt * Bv) :=
        mul_le_mul_of_nonneg_right (by push_cast; omega) hBB0
      linarith
    have htw : |A.get r j * μ (src + (p * A.X + j) * Q + q)| ≤ lim.word := by
      have : (Bt : ℤ) * Bv ≤ (A.X + 1) * (Bt * Bv) :=
        le_mul_of_one_le_left hBB0 (by omega)
      linarith
    refine Ends.setTo (ppModePart A Q μ src p r q (j + 1)) ?_ ?_ (by light_time)
    · refine ⟨by simp, ?_⟩
      simp only [update_frame_setLocal, setLocal]
      push_cast
      rfl
    · have a1 : ((u : ℤ) + (r : ℤ) * (A.X : ℤ) + (j : ℤ)).toNat = u + r * A.X + j := by
        rw [show ((u : ℤ) + r * A.X + j) = ((u + r * A.X + j : ℕ) : ℤ) by push_cast; ring]
        exact Int.toNat_natCast _
      have a2 : ((src : ℤ) + ((p : ℤ) * (A.X : ℤ) + (j : ℤ)) * (Q : ℤ) + (q : ℤ)).toNat =
          src + (p * A.X + j) * Q + q := by
        rw [show ((src : ℤ) + (p * A.X + j) * Q + q) = ((src + (p * A.X + j) * Q + q : ℕ) : ℤ) by
          push_cast; ring]
        exact Int.toNat_natCast _
      simp only [Expr.Gives, Expr.Safe, Expr.val, frame, Op.eval, Limits.Addr]
      simp only [List.getD_cons_succ, List.getD_cons_zero, a1, a2, hu, hs]
      have key : ∀ z : ℤ, 0 ≤ z → z < lim.space → |z| ≤ lim.word := fun z h0 h1 =>
        abs_le.2 ⟨by omega, by omega⟩
      have n1 : r * A.X + j < A.R * A.X :=
        calc r * A.X + j < r * A.X + A.X := by omega
          _ = (r + 1) * A.X := by ring
          _ ≤ A.R * A.X := Nat.mul_le_mul_right _ hr
      have n2 := H.htab
      have n3 := hsrcI j hj
      have n4 := H.hsrc
      have n5 : p * A.X + j ≤ (p * A.X + j) * Q := Nat.le_mul_of_pos_right _ (by have := H.hQ; omega)
      have z1 : (r : ℤ) * A.X + j < A.R * A.X := by exact_mod_cast n1
      have z2 : (u : ℤ) + A.R * A.X ≤ lim.space := by exact_mod_cast n2
      have z3 : ((p : ℤ) * A.X + j) * Q + q < Pn * A.X * Q := by exact_mod_cast n3
      have z4 : (src : ℤ) + Pn * A.X * Q ≤ lim.space := by exact_mod_cast n4
      have z5 : (p : ℤ) * A.X + j ≤ (p * A.X + j) * Q := by exact_mod_cast n5
      have z6 : (0 : ℤ) ≤ r * A.X := by positivity
      have z7 : (0 : ℤ) ≤ p * A.X := by positivity
      have hpj1w' : |ppModePart A Q μ src p r q j + A.get r j * μ (src + (p * A.X + j) * Q + q)| ≤
          lim.word := hsucc ▸ hpj1w
      simp only [true_and, key _ z6 (by omega), key ((u : ℤ) + r * A.X) (by omega) (by omega),
        key ((u : ℤ) + r * A.X + j) (by omega) (by omega), key _ z7 (by omega),
        key ((p : ℤ) * A.X + j) (by omega) (by omega),
        key (((p : ℤ) * A.X + j) * Q) (by positivity) (by omega),
        key ((src : ℤ) + ((p : ℤ) * A.X + j) * Q) (by positivity) (by omega),
        key ((src : ℤ) + ((p : ℤ) * A.X + j) * Q + q) (by positivity) (by omega),
        htw, hpj1w', hsucc]
      exact ⟨⟨⟨⟨by positivity, by omega⟩, ⟨by positivity, by omega⟩, trivial⟩, trivial⟩, trivial⟩
  case done =>
    rintro σ - rfl
    have a3 : ((dst : ℤ) + ((p : ℤ) * A.R + r) * Q + q).toNat = dst + idx := by
      rw [show ((dst : ℤ) + (p * A.R + r) * Q + q) = ((dst + idx : ℕ) : ℤ) by
        simp only [hidx]; push_cast; ring]
      exact Int.toNat_natCast _
    have n1 := H.hdst
    have z1 : (dst : ℤ) + ((p : ℤ) * A.R + r) * Q + q < lim.space := by
      have : dst + idx < lim.space := by
        have : idx < Pn * A.R * Q := hRQ
        omega
      rw [show ((dst : ℤ) + (p * A.R + r) * Q + q) = ((dst + idx : ℕ) : ℤ) by
        simp only [hidx]; push_cast; ring]
      exact_mod_cast this
    have z2 : (0 : ℤ) ≤ ((p : ℤ) * A.R + r) * Q := by positivity
    have z3 : (0 : ℤ) ≤ (p : ℤ) * A.R := by positivity
    have z4 : (p : ℤ) * A.R + r ≤ ((p : ℤ) * A.R + r) * Q := by
      have : (1 : ℤ) ≤ Q := by exact_mod_cast H.hQ
      nlinarith
    have hval := ppModeTgt_eq A μ src (p := p) hr hq
    have hpw : |ppModePart A Q μ src p r q A.X| ≤ lim.word := by
      have := hpart A.X le_rfl
      linarith
    refine Ends.storeLast ?_ ?_ (by light_time)
    · simp only [Expr.val, frame, Op.eval, List.getD_cons_succ, List.getD_cons_zero, a3]
      rw [← hval, ← hidx, ← wrote_succ]
    · simp only [Expr.Safe, Expr.val, frame, Op.eval, List.getD_cons_succ, List.getD_cons_zero,
        Limits.Addr, true_and, hpw]
      refine ⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_, ?_⟩ <;>
        first | (rw [abs_le]; constructor <;> omega) | omega | positivity


theorem ppMode_frame (l : List ℤ) (Pn X Q R u src dst p r q : ℤ)
    (hl : l = [Pn, X, Q, R, u, src, dst]) (l1 l2 l3 : ℕ → ℤ) :
    frame (setLocal (refreshLocals (setLocal (refreshLocals (setLocal (refreshLocals l l1
      [8, 9, 10, 11]) 7 p) l2 [9, 10, 11]) 8 r) l3 [10, 11]) 9 q) =
      frame [Pn, X, Q, R, u, src, dst, p, r, q, l3 10, l3 11] := by
  subst hl
  funext y
  simp only [frame_setLocal, frame_refreshLocals, List.mem_cons, List.not_mem_nil, or_false]
  rcases y with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | y <;> simp [frame]

theorem ppMode_meets_done : stub_pi% @ppMode_meets.stmt := by
  intro lim P d pe hp μ Pn Q u src dst A Bt Bv hA hAlen hP hQ hR hX hbt hbv hword hsw hsrc htab
    hdst hap1 hap2
  have H : PpModeH lim μ Pn Q u src dst A Bt Bv :=
    ⟨hA, hAlen, hP, hQ, hR, hX, hbt, hbv, hword, hsw, hsrc, htab, hdst, hap1, hap2⟩
  set tgt := ppModeTgt A Q μ src
  have hXs : A.X ≤ lim.space := by
    have : A.X ≤ A.R * A.X := Nat.le_mul_of_pos_left _ (by omega)
    omega
  have hRs : A.R ≤ lim.space := by
    have : A.R ≤ A.R * A.X := Nat.le_mul_of_pos_right _ (by omega)
    omega
  have hPRQ : Pn ≤ Pn * A.R * Q ∧ Q ≤ Pn * A.R * Q := by
    constructor
    · calc Pn = Pn * 1 * 1 := by ring
        _ ≤ Pn * A.R * Q := Nat.mul_le_mul (Nat.mul_le_mul_left _ hR) hQ
    · calc Q = 1 * 1 * Q := by ring
        _ ≤ Pn * A.R * Q := Nat.mul_le_mul_right _ (Nat.mul_le_mul hP hR)
  have hPs : Pn ≤ lim.space := by omega
  have hQs : Q ≤ lim.space := by omega
  apply Meets.of_body hp
  unfold ppModeBody
  refine Ends.forScratch [8, 9, 10, 11] (fun p' M' => M' = wrote μ dst tgt (p' * A.R * Q)) Pn
    (A.R * (Q * (32 * A.X + 29) + 14) + 6)
    (funext fun a => (wrote_rest (by unfold Outside; omega)).symm) ?_ ?_ (by intros; light_side)
    (by simp) (by simp) (by omega) ?_
  · intro p' l1 M1 hp' hM1
    refine Ends.forScratch [9, 10, 11] (fun r' M' => M' = wrote μ dst tgt ((p' * A.R + r') * Q)) A.R
      (Q * (32 * A.X + 29) + 6) (by rw [hM1]; ring_nf) ?_ ?_ (by intros; light_side)
      (by simp) (by simp) (by omega) (by light_time)
    · intro r' l2 M2 hr' hM2
      refine Ends.forScratch [10, 11]
        (fun q' M' => M' = wrote μ dst tgt ((p' * A.R + r') * Q + q')) Q
        (32 * A.X + 21) (by rw [hM2]; ring_nf) ?_ ?_ (by intros; light_side)
        (by simp) (by simp) (by omega) (by light_time)
      · intro q' l3 M3 hq' hM3
        rw [ppMode_frame _ _ _ _ _ _ _ _ _ _ _ rfl, hM3]
        exact ppMode_cell H hp' hr' hq' _ _
      · intro l3 M3 hM3
        rw [hM3]; congr 1; ring_nf
    · intro l2 M2 hM2
      rw [hM2]; congr 1; ring_nf
  · intro l1 M1 hM1
    subst hM1
    refine ⟨fun i hi => ?_, sameOutside_wrote le_rfl⟩
    show wrote μ dst tgt (Pn * A.R * Q) (dst + i) = _
    rw [wrote_done hi]; rfl
  · unfold ppModeTime
    simp only [Expr.cost]
    have h1 : 32 * A.X + 29 ≤ 40 * A.X + 60 := by omega
    have h2 := Nat.mul_le_mul_left Q h1
    have h3 := Nat.mul_le_mul_left A.R (show Q * (32 * A.X + 29) + 14 ≤ Q * (40 * A.X + 60) + 20
      by omega)
    have h4 := Nat.mul_le_mul_left Pn (show A.R * (Q * (32 * A.X + 29) + 14) + 14 ≤
      A.R * (Q * (40 * A.X + 60) + 20) + 20 by omega)
    have h5 : Pn * (1 + (A.R * (Q * (32 * A.X + 29) + 14) + 6) + 7) =
      Pn * (A.R * (Q * (32 * A.X + 29) + 14) + 14) := by ring
    omega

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
# PP-N2 helpers: descriptor arrays and stage sizes
-/

namespace APSPResearch
namespace Modular

open Light ThreeSumApsp

theorem ppDesc_length : ∀ (As : List PpMat) (us : List ℕ), us.length = As.length →
    (ppDesc As us).length = 3 * As.length
  | [], [], _ => rfl
  | A :: As, u :: us, h => by
    have := ppDesc_length As us (by simpa using h)
    simp only [ppDesc, List.cons_append, List.nil_append, List.length_cons, this]
    omega
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

theorem ppDesc_get : ∀ (As : List PpMat) (us : List ℕ), us.length = As.length →
    ∀ l (h : l < As.length) (h' : l < us.length),
      (ppDesc As us).getD (3 * l) 0 = As[l].X ∧ (ppDesc As us).getD (3 * l + 1) 0 = As[l].R ∧
        (ppDesc As us).getD (3 * l + 2) 0 = us[l]
  | [], [], _, l, h, _ => by simp at h
  | [], _ :: _, h, _, _, _ => by simp at h
  | _ :: _, [], h, _, _, _ => by simp at h
  | A :: As, u :: us, hlen, 0, _, _ => by simp [ppDesc]
  | A :: As, u :: us, hlen, l + 1, h, h' => by
    have ih := ppDesc_get As us (by simpa using hlen) l (by simpa using h) (by simpa using h')
    have e : ∀ c, (ppDesc (A :: As) (u :: us)).getD (3 * (l + 1) + c) 0 =
        (ppDesc As us).getD (3 * l + c) 0 := by
      intro c
      simp only [ppDesc, List.cons_append, List.nil_append]
      rw [show 3 * (l + 1) + c = (3 * l + c) + 3 by ring]
      simp
    have e0 := e 0
    simp only [Nat.add_zero] at e0
    refine ⟨?_, ?_, ?_⟩
    · rw [e0]; simpa using ih.1
    · rw [e 1]; simpa using ih.2.1
    · rw [e 2]; simpa using ih.2.2

theorem ppDesc_mem {μ : ℕ → ℤ} {As : List PpMat} {us : List ℕ} {desc : ℕ}
    (hdesc : Seg μ desc (ppDesc As us)) (hus : us.length = As.length) {l : ℕ}
    (hl : l < As.length) :
    μ (desc + 3 * l) = As[l].X ∧ μ (desc + 3 * l + 1) = As[l].R ∧
      μ (desc + 3 * l + 2) = (us[l]'(by omega) : ℕ) := by
  have hlen := ppDesc_length As us hus
  have g := ppDesc_get As us hus l hl (by omega)
  refine ⟨?_, ?_, ?_⟩
  · rw [hdesc.getD (by omega) 0, g.1]
  · rw [Nat.add_assoc, hdesc.getD (by omega) 0, g.2.1]
  · rw [Nat.add_assoc, hdesc.getD (by omega) 0, g.2.2]

theorem ppLtMul' {a A b B : ℕ} (ha : a < A) (hb : b < B) : a * B + b < A * B :=
  calc a * B + b < a * B + B := by omega
    _ = (a + 1) * B := by ring
    _ ≤ A * B := Nat.mul_le_mul_right _ ha

theorem ppModeOut_congr (A : PpMat) {Q Pn : ℕ} (hQ : 1 ≤ Q) (hR : 1 ≤ A.R) {v w : ℕ → ℤ}
    (h : ∀ y < Pn * A.X * Q, v y = w y) {i : ℕ} (hi : i < Pn * A.R * Q) :
    ppModeOut A Q v i = ppModeOut A Q w i := by
  unfold ppModeOut
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [h]
  have h1 : i / Q < Pn * A.R := (Nat.div_lt_iff_lt_mul (by omega)).2 hi
  have h2 : i / Q / A.R < Pn := (Nat.div_lt_iff_lt_mul (by omega)).2 h1
  have h3 := ppLtMul' h2 (Finset.mem_range.1 hx)
  exact ppLtMul' h3 (Nat.mod_lt _ (by omega))

section sizes
variable {As : List PpMat} {j : ℕ}

theorem ppRs_take_succ (hj : j < As.length) :
    ppRs (As.take (j + 1)) = ppRs (As.take j) * As[j].R := by
  rw [List.take_succ_eq_append_getElem hj, ppRs_append]
  simp

theorem ppXs_drop_eq (hj : j < As.length) :
    ppXs (As.drop j) = As[j].X * ppXs (As.drop (j + 1)) := by
  rw [List.drop_eq_getElem_cons hj, ppXs_cons]

theorem ppStageSize_in (hj : j < As.length) :
    ppRs (As.take j) * As[j].X * ppXs (As.drop (j + 1)) = ppStageSize As j := by
  unfold ppStageSize
  rw [ppXs_drop_eq hj]; ring

theorem ppStageSize_out (hj : j < As.length) :
    ppRs (As.take j) * As[j].R * ppXs (As.drop (j + 1)) = ppStageSize As (j + 1) := by
  unfold ppStageSize
  rw [ppRs_take_succ hj]

theorem ppStageSize_zero : ppStageSize As 0 = ppXs As := by simp [ppStageSize]

theorem ppStageSize_length : ppStageSize As As.length = ppRs As := by simp [ppStageSize]

theorem ppXs_drop_le (hpos : ∀ A ∈ As, 1 ≤ A.R ∧ 1 ≤ A.X) :
    ppXs (As.drop j) ≤ ppStageSize As j := by
  unfold ppStageSize
  exact Nat.le_mul_of_pos_left _ (ppRs_pos _ fun A hA => hpos A (List.mem_of_mem_take hA))

theorem ppRs_take_pos (hpos : ∀ A ∈ As, 1 ≤ A.R ∧ 1 ≤ A.X) : 0 < ppRs (As.take j) :=
  ppRs_pos _ fun A hA => hpos A (List.mem_of_mem_take hA)

theorem ppXs_drop_pos (hpos : ∀ A ∈ As, 1 ≤ A.R ∧ 1 ≤ A.X) : 0 < ppXs (As.drop j) :=
  ppXs_pos _ fun A hA => hpos A (List.mem_of_mem_drop hA)

end sizes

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
# PP-N2: a counting loop with a round-dependent time bound
-/

namespace APSPResearch
namespace Modular

open Light ThreeSumApsp

section
variable {lim : Limits} {P : Program} {d : ℕ}

/-- Loops in which round `j` costs at most `b j`. -/
theorem Ends.forVar {σ : State} {i : ℕ} {hi : Expr} {body : Stmt} {T : ℕ} {Q : State → Prop}
    (I : ℕ → State → Prop) (n : ℕ) (b : ℕ → ℕ)
    (start : I 0 { σ with loc := Function.update σ.loc i 0 })
    (round : ∀ (j : ℕ) (σ : State), j < n → σ.loc i = j → I j σ →
      Ends lim P d body σ (b j) fun σ' =>
        σ'.loc i = j ∧ I (j + 1) { σ' with loc := Function.update σ'.loc i ((j : ℤ) + 1) })
    (done : ∀ σ : State, σ.loc i = n → I n σ → Q σ)
    (bound : ∀ (j : ℕ) (σ : State), j ≤ n → σ.loc i = j → I j σ →
      hi.Safe lim σ ∧ hi.val σ = n)
    (hn : (n : ℤ) ≤ lim.word)
    (hT : ∑ j ∈ Finset.range n, (hi.cost + b j + 7) + hi.cost + 5 ≤ T) :
    Ends lim P d (Stmt.for i hi body) σ T Q := by
  have h0 : (0 : ℤ) ≤ lim.word := le_trans (Int.natCast_nonneg n) hn
  refine Ends.seq 2 (∑ j ∈ Finset.range n, (hi.cost + b j + 7) + hi.cost + 3)
    (Ends.set (by simpa using h0) (by simp) ?_) (by omega)
  refine (Ends.while (fun j σ => σ.loc i = j ∧ I j σ) n (fun j => b j + 4)
    ⟨by simp, by simpa using start⟩ ?_ ?_).mono ?_ (fun _ h => h)
  · rintro j σ hj ⟨hc, hI⟩
    obtain ⟨hs, hv⟩ := bound j σ hj.le hc hI
    refine ⟨⟨trivial, hs⟩, ?_, Ends.seq (b j) 4 ((round j σ hj hc hI).mono le_rfl ?_) le_rfl⟩
    · change σ.loc i < hi.val σ
      rw [hc, hv]
      exact_mod_cast hj
    · rintro σ' ⟨hc', hI'⟩
      have hval : (v i +' k 1).val σ' = (j : ℤ) + 1 := by simp [hc']
      have hj' : (j : ℤ) + 1 ≤ n := by exact_mod_cast hj
      refine Ends.set ⟨trivial, ?_, ?_⟩ (by simp) ⟨?_, ?_⟩
      · change ((1 : ℕ) : ℤ) ≤ lim.word
        push_cast
        omega
      · change |(v i +' k 1).val σ'| ≤ lim.word
        rw [hval, abs_of_nonneg (by omega)]
        omega
      · simp [hc']
      · rw [hval]
        exact hI'
  · rintro σ ⟨hc, hI⟩
    obtain ⟨hs, hv⟩ := bound n σ le_rfl hc hI
    refine ⟨⟨trivial, hs⟩, ?_, done σ hc hI⟩
    change ¬ σ.loc i < hi.val σ
    rw [hc, hv]
    exact lt_irrefl _
  · have : ∑ j ∈ Finset.range n, ((v i <' hi).cost + 1 + (b j + 4)) =
        ∑ j ∈ Finset.range n, (hi.cost + b j + 7) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Cond.cost, Expr.cost]; omega
    rw [this]
    simp only [Cond.cost, Expr.cost]
    omega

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
# PP-N2: the suffix-product table
-/

namespace APSPResearch
namespace Modular

open Light ThreeSumApsp

macro "kr_unf" : tactic => `(tactic| simp only [Expr.Gives, Expr.Safe, Expr.val, frame, setLocal,
  refreshLocals, Op.eval, List.getD_cons_succ, List.getD_cons_zero, Limits.Addr, Nat.cast_ofNat,
  Nat.cast_one, Nat.cast_zero])

macro "kr_close" : tactic => `(tactic| (and_intros <;> first | trivial | rfl | omega |
  (simp only [abs_le]; push_cast; and_intros <;> omega)))

section
variable {lim : Limits} {P : Program} {d : ℕ}

theorem ppXs_drop_le_S {As : List PpMat} {S j : ℕ} (hpos : ∀ A ∈ As, 1 ≤ A.R ∧ 1 ≤ A.X)
    (hS : ∀ j ≤ As.length, ppStageSize As j ≤ S) (hj : j ≤ As.length) :
    ppXs (As.drop j) ≤ S := le_trans (ppXs_drop_le hpos) (hS j hj)

/-- The suffix-product loop, started after the first store. -/
theorem kr_tabloop {μ : ℕ → ℤ} {As : List PpMat} {us : List ℕ} {desc src dst S fr : ℕ}
    (hdesc : Seg μ desc (ppDesc As us)) (hus : us.length = As.length)
    (hpos : ∀ A ∈ As, 1 ≤ A.R ∧ 1 ≤ A.X)
    (hS : ∀ j ≤ As.length, ppStageSize As j ≤ S)
    (hsw : (lim.space : ℤ) ≤ lim.word)
    (hdescb : desc + 3 * As.length ≤ fr)
    (hcells : fr + As.length + 1 + 2 * S ≤ lim.space) {M0 : ℕ → ℤ}
    (h0 : SameOn (Outside fr (As.length + 1)) μ M0) (h0' : M0 (fr + As.length) = 1) :
    Ends lim P d (Stmt.for 6 (v 0)
      (.store (v 5 +' (v 0 -' k 1 -' v 6))
        (M (v 1 +' k 3 *' (v 0 -' k 1 -' v 6)) *' M (v 5 +' (v 0 -' v 6)))))
      ⟨frame [(As.length : ℤ), desc, src, dst, S, fr], M0⟩ (33 * As.length + 6)
      (fun σ' => ∃ M1, σ' = ⟨frame [(As.length : ℤ), desc, src, dst, S, fr, As.length], M1⟩ ∧
        SameOn (Outside fr (As.length + 1)) μ M1 ∧ ∀ j ≤ As.length, M1 (fr + j) = ppXs (As.drop j)) := by
  set nl := As.length with hnl
  have hnw : (nl : ℤ) ≤ lim.word := by
    have : (nl : ℤ) ≤ lim.space := by exact_mod_cast (by omega : nl ≤ lim.space)
    omega
  have hS' : S ≤ lim.space := by omega
  refine Ends.forScratch (i := 6) [] (fun t M => SameOn (Outside fr (nl + 1)) μ M ∧
      ∀ j, nl - t ≤ j → j ≤ nl → M (fr + j) = ppXs (As.drop j)) nl 25
    ⟨h0, fun j hj hj' => ?_⟩ ?round ?done ?bound (by simp [Stmt.assigns]) (by simp) hnw
    (by simp only [Expr.cost]; omega)
  · have : j = nl := by omega
    subst this
    rw [h0', hnl, List.drop_length]; rfl
  case round =>
    intro t loc' M ht ⟨hM, hT⟩
    simp only [refreshLocals]
    set j := nl - 1 - t with hj
    have hjl : j < As.length := by omega
    have hd := ppDesc_mem hdesc hus hjl
    have hdM : M (desc + 3 * j) = As[j].X := by
      rw [hM _ (Or.inl (by omega))]; exact hd.1
    have hsx : M (fr + (j + 1)) = ppXs (As.drop (j + 1)) := hT (j + 1) (by omega) (by omega)
    have hnew : (As[j].X : ℤ) * ppXs (As.drop (j + 1)) = ppXs (As.drop j) := by
      rw [ppXs_drop_eq hjl]; push_cast; ring
    have hle := ppXs_drop_le_S hpos hS (j := j) (by omega)
    have hle1 := ppXs_drop_le_S hpos hS (j := j + 1) (by omega)
    have a1 : ((desc : ℤ) + 3 * ((nl : ℤ) - 1 - t)).toNat = desc + 3 * j := by omega
    have a2 : ((fr : ℤ) + ((nl : ℤ) - t)).toNat = fr + (j + 1) := by omega
    have hxpos : (0 : ℤ) ≤ ppXs (As.drop j) := by positivity
    refine Ends.storeTo (fr + j) (ppXs (As.drop j) : ℤ) ⟨?_, fun c hc hc' => ?_⟩ ?_ (by light_time)
    · intro c hc
      dsimp only
      rw [Function.update_of_ne (by omega)]
      exact hM c hc
    · dsimp only
      by_cases h : c = j
      · rw [h, Function.update_self]
      · rw [Function.update_of_ne (by omega)]
        exact hT c (by omega) hc'
    · kr_unf
      simp only [a1, a2, hdM, hsx, hnew]
      have : (S : ℤ) ≤ lim.word := by omega
      have : ((ppXs (As.drop j) : ℕ) : ℤ) ≤ S := by exact_mod_cast hle
      have : fr < lim.space := by omega
      have : (fr : ℤ) + 1 ≤ lim.space := by exact_mod_cast this
      kr_close
  case done =>
    intro loc' M ⟨hM, hT⟩
    exact ⟨M, by simp, hM, fun j hj => hT j (by omega) hj⟩
  case bound =>
    intros
    simp [Expr.Gives, Expr.Safe, Expr.val, frame, setLocal, refreshLocals]


end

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
# PP-N2: one level of the main loop
-/

namespace APSPResearch
namespace Modular

open Light ThreeSumApsp

/-- The two ping-pong buffers. -/
def kBuf (B1 S j : ℕ) : ℕ := if j % 2 = 0 then B1 else B1 + S

/-- The buffer holding the stage-`j` data. -/
def kCur (src B1 S j : ℕ) : ℕ := if j = 0 then src else kBuf B1 S (j - 1)

theorem kCur_succ (src B1 S j : ℕ) : kCur src B1 S (j + 1) = kBuf B1 S j := by simp [kCur]

theorem kBuf_add2 (B1 S j : ℕ) : kBuf B1 S (j + 2) = kBuf B1 S j := by
  unfold kBuf; rw [Nat.add_mod_right]

theorem kBuf_ge (B1 S j : ℕ) : B1 ≤ kBuf B1 S j := by unfold kBuf; split_ifs <;> omega
theorem kBuf_le (B1 S j : ℕ) : kBuf B1 S j + S ≤ B1 + 2 * S := by unfold kBuf; split_ifs <;> omega
theorem kBuf_apart (B1 S j : ℕ) : kBuf B1 S j + S ≤ kBuf B1 S (j + 1) ∨
    kBuf B1 S (j + 1) + S ≤ kBuf B1 S j := by
  unfold kBuf; split_ifs <;> omega

/-- All hypotheses of `ppKron_meets` that concern the data. -/
structure KrH (lim : Limits) (μ : ℕ → ℤ) (As : List PpMat) (us : List ℕ)
    (desc src dst S fr Bt Bv : ℕ) : Prop where
  hdesc : Seg μ desc (ppDesc As us)
  htab : PpTables μ As us
  hpos : ∀ A ∈ As, 1 ≤ A.R ∧ 1 ≤ A.X
  hS : ∀ j ≤ As.length, ppStageSize As j ≤ S
  hbt : ∀ A ∈ As, ∀ r < A.R, ∀ x < A.X, |A.get r x| ≤ Bt
  hbv : ∀ j ≤ As.length, ∀ i < ppStageSize As j, |ppStage As j (fun y => μ (src + y)) i| ≤ Bv
  hword : ∀ A ∈ As, (((A.X + 1) * Bt * Bv : ℕ) : ℤ) ≤ lim.word
  hsw : (lim.space : ℤ) ≤ lim.word
  hdescb : desc + 3 * As.length ≤ fr
  htabb : ∀ l (h : l < As.length) (h' : l < us.length), us[l] + As[l].R * As[l].X ≤ fr
  hsrc : src + ppXs As ≤ fr
  hdst : dst + ppRs As ≤ fr
  hap : Apart src (ppXs As) dst (ppRs As)
  hcells : fr + As.length + 1 + 2 * S ≤ lim.space

/-- The memory invariant of the level loop. -/
def KrInv (μ M : ℕ → ℤ) (As : List PpMat) (src fr S j : ℕ) : Prop :=
  (∀ c < fr, M c = μ c) ∧ (∀ c ≤ As.length, M (fr + c) = ppXs (As.drop c)) ∧
    ∀ i < ppStageSize As j,
      M (kCur src (fr + As.length + 1) S j + i) = ppStage As j (fun y => μ (src + y)) i

/-- The locals of the level loop: counter `c6`, level `lev`. -/
def kM (As : List PpMat) (desc src dst S fr c6 lev : ℕ) (c12 c13 : ℤ) : List ℤ :=
  [(As.length : ℤ), desc, src, dst, S, fr, c6, (kCur src (fr + As.length + 1) S lev : ℕ),
    (ppRs (As.take lev) : ℕ), 0, (kBuf (fr + As.length + 1) S lev : ℕ),
    (kBuf (fr + As.length + 1) S (lev + 1) : ℕ), c12, c13]

/-- The body of one level. -/
def krBody (pm : ℕ) : Stmt :=
  .call pm [v 8, M (v 1 +' k 3 *' v 6), M (v 5 +' v 6 +' k 1), M (v 1 +' k 3 *' v 6 +' k 1),
        M (v 1 +' k 3 *' v 6 +' k 2), v 7, v 10] 13 ;;
     .set 8 (v 8 *' M (v 1 +' k 3 *' v 6 +' k 1)) ;;
     .set 7 (v 10) ;; .set 12 (v 10) ;; .set 10 (v 11) ;; .set 11 (v 12)

macro "kr_gv" : tactic => `(tactic| (simp only [kM, setLocal, Expr.Gives, Expr.Safe, Expr.val, frame,
  Op.eval, List.getD_cons_succ, List.getD_cons_zero, Limits.Addr, Nat.cast_ofNat, Nat.cast_one]
  <;> and_intros <;> first | trivial | rfl | omega | (simp only [abs_le]; and_intros <;> omega)))

section
variable {lim : Limits} {P : Program} {d : ℕ}

theorem kr_round {μ M : ℕ → ℤ} {As : List PpMat} {us : List ℕ} {desc src dst S fr Bt Bv pm : ℕ}
    (H : KrH lim μ As us desc src dst S fr Bt Bv) (hm : P[pm]? = some ppModeBody)
    (hd : d < lim.depth) {j : ℕ} (hj : j < As.length) (hI : KrInv μ M As src fr S j)
    (c12 c13 : ℤ) :
    Ends lim P d (krBody pm) ⟨frame (kM As desc src dst S fr j j c12 c13), M⟩
      (ppModeTime (ppRs (As.take j)) As[j].X (ppXs (As.drop (j + 1))) As[j].R + 60)
      (fun σ' => ∃ M' r, σ' = ⟨frame (kM As desc src dst S fr j (j + 1)
          ((kBuf (fr + As.length + 1) S j : ℕ) : ℤ) r), M'⟩ ∧ KrInv μ M' As src fr S (j + 1)) := by
  obtain ⟨hA1, hB1, hC1⟩ := hI
  set nl := As.length with hnl
  set B1 := fr + nl + 1 with hB1def
  set A := As[j] with hAdef
  set Pn := ppRs (As.take j) with hPn
  set Q := ppXs (As.drop (j + 1)) with hQ
  set cur := kCur src B1 S j with hcur
  set dstb := kBuf B1 S j with hdstb
  have hus : us.length = nl := H.htab.1
  have hdm := ppDesc_mem H.hdesc hus hj
  have hAmem : A ∈ As := List.getElem_mem hj
  have hApos := H.hpos A hAmem
  have hPpos : 0 < Pn := ppRs_take_pos H.hpos
  have hQpos : 0 < Q := ppXs_drop_pos H.hpos
  have hszin := ppStageSize_in (As := As) hj
  have hszout := ppStageSize_out (As := As) hj
  have hSj := H.hS j hj.le
  have hSj1 := H.hS (j + 1) hj
  have hcells := H.hcells
  have hsw := H.hsw
  have hdescb := H.hdescb
  have hu : us[j]'(by omega) + A.R * A.X ≤ fr := H.htabb j hj (by omega)
  have hbufge := kBuf_ge B1 S j
  have hbufle := kBuf_le B1 S j
  have hcur0 : j = 0 → cur = src := fun h => by simp [hcur, kCur, h]
  have hcurk : j ≠ 0 → cur = kBuf B1 S (j - 1) := fun h => by simp [hcur, kCur, h]
  have hsz0 : j = 0 → ppStageSize As j = ppXs As := fun h => by subst h; exact ppStageSize_zero
  have hap1 : Apart cur (Pn * A.X * Q) dstb (Pn * A.R * Q) := by
    rw [hszin, hszout]
    by_cases h0 : j = 0
    · have := hcur0 h0
      have := hsz0 h0
      have := H.hsrc
      unfold Apart; omega
    · have hc := hcurk h0
      have hj1 : j = (j - 1) + 1 := by omega
      have := kBuf_apart B1 S (j - 1)
      rw [← hj1] at this
      unfold Apart
      omega
  have hsrcb : cur + Pn * A.X * Q ≤ lim.space := by
    rw [hszin]
    by_cases h0 : j = 0
    · have := hcur0 h0
      have := hsz0 h0
      have := H.hsrc
      omega
    · have := hcurk h0
      have := kBuf_le B1 S (j - 1)
      omega
  have hdstbb : dstb + Pn * A.R * Q ≤ lim.space := by rw [hszout]; omega
  have hap2 : Apart us[j] (A.R * A.X) dstb (Pn * A.R * Q) := by unfold Apart; omega
  have hbv' : ∀ i < Pn * A.X * Q, |M (cur + i)| ≤ Bv := by
    intro i hi
    rw [hszin] at hi
    rw [hC1 i hi]
    exact H.hbv j hj.le i hi
  have hAlen : A.M.length = A.R * A.X := (H.htab.2 j hj (by omega)).2
  have hAseg : Seg M us[j] A.M := by
    intro i hi
    rw [hA1 _ (by have := hAlen; omega)]
    exact (H.htab.2 j hj (by omega)).1 i hi
  have hmeets := ppMode_meets_done (lim := lim) (P := P) (d := d + 1) (p := pm) hm (μ := M)
    (Pn := Pn) (Q := Q) (u := us[j]) (src := cur) (dst := dstb) A Bt Bv hAseg hAlen hPpos hQpos
    hApos.1 hApos.2 (H.hbt A hAmem) hbv' (H.hword A hAmem) hsw hsrcb (by omega) hdstbb hap1 hap2
  unfold krBody
  have hdM := ppDesc_mem H.hdesc hus hj
  have hdMa : M (desc + 3 * j) = A.X := by rw [hA1 _ (by omega)]; exact hdM.1
  have hdMb : M (desc + 3 * j + 1) = A.R := by rw [hA1 _ (by omega)]; exact hdM.2.1
  have hdMc : M (desc + 3 * j + 2) = (us[j]'(by omega) : ℕ) := by
    rw [hA1 _ (by omega)]; exact hdM.2.2
  have hq : M (fr + j + 1) = Q := hB1 (j + 1) hj
  have a1 : ((desc : ℤ) + 3 * (j : ℤ)).toNat = desc + 3 * j := by omega
  have a2 : ((fr : ℤ) + (j : ℤ) + 1).toNat = fr + j + 1 := by omega
  have a3 : ((desc : ℤ) + 3 * (j : ℤ) + 1).toNat = desc + 3 * j + 1 := by omega
  have a4 : ((desc : ℤ) + 3 * (j : ℤ) + 2).toNat = desc + 3 * j + 2 := by omega
  refine Ends.callToThen hmeets (fun r M' hR => ?_) ?_ hd (by light_time)
  · obtain ⟨hR1, hR2⟩ := hR
    have hM'a : ∀ c < B1, M' c = M c := fun c hc => hR2 c (Or.inl (by omega))
    have hdMb' : M' (desc + 3 * j + 1) = A.R := by rw [hM'a _ (by omega)]; exact hdMb
    have hP1 : ppRs (As.take (j + 1)) = Pn * A.R := ppRs_take_succ hj
    have hfrs : fr < lim.space := by omega
    have hfrs' : (fr : ℤ) + 1 ≤ lim.space := by exact_mod_cast hfrs
    have hwd : (lim.space : ℤ) ≤ lim.word := hsw
    have hPR : Pn * A.R ≤ S := by
      have : Pn * A.R ≤ Pn * A.R * Q := Nat.le_mul_of_pos_right _ hQpos
      exact le_trans this (by rw [hszout]; exact hSj1)
    refine Ends.setToThen ((Pn * A.R : ℕ) : ℤ) ?_ ?_ (by light_time)
    case refine_2 =>
      simp only [kM, setLocal, Expr.Gives, Expr.Safe, Expr.val, frame, Op.eval, List.getD_cons_succ,
        List.getD_cons_zero, Limits.Addr, Nat.cast_ofNat, Nat.cast_one, a3, hdMb']
      have hPRz : ((Pn * A.R : ℕ) : ℤ) ≤ S := by exact_mod_cast hPR
      have : (S : ℤ) ≤ lim.word := by omega
      have : (3 : ℤ) ≤ lim.word := by omega
      have h0 : (0 : ℤ) ≤ ((Pn * A.R : ℕ) : ℤ) := Int.natCast_nonneg _
      push_cast at hPRz h0 ⊢
      simp only [← hPn]
      and_intros <;> first | trivial | rfl | omega | (simp only [abs_le]; and_intros <;> omega)
    have hdw : (kBuf B1 S j : ℤ) ≤ lim.word := by omega
    have hdw1 : (kBuf B1 S (j + 1) : ℤ) ≤ lim.word := by
      have := kBuf_le B1 S (j + 1); have := kBuf_ge B1 S (j + 1); omega
    refine Ends.setToThen ((kBuf B1 S j : ℕ) : ℤ) ?_ (by kr_gv) (by light_time)
    refine Ends.setToThen ((kBuf B1 S j : ℕ) : ℤ) ?_ (by kr_gv) (by light_time)
    refine Ends.setToThen ((kBuf B1 S (j + 1) : ℕ) : ℤ) ?_ (by kr_gv) (by light_time)
    refine Ends.setTo ((kBuf B1 S j : ℕ) : ℤ) ?_ (by kr_gv) (by light_time)
    refine ⟨M', r, ?_, ?_, ?_, ?_⟩
    · simp only [kM, setLocal, kCur_succ, hP1, kBuf_add2]
      rfl
    · intro c hc; rw [hM'a c (by omega)]; exact hA1 c hc
    · intro c hc; rw [hM'a _ (by omega)]; exact hB1 c hc
    · intro i hi
      have e : kCur src (fr + As.length + 1) S (j + 1) = dstb := kCur_succ _ _ _ _
      rw [e]
      have hi' : i < Pn * A.R * Q := by rw [hszout]; exact hi
      rw [hR1 i hi', ppModeOut_congr A (Pn := Pn) hQpos hApos.1
        (w := ppStage As j (fun y => μ (src + y)))
        (fun y hy => hC1 y (by rw [← hszin]; exact hy)) hi']
      exact (ppStage_spec_done As H.hpos _).2.1 j hj i hi
  · simp only [kM, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      Expr.Safe, Expr.val, frame, Op.eval, List.getD_cons_succ, List.getD_cons_zero, Limits.Addr,
      Nat.cast_ofNat, Nat.cast_one, List.map_cons, List.map_nil, a1, a2, a3, a4, hdMa, hdMb, hdMc, hq]
    have : (3 : ℤ) ≤ lim.word := by omega
    have : (lim.space : ℤ) ≤ lim.word := hsw
    have : fr < lim.space := by omega
    kr_close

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
# PP-N2: the Kronecker evaluator (`ppKron_meets`)
-/

namespace APSPResearch
namespace Modular

open Light ThreeSumApsp

/-- The loop state at level `j`. -/
def KrI (μ : ℕ → ℤ) (As : List PpMat) (desc src dst S fr j : ℕ) (σ : State) : Prop :=
  ∃ M c12 c13, σ = ⟨frame (kM As desc src dst S fr j j c12 c13), M⟩ ∧ KrInv μ M As src fr S j

theorem kM_update (As : List PpMat) (desc src dst S fr c6 lev : ℕ) (c12 c13 : ℤ) (c6' : ℕ) :
    Function.update (frame (kM As desc src dst S fr c6 lev c12 c13)) 6 ((c6' : ℕ) : ℤ) =
      frame (kM As desc src dst S fr c6' lev c12 c13) := by
  rw [update_frame_setLocal]
  simp [kM]

section
variable {lim : Limits} {P : Program} {d : ℕ}

/-- The level loop. -/
theorem kr_loop {μ M1 : ℕ → ℤ} {As : List PpMat} {us : List ℕ} {desc src dst S fr Bt Bv pm : ℕ}
    (H : KrH lim μ As us desc src dst S fr Bt Bv) (hm : P[pm]? = some ppModeBody)
    (hd : d < lim.depth) (hM1 : KrInv μ M1 As src fr S 0) {loc : ℕ → ℤ}
    (hloc : Function.update loc 6 0 = frame (kM As desc src dst S fr 0 0 0 0)) :
    Ends lim P d (Stmt.for 6 (v 0) (krBody pm)) ⟨loc, M1⟩
      (∑ j ∈ Finset.range As.length,
        (ppModeTime (ppRs (As.take j)) (As.getD j ⟨0, 0, []⟩).X (ppXs (As.drop (j + 1)))
          (As.getD j ⟨0, 0, []⟩).R + 100) + 6)
      (KrI μ As desc src dst S fr As.length) := by
  have hcells := H.hcells
  have hsw := H.hsw
  have hnw : (As.length : ℤ) ≤ lim.word := by
    have : (As.length : ℤ) ≤ lim.space := by exact_mod_cast (by omega : As.length ≤ lim.space)
    omega
  refine Ends.forVar (i := 6) (hi := v 0) (KrI μ As desc src dst S fr) As.length
    (fun j => ppModeTime (ppRs (As.take j)) (As.getD j ⟨0, 0, []⟩).X (ppXs (As.drop (j + 1)))
      (As.getD j ⟨0, 0, []⟩).R + 60) ?_ ?_ (fun σ _ h => h) ?_ hnw ?_
  · refine ⟨M1, 0, 0, ?_, hM1⟩
    show (⟨Function.update loc 6 0, M1⟩ : State) = _
    rw [hloc]
  · rintro j σ hj hσ6 ⟨M, c12, c13, rfl, hI⟩
    have hgd : As.getD j ⟨0, 0, []⟩ = As[j] := List.getD_eq_getElem _ _ hj
    rw [hgd]
    refine (kr_round H hm hd hj hI c12 c13).mono le_rfl ?_
    rintro σ' ⟨M', r, rfl, hI'⟩
    refine ⟨by simp [kM, frame], M', ((kBuf (fr + As.length + 1) S j : ℕ) : ℤ), r, ?_, hI'⟩
    show (⟨Function.update (frame (kM As desc src dst S fr j (j + 1) _ r)) 6 ((j : ℤ) + 1), M'⟩ :
      State) = _
    have := kM_update As desc src dst S fr j (j + 1) ((kBuf (fr + As.length + 1) S j : ℕ) : ℤ) r (j + 1)
    push_cast at this
    rw [this]
  · rintro j σ hj hσ6 ⟨M, c12, c13, rfl, hI⟩
    refine ⟨trivial, ?_⟩
    simp [Expr.val, kM, frame]
  · refine le_trans (b := ∑ j ∈ Finset.range As.length,
      (ppModeTime (ppRs (As.take j)) (As.getD j ⟨0, 0, []⟩).X (ppXs (As.drop (j + 1)))
        (As.getD j ⟨0, 0, []⟩).R + 100) + 6) ?_ le_rfl
    have : ∑ j ∈ Finset.range As.length, ((v 0).cost + (ppModeTime (ppRs (As.take j))
        (As.getD j ⟨0, 0, []⟩).X (ppXs (As.drop (j + 1))) (As.getD j ⟨0, 0, []⟩).R + 60) + 7) ≤
      ∑ j ∈ Finset.range As.length, (ppModeTime (ppRs (As.take j))
        (As.getD j ⟨0, 0, []⟩).X (ppXs (As.drop (j + 1))) (As.getD j ⟨0, 0, []⟩).R + 100) := by
      refine Finset.sum_le_sum fun j _ => ?_
      simp only [Expr.cost]; omega
    simp only [Expr.cost] at this ⊢
    omega

/-- The copy loop. -/
theorem kr_copy {μ N : ℕ → ℤ} {As : List PpMat} {us : List ℕ} {desc src dst S fr Bt Bv : ℕ}
    (H : KrH lim μ As us desc src dst S fr Bt Bv) (hI : KrInv μ N As src fr S As.length)
    (c12 c13 : ℤ) :
    Ends lim P d (Stmt.for 6 (v 8) (.store (v 3 +' v 6) (Light.M (v 7 +' v 6))))
      ⟨frame (kM As desc src dst S fr As.length As.length c12 c13), N⟩ (16 * ppRs As + 6)
      (fun σ' => (∀ i < ppRs As, σ'.mem (dst + i) = ppApply As (fun y => μ (src + y)) i) ∧
        KeptBut μ σ'.mem fr dst (ppRs As)) := by
  obtain ⟨hA1, hB1, hC1⟩ := hI
  have hcells := H.hcells
  have hsw := H.hsw
  have hdstb := H.hdst
  have hsz : ppStageSize As As.length = ppRs As := ppStageSize_length
  have hSn := H.hS As.length le_rfl
  have hrs : ppRs (As.take As.length) = ppRs As := by rw [List.take_length]
  have hrsw : (ppRs As : ℤ) ≤ lim.word := by
    have : (ppRs As : ℤ) ≤ lim.space := by exact_mod_cast (by omega : ppRs As ≤ lim.space)
    omega
  have hcur : (As.length = 0 → kCur src (fr + As.length + 1) S As.length = src) ∧ (As.length ≠ 0 → (fr + As.length + 1) ≤ kCur src (fr + As.length + 1) S As.length ∧
      kCur src (fr + As.length + 1) S As.length + S ≤ (fr + As.length + 1) + 2 * S) := by
    refine ⟨fun h => by simp [kCur, h], fun h => ?_⟩
    simp only [kCur, if_neg h]
    exact ⟨kBuf_ge _ _ _, kBuf_le _ _ _⟩
  have hsz0 : As.length = 0 → ppStageSize As As.length = ppXs As := fun h => by rw [h]; exact ppStageSize_zero
  refine Ends.forScratch (i := 6) [] (fun t M' =>
      (∀ c < fr, Outside dst (ppRs As) c → M' c = μ c) ∧
      (∀ i < t, M' (dst + i) = ppApply As (fun y => μ (src + y)) i) ∧
      (∀ i < ppStageSize As As.length, M' (kCur src (fr + As.length + 1) S As.length + i) = ppStage As As.length (fun y => μ (src + y)) i))
    (ppRs As) 8 ⟨fun c hc _ => hA1 c hc, fun i hi => absurd hi (by omega), hC1⟩ ?round ?done ?bound
    (by simp [Stmt.assigns]) (by simp) hrsw (by simp only [Expr.cost]; omega)
  case round =>
    intro t loc' M' ht ⟨hM1, hM2, hM3⟩
    simp only [refreshLocals]
    have hspec := (ppStage_spec_done As H.hpos (fun y => μ (src + y))).2.2 t ht
    have ht' : t < ppStageSize As As.length := by omega
    have hv := hM3 t ht'
    have hne : ∀ i < ppStageSize As As.length, kCur src (fr + As.length + 1) S As.length + i ≠ dst + t := by
      intro i hi
      by_cases h0 : As.length = 0
      · have := hcur.1 h0
        have := hsz0 h0
        have := H.hap
        omega
      · have := hcur.2 h0
        omega
    have a1 : ((kCur src (fr + As.length + 1) S As.length : ℕ) : ℤ) + (t : ℤ) = ((kCur src (fr + As.length + 1) S As.length + t : ℕ) : ℤ) := by push_cast; ring
    have a2 : (dst : ℤ) + (t : ℤ) = ((dst + t : ℕ) : ℤ) := by push_cast; ring
    refine Ends.storeTo (dst + t) (ppApply As (fun y => μ (src + y)) t) ⟨?_, ?_, ?_⟩ ?_
      (by light_time)
    · intro c hc ho
      dsimp only
      rw [Function.update_of_ne (by unfold Outside at ho; omega)]
      exact hM1 c hc ho
    · intro i hi
      dsimp only
      by_cases h : i = t
      · rw [h, Function.update_self]
      · rw [Function.update_of_ne (by omega)]
        exact hM2 i (by omega)
    · intro i hi
      dsimp only
      rw [Function.update_of_ne (hne i hi)]
      exact hM3 i hi
    · have hq : M' (kCur src (fr + As.length + 1) S As.length + t) = ppApply As (fun y => μ (src + y)) t := by
        rw [hv]; exact hspec
      have hcurt : kCur src (fr + As.length + 1) S As.length + t < lim.space := by
        by_cases h0 : As.length = 0
        · have := hcur.1 h0
          have := hsz0 h0
          have := H.hsrc
          omega
        · have := hcur.2 h0
          omega
      have b1 : (((kCur src (fr + As.length + 1) S As.length : ℕ) : ℤ) + (t : ℤ)).toNat = kCur src (fr + As.length + 1) S As.length + t := by omega
      have b2 : ((dst : ℤ) + (t : ℤ)).toNat = dst + t := by omega
      have : (lim.space : ℤ) ≤ lim.word := hsw
      have : dst + t < lim.space := by omega
      simp only [Expr.Gives, Expr.Safe, Expr.val, kM, setLocal, frame, Op.eval, List.getD_cons_succ,
        List.getD_cons_zero, Limits.Addr, Nat.cast_ofNat, Nat.cast_one, b1, hq]
      and_intros <;> first | trivial | rfl | omega | (simp only [abs_le]; and_intros <;> omega)
  case done =>
    intro loc' M' ⟨hM1, hM2, hM3⟩
    exact ⟨hM2, fun c ⟨hc, ho⟩ => hM1 c hc ho⟩
  case bound =>
    intro t loc' M' ht _
    simp [Expr.Gives, Expr.Safe, Expr.val, kM, frame, hrs]

theorem kr_hloc (As : List PpMat) (desc src dst S fr : ℕ) :
    Function.update (frame (setLocal (setLocal (setLocal (setLocal
      [(As.length : ℤ), desc, src, dst, S, fr, As.length] 7 (src : ℤ)) 8 1) 10
        ((fr + As.length + 1 : ℕ) : ℤ)) 11 ((fr + As.length + 1 + S : ℕ) : ℤ))) 6 0 =
    frame (kM As desc src dst S fr 0 0 0 0) := by
  rw [update_frame_setLocal]
  funext y
  rcases y with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | y <;>
    simp [frame, setLocal, kM, kCur, kBuf]

theorem ppKron_meets' {lim : Limits} {P : Program} {d p pm : ℕ}
    (hp : P[p]? = some (ppKronBody pm)) (hm : P[pm]? = some ppModeBody)
    {μ : ℕ → ℤ} (As : List PpMat) (us : List ℕ) {desc src dst S fr : ℕ} (Bt Bv : ℕ)
    (H : KrH lim μ As us desc src dst S fr Bt Bv) (hd : d < lim.depth) :
    Meets lim P p d [(As.length : ℤ), desc, src, dst, S, fr] μ (ppKronTime As)
      fun _ μ' => (∀ i < ppRs As, μ' (dst + i) = ppApply As (fun y => μ (src + y)) i) ∧
        KeptBut μ μ' fr dst (ppRs As) := by
  have hcells := H.hcells
  have hsw := H.hsw
  have hus : us.length = As.length := H.htab.1
  apply Meets.of_body hp
  unfold ppKronBody ppKronTime
  refine Ends.storeToThen (fr + As.length) 1 ?_ ?_ (by light_time)
  · refine Ends.pieceThen (kr_tabloop (As := As) (us := us) (src := src) (dst := dst) H.hdesc hus
      H.hpos H.hS hsw H.hdescb hcells (M0 := Function.update μ (fr + As.length) 1) ?_ (by simp))
      ?_ (by light_time)
    · intro c hc
      rw [Function.update_of_ne (by unfold Outside at hc; omega)]
    rintro σ' ⟨M1, rfl, hM1a, hM1b⟩
    have hspw : (lim.space : ℤ) ≤ lim.word := hsw
    have e1 : ((fr + As.length + 1 : ℕ) : ℤ) ≤ lim.word := by omega
    have e2 : ((fr + As.length + 1 + S : ℕ) : ℤ) ≤ lim.word := by omega
    refine Ends.setToThen (src : ℤ) ?_ (by kr_gv) (by light_time)
    refine Ends.setToThen 1 ?_ (by kr_gv) (by light_time)
    refine Ends.setToThen ((fr + As.length + 1 : ℕ) : ℤ) ?_ (by kr_gv) (by light_time)
    refine Ends.setToThen ((fr + As.length + 1 + S : ℕ) : ℤ) ?_ (by kr_gv) (by light_time)
    have hM1 : KrInv μ M1 As src fr S 0 := by
      refine ⟨fun c hc => hM1a c (Or.inl hc), hM1b, fun i hi => ?_⟩
      have hi' : i < ppXs As := by rwa [ppStageSize_zero] at hi
      have h0 : kCur src (fr + As.length + 1) S 0 = src := by simp [kCur]
      rw [h0, hM1a (src + i) (Or.inl (by have := H.hsrc; omega))]
      exact ((ppStage_spec_done As H.hpos (fun y => μ (src + y))).1 i hi').symm
    refine Ends.pieceThen (kr_loop H hm hd hM1 (kr_hloc As desc src dst S fr)) ?_ (by light_time)
    rintro σ' ⟨M, c12, c13, rfl, hI⟩
    refine Ends.pieceLast (kr_copy H hI c12 c13) (fun σ' h => h) (by light_time)
  · have : fr + As.length < lim.space := by omega
    have hspw : (lim.space : ℤ) ≤ lim.word := hsw
    kr_gv

end

end Modular
end APSPResearch

namespace APSPResearch
namespace Modular
open Light ThreeSumApsp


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
# PP-M7: the explicit time is within the rate (`ppTime_rate`)

With `n₀ = ⌈log₂ N / θ⌉`: every dimension fits at power `n₀`, so the covering action costs
`rank^{n₀} ≤ 2^{θ(M+ε)} N^{M+ε}`; the Toom factor is `≤ b^{1+ε}(L+1)^{1+ε}`; the squared
logarithm is `≤ C N^ε (L+1)^ε` because `Bd ≤ N^κ`.
-/

namespace APSPResearch
namespace Modular

open Real

theorem ppMinList_le {α : Type} (f : α → ℕ) :
    ∀ (l : List α) (a : α), a ∈ l → ppMinList (l.map f) ≤ f a
  | [], a, h => absurd h List.not_mem_nil
  | [x], a, h => by
    rw [List.mem_singleton] at h
    subst h
    simp [ppMinList]
  | x :: y :: l, a, h => by
    rw [List.map_cons, List.map_cons, ppMinList, ← List.map_cons]
    · rcases List.mem_cons.1 h with rfl | h
      · exact min_le_left _ _
      · exact (min_le_right _ _).trans (ppMinList_le f (y :: l) a h)
    · simp

/-- A dimension `2^{θx}` covers `N^x` at power `⌈log₂N/θ⌉`. -/
theorem ppFit {θ x : ℝ} (hθ : 0 < θ) (hx : 0 < x) {N D B : ℕ} (hN : 2 ≤ N)
    (hD : (D : ℝ) ≤ (N : ℝ) ^ x) (hB : (B : ℝ) = 2 ^ (θ * x)) :
    D ≤ B ^ ⌈logb 2 N / θ⌉₊ := by
  set n₀ := ⌈logb 2 N / θ⌉₊
  have hN0 : (0 : ℝ) < N := by positivity
  have h1 : logb 2 N ≤ θ * n₀ := by
    have := Nat.le_ceil (logb 2 N / θ)
    rw [div_le_iff₀ hθ] at this
    linarith
  have hNx : (N : ℝ) ^ x = 2 ^ (logb 2 N * x) := by
    rw [Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hN0]
  have hBn : ((B ^ n₀ : ℕ) : ℝ) = 2 ^ (θ * x * n₀) := by
    push_cast
    rw [hB, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  have : (D : ℝ) ≤ ((B ^ n₀ : ℕ) : ℝ) := by
    rw [hBn]
    refine hD.trans (hNx ▸ Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
    nlinarith
  exact_mod_cast this

theorem ppN_le (a : SelectorArenaMenuAction) (s : ℚ × ℚ × ℚ)
    (hs : 0 < s.1 ∧ 0 < s.2.1 ∧ 0 < s.2.2) {θ : ℝ} (hθ : 0 < θ)
    (hr : (a.rows : ℝ) = 2 ^ (θ * s.1)) (hi : (a.inner : ℝ) = 2 ^ (θ * s.2.1))
    (hc : (a.cols : ℝ) = 2 ^ (θ * s.2.2)) {N d₁ d₂ d₃ : ℕ} (hN : 2 ≤ N)
    (h1 : (d₁ : ℝ) ≤ (N : ℝ) ^ (s.1 : ℝ)) (h2 : (d₂ : ℝ) ≤ (N : ℝ) ^ (s.2.1 : ℝ))
    (h3 : (d₃ : ℝ) ≤ (N : ℝ) ^ (s.2.2 : ℝ)) :
    ppN a d₁ d₂ d₃ ≤ ⌈logb 2 N / θ⌉₊ := by
  unfold ppN
  refine max_le (Nat.clog_le_of_le_pow ?_) (max_le (Nat.clog_le_of_le_pow ?_)
    (Nat.clog_le_of_le_pow ?_))
  · exact ppFit hθ (by exact_mod_cast hs.1) hN h1 hr
  · exact ppFit hθ (by exact_mod_cast hs.2.1) hN h2 hi
  · exact ppFit hθ (by exact_mod_cast hs.2.2) hN h3 hc

theorem ppRankPow_le {r n : ℕ} (hr1 : 1 ≤ r) {θ Mε : ℝ} (hθ : 0 < θ) (hM : 0 ≤ Mε)
    (hrank : (r : ℝ) ≤ 2 ^ (θ * Mε)) {N : ℕ} (hN : 2 ≤ N) (hn : n ≤ ⌈logb 2 N / θ⌉₊) :
    ((r ^ n : ℕ) : ℝ) ≤ 2 ^ (θ * Mε) * (N : ℝ) ^ Mε := by
  set n₀ := ⌈logb 2 N / θ⌉₊
  have hN0 : (0 : ℝ) < N := by positivity
  have hlog0 : 0 ≤ logb 2 N := Real.logb_nonneg (by norm_num) (by exact_mod_cast (by omega : 1 ≤ N))
  have hn0 : (n₀ : ℝ) < logb 2 N / θ + 1 := Nat.ceil_lt_add_one (by positivity)
  have hr1' : (1 : ℝ) ≤ r := by exact_mod_cast hr1
  calc ((r ^ n : ℕ) : ℝ) = (r : ℝ) ^ n := by push_cast; rfl
    _ ≤ (r : ℝ) ^ n₀ := pow_le_pow_right₀ hr1' hn
    _ ≤ (2 ^ (θ * Mε)) ^ n₀ := pow_le_pow_left₀ (by positivity) hrank _
    _ = 2 ^ (θ * Mε * n₀) := by rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    _ ≤ 2 ^ (θ * Mε + Mε * logb 2 N) := by
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        have : θ * n₀ ≤ logb 2 N + θ := by
          have := (lt_div_iff₀ hθ).1 (by linarith : (n₀ : ℝ) - 1 < logb 2 N / θ)
          linarith
        nlinarith
    _ = 2 ^ (θ * Mε) * (N : ℝ) ^ Mε := by
        have e : (2 : ℝ) ^ (logb 2 N * Mε) = (N : ℝ) ^ Mε := by
          rw [Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hN0]
        rw [Real.rpow_add (by norm_num), show Mε * logb 2 N = logb 2 N * Mε by ring, e]

theorem ppToom_le (c : PpConv) {ε : ℝ} (hε : 0 < ε) (hf : c.Fine ε) (L : ℕ) :
    (((2 * c.b - 1) ^ Nat.clog c.b L : ℕ) : ℝ) ≤
      (c.b : ℝ) ^ (1 + ε) * ((L : ℝ) + 1) ^ (1 + ε) := by
  have hb := c.two_le
  have hb0 : (0 : ℝ) < c.b := by exact_mod_cast (by omega : 0 < c.b)
  set m := Nat.clog c.b L
  have hbm : ((c.b ^ m : ℕ) : ℝ) ≤ (c.b : ℝ) * ((L : ℝ) + 1) := by
    rcases Nat.lt_or_ge L 2 with hL | hL
    · have hm : m = 0 := Nat.clog_of_right_le_one (by omega) _
      simp only [hm, pow_zero, Nat.cast_one]
      have h2b : (2 : ℝ) ≤ c.b := by exact_mod_cast hb
      have hL0 : (0 : ℝ) ≤ L := L.cast_nonneg
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ c.b) hL0]
    · have h := Nat.pow_pred_clog_lt_self (by omega : 1 < c.b) (by omega : 1 < L)
      have hm1 : 1 ≤ m := Nat.clog_pos (by omega) (by omega)
      have : c.b ^ m = c.b * c.b ^ m.pred := by
        rw [← pow_succ', Nat.pred_eq_sub_one, Nat.sub_add_cancel hm1]
      rw [this]; push_cast
      have h' : ((c.b ^ m.pred : ℕ) : ℝ) ≤ L := by exact_mod_cast h.le
      push_cast at h'
      nlinarith
  calc (((2 * c.b - 1) ^ m : ℕ) : ℝ) = ((2 * c.b - 1 : ℕ) : ℝ) ^ m := by push_cast; rfl
    _ ≤ ((c.b : ℝ) ^ (1 + ε)) ^ m := pow_le_pow_left₀ (by positivity) hf _
    _ = (((c.b ^ m : ℕ) : ℝ)) ^ (1 + ε) := by
        push_cast
        rw [← Real.rpow_natCast, ← Real.rpow_mul hb0.le, ← Real.rpow_natCast,
          ← Real.rpow_mul hb0.le, mul_comm]
    _ ≤ ((c.b : ℝ) * ((L : ℝ) + 1)) ^ (1 + ε) :=
        Real.rpow_le_rpow (by positivity) hbm (by linarith)
    _ = _ := Real.mul_rpow hb0.le (by positivity)

/-- The squared logarithmic factor. -/
theorem ppLog_sq_le {ε : ℝ} (hε : 0 < ε) (A : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N d₁ d₂ d₃ L Bd : ℕ, 2 ≤ N → d₁ ≤ N ^ A → d₂ ≤ N ^ A → d₃ ≤ N ^ A →
      Bd ≤ N ^ A →
      ((ppLog [d₁, d₂, d₃, L, Bd] : ℕ) : ℝ) ^ 2 ≤ C * (N : ℝ) ^ ε * ((L : ℝ) + 1) ^ ε := by
  set c₁ : ℝ := (A + 3) / Real.log 2 + 1
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨3 * c₁ ^ 2 * (8 / ε ^ 2 + 1), by positivity, ?_⟩
  intro N d₁ d₂ d₃ L Bd hN h1 h2 h3 hB
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  set x := Real.log N
  set y := Real.log ((L : ℝ) + 1)
  have hx : 0 ≤ x := Real.log_nonneg hN1
  have hy : 0 ≤ y := Real.log_nonneg (by linarith [(L.cast_nonneg : (0 : ℝ) ≤ L)])
  -- the sum is at most `6 N^A (L+1)`
  have hNA : 1 ≤ N ^ A := Nat.one_le_pow _ _ (by omega)
  have hsum : [d₁, d₂, d₃, L, Bd].sum + 2 ≤ 6 * N ^ A * (L + 1) := by
    simp only [List.sum_cons, List.sum_nil]
    nlinarith
  have hS0 : (0 : ℝ) < (([d₁, d₂, d₃, L, Bd].sum + 2 : ℕ) : ℝ) := by positivity
  have hlogS : Real.log (([d₁, d₂, d₃, L, Bd].sum + 2 : ℕ) : ℝ) ≤ Real.log 6 + A * x + y := by
    calc Real.log (([d₁, d₂, d₃, L, Bd].sum + 2 : ℕ) : ℝ)
        ≤ Real.log ((6 * N ^ A * (L + 1) : ℕ) : ℝ) :=
          Real.log_le_log hS0 (by exact_mod_cast hsum)
      _ = Real.log 6 + A * x + y := by
          push_cast
          rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity)
            (by positivity), Real.log_pow]
  have hlg : ((ppLog [d₁, d₂, d₃, L, Bd] : ℕ) : ℝ) ≤ c₁ * (x + y + 1) := by
    have hnl := Real.natLog_le_logb ([d₁, d₂, d₃, L, Bd].sum + 2) 2
    rw [Real.logb, Nat.cast_ofNat] at hnl
    unfold ppLog
    rw [Nat.cast_add, Nat.cast_one]
    have h6 : Real.log 6 ≤ 2 := by
      rw [Real.log_le_iff_le_exp (by norm_num)]
      have := Real.exp_one_gt_d9
      have h : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
      nlinarith
    have hq : (Real.log 6 + A * x + y) / Real.log 2 ≤ (A + 3) / Real.log 2 * (x + y + 1) := by
      rw [div_le_iff₀ hl2, div_mul_eq_mul_div, div_mul_cancel₀ _ hl2.ne']
      have hA : (0 : ℝ) ≤ A := A.cast_nonneg
      nlinarith
    have := hnl.trans ((div_le_div_of_nonneg_right hlogS hl2.le).trans hq)
    have hc : c₁ * (x + y + 1) = (A + 3) / Real.log 2 * (x + y + 1) + (x + y + 1) := by ring
    rw [hc]
    linarith
  have hxN : x ^ 2 ≤ 4 / ε ^ 2 * (N : ℝ) ^ ε := by
    have h := Real.log_le_rpow_div (x := (N : ℝ)) (by positivity) (by positivity : 0 < ε / 2)
    have h' : x ^ 2 ≤ ((N : ℝ) ^ (ε / 2) / (ε / 2)) ^ 2 := pow_le_pow_left₀ hx h 2
    calc x ^ 2 ≤ ((N : ℝ) ^ (ε / 2) / (ε / 2)) ^ 2 := h'
      _ = 4 / ε ^ 2 * (N : ℝ) ^ ε := by
          rw [div_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
          field_simp; ring_nf
  have hyL : y ^ 2 ≤ 4 / ε ^ 2 * ((L : ℝ) + 1) ^ ε := by
    have h := Real.log_le_rpow_div (x := (L : ℝ) + 1) (by positivity) (by positivity : 0 < ε / 2)
    have h' : y ^ 2 ≤ (((L : ℝ) + 1) ^ (ε / 2) / (ε / 2)) ^ 2 := pow_le_pow_left₀ hy h 2
    calc y ^ 2 ≤ (((L : ℝ) + 1) ^ (ε / 2) / (ε / 2)) ^ 2 := h'
      _ = 4 / ε ^ 2 * ((L : ℝ) + 1) ^ ε := by
          rw [div_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
          field_simp; ring_nf
  have hNe : 1 ≤ (N : ℝ) ^ ε := Real.one_le_rpow hN1 hε.le
  have hLe : 1 ≤ ((L : ℝ) + 1) ^ ε :=
    Real.one_le_rpow (by linarith [(L.cast_nonneg : (0 : ℝ) ≤ L)]) hε.le
  have hc1 : 0 ≤ c₁ := by positivity
  have hlg0 : (0 : ℝ) ≤ ((ppLog [d₁, d₂, d₃, L, Bd] : ℕ) : ℝ) := by positivity
  calc ((ppLog [d₁, d₂, d₃, L, Bd] : ℕ) : ℝ) ^ 2 ≤ (c₁ * (x + y + 1)) ^ 2 :=
        pow_le_pow_left₀ hlg0 hlg 2
    _ ≤ 3 * c₁ ^ 2 * (x ^ 2 + y ^ 2 + 1) := by
        have : (x + y + 1) ^ 2 ≤ 3 * (x ^ 2 + y ^ 2 + 1) := by
          nlinarith [sq_nonneg (x - y), sq_nonneg (x - 1), sq_nonneg (y - 1)]
        rw [mul_pow]; nlinarith [sq_nonneg c₁]
    _ ≤ 3 * c₁ ^ 2 * (8 / ε ^ 2 + 1) * (N : ℝ) ^ ε * ((L : ℝ) + 1) ^ ε := by
        have hε2 : 0 ≤ 4 / ε ^ 2 := by positivity
        have hP : 1 ≤ (N : ℝ) ^ ε * ((L : ℝ) + 1) ^ ε := by nlinarith
        have key : x ^ 2 + y ^ 2 + 1 ≤ (8 / ε ^ 2 + 1) * ((N : ℝ) ^ ε * ((L : ℝ) + 1) ^ ε) := by
          have e1 : 4 / ε ^ 2 * (N : ℝ) ^ ε ≤ 4 / ε ^ 2 * ((N : ℝ) ^ ε * ((L : ℝ) + 1) ^ ε) :=
            mul_le_mul_of_nonneg_left (by nlinarith) hε2
          have e2 : 4 / ε ^ 2 * ((L : ℝ) + 1) ^ ε ≤
              4 / ε ^ 2 * ((N : ℝ) ^ ε * ((L : ℝ) + 1) ^ ε) :=
            mul_le_mul_of_nonneg_left (by nlinarith) hε2
          have : (8 / ε ^ 2 + 1) * ((N : ℝ) ^ ε * ((L : ℝ) + 1) ^ ε) =
              4 / ε ^ 2 * ((N : ℝ) ^ ε * ((L : ℝ) + 1) ^ ε) +
              4 / ε ^ 2 * ((N : ℝ) ^ ε * ((L : ℝ) + 1) ^ ε) +
              (N : ℝ) ^ ε * ((L : ℝ) + 1) ^ ε := by ring
          rw [this]
          linarith
        have h3c : 0 ≤ 3 * c₁ ^ 2 := by positivity
        calc 3 * c₁ ^ 2 * (x ^ 2 + y ^ 2 + 1)
            ≤ 3 * c₁ ^ 2 * ((8 / ε ^ 2 + 1) * ((N : ℝ) ^ ε * ((L : ℝ) + 1) ^ ε)) :=
              mul_le_mul_of_nonneg_left key h3c
          _ = _ := by ring

theorem ppTime_rate_done : stub_pi% @ppTime_rate.stmt := by
  intro pl K s ε κ hε hs ⟨a, ha, θ, hθ, hr, hi, hc, hrank⟩ hfine
  obtain ⟨hdr, hdi, hdc, hri, _, _⟩ := pl.dims a ha
  have hM := matrixCurve_pos (s.1 : ℝ) s.2.1 s.2.2 (by exact_mod_cast hs.1)
    (by exact_mod_cast hs.2.1) (by exact_mod_cast hs.2.2)
  set M := matrixCurve (s.1 : ℝ) s.2.1 s.2.2
  -- a natural exponent dominating all shape coordinates and `κ`
  obtain ⟨A, hA⟩ := exists_nat_ge (max (max (s.1 : ℝ) s.2.1) (max (s.2.2 : ℝ) κ))
  obtain ⟨C₅, hC₅, hlog⟩ := ppLog_sq_le hε A
  set G : ℝ := 2 ^ (θ * (M + ε))
  set Bb : ℝ := (pl.conv.b : ℝ) ^ (1 + ε)
  refine ⟨K * (C₅ * G * Bb + 1), ?_⟩
  intro N d₁ d₂ d₃ L Bd hN hBd h1 h2 h3
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hN0 : (0 : ℝ) < N := by linarith
  have hfitA : ∀ (x : ℝ) (D : ℕ), x ≤ A → (D : ℝ) ≤ (N : ℝ) ^ x → D ≤ N ^ A := by
    intro x D hx hD
    have : (D : ℝ) ≤ (N : ℝ) ^ (A : ℝ) := hD.trans (Real.rpow_le_rpow_of_exponent_le hN1 hx)
    rw [Real.rpow_natCast] at this
    exact_mod_cast this
  have hd₁ := hfitA _ _ ((le_max_left _ _).trans ((le_max_left _ _).trans hA)) h1
  have hd₂ := hfitA _ _ ((le_max_right _ _).trans ((le_max_left _ _).trans hA)) h2
  have hd₃ := hfitA _ _ ((le_max_left _ _).trans ((le_max_right _ _).trans hA)) h3
  have hBA : Bd ≤ N ^ A := hBd.trans (Nat.pow_le_pow_right (by omega) (by
    have : (κ : ℝ) ≤ A := (le_max_right _ _).trans ((le_max_right _ _).trans hA)
    exact_mod_cast this))
  have hL := hlog N d₁ d₂ d₃ L Bd hN hd₁ hd₂ hd₃ hBA
  -- the selector cost
  have hn := ppN_le a s hs hθ hr hi hc hN h1 h2 h3
  have hcost : ppCost pl d₁ d₂ d₃ ≤ a.rank ^ ppN a d₁ d₂ d₃ :=
    ppMinList_le (fun a => a.rank ^ ppN a d₁ d₂ d₃) pl.acts a ha
  have hr1 : 1 ≤ a.rank := le_trans (by nlinarith) hri
  have hRP := ppRankPow_le hr1 hθ (by linarith) hrank hN hn
  have hcostR : (ppCost pl d₁ d₂ d₃ : ℝ) ≤ G * (N : ℝ) ^ (M + ε) :=
    (by exact_mod_cast hcost : (ppCost pl d₁ d₂ d₃ : ℝ) ≤ ((a.rank ^ ppN a d₁ d₂ d₃ : ℕ) : ℝ)).trans
      hRP
  have hT := ppToom_le pl.conv hε hfine L
  -- assemble
  have hG : 0 ≤ G := by positivity
  have hBb : 0 ≤ Bb := by positivity
  have hNe : 0 ≤ (N : ℝ) ^ ε := by positivity
  have hLe : 0 ≤ ((L : ℝ) + 1) ^ ε := by positivity
  have hNM : 0 ≤ (N : ℝ) ^ (M + ε) := by positivity
  have hL1 : 0 ≤ ((L : ℝ) + 1) ^ (1 + ε) := by positivity
  have hprod : ((ppLog [d₁, d₂, d₃, L, Bd] : ℕ) : ℝ) ^ 2 *
      ((ppCost pl d₁ d₂ d₃ : ℝ) * (((2 * pl.conv.b - 1) ^ Nat.clog pl.conv.b L : ℕ) : ℝ)) ≤
      C₅ * G * Bb * ((N : ℝ) ^ (M + 2 * ε) * ((L : ℝ) + 1) ^ (1 + 2 * ε)) := by
    have e1 : (N : ℝ) ^ ε * (N : ℝ) ^ (M + ε) = (N : ℝ) ^ (M + 2 * ε) := by
      rw [← Real.rpow_add hN0]; ring_nf
    have e2 : ((L : ℝ) + 1) ^ ε * ((L : ℝ) + 1) ^ (1 + ε) = ((L : ℝ) + 1) ^ (1 + 2 * ε) := by
      rw [← Real.rpow_add (by positivity)]; ring_nf
    calc ((ppLog [d₁, d₂, d₃, L, Bd] : ℕ) : ℝ) ^ 2 *
          ((ppCost pl d₁ d₂ d₃ : ℝ) * (((2 * pl.conv.b - 1) ^ Nat.clog pl.conv.b L : ℕ) : ℝ))
        ≤ (C₅ * (N : ℝ) ^ ε * ((L : ℝ) + 1) ^ ε) *
          ((G * (N : ℝ) ^ (M + ε)) * (Bb * ((L : ℝ) + 1) ^ (1 + ε))) := by
          apply mul_le_mul hL (mul_le_mul hcostR hT (by positivity) (by positivity))
            (by positivity) (by positivity)
      _ = C₅ * G * Bb * (((N : ℝ) ^ ε * (N : ℝ) ^ (M + ε)) *
          (((L : ℝ) + 1) ^ ε * ((L : ℝ) + 1) ^ (1 + ε))) := by ring
      _ = _ := by rw [e1, e2]
  have hone : (1 : ℝ) ≤ (N : ℝ) ^ (M + 2 * ε) * ((L : ℝ) + 1) ^ (1 + 2 * ε) :=
    one_le_mul_of_one_le_of_one_le (Real.one_le_rpow hN1 (by linarith))
      (Real.one_le_rpow (by linarith [(L.cast_nonneg : (0 : ℝ) ≤ L)]) (by linarith))
  unfold ppTime
  simp only [List.getD_cons_zero, List.getD_cons_succ]
  push_cast
  have hK : (0 : ℝ) ≤ K := K.cast_nonneg
  calc (K : ℝ) * (((ppLog [d₁, d₂, d₃, L, Bd] : ℕ) : ℝ) ^ 2 *
        ((ppCost pl d₁ d₂ d₃ : ℝ) * ((2 * pl.conv.b - 1 : ℕ) : ℝ) ^ Nat.clog pl.conv.b L) + 1)
      ≤ K * (C₅ * G * Bb * ((N : ℝ) ^ (M + 2 * ε) * ((L : ℝ) + 1) ^ (1 + 2 * ε)) +
          (N : ℝ) ^ (M + 2 * ε) * ((L : ℝ) + 1) ^ (1 + 2 * ε)) := by
        apply mul_le_mul_of_nonneg_left _ hK
        have hcast : (((2 * pl.conv.b - 1) ^ Nat.clog pl.conv.b L : ℕ) : ℝ) =
            ((2 * pl.conv.b - 1 : ℕ) : ℝ) ^ Nat.clog pl.conv.b L := by
          rw [Nat.cast_pow]
        rw [← hcast]
        linarith
    _ = K * (C₅ * G * Bb + 1) * (N : ℝ) ^ (M + 2 * ε) * ((L : ℝ) + 1) ^ (1 + 2 * ε) := by ring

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
# W16(a) affine kind RAM, wTups: the call-fill loop (`ModSr2LayAffineKindRamTuFill`)

Prefix `sr2lake3`. Generic. `sr2lake3FillBody q`, args `[A, n, H, PB]`:

    for i < n: t := q(H, PB, i) ; A[i] := t

**`sr2lake3Fill_meets`**: if every call `q(H, PB, i)` returns `val i` and keeps the memory below
`PB`, at any memory that holds `val i'` at `A + i'` (`i' < i`) and agrees with the start memory
elsewhere below `PB` (so round `i` may read the values written before it), then the loop writes
`val i` at `A + i` for `i < n` and keeps the rest below `PB`. Time `n (tq + 30) + 10`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The call-fill loop: args `[A, n, H, PB]`, counter local `4`, result local `5`. -/
def sr2lake3FillBody (q : ℕ) : Stmt :=
  Stmt.for 4 (v 1) (.call q [v 2, v 3, v 4] 5 ;; .store (v 0 +' v 4) (v 5)) ;; .set 0 (k 0)

/-- Time of the call-fill loop. -/
def sr2lake3FillT (n tq : ℕ) : ℕ := n * (tq + 30) + 10

set_option maxHeartbeats 1000000 in
/-- **The call-fill loop.** -/
theorem sr2lake3Fill_meets {lim : Limits} {P : Program} {p d q : ℕ}
    (hp : P[p]? = some (sr2lake3FillBody q)) {μ : ℕ → ℤ} {A n H PB tq : ℕ} (val : ℕ → ℤ)
    (hAP : A + n ≤ PB) (hsp : PB ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word)
    (hd : d < lim.depth)
    (hq : ∀ i < n, ∀ μc : ℕ → ℤ, (∀ i' < i, μc (A + i') = val i') →
      (∀ x < PB, (x < A ∨ A + i ≤ x) → μc x = μ x) →
      Meets lim P q (d + 1) [(H : ℤ), (PB : ℤ), (i : ℤ)] μc tq
        fun r μ'' => r = val i ∧ ∀ x < PB, μ'' x = μc x) :
    Meets lim P p d [(A : ℤ), (n : ℤ), (H : ℤ), (PB : ℤ)] μ (sr2lake3FillT n tq) fun r μ' =>
      r = 0 ∧ (∀ i < n, μ' (A + i) = val i) ∧
        ∀ x < PB, (x < A ∨ A + n ≤ x) → μ' x = μ x := by
  refine Meets.of_body hp ?_
  have hnw : (n : ℤ) ≤ lim.word := by
    have : (n : ℤ) ≤ lim.space := by exact_mod_cast (show n ≤ lim.space by omega)
    omega
  set L : List ℤ := [(A : ℤ), (n : ℤ), (H : ℤ), (PB : ℤ)] with hL
  let I : ℕ → State → Prop := fun i σ => (∀ t < 4, σ.loc t = L.getD t 0) ∧
    (∀ i' < i, σ.mem (A + i') = val i') ∧ (∀ x < PB, (x < A ∨ A + i ≤ x) → σ.mem x = μ x)
  refine Ends.next (n * (tq + 29) + 6)
    (Ends.forVar I n (fun _ => tq + 21) ?start ?round ?done ?bound hnw ?time) (by
      unfold sr2lake3FillT; nlinarith)
  case time =>
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, Expr.cost]
    nlinarith
  case start =>
    refine ⟨fun t ht => ?_, fun i' hi' => absurd hi' (by omega), fun x _ _ => rfl⟩
    simp only [Function.update_apply]
    rw [if_neg (by omega)]; rfl
  case bound =>
    rintro j σ - - ⟨hl, -, -⟩
    have h1 := hl 1 (by norm_num)
    exact ⟨trivial, by simpa [Expr.val, hL] using h1⟩
  case done =>
    rintro σ - ⟨-, hw, hfr⟩
    obtain ⟨loc, μc⟩ := σ
    exact Ends.setLast ⟨by simp [Expr.val], hw, hfr⟩ (by simp [Expr.Safe]; omega)
      (by unfold sr2lake3FillT; simp [Expr.cost]; have : n * (tq + 30) = n * (tq + 29) + n := by ring
          omega)
  case round =>
    rintro j σ hj h4 ⟨hl, hw, hfr⟩
    obtain ⟨loc, μc⟩ := σ
    simp only at h4 hl hw hfr
    have h0 : loc 0 = A := by simpa [hL] using hl 0 (by norm_num)
    have h2 : loc 2 = H := by simpa [hL] using hl 2 (by norm_num)
    have h3 : loc 3 = PB := by simpa [hL] using hl 3 (by norm_num)
    refine Ends.callThen (hq j hj μc hw hfr) (fun r μ'' ⟨hr, hkeep⟩ => ?_)
      ⟨by simp, by simp [Expr.val, h2, h3, h4]⟩ hd (by simp [Expr.cost]; omega)
    subst hr
    have hAj : A + j < PB := by omega
    refine Ends.storeLast ?_ ⟨⟨trivial, trivial, ?_⟩, trivial, ?_⟩ (by simp [Expr.cost]; omega)
    · have ea : ((v 0 +' v 4).val ⟨Function.update loc 5 (val j), μ''⟩).toNat = A + j := by
        simp only [Expr.val, Op.eval, Function.update_apply]
        simp [h0, h4]
      have ee : (v 5).val ⟨Function.update loc 5 (val j), μ''⟩ = val j := by simp [Expr.val]
      rw [ea, ee]
      refine ⟨by simp [Function.update_apply, h4], fun t ht => ?_, fun i' hi' => ?_,
        fun x hx hx' => ?_⟩
      · simp only [Function.update_apply]
        rw [if_neg (by omega), if_neg (by omega)]; exact hl t ht
      · simp only [Function.update_apply]
        by_cases h : i' = j
        · subst h; simp
        · rw [if_neg (by omega), hkeep _ (by omega)]; exact hw i' (by omega)
      · simp only [Function.update_apply]
        rw [if_neg (by omega), hkeep x hx]; exact hfr x hx (by omega)
    · simp only [Expr.val, Op.eval, Function.update_apply, abs_le]
      simp [h0, h4]; constructor <;> push_cast <;> omega
    · simp only [Limits.Addr, Expr.val, Op.eval, Function.update_apply]
      simp [h0, h4]; constructor <;> push_cast <;> omega

/-! ## The call-scatter loop -/

/-- The call-scatter loop: args `[A, n, H, PB]`: `for i < n: t := q(H, PB, i) ; A[t] := n − i`. -/
def sr2lake3ScatBody (q : ℕ) : Stmt :=
  Stmt.for 4 (v 1) (.call q [v 2, v 3, v 4] 5 ;; .store (v 0 +' v 5) (v 1 -' v 4)) ;; .set 0 (k 0)

/-- The cells after `i` rounds of the scatter (address function `adr`, start cells `c0`). -/
def sr2lake3Sc (n : ℕ) (adr : ℕ → ℕ) (c0 : ℕ → ℤ) : ℕ → ℕ → ℤ
  | 0, x => c0 x
  | i + 1, x => if adr i = x then ((n - i : ℕ) : ℤ) else sr2lake3Sc n adr c0 i x

set_option maxHeartbeats 1000000 in
/-- **The call-scatter loop.** Every call returns an address `adr i < K` and keeps the memory
below `PB`; the region `[A, A + K)` lies below `PB`. -/
theorem sr2lake3Scat_meets {lim : Limits} {P : Program} {p d q : ℕ}
    (hp : P[p]? = some (sr2lake3ScatBody q)) {μ : ℕ → ℤ} {A n K H PB tq : ℕ} (adr : ℕ → ℕ)
    (hAP : A + K ≤ PB) (hsp : PB ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word)
    (hnw : (n : ℤ) ≤ lim.word) (hd : d < lim.depth) (hadr : ∀ i < n, adr i < K)
    (hq : ∀ i < n, ∀ μc : ℕ → ℤ, (∀ x < PB, (x < A ∨ A + K ≤ x) → μc x = μ x) →
      Meets lim P q (d + 1) [(H : ℤ), (PB : ℤ), (i : ℤ)] μc tq
        fun r μ'' => r = (adr i : ℤ) ∧ ∀ x < PB, μ'' x = μc x) :
    Meets lim P p d [(A : ℤ), (n : ℤ), (H : ℤ), (PB : ℤ)] μ (sr2lake3FillT n tq) fun r μ' =>
      r = 0 ∧ (∀ x < K, μ' (A + x) = sr2lake3Sc n adr (fun x => μ (A + x)) n x) ∧
        ∀ x < PB, (x < A ∨ A + K ≤ x) → μ' x = μ x := by
  refine Meets.of_body hp ?_
  set L : List ℤ := [(A : ℤ), (n : ℤ), (H : ℤ), (PB : ℤ)] with hL
  let I : ℕ → State → Prop := fun i σ => (∀ t < 4, σ.loc t = L.getD t 0) ∧
    (∀ x < K, σ.mem (A + x) = sr2lake3Sc n adr (fun x => μ (A + x)) i x) ∧
    (∀ x < PB, (x < A ∨ A + K ≤ x) → σ.mem x = μ x)
  refine Ends.next (n * (tq + 29) + 6)
    (Ends.forVar I n (fun _ => tq + 21) ?start ?round ?done ?bound hnw ?time) (by
      unfold sr2lake3FillT; simp [Expr.cost]; have : n * (tq + 30) = n * (tq + 29) + n := by ring
      omega)
  case time =>
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, Expr.cost]
    nlinarith
  case start =>
    refine ⟨fun t ht => ?_, fun x _ => rfl, fun x _ _ => rfl⟩
    simp only [Function.update_apply]
    rw [if_neg (by omega)]; rfl
  case bound =>
    rintro j σ - - ⟨hl, -, -⟩
    have h1 := hl 1 (by norm_num)
    exact ⟨trivial, by simpa [Expr.val, hL] using h1⟩
  case done =>
    rintro σ - ⟨-, hw, hfr⟩
    obtain ⟨loc, μc⟩ := σ
    exact Ends.setLast ⟨by simp [Expr.val], hw, hfr⟩ (by simp [Expr.Safe]; omega)
      (by unfold sr2lake3FillT; simp [Expr.cost]
          have : n * (tq + 30) = n * (tq + 29) + n := by ring
          omega)
  case round =>
    rintro j σ hj h4 ⟨hl, hw, hfr⟩
    obtain ⟨loc, μc⟩ := σ
    simp only at h4 hl hw hfr
    have h0 : loc 0 = A := by simpa [hL] using hl 0 (by norm_num)
    have h1 : loc 1 = n := by simpa [hL] using hl 1 (by norm_num)
    have h2 : loc 2 = H := by simpa [hL] using hl 2 (by norm_num)
    have h3 : loc 3 = PB := by simpa [hL] using hl 3 (by norm_num)
    refine Ends.callThen (hq j hj μc hfr) (fun r μ'' ⟨hr, hkeep⟩ => ?_)
      ⟨by simp, by simp [Expr.val, h2, h3, h4]⟩ hd (by simp [Expr.cost]; omega)
    subst hr
    have hAj : A + adr j < PB := by have := hadr j hj; omega
    refine Ends.storeLast ?_ ⟨⟨trivial, trivial, ?_⟩, ⟨trivial, trivial, ?_⟩, ?_⟩
      (by simp [Expr.cost]; omega)
    · have ea : ((v 0 +' v 5).val ⟨Function.update loc 5 (adr j : ℤ), μ''⟩).toNat = A + adr j := by
        simp only [Expr.val, Op.eval, Function.update_apply]
        simp [h0]
      have ee : (v 1 -' v 4).val ⟨Function.update loc 5 (adr j : ℤ), μ''⟩ = ((n - j : ℕ) : ℤ) := by
        simp only [Expr.val, Op.eval, Function.update_apply]
        simp [h1, h4]; omega
      rw [ea, ee]
      refine ⟨by simp [Function.update_apply, h4], fun t ht => ?_, fun x hx => ?_,
        fun x hx hx' => ?_⟩
      · simp only [Function.update_apply]
        rw [if_neg (by omega), if_neg (by omega)]; exact hl t ht
      · simp only [Function.update_apply, sr2lake3Sc]
        by_cases h : adr j = x
        · subst h; simp
        · rw [if_neg (by omega), if_neg h, hkeep _ (by omega)]; exact hw x hx
      · simp only [Function.update_apply]
        rw [if_neg (by have := hadr j hj; omega), hkeep x hx]; exact hfr x hx hx'
    · simp only [Expr.val, Op.eval, Function.update_apply, abs_le]
      simp [h0]; constructor <;> push_cast <;> omega
    · simp only [Expr.val, Op.eval, Function.update_apply, abs_le]
      simp [h1, h4]; constructor <;> push_cast <;> omega
    · simp only [Limits.Addr, Expr.val, Op.eval, Function.update_apply]
      simp [h0]; constructor <;> push_cast <;> omega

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
# W16(a) affine kind RAM, wTups top: a fill stage (`ModSr2LayAffineKindRamTuTopSt`)

Prefix `sr2lake3s`. Generic. A **stage** stores a header and then calls a fill:
`sr2lake3sStBody fp K`, args `[A, n, H, PB, h₀, …, h_{K−1}]`:

    H[s] := h_s  (s < K) ;  return fp(A, n, H, PB)

**`sr2lake3s_st_meets`**: if the fill `fp` meets `R` from every memory that holds the header at
`H` and agrees with the start memory elsewhere, the stage meets `R` (time `T + 10 K + 20`).
Every table of the wTups adapter is one stage: a header list (computed by the caller as Light
expressions over its locals) and one of the fill lemmas (TOFF, TT, SIG, PV/PJ/SB, …).
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The stores `H[s'] := arg (4 + s')` for `s' = s, …, s + K − 1`, then the fill call. -/
def sr2lake3sStS (fp : ℕ) : ℕ → ℕ → Stmt
  | _, 0 => .call fp [v 0, v 1, v 2, v 3] 0
  | s, K + 1 => .store (v 2 +' k s) (v (4 + s)) ;; sr2lake3sStS fp (s + 1) K

/-- The stage body. -/
def sr2lake3sStBody (fp K : ℕ) : Stmt := sr2lake3sStS fp 0 K

/-- The args of a stage. -/
def sr2lake3sStArgs (A n H PB : ℕ) (hv : List ℕ) : List ℤ :=
  [(A : ℤ), (n : ℤ), (H : ℤ), (PB : ℤ)] ++ hv.map fun x : ℕ => (x : ℤ)

theorem sr2lake3s_frame_getD {A n H PB : ℕ} {hv : List ℕ} {s : ℕ} (hs : s < hv.length) :
    frame (sr2lake3sStArgs A n H PB hv) (4 + s) = (hv.getD s 0 : ℤ) := by
  simp only [frame, sr2lake3sStArgs]
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp), List.getElem?_map]
  simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Nat.add_sub_cancel_left]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hs]
  simp

theorem sr2lake3s_frame_lt {A n H PB : ℕ} {hv : List ℕ} :
    frame (sr2lake3sStArgs A n H PB hv) 0 = A ∧ frame (sr2lake3sStArgs A n H PB hv) 1 = n ∧
      frame (sr2lake3sStArgs A n H PB hv) 2 = H ∧ frame (sr2lake3sStArgs A n H PB hv) 3 = PB := by
  simp [frame, sr2lake3sStArgs]

set_option maxHeartbeats 1000000 in
theorem sr2lake3s_stS {lim : Limits} {P : Program} {d fp : ℕ} {A n H PB : ℕ} {hv : List ℕ}
    {T : ℕ} {R : ℤ → (ℕ → ℤ) → Prop} {μ0 : ℕ → ℤ}
    (hfill : ∀ μ1 : ℕ → ℤ, (∀ s < hv.length, μ1 (H + s) = (hv.getD s 0 : ℤ)) →
      (∀ x, (x < H ∨ H + hv.length ≤ x) → μ1 x = μ0 x) →
      Meets lim P fp (d + 1) [(A : ℤ), (n : ℤ), (H : ℤ), (PB : ℤ)] μ1 T R)
    (hHs : H + hv.length ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word) (hd : d < lim.depth) :
    ∀ K s (μc : ℕ → ℤ), s + K = hv.length → (∀ s' < s, μc (H + s') = (hv.getD s' 0 : ℤ)) →
      (∀ x, (x < H ∨ H + s ≤ x) → μc x = μ0 x) →
      Ends lim P d (sr2lake3sStS fp s K) ⟨frame (sr2lake3sStArgs A n H PB hv), μc⟩
        (T + 10 * K + 20) fun σ => R (σ.loc 0) σ.mem := by
  obtain ⟨f0, f1, f2, f3⟩ := sr2lake3s_frame_lt (A := A) (n := n) (H := H) (PB := PB) (hv := hv)
  intro K
  induction K with
  | zero =>
    intro s μc hs h1 h2
    simp only [Nat.add_zero] at hs
    subst hs
    refine Ends.callLast (hfill μc h1 h2) (fun r μ' hr => by simpa using hr) ⟨?_, ?_⟩ hd ?_
    · intro e he; simp at he; rcases he with rfl | rfl | rfl | rfl <;> trivial
    · simp only [List.map, Expr.val, f0, f1, f2, f3]
    · simp [Expr.cost]; omega
  | succ K ih =>
    intro s μc hs h1 h2
    have hsl : s < hv.length := by omega
    have hav : ((v 2 +' k s).val ⟨frame (sr2lake3sStArgs A n H PB hv), μc⟩) = ((H + s : ℕ) : ℤ) := by
      simp only [Expr.val, Op.eval, f2]; push_cast; ring
    have hev : ((v (4 + s)).val ⟨frame (sr2lake3sStArgs A n H PB hv), μc⟩) = (hv.getD s 0 : ℤ) := by
      simp only [Expr.val]; exact sr2lake3s_frame_getD hsl
    have hHw : ((H + s : ℕ) : ℤ) ≤ lim.word :=
      le_trans (by exact_mod_cast (show H + s ≤ lim.space by omega)) hsw
    refine Ends.storeThen ?_ ⟨⟨trivial, by simp [Expr.Safe]; omega, ?_⟩, trivial, ?_⟩ (by
      simp [Expr.cost])
    · rw [hav, hev, Int.toNat_natCast]
      refine (ih (s + 1) _ (by omega) (fun s' hs' => ?_) (fun x hx => ?_)).mono (by
        simp [Expr.cost]; omega) fun _ h => h
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hs' with h | rfl
        · rw [Function.update_of_ne (by omega)]; exact h1 s' h
        · simp
      · rw [Function.update_of_ne (by omega)]; exact h2 x (by omega)
    · simp only [Expr.val, Op.eval, f2]
      have : ((H : ℤ) + (s : ℤ)) = ((H + s : ℕ) : ℤ) := by push_cast; ring
      rw [this, abs_of_nonneg (by positivity)]; exact hHw
    · rw [hav]; exact ⟨by positivity, by exact_mod_cast (show H + s < lim.space by omega)⟩

/-- **A fill stage.** -/
theorem sr2lake3s_st_meets {lim : Limits} {P : Program} {p d fp : ℕ} {A n H PB : ℕ}
    {hv : List ℕ} (hp : P[p]? = some (sr2lake3sStBody fp hv.length))
    {T : ℕ} {R : ℤ → (ℕ → ℤ) → Prop} {μ : ℕ → ℤ}
    (hfill : ∀ μ1 : ℕ → ℤ, (∀ s < hv.length, μ1 (H + s) = (hv.getD s 0 : ℤ)) →
      (∀ x, (x < H ∨ H + hv.length ≤ x) → μ1 x = μ x) →
      Meets lim P fp (d + 1) [(A : ℤ), (n : ℤ), (H : ℤ), (PB : ℤ)] μ1 T R)
    (hHs : H + hv.length ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word) (hd : d < lim.depth) :
    Meets lim P p d (sr2lake3sStArgs A n H PB hv) μ (T + 10 * hv.length + 20) R :=
  Meets.of_body hp (sr2lake3s_stS hfill hHs hsw hd hv.length 0 μ (by omega)
    (fun s' hs' => absurd hs' (by omega)) (fun x _ => rfl))

end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section


/-!
# Nested kind RAM, wTups front end: the call-scatter loop with values (`ModSr2LayNestedKindRamTuSv`)

Prefix `sr2lnkrtTuSv`. Generic.
`sr2lnkrtTuSvBody q₁ q₂`, args `[A, n, H, PB]`:

    for i < n: t := q₁(H, PB, i) ; u := q₂(H, PB, i) ; A[t] := u

**`sr2lnkrtTuSv_meets`**: if the calls return `adr i < K` and `val i` and keep the memory below
`PB` (at any memory that agrees with the start memory below `PB` outside `[A, A + K)`), the cells
of `[A, A + K)` end as `sr2lnkrtTuSvC` (last write wins). **`sr2lnkrtTuSv_final`**: a cell that
some round writes, where all writers agree on `V`, ends as `V`. Time `n (2 tq + 40) + 10`.
Used for the RPB blocks (writers of one cell agree, `sr2lnkrtTuFe_rv_agree`) and for
representatives (`REP[τ] := q`).
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- The call-scatter loop with values: counter local `4`, address local `5`, value local `6`. -/
def sr2lnkrtTuSvBody (q₁ q₂ : ℕ) : Stmt :=
  Stmt.for 4 (v 1) (.call q₁ [v 2, v 3, v 4] 5 ;; .call q₂ [v 2, v 3, v 4] 6 ;;
    .store (v 0 +' v 5) (v 6)) ;; .set 0 (k 0)

/-- Time of the loop. -/
def sr2lnkrtTuSvT (n tq : ℕ) : ℕ := n * (2 * tq + 40) + 10

/-- The cells after `i` rounds. -/
def sr2lnkrtTuSvC (adr : ℕ → ℕ) (val : ℕ → ℤ) (c0 : ℕ → ℤ) : ℕ → ℕ → ℤ
  | 0, x => c0 x
  | i + 1, x => if adr i = x then val i else sr2lnkrtTuSvC adr val c0 i x

/-- **A written cell whose writers agree.** -/
theorem sr2lnkrtTuSv_final {adr : ℕ → ℕ} {val : ℕ → ℤ} {c0 : ℕ → ℤ} {x : ℕ} {V : ℤ} :
    ∀ n, (∃ i < n, adr i = x) → (∀ i < n, adr i = x → val i = V) →
      sr2lnkrtTuSvC adr val c0 n x = V
  | 0, ⟨_, hi, _⟩, _ => absurd hi (Nat.not_lt_zero _)
  | n + 1, ⟨i, hi, hx⟩, hv => by
    simp only [sr2lnkrtTuSvC]
    by_cases h : adr n = x
    · rw [if_pos h]; exact hv n (Nat.lt_succ_self n) h
    · rw [if_neg h]
      have hin : i < n := by
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h' | h'
        · exact h'
        · subst h'; exact absurd hx h
      exact sr2lnkrtTuSv_final n ⟨i, hin, hx⟩ fun j hj => hv j (Nat.lt_succ_of_lt hj)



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
# Shared-rows 2.8532298: kind RAM library, small array loops for the tuple writer
(`ModSr2LayKindRamLibTupsFill`)

Prefix `sr2lkrt`. Three one-store loops:
* `sr2lkrtFillBody` args `[A, n, c, e]`: `A[i] := c + e·i` (`sr2lkrtFill_meets`);
* `sr2lkrtGatherBody` args `[n, DST, SRC, IDX]`: `DST[j] := SRC[IDX[j]]` (`sr2lkrtGather_meets`);
* `sr2lkrtShiftBody` args `[n, DST, SRC, b]`: `DST[j] := SRC[j] − b` (`sr2lkrtShift_meets`).
Each writes exactly `[DST, DST + n)` (resp. `[A, A + n)`), time `30 n + 10`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- Args `[A, n, c, e]`; local `4` the counter. -/
def sr2lkrtFillBody : Stmt :=
  Stmt.for 4 (v 1) (.store (v 0 +' v 4) (v 2 +' v 3 *' v 4)) ;;
  .set 0 (k 0)

/-- Args `[n, DST, SRC, IDX]`; local `4` the counter. -/
def sr2lkrtGatherBody : Stmt :=
  Stmt.for 4 (v 0) (.store (v 1 +' v 4) (M (v 2 +' M (v 3 +' v 4)))) ;;
  .set 0 (k 0)

/-- Args `[n, DST, SRC, b]`; local `4` the counter. -/
def sr2lkrtShiftBody : Stmt :=
  Stmt.for 4 (v 0) (.store (v 1 +' v 4) (M (v 2 +' v 4) -' v 3)) ;;
  .set 0 (k 0)

/-- Time of the three loops. -/
def sr2lkrtLoopT (n : ℕ) : ℕ := 30 * n + 10

/-- The generic one-store loop: `M[D + i] := val i` for `i < n`, where the stored expression
evaluates to `val i` in any state whose memory agrees with `μ` outside `[D, D + i)`. -/
theorem sr2lkrt_loop1 {lim : Limits} {P : Program} {d : ℕ} {A : List ℤ} {μ : ℕ → ℤ}
    {D n : ℕ} {hi ea ev : Expr} (val : ℕ → ℤ)
    (hn : (n : ℤ) ≤ lim.word) (hDn : D + n ≤ lim.space)
    (hcost : ea.cost + ev.cost ≤ 20) (hcost' : hi.cost ≤ 1)
    (hhi : ∀ (loc μc : ℕ → ℤ), (∀ t < 4, loc t = A.getD t 0) →
      hi.Safe lim ⟨loc, μc⟩ ∧ hi.val ⟨loc, μc⟩ = n)
    (hea : ∀ (loc μc : ℕ → ℤ) (i : ℕ), i < n → (∀ t < 4, loc t = A.getD t 0) → loc 4 = i →
      ea.Safe lim ⟨loc, μc⟩ ∧ ea.val ⟨loc, μc⟩ = ((D + i : ℕ) : ℤ))
    (hev : ∀ (loc μc : ℕ → ℤ) (i : ℕ), i < n → (∀ t < 4, loc t = A.getD t 0) → loc 4 = i →
      (∀ x, x < D ∨ D + i ≤ x → μc x = μ x) →
      ev.Safe lim ⟨loc, μc⟩ ∧ ev.val ⟨loc, μc⟩ = val i) :
    Ends lim P d (Stmt.for 4 hi (.store ea ev) ;; .set 0 (k 0)) ⟨frame A, μ⟩
      (sr2lkrtLoopT n) fun σ' => σ'.loc 0 = 0 ∧ (∀ i < n, σ'.mem (D + i) = val i) ∧
        ∀ x, x < D ∨ D + n ≤ x → σ'.mem x = μ x := by
  have hw0 : (0 : ℤ) ≤ lim.word := le_trans (Int.natCast_nonneg n) hn
  let I : ℕ → State → Prop := fun i σ => ∃ (loc μc : ℕ → ℤ), σ = ⟨loc, μc⟩ ∧
    (∀ t < 4, loc t = A.getD t 0) ∧ (∀ i' < i, μc (D + i') = val i') ∧
    (∀ x, x < D ∨ D + i ≤ x → μc x = μ x)
  refine Ends.next (29 * n + 6)
    (Ends.forVar I n (fun _ => 21) ?start ?round ?done ?bound hn
      (by simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]
          have := hcost'; nlinarith)) (by unfold sr2lkrtLoopT; omega)
  case start =>
    refine ⟨_, μ, rfl, fun t ht => ?_, fun i' hi' => absurd hi' (by omega), fun _ _ => rfl⟩
    simp only [Function.update_apply]
    rw [if_neg (by omega)]; rfl
  case bound =>
    rintro i σ - - ⟨loc, μc, rfl, hl, -⟩
    exact hhi loc μc hl
  case done =>
    rintro σ - ⟨loc, μc, rfl, hl, hw, hfr⟩
    exact Ends.setLast ⟨by simp [Expr.val], hw, hfr⟩ (by simp [Expr.Safe]; omega)
      (by simp [Expr.cost, sr2lkrtLoopT]; omega)
  case round =>
    rintro i σ hi h4 ⟨loc, μc, rfl, hl, hw, hfr⟩
    replace h4 : loc 4 = i := h4
    obtain ⟨sa, va⟩ := hea loc μc i hi hl h4
    obtain ⟨se, ve⟩ := hev loc μc i hi hl h4 (fun x hx => hfr x (by omega))
    have hDi : D + i < lim.space := by omega
    refine Ends.storeLast ?_ ⟨sa, se, ?_⟩ (by omega)
    · rw [va, ve, Int.toNat_natCast]
      refine ⟨h4, _, _, rfl, fun t ht => ?_, fun i' hi' => ?_, fun x hx => ?_⟩
      · simp only [Function.update_apply]; rw [if_neg (by omega)]; exact hl t ht
      · simp only [Function.update_apply]
        by_cases h : i' = i
        · subst h; simp
        · rw [if_neg (by omega)]; exact hw i' (by omega)
      · simp only [Function.update_apply]
        rw [if_neg (by omega)]; exact hfr x (by omega)
    · rw [va]; simp only [Limits.Addr]; constructor <;> push_cast <;> omega


/-- **Fill** `A[i] := c + e·i`. -/
theorem sr2lkrtFill_meets {lim : Limits} {P : Program} {p d : ℕ}
    (hp : P[p]? = some sr2lkrtFillBody) {μ : ℕ → ℤ} {A n c e : ℕ}
    (hsp : A + n ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word)
    (hw : ((c + e * n : ℕ) : ℤ) ≤ lim.word) :
    Meets lim P p d [(A : ℤ), (n : ℤ), (c : ℤ), (e : ℤ)] μ (sr2lkrtLoopT n) fun r μ' =>
      r = 0 ∧ (∀ i < n, μ' (A + i) = ((c + e * i : ℕ) : ℤ)) ∧
        ∀ x, x < A ∨ A + n ≤ x → μ' x = μ x := by
  refine Meets.of_body hp ?_
  have hn : (n : ℤ) ≤ lim.word := by
    have : (n : ℤ) ≤ lim.space := by exact_mod_cast (show n ≤ lim.space by omega)
    omega
  have hcw : ∀ i ≤ n, (c : ℤ) + (e : ℤ) * (i : ℤ) ≤ lim.word := by
    intro i hi
    have : c + e * i ≤ c + e * n := by have := Nat.mul_le_mul_left e hi; omega
    have : ((c + e * i : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast this) hw
    push_cast at this; exact this
  have he0 : (0 : ℤ) ≤ (e : ℤ) := Nat.cast_nonneg _
  have hc0 : (0 : ℤ) ≤ (c : ℤ) := Nat.cast_nonneg _
  refine sr2lkrt_loop1 (A := [(A : ℤ), (n : ℤ), (c : ℤ), (e : ℤ)])
    (fun i => ((c + e * i : ℕ) : ℤ)) hn hsp (by simp [Expr.cost]) (by simp [Expr.cost])
    (fun loc μc hl => ?_) (fun loc μc i hi hl h4 => ?_) (fun loc μc i hi hl h4 _ => ?_)
  · have h1 := hl 1 (by norm_num); simp at h1
    exact ⟨trivial, by simp [Expr.val, h1]⟩
  · have h0 := hl 0 (by norm_num); simp at h0
    refine ⟨⟨trivial, trivial, ?_⟩, by simp [Expr.val, Op.eval, h0, h4]⟩
    simp only [Expr.val, Op.eval, h0, h4, abs_le]; push_cast; constructor <;> omega
  · have h2 := hl 2 (by norm_num); have h3 := hl 3 (by norm_num); simp at h2 h3
    have hi' := hcw i hi.le
    have hei : (0 : ℤ) ≤ (e : ℤ) * (i : ℤ) := by positivity
    refine ⟨⟨trivial, ⟨trivial, trivial, ?_⟩, ?_⟩, by simp [Expr.val, Op.eval, h2, h3, h4]⟩
    · simp only [Expr.val, Op.eval, h3, h4, abs_le]; constructor <;> linarith
    · simp only [Expr.val, Op.eval, h2, h3, h4, abs_le]; constructor <;> linarith

/-- **Gather** `DST[j] := SRC[IDX[j]]`. -/
theorem sr2lkrtGather_meets {lim : Limits} {P : Program} {p d : ℕ}
    (hp : P[p]? = some sr2lkrtGatherBody) {μ : ℕ → ℤ} {n DST SRC IDX : ℕ} (idx : ℕ → ℕ)
    (hsp : DST + n ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word) (hI : IDX + n ≤ DST)
    (hidx : ∀ j < n, μ (IDX + j) = (idx j : ℤ) ∧ SRC + idx j < DST ∧ |μ (SRC + idx j)| ≤ lim.word) :
    Meets lim P p d [(n : ℤ), (DST : ℤ), (SRC : ℤ), (IDX : ℤ)] μ (sr2lkrtLoopT n) fun r μ' =>
      r = 0 ∧ (∀ j < n, μ' (DST + j) = μ (SRC + idx j)) ∧
        ∀ x, x < DST ∨ DST + n ≤ x → μ' x = μ x := by
  refine Meets.of_body hp ?_
  have hn : (n : ℤ) ≤ lim.word := by
    have : (n : ℤ) ≤ lim.space := by exact_mod_cast (show n ≤ lim.space by omega)
    omega
  refine sr2lkrt_loop1 (A := [(n : ℤ), (DST : ℤ), (SRC : ℤ), (IDX : ℤ)])
    (fun j => μ (SRC + idx j)) hn hsp (by simp [Expr.cost]) (by simp [Expr.cost])
    (fun loc μc hl => ?_) (fun loc μc i hi hl h4 => ?_) (fun loc μc i hi hl h4 hfr => ?_)
  · have h0 := hl 0 (by norm_num); simp at h0
    exact ⟨trivial, by simp [Expr.val, h0]⟩
  · have h1 := hl 1 (by norm_num); simp at h1
    refine ⟨⟨trivial, trivial, ?_⟩, by simp [Expr.val, Op.eval, h1, h4]⟩
    simp only [Expr.val, Op.eval, h1, h4, abs_le]; push_cast; constructor <;> omega
  · have h2 := hl 2 (by norm_num); have h3 := hl 3 (by norm_num); simp at h2 h3
    obtain ⟨hix, hsx, hwx⟩ := hidx i hi
    have r1 : μc (IDX + i) = (idx i : ℤ) := by rw [hfr _ (Or.inl (by omega))]; exact hix
    have r2 : μc (SRC + idx i) = μ (SRC + idx i) := hfr _ (Or.inl (by omega))
    have e1 : (M (v 3 +' v 4)).val ⟨loc, μc⟩ = (idx i : ℤ) := by
      simp only [Expr.val, Op.eval, h3, h4]
      rw [show ((IDX : ℤ) + (i : ℤ)).toNat = IDX + i by omega, r1]
    have s1 : (M (v 3 +' v 4)).Safe lim ⟨loc, μc⟩ := by
      refine ⟨⟨trivial, trivial, ?_⟩, ?_⟩
      · simp only [Expr.val, Op.eval, h3, h4, abs_le]; push_cast; constructor <;> omega
      · simp only [Limits.Addr, Expr.val, Op.eval, h3, h4]; constructor <;> push_cast <;> omega
    have e2 : (v 2 +' M (v 3 +' v 4)).val ⟨loc, μc⟩ = ((SRC + idx i : ℕ) : ℤ) := by
      show (v 2).val ⟨loc, μc⟩ + (M (v 3 +' v 4)).val ⟨loc, μc⟩ = _
      rw [e1]; simp [Expr.val, h2]
    refine ⟨⟨⟨trivial, s1, ?_⟩, ?_⟩, ?_⟩
    · show |(v 2 +' M (v 3 +' v 4)).val ⟨loc, μc⟩| ≤ lim.word
      rw [e2, abs_le]; push_cast; constructor <;> omega
    · show lim.Addr ((v 2 +' M (v 3 +' v 4)).val ⟨loc, μc⟩)
      rw [e2]; simp only [Limits.Addr]
      constructor <;> push_cast <;> omega
    · show μc ((v 2 +' M (v 3 +' v 4)).val ⟨loc, μc⟩).toNat = _
      rw [e2, Int.toNat_natCast, r2]

/-- **Shift** `DST[j] := SRC[j] − b`. -/
theorem sr2lkrtShift_meets {lim : Limits} {P : Program} {p d : ℕ}
    (hp : P[p]? = some sr2lkrtShiftBody) {μ : ℕ → ℤ} {n DST SRC : ℕ} {b : ℤ}
    (hsp : DST + n ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word) (hS : SRC + n ≤ DST)
    (hb : 0 ≤ b ∧ b ≤ lim.word) (hv : ∀ j < n, 0 ≤ μ (SRC + j) ∧ μ (SRC + j) ≤ lim.word) :
    Meets lim P p d [(n : ℤ), (DST : ℤ), (SRC : ℤ), b] μ (sr2lkrtLoopT n) fun r μ' =>
      r = 0 ∧ (∀ j < n, μ' (DST + j) = μ (SRC + j) - b) ∧
        ∀ x, x < DST ∨ DST + n ≤ x → μ' x = μ x := by
  refine Meets.of_body hp ?_
  have hn : (n : ℤ) ≤ lim.word := by
    have : (n : ℤ) ≤ lim.space := by exact_mod_cast (show n ≤ lim.space by omega)
    omega
  refine sr2lkrt_loop1 (A := [(n : ℤ), (DST : ℤ), (SRC : ℤ), b])
    (fun j => μ (SRC + j) - b) hn hsp (by simp [Expr.cost]) (by simp [Expr.cost])
    (fun loc μc hl => ?_) (fun loc μc i hi hl h4 => ?_) (fun loc μc i hi hl h4 hfr => ?_)
  · have h0 := hl 0 (by norm_num); simp at h0
    exact ⟨trivial, by simp [Expr.val, h0]⟩
  · have h1 := hl 1 (by norm_num); simp at h1
    refine ⟨⟨trivial, trivial, ?_⟩, by simp [Expr.val, Op.eval, h1, h4]⟩
    simp only [Expr.val, Op.eval, h1, h4, abs_le]; push_cast; constructor <;> omega
  · have h2 := hl 2 (by norm_num); have h3 := hl 3 (by norm_num); simp at h2 h3
    have r1 : μc (SRC + i) = μ (SRC + i) := hfr _ (Or.inl (by omega))
    have hvi := hv i hi
    have e1 : (M (v 2 +' v 4)).val ⟨loc, μc⟩ = μ (SRC + i) := by
      simp only [Expr.val, Op.eval, h2, h4]
      rw [show ((SRC : ℤ) + (i : ℤ)).toNat = SRC + i by omega, r1]
    have s1 : (M (v 2 +' v 4)).Safe lim ⟨loc, μc⟩ := by
      refine ⟨⟨trivial, trivial, ?_⟩, ?_⟩
      · simp only [Expr.val, Op.eval, h2, h4, abs_le]; push_cast; constructor <;> omega
      · simp only [Limits.Addr, Expr.val, Op.eval, h2, h4]; constructor <;> push_cast <;> omega
    refine ⟨⟨s1, trivial, ?_⟩, ?_⟩
    · show |(M (v 2 +' v 4)).val ⟨loc, μc⟩ - (v 3).val ⟨loc, μc⟩| ≤ lim.word
      rw [e1]; simp only [Expr.val, h3, abs_le]; constructor <;> linarith
    · show (M (v 2 +' v 4)).val ⟨loc, μc⟩ - (v 3).val ⟨loc, μc⟩ = _
      rw [e1]; simp [Expr.val, h3]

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
# Shared-rows 2.8532298: kind RAM library, prefix sums of differences
(`ModSr2LayKindRamLibTupsPsd`)

Prefix `sr2lkrt`. `sr2lkrtPsdBody` args `[n, DST, S1, S2]`: `DST[r] := Σ_{r' < r} (S2[r'] − S1[r'])`
for `r ≤ n`, returns the total (`sr2lkrtPsd_meets`). Used for the global slot offsets (the
histogram against a zero array) and for the per-tuple read offsets (row ends minus row starts).
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- Args `[n, DST, S1, S2]`; locals `4` the counter, `5` the running sum. -/
def sr2lkrtPsdBody : Stmt :=
  .set 5 (k 0) ;;
  Stmt.for 4 (v 0)
    (.store (v 1 +' v 4) (v 5) ;;
     .set 5 (v 5 -' M (v 2 +' v 4) +' M (v 3 +' v 4))) ;;
  .store (v 1 +' v 0) (v 5) ;;
  .set 0 (v 5)

/-- Time of `sr2lkrtPsdBody`. -/
def sr2lkrtPsdT (n : ℕ) : ℕ := 50 * n + 40

/-- Prefix sums. -/
def sr2lkrtPre (dd : ℕ → ℕ) (r : ℕ) : ℕ := ∑ r' ∈ Finset.range r, dd r'

theorem sr2lkrtPre_succ (dd : ℕ → ℕ) (r : ℕ) : sr2lkrtPre dd (r + 1) = sr2lkrtPre dd r + dd r :=
  Finset.sum_range_succ _ _

theorem sr2lkrtPre_mono (dd : ℕ → ℕ) {r r' : ℕ} (h : r ≤ r') : sr2lkrtPre dd r ≤ sr2lkrtPre dd r' :=
  Finset.sum_le_sum_of_subset (by intro x hx; simp at hx ⊢; omega)

set_option maxHeartbeats 4000000 in
/-- **Prefix sums of differences.** -/
theorem sr2lkrtPsd_meets {lim : Limits} {P : Program} {p d : ℕ}
    (hp : P[p]? = some sr2lkrtPsdBody) {μ : ℕ → ℤ} {n DST S1 S2 : ℕ} (dd : ℕ → ℕ)
    (hsp : DST + n + 1 ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word)
    (hS : S1 + n ≤ DST ∧ S2 + n ≤ DST)
    (hv : ∀ r < n, 0 ≤ μ (S1 + r) ∧ μ (S1 + r) ≤ lim.word ∧ 0 ≤ μ (S2 + r) ∧
      μ (S2 + r) ≤ lim.word ∧ μ (S2 + r) - μ (S1 + r) = (dd r : ℤ))
    (htot : (sr2lkrtPre dd n : ℤ) ≤ lim.word) :
    Meets lim P p d [(n : ℤ), (DST : ℤ), (S1 : ℤ), (S2 : ℤ)] μ (sr2lkrtPsdT n) fun r μ' =>
      r = (sr2lkrtPre dd n : ℤ) ∧ (∀ r ≤ n, μ' (DST + r) = (sr2lkrtPre dd r : ℤ)) ∧
        ∀ x, x < DST ∨ DST + n + 1 ≤ x → μ' x = μ x := by
  refine Meets.of_body hp ?_
  unfold sr2lkrtPsdBody
  set A : List ℤ := [(n : ℤ), (DST : ℤ), (S1 : ℤ), (S2 : ℤ)] with hA
  have hn : (n : ℤ) ≤ lim.word := by
    have : (n : ℤ) ≤ lim.space := by exact_mod_cast (show n ≤ lim.space by omega)
    omega
  have hpre : ∀ r ≤ n, (sr2lkrtPre dd r : ℤ) ≤ lim.word := fun r hr =>
    le_trans (by exact_mod_cast sr2lkrtPre_mono dd hr) htot
  let I : ℕ → State → Prop := fun r σ => ∃ (loc μc : ℕ → ℤ), σ = ⟨loc, μc⟩ ∧
    (∀ t < 4, loc t = A.getD t 0) ∧ loc 5 = (sr2lkrtPre dd r : ℤ) ∧
    (∀ r' < r, μc (DST + r') = (sr2lkrtPre dd r' : ℤ)) ∧
    (∀ x, x < DST ∨ DST + r ≤ x → μc x = μ x)
  refine Ends.setThen ?_ (by simp [Expr.Safe]; omega) (by simp [Expr.cost, sr2lkrtPsdT])
  refine Ends.next (48 * n + 6)
    (Ends.forVar I n (fun _ => 40) ?start ?round ?done ?bound hn
      (by simp only [Expr.cost, Finset.sum_const, Finset.card_range, smul_eq_mul]; omega))
    (by simp [Expr.cost, sr2lkrtPsdT]; omega)
  case start =>
    refine ⟨_, _, rfl, fun t ht => ?_, by simp [sr2lkrtPre],
      fun r' hr' => absurd hr' (by omega), fun _ _ => rfl⟩
    simp only [Function.update_apply]
    rw [if_neg (by omega), if_neg (by omega)]; rfl
  case bound =>
    rintro r σ - - ⟨loc, μc, rfl, hl, -⟩
    have h0 := hl 0 (by norm_num); simp [hA] at h0
    exact ⟨trivial, by simp [Expr.val, h0]⟩
  case done =>
    rintro σ - ⟨loc, μc, rfl, hl, h5, hw, hfr⟩
    have h0 := hl 0 (by norm_num); have h1 := hl 1 (by norm_num); simp [hA] at h0 h1
    refine Ends.storeThen ?_ ⟨⟨trivial, trivial, ?_⟩, trivial, ?_⟩ (by simp [Expr.cost, sr2lkrtPsdT]; omega)
    · have ea : (v 1 +' v 0).val ⟨loc, μc⟩ = ((DST + n : ℕ) : ℤ) := by
        simp [Expr.val, Op.eval, h0, h1]
      rw [ea, Int.toNat_natCast]
      refine Ends.setLast ⟨by simp [Expr.val, h5], fun r hr => ?_, fun x hx => ?_⟩
        (by simp [Expr.Safe, h5]) (by simp [Expr.cost, sr2lkrtPsdT]; omega)
      · simp only [Function.update_apply, Expr.val, h5]
        by_cases hrn : r = n
        · subst hrn; simp
        · rw [if_neg (by omega)]; exact hw r (by omega)
      · simp only [Function.update_apply]; rw [if_neg (by omega)]; exact hfr x (by omega)
    · simp only [Expr.val, Op.eval, h0, h1, abs_le]; push_cast; constructor <;> omega
    · simp only [Limits.Addr, Expr.val, Op.eval, h0, h1]; constructor <;> push_cast <;> omega
  case round =>
    rintro r σ hr h4 ⟨loc, μc, rfl, hl, h5, hw, hfr⟩
    replace h4 : loc 4 = r := h4
    have h1 := hl 1 (by norm_num); have h2 := hl 2 (by norm_num); have h3 := hl 3 (by norm_num)
    simp [hA] at h1 h2 h3
    obtain ⟨a0, a1, b0, b1, hab⟩ := hv r hr
    have hpr := hpre r hr.le
    have hpr1 := hpre (r + 1) (by omega)
    rw [sr2lkrtPre_succ] at hpr1
    push_cast at hpr1
    refine Ends.storeThen ?_ ⟨⟨trivial, trivial, ?_⟩, trivial, ?_⟩ (by simp [Expr.cost])
    rotate_left
    · simp only [Expr.val, Op.eval, h1, h4, abs_le]; push_cast; constructor <;> omega
    · simp only [Limits.Addr, Expr.val, Op.eval, h1, h4]; constructor <;> push_cast <;> omega
    have ea : (v 1 +' v 4).val ⟨loc, μc⟩ = ((DST + r : ℕ) : ℤ) := by
      simp [Expr.val, Op.eval, h1, h4]
    rw [ea, Int.toNat_natCast]
    set μ1 := Function.update μc (DST + r) ((v 5).val ⟨loc, μc⟩) with hμ1
    have r1 : μ1 (S1 + r) = μ (S1 + r) := by
      rw [hμ1, Function.update_apply, if_neg (by omega)]; exact hfr _ (Or.inl (by omega))
    have r2 : μ1 (S2 + r) = μ (S2 + r) := by
      rw [hμ1, Function.update_apply, if_neg (by omega)]; exact hfr _ (Or.inl (by omega))
    have e2 : (M (v 2 +' v 4)).val ⟨loc, μ1⟩ = μ (S1 + r) := by
      simp only [Expr.val, Op.eval, h2, h4]
      rw [show ((S1 : ℤ) + (r : ℤ)).toNat = S1 + r by omega, r1]
    have e3 : (M (v 3 +' v 4)).val ⟨loc, μ1⟩ = μ (S2 + r) := by
      simp only [Expr.val, Op.eval, h3, h4]
      rw [show ((S2 : ℤ) + (r : ℤ)).toNat = S2 + r by omega, r2]
    have s2 : (M (v 2 +' v 4)).Safe lim ⟨loc, μ1⟩ := by
      refine ⟨⟨trivial, trivial, ?_⟩, ?_⟩
      · simp only [Expr.val, Op.eval, h2, h4, abs_le]; push_cast; constructor <;> omega
      · simp only [Limits.Addr, Expr.val, Op.eval, h2, h4]; constructor <;> push_cast <;> omega
    have s3 : (M (v 3 +' v 4)).Safe lim ⟨loc, μ1⟩ := by
      refine ⟨⟨trivial, trivial, ?_⟩, ?_⟩
      · simp only [Expr.val, Op.eval, h3, h4, abs_le]; push_cast; constructor <;> omega
      · simp only [Limits.Addr, Expr.val, Op.eval, h3, h4]; constructor <;> push_cast <;> omega
    have e5 : (v 5 -' M (v 2 +' v 4) +' M (v 3 +' v 4)).val ⟨loc, μ1⟩ =
        (sr2lkrtPre dd (r + 1) : ℤ) := by
      show (v 5).val ⟨loc, μ1⟩ - (M (v 2 +' v 4)).val ⟨loc, μ1⟩ + (M (v 3 +' v 4)).val ⟨loc, μ1⟩ = _
      rw [e2, e3, sr2lkrtPre_succ]; simp only [Expr.val, h5]; push_cast; linarith
    refine Ends.setLast ?_ ⟨⟨trivial, s2, ?_⟩, s3, ?_⟩ (by simp [Expr.cost])
    rotate_left
    · show |(v 5).val ⟨loc, μ1⟩ - (M (v 2 +' v 4)).val ⟨loc, μ1⟩| ≤ lim.word
      rw [e2]; simp only [Expr.val, h5, abs_le]; constructor <;> linarith
    · show |(v 5 -' M (v 2 +' v 4) +' M (v 3 +' v 4)).val ⟨loc, μ1⟩| ≤ lim.word
      have h1' := hpre (r + 1) (by omega)
      have h0' : (0 : ℤ) ≤ (sr2lkrtPre dd (r + 1) : ℤ) := Int.natCast_nonneg _
      rw [e5, abs_le]; constructor <;> linarith
    rw [e5]
    refine ⟨by simp [h4], _, _, rfl, fun t ht => ?_, by simp, fun r' hr' => ?_, fun x hx => ?_⟩
    · simp only [Function.update_apply]; rw [if_neg (by omega), if_neg (by omega)]; exact hl t ht
    · simp only [hμ1, Function.update_apply, Expr.val, h5]
      by_cases h : r' = r
      · subst h; simp
      · rw [if_neg (by omega)]; exact hw r' (by omega)
    · simp only [hμ1, Function.update_apply]; rw [if_neg (by omega)]; exact hfr x (by omega)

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
# Nested kind RAM, wTups: strided copies (`ModSr2LayNestedKindRamTuSc`)

Prefix `sr2lnkrtTuSc`.

* **`sr2lnkrtTuSc_meets`**: `sr2lnkrtTuScBody` (args `[n, DST, SRC, ss]`) copies
  `DST[j] := SRC[ss·j]` for `j < n` (a column of a record table: `SRC = REC + c`, `ss = 8`).
* **`sr2lnkrtTuSc2_meets`**: `sr2lnkrtTuSc2Body` (args `[n, DST, SRC, ss]`) copies two adjacent
  columns into pairs: `DST[2j] := SRC[ss·j]`, `DST[2j + 1] := SRC[ss·j + 1]` (the `EP` array).
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- Args `[n, DST, SRC, ss]`; local `4` the counter. -/
def sr2lnkrtTuScBody : Stmt :=
  Stmt.for 4 (v 0) (.store (v 1 +' v 4) (M (v 2 +' v 3 *' v 4))) ;;
  .set 0 (k 0)

/-- **Strided copy** `DST[j] := SRC[ss·j]`. -/
theorem sr2lnkrtTuSc_meets {lim : Limits} {P : Program} {p d : ℕ}
    (hp : P[p]? = some sr2lnkrtTuScBody) {μ : ℕ → ℤ} {n DST SRC ss : ℕ}
    (hsp : DST + n ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word)
    (hS : ∀ j < n, SRC + ss * j < DST ∧ |μ (SRC + ss * j)| ≤ lim.word) :
    Meets lim P p d [(n : ℤ), (DST : ℤ), (SRC : ℤ), (ss : ℤ)] μ (sr2lkrtLoopT n) fun r μ' =>
      r = 0 ∧ (∀ j < n, μ' (DST + j) = μ (SRC + ss * j)) ∧
        ∀ x, x < DST ∨ DST + n ≤ x → μ' x = μ x := by
  refine Meets.of_body hp ?_
  have hn : (n : ℤ) ≤ lim.word := by
    have : (n : ℤ) ≤ lim.space := by exact_mod_cast (show n ≤ lim.space by omega)
    omega
  refine sr2lkrt_loop1 (A := [(n : ℤ), (DST : ℤ), (SRC : ℤ), (ss : ℤ)])
    (fun j => μ (SRC + ss * j)) hn hsp (by simp [Expr.cost]) (by simp [Expr.cost])
    (fun loc μc hl => ?_) (fun loc μc i hi hl h4 => ?_) (fun loc μc i hi hl h4 hfr => ?_)
  · have h0 := hl 0 (by norm_num); simp at h0
    exact ⟨trivial, by simp [Expr.val, h0]⟩
  · have h1 := hl 1 (by norm_num); simp at h1
    refine ⟨⟨trivial, trivial, ?_⟩, by simp [Expr.val, Op.eval, h1, h4]⟩
    simp only [Expr.val, Op.eval, h1, h4, abs_le]; push_cast; constructor <;> omega
  · have h2 := hl 2 (by norm_num); have h3 := hl 3 (by norm_num); simp at h2 h3
    obtain ⟨hsx, hwx⟩ := hS i hi
    have r2 : μc (SRC + ss * i) = μ (SRC + ss * i) := hfr _ (Or.inl (by omega))
    have e2 : (v 2 +' v 3 *' v 4).val ⟨loc, μc⟩ = ((SRC + ss * i : ℕ) : ℤ) := by
      simp [Expr.val, Op.eval, h2, h3, h4]
    have hsi : ((SRC + ss * i : ℕ) : ℤ) < lim.space := by
      exact_mod_cast (show SRC + ss * i < lim.space by omega)
    have hm : ((ss * i : ℕ) : ℤ) < lim.space := by
      exact_mod_cast (show ss * i < lim.space by omega)
    refine ⟨⟨⟨trivial, ⟨trivial, trivial, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · simp only [Expr.val, Op.eval, h3, h4, abs_le]; push_cast at hm ⊢; constructor <;> nlinarith
    · show |(v 2 +' v 3 *' v 4).val ⟨loc, μc⟩| ≤ lim.word
      rw [e2, abs_le]; push_cast at hsi ⊢; constructor <;> omega
    · show lim.Addr ((v 2 +' v 3 *' v 4).val ⟨loc, μc⟩)
      rw [e2]; simp only [Limits.Addr]
      constructor <;> push_cast at hsi ⊢ <;> omega
    · show μc ((v 2 +' v 3 *' v 4).val ⟨loc, μc⟩).toNat = _
      rw [e2, Int.toNat_natCast, r2]

/-- Args `[n, DST, SRC, ss]`; local `4` the counter. -/
def sr2lnkrtTuSc2Body : Stmt :=
  Stmt.for 4 (v 0) (.store (v 1 +' k 2 *' v 4) (M (v 2 +' v 3 *' v 4)) ;;
    .store (v 1 +' k 2 *' v 4 +' k 1) (M (v 2 +' v 3 *' v 4 +' k 1))) ;;
  .set 0 (k 0)

set_option maxHeartbeats 4000000 in
/-- **Paired strided copy** `DST[2j] := SRC[ss·j]`, `DST[2j+1] := SRC[ss·j + 1]`. -/
theorem sr2lnkrtTuSc2_meets {lim : Limits} {P : Program} {p d : ℕ}
    (hp : P[p]? = some sr2lnkrtTuSc2Body) {μ : ℕ → ℤ} {n DST SRC ss : ℕ}
    (hsp : DST + 2 * n ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word)
    (hS : ∀ j < n, SRC + ss * j + 1 < DST ∧ |μ (SRC + ss * j)| ≤ lim.word ∧
      |μ (SRC + ss * j + 1)| ≤ lim.word) :
    Meets lim P p d [(n : ℤ), (DST : ℤ), (SRC : ℤ), (ss : ℤ)] μ (2 * sr2lkrtLoopT n) fun r μ' =>
      r = 0 ∧ (∀ j < n, μ' (DST + 2 * j) = μ (SRC + ss * j) ∧
        μ' (DST + 2 * j + 1) = μ (SRC + ss * j + 1)) ∧
        ∀ x, x < DST ∨ DST + 2 * n ≤ x → μ' x = μ x := by
  refine Meets.of_body hp ?_
  unfold sr2lnkrtTuSc2Body
  set A : List ℤ := [(n : ℤ), (DST : ℤ), (SRC : ℤ), (ss : ℤ)] with hA
  have hn : (n : ℤ) ≤ lim.word := by
    have : (n : ℤ) ≤ lim.space := by exact_mod_cast (show n ≤ lim.space by omega)
    omega
  have hw0 : (0 : ℤ) ≤ lim.word := le_trans (Int.natCast_nonneg n) hn
  let I : ℕ → State → Prop := fun i σ => ∃ (loc μc : ℕ → ℤ), σ = ⟨loc, μc⟩ ∧
    (∀ t < 4, loc t = A.getD t 0) ∧
    (∀ i' < i, μc (DST + 2 * i') = μ (SRC + ss * i') ∧
      μc (DST + 2 * i' + 1) = μ (SRC + ss * i' + 1)) ∧
    (∀ x, x < DST ∨ DST + 2 * i ≤ x → μc x = μ x)
  refine Ends.next (58 * n + 6)
    (Ends.forVar I n (fun _ => 50) ?start ?round ?done ?bound hn
      (by simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, Expr.cost]; omega))
    (by unfold sr2lkrtLoopT; omega)
  case start =>
    refine ⟨_, μ, rfl, fun t ht => ?_, fun i' hi' => absurd hi' (by omega), fun _ _ => rfl⟩
    simp only [Function.update_apply]
    rw [if_neg (by omega)]; rfl
  case bound =>
    rintro i σ - - ⟨loc, μc, rfl, hl, -⟩
    have h0 := hl 0 (by norm_num); simp [hA] at h0
    exact ⟨trivial, by simp [Expr.val, h0]⟩
  case done =>
    rintro σ - ⟨loc, μc, rfl, hl, hw, hfr⟩
    exact Ends.setLast ⟨by simp [Expr.val], hw, hfr⟩ (by simp [Expr.Safe]; omega)
      (by simp [Expr.cost, sr2lkrtLoopT]; omega)
  case round =>
    rintro i σ hi h4 ⟨loc, μc, rfl, hl, hw, hfr⟩
    replace h4 : loc 4 = i := h4
    have h1 := hl 1 (by norm_num); have h2 := hl 2 (by norm_num); have h3 := hl 3 (by norm_num)
    simp [hA] at h1 h2 h3
    obtain ⟨hsx, hwx, hwx1⟩ := hS i hi
    have r0 : μc (SRC + ss * i) = μ (SRC + ss * i) := hfr _ (Or.inl (by omega))
    have r1 : μc (SRC + ss * i + 1) = μ (SRC + ss * i + 1) := hfr _ (Or.inl (by omega))
    have hsi : ((SRC + ss * i + 1 : ℕ) : ℤ) < lim.space := by
      exact_mod_cast (show SRC + ss * i + 1 < lim.space by omega)
    have hm : ((ss * i : ℕ) : ℤ) < lim.space := by
      exact_mod_cast (show ss * i < lim.space by omega)
    have hdi : ((DST + 2 * i + 1 : ℕ) : ℤ) < lim.space := by
      exact_mod_cast (show DST + 2 * i + 1 < lim.space by omega)
    push_cast at hsi hm hdi
    have eS : ∀ m : ℕ → ℤ, (v 2 +' v 3 *' v 4).val ⟨loc, m⟩ = ((SRC + ss * i : ℕ) : ℤ) := by
      intro m; simp [Expr.val, Op.eval, h2, h3, h4]
    have eD : ∀ m : ℕ → ℤ, (v 1 +' k 2 *' v 4).val ⟨loc, m⟩ = ((DST + 2 * i : ℕ) : ℤ) := by
      intro m; simp [Expr.val, Op.eval, h1, h4]
    have sS : ∀ m : ℕ → ℤ, (v 2 +' v 3 *' v 4).Safe lim ⟨loc, m⟩ := by
      intro m
      refine ⟨trivial, ⟨trivial, trivial, ?_⟩, ?_⟩
      · simp only [Expr.val, Op.eval, h3, h4, abs_le]; constructor <;> nlinarith
      · show |(v 2 +' v 3 *' v 4).val ⟨loc, m⟩| ≤ lim.word
        rw [eS, abs_le]; push_cast; constructor <;> omega
    have sD : ∀ m : ℕ → ℤ, (v 1 +' k 2 *' v 4).Safe lim ⟨loc, m⟩ := by
      intro m
      refine ⟨trivial, ⟨by simp [Expr.Safe]; omega, trivial, ?_⟩, ?_⟩
      · simp only [Expr.val, Op.eval, h4, abs_le]; constructor <;> omega
      · show |(v 1 +' k 2 *' v 4).val ⟨loc, m⟩| ≤ lim.word
        rw [eD, abs_le]; push_cast; constructor <;> omega
    have hw2 : (2 : ℤ) ≤ lim.word := by omega
    have eM : (M (v 2 +' v 3 *' v 4)).val ⟨loc, μc⟩ = μ (SRC + ss * i) := by
      show μc ((v 2 +' v 3 *' v 4).val ⟨loc, μc⟩).toNat = _
      rw [eS, Int.toNat_natCast, r0]
    refine Ends.storeThen ?_ ⟨sD _, ⟨sS _, ?_⟩, ?_⟩ (by simp [Expr.cost])
    · rw [eD, eM, Int.toNat_natCast]
      set m1 := Function.update μc (DST + 2 * i) (μ (SRC + ss * i)) with hm1
      have r1' : m1 (SRC + ss * i + 1) = μ (SRC + ss * i + 1) := by
        rw [hm1, Function.update_apply, if_neg (by omega), r1]
      have e1 : (v 1 +' k 2 *' v 4 +' k 1).val ⟨loc, m1⟩ = ((DST + 2 * i + 1 : ℕ) : ℤ) := by
        show (v 1 +' k 2 *' v 4).val ⟨loc, m1⟩ + 1 = _; rw [eD]; push_cast; ring
      have e1s : (v 2 +' v 3 *' v 4 +' k 1).val ⟨loc, m1⟩ = ((SRC + ss * i + 1 : ℕ) : ℤ) := by
        show (v 2 +' v 3 *' v 4).val ⟨loc, m1⟩ + 1 = _; rw [eS]; push_cast; ring
      have e2 : (M (v 2 +' v 3 *' v 4 +' k 1)).val ⟨loc, m1⟩ = μ (SRC + ss * i + 1) := by
        show m1 ((v 2 +' v 3 *' v 4 +' k 1).val ⟨loc, m1⟩).toNat = _
        rw [e1s, Int.toNat_natCast, r1']
      have sA1 : (v 1 +' k 2 *' v 4 +' k 1).Safe lim ⟨loc, m1⟩ := by
        refine ⟨sD _, by simp [Expr.Safe]; omega, ?_⟩
        show |(v 1 +' k 2 *' v 4 +' k 1).val ⟨loc, m1⟩| ≤ lim.word
        rw [e1, abs_le]; push_cast; constructor <;> omega
      have sB1 : (v 2 +' v 3 *' v 4 +' k 1).Safe lim ⟨loc, m1⟩ := by
        refine ⟨sS _, by simp [Expr.Safe]; omega, ?_⟩
        show |(v 2 +' v 3 *' v 4 +' k 1).val ⟨loc, m1⟩| ≤ lim.word
        rw [e1s, abs_le]; push_cast; constructor <;> omega
      refine Ends.storeLast ?_ ⟨sA1, ⟨sB1, ?_⟩, ?_⟩ (by simp [Expr.cost])
      · rw [e1, e2, Int.toNat_natCast]
        refine ⟨h4, _, _, rfl, fun t ht => ?_, fun i' hi' => ?_, fun x hx => ?_⟩
        · simp only [Function.update_apply]; rw [if_neg (by omega)]; exact hl t ht
        · simp only [hm1, Function.update_apply]
          by_cases h : i' = i
          · subst h; simp
          · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
            exact hw i' (by omega)
        · simp only [hm1, Function.update_apply]
          rw [if_neg (by omega), if_neg (by omega)]; exact hfr x (by omega)
      · show lim.Addr ((v 2 +' v 3 *' v 4 +' k 1).val ⟨loc, m1⟩)
        rw [e1s]; simp only [Limits.Addr]; constructor <;> push_cast <;> omega
      · show lim.Addr ((v 1 +' k 2 *' v 4 +' k 1).val ⟨loc, m1⟩)
        rw [e1]; simp only [Limits.Addr]; constructor <;> push_cast <;> omega
    · show lim.Addr ((v 2 +' v 3 *' v 4).val ⟨loc, μc⟩)
      rw [eS]; simp only [Limits.Addr]; constructor <;> push_cast <;> omega
    · show lim.Addr ((v 1 +' k 2 *' v 4).val ⟨loc, μc⟩)
      rw [eD]; simp only [Limits.Addr]; constructor <;> push_cast <;> omega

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
# Nested kind RAM, wTups: per-record and per-group E arrays (`ModSr2LayNestedKindRamTuEg`)

Prefix `sr2lnkrtTuEg`. Generic (any width-8 records).

**`sr2lnkrtTuEg_meets`**: `sr2lnkrtTuEgBody iSc iGa iSc2`, args `[m, REC, G, GOFF, XI]`.
`XI[j] := REC[8j + 6]`, `XD[j] := REC[8j + 7]` (`XD = XI + m`), the gathers
`EIg[g] := XI[GOFF[g]]`, `EDg[g] := XD[GOFF[g]]` (`EIg = XI + 2m`, `EDg = XI + 3m`, `g < G`), and
`EP[2j], EP[2j+1] := REC[8j + 4], REC[8j + 5]` (`EP = XI + 4m`). Returns `XI + 6m`.
-/

namespace APSPResearch.Modular.SharedRows

open Light

/-- Args `[m, REC, G, GOFF, XI]`; locals `5 … 8` the addresses. -/
def sr2lnkrtTuEgBody (iSc iGa iSc2 : ℕ) : Stmt :=
  .set 5 (v 4 +' v 0) ;;
  .set 6 (v 5 +' v 0) ;;
  .set 7 (v 6 +' v 0) ;;
  .set 8 (v 7 +' v 0) ;;
  .call iSc [v 0, v 4, v 1 +' k 6, k 8] 9 ;;
  .call iSc [v 0, v 5, v 1 +' k 7, k 8] 9 ;;
  .call iGa [v 2, v 6, v 4, v 3] 9 ;;
  .call iGa [v 2, v 7, v 5, v 3] 9 ;;
  .call iSc2 [v 0, v 8, v 1 +' k 4, k 8] 9 ;;
  .set 0 (v 8 +' k 2 *' v 0)

/-- Time of `sr2lnkrtTuEgBody`. -/
def sr2lnkrtTuEgT (m G : ℕ) : ℕ := 4 * sr2lkrtLoopT m + 2 * sr2lkrtLoopT G + 120

set_option maxHeartbeats 8000000 in
/-- **Per-record and per-group E arrays.** -/
theorem sr2lnkrtTuEg_meets {lim : Limits} {P : Program} {p iSc iGa iSc2 d : ℕ}
    (hp : P[p]? = some (sr2lnkrtTuEgBody iSc iGa iSc2))
    (hSc : P[iSc]? = some sr2lnkrtTuScBody) (hGa : P[iGa]? = some sr2lkrtGatherBody)
    (hSc2 : P[iSc2]? = some sr2lnkrtTuSc2Body) (hd : d + 1 < lim.depth)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hk8 : (8 : ℤ) ≤ lim.word) {μ : ℕ → ℤ}
    {m REC G GOFF XI : ℕ} (hRG : REC + 8 * m ≤ GOFF) (hGX : GOFF + G ≤ XI) (hGm : G ≤ m)
    (hsp : XI + 6 * m ≤ lim.space) (hRw : (REC : ℤ) + 8 ≤ lim.word)
    (hw : ∀ j < m, ∀ f < 4, |μ (REC + 8 * j + 4 + f)| ≤ lim.word)
    (hgo : ∀ g < G, 0 ≤ μ (GOFF + g) ∧ μ (GOFF + g) < m) :
    Meets lim P p d [(m : ℤ), (REC : ℤ), (G : ℤ), (GOFF : ℤ), (XI : ℤ)] μ (sr2lnkrtTuEgT m G)
      fun r μ' => r = ((XI + 6 * m : ℕ) : ℤ) ∧
        (∀ j < m, μ' (XI + j) = μ (REC + 8 * j + 6) ∧ μ' (XI + m + j) = μ (REC + 8 * j + 7)) ∧
        (∀ g < G, μ' (GOFF + g) = μ (GOFF + g)) ∧
        (∀ g < G, μ' (XI + 2 * m + g) = μ' (XI + (μ' (GOFF + g)).toNat) ∧
          μ' (XI + 3 * m + g) = μ' (XI + m + (μ' (GOFF + g)).toNat)) ∧
        (∀ j < m, μ' (XI + 4 * m + 2 * j) = μ (REC + 8 * j + 4) ∧
          μ' (XI + 4 * m + 2 * j + 1) = μ (REC + 8 * j + 5)) ∧
        ∀ x, x < XI ∨ XI + 6 * m ≤ x → μ' x = μ x := by
  have hs0 : (0 : ℤ) ≤ lim.space := Nat.cast_nonneg _
  have hspZ : ((XI + 6 * m : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast hsp
  push_cast at hspZ
  refine Meets.of_body hp ?_
  unfold sr2lnkrtTuEgBody
  refine Ends.setToThen (((XI + m : ℕ)) : ℤ) ?_ (by simp [frame, abs_le]; push_cast; omega)
    (by unfold sr2lnkrtTuEgT; light_time)
  refine Ends.setToThen (((XI + 2 * m : ℕ)) : ℤ) ?_
    (by simp [frame, abs_le, setLocal]; push_cast; constructor <;> omega)
    (by unfold sr2lnkrtTuEgT; light_time)
  refine Ends.setToThen (((XI + 3 * m : ℕ)) : ℤ) ?_
    (by simp [frame, abs_le, setLocal]; push_cast; constructor <;> omega)
    (by unfold sr2lnkrtTuEgT; light_time)
  refine Ends.setToThen (((XI + 4 * m : ℕ)) : ℤ) ?_
    (by simp [frame, abs_le, setLocal]; push_cast; constructor <;> omega)
    (by unfold sr2lnkrtTuEgT; light_time)
  -- XI
  have c1 := sr2lnkrtTuSc_meets (P := P) (d := d + 1) hSc (μ := μ) (n := m) (DST := XI)
    (SRC := REC + 6) (ss := 8) (by omega) hsw (fun j hj => ⟨by omega, by
      have := hw j hj 2 (by norm_num); rw [show REC + 6 + 8 * j = REC + 8 * j + 4 + 2 by ring]
      exact this⟩)
  refine Ends.callToThen c1 (fun r1 μ1 ⟨_, hX1, hf1⟩ => ?_)
    ⟨by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl <;> simp [frame, setLocal, abs_le] <;> omega,
      by simp [frame, setLocal]⟩ (by omega) (by unfold sr2lnkrtTuEgT; light_time)
  -- XD
  have c2 := sr2lnkrtTuSc_meets (P := P) (d := d + 1) hSc (μ := μ1) (n := m) (DST := XI + m)
    (SRC := REC + 7) (ss := 8) (by omega) hsw (fun j hj => ⟨by omega, by
      rw [hf1 _ (Or.inl (by omega))]
      have := hw j hj 3 (by norm_num); rw [show REC + 7 + 8 * j = REC + 8 * j + 4 + 3 by ring]
      exact this⟩)
  refine Ends.callToThen c2 (fun r2 μ2 ⟨_, hX2, hf2⟩ => ?_)
    ⟨by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl <;> simp [frame, setLocal, abs_le] <;> omega,
      by simp [frame, setLocal]⟩ (by omega) (by unfold sr2lnkrtTuEgT; light_time)
  have eXI : ∀ j < m, μ2 (XI + j) = μ (REC + 8 * j + 6) := fun j hj => by
    rw [hf2 _ (Or.inl (by omega)), hX1 j hj, show REC + 6 + 8 * j = REC + 8 * j + 6 by ring]
  -- the gathers
  have hidx : ∀ g < G, μ2 (GOFF + g) = μ (GOFF + g) := fun g hg => by
    rw [hf2 _ (Or.inl (by omega)), hf1 _ (Or.inl (by omega))]
  set idx : ℕ → ℕ := fun g => (μ (GOFF + g)).toNat with hidxd
  have hidxv : ∀ g < G, μ (GOFF + g) = (idx g : ℤ) ∧ idx g < m := fun g hg => by
    have := hgo g hg; simp only [hidxd]; omega
  have c3 := sr2lkrtGather_meets (P := P) (d := d + 1) hGa (μ := μ2) (n := G)
    (DST := XI + 2 * m) (SRC := XI) (IDX := GOFF) idx (by omega) hsw (by omega)
    (fun g hg => by
      obtain ⟨h1, h2⟩ := hidxv g hg
      refine ⟨by rw [hidx g hg, h1], by omega, ?_⟩
      rw [eXI _ h2]; have := hw _ h2 2 (by norm_num); simpa [add_assoc] using this)
  refine Ends.callToThen c3 (fun r3 μ3 ⟨_, hG3, hf3⟩ => ?_)
    ⟨by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl <;> simp [frame, setLocal, abs_le] <;> omega,
      by simp [frame, setLocal]⟩ (by omega) (by unfold sr2lnkrtTuEgT; light_time)
  have eXD : ∀ j < m, μ3 (XI + m + j) = μ (REC + 8 * j + 7) := fun j hj => by
    rw [hf3 _ (Or.inl (by omega)), hX2 j hj, hf1 _ (Or.inl (by omega)),
      show REC + 7 + 8 * j = REC + 8 * j + 7 by ring]
  have c4 := sr2lkrtGather_meets (P := P) (d := d + 1) hGa (μ := μ3) (n := G)
    (DST := XI + 3 * m) (SRC := XI + m) (IDX := GOFF) idx (by omega) hsw (by omega)
    (fun g hg => by
      obtain ⟨h1, h2⟩ := hidxv g hg
      refine ⟨by rw [hf3 _ (Or.inl (by omega)), hidx g hg, h1], by omega, ?_⟩
      rw [eXD _ h2]; have := hw _ h2 3 (by norm_num); simpa [add_assoc] using this)
  refine Ends.callToThen c4 (fun r4 μ4 ⟨_, hG4, hf4⟩ => ?_)
    ⟨by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl <;> simp [frame, setLocal, abs_le] <;> omega,
      by simp [frame, setLocal]⟩ (by omega) (by unfold sr2lnkrtTuEgT; light_time)
  -- EP
  have c5 := sr2lnkrtTuSc2_meets (P := P) (d := d + 1) hSc2 (μ := μ4) (n := m)
    (DST := XI + 4 * m) (SRC := REC + 4) (ss := 8) (by omega) hsw (fun j hj => by
      have e1 : μ4 (REC + 4 + 8 * j) = μ (REC + 8 * j + 4 + 0) := by
        rw [hf4 _ (Or.inl (by omega)), hf3 _ (Or.inl (by omega)), hf2 _ (Or.inl (by omega)),
          hf1 _ (Or.inl (by omega))]; ring_nf
      have e2 : μ4 (REC + 4 + 8 * j + 1) = μ (REC + 8 * j + 4 + 1) := by
        rw [hf4 _ (Or.inl (by omega)), hf3 _ (Or.inl (by omega)), hf2 _ (Or.inl (by omega)),
          hf1 _ (Or.inl (by omega))]; ring_nf
      exact ⟨by omega, by rw [e1]; exact hw j hj 0 (by norm_num),
        by rw [e2]; exact hw j hj 1 (by norm_num)⟩)
  refine Ends.callToThen c5 (fun r5 μ5 ⟨_, hE5, hf5⟩ => ?_)
    ⟨by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl <;> simp [frame, setLocal, abs_le] <;> omega,
      by simp [frame, setLocal]⟩ (by omega) (by unfold sr2lnkrtTuEgT; light_time)
  refine Ends.setTo (((XI + 6 * m : ℕ)) : ℤ) ?_
    (by simp [frame, setLocal, abs_le]; push_cast; constructor <;> omega)
    (by unfold sr2lnkrtTuEgT; light_time)
  have e5 : ∀ x, x < XI + 4 * m → μ5 x = μ4 x := fun x hx => hf5 x (Or.inl hx)
  refine ⟨by simp [frame, setLocal], fun j hj => ?_, fun g hg => ?_, fun g hg => ?_,
    fun j hj => ?_, fun x hx => ?_⟩ <;> dsimp only
  · rw [e5 _ (by omega), e5 _ (by omega), hf4 _ (Or.inl (by omega)), hf4 _ (Or.inl (by omega)),
      hf3 _ (Or.inl (by omega)), eXI j hj, eXD j hj]
    exact ⟨rfl, rfl⟩
  · rw [e5 _ (by omega), hf4 _ (Or.inl (by omega)), hf3 _ (Or.inl (by omega)), hidx g hg]
  · have hgo' : μ5 (GOFF + g) = (idx g : ℤ) := by
      rw [e5 _ (by omega), hf4 _ (Or.inl (by omega)), hf3 _ (Or.inl (by omega)), hidx g hg,
        (hidxv g hg).1]
    have hi := (hidxv g hg).2
    rw [hgo', Int.toNat_natCast]
    have l1 : μ5 (XI + 2 * m + g) = μ2 (XI + idx g) := by
      rw [e5 _ (by omega), hf4 _ (Or.inl (by omega)), hG3 g hg]
    have r1 : μ5 (XI + idx g) = μ2 (XI + idx g) := by
      rw [e5 _ (by omega), hf4 _ (Or.inl (by omega)), hf3 _ (Or.inl (by omega))]
    have l2 : μ5 (XI + 3 * m + g) = μ3 (XI + m + idx g) := by
      rw [e5 _ (by omega), hG4 g hg]
    have r2 : μ5 (XI + m + idx g) = μ3 (XI + m + idx g) := by
      rw [e5 _ (by omega), hf4 _ (Or.inl (by omega))]
    rw [l1, r1, l2, r2]; exact ⟨rfl, rfl⟩
  · have := hE5 j hj
    rw [hf4 _ (Or.inl (by omega)), hf3 _ (Or.inl (by omega)), hf2 _ (Or.inl (by omega)),
      hf1 _ (Or.inl (by omega)), hf4 _ (Or.inl (by omega)), hf3 _ (Or.inl (by omega)),
      hf2 _ (Or.inl (by omega)), hf1 _ (Or.inl (by omega))] at this
    rw [this.1, this.2]; constructor <;> ring_nf
  · show μ5 x = μ x
    rcases hx with hx | hx
    · rw [hf5 x (Or.inl (by omega)), hf4 x (Or.inl (by omega)), hf3 x (Or.inl (by omega)),
        hf2 x (Or.inl (by omega)), hf1 x (Or.inl hx)]
    · rw [hf5 x (Or.inr (by omega)), hf4 x (Or.inr (by omega)), hf3 x (Or.inr (by omega)),
        hf2 x (Or.inr (by omega)), hf1 x (Or.inr (by omega))]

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
# Map back, RAM parts (`ModSr2StepCorrBackRam`)

Generic procedures of the map-back stage (`sr2sp_back_rate`):

* `sr2bkRowBody`: one CSR row of a direct-address table, `TAB[base + A[p]·K + B[p]] := p`;
* `sr2bkTabBody`: all rows (`base = x·S` for row `x`, offsets `OFF`);
* `sr2bkFindBody`: power-of-two search for a value in a strictly sorted cell;
* `sr2bkInnerBody`, `sr2bkOuterBody`: the 4-word records of one pair of inverse lists.
-/

namespace APSPResearch.Modular.SharedRows

open Light

section
variable {lim : Limits} {P : Program} {d : ℕ}

/-! ## 1. One row of the table -/

/-- Args `[TAB, base, p0, p1, A, K, B]`, counter `7`: `TAB[base + A[p]·K + B[p]] := p` for
`p0 ≤ p < p1`. -/
def sr2bkRowBody : Stmt :=
  Stmt.for 7 (v 3 -' v 2)
    (.store (v 0 +' v 1 +' M (v 4 +' v 2 +' v 7) *' v 5 +' M (v 6 +' v 2 +' v 7)) (v 2 +' v 7))

set_option maxHeartbeats 1000000 in
theorem sr2bkRow_meets {p : ℕ} (hp : P[p]? = some sr2bkRowBody) {μ : ℕ → ℤ}
    {TAB base p0 p1 A K B : ℕ} (aE bE : ℕ → ℕ) (hle : p0 ≤ p1)
    (hA : ∀ q, p0 ≤ q → q < p1 → μ (A + q) = (aE q : ℤ))
    (hB : ∀ q, p0 ≤ q → q < p1 → μ (B + q) = (bE q : ℤ))
    (hAT : A + p1 ≤ TAB) (hBT : B + p1 ≤ TAB)
    (hkey : ∀ q, p0 ≤ q → q < p1 → TAB + base + aE q * K + bE q < lim.space)
    (hinj : ∀ q q', p0 ≤ q → q < p1 → p0 ≤ q' → q' < p1 →
      TAB + base + aE q * K + bE q = TAB + base + aE q' * K + bE q' → q = q')
    (hsw : (lim.space : ℤ) ≤ lim.word) :
    Meets lim P p d [(TAB : ℤ), (base : ℤ), (p0 : ℤ), (p1 : ℤ), (A : ℤ), (K : ℤ), (B : ℤ)] μ
      ((p1 - p0) * 50 + 10)
      (fun _ μ' => (∀ q, p0 ≤ q → q < p1 → μ' (TAB + base + aE q * K + bE q) = (q : ℤ)) ∧
        ∀ a, (∀ q, p0 ≤ q → q < p1 → TAB + base + aE q * K + bE q ≠ a) → μ' a = μ a) := by
  refine Meets.of_body hp ?_
  set key : ℕ → ℕ := fun q => TAB + base + aE q * K + bE q with hkeyD
  let Lj : ℕ → List ℤ := fun j =>
    [(TAB : ℤ), (base : ℤ), (p0 : ℤ), (p1 : ℤ), (A : ℤ), (K : ℤ), (B : ℤ), (j : ℤ)]
  have hTs : TAB < lim.space ∨ p1 = p0 := by
    rcases Nat.eq_or_lt_of_le hle with h | h
    · exact Or.inr h.symm
    · have := hkey p0 le_rfl h; exact Or.inl (by omega)
  let Inv : ℕ → (ℕ → ℤ) → Prop := fun j μ' =>
    (∀ q, p0 ≤ q → q < p0 + j → μ' (key q) = (q : ℤ)) ∧
      ∀ a, (∀ q, p0 ≤ q → q < p0 + j → key q ≠ a) → μ' a = μ a
  refine Ends.forVar (fun j σ => ∃ μ', σ = ⟨frame (Lj j), μ'⟩ ∧ Inv j μ')
    (p1 - p0) (fun _ => 33) ⟨μ, ?_, ?_⟩ ?_ ?_ ?_ (by push_cast; omega) ?_
  · simp only [State.mk.injEq, and_true, update_frame_setLocal]
    simp [Lj, setLocal]
  · exact ⟨fun q h1 h2 => by omega, fun a _ => rfl⟩
  · rintro j σ hj - ⟨μ', rfl, hI1, hI2⟩
    set q := p0 + j with hq
    have hq1 : q < p1 := by omega
    have hrA : μ' (A + q) = (aE q : ℤ) := by
      rw [hI2 _ (fun q' h1 h2 => by have := hkey q' h1 (by omega); simp only [hkeyD]; omega)]
      exact hA q (by omega) hq1
    have hrB : μ' (B + q) = (bE q : ℤ) := by
      rw [hI2 _ (fun q' h1 h2 => by have := hkey q' h1 (by omega); simp only [hkeyD]; omega)]
      exact hB q (by omega) hq1
    have hk := hkey q (by omega) hq1
    have hA' : ((A : ℤ) + (p0 : ℤ) + (j : ℤ)).toNat = A + q := by omega
    have hB' : ((B : ℤ) + (p0 : ℤ) + (j : ℤ)).toNat = B + q := by omega
    have hAq : A + q < lim.space := by omega
    have hBq : B + q < lim.space := by omega
    have hmul : aE q * K ≤ key q := by simp only [hkeyD]; omega
    have hmulz : ((aE q : ℤ) * (K : ℤ)) = ((aE q * K : ℕ) : ℤ) := by push_cast; ring
    refine Ends.store ?_ ?_ ?_ (by simp [Expr.cost]) ?_
    · simp only [Expr.Safe, Expr.val, Op.eval, frame, Lj, List.getD_cons_succ,
        List.getD_cons_zero]
      simp only [Limits.Addr, hA', hB', hrA, hrB, hmulz, abs_le]
      and_intros <;> first | trivial | omega
    · simp only [Expr.Safe, Expr.val, Op.eval, frame, Lj, List.getD_cons_succ,
        List.getD_cons_zero, abs_le]
      and_intros <;> first | trivial | omega
    · simp only [Limits.Addr, Expr.val, Op.eval, frame, Lj,
        List.getD_cons_succ, List.getD_cons_zero, hA', hB', hrA,
        hrB, hmulz]
      omega
    · refine ⟨by simp [frame, Lj], ⟨Function.update μ' (key q) (q : ℤ), ?_, ?_, ?_⟩⟩
      · simp only [State.mk.injEq, and_true, Expr.val, Op.eval, frame, Lj,
          List.getD_cons_succ, List.getD_cons_zero, hA', hB',
          hrA, hrB, hmulz]
        refine ⟨?_, ?_⟩
        · rw [update_frame_setLocal]; simp [Lj, setLocal]
        · have : ((TAB : ℤ) + (base : ℤ) + ((aE q * K : ℕ) : ℤ) + (bE q : ℤ)) = ((key q : ℕ) : ℤ)
            := by simp only [hkeyD]; push_cast; ring
          rw [this, Int.toNat_natCast, hq]; push_cast; rfl
      · intro q' h1 h2
        rcases Nat.lt_succ_iff_lt_or_eq.mp (show q' < p0 + j + 1 by omega) with h | h
        · rw [Function.update_of_ne]
          · exact hI1 q' h1 h
          · intro he
            have := hinj q' q h1 (by omega) (by omega) hq1 he
            omega
        · rw [h, Function.update_self]
      · intro a ha
        rw [Function.update_of_ne (fun he => ha q (by omega) (by omega) he.symm)]
        exact hI2 a (fun q' h1 h2 => ha q' h1 (by omega))
  · rintro σ - ⟨μ', rfl, hI1, hI2⟩
    exact ⟨fun q h1 h2 => hI1 q h1 (by omega), fun a ha => hI2 a (fun q h1 h2 => ha q h1 (by omega))⟩
  · rintro j σ hj - ⟨μ', rfl, -⟩
    simp only [Expr.Safe, Expr.val, Op.eval, frame, Lj, List.getD_cons_succ,
      List.getD_cons_zero, abs_le]
    refine ⟨⟨trivial, trivial, ?_⟩, ?_⟩
    · rcases hTs with h | h <;> constructor <;> omega
    · omega
  · simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, Expr.cost]
    omega

/-! ## 2. All rows -/

/-- Args `[TAB, OFF, nC, S, A, K, B]`, counter `7`, junk `8`: row `x < nC` is
`[OFF[x], OFF[x+1])` with `base = x·S`. -/
def sr2bkTabBody (iRow : ℕ) : Stmt :=
  Stmt.for 7 (v 2)
    (.call iRow [v 0, v 7 *' v 3, M (v 1 +' v 7), M (v 1 +' v 7 +' k 1), v 4, v 5, v 6] 8)

theorem sr2bk_sum_tele (off : ℕ → ℕ) (n : ℕ) (hm : ∀ x < n, off x ≤ off (x + 1)) :
    ∑ x ∈ Finset.range n, (off (x + 1) - off x) = off n - off 0 ∧ off 0 ≤ off n := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨h1, h2⟩ := ih (fun x hx => hm x (by omega))
    have := hm n (by omega)
    rw [Finset.sum_range_succ, h1]; omega

set_option maxHeartbeats 2000000 in
theorem sr2bkTab_meets {p iRow : ℕ} (hp : P[p]? = some (sr2bkTabBody iRow))
    (hrow : P[iRow]? = some sr2bkRowBody) {μ : ℕ → ℤ}
    {TAB OFF nC S A K B : ℕ} (off aE bE : ℕ → ℕ)
    (hoff : ∀ x ≤ nC, μ (OFF + x) = (off x : ℤ)) (hmono : ∀ x < nC, off x ≤ off (x + 1))
    (hA : ∀ q < off nC, μ (A + q) = (aE q : ℤ)) (hB : ∀ q < off nC, μ (B + q) = (bE q : ℤ))
    (hOT : OFF + nC + 1 ≤ TAB) (hAT : A + off nC ≤ TAB) (hBT : B + off nC ≤ TAB)
    (hTS : TAB + nC * S ≤ lim.space) (hTsp : TAB < lim.space)
    (hkey : ∀ x < nC, ∀ q, off x ≤ q → q < off (x + 1) → TAB + x * S + aE q * K + bE q < lim.space)
    (hinj : ∀ x x' q q', x < nC → off x ≤ q → q < off (x + 1) → x' < nC → off x' ≤ q' →
      q' < off (x' + 1) → TAB + x * S + aE q * K + bE q = TAB + x' * S + aE q' * K + bE q' →
      x = x' ∧ q = q')
    (hsw : (lim.space : ℤ) ≤ lim.word) (hd : d < lim.depth) :
    Meets lim P p d [(TAB : ℤ), (OFF : ℤ), (nC : ℤ), (S : ℤ), (A : ℤ), (K : ℤ), (B : ℤ)] μ
      (40 * nC + 50 * off nC + 10)
      (fun _ μ' => (∀ x < nC, ∀ q, off x ≤ q → q < off (x + 1) →
          μ' (TAB + x * S + aE q * K + bE q) = (q : ℤ)) ∧
        ∀ a, (∀ x < nC, ∀ q, off x ≤ q → q < off (x + 1) → TAB + x * S + aE q * K + bE q ≠ a) →
          μ' a = μ a) := by
  refine Meets.of_body hp ?_
  have hoffle : ∀ x ≤ nC, off x ≤ off nC := by
    intro x hx
    obtain ⟨-, h⟩ := sr2bk_sum_tele (fun y => off (x + y)) (nC - x)
      (fun y hy => by simpa [Nat.add_assoc] using hmono (x + y) (by omega))
    simpa [Nat.add_sub_cancel' hx] using h
  let key : ℕ → ℕ → ℕ := fun x q => TAB + x * S + aE q * K + bE q
  let L : ℕ → ℤ → List ℤ := fun j z =>
    [(TAB : ℤ), (OFF : ℤ), (nC : ℤ), (S : ℤ), (A : ℤ), (K : ℤ), (B : ℤ), (j : ℤ), z]
  let Inv : ℕ → (ℕ → ℤ) → Prop := fun j μ' =>
    (∀ x < j, ∀ q, off x ≤ q → q < off (x + 1) → μ' (key x q) = (q : ℤ)) ∧
      ∀ a, (∀ x < j, ∀ q, off x ≤ q → q < off (x + 1) → key x q ≠ a) → μ' a = μ a
  have hkT : ∀ x q, TAB ≤ key x q := fun x q => by simp only [key]; omega
  refine Ends.forVar (fun j σ => ∃ μ' z, σ = ⟨frame (L j z), μ'⟩ ∧ Inv j μ')
    nC (fun x => 19 + ((off (x + 1) - off x) * 50 + 10)) ⟨μ, 0, ?_, ?_⟩ ?_ ?_ ?_
    (by push_cast; omega) ?_
  · simp only [State.mk.injEq, and_true]
    funext y
    simp only [Function.update_apply, frame, L]
    rcases y with _ | _ | _ | _ | _ | _ | _ | _ | _ | y <;> simp
  · exact ⟨fun x hx => absurd hx (by omega), fun a _ => rfl⟩
  · rintro j σ hj - ⟨μ', z, rfl, hI1, hI2⟩
    have hj1 := hmono j hj
    have hj2 := hoffle (j + 1) (by omega)
    have hrd : ∀ a < TAB, μ' a = μ a := fun a ha =>
      hI2 a (fun x _ q _ _ he => by have := hkT x q; omega)
    have hO0 : μ' (OFF + j) = (off j : ℤ) := by rw [hrd _ (by omega)]; exact hoff j hj.le
    have hO1 : μ' (OFF + j + 1) = (off (j + 1) : ℤ) := by
      rw [hrd _ (by omega), Nat.add_assoc]; exact hoff (j + 1) hj
    have hjS : j * S + S ≤ nC * S := by
      have := Nat.mul_le_mul_right S (show j + 1 ≤ nC by omega); rw [Nat.add_mul] at this; omega
    have hjSz : ((j : ℤ) * (S : ℤ)) = ((j * S : ℕ) : ℤ) := by push_cast; ring
    have hRow := sr2bkRow_meets (lim := lim) (d := d + 1) (μ := μ') (TAB := TAB) (base := j * S)
      (p0 := off j) (p1 := off (j + 1)) (A := A) (K := K) (B := B) hrow aE bE hj1
      (fun q h1 h2 => by rw [hrd _ (by omega)]; exact hA q (by omega))
      (fun q h1 h2 => by rw [hrd _ (by omega)]; exact hB q (by omega)) (by omega) (by omega)
      (fun q h1 h2 => hkey j hj q h1 h2)
      (fun q q' h1 h2 h3 h4 he => (hinj j j q q' hj h1 h2 hj h3 h4 he).2) hsw
    refine Ends.callTo hRow ?_ ?_ hd (by simp [Expr.cost])
    · rintro r μ'' ⟨hW1, hW2⟩
      refine ⟨by simp [frame, setLocal, L], μ'', r, ?_, ?_, ?_⟩
      · rw [update_frame_setLocal]; simp [setLocal, L]
      · intro x hx q h1 h2
        rcases Nat.lt_succ_iff_lt_or_eq.mp hx with h | rfl
        · rw [hW2 _ (fun q' h1' h2' he => by
            obtain ⟨e1, -⟩ := hinj j x q' q hj h1' h2' (by omega) h1 h2 he; omega)]
          exact hI1 x h q h1 h2
        · exact hW1 q h1 h2
      · intro a ha
        rw [hW2 a (fun q h1 h2 => ha j (by omega) q h1 h2)]
        exact hI2 a (fun x hx q h1 h2 => ha x (by omega) q h1 h2)
    · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
        List.map_cons, List.map_nil, Expr.Safe, Expr.val, Op.eval, frame, L,
        List.getD_cons_succ, List.getD_cons_zero, Limits.Addr, abs_le, hjSz]
      have e1 : ((OFF : ℤ) + (j : ℤ)).toNat = OFF + j := by omega
      have e2 : ((OFF : ℤ) + (j : ℤ) + ((1 : ℕ) : ℤ)).toNat = OFF + j + 1 := by omega
      rw [e1, e2, hO0, hO1]
      refine ⟨?_, rfl⟩
      and_intros <;> first | trivial | omega
  · rintro σ - ⟨μ', z, rfl, hI⟩
    exact hI
  · rintro j σ hj - ⟨μ', z, rfl, -⟩
    simp [Expr.Safe, Expr.val, frame, L]
  · obtain ⟨h1, h2⟩ := sr2bk_sum_tele off nC hmono
    have : ∑ x ∈ Finset.range nC, ((v 2).cost + (19 + ((off (x + 1) - off x) * 50 + 10)) + 7) =
        ∑ x ∈ Finset.range nC, (37 + 50 * (off (x + 1) - off x)) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [Expr.cost]; ring
    rw [this, Finset.sum_add_distrib, ← Finset.mul_sum, h1]
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, Expr.cost]
    have : 50 * (off nC - off 0) ≤ 50 * off nC := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    omega

/-! ## 3. Power-of-two search in a sorted cell -/

/-- Args `[LV, lo, hi, l, POW, w']`; `pos` in `6`, counter `7`, step in `8`. Returns the position
of the value `l` in the strictly increasing cell `LV[lo .. hi)` of length `≤ 2^{w'}`. -/
def sr2bkFindBody : Stmt :=
  .set 6 (v 1) ;;
  Stmt.for 7 (v 5)
    (.set 8 (M (v 4 +' v 5 -' k 1 -' v 7)) ;;
     .ite (v 6 +' v 8 <' v 2)
       (.ite (M (v 0 +' v 6 +' v 8) <' v 3 +' k 1) (.set 6 (v 6 +' v 8)) .skip)
       .skip) ;;
  .set 0 (v 6)

set_option maxHeartbeats 2000000 in
theorem sr2bkFind_meets {p : ℕ} (hp : P[p]? = some sr2bkFindBody) {μ : ℕ → ℤ}
    {LV lo hi l POW w' ps : ℕ} (hPOW : ∀ b ≤ w', μ (POW + b) = ((2 ^ b : ℕ) : ℤ))
    (hlo : lo ≤ ps) (hps : ps < hi) (hlen : hi - lo ≤ 2 ^ w')
    (hsort : ∀ q1 q2, lo ≤ q1 → q1 < q2 → q2 < hi → μ (LV + q1) < μ (LV + q2))
    (hval : μ (LV + ps) = (l : ℤ))
    (hword : ((hi + 2 ^ w' + l + 1 : ℕ) : ℤ) ≤ lim.word) (hLV : LV + hi + 2 ^ w' ≤ lim.space)
    (hPS : POW + w' < lim.space) (hsw : (lim.space : ℤ) ≤ lim.word) :
    Meets lim P p d [(LV : ℤ), (lo : ℤ), (hi : ℤ), (l : ℤ), (POW : ℤ), (w' : ℤ)] μ
      (40 * w' + 12) (fun r μ' => r = (ps : ℤ) ∧ μ' = μ) := by
  refine Meets.of_body hp ?_
  have hpw : ∀ b, 1 ≤ 2 ^ b := fun b => Nat.one_le_two_pow
  let L : ℕ → ℕ → ℤ → List ℤ := fun pos j z =>
    [(LV : ℤ), (lo : ℤ), (hi : ℤ), (l : ℤ), (POW : ℤ), (w' : ℤ), (pos : ℤ), (j : ℤ), z]
  let Inv : ℕ → ℕ → Prop := fun j pos => lo ≤ pos ∧ pos ≤ ps ∧ ps - pos < 2 ^ (w' - j)
  have hloop : Ends lim P d (Stmt.for 7 (v 5)
      (.set 8 (M (v 4 +' v 5 -' k 1 -' v 7)) ;;
       .ite (v 6 +' v 8 <' v 2)
         (.ite (M (v 0 +' v 6 +' v 8) <' v 3 +' k 1) (.set 6 (v 6 +' v 8)) .skip)
         .skip))
      ⟨Function.update (frame [(LV : ℤ), (lo : ℤ), (hi : ℤ), (l : ℤ), (POW : ℤ), (w' : ℤ)]) 6
        (lo : ℤ), μ⟩ (38 * w' + 6)
      (fun σ => ∃ z, σ = ⟨frame (L ps w' z), μ⟩) := by
    refine Ends.forVar (fun j σ => ∃ pos z, σ = ⟨frame (L pos j z), μ⟩ ∧ Inv j pos)
      w' (fun _ => 30) ⟨lo, 0, ?_, le_rfl, hlo, ?_⟩ ?_ ?_ ?_ (by omega) ?_
    · simp only [State.mk.injEq, and_true]
      funext y
      simp only [Function.update_apply, frame, L]
      rcases y with _ | _ | _ | _ | _ | _ | _ | _ | _ | y <;> simp
    · simp only [Nat.sub_zero]; omega
    · rintro j σ hj - ⟨pos, z, rfl, hI1, hI2, hI3⟩
      set b := w' - 1 - j with hb
      have hwj : w' - j = b + 1 := by omega
      have hpb : 2 ^ (b + 1) = 2 * 2 ^ b := by rw [pow_succ]; ring
      have hbw : 2 ^ b ≤ 2 ^ w' := Nat.pow_le_pow_right (by norm_num) (by omega)
      rw [hwj, hpb] at hI3
      have hst : μ (POW + b) = ((2 ^ b : ℕ) : ℤ) := hPOW b (by omega)
      have ha1 : ((POW : ℤ) + (w' : ℤ) - ((1 : ℕ) : ℤ) - (j : ℤ)).toNat = POW + b := by omega
      refine Ends.seq 9 21 ?_ (by omega)
      refine Ends.set ?_ (by simp [Expr.cost]) ?_
      · simp only [Expr.Safe, Expr.val, Op.eval, frame, L, List.getD_cons_succ,
          List.getD_cons_zero, Limits.Addr, abs_le]
        and_intros <;> first | trivial | omega
      simp only [Expr.val, Op.eval, frame, L, List.getD_cons_succ, List.getD_cons_zero, ha1, hst]
      rw [update_frame_setLocal]
      simp only [setLocal]
      have hbz : (2 : ℤ) ^ b = ((2 ^ b : ℕ) : ℤ) := by push_cast; rfl
      refine Ends.ite 15 ?_ ?_ ?_ (by simp [Cond.cost, Expr.cost])
      · simp only [Cond.Safe, Expr.Safe, Expr.val, Op.eval, frame, List.getD_cons_succ,
          List.getD_cons_zero, abs_le]
        and_intros <;> first | trivial | (push_cast; omega)
      · intro hc
        simp only [Cond.Holds, Expr.val, Op.eval, frame, List.getD_cons_succ,
          List.getD_cons_zero] at hc
        have hc' : pos + 2 ^ b < hi := by exact_mod_cast hc
        have ha2 : ((LV : ℤ) + (pos : ℤ) + ((2 ^ b : ℕ) : ℤ)).toNat = LV + (pos + 2 ^ b) := by
          push_cast; omega
        refine Ends.ite 4 ?_ ?_ ?_ (by simp [Cond.cost, Expr.cost])
        · simp only [Cond.Safe, Expr.Safe, Expr.val, Op.eval, frame, List.getD_cons_succ,
            List.getD_cons_zero, Limits.Addr, abs_le]
          and_intros <;> first | trivial | (push_cast; omega)
        · intro hc2
          simp only [Cond.Holds, Expr.val, Op.eval, frame, List.getD_cons_succ,
            List.getD_cons_zero, ha2] at hc2
          have hle : pos + 2 ^ b ≤ ps := by
            by_contra hcon
            have := hsort ps (pos + 2 ^ b) (by omega) (by omega) hc'
            rw [hval] at this
            push_cast at hc2
            omega
          refine Ends.set ?_ (by simp [Expr.cost]) ?_
          · simp only [Expr.Safe, Expr.val, Op.eval, frame, List.getD_cons_succ,
              List.getD_cons_zero, abs_le]
            and_intros <;> first | trivial | (push_cast; omega)
          refine ⟨by simp [frame], pos + 2 ^ b, ((2 ^ b : ℕ) : ℤ), ?_, by omega, hle, ?_⟩
          · simp only [State.mk.injEq, and_true, Expr.val, Op.eval, frame, List.getD_cons_succ,
              List.getD_cons_zero]
            rw [update_frame_setLocal, update_frame_setLocal]
            simp [setLocal, L]
          · rw [show w' - (j + 1) = b by omega]; omega
        · intro hc2
          simp only [Cond.Holds, Expr.val, Op.eval, frame, List.getD_cons_succ,
            List.getD_cons_zero, ha2] at hc2
          have hgt : ps < pos + 2 ^ b := by
            by_contra hcon
            rcases Nat.eq_or_lt_of_le (not_lt.mp hcon) with h | h
            · rw [h, hval] at hc2; push_cast at hc2; omega
            · have := hsort (pos + 2 ^ b) ps (by omega) h hps
              rw [hval] at this; push_cast at hc2; omega
          refine Ends.skip ⟨by simp [frame], pos, ((2 ^ b : ℕ) : ℤ), ?_, hI1, hI2, ?_⟩
          · simp only [State.mk.injEq, and_true]
            rw [update_frame_setLocal]
            simp [setLocal, L]
          · rw [show w' - (j + 1) = b by omega]; omega
      · intro hc
        simp only [Cond.Holds, Expr.val, Op.eval, frame, List.getD_cons_succ,
          List.getD_cons_zero] at hc
        have hc' : hi ≤ pos + 2 ^ b := by
          push_cast at hc; omega
        refine Ends.skip ⟨by simp [frame], pos, ((2 ^ b : ℕ) : ℤ), ?_, hI1, hI2, ?_⟩
        · simp only [State.mk.injEq, and_true]
          rw [update_frame_setLocal]
          simp [setLocal, L]
        · rw [show w' - (j + 1) = b by omega]; omega
    · rintro σ - ⟨pos, z, rfl, hI1, hI2, hI3⟩
      simp only [Nat.sub_self, pow_zero] at hI3
      exact ⟨z, by rw [show pos = ps by omega]⟩
    · rintro j σ hj - ⟨pos, z, rfl, -⟩
      simp [Expr.Safe, Expr.val, frame, L]
    · simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, Expr.cost]; omega
  refine Ends.seq 2 (38 * w' + 6 + 2) (Ends.set (by simp [Expr.Safe]) (by simp [Expr.cost])
    (by
      simp only [Expr.val, frame, List.getD_cons_succ, List.getD_cons_zero]
      exact Ends.seq (38 * w' + 6) 2 (hloop.mono le_rfl fun σ h => by
        obtain ⟨z, rfl⟩ := h
        exact Ends.set (by simp [Expr.Safe]) (by simp [Expr.cost]) (by simp [frame, L]))
        le_rfl)) (by omega)

end

end APSPResearch.Modular.SharedRows

end
end

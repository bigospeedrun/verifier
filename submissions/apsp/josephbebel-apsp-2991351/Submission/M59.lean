module

public import Submission.M35
public import Submission.M46
public import Submission.M47
public import Submission.M49
public import Submission.M50
public import Submission.M55
public import Submission.M57
public import Submission.M61

/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/

/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
Parameter and numerical refinements (c) 2026 Joshua Wharton, QFEX.
Author of modifications: Joshua Wharton <joshua@qfex.com>
-/

/-! ### merged from `Submission.ThreeSumApsp.RunningTimes.FromClaims` -/

section

/-!
# From running-time claims to programs: Theorem 5, Corollaries 15 and 16, Theorem 19

Let `M` be a reading of "is solved by a deterministic algorithm in time T".  If the running times of
`M` for a problem are realized on the word RAM (`RealizedWithin`), a claim about `M` with the bound
of an item of the paper gives that item as a statement about programs.  Each theorem asks only for
the problems that its item mentions.  The work is done by `exists_solves`, `exists_solves_pair` and
`solvedAt_of_realized`; what is left here is that the paper's bound is at least 1 on its domain
(`one_le_thinBound`, `add_one_le_splitBound`, `one_le_wantedBound`).
-/

@[expose] public section

open ThreeSumApsp.WordRam
open EndStatement (Instr)

namespace ThreeSumApsp.FromClaims

variable (M : DetTimeModel)

/-- **Theorem 5**, about programs, from the claim about `M`. -/
theorem Theorem5.of_claim
    (hR : ∀ T, M.thinProduct T → RealizedWithin (thinProduct []) (fun x => x.N) (fun x => x.U)
      (fun x => 1 ≤ x.D) fun x => T x.N x.D x.W.length x.U)
    (h : Claim.Theorem_5 M) : Items.Theorem_5 := by
  intro c
  obtain ⟨C, T, hT, hb⟩ := h (c : ℝ)
  refine exists_solves (hR T hT) c (C := C) ?_ ?_ ?_
  · rintro x ⟨-, h4, h18, -, hU⟩
    exact ⟨by omega, le_trans (Nat.one_le_pow _ _ (by omega)) h18, hU⟩
  · rintro x ⟨hk, h4, h18, hw, hU⟩
    exact hb x.N x.D x.W.length x.U hk h4 h18 hw (by rw [hU]; exact (cast_pow_eq _ _).le)
  · rintro x ⟨-, h4, h18, -, -⟩
    exact one_le_thinBound h4 h18

/-- The running times of `M` for the two lopsided triangle problems are realized on the word RAM, on
the instances with entries 0 and 1 and `D ≥ 1`. -/
structure LopRealized : Prop where
  /-- #Lop-AE-SparseTri. -/
  count : ∀ T, M.lopCount T → RealizedWithin lopCount (fun x => x.N) (fun x => x.U)
    (fun x => x.ZeroOne ∧ 1 ≤ x.D) fun x => T x.N x.D x.W.length
  /-- Lop-AE-SparseTri. -/
  detect : ∀ T, M.lopDetect T → RealizedWithin lopDetect (fun x => x.N) (fun x => x.U)
    (fun x => x.ZeroOne ∧ 1 ≤ x.D) fun x => T x.N x.D x.W.length

/-- The two lopsided triangle problems at once.  The entries are 0 and 1, so the magnitude is
`U = 1 = n^0`.  If the running times `Tc` and `Td` are both at most `C X`, where `X ≥ 1`, on the
instances in `dom`, then two programs solve these instances in `O(X)` steps. -/
private theorem exists_solves_lop (hR : LopRealized M) {Tc Td : ℕ → ℕ → ℕ → ℝ}
    (hTc : M.lopCount Tc) (hTd : M.lopDetect Td) {dom : ThinInstance → Prop}
    {X : ThinInstance → ℝ} {C : ℝ}
    (hdom : ∀ x, dom x → x.ZeroOne ∧ x.U = 1 ∧ 1 ≤ x.D ∧ x.D ^ 18 ≤ x.N)
    (hT : ∀ x, dom x → Tc x.N x.D x.W.length ≤ C * X x ∧ Td x.N x.D x.W.length ≤ C * X x)
    (hX : ∀ x, dom x → 1 ≤ X x) :
    ∃ (Pc Pd : List Instr) (b : ℕ) (K : ℝ),
      Solves lopCount Pc b dom (fun x => K * X x) ∧ Solves lopDetect Pd b dom fun x => K * X x := by
  have hdom' : ∀ x : ThinInstance, dom x → (x.ZeroOne ∧ 1 ≤ x.D) ∧ 1 ≤ x.N ∧ x.U = x.N ^ 0 := by
    intro x hx
    obtain ⟨hzero, hU, h1, h18⟩ := hdom x hx
    exact ⟨⟨hzero, h1⟩, le_trans (Nat.one_le_pow _ _ h1) h18, hU.trans (pow_zero _).symm⟩
  exact exists_solves_pair
    (exists_solves_nonneg (hR.count Tc hTc) 0 (C := C) hdom' (fun x hx => (hT x hx).1) hX)
    (exists_solves_nonneg (hR.detect Td hTd) 0 (C := C) hdom' (fun x hx => (hT x hx).2) hX) hX hX

/-- **Corollary 15**, about programs, from the claim about `M`. -/
theorem Corollary15.of_claim (hR : LopRealized M) (h : Claim.Corollary_15_general M) :
    Items.Corollary_15 := by
  obtain ⟨C, Tc, Td, -, hTc, hTd, hb⟩ := h
  refine exists_solves_lop M hR hTc hTd (C := C) ?_ ?_ ?_
  · rintro x ⟨hzero, hU, -, h4, h18⟩
    exact ⟨hzero, hU, by omega, h18⟩
  · rintro x ⟨-, -, hpow, h4, h18⟩
    exact hb x.N x.D x.W.length hpow h4 h18
  · rintro x ⟨-, -, -, h4, h18⟩
    exact (le_add_of_nonneg_left (Nat.cast_nonneg _)).trans (add_one_le_splitBound _ h4 h18)

/-- **Corollary 16**, about programs, from the claim about `M`. -/
theorem Corollary16.of_claim (hR : LopRealized M) (h : Claim.Corollary_16 M) :
    Items.Corollary_16 := by
  obtain ⟨C, Tc, Td, -, hTc, hTd, hb⟩ := h
  refine exists_solves_lop M hR hTc hTd (C := C) (fun _ hx => hx) ?_ ?_
  · rintro x ⟨-, -, h1, h18⟩
    exact hb x.N x.D x.W.length h1 h18
  · rintro x ⟨-, -, h1, h18⟩
    exact one_le_wantedBound h1 h18 _

/-- **Theorem 19**, about programs, from the two claims about `M`. -/
theorem Theorem19.of_claim
    (hR : ∀ T, M.exactTriangle T → Realized EndStatement.ExactTriangle T)
    (hfirst : Claim.Theorem_19_first M) (hsecond : Claim.Theorem_19_second M) :
    Items.Theorem_19 := by
  have hempty : ∀ x : EndStatement.ExactTriangle.Instance 0,
    EndStatement.ExactTriangle.input x = [] :=
    fun _ => rfl
  refine ⟨solvedInTime_of_one_le hempty fun κ hκ => ?_,
    solvedInTime_of_one_le hempty fun κ hκ => ?_,
    solvedInTime_of_one_le hempty fun κ hκ => ?_⟩
  · obtain ⟨C, T, hT, hb⟩ := hfirst κ (by exact_mod_cast hκ)
    exact solvedAt_of_realized T κ (hR T hT) hb
  · obtain ⟨C, T, hT, hb, -⟩ := hsecond κ (by exact_mod_cast hκ)
    exact solvedAt_of_realized T κ (hR T hT) (C := C) (by simpa only [pow_one] using hb)
  · obtain ⟨-, T, hT, -, C, hb⟩ := hsecond κ (by exact_mod_cast hκ)
    exact solvedAt_of_realized T κ (hR T hT) (C := C)
      (by simpa only [pow_zero, mul_one] using hb)

end ThreeSumApsp.FromClaims

end
end

/-! ### merged from `Submission.ThreeSumApsp.RunningTimes.Sec3.Corollary15_16.Layout` -/

section

/-!
# The thin matrix product and the lopsided triangle problems in the layout of the word RAM

A solver of the thin matrix product, of #Lop-AE-SparseTri or of Lop-AE-SparseTri gets its sizes, the
bound on the entries and its addresses as arguments.  The three problems on the word RAM have one
layout: the cells 0, 1, 2 hold N, D and the number w of wanted positions, then come X, Y, the rows
and the columns of the wanted positions, then the output.

One more procedure, `thinTop`, is appended to the program of the solver: it reads N, D, w, forms the
bound N^e by e multiplications (the instances have the bound U = N^κ on their entries, for a fixed
exponent κ; e = κ for the matrix product, e = 0 for matrices of zeros and ones), computes the
addresses, calls the solver, and returns 1.

* `pre_toThinU`: the input is an instance of the task;
* `thinTop_ends`: the run of the outermost call;
* `small_limN`, `input_le_limN`: the limits are polynomial in N and D, and the input fits;
* `realizedN`: from a solver to the word RAM; `realized_thinProduct` and `realized_lop` (with
  `realized_lopCount` and `realized_lopDetect`) are its uses.
-/

@[expose] public section

namespace Light.Sec3

open ThreeSumApsp ThreeSumApsp.WordRam

/-! ## The outermost procedure -/

/-- The outermost procedure.  Local 1 is N, 2 is the bound N^e, 3 is D, 4 is w; 5 to 9 are the
addresses of Y, of the rows, of the columns, of the output, and the free pointer. -/
def thinTop (e p : ℕ) : Stmt :=
  .set 1 (M (k 0)) ;;
  .set 2 (k 1) ;;
  powStmt e ;;
  .set 3 (M (k 1)) ;;
  .set 4 (M (k 2)) ;;
  .set 5 (k 3 +' v 1 *' v 3) ;;
  .set 6 (v 5 +' v 3 *' v 1) ;;
  .set 7 (v 6 +' v 4) ;;
  .set 8 (v 7 +' v 4) ;;
  .set 9 (v 8 +' v 4) ;;
  .call p [v 1, v 3, v 4, v 2, k 3, v 5, v 6, v 7, v 8, v 9] 0 ;;
  .set 0 (k 1)

/-- A problem in the layout of the thin matrix product. -/
def thinProb (A : ThinInstance → Bool → (ℕ → ℤ) → Prop) : Problem where
  Inst := ThinInstance
  params x := [x.N, x.D]
  input x := x.input []
  IsAnswer := A

/-- A task with the calling convention of the thin matrix product. -/
def thinTaskOf (pars : ThinInst → List ℕ) (Pre : ThinInst → (ℕ → ℤ) → ℕ → Prop)
    (Post : ThinInst → (ℕ → ℤ) → ℕ → ℤ → (ℕ → ℤ) → Prop) : TaskN where
  Inst := ThinInst
  pars := pars
  args x := [x.N, x.D, x.w, x.U, x.x, x.y, x.wi, x.wj, x.out]
  Pre := Pre
  Post := Post

/-- The instance of the task, with the bound U that is handed to the solver. -/
def toThinU (x : ThinInstance) (U : ℕ) : ThinInst where
  N := x.N
  D := x.D
  w := x.W.length
  U := U
  x := 3
  y := 3 + x.N * x.D
  wi := 3 + x.N * x.D + x.D * x.N
  wj := 3 + x.N * x.D + x.D * x.N + x.W.length
  out := 3 + x.N * x.D + x.D * x.N + x.W.length + x.W.length
  X := rowMajor x.X
  Y := rowMajor x.Y
  WI := x.W.map fun q => q.1.val
  WJ := x.W.map fun q => q.2.val

/-- The free pointer: the first cell after the output. -/
def outputEnd (x : ThinInstance) : ℕ :=
  3 + x.N * x.D + x.D * x.N + x.W.length + x.W.length + x.W.length

/-- The input: three numbers, the two matrices, and the rows and the columns of the wanted
positions. -/
theorem length_input (x : ThinInstance) :
    (x.input []).length = 3 + x.N * x.D + x.D * x.N + x.W.length + x.W.length := by
  have h1 : (rowMajor x.X).length = x.N * x.D := length_rowMajor _
  have h2 : (rowMajor x.Y).length = x.D * x.N := length_rowMajor _
  simp [ThinInstance.input, h1, h2]
  omega

/-- A part of a list lies in the memory that holds the list. -/
theorem seg_memOf_of_eq {L pre l post : List ℤ} {a : ℕ} (h : L = pre ++ l ++ post)
    (ha : pre.length = a) : Seg (memOf L) a l := by
  subst h ha
  exact seg_memOf _ _ _

/-- The matrix X in the input. -/
theorem seg_input_X (x : ThinInstance) : Seg (memOf (x.input [])) 3 (rowMajor x.X) :=
  seg_memOf_of_eq (pre := [(x.N : ℤ), x.D, x.W.length])
    (post := rowMajor x.Y ++ (x.W.map (fun q => (q.1.val : ℤ)) ++ x.W.map fun q => (q.2.val : ℤ)))
    (by simp [ThinInstance.input]) rfl

/-- The matrix Y in the input. -/
theorem seg_input_Y (x : ThinInstance) :
    Seg (memOf (x.input [])) (3 + x.N * x.D) (rowMajor x.Y) :=
  seg_memOf_of_eq (pre := [(x.N : ℤ), x.D, x.W.length] ++ rowMajor x.X)
    (post := x.W.map (fun q => (q.1.val : ℤ)) ++ x.W.map fun q => (q.2.val : ℤ))
    (by simp [ThinInstance.input]) (by have := length_rowMajor x.X; simp; omega)

/-- The rows of the wanted positions in the input. -/
theorem seg_input_rows (x : ThinInstance) :
    Seg (memOf (x.input [])) (3 + x.N * x.D + x.D * x.N) (x.W.map fun q => (q.1.val : ℤ)) :=
  seg_memOf_of_eq (pre := [(x.N : ℤ), x.D, x.W.length] ++ rowMajor x.X ++ rowMajor x.Y)
    (post := x.W.map fun q => (q.2.val : ℤ))
    (by simp [ThinInstance.input])
    (by have := length_rowMajor x.X; have := length_rowMajor x.Y; simp; omega)

/-- The columns of the wanted positions in the input. -/
theorem seg_input_cols (x : ThinInstance) :
    Seg (memOf (x.input [])) (3 + x.N * x.D + x.D * x.N + x.W.length)
      (x.W.map fun q => (q.2.val : ℤ)) :=
  seg_memOf_of_eq (pre := [(x.N : ℤ), x.D, x.W.length] ++ rowMajor x.X ++ rowMajor x.Y ++
      x.W.map fun q => (q.1.val : ℤ)) (post := [])
    (by simp [ThinInstance.input])
    (by have := length_rowMajor x.X; have := length_rowMajor x.Y; simp; omega)

/-- The instance lies in the memory that holds the input. -/
theorem pre_toThinU (x : ThinInstance) (hN : 1 ≤ x.N) (hD : 1 ≤ x.D) {U : ℕ} (hU : 1 ≤ U)
    (hX : ∀ i j, |x.X i j| ≤ (U : ℤ)) (hY : ∀ i j, |x.Y i j| ≤ (U : ℤ)) :
    (toThinU x U).Pre (memOf (x.input [])) (outputEnd x) := by
  exact
    { N_pos := hN
      D_pos := hD
      U_pos := hU
      lenX := length_rowMajor _
      lenY := length_rowMajor _
      lenWI := by simp [toThinU]
      lenWJ := by simp [toThinU]
      segX := seg_input_X x
      segY := seg_input_Y x
      segWI := by
        change Seg _ _ ((x.W.map fun q => q.1.val).map fun i : ℕ => (i : ℤ))
        rw [List.map_map]
        exact seg_input_rows x
      segWJ := by
        change Seg _ _ ((x.W.map fun q => q.2.val).map fun i : ℕ => (i : ℤ))
        rw [List.map_map]
        exact seg_input_cols x
      leX := fun v hv => by
        obtain ⟨i, j, rfl⟩ := mem_rowMajor hv
        exact hX i j
      leY := fun v hv => by
        obtain ⟨i, j, rfl⟩ := mem_rowMajor hv
        exact hY i j
      ltWI := fun i hi => by
        obtain ⟨q, -, rfl⟩ := List.mem_map.1 hi
        exact q.1.isLt
      ltWJ := fun i hi => by
        obtain ⟨q, -, rfl⟩ := List.mem_map.1 hi
        exact q.2.isLt
      nodup := by
        change ((x.W.map fun q => q.1.val).zip (x.W.map fun q => q.2.val)).Nodup
        rw [List.zip_map']
        refine x.nodup.map fun a b h => ?_
        simp only [Prod.mk.injEq] at h
        exact Prod.ext (Fin.ext h.1) (Fin.ext h.2)
      belowX := by simp only [toThinU, outputEnd]; omega
      belowY := by simp only [toThinU, outputEnd]; omega
      belowWI := by simp only [toThinU, outputEnd]; omega
      belowWJ := by simp only [toThinU, outputEnd]; omega
      belowOut := by simp only [toThinU, outputEnd]; omega
      apartX := Or.inr (by simp only [toThinU]; omega)
      apartY := Or.inr (by simp only [toThinU]; omega)
      apartWI := Or.inr (by simp only [toThinU]; omega)
      apartWJ := Or.inr (by simp only [toThinU]; omega) }

/-- The entries that the task asks for are the entries of the product. -/
theorem thinEntry_eq (x : ThinInstance) (I J : Fin x.N) :
    thinEntry x.N x.D (rowMajor x.X) (rowMajor x.Y) I J = (x.X * x.Y) I J := by
  rw [thinEntry, List.sum_map_range, Matrix.mul_apply, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [getD_rowMajor x.X I k, getD_rowMajor x.Y k J]

/-- The limits of the run on an instance, if the solver needs nd. -/
def runLimits (nd : Need) (x : ThinInstance) (e : ℕ) : Limits :=
  ⟨(nd.word + (outputEnd x + nd.cells) + x.N ^ e + x.N + x.D + 8 : ℕ), outputEnd x + nd.cells,
      nd.depth + 2⟩

/-- The first three cells of the input hold N, D and the number of wanted positions. -/
theorem memOf_input_N (x : ThinInstance) : memOf (x.input []) 0 = x.N := by
  simp [memOf, ThinInstance.input]

@[inherit_doc memOf_input_N]
theorem memOf_input_D (x : ThinInstance) : memOf (x.input []) 1 = x.D := by
  simp [memOf, ThinInstance.input]

@[inherit_doc memOf_input_N]
theorem memOf_input_w (x : ThinInstance) : memOf (x.input []) 2 = x.W.length := by
  simp [memOf, ThinInstance.input]

/-- The bound N^e is formed in local 2. -/
theorem pow_frame {lim : Limits} {P : Program} {d n : ℕ} (hn : 1 ≤ n) (e : ℕ) (μ : ℕ → ℤ)
    (hw : ((n ^ e : ℕ) : ℤ) ≤ lim.word) :
    Ends lim P d (powStmt e) ⟨frame [0, n, (1 : ℕ)], μ⟩ (4 * e) fun σ' =>
      σ' = ⟨frame [0, n, (n ^ e : ℕ)], μ⟩ := by
  simpa using pow_spec hn 0 μ e hw

/-- The run of the outermost call. -/
theorem thinTop_ends {pars : ThinInst → List ℕ} {Pre : ThinInst → (ℕ → ℤ) → ℕ → Prop}
    {Post : ThinInst → (ℕ → ℤ) → ℕ → ℤ → (ℕ → ℤ) → Prop} {P : Program} {p : ℕ}
    {Tn : List ℕ → ℕ} {need : List ℕ → Need}
    (hsol : SolvesN (thinTaskOf pars Pre Post) P p Tn need) (e : ℕ) (x : ThinInstance)
    (hN : 1 ≤ x.N) (hpre : Pre (toThinU x (x.N ^ e)) (memOf (x.input [])) (outputEnd x)) :
    Ends (runLimits (need (pars (toThinU x (x.N ^ e)))) x e) (P ++ [thinTop e p]) 0
      (mainStmt P.length) ⟨frame [0, 0, 0], memOf (x.input [])⟩
      (Tn (pars (toThinU x (x.N ^ e))) + (4 * e + 60))
      fun σ' => ∃ r, Post (toThinU x (x.N ^ e)) (memOf (x.input [])) (outputEnd x) r σ'.mem := by
  generalize hnd : need (pars (toThinU x (x.N ^ e))) = nd
  generalize hT₀ : Tn (pars (toThinU x (x.N ^ e))) = T₀
  generalize hlim : runLimits nd x e = lim
  have hword : lim.word =
      ((nd.word + (outputEnd x + nd.cells) + x.N ^ e + x.N + x.D + 8 : ℕ) : ℤ) := by
    rw [← hlim]; rfl
  have hspace : lim.space = outputEnd x + nd.cells := by rw [← hlim]; rfl
  have hdepth : lim.depth = nd.depth + 2 := by rw [← hlim]; rfl
  have hfree : outputEnd x = 3 + x.N * x.D + x.D * x.N + x.W.length + x.W.length + x.W.length := rfl
  have hw : (lim.space : ℤ) ≤ lim.word := by rw [hword, hspace]; exact_mod_cast (by omega)
  have h8 : (8 : ℤ) ≤ lim.word := by rw [hword]; exact_mod_cast (by omega)
  have hUw : ((x.N ^ e : ℕ) : ℤ) ≤ lim.word := by rw [hword]; exact_mod_cast (by omega)
  have hok : nd.Ok lim (outputEnd x) (1 + 1) :=
    ⟨by rw [hword]; exact_mod_cast (by omega), by omega, hw, by omega⟩
  have hm : Meets lim (P ++ [thinTop e p]) p (1 + 1)
      [x.N, x.D, x.W.length, (x.N ^ e : ℕ), (3 : ℕ), (3 + x.N * x.D : ℕ),
        (3 + x.N * x.D + x.D * x.N : ℕ), (3 + x.N * x.D + x.D * x.N + x.W.length : ℕ),
        (3 + x.N * x.D + x.D * x.N + x.W.length + x.W.length : ℕ), (outputEnd x : ℕ)]
      (memOf (x.input [])) T₀ (Post (toThinU x (x.N ^ e)) (memOf (x.input [])) (outputEnd x)) :=
    hT₀ ▸ hsol.meets [thinTop e p] (toThinU x (x.N ^ e)) hpre (hnd ▸ hok)
  unfold mainStmt
  refine Ends.call (body := thinTop e p) (T₀ + 4 * e + 49) (by simp) (by simp) (by omega) ?_
    (by simp; omega)
  change Ends lim _ 1 (thinTop e p) ⟨frame [0, 0], memOf (x.input [])⟩ _ _
  -- N := mem[0]; U := 1
  light_set (x.N : ℕ) using memOf_input_N
  light_set (1 : ℕ)
  -- U := N^e
  refine Ends.next (4 * e) ((pow_frame hN e _ hUw).mono le_rfl ?_)
  rintro _ rfl
  -- D := mem[1]; w := mem[2]
  light_set (x.D : ℕ) using memOf_input_D
  light_set (x.W.length : ℕ) using memOf_input_w
  -- the addresses of Y, of the rows, of the columns, of the output, and the free pointer
  light_set (3 + x.N * x.D : ℕ)
  light_set (3 + x.N * x.D + x.D * x.N : ℕ)
  light_set (3 + x.N * x.D + x.D * x.N + x.W.length : ℕ)
  light_set (3 + x.N * x.D + x.D * x.N + x.W.length + x.W.length : ℕ)
  light_set (outputEnd x : ℕ)
  -- the solver; the result is 1
  refine Ends.callToThen hm fun r μ' hpost => ?_
  light_set (1 : ℕ)
  exact ⟨r, hpost⟩

/-! ## The limits are polynomial in N and D -/

/-- There are at most N² wanted positions. -/
theorem length_W_le (x : ThinInstance) : x.W.length ≤ x.N * x.N := by
  have := x.nodup.length_le_card
  simpa using this

theorem polyBound_two (s k N D : ℕ) : polyBound s k [N, D] = 2 ^ s * ((N + 1) * (D + 1)) ^ k := by
  simp [polyBound]

/-- A bound in N, D, the number of wanted positions and N^e is a bound in N and D. -/
theorem polyBound_four (s k κ e : ℕ) (he : e ≤ κ) (x : ThinInstance) (hN : 1 ≤ x.N) :
    polyBound s k [x.N, x.D, x.W.length, x.N ^ e] ≤ polyBound s ((κ + 4) * k) [x.N, x.D] := by
  have hw := length_W_le x
  rw [polyBound_two, pow_mul]
  simp only [polyBound, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  refine Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ k)
  have hX : x.N + 1 ≤ (x.N + 1) * (x.D + 1) := Nat.le_mul_of_pos_right _ (by omega)
  have hX1 : 1 ≤ (x.N + 1) * (x.D + 1) := by omega
  have h1 : x.W.length + 1 ≤ ((x.N + 1) * (x.D + 1)) ^ 2 := by
    calc x.W.length + 1 ≤ (x.N + 1) ^ 2 := by
          have : (x.N + 1) ^ 2 = x.N * x.N + 2 * x.N + 1 := by ring
          omega
      _ ≤ _ := Nat.pow_le_pow_left hX 2
  have h2 : x.N ^ e + 1 ≤ ((x.N + 1) * (x.D + 1)) ^ (κ + 1) := by
    have a1 : x.N ^ e ≤ (x.N + 1) ^ κ :=
      (Nat.pow_le_pow_left (by omega) e).trans (Nat.pow_le_pow_right (by omega) he)
    have a2 : 1 ≤ (x.N + 1) ^ κ := Nat.one_le_pow _ _ (by omega)
    have a3 : 2 * (x.N + 1) ^ κ ≤ (x.N + 1) * (x.N + 1) ^ κ := Nat.mul_le_mul_right _ (by omega)
    calc x.N ^ e + 1 ≤ (x.N + 1) ^ (κ + 1) := by rw [pow_succ']; omega
      _ ≤ _ := Nat.pow_le_pow_left hX _
  calc (x.N + 1) * ((x.D + 1) * ((x.W.length + 1) * (x.N ^ e + 1)))
      = ((x.N + 1) * (x.D + 1)) * ((x.W.length + 1) * (x.N ^ e + 1)) := by ring
    _ ≤ ((x.N + 1) * (x.D + 1)) *
        (((x.N + 1) * (x.D + 1)) ^ 2 * ((x.N + 1) * (x.D + 1)) ^ (κ + 1)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul h1 h2)
    _ = ((x.N + 1) * (x.D + 1)) ^ (κ + 4) := by ring

/-- The same without the bound on the entries. -/
theorem polyBound_three (s k κ : ℕ) (x : ThinInstance) (hN : 1 ≤ x.N) :
    polyBound s k [x.N, x.D, x.W.length] ≤ polyBound s ((κ + 4) * k) [x.N, x.D] := by
  refine le_trans ?_ (polyBound_four s k κ 0 (Nat.zero_le _) x hN)
  simp only [polyBound, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  refine Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ k)
  refine Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ?_)
  exact Nat.le_mul_of_pos_right _ (by omega)

/-- The limits are polynomial in N and D. -/
theorem small_limN {nd : Need} {s k' κ e : ℕ} {x : ThinInstance} (he : e ≤ κ)
    (h1 : nd.word ≤ polyBound s k' [x.N, x.D])
    (h2 : nd.cells ≤ polyBound s k' [x.N, x.D]) (h3 : nd.depth ≤ polyBound s k' [x.N, x.D]) :
    Small (s + 5) (k' + κ + 2) [x.N, x.D] (runLimits nd x e) := by
  -- With X = (N + 1)(D + 1) and Z = 2^s X^(k' + κ + 2), each summand of the limits is at most a
  -- small multiple of Z, and the multiples add up to at most 32.
  have hw := length_W_le x
  rw [polyBound_two] at h1 h2 h3
  have hgoal : polyBound (s + 5) (k' + κ + 2) [x.N, x.D] =
      32 * (2 ^ s * ((x.N + 1) * (x.D + 1)) ^ (k' + κ + 2)) := by
    rw [polyBound_two, pow_add 2 s 5]
    ring
  -- The quantities that occur, in terms of X.
  have hXN : x.N + 1 ≤ (x.N + 1) * (x.D + 1) := Nat.le_mul_of_pos_right _ (by omega)
  have hXD : x.D + 1 ≤ (x.N + 1) * (x.D + 1) := Nat.le_mul_of_pos_left _ (by omega)
  have hND : x.N * x.D ≤ (x.N + 1) * (x.D + 1) := Nat.mul_le_mul (by omega) (by omega)
  have hDN : x.D * x.N = x.N * x.D := Nat.mul_comm _ _
  have hNN : x.N * x.N ≤ ((x.N + 1) * (x.D + 1)) ^ 2 := by
    rw [sq]
    exact Nat.mul_le_mul (by omega) (by omega)
  have hNe : x.N ^ e ≤ ((x.N + 1) * (x.D + 1)) ^ κ :=
    (Nat.pow_le_pow_left (by omega) e).trans (Nat.pow_le_pow_right (by omega) he)
  generalize (x.N + 1) * (x.D + 1) = X at *
  have hX : 1 ≤ X := by omega
  -- The powers of X that occur are at most X^(k' + κ + 2), which is at most Z.
  have e1 : X ^ k' ≤ X ^ (k' + κ + 2) := Nat.pow_le_pow_right hX (by omega)
  have e2 : X ^ 2 ≤ X ^ (k' + κ + 2) := Nat.pow_le_pow_right hX (by omega)
  have e3 : X ^ κ ≤ X ^ (k' + κ + 2) := Nat.pow_le_pow_right hX (by omega)
  have e4 : X ≤ X ^ (k' + κ + 2) := by
    calc X = X ^ 1 := (pow_one _).symm
      _ ≤ _ := Nat.pow_le_pow_right hX (by omega)
  have e5 : 2 ^ s * X ^ k' ≤ 2 ^ s * X ^ (k' + κ + 2) := Nat.mul_le_mul_left _ e1
  have e6 : X ^ (k' + κ + 2) ≤ 2 ^ s * X ^ (k' + κ + 2) := Nat.le_mul_of_pos_left _ (by positivity)
  generalize 2 ^ s * X ^ (k' + κ + 2) = Z at *
  generalize X ^ (k' + κ + 2) = Y at *
  have hfree : outputEnd x = 3 + x.N * x.D + x.D * x.N + x.W.length + x.W.length + x.W.length := rfl
  refine ⟨?_, ?_, ?_, ?_⟩ <;> try rw [hgoal]
  · simp only [runLimits]
    positivity
  · simp only [runLimits]
    exact_mod_cast
        (by omega : nd.word + (outputEnd x + nd.cells) + x.N ^ e + x.N + x.D + 8 ≤ 32 * Z)
  · simp only [runLimits]
    omega
  · simp only [runLimits]
    omega

/-- Every number of the input fits in a word. -/
theorem input_le_limN (nd : Need) (x : ThinInstance) (e : ℕ)
    (hX : ∀ i j, |x.X i j| ≤ ((x.N ^ e : ℕ) : ℤ)) (hY : ∀ i j, |x.Y i j| ≤ ((x.N ^ e : ℕ) : ℤ)) :
    ∀ v ∈ x.input [], |v| ≤ (runLimits nd x e).word := by
  have hfree : outputEnd x = 3 + x.N * x.D + x.D * x.N + x.W.length + x.W.length + x.W.length := rfl
  have hp0 : (0 : ℤ) ≤ (x.N : ℤ) ^ e := by positivity
  intro v hv
  refine le_trans (b := ((outputEnd x + x.N ^ e + x.N + x.D : ℕ) : ℤ)) ?_ (by
    simp only [runLimits]
    exact_mod_cast (by omega))
  simp only [ThinInstance.input, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_map] at hv
  push_cast
  rcases hv with ((((rfl | rfl | rfl) | hv) | hv) | ⟨q, -, rfl⟩) | ⟨q, -, rfl⟩
  · rw [abs_of_nonneg (by positivity)]; omega
  · rw [abs_of_nonneg (by positivity)]; omega
  · rw [abs_of_nonneg (by positivity)]; omega
  · obtain ⟨i, j, rfl⟩ := mem_rowMajor hv
    have := hX i j
    push_cast at this
    omega
  · obtain ⟨i, j, rfl⟩ := mem_rowMajor hv
    have := hY i j
    push_cast at this
    omega
  · rw [abs_of_nonneg (by positivity)]
    have := q.1.isLt
    omega
  · rw [abs_of_nonneg (by positivity)]
    have := q.2.isLt
    omega

/-! ## From a solver to the word RAM -/

/-- **If a task with the calling convention of the thin matrix product is solved, the problem is
solved on the word RAM** within a constant times the time of the solver.  The bound that is handed
to the solver is N^(e κ). -/
theorem realizedN {A : ThinInstance → Bool → (ℕ → ℤ) → Prop} {pars : ThinInst → List ℕ}
    {Pre : ThinInst → (ℕ → ℤ) → ℕ → Prop}
    {Post : ThinInst → (ℕ → ℤ) → ℕ → ℤ → (ℕ → ℤ) → Prop} {dom : ThinInstance → Prop}
    {T : ThinInstance → ℝ} (e : ℕ → ℕ) (he : ∀ κ, e κ ≤ κ) {P : Program} {p : ℕ}
    {Tn : List ℕ → ℕ} {need : List ℕ → Need} (hpoly : PolyNeedN need)
    (hsol : SolvesN (thinTaskOf pars Pre Post) P p Tn need)
    (hpre : ∀ κ x, dom x → 1 ≤ x.N → x.U = x.N ^ κ →
      Pre (toThinU x (x.N ^ e κ)) (memOf (x.input [])) (outputEnd x))
    (hpost : ∀ κ x r μ', dom x → 1 ≤ x.N → x.U = x.N ^ κ →
      Post (toThinU x (x.N ^ e κ)) (memOf (x.input [])) (outputEnd x) r μ' →
      A x true fun i => μ' ((x.input []).length + i))
    (hpars : ∀ κ x s k, 1 ≤ x.N →
      polyBound s k (pars (toThinU x (x.N ^ e κ))) ≤ polyBound s ((κ + 4) * k) [x.N, x.D])
    (hle : ∀ κ x, dom x → 1 ≤ x.N → x.U = x.N ^ κ →
      (∀ i j, |x.X i j| ≤ ((x.N ^ e κ : ℕ) : ℤ)) ∧ ∀ i j, |x.Y i j| ≤ ((x.N ^ e κ : ℕ) : ℤ))
    (hT : ∀ κ x, dom x → 1 ≤ x.N → x.U = x.N ^ κ → (Tn (pars (toThinU x (x.N ^ e κ))) : ℝ) ≤ T x) :
    RealizedWithin (thinProb A) (fun x => x.N) (fun x => x.U) dom T := by
  obtain ⟨s, k, hpoly⟩ := hpoly
  intro κ
  -- The program with the outermost call solves the problem within T x + (4 e + 60) steps of the
  -- language, under polynomial limits; `solves_of_programSolves` carries this to the word RAM.
  have htop : ProgramSolves (thinProb A) (P ++ [thinTop (e κ) p]) P.length false (s + 5)
      ((κ + 4) * k + κ + 2) (fun x => dom x ∧ 1 ≤ x.N ∧ x.U = x.N ^ κ)
      (fun x => T x + ((4 * e κ + 60 : ℕ) : ℝ)) := by
    rintro x ⟨hd, hn, hU⟩
    obtain ⟨σ', c, hex, hc, r, hq⟩ := thinTop_ends hsol (e κ) x hn (hpre κ x hd hn hU)
    obtain ⟨b1, b2, b3⟩ := hpoly (pars (toThinU x (x.N ^ e κ)))
    have hb := hpars κ x s k hn
    refine ⟨_, σ', c, hex, ?_, ?_, small_limN (he κ) (b1.trans hb) (b2.trans hb) (b3.trans hb),
      hpost κ x r _ hd hn hU hq⟩
    · have : (c : ℝ) ≤ (Tn (pars (toThinU x (x.N ^ e κ))) : ℝ) + ((4 * e κ + 60 : ℕ) : ℝ) := by
        exact_mod_cast hc
      linarith [hT κ x hd hn hU]
    · exact input_le_limN _ x _ (hle κ x hd hn hU).1 (hle κ x hd hn hU).2
  refine ⟨_, _, (timeConst (P ++ [thinTop (e κ) p]) false : ℝ) * (((4 * e κ + 60 : ℕ) : ℝ) + 1),
    by positivity,
    (solves_of_programSolves htop (r := 2) fun x => by simp [thinProb]).mono le_rfl
      (fun _ hx => hx) ?_⟩
  rintro x ⟨hd, hn, hU⟩
  have h0 : (0 : ℝ) ≤ T x := le_trans (by positivity) (hT κ x hd hn hU)
  have hK : (0 : ℝ) ≤ (timeConst (P ++ [thinTop (e κ) p]) false : ℝ) := by positivity
  have hE : (0 : ℝ) ≤ ((4 * e κ + 60 : ℕ) : ℝ) := by positivity
  nlinarith [mul_nonneg (mul_nonneg hK hE) h0]

/-! ## The three problems -/

/-- The answers that the tasks ask for are the wanted entries of the product. -/
theorem out_eq (x : ThinInstance) {U : ℕ} {μ' : ℕ → ℤ} {f : ℤ → ℤ}
    (h : Seg μ' (toThinU x U).out ((thinOut x.N x.D (rowMajor x.X) (rowMajor x.Y)
      (x.W.map fun q => q.1.val) (x.W.map fun q => q.2.val)).map f))
    (i : ℕ) (hi : i < x.W.length) :
    μ' ((x.input []).length + i) = f ((x.X * x.Y) x.W[i].1 x.W[i].2) := by
  have h1 := h i (by simp [thinOut]; exact hi)
  have h2 : (toThinU x U).out = (x.input []).length := (length_input x).symm
  rw [h2] at h1
  rw [h1]
  simp only [thinOut, List.getElem_map, List.getElem_zip]
  rw [thinEntry_eq]

/-- **The thin matrix product**: if the task is solved in time T, the wanted entries are computed on
the word RAM within a constant times T. -/
theorem realized_thinProduct (T : ℕ → ℕ → ℕ → ℝ → ℝ) (h : ThinSolvedIn T) :
    RealizedWithin (thinProduct []) (fun x => x.N) (fun x => x.U) (fun x => 1 ≤ x.D)
      (fun x => T x.N x.D x.W.length x.U) := by
  obtain ⟨P, p, Tn, need, hpoly, hsol, hT⟩ := h
  refine realizedN (A := (thinProduct []).IsAnswer) (pars := thinTask.pars) (Pre := thinTask.Pre)
    (Post := thinTask.Post) id
    (fun _ => le_rfl) hpoly hsol ?_ ?_ ?_ ?_ ?_
  · intro κ x hD hN hU
    exact pre_toThinU x hN hD (Nat.one_le_pow _ _ hN) (fun i j => hU ▸ x.boundX i j)
      (fun i j => hU ▸ x.boundY i j)
  · rintro κ x r μ' hD hN hU ⟨hseg, -⟩
    refine ⟨rfl, fun i hi => ?_⟩
    have := out_eq x (U := x.N ^ κ) (μ' := μ') (f := id) (by rw [List.map_id]; exact hseg) i hi
    exact this
  · intro κ x s k hN
    exact polyBound_four s k κ κ le_rfl x hN
  · intro κ x hD hN hU
    exact ⟨fun i j => hU ▸ x.boundX i j, fun i j => hU ▸ x.boundY i j⟩
  · intro κ x hD hN hU
    have := hT x.N x.D x.W.length x.W.length (x.N ^ κ) x.U hN hD (Nat.one_le_pow _ _ hN) le_rfl
      (by rw [hU])
    exact this

/-- The entries of matrices of zeros and ones are at most 1 = N^0. -/
theorem zeroOne_le {x : ThinInstance} (h : x.ZeroOne) :
    (∀ i j, |x.X i j| ≤ ((x.N ^ 0 : ℕ) : ℤ)) ∧ ∀ i j, |x.Y i j| ≤ ((x.N ^ 0 : ℕ) : ℤ) := by
  refine ⟨fun i j => ?_, fun i j => ?_⟩
  · rcases h.1 i j with e | e <;> simp [e]
  · rcases h.2 i j with e | e <;> simp [e]

/-- The instance of the two lopsided triangle tasks lies in the memory that holds the input. -/
theorem pre_lop {x : ThinInstance} (h : x.ZeroOne) (hD : 1 ≤ x.D) (hN : 1 ≤ x.N) :
    (toThinU x (x.N ^ 0)).Pre (memOf (x.input [])) (outputEnd x) ∧ (toThinU x (x.N ^ 0)).ZeroOne ∧
      (toThinU x (x.N ^ 0)).U = 1 := by
  refine ⟨pre_toThinU x hN hD (by simp) (zeroOne_le h).1 (zeroOne_le h).2,
    ⟨fun v hv => ?_, fun v hv => ?_⟩, by simp [toThinU]⟩
  · obtain ⟨i, j, rfl⟩ := mem_rowMajor hv
    exact h.1 i j
  · obtain ⟨i, j, rfl⟩ := mem_rowMajor hv
    exact h.2 i j

/-- **The two lopsided triangle problems**: what differs between them is how the answers are read
off the memory (hpost). -/
theorem realized_lop {A : ThinInstance → Bool → (ℕ → ℤ) → Prop}
    {Post : ThinInst → (ℕ → ℤ) → ℕ → ℤ → (ℕ → ℤ) → Prop} (T : ℕ → ℕ → ℕ → ℝ)
    (h : LopSolvedIn (thinTaskOf lopCountTask.pars lopCountTask.Pre Post) T)
    (hpost : ∀ (x : ThinInstance) r μ', x.ZeroOne →
      Post (toThinU x (x.N ^ 0)) (memOf (x.input [])) (outputEnd x) r μ' →
      A x true fun i => μ' ((x.input []).length + i)) :
    RealizedWithin (thinProb A) (fun x => x.N) (fun x => x.U) (fun x => x.ZeroOne ∧ 1 ≤ x.D)
      (fun x => T x.N x.D x.W.length) := by
  obtain ⟨P, p, Tn, need, hpoly, hsol, hT⟩ := h
  refine realizedN (fun _ => 0) (fun _ => Nat.zero_le _) hpoly hsol ?_ ?_ ?_ ?_ ?_
  · rintro κ x ⟨hZ, hD⟩ hN -
    exact pre_lop hZ hD hN
  · rintro κ x r μ' ⟨hZ, -⟩ - - hp
    exact hpost x r μ' hZ hp
  · intro κ x s k hN
    exact polyBound_three s k κ x hN
  · rintro κ x ⟨hZ, -⟩ - -
    exact zeroOne_le hZ
  · rintro κ x ⟨-, hD⟩ hN -
    exact hT x.N x.D x.W.length x.W.length hN hD le_rfl

/-- **#Lop-AE-SparseTri**: if the task is solved in time T, the problem is solved on the word RAM
within a constant times T. -/
theorem realized_lopCount (T : ℕ → ℕ → ℕ → ℝ) (h : LopSolvedIn lopCountTask T) :
    RealizedWithin lopCount (fun x => x.N) (fun x => x.U) (fun x => x.ZeroOne ∧ 1 ≤ x.D)
      (fun x => T x.N x.D x.W.length) := by
  refine realized_lop (A := lopCount.IsAnswer) (Post := lopCountTask.Post) T h ?_
  rintro x r μ' hZ ⟨hseg, -⟩
  refine ⟨rfl, fun i hi => ?_⟩
  have := out_eq x (U := x.N ^ 0) (μ' := μ') (f := id) (by rw [List.map_id]; exact hseg) i hi
  exact this.trans (Footnote8.zero_one x.X x.Y x.W.toFinset hZ.1 hZ.2 _ _)

/-- **Lop-AE-SparseTri**: if the task is solved in time T, the problem is solved on the word RAM
within a constant times T. -/
theorem realized_lopDetect (T : ℕ → ℕ → ℕ → ℝ) (h : LopSolvedIn lopDetectTask T) :
    RealizedWithin lopDetect (fun x => x.N) (fun x => x.U) (fun x => x.ZeroOne ∧ 1 ≤ x.D)
      (fun x => T x.N x.D x.W.length) := by
  refine realized_lop (A := lopDetect.IsAnswer) (Post := lopDetectTask.Post) T h ?_
  rintro x r μ' hZ ⟨hseg, -⟩
  refine ⟨rfl, fun i hi => ?_⟩
  have := out_eq x (U := x.N ^ 0) (μ' := μ') (f := fun v => if v = 0 then 0 else 1) hseg i hi
  simp only
  rw [this, Footnote8.zero_one x.X x.Y x.W.toFinset hZ.1 hZ.2]
  have hiff := LopInstance.numTriangles_ne_zero_iff x.lop x.W[i].1 x.W[i].2
  constructor
  · intro hin
    rw [if_neg]
    exact_mod_cast hiff.2 hin
  · intro hnot
    rw [if_pos]
    have : ¬ x.lop.numTriangles x.W[i].1 x.W[i].2 ≠ 0 := fun hne => hnot (hiff.1 hne)
    exact_mod_cast not_not.1 this

end Light.Sec3

end
end

/-! ### merged from `Submission.ThreeSumApsp.RunningTimes.Sec3.Corollary15_16` -/

section

/-!
# Corollaries 15 and 16 on the word RAM

The route, as in the paper.  The number of triangles through a query pair is an entry of the product
of the two biadjacency matrices, and detection follows from counting.  So Theorem 5 gives the first
case of Corollary 15; splitting the query pairs into pieces gives the general case; and the offline
form of Corollary 26 gives Corollary 16.  These are claims about programs of the light language
(`claim_corollary_15_first`, `claim_corollary_15`, `claim_corollary_16`).  The outermost procedures
for the input layout and the compiler (`Light.Sec3.realized_lopCount`,
`Light.Sec3.realized_lopDetect`, together `lopRealized`) carry them to the word RAM.
-/

public section

open ThreeSumApsp ThreeSumApsp.WordRam

namespace Light.Sec3

/-- Corollary 15, the case of at most `n²/√D` query pairs, for programs of the light language. -/
theorem claim_corollary_15_first : Claim.Corollary_15_first lightModel :=
  Corollary15.first_of_theorem_5 _ Sec2.claim_theorem_5
    claim_lopCountFromThinProduct claim_lopDetectFromCount

/-- Corollary 15, the general case, for programs of the light language. -/
theorem claim_corollary_15 : Claim.Corollary_15_general lightModel :=
  Corollary15.general_of_theorem_5 _ Sec2.claim_theorem_5
    claim_lopCountFromThinProduct claim_lopSplit claim_lopDetectFromCount

/-- Corollary 16 for programs of the light language. -/
theorem claim_corollary_16 : Claim.Corollary_16 lightModel :=
  Corollary16.of_corollary_26 _ Sec4.claim_corollary_26_wanted
    claim_lopCountFromThinProduct claim_lopDetectFromCount

/-- The outermost procedures and the compiler carry the running times of both problems to the word
RAM. -/
theorem lopRealized : FromClaims.LopRealized lightModel :=
  ⟨realized_lopCount, realized_lopDetect⟩

end Light.Sec3

namespace ThreeSumApsp

/-- **Corollary 15**, on the word RAM. -/
theorem wordRam_corollary_15 : Items.Corollary_15 :=
  FromClaims.Corollary15.of_claim _ Light.Sec3.lopRealized Light.Sec3.claim_corollary_15

/-- **Corollary 16**, on the word RAM. -/
theorem wordRam_corollary_16 : Items.Corollary_16 :=
  FromClaims.Corollary16.of_claim _ Light.Sec3.lopRealized Light.Sec3.claim_corollary_16

end ThreeSumApsp

end
end

/-! ### merged from `Submission.ThreeSumApsp.TimeClaims.Sec3.Theorem19` -/

section

/-!
# Theorem 19 from Theorem 17 and Corollaries 15 and 16

Theorem 17 reduces Exact Triangle to `4 n g` calls of Lop-AE-SparseTri plus some extra time.  The
proof of Theorem 19 puts in the cost of one call (Corollary 15 or Corollary 16) and the parameters
`D` and `g`, and adds up.  Both routes have the same three steps:

1. the parameters satisfy the hypotheses of Theorem 17 and of the corollary (`Theorem19.choice_*`);
2. one call, with the reading of its answers, costs `O(I)` (`call_cost_corollary_15` and
   `call_cost_corollary_16`);
3. the sum of all terms is `O(κ P)` (`Theorem19.total_*`, the calculation of the proof of
   Theorem 19).

`time_le_of_calls` puts the three steps together.  The result keeps the dependence on `κ`
(`Claim.Theorem_19_explicit`).  From it follow the two bounds as printed, for every constant `κ`
(`Claim.Theorem_19_explicit.eventually_le`), and a bound for all sizes and all bounds on the
weights, which is what Theorem 21 is applied to (`exactTriangleUniform_of_explicit`): small sizes by
brute force (`dominated_bruteForce`), large sizes by the explicit bound with
`κ = max 1 (log u / log s)` (`dominated_explicit`).
-/

@[expose] public section

namespace ThreeSumApsp

/-- **How both routes of Theorem 19 end.**  Theorem 17 bounds the time by
`calls · call + C · extra`.  If one call costs at most `c I`, and if the calculation of the proof of
Theorem 19 bounds `calls · c I + C · extra` by `B`, then the time is at most `B`. -/
theorem time_le_of_calls {T calls call I extra B C c : ℝ}
    (h17 : T ≤ calls * call + C * extra) (hcall : call ≤ c * I)
    (hsum : calls * (c * I) + C * extra ≤ B) (hcalls : 0 ≤ calls) : T ≤ B :=
  (h17.trans (add_le_add (mul_le_mul_of_nonneg_left hcall hcalls) le_rfl)).trans hsum

/-- One call on the route through Corollary 16, with the reading of its answers, costs
`O(n²/D^{0.063})`: an instance has `|W| ≤ n²/√D` query pairs, so `|W| D^{0.437} ≤ n²/D^{0.063}`. -/
theorem call_cost_corollary_16 {n D : ℕ} {t C C₁₆ : ℝ} (hD : 1 ≤ D) (hC : 0 ≤ C) (hC₁₆ : 0 ≤ C₁₆)
    (ht : t ≤ C₁₆ * wantedBound n D (queryCap n D)) :
    t + C * ((n : ℝ) ^ 2 / Real.sqrt D)
      ≤ (2 * C₁₆ + C) * ((n : ℝ) ^ 2 / (D : ℝ) ^ (0.063 : ℝ)) := by
  have hD0 : (0 : ℝ) < D := by exact_mod_cast hD
  have hpos₁ : 0 < (D : ℝ) ^ (0.437 : ℝ) := Real.rpow_pos_of_pos hD0 _
  have hpos₂ : 0 < (D : ℝ) ^ (0.063 : ℝ) := Real.rpow_pos_of_pos hD0 _
  have hsqrt : Real.sqrt D = (D : ℝ) ^ (0.437 : ℝ) * (D : ℝ) ^ (0.063 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hD0]
    norm_num
  have hquery : (queryCap n D : ℝ) * (D : ℝ) ^ (0.437 : ℝ)
      ≤ (n : ℝ) ^ 2 / (D : ℝ) ^ (0.063 : ℝ) :=
    calc (queryCap n D : ℝ) * (D : ℝ) ^ (0.437 : ℝ)
        ≤ (n : ℝ) ^ 2 / Real.sqrt D * (D : ℝ) ^ (0.437 : ℝ) :=
          mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity)) hpos₁.le
      _ = (n : ℝ) ^ 2 / (D : ℝ) ^ (0.063 : ℝ) := by
          rw [hsqrt]
          field_simp
  have hread := sq_div_sqrt_le_sq_div_rpow n hD (a := 0.063) (by norm_num)
  calc t + C * ((n : ℝ) ^ 2 / Real.sqrt D)
      ≤ C₁₆ * ((n : ℝ) ^ 2 / (D : ℝ) ^ (0.063 : ℝ) + (n : ℝ) ^ 2 / (D : ℝ) ^ (0.063 : ℝ))
          + C * ((n : ℝ) ^ 2 / (D : ℝ) ^ (0.063 : ℝ)) :=
        add_le_add (ht.trans (mul_le_mul_of_nonneg_left (add_le_add hquery le_rfl) hC₁₆))
          (mul_le_mul_of_nonneg_left hread hC)
    _ = (2 * C₁₆ + C) * ((n : ℝ) ^ 2 / (D : ℝ) ^ (0.063 : ℝ)) := by ring

/-- One call on the route through Corollary 15, with the reading of its answers, costs
`O(n² log² D / D^{1/18})`. -/
theorem call_cost_corollary_15 {n D : ℕ} {t C C₁₅ : ℝ} (hD : 4 ≤ D) (hC : 0 ≤ C)
    (ht : t ≤ C₁₅ * thinBound n D) :
    t + C * ((n : ℝ) ^ 2 / Real.sqrt D) ≤ (C₁₅ + C) * thinBound n D :=
  calc t + C * ((n : ℝ) ^ 2 / Real.sqrt D) ≤ C₁₅ * thinBound n D + C * thinBound n D :=
        add_le_add ht (mul_le_mul_of_nonneg_left (sq_div_sqrt_le_thinBound n hD) hC)
    _ = _ := by ring

/-- The deduction "By Theorem 5" in the proof of Theorem 19: from Theorem 17 (with
Strassen's algorithm) and the first case of Corollary 15, with `D` the largest power of four at most
`n^{1/18}` and `g = ⌈D^{1/36}⌉`. -/
theorem Theorem19.explicit_of_theorem_17_corollary_15 (M : DetTimeModel)
    (h17 : Claim.Theorem_17 M strassen paramD₅ paramG₅)
    (h15 : Claim.Corollary_15_first M) : Claim.Theorem_19_explicit M (1 / 648) 2 := by
  obtain ⟨C, hC, h17⟩ := h17
  obtain ⟨C₁₅, _, Td, hC₁₅, -, hTd, h15⟩ := h15
  obtain ⟨T, hT, h17⟩ := h17 Td hTd
  obtain ⟨C₀, -, htotal⟩ := Theorem19.total_theorem_5
  refine ⟨C₀ * (C₁₅ + C + C), T, hT, fun n κ u hn hκ hu => ?_⟩
  -- Step 1: the parameters.
  have P := Theorem19.choice_theorem_5 hn
  have hD16 := P.sixteen_le
  have h17 := h17 n κ u hD16 P.le_n P.one_le_ceil P.ceil_le_sqrt hκ hu
  -- Step 2: one call.
  have hcall := call_cost_corollary_15 (by omega) hC
    (h15 n (paramD₅ n) (queryCap n (paramD₅ n)) ⟨_, rfl⟩ (by omega) P.pow_eighteen_le
      (Nat.floor_le (by positivity))).2
  -- Step 3: the sum of the proof of Theorem 19.
  have hsum := htotal hn (a := C₁₅ + C) (b := C) (by positivity) hC hκ
  exact (time_le_of_calls h17 hcall hsum (by positivity)).trans_eq (by ring)

/-- The deduction "By Corollary 26" in the proof of Theorem 19: from Theorem 17 (with
Strassen's algorithm) and Corollary 16, with `D = ⌊n^{1/18}⌋` and `g = ⌈D^{0.0315}⌉`. -/
theorem Theorem19.explicit_of_theorem_17_corollary_16 (M : DetTimeModel)
    (h17 : Claim.Theorem_17 M strassen paramD₂₆ paramG₂₆)
    (h16 : Claim.Corollary_16 M) : Claim.Theorem_19_explicit M 0.00175 1 := by
  obtain ⟨C, hC, h17⟩ := h17
  obtain ⟨C₁₆, _, Td, hC₁₆, -, hTd, h16⟩ := h16
  obtain ⟨T, hT, h17⟩ := h17 Td hTd
  obtain ⟨C₀, -, htotal⟩ := Theorem19.total_corollary_26
  refine ⟨C₀ * (2 * C₁₆ + C + C), T, hT, fun n κ u hn hκ hu => ?_⟩
  -- Step 1: the parameters.
  have P := Theorem19.choice_corollary_26 hn
  have hD16 := P.sixteen_le
  have h17 := h17 n κ u hD16 P.le_n P.one_le_ceil P.ceil_le_sqrt hκ hu
  -- Step 2: one call.
  have hcall := call_cost_corollary_16 (by omega) hC hC₁₆
    (h16 n _ (queryCap n (paramD₂₆ n)) (by omega) P.pow_eighteen_le).2
  -- Step 3: the sum of the proof of Theorem 19.
  have hsum := htotal hn (a := 2 * C₁₆ + C) (b := C) (by positivity) hC hκ
  rw [pow_one]
  exact (time_le_of_calls h17 hcall hsum (by positivity)).trans_eq (by ring)

/-! ## The bounds as printed -/

/-- The explicit form along `u = n^κ`: for every `κ` and all large `n` the time is at most
`K max(κ, 1) n^{3-δ} (log n)^e`. -/
theorem Claim.Theorem_19_explicit.eventually_le {M : DetTimeModel} {δ : ℝ} {e : ℕ}
    (h : Claim.Theorem_19_explicit M δ e) :
    ∃ (K : ℝ) (T : ℕ → ℝ → ℝ), M.exactTriangle T ∧ ∀ κ : ℝ, ∀ᶠ n : ℕ in Filter.atTop,
      T n ((n : ℝ) ^ κ) ≤ K * max κ 1 * ((n : ℝ) ^ (3 - δ) * Real.log n ^ e) := by
  obtain ⟨K, T, hT, hb⟩ := h
  refine ⟨K, T, hT, fun κ => ?_⟩
  filter_upwards [Filter.eventually_ge_atTop (16 ^ 18)] with n hn
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.2 (le_trans (by norm_num) hn)
  exact (hb n (max κ 1) _ hn (le_max_right _ _)
    (Real.rpow_le_rpow_of_exponent_le hn1 (le_max_left _ _))).trans_eq (mul_assoc _ _ _).symm

/-- The first bound of Theorem 19 in the printed form, for every constant `κ ≥ 1`, from
the explicit form. -/
theorem Theorem19.first_of_explicit (M : DetTimeModel)
    (h : Claim.Theorem_19_explicit M (1 / 648) 2) : Claim.Theorem_19_first M := by
  obtain ⟨K, T, hT, hb⟩ := h.eventually_le
  exact fun κ _ => ⟨_, T, hT, hb κ⟩

/-- The second bound of Theorem 19 in the printed form, with
"O(n^{3-ε'} log n) ≤ O(n^{3-ε_T})", from the explicit form. -/
theorem Theorem19.second_of_explicit (M : DetTimeModel)
    (h : Claim.Theorem_19_explicit M 0.00175 1) : Claim.Theorem_19_second M := by
  obtain ⟨K, T, hT, hb⟩ := h.eventually_le
  exact fun κ _ => ⟨_, T, hT, by simpa only [pow_one] using hb κ,
    UpperPowPolylog.upperBigOPow ⟨_, _, hb κ⟩ (by norm_num)⟩

/-- The first deterministic line of Theorem 2, "Exact Triangle on n-vertex graphs in
O(n^{2.9983}) time", for the tripartite form of the problem, from the explicit form of Theorem 19
(`3 - ε_T = 2.9983`). -/
theorem exactTriangleIn_of_explicit (M : DetTimeModel)
    (h : Claim.Theorem_19_explicit M 0.00175 1) : Claim.ExactTriangleIn M 2.9983 := by
  obtain ⟨K, T, hT, hb⟩ := h.eventually_le
  exact fun κ _ => ⟨T, hT, UpperPowPolylog.upperBigOPow ⟨_, _, hb κ⟩ (by norm_num)⟩

/-! ## A bound for all sizes and all bounds on the weights -/

/-- The number `s` of vertices per part and the bound `u` on the weights. -/
structure SizeBound where
  /-- The number of vertices per part. -/
  s : ℕ
  /-- The bound on the absolute values of the weights. -/
  u : ℝ

/-- The time `uniformTime` without its constant: `s^{3-δ} (log s + 1)^e (1 + log u)²`. -/
private noncomputable abbrev uniformShape (δ : ℝ) (e : ℕ) (p : SizeBound) : ℝ :=
  (p.s : ℝ) ^ (3 - δ) * (Real.log p.s + 1) ^ e * (1 + logU p.u) ^ 2

/-- Each of the three factors of `uniformShape` is at least 1. -/
private theorem one_le_uniformShape {δ : ℝ} (e : ℕ) (hδ1 : δ ≤ 1) {p : SizeBound} (hs : 1 ≤ p.s) :
    1 ≤ uniformShape δ e p :=
  one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
    (Real.one_le_rpow (Nat.one_le_cast.2 hs) (by linarith)) (one_le_log_add_one_pow p.s e))
    (one_le_pow₀ (one_le_one_add_logU p.u))

/-- "Smaller instances are solved by brute force": below a fixed size `n₀`, the time
`s³ (1 + log u)` is `O(s^{3-δ} (log s + 1)^e (1 + log u)²)`, because `s^δ ≤ n₀^δ`. -/
private theorem dominated_bruteForce {δ : ℝ} (e n₀ : ℕ) (hδ0 : 0 ≤ δ) :
    Dominated (fun p : SizeBound => (1 ≤ p.s ∧ 1 ≤ p.u) ∧ p.s < n₀)
      (fun p => (p.s : ℝ) ^ 3 * (1 + logU p.u)) (uniformShape δ e) := by
  refine .of_le_const_mul (C := (n₀ : ℝ) ^ δ) (by positivity) fun p hp => ?_
  have hlog := one_le_log_add_one_pow p.s e
  have hwords := one_le_one_add_logU p.u
  have hs0 : (0 : ℝ) < p.s := Nat.cast_pos.2 hp.1.1
  have hsplit : (p.s : ℝ) ^ 3 = (p.s : ℝ) ^ δ * (p.s : ℝ) ^ (3 - δ) := by
    rw [← Real.rpow_add hs0, ← Real.rpow_natCast]
    congr 1
    push_cast
    ring
  have hsmall : (p.s : ℝ) ^ δ ≤ (n₀ : ℝ) ^ δ :=
    Real.rpow_le_rpow hs0.le (Nat.cast_le.2 hp.2.le) hδ0
  calc (p.s : ℝ) ^ 3 * (1 + logU p.u)
      = (p.s : ℝ) ^ δ * ((p.s : ℝ) ^ (3 - δ) * 1 * (1 + logU p.u) ^ 1) := by rw [hsplit]; ring
    _ ≤ (n₀ : ℝ) ^ δ * ((p.s : ℝ) ^ (3 - δ) * (Real.log p.s + 1) ^ e * (1 + logU p.u) ^ 2) := by
        gcongr
        norm_num

/-- Weights up to `u` are weights up to `s^κ` for `κ = max 1 (log u / log s)`. -/
private theorem le_rpow_max_log_div {s : ℕ} {u : ℝ} (hs : 3 ≤ s) (hu : 1 ≤ u) :
    u ≤ (s : ℝ) ^ max 1 (Real.log u / Real.log s) := by
  have hs0 : (0 : ℝ) < s := Nat.cast_pos.2 (by omega)
  have hlogs : 1 ≤ Real.log s := Real.one_le_log_natCast_of_three_le hs
  calc u = (s : ℝ) ^ (Real.log u / Real.log s) := by
        rw [Real.rpow_def_of_pos hs0, mul_div_cancel₀ _ (by linarith),
          Real.exp_log (zero_lt_one.trans_le hu)]
    _ ≤ (s : ℝ) ^ max 1 (Real.log u / Real.log s) :=
        Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.2 (by omega)) (le_max_right _ _)

/-- The exponent `max 1 (log u / log s)` is at most `1 + log u`. -/
private theorem max_log_div_le {s : ℕ} {u : ℝ} (hs : 3 ≤ s) (hu : 1 ≤ u) :
    max 1 (Real.log u / Real.log s) ≤ 1 + logU u := by
  refine max_le (one_le_one_add_logU u) ?_
  linarith [div_le_self (Real.log_nonneg hu) (Real.one_le_log_natCast_of_three_le hs),
    log_le_logU (zero_lt_one.trans_le hu)]

/-- From the size `16^18` on: the explicit bound of Theorem 19 with `κ = max 1 (log u / log s)`. -/
private theorem dominated_explicit {T : ℕ → ℝ → ℝ} {K δ : ℝ} {e : ℕ}
    (hb : ∀ (n : ℕ) (κ u : ℝ), 16 ^ 18 ≤ n → 1 ≤ κ → u ≤ (n : ℝ) ^ κ →
      T n u ≤ K * (κ * ((n : ℝ) ^ (3 - δ) * Real.log n ^ e))) :
    Dominated (fun p : SizeBound => (1 ≤ p.s ∧ 1 ≤ p.u) ∧ ¬ p.s < 16 ^ 18) (fun p => T p.s p.u)
      (uniformShape δ e) := by
  have h3 : ∀ p : SizeBound, ¬ p.s < 16 ^ 18 → 3 ≤ p.s := fun p hp =>
    (by norm_num : 3 ≤ 16 ^ 18).trans (not_lt.1 hp)
  refine (Dominated.of_exists_const (g := fun p => max 1 (Real.log p.u / Real.log p.s) *
    ((p.s : ℝ) ^ (3 - δ) * Real.log p.s ^ e)) ⟨K, fun p hp => ?_⟩ fun p _ => ?_).trans
    (.of_le fun p hp => ?_)
  · exact hb p.s _ p.u (not_lt.1 hp.2) (le_max_left _ _) (le_rpow_max_log_div (h3 p hp.2) hp.1.2)
  · positivity
  · have hκ := max_log_div_le (h3 p hp.2) hp.1.2
    have hlog := Real.log_natCast_nonneg p.s
    have hwords := le_self_pow₀ (one_le_one_add_logU p.u) two_ne_zero
    calc max 1 (Real.log p.u / Real.log p.s) * ((p.s : ℝ) ^ (3 - δ) * Real.log p.s ^ e)
        ≤ (1 + logU p.u) ^ 2 * ((p.s : ℝ) ^ (3 - δ) * (Real.log p.s + 1) ^ e) := by
          gcongr
          · exact hκ.trans hwords
          · linarith
      _ = uniformShape δ e p := by ring

/-- From the explicit form of Theorem 19, brute force for small instances
("smaller instances are solved by brute force") and two closure properties: Exact Triangle in time
`K s^{3-δ} (log s + 1)^e (1 + log u)²` for all `s` and `u`.

NOTE.  This step is not in the paper; see `Claim.ExactTriangleUniform` for why our rendering of
"Plug Theorem 19 into Theorem 21" needs it. -/
theorem exactTriangleUniform_of_explicit (M : DetTimeModel) {δ : ℝ} (e : ℕ) (hδ0 : 0 ≤ δ)
    (hδ1 : δ ≤ 1) (hex : Claim.Theorem_19_explicit M δ e) (hbf : Claim.BruteForce M)
    (hch : Closure.ChooseBySize M) (hmono : Closure.MonoExactTriangle M) :
    Claim.ExactTriangleUniform M δ e := by
  obtain ⟨K, T, hT, hb⟩ := hex
  obtain ⟨C, hbf⟩ := hbf
  obtain ⟨C₀, hch⟩ := hch (16 ^ 18)
  have hshape : ∀ p : SizeBound, 1 ≤ p.s ∧ 1 ≤ p.u → 1 ≤ uniformShape δ e p := fun p hp =>
    one_le_uniformShape e hδ1 hp.1
  have hsmall := (dominated_bruteForce e (16 ^ 18) hδ0).const_mul_of_nonneg C fun p _ =>
    mul_nonneg (by positivity) (zero_le_one.trans (one_le_one_add_logU p.u))
  obtain ⟨K', hK'0, hK'⟩ := (Dominated.ite hsmall (dominated_explicit hb) fun p hp =>
    zero_le_one.trans (hshape p hp)).add (.const C₀ hshape)
  refine ⟨1 + K', le_add_of_nonneg_right hK'0,
    hmono _ _ (fun s u hs hu => ?_) (hch _ T hbf hT)⟩
  exact (hK' ⟨s, u⟩ ⟨hs, hu⟩).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one)
    (zero_le_one.trans (hshape ⟨s, u⟩ ⟨hs, hu⟩)))

end ThreeSumApsp

end
end

/-! ### merged from `Submission.ThreeSumApsp.AllEdges.Uniform` -/

section

/-!
# All-edges Exact Triangle in time `n^{3−0.00175}`, for all sizes

Theorem 19 with Corollary 16 for the all-edges host, and brute force below a threshold:
`claim_aeUniform : Claim.ExactTriangleUniform aeModel 0.00175 1`.
-/

@[expose] public section

namespace Light.Sec3

open ThreeSumApsp ThreeSumApsp.Spec

variable {lim : Limits} {d : ℕ}

/-- chooseAE(n, U, ab, bc, ac, out, fr): calls p₁ if n < n₀, and p₂ if not. -/
def aeBySizeBody (n₀ p₁ p₂ : ℕ) : Stmt :=
  .ite (v 0 <' k n₀) (.call p₁ [v 0, v 1, v 2, v 3, v 4, v 5, v 6] 0)
    (.call p₂ [v 0, v 1, v 2, v 3, v 4, v 5, v 6] 0)

theorem aeBySize_spec {P₀ R : Program} {n₀ p₁ p₂ : ℕ} {T₁ T₂ : ℕ → ℕ → ℕ} {r₁ r₂ : ℕ → ℕ → Need}
    (h₁ : Solves aeTask P₀ p₁ T₁ r₁) (h₂ : Solves aeTask P₀ p₂ T₂ r₂) {x : AEInst} {μ : ℕ → ℤ}
    {fr : ℕ} (hpre : x.Pre μ fr) (hok : (bySizeNeed n₀ r₁ r₂ x.n x.U).Ok lim fr d) :
    Ends lim (P₀ ++ R) d (aeBySizeBody n₀ p₁ p₂) ⟨frame (aeTask.args x ++ [(fr : ℤ)]), μ⟩
      (bySizeTime n₀ T₁ T₂ x.n x.U + 2) fun σ' => aeTask.Post x μ fr (σ'.loc 0) σ'.mem := by
  have hword : ((n₀ + (r₁ x.n x.U).word + (r₂ x.n x.U).word : ℕ) : ℤ) ≤ lim.word := hok.word
  have hdep : d + (1 + (r₁ x.n x.U).depth + (r₂ x.n x.U).depth) ≤ lim.depth := hok.depth
  have hok₁ : (r₁ x.n x.U).Ok lim fr (d + 1) := hok.mono (by simp only [bySizeNeed]; omega)
    (by simp only [bySizeNeed]; omega) (by simp only [bySizeNeed]; omega)
  have hok₂ : (r₂ x.n x.U).Ok lim fr (d + 1) := hok.mono (by simp only [bySizeNeed]; omega)
    (by simp only [bySizeNeed]; omega) (by simp only [bySizeNeed]; omega)
  have hm₁ : Meets lim (P₀ ++ R) p₁ (d + 1) [x.n, x.U, x.ab, x.bc, x.ac, x.out, fr] μ (T₁ x.n x.U)
      (aeTask.Post x μ fr) := h₁.meets R x fr hpre hok₁
  have hm₂ : Meets lim (P₀ ++ R) p₂ (d + 1) [x.n, x.U, x.ab, x.bc, x.ac, x.out, fr] μ
      (T₂ x.n x.U) (aeTask.Post x μ fr) := h₂.meets R x fr hpre hok₂
  change Ends lim (P₀ ++ R) d (aeBySizeBody n₀ p₁ p₂)
    ⟨frame [x.n, x.U, x.ab, x.bc, x.ac, x.out, fr], μ⟩ _ _
  unfold bySizeTime
  refine Ends.iteLast (fun hc => ?_) (fun hc => ?_)
  · rw [if_pos (show x.n < n₀ by simp at hc; omega)]
    exact Ends.callTo hm₁ fun _ _ h => h
  · rw [if_neg (show ¬ x.n < n₀ by simp at hc; omega)]
    exact Ends.callTo hm₂ fun _ _ h => h

/-- **Two algorithms for all-edges Exact Triangle, chosen by the size of the instance.** -/
theorem closure_aeChooseBySize : Closure.ChooseBySize aeModel := by
  refine fun n₀ => ⟨14, fun T₁ T₂ hT₁ hT₂ => ?_⟩
  obtain ⟨Q₁, p₁, Tn₁, r₁, hr₁, hs₁, ht₁⟩ := hT₁
  obtain ⟨Q₂, p₂, Tn₂, r₂, hr₂, hs₂, ht₂⟩ := hT₂
  have g₁ : Solves aeTask (Program.behind Q₁ Q₂) p₁ Tn₁ r₁ := hs₁.append _
  have g₂ : Solves aeTask (Program.behind Q₁ Q₂) (p₂ + Q₁.length) Tn₂ r₂ :=
    ChooseHost.solves_behind hs₂ Q₁
  refine ⟨Program.behind Q₁ Q₂ ++ [aeBySizeBody n₀ p₁ (p₂ + Q₁.length)],
    (Program.behind Q₁ Q₂).length, fun n U => bySizeTime n₀ Tn₁ Tn₂ n U + 2,
    bySizeNeed n₀ r₁ r₂, ChooseHost.polyNeed_bySize n₀ hr₁ hr₂, ?_, fun n U u hn hU hu => ?_⟩
  · refine ⟨aeBySizeBody n₀ p₁ (p₂ + Q₁.length), by simp, fun R lim d x μ fr hpre hok => ?_⟩
    rw [List.append_assoc]
    exact aeBySize_spec g₁ g₂ hpre hok
  · simp only [bySizeTime]
    push_cast
    split_ifs
    · linarith [ht₁ n U u hn hU hu]
    · linarith [ht₂ n U u hn hU hu]

/-- A larger time. -/
theorem closure_aeMono : Closure.MonoExactTriangle aeModel :=
  fun _ _ hle hT => SolvedIn.mono hT hle

/-- Theorem 19 by Corollary 26, for the all-edges host. -/
theorem claim_ae_theorem_19 : Claim.Theorem_19_explicit aeModel 0.00175 1 :=
  Theorem19.explicit_of_theorem_17_corollary_16 _ claim_ae_theorem_17₂₆ claim_corollary_16

/-- **All-edges Exact Triangle in time `K s^{3−0.00175} (log s + 1) (1 + log u)²`.** -/
theorem claim_aeUniform : Claim.ExactTriangleUniform aeModel 0.00175 1 :=
  exactTriangleUniform_of_explicit _ 1 (by norm_num) (by norm_num) claim_ae_theorem_19
    claim_aeBruteForce closure_aeChooseBySize closure_aeMono

end Light.Sec3

end
end

/-! ### merged from `Submission.ThreeSumApsp.Machine.PolylogIsLittleO` -/

section

/-!
# A bound with polylogarithmic factors is a bound n^{a+o(1)}

Used for Theorem 22, which prints its bounds for 3SUM as `n^{a+o(1)}`.  The exponent o(1) is
`logExponent e`, for which `n^a (log n)^e ≤ n^{a + logExponent e n}` (`rpow_mul_log_pow_le`).
-/

public section

namespace ThreeSumApsp.WordRam

open Filter

/-- A bound `O(n^a (log n)^{O(1)})` is a bound `n^{a+o(1)}`. -/
theorem SolvedInPolylogTime.solvedInLittleOTime {Q : EndStatement.Problem} {a : ℝ}
    (h : SolvedInPolylogTime Q a) : SolvedInLittleOTime Q a := by
  intro κ
  obtain ⟨e, P, b, C, hs⟩ := h κ
  refine ⟨P, b, 2 * max C 0, logExponent e, tendsto_logExponent e, ?_⟩
  refine solvesWithin_iff.2 ((solvesWithin_iff.1 hs).mono le_rfl (fun x hx => hx) fun x _ => ?_)
  have hlittle : (0 : ℝ) ≤ (x.n : ℝ) ^ (a + logExponent e x.n) :=
    Real.rpow_nonneg (Nat.cast_nonneg _) _
  -- at size 0 the first bound is at most 2 and the second at least 1
  have hle : (x.n : ℝ) ^ a * Real.log x.n ^ e + 1 ≤
      2 * ((x.n : ℝ) ^ (a + logExponent e x.n) + 1) := by
    rcases Nat.eq_zero_or_pos x.n with hn | hn
    · have hpow : ((x.n : ℕ) : ℝ) ^ a ≤ 1 := by
        rw [hn, Nat.cast_zero]
        exact Real.zero_rpow_le_one a
      have hlog : Real.log x.n ^ e ≤ 1 := by
        rw [hn, Nat.cast_zero, Real.log_zero]
        exact pow_le_one₀ le_rfl zero_le_one
      have hlog0 : 0 ≤ Real.log x.n ^ e := pow_nonneg (Real.log_natCast_nonneg _) _
      have := mul_le_mul hpow hlog hlog0 zero_le_one
      linarith
    · linarith [rpow_mul_log_pow_le a e hn]
  have hnonneg : (0 : ℝ) ≤ (x.n : ℝ) ^ a * Real.log x.n ^ e + 1 := by
    have := mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg x.n) a)
      (pow_nonneg (Real.log_natCast_nonneg x.n) e)
    linarith
  calc C * ((x.n : ℝ) ^ a * Real.log x.n ^ e + 1)
      ≤ max C 0 * ((x.n : ℝ) ^ a * Real.log x.n ^ e + 1) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) hnonneg
    _ ≤ max C 0 * (2 * ((x.n : ℝ) ^ (a + logExponent e x.n) + 1)) :=
        mul_le_mul_of_nonneg_left hle (le_max_right _ _)
    _ = 2 * max C 0 * ((x.n : ℝ) ^ (a + logExponent e x.n) + 1) := by ring

end ThreeSumApsp.WordRam

end
end

/-! ### merged from `Submission.ThreeSumApsp.Programs.Sec3.Theorem21b.MinPlus.TimeBound` -/

section

/-!
# The (min,+)-product from Negative Triangle: the claim

[VW18, Theorem 4.2] in the form needed for Theorem 21(b).  The three hosts
(finding from deciding, all pairs from finding, the product from all pairs) are composed, and their
time functions are bounded with the two properties of a good running time: T(s)/s is nondecreasing,
and T(s) ≥ s² (1 + log u).

Each host has one bound, up to a constant factor: finding costs O(T(n)) (findTime_dominated: the
side lengths of the search add up to at most 2n, and T(h) ≤ (h/n) T(n)); all pairs cost
O(n² T(⌈n^{1/3}⌉)) (pairsTime_dominated: there are O(n²) rounds, rounds_le); the product costs
O(log u) calls (mpTime_dominated, mpRounds_le).  claim_VW18_Theorem_4_2 puts the three together.
-/

@[expose] public section

/-! ## Good running times -/

namespace ThreeSumApsp.GoodTime

variable {T : ℕ → ℝ → ℝ}

/-- A good running time is at least s². -/
theorem sq_le (hT : GoodTime T) {s : ℕ} (hs : 1 ≤ s) (u : ℝ) : (s : ℝ) ^ 2 ≤ T s u :=
  (le_mul_of_one_le_right (by positivity) (by linarith [logU_pos u])).trans (hT.1 s u hs)

/-- A good running time is at least 1. -/
theorem one_le (hT : GoodTime T) {s : ℕ} (hs : 1 ≤ s) (u : ℝ) : 1 ≤ T s u :=
  (one_le_pow₀ (Nat.one_le_cast.2 hs)).trans (hT.sq_le hs u)

/-- T(h) ≤ h T(s)/s for h ≤ s. -/
theorem le_mul_div (hT : GoodTime T) {h s : ℕ} (hh : 1 ≤ h) (hs : h ≤ s) (u : ℝ) :
    T h u ≤ (h : ℝ) * (T s u / s) := by
  have hdiv := hT.2 u h s hh hs
  rwa [div_le_iff₀ (by exact_mod_cast hh), mul_comm] at hdiv

/-- C T is a good running time for C ≥ 1. -/
theorem const_mul (hT : GoodTime T) {C : ℝ} (hC : 1 ≤ C) : GoodTime fun s u => C * T s u := by
  refine ⟨fun s u hs => (hT.1 s u hs).trans (le_mul_of_one_le_left ?_ hC), fun u s₁ s₂ h₁ h₂ => ?_⟩
  · linarith [hT.one_le hs u]
  · simpa only [mul_div_assoc] using mul_le_mul_of_nonneg_left (hT.2 u s₁ s₂ h₁ h₂) (by linarith)

end ThreeSumApsp.GoodTime

namespace Light.Sec3

open ThreeSumApsp ThreeSumApsp.Spec

/-- The least s with s³ ≥ n is ⌈n^{1/3}⌉. -/
theorem cbrtLeast_eq_cbrtCeil (n : ℕ) : cbrtLeast n = ThreeSumApsp.cbrtCeil n := by
  have key : ∀ s : ℕ, (n : ℝ) ^ (1 / 3 : ℝ) ≤ s ↔ n ≤ s ^ 3 := by
    intro s
    have h3 : ((s : ℝ) ^ 3) ^ (1 / 3 : ℝ) = s := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num
    constructor
    · intro h
      have : ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 3 ≤ (s : ℝ) ^ 3 := pow_le_pow_left₀ (by positivity) h 3
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at this
      norm_num at this
      exact_mod_cast this
    · intro h
      rw [← h3]
      exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast h) (by norm_num)
  apply le_antisymm
  · exact cbrtLeast_le ((key _).1 (Nat.le_ceil _))
  · exact Nat.ceil_le.2 ((key _).2 (le_cbrtLeast_pow n))

namespace MinPlusFromNeg

/-! ## The parameters of a bound -/

/-- What a bound on the time of a host speaks about: a bound T on the time Tn of the solver, and an
instance of size n with a bound U ≤ u on its numbers. -/
structure Run where
  T : ℕ → ℝ → ℝ
  Tn : ℕ → ℕ → ℕ
  n : ℕ
  U : ℕ
  u : ℝ

/-- The solver keeps to its bound, and the instance is valid. -/
structure Run.Valid (p : Run) : Prop where
  solver : ∀ (n U : ℕ) (u : ℝ), 1 ≤ n → 1 ≤ U → (U : ℝ) ≤ u → (p.Tn n U : ℝ) ≤ p.T n u
  n_pos : 1 ≤ p.n
  U_pos : 1 ≤ p.U
  U_le : (p.U : ℝ) ≤ p.u

/-- The run is valid, and the bound on the time of the solver is a good running time. -/
structure Run.Good (p : Run) : Prop extends p.Valid where
  good : GoodTime p.T

/-- The run is valid, and the bound on the time of the solver is at least n². -/
structure Run.Quadratic (p : Run) : Prop extends p.Valid where
  sq_le : ∀ u, (p.n : ℝ) ^ 2 ≤ p.T p.n u

/-- The solver on the instance of the run keeps to its bound. -/
theorem Run.Valid.solver_le {p : Run} (hp : p.Valid) : (p.Tn p.n p.U : ℝ) ≤ p.T p.n p.u :=
  hp.solver _ _ _ hp.n_pos hp.U_pos hp.U_le

/-! ## Finding from deciding -/

/-- The round of the search that goes to the side length n costs O(T(n)):
8 (Tn + 150 n² + 130) ≤ 8 (T + 150 T + 130 T). -/
theorem roundBound_dominated :
    Dominated Run.Good (fun p => (roundBound p.Tn p.n p.U : ℝ)) fun p => p.T p.n p.u :=
  ((((Dominated.of_le fun p hp => hp.solver_le).add
    ((Dominated.of_le fun p hp => hp.good.sq_le hp.n_pos _).const_mul (c := 150) (by norm_num))).add
    (.const 130 fun p hp => hp.good.one_le hp.n_pos _)).const_mul (c := 8) (by norm_num)).congr
    (fun p _ => by simp [roundBound]) fun _ _ => rfl

/-- The rounds of the search cost O(T(n)): T(h) ≤ h (T(n)/n), and the side lengths add up to at most
2n. -/
theorem search_dominated :
    Dominated Run.Good (fun p => (((halvingChain p.n).map fun h => roundBound p.Tn h p.U).sum : ℕ))
      fun p => p.T p.n p.u := by
  obtain ⟨C, hC, hround⟩ := roundBound_dominated
  refine ⟨C * 2, by positivity, fun p hp => ?_⟩
  have hn : (0 : ℝ) < p.n := by exact_mod_cast hp.n_pos
  have hτ : 0 ≤ p.T p.n p.u := by linarith [hp.good.one_le hp.n_pos p.u]
  calc ((((halvingChain p.n).map fun h => roundBound p.Tn h p.U).sum : ℕ) : ℝ)
      = ((halvingChain p.n).map fun h => (roundBound p.Tn h p.U : ℝ)).sum := by
        rw [Nat.cast_list_sum, List.map_map]
        rfl
    _ ≤ ((halvingChain p.n).map fun h : ℕ => (h : ℝ) * (C * (p.T p.n p.u / p.n))).sum := by
        refine List.sum_le_sum fun h hh => ?_
        obtain ⟨hpos, hlt⟩ := bounds_of_mem_halvingChain hh
        calc (roundBound p.Tn h p.U : ℝ) ≤ C * p.T h p.u :=
              hround { p with n := h } { hp with n_pos := hpos }
          _ ≤ C * ((h : ℝ) * (p.T p.n p.u / p.n)) :=
              mul_le_mul_of_nonneg_left (hp.good.le_mul_div hpos hlt.le p.u) hC
          _ = (h : ℝ) * (C * (p.T p.n p.u / p.n)) := by ring
    _ = ((halvingChain p.n).sum : ℕ) * (C * (p.T p.n p.u / p.n)) := by
        rw [List.sum_map_mul_right, Nat.cast_list_sum]
    _ ≤ (2 * p.n : ℕ) * (C * (p.T p.n p.u / p.n)) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast sum_halvingChain_le p.n) (by positivity)
    _ = C * 2 * p.T p.n p.u := by
        push_cast
        field_simp

/-- **Finding from deciding**: the time grows by a constant factor only. -/
theorem findTime_dominated :
    Dominated Run.Good (fun p => (findTime p.Tn p.n p.U : ℝ)) fun p => p.T p.n p.u := by
  refine (((Dominated.const 40 fun p hp => hp.good.one_le hp.n_pos _).add
    (.of_le fun p hp => hp.solver_le)).add search_dominated).congr (fun p _ => ?_) fun _ _ => rfl
  simp only [findTime]
  push_cast
  rfl

/-! ## All pairs from finding -/

/-- The number of rounds of "all pairs" is at most 9n². -/
theorem rounds_le {n : ℕ} (hn : 1 ≤ n) : blockCount n (cbrtLeast n) ^ 3 + n ^ 2 ≤ 9 * n ^ 2 := by
  have hcube : n ≤ cbrtLeast n ^ 3 := le_cbrtLeast_pow n
  have hblocks : blockCount n (cbrtLeast n) * cbrtLeast n ≤ 2 * n := by
    have := blockCount_mul_lt (n := n) (one_le_cbrtLeast hn)
    have := cbrtLeast_le_self n
    omega
  generalize cbrtLeast n = s at *
  generalize blockCount n s = p at *
  -- p³ n ≤ p³ s³ = (p s)³ ≤ (2n)³
  have hmul : p ^ 3 * n ≤ 8 * n ^ 2 * n :=
    calc p ^ 3 * n ≤ p ^ 3 * s ^ 3 := Nat.mul_le_mul_left _ hcube
      _ = (p * s) ^ 3 := by ring
      _ ≤ (2 * n) ^ 3 := Nat.pow_le_pow_left hblocks 3
      _ = 8 * n ^ 2 * n := by ring
  have := Nat.le_of_mul_le_mul_right hmul hn
  omega

/-- **All pairs from finding**: O(n²) questions at the size ⌈n^{1/3}⌉. -/
theorem pairsTime_dominated :
    Dominated Run.Good (fun p => (pairsTime p.Tn p.n p.U : ℝ))
      fun p => (p.n : ℝ) ^ 2 * p.T (cbrtCeil p.n) (3 * p.u) := by
  have hs : ∀ p : Run, p.Good → 1 ≤ cbrtLeast p.n := fun p hp => one_le_cbrtLeast hp.n_pos
  -- powers of n and of T(s), where s = ⌈n^{1/3}⌉
  let s : Scale Run (Fin 2) := .ofBases Run.Good
    ![fun p => p.n, fun p => p.T (cbrtLeast p.n) (3 * p.u)] fun i p hp => by
      fin_cases i
      exacts [Nat.one_le_cast.2 hp.n_pos, hp.good.one_le (hs p hp) _]
  have hn : s.SoftO (fun p => p.n) _ := .of_le_base 0 fun _ _ => le_rfl
  -- One round costs O(T(s)).
  have hsq : s.SoftO (fun p => cbrtLeast p.n ^ 2) _ :=
    .of_le_base 1 fun p hp => by exact_mod_cast hp.good.sq_le (hs p hp) (3 * p.u)
  have hsolver : s.SoftO (fun p => p.Tn (cbrtLeast p.n) (2 * p.U + 1)) _ :=
    .of_le_base 1 fun p hp => hp.solver _ _ _ (hs p hp) (by omega) (by
      have hU : (1 : ℝ) ≤ p.U := by exact_mod_cast hp.U_pos
      push_cast
      linarith [hp.U_le])
  -- There are O(n²) rounds.
  have hrounds : s.SoftO (fun p => blockCount p.n (cbrtLeast p.n) ^ 3 + p.n ^ 2) ![2, 0] :=
    (by growth [hn] : s.SoftO (fun p => 9 * p.n ^ 2) ![2, 0]).of_le fun p hp => rounds_le hp.n_pos
  have htime : s.SoftO (fun p => pairsTime p.Tn p.n p.U) ![2, 1] := by
    unfold pairsTime
    growth [hrounds, hn, hsq, hsolver]
  refine (htime.dominated fun _ _ => rfl).congr (fun _ _ => rfl) fun p _ => ?_
  rw [← cbrtLeast_eq_cbrtCeil]
  simp [Scale.mon, s, Scale.ofBases, Fin.prod_univ_two]

/-! ## The product from all pairs -/

/-- The number of rounds of the search is O(log u). -/
theorem mpRounds_le {U : ℕ} (hU : 1 ≤ U) {u : ℝ} (hu : (U : ℝ) ≤ u) :
    (mpRounds U : ℝ) ≤ 8 * logU u := by
  have hU' : (1 : ℝ) ≤ U := by exact_mod_cast hU
  have hhalf := Real.one_half_lt_log_two
  have hpow : 2 ^ Nat.log 2 (4 * U) ≤ 4 * U := Nat.pow_log_le_self 2 (by omega)
  -- ⌊log₂ 4U⌋ log 2 ≤ log 4U = 2 log 2 + log U
  have hlog : (Nat.log 2 (4 * U) : ℝ) * Real.log 2 ≤ Real.log (4 * U) := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) (by exact_mod_cast hpow)
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_four] at hlog
  have hUu : Real.log U ≤ logU u := (Real.log_le_log (by positivity) hu).trans
    (log_le_logU (by linarith))
  have h2u := log_two_le_logU u
  have hleft : (Nat.log 2 (4 * U) : ℝ) * (1 / 2) ≤ (Nat.log 2 (4 * U) : ℝ) * Real.log 2 :=
    mul_le_mul_of_nonneg_left hhalf.le (Nat.cast_nonneg _)
  simp only [mpRounds]
  push_cast
  -- ⌊log₂ 4U⌋ / 2 ≤ 3 logU u, and 1 ≤ 2 logU u
  linarith

/-- **The product from all pairs**: O(log u) calls, if a call takes at least n² steps. -/
theorem mpTime_dominated :
    Dominated Run.Quadratic (fun p => (mpTime p.Tn p.n p.U : ℝ))
      fun p => p.T p.n (6 * p.u) * logU p.u := by
  -- powers of T(n) and of 2 log u, which is at least 1
  let s : Scale Run (Fin 2) := .ofBases Run.Quadratic
    ![fun p => p.T p.n (6 * p.u), fun p => 2 * logU p.u] fun i p hp => by
      fin_cases i
      · exact (one_le_pow₀ (Nat.one_le_cast.2 hp.n_pos)).trans (hp.sq_le _)
      · change 1 ≤ 2 * logU p.u
        linarith [log_two_le_logU p.u, Real.one_half_lt_log_two]
  -- A round, and the steps before the rounds, cost O(T(n)).
  have hsq : s.SoftO (fun p => p.n * p.n) _ :=
    .of_le_base 0 fun p hp => by exact_mod_cast (sq (p.n : ℝ)).ge.trans (hp.sq_le (6 * p.u))
  have hsolver : s.SoftO (fun p => p.Tn p.n (6 * p.U)) _ :=
    .of_le_base 0 fun p hp => hp.solver p.n (6 * p.U) (6 * p.u) hp.n_pos
      (by have := hp.U_pos; omega) (by push_cast; linarith [hp.U_le])
  have hrounds : s.SoftO (fun p => mpRounds p.U) _ :=
    .of_dominated_base 1 <| .of_le_const_mul (C := 4) (by norm_num) fun p hp => by
      change _ ≤ 4 * (2 * logU p.u)
      linarith [mpRounds_le hp.U_pos hp.U_le]
  have htime : s.SoftO (fun p => mpTime p.Tn p.n p.U) ![1, 1] := by
    unfold mpTime
    growth [hsq, hsolver, hrounds]
  refine (htime.dominated fun _ _ => rfl).trans (.of_le_const_mul (C := 2) (by norm_num)
    fun p _ => le_of_eq ?_)
  simp [Scale.mon, s, Scale.ofBases, Fin.prod_univ_two]
  ring

end MinPlusFromNeg

open MinPlusFromNeg in
/-- **[VW18, Theorem 4.2]: the (min,+)-product from Negative Triangle.** -/
theorem claim_VW18_Theorem_4_2 : Claim.VW18_Theorem_4_2 lightModel := by
  obtain ⟨C₁, hC₁, hfind⟩ := findTime_dominated
  obtain ⟨C₂, hC₂, hpairs⟩ := pairsTime_dominated
  obtain ⟨C₃, hC₃, hmp⟩ := mpTime_dominated
  refine ⟨18, C₃ * ((C₂ + 1) * (C₁ + 1)), by norm_num, by positivity, fun T hT hneg => ?_⟩
  -- Finding, in time (C₁ + 1) T(n), which is a good running time again.
  have hgood := hT.const_mul (le_add_of_nonneg_left hC₁ : 1 ≤ C₁ + 1)
  have hone : ∀ (n : ℕ) (u : ℝ), 1 ≤ n → 1 ≤ (C₁ + 1) * T (cbrtCeil n) u := fun n u hn =>
    hgood.one_le (one_le_cbrtCeil hn) u
  have hfindSolved : SolvedIn findTask fun n u => (C₁ + 1) * T n u :=
    isHost_find.solvedIn hneg fun Tn hTn n U u hn hU hu =>
      (hfind ⟨T, Tn, n, U, u⟩ ⟨⟨hTn, hn, hU, hu⟩, hT⟩).trans
        (mul_le_mul_of_nonneg_right (by linarith) (by linarith [hT.one_le hn u]))
  -- All pairs.
  have hpairsSolved : SolvedIn pairsTask fun n u =>
      (C₂ + 1) * ((n : ℝ) ^ 2 * ((C₁ + 1) * T (cbrtCeil n) (3 * u))) :=
    isHost_pairs.solvedIn hfindSolved fun Tn hTn n U u hn hU hu =>
      (hpairs ⟨_, Tn, n, U, u⟩ ⟨⟨hTn, hn, hU, hu⟩, hgood⟩).trans (mul_le_mul_of_nonneg_right
        (by linarith) (mul_nonneg (by positivity) (by linarith [hone n (3 * u) hn])))
  -- The product: a call for all pairs takes at least n² steps.
  have hmpSolved : SolvedIn mpTask fun n u =>
      C₃ * ((C₂ + 1) * ((n : ℝ) ^ 2 * ((C₁ + 1) * T (cbrtCeil n) (3 * (6 * u)))) * logU u) := by
    refine isHost_mp.solvedIn hpairsSolved fun Tn hTn n U u hn hU hu =>
      hmp ⟨_, Tn, n, U, u⟩ ⟨⟨hTn, hn, hU, hu⟩, fun u' => ?_⟩
    calc (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 * ((C₁ + 1) * T (cbrtCeil n) (3 * u')) :=
          le_mul_of_one_le_right (by positivity) (hone n _ hn)
      _ ≤ _ := le_mul_of_one_le_left
          (mul_nonneg (by positivity) (by linarith [hone n (3 * u') hn])) (by linarith)
  refine ⟨_, hmpSolved, fun n U _ _ => le_of_eq ?_⟩
  rw [show 3 * (6 * U) = 18 * U by ring]
  ring

end Light.Sec3

end
end

/-! ### merged from `Submission.ThreeSumApsp.Programs.Sec3.Theorem21b.NegativeTriangle.TimeBound` -/

section

/-!
# The claim [VW13, Theorem 3.3] in the light language

The arithmetic that turns the time function of the host (`ntTime`, `isHost_nt`) into the bound
C · T(s, 6U) · log U of the claim. The host's own work, O(n² log U), is at most the time of the
solver, because a good time is at least n².
-/

public section

namespace Light.Sec3

open ThreeSumApsp

/-- The number of levels is O(log U). -/
theorem ntLevels_le {U : ℕ} (hU : 1 ≤ U) {u : ℝ} (hu : (U : ℝ) ≤ u) :
    (ntLevels U : ℝ) ≤ 10 * logU u := by
  have hshift : Nat.log 2 (6 * U) ≤ Nat.log 2 U + 3 := by
    calc Nat.log 2 (6 * U) ≤ Nat.log 2 (U * 2 * 2 * 2) := Nat.log_mono_right (by omega)
      _ = Nat.log 2 U + 3 := by
        rw [Nat.log_mul_base (by norm_num) (by omega), Nat.log_mul_base (by norm_num) (by omega),
          Nat.log_mul_base (by norm_num) (by omega)]
  have hfloor : (Nat.log 2 U : ℝ) ≤ Real.logb (2 : ℕ) U := Real.natLog_le_logb U 2
  have hU' : (1 : ℝ) ≤ U := by exact_mod_cast hU
  have hmono : Real.log U ≤ logU u :=
    (Real.log_le_log (by linarith) hu).trans (log_le_logU (by linarith))
  have hhalf := Real.one_half_lt_log_two
  have hbase : Real.logb (2 : ℕ) U ≤ 2 * Real.log U := by
    have hlog0 : 0 ≤ Real.log U := Real.log_nonneg hU'
    rw [Real.logb, Nat.cast_ofNat, div_le_iff₀ (by linarith)]
    nlinarith
  have htwo := log_two_le_logU u
  have hlevels : (ntLevels U : ℝ) ≤ (Nat.log 2 U : ℝ) + 4 := by
    unfold ntLevels
    exact_mod_cast (by omega : Nat.log 2 (6 * U) + 1 ≤ Nat.log 2 U + 4)
  -- `log₂ U + 4 ≤ 2 log U + 8 log 2 ≤ 10 log u`
  linarith

/-- [VW13, Theorem 3.3] for programs of the light language: Negative Triangle from Exact Triangle,
with c = 6. -/
theorem claim_VW13_Theorem_3_3 : Claim.VW13_Theorem_3_3 lightModel := by
  refine ⟨6, 4880, by norm_num, by norm_num, fun T hT hs =>
    isHost_nt.solvedIn hs fun Tn hTn n U u hn hU hu => ?_⟩
  have hτ : (Tn n (6 * U) : ℝ) ≤ T n (6 * u) :=
    hTn n (6 * U) (6 * u) hn (by omega) (by push_cast; linarith)
  have hg := hT.1 n (6 * u) hn
  have hl := logU_pos (6 * u)
  have hlu := logU_pos u
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hN1 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
  have hN : (n : ℝ) ^ 2 ≤ T n (6 * u) := by nlinarith
  have hL := ntLevels_le hU hu
  have hL1 : (1 : ℝ) ≤ ntLevels U := by
    unfold ntLevels
    exact_mod_cast Nat.le_add_left 1 _
  generalize T n (6 * u) = τ at *
  unfold ntTime
  push_cast
  generalize (ntLevels U : ℝ) = L at *
  generalize (Tn n (6 * U) : ℝ) = t at *
  have hτ0 : 0 ≤ τ := by linarith
  have hround : 154 * ((n : ℝ) * n) + 92 + 2 * t ≤ 248 * τ := by nlinarith
  calc 120 * ((n : ℝ) * n) + 120 + L * (154 * ((n : ℝ) * n) + 92 + 2 * t)
      ≤ 240 * τ + L * (248 * τ) := by
        have := mul_le_mul_of_nonneg_left hround (by linarith : (0 : ℝ) ≤ L)
        nlinarith
    _ ≤ 488 * (L * τ) := by nlinarith
    _ ≤ 488 * (10 * logU u * τ) := by
        have := mul_le_mul_of_nonneg_right hL hτ0
        linarith
    _ = 4880 * (τ * logU u) := by ring

end Light.Sec3

end
end

/-! ### merged from `Submission.ThreeSumApsp.RunningTimes.Sec3.Theorem19` -/

section

/-!
# Theorem 19 on the word RAM

The route, as in the paper.  Theorem 17 reduces Exact Triangle to instances of the lopsided triangle
problem.  With the parameters `D` and `g` of Section 3.3 and Corollary 15 for the instances the
total is `O(n^{3−1/648} log² n)` (`claim_theorem_19_usingTheorem5`); with Corollary 16 it is
`O(n^{3−ε'} log n)`, `ε' = 0.00175` (`claim_theorem_19_usingCorollary26`).  Both are claims about
programs of the light language that keep the dependence on `κ`.  The outermost procedure for the
input layout and the compiler (`Light.Sec3.realized_exactTriangle`) carry them to the word RAM.
The third bound of the theorem, `O(n^{3−ε_T})`, follows from the second, so it rests on Corollary 16
and not on Corollary 15.

Section 3.4 needs the two bounds for all numbers of vertices and all bounds on the weights:
`claim_exactTriangleUniform_usingTheorem5`, `claim_exactTriangleUniform_usingCorollary26`.  They
combine the program with brute force below a threshold, as in the proof ("smaller instances are
solved by brute force").
-/

public section

open ThreeSumApsp ThreeSumApsp.WordRam

namespace Light.Sec3

/-- Theorem 19, the bound using Theorem 5, for programs of the light language. -/
theorem claim_theorem_19_usingTheorem5 : Claim.Theorem_19_explicit lightModel (1 / 648) 2 :=
  Theorem19.explicit_of_theorem_17_corollary_15 _ claim_theorem_17₅ claim_corollary_15_first

/-- Theorem 19, the bound using Corollary 26, for programs of the light language. -/
theorem claim_theorem_19_usingCorollary26 : Claim.Theorem_19_explicit lightModel 0.00175 1 :=
  Theorem19.explicit_of_theorem_17_corollary_16 _ claim_theorem_17₂₆ claim_corollary_16

/-- A program that solves Exact Triangle in time `T` solves it in every larger time. -/
private theorem closure_monoExactTriangle : Closure.MonoExactTriangle lightModel :=
  fun _ _ hle hT => SolvedIn.mono hT hle

/-- The bound using Theorem 5, for all numbers of vertices and all bounds on the weights. -/
theorem claim_exactTriangleUniform_usingTheorem5 :
    Claim.ExactTriangleUniform lightModel (1 / 648) 2 :=
  exactTriangleUniform_of_explicit _ 2 (by norm_num) (by norm_num) claim_theorem_19_usingTheorem5
    claim_bruteForce closure_chooseBySize closure_monoExactTriangle

/-- The bound using Corollary 26, for all numbers of vertices and all bounds on the weights. -/
theorem claim_exactTriangleUniform_usingCorollary26 :
    Claim.ExactTriangleUniform lightModel 0.00175 1 :=
  exactTriangleUniform_of_explicit _ 1 (by norm_num) (by norm_num) claim_theorem_19_usingCorollary26
    claim_bruteForce closure_chooseBySize closure_monoExactTriangle

end Light.Sec3

namespace ThreeSumApsp

/-- **Theorem 19**, on the word RAM. -/
theorem wordRam_theorem_19 : Items.Theorem_19 :=
  FromClaims.Theorem19.of_claim Light.lightModel Light.Sec3.realized_exactTriangle
    (Theorem19.first_of_explicit _ Light.Sec3.claim_theorem_19_usingTheorem5)
    (Theorem19.second_of_explicit _ Light.Sec3.claim_theorem_19_usingCorollary26)

/-- The third bound of the theorem, `O(n^{3−ε_T})`. -/
theorem WordRam.Items.Theorem_19.rounded (h : Items.Theorem_19) :
    SolvedInTime EndStatement.ExactTriangle (3 - 0.0017) 0 :=
  h.2.2

end ThreeSumApsp

end
end

/-! ### merged from `Submission.ThreeSumApsp.RunningTimes.Sec3.Theorem22.MinPlusLayout` -/

section

/-!
# The (min,+)-product: from a solver of the task to a program for the layout of the end statement

The (min,+)-product (Theorem 22).  `realized_minPlusProduct`: if the task `mpTask` is
solved in time T, then `EndStatement.MinPlusProduct` is solved on the word RAM within a constant
times T.

The input is n in cell 0, the first matrix from cell 1 and the second from cell 1 + n².  The product
goes to the n² cells from 1 + 2n², and the free pointer is 1 + 3n² (`minPlusInst`).  The input meets
the task's precondition (`pre_minPlusProduct`).  A solver leaves the list `minPlusList` in the
output cells, and each of its entries is a minimum as `EndStatement.MinPlusProduct` asks for: it is
attained, and it is a lower bound (`post_minPlusProduct`).
-/

@[expose] public section

namespace Light.Sec3

open ThreeSumApsp ThreeSumApsp.WordRam ThreeSumApsp.Spec

/-- The input: the size and the two matrices, row by row. -/
theorem input_minPlusProduct (x : Bounded EndStatement.MinPlusProduct) :
    (ofEnd EndStatement.MinPlusProduct).input x =
      (x.n : ℤ) :: (rowMajor x.x.1 ++ rowMajor x.x.2) := by
  simp only [EndStatement.MinPlusProduct, rowByRow_eq]

/-- The input takes 1 + 2n² cells. -/
theorem length_input_minPlusProduct (x : Bounded EndStatement.MinPlusProduct) :
    ((ofEnd EndStatement.MinPlusProduct).input x).length = 1 + 2 * (x.n * x.n) := by
  rw [input_minPlusProduct, List.length_cons, List.length_append, length_rowMajor,
    length_rowMajor]
  omega

/-- The entries of the two matrices are within the bound. -/
theorem abs_le_of_mem_minPlusProduct (x : Bounded EndStatement.MinPlusProduct) {a : ℤ}
    (ha : a ∈ rowMajor x.x.1 ++ rowMajor x.x.2) : |a| ≤ (x.U : ℤ) :=
  Bounded.abs_le (by simpa only [EndStatement.MinPlusProduct, rowByRow_eq] using ha)

/-- The instance of the task: where the two matrices and the product stand. -/
def minPlusInst (x : Bounded EndStatement.MinPlusProduct) : mpTask.Inst :=
  ⟨x.n, x.U, 1, 1 + x.n * x.n, 1 + 2 * (x.n * x.n), rowMajor x.x.1, rowMajor x.x.2⟩

/-- The input of the end statement meets the precondition of the task. -/
theorem pre_minPlusProduct (x : Bounded EndStatement.MinPlusProduct) (hn : 1 ≤ x.n)
    (hU : 1 ≤ x.U) :
    mpTask.Pre (minPlusInst x) (memOf ((ofEnd EndStatement.MinPlusProduct).input x))
      (1 + 3 * (x.n * x.n)) := by
  have hA : (rowMajor x.x.1).length = x.n * x.n := length_rowMajor _
  rw [input_minPlusProduct]
  exact
  { n_pos := hn
    U_pos := hU
    lenA := hA
    lenB := length_rowMajor _
    segA := seg_first _ _ _
    segB := by
      have := seg_second (x.n : ℤ) (rowMajor x.x.1) (rowMajor x.x.2)
      rwa [hA] at this
    leA := fun a (ha : a ∈ rowMajor x.x.1) => abs_le_of_mem_minPlusProduct x (by simp [ha])
    leB := fun a (ha : a ∈ rowMajor x.x.2) => abs_le_of_mem_minPlusProduct x (by simp [ha])
    belowA := by simp only [minPlusInst]; omega
    belowB := by simp only [minPlusInst]; omega
    belowC := by simp only [minPlusInst]; omega
    apartA := Or.inl (by simp only [minPlusInst]; omega)
    apartB := Or.inl (by simp only [minPlusInst]; omega) }

/-- What the task leaves in the output cells is the (min,+)-product as the end statement asks for
it. -/
theorem post_minPlusProduct (x : Bounded EndStatement.MinPlusProduct) (r : ℤ) (μ' : ℕ → ℤ)
    (hn : 1 ≤ x.n)
    (h : mpTask.Post (minPlusInst x) (memOf ((ofEnd EndStatement.MinPlusProduct).input x))
      (1 + 3 * (x.n * x.n)) r μ') :
    (ofEnd EndStatement.MinPlusProduct).IsAnswer x (verdictOf false 1) fun i =>
      μ' (((ofEnd EndStatement.MinPlusProduct).input x).length + i) := by
  have hseg : Seg μ' (1 + 2 * (x.n * x.n)) (minPlusList x.n (rowMajor x.x.1) (rowMajor x.x.2)) :=
    h.1
  refine ⟨by simp [verdictOf, EndStatement.MinPlusProduct], fun i j => ?_⟩
  -- the output cell of the pair (i, j) holds the entry of the list
  have hcell : μ' (((ofEnd EndStatement.MinPlusProduct).input x).length +
      ((i : ℕ) * x.n + (j : ℕ))) = minPlusEntry x.n (rowMajor x.x.1) (rowMajor x.x.2) i j := by
    rw [length_input_minPlusProduct,
      hseg.getD (by rw [length_minPlusList]; exact Nat.mul_add_lt_mul i.isLt j.isLt) 0]
    exact entry_minPlusList _ _ i.isLt j.isLt
  obtain ⟨l, hl, hmin⟩ := exists_minPlusEntry_eq hn (rowMajor x.x.1) (rowMajor x.x.2) i j
  refine ⟨⟨⟨l, hl⟩, hcell.trans ?_⟩, fun l' => hcell.le.trans ?_⟩
  · -- the entry is attained
    rw [hmin, entry, entry, getD_rowMajor x.x.1 i ⟨l, hl⟩, getD_rowMajor x.x.2 ⟨l, hl⟩ j]
  · -- the entry is a lower bound
    have := minPlusEntry_le x.n (rowMajor x.x.1) (rowMajor x.x.2) i j l'.isLt
    rwa [entry, entry, getD_rowMajor x.x.1 i l', getD_rowMajor x.x.2 l' j] at this

/-- What connects the (min,+)-product in the layout of the end statement with the task.  The program
always accepts: the answer is in the output cells. -/
def wrapMinPlus : Wrap EndStatement.MinPlusProduct mpTask false where
  args := [v 1, v 2, k 1, k 1 +' v 3, k 1 +' k 2 *' v 3, k 1 +' k 3 *' v 3]
  inst := minPlusInst
  fr x := 1 + 3 * (x.n * x.n)
  size_eq _ := rfl
  bound_eq _ := rfl
  fr_pos x := by omega
  fr_le x := by omega
  vals x σ hn hU hnn := by simp [mpTask, minPlusInst, hn, hU, hnn]
  safe x lim σ _ _ hnn hw := safe_fourAddresses (by omega) hnn hw
  zero x hn _ := ⟨⟨fun _ => trivial, fun _ => rfl⟩, fun i => absurd i.isLt (by omega)⟩
  pre := pre_minPlusProduct
  post := post_minPlusProduct

/-- **The (min,+)-product**: if the task is solved in time T, then the product is computed on the
word RAM within a constant times T. -/
theorem realized_minPlusProduct (T : ℕ → ℝ → ℝ) (h : SolvedIn mpTask T) :
    Realized EndStatement.MinPlusProduct T :=
  wrapMinPlus.realized h

end Light.Sec3

end
end

/-! ### merged from `Submission.ThreeSumApsp.TimeClaims.Sec3.Theorem21_22` -/

section

/-!
# Running-time claims of Section 3.4: Theorems 21 and 22

All lemmas are about an arbitrary interpretation `M : DetTimeModel` of "is solved in time T".  They
are deductions between running-time sentences: those of the paper for Theorem 22, and for
Theorem 21, which the paper cites, those of the route taken here.

* Theorem 21(a) from two reductions, [CH20, Theorem 5.1] followed by [VW13, Theorem 4.3]:
  `Theorem21a.of_CH20_VW13`.  The sizes, numbers of instances and extra times compose
  by the rules for `n^{a+o(1)}`.
* Theorem 21(b) for the (min,+)-product from [VW13, Theorem 3.3] and [VW18, Theorem 4.2]:
  `Theorem21b.minPlus_of_VW13_VW18`.  The time of the first reduction is again a good
  time (`GoodTime.mul_logU`), and `log (cU) = O(log U)` (`dominated_logU_mul`).
* Theorem 21(b) for APSP by repeated squaring: `Theorem21b.apsp_of_minPlus`, whose
  arithmetic is `dominated_repeatedSquaring`.
* "Plug Theorem 19 into Theorem 21": `threeSum_of_uniform_theorem_21a`,
  `minPlus_of_uniform_theorem_21b`, `apsp_of_uniform_theorem_21b`.
* Theorem 22: the roundings such as `n^{2-1/1296+o(1)} ≤ O(n^{1.99923})`
  (`Claim.SolvedAlongPow.mono`).
-/

@[expose] public section

namespace ThreeSumApsp

/-! ## Theorem 21(a) -/

/-- Theorem 21(a) from two reductions: [CH20, Theorem 5.1] followed by [VW13, Theorem 4.3]. -/
theorem Theorem21a.of_CH20_VW13 (M : DetTimeModel) (hCH : Claim.CH20_Theorem_5_1 M)
    (hVW : Claim.VW13_Theorem_4_3 M) : Claim.Theorem_21a M := by
  obtain ⟨c, E₂, Num₂, size₂, hc, hE₂, hNum₂, hsize₂, hsize₂_pos, hVW⟩ := hVW
  intro κ hκ
  obtain ⟨E₁, Num₁, mag₁, N, c', κ', hE₁, hNum₁, hN, hpos, hCH⟩ := hCH κ hκ
  have hN' := hN.isPowLittleO
  have hwords : IsPowLittleO (fun n : ℕ => 1 + logU (mag₁ n)) 0 :=
    ((isPowPolylog_const 1).add (isPowPolylog_logU_of_le fun n hn => (hpos n hn).2)).isPowLittleO
  refine ⟨fun n => E₁ n + Num₁ n * (E₂ (N n) * (1 + logU (mag₁ n))), fun n => Num₁ n * Num₂ (N n),
    fun n => c * mag₁ n, fun n => size₂ (N n), c * c', κ', ?_, ?_, ?_, fun n hn => ?_,
    fun T hT => ?_⟩
  · -- the extra time: `Õ(n^{3/2}) + Õ(1) · N^{3/2+o(1)} · Õ(1)`
    exact hE₁.isPowLittleO.add ((hNum₁.isPowLittleO.mul
      ((hE₂.comp hN' (by norm_num) (by norm_num)).mul hwords)).mono (by norm_num))
  · -- the number of instances: `Õ(1) · O(N^{1/2})`
    exact (hNum₁.isPowLittleO.mul
      (hNum₂.isPowLittleO.comp hN' (by norm_num) (by norm_num))).mono (by norm_num)
  · -- their size: `O(N^{1/2})`
    exact (hsize₂.isPowLittleO.comp hN' (by norm_num) (by norm_num)).mono (by norm_num)
  · obtain ⟨hN1, hmag1, hmag⟩ := hpos n hn
    refine ⟨hsize₂_pos _ hN1, one_le_mul_of_one_le_of_one_le hc hmag1, ?_⟩
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hmag (zero_le_one.trans hc)
  · obtain ⟨T', hT', hb⟩ := hCH _ (hVW T hT)
    exact ⟨T', hT', fun n hn => (hb n hn).trans (le_of_eq (by ring))⟩

/-! ## Theorem 21(b): the (min,+)-product -/

/-- A good time is at least `1 + log u`. -/
theorem GoodTime.one_add_logU_le {T : ℕ → ℝ → ℝ} (hT : GoodTime T) {s : ℕ} (hs : 1 ≤ s) (u : ℝ) :
    1 + logU u ≤ T s u :=
  (le_mul_of_one_le_left (zero_le_one.trans (one_le_one_add_logU u))
    (one_le_pow₀ (Nat.one_le_cast.2 hs))).trans (hT.1 s u hs)

/-- A good time is nonnegative. -/
theorem GoodTime.nonneg {T : ℕ → ℝ → ℝ} (hT : GoodTime T) {s : ℕ} (hs : 1 ≤ s) (u : ℝ) :
    0 ≤ T s u :=
  (zero_le_one.trans (one_le_one_add_logU u)).trans (hT.one_add_logU_le hs u)

/-- The time `C T(s) log U` that [VW13, Theorem 3.3] gives for Negative Triangle is again a good
time. -/
theorem GoodTime.mul_logU {T : ℕ → ℝ → ℝ} (hT : GoodTime T) {c C : ℝ} (hc : 1 ≤ c) (hC : 2 ≤ C) :
    GoodTime fun s U => C * (T s (c * U) * logU U) := by
  refine ⟨fun s u hs => ?_, fun u s₁ s₂ hs₁ hs => ?_⟩
  · have hT0 := hT.nonneg hs (c * u)
    have hhalf : 1 / 2 ≤ logU u := Real.one_half_lt_log_two.le.trans (log_two_le_logU u)
    calc (s : ℝ) ^ 2 * (1 + logU u) ≤ (s : ℝ) ^ 2 * (1 + logU (c * u)) := by
          gcongr
          exact logU_le_logU_mul hc u
      _ ≤ T s (c * u) := hT.1 s _ hs
      _ = 2 * (T s (c * u) * (1 / 2)) := by ring
      _ ≤ C * (T s (c * u) * logU u) := by gcongr
  · calc C * (T s₁ (c * u) * logU u) / s₁ = C * logU u * (T s₁ (c * u) / s₁) := by ring
      _ ≤ C * logU u * (T s₂ (c * u) / s₂) :=
          mul_le_mul_of_nonneg_left (hT.2 (c * u) s₁ s₂ hs₁ hs)
            (mul_nonneg (zero_le_two.trans hC) (logU_pos u).le)
      _ = C * (T s₂ (c * u) * logU u) / s₂ := by ring

/-- Theorem 21(b), (min,+)-product, from two reductions: [VW13, Theorem 3.3] followed by
[VW18, Theorem 4.2]. -/
theorem Theorem21b.minPlus_of_VW13_VW18 (M : DetTimeModel)
    (h33 : Claim.VW13_Theorem_3_3 M) (h42 : Claim.VW18_Theorem_4_2 M) :
    Claim.Theorem_21b_minPlus M := by
  obtain ⟨c₁, C₁, hc₁, hC₁, h33⟩ := h33
  obtain ⟨c₂, C₂, hc₂, hC₂, h42⟩ := h42
  obtain ⟨B, hB0, hB⟩ := dominated_logU_mul hc₂
  refine ⟨c₁ * c₂, C₂ * (C₁ * B), one_le_mul_of_one_le_of_one_le hc₁ hc₂, fun T hT hex => ?_⟩
  obtain ⟨T'', hT'', hb⟩ := h42 _ (hT.mul_logU hc₁ hC₁) (h33 T hT hex)
  refine ⟨T'', hT'', fun n U hn hU => ?_⟩
  have hT0 := hT.nonneg (one_le_cbrtCeil hn) (c₁ * (c₂ * U))
  have hC₁0 : 0 ≤ C₁ := zero_le_two.trans hC₁
  have hlogU := (logU_pos U).le
  have hlogcU := (logU_pos (c₂ * U)).le
  calc T'' n U
      ≤ C₂ * ((n : ℝ) ^ 2 * (C₁ * (T (cbrtCeil n) (c₁ * (c₂ * U)) * logU (c₂ * U))) * logU U) :=
        hb n U hn hU
    _ ≤ C₂ * ((n : ℝ) ^ 2 * (C₁ * (T (cbrtCeil n) (c₁ * (c₂ * U)) * (B * logU U))) * logU U) := by
        gcongr
        exact hB U trivial
    _ = C₂ * (C₁ * B) * ((n : ℝ) ^ 2 * T (cbrtCeil n) (c₁ * c₂ * U) * logU U ^ 2) := by
        rw [mul_assoc c₁ c₂ U]
        ring

/-! ## Theorem 21(b): APSP -/

/-- The quantities in the arithmetic of repeated squaring. -/
private structure Squaring where
  /-- The number of vertices. -/
  n : ℕ
  /-- Stands for the time `T(⌈n^{1/3}⌉)`. -/
  V : ℝ
  /-- Stands for `log U`, where `U` bounds the entries. -/
  W : ℝ

/-- The arithmetic of repeated squaring:
`(⌈log₂ n⌉ + 1) (C n² V W² + C₀ n² (1 + W)) = O(n² V log³ n)`, if `0 ≤ W ≤ B log n` and
`V ≥ 1 + W`. -/
private theorem dominated_repeatedSquaring (C C₀ : ℝ) {B : ℝ} (hB : 0 ≤ B) :
    Dominated (fun p : Squaring => 2 ≤ p.n ∧ 0 ≤ p.W ∧ p.W ≤ B * Real.log p.n ∧ 1 + p.W ≤ p.V)
      (fun p => ((Nat.clog 2 p.n : ℝ) + 1) *
        (C * ((p.n : ℝ) ^ 2 * p.V * p.W ^ 2) + C₀ * ((p.n : ℝ) ^ 2 * (1 + p.W))))
      fun p => (p.n : ℝ) ^ 2 * p.V * Real.log p.n ^ 3 := by
  set dom : Squaring → Prop := fun p =>
    2 ≤ p.n ∧ 0 ≤ p.W ∧ p.W ≤ B * Real.log p.n ∧ 1 + p.W ≤ p.V
  have hV0 : ∀ p, dom p → 0 ≤ (p.n : ℝ) ^ 2 * p.V := fun p ⟨_, hW0, _, hV⟩ =>
    mul_nonneg (by positivity) ((add_nonneg zero_le_one hW0).trans hV)
  have hrounds : Dominated dom (fun p => (Nat.clog 2 p.n : ℝ) + 1) fun p => Real.log p.n :=
    (dominated_clog_add_one_log 2).comp Squaring.n fun _ hp => hp.1
  have hW : Dominated dom Squaring.W fun p => Real.log p.n :=
    .of_le_const_mul hB fun _ hp => hp.2.2.1
  have hone : Dominated dom (fun _ => (1 : ℝ)) fun p => Real.log p.n ^ 2 :=
    .of_le_const_mul (C := 4) (by norm_num) fun p hp => by
      nlinarith [Real.one_half_le_log_of_two_le (Nat.ofNat_le_cast.2 hp.1 : (2 : ℝ) ≤ p.n)]
  -- one product: `C n² V W² = O(n² V log² n)`
  have hproduct : Dominated dom (fun p => C * ((p.n : ℝ) ^ 2 * p.V * p.W ^ 2))
      fun p => (p.n : ℝ) ^ 2 * p.V * Real.log p.n ^ 2 :=
    ((hW.pow (fun _ hp => hp.2.1) 2).mul_left hV0).const_mul_of_nonneg C fun p hp =>
      mul_nonneg (hV0 p hp) (by positivity)
  -- writing a matrix: `C₀ n² (1 + W) ≤ C₀ n² V = O(n² V log² n)`
  have hwrite : Dominated dom (fun p => C₀ * ((p.n : ℝ) ^ 2 * (1 + p.W)))
      fun p => (p.n : ℝ) ^ 2 * p.V * Real.log p.n ^ 2 :=
    (((hone.mul_left hV0).congr (fun _ _ => mul_one _) fun _ _ => rfl).mono_left fun p hp =>
      mul_le_mul_of_nonneg_left hp.2.2.2 (by positivity)).const_mul_of_nonneg C₀ fun p hp =>
        mul_nonneg (by positivity) (add_nonneg zero_le_one hp.2.1)
  -- `⌈log₂ n⌉ + 1 = O(log n)` rounds
  exact (((hproduct.add hwrite).mul_left fun p _ => by positivity).trans
    (hrounds.mul_right fun p hp => mul_nonneg (hV0 p hp) (by positivity))).congr
      (fun _ _ => rfl) fun _ _ => by ring

/-- Theorem 21(b), APSP: repeated squaring on top of the
(min,+)-product. -/
theorem Theorem21b.apsp_of_minPlus (M : DetTimeModel) (h21 : Claim.Theorem_21b_minPlus M)
    (hsq : Claim.ApspFromMinPlus M) : Claim.Theorem_21b_apsp M := by
  obtain ⟨c, C, hc, h21⟩ := h21
  obtain ⟨ca, C₀, hca, hsq⟩ := hsq
  intro κ hκ
  obtain ⟨B, hB0, hB⟩ := dominated_logU_mul_rpow hca (by linarith : 0 ≤ κ + 1)
  obtain ⟨K, -, hK⟩ := dominated_repeatedSquaring C C₀ hB0
  refine ⟨c * ca, K, one_le_mul_of_one_le_of_one_le hc hca, fun T hT hex => ?_⟩
  obtain ⟨T', hT', hb⟩ := h21 T hT hex
  refine ⟨_, hsq T' hT', fun n hn => ?_⟩
  have hn1 : 1 ≤ n := one_le_two.trans hn
  have hpow : (n : ℝ) * (n : ℝ) ^ κ = (n : ℝ) ^ (κ + 1) := by
    rw [Real.rpow_add_one (Nat.cast_pos.2 hn1).ne', mul_comm]
  -- the finite entries are at most n^{κ+1} in absolute value
  have hproduct := hb n (ca * (n : ℝ) ^ (κ + 1)) hn1 (one_le_mul_of_one_le_of_one_le hca
    (Real.one_le_rpow (Nat.one_le_cast.2 hn1) (by linarith)))
  have hV : 1 + logU (ca * (n : ℝ) ^ (κ + 1)) ≤ T (cbrtCeil n) (c * (ca * (n : ℝ) ^ (κ + 1))) :=
    (add_le_add_right (logU_le_logU_mul hc _) 1).trans
      (hT.one_add_logU_le (one_le_cbrtCeil hn1) _)
  have htotal := hK ⟨n, T (cbrtCeil n) (c * (ca * (n : ℝ) ^ (κ + 1))), _⟩
    ⟨hn, (logU_pos _).le, hB n hn, hV⟩
  rw [hpow, mul_assoc c ca]
  exact (mul_le_mul_of_nonneg_left (add_le_add_left hproduct _) (by positivity)).trans htotal

/-! ## "Plug Theorem 19 into Theorem 21"

The time of Theorem 19 is `uniformTime K δ e s u = K s^{3-δ} (log s + 1)^e (1 + log u)²`.
Theorem 21 evaluates it at sizes `s(n)` and bounds `u(n) ≤ c n^κ` on the numbers, and multiplies it
by powers of `n` and logarithms.  So each bound is a product of functions of known classes. -/

/-- The running time `K s^{3-δ} (log s + 1)^e (1 + log u)²` satisfies the requirements of
Theorem 21(b) as rendered by `GoodTime`: it is at least `s² (1 + log u)`, and divided by `s` it is
nondecreasing in `s` ("for which T(s)/s is nondecreasing"). -/
theorem goodTime_uniformTime {K δ : ℝ} (e : ℕ) (hK : 1 ≤ K) (hδ1 : δ ≤ 1) :
    GoodTime (uniformTime K δ e) := by
  have hK0 : 0 ≤ K := zero_le_one.trans hK
  refine ⟨fun s u hs => ?_, fun u s₁ s₂ hs₁ hs => ?_⟩
  · have hs1 : (1 : ℝ) ≤ s := Nat.one_le_cast.2 hs
    have hwords := one_le_one_add_logU u
    have hpow : (s : ℝ) ^ 2 ≤ (s : ℝ) ^ (3 - δ) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hs1 (by push_cast; linarith)
    have hlog := one_le_log_add_one_pow s e
    calc (s : ℝ) ^ 2 * (1 + logU u) = 1 * ((s : ℝ) ^ 2 * 1 * (1 + logU u) ^ 1) := by ring
      _ ≤ K * ((s : ℝ) ^ (3 - δ) * (Real.log s + 1) ^ e * (1 + logU u) ^ 2) := by
          gcongr
          norm_num
  · -- `T(s)/s = K s^{2-δ} (log s + 1)^e (1 + log u)²`, and every factor is nondecreasing
    have hdiv : ∀ s : ℕ, 1 ≤ s → uniformTime K δ e s u / s
        = K * ((s : ℝ) ^ (2 - δ) * (Real.log s + 1) ^ e * (1 + logU u) ^ 2) := fun s hs => by
      have hs0 : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.one_le_iff_ne_zero.1 hs)
      rw [uniformTime, show 3 - δ = 2 - δ + 1 by ring, Real.rpow_add_one hs0]
      field_simp
    have hs₁' : (0 : ℝ) < s₁ := Nat.cast_pos.2 hs₁
    have hlog : 0 ≤ Real.log s₁ + 1 := add_nonneg (Real.log_natCast_nonneg s₁) zero_le_one
    rw [hdiv _ hs₁, hdiv _ (hs₁.trans hs)]
    gcongr
    linarith

/-- The time of Theorem 19 on `⌈n^{1/3}⌉` vertices per part, with weights up to `c n^κ`, is
`Õ(n^{1-δ/3})`. -/
theorem isPowPolylog_uniformTime_cbrtCeil (K : ℝ) {δ : ℝ} (e : ℕ) (hδ : δ ≤ 3) {c κ : ℝ}
    (hc : 1 ≤ c) (hκ : 0 ≤ κ) :
    IsPowPolylog (fun n : ℕ => uniformTime K δ e (cbrtCeil n) (c * (n : ℝ) ^ κ)) (1 - δ / 3) := by
  have hsize := (isPowPolylog_rpow_mul_log_add_one_pow (3 - δ) e).comp
    (isBigOPow_ceil_rpow (μ := 1 / 3) (by norm_num)) (by linarith) (by norm_num)
  have hwords := ((isPowPolylog_const 1).add (isPowPolylog_logU_mul_rpow hc hκ)).pow 2
  exact ((hsize.mul hwords).const_mul K).mono (le_of_eq (by push_cast; ring))

/-- "Plug Theorem 19 into Theorem 21", 3SUM, in general form: with exponent `3 - δ` for Exact
Triangle the time for 3SUM is `n^{2-δ/2+o(1)}`. -/
theorem threeSum_of_uniform_theorem_21a (M : DetTimeModel) {δ : ℝ} (e : ℕ) (hδ1 : δ ≤ 1)
    (hu : Claim.ExactTriangleUniform M δ e) (h21 : Claim.Theorem_21a M) :
    Claim.ThreeSumInLittleO M (2 - δ / 2) := by
  obtain ⟨K, -, hex⟩ := hu
  intro κ hκ
  obtain ⟨E, Num, mag, size, c', κ', hE, hNum, hsize, hpos, h⟩ := h21 κ hκ
  obtain ⟨T', hT', hb⟩ := h _ hex
  have hsizes := (isPowPolylog_rpow_mul_log_add_one_pow (3 - δ) e).isPowLittleO.comp hsize
    (by linarith) (by norm_num)
  have hwords := (((isPowPolylog_const 1).add
    (isPowPolylog_logU_of_le fun n hn => (hpos n hn).2)).pow 2).isPowLittleO
  have htotal : IsPowLittleO (fun n => E n + Num n * uniformTime K δ e (size n) (mag n))
      (2 - δ / 2) :=
    (hE.mono (by linarith)).add
      ((hNum.mul ((hsizes.mul hwords).const_mul K)).mono (le_of_eq (by push_cast; ring)))
  exact ⟨T', hT', htotal.upperPowLittleO.mono_left (Filter.eventually_atTop.2 ⟨1, hb⟩)⟩

/-- "Plug Theorem 19 into Theorem 21", (min,+)-product, in general form: with exponent `3 - δ` for
Exact Triangle the time is `O(n^{3-δ/3} (log n)^{O(1)})`. -/
theorem minPlus_of_uniform_theorem_21b (M : DetTimeModel) {δ : ℝ} (e : ℕ) (hδ1 : δ ≤ 1)
    (hu : Claim.ExactTriangleUniform M δ e) (h21 : Claim.Theorem_21b_minPlus M) :
    Claim.MinPlusInPolylog M (3 - δ / 3) := by
  obtain ⟨K, hK, hex⟩ := hu
  obtain ⟨c, C, hc, h21⟩ := h21
  intro κ hκ
  obtain ⟨T', hT', hb⟩ := h21 _ (goodTime_uniformTime e hK hδ1) hex
  have hone : ∀ n : ℕ, 1 ≤ n → 1 ≤ (n : ℝ) ^ κ := fun n hn =>
    Real.one_le_rpow (Nat.one_le_cast.2 hn) hκ
  have htotal := ((((isBigOPow_natCast_pow 2).isPowPolylog.mul
    (isPowPolylog_uniformTime_cbrtCeil K (δ := δ) e (by linarith) hc hκ)).mul
    ((isPowPolylog_logU_of_le (c := 1) fun n hn => ⟨hone n hn, (one_mul _).ge⟩).pow 2)).const_mul
    C).mono (b := 3 - δ / 3) (le_of_eq (by push_cast; ring))
  exact ⟨T', hT', htotal.upperPowPolylog.mono_left
    (Filter.eventually_atTop.2 ⟨1, fun n hn => hb n _ hn (hone n hn)⟩)⟩

/-- "Plug Theorem 19 into Theorem 21", APSP, in general form. -/
theorem apsp_of_uniform_theorem_21b (M : DetTimeModel) {δ : ℝ} (e : ℕ) (hδ1 : δ ≤ 1)
    (hu : Claim.ExactTriangleUniform M δ e) (h21 : Claim.Theorem_21b_apsp M) :
    Claim.ApspInPolylog M (3 - δ / 3) := by
  obtain ⟨K, hK, hex⟩ := hu
  intro κ hκ
  obtain ⟨c, C, hc, h21⟩ := h21 κ hκ
  obtain ⟨T', hT', hb⟩ := h21 _ (goodTime_uniformTime e hK hδ1) hex
  have htotal := ((((isBigOPow_natCast_pow 2).isPowPolylog.mul
    (isPowPolylog_uniformTime_cbrtCeil K (δ := δ) e (by linarith) hc (by linarith : 0 ≤ κ + 1))).mul
    (isPowPolylog_log_pow 3)).const_mul C).mono (b := 3 - δ / 3) (le_of_eq (by push_cast; ring))
  exact ⟨T', hT', htotal.upperPowPolylog.mono_left (Filter.eventually_atTop.2 ⟨2, hb⟩)⟩

/-! ## Theorem 22 -/

/-- The roundings of Theorem 22, such as "n^{2-1/1296+o(1)} ≤ O(n^{1.99923})", at the level of
claims: an inclusion between two classes of running times carries over to the claims. -/
theorem Claim.SolvedAlongPow.mono {S : (ℕ → ℝ → ℝ) → Prop} {Cls Cls' : (ℕ → ℝ) → ℝ → Prop}
    {a b : ℝ} (h : Claim.SolvedAlongPow S Cls a) (hCls : ∀ f, Cls f a → Cls' f b) :
    Claim.SolvedAlongPow S Cls' b := fun κ hκ =>
  let ⟨T, hT, hb⟩ := h κ hκ
  ⟨T, hT, hCls _ hb⟩

end ThreeSumApsp

end
end

/-! ### merged from `Submission.ThreeSumApsp.RunningTimes.Sec3.Theorem22` -/

section

/-!
# Theorem 22 on the word RAM

"Plug Theorem 19 into Theorem 21."  Each bound has three ingredients.

1. The paper's deduction between running times, proved for every reading `M` of the sentence "is
   solved by a deterministic algorithm in time T" (lemmas such as `threeSum_of_uniform_theorem_21a`;
   nothing is assumed about `M`).
2. The reading `lightModel`, in which the sentence means that a program of the light language solves
   the task within T steps.  For this reading the reductions that Theorem 21 cites are theorems,
   because they are written as programs that call an arbitrary solver (`Sec3.claim_…`); so
   Theorem 21 holds for it: `claim_theorem_21a` for 3SUM, `claim_theorem_21b_minPlus` and
   `claim_theorem_21b_apsp` for the (min,+)-product and APSP.
3. The way to the machine: a solver of a task, with one more procedure for the input layout,
   compiled, is a program of the word RAM that takes a constant times as many steps
   (`Sec3.realized_threeSum`, `realized_minPlusProduct`, `realized_apsp`).

From a bound `O(s^{3−δ} (log s)^e)` for Exact Triangle this gives

* 3SUM in `O(n^a)` time for every `a > 2 − δ/2` (`threeSum_of_uniform`);
* the (min,+)-product and APSP in `O(n^{3−δ/3} (log n)^{O(1)})` time (`minPlus_polylog_of_uniform`,
  `apsp_polylog_of_uniform`), and so in `O(n^a)` time for every `a > 3 − δ/3`
  (`SolvedInPolylogTime.solvedInTime`).

The theorem is the case `δ = 1/648` (using Theorem 5) and the case `δ = ε' = 0.00175` (using
Corollary 26).  For 3SUM the programs lose polylogarithmic factors only
(`Theorem22.threeSum_polylog`); the printed form with `n^{o(1)}` follows
(`SolvedInPolylogTime.solvedInLittleOTime`).
-/

public section

open ThreeSumApsp ThreeSumApsp.WordRam

namespace Light.Sec3

/-! ## Theorem 21 for programs of the light language -/

/-- Theorem 21(a): 3SUM from Exact Triangle, through Convolution-3SUM. -/
theorem claim_theorem_21a : Claim.Theorem_21a lightModel :=
  Theorem21a.of_CH20_VW13 _ ChanHe.claim_CH20_Theorem_5_1
    claim_VW13_Theorem_4_3

/-- Theorem 21(b): the (min,+)-product from Exact Triangle, through Negative Triangle. -/
theorem claim_theorem_21b_minPlus : Claim.Theorem_21b_minPlus lightModel :=
  Theorem21b.minPlus_of_VW13_VW18 _ claim_VW13_Theorem_3_3
    claim_VW18_Theorem_4_2

/-- Theorem 21(b): APSP from Exact Triangle, through the (min,+)-product. -/
theorem claim_theorem_21b_apsp : Claim.Theorem_21b_apsp lightModel :=
  Theorem21b.apsp_of_minPlus _ claim_theorem_21b_minPlus claim_apspFromMinPlus

/-! ## A bound for Exact Triangle, plugged into Theorem 21 -/

/-- 3SUM in `O(n^a)` time for every `a > 2 − δ/2`. -/
theorem threeSum_of_uniform {δ : ℝ} {e : ℕ} (hδ : δ ≤ 1)
    (hu : Claim.ExactTriangleUniform lightModel δ e) {a : ℝ} (ha : 2 - δ / 2 < a) :
    SolvedInTime EndStatement.ThreeSum a 0 :=
  FromClaims.solvedInTime_of_claim realized_threeSum
    ((threeSum_of_uniform_theorem_21a _ e hδ hu claim_theorem_21a).mono
      fun _ hf => hf.upperBigOPow ha)

/-- The (min,+)-product in `O(n^{3−δ/3} (log n)^{O(1)})` time. -/
theorem minPlus_polylog_of_uniform {δ : ℝ} {e : ℕ} (hδ : δ ≤ 1)
    (hu : Claim.ExactTriangleUniform lightModel δ e) :
    SolvedInPolylogTime EndStatement.MinPlusProduct (3 - δ / 3) :=
  FromClaims.solvedInPolylogTime_of_claim realized_minPlusProduct
    (minPlus_of_uniform_theorem_21b _ e hδ hu claim_theorem_21b_minPlus)

/-- APSP in `O(n^{3−δ/3} (log n)^{O(1)})` time. -/
theorem apsp_polylog_of_uniform {δ : ℝ} {e : ℕ} (hδ : δ ≤ 1)
    (hu : Claim.ExactTriangleUniform lightModel δ e) :
    SolvedInPolylogTime EndStatement.APSP (3 - δ / 3) :=
  FromClaims.solvedInPolylogTime_of_claim realized_apsp
    (apsp_of_uniform_theorem_21b _ e hδ hu claim_theorem_21b_apsp)

end Light.Sec3

namespace ThreeSumApsp

/-- **Theorem 22**, on the word RAM: the bounds using Theorem 5. -/
theorem wordRam_theorem_22_first : Items.Theorem_22_first := by
  have hu := Light.Sec3.claim_exactTriangleUniform_usingTheorem5
  have hminPlus := Light.Sec3.minPlus_polylog_of_uniform (by norm_num) hu
  have hapsp := Light.Sec3.apsp_polylog_of_uniform (by norm_num) hu
  rw [show (3 : ℝ) - 1 / 648 / 3 = 3 - 1 / 1944 by norm_num] at hminPlus hapsp
  exact ⟨Light.Sec3.threeSum_of_uniform (by norm_num) hu (by norm_num), hminPlus, hapsp,
    hminPlus.solvedInTime (by norm_num), hapsp.solvedInTime (by norm_num)⟩

/-- **Theorem 22**, on the word RAM: the bounds using Corollary 26. -/
theorem wordRam_theorem_22_second : Items.Theorem_22_second :=
  have hu := Light.Sec3.claim_exactTriangleUniform_usingCorollary26
  have hminPlus := Light.Sec3.minPlus_polylog_of_uniform (by norm_num) hu
  have hapsp := Light.Sec3.apsp_polylog_of_uniform (by norm_num) hu
  ⟨Light.Sec3.threeSum_of_uniform (by norm_num) hu (by norm_num), hminPlus, hapsp,
    hminPlus.solvedInTime (by norm_num), hapsp.solvedInTime (by norm_num)⟩

/-- The bound for 3SUM using Corollary 26. -/
theorem WordRam.Items.Theorem_22_second.threeSum (h : Items.Theorem_22_second) :
    SolvedInTime EndStatement.ThreeSum 1.9992 0 :=
  h.1

/-- The bound for the (min,+)-product using Corollary 26. -/
theorem WordRam.Items.Theorem_22_second.minPlus (h : Items.Theorem_22_second) :
    SolvedInTime EndStatement.MinPlusProduct 2.99942 0 :=
  h.2.2.2.1

/-- The bound for APSP using Corollary 26. -/
theorem WordRam.Items.Theorem_22_second.apsp (h : Items.Theorem_22_second) :
    SolvedInTime EndStatement.APSP 2.99942 0 :=
  h.2.2.2.2

/-- Theorem 22, on the word RAM, with `(log n)^{O(1)}` in place of `n^{o(1)}`: 3SUM in
`O(n^{2−1/1296} (log n)^{O(1)})` and in `O(n^{2−ε'/2} (log n)^{O(1)})` time.

NOTE.  Theorem 22 has `n^{o(1)}` here.  The programs give `(log n)^{O(1)}`, and the printed form
follows (`wordRam_theorem_22_threeSum`). -/
theorem Theorem22.threeSum_polylog :
    SolvedInPolylogTime EndStatement.ThreeSum (2 - 1 / 1296) ∧
      SolvedInPolylogTime EndStatement.ThreeSum (2 - 0.00175 / 2) := by
  have hfirst := Light.Sec3.threeSum_solvedInPolylogTime (by norm_num)
    Light.Sec3.claim_exactTriangleUniform_usingTheorem5
  rw [show (2 : ℝ) - 1 / 648 / 2 = 2 - 1 / 1296 by norm_num] at hfirst
  exact ⟨hfirst, Light.Sec3.threeSum_solvedInPolylogTime (by norm_num)
    Light.Sec3.claim_exactTriangleUniform_usingCorollary26⟩

/-- **Theorem 22**, on the word RAM: 3SUM in `n^{2−1/1296+o(1)}` and in `n^{2−ε'/2+o(1)}`
time. -/
theorem wordRam_theorem_22_threeSum : Items.Theorem_22_threeSum :=
  ⟨Theorem22.threeSum_polylog.1.solvedInLittleOTime,
    Theorem22.threeSum_polylog.2.solvedInLittleOTime⟩

end ThreeSumApsp

end
end

/-! ### merged from `Submission.ThreeSumApsp.AllEdges.Chain` -/

section

/-!
# APSP from all-edges Exact Triangle

All pairs from all-edges Exact Triangle (`isHost_pa`), the (min,+)-product from all pairs
(`isHost_mp`), APSP by repeated squaring (`claim_apspFromMinPlus`).  From a time
`K s^{3−δ} (log s + 1)^e (1 + log u)²` for all-edges Exact Triangle this gives APSP in
`O(n^{3−δ} (log n)^{O(1)})` time on the word RAM (`apsp_polylog_of_aeUniform`): the whole saving
`δ` is kept.
-/

@[expose] public section

namespace Light.Sec3

open ThreeSumApsp ThreeSumApsp.WordRam

/-- **All pairs from all-edges Exact Triangle**, in time `O(T(n, 6u) log u)`. -/
theorem pairs_solvedIn {T : ℕ → ℝ → ℝ} (hT : SolvedIn aeTask T)
    (hsq : ∀ (n : ℕ) (u : ℝ), 1 ≤ n → (n : ℝ) ^ 2 ≤ T n u) :
    SolvedIn pairsTask fun n u => 6000 * (T n (6 * u) * logU u) := by
  refine isHost_pa.solvedIn hT fun Tn hTn n U u hn hU hu => ?_
  have h6 : (Tn n (6 * U) : ℝ) ≤ T n (6 * u) :=
    hTn n (6 * U) (6 * u) hn (by omega) (by push_cast; linarith)
  have hL := ntLevels_le hU hu
  have hX := hsq n (6 * u) hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog := log_two_le_logU u
  have hl2 : (0.69 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have hL0 : (0 : ℝ) ≤ ntLevels U := Nat.cast_nonneg _
  set X := T n (6 * u)
  set lg := logU u
  have hnn : (n : ℝ) * n ≤ X := by nlinarith
  have hX1 : 1 ≤ X := by nlinarith
  simp only [paTime]
  push_cast
  -- `250 n² + 400 ≤ 650 X ≤ 943 X lg` and `L (250 n² + 200 + 2 Tn) ≤ 10 lg · 452 X`
  have h1 : (250 * ((n : ℝ) * n) + 400) ≤ 943 * (X * lg) := by nlinarith
  have h2 : (ntLevels U : ℝ) * (250 * ((n : ℝ) * n) + 200 + 2 * (Tn n (6 * U) : ℝ)) ≤
      (10 * lg) * (452 * X) :=
    mul_le_mul hL (by nlinarith) (by positivity) (by linarith)
  nlinarith

/-- **The (min,+)-product from all-edges Exact Triangle**, in time `O(T(n, 36u) log² u)`. -/
theorem mp_solvedIn {T : ℕ → ℝ → ℝ} (hT : SolvedIn aeTask T)
    (hsq : ∀ (n : ℕ) (u : ℝ), 1 ≤ n → (n : ℝ) ^ 2 ≤ T n u) :
    ∃ C : ℝ, 0 ≤ C ∧ SolvedIn mpTask fun n u =>
      C * (6000 * (T n (6 * (6 * u)) * logU (6 * u)) * logU u) := by
  obtain ⟨C₃, hC₃, hmp⟩ := MinPlusFromNeg.mpTime_dominated
  refine ⟨C₃, hC₃, isHost_mp.solvedIn (pairs_solvedIn hT hsq) fun Tn hTn n U u hn hU hu =>
    hmp ⟨_, Tn, n, U, u⟩ ⟨⟨hTn, hn, hU, hu⟩, fun u' => ?_⟩⟩
  have hX := hsq n (6 * u') hn
  have hlog := log_two_le_logU u'
  have hl2 : (0.69 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  nlinarith [sq_nonneg (n : ℝ)]

/-- `(⌈log₂ n⌉ + 1) = O(log n)`, as an eventual bound. -/
private theorem isPowPolylog_clog : IsPowPolylog (fun n : ℕ => (Nat.clog 2 n : ℝ) + 1) 0 := by
  obtain ⟨C, hC, h⟩ := dominated_clog_add_one_log 2
  refine (isPowPolylog_log.const_mul C).mono_left_of_nonneg
    (.of_forall fun n => by positivity) ?_
  filter_upwards [Filter.eventually_ge_atTop 2] with n hn
  have := h n hn
  have hlog : 0 ≤ Real.log n := Real.log_natCast_nonneg n
  exact this

/-- **APSP from all-edges Exact Triangle**: with exponent `3 − δ` for all-edges Exact Triangle,
APSP takes `O(n^{3−δ} (log n)^{O(1)})` time on the word RAM. -/
theorem apsp_polylog_of_aeUniform {δ : ℝ} {e : ℕ} (hδ : δ ≤ 1)
    (hu : Claim.ExactTriangleUniform aeModel δ e) :
    SolvedInPolylogTime EndStatement.APSP (3 - δ) := by
  obtain ⟨K, hK, hex⟩ := hu
  have hgood := goodTime_uniformTime e hK hδ
  have hsq : ∀ (n : ℕ) (u : ℝ), 1 ≤ n → (n : ℝ) ^ 2 ≤ uniformTime K δ e n u := fun n u hn =>
    (le_mul_of_one_le_right (by positivity) (one_le_one_add_logU u)).trans (hgood.1 n u hn)
  obtain ⟨C, hC, hmp⟩ := mp_solvedIn hex hsq
  obtain ⟨ca, C₀, hca, hap⟩ := claim_apspFromMinPlus
  refine FromClaims.solvedInPolylogTime_of_claim realized_apsp fun κ hκ => ⟨_, hap _ hmp, ?_⟩
  -- every factor is of a known class along `u = n^κ`
  have hκ1 : (0 : ℝ) ≤ κ + 1 := by linarith
  have hmag : ∀ c : ℝ, 1 ≤ c → IsPowPolylog (fun n : ℕ => logU (c * (n : ℝ) ^ (κ + 1))) 0 :=
    fun c hc => isPowPolylog_logU_mul_rpow hc hκ1
  have huT : ∀ c : ℝ, 1 ≤ c →
      IsPowPolylog (fun n : ℕ => uniformTime K δ e n (c * (n : ℝ) ^ (κ + 1))) (3 - δ) :=
    fun c hc => (((isPowPolylog_rpow_mul_log_add_one_pow (3 - δ) e).mul
      (((isPowPolylog_const 1).add (hmag c hc)).pow 2)).const_mul K).mono
        (le_of_eq (by push_cast; ring))
  have h36 : (1 : ℝ) ≤ 6 * (6 * ca) := by linarith
  have h6 : (1 : ℝ) ≤ 6 * ca := by linarith
  have hprod : IsPowPolylog (fun n : ℕ => C * (6000 * (uniformTime K δ e n
      (6 * (6 * ca) * (n : ℝ) ^ (κ + 1)) * logU (6 * ca * (n : ℝ) ^ (κ + 1))) *
        logU (ca * (n : ℝ) ^ (κ + 1)))) (3 - δ) :=
    ((((huT _ h36).mul (hmag _ h6)).const_mul 6000).mul (hmag _ hca)).const_mul C |>.mono
      (le_of_eq (by ring))
  have hwrite : IsPowPolylog (fun n : ℕ => C₀ * ((n : ℝ) ^ 2 *
      (1 + logU (ca * (n : ℝ) ^ (κ + 1))))) (3 - δ) :=
    (((isBigOPow_natCast_pow 2).isPowPolylog.mul ((isPowPolylog_const 1).add (hmag _ hca))).const_mul
      C₀).mono (by push_cast; linarith)
  have htotal := (isPowPolylog_clog.mul (hprod.add hwrite)).mono (b := 3 - δ) (by linarith)
  refine htotal.upperPowPolylog.mono_left (Filter.eventually_atTop.2 ⟨1, fun n hn => le_of_eq ?_⟩)
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hpow : (n : ℝ) * (n : ℝ) ^ κ = (n : ℝ) ^ (κ + 1) := by
    rw [Real.rpow_add_one hn0.ne', mul_comm]
  simp only [← mul_assoc, hpow]

end Light.Sec3

end
end

/-! ### merged from `Submission.ThreeSumApsp.Filter2.Chain` -/

section

/-!
# APSP from all-edges Exact Triangle, for an arbitrary time bound

`apsp_of_ae` generalizes `Light.Sec3.apsp_polylog_of_aeUniform`: from a solver of all-edges Exact
Triangle in time `T`, whose growth along `u = c n^{κ+1}` is `O(n^a (log n)^{O(1)})`, APSP takes
`O(n^a (log n)^{O(1)})` time on the word RAM.  `apsp_solvedInTime_299556071322466` is the final step to
the end statement with exponent `2.9955607132246595`.
-/

@[expose] public section

namespace Light.Filter2

open ThreeSumApsp ThreeSumApsp.WordRam Light.Sec3

/-- `(⌈log₂ n⌉ + 1) = O(log n)`, as an eventual bound. -/
private theorem isPowPolylog_clog' : IsPowPolylog (fun n : ℕ => (Nat.clog 2 n : ℝ) + 1) 0 := by
  obtain ⟨C, hC, h⟩ := dominated_clog_add_one_log 2
  refine (isPowPolylog_log.const_mul C).mono_left_of_nonneg
    (.of_forall fun n => by positivity) ?_
  filter_upwards [Filter.eventually_ge_atTop 2] with n hn
  exact h n hn

/-- An eventual bound `0 ≤ f n ≤ C n^a` gives `f = Õ(n^a)`. -/
theorem isPowPolylog_of_eventually_le {f : ℕ → ℝ} {a C : ℝ}
    (h : ∀ᶠ n : ℕ in Filter.atTop, 0 ≤ f n ∧ f n ≤ C * (n : ℝ) ^ a) : IsPowPolylog f a :=
  ((isPowPolylog_rpow a).const_mul C).mono_left_of_nonneg (h.mono fun _ h => h.1)
    (h.mono fun _ h => h.2)

/-- **APSP from all-edges Exact Triangle in time `T`**: if `T n u ≥ n²` and `T` grows like
`n^a (log n)^{O(1)}` along `u = c n^{κ+1}` (for all `c ≥ 1`, `κ ≥ 0`), with `a ≥ 2`, then APSP takes
`O(n^a (log n)^{O(1)})` time on the word RAM. -/
theorem apsp_of_ae {T : ℕ → ℝ → ℝ} {a : ℝ} (ha : 2 ≤ a) (hT : SolvedIn aeTask T)
    (hsq : ∀ (n : ℕ) (u : ℝ), 1 ≤ n → (n : ℝ) ^ 2 ≤ T n u)
    (hgrow : ∀ c κ : ℝ, 1 ≤ c → 0 ≤ κ →
      IsPowPolylog (fun n : ℕ => T n (c * (n : ℝ) ^ (κ + 1))) a) :
    SolvedInPolylogTime EndStatement.APSP a := by
  obtain ⟨C, hC, hmp⟩ := mp_solvedIn hT hsq
  obtain ⟨ca, C₀, hca, hap⟩ := claim_apspFromMinPlus
  refine FromClaims.solvedInPolylogTime_of_claim realized_apsp fun κ hκ => ⟨_, hap _ hmp, ?_⟩
  have hκ1 : (0 : ℝ) ≤ κ + 1 := by linarith
  have hmag : ∀ c : ℝ, 1 ≤ c → IsPowPolylog (fun n : ℕ => logU (c * (n : ℝ) ^ (κ + 1))) 0 :=
    fun c hc => isPowPolylog_logU_mul_rpow hc hκ1
  have h36 : (1 : ℝ) ≤ 6 * (6 * ca) := by linarith
  have h6 : (1 : ℝ) ≤ 6 * ca := by linarith
  have hprod : IsPowPolylog (fun n : ℕ => C * (6000 * (T n
      (6 * (6 * ca) * (n : ℝ) ^ (κ + 1)) * logU (6 * ca * (n : ℝ) ^ (κ + 1))) *
        logU (ca * (n : ℝ) ^ (κ + 1)))) a :=
    ((((hgrow _ κ h36 hκ).mul (hmag _ h6)).const_mul 6000).mul (hmag _ hca)).const_mul C |>.mono
      (le_of_eq (by ring))
  have hwrite : IsPowPolylog (fun n : ℕ => C₀ * ((n : ℝ) ^ 2 *
      (1 + logU (ca * (n : ℝ) ^ (κ + 1))))) a :=
    (((isBigOPow_natCast_pow 2).isPowPolylog.mul ((isPowPolylog_const 1).add (hmag _ hca))).const_mul
      C₀).mono (by push_cast; linarith)
  have htotal := (isPowPolylog_clog'.mul (hprod.add hwrite)).mono (b := a) (by linarith)
  refine htotal.upperPowPolylog.mono_left (Filter.eventually_atTop.2 ⟨1, fun n hn => le_of_eq ?_⟩)
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hpow : (n : ℝ) * (n : ℝ) ^ κ = (n : ℝ) ^ (κ + 1) := by
    rw [Real.rpow_add_one hn0.ne', mul_comm]
  simp only [← mul_assoc, hpow]

/-- **The final step**: APSP in `O(n^a (log n)^{O(1)})` with `a < 2.9955607132246595` is APSP in
`O(n^{2.9955607132246595})`. -/
theorem apsp_solvedInTime_299556071322466 {a : ℝ} (h : SolvedInPolylogTime EndStatement.APSP a)
    (ha : a < 2.9955607132246595) : EndStatement.APSP.SolvedInTime (2.9955607132246595 : ℚ) :=
  (h.solvedInTime (a' := ((2.9955607132246595 : ℚ) : ℝ)) (by push_cast; linarith)).endStatement rfl
    (by norm_num)

/-- The two steps together. -/
theorem apsp_299556071322466_of_ae {T : ℕ → ℝ → ℝ} {a : ℝ} (ha : 2 ≤ a) (ha' : a < 2.9955607132246595)
    (hT : SolvedIn aeTask T) (hsq : ∀ (n : ℕ) (u : ℝ), 1 ≤ n → (n : ℝ) ^ 2 ≤ T n u)
    (hgrow : ∀ c κ : ℝ, 1 ≤ c → 0 ≤ κ →
      IsPowPolylog (fun n : ℕ => T n (c * (n : ℝ) ^ (κ + 1))) a) :
    EndStatement.APSP.SolvedInTime (2.9955607132246595 : ℚ) :=
  apsp_solvedInTime_299556071322466 (apsp_of_ae ha hT hsq hgrow) ha'

end Light.Filter2

end
end

-- ported by pkg/scripts/port.py

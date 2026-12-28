module

public import Submission.M20
public import Submission.M39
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
1.
2.
3.
   - Order reduction `w' ≤ w` with reduced solution count `I_{w'}` and exact full-order lifting
     via unique complement lookup (`liftCandidates_eq_srListSols`).
     (2)).
4.
   - Exact row-splitting partition theorem (`rowSplit_partition_solutions`, zero pair duplication).
   - Soundness and completeness of one inductive layer combining `finite_summation_gate_sub`
     (`ModSrCoreMath`) + `twoMark_singleton_exact` / `twoMark_recovery_complete`
     (`ModSrRecoveryMath`) + `liftCandidates_eq_srListSols`.
     (1)).
-/

namespace APSPResearch.Modular.SharedRows

open scoped BigOperators

/-- A solution tuple `(v, i, d, j, l)` to a symmetric list instance over `ZMod (2 ^ w)`. -/
@[ext]
structure SrSol (numR numI numJ w : ℕ) where
  v : Fin numR
  i : Fin numI
  d : ZMod (2 ^ w)
  j : Fin numJ
  l : ZMod (2 ^ w)
deriving DecidableEq

instance instNeZeroPowTwo (w : ℕ) : NeZero (2 ^ w) := ⟨Nat.ne_of_gt (Nat.pow_pos (by norm_num))⟩

instance instFintypeSrSol (numR numI numJ w : ℕ) : Fintype (SrSol numR numI numJ w) :=
  Fintype.ofEquiv (Fin numR × Fin numI × ZMod (2 ^ w) × Fin numJ × ZMod (2 ^ w))
    { toFun := fun ⟨v, i, d, j, l⟩ => ⟨v, i, d, j, l⟩
      invFun := fun ⟨v, i, d, j, l⟩ => ⟨v, i, d, j, l⟩
      left_inv := fun ⟨_, _, _, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _, _, _⟩ => rfl }

structure SrListInst (numR numI numJ w : ℕ) where
  T : Fin numI → Fin numJ → ZMod (2 ^ w)
  E : Fin numR → Fin numI → Finset (ZMod (2 ^ w))
  L : Fin numR → Fin numJ → Finset (ZMod (2 ^ w))
  capA : ℕ
  capB : ℕ
  hcapA : ∀ v : Fin numR, ∑ i : Fin numI, (E v i).card ≤ capA
  hcapB : ∀ v : Fin numR, ∑ j : Fin numJ, (L v j).card ≤ capB

/-- Exact finite set of all distinct solutions `(v, i, d, j, l)` with `d ∈ E(v, i)`,
`l ∈ L(v, j)`, and `d + l = T i j`. -/
def srListSols {numR numI numJ w : ℕ} (inst : SrListInst numR numI numJ w) :
    Finset (SrSol numR numI numJ w) :=
  Finset.univ.filter fun s =>
    s.d ∈ inst.E s.v s.i ∧ s.l ∈ inst.L s.v s.j ∧ s.d + s.l = inst.T s.i s.j

@[simp]
lemma mem_srListSols {numR numI numJ w : ℕ} (inst : SrListInst numR numI numJ w)
    (s : SrSol numR numI numJ w) :
    s ∈ srListSols inst ↔
      s.d ∈ inst.E s.v s.i ∧ s.l ∈ inst.L s.v s.j ∧ s.d + s.l = inst.T s.i s.j := by
  simp [srListSols]

/-- Swap the two sides of a solution `(v, i, d, j, l) ↦ (v, j, l, i, d)`. -/
def SrSol.swap {numR numI numJ w : ℕ} (s : SrSol numR numI numJ w) :
    SrSol numR numJ numI w :=
  ⟨s.v, s.j, s.l, s.i, s.d⟩

@[simp]
lemma SrSol.swap_swap {numR numI numJ w : ℕ} (s : SrSol numR numI numJ w) :
    s.swap.swap = s := by
  cases s; rfl

lemma SrSol.swap_injective {numR numI numJ w : ℕ} :
    Function.Injective (@SrSol.swap numR numI numJ w) :=
  Function.LeftInverse.injective SrSol.swap_swap

def SrListInst.swap {numR numI numJ w : ℕ} (inst : SrListInst numR numI numJ w) :
    SrListInst numR numJ numI w where
  T := fun j i => inst.T i j
  E := inst.L
  L := inst.E
  capA := inst.capB
  capB := inst.capA
  hcapA := inst.hcapB
  hcapB := inst.hcapA

@[simp]
lemma SrListInst.swap_swap {numR numI numJ w : ℕ} (inst : SrListInst numR numI numJ w) :
    inst.swap.swap = inst := by
  cases inst; rfl

theorem mem_srListSols_swap {numR numI numJ w : ℕ} (inst : SrListInst numR numI numJ w)
    (s : SrSol numR numI numJ w) :
    s.swap ∈ srListSols inst.swap ↔ s ∈ srListSols inst := by
  simp only [mem_srListSols, SrListInst.swap, SrSol.swap, add_comm]
  tauto



def SrListInst.ofRoot {n w : ℕ}
    (Z X Y : Fin n → Fin n → ZMod (2 ^ w))
    (reqMask : Fin n → Fin n → Bool) (enMask : Fin n → Fin n → Bool) :
    SrListInst n n n w where
  T := fun i j => Y j i
  E := fun v i => if reqMask v i then {Z v i} else ∅
  L := fun v j => if enMask v j then {-X v j} else ∅
  capA := n
  capB := n
  hcapA := fun v => by
    calc ∑ i : Fin n, (if reqMask v i then ({Z v i} : Finset (ZMod (2 ^ w))) else ∅).card
        ≤ ∑ _i : Fin n, 1 := Finset.sum_le_sum fun i _ => by split_ifs <;> simp
      _ = n := by simp
  hcapB := fun v => by
    calc ∑ j : Fin n, (if enMask v j then ({-X v j} : Finset (ZMod (2 ^ w))) else ∅).card
        ≤ ∑ _j : Fin n, 1 := Finset.sum_le_sum fun j _ => by split_ifs <;> simp
      _ = n := by simp

theorem mem_srListSols_ofRoot {n w : ℕ}
    (Z X Y : Fin n → Fin n → ZMod (2 ^ w))
    (reqMask enMask : Fin n → Fin n → Bool) (s : SrSol n n n w) :
    s ∈ srListSols (SrListInst.ofRoot Z X Y reqMask enMask) ↔
      reqMask s.v s.i = true ∧ s.d = Z s.v s.i ∧
      enMask s.v s.j = true ∧ s.l = -X s.v s.j ∧
      X s.v s.j + Y s.j s.i = Z s.v s.i := by
  simp only [mem_srListSols, SrListInst.ofRoot]
  cases hreq : reqMask s.v s.i <;> cases hen : enMask s.v s.j <;> simp only [↓reduceIte,
    Bool.false_eq_true, Finset.notMem_empty, Finset.mem_singleton, false_and, true_and]
  constructor
  · rintro ⟨hd, hl, hsum⟩
    refine ⟨hd, hl, ?_⟩
    rw [hd, hl] at hsum
    rw [← hsum]; ring
  · rintro ⟨hd, hl, hsum⟩
    refine ⟨hd, hl, ?_⟩
    rw [hd, hl, ← hsum]; ring








/-- Canonical ring homomorphism reducing `ZMod (2 ^ w)` to `ZMod (2 ^ w')` for `w' ≤ w`. -/
def reduceMod {w' w : ℕ} (hw : w' ≤ w) : ZMod (2 ^ w) →+* ZMod (2 ^ w') :=
  ZMod.castHom (Nat.pow_dvd_pow 2 hw) (ZMod (2 ^ w'))

def reducedSolCount {numR numI numJ w' w : ℕ} (inst : SrListInst numR numI numJ w)
    (hw : w' ≤ w) : ℕ :=
  (Finset.univ.filter fun s : SrSol numR numI numJ w =>
    s.d ∈ inst.E s.v s.i ∧ s.l ∈ inst.L s.v s.j ∧
    reduceMod hw s.d + reduceMod hw s.l = reduceMod hw (inst.T s.i s.j)).card


/-- Reduced-order list instance at `w' ≤ w` with distinct reduced residues and preserved caps. -/
def SrListInst.reduce {numR numI numJ w' w : ℕ} (inst : SrListInst numR numI numJ w)
    (hw : w' ≤ w) : SrListInst numR numI numJ w' where
  T := fun i j => reduceMod hw (inst.T i j)
  E := fun v i => (inst.E v i).image (reduceMod hw)
  L := fun v j => (inst.L v j).image (reduceMod hw)
  capA := inst.capA
  capB := inst.capB
  hcapA := fun v => le_trans (Finset.sum_le_sum fun _i _ => Finset.card_image_le) (inst.hcapA v)
  hcapB := fun v => le_trans (Finset.sum_le_sum fun _j _ => Finset.card_image_le) (inst.hcapB v)





















end APSPResearch.Modular.SharedRows

end
end

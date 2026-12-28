module

public import Submission.M119
import all Submission.M119
public import Submission.M13
public import Submission.M163
import all Submission.M163
public import Submission.M207
public import Submission.M353
public import Submission.M374
public meta import Submission.M8
set_option autoImplicit true
set_option maxHeartbeats 800000


section

set_option lincert true
set_option omega.gen true
set_option omegadecide true
set_option ringshrink true
@[expose] public section
namespace APSPResearch.Modular.SharedRows
section
variable {f : Fin 6} {grouped : Bool} {a0 a1 : Sr2HighAnchor}
end
/-- **Family 5 (grouped)**: an OK schedule tree. -/
theorem sr2fs_tree_fam5_done : stub_pi% @sr2fs_tree_fam5.stmt :=
  sr2fth_famTreeOK (sr2fth_root5 sr2cb_bridge_done) sr2cb_bridge_done sr2fth_num5 (by norm_num) (Kb := 8)
    (by decide +kernel) (by unfold Sr2fthCross; decide +kernel)
/-- **Family 6 (individual)**: an OK schedule tree. -/
theorem sr2fs_tree_fam6_done : stub_pi% @sr2fs_tree_fam6.stmt :=
  sr2fth_famTreeOK (sr2fth_root6 sr2cb_bridge_done) sr2cb_bridge_done sr2fth_num6 (by norm_num) (Kb := 7)
    (by decide +kernel) (by unfold Sr2fthCross; decide +kernel)
end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section
namespace APSPResearch.Modular.SharedRows
theorem sr2ftf1_H : Sr2ftTurnFam 0 sr2ftf1Pw sr2ftf1Br sr2ftf1Inner srCert2Fam1A0 srCert2Fam1A1 :=
  sr2ftt_turnFam sr2cb_bridge_done sr2ftf1_kind
theorem sr2ftf1_segH (j : ℕ) (hj : j < 3) :
    Sr2fttSegH sr2ftf1Pw sr2ftf1Inner srCert2Fam1A0 srCert2Fam1A1 (sr2ftf1Sg srCert2Fam1A0 j)
      (sr2ftf1Sg srCert2Fam1A1 j) :=
  sr2ftt_segH sr2ftf1_kind sr2ftf1_H hj
/-- Segment 0 (masked). -/
theorem sr2ftf1_MH : Sr2ftsgMH sr2ftf1Pw sr2ftf1Inner srCert2Fam1A0 srCert2Fam1A1
    (sr2ftf1Sg srCert2Fam1A0 0) (sr2ftf1Sg srCert2Fam1A1 0) sr2ftf1MW where
  seg := sr2ftf1_segH 0 (by norm_num)
  term := rfl
  words := fun j => by fin_cases j <;> rfl
  cross := by decide +kernel
  F := by decide +kernel
  cross0 := by decide +kernel
  cross1 := by decide +kernel
  F0 := by decide +kernel
  F1 := by decide +kernel
/-- Segment 1 (visible). -/
theorem sr2ftf1_VH : Sr2ftvsH sr2ftf1Pw sr2ftf1Inner srCert2Fam1A0 srCert2Fam1A1
    (sr2ftf1Sg srCert2Fam1A0 1) (sr2ftf1Sg srCert2Fam1A1 1) sr2ftf1VW where
  seg := sr2ftf1_segH 1 (by norm_num)
  term := rfl
  words := fun j => by fin_cases j <;> rfl
  cross := by decide +kernel
  F := by decide +kernel
  cross0 := by decide +kernel
  cross1 := by decide +kernel
  F0 := by decide +kernel
  F1 := by decide +kernel
/-- **Family 1**: an OK schedule tree, given an OK tree of the fixed segment 2. -/
theorem sr2ftf1_of_fix (hfix : ∃ T : Sr2SchedTree,
    T.spec = sr2fttSegSpec sr2ftf1Pw sr2ftf1Inner srCert2Fam1A0 srCert2Fam1A1
      (sr2ftf1Sg srCert2Fam1A0 2) (sr2ftf1Sg srCert2Fam1A1 2) ∧ T.OK) : Sr2FamTreeOK 0 := by
  obtain ⟨TF, hTF, hTFok⟩ := hfix
  refine sr2ftr_famTreeOK sr2cb_bridge_done sr2ftf1_kind sr2ftf1_H (n := 3) rfl (by decide +kernel)
    ![sr2ftmdTree (sr2fttSegDom srCert2Fam1A0 srCert2Fam1A1 (sr2ftf1Sg srCert2Fam1A0 0)
        (sr2ftf1Sg srCert2Fam1A1 0))
        (sr2fttSegL sr2ftf1Pw sr2ftf1Inner srCert2Fam1A0 srCert2Fam1A1 (sr2ftf1Sg srCert2Fam1A0 0)
          (sr2ftf1Sg srCert2Fam1A1 0))
        (sr2ftsgMD sr2ftf1Pw sr2ftf1Inner srCert2Fam1A0 srCert2Fam1A1 (sr2ftf1Sg srCert2Fam1A0 0)
          (sr2ftf1Sg srCert2Fam1A1 0) sr2ftf1MW) 2,
      sr2ftmdTree (sr2fttSegDom srCert2Fam1A0 srCert2Fam1A1 (sr2ftf1Sg srCert2Fam1A0 1)
        (sr2ftf1Sg srCert2Fam1A1 1))
        (sr2fttSegL sr2ftf1Pw sr2ftf1Inner srCert2Fam1A0 srCert2Fam1A1 (sr2ftf1Sg srCert2Fam1A0 1)
          (sr2ftf1Sg srCert2Fam1A1 1))
        (sr2ftvsD sr2ftf1Pw sr2ftf1Inner srCert2Fam1A0 srCert2Fam1A1 (sr2ftf1Sg srCert2Fam1A0 1)
          (sr2ftf1Sg srCert2Fam1A1 1) sr2ftf1VW) 2,
      TF] fun j => ?_
  fin_cases j
  · exact ⟨rfl, sr2ftf1_MH.treeOK sr2cb_bridge_done⟩
  · exact ⟨rfl, sr2ftf1_VH.treeOK sr2cb_bridge_done⟩
  · exact ⟨hTF, hTFok⟩
/-- Segment 2 (fixed). -/
theorem sr2ftf1_FH : Sr2ftfxH sr2ftf1Pw sr2ftf1Inner srCert2Fam1A0 srCert2Fam1A1
    (sr2ftf1Sg srCert2Fam1A0 2) (sr2ftf1Sg srCert2Fam1A1 2) sr2ftf1FW where
  seg := sr2ftf1_segH 2 (by norm_num)
  term := rfl
  words := fun j => by fin_cases j <;> rfl
  cross := by decide +kernel
  F := by decide +kernel
  crossG := by decide +kernel
  crossM := by decide +kernel
  crossT := by decide +kernel
  FG := by decide +kernel
  FM := by decide +kernel
  FT := by decide +kernel
/-- **Family 1 (turn)**: an OK schedule tree. -/
theorem sr2fs_tree_fam1_done : stub_pi% @sr2fs_tree_fam1.stmt :=
  sr2ftf1_of_fix ⟨_, rfl, sr2ftf1_FH.treeOK sr2cb_bridge_done⟩
end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section
namespace APSPResearch.Modular.SharedRows
theorem sr2ftf2_H : Sr2ftTurnFam 1 sr2ftf2Pw sr2ftf2Br sr2ftf2Inner srCert2Fam2A0 srCert2Fam2A1 :=
  sr2ftt_turnFam sr2cb_bridge_done sr2ftf2_kind
theorem sr2ftf2_segH (j : ℕ) (hj : j < 3) :
    Sr2fttSegH sr2ftf2Pw sr2ftf2Inner srCert2Fam2A0 srCert2Fam2A1 (sr2ftf2Sg srCert2Fam2A0 j)
      (sr2ftf2Sg srCert2Fam2A1 j) :=
  sr2ftt_segH sr2ftf2_kind sr2ftf2_H hj
/-- Segment 0 (masked). -/
theorem sr2ftf2_MH : Sr2ftsgMH sr2ftf2Pw sr2ftf2Inner srCert2Fam2A0 srCert2Fam2A1
    (sr2ftf2Sg srCert2Fam2A0 0) (sr2ftf2Sg srCert2Fam2A1 0) sr2ftf2MW where
  seg := sr2ftf2_segH 0 (by norm_num)
  term := rfl
  words := fun j => by fin_cases j <;> rfl
  cross := by decide +kernel
  F := by decide +kernel
  cross0 := by decide +kernel
  cross1 := by decide +kernel
  F0 := by decide +kernel
  F1 := by decide +kernel
/-- Segment 1 (visible). -/
theorem sr2ftf2_VH : Sr2ftvsH sr2ftf2Pw sr2ftf2Inner srCert2Fam2A0 srCert2Fam2A1
    (sr2ftf2Sg srCert2Fam2A0 1) (sr2ftf2Sg srCert2Fam2A1 1) sr2ftf2VW where
  seg := sr2ftf2_segH 1 (by norm_num)
  term := rfl
  words := fun j => by fin_cases j <;> rfl
  cross := by decide +kernel
  F := by decide +kernel
  cross0 := by decide +kernel
  cross1 := by decide +kernel
  F0 := by decide +kernel
  F1 := by decide +kernel
/-- **Family 2**: an OK schedule tree, given an OK tree of the fixed segment 2. -/
theorem sr2ftf2_of_fix (hfix : ∃ T : Sr2SchedTree,
    T.spec = sr2fttSegSpec sr2ftf2Pw sr2ftf2Inner srCert2Fam2A0 srCert2Fam2A1
      (sr2ftf2Sg srCert2Fam2A0 2) (sr2ftf2Sg srCert2Fam2A1 2) ∧ T.OK) : Sr2FamTreeOK 1 := by
  obtain ⟨TF, hTF, hTFok⟩ := hfix
  refine sr2ftr_famTreeOK sr2cb_bridge_done sr2ftf2_kind sr2ftf2_H (n := 3) rfl (by decide +kernel)
    ![sr2ftmdTree (sr2fttSegDom srCert2Fam2A0 srCert2Fam2A1 (sr2ftf2Sg srCert2Fam2A0 0)
        (sr2ftf2Sg srCert2Fam2A1 0))
        (sr2fttSegL sr2ftf2Pw sr2ftf2Inner srCert2Fam2A0 srCert2Fam2A1 (sr2ftf2Sg srCert2Fam2A0 0)
          (sr2ftf2Sg srCert2Fam2A1 0))
        (sr2ftsgMD sr2ftf2Pw sr2ftf2Inner srCert2Fam2A0 srCert2Fam2A1 (sr2ftf2Sg srCert2Fam2A0 0)
          (sr2ftf2Sg srCert2Fam2A1 0) sr2ftf2MW) 2,
      sr2ftmdTree (sr2fttSegDom srCert2Fam2A0 srCert2Fam2A1 (sr2ftf2Sg srCert2Fam2A0 1)
        (sr2ftf2Sg srCert2Fam2A1 1))
        (sr2fttSegL sr2ftf2Pw sr2ftf2Inner srCert2Fam2A0 srCert2Fam2A1 (sr2ftf2Sg srCert2Fam2A0 1)
          (sr2ftf2Sg srCert2Fam2A1 1))
        (sr2ftvsD sr2ftf2Pw sr2ftf2Inner srCert2Fam2A0 srCert2Fam2A1 (sr2ftf2Sg srCert2Fam2A0 1)
          (sr2ftf2Sg srCert2Fam2A1 1) sr2ftf2VW) 2,
      TF] fun j => ?_
  fin_cases j
  · exact ⟨rfl, sr2ftf2_MH.treeOK sr2cb_bridge_done⟩
  · exact ⟨rfl, sr2ftf2_VH.treeOK sr2cb_bridge_done⟩
  · exact ⟨hTF, hTFok⟩
/-- Segment 2 (fixed). -/
theorem sr2ftf2_FH : Sr2ftfxH sr2ftf2Pw sr2ftf2Inner srCert2Fam2A0 srCert2Fam2A1
    (sr2ftf2Sg srCert2Fam2A0 2) (sr2ftf2Sg srCert2Fam2A1 2) sr2ftf2FW where
  seg := sr2ftf2_segH 2 (by norm_num)
  term := rfl
  words := fun j => by fin_cases j <;> rfl
  cross := by decide +kernel
  F := by decide +kernel
  crossG := by decide +kernel
  crossM := by decide +kernel
  crossT := by decide +kernel
  FG := by decide +kernel
  FM := by decide +kernel
  FT := by decide +kernel
/-- **Family 2 (turn)**: an OK schedule tree. -/
theorem sr2fs_tree_fam2_done : stub_pi% @sr2fs_tree_fam2.stmt :=
  sr2ftf2_of_fix ⟨_, rfl, sr2ftf2_FH.treeOK sr2cb_bridge_done⟩
end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section
namespace APSPResearch.Modular.SharedRows
theorem sr2ftf3_H : Sr2ftTurnFam 2 sr2ftf3Pw sr2ftf3Br sr2ftf3Inner srCert2Fam3A0 srCert2Fam3A1 :=
  sr2ftt_turnFam sr2cb_bridge_done sr2ftf3_kind
theorem sr2ftf3_segH (j : ℕ) (hj : j < 4) :
    Sr2fttSegH sr2ftf3Pw sr2ftf3Inner srCert2Fam3A0 srCert2Fam3A1 (sr2ftf3Sg srCert2Fam3A0 j)
      (sr2ftf3Sg srCert2Fam3A1 j) :=
  sr2ftt_segH sr2ftf3_kind sr2ftf3_H hj
/-- Segment 0 (masked). -/
theorem sr2ftf3_MH0 : Sr2ftsgMH sr2ftf3Pw sr2ftf3Inner srCert2Fam3A0 srCert2Fam3A1
    (sr2ftf3Sg srCert2Fam3A0 0) (sr2ftf3Sg srCert2Fam3A1 0) (sr2ftf3MW 0) where
  seg := sr2ftf3_segH 0 (by norm_num)
  term := rfl
  words := fun j => by fin_cases j <;> rfl
  cross := by decide +kernel
  F := by decide +kernel
  cross0 := by decide +kernel
  cross1 := by decide +kernel
  F0 := by decide +kernel
  F1 := by decide +kernel
/-- Segment 1 (masked). -/
theorem sr2ftf3_MH1 : Sr2ftsgMH sr2ftf3Pw sr2ftf3Inner srCert2Fam3A0 srCert2Fam3A1
    (sr2ftf3Sg srCert2Fam3A0 1) (sr2ftf3Sg srCert2Fam3A1 1) (sr2ftf3MW 1) where
  seg := sr2ftf3_segH 1 (by norm_num)
  term := rfl
  words := fun j => by fin_cases j <;> rfl
  cross := by decide +kernel
  F := by decide +kernel
  cross0 := by decide +kernel
  cross1 := by decide +kernel
  F0 := by decide +kernel
  F1 := by decide +kernel
/-- Segment 2 (visible). -/
theorem sr2ftf3_VH : Sr2ftvsH sr2ftf3Pw sr2ftf3Inner srCert2Fam3A0 srCert2Fam3A1
    (sr2ftf3Sg srCert2Fam3A0 2) (sr2ftf3Sg srCert2Fam3A1 2) sr2ftf3VW where
  seg := sr2ftf3_segH 2 (by norm_num)
  term := rfl
  words := fun j => by fin_cases j <;> rfl
  cross := by decide +kernel
  F := by decide +kernel
  cross0 := by decide +kernel
  cross1 := by decide +kernel
  F0 := by decide +kernel
  F1 := by decide +kernel
/-- **Family 3**: an OK schedule tree, given an OK tree of the fixed segment 3. -/
theorem sr2ftf3_of_fix (hfix : ∃ T : Sr2SchedTree,
    T.spec = sr2fttSegSpec sr2ftf3Pw sr2ftf3Inner srCert2Fam3A0 srCert2Fam3A1
      (sr2ftf3Sg srCert2Fam3A0 3) (sr2ftf3Sg srCert2Fam3A1 3) ∧ T.OK) : Sr2FamTreeOK 2 := by
  obtain ⟨TF, hTF, hTFok⟩ := hfix
  refine sr2ftr_famTreeOK sr2cb_bridge_done sr2ftf3_kind sr2ftf3_H (n := 4) rfl (by decide +kernel)
    ![sr2ftmdTree (sr2fttSegDom srCert2Fam3A0 srCert2Fam3A1 (sr2ftf3Sg srCert2Fam3A0 0)
        (sr2ftf3Sg srCert2Fam3A1 0))
        (sr2fttSegL sr2ftf3Pw sr2ftf3Inner srCert2Fam3A0 srCert2Fam3A1 (sr2ftf3Sg srCert2Fam3A0 0)
          (sr2ftf3Sg srCert2Fam3A1 0))
        (sr2ftsgMD sr2ftf3Pw sr2ftf3Inner srCert2Fam3A0 srCert2Fam3A1 (sr2ftf3Sg srCert2Fam3A0 0)
          (sr2ftf3Sg srCert2Fam3A1 0) (sr2ftf3MW 0)) 2,
      sr2ftmdTree (sr2fttSegDom srCert2Fam3A0 srCert2Fam3A1 (sr2ftf3Sg srCert2Fam3A0 1)
        (sr2ftf3Sg srCert2Fam3A1 1))
        (sr2fttSegL sr2ftf3Pw sr2ftf3Inner srCert2Fam3A0 srCert2Fam3A1 (sr2ftf3Sg srCert2Fam3A0 1)
          (sr2ftf3Sg srCert2Fam3A1 1))
        (sr2ftsgMD sr2ftf3Pw sr2ftf3Inner srCert2Fam3A0 srCert2Fam3A1 (sr2ftf3Sg srCert2Fam3A0 1)
          (sr2ftf3Sg srCert2Fam3A1 1) (sr2ftf3MW 1)) 2,
      sr2ftmdTree (sr2fttSegDom srCert2Fam3A0 srCert2Fam3A1 (sr2ftf3Sg srCert2Fam3A0 2)
        (sr2ftf3Sg srCert2Fam3A1 2))
        (sr2fttSegL sr2ftf3Pw sr2ftf3Inner srCert2Fam3A0 srCert2Fam3A1 (sr2ftf3Sg srCert2Fam3A0 2)
          (sr2ftf3Sg srCert2Fam3A1 2))
        (sr2ftvsD sr2ftf3Pw sr2ftf3Inner srCert2Fam3A0 srCert2Fam3A1 (sr2ftf3Sg srCert2Fam3A0 2)
          (sr2ftf3Sg srCert2Fam3A1 2) sr2ftf3VW) 2,
      TF] fun j => ?_
  fin_cases j
  · exact ⟨rfl, sr2ftf3_MH0.treeOK sr2cb_bridge_done⟩
  · exact ⟨rfl, sr2ftf3_MH1.treeOK sr2cb_bridge_done⟩
  · exact ⟨rfl, sr2ftf3_VH.treeOK sr2cb_bridge_done⟩
  · exact ⟨hTF, hTFok⟩
/-- Segment 3 (fixed). -/
theorem sr2ftf3_FH : Sr2ftfxH sr2ftf3Pw sr2ftf3Inner srCert2Fam3A0 srCert2Fam3A1
    (sr2ftf3Sg srCert2Fam3A0 3) (sr2ftf3Sg srCert2Fam3A1 3) sr2ftf3FW where
  seg := sr2ftf3_segH 3 (by norm_num)
  term := rfl
  words := fun j => by fin_cases j <;> rfl
  cross := by decide +kernel
  F := by decide +kernel
  crossG := by decide +kernel
  crossM := by decide +kernel
  crossT := by decide +kernel
  FG := by decide +kernel
  FM := by decide +kernel
  FT := by decide +kernel
/-- **Family 3 (turn)**: an OK schedule tree. -/
theorem sr2fs_tree_fam3_done : stub_pi% @sr2fs_tree_fam3.stmt :=
  sr2ftf3_of_fix ⟨_, rfl, sr2ftf3_FH.treeOK sr2cb_bridge_done⟩
end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section
namespace APSPResearch.Modular.SharedRows
theorem sr2ftf4_H : Sr2ftTurnFam 3 sr2ftf4Pw sr2ftf4Br sr2ftf4Inner srCert2Fam4A0 srCert2Fam4A1 :=
  sr2ftt_turnFam sr2cb_bridge_done sr2ftf4_kind
theorem sr2ftf4_segH (j : ℕ) (hj : j < 2) :
    Sr2fttSegH sr2ftf4Pw sr2ftf4Inner srCert2Fam4A0 srCert2Fam4A1 (sr2ftf4Sg srCert2Fam4A0 j)
      (sr2ftf4Sg srCert2Fam4A1 j) :=
  sr2ftt_segH sr2ftf4_kind sr2ftf4_H hj
/-- Segment 0 (masked). -/
theorem sr2ftf4_MH : Sr2ftsgMH sr2ftf4Pw sr2ftf4Inner srCert2Fam4A0 srCert2Fam4A1
    (sr2ftf4Sg srCert2Fam4A0 0) (sr2ftf4Sg srCert2Fam4A1 0) sr2ftf4MW where
  seg := sr2ftf4_segH 0 (by norm_num)
  term := rfl
  words := fun j => by fin_cases j <;> rfl
  cross := by decide +kernel
  F := by decide +kernel
  cross0 := by decide +kernel
  cross1 := by decide +kernel
  F0 := by decide +kernel
  F1 := by decide +kernel
/-- **Family 4 (turn: masked, last)**: an OK schedule tree. -/
theorem sr2fs_tree_fam4_done : stub_pi% @sr2fs_tree_fam4.stmt := by
  refine sr2ftr_famTreeOK sr2cb_bridge_done sr2ftf4_kind sr2ftf4_H (n := 2) rfl (by decide +kernel)
    ![sr2ftmdTree (sr2fttSegDom srCert2Fam4A0 srCert2Fam4A1 (sr2ftf4Sg srCert2Fam4A0 0)
        (sr2ftf4Sg srCert2Fam4A1 0))
        (sr2fttSegL sr2ftf4Pw sr2ftf4Inner srCert2Fam4A0 srCert2Fam4A1 (sr2ftf4Sg srCert2Fam4A0 0)
          (sr2ftf4Sg srCert2Fam4A1 0))
        (sr2ftsgMD sr2ftf4Pw sr2ftf4Inner srCert2Fam4A0 srCert2Fam4A1 (sr2ftf4Sg srCert2Fam4A0 0)
          (sr2ftf4Sg srCert2Fam4A1 0) sr2ftf4MW) 2,
      sr2ftmLNTree (sr2fttSegDom srCert2Fam4A0 srCert2Fam4A1 (sr2ftf4Sg srCert2Fam4A0 1)
        (sr2ftf4Sg srCert2Fam4A1 1))
        (sr2fttSegL sr2ftf4Pw sr2ftf4Inner srCert2Fam4A0 srCert2Fam4A1 (sr2ftf4Sg srCert2Fam4A0 1)
          (sr2ftf4Sg srCert2Fam4A1 1)) 2] fun j => ?_
  fin_cases j
  · exact ⟨rfl, sr2ftf4_MH.treeOK sr2cb_bridge_done⟩
  · exact ⟨rfl, sr2ftsg_last_treeOK sr2cb_bridge_done (sr2ftf4_segH 1 (by norm_num)) rfl
      (by decide +kernel) (by decide +kernel)⟩
end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section
namespace APSPResearch.Modular.SharedRows
theorem sr2sk_turnFamilies_done : stub_pi% @sr2sk_turnFamilies.stmt :=
  sr2sk_turnFamilies_of_parts sr2fs_directDict_done fun f hf => by
    match f, hf with
    | 0, _ => exact sr2fs_tree_fam1_done
    | 1, _ => exact sr2fs_tree_fam2_done
    | 2, _ => exact sr2fs_tree_fam3_done
    | 3, _ => exact sr2fs_tree_fam4_done
theorem sr2sk_highFamilies_done : stub_pi% @sr2sk_highFamilies.stmt :=
  sr2sk_highFamilies_of_parts sr2fs_directDict_done fun f hf => by
    match f, hf with
    | 4, _ => exact sr2fs_tree_fam5_done
    | 5, _ => exact sr2fs_tree_fam6_done
end APSPResearch.Modular.SharedRows

end
end

section

@[expose] public section
namespace APSPResearch.Modular.SharedRows
open Light Filter
/-- Real rate of a budget at an exponent below `E'`. -/
lemma sr2pl_budget_le (C k : ℕ) (e : ℚ) (he : 0 ≤ e) (E' : ℝ) (hE : (e : ℝ) ≤ E') (n : ℕ)
    (hn : 1 ≤ n) :
    (sr2plBudget C k e n : ℝ) ≤ ((C : ℝ) * 2 ^ k) * (Real.log n + 1) ^ k * (n : ℝ) ^ E' := by
  refine (sr2pl_budget_rate_done C k e he n hn).trans ?_
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog : 0 ≤ Real.log n + 1 := by have := Real.log_nonneg hn1; linarith
  have h1 : (n : ℝ) ^ ((e : ℚ) : ℝ) ≤ (n : ℝ) ^ E' := Real.rpow_le_rpow_of_exponent_le hn1 hE
  have h2 : 0 ≤ ((C : ℝ) * 2 ^ k) * (Real.log n + 1) ^ k := by positivity
  exact mul_le_mul_of_nonneg_left h1 h2
/-- The factory built from a planner hub. -/
noncomputable def sr2plFactory {ε : ℝ} (H : Sr2Planner ε) : SrRootPrimaryPlanFactory2 ε where
  N0 := H.N0
  M := H.M
  kThreshNum := H.kThreshNum
  P_plan := H.P_plan
  iPlan := H.iPlan
  iBins := H.iBins
  iDebits := H.iDebits
  tPlan := fun n _ _ => sr2plBudget H.CP H.kP H.eP n
  tBins := fun n _ _ => sr2plBudget H.CB H.kB H.eB n
  tDebits := fun n _ _ => sr2plBudget H.CD H.kD H.eD n
  planNeed := H.planNeed
  hN0 := H.hN0
  hM := H.hM
  hkThresh_lo := H.hkThresh_lo
  hkThresh_hi := H.hkThresh_hi
  hPoly := H.hPoly
  hPlanSpec := by
    intro Rext lim dp x w fr μ _μ1 μ2 csr R B ctx T_MASKED READ_BLK READ_I READ_D READ_IDX H_FULL
      PLAN_SCR readBlk readI readD tallyStatic tallyOut hpre hq hN0 hlo hhi hK1 hKt hR1 hRn hB
      hneed hctx hTm hreads hridx hhist hfr hstat hout hl1 hl2 hl3 hl4 hl5 hl6 hl7 hlay hridx_none hreadE hLR
    let E : Sr2PlanEnv := ⟨lim, dp, x, w, fr, μ, μ2, csr, R, B, ctx, T_MASKED, READ_BLK, READ_I,
      READ_D, READ_IDX, H_FULL, PLAN_SCR, readBlk, readI, readD, tallyStatic, tallyOut⟩
    have hOk : Sr2PlanEnv.Ok H.N0 H.kThreshNum H.planNeed E :=
      ⟨hpre, hq, hN0, hlo, hhi, hK1, hKt, hR1, hRn, hB, hneed, hctx, hTm, hreads, hridx, hhist,
        hfr, hstat, hout, hl1, hl2, hl3, hl4, hl5, hl6, hl7, hlay, hridx_none, hreadE, hLR⟩
    intro d hd hdE nPools hnP hnP_le POOL_IN p μ' hs hpool hsp hdisj
    have hpl := H.hPlan Rext E hOk d nPools POOL_IN p μ'
      ⟨hd, hnP, hnP_le, hs, hpool, hsp, hdisj⟩ hdE
    refine sr2pl_meets_mono hpl le_rfl ?_
    rintro rB μ1 ⟨pl, hrB, hmem1, hacc, hbT, hdT⟩
    refine ⟨pl.nBin, pl.nPieces, fun q => (pl.binTot q).1, fun q => (pl.binTot q).2,
      fun q => (pl.pieceTot q).1, fun q => (pl.pieceTot q).2, hrB,
      pl.aux_npieces μ1 hmem1.1, hmem1.2.2.1, hmem1.2.2.2, ?_⟩
    have hbins := sr2pl_binsLoop_done H.N0 H.kThreshNum H.planNeed E hOk d nPools (H.P_plan ++ Rext)
      H.iBins H.iCyc H.iPiece μ' μ1 pl hd (H.hBinsBody Rext) hmem1
    refine sr2pl_meets_mono hbins hbT ?_
    rintro _ μb hmemb
    refine ⟨hmemb.2.2.1, hmemb.2.2.2, ?_⟩
    have hdeb := sr2pl_debitsLoop_done H.N0 H.kThreshNum H.planNeed E hOk d nPools (H.P_plan ++ Rext)
      H.iDebits H.iCyc H.iPiece μ' μb pl hd (H.hDebitsBody Rext) hmemb
    refine sr2pl_meets_mono hdeb hdT ?_
    rintro _ μd hmemd
    refine ⟨fun q => ?_, fun r a => ?_, hmemd.2.2.1, hmemd.2.2.2⟩
    · obtain ⟨h1, h2, h3, h4⟩ := hmemd.2.1 q
      obtain ⟨w1, w2, w3⟩ := hacc.1 q
      exact ⟨h1, h2, h3, h4, w1, w2, w3⟩
    · exact hacc.2 r a
  hRate := by
    refine ⟨(H.CB : ℝ) * 2 ^ H.kB, (H.CD : ℝ) * 2 ^ H.kD, (H.CP : ℝ) * 2 ^ H.kP, H.kB, H.kD, H.kP,
      by positivity, by positivity, by positivity, ?_⟩
    filter_upwards [eventually_ge_atTop 1] with n hn q K _ _ _ _
    exact ⟨sr2pl_budget_le _ _ _ H.heP.1 _ H.heP.2 n hn,
      sr2pl_budget_le _ _ _ H.heB.1 _ H.heB.2 n hn,
      sr2pl_budget_le _ _ _ H.heD.1 _ H.heD.2 n hn⟩
theorem sr2sk_planFactory_done : stub_pi% @sr2sk_planFactory.stmt := by
  intro hChild hIP hSix hOrd hCover ε hε
  obtain ⟨H⟩ := sr2pl_planner_final hChild hIP hSix sr2pl_primaryPrice_done sr2pl_rootCharge_done hOrd hCover ε hε
  exact ⟨sr2plFactory H⟩
end APSPResearch.Modular.SharedRows

end
end

import Submission.M119
import Submission.M126
import Submission.M127
import Submission.M138
import Submission.M139
import Submission.M142
import Submission.M144
import Submission.M146
import Submission.M147
import Submission.M151
import Submission.M153
import Submission.M161
import Submission.M162
import Submission.M163
import Submission.M164
import Submission.M165
import Submission.M166
import Submission.M167
import Submission.M170
import Submission.M171
import Submission.M172
import Submission.M173
import Submission.M174
import Submission.M182
import Submission.M185
import Submission.M186
import Submission.M187
import Submission.M188
import Submission.M189
import Submission.M190
import Submission.M191
import Submission.M192
import Submission.M193
import Submission.M194
import Submission.M195
import Submission.M196
import Submission.M198
import Submission.M200
import Submission.M201
import Submission.M207
import Submission.M345
import Submission.M346
import Submission.M347
import Submission.M348
import Submission.M349
import Submission.M350
import Submission.M352
import Submission.M353
import Submission.M354
import Submission.M356
import Submission.M359
import Submission.M368
import Submission.M374
import Submission.M377
import Submission.M72
import Submission.M8
set_option autoImplicit true
set_option maxHeartbeats 800000


section

/-!
# Assembly of the shared-rows endpoint 2.8532083800000000… (`ModSr2Assembly`)
-/

open Lean Elab Command in
elab "#sr2_sorry_closure " id:ident : command => do
  let env ← getEnv
  let root ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
  let mut visited : NameSet := {}
  let mut stack : List Name := [root]
  let mut direct : Array Name := #[]
  while !stack.isEmpty do
    let n := stack.head!
    stack := stack.tail!
    if visited.contains n then continue
    visited := visited.insert n
    if let some ci := env.find? n then
      let used := ci.getUsedConstantsAsSet
      if used.contains ``sorryAx then direct := direct.push n
      for c in used do
        unless visited.contains c do stack := c :: stack
  let ds := direct.qsort (·.toString < ·.toString)
  logInfo m!"{ds.size} direct sorryAx users in closure of {root}:\n{"\n".intercalate (ds.toList.map toString)}"

namespace APSPResearch.Modular.SharedRows

theorem sr2_childListRate : SrChildListRate2 :=
  sr2sk_childListRate_of_families_done fun f =>
    if h : f.val < 4 then sr2sk_turnFamilies_done sr2sk_incProdOK_done sr2sk_sixConeOK_done f h
    else sr2sk_highFamilies_done sr2sk_incProdOK_done sr2sk_sixConeOK_done f (by omega)

/-- The two outer terms are below the tuned internal ceiling. -/
theorem sr2_apsp_above {r : ℚ} (hr : srCeilExp2Q < r) (hFast : SrFastRootSolverRate2) :
    EndStatement.APSP.SolvedInTime r := by
  have hA := sr2oMain_AERate (a := srCeilExp2) (sr2f_rate_of_rootSolver hFast)
  have hceil : srCeilExp2 < (r : ℝ) := by
    rw [srCeilExp2_eq]
    exact_mod_cast hr
  have hr0 : 0 ≤ r := le_trans srCeil_nonneg hr.le
  refine apsp_of_AERate ?_ (max_lt hceil ?_) hr0 hA
  · exact sr2o_two_le_filter.trans ((le_max_right _ _).trans (le_max_right _ _))
  · apply lt_of_le_of_lt _ hceil
    have e : (sr2oP : ℝ) = ((srP2 : ℚ) : ℝ) := by norm_num [sr2oP, srP2]
    obtain ⟨-, -, h3, -, h5⟩ := srCeil_lower
    have h3' : ((3 - srP2 : ℚ) : ℝ) ≤ ((srCeilExp2Q : ℚ) : ℝ) := by exact_mod_cast h3.le
    have h5' : ((9 / 4 + 3 * srP2 / 2 : ℚ) : ℝ) ≤ ((srCeilExp2Q : ℚ) : ℝ) := by exact_mod_cast h5
    push_cast at h3' h5'
    rw [e, srCeilExp2_eq]
    exact max_le h3' h5'

/-- **Deterministic integer APSP in `O(n^{2.853208380000000000…})`**: the exponent is `srEndpoint2`,
the least 40-digit rational above the primary bill. -/
theorem apsp_target_sr2 : EndStatement.APSP.SolvedInTime
    (9999999999999999999999999999999868709765 / 3504826380749659791760460201648457484821) :=
  sr2_apsp_above (srCeil_lt_endpoint : srCeilExp2Q < srEndpoint2) <| sr2sk_rootSolver_of_planFactory_done <|
    sr2sk_planFactory_done sr2_childListRate sr2sk_incProdOK_done sr2sk_sixConeOK_done
      sr2sk_famOrder_lt_p_done sr2sk_famCover_done

set_option maxHeartbeats 2000000 in
theorem apsp_target_sr2_final : type_of% @apsp_target_sr2 := apsp_target_sr2

end APSPResearch.Modular.SharedRows



end

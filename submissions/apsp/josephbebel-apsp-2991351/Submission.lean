/-
APSP in O(n^14956759739477/5000000000000) = O(n^2.9913519478954) on the word-RAM of `EndStatement`.

Built on the Lean development of anthropics/formal-math (3sum-apsp, commit
e1a4e6508154ea59f030480661590a9fe3018011, by Anthropic, after the paper of Josh Alman and
Virginia Vassilevska Williams), and on the inherited APSP submissions whose credits are kept in
the merged files under `Submission/` (see the header comments there).
Merged and ported to Lean v4.33.1 by the pkg/ pipeline of apsp-research.
-/
import Submission.EndStatement
import Submission.M166

theorem Race.bound : EndStatement.APSP.SolvedInTime ((14956759739477 : Rat) / 5000000000000) :=
  APSPResearch.Frontier.apsp_target_q3

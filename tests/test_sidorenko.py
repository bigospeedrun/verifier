"""The Sidorenko constant (verifier #478, Lead 2027-01-01): the trusted statement with OpenAI's definitions, and the profile, target and
gates of the direct route. C is a whole number and a smaller one is better. The form takes 1 to 1640: 1641 is OpenAI's own count."""

from fractions import Fraction
import hashlib
import json
from pathlib import Path
import sys
import unittest
import unittest.mock

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'scripts'))
import smoke
import submissions as s
import verifier as v

KEY = 'sidorenko'
FOLDER = v.ROOT / 'challenges/other-sidorenko'
PROFILES = json.loads((v.ROOT / 'profiles/direct.json').read_text())
STATEMENT, LIBRARY, VALIDATION = [(FOLDER / name).read_text() for name in ['Statement.lean', 'SidorenkoForLibrary.lean', 'Validation.lean']]
OURS = '/-! The Big O Speedrun target for the Sidorenko constant'


def body(bound='26'):
    return (f'### Problem\n\n{KEY}\n\n### Repository URL\n\nhttps://github.com/example/proof\n\n'
            f'### Commit SHA\n\n{"a" * 40}\n\n### Bound\n\n{bound}\n')


class StatementTests(unittest.TestCase):
    def test_the_target_and_its_scope(self):
        for text in ['def Bound (C : ℕ) : Prop :=\n  ∃ A : ℕ → ℝ, ∀ (K E : Type) [Field K]', '(1 + 1 : K) ≠ 0 → ω.IsAlt → ω.Nondegenerate →',
                     '∀ D : ℕ, 2 * D = finrank K E → C ≤ D →', '(∀ e, h e = 0 ∨ h e = 2) → (∀ e, separationCount e = 1 ∨ h e = 0) →',
                     'A D * (Nat.card (SymplecticLagrangian ω) : ℝ) ^ 13 * (Fintype.card K : ℝ) ^ (-(D : ℝ) + C)']:
            self.assertEqual(STATEMENT.count(text), 1, text)

    def test_the_trusted_statement_has_no_proof_or_escape(self):
        self.assertEqual([line for line in STATEMENT.splitlines() if line.startswith('import')], ['import Mathlib'])
        for word in ['theorem ', 'lemma ', 'instance ', 'axiom ', 'sorry', 'native_decide', 'implemented_by', '@[', 'unsafe ',
                     '#eval', 'run_cmd', 'elab ', 'macro ', 'syntax ', 'notation', 'initialize ', 'set_option', '\nmodule']:
            self.assertNotIn(word, STATEMENT)

    def test_the_library_version_has_the_same_target(self):
        # Our part is word for word the same; only the definitions come from OpenAI's library there.
        ours = STATEMENT[STATEMENT.index(OURS):].split('end BigOSpeedrun.Sidorenko')[0].rstrip()
        self.assertIn(ours, LIBRARY)
        self.assertEqual([line for line in LIBRARY.splitlines() if line.startswith('import')], ['import OAI.Combinatorics.Sidorenko.Spans'])

    def test_the_provenance_pins_the_file_on_disk(self):
        provenance = json.loads((FOLDER / 'provenance.json').read_text())
        self.assertEqual(provenance['statement_sha256'], hashlib.sha256((FOLDER / 'Statement.lean').read_bytes()).hexdigest())
        self.assertEqual(PROFILES[KEY]['challenge_sha256'], provenance['statement_sha256'])
        self.assertEqual(PROFILES[KEY]['upstream_commit'], provenance['source_commit'])
        self.assertEqual(STATEMENT.count('-- source: openai/math ' + provenance['source_commit'][:8]),
                         sum(len(f['lines_kept']) for f in provenance['files']))

    def test_the_files_prove_what_the_form_says(self):
        self.assertIn('theorem not_bound_zero : ¬ Bound 0', VALIDATION)
        for name in ['theorem bound_1641 : Bound 1641', 'theorem bound_of_weighted (C : ℕ) (A : ℕ → ℝ)', 'theorem bound_of_openai (C : ℕ) (c : ℝ)']:
            self.assertEqual(LIBRARY.count(name), 1, name)
        self.assertNotIn('sorry', VALIDATION + LIBRARY)


class RouteTests(unittest.TestCase):
    def test_the_profile(self):
        for key in ['lean_toolchain', 'manifest_file', 'tools_file', 'solution_module', 'source_roots', 'theorem_names']:
            self.assertEqual(PROFILES[KEY][key], PROFILES['snaky'][key])
        self.assertEqual((PROFILES[KEY]['bound_kind'], PROFILES[KEY]['maximum']), ('constant', '1641'))

    def test_the_target(self):
        self.assertEqual(s.challenge_source(s.parse_body(body())), STATEMENT
                         + '\n-- Big O Speedrun exact-bound target; generated from validated integers.\n'
                           'theorem Race.bound : BigOSpeedrun.Sidorenko.Bound 26 := by\n  sorry\n')

    def test_the_form(self):
        for good in ['1', '26', '28', '1640']:
            self.assertEqual(s.parse_body(body(good))['bound'], good)
        for bad in ['53/2', '3281/2', '1/2']:
            with self.subTest(bad=bad), self.assertRaisesRegex(ValueError, '^the constant C must be a whole number for sidorenko$'):
                s.parse_body(body(bad))
        for bad in ['1641', '1642', '100000']:
            with self.subTest(bad=bad), self.assertRaisesRegex(ValueError, "1641 is OpenAI's own count, already proved in Lean") as caught:
                s.parse_body(body(bad))
            self.assertIn('/blob/main/challenges/other-sidorenko/SidorenkoForLibrary.lean', str(caught.exception))
        with self.assertRaisesRegex(ValueError, 'Bound 0 is false'):
            s.parse_body(body('0'))
        for bad in ['26.5', '52/2', '-1', '026', 'n']:
            with self.subTest(bad=bad), self.assertRaises(ValueError):
                s.parse_body(body(bad))
        self.assertEqual(s.parse_body(body('1641'), smoke=True)['bound'], '1641')   # only the pinned maintainer smoke

    def test_a_smaller_constant_is_better(self):
        self.assertIn(KEY, s.OTHER)
        self.assertNotIn(KEY, s.HIGHER)
        self.assertEqual(s.range_end(KEY), Fraction(1641))
        record = lambda score, lean=True: {'score': score, 'score_relation': 'attained', 'any_lean_verified_at_bound': lean}
        run = lambda bound, rec: s.qualifies_for_run(s.parse_body(body(bound)), rec)
        self.assertTrue(run('26', record('28')))
        self.assertFalse(run('28', record('26')))
        self.assertFalse(run('26', record('26')))                    # a tie with a Lean Verified row
        self.assertTrue(run('1640', record('1641', lean=False)))     # no Lean Verified row yet: a stepping stone runs

    def test_the_record_reads_the_site_family(self):
        files = {'src/lib/other-bounds.json': json.dumps({'families': [{'slug': KEY, 'direction': 'lower', 'claims': [
                     {'handle': 'mvp593', 'value': '28', 'evidence': 'claimed'}]}]}).encode(),
                 'data/direct-other.json': json.dumps({'boards': {'other-' + KEY: {'claims': [
                     {'handle': 'direct-issue-1', 'value': '30', 'evidence': 'lean-verified', 'url': 'u1'}]}}}).encode(),
                 'data/prove2me.json': None}
        with unittest.mock.patch.object(s, 'site_files', return_value=('f' * 40, files)):
            record = s.other_record(KEY, 'u-new')
            self.assertEqual((record['score'], record['leader_ids'], record['problem_id']), ('30', ['direct-issue-1'], 'other/' + KEY))
            record = s.other_record(KEY, 'u1')     # a Claimed row never gates
            self.assertEqual((record['score'], record['any_lean_verified_at_bound']), ('1641', False))

    def test_the_route_is_open(self):
        self.assertNotIn(KEY, s.CLOSED)
        self.assertIn(f'walsh-hadamard-depth-two, {KEY}, metric-tsp]', (v.ROOT / '.github/ISSUE_TEMPLATE/lean-submission.yml').read_text())
        self.assertEqual(smoke.SI_KEY, KEY)
        self.assertEqual(s.board_line(KEY), 'Sidorenko counterexample board: https://bigospeedrun.com/other/' + KEY)


if __name__ == '__main__':
    unittest.main()

"""The depth-two Walsh-Hadamard transform (Nil and Lead, 2026-12-31): our own trusted statement, the profile, target and gates of
the direct route. A smaller exponent is better. The form takes 1 <= a < 3/2: 3/2 is already proved in our public check file."""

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

KEY = 'walsh-hadamard-depth-two'
FOLDER = v.ROOT / 'challenges/other-walsh-hadamard-depth-two'
DIRECT = json.loads((v.ROOT / 'profiles/direct.json').read_text())[KEY]
STATEMENT = (FOLDER / 'Statement.lean').read_text()
VALIDATION = (FOLDER / 'Validation.lean').read_text()


def body(bound='688929/500000'):
    return (f'### Problem\n\n{KEY}\n\n### Repository URL\n\nhttps://github.com/example/proof\n\n'
            f'### Commit SHA\n\n{"a" * 40}\n\n### Bound\n\n{bound}\n')


class StatementTests(unittest.TestCase):
    def test_the_definitions(self):
        code = '\n'.join(line for line in STATEMENT.splitlines() if not line.startswith('/--') and ' -/' not in line)
        for text in ['  fun x y => (-1) ^ (Finset.univ.filter fun i => x i = true ∧ y i = true).card',
                     '  Set.ncard {p : ι × κ | M p.1 p.2 ≠ 0}',
                     '    A * B = hadamard R n ∧ nonzeros A + nonzeros B ≤ w',
                     '  ∃ C : ℝ, ∀ n : ℕ, ∃ w : ℕ, DepthTwo R n w ∧ (w : ℝ) ≤ C * ((2 : ℝ) ^ n) ^ (a : ℝ)',
                     'def Bound (a : ℚ) : Prop := BoundOver ℂ a']:
            self.assertEqual(code.count(text), 1, text)
        self.assertEqual(STATEMENT.count('def '), 5)

    def test_the_trusted_statement_has_no_proof_or_escape(self):
        self.assertEqual([line for line in STATEMENT.splitlines() if line.startswith('import')], ['import Mathlib'])
        for word in ['theorem ', 'lemma ', 'instance ', 'axiom ', 'sorry', 'native_decide', 'implemented_by', '@[', 'unsafe ',
                     '#eval', 'run_cmd', 'elab ', 'macro ', 'syntax ', 'notation', 'initialize ', 'set_option', 'module']:
            self.assertNotIn(word, STATEMENT)

    def test_the_provenance_pins_the_file_on_disk(self):
        raw = (FOLDER / 'Statement.lean').read_bytes()
        provenance = json.loads((FOLDER / 'provenance.json').read_text())
        self.assertEqual(provenance['local_sha256'], hashlib.sha256(raw).hexdigest())
        self.assertEqual(provenance['local_git_blob'], hashlib.sha1(b'blob %d\0' % len(raw) + raw).hexdigest())
        self.assertEqual(DIRECT['challenge_sha256'], provenance['local_sha256'])
        self.assertIn(DIRECT['upstream_commit'], provenance['first_public_copy'])

    def test_the_check_file_proves_what_the_form_and_the_guide_say(self):
        self.assertTrue(VALIDATION.startswith('import Statement\n'))
        self.assertNotIn('sorry', VALIDATION)
        for line in ['theorem bound_three_halves : BoundOver R (3 / 2)', 'theorem not_bound_of_lt_one {a : ℚ} (ha : a < 1) : ¬ Bound a',
                     'theorem bound_mono {a b : ℚ} (hab : a ≤ b) (h : BoundOver R a) : BoundOver R b',
                     'theorem bound_of_int {a : ℚ} (h : BoundOver ℤ a) : Bound a']:
            self.assertEqual(VALIDATION.count(line), 1, line)
        readme = (FOLDER / 'README.md').read_text()
        for name in ['bound_three_halves', 'not_bound_of_lt_one', 'bound_mono', 'bound_two', 'bound_of_int', 'bound_of_rat',
                     'bound_of_real', 'DepthTwo.of_reindex', 'boundOver_of_large', 'nonzeros_eq_card', 'hadamard_add']:
            self.assertIn(f'theorem {name} ', VALIDATION)
            self.assertIn(f'`{name}`', readme)


class RouteTests(unittest.TestCase):
    def test_the_profile(self):
        snaky = json.loads((v.ROOT / 'profiles/direct.json').read_text())['snaky']
        for key in ['lean_toolchain', 'manifest_file', 'tools_file', 'solution_module', 'source_roots', 'theorem_names']:
            self.assertEqual(DIRECT[key], snaky[key])
        self.assertEqual((DIRECT['bound_kind'], DIRECT['maximum']), ('exponent', '3/2'))
        self.assertNotIn('runner', DIRECT)

    def test_the_target(self):
        self.assertEqual(s.challenge_source(s.parse_body(body())), STATEMENT
                         + '\n-- Big O Speedrun exact-bound target; generated from validated integers.\n'
                           'theorem Race.bound : BigOSpeedrun.WalshHadamard.Bound ((688929 : ℚ) / 500000) := by\n  sorry\n')

    def test_the_form(self):
        for good in ['688929/500000', '7/5', '1', '149/100', '1499999999/1000000000']:
            self.assertEqual(s.parse_body(body(good))['bound'], good)
        # 3/2 is refused because our check file proves it, not because it is the classic bound (Lead, 2026-12-31).
        for bad in ['3/2', '2', '151/100']:
            with self.subTest(bad=bad), self.assertRaisesRegex(ValueError, '3/2 is already proved in Lean in our check file') as caught:
                s.parse_body(body(bad))
            self.assertIn('/blob/main/challenges/other-walsh-hadamard-depth-two/Validation.lean', str(caught.exception))
            self.assertNotIn('classic', str(caught.exception))
        for bad in ['0', '1/2', '999/1000']:
            with self.subTest(bad=bad), self.assertRaisesRegex(ValueError, 'every exponent below 1 is false'):
                s.parse_body(body(bad))
        for bad in ['1.377858', '6/4', '-7/5', 'n^7/5', '1' * 41 + '/' + '9' * 40]:
            with self.subTest(bad=bad), self.assertRaises(ValueError):
                s.parse_body(body(bad))
        # Only the pinned maintainer smoke reads 3/2; the other boards keep their range error.
        self.assertEqual(s.parse_body(body('3/2'), smoke=True)['bound'], '3/2')
        self.assertEqual(set(s.PROVED), {KEY, 'sidorenko'})
        self.assertEqual(set(s.PROVED_NOTE), set(s.PROVED))

    def test_a_smaller_exponent_is_better(self):
        self.assertIn(KEY, s.OTHER)
        self.assertNotIn(KEY, s.HIGHER)
        self.assertEqual(s.range_end(KEY), Fraction(3, 2))
        record = lambda score, lean=True: {'score': score, 'score_relation': 'attained', 'any_lean_verified_at_bound': lean}
        run = lambda bound, rec: s.qualifies_for_run(s.parse_body(body(bound)), rec)
        self.assertTrue(run('688929/500000', record('69661/50000')))
        self.assertFalse(run('69661/50000', record('688929/500000')))
        self.assertFalse(run('7/5', record('7/5')))              # a tie with a Lean Verified row
        self.assertTrue(run('149/100', record('3/2', lean=False)))   # no Lean Verified row yet

    def test_the_record_reads_the_site_family(self):
        files = {'src/lib/other-bounds.json': json.dumps({'families': [{'slug': KEY, 'direction': 'lower', 'claims': [
                     {'handle': 'lixi-ye', 'value': '688929/500000', 'evidence': 'claimed'}]}]}).encode(),
                 'data/direct-other.json': json.dumps({'boards': {'other-' + KEY: {'claims': [
                     {'handle': 'direct-issue-1', 'value': '7/5', 'evidence': 'lean-verified', 'url': 'u1'}]}}}).encode(),
                 'data/prove2me.json': None}
        with unittest.mock.patch.object(s, 'site_files', return_value=('f' * 40, files)):
            record = s.other_record(KEY, 'u-new')
            self.assertEqual((record['score'], record['leader_ids'], record['problem_id']), ('7/5', ['direct-issue-1'], 'other/' + KEY))
            record = s.other_record(KEY, 'u1')     # a Claimed row never gates
            self.assertEqual((record['score'], record['any_lean_verified_at_bound']), ('3/2', False))

    def test_the_route_is_closed(self):
        # Until the maintainer runs pass (smoke.WH_FIXTURE, smoke.WH_MUTATIONS). The form does not offer it.
        self.assertIn(KEY, s.CLOSED)
        self.assertNotIn('walsh', (v.ROOT / '.github/ISSUE_TEMPLATE/lean-submission.yml').read_text())
        self.assertEqual(smoke.WH_KEY, KEY)
        self.assertEqual(s.board_line(KEY), 'Depth-two Walsh-Hadamard transform board: https://bigospeedrun.com/other/' + KEY)


if __name__ == '__main__':
    unittest.main()

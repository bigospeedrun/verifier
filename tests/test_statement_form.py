import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import time
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'scripts'))
import statement_form as f
import submissions as s
import verdicts
import verifier as v



def submission(problem, bound):
    return {'schema_version': 1, 'problem': problem, 'bound': bound, 'repo_url': 'https://github.com/example/proof',
            'commit': 'a' * 40, 'authors': ['example']}


def challenge(problem, bound):
    return v.strip_comments(s.challenge_source(submission(problem, bound)))


def theorem(claim, before='import Mathlib\n'):
    return f'{before}theorem Race.bound : {claim} := by\n  exact proof\n'


SUM = '453659029/250000000'


class StatementFormTests(unittest.TestCase):
    def other(self, claim, problem='3sum', bound=SUM, before='import Mathlib\n'):
        return f.other_form(v.strip_comments(theorem(claim, before)), challenge(problem, bound))

    def test_the_refused_forms_of_the_real_cases_are_found(self):
        # #473: an unreduced fraction; #281: a power; #359: a denominator without a type.
        self.assertTrue(self.other('EndStatement.ThreeSum.SolvedInTime ((1814636116 : Rat) / 1000000000)'))
        self.assertTrue(self.other('OAI.MatroidProphet.Bound (515160165981 / 10 ^ 12)', 'matroid-prophet', '515160165981/1000000000000'))
        self.assertTrue(self.other('BigOSpeedrun.Catalan.Bound ((25883048080 : ℚ) / 100000000)', 'catalan', '323538101/1250000'))
        self.assertTrue(self.other('EndStatement.ThreeSum.SolvedInTime ((1814636116 : Rat) / (10 : Rat) ^ 9)'))

    def test_the_reduced_forms_are_not_reported(self):
        for form in ['(453659029 : Rat) / 250000000', '453659029 / 250000000', '(453659029 / 250000000 : Rat)', '(453659029 : ℚ) / (250000000 : ℚ)',
                     '(453659029 : Rat)\n    / 250000000', '/- 1814636116 / 1000000000 -/ (453659029 : Rat) / 250000000']:
            self.assertFalse(self.other(f'EndStatement.ThreeSum.SolvedInTime ({form})'), form)

    def test_what_cannot_be_read_is_not_reported(self):
        wrong = '(1814636116 : Rat) / 1000000000'
        for claim in ['Claim', 'SolvedInTime exponent', 'SolvedInTime 1.814636116', 'SolvedInTime ((1814636117 : Rat) / 1000000000)',
                      f'SolvedInTime ({wrong} / 1)', f'SolvedInTime (1 * {wrong})', f'SolvedInTime ({wrong}) ∧ 1 / 2 = 2 / 4', 'SolvedInTime (1 / 0)',
                      'SolvedInTime (1 / 10 ^ 99999)', 'SolvedInTime (x1814636116 / 1000000000)', 'SolvedInTime (1_814_636_116 / 1000000000)']:
            self.assertFalse(self.other(claim), claim)
        # Another theorem of that name: in an open namespace, a second one, or scopes that do not match.
        claim = f'SolvedInTime ({wrong})'
        for before in ['namespace Old\n', 'section A\nnamespace Old\n', 'end Old\n', 'namespace A\nend B\n', f'theorem Race.bound : {claim} := x\n',
                       f'namespace Race\ntheorem bound : {claim} := x\nend Race\n']:
            self.assertFalse(self.other(claim, before=before), before)
        for before in ['namespace Old\nend Old\n', 'noncomputable section\n', 'section A\nnamespace B.C\nend B.C\nend A\n', 'mutual\nend\n',
                       f"theorem Race.bound' : {claim} := x\n", f'theorem bound : {claim} := x\n']:
            self.assertTrue(self.other(claim, before=before), before)

    def test_a_long_run_of_spaces_is_read_in_linear_time(self):
        start = time.monotonic()
        self.assertTrue(self.other('SolvedInTime ((1814636116 : Rat' + ' ' * 200000 + ') / 1000000000)'))
        self.assertFalse(self.other('SolvedInTime ((1814636116 : Rat' + ' ' * 200000 + 'x) / 1000000000)'))
        self.assertLess(time.monotonic() - start, 10)

    def test_a_theorem_inside_namespace_race_is_read(self):
        target = challenge('3sum', SUM)
        for head, found in [('namespace Race\ntheorem bound', True), ('namespace Race\nsection\n@[simp] theorem bound', True),
                            ('namespace Old\nlemma _root_.Race.bound', True), ('namespace Race\ntheorem Race.bound', False),
                            ('namespace Race.Old\ntheorem bound', False), ('namespace Race\nend Race\ntheorem bound', False)]:
            source = f'{head} : EndStatement.ThreeSum.SolvedInTime ((1814636116 : Rat) / 1000000000) := by\n  exact proof\n'
            self.assertEqual(f.other_form(source, target), found, head)

    def test_every_fraction_is_compared_at_its_place(self):
        bound = 'n log^3/4 ; n log^11/12'
        target = challenge('directed-sssp', bound)
        self.assertEqual(len(f.fractions(target)), 5)
        self.assertFalse(f.other_form(target, target))
        self.assertTrue(f.other_form(target.replace('((3 : ℚ) / 4)', '((6 : ℚ) / 8)'), target))
        self.assertFalse(f.other_form(target.replace('((3 : ℚ) / 4)', '((6 : ℚ) / 8)').replace('((11 : ℚ) / 12)', '((5 : ℚ) / 6)'), target))

    def test_the_other_targets(self):
        dft = challenge('dft', '1/3')
        self.assertTrue(f.other_form(dft.replace('(1 : ℝ) / 3', '(2 : ℝ) / 6'), dft))
        union = challenge('union-closed', '2/5')
        self.assertTrue(f.other_form(union.replace('(2 : ℚ) / 5', '(4 : ℚ) / 10'), union))
        whole = challenge('prime-gaps', '240')
        self.assertEqual(f.fractions(whole), [])
        self.assertFalse(f.other_form(whole, whole))

    def prepare(self, source):
        selected = {'inputs': s.make_request(submission('3sum', SUM))}
        def clone(url, sha, dest, label, **kwargs):
            dest.mkdir(parents=True, exist_ok=True); (dest / 'Submission.lean').write_text(source)
        tree = f'100644 blob {"a" * 40}\tSubmission.lean\0'.encode()
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp); event = root / 'request.json'; event.write_text(json.dumps(selected))
            with patch.object(v, 'ART', root / 'artifacts'), patch.object(v, 'WORK', root / 'work'), patch.object(v, 'clone', side_effect=clone), \
                 patch.object(v.subprocess, 'check_output', return_value=tree), patch.object(sys, 'argv', ['verifier.py', 'prepare']), \
                 patch.dict(os.environ, BOS_REQUEST_PATH=str(event), BOS_VERIFIER_COMMIT='b' * 40, BOS_SPLIT=''):
                try:
                    v.main()
                except SystemExit:
                    v.finalize()
                return v.receipt()

    def test_prepare_stops_and_the_comment_gives_the_numbers(self):
        receipt = self.prepare(theorem('EndStatement.ThreeSum.SolvedInTime ((1814636116 : Rat) / 1000000000)'))
        self.assertEqual((receipt['status'], receipt['error']), ('setup_failed', f.UNREDUCED))
        self.assertTrue(verdicts.deterministic_setup_failure(receipt))
        line = verdicts.reason_line(receipt, 'not_verified')
        self.assertIn('no build started. Write each fraction', line)
        self.assertIn('(here `453659029 / 250000000`), not with a multiple of them, a power or a decimal.', line)
        receipt['request']['direct_submission']['bound'] = '1/2`@x'
        self.assertNotIn('@', verdicts.reason_line(receipt, 'not_verified'))
        self.assertNotIn('error', self.prepare(theorem('EndStatement.ThreeSum.SolvedInTime ((453659029 : Rat) / 250000000)')))


class PatchSummaryTests(unittest.TestCase):
    def test_git_names_each_change_that_prepare_refuses(self):
        """prepare stages the files of git ls-tree HEAD, so it refuses a source patch with any line in git apply --summary."""
        with tempfile.TemporaryDirectory() as tmp:
            git = lambda *args: subprocess.check_output(['git', '-C', tmp, '-c', 'user.name=t', '-c', 'user.email=t@localhost', *args])
            root = Path(tmp); git('init', '-q'); (root / 'A.lean').write_text('one\ntwo\nthree\n'); git('add', '-A'); git('commit', '-qm', 'a')
            def summary(change):
                change(); git('add', '-A'); (root / 'x.patch').write_bytes(git('diff', '--cached', '-M')); git('reset', '-q', '--hard')
                result = git('apply', '--summary', 'x.patch').strip(); (root / 'x.patch').unlink()
                return result
            self.assertEqual(summary(lambda: (root / 'A.lean').write_text('one\n2\nthree\n')), b'')
            self.assertIn(b'create', summary(lambda: (root / 'B.lean').write_text('b\n')))
            self.assertIn(b'delete', summary(lambda: (root / 'A.lean').unlink()))
            self.assertIn(b'rename', summary(lambda: (root / 'A.lean').rename(root / 'C.lean')))
        for profile in (v.ROOT / 'profiles').glob('*.json'):
            data = json.loads(profile.read_text())
            for dep in data.get('solution_dependencies', []) if isinstance(data, dict) else []:
                if dep.get('patch_file'):
                    self.assertEqual(subprocess.check_output(['git', 'apply', '--summary', v.ROOT / dep['patch_file']]).strip(), b'')


if __name__ == '__main__':
    unittest.main()

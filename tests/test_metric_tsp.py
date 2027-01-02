"""The metric TSP approximation ratio (Nil and Lead, 2027-01-01): the trusted statement, the profile on Lean v4.36.0, the target, the gates, and
scripts/convert_closure.py, which brings a proof with other packages into the Submission layout."""

from fractions import Fraction
import hashlib
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
import unittest.mock

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'scripts'))
import smoke
import statement_form
import submissions as s
import verifier as v

KEY = 'metric-tsp'
FOLDER = v.ROOT / 'challenges/other-metric-tsp'
PROFILES = json.loads((v.ROOT / 'profiles/direct.json').read_text())
STATEMENT, LISTS, VALIDATION, OUTSIDE = [(FOLDER / name).read_text() for name in ['Statement.lean', 'Lists.lean', 'Validation.lean', 'Outside.lean']]


def body(bound='1/1000'):
    return (f'### Problem\n\n{KEY}\n\n### Repository URL\n\nhttps://github.com/example/proof\n\n'
            f'### Commit SHA\n\n{"a" * 40}\n\n### Bound\n\n{bound}\n')


class StatementTests(unittest.TestCase):
    def test_the_target_has_the_machine_the_finite_alphabets_and_every_tour(self):
        for text in ['  three_le : 3 ≤ n\n', '  symm : ∀ u v, c u v = c v u\n', '  triangle : ∀ u v w, c u w ≤ c u v + c v w\n',
                     '(M : Turing.TM2ComputableInPolyTime (Input.text (a := a) (b := b)) encodeNats\n'
                     '      fun x => List.ofFn fun i => (tour x.1 x.2 i : ℕ)),\n    (∀ k, Finite (M.tm.Γ k)) ∧\n'
                     '    ∀ (I : Instance) (τ : Equiv.Perm (Fin I.n)),\n'
                     '      ((∑ ω, I.cost (tour I ω) : ℕ) : ℚ) / ((2 ^ I.numBits a b : ℕ) : ℚ) ≤ r * (I.cost τ : ℚ)\n',
                     'def Bound (s : ℚ) : Prop :=\n  HasRatio (((3 : ℕ) : ℚ) / ((2 : ℕ) : ℚ) - s)\n']:
            self.assertEqual(STATEMENT.count(text), 1, text)

    def test_the_trusted_statement_has_no_proof_or_escape(self):
        self.assertEqual([line for line in STATEMENT.splitlines() if line.startswith('import')], ['import Mathlib'])
        for word in ['theorem ', 'lemma ', 'instance ', 'axiom ', 'sorry', 'native_decide', 'implemented_by', '@[', 'unsafe ',
                     '#eval', 'run_cmd', 'elab ', 'macro ', 'syntax ', 'notation', 'initialize ', 'set_option', '\nmodule']:
            self.assertNotIn(word, v.strip_comments(STATEMENT))

    def test_the_provenance_pins_the_file_on_disk(self):
        provenance = json.loads((FOLDER / 'provenance.json').read_text())
        self.assertEqual(provenance['statement_sha256'], hashlib.sha256((FOLDER / 'Statement.lean').read_bytes()).hexdigest())
        self.assertEqual(PROFILES[KEY]['challenge_sha256'], provenance['statement_sha256'])
        self.assertEqual(PROFILES[KEY]['upstream_commit'], provenance['source_commit'])
        self.assertEqual(PROFILES[KEY]['lean_toolchain'], provenance['lean'])
        manifest = json.loads((v.ROOT / PROFILES[KEY]['manifest_file']).read_text())
        self.assertEqual({p['name']: p['rev'] for p in manifest['packages']}['mathlib'], provenance['mathlib'])

    def test_the_files_prove_what_the_guide_says(self):
        self.assertIn('theorem not_bound {s : ℚ} (h : 1 / 2 < s) : ¬ Bound s', VALIDATION)
        self.assertEqual([LISTS.count(f'theorem {name} ') for name in ['hasRatio_of_lists', 'hasRatio_of_deterministic']], [1, 1])
        self.assertIn('theorem bound_of_kko (h : KKOStatement) : Bound (1 / 10 ^ 36)', OUTSIDE)
        self.assertNotIn('sorry', VALIDATION + LISTS + OUTSIDE + (FOLDER / 'Tools.lean').read_text())


class RouteTests(unittest.TestCase):
    def test_the_profile(self):
        p = PROFILES[KEY]
        for key in ['lean_toolchain', 'manifest_file', 'tools_file', 'solution_module', 'source_roots', 'theorem_names']:
            self.assertEqual(p[key], PROFILES['union-closed'][key])
        self.assertEqual((p['bound_kind'], p['maximum'], p['runner'], p['lake_workers_start']), ('saving', '1/2', 'github-split', 3))
        # No outside package: a deleted repository of somebody else must not stop the board (Lead, 2027-01-02).
        self.assertNotIn('solution_dependencies', p)
        v.check_incore_profile(p)

    def test_the_target(self):
        target = lambda fraction: (STATEMENT + '\n-- Big O Speedrun exact-bound target; generated from validated integers.\n'
                                   f'theorem Race.bound : BigOSpeedrun.MetricTSP.Bound ({fraction}) := by\n  sorry\n')
        self.assertEqual(s.challenge_source(s.parse_body(body())), target('(1 : ℚ) / 1000'))
        self.assertEqual(s.challenge_source(s.parse_body(body('0'))), target('(0 : ℚ) / 1'))

    def test_a_bound_in_another_form_stops_before_the_build(self):
        ours = s.challenge_source(s.parse_body(body('1/1000')))
        self.assertTrue(statement_form.other_form(ours.replace('(1 : ℚ) / 1000', '(2 : ℚ) / 2000'), ours))
        self.assertFalse(statement_form.other_form(ours, ours))

    def test_the_form(self):
        for good in ['0', '1/2', '1/1' + '0' * 36, '109/5' + '0' * 35, '278621/1' + '0' * 23]:
            self.assertEqual(s.parse_body(body(good))['bound'], good)
        for bad in ['501/1000', '1', '3/2']:
            with self.subTest(bad=bad), self.assertRaisesRegex(ValueError, 'outside the problem range'):
                s.parse_body(body(bad))
        for bad in ['-1/2', '0.001', '2/4', '1/1' + '0' * 40, '10^-36']:
            with self.subTest(bad=bad), self.assertRaises(ValueError):
                s.parse_body(body(bad))

    def test_a_larger_saving_is_better(self):
        self.assertIn(KEY, s.OTHER)
        self.assertIn(KEY, s.HIGHER)
        self.assertNotIn(KEY, s.ZERO_REFUSED | set(s.PROVED) | set(s.FLOOR) | set(s.WHOLE))
        self.assertEqual(s.range_end(KEY), Fraction(0))
        record = lambda score, lean=True: {'score': score, 'score_relation': 'attained', 'any_lean_verified_at_bound': lean}
        run = lambda bound, rec: s.qualifies_for_run(s.parse_body(body(bound)), rec)
        self.assertTrue(run('1/1000', record('1/2000')))
        self.assertFalse(run('1/2000', record('1/1000')))
        self.assertFalse(run('1/1000', record('1/1000')))             # a tie with a Lean Verified row
        self.assertTrue(run('0', record('0', lean=False)))            # no Lean Verified row: also the classic ratio 3/2 runs
        self.assertFalse(run('0', record('0')))

    def test_the_record_reads_the_site_family(self):
        files = {'src/lib/other-bounds.json': json.dumps({'families': [{'slug': KEY, 'direction': 'higher', 'claims': [
                     {'handle': 'paper', 'value': '1/1000', 'evidence': 'claimed'}]}]}).encode(),
                 'data/direct-other.json': json.dumps({'boards': {'other-' + KEY: {'claims': [
                     {'handle': 'direct-issue-1', 'value': '1/2000', 'evidence': 'lean-verified', 'url': 'u1'}]}}}).encode(),
                 'data/prove2me.json': None}
        with unittest.mock.patch.object(s, 'site_files', return_value=('f' * 40, files)):
            record = s.other_record(KEY, 'u-new')
            self.assertEqual((record['score'], record['leader_ids'], record['problem_id']), ('1/2000', ['direct-issue-1'], 'other/' + KEY))
            record = s.other_record(KEY, 'u1')     # a Claimed row never gates
            self.assertEqual((record['score'], record['any_lean_verified_at_bound']), ('0', False))

    def test_the_route_is_open(self):
        self.assertNotIn(KEY, s.CLOSED)
        self.assertIn(f'sidorenko, {KEY}]', (v.ROOT / '.github/ISSUE_TEMPLATE/lean-submission.yml').read_text())
        self.assertEqual(smoke.TSP_KEY, KEY)
        self.assertEqual(s.board_line(KEY), 'Metric TSP approximation ratio board: https://bigospeedrun.com/other/' + KEY)


class ConverterTests(unittest.TestCase):
    """scripts/convert_closure.py reads and writes text only."""
    def convert(self, files, packages, main):
        with tempfile.TemporaryDirectory() as tmp:
            tmp = Path(tmp)
            for name, text in files.items():
                path = tmp / name; path.parent.mkdir(parents=True, exist_ok=True); path.write_text(text)
            (tmp / 'packages.json').write_text(json.dumps([dict(p, folder=str(tmp / p['folder'])) for p in packages]))
            subprocess.run([sys.executable, str(v.ROOT / 'scripts/convert_closure.py'), str(tmp / 'packages.json'), str(tmp / 'out'), main],
                           check=True, capture_output=True)
            return {str(p.relative_to(tmp / 'out')): p.read_text() for p in (tmp / 'out').rglob('*') if p.is_file()}

    def test_only_the_import_closure_with_new_import_names_and_the_options(self):
        out = self.convert({
            'a/Mine/Main.lean': '/- import Lib.InComment -/\nmodule -- a comment\n\npublic import Mathlib.Data.Nat.Log\n'
                                'public meta import Lib.Used -- why\nimport all Mine.Help\n\n/-! import Lib.Unused -/\nimport_like\n',
            'a/Mine/Help.lean': 'import Mathlib\ndef help := 1\n', 'a/Mine/Unused.lean': 'import Nowhere\n',
            'b/Lib/Used.lean': '/- (c) Author -/\nimport Lib.Deep\n\ntheorem t : True := trivial\n', 'b/Lib/Deep.lean': 'def deep := 1\n',
            'b/Lib/Unused.lean': ''},
            [{'folder': 'a', 'roots': ['Mine'], 'options': {}},
             {'folder': 'b', 'roots': ['Lib'], 'options': {'autoImplicit': True, 'maxSynthPendingDepth': 3}, 'note': 'Changed. Source: b'}], 'Mine.Main')
        self.assertEqual(out, {
            'Submission/Mine/Main.lean': '/- import Lib.InComment -/\nmodule -- a comment\n\npublic import Mathlib.Data.Nat.Log\n'
                                         'public meta import Submission.Lib.Used -- why\nimport all Submission.Mine.Help\n\n'
                                         '/-! import Lib.Unused -/\nimport_like\n',
            'Submission/Mine/Help.lean': 'import Mathlib\ndef help := 1\n',
            'Submission/Lib/Used.lean': '-- Changed. Source: b\n/- (c) Author -/\nimport Submission.Lib.Deep\n\nset_option autoImplicit true\n'
                                        'set_option maxSynthPendingDepth 3\n\ntheorem t : True := trivial\n',
            'Submission/Lib/Deep.lean': '-- Changed. Source: b\n\nset_option autoImplicit true\nset_option maxSynthPendingDepth 3\ndef deep := 1\n'})
        self.assertNotIn('solution_dependencies', PROFILES[KEY])


if __name__ == '__main__':
    unittest.main()

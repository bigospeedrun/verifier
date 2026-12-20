"""Frankl's union-closed sets conjecture (task 66e56b49, Lead GO 2026-12-19): the trusted statement, profile, target
and gates of the direct route, on Lean v4.36.0.

The statement copies IsUnionClosed of google-deepmind/formal-conjectures 836bc681 (FormalConjectures/Wikipedia/
UnionClosed.lean, Apache-2.0) into our namespace, and the target is that file's union_closed.variants.yu with Yu's
constant replaced by the submitted rational. The pinned file is not in this repository; these tests pin our copy of
its lines (provenance.json has the hashes of the original and of the extract) and the text of the target, offline."""

from fractions import Fraction
import hashlib
import json
from pathlib import Path
import sys
import unittest
import unittest.mock

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'scripts'))
import submissions as s
import verifier as v

KEY = 'union-closed'
FOLDER = v.ROOT / 'challenges/other-union-closed'
DIRECT = json.loads((v.ROOT / 'profiles/direct.json').read_text())[KEY]
PROVENANCE = json.loads((FOLDER / 'provenance.json').read_text())
MATHLIB = 'fc4f59e577feb1a4956671bc04ac18aaaf8cd842'

# Lines 34-41 and 227 of FormalConjectures/Wikipedia/UnionClosed.lean at 836bc681 (provenance extracted_sha256).
FC_EXTRACT = '''open Finset

variable {n : Type*} [DecidableEq n] {A : Finset (Finset n)}

namespace UnionClosed

abbrev IsUnionClosed (A : Finset (Finset n)) : Prop :=
  ∀ᵉ (X ∈ A) (Y ∈ A), X ∪ Y ∈ A

end UnionClosed
'''
# Lines 74-79 of the same file: union_closed.variants.yu.
FC_YU = '''theorem union_closed.variants.yu
    [Nonempty n]
    (h_ne_singleton_empty : A ≠ {∅})
    (h_union_closed : IsUnionClosed A) :
    ∃ i : n, (0.38234 : ℚ) * #A ≤ #{x ∈ A | i ∈ x} := by
  sorry
'''


def body(bound='1196/3125'):
    return ('### Problem\n\nunion-closed\n\n### Repository URL\n\nhttps://github.com/bigospeedrun/verifier-smoke-union-closed\n\n'
            f'### Commit SHA\n\n{"a" * 40}\n\n### Bound\n\n{bound}\n')


class StatementTests(unittest.TestCase):
    def setUp(self):
        self.statement = (FOLDER / 'Statement.lean').read_text()

    def test_lines_10_to_19_are_the_formal_conjectures_lines_with_our_namespace(self):
        self.assertEqual(hashlib.sha256(FC_EXTRACT.encode()).hexdigest(), PROVENANCE['extracted_sha256'])
        lines = self.statement.split('\n')
        ours = '\n'.join(lines[9:19]) + '\n'
        self.assertEqual(PROVENANCE['local_lines'], '10-19')
        self.assertEqual(ours, FC_EXTRACT.replace('namespace UnionClosed', 'namespace BigOSpeedrun.UnionClosed')
                                         .replace('end UnionClosed', 'end BigOSpeedrun.UnionClosed'))
        # Nothing follows the copied lines, and before them come only the import and the header comment.
        self.assertEqual(self.statement.split('\n')[19:], [''])
        self.assertEqual(lines[0], 'import Mathlib')
        head = '\n'.join(lines[1:9])
        self.assertTrue(head.strip().startswith('/-!') and head.strip().endswith('-/'), head)
        self.assertEqual((PROVENANCE['source_commit'], PROVENANCE['original_path'], PROVENANCE['license']),
                         ('836bc68103eb087a7f5c480da2d3be9f6392c6ff', 'FormalConjectures/Wikipedia/UnionClosed.lean', 'Apache-2.0'))
        self.assertEqual(DIRECT['upstream_commit'], PROVENANCE['source_commit'])

    def test_the_trusted_statement_has_no_proof_or_escape(self):
        self.assertEqual([line for line in self.statement.splitlines() if line.startswith('import')], ['import Mathlib'])
        self.assertEqual(self.statement.count('abbrev '), 1)
        for word in ['theorem ', 'lemma ', 'def ', 'instance ', 'axiom ', 'sorry', 'native_decide', 'implemented_by',
                     '@[extern', 'unsafe ', '#eval', 'run_cmd', 'elab ', 'macro ', 'syntax ', 'initialize ', 'ofReduceBool',
                     'set_option', 'module']:
            self.assertNotIn(word, self.statement)

    def test_the_provenance_pins_the_file_on_disk(self):
        raw = (FOLDER / PROVENANCE['local_path']).read_bytes()
        self.assertEqual(PROVENANCE['local_sha256'], hashlib.sha256(raw).hexdigest())
        self.assertEqual(PROVENANCE['local_git_blob'], hashlib.sha1(b'blob %d\0' % len(raw) + raw).hexdigest())
        self.assertEqual(DIRECT['challenge_sha256'], PROVENANCE['local_sha256'])
        self.assertEqual(DIRECT['challenge_sha256'], v.digest(v.ROOT / DIRECT['challenge_file']))
        self.assertEqual(PROVENANCE['mathlib'], MATHLIB)
        for name in ['LICENSE', 'NOTICE', 'README.md', 'Validation.lean']:
            self.assertTrue((FOLDER / name).is_file(), name)
        self.assertIn('Apache License', (FOLDER / 'LICENSE').read_text())

    def test_the_controls(self):
        validation = (FOLDER / 'Validation.lean').read_text()
        self.assertTrue(validation.startswith('import Statement\n'))
        self.assertNotIn('sorry', validation)
        self.assertIn('def Target (c : ℚ) : Prop :=\n'
                      '  ∀ (n : Type) [DecidableEq n] [Nonempty n] (A : Finset (Finset n)), A ≠ {∅} → IsUnionClosed A →\n'
                      '    ∃ i : n, c * #A ≤ #{x ∈ A | i ∈ x}\n', validation)
        for line in ['theorem target_zero : Target 0', 'theorem target_mono {c c\' : ℚ} (h : c\' ≤ c) (hc : Target c) : Target c\'',
                     'theorem not_target_of_half_lt {c : ℚ} (hc : 1 / 2 < c) : ¬ Target c',
                     'theorem yu_constant : (0.38234 : ℚ) = 19117 / 50000']:
            self.assertIn(line, validation)


class ProfileTests(unittest.TestCase):
    def test_the_direct_profile(self):
        self.assertEqual((DIRECT['challenge_file'], DIRECT['lean_toolchain'], DIRECT['manifest_file'], DIRECT['tools_file']),
                         ('challenges/other-union-closed/Statement.lean', 'leanprover/lean4:v4.36.0',
                          'profiles/v4.36.0-lake-manifest.json', 'profiles/tools-incore-v4.36.0.json'))
        self.assertEqual((DIRECT['solution_module'], DIRECT['source_roots'], DIRECT['theorem_names']),
                         ('Submission', ['Submission'], ['Race.bound']))
        self.assertEqual((DIRECT['bound_kind'], DIRECT['maximum']), ('frequency', '1/2'))
        for key in ['runner', 'source_lean_options', 'auto_implicit', 'nanoda']:
            self.assertNotIn(key, DIRECT)

    def test_the_manifest_is_mathlib_v4_36_0_and_its_own_dependencies(self):
        manifest = json.loads((v.ROOT / DIRECT['manifest_file']).read_text())
        self.assertEqual(manifest['name'], 'Verifier')
        revs = {p['name']: (p['rev'], p['inherited']) for p in manifest['packages']}
        self.assertEqual(revs, {
            'mathlib': (MATHLIB, False),
            'plausible': ('054b228ce0ac61d767c6e71ba73a24728f191b72', True),
            'LeanSearchClient': ('4fb58e749ef3fc0395fe274f6cab70c2ea85f1c9', True),
            'importGraph': ('8370c640afcd1cc3fb1cb9bf1560cc66eafee5e0', True),
            'proofwidgets': ('2f0f3520daeac2d9310ff25b7a877a0e5cdaa203', True),
            'aesop': ('66ff77cf0c4c898799e4b94d14db55f7a02d0c5a', True),
            'Qq': ('ff055a2fcc835935e0ae607339b455a5f5896b4b', True),
            'batteries': ('b4b25a3886a16daacaf6615c2eea7170a6e8f458', True),
            'Cli': ('50810f72af7618bee62fe9800dc26e806c188703', True)})
        mathlib = manifest['packages'][0]
        self.assertEqual((mathlib['url'], mathlib['inputRev'], mathlib['scope']),
                         ('https://github.com/leanprover-community/mathlib4.git', MATHLIB, ''))
        self.assertIn(f'rev = "{MATHLIB}"', v.lakefile(['Submission'], DIRECT['manifest_file']))

    def test_the_tools_are_the_v4_35_pins_with_the_patches_of_tools_json(self):
        # The standalone tools file, kept for a rollback since the board moved to tools-incore-v4.36.0.json (task
        # 49290141; test_incore.py holds that file to these pins).
        tools = json.loads((v.ROOT / 'profiles/tools-v4.36.0.json').read_text())
        v35 = json.loads((v.ROOT / 'profiles/tools-v4.35.0.json').read_text())
        plain = json.loads((v.ROOT / 'profiles/tools.json').read_text())
        # Comparator e3dcf30 (archived upstream; its last commit) and the lean4export of its own lake-manifest, 5a9a355.
        self.assertEqual((tools['comparator'], tools['lean4export']),
                         ('e3dcf3083fc53d44b27a4431fabf7d43181583f5', '5a9a355dc6c5fd82b69058d433e2ae2e8dfbf8fe'))
        self.assertEqual({k: tools[k] for k in v35}, v35)
        self.assertEqual({k: tools[k] for k in ['lean4export_patches', 'lean4export_identity_patches', 'comparator_nanoda_patches']},
                         {k: plain[k] for k in ['lean4export_patches', 'lean4export_identity_patches', 'comparator_nanoda_patches']})
        self.assertEqual(set(tools), set(plain))


class RouteTests(unittest.TestCase):
    def test_the_target_is_yu_with_the_constant_replaced(self):
        source = s.challenge_source(s.parse_body(body(), smoke=True))
        base = (FOLDER / 'Statement.lean').read_text()
        self.assertTrue(source.startswith(base))
        target = source[len(base):]
        self.assertEqual(target, '\n-- Big O Speedrun exact-bound target; generated from validated integers.\n'
                                 'theorem Race.bound\n'
                                 '    [Nonempty n]\n'
                                 '    (h_ne_singleton_empty : A ≠ {∅})\n'
                                 '    (h_union_closed : BigOSpeedrun.UnionClosed.IsUnionClosed A) :\n'
                                 '    ∃ i : n, ((1196 : ℚ) / 3125) * #A ≤ #{x ∈ A | i ∈ x} := by\n'
                                 '  sorry\n')
        # The three changes from formal-conjectures' text, and no other.
        theorem = target.split('\n', 2)[2]
        self.assertEqual(theorem.replace('Race.bound', 'union_closed.variants.yu')
                                .replace('BigOSpeedrun.UnionClosed.IsUnionClosed', 'IsUnionClosed')
                                .replace('((1196 : ℚ) / 3125)', '(0.38234 : ℚ)'), FC_YU)
        self.assertEqual(Fraction('0.38234'), Fraction(19117, 50000))
        self.assertTrue(s.challenge_source(s.parse_body(body('1/2'), smoke=True)).endswith(
            '    ∃ i : n, ((1 : ℚ) / 2) * #A ≤ #{x ∈ A | i ∈ x} := by\n  sorry\n'))

    def test_the_gates(self):
        self.assertIn(KEY, s.HIGHER)
        self.assertIn(KEY, s.OTHER)
        self.assertIn(KEY, s.ZERO_REFUSED)
        self.assertEqual(s.range_end(KEY), Fraction(0))
        self.assertEqual(s.MODEL_IDS[KEY], 'other/union-closed')
        self.assertEqual(s.BOARDS[KEY], ("Frankl's union-closed sets conjecture", 'other/union-closed'))
        self.assertEqual(s.bound_digits(KEY), 40)
        with self.assertRaisesRegex(ValueError, 'must be positive'):
            s.parse_body(body('0'))
        self.assertIn('target_zero', s.ZERO_NOTE[KEY])
        for bad in ['501/1000', '1', '2', '1/1']:
            with self.subTest(bad=bad), self.assertRaisesRegex(ValueError, 'outside the problem range|reduced'):
                s.parse_body(body(bad))
        for bad in ['0.38234', '-1/3', '2/4', '1 / 3', '1/0', '0/5', '1' * 41 + '/' + '3' * 41]:
            with self.subTest(bad=bad), self.assertRaises(ValueError):
                s.parse_body(body(bad))
        for good in ['1/2', '1196/3125', '19117/50000', '1/100', '1' + '0' * 38 + '/' + '3' * 40]:
            self.assertEqual(s.parse_body(body(good))['bound'], good)

    def test_a_higher_constant_is_better(self):
        record = lambda score, lean=True: {'score': score, 'score_relation': 'attained', 'any_lean_verified_at_bound': lean}
        run = lambda bound, rec: s.qualifies_for_run(s.parse_body(body(bound)), rec)
        self.assertTrue(run('1196/3125', record('19117/50000')))
        self.assertFalse(run('19117/50000', record('1196/3125')))
        self.assertFalse(run('1196/3125', record('1196/3125')))         # a tie with a Lean Verified leader
        self.assertTrue(run('1/100', record('0', lean=False)))          # no Lean Verified row: every c > 0 runs

    def test_the_record_reads_the_site_family(self):
        families = {'families': [{'slug': KEY, 'direction': 'higher', 'claims': [
            {'handle': 'paper', 'value': '2807169/6944990', 'evidence': 'claimed'}]}]}
        direct = {'boards': {'other-union-closed': {'claims': [
            {'handle': 'direct-issue-1', 'value': '1196/3125', 'evidence': 'lean-verified', 'url': 'u1'}]}}}
        files = {'src/lib/other-bounds.json': json.dumps(families).encode(), 'data/direct-other.json': json.dumps(direct).encode(),
                 'data/prove2me.json': None}
        with unittest.mock.patch.object(s, 'site_files', return_value=('f' * 40, files)):
            record = s.other_record(KEY, 'u-new')
            self.assertEqual((record['score'], record['leader_ids'], record['problem_id']),
                             ('1196/3125', ['direct-issue-1'], 'other/union-closed'))
            # A Claimed row never gates; without a Lean Verified row the gate is 0.
            record = s.other_record(KEY, 'u1')
            self.assertEqual((record['score'], record['leader_ids'], record['any_lean_verified_at_bound']),
                             ('0', ['profile-range'], False))

    def test_the_route_is_open_after_its_smoke(self):
        self.assertNotIn(KEY, s.CLOSED)
        self.assertEqual(s.envelope_model_id(KEY), 'other/union-closed')
        options = (v.ROOT / '.github/ISSUE_TEMPLATE/lean-submission.yml').read_text().split('options: [')[1].split(']')[0]
        self.assertIn(KEY, [name.strip() for name in options.split(',')])
        with self.assertRaises(ValueError) as caught:
            s.validate_submission({'schema_version': 1, 'problem': 'no-such-problem', 'bound': '1/3', 'repo_url': 'x',
                                   'commit': 'a' * 40, 'authors': []})
        self.assertIn(KEY, str(caught.exception))


if __name__ == '__main__':
    unittest.main()

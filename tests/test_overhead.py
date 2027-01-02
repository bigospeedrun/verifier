"""Matrix multiplication, the full running time behind n^(9/4) (Nil, Ask 7fbff652, 2026-12-31): the bound texts, the target,
the trusted statement and the record gate. The Lean side was built on Nil's desktop: the target of every shape at 9/4, and at
the exponent 3 a proof of every shape from the school method."""
from fractions import Fraction
import hashlib
import json
from pathlib import Path
import re
import sys
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / 'scripts'))
import overhead as o
import submissions as s

KEY, CUBIC = 'matrix-multiplication', 'matrix-multiplication-cubic'
FOLDER = ROOT / 'challenges/matrix-multiplication'
PROFILES = json.loads((ROOT / 'profiles/direct.json').read_text())
ISSUE = 'https://github.com/bigospeedrun/verifier/issues/99999'
NUMBERS = [Fraction(0), *(Fraction(i, 10) for i in range(1, 100)), *(Fraction(i * 10 ** k) for k in range(3) for i in range(10, 100))]


def sub(bound, problem=KEY):
    return {'schema_version': 1, 'problem': problem, 'bound': bound, 'repo_url': 'https://github.com/example/proof',
            'commit': '1' * 40, 'authors': []}


def record(rows):
    """The gate of a board of rows (id, score, relation or None, overhead or None, Lean Verified), after the classic row."""
    records, meta = [{'id': 'classical-baseline', 'score': '2371177/1000000'}], {'classical-baseline': {'site_tier': 'claimed'}}
    for rid, score, relation, text, lean in rows:
        r = {'id': rid, 'score': score, 'submission_url': f'https://example.org/{rid}'}
        r.update({'score_relation': relation} if relation else {}, **({'overhead': text} if text else {}))
        if lean:
            r['rerun_status'] = {'state': 'passed', 'receipt_path': f'sources/{rid}.json'}
        records.append(r)
        meta[rid] = {'site_tier': 'verified' if lean else 'claimed'}
    raw = json.dumps({'problem_id': s.MODEL_IDS[KEY], 'records': records, 'record_metadata': meta}).encode()
    with patch.object(s, 'site_snapshot', return_value=('a' * 40, raw)):
        return s.current_record(KEY, ISSUE)


OPENAI = ('openai', '9/4', None, None, True)


class BoundTests(unittest.TestCase):
    def test_the_family(self):
        self.assertEqual((len(o.SHAPES), len(o.RANK), len(NUMBERS), len(set(NUMBERS))), (203, 203, 370, 370))
        self.assertEqual([name for name, _ in o.SHAPES[:3]], ['log*', 'logloglog', 'loglog^1/4'])
        self.assertEqual([name for name, _ in o.SHAPES[-3:]], ['log loglog^-1/4', 'log/logloglog', 'log/log*'])
        # Between them (log n)^a (log log n)^b: every pair once, by a and then b, as `chain` of OverheadValidation.lean.
        pairs = [tuple(Fraction(int(n), int(d)) for n, d in re.findall(r'\(\((-?\d+) : ℝ\) / (\d+)\)', term))
                 for _, term in o.SHAPES[2:-2]]
        self.assertEqual(pairs, sorted(set(pairs)))
        self.assertTrue(all(b > 0 if a == 0 else b < 0 if a == 1 else True for a, b in pairs))
        self.assertEqual((o.SHAPES[0][1], o.SHAPES[1][1], o.SHAPES[-2][1], o.SHAPES[-1][1]),
                         ('logStar', 'logLogLog', 'logOverLogLogLog', 'logOverLogStar'))

    def test_every_key_has_one_text(self):
        texts = set()
        for rank in range(204):
            for value in NUMBERS if rank else NUMBERS[:1]:
                text = o.spell(KEY, (rank, value))
                self.assertEqual(o.parse(KEY, text), (rank, value), text)
                texts.add(text)
        self.assertEqual(len(texts), 203 * 370 + 1)

    def test_spelling(self):
        for text in ['n^9/4', 'n^9/4 2^(5 log*)', 'n^9/4 loglog^3', 'n^9/4 log^1.5', 'n^9/4 log^0+', 'n^9/4 2^(0+ log/log*)',
                     'n^9/4 2^(0.7 log^1/2)', 'n^9/4 2^(9900 log^2/3 loglog^-1/3)', 'n^9/4 2^(1 log/logloglog)']:
            self.assertEqual(s.validate_submission(sub(text))['bound'], text)
        for text in ['9/4', 'n^3', 'n^(9/4)', 'n^2.25', 'n^9/4 ', ' n^9/4', 'n^9/4\n', 'n^9/4  log^2', 'N^9/4', 'n^9/4 log', 'n^9/4 2^(log*)',
                     'n^9/4 log^0', 'n^9/4 log^1.0', 'n^9/4 log^0.10', 'n^9/4 log^1.55', 'n^9/4 log^101', 'n^9/4 log^10000', 'n^9/4 log^3/2',
                     'n^9/4 log^-1', 'n^9/4 log^2+', 'n^9/4 log^٣', 'n^9/4 2^(3 loglog)', 'n^9/4 2^(3 logloglog)', 'n^9/4 2^(3 log)',
                     'n^9/4 logloglog^2', 'n^9/4 2^(3 log^2/4)', 'n^9/4 2^(3 log^1)', 'n^9/4 2^(3 log^1/2 loglog^0)', 'n^9/4 2^(3 log^1/2 loglog^1)',
                     'n^9/4 2^(3 loglog log^1/2)', 'n^9/4 2^(3 log loglog)', 'n^9/4 2^(3 log^1/2 loglog^5/2)', 'n^9/4 log^2 loglog^1',
                     'n^9/4 2^(3 log*) x', 'sqrtloglog:6', '', None, 9, ['n^9/4']]:
            with self.assertRaises(ValueError, msg=repr(text)):
                s.validate_submission(sub(text))

    def test_the_order_of_the_guide(self):
        # The examples of OVERHEAD.md, best first.
        rows = re.findall(r'^\| [^|]*\| `(n\^9/4[^`]*)` \|', (FOLDER / 'OVERHEAD.md').read_text(), re.M)
        self.assertEqual(len(rows), 9)
        keys = [o.parse(KEY, text) for text in rows]
        self.assertEqual(keys, sorted(keys))


class StatementTests(unittest.TestCase):
    def setUp(self):
        self.text = (FOLDER / 'OverheadStatement.lean').read_bytes()

    def test_it_starts_with_openais_model(self):
        model = (FOLDER / 'MatrixMultiplication.lean').read_bytes()
        self.assertTrue(self.text.startswith(model + b'\n/-! Big O Speedrun: '))
        ours = self.text[len(model):].decode()
        for word in ['sorry', 'theorem ', 'lemma ', 'axiom ', 'instance ', 'import ', 'set_option', 'macro ', 'elab ', 'opaque ', '@[']:
            self.assertNotIn(word, ours)
        self.assertEqual(re.findall(r'^(?:noncomputable )?def (\w+)', ours, re.M),
                         ['log', 'logLog', 'logLogLog', 'logStar', 'logPower', 'logOverLogLogLog', 'logOverLogStar', 'Attained',
                          'Bound', 'BoundForEvery'])

    def test_the_library_file_has_the_same_definitions(self):
        # OverheadForLibrary.lean is for a proof on OpenAI's library. It must be our part of the statement, with only the real number 2
        # written as OpenAI's helper constant (docs/execution.md, copied statements). Comparator accepted it on 2026-12-31 (desktop).
        namespace = 'namespace BigOSpeedrun.MatrixMultiplicationOverhead\n'
        library = (FOLDER / 'OverheadForLibrary.lean').read_text()
        head, ours = library.split(namespace)
        self.assertEqual(re.findall(r'^import .*$', head, re.M), ['import OAI.LinearAlgebra.MatrixMultiplication.Model'])
        two = re.findall(r'\n/-- The real number 2\..*?-/\nlocal notation "two" =>\n.*?\n.*?\n', ours, re.S)
        self.assertEqual(len(two), 1)
        self.assertTrue(two[0].endswith('\n  (@OfNat.ofNat ℝ (nat_lit 2)\n    (@instOfNatAtLeastTwo ℝ (nat_lit 2) Real.instNatCast '
                                        'OAI.MatrixMultiplication.Arithmetic.complexAlpha._proof_1))\n'))
        # A plain 2 in one of the definitions makes another helper constant, and Comparator refuses the proof.
        code = re.sub(r'/--.*?-/', '', ours.replace(two[0], ''), flags=re.S)
        self.assertNotRegex(code, r'(?<![\w.])2(?![\w.])')
        ours = ours.replace(two[0], '').replace('Real.logb two', 'Real.logb 2').replace('two ^ (C * M n)', '(2 : ℝ) ^ (C * M n)')
        self.assertEqual(ours, self.text.decode().split(namespace)[1])

    def test_the_profiles(self):
        self.assertEqual(PROFILES[KEY], PROFILES[CUBIC])
        self.assertEqual(PROFILES[KEY]['challenge_sha256'], hashlib.sha256(self.text).hexdigest())
        for field in ['lean_toolchain', 'manifest_file', 'tools_file', 'runner', 'theorem_names', 'solution_module', 'source_roots']:
            self.assertEqual(PROFILES[KEY][field], PROFILES['dft'][field])

    def test_the_target(self):
        for problem, exponent in [(KEY, '((9 : ℝ) / 4)'), (CUBIC, '((3 : ℝ) / 1)')]:
            r = 'n^9/4' if problem == KEY else 'n^3'
            for tail, claim in [('', f'Attained {exponent}'), (' 2^(0.7 log*)', f'Bound {exponent} logStar ((7 : ℝ) / 10)'),
                                (' log^0+', f'BoundForEvery {exponent} (logPower ((0 : ℝ) / 1) ((1 : ℝ) / 1))'),
                                (' 2^(20 log^1/2 loglog^-1/3)', f'Bound {exponent} (logPower ((1 : ℝ) / 2) ((-1 : ℝ) / 3)) ((20 : ℝ) / 1)')]:
                self.assertEqual(s.challenge_source(sub(r + tail, problem)),
                                 self.text.decode() + '\n-- Big O Speedrun exact-bound target; generated from the parsed bound.\n'
                                 'open BigOSpeedrun.MatrixMultiplicationOverhead\n\n'
                                 f'theorem Race.bound : {claim} := by\n  sorry\n')
        # The guide shows the targets that the code writes.
        guide = (FOLDER / 'OVERHEAD.md').read_text()
        shown = re.findall(r'^(theorem Race\.bound : .*? := by) \.\.\. +-- (.*)$', guide, re.M)
        self.assertEqual(len(shown), 3)
        for line, bound in shown:
            self.assertIn(line + '\n', o.target(KEY, bound))

    def test_the_test_key_takes_only_its_own_exponent(self):
        self.assertEqual(s.validate_submission(sub('n^3 log^2', CUBIC))['bound'], 'n^3 log^2')
        for problem, bound in [(CUBIC, 'n^9/4 log^2'), (KEY, 'n^3 log^2')]:
            with self.assertRaises(ValueError):
                s.validate_submission(sub(bound, problem))
        # It is no board: closed for good, with no model of its own and no gate.
        self.assertIn(CUBIC, s.CLOSED)
        self.assertNotIn(CUBIC, s.MODEL_IDS)
        self.assertEqual(s.envelope_model_id(CUBIC), 'closed/' + CUBIC)
        with self.assertRaises(KeyError):
            with patch.object(s, 'site_snapshot', return_value=('a' * 40, b'{"problem_id": "x"}')):
                s.current_record(CUBIC, ISSUE)


class GateTests(unittest.TestCase):
    def runs(self, rows, bound):
        return s.qualifies_for_run(s.validate_submission(sub(bound)), record(rows))

    def test_every_bound_runs_against_openais_row(self):
        gate = record([OPENAI])
        self.assertEqual((gate['score'], gate['score_relation'], gate['leader_ids']), ('9/4', 'attained', ['openai']))
        self.assertNotIn('overhead', gate)
        for bound in ['n^9/4', 'n^9/4 2^(9900 log/log*)', 'n^9/4 log^0+']:
            self.assertTrue(self.runs([OPENAI], bound), bound)
            self.assertTrue(self.runs([], bound), bound)

    def test_only_a_better_bound_runs(self):
        rows = [OPENAI, ('log3', '9/4', 'attained', 'n^9/4 log^3', True), ('half', '9/4', 'attained', 'n^9/4 2^(2 log^1/2)', True),
                ('claim', '9/4', 'attained', 'n^9/4 log^1', False)]
        gate = record(rows)
        self.assertEqual((gate['overhead'], gate['leader_ids']), ('n^9/4 log^3', ['log3']))
        for bound, runs in [('n^9/4', True), ('n^9/4 loglog^9900', True), ('n^9/4 log^2.9', True), ('n^9/4 log^0+', True), ('n^9/4 log^3', False),
                            ('n^9/4 log^3.1', False), ('n^9/4 2^(0+ log^1/5)', False), ('n^9/4 2^(0+ loglog^4/3)', False)]:
            self.assertEqual(self.runs(rows, bound), runs, bound)
        # "0+" beats every number of its shape, and nothing beats n^(9/4).
        self.assertFalse(self.runs([OPENAI, ('zero', '9/4', 'attained', 'n^9/4 log^0+', True)], 'n^9/4 log^0.1'))
        for bound in ['n^9/4', 'n^9/4 2^(0+ log*)']:
            self.assertFalse(self.runs([OPENAI, ('all', '9/4', 'attained', 'n^9/4', True)], bound))

    def test_a_row_that_the_gate_cannot_read_is_an_error(self):
        with self.assertRaises(ValueError):
            record([OPENAI, ('bad', '9/4', 'attained', 'n^9/4 log^1.0', True)])
        with self.assertRaises(ValueError):
            self.runs([('open', '9/4', 'strict-upper-bound', None, True)], 'n^9/4')


class OpenTests(unittest.TestCase):
    def test_the_route_is_open_and_the_test_key_is_not(self):
        self.assertNotIn(KEY, s.CLOSED)
        self.assertIn(CUBIC, s.CLOSED)
        form = (ROOT / '.github/ISSUE_TEMPLATE/lean-submission.yml').read_text()
        self.assertIn('union-closed, matrix-multiplication, walsh-hadamard-depth-two, sidorenko, metric-tsp]', form)
        self.assertNotIn(CUBIC, form)


if __name__ == '__main__':
    unittest.main()

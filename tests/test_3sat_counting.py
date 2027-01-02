"""3-SAT with the full running time: the upstream rerun profile of Anthropic's proof (Lead, 2027-01-01, task 9c5ffa5a).
The challenge is eth/MainResults.lean of anthropics/formal-math, byte for byte, one comment of ours, and the two theorems
of their eth/Challenge.lean, byte for byte. Lean v4.33.1 on their pins. Closed: only a maintainer runs it."""
import hashlib
import json
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'scripts'))
import verifier as v

PROFILE = json.loads((v.ROOT / 'profiles/3sat-counting.json').read_text())
FOLDER = v.ROOT / 'challenges/3sat-counting'
PROVENANCE = json.loads((FOLDER / 'provenance.json').read_text())
ETH, ETH_COMMIT = 'https://github.com/anthropics/formal-math', '16a5ce41304fcdaea4e0be7c132e1c361dc26da5'
# The [leanOptions] of eth/lakefile.toml at ETH_COMMIT.
ETH_OPTIONS = {'autoImplicit': False, 'relaxedAutoImplicit': False, 'pp.unicode.fun': True, 'exponentiation.threshold': 2048}
TARGETS = ['MainResults.ethIsFalse', 'MainResults.mainTheorem']
REQUEST = {'repo_url': ETH, 'commit': ETH_COMMIT, 'challenge_file': 'challenges/3sat-counting/Challenge.lean',
           'theorem_names': ','.join(TARGETS), 'lean_toolchain': 'leanprover/lean4:v4.33.1'}


def git_blob(data):
    return hashlib.sha1(b'blob %d\0' % len(data) + data).hexdigest()


def sha256(data):
    return hashlib.sha256(data).hexdigest()


class FrozenFilesTests(unittest.TestCase):
    def test_the_challenge_is_their_definitions_one_comment_and_their_two_theorems(self):
        data = (v.ROOT / PROFILE['challenge_file']).read_bytes()
        self.assertEqual({sha256(data)}, {PROFILE['challenge_sha256'], PROVENANCE['sha256']})
        main, chal = PROVENANCE['files']
        self.assertEqual((main['original_path'], chal['original_path']), ('eth/MainResults.lean', 'eth/Challenge.lean'))
        prefix, rest = data[:main['bytes']], data[main['bytes']:]
        self.assertEqual((git_blob(prefix), sha256(prefix)), (main['git_blob'], main['sha256']))
        # Between the two parts there is one comment and nothing else.
        start = rest.index(b'/-- **The Exponential Time Hypothesis is false.**')
        comment, theorems = rest[:start].strip(), rest[start:]
        self.assertTrue(comment.startswith(b'/- Big O Speedrun') and comment.endswith(b'-/'))
        self.assertEqual((comment.count(b'/-'), comment.count(b'-/')), (1, 1))
        self.assertEqual(sha256(theorems), chal['used_sha256'])
        self.assertEqual(git_blob((FOLDER / 'LICENSE').read_bytes()), PROVENANCE['license_git_blob'])
        self.assertEqual(git_blob((FOLDER / 'NOTICE').read_bytes()), PROVENANCE['notice_git_blob'])

    def test_the_targets(self):
        text = (v.ROOT / PROFILE['challenge_file']).read_text()
        self.assertEqual([line for line in text.splitlines() if line.startswith('import')], ['import Mathlib'])
        code = v.strip_comments(text)
        self.assertEqual(code.count('sorry'), 2)
        self.assertIn('theorem MainResults.ethIsFalse : MainResults.ETHIsFalse := by\n  sorry', code)
        self.assertIn('theorem MainResults.mainTheorem : MainResults.MainTheorem := by\n  sorry', code)
        # The exponent of the board row: C * min(k m/sqrt(log m), k^2 n log log n/sqrt(log n)), base 2, rounded down.
        self.assertIn('(k : ℝ) ^ 2 * n * lg (lg n) / Real.sqrt (lg n)', code)
        self.assertIn('(k : ℝ) * m / Real.sqrt (lg m)', code)
        self.assertIn('⌊(2 : ℝ) ^ ((C : ℝ) * min (expM k m) (expN k n))⌋₊', code)
        self.assertEqual(PROFILE['theorem_names'], TARGETS)
        self.assertEqual(PROVENANCE['theorems'], TARGETS)
        # The board's score. The site stores the full running time apart from it (the overhead of the row).
        self.assertEqual((PROFILE['bound'], PROFILE['score_relation']), ('1/2', 'attained'))
        self.assertEqual(set(PROFILE['permitted_axioms']), set(v.AXIOMS))

    def test_pins(self):
        self.assertEqual((PROFILE['tools_file'], PROFILE['manifest_file']),
                         ('profiles/anthropic-tools.json', 'profiles/anthropic-lake-manifest.json'))
        revs = {p['name']: p['rev'] for p in json.loads((v.ROOT / PROFILE['manifest_file']).read_text())['packages']}
        self.assertEqual(revs, {'mathlib': '0df444a360eaa60ab8c11dca51a86af692955474',
                                'plausible': 'b7eb3304aeae834b12dda98993a37f6a41f6f0bb',
                                'LeanSearchClient': '5f4d51b81cbd3f6b32b156bfad9056621a040404',
                                'importGraph': '16f02aa7642864af59f1ff0e384a015994db9118',
                                'proofwidgets': '4be2e3d5087eeb272cf5a8853b8f9dd025ef5957',
                                'aesop': '3448c0bcc5ce01b2d1546e483ec3620e32df3d0e',
                                'Qq': '92c15be17b7caf78c2ad767ec40f89052d908d81',
                                'batteries': '4488d40d070b9700d4d5a6aa342f0d40c31b2a2d',
                                'Cli': '6130a47896ce867c6a4a55373441e59e565bad0f'})
        self.assertEqual(PROVENANCE['mathlib'], revs['mathlib'])

    def test_every_source_comes_from_their_commit(self):
        self.assertEqual((PROFILE['upstream_repo'], PROFILE['upstream_commit'], PROFILE['source_subdir'], PROFILE['solution_module'],
                          PROFILE['source_roots']),
                         (ETH, ETH_COMMIT, 'eth', 'Solution', ['MainResults', 'Solution']))
        self.assertNotIn('auto_implicit', PROFILE)  # the default, false, as in their lakefile
        deps = PROFILE['solution_dependencies']
        self.assertEqual({(d['repo_url'], d['commit'], d['license']) for d in deps}, {(ETH, ETH_COMMIT, 'Apache-2.0')})
        self.assertEqual([d['source_subdir'] for d in deps],
                         ['eth/proof/' + s for s in ['statements', 'machines', 'networks', 'threesat', 'consequences',
                                                     'sparsification', 'rates', 'variables', 'maintheorem']])
        self.assertTrue(all(d['lean_options'] == ETH_OPTIONS and 'patch_file' not in d for d in deps))
        self.assertNotIn('source_lean_options', PROFILE)
        roots = v.build_roots(PROFILE)
        self.assertEqual(len(roots), len(set(roots)))
        # Their own statement file with `sorry` is never a source of the solution.
        self.assertNotIn('Challenge', roots)


class RequestTests(unittest.TestCase):
    def test_the_maintainer_request_selects_this_profile(self):
        self.assertEqual(v.validate_request(dict(REQUEST)), (PROFILE, TARGETS))

    def test_other_toolchains_and_names_are_refused(self):
        with self.assertRaisesRegex(ValueError, 'toolchain'):
            v.validate_request(dict(REQUEST, lean_toolchain='leanprover/lean4:v4.34.1'))
        for name in ['MainResults.MainTheorem', 'CountedRoute.mainTheoremHolds', 'Race.bound']:
            with self.assertRaisesRegex(ValueError, 'theorem_names'):
                v.validate_request(dict(REQUEST, theorem_names=name))

    def test_the_route_of_the_board_is_unchanged(self):
        direct = json.loads((v.ROOT / 'profiles/direct.json').read_text())
        self.assertEqual(direct['3sat']['challenge_file'], 'challenges/3sat/VerifierStatement.lean')
        self.assertFalse([k for k, p in direct.items() if isinstance(p, dict) and p.get('challenge_file') == PROFILE['challenge_file']])


if __name__ == '__main__':
    unittest.main()

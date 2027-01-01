import json
import hashlib
import os
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'scripts'))
import verifier as v


class SolutionDependencyTests(unittest.TestCase):
    def test_pinned_source_dependency_is_staged_hashed_and_audited(self):
        request = {'repo_url': 'https://github.com/openai/math',
                   'commit': 'fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb',
                   'challenge_file': 'challenges/matrix-multiplication/MatrixMultiplication.lean',
                   'theorem_names': 'OAI.MatrixMultiplication.complex_omega_le_nine_quarters',
                   'lean_toolchain': 'leanprover/lean4:v4.34.1'}
        calls = []
        def clone(url, sha, dest, label, **kwargs):
            calls.append((url, sha, kwargs))
            files = ({'lean/OAI/LinearAlgebra/MatrixMultiplication/Main.lean': 'import FixedPointTheorems.brouwer\n',
                      'lean/OAI/Unrelated.lean': 'axiom bad : False\n'} if label == 'submission' else
                     {'FixedPointTheorems/brouwer.lean': 'import Mathlib\n',
                      'FixedPointTheorems/brouwer.olean': 'untrusted object',
                      'lakefile.lean': 'untrusted build code'})
            for name, data in files.items():
                p = dest / name; p.parent.mkdir(parents=True, exist_ok=True); p.write_text(data)
        def tree(args, **kwargs):
            root = Path(args[2])
            return b''.join(f'100644 blob {"a"*40}\t{p.relative_to(root)}\0'.encode()
                            for p in root.rglob('*') if p.is_file())
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp); event = root / 'event.json'; event.write_text(json.dumps({'inputs': request}))
            with patch.object(v, 'ART', root / 'artifacts'), patch.object(v, 'WORK', root / 'work'), \
                 patch.object(v, 'command') as commands, patch.object(v, 'clone', side_effect=clone), patch.object(v.subprocess, 'check_output', side_effect=tree), \
                 patch.dict(os.environ, GITHUB_EVENT_PATH=str(event), BOS_REQUEST_PATH=str(event), BOS_SPLIT=''):
                v.prepare()
                receipt = v.receipt()
                self.assertFalse(receipt['test_only'])
                self.assertEqual(receipt['solution_dependencies'][0]['commit'], '770940ddf9878cf61952ed53d910b92bca841838')
                hashes = json.loads((root / 'artifacts/source-sha256.json').read_text())
                self.assertEqual(set(hashes), {'OAI/LinearAlgebra/MatrixMultiplication/Main.lean', 'FixedPointTheorems/brouwer.lean'})
                self.assertIn('FixedPointTheorems', (root / 'work/stage/lakefile.toml').read_text())
                self.assertEqual(len(calls), 2)
                self.assertEqual(commands.call_count, 2)
                dep=receipt['solution_dependencies'][0]
                self.assertEqual(v.digest(v.ROOT / dep['patch_file']),dep['patch_sha256'])
                self.assertIn('--check',commands.call_args_list[0].args[0])
                self.assertTrue(calls[0][2]['sparse_paths'])
                control = json.loads((root / 'work/control/lean.json').read_text())
                self.assertEqual(set(control['permitted_axioms']), {'propext', 'Classical.choice', 'Quot.sound'})

    def test_integer_multiplication_mvp593_rerun_profile(self):
        # Verifier issue 363 (Lead 2026-12-13): Max Petersen's uniform_bound against OpenAI's pinned statement. The challenge is
        # the 2026-11-25 byte copy (sha256 29701b0c...) plus one root theorem line; the package's three source folders come from
        # one pinned commit (two of them as same-repo solution dependencies), with no patch and no per-root Lean option.
        # Second rerun (Lead 2026-12-14): branch intmult of mvp593/math at 224c1fe8, the package at the repository root,
        # LeanArchitect dropped, StrongPNT and PrimeNumberTheoremAnd as OpenAI's patched Erdos970 copies.
        profile = json.loads((v.ROOT / 'profiles/integer-multiplication-mvp593.json').read_text())
        challenge = (v.ROOT / profile['challenge_file']).read_bytes()
        self.assertEqual(v.digest(v.ROOT / profile['challenge_file']), profile['challenge_sha256'])
        cut = challenge.index(b'\nend OAI\n') + len(b'\nend OAI\n')
        self.assertEqual(hashlib.sha256(challenge[:cut]).hexdigest(), profile['upstream_challenge_sha256'])
        self.assertEqual(profile['upstream_challenge_sha256'], '29701b0ccef385b102bc3193484d9e0a5ecde3ec0005233bd87806d570413607')
        tail = challenge[cut:].decode()
        self.assertEqual(tail.count('\ntheorem '), 1)
        self.assertIn('theorem uniform_bound : OAI.Computability.NearSquareRoot.UniformWorstCaseSpec := by\n  sorry\n', tail)
        self.assertEqual(profile['theorem_names'], ['uniform_bound'])
        self.assertEqual(profile['solution_module'], 'Submission')
        self.assertEqual(set(profile['permitted_axioms']), {'propext', 'Classical.choice', 'Quot.sound'})
        pin = ('https://github.com/mvp593/math', '224c1fe8b061bbec4d823eed8bffd802318bfe35')
        deps = profile['solution_dependencies']
        self.assertEqual([(d['repo_url'], d['commit']) for d in deps], [pin, pin])
        self.assertEqual([d['source_subdir'] for d in deps], ['upstream', 'intmult'])
        self.assertFalse(any('patch_file' in d or 'lean_options' in d for d in deps))
        # The submission itself is Submission.lean at the repository root: no subfolder, no sparse checkout.
        self.assertNotIn('source_subdir', profile)
        self.assertNotIn('sparse_paths', profile)
        self.assertEqual(deps[0]['source_roots'], ['OAI', 'PrimeNumberTheoremAnd', 'StrongPNT', 'AbsorptionCutoff'])
        roots = profile['source_roots'] + [r for d in deps for r in d['source_roots']]
        self.assertEqual(len(roots), len(set(roots)))
        self.assertTrue(all(v.NAME.fullmatch(r) and '.' not in r and not r.startswith('Verifier') and r not in v.RESERVED_ROOTS
                            for r in roots))
        self.assertEqual(len(deps[1]['source_roots']), 2413)
        request = json.loads((v.ROOT / 'measure/integer-multiplication-mvp593-request.json').read_text())
        self.assertTrue(request['test_only'])
        self.assertEqual((request['inputs']['repo_url'], request['inputs']['commit']), pin)
        self.assertEqual(request['inputs']['challenge_file'], profile['challenge_file'])
        self.assertEqual(request['inputs']['theorem_names'], 'uniform_bound')

    def test_integer_multiplication_factor_profile(self):
        # Step B (Lead 2026-12-31): Max Petersen's explicit rate against our own statement. The challenge is OpenAI's file, byte for byte,
        # our definitions and one target. The submission is our short file in this repository; every other source and every setting is the
        # one of the run of 14 December (test_integer_multiplication_mvp593_rerun_profile).
        profile = json.loads((v.ROOT / 'profiles/integer-multiplication-factor.json').read_text())
        before = json.loads((v.ROOT / 'profiles/integer-multiplication-mvp593.json').read_text())
        own = {'challenge_file', 'challenge_sha256', 'theorem_names', 'source_subdir', 'score_relation', 'overhead'}
        self.assertEqual({k: x for k, x in profile.items() if k not in own}, {k: x for k, x in before.items() if k not in own})
        challenge = (v.ROOT / profile['challenge_file']).read_bytes()
        self.assertEqual(v.digest(v.ROOT / profile['challenge_file']), profile['challenge_sha256'])
        cut = challenge.index(b'\nend OAI\n') + len(b'\nend OAI\n')
        self.assertEqual(hashlib.sha256(challenge[:cut]).hexdigest(), profile['upstream_challenge_sha256'])
        self.assertEqual(challenge[cut:].count(b'sorry'), 1)
        target = ('theorem Race.bound : BigOSpeedrun.IntegerMultiplication.BoundForSome ((1 : ℝ) / 2)\n'
                  '    (BigOSpeedrun.IntegerMultiplication.logLogPower ((5 : ℝ) / 6) ((1 : ℝ) / 3)) :=')
        self.assertTrue(challenge.decode().endswith(target + ' by\n  sorry\n'))
        folder = v.ROOT / profile['source_subdir']
        self.assertEqual(sorted(str(p.relative_to(folder)) for p in folder.rglob('*') if p.is_file()),
                         ['Submission.lean', 'Submission/SavingForLibrary.lean'])
        self.assertIn(target, (folder / 'Submission.lean').read_text())
        request = json.loads((v.ROOT / 'measure/integer-multiplication-factor-request.json').read_text())
        self.assertTrue(request['test_only'])
        self.assertEqual(request['inputs']['repo_url'], 'https://github.com/bigospeedrun/verifier')
        self.assertEqual((request['inputs']['challenge_file'], request['inputs']['theorem_names']), (profile['challenge_file'], 'Race.bound'))

    def test_matrix_profile_enables_only_nine_fourths(self):
        profile = json.loads((v.ROOT / 'profiles/matrix-nine-fourths.json').read_text())
        self.assertEqual(profile['theorem_names'], ['OAI.MatrixMultiplication.complex_omega_le_nine_quarters'])
        self.assertEqual(v.digest(v.ROOT / profile['challenge_file']), profile['challenge_sha256'])

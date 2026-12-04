import hashlib
import json
from pathlib import Path
import sys
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / 'scripts'))

CHALLENGE = ROOT / 'challenges/other-matroid-prophet'
STATEMENT_SHA256 = '9feca02b11f2b3760bb2de164bd87a6074d5caa1f36a5fe5b384b2c00e73efd7'
STATEMENT_BLOB = '95c504795da569725bfd4144af434f63457e2e32'


class MatroidProphetStatementTests(unittest.TestCase):
    def test_the_statement_is_the_reviewed_file_byte_for_byte(self):
        # mvp593/math@01e3b98c TrustedStatement.lean, the same blob as at 95f799b1 (verifier issue #249, revision 2, accepted by BOS Reviewer).
        provenance = json.loads((CHALLENGE / 'provenance.json').read_text())
        self.assertEqual(provenance['source_commit'], '01e3b98c1278d04fc6d9bc0b2b9fa7c7c2633fcf')
        self.assertEqual(provenance['original_path'], 'TrustedStatement.lean')
        self.assertTrue(provenance['local_is_byte_identical'])
        data = (CHALLENGE / 'Statement.lean').read_bytes()
        self.assertEqual(hashlib.sha256(data).hexdigest(), STATEMENT_SHA256)
        self.assertEqual(provenance['original_sha256'], STATEMENT_SHA256)
        self.assertEqual(provenance['local_sha256'], STATEMENT_SHA256)
        blob = hashlib.sha1(b'blob %d\0' % len(data) + data).hexdigest()
        self.assertEqual(blob, STATEMENT_BLOB)
        self.assertEqual(provenance['original_git_blob'], STATEMENT_BLOB)
        self.assertEqual(provenance['local_git_blob'], STATEMENT_BLOB)

    def test_the_statement_imports_only_mathlib_has_no_proof_and_no_private_name(self):
        # A private name carries its module name, so a submission's copy could not match it in Comparator (verifier #244, run 47434873112).
        text = (CHALLENGE / 'Statement.lean').read_text()
        self.assertEqual([line for line in text.splitlines() if line.startswith('import')], ['import Mathlib'])
        for word in ['private', 'sorry', 'admit', 'axiom', 'native_decide', 'unsafe', 'macro', 'elab', 'run_cmd', 'set_option', 'protected']:
            self.assertNotIn(word, text)

    def test_the_score_is_the_published_challenge_with_a_rational_constant(self):
        text = (CHALLENGE / 'Statement.lean').read_text()
        self.assertTrue(text.endswith('end MatroidProphet\n\nend OAI\n'))
        self.assertIn('def Bound (c : ℚ) : Prop := OneSampleAtAnySeed.{0} (c : ℝ)\n', text)
        challenge = text.split('def OneSampleChallenge.{u} : Prop :=\n')[1].split('\n\ndef ')[0]
        any_seed = text.split('def OneSampleAtAnySeed.{u} (c : ℝ) : Prop :=\n')[1].split('\n\ndef ')[0]
        # The two bodies differ only by the constant.
        self.assertEqual(challenge.replace('((2 : ℝ) ^ 310)⁻¹', 'c'), any_seed)
        self.assertIn('c * (∫ ω, optimum M (V ω) ∂μ) ≤', any_seed)
        self.assertIn('M.E = Set.univ', any_seed)

    def test_the_provenance_pins(self):
        provenance = json.loads((CHALLENGE / 'provenance.json').read_text())
        self.assertEqual(provenance['lean'], 'leanprover/lean4:v4.34.1')
        self.assertEqual(provenance['mathlib'], 'd13f23b723b8a846827a245b89c10fc7d3f11612')
        self.assertEqual(provenance['upstream_framework_commit'], '4eaee87548250b2682affda7d05d947c05554bae')
        lake = json.loads((ROOT / 'profiles/lake-manifest.json').read_text())
        self.assertIn('d13f23b723b8a846827a245b89c10fc7d3f11612', [p.get('rev') for p in lake['packages']])


if __name__ == '__main__':
    unittest.main()

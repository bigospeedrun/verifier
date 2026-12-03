import hashlib
import json
from pathlib import Path
import sys
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / 'scripts'))
import submissions as s

CHALLENGE = ROOT / 'challenges/other-unit-distance-grid'
STATEMENT_SHA256 = '418fa85c221fa1ba5050262600a9af993be8226b4324c0c14e472c78d1cc7b49'


class UnitDistanceGridStatementTests(unittest.TestCase):
    def test_the_statement_is_the_reviewed_file_byte_for_byte(self):
        # mvp593/math@084b2f3d lean/TrustedStatement.lean (verifier issue #244, revision 2, accepted by BOS Reviewer).
        provenance = json.loads((CHALLENGE / 'provenance.json').read_text())
        self.assertEqual(provenance['source_commit'], '084b2f3d2ffafab9f0c341eab72e6c438b19ebd2')
        self.assertEqual(provenance['original_path'], 'lean/TrustedStatement.lean')
        data = (CHALLENGE / 'Statement.lean').read_bytes()
        self.assertEqual(hashlib.sha256(data).hexdigest(), STATEMENT_SHA256)
        self.assertEqual(provenance['original_sha256'], STATEMENT_SHA256)
        # The Git blob id is the one of the source commit.
        blob = hashlib.sha1(b'blob %d\0' % len(data) + data).hexdigest()
        self.assertEqual(blob, provenance['original_git_blob'])
        self.assertEqual(blob, '5e92f060528df06d8e512319afd7d7f64d961ff2')

    def test_the_statement_imports_only_mathlib_and_has_no_proof(self):
        text = (CHALLENGE / 'Statement.lean').read_text()
        self.assertEqual([line for line in text.splitlines() if line.startswith('import')], ['import Mathlib'])
        for word in ['sorry', 'admit', 'axiom', 'native_decide', 'unsafe', 'macro', 'elab', 'run_cmd', 'set_option']:
            self.assertNotIn(word, text)

    def test_the_score_has_no_method_selection(self):
        # BOS Reviewer, issue #244: RankTwoSelection made Bound v false below 32 by arithmetic; it is gone.
        text = (CHALLENGE / 'Statement.lean').read_text()
        self.assertNotIn('RankTwoSelection', text)
        self.assertIn('def Bound (v : ℕ) : Prop :=\n  ∃ (n m : ℕ) (_ : NeZero n) (_ : NeZero m),\n'
                      '    Fintype.card (Fin n × Fin m) ≤ v ∧ UniversalGridObstruction.{u} n m\n', text)
        self.assertIn('namespace GridRefinement', text)
        self.assertTrue(text.endswith('end GridRefinement\n'))

    def test_the_obstruction_keeps_the_reviewed_conclusion(self):
        text = (CHALLENGE / 'Statement.lean').read_text()
        for part in ['∀ i j, ∃ c : k, labels i j * labels 0 0 = labels i 0 * labels 0 j * algebraMap k F c',
                     '(∀ i j, Transcendental k (labels i j))',
                     '(∀ i j, (P.z i - P.a j) * (P.w i - P.b j) = 2 - labels i j - (labels i j)⁻¹)',
                     '¬ Rectangular (k := k) labels',
                     '∀ (k F : Type u) [Field k] [CharZero k] [Field F] [CharZero F]\n    [Algebra k F] [IsAlgClosed F], GridObstruction (k := k) (F := F) n m']:
            self.assertIn(part, text)

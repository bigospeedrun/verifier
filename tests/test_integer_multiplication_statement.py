"""The proposed integer multiplication statement (route not open): SavingStatement.lean starts with OpenAI's file, and
SavingForLibrary.lean has the same definitions for a proof that imports OpenAI's library."""
from pathlib import Path
import re
import unittest

FOLDER = Path(__file__).resolve().parents[1] / 'challenges/integer-multiplication'
NAMESPACE = 'namespace BigOSpeedrun.IntegerMultiplication\n'


class StatementTests(unittest.TestCase):
    def setUp(self):
        self.text = (FOLDER / 'SavingStatement.lean').read_text()

    def test_it_starts_with_openais_file(self):
        model = (FOLDER / 'NearSquareRootMultiplication.lean').read_text()
        self.assertTrue(self.text.startswith(model + '\n/-! Big O Speedrun: '))

    def test_the_library_file_has_the_same_definitions(self):
        # Only the real number 2 is written in another way: as OpenAI's helper constant. Lean makes another helper for a plain 2 in a
        # definition, and Comparator then refuses a correct proof (docs/execution.md, copied statements).
        head, ours = (FOLDER / 'SavingForLibrary.lean').read_text().split(NAMESPACE)
        self.assertEqual(re.findall(r'^import .*$', head, re.M), ['import Mathlib', 'import OAI.Computability.NearSquareRoot.UniformWorstCase'])
        two = re.findall(r'\n/-- The real number 2\..*?-/\nlocal notation "two" =>\n.*?\n.*?\n', ours, re.S)
        self.assertEqual(len(two), 1)
        self.assertTrue(two[0].endswith('\n  (@OfNat.ofNat ℝ (nat_lit 2)\n    (@instOfNatAtLeastTwo ℝ (nat_lit 2) Real.instNatCast '
                                        'OAI.Computability.IntegerMultiplication.Goal._proof_1))\n'))
        ours = ours.replace(two[0], '')
        # The natural number in `z.length = 2 * n` needs no helper.
        code = re.sub(r'/-[-!].*?-/', '', ours, flags=re.S).replace('z.length = 2 * n', '')
        self.assertNotRegex(code, r'(?<![\w.])2(?![\w.])')
        ours = ours.replace('Real.logb two', 'Real.logb 2').replace('two ^ (C * M n)', '(2 : ℝ) ^ (C * M n)')
        self.assertEqual(ours, self.text.split(NAMESPACE)[1])


if __name__ == '__main__':
    unittest.main()

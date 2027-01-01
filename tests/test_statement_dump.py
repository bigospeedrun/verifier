import pathlib
import sys
import unittest

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parents[1] / 'scripts'))
import statement_dump as d

LOG2 = 'CONST B.log2 LEVELS [] KIND def regular 9 safe TYPE Real -> Real VALUE fun (x : Real) => div (log x) (log %s)\n'
STEP = 'CONST B.step LEVELS [] KIND def %s safe TYPE Real -> Real VALUE fun (x._@.%s.17._hygCtx._hyg.3 : Real) => B.log2 x\n'
GOAL = 'CONST Race.%s LEVELS [] KIND theorem TYPE B.Work B.%s VALUE -\n'


class StatementDumpTests(unittest.TestCase):
    def check(self, a, b, only=None):
        return d.compare(*(d.load(x + 'END %d\n' % x.count('CONST ')) for x in (a, b)), only)[1]

    def test_the_module_in_a_binder_name_is_not_a_difference(self):
        two = LOG2 % '(cast 2)'
        self.assertEqual(self.check(two + STEP % ('regular 10', 'Statement'), two + STEP % ('regular 10', 'OwnBound')), [])

    def test_the_fault_of_the_own_dft_bounds_is_found(self):
        # Runs 53141006966 and 53141012012, 2027-01-01: only the name of the generated proof of the literal 2 was different.
        problems = self.check(LOG2 % '(two OAI.zeta._proof_1)', LOG2 % '(two B.log2._proof_1)')
        self.assertEqual(len(problems), 2)
        self.assertIn('uses a generated proof: OAI.zeta._proof_1', problems[0])
        self.assertIn('different: B.log2', problems[1])

    def test_height_and_missing_constants(self):
        self.assertIn('different: B.step', self.check(STEP % ('regular 10', 'X'), STEP % ('regular 11', 'X'))[0])
        self.assertEqual(self.check(LOG2 % '2' + GOAL % ('a', 'a'), LOG2 % '2'), ['not in the solution: Race.a'])

    def test_only_selects_the_theorems_but_keeps_the_definitions(self):
        a = LOG2 % '2' + GOAL % ('a', 'a') + GOAL % ('b', 'b')
        self.assertEqual(self.check(a, LOG2 % '2' + GOAL % ('a', 'a'), ['Race.a']), [])
        self.assertIn('not in the statement: Race.c', self.check(a, a, ['Race.c']))

    def test_a_dump_that_is_not_complete_is_an_error_and_names_are_checked(self):
        with self.assertRaises(ValueError):
            d.load('error: unknown module\n')
        two = LOG2 % '2' + GOAL % ('a', 'a')
        self.assertEqual(len(d.load(two + 'END 2\n')), 2)
        for cut in [two, LOG2 % '2' + 'END 2\n', 'END 0\n']:
            with self.assertRaises(ValueError):
                d.load(cut)
        with self.assertRaises(ValueError):
            d.lean_file('A\nimport B', ['X'])
        self.assertIn('[`BigOSpeedrun, `Race.bound]', d.lean_file('OwnBound', ['BigOSpeedrun', 'Race.bound']))

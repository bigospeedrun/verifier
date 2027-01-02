#!/usr/bin/env python3
"""Task 49290141, slice 1 (Lead GO 2026-12-20, option A): the in-core check. Upstream `lake comparator --*-from-export` in
two units with their own caps: bos-compare (scripts/incore/BosCompare.lean) and leanchecker. The Lead's conditions: the
driver is upstream verifyCompare; our primitiveTargets copy is the toolchain's, exactly; both units read the same export
bytes (sha256 pinned); a differential self-test; a missing or failed unit fails the whole check."""
import json
import os
from pathlib import Path
import runpy
import sys
import tempfile
import time
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / 'scripts'))
import incore
import verdicts
import verifier as v

OURS = (ROOT / incore.COMPARE_SOURCE).read_text()


def upstream_text(lines):
    """A Check.lean with upstream's shape around the given list lines."""
    return '\n'.join(['def builtinTargets : M (Array Lean.Name) := do', '  return #[]', '',
                      'def primitiveTargets : M (Array Lean.Name) := do',
                      '  -- The challenge needs to have all the built-in constants of the kernel, as the',
                      '  return #[', *lines, '  ]', '', 'def other : Nat := 1']) + '\n'


class PrimitiveTests(unittest.TestCase):
    def test_our_copy_against_the_same_list_gives_the_26_names(self):
        names = incore.check_primitives(upstream_text(incore.our_primitive_lines(OURS)), OURS)
        self.assertEqual(len(names), 26)
        self.assertEqual(names[:2], ['Nat.add', 'Nat.sub'])
        self.assertEqual(names[-1], 'outParam')
        self.assertNotIn('Nat.zero', names)  # a commented line in upstream's list

    def test_any_difference_fails_closed(self):
        lines = incore.our_primitive_lines(OURS)
        variants = [lines[:-1], lines + ['    ``Nat.log2,'], [lines[1], lines[0], *lines[2:]],
                    ['    ``Nat.zero,' if l == '    -- ``Nat.zero,' else l for l in lines],
                    [l.replace('``Nat.add,', '``Nat.add ,') for l in lines], [l + ' ' for l in lines]]
        for variant in variants:
            with self.assertRaises(ValueError):
                incore.check_primitives(upstream_text(variant), OURS)

    def test_a_source_without_the_definition_fails(self):
        with self.assertRaises(ValueError):
            incore.check_primitives('def other := 1\n', OURS)
        with self.assertRaises(ValueError):
            incore.upstream_primitive_lines('def primitiveTargets : M (Array Lean.Name) := do\n  return #[\n    ``Nat,\n')

    def test_the_toolchain_source_when_it_is_here(self):
        """The real v4.35.0 Check.lean, when a local toolchain has it (the runner checks it in every setup)."""
        path = Path.home() / '.elan/toolchains/leanprover--lean4---v4.35.0' / incore.UPSTREAM_CHECK
        if not path.is_file():
            self.skipTest('no local Lean v4.35.0 toolchain')
        self.assertEqual(len(incore.check_primitives(path.read_text(), OURS)), 26)


class ExportNameTests(unittest.TestCase):
    def test_the_order_is_upstream_compareIt(self):
        cfg = {'theorem_names': ['A.t'], 'definition_names': ['A.d'], 'permitted_axioms': ['propext', 'Quot.sound']}
        self.assertEqual(incore.export_names(cfg, ['Nat', 'List']),
                         ['Quot', 'Quot.mk', 'Quot.lift', 'Quot.ind', 'A.t', 'propext', 'Quot.sound', 'Nat', 'List', 'A.d'])
        cfg = {'theorem_names': ['A.t'], 'permitted_axioms': ['propext']}
        self.assertEqual(incore.export_names(cfg, ['Nat']), ['A.t', 'propext', 'Nat'])


EXPORT = '\n'.join(json.dumps(o, separators=(',', ':')) for o in [
    {'meta': {'format': {'version': '3.1.0'}}},
    {'in': 1, 'str': {'pre': 0, 'str': 'Nat'}}, {'in': 2, 'str': {'pre': 1, 'str': 'add'}},
    {'in': 3, 'str': {'pre': 0, 'str': 'goal'}}, {'in': 4, 'str': {'pre': 0, 'str': 'other'}},
    {'def': {'all': [2], 'hints': {'regular': 1}, 'levelParams': [], 'name': 2, 'safety': 'safe', 'type': 7, 'value': 8}},
    {'thm': {'all': [4], 'levelParams': [], 'name': 4, 'type': 9, 'value': 10}},
    {'thm': {'all': [3], 'levelParams': [], 'name': 3, 'type': 11, 'value': 12}}]) + '\n'


class MutationTests(unittest.TestCase):
    def test_changed_primitive_changes_only_the_hints_of_nat_add(self):
        out = incore.changed_primitive(EXPORT).splitlines()
        before = EXPORT.splitlines()
        changed = [i for i in range(len(before)) if before[i] != out[i]]
        self.assertEqual(changed, [5])
        self.assertEqual(json.loads(out[5])['def']['hints'], {'regular': 2})

    def test_kernel_reject_gives_goal_another_proof_and_keeps_its_statement(self):
        out = incore.kernel_reject(EXPORT).splitlines()
        goal = json.loads(out[7])['thm']
        self.assertEqual((goal['type'], goal['value']), (11, 10))
        self.assertEqual(out[:7], EXPORT.splitlines()[:7])

    def test_error_line(self):
        self.assertEqual(incore.error_line("WARNING: x\nerror: Illegal axiom detected: 'cheat'\n"), "error: Illegal axiom detected: 'cheat'")
        self.assertIsNone(incore.error_line('Your solution is okay!\n'))


def unit(name, code=0, result='success', guard=None):
    return {'unit': name, 'exit_code': code, 'systemd_result': result, 'guard_stop': guard}


class OutcomeTests(unittest.TestCase):
    ALL = [unit(n) for n in verdicts.INCORE_UNITS]

    def test_only_all_four_units_in_order_pass(self):
        self.assertEqual(verdicts.incore_outcome(self.ALL, {}, True), {'status': 'passed', 'reason': 'incore_acceptance'})
        for units in [self.ALL[:3], self.ALL[1:], [self.ALL[0], self.ALL[2], self.ALL[1], self.ALL[3]], self.ALL + [unit('lean')]]:
            self.assertNotEqual(verdicts.incore_outcome(units, {}, True)['status'], 'passed')
        self.assertEqual(verdicts.incore_outcome(self.ALL[:3], {}, True)['reason'], 'missing_unit')
        self.assertEqual(verdicts.incore_outcome([*self.ALL[:3], unit('lean', 0, 'exit-code')], {}, True)['status'], 'pending_review')

    def test_a_changed_export_never_passes(self):
        self.assertEqual(verdicts.incore_outcome(self.ALL, {}, False), {'status': 'pending_review', 'reason': 'export_changed'})

    def test_resources_come_first(self):
        units = [unit('incore-challenge'), unit('incore-solution', 1, 'oom-kill')]
        self.assertEqual(verdicts.incore_outcome(units, {}, True), {'status': 'incomplete', 'reason': 'out_of_memory'})
        units = [*self.ALL[:3], unit('lean', 1, 'timeout')]
        self.assertEqual(verdicts.incore_outcome(units, {}, True)['reason'], 'timeout')
        units = [unit('incore-challenge', 1, 'success', 'disk space below 1 GiB')]
        self.assertEqual(verdicts.incore_outcome(units, {}, True)['reason'], 'disk_limit')

    def test_statement_mismatch_only_from_the_compare_log(self):
        line = "error: Challenge and solution theorem statement do not match: 'Race.bound'\n"
        units = [*self.ALL[:2], unit('compare', 1, 'exit-code')]
        self.assertEqual(verdicts.incore_outcome(units, {'compare': line}, True),
                         {'status': 'pending_review', 'reason': 'statement_mismatch', 'theorem': 'Race.bound'})
        changed = "error: Const does not match between challenge and target 'Race.f'\n"
        self.assertEqual(verdicts.incore_outcome(units, {'compare': changed}, True)['mismatch'], 'definition')
        # The same line printed by a failed solution export (submission code may run there) is not a mismatch.
        units = [unit('incore-challenge'), unit('incore-solution', 1, 'exit-code')]
        self.assertEqual(verdicts.incore_outcome(units, {'incore-solution': line}, True)['reason'], 'ambiguous_failure')

    def test_an_illegal_axiom_only_from_the_compare_log(self):
        # The compare error lines of the self-test's Sorry and ExtraAxiom cases (desktop, Lean v4.36.0 and v4.35.0,
        # 2026-12-20), and union-closed smoke S3 (control-sorry). Lead, 2026-12-20: never ambiguous_failure.
        units = [*self.ALL[:2], unit('compare', 1, 'exit-code')]
        for name in ['sorryAx', 'cheat']:
            line = f"error: Illegal axiom detected: '{name}'\n"
            self.assertEqual(verdicts.incore_outcome(units, {'compare': line}, True),
                             {'status': 'pending_review', 'reason': 'illegal_axiom', 'axiom': name})
        out = verdicts.incore_outcome(units, {'compare': "error: Illegal axiom detected: 'sorryAx'\n"}, True)
        self.assertIn('an axiom that is not permitted: sorryAx.', v.incore_summary(units, out))
        # The same line from the solution export unit (submission code may run there) is not a result.
        units = [unit('incore-challenge'), unit('incore-solution', 1, 'exit-code')]
        self.assertEqual(verdicts.incore_outcome(units, {'incore-solution': "error: Illegal axiom detected: 'sorryAx'\n"}, True)['reason'],
                         'ambiguous_failure')

    def test_a_compile_error_only_from_the_solution_export(self):
        text = 'error: Main.lean:3:4: unsolved goals\nerror: build failed\n'
        units = [unit('incore-challenge'), unit('incore-solution', 1, 'exit-code')]
        out = verdicts.incore_outcome(units, {'incore-solution': text}, True)
        self.assertEqual((out['status'], out['reason']), ('rejected', 'lean_compile_error'))
        units = [unit('incore-challenge', 1, 'exit-code')]
        self.assertEqual(verdicts.incore_outcome(units, {'incore-challenge': text}, True)['reason'], 'ambiguous_failure')

    def test_a_failed_kernel_unit_stays_pending_review(self):
        units = [*self.ALL[:3], unit('lean', 1, 'exit-code')]
        self.assertEqual(verdicts.incore_outcome(units, {'lean': 'error: (kernel) type mismatch\n'}, True),
                         {'status': 'pending_review', 'reason': 'ambiguous_failure'})


INCORE_PINS = {'checker': 'incore', 'lean4export': 'a' * 40, 'elan_version': 'v4.2.4', 'elan_tar_sha256': 'b' * 64}


class ProfileTests(unittest.TestCase):
    def check(self, profile, pins):
        with patch.object(v, 'tool_pins', return_value=pins):
            v.check_incore_profile(profile)

    def test_the_in_core_file_and_its_scope(self):
        good = {'runner': 'github-split', 'nanoda': False}
        self.check(good, INCORE_PINS)
        self.check({'runner': 'github'}, {'comparator': 'c' * 40})  # not in-core: nothing to check
        # Slice 2: the plain github runner, and the nanoda pass when the file pins nanoda.
        for profile in [{'runner': 'github', 'nanoda': False}, {'nanoda': False}]:
            self.check(profile, INCORE_PINS)
        for profile in [{'runner': 'github-split'}, {'runner': 'github'}, {}]:
            self.check(profile, {**INCORE_PINS, 'nanoda': 'd' * 40})
        for profile in [{'runner': 'github-split'}, {}, {'runner': 'github-chain', 'nanoda': False},
                        {'runner': 'github-chain', 'nanoda': False, 'chain': {}}]:
            with self.assertRaises(ValueError):
                self.check(profile, INCORE_PINS)
        with self.assertRaises(ValueError):
            self.check({'runner': 'github-chain'}, {**INCORE_PINS, 'nanoda': 'd' * 40})
        for pins in [{**INCORE_PINS, 'checker': 'standalone'}, {**INCORE_PINS, 'comparator': 'c' * 40},
                     {**INCORE_PINS, 'landrun': 'd' * 40}, {**INCORE_PINS, 'comparator_nanoda_patches': []},
                     {**INCORE_PINS, 'lean4export_identity_patches': []}, {k: x for k, x in INCORE_PINS.items() if k != 'lean4export'}]:
            with self.assertRaises(ValueError):
                self.check(good, pins)

    def test_the_repository_file_and_its_one_board(self):
        pins = json.loads((ROOT / 'profiles/tools-incore-v4.35.0.json').read_text())
        v35 = json.loads((ROOT / 'profiles/tools-v4.35.0.json').read_text())
        self.assertEqual(pins['checker'], 'incore')
        self.assertEqual({k: pins[k] for k in ['lean4export', 'elan_version', 'elan_tar_sha256', 'lean4export_patches']},
                         {k: v35[k] for k in ['lean4export', 'elan_version', 'elan_tar_sha256', 'lean4export_patches']})
        direct = json.loads((ROOT / 'profiles/direct.json').read_text())
        users = [name for name, p in direct.items() if p.get('tools_file') == 'profiles/tools-incore-v4.35.0.json']
        self.assertEqual(users, ['grh-measure'])
        v.check_incore_profile(direct['grh-measure'])
        # union-closed (Lead pick, 2026-12-20): the pins of tools-v4.36.0.json, which it used before, and its nanoda pin
        # (its nanoda pass is on).
        pins = json.loads((ROOT / 'profiles/tools-incore-v4.36.0.json').read_text())
        v36 = json.loads((ROOT / 'profiles/tools-v4.36.0.json').read_text())
        self.assertEqual(pins, {'checker': 'incore', **{k: v36[k] for k in ['lean4export', 'elan_version', 'elan_tar_sha256',
                                                                              'lean4export_patches', 'nanoda']}})
        users = [name for name, p in direct.items() if p.get('tools_file') == 'profiles/tools-incore-v4.36.0.json']
        self.assertEqual(users, ['union-closed', 'metric-tsp'])
        self.assertEqual(direct['union-closed']['lean_toolchain'], 'leanprover/lean4:v4.36.0')
        self.assertNotIn('nanoda', direct['union-closed'])
        v.check_incore_profile(direct['union-closed'])
        # Every fixture of the self-test is in the repository.
        for name in incore.EXPORTER_SOURCES:
            self.assertTrue((ROOT / 'tests/lean/incore' / (name + '.lean')).is_file(), name)
        # The exporter leg covers every verdict source and one large Nat literal (the natlit print patch).
        self.assertEqual(incore.EXPORTER_SOURCES, incore.SELFTEST_SOURCES + ['BigLiteral'])
        self.assertGreater(len((ROOT / 'tests/lean/incore/BigLiteral.lean').read_text()), 4000)


class Base(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory(); self.addCleanup(tmp.cleanup)
        self.work, self.art = Path(tmp.name) / 'bos-verifier', Path(tmp.name) / 'artifacts'
        for d in [self.work / 'control', self.work / 'scratch', self.art]:
            d.mkdir(parents=True)
        for target, value in [('WORK', self.work), ('ART', self.art)]:
            p = patch.object(v, target, value); p.start(); self.addCleanup(p.stop)
        v.write_json(self.work / 'control/lean.json', {'challenge_module': 'VerifierChallenge', 'solution_module': 'Main',
                                                       'theorem_names': ['Race.bound'], 'definition_names': [],
                                                       'permitted_axioms': v.AXIOMS, 'enable_nanoda': False})
        v.write_json(self.work / 'control/request.json', {'request': {'lean_toolchain': 'leanprover/lean4:v4.35.0'},
                                                          'profile': {'runner': 'github-split', 'nanoda': False}})
        v.save({'started_unix': time.time(), 'kernels': {}})
        (self.work / 'control/chain-targets.txt').write_text('Main\n')
        for name, value in [('incore_primitives', ['Nat']), ('kernel_swap_limit', 0)]:
            p = patch.object(v, name, return_value=value); p.start(); self.addCleanup(p.stop)


class VerifyIncoreTests(Base):
    def run_units(self, fail=None, tamper=None, link=False, codes=None, solution_oom_times=0):
        """verify_incore with a fake launch_github: the export units write their export, the others nothing.
        solution_oom_times: the solution export unit is oom-killed during its build that many times first."""
        calls = []
        ooms = {'left': solution_oom_times}

        def launch(name, args, deadline, mode='w'):
            calls.append((name, args))
            (self.art / f'{name}.log').write_text((codes or {}).get(name, ('', 0, 'success'))[0])
            which = {'incore-challenge': 'challenge', 'incore-solution': 'solution'}.get(name)
            if which:
                out = self.work / 'scratch' / f'{which}.export'
                if link and which == 'solution':
                    os.symlink(self.work / 'control/lean.json', out)
                else:
                    out.write_text(f'{which} export\n')
            if tamper == name:
                (self.work / 'exports/solution.export').write_text('changed\n')
            _, code, result = (codes or {}).get(name, ('', 0, 'success'))
            if name == 'incore-solution' and ooms['left']:
                ooms['left'] -= 1
                (self.work / 'scratch/solution.export').unlink()
                code, result = 137, 'oom-kill'
            return code, result, None, time.monotonic(), {'sampled_peak_cgroup_bytes': 5, 'memory_limit_bytes': 14 * 1024**3}
        with patch.object(v, 'launch_github', side_effect=launch):
            record = v.verify_incore(time.time() + 3600)
        return record, calls

    def test_four_units_in_order_and_the_check_passes(self):
        record, calls = self.run_units()
        self.assertEqual([c[0] for c in calls], ['incore-challenge', 'incore-solution', 'compare', 'lean'])
        self.assertEqual((record['status'], record['reason'], record['exit_code']), ('passed', 'incore_acceptance', 0))
        self.assertEqual([u['unit'] for u in record['units']], verdicts.INCORE_UNITS)
        self.assertEqual(set(record['export_sha256']), {'challenge', 'solution'})
        self.assertEqual(record['export_sha256']['solution'], v.digest(self.work / 'exports/solution.export'))
        self.assertIn('together are the upstream comparator', record['summary'])
        self.assertIn('incore-challenge (exit 0), incore-solution (exit 0), compare (exit 0), lean (exit 0)', record['summary'])
        # compare and lean: a new scratch folder each, the exports read-only, and the commands of the design.
        exports = str(self.work / 'exports')
        windows = lambda args, n: [args[i:i + n] for i in range(len(args))]
        for name, args in calls[2:]:
            self.assertIn(['--ro-bind', exports, exports], windows(args, 3))
            self.assertIn(['--bind', str(self.work / f'scratch-{name}'), '/tmp'], windows(args, 3))
        self.assertEqual(calls[2][1][-4:], [str(v.incore_compare_binary()), str(self.work / 'control/lean.json'),
                                            exports + '/challenge.export', exports + '/solution.export'])
        self.assertEqual(calls[3][1][-6:], ['/usr/bin/env', 'LEAN_ABORT_ON_PANIC=1', str(v.toolchain_dir() / 'bin/leanchecker'),
                                            '--silent', '--from-export', exports + '/solution.export'])
        # The export units run inside.py with their phase, in the default sandbox (no exports folder).
        self.assertEqual(calls[0][1][-1], 'incore-challenge')
        self.assertNotIn(exports, calls[1][1])
        # The names both exports include, and the '-mid' record before the kernel unit.
        self.assertEqual(json.loads((self.work / 'control/export-names.json').read_text()),
                         ['Quot', 'Quot.mk', 'Quot.lift', 'Quot.ind', 'Race.bound', *v.AXIOMS, 'Nat'])
        partial = json.loads((self.art / v.LEAN_PARTIAL).read_text())
        self.assertEqual((partial['stage'], [u['unit'] for u in partial['units']]), ('replay_started', verdicts.INCORE_UNITS[:3]))

    def test_a_failed_unit_stops_the_check_and_no_later_unit_runs(self):
        line = "error: Challenge and solution theorem statement do not match: 'Race.bound'\n"
        record, calls = self.run_units(codes={'compare': (line, 1, 'exit-code')})
        self.assertEqual([c[0] for c in calls], ['incore-challenge', 'incore-solution', 'compare'])
        self.assertEqual((record['status'], record['reason'], record['theorem']), ('pending_review', 'statement_mismatch', 'Race.bound'))
        self.assertFalse((self.art / v.LEAN_PARTIAL).exists())
        self.assertIn('stopped at compare', record['summary'])

    def test_a_failed_challenge_export_runs_nothing_after_it(self):
        record, calls = self.run_units(codes={'incore-challenge': ('', 1, 'exit-code')})
        self.assertEqual([c[0] for c in calls], ['incore-challenge'])
        self.assertEqual((record['status'], record['exit_code']), ('pending_review', 1))
        self.assertEqual(record['export_sha256'], {})

    def test_a_failed_kernel_unit_says_that_the_statement_matched(self):
        record, _ = self.run_units(codes={'lean': ('', 1, 'exit-code')})
        self.assertEqual((record['status'], record['reason']), ('pending_review', 'ambiguous_failure'))
        self.assertIn('the statement matches the challenge', record['summary'])

    def test_a_changed_export_fails_the_check(self):
        record, calls = self.run_units(tamper='compare')
        self.assertEqual([c[0] for c in calls], ['incore-challenge', 'incore-solution', 'compare'])
        self.assertEqual((record['status'], record['reason']), ('pending_review', 'export_changed'))

    def test_a_link_in_place_of_an_export_fails_the_check(self):
        record, calls = self.run_units(link=True)
        self.assertEqual([c[0] for c in calls], ['incore-challenge', 'incore-solution'])
        self.assertEqual(record['units'][-1]['export_error'], 'not a regular file')
        self.assertNotEqual(record['status'], 'passed')
        self.assertFalse((self.work / 'exports/solution.export').exists())

    def test_an_export_already_there_stops_the_check(self):
        (self.work / 'scratch/challenge.export').write_text('planted\n')
        with self.assertRaises(ValueError):
            self.run_units()

    def test_an_oom_kill_is_incomplete_and_the_peaks_are_the_highest(self):
        record, calls = self.run_units(codes={'incore-solution': ('', 1, 'oom-kill')})
        self.assertEqual((record['status'], record['reason'], record['systemd_result']), ('incomplete', 'out_of_memory', 'oom-kill'))
        self.assertEqual(record['sampled_peak_cgroup_bytes'], 5)
        # An oom-kill during the build (no finished chain in the log) starts the unit again with fewer Lake workers.
        self.assertEqual([c[0] for c in calls], ['incore-challenge'] + ['incore-solution'] * 4)
        self.assertEqual([a['lake_jobs'] for a in record['units'][-1]['attempts']], [4, 3, 2, 1])
        self.assertEqual(v.receipt()['lake_workers'], 1)

    def test_an_oom_kill_after_the_build_is_not_retried(self):
        done = 'VERIFIER source chain 0: Main\nVERIFIER source chain 0: exit=0 seconds=1.000\n'
        record, calls = self.run_units(codes={'incore-solution': (done, 1, 'oom-kill')})
        self.assertEqual([c[0] for c in calls], ['incore-challenge', 'incore-solution'])
        self.assertNotIn('attempts', record['units'][-1])
        self.assertEqual(record['reason'], 'out_of_memory')

    def test_a_retry_after_the_build_passes_the_check(self):
        record, calls = self.run_units(codes={}, solution_oom_times=2)
        self.assertEqual([c[0] for c in calls], ['incore-challenge', 'incore-solution', 'incore-solution', 'incore-solution',
                                                 'compare', 'lean'])
        self.assertEqual(record['status'], 'passed')
        self.assertEqual([a['lake_jobs'] for a in record['units'][1]['attempts']], [4, 3, 2])
        self.assertEqual(record['units'][1]['exit_code'], 0)

    def test_verify_runs_the_in_core_check_for_the_lean_kernel(self):
        rec = {'checker': 'incore', 'status': 'passed', 'reason': 'incore_acceptance', 'systemd_result': 'success'}
        data = v.receipt(); data['axiom_audit'] = {'status': 'passed'}; data['kernels'] = {'lean': {}}; v.save(data)
        with patch.object(v, 'sandbox_preflight'), patch.object(v, 'incore_check', return_value=True), \
             patch.object(v, 'verify_incore', return_value=rec) as run:
            v.verify(['lean'])
        run.assert_called_once()
        self.assertEqual(v.receipt()['kernels']['lean'], rec)
        self.assertEqual(v.receipt()['status'], 'passed')

    def test_the_resource_report_lists_each_unit(self):
        record, _ = self.run_units()
        names = [n for n, _ in v.resource_units({'kernels': {'lean': record}})]
        self.assertEqual(names, ['lean', 'lean unit incore-challenge', 'lean unit incore-solution', 'lean unit compare', 'lean unit lean'])




class NanodaTests(Base):
    """The in-core nanoda unit (slice 2): our nanoda_bin on the pinned solution export, advisory, with today's retry rules."""
    def setUp(self):
        super().setUp()
        (self.work / 'exports').mkdir()
        (self.work / 'exports/solution.export').write_text('solution export\n')
        data = v.receipt()
        data['kernels'] = {'lean': {'status': 'passed', 'export_sha256': {'solution': v.digest(self.work / 'exports/solution.export')}}}
        v.save(data)

    def run_nanoda(self, results, tamper_at=None):
        """results: (log text, exit code, systemd result) per attempt."""
        calls, configs = [], []
        for scratch in self.work.glob('scratch-nanoda-*'):  # a test may run the unit more than once
            scratch.rmdir()

        def launch(name, args, deadline, mode='w'):
            i = len(calls)
            calls.append((name, args))
            configs.append(json.loads((self.work / 'control/nanoda-incore.json').read_text()))
            text, code, result = results[min(i, len(results) - 1)]
            with (self.art / 'nanoda.log').open(mode) as f:
                f.write(text)
            if tamper_at == i:
                (self.work / 'exports/solution.export').write_text('changed\n')
            return code, result, None, time.monotonic(), {'sampled_peak_cgroup_bytes': 7}
        with patch.object(v, 'launch_github', side_effect=launch), patch.object(v.subprocess, 'run'):
            record = v.verify_incore_nanoda(time.time() + 3600)
        return record, calls, configs

    def test_acceptance_and_the_unit(self):
        record, calls, configs = self.run_nanoda([('', 0, 'success')])
        self.assertEqual((record['checker'], record['status'], record['reason']), ('incore', 'passed', 'nanoda_acceptance'))
        exports = str(self.work / 'exports')
        args = calls[0][1]
        self.assertIn(['--ro-bind', exports, exports], [args[i:i + 3] for i in range(len(args))])
        self.assertIn(['--bind', str(self.work / 'scratch-nanoda-1'), '/tmp'], [args[i:i + 3] for i in range(len(args))])
        self.assertEqual(args[-2:], [str(self.work / 'tools/nanoda/target/release/nanoda_bin'), str(self.work / 'control/nanoda-incore.json')])
        self.assertEqual(configs[0], {'use_stdin': False, 'export_file_path': exports + '/solution.export', 'permitted_axioms': v.AXIOMS,
                                      'unpermitted_axiom_hard_error': True, 'num_threads': 4, 'stack_size_bytes': 256 * 1024 * 1024,
                                      'nat_extension': True, 'string_extension': True})
        self.assertIn('nanoda', record['summary'])

    def test_oom_kills_lower_the_threads_and_stack_overflows_raise_the_stack(self):
        overflow = "thread 'thread_2' (91) has overflowed its stack\nfatal runtime error: stack overflow\n"
        record, calls, configs = self.run_nanoda([('', 137, 'oom-kill'), ('', 137, 'oom-kill'), (overflow, 134, 'exit-code'),
                                                  (overflow, 134, 'exit-code'), ('', 0, 'success')])
        self.assertEqual([(c['num_threads'], c['stack_size_bytes'] // 1024**2) for c in configs],
                         [(4, 256), (2, 256), (1, 256), (1, 1024), (1, 4096)])
        self.assertEqual(record['status'], 'passed')
        self.assertEqual((record['nanoda_threads'], record['nanoda_stack_mib']), (1, 4096))
        self.assertEqual(len(record['attempts']), 5)
        self.assertIn('VERIFIER nanoda: stack overflow', (self.art / 'nanoda.log').read_text())

    def test_all_tries_share_the_own_time_limit(self):
        # Task 4fe72dc6: the same limit as the standalone path, on a clock that only the attempts move.
        overflow = "thread 'thread_2' (91) has overflowed its stack\nfatal runtime error: stack overflow\n"
        for lean, runs, left, want in [(1235, [(overflow, 134, 'exit-code', 394), (overflow, 134, 'exit-code', 1779)], [3705, 3311], ('incomplete', 'timeout')),
                                       (1235, [('', 137, 'oom-kill', 2000)], [3705], ('incomplete', 'out_of_memory')),
                                       (1235, [('assertion failed: self.def_eq(u, v)\n' + overflow, 134, 'exit-code', 3000)], [3705], ('rejected', 'nanoda_type_equality_rejection')),
                                       (1235, [('assertion failed: self.def_eq(u, v)\n' + overflow, 134, 'exit-code', 1700)], [3705], ('rejected', 'nanoda_type_equality_rejection')),
                                       (100, [('', 0, 'success', 3000)], [3600], ('passed', 'nanoda_acceptance'))]:
            data = v.receipt(); data['kernels']['lean']['wall_seconds'] = lean; v.save(data)
            for scratch in self.work.glob('scratch-nanoda-*'):
                scratch.rmdir()
            clock, seen, todo = [1000.0], [], list(runs)

            def launch(name, args, deadline, mode='w'):
                text, code, result, seconds = todo.pop(0)
                seen.append(round(deadline - clock[0])); start = clock[0]; clock[0] += seconds
                with (self.art / 'nanoda.log').open(mode) as f: f.write(text)
                return code, result, None, start, {}
            with patch.object(v, 'launch_github', side_effect=launch), patch.object(v.subprocess, 'run'), \
                 patch.object(v.time, 'time', lambda: clock[0]), patch.object(v.time, 'monotonic', lambda: clock[0]):
                record = v.verify_incore_nanoda(1000.0 + 20000)
            self.assertEqual((seen, (record['status'], record['reason'])), (left, want))
            self.assertEqual(record['own_limit_seconds'], max(3600, 3 * lean))

    def test_no_further_try_after_a_larger_stack_filled_the_memory(self):
        # Task e98c2cad: the same rule as the standalone path.
        overflow, gib = "thread 'thread_2' (91) has overflowed its stack\nfatal runtime error: stack overflow\n", 1024**3
        full = {'sampled_peak_nocache_bytes': int(13.97 * gib), 'memory_limit_bytes': 14 * gib, 'sampled_peak_swap_bytes': int(14.02 * gib), 'swap_limit_bytes': 16 * gib}
        for usage, want in [(full, ('incomplete', 'out_of_memory', 'memory_full', 2)), ({**full, 'sampled_peak_swap_bytes': 12 * gib}, ('passed', 'nanoda_acceptance', None, 3))]:
            for scratch in self.work.glob('scratch-nanoda-*'):
                scratch.rmdir()
            todo = [(overflow, 134, 'exit-code'), (overflow, 134, 'exit-code'), ('', 0, 'success')]

            def launch(name, args, deadline, mode='w'):
                text, code, result = todo.pop(0)
                with (self.art / 'nanoda.log').open(mode) as f: f.write(text)
                return code, result, None, time.monotonic(), usage
            with patch.object(v, 'launch_github', side_effect=launch), patch.object(v.subprocess, 'run'):
                record = v.verify_incore_nanoda(time.time() + 20000)
            self.assertEqual((record['status'], record['reason'], record.get('no_retry'), len(record['attempts'])), want)

    def test_a_rejection(self):
        record, calls, _ = self.run_nanoda([('thread panicked: assertion failed: self.def_eq(u, v)\n', 101, 'exit-code')])
        self.assertEqual((record['status'], record['reason'], len(calls)), ('rejected', 'nanoda_type_equality_rejection', 1))

    def test_an_unknown_failure_stays_pending_review(self):
        record, calls, _ = self.run_nanoda([('something else\n', 1, 'exit-code')])
        self.assertEqual((record['status'], record['reason'], len(calls)), ('pending_review', 'ambiguous_failure', 1))

    def test_a_changed_export_stops_and_never_passes(self):
        record, calls, _ = self.run_nanoda([('', 0, 'success')], tamper_at=0)
        self.assertEqual((record['status'], record['reason']), ('pending_review', 'export_changed'))
        (self.work / 'exports/solution.export').write_text('changed before\n')
        record, calls, _ = self.run_nanoda([('', 0, 'success')])
        self.assertEqual((record['status'], record['reason'], len(calls)), ('pending_review', 'export_changed', 0))

    def test_no_pinned_export_runs_nothing(self):
        data = v.receipt(); data['kernels'] = {'lean': {'status': 'passed'}}; v.save(data)
        record, calls, _ = self.run_nanoda([('', 0, 'success')])
        self.assertEqual((record['status'], record['reason'], calls), ('incomplete', 'no_solution_export', []))

    def test_runs_only_after_the_lean_check_passed(self):
        # Reviewer note a: verify_incore pins the export hash also when compare or leanchecker failed.
        for status in ['rejected', 'pending_review', 'incomplete', None]:
            data = v.receipt(); data['kernels']['lean']['status'] = status; v.save(data)
            record, calls, _ = self.run_nanoda([('', 0, 'success')])
            self.assertEqual((record['status'], record['reason'], calls), ('incomplete', 'lean_not_passed', []))

    def test_export_unchanged_is_on_the_record(self):
        record, _, _ = self.run_nanoda([('', 0, 'success')])
        self.assertIs(record['export_unchanged'], True)
        # Reviewer note b: a resource stop on the last attempt keeps its reason, and the record still shows the change.
        record, calls, _ = self.run_nanoda([('', 137, 'oom-kill')] * 3, tamper_at=2)
        self.assertEqual((record['status'], record['reason'], len(calls)), ('incomplete', 'out_of_memory', 3))
        self.assertIs(record['export_unchanged'], False)
        record, calls, _ = self.run_nanoda([('', 0, 'success')])
        self.assertEqual((record['reason'], record['export_unchanged'], len(calls)), ('export_changed', False, 0))

    def test_verify_runs_the_in_core_nanoda_unit(self):
        rec = {'checker': 'incore', 'status': 'passed', 'reason': 'nanoda_acceptance', 'nanoda_threads': 4, 'nanoda_stack_mib': 256}
        data = v.receipt(); data['kernels']['lean']['status'] = 'passed'; data['axiom_audit'] = {'status': 'passed'}; v.save(data)
        with patch.object(v, 'sandbox_preflight'), patch.object(v, 'incore_check', return_value=True), \
             patch.object(v, 'verify_incore_nanoda', return_value=rec) as run:
            v.verify(['nanoda'])
        run.assert_called_once()
        self.assertEqual(v.receipt()['kernels']['nanoda'], rec)

class SelfTestExporterTests(Base):
    """The exporter leg of incore_self_test (slice 2, Reviewer note 1): our lean4export and the toolchain's leanexport must
    write the same bytes for every fixture, or setup stops before any verdict case runs."""
    def run_self_test(self, differ=None, exports=None):
        exports = [] if exports is None else exports

        def run(args, cwd=None, env=None, stdout=None, check=False, **kwargs):
            exporter, name = Path(args[0]).name, args[1]
            exports.append((exporter, name))
            stdout.write((b'other ' if exporter == 'leanexport' and name == differ else b'same ') + name.encode())
            return None
        with patch.object(v, 'command'), patch.object(v.subprocess, 'run', side_effect=run):
            v.incore_self_test(Path('/toolchain/bin'), {})
        return exports

    def test_a_difference_stops_setup_and_names_the_fixture(self):
        with self.assertRaises(ValueError) as stop:
            self.run_self_test(differ='BigLiteral')
        self.assertIn('BigLiteral', str(stop.exception))
        report = json.loads((self.art / 'incore-selftest.json').read_text())['exporters']
        self.assertNotEqual(report['BigLiteral']['sha256'], report['BigLiteral']['leanexport_sha256'])
        self.assertEqual(report['Good']['sha256'], report['Good']['leanexport_sha256'])

    def test_both_exporters_run_on_every_source(self):
        exports = []
        # The fake exports are not NDJSON, so the mutation step after the exporter leg stops the run.
        with self.assertRaises(json.JSONDecodeError):
            self.run_self_test(exports=exports)
        names = [n for e, n in exports if e == 'lean4export']
        self.assertEqual(names, incore.EXPORTER_SOURCES)
        self.assertEqual([n for e, n in exports if e == 'leanexport'], incore.EXPORTER_SOURCES)

class SandboxTests(Base):
    def test_exports_are_read_only_and_only_when_asked(self):
        exports = self.work / 'exports'
        args = v.sandbox_args(scratch=self.work / 'scratch-x', exports=exports)
        self.assertIn(['--ro-bind', str(exports), str(exports)], [args[i:i + 3] for i in range(len(args))])
        self.assertNotIn(str(exports), v.sandbox_args())

    def test_the_exporter_alone_when_it_was_built_alone(self):
        self.assertEqual(v.exporter_binary(), self.work / 'tools/comparator/.lake/packages/lean4export/.lake/build/bin/lean4export')
        (self.work / 'tools/lean4export').mkdir(parents=True)
        self.assertEqual(v.exporter_binary(), self.work / 'tools/lean4export/.lake/build/bin/lean4export')



class InsideTests(Base):
    """inside.py's export phases of the in-core check (the units incore-challenge and incore-solution)."""
    class Exec(Exception):
        pass

    def inside(self, phase, extra_patches=()):
        calls = []

        def execve(path, args, env):
            calls.append((path, args, env)); raise self.Exec()
        with patch.object(sys, 'argv', ['inside.py', str(self.work), phase]), \
             patch.object(os, 'execve', side_effect=execve), self.assertRaises(self.Exec):
            for p in extra_patches:
                p.start()
            try:
                runpy.run_path(str(ROOT / 'scripts/inside.py'), run_name='__main__')
            finally:
                for p in extra_patches:
                    p.stop()
        return calls

    def test_the_outer_phase_removes_the_old_challenge_and_enters_lake_env(self):
        challenge = self.work / 'stage/.lake/build/lib/lean/VerifierChallenge.olean'
        challenge.parent.mkdir(parents=True); challenge.write_text('stale')
        lake = str(self.work / 'tools/elan/toolchains/leanprover--lean4---v4.35.0/bin/lake')
        for phase in ['incore-challenge', 'incore-solution']:
            calls = self.inside(phase)
            self.assertEqual(calls[0][:2], (lake, [lake, 'env', '/usr/bin/python3', str(self.work / 'control/inside.py'),
                                                   str(self.work), phase + '-exec']))
        self.assertFalse(challenge.exists())

    def test_the_exec_phase_builds_then_exports_into_a_new_file(self):
        v.write_json(self.work / 'control/export-names.json', ['Race.bound', 'Nat'])
        for phase, module, which in [('incore-challenge-exec', 'VerifierChallenge', 'challenge'),
                                     ('incore-solution-exec', 'Main', 'solution')]:
            runs, opens, dups = [], [], []

            def fake_open(path, flags, mode=0o777):
                opens.append((path, flags, mode)); return 99
            with patch.dict(os.environ, {'COMPARATOR_LEAN4EXPORT': '/tools/lean4export', 'PATH': '/lake/bin:/usr/bin'}):
                calls = self.inside(phase, [patch('subprocess.run', side_effect=lambda a, **k: runs.append((a, k['env']['PATH']))),
                                            patch.object(os, 'open', side_effect=fake_open),
                                            patch.object(os, 'dup2', side_effect=lambda a, b: dups.append((a, b))),
                                            patch.object(os, 'close')])
            self.assertEqual(runs, [(['lake', 'build', module], str(self.work / 'control/bin') + ':/lake/bin:/usr/bin')])
            self.assertEqual(opens[0][0], f'/tmp/{which}.export')
            self.assertEqual(opens[0][1] & (os.O_EXCL | os.O_NOFOLLOW | os.O_CREAT), os.O_EXCL | os.O_NOFOLLOW | os.O_CREAT)
            self.assertEqual(dups, [(99, 1)])
            self.assertEqual(calls[0][:2], ('/tools/lean4export', ['/tools/lean4export', module, '--', 'Race.bound', 'Nat']))

    def test_bad_export_names_stop_the_unit(self):
        v.write_json(self.work / 'control/export-names.json', ['Race.bound', 3])
        with patch.object(sys, 'argv', ['inside.py', str(self.work), 'incore-solution-exec']), \
             patch.dict(os.environ, {'COMPARATOR_LEAN4EXPORT': '/tools/lean4export'}), \
             patch('subprocess.run') as run, patch.object(os, 'execve', side_effect=AssertionError('no execve')), \
             self.assertRaises(ValueError):
            runpy.run_path(str(ROOT / 'scripts/inside.py'), run_name='__main__')
        run.assert_not_called()

class SwapTests(unittest.TestCase):
    def test_the_in_core_units_get_the_lean_units_swap_and_reserve(self):
        with patch.dict(os.environ, {'BOS_SPLIT': 'true'}), patch.object(v, 'large_check_swap', return_value=False):
            for name in verdicts.INCORE_UNITS:
                self.assertEqual(v.kernel_swap_limit(name), v.SWAP_BYTES, name)
                self.assertFalse(v.host_reserve(name), name)
        with patch.dict(os.environ, {'BOS_SPLIT': 'true'}), patch.object(v, 'large_check_swap', return_value=True), \
             patch.object(v, 'chain_swap_bytes', return_value=40 * 1024**3):
            for name in verdicts.INCORE_UNITS:
                self.assertEqual(v.kernel_swap_limit(name), 40 * 1024**3, name)
                self.assertTrue(v.host_reserve(name), name)


if __name__ == '__main__':
    unittest.main()

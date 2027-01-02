"""Pins of the GitHub job's exact host commands: the bwrap sandbox, the systemd-run unit per stage and the setup steps.
The split build (docs/execution.md) must not change them. Ported from the desktop-path branch (b76a86d)."""
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import time
import unittest
from unittest.mock import patch, Mock

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / 'scripts'))
import verifier as v

TC = 'leanprover--lean4---v4.34.1'
ACCEPT = 'Lean default kernel accepts the solution\nYour solution is okay!\nnanoda kernel accepts the solution\n'


class Base(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory(); self.addCleanup(tmp.cleanup)
        self.work, self.art = Path(tmp.name) / 'bos-verifier', Path(tmp.name) / 'artifacts'
        for target, value in [('WORK', self.work), ('ART', self.art), ('SWAP_DIR', Path(tmp.name) / 'mnt')]:
            p = patch.object(v, target, value); p.start(); self.addCleanup(p.stop)
        # These pins are for a one-job run; the split lean stage's swap has its own test.
        p = patch.dict(os.environ); p.start(); self.addCleanup(p.stop); os.environ.pop('BOS_SPLIT', None)
        self.active = set()  # Swap files that `swapon --show` lists, for run_verify.
        profile = json.loads((ROOT / 'profiles/direct.json').read_text())['dft']
        (self.work / 'control').mkdir(parents=True); (self.work / 'tools').mkdir()
        v.write_json(self.work / 'control/request.json', {'request': {'lean_toolchain': 'leanprover/lean4:v4.34.1'},
                                                          'profile': profile, 'names': ['Race.bound']})
        self.art.mkdir()
        v.save({'started_unix': 1000.0, 'steps': [], 'theorem_names': ['Race.bound'],
                'kernels': {'lean': {'status': 'not_started'}, 'nanoda': {'status': 'not_started'}},
                'axiom_audit': {'status': 'not_started'}})

    def sandbox(self, config_write=False):
        W = str(self.work)
        args = ['/usr/bin/bwrap', '--unshare-all', '--die-with-parent', '--new-session',
                '--ro-bind', '/usr', '/usr', '--symlink', 'usr/bin', '/bin',
                '--symlink', 'usr/lib', '/lib', '--symlink', 'usr/lib64', '/lib64',
                '--ro-bind', '/etc/ld.so.cache', '/etc/ld.so.cache',
                '--proc', '/proc', '--dev', '/dev', '--ro-bind', f'{W}/stage', f'{W}/stage',
                '--bind', f'{W}/stage/.lake/build', f'{W}/stage/.lake/build',
                '--ro-bind', f'{W}/cache/.lake/packages', f'{W}/stage/.lake/packages',
                '--ro-bind', f'{W}/tools', f'{W}/tools', '--ro-bind', f'{W}/control', f'{W}/control',
                '--bind', f'{W}/scratch', '/tmp', '--chdir', f'{W}/stage', '--clearenv']
        if config_write:
            args += ['--bind', f'{W}/stage/.lake/config', f'{W}/stage/.lake/config']
        if Path('/etc/alternatives/which').exists():
            args += ['--ro-bind', '/etc/alternatives/which', '/etc/alternatives/which']
        for k, value in [('PATH', f'{W}/control/bin:{W}/tools/elan/toolchains/{TC}/bin:/usr/bin:/bin'), ('HOME', '/tmp'),
                         ('TMPDIR', '/tmp'), ('LEAN_NUM_THREADS', '4'), ('COMPARATOR_LANDRUN', f'{W}/tools/landrun/landrun'),
                         ('COMPARATOR_LEAN4EXPORT', f'{W}/tools/comparator/.lake/packages/lean4export/.lake/build/bin/lean4export'),
                         ('COMPARATOR_NANODA', f'{W}/tools/nanoda/target/release/nanoda_bin')]:
            args += ['--setenv', k, value]
        return args


class SandboxPinTests(Base):
    def test_sandbox_args_are_unchanged(self):
        self.assertEqual(v.sandbox_args(), self.sandbox())
        self.assertEqual(v.sandbox_args(config_write=True), self.sandbox(config_write=True))


class VerifyPinTests(Base):
    def test_each_stage_runs_in_the_same_systemd_unit(self):
        launched, runs, commands = [], [], []

        def popen(args, stdout=None, stderr=None, **kwargs):
            launched.append(args); stdout.write(ACCEPT); stdout.flush()
            return Mock(poll=Mock(return_value=0), wait=Mock(return_value=0))

        def run(args, **kwargs):
            runs.append(args)
            return Mock(stdout='success\n', returncode=0)

        with patch.object(v.subprocess, 'Popen', side_effect=popen), patch.object(v.subprocess, 'run', side_effect=run), \
             patch.object(v, 'command', side_effect=lambda args, label, *a, **k: commands.append((label, [str(x) for x in args]))), \
             patch.object(v, 'active_swaps', return_value=set()), \
             patch.object(v.time, 'time', return_value=1000.0), patch.object(v.shutil, 'disk_usage', return_value=Mock(free=100 * 1024**3)):
            v.verify(['lean', 'audit', 'nanoda'])
        W, uid, gid = str(self.work), str(os.getuid()), str(os.getgid())
        swap = str(self.work / 'bos-kernel.swap')
        self.assertEqual([c[0] for c in commands], ['sandbox-preflight', 'kernel-swap-allocate', 'kernel-swap-permissions',
                                                    'kernel-swap-format', 'kernel-swap-enable'])
        self.assertEqual(commands[0][1][:len(self.sandbox()) + 2], self.sandbox() + ['/usr/bin/python3', '-c'])
        self.assertEqual(commands[1:], [('kernel-swap-allocate', ['sudo', 'fallocate', '-l', '16G', swap]),
                                        ('kernel-swap-permissions', ['sudo', 'chmod', '600', swap]),
                                        ('kernel-swap-format', ['sudo', 'mkswap', swap]),
                                        ('kernel-swap-enable', ['sudo', 'swapon', swap])])
        # nanoda has its own limit: 60 min after this short Lean check (task 4fe72dc6).
        for args, kernel, swap_limit, seconds in zip(launched, ['lean', 'audit', 'nanoda'], ['0', '0', str(16 * 1024**3)], [20100, 20100, 3600]):
            self.assertEqual(args, ['sudo', 'systemd-run', '--wait', '--pipe', '--unit=bos-verifier-' + kernel,
                                    '--uid=' + uid, '--gid=' + gid,
                                    '--property=RestrictAddressFamilies=~AF_UNIX', '--property=Nice=10',
                                    '--property=CPUQuota=400%', '--property=MemoryMax=14G', '--property=MemorySwapMax=' + swap_limit,
                                    f'--property=RuntimeMaxSec={seconds}', '--property=TasksMax=4096',
                                    *self.sandbox(), '/usr/bin/python3', f'{W}/control/inside.py', W, kernel])
        self.assertEqual(runs, [['sudo', 'systemctl', 'show', 'bos-verifier-' + k, '--property=Result', '--value']
                                for k in ['lean', 'audit', 'nanoda']])
        data = v.receipt()
        self.assertEqual(data['kernels']['lean'], {
            'systemd_result': 'success', 'status': 'passed', 'reason': 'comparator_acceptance', 'exit_code': 0,
            'wall_seconds': data['kernels']['lean']['wall_seconds'], 'sampled_peak_cgroup_bytes': 0,
            'memory_limit_bytes': 14 * 1024**3, 'sampled_peak_swap_bytes': 0, 'swap_limit_bytes': 0,
            'sampled_peak_tasks': 0, 'tasks_limit': 4096, 'guard_stop': None, 'log': 'lean.log',
            'attempts': [{'lake_jobs': 4, 'exit_code': 0, 'systemd_result': 'success',
                          'wall_seconds': data['kernels']['lean']['attempts'][0]['wall_seconds'], 'sampled_peak_cgroup_bytes': 0,
                          'memory_limit_bytes': 14 * 1024**3, 'sampled_peak_swap_bytes': 0, 'swap_limit_bytes': 0,
                          'sampled_peak_tasks': 0, 'tasks_limit': 4096, 'guard_stop': None}]})
        self.assertEqual(data['kernels']['nanoda']['swap_limit_bytes'], 16 * 1024**3)
        self.assertEqual((self.work / 'control/lake-workers.txt').read_text(), '4\n')
        self.assertEqual(data['axiom_audit']['status'], 'invalid_output')  # The fixture log prints no axioms.

    def test_the_lean_stage_of_a_split_run_gets_the_kernel_swap(self):
        os.environ['BOS_SPLIT'] = 'true'
        self.assertEqual([v.kernel_swap_limit(k) for k in ['lean', 'audit', 'nanoda']], [16 * 1024**3, 0, 16 * 1024**3])
        os.environ['BOS_SPLIT'] = 'false'
        self.assertEqual([v.kernel_swap_limit(k) for k in ['lean', 'audit', 'nanoda']], [0, 0, 16 * 1024**3])
        os.environ['BOS_SPLIT'] = 'true'
        launched, calls = self.run_verify(['lean', 'audit', 'nanoda'], [(ACCEPT, 'success'), ('', 'success'), (ACCEPT, 'success')])
        # One swap file for the job, made before the lean stage; /mnt is used when it has room.
        self.assertEqual([c for c in calls if isinstance(c, str) and c.startswith('kernel-swap')],
                         ['kernel-swap-allocate', 'kernel-swap-permissions', 'kernel-swap-format', 'kernel-swap-enable'])
        self.assertEqual(v.receipt()['kernels']['lean']['swap_limit_bytes'], 16 * 1024**3)
        self.assertTrue((self.work / 'bos-kernel.swap').exists())
        # A later stage of the same job reuses the active file, also when /mnt has room now.
        (v.SWAP_DIR).mkdir()
        _, calls = self.run_verify(['nanoda'], [(ACCEPT, 'success')])
        self.assertFalse([c for c in calls if isinstance(c, str) and c.startswith('kernel-swap')])
        # A file that swapon does not list (an attempt stopped before swapon) is made again, on /mnt now.
        self.active.clear()
        _, calls = self.run_verify(['nanoda'], [(ACCEPT, 'success')])
        self.assertEqual([c for c in calls if isinstance(c, str) and c.startswith('kernel-swap')],
                         ['kernel-swap-remove', 'kernel-swap-allocate', 'kernel-swap-permissions', 'kernel-swap-format',
                          'kernel-swap-enable'])
        self.assertFalse((self.work / 'bos-kernel.swap').exists())
        self.assertTrue((v.SWAP_DIR / 'bos-kernel.swap').exists())

    def test_a_chain_unit_sizes_its_swap_from_the_free_disk(self):
        GiB = 1024**3
        v.SWAP_DIR.mkdir()
        for free, size in [(100 * GiB, 64 * GiB), (40 * GiB + 5, 30 * GiB), (20 * GiB, 16 * GiB), (5 * GiB, 16 * GiB)]:
            with self.subTest(free=free), patch.object(v.shutil, 'disk_usage', return_value=Mock(free=free)):
                self.assertEqual(v.chain_swap_bytes(), size)
                self.assertEqual([v.kernel_swap_limit(k) for k in ['export', 'check']], [size, size])
        # This job's own file counts as free disk, so a later unit asks for the same size.
        (v.SWAP_DIR / 'bos-kernel.swap').write_bytes(b'x' * 1024)
        with patch.object(v.shutil, 'disk_usage', return_value=Mock(free=30 * GiB - 1024)):
            self.assertEqual(v.chain_swap_bytes(), 20 * GiB)
        # Other units keep SWAP_BYTES.
        with patch.object(v.shutil, 'disk_usage', return_value=Mock(free=100 * GiB)):
            self.assertEqual(v.kernel_swap_limit('nanoda'), 16 * GiB)

    def test_a_large_check_swap_profile_gives_the_split_check_units_a_chain_swap(self):
        GiB = 1024**3
        v.SWAP_DIR.mkdir()
        data = v.receipt(); data['profile'] = {'runner': 'github-split', 'large_check_swap': True}; v.save(data)
        with patch.object(v.shutil, 'disk_usage', return_value=Mock(free=100 * GiB)):
            os.environ['BOS_SPLIT'] = 'true'
            self.assertEqual([v.kernel_swap_limit(k) for k in ['build', 'lean', 'audit', 'nanoda']], [0, 64 * GiB, 0, 64 * GiB])
            # A one-job run of the same profile (a PR or maintainer run without the split) keeps the old rule.
            os.environ['BOS_SPLIT'] = 'false'
            self.assertEqual([v.kernel_swap_limit(k) for k in ['build', 'lean', 'audit', 'nanoda']], [0, 0, 0, 16 * GiB])
            # Without the key, or with a value that is not true, a split check keeps SWAP_BYTES.
            os.environ['BOS_SPLIT'] = 'true'
            for profile in [{'runner': 'github-split'}, {'runner': 'github-split', 'large_check_swap': 1}, None]:
                data['profile'] = profile; v.save(data)
                self.assertEqual([v.kernel_swap_limit(k) for k in ['lean', 'nanoda']], [16 * GiB, 16 * GiB], repr(profile))
        # prepare refuses the key off a split profile, and any value but true.
        v.check_large_check_swap({'runner': 'github-split', 'large_check_swap': True})
        v.check_large_check_swap({'runner': 'github'})
        for profile in [{'runner': 'github', 'large_check_swap': True}, {'runner': 'github-chain', 'large_check_swap': True},
                        {'large_check_swap': True}, {'runner': 'github-split', 'large_check_swap': False},
                        {'runner': 'github-split', 'large_check_swap': 'true'}]:
            with self.subTest(profile=profile), self.assertRaises(ValueError):
                v.check_large_check_swap(profile)

    def test_a_large_check_swap_unit_leaves_room_for_the_runner(self):
        # Task 8a7e3fa9 (Lead, 2026-12-15, option A'): the units with the large swap get low CPU and I/O weights and a high
        # OOMScoreAdjust; every other unit gets none. Every unit keeps MemoryMax 14G (memory_limit_bytes 14 GiB). Only the
        # host_reserve units record what the kernel applied.
        GiB = 1024**3
        v.SWAP_DIR.mkdir()
        data = v.receipt(); data['profile'] = {'runner': 'github-split', 'large_check_swap': True}; v.save(data)

        def launch(kernel):
            seen = []
            def popen(args, **kwargs):
                seen.append(args); return Mock(poll=Mock(return_value=0), wait=Mock(return_value=0))
            with patch.object(v.subprocess, 'Popen', side_effect=popen), \
                 patch.object(v.subprocess, 'run', return_value=Mock(stdout='success\n', returncode=0)), \
                 patch.object(v, 'prepare_kernel_swap', side_effect=lambda size: size), \
                 patch.object(v.shutil, 'disk_usage', return_value=Mock(free=100 * GiB)):
                usage = v.launch_github(kernel, ['true'], 10**10)[4]
            self.assertEqual('host_reserve_applied' in usage, v.host_reserve(kernel))
            return seen[0], usage['memory_limit_bytes']

        weights = ['--property=CPUWeight=20', '--property=IOWeight=10', '--property=OOMScoreAdjust=500']
        for split, kernel, weighted in [('true', 'lean', True), ('true', 'nanoda', True), ('true', 'audit', False),
                                        ('true', 'build', False), ('false', 'lean', False), ('false', 'nanoda', False)]:
            with self.subTest(split=split, kernel=kernel):
                os.environ['BOS_SPLIT'] = split
                args, limit = launch(kernel)
                self.assertIn('--property=MemoryMax=14G', args)
                self.assertEqual(limit, 14 * GiB)
                self.assertEqual([a for a in args if a in weights], weights if weighted else [])
        # A check chain's export and check units swap too, on every profile (verifier #475, run 53210823716: runner lost).
        for kernel in ['export', 'check']:
            data['profile'] = {'runner': 'github-chain'}; v.save(data)
            args, limit = launch(kernel)
            self.assertEqual((('--property=MemoryMax=14G' in args), limit, [a for a in args if a in weights]), (True, 14 * GiB, weights))
        # Without the key, a split check gets no weights.
        os.environ['BOS_SPLIT'] = 'true'
        data['profile'] = {'runner': 'github-split'}; v.save(data)
        args, limit = launch('lean')
        self.assertEqual((('--property=MemoryMax=14G' in args), limit, [a for a in args if a in weights]), (True, 14 * GiB, []))

    def test_host_reserve_applied_reads_the_kernel_state(self):
        # The receipt shows what the kernel applied: a controller that is off has no weight file (null), so a setting
        # that does nothing is visible.
        cgroup = Path(self.work) / 'unit.service'; cgroup.mkdir(parents=True)
        (cgroup / 'cgroup.procs').write_text(f'{os.getpid()}\n')
        (cgroup / 'cpu.weight').write_text('20\n')
        applied = v.host_reserve_applied(cgroup)
        self.assertEqual((applied['cpu.weight'], applied['io.weight']), ('20', None))
        self.assertEqual(applied['oom_score_adj'], Path(f'/proc/{os.getpid()}/oom_score_adj').read_text().strip())
        (cgroup / 'cgroup.procs').write_text('')
        self.assertEqual(v.host_reserve_applied(cgroup)['oom_score_adj'], None)
        self.assertEqual(v.host_reserve_applied(cgroup / 'gone'), {'cpu.weight': None, 'io.weight': None, 'oom_score_adj': None})

    def test_a_large_swap_falls_back_to_swap_bytes_and_reuses_the_active_file(self):
        GiB = 1024**3
        allocated = []
        def command(args, label, *a, **k):
            if label == 'kernel-swap-allocate':
                allocated.append(args[3]); Path(args[4]).write_bytes(b'')
        v.SWAP_DIR.mkdir()
        with patch.object(v, 'command', side_effect=command), patch.object(v, 'active_swaps', return_value=set()):
            with patch.object(v.shutil, 'disk_usage', return_value=Mock(free=60 * GiB)):
                self.assertEqual(v.prepare_kernel_swap(40 * GiB), 40 * GiB)
            (v.SWAP_DIR / 'bos-kernel.swap').unlink()
            with patch.object(v.shutil, 'disk_usage', return_value=Mock(free=25 * GiB)):
                self.assertEqual(v.prepare_kernel_swap(40 * GiB), 16 * GiB)
            for bad in [16 * GiB + 1, 8 * GiB]:
                with self.assertRaises(ValueError):
                    v.prepare_kernel_swap(bad)
        self.assertEqual(allocated, ['40G', '16G'])
        with patch.object(v, 'active_swaps', return_value={str(v.SWAP_DIR / 'bos-kernel.swap')}), patch.object(v, 'command') as c:
            (v.SWAP_DIR / 'bos-kernel.swap').write_bytes(b'x' * 4096)
            self.assertEqual(v.prepare_kernel_swap(64 * GiB), 4096)
            c.assert_not_called()

    def test_without_swap_disk_the_split_lean_check_runs_without_swap_and_nanoda_stops(self):
        os.environ['BOS_SPLIT'] = 'true'
        with patch.object(v.shutil, 'disk_usage', return_value=Mock(free=5 * 1024**3)), \
             patch.object(v.subprocess, 'Popen', side_effect=lambda args, stdout=None, **k: (stdout.write(ACCEPT), stdout.flush(),
                          Mock(poll=Mock(return_value=0), wait=Mock(return_value=0)))[2]), \
             patch.object(v.subprocess, 'run', return_value=Mock(stdout='success\n', returncode=0)), \
             patch.object(v, 'command'), patch.object(v, 'active_swaps', return_value=set()), \
             patch.object(v.time, 'time', return_value=1000.0), patch('builtins.print') as printed:
            v.verify(['lean'])
            printed.assert_any_call('kernel swap: not enough disk, lean runs without swap', flush=True)
            self.assertEqual(v.receipt()['kernels']['lean']['swap_limit_bytes'], 0)
            self.assertEqual(v.receipt()['kernels']['lean']['status'], 'passed')
            with self.assertRaises(v.NoSwapDisk):
                v.verify(['nanoda'])

    def run_verify(self, kernels, outputs):
        """v.verify() with one (log text, systemd result) per launch; returns (unit, Lake workers) per launch and the systemctl calls."""
        launched, runs, outputs = [], [], list(outputs)
        self.threads = []  # control/nanoda-threads.txt at each launch (None: no file)
        self.stacks = []  # control/nanoda-stack.txt at each launch (None: no file)
        (self.work / 'control/nanoda-stack.txt').unlink(missing_ok=True)
        (self.work / 'control/chain-targets.txt').write_text('Submission\n')

        def popen(args, stdout=None, stderr=None, **kwargs):
            text, result = outputs.pop(0)
            launched.append((args[4].removeprefix('--unit='), (self.work / 'control/lake-workers.txt').read_text().strip()))
            threads_file = self.work / 'control/nanoda-threads.txt'
            self.threads.append(threads_file.read_text().strip() if threads_file.exists() else None)
            stack_file = self.work / 'control/nanoda-stack.txt'
            self.stacks.append(stack_file.read_text().strip() if stack_file.exists() else None)
            runs.append(result); stdout.write(text); stdout.flush()
            return Mock(poll=Mock(return_value=0), wait=Mock(return_value=0 if result == 'success' else 1))

        def run(args, **kwargs):
            if args[2] == 'show':
                return Mock(stdout=runs.pop(0) + '\n', returncode=0)
            calls.append(args); return Mock(stdout='', returncode=0)

        def command(args, label, *a, **k):
            calls.append(label)
            if label == 'kernel-swap-allocate':
                Path(args[-1]).touch()
            if label == 'kernel-swap-enable':
                self.active.add(str(args[-1]))
            if label == 'kernel-swap-remove':
                Path(args[-1]).unlink()

        calls = []
        with patch.object(v.subprocess, 'Popen', side_effect=popen), patch.object(v.subprocess, 'run', side_effect=run), \
             patch.object(v, 'command', side_effect=command), patch.object(v, 'active_swaps', side_effect=lambda: set(self.active)), \
             patch.object(v.time, 'time', return_value=1000.0), patch.object(v.shutil, 'disk_usage', return_value=Mock(free=100 * 1024**3)):
            v.verify(kernels)
        return launched, calls

    def test_an_oom_kill_during_the_build_starts_the_check_again_with_fewer_lake_workers(self):
        building = '✔ [10/20] Built Submission.A\n'
        done = 'VERIFIER source chain 0: exit=0 seconds=9.000\n'
        launched, calls = self.run_verify(['lean'], [(building, 'oom-kill'), (building, 'oom-kill'), (done + ACCEPT, 'success')])
        self.assertEqual(launched, [('bos-verifier-lean', '4'), ('bos-verifier-lean', '3'), ('bos-verifier-lean', '2')])
        reset = ['sudo', 'systemctl', 'reset-failed', 'bos-verifier-lean']
        self.assertEqual(calls, ['sandbox-preflight', reset, reset])
        lean = v.receipt()['kernels']['lean']
        self.assertEqual((lean['status'], lean['reason']), ('passed', 'comparator_acceptance'))
        self.assertEqual([(a['lake_jobs'], a['systemd_result']) for a in lean['attempts']], [(4, 'oom-kill'), (3, 'oom-kill'), (2, 'success')])
        self.assertEqual(v.receipt()['lake_workers'], 2)
        self.assertIn('VERIFIER lean: oom-kill during the build, the check starts again with 3 Lake workers\n',
                      (self.art / 'lean.log').read_text())
        # The outcome reads only the last attempt: an oom-kill and then a source error is a rejection.
        error = 'error: Submission/A.lean:1:2: unsolved goals\nerror: build failed\n'
        self.run_verify(['lean'], [(building, 'oom-kill'), (error, 'exit-code')])
        self.assertEqual(v.receipt()['kernels']['lean']['reason'], 'lean_compile_error')

    def test_no_new_attempt_after_the_build_finished_or_at_one_worker(self):
        done = 'VERIFIER source chain 0: exit=0 seconds=9.000\n'
        launched, _ = self.run_verify(['lean'], [(done, 'oom-kill')])
        self.assertEqual(launched, [('bos-verifier-lean', '4')])
        self.assertEqual(v.receipt()['kernels']['lean']['reason'], 'out_of_memory')
        data = v.receipt(); data['lake_workers'] = 1; v.save(data)
        launched, _ = self.run_verify(['lean'], [('', 'oom-kill')])
        self.assertEqual(launched, [('bos-verifier-lean', '1')])

    def test_job_2_starts_at_the_last_count_of_job_1_and_nanoda_at_that_of_lean(self):
        data = v.receipt()
        data['build'] = {'systemd_result': 'success', 'attempts': [{'lake_jobs': 4, 'systemd_result': 'oom-kill'},
                                                                 {'lake_jobs': 2, 'systemd_result': 'success'}]}
        v.save(data)
        building = '✔ [10/20] Built Submission.A\n'
        launched, calls = self.run_verify(['lean', 'audit'], [(building, 'oom-kill'), (ACCEPT, 'success'), ('', 'success')])
        self.assertEqual(launched, [('bos-verifier-lean', '2'), ('bos-verifier-lean', '1'), ('bos-verifier-audit', '1')])
        launched, calls = self.run_verify(['nanoda'], [(building, 'oom-kill')])
        self.assertEqual(launched, [('bos-verifier-nanoda', '1')])
        # Swap is made once per job, also when the check starts again.
        data = v.receipt(); data['lake_workers'] = 2; v.save(data)
        (self.work / 'bos-kernel.swap').unlink(); self.active.clear()  # A new job: no swap yet.
        launched, calls = self.run_verify(['nanoda'], [(building, 'oom-kill'), (ACCEPT, 'success')])
        self.assertEqual(launched, [('bos-verifier-nanoda', '2'), ('bos-verifier-nanoda', '1')])
        self.assertEqual([c for c in calls if isinstance(c, str) and c.startswith('kernel-swap')],
                         ['kernel-swap-allocate', 'kernel-swap-permissions', 'kernel-swap-format', 'kernel-swap-enable'])

    def test_an_oom_kill_of_nanoda_after_the_build_starts_it_again_with_2_then_1_threads(self):
        # Task be5e47b3 (Lead, 2026-11-23): 4, then 2, then 1 nanoda threads; the Lake workers stay as they were.
        done = 'VERIFIER source chain 0: exit=0 seconds=9.000\n'
        launched, calls = self.run_verify(['nanoda'], [(done, 'oom-kill'), (done, 'oom-kill'), (done + ACCEPT, 'success')])
        self.assertEqual(launched, [('bos-verifier-nanoda', '4')] * 3)
        self.assertEqual(self.threads, ['4', '2', '1'])
        reset = ['sudo', 'systemctl', 'reset-failed', 'bos-verifier-nanoda']
        self.assertEqual([c for c in calls if c == reset], [reset, reset])
        nanoda = v.receipt()['kernels']['nanoda']
        self.assertEqual((nanoda['status'], nanoda['reason']), ('passed', 'comparator_acceptance'))
        self.assertEqual([(a['nanoda_threads'], a['lake_jobs'], a['systemd_result']) for a in nanoda['attempts']],
                         [(4, 4, 'oom-kill'), (2, 4, 'oom-kill'), (1, 4, 'success')])
        self.assertEqual(v.receipt()['nanoda_threads'], 1)
        log = (self.art / 'nanoda.log').read_text()
        self.assertIn('VERIFIER nanoda: oom-kill, the check starts again with 2 nanoda threads\n', log)
        self.assertIn('VERIFIER nanoda: oom-kill, the check starts again with 1 nanoda threads\n', log)
        self.assertEqual([name for name, _ in v.resource_units(v.receipt()) if name.startswith('nanoda')],
                         ['nanoda attempt 1 (4 nanoda threads)', 'nanoda attempt 2 (2 nanoda threads)', 'nanoda attempt 3 (1 nanoda threads)'])
        warnings = v.resource_report(v.receipt())['warnings']
        self.assertIn('nanoda attempt 2 (2 nanoda threads): out-of-memory kill', warnings)
        # Still killed at 1 thread: no fourth attempt, and the outcome is the last attempt's own.
        self.run_verify(['nanoda'], [(done, 'oom-kill')] * 3)
        self.assertEqual(self.threads, ['4', '2', '1'])
        self.assertEqual(v.receipt()['kernels']['nanoda']['reason'], 'out_of_memory')
        # A pass at 4 threads makes no retry, and the file says 4.
        launched, _ = self.run_verify(['nanoda'], [(done + ACCEPT, 'success')])
        self.assertEqual((len(launched), self.threads), (1, ['4']))

    def test_a_nanoda_stack_overflow_starts_the_check_again_with_a_larger_stack(self):
        # verifier#226 (Lead, 2026-11-26): the Lean kernel and the axiom audit passed; nanoda aborted with a stack overflow
        # in a worker (its own 32 MiB default). Every check starts at 256 MiB, then 1024 and 4096 MiB, with the same threads.
        done = 'VERIFIER source chain 0: exit=0 seconds=9.000\n'
        overflow = ("Running nanoda kernel on solution\nnanoda kernel num_threads: 4\n\nthread 'thread_1' (3054) has overflowed its stack\n"
                    'fatal runtime error: stack overflow, aborting\nnanoda kernel rejected the solution\nRunning Lean default kernel on solution.\n'
                    'Lean default kernel accepts the solution\nuncaught exception: nanoda exited with 134\n')
        self.assertTrue(v.nanoda_stack_overflow('exit-code', done + overflow))
        launched, calls = self.run_verify(['nanoda'], [(done + overflow, 'exit-code'), (done + ACCEPT, 'success')])
        self.assertEqual((self.threads, self.stacks), (['4', '4'], ['256', '1024']))
        nanoda = v.receipt()['kernels']['nanoda']
        self.assertEqual((nanoda['status'], nanoda['reason']), ('passed', 'comparator_acceptance'))
        self.assertEqual([(a['nanoda_threads'], a['nanoda_stack_mib'], a['systemd_result']) for a in nanoda['attempts']],
                         [(4, 256, 'exit-code'), (4, 1024, 'success')])
        self.assertEqual((v.receipt()['nanoda_threads'], v.receipt()['nanoda_stack_mib']), (4, 1024))
        self.assertIn('VERIFIER nanoda: stack overflow, the check starts again with a 1024 MiB nanoda stack\n', (self.art / 'nanoda.log').read_text())
        self.assertEqual([c for c in calls if c == ['sudo', 'systemctl', 'reset-failed', 'bos-verifier-nanoda']], [['sudo', 'systemctl', 'reset-failed', 'bos-verifier-nanoda']])
        self.assertEqual([name for name, _ in v.resource_units(v.receipt()) if name.startswith('nanoda')],
                         ['nanoda attempt 1 (4 nanoda threads)', 'nanoda attempt 2 (4 nanoda threads) (1024 MiB nanoda stack)'])
        # Still overflowing at 4096 MiB: no fourth attempt, and the outcome stays for a maintainer (no new reason).
        self.run_verify(['nanoda'], [(done + overflow, 'exit-code')] * 3)
        self.assertEqual(self.stacks, ['256', '1024', '4096'])
        self.assertEqual((v.receipt()['kernels']['nanoda']['status'], v.receipt()['kernels']['nanoda']['reason']), ('pending_review', 'ambiguous_failure'))
        # An overflow, then an oom-kill at the larger stack: fewer threads, the larger stack is kept.
        self.run_verify(['nanoda'], [(done + overflow, 'exit-code'), (done, 'oom-kill'), (done + ACCEPT, 'success')])
        self.assertEqual((self.threads, self.stacks), (['4', '4', '2'], ['256', '1024', '1024']))
        # Not a stack overflow: another nanoda failure, the overflow line without the abort exit, or too little time.
        for text in [done + 'uncaught exception: nanoda exited with 134\n', done + overflow.replace('exited with 134', 'exited with 1')]:
            self.run_verify(['nanoda'], [(text, 'exit-code')])
            self.assertEqual(self.stacks, ['256'])
        self.assertFalse(v.nanoda_stack_overflow('oom-kill', done + overflow))
        clock = iter(range(0, 10**7, 30000))
        with patch.object(v.time, 'monotonic', lambda: next(clock)):
            self.run_verify(['nanoda'], [(done + overflow, 'exit-code'), (done + ACCEPT, 'success')])
        self.assertEqual(self.stacks, ['256'], 'the first attempt took 30000 s, more than the deadline leaves')

    def timed_nanoda(self, lean_seconds, results, job_seconds=None):
        """v.verify(['nanoda']) on a clock that only the attempts move. results: (log text, systemd result, seconds). An attempt that
        would pass its stop time is stopped there, as systemd does. Returns the nanoda record and the time left at each start."""
        data = v.receipt(); data['started_unix'] = 1000.0
        data['kernels'] = {'lean': {'status': 'passed', **({} if lean_seconds is None else {'wall_seconds': lean_seconds})},
                           'nanoda': {'status': 'not_started'}}
        v.save(data)
        (self.work / 'control/chain-targets.txt').write_text('Submission\n')
        clock, left, results = [1000.0 + (v.DEADLINE_SECONDS - job_seconds if job_seconds else 0)], [], list(results)

        def launch(kernel, args, deadline, log_mode='w', build_swap=0):
            text, result, seconds, *usage = results.pop(0)
            left.append(round(deadline - clock[0])); start = clock[0]
            if seconds > deadline - clock[0]:
                text, result, seconds = '', 'timeout', deadline - clock[0]
            clock[0] += seconds
            with (self.art / f'{kernel}.log').open(log_mode) as log: log.write(text)
            return 0 if result == 'success' else 1, result, None, start, usage[0] if usage else {}
        with patch.object(v, 'launch_github', side_effect=launch), patch.object(v, 'sandbox_preflight'), patch.object(v, 'incore_check', return_value=False), \
             patch.object(v.time, 'time', lambda: clock[0]), patch.object(v.time, 'monotonic', lambda: clock[0]), patch.object(v.subprocess, 'run'):
            v.verify(['nanoda'])
        return v.receipt()['kernels']['nanoda'], left

    def test_all_tries_of_nanoda_share_one_own_time_limit(self):
        # Task 4fe72dc6 (Lead, 2027-01-01): 3 times the Lean time, at least 60 min, all tries together; then reason timeout.
        overflow = ("VERIFIER source chain 0: exit=0 seconds=9.000\nnanoda kernel num_threads: 2\n\nthread 'thread_1' (3054) has overflowed its stack\nfatal runtime error: stack overflow, aborting\n"
                    'nanoda kernel rejected the solution\nuncaught exception: nanoda exited with 134\n')
        # #474 (run 53161025528): Lean 1,235 s; nanoda 394 s, 1,779 s, 1,909 s and 3,424 s. The third try cannot end in time.
        record, left = self.timed_nanoda(1235, [(overflow, 'exit-code', 394), (overflow, 'exit-code', 1779)])
        self.assertEqual(left, [3705, 3311])
        self.assertEqual((record['status'], record['reason'], record['own_limit_seconds'], len(record['attempts'])), ('incomplete', 'timeout', 3705, 2))
        # One long try is stopped at the limit; a short Lean check gives 60 min; the job's own deadline stays above all.
        record, left = self.timed_nanoda(2000, [('', 'success', 9000)])
        self.assertEqual((left, record['reason'], record['wall_seconds']), ([6000], 'timeout', 6000))
        record, left = self.timed_nanoda(100, [(ACCEPT, 'success', 3500)])
        self.assertEqual((left, record['status'], record['own_limit_seconds']), ([3600], 'passed', 3600))
        record, left = self.timed_nanoda(3000, [('', 'success', 9000)], job_seconds=2000)
        self.assertEqual((left, record['reason']), ([2000], 'timeout'))
        # An oom-kill keeps its own reason, also when no time is left for fewer threads.
        record, _ = self.timed_nanoda(1235, [('VERIFIER source chain 0: exit=0 seconds=9.000\n', 'oom-kill', 2000)])
        self.assertEqual((record['status'], record['reason'], len(record['attempts'])), ('incomplete', 'out_of_memory', 1))
        # No Lean time in the receipt: no own limit.
        record, left = self.timed_nanoda(None, [(ACCEPT, 'success', 9000)])
        self.assertEqual((left, record['status'], 'own_limit_seconds' in record), ([v.DEADLINE_SECONDS], 'passed', False))

    def test_the_time_limit_never_hides_a_rejection_or_another_failure(self):
        done = 'VERIFIER source chain 0: exit=0 seconds=9.000\n'
        overflow = "thread 'thread_1' (3054) has overflowed its stack\nuncaught exception: nanoda exited with 134\n"
        rejection = 'Nanoda kernel rejected the solution\nassertion failed: self.def_eq(u, v)\n'
        for text in [done + rejection, done + rejection + overflow]:
            record, _ = self.timed_nanoda(1235, [(text, 'exit-code', 3000)])
            self.assertEqual((record['status'], record['reason']), ('rejected', 'nanoda_type_equality_rejection'))
        # Also when time is left for the next stack size: a second try could be cut and hide the rejection.
        record, left = self.timed_nanoda(1235, [(done + rejection + overflow, 'exit-code', 1700)])
        self.assertEqual((record['status'], record['reason'], len(left)), ('rejected', 'nanoda_type_equality_rejection', 1))
        record, _ = self.timed_nanoda(1235, [(done + 'uncaught exception: something else\n', 'exit-code', 3000)])
        self.assertEqual((record['status'], record['reason']), ('pending_review', 'ambiguous_failure'))
        # An overflow at the largest stack had its chance: it stays for a maintainer, as before.
        record, _ = self.timed_nanoda(1235, [(done + overflow, 'exit-code', 100)] * 3)
        self.assertEqual((record['status'], record['reason'], len(record['attempts'])), ('pending_review', 'ambiguous_failure', 3))

    def test_no_further_try_after_a_larger_stack_filled_the_memory(self):
        # Task e98c2cad (Lead, 2027-01-02): the numbers of #498 (run 53283502492), whose third try was killed after 1,316 s.
        import verdicts
        gib = 1024**3
        def usage(memory, swap, **more):
            return {'sampled_peak_nocache_bytes': int(memory * gib), 'memory_limit_bytes': 14 * gib,
                    'sampled_peak_swap_bytes': int(swap * gib), 'swap_limit_bytes': 16 * gib, **more}
        overflow = "VERIFIER source chain 0: exit=0 seconds=9.000\nthread 'thread_1' (3054) has overflowed its stack\nuncaught exception: nanoda exited with 134\n"
        first, full, last = (overflow, 'exit-code', 280, usage(7.55, 9.32)), usage(13.97, 14.02), (ACCEPT, 'success', 100)
        record, left = self.timed_nanoda(3000, [first, (overflow, 'exit-code', 1219, full), last])
        self.assertEqual((record['status'], record['reason'], record['no_retry'], len(left)), ('incomplete', 'out_of_memory', 'memory_full', 2))
        receipt = {'kernels': {'nanoda': record}}
        self.assertIn('filled the memory of our machine', verdicts.nanoda_note(receipt))
        # The memory reason comes before the time limit; the third try still starts when one of the two was not full or is not known.
        record, _ = self.timed_nanoda(367, [first, (overflow, 'exit-code', 1900, full)])
        self.assertEqual((record['reason'], record['no_retry']), ('out_of_memory', 'memory_full'))
        for other in [usage(13.97, 12.7), usage(11.1, 16), {}, usage(13.97, 16, swap_limit_bytes=0), {**full, 'sampled_peak_nocache_bytes': None}]:
            record, left = self.timed_nanoda(3000, [first, (overflow, 'exit-code', 1219, other), last])
            self.assertEqual((record['status'], len(left)), ('passed', 3), other)
            self.assertEqual(verdicts.nanoda_note({'kernels': {'nanoda': record}}), '')
        # A first stack with full memory gets its second try; an oom-kill still goes on with fewer threads.
        record, left = self.timed_nanoda(3000, [(overflow, 'exit-code', 280, full), last])
        self.assertEqual((record['status'], len(left)), ('passed', 2))
        record, left = self.timed_nanoda(3000, [first, ('VERIFIER source chain 0: exit=0 seconds=9.000\n', 'oom-kill', 1219, full), last])
        self.assertEqual((record['status'], len(left)), ('passed', 3))
        # A rejection stays a rejection.
        rejection = 'Nanoda kernel rejected the solution\nassertion failed: self.def_eq(u, v)\n' + overflow
        record, _ = self.timed_nanoda(3000, [first, (rejection, 'exit-code', 1219, full)])
        self.assertEqual((record['status'], 'no_retry' in record), ('rejected', False))

    def test_a_stop_by_the_own_limit_keeps_the_proof_lean_verified(self):
        import verdicts
        names = ['Race.bound']; axioms = ['propext']
        receipt = {'axiom_audit': {'status': 'passed', 'reported_axioms': {'Race.bound': axioms}}, 'verification_stage': 'final',
                   'kernels': {'lean': {'status': 'passed'}, 'nanoda': {'status': 'incomplete', 'reason': 'timeout', 'own_limit_seconds': 3705}},
                   'theorems': {'Race.bound': {'reported_axioms': axioms, 'lean_kernel': 'passed', 'nanoda_kernel': 'incomplete'}}}
        self.assertEqual(verdicts.admission(receipt, names), ('passed', 'lean_and_axiom_passed_nanoda_incomplete'))

    def test_dft_starts_nanoda_at_2_threads(self):
        # Task bfb78433 (run 46169957487, verifier#208 rerun): nanoda peaked at 13.86 GB without page cache (92%)
        # from 4 threads and at 9.46 GB (63%) from 2 threads, 122 vs 134 min.
        profiles = json.loads((Path(__file__).resolve().parents[1] / 'profiles/direct.json').read_text())
        self.assertEqual(profiles['dft']['nanoda_threads_start'], 2)
        self.assertEqual(v.first_nanoda_threads({'profile': profiles['dft']}), 2)
        # The dft233 entrypoint (the dft smoke fixture, smoke.TAG) loads profiles/dft233.json, not direct.json[dft]
        # (submissions.selected_profile). Its smoke #428 (run 50873969621) ran nanoda at 4 threads at 98.6% of the cap
        # without page cache; task ee96ac98 (Lead, 2026-12-21) gives it the board's start.
        dft233 = json.loads((Path(__file__).resolve().parents[1] / 'profiles/dft233.json').read_text())
        self.assertEqual(dft233['nanoda_threads_start'], 2)
        self.assertEqual(v.first_nanoda_threads({'profile': dft233}), 2)

    def test_the_profile_can_start_nanoda_at_fewer_threads_and_a_bad_value_starts_at_4(self):
        done = 'VERIFIER source chain 0: exit=0 seconds=9.000\n'
        for value in [None, 0, 3, 5, '1', True, 1.0]:
            self.assertEqual(v.first_nanoda_threads({'profile': {'nanoda_threads_start': value}}), 4, repr(value))
        self.assertEqual(v.first_nanoda_threads({}), 4)
        for value in [4, 2, 1]:
            self.assertEqual(v.first_nanoda_threads({'profile': {'nanoda_threads_start': value}}), value)
        # A smoke run: start at 1; the file says 1 and an oom-kill there is final.
        data = v.receipt(); data['profile'] = {'nanoda_threads_start': 1}; v.save(data)
        launched, _ = self.run_verify(['nanoda'], [(done + ACCEPT, 'success')])
        self.assertEqual((len(launched), self.threads), (1, ['1']))
        self.assertEqual(v.receipt()['kernels']['nanoda']['attempts'][0]['nanoda_threads'], 1)
        self.run_verify(['nanoda'], [(done, 'oom-kill')])
        self.assertEqual(self.threads, ['1'])
        data = v.receipt(); data['profile'] = {'nanoda_threads_start': 2}; v.save(data)
        self.run_verify(['nanoda'], [(done, 'oom-kill'), (done, 'oom-kill')])
        self.assertEqual(self.threads, ['2', '1'])

    def test_no_nanoda_thread_retry_after_another_failure_a_guard_stop_an_unfinished_build_or_too_little_time(self):
        done = 'VERIFIER source chain 0: exit=0 seconds=9.000\n'
        # A rejection or a timeout is not an out-of-memory kill.
        for result in ['exit-code', 'timeout']:
            self.run_verify(['nanoda'], [(done, result)])
            self.assertEqual(self.threads, ['4'], result)
        # An oom-kill while the build is unfinished is the Lake worker loop's: the thread file keeps 4.
        building = '✔ [10/20] Built Submission.A\n'
        launched, _ = self.run_verify(['nanoda'], [(building, 'oom-kill'), (building, 'oom-kill'), (building, 'oom-kill'), (building, 'oom-kill')])
        self.assertEqual((launched, self.threads), ([('bos-verifier-nanoda', n) for n in '4321'], ['4'] * 4))
        # Time left: a retry needs at least the wall time of the killed attempt (it repeats the export and the Lean replay).
        data = v.receipt(); data['lake_workers'] = 4; v.save(data)
        clock = iter(range(0, 10**7, 30000))
        with patch.object(v.time, 'monotonic', lambda: next(clock)):
            self.run_verify(['nanoda'], [(done, 'oom-kill'), (done + ACCEPT, 'success')])
        self.assertEqual(self.threads, ['4'], 'the first attempt took 30000 s, more than the 20100 s that the deadline leaves')
        self.assertGreater(v.receipt()['kernels']['nanoda']['attempts'][0]['wall_seconds'], 20100)
        self.assertEqual(v.receipt()['kernels']['nanoda']['reason'], 'out_of_memory')

    def test_inside_passes_the_nanoda_thread_count_only_from_the_controllers_file(self):
        """scripts/inside.py, phase nanoda-exec, with a fake Comparator that prints its environment."""
        with tempfile.TemporaryDirectory() as temp:
            work = Path(temp)
            (work / 'control').mkdir()
            (work / 'control/request.json').write_text(json.dumps({'request': {'lean_toolchain': 'leanprover/lean4:v4.34.1'}}))
            fake = work / 'tools/comparator/.lake/build/bin/comparator'
            fake.parent.mkdir(parents=True)
            fake.write_text('#!/bin/sh\necho "threads=${COMPARATOR_NANODA_THREADS-unset}"\n'); fake.chmod(0o755)

            def run(phase, text=None, env=None):
                threads = work / 'control/nanoda-threads.txt'
                threads.unlink(missing_ok=True)
                if text is not None:
                    threads.write_text(text)
                result = subprocess.run([sys.executable, str(ROOT / 'scripts/inside.py'), str(work), phase], capture_output=True, text=True,
                                        env=dict(os.environ, **(env or {})))
                return result.returncode, result.stdout.strip()
            for count in '1234':
                self.assertEqual(run('nanoda-exec', count + '\n'), (0, 'threads=' + count))
            # No file (the Lean check, an older flow): unset, so Comparator keeps its own 4.
            self.assertEqual(run('nanoda-exec'), (0, 'threads=unset'))
            self.assertEqual(run('lean-exec', '2\n'), (0, 'threads=unset'))
            # The file wins over the environment; without a file the environment is not touched (the sandbox starts with an
            # empty one, sandbox_args, so a submission has no way to set it).
            self.assertEqual(run('nanoda-exec', '2\n', {'COMPARATOR_NANODA_THREADS': '1'}), (0, 'threads=2'))
            self.assertEqual(run('nanoda-exec', None, {'COMPARATOR_NANODA_THREADS': '1'}), (0, 'threads=1'))
            # A bad file stops the check before Comparator starts.
            for bad in ['0\n', '5\n', '2', '2\n\n', ' 2\n', 'two\n', '']:
                code, out = run('nanoda-exec', bad)
                self.assertEqual((code != 0, out), (True, ''), repr(bad))

    def test_inside_passes_the_nanoda_stack_size_only_from_the_controllers_file(self):
        """verifier#226: scripts/inside.py, phase nanoda-exec, sets COMPARATOR_NANODA_STACK_MIB from control/nanoda-stack.txt only."""
        with tempfile.TemporaryDirectory() as temp:
            work = Path(temp)
            (work / 'control').mkdir()
            (work / 'control/request.json').write_text(json.dumps({'request': {'lean_toolchain': 'leanprover/lean4:v4.34.1'}}))
            fake = work / 'tools/comparator/.lake/build/bin/comparator'
            fake.parent.mkdir(parents=True)
            fake.write_text('#!/bin/sh\necho "stack=${COMPARATOR_NANODA_STACK_MIB-unset}"\n'); fake.chmod(0o755)

            def run(phase, text=None, env=None):
                stack = work / 'control/nanoda-stack.txt'
                stack.unlink(missing_ok=True)
                if text is not None:
                    stack.write_text(text)
                result = subprocess.run([sys.executable, str(ROOT / 'scripts/inside.py'), str(work), phase], capture_output=True, text=True,
                                        env=dict(os.environ, **(env or {})))
                return result.returncode, result.stdout.strip()
            for size in ['256', '1024', '4096']:
                self.assertEqual(run('nanoda-exec', size + '\n'), (0, 'stack=' + size))
            self.assertEqual(run('nanoda-exec'), (0, 'stack=unset'))
            self.assertEqual(run('lean-exec', '1024\n'), (0, 'stack=unset'))
            self.assertEqual(run('nanoda-exec', '1024\n', {'COMPARATOR_NANODA_STACK_MIB': '4096'}), (0, 'stack=1024'))
            for bad in ['32\n', '512\n', '1024', '1024\n\n', ' 256\n', '']:
                code, out = run('nanoda-exec', bad)
                self.assertEqual((code != 0, out), (True, ''), repr(bad))

    def test_a_bad_count_from_the_build_record_starts_at_4(self):
        for value in [None, 0, 5, '2', True, 2.0]:
            data = v.receipt(); data.pop('lake_workers', None)
            data['build'] = {'attempts': [{'lake_jobs': value}]}; v.save(data)
            self.assertEqual(v.first_lake_workers(v.receipt()), 4)
        for build in [None, [], {'attempts': []}, {'attempts': 'x'}, {'attempts': ['x']}]:
            self.assertEqual(v.first_lake_workers({'build': build}), 4)
        self.assertEqual(v.first_lake_workers({'lake_workers': 3, 'build': {'attempts': [{'lake_jobs': 1}]}}), 3)

    def test_the_profile_gives_the_first_count_when_no_attempt_did(self):
        catalan = json.loads((ROOT / 'profiles/direct.json').read_text())['catalan']
        self.assertEqual(catalan['lake_workers_start'], 1)
        self.assertEqual(v.first_lake_workers({'profile': catalan}), 1)
        self.assertEqual(v.first_lake_workers({'profile': {'lake_workers_start': 2}}), 2)
        # An attempt of this run comes first; a bad profile value starts at 4.
        self.assertEqual(v.first_lake_workers({'profile': catalan, 'build': {'attempts': [{'lake_jobs': 3}]}}), 3)
        self.assertEqual(v.first_lake_workers({'profile': catalan, 'lake_workers': 2}), 2)
        for value in [0, 5, '2', True, None]:
            self.assertEqual(v.first_lake_workers({'profile': {'lake_workers_start': value}}), 4)

    def test_the_deadline_is_335_minutes_on_github(self):
        self.assertEqual(v.DEADLINE_SECONDS, 335 * 60)
        with patch.object(v, 'command'), patch.object(v.time, 'time', return_value=1000.0 + 335 * 60):
            v.verify(['lean', 'audit', 'nanoda'])
        self.assertEqual(v.receipt()['status'], 'timeout')
        self.assertEqual(v.receipt()['kernels']['lean'], {'status': 'not_started'})


class SetupPinTests(Base):
    def test_setup_runs_the_same_steps(self):
        steps = []
        pins = json.loads((ROOT / 'profiles/tools.json').read_text())

        def command(args, label, cwd=None, env=None):
            keep = {k: env[k] for k in ['ELAN_HOME', 'LEAN_NUM_THREADS', 'MATHLIB_CACHE_DIR'] if env and k in env}
            if env: keep['PATH0'] = env['PATH'].split(':')[0]
            steps.append((label, [str(x) for x in args], str(cwd) if cwd else None, keep))

        def clone(url, sha, dest, label, sparse_paths=None):
            dest.mkdir(parents=True); steps.append(('clone', url, sha, str(dest), label))

        lean = self.work / 'tools/elan/toolchains' / TC / 'bin'
        lean.mkdir(parents=True); (lean / 'lean').write_text('')
        def image_check(name):
            return lambda: steps.append((name,))

        exports = []

        def export_digest(lean, exporter, args, cwd, env, label):
            exports.append(label)
            return {'sha256': 'a' * 64, 'bytes': 7}

        patched = pins['lean4export_patches'] + pins['lean4export_identity_patches'] + pins['comparator_nanoda_patches']
        with patch.object(v, 'command', side_effect=command), patch.object(v, 'clone', side_effect=clone), \
             patch.object(v, 'require_runner_image', side_effect=image_check('require-runner-image')), \
             patch.object(v, 'require_bwrap_profile', side_effect=image_check('require-bwrap-profile')), \
             patch.object(v, 'export_digest', side_effect=export_digest), \
             patch.object(v, 'digest', side_effect=lambda p: pins['elan_tar_sha256'] if p.name == 'elan.tar.gz' else
                          {ROOT / x['file']: x['sha256'] for x in patched}.get(p, 'h')):
            v.setup()
        W, T, L = str(self.work), str(self.work / 'tools'), str(lean)
        env = {'ELAN_HOME': f'{T}/elan', 'LEAN_NUM_THREADS': '4'}
        built = dict(env, PATH0=L)
        manifest = json.loads((ROOT / 'profiles/lake-manifest.json').read_text())['packages']
        url = f"https://github.com/leanprover/elan/releases/download/{pins['elan_version']}/elan-x86_64-unknown-linux-gnu.tar.gz"
        expected = [
            ('require-runner-image',),
            ('apt-update', ['sudo', 'apt-get', 'update'], None, {}),
            ('apt-tools', ['sudo', 'apt-get', 'install', '-y', 'bubblewrap', 'build-essential', 'pkg-config', 'libssl-dev', 'apparmor', 'apparmor-profiles'], None, {}),
            ('require-bwrap-profile',),
            ('bwrap-apparmor-policy', ['sudo', 'apparmor_parser', '-r', '/usr/share/apparmor/extra-profiles/bwrap-userns-restrict'], None, {}),
            ('runner-sdk-space', ['sudo', 'rm', '-rf', '--', '/usr/share/dotnet', '/usr/local/lib/android', '/opt/ghc', '/usr/local/.ghcup'], None, {}),
            ('elan-download', ['curl', '--fail', '--location', '--output', f'{T}/elan.tar.gz', url], None, {}),
            ('elan-unpack', ['tar', '-xzf', f'{T}/elan.tar.gz', '-C', T], None, {}),
            ('elan-install', [f'{T}/elan-init', '-y', '--no-modify-path', '--default-toolchain', 'none'], None, dict(env, PATH0=os.environ['PATH'].split(':')[0])),
            ('lean-install', [f'{T}/elan/bin/elan', 'toolchain', 'install', 'leanprover/lean4:v4.34.1'], None, dict(env, PATH0=os.environ['PATH'].split(':')[0])),
            ('clone', 'https://github.com/leanprover/comparator.git', pins['comparator'], f'{T}/comparator', 'tool-comparator'),
            ('clone', 'https://github.com/leanprover/lean4export.git', pins['lean4export'], f'{T}/comparator/.lake/packages/lean4export', 'tool-exporter'),
            *[step for name in ['lean4export-pr52-natlit-print', 'lean4export-natlit-parse'] for step in [
                ('tool-exporter-patch-check-' + name, ['git', '-C', f'{T}/comparator/.lake/packages/lean4export', 'apply', '--check', str(ROOT / f'patches/{name}.patch')], None, {}),
                ('tool-exporter-patch-' + name, ['git', '-C', f'{T}/comparator/.lake/packages/lean4export', 'apply', str(ROOT / f'patches/{name}.patch')], None, {})]],
            # verifier#384: the hash-consing patch, after the natlit patches (a copy of the source before it is the reference).
            ('tool-exporter-identity-patch-check-lean4export-expr-hashcons', ['git', '-C', f'{T}/comparator/.lake/packages/lean4export', 'apply', '--check', str(ROOT / 'patches/lean4export-expr-hashcons.patch')], None, {}),
            ('tool-exporter-identity-patch-lean4export-expr-hashcons', ['git', '-C', f'{T}/comparator/.lake/packages/lean4export', 'apply', str(ROOT / 'patches/lean4export-expr-hashcons.patch')], None, {}),
            # Task be5e47b3: the nanoda thread patch on Comparator. Its own key: the segmented-check self-test stays off.
            ('tool-comparator-nanoda-patch-check-comparator-nanoda-threads', ['git', '-C', f'{T}/comparator', 'apply', '--check', str(ROOT / 'patches/comparator-nanoda-threads.patch')], None, {}),
            ('tool-comparator-nanoda-patch-comparator-nanoda-threads', ['git', '-C', f'{T}/comparator', 'apply', str(ROOT / 'patches/comparator-nanoda-threads.patch')], None, {}),
            # Task 49290141: the replay-marker flush, after the nanoda patch, under the same key (Lead wide GO, 2026-12-16).
            ('tool-comparator-nanoda-patch-check-comparator-flush-replay-marker', ['git', '-C', f'{T}/comparator', 'apply', '--check', str(ROOT / 'patches/comparator-flush-replay-marker.patch')], None, {}),
            ('tool-comparator-nanoda-patch-comparator-flush-replay-marker', ['git', '-C', f'{T}/comparator', 'apply', str(ROOT / 'patches/comparator-flush-replay-marker.patch')], None, {}),
            # Task 0319641f: no second Lean replay in the nanoda unit, last, under the same key.
            ('tool-comparator-nanoda-patch-check-comparator-no-second-replay', ['git', '-C', f'{T}/comparator', 'apply', '--check', str(ROOT / 'patches/comparator-no-second-replay.patch')], None, {}),
            ('tool-comparator-nanoda-patch-comparator-no-second-replay', ['git', '-C', f'{T}/comparator', 'apply', str(ROOT / 'patches/comparator-no-second-replay.patch')], None, {}),
            ('build-comparator', [f'{L}/lake', 'build', 'lean4export', 'comparator'], f'{T}/comparator', built),
            ('build-nattest', [f'{L}/lake', 'build', 'nattest'], f'{T}/nattest', built),
            ('nattest', [f'{T}/nattest/.lake/build/bin/nattest'], f'{T}/nattest', built),
            ('build-exporter-reference', [f'{L}/lake', 'build', 'lean4export'], f'{T}/lean4export-reference', built),
            ('build-identity-fixture', [f'{L}/lake', 'build', 'IdentityFixture'], f'{T}/identity-fixture', built),
            ('clone', 'https://github.com/ammkrn/nanoda_lib.git', pins['nanoda'], f'{T}/nanoda', 'tool-nanoda'),
            ('build-nanoda', ['cargo', 'build', '--release', '--locked', '-j', '2'], f'{T}/nanoda', built),
            ('clone', 'https://github.com/Zouuup/landrun.git', pins['landrun'], f'{T}/landrun', 'tool-landrun'),
            ('build-landrun', ['go', 'build', '-o', f'{T}/landrun/landrun', 'cmd/landrun/main.go'], f'{T}/landrun', built),
            *[('clone', p['url'], p['rev'], f"{W}/cache/.lake/packages/{p['name']}", 'dependency-' + p['name']) for p in manifest],
            ('mathlib-cache', [f'{L}/lake', 'exe', 'cache', 'get'], f'{W}/cache', dict(built, MATHLIB_CACHE_DIR=f'{W}/mathlib-downloads')),
            ('cache-hash-metadata', [f'{L}/lean', '--run', str(ROOT / 'scripts/CacheHashes.lean'), f'{W}/control/cache-hash-inputs.txt'], str(ROOT), dict(built, MATHLIB_CACHE_DIR=f'{W}/mathlib-downloads')),
            ('build-lake-adapter', ['cc', '-O2', '-Wall', '-Wextra', '-DREAL_LAKE=' + json.dumps(f'{L}/lake'), '-DCONTROL=' + json.dumps(f'{W}/control'),
                                    '-DSOLUTION_MODULE="Submission"', str(ROOT / 'scripts/lake-shim.c'), '-o', f'{W}/control/bin/lake'], None, {}),
            ('trusted-lake-config', self.sandbox(config_write=True) + [f'{L}/lake', 'env', 'lean', '--version'], None, {}),
        ]
        self.assertEqual(steps, expected)
        self.assertEqual(exports, [f'exporter-identity-{case}-{kind}' for case in ['init', 'init-mdata', 'fixture']
                                   for kind in ['reference', 'patched']])
        self.assertEqual((self.work / 'cache/lakefile.toml').read_text(), v.lakefile([], 'profiles/lake-manifest.json'))
        self.assertTrue((self.work / 'control/inside.py').is_file())
        data = v.receipt()
        self.assertEqual((data['status'], data['tool_pins']), ('tools_ready', pins))
        self.assertNotIn('setup_skipped', data)
        self.assertEqual(sorted(json.loads((self.art / 'tool-sha256.json').read_text())), ['comparator', 'landrun', 'lean', 'lean4export', 'nanoda'])


class IdentityPatchSetupTests(Base):
    """verifier#384 (Lead GO 2026-12-18): profiles/anthropic-tools.json adds the hash-consing lean4export patch under
    lean4export_identity_patches. Setup copies the exporter source before it (the reference), applies it last, and after
    NatTest compares both exporters on all of Init (with and without --export-mdata) and on the generated fixture."""

    def setUp(self):
        super().setUp()
        profile = json.loads((ROOT / 'profiles/direct.json').read_text())['3sum']
        v.write_json(self.work / 'control/request.json', {'request': {'lean_toolchain': 'leanprover/lean4:v4.33.1'},
                                                          'profile': profile, 'names': ['Race.bound']})
        self.pins = json.loads((ROOT / 'profiles/anthropic-tools.json').read_text())
        self.lean = self.work / 'tools/elan/toolchains/leanprover--lean4---v4.33.1/bin'
        self.lean.mkdir(parents=True); (self.lean / 'lean').write_text('')

    def run_setup(self, digests):
        steps, exports = [], []

        def command(args, label, cwd=None, env=None):
            steps.append((label, [str(x) for x in args], str(cwd) if cwd else None))
            if label.startswith('tool-exporter-') and '-patch-' in label and '-check-' not in label:
                with (Path(args[2]) / 'Export.lean').open('a') as f: f.write(' +' + label)

        def clone(url, sha, dest, label, sparse_paths=None):
            dest.mkdir(parents=True); (dest / 'Export.lean').write_text(label); steps.append(('clone', label))

        def export_digest(lean, exporter, args, cwd, env, label):
            exports.append((label, str(exporter), list(args), str(cwd)))
            return digests(label)

        patched = {ROOT / x['file']: x['sha256'] for x in self.pins['lean4export_patches'] + self.pins['lean4export_identity_patches']
                   + self.pins.get('comparator_nanoda_patches', [])}
        with patch.object(v, 'command', side_effect=command), patch.object(v, 'clone', side_effect=clone), \
             patch.object(v, 'require_runner_image'), patch.object(v, 'require_bwrap_profile'), \
             patch.object(v, 'export_digest', side_effect=export_digest), \
             patch.object(v, 'digest', side_effect=lambda p: self.pins['elan_tar_sha256'] if p.name == 'elan.tar.gz' else patched.get(p, 'h')):
            v.setup()
        return steps, exports

    def test_the_reference_is_copied_before_the_identity_patch_and_compared_after_nattest(self):
        steps, exports = self.run_setup(lambda label: {'sha256': 'a' * 64, 'bytes': 7})
        T, L = str(self.work / 'tools'), str(self.lean)
        E, R = f'{T}/comparator/.lake/packages/lean4export', f'{T}/lean4export-reference'
        labels = [s[0] for s in steps]
        end = labels.index('build-identity-fixture') + 1
        hc = str(ROOT / 'patches/lean4export-expr-hashcons.patch')
        order = ['tool-exporter-patch-check-lean4export-pr52-natlit-print', 'tool-exporter-patch-lean4export-pr52-natlit-print',
                 'tool-exporter-patch-check-lean4export-natlit-parse', 'tool-exporter-patch-lean4export-natlit-parse',
                 'tool-exporter-identity-patch-check-lean4export-expr-hashcons', 'tool-exporter-identity-patch-lean4export-expr-hashcons',
                 # Task bf4c5245: anthropic-tools.json patches its Comparator 3927ad3 (nanoda threads, stack, no second replay).
                 'tool-comparator-nanoda-patch-check-comparator-3927ad3-nanoda', 'tool-comparator-nanoda-patch-comparator-3927ad3-nanoda',
                 'build-comparator', 'build-nattest', 'nattest', 'build-exporter-reference', 'build-identity-fixture']
        self.assertEqual(labels[labels.index(order[0]):end], order)
        byname = {s[0]: s for s in steps}
        self.assertEqual(byname['tool-exporter-identity-patch-lean4export-expr-hashcons'][1:], (['git', '-C', E, 'apply', hc], None))
        self.assertEqual(byname['build-exporter-reference'][1:], ([f'{L}/lake', 'build', 'lean4export'], R))
        self.assertEqual(byname['build-identity-fixture'][1:], ([f'{L}/lake', 'build', 'IdentityFixture'], f'{T}/identity-fixture'))
        # The reference is the source after the natlit patches and before the identity patch.
        natlit = 'tool-exporter +tool-exporter-patch-lean4export-pr52-natlit-print +tool-exporter-patch-lean4export-natlit-parse'
        self.assertEqual((Path(R) / 'Export.lean').read_text(), natlit)
        self.assertEqual((Path(E) / 'Export.lean').read_text(), natlit + ' +tool-exporter-identity-patch-lean4export-expr-hashcons')
        self.assertFalse((Path(R) / '.lake').exists())
        for folder in [f'{T}/comparator', E, R, f'{T}/identity-fixture']:
            self.assertEqual((Path(folder) / 'lean-toolchain').read_text(), 'leanprover/lean4:v4.33.1\n', folder)
        names = [f'lit{i}' for i in range(v.IDENTITY_LITERALS)] + [f'twin{k}{i}' for i in range(v.IDENTITY_TWINS) for k in 'ABT']
        ref, new = f'{R}/.lake/build/bin/lean4export', f'{E}/.lake/build/bin/lean4export'
        self.assertEqual(exports, [
            ('exporter-identity-init-reference', ref, ['Init'], f'{T}/comparator'),
            ('exporter-identity-init-patched', new, ['Init'], f'{T}/comparator'),
            ('exporter-identity-init-mdata-reference', ref, ['--export-mdata', 'Init'], f'{T}/comparator'),
            ('exporter-identity-init-mdata-patched', new, ['--export-mdata', 'Init'], f'{T}/comparator'),
            ('exporter-identity-fixture-reference', ref, ['IdentityFixture', '--', *names], f'{T}/identity-fixture'),
            ('exporter-identity-fixture-patched', new, ['IdentityFixture', '--', *names], f'{T}/identity-fixture')])
        self.assertEqual(sorted(json.loads((self.art / 'exporter-identity.json').read_text())), ['fixture', 'init', 'init-mdata'])
        self.assertEqual(v.receipt()['status'], 'tools_ready')

    def test_a_second_comparator_is_built_on_its_own_release_and_runs_the_self_test(self):
        self.second_comparator('Lean (version 4.33.1, x86_64-unknown-linux-gnu, commit 0, Release)\n')

    def test_setup_stops_when_the_release_of_the_second_comparator_reports_another_version(self):
        for version in ['Lean (version 4.33.0-rc2, x86_64-unknown-linux-gnu, commit 0, Release)\n',
                        'Lean (version 4.33.10, x86_64-unknown-linux-gnu, commit 0, Release)\n', '']:
            with self.subTest(version), self.assertRaisesRegex(ValueError, 'the release of the check tools is not leanprover/lean4:v4.33.1'):
                self.second_comparator(version)
            self.assertFalse((self.work / 'tools/comparator-check').exists())
            shutil.rmtree(self.work / 'tools/elan', ignore_errors=True); shutil.rmtree(self.work / 'tools', ignore_errors=True)

    def second_comparator(self, version):
        # profiles/tools-chain-v4.33.0-rc2.json: the board's release makes the export, and the Comparator of check_toolchain
        # (the reviewed chain tools file of that release) checks it, in setup's self-test as in the segments.
        rc2, new = 'leanprover/lean4:v4.33.0-rc2', 'leanprover/lean4:v4.33.1'
        self.pins = json.loads((ROOT / v.CHAIN_TOOLS[rc2]).read_text())
        other = json.loads((ROOT / v.CHAIN_TOOLS[new]).read_text())
        profile = json.loads((ROOT / 'profiles/direct.json').read_text())['critical-line-zeros']
        v.write_json(self.work / 'control/request.json', {'request': {'lean_toolchain': rc2}, 'names': ['Race.bound'],
                                                          'profile': {**profile, 'tools_file': v.CHAIN_TOOLS[rc2]}})
        lean = self.work / 'tools/elan/toolchains/leanprover--lean4---v4.33.0-rc2/bin'
        lean.mkdir(parents=True); (lean / 'lean').write_text('')
        known = {ROOT / x['file']: x['sha256'] for key in ['lean4export_patches', 'lean4export_identity_patches', 'comparator_patches']
                 for x in self.pins[key]}
        clones, tests, builds = [], [], []
        def command(args, label, cwd=None, env=None):
            if label == 'check-lean-version':
                self.assertEqual([str(x) for x in args], [f'{self.lean}/lean', '--version'])
                (self.art / f'{label}.log').write_text(version)
            if label.startswith('build-c') or 'install' in label:
                builds.append((label, [str(x) for x in args], str(cwd) if cwd else None, env['PATH'].split(':')[0]))
        def clone(url, sha, dest, label, sparse_paths=None):
            dest.mkdir(parents=True); clones.append((label, sha, str(dest)))
        with patch.object(v, 'command', side_effect=command), patch.object(v, 'clone', side_effect=clone), \
             patch.object(v, 'require_runner_image'), patch.object(v, 'require_bwrap_profile'), \
             patch.object(v, 'export_digest', return_value={'sha256': 'a' * 64, 'bytes': 7}), patch.object(v, 'exporter_self_test'), \
             patch.object(v, 'segment_self_test', side_effect=lambda tools, lean, env, checker: tests.append((str(lean), checker))), \
             patch.object(v, 'digest', side_effect=lambda p: self.pins['elan_tar_sha256'] if p.name == 'elan.tar.gz' else known.get(p, 'h')):
            v.setup()
        T, N = str(self.work / 'tools'), str(self.lean)
        self.assertEqual([c for c in clones if 'comparator' in c[2]],
                         [('tool-comparator', self.pins['comparator'], f'{T}/comparator'),
                          ('tool-exporter', self.pins['lean4export'], f'{T}/comparator/.lake/packages/lean4export'),
                          ('tool-checker', other['comparator'], f'{T}/comparator-check'),
                          ('tool-checker-exporter', other['lean4export'], f'{T}/comparator-check/.lake/packages/lean4export')])
        self.assertEqual([b[:2] for b in builds if b[0].endswith('lean-install')],
                         [(label, [f'{T}/elan/bin/elan', 'toolchain', 'install', x]) for label, x in [('lean-install', rc2), ('check-lean-install', new)]])
        self.assertEqual(builds[-2:], [('build-comparator', [f'{lean}/lake', 'build', 'lean4export', 'comparator'], f'{T}/comparator', str(lean)),
                                       ('build-checker', [f'{N}/lake', 'build', 'comparator'], f'{T}/comparator-check', N)])
        for folder, release in [('comparator', rc2), ('comparator-check', new), ('comparator-check/.lake/packages/lean4export', new)]:
            self.assertEqual((Path(T) / folder / 'lean-toolchain').read_text(), release + '\n')
        self.assertEqual(tests, [(str(lean), 'comparator-check')])
        self.assertIn('checker', json.loads((self.art / 'tool-sha256.json').read_text()))

    def test_the_fixture_literals_share_their_lean_hash_and_differ(self):
        folder = self.work / 'fixture'; folder.mkdir()
        names = v.identity_fixture(folder, 'leanprover/lean4:v4.33.1')
        lines = (folder / 'IdentityFixture.lean').read_text().splitlines()
        values = [int(line.split(':= ')[1]) for line in lines if line.startswith('def lit')]
        self.assertEqual(len(values), v.IDENTITY_LITERALS)
        self.assertEqual(len(set(values)), len(values))
        self.assertTrue(all(x % 2 ** 64 == 0 and x > 2 ** 64 for x in values))  # Lean's Nat hash is the low 64 bits
        self.assertEqual(len(names), len(set(names)))
        self.assertEqual(names[:2], ['lit0', 'lit1'])
        self.assertIn('def twinB0 : Nat -> Nat -> Nat := fun x y => x + y * lit0', lines)

    def test_a_different_export_stops_setup(self):
        digests = lambda label: {'sha256': ('b' if label == 'exporter-identity-init-mdata-patched' else 'a') * 64, 'bytes': 7}
        with self.assertRaisesRegex(ValueError, 'the init-mdata export differs'):
            self.run_setup(digests)
        self.assertEqual(sorted(json.loads((self.art / 'exporter-identity.json').read_text())), ['init', 'init-mdata'])
        self.assertNotEqual(v.receipt().get('status'), 'tools_ready')


class BuildPinTests(Base):
    def test_split_build_runs_one_unit_with_the_same_caps(self):
        launched, runs, labels = [], [], []

        def popen(args, stdout=None, stderr=None, **kwargs):
            launched.append(args); stdout.write('build output\n'); stdout.flush()
            return Mock(poll=Mock(return_value=0), wait=Mock(return_value=1))

        def run(args, **kwargs):
            runs.append(args)
            return Mock(stdout='exit-code\n', returncode=0)

        with patch.object(v.subprocess, 'Popen', side_effect=popen), patch.object(v.subprocess, 'run', side_effect=run), \
             patch.object(v, 'command', side_effect=lambda args, label, *a, **k: labels.append(label)), \
             patch.object(v.time, 'time', return_value=1000.0), patch.object(v.shutil, 'disk_usage', return_value=Mock(free=100 * 1024**3)):
            v.build()  # A failed Lake build is not fatal.
        W = str(self.work)
        self.assertEqual(labels, ['sandbox-preflight'])
        # No swap; the deadline leaves 15 minutes to pack and upload.
        self.assertEqual(launched, [['sudo', 'systemd-run', '--wait', '--pipe', '--unit=bos-verifier-build',
                                     '--uid=' + str(os.getuid()), '--gid=' + str(os.getgid()),
                                     '--property=RestrictAddressFamilies=~AF_UNIX', '--property=Nice=10',
                                     '--property=CPUQuota=400%', '--property=MemoryMax=14G', '--property=MemorySwapMax=0',
                                     '--property=RuntimeMaxSec=19200', '--property=TasksMax=4096',
                                     *self.sandbox(), '/usr/bin/python3', f'{W}/control/inside.py', W, 'build', '4']])
        # Only an oom-kill starts a second attempt.
        self.assertEqual(runs, [['sudo', 'systemctl', 'show', 'bos-verifier-build', '--property=Result', '--value']])
        record = v.receipt()['build']
        attempt = {'exit_code': 1, 'systemd_result': 'exit-code', 'wall_seconds': record['wall_seconds'],
                   'sampled_peak_cgroup_bytes': 0, 'memory_limit_bytes': 14 * 1024**3, 'sampled_peak_swap_bytes': 0,
                   'swap_limit_bytes': 0, 'sampled_peak_tasks': 0, 'tasks_limit': 4096, 'guard_stop': None}
        self.assertEqual(record, {**attempt, 'log': 'build.log', 'attempts': [{'lake_jobs': 4, **attempt}]})
        self.assertEqual((self.art / 'build.log').read_text(), 'build output\n')

    def run_build(self, results, clock=None, guard=None):
        """v.build() with one systemd result per attempt; returns the launches and the other systemctl calls."""
        launched, runs, results = [], [], list(results)

        def popen(args, stdout=None, stderr=None, **kwargs):
            launched.append(args); stdout.write(f'attempt {len(launched)}\n'); stdout.flush()
            return Mock(poll=Mock(side_effect=[None, 0]), wait=Mock(return_value=1))

        def run(args, **kwargs):
            runs.append(args)
            return Mock(stdout=results.pop(0) + '\n' if args[2] == 'show' else '', returncode=0)

        free = guard or (lambda: 100 * 1024**3)
        with patch.object(v.subprocess, 'Popen', side_effect=popen), patch.object(v.subprocess, 'run', side_effect=run), \
             patch.object(v, 'command'), patch.object(v.time, 'sleep'), \
             patch.object(v.time, 'time', side_effect=lambda: clock(launched) if clock else 1000.0), \
             patch.object(v.shutil, 'disk_usage', side_effect=lambda path: Mock(free=free())):
            v.build()
        return launched, runs

    def test_an_oom_kill_continues_the_build_with_fewer_lake_workers(self):
        W = str(self.work)
        launched, runs = self.run_build(['oom-kill', 'oom-kill', 'success'])
        self.assertEqual([a[a.index('--unit=bos-verifier-build') + 1:][-1] for a in launched], ['4', '3', '2'])
        self.assertTrue(all(a[:3] == ['sudo', 'systemd-run', '--wait'] and '--property=MemoryMax=14G' in a and
                            a[-5:-1] == ['/usr/bin/python3', f'{W}/control/inside.py', W, 'build'] for a in launched))
        show = ['sudo', 'systemctl', 'show', 'bos-verifier-build', '--property=Result', '--value']
        reset = ['sudo', 'systemctl', 'reset-failed', 'bos-verifier-build']
        self.assertEqual(runs, [show, reset, show, reset, show])
        self.assertEqual((self.art / 'build.log').read_text(),
                         'attempt 1\nVERIFIER build: oom-kill, the build continues with 3 Lake workers\n'
                         'attempt 2\nVERIFIER build: oom-kill, the build continues with 2 Lake workers\nattempt 3\n')
        record = v.receipt()['build']
        self.assertEqual([(a['lake_jobs'], a['systemd_result']) for a in record['attempts']], [(4, 'oom-kill'), (3, 'oom-kill'), (2, 'success')])
        self.assertEqual((record['systemd_result'], record['log']), ('success', 'build.log'))
        self.assertEqual(record['wall_seconds'], round(sum(a['wall_seconds'] for a in record['attempts']), 3))
        self.assertNotIn('lake_jobs', record)

    def test_3sum_starts_its_build_at_3_lake_workers(self):
        # Task 16c74d17 (Lead, P1, 2026-12-20): the 3SUM build at 4 Lake workers was oom-killed on #408, #420 and #421,
        # about 19 min lost each time before 3 workers continued. Only the start changes; the 3, 2, 1 retry stays.
        profiles = json.loads((ROOT / 'profiles/direct.json').read_text())
        self.assertEqual(profiles['3sum']['lake_workers_start'], 3)
        self.assertEqual(v.first_lake_workers({'profile': profiles['3sum']}), 3)
        starts = {k: p['lake_workers_start'] for k, p in profiles.items() if isinstance(p, dict) and 'lake_workers_start' in p}
        # metric-tsp: both timed runs of 2027-01-01 used 3 workers (at most 5.4 GiB).
        self.assertEqual(starts, {'3sum': 3, 'catalan': 1, '3sat': 2, 'metric-tsp': 3})
        data = v.receipt(); data['profile'] = profiles['3sum']; v.save(data)
        launched, _ = self.run_build(['oom-kill', 'success'])
        self.assertEqual([a[-1] for a in launched], ['3', '2'])

    def test_the_build_starts_at_the_profile_count_or_the_last_count_of_the_job_before(self):
        data = v.receipt(); data['profile'] = {'lake_workers_start': 2}; v.save(data)
        launched, _ = self.run_build(['oom-kill', 'success'])
        self.assertEqual([a[-1] for a in launched], ['2', '1'])
        # A later build job of a chain: unpack restored the record of the job before (its last count was 1).
        data = v.receipt(); data['build'] = {'attempts': [{'lake_jobs': 3}, {'lake_jobs': 1}]}; v.save(data)
        launched, _ = self.run_build(['timeout'])
        self.assertEqual([a[-1] for a in launched], ['1'])

    def test_a_build_that_continues_an_earlier_job_keeps_its_record(self):
        # Task 3a0d2fb4: build2 restored the record of build (unpack), which itself continued nothing; build3 restores
        # build2's. Each new record lists the earlier jobs' records in order, so the final receipt shows the whole build.
        first = {'exit_code': 1, 'systemd_result': 'timeout', 'attempts': [{'lake_jobs': 4}]}
        data = v.receipt(); data.update(build=first, unpack={'sha256': 'a' * 64}); v.save(data)
        self.run_build(['timeout'])
        second = v.receipt()['build']
        self.assertEqual(second['previous_jobs'], [first])
        data = v.receipt(); data['build'] = second; v.save(data)
        self.run_build(['success'])
        third = v.receipt()['build']
        self.assertEqual(third['previous_jobs'], [first, {k: x for k, x in second.items() if k != 'previous_jobs'}])
        self.assertEqual(third['systemd_result'], 'success')
        # Without unpack (the first build job), a record already in the receipt is not an earlier job.
        data = v.receipt(); data.pop('unpack'); v.save(data)
        self.run_build(['success'])
        self.assertNotIn('previous_jobs', v.receipt()['build'])

    def test_a_smoke_build_deadline_cuts_the_build_only_on_a_test_only_run(self):
        # Task 3a0d2fb4: a maintainer smoke (smoke_build_seconds, test_only) stops the build early so build2 runs.
        data = v.receipt(); data.update(test_only=True, smoke_build_seconds=4500); v.save(data)
        launched, _ = self.run_build(['timeout'])
        self.assertIn('--property=RuntimeMaxSec=4500', launched[0])
        data = v.receipt(); data['test_only'] = False; v.save(data)
        launched, _ = self.run_build(['timeout'])
        self.assertIn('--property=RuntimeMaxSec=19200', launched[0])

    def test_prepare_takes_a_smoke_build_deadline_only_on_a_test_only_request(self):
        for flags in [{'test_only': False, 'smoke_build_seconds': 4500}, {'smoke_build_seconds': 4500},
                      {'test_only': True, 'smoke_build_seconds': 1799}, {'test_only': True, 'smoke_build_seconds': 18001},
                      {'test_only': True, 'smoke_build_seconds': '4500'}]:
            request = self.work.parent / 'flags.json'; request.write_text(json.dumps(flags))
            with self.subTest(flags=flags), patch.dict(os.environ, BOS_REQUEST_PATH=str(request)), \
                    self.assertRaisesRegex(ValueError, 'smoke_build_seconds'):
                v.prepare()

    def test_the_retries_stop_at_one_worker(self):
        launched, runs = self.run_build(['oom-kill'] * 4)
        self.assertEqual([a[-1] for a in launched], ['4', '3', '2', '1'])
        self.assertEqual(v.receipt()['build']['systemd_result'], 'oom-kill')

    def chain_receipt(self, **extra):
        data = v.receipt()
        data['profile'] = {'runner': 'github-chain', 'lake_workers_start': 1, 'chain': {'max_build_jobs': 4}}
        data.update(extra); v.save(data)

    def test_a_chain_build_continues_once_with_swap_after_an_oom_kill_at_one_worker(self):
        # Task 21644015 (Lead, 2026-12-26): verifier#322's chain build was oom-killed at one Lake worker after 35 min.
        W = str(self.work)
        weights = ['--property=CPUWeight=20', '--property=IOWeight=10', '--property=OOMScoreAdjust=500']
        self.chain_receipt()
        module = self.work / 'stage/.lake/build/lib/lean/Submission/A.olean'
        module.parent.mkdir(parents=True); module.write_text('a finished module')
        launched, runs = self.run_build(['oom-kill', 'success'], clock=lambda launched: 1000.0 + 2100 * len(launched))
        # The same unit, build folder and worker count: Lake continues. The deadline does not move (320 min from the start).
        self.assertEqual([a[-5:] for a in launched], [['/usr/bin/python3', f'{W}/control/inside.py', W, 'build', '1']] * 2)
        self.assertEqual([[p.split('=')[2] for p in a if p.startswith(f'--property={key}=')] for a in launched
                          for key in ['MemoryMax', 'MemorySwapMax', 'RuntimeMaxSec']],
                         [['14G'], ['0'], ['19200'], ['14G'], [str(16 * 1024**3)], ['17100']])
        self.assertEqual([[p for p in a if p in weights] for a in launched], [[], weights])
        self.assertEqual(module.read_text(), 'a finished module')
        self.assertEqual([a[2] for a in runs if a[0] == 'sudo'], ['show', 'reset-failed', 'show'])
        self.assertEqual((self.art / 'build.log').read_text(),
                         'attempt 1\nVERIFIER build: oom-kill, the build continues with 1 Lake workers and 16 GiB of swap\nattempt 2\n')
        # The receipt says that swap was used, on the attempt and on the build.
        record = v.receipt()['build']
        self.assertEqual([(a['lake_jobs'], a.get('swap_retry'), a['swap_limit_bytes'], a['systemd_result']) for a in record['attempts']],
                         [(1, None, 0, 'oom-kill'), (1, True, 16 * 1024**3, 'success')])
        self.assertEqual((record['swap_retry'], record['swap_limit_bytes'], record['systemd_result']), (True, 16 * 1024**3, 'success'))
        self.assertIn('build attempt 2 (1 Lake workers) (swap)', [name for name, _ in v.resource_units(v.receipt())])

    def test_the_swap_build_runs_one_time(self):
        self.chain_receipt()
        for result in ['oom-kill', 'timeout', 'exit-code']:
            with self.subTest(result=result):
                launched, _ = self.run_build(['oom-kill', result])
                self.assertEqual(len(launched), 2)
                self.assertEqual(v.receipt()['build']['systemd_result'], result)
        # A later build job of the chain that is oom-killed at one worker gets it too; its back-off comes first.
        self.chain_receipt(unpack={'sha256': 'a' * 64}, build={'systemd_result': 'timeout', 'attempts': [{'lake_jobs': 2, 'systemd_result': 'timeout'}]})
        launched, _ = self.run_build(['oom-kill'] * 3)
        self.assertEqual([a[-1] for a in launched], ['2', '1', '1'])
        self.assertEqual([a.get('swap_retry') for a in v.receipt()['build']['attempts']], [None, None, True])

    def test_only_a_chain_build_gets_swap(self):
        for profile in [None, {'runner': 'github-split', 'lake_workers_start': 1}, {'runner': 'github', 'lake_workers_start': 1}]:
            with self.subTest(profile=profile):
                data = v.receipt(); data['profile'] = profile; data.pop('build', None); v.save(data)
                launched, _ = self.run_build(['oom-kill'] * 4)
                self.assertEqual([a[-1] for a in launched], ['1'] if profile else ['4', '3', '2', '1'])
                self.assertTrue(all('--property=MemorySwapMax=0' in a for a in launched))
                self.assertNotIn('swap_retry', v.receipt()['build'])

    def test_no_swap_build_after_the_deadline_a_guard_stop_or_without_a_swap_file(self):
        self.chain_receipt()
        launched, _ = self.run_build(['oom-kill'], clock=lambda launched: 1000.0 + 320 * 60 if launched else 1000.0)
        self.assertEqual(len(launched), 1)
        launched, _ = self.run_build(['oom-kill'], guard=lambda: 512 * 1024**2)
        self.assertEqual(len(launched), 1)
        # 10 GiB free: no room for the swap file. A swap command that fails: the same. The attempt so far stays in the receipt.
        failures = [('disk', {'guard': lambda: 10 * 1024**3}, None), ('command', {}, RuntimeError('kernel-swap-enable failed with exit 1'))]
        for name, options, error in failures:
            with self.subTest(name=name):
                real = v.prepare_kernel_swap
                with patch.object(v, 'prepare_kernel_swap', side_effect=error or real):
                    launched, _ = self.run_build(['oom-kill'], **options)
                self.assertEqual(len(launched), 1)
                record = v.receipt()['build']
                self.assertEqual((record['systemd_result'], len(record['attempts'])), ('oom-kill', 1))

    def test_no_retry_after_another_failure_a_guard_stop_or_the_deadline(self):
        for result in ['exit-code', 'timeout']:
            launched, _ = self.run_build([result])
            self.assertEqual(len(launched), 1)
        # Disk space below 1 GiB stops the unit; that is not a memory problem.
        launched, _ = self.run_build(['oom-kill'], guard=lambda: 512 * 1024**2)
        self.assertEqual(len(launched), 1)
        self.assertEqual(v.receipt()['build']['guard_stop'], 'disk space below 1 GiB')
        # started_unix is 1000 in Base; the build deadline is 335 - 15 minutes later.
        launched, runs = self.run_build(['oom-kill'], clock=lambda launched: 1000.0 + 320 * 60 if launched else 1000.0)
        self.assertEqual(len(launched), 1)
        self.assertNotIn('reset-failed', [a[2] for a in runs])



@unittest.skipIf(shutil.which('cc') is None, 'no C compiler')
class LakeShimTests(unittest.TestCase):
    def test_the_shim_gives_lake_the_worker_count_of_the_verifier(self):
        tmp = tempfile.TemporaryDirectory(); self.addCleanup(tmp.cleanup)
        control, shim = Path(tmp.name), Path(tmp.name) / 'lake'
        subprocess.run(['cc', '-O2', '-Wall', '-Wextra', '-Werror', '-DREAL_LAKE="/usr/bin/env"', f'-DCONTROL="{control}"',
                        '-DSOLUTION_MODULE="Submission"', str(ROOT / 'scripts/lake-shim.c'), '-o', str(shim)], check=True)

        def threads():
            out = subprocess.run([str(shim)], capture_output=True, text=True, env={})
            return out.returncode, [l for l in out.stdout.splitlines() if l.startswith('LEAN_NUM_THREADS=')]
        self.assertEqual(threads(), (0, ['LEAN_NUM_THREADS=4']))  # No file: 4, as before.
        for value, expected in [('1\n', 1), ('2', 2), ('3\n', 3), ('4\n', 4)]:
            (control / 'lake-workers.txt').write_text(value)
            self.assertEqual(threads(), (0, [f'LEAN_NUM_THREADS={expected}']))
        for value in ['', '0\n', '5\n', '2 \n', '12\n', '2\n\n', 'x']:
            (control / 'lake-workers.txt').write_text(value)
            self.assertEqual(threads(), (1, []))



class RunnerImageTests(unittest.TestCase):
    """Every job runs on the reviewed image ubuntu-24.04 (verifier #195, 2026-11-14: ubuntu-latest became 26.04, where
    the bwrap AppArmor profile is not at its 24.04 path). Setup refuses another image with a clear reason."""
    def test_every_job_pins_ubuntu_24_04(self):
        import re
        lines = [(p.name, line.strip()) for p in sorted((ROOT / '.github/workflows').glob('*.yml'))
                 for line in p.read_text().splitlines() if re.match(r'\s*runs-on:', line)]
        self.assertGreater(len(lines), 15)
        self.assertEqual({line for _, line in lines}, {'runs-on: ubuntu-24.04'})
        for p in (ROOT / '.github/workflows').glob('*.yml'):
            self.assertNotIn('ubuntu-latest', p.read_text(), p.name)

    def test_setup_refuses_another_image(self):
        with tempfile.TemporaryDirectory() as d:
            release = Path(d) / 'os-release'
            with patch.object(v, 'OS_RELEASE', release):
                release.write_text('NAME="Ubuntu"\nID=ubuntu\nVERSION_ID="24.04"\n')
                v.require_runner_image()
                for text in ['ID=ubuntu\nVERSION_ID="26.04"\n', 'ID=debian\nVERSION_ID="24.04"\n', 'ID=ubuntu\n', '']:
                    release.write_text(text)
                    with self.subTest(text=text), self.assertRaisesRegex(RuntimeError, '^unsupported runner image: .*Ubuntu 24.04 only'):
                        v.require_runner_image()
            profile = Path(d) / 'bwrap-userns-restrict'
            with patch.object(v, 'BWRAP_PROFILE', profile):
                with self.assertRaisesRegex(RuntimeError, '^unsupported runner image: .*bwrap-userns-restrict is missing'):
                    v.require_bwrap_profile()
                profile.write_text('profile bwrap {}\n')
                v.require_bwrap_profile()
        self.assertEqual(str(v.BWRAP_PROFILE), '/usr/share/apparmor/extra-profiles/bwrap-userns-restrict')


if __name__ == '__main__':
    unittest.main()

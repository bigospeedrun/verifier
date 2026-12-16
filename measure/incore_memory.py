"""Branch only (task 49290141, Lead GO 2026-12-16): the peak memory of the comparator built into Lean v4.35.0 on GRH, in
the from-export design (SECURITY ARGUMENT in the BOS notes: no submission code runs in the no-sandbox unit).

Runs in the check job after `verifier.py unpack` (GRH test_only request, build restored). Three units, each a launch_github
unit (systemd caps, swap rule) inside sandbox_args() (outer bwrap, offline), as the verifier's own phases:
  E1 'export' : `lake build VerifierChallenge` and our patched lean4export -> /tmp/challenge.export (scratch)
  E2 'export' : `lake build <solution_module>` (restored, no-op) and our lean4export -> /tmp/solution.export
  C  'lean'   : `lake comparator --challenge-from-export --solution-from-export --inadvisably-no-sandbox` (v4.35.0)
The export targets are Comparator e3dcf30's own list (builtinTargets ++ theorem_names ++ axioms ++ primitiveTargets ++
definition_names). This measurement makes E1 after the restore; the design makes the challenge export before it. For
each unit: exit code, systemd result, memory.peak (sampled), swap peak, process phases, and here also the peak RSS per
process name (1 s samples). Result: artifacts/incore-memory.json. It posts nothing and gives no verdict (test_only).
"""
import json, os, subprocess, sys, threading, time
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'scripts'))
import verifier as v  # noqa: E402

PRIMITIVE = ['Nat.add', 'Nat.sub', 'Nat.mul', 'Nat.pow', 'Nat.gcd', 'Nat.div', 'Nat.mod', 'Nat.beq', 'Nat.ble', 'Nat.land',
             'Nat.lor', 'Nat.xor', 'Nat.shiftLeft', 'Nat.shiftRight', 'String.ofList', 'Char.ofNat', 'List', 'eagerReduce',
             'Nat', 'String', 'String.mk', 'Char', 'optParam', 'autoParam', 'semiOutParam', 'outParam']

INSIDE = r'''#!/usr/bin/python3
"""Measurement entrypoint inside the outer offline sandbox (measure/incore_memory.py writes it into control/)."""
import json, os, subprocess, sys
from pathlib import Path
work, phase = Path(sys.argv[1]), sys.argv[2]
request = json.loads((work / 'control/request.json').read_text())
stage = work / 'stage'
lake = work / 'tools/elan/toolchains' / request['request']['lean_toolchain'].replace('/', '--').replace(':', '---') / 'bin/lake'
cfg = json.loads((work / 'control/lean.json').read_text())
names = json.loads((work / 'control/export-names.json').read_text())
env = dict(os.environ, LEAN_NUM_THREADS='4', LEAN_ABORT_ON_PANIC='1')
if phase == 'challenge':
    # As inside.py: never trust a challenge .olean that the submission's build could have written.
    for facet in ['lib/lean', 'ir']:
        parent = stage / '.lake/build' / facet
        if parent.exists():
            for path in parent.glob('VerifierChallenge.*'):
                if path.is_dir() and not path.is_symlink():
                    raise RuntimeError('unexpected challenge output directory')
                path.unlink()
    module = cfg['challenge_module']
elif phase == 'solution':
    module = cfg['solution_module']
else:
    raise ValueError('invalid phase')
subprocess.run([str(lake), 'build', module], check=True, env=env)
with open(f'/tmp/{phase}.export', 'wb') as out:
    subprocess.run([str(lake), 'env', os.environ['COMPARATOR_LEAN4EXPORT'], module, '--', *names], stdout=out, check=True, env=env)
print(f'{phase} export bytes', os.path.getsize(f'/tmp/{phase}.export'), flush=True)
'''


def rss_sampler(unit, stop, out):
    """Peak VmRSS per process name in the unit, every second."""
    procs = Path('/sys/fs/cgroup/system.slice') / (unit + '.service') / 'cgroup.procs'
    while not stop.is_set():
        try:
            for pid in procs.read_text().split():
                try:
                    name = Path(f'/proc/{pid}/comm').read_text().strip()[:16]
                    rss = next(int(l.split()[1]) for l in Path(f'/proc/{pid}/status').read_text().splitlines() if l.startswith('VmRSS:'))
                except (OSError, StopIteration, ValueError):
                    continue
                if not (name.isascii() and name.isprintable()):
                    name = '?'
                if rss * 1024 > out.get(name, 0) and (name in out or len(out) < 32):
                    out[name] = rss * 1024
        except OSError:
            pass
        stop.wait(1)


def unit(kernel, args, deadline, mode):
    stop, rss = threading.Event(), {}
    t = threading.Thread(target=rss_sampler, args=('bos-verifier-' + kernel, stop, rss), daemon=True); t.start()
    code, result, guard, start, usage = v.launch_github(kernel, args, deadline, mode)
    stop.set(); t.join()
    subprocess.run(['sudo', 'systemctl', 'reset-failed', 'bos-verifier-' + kernel], check=False,
                   stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
    return {'exit_code': code, 'systemd_result': result, 'guard_stop': guard, 'wall_seconds': round(time.monotonic() - start, 1),
            **usage, 'peak_rss_bytes_by_process': rss}


def main():
    v.sandbox_preflight()
    deadline = v.receipt()['started_unix'] + v.DEADLINE_SECONDS
    cfg = json.loads((v.WORK / 'control/lean.json').read_text())
    builtin = ['Quot', 'Quot.mk', 'Quot.lift', 'Quot.ind'] if 'Quot.sound' in cfg['permitted_axioms'] else []
    names = builtin + cfg['theorem_names'] + cfg['permitted_axioms'] + PRIMITIVE + cfg['definition_names']
    v.write_json(v.WORK / 'control/export-names.json', names)
    (v.WORK / 'control/measure_inside.py').write_text(INSIDE)
    v.write_json(v.WORK / 'control/incore.json', {k: cfg[k] for k in ['challenge_module', 'solution_module', 'theorem_names',
                                                                    'definition_names', 'permitted_axioms']})
    inside = ['/usr/bin/python3', str(v.WORK / 'control/measure_inside.py'), str(v.WORK)]
    results = {}
    for name, phase, mode in [('E1-challenge-export', 'challenge', 'w'), ('E2-solution-export', 'solution', 'a')]:
        results[name] = unit('export', v.sandbox_args() + inside + [phase], deadline, mode)
        print(name, json.dumps(results[name]), flush=True)
        if results[name]['exit_code'] != 0:
            break
    else:
        exports = {p: (v.WORK / 'scratch' / f'{p}.export').stat().st_size for p in ['challenge', 'solution']}
        results['export_bytes'] = exports
        lake = v.toolchain_dir() / 'bin/lake'
        results['C-from-export'] = unit('lean', v.sandbox_args() + [str(lake), 'comparator', '--config', str(v.WORK / 'control/incore.json'),
                                                                 '--challenge-from-export', '/tmp/challenge.export',
                                                                 '--solution-from-export', '/tmp/solution.export',
                                                                 '--inadvisably-no-sandbox'], deadline, 'w')
        print('C-from-export', json.dumps(results['C-from-export']), flush=True)
    v.ART.mkdir(exist_ok=True)
    (v.ART / 'incore-memory.json').write_text(json.dumps(results, indent=1))
    ok = all(r.get('exit_code') == 0 for k, r in results.items() if k != 'export_bytes')
    print('incore memory measurement:', 'all units exit 0' if ok else 'a unit did not exit 0', flush=True)
    sys.exit(0 if ok else 1)


if __name__ == '__main__':
    main()

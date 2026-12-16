"""Branch only (Lead GO 2026-12-16): is the 5.46 h lean4export of #384 (3sum, Tao He) the quadratic natVal print?

#384 (run 49746528802) timed out in its Lean unit: the solution export by lean4export 15f6055 WITHOUT our natlit patches
(profiles/anthropic-tools.json) ran 5 h 27 min on one CPU, peak 8.9 G, no swap. This measurement restores #384's own
build artifact (verifier-build-49746528802-1-384, checked against the pack sha256 of #384's receipt) and runs only
that export again, with the same lean4export pin AND our two natlit patches (this branch adds them to
profiles/anthropic-tools.json; setup then runs the NatTest self-test). One launch_github 'export' unit in
sandbox_args() (offline, systemd caps, swap rule), capped at 20 minutes (branch measure/natlit-384-stack: with gdb stack samples of lean4export). Every 5 minutes, and at the end, the host side
prints the export bytes, the natVal count and the longest natVal (decimal digits) so far, from the growing file.
Result: artifacts/natlit-384.json. It posts nothing and gives no verdict (test_only).

Reading: a fast end with a very long natVal -> the unpatched print was the cause. Still slow -> another cause.
"""
import collections, heapq, json, re, subprocess, sys, threading, time
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'scripts'))
import verifier as v  # noqa: E402

CAP_SECONDS = 20 * 60
# Stack sampling (branch measure/natlit-384-stack, Lead GO 2026-12-16): every STACK_EVERY seconds after the
# lean4export process appears, `sudo gdb -p <pid> -batch` prints the backtraces of all its threads (attach, print,
# detach). The host keeps the deepest thread and aggregates its frames: innermost function and inclusive counts, all samples and after 5 min.
STACK_EVERY = 40
STACK_DEPTH = 60
SAMPLE_SECONDS = 300
# Comparator 3927ad3 Main.lean primitiveTargets (nanoda off: builtinTargets is empty).
PRIMITIVE = ['Nat.add', 'Nat.sub', 'Nat.mul', 'Nat.pow', 'Nat.gcd', 'Nat.div', 'Nat.mod', 'Nat.beq', 'Nat.ble', 'Nat.land',
             'Nat.lor', 'Nat.xor', 'Nat.shiftLeft', 'Nat.shiftRight', 'String.ofList', 'Char.ofNat', 'List', 'eagerReduce']

INSIDE = r'''#!/usr/bin/python3
"""Measurement entrypoint inside the outer offline sandbox (measure/natlit_384.py writes it into control/)."""
import json, os, subprocess, sys
from pathlib import Path
work = Path(sys.argv[1])
request = json.loads((work / 'control/request.json').read_text())
lake = work / 'tools/elan/toolchains' / request['request']['lean_toolchain'].replace('/', '--').replace(':', '---') / 'bin/lake'
cfg = json.loads((work / 'control/lean.json').read_text())
names = json.loads((work / 'control/export-names.json').read_text())
env = dict(os.environ, LEAN_NUM_THREADS='4', LEAN_ABORT_ON_PANIC='1')
module = cfg['solution_module']
subprocess.run([str(lake), 'build', module], check=True, env=env)  # restored build: a replay, as Comparator does
print('solution export started', flush=True)
with open('/tmp/solution.export', 'wb') as out:
    subprocess.run([str(lake), 'env', os.environ['COMPARATOR_LEAN4EXPORT'], module, '--', *names], stdout=out, check=True, env=env)
print('solution export bytes', os.path.getsize('/tmp/solution.export'), flush=True)
'''

KEY = b'"natVal":"'


class NatScan:
    """Streams the export file from the last offset: natVal count, digit lengths, an unclosed natVal at the end."""

    def __init__(self, path):
        self.path, self.offset, self.carry = path, 0, b''
        self.inside, self.cur, self.count, self.top = False, 0, 0, []
        self.over = {'1e3': 0, '1e4': 0, '1e5': 0, '1e6': 0}

    def record(self, n):
        self.count += 1
        for k, limit in [('1e3', 10**3), ('1e4', 10**4), ('1e5', 10**5), ('1e6', 10**6)]:
            if n >= limit:
                self.over[k] += 1
        heapq.heappush(self.top, n)
        if len(self.top) > 10:
            heapq.heappop(self.top)

    def feed(self, buf):
        buf, pos = self.carry + buf, 0
        self.carry = b''
        while pos < len(buf):
            if self.inside:
                j = buf.find(b'"', pos)
                if j < 0:
                    self.cur += len(buf) - pos
                    return
                self.cur += j - pos
                self.record(self.cur)
                self.inside, pos = False, j + 1
            else:
                i = buf.find(KEY, pos)
                if i < 0:
                    self.carry = buf[max(pos, len(buf) - len(KEY) + 1):]
                    return
                self.inside, self.cur, pos = True, 0, i + len(KEY)

    def scan(self):
        try:
            with self.path.open('rb') as f:
                f.seek(self.offset)
                for block in iter(lambda: f.read(64 * 1024**2), b''):
                    self.offset += len(block)
                    self.feed(block)
        except FileNotFoundError:
            pass
        top = sorted(self.top, reverse=True)
        return {'bytes': self.offset, 'natval_count': self.count, 'longest_natval_digits': top[0] if top else 0,
                'top10_natval_digits': top, 'natval_digits_at_least': dict(self.over),
                'unclosed_natval_digits': self.cur if self.inside else None}


def sampler(scan, unit, stop, samples, start):
    cgroup = Path('/sys/fs/cgroup/system.slice') / (unit + '.service')
    while not stop.wait(SAMPLE_SECONDS):
        try:
            row = {'seconds': round(time.monotonic() - start), **scan.scan()}
            try:
                row['memory_current_bytes'] = int((cgroup / 'memory.current').read_text())
            except (OSError, ValueError):
                pass
            samples.append(row)
            print('natlit sample', json.dumps(row), flush=True)
        except Exception as e:  # a measurement only: never stop the unit
            print('natlit sample failed:', type(e).__name__, flush=True)


def frames(text):
    """Function names of one gdb backtrace, innermost first (lines '#N  0x... in NAME (...' or '#N  NAME (...')."""
    out = []
    for line in text.splitlines():
        m = re.match(r'#\d+\s+(?:0x[0-9a-f]+ in )?([^\s(]+)', line)
        if m:
            out.append(m.group(1)[:120])
    return out


def stack_sampler(unit, stop, stacks, start):
    """Backtraces of the running lean4export (host side, root; the unit's processes are in its cgroup)."""
    procs = Path('/sys/fs/cgroup/system.slice') / (unit + '.service') / 'cgroup.procs'
    pid, last = None, 0.0
    while not stop.wait(2):
        try:
            if pid is None or not Path(f'/proc/{pid}').exists():
                pid = None
                for p in procs.read_text().split():
                    try:
                        if Path(f'/proc/{p}/comm').read_text().strip() == 'lean4export':
                            pid = p
                    except OSError:
                        pass
                if pid is None:
                    continue
                last = time.monotonic() - STACK_EVERY + 20  # first sample 20 s after the export starts
            if time.monotonic() - last < STACK_EVERY:
                continue
            last = time.monotonic()
            run = subprocess.run(['sudo', 'timeout', '60', 'gdb', '-p', pid, '-batch', '-nx', '-ex', 'set pagination off',
                                  '-ex', f'thread apply all bt {STACK_DEPTH}'],
                                 capture_output=True, text=True, check=False)
            # Lean runs `main` on its own big-stack thread (lean::run_with_thread_stack); thread 1 only waits for it
            # (run 49904941002). Take the deepest thread's stack: the export work.
            threads = [frames(part) for part in re.split(r'\n(?=Thread \d+ )', run.stdout) if part.startswith('Thread ')]
            row = {'seconds': round(time.monotonic() - start), 'pid': pid, 'threads': len(threads),
                   'frames': max(threads, key=len) if threads else []}
            stacks.append(row)
            with (v.ART / 'gdb-stacks.txt').open('a') as f:
                f.write(f'=== t={row["seconds"]} s pid={pid} rc={run.returncode}\n{run.stdout[-60000:]}\n{run.stderr[-2000:]}\n')
            print('stack sample', row['seconds'], 's:', ' <- '.join(row['frames'][:6]), flush=True)
        except Exception as e:  # a measurement only: never stop the unit
            print('stack sample failed:', type(e).__name__, flush=True)


def summarize(stacks, after=0):
    rows = [r for r in stacks if r['seconds'] >= after and r['frames']]
    inner = collections.Counter(r['frames'][0] for r in rows)
    incl = collections.Counter(f for r in rows for f in set(r['frames']))
    return {'samples': len(rows), 'innermost_top': inner.most_common(15), 'inclusive_top': incl.most_common(30)}


def main():
    v.sandbox_preflight()
    cfg = json.loads((v.WORK / 'control/lean.json').read_text())
    names = cfg['theorem_names'] + cfg['permitted_axioms'] + PRIMITIVE + cfg['definition_names']
    v.write_json(v.WORK / 'control/export-names.json', names)
    (v.WORK / 'control/measure_inside.py').write_text(INSIDE)
    inside = ['/usr/bin/python3', str(v.WORK / 'control/measure_inside.py'), str(v.WORK)]
    scan = NatScan(v.WORK / 'scratch/solution.export')
    stop, samples, start = threading.Event(), [], time.monotonic()
    t = threading.Thread(target=sampler, args=(scan, 'bos-verifier-export', stop, samples, start), daemon=True)
    t.start()
    stacks = []
    v.ART.mkdir(exist_ok=True)
    ts = threading.Thread(target=stack_sampler, args=('bos-verifier-export', stop, stacks, start), daemon=True)
    ts.start()
    code, result, guard, unit_start, usage = v.launch_github('export', v.sandbox_args() + inside, time.time() + CAP_SECONDS, 'w')
    stop.set(); t.join(); ts.join()
    final = {'seconds': round(time.monotonic() - start), **scan.scan()}
    out = {'exit_code': code, 'systemd_result': result, 'guard_stop': guard, 'cap_seconds': CAP_SECONDS,
           'wall_seconds': round(time.monotonic() - unit_start, 1), **usage, 'export_names': names,
           'samples': samples, 'final': final,
           'stacks': {'all': summarize(stacks), 'after_5_min': summarize(stacks, 300), 'per_sample': stacks}}
    v.ART.mkdir(exist_ok=True)
    (v.ART / 'natlit-384.json').write_text(json.dumps(out, indent=1))
    print('natlit final', json.dumps(final), flush=True)
    print('natlit unit:', code, result, round(out['wall_seconds']), 's', flush=True)


if __name__ == '__main__':
    main()

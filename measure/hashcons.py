"""Branch only (Lead GO 2026-12-18, verifier#384): the hash-consing lean4export v3
(patches/lean4export-expr-hashcons-v3.patch, after the two natlit patches; the candidate we would pin) on two real proofs,
with the build artifacts of run 50385262225 (no new build). Not in any tool file: setup builds today's exporter (natlit patches,
profiles/anthropic-tools.json) as always, and `build-hc` builds a second copy with the hash-consing patch (trusted, before
any submission code: our patch on the pinned leanprover source).

  python3 measure/hashcons.py build-hc        after setup, before unpack
  python3 measure/hashcons.py identity        #390 (1fb7e2da): the solution export with today's exporter and with the
                                              hash-consing one; sha256 and size of each; cap 30 min each
  python3 measure/hashcons.py speed           #384 (8144b0ae): the solution export with the hash-consing exporter only,
                                              cap 60 min, counters every 5 min (bytes, lines, natVal count, longest)

Each export is one launch_github 'export' unit inside sandbox_args() (offline, systemd caps, swap rule). The export file
is in the unit's scratch (/tmp); the host hashes it and deletes it. Result: artifacts/hashcons.json. Posts nothing.
"""
import hashlib, heapq, json, os, shutil, subprocess, sys, threading, time
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'scripts'))
import verifier as v  # noqa: E402

ROOT = Path(__file__).resolve().parents[1]
PATCH = ROOT / 'patches/lean4export-expr-hashcons-v3.patch'
SAMPLE_SECONDS = 300
# Comparator 3927ad3 Main.lean primitiveTargets (nanoda off: builtinTargets is empty), as Comparator exports them.
PRIMITIVE = ['Nat.add', 'Nat.sub', 'Nat.mul', 'Nat.pow', 'Nat.gcd', 'Nat.div', 'Nat.mod', 'Nat.beq', 'Nat.ble', 'Nat.land',
             'Nat.lor', 'Nat.xor', 'Nat.shiftLeft', 'Nat.shiftRight', 'String.ofList', 'Char.ofNat', 'List', 'eagerReduce']

INSIDE = r'''#!/usr/bin/python3
"""Measurement entrypoint inside the outer offline sandbox (measure/hashcons.py writes it into control/)."""
import json, os, subprocess, sys
from pathlib import Path
work, exporter, tag = Path(sys.argv[1]), sys.argv[2], sys.argv[3]
request = json.loads((work / 'control/request.json').read_text())
lake = work / 'tools/elan/toolchains' / request['request']['lean_toolchain'].replace('/', '--').replace(':', '---') / 'bin/lake'
cfg = json.loads((work / 'control/lean.json').read_text())
names = json.loads((work / 'control/export-names.json').read_text())
env = dict(os.environ, LEAN_NUM_THREADS='4', LEAN_ABORT_ON_PANIC='1')
module = cfg['solution_module']
subprocess.run([str(lake), 'build', module], check=True, env=env)  # restored build: a replay, as Comparator does
print(tag, 'export started', flush=True)
with open(f'/tmp/{tag}.export', 'wb') as out:
    subprocess.run([str(lake), 'env', exporter, module, '--', *names], stdout=out, check=True, env=env)
print(tag, 'export bytes', os.path.getsize(f'/tmp/{tag}.export'), flush=True)
'''
KEY = b'"natVal":"'


class NatScan:
    """Streams the export file from the last offset: natVal count, digit lengths, an unclosed natVal at the end."""

    def __init__(self, path):
        self.path, self.offset, self.carry = path, 0, b''
        self.inside, self.cur, self.count, self.top = False, 0, 0, []
        self.lines = 0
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
                    self.lines += block.count(b'\n')
                    self.feed(block)
        except FileNotFoundError:
            pass
        top = sorted(self.top, reverse=True)
        return {'bytes': self.offset, 'lines': self.lines, 'natval_count': self.count, 'longest_natval_digits': top[0] if top else 0,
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


def exporters():
    tools = v.WORK / 'tools'
    return {'natlit': tools / 'comparator/.lake/packages/lean4export/.lake/build/bin/lean4export',
            'hashcons': tools / 'l4e-hashcons/.lake/build/bin/lean4export'}


def build_hc():
    """Trusted, before unpack: a copy of the exporter source that setup patched (natlit), plus the hash-consing patch."""
    src, dst = v.WORK / 'tools/comparator/.lake/packages/lean4export', v.WORK / 'tools/l4e-hashcons'
    shutil.copytree(src, dst, ignore=shutil.ignore_patterns('.lake'))
    v.command(['git', '-C', dst, 'apply', '--check', PATCH], 'hashcons-patch-check')
    v.command(['git', '-C', dst, 'apply', PATCH], 'hashcons-patch')
    lean = v.toolchain_dir() / 'bin'
    env = dict(os.environ, PATH=str(lean) + ':' + os.environ['PATH'])
    v.command([lean / 'lake', 'build', 'lean4export'], 'hashcons-build', dst, env)
    v.write_json(v.ART / 'hashcons-sha256.json', {k: v.digest(p) for k, p in exporters().items()} | {'patch': v.digest(PATCH)})


def export(tag, exporter, cap, counters):
    cfg = json.loads((v.WORK / 'control/lean.json').read_text())
    names = cfg['theorem_names'] + cfg['permitted_axioms'] + PRIMITIVE + cfg['definition_names']
    v.write_json(v.WORK / 'control/export-names.json', names)
    (v.WORK / 'control/measure_inside.py').write_text(INSIDE)
    path = v.WORK / 'scratch' / f'{tag}.export'
    scan, stop, samples, start = NatScan(path), threading.Event(), [], time.monotonic()
    t = threading.Thread(target=sampler, args=(scan, 'bos-verifier-export', stop, samples, start), daemon=True)
    if counters:
        t.start()
    inside = ['/usr/bin/python3', str(v.WORK / 'control/measure_inside.py'), str(v.WORK), str(exporter), tag]
    code, result, guard, unit_start, usage = v.launch_github('export', v.sandbox_args() + inside, time.time() + cap, 'a')
    stop.set()
    if counters:
        t.join()
    row = {'exit_code': code, 'systemd_result': result, 'guard_stop': guard, 'cap_seconds': cap,
           'wall_seconds': round(time.monotonic() - unit_start, 1), **usage, 'samples': samples}
    if counters:
        row['final'] = {'seconds': round(time.monotonic() - start), **scan.scan()}
    if path.exists():
        row['export_bytes'] = path.stat().st_size
        row['export_sha256'] = v.digest(path)
        path.unlink()
    subprocess.run(['sudo', 'systemctl', 'reset-failed', 'bos-verifier-export'], check=False,
                   stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
    print(tag, json.dumps({k: x for k, x in row.items() if k != 'samples'}), flush=True)
    return row


def main():
    mode = sys.argv[1]
    if mode == 'build-hc':
        return build_hc()
    v.sandbox_preflight()
    v.ART.mkdir(exist_ok=True)
    ex = exporters()
    if mode == 'identity':
        out = {'natlit': export('natlit', ex['natlit'], 30 * 60, False),
               'hashcons': export('hashcons', ex['hashcons'], 30 * 60, False)}
        a, b = out['natlit'], out['hashcons']
        out['identical'] = bool(a.get('export_sha256')) and a.get('export_sha256') == b.get('export_sha256') \
            and a.get('export_bytes') == b.get('export_bytes')
    elif mode == 'speed':
        out = {'hashcons': export('hashcons', ex['hashcons'], 60 * 60, True)}
    else:
        raise ValueError('mode')
    (v.ART / 'hashcons.json').write_text(json.dumps(out, indent=1))
    print('hashcons', mode, 'identical=' + str(out.get('identical')) if mode == 'identity' else '', flush=True)


if __name__ == '__main__':
    main()

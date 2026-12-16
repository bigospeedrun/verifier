"""Branch only (task 49290141, Lead GO 2026-12-16): can the comparator built into Lean v4.35.0 (`lake comparator`) run
inside our isolated check, and with which sandbox? Our own tiny project only: no submission code, no secret, posts nothing.

The project: Challenge `foo : (List.range 100000).foldl (+) 0 = 4999950000 := sorry`, Solution `by decide +kernel`
(about 4 s of kernel replay), and a dependency `dep` whose manifest URL cannot be reached, present in .lake/packages
(offline resolution). Cases, each with its exit code, log and the unit's memory.peak:
  R1  on the runner, `lake comparator` with its own bwrap sandbox (AppArmor bwrap profile loaded as setup() does)
  R2  in a systemd-run unit with launch_github's properties, inside an outer bwrap shaped as sandbox_args()
      (--unshare-all, stage read-only, .lake/build writable, .lake/packages read-only, scratch as /tmp), with its sandbox
  R3  as R2, with --inadvisably-no-sandbox (our sandbox only)
  R4  as R2, wrong statement: must exit 1
  R5  as R3, wrong statement: must exit 1
  R6  as R2 without the in-core mount points in the outer sandbox (sandbox_args as it is today): records what fails
"""
import hashlib, json, os, shutil, subprocess, sys, time, urllib.request
from pathlib import Path

WORK = Path(os.environ.get('RUNNER_TEMP', '/tmp')) / 'incore'
ART = Path.cwd() / 'artifacts'
TOOLCHAIN = 'leanprover/lean4:v4.35.0'
ELAN = ('v4.2.4', '42b94d4244e8353142c456ec0e4ca6528fd898a6c604d4059f494e706e431f63')
BWRAP_PROFILE = '/usr/share/apparmor/extra-profiles/bwrap-userns-restrict'
NN = 100000
SS = NN * (NN - 1) // 2
CONFIG = {'challenge_module': 'Challenge', 'solution_module': 'Solution', 'theorem_names': ['foo'],
          'permitted_axioms': ['propext', 'Quot.sound', 'Classical.choice']}


def run(args, **kw):
    print('+', ' '.join(map(str, args)), flush=True)
    return subprocess.run([str(a) for a in args], check=True, **kw)


LOCAL = os.environ.get('BOS_LOCAL') == '1'  # a dry run of this script on our desktop: its elan, no apt, no systemd


def setup():
    if LOCAL:
        (WORK / 'tools').mkdir(parents=True)
        shutil.copytree(Path.home() / '.elan/toolchains/leanprover--lean4---v4.35.0', WORK / 'tools/lean', symlinks=True)
        return WORK / 'tools/lean/bin'
    run(['sudo', 'apt-get', 'update', '-q'])
    run(['sudo', 'apt-get', 'install', '-y', '-q', 'bubblewrap', 'apparmor', 'apparmor-profiles'])
    run(['sudo', 'apparmor_parser', '-r', BWRAP_PROFILE])
    tools = WORK / 'tools'; tools.mkdir(parents=True)
    tar = tools / 'elan.tar.gz'
    urllib.request.urlretrieve(f'https://github.com/leanprover/elan/releases/download/{ELAN[0]}/elan-x86_64-unknown-linux-gnu.tar.gz', tar)
    if hashlib.sha256(tar.read_bytes()).hexdigest() != ELAN[1]:
        raise ValueError('elan archive checksum mismatch')
    run(['tar', '-xzf', tar, '-C', tools])
    env = dict(os.environ, ELAN_HOME=str(tools / 'elan'))
    run([tools / 'elan-init', '-y', '--no-modify-path', '--default-toolchain', 'none'], env=env)
    run([tools / 'elan/bin/elan', 'toolchain', 'install', TOOLCHAIN], env=env)
    return tools / 'elan/toolchains' / TOOLCHAIN.replace('/', '--').replace(':', '---') / 'bin'


def project(lean):
    env = dict(os.environ, PATH=f'{lean}:{os.environ["PATH"]}')
    dep = WORK / 'depsrc'; dep.mkdir()
    (dep / 'lakefile.toml').write_text('name = "dep"\n[[lean_lib]]\nname = "Dep"\n')
    (dep / 'lean-toolchain').write_text(TOOLCHAIN + '\n')
    (dep / 'Dep.lean').write_text('def Dep.k : Nat := 7\n')
    for a in [['init', '-q', '-b', 'main'], ['add', '-A'], ['-c', 'user.name=t', '-c', 'user.email=t@t', 'commit', '-qm', 'dep']]:
        run(['git', *a], cwd=dep)
    stage = WORK / 'stage'; stage.mkdir()
    (stage / 'lakefile.toml').write_text(f'name = "tiny"\ndefaultTargets = ["Challenge", "Solution"]\n[[require]]\nname = "dep"\n'
                                         f'git = "{dep}"\nrev = "main"\n[[lean_lib]]\nname = "Challenge"\n[[lean_lib]]\nname = "Solution"\n')
    (stage / 'lean-toolchain').write_text(TOOLCHAIN + '\n')
    (stage / 'Challenge.lean').write_text(f'import Dep\ntheorem foo : (List.range {NN}).foldl (· + ·) 0 = {SS} := sorry\n')
    good = f'import Dep\ntheorem foo : (List.range {NN}).foldl (· + ·) 0 = {SS} := by decide +kernel\n'
    (stage / 'Solution.lean').write_text(good)
    (stage / 'comparator.json').write_text(json.dumps(CONFIG))
    run([lean / 'lake', 'update'], cwd=stage, env=env)
    # The manifest and the package clone name a remote that cannot be reached; the package is present at its rev.
    for f in [stage / 'lakefile.toml', stage / 'lake-manifest.json']:
        f.write_text(f.read_text().replace(str(dep), 'https://example.invalid/dep.git'))
    run(['git', '-C', stage / '.lake/packages/dep', 'remote', 'set-url', 'origin', 'https://example.invalid/dep.git'])
    # Prebuilt packages, read-only in the check as our cache is.
    run([lean / 'lake', 'build', 'Dep'], cwd=stage, env=env)
    return stage, good


def to_cache(stage):
    """Our layout: the prebuilt packages in a cache folder, bound read-only over .lake/packages."""
    cache = WORK / 'cache/.lake'; cache.mkdir(parents=True)
    shutil.move(stage / '.lake/packages', cache / 'packages')
    (stage / '.lake/packages').mkdir()
    (stage / '.lake/build').mkdir(exist_ok=True)


def outer_bwrap(lean, stage, scratch, nest):
    """sandbox_args() of scripts/verifier.py, for this layout; nest adds the mount points of the in-core sandbox."""
    tools = WORK / 'tools'
    args = ['/usr/bin/bwrap', '--unshare-all', '--die-with-parent', '--new-session',
            '--ro-bind', '/usr', '/usr', '--symlink', 'usr/bin', '/bin',
            '--symlink', 'usr/lib', '/lib', '--symlink', 'usr/lib64', '/lib64',
            '--ro-bind', '/etc/ld.so.cache', '/etc/ld.so.cache',
            '--proc', '/proc', '--dev', '/dev', '--ro-bind', stage, stage,
            '--bind', stage / '.lake/build', stage / '.lake/build',
            '--ro-bind', WORK / 'cache/.lake/packages', stage / '.lake/packages',
            '--ro-bind', tools, tools, '--bind', scratch, '/tmp', '--chdir', stage, '--clearenv']
    if nest:
        # The in-core sandbox (Lake/CLI/Check.lean buildSandboxArgs, forbiddenPaths) mounts tmpfs on /home, /root,
        # /run/user, /run and /var: on the desktop dry run, without these empty mount points it stopped with "bwrap: Can't
        # mkdir /root: Read-only file system" (then /var).
        args += ['--dir', '/home', '--dir', '/root', '--dir', '/run/user', '--dir', '/var']
    if Path('/etc/alternatives/which').exists():
        args += ['--ro-bind', '/etc/alternatives/which', '/etc/alternatives/which']
    for k, v in {'PATH': f'{lean}:/usr/bin:/bin', 'HOME': '/tmp', 'TMPDIR': '/tmp', 'LEAN_NUM_THREADS': '4'}.items():
        args += ['--setenv', k, v]
    return [str(a) for a in args]


def unit(name, command, expect):
    """launch_github's unit properties (no swap, no host reserve); records exit code, log, memory.peak, processes."""
    u = 'bos-incore-' + name.lower()
    if LOCAL:
        start = time.monotonic()
        with (ART / f'{name}.log').open('w') as log:
            rc = subprocess.run(['unshare', '-rn', *command], stdout=log, stderr=subprocess.STDOUT).returncode
        return record(name, rc, expect, 0, {}, time.monotonic() - start)
    args = ['sudo', 'systemd-run', '--wait', '--pipe', '--unit=' + u, '--uid=' + str(os.getuid()), '--gid=' + str(os.getgid()),
            '--property=RestrictAddressFamilies=~AF_UNIX', '--property=Nice=10', '--property=CPUQuota=400%',
            '--property=MemoryMax=14G', '--property=MemorySwapMax=0', '--property=RuntimeMaxSec=1800',
            '--property=TasksMax=4096', *command]
    peak, procs, start = 0, {}, time.monotonic()
    with (ART / f'{name}.log').open('w') as log:
        p = subprocess.Popen(args, stdout=log, stderr=subprocess.STDOUT)
        cg = Path('/sys/fs/cgroup/system.slice') / (u + '.service')
        while p.poll() is None:
            try: peak = max(peak, int((cg / 'memory.peak').read_text()))
            except (FileNotFoundError, ValueError): pass
            try:
                for pid in (cg / 'cgroup.procs').read_text().split():
                    comm = Path(f'/proc/{pid}/comm').read_text().strip()
                    procs.setdefault(comm, round(time.monotonic() - start, 2))
            except (FileNotFoundError, ProcessLookupError, OSError): pass
            time.sleep(0.05)
    subprocess.run(['sudo', 'systemctl', 'reset-failed', u + '.service'], stderr=subprocess.DEVNULL)
    return record(name, p.returncode, expect, peak, procs, time.monotonic() - start)


def record(name, rc, expect, peak, procs, wall):
    r = {'case': name, 'exit': rc, 'expected': expect, 'ok': rc == expect, 'memory_peak_bytes': peak,
         'first_seen_s': procs, 'wall_s': round(wall, 2)}
    print(json.dumps(r), flush=True)
    print((ART / f'{name}.log').read_text()[-3000:], flush=True)
    return r


def main():
    ART.mkdir(exist_ok=True)
    lean = setup()
    stage, good = project(lean)
    results = []
    # R1: on the runner, no unit, no outer sandbox.
    start = time.monotonic()
    with (ART / 'R1.log').open('w') as log:
        rc = subprocess.run([lean / 'lake', 'comparator'], cwd=stage, stdout=log, stderr=subprocess.STDOUT,
                            env=dict(os.environ, PATH=f'{lean}:{os.environ["PATH"]}')).returncode
    results.append(record('R1', rc, 0, 0, {}, time.monotonic() - start))
    to_cache(stage)
    wrong = good.replace(f'= {SS} :=', f'= {SS} + 0 :=')
    for name, nest, flags, expect, solution in [('R2', True, [], 0, good), ('R3', False, ['--inadvisably-no-sandbox'], 0, good),
                                                ('R4', True, [], 1, wrong), ('R5', False, ['--inadvisably-no-sandbox'], 1, wrong),
                                                ('R6', False, [], 1, good)]:
        (stage / 'Solution.lean').write_text(solution)
        scratch = WORK / f'scratch-{name}'; scratch.mkdir()
        results.append(unit(name, outer_bwrap(lean, stage, scratch, nest) + [str(lean / 'lake'), 'comparator', *flags], expect))
    (ART / 'results.json').write_text(json.dumps(results, indent=1))
    print(json.dumps(results, indent=1))
    sys.exit(0 if all(r['ok'] for r in results) else 1)


if __name__ == '__main__':
    main()

"""Branch only: a short test of an update of the Lean tools (Lead, 2027-01-01). Setup's own functions build the board's Comparator and
the Comparator of check_toolchain. Two small packages are built and exported on the board's release, and both Comparators check both
exports. `nonuniform` is the first case of the public Lean test tests/elab/issue_14576_nonuniform.lean (fetched by its sha256)."""
import hashlib, json, os, subprocess, sys
from pathlib import Path
ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / 'scripts'))
import verifier as v

BOARD = 'leanprover/lean4:v4.33.0-rc2'
TEST = 'https://raw.githubusercontent.com/leanprover/lean4/v4.33.1/tests/elab/issue_14576_nonuniform.lean'
TEST_SHA256 = '69b292f345a7593816ebe30ff903cc99ac797a065bb0fe5c1816825cda341a16'
UNIFORM = '''import Lean
inductive W : Type where | mk (p : Bool)
inductive L (α : Type) : Type where | mk
inductive E (w : W) : Type where | mk (l : L (E w)) : E w
'''
THEOREM = '\ntheorem Race.bound (w : W) (e : E w) : e = e := '
EXPECTED = {('uniform', 'comparator'): 'passed', ('uniform', 'comparator-check'): 'passed',
            ('nonuniform', 'comparator'): 'passed', ('nonuniform', 'comparator-check'): 'rejected'}


def nonuniform(text):
    """The file up to its first guarded command, then that command alone."""
    if hashlib.sha256(text.encode()).hexdigest() != TEST_SHA256:
        raise ValueError('the public test file changed')
    head, marker, _ = text.partition('elab "mkbug" : command => buildNested\n')
    if not marker:
        raise ValueError('the first case is missing')
    return head + marker + '\nmkbug\n'


def main():
    v.ART.mkdir(exist_ok=True); (v.WORK / 'control').mkdir(parents=True); tools = v.WORK / 'tools'; tools.mkdir()
    v.save({'kernels': {}, 'steps': []})
    pins = json.loads((ROOT / v.CHAIN_TOOLS[BOARD]).read_text())
    other = v.check_toolchain(pins)
    url = f"https://github.com/leanprover/elan/releases/download/{pins['elan_version']}/elan-x86_64-unknown-linux-gnu.tar.gz"
    v.command(['curl', '--fail', '--location', '--output', tools / 'elan.tar.gz', url], 'elan-download')
    if v.digest(tools / 'elan.tar.gz') != pins['elan_tar_sha256']:
        raise ValueError('elan archive checksum mismatch')
    v.command(['tar', '-xzf', tools / 'elan.tar.gz', '-C', tools], 'elan-unpack')
    env = dict(os.environ, ELAN_HOME=str(tools / 'elan'), LEAN_NUM_THREADS='4')
    v.command([tools / 'elan-init', '-y', '--no-modify-path', '--default-toolchain', 'none'], 'elan-install', env=env)
    for toolchain, label in [(BOARD, 'lean-install'), (other, 'check-lean-install')]:
        v.command([tools / 'elan/bin/elan', 'toolchain', 'install', toolchain], label, env=env)
    lean = v.toolchain_dir(BOARD) / 'bin'
    env['PATH'] = f'{lean}:{env["PATH"]}'
    v.build_comparator_tools(pins, tools, BOARD, lean, env, v.toolchain_dir(other) / 'bin')

    package = v.WORK / 'package'; package.mkdir()
    text = subprocess.run(['curl', '--fail', '--silent', '--show-error', '--location', TEST], check=True, capture_output=True, text=True).stdout
    modules = []
    for case, source in [('uniform', UNIFORM), ('nonuniform', nonuniform(text))]:
        for kind, proof in [('Challenge', 'by sorry'), ('Solution', 'rfl')]:
            modules.append(case.capitalize() + kind)
            (package / f'{modules[-1]}.lean').write_text(source + THEOREM + proof + '\n')
    (package / 'lean-toolchain').write_text(BOARD + '\n')
    (package / 'lakefile.toml').write_text('name = "toolsupdate"\n' + ''.join(f'\n[[lean_lib]]\nname = "{m}"\n' for m in modules))
    v.command([lean / 'lake', 'build', *modules], 'build-package', package, env)
    for module in modules:
        with (v.WORK / f'{module}.export').open('wb') as out:
            subprocess.run([str(lean / 'lake'), 'env', str(v.exporter_binary()), module, '--', *v.SELFTEST_TARGETS, 'Race.bound'],
                           cwd=package, env=env, stdout=out, check=True)
    results = {}
    for case in ['uniform', 'nonuniform']:
        name = case.capitalize()
        config = v.WORK / f'control/{case}.json'
        v.write_json(config, {'challenge_module': name + 'Challenge', 'solution_module': name + 'Solution', 'theorem_names': ['Race.bound'],
                              'definition_names': [], 'permitted_axioms': v.AXIOMS, 'enable_nanoda': False})
        for folder in ['comparator', 'comparator-check']:
            receipt = v.ART / f'{case}-{folder}.json'
            v.command([tools / folder / '.lake/build/bin/comparator', '--bos-check', config, v.WORK / f'{name}Solution.export',
                       v.WORK / f'{name}Challenge.export', receipt, '0', '0', '0', '0'], f'check-{case}-{folder}', package, env)
            found = json.loads(receipt.read_text())
            results[case, folder] = found['status']
            print(case, folder, json.dumps({k: found.get(k) for k in ['status', 'compare', 'complete', 'to', 'todo_constants', 'error']}), flush=True)
    if results != EXPECTED:
        raise SystemExit('the results are not as expected')
    print('ALL FOUR RESULTS AS EXPECTED', flush=True)


if __name__ == '__main__':
    main()

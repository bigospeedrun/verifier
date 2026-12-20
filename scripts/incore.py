"""Helpers of the in-core check (tools file key "checker": "incore", task 49290141, docs/execution.md, In-core check).
Pure functions only: the units themselves run in verifier.py (verify_incore), the self-test in verifier.incore_self_test.

The check is upstream `lake comparator --challenge-from-export C --solution-from-export S` (Lean v4.35.0+) split in two
units, so that each has its own memory cap: C1 is scripts/incore/BosCompare.lean (upstream verifyCompare: parse both
exports, compareAt, checkAxioms), C2 is `leanchecker --silent --from-export S` (upstream runBuiltinKernel). In one process,
lake keeps the memory of the parsed exports while leanchecker runs (desktop test 2026-12-20, notes section (d))."""
import json
import re

COMPARE_SOURCE = 'scripts/incore/BosCompare.lean'
# upstream: lake/Lake/CLI/Check.lean in the toolchain's src folder.
UPSTREAM_CHECK = 'src/lean/lake/Lake/CLI/Check.lean'
PRIMITIVE_NAME = re.compile(r'    ``([A-Za-z][A-Za-z0-9_.]*),?\Z')


def upstream_primitive_lines(text):
    """The lines strictly between `  return #[` and `  ]` of upstream `def primitiveTargets`."""
    lines = text.splitlines()
    starts = [i for i, line in enumerate(lines) if line.startswith('def primitiveTargets ')]
    if len(starts) != 1:
        raise ValueError('upstream Check.lean: not exactly one def primitiveTargets')
    return _between(lines, starts[0], '  return #[')


def our_primitive_lines(text):
    """The lines strictly between `  #[` and `  ]` of our `def primitiveTargets` (scripts/incore/BosCompare.lean)."""
    lines = text.splitlines()
    starts = [i for i, line in enumerate(lines) if line.startswith('def primitiveTargets ')]
    if len(starts) != 1:
        raise ValueError('BosCompare.lean: not exactly one def primitiveTargets')
    return _between(lines, starts[0], '  #[')


def _between(lines, start, opening):
    i = start + 1
    while i < len(lines) and lines[i] != opening:
        if lines[i].startswith('def ') or not (lines[i].startswith('  ') or lines[i] == ''):
            raise ValueError('primitiveTargets: no list opening')
        i += 1
    if i == len(lines):
        raise ValueError('primitiveTargets: no list opening')
    try:
        end = lines.index('  ]', i + 1)
    except ValueError:
        raise ValueError('primitiveTargets: no list end') from None
    return lines[i + 1:end]


def check_primitives(upstream_text, our_text):
    """Fail closed unless our copy of primitiveTargets is the upstream list, line for line and byte for byte. Returns
    the names (the lines that are not comments)."""
    upstream, ours = upstream_primitive_lines(upstream_text), our_primitive_lines(our_text)
    if upstream != ours:
        raise ValueError('primitiveTargets of BosCompare.lean differs from the toolchain Check.lean')
    return primitive_names(ours)


def primitive_names(lines):
    names = []
    for line in lines:
        if line.lstrip().startswith('--'):
            continue
        match = PRIMITIVE_NAME.fullmatch(line)
        if not match:
            raise ValueError('primitiveTargets: an unexpected line')
        names.append(match.group(1))
    if not names:
        raise ValueError('primitiveTargets: no names')
    return names


def export_names(config, primitives):
    """The names that both exports include: upstream compareIt's exportTargets, in its order (builtinTargets ++
    theorem_names ++ permitted_axioms ++ primitiveTargets ++ definition_names)."""
    axioms = list(config['permitted_axioms'])
    builtin = ['Quot', 'Quot.mk', 'Quot.lift', 'Quot.ind'] if 'Quot.sound' in axioms else []
    return builtin + list(config['theorem_names']) + axioms + list(primitives) + list(config.get('definition_names') or [])


# The self-test cases (verifier.incore_self_test): a solution source in tests/lean/incore, or a mutation of the good
# export, and the verdict that upstream and our two units must both give. 'kernel': C1 accepts and C2 rejects.
SELFTEST_CASES = [('Good', 'accept'), ('WrongStatement', 'compare'), ('ExtraAxiom', 'compare'), ('Sorry', 'compare'),
                  ('ChangedDependency', 'compare'), ('ChangedPrimitive', 'compare'), ('KernelReject', 'kernel')]
SELFTEST_SOURCES = ['Challenge', 'Good', 'WrongStatement', 'ExtraAxiom', 'Sorry', 'ChangedDependency']
# The exporter leg (slice 2, Reviewer note 1): every source, and a large Nat literal, exported by our lean4export and by
# the toolchain's bundled leanexport (what upstream `lake comparator` exports with) must give the same bytes.
EXPORTER_SOURCES = SELFTEST_SOURCES + ['BigLiteral']


def _names(objs):
    out = {0: ''}
    for obj in objs:
        if 'in' in obj:
            part = obj['str'] if 'str' in obj else obj['num']
            leaf = part['str'] if 'str' in obj else str(part['i'])
            pre = out[part['pre']]
            out[obj['in']] = leaf if not pre else pre + '.' + leaf
    return out


def _mutate(text, change):
    objs = [json.loads(line) for line in text.splitlines()]
    names = _names(objs)
    decls = {}
    for i, obj in enumerate(objs):
        for kind in ['def', 'thm']:
            if kind in obj:
                decls[names[obj[kind]['name']]] = (i, kind)
    change(objs, decls)
    return ''.join(json.dumps(o, separators=(',', ':'), ensure_ascii=False) + '\n' for o in objs)


def changed_primitive(text):
    """Nat.add gets another reducibility height. The kernel does not care, but the primitive is no longer the
    challenge's, so the compare step must reject it."""
    def change(objs, decls):
        i, kind = decls['Nat.add']
        hints = objs[i][kind]['hints']
        if not (isinstance(hints, dict) and set(hints) == {'regular'}):
            raise ValueError('self-test: Nat.add has unexpected hints')
        objs[i][kind]['hints'] = {'regular': hints['regular'] + 1}
    return _mutate(text, change)


def kernel_reject(text):
    """goal keeps its statement and gets the proof of another theorem: compareAt reads only the statement, so the
    compare step accepts, and Lean's kernel must reject."""
    def change(objs, decls):
        i, kind = decls['goal']
        other = next(index for name, (index, k) in decls.items() if k == 'thm' and name != 'goal')
        objs[i][kind]['value'] = objs[other]['thm']['value']
    return _mutate(text, change)


def error_line(output):
    """The last `error: ` line of a run: the reason upstream and bos-compare print for a rejection."""
    lines = [line for line in output.splitlines() if line.startswith('error: ')]
    return lines[-1] if lines else None

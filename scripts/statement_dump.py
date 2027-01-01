#!/usr/bin/env python3
"""Compare the constants of a trusted statement with those of a solution file, before the first verifier run.

Comparator compares whole constants. The same text can give another constant in another file: Lean gives a name to a proof or a
matcher that it generates, and uses it again inside that file only. This tool finds such a difference in minutes.

  statement_dump.py lean MODULE PREFIX...   prints a Lean file that imports MODULE and dumps every constant whose name starts with a PREFIX
  statement_dump.py compare STATEMENT.out SOLUTION.out [--only THEOREM,...]
                                            compares two dumps; exit 1 on a difference, a missing constant or a generated proof

PREFIX is the namespace of our block, and the theorem names (they are compared without their proofs). With --only, the theorems of the
statement that are not in the list are skipped. Run Lean only on our own files: a stub of the author's theorem with the imports of the
author's tree, never the author's code (docs/new-statements.md, "Dump before the first run").
"""
import re
import sys

LEAN = '''import Lean
import %s

open Lean in
run_meta do
  let prefixes : List Name := [%s]
  let cs : Array ConstantInfo := (← getEnv).constants.fold (init := #[]) fun a n c =>
    if prefixes.any (·.isPrefixOf n) then a.push c else a
  for c in cs.qsort fun a b => a.name.toString < b.name.toString do
    let kind := match c with
      | .defnInfo d =>
        let height := match d.hints with | .opaque => "opaque" | .abbrev => "abbrev" | .regular h => s!"regular {h}"
        let safety := match d.safety with | .safe => "safe" | .unsafe => "unsafe" | .partial => "partial"
        s!"def {height} {safety}"
      | .thmInfo _ => "theorem" | .axiomInfo _ => "axiom" | .opaqueInfo _ => "opaque" | _ => "other"
    let value := match c with | .thmInfo _ => "-" | _ => ((c.value? (allowOpaque := true)).map toString).getD "-"
    IO.println s!"CONST {c.name} LEVELS {c.levelParams} KIND {kind} TYPE {toString c.type} VALUE {value}"
  IO.println s!"END {cs.size}"
'''
NAME = re.compile(r'^[A-Za-z_][\w.\']*$')
LINE = re.compile(r'^CONST (\S+) (LEVELS .* KIND (.*?) TYPE .*)$')
# The name of a bound variable carries its module. Lean ignores these names when it compares terms.
BINDER = re.compile(r"(?:[\w']+\._@|_@)[\w.']*|\w+\._hygCtx[\w.]*")


def lean_file(module, prefixes):
    for name in [module, *prefixes]:
        if not NAME.match(name):
            raise ValueError(f'not a Lean name: {name}')
    return LEAN % (module, ', '.join('`' + p for p in prefixes))


def load(text):
    out = {}
    for line in text.splitlines():
        m = LINE.match(line)
        if m:
            out[m.group(1)] = (m.group(3), BINDER.sub('_', m.group(2)))
    # A dump that Lean did not finish, or a line that LINE does not read, must not pass with fewer constants.
    if not out or re.findall(r'^END (\d+)$', text, re.M) != [str(len(out))]:
        raise ValueError('the dump is not complete (did Lean stop with an error?)')
    return out


def first_difference(a, b):
    a, b = a.split(' '), b.split(' ')
    for i, (x, y) in enumerate(zip(a, b)):
        if x != y:
            return ' '.join(a[max(0, i - 2):i + 3]), ' '.join(b[max(0, i - 2):i + 3])
    return 'length', f'{len(a)} and {len(b)} words'


def compare(statement, solution, only=None):
    """The problems as a list of lines; an empty list is a pass."""
    problems, count = [], 0
    for name, (kind, text) in statement.items():
        if kind == 'theorem' and '_proof_' not in name and only is not None and name not in only:
            continue
        count += 1
        if '_proof_' in name:
            problems.append(f'generated proof in our block: {name}')
        elif '_proof_' in text:
            problems.append(f'{name} uses a generated proof: {re.search(r"[^ ()]*_proof_[0-9]+", text).group(0)}')
        if name not in solution:
            problems.append(f'not in the solution: {name}')
        elif solution[name][1] != text:
            x, y = first_difference(text, solution[name][1])
            problems.append(f'different: {name}\n    statement: {x}\n    solution:  {y}')
    for name in only or []:
        if name not in statement:
            problems.append(f'not in the statement: {name}')
    return count, problems


def main(args):
    if len(args) >= 3 and args[0] == 'lean':
        print(lean_file(args[1], args[2:]), end='')
        return 0
    only = None
    if len(args) == 5 and args[3] == '--only':
        only, args = args[4].split(','), args[:3]
    if len(args) == 3 and args[0] == 'compare':
        a, b = (load(open(p, encoding='utf-8').read()) for p in args[1:])
        count, problems = compare(a, b, only)
        print('\n'.join(problems + [f'{count} constants compared, {len(problems)} problems']))
        return 1 if problems else 0
    print(__doc__, file=sys.stderr)
    return 2


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))

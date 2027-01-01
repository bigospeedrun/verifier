"""usage: python3 -I check_copy.py Statement.lean OPENAI_MATH_CLONE
Checks every block of Statement.lean against the pinned upstream file named in its marker, read from the git objects of the clone: the
kept lines must equal the upstream lines at the listed numbers, in order, and only `end` lines may follow them."""
import re, subprocess, sys
COMMIT = '0364b3e06d1c3b91010358658966a9ae79491f15'
MARK = re.compile(r'-- source: openai/math 0364b3e0 (\S+), lines (.*)')
lines = open(sys.argv[1], encoding='utf-8').read().split('\n')
blocks = same = 0
covered = set()
for i, line in enumerate(lines):
    m = MARK.fullmatch(line)
    if not m:
        continue
    up = subprocess.run(['git', '-C', sys.argv[2], 'show', f'{COMMIT}:{m[1]}'], capture_output=True, text=True, check=True).stdout.split('\n')
    want = []
    for part in m[2].split(', '):
        a, _, b = part.partition('-')
        want += [up[n - 1] for n in range(int(a), int(b or a) + 1)]
    end = lines.index('', i)
    body = lines[i + 1:end]
    if body[0] != 'section' or body[1:len(want) + 1] != want or not all(re.fullmatch(r'end( \S+)?', x) for x in body[len(want) + 1:]):
        raise SystemExit(f'MISMATCH in the block at line {i + 1}')
    blocks += 1
    same += len(want)
    covered |= set(range(i, end))
ours = lines.index('namespace BigOSpeedrun.Sidorenko')
outside = [x for n, x in enumerate(lines[:ours]) if n not in covered and x and re.match(r'\s*(noncomputable|def|abbrev|theorem|lemma|axiom|instance|namespace|open|variable|set_option|section|import)\b', x)]
if blocks != 4 or outside != ['import Mathlib']:
    raise SystemExit(f'unexpected content outside the blocks: {outside}')
print(f'{blocks} blocks: {same} lines byte-identical to upstream')

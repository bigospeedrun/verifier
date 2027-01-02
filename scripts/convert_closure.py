"""Copy the import closure of a proof into OUT/Submission/ and add the prefix Submission. to the imports of the copied packages.
Usage: python3 scripts/convert_closure.py PACKAGES.json OUT MODULE [MODULE ...]
PACKAGES.json is a list of {"folder": ..., "roots": [...], "options": {...}}. "options" are the Lean options of that package that our
build does not set (our build has autoImplicit = false); the script writes them as set_option lines after the imports of each file. "note"
(optional) is one comment line at the top of each changed file, which many licenses ask for."""
import json, re, sys
from pathlib import Path
packages, out, targets = json.loads(Path(sys.argv[1]).read_text()), Path(sys.argv[2]), sys.argv[3:]
IMPORT = re.compile(r'^(\s*(?:(?:public|private|meta)\s+)*import\s+(?:all\s+)?)(\S+)(.*)$')
home = {root: p for p in packages for root in p['roots']}

def header(text):
    """(line number, match) of each import, and the line after the header. Reads comments, so an import inside one is no import."""
    found, end, depth = [], 0, 0
    for i, line in enumerate(text.split('\n')):
        code, j = '', 0
        while j < len(line):
            if line.startswith('/-', j): depth += 1; j += 2
            elif depth and line.startswith('-/', j): depth -= 1; j += 2
            elif not depth and line.startswith('--', j): break
            else: code += line[j] if not depth else ''; j += 1
        code = code.strip()
        if not code: continue
        match = IMPORT.match(line)
        if match: found.append((i, match)); end = i + 1
        elif code in ('module', 'prelude'): end = i + 1
        else: break
    return found, end

done, changed = {}, 0
def visit(module):
    global changed
    if module in done: return
    package = home[module.split('.')[0]]
    path = Path(package['folder']) / (module.replace('.', '/') + '.lean')
    text = path.read_text(encoding='utf-8'); lines = text.split('\n')
    found, end = header(text); done[module] = len(text)
    for i, match in found:
        name = match.group(2)
        if name.split('.')[0] in home:
            lines[i] = match.group(1) + 'Submission.' + name + match.group(3); changed += 1
            stack.append(name)
    options = [f"set_option {k} {str(v).lower()}" for k, v in package['options'].items()]
    if options: lines[end:end] = [''] + options
    if package.get('note') and lines != text.split('\n'): lines.insert(0, '-- ' + package['note'])
    target = out / 'Submission' / (module.replace('.', '/') + '.lean')
    target.parent.mkdir(parents=True, exist_ok=True); target.write_text('\n'.join(lines), encoding='utf-8')
stack = list(targets)
while stack: visit(stack.pop())
print(len(done), 'files', sum(done.values()), 'characters', changed, 'imports changed')
print(json.dumps({r: sum(m.split('.')[0] == r for m in done) for r in home}))

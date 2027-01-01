#!/usr/bin/env bash
# usage: build.sh TOOLCHAIN MANIFEST TOOLS   (on a GitHub runner only)
# Compiles challenges/other-metric-tsp and its axiom list with our pinned Lean and Mathlib, then compares the constants of the statement
# between `import Mathlib` and the short import list of the README. Each failed step ends the script with an error.
set -euo pipefail
toolchain=$1 manifest=$2 tools=$3
root=$PWD; src=$root/challenges/other-metric-tsp; work=$(mktemp -d)
pin() { python3 -c 'import json,sys; print(json.load(open(sys.argv[1]))[sys.argv[2]])' "$root/$tools" "$1"; }
cd "$work"
curl --fail --silent --show-error --location -o elan.tar.gz "https://github.com/leanprover/elan/releases/download/$(pin elan_version)/elan-x86_64-unknown-linux-gnu.tar.gz"
echo "$(pin elan_tar_sha256)  elan.tar.gz" | sha256sum --check
tar -xzf elan.tar.gz
export ELAN_HOME=$work/elan LEAN_NUM_THREADS=4; export PATH=$work/elan/bin:$PATH
./elan-init -y --no-modify-path --default-toolchain none
mkdir project; cd project
echo "$toolchain" > lean-toolchain
cp "$root/$manifest" lake-manifest.json
(cd "$root/scripts" && python3 -c 'import sys, verifier; sys.stdout.write(verifier.lakefile([], sys.argv[1]))' "$manifest") > lakefile.toml
elan toolchain install "$toolchain"
lake exe cache get
cmp lake-manifest.json "$root/$manifest"
base=$(lake env printenv LEAN_PATH | tr ':' '\n' | while read -r p; do realpath -m "$p"; done | paste -sd:)

compile() {  # compile DIR FILE...
  local dir=$1 f s; shift
  for f in "$@"; do
    s=$SECONDS
    # Lean wants the file inside the folder in which it starts; that folder needs the toolchain file.
    (cd "$dir" && LEAN_PATH=$base:$dir lean -DautoImplicit=false -o "$f.olean" "$f.lean") > "$dir/$f.out" 2>&1 || { cat "$dir/$f.out"; echo "FAILED $f"; exit 1; }
    echo "OK $f $((SECONDS - s)) s"
    [[ $f == Dump ]] || cat "$dir/$f.out"
  done
}

mkdir "$work/full" "$work/short"
echo "$toolchain" | tee "$work/full/lean-toolchain" > "$work/short/lean-toolchain"
cp "$src"/*.lean "$root"/measure/metric-tsp/*.lean "$work/full/"
python3 "$root/scripts/statement_dump.py" lean Race BigOSpeedrun Race > "$work/full/Dump.lean"
cp "$work"/full/{Race,Dump}.lean "$work/short/"
python3 - "$src" "$work/short/Statement.lean" <<'PY'
import re, sys
text = open(sys.argv[1] + '/Statement.lean', encoding='utf-8').read()
readme = open(sys.argv[1] + '/README.md', encoding='utf-8').read().split('## Versions', 1)[1]
modules = re.findall(r'`(Mathlib\.[\w.]+)`', readme)
assert len(modules) == 8 and text.startswith('import Mathlib\n'), modules
open(sys.argv[2], 'w', encoding='utf-8').write(''.join(f'import {m}\n' for m in modules) + text.removeprefix('import Mathlib\n'))
PY

lean --version
sha256sum "$src"/*.lean
compile "$work/full" Statement Tools Lists Validation Outside Axioms
# 12 theorems and definitions, each with the three standard axioms only
[[ $(grep -c 'depends on axioms: \[propext, Classical.choice, Quot.sound\]$' "$work/full/Axioms.out") == 12 ]]
[[ $(wc -l < "$work/full/Axioms.out") == 12 ]]
compile "$work/full" Race Dump
compile "$work/short" Statement Race Dump
python3 "$root/scripts/statement_dump.py" compare "$work/full/Dump.out" "$work/short/Dump.out"
echo "ALL PASSED $toolchain"

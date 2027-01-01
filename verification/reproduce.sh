#!/usr/bin/env bash
# Online Resource 1. Run each source comparison in its own new directory.
set -euo pipefail
cd -- "$(dirname -- "$0")"
test "$(id -u)" != 0 || { echo "Use an unprivileged account." >&2; exit 1; }
command -v lake >/dev/null
command -v bwrap >/dev/null
unset LEAN_PATH LEAN_SRC_PATH
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-4}"
sha256sum -c SHA256SUMS
python3 -I -S -B verify.py
work=$(mktemp -d "$HOME/planar-wl-run.XXXXXXXX")
echo "Working directory $work"
for part in one two
do
    mkdir "$work/$part"
    while read -r hash name
    do
        cp -- "$part/project/$name" "$work/$part/$name"
    done < "$part/input.sha256"
    test ! -e "$work/$part/.lake"
    (cd "$work/$part" && sha256sum -c -) < "$part/input.sha256"
    if [[ "${1:-}" == --prepare-only ]]; then
        echo "Prepared $part only. No Lean check run."
        continue
    fi
    echo "Starting source run $part"
    (cd "$work/$part" && lake comparator --paranoid --json) > "$work/$part.json" 2> "$work/$part.stderr"
    (cd "$work/$part" && sha256sum -c -) < "$part/input.sha256"
    python3 -I -S -B - "$part" "$work/$part.json" <<'PY'
import runpy,sys
check = runpy.run_path('verify.py')['check_run']
names = ['wk52_counterexample'] if sys.argv[1] == 'one' else ['wl2_pointed','wl2_complete']
check(sys.argv[1],names,sys.argv[2])
PY
    echo "$part accepted"
done

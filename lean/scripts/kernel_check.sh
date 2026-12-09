#!/usr/bin/env bash
# Kernel re-check: replays every declaration of every module of the libraries GaussianLean and Microergodic
# through the Lean kernel with `lake env leanchecker <Module>`, one module per process (a single
# `leanchecker <Lib>` call loads all modules at once and needs more memory than a 16 GB machine has).
# Writes KERNEL_CHECK.txt (one line per module) and exits 1 if any module fails.
# Run from the package root after `lake build`. JOBS (default 2) sets the number of parallel checks.
set -uo pipefail
cd "$(dirname "$0")/.."
JOBS=${JOBS:-2}
tmp=$(mktemp -d)
check_one() {
  m=$1; out=$(lake env leanchecker "$m" 2>&1); code=$?
  if [ -z "$out" ]; then out="(no output)"; fi
  echo "$m: exit $code $out" | tr '\n' ' ' | sed 's/ *$//'; echo
}
export -f check_one
start=$(date +%s)
for lib in GaussianLean Microergodic; do
  echo "$lib"
  find "$lib" -name '*.lean' | sort | sed -e 's/\.lean$//' -e 's|/|.|g'
done | grep -v -x -e GaussianLean -e Microergodic > "$tmp/mods"
xargs -P "$JOBS" -I{} bash -c 'check_one {}' < "$tmp/mods" | sort > "$tmp/results"
end=$(date +%s)
n=$(wc -l < "$tmp/mods"); ok=$(grep -c ': exit 0 ' "$tmp/results" || true)
{
  echo "# Kernel re-check: lake env leanchecker <Module> for every module of GaussianLean/ and Microergodic/ (scripts/kernel_check.sh)"
  echo "# Lean $(cat lean-toolchain); Mathlib $(python3 -c "import json;print([p['rev'] for p in json.load(open('lake-manifest.json'))['packages'] if p['name']=='mathlib'][0])")"
  echo "# modules: $n; exit 0: $ok; wall time $((end - start)) s"
  cat "$tmp/results"
} > KERNEL_CHECK.txt
rm -rf "$tmp"
echo "modules: $n; exit 0: $ok"
[ "$n" -eq "$ok" ]

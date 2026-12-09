#!/usr/bin/env bash
# Independent kernel check (optional): exports the theorems of Microergodic/Paper.lean together with every declaration
# they depend on (Mathlib included) with lean4export, and re-checks the export with the nanoda type checker
# (https://github.com/ammkrn/nanoda_lib), allowing only the axioms propext, Classical.choice, Quot.sound.
# Needs `leanexport` (lean4export, matching the Lean version of lean-toolchain) and `nanoda_bin` on PATH.
# Run from the package root after `lake build`. Appends its result to KERNEL_CHECK.txt.
set -euo pipefail
cd "$(dirname "$0")/.."
command -v leanexport >/dev/null || { echo "leanexport (lean4export) not found"; exit 2; }
command -v nanoda_bin >/dev/null || { echo "nanoda_bin not found"; exit 2; }
dir=.lake/nanoda; mkdir -p "$dir"
names=$(grep -E '^theorem ' Microergodic/Paper.lean | awk '{print "Microergodic.Paper." $2}')
start=$(date +%s)
lake env leanexport Microergodic.Paper -- $names > "$dir/paper.ndjson"
cat > "$dir/config.json" <<JSON
{"export_file_path": "$dir/paper.ndjson",
 "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
 "unpermitted_axiom_hard_error": true,
 "nat_extension": true, "string_extension": true,
 "num_threads": ${JOBS:-4}, "stack_size_bytes": 1073741824,
 "print_success_message": true}
JSON
set +e
out=$(nanoda_bin "$dir/config.json" 2>&1); code=$?
set -e
end=$(date +%s)
size=$(du -h "$dir/paper.ndjson" | cut -f1)
{
  echo
  echo "# Independent kernel ($(nanoda_bin --help 2>/dev/null | head -n1), export by lean4export), scripts/nanoda_check.sh"
  echo "# Checked: the $(echo "$names" | wc -l) theorems of Microergodic/Paper.lean and all their dependencies (export $size); permitted axioms propext, Classical.choice, Quot.sound; wall time $((end - start)) s"
  echo "nanoda: exit $code: $out"
} | tee -a KERNEL_CHECK.txt
exit $code

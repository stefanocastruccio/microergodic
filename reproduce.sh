#!/bin/bash
# Reproduce the numerical results of the paper. See README.md (for people) and AGENTS.md (for AI agents).
#
#   ./reproduce.sh check          quick check (about three minutes): re-runs the deterministic verification scripts,
#                                 compares them with the committed logs, and rebuilds Tables S1, S2, S4 and Figures 1-2 from the logs.
#   ./reproduce.sh full [DIR]     re-runs every simulation of Section 4 into DIR (default: rerun/), then compares
#                                 the new logs with the committed ones (compare_logs.py). Several CPU-hours.
#   ./reproduce.sh tables         rebuilds Tables S1, S2, S4 and Figures 1-2 from the committed logs only.
#
# Exit status is 0 on success and non-zero on any failure or mismatch.
set -u
ROOT="$(cd "$(dirname "$0")" && pwd)"
cd "$ROOT"
PY=${PYTHON:-python3}

tables() {
  (cd tables && $PY make_tables.py && $PY make_figures.py) || return 1
  echo "tables written to tables/tables/, figures to tables/figures/"
}

check() {
  local tmp status=0
  tmp="$(mktemp -d)"
  cd "$ROOT/verify"
  for spec in "jet_kl.py a:jet_kl_a.out" "jet_kl.py b:jet_kl_b.out" \
              "jet_kl_2d_critical.py:jet_kl_2d_critical.out" "slowdecoupling_lattice.py:slowdecoupling_lattice.out"; do
    cmd=${spec%%:*}; log=${spec##*:}
    if $PY $cmd > "$tmp/$log" 2>&1 && diff -q "$tmp/$log" "$log" > /dev/null; then
      echo "OK        verify/$log"
    else
      echo "MISMATCH  verify/$log (python3 $cmd)"; status=1
    fi
  done
  if $PY gc_kl.py > "$tmp/gc_kl.out" 2>&1; then echo "OK        verify/gc_kl.py ran"; else echo "FAILED    verify/gc_kl.py"; status=1; fi
  cd "$ROOT"
  tables || status=1
  rm -rf "$tmp"
  [ $status = 0 ] && echo "CHECK PASSED" || echo "CHECK FAILED"
  return $status
}

full() {
  local out="${1:-rerun}"
  mkdir -p "$out/d4sim" "$out/compare" "$out/verify"
  out="$(cd "$out" && pwd)"
  cd "$ROOT/d4sim"
  $PY -u alpha_d4.py 16 400 1 > "$out/d4sim/ball_live_known_m16.out" 2>&1
  $PY -u alpha_d4.py 24 300 1 > "$out/d4sim/ball_live_known_m24.out" 2>&1
  $PY -u alpha_d4.py 32 150 1 > "$out/d4sim/ball_live_known_m32.out" 2>&1
  $PY -u alpha_d4.py 40 100 1 > "$out/d4sim/ball_live_known_m40.out" 2>&1
  $PY coverage_d4.py 16,24,32,40 > "$out/d4sim/coverage_d4.out" 2>&1
  for m in 16 24 32 40; do
    r=200; [ $m -ge 32 ] && r=100
    $PY -u alpha_d4_whittle_nu.py $m $r > "$out/d4sim/ball_live_whittle_m$m.out" 2>&1
    $PY -u predict_unknown_nu.py $m > "$out/d4sim/ball_predict_m$m.out" 2>&1
  done
  cd "$ROOT/compare"
  $PY -u phi_d2.py 16,32,48 500 > "$out/compare/ball_live_phi_d2.out" 2>&1
  $PY -u alpha_d5.py 8 100 > "$out/compare/ball_live_d5_m8.out" 2>&1
  $PY -u alpha_d5.py 12 100 > "$out/compare/ball_live_d5_m12.out" 2>&1
  $PY -u bias_iter_d4.py 16 300 > "$out/compare/ball_bias_iter_mc_m16.out" 2>&1
  cd "$ROOT/verify"
  $PY -u an_mc.py 0.6 2000 > "$out/verify/ball_an_mc_06.out" 2>&1
  $PY -u an_mc.py 0.75 2000 > "$out/verify/ball_an_mc_075.out" 2>&1
  $PY -u unknown_beta_d1.py 2048 500 0.2 4 > "$out/verify/unknown_beta_d1_g04_j4.out" 2>&1
  for spec in "jet_kl.py a:jet_kl_a.out" "jet_kl.py b:jet_kl_b.out" \
              "jet_kl_2d_critical.py:jet_kl_2d_critical.out" "slowdecoupling_lattice.py:slowdecoupling_lattice.out"; do
    $PY ${spec%%:*} > "$out/verify/${spec##*:}" 2>&1
  done
  cd "$ROOT"
  $PY compare_logs.py "$out"
}

case "${1:-}" in
  check) check ;;
  full) shift; full "$@" ;;
  tables) tables ;;
  *) sed -n '2,11p' "$0"; exit 2 ;;
esac

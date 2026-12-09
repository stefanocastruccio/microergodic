"""Compare re-run logs with the committed logs.

Usage: python3 compare_logs.py RERUN_DIR

RERUN_DIR mirrors the layout of this repository (d4sim/, compare/, verify/). For every committed log that has a
re-run counterpart, each line of the committed log must appear in the re-run log once run-time fields
(``0.57s/rep``, ``elapsed ...``) are removed. Exit status 0 if every compared log matches, 1 otherwise.
Logs without a re-run counterpart are reported as SKIPPED.
"""
import os
import re
import sys

LOGS = [
    "d4sim/ball_live_known_m16.out", "d4sim/ball_live_known_m24.out", "d4sim/ball_live_known_m32.out",
    "d4sim/ball_live_known_m40.out",
    "d4sim/ball_live_known_m16_sf4.out", "d4sim/coverage_d4.out",
    "d4sim/ball_live_whittle_m16.out", "d4sim/ball_live_whittle_m24.out", "d4sim/ball_live_whittle_m32.out",
    "d4sim/ball_live_whittle_m40.out",
    "d4sim/ball_live_unknown_m16.out", "d4sim/ball_live_unknown_m24.out", "d4sim/ball_live_unknown_m32.out",
    "d4sim/ball_predict_m16.out", "d4sim/ball_predict_m24.out", "d4sim/ball_predict_m32.out", "d4sim/ball_predict_m40.out",
    "compare/ball_live_phi_d2.out", "compare/ball_live_d5_m8.out", "compare/ball_live_d5_m12.out",
    "compare/ball_bias_iter_mc_m16.out",
    "verify/ball_an_mc_06.out", "verify/ball_an_mc_075.out", "verify/unknown_beta_d1_g04_j4.out",
    "verify/jet_kl_a.out", "verify/jet_kl_b.out", "verify/jet_kl_2d_critical.out", "verify/slowdecoupling_lattice.out",
]
TIMING = re.compile(r"\|?\s*[\d.]+\s*s/rep|elapsed[^|]*|[\d.]+\s*s\b(?=\s*$)")


def norm(line):
    return TIMING.sub("", line).rstrip(" |\n")


def main(rerun):
    here = os.path.dirname(os.path.abspath(__file__))
    ok = True
    for rel in LOGS:
        new = os.path.join(rerun, rel)
        if not os.path.exists(new):
            print(f"SKIPPED   {rel}")
            continue
        old_lines = [norm(l) for l in open(os.path.join(here, rel)) if l.strip()]
        new_lines = set(norm(l) for l in open(new) if l.strip())
        missing = [l for l in old_lines if l not in new_lines]
        if missing:
            ok = False
            print(f"MISMATCH  {rel}: {len(missing)} of {len(old_lines)} lines differ; first: {missing[0][:120]}")
        else:
            print(f"OK        {rel} ({len(old_lines)} lines)")
    sys.exit(0 if ok else 1)


if __name__ == "__main__":
    if len(sys.argv) != 2:
        sys.exit(__doc__)
    main(sys.argv[1])

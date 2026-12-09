# Code and Lean proofs

This repository accompanies *A general framework for identifiability and estimation of microergodic parameters: the Matérn
model and beyond* (S. Castruccio). It contains the code reproducing the numerical results (below) and, in the folder
[`lean/`](lean/), formal proofs in Lean 4 / Mathlib of every result of the paper and of the Supplementary Material, with a
statement-by-statement table (`lean/STATEMENTS.md`) and instructions to re-check them (`lean/README.md`).

[![Lean](https://github.com/stefanocastruccio/microergodic/actions/workflows/lean.yml/badge.svg)](https://github.com/stefanocastruccio/microergodic/actions/workflows/lean.yml)

# Reproducing the numerical results

This is the code supplement for *A general framework for identifiability and estimation of microergodic parameters: the Matérn model and beyond* (S. Castruccio). Every number in Section 4 of the paper and Section S7 of the Supplementary Material comes from the logs listed below, all of
which are in this repository. Tables S1, S2 and S4 of the Supplementary Material are built from them by `tables/make_tables.py`, and Figures 1–2 of the paper by `tables/make_figures.py`; Table
3 was assembled by hand from the `compare/` logs.

All runs in d ≥ 2 use the frequency ball |k| ≤ 0.8π/h of Theorem 5; in d = 4 the taper is fixed, supported in
[1/8, 7/8]^4. The d = 1 runs use the band j ≤ n/4 (c = 1/2) and a bump taper.

**Quick start:** `pip install -r requirements.txt`, then `./reproduce.sh check` (about three minutes) re-runs the
deterministic checks, compares them with the committed logs and rebuilds the tables. `./reproduce.sh full` re-runs every
simulation (several CPU-hours) and compares the new logs with the committed ones. Instructions for AI agents are in
`AGENTS.md`.

**Requirements:** Python ≥ 3.9, `numpy`, `scipy`, and `matplotlib` for the figures. No other dependencies. Every random draw uses `numpy.random.default_rng`
with a fixed seed (per replicate in d = 4 and d = 5; one fixed stream per script otherwise), so results are reproducible.

**Resumability:** the d = 4 and d = 5 runs store finished replicates in `reps/` (git-ignored) and resume from them when
restarted. The queue scripts below skip jobs whose log is already complete.

Timings are wall-clock seconds per replicate on one CPU core of the machine used for the paper.

## Figure 1(a) / Table S1 — Matérn range, d = 4, ν known (Corollary 2)

Queue: `d4sim/run_ball_known.sh`, which runs

| m | replicates | command (in `d4sim/`) | log | s/rep |
|---|---|---|---|---|
| 16 | 400 | `python3 -u alpha_d4.py 16 400 1 > ball_live_known_m16.out` | `ball_live_known_m16.out` | 0.6 |
| 24 | 300 | `python3 -u alpha_d4.py 24 300 1 > ball_live_known_m24.out` | `ball_live_known_m24.out` | 4.6 |
| 32 | 150 | `python3 -u alpha_d4.py 32 150 1 > ball_live_known_m32.out` | `ball_live_known_m32.out` | 14–18 |
| 40 | 100 | `python3 -u alpha_d4.py 40 100 1 > ball_live_known_m40.out` | `ball_live_known_m40.out` | 32–33 |

Arguments: `m`, number of replicates, number `q` of Laplacian prewhitening steps, and optionally the list of α
values (default `4,8`, i.e. α² = 16, 64).

**Memory at m = 40:** each m = 40 run (ν known or unknown) needs about 14 GB of RAM. Run them one at a time; on a 16 GB machine
a run can be killed by the system at the start of the second α, in which case simply restart it: it resumes from `reps/`.

**Interval coverage, Figure S1** (Section 4.1 and Section S7.1): `python3 coverage_d4.py 16,24,32,40 > coverage_d4.out`, in `d4sim/`.
It reads the stored replicates of the runs above (in `reps/`) and needs no new simulation.

**Clipping check** (Section S7.1): `python3 -u alpha_d4.py 16 400 1 4 4 > ball_live_known_m16_sf4.out`, in `d4sim/` ($(4m)^4$ torus; only the $\alpha^2=16$ line completed, about 15 min).

## Figure 1(b) / Table S2 — d = 4, ν unknown (Theorem 4, Corollary 4; see Section 4.2)

ν is estimated by maximizing the Whittle likelihood jointly with the jet, followed by one refinement step of the least-squares
estimator. For m = 16, 24, 32, 40 (200, 200, 100, 100 replicates), in `d4sim/`:

```bash
python3 -u alpha_d4_whittle_nu.py m reps > ball_live_whittle_m{m}.out
python3 -u predict_unknown_nu.py m > ball_predict_m{m}.out
```

Timings: 0.5, 2.4, 7.5 and 35 s/rep. The ν-unknown runs use replicates independent of those of Figure 1(a) / Table S1. At m = 32 the
first call computes and caches a basis grid in ν (about 10 minutes; about 3 minutes at m = 24 and 35 minutes at m = 40); later calls reuse it from `reps/`.
The variant with several refinement steps mentioned in Section S7.2 is `alpha_d4_unknown_nu.py` (same arguments, logs
`ball_live_unknown_m{m}.out`; queue `d4sim/run_ball_unknown.sh`).

## Figure 2(a) / Table S3 and Section S7.3: maximum likelihood (d = 2) and quadratic variations (d = 5) (in `compare/`)

Queue: `compare/run_ball_compare.sh`.

| panel | command | log |
|---|---|---|
| (a) d = 2, ours vs fixed-range MLE of φ (Zhang 2004) | `python3 -u phi_d2.py 16,32,48 500` | `ball_live_phi_d2.out` |
| (b) d = 5, ours vs two-order quadratic variation (Anderes 2010; the script now also prints the condition number quoted in the text, a line absent from the committed logs) | `python3 -u alpha_d5.py 8 100`; `python3 -u alpha_d5.py 12 100` | `ball_live_d5_m8.out`, `ball_live_d5_m12.out` |

Iterated-basis study (paragraph "Iterating the basis"): `python3 -u bias_iter_d4.py 16 300 > ball_bias_iter_mc_m16.out`.
The one-step biases at α_b² = 36 quoted there are those of Figure 1(a) / Table S1.

## Figure 2(b) / Table S4 — d = 1 Matérn mixture CLT (in `verify/`, run by the same queue)

| γ | command | log |
|---|---|---|
| 0.2 | `python3 -u an_mc.py 0.6 2000` | `ball_an_mc_06.out` |
| 0.5 (boundary) | `python3 -u an_mc.py 0.75 2000` | `ball_an_mc_075.out` |

The argument is the second Matérn smoothness ν₂; the jet order is γ = 2(ν₂ − 1/2).

## Other numerical statements

- **d = 1 unknown smoothness** (end of the ν-unknown subsection; frequencies j < 4 discarded):
  `python3 -u unknown_beta_d1.py 2048 500 0.2 4 > unknown_beta_d1_g04_j4.out`, in `verify/` (the third
  argument is the smoothness gap, half the jet order γ = 0.4).
- **Identifiability checks** (exact Kullback–Leibler growth, eleven cases): `python3 jet_kl.py a`, `python3 jet_kl.py b` and
  `python3 jet_kl_2d_critical.py` (outputs `jet_kl_a.out`, `jet_kl_b.out`, `jet_kl_2d_critical.out`), and
  `python3 gc_kl.py`, all in `verify/`. `gc_kl.py` prints its output directly. The predicted d = 1 critical slope is ε² log 2/(4π) = 0.0348 with ε² = 0.632.

- **Slow decoupling on the simulation lattice** (Remark 5 and Remark S7): `python3 slowdecoupling_lattice.py >
  slowdecoupling_lattice.out`, in `verify/`.

## Rebuilding the tables

```bash
cd tables && python3 make_tables.py
```

The LaTeX tables are written to `tables/tables/`.

## License

The code is released under the MIT License (see `LICENSE`).

# Lean formalization: "A general framework for identifiability and estimation of microergodic parameters"

[![Lean](https://github.com/stefanocastruccio/microergodic/actions/workflows/lean.yml/badge.svg)](https://github.com/stefanocastruccio/microergodic/actions/workflows/lean.yml)

This package contains a Lean 4 / Mathlib formalization of every numbered statement of the paper and its supplement.
`Microergodic/Paper.lean` states each of them as one Lean theorem, named after the paper label (`thm_dichotomy`,
`thm_fisher`, `thm_clt`, …, `prop_gc`), with the paper's statement quoted in its docstring. `STATEMENTS.md` shows every
paper statement next to its Lean statement, with one line on any difference in form.

## How to verify

```
lake exe cache get && lake build     # fetch the pinned Mathlib build, then build everything (Lean, Mathlib pinned)
scripts/check_axioms.sh && scripts/kernel_check.sh   # axiom report (AXIOMS.txt) and kernel re-check (KERNEL_CHECK.txt)
```

**Scope.** All 30 statements (the 29 labelled statements of the paper and supplement, with Theorem 5 split into parts (a)
and (b)) are proved in Lean from the paper's hypotheses, with no `sorry` and only the standard axioms `propext`,
`Classical.choice`, `Quot.sound`. Lean checks that each Lean statement is proved; that it says what the paper says is checked by
reading `STATEMENTS.md`.

The Lean version is pinned in `lean-toolchain` (`leanprover/lean4:v4.37.0-rc2`) and Mathlib in `lake-manifest.json`
(commit `475d1b919b5edd716dfb8217c4495a632616e700`). A full build of the package (Mathlib from the cache) took 19 minutes on 4 cores, with about
3 GB of memory in use at peak. The GitHub workflow `.github/workflows/lean.yml` runs the build,
the axiom report and the kernel re-check on every push.

## What the checks do

* `scripts/check_axioms.sh` generates `AxiomsCheck.lean`, which imports every module and prints `#print axioms` for each
  theorem of `Microergodic/Paper.lean`, then, for every theorem declared in any module of the two libraries, the axioms it
  depends on (`Lean.collectAxioms`), one summary line per module. It writes `AXIOMS.txt` and fails if any theorem depends on
  an axiom other than `propext`, `Classical.choice`, `Quot.sound` (`sorryAx` included).
* `scripts/kernel_check.sh` runs `lake env leanchecker <Module>` on every module of `GaussianLean/` and `Microergodic/`,
  which replays all declarations of the module through the Lean kernel, and writes `KERNEL_CHECK.txt`.
* `scripts/nanoda_check.sh` (optional; needs `lean4export` and the `nanoda` type checker on `PATH`) exports the theorems of
  `Microergodic/Paper.lean` with all their dependencies, Mathlib included, and re-checks them with nanoda, an independent
  implementation of Lean's type checker. Its result is appended to `KERNEL_CHECK.txt` (last run: 82,872 declarations, no
  errors). `lean4lean` could not be run with this toolchain (it cannot read the `.olean` files: "incompatible header").

## Layout

* `GaussianLean/` (namespace `GaussianLean`): general results not specific to the paper, by topic: `FeldmanHajek/`,
  `KarhunenLoeve/`, `GaussianFields/`, `GaussianMeasures/`, `SamplePaths/`, `HilbertSchmidt/`, `ComparisonOperator/`,
  `FisherInformation/`, `Dichotomy/` (equivalence and singularity of Gaussian measures and fields); `Fourier/`, `PowerTerms/`,
  `Tapers/`, `Lattice/`, `CovarianceModels/` (symbol estimates, Fourier transforms of power terms, tapers and aliasing, lattice
  sums and Riemann sums, the generalized Cauchy covariance); `CLT/`, `Asymptotics/`, `Moments/`, `PeriodogramRegression/`,
  `Matrices/`, `Elementary/`, `Probability/` (quadratic-form CLTs, stochastic order calculus, Gaussian moments, regression on
  periodograms). The supplement's lemmas `lem:peetre`, `lem:loc`, `lem:smooth`, `lem:locstat`, `lem:lattice`, `lem:noconc`,
  `lem:qf`, `lem:disctaper`, `lem:alias`, `lem:homog`, `lem:power` are proved here.
* `Microergodic/` (namespace `Microergodic`): the paper. `Theorem1/` (jet dichotomy), `Theorem2/` (Fisher information),
  `Theorem3/` (asymptotic normality, continuous observation, and Lemma `lem:G`), `Theorem4/` (unknown smoothness: pilots,
  one-step estimator), `Grid/` (Theorem 5 and its lemmas), `Families/` (Matérn, mixtures, anisotropy, generalized Cauchy, and
  the corollaries for any admissible design), `Supplement/` (Proposition `prop:oscill`, Lemmas `lem:pilot`,
  `lem:ratiopilot` under Assumptions A–B only), `Common/` (exponent arithmetic and limit constants), and `Paper.lean`.

## Coverage

| Paper statement | Lean (`Microergodic.Paper.*`) | Notes |
|---|---|---|
| Theorem 1 `thm:dichotomy` | `thm_dichotomy` | — |
| Theorem 2 `thm:fisher` | `thm_fisher` | — |
| Theorem 3 `thm:clt` | `thm_clt` | — |
| Corollary 1 `cor:materall` | `cor_materall` | — |
| Corollary 2 `cor:matern` | `cor_matern` | — |
| Corollary 3 `cor:families` | `cor_families` | — |
| Theorem 4 `thm:unknownbeta` | `thm_unknownbeta` | uses the measurability clause of Assumption D (`MeasOffB`) |
| Corollary 4 `cor:materbeta` | `cor_materbeta` | — (`MeasOffB` proved for the Matérn family) |
| Theorem 5(a) `thm:grid` | `thm_grid_a` | — |
| Theorem 5(b) `thm:grid` | `thm_grid_b` | uses the measurability clause of Assumption D (`MeasOffB`) |
| Lemmas `lem:peetre`, `lem:loc`, `lem:smooth`, `lem:locstat`, `lem:lattice`, `lem:G`, `lem:noconc`, `lem:qf` | `lem_peetre`, `lem_loc`, `lem_smooth`, `lem_locstat`, `lem_lattice`, `lem_G`, `lem_noconc`, `lem_qf` | — |
| Proposition `prop:oscill` | `prop_oscill` | — |
| Lemmas `lem:pilot`, `lem:ratiopilot` | `lem_pilot`, `lem_ratiopilot` | — |
| Proposition `prop:onestep` | `prop_onestep` | uses the measurability clause of Assumption D (`MeasOffB`) |
| Lemmas `lem:disctaper`, `lem:alias`, `lem:gridlambda`, `lem:gridpilot` | `lem_disctaper`, `lem_alias`, `lem_gridlambda`, `lem_gridpilot` | — |
| Corollary `cor:familiesfull` | `cor_familiesfull` | — |
| Lemmas `lem:homog`, `lem:power` | `lem_homog`, `lem_power` | — |
| Proposition `prop:gc` | `prop_gc` | — |

Differences in form (how a hypothesis is packaged, Fréchet derivatives, a general frequency cutoff R_N in place of N, f
asked C² rather than differentiable on |ω| > 1 in the grid model, …) are listed statement by statement in `STATEMENTS.md`.

**`MeasOffB`** (`Microergodic/Theorem4/MeasOffB.lean`) is the last clause of the paper's Assumption D: (β′, ω) ↦ b_j(ω; β′)
is jointly measurable for β′ outside 𝓑 (on 𝓑 it follows from continuity in β), so that the one-step estimator, evaluated at a
pilot that may leave 𝓑, is a random variable.
It holds trivially when 𝓑 = ℝ and is proved for the Matérn family, so Corollary 4 and its grid form need no extra hypothesis.

**Not formalized.** The Remarks and the numbers of the numerical section are not part of this package.

## Build note

`lakefile.toml` sets `allowNonModules = true`. Without it, Lake warns, for every file, that it imports Mathlib (which is
designed for the module system) without being a module itself, and replays these warnings along every import path: the
build traces of the deepest modules then grow to hundreds of megabytes.

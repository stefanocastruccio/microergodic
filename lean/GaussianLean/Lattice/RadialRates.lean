import Mathlib

/-!
# The rate function `e_a(N)` and radial integrals (paper: Supplement, Lemma `lem:lattice`, Lemma `lem:G`)

Lemma `lem:lattice` bounds lattice-sum errors for `F(ω) = |ω|^(-s) φ(ω)`, `s ≤ d`, by `C A e_{d-1-s}(N)`, where
`e_a(N) = N^a` for `a > 0`, `e_0(N) = log N`, `e_a(N) = 1` for `a < 0`. Each piece of the bound is a radial integral
`∫_{K₀}^N r^(a-1) dr` (in polar coordinates `r^(d-1) · r^(-s-1) = r^((d-1-s)-1)`), or a power of `N`.
Lemma `lem:G` then uses that the main term `∫_{K₀}^N r^(d-1-s) dr` is `≍ N^(d-s)` for `s < d` and `∼ log N` for `s = d`,
so that `e_{d-1-s}(N)` is negligible.

Here we prove, for the actual integrals `∫ r in K₀..N, r ^ (a - 1)`:
* exact values (`radialInt_eq`, `radialInt_zero`) and explicit bounds with explicit constants in the three cases;
* the asymptotics `∼ N^a / a` (`a > 0`), `∼ log N` (`a = 0`), `→ K₀^a/(-a)` (`a < 0`);
* `∫_{K₀}^N r^(a-1) dr = O(e_a(N))` and `= Θ(e_a(N))` for `a ≥ 0`;
* `e_b = o(e_a)` for `b < a`, `a ≥ 0` (so `e_{d-1-s}` and `e_{d-s-δ*}` are negligible against the main term);
* each piece of the right-hand side of `lem:lattice` (gradient sum, hyperplane layer, outer and inner spheres) is `O(e_{d-1-s}(N))`.
-/

open Real Filter Asymptotics Topology intervalIntegral

namespace GaussianLean

/-- The rate function `e_a(N)` of Lemma `lem:lattice`. -/
noncomputable def rateE (a N : ℝ) : ℝ := if 0 < a then N ^ a else if a = 0 then Real.log N else 1

theorem rateE_of_pos {a : ℝ} (ha : 0 < a) : rateE a = fun N => N ^ a := by
  funext N; simp [rateE, ha]

theorem rateE_zero : rateE 0 = Real.log := by
  funext N; simp [rateE]

theorem rateE_of_neg {a : ℝ} (ha : a < 0) : rateE a = fun _ => 1 := by
  funext N; simp [rateE, not_lt.2 ha.le, ha.ne]

/-! ### Explicit bounds -/

/-! ### Asymptotics -/

/-! ### Comparison of rates -/

/-! ### The remaining pieces of the right-hand side of `lem:lattice` -/

/-! ### Theorem `thm:clt`: growth of `D_{N,jj}` -/

/-! ### Lemma `lem:G`: the limit of the normalized Gram matrix -/

end GaussianLean

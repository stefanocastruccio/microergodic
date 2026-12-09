import Mathlib
import GaussianLean.Lattice.PSeries
import GaussianLean.Lattice.AliasedPowerSums

/-!
# The limit objects of Theorem `thm:grid`(a): `κ_χ`, the aliased direction functions `g_j`, and `G_c`
(paper: Section `sec:grid`, display defining `Ψ_i`, `g_j` and `(G_c)_{ij}`; Section `sec:clt` for `κ_χ`)

* `kappaChi χ L = L^d ∫χ⁴ / (∫χ²)²` (`= ∑_m |ρ_χ(m)|²`);
* `aliasSum e s u = ∑_{p ≠ 0} e((u + 2πp)/|u + 2πp|) |u + 2πp|^{-s}` (the paper's `Ψ_i` with `s = 2β + γ_i`);
* `gDir e β γ j u = (e_j(u/|u|) + |u|^{2β+γ_j} Ψ_j(u)) / (e_0(u/|u|) + |u|^{2β} Ψ_0(u))`;
* `gridGc e β γ c`: for `γ_i, γ_j < d/2` the normalized Gram matrix of `|u|^{-γ_j} g_j(u)` in
  `L²({|u| ≤ cπ})`, and `(G_c)_{iJ} = 1{i = J}` when `γ_J = d/2`.

`aliasSum` is general and lives in `GaussianLean/Lattice/AliasedPowerSums.lean`.
-/

open MeasureTheory GaussianLean
open scoped Real

namespace Microergodic

variable {d : ℕ}

/-- `κ_χ = L^d ∫χ⁴ / (∫χ²)²`. -/
noncomputable def kappaChi (χ : Freq d → ℝ) (L : ℝ) : ℝ :=
  L ^ d * (∫ x, χ x ^ 4) / (∫ x, χ x ^ 2) ^ 2

theorem kappaChi_nonneg (χ : Freq d → ℝ) {L : ℝ} (hL : 0 ≤ L) : 0 ≤ kappaChi χ L := by
  unfold kappaChi
  have h4 : 0 ≤ ∫ x, χ x ^ 4 := integral_nonneg fun x => by positivity
  positivity

/-- `g_j(u) = (e_j(u/|u|) + |u|^{2β+γ_j} Ψ_j(u)) / (e_0(u/|u|) + |u|^{2β} Ψ_0(u))`. -/
noncomputable def gDir {J : ℕ} (e : Fin (J + 1) → Freq d → ℝ) (β : ℝ) (γ : Fin (J + 1) → ℝ)
    (j : Fin (J + 1)) (u : Freq d) : ℝ :=
  (e j (‖u‖⁻¹ • u) + ‖u‖ ^ (2 * β + γ j) * aliasSum (e j) (2 * β + γ j) u) /
    (e 0 (‖u‖⁻¹ • u) + ‖u‖ ^ (2 * β) * aliasSum (e 0) (2 * β) u)

/-- The limit matrix `G_c` of Theorem `thm:grid`(a). -/
noncomputable def gridGc {J : ℕ} (e : Fin (J + 1) → Freq d → ℝ) (β : ℝ) (γ : Fin (J + 1) → ℝ) (c : ℝ) :
    Matrix (Fin (J + 1)) (Fin (J + 1)) ℝ := fun i j =>
  if γ i = d / 2 ∨ γ j = d / 2 then (if i = j then 1 else 0) else
    (∫ u in Metric.closedBall (0 : Freq d) (c * π),
        ‖u‖ ^ (-(γ i + γ j)) * gDir e β γ i u * gDir e β γ j u) /
      Real.sqrt ((∫ u in Metric.closedBall (0 : Freq d) (c * π), ‖u‖ ^ (-(2 * γ i)) * gDir e β γ i u ^ 2) *
        (∫ u in Metric.closedBall (0 : Freq d) (c * π), ‖u‖ ^ (-(2 * γ j)) * gDir e β γ j u ^ 2))

end Microergodic

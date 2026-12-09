import Mathlib
import Microergodic.Theorem3.SecondaryClaims
import Microergodic.Theorem3.BoundaryLogConstant

/-!
# Theorem `thm:clt`, the display for `D_{N,jj}`, with exact constants for any direction functions
(paper: Theorem `thm:clt`; Lemma `lem:G`)

Model-level forms (under `ContModelPaper` + `AssC2`, cutoff `R_N`) of the polar-coordinate limits
`diag_scaled_tendsto_polar` (`Theorem3.PolarG`) and `ContGramSetup.diag_boundary_tendsto_polar` (`Theorem3.BoundaryLogConstant`):
* `ContModelPaper.gramDiag_scaled_tendsto_polar`: `R_N^{-(d-2γ_j)} D_{N,jj} → ½(L/2π)^d‖ẽ_j‖²_σ/(d-2γ_j)`, `γ_j < d/2`;
* `ContModelPaper.gramDiag_boundary_tendsto_polar`: `D_{N,jj}/log R_N → ½(L/2π)^d‖ẽ_j‖²_σ`, `γ_j = d/2`.
Here `‖ẽ_j‖²_σ = sphInt (dirC e j)²` (surface measure on `S^{d-1}`); no isotropy assumption.
-/

open MeasureTheory Filter GaussianLean
open scoped Real Topology

namespace Microergodic

variable {d J : ℕ}

namespace ContModelPaper

variable {D : ContDesign d J} {f : Freq d → ℝ} {μ : Fin (J + 1) → ℝ} {e : Fin (J + 1) → Freq d → ℝ}
  {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR : ℝ} (M : ContModelPaper D f μ e β γ γR) (H : AssC2 D.b e β γ γR)
include M H

/-- **Theorem `thm:clt`, `D_{N,jj}`, `γ_j < d/2`**: `R_N^{-(d-2γ_j)} D_{N,jj} → ½(L/2π)^d‖ẽ_j‖²_σ/(d-2γ_j)`. -/
theorem gramDiag_scaled_tendsto_polar {j : Fin (J + 1)} (hj : γ j < d / 2) :
    Tendsto (fun N => (D.R N)⁻¹ ^ ((d : ℝ) - 2 * γ j) * gramDiag (D.K N) D.a j) atTop
      (𝓝 ((D.L / (2 * π)) ^ d * sphInt (fun y => dirC e j y * dirC e j y) / (d - 2 * γ j) / 2)) :=
  diag_scaled_tendsto_polar (M.gramSetup' H) hj

/-- **Theorem `thm:clt`, `D_{N,jj}`, boundary `γ_j = d/2`**: `D_{N,jj}/log R_N → ½(L/2π)^d‖ẽ_j‖²_σ`. -/
theorem gramDiag_boundary_tendsto_polar {j : Fin (J + 1)} (hj : γ j = d / 2) :
    Tendsto (fun N => gramDiag (D.K N) D.a j / Real.log (D.R N)) atTop
      (𝓝 ((D.L / (2 * π)) ^ d * sphInt (fun y => dirC e j y * dirC e j y) / 2)) :=
  (M.gramSetup' H).diag_boundary_tendsto_polar hj

end ContModelPaper

end Microergodic

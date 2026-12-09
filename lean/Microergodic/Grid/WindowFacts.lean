import Mathlib
import Microergodic.Grid.B0Lower
import GaussianLean.Tapers.WindowRiemann

/-!
# The window facts hold for the paper's model (`GridModelPaper.gridWindowFacts`)
(paper: Section `app:grid`, Lemma `lem:disctaper` and items 1–2 of "Uniform versions")

`window_decay` is `GridDesignPaper.window_decay` (summation by parts), and `B0_lower` follows
(`B0_lower_of_mass`) from the uniform lower bound on the window mass, `windowMass_lower` (Riemann sums
`T_h → χ̌`, `χ̌ ≢ 0` by Fourier inversion, `χ ≢ 0` by `chi_hit`).
-/

open MeasureTheory Filter GaussianLean
open scoped Real Topology

namespace Microergodic

variable {d J : ℕ}

namespace GridModelPaper

variable {D : GridDesign d J} {f : Freq d → ℝ} {μ : Fin (J + 1) → ℝ} {e : Fin (J + 1) → Freq d → ℝ}
  {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR : ℝ} (M : GridModelPaper D f μ e β γ γR)
include M

/-- **The window mass is bounded below**, uniformly for small `h`. -/
theorem window_mass : ∃ c > 0, ∀ᶠ N in atTop, c ≤ D.windowMass β N := by
  have hne : ∃ x, D.χ x ≠ 0 := by
    obtain ⟨m, hm⟩ := M.design.chi_hit 0; exact ⟨_, hm⟩
  obtain ⟨c, hc, h₀, hh₀, hb⟩ := windowMass_lower M.design.chi_smooth M.design.chi_compact hne M.two_beta
  refine ⟨c, hc, ?_⟩
  filter_upwards [M.design.h_tendsto.eventually (ge_mem_nhds hh₀)] with N hN
  have e : D.windowMass β N = ∫ η, (1 + ‖η‖) ^ (-(2 * β)) * ‖latticeFT D.χ (D.h N) η‖ ^ 2 := by
    unfold GridDesign.windowMass
    simp_rw [GridDesign.T_eq_latticeFT M.design N]
  rw [e]
  exact hb (D.h N) (M.design.h_pos N) hN

/-- **`GridWindowFacts` hold for the paper's model.** -/
theorem gridWindowFacts : GridWindowFacts D β := M.windowFacts M.window_mass

end GridModelPaper

end Microergodic

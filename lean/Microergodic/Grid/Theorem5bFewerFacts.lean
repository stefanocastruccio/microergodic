import Mathlib
import Microergodic.Grid.LogVarSecondOrder

/-!
# Theorem `thm:grid`(b) with fewer hypotheses
(paper: Theorem `thm:grid`(b); Section `app:gridbeta`)

Compared with `thm_grid_b_W` (`Grid.Theorem5bLemmaFacts`):

* `GridOneStepCoreM` (steps (b)–(d) of Proposition `prop:onestep` on the grid) is proved
  (`GridModelD.oneStepCoreM`, `Grid.OneStepFacts`);
* the field `mean` of `GridPilotFacts` is proved from the deterministic expansion `GridLogVarRatio`
  (`GridModelD.gridPilotMean`, `Grid.PilotMean`), and `GridLogVarRatio` is proved for `0 < m ≤ min(1, γ_{J+1},
  γ_j (j ≥ 1))` (`GridModelD.gridLogVarRatio`, `Grid.LogVarSecondOrder`).

Main results:
-/

open MeasureTheory ProbabilityTheory Filter Matrix GaussianLean Finset Metric Asymptotics
open scoped Real Topology ENNReal

namespace Microergodic

set_option linter.unusedSectionVars false

variable {d J : ℕ}

/-- The field `arcones` of `GridPilotFacts` (Arcones' inequality for the gridded log-periodogram). -/
def GridArcones (D : GridDesign d J) (f : Freq d → ℝ) : Prop :=
  ∃ C, ∀ N, ∀ k ∈ D.K N, ∀ l ∈ D.K N,
    |cov[D.logXE N k, D.logXE N l; multivariateGaussian 0 (D.S f N)]| ≤
      C * (Real.sqrt (rSq (D.S f N) (D.w N) k l) + Real.sqrt (pSq (D.S f N) (D.w N) k l)) ^ 2

namespace GridModelD

variable {D : GridDesign d J} {f : Freq d → ℝ} {μ : Fin (J + 1) → ℝ} {bF eF ℓ : ℝ → Fin (J + 1) → Freq d → ℝ}
  {𝓑 : Set ℝ} {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR : ℝ} (M : GridModelD D f μ bF eF ℓ 𝓑 β γ γR)
include M

end GridModelD

lemma window_eta {d : ℕ} {β m η : ℝ} (hd : (0 : ℝ) ≤ d) (hβ : 0 < β)
    (hw : (d : ℝ) / (8 * β) < η ∧ η < min (1 / 2) (1 - d / (4 * m))) : 0 < η ∧ η < 1 := by
  refine ⟨lt_of_le_of_lt (by positivity) hw.1, lt_of_lt_of_le hw.2 ((min_le_left _ _).trans (by norm_num))⟩

end Microergodic

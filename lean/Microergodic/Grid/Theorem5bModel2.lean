import Mathlib
import Microergodic.Grid.PilotFacts
import Microergodic.Theorem4.MeasOffB

/-!
# Theorem `thm:grid`(b) from the model, `GridLambdaFacts` and `MeasOffB`
(paper: Theorem `thm:grid`(b); Section `app:gridbeta`)

Compared with `thm_grid_b_X3` (`Grid.Theorem5bFewerFacts`):

* `GridArcones` is **proved** from the model (`GridModelD.gridArcones`, `Grid.Arcones`: uniform non-degeneracy
  `|Π^h_{kk}| ≤ (1-θ)v^h_k` for small `h`, Arcones' inequality, finitely many remaining `N`);
* `GridLogVarRatio` is **proved** for `0 < m ≤ min(2, γ_{J+1}, γ_j (j ≥ 1))`, the paper's `m = min(γ₁, 2)`
  (`GridModelD.gridLogVarRatio2`, `Grid.LogVarSecondOrder`: second-order smoothing of the gridded variance), and the field `mean`
  no longer needs `m ≤ d` (`gridPilotMean2`, `Grid.PilotFacts`);
* the measurability of `β' ↦ B^h_j(k; β')` is **proved** on `𝓑` from Assumption `ass:D`, and is narrowed to the
  joint measurability of `(β', ω) ↦ b_j(ω; β')` on `𝓑ᶜ × ℝ^d` (`MeasOffB`, `Theorem4.MeasOffB`), about which Assumption `ass:D`
  says nothing.

Main result: `thm_grid_b_Y`. The remaining hypothesis is Lemma `lem:gridlambda` (`GridLambdaFacts`).
-/

open MeasureTheory ProbabilityTheory Filter Matrix GaussianLean
open scoped Real Topology

namespace Microergodic

variable {d J : ℕ}

/-- **Theorem `thm:grid`(b)** from the model `GridModelD`, Lemma `lem:gridlambda` (`GridLambdaFacts`) and the
measurability of the basis family off the parameter set (`MeasOffB`), for `0 < m ≤ min(2, γ_{J+1}, γ_j (j ≥ 1))`
(the paper's `m = min(γ₁, 2)`) and `d/(8β) < η < min{1/2, 1 - d/(4m)}`: `G_{e,c} ≻ 0` and
`D^{e1/2}_N(μ̂^c_0 - μ_0, μ̂_1 - μ_1, …, μ̂_J - μ_J, β̂ - β) ⇒ N(0, μ₀²κ_χG_{e,c}⁻¹)`. -/
theorem thm_grid_b_Y (D : GridDesign d J) (f : Freq d → ℝ) (μ : Fin (J + 1) → ℝ)
    (bF eF ℓ : ℝ → Fin (J + 1) → Freq d → ℝ) (𝓑 : Set ℝ) (β : ℝ) (γ : Fin (J + 1) → ℝ) (γR : ℝ)
    (M : GridModelD D f μ bF eF ℓ 𝓑 β γ γR) {m η : ℝ} (hm : 0 < m) (hm2 : m ≤ 2) (hmR : m ≤ γR)
    (hmj : ∀ j, j ≠ 0 → m ≤ γ j)
    (hw : (d : ℝ) / (8 * β) < η ∧ η < min (1 / 2) (1 - d / (4 * m)))
    (Λ : GridLambdaFacts D bF (eF β 0) (ℓ β 0) β μ) (hoff : MeasOffB bF 𝓑)
    {Ω : ℕ → Type*} {mΩ : ∀ N, MeasurableSpace (Ω N)} {P : (N : ℕ) → Measure (Ω N)}
    [∀ N, IsProbabilityMeasure (P N)]
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    (ξ : (N : ℕ) → Ω N → EuclideanSpace ℝ (Fin (D.n N)))
    (hξ : ∀ N, HasLaw (ξ N) (multivariateGaussian 0 (D.S f N)) (P N))
    {Y : Ω' → EuclideanSpace ℝ (Fin (J + 2))}
    (hY : HasLaw Y (multivariateGaussian 0
      ((μ 0 ^ 2 * kappaChi D.χ D.L) • (gridGe (eF β) β γ (ℓ β 0) D.c)⁻¹)) P') :
    (gridGe (eF β) β γ (ℓ β 0) D.c).PosDef ∧
    TendstoInDistribution
      (fun N ω => Matrix.toEuclideanCLM (𝕜 := ℝ) (sqrtD (D.K N) (D.aE (D.lamC bF β μ) N))
        (WithLp.toLp 2 (D.errE bF (D.pilotRatio η) β μ N (ξ N ω).ofLp)))
      atTop Y P P' := by
  obtain ⟨hη0, hη1⟩ := window_eta (Nat.cast_nonneg d) M.beta_pos hw
  exact thm_grid_b_X D f μ bF eF ℓ 𝓑 β γ γR M hm hw Λ (M.gridPilotFactsY hη0 hη1 hm hm2 hmR hmj)
    (M.measurable_Bb hoff) ξ hξ hY

end Microergodic

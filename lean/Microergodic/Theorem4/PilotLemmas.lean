import Mathlib
import Microergodic.Theorem4.StepsCD
import Microergodic.Theorem4.Arcones
import Microergodic.Theorem4.LogVarExpansion

/-!
# Lemmas `lem:pilot` and `lem:ratiopilot` without hypotheses, and Theorem `thm:unknownbeta`
(paper: Lemmas `lem:pilot`, `lem:ratiopilot` and their proofs; Theorem `thm:unknownbeta`)

Under `ContModelD` (Assumptions `ass:A`–`ass:D`, compatible basis) and a rate exponent `m` with
`d/4 < m ≤ min(2, γ_{J+1}, γ_j (j ≥ 1))` (the paper's `min(γ₁, 2) > d/4`, `γ₁` read as `γ_{J+1}` if `J = 0`):

* `ContModelD.ratioPilotCoreL`: **`RatioPilotCoreL D f β m`** — `arcones` is `ContModelPaper.arconesBound`
  (`Theorem4.Arcones`: Arcones' inequality via a Laplace-transform argument, `GaussianLean/Moments/ArconesLogCov`, `GaussianLean/Moments/ArconesPair`, with the
  uniform non-degeneracy `|Π_{kk}| ≤ (1-θ)v_k` of `Theorem4.Nondegeneracy`), and `logVar` is `ContModelPaper.logVarRatio`
  (`Theorem4.LogVarExpansion`: Lemma `lem:smooth` with rate for `B₀` and the jet expansion of `b₀`);
* `ContModelD.pilotCoreL`: **`PilotCoreL D f β m`** in the isotropic case (`e₀(·; β)` constant on the sphere),
  `logVar` being `ContModelPaper.logVarExpansion`;
* `thm_unknownbeta_Q`, `thm_unknownbeta_Q_ratio`: **Theorem `thm:unknownbeta`** for the two pilots, whose only
  remaining hypothesis is `ExtRegressorCoreD` (step (e) of Proposition `prop:onestep` on `λ_N`: `grad`,
  `normGram_tendsto`, `posDef`).
-/

open MeasureTheory ProbabilityTheory Filter Matrix GaussianLean Finset Metric
open scoped Real Topology

namespace Microergodic

set_option linter.unusedSectionVars false

variable {d J : ℕ}

namespace ContModelD

variable {D : ContDesign d J} {f : Freq d → ℝ} {μ : Fin (J + 1) → ℝ} {bF eF ℓ : ℝ → Fin (J + 1) → Freq d → ℝ}
  {𝓑 : Set ℝ} {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR : ℝ} (M : ContModelD D f μ bF eF ℓ 𝓑 β γ γR)
include M

variable [IsFiniteMeasure (spectralMeasure volume f)]

/-- **Lemma `lem:ratiopilot` without hypotheses**: `RatioPilotCoreL D f β m`. -/
theorem ratioPilotCoreL {m : ℝ} (hm0 : 0 < m) (hm2 : m ≤ 2) (hmR : m ≤ γR) (hmj : ∀ j, j ≠ 0 → m ≤ γ j) :
    RatioPilotCoreL D f β m where
  arcones := M.model.arconesBound
  logVar := M.model.logVarRatio M.assC2 hm0 hm2 hmR hmj
/-- **Lemma `lem:pilot` without hypotheses** (isotropic case: `e₀(·; β)` constant on the sphere):
`PilotCoreL D f β m`. -/
theorem pilotCoreL (hiso : ∃ c₀, ∀ y ∈ sphere (0 : Freq d) 1, eF β 0 y = c₀) {m : ℝ} (hm0 : 0 < m)
    (hm2 : m ≤ 2) (hmR : m ≤ γR) (hmj : ∀ j, j ≠ 0 → m ≤ γ j) : PilotCoreL D f β m where
  arcones := M.model.arconesBound
  logVar := M.model.logVarExpansion M.assC2 hiso hm0 hm2 hmR hmj
end ContModelD

/-- **Theorem `thm:unknownbeta`, log-periodogram pilot (isotropic case)**, under `ContModelD`, `e₀` constant on the
sphere, `d/4 < m ≤ min(2, γ_{J+1}, γ_j (j ≥ 1))`, measurable `β' ↦ B_j(k; β')`, and the remaining hypothesis
`ExtRegressorCoreD` (step (e) on `λ_N`). -/
theorem thm_unknownbeta_Q (D : ContDesign d J) (f : Freq d → ℝ) (μ : Fin (J + 1) → ℝ)
    (bF eF ℓ : ℝ → Fin (J + 1) → Freq d → ℝ) (𝓑 : Set ℝ) (β : ℝ) (γ : Fin (J + 1) → ℝ) (γR : ℝ)
    (M : ContModelD D f μ bF eF ℓ 𝓑 β γ γR) (hB : ∀ j k, Measurable fun b => D.Bb bF b j k)
    (hiso : ∃ c₀, ∀ y ∈ sphere (0 : Freq d) 1, eF β 0 y = c₀)
    {m : ℝ} (hm : (d : ℝ) / 4 < m) (hm2 : m ≤ 2) (hmR : m ≤ γR) (hmj : ∀ j, j ≠ 0 → m ≤ γ j)
    (Ge : Matrix (Fin (J + 2)) (Fin (J + 2)) ℝ) (X : ExtRegressorCoreD D (D.lamC bF β μ) Ge)
    [IsFiniteMeasure (spectralMeasure volume f)]
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Y : Ω' → EuclideanSpace ℝ (Fin (J + 2))}
    (hY : HasLaw Y (multivariateGaussian 0 ((μ 0 ^ 2 * D.kappa) • Ge⁻¹)) P') :
    Ge.PosDef ∧
    TendstoInDistribution
      (fun N ω => Matrix.toEuclideanCLM (𝕜 := ℝ) (sqrtD (D.K N) (D.aE (D.lamC bF β μ) N))
        (WithLp.toLp 2 (D.errE bF (spectralMeasure volume f) (D.pilotLP (spectralMeasure volume f)) β μ N ω)))
      atTop Y (fun _ => gaussianField (spectralMeasure volume f)) P' := by
  have hm0 : 0 < m := lt_of_le_of_lt (by positivity) hm
  exact thm_unknownbeta_P D f μ bF eF ℓ 𝓑 β γ γR M hB Ge X hm0.le hm
    (M.pilotCoreL hiso hm0 hm2 hmR hmj) hY
/-- **Theorem `thm:unknownbeta`, ratio pilot** (any direction dependence), under `ContModelD`,
`d/4 < m ≤ min(2, γ_{J+1}, γ_j (j ≥ 1))`, measurable `β' ↦ B_j(k; β')`, and the remaining hypothesis
`ExtRegressorCoreD`. -/
theorem thm_unknownbeta_Q_ratio (D : ContDesign d J) (f : Freq d → ℝ) (μ : Fin (J + 1) → ℝ)
    (bF eF ℓ : ℝ → Fin (J + 1) → Freq d → ℝ) (𝓑 : Set ℝ) (β : ℝ) (γ : Fin (J + 1) → ℝ) (γR : ℝ)
    (M : ContModelD D f μ bF eF ℓ 𝓑 β γ γR) (hB : ∀ j k, Measurable fun b => D.Bb bF b j k)
    {m : ℝ} (hm : (d : ℝ) / 4 < m) (hm2 : m ≤ 2) (hmR : m ≤ γR) (hmj : ∀ j, j ≠ 0 → m ≤ γ j)
    (Ge : Matrix (Fin (J + 2)) (Fin (J + 2)) ℝ) (X : ExtRegressorCoreD D (D.lamC bF β μ) Ge)
    [IsFiniteMeasure (spectralMeasure volume f)]
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Y : Ω' → EuclideanSpace ℝ (Fin (J + 2))}
    (hY : HasLaw Y (multivariateGaussian 0 ((μ 0 ^ 2 * D.kappa) • Ge⁻¹)) P') :
    Ge.PosDef ∧
    TendstoInDistribution
      (fun N ω => Matrix.toEuclideanCLM (𝕜 := ℝ) (sqrtD (D.K N) (D.aE (D.lamC bF β μ) N))
        (WithLp.toLp 2 (D.errE bF (spectralMeasure volume f) (D.pilotRatio (spectralMeasure volume f)) β μ N ω)))
      atTop Y (fun _ => gaussianField (spectralMeasure volume f)) P' := by
  have hm0 : 0 < m := lt_of_le_of_lt (by positivity) hm
  exact thm_unknownbeta_P_ratio D f μ bF eF ℓ 𝓑 β γ γR M hB Ge X hm0.le hm
    (M.ratioPilotCoreL hm0 hm2 hmR hmj) hY
end Microergodic

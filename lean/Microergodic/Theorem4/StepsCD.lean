import Mathlib
import Microergodic.Theorem4.StepsCDFluctuation

/-!
# Proposition `prop:onestep`, steps (c)–(d): `OneStepLinReduction` proved, and Theorem `thm:unknownbeta`
(paper: proof of Proposition `prop:onestep`, (c) "Quadratic remainders", (d) "Random regressors")

Under `ContModelD` (Assumptions `ass:A`–`ass:D`, compatible basis) and the facts of step (e) on `λ_N`
(`ExtRegressorCoreD`, for `G_N → G_e`), the pilot rate `β̃ - β = o_P(N^{-d/4}(log N)^{-3/2})` gives
`OneStepLinFacts` (`ContModelD.oneStepLinFacts`):

* `gram` (`ContModelD.lin_gram`, `Theorem4.StepsCDGram`): `Ĝ → G_e` in probability;
* `fluct` (`ContModelD.lin_fluct`, `Theorem4.StepsCDFluctuation`): the random regressors and `ψ_k(β̃)`;
* `quad` (`ContModelD.lin_quad`, `Theorem4.StepsCDGram`): the Taylor remainders `q_k`.

Hence `OneStepLinReduction` holds (`ContModelD.oneStepLinReduction`) and Theorem `thm:unknownbeta` holds without a
hypothesis of Proposition `prop:onestep` (`thm_unknownbeta_P`, `thm_unknownbeta_P_ratio`).
-/

open MeasureTheory ProbabilityTheory Filter Matrix GaussianLean Finset
open scoped Real Topology

namespace Microergodic

set_option linter.unusedSectionVars false

variable {d J : ℕ}

namespace ContModelD

variable {D : ContDesign d J} {f : Freq d → ℝ} {μ : Fin (J + 1) → ℝ} {bF eF ℓ : ℝ → Fin (J + 1) → Freq d → ℝ}
  {𝓑 : Set ℝ} {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR : ℝ} (M : ContModelD D f μ bF eF ℓ 𝓑 β γ γR)
include M

variable [IsFiniteMeasure (spectralMeasure volume f)]

/-- **Steps (c)–(d) of Proposition `prop:onestep`**: `OneStepLinFacts` from the pilot rate. -/
theorem oneStepLinFacts {Ge : Matrix (Fin (J + 2)) (Fin (J + 2)) ℝ} (X : ExtRegressorCoreD D (D.lamC bF β μ) Ge)
    {βt : ℕ → (Freq d → ℝ) → ℝ}
    (hpil : IsLittleOP (fun _ => gaussianField (spectralMeasure volume f)) atTop (fun N ω => βt N ω - β)
      (fun N => pilotRate d (D.R N))) : OneStepLinFacts D f bF βt β μ Ge := by
  obtain ⟨S⟩ := M.os_setup hpil
  exact ⟨M.lin_gram S X.normGram_tendsto, M.lin_fluct S, M.lin_quad S⟩
/-- **`OneStepLinReduction` holds** under `ContModelD` and `ExtRegressorCoreD`, for any pilot. -/
theorem oneStepLinReduction {Ge : Matrix (Fin (J + 2)) (Fin (J + 2)) ℝ}
    (X : ExtRegressorCoreD D (D.lamC bF β μ) Ge) (βt : ℕ → (Freq d → ℝ) → ℝ) :
    OneStepLinReduction D f bF βt β μ Ge := fun hpil => M.oneStepLinFacts X hpil
end ContModelD

/-- **Theorem `thm:unknownbeta`, log-periodogram pilot**, under `ContModelD` with the hypotheses
`ExtRegressorCoreD` (step (e) on `λ_N`) and `PilotCoreL` (Lemma `lem:pilot`); no hypothesis of Proposition
`prop:onestep` remains. -/
theorem thm_unknownbeta_P (D : ContDesign d J) (f : Freq d → ℝ) (μ : Fin (J + 1) → ℝ)
    (bF eF ℓ : ℝ → Fin (J + 1) → Freq d → ℝ) (𝓑 : Set ℝ) (β : ℝ) (γ : Fin (J + 1) → ℝ) (γR : ℝ)
    (M : ContModelD D f μ bF eF ℓ 𝓑 β γ γR) (hB : ∀ j k, Measurable fun b => D.Bb bF b j k)
    (Ge : Matrix (Fin (J + 2)) (Fin (J + 2)) ℝ) (X : ExtRegressorCoreD D (D.lamC bF β μ) Ge)
    [IsFiniteMeasure (spectralMeasure volume f)] {m : ℝ} (hm0 : 0 ≤ m) (hm : (d : ℝ) / 4 < m)
    (Fp : PilotCoreL D f β m)
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Y : Ω' → EuclideanSpace ℝ (Fin (J + 2))}
    (hY : HasLaw Y (multivariateGaussian 0 ((μ 0 ^ 2 * D.kappa) • Ge⁻¹)) P') :
    Ge.PosDef ∧
    TendstoInDistribution
      (fun N ω => Matrix.toEuclideanCLM (𝕜 := ℝ) (sqrtD (D.K N) (D.aE (D.lamC bF β μ) N))
        (WithLp.toLp 2 (D.errE bF (spectralMeasure volume f) (D.pilotLP (spectralMeasure volume f)) β μ N ω)))
      atTop Y (fun _ => gaussianField (spectralMeasure volume f)) P' :=
  thm_unknownbeta_O D f μ bF eF ℓ 𝓑 β γ γR M hB Ge X hm0 hm Fp
    (M.oneStepLinReduction X (D.pilotLP (spectralMeasure volume f))) hY
/-- **Theorem `thm:unknownbeta`, ratio pilot**, under `ContModelD` with `ExtRegressorCoreD` and `RatioPilotCoreL`;
no hypothesis of Proposition `prop:onestep` remains. -/
theorem thm_unknownbeta_P_ratio (D : ContDesign d J) (f : Freq d → ℝ) (μ : Fin (J + 1) → ℝ)
    (bF eF ℓ : ℝ → Fin (J + 1) → Freq d → ℝ) (𝓑 : Set ℝ) (β : ℝ) (γ : Fin (J + 1) → ℝ) (γR : ℝ)
    (M : ContModelD D f μ bF eF ℓ 𝓑 β γ γR) (hB : ∀ j k, Measurable fun b => D.Bb bF b j k)
    (Ge : Matrix (Fin (J + 2)) (Fin (J + 2)) ℝ) (X : ExtRegressorCoreD D (D.lamC bF β μ) Ge)
    [IsFiniteMeasure (spectralMeasure volume f)] {m : ℝ} (hm0 : 0 ≤ m) (hm : (d : ℝ) / 4 < m)
    (Fp : RatioPilotCoreL D f β m)
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Y : Ω' → EuclideanSpace ℝ (Fin (J + 2))}
    (hY : HasLaw Y (multivariateGaussian 0 ((μ 0 ^ 2 * D.kappa) • Ge⁻¹)) P') :
    Ge.PosDef ∧
    TendstoInDistribution
      (fun N ω => Matrix.toEuclideanCLM (𝕜 := ℝ) (sqrtD (D.K N) (D.aE (D.lamC bF β μ) N))
        (WithLp.toLp 2 (D.errE bF (spectralMeasure volume f) (D.pilotRatio (spectralMeasure volume f)) β μ N ω)))
      atTop Y (fun _ => gaussianField (spectralMeasure volume f)) P' :=
  thm_unknownbeta_O_ratio D f μ bF eF ℓ 𝓑 β γ γR M hB Ge X hm0 hm Fp
    (M.oneStepLinReduction X (D.pilotRatio (spectralMeasure volume f))) hY
end Microergodic

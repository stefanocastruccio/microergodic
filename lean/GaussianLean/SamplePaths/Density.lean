import Mathlib
import GaussianLean.SamplePaths.CoeffIsserlis

/-!
# The coefficient covariances for a spectral density (sample-path layer, part 6)

The paper's model (Section 2) has covariance `K(x) = ∫ e^{i ω·x} f(ω) dω` with an even, nonnegative, integrable
spectral density `f`. In the Lean model this is `μ = spectralMeasure ρ f = f(ω) dρ(ω)` (`ρ = volume`, Lebesgue
measure on `ℝ^d`), and `spectralCov μ x = ∫ f(ω) cos⟪ω, x⟫ dω = ∫ e^{i⟪ω,x⟫} f(ω) dω`
(`spectralCov_spectralMeasure`, `integral_cexp_mul_density` of `GaussianFields.Kernel`). The field is then
`gaussianField (spectralMeasure ρ f)`. With `χ̂(ξ) = ∫ χ(t) e^{-i⟪ξ,t⟫} dt` and
`X_k = ∫ χ(t) e^{-i⟪k,t⟫} Y(t) dt`:

* `covCoeff_density`: `Σ_{kℓ} = E[X_k conj X_ℓ] = ∫ f(ω) χ̂(k - ω) conj χ̂(ℓ - ω) dω`;
* `pcovCoeff_density`: `Π_{kℓ} = E[X_k X_ℓ] = ∫ f(ω) χ̂(k - ω) χ̂(ℓ + ω) dω`;
* `meanSq_fourierCoeff_density`: `v_k = E|X_k|² = ∫ f(ω) |χ̂(ω - k)|² dω` (the paper's formula, Section 3.1);
* `covariance_normSq_fourierCoeff_density`: `Cov(|X_k|², |X_ℓ|²) = |Σ_{kℓ}|² + |Π_{kℓ}|²`.

The paper's `X̃_k` convention (proofs, Step 2) uses `∫ f χ̂(ω - k) conj χ̂(ω - ℓ)` and `∫ f χ̂(ω - k) χ̂(-ω - ℓ)`,
the complex conjugates of `Σ_{kℓ}`, `Π_{kℓ}` (`conj_covCoeff_eq`, `conj_pcovCoeff_eq`); the moduli agree.
-/

open MeasureTheory ProbabilityTheory Complex
open scoped InnerProductSpace ComplexConjugate

set_option linter.unusedSectionVars false

namespace GaussianLean

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [DecidableEq E] [SecondCountableTopology E] {ρ : Measure E} [ρ.IsNegInvariant] {f : E → ℝ}

/-- An even density gives a symmetric spectral measure. -/
theorem map_neg_spectralMeasure (heven : ∀ ω, f (-ω) = f ω) :
    (spectralMeasure ρ f).map Neg.neg = spectralMeasure ρ f := by
  ext s hs
  rw [Measure.map_apply continuous_neg.measurable hs, spectralMeasure,
    withDensity_apply _ hs, withDensity_apply _ (continuous_neg.measurable hs),
    ← lintegral_indicator hs, ← lintegral_indicator (continuous_neg.measurable hs),
    ← lintegral_neg_eq_self]
  congr 1; ext ω
  simp only [Set.indicator, heven]
  split_ifs with h1 h2 h2 <;> simp_all

variable (hf : Integrable f ρ) (hf0 : ∀ ω, 0 ≤ f ω) (heven : ∀ ω, f (-ω) = f ω)
  {ν : Measure E} [SFinite ν] {χ : E → ℝ} (hχ : Integrable χ ν)
include hf hf0 heven hχ

/-- `Σ_{kℓ} = ∫ f(ω) χ̂(k - ω) conj χ̂(ℓ - ω) dω`. -/
theorem covCoeff_density (k ℓ : E) :
    haveI := isFiniteMeasure_spectralMeasure ρ hf
    ∫ ω, fourierCoeff (spectralMeasure ρ f) ν χ k ω * conj (fourierCoeff (spectralMeasure ρ f) ν χ ℓ ω)
        ∂(gaussianField (spectralMeasure ρ f)) =
      ∫ ω, (f ω : ℂ) * (taperFT ν χ (k - ω) * conj (taperFT ν χ (ℓ - ω))) ∂ρ := by
  have := isFiniteMeasure_spectralMeasure ρ hf
  rw [covCoeff_eq _ (map_neg_spectralMeasure heven) hχ, integral_spectralMeasure hf hf0]
  simp only [Complex.real_smul]

/-- `Π_{kℓ} = ∫ f(ω) χ̂(k - ω) χ̂(ℓ + ω) dω`. -/
theorem pcovCoeff_density (k ℓ : E) :
    haveI := isFiniteMeasure_spectralMeasure ρ hf
    ∫ ω, fourierCoeff (spectralMeasure ρ f) ν χ k ω * fourierCoeff (spectralMeasure ρ f) ν χ ℓ ω
        ∂(gaussianField (spectralMeasure ρ f)) =
      ∫ ω, (f ω : ℂ) * (taperFT ν χ (k - ω) * taperFT ν χ (ℓ + ω)) ∂ρ := by
  have := isFiniteMeasure_spectralMeasure ρ hf
  rw [pcovCoeff_eq _ (map_neg_spectralMeasure heven) hχ, integral_spectralMeasure hf hf0]
  simp only [Complex.real_smul]

/-- **The paper's mean formula** `v_k = E|X_k|² = ∫ f(ω) |χ̂(ω - k)|² dω`. -/
theorem meanSq_fourierCoeff_density (k : E) :
    haveI := isFiniteMeasure_spectralMeasure ρ hf
    ∫ ω, ‖fourierCoeff (spectralMeasure ρ f) ν χ k ω‖ ^ 2 ∂(gaussianField (spectralMeasure ρ f)) =
      ∫ ω, f ω * ‖taperFT ν χ (ω - k)‖ ^ 2 ∂ρ := by
  have := isFiniteMeasure_spectralMeasure ρ hf
  rw [integral_normSq_fourierCoeff _ ν (map_neg_spectralMeasure heven) hχ,
    integral_spectralMeasure hf hf0]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
  dsimp only
  rw [← neg_sub ω k, taperFT_neg, RCLike.norm_conj, smul_eq_mul]

/-- **Isserlis in the density form**: `Cov(|X_k|², |X_ℓ|²) = |Σ_{kℓ}|² + |Π_{kℓ}|²`. -/
theorem covariance_normSq_fourierCoeff_density (k ℓ : E) :
    haveI := isFiniteMeasure_spectralMeasure ρ hf
    cov[fun ω => ‖fourierCoeff (spectralMeasure ρ f) ν χ k ω‖ ^ 2,
        fun ω => ‖fourierCoeff (spectralMeasure ρ f) ν χ ℓ ω‖ ^ 2; gaussianField (spectralMeasure ρ f)] =
      ‖∫ ω, (f ω : ℂ) * (taperFT ν χ (k - ω) * conj (taperFT ν χ (ℓ - ω))) ∂ρ‖ ^ 2 +
        ‖∫ ω, (f ω : ℂ) * (taperFT ν χ (k - ω) * taperFT ν χ (ℓ + ω)) ∂ρ‖ ^ 2 := by
  have := isFiniteMeasure_spectralMeasure ρ hf
  rw [← covCoeff_density hf hf0 heven hχ, ← pcovCoeff_density hf hf0 heven hχ]
  exact covariance_normSq_fieldIntegralC _ ν (integrable_coeffWeight hχ k) (integrable_coeffWeight hχ ℓ)

end GaussianLean

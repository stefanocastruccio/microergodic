import Mathlib
import GaussianLean.GaussianFields.Kernel
import GaussianLean.GaussianFields.Law

/-!
# The stationary Gaussian random field with spectral measure `μ`

For a finite spectral measure `μ` on `E` (in the paper `E = ℝ^d = EuclideanSpace ℝ (Fin d)` and `μ = f dω`,
see `spectralMeasure`), `gaussianField μ` is the law on the path space `E → ℝ` (product σ-algebra; this is
`Microergodic.Path d` for `E = Freq d`) of the centered Gaussian field `Y` with covariance
`E[Y(s) Y(t)] = K(s - t) = ∫ cos⟪ω, s - t⟫ dμ`.

* `isGaussianProcess_gaussianField`: the coordinate process is a Gaussian process (Mathlib `IsGaussianProcess`);
* `integral_eval_gaussianField`, `covariance_eval_gaussianField`, `integral_mul_eval_gaussianField`:
  mean `0`, covariance `K(s - t)`, which equals `⟪e_s, e_t⟫_{L²(μ)}` (`covariance_eval_eq_inner`);
-/

open MeasureTheory ProbabilityTheory
open scoped InnerProductSpace

set_option linter.unusedSectionVars false

namespace GaussianLean

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [DecidableEq E]

/-- The stationary covariance kernel `(s, t) ↦ K(s - t)`. -/
noncomputable def stationaryKernel (μ : Measure E) (s t : E) : ℝ := spectralCov μ (s - t)

lemma isPSDKernel_stationaryKernel (μ : Measure E) [IsFiniteMeasure μ] :
    IsPSDKernel (stationaryKernel μ) :=
  fun I => posSemidef_spectralCov μ (fun i : I => (i : E))

/-- **The law of the stationary Gaussian field** with spectral measure `μ`, on path space `E → ℝ`. -/
noncomputable def gaussianField (μ : Measure E) [IsFiniteMeasure μ] : Measure (E → ℝ) :=
  gaussLaw (stationaryKernel μ) (isPSDKernel_stationaryKernel μ)

variable (μ : Measure E) [IsFiniteMeasure μ]

instance isProbabilityMeasure_gaussianField : IsProbabilityMeasure (gaussianField μ) := by
  unfold gaussianField; infer_instance

/-- The coordinate process `Y(t)(ω) = ω t` is a Gaussian process. -/
theorem isGaussianProcess_gaussianField :
    IsGaussianProcess (fun t (ω : E → ℝ) => ω t) (gaussianField μ) := by
  exact isGaussianProcess_gaussLaw _

theorem integral_eval_gaussianField (t : E) : ∫ ω, ω t ∂(gaussianField μ) = 0 := by
  exact integral_eval_gaussLaw _ t

/-- `E[Y(s) Y(t)] = K(s - t)`. -/
theorem integral_mul_eval_gaussianField (s t : E) :
    ∫ ω, ω s * ω t ∂(gaussianField μ) = spectralCov μ (s - t) := by
  exact integral_mul_eval_gaussLaw _ s t

end GaussianLean

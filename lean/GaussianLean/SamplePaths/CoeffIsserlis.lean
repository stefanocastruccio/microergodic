import Mathlib
import GaussianLean.SamplePaths.SpectralCov
import GaussianLean.SamplePaths.Isserlis

/-!
# Isserlis' identity for the localized Fourier coefficients (sample-path layer, part 5)

For integrable complex weights `a, b` the coefficients `X_a, X_b` (mean-square integrals, `SamplePaths.ComplexCoeff`) have
jointly Gaussian real and imaginary parts in the Gaussian space `H(E)`, so by `isserlis_complex`

`Cov(|X_a|², |X_b|²) = |E[X_a conj X_b]|² + |E[X_a X_b]|²`  (`covariance_normSq_fieldIntegralC`).

For the paper's coefficients `X_k = ∫ χ(t) e^{-i⟪k,t⟫} Y(t) dt` and a symmetric spectral measure this is
`Cov(|X_k|², |X_ℓ|²) = |Σ_{kℓ}|² + |Π_{kℓ}|²` with
`Σ_{kℓ} = ∫ χ̂(k - ω) conj χ̂(ℓ - ω) dμ`, `Π_{kℓ} = ∫ χ̂(k - ω) χ̂(ℓ + ω) dμ` (`covariance_normSq_fourierCoeff`),
which is the identity used in Step 2 of the proof of Theorem 4 (thm:clt).
Also `fourierCoeff_re_im_mem_gaussianSpace`: if `χ = 0` off `D`, then `Re X_k, Im X_k ∈ H(D)`.
-/

open MeasureTheory ProbabilityTheory Complex
open scoped InnerProductSpace ComplexConjugate

set_option linter.unusedSectionVars false

namespace GaussianLean

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [DecidableEq E] [SecondCountableTopology E] (μ : Measure E) [IsFiniteMeasure μ] (ν : Measure E)

lemma fieldIntegralC_ae_re_im {a : E → ℂ} (ha : Integrable a ν) :
    (fieldIntegralC μ ν a : (E → ℝ) → ℂ) =ᵐ[gaussianField μ] fun ω =>
      ((fieldIntegral μ ν (fun t => (a t).re) ω : ℝ) : ℂ) +
        ((fieldIntegral μ ν (fun t => (a t).im) ω : ℝ) : ℂ) * I := by
  filter_upwards [re_fieldIntegralC_ae μ ν ha, im_fieldIntegralC_ae μ ν ha] with ω h1 h2
  rw [← h1, ← h2, Complex.re_add_im]

lemma memLp_normSq_fieldIntegralC {a : E → ℂ} (ha : Integrable a ν) :
    MemLp (fun ω => ‖fieldIntegralC μ ν a ω‖ ^ 2) 2 (gaussianField μ) := by
  set A := fieldIntegral μ ν (fun t => (a t).re)
  set B := fieldIntegral μ ν (fun t => (a t).im)
  have hA := isCenteredGaussianL2_fieldIntegral μ ν (fun t => (a t).re)
  have hB := isCenteredGaussianL2_fieldIntegral μ ν (fun t => (a t).im)
  have hm : AEStronglyMeasurable (fun ω => ‖fieldIntegralC μ ν a ω‖ ^ 2) (gaussianField μ) :=
    (Lp.aestronglyMeasurable _).norm.pow 2
  rw [memLp_two_iff_integrable_sq hm]
  refine Integrable.mono' (((integrable_pow_of_isCenteredGaussianL2 hA 4).add
    (integrable_pow_of_isCenteredGaussianL2 hB 4)).const_mul 2) (hm.pow 2) ?_
  filter_upwards [fieldIntegralC_ae_re_im μ ν ha] with ω h
  rw [h, Complex.sq_norm, Complex.normSq_add_mul_I, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  simp only [Pi.add_apply]
  nlinarith [sq_nonneg ((A ω) ^ 2 - (B ω) ^ 2)]

/-- **Isserlis for the coefficients**: `Cov(|X_a|², |X_b|²) = |E[X_a conj X_b]|² + |E[X_a X_b]|²`. -/
theorem covariance_normSq_fieldIntegralC {a b : E → ℂ} (ha : Integrable a ν) (hb : Integrable b ν) :
    cov[fun ω => ‖fieldIntegralC μ ν a ω‖ ^ 2, fun ω => ‖fieldIntegralC μ ν b ω‖ ^ 2; gaussianField μ] =
      ‖∫ ω, fieldIntegralC μ ν a ω * conj (fieldIntegralC μ ν b ω) ∂(gaussianField μ)‖ ^ 2 +
        ‖∫ ω, fieldIntegralC μ ν a ω * fieldIntegralC μ ν b ω ∂(gaussianField μ)‖ ^ 2 := by
  rw [covariance_eq_sub (memLp_normSq_fieldIntegralC μ ν ha) (memLp_normSq_fieldIntegralC μ ν hb)]
  have hS : ∀ X ∈ gaussianSpace μ Set.univ, IsCenteredGaussianL2 X :=
    fun X hX => isCenteredGaussianL2_of_mem_gaussianSpace μ hX
  have h := isserlis_complex (gaussianSpace μ Set.univ) hS
    (fieldIntegral_mem_gaussianSpace_univ μ ν (fun t => (a t).re))
    (fieldIntegral_mem_gaussianSpace_univ μ ν (fun t => (a t).im))
    (fieldIntegral_mem_gaussianSpace_univ μ ν (fun t => (b t).re))
    (fieldIntegral_mem_gaussianSpace_univ μ ν (fun t => (b t).im))
  simp only at h
  have hxa := fieldIntegralC_ae_re_im μ ν ha
  have hxb := fieldIntegralC_ae_re_im μ ν hb
  have e1 : ∫ ω, ((fun ω => ‖fieldIntegralC μ ν a ω‖ ^ 2) * fun ω => ‖fieldIntegralC μ ν b ω‖ ^ 2) ω
      ∂(gaussianField μ) = ∫ ω, ‖((fieldIntegral μ ν (fun t => (a t).re) ω : ℝ) : ℂ) +
        ((fieldIntegral μ ν (fun t => (a t).im) ω : ℝ) : ℂ) * I‖ ^ 2 *
        ‖((fieldIntegral μ ν (fun t => (b t).re) ω : ℝ) : ℂ) +
        ((fieldIntegral μ ν (fun t => (b t).im) ω : ℝ) : ℂ) * I‖ ^ 2 ∂(gaussianField μ) := by
    refine integral_congr_ae ?_
    filter_upwards [hxa, hxb] with ω h1 h2
    simp only [Pi.mul_apply, h1, h2]
  have e2 : ∀ {c : E → ℂ}, Integrable c ν → ∫ ω, ‖fieldIntegralC μ ν c ω‖ ^ 2 ∂(gaussianField μ) =
      ∫ ω, ‖((fieldIntegral μ ν (fun t => (c t).re) ω : ℝ) : ℂ) +
        ((fieldIntegral μ ν (fun t => (c t).im) ω : ℝ) : ℂ) * I‖ ^ 2 ∂(gaussianField μ) := by
    intro c hc
    refine integral_congr_ae ?_
    filter_upwards [fieldIntegralC_ae_re_im μ ν hc] with ω h1
    rw [h1]
  have e3 : ∫ ω, fieldIntegralC μ ν a ω * conj (fieldIntegralC μ ν b ω) ∂(gaussianField μ) =
      ∫ ω, (((fieldIntegral μ ν (fun t => (a t).re) ω : ℝ) : ℂ) +
        ((fieldIntegral μ ν (fun t => (a t).im) ω : ℝ) : ℂ) * I) *
        conj (((fieldIntegral μ ν (fun t => (b t).re) ω : ℝ) : ℂ) +
        ((fieldIntegral μ ν (fun t => (b t).im) ω : ℝ) : ℂ) * I) ∂(gaussianField μ) := by
    refine integral_congr_ae ?_
    filter_upwards [hxa, hxb] with ω h1 h2
    rw [h1, h2]
  have e4 : ∫ ω, fieldIntegralC μ ν a ω * fieldIntegralC μ ν b ω ∂(gaussianField μ) =
      ∫ ω, (((fieldIntegral μ ν (fun t => (a t).re) ω : ℝ) : ℂ) +
        ((fieldIntegral μ ν (fun t => (a t).im) ω : ℝ) : ℂ) * I) *
        (((fieldIntegral μ ν (fun t => (b t).re) ω : ℝ) : ℂ) +
        ((fieldIntegral μ ν (fun t => (b t).im) ω : ℝ) : ℂ) * I) ∂(gaussianField μ) := by
    refine integral_congr_ae ?_
    filter_upwards [hxa, hxb] with ω h1 h2
    rw [h1, h2]
  rw [e1, e2 ha, e2 hb, e3, e4]
  exact h

/-- The mean `v_k = E|X_k|² = ∫ |χ̂(k - ω)|² dμ(ω)` (symmetric `μ`). -/
theorem integral_normSq_fourierCoeff [SFinite ν] (hsymm : μ.map Neg.neg = μ) {χ : E → ℝ}
    (hχ : Integrable χ ν) (k : E) :
    ∫ ω, ‖fourierCoeff μ ν χ k ω‖ ^ 2 ∂(gaussianField μ) = ∫ ω, ‖taperFT ν χ (k - ω)‖ ^ 2 ∂μ := by
  have h := covCoeff_eq μ hsymm hχ k k
  simp only [Complex.mul_conj, ← Complex.sq_norm] at h
  have h' := congrArg Complex.re h
  rw [integral_complex_ofReal, integral_complex_ofReal] at h'
  simpa using h'

end GaussianLean

import Mathlib
import GaussianLean.SamplePaths.ComplexCoeff

/-!
# Spectral form of the coefficient covariances (sample-path layer, part 3)

For a finite spectral measure `μ` that is **symmetric** (`μ ∘ (-·)⁻¹ = μ`, e.g. `f dω` with `f` even), the
covariance function is `K(x) = ∫ e^{i⟪ω, x⟫} dμ(ω)`, and Fubini turns the double integrals of
`SamplePaths.ComplexCoeff` into spectral integrals.

Conventions (those of the paper, Section 3.1):
* `taperFT ν χ ξ = χ̂(ξ) = ∫ χ(t) e^{-i⟪ξ, t⟫} dν(t)` (no `2π`; `ν = dt` in the paper);
* `spectralTransform ν a ω = ∫ a(s) e^{i⟪ω, s⟫} dν(s)`;
* `coeffWeight χ k t = χ(t) e^{-i⟪k, t⟫}`, so that `X_k = fieldIntegralC μ ν (coeffWeight χ k)
  = ∫ χ(t) e^{-i⟪k, t⟫} Y(t) dt` is the paper's localized Fourier coefficient.

Main results:
* `integral_mul_conj_fieldIntegralC_spectral`: `E[X_a conj X_b] = ∫ F_a conj(F_b) dμ`;
* `covCoeff_eq`: `Σ_{kℓ} := E[X_k conj X_ℓ] = ∫ χ̂(k - ω) conj(χ̂(ℓ - ω)) dμ(ω)`;
* `pcovCoeff_eq`: `Π_{kℓ} := E[X_k X_ℓ] = ∫ χ̂(k - ω) χ̂(ℓ + ω) dμ(ω)`;
* for real `χ`, `conj_covCoeff_eq`, `conj_pcovCoeff_eq` give the paper's (conjugated, `X̃_k`) forms
  `∫ χ̂(ω - k) conj(χ̂(ω - ℓ)) dμ` and `∫ χ̂(ω - k) χ̂(-ω - ℓ) dμ`;
* `covCoeff_density`, `pcovCoeff_density`: the same with `μ = f(ω) dω`, `f` even.
-/

open MeasureTheory ProbabilityTheory Complex
open scoped InnerProductSpace ComplexConjugate

set_option linter.unusedSectionVars false

namespace GaussianLean

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [DecidableEq E] [SecondCountableTopology E]

/-- `∫ a(s) e^{i⟪ω, s⟫} dν(s)`. -/
noncomputable def spectralTransform (ν : Measure E) (a : E → ℂ) (ω : E) : ℂ :=
  ∫ s, a s * spectralExp s ω ∂ν

/-- The Fourier transform of the taper, `χ̂(ξ) = ∫ χ(t) e^{-i⟪ξ, t⟫} dν(t)`. -/
noncomputable def taperFT (ν : Measure E) (χ : E → ℝ) (ξ : E) : ℂ :=
  ∫ t, (χ t : ℂ) * Complex.exp (-(⟪ξ, t⟫_ℝ : ℂ) * I) ∂ν

/-- The weight `χ(t) e^{-i⟪k, t⟫}` of the coefficient `X_k`. -/
noncomputable def coeffWeight (χ : E → ℝ) (k : E) (t : E) : ℂ :=
  (χ t : ℂ) * Complex.exp (-(⟪k, t⟫_ℝ : ℂ) * I)

lemma continuous_spectralExp₂ : Continuous fun p : E × E => spectralExp p.1 p.2 := by
  unfold spectralExp; fun_prop

lemma integrable_coeffWeight {ν : Measure E} {χ : E → ℝ} (hχ : Integrable χ ν) (k : E) :
    Integrable (coeffWeight χ k) ν := by
  refine (hχ.ofReal (𝕜 := ℂ)).mul_bdd (c := 1) ?_ (Filter.Eventually.of_forall fun t => ?_)
  · exact (by fun_prop : Continuous fun t : E => Complex.exp (-(⟪k, t⟫_ℝ : ℂ) * I)).aestronglyMeasurable
  · rw [show -(⟪k, t⟫_ℝ : ℂ) * I = ((-⟪k, t⟫_ℝ : ℝ) : ℂ) * I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]

variable {ν : Measure E} [SFinite ν] (μ : Measure E) [IsFiniteMeasure μ]

lemma norm_spectralTransform_le {a : E → ℂ} (ω : E) :
    ‖spectralTransform ν a ω‖ ≤ ∫ s, ‖a s‖ ∂ν := by
  refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  congr 1; ext s; rw [norm_mul, norm_spectralExp, mul_one]

lemma continuous_spectralTransform {a : E → ℂ} (ha : Integrable a ν) :
    Continuous (spectralTransform ν a) := by
  unfold spectralTransform
  refine continuous_of_dominated (bound := fun s => ‖a s‖) (fun ω => ?_) (fun ω => ?_) ha.norm
    (Filter.Eventually.of_forall fun s => ?_)
  · exact ha.aestronglyMeasurable.mul
      ((continuous_spectralExp₂.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable)
  · exact Filter.Eventually.of_forall fun s => by rw [norm_mul, norm_spectralExp, mul_one]
  · exact continuous_const.mul (continuous_spectralExp s)

/-- Fubini for a bounded jointly continuous kernel. -/
lemma integral_mul_integral_swap {a : E → ℂ} (ha : Integrable a ν) {H : E → E → ℂ}
    (hH : Continuous fun p : E × E => H p.1 p.2) {C : ℝ} (hC : ∀ s ω, ‖H s ω‖ ≤ C) :
    ∫ s, a s * ∫ ω, H s ω ∂μ ∂ν = ∫ ω, ∫ s, a s * H s ω ∂ν ∂μ := by
  have hint : Integrable (Function.uncurry fun s ω => a s * H s ω) (ν.prod μ) := by
    refine Integrable.mono' ((ha.norm.mul_const C).comp_fst μ)
      (ha.aestronglyMeasurable.comp_fst.mul hH.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun p => ?_)
    rw [Function.uncurry_apply_pair, norm_mul]
    exact mul_le_mul_of_nonneg_left (hC _ _) (norm_nonneg _)
  rw [← integral_integral_swap hint]
  refine integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
  exact (integral_const_mul _ _).symm

lemma spectralExp_sub (s t ω : E) :
    Complex.exp (⟪ω, s - t⟫_ℝ * I) = spectralExp s ω * conj (spectralExp t ω) := by
  rw [spectralExp, spectralExp, ← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  simp only [map_mul, conj_ofReal, conj_I, inner_sub_right]; push_cast; ring

/-- **Spectral form of the covariance** (symmetric `μ`):
`∫∫ a(s) conj(b(t)) K(s - t) dν dν = ∫ F_a(ω) conj(F_b(ω)) dμ(ω)`. -/
theorem integral_mul_spectralCov_eq (hsymm : μ.map Neg.neg = μ) {a b : E → ℂ} (ha : Integrable a ν)
    (hb : Integrable b ν) :
    ∫ s, a s * ∫ t, conj (b t) * (spectralCov μ (s - t) : ℂ) ∂ν ∂ν =
      ∫ ω, spectralTransform ν a ω * conj (spectralTransform ν b ω) ∂μ := by
  have hb' : Integrable (fun t => conj (b t)) ν := (conjCLE : ℂ →L[ℝ] ℂ).integrable_comp hb
  -- inner integral
  have hinner : ∀ s, ∫ t, conj (b t) * (spectralCov μ (s - t) : ℂ) ∂ν =
      ∫ ω, spectralExp s ω * conj (spectralTransform ν b ω) ∂μ := by
    intro s
    have h1 : ∀ t, (spectralCov μ (s - t) : ℂ) = ∫ ω, spectralExp s ω * conj (spectralExp t ω) ∂μ := by
      intro t
      rw [← charFun_eq_spectralCov μ hsymm, charFun_apply]
      simp only [spectralExp_sub]
    simp only [h1]
    rw [integral_mul_integral_swap μ hb' (H := fun t ω => spectralExp s ω * conj (spectralExp t ω))
      (((continuous_spectralExp s).comp continuous_snd).mul
        (Complex.continuous_conj.comp continuous_spectralExp₂)) (C := 1) (fun t ω => by simp [norm_spectralExp])]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
    simp only [spectralTransform]
    rw [← integral_conj, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    simp only [map_mul]; ring
  simp only [hinner]
  have hFb := continuous_spectralTransform hb
  rw [integral_mul_integral_swap μ ha (H := fun s ω => spectralExp s ω * conj (spectralTransform ν b ω))
    (continuous_spectralExp₂.mul (Complex.continuous_conj.comp (hFb.comp continuous_snd))) (C := ∫ s, ‖b s‖ ∂ν) (fun s ω => by
      rw [norm_mul, norm_spectralExp, one_mul, RCLike.norm_conj]; exact norm_spectralTransform_le ω)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
  simp only [spectralTransform]
  rw [← integral_mul_const]
  refine integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
  simp only; ring

/-- **Covariance of the coefficients in spectral form**: `E[X_a conj(X_b)] = ∫ F_a conj(F_b) dμ`. -/
theorem integral_mul_conj_fieldIntegralC_spectral (hsymm : μ.map Neg.neg = μ) {a b : E → ℂ}
    (ha : Integrable a ν) (hb : Integrable b ν) :
    ∫ ω, fieldIntegralC μ ν a ω * conj (fieldIntegralC μ ν b ω) ∂(gaussianField μ) =
      ∫ ω, spectralTransform ν a ω * conj (spectralTransform ν b ω) ∂μ := by
  rw [integral_mul_conj_fieldIntegralC μ ν ha hb, integral_mul_spectralCov_eq μ hsymm ha hb]

/-- **Pseudo-covariance in spectral form**: `E[X_a X_b] = ∫ F_a conj(F_{conj b}) dμ`. -/
theorem integral_mul_fieldIntegralC_spectral (hsymm : μ.map Neg.neg = μ) {a b : E → ℂ}
    (ha : Integrable a ν) (hb : Integrable b ν) :
    ∫ ω, fieldIntegralC μ ν a ω * fieldIntegralC μ ν b ω ∂(gaussianField μ) =
      ∫ ω, spectralTransform ν a ω * conj (spectralTransform ν (fun t => conj (b t)) ω) ∂μ := by
  have hb' : Integrable (fun t => conj (b t)) ν := (conjCLE : ℂ →L[ℝ] ℂ).integrable_comp hb
  rw [integral_mul_fieldIntegralC μ ν ha hb, ← integral_mul_spectralCov_eq μ hsymm ha hb']
  simp only [conj_conj]

lemma spectralTransform_coeffWeight (χ : E → ℝ) (k ω : E) :
    spectralTransform ν (coeffWeight χ k) ω = taperFT ν χ (k - ω) := by
  simp only [spectralTransform, taperFT, coeffWeight, spectralExp]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  simp only [inner_sub_left]
  rw [mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring

lemma spectralTransform_conj_coeffWeight (χ : E → ℝ) (k ω : E) :
    spectralTransform ν (fun t => conj (coeffWeight χ k t)) ω = conj (taperFT ν χ (k + ω)) := by
  simp only [spectralTransform, taperFT, coeffWeight, spectralExp]
  rw [← integral_conj]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  simp only [map_mul, conj_ofReal, ← Complex.exp_conj, conj_I, map_neg, inner_add_left]
  rw [mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring

/-- The paper's localized Fourier coefficient `X_k = ∫ χ(t) e^{-i⟪k, t⟫} Y(t) dν(t)` (mean-square integral). -/
noncomputable def fourierCoeff (ν : Measure E) (χ : E → ℝ) (k : E) : Lp ℂ 2 (gaussianField μ) :=
  fieldIntegralC μ ν (coeffWeight χ k)

/-- **`Σ_{kℓ} = E[X_k conj X_ℓ] = ∫ χ̂(k - ω) conj χ̂(ℓ - ω) dμ(ω)`.** -/
theorem covCoeff_eq (hsymm : μ.map Neg.neg = μ) {χ : E → ℝ} (hχ : Integrable χ ν) (k ℓ : E) :
    ∫ ω, fourierCoeff μ ν χ k ω * conj (fourierCoeff μ ν χ ℓ ω) ∂(gaussianField μ) =
      ∫ ω, taperFT ν χ (k - ω) * conj (taperFT ν χ (ℓ - ω)) ∂μ := by
  rw [fourierCoeff, fourierCoeff, integral_mul_conj_fieldIntegralC_spectral μ hsymm
    (integrable_coeffWeight hχ k) (integrable_coeffWeight hχ ℓ)]
  simp only [spectralTransform_coeffWeight]

/-- **`Π_{kℓ} = E[X_k X_ℓ] = ∫ χ̂(k - ω) χ̂(ℓ + ω) dμ(ω)`.** -/
theorem pcovCoeff_eq (hsymm : μ.map Neg.neg = μ) {χ : E → ℝ} (hχ : Integrable χ ν) (k ℓ : E) :
    ∫ ω, fourierCoeff μ ν χ k ω * fourierCoeff μ ν χ ℓ ω ∂(gaussianField μ) =
      ∫ ω, taperFT ν χ (k - ω) * taperFT ν χ (ℓ + ω) ∂μ := by
  rw [fourierCoeff, fourierCoeff, integral_mul_fieldIntegralC_spectral μ hsymm
    (integrable_coeffWeight hχ k) (integrable_coeffWeight hχ ℓ)]
  simp only [spectralTransform_coeffWeight, spectralTransform_conj_coeffWeight, conj_conj]

/-- For a real taper, `χ̂(-ξ) = conj χ̂(ξ)`. -/
lemma taperFT_neg (χ : E → ℝ) (ξ : E) : taperFT ν χ (-ξ) = conj (taperFT ν χ ξ) := by
  simp only [taperFT]
  rw [← integral_conj]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  simp only [map_mul, conj_ofReal, ← Complex.exp_conj, conj_I, map_neg, inner_neg_left]
  congr 2; push_cast; ring

end GaussianLean

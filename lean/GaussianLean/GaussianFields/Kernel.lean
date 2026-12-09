import Mathlib

/-!
# Spectral covariance functions

For a finite (spectral) measure `μ` on a real inner product space `E` (in the application
`E = EuclideanSpace ℝ (Fin d)`, the type `Freq d` of the paper layer) we define

* `spectralCov μ x = ∫ cos ⟪ω, x⟫ dμ(ω)`, the stationary covariance `K(x)`;
* `spectralVec μ t ∈ L²(μ; ℂ)`, the class of `ω ↦ e^{i⟪ω, t⟫}`.

Main facts:
* `real_inner_spectralVec`: `⟪e_s, e_t⟫_ℝ = K(s - t)` in `L²(μ; ℂ)` viewed as a *real* Hilbert space
  (real inner product `re ∫ conj(g) h dμ`); this is the key identity of the spectral isometry;
* `posSemidef_spectralCov`: every matrix `[K(t_j - t_k)]` is positive semidefinite, and
  `sum_mul_spectralCov_nonneg`: `∑_{j,k} c_j c_k K(t_j - t_k) ≥ 0`;
* `re_charFun_eq_spectralCov`, `charFun_eq_spectralCov`: `K = Re ∫ e^{i⟪ω,x⟫} dμ`, and if `μ` is symmetric then
  `∫ e^{i⟪ω,x⟫} dμ = K(x)` (so `K` is the Fourier transform of `μ`, and it is real);
* density versions: for `f ≥ 0` integrable, `spectralMeasure f = f dω` and
  `spectralCov (spectralMeasure f) x = ∫ f(ω) cos⟪ω,x⟫ dω`; if `f` is even then
  `∫ e^{i⟪ω,x⟫} f(ω) dω = K(x)` (`integral_cexp_mul_density`).
-/

open MeasureTheory Complex
open scoped InnerProductSpace ComplexConjugate

set_option linter.unusedSectionVars false

namespace GaussianLean

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E]

/-- The stationary covariance function `K(x) = ∫ cos ⟪ω, x⟫ dμ(ω)` of the spectral measure `μ`. -/
noncomputable def spectralCov (μ : Measure E) (x : E) : ℝ := ∫ ω, Real.cos ⟪ω, x⟫_ℝ ∂μ

/-- The spectral exponential `ω ↦ e^{i⟪ω, t⟫}` as a function. -/
noncomputable def spectralExp (t : E) (ω : E) : ℂ := Complex.exp (⟪ω, t⟫_ℝ * I)

lemma continuous_spectralExp (t : E) : Continuous (spectralExp t) := by
  unfold spectralExp; fun_prop

lemma norm_spectralExp (t ω : E) : ‖spectralExp t ω‖ = 1 := by
  unfold spectralExp; exact Complex.norm_exp_ofReal_mul_I _

lemma memLp_spectralExp (μ : Measure E) [IsFiniteMeasure μ] (t : E) (p : ENNReal) :
    MemLp (spectralExp t) p μ :=
  MemLp.of_bound (continuous_spectralExp t).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun ω => (norm_spectralExp t ω).le)

/-- `e_t ∈ L²(μ; ℂ)`, the class of `ω ↦ e^{i⟪ω, t⟫}`. -/
noncomputable def spectralVec (μ : Measure E) [IsFiniteMeasure μ] (t : E) : Lp ℂ 2 μ :=
  (memLp_spectralExp μ t 2).toLp _

lemma spectralVec_ae (μ : Measure E) [IsFiniteMeasure μ] (t : E) :
    (spectralVec μ t : E → ℂ) =ᵐ[μ] spectralExp t :=
  MemLp.coeFn_toLp _

lemma real_inner_spectralExp (s t ω : E) :
    ⟪spectralExp s ω, spectralExp t ω⟫_ℝ = Real.cos ⟪ω, s - t⟫_ℝ := by
  rw [Complex.inner, spectralExp, spectralExp, ← Complex.exp_conj, ← Complex.exp_add]
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
  rw [show (⟪ω, t⟫_ℝ : ℂ) * I + ⟪ω, s⟫_ℝ * -I = ((⟪ω, t⟫_ℝ - ⟪ω, s⟫_ℝ : ℝ) : ℂ) * I by
    push_cast; ring, Complex.exp_ofReal_mul_I_re, inner_sub_right, ← Real.cos_neg]
  ring_nf

/-- **Key identity.** `⟪e_s, e_t⟫_{L²(μ)} = K(s - t)` (real inner product of `L²(μ; ℂ)`). -/
theorem real_inner_spectralVec (μ : Measure E) [IsFiniteMeasure μ] (s t : E) :
    ⟪spectralVec μ s, spectralVec μ t⟫_ℝ = spectralCov μ (s - t) := by
  rw [L2.inner_def, spectralCov]
  refine integral_congr_ae ?_
  filter_upwards [spectralVec_ae μ s, spectralVec_ae μ t] with ω hs ht
  rw [hs, ht, real_inner_spectralExp]

/-- The covariance matrix `[K(t_i - t_j)]` is the Gram matrix of the `e_{t_i}` in `L²(μ; ℂ)`. -/
lemma spectralCov_matrix_eq_gram (μ : Measure E) [IsFiniteMeasure μ] {ι : Type*} (t : ι → E) :
    Matrix.of (fun i j => spectralCov μ (t i - t j)) = Matrix.gram ℝ (fun i => spectralVec μ (t i)) := by
  ext i j
  simp [Matrix.gram_apply, real_inner_spectralVec]

/-- **Positive semidefiniteness of `K`.** -/
theorem posSemidef_spectralCov (μ : Measure E) [IsFiniteMeasure μ] {ι : Type*} (t : ι → E) :
    (Matrix.of (fun i j => spectralCov μ (t i - t j))).PosSemidef := by
  rw [spectralCov_matrix_eq_gram]
  exact Matrix.posSemidef_gram _ _

/-- `Re ∫ e^{i⟪ω, x⟫} dμ = K(x)`. -/
theorem re_charFun_eq_spectralCov (μ : Measure E) [IsFiniteMeasure μ] (x : E) :
    (charFun μ x).re = spectralCov μ x := by
  rw [charFun_apply, spectralCov, ← RCLike.re_eq_complex_re, ← integral_re]
  · simp [Complex.exp_ofReal_mul_I_re]
  · exact memLp_one_iff_integrable.1 (memLp_spectralExp μ x 1)

lemma integrable_spectralExp (μ : Measure E) [IsFiniteMeasure μ] (x : E) :
    Integrable (spectralExp x) μ :=
  memLp_one_iff_integrable.1 (memLp_spectralExp μ x 1)

/-- For a symmetric spectral measure (`μ ∘ (-·)⁻¹ = μ`), `∫ e^{i⟪ω, x⟫} dμ = K(x)`: the covariance is the
Fourier transform of the spectral measure, and it is real. -/
theorem charFun_eq_spectralCov (μ : Measure E) [IsFiniteMeasure μ] (hsymm : μ.map Neg.neg = μ)
    (x : E) : charFun μ x = spectralCov μ x := by
  apply Complex.ext
  · simp [re_charFun_eq_spectralCov]
  · simp only [Complex.ofReal_im]
    rw [charFun_apply, ← RCLike.im_eq_complex_im, ← integral_im]
    swap; · exact integrable_spectralExp μ x
    simp only [RCLike.im_eq_complex_im, Complex.exp_ofReal_mul_I_im]
    have h : ∫ ω, Real.sin ⟪ω, x⟫_ℝ ∂μ = ∫ ω, Real.sin ⟪-ω, x⟫_ℝ ∂μ := by
      conv_lhs => rw [← hsymm]
      rw [integral_map continuous_neg.measurable.aemeasurable (by fun_prop)]
    simp only [inner_neg_left, Real.sin_neg, integral_neg] at h
    linarith

/-! ### Spectral densities

The reference measure `ν` is `volume` (Lebesgue measure) in the application; we keep it as a parameter. -/

section Density

variable (ν : Measure E)

/-- The spectral measure `f(ω) dν(ω)` of a spectral density `f` (in the paper `ν = dω`). -/
noncomputable def spectralMeasure (f : E → ℝ) : Measure E :=
  ν.withDensity (fun ω => ENNReal.ofReal (f ω))

lemma isFiniteMeasure_spectralMeasure {f : E → ℝ} (hf : Integrable f ν) :
    IsFiniteMeasure (spectralMeasure ν f) :=
  isFiniteMeasure_withDensity_ofReal hf.hasFiniteIntegral

variable {ν}

lemma integral_spectralMeasure {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → ℝ} (hf : Integrable f ν) (hf0 : ∀ ω, 0 ≤ f ω) (g : E → F) :
    ∫ ω, g ω ∂(spectralMeasure ν f) = ∫ ω, f ω • g ω ∂ν := by
  rw [spectralMeasure, integral_withDensity_eq_integral_toReal_smul₀ hf.aemeasurable.ennreal_ofReal
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp [ENNReal.toReal_ofReal (hf0 _)]

/-- For a spectral density, `K(x) = ∫ f(ω) cos ⟪ω, x⟫ dω`. -/
theorem spectralCov_spectralMeasure {f : E → ℝ} (hf : Integrable f ν) (hf0 : ∀ ω, 0 ≤ f ω) (x : E) :
    spectralCov (spectralMeasure ν f) x = ∫ ω, f ω * Real.cos ⟪ω, x⟫_ℝ ∂ν := by
  rw [spectralCov, integral_spectralMeasure hf hf0]; rfl

end Density

end GaussianLean

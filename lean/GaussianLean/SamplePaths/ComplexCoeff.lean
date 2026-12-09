import Mathlib
import GaussianLean.SamplePaths.MeanSquare

/-!
# Complex mean-square coefficients of the Gaussian field (sample-path layer, part 2)

`fieldL2C μ t ∈ L²(P; ℂ)` is `Y(t)` viewed as a complex random variable, and for an integrable complex weight
`a : E → ℂ` (in the paper `a(t) = χ(t) e^{-i⟪k, t⟫}`) the **complex mean-square coefficient** is the
`L²(P; ℂ)`-valued Bochner integral
`X_a = fieldIntegralC μ ν a = ∫ a(t) Y(t) dν(t)`.

* `re_fieldIntegralC`, `im_fieldIntegralC`: `Re X_a = I(Re a)`, `Im X_a = I(Im a)` (as elements of `L²(P)`),
  where `I` is the real mean-square integral of `SamplePaths.MeanSquare`; hence they lie in the Gaussian space, and
  `hasGaussianLaw_re_im_fieldIntegralC`: the real and imaginary parts of any finite family of coefficients are
  jointly (centered) Gaussian;
* `conj_fieldIntegralC`: `conj X_b = X_{conj b}`;
* `integral_mul_conj_fieldIntegralC`: `E[X_a conj X_b] = ∫∫ a(s) conj(b(t)) K(s - t) dν(t) dν(s)`;
* `integral_mul_fieldIntegralC`: `E[X_a X_b] = ∫∫ a(s) b(t) K(s - t) dν(t) dν(s)`.
-/

open MeasureTheory ProbabilityTheory Complex
open scoped InnerProductSpace ComplexConjugate

set_option linter.unusedSectionVars false

namespace GaussianLean

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [DecidableEq E] (μ : Measure E) [IsFiniteMeasure μ]

/-- `Y(t)` as an element of `L²(P; ℂ)`. -/
noncomputable def fieldL2C (t : E) : Lp ℂ 2 (gaussianField μ) := ofRealCLM.compLp (fieldL2 μ t)

lemma fieldL2C_ae (t : E) : (fieldL2C μ t : (E → ℝ) → ℂ) =ᵐ[gaussianField μ] fun ω => ((ω t : ℝ) : ℂ) := by
  filter_upwards [ofRealCLM.coeFn_compLp (fieldL2 μ t), fieldL2_ae μ t] with ω h1 h2
  rw [fieldL2C, h1, ofRealCLM_apply, h2]

lemma continuous_fieldL2C : Continuous (fieldL2C μ) :=
  (ofRealCLM.compLpL 2 (gaussianField μ)).continuous.comp (sp_continuous_fieldL2 μ)

/-- `⟪Y(s), Y(t)⟫_{L²(P;ℂ)} = K(s - t)`. -/
theorem inner_fieldL2C (s t : E) : ⟪fieldL2C μ s, fieldL2C μ t⟫_ℂ = (spectralCov μ (s - t) : ℂ) := by
  rw [L2.inner_def, ← integral_mul_eval_gaussianField μ s t, ← integral_complex_ofReal]
  refine integral_congr_ae ?_
  filter_upwards [fieldL2C_ae μ s, fieldL2C_ae μ t] with ω hs ht
  rw [hs, ht, RCLike.inner_apply, conj_ofReal]; push_cast; ring

lemma norm_fieldL2C (t : E) : ‖fieldL2C μ t‖ = Real.sqrt (spectralCov μ 0) := by
  have h : ‖fieldL2C μ t‖ ^ 2 = spectralCov μ 0 := by
    have := norm_sq_eq_re_inner (𝕜 := ℂ) (fieldL2C μ t)
    rw [inner_fieldL2C, sub_self] at this
    simpa using this
  rw [← h, Real.sqrt_sq (norm_nonneg _)]

variable (ν : Measure E)

/-- The **complex mean-square coefficient** `X_a = ∫ a(t) Y(t) dν(t)` in `L²(P; ℂ)`. -/
noncomputable def fieldIntegralC (a : E → ℂ) : Lp ℂ 2 (gaussianField μ) := ∫ t, a t • fieldL2C μ t ∂ν

variable [SecondCountableTopology E]

lemma integrable_fieldIntegrandC {a : E → ℂ} (ha : Integrable a ν) :
    Integrable (fun t => a t • fieldL2C μ t) ν := by
  refine Integrable.mono' (ha.norm.mul_const (Real.sqrt (spectralCov μ 0)))
    (ha.aestronglyMeasurable.smul (continuous_fieldL2C μ).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun t => ?_)
  rw [norm_smul, norm_fieldL2C]

/-- Pushing an `ℝ`-linear pointwise operation `L : ℂ → F` through the coefficient. -/
lemma compLp_fieldIntegralC {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (L : ℂ →L[ℝ] F) {a : E → ℂ} (ha : Integrable a ν) :
    L.compLp (fieldIntegralC μ ν a) = ∫ t, L.compLp (a t • fieldL2C μ t) ∂ν := by
  have h := (L.compLpL 2 (gaussianField μ)).integral_comp_comm (integrable_fieldIntegrandC μ ν ha)
  exact h.symm

lemma re_smul_fieldL2C (c : ℂ) (t : E) :
    reCLM.compLp (c • fieldL2C μ t) = c.re • fieldL2 μ t := by
  refine Lp.ext ?_
  filter_upwards [reCLM.coeFn_compLp (c • fieldL2C μ t), Lp.coeFn_smul c (fieldL2C μ t),
    Lp.coeFn_smul c.re (fieldL2 μ t), fieldL2C_ae μ t, fieldL2_ae μ t] with ω h1 h2 h3 h4 h5
  rw [h1, h2, h3, Pi.smul_apply, Pi.smul_apply, h4, h5, reCLM_apply, smul_eq_mul, smul_eq_mul,
    re_mul_ofReal]

lemma im_smul_fieldL2C (c : ℂ) (t : E) :
    imCLM.compLp (c • fieldL2C μ t) = c.im • fieldL2 μ t := by
  refine Lp.ext ?_
  filter_upwards [imCLM.coeFn_compLp (c • fieldL2C μ t), Lp.coeFn_smul c (fieldL2C μ t),
    Lp.coeFn_smul c.im (fieldL2 μ t), fieldL2C_ae μ t, fieldL2_ae μ t] with ω h1 h2 h3 h4 h5
  rw [h1, h2, h3, Pi.smul_apply, Pi.smul_apply, h4, h5, imCLM_apply, smul_eq_mul, smul_eq_mul,
    im_mul_ofReal]

lemma conj_smul_fieldL2C (c : ℂ) (t : E) :
    (conjCLE : ℂ →L[ℝ] ℂ).compLp (c • fieldL2C μ t) = conj c • fieldL2C μ t := by
  refine Lp.ext ?_
  filter_upwards [(conjCLE : ℂ →L[ℝ] ℂ).coeFn_compLp (c • fieldL2C μ t), Lp.coeFn_smul c (fieldL2C μ t),
    Lp.coeFn_smul (conj c) (fieldL2C μ t), fieldL2C_ae μ t] with ω h1 h2 h3 h4
  rw [h1, h2, h3, Pi.smul_apply, Pi.smul_apply, h4, ContinuousLinearEquiv.coe_coe, conjCLE_apply,
    smul_eq_mul, smul_eq_mul, map_mul, conj_ofReal]

/-- `Re X_a = I(Re a)` in `L²(P)`. -/
theorem re_fieldIntegralC {a : E → ℂ} (ha : Integrable a ν) :
    reCLM.compLp (fieldIntegralC μ ν a) = fieldIntegral μ ν (fun t => (a t).re) := by
  rw [compLp_fieldIntegralC μ ν reCLM ha]
  simp only [re_smul_fieldL2C]; rfl

/-- `Im X_a = I(Im a)` in `L²(P)`. -/
theorem im_fieldIntegralC {a : E → ℂ} (ha : Integrable a ν) :
    imCLM.compLp (fieldIntegralC μ ν a) = fieldIntegral μ ν (fun t => (a t).im) := by
  rw [compLp_fieldIntegralC μ ν imCLM ha]
  simp only [im_smul_fieldL2C]; rfl

/-- `conj X_b = X_{conj b}`. -/
theorem conj_fieldIntegralC {b : E → ℂ} (hb : Integrable b ν) :
    (conjCLE : ℂ →L[ℝ] ℂ).compLp (fieldIntegralC μ ν b) = fieldIntegralC μ ν (fun t => conj (b t)) := by
  rw [compLp_fieldIntegralC μ ν _ hb]
  simp only [conj_smul_fieldL2C]; rfl

lemma re_fieldIntegralC_ae {a : E → ℂ} (ha : Integrable a ν) :
    (fun ω => (fieldIntegralC μ ν a ω).re) =ᵐ[gaussianField μ]
      (fieldIntegral μ ν (fun t => (a t).re) : (E → ℝ) → ℝ) := by
  rw [← re_fieldIntegralC μ ν ha]
  filter_upwards [reCLM.coeFn_compLp (fieldIntegralC μ ν a)] with ω h
  rw [h, reCLM_apply]

lemma im_fieldIntegralC_ae {a : E → ℂ} (ha : Integrable a ν) :
    (fun ω => (fieldIntegralC μ ν a ω).im) =ᵐ[gaussianField μ]
      (fieldIntegral μ ν (fun t => (a t).im) : (E → ℝ) → ℝ) := by
  rw [← im_fieldIntegralC μ ν ha]
  filter_upwards [imCLM.coeFn_compLp (fieldIntegralC μ ν a)] with ω h
  rw [h, imCLM_apply]

lemma conj_fieldIntegralC_ae {b : E → ℂ} (hb : Integrable b ν) :
    (fun ω => conj (fieldIntegralC μ ν b ω)) =ᵐ[gaussianField μ]
      (fieldIntegralC μ ν (fun t => conj (b t)) : (E → ℝ) → ℂ) := by
  rw [← conj_fieldIntegralC μ ν hb]
  filter_upwards [(conjCLE : ℂ →L[ℝ] ℂ).coeFn_compLp (fieldIntegralC μ ν b)] with ω h
  rw [h, ContinuousLinearEquiv.coe_coe, conjCLE_apply]

/-- **Joint Gaussianity of the coefficients**: for finitely many integrable weights `a_k`, the vector of real
parts (`true`) and imaginary parts (`false`) of the `X_{a_k}` is (centered) Gaussian. -/
theorem hasGaussianLaw_re_im_fieldIntegralC {ι : Type*} [Fintype ι] {a : ι → E → ℂ}
    (ha : ∀ k, Integrable (a k) ν) :
    HasGaussianLaw (fun ω (p : ι × Bool) =>
      if p.2 then (fieldIntegralC μ ν (a p.1) ω).re else (fieldIntegralC μ ν (a p.1) ω).im)
      (gaussianField μ) := by
  have h := hasGaussianLaw_fieldIntegral_pi μ ν
    (fun p : ι × Bool => if p.2 then (fun t => (a p.1 t).re) else (fun t => (a p.1 t).im))
  refine h.congr ?_
  have hall : ∀ᵐ ω ∂(gaussianField μ), ∀ p : ι × Bool,
      (fieldIntegral μ ν (if p.2 then (fun t => (a p.1 t).re) else (fun t => (a p.1 t).im)) :
        (E → ℝ) → ℝ) ω =
      if p.2 then (fieldIntegralC μ ν (a p.1) ω).re else (fieldIntegralC μ ν (a p.1) ω).im := by
    rw [ae_all_iff]
    rintro ⟨k, b⟩
    cases b
    · filter_upwards [im_fieldIntegralC_ae μ ν (ha k)] with ω h; simp [h]
    · filter_upwards [re_fieldIntegralC_ae μ ν (ha k)] with ω h; simp [h]
  filter_upwards [hall] with ω h
  funext p; exact h p

lemma inner_fieldL2C_fieldIntegralC {b : E → ℂ} (hb : Integrable b ν) (s : E) :
    ⟪fieldL2C μ s, fieldIntegralC μ ν b⟫_ℂ = ∫ t, b t * (spectralCov μ (s - t) : ℂ) ∂ν := by
  rw [fieldIntegralC, ← integral_inner (integrable_fieldIntegrandC μ ν hb)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  simp only [inner_smul_right, inner_fieldL2C]

/-- `⟪X_b, X_a⟫_{L²(P;ℂ)} = ∫∫ a(s) conj(b(t)) K(s - t)`. -/
theorem inner_fieldIntegralC {a b : E → ℂ} (ha : Integrable a ν) (hb : Integrable b ν) :
    ⟪fieldIntegralC μ ν b, fieldIntegralC μ ν a⟫_ℂ =
      ∫ s, a s * ∫ t, conj (b t) * (spectralCov μ (s - t) : ℂ) ∂ν ∂ν := by
  rw [show fieldIntegralC μ ν a = ∫ t, a t • fieldL2C μ t ∂ν from rfl,
    ← integral_inner (integrable_fieldIntegrandC μ ν ha)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
  simp only [inner_smul_right]
  congr 1
  rw [← inner_conj_symm, inner_fieldL2C_fieldIntegralC μ ν hb, ← integral_conj]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  simp [conj_ofReal]

/-- **Covariance of the coefficients**: `E[X_a conj(X_b)] = ∫∫ a(s) conj(b(t)) K(s - t) dν(t) dν(s)`. -/
theorem integral_mul_conj_fieldIntegralC {a b : E → ℂ} (ha : Integrable a ν) (hb : Integrable b ν) :
    ∫ ω, fieldIntegralC μ ν a ω * conj (fieldIntegralC μ ν b ω) ∂(gaussianField μ) =
      ∫ s, a s * ∫ t, conj (b t) * (spectralCov μ (s - t) : ℂ) ∂ν ∂ν := by
  rw [← inner_fieldIntegralC μ ν ha hb, L2.inner_def]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
  simp only [RCLike.inner_apply]

/-- **Pseudo-covariance of the coefficients**: `E[X_a X_b] = ∫∫ a(s) b(t) K(s - t) dν(t) dν(s)`. -/
theorem integral_mul_fieldIntegralC {a b : E → ℂ} (ha : Integrable a ν) (hb : Integrable b ν) :
    ∫ ω, fieldIntegralC μ ν a ω * fieldIntegralC μ ν b ω ∂(gaussianField μ) =
      ∫ s, a s * ∫ t, b t * (spectralCov μ (s - t) : ℂ) ∂ν ∂ν := by
  have hb' : Integrable (fun t => conj (b t)) ν := (conjCLE : ℂ →L[ℝ] ℂ).integrable_comp hb
  have h := integral_mul_conj_fieldIntegralC μ ν ha hb'
  simp only [conj_conj] at h
  rw [← h]
  refine integral_congr_ae ?_
  filter_upwards [conj_fieldIntegralC_ae μ ν hb] with ω hω
  rw [← hω, conj_conj]

end GaussianLean

import Mathlib
import GaussianLean.Fourier.FourierDecay

/-!
# Cosine transforms of even real functions (for Proposition `prop:oscill`)

For a real, even, integrable `g` on a finite-dimensional real inner product space `V`, the paper's Fourier transform
`ĝ(ω) = ∫ g(x) e^{-i⟪x,ω⟫} dx` is real and equals the cosine transform `cosFT g ω = ∫ g(x) cos⟪x,ω⟫ dx`.

* `paperFT_ofReal_eq_cosFT`: `ĝ = cosFT g` for even integrable `g`;
* `cosFT_inversion`: **Fourier inversion** `∫ ĝ(ω) cos⟪ω,x⟫ dω = (2π)^n g(x)` (`n = dim V`) for continuous, even,
  integrable `g` with integrable `ĝ`;
* `cosFT_shift_pair`: `x ↦ g(λ⁻¹(x-a)) + g(λ⁻¹(x+a))` has cosine transform `2 λ^n cos⟪a,ω⟫ ĝ(λω)`;
* `cosFT_autocorr`: for even `ψ`, `B = ψ ⋆ ψ` has `B̂ = ψ̂² ≥ 0`.
-/

open Real MeasureTheory Complex
open scoped FourierTransform RealInnerProductSpace Convolution

set_option linter.unusedSectionVars false

noncomputable section

namespace GaussianLean

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- The cosine transform `ĝ(ω) = ∫ g(x) cos⟪x,ω⟫ dx` (the paper's transform of an even real function). -/
def cosFT (g : V → ℝ) (ω : V) : ℝ := ∫ x, g x * Real.cos ⟪x, ω⟫

lemma integrable_mul_of_bdd {g h : V → ℝ} (hg : Integrable g) (hh : AEStronglyMeasurable h)
    (hb : ∀ x, |h x| ≤ 1) : Integrable (fun x => g x * h x) := by
  refine hg.norm.mono' (hg.aestronglyMeasurable.mul hh) (Filter.Eventually.of_forall fun x => ?_)
  simp only [norm_mul, Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg _) (hb x)

lemma integrable_mul_cos {g : V → ℝ} (hg : Integrable g) (ω : V) (c : ℝ) :
    Integrable (fun x => g x * Real.cos (⟪x, ω⟫ + c)) :=
  integrable_mul_of_bdd hg (by fun_prop) fun _ => abs_cos_le_one _

lemma integrable_mul_sin {g : V → ℝ} (hg : Integrable g) (ω : V) (c : ℝ) :
    Integrable (fun x => g x * Real.sin (⟪x, ω⟫ + c)) :=
  integrable_mul_of_bdd hg (by fun_prop) fun _ => abs_sin_le_one _

lemma os_integrable_mul_cos' {g : V → ℝ} (hg : Integrable g) (ω : V) :
    Integrable (fun x => g x * Real.cos ⟪x, ω⟫) := by
  simpa using integrable_mul_cos hg ω 0

/-- The sine transform of an even function vanishes. -/
lemma integral_mul_sin_of_even {g : V → ℝ} (heven : ∀ x, g (-x) = g x) (ω : V) :
    ∫ x, g x * Real.sin ⟪x, ω⟫ = 0 := by
  have h := integral_neg_eq_self (fun x => g x * Real.sin ⟪x, ω⟫) (volume : Measure V)
  simp only [heven, inner_neg_left, Real.sin_neg, mul_neg, integral_neg] at h
  linarith

/-- **`ĝ` is the cosine transform** for even integrable `g`. -/
theorem paperFT_ofReal_eq_cosFT {g : V → ℝ} (hg : Integrable g) (heven : ∀ x, g (-x) = g x) (ω : V) :
    paperFT (fun x => (g x : ℂ)) ω = (cosFT g ω : ℂ) := by
  have e : ∀ t : V, Complex.exp (-(⟪t, ω⟫ : ℂ) * I) * (g t : ℂ) =
      ((g t * Real.cos ⟪t, ω⟫ : ℝ) : ℂ) - ((g t * Real.sin ⟪t, ω⟫ : ℝ) : ℂ) * I := by
    intro t
    rw [show -(⟪t, ω⟫ : ℂ) * I = ((-⟪t, ω⟫ : ℝ) : ℂ) * I by push_cast; ring, Complex.exp_mul_I]
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
    push_cast; ring
  unfold paperFT
  simp_rw [e]
  rw [integral_sub, integral_mul_const, integral_complex_ofReal, integral_complex_ofReal,
    integral_mul_sin_of_even heven, cosFT]
  · simp
  · exact (os_integrable_mul_cos' hg ω).ofReal (𝕜 := ℂ)
  · refine Integrable.mul_const ?_ _
    simpa using (integrable_mul_sin hg ω 0).ofReal (𝕜 := ℂ)

/-- **Fourier inversion for the cosine transform**: for continuous, even, integrable `g` with integrable `ĝ`,
`∫ ĝ(ω) cos⟪ω,x⟫ dω = (2π)^n g(x)`. -/
theorem cosFT_inversion {g : V → ℝ} (hc : Continuous g) (hg : Integrable g) (heven : ∀ x, g (-x) = g x)
    (hF : Integrable (cosFT g)) (x : V) :
    ∫ ω, cosFT g ω * Real.cos ⟪ω, x⟫ = (2 * π) ^ Module.finrank ℝ V * g x := by
  set gc : V → ℂ := fun x => (g x : ℂ)
  have h2π : (0 : ℝ) < 2 * π := by positivity
  have hF1 : ∀ w, 𝓕 gc w = (cosFT g ((2 * π) • w) : ℂ) := by
    intro w
    rw [← paperFT_ofReal_eq_cosFT hg heven, paperFT_eq_fourier, smul_smul,
      inv_mul_cancel₀ h2π.ne', one_smul]
  have hFi : Integrable (𝓕 gc) := by
    have : Integrable (fun w : V => (cosFT g ((2 * π) • w) : ℂ)) :=
      (hF.ofReal (𝕜 := ℂ)).comp_smul h2π.ne'
    exact this.congr (Filter.Eventually.of_forall fun w => (hF1 w).symm)
  have hgc : Continuous gc := Complex.continuous_ofReal.comp hc
  have hx := congrFun (hgc.fourierInv_fourier_eq (hg.ofReal (𝕜 := ℂ)) hFi) x
  rw [Real.fourierInv_eq'] at hx
  simp_rw [hF1] at hx
  have hcv := Measure.integral_comp_inv_smul_of_nonneg (volume : Measure V)
    (fun w : V => Complex.exp (↑(2 * π * ⟪w, x⟫) * I) • (cosFT g ((2 * π) • w) : ℂ)) h2π.le
  have e : ∀ ω : V, Complex.exp (↑(2 * π * ⟪(2 * π)⁻¹ • ω, x⟫) * I) • (cosFT g ((2 * π) • (2 * π)⁻¹ • ω) : ℂ)
      = Complex.exp (↑⟪ω, x⟫ * I) * (cosFT g ω : ℂ) := by
    intro ω
    rw [smul_smul, mul_inv_cancel₀ h2π.ne', one_smul, real_inner_smul_left, ← mul_assoc,
      mul_inv_cancel₀ h2π.ne', one_mul, smul_eq_mul]
  simp only [e] at hcv
  rw [hx] at hcv
  -- hcv : ∫ exp(i⟪ω,x⟫) ĝ(ω) = (2π)^n • g x
  have hint : Integrable (fun ω : V => Complex.exp (↑⟪ω, x⟫ * I) * (cosFT g ω : ℂ)) := by
    refine (hF.ofReal (𝕜 := ℂ)).norm.mono' (by fun_prop) (Filter.Eventually.of_forall fun ω => ?_)
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]; rfl
  have hre := integral_re hint
  rw [hcv] at hre
  have e2 : ∀ ω : V, RCLike.re (Complex.exp (↑⟪ω, x⟫ * I) * (cosFT g ω : ℂ)) =
      cosFT g ω * Real.cos ⟪ω, x⟫ := by
    intro ω
    simp only [RCLike.re_to_complex, Complex.re_mul_ofReal, Complex.exp_ofReal_mul_I_re]
    ring
  simp only [e2] at hre
  rw [hre, RCLike.re_to_complex, Complex.real_smul, Complex.re_ofReal_mul]
  simp [gc]

/-- The sine transform `∫ g(x) sin⟪x,ω⟫ dx`. -/
def sinFT (g : V → ℝ) (ω : V) : ℝ := ∫ x, g x * Real.sin ⟪x, ω⟫

/-- Translation and dilation: `∫ g(λ⁻¹(x-a)) cos⟪x,ω⟫ dx = λ^n (cos⟪a,ω⟫ ĝ(λω) - sin⟪a,ω⟫ ğ(λω))`. -/
theorem integral_comp_shift_mul_cos {g : V → ℝ} (hg : Integrable g) {l : ℝ} (hl : 0 < l) (a ω : V) :
    ∫ x, g (l⁻¹ • (x - a)) * Real.cos ⟪x, ω⟫ =
      l ^ Module.finrank ℝ V * (Real.cos ⟪a, ω⟫ * cosFT g (l • ω) - Real.sin ⟪a, ω⟫ * sinFT g (l • ω)) := by
  have h1 := integral_sub_right_eq_self (μ := (volume : Measure V))
    (fun y => g (l⁻¹ • y) * Real.cos ⟪y + a, ω⟫) a
  simp only [sub_add_cancel] at h1
  rw [h1]
  have h2 := Measure.integral_comp_inv_smul_of_nonneg (volume : Measure V)
    (fun z => g z * Real.cos ⟪l • z + a, ω⟫) hl.le
  simp only [smul_inv_smul₀ hl.ne'] at h2
  rw [h2, smul_eq_mul]
  have e : ∀ z : V, g z * Real.cos ⟪l • z + a, ω⟫ =
      Real.cos ⟪a, ω⟫ * (g z * Real.cos ⟪z, l • ω⟫) - Real.sin ⟪a, ω⟫ * (g z * Real.sin ⟪z, l • ω⟫) := by
    intro z
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_right, Real.cos_add]; ring
  have hs : Integrable fun z => g z * Real.sin ⟪z, l • ω⟫ := by
    simpa using integrable_mul_sin hg (l • ω) 0
  have key : ∫ z, g z * Real.cos ⟪l • z + a, ω⟫ =
      Real.cos ⟪a, ω⟫ * cosFT g (l • ω) - Real.sin ⟪a, ω⟫ * sinFT g (l • ω) := by
    simp_rw [e]
    rw [integral_sub ((os_integrable_mul_cos' hg _).const_mul _) (hs.const_mul _), integral_const_mul,
      integral_const_mul, cosFT, sinFT]
  rw [key]

/-- **The symmetric pair** `x ↦ g(λ⁻¹(x-a)) + g(λ⁻¹(x+a))` has cosine transform `2 λ^n cos⟪a,ω⟫ ĝ(λω)`. -/
theorem integral_shift_pair_mul_cos {g : V → ℝ} (hg : Integrable g) {l : ℝ} (hl : 0 < l) (a ω : V) :
    ∫ x, (g (l⁻¹ • (x - a)) + g (l⁻¹ • (x + a))) * Real.cos ⟪x, ω⟫ =
      2 * l ^ Module.finrank ℝ V * Real.cos ⟪a, ω⟫ * cosFT g (l • ω) := by
  have hi : ∀ b : V, Integrable (fun x => g (l⁻¹ • (x - b)) * Real.cos ⟪x, ω⟫) := by
    intro b
    refine integrable_mul_of_bdd ?_ (by fun_prop) fun _ => abs_cos_le_one _
    exact (hg.comp_smul (inv_ne_zero hl.ne')).comp_sub_right b
  simp_rw [add_mul]
  rw [integral_add (hi a) (by simpa [sub_neg_eq_add] using hi (-a))]
  have h2 := integral_comp_shift_mul_cos hg hl (-a) ω
  simp only [sub_neg_eq_add, inner_neg_left, Real.cos_neg, Real.sin_neg] at h2
  rw [integral_comp_shift_mul_cos hg hl a ω, h2]
  ring

/-! ### Autocorrelation -/

/-- The autocorrelation `B = ψ ⋆ ψ`, `B(x) = ∫ ψ(t) ψ(x - t) dt` (for even `ψ` this is `∫ ψ(t) ψ(t - x) dt`). -/
def autocorr (ψ : V → ℝ) : V → ℝ := ψ ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] ψ

lemma autocorr_apply (ψ : V → ℝ) (x : V) : autocorr ψ x = ∫ t, ψ t * ψ (x - t) := rfl

lemma integrable_autocorr {ψ : V → ℝ} (hψ : Integrable ψ) : Integrable (autocorr ψ) :=
  hψ.integrable_convolution _ hψ

lemma continuous_autocorr {ψ : V → ℝ} (hc : Continuous ψ) (hs : HasCompactSupport ψ) :
    Continuous (autocorr ψ) :=
  hs.continuous_convolution_left _ hc hc.locallyIntegrable

lemma autocorr_even {ψ : V → ℝ} (heven : ∀ x, ψ (-x) = ψ x) (x : V) : autocorr ψ (-x) = autocorr ψ x := by
  rw [autocorr_apply, autocorr_apply]
  have h := integral_neg_eq_self (fun t => ψ t * ψ (-x - t)) (volume : Measure V)
  simp only [sub_neg_eq_add] at h
  rw [← h]
  congr 1; funext t
  rw [heven, show -x + t = -(x - t) by abel, heven]

lemma autocorr_eq_zero {ψ : V → ℝ} {ρ : ℝ} (hsupp : ∀ x, ψ x ≠ 0 → ‖x‖ < ρ) {x : V} (hx : 2 * ρ ≤ ‖x‖) :
    autocorr ψ x = 0 := by
  rw [autocorr_apply]
  have : (fun t => ψ t * ψ (x - t)) = fun _ => 0 := by
    funext t
    by_contra h
    have h1 := hsupp t (left_ne_zero_of_mul h)
    have h2 := hsupp (x - t) (right_ne_zero_of_mul h)
    have := norm_add_le t (x - t)
    rw [add_sub_cancel] at this
    linarith
  rw [this, integral_zero]

/-- **`B̂ = ψ̂²`**: the cosine transform of the autocorrelation of an even integrable `ψ` is `(ψ̂)² ≥ 0`. -/
theorem cosFT_autocorr {ψ : V → ℝ} (hψ : Integrable ψ) (heven : ∀ x, ψ (-x) = ψ x) (ω : V) :
    cosFT (autocorr ψ) ω = cosFT ψ ω ^ 2 := by
  set ψc : V → ℂ := fun x => (ψ x : ℂ)
  have hψc : Integrable ψc := hψ.ofReal (𝕜 := ℂ)
  have hconv : (fun x => (autocorr ψ x : ℂ)) = ψc ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] ψc := by
    funext x
    rw [convolution_def, autocorr_apply, ← integral_complex_ofReal]
    simp [ψc]
  have h := Real.fourier_mul_convolution_eq hψc hψc ((2 * π)⁻¹ • ω)
  rw [← hconv, ← paperFT_eq_fourier, ← paperFT_eq_fourier,
    paperFT_ofReal_eq_cosFT (integrable_autocorr hψ) (autocorr_even heven),
    paperFT_ofReal_eq_cosFT hψ heven] at h
  exact_mod_cast h.trans (sq _).symm

end GaussianLean

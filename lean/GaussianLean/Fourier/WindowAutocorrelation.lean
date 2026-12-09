import Mathlib
import GaussianLean.Fourier.LocalStationarity

/-!
# The window autocorrelation `P(m) = ∫ χ̂(η) conj χ̂(η-m) dη` by Fourier inversion
(paper: the definition of `ρ_χ` and `κ_χ` before Theorem `thm:clt`)

For `χ` continuous and integrable with `χ̂ = paperFT χ` integrable (e.g. `χ` smooth with compact support):

* `paperFT_inversion`: `∫ e^{i⟪η,x⟫} χ̂(η) dη = (2π)^n χ(x)` (`n = dim V`);
* `corrP_paperFT`: `P(m) = (2π)^n ∫ e^{-i⟪t,m⟫} |χ(t)|² dt`;
* `rhoSq_paperFT_ofReal`: for real `χ`, `|ρ(m)|² = |P(m)|²/P(0)² = |∫χ² e^{-i⟪m,t⟫}|² / (∫χ²)²`.

This identifies the `ρ` of `Fourier.LocalStationarity` (`rhoSq`, defined through `χ̂`) with the paper's
`ρ_χ(m) = ∫χ² e^{-im·t} / ∫χ²`.
-/

open Real MeasureTheory Complex
open scoped FourierTransform RealInnerProductSpace ComplexConjugate

set_option linter.unusedSectionVars false

noncomputable section

namespace GaussianLean

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- **Fourier inversion for `paperFT`**: `∫ e^{i⟪η,x⟫} χ̂(η) dη = (2π)^n χ(x)`. -/
theorem paperFT_inversion {χ : V → ℂ} (hc : Continuous χ) (hi : Integrable χ) (hF : Integrable (paperFT χ))
    (x : V) : ∫ η, cexp (↑⟪η, x⟫ * I) * paperFT χ η = (2 * π) ^ Module.finrank ℝ V * χ x := by
  have h2π : (0 : ℝ) < 2 * π := by positivity
  have hF1 : ∀ w, 𝓕 χ w = paperFT χ ((2 * π) • w) := by
    intro w
    rw [paperFT_eq_fourier, smul_smul, inv_mul_cancel₀ h2π.ne', one_smul]
  have hFi : Integrable (𝓕 χ) :=
    (hF.comp_smul h2π.ne').congr (Filter.Eventually.of_forall fun w => (hF1 w).symm)
  have hx := congrFun (hc.fourierInv_fourier_eq hi hFi) x
  rw [Real.fourierInv_eq'] at hx
  simp_rw [hF1] at hx
  have hcv := Measure.integral_comp_inv_smul_of_nonneg (volume : Measure V)
    (fun w : V => Complex.exp (↑(2 * π * ⟪w, x⟫) * I) • paperFT χ ((2 * π) • w)) h2π.le
  have e : ∀ ω : V, Complex.exp (↑(2 * π * ⟪(2 * π)⁻¹ • ω, x⟫) * I) • paperFT χ ((2 * π) • (2 * π)⁻¹ • ω)
      = Complex.exp (↑⟪ω, x⟫ * I) * paperFT χ ω := by
    intro ω
    rw [smul_smul, mul_inv_cancel₀ h2π.ne', one_smul, real_inner_smul_left, ← mul_assoc,
      mul_inv_cancel₀ h2π.ne', one_mul, smul_eq_mul]
  simp only [e] at hcv
  rw [hcv, hx, Complex.real_smul]
  push_cast; ring

lemma conj_paperFT (χ : V → ℂ) (ξ : V) :
    conj (paperFT χ ξ) = ∫ s, cexp (↑⟪s, ξ⟫ * I) * conj (χ s) := by
  rw [paperFT, ← integral_conj]
  congr 1; funext s
  rw [map_mul, ← Complex.exp_conj]
  congr 2
  simp [Complex.conj_ofReal]

/-- **The autocorrelation of `χ̂`**: `∫ χ̂(η) conj χ̂(η-m) dη = (2π)^n ∫ e^{-i⟪t,m⟫} χ(t) conj χ(t) dt`. -/
theorem corrP_paperFT {χ : V → ℂ} (hc : Continuous χ) (hi : Integrable χ) (hF : Integrable (paperFT χ))
    (m : V) : corrP (paperFT χ) m =
      (2 * π) ^ Module.finrank ℝ V * ∫ t, cexp (-(↑⟪t, m⟫ : ℂ) * I) * (χ t * conj (χ t)) := by
  unfold corrP
  have hint : Integrable (fun p : V × V => cexp (↑⟪p.1, p.2⟫ * I) * paperFT χ p.1 *
      (cexp (-(↑⟪p.2, m⟫ : ℂ) * I) * conj (χ p.2))) (volume.prod volume) := by
    refine Integrable.mono' (hF.norm.mul_prod hi.norm) ?_ (Filter.Eventually.of_forall fun p => ?_)
    · refine AEStronglyMeasurable.mul (AEStronglyMeasurable.mul ?_ hF.1.comp_fst)
        (AEStronglyMeasurable.mul ?_ (Complex.continuous_conj.comp_aestronglyMeasurable hi.1.comp_snd))
      · exact (by fun_prop : Continuous fun p : V × V => cexp (↑⟪p.1, p.2⟫ * I)).aestronglyMeasurable
      · exact (by fun_prop : Continuous fun p : V × V => cexp (-(↑⟪p.2, m⟫ : ℂ) * I)).aestronglyMeasurable
    · simp only [norm_mul, Complex.norm_exp, Complex.norm_conj]
      simp
  calc ∫ η, paperFT χ η * conj (paperFT χ (η - m))
      = ∫ η, ∫ s, cexp (↑⟪η, s⟫ * I) * paperFT χ η * (cexp (-(↑⟪s, m⟫ : ℂ) * I) * conj (χ s)) := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun η => ?_)
        simp only
        rw [conj_paperFT, ← integral_const_mul]
        refine integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
        simp only
        have : cexp (↑⟪s, η - m⟫ * I) = cexp (↑⟪η, s⟫ * I) * cexp (-(↑⟪s, m⟫ : ℂ) * I) := by
          rw [← Complex.exp_add, inner_sub_right, real_inner_comm s η]; push_cast; ring_nf
        rw [this]; ring
    _ = ∫ s, ∫ η, cexp (↑⟪η, s⟫ * I) * paperFT χ η * (cexp (-(↑⟪s, m⟫ : ℂ) * I) * conj (χ s)) :=
        integral_integral_swap hint
    _ = ∫ s, (2 * π) ^ Module.finrank ℝ V * (cexp (-(↑⟪s, m⟫ : ℂ) * I) * (χ s * conj (χ s))) := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
        simp only
        rw [integral_mul_const, paperFT_inversion hc hi hF]; ring
    _ = _ := integral_const_mul _ _

/-- **`|ρ(m)|²` for a real taper**: `|P(m)|²/P(0)² = |∫χ² e^{-i⟪m,t⟫}|²/(∫χ²)²`. -/
theorem rhoSq_paperFT_ofReal {χ : V → ℝ} (hc : Continuous χ) (hi : Integrable χ)
    (hF : Integrable (paperFT fun t => (χ t : ℂ))) (m : V) :
    rhoSq (paperFT fun t => (χ t : ℂ)) m =
      ‖∫ t, ((χ t ^ 2 : ℝ) : ℂ) * cexp (-(↑⟪m, t⟫ : ℂ) * I)‖ ^ 2 / (∫ t, χ t ^ 2) ^ 2 := by
  have hcC : Continuous fun t => (χ t : ℂ) := Complex.continuous_ofReal.comp hc
  have hiC : Integrable fun t => (χ t : ℂ) := hi.ofReal
  have hsq : ∀ t, (χ t : ℂ) * conj (χ t : ℂ) = ((χ t ^ 2 : ℝ) : ℂ) := fun t => by
    rw [Complex.conj_ofReal]; push_cast; ring
  have hP := corrP_paperFT hcC hiC hF m
  have hP0 := corrP_paperFT hcC hiC hF 0
  rw [corrP_zero] at hP0
  simp only [hsq, inner_zero_right, Complex.ofReal_zero, neg_zero, zero_mul, Complex.exp_zero, one_mul,
    integral_complex_ofReal] at hP0
  have hP0' : ∫ η, ‖paperFT (fun t => (χ t : ℂ)) η‖ ^ 2 = (2 * π) ^ Module.finrank ℝ V * ∫ t, χ t ^ 2 := by
    exact_mod_cast hP0
  unfold rhoSq
  rw [hP, hP0', norm_mul]
  simp only [hsq]
  have h2 : (0 : ℝ) < (2 * π) ^ Module.finrank ℝ V := by positivity
  rw [show ‖((2 * π : ℂ)) ^ Module.finrank ℝ V‖ = (2 * π) ^ Module.finrank ℝ V by
    rw [norm_pow]; congr 1; rw [show (2 * π : ℂ) = ((2 * π : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]]
  have e : ∫ t, cexp (-(↑⟪t, m⟫ : ℂ) * I) * ((χ t ^ 2 : ℝ) : ℂ) =
      ∫ t, ((χ t ^ 2 : ℝ) : ℂ) * cexp (-(↑⟪m, t⟫ : ℂ) * I) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    simp only; rw [real_inner_comm, mul_comm]
  rw [e]
  by_cases h0 : ∫ t, χ t ^ 2 = 0
  · simp [h0]
  · field_simp
    simp only [mul_comm I]

end GaussianLean

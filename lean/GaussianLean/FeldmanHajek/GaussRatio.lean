import Mathlib

/-!
# Likelihood ratio of two centred real Gaussians (Feldman–Hájek, layer 2)

`N(0, v)` has density `gaussRatio σ v x = √(σ/v) · exp(x²/2 · (1/σ - 1/v))` with respect to `N(0, σ)`, and its
second moment under `N(0, σ)` is `∫ gaussRatio² dN(0,σ) = (1 - (v/σ - 1)²)^{-1/2}` when `v < 2σ`
(infinite otherwise). For `(v/σ - 1)² ≤ 1/2` this is at most `exp(2 (v/σ - 1)²)`.
These are the one-dimensional inputs of the L²-bounded likelihood-ratio martingale.
-/

namespace GaussianLean

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal

/-- Density of `N(0, v)` with respect to `N(0, σ)`. -/
noncomputable def gaussRatio (σ v : ℝ) (x : ℝ) : ℝ := Real.sqrt (σ / v) * Real.exp (x ^ 2 / 2 * (1 / σ - 1 / v))

lemma gaussRatio_nonneg (σ v x : ℝ) : 0 ≤ gaussRatio σ v x :=
  mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le

@[fun_prop]
lemma measurable_gaussRatio (σ v : ℝ) : Measurable (gaussRatio σ v) := by
  unfold gaussRatio; fun_prop

lemma gaussRatio_self {σ : ℝ} (hσ : σ ≠ 0) (x : ℝ) : gaussRatio σ σ x = 1 := by
  simp [gaussRatio, div_self hσ]

/-- `N(0, v) = gaussRatio σ v · N(0, σ)`. -/
theorem gaussianReal_eq_withDensity_gaussRatio {σ v : ℝ≥0} (hσ : σ ≠ 0) (hv : v ≠ 0) :
    gaussianReal 0 v = (gaussianReal 0 σ).withDensity (fun x => ENNReal.ofReal (gaussRatio σ v x)) := by
  rw [gaussianReal_of_var_ne_zero 0 hv, gaussianReal_of_var_ne_zero 0 hσ,
    ← withDensity_mul _ (measurable_gaussianPDF _ _) (measurable_gaussRatio _ _).ennreal_ofReal]
  congr 1
  funext x
  simp only [Pi.mul_apply, gaussianPDF]
  rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
  congr 1
  have hσ' : (0 : ℝ) < σ := lt_of_le_of_ne σ.2 (by exact_mod_cast hσ.symm)
  have hv' : (0 : ℝ) < v := lt_of_le_of_ne v.2 (by exact_mod_cast hv.symm)
  simp only [gaussianPDFReal, gaussRatio, sub_zero]
  have hs : Real.sqrt (2 * π * σ) = Real.sqrt (2 * π) * Real.sqrt σ := Real.sqrt_mul (by positivity) _
  have hs' : Real.sqrt (2 * π * v) = Real.sqrt (2 * π) * Real.sqrt v := Real.sqrt_mul (by positivity) _
  have hq : Real.sqrt (σ / v) = Real.sqrt σ / Real.sqrt v := Real.sqrt_div hσ'.le _
  have he : Real.exp (-x ^ 2 / (2 * σ)) * Real.exp (x ^ 2 / 2 * (1 / σ - 1 / v)) =
      Real.exp (-x ^ 2 / (2 * v)) := by
    rw [← Real.exp_add]; congr 1; field_simp; ring
  have h1 : 0 < Real.sqrt σ := Real.sqrt_pos.2 hσ'
  have h2 : 0 < Real.sqrt v := Real.sqrt_pos.2 hv'
  have h3 : 0 < Real.sqrt (2 * π) := Real.sqrt_pos.2 (by positivity)
  rw [hs, hs', hq, ← he]
  field_simp

/-- Second moment of the Gaussian likelihood ratio. -/
theorem lintegral_gaussRatio_sq {σ v : ℝ≥0} (hσ : σ ≠ 0) (hv : v ≠ 0) (hlt : (v : ℝ) < 2 * σ) :
    ∫⁻ x, ENNReal.ofReal (gaussRatio σ v x) ^ 2 ∂gaussianReal 0 σ =
      ENNReal.ofReal (1 / Real.sqrt (1 - ((v : ℝ) / σ - 1) ^ 2)) := by
  have hσ' : (0 : ℝ) < σ := lt_of_le_of_ne σ.2 (by exact_mod_cast hσ.symm)
  have hv' : (0 : ℝ) < v := lt_of_le_of_ne v.2 (by exact_mod_cast hv.symm)
  set K : ℝ := (Real.sqrt (2 * π * σ))⁻¹ * (σ / v) with hK
  set c : ℝ := 1 / v - 1 / (2 * σ) with hc
  have hc0 : 0 < c := by
    rw [hc, sub_pos]; exact one_div_lt_one_div_of_lt hv' hlt
  have hK0 : 0 ≤ K := by positivity
  rw [gaussianReal_of_var_ne_zero 0 hσ, lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF _ _)
    ((measurable_gaussRatio _ _).ennreal_ofReal.pow_const 2)]
  have hpt : ∀ x, (gaussianPDF 0 σ * fun x => ENNReal.ofReal (gaussRatio σ v x) ^ 2) x =
      ENNReal.ofReal (K * Real.exp (-c * x ^ 2)) := by
    intro x
    simp only [Pi.mul_apply, gaussianPDF]
    rw [← ENNReal.ofReal_pow (gaussRatio_nonneg _ _ _), ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
    congr 1
    simp only [gaussianPDFReal, gaussRatio, sub_zero, mul_pow]
    rw [Real.sq_sqrt (by positivity), ← Real.exp_natCast_mul]
    have : Real.exp (-x ^ 2 / (2 * σ)) * Real.exp (((2 : ℕ) : ℝ) * (x ^ 2 / 2 * (1 / σ - 1 / v))) =
        Real.exp (-c * x ^ 2) := by
      rw [← Real.exp_add]; congr 1; rw [hc]; field_simp; ring
    rw [hK, ← this]; ring
  rw [lintegral_congr hpt, ← ofReal_integral_eq_lintegral_ofReal
    ((integrable_exp_neg_mul_sq hc0).const_mul K) (ae_of_all _ fun x => by positivity),
    integral_const_mul, integral_gaussian]
  congr 1
  -- algebra: `K √(π/c) = 1/√(1 - (v/σ - 1)²)`
  have hA : 0 < 1 - ((v : ℝ) / σ - 1) ^ 2 := by
    have : (v : ℝ) / σ < 2 := by rw [div_lt_iff₀ hσ']; linarith
    have : 0 < (v : ℝ) / σ := by positivity
    nlinarith
  have hL : K * Real.sqrt (π / c) = Real.sqrt (K ^ 2 * (π / c)) := by
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hK0]
  rw [hL, one_div, ← Real.sqrt_inv]
  congr 1
  rw [hK, mul_pow, inv_pow, Real.sq_sqrt (by positivity), hc]
  have hden : (0 : ℝ) < 2 * σ - v := by linarith
  have h4 : (v : ℝ) * σ * 2 - v ^ 2 ≠ 0 := by nlinarith
  have h5 : (σ : ℝ) * 2 - v ≠ 0 := by linarith
  field_simp
  ring_nf
  field_simp

/-- `1/√(1 - t) ≤ exp(2t)` for `0 ≤ t ≤ 1/2`. -/
lemma one_div_sqrt_one_sub_le_exp {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1 / 2) :
    1 / Real.sqrt (1 - t) ≤ Real.exp (2 * t) := by
  have hpos : 0 < 1 - t := by linarith
  have hs : 1 - t ≤ Real.sqrt (1 - t) := by
    have := Real.sqrt_le_sqrt (show (1 - t) * (1 - t) ≤ 1 - t by nlinarith)
    rwa [Real.sqrt_mul_self hpos.le] at this
  calc 1 / Real.sqrt (1 - t) ≤ 1 / (1 - t) := one_div_le_one_div_of_le hpos hs
    _ ≤ 1 + 2 * t := by rw [div_le_iff₀ hpos]; nlinarith
    _ ≤ Real.exp (2 * t) := by linarith [Real.add_one_le_exp (2 * t)]

/-- Second moment bound used for the martingale: `∫ gaussRatio² dN(0,σ) ≤ exp(2 (v/σ - 1)²)` when
`(v/σ - 1)² ≤ 1/2`. -/
theorem lintegral_gaussRatio_sq_le {σ v : ℝ≥0} (hσ : σ ≠ 0) (hv : v ≠ 0)
    (h : ((v : ℝ) / σ - 1) ^ 2 ≤ 1 / 2) :
    ∫⁻ x, ENNReal.ofReal (gaussRatio σ v x) ^ 2 ∂gaussianReal 0 σ ≤
      ENNReal.ofReal (Real.exp (2 * ((v : ℝ) / σ - 1) ^ 2)) := by
  have hσ' : (0 : ℝ) < σ := lt_of_le_of_ne σ.2 (by exact_mod_cast hσ.symm)
  have hlt : (v : ℝ) < 2 * σ := by
    have : (v : ℝ) / σ < 2 := by nlinarith
    rw [div_lt_iff₀ hσ'] at this; linarith
  rw [lintegral_gaussRatio_sq hσ hv hlt]
  exact ENNReal.ofReal_le_ofReal (one_div_sqrt_one_sub_le_exp (sq_nonneg _) h)

end GaussianLean

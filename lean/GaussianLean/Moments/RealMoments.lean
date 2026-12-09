import Mathlib

/-!
# Second and fourth moments of a real Gaussian (paper: Lemma `lem:qf`, its one-dimensional moment facts)

For `X ~ N(0, v)` (`gaussianReal 0 v`): `E X² = v`, `E X⁴ = 3 v²`, `Var(X²) = 2 v²`. These are the moments of
`ζ² - 1`, `ζ ~ N(0,1)`, used in the proof of Lemma `lem:qf` (mean and variance of `∑ τᵢ (ζᵢ² - 1)`).
-/

open MeasureTheory ProbabilityTheory Real
open scoped NNReal ENNReal

namespace GaussianLean

private lemma hasDerivAt_gexp (v t : ℝ) :
    HasDerivAt (fun t => rexp (v * t ^ 2 / 2)) (v * t * rexp (v * t ^ 2 / 2)) t := by
  have h : HasDerivAt (fun t : ℝ => v * t ^ 2 / 2) (v * t) t := by
    have := ((hasDerivAt_pow 2 t).const_mul v).div_const 2
    convert this using 1; push_cast; ring
  convert h.exp using 1; ring

/-- The fourth derivative of `t ↦ exp(v t²/2)` at `0` is `3 v²`. -/
lemma iteratedDeriv_four_gexp (v : ℝ) :
    iteratedDeriv 4 (fun t => rexp (v * t ^ 2 / 2)) 0 = 3 * v ^ 2 := by
  set f := fun t : ℝ => rexp (v * t ^ 2 / 2) with hf
  have d1 : deriv f = fun t => v * t * f t := funext fun t => (hasDerivAt_gexp v t).deriv
  have d2 : deriv (fun t => v * t * f t) = fun t => (v + v ^ 2 * t ^ 2) * f t := by
    funext t
    have := ((hasDerivAt_id' t).const_mul v).fun_mul (hasDerivAt_gexp v t)
    rw [this.deriv]; simp only [f]; ring
  have d3 : deriv (fun t => (v + v ^ 2 * t ^ 2) * f t) =
      fun t => (3 * v ^ 2 * t + v ^ 3 * t ^ 3) * f t := by
    funext t
    have h1 := ((hasDerivAt_pow 2 t).const_mul (v ^ 2)).const_add v
    have := h1.fun_mul (hasDerivAt_gexp v t)
    rw [this.deriv]; simp only [f]; push_cast; ring
  have d4 : deriv (fun t => (3 * v ^ 2 * t + v ^ 3 * t ^ 3) * f t) 0 = 3 * v ^ 2 := by
    have h1 := ((hasDerivAt_id' (0:ℝ)).const_mul (3 * v ^ 2)).fun_add
      ((hasDerivAt_pow 3 (0:ℝ)).const_mul (v ^ 3))
    have := h1.fun_mul (hasDerivAt_gexp v 0)
    rw [this.deriv]; simp
  simp only [iteratedDeriv_succ, iteratedDeriv_zero]
  rw [d1, d2, d3, d4]

/-- `E X⁴ = 3 v²` for `X ~ N(0, v)`. -/
theorem integral_pow_four_gaussianReal (v : ℝ≥0) :
    ∫ x, x ^ 4 ∂gaussianReal 0 v = 3 * (v : ℝ) ^ 2 := by
  have h := iteratedDeriv_mgf_zero (X := fun x : ℝ => x) (μ := gaussianReal 0 v) (by simp) 4
  rw [mgf_fun_id_gaussianReal] at h
  simp only [zero_mul, zero_add] at h
  rw [iteratedDeriv_four_gexp] at h
  rw [h]; simp

/-- `E X² = v` for `X ~ N(0, v)`. -/
theorem integral_sq_gaussianReal (v : ℝ≥0) :
    ∫ x, x ^ 2 ∂gaussianReal 0 v = v := by
  have h := variance_fun_id_gaussianReal (μ := 0) (v := v)
  rw [variance_eq_integral measurable_id'.aemeasurable] at h
  simpa using h

/-- All polynomial moments are integrable. -/
lemma integrable_pow_gaussianReal (v : ℝ≥0) (k : ℕ) :
    Integrable (fun x : ℝ => x ^ k) (gaussianReal 0 v) := by
  have h : MemLp (fun x : ℝ => x) ((k : ℝ≥0) : ℝ≥0∞) (gaussianReal 0 v) := memLp_id_gaussianReal (k : ℝ≥0)
  have h' : Integrable (fun x : ℝ => ‖x‖ ^ k) (gaussianReal 0 v) := by
    have := h.integrable_norm_pow' (p := k); simpa using this
  refine h'.mono' (by fun_prop) (Filter.Eventually.of_forall fun x => ?_)
  simp [norm_pow]

lemma memLp_sq_gaussianReal (v : ℝ≥0) : MemLp (fun x : ℝ => x ^ 2) 2 (gaussianReal 0 v) := by
  rw [memLp_two_iff_integrable_sq (by fun_prop)]
  simp_rw [← pow_mul]; exact integrable_pow_gaussianReal v _

/-- `Var(X²) = 2 v²` for `X ~ N(0, v)`. -/
theorem variance_sq_gaussianReal (v : ℝ≥0) :
    Var[fun x => x ^ 2; gaussianReal 0 v] = 2 * (v : ℝ) ^ 2 := by
  rw [variance_eq_sub (memLp_sq_gaussianReal v)]
  simp only [Pi.pow_apply]
  have h4 : ∫ x, (x ^ 2) ^ 2 ∂gaussianReal 0 v = 3 * (v : ℝ) ^ 2 := by
    simp_rw [← pow_mul]; exact integral_pow_four_gaussianReal v
  rw [h4, integral_sq_gaussianReal]; ring

end GaussianLean

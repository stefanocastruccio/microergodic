import Mathlib

/-!
# Linear images of multivariate Gaussian laws

`(multivariateGaussian 0 S).map M = multivariateGaussian 0 (M S Mᵀ)` for a matrix `M` acting on `EuclideanSpace ℝ ι`.
-/

namespace GaussianLean

open MeasureTheory ProbabilityTheory Matrix Complex
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E]
  [BorelSpace E]

/-- Characteristic function of a linear image: `φ_{L_*μ}(t) = φ_μ(L† t)`. -/
theorem charFun_map_clm (μ : Measure E) (L : E →L[ℝ] E) (t : E) :
    charFun (μ.map L) t = charFun μ (ContinuousLinearMap.adjoint L t) := by
  rw [charFun_apply, charFun_apply, integral_map L.measurable.aemeasurable (by fun_prop)]
  congr 1
  funext x
  rw [ContinuousLinearMap.adjoint_inner_right]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem map_multivariateGaussian (S M : Matrix ι ι ℝ) (hS : S.PosSemidef) :
    (multivariateGaussian 0 S).map (toEuclideanCLM (𝕜 := ℝ) M) = multivariateGaussian 0 (M * S * Mᵀ) := by
  have hS' : (M * S * Mᵀ).PosSemidef := by
    simpa [conjTranspose_eq_transpose_of_trivial] using hS.mul_mul_conjTranspose_same M
  apply Measure.ext_of_charFun
  ext t
  rw [charFun_map_clm, charFun_multivariateGaussian hS, charFun_multivariateGaussian hS']
  congr 1
  have hadj : ContinuousLinearMap.adjoint (toEuclideanCLM (𝕜 := ℝ) M) = toEuclideanCLM (𝕜 := ℝ) Mᵀ := by
    rw [← ContinuousLinearMap.star_eq_adjoint, ← map_star]
    simp [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
  rw [hadj]
  simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub]
  congr 2
  have ht : (toEuclideanCLM (𝕜 := ℝ) Mᵀ t).ofLp = Mᵀ *ᵥ t.ofLp := by
    conv_lhs => rw [← WithLp.toLp_ofLp (p := 2) t]
    rw [toEuclideanCLM_toLp]
  rw [ht, mulVec_transpose, dotProduct_mulVec, vecMul_vecMul, ← dotProduct_mulVec, ← mulVec_transpose,
    mulVec_mulVec]

open scoped NNReal in
/-- A Gaussian vector with diagonal covariance has independent real Gaussian coordinates. -/
theorem multivariateGaussian_diagonal (d : ι → ℝ≥0) :
    multivariateGaussian 0 (diagonal fun i => (d i : ℝ)) =
      (Measure.pi fun i => gaussianReal 0 (d i)).map (WithLp.toLp 2) := by
  have hd : (diagonal fun i => (d i : ℝ)).PosSemidef := by
    rw [posSemidef_diagonal_iff]; intro i; exact (d i).2
  apply Measure.ext_of_charFun (E := EuclideanSpace ℝ ι)
  ext t
  rw [charFun_multivariateGaussian hd]
  simp_rw [charFun_pi, charFun_gaussianReal, ← exp_sum]
  congr 1
  simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub, mulVec_diagonal, dotProduct]
  push_cast
  rw [Finset.sum_div, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

end GaussianLean

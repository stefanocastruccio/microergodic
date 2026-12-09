import Mathlib
import GaussianLean.PeriodogramRegression.Coefficients

/-!
# Rectangular linear images of centred Gaussian vectors, and the law of `(Re X, Im X)`

* `charFun_map_clm'`: `φ_{L_*μ}(t) = φ_μ(L†t)` for `L : E →L[ℝ] F`;
* `map_multivariateGaussian_rect`: for `A ∈ ℝ^{m×n}`, `(N(0,S)).map A = N(0, ASAᵀ)` on Euclidean spaces;
* `coefMat w`, `map_coefMat`: the map `x ↦ (Re X, Im X)` of a complex linear functional `X = ∑_t w_t x_t`, its image
  law `N(0, S_w)` with `S_w = [[rᵀSr, rᵀSi], [iᵀSr, iᵀSi]]`, and `|(Re X, Im X)|² = |X|²`.
-/

open MeasureTheory ProbabilityTheory Matrix Complex
open scoped RealInnerProductSpace

namespace GaussianLean

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E]
  [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F] [MeasurableSpace F]
  [BorelSpace F]

/-- Characteristic function of a linear image between two spaces: `φ_{L_*μ}(t) = φ_μ(L†t)`. -/
theorem charFun_map_clm' (μ : Measure E) (L : E →L[ℝ] F) (t : F) :
    charFun (μ.map L) t = charFun μ (ContinuousLinearMap.adjoint L t) := by
  rw [charFun_apply, charFun_apply, integral_map L.measurable.aemeasurable (by fun_prop)]
  congr 1
  funext x
  rw [ContinuousLinearMap.adjoint_inner_right]

variable {m n : ℕ}

/-- The continuous linear map of a rectangular matrix between Euclidean spaces. -/
noncomputable def rectCLM (A : Matrix (Fin m) (Fin n) ℝ) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A)

lemma rectCLM_apply (A : Matrix (Fin m) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    (rectCLM A x).ofLp = A *ᵥ x.ofLp := by
  simp [rectCLM, Matrix.ofLp_toLpLin]

lemma adjoint_rectCLM (A : Matrix (Fin m) (Fin n) ℝ) :
    ContinuousLinearMap.adjoint (rectCLM A) = rectCLM Aᵀ := by
  refine ((ContinuousLinearMap.eq_adjoint_iff (rectCLM Aᵀ) (rectCLM A)).2 fun x y => ?_).symm
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct, rectCLM_apply,
    rectCLM_apply]
  simp only [star_trivial]
  rw [dotProduct_mulVec, ← mulVec_transpose, transpose_transpose, dotProduct_comm]

/-- **Rectangular linear images of centred Gaussians**: `(N(0,S)).map A = N(0, ASAᵀ)`. -/
theorem map_multivariateGaussian_rect (S : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (hS : S.PosSemidef) :
    (multivariateGaussian 0 S).map (rectCLM A) = multivariateGaussian 0 (A * S * Aᵀ) := by
  have hS' : (A * S * Aᵀ).PosSemidef := by
    simpa [conjTranspose_eq_transpose_of_trivial] using hS.mul_mul_conjTranspose_same A
  apply Measure.ext_of_charFun
  ext t
  rw [charFun_map_clm', charFun_multivariateGaussian hS, charFun_multivariateGaussian hS', adjoint_rectCLM]
  simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub]
  congr 3
  rw [rectCLM_apply, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec t A, ← mulVec_transpose]

/-- The matrix of `x ↦ (Re X, Im X)`, `X = ∑_t w_t x_t`. -/
def coefMat (w : Fin n → ℂ) : Matrix (Fin 2) (Fin n) ℝ := Matrix.of ![reV w, imV w]

lemma norm_rectCLM_coefMat_sq (w : Fin n → ℂ) (x : EuclideanSpace ℝ (Fin n)) :
    ‖rectCLM (coefMat w) x‖ ^ 2 = Complex.normSq (coefVal w x.ofLp) := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _), Fin.sum_univ_two,
    Complex.normSq_apply, coefVal_re, coefVal_im]
  simp only [Real.norm_eq_abs, sq_abs, rectCLM_apply, coefMat, mulVec, dotProduct, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  ring

lemma coefMat_cov_00 (S : Matrix (Fin n) (Fin n) ℝ) (w : Fin n → ℂ) :
    (coefMat w * S * (coefMat w)ᵀ) 0 0 = bil S (reV w) (reV w) := by
  rw [bil_eq_vecMul]
  simp only [Matrix.mul_apply, transpose_apply, coefMat, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, vecMul, dotProduct]

lemma coefMat_cov_11 (S : Matrix (Fin n) (Fin n) ℝ) (w : Fin n → ℂ) :
    (coefMat w * S * (coefMat w)ᵀ) 1 1 = bil S (imV w) (imV w) := by
  rw [bil_eq_vecMul]
  simp only [Matrix.mul_apply, transpose_apply, coefMat, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, vecMul, dotProduct]

lemma coefMat_cov_01 (S : Matrix (Fin n) (Fin n) ℝ) (w : Fin n → ℂ) :
    (coefMat w * S * (coefMat w)ᵀ) 0 1 = bil S (reV w) (imV w) := by
  rw [bil_eq_vecMul]
  simp only [Matrix.mul_apply, transpose_apply, coefMat, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, vecMul, dotProduct]

/-- `v = S_{00} + S_{11} = Re Σ`, and `|S_{00} - S_{11}| + 2|S_{01}| ≤ 2|Π|` (`S` symmetric). -/
lemma coefMat_cov_bounds {S : Matrix (Fin n) (Fin n) ℝ} (hS : Sᵀ = S) (w : Fin n → ℂ) :
    (coefMat w * S * (coefMat w)ᵀ) 0 0 + (coefMat w * S * (coefMat w)ᵀ) 1 1 = (coefCov S w w).re ∧
    |(coefMat w * S * (coefMat w)ᵀ) 0 0 - (coefMat w * S * (coefMat w)ᵀ) 1 1| +
      2 * |(coefMat w * S * (coefMat w)ᵀ) 0 1| ≤ 2 * ‖coefPCov S w w‖ := by
  rw [coefMat_cov_00, coefMat_cov_11, coefMat_cov_01, coefCov_re]
  refine ⟨rfl, ?_⟩
  have h1 : |bil S (reV w) (reV w) - bil S (imV w) (imV w)| ≤ ‖coefPCov S w w‖ := by
    rw [← coefPCov_re]; exact Complex.abs_re_le_norm _
  have h2 : 2 * |bil S (reV w) (imV w)| ≤ ‖coefPCov S w w‖ := by
    have e : (coefPCov S w w).im = 2 * bil S (reV w) (imV w) := by
      rw [coefPCov_im, bil_comm hS]; ring
    have := Complex.abs_im_le_norm (coefPCov S w w)
    rw [e, abs_mul, abs_two] at this
    exact this
  linarith

end GaussianLean

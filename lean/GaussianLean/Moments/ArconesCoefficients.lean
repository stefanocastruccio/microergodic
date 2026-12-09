import Mathlib
import GaussianLean.Moments.ArconesPair
import GaussianLean.PeriodogramRegression.LinearStatistics

/-!
# Arcones' inequality for two linear coefficients of a Gaussian vector

For `y ~ N(0, S)` in `ℝⁿ` (`S` positive semidefinite) and complex weights `w₁, w₂`, the coefficients
`X_i = ∑_t w_i(t)y_t` (`coefVal`):

* `gaussPair_coefPairLaw`: the law of `(X₁, X₂)` on `ℂ × ℂ` is a centered Gaussian pair (`GaussPair`), with
  `E|X₁|² = Re Σ₁₁`, `E X₁ conj X₂ = Σ₁₂`, `E X₁X₂ = Π₁₂` (`coefCov`, `coefPCov`);
* `cov_log_coefVal_eq_zero`: if `Σ₁₂ = Π₁₂ = 0` then `Cov(log|X₁|², log|X₂|²) = 0` (uncorrelated jointly Gaussian
  vectors are independent);
* `abs_cov_log_coefVal_le`: **Arcones' inequality**: if `v_i - |Π_ii| ≥ θv_i` (`v_i = Re Σ_ii > 0`), then
  `|Cov(log|X₁|², log|X₂|²)| ≤ C_θ(|Σ₁₂| + |Π₁₂|)²/(v₁v₂)`, `C_θ = 8/θ² + 4V_θ/θ²`.

Without the non-degeneracy `v_i - |Π_ii| ≥ θv_i` no uniform constant exists: for `X₁ = U + iεW`, `X₂ = V + iεW`
(`U, V, W` independent standard), `(|Σ₁₂| + |Π₁₂|)²/(v₁v₂) = O(ε⁴)` while `Cov(log|X₁|², log|X₂|²) ≍ ε²`.
-/

open MeasureTheory ProbabilityTheory Matrix Finset Filter
open scoped ComplexConjugate

namespace GaussianLean

set_option linter.unusedSectionVars false

variable {n : ℕ}

/-! ### Moments of linear functionals of `N(0, S)` -/

lemma hasGaussianLaw_dot (S : Matrix (Fin n) (Fin n) ℝ) (a : Fin n → ℝ) :
    HasGaussianLaw (fun y : EuclideanSpace ℝ (Fin n) => a ⬝ᵥ y.ofLp) (multivariateGaussian 0 S) := by
  have hid := IsGaussian.hasGaussianLaw_id (μ := multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) S)
  have h := hid.map_fun (innerSL ℝ (WithLp.toLp 2 a : EuclideanSpace ℝ (Fin n)))
  convert h using 1
  funext y
  simp [PiLp.inner_apply, dotProduct, mul_comm]

lemma memLp_dot (S : Matrix (Fin n) (Fin n) ℝ) (a : Fin n → ℝ) :
    MemLp (fun y : EuclideanSpace ℝ (Fin n) => a ⬝ᵥ y.ofLp) 2 (multivariateGaussian 0 S) :=
  (hasGaussianLaw_dot S a).memLp_two

lemma integral_dot (S : Matrix (Fin n) (Fin n) ℝ) (a : Fin n → ℝ) :
    ∫ y, a ⬝ᵥ y.ofLp ∂(multivariateGaussian 0 S) = 0 := by
  have e : (fun y : EuclideanSpace ℝ (Fin n) => a ⬝ᵥ y.ofLp) =
      fun y => inner ℝ (WithLp.toLp 2 a : EuclideanSpace ℝ (Fin n)) y := by
    funext y; simp [PiLp.inner_apply, dotProduct, mul_comm]
  rw [e]
  have := integral_inner (𝕜 := ℝ) (IsGaussian.integrable_id (μ := multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) S))
    (WithLp.toLp 2 a : EuclideanSpace ℝ (Fin n))
  simp only [id] at this
  rw [this, integral_id_multivariateGaussian, inner_zero_right]

lemma dot_mulVec_eq_bil (S : Matrix (Fin n) (Fin n) ℝ) (a b : Fin n → ℝ) : a ⬝ᵥ S *ᵥ b = bil S a b := by
  simp only [dotProduct, mulVec, bil, Finset.mul_sum]
  exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun u _ => by ring

/-- `Cov(a·y, b·y) = aᵀSb`. -/
lemma cov_dot (hS : S.PosSemidef) (a b : Fin n → ℝ) :
    cov[fun y : EuclideanSpace ℝ (Fin n) => a ⬝ᵥ y.ofLp, fun y => b ⬝ᵥ y.ofLp; multivariateGaussian 0 S] =
      bil S a b := by
  have ea : (fun y : EuclideanSpace ℝ (Fin n) => a ⬝ᵥ y.ofLp) =
      fun y => inner ℝ (WithLp.toLp 2 a : EuclideanSpace ℝ (Fin n)) y := by
    funext y; simp [PiLp.inner_apply, dotProduct, mul_comm]
  have eb : (fun y : EuclideanSpace ℝ (Fin n) => b ⬝ᵥ y.ofLp) =
      fun y => inner ℝ (WithLp.toLp 2 b : EuclideanSpace ℝ (Fin n)) y := by
    funext y; simp [PiLp.inner_apply, dotProduct, mul_comm]
  rw [ea, eb, ← covarianceBilin_apply_eq_cov IsGaussian.memLp_two_id,
    covarianceBilin_multivariateGaussian hS, ← dot_mulVec_eq_bil]

/-- `E(a·y)(b·y) = aᵀSb`. -/
lemma integral_dot_mul_dot (hS : S.PosSemidef) (a b : Fin n → ℝ) :
    ∫ y, (a ⬝ᵥ y.ofLp) * (b ⬝ᵥ y.ofLp) ∂(multivariateGaussian 0 S) = bil S a b := by
  have h := covariance_eq_sub (memLp_dot S a) (memLp_dot S b)
  rw [cov_dot hS, integral_dot, integral_dot, mul_zero, sub_zero] at h
  rw [h]; rfl

lemma integrable_dot_mul_dot (S : Matrix (Fin n) (Fin n) ℝ) (a b : Fin n → ℝ) :
    Integrable (fun y : EuclideanSpace ℝ (Fin n) => (a ⬝ᵥ y.ofLp) * (b ⬝ᵥ y.ofLp)) (multivariateGaussian 0 S) :=
  (memLp_dot S a).integrable_mul (memLp_dot S b)

/-! ### The pair of coefficients -/

lemma continuous_coefVal (w : Fin n → ℂ) :
    Continuous fun y : EuclideanSpace ℝ (Fin n) => coefVal w y.ofLp := by
  unfold coefVal
  exact continuous_finsetSum _ fun i _ => continuous_const.mul
    (Complex.continuous_ofReal.comp ((continuous_apply i).comp (PiLp.continuous_ofLp 2 _)))

/-- `y ↦ (X₁, X₂)`. -/
def coefPair (w₁ w₂ : Fin n → ℂ) (y : EuclideanSpace ℝ (Fin n)) : ℂ × ℂ := (coefVal w₁ y.ofLp, coefVal w₂ y.ofLp)

lemma continuous_coefPair (w₁ w₂ : Fin n → ℂ) : Continuous (coefPair w₁ w₂) :=
  (continuous_coefVal w₁).prodMk (continuous_coefVal w₂)

/-- The law of `(X₁, X₂)`. -/
noncomputable def coefPairLaw (S : Matrix (Fin n) (Fin n) ℝ) (w₁ w₂ : Fin n → ℂ) : Measure (ℂ × ℂ) :=
  (multivariateGaussian 0 S).map (coefPair w₁ w₂)

instance (S : Matrix (Fin n) (Fin n) ℝ) (w₁ w₂ : Fin n → ℂ) : IsProbabilityMeasure (coefPairLaw S w₁ w₂) :=
  (Measure.isProbabilityMeasure_map_iff (continuous_coefPair w₁ w₂).aemeasurable).2 inferInstance

lemma integral_coefPairLaw (S : Matrix (Fin n) (Fin n) ℝ) (w₁ w₂ : Fin n → ℂ) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {g : ℂ × ℂ → E} (hg : Continuous g) :
    ∫ z, g z ∂(coefPairLaw S w₁ w₂) = ∫ y, g (coefPair w₁ w₂ y) ∂(multivariateGaussian 0 S) :=
  integral_map (continuous_coefPair w₁ w₂).aemeasurable hg.aestronglyMeasurable

lemma re_coefVal (w : Fin n → ℂ) (y : Fin n → ℝ) : (coefVal w y).re = reV w ⬝ᵥ y := coefVal_re w y

lemma im_coefVal (w : Fin n → ℂ) (y : Fin n → ℝ) : (coefVal w y).im = imV w ⬝ᵥ y := coefVal_im w y

lemma linP_coefPair (a b : ℂ) (w₁ w₂ : Fin n → ℂ) (y : EuclideanSpace ℝ (Fin n)) :
    linP a b (coefPair w₁ w₂ y) =
      (fun t => (a * w₁ t).re + (b * w₂ t).re) ⬝ᵥ y.ofLp := by
  simp only [linP, coefPair, coefVal, Finset.mul_sum, Complex.re_sum, dotProduct, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [← mul_assoc, Complex.re_mul_ofReal]; ring

/-- `E|X₁|² = Re Σ₁₁`. -/
lemma pairLaw_v1 (hS : S.PosSemidef) (w₁ w₂ : Fin n → ℂ) :
    ∫ z, ‖z.1‖ ^ 2 ∂(coefPairLaw S w₁ w₂) = (coefCov S w₁ w₁).re := by
  rw [integral_coefPairLaw S w₁ w₂ (g := fun z : ℂ × ℂ => ‖z.1‖ ^ 2) (by fun_prop), ← integral_normSq_coefVal hS]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp [coefPair, Complex.sq_norm]

lemma pairLaw_v2 (hS : S.PosSemidef) (w₁ w₂ : Fin n → ℂ) :
    ∫ z, ‖z.2‖ ^ 2 ∂(coefPairLaw S w₁ w₂) = (coefCov S w₂ w₂).re := by
  rw [integral_coefPairLaw S w₁ w₂ (g := fun z : ℂ × ℂ => ‖z.2‖ ^ 2) (by fun_prop), ← integral_normSq_coefVal hS]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp [coefPair, Complex.sq_norm]

/-- `E X X̄' = Σ`. -/
lemma integral_coefVal_mul_conj (hS : S.PosSemidef) (w w' : Fin n → ℂ) :
    ∫ y, coefVal w y.ofLp * conj (coefVal w' y.ofLp) ∂(multivariateGaussian 0 S) = coefCov S w w' := by
  have i1 := integrable_dot_mul_dot S (reV w) (reV w')
  have i2 := integrable_dot_mul_dot S (imV w) (imV w')
  have i3 := integrable_dot_mul_dot S (imV w) (reV w')
  have i4 := integrable_dot_mul_dot S (reV w) (imV w')
  have hre : ∀ y : EuclideanSpace ℝ (Fin n), (coefVal w y.ofLp * conj (coefVal w' y.ofLp)).re =
      (reV w ⬝ᵥ y.ofLp) * (reV w' ⬝ᵥ y.ofLp) + (imV w ⬝ᵥ y.ofLp) * (imV w' ⬝ᵥ y.ofLp) := fun y => by
    rw [Complex.mul_re, Complex.conj_re, Complex.conj_im, re_coefVal, re_coefVal, im_coefVal, im_coefVal]; ring
  have him : ∀ y : EuclideanSpace ℝ (Fin n), (coefVal w y.ofLp * conj (coefVal w' y.ofLp)).im =
      (imV w ⬝ᵥ y.ofLp) * (reV w' ⬝ᵥ y.ofLp) - (reV w ⬝ᵥ y.ofLp) * (imV w' ⬝ᵥ y.ofLp) := fun y => by
    rw [Complex.mul_im, Complex.conj_re, Complex.conj_im, re_coefVal, re_coefVal, im_coefVal, im_coefVal]; ring
  have hint : Integrable (fun y : EuclideanSpace ℝ (Fin n) => coefVal w y.ofLp * conj (coefVal w' y.ofLp))
      (multivariateGaussian 0 S) := by
    refine (Integrable.re_im_iff).1 ⟨?_, ?_⟩
    · simp only [RCLike.re_to_complex]; simp_rw [hre]; exact i1.add i2
    · simp only [RCLike.im_to_complex]; simp_rw [him]; exact i3.sub i4
  apply Complex.ext
  · have := integral_re hint; simp only [RCLike.re_to_complex] at this
    rw [← this]; simp_rw [hre]
    rw [integral_add i1 i2, integral_dot_mul_dot hS, integral_dot_mul_dot hS, coefCov_re]
  · have := integral_im hint; simp only [RCLike.im_to_complex] at this
    rw [← this]; simp_rw [him]
    rw [integral_sub i3 i4, integral_dot_mul_dot hS, integral_dot_mul_dot hS, coefCov_im]

/-- `E XX' = Π`. -/
lemma integral_coefVal_mul (hS : S.PosSemidef) (w w' : Fin n → ℂ) :
    ∫ y, coefVal w y.ofLp * coefVal w' y.ofLp ∂(multivariateGaussian 0 S) = coefPCov S w w' := by
  have i1 := integrable_dot_mul_dot S (reV w) (reV w')
  have i2 := integrable_dot_mul_dot S (imV w) (imV w')
  have i3 := integrable_dot_mul_dot S (imV w) (reV w')
  have i4 := integrable_dot_mul_dot S (reV w) (imV w')
  have hre : ∀ y : EuclideanSpace ℝ (Fin n), (coefVal w y.ofLp * coefVal w' y.ofLp).re =
      (reV w ⬝ᵥ y.ofLp) * (reV w' ⬝ᵥ y.ofLp) - (imV w ⬝ᵥ y.ofLp) * (imV w' ⬝ᵥ y.ofLp) := fun y => by
    rw [Complex.mul_re, re_coefVal, re_coefVal, im_coefVal, im_coefVal]
  have him : ∀ y : EuclideanSpace ℝ (Fin n), (coefVal w y.ofLp * coefVal w' y.ofLp).im =
      (imV w ⬝ᵥ y.ofLp) * (reV w' ⬝ᵥ y.ofLp) + (reV w ⬝ᵥ y.ofLp) * (imV w' ⬝ᵥ y.ofLp) := fun y => by
    rw [Complex.mul_im, re_coefVal, re_coefVal, im_coefVal, im_coefVal]; ring
  have hint : Integrable (fun y : EuclideanSpace ℝ (Fin n) => coefVal w y.ofLp * coefVal w' y.ofLp)
      (multivariateGaussian 0 S) := by
    refine (Integrable.re_im_iff).1 ⟨?_, ?_⟩
    · simp only [RCLike.re_to_complex]; simp_rw [hre]; exact i1.sub i2
    · simp only [RCLike.im_to_complex]; simp_rw [him]; exact i3.add i4
  apply Complex.ext
  · have := integral_re hint; simp only [RCLike.re_to_complex] at this
    rw [← this]; simp_rw [hre]
    rw [integral_sub i1 i2, integral_dot_mul_dot hS, integral_dot_mul_dot hS, coefPCov_re]
  · have := integral_im hint; simp only [RCLike.im_to_complex] at this
    rw [← this]; simp_rw [him]
    rw [integral_add i3 i4, integral_dot_mul_dot hS, integral_dot_mul_dot hS, coefPCov_im]

lemma pairLaw_S12 (hS : S.PosSemidef) (w₁ w₂ : Fin n → ℂ) :
    ∫ z, z.1 * conj z.2 ∂(coefPairLaw S w₁ w₂) = coefCov S w₁ w₂ := by
  rw [integral_coefPairLaw S w₁ w₂ (g := fun z : ℂ × ℂ => z.1 * conj z.2) (by fun_prop)]
  exact integral_coefVal_mul_conj hS w₁ w₂

lemma pairLaw_P12 (hS : S.PosSemidef) (w₁ w₂ : Fin n → ℂ) :
    ∫ z, z.1 * z.2 ∂(coefPairLaw S w₁ w₂) = coefPCov S w₁ w₂ := by
  rw [integral_coefPairLaw S w₁ w₂ (g := fun z : ℂ × ℂ => z.1 * z.2) (by fun_prop)]
  exact integral_coefVal_mul hS w₁ w₂

lemma pairLaw_P11 (hS : S.PosSemidef) (w₁ w₂ : Fin n → ℂ) :
    ∫ z, z.1 * z.1 ∂(coefPairLaw S w₁ w₂) = coefPCov S w₁ w₁ := by
  rw [integral_coefPairLaw S w₁ w₂ (g := fun z : ℂ × ℂ => z.1 * z.1) (by fun_prop)]
  exact integral_coefVal_mul hS w₁ w₁

lemma pairLaw_P22 (hS : S.PosSemidef) (w₁ w₂ : Fin n → ℂ) :
    ∫ z, z.2 * z.2 ∂(coefPairLaw S w₁ w₂) = coefPCov S w₂ w₂ := by
  rw [integral_coefPairLaw S w₁ w₂ (g := fun z : ℂ × ℂ => z.2 * z.2) (by fun_prop)]
  exact integral_coefVal_mul hS w₂ w₂

/-- **The law of `(X₁, X₂)` is a centered Gaussian pair.** -/
theorem gaussPair_coefPairLaw (S : Matrix (Fin n) (Fin n) ℝ) (w₁ w₂ : Fin n → ℂ) :
    GaussPair (coefPairLaw S w₁ w₂) := by
  have hm := continuous_coefPair w₁ w₂
  refine ⟨fun a b => ?_, ?_, ?_⟩
  · set c : Fin n → ℝ := fun t => (a * w₁ t).re + (b * w₂ t).re
    have e : linP a b ∘ coefPair w₁ w₂ = fun y : EuclideanSpace ℝ (Fin n) => c ⬝ᵥ y.ofLp := by
      funext y; exact linP_coefPair a b w₁ w₂ y
    have hG := hasGaussianLaw_dot S c
    have hmap : (coefPairLaw S w₁ w₂).map (linP a b) = (multivariateGaussian 0 S).map (fun y => c ⬝ᵥ y.ofLp) := by
      rw [coefPairLaw, Measure.map_map (continuous_linP a b).measurable hm.measurable, e]
    have hmean : ∫ y, c ⬝ᵥ y.ofLp ∂(multivariateGaussian 0 S) = 0 := integral_dot S c
    have hsq : ∫ z, linP a b z ^ 2 ∂(coefPairLaw S w₁ w₂) =
        ∫ y, (c ⬝ᵥ y.ofLp) ^ 2 ∂(multivariateGaussian 0 S) := by
      rw [integral_coefPairLaw S w₁ w₂ (g := fun z => linP a b z ^ 2) ((continuous_linP a b).pow 2)]
      exact integral_congr_ae (Eventually.of_forall fun y => by simp only [linP_coefPair, c])
    rw [hmap, hG.map_eq_gaussianReal, hmean, hsq, variance_of_integral_eq_zero hG.aemeasurable hmean]
  · rw [coefPairLaw, integrable_map_measure (by fun_prop) hm.aemeasurable]
    refine ((memLp_normSq_coefVal S w₁).integrable one_le_two).congr (Eventually.of_forall fun y => ?_)
    simp [coefPair, Complex.sq_norm]
  · rw [coefPairLaw, integrable_map_measure (by fun_prop) hm.aemeasurable]
    refine ((memLp_normSq_coefVal S w₂).integrable one_le_two).congr (Eventually.of_forall fun y => ?_)
    simp [coefPair, Complex.sq_norm]

/-! ### Covariance of the log-periodogram ordinates -/

/-- `log|X|²`. -/
noncomputable def logNormSqCoef (w : Fin n → ℂ) (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Real.log (Complex.normSq (coefVal w y.ofLp))

lemma cov_logNormSqCoef_eq (S : Matrix (Fin n) (Fin n) ℝ) (w₁ w₂ : Fin n → ℂ) :
    cov[logNormSqCoef w₁, logNormSqCoef w₂; multivariateGaussian 0 S] =
      cov[fun z : ℂ × ℂ => Real.log (‖z.1‖ ^ 2), fun z => Real.log (‖z.2‖ ^ 2); coefPairLaw S w₁ w₂] := by
  have m1 : Measurable fun z : ℂ × ℂ => Real.log (‖z.1‖ ^ 2) := Real.measurable_log.comp (by fun_prop)
  have m2 : Measurable fun z : ℂ × ℂ => Real.log (‖z.2‖ ^ 2) := Real.measurable_log.comp (by fun_prop)
  rw [coefPairLaw, covariance_map m1.aestronglyMeasurable m2.aestronglyMeasurable
    (continuous_coefPair w₁ w₂).aemeasurable]
  congr 1 <;> funext y <;> simp [logNormSqCoef, coefPair, Complex.sq_norm]

lemma var_logNormSqCoef_eq (S : Matrix (Fin n) (Fin n) ℝ) (w₁ w₂ : Fin n → ℂ) :
    Var[logNormSqCoef w₁; multivariateGaussian 0 S] =
      Var[fun z : ℂ × ℂ => Real.log (‖z.1‖ ^ 2); coefPairLaw S w₁ w₂] := by
  have m1 : Measurable fun z : ℂ × ℂ => Real.log (‖z.1‖ ^ 2) := Real.measurable_log.comp (by fun_prop)
  rw [coefPairLaw, variance_map m1.aemeasurable (continuous_coefPair w₁ w₂).aemeasurable]
  congr 1; funext y; simp [logNormSqCoef, coefPair, Complex.sq_norm]

lemma memLp_logNormSqCoef (S : Matrix (Fin n) (Fin n) ℝ) (w : Fin n → ℂ) :
    MemLp (logNormSqCoef w) 2 (multivariateGaussian 0 S) := by
  have h := (gaussPair_coefPairLaw S w w).memLp_log1
  rw [coefPairLaw, memLp_map_measure_iff (g := fun z : ℂ × ℂ => Real.log (‖z.1‖ ^ 2))
    (Real.measurable_log.comp (by fun_prop)).aestronglyMeasurable (continuous_coefPair w w).aemeasurable] at h
  refine h.congr_norm ?_ (Eventually.of_forall fun y => ?_)
  · exact (Real.measurable_log.comp (Complex.continuous_normSq.comp (continuous_coefVal w)).measurable).aestronglyMeasurable
  · simp [logNormSqCoef, coefPair, Complex.sq_norm]

/-- **Uncorrelated coefficients**: `Σ₁₂ = Π₁₂ = 0` gives `Cov(log|X₁|², log|X₂|²) = 0`. -/
theorem cov_logNormSqCoef_eq_zero (hS : S.PosSemidef) {w₁ w₂ : Fin n → ℂ} (h1 : coefCov S w₁ w₂ = 0)
    (h2 : coefPCov S w₁ w₂ = 0) :
    cov[logNormSqCoef w₁, logNormSqCoef w₂; multivariateGaussian 0 S] = 0 := by
  set a : Fin 2 → Fin n → ℝ := ![reV w₁, imV w₁]
  set b : Fin 2 → Fin n → ℝ := ![reV w₂, imV w₂]
  set X : Fin 2 → EuclideanSpace ℝ (Fin n) → ℝ := fun i y => a i ⬝ᵥ y.ofLp
  set Y : Fin 2 → EuclideanSpace ℝ (Fin n) → ℝ := fun j y => b j ⬝ᵥ y.ofLp
  have hre := congrArg Complex.re h1
  have him := congrArg Complex.im h1
  have pre := congrArg Complex.re h2
  have pim := congrArg Complex.im h2
  rw [coefCov_re] at hre; rw [coefCov_im] at him; rw [coefPCov_re] at pre; rw [coefPCov_im] at pim
  simp only [Complex.zero_re, Complex.zero_im] at hre him pre pim
  have hcov : ∀ i j, cov[X i, Y j; multivariateGaussian 0 S] = 0 := by
    intro i j
    simp only [X, Y]
    rw [cov_dot hS]
    fin_cases i <;> fin_cases j <;> simp [a, b] <;> linarith
  set L : EuclideanSpace ℝ (Fin n) →L[ℝ] (Fin 2 → ℝ) × (Fin 2 → ℝ) :=
    (ContinuousLinearMap.pi fun i => innerSL ℝ (WithLp.toLp 2 (a i) : EuclideanSpace ℝ (Fin n))).prod
      (ContinuousLinearMap.pi fun j => innerSL ℝ (WithLp.toLp 2 (b j) : EuclideanSpace ℝ (Fin n)))
  have hid := IsGaussian.hasGaussianLaw_id (μ := multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) S)
  have hL : HasGaussianLaw (fun y => (fun i => X i y, fun j => Y j y)) (multivariateGaussian 0 S) := by
    convert hid.map_fun L using 1
    funext y
    simp only [L, X, Y, ContinuousLinearMap.prod_apply, id]
    refine Prod.ext (funext fun i => ?_) (funext fun j => ?_) <;>
      simp [PiLp.inner_apply, dotProduct, mul_comm]
  have hI := hL.indepFun_of_covariance_eval hcov
  set g : (Fin 2 → ℝ) → ℝ := fun v => Real.log (v 0 ^ 2 + v 1 ^ 2)
  have hg : Measurable g := Real.measurable_log.comp (by fun_prop)
  have hI2 := hI.comp hg hg
  have e1 : logNormSqCoef w₁ = g ∘ fun y i => X i y := by
    funext y; simp [logNormSqCoef, g, X, a, Complex.normSq_apply, ← re_coefVal, ← im_coefVal, sq]
  have e2 : logNormSqCoef w₂ = g ∘ fun y j => Y j y := by
    funext y; simp [logNormSqCoef, g, Y, b, Complex.normSq_apply, ← re_coefVal, ← im_coefVal, sq]
  have m1 := memLp_logNormSqCoef S w₁
  have m2 := memLp_logNormSqCoef S w₂
  rw [e1] at m1; rw [e2] at m2; rw [e1, e2]
  exact hI2.covariance_eq_zero m1 m2

/-- `V_θ = 2log(θ/2)² + 2c_L + 4`, the uniform variance bound. -/
noncomputable def varTheta (θ : ℝ) : ℝ := 2 * Real.log (θ / 2) ^ 2 + 2 * logSqConst + 4

lemma varTheta_nonneg (θ : ℝ) : 0 ≤ varTheta θ := by
  have hL0 : 0 ≤ logSqConst := integral_nonneg fun x => sq_nonneg _
  unfold varTheta; positivity

/-- The constant of Arcones' inequality. -/
noncomputable def arcConst (θ : ℝ) : ℝ := 8 / θ ^ 2 + 4 * varTheta θ / θ ^ 2

/-- **Arcones' inequality for two coefficients** with non-degeneracy `v_i - |Π_ii| ≥ θv_i`. -/
theorem abs_cov_logNormSqCoef_le (hS : S.PosSemidef) {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) {w₁ w₂ : Fin n → ℂ}
    (hv₁ : 0 < (coefCov S w₁ w₁).re) (hv₂ : 0 < (coefCov S w₂ w₂).re)
    (h₁ : θ * (coefCov S w₁ w₁).re ≤ (coefCov S w₁ w₁).re - ‖coefPCov S w₁ w₁‖)
    (h₂ : θ * (coefCov S w₂ w₂).re ≤ (coefCov S w₂ w₂).re - ‖coefPCov S w₂ w₂‖) :
    |cov[logNormSqCoef w₁, logNormSqCoef w₂; multivariateGaussian 0 S]| ≤
      arcConst θ * ((‖coefCov S w₁ w₂‖ + ‖coefPCov S w₁ w₂‖) ^ 2 /
        ((coefCov S w₁ w₁).re * (coefCov S w₂ w₂).re)) := by
  set Vθ := varTheta θ
  have hV0 : 0 ≤ Vθ := varTheta_nonneg θ
  set v₁ := (coefCov S w₁ w₁).re
  set v₂ := (coefCov S w₂ w₂).re
  set ν := coefPairLaw S w₁ w₂
  have H := gaussPair_coefPairLaw S w₁ w₂
  set ρ2 := (‖coefCov S w₁ w₂‖ + ‖coefPCov S w₁ w₂‖) ^ 2 / (v₁ * v₂)
  have hρ0 : 0 ≤ ρ2 := by positivity
  unfold arcConst
  by_cases hsmall : ρ2 ≤ θ ^ 2 / 4
  · rw [cov_logNormSqCoef_eq]
    have hs : (‖∫ z, z.1 * conj z.2 ∂ν‖ + ‖∫ z, z.1 * z.2 ∂ν‖) ^ 2 ≤
        θ ^ 2 * (∫ z, ‖z.1‖ ^ 2 ∂ν) * (∫ z, ‖z.2‖ ^ 2 ∂ν) / 4 := by
      rw [pairLaw_S12 hS, pairLaw_P12 hS, pairLaw_v1 hS, pairLaw_v2 hS]
      have := (div_le_iff₀ (mul_pos hv₁ hv₂)).1 hsmall
      linarith
    have h := H.abs_cov_log_le_of_small hθ (by rw [pairLaw_v1 hS]; exact hv₁) (by rw [pairLaw_v2 hS]; exact hv₂)
      (by rw [pairLaw_v1 hS, pairLaw_P11 hS]; exact h₁) (by rw [pairLaw_v2 hS, pairLaw_P22 hS]; exact h₂) hs
    rw [pairLaw_S12 hS, pairLaw_P12 hS, pairLaw_v1 hS, pairLaw_v2 hS] at h
    refine h.trans ?_
    have : 0 ≤ 4 * Vθ / θ ^ 2 * ρ2 := by positivity
    nlinarith
  · push Not at hsmall
    have hc := abs_cov_le_half_add (memLp_logNormSqCoef S w₁) (memLp_logNormSqCoef S w₂)
    have hV1 : Var[logNormSqCoef w₁; multivariateGaussian 0 S] ≤ Vθ := by
      rw [var_logNormSqCoef_eq S w₁ w₂]
      exact H.variance_log_le hθ hθ1 (by rw [pairLaw_v1 hS]; exact hv₁)
        (by rw [pairLaw_v1 hS, pairLaw_P11 hS]; exact h₁)
    have hV2 : Var[logNormSqCoef w₂; multivariateGaussian 0 S] ≤ Vθ := by
      rw [var_logNormSqCoef_eq S w₂ w₁]
      exact (gaussPair_coefPairLaw S w₂ w₁).variance_log_le hθ hθ1 (by rw [pairLaw_v1 hS]; exact hv₂)
        (by rw [pairLaw_v1 hS, pairLaw_P11 hS]; exact h₂)
    have hθ2 : 0 < θ ^ 2 := by positivity
    have h1 : Vθ ≤ 4 * Vθ / θ ^ 2 * ρ2 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hθ2]
      nlinarith
    have : 0 ≤ 8 / θ ^ 2 * ρ2 := by positivity
    nlinarith

/-- **Arcones' inequality in normalized form**, for an indexed family of weights. -/
theorem abs_cov_logNormSqCoef_le' {ι : Type*} (hS : S.PosSemidef) {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    (w : ι → Fin n → ℂ) {k l : ι} (hvk : 0 < coefVar S w k) (hvl : 0 < coefVar S w l)
    (hk : θ * coefVar S w k ≤ coefVar S w k - ‖coefPCov S (w k) (w k)‖)
    (hl : θ * coefVar S w l ≤ coefVar S w l - ‖coefPCov S (w l) (w l)‖) :
    |cov[logNormSqCoef (w k), logNormSqCoef (w l); multivariateGaussian 0 S]| ≤
      arcConst θ * (Real.sqrt (rSq S w k l) + Real.sqrt (pSq S w k l)) ^ 2 := by
  have hvv : 0 < coefVar S w k * coefVar S w l := mul_pos hvk hvl
  have hrp : (Real.sqrt (rSq S w k l) + Real.sqrt (pSq S w k l)) ^ 2 =
      (‖coefCov S (w k) (w l)‖ + ‖coefPCov S (w k) (w l)‖) ^ 2 / (coefVar S w k * coefVar S w l) := by
    simp only [rSq, pSq]
    rw [Real.sqrt_div' _ hvv.le, Real.sqrt_div' _ hvv.le, Real.sqrt_sq (norm_nonneg _),
      Real.sqrt_sq (norm_nonneg _), ← add_div, div_pow, Real.sq_sqrt hvv.le]
  rw [hrp]
  exact abs_cov_logNormSqCoef_le hS hθ hθ1 hvk hvl hk hl

/-- `(√r + √p)² = 0` with `v_k, v_ℓ > 0` gives `Cov = 0`. -/
theorem cov_logNormSqCoef_eq_zero' {ι : Type*} (hS : S.PosSemidef) (w : ι → Fin n → ℂ) {k l : ι}
    (hvk : 0 < coefVar S w k) (hvl : 0 < coefVar S w l)
    (h0 : (Real.sqrt (rSq S w k l) + Real.sqrt (pSq S w k l)) ^ 2 = 0) :
    cov[logNormSqCoef (w k), logNormSqCoef (w l); multivariateGaussian 0 S] = 0 := by
  have hvv : 0 < coefVar S w k * coefVar S w l := mul_pos hvk hvl
  have hs : Real.sqrt (rSq S w k l) + Real.sqrt (pSq S w k l) = 0 := pow_eq_zero_iff (two_ne_zero) |>.1 h0
  have hr : Real.sqrt (rSq S w k l) = 0 := by
    have := Real.sqrt_nonneg (rSq S w k l); have := Real.sqrt_nonneg (pSq S w k l); linarith
  have hp : Real.sqrt (pSq S w k l) = 0 := by
    have := Real.sqrt_nonneg (rSq S w k l); have := Real.sqrt_nonneg (pSq S w k l); linarith
  rw [Real.sqrt_eq_zero (by unfold rSq; positivity), rSq, div_eq_zero_iff] at hr
  rw [Real.sqrt_eq_zero (by unfold pSq; positivity), pSq, div_eq_zero_iff] at hp
  have h1 : coefCov S (w k) (w l) = 0 := by
    rcases hr with h | h
    · exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h)
    · exact absurd h hvv.ne'
  have h2 : coefPCov S (w k) (w l) = 0 := by
    rcases hp with h | h
    · exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h)
    · exact absurd h hvv.ne'
  exact cov_logNormSqCoef_eq_zero hS h1 h2

end GaussianLean

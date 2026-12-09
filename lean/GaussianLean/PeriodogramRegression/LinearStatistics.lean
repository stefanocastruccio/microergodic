import Mathlib
import GaussianLean.Moments.QuadraticForms
import GaussianLean.PeriodogramRegression.Coefficients
import GaussianLean.PeriodogramRegression.Normality

/-!
# Mean and variance of linear statistics of periodogram ordinates of a Gaussian vector

For `x ~ N(0, S)` in `ℝⁿ` (`S` positive semidefinite), complex weights `w_k` and the coefficients
`X_k = ∑_t w_k(t)x_t` (`coefVal`):

* `integral_normSq_coefVal`: `E|X_k|² = Re Σ_{kk}` (`= tr(Q_kS)`);
* `memLp_normSq_coefVal`: `|X_k|² ∈ L²`;
* `variance_sum_normSq_coefVal`: **Isserlis for linear statistics**,
  `Var(∑_k c_k|X_k|²) = ∑_{k,ℓ} c_kc_ℓ(|Σ_{kℓ}|² + |Π_{kℓ}|²)` (`∑_k c_k|X_k|² = xᵀ(∑_k c_kQ_k)x`,
  `Var(xᵀMx) = 2tr(MSMS)` and `2tr(Q_kSQ_ℓS) = |Σ_{kℓ}|² + |Π_{kℓ}|²`);
* `sum_mul_mul_le_schur`: the Schur test `∑_{k,ℓ} |c_k||c_ℓ|W_{kℓ} ≤ ρ∑_k c_k²` for a symmetric nonnegative kernel
  with row sums `≤ ρ`.
-/

open MeasureTheory ProbabilityTheory Matrix Finset

namespace GaussianLean

variable {n : ℕ} {ι : Type*}

/-- `∑_k c_k|X_k|² = xᵀ(∑_k c_kQ_k)x`. -/
lemma sum_normSq_coefVal_eq_quadForm (K : Finset ι) (c : ι → ℝ) (w : ι → Fin n → ℂ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ∑ k ∈ K, c k * Complex.normSq (coefVal (w k) x.ofLp) = quadForm (∑ k ∈ K, c k • coefQ (w k)) x := by
  simp only [quadForm, Matrix.sum_mulVec, dotProduct_sum, smul_mulVec, dotProduct_smul, smul_eq_mul,
    normSq_coefVal]

lemma coefQ_sum_transpose (K : Finset ι) (c : ι → ℝ) (w : ι → Fin n → ℂ) :
    (∑ k ∈ K, c k • coefQ (w k))ᵀ = ∑ k ∈ K, c k • coefQ (w k) := by
  rw [transpose_sum]
  exact sum_congr rfl fun k _ => by rw [transpose_smul, coefQ_transpose]

/-- **`E|X|² = Re Σ`** under `N(0, S)`. -/
theorem integral_normSq_coefVal {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef) (w : Fin n → ℂ) :
    ∫ x, Complex.normSq (coefVal w x.ofLp) ∂multivariateGaussian 0 S = (coefCov S w w).re := by
  have h := integral_quadForm S (coefQ w) hS (coefQ_transpose w)
  rw [trace_coefQ_mul] at h
  rw [← h]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [quadForm, normSq_coefVal]

lemma continuous_normSq_coefVal (w : Fin n → ℂ) :
    Continuous fun x : EuclideanSpace ℝ (Fin n) => Complex.normSq (coefVal w x.ofLp) := by
  have : (fun x : EuclideanSpace ℝ (Fin n) => Complex.normSq (coefVal w x.ofLp)) = quadForm (coefQ w) := by
    funext x; simp only [quadForm, normSq_coefVal]
  rw [this]; exact continuous_quadForm _

/-- `|xᵀMx| ≤ (∑_{ij}|M_{ij}|)‖x‖²`. -/
lemma abs_quadForm_le (M : Matrix (Fin n) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    |quadForm M x| ≤ (∑ i, ∑ j, |M i j|) * ‖x‖ ^ 2 := by
  simp only [quadForm, dotProduct, mulVec, sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  rw [mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
  have hi : |x.ofLp i| ≤ ‖x‖ := by
    have := PiLp.norm_apply_le x i; rwa [Real.norm_eq_abs] at this
  have hj : |x.ofLp j| ≤ ‖x‖ := by
    have := PiLp.norm_apply_le x j; rwa [Real.norm_eq_abs] at this
  rw [abs_mul, abs_mul]
  calc |x.ofLp i| * (|M i j| * |x.ofLp j|) ≤ ‖x‖ * (|M i j| * ‖x‖) := by gcongr
    _ = |M i j| * ‖x‖ ^ 2 := by ring

/-- **`xᵀMx ∈ L²`** under a centred Gaussian. -/
theorem memLp_quadForm (S M : Matrix (Fin n) (Fin n) ℝ) :
    MemLp (quadForm M) 2 (multivariateGaussian 0 S) := by
  have h4 := (IsGaussian.memLp_id (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) S) 4
    (by simp)).norm_rpow_div (q := 2) (by simp) (by simp)
  have e : (4 : ENNReal) / 2 = 2 := by
    rw [ENNReal.div_eq_inv_mul]; norm_num
    rw [show (4 : ENNReal) = 2 * 2 by norm_num, ← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num),
      one_mul]
  rw [e] at h4
  simp only [id, ENNReal.toReal_ofNat] at h4
  refine (h4.const_mul (∑ i, ∑ j, |M i j|)).of_le (continuous_quadForm M).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => ?_)
  have h0 : 0 ≤ ∑ i, ∑ j, |M i j| := sum_nonneg fun i _ => sum_nonneg fun j _ => abs_nonneg _
  have h1 : 0 ≤ (∑ i, ∑ j, |M i j|) * ‖x‖ ^ (2 : ℝ) := mul_nonneg h0 (by positivity)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg h1, Real.rpow_two]
  exact abs_quadForm_le M x

/-- `∑_k c_k|X_k|² ∈ L²`. -/
theorem memLp_sum_normSq_coefVal (S : Matrix (Fin n) (Fin n) ℝ) (K : Finset ι) (c : ι → ℝ)
    (w : ι → Fin n → ℂ) :
    MemLp (fun x : EuclideanSpace ℝ (Fin n) => ∑ k ∈ K, c k * Complex.normSq (coefVal (w k) x.ofLp)) 2
      (multivariateGaussian 0 S) := by
  have e : (fun x : EuclideanSpace ℝ (Fin n) => ∑ k ∈ K, c k * Complex.normSq (coefVal (w k) x.ofLp)) =
      quadForm (∑ k ∈ K, c k • coefQ (w k)) := funext fun x => sum_normSq_coefVal_eq_quadForm K c w x
  rw [e]; exact memLp_quadForm S _

/-- `|X|² ∈ L²`. -/
theorem memLp_normSq_coefVal (S : Matrix (Fin n) (Fin n) ℝ) (w : Fin n → ℂ) :
    MemLp (fun x : EuclideanSpace ℝ (Fin n) => Complex.normSq (coefVal w x.ofLp)) 2
      (multivariateGaussian 0 S) := by
  have h := memLp_sum_normSq_coefVal S {()} (fun _ => 1) (fun _ => w)
  simpa using h

/-- **Isserlis for linear statistics of `|X_k|²`.** -/
theorem variance_sum_normSq_coefVal {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef) (K : Finset ι)
    (c : ι → ℝ) (w : ι → Fin n → ℂ) :
    Var[fun x => ∑ k ∈ K, c k * Complex.normSq (coefVal (w k) x.ofLp); multivariateGaussian 0 S] =
      ∑ k ∈ K, ∑ l ∈ K, c k * c l * (‖coefCov S (w k) (w l)‖ ^ 2 + ‖coefPCov S (w k) (w l)‖ ^ 2) := by
  have hST : Sᵀ = S := hS.1
  have e : (fun x : EuclideanSpace ℝ (Fin n) => ∑ k ∈ K, c k * Complex.normSq (coefVal (w k) x.ofLp)) =
      quadForm (∑ k ∈ K, c k • coefQ (w k)) := funext fun x => sum_normSq_coefVal_eq_quadForm K c w x
  rw [e, variance_quadForm S _ hS (coefQ_sum_transpose K c w)]
  simp only [Matrix.sum_mul, Matrix.smul_mul, Matrix.mul_smul, trace_sum, trace_smul,
    smul_eq_mul, mul_sum]
  refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
  rw [← two_trace_coefQ hST (w k) (w l)]
  have h := Matrix.trace_mul_comm (coefQ (w l) * S) (coefQ (w k) * S)
  simp only [Matrix.mul_assoc] at h ⊢
  rw [h]; ring

/-- **The Schur test**: `∑_{k,ℓ} |c_k||c_ℓ|W_{kℓ} ≤ ρ∑_k c_k²` for `W ≥ 0` symmetric with row sums `≤ ρ`. -/
theorem sum_mul_mul_le_schur (K : Finset ι) (c : ι → ℝ) (W : ι → ι → ℝ) {ρ : ℝ} (hW0 : ∀ k l, 0 ≤ W k l)
    (hWs : ∀ k l, W k l = W l k) (hrow : ∀ k ∈ K, ∑ l ∈ K, W k l ≤ ρ) :
    ∑ k ∈ K, ∑ l ∈ K, |c k| * |c l| * W k l ≤ ρ * ∑ k ∈ K, c k ^ 2 := by
  have hpt : ∀ k l, |c k| * |c l| * W k l ≤ (c k ^ 2 * W k l + c l ^ 2 * W l k) / 2 := by
    intro k l
    rw [hWs l k]
    have h2 : |c k| * |c l| ≤ (c k ^ 2 + c l ^ 2) / 2 := by
      nlinarith [sq_nonneg (|c k| - |c l|), sq_abs (c k), sq_abs (c l)]
    nlinarith [hW0 k l]
  have hA : ∑ k ∈ K, ∑ l ∈ K, c k ^ 2 * W k l ≤ ρ * ∑ k ∈ K, c k ^ 2 := by
    rw [mul_sum]
    refine sum_le_sum fun k hk => ?_
    rw [← mul_sum, mul_comm]
    exact mul_le_mul_of_nonneg_right (hrow k hk) (sq_nonneg _)
  have hB : ∑ k ∈ K, ∑ l ∈ K, c l ^ 2 * W l k ≤ ρ * ∑ k ∈ K, c k ^ 2 := by
    rw [sum_comm]; exact hA
  calc ∑ k ∈ K, ∑ l ∈ K, |c k| * |c l| * W k l
      ≤ ∑ k ∈ K, ∑ l ∈ K, (c k ^ 2 * W k l + c l ^ 2 * W l k) / 2 :=
        sum_le_sum fun k _ => sum_le_sum fun l _ => hpt k l
    _ = (∑ k ∈ K, ∑ l ∈ K, c k ^ 2 * W k l + ∑ k ∈ K, ∑ l ∈ K, c l ^ 2 * W l k) / 2 := by
        rw [← sum_add_distrib, sum_div]
        exact sum_congr rfl fun k _ => by rw [← sum_add_distrib, sum_div]
    _ ≤ (ρ * ∑ k ∈ K, c k ^ 2 + ρ * ∑ k ∈ K, c k ^ 2) / 2 := by gcongr
    _ = ρ * ∑ k ∈ K, c k ^ 2 := by ring

end GaussianLean

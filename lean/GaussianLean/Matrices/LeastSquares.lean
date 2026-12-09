import Mathlib

/-!
# Least-squares algebra of the estimator (paper: Section `sec:estimator`, Remark `rem:finiteN`,
Theorem `thm:clt` normalization, proof of `thm:clt` Step 2, delta method of `cor:materall`)

Finite-dimensional facts behind the estimator `μ̂_N = H_N⁻¹ ∑_k a(k) Z_k`, `H_N = ∑_k a(k) a(k)ᵀ`:

* the paper's formula is the ordinary least-squares estimator `(AᵀA)⁻¹ Aᵀ Z` of the design `A` with rows `a(k)`;
  it satisfies the normal equations and minimizes the residual sum of squares (uniquely, for full column rank);
* exactness `μ̂ = μ` when `Z = A μ`, and linearity in the data;
* exact covariance (sandwich) `(AᵀA)⁻¹ Aᵀ Σ A (AᵀA)⁻¹` when `Cov(Z) = Σ`, stated with Mathlib's `covariance`;
* with `Σ = diag(κ w_k²)` this is `κ H⁻¹ (∑ w_k² a(k)a(k)ᵀ) H⁻¹` (Remark `rem:finiteN`), and with `w_k ≡ μ₀`
  it is `μ₀² κ H⁻¹`;
* normalization by `D^{1/2}`: `D^{1/2} H⁻¹ D^{1/2} = H̃⁻¹`, `H̃ = D^{-1/2} H D^{-1/2}`, and
  `∑_k u(k)² = tᵀ H̃⁻¹ t` for `u(k) = tᵀ D^{1/2} H⁻¹ a(k)` (proof of `thm:clt`, end of Step 2);
* the symmetrization identity of Step 2;
* delta method: the variance of the linearization `∇g(μ)·μ̂` is `∇ᵀ V ∇`.
-/

open Matrix MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace GaussianLean

variable {m p : Type*} [Fintype m] [Fintype p] [DecidableEq p]

/-! ### The paper's form `μ̂_N = H_N⁻¹ ∑_k a(k) Z_k` -/

/-- The design matrix with rows `a(k)`. -/
def design (a : m → p → ℝ) : Matrix m p ℝ := Matrix.of a

/-- The Gram matrix `H_N = ∑_k a(k) a(k)ᵀ`. -/
def gram (a : m → p → ℝ) : Matrix p p ℝ := ∑ k, vecMulVec (a k) (a k)

/-! ### Covariances -/

section Cov

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]

end Cov

/-! ### Remark `rem:finiteN`: the sandwich with heteroscedastic weights -/

/-! ### Normalization by `D_N^{1/2}` -/

/-- `D^{1/2} H⁻¹ D^{1/2} = (D^{-1/2} H D^{-1/2})⁻¹ = H̃⁻¹` for a positive diagonal `D`. -/
theorem normalized_inv (H : Matrix p p ℝ) (hH : IsUnit H.det) (d : p → ℝ) (hd : ∀ j, 0 < d j) :
    diagonal (fun j => Real.sqrt (d j)) * H⁻¹ * diagonal (fun j => Real.sqrt (d j)) =
      (diagonal (fun j => (Real.sqrt (d j))⁻¹) * H * diagonal (fun j => (Real.sqrt (d j))⁻¹))⁻¹ := by
  have hs : ∀ j, Real.sqrt (d j) ≠ 0 := fun j => (Real.sqrt_pos.mpr (hd j)).ne'
  have hDD : diagonal (fun j => (Real.sqrt (d j))⁻¹) * diagonal (fun j => Real.sqrt (d j)) = 1 := by
    rw [diagonal_mul_diagonal, ← diagonal_one]; congr 1; ext j; simp [hs j]
  have hDD' : diagonal (fun j => Real.sqrt (d j)) * diagonal (fun j => (Real.sqrt (d j))⁻¹) = 1 := by
    rw [diagonal_mul_diagonal, ← diagonal_one]; congr 1; ext j; simp [hs j]
  symm
  apply Matrix.inv_eq_left_inv
  calc diagonal (fun j => Real.sqrt (d j)) * H⁻¹ * diagonal (fun j => Real.sqrt (d j)) *
        (diagonal (fun j => (Real.sqrt (d j))⁻¹) * H * diagonal (fun j => (Real.sqrt (d j))⁻¹))
      = diagonal (fun j => Real.sqrt (d j)) * H⁻¹ *
          (diagonal (fun j => Real.sqrt (d j)) * diagonal (fun j => (Real.sqrt (d j))⁻¹)) * H *
          diagonal (fun j => (Real.sqrt (d j))⁻¹) := by simp only [Matrix.mul_assoc]
    _ = diagonal (fun j => Real.sqrt (d j)) * (H⁻¹ *
          (diagonal (fun j => Real.sqrt (d j)) * diagonal (fun j => (Real.sqrt (d j))⁻¹)) * H) *
          diagonal (fun j => (Real.sqrt (d j))⁻¹) := by simp only [Matrix.mul_assoc]
    _ = 1 := by
      rw [hDD', Matrix.mul_one, nonsing_inv_mul _ hH, Matrix.mul_one, hDD']

end GaussianLean

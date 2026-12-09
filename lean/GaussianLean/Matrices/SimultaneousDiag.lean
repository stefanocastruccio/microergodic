import Mathlib

/-!
# Simultaneous diagonalization of two positive definite matrices

For real positive definite `S₀`, `S₁` there is an invertible `B` with `B S₀ Bᵀ = I` and `B S₁ Bᵀ = diag λ`, `λᵢ > 0`.
-/

namespace GaussianLean

open Matrix

variable {n : ℕ}

/-- Real spectral decomposition `A = V diag(μ) Vᵀ` with `Vᵀ V = 1`. -/
lemma real_spectral (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) :
    A = (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) * diagonal (fun i => hA.eigenvalues i) *
      (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)ᵀ ∧
    (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)ᵀ * (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) = 1 := by
  constructor
  · conv_lhs => rw [hA.spectral_theorem]
    simp [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
  · have := Unitary.star_mul_self_of_mem hA.eigenvectorUnitary.2
    simpa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using this

end GaussianLean

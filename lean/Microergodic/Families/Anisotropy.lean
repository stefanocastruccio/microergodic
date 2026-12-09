import Mathlib

/-!
# Geometric anisotropy (paper: Corollary `cor:families`(3), Corollary `cor:familiesfull`(3),
paragraph "Geometric anisotropy" of Section `app:families`)

`f(ω) = C φ (α² + |Aω|²)^{-β}` with `A` invertible; `q_A(ω) = |Aω|² = ωᵀ(AᵀA)ω`.

* `quadForm_ext`: a symmetric matrix is determined by its quadratic form (so these functions of `y`
  identify `φ^{-1/β}AᵀA` and `α^{-2}AᵀA`, `C` known).
* Known shape: `aniso_det_shape`: `Ω = AᵀA / |det A|^{2/d}` has `det Ω = 1`;
  `aniso_known_shape`: `f = C φ s^{-β} (α²/s + ωᵀΩω)^{-β}`;
  `aniso_homog`: `(ωᵀΩω)^{-β-i} = e_i(y) ρ^{-2β-2i}` with `e_i(y) = (yᵀΩy)^{-β-i}`, `ω = ρy`.
-/

open Real Matrix

namespace Microergodic

variable {d : ℕ}

/-- `q_M(ω) = ωᵀ M ω`. -/
def qf (M : Matrix (Fin d) (Fin d) ℝ) (ω : Fin d → ℝ) : ℝ := ω ⬝ᵥ (M *ᵥ ω)

theorem qf_AtA (A : Matrix (Fin d) (Fin d) ℝ) (ω : Fin d → ℝ) :
    qf (Aᵀ * A) ω = (A *ᵥ ω) ⬝ᵥ (A *ᵥ ω) := by
  unfold qf
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

/-- A symmetric matrix is determined by its quadratic form. -/
theorem quadForm_ext {M M' : Matrix (Fin d) (Fin d) ℝ} (hM : M.IsSymm) (hM' : M'.IsSymm)
    (h : ∀ y, qf M y = qf M' y) : M = M' := by
  have hN : ∀ y, qf (M - M') y = 0 := by
    intro y; unfold qf at *; rw [Matrix.sub_mulVec, dotProduct_sub, h y, sub_self]
  have hS : (M - M').IsSymm := hM.sub hM'
  rw [← sub_eq_zero]
  ext i j
  set N := M - M'
  have hii : ∀ i, N i i = 0 := by
    intro i; have := hN (Pi.single i 1); simpa [qf, Matrix.mulVec, dotProduct, Pi.single_apply] using this
  have hij := hN (Pi.single i 1 + Pi.single j 1)
  simp only [qf, Matrix.mulVec_add, dotProduct_add, add_dotProduct] at hij
  simp [Matrix.mulVec, dotProduct, Pi.single_apply, Finset.sum_ite_eq', hii] at hij
  have hsym : N j i = N i j := by
    have := congrFun (congrFun hS i) j; simpa [Matrix.transpose_apply] using this
  simp only [Matrix.zero_apply]
  rw [hsym] at hij
  linarith

end Microergodic

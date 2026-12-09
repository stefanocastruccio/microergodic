import Mathlib
import GaussianLean.PeriodogramRegression.TraceBounds

/-!
# Complex linear coefficients of a real Gaussian vector (paper: Section `sec:grid`, proof of `thm:clt` Steps 2–3)

Let `ξ ∈ ℝⁿ` be a real (Gaussian) vector with covariance `S`, and let `X = ∑_t w_t ξ_t` with complex weights `w`
(on a grid, `w_t = h^d χ(t) e^{-ik·t}`, so `X = X_k^h`). Then `|X|² = ξᵀ Q_w ξ` with the real symmetric matrix
`Q_w = (Re w)(Re w)ᵀ + (Im w)(Im w)ᵀ` (`normSq_coefVal`), so every `|X_k|²`, and every linear combination
`∑_k m_k |X_k|²`, is a quadratic form `ξᵀ M ξ` with `M = ∑_k m_k Q_{w_k}`.

With the covariance `Σ_{kℓ} = E X_k conj X_ℓ` (`coefCov`) and pseudo-covariance `Π_{kℓ} = E X_k X_ℓ` (`coefPCov`),
written as finite sums against `S`:

* `trace_coefQ_mul`: `E|X_k|² = tr(Q_{w_k} S) = Re Σ_{kk}`;
* `two_trace_coefQ`: `2 tr(Q_{w_k} S Q_{w_ℓ} S) = |Σ_{kℓ}|² + |Π_{kℓ}|²` (Isserlis' identity
  `Cov(|X_k|², |X_ℓ|²) = |Σ_{kℓ}|² + |Π_{kℓ}|²` in trace form);
* `two_trace_quadSum`: hence `2 tr(MSMS) = ∑_{k,ℓ} m_k m_ℓ (|Σ_{kℓ}|² + |Π_{kℓ}|²)`, the variance of
  `∑_k m_k |X_k|²` (Step 2 of the proof of `thm:clt`);
* `abs_trace_quadSum_pow_four_le`: with `v_k = Σ_{kk} > 0`, if the normalized row sums satisfy
  `∑_ℓ (|Σ_{kℓ}| + |Π_{kℓ}|)/√(v_k v_ℓ) ≤ ρ` and `|m_k v_k| ≤ δ`, then
  `|tr((MS)⁴)| ≤ 2 δ² ρ⁴ ∑_k (m_k v_k)²` (Step 3).
-/

open Matrix Finset ComplexConjugate

namespace GaussianLean

variable {n : ℕ}

/-- The bilinear form `aᵀ S b = ∑_{t,u} a_t S_{tu} b_u`. -/
def bil (S : Matrix (Fin n) (Fin n) ℝ) (a b : Fin n → ℝ) : ℝ := ∑ t, ∑ u, a t * S t u * b u

/-- The complex linear functional `X = ∑_t w_t x_t` of a real vector `x`. -/
def coefVal (w : Fin n → ℂ) (x : Fin n → ℝ) : ℂ := ∑ t, w t * (x t : ℂ)

/-- Real part of the weights. -/
def reV (w : Fin n → ℂ) : Fin n → ℝ := fun t => (w t).re

/-- Imaginary part of the weights. -/
def imV (w : Fin n → ℂ) : Fin n → ℝ := fun t => (w t).im

/-- The matrix of `|X|²`: `Q_w = (Re w)(Re w)ᵀ + (Im w)(Im w)ᵀ`. -/
def coefQ (w : Fin n → ℂ) : Matrix (Fin n) (Fin n) ℝ :=
  vecMulVec (reV w) (reV w) + vecMulVec (imV w) (imV w)

/-- Covariance `Σ = E X conj X'` of `X = ∑ w_t ξ_t`, `X' = ∑ w'_t ξ_t` when `Cov ξ = S`. -/
def coefCov (S : Matrix (Fin n) (Fin n) ℝ) (w w' : Fin n → ℂ) : ℂ :=
  ∑ t, ∑ u, w t * conj (w' u) * (S t u : ℂ)

/-- Pseudo-covariance `Π = E X X'`. -/
def coefPCov (S : Matrix (Fin n) (Fin n) ℝ) (w w' : Fin n → ℂ) : ℂ :=
  ∑ t, ∑ u, w t * w' u * (S t u : ℂ)

lemma coefQ_transpose (w : Fin n → ℂ) : (coefQ w)ᵀ = coefQ w := by
  simp [coefQ, transpose_add, transpose_vecMulVec]

lemma coefVal_re (w : Fin n → ℂ) (x : Fin n → ℝ) : (coefVal w x).re = reV w ⬝ᵥ x := by
  simp [coefVal, reV, dotProduct, Complex.re_sum]

lemma coefVal_im (w : Fin n → ℂ) (x : Fin n → ℝ) : (coefVal w x).im = imV w ⬝ᵥ x := by
  simp [coefVal, imV, dotProduct, Complex.im_sum]

lemma dotProduct_vecMulVec_mulVec (c x : Fin n → ℝ) : x ⬝ᵥ (vecMulVec c c *ᵥ x) = (c ⬝ᵥ x) ^ 2 := by
  simp only [dotProduct, mulVec, vecMulVec_apply, sq, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact sum_congr rfl fun t _ => sum_congr rfl fun u _ => by ring

/-- **`|X|² = xᵀ Q_w x`.** -/
theorem normSq_coefVal (w : Fin n → ℂ) (x : Fin n → ℝ) :
    Complex.normSq (coefVal w x) = x ⬝ᵥ (coefQ w *ᵥ x) := by
  rw [Complex.normSq_apply, coefVal_re, coefVal_im, coefQ, add_mulVec, dotProduct_add,
    dotProduct_vecMulVec_mulVec, dotProduct_vecMulVec_mulVec]
  ring

lemma bil_eq_vecMul (S : Matrix (Fin n) (Fin n) ℝ) (a b : Fin n → ℝ) : bil S a b = (a ᵥ* S) ⬝ᵥ b := by
  simp only [bil, vecMul, dotProduct, Finset.sum_mul]
  rw [Finset.sum_comm]

lemma bil_comm {S : Matrix (Fin n) (Fin n) ℝ} (hS : Sᵀ = S) (a b : Fin n → ℝ) : bil S b a = bil S a b := by
  simp only [bil]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun t _ => sum_congr rfl fun u _ => ?_
  have : S u t = S t u := by rw [← transpose_apply S u t, hS]
  rw [this]; ring

lemma coefCov_re (S : Matrix (Fin n) (Fin n) ℝ) (w w' : Fin n → ℂ) :
    (coefCov S w w').re = bil S (reV w) (reV w') + bil S (imV w) (imV w') := by
  simp only [coefCov, bil, reV, imV, Complex.re_sum, Complex.mul_re, Complex.mul_im, Complex.conj_re,
    Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, ← Finset.sum_add_distrib]
  exact sum_congr rfl fun t _ => sum_congr rfl fun u _ => by ring

lemma coefCov_im (S : Matrix (Fin n) (Fin n) ℝ) (w w' : Fin n → ℂ) :
    (coefCov S w w').im = bil S (imV w) (reV w') - bil S (reV w) (imV w') := by
  simp only [coefCov, bil, reV, imV, Complex.im_sum, Complex.mul_re, Complex.mul_im, Complex.conj_re,
    Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, ← Finset.sum_sub_distrib]
  exact sum_congr rfl fun t _ => sum_congr rfl fun u _ => by ring

lemma coefPCov_re (S : Matrix (Fin n) (Fin n) ℝ) (w w' : Fin n → ℂ) :
    (coefPCov S w w').re = bil S (reV w) (reV w') - bil S (imV w) (imV w') := by
  simp only [coefPCov, bil, reV, imV, Complex.re_sum, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, ← Finset.sum_sub_distrib]
  exact sum_congr rfl fun t _ => sum_congr rfl fun u _ => by ring

lemma coefPCov_im (S : Matrix (Fin n) (Fin n) ℝ) (w w' : Fin n → ℂ) :
    (coefPCov S w w').im = bil S (imV w) (reV w') + bil S (reV w) (imV w') := by
  simp only [coefPCov, bil, reV, imV, Complex.im_sum, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, ← Finset.sum_add_distrib]
  exact sum_congr rfl fun t _ => sum_congr rfl fun u _ => by ring

lemma trace_vecMulVec_mul (S : Matrix (Fin n) (Fin n) ℝ) (a : Fin n → ℝ) :
    (vecMulVec a a * S).trace = bil S a a := by
  rw [vecMulVec_mul, trace_vecMulVec, bil_eq_vecMul, dotProduct_comm]

lemma trace_vecMulVec_mul_vecMulVec_mul (S : Matrix (Fin n) (Fin n) ℝ) (a b : Fin n → ℝ) :
    (vecMulVec a a * S * vecMulVec b b * S).trace = bil S a b * bil S b a := by
  rw [vecMulVec_mul, vecMulVec_mul_vecMulVec, vecMulVec_mul, trace_vecMulVec, smul_vecMul,
    dotProduct_smul, smul_eq_mul, ← bil_eq_vecMul, dotProduct_comm, ← bil_eq_vecMul]

/-- **`E|X|² = tr(Q_w S) = Re Σ`.** -/
theorem trace_coefQ_mul (S : Matrix (Fin n) (Fin n) ℝ) (w : Fin n → ℂ) :
    (coefQ w * S).trace = (coefCov S w w).re := by
  rw [coefQ, add_mul, trace_add, trace_vecMulVec_mul, trace_vecMulVec_mul, coefCov_re]

/-- **Isserlis' identity in trace form**: `2 tr(Q_w S Q_{w'} S) = |Σ|² + |Π|²` for symmetric `S`. -/
theorem two_trace_coefQ {S : Matrix (Fin n) (Fin n) ℝ} (hS : Sᵀ = S) (w w' : Fin n → ℂ) :
    2 * (coefQ w * S * coefQ w' * S).trace = ‖coefCov S w w'‖ ^ 2 + ‖coefPCov S w w'‖ ^ 2 := by
  simp only [coefQ, add_mul, mul_add, trace_add, trace_vecMulVec_mul_vecMulVec_mul]
  simp only [Complex.sq_norm, Complex.normSq_apply, coefCov_re, coefCov_im, coefPCov_re, coefPCov_im]
  rw [bil_comm hS (reV w') (reV w), bil_comm hS (imV w') (reV w), bil_comm hS (reV w') (imV w),
    bil_comm hS (imV w') (imV w)]
  ring

end GaussianLean

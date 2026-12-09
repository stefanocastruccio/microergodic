import Mathlib
import GaussianLean.PeriodogramRegression.CoefficientSums
import GaussianLean.Matrices.LeastSquares

/-!
# The periodogram regression estimator as a vector of quadratic forms
(paper: Section `sec:estimator` and Section `sec:grid`; proof of `thm:clt`)

Frequencies form a finite set `𝒦 ⊆ ι`; at frequency `k` the coefficient is `X_k = ∑_t w_k(t) ξ_t`, the regressors are
`a(k) ∈ ℝᵖ` and the normalization is `B₀(k)`. The estimator (`lsPgram`) is
`μ̂ = H⁻¹ ∑_{k ∈ 𝒦} a(k) Z_k`, `Z_k = |X_k|²/B₀(k)`, `H = ∑_{k ∈ 𝒦} a(k)a(k)ᵀ` (`gramOn`), normalized by
`D = diag(H)` (`gramDiag`), `H̃ = D^{-1/2} H D^{-1/2}` (`normGram`).

* `inner_lsPgram`: `tᵀ D^{1/2}(μ̂ - μ) = ξᵀ M_t ξ - tᵀ D^{1/2} μ` with `M_t = ∑_k u_t(k)/B₀(k) Q_{w_k}` (`pgramM`)
  and `u_t(k) = tᵀ D^{1/2} H⁻¹ a(k)` (`uW`), exactly as in the paper;
* `trace_pgramM_mul`: `tr(M_t S) = ∑_k u_t(k) v_k/B₀(k)`, `v_k = E|X_k|²`;
* `bias_identity`: `tr(M_t S) - tᵀ D^{1/2} μ = tᵀ D^{1/2} H⁻¹ ∑_k ϱ_k a(k)`, `ϱ_k = v_k/B₀(k) - a(k)ᵀμ`;
* `sum_uW_sq`: `∑_k u_t(k)² = tᵀ D^{1/2} H⁻¹ D^{1/2} t`;
* `uW_eq_normGram`: `u_t(k) = tᵀ H̃⁻¹ D^{-1/2} a(k)`;
* `two_trace_pgramM`: `2 tr(M_t S M_t S) = ∑_{k,ℓ} (u_t(k)/B₀(k))(u_t(ℓ)/B₀(ℓ))(|Σ_{kℓ}|² + |Π_{kℓ}|²)`.
-/

open Matrix Finset

namespace GaussianLean

variable {ι : Type*} {p n : ℕ}

/-- `H = ∑_{k ∈ 𝒦} a(k) a(k)ᵀ`. -/
def gramOn (K : Finset ι) (a : ι → Fin p → ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  ∑ k ∈ K, vecMulVec (a k) (a k)

/-- `D_{jj} = H_{jj} = ∑_{k ∈ 𝒦} a_j(k)²`. -/
def gramDiag (K : Finset ι) (a : ι → Fin p → ℝ) (j : Fin p) : ℝ := ∑ k ∈ K, a k j ^ 2

/-- `D^{1/2}` as a diagonal matrix. -/
noncomputable def sqrtD (K : Finset ι) (a : ι → Fin p → ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  diagonal fun j => Real.sqrt (gramDiag K a j)

/-- `D^{-1/2}`. -/
noncomputable def invSqrtD (K : Finset ι) (a : ι → Fin p → ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  diagonal fun j => (Real.sqrt (gramDiag K a j))⁻¹

/-- The normalized Gram matrix `H̃ = D^{-1/2} H D^{-1/2}`. -/
noncomputable def normGram (K : Finset ι) (a : ι → Fin p → ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  invSqrtD K a * gramOn K a * invSqrtD K a

/-- **The estimator** `μ̂ = H⁻¹ ∑_{k ∈ 𝒦} a(k) |X_k|²/B₀(k)`, as a function of the data vector `x`. -/
noncomputable def lsPgram (K : Finset ι) (w : ι → Fin n → ℂ) (a : ι → Fin p → ℝ) (B0 : ι → ℝ)
    (x : Fin n → ℝ) : Fin p → ℝ :=
  (gramOn K a)⁻¹ *ᵥ ∑ k ∈ K, (Complex.normSq (coefVal (w k) x) / B0 k) • a k

/-- The paper's weights `u_t(k) = tᵀ D^{1/2} H⁻¹ a(k)`. -/
noncomputable def uW (K : Finset ι) (a : ι → Fin p → ℝ) (t : Fin p → ℝ) (k : ι) : ℝ :=
  t ⬝ᵥ ((sqrtD K a * (gramOn K a)⁻¹) *ᵥ a k)

/-- The matrix of `tᵀ D^{1/2} μ̂` as a quadratic form: `M_t = ∑_k u_t(k)/B₀(k) Q_{w_k}`. -/
noncomputable def pgramM (K : Finset ι) (w : ι → Fin n → ℂ) (a : ι → Fin p → ℝ) (B0 : ι → ℝ)
    (t : Fin p → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  quadSum (fun k : K => w k) (fun k : K => uW K a t k / B0 k)

lemma pgramM_transpose (K : Finset ι) (w : ι → Fin n → ℂ) (a : ι → Fin p → ℝ) (B0 : ι → ℝ)
    (t : Fin p → ℝ) : (pgramM K w a B0 t)ᵀ = pgramM K w a B0 t :=
  quadSum_transpose _ _

lemma gramOn_transpose (K : Finset ι) (a : ι → Fin p → ℝ) : (gramOn K a)ᵀ = gramOn K a := by
  simp [gramOn, transpose_sum, transpose_vecMulVec]

lemma gramOn_mulVec (K : Finset ι) (a : ι → Fin p → ℝ) (μ : Fin p → ℝ) :
    gramOn K a *ᵥ μ = ∑ k ∈ K, (a k ⬝ᵥ μ) • a k := by
  simp only [gramOn, sum_mulVec, vecMulVec_mulVec, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
  refine sum_congr rfl fun k _ => ?_
  ext j; simp [mul_comm]

lemma gramOn_apply_diag (K : Finset ι) (a : ι → Fin p → ℝ) (j : Fin p) :
    gramOn K a j j = gramDiag K a j := by
  simp [gramOn, gramDiag, Matrix.sum_apply, vecMulVec_apply, sq]

/-- **Representation**: `tᵀ D^{1/2}(μ̂ - μ) = xᵀ M_t x - tᵀ D^{1/2} μ`. -/
theorem inner_lsPgram (K : Finset ι) (w : ι → Fin n → ℂ) (a : ι → Fin p → ℝ) (B0 : ι → ℝ)
    (μ t : Fin p → ℝ) (x : Fin n → ℝ) :
    t ⬝ᵥ (sqrtD K a *ᵥ (lsPgram K w a B0 x - μ)) =
      x ⬝ᵥ (pgramM K w a B0 t *ᵥ x) - t ⬝ᵥ (sqrtD K a *ᵥ μ) := by
  rw [mulVec_sub, dotProduct_sub, pgramM, quadForm_quadSum]
  congr 1
  rw [lsPgram, mulVec_mulVec, mulVec_sum, dotProduct_sum]
  rw [← Finset.sum_coe_sort K]
  refine sum_congr rfl fun k _ => ?_
  rw [mulVec_smul, dotProduct_smul, smul_eq_mul, uW]
  ring

/-- `tr(M_t S) = ∑_k u_t(k) v_k / B₀(k)` with `v_k = Re Σ_{kk} = E|X_k|²`. -/
theorem trace_pgramM_mul (K : Finset ι) (w : ι → Fin n → ℂ) (a : ι → Fin p → ℝ) (B0 : ι → ℝ)
    (t : Fin p → ℝ) (S : Matrix (Fin n) (Fin n) ℝ) :
    (pgramM K w a B0 t * S).trace =
      ∑ k ∈ K, uW K a t k / B0 k * (coefCov S (w k) (w k)).re := by
  rw [pgramM, quadSum, Finset.sum_mul, trace_sum, ← Finset.sum_coe_sort K]
  refine sum_congr rfl fun k _ => ?_
  rw [smul_mul_assoc, trace_smul, trace_coefQ_mul, smul_eq_mul]

/-- **Bias identity**: `tr(M_t S) - tᵀ D^{1/2} μ = tᵀ D^{1/2} H⁻¹ ∑_k ϱ_k a(k)` with
`ϱ_k = v_k/B₀(k) - a(k)ᵀ μ`, when `H` is invertible. -/
theorem bias_identity (K : Finset ι) (w : ι → Fin n → ℂ) (a : ι → Fin p → ℝ) (B0 : ι → ℝ)
    (μ t : Fin p → ℝ) (S : Matrix (Fin n) (Fin n) ℝ) (hH : IsUnit (gramOn K a).det) :
    (pgramM K w a B0 t * S).trace - t ⬝ᵥ (sqrtD K a *ᵥ μ) =
      t ⬝ᵥ ((sqrtD K a * (gramOn K a)⁻¹) *ᵥ
        ∑ k ∈ K, ((coefCov S (w k) (w k)).re / B0 k - a k ⬝ᵥ μ) • a k) := by
  have hμ : (sqrtD K a * (gramOn K a)⁻¹) *ᵥ ∑ k ∈ K, (a k ⬝ᵥ μ) • a k = sqrtD K a *ᵥ μ := by
    rw [← gramOn_mulVec, mulVec_mulVec, Matrix.mul_assoc, nonsing_inv_mul _ hH, Matrix.mul_one]
  simp only [sub_smul, sum_sub_distrib, mulVec_sub, dotProduct_sub, hμ]
  congr 1
  rw [trace_pgramM_mul, mulVec_sum, dotProduct_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [mulVec_smul, dotProduct_smul, smul_eq_mul, uW]
  ring

/-- `∑_k u_t(k)² = tᵀ D^{1/2} H⁻¹ D^{1/2} t` (end of Step 2). -/
theorem sum_uW_sq (K : Finset ι) (a : ι → Fin p → ℝ) (t : Fin p → ℝ) (hH : IsUnit (gramOn K a).det) :
    ∑ k ∈ K, uW K a t k ^ 2 = t ⬝ᵥ ((sqrtD K a * (gramOn K a)⁻¹ * sqrtD K a) *ᵥ t) := by
  set H := gramOn K a
  set L := sqrtD K a * H⁻¹
  have hHs : (H⁻¹)ᵀ = H⁻¹ := by rw [transpose_nonsing_inv, gramOn_transpose]
  have hDs : (sqrtD K a)ᵀ = sqrtD K a := by simp [sqrtD]
  set v := Lᵀ *ᵥ t
  have hk : ∀ k, uW K a t k = v ⬝ᵥ a k := by
    intro k
    rw [uW, dotProduct_mulVec, ← mulVec_transpose]
  simp_rw [hk, sq]
  have hsum : ∑ k ∈ K, (v ⬝ᵥ a k) * (v ⬝ᵥ a k) = v ⬝ᵥ (H *ᵥ v) := by
    rw [gramOn_mulVec, dotProduct_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [dotProduct_smul, smul_eq_mul, dotProduct_comm (a k) v]
  rw [hsum]
  simp only [v, L, transpose_mul, hHs, hDs, mulVec_mulVec, dotProduct_mulVec]
  rw [← Matrix.mul_assoc H, mul_nonsing_inv _ hH, Matrix.one_mul, ← vecMul_transpose, vecMul_vecMul,
    transpose_mul, hHs, hDs]

/-- `D^{1/2} H⁻¹ = H̃⁻¹ D^{-1/2}` for `D > 0` and `H` invertible. -/
theorem sqrtD_mul_inv (K : Finset ι) (a : ι → Fin p → ℝ) (hD : ∀ j, 0 < gramDiag K a j)
    (hH : IsUnit (gramOn K a).det) :
    sqrtD K a * (gramOn K a)⁻¹ = (normGram K a)⁻¹ * invSqrtD K a := by
  have h := normalized_inv (gramOn K a) hH (gramDiag K a) hD
  have hs : ∀ j, Real.sqrt (gramDiag K a j) ≠ 0 := fun j => (Real.sqrt_pos.mpr (hD j)).ne'
  have hDD' : sqrtD K a * invSqrtD K a = 1 := by
    rw [sqrtD, invSqrtD, diagonal_mul_diagonal, ← diagonal_one]; congr 1; ext j; simp [hs j]
  rw [normGram, invSqrtD, ← h, sqrtD, Matrix.mul_assoc, Matrix.mul_assoc]
  rw [show diagonal (fun j => Real.sqrt (gramDiag K a j)) * diagonal
      (fun j => (Real.sqrt (gramDiag K a j))⁻¹) = 1 from hDD', Matrix.mul_one]

/-- `u_t(k) = tᵀ H̃⁻¹ D^{-1/2} a(k)`. -/
theorem uW_eq_normGram (K : Finset ι) (a : ι → Fin p → ℝ) (hD : ∀ j, 0 < gramDiag K a j)
    (hH : IsUnit (gramOn K a).det) (t : Fin p → ℝ) (k : ι) :
    uW K a t k = t ⬝ᵥ ((normGram K a)⁻¹ *ᵥ (invSqrtD K a *ᵥ a k)) := by
  rw [uW, sqrtD_mul_inv K a hD hH, mulVec_mulVec]

/-- **Variance identity** (Isserlis): `2 tr(M_t S M_t S) = ∑_{k,ℓ} m_k m_ℓ (|Σ_{kℓ}|² + |Π_{kℓ}|²)`,
`m_k = u_t(k)/B₀(k)`. -/
theorem two_trace_pgramM (K : Finset ι) (w : ι → Fin n → ℂ) (a : ι → Fin p → ℝ) (B0 : ι → ℝ)
    (t : Fin p → ℝ) {S : Matrix (Fin n) (Fin n) ℝ} (hS : Sᵀ = S) :
    2 * (pgramM K w a B0 t * S * pgramM K w a B0 t * S).trace =
      ∑ k ∈ K, ∑ l ∈ K, uW K a t k / B0 k * (uW K a t l / B0 l) *
        (‖coefCov S (w k) (w l)‖ ^ 2 + ‖coefPCov S (w k) (w l)‖ ^ 2) := by
  classical
  rw [pgramM, two_trace_quadSum hS, ← Finset.sum_coe_sort K]
  refine sum_congr rfl fun k _ => ?_
  rw [← Finset.sum_coe_sort K]

/-- `H` is invertible when `H̃` is invertible. -/
theorem isUnit_gramOn_of_normGram (K : Finset ι) (a : ι → Fin p → ℝ)
    (hH : IsUnit (normGram K a).det) : IsUnit (gramOn K a).det := by
  rw [normGram, det_mul, det_mul, invSqrtD, det_diagonal] at hH
  rw [isUnit_iff_ne_zero] at hH ⊢
  intro h0
  exact hH (by rw [h0]; ring)

end GaussianLean

import Mathlib
import GaussianLean.PeriodogramRegression.Algebra

/-!
# Unknown smoothness: the algebra of the one-step estimator
(paper: Section `sec:unknownbeta`, Theorem `thm:unknownbeta`; Section
`app:unknownbeta`, "The estimator", Proposition `prop:onestep`, steps (a) "Exact expansion" and "Centered coordinates")

* `onestep_expansion`: equation `(eq:onestep)`. If `θ̂ = θ̃ + H⁻¹∑_k ∇m_k (Z_k - m_k(θ̃))`, `H = ∑_k ∇m_k∇m_kᵀ`, and
  `Z_k - m_k(θ̃) = (Z_k - Z̄_k) + ϱ_k + ∇m_kᵀ(θ - θ̃) + q_k`, then `θ̂ - θ = H⁻¹∑_k ∇m_k{(Z_k - Z̄_k) + ϱ_k + q_k}`
  ("The linear term cancels `θ̃ - θ` exactly").
* `centerMat`, `centered_onestep`: the centered coordinates `𝖰 = I + c e_β e_0ᵀ`, `∇^c m_k = 𝖰∇m_k`,
  `𝓗^c = 𝖰𝓗𝖰ᵀ` and `θ̂ - θ = 𝖰ᵀφ`, `φ = 𝓗^{c,-1}∑_k ∇^c m_k r_k`; `centerMat_transpose_mulVec_*` read off
  `β̂ - β = φ_β`, `μ̂_j - μ_j = φ_j` (`j ≠ 0`), `μ̂_0 - μ_0 = φ_0 + c φ_β`.
* `scaleReg`: rescaling a regressor by `c_j > 0` leaves the normalized Gram matrix and the normalized error
  `D^{1/2}(μ̂ - μ)` unchanged (`normGram_scaleReg`, `sqrtD_lsPgram_scaleReg`); used to pass from the
  logarithmically growing regressor `λ_N` to a bounded one in the Step-2 machinery.
-/

open Matrix Finset GaussianLean

namespace Microergodic

variable {ι : Type*} {p n : ℕ}

/-! ### Equation `(eq:onestep)` -/

/-- **Equation `(eq:onestep)`** of the proof of Proposition `prop:onestep`: the linear term cancels `θ̃ - θ`
exactly. Here `g k = ∇m_k(θ̃)`, `mt k = m_k(θ̃)`, `e k = Z_k - Z̄_k`, `ϱ k = Z̄_k - m_k(θ)`, `q k` the Taylor
remainder. -/
theorem onestep_expansion (K : Finset ι) (g : ι → Fin p → ℝ) (Z mt e ϱ q : ι → ℝ) (θt θ : Fin p → ℝ)
    (hH : IsUnit (gramOn K g).det)
    (hZ : ∀ k ∈ K, Z k - mt k = e k + ϱ k + g k ⬝ᵥ (θ - θt) + q k) :
    θt + (gramOn K g)⁻¹ *ᵥ ∑ k ∈ K, (Z k - mt k) • g k - θ =
      (gramOn K g)⁻¹ *ᵥ ∑ k ∈ K, (e k + ϱ k + q k) • g k := by
  have hsum : ∑ k ∈ K, (Z k - mt k) • g k =
      ∑ k ∈ K, (e k + ϱ k + q k) • g k + gramOn K g *ᵥ (θ - θt) := by
    rw [gramOn_mulVec, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [hZ k hk, ← add_smul]; congr 1; ring
  rw [hsum, mulVec_add, mulVec_mulVec, nonsing_inv_mul _ hH, one_mulVec]
  abel

/-! ### Centered coordinates -/

/-- `𝖰 = I + c e_β e_0ᵀ`. -/
def centerMat (i0 iβ : Fin p) (c : ℝ) : Matrix (Fin p) (Fin p) ℝ := 1 + Matrix.single iβ i0 c

lemma single_mul_single_eq_zero {i0 iβ : Fin p} (h : i0 ≠ iβ) (c c' : ℝ) :
    Matrix.single iβ i0 c * Matrix.single iβ i0 c' = 0 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.single_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun x _ => ?_
  by_cases h1 : iβ = x ∧ i0 = j
  · by_cases h2 : iβ = i ∧ i0 = x
    · exact absurd (h2.2.trans h1.1.symm) h
    · simp [h2]
  · simp [h1]

lemma centerMat_mul_inv {i0 iβ : Fin p} (h : i0 ≠ iβ) (c : ℝ) :
    centerMat i0 iβ c * centerMat i0 iβ (-c) = 1 := by
  simp only [centerMat, add_mul, mul_add, one_mul, mul_one, single_mul_single_eq_zero h, add_zero]
  rw [add_assoc, ← Matrix.single_add, add_neg_cancel, Matrix.single_zero, add_zero]

lemma isUnit_det_centerMat {i0 iβ : Fin p} (h : i0 ≠ iβ) (c : ℝ) : IsUnit (centerMat i0 iβ c).det :=
  isUnit_det_of_right_inverse (centerMat_mul_inv h c)

/-- `∑_k (Q a_k)(Q a_k)ᵀ = Q H Qᵀ`. -/
lemma gramOn_mulVec_left (K : Finset ι) (Q : Matrix (Fin p) (Fin p) ℝ) (g : ι → Fin p → ℝ) :
    gramOn K (fun k => Q *ᵥ g k) = Q * gramOn K g * Qᵀ := by
  simp only [gramOn, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  ext i j
  simp only [vecMulVec_apply, Matrix.mul_apply, mulVec, dotProduct, transpose_apply, Finset.sum_mul,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- **Centered coordinates**: with `∇^c m_k = Q∇m_k` and `𝓗^c = Q𝓗Qᵀ` (`Q` invertible),
`𝓗⁻¹∑_k r_k∇m_k = Qᵀφ`, `φ = 𝓗^{c,-1}∑_k r_k∇^c m_k`. -/
theorem centered_onestep (K : Finset ι) (Q : Matrix (Fin p) (Fin p) ℝ) (hQ : IsUnit Q.det)
    (g : ι → Fin p → ℝ) (r : ι → ℝ) :
    (gramOn K g)⁻¹ *ᵥ ∑ k ∈ K, r k • g k =
      Qᵀ *ᵥ ((gramOn K fun k => Q *ᵥ g k)⁻¹ *ᵥ ∑ k ∈ K, r k • (Q *ᵥ g k)) := by
  have hQt : IsUnit Qᵀ.det := by rwa [det_transpose]
  have hs : ∑ k ∈ K, r k • (Q *ᵥ g k) = Q *ᵥ ∑ k ∈ K, r k • g k := by
    rw [mulVec_sum]; simp_rw [mulVec_smul]
  rw [hs, gramOn_mulVec_left, Matrix.mul_inv_rev, Matrix.mul_inv_rev, mulVec_mulVec, mulVec_mulVec,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc _ Q⁻¹ Q, nonsing_inv_mul _ hQ, Matrix.mul_one,
    mul_nonsing_inv _ hQt, Matrix.one_mul]

lemma centerMat_transpose_mulVec_apply_zero {i0 iβ : Fin p} (c : ℝ) (φ : Fin p → ℝ) :
    ((centerMat i0 iβ c)ᵀ *ᵥ φ) i0 = φ i0 + c * φ iβ := by
  simp [centerMat, Matrix.mulVec, dotProduct, Matrix.single_apply, transpose_apply,
    Matrix.one_apply, add_mul, Finset.sum_add_distrib, ite_mul]

lemma centerMat_transpose_mulVec_apply_ne {i0 iβ : Fin p} (c : ℝ) (φ : Fin p → ℝ) {j : Fin p} (hj : j ≠ i0) :
    ((centerMat i0 iβ c)ᵀ *ᵥ φ) j = φ j := by
  simp [centerMat, Matrix.mulVec, dotProduct, transpose_apply, Matrix.one_apply, ite_mul, Ne.symm hj]

/-! ### Rescaling a regressor -/

/-- Regressors rescaled coordinatewise, `a'_j(k) = c_j a_j(k)`. -/
def scaleReg (c : Fin p → ℝ) (a : ι → Fin p → ℝ) : ι → Fin p → ℝ := fun k j => c j * a k j

lemma scaleReg_eq_mulVec (c : Fin p → ℝ) (a : ι → Fin p → ℝ) (k : ι) :
    scaleReg c a k = diagonal c *ᵥ a k := by
  ext j; simp [scaleReg, mulVec_diagonal]

lemma gramOn_scaleReg (K : Finset ι) (c : Fin p → ℝ) (a : ι → Fin p → ℝ) :
    gramOn K (scaleReg c a) = diagonal c * gramOn K a * diagonal c := by
  have := gramOn_mulVec_left K (diagonal c) a
  simp only [← scaleReg_eq_mulVec] at this
  rw [this, diagonal_transpose]

lemma gramDiag_scaleReg (K : Finset ι) (c : Fin p → ℝ) (a : ι → Fin p → ℝ) (j : Fin p) :
    gramDiag K (scaleReg c a) j = c j ^ 2 * gramDiag K a j := by
  simp only [gramDiag, scaleReg, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by ring

lemma sqrt_gramDiag_scaleReg (K : Finset ι) {c : Fin p → ℝ} (hc : ∀ j, 0 < c j) (a : ι → Fin p → ℝ)
    (j : Fin p) : Real.sqrt (gramDiag K (scaleReg c a) j) = c j * Real.sqrt (gramDiag K a j) := by
  rw [gramDiag_scaleReg, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (hc j).le]

lemma normGram_scaleReg (K : Finset ι) {c : Fin p → ℝ} (hc : ∀ j, 0 < c j) (a : ι → Fin p → ℝ) :
    normGram K (scaleReg c a) = normGram K a := by
  ext i j
  simp only [normGram, invSqrtD, gramOn_scaleReg, diagonal_mul, mul_diagonal, sqrt_gramDiag_scaleReg K hc]
  have hi := (hc i).ne'; have hj := (hc j).ne'
  rw [mul_inv, mul_inv]
  field_simp

lemma isUnit_gramOn_scaleReg (K : Finset ι) {c : Fin p → ℝ} (hc : ∀ j, c j ≠ 0) (a : ι → Fin p → ℝ)
    (hH : IsUnit (gramOn K a).det) : IsUnit (gramOn K (scaleReg c a)).det := by
  rw [gramOn_scaleReg, det_mul, det_mul, det_diagonal]
  have : (∏ j, c j) ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => hc j
  exact ((isUnit_iff_ne_zero.2 this).mul hH).mul (isUnit_iff_ne_zero.2 this)

/-- The estimator with rescaled regressors: `μ̂'_j = μ̂_j / c_j`. -/
lemma lsPgram_scaleReg (K : Finset ι) (w : ι → Fin n → ℂ) {c : Fin p → ℝ} (hc : ∀ j, c j ≠ 0)
    (a : ι → Fin p → ℝ) (B0 : ι → ℝ) (x : Fin n → ℝ) (hH : IsUnit (gramOn K a).det) :
    lsPgram K w (scaleReg c a) B0 x = fun j => lsPgram K w a B0 x j / c j := by
  set b := ∑ k ∈ K, (Complex.normSq (coefVal (w k) x) / B0 k) • a k
  have hH' := isUnit_gramOn_scaleReg K hc a hH
  have hb' : ∑ k ∈ K, (Complex.normSq (coefVal (w k) x) / B0 k) • scaleReg c a k = diagonal c *ᵥ b := by
    simp only [b, mulVec_sum, mulVec_smul, scaleReg_eq_mulVec]
  set y : Fin p → ℝ := fun j => lsPgram K w a B0 x j / c j
  have hy : diagonal c *ᵥ y = lsPgram K w a B0 x := by
    ext j; simp [y, mulVec_diagonal, mul_div_cancel₀ _ (hc j)]
  have key : gramOn K (scaleReg c a) *ᵥ y = diagonal c *ᵥ b := by
    rw [gramOn_scaleReg, ← mulVec_mulVec, ← mulVec_mulVec, hy, lsPgram]
    congr 1
    rw [mulVec_mulVec, mul_nonsing_inv _ hH, one_mulVec]
  show (gramOn K (scaleReg c a))⁻¹ *ᵥ _ = y
  rw [hb', ← key, mulVec_mulVec, nonsing_inv_mul _ hH', one_mulVec]

/-- **Rescaling leaves `D^{1/2}(μ̂ - μ)` unchanged**: with `c_j > 0`, `μ'_j = μ_j/c_j`,
`D'^{1/2}(μ̂' - μ') = D^{1/2}(μ̂ - μ)`. -/
theorem sqrtD_lsPgram_scaleReg (K : Finset ι) (w : ι → Fin n → ℂ) {c : Fin p → ℝ} (hc : ∀ j, 0 < c j)
    (a : ι → Fin p → ℝ) (B0 : ι → ℝ) (x : Fin n → ℝ) (hH : IsUnit (gramOn K a).det) (μ : Fin p → ℝ) :
    sqrtD K (scaleReg c a) *ᵥ (lsPgram K w (scaleReg c a) B0 x - fun j => μ j / c j) =
      sqrtD K a *ᵥ (lsPgram K w a B0 x - μ) := by
  rw [lsPgram_scaleReg K w (fun j => (hc j).ne') a B0 x hH]
  ext j
  simp only [sqrtD, mulVec_diagonal, Pi.sub_apply, sqrt_gramDiag_scaleReg K hc]
  have := (hc j).ne'
  field_simp

end Microergodic

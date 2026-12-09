import Mathlib
import GaussianLean.GaussianMeasures.LinearImage
import GaussianLean.Matrices.SimultaneousDiag
import GaussianLean.Moments.RealMoments

/-!
# Gaussian quadratic forms (paper: Lemma `lem:qf`, finite-dimensional part; proof of `thm:clt`, Step 3)

For `X ~ N(0, S)` in `ℝⁿ` (Mathlib's `multivariateGaussian 0 S`, `S` positive semidefinite) and `M` symmetric:

* **representation** (proof of `lem:qf`): there are `R` with `R Rᵀ = S` and reals `τᵢ` with `Rᵀ M R = diag τ`,
  and the law of `XᵀMX` is the law of `∑ τᵢ ζᵢ²` with `ζᵢ` i.i.d. `N(0,1)`;
* `∑ τᵢ = tr(MS)`, `∑ τᵢ² = tr(MSMS)`, and more generally `∑ τᵢᵖ = tr((MS)ᵖ)`;
* `E[XᵀMX] = tr(MS)` and `Var(XᵀMX) = 2 tr(MSMS) = 2 ∑ τᵢ²` (the variance used in Step 3: `2∑τᵢ² = V_N`).
-/

open MeasureTheory ProbabilityTheory Matrix
open scoped NNReal ENNReal

namespace GaussianLean

variable {n : ℕ}

/-- The quadratic form `xᵀ M x` on `EuclideanSpace ℝ (Fin n)`. -/
def quadForm (M : Matrix (Fin n) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  x.ofLp ⬝ᵥ (M *ᵥ x.ofLp)

lemma continuous_quadForm (M : Matrix (Fin n) (Fin n) ℝ) : Continuous (quadForm M) := by
  unfold quadForm
  have h : Continuous fun x : EuclideanSpace ℝ (Fin n) => x.ofLp := PiLp.continuous_ofLp 2 _
  simp only [dotProduct, mulVec]
  fun_prop

/-- Factorization behind `lem:qf`: `R Rᵀ = S` and `Rᵀ M R = diag τ`. -/
theorem exists_factor_diag (S M : Matrix (Fin n) (Fin n) ℝ) (hS : S.PosSemidef) (hM : Mᵀ = M) :
    ∃ R : Matrix (Fin n) (Fin n) ℝ, R * Rᵀ = S ∧ ∃ τ : Fin n → ℝ, Rᵀ * M * R = diagonal τ := by
  obtain ⟨hSd, hU⟩ := GaussianLean.real_spectral S hS.isHermitian
  set U : Matrix (Fin n) (Fin n) ℝ := (hS.isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  set s := hS.isHermitian.eigenvalues
  set R0 := U * diagonal (fun i => Real.sqrt (s i))
  have hR0 : R0 * R0ᵀ = S := by
    simp only [R0, transpose_mul, diagonal_transpose]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (diagonal _), diagonal_mul_diagonal]
    have : (fun i => Real.sqrt (s i) * Real.sqrt (s i)) = fun i => s i := by
      funext i; exact Real.mul_self_sqrt (hS.eigenvalues_nonneg i)
    rw [this, ← Matrix.mul_assoc]; exact hSd.symm
  set B := R0ᵀ * M * R0
  have hB : B.IsHermitian := by
    unfold IsHermitian
    simp [B, conjTranspose_eq_transpose_of_trivial, transpose_mul, hM, Matrix.mul_assoc]
  obtain ⟨hBd, hV⟩ := GaussianLean.real_spectral B hB
  set V : Matrix (Fin n) (Fin n) ℝ := (hB.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  have hV' : V * Vᵀ = 1 := mul_eq_one_comm.mp hV
  refine ⟨R0 * V, ?_, fun i => hB.eigenvalues i, ?_⟩
  · rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc V, hV', Matrix.one_mul, hR0]
  · have : (R0 * V)ᵀ * M * (R0 * V) = Vᵀ * B * V := by
      simp only [B, transpose_mul, Matrix.mul_assoc]
    have h2 := congrArg (fun X => Vᵀ * X * V) hBd
    rw [this, h2]
    simp only [← Matrix.mul_assoc]
    rw [hV, Matrix.one_mul, Matrix.mul_assoc, hV, Matrix.mul_one]

/-- Power sums of the `τᵢ`: `∑ τᵢᵖ = tr((MS)ᵖ)`; `p = 1, 2` give `tr(MS)` and `tr(MSMS)`. -/
theorem sum_pow_eq_trace (S M R : Matrix (Fin n) (Fin n) ℝ) (τ : Fin n → ℝ) (hR : R * Rᵀ = S)
    (hτ : Rᵀ * M * R = diagonal τ) (p : ℕ) :
    ∑ i, τ i ^ p = ((M * S) ^ p).trace := by
  have h1 : ∑ i, τ i ^ p = ((Rᵀ * M * R) ^ p).trace := by
    rw [hτ, diagonal_pow, trace_diagonal]; rfl
  rw [h1]
  cases p with
  | zero => simp
  | succ k =>
    -- `(RᵀMR)^(k+1) = Rᵀ M (S M)^k R`, then cyclicity
    have key : ∀ k : ℕ, (Rᵀ * M * R) ^ (k + 1) = Rᵀ * ((M * S) ^ k * M) * R := by
      intro k
      induction k with
      | zero => simp [Matrix.mul_assoc]
      | succ k ih =>
        rw [pow_succ, ih, pow_succ]
        simp only [← hR, Matrix.mul_assoc]
    rw [key, trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hR, trace_mul_comm,
      ← Matrix.mul_assoc, ← pow_succ']

/-- The standard Gaussian vector as the image of i.i.d. `N(0,1)` coordinates. -/
lemma multivariateGaussian_one :
    multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) 1 =
      (Measure.pi fun _ : Fin n => gaussianReal 0 1).map (WithLp.toLp 2) := by
  have h := GaussianLean.multivariateGaussian_diagonal (ι := Fin n) (fun _ => (1 : ℝ≥0))
  simpa using h

/-- **Representation of `lem:qf`.** The law of `XᵀMX`, `X ~ N(0,S)`, is the law of `∑ τᵢ ζᵢ²`,
`ζ` i.i.d. `N(0,1)`. -/
theorem map_quadForm_eq (S M R : Matrix (Fin n) (Fin n) ℝ) (τ : Fin n → ℝ) (hR : R * Rᵀ = S)
    (hτ : Rᵀ * M * R = diagonal τ) :
    (multivariateGaussian 0 S).map (quadForm M) =
      (Measure.pi fun _ : Fin n => gaussianReal 0 1).map (fun z => ∑ i, τ i * z i ^ 2) := by
  have hS : multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) S =
      (multivariateGaussian 0 1).map (toEuclideanCLM (𝕜 := ℝ) R) := by
    rw [GaussianLean.map_multivariateGaussian 1 R PosSemidef.one, Matrix.mul_one, hR]
  have hmL : Measurable (WithLp.toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)) :=
    (PiLp.continuous_toLp 2 _).measurable
  rw [hS, multivariateGaussian_one, Measure.map_map (toEuclideanCLM (𝕜 := ℝ) R).continuous.measurable hmL,
    Measure.map_map (continuous_quadForm M).measurable
      ((toEuclideanCLM (𝕜 := ℝ) R).continuous.measurable.comp hmL)]
  congr 1
  funext z
  simp only [Function.comp_apply, toEuclideanCLM_toLp, quadForm]
  have key : (R *ᵥ z) ⬝ᵥ (M *ᵥ (R *ᵥ z)) = z ⬝ᵥ ((Rᵀ * M * R) *ᵥ z) := by
    calc (R *ᵥ z) ⬝ᵥ (M *ᵥ (R *ᵥ z)) = ((R *ᵥ z) ᵥ* M) ⬝ᵥ (R *ᵥ z) := dotProduct_mulVec _ _ _
      _ = (((R *ᵥ z) ᵥ* M) ᵥ* R) ⬝ᵥ z := dotProduct_mulVec _ _ _
      _ = ((z ᵥ* Rᵀ ᵥ* M) ᵥ* R) ⬝ᵥ z := by rw [vecMul_transpose]
      _ = (z ᵥ* (Rᵀ * M * R)) ⬝ᵥ z := by rw [vecMul_vecMul, vecMul_vecMul, Matrix.mul_assoc]
      _ = z ⬝ᵥ ((Rᵀ * M * R) *ᵥ z) := (dotProduct_mulVec _ _ _).symm
  rw [key, hτ]
  simp only [dotProduct, mulVec_diagonal]
  exact Finset.sum_congr rfl fun i _ => by ring

/-! ### Moments of `∑ τᵢ ζᵢ²` -/

section PiMoments

lemma memLp_coord_sq (τ : Fin n → ℝ) (i : Fin n) :
    MemLp (fun z : Fin n → ℝ => τ i * z i ^ 2) 2 (Measure.pi fun _ : Fin n => gaussianReal 0 1) := by
  have h := (memLp_sq_gaussianReal 1).comp_measurePreserving
    (measurePreserving_eval (fun _ : Fin n => gaussianReal 0 1) i)
  exact h.const_mul (τ i)

lemma integral_coord_sq (i : Fin n) :
    ∫ z, z i ^ 2 ∂(Measure.pi fun _ : Fin n => gaussianReal 0 1) = 1 := by
  have h := integral_comp_eval (μ := fun _ : Fin n => gaussianReal 0 1) (i := i)
    (f := fun x : ℝ => x ^ 2) (by fun_prop)
  rw [h, integral_sq_gaussianReal]; simp

lemma variance_coord_sq (i : Fin n) :
    Var[fun z : Fin n → ℝ => z i ^ 2; Measure.pi fun _ : Fin n => gaussianReal 0 1] = 2 := by
  have hmp := measurePreserving_eval (fun _ : Fin n => gaussianReal 0 1) i
  have := variance_map (X := fun x : ℝ => x ^ 2) (μ := Measure.pi fun _ : Fin n => gaussianReal 0 1)
    (Y := fun z => z i) (by rw [hmp.map_eq]; fun_prop) hmp.measurable.aemeasurable
  rw [hmp.map_eq, variance_sq_gaussianReal] at this
  rw [show (fun z : Fin n → ℝ => z i ^ 2) = (fun x : ℝ => x ^ 2) ∘ (fun z : Fin n → ℝ => z i) from rfl,
    ← this]; simp

/-- `E ∑ τᵢ ζᵢ² = ∑ τᵢ`. -/
theorem integral_weighted_chisq (τ : Fin n → ℝ) :
    ∫ z, ∑ i, τ i * z i ^ 2 ∂(Measure.pi fun _ : Fin n => gaussianReal 0 1) = ∑ i, τ i := by
  rw [integral_finsetSum _ fun i _ => (memLp_coord_sq τ i).integrable one_le_two]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_const_mul, integral_coord_sq, mul_one]

/-- `Var ∑ τᵢ ζᵢ² = 2 ∑ τᵢ²` (independent coordinates). -/
theorem variance_weighted_chisq (τ : Fin n → ℝ) :
    Var[fun z => ∑ i, τ i * z i ^ 2; Measure.pi fun _ : Fin n => gaussianReal 0 1] =
      2 * ∑ i, τ i ^ 2 := by
  have hind : iIndepFun (fun i (z : Fin n → ℝ) => τ i * z i ^ 2)
      (Measure.pi fun _ : Fin n => gaussianReal 0 1) :=
    iIndepFun_pi (X := fun i (x : ℝ) => τ i * x ^ 2) fun i => by fun_prop
  have hsum : (fun z : Fin n → ℝ => ∑ i, τ i * z i ^ 2) = ∑ i, fun z : Fin n → ℝ => τ i * z i ^ 2 := by
    funext z; simp [Finset.sum_apply]
  rw [hsum, IndepFun.variance_sum (fun i _ => memLp_coord_sq τ i)
    (fun i _ j _ hij => hind.indepFun hij), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [variance_const_mul, variance_coord_sq]; ring

end PiMoments

/-! ### Main statements -/

/-- **`E[XᵀMX] = tr(MS)`** for `X ~ N(0, S)` (Mathlib's `multivariateGaussian`), `M` symmetric. -/
theorem integral_quadForm (S M : Matrix (Fin n) (Fin n) ℝ) (hS : S.PosSemidef) (hM : Mᵀ = M) :
    ∫ x, quadForm M x ∂multivariateGaussian 0 S = (M * S).trace := by
  obtain ⟨R, hR, τ, hτ⟩ := exists_factor_diag S M hS hM
  have h := integral_map (μ := multivariateGaussian 0 S) (f := fun y : ℝ => y)
    (continuous_quadForm M).measurable.aemeasurable aestronglyMeasurable_id
  have hc : Continuous fun z : Fin n → ℝ => ∑ i, τ i * z i ^ 2 := by fun_prop
  rw [← h, map_quadForm_eq S M R τ hR hτ,
    integral_map (f := fun y : ℝ => y) hc.measurable.aemeasurable aestronglyMeasurable_id,
    integral_weighted_chisq]
  have := sum_pow_eq_trace S M R τ hR hτ 1
  simpa using this

/-- **`Var(XᵀMX) = 2 tr(MSMS)`** for `X ~ N(0, S)`, `M` symmetric (Lemma `lem:qf`: `2∑τᵢ²`). -/
theorem variance_quadForm (S M : Matrix (Fin n) (Fin n) ℝ) (hS : S.PosSemidef) (hM : Mᵀ = M) :
    Var[quadForm M; multivariateGaussian 0 S] = 2 * (M * S * M * S).trace := by
  obtain ⟨R, hR, τ, hτ⟩ := exists_factor_diag S M hS hM
  rw [← variance_id_map (continuous_quadForm M).measurable.aemeasurable, map_quadForm_eq S M R τ hR hτ,
    variance_id_map (show Continuous fun z : Fin n → ℝ => ∑ i, τ i * z i ^ 2 by fun_prop).measurable.aemeasurable,
    variance_weighted_chisq, sum_pow_eq_trace S M R τ hR hτ 2, sq]
  simp only [Matrix.mul_assoc]

/-- The finite-dimensional content of Lemma `lem:qf`: the centred form `XᵀMX - E XᵀMX` has the law of
`∑ τᵢ (ζᵢ² - 1)`, with `∑ τᵢ² = tr(MSMS)`; in particular its variance is `2 ∑ τᵢ²`. -/
theorem lem_qf_representation (S M : Matrix (Fin n) (Fin n) ℝ) (hS : S.PosSemidef) (hM : Mᵀ = M) :
    ∃ τ : Fin n → ℝ,
      (multivariateGaussian 0 S).map (fun x => quadForm M x - (M * S).trace) =
        (Measure.pi fun _ : Fin n => gaussianReal 0 1).map (fun z => ∑ i, τ i * (z i ^ 2 - 1)) ∧
      (∀ p : ℕ, ∑ i, τ i ^ p = ((M * S) ^ p).trace) ∧
      Var[quadForm M; multivariateGaussian 0 S] = 2 * ∑ i, τ i ^ 2 := by
  obtain ⟨R, hR, τ, hτ⟩ := exists_factor_diag S M hS hM
  refine ⟨τ, ?_, sum_pow_eq_trace S M R τ hR hτ, ?_⟩
  · have hc : (fun x => quadForm M x - (M * S).trace) = (fun y => y - (M * S).trace) ∘ quadForm M := rfl
    rw [hc, ← Measure.map_map (by fun_prop) (continuous_quadForm M).measurable,
      map_quadForm_eq S M R τ hR hτ, Measure.map_map (by fun_prop) (by fun_prop)]
    congr 1
    funext z
    have := sum_pow_eq_trace S M R τ hR hτ 1
    simp only [pow_one] at this
    simp only [Function.comp_apply, ← this, mul_sub, mul_one, Finset.sum_sub_distrib]
  · rw [variance_quadForm S M hS hM, sum_pow_eq_trace S M R τ hR hτ 2, sq]
    simp only [Matrix.mul_assoc]

/-! ### Circular complex Gaussian coefficient (`Var|X_k|² = v_k²`, used in Step 2 of `thm:clt`) -/

end GaussianLean

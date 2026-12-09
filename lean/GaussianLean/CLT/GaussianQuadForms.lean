import Mathlib
import GaussianLean.Moments.QuadraticForms
import GaussianLean.CLT.WeightedChiSquare

/-!
# CLT for Gaussian quadratic forms (paper: Lemma `lem:qf`)

Let `ξ_N ~ N(0, S_N)` in `ℝ^{d_N}` (Mathlib's `multivariateGaussian 0 (S N)` on
`EuclideanSpace ℝ (Fin (d N))`), `M_N` symmetric, and `τ_{N,i}` the eigenvalues of `S_N^{1/2} M_N S_N^{1/2}`.
If `max_i |τ_{N,i}| → 0` and `2 ∑ᵢ τ_{N,i}² → σ²`, then `ξ_Nᵀ M_N ξ_N - E ξ_Nᵀ M_N ξ_N ⇒ N(0, σ²)`.

* `tendstoInDistribution_quadForm_of_repr`: the general mechanism (any `τ` representing the law);
* `lem_qf`: the paper's form, `τ_N` = eigenvalues of `R_N M_N R_N` for a symmetric square root
  `R_N = R_Nᵀ`, `R_N R_N = S_N` (i.e. `R_N = S_N^{1/2}` when `R_N` is positive semidefinite);
* `tendstoInDistribution_quadForm_trace`: hypotheses through traces only:
  `2 tr(M S M S) → σ²` and `tr((M S)⁴) → 0` (equivalent to the eigenvalue conditions, since
  `∑ τᵢᵖ = tr((MS)ᵖ)` and `max τᵢ⁴ ≤ ∑ τᵢ⁴ ≤ max τᵢ² ∑ τᵢ²`).

The random vector is an arbitrary `ξ N : Ω N → EuclideanSpace ℝ (Fin (d N))` with
`HasLaw (ξ N) (multivariateGaussian 0 (S N)) (P N)`, and `E` is `(P N)[fun ω => quadForm (M N) (ξ N ω)]`.
-/

open MeasureTheory ProbabilityTheory Filter Matrix
open scoped Real Topology NNReal MatrixOrder Matrix.Norms.L2Operator

namespace GaussianLean

/-- The eigenvalues of `A = Rᵀ M R` (with `R Rᵀ = S`) represent the centred quadratic form:
`law(XᵀMX - tr(MS)) = law(∑ τᵢ (ζᵢ² - 1))` for `X ~ N(0,S)`, and `∑ τᵢᵖ = tr((MS)ᵖ)`. -/
theorem map_quadForm_sub_eq_eigen {n : ℕ} (S M R A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian)
    (hR : R * Rᵀ = S) (hAR : Rᵀ * M * R = A) :
    (multivariateGaussian 0 S).map (fun x => quadForm M x - (M * S).trace) =
      (Measure.pi fun _ : Fin n => gaussianReal 0 1).map
        (fun z => ∑ i, hA.eigenvalues i * (z i ^ 2 - 1)) ∧
    ∀ p : ℕ, ∑ i, hA.eigenvalues i ^ p = ((M * S) ^ p).trace := by
  set τ := hA.eigenvalues
  obtain ⟨hAd, hU⟩ := real_spectral _ hA
  set U : Matrix (Fin n) (Fin n) ℝ := (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  have hU' : U * Uᵀ = 1 := mul_eq_one_comm.mp hU
  have hR' : (R * U) * (R * U)ᵀ = S := by
    rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc U, hU', Matrix.one_mul, hR]
  have hτ : (R * U)ᵀ * M * (R * U) = diagonal τ := by
    have e : (R * U)ᵀ * M * (R * U) = Uᵀ * (Rᵀ * M * R) * U := by
      simp only [transpose_mul, Matrix.mul_assoc]
    rw [e, hAR]
    conv_lhs => rw [hAd]
    simp only [← Matrix.mul_assoc]
    rw [hU, Matrix.one_mul, Matrix.mul_assoc, hU, Matrix.mul_one]
  have hpow := sum_pow_eq_trace S M (R * U) τ hR' hτ
  refine ⟨?_, hpow⟩
  have hc : (fun x => quadForm M x - (M * S).trace) = (fun y => y - (M * S).trace) ∘ quadForm M := rfl
  rw [hc, ← Measure.map_map (by fun_prop) (continuous_quadForm M).measurable,
    map_quadForm_eq S M (R * U) τ hR' hτ, Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  funext z
  have := hpow 1
  simp only [pow_one] at this
  simp only [Function.comp_apply, ← this, mul_sub, mul_one, Finset.sum_sub_distrib]

lemma posSemidef_mul_transpose_self {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ) : (R * Rᵀ).PosSemidef := by
  simpa [conjTranspose_eq_transpose_of_trivial] using posSemidef_self_mul_conjTranspose R

lemma isHermitian_mul_mul_of_symm {n : ℕ} (R M : Matrix (Fin n) (Fin n) ℝ) (hR : Rᵀ = R)
    (hM : Mᵀ = M) : (R * M * R).IsHermitian := by
  unfold IsHermitian
  simp [conjTranspose_eq_transpose_of_trivial, transpose_mul, hM, hR, Matrix.mul_assoc]

variable {Ω : ℕ → Type*} {mΩ : ∀ n, MeasurableSpace (Ω n)} {P : (n : ℕ) → Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (P n)]
  {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']

/-- **General mechanism.** If for each `N` the centred form `XᵀM_NX - tr(M_N S_N)` under
`N(0, S_N)` has the law of `∑ τ_{N,i} (ζᵢ² - 1)`, with `max_i |τ_{N,i}| → 0` and `2 ∑ τ_{N,i}² → σ²`,
then `ξ_Nᵀ M_N ξ_N - E[ξ_Nᵀ M_N ξ_N] ⇒ N(0, σ²)`. -/
theorem tendstoInDistribution_quadForm_of_repr (d : ℕ → ℕ)
    (S M : (N : ℕ) → Matrix (Fin (d N)) (Fin (d N)) ℝ) (hS : ∀ N, (S N).PosSemidef)
    (hM : ∀ N, (M N)ᵀ = M N)
    (ξ : (N : ℕ) → Ω N → EuclideanSpace ℝ (Fin (d N)))
    (hξ : ∀ N, HasLaw (ξ N) (multivariateGaussian 0 (S N)) (P N))
    (τ : (N : ℕ) → Fin (d N) → ℝ)
    (hrepr : ∀ N, (multivariateGaussian 0 (S N)).map (fun x => quadForm (M N) x - (M N * S N).trace) =
      (Measure.pi fun _ : Fin (d N) => gaussianReal 0 1).map (fun z => ∑ i, τ N i * (z i ^ 2 - 1)))
    (hmax : ∀ ε > 0, ∀ᶠ N in atTop, ∀ i, |τ N i| ≤ ε)
    {σ2 : ℝ≥0} (hsum : Tendsto (fun N => 2 * ∑ i, τ N i ^ 2) atTop (𝓝 (σ2 : ℝ)))
    {Z : Ω' → ℝ} (hZ : HasLaw Z (gaussianReal 0 σ2) P') :
    TendstoInDistribution
      (fun N ω => quadForm (M N) (ξ N ω) - (P N)[fun ω => quadForm (M N) (ξ N ω)]) atTop Z P P' := by
  have hE : ∀ N, (P N)[fun ω => quadForm (M N) (ξ N ω)] = (M N * S N).trace := by
    intro N
    rw [show (fun ω => quadForm (M N) (ξ N ω)) = quadForm (M N) ∘ ξ N from rfl,
      (hξ N).integral_comp (continuous_quadForm (M N)).aestronglyMeasurable,
      integral_quadForm _ _ (hS N) (hM N)]
  simp_rw [hE]
  have hlim := tendstoInDistribution_weighted_chisq_pi d τ hmax hsum hZ
  refine TendstoInDistribution.of_tendsto_charFun
    (fun N => ((continuous_quadForm (M N)).measurable.comp_aemeasurable (hξ N).aemeasurable).sub_const _)
    hZ.aemeasurable fun t => ?_
  refine (hlim.tendsto_charFun t).congr fun N => ?_
  rw [← hrepr N, ← (hξ N).map_eq, AEMeasurable.map_map_of_aemeasurable
    (g := fun x => quadForm (M N) x - (M N * S N).trace)
    ((continuous_quadForm (M N)).sub continuous_const).measurable.aemeasurable (hξ N).aemeasurable]
  rfl

/-- **Lemma `lem:qf`** (paper form). `ξ_N ~ N(0, S_N)` in `ℝ^{d_N}`, `M_N` symmetric, `R_N` a symmetric
square root of `S_N` (`R_Nᵀ = R_N`, `R_N R_N = S_N`; e.g. `R_N = S_N^{1/2}`), and `τ_{N,i}` the eigenvalues
of `R_N M_N R_N = S_N^{1/2} M_N S_N^{1/2}`. If `max_i |τ_{N,i}| → 0` and `2 ∑ᵢ τ_{N,i}² → σ²`, then
`ξ_Nᵀ M_N ξ_N - E ξ_Nᵀ M_N ξ_N ⇒ N(0, σ²)`. -/
theorem lem_qf (d : ℕ → ℕ)
    (S M R : (N : ℕ) → Matrix (Fin (d N)) (Fin (d N)) ℝ) (hM : ∀ N, (M N)ᵀ = M N)
    (hRsymm : ∀ N, (R N)ᵀ = R N) (hRsq : ∀ N, R N * R N = S N)
    (ξ : (N : ℕ) → Ω N → EuclideanSpace ℝ (Fin (d N)))
    (hξ : ∀ N, HasLaw (ξ N) (multivariateGaussian 0 (S N)) (P N))
    (hmax : ∀ ε > 0, ∀ᶠ N in atTop, ∀ i,
      |(isHermitian_mul_mul_of_symm (R N) (M N) (hRsymm N) (hM N)).eigenvalues i| ≤ ε)
    {σ2 : ℝ≥0} (hsum : Tendsto (fun N =>
      2 * ∑ i, (isHermitian_mul_mul_of_symm (R N) (M N) (hRsymm N) (hM N)).eigenvalues i ^ 2)
      atTop (𝓝 (σ2 : ℝ)))
    {Z : Ω' → ℝ} (hZ : HasLaw Z (gaussianReal 0 σ2) P') :
    TendstoInDistribution
      (fun N ω => quadForm (M N) (ξ N ω) - (P N)[fun ω => quadForm (M N) (ξ N ω)]) atTop Z P P' := by
  have hR : ∀ N, R N * (R N)ᵀ = S N := fun N => by rw [hRsymm N, hRsq N]
  exact tendstoInDistribution_quadForm_of_repr d S M
    (fun N => hR N ▸ posSemidef_mul_transpose_self (R N)) hM ξ hξ _
    (fun N => (map_quadForm_sub_eq_eigen (S N) (M N) (R N) _ _ (hR N) (by rw [hRsymm N])).1)
    hmax hsum hZ

/-- **CLT for Gaussian quadratic forms, trace form.** `ξ_N ~ N(0, S_N)`, `S_N` positive semidefinite,
`M_N` symmetric. If `2 tr(M_N S_N M_N S_N) → σ²` and `tr((M_N S_N)⁴) → 0`, then
`ξ_Nᵀ M_N ξ_N - E ξ_Nᵀ M_N ξ_N ⇒ N(0, σ²)`. (With `τ` the eigenvalues of `S^{1/2} M S^{1/2}`,
`tr(MSMS) = ∑ τᵢ²` and `tr((MS)⁴) = ∑ τᵢ⁴`, which tends to `0` iff `max |τᵢ| → 0` when `∑ τᵢ²` is
bounded.) -/
theorem tendstoInDistribution_quadForm_trace (d : ℕ → ℕ)
    (S M : (N : ℕ) → Matrix (Fin (d N)) (Fin (d N)) ℝ) (hS : ∀ N, (S N).PosSemidef)
    (hM : ∀ N, (M N)ᵀ = M N)
    (ξ : (N : ℕ) → Ω N → EuclideanSpace ℝ (Fin (d N)))
    (hξ : ∀ N, HasLaw (ξ N) (multivariateGaussian 0 (S N)) (P N))
    {σ2 : ℝ≥0} (hvar : Tendsto (fun N => 2 * (M N * S N * M N * S N).trace) atTop (𝓝 (σ2 : ℝ)))
    (h4 : Tendsto (fun N => ((M N * S N) ^ 4).trace) atTop (𝓝 0))
    {Z : Ω' → ℝ} (hZ : HasLaw Z (gaussianReal 0 σ2) P') :
    TendstoInDistribution
      (fun N ω => quadForm (M N) (ξ N ω) - (P N)[fun ω => quadForm (M N) (ξ N ω)]) atTop Z P P' := by
  choose τ hrepr hpow _ using fun N => lem_qf_representation (S N) (M N) (hS N) (hM N)
  refine tendstoInDistribution_quadForm_of_repr d S M hS hM ξ hξ τ hrepr (fun ε hε => ?_) ?_ hZ
  · filter_upwards [h4.eventually (gt_mem_nhds (show (0 : ℝ) < ε ^ 4 by positivity))] with N hN i
    rw [← hpow N 4] at hN
    have hi : τ N i ^ 4 ≤ ∑ j, τ N j ^ 4 :=
      Finset.single_le_sum (f := fun j => τ N j ^ 4) (fun j _ => by positivity) (Finset.mem_univ i)
    have h' : |τ N i| ^ 4 ≤ ε ^ 4 := by
      rw [show |τ N i| ^ 4 = τ N i ^ 4 by rw [← abs_pow, abs_of_nonneg (by positivity)]]
      linarith
    exact (pow_le_pow_iff_left₀ (abs_nonneg _) hε.le (by norm_num)).mp h'
  · refine hvar.congr fun N => ?_
    rw [hpow N 2, sq]
    simp only [Matrix.mul_assoc]

/-- Mathlib's matrix square root `CFC.sqrt S` (the one used to define `multivariateGaussian`) is
symmetric. -/
lemma transpose_cfcSqrt {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) : (CFC.sqrt S)ᵀ = CFC.sqrt S := by
  have := (CFC.sqrt_nonneg S).isSelfAdjoint
  simpa [IsSelfAdjoint, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using this

/-- **Lemma `lem:qf`, literal form.** `ξ_N ~ N(0, S_N)` (`S_N` positive semidefinite), `M_N` symmetric,
`τ_{N,i}` the eigenvalues of `S_N^{1/2} M_N S_N^{1/2}` with `S_N^{1/2} = CFC.sqrt (S N)` (Mathlib's
square root, as in the definition of `multivariateGaussian`). If `max_i |τ_{N,i}| → 0` and
`2 ∑ᵢ τ_{N,i}² → σ²`, then `ξ_Nᵀ M_N ξ_N - E ξ_Nᵀ M_N ξ_N ⇒ N(0, σ²)`. -/
theorem lem_qf_sqrt (d : ℕ → ℕ)
    (S M : (N : ℕ) → Matrix (Fin (d N)) (Fin (d N)) ℝ) (hS : ∀ N, (S N).PosSemidef)
    (hM : ∀ N, (M N)ᵀ = M N)
    (ξ : (N : ℕ) → Ω N → EuclideanSpace ℝ (Fin (d N)))
    (hξ : ∀ N, HasLaw (ξ N) (multivariateGaussian 0 (S N)) (P N))
    (hmax : ∀ ε > 0, ∀ᶠ N in atTop, ∀ i, |(isHermitian_mul_mul_of_symm (CFC.sqrt (S N)) (M N)
      (transpose_cfcSqrt (S N)) (hM N)).eigenvalues i| ≤ ε)
    {σ2 : ℝ≥0} (hsum : Tendsto (fun N => 2 * ∑ i, (isHermitian_mul_mul_of_symm (CFC.sqrt (S N)) (M N)
      (transpose_cfcSqrt (S N)) (hM N)).eigenvalues i ^ 2) atTop (𝓝 (σ2 : ℝ)))
    {Z : Ω' → ℝ} (hZ : HasLaw Z (gaussianReal 0 σ2) P') :
    TendstoInDistribution
      (fun N ω => quadForm (M N) (ξ N ω) - (P N)[fun ω => quadForm (M N) (ξ N ω)]) atTop Z P P' :=
  lem_qf d S M (fun N => CFC.sqrt (S N)) hM (fun N => transpose_cfcSqrt (S N))
    (fun N => CFC.sqrt_mul_sqrt_self _ (hS N).nonneg) ξ hξ hmax hsum hZ

end GaussianLean

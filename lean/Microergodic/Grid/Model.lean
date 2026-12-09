import Mathlib
import GaussianLean.PeriodogramRegression.Normality
import GaussianLean.Lattice.PSeries
import GaussianLean.Lattice.HalfLattice

/-!
# Gridded observations: the model and the estimator of Theorem `thm:grid` (paper: Section `sec:grid`)

The field `Y` has covariance `K(x) = ∫ e^{iω·x} f(ω) dω = ∫ f(ω) cos(ω·x) dω` (`f` even; `specCov`). It is observed at
the grid points `t_i = h m_i`, `m_i ∈ ℤ^d`, `i < n`, so the data form a finite centered Gaussian vector with covariance
`[K(t_i - t_j)]` (`gridCov`), which is positive semidefinite for `f ≥ 0` integrable (`gridCov_posSemidef`).

* tapered discrete Fourier coefficients `X^h_k = h^d ∑_t χ(t) e^{-ik·t} Y(t)`: weights `gridWeights`, so
  `X^h_k = coefVal (gridWeights …) Y`;
* regressors `B^h_j(k)`: the quadratic form of `X^h_k` under the (possibly signed) spectral density `b_j`, i.e. its
  variance when `b_j ≥ 0` (`gridB`), `a^h_j = B^h_j/B^h_0`;
* frequencies `𝒦_N = {k ∈ Λ⁺ : K₀ ≤ |k| ≤ N}`, `Λ = (2π/L)ℤ^d`, `Λ⁺` the lexicographically positive half
  (`freqSet`, characterized by `mem_freqSet`);
* the estimator `μ̂^h_N = H⁻¹ ∑_{k ∈ 𝒦_N} a^h(k) |X^h_k|²/B^h_0(k)` (`gridEstimator`);
* the exact linear model on the grid: if `f = ∑_j μ_j b_j + R̃`, then `v^h_k = ∑_j μ_j B^h_j(k) + v^h_{R̃}(k)`
  (`gridVar_eq`), so the remainder of (C3) is exactly `ϱ^h_k = v^h_{R̃}(k)/B^h_0(k)` (`gridRemainder_eq`).

`lexPos`, `freqPt`, `freqSet` are general and live in `GaussianLean/Lattice/HalfLattice.lean`.
-/

open MeasureTheory Matrix Finset GaussianLean
open scoped Real RealInnerProductSpace

namespace Microergodic

variable {d n : ℕ}

/-- The covariance function `K(x) = ∫ f(ω) cos(ω·x) dω` of a (possibly signed) even spectral density `f`
(`= ∫ e^{iω·x} f(ω) dω`). -/
noncomputable def specCov (f : Freq d → ℝ) (x : Freq d) : ℝ := ∫ ω, f ω * Real.cos ⟪ω, x⟫

/-- The covariance matrix `[K(t_i - t_j)]` of the field at the points `t_i`. -/
noncomputable def gridCov (f : Freq d → ℝ) (t : Fin n → Freq d) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => specCov f (t i - t j)

/-- The grid point `t = h m`. -/
noncomputable abbrev gridPt (h : ℝ) (m : Fin d → ℤ) : Freq d := latticePt d h m

/-- Weights of the tapered discrete Fourier coefficient `X^h_k = h^d ∑_i χ(t_i) e^{-ik·t_i} Y(t_i)`. -/
noncomputable def gridWeights (χ : Freq d → ℝ) (h : ℝ) (t : Fin n → Freq d) (k : Freq d) : Fin n → ℂ :=
  fun i => ((h ^ d * χ (t i) : ℝ) : ℂ) * Complex.exp (-(Complex.I * (⟪k, t i⟫ : ℂ)))

/-- `B^h_j(k)`: the quadratic form of `X^h_k` under the spectral density `b` (its variance if `b ≥ 0`). -/
noncomputable def gridB (b : Freq d → ℝ) (χ : Freq d → ℝ) (h : ℝ) (t : Fin n → Freq d) (k : Freq d) : ℝ :=
  (coefCov (gridCov b t) (gridWeights χ h t k) (gridWeights χ h t k)).re

/-- The gridded estimator `μ̂^h_N = H⁻¹ ∑_{k ∈ 𝒦_N} a^h(k) |X^h_k|²/B^h_0(k)`, `a^h_j = B^h_j/B^h_0`. -/
noncomputable def gridEstimator {J : ℕ} (b : Fin (J + 1) → Freq d → ℝ) (χ : Freq d → ℝ) (h L : ℝ)
    (t : Fin n → Freq d) (K : Finset (Fin d → ℤ)) (y : Fin n → ℝ) : Fin (J + 1) → ℝ :=
  lsPgram K (fun m => gridWeights χ h t (freqPt L m))
    (fun m j => gridB (b j) χ h t (freqPt L m) / gridB (b 0) χ h t (freqPt L m))
    (fun m => gridB (b 0) χ h t (freqPt L m)) y

/-! ### Positive semidefiniteness of the grid covariance -/

lemma sum_mul_cos_sub (x : Fin n → ℝ) (θ : Fin n → ℝ) :
    ∑ i, ∑ j, x i * x j * Real.cos (θ i - θ j) =
      (∑ i, x i * Real.cos (θ i)) ^ 2 + (∑ i, x i * Real.sin (θ i)) ^ 2 := by
  simp only [Real.cos_sub, sq, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

lemma integrable_mul_cos {f : Freq d → ℝ} (hfi : Integrable f) (x : Freq d) :
    Integrable fun ω => f ω * Real.cos ⟪ω, x⟫ :=
  hfi.mul_bdd (c := 1)
    ((Real.continuous_cos.comp (continuous_id.inner continuous_const)).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)

/-- **The grid covariance is a covariance matrix** (for `f ≥ 0` integrable). -/
theorem gridCov_posSemidef {f : Freq d → ℝ} (hf0 : ∀ ω, 0 ≤ f ω) (hfi : Integrable f)
    (t : Fin n → Freq d) : (gridCov f t).PosSemidef := by
  have hint : ∀ x : Freq d, Integrable fun ω => f ω * Real.cos ⟪ω, x⟫ := integrable_mul_cos hfi
  rw [posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x => ?_⟩
  · refine Matrix.IsHermitian.ext fun i j => ?_
    rw [star_trivial]
    unfold gridCov specCov
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
    have : ⟪ω, t j - t i⟫ = -⟪ω, t i - t j⟫ := by
      rw [← inner_neg_right, neg_sub]
    simp only [this, Real.cos_neg]
  · simp only [star_trivial, dotProduct, mulVec, gridCov, specCov, Finset.mul_sum]
    have e : ∀ i j, x i * ((∫ ω, f ω * Real.cos ⟪ω, t i - t j⟫) * x j) =
        ∫ ω, x i * x j * f ω * Real.cos ⟪ω, t i - t j⟫ := by
      intro i j
      rw [← integral_mul_const, ← integral_const_mul]
      congr 1; funext ω; ring
    simp_rw [e]
    have hij : ∀ i j, Integrable fun ω => x i * x j * f ω * Real.cos ⟪ω, t i - t j⟫ := fun i j => by
      simpa [mul_assoc] using (hint (t i - t j)).const_mul (x i * x j)
    have hin : ∀ i, ∑ j, ∫ ω, x i * x j * f ω * Real.cos ⟪ω, t i - t j⟫ =
        ∫ ω, ∑ j, x i * x j * f ω * Real.cos ⟪ω, t i - t j⟫ := fun i =>
      (integral_finsetSum _ fun j _ => hij i j).symm
    simp_rw [hin]
    rw [← integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hij i j]
    refine integral_nonneg fun ω => ?_
    have : ∑ i, ∑ j, x i * x j * f ω * Real.cos ⟪ω, t i - t j⟫ =
        f ω * ∑ i, ∑ j, x i * x j * Real.cos (⟪ω, t i⟫ - ⟪ω, t j⟫) := by
      simp only [Finset.mul_sum, inner_sub_right]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    simp only
    rw [this, sum_mul_cos_sub x fun i => ⟪ω, t i⟫]
    exact mul_nonneg (hf0 ω) (by positivity)

/-! ### The exact linear model on the grid -/

lemma specCov_add {f g : Freq d → ℝ} (hf : Integrable f) (hg : Integrable g) (x : Freq d) :
    specCov (f + g) x = specCov f x + specCov g x := by
  simp only [specCov, Pi.add_apply, add_mul]
  exact integral_add (integrable_mul_cos hf x) (integrable_mul_cos hg x)

lemma specCov_smul (c : ℝ) (f : Freq d → ℝ) (x : Freq d) : specCov (c • f) x = c * specCov f x := by
  simp only [specCov, Pi.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul]

lemma coefCov_add (S T : Matrix (Fin n) (Fin n) ℝ) (w w' : Fin n → ℂ) :
    coefCov (S + T) w w' = coefCov S w w' + coefCov T w w' := by
  simp only [coefCov, Matrix.add_apply, Complex.ofReal_add, mul_add, Finset.sum_add_distrib]

lemma coefCov_smul (c : ℝ) (S : Matrix (Fin n) (Fin n) ℝ) (w w' : Fin n → ℂ) :
    coefCov (c • S) w w' = c * coefCov S w w' := by
  simp only [coefCov, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- **Exact linear model**: `f = ∑_j μ_j b_j + R̃` gives `v^h_k = ∑_j μ_j B^h_j(k) + v^h_{R̃}(k)`. -/
theorem gridVar_eq {J : ℕ} (b : Fin (J + 1) → Freq d → ℝ) (hb : ∀ j, Integrable (b j))
    (μ : Fin (J + 1) → ℝ) (R : Freq d → ℝ) (hR : Integrable R)
    (χ : Freq d → ℝ) (h : ℝ) (t : Fin n → Freq d) (k : Freq d) :
    gridB ((∑ j, μ j • b j) + R) χ h t k = ∑ j, μ j * gridB (b j) χ h t k + gridB R χ h t k := by
  have hcov : gridCov ((∑ j, μ j • b j) + R) t = ∑ j, μ j • gridCov (b j) t + gridCov R t := by
    ext i l
    simp only [gridCov, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    rw [specCov_add (integrable_finsetSum' _ fun j _ => (hb j).smul (μ j)) hR]
    congr 1
    have : ∀ s : Finset (Fin (J + 1)), specCov (∑ j ∈ s, μ j • b j) (t i - t l) =
        ∑ j ∈ s, μ j * specCov (b j) (t i - t l) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp [specCov]
      | insert j s hj ih =>
        rw [Finset.sum_insert hj, Finset.sum_insert hj,
          specCov_add ((hb j).smul (μ j)) (integrable_finsetSum' _ fun j _ => (hb j).smul (μ j)),
          specCov_smul, ih]
    exact this _
  have hsum : ∀ s : Finset (Fin (J + 1)), coefCov (∑ j ∈ s, μ j • gridCov (b j) t)
      (gridWeights χ h t k) (gridWeights χ h t k) =
        ∑ j ∈ s, (μ j : ℂ) * coefCov (gridCov (b j) t) (gridWeights χ h t k) (gridWeights χ h t k) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [coefCov]
    | insert j s hj ih => rw [Finset.sum_insert hj, Finset.sum_insert hj, coefCov_add, coefCov_smul, ih]
  simp only [gridB, hcov, coefCov_add, hsum, Complex.add_re, Complex.re_sum, Complex.re_ofReal_mul]

/-- **The remainder of (C3) on the grid**: `ϱ^h_k = v^h_k/B^h_0(k) - a^h(k)ᵀμ = v^h_{R̃}(k)/B^h_0(k)`. -/
theorem gridRemainder_eq {J : ℕ} (b : Fin (J + 1) → Freq d → ℝ) (hb : ∀ j, Integrable (b j))
    (μ : Fin (J + 1) → ℝ) (R : Freq d → ℝ) (hR : Integrable R)
    (χ : Freq d → ℝ) (h : ℝ) (t : Fin n → Freq d) (k : Freq d) :
    gridB ((∑ j, μ j • b j) + R) χ h t k / gridB (b 0) χ h t k -
      (fun j => gridB (b j) χ h t k / gridB (b 0) χ h t k) ⬝ᵥ μ =
        gridB R χ h t k / gridB (b 0) χ h t k := by
  rw [gridVar_eq b hb μ R hR, dotProduct, add_div, Finset.sum_div]
  have : ∑ j, μ j * gridB (b j) χ h t k / gridB (b 0) χ h t k =
      ∑ j, gridB (b j) χ h t k / gridB (b 0) χ h t k * μ j :=
    Finset.sum_congr rfl fun j _ => by ring
  rw [this]; ring

end Microergodic

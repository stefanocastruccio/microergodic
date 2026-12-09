import Mathlib
import GaussianLean.Asymptotics.DeltaMethod
import GaussianLean.GaussianMeasures.RectangularImages

/-!
# Sub-vectors of a diagonally normalised Gaussian CLT

* `coordMat σ`: the coordinate-selection matrix `x ↦ (x_{σ 0}, …, x_{σ (k-1)})`;
* `tendstoInDistribution_diag_coord`: if `D_N^{1/2}(θ̂_N - θ) ⇒ Z ~ N(0, S)` with `D_N = diag(d_{N,j})`, then the selected
  coordinates satisfy `D_{N,σ}^{1/2}(θ̂_{N,σ} - θ_σ) ⇒ Z_σ ~ N(0, S_{σσ})`. (Used to apply the delta method to a function
  of the first two amplitudes only, when the remaining coordinates converge at slower rates.)
-/

open MeasureTheory Filter Topology ProbabilityTheory Matrix

namespace GaussianLean

variable {ι : Type*} {Ω : ι → Type*} {m : ∀ i, MeasurableSpace (Ω i)}
  {P : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)] {l : Filter ι}
  {Ω' : Type*} {m' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P'] {k n : ℕ}

/-- The coordinate-selection matrix. -/
def coordMat (σ : Fin k → Fin n) : Matrix (Fin k) (Fin n) ℝ := Matrix.of fun i j => if σ i = j then 1 else 0

lemma rectCLM_coordMat_apply (σ : Fin k → Fin n) (x : EuclideanSpace ℝ (Fin n)) (i : Fin k) :
    rectCLM (coordMat σ) x i = x (σ i) := by
  rw [rectCLM_apply]
  simp [coordMat, Matrix.mulVec, dotProduct]

lemma coordMat_mul_apply (σ : Fin k → Fin n) (S : Matrix (Fin n) (Fin n) ℝ) (a b : Fin k) :
    (coordMat σ * S * (coordMat σ)ᵀ) a b = S (σ a) (σ b) := by
  simp [coordMat, Matrix.mul_apply]

lemma diag_coord_comm (σ : Fin k → Fin n) (dd : Fin n → ℝ) (x y : EuclideanSpace ℝ (Fin n)) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal fun j => Real.sqrt (dd (σ j)))
      (rectCLM (coordMat σ) x - rectCLM (coordMat σ) y) =
    rectCLM (coordMat σ) (Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal fun j => Real.sqrt (dd j)) (x - y)) := by
  ext t
  rw [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec_diagonal, rectCLM_coordMat_apply, Matrix.ofLp_toEuclideanCLM,
    Matrix.mulVec_diagonal]
  simp only [WithLp.ofLp_sub, Pi.sub_apply]
  rw [rectCLM_coordMat_apply, rectCLM_coordMat_apply]

/-- **Sub-vector CLT** for a diagonally normalised Gaussian limit. -/
theorem tendstoInDistribution_diag_coord
    {θhat : ∀ i, Ω i → EuclideanSpace ℝ (Fin n)} {θ : EuclideanSpace ℝ (Fin n)}
    {d : ι → Fin n → ℝ} {Z : Ω' → EuclideanSpace ℝ (Fin n)} {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosSemidef) (hZ : HasLaw Z (multivariateGaussian 0 S) P')
    (hY : TendstoInDistribution (fun i ω => Matrix.toEuclideanCLM (𝕜 := ℝ)
      (Matrix.diagonal fun j => Real.sqrt (d i j)) (θhat i ω - θ)) l Z P P') (σ : Fin k → Fin n) :
    TendstoInDistribution (fun i ω => Matrix.toEuclideanCLM (𝕜 := ℝ)
      (Matrix.diagonal fun j => Real.sqrt (d i (σ j)))
        (rectCLM (coordMat σ) (θhat i ω) - rectCLM (coordMat σ) θ))
      l (fun ω => rectCLM (coordMat σ) (Z ω)) P P' ∧
    HasLaw (fun ω => rectCLM (coordMat σ) (Z ω))
      (multivariateGaussian 0 (coordMat σ * S * (coordMat σ)ᵀ)) P' := by
  refine ⟨?_, ?_⟩
  · have h := hY.continuous_comp (rectCLM (coordMat σ)).continuous
    convert h using 2 with i ω
    all_goals first | rfl | (funext ω; exact diag_coord_comm σ _ _ _)
  · have hM : HasLaw (rectCLM (coordMat σ)) (multivariateGaussian 0 (coordMat σ * S * (coordMat σ)ᵀ))
        (multivariateGaussian 0 S) :=
      ⟨(rectCLM _).continuous.measurable.aemeasurable, map_multivariateGaussian_rect S _ hS⟩
    exact hM.fun_comp hZ

end GaussianLean

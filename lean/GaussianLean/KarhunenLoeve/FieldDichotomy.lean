import GaussianLean.KarhunenLoeve.Coordinates

/-!
# Feldman–Hájek for stationary Gaussian fields with comparable spectral measures

For finite spectral measures `μ, μ'` on a separable `E` with `μ' ≤ C μ`, `μ ≤ C' μ'`, a set `U ⊆ E`, and the
relative covariance operator `𝒯 = covOp h₁ h₂ U` on `H_μ(U)` (`⟪𝒯 Z, W⟫ = cov_{P_{μ'}}(Z, W)`): **if `𝒯 - I` is
compact**, the laws of the two fields restricted to `σ_U = σ{Y(t) : t ∈ U}` are

* equivalent or mutually singular;
* equivalent iff `𝒯 - I` is Hilbert–Schmidt (`covHS < ∞`);
* mutually singular iff it is not.

(`fieldLaw_trim_dichotomy`). Proof: spectral theorem for the compact symmetric `𝒯 - I` (`HilbertSchmidt.Diagonal`), countable
eigenbasis (separability of `H_μ(U)`), Karhunen–Loève coordinates (`KarhunenLoeve.Coordinates`), the transfer of equivalence /
singularity through coordinates generating `σ_U` mod null sets (`KarhunenLoeve.Transfer`), and the product dichotomy over a
countable index type (`KarhunenLoeve.InfinitePi`).
-/

open MeasureTheory ProbabilityTheory Measure
open scoped InnerProductSpace NNReal ENNReal

set_option linter.unusedSectionVars false

namespace GaussianLean

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [DecidableEq E] [TopologicalSpace.SeparableSpace E]
  {μ μ' : Measure E} [IsFiniteMeasure μ] [IsFiniteMeasure μ'] {C C' : ℝ≥0}
  (h₁ : μ' ≤ C • μ) (h₂ : μ ≤ C' • μ') (U : Set E)

/-- **Feldman–Hájek dichotomy for two stationary Gaussian fields on `U`** (compact `𝒯 - I`). -/
theorem fieldLaw_trim_dichotomy (hK : IsCompactOperator ((covOp h₁ h₂ U - 1 : gaussianSpace μ U →L[ℝ]
      gaussianSpace μ U) : gaussianSpace μ U → gaussianSpace μ U)) :
    (((gaussianField μ').trim (sigmaU_le U) ≪ (gaussianField μ).trim (sigmaU_le U) ∧
        (gaussianField μ).trim (sigmaU_le U) ≪ (gaussianField μ').trim (sigmaU_le U)) ∨
      (gaussianField μ').trim (sigmaU_le U) ⟂ₘ (gaussianField μ).trim (sigmaU_le U)) ∧
    (((gaussianField μ').trim (sigmaU_le U) ≪ (gaussianField μ).trim (sigmaU_le U) ∧
        (gaussianField μ).trim (sigmaU_le U) ≪ (gaussianField μ').trim (sigmaU_le U)) ↔
      IsHilbertSchmidt (covOp h₁ h₂ U - 1)) ∧
    ((gaussianField μ').trim (sigmaU_le U) ⟂ₘ (gaussianField μ).trim (sigmaU_le U) ↔
      ¬ IsHilbertSchmidt (covOp h₁ h₂ U - 1)) := by
  obtain ⟨ι, b, lam, hb, -, -⟩ :=
    exists_eigenbasis_of_compact_sub_one (covOp h₁ h₂ U) (isSymmetric_covOp h₁ h₂ U) hK
  have := countable_of_hilbertBasis b
  have hbd := eigen_bounds (covOp h₁ h₂ U) (covOp_coercive h₁ h₂ U) b lam hb
  have hc := covOp_coercive_pos (C' := C')
  have hcoe : ∀ i, ((lam i).toNNReal : ℝ) = lam i := fun i => Real.coe_toNNReal _ (hc.le.trans (hbd i).1)
  have hsum : Summable (fun i => (((lam i).toNNReal : ℝ) - 1) ^ 2) ↔ IsHilbertSchmidt (covOp h₁ h₂ U - 1) := by
    simp only [hcoe]
    exact summable_iff_isHilbertSchmidt_of_eigen _ b lam hb
  obtain ⟨h1, h2, h3⟩ := trim_dichotomy_of_map_gaussPiOn (sigmaU_le U) (measurable_klCoord h₁ h₂ U b)
    (generatedModNull_klCoord h₁ h₂ U b) (fun i => (lam i).toNNReal) hc
    (fun i => by rw [hcoe]; exact hbd i) (map_klCoord_ref h₁ h₂ U b) (map_klCoord_alt h₁ h₂ U b lam hb)
  exact ⟨h1, h2.trans hsum, h3.trans (not_congr hsum)⟩

end GaussianLean

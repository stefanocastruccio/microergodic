import Mathlib
import GaussianLean.GaussianFields.Comparable
import GaussianLean.GaussianFields.SpectralIsometry

/-!
# Norm equivalence of the Gaussian Hilbert spaces of two fields

Transporting the comparison of spectral spaces (`GaussianLean/GaussianFields/Comparable.lean`) through the spectral isometry identity
`‖∑ c_t Y(t)‖_{L²(P)} = ‖∑ c_t e_t‖_{L²(μ)}` (`GaussianLean/GaussianFields/SpectralIsometry.lean`): if `μ' ≤ C • μ` and `μ ≤ C' • μ'`,
the map `Y_μ(t) ↦ Y_{μ'}(t)` (`t ∈ U`) extends to a continuous linear equivalence `H_μ(U) ≃L[ℝ] H_{μ'}(U)`
between the Gaussian Hilbert spaces of the two fields, with `‖T Z‖ ≤ √C ‖Z‖` and `‖T⁻¹ Z'‖ ≤ √C' ‖Z'‖`:
this is condition (i) of the Feldman–Hájek theorem (equivalence of the `L²`-norms of the two laws on `H(U)`).
-/

open MeasureTheory
open scoped NNReal

set_option linter.unusedSectionVars false

namespace GaussianLean

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [DecidableEq E] (μ μ' : Measure E) [IsFiniteMeasure μ] [IsFiniteMeasure μ']

lemma norm_linearCombination_fieldL2_le {C : ℝ≥0} (h₁ : μ' ≤ C • μ) (U : Set E) (c : U →₀ ℝ) :
    ‖Finsupp.linearCombination ℝ (fun t : U => fieldL2 μ' t) c‖ ≤
      Real.sqrt C * ‖Finsupp.linearCombination ℝ (fun t : U => fieldL2 μ t) c‖ := by
  rw [← norm_linearCombination_spectralVec μ' U c, ← norm_linearCombination_spectralVec μ U c]
  exact norm_linearCombination_spectralVec_le μ μ' h₁ c

/-- `Y_μ(t) ↦ Y_{μ'}(t)` extends to a continuous linear equivalence of the Gaussian Hilbert spaces. -/
noncomputable def gaussianSpaceEquiv {C C' : ℝ≥0} (h₁ : μ' ≤ C • μ) (h₂ : μ ≤ C' • μ') (U : Set E) :
    gaussianSpace μ U ≃L[ℝ] gaussianSpace μ' U :=
  closedSpanEquiv _ _ (Real.sqrt C) (Real.sqrt C')
    (norm_linearCombination_fieldL2_le μ μ' h₁ U) (norm_linearCombination_fieldL2_le μ' μ h₂ U)

theorem gaussianSpaceEquiv_apply {C C' : ℝ≥0} (h₁ : μ' ≤ C • μ) (h₂ : μ ≤ C' • μ') {U : Set E} {t : E}
    (ht : t ∈ U) :
    gaussianSpaceEquiv μ μ' h₁ h₂ U ⟨fieldL2 μ t, fieldL2_mem_gaussianSpace μ ht⟩ =
      ⟨fieldL2 μ' t, fieldL2_mem_gaussianSpace μ' ht⟩ :=
  closedSpanEquiv_apply (fun t : U => fieldL2 μ t) (fun t : U => fieldL2 μ' t) _ _
    (norm_linearCombination_fieldL2_le μ μ' h₁ U) (norm_linearCombination_fieldL2_le μ' μ h₂ U) ⟨t, ht⟩

/-- The norm bounds: `‖T Z‖ ≤ √C ‖Z‖` and `‖T⁻¹ Z'‖ ≤ √C' ‖Z'‖` (norms of `L²` of the two laws). -/
theorem norm_gaussianSpaceEquiv_le {C C' : ℝ≥0} (h₁ : μ' ≤ C • μ) (h₂ : μ ≤ C' • μ') (U : Set E)
    (Z : gaussianSpace μ U) (Z' : gaussianSpace μ' U) :
    ‖gaussianSpaceEquiv μ μ' h₁ h₂ U Z‖ ≤ Real.sqrt C * ‖Z‖ ∧
      ‖(gaussianSpaceEquiv μ μ' h₁ h₂ U).symm Z'‖ ≤ Real.sqrt C' * ‖Z'‖ :=
  norm_closedSpanEquiv_le _ _ _ _ _ _ Z Z'

end GaussianLean

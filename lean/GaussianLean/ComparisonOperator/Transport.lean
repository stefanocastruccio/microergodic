import Mathlib
import GaussianLean.ComparisonOperator.Compression

/-!
# Transport of `𝒯` to the Gaussian Hilbert space

* `hsNormSq_conj_linearIsometryEquiv`: the Hilbert–Schmidt norm is invariant under unitary conjugation,
  `‖L⁻¹ A L‖_HS = ‖A‖_HS` for a linear isometric equivalence `L`.
* `gaussOp`: the comparison operator `𝒯_H = L⁻¹ 𝒯 L` on the Gaussian Hilbert space `H(U) = closure span{Y(t)}`
  of the first field, `L = spectralIsometry μ U : H(U) ≃ₗᵢ spectralSpace μ U` (`Y(t) ↦ e_t`), with
  - `inner_gaussOp_fieldL2_density`: `⟪𝒯_H Y(s), Y(t)⟫_{L²(P_μ)} = K'(s - t) = E_{μ'}[Y(s) Y(t)]`
    (`real_inner_fieldL2` for the second field), i.e. `𝒯_H` represents the covariance of the second law on
    `H(U)` relative to the first: this is the Feldman–Hájek operator of the pair of fields on `U`;
  - `hsNormSq_gaussOp_sub_one`: `‖𝒯_H - I‖²_HS = ‖𝒯 - I‖²_HS`; `gaussOp_sub_one`: `𝒯_H - I = L⁻¹ (𝒯 - I) L`.
-/

namespace GaussianLean

open MeasureTheory
open scoped InnerProductSpace ENNReal

set_option linter.unusedSectionVars false

section Unitary

variable {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]

/-- The image of a Hilbert basis of `F` under `L⁻¹`, for `L : E ≃ₗᵢ F`. -/
noncomputable def hilbertBasisPullback {ι : Type*} (L : E ≃ₗᵢ[𝕜] F) (b : HilbertBasis ι 𝕜 F) :
    HilbertBasis ι 𝕜 E :=
  HilbertBasis.ofRepr (L.trans b.repr)

lemma hilbertBasisPullback_apply {ι : Type*} (L : E ≃ₗᵢ[𝕜] F) (b : HilbertBasis ι 𝕜 F) (i : ι) :
    hilbertBasisPullback L b i = L.symm (b i) := by
  classical
  rw [← HilbertBasis.repr_symm_single, ← HilbertBasis.repr_symm_single]
  rfl

/-- **Unitary invariance of the Hilbert–Schmidt norm**: `‖L⁻¹ A L‖²_HS = ‖A‖²_HS`. -/
theorem hsNormSq_conj_linearIsometryEquiv (L : E ≃ₗᵢ[𝕜] F) (A : F →L[𝕜] F) :
    hsNormSq ((L.symm.toContinuousLinearEquiv : F →L[𝕜] E) ∘L A ∘L (L.toContinuousLinearEquiv : E →L[𝕜] F)) =
      hsNormSq A := by
  set b := stdHilbertBasis 𝕜 F
  rw [hsNormSq_eq (hilbertBasisPullback L b), hsNormSq_eq b]
  refine tsum_congr fun i => ?_
  simp [hilbertBasisPullback_apply]

end Unitary

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [DecidableEq E]

instance completeSpace_gaussianSpace (μ : Measure E) [IsFiniteMeasure μ] (U : Set E) :
    CompleteSpace (gaussianSpace μ U) := by
  unfold gaussianSpace; infer_instance

section Gauss

variable (μ : Measure E) [IsFiniteMeasure μ] {ρ : E → ℝ} (hρ : AEStronglyMeasurable ρ μ) {B : ℝ}
  (hB : ∀ᵐ ω ∂μ, |ρ ω| ≤ B) (U : Set E)

/-- **The Feldman–Hájek operator on the Gaussian Hilbert space** `H(U)`: `𝒯_H = L⁻¹ 𝒯 L`. -/
noncomputable def gaussOp : gaussianSpace μ U →L[ℝ] gaussianSpace μ U :=
  ((spectralIsometry μ U).symm.toContinuousLinearEquiv : spectralSpace μ U →L[ℝ] gaussianSpace μ U) ∘L
    compOp μ hρ hB U ∘L ((spectralIsometry μ U).toContinuousLinearEquiv : gaussianSpace μ U →L[ℝ] _)

theorem gaussOp_sub_one :
    gaussOp μ hρ hB U - 1 =
      ((spectralIsometry μ U).symm.toContinuousLinearEquiv : spectralSpace μ U →L[ℝ] gaussianSpace μ U) ∘L
        (compOp μ hρ hB U - 1) ∘L ((spectralIsometry μ U).toContinuousLinearEquiv : gaussianSpace μ U →L[ℝ] _) := by
  ext1 Z
  simp [gaussOp]

/-- `‖𝒯_H - I‖²_HS = ‖𝒯 - I‖²_HS`. -/
theorem hsNormSq_gaussOp_sub_one : hsNormSq (gaussOp μ hρ hB U - 1) = hsNormSq (compOp μ hρ hB U - 1) := by
  rw [gaussOp_sub_one, hsNormSq_conj_linearIsometryEquiv]

/-- `⟪𝒯_H Z, Z'⟫ = ⟪𝒯 L Z, L Z'⟫`. -/
theorem inner_gaussOp (Z Z' : gaussianSpace μ U) :
    ⟪gaussOp μ hρ hB U Z, Z'⟫_ℝ = ⟪compOp μ hρ hB U (spectralIsometry μ U Z), spectralIsometry μ U Z'⟫_ℝ := by
  rw [← (spectralIsometry μ U).inner_map_map]
  simp [gaussOp]

end Gauss

section GaussDensity

variable (ν : Measure E) {f f' : E → ℝ} (hf : Integrable f ν) (hf0 : ∀ ω, 0 < f ω)
  [IsFiniteMeasure (spectralMeasure ν f)] [IsFiniteMeasure (spectralMeasure ν f')]
  (hρ : AEStronglyMeasurable (fun ω => f' ω / f ω) (spectralMeasure ν f)) {B : ℝ}
  (hB : ∀ᵐ ω ∂(spectralMeasure ν f), |f' ω / f ω| ≤ B) (U : Set E)

include hf hf0 in
/-- **`𝒯_H` is the Feldman–Hájek operator of the two fields on `U`**: `⟪𝒯_H Y(s), Y(t)⟫_{L²(P_f)} =
E_{f'}[Y(s) Y(t)]` for `s, t ∈ U` (the covariance of the second field, as an inner product of the same coordinates
`Y(s), Y(t)` in `L²` of the second law). -/
theorem inner_gaussOp_fieldL2_density (hf' : Integrable f' ν) (hf'0 : ∀ ω, 0 ≤ f' ω) {s t : E}
    (hs : s ∈ U) (ht : t ∈ U) :
    ⟪gaussOp (spectralMeasure ν f) hρ hB U ⟨fieldL2 _ s, fieldL2_mem_gaussianSpace _ hs⟩,
        ⟨fieldL2 _ t, fieldL2_mem_gaussianSpace _ ht⟩⟫_ℝ =
      ⟪fieldL2 (spectralMeasure ν f') s, fieldL2 (spectralMeasure ν f') t⟫_ℝ := by
  rw [inner_gaussOp, spectralIsometry_apply _ hs, spectralIsometry_apply _ ht,
    inner_compOp_spectralVec_density ν hf hf0 hρ hB U hf' hf'0 hs ht, real_inner_fieldL2]

end GaussDensity

end GaussianLean

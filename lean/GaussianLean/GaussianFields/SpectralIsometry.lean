import Mathlib
import GaussianLean.GaussianFields.Field
import GaussianLean.GaussianFields.ClosedSpan

/-!
# The spectral isometry

Let `P = gaussianField μ` and `Y(t)(ω) = ω t`. We define
* `fieldL2 μ t ∈ L²(P)`, the class of `Y(t)`;
* the **Gaussian Hilbert space** `gaussianSpace μ U = closure of span{Y(t) : t ∈ U}` in `L²(P)`;
* the **spectral space** `spectralSpace μ U = closure of span{e_t : t ∈ U}` in `L²(μ; ℂ)` (a real Hilbert space with
  real inner product `Re ∫ conj(g) h dμ`), `e_t(ω) = e^{i⟪ω, t⟫}`.

Main results:
* `real_inner_fieldL2`: `⟪Y(s), Y(t)⟫_{L²(P)} = E[Y(s)Y(t)] = K(s - t)`;
* `inner_fieldL2_eq_inner_spectralVec` (**key identity**): `E[Y(s)Y(t)] = K(s - t) = ⟪e_s, e_t⟫_{L²(μ)}`;
* `spectralIsometry μ U : gaussianSpace μ U ≃ₗᵢ[ℝ] spectralSpace μ U` with
  `spectralIsometry_apply : Y(t) ↦ e_t` (onto the closed span, since it is an equivalence), and
  `inner_spectralIsometry`: it preserves inner products.
-/

open MeasureTheory ProbabilityTheory Finsupp
open scoped InnerProductSpace

set_option linter.unusedSectionVars false

namespace GaussianLean

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [DecidableEq E] (μ : Measure E) [IsFiniteMeasure μ]

lemma memLp_eval_gaussianField (t : E) : MemLp (fun ω : E → ℝ => ω t) 2 (gaussianField μ) :=
  ((isGaussianProcess_gaussianField μ).hasGaussianLaw_eval t).memLp_two

/-- `Y(t) ∈ L²(P)`. -/
noncomputable def fieldL2 (t : E) : Lp ℝ 2 (gaussianField μ) := (memLp_eval_gaussianField μ t).toLp _

lemma fieldL2_ae (t : E) : (fieldL2 μ t : (E → ℝ) → ℝ) =ᵐ[gaussianField μ] fun ω => ω t :=
  MemLp.coeFn_toLp _

/-- `⟪Y(s), Y(t)⟫_{L²(P)} = E[Y(s) Y(t)] = K(s - t)`. -/
theorem real_inner_fieldL2 (s t : E) : ⟪fieldL2 μ s, fieldL2 μ t⟫_ℝ = spectralCov μ (s - t) := by
  rw [L2.inner_def, ← integral_mul_eval_gaussianField μ s t]
  refine integral_congr_ae ?_
  filter_upwards [fieldL2_ae μ s, fieldL2_ae μ t] with ω hs ht
  rw [hs, ht, Real.inner_apply]

/-- **Key identity** `E[Y(s) Y(t)] = K(s - t) = ⟪e_s, e_t⟫_{L²(μ)}`. -/
theorem inner_fieldL2_eq_inner_spectralVec (s t : E) :
    ⟪fieldL2 μ s, fieldL2 μ t⟫_ℝ = ⟪spectralVec μ s, spectralVec μ t⟫_ℝ := by
  rw [real_inner_fieldL2, real_inner_spectralVec]

/-- The Gaussian Hilbert space `H(U)`: closure in `L²(P)` of `span{Y(t) : t ∈ U}`. -/
noncomputable def gaussianSpace (U : Set E) : Submodule ℝ (Lp ℝ 2 (gaussianField μ)) :=
  closedSpan fun t : U => fieldL2 μ t

/-- The spectral space: closure in `L²(μ; ℂ)` of the real span of `{e_t : t ∈ U}`. -/
noncomputable def spectralSpace (U : Set E) : Submodule ℝ (Lp ℂ 2 μ) :=
  closedSpan fun t : U => spectralVec μ t

lemma fieldL2_mem_gaussianSpace {U : Set E} {t : E} (ht : t ∈ U) : fieldL2 μ t ∈ gaussianSpace μ U :=
  mem_closedSpan_self (fun t : U => fieldL2 μ t) ⟨t, ht⟩

lemma spectralVec_mem_spectralSpace {U : Set E} {t : E} (ht : t ∈ U) :
    spectralVec μ t ∈ spectralSpace μ U :=
  mem_closedSpan_self (fun t : U => spectralVec μ t) ⟨t, ht⟩

lemma norm_linearCombination_spectralVec (U : Set E) (c : U →₀ ℝ) :
    ‖linearCombination ℝ (fun t : U => spectralVec μ t) c‖ =
      ‖linearCombination ℝ (fun t : U => fieldL2 μ t) c‖ :=
  norm_linearCombination_eq_of_inner_eq (fun t : U => fieldL2 μ t) (fun t : U => spectralVec μ t)
    (fun s t => inner_fieldL2_eq_inner_spectralVec μ s t) c

/-- **The spectral isometry** `H(U) ≃ₗᵢ[ℝ] closure span{e_t : t ∈ U}`, `Y(t) ↦ e^{i⟪·, t⟫}`. -/
noncomputable def spectralIsometry (U : Set E) : gaussianSpace μ U ≃ₗᵢ[ℝ] spectralSpace μ U :=
  closedSpanIsometry _ _ (norm_linearCombination_spectralVec μ U)

/-- The spectral isometry maps `Y(t)` to `e_t`. -/
theorem spectralIsometry_apply {U : Set E} {t : E} (ht : t ∈ U) :
    spectralIsometry μ U ⟨fieldL2 μ t, fieldL2_mem_gaussianSpace μ ht⟩ =
      ⟨spectralVec μ t, spectralVec_mem_spectralSpace μ ht⟩ :=
  closedSpanIsometry_apply (fun t : U => fieldL2 μ t) (fun t : U => spectralVec μ t)
    (norm_linearCombination_spectralVec μ U) ⟨t, ht⟩

/-- The spectral isometry preserves inner products: `E[Z₁ Z₂] = ⟪T Z₁, T Z₂⟫_{L²(μ)}` on `H(U)`. -/
theorem inner_spectralIsometry {U : Set E} (Z₁ Z₂ : gaussianSpace μ U) :
    ⟪(spectralIsometry μ U Z₁ : Lp ℂ 2 μ), (spectralIsometry μ U Z₂ : Lp ℂ 2 μ)⟫_ℝ =
      ⟪(Z₁ : Lp ℝ 2 (gaussianField μ)), (Z₂ : Lp ℝ 2 (gaussianField μ))⟫_ℝ := by
  have := (spectralIsometry μ U).toLinearIsometry.inner_map_map Z₁ Z₂
  simp only [Submodule.coe_inner] at this
  exact this

end GaussianLean

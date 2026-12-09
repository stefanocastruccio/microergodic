import GaussianLean.GaussianFields.NormEquiv
import GaussianLean.GaussianFields.GaussianSpace
import GaussianLean.HilbertSchmidt.Diagonal
import GaussianLean.FeldmanHajek.Bridge

/-!
# The second covariance as an operator on the Gaussian Hilbert space

For finite spectral measures `μ` (reference) and `μ'` with `μ' ≤ C μ`, `μ ≤ C' μ'`, and a set `U`, let
`H = H_μ(U)` (closed span of `Y_μ(t)`, `t ∈ U`, in `L²(P_μ)`) and `A = gaussianSpaceEquiv : H ≃L H_{μ'}(U)`,
`Y_μ(t) ↦ Y_{μ'}(t)`. The **relative covariance operator** is `𝒯 = A* A` on `H`:

* `inner_covOp`: `⟪𝒯 Z, W⟫_H = ⟪A Z, A W⟫_{L²(P_{μ'})}` — the covariance under the second law of the variables
  `Z, W` (`Z ∈ H` is an `L²(P_μ)`-class of a limit of finite combinations `∑ c_t Y(t)`; `A Z` is the class of the
  same limit under `P_{μ'}`);
* `isSymmetric_covOp`, `covOp_coercive` (`(C' + 1)⁻¹ ‖Z‖² ≤ ⟪𝒯 Z, Z⟫`);
* `covHS μ μ' U = ‖𝒯 - I‖²_HS ∈ [0, ∞]`, the Hilbert–Schmidt quantity of Feldman–Hájek.

Separability of `H` (needed to index eigenbases by a countable type): `continuous_spectralCov_of_finite`,
`continuous_fieldL2` (`‖Y(s) - Y(t)‖² = 2 (K(0) - K(s - t))`), and `separableSpace_gaussianSpace` for a separable
index space `E`. Also `CompleteSpace (gaussianSpace μ U)`.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped InnerProductSpace NNReal ENNReal

set_option linter.unusedSectionVars false

namespace GaussianLean

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [DecidableEq E] (μ μ' : Measure E) [IsFiniteMeasure μ] [IsFiniteMeasure μ']

instance completeSpace_gaussianSpace_kl (U : Set E) : CompleteSpace (gaussianSpace μ U) := by
  unfold gaussianSpace; infer_instance

/-- The covariance function `K(x) = ∫ cos⟪ω, x⟫ dμ(ω)` is continuous. -/
theorem continuous_spectralCov_of_finite : Continuous (spectralCov μ) := by
  unfold spectralCov
  refine continuous_of_dominated (bound := fun _ => 1) (fun x => ?_) (fun x => ?_) (integrable_const _) ?_
  · exact (by fun_prop : Continuous fun ω : E => Real.cos ⟪ω, x⟫_ℝ).aestronglyMeasurable
  · exact Eventually.of_forall fun ω => by simpa using Real.abs_cos_le_one _
  · exact Eventually.of_forall fun ω => by fun_prop

lemma norm_fieldL2_sub_sq (s t : E) :
    ‖fieldL2 μ s - fieldL2 μ t‖ ^ 2 = 2 * (spectralCov μ 0 - spectralCov μ (s - t)) := by
  rw [@norm_sub_sq_real, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, real_inner_fieldL2,
    real_inner_fieldL2, real_inner_fieldL2, sub_self, sub_self]
  ring

/-- `t ↦ Y(t) ∈ L²(P)` is continuous. -/
theorem continuous_fieldL2 : Continuous (fieldL2 μ) := by
  refine continuous_iff_continuousAt.2 fun t => tendsto_iff_norm_sub_tendsto_zero.2 ?_
  have hc : Continuous fun s => Real.sqrt (2 * (spectralCov μ 0 - spectralCov μ (s - t))) := by
    have := continuous_spectralCov_of_finite μ
    fun_prop
  have h := hc.tendsto t
  simp only [sub_self, mul_zero, Real.sqrt_zero] at h
  refine h.congr fun s => ?_
  rw [← norm_fieldL2_sub_sq, Real.sqrt_sq (norm_nonneg _)]

/-- **`H_μ(U)` is separable** when the index space is. -/
instance separableSpace_gaussianSpace [TopologicalSpace.SeparableSpace E] (U : Set E) :
    TopologicalSpace.SeparableSpace (gaussianSpace μ U) := by
  have h1 : TopologicalSpace.IsSeparable (Set.range fun t : U => fieldL2 μ t) := by
    have : (Set.range fun t : U => fieldL2 μ t) = fieldL2 μ '' U := by
      ext x; simp
    rw [this]
    exact (TopologicalSpace.IsSeparable.of_separableSpace U).image (continuous_fieldL2 μ)
  have h2 := h1.span (R := ℝ).closure
  have h3 : (gaussianSpace μ U : Set (Lp ℝ 2 (gaussianField μ))) =
      closure (Submodule.span ℝ (Set.range fun t : U => fieldL2 μ t) : Set _) := by
    unfold gaussianSpace closedSpan
    rw [Submodule.topologicalClosure_coe]
  rw [← h3] at h2
  exact h2.separableSpace

variable {μ μ'}

/-- The relative covariance operator `𝒯 = A* A` on `H_μ(U)`, `A = gaussianSpaceEquiv`. -/
noncomputable def covOp {C C' : ℝ≥0} (h₁ : μ' ≤ C • μ) (h₂ : μ ≤ C' • μ') (U : Set E) :
    gaussianSpace μ U →L[ℝ] gaussianSpace μ U :=
  ContinuousLinearMap.adjoint (gaussianSpaceEquiv μ μ' h₁ h₂ U : gaussianSpace μ U →L[ℝ] gaussianSpace μ' U) ∘L
    (gaussianSpaceEquiv μ μ' h₁ h₂ U : gaussianSpace μ U →L[ℝ] gaussianSpace μ' U)

variable {C C' : ℝ≥0} (h₁ : μ' ≤ C • μ) (h₂ : μ ≤ C' • μ') (U : Set E)

/-- `⟪𝒯 Z, W⟫ = ⟪A Z, A W⟫_{L²(P_{μ'})}`: `𝒯` represents the covariance under the second law. -/
theorem inner_covOp (Z W : gaussianSpace μ U) :
    ⟪covOp h₁ h₂ U Z, W⟫_ℝ = ⟪gaussianSpaceEquiv μ μ' h₁ h₂ U Z, gaussianSpaceEquiv μ μ' h₁ h₂ U W⟫_ℝ := by
  simp only [covOp, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left]
  rfl

theorem isSymmetric_covOp : (covOp h₁ h₂ U : gaussianSpace μ U →ₗ[ℝ] gaussianSpace μ U).IsSymmetric := by
  intro Z W
  simp only [ContinuousLinearMap.coe_coe]
  rw [inner_covOp, real_inner_comm, ← inner_covOp, real_inner_comm]

theorem inner_covOp_self (Z : gaussianSpace μ U) :
    ⟪covOp h₁ h₂ U Z, Z⟫_ℝ = ‖gaussianSpaceEquiv μ μ' h₁ h₂ U Z‖ ^ 2 := by
  rw [inner_covOp, real_inner_self_eq_norm_sq]

/-- **Coercivity** `𝒯 ≥ (C' + 1)⁻¹ I`, from `μ ≤ C' μ'`. -/
theorem covOp_coercive (Z : gaussianSpace μ U) :
    ((C' : ℝ) + 1)⁻¹ * ‖Z‖ ^ 2 ≤ ⟪covOp h₁ h₂ U Z, Z⟫_ℝ := by
  rw [inner_covOp_self]
  set A := gaussianSpaceEquiv μ μ' h₁ h₂ U
  have hb := (norm_gaussianSpaceEquiv_le μ μ' h₁ h₂ U Z (A Z)).2
  rw [ContinuousLinearEquiv.symm_apply_apply] at hb
  have hsq : ‖Z‖ ^ 2 ≤ (C' : ℝ) * ‖A Z‖ ^ 2 := by
    have h0 : 0 ≤ ‖Z‖ := norm_nonneg _
    calc ‖Z‖ ^ 2 ≤ (Real.sqrt C' * ‖A Z‖) ^ 2 := by gcongr
      _ = (C' : ℝ) * ‖A Z‖ ^ 2 := by rw [mul_pow, Real.sq_sqrt (NNReal.coe_nonneg _)]
  have hC : (0 : ℝ) < (C' : ℝ) + 1 := by positivity
  rw [inv_mul_le_iff₀ hC]
  nlinarith [sq_nonneg ‖A Z‖]

theorem covOp_coercive_pos : (0 : ℝ) < ((C' : ℝ) + 1)⁻¹ := by positivity

/-- `‖𝒯 - I‖²_HS` on `H_μ(U)` (`∞` if not Hilbert–Schmidt). -/
noncomputable def covHS : ℝ≥0∞ := hsNormSq (covOp h₁ h₂ U - 1)

end GaussianLean

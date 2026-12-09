import Mathlib
import GaussianLean.GaussianFields.GaussianSpace

/-!
# Mean-square regularity of the Gaussian field and mean-square integrals (sample-path layer, part 1)

Let `P = gaussianField μ` and `Y(t) = fieldL2 μ t ∈ L²(P)`. This file proves that `t ↦ Y(t)` is continuous into
`L²(P)` (no path continuity is needed), and defines, for a weight `g : E → ℝ` integrable with respect to a measure
`ν` on the index space (in the paper `ν = dt`, Lebesgue measure on `ℝ^d`), the **mean-square integral**
`∫ g(t) Y(t) dν(t)` as an `L²(P)`-valued Bochner integral.

* `sp_continuous_spectralCov`: `K` is continuous (dominated convergence, `μ` finite);
* `sp_norm_fieldL2_sub_sq`: `E|Y(s) - Y(t)|² = 2 (K(0) - K(s - t))`; `norm_fieldL2`: `‖Y(t)‖ = √K(0)`;
* `sp_continuous_fieldL2`: `t ↦ Y(t)` is continuous into `L²(P)`;
* `fieldIntegral μ ν g = ∫ g(t) • Y(t) dν(t)`, `integrable_fieldIntegrand`;
* `fieldIntegral_mem_gaussianSpace`: if `g = 0` off `U`, the integral lies in the Gaussian space `H(U)`;
  hence it is centered Gaussian (`isCenteredGaussianL2_fieldIntegral`), and finite families of such integrals
  are jointly Gaussian (`hasGaussianLaw_fieldIntegral_pi`);
-/

open MeasureTheory ProbabilityTheory
open scoped InnerProductSpace

set_option linter.unusedSectionVars false

namespace GaussianLean

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [DecidableEq E] (μ : Measure E) [IsFiniteMeasure μ]

/-- The covariance function `K` of a finite spectral measure is continuous. -/
theorem sp_continuous_spectralCov : Continuous (spectralCov μ) := by
  unfold spectralCov
  refine continuous_of_dominated (bound := fun _ => 1) (fun x => ?_) (fun x => ?_) (integrable_const 1)
    (Filter.Eventually.of_forall fun ω => ?_)
  · exact (Real.continuous_cos.comp (continuous_id.inner continuous_const)).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun ω => by simpa using Real.abs_cos_le_one _
  · exact Real.continuous_cos.comp (continuous_const.inner continuous_id)

lemma norm_fieldL2_sq (t : E) : ‖fieldL2 μ t‖ ^ 2 = spectralCov μ 0 := by
  rw [← real_inner_self_eq_norm_sq, real_inner_fieldL2, sub_self]

/-- `E|Y(s) - Y(t)|² = 2 (K(0) - K(s - t))`. -/
theorem sp_norm_fieldL2_sub_sq (s t : E) :
    ‖fieldL2 μ s - fieldL2 μ t‖ ^ 2 = 2 * (spectralCov μ 0 - spectralCov μ (s - t)) := by
  rw [norm_sub_sq_real, norm_fieldL2_sq, norm_fieldL2_sq, real_inner_fieldL2]; ring

/-- **Mean-square continuity**: `t ↦ Y(t)` is continuous into `L²(P)`. -/
theorem sp_continuous_fieldL2 : Continuous (fieldL2 μ) := by
  rw [continuous_iff_continuousAt]
  intro t
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have hK := sp_continuous_spectralCov μ
  have hc : Continuous fun s => Real.sqrt (2 * (spectralCov μ 0 - spectralCov μ (s - t))) := by
    fun_prop
  have h := hc.tendsto t
  simp only [sub_self, mul_zero, Real.sqrt_zero] at h
  refine h.congr fun s => ?_
  rw [← sp_norm_fieldL2_sub_sq, Real.sqrt_sq (norm_nonneg _)]

/-! ### Mean-square integrals -/

variable (ν : Measure E)

/-- The **mean-square integral** `∫ g(t) Y(t) dν(t)`, an `L²(P)`-valued Bochner integral. -/
noncomputable def fieldIntegral (g : E → ℝ) : Lp ℝ 2 (gaussianField μ) := ∫ t, g t • fieldL2 μ t ∂ν

variable [SecondCountableTopology E]

/-- A Bochner integral of a function with values in a closed submodule lies in that submodule. -/
lemma integral_mem_of_isClosed {α F : Type*} [MeasurableSpace α] {m : Measure α} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] (S : Submodule ℝ F) (hS : IsClosed (S : Set F)) {f : α → F}
    (hf : ∀ x, f x ∈ S) : ∫ x, f x ∂m ∈ S := by
  by_cases hint : Integrable f m
  · have : CompleteSpace S := hS.completeSpace_coe
    let f' : α → S := fun x => ⟨f x, hf x⟩
    have hf' : Integrable f' m := by
      refine ⟨?_, ?_⟩
      · exact (Isometry.isEmbedding (f := S.subtypeL) fun _ _ => rfl).aestronglyMeasurable_comp_iff.1
          hint.aestronglyMeasurable
      · exact hint.hasFiniteIntegral
    have h := S.subtypeL.integral_comp_comm hf'
    have : ∫ x, f x ∂m = ∫ x, S.subtypeL (f' x) ∂m := rfl
    rw [this, h]
    exact (∫ x, f' x ∂m).2
  · rw [integral_undef hint]; exact S.zero_mem

/-- If `g` vanishes off `U`, the mean-square integral lies in the Gaussian Hilbert space `H(U)`. -/
theorem fieldIntegral_mem_gaussianSpace {U : Set E} {g : E → ℝ} (hgU : ∀ t ∉ U, g t = 0) :
    fieldIntegral μ ν g ∈ gaussianSpace μ U := by
  refine integral_mem_of_isClosed _ (isClosed_closedSpan _) fun t => ?_
  by_cases ht : t ∈ U
  · exact Submodule.smul_mem _ _ (fieldL2_mem_gaussianSpace μ ht)
  · rw [hgU t ht, zero_smul]; exact Submodule.zero_mem _

lemma fieldIntegral_mem_gaussianSpace_univ (g : E → ℝ) :
    fieldIntegral μ ν g ∈ gaussianSpace μ Set.univ :=
  fieldIntegral_mem_gaussianSpace μ ν (U := Set.univ) (fun t ht => absurd (Set.mem_univ t) ht)

/-- The mean-square integral is centered Gaussian, with variance `‖I(g)‖²`. -/
theorem isCenteredGaussianL2_fieldIntegral (g : E → ℝ) : IsCenteredGaussianL2 (fieldIntegral μ ν g) :=
  isCenteredGaussianL2_of_mem_gaussianSpace μ (fieldIntegral_mem_gaussianSpace_univ μ ν g)

/-- Finite families of mean-square integrals are jointly Gaussian. -/
theorem hasGaussianLaw_fieldIntegral_pi {ι : Type*} [Fintype ι] (g : ι → E → ℝ) :
    HasGaussianLaw (fun ω k => (fieldIntegral μ ν (g k) : (E → ℝ) → ℝ) ω) (gaussianField μ) :=
  hasGaussianLaw_gaussianSpace_pi μ (U := Set.univ)
    (fun k => ⟨fieldIntegral μ ν (g k), fieldIntegral_mem_gaussianSpace_univ μ ν (g k)⟩)

end GaussianLean

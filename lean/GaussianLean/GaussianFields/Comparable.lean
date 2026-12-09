import Mathlib
import GaussianLean.GaussianFields.Kernel
import GaussianLean.GaussianFields.ClosedSpan

/-!
# Comparable spectral measures give equivalent spectral spaces

If two finite spectral measures satisfy `μ' ≤ C • μ` and `μ ≤ C' • μ'` (for densities: `c f ≤ f' ≤ C f`), then for
all finite combinations `‖∑ c_i e_{t_i}‖²_{L²(μ')} ≤ C ‖∑ c_i e_{t_i}‖²_{L²(μ)}` and conversely, so the identity on
`span{e_t : t ∈ U}` extends to a continuous linear equivalence between the `L²(μ)`- and `L²(μ')`-closures, with
norm bounds `√C`, `√C'`. This is the norm-equivalence condition (i) of the Feldman–Hájek theorem, in the form of
an isomorphism of the Gaussian Hilbert spaces (via `GaussianLean/GaussianFields/SpectralIsometry.lean`).

* `norm_linearCombination_spectralVec_sq`: `‖∑ c_i e_{t_i}‖²_{L²(μ)} = ∫ |∑ c_i e^{i⟪ω,t_i⟫}|² dμ`, written as
  `∫ Φ_c dμ` with `Φ_c = ∑_{i,j} c_i c_j cos⟪ω, t_i - t_j⟫ ≥ 0`;
* `norm_linearCombination_spectralVec_le`: `μ' ≤ C • μ ⇒ ‖·‖_{L²(μ')} ≤ √C ‖·‖_{L²(μ)}` on the span;
* `spectralMeasure_le_smul`: pointwise `f' ≤ C f` gives `f' dν ≤ C • f dν`.
-/

open MeasureTheory Finsupp
open scoped InnerProductSpace ENNReal NNReal

set_option linter.unusedSectionVars false

namespace GaussianLean

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]

lemma integrable_cos_inner (μ : Measure E) [IsFiniteMeasure μ] (x : E) :
    Integrable (fun ω => Real.cos ⟪ω, x⟫_ℝ) μ :=
  Integrable.of_bound (by fun_prop) 1 (Filter.Eventually.of_forall fun ω => by
    simpa using Real.abs_cos_le_one _)

/-- `Φ_c(ω) = ∑_{i,j} c_i c_j cos⟪ω, t_i - t_j⟫ = |∑ c_i e^{i⟪ω, t_i⟫}|²`. -/
noncomputable def spectralQuad {U : Set E} (c : U →₀ ℝ) (ω : E) : ℝ :=
  ∑ i ∈ c.support, ∑ j ∈ c.support, c i * c j * Real.cos ⟪ω, (i : E) - j⟫_ℝ

lemma spectralQuad_nonneg {U : Set E} (c : U →₀ ℝ) (ω : E) : 0 ≤ spectralQuad c ω := by
  have h := norm_linearCombination_sq (fun t : U => spectralExp (t : E) ω) c
  simp only [real_inner_spectralExp] at h
  rw [spectralQuad, ← h]
  positivity

lemma integrable_spectralQuad (μ : Measure E) [IsFiniteMeasure μ] {U : Set E} (c : U →₀ ℝ) :
    Integrable (spectralQuad c) μ :=
  integrable_finsetSum _ fun _ _ => integrable_finsetSum _ fun _ _ =>
    (integrable_cos_inner μ _).const_mul _

/-- `‖∑ c_i e_{t_i}‖²_{L²(μ)} = ∫ Φ_c dμ`. -/
theorem norm_linearCombination_spectralVec_sq (μ : Measure E) [IsFiniteMeasure μ] {U : Set E}
    (c : U →₀ ℝ) :
    ‖linearCombination ℝ (fun t : U => spectralVec μ t) c‖ ^ 2 = ∫ ω, spectralQuad c ω ∂μ := by
  unfold spectralQuad
  rw [norm_linearCombination_sq, integral_finsetSum]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [integral_const_mul, real_inner_spectralVec, spectralCov]
    · exact fun j _ => (integrable_cos_inner μ _).const_mul _
  · exact fun i _ => integrable_finsetSum _ fun j _ => (integrable_cos_inner μ _).const_mul _

/-- **Comparison.** If `μ' ≤ C • μ` then `‖∑ c_i e_{t_i}‖_{L²(μ')} ≤ √C ‖∑ c_i e_{t_i}‖_{L²(μ)}`. -/
theorem norm_linearCombination_spectralVec_le (μ μ' : Measure E) [IsFiniteMeasure μ] [IsFiniteMeasure μ']
    {C : ℝ≥0} (hle : μ' ≤ C • μ) {U : Set E} (c : U →₀ ℝ) :
    ‖linearCombination ℝ (fun t : U => spectralVec μ' t) c‖ ≤
      Real.sqrt C * ‖linearCombination ℝ (fun t : U => spectralVec μ t) c‖ := by
  have hsq : ‖linearCombination ℝ (fun t : U => spectralVec μ' t) c‖ ^ 2 ≤
      C * ‖linearCombination ℝ (fun t : U => spectralVec μ t) c‖ ^ 2 := by
    rw [norm_linearCombination_spectralVec_sq, norm_linearCombination_spectralVec_sq]
    calc ∫ ω, spectralQuad c ω ∂μ' ≤ ∫ ω, spectralQuad c ω ∂(C • μ) :=
          integral_mono_measure hle (Filter.Eventually.of_forall fun ω => spectralQuad_nonneg c ω)
            (integrable_spectralQuad _ c)
      _ = C * ∫ ω, spectralQuad c ω ∂μ := by
          rw [integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul]
  calc ‖linearCombination ℝ (fun t : U => spectralVec μ' t) c‖
      = Real.sqrt (‖linearCombination ℝ (fun t : U => spectralVec μ' t) c‖ ^ 2) :=
        (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt (C * ‖linearCombination ℝ (fun t : U => spectralVec μ t) c‖ ^ 2) :=
        Real.sqrt_le_sqrt hsq
    _ = Real.sqrt C * ‖linearCombination ℝ (fun t : U => spectralVec μ t) c‖ := by
        rw [Real.sqrt_mul C.coe_nonneg, Real.sqrt_sq (norm_nonneg _)]

/-- Pointwise comparison of densities gives comparison of spectral measures: `f' ≤ C f ⇒ f' dν ≤ C • f dν`. -/
theorem spectralMeasure_le_smul (ν : Measure E) {f f' : E → ℝ} {C : ℝ≥0}
    (h : ∀ ω, f' ω ≤ C * f ω) : spectralMeasure ν f' ≤ C • spectralMeasure ν f := by
  rw [Measure.le_iff]
  intro s hs
  rw [Measure.coe_nnreal_smul_apply, spectralMeasure, spectralMeasure, withDensity_apply _ hs,
    withDensity_apply _ hs, ← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
  refine lintegral_mono fun ω => ?_
  rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul C.coe_nonneg]
  exact ENNReal.ofReal_le_ofReal (h ω)

end GaussianLean

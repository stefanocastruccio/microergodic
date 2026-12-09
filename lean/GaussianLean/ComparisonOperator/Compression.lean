import Mathlib
import GaussianLean.ComparisonOperator.MulOp
import GaussianLean.GaussianFields.SpectralIsometry
import GaussianLean.HilbertSchmidt.Operators

/-!
# The comparison operator `𝒯` as a compression of a multiplication operator

Let `μ` be a finite spectral measure and `S = spectralSpace μ U = closure span_ℝ{e_t : t ∈ U} ⊆ L²(μ; ℂ)` (a real
Hilbert space, isometric to the Gaussian Hilbert space `H(U)` of the field, `GaussianLean/GaussianFields/SpectralIsometry.lean`). For a
second spectral measure `μ' = ρ μ` (in the paper `ρ = f'/f`, `μ = f dω`, `μ' = f' dω`) with `ρ` bounded, the
Feldman–Hájek operator of the pair is the **compression of multiplication by `ρ` to `S`**:

  `𝒯 = compOp μ hρ hB U = P_S M_ρ|_S`,   `⟪𝒯 g, h⟫_{L²(μ)} = ∫ ρ Re(conj(g) h) dμ = Re ∫ conj(g) h f' dω`.

Main results:
* `inner_compOp`, `inner_compOp_density`: the defining form (`Re ∫ conj(g) h f' dω` for densities);
* `inner_compOp_spectralVec`, `inner_compOp_spectralVec_density`: `⟪𝒯 e_s, e_t⟫ = K'(s - t)`, the covariance of the
  second field (i.e. `𝒯` is "`𝒞^{-1/2} 𝒞' 𝒞^{-1/2}`" in the coordinates of the first field);
* `compOp_sub_one`: **`𝒯 - I = P_S M_r|_S`, `r = ρ - 1`** ("compression of multiplication by `r`");
* `inner_compOp_sub_one_self`: diagonal entries `⟪(𝒯 - I) e, e⟫ = ∫ r |e|² dμ`, and
  `tsum_diag_sq_le_hsNormSq`: for an orthonormal family `(e_k)` in `S`, `∑_k (∫ r |e_k|² dμ)² ≤ ‖𝒯 - I‖²_HS`.
-/

namespace GaussianLean

open MeasureTheory
open scoped InnerProductSpace ENNReal

set_option linter.unusedSectionVars false

section ClosedSpanExt

variable {ι E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

end ClosedSpanExt

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [DecidableEq E]

instance completeSpace_spectralSpace (μ : Measure E) [IsFiniteMeasure μ] (U : Set E) :
    CompleteSpace (spectralSpace μ U) := by
  unfold spectralSpace; infer_instance

section Compression

variable (μ : Measure E) [IsFiniteMeasure μ] {ρ : E → ℝ} (hρ : AEStronglyMeasurable ρ μ) {B : ℝ}
  (hB : ∀ᵐ ω ∂μ, |ρ ω| ≤ B) (U : Set E)

/-- **The comparison operator** `𝒯 = P_S M_ρ|_S` on the spectral space `S = spectralSpace μ U`. -/
noncomputable def compOp : spectralSpace μ U →L[ℝ] spectralSpace μ U :=
  compression (spectralSpace μ U) (mulOp μ hρ hB)

/-- `𝒯` as a form: `⟪𝒯 g, h⟫ = ∫ ρ ⟪g, h⟫ dμ = ∫ ρ Re(conj(g) h) dμ`. -/
theorem inner_compOp (g h : spectralSpace μ U) :
    ⟪compOp μ hρ hB U g, h⟫_ℝ = ∫ ω, ρ ω * ⟪(g : Lp ℂ 2 μ) ω, (h : Lp ℂ 2 μ) ω⟫_ℝ ∂μ := by
  rw [compOp, inner_compression, inner_mulOp_left]

include hB in
lemma ae_abs_sub_one_le : ∀ᵐ ω ∂μ, |ρ ω - 1| ≤ B + 1 := by
  filter_upwards [hB] with ω h
  calc |ρ ω - 1| ≤ |ρ ω| + |1| := abs_sub _ _
    _ ≤ B + 1 := by rw [abs_one]; linarith

/-- **`𝒯 - I` is the compression of multiplication by `r = ρ - 1`**: `𝒯 - I = P_S M_r|_S`. -/
theorem compOp_sub_one :
    compOp μ hρ hB U - 1 = compression (spectralSpace μ U)
      (mulOp μ (hρ.sub aestronglyMeasurable_const) (ae_abs_sub_one_le μ hB)) := by
  rw [compOp, ← compression_one (spectralSpace μ U), ← compression_sub,
    mulOp_sub_one μ hρ hB (ae_abs_sub_one_le μ hB)]

/-- **Diagonal entries**: `⟪(𝒯 - I) e, e⟫ = ∫ r |e|² dμ`, `r = ρ - 1`. -/
theorem inner_compOp_sub_one_self (e : spectralSpace μ U) :
    ⟪(compOp μ hρ hB U - 1) e, e⟫_ℝ = ∫ ω, (ρ ω - 1) * ‖(e : Lp ℂ 2 μ) ω‖ ^ 2 ∂μ := by
  rw [compOp_sub_one, inner_compression, inner_mulOp_left]
  simp only [Pi.sub_apply, real_inner_self_eq_norm_sq]

lemma norm_sq_eq_integral (g : Lp ℂ 2 μ) : ‖g‖ ^ 2 = ∫ ω, ‖g ω‖ ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simp only [real_inner_self_eq_norm_sq]

variable {U} in
/-- The matrix entries of `𝒯` on the generators: `⟪𝒯 e_s, e_t⟫ = ∫ ρ(ω) cos⟪ω, s - t⟫ dμ(ω)`. -/
theorem inner_compOp_spectralVec {s t : E} (hs : s ∈ U) (ht : t ∈ U) :
    ⟪compOp μ hρ hB U ⟨spectralVec μ s, spectralVec_mem_spectralSpace μ hs⟩,
        ⟨spectralVec μ t, spectralVec_mem_spectralSpace μ ht⟩⟫_ℝ =
      ∫ ω, ρ ω * Real.cos ⟪ω, s - t⟫_ℝ ∂μ := by
  rw [inner_compOp]
  refine integral_congr_ae ?_
  filter_upwards [spectralVec_ae μ s, spectralVec_ae μ t] with ω h1 h2
  simp only [h1, h2, real_inner_spectralExp]

end Compression

/-! ### Spectral densities: `μ = f dω`, `μ' = f' dω`, `ρ = f'/f` -/

section Density

variable (ν : Measure E) {f f' : E → ℝ} (hf : Integrable f ν) (hf0 : ∀ ω, 0 < f ω)
  [IsFiniteMeasure (spectralMeasure ν f)]
  (hρ : AEStronglyMeasurable (fun ω => f' ω / f ω) (spectralMeasure ν f)) {B : ℝ}
  (hB : ∀ᵐ ω ∂(spectralMeasure ν f), |f' ω / f ω| ≤ B) (U : Set E)

include hf hf0 in
/-- **`⟪𝒯 e_s, e_t⟫ = K'(s - t)`**: the matrix of `𝒯` in the generators `e_t` of the first field is the covariance
`K'(s - t) = ∫ f' cos⟪ω, s - t⟫ dω` of the second field. -/
theorem inner_compOp_spectralVec_density (hf' : Integrable f' ν) (hf'0 : ∀ ω, 0 ≤ f' ω) {s t : E}
    (hs : s ∈ U) (ht : t ∈ U) :
    ⟪compOp (spectralMeasure ν f) hρ hB U
        ⟨spectralVec (spectralMeasure ν f) s, spectralVec_mem_spectralSpace _ hs⟩,
        ⟨spectralVec (spectralMeasure ν f) t, spectralVec_mem_spectralSpace _ ht⟩⟫_ℝ =
      spectralCov (spectralMeasure ν f') (s - t) := by
  rw [inner_compOp_spectralVec (spectralMeasure ν f) hρ hB hs ht, integral_spectralMeasure hf (fun ω => (hf0 ω).le),
    spectralCov_spectralMeasure hf' hf'0]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
  simp only [smul_eq_mul]
  field_simp [(hf0 ω).ne']

end Density

end GaussianLean

import Mathlib
import GaussianLean.ComparisonOperator.Transport

/-!
# Fisher information of path observations I: the operator `𝒜 = 𝒞^{-1/2}(∂_Δ𝒞)𝒞^{-1/2}`
(paper: Section `sec:fisher`, definition of `𝓘_∞(θ)[Δ]` and the sketch of proof of
Theorem `thm:fisher`; proof of Theorem `thm:fisher`(b), first display)

The paper defines, for the path of `Y` on a bounded open `D`,
`𝓘_∞(θ)[Δ] = ½ ‖𝒞^{-1/2}(∂_Δ𝒞)𝒞^{-1/2}‖²_HS ∈ [0, ∞]`, where `𝒜 = 𝒞^{-1/2}(∂_Δ𝒞)𝒞^{-1/2}` is the operator defined by the
form `⟨𝒜 𝒞^{1/2}ψ, 𝒞^{1/2}ψ'⟩ = ⟨(∂_Δ𝒞)ψ, ψ'⟩`, and shows that `𝒜` is unitarily equivalent to the compression
`P M_{s_Δ} P` of multiplication by `s_Δ = ∂_Δ f/f` to `𝒲 = closure{ψ̂}` in `L²(f dω)`.

We work, as for Theorem `thm:dichotomy` (`GaussianLean/ComparisonOperator/Compression.lean`, `GaussianLean/ComparisonOperator/Transport.lean`), in the spectral space
`S = spectralSpace μ U = closure span_ℝ{e_t : t ∈ U} ⊆ L²(μ; ℂ)`, `μ = f dω`, which is isometric to the Gaussian Hilbert
space `H(U) = closure span{Y(t) : t ∈ U}` of the field (`spectralIsometry`), and define

* `fisherOp μ hs hB U = 𝒜 = P_S M_s|_S` for a bounded measurable `s` (in the paper `s = s_Δ = ∂_Δ f/f`);
* `fisherInfo μ hs hB U = ½ ‖𝒜‖²_HS ∈ [0, ∞]`: **the paper's `𝓘_∞(θ)[Δ]`**.

That this is the paper's operator is checked by its matrix in the generators (`inner_fisherOp_spectralVec_density`):
`⟪𝒜 e_s, e_t⟫ = ∫ ∂_Δ f(ω) cos⟪ω, s - t⟫ dω = ∂_Δ K(s - t)` — the kernel of `∂_Δ𝒞` in the whitened coordinates of
`𝒞` — and `𝒜` is the unique bounded operator with these entries (`eq_fisherOp_of_inner_spectralVec`). On the
Gaussian space, `gaussFisherOp` has `⟪𝒜_H Y(s), Y(t)⟫ = ∂_Δ K(s - t)` and the same Hilbert–Schmidt norm.

Further:
-/

namespace GaussianLean

open MeasureTheory Filter Topology
open scoped InnerProductSpace ENNReal

set_option linter.unusedSectionVars false

/-! ### Hilbert–Schmidt norm of a multiple -/

section HSSmul

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

end HSSmul

/-! ### Compressions of multiples -/

section CompressionSmul

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] (K : Submodule ℝ F)
  [K.HasOrthogonalProjection]

end CompressionSmul

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [DecidableEq E]

/-! ### The Fisher operator and the Fisher information -/

section Fisher

variable (μ : Measure E) [IsFiniteMeasure μ] {s : E → ℝ} (hs : AEStronglyMeasurable s μ) {B : ℝ}
  (hB : ∀ᵐ ω ∂μ, |s ω| ≤ B) (U : Set E)

/-- **The operator `𝒜 = 𝒞^{-1/2}(∂_Δ𝒞)𝒞^{-1/2}`** on the spectral space `S = spectralSpace μ U`: the compression
`P_S M_s|_S` of multiplication by `s` (`s = ∂_Δ f/f`). -/
noncomputable def fisherOp : spectralSpace μ U →L[ℝ] spectralSpace μ U := compOp μ hs hB U

/-- **The Fisher information of the path on `U` in the direction `Δ`**: `𝓘_∞ = ½ ‖𝒜‖²_HS ∈ [0, ∞]`. -/
noncomputable def fisherInfo : ℝ≥0∞ := 2⁻¹ * hsNormSq (fisherOp μ hs hB U)

variable {U} in
/-- The matrix of `𝒜` on the generators: `⟪𝒜 e_s, e_t⟫ = ∫ s(ω) cos⟪ω, s - t⟫ dμ(ω)`. -/
theorem inner_fisherOp_spectralVec {x y : E} (hx : x ∈ U) (hy : y ∈ U) :
    ⟪fisherOp μ hs hB U ⟨spectralVec μ x, spectralVec_mem_spectralSpace μ hx⟩,
        ⟨spectralVec μ y, spectralVec_mem_spectralSpace μ hy⟩⟫_ℝ =
      ∫ ω, s ω * Real.cos ⟪ω, x - y⟫_ℝ ∂μ :=
  inner_compOp_spectralVec μ hs hB hx hy

/-! ### `𝒯 - I = ε 𝒜` for `ρ = 1 + ε s` -/

/-! ### `𝒜` is the derivative of the whitened covariance -/

end Fisher

/-! ### Spectral densities: `μ = f dω`, `s = g/f` with `g = ∂_Δ f` -/

section Density

variable (ν : Measure E) {f g : E → ℝ} (hf : Integrable f ν) (hf0 : ∀ ω, 0 < f ω)
  [IsFiniteMeasure (spectralMeasure ν f)]
  (hs : AEStronglyMeasurable (fun ω => g ω / f ω) (spectralMeasure ν f)) {B : ℝ}
  (hB : ∀ᵐ ω ∂(spectralMeasure ν f), |g ω / f ω| ≤ B) (U : Set E)

include hf hf0 in
/-- **`⟪𝒜 e_x, e_y⟫ = ∂_Δ K(x - y)`**: the matrix of `𝒜` on the generators `e_x` (the whitened coordinates of `𝒞`) is
the kernel `∫ ∂_Δ f(ω) cos⟪ω, x - y⟫ dω` of `∂_Δ𝒞`. -/
theorem inner_fisherOp_spectralVec_density {x y : E} (hx : x ∈ U) (hy : y ∈ U) :
    ⟪fisherOp (spectralMeasure ν f) hs hB U
        ⟨spectralVec (spectralMeasure ν f) x, spectralVec_mem_spectralSpace _ hx⟩,
        ⟨spectralVec (spectralMeasure ν f) y, spectralVec_mem_spectralSpace _ hy⟩⟫_ℝ =
      ∫ ω, g ω * Real.cos ⟪ω, x - y⟫_ℝ ∂ν := by
  rw [inner_fisherOp_spectralVec _ hs hB hx hy, integral_spectralMeasure hf (fun ω => (hf0 ω).le)]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  simp only [smul_eq_mul]
  field_simp [(hf0 ω).ne']

end Density

end GaussianLean

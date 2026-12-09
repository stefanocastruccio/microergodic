import Mathlib
import GaussianLean.FisherInformation.Bounded

/-!
# Theorem `thm:dichotomy`, assembly II: `‖𝒯 - I‖²_HS ≤ C_U ∫ r²` for the genuine comparison operator (H4)
(paper: equivalence half of Theorem `thm:dichotomy` and proof of Theorem `thm:fisher`(b),
items 1–3, with `s_Δ` replaced by `r = f'/f - 1` and `ζ = 1` on `U`)

`𝒯 = compOp` is the compression to `S = spectralSpace (f dω) U` (the paper's `𝒲`) of multiplication by `f'/f`
on `L²(f dω; ℂ)`; `compOp_sub_one` shows `𝒯 - I = P M_r P`.

`hsNormSq_compOp_sub_one_le`: **`‖𝒯 - I‖²_HS ≤ K ∫ (f'/f - 1)² dω`**, in the form used by Theorem `thm:dichotomy`.
It is the case `ρ = f'/f` of `hsNormSq_compOp_sub_one_le_of_bounded` (`GaussianLean/FisherInformation/Bounded.lean`: reproducing window of a
bounded set, pointwise bound on the spectral space, Bessel, compression, multiplication operator). This file used to
contain a second, independent proof of the same chain (reproducing kernel, `conv`, the pointwise bound); it was merged
into the Fisher-information chain `FisherInformation.Evaluation`/`FisherInformation.Window`/`FisherInformation.HSBound`/`FisherInformation.Bounded`.
-/

open MeasureTheory

noncomputable section

namespace GaussianLean

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [DecidableEq V] {f f' : V → ℝ}

/-- **H4 for the genuine comparison operator.** Let `c(1+|ω|)^{-s} ≤ f ≤ C(1+|ω|)^{-s}` (`s ≥ 0`), `f` measurable and
integrable, `f'` measurable, `U` bounded, and `𝒯 = compOp` the compression to `S = spectralSpace (f dω) U` of
multiplication by `f'/f`. Then `‖𝒯 - I‖²_HS ≤ K ∫ (f'/f - 1)² dω` with `K` depending only on `f` and `U`. -/
theorem hsNormSq_compOp_sub_one_le (hfm : Measurable f) (_hfi : Integrable f) {c C s : ℝ} (hc : 0 < c)
    (_hs : 0 ≤ s) (hlow : ∀ ω, c * (1 + ‖ω‖) ^ (-s) ≤ f ω) (hup : ∀ ω, f ω ≤ C * (1 + ‖ω‖) ^ (-s))
    [IsFiniteMeasure (spectralMeasure volume f)] (_hf'm : Measurable f')
    (hρ : AEStronglyMeasurable (fun ω => f' ω / f ω) (spectralMeasure volume f)) {B : ℝ}
    (hB : ∀ᵐ ω ∂(spectralMeasure volume f), |f' ω / f ω| ≤ B) {U : Set V} (hU : Bornology.IsBounded U) :
    ∃ K : NNReal, hsNormSq (compOp (spectralMeasure volume f) hρ hB U - 1) ≤
      K * ∫⁻ ω, ENNReal.ofReal ((f' ω / f ω - 1) ^ 2) := by
  obtain ⟨CD, -, h⟩ := hsNormSq_compOp_sub_one_le_of_bounded hc hlow hup hfm hU
  exact ⟨CD.toNNReal, h hρ hB⟩

end GaussianLean

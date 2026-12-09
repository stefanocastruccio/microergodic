import Mathlib
import Microergodic.Theorem2.InfiniteInformation

/-!
# Theorem `thm:fisher` (Fisher information along the jet)
(paper: Section `sec:fisher`, Theorem `thm:fisher`; proofs in the paper)

**Paper.** Let `{f_θ}` satisfy Assumption `ass:A` and (B1), `θ ∈ Θ`, `s_Δ = ∂_Δ f_θ/f_θ` with `|s_Δ| ≤ C`, and for
`|ω| ≥ 1`, `∂_Δ f_θ(ω) = ∑_{j ≤ J} ∂_Δ c_j(θ, ω/|ω|)|ω|^{-2β-γ_j} + R_Δ(ω)` with `∂_Δ c_j(θ,·) ∈ C²(S^{d-1})` and
`|R_Δ| ≤ C|ω|^{-2β-γ_{J+1}}`; `∂_Δ M_d(θ) = (∂_Δ c_0, …, ∂_Δ c_J)`.
(a) If `∂_Δ M_d(θ) ≠ 0` then `𝓘_∞(θ)[Δ] = ∞`. (b) If `∂_Δ M_d(θ) = 0` then `𝓘_∞(θ)[Δ] ≤ C_D ∫ s_Δ² dω < ∞`.

**Lean.** `thm_fisher`: with `g = ∂_Δ f_θ`, `dc j = ∂_Δ c_j(θ, ·)` (`F.IsExpansion g dc`), `𝓘_∞ = fisherInfoJet F θ g D`:
(a) `(∃ j ≤ J, ∃ y ∈ S^{d-1}, dc j y ≠ 0) → fisherInfoJet F θ g D = ⊤`;
(b) `(∀ j ≤ J, ∀ y ∈ S^{d-1}, dc j y = 0) → ∃ C_D, fisherInfoJet F θ g D ≤ C_D ∫ s_Δ² ∧ ∫ s_Δ² < ⊤`.
Part (b) is unconditional. Part (a) takes, for the bounded set `D`, a tapered-cosine frame (`FisherTaperFrame`:
Gram matrix and diagonal identity of the normalized tapered cosines) and the symbol expansions of the localized
variances (`FisherSymbolExpansions`, from Lemma `lem:smooth`); `Microergodic/Theorem2/GenuineVectors.lean` constructs the frame for every
bounded open nonempty `D`, leaving only the expansions. `thm_fisher_iff`: `𝓘_∞(θ)[Δ] = ∞ ↔ ∂_Δ M_d(θ) ≠ 0`.

The paper's `C²` regularity of `∂_Δ c_j` enters only through Lemma `lem:smooth` (i.e. through the expansions); the
formal proof uses continuity on the sphere. The paper's "no positivity of `∂_Δ c_0` is required" is reflected in
the absence of any sign hypothesis on `dc`.
-/

namespace Microergodic

open GaussianLean MeasureTheory
open scoped ENNReal NNReal InnerProductSpace

set_option linter.unusedSectionVars false

variable {d : ℕ} [DecidableEq (Freq d)] {Θ : Type*} (F : JetFamily Θ d)

/-- **Theorem `thm:fisher` (Fisher information along the jet).** -/
theorem thm_fisher (hA : F.AssumptionA) (hB : F.AssumptionB1) {θ : Θ} (hfe : ∀ ω, F.f θ (-ω) = F.f θ ω)
    (hfm : Measurable (F.f θ)) {g : Freq d → ℝ} (hgm : Measurable g) (hge : ∀ ω, g (-ω) = g ω) {Ks : ℝ}
    (hg : ∀ ω, |g ω| ≤ Ks * F.f θ ω) {dc : ℕ → Freq d → ℝ} (hexp : F.IsExpansion g dc)
    (hdc : ∀ j ≤ F.J, ContinuousOn (dc j) (Metric.sphere 0 1)) {D : Set (Freq d)}
    (hD : Bornology.IsBounded D) [IsFiniteMeasure (spectralMeasure volume (F.f θ))]
    (frame : ∃ (A : Freq d → ℂ) (a : ℝ), RapidDecay A ∧ Continuous A ∧ (∃ η, A η ≠ 0) ∧ 0 < a ∧
      Nonempty (FisherTaperFrame F (JetFamily.fisherRegular_of hA hfm hgm hg) D A a) ∧
      FisherSymbolExpansions F θ g dc A) :
    ((∃ j ≤ F.J, ∃ y : Freq d, ‖y‖ = 1 ∧ dc j y ≠ 0) → fisherInfoJet F θ g D = ⊤) ∧
      ((∀ j ≤ F.J, ∀ y : Freq d, ‖y‖ = 1 → dc j y = 0) →
        ∃ CD : ℝ≥0, fisherInfoJet F θ g D ≤ CD * ∫⁻ ω, ENNReal.ofReal ((g ω / F.f θ ω) ^ 2) ∧
          ∫⁻ ω, ENNReal.ofReal ((g ω / F.f θ ω) ^ 2) < ⊤) := by
  refine ⟨fun hjet => ?_, fun hzero => fisher_finite F hA hB hfm hgm hg hexp hzero hD⟩
  obtain ⟨A, a, hAd, hAc, hA0, ha, ⟨T⟩, hsym⟩ := frame
  exact (fisher_infinite F hA hB hfe (JetFamily.fisherRegular_of hA hfm hgm hg) hge hexp hdc hjet hAd hAc
    hA0 ha T hsym).2

end Microergodic

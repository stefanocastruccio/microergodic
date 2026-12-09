import Mathlib
import Microergodic.Theorem2.FisherInformation

/-!
# Theorem `thm:fisher`(b) with the paper's quantifier order: `C_D` depends only on `D` (and `f_θ`)
(paper: Theorem `thm:fisher`(b): "`𝓘_∞(θ)[Δ] ≤ C_D ∫ s_Δ² dω < ∞`, where `C_D` depends only on `D`
(and `f_θ`)"; proof of Theorem `thm:fisher`(b))

`thm_fisher_paper` states part (b) as `∃ C_D` *after* the direction (i.e. after `g = ∂_Δ f_θ` and `dc`). Here the
constant is chosen first, for fixed `θ` and bounded `D`, and the bound holds for **every** direction satisfying the
hypotheses of part (b) (`∂_Δ M_d(θ) = 0`, ...).

* `fisher_finite_uniform`: `∃ C_D, ∀ g dc, (hyps of (b)) → 𝓘_∞(θ)[Δ] ≤ C_D ∫ s_Δ² ∧ ∫ s_Δ² < ∞` (from (B1)).
* `thm_fisher_paper_uniform`: the same under the paper's Assumption `ass:B` bundled, with all hypotheses of
  `thm_fisher_paper` part (b).
-/

namespace Microergodic

open GaussianLean MeasureTheory Metric
open scoped ENNReal NNReal

set_option linter.unusedSectionVars false

variable {d : ℕ} {Θ : Type*} {F : JetFamily Θ d}

/-- **Theorem `thm:fisher`(b), uniform constant.** For fixed `θ` and bounded `D` there is `C_D` (depending only on
`D` and `f_θ`) such that for every direction with `g = ∂_Δ f_θ` measurable, `|g| ≤ K f_θ`, and expansion with
vanishing derivative jet `∂_Δ M_d(θ) = 0`: `𝓘_∞(θ)[Δ] ≤ C_D ∫ s_Δ² dω < ∞`. -/
theorem fisher_finite_uniform (hA : F.AssumptionA) (hB : F.AssumptionB1) {θ : Θ} (hfm : Measurable (F.f θ))
    {D : Set (Freq d)} (hD : Bornology.IsBounded D) :
    ∃ CD : ℝ≥0, ∀ {g : Freq d → ℝ}, Measurable g → ∀ {Ks : ℝ}, (∀ ω, |g ω| ≤ Ks * F.f θ ω) →
      ∀ {dc : ℕ → Freq d → ℝ}, F.IsExpansion g dc →
        (∀ j ≤ F.J, ∀ y : Freq d, ‖y‖ = 1 → dc j y = 0) →
        fisherInfoJet F θ g D ≤ CD * ∫⁻ ω, ENNReal.ofReal ((g ω / F.f θ ω) ^ 2) ∧
          ∫⁻ ω, ENNReal.ofReal ((g ω / F.f θ ω) ^ 2) < ⊤ := by
  have : IsFiniteMeasure (spectralMeasure volume (F.f θ)) :=
    isFiniteMeasure_spectralMeasure volume (JetFamily.fi_integrable_f hA hfm)
  obtain ⟨c, C, hc, hlow, hup⟩ := hA.fiBounds θ
  obtain ⟨CD, -, hb⟩ := fisherInfo_le_of_bounded hc hlow hup hfm hD
  refine ⟨CD.toNNReal, fun {g} hgm {Ks} hg {dc} hexp hzero => ⟨?_,
    JetFamily.lintegral_sDelta_sq_lt_top hA hB θ hg hexp hzero⟩⟩
  have hreg := JetFamily.fisherRegular_of hA hfm hgm hg
  rw [fisherInfoJet_eq_fisherInfo F hreg D]
  exact hb hreg.aesm hreg.bound

/-- **Theorem `thm:fisher`(b) under the paper's hypotheses, with the paper's quantifier order.** Under Assumption
`ass:A`, the paper's Assumption `ass:B`, `f_θ` even and measurable, and `D` bounded open, there is `C_D` such that
for every direction `Δ` — given through `g = ∂_Δ f_θ` and `dc_j = ∂_Δ c_j(θ, ·)` — with `g` measurable and even,
`|g| ≤ K f_θ`, the expansion of `g` with `C²` coefficients `dc`, and `∂_Δ M_d(θ) = 0`:
`𝓘_∞(θ)[Δ] ≤ C_D ∫ s_Δ² dω < ∞`. -/
theorem thm_fisher_paper_uniform (hA : F.AssumptionA) (hB : F.AssumptionB_paper) {θ : Θ}
    (_hfe : ∀ ω, F.f θ (-ω) = F.f θ ω) (hfm : Measurable (F.f θ))
    {D : Set (Freq d)} (hD : Bornology.IsBounded D) (_hDo : IsOpen D) :
    ∃ CD : ℝ≥0, ∀ {g : Freq d → ℝ}, Measurable g → (∀ ω, g (-ω) = g ω) → ∀ {Ks : ℝ},
      (∀ ω, |g ω| ≤ Ks * F.f θ ω) → ∀ {dc : ℕ → Freq d → ℝ}, F.IsExpansion g dc → CoeffFamilyC2 F.J dc →
        (∀ j ≤ F.J, ∀ y : Freq d, ‖y‖ = 1 → dc j y = 0) →
        fisherInfoJet F θ g D ≤ CD * ∫⁻ ω, ENNReal.ofReal ((g ω / F.f θ ω) ^ 2) ∧
          ∫⁻ ω, ENNReal.ofReal ((g ω / F.f θ ω) ^ 2) < ⊤ := by
  obtain ⟨CD, h⟩ := fisher_finite_uniform hA hB.toB1 hfm hD
  exact ⟨CD, fun hgm _ _ hg _ hexp _ hzero => h hgm hg hexp hzero⟩

end Microergodic

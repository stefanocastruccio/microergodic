import Mathlib
import Microergodic.Theorem2.UniformConstant
import GaussianLean.FisherInformation.L2OperatorForm

/-!
# Theorem `thm:fisher` in the paper's `L²(D)` operator form
(paper: Section `sec:fisher`, definition of `𝓘_∞(θ)[Δ] = ½ ‖𝒞_θ^{-1/2}(∂_Δ𝒞_θ)𝒞_θ^{-1/2}‖²_HS` with
`𝒞_θ`, `∂_Δ𝒞_θ` the operators on `L²(D)` with kernels `∫ e^{iω·(t-s)} f_θ(ω) dω`, `∫ e^{iω·(t-s)} ∂_Δ f_θ(ω) dω`, and
`𝒜 = 𝒞_θ^{-1/2}(∂_Δ𝒞_θ)𝒞_θ^{-1/2}` defined by `⟨𝒜 𝒞_θ^{1/2}ψ, 𝒞_θ^{1/2}ψ'⟩ = ⟨(∂_Δ𝒞_θ)ψ, ψ'⟩`; Theorem `thm:fisher`)

`fisherInfoJet F θ g D` (`Microergodic/Theorem2/FisherJet.lean`) defines `𝓘_∞` on the spectral space (isometric to the Gaussian space `H(D)`).
Here Theorem `thm:fisher` is restated for **every** `L²(D)` whitening `(H, J, 𝒜)` (`GaussianLean.IsL2Whitening`):
`J : L²(D) → H` linear with dense range and `⟪Jψ, Jψ'⟫ = ⟨𝒞_θψ, ψ'⟩` (the paper's `𝒞_θ^{1/2}` onto the closure of its
range), `𝒜` bounded on `H` with `⟪𝒜 Jψ, Jψ'⟫ = ⟨(∂_Δ𝒞_θ)ψ, ψ'⟩`, and `𝓘_∞ = ½ ‖𝒜‖²_HS`; one such whitening exists.

* `fisherInfoJet_eq_of_isL2Whitening`: `½ ‖𝒜‖²_HS = fisherInfoJet F θ g D` (`GaussianLean.fisherInfo_eq_of_isL2Whitening`).
* `exists_isL2Whitening`: existence (`H` the spectral space, `J ψ = ψ̂`, `𝒜 = fisherOp`).
* `thm_fisher_L2`: Theorem `thm:fisher` (a) and (b), under the hypotheses of `thm_fisher_paper`, for `½ ‖𝒜‖²_HS`.
* `thm_fisher_L2_uniform`: part (b) with `C_D` chosen before the direction (as `thm_fisher_paper_uniform`).
-/

namespace Microergodic

open GaussianLean MeasureTheory Metric
open scoped ENNReal NNReal InnerProductSpace

set_option linter.unusedSectionVars false

universe u

variable {d : ℕ} {Θ : Type*} {F : JetFamily Θ d}

/-- **`𝓘_∞` in the paper's `L²(D)` form equals `fisherInfoJet`.** -/
theorem fisherInfoJet_eq_of_isL2Whitening {θ : Θ} {g : Freq d → ℝ} (hreg : F.FisherRegular θ g)
    {D : Set (Freq d)} (hD : Bornology.IsBounded D) (hDo : IsOpen D) {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {J : Lp ℝ 2 (volume.restrict D) →ₗ[ℝ] H} {A : H →L[ℝ] H}
    (hw : IsL2Whitening volume D volume (F.f θ) g J A) : 2⁻¹ * hsNormSq A = fisherInfoJet F θ g D := by
  have := hreg.isFiniteMeasure
  have : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.2 hD.measure_lt_top.ne
  rw [fisherInfoJet_eq_fisherInfo F hreg D]
  exact fisherInfo_eq_of_isL2Whitening volume hreg.1 hreg.2.2.2.1 hreg.aesm hreg.bound volume D hDo hw

/-- An `L²(D)` whitening of `(𝒞_θ, ∂_Δ𝒞_θ)` exists (`J ψ = ψ̂` into the spectral space, `𝒜 = fisherOp`). -/
theorem exists_isL2Whitening {θ : Θ} {g : Freq d → ℝ} (hreg : F.FisherRegular θ g) {D : Set (Freq d)}
    (hD : Bornology.IsBounded D) (hDo : IsOpen D) :
    ∃ (S : Submodule ℝ (Lp ℂ 2 (spectralMeasure volume (F.f θ)))) (J : Lp ℝ 2 (volume.restrict D) →ₗ[ℝ] S)
      (A : S →L[ℝ] S), IsL2Whitening volume D volume (F.f θ) g J A := by
  have := hreg.isFiniteMeasure
  have : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.2 hD.measure_lt_top.ne
  exact ⟨_, _, _, isL2Whitening_ftL2DS volume hreg.1 hreg.2.2.2.1 hreg.aesm hreg.bound volume D hDo⟩

/-- **Theorem `thm:fisher` in the paper's `L²(D)` form.** Under the hypotheses of `thm_fisher_paper` (Assumption
`ass:A`, Assumption `ass:B`, `f_θ` even measurable, `g = ∂_Δ f_θ` even measurable with `|g| ≤ K f_θ` and the
expansion with `C²` coefficients `dc_j = ∂_Δ c_j(θ, ·)`, `D` bounded open), an `L²(D)` whitening `(H, J, 𝒜)` of
`(𝒞_θ, ∂_Δ𝒞_θ)` exists, and for every one, with `𝓘_∞(θ)[Δ] = ½ ‖𝒜‖²_HS`:
(a) if `∂_Δ M_d(θ) ≠ 0` and `D ≠ ∅`, `𝓘_∞(θ)[Δ] = ∞`; (b) if `∂_Δ M_d(θ) = 0`, `𝓘_∞(θ)[Δ] ≤ C_D ∫ s_Δ² < ∞`. -/
theorem thm_fisher_L2 (hA : F.AssumptionA) (hB : F.AssumptionB_paper) {θ : Θ}
    (hfe : ∀ ω, F.f θ (-ω) = F.f θ ω) (hfm : Measurable (F.f θ)) {g : Freq d → ℝ} (hgm : Measurable g)
    (hge : ∀ ω, g (-ω) = g ω) {Ks : ℝ} (hg : ∀ ω, |g ω| ≤ Ks * F.f θ ω) {dc : ℕ → Freq d → ℝ}
    (hexp : F.IsExpansion g dc) (hdc : CoeffFamilyC2 F.J dc)
    {D : Set (Freq d)} (hD : Bornology.IsBounded D) (hDo : IsOpen D) :
    (∃ (S : Submodule ℝ (Lp ℂ 2 (spectralMeasure volume (F.f θ)))) (J : Lp ℝ 2 (volume.restrict D) →ₗ[ℝ] S)
      (A : S →L[ℝ] S), IsL2Whitening volume D volume (F.f θ) g J A) ∧
    ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      (J : Lp ℝ 2 (volume.restrict D) →ₗ[ℝ] H) (A : H →L[ℝ] H), IsL2Whitening volume D volume (F.f θ) g J A →
      ((∃ j ≤ F.J, ∃ y : Freq d, ‖y‖ = 1 ∧ dc j y ≠ 0) → D.Nonempty → 2⁻¹ * hsNormSq A = ⊤) ∧
      ((∀ j ≤ F.J, ∀ y : Freq d, ‖y‖ = 1 → dc j y = 0) →
        ∃ CD : ℝ≥0, 2⁻¹ * hsNormSq A ≤ CD * ∫⁻ ω, ENNReal.ofReal ((g ω / F.f θ ω) ^ 2) ∧
          ∫⁻ ω, ENNReal.ofReal ((g ω / F.f θ ω) ^ 2) < ⊤) := by
  have hreg := JetFamily.fisherRegular_of hA hfm hgm hg
  refine ⟨exists_isL2Whitening hreg hD hDo, fun J A hw => ?_⟩
  rw [fisherInfoJet_eq_of_isL2Whitening hreg hD hDo hw]
  exact thm_fisher_paper hA hB hfe hfm hgm hge hg hexp hdc hD hDo

/-- **Theorem `thm:fisher`(b) in the paper's `L²(D)` form, with the paper's quantifier order**: for fixed `θ` and
bounded open `D` there is `C_D` such that for every direction satisfying the hypotheses of part (b) and every
`L²(D)` whitening `(H, J, 𝒜)` of `(𝒞_θ, ∂_Δ𝒞_θ)`: `½ ‖𝒜‖²_HS ≤ C_D ∫ s_Δ² < ∞`. -/
theorem thm_fisher_L2_uniform (hA : F.AssumptionA) (hB : F.AssumptionB_paper) {θ : Θ}
    (hfe : ∀ ω, F.f θ (-ω) = F.f θ ω) (hfm : Measurable (F.f θ))
    {D : Set (Freq d)} (hD : Bornology.IsBounded D) (hDo : IsOpen D) :
    ∃ CD : ℝ≥0, ∀ {g : Freq d → ℝ}, Measurable g → (∀ ω, g (-ω) = g ω) → ∀ {Ks : ℝ},
      (∀ ω, |g ω| ≤ Ks * F.f θ ω) → ∀ {dc : ℕ → Freq d → ℝ}, F.IsExpansion g dc → CoeffFamilyC2 F.J dc →
        (∀ j ≤ F.J, ∀ y : Freq d, ‖y‖ = 1 → dc j y = 0) →
        ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
          (J : Lp ℝ 2 (volume.restrict D) →ₗ[ℝ] H) (A : H →L[ℝ] H), IsL2Whitening volume D volume (F.f θ) g J A →
        2⁻¹ * hsNormSq A ≤ CD * ∫⁻ ω, ENNReal.ofReal ((g ω / F.f θ ω) ^ 2) ∧
          ∫⁻ ω, ENNReal.ofReal ((g ω / F.f θ ω) ^ 2) < ⊤ := by
  obtain ⟨CD, h⟩ := thm_fisher_paper_uniform hA hB hfe hfm hD hDo
  refine ⟨CD, fun {g} hgm hge {Ks} hg {dc} hexp hdc hzero {H} _ _ _ J A hw => ?_⟩
  rw [fisherInfoJet_eq_of_isL2Whitening (JetFamily.fisherRegular_of hA hfm hgm hg) hD hDo hw]
  exact h hgm hge hg hexp hdc hzero

end Microergodic

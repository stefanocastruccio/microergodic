import Mathlib
import Microergodic.Theorem1.JetDichotomy
import Microergodic.Theorem2.SymbolBounds

/-!
# Theorem `thm:fisher` from the paper's hypotheses: `C²` coefficients of `∂_Δ f` give the symbol bounds
(paper: the paper: "`∂_Δ c_j(θ,·) ∈ C²(S^{d-1})`")

* `CoeffFamilyC2 J dc`: `ω ↦ dc_j(ω/|ω|)` is `C²` on `{ω ≠ 0}` for `j ≤ J` (same convention as `JetFamily.CoeffC2`).
* `fisherCutoffSymbolBounds_of_C2`: `CoeffFamilyC2 F.J dc → F.FisherCutoffSymbolBounds dc`.
* `thm_fisher_complete`, `thm_fisher_complete_iff`: Theorem `thm:fisher` under Assumption `ass:A`, (B1), `C²`
  coefficients of `f_θ` and of `∂_Δ f_θ`, evenness and measurability of `f_θ` and `∂_Δ f_θ`, `|∂_Δ f_θ| ≤ K f_θ`,
  the expansion of `∂_Δ f_θ` with remainder `O(|ω|^{-2β-γ_{J+1}})`, `D` bounded open (nonempty for part (a)).
  Continuity of the `∂_Δ c_j` on the sphere is derived from `C²`.
-/

namespace Microergodic

open GaussianLean MeasureTheory Metric
open scoped ENNReal NNReal

set_option linter.unusedSectionVars false

variable {d : ℕ} {Θ : Type*}

/-- **`C²` coefficients on the sphere** for a coefficient family `dc_0, …, dc_J`: `ω ↦ dc_j(ω/|ω|)` is `C²` on
`ℝ^d ∖ {0}` (equivalent to `dc_j ∈ C²(S^{d-1})`, see `JetFamily.CoeffC2`). -/
def CoeffFamilyC2 (J : ℕ) (dc : ℕ → Freq d → ℝ) : Prop :=
  ∀ j ≤ J, ContDiffOn ℝ 2 (fun ω => dc j (dir ω)) (puncture (Freq d))

lemma CoeffFamilyC2.continuousOn {J : ℕ} {dc : ℕ → Freq d → ℝ} (h : CoeffFamilyC2 J dc) {j : ℕ} (hj : j ≤ J) :
    ContinuousOn (dc j) (sphere 0 1) := by
  refine ((h j hj).continuousOn.mono sphere_subset_puncture).congr fun y hy => ?_
  have : ‖y‖ = 1 := by simpa using hy
  simp only [dir_of_norm_one this]

/-- **Symbol bounds of the cut-off derivative jet terms from `C²` coefficients.** -/
theorem fisherCutoffSymbolBounds_of_C2 {F : JetFamily Θ d} (hA : F.AssumptionA) (hE : F.Exponents)
    {dc : ℕ → Freq d → ℝ} (hdc : CoeffFamilyC2 F.J dc) : F.FisherCutoffSymbolBounds dc := by
  refine ⟨fun j => cutoffTerm (fun ω => dc j (dir ω)) (2 * F.β + F.γ j), fun j hj => ?_⟩
  have ha : 0 ≤ 2 * F.β + F.γ j := by
    have h1 := hA.beta_gt
    have h2 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    have h3 := hE.gamma_nonneg j (by omega)
    linarith
  obtain ⟨h1, -, h3⟩ := symbolBounds_cutoffTerm (g := fun ω : Freq d => dc j (dir ω))
    (fun t ht x => by simp only [dir_smul ht]) (hdc j hj) ha
  refine ⟨h1, fun ω hω => ?_⟩
  show cutoffTerm _ _ ω = _
  rw [h3 ω (by linarith), show -2 * F.β - F.γ j = -(2 * F.β + F.γ j) by ring]

variable {F : JetFamily Θ d}

/-- **Theorem `thm:fisher` (Fisher information along the jet), complete form.** Under Assumption `ass:A`, (B1),
`C²` coefficients of `f` (`CoeffC2`) and of `g = ∂_Δ f_θ` (`CoeffFamilyC2`), `f_θ`, `g` even and measurable,
`|g| ≤ K f_θ`, and the expansion of `g` with remainder `O(|ω|^{-2β-γ_{J+1}})`, for `D` bounded open:
(a) if `∂_Δ M_d(θ) ≠ 0` and `D ≠ ∅` then `𝓘_∞(θ)[Δ] = ∞`; (b) if `∂_Δ M_d(θ) = 0` then
`𝓘_∞(θ)[Δ] ≤ C_D ∫ s_Δ² < ∞`. -/
theorem thm_fisher_complete (hA : F.AssumptionA) (hB : F.AssumptionB1) (hC : F.CoeffC2) {θ : Θ}
    (hfe : ∀ ω, F.f θ (-ω) = F.f θ ω) (hfm : Measurable (F.f θ)) {g : Freq d → ℝ} (hgm : Measurable g)
    (hge : ∀ ω, g (-ω) = g ω) {Ks : ℝ} (hg : ∀ ω, |g ω| ≤ Ks * F.f θ ω) {dc : ℕ → Freq d → ℝ}
    (hexp : F.IsExpansion g dc) (hdc : CoeffFamilyC2 F.J dc)
    {D : Set (Freq d)} (hD : Bornology.IsBounded D) (hDo : IsOpen D) :
    ((∃ j ≤ F.J, ∃ y : Freq d, ‖y‖ = 1 ∧ dc j y ≠ 0) → D.Nonempty → fisherInfoJet F θ g D = ⊤) ∧
      ((∀ j ≤ F.J, ∀ y : Freq d, ‖y‖ = 1 → dc j y = 0) →
        ∃ CD : ℝ≥0, fisherInfoJet F θ g D ≤ CD * ∫⁻ ω, ENNReal.ofReal ((g ω / F.f θ ω) ^ 2) ∧
          ∫⁻ ω, ENNReal.ofReal ((g ω / F.f θ ω) ^ 2) < ⊤) := by
  have h := thm_fisher_of_symbols F hA hB hfe hfm hgm hge hg hexp (fun _ hj => hdc.continuousOn hj) hD hDo
  exact ⟨fun hjet hne => h.1 hjet hne (cutoffSymbolBounds_of_coeffC2 hA hB.exponents hC)
    (fisherCutoffSymbolBounds_of_C2 hA hB.exponents hdc), h.2⟩

/-- **`𝓘_∞(θ)[Δ] = ∞` exactly along the jet**, complete form (`D` bounded open nonempty). -/
theorem thm_fisher_complete_iff (hA : F.AssumptionA) (hB : F.AssumptionB1) (hC : F.CoeffC2) {θ : Θ}
    (hfe : ∀ ω, F.f θ (-ω) = F.f θ ω) (hfm : Measurable (F.f θ)) {g : Freq d → ℝ} (hgm : Measurable g)
    (hge : ∀ ω, g (-ω) = g ω) {Ks : ℝ} (hg : ∀ ω, |g ω| ≤ Ks * F.f θ ω) {dc : ℕ → Freq d → ℝ}
    (hexp : F.IsExpansion g dc) (hdc : CoeffFamilyC2 F.J dc)
    {D : Set (Freq d)} (hD : Bornology.IsBounded D) (hDo : IsOpen D) (hne : D.Nonempty) :
    fisherInfoJet F θ g D = ⊤ ↔ ∃ j ≤ F.J, ∃ y : Freq d, ‖y‖ = 1 ∧ dc j y ≠ 0 :=
  thm_fisher_of_symbols_iff F hA hB hfe hfm hgm hge hg hexp (fun _ hj => hdc.continuousOn hj) hD hDo hne
    (cutoffSymbolBounds_of_coeffC2 hA hB.exponents hC) (fisherCutoffSymbolBounds_of_C2 hA hB.exponents hdc)

/-- `thm_fisher_complete` with the paper's Assumption `ass:B` bundled. -/
theorem thm_fisher_paper (hA : F.AssumptionA) (hB : F.AssumptionB_paper) {θ : Θ}
    (hfe : ∀ ω, F.f θ (-ω) = F.f θ ω) (hfm : Measurable (F.f θ)) {g : Freq d → ℝ} (hgm : Measurable g)
    (hge : ∀ ω, g (-ω) = g ω) {Ks : ℝ} (hg : ∀ ω, |g ω| ≤ Ks * F.f θ ω) {dc : ℕ → Freq d → ℝ}
    (hexp : F.IsExpansion g dc) (hdc : CoeffFamilyC2 F.J dc)
    {D : Set (Freq d)} (hD : Bornology.IsBounded D) (hDo : IsOpen D) :
    ((∃ j ≤ F.J, ∃ y : Freq d, ‖y‖ = 1 ∧ dc j y ≠ 0) → D.Nonempty → fisherInfoJet F θ g D = ⊤) ∧
      ((∀ j ≤ F.J, ∀ y : Freq d, ‖y‖ = 1 → dc j y = 0) →
        ∃ CD : ℝ≥0, fisherInfoJet F θ g D ≤ CD * ∫⁻ ω, ENNReal.ofReal ((g ω / F.f θ ω) ^ 2) ∧
          ∫⁻ ω, ENNReal.ofReal ((g ω / F.f θ ω) ^ 2) < ⊤) :=
  thm_fisher_complete hA hB.toB1 hB.coeff_C2 hfe hfm hgm hge hg hexp hdc hD hDo

end Microergodic

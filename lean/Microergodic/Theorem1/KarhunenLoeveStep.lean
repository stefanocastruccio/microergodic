import Mathlib
import GaussianLean.KarhunenLoeve.Singular
import Microergodic.Theorem1.ComparisonOperatorInstance

/-!
# Hypotheses H1–H3 of `ClassicalFacts` for the genuine field

For a jet family `F` under Assumption `ass:A` with measurable densities, the laws `P = fieldLawOfDensity F.f`
(genuine stationary Gaussian fields with spectral measures `μ_θ = f_θ dω`, `Microergodic/Theorem1/FieldRestriction.lean`), the genuine
`ft = ftL2` and `hsSq = hsSqGenuine F` (`‖𝒯 - I‖²_HS` on the spectral space of `L²(U)`, `Microergodic/Theorem1/ComparisonOperatorInstance.lean`):

* `spectralMeasure_le_smul_of_assumptionA`: Assumption `ass:A` makes `μ_θ, μ_θ'` comparable;
* `gaussOp_eq_covOp`: the Feldman–Hájek operator `gaussOp` on `H_θ(U)` is the relative covariance
  operator `covOp` (`GaussianLean/KarhunenLoeve/CovOperator.lean`): both satisfy `⟪𝒯 Y(s), Y(t)⟫ = E_{θ'}[Y(s) Y(t)]`;
* `hsSqGenuine_eq_covHS`: hence `hsSqGenuine F θ θ' U = ‖covOp - I‖²_HS`;
* `fh_dichotomy_genuine`, `fh_equiv_genuine`, `fh_hs_genuine`: the fields `fh_dichotomy` (H1), `fh_equiv` (H2) and
  `fh_hs` (H3) of `ClassicalFacts F P ftL2 (hsSqGenuine F)`, **proved** (for every `U`, not only bounded open ones);
* `classicalFacts_genuine`: `ClassicalFacts` from the two remaining fields `hs_le` (H4) and `tapered_cosines` (H5);
-/

namespace Microergodic

open GaussianLean MeasureTheory Bornology
open scoped ENNReal NNReal InnerProductSpace

set_option linter.unusedSectionVars false

variable {d : ℕ} {Θ : Type*} (F : JetFamily Θ d)

/-- Assumption `ass:A` gives `f_θ' ≤ C f_θ`, hence `μ_θ' ≤ C μ_θ`. -/
theorem spectralMeasure_le_smul_of_assumptionA (hA : F.AssumptionA) (θ θ' : Θ) :
    ∃ C : ℝ≥0, spectralMeasure volume (F.f θ') ≤ C • spectralMeasure volume (F.f θ) := by
  obtain ⟨c₁, C₁, hc₁, hC₁, hb₁⟩ := hA.bounds θ
  obtain ⟨c₂, C₂, hc₂, hC₂, hb₂⟩ := hA.bounds θ'
  refine ⟨(C₂ / c₁).toNNReal, spectralMeasure_le_smul volume fun ω => ?_⟩
  have hp : 0 < (1 + ‖ω‖) ^ (-2 * F.β) := Real.rpow_pos_of_pos (by positivity) _
  rw [Real.coe_toNNReal _ (by positivity)]
  calc F.f θ' ω ≤ C₂ * (1 + ‖ω‖) ^ (-2 * F.β) := (hb₂ ω).2
    _ = C₂ / c₁ * (c₁ * (1 + ‖ω‖) ^ (-2 * F.β)) := by field_simp
    _ ≤ C₂ / c₁ * F.f θ ω := mul_le_mul_of_nonneg_left (hb₁ ω).1 (by positivity)

lemma nonneg_of_assumptionA (hA : F.AssumptionA) (θ : Θ) (ω : Freq d) : 0 ≤ F.f θ ω := by
  obtain ⟨c, C, hc, hC, hb⟩ := hA.bounds θ
  exact le_trans (by have := Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < 1 + ‖ω‖) (-2 * F.β); positivity)
    (hb ω).1

/-- **The reduction's Feldman–Hájek operator is the relative covariance operator.** -/
theorem gaussOp_eq_covOp (hA : F.AssumptionA) (hmeas : ∀ θ, Measurable (F.f θ)) {θ θ' : Θ}
    (h : F.Regular θ θ') (U : Set (Freq d)) {C C' : ℝ≥0}
    [IsFiniteMeasure (spectralMeasure volume (F.f θ))] [IsFiniteMeasure (spectralMeasure volume (F.f θ'))]
    (h₁ : spectralMeasure volume (F.f θ') ≤ C • spectralMeasure volume (F.f θ))
    (h₂ : spectralMeasure volume (F.f θ) ≤ C' • spectralMeasure volume (F.f θ')) :
    gaussOp (spectralMeasure volume (F.f θ)) h.aesm h.bound U = covOp h₁ h₂ U := by
  refine eq_covOp_of_inner h₁ h₂ U _ fun s hs t ht => ?_
  exact inner_gaussOp_fieldL2_density volume h.1 h.2.2.2.1 h.aesm h.bound U
    (integrable_of_assumptionA F hA (fun θ => (hmeas θ).aestronglyMeasurable) θ')
    (nonneg_of_assumptionA F hA θ') hs ht

/-- **`hsSqGenuine = ‖covOp - I‖²_HS`.** -/
theorem hsSqGenuine_eq_covHS (hA : F.AssumptionA) (hmeas : ∀ θ, Measurable (F.f θ)) (θ θ' : Θ)
    (U : Set (Freq d)) {C C' : ℝ≥0}
    [IsFiniteMeasure (spectralMeasure volume (F.f θ))] [IsFiniteMeasure (spectralMeasure volume (F.f θ'))]
    (h₁ : spectralMeasure volume (F.f θ') ≤ C • spectralMeasure volume (F.f θ))
    (h₂ : spectralMeasure volume (F.f θ) ≤ C' • spectralMeasure volume (F.f θ')) :
    hsSqGenuine F θ θ' U = covHS h₁ h₂ U := by
  have h := JetFamily.regular_of_assumptionA hA hmeas θ θ'
  rw [hsSqGenuine_eq_gaussOp F h, gaussOp_eq_covOp F hA hmeas h U h₁ h₂]
  rfl

/-- **H1–H3 for the genuine field, packaged**: for all `θ, θ', U`, the restricted laws are equivalent or mutually
singular, equivalent iff `hsSq < ∞`, singular iff `hsSq = ∞`. -/
theorem fh_genuine (hA : F.AssumptionA) (hmeas : ∀ θ, Measurable (F.f θ)) (hint : ∀ θ, Integrable (F.f θ))
    (θ θ' : Θ) (U : Set (Freq d)) :
    (LawEquiv (fieldLawOfDensity F.f hint) θ θ' U ∨ LawSingular (fieldLawOfDensity F.f hint) θ θ' U) ∧
    (LawEquiv (fieldLawOfDensity F.f hint) θ θ' U ↔ hsSqGenuine F θ θ' U < ⊤) ∧
    (LawSingular (fieldLawOfDensity F.f hint) θ θ' U ↔ ¬ hsSqGenuine F θ θ' U < ⊤) := by
  have := isFiniteMeasure_spectralMeasure volume (hint θ)
  have := isFiniteMeasure_spectralMeasure volume (hint θ')
  obtain ⟨C, h₁⟩ := spectralMeasure_le_smul_of_assumptionA F hA θ θ'
  obtain ⟨C', h₂⟩ := spectralMeasure_le_smul_of_assumptionA F hA θ' θ
  rw [hsSqGenuine_eq_covHS F hA hmeas θ θ' U h₁ h₂]
  obtain ⟨d1, d2, d3⟩ := fieldLaw_trim_dichotomy_full h₁ h₂ U
  have e1 : LawEquiv (fieldLawOfDensity F.f hint) θ θ' U ↔
      ((gaussianField (spectralMeasure volume (F.f θ'))).trim (sigmaU_le U) ≪
          (gaussianField (spectralMeasure volume (F.f θ))).trim (sigmaU_le U) ∧
        (gaussianField (spectralMeasure volume (F.f θ))).trim (sigmaU_le U) ≪
          (gaussianField (spectralMeasure volume (F.f θ'))).trim (sigmaU_le U)) := And.comm
  have e2 : LawSingular (fieldLawOfDensity F.f hint) θ θ' U ↔
      (gaussianField (spectralMeasure volume (F.f θ'))).trim (sigmaU_le U) ⟂ₘ
        (gaussianField (spectralMeasure volume (F.f θ))).trim (sigmaU_le U) :=
    ⟨fun h => h.symm, fun h => h.symm⟩
  refine ⟨?_, e1.trans d2, e2.trans d3⟩
  rcases d1 with h | h
  · exact Or.inl (e1.2 h)
  · exact Or.inr (e2.2 h)

/-- **H1 (`fh_dichotomy`) for the genuine field.** -/
theorem fh_dichotomy_genuine (hA : F.AssumptionA) (hmeas : ∀ θ, Measurable (F.f θ))
    (hint : ∀ θ, Integrable (F.f θ)) :
    ∀ θ θ' U, IsOpen U → IsBounded U →
      LawEquiv (fieldLawOfDensity F.f hint) θ θ' U ∨ LawSingular (fieldLawOfDensity F.f hint) θ θ' U :=
  fun θ θ' U _ _ => (fh_genuine F hA hmeas hint θ θ' U).1

/-- **H2 (`fh_equiv`) for the genuine field** (condition (i) is not even needed: it follows from `ass:A`). -/
theorem fh_equiv_genuine (hA : F.AssumptionA) (hmeas : ∀ θ, Measurable (F.f θ))
    (hint : ∀ θ, Integrable (F.f θ)) :
    ∀ θ θ' U, IsOpen U → IsBounded U → NormEquiv (F.f θ) (F.f θ') (ftL2 U) →
      hsSqGenuine F θ θ' U < ⊤ → LawEquiv (fieldLawOfDensity F.f hint) θ θ' U :=
  fun θ θ' U _ _ _ h => (fh_genuine F hA hmeas hint θ θ' U).2.1.2 h

/-- **H3 (`fh_hs`) for the genuine field.** -/
theorem fh_hs_genuine (hA : F.AssumptionA) (hmeas : ∀ θ, Measurable (F.f θ))
    (hint : ∀ θ, Integrable (F.f θ)) :
    ∀ θ θ' U, IsOpen U → IsBounded U → LawEquiv (fieldLawOfDensity F.f hint) θ θ' U →
      hsSqGenuine F θ θ' U < ⊤ :=
  fun θ θ' U _ _ h => (fh_genuine F hA hmeas hint θ θ' U).2.1.1 h

/-- **`ClassicalFacts` for the genuine field from H4 and H5 alone.** -/
theorem classicalFacts_genuine (hA : F.AssumptionA) (hmeas : ∀ θ, Measurable (F.f θ))
    (hint : ∀ θ, Integrable (F.f θ))
    (hs_le : ∀ θ θ' U, IsOpen U → IsBounded U →
      ∃ C : ℝ≥0, hsSqGenuine F θ θ' U ≤ C * ∫⁻ ω, ENNReal.ofReal ((F.f θ' ω / F.f θ ω - 1) ^ 2))
    (tapered_cosines : ∀ θ θ' U, IsOpen U → IsBounded U → U.Nonempty →
      ∃ a : ℝ, 0 < a ∧ ∃ K₀ : ℝ, ∃ B : ℝ≥0, ∃ t : (Fin d → ℤ) → ℝ,
        (∀ s : Finset (Fin d → ℤ), (∀ m ∈ s, LexPos m ∧ K₀ ≤ ‖latticePt d a m‖) →
          ∑ m ∈ s, ENNReal.ofReal (t m ^ 2) ≤ B * hsSqGenuine F θ θ' U) ∧
        (∀ j ≤ F.J, (∀ i < j, ∀ y : Freq d, ‖y‖ = 1 → F.c θ i y = F.c θ' i y) →
          (∃ y : Freq d, ‖y‖ = 1 ∧ F.c θ j y ≠ F.c θ' j y) →
          ∃ C δ' K₁ : ℝ, 0 < δ' ∧ ∀ m : Fin d → ℤ, LexPos m → K₁ ≤ ‖latticePt d a m‖ →
            |t m - (F.c θ' j (dir (latticePt d a m)) - F.c θ j (dir (latticePt d a m))) /
                F.c θ 0 (dir (latticePt d a m)) * ‖latticePt d a m‖ ^ (-F.γ j)|
              ≤ C * ‖latticePt d a m‖ ^ (-F.γ j - δ'))) :
    ClassicalFacts F (fieldLawOfDensity F.f hint) ftL2 (hsSqGenuine F) where
  fh_dichotomy := fh_dichotomy_genuine F hA hmeas hint
  fh_equiv := fh_equiv_genuine F hA hmeas hint
  fh_hs := fh_hs_genuine F hA hmeas hint
  hs_le := hs_le
  tapered_cosines := tapered_cosines

end Microergodic

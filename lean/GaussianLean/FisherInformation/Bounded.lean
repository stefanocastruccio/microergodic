import Mathlib
import GaussianLean.FisherInformation.HSBound
import GaussianLean.FisherInformation.Window

/-!
# Fisher information of path observations VI: the Hilbert–Schmidt bounds on a bounded set
(paper: proof of Theorem `thm:fisher`(b), items 1–3, and its use with `r = f'/f - 1` in the
equivalence half of Theorem `thm:dichotomy`)

Combining `GaussianLean/FisherInformation/HSBound.lean` with the reproducing window of `GaussianLean/FisherInformation/Window.lean`: for `f` elliptic (Assumption `ass:A`) and
`U` bounded there is `C_U` with
* `fisherInfo_le_of_bounded`: **`𝓘_∞ = ½‖𝒜‖²_HS ≤ C_U ∫ s² dω`** (Theorem `thm:fisher`(b), the bound);
* `hsNormSq_compOp_sub_one_le_of_bounded`: **`‖𝒯 - I‖²_HS ≤ C_U ∫ (f'/f - 1)² dω`** (hypothesis H4 of Theorem
  `thm:dichotomy`, the quantitative Skorokhod–Yadrenko bound, for the genuine comparison operator).
No hypothesis beyond Assumption `ass:A` (with measurability) is used.
-/

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace GaussianLean

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [DecidableEq V]

variable {f : V → ℝ} {c C s : ℝ} (hc : 0 < c)
  (hlow : ∀ ω, c * (1 + ‖ω‖) ^ (-s) ≤ f ω) (hup : ∀ ω, f ω ≤ C * (1 + ‖ω‖) ^ (-s))
  (hfm : Measurable f) [IsFiniteMeasure (spectralMeasure volume f)]

include hc hlow hup hfm in
/-- **`𝓘_∞ ≤ C_U ∫ s² dω`** on a bounded set `U`. -/
theorem fisherInfo_le_of_bounded {U : Set V} (hU : Bornology.IsBounded U) :
    ∃ CD : ℝ, 0 ≤ CD ∧ ∀ {σ : V → ℝ} (hσ : AEStronglyMeasurable σ (spectralMeasure volume f)) {B : ℝ}
      (hB : ∀ᵐ ω ∂(spectralMeasure volume f), |σ ω| ≤ B),
      fisherInfo (spectralMeasure volume f) hσ hB U ≤ ENNReal.ofReal CD * ∫⁻ ω, ENNReal.ofReal (σ ω ^ 2) := by
  obtain ⟨Z, hZ, hZc, hrep⟩ := exists_reproducing_window hU
  exact fisherInfo_le hc hlow hup hfm hZ hZc hrep

include hc hlow hup hfm in
/-- **Hypothesis H4 for the genuine operator**: `‖𝒯 - I‖²_HS ≤ C_U ∫ (ρ - 1)² dω` on a bounded set `U`. -/
theorem hsNormSq_compOp_sub_one_le_of_bounded {U : Set V} (hU : Bornology.IsBounded U) :
    ∃ CD : ℝ, 0 ≤ CD ∧ ∀ {ρ : V → ℝ} (hρ : AEStronglyMeasurable ρ (spectralMeasure volume f)) {B : ℝ}
      (hB : ∀ᵐ ω ∂(spectralMeasure volume f), |ρ ω| ≤ B),
      hsNormSq (compOp (spectralMeasure volume f) hρ hB U - 1) ≤
        ENNReal.ofReal CD * ∫⁻ ω, ENNReal.ofReal ((ρ ω - 1) ^ 2) := by
  obtain ⟨Z, hZ, hZc, hrep⟩ := exists_reproducing_window hU
  exact hsNormSq_compOp_sub_one_le_of_reproducing hc hlow hup hfm hZ hZc hrep

end GaussianLean

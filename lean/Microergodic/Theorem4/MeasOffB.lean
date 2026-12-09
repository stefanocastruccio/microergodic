import Mathlib
import Microergodic.Grid.Theorem5bFewerFacts

/-!
# Measurability of `β' ↦ B^h_j(k; β')` from Assumption `ass:D`, narrowed to `β' ∉ 𝓑`
(paper: Section `app:gridbeta`; the one-step estimator `μ̂(β̃)` must be a random variable)

`B^h_j(k; β') = Re ∑_{i,i'} w_i w̄_{i'} ∫ b_j(ω; β')cos⟪ω, t_i - t_{i'}⟫dω` (`gridB`, `specCov`), so it is measurable
in `β'` as soon as `(β', ω) ↦ b_j(ω; β')` is jointly measurable (`StronglyMeasurable.integral_prod_right'`;
no integrability is needed).

* On `𝓑 × ℝ^d` joint measurability **follows from Assumption `ass:D`**: `β' ↦ b_j(ω; β')` is `C³`, hence continuous,
  on the open set `𝓑`, and `b_j(·; β')` is measurable (`ass:C`); a Carathéodory function is jointly measurable
  (`measurable_uncurry_of_continuous_of_measurable`).
* Off `𝓑` Assumption `ass:D` says nothing about `b_j(·; β')`, while the pilot `β̃` takes values outside `𝓑` with
  positive probability; so the remaining hypothesis is the joint measurability of `(β', ω) ↦ b_j(ω; β')` on
  `𝓑ᶜ × ℝ^d` (`MeasOffB`), vacuous when `𝓑 = ℝ` and automatic for any family given by a jointly measurable formula.

Main result: `GridModelD.measurable_Bb : MeasOffB bF 𝓑 → ∀ N j k, Measurable fun b => D.Bb bF b N j k`.
-/

open MeasureTheory Filter Set GaussianLean
open scoped Real Topology

namespace Microergodic

set_option linter.unusedSectionVars false

variable {d J : ℕ}

/-- **The narrowed measurability hypothesis**: `(β', ω) ↦ b_j(ω; β')` is measurable on `𝓑ᶜ × ℝ^d`. -/
def MeasOffB (bF : ℝ → Fin (J + 1) → Freq d → ℝ) (𝓑 : Set ℝ) : Prop :=
  ∀ j, Measurable fun p : (𝓑ᶜ : Set ℝ) × Freq d => bF p.1 j p.2

lemma measurable_specCov_of {ι : Type*} [MeasurableSpace ι] {u : ι → Freq d → ℝ}
    (hu : Measurable (Function.uncurry u)) (y : Freq d) : Measurable fun i => specCov (u i) y := by
  have h : StronglyMeasurable fun p : ι × Freq d => u p.1 p.2 * Real.cos (inner ℝ p.2 y) :=
    (hu.mul (Real.measurable_cos.comp ((continuous_id.inner continuous_const).measurable.comp measurable_snd))).stronglyMeasurable
  exact (h.integral_prod_right' (ν := (volume : Measure (Freq d)))).measurable

namespace GridModelD

variable {D : GridDesign d J} {f : Freq d → ℝ} {μ : Fin (J + 1) → ℝ} {bF eF ℓ : ℝ → Fin (J + 1) → Freq d → ℝ}
  {𝓑 : Set ℝ} {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR : ℝ} (M : GridModelD D f μ bF eF ℓ 𝓑 β γ γR)
include M

/-- **Joint measurability on `𝓑 × ℝ^d`** from Assumption `ass:D` (Carathéodory). -/
theorem measurable_on_B (j : Fin (J + 1)) : Measurable fun p : 𝓑 × Freq d => bF p.1 j p.2 := by
  have hcont : ∀ ω, Continuous fun b : 𝓑 => bF b j ω := fun ω =>
    ((M.assD.smooth j ω).continuousOn).domRestrict
  have hmeas : ∀ b : 𝓑, Measurable fun ω => bF b j ω := fun b => (M.assD.basis b b.2).meas j
  exact measurable_uncurry_of_continuous_of_measurable (u := fun (b : 𝓑) ω => bF b j ω) hcont hmeas

/-- **`β' ↦ ∫ b_j(ω; β')cos⟪ω, y⟫dω` is measurable**, given `MeasOffB`. -/
theorem measurable_specCov (hoff : MeasOffB bF 𝓑) (j : Fin (J + 1)) (y : Freq d) :
    Measurable fun b => specCov (bF b j) y := by
  have hB : MeasurableSet 𝓑 := M.assD.isOpen.measurableSet
  refine measurable_of_restrict_of_restrict_compl hB ?_ ?_
  · exact measurable_specCov_of (u := fun (b : 𝓑) ω => bF b j ω) (M.measurable_on_B j) y
  · exact measurable_specCov_of (u := fun (b : (𝓑ᶜ : Set ℝ)) ω => bF b j ω) (hoff j) y

/-- **`β' ↦ B^h_j(k; β')` is measurable**, from the model and `MeasOffB`. -/
theorem measurable_Bb (hoff : MeasOffB bF 𝓑) (N : ℕ) (j : Fin (J + 1)) (k : Fin d → ℤ) :
    Measurable fun b => D.Bb bF b N j k := by
  unfold GridDesign.Bb gridB coefCov gridCov
  refine Complex.measurable_re.comp (Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun i' _ => ?_)
  exact measurable_const.mul (Complex.measurable_ofReal.comp (M.measurable_specCov hoff j _))

end GridModelD

end Microergodic

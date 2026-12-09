import Mathlib
import GaussianLean.Moments.RealMoments
import GaussianLean.CLT.WeightedSumsArray

/-!
# CLT for weighted centred chi-square sums (paper: Lemma `lem:qf`, diagonal form)

For `ζ₁, …, ζₘ` i.i.d. `N(0,1)` and weights `τ`, `Q = ∑ᵢ τᵢ (ζᵢ² - 1)`. For a triangular array
`τ n : Fin (m n) → ℝ` with `max_i |τ n i| → 0` and `2 ∑ᵢ τ n i² → σ²`, `Qₙ ⇒ N(0, σ²)`:

* `tendstoInDistribution_weighted_chisq`: on an abstract probability space (`iIndepFun` + `HasLaw`);
* `tendstoInDistribution_weighted_chisq_pi`: on `Measure.pi (fun _ => gaussianReal 0 1)`;

Here `σ² ≥ 0` is arbitrary (`σ² = 0` gives convergence to `0`); the paper assumes `σ² > 0`.
The law of `ζ² - 1` is `chiSqCentred := (gaussianReal 0 1).map (fun x => x ^ 2 - 1)`, with mean `0`
and second moment `2`.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped Real Topology NNReal

namespace GaussianLean

/-- The law of `ζ² - 1` for `ζ ~ N(0,1)`. -/
noncomputable def chiSqCentred : Measure ℝ := (gaussianReal 0 1).map (fun x => x ^ 2 - 1)

instance : IsProbabilityMeasure chiSqCentred :=
  Measure.isProbabilityMeasure_map_iff (by fun_prop) |>.mpr inferInstance

lemma memLp_chiSqCentred : MemLp id 2 chiSqCentred := by
  unfold chiSqCentred
  rw [memLp_map_measure_iff (by fun_prop) (by fun_prop)]
  exact (memLp_sq_gaussianReal 1).sub (memLp_const 1)

lemma integral_chiSqCentred : ∫ x, x ∂chiSqCentred = 0 := by
  unfold chiSqCentred
  rw [integral_map (by fun_prop) (by fun_prop),
    integral_sub ((memLp_sq_gaussianReal 1).integrable one_le_two) (integrable_const 1),
    integral_sq_gaussianReal]
  simp

lemma integral_sq_chiSqCentred : ∫ x, x ^ 2 ∂chiSqCentred = 2 := by
  unfold chiSqCentred
  rw [integral_map (by fun_prop) (by fun_prop)]
  have h := variance_sq_gaussianReal 1
  rw [variance_eq_integral (by fun_prop)] at h
  have hm : ∫ x, x ^ 2 ∂gaussianReal 0 1 = 1 := by rw [integral_sq_gaussianReal]; simp
  simpa [hm] using h

variable {Ω : ℕ → Type*} {mΩ : ∀ n, MeasurableSpace (Ω n)} {P : (n : ℕ) → Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (P n)]
  {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']

/-- **CLT for weighted centred chi-squares (abstract form).** `ζ n i` independent `N(0,1)`;
if `max_i |τ n i| → 0` and `2 ∑ᵢ τ n i² → σ²` then `∑ᵢ τ n i (ζ n i² - 1) ⇒ N(0, σ²)`. -/
theorem tendstoInDistribution_weighted_chisq (m : ℕ → ℕ) (ζ : (n : ℕ) → Fin (m n) → Ω n → ℝ)
    (hind : ∀ n, iIndepFun (ζ n) (P n)) (hlaw : ∀ n i, HasLaw (ζ n i) (gaussianReal 0 1) (P n))
    (τ : (n : ℕ) → Fin (m n) → ℝ) (hmax : ∀ ε > 0, ∀ᶠ n in atTop, ∀ i, |τ n i| ≤ ε)
    {σ2 : ℝ≥0} (hsum : Tendsto (fun n => 2 * ∑ i, τ n i ^ 2) atTop (𝓝 (σ2 : ℝ)))
    {Z : Ω' → ℝ} (hZ : HasLaw Z (gaussianReal 0 σ2) P') :
    TendstoInDistribution (fun n ω => ∑ i, τ n i * (ζ n i ω ^ 2 - 1)) atTop Z P P' := by
  have hsum' : Tendsto (fun n => ∑ i, τ n i ^ 2) atTop (𝓝 ((σ2 : ℝ) / 2)) := by
    have := hsum.div_const 2
    simpa using this
  refine tendstoInDistribution_weighted_sum chiSqCentred memLp_chiSqCentred integral_chiSqCentred
    integral_sq_chiSqCentred m (fun n i ω => ζ n i ω ^ 2 - 1)
    (fun n => (hind n).comp (fun _ (x : ℝ) => x ^ 2 - 1) (fun _ => by fun_prop))
    (fun n i => ?_) τ hmax hsum' (by ring) hZ
  have h : HasLaw (fun x : ℝ => x ^ 2 - 1) chiSqCentred (gaussianReal 0 1) := ⟨by fun_prop, rfl⟩
  exact h.comp (hlaw n i)

/-- **CLT for weighted centred chi-squares (product space).** With `ζ` the coordinates of
`Measure.pi (fun _ => gaussianReal 0 1)` on `Fin (m n) → ℝ`: if `max_i |τ n i| → 0` and
`2 ∑ᵢ τ n i² → σ²` then `∑ᵢ τ n i (ζᵢ² - 1) ⇒ N(0, σ²)`. -/
theorem tendstoInDistribution_weighted_chisq_pi (m : ℕ → ℕ) (τ : (n : ℕ) → Fin (m n) → ℝ)
    (hmax : ∀ ε > 0, ∀ᶠ n in atTop, ∀ i, |τ n i| ≤ ε)
    {σ2 : ℝ≥0} (hsum : Tendsto (fun n => 2 * ∑ i, τ n i ^ 2) atTop (𝓝 (σ2 : ℝ)))
    {Z : Ω' → ℝ} (hZ : HasLaw Z (gaussianReal 0 σ2) P') :
    TendstoInDistribution (fun n (z : Fin (m n) → ℝ) => ∑ i, τ n i * (z i ^ 2 - 1)) atTop Z
      (fun n => Measure.pi fun _ : Fin (m n) => gaussianReal 0 1) P' :=
  tendstoInDistribution_weighted_chisq (Ω := fun n => Fin (m n) → ℝ)
    (P := fun n => Measure.pi fun _ : Fin (m n) => gaussianReal 0 1) m (fun _ i z => z i)
    (fun _ => iIndepFun_pi (X := fun _ x => x) fun _ => aemeasurable_id)
    (fun n i => ⟨(measurable_pi_apply i).aemeasurable,
      (measurePreserving_eval (fun _ : Fin (m n) => gaussianReal 0 1) i).map_eq⟩)
    τ hmax hsum hZ

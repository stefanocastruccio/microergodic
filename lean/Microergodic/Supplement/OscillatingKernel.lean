import Mathlib
import GaussianLean.Fourier.PerturbedDensity
import Microergodic.Theorem1.FieldRestriction

/-!
# Proposition `prop:oscill` (Remark `rem:jetneeded`)

Let `f` satisfy Assumption `ass:A` (`c(1+|ω|)^{-2β} ≤ f ≤ C(1+|ω|)^{-2β}`, `β > d/2`), `D` bounded, `0 < γ ≤ d/2`,
`R₂ > R₁ > diam D`. There is a continuous real `Ξ` supported in `{R₁ ≤ |x| ≤ R₂}` such that for all small `ε > 0`:
1. `K' = K + εΞ` is the covariance of `f' = f + ε(2π)^{-d}Ξ̂`, which satisfies Assumption `ass:A`, and
   `|f' - f| ≤ C|ω|^{-2β-γ}` for `|ω| ≥ 1`;
2. `∫ (f'/f - 1)² = ∞`;
3. the laws of `Y` on `D` under `K` and `K'` coincide.

* `prop_oscill`: the proposition for every `d ≥ 1`, with `Ξ` **even** (`Ξ(-x) = Ξ(x)`) instead of radial. The laws are
  the genuine field laws `fieldLawOfDensity` of the two-member family `oscFamily f f' β` (index `false ↦ f`,
  `true ↦ f'`), and item 3 is the equality of the restricted laws `restrictLaw … D`.
* `prop_oscill_d1`: for `d = 1` the kernel is radial (`|x| = |y| ⇒ Ξ(x) = Ξ(y)`): the proposition exactly as stated.
* `prop_oscill_of_kernel`: the proposition from any kernel with the two Fourier properties used in the paper's proof
  (decay `|Ξ̂| ≤ K(1+|ω|)^{-2β-γ}` and `∫ Ξ̂² (1+|ω|)^{4β} = ∞`); with a radial kernel (the paper's
  `Ξ(x) = (|x|-R₁)_+^s ζ(|x|)`, whose Fourier properties come from Hankel's expansion of `J_{d/2-1}`, not available in
  Mathlib) this gives the radial statement in every dimension.

The kernel of `prop_oscill` is not the paper's: it is `Ξ(x) = ∫₀¹ λ^{α-1-d}(B(λ⁻¹(x-a)) + B(λ⁻¹(x+a))) dλ` with
`B = ψ⋆ψ`, `|a| = (R₁+R₂)/2`, `α = 2β+γ` (`GaussianLean/Fourier/OscillatingKernel.lean`, `GaussianLean/Fourier/ScaleMixture.lean`), whose transform
`Ξ̂(ω) = 2cos⟪a,ω⟫G(ω)`, `G ≍ (1+|ω|)^{-α}`, is controlled without Bessel functions.
-/

open Real MeasureTheory Set GaussianLean
open scoped RealInnerProductSpace

set_option linter.unusedSectionVars false

noncomputable section

namespace Microergodic

/-- The two-member family `{f, f'}` (`false ↦ f`, `true ↦ f'`) as a `JetFamily` (only `β` and the densities matter for
Assumption `ass:A` and the field laws; the jet data are unused). -/
def oscFamily {d : ℕ} (f f' : Freq d → ℝ) (β : ℝ) : JetFamily Bool d where
  β := β
  J := 0
  γ := fun _ => 0
  f := fun b => bif b then f' else f
  c := fun _ _ _ => 0

/-- **Proposition `prop:oscill` from a kernel with the two Fourier properties.** -/
theorem prop_oscill_of_kernel {d : ℕ} {f Ξ : Freq d → ℝ} {β γ c C K : ℝ} (hfm : Measurable f) (hc : 0 < c)
    (hf : ∀ ω, c * (1 + ‖ω‖) ^ (-(2 * β)) ≤ f ω ∧ f ω ≤ C * (1 + ‖ω‖) ^ (-(2 * β)))
    (hβ : (d : ℝ) / 2 < β) (hγ : 0 ≤ γ) {D : Set (Freq d)} {R₁ : ℝ}
    (hΞc : Continuous Ξ) (hΞi : Integrable Ξ) (hΞe : ∀ x, Ξ (-x) = Ξ x)
    (hΞs : ∀ x, Ξ x ≠ 0 → R₁ ≤ ‖x‖) (hDR : ∀ s ∈ D, ∀ t ∈ D, ‖s - t‖ < R₁)
    (hK : 0 ≤ K) (hcFT : ∀ ω, |cosFT Ξ ω| ≤ K * (1 + ‖ω‖) ^ (-(2 * β + γ)))
    (hdiv : ¬ Integrable (fun ω : Freq d => cosFT Ξ ω ^ 2 * ((1 + ‖ω‖) ^ (2 * β)) ^ 2)) :
    ∃ ε₀ > 0, ∀ ε, 0 < ε → ε ≤ ε₀ →
      ∃ hint : ∀ b, Integrable ((oscFamily f (pert f Ξ ε) β).f b),
        (oscFamily f (pert f Ξ ε) β).AssumptionA ∧
        (∀ x, spectralCov (spectralMeasure volume (pert f Ξ ε)) x =
          spectralCov (spectralMeasure volume f) x + ε * Ξ x) ∧
        (∃ K', ∀ ω : Freq d, 1 ≤ ‖ω‖ → |pert f Ξ ε ω - f ω| ≤ K' * ‖ω‖ ^ (-(2 * β + γ))) ∧
        ¬ Integrable (fun ω => (pert f Ξ ε ω / f ω - 1) ^ 2) ∧
        restrictLaw (fieldLawOfDensity (oscFamily f (pert f Ξ ε) β).f hint) false D =
          restrictLaw (fieldLawOfDensity (oscFamily f (pert f Ξ ε) β).f hint) true D := by
  have hβ' : ((Module.finrank ℝ (Freq d) : ℕ) : ℝ) < 2 * β := by
    rw [finrank_euclideanSpace_fin]; linarith
  obtain ⟨ε₀, hε₀, H⟩ := oscillItems_of_kernel hfm.aestronglyMeasurable hc hf hβ' hγ hΞc hΞi hΞe hK hcFT hdiv
  refine ⟨ε₀, hε₀, fun ε hε hεε => ?_⟩
  obtain ⟨hell, hbd, hpi, hcov, hdiff, hnot⟩ := H ε hε hεε
  have hf0 : ∀ ω, 0 ≤ f ω := fun ω => le_trans (by positivity) (hf ω).1
  have hfi : Integrable f := integrable_of_bounds hfm.aestronglyMeasurable hβ' fun ω => ⟨hf0 ω, (hf ω).2⟩
  have hp0 : ∀ ω, 0 ≤ pert f Ξ ε ω := fun ω => le_trans (by linarith [hf0 ω]) (hell ω).1
  have hint : ∀ b, Integrable ((oscFamily f (pert f Ξ ε) β).f b) := by
    intro b; cases b
    · exact hfi
    · exact hpi
  have hK' : ∀ x, spectralCov (spectralMeasure volume (pert f Ξ ε)) x =
      spectralCov (spectralMeasure volume f) x + ε * Ξ x := by
    intro x
    rw [spectralCov_spectralMeasure hpi hp0, spectralCov_spectralMeasure hfi hf0]
    simpa [smul_eq_mul] using hcov x
  have hCpos : 0 < C := by
    have h1 := (hf 0).1
    have h2 := (hf 0).2
    have hw : 0 < (1 + ‖(0 : Freq d)‖) ^ (-(2 * β)) := by positivity
    exact lt_of_lt_of_le hc (le_of_mul_le_mul_right (h1.trans h2) hw)
  refine ⟨hint, ⟨by simpa [oscFamily] using hβ, fun b => ?_⟩, hK', hdiff, hnot, ?_⟩
  · cases b
    · exact ⟨c, C, hc, hCpos, fun ω => by simpa [oscFamily, neg_mul] using hf ω⟩
    · exact ⟨c / 2, 3 * C / 2, by positivity, by positivity, fun ω => by
        simpa [oscFamily, neg_mul] using hbd ω⟩
  · -- item 3: the covariances agree on `D - D`
    have e : fieldLawOfDensity (oscFamily f (pert f Ξ ε) β).f hint =
        @fieldLaw d Bool (fun b => spectralMeasure volume ((oscFamily f (pert f Ξ ε) β).f b))
          (fun b => isFiniteMeasure_spectralMeasure volume (hint b)) := rfl
    rw [e]
    have inst : ∀ b, IsFiniteMeasure (spectralMeasure volume ((oscFamily f (pert f Ξ ε) β).f b)) :=
      fun b => isFiniteMeasure_spectralMeasure volume (hint b)
    refine restrictLaw_eq_of_spectralCov_eq _ false true D fun s hs t ht => ?_
    have hz : Ξ (s - t) = 0 := by
      by_contra hne
      have := hΞs _ hne
      linarith [hDR s hs t ht]
    show spectralCov (spectralMeasure volume f) (s - t) =
      spectralCov (spectralMeasure volume (pert f Ξ ε)) (s - t)
    rw [hK', hz, mul_zero, add_zero]

/-- The conclusion of Proposition `prop:oscill` for a kernel `Ξ` (items 1–3). -/
def OscillConclusion {d : ℕ} (f Ξ : Freq d → ℝ) (β γ : ℝ) (D : Set (Freq d)) : Prop :=
  ∃ ε₀ > 0, ∀ ε, 0 < ε → ε ≤ ε₀ →
    ∃ hint : ∀ b, Integrable ((oscFamily f (pert f Ξ ε) β).f b),
      (oscFamily f (pert f Ξ ε) β).AssumptionA ∧
      (∀ x, spectralCov (spectralMeasure volume (pert f Ξ ε)) x =
        spectralCov (spectralMeasure volume f) x + ε * Ξ x) ∧
      (∃ K', ∀ ω : Freq d, 1 ≤ ‖ω‖ → |pert f Ξ ε ω - f ω| ≤ K' * ‖ω‖ ^ (-(2 * β + γ))) ∧
      ¬ Integrable (fun ω => (pert f Ξ ε ω / f ω - 1) ^ 2) ∧
      restrictLaw (fieldLawOfDensity (oscFamily f (pert f Ξ ε) β).f hint) false D =
        restrictLaw (fieldLawOfDensity (oscFamily f (pert f Ξ ε) β).f hint) true D

/-- **Proposition `prop:oscill`** (every `d`; `Ξ` even instead of radial). Here `pert f Ξ ε = f + ε(2π)^{-d} Ξ̂`
with `Ξ̂ = cosFT Ξ` the paper's transform `∫ Ξ(x) e^{-i⟪ω,x⟫} dx` (which is real). -/
theorem prop_oscill {d : ℕ} {f : Freq d → ℝ} {β γ c C : ℝ} (hfm : Measurable f) (hc : 0 < c)
    (hf : ∀ ω, c * (1 + ‖ω‖) ^ (-(2 * β)) ≤ f ω ∧ f ω ≤ C * (1 + ‖ω‖) ^ (-(2 * β)))
    (hβ : (d : ℝ) / 2 < β) {D : Set (Freq d)} (hD : Bornology.IsBounded D) (hγ : 0 < γ)
    (hγd : γ ≤ (d : ℝ) / 2) {R₁ R₂ : ℝ} (hR₁ : Metric.diam D < R₁) (hR₁₂ : R₁ < R₂) :
    ∃ Ξ : Freq d → ℝ, Continuous Ξ ∧ (∀ x, Ξ (-x) = Ξ x) ∧ (∀ x, Ξ x ≠ 0 → R₁ ≤ ‖x‖ ∧ ‖x‖ ≤ R₂) ∧
      (∀ ω, paperFT (fun x => (Ξ x : ℂ)) ω = (cosFT Ξ ω : ℂ)) ∧ OscillConclusion f Ξ β γ D := by
  have hfin : ((Module.finrank ℝ (Freq d) : ℕ) : ℝ) = d := by rw [finrank_euclideanSpace_fin]
  have hR₁0 : 0 < R₁ := lt_of_le_of_lt Metric.diam_nonneg hR₁
  obtain ⟨Ξ, hΞc, hΞi, hΞe, hΞs, K, hK, hcFT, hdiv⟩ := exists_prop_oscill_kernel (V := Freq d)
    (β := β) (γ := γ) (by rw [hfin]; linarith) hγ (by rw [hfin]; linarith) hR₁0 hR₁₂
  have hDR : ∀ s ∈ D, ∀ t ∈ D, ‖s - t‖ < R₁ := fun s hs t ht => by
    rw [← dist_eq_norm]; exact lt_of_le_of_lt (Metric.dist_le_diam_of_mem hD hs ht) hR₁
  refine ⟨Ξ, hΞc, hΞe, fun x hx => ⟨(hΞs x hx).1.le, (hΞs x hx).2.le⟩, paperFT_ofReal_eq_cosFT hΞi hΞe, ?_⟩
  exact prop_oscill_of_kernel hfm hc hf hβ hγ.le hΞc hΞi hΞe (fun x hx => (hΞs x hx).1.le) hDR hK hcFT hdiv

/-- In dimension one an even function is radial. -/
lemma radial_of_even_d1 {Ξ : Freq 1 → ℝ} (hΞe : ∀ x, Ξ (-x) = Ξ x) {x y : Freq 1} (h : ‖x‖ = ‖y‖) :
    Ξ x = Ξ y := by
  have hx : ‖x‖ = |x 0| := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]
  have hy : ‖y‖ = |y 0| := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]
  rw [hx, hy] at h
  rcases abs_eq_abs.1 h with h' | h'
  · congr 1; ext i; fin_cases i; exact h'
  · rw [← hΞe y]; congr 1; ext i; fin_cases i; simpa using h'

/-- **Proposition `prop:oscill` in dimension `d = 1`, exactly as stated** (`Ξ` radial). -/
theorem prop_oscill_d1 {f : Freq 1 → ℝ} {β γ c C : ℝ} (hfm : Measurable f) (hc : 0 < c)
    (hf : ∀ ω, c * (1 + ‖ω‖) ^ (-(2 * β)) ≤ f ω ∧ f ω ≤ C * (1 + ‖ω‖) ^ (-(2 * β)))
    (hβ : (1 : ℝ) / 2 < β) {D : Set (Freq 1)} (hD : Bornology.IsBounded D) (hγ : 0 < γ)
    (hγd : γ ≤ 1 / 2) {R₁ R₂ : ℝ} (hR₁ : Metric.diam D < R₁) (hR₁₂ : R₁ < R₂) :
    ∃ Ξ : Freq 1 → ℝ, Continuous Ξ ∧ (∀ x y, ‖x‖ = ‖y‖ → Ξ x = Ξ y) ∧
      (∀ x, Ξ x ≠ 0 → R₁ ≤ ‖x‖ ∧ ‖x‖ ≤ R₂) ∧
      (∀ ω, paperFT (fun x => (Ξ x : ℂ)) ω = (cosFT Ξ ω : ℂ)) ∧ OscillConclusion f Ξ β γ D := by
  obtain ⟨Ξ, h1, h2, h3, h4, h5⟩ := prop_oscill (d := 1) hfm hc hf (by exact_mod_cast hβ) hD hγ
    (by exact_mod_cast hγd) hR₁ hR₁₂
  exact ⟨Ξ, h1, fun x y h => radial_of_even_d1 h2 h, h3, h4, h5⟩

end Microergodic

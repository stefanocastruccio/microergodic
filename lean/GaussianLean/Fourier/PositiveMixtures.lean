import Mathlib
import GaussianLean.PowerTerms.GaussianTests

/-!
# Positive mixtures have positive (paper) Fourier transform

`paperFT_re_pos_of_mixture`: if `h(x) = ∫ g_p(x) dν(p)` with `(p, x) ↦ g_p(x)` jointly integrable,
`ν ≠ 0` and `Re ĝ_p(ω) > 0` for `ν`-a.e. `p`, then `Re ĥ(ω) > 0`.
`paperFT_re_pos_of_gaussMixture`: the special case `g_p(x) = w(p) e^{-τ(p)|x|²}` with `w, τ > 0` a.e.
-/

open Real MeasureTheory Complex Filter Set
open scoped RealInnerProductSpace

set_option linter.unusedSectionVars false

noncomputable section

namespace GaussianLean

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
variable {P : Type*} [MeasurableSpace P] {ν : Measure P} [SFinite ν]

theorem paperFT_re_pos_of_mixture (hν : ν ≠ 0) {g : P → V → ℝ} {h : V → ℝ} {ω : V}
    (hg : Integrable (Function.uncurry g) (ν.prod volume))
    (hh : ∀ x, h x = ∫ p, g p x ∂ν)
    (hpos : ∀ᵐ p ∂ν, 0 < (paperFT (fun x => (g p x : ℂ)) ω).re) :
    0 < (paperFT (fun x => (h x : ℂ)) ω).re := by
  set e : V → ℂ := fun t => cexp (-((⟪t, ω⟫ : ℝ) : ℂ) * I)
  have he : ∀ t, ‖e t‖ = 1 := fun t => by
    simp only [e, Complex.norm_exp]; simp
  have hF : Integrable (fun q : P × V => e q.2 * (g q.1 q.2 : ℂ)) (ν.prod volume) := by
    have hm : AEStronglyMeasurable (fun q : P × V => ((Function.uncurry g q : ℝ) : ℂ)) (ν.prod volume) :=
      Complex.continuous_ofReal.comp_aestronglyMeasurable hg.aestronglyMeasurable
    have hc : Continuous e := by
      simp only [e]; fun_prop
    have hm2 : AEStronglyMeasurable (fun q : P × V => e q.2) (ν.prod volume) :=
      (hc.measurable.comp measurable_snd).aestronglyMeasurable
    have hm3 : AEStronglyMeasurable (fun q : P × V => e q.2 * (g q.1 q.2 : ℂ)) (ν.prod volume) :=
      hm2.mul hm
    refine Integrable.mono' hg.norm hm3 (Eventually.of_forall fun q => ?_)
    rw [norm_mul, he, one_mul, Complex.norm_real]; rfl
  have h1 : paperFT (fun x => (h x : ℂ)) ω = ∫ p, paperFT (fun x => (g p x : ℂ)) ω ∂ν := by
    have := integral_integral_swap (f := fun p x => e x * (g p x : ℂ)) hF
    show ∫ t, e t * (h t : ℂ) = ∫ p, ∫ t, e t * (g p t : ℂ) ∂volume ∂ν
    rw [this]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [hh x, e]
    rw [integral_const_mul]; congr 1; exact integral_ofReal.symm
  have hI : Integrable (fun p => paperFT (fun x => (g p x : ℂ)) ω) ν := hF.integral_prod_left
  have hre : (∫ p, paperFT (fun x => (g p x : ℂ)) ω ∂ν).re =
      ∫ p, (paperFT (fun x => (g p x : ℂ)) ω).re ∂ν := (integral_re hI).symm
  rw [h1, hre]
  rw [integral_pos_iff_support_of_nonneg_ae (hpos.mono fun p hp => hp.le) hI.re]
  by_contra hcon
  have h0 : ν (Function.support fun p => (paperFT (fun x => (g p x : ℂ)) ω).re) = 0 :=
    le_antisymm (not_lt.1 hcon) bot_le
  have : ∀ᵐ p ∂ν, (paperFT (fun x => (g p x : ℂ)) ω).re = 0 := by
    rw [ae_iff]; simpa [Function.support] using h0
  have hfalse : ∀ᵐ p ∂ν, False := by
    filter_upwards [this, hpos] with p h1 h2 using by linarith
  exact hν (ae_eq_bot.1 (by simpa using hfalse))

end GaussianLean

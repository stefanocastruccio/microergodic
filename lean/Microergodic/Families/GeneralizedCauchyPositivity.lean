import Mathlib
import Microergodic.Families.GeneralizedCauchy
import GaussianLean.Probability.OneSidedStable
import GaussianLean.Fourier.PositiveMixtures

/-!
# Positivity of the generalized Cauchy spectral density (`GCPos`)
(paper: proof of Proposition `prop:gc`, part (A))

With `α = δ/2 ∈ (0,1)`, `λ = β_c/δ`, `t = (|x|/a)^δ` and the one-sided stable law `μ`
(`exists_stable_laplace`, `∫ e^{-rs} dμ = e^{-C r^α}`):
`K_θ(x) = σ² Γ(λ)⁻¹ ∫₀^∞ u^{λ-1} e^{-u} e^{-ut} du` (`gc_gamma_mixture`) and
`e^{-ut} = ∫ e^{-s (u/C)^{2/δ} |x|²/a²} dμ(s)`, so `K_θ` is a positive mixture of Gaussians, whose
transforms are positive (`paperFT_gaussC`); Fubini (`paperFT_re_pos_of_mixture`) gives `f_θ > 0`.
Joint integrability is Tonelli plus `gcK_integrable` (`β_c > d`).
-/

namespace Microergodic

open GaussianLean MeasureTheory Real Set Filter

set_option linter.unusedSectionVars false

variable {d : ℕ} {δ βc : ℝ}

/-- **`GCPos`**: the generalized Cauchy spectral density is positive everywhere. -/
theorem gcPos (hδ : 0 < δ) (h2 : δ < 2) (hβd : (d : ℝ) < βc) : GCPos d δ βc := by
  intro θ ω
  have hβ : 0 < βc := lt_of_le_of_lt (Nat.cast_nonneg d) hβd
  set σ2 := θ.1.1 with hσ2
  set a := θ.2.1 with ha
  have hσ : 0 < σ2 := θ.1.2
  have ha0 : 0 < a := θ.2.2
  set lam := βc / δ with hlam
  have hl : 0 < lam := div_pos hβ hδ
  set α := δ / 2 with hα
  have hα0 : 0 < α := by positivity
  have hα1 : α < 1 := by linarith
  obtain ⟨μ, hμP, hμ0, hL⟩ := exists_stable_laplace hα0 hα1
  set C := stC α with hC
  have hC0 : 0 < C := stC_pos hα0 hα1
  -- the mixture
  let ν : Measure (ℝ × ℝ) := (volume.restrict (Ioi (0:ℝ))).prod μ
  let w : ℝ → ℝ := fun u => σ2 * (Gamma lam)⁻¹ * (rexp (-u) * u ^ (lam - 1))
  let R : ℝ → Freq d → ℝ := fun u x => (u / C) ^ (2 / δ) * (‖x‖ / a) ^ 2
  let g : ℝ × ℝ → Freq d → ℝ := fun p x => w p.1 * rexp (-(max p.2 0 * R p.1 x))
  have hae : ∀ᵐ p ∂ν, 0 < p.1 ∧ 0 < p.2 := by
    have h1 : ∀ᵐ p ∂ν, 0 < p.1 :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi)
    have h2' : ∀ᵐ s ∂μ, 0 < s := by
      have e : {s : ℝ | ¬ 0 < s} = Iic 0 := by ext; simp
      rw [ae_iff, e]; exact hμ0
    have h2 : ∀ᵐ p ∂ν, 0 < p.2 := Measure.quasiMeasurePreserving_snd.ae h2'
    filter_upwards [h1, h2] with p hp1 hp2 using ⟨hp1, hp2⟩
  have hwpos : ∀ u, 0 < u → 0 < w u := fun u hu => by
    have := Gamma_pos_of_pos hl
    simp only [w]; positivity
  have hwI : Integrable w (volume.restrict (Ioi 0)) :=
    (Real.GammaIntegral_convergent hl).const_mul _
  have hR0 : ∀ u x, 0 ≤ u → 0 ≤ R u x := fun u x hu =>
    mul_nonneg (rpow_nonneg (div_nonneg hu hC0.le) _) (sq_nonneg _)
  have hgm : Measurable (Function.uncurry g) := by
    simp only [g, w, R, Function.uncurry_def]; fun_prop
  have hgx : ∀ x, Integrable (fun p => g p x) ν := by
    intro x
    refine (hwI.comp_fst μ).mono' (hgm.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable ?_
    filter_upwards [hae] with p hp
    simp only [g, norm_mul]
    rw [Real.norm_of_nonneg (exp_pos _).le, Real.norm_of_nonneg (hwpos _ hp.1).le]
    have : rexp (-(max p.2 0 * R p.1 x)) ≤ 1 :=
      exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg (le_max_right _ _) (hR0 _ _ hp.1.le)))
    exact mul_le_of_le_one_right (hwpos _ hp.1).le this
  -- the representation `K_θ(x) = ∫ g_p(x) dν(p)`
  have hrep : ∀ x, gcK d δ βc θ x = ∫ p, g p x ∂ν := by
    intro x
    rw [integral_prod _ (hgx x)]
    set t := (‖x‖ / a) ^ δ with ht
    have ht0 : 0 ≤ t := rpow_nonneg (div_nonneg (norm_nonneg _) ha0.le) _
    have hin : ∀ u ∈ Ioi (0:ℝ), ∫ s, g (u, s) x ∂μ =
        σ2 * (Gamma lam)⁻¹ * (u ^ (lam - 1) * rexp (-((1 + t) * u))) := by
      intro u hu
      have hu0 : 0 < u := hu
      simp only [g]
      rw [integral_const_mul]
      have e1 : (fun s : ℝ => rexp (-(max s 0 * R u x))) = fun s => rexp (-(R u x * max s 0)) := by
        funext s; rw [mul_comm]
      rw [e1, hL _ (hR0 u x hu0.le)]
      have e2 : C * R u x ^ α = u * t := by
        simp only [R]
        rw [mul_rpow (rpow_nonneg (div_nonneg hu0.le hC0.le) _) (sq_nonneg _),
          ← rpow_mul (div_nonneg hu0.le hC0.le), show 2 / δ * α = 1 by rw [hα]; field_simp,
          rpow_one, ← rpow_natCast, ← rpow_mul (div_nonneg (norm_nonneg _) ha0.le),
          show ((2:ℕ):ℝ) * α = δ by rw [hα]; push_cast; ring, ← ht]
        field_simp
      rw [e2]
      simp only [w]
      rw [show -((1 + t) * u) = -u + -(u * t) by ring, exp_add]
      ring
    rw [setIntegral_congr_fun measurableSet_Ioi hin, integral_const_mul]
    simp only [gcK]
    rw [show (-(βc / δ)) = -lam from rfl, gc_gamma_mixture hl ht0]
    ring
  have hrepC : ∀ x, ((gcK d δ βc θ x : ℝ) : ℂ) = ((∫ p, g p x ∂ν : ℝ) : ℂ) := fun x => by rw [hrep x]
  -- joint integrability (Tonelli)
  have hJ : Integrable (Function.uncurry g) (ν.prod volume) := by
    rw [integrable_prod_iff' hgm.aestronglyMeasurable]
    refine ⟨Eventually.of_forall hgx, ?_⟩
    have hK : Integrable (gcK d δ βc θ) := by
      have := (gcK_integrable (d := d) hδ hβd θ).re
      simpa using this
    refine hK.congr (Eventually.of_forall fun x => ?_)
    simp only [Function.uncurry_apply_pair]
    rw [hrep x]
    refine integral_congr_ae ?_
    filter_upwards [hae] with p hp
    rw [Real.norm_of_nonneg]
    exact mul_nonneg (hwpos _ hp.1).le (exp_pos _).le
  -- positivity of the Gaussian transforms
  have hpos : ∀ᵐ p ∂ν, 0 < (paperFT (fun x => (g p x : ℂ)) ω).re := by
    filter_upwards [hae] with p hp
    set τ := max p.2 0 * (p.1 / C) ^ (2 / δ) / a ^ 2 with hτ
    have hτ0 : 0 < τ := by
      rw [hτ, max_eq_left hp.2.le]
      exact div_pos (mul_pos hp.2 (rpow_pos_of_pos (div_pos hp.1 hC0) _)) (by positivity)
    have e : (fun x => (g p x : ℂ)) = fun x => (w p.1 : ℂ) * gaussC τ x := by
      funext x
      simp only [g, R, gaussC, hτ]
      push_cast
      congr 3
      ring
    have hw : 0 < w p.1 := hwpos _ hp.1
    rw [e]
    have : paperFT (fun x => (w p.1 : ℂ) * gaussC τ x) ω = (w p.1 : ℂ) * paperFT (gaussC τ) ω := by
      unfold paperFT
      rw [← integral_const_mul]
      congr 1; funext t; ring
    rw [this, paperFT_gaussC hτ0, ← Complex.ofReal_mul, Complex.ofReal_re]
    positivity
  have hν : ν ≠ 0 := by
    intro h0
    have h1 : ν univ = ⊤ := by
      simp only [ν, ← univ_prod_univ, Measure.prod_prod, Measure.restrict_apply MeasurableSet.univ,
        univ_inter, Real.volume_Ioi, measure_univ, mul_one]
    rw [h0] at h1
    simp at h1
  have hmain := paperFT_re_pos_of_mixture hν hJ hrep hpos
  unfold gcF
  exact mul_pos (by positivity) hmain

end Microergodic

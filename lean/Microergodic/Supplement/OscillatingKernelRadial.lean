import Mathlib
import GaussianLean.Fourier.RadialOscillatingKernel
import Microergodic.Supplement.OscillatingKernel

/-!
# Proposition `prop:oscill` with a radial kernel in every dimension, unconditionally

`prop_oscill_radial_full`: the proposition exactly as stated (`Ξ` continuous, **radial**, supported in
`{R₁ ≤ |x| ≤ R₂}`) for every `d ≥ 1`, with no `HankelKernel` hypothesis. For `d = 1` this is `prop_oscill_d1`; for
`d ≥ 2` the kernel is `exists_radial_oscill_kernel` (`GaussianLean/Fourier/RadialOscillatingKernel.lean`): a radial mixture averaged over
the sphere of radius `(R₁+R₂)/2`, whose transform `2 C G(ω) j_{d-2}(ρ|ω|)` is controlled by the energy method for the
Bessel equation (`GaussianLean/Fourier/SphericalBessel.lean`) instead of Hankel's expansion.
-/

open Real MeasureTheory Set GaussianLean

noncomputable section

namespace Microergodic

/-- **Proposition `prop:oscill` (radial kernel, every `d ≥ 1`), fully proved.** -/
theorem prop_oscill_radial_full {d : ℕ} {f : Freq d → ℝ} {β γ c C : ℝ} (hfm : Measurable f) (hc : 0 < c)
    (hf : ∀ ω, c * (1 + ‖ω‖) ^ (-(2 * β)) ≤ f ω ∧ f ω ≤ C * (1 + ‖ω‖) ^ (-(2 * β)))
    (hβ : (d : ℝ) / 2 < β) {D : Set (Freq d)} (hD : Bornology.IsBounded D) (hγ : 0 < γ)
    (hγd : γ ≤ (d : ℝ) / 2) {R₁ R₂ : ℝ} (hR₁ : Metric.diam D < R₁) (hR₁₂ : R₁ < R₂) :
    ∃ Ξ : Freq d → ℝ, Continuous Ξ ∧ (∀ x y, ‖x‖ = ‖y‖ → Ξ x = Ξ y) ∧
      (∀ x, Ξ x ≠ 0 → R₁ ≤ ‖x‖ ∧ ‖x‖ ≤ R₂) ∧
      (∀ ω, paperFT (fun x => (Ξ x : ℂ)) ω = (cosFT Ξ ω : ℂ)) ∧ OscillConclusion f Ξ β γ D := by
  have hR₁0 : 0 < R₁ := lt_of_le_of_lt Metric.diam_nonneg hR₁
  have hd0 : d ≠ 0 := by
    rintro rfl; simp at hγd; linarith
  rcases Nat.lt_or_ge d 2 with hd | hd
  · obtain rfl : d = 1 := by omega
    exact prop_oscill_d1 hfm hc hf (by exact_mod_cast hβ) hD hγ (by exact_mod_cast hγd) hR₁ hR₁₂
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 2 := ⟨d - 2, by omega⟩
  have hfin : Module.finrank ℝ (Freq (k + 2)) = k + 2 := finrank_euclideanSpace_fin
  have hfin' : ((Module.finrank ℝ (Freq (k + 2)) : ℕ) : ℝ) = ((k + 2 : ℕ) : ℝ) := by rw [hfin]
  obtain ⟨Ξ, hΞc, hΞi, hΞr, hΞs, K, hK, hcFT, hdiv⟩ := exists_radial_oscill_kernel (V := Freq (k + 2))
    (β := β) (γ := γ) hfin (by rw [hfin']; linarith) hγ.le (by rw [hfin']; linarith) hR₁0 hR₁₂
  have hΞe : ∀ x, Ξ (-x) = Ξ x := fun x => hΞr _ _ (norm_neg x)
  have hDR : ∀ s ∈ D, ∀ t ∈ D, ‖s - t‖ < R₁ := fun s hs t ht => by
    rw [← dist_eq_norm]; exact lt_of_le_of_lt (Metric.dist_le_diam_of_mem hD hs ht) hR₁
  exact ⟨Ξ, hΞc, hΞr, fun x hx => ⟨(hΞs x hx).1.le, (hΞs x hx).2.le⟩, paperFT_ofReal_eq_cosFT hΞi hΞe,
    prop_oscill_of_kernel hfm hc hf hβ hγ.le hΞc hΞi hΞe (fun x hx => (hΞs x hx).1.le) hDR hK hcFT hdiv⟩

end Microergodic

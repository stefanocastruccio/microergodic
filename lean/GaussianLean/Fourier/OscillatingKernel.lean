import Mathlib
import GaussianLean.Fourier.CosineTransforms

/-!
# An oscillating kernel with prescribed fractional Fourier decay (for Proposition `prop:oscill`)

Given `α > n = dim V`, a vector `a` and `r > 0`, we construct a continuous, even, integrable `Ξ`, vanishing outside the
two balls `B(±a, r)`, whose cosine transform is
`Ξ̂(ω) = 2 cos⟪a,ω⟫ G(ω)` with `c (1+|ω|)^{-α} ≤ G(ω) ≤ C (1+|ω|)^{-α}`.

Construction (replacing the paper's Hankel/Erdélyi asymptotics, which need Bessel-function asymptotics absent from
Mathlib): `B = ψ ⋆ ψ` for an even `C_c^∞` bump `ψ`, so `B̂ = ψ̂² ≥ 0`, `B̂(0) > 0` and `B̂` is rapidly decreasing; then
`Ξ(x) = ∫₀¹ λ^{α-1-n} (B(λ⁻¹(x-a)) + B(λ⁻¹(x+a))) dλ`, a continuous superposition of rescaled copies, so that
`G(ω) = ∫₀¹ λ^{α-1} B̂(λω) dλ`. The upper bound uses the exact primitive
`d/dλ [(λ/(1+λρ))^α / α] = λ^{α-1}(1+λρ)^{-α-1}`; the lower bound uses `B̂ ≥ c₀` near `0` and `B̂ ≥ 0`.
-/

open Real MeasureTheory Set
open scoped RealInnerProductSpace

set_option linter.unusedSectionVars false

noncomputable section

namespace GaussianLean

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- The properties of the building block `B`. -/
structure OscBump (B : V → ℝ) (ρ : ℝ) : Prop where
  cont : Continuous B
  integrable : Integrable B
  even : ∀ x, B (-x) = B x
  supp : ∀ x, B x ≠ 0 → ‖x‖ < ρ
  bdd : ∃ M, ∀ x, |B x| ≤ M
  ft_nonneg : ∀ v, 0 ≤ cosFT B v
  ft_cont : Continuous (cosFT B)
  ft_pos0 : 0 < cosFT B 0
  ft_decay : ∀ M : ℝ, ∃ C, ∀ v, |cosFT B v| ≤ C * (1 + ‖v‖) ^ (-M)

theorem exists_oscBump {ρ : ℝ} (hρ : 0 < ρ) : ∃ B : V → ℝ, OscBump B ρ := by
  let b : ContDiffBump (0 : V) := ⟨ρ / 4, ρ / 2, by positivity, by linarith⟩
  set ψ : V → ℝ := fun x => b x + b (-x) with hψdef
  have hψc : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ := b.contDiff.add (b.contDiff.comp contDiff_neg)
  have hψs : HasCompactSupport ψ :=
    b.hasCompactSupport.add (b.hasCompactSupport.comp_homeomorph (Homeomorph.neg V))
  have hψcont : Continuous ψ := hψc.continuous
  have hψi : Integrable ψ := hψcont.integrable_of_hasCompactSupport hψs
  have hψe : ∀ x, ψ (-x) = ψ x := fun x => by simp [ψ, add_comm]
  have hψsupp : ∀ x, ψ x ≠ 0 → ‖x‖ < ρ / 2 := by
    intro x hx
    by_contra hc
    push Not at hc
    apply hx
    have h1 : b x = 0 := b.zero_of_le_dist (by rw [dist_zero_right]; exact hc)
    have h2 : b (-x) = 0 := b.zero_of_le_dist (by rw [dist_zero_right, norm_neg]; exact hc)
    simp [ψ, h1, h2]
  -- the cosine transform of ψ: continuous and rapidly decreasing
  set ψc : V → ℂ := fun x => (ψ x : ℂ)
  have hψcc : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψc := Complex.ofRealCLM.contDiff.comp hψc
  have hψcs : HasCompactSupport ψc := hψs.comp_left Complex.ofReal_zero
  have hFψ : ∀ v, paperFT ψc v = (cosFT ψ v : ℂ) := paperFT_ofReal_eq_cosFT hψi hψe
  have hcont_ψ : Continuous (cosFT ψ) := by
    have : cosFT ψ = fun v => (paperFT ψc v).re := by funext v; rw [hFψ]; simp
    rw [this]; exact Complex.continuous_re.comp (contDiff_paperFT hψcc hψcs).continuous
  have hdec_ψ := paperFT_rapidDecay hψcc hψcs
  have hint_ψ : 0 < ∫ x, ψ x := by
    have e : ∫ x, ψ x = (∫ x, b x) + ∫ x, b (-x) :=
      integral_add (b.integrable (μ := volume)) ((b.integrable (μ := volume)).comp_neg)
    rw [e, integral_neg_eq_self (fun x => b x)]
    have := b.integral_pos (μ := (volume : Measure V))
    linarith
  refine ⟨autocorr ψ, ?_⟩
  have hFB : ∀ v, cosFT (autocorr ψ) v = cosFT ψ v ^ 2 := cosFT_autocorr hψi hψe
  have hBc : Continuous (autocorr ψ) := continuous_autocorr hψcont hψs
  refine
    { cont := hBc
      integrable := integrable_autocorr hψi
      even := autocorr_even hψe
      supp := fun x hx => by
        by_contra hc
        push Not at hc
        exact hx (autocorr_eq_zero hψsupp (by linarith))
      bdd := ?_
      ft_nonneg := fun v => by rw [hFB]; positivity
      ft_cont := by
        have : cosFT (autocorr ψ) = fun v => cosFT ψ v ^ 2 := funext hFB
        rw [this]; exact hcont_ψ.pow 2
      ft_pos0 := by
        rw [hFB]
        have : cosFT ψ 0 = ∫ x, ψ x := by simp [cosFT]
        rw [this]; positivity
      ft_decay := ?_ }
  · -- bounded: continuous with compact support
    have hBs : HasCompactSupport (autocorr ψ) := by
      refine HasCompactSupport.intro (isCompact_closedBall (0 : V) ρ) fun x hx => ?_
      rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx
      exact autocorr_eq_zero hψsupp (by linarith)
    obtain ⟨M, hM⟩ := hBc.bounded_above_of_compact_support hBs
    exact ⟨M, fun x => by simpa [Real.norm_eq_abs] using hM x⟩
  · intro M
    obtain ⟨C, hC0, hC⟩ := hdec_ψ.nonneg_const M
    obtain ⟨C', hC0', hC'⟩ := hdec_ψ.nonneg_const 0
    refine ⟨C' * C, fun v => ?_⟩
    have h1 : |cosFT ψ v| ≤ C * (1 + ‖v‖) ^ (-M) := by
      have := hC v
      rwa [hFψ, Complex.norm_real, Real.norm_eq_abs] at this
    have h0 : |cosFT ψ v| ≤ C' := by
      have := hC' v
      rw [hFψ, Complex.norm_real, Real.norm_eq_abs] at this
      simpa using this
    rw [hFB, abs_pow, sq, mul_assoc]
    exact mul_le_mul h0 h1 (abs_nonneg _) hC0'

end GaussianLean

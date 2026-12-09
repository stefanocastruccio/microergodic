import Mathlib
import GaussianLean.FisherInformation.Evaluation

/-!
# Fisher information of path observations IV: a reproducing window for a bounded set
(paper: proof of Theorem `thm:fisher`(b), item 1: "Fix `ζ ∈ C_c^∞(ℝ^d)` with `ζ = 1` on `D`.
For `ψ ∈ L²(D)` we have `ψ = ζψ`, so `ψ̂ = (2π)^{-d} ψ̂ ⋆ ζ̂`")

For a bounded `U ⊆ V` we construct `Z : V → ℂ`, continuous and rapidly decreasing, with
`∫ e^{-i⟪η, t⟫} Z(η) dη = 1` for `t ∈ U`, hence `e_t ⋆ Z = e_t` for `t ∈ U` (`exists_reproducing_window`). In the paper's
notation `Z = (2π)^{-d} ζ̂`; here `Z = 𝓕 φ` (Mathlib's Fourier transform) for a smooth bump `φ` equal to `1` on a ball
containing `(2π)^{-1}U`, and the identity is Fourier inversion (`Continuous.fourierInv_fourier_eq`).
-/

open Real MeasureTheory Complex Metric
open scoped FourierTransform ContDiff RealInnerProductSpace

noncomputable section

set_option linter.unusedSectionVars false

namespace GaussianLean

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- `(e_t ⋆ Z)(x) = e_t(x) ∫ e^{-i⟪η, t⟫} Z(η) dη`. -/
lemma convAt_spectralExp (Z : V → ℂ) (t x : V) :
    convAt Z (spectralExp t) x = spectralExp t x * paperFT Z t := by
  unfold convAt paperFT
  have h := integral_sub_left_eq_self (fun η : V => spectralExp t (x - η) * Z η) (μ := volume) x
  simp only [sub_sub_cancel] at h
  rw [h, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun η => ?_)
  simp only [spectralExp]
  rw [inner_sub_left, ← mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  ring

/-- **A reproducing window for a bounded set**: there is a continuous, rapidly decreasing `Z` with
`e_t ⋆ Z = e_t` for every `t ∈ U`. -/
theorem exists_reproducing_window {U : Set V} (hU : Bornology.IsBounded U) :
    ∃ Z : V → ℂ, RapidDecay Z ∧ Continuous Z ∧
      ∀ t ∈ U, ∀ x, convAt Z (spectralExp t) x = spectralExp t x := by
  obtain ⟨R, hR⟩ := hU.subset_closedBall 0
  set r : ℝ := max R 0 / (2 * π) + 1
  have hr : 0 < r := by positivity
  let bump : ContDiffBump (0 : V) := ⟨r, r + 1, hr, by linarith⟩
  set φ : V → ℂ := fun w => (bump w : ℂ)
  have hφc : ContDiff ℝ ∞ φ := ofRealCLM.contDiff.comp bump.contDiff
  have hφs : HasCompactSupport φ := bump.hasCompactSupport.comp_left Complex.ofReal_zero
  have hφi : Integrable φ := hφc.continuous.integrable_of_hasCompactSupport hφs
  set Z : V → ℂ := 𝓕 φ
  have hZd : RapidDecay Z := fourier_rapidDecay hφc hφs
  have hZc : Continuous Z := (contDiff_fourier_of_compactSupport hφc hφs).continuous
  have hZi : Integrable Z := hZd.integrable hZc.aestronglyMeasurable
  refine ⟨Z, hZd, hZc, fun t ht x => ?_⟩
  rw [convAt_spectralExp, paperFT_eq_fourier]
  have hinv := hφc.continuous.fourierInv_fourier_eq hφi hZi
  have h2 : 𝓕 Z ((2 * π)⁻¹ • t) = φ (-((2 * π)⁻¹ • t)) := by
    rw [← congrFun hinv (-((2 * π)⁻¹ • t)), fourierInv_eq_fourier_neg, neg_neg]
  rw [h2]
  have hmem : -((2 * π)⁻¹ • t) ∈ closedBall (0 : V) bump.rIn := by
    rw [mem_closedBall, dist_zero_right, norm_neg, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by positivity)]
    have htR : ‖t‖ ≤ max R 0 := by
      have := hR ht
      rw [mem_closedBall, dist_zero_right] at this
      exact this.trans (le_max_left _ _)
    show (2 * π)⁻¹ * ‖t‖ ≤ r
    calc (2 * π)⁻¹ * ‖t‖ ≤ (2 * π)⁻¹ * max R 0 := by gcongr
      _ = max R 0 / (2 * π) := by ring
      _ ≤ r := by simp only [r]; linarith
  simp only [φ, bump.one_of_mem_closedBall hmem, Complex.ofReal_one, mul_one]

end GaussianLean

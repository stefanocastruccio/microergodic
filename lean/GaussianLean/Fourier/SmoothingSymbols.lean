import Mathlib
import GaussianLean.Fourier.HomogeneousSymbols

/-!
# Lemma `lem:smooth` (Smoothing preserves symbols), with the paper's hypotheses
(paper: Lemma `lem:smooth`)

The paper: let `g` be bounded with `|∂^a g(ω)| ≤ C|ω|^{-s-|a|}` for `|ω| ≥ 1`, `|a| ≤ 2`, `s > 0`. Then for `|k| ≥ 4`,
`v_g(k) = ∫ g(ω)|χ̂(ω-k)|² dω = ‖χ̂‖₂² g(k) + O(|k|^{-s-2})` and `|∇_k v_g(k)| ≤ C|k|^{-s-1}`.

Derived from `lem_smooth` (`GaussianLean/Fourier/Smoothing.lean`, which takes a decomposition `g = g₁ + g₂`) by the cutoff
`g₁ = (1-η₀)g`, `g₂ = η₀ g` with a smooth bump `η₀ = 1` on `|ω| ≤ 2`, `0` on `|ω| ≥ 3`.
Differences in form: derivatives are Fréchet derivatives (`|a| = 1, 2` ↔ `fderiv`, `fderiv (fderiv)`), required on
the open set `{|ω| > 1}`; the `a = 0` symbol bound and `s > 0` are not needed (`s > -1` suffices); `g` is assumed
measurable (implicit in the paper).
-/

open Real MeasureTheory Set Metric

noncomputable section

set_option linter.unusedSectionVars false

namespace GaussianLean

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- A continuous `G` with `G ω ≤ K|ω|^{-t}` for `|ω| > R` is `≤ C(1+|ω|)^{-t}` everywhere (`t ≥ 0`, `R ≥ 1`). -/
lemma sl_weight_bound {G : V → ℝ} (hG : Continuous G) {t K R : ℝ} (ht : 0 ≤ t) (hR : 1 ≤ R)
    (hK : ∀ ω : V, R < ‖ω‖ → G ω ≤ K * ‖ω‖ ^ (-t)) :
    ∃ C : ℝ, ∀ ω : V, G ω ≤ C * (1 + ‖ω‖) ^ (-t) := by
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : V) R).exists_bound_of_continuousOn hG.continuousOn
  refine weight_bound_of_continuous hG ht (K := |K| + |M| * R ^ t) fun ω hω => ?_
  have hp : 0 < ‖ω‖ := by linarith
  have hw : 0 < ‖ω‖ ^ (-t) := rpow_pos_of_pos hp _
  rcases lt_or_ge R ‖ω‖ with h | h
  · have := hK ω h
    have : K * ‖ω‖ ^ (-t) ≤ |K| * ‖ω‖ ^ (-t) := mul_le_mul_of_nonneg_right (le_abs_self _) hw.le
    have : 0 ≤ |M| * R ^ t * ‖ω‖ ^ (-t) :=
      mul_nonneg (mul_nonneg (abs_nonneg M) (rpow_nonneg (by linarith : (0:ℝ) ≤ R) t)) hw.le
    nlinarith
  · have hb : G ω ≤ |M| := (le_abs_self _).trans
      (by have := hM ω (by simpa using h); rw [Real.norm_eq_abs] at this; exact this.trans (le_abs_self M))
    have h1 : 1 ≤ R ^ t * ‖ω‖ ^ (-t) := by
      rw [rpow_neg hp.le, ← div_eq_mul_inv, one_le_div (rpow_pos_of_pos hp _)]
      exact rpow_le_rpow hp.le h ht
    have : |M| ≤ |M| * R ^ t * ‖ω‖ ^ (-t) := by
      rw [mul_assoc]; exact le_mul_of_one_le_right (abs_nonneg _) h1
    nlinarith [abs_nonneg K]

/-- **Lemma `lem:smooth`**, as in the paper (`v_g = locVar g χ̂`, `‖χ̂‖₂² = ∫|χ̂|²`). -/
theorem lem_smooth_paper {χ : V → ℝ} (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ) (hχs : HasCompactSupport χ)
    {g : V → ℝ} {C s : ℝ} (hs : 0 < s) (hgm : AEStronglyMeasurable g) (hgb : ∀ ω, |g ω| ≤ C)
    (hgd : ContDiffOn ℝ 2 g {ω | 1 < ‖ω‖})
    (hg1 : ∀ ω, 1 < ‖ω‖ → ‖fderiv ℝ g ω‖ ≤ C * ‖ω‖ ^ (-s - 1))
    (hg2 : ∀ ω, 1 < ‖ω‖ → ‖fderiv ℝ (fderiv ℝ g) ω‖ ≤ C * ‖ω‖ ^ (-s - 2)) :
    (∃ K, ∀ k : V, 4 ≤ ‖k‖ →
      |locVar g (paperFT fun t => (χ t : ℂ)) k - (∫ η, ‖paperFT (fun t => (χ t : ℂ)) η‖ ^ 2) * g k| ≤
        K * ‖k‖ ^ (-s - 2)) ∧
    (∃ K, ∀ k : V, 4 ≤ ‖k‖ → ∃ D : V →L[ℝ] ℝ, HasFDerivAt (locVar g (paperFT fun t => (χ t : ℂ))) D k ∧
      ‖D‖ ≤ K * ‖k‖ ^ (-s - 1)) := by
  have hχc : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun t => (χ t : ℂ)) := Complex.ofRealCLM.contDiff.comp hχ
  have hsc : HasCompactSupport (fun t => (χ t : ℂ)) := hχs.comp_left Complex.ofReal_zero
  obtain ⟨hW1, hWd, hWd', hWe⟩ := taperWindow_props hχc hsc
  set η₀ : ContDiffBump (0 : V) := ⟨2, 3, by norm_num, by norm_num⟩
  set g₁ : V → ℝ := fun ω => (1 - η₀ ω) * g ω
  set g₂ : V → ℝ := fun ω => η₀ ω * g ω
  have hU : IsOpen {ω : V | 1 < ‖ω‖} := isOpen_lt continuous_const continuous_norm
  have hU3 : IsOpen {ω : V | 3 < ‖ω‖} := isOpen_lt continuous_const continuous_norm
  have hfar : ∀ ω : V, 3 < ‖ω‖ → g₁ =ᶠ[nhds ω] g := fun ω hω =>
    Filter.eventually_of_mem (hU3.mem_nhds hω) fun y (hy : 3 < ‖y‖) => by
      have : η₀ y = 0 := η₀.zero_of_le_dist (by rw [dist_zero_right]; exact hy.le)
      simp [g₁, this]
  have hg₁ : ContDiff ℝ 2 g₁ := by
    rw [contDiff_iff_contDiffAt]; intro x
    rcases lt_or_ge 1 ‖x‖ with hx | hx
    · exact (contDiffAt_const.sub η₀.contDiff.contDiffAt).mul (hgd.contDiffAt (hU.mem_nhds hx))
    · have hev : g₁ =ᶠ[nhds x] fun _ => (0 : ℝ) := by
        refine Filter.mem_of_superset (ball_mem_nhds x (by norm_num : (0:ℝ) < 1)) fun y hy => ?_
        have hy' : y ∈ closedBall (0 : V) 2 := by
          rw [mem_closedBall, dist_zero_right]
          have := norm_le_of_mem_closedBall (ball_subset_closedBall (by simpa [dist_comm] using
            (mem_ball.1 hy) : y ∈ ball x 1))
          have h2 : ‖y‖ ≤ ‖x‖ + ‖y - x‖ := by
            calc ‖y‖ = ‖x + (y - x)‖ := by abel_nf
              _ ≤ _ := norm_add_le _ _
          have : ‖y - x‖ < 1 := by rw [← dist_eq_norm]; exact mem_ball.1 hy
          linarith
        have : η₀ y = 1 := η₀.one_of_mem_closedBall hy'
        simp [g₁, this]
      exact contDiffAt_const.congr_of_eventuallyEq hev
  have hη01 : ∀ ω, |1 - η₀ ω| ≤ 1 := fun ω => by
    rw [abs_le]; constructor <;> linarith [η₀.nonneg (x := ω), η₀.le_one (x := ω)]
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hgb 0)
  have h0 : ∀ ω, |g₁ ω| ≤ C := fun ω => by
    simp only [g₁, abs_mul]; nlinarith [hη01 ω, hgb ω, abs_nonneg (g ω), abs_nonneg (1 - η₀ ω)]
  obtain ⟨C₁, h1⟩ := sl_weight_bound (G := fun ω => ‖fderiv ℝ g₁ ω‖) (hg₁.continuous_fderiv (by norm_num)).norm
    (t := s + 1) (K := C) (by linarith) (by norm_num : (1:ℝ) ≤ 3) fun ω hω => by
      show _ ≤ _; rw [(hfar ω hω).fderiv_eq, show -(s + 1) = -s - 1 by ring]; exact hg1 ω (by linarith)
  obtain ⟨C₂, h2⟩ := sl_weight_bound (G := fun ω => ‖fderiv ℝ (fderiv ℝ g₁) ω‖)
    ((hg₁.fderiv_right (m := 1) (by norm_num)).continuous_fderiv (by norm_num)).norm
    (t := s + 2) (K := C) (by linarith) (by norm_num : (1:ℝ) ≤ 3) fun ω hω => by
      show _ ≤ _; rw [(hfar ω hω).fderiv.fderiv_eq, show -(s + 2) = -s - 2 by ring]
      exact hg2 ω (by linarith)
  have hg₂m : AEStronglyMeasurable g₂ := η₀.continuous.aestronglyMeasurable.mul hgm
  have hB : ∀ ω, |g₂ ω| ≤ C := fun ω => by
    simp only [g₂, abs_mul, abs_of_nonneg (η₀.nonneg (x := ω))]
    nlinarith [η₀.nonneg (x := ω), η₀.le_one (x := ω), hgb ω, abs_nonneg (g ω)]
  have hR : ∀ ω : V, 3 < ‖ω‖ → g₂ ω = 0 := fun ω hω => by
    have : η₀ ω = 0 := η₀.zero_of_le_dist (by rw [dist_zero_right]; exact hω.le)
    simp [g₂, this]
  obtain ⟨⟨K₁, hK₁⟩, ⟨K₂, hK₂⟩⟩ := lem_smooth (by linarith) hg₁ h0 h1 h2 hg₂m hB hR hW1 hWd hWd' hWe
  have hsum : (fun ω => g₁ ω + g₂ ω) = g := funext fun ω => by simp only [g₁, g₂]; ring
  have hloc : locVar g (paperFT fun t => (χ t : ℂ)) =
      smoothed (fun ω => g₁ ω + g₂ ω) (fun η => ‖paperFT (fun t => (χ t : ℂ)) η‖ ^ 2) := by
    rw [hsum]; funext k; exact locVar_eq_smoothed g _ k
  have hw : ∀ (a : ℝ) (k : V), 0 ≤ a → 4 ≤ ‖k‖ → (1 + ‖k‖) ^ (-a) ≤ ‖k‖ ^ (-a) := fun a k ha hk =>
    rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by linarith)
  refine ⟨⟨max K₁ 0, fun k hk => ?_⟩, ⟨max K₂ 0, fun k hk => ?_⟩⟩
  · have := hK₁ k (by linarith)
    rw [hloc, show g k = g₁ k + g₂ k by rw [← hsum], show -s - 2 = -(s + 2) by ring]
    calc _ ≤ K₁ * (1 + ‖k‖) ^ (-(s + 2)) := this
      _ ≤ max K₁ 0 * (1 + ‖k‖) ^ (-(s + 2)) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (rpow_nonneg (by positivity) _)
      _ ≤ _ := mul_le_mul_of_nonneg_left (hw _ k (by linarith) hk) (le_max_right _ _)
  · obtain ⟨D, hD, hDn⟩ := hK₂ k
    refine ⟨D, by rw [hloc]; exact hD, ?_⟩
    rw [show -s - 1 = -(s + 1) by ring]
    calc ‖D‖ ≤ K₂ * (1 + ‖k‖) ^ (-(s + 1)) := hDn
      _ ≤ max K₂ 0 * (1 + ‖k‖) ^ (-(s + 1)) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (rpow_nonneg (by positivity) _)
      _ ≤ _ := mul_le_mul_of_nonneg_left (hw _ k (by linarith) hk) (le_max_right _ _)

end GaussianLean

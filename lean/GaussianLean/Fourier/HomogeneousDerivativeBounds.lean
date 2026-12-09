import Mathlib
import GaussianLean.Fourier.TransformRescaling

/-!
# Generalized Cauchy, derivatives III: `lem:homog` for `‖D^k ĝ‖`, `k ≤ 2`, in the paper's convention

From the directional forms `lem_homog_paper_b1/_b2` (`Fourier.HomogeneousDerivatives`), via an orthonormal basis
(`norm_cmm_le_basis`), a global bound on the shell (continuity), and the rescaling `paperFT_iter_bound`:
`‖D^k \hat g(w)‖ ≤ K |w|^{-(s+d)-k}` on `|w| ≥ 1`, `k ≤ 2` (`near_paperFT_deriv_bound`), and `\hat g ∈ C²`.
-/

open Real Set Finset Metric MeasureTheory Filter
open scoped FourierTransform ContDiff

noncomputable section

set_option linter.unusedSectionVars false

namespace GaussianLean

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

lemma HomogHyp.moments (hn : 0 < Module.finrank ℝ V) {g : V → ℂ} {s C : ℝ} {L : ℕ}
    (ha : 0 < s + Module.finrank ℝ V) (h : HomogHyp g s C L) (n : ℕ) :
    Integrable (fun v => ‖v‖ ^ n * ‖g v‖) := by
  have hg := (h.integrable hn ha).1
  refine hg.norm.mono' (((continuous_norm.pow n).aestronglyMeasurable).mul hg.1.norm)
    (Eventually.of_forall fun x => ?_)
  rw [norm_mul, norm_norm, norm_pow, norm_norm]
  by_cases hx : 1 / 2 < ‖x‖
  · rw [h.supp x hx, norm_zero, mul_zero]
  · push Not at hx
    exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) (by linarith))

lemma HomogHyp.contDiff_fourier (hn : 0 < Module.finrank ℝ V) {g : V → ℂ} {s C : ℝ} {L : ℕ}
    (ha : 0 < s + Module.finrank ℝ V) (h : HomogHyp g s C L) : ContDiff ℝ 2 (𝓕 g) :=
  Real.contDiff_fourier (N := 2) fun n _ => h.moments hn ha n

lemma fderiv_fderiv_apply_eq {F : V → ℂ} (hF : ContDiff ℝ 2 F) (x v₁ v₂ : V) :
    fderiv ℝ (fun w => fderiv ℝ F w v₂) x v₁ = fderiv ℝ (fderiv ℝ F) x v₁ v₂ := by
  have hd : DifferentiableAt ℝ (fderiv ℝ F) x :=
    ((hF.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero) x
  rw [fderiv_clm_apply hd (differentiableAt_const v₂)]
  simp

/-- **`‖D^k 𝓕g(ξ)‖ ≤ K|ξ|^{-(s+d)-k}` on `|ξ| ≥ 1`, `k ≤ 2`.** -/
lemma near_fourier_deriv_far (hn : 0 < Module.finrank ℝ V) {g : V → ℂ} {s C : ℝ} {L : ℕ}
    (ha : 0 < s + Module.finrank ℝ V) (hL : s + 2 + Module.finrank ℝ V < L) (h : HomogHyp g s C L) :
    ∃ K, ∀ k ≤ 2, ∀ ξ : V, 1 ≤ ‖ξ‖ →
      ‖iteratedFDeriv ℝ k (𝓕 g) ξ‖ ≤ K * ‖ξ‖ ^ (-(s + Module.finrank ℝ V) - k) := by
  set b := stdOrthonormalBasis ℝ V
  have hF := h.contDiff_fourier hn ha
  obtain ⟨K0, hK0⟩ := lem_homog_paper hn ha (by linarith) h.supp h.cd h.bd
  choose K1 hK1 using fun v => lem_homog_paper_b1 hn ha (by linarith) h v
  choose K2 hK2 using fun v₁ v₂ => lem_homog_paper_b2 hn ha hL h v₁ v₂
  refine ⟨|K0| + ∑ r : Fin 1 → Fin (Module.finrank ℝ V), |K1 (b (r 0))| +
    ∑ r : Fin 2 → Fin (Module.finrank ℝ V), |K2 (b (r 0)) (b (r 1))|, fun k hk ξ hξ => ?_⟩
  have hX : 0 ≤ ‖ξ‖ ^ (-(s + Module.finrank ℝ V) - k) := by positivity
  have hS1 : 0 ≤ ∑ r : Fin 1 → Fin (Module.finrank ℝ V), |K1 (b (r 0))| := sum_nonneg fun _ _ => abs_nonneg _
  have hS2 : 0 ≤ ∑ r : Fin 2 → Fin (Module.finrank ℝ V), |K2 (b (r 0)) (b (r 1))| :=
    sum_nonneg fun _ _ => abs_nonneg _
  interval_cases k
  · rw [norm_iteratedFDeriv_zero]
    refine (hK0 ξ hξ).trans ?_
    rw [show -(s + (Module.finrank ℝ V : ℝ)) - ((0 : ℕ) : ℝ) = -(s + Module.finrank ℝ V) by simp]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    linarith [le_abs_self K0]
  · refine (norm_cmm_le_basis b _).trans ?_
    have e : ∀ r : Fin 1 → Fin (Module.finrank ℝ V),
        ‖iteratedFDeriv ℝ 1 (𝓕 g) ξ (fun i => b (r i))‖ ≤ |K1 (b (r 0))| *
          ‖ξ‖ ^ (-(s + Module.finrank ℝ V) - ((1 : ℕ) : ℝ)) := fun r => by
      rw [iteratedFDeriv_one_apply]
      refine (hK1 (b (r 0)) ξ hξ).trans (le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_right (le_abs_self _)
        (by positivity)))
      congr 2; push_cast; ring
    refine (sum_le_sum fun r _ => e r).trans ?_
    rw [← sum_mul]
    refine mul_le_mul_of_nonneg_right ?_ hX
    linarith [abs_nonneg K0]
  · refine (norm_cmm_le_basis b _).trans ?_
    have e : ∀ r : Fin 2 → Fin (Module.finrank ℝ V),
        ‖iteratedFDeriv ℝ 2 (𝓕 g) ξ (fun i => b (r i))‖ ≤ |K2 (b (r 0)) (b (r 1))| *
          ‖ξ‖ ^ (-(s + Module.finrank ℝ V) - ((2 : ℕ) : ℝ)) := fun r => by
      rw [iteratedFDeriv_two_apply, ← fderiv_fderiv_apply_eq hF]
      refine (hK2 (b (r 0)) (b (r 1)) ξ hξ).trans (le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_right
        (le_abs_self _) (by positivity)))
      congr 2; push_cast; ring
    refine (sum_le_sum fun r _ => e r).trans ?_
    rw [← sum_mul]
    refine mul_le_mul_of_nonneg_right ?_ hX
    linarith [abs_nonneg K0]

/-- **`lem:homog` with `k ≤ 2` derivatives, paper convention.** -/
theorem near_paperFT_deriv_bound (hn : 0 < Module.finrank ℝ V) {g : V → ℂ} {s C : ℝ} {L : ℕ}
    (ha : 0 < s + Module.finrank ℝ V) (hL : s + 2 + Module.finrank ℝ V < L) (h : HomogHyp g s C L) :
    ContDiff ℝ 2 (paperFT g) ∧ ∃ K, ∀ k ≤ 2, ∀ w : V, 1 ≤ ‖w‖ →
      ‖iteratedFDeriv ℝ k (paperFT g) w‖ ≤ K * ‖w‖ ^ (-(s + Module.finrank ℝ V) - k) := by
  have hF := h.contDiff_fourier hn ha
  refine ⟨by rw [paperFT_eq_comp]; exact hF.comp (scaleEquiv V).contDiff, ?_⟩
  obtain ⟨K, hK⟩ := near_fourier_deriv_far hn ha hL h
  have hcont : ∀ k ≤ 2, Continuous (iteratedFDeriv ℝ k (𝓕 g)) := fun k hk =>
    hF.continuous_iteratedFDeriv (by exact_mod_cast hk)
  choose B hB using fun k (hk : k ≤ 2) =>
    (isCompact_closedBall (0 : V) 1).exists_bound_of_continuousOn (hcont k hk).continuousOn
  refine ⟨(|K| + ∑ k ∈ Finset.range 3, if hk : k ≤ 2 then |B k hk| else 0) *
    (2 * π) ^ (s + Module.finrank ℝ V + 2), fun k hk w hw => ?_⟩
  set S := ∑ k ∈ Finset.range 3, if hk : k ≤ 2 then |B k hk| else 0
  have hS : 0 ≤ S := sum_nonneg fun j _ => by split_ifs <;> simp
  have hBk : |B k hk| ≤ S := by
    have := Finset.single_le_sum (f := fun j => if hj : j ≤ 2 then |B j hj| else 0)
      (fun j _ => by split_ifs <;> simp) (Finset.mem_range.2 (show k < 3 by omega))
    simpa [hk] using this
  set M := s + Module.finrank ℝ V + k
  have hM : 0 ≤ M := by positivity
  have hbound : ∀ ξ : V, (2 * π)⁻¹ ≤ ‖ξ‖ → ‖iteratedFDeriv ℝ k (𝓕 g) ξ‖ ≤ (|K| + S) * ‖ξ‖ ^ (-M) := by
    intro ξ hξ
    have hξ0 : 0 < ‖ξ‖ := lt_of_lt_of_le (by positivity) hξ
    rcases le_or_gt 1 ‖ξ‖ with h1 | h1
    · refine (hK k hk ξ h1).trans ?_
      rw [show -(s + (Module.finrank ℝ V : ℝ)) - k = -M by simp only [M]; ring]
      exact mul_le_mul_of_nonneg_right (by linarith [le_abs_self K]) (by positivity)
    · have hb := hB k hk ξ (by simpa using h1.le)
      have h1' : 1 ≤ ‖ξ‖ ^ (-M) := one_le_rpow_of_pos_of_le_one_of_nonpos hξ0 h1.le (by linarith)
      calc ‖iteratedFDeriv ℝ k (𝓕 g) ξ‖ ≤ |B k hk| := hb.trans (le_abs_self _)
        _ ≤ |K| + S := by linarith [abs_nonneg K]
        _ ≤ (|K| + S) * ‖ξ‖ ^ (-M) := le_mul_of_one_le_right (by positivity) h1'
  refine (paperFT_iter_bound hbound w hw).trans ?_
  have hk' : (k : ℝ) ≤ 2 := by exact_mod_cast hk
  rw [show -(s + (Module.finrank ℝ V : ℝ)) - k = -M by simp only [M]; ring, mul_assoc, mul_assoc]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (by positivity)) (by positivity)
  exact rpow_le_rpow_of_exponent_le (by linarith [Real.pi_gt_three]) (by simp only [M]; linarith)

end GaussianLean

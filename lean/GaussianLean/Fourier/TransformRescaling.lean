import Mathlib
import GaussianLean.CovarianceModels.GeneralizedCauchy

/-!
# Generalized Cauchy, derivatives I: basis bound for multilinear maps, rescaling `𝓕 → paperFT`

* `norm_cmm_le_basis`: `‖T‖ ≤ ∑_r ‖T(b_{r_1}, …, b_{r_k})‖` for an orthonormal basis `b`.
* `iteratedFDeriv_paperFT_norm_le`: `‖D^k \hat g(w)‖ ≤ (2π)^{-k} ‖D^k 𝓕 g((2π)^{-1} w)‖` (no regularity needed).
* `paperFT_iter_bound`: a bound `‖D^k 𝓕 g(ξ)‖ ≤ K|ξ|^{-M}` on `|ξ| ≥ (2π)^{-1}` gives
  `‖D^k \hat g(w)‖ ≤ K(2π)^M |w|^{-M}` on `|w| ≥ 1`.
-/

open Real Set Finset Metric MeasureTheory Filter
open scoped Nat FourierTransform

noncomputable section

set_option linter.unusedSectionVars false

namespace GaussianLean

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- Basis bound for the norm of a continuous multilinear map. -/
lemma norm_cmm_le_basis {ι : Type*} [Fintype ι] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (b : OrthonormalBasis ι ℝ V) {k : ℕ} (T : ContinuousMultilinearMap ℝ (fun _ : Fin k => V) E) :
    ‖T‖ ≤ ∑ r : Fin k → ι, ‖T (fun i => b (r i))‖ := by
  refine T.opNorm_le_bound (Finset.sum_nonneg fun _ _ => norm_nonneg _) fun m => ?_
  have hm : m = fun i => ∑ j, (inner ℝ (b j) (m i)) • b j := funext fun i => (b.sum_repr' (m i)).symm
  nth_rewrite 1 [hm]
  rw [T.map_sum, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ => ?_)
  rw [T.map_smul_univ, norm_smul, mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  rw [norm_prod]
  refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => ?_
  rw [Real.norm_eq_abs]
  refine (abs_real_inner_le_norm _ _).trans ?_
  rw [b.orthonormal.1 (r i), one_mul]

/-- The rescaling `w ↦ (2π)^{-1} w` as a continuous linear equivalence. -/
def scaleEquiv (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] : V ≃L[ℝ] V :=
  ContinuousLinearEquiv.smulLeft (Units.mk0 ((2 * π)⁻¹ : ℝ) (by positivity))

lemma scaleEquiv_apply (w : V) : scaleEquiv V w = (2 * π)⁻¹ • w := rfl

lemma paperFT_eq_comp (g : V → ℂ) : paperFT g = 𝓕 g ∘ scaleEquiv V := by
  funext w; rw [paperFT_eq_fourier]; rfl

lemma iteratedFDeriv_paperFT_norm_le (g : V → ℂ) (k : ℕ) (w : V) :
    ‖iteratedFDeriv ℝ k (paperFT g) w‖ ≤ ‖iteratedFDeriv ℝ k (𝓕 g) ((2 * π)⁻¹ • w)‖ := by
  have h := (scaleEquiv V).iteratedFDerivWithin_comp_right (𝓕 g) uniqueDiffOn_univ
    (mem_univ (scaleEquiv V w)) k
  rw [preimage_univ, iteratedFDerivWithin_univ, iteratedFDerivWithin_univ] at h
  rw [paperFT_eq_comp, h]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  refine mul_le_of_le_one_right (norm_nonneg _) (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
    fun _ _ => ?_)
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  show ‖(scaleEquiv V) x‖ ≤ 1 * ‖x‖
  rw [scaleEquiv_apply, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have : (2 * π)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Real.pi_gt_three])
  exact mul_le_mul_of_nonneg_right this (norm_nonneg _)

lemma paperFT_iter_bound {g : V → ℂ} {K M : ℝ} {k : ℕ}
    (hK : ∀ ξ : V, (2 * π)⁻¹ ≤ ‖ξ‖ → ‖iteratedFDeriv ℝ k (𝓕 g) ξ‖ ≤ K * ‖ξ‖ ^ (-M)) :
    ∀ w : V, 1 ≤ ‖w‖ → ‖iteratedFDeriv ℝ k (paperFT g) w‖ ≤ K * (2 * π) ^ M * ‖w‖ ^ (-M) := by
  intro w hw
  have h2π : (0 : ℝ) < 2 * π := by positivity
  have hn : ‖(2 * π)⁻¹ • w‖ = (2 * π)⁻¹ * ‖w‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have h1 : (2 * π)⁻¹ ≤ ‖(2 * π)⁻¹ • w‖ := by rw [hn]; nlinarith [inv_pos.2 h2π]
  refine (iteratedFDeriv_paperFT_norm_le g k w).trans ((hK _ h1).trans (le_of_eq ?_))
  rw [hn, mul_rpow (by positivity) (by positivity), inv_rpow h2π.le, rpow_neg h2π.le, inv_inv]
  ring

end GaussianLean

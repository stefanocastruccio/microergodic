import Mathlib
import Microergodic.Grid.OneStepFacts
import Microergodic.Theorem4.LogMean
import GaussianLean.GaussianMeasures.RectangularImages

/-!
# The field `mean` of `GridPilotFacts`, reduced to the deterministic expansion of `log v^h_k`
(paper: proof of Lemma `lem:gridpilot`: "By Lemma `lem:alias` applied to the jet terms of `f`,
`v^h_k = ‖χ̂‖²|k|^{-2β}{c_0(θ,k/|k|) + |u|^{2β}Ψ^c_0(u)}{1 + O(|k|^{-min(γ₁,2)})}` … `log(v^h_{2k}/v^h_k) =
-2β log 2 + O(|u|^{2β}) + O(|k|^{-min(γ₁,2)})`", and of Lemma `lem:pilot`, "Mean": "`E log|X_k|² = log v_k - γ_E +
O(|k|^{-M})`")

* `integral_log_normSq_coefVal`: for `x ~ N(0, S)` and `X = ∑_t w_tx_t` with `4|Π| ≤ v`, `v = E|X|²`, `Π = EX²`,
  `|E log|X|² - log v - c_E| ≤ 4|Π|/v` (the bivariate lemma of `Theorem4.LogMean` applied to the law `N(0, S_w)` of
  `(Re X, Im X)`, `GaussianMeasures.RectangularImages`);
* `GridLogVarRatio`: **the deterministic expansion** `log v^h_{2k} - log v^h_k = -2β log 2 + O(|k|^{-m}) +
  O((h|k|)^{2β})` on `𝓡''_M` (the remaining analytic content of `mean`: Lemma `lem:smooth` with rate for the
  gridded variance, i.e. the smoothing of the window to second order, and Lemma `lem:alias` for the jet terms of `f`);
-/

open MeasureTheory ProbabilityTheory Filter Matrix GaussianLean Finset Metric Asymptotics
open scoped Real Topology ENNReal

namespace Microergodic

set_option linter.unusedSectionVars false

variable {d J : ℕ}

/-- **`E log|X|² = log v + c_E + O(|Π|/v)`** for `X = ∑_t w_tx_t`, `x ~ N(0, S)`. -/
theorem integral_log_normSq_coefVal {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef) (w : Fin n → ℂ)
    (hv : 0 < (coefCov S w w).re) (hε : 4 * ‖coefPCov S w w‖ ≤ (coefCov S w w).re) :
    |∫ x, Real.log (Complex.normSq (coefVal w x.ofLp)) ∂(multivariateGaussian 0 S) -
      Real.log (coefCov S w w).re - logConstE| ≤ 4 * (‖coefPCov S w w‖ / (coefCov S w w).re) := by
  have hST : Sᵀ = S := hS.1
  set A := coefMat w
  set S2 := A * S * Aᵀ
  have hS2 : S2.PosSemidef := by
    simpa [conjTranspose_eq_transpose_of_trivial] using hS.mul_mul_conjTranspose_same A
  obtain ⟨hvv, hbd⟩ := coefMat_cov_bounds hST w
  have hm : Measurable fun y : EuclideanSpace ℝ (Fin 2) => Real.log (‖y‖ ^ 2) :=
    Real.measurable_log.comp (continuous_norm.pow 2).measurable
  have e : ∫ x, Real.log (Complex.normSq (coefVal w x.ofLp)) ∂(multivariateGaussian 0 S) =
      ∫ y, Real.log (‖y‖ ^ 2) ∂(multivariateGaussian 0 S2) := by
    rw [← map_multivariateGaussian_rect S A hS, integral_map (rectCLM A).continuous.aemeasurable
      hm.aestronglyMeasurable]
    exact integral_congr_ae (Eventually.of_forall fun x => congrArg Real.log (norm_rectCLM_coefMat_sq w x).symm)
  rw [e]
  have hv2 : 0 < S2 0 0 + S2 1 1 := by rw [hvv]; exact hv
  have hε2 : 2 * (|S2 0 0 - S2 1 1| + 2 * |S2 0 1|) ≤ S2 0 0 + S2 1 1 := by rw [hvv]; linarith
  have h := integral_log_normSq_multivariateGaussian hS2 hv2 hε2
  rw [hvv] at h
  refine h.trans ?_
  rw [mul_div_assoc', mul_div_assoc', div_le_div_iff_of_pos_right hv]
  linarith

/-- **The deterministic expansion of `log v^h_k` on `𝓡''_M`** (analytic hypothesis, narrowing the field `mean`
of `GridPilotFacts`): `log v^h_{2k} - log v^h_k = -2β log 2 + O(|k|^{-m}) + O((h|k|)^{2β})`. -/
def GridLogVarRatio (D : GridDesign d J) (f : Freq d → ℝ) (β m η : ℝ) : Prop :=
  ∃ C, ∀ᶠ N in atTop, ∀ k ∈ D.ratioSet η N,
    |Real.log (coefVar (D.S f N) (D.w N) (k + k)) - Real.log (coefVar (D.S f N) (D.w N) k) + 2 * β * Real.log 2| ≤
      C * (‖freqPt D.L k‖ ^ (-m) + (D.h N * ‖freqPt D.L k‖) ^ (2 * β))

lemma sqrt_rpow_neg' {a t : ℝ} (ha : 0 ≤ a) : √(a ^ (-t)) = a ^ (-(t / 2)) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul ha]; congr 1; ring

namespace GridModelD

variable {D : GridDesign d J} {f : Freq d → ℝ} {μ : Fin (J + 1) → ℝ} {bF eF ℓ : ℝ → Fin (J + 1) → Freq d → ℝ}
  {𝓑 : Set ℝ} {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR : ℝ} (M : GridModelD D f μ bF eF ℓ 𝓑 β γ γR)
include M

/-- `|E log|X^h_k|² - log v^h_k - c_E| ≤ 4√(|p_{kk}|²)` when `16|p_{kk}|² ≤ 1`. -/
lemma integral_logXE_sub (N : ℕ) {k : Fin d → ℤ} (hk : k ∈ D.K N)
    (hp : 4 * √(pSq (D.S f N) (D.w N) k k) ≤ 1) :
    |∫ y, D.logXE N k y ∂(multivariateGaussian 0 (D.S f N)) - Real.log (coefVar (D.S f N) (D.w N) k) - logConstE| ≤
      4 * √(pSq (D.S f N) (D.w N) k k) := by
  have hv := M.P.positivity.var_pos N k hk
  have hpq : √(pSq (D.S f N) (D.w N) k k) = ‖coefPCov (D.S f N) (D.w N k) (D.w N k)‖ /
      (coefCov (D.S f N) (D.w N k) (D.w N k)).re := by
    have hv' : coefVar (D.S f N) (D.w N) k = (coefCov (D.S f N) (D.w N k) (D.w N k)).re := rfl
    rw [pSq, ← hv', Real.sqrt_div (sq_nonneg _), Real.sqrt_mul_self hv.le, Real.sqrt_sq (norm_nonneg _)]
  have hv' : 0 < (coefCov (D.S f N) (D.w N k) (D.w N k)).re := hv
  have hε : 4 * ‖coefPCov (D.S f N) (D.w N k) (D.w N k)‖ ≤ (coefCov (D.S f N) (D.w N k) (D.w N k)).re := by
    rw [hpq, mul_div_assoc', div_le_one hv'] at hp; exact hp
  have h := integral_log_normSq_coefVal (M.S_psd N) (D.w N k) hv' hε
  rw [hpq]
  exact h

end GridModelD

end Microergodic

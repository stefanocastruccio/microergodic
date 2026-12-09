import Mathlib
import GaussianLean.Lattice.Peetre
import GaussianLean.Fourier.FourierDecay

/-!
# Localized Fourier analysis V: Lemma `lem:smooth` (Smoothing preserves symbols)
(paper: Lemma `lem:smooth` and its proof)

The paper: let `g` be bounded with `|∂^a g(ω)| ≤ C|ω|^{-s-|a|}` for `|ω| ≥ 1`, `|a| ≤ 2`, `s > 0`. Then for `|k| ≥ 4`,
`v_g(k) := ∫ g(ω)|χ̂(ω-k)|² dω = ‖χ̂‖² g(k) + O(|k|^{-s-2})` and `|∇_k v_g(k)| ≤ C|k|^{-s-1}`.

We write `v_g(k) = ∫ g(k+η) W(η) dη` with a general window `W` (in the paper `W = |χ̂|²`, which is even, smooth and
rapidly decreasing, with `∫ W = ‖χ̂‖²`) and split `g = g₁ + g₂` where
* `g₁` is `C²` on all of `ℝ^d`, bounded, with **global** symbol bounds
  `‖Dg₁(ω)‖ ≤ C(1+|ω|)^{-s-1}`, `‖D²g₁(ω)‖ ≤ C(1+|ω|)^{-s-2}`;
* `g₂` is bounded, measurable and supported in a ball `|ω| ≤ R` (no smoothness at all).
(For the paper's `g`, `g₁ = (1-η₀)g`, `g₂ = η₀ g` with a smooth cutoff `η₀`; for the cut-off homogeneous terms `p_i`
of the paper `g₂ = 0`.)

The proof here is *simpler than the paper's*: instead of splitting the integral at `|η| = |k|/2` and Taylor-expanding
only near `k`, we Taylor-expand everywhere and control the second derivative along the segment `[k, k+η]` by
Peetre's inequality, `(1+|k+tη|)^{-s-2} ≤ (1+|η|)^{|s+2|}(1+|k|)^{-s-2}`; the moments of `W` absorb `(1+|η|)^{|s+2|+2}`.
The linear term vanishes because `W` is even. The gradient is obtained by differentiating under the integral sign
(`hasFDerivAt_integral_of_dominated_of_fderiv_le`) and bounded in the same way.

## Main results
* `taylor2_bound`: `|g(k+η) - g(k) - Dg(k)η| ≤ B‖η‖²` if `‖D²g‖ ≤ B` on `[k, k+η]`.
* `smoothing_value`: `|v_{g₁}(k) - (∫W) g₁(k)| ≤ K (1+|k|)^{-s-2}` for all `k`.
* `smoothing_grad`: `v_{g₁}` is differentiable, `∇v_{g₁}(k) = ∫ W(η) Dg₁(k+η) dη`, and `‖∇v_{g₁}(k)‖ ≤ K(1+|k|)^{-s-1}`.
* `smoothing_compact_value`, `smoothing_compact_grad`: the compactly supported part contributes `O((1+|k|)^{-M})`
  to `v_g` and to its gradient, for every `M`.
* `lem_smooth`: the lemma for `g = g₁ + g₂`, for `|k| > R`.
-/

open Real MeasureTheory Set Metric

noncomputable section

set_option linter.unusedSectionVars false

namespace GaussianLean

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- The smoothed symbol `v_g(k) = ∫ g(k+η) W(η) dη`. -/
def smoothed (g W : V → ℝ) (k : V) : ℝ := ∫ η, g (k + η) * W η

lemma norm_sub_le_of_mem_segment {k η x : V} (hx : x ∈ segment ℝ k (k + η)) : ‖x - k‖ ≤ ‖η‖ := by
  rw [segment_eq_image'] at hx
  obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := hx
  simp only [add_sub_cancel_left, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht0]
  calc t * ‖η‖ ≤ 1 * ‖η‖ := mul_le_mul_of_nonneg_right ht1 (norm_nonneg _)
    _ = ‖η‖ := one_mul _

/-- **Second-order Taylor bound** along a segment. -/
theorem taylor2_bound {g : V → ℝ} (hg : ContDiff ℝ 2 g) (k η : V) {B : ℝ}
    (hB : ∀ x ∈ segment ℝ k (k + η), ‖fderiv ℝ (fderiv ℝ g) x‖ ≤ B) :
    |g (k + η) - g k - fderiv ℝ g k η| ≤ B * ‖η‖ ^ 2 := by
  have hconv : Convex ℝ (segment ℝ k (k + η)) := convex_segment _ _
  have hk : k ∈ segment ℝ k (k + η) := left_mem_segment _ _ _
  have hkη : k + η ∈ segment ℝ k (k + η) := right_mem_segment _ _ _
  have hd1 : Differentiable ℝ g := hg.differentiable (by norm_num)
  have hd2 : Differentiable ℝ (fderiv ℝ g) :=
    (hg.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  -- `‖Dg(x) - Dg(k)‖ ≤ B ‖η‖` on the segment
  have hDg : ∀ x ∈ segment ℝ k (k + η), ‖fderiv ℝ g x - fderiv ℝ g k‖ ≤ B * ‖η‖ := by
    intro x hx
    have := hconv.norm_image_sub_le_of_norm_fderiv_le (fun y _ => hd2 y) hB hk hx
    have hB0 : 0 ≤ B := le_trans (norm_nonneg (fderiv ℝ (fderiv ℝ g) k)) (hB k hk)
    exact this.trans (mul_le_mul_of_nonneg_left (norm_sub_le_of_mem_segment hx) hB0)
  -- `h(x) = g(x) - Dg(k) x`
  set L := fderiv ℝ g k
  have hh : ∀ x ∈ segment ℝ k (k + η),
      HasFDerivWithinAt (fun y => g y - L y) (fderiv ℝ g x - L) (segment ℝ k (k + η)) x :=
    fun x _ => ((hd1 x).hasFDerivAt.sub L.hasFDerivAt).hasFDerivWithinAt
  have := hconv.norm_image_sub_le_of_norm_hasFDerivWithin_le hh hDg hk hkη
  rw [Real.norm_eq_abs, add_sub_cancel_left] at this
  have e : g (k + η) - L (k + η) - (g k - L k) = g (k + η) - g k - L η := by
    rw [map_add]; ring
  rw [e] at this
  calc |g (k + η) - g k - L η| ≤ B * ‖η‖ * ‖η‖ := this
    _ = B * ‖η‖ ^ 2 := by ring

/-- Peetre along a segment: `(1+|x|)^{-r} ≤ (1+|η|)^{|r|} (1+|k|)^{-r}` for `x ∈ [k, k+η]`. -/
lemma peetre_segment {k η x : V} (hx : x ∈ segment ℝ k (k + η)) (r : ℝ) :
    (1 + ‖x‖) ^ (-r) ≤ (1 + ‖η‖) ^ |r| * (1 + ‖k‖) ^ (-r) := by
  calc (1 + ‖x‖) ^ (-r) ≤ (1 + ‖x - k‖) ^ |r| * (1 + ‖k‖) ^ (-r) := peetre_rpow_abs x k r
    _ ≤ (1 + ‖η‖) ^ |r| * (1 + ‖k‖) ^ (-r) := by
      apply mul_le_mul_of_nonneg_right _ (rpow_nonneg (by positivity) _)
      exact rpow_le_rpow (by positivity) (by linarith [norm_sub_le_of_mem_segment hx]) (abs_nonneg r)

/-- Integrability of `(1+|η|)^p W(η)` for a continuous rapidly decreasing `W`. -/
lemma integrable_weight_mul {W : V → ℝ} (hWc : Continuous W) (hWd : RapidDecay W) (p : ℝ) :
    Integrable (fun η : V => (1 + ‖η‖) ^ p * W η) := by
  refine (hWd.mul_weight p).integrable (Continuous.aestronglyMeasurable ?_)
  exact ((continuous_const.add continuous_norm).rpow_const
    (fun w => Or.inl (one_add_norm_pos w).ne')).mul hWc

lemma integrable_weight_mul_abs {W : V → ℝ} (hWc : Continuous W) (hWd : RapidDecay W) (p : ℝ) :
    Integrable (fun η : V => (1 + ‖η‖) ^ p * |W η|) := by
  have := (integrable_weight_mul hWc hWd p).abs
  refine this.congr (Filter.Eventually.of_forall fun η => ?_)
  simp only [abs_mul, abs_of_pos (rpow_pos_of_pos (one_add_norm_pos η) p)]

/-- The linear term integrates to zero against an even window. -/
lemma integral_linear_even {W : V → ℝ} (hWe : ∀ η, W (-η) = W η) (L : V →L[ℝ] ℝ) :
    ∫ η, L η * W η = 0 := by
  have h : ∫ η, L η * W η = ∫ η, L (-η) * W (-η) := (integral_neg_eq_self _ _).symm
  simp only [map_neg, hWe, neg_mul, integral_neg] at h
  linarith

/-- **Lemma `lem:smooth`, value part, smooth piece**: `|v_{g₁}(k) - (∫W) g₁(k)| ≤ K(1+|k|)^{-s-2}` for all `k`. -/
theorem smoothing_value {g : V → ℝ} (hg : ContDiff ℝ 2 g) {C₀ C₂ s : ℝ} (h0 : ∀ ω, |g ω| ≤ C₀)
    (h2 : ∀ ω, ‖fderiv ℝ (fderiv ℝ g) ω‖ ≤ C₂ * (1 + ‖ω‖) ^ (-(s + 2)))
    {W : V → ℝ} (hWc : Continuous W) (hWd : RapidDecay W) (hWe : ∀ η, W (-η) = W η) :
    ∃ K, ∀ k, |smoothed g W k - (∫ η, W η) * g k| ≤ K * (1 + ‖k‖) ^ (-(s + 2)) := by
  set p := |s + 2| + 2
  set I := ∫ η : V, (1 + ‖η‖) ^ p * |W η|
  refine ⟨max C₂ 0 * I, fun k => ?_⟩
  set C₂' := max C₂ 0
  have hgc : Continuous g := hg.continuous
  have hWint : Integrable W := by simpa using integrable_weight_mul hWc hWd 0
  have hint1 : Integrable (fun η => g (k + η) * W η) :=
    hWint.bdd_mul (c := C₀) ((hgc.comp (continuous_const.add continuous_id)).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun η => by rw [Real.norm_eq_abs]; exact h0 _)
  have hint2 : Integrable (fun η => g k * W η) := hWint.const_mul _
  set L := fderiv ℝ g k
  have hint3 : Integrable (fun η => L η * W η) := by
    have hb := (integrable_weight_mul_abs hWc hWd 1).const_mul ‖L‖
    refine hb.mono' ((L.continuous.mul hWc).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun η => ?_)
    rw [Real.norm_eq_abs, abs_mul, rpow_one]
    calc |L η| * |W η| ≤ ‖L‖ * ‖η‖ * |W η| :=
          mul_le_mul_of_nonneg_right (by rw [← Real.norm_eq_abs]; exact L.le_opNorm η) (abs_nonneg _)
      _ ≤ ‖L‖ * ((1 + ‖η‖) * |W η|) := by
          rw [mul_assoc]; apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
          exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
  have hlin := integral_linear_even hWe L
  have e : smoothed g W k - (∫ η, W η) * g k =
      ∫ η, (g (k + η) - g k - L η) * W η := by
    have : (fun η => (g (k + η) - g k - L η) * W η) =
        fun η => (g (k + η) * W η - g k * W η) - L η * W η := by funext η; ring
    have a1 : ∫ η, (g (k + η) * W η - g k * W η - L η * W η) =
        (∫ η, (g (k + η) * W η - g k * W η)) - ∫ η, L η * W η := integral_sub (hint1.sub hint2) hint3
    have a2 : ∫ η, (g (k + η) * W η - g k * W η) =
        (∫ η, g (k + η) * W η) - ∫ η, g k * W η := integral_sub hint1 hint2
    rw [this, a1, a2, hlin, integral_const_mul, smoothed]
    ring
  rw [e]
  have hpt : ∀ η, ‖(g (k + η) - g k - L η) * W η‖ ≤
      (C₂' * (1 + ‖k‖) ^ (-(s + 2))) * ((1 + ‖η‖) ^ p * |W η|) := by
    intro η
    have hB : ∀ x ∈ segment ℝ k (k + η), ‖fderiv ℝ (fderiv ℝ g) x‖ ≤
        C₂' * ((1 + ‖η‖) ^ |s + 2| * (1 + ‖k‖) ^ (-(s + 2))) := by
      intro x hx
      calc ‖fderiv ℝ (fderiv ℝ g) x‖ ≤ C₂ * (1 + ‖x‖) ^ (-(s + 2)) := h2 x
        _ ≤ C₂' * (1 + ‖x‖) ^ (-(s + 2)) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (rpow_nonneg (by positivity) _)
        _ ≤ C₂' * ((1 + ‖η‖) ^ |s + 2| * (1 + ‖k‖) ^ (-(s + 2))) :=
            mul_le_mul_of_nonneg_left (peetre_segment hx _) (le_max_right _ _)
    have ht := taylor2_bound hg k η hB
    rw [Real.norm_eq_abs, abs_mul]
    have hη2 : ‖η‖ ^ 2 ≤ (1 + ‖η‖) ^ (2 : ℝ) := by
      rw [rpow_two]; exact pow_le_pow_left₀ (norm_nonneg _) (by linarith) 2
    have hpe : (1 + ‖η‖) ^ |s + 2| * (1 + ‖η‖) ^ (2 : ℝ) = (1 + ‖η‖) ^ p := by
      rw [← rpow_add (one_add_norm_pos η)]
    have hA : 0 ≤ C₂' * (1 + ‖k‖) ^ (-(s + 2)) :=
      mul_nonneg (le_max_right _ _) (rpow_nonneg (by positivity) _)
    calc |g (k + η) - g k - L η| * |W η|
        ≤ (C₂' * ((1 + ‖η‖) ^ |s + 2| * (1 + ‖k‖) ^ (-(s + 2))) * ‖η‖ ^ 2) * |W η| :=
          mul_le_mul_of_nonneg_right ht (abs_nonneg _)
      _ = (C₂' * (1 + ‖k‖) ^ (-(s + 2))) * ((1 + ‖η‖) ^ |s + 2| * ‖η‖ ^ 2) * |W η| := by ring
      _ ≤ (C₂' * (1 + ‖k‖) ^ (-(s + 2))) * ((1 + ‖η‖) ^ |s + 2| * (1 + ‖η‖) ^ (2 : ℝ)) * |W η| := by
          gcongr
      _ = (C₂' * (1 + ‖k‖) ^ (-(s + 2))) * ((1 + ‖η‖) ^ p * |W η|) := by rw [hpe]; ring
  have := norm_integral_le_of_norm_le ((integrable_weight_mul_abs hWc hWd p).const_mul _)
    (Filter.Eventually.of_forall hpt)
  rw [Real.norm_eq_abs, integral_const_mul] at this
  calc _ ≤ _ := this
    _ = C₂' * I * (1 + ‖k‖) ^ (-(s + 2)) := by ring

/-- **Lemma `lem:smooth`, gradient part, smooth piece**: `v_{g₁}` is differentiable with
`∇v_{g₁}(k) = ∫ W(η) Dg₁(k+η) dη` and `‖∇v_{g₁}(k)‖ ≤ K(1+|k|)^{-s-1}` (for `s + 1 ≥ 0`). -/
theorem smoothing_grad {g : V → ℝ} (hg : ContDiff ℝ 2 g) {C₀ C₁ s : ℝ} (hs : 0 ≤ s + 1)
    (h0 : ∀ ω, |g ω| ≤ C₀)
    (h1 : ∀ ω, ‖fderiv ℝ g ω‖ ≤ C₁ * (1 + ‖ω‖) ^ (-(s + 1)))
    {W : V → ℝ} (hWc : Continuous W) (hWd : RapidDecay W) :
    ∃ K, ∀ k, HasFDerivAt (smoothed g W) (∫ η, W η • fderiv ℝ g (k + η)) k ∧
      ‖∫ η, W η • fderiv ℝ g (k + η)‖ ≤ K * (1 + ‖k‖) ^ (-(s + 1)) := by
  set C₁' := max C₁ 0
  set I := ∫ η : V, (1 + ‖η‖) ^ |s + 1| * |W η|
  refine ⟨C₁' * I, fun k => ⟨?_, ?_⟩⟩
  · have hgc : Continuous g := hg.continuous
    have hd1 : Differentiable ℝ g := hg.differentiable (by norm_num)
    have hDc : Continuous (fderiv ℝ g) := hg.continuous_fderiv (by norm_num)
    have hWint : Integrable W := by simpa using integrable_weight_mul hWc hWd 0
    have hbound : ∀ x, ‖fderiv ℝ g x‖ ≤ C₁' := by
      intro x
      calc ‖fderiv ℝ g x‖ ≤ C₁ * (1 + ‖x‖) ^ (-(s + 1)) := h1 x
        _ ≤ C₁' * (1 + ‖x‖) ^ (-(s + 1)) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (rpow_nonneg (by positivity) _)
        _ ≤ C₁' * 1 := by
            apply mul_le_mul_of_nonneg_left _ (le_max_right _ _)
            exact rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg x]) (by linarith)
        _ = C₁' := mul_one _
    have hC0 : 0 ≤ C₁' := le_max_right _ _
    unfold smoothed
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := volume) (s := univ)
      (F := fun x η => g (x + η) * W η) (F' := fun x η => W η • fderiv ℝ g (x + η))
      (bound := fun η => C₁' * |W η|) (x₀ := k) Filter.univ_mem ?_ ?_ ?_ ?_ ?_ ?_
    · exact Filter.Eventually.of_forall fun x =>
        ((hgc.comp (continuous_const.add continuous_id)).mul hWc).aestronglyMeasurable
    · exact hWint.bdd_mul (c := C₀) ((hgc.comp (continuous_const.add continuous_id)).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun η => by rw [Real.norm_eq_abs]; exact h0 _)
    · exact (hWc.smul (hDc.comp (continuous_const.add continuous_id))).aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun η x _ => ?_
      rw [norm_smul, Real.norm_eq_abs, mul_comm]
      exact mul_le_mul_of_nonneg_right (hbound _) (abs_nonneg _)
    · exact hWint.abs.const_mul _
    · refine Filter.Eventually.of_forall fun η x _ => ?_
      have hcomp : HasFDerivAt (fun y => g (y + η)) (fderiv ℝ g (x + η)) x := by
        have := (hd1 (x + η)).hasFDerivAt.comp x ((hasFDerivAt_id x).add_const η)
        simpa [Function.comp_def] using this
      exact hcomp.mul_const (W η)
  · have hpt : ∀ η, ‖W η • fderiv ℝ g (k + η)‖ ≤
        (C₁' * (1 + ‖k‖) ^ (-(s + 1))) * ((1 + ‖η‖) ^ |s + 1| * |W η|) := by
      intro η
      rw [norm_smul, Real.norm_eq_abs]
      have hp := peetre_rpow_abs (k + η) k (s + 1)
      rw [add_sub_cancel_left] at hp
      calc |W η| * ‖fderiv ℝ g (k + η)‖ ≤ |W η| * (C₁' * (1 + ‖k + η‖) ^ (-(s + 1))) := by
            apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
            exact (h1 _).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
              (rpow_nonneg (by positivity) _))
        _ ≤ |W η| * (C₁' * ((1 + ‖η‖) ^ |s + 1| * (1 + ‖k‖) ^ (-(s + 1)))) := by
            gcongr
        _ = _ := by ring
    have := norm_integral_le_of_norm_le ((integrable_weight_mul_abs hWc hWd |s + 1|).const_mul _)
      (Filter.Eventually.of_forall hpt)
    rw [integral_const_mul] at this
    calc _ ≤ _ := this
      _ = C₁' * I * (1 + ‖k‖) ^ (-(s + 1)) := by ring

/-! ### The compactly supported part -/

lemma smoothed_eq_shift (g W : V → ℝ) (k : V) :
    smoothed g W k = ∫ ω, g ω * W (ω - k) := by
  unfold smoothed
  have := integral_add_left_eq_self (μ := (volume : Measure V)) (fun ω => g ω * W (ω - k)) k
  simpa using this

/-- Peetre on a ball: `(1+|ω-k|)^{-M} ≤ (1+R)^M (1+|k|)^{-M}` for `|ω| ≤ R`, `M ≥ 0`. -/
lemma weight_shift_ball {M R : ℝ} (hM : 0 ≤ M) {ω : V} (hω : ‖ω‖ ≤ R) (k : V) :
    (1 + ‖ω - k‖) ^ (-M) ≤ (1 + R) ^ M * (1 + ‖k‖) ^ (-M) := by
  have h := peetre_rpow_abs (ω - k) (-k) M
  rw [sub_neg_eq_add, sub_add_cancel, norm_neg, abs_of_nonneg hM] at h
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (rpow_nonneg (by positivity) _))
  exact rpow_le_rpow (by positivity) (by linarith) hM

/-- A bounded `g` supported in `closedBall 0 R`, times a function `h` with `‖h(ω-k)‖ ≤ C(1+|ω-k|)^{-M}`,
integrates to `O((1+|k|)^{-M})`. -/
lemma norm_integral_compact_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : V → ℝ} {B R M C : ℝ} (hM : 0 ≤ M) (hB : ∀ ω, |g ω| ≤ B)
    (hR : ∀ ω, R < ‖ω‖ → g ω = 0) {h : V → E} (hC : ∀ η, ‖h η‖ ≤ C * (1 + ‖η‖) ^ (-M))
    (hC0 : 0 ≤ C) (k : V) :
    ‖∫ ω, g ω • h (ω - k)‖ ≤
      (B * C * (1 + R) ^ M * volume.real (closedBall (0 : V) R)) * (1 + ‖k‖) ^ (-M) := by
  set K0 := B * C * (1 + R) ^ M
  have hpt : ∀ ω, ‖g ω • h (ω - k)‖ ≤
      (closedBall (0 : V) R).indicator (fun _ => K0 * (1 + ‖k‖) ^ (-M)) ω := by
    intro ω
    by_cases hω : ω ∈ closedBall (0 : V) R
    · rw [indicator_of_mem hω, norm_smul, Real.norm_eq_abs]
      have hωR : ‖ω‖ ≤ R := by simpa using hω
      have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB ω)
      have hR0 : 0 ≤ R := (norm_nonneg _).trans hωR
      calc |g ω| * ‖h (ω - k)‖ ≤ B * (C * (1 + ‖ω - k‖) ^ (-M)) :=
            mul_le_mul (hB ω) (hC _) (norm_nonneg _) hB0
        _ ≤ B * (C * ((1 + R) ^ M * (1 + ‖k‖) ^ (-M))) := by
            gcongr
            exact weight_shift_ball hM hωR k
        _ = K0 * (1 + ‖k‖) ^ (-M) := by ring
    · have hω' : R < ‖ω‖ := by simpa using hω
      rw [indicator_of_notMem hω, hR ω hω', zero_smul, norm_zero]
  have hint : Integrable ((closedBall (0 : V) R).indicator (fun _ => K0 * (1 + ‖k‖) ^ (-M))) :=
    (integrable_indicator_iff measurableSet_closedBall).2
      (integrableOn_const (measure_closedBall_lt_top (x := (0 : V)) (r := R)).ne)
  have := norm_integral_le_of_norm_le hint (Filter.Eventually.of_forall hpt)
  rw [integral_indicator_const _ measurableSet_closedBall, smul_eq_mul] at this
  calc _ ≤ _ := this
    _ = _ := by ring

/-- **Compact part, value**: `|v_{g₂}(k)| ≤ K_M (1+|k|)^{-M}` for every `M ≥ 0`. -/
theorem smoothing_compact_value {g : V → ℝ} {B R : ℝ} (hB : ∀ ω, |g ω| ≤ B)
    (hR : ∀ ω, R < ‖ω‖ → g ω = 0) {W : V → ℝ} (hWd : RapidDecay W) {M : ℝ} (hM : 0 ≤ M) :
    ∃ K, ∀ k, |smoothed g W k| ≤ K * (1 + ‖k‖) ^ (-M) := by
  obtain ⟨C, hC0, hC⟩ := hWd.nonneg_const M
  refine ⟨B * C * (1 + R) ^ M * volume.real (closedBall (0 : V) R), fun k => ?_⟩
  rw [smoothed_eq_shift, ← Real.norm_eq_abs]
  have := norm_integral_compact_le (E := ℝ) hM hB hR (h := W) hC hC0 k
  simpa [smul_eq_mul] using this

/-- **Compact part, gradient**: if `W` is `C¹` with rapidly decreasing derivative, then `v_{g₂}` is differentiable,
`∇v_{g₂}(k) = -∫ g₂(ω) DW(ω-k) dω`, and `‖∇v_{g₂}(k)‖ ≤ K_M (1+|k|)^{-M}`. -/
theorem smoothing_compact_grad {g : V → ℝ} (hgm : AEStronglyMeasurable g) {B R : ℝ}
    (hB : ∀ ω, |g ω| ≤ B) (hR : ∀ ω, R < ‖ω‖ → g ω = 0) {W : V → ℝ} (hW1 : ContDiff ℝ 1 W)
    (hWdec : RapidDecay W) (hWd' : RapidDecay (fderiv ℝ W)) {M : ℝ} (hM : 0 ≤ M) :
    ∃ K, ∀ k, HasFDerivAt (smoothed g W) (-∫ ω, g ω • fderiv ℝ W (ω - k)) k ∧
      ‖∫ ω, g ω • fderiv ℝ W (ω - k)‖ ≤ K * (1 + ‖k‖) ^ (-M) := by
  obtain ⟨C, hC0, hC⟩ := hWd'.nonneg_const M
  obtain ⟨C', hC0', hC'⟩ := hWd'.nonneg_const 0
  refine ⟨B * C * (1 + R) ^ M * volume.real (closedBall (0 : V) R), fun k => ⟨?_,
    norm_integral_compact_le hM hB hR hC hC0 k⟩⟩
  have hWc : Continuous W := hW1.continuous
  have hDW : Continuous (fderiv ℝ W) := hW1.continuous_fderiv (by norm_num)
  have hWd : Differentiable ℝ W := hW1.differentiable (by norm_num)
  have hfun : smoothed g W = fun x => ∫ ω, g ω * W (ω - x) := funext (smoothed_eq_shift g W)
  rw [hfun, ← integral_neg]
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  set bnd : V → ℝ := (closedBall (0 : V) R).indicator (fun _ => B * C')
  have hbnd : Integrable bnd :=
    (integrable_indicator_iff measurableSet_closedBall).2
      (integrableOn_const (measure_closedBall_lt_top (x := (0 : V)) (r := R)).ne)
  have hgsupp : ∀ ω, |g ω| ≤ (closedBall (0 : V) R).indicator (fun _ => B) ω := by
    intro ω
    by_cases hω : ω ∈ closedBall (0 : V) R
    · rw [indicator_of_mem hω]; exact hB ω
    · rw [indicator_of_notMem hω, hR ω (by simpa using hω), abs_zero]
  have hgint : Integrable g := by
    refine ((integrable_indicator_iff measurableSet_closedBall).2
      (integrableOn_const (measure_closedBall_lt_top (x := (0 : V)) (r := R)).ne)).mono' hgm
      (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs]; exact hgsupp ω
  have hWint : Integrable (fun ω => W (ω - k)) :=
    ((integrable_weight_mul hWc hWdec 0).congr (Filter.Eventually.of_forall fun η => by simp)).comp_sub_right k
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := volume) (s := univ)
    (F := fun x ω => g ω * W (ω - x)) (F' := fun x ω => -(g ω • fderiv ℝ W (ω - x)))
    (bound := bnd) (x₀ := k) Filter.univ_mem ?_ ?_ ?_ ?_ hbnd ?_
  · exact Filter.Eventually.of_forall fun x =>
      hgm.mul (hWc.comp (continuous_id.sub continuous_const)).aestronglyMeasurable
  · exact hWint.bdd_mul (c := B) hgm (Filter.Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs]; exact hB ω)
  · exact (hgm.smul (hDW.comp (continuous_id.sub continuous_const)).aestronglyMeasurable).neg
  · refine Filter.Eventually.of_forall fun ω x _ => ?_
    rw [norm_neg, norm_smul, Real.norm_eq_abs]
    have h1 := hC' (ω - x)
    simp only [neg_zero, rpow_zero, mul_one] at h1
    by_cases hω : ω ∈ closedBall (0 : V) R
    · simp only [bnd, indicator_of_mem hω]
      exact mul_le_mul (hB ω) h1 (norm_nonneg _) hB0
    · simp only [bnd, indicator_of_notMem hω, hR ω (by simpa using hω), abs_zero, zero_mul, le_refl]
  · refine Filter.Eventually.of_forall fun ω x _ => ?_
    have hsub : HasFDerivAt (fun y : V => ω - y) (-ContinuousLinearMap.id ℝ V) x :=
      (hasFDerivAt_id x).const_sub ω
    have hcomp := (hWd (ω - x)).hasFDerivAt.comp x hsub
    have hmul := hcomp.const_mul (g ω)
    have e : -(g ω • fderiv ℝ W (ω - x)) =
        g ω • (fderiv ℝ W (ω - x)).comp (-ContinuousLinearMap.id ℝ V) := by
      ext v; simp
    rw [e]
    exact hmul

/-! ### Assembly: Lemma `lem:smooth` for `g = g₁ + g₂` -/

/-- **Lemma `lem:smooth`.** Let `g = g₁ + g₂` with `g₁ ∈ C²` bounded with global symbol bounds of order `s`
(`s + 1 ≥ 0`), and `g₂` bounded, measurable, vanishing for `|ω| > R`. Let the window `W` be even, `C¹`, with `W` and
`DW` rapidly decreasing. Then
* `|v_g(k) - (∫W) g(k)| ≤ K (1+|k|)^{-s-2}` for `|k| > R`, and
* `v_g` is differentiable everywhere with `‖∇v_g(k)‖ ≤ K'(1+|k|)^{-s-1}`. -/
theorem lem_smooth {g₁ g₂ : V → ℝ} {C₀ C₁ C₂ B R s : ℝ} (hs : 0 ≤ s + 1)
    (hg₁ : ContDiff ℝ 2 g₁) (h0 : ∀ ω, |g₁ ω| ≤ C₀)
    (h1 : ∀ ω, ‖fderiv ℝ g₁ ω‖ ≤ C₁ * (1 + ‖ω‖) ^ (-(s + 1)))
    (h2 : ∀ ω, ‖fderiv ℝ (fderiv ℝ g₁) ω‖ ≤ C₂ * (1 + ‖ω‖) ^ (-(s + 2)))
    (hg₂m : AEStronglyMeasurable g₂) (hB : ∀ ω, |g₂ ω| ≤ B) (hR : ∀ ω, R < ‖ω‖ → g₂ ω = 0)
    {W : V → ℝ} (hW1 : ContDiff ℝ 1 W) (hWd : RapidDecay W) (hWd' : RapidDecay (fderiv ℝ W))
    (hWe : ∀ η, W (-η) = W η) :
    (∃ K, ∀ k, R < ‖k‖ →
      |smoothed (fun ω => g₁ ω + g₂ ω) W k - (∫ η, W η) * (g₁ k + g₂ k)| ≤
        K * (1 + ‖k‖) ^ (-(s + 2))) ∧
    (∃ K, ∀ k, ∃ D : V →L[ℝ] ℝ, HasFDerivAt (smoothed (fun ω => g₁ ω + g₂ ω) W) D k ∧
      ‖D‖ ≤ K * (1 + ‖k‖) ^ (-(s + 1))) := by
  have hWc : Continuous W := hW1.continuous
  have hsplit : smoothed (fun ω => g₁ ω + g₂ ω) W = fun k => smoothed g₁ W k + smoothed g₂ W k := by
    funext k
    have hWint : Integrable (fun ω => W (ω - k)) :=
      ((integrable_weight_mul hWc hWd 0).congr
        (Filter.Eventually.of_forall fun η => by simp)).comp_sub_right k
    have i1 : Integrable (fun ω => g₁ ω * W (ω - k)) :=
      hWint.bdd_mul (c := C₀) hg₁.continuous.aestronglyMeasurable
        (Filter.Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact h0 ω)
    have i2 : Integrable (fun ω => g₂ ω * W (ω - k)) :=
      hWint.bdd_mul (c := B) hg₂m
        (Filter.Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hB ω)
    rw [smoothed_eq_shift, smoothed_eq_shift, smoothed_eq_shift, ← integral_add i1 i2]
    congr 1; funext ω; ring
  have hs2 : (0 : ℝ) ≤ s + 2 := by linarith
  obtain ⟨K₁, hK₁⟩ := smoothing_value hg₁ h0 h2 hWc hWd hWe
  obtain ⟨K₂, hK₂⟩ := smoothing_compact_value hB hR hWd hs2
  obtain ⟨K₃, hK₃⟩ := smoothing_grad hg₁ hs h0 h1 hWc hWd
  obtain ⟨K₄, hK₄⟩ := smoothing_compact_grad hg₂m hB hR hW1 hWd hWd' hs
  refine ⟨⟨K₁ + K₂, fun k hk => ?_⟩, ⟨K₃ + K₄, fun k => ?_⟩⟩
  · rw [hsplit, hR k hk, add_zero]
    have := hK₁ k
    have := hK₂ k
    calc |smoothed g₁ W k + smoothed g₂ W k - (∫ η, W η) * g₁ k|
        = |(smoothed g₁ W k - (∫ η, W η) * g₁ k) + smoothed g₂ W k| := by ring_nf
      _ ≤ |smoothed g₁ W k - (∫ η, W η) * g₁ k| + |smoothed g₂ W k| := abs_add_le _ _
      _ ≤ K₁ * (1 + ‖k‖) ^ (-(s + 2)) + K₂ * (1 + ‖k‖) ^ (-(s + 2)) := add_le_add ‹_› ‹_›
      _ = (K₁ + K₂) * (1 + ‖k‖) ^ (-(s + 2)) := by ring
  · obtain ⟨hd₁, hn₁⟩ := hK₃ k
    obtain ⟨hd₂, hn₂⟩ := hK₄ k
    refine ⟨_, by rw [hsplit]; exact hd₁.add hd₂, ?_⟩
    calc ‖(∫ η, W η • fderiv ℝ g₁ (k + η)) + -∫ ω, g₂ ω • fderiv ℝ W (ω - k)‖
        ≤ ‖∫ η, W η • fderiv ℝ g₁ (k + η)‖ + ‖∫ ω, g₂ ω • fderiv ℝ W (ω - k)‖ := by
          rw [← norm_neg (∫ ω, g₂ ω • fderiv ℝ W (ω - k))]; exact norm_add_le _ _
      _ ≤ K₃ * (1 + ‖k‖) ^ (-(s + 1)) + K₄ * (1 + ‖k‖) ^ (-(s + 1)) := add_le_add hn₁ hn₂
      _ = (K₃ + K₄) * (1 + ‖k‖) ^ (-(s + 1)) := by ring

/-! ### The paper's window `W = |χ̂|²` -/

open Complex in
/-- For a real taper, `χ̂(-η) = conj χ̂(η)`. -/
lemma paperFT_neg_real (χr : V → ℝ) (η : V) :
    paperFT (fun t => (χr t : ℂ)) (-η) = (starRingEnd ℂ) (paperFT (fun t => (χr t : ℂ)) η) := by
  unfold paperFT
  rw [← integral_conj]
  congr 1; funext t
  rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
  congr 2
  simp [inner_neg_right, map_neg, Complex.conj_ofReal, Complex.conj_I]

/-- The window `W = |χ̂|²` of the paper for a real `χ ∈ C_c^∞`: even, smooth, and `W`, `DW` rapidly decreasing. -/
theorem taperWindow_props {χr : V → ℝ} (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun t => (χr t : ℂ)))
    (hs : HasCompactSupport (fun t => (χr t : ℂ))) :
    let W : V → ℝ := fun η => ‖paperFT (fun t => (χr t : ℂ)) η‖ ^ 2
    ContDiff ℝ 1 W ∧ RapidDecay W ∧ RapidDecay (fderiv ℝ W) ∧ (∀ η, W (-η) = W η) := by
  intro W
  set A := paperFT (fun t => (χr t : ℂ))
  have hA := paperFT_rapidDecay hχ hs
  have hA1 := paperFT_iteratedFDeriv_rapidDecay hχ hs 1
  have hAs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) A := contDiff_paperFT hχ hs
  have hAd : Differentiable ℝ A := hAs.differentiable (by simp)
  obtain ⟨C0, hC00, hC0⟩ := hA.nonneg_const 0
  have hA0 : ∀ η, ‖A η‖ ≤ C0 := fun η => by simpa using hC0 η
  refine ⟨(hAs.norm_sq ℂ).of_le (by exact_mod_cast le_top), ?_, ?_, ?_⟩
  · intro M
    obtain ⟨C, hC00', hC⟩ := hA.nonneg_const M
    refine ⟨C0 * C, fun w => ?_⟩
    rw [norm_pow, norm_norm, sq, mul_assoc]
    exact mul_le_mul (hA0 w) (hC w) (norm_nonneg _) hC00
  · intro M
    obtain ⟨C, hC00', hC⟩ := hA1.nonneg_const M
    refine ⟨2 * C0 * C, fun w => ?_⟩
    have hder := (hAd w).hasFDerivAt.norm_sq
    rw [hder.fderiv]
    calc ‖2 • (innerSL ℝ (A w)).comp (fderiv ℝ A w)‖
        ≤ 2 * (‖A w‖ * ‖fderiv ℝ A w‖) := by
          rw [show (2 • (innerSL ℝ (A w)).comp (fderiv ℝ A w) : V →L[ℝ] ℝ) =
              (2 : ℝ) • (innerSL ℝ (A w)).comp (fderiv ℝ A w) by rw [two_smul, two_smul],
            norm_smul, Real.norm_ofNat]
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
          exact mul_le_mul_of_nonneg_right (by rw [innerSL_apply_norm]) (norm_nonneg _)
      _ ≤ 2 * (C0 * (C * (1 + ‖w‖) ^ (-M))) := by
          gcongr
          · exact hA0 w
          · rw [← norm_iteratedFDeriv_one]; exact hC w
      _ = 2 * C0 * C * (1 + ‖w‖) ^ (-M) := by ring
  · intro η
    simp only [W]
    rw [paperFT_neg_real, Complex.norm_conj]

end GaussianLean

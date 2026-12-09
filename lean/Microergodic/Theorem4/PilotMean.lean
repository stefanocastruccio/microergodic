import Mathlib
import Microergodic.Theorem4.LogMean

/-!
# The field `mean` of `PilotCore` / `RatioPilotCore` from the expansion of `log v_k`
(paper: proof of Lemma `lem:pilot`, "Mean" and "Deterministic part"; proof of Lemma
`lem:ratiopilot`: "`E log|X_k|² = log v_k - γ_E + O(|k|^{-M})`, … `E log(|X_{2k}|²/|X_k|²) = -2β log 2 + O(|k|^{-min(γ₁,2)})`")

`E log|X_k|² = log v_k + c_E + O(|k|^{-M})` is proved (`ContModelPaper.integral_logX_sub` with Lemma `lem:loc`,
`|Π_{kk}| ≤ C(1+2|k|)^{-M}v_k`). What remains of `mean` is the **deterministic** expansion of `log v_k`
(the paper's "Deterministic part": Lemma `lem:smooth` with rates applied to the cut-off jet terms of `f`):

* `LogVarExpansion D f β m`: `log v_k = c - 2β log|k| + O(|k|^{-m})` (isotropic case);
* `LogVarRatio D f β m`: `log v_{2k} - log v_k = -2β log 2 + O(|k|^{-m})` (any direction).

Main results: `ContModelPaper.pilot_mean`, `ContModelPaper.ratio_mean` (the fields `mean`), for `m ≥ 0`.
-/

open MeasureTheory ProbabilityTheory Filter Set GaussianLean
open scoped Real Topology

namespace Microergodic

set_option linter.unusedSectionVars false

variable {d J : ℕ}

/-- **Deterministic part of Lemma `lem:pilot`** (isotropic case): `log v_k = c - 2β log|k| + O(|k|^{-m})`,
`v_k = ∫ f|χ̂(·-k)|²`. -/
def LogVarExpansion (D : ContDesign d J) (f : Freq d → ℝ) (β m : ℝ) : Prop :=
  ∃ c C : ℝ, ∀ k : Fin d → ℤ, D.K₀ ≤ ‖freqPt D.L k‖ →
    |Real.log (locVar f D.A (freqPt D.L k)) - (c - 2 * β * D.logK k)| ≤ C * ‖freqPt D.L k‖ ^ (-m)

/-- **Deterministic part of Lemma `lem:ratiopilot`**: `log v_{2k} - log v_k = -2β log 2 + O(|k|^{-m})`. -/
def LogVarRatio (D : ContDesign d J) (f : Freq d → ℝ) (β m : ℝ) : Prop :=
  ∃ C : ℝ, ∀ k : Fin d → ℤ, D.K₀ ≤ ‖freqPt D.L k‖ →
    |Real.log (locVar f D.A (freqPt D.L (k + k))) - Real.log (locVar f D.A (freqPt D.L k)) + 2 * β * Real.log 2| ≤
      C * ‖freqPt D.L k‖ ^ (-m)

/-- A bound for `|k| ≥ R₀` extends to `|k| ≥ K₀` (finitely many lattice points in between). -/
lemma bound_of_far {L K₀ m : ℝ} (hL : 0 < L) (hK : 0 < K₀) (hm : 0 ≤ m) (g : (Fin d → ℤ) → ℝ) {R₀ C₁ : ℝ}
    (hR₀ : K₀ ≤ R₀) (hfar : ∀ k, R₀ ≤ ‖freqPt L k‖ → |g k| ≤ C₁ * ‖freqPt L k‖ ^ (-m)) :
    ∃ C, ∀ k, K₀ ≤ ‖freqPt L k‖ → |g k| ≤ C * ‖freqPt L k‖ ^ (-m) := by
  classical
  set F := freqSet d L K₀ R₀
  set T := F ∪ F.image Neg.neg
  have hR0 : 0 < R₀ := lt_of_lt_of_le hK hR₀
  refine ⟨|C₁| + (∑ l ∈ T, |g l|) * R₀ ^ m, fun k hk => ?_⟩
  have hx : 0 < ‖freqPt L k‖ := lt_of_lt_of_le hK hk
  have hp : 0 < ‖freqPt L k‖ ^ (-m) := Real.rpow_pos_of_pos hx _
  have hS0 : 0 ≤ ∑ l ∈ T, |g l| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  rcases le_or_gt R₀ ‖freqPt L k‖ with hfk | hnk
  · refine (hfar k hfk).trans ?_
    have : C₁ ≤ |C₁| + (∑ l ∈ T, |g l|) * R₀ ^ m := by
      linarith [le_abs_self C₁, mul_nonneg hS0 (Real.rpow_nonneg hR0.le m)]
    exact mul_le_mul_of_nonneg_right this hp.le
  · have hkT : k ∈ T := by
      have hk0 : k ≠ 0 := by
        rintro rfl
        have h0 : freqPt L (0 : Fin d → ℤ) = 0 := by ext i; simp [freqPt]
        have : ‖freqPt L (0 : Fin d → ℤ)‖ = 0 := by rw [h0, norm_zero]
        linarith
      rcases lexPos_or_lexPos_neg hk0 with h | h
      · exact Finset.mem_union_left _ ((mem_freqSet hL).2 ⟨h, hk, hnk.le⟩)
      · refine Finset.mem_union_right _ (Finset.mem_image.2 ⟨-k, (mem_freqSet hL).2 ⟨h, ?_, ?_⟩, neg_neg k⟩)
        · rw [freqPt_neg, norm_neg]; exact hk
        · rw [freqPt_neg, norm_neg]; exact hnk.le
    have h1 : |g k| ≤ ∑ l ∈ T, |g l| :=
      Finset.single_le_sum (f := fun l => |g l|) (fun _ _ => abs_nonneg _) hkT
    have h2 : 1 ≤ R₀ ^ m * ‖freqPt L k‖ ^ (-m) := by
      rw [Real.rpow_neg hx.le, ← div_eq_mul_inv, one_le_div (Real.rpow_pos_of_pos hx _)]
      exact Real.rpow_le_rpow hx.le hnk.le hm
    calc |g k| ≤ ∑ l ∈ T, |g l| := h1
      _ ≤ (∑ l ∈ T, |g l|) * (R₀ ^ m * ‖freqPt L k‖ ^ (-m)) := le_mul_of_one_le_right hS0 h2
      _ ≤ (|C₁| + (∑ l ∈ T, |g l|) * R₀ ^ m) * ‖freqPt L k‖ ^ (-m) := by
        rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (by linarith [abs_nonneg C₁]) hp.le

namespace ContModelPaper

variable {D : ContDesign d J} {f : Freq d → ℝ} {μ : Fin (J + 1) → ℝ} {e : Fin (J + 1) → Freq d → ℝ}
  {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR : ℝ} (M : ContModelPaper D f μ e β γ γR)
include M

variable [IsFiniteMeasure (spectralMeasure volume f)]

/-- `|Π_{kk}|/v_k ≤ K(1+2|k|)^{-(m+1)}` (Lemma `lem:loc`). -/
lemma pseudo_ratio_le (m : ℝ) (hm : 0 ≤ m) :
    ∃ K ≥ 0, ∀ κ : Freq d, ‖pseudoCov f D.A κ κ‖ / locVar f D.A κ ≤ K * (1 + ‖κ + κ‖) ^ (-(m + 1)) := by
  obtain ⟨-, -, ⟨K, hK⟩⟩ := M.loc_taper (Mw := m + 1) (by linarith)
  refine ⟨max K 0, le_max_right _ _, fun κ => ?_⟩
  have hv := M.locVar_pos κ
  have h := hK κ κ
  rw [Real.sqrt_mul_self hv.le] at h
  rw [div_le_iff₀ hv]
  refine h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _)
    (Real.rpow_nonneg (by positivity) _)) hv.le)
/-- **`E log|X_k|² = log v_k + c_E + O(|k|^{-m})`**, for all `|k| ≥ K₀` (`m ≥ 0`). -/
theorem logX_mean_sub (m : ℝ) (hm : 0 ≤ m) :
    ∃ C, ∀ k : Fin d → ℤ, D.K₀ ≤ ‖freqPt D.L k‖ →
      |∫ ω, D.logX (spectralMeasure volume f) k ω ∂(gaussianField (spectralMeasure volume f)) -
        Real.log (locVar f D.A (freqPt D.L k)) - logConstE| ≤ C * ‖freqPt D.L k‖ ^ (-m) := by
  obtain ⟨K, hK0, hK⟩ := M.pseudo_ratio_le m hm
  refine bound_of_far M.L_pos M.K0_pos hm _ (R₀ := max D.K₀ (2 * K + 1)) (C₁ := 4 * K) (le_max_left _ _)
    fun k hk => ?_
  set x := ‖freqPt D.L k‖
  have hx0 : 0 < x := lt_of_lt_of_le (by positivity) ((le_max_right _ _).trans hk)
  have hxx : ‖freqPt D.L k + freqPt D.L k‖ = 2 * x := by
    rw [← two_smul ℝ (freqPt D.L k), norm_smul, Real.norm_two]
  have hr := hK (freqPt D.L k)
  rw [hxx] at hr
  have hb1 : (1 + 2 * x) ^ (-(m + 1)) ≤ (1 + 2 * x)⁻¹ := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have hb2 : (1 + 2 * x) ^ (-(m + 1)) ≤ x ^ (-m) := by
    calc (1 + 2 * x) ^ (-(m + 1)) ≤ (1 + 2 * x) ^ (-m) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      _ ≤ x ^ (-m) := Real.rpow_le_rpow_of_nonpos hx0 (by linarith) (by linarith)
  have hv := M.locVar_pos (freqPt D.L k)
  have hsmall : 4 * ‖pseudoCov f D.A (freqPt D.L k) (freqPt D.L k)‖ ≤ locVar f D.A (freqPt D.L k) := by
    have h1 : ‖pseudoCov f D.A (freqPt D.L k) (freqPt D.L k)‖ / locVar f D.A (freqPt D.L k) ≤
        K * (1 + 2 * x)⁻¹ := hr.trans (mul_le_mul_of_nonneg_left hb1 hK0)
    have h2 : K * (1 + 2 * x)⁻¹ ≤ 1 / 4 := by
      rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
      have : 2 * K + 1 ≤ x := (le_max_right _ _).trans hk
      linarith
    have := h1.trans h2
    rw [div_le_iff₀ hv] at this; linarith
  refine (M.integral_logX_sub k hsmall).trans ?_
  have := hr.trans (mul_le_mul_of_nonneg_left hb2 hK0)
  linarith
/-- **The field `mean` of `PilotCore`** from `LogVarExpansion`. -/
theorem pilot_mean {m : ℝ} (hm : 0 ≤ m) (H : LogVarExpansion D f β m) :
    ∃ c C, ∀ k, D.K₀ ≤ ‖freqPt D.L k‖ →
      |∫ ω, D.logX (spectralMeasure volume f) k ω ∂(gaussianField (spectralMeasure volume f)) -
        (c - 2 * β * D.logK k)| ≤ C * ‖freqPt D.L k‖ ^ (-m) := by
  obtain ⟨c, C₁, hC₁⟩ := H
  obtain ⟨C₂, hC₂⟩ := M.logX_mean_sub m hm
  refine ⟨c + logConstE, C₂ + C₁, fun k hk => ?_⟩
  have h1 := hC₁ k hk
  have h2 := hC₂ k hk
  calc |∫ ω, D.logX (spectralMeasure volume f) k ω ∂(gaussianField (spectralMeasure volume f)) -
        (c + logConstE - 2 * β * D.logK k)|
      = |(∫ ω, D.logX (spectralMeasure volume f) k ω ∂(gaussianField (spectralMeasure volume f)) -
          Real.log (locVar f D.A (freqPt D.L k)) - logConstE) +
          (Real.log (locVar f D.A (freqPt D.L k)) - (c - 2 * β * D.logK k))| := by ring_nf
    _ ≤ _ := (abs_add_le _ _).trans (by rw [add_mul]; exact add_le_add h2 h1)
/-- **The field `mean` of `RatioPilotCore`** from `LogVarRatio`. -/
theorem ratio_mean {m : ℝ} (hm : 0 ≤ m) (H : LogVarRatio D f β m) :
    ∃ C, ∀ k, D.K₀ ≤ ‖freqPt D.L k‖ →
      |∫ ω, D.logX (spectralMeasure volume f) (k + k) ω ∂(gaussianField (spectralMeasure volume f)) -
        ∫ ω, D.logX (spectralMeasure volume f) k ω ∂(gaussianField (spectralMeasure volume f)) +
          2 * β * Real.log 2| ≤ C * ‖freqPt D.L k‖ ^ (-m) := by
  obtain ⟨C₁, hC₁⟩ := H
  obtain ⟨C₂, hC₂⟩ := M.logX_mean_sub m hm
  have hm' : 0 < (2 : ℝ) ^ (-m) := by positivity
  have hle : (2 : ℝ) ^ (-m) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by linarith)
  refine ⟨|C₂| + C₂ + C₁, fun k hk => ?_⟩
  have hx0 : 0 < ‖freqPt D.L k‖ := lt_of_lt_of_le M.K0_pos hk
  have h2k : ‖freqPt D.L (k + k)‖ = 2 * ‖freqPt D.L k‖ := by
    rw [← freqPt_add', ← two_smul ℝ (freqPt D.L k), norm_smul, Real.norm_two]
  have hk2 : D.K₀ ≤ ‖freqPt D.L (k + k)‖ := by rw [h2k]; linarith
  have a := hC₂ (k + k) hk2
  have b := hC₂ k hk
  have c := hC₁ k hk
  rw [h2k, Real.mul_rpow (by norm_num) hx0.le] at a
  have a' : C₂ * (2 ^ (-m) * ‖freqPt D.L k‖ ^ (-m)) ≤ |C₂| * ‖freqPt D.L k‖ ^ (-m) := by
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hx0.le _)
    calc C₂ * 2 ^ (-m) ≤ |C₂| * 2 ^ (-m) := mul_le_mul_of_nonneg_right (le_abs_self _) hm'.le
      _ ≤ |C₂| * 1 := mul_le_mul_of_nonneg_left hle (abs_nonneg _)
      _ = |C₂| := mul_one _
  set A := ∫ ω, D.logX (spectralMeasure volume f) (k + k) ω ∂(gaussianField (spectralMeasure volume f))
  set B := ∫ ω, D.logX (spectralMeasure volume f) k ω ∂(gaussianField (spectralMeasure volume f))
  set v2 := Real.log (locVar f D.A (freqPt D.L (k + k)))
  set v1 := Real.log (locVar f D.A (freqPt D.L k))
  have e : A - B + 2 * β * Real.log 2 = (A - v2 - logConstE) - (B - v1 - logConstE) +
      (v2 - v1 + 2 * β * Real.log 2) := by ring
  rw [e]
  calc |(A - v2 - logConstE) - (B - v1 - logConstE) + (v2 - v1 + 2 * β * Real.log 2)|
      ≤ |A - v2 - logConstE| + |B - v1 - logConstE| + |v2 - v1 + 2 * β * Real.log 2| := by
        refine (abs_add_le _ _).trans ?_
        gcongr
        exact abs_sub _ _
    _ ≤ |C₂| * ‖freqPt D.L k‖ ^ (-m) + C₂ * ‖freqPt D.L k‖ ^ (-m) + C₁ * ‖freqPt D.L k‖ ^ (-m) := by
        gcongr
        exact a.trans a'
    _ = _ := by ring
end ContModelPaper

end Microergodic

import Mathlib
import GaussianLean.Lattice.RiemannCells

/-!
# Integrals over balls with an integrable power singularity at the origin

* `integrableOn_closedBall_of_rpow_bound`: a function continuous on `{0 < |u| ≤ r}` with `|F(u)| ≤ A|u|^{-s}`,
  `s < d`, is integrable on `{|u| ≤ r}`.
* `setIntegral_closedBall_comp_smul`: `∫_{|v| ≤ 1} G(rv) dv = r^{-d} ∫_{|u| ≤ r} G(u) du` (`r > 0`).
-/

open MeasureTheory Real Metric Filter Set
open scoped Topology

namespace GaussianLean

variable {d : ℕ}

/-- **Integrability with a power singularity**: `F` continuous on `{0 < |u| ≤ r}`, `|F(u)| ≤ A|u|^{-s}`, `s < d`. -/
theorem integrableOn_closedBall_of_rpow_bound (hd : 0 < d) {r s A : ℝ} (hs : s < d) {F : Freq d → ℝ}
    (hFc : ContinuousOn F (closedBall 0 r \ {0}))
    (hFb : ∀ u ∈ closedBall (0 : Freq d) r \ {0}, |F u| ≤ A * ‖u‖ ^ (-s)) :
    IntegrableOn F (closedBall (0 : Freq d) r) := by
  have hint := (integrableOn_rpow_neg_norm (d := d) hd hs r).const_mul A
  refine hint.mono' ?_ ?_
  · have h := hFc.aestronglyMeasurable (μ := volume) (measurableSet_closedBall.diff (measurableSet_singleton 0))
    have h0 : volume ({0} : Set (Freq d)) = 0 := by
      have := ae_ne_zero_freq' hd
      rw [ae_iff] at this; simpa using this
    rwa [Measure.restrict_congr_set (sdiff_null_ae_eq_self h0)] at h
  · filter_upwards [ae_restrict_mem measurableSet_closedBall, ae_restrict_of_ae (ae_ne_zero_freq' hd)]
      with u hu hu0
    rw [Real.norm_eq_abs]
    exact hFb u ⟨hu, hu0⟩

/-- **Scaling a ball integral**: `∫_{|v| ≤ 1} G(rv) dv = r^{-d} ∫_{|u| ≤ r} G(u) du`. -/
theorem setIntegral_closedBall_comp_smul {r : ℝ} (hr : 0 < r) (G : Freq d → ℝ) :
    ∫ v in closedBall (0 : Freq d) 1, G (r • v) = (r ^ d)⁻¹ * ∫ u in closedBall (0 : Freq d) r, G u := by
  rw [← integral_indicator measurableSet_closedBall, ← integral_indicator measurableSet_closedBall]
  have hc := Measure.integral_comp_smul (μ := (volume : Measure (Freq d)))
    ((closedBall (0 : Freq d) r).indicator G) r
  rw [finrank_freq'] at hc
  have hfun : (fun v : Freq d => (closedBall (0 : Freq d) r).indicator G (r • v)) =
      (closedBall (0 : Freq d) 1).indicator fun v => G (r • v) := by
    funext v
    by_cases hv : ‖v‖ ≤ 1
    · have h1 : r • v ∈ closedBall (0 : Freq d) r := by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hr.le]; nlinarith [norm_nonneg v]
      rw [Set.indicator_of_mem h1, Set.indicator_of_mem (mem_closedBall_zero_iff.2 hv)]
    · have h1 : r • v ∉ closedBall (0 : Freq d) r := by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hr.le]; push Not at hv ⊢; nlinarith
      rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem (by rwa [mem_closedBall_zero_iff])]
  rw [hfun] at hc
  rw [hc, abs_of_pos (inv_pos.2 (pow_pos hr d)), smul_eq_mul]

end GaussianLean

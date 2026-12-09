import Mathlib
import Microergodic.Grid.RegressorGradient
import GaussianLean.Tapers.LogRatioWindow

/-!
# Lipschitz bound for smoothed symbols with a logarithmic ratio weight (the gradient part of
Lemma `lem:gridlambda`)

For `g ∈ C¹` with `|g|, (1+|ω|)‖Dg‖ ≤ G(1+|ω|)^{-s}{1 + |log((1+|ω|)/|x|)|}`, the smoothed symbol
`v(z) = ∫g(z+η)|T_N(η)|²dη` satisfies `|v(y) - v(x)| ≤ KG|y-x||x|^{-s-1}` and `|v(z)| ≤ KG|x|^{-s}` for
`|y - x|, |z - x| ≤ |x|/2`, `K₀ ≤ |x| ≤ cπ/h` (`grid_smoothed_lip_log`), with `K` independent of `g, G, x`:
differentiation under the integral (`smoothed_hasFDerivAt_bdd`) and the log-window bound
`integral_window_ratio_le`.
-/

open MeasureTheory Filter GaussianLean Metric Set
open scoped Real Topology

namespace Microergodic

set_option linter.unusedSectionVars false

variable {d J : ℕ}

/-- `(1+|log((1+r)/X)|)(1+r)^{-t} ≤ (1 + |log X| + 1/ε)(1+r)^{-(t-ε)}`. -/
lemma logw_le {r X t ε : ℝ} (hr : 0 ≤ r) (hX : 0 < X) (hε : 0 < ε) :
    (1 + |Real.log ((1 + r) / X)|) * (1 + r) ^ (-t) ≤ (1 + |Real.log X| + 1 / ε) * (1 + r) ^ (-(t - ε)) := by
  have h1 : 0 < 1 + r := by linarith
  have hl0 : 0 ≤ Real.log (1 + r) := Real.log_nonneg (by linarith)
  have hl : |Real.log ((1 + r) / X)| ≤ Real.log (1 + r) + |Real.log X| := by
    rw [Real.log_div h1.ne' hX.ne']
    exact (abs_sub _ _).trans (by rw [abs_of_nonneg hl0])
  have hle : Real.log (1 + r) ≤ (1 + r) ^ ε / ε := Real.log_le_rpow_div h1.le hε
  have p1 : (1 + r) ^ (-t) ≤ (1 + r) ^ (-(t - ε)) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have p2 : (1 + r) ^ ε * (1 + r) ^ (-t) = (1 + r) ^ (-(t - ε)) := by rw [← Real.rpow_add h1]; ring_nf
  have hP : 0 ≤ (1 + r) ^ (-t) := Real.rpow_nonneg h1.le _
  have hP' : 0 ≤ (1 + r) ^ (-(t - ε)) := Real.rpow_nonneg h1.le _
  have a1 : Real.log (1 + r) * (1 + r) ^ (-t) ≤ (1 + r) ^ (-(t - ε)) / ε := by
    rw [← p2]; have := mul_le_mul_of_nonneg_right hle hP; rw [div_mul_eq_mul_div] at this; exact this
  have a2 := mul_le_mul_of_nonneg_right hl hP
  have a3 := mul_le_mul_of_nonneg_left p1 (by positivity : (0:ℝ) ≤ 1 + |Real.log X|)
  have e : (1 + r) ^ (-(t - ε)) / ε = 1 / ε * (1 + r) ^ (-(t - ε)) := by ring
  nlinarith

/-- `‖D logQ(ω)‖ ≤ 2(1+|ω|)^{-1}`. -/
lemma norm_fderiv_logQ_le (ω : Freq d) : ‖fderiv ℝ (logQ (d := d)) ω‖ ≤ 2 * (1 + ‖ω‖)⁻¹ := by
  have h1 : HasFDerivAt (fun ω : Freq d => 1 + ‖ω‖ ^ 2) (0 + 2 • (innerSL ℝ ω)) ω :=
    (hasFDerivAt_const _ _).add (hasStrictFDerivAt_norm_sq ω).hasFDerivAt
  have h2 := (h1.log (by positivity)).mul_const (1 / 2 : ℝ)
  rw [show (fun ω : Freq d => Real.log (1 + ‖ω‖ ^ 2) * (1 / 2)) = logQ from by
    funext ω; simp only [logQ]; ring] at h2
  rw [h2.fderiv]
  simp only [zero_add]
  rw [← Nat.cast_smul_eq_nsmul ℝ 2, norm_smul, norm_smul, norm_smul, innerSL_apply_norm,
    Real.norm_of_nonneg (by positivity : (0:ℝ) ≤ 1/2),
    Real.norm_of_nonneg (by positivity : (0:ℝ) ≤ (1 + ‖ω‖ ^ 2)⁻¹)]
  push_cast
  rw [Real.norm_two]
  have hn := norm_nonneg ω
  rw [show 1 / 2 * ((1 + ‖ω‖ ^ 2)⁻¹ * (2 * ‖ω‖)) = ‖ω‖ / (1 + ‖ω‖ ^ 2) by field_simp, ← div_eq_mul_inv,
    div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [sq_nonneg (‖ω‖ - 1)]

/-- **Lipschitz and size bounds for log-weighted smoothed symbols on the grid.** -/
theorem grid_smoothed_lip_log {D : GridDesign d J} (P : GridDesignPaper D) {s : ℝ} (hs : (d : ℝ) < s) :
    ∃ K, 0 ≤ K ∧ ∀ᶠ N in atTop, ∀ (x y : Freq d) (g : Freq d → ℝ) (G : ℝ),
      D.K₀ ≤ ‖x‖ → ‖x‖ ≤ D.c * π / D.h N → ‖y - x‖ ≤ ‖x‖ / 2 → ContDiff ℝ 1 g →
      (∀ ω, |g ω| ≤ G * (1 + ‖ω‖) ^ (-s) * (1 + |Real.log ((1 + ‖ω‖) / ‖x‖)|)) →
      (∀ ω, ‖fderiv ℝ g ω‖ ≤ G * (1 + ‖ω‖) ^ (-(s + 1)) * (1 + |Real.log ((1 + ‖ω‖) / ‖x‖)|)) →
      |smoothed g (fun η => ‖D.T N η‖ ^ 2) y - smoothed g (fun η => ‖D.T N η‖ ^ 2) x| ≤
        K * G * ‖y - x‖ * ‖x‖ ^ (-(s + 1)) ∧
      |smoothed g (fun η => ‖D.T N η‖ ^ 2) y| ≤ K * G * ‖x‖ ^ (-s) := by
  have hs0 : 0 ≤ s := (Nat.cast_nonneg d).trans hs.le
  have hc0 := P.c_pos
  have hc1 := P.c_lt_one
  set c' := 3 / 2 * D.c with hc'
  have hc'2 : c' < 2 := by simp only [c']; linarith
  have hκ : 0 < (2 - c') * π := mul_pos (by linarith) Real.pi_pos
  have hcπ : 0 < D.c * π := mul_pos hc0 Real.pi_pos
  set Mw := 2 * s + d + 3 with hMw
  obtain ⟨C, hC, hT⟩ := P.window_decay Mw (by simp only [Mw]; linarith)
  obtain ⟨K1, hK1, hW1⟩ := integral_window_ratio_le (d := d) (M := Mw) (t := s + 1) (ε := 1 / 2) (a := 2) (b := D.c * π)
    hC hc'2 (by norm_num) (by linarith) (by rw [hMw]; linarith) (by norm_num) hcπ.le
  obtain ⟨K0, hK0, hW0⟩ := integral_window_ratio_le (d := d) (M := Mw) (t := s) (ε := (s - d) / 2) (a := 2) (b := D.c * π)
    hC hc'2 (by linarith) (by linarith) (by rw [hMw]; linarith) (by norm_num) hcπ.le
  have hsmall : ∀ᶠ N in atTop, D.h N ≤ (2 - c') * π := P.h_tendsto.eventually (ge_mem_nhds hκ)
  refine ⟨K1 + K0, by positivity, ?_⟩
  filter_upwards [hT, hsmall] with N hTN hhN x y g G hx0 hx1 hxy hg hg0 hg1
  have hh := P.h_pos N
  have hx : 0 < ‖x‖ := lt_of_lt_of_le P.K0_pos hx0
  set X := ‖x‖
  have hhX : D.h N * X ≤ D.c * π := by rw [le_div_iff₀ hh] at hx1; linarith
  have hG : 0 ≤ G := by
    have := (abs_nonneg _).trans (hg0 0)
    have hp : 0 < (1 + ‖(0 : Freq d)‖) ^ (-s) * (1 + |Real.log ((1 + ‖(0 : Freq d)‖) / X)|) := by positivity
    rw [mul_assoc] at this
    exact nonneg_of_mul_nonneg_left this hp
  set W : Freq d → ℝ := fun η => ‖D.T N η‖ ^ 2 with hWdef
  have hTc : Continuous (D.T N) := continuous_trigSum _ _
  have hWc : Continuous W := hTc.norm.pow 2
  set BT := (∑ i, |D.h N ^ d * D.χ (D.t N i)|) ^ 2
  have hBT : ∀ ξ, ‖D.T N ξ‖ ^ 2 ≤ BT := fun ξ => norm_T_sq_le D N ξ
  have hWb : ∀ η, |W η| ≤ BT := fun η => by rw [abs_of_nonneg (by positivity)]; exact hBT η
  -- points with `|z - x| ≤ |x|/2`
  have hpt : ∀ z : Freq d, ‖z - x‖ ≤ X / 2 → X / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ c' * π / D.h N ∧ X ≤ 2 * (1 + ‖z‖) := by
    intro z hz
    have a1 := norm_sub_norm_le x (x - z)
    rw [sub_sub_cancel, norm_sub_rev] at a1
    have a2 := norm_add_le x (z - x)
    rw [add_sub_cancel] at a2
    have e : c' * π / D.h N = 3 / 2 * (D.c * π / D.h N) := by simp only [c']; ring
    refine ⟨by linarith, by rw [e]; linarith, by linarith⟩
  -- crude bounds for differentiation under the integral
  set ε := (s - d) / 2
  have hε : 0 < ε := by simp only [ε]; linarith
  set Gc := G * (1 + |Real.log X| + 1 / ε)
  have c0 : ∀ ω, |g ω| ≤ Gc * (1 + ‖ω‖) ^ (-(s - ε)) := fun ω => by
    refine (hg0 ω).trans ?_
    have := logw_le (t := s) (norm_nonneg ω) hx hε
    calc G * (1 + ‖ω‖) ^ (-s) * (1 + |Real.log ((1 + ‖ω‖) / X)|) =
        G * ((1 + |Real.log ((1 + ‖ω‖) / X)|) * (1 + ‖ω‖) ^ (-s)) := by ring
      _ ≤ G * ((1 + |Real.log X| + 1 / ε) * (1 + ‖ω‖) ^ (-(s - ε))) := mul_le_mul_of_nonneg_left this hG
      _ = _ := by ring
  have c1 : ∀ ω, ‖fderiv ℝ g ω‖ ≤ Gc * (1 + ‖ω‖) ^ (-((s - ε) + 1)) := fun ω => by
    refine (hg1 ω).trans ?_
    have := logw_le (t := s + 1) (norm_nonneg ω) hx hε
    rw [show -((s - ε) + 1) = -((s + 1) - ε) by ring]
    calc G * (1 + ‖ω‖) ^ (-(s + 1)) * (1 + |Real.log ((1 + ‖ω‖) / X)|) =
        G * ((1 + |Real.log ((1 + ‖ω‖) / X)|) * (1 + ‖ω‖) ^ (-(s + 1))) := by ring
      _ ≤ G * ((1 + |Real.log X| + 1 / ε) * (1 + ‖ω‖) ^ (-((s + 1) - ε))) := mul_le_mul_of_nonneg_left this hG
      _ = _ := by ring
  have hsε : (d : ℝ) < s - ε := by simp only [ε]; linarith
  -- the derivative bound along the segment
  have hseg : ∀ z ∈ segment ℝ x y, ‖z - x‖ ≤ X / 2 := by
    intro z hz
    rw [segment_eq_image'] at hz
    obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := hz
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht0]
    calc t * ‖y - x‖ ≤ 1 * ‖y - x‖ := mul_le_mul_of_nonneg_right ht1 (norm_nonneg _)
      _ ≤ X / 2 := by linarith
  have hder : ∀ z ∈ segment ℝ x y, HasFDerivAt (smoothed g W) (∫ η, W η • fderiv ℝ g (z + η)) z :=
    fun z _ => smoothed_hasFDerivAt_bdd hg hsε c0 c1 hWc hWb z
  have hDc : Continuous fun ω => ‖fderiv ℝ g ω‖ := (hg.continuous_fderiv one_ne_zero).norm
  have hbd : ∀ z ∈ segment ℝ x y, ‖∫ η, W η • fderiv ℝ g (z + η)‖ ≤ K1 * G * X ^ (-(s + 1)) := by
    intro z hz
    obtain ⟨hz0, hz1, hz2⟩ := hpt z (hseg z hz)
    have key := hW1 (D.T N) hTc BT hBT (D.h N) hTN hh hhN z hz1 X hx hz2 hhX (fun ω => ‖fderiv ℝ g ω‖) G
      hDc.aestronglyMeasurable (fun ω => by rw [abs_of_nonneg (norm_nonneg _)]; exact hg1 ω)
    have hint : Integrable (fun η => ‖fderiv ℝ g (z + η)‖ * W η) := by
      have h1 : Integrable (fun η : Freq d => Gc * (1 + ‖z + η‖) ^ (-((s - ε) + 1))) := by
        have := ((integrable_bracket (d := d) (r := (s - ε) + 1) (by linarith)).comp_add_left z).const_mul Gc
        simpa using this
      refine (integrable_mul_of_continuous_bdd h1 hWc (fun η => hWb η)).mono'
        ((hDc.comp (continuous_const.add continuous_id)).mul hWc).aestronglyMeasurable
        (Eventually.of_forall fun η => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (norm_nonneg _), abs_of_nonneg (by positivity : (0:ℝ) ≤ W η)]
      exact mul_le_mul_of_nonneg_right (c1 _) (by positivity)
    refine (norm_integral_le_of_norm_le hint (Eventually.of_forall fun η => ?_)).trans (le_of_eq_of_le ?_ key)
    · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity : (0:ℝ) ≤ W η), mul_comm]
    · have := integral_add_left_eq_self (μ := (volume : Measure (Freq d)))
        (fun ω => |‖fderiv ℝ g ω‖| * ‖D.T N (ω - z)‖ ^ 2) z
      rw [← this]
      refine integral_congr_ae (Eventually.of_forall fun η => ?_)
      simp only [W, abs_norm, add_sub_cancel_left]
  have hmvt := (convex_segment x y).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun z hz => (hder z hz).hasFDerivWithinAt) hbd (left_mem_segment ℝ x y) (right_mem_segment ℝ x y)
  rw [Real.norm_eq_abs] at hmvt
  constructor
  · refine hmvt.trans ?_
    have : K1 * G * X ^ (-(s + 1)) * ‖y - x‖ ≤ (K1 + K0) * G * ‖y - x‖ * X ^ (-(s + 1)) := by
      have h0 : 0 ≤ G * ‖y - x‖ * X ^ (-(s + 1)) := by positivity
      nlinarith
    exact this
  · obtain ⟨hy0, hy1, hy2⟩ := hpt y hxy
    have key := hW0 (D.T N) hTc BT hBT (D.h N) hTN hh hhN y hy1 X hx hy2 hhX g G
      hg.continuous.aestronglyMeasurable hg0
    rw [smoothed_eq_shift]
    refine (abs_integral_le_integral_abs).trans ?_
    have e : ∫ ω, |g ω * W (ω - y)| = ∫ ω, |g ω| * ‖D.T N (ω - y)‖ ^ 2 := by
      refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
      simp only [W]; rw [abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ ‖D.T N (ω - y)‖ ^ 2)]
    rw [e]
    refine key.trans ?_
    have : 0 ≤ G * X ^ (-s) := by positivity
    nlinarith

end Microergodic

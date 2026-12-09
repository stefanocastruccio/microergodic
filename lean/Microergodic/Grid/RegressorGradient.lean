import Mathlib
import Microergodic.Theorem3.AssumptionC2
import Microergodic.Grid.JetSmoothing

/-!
# The regressor gradient bound on the grid (`reg_grad` of `GridLocGrad`)
(paper: Section `app:grid`, "Regressors and remainder": "apply the gradient part of Lemma
`lem:smooth` to `b_{j,h}` … `|∇B^h_j(ω)| ≤ C|ω|^{-2β-γ_j-1}` … and the quotient rule with `B^h_0 ≍ |ω|^{-2β}`")

For a `C¹` function `g` with `|g| ≤ C₀(1+|ω|)^{-s}`, `‖Dg‖ ≤ C₁(1+|ω|)^{-s-1}`, `s > d`, and a bounded continuous
window `W`, the smoothed symbol `v(k) = ∫ g(k+η) W(η) dη` is differentiable with `∇v(k) = ∫ W(η) Dg(k+η) dη`
(`smoothed_hasFDerivAt_bdd`; the window of the grid is periodic, not integrable, so the domination uses the decay
of `Dg`). With `W = |T_N|²`, Lemma `lem:disctaper` in summed form (`window_decay`) and the alias/Peetre bound
`integral_abs_mul_window_le` give `‖∇v(z)‖ ≤ K((1+|z|)^{-s-1} + h^{s+1})` on `|z| ≤ c'π/h`, and the mean value
theorem on `[x, y]`, `|y - x| ≤ |x|/2`, gives `|v(y) - v(x)| ≤ K|y-x||x|^{-s-1}` (`grid_smoothed_lip`).

The basis is split as `b_j = g₁ + g₂` (`AssC2.exists_split`): `g₁` is handled as above, `g₂` (bounded, supported in
`|ω| ≤ 2`) contributes `O(|k|^{-s-1})` to `B^h_j(k)`, and distinct lattice points are at distance `≥ 2π/L`.
The quotient rule then gives `reg_grad` (`GridModelPaper.reg_grad_of_C2`).
-/

open MeasureTheory Filter GaussianLean Metric Set
open scoped Real Topology

namespace GaussianLean

variable {d : ℕ}

/-- Peetre for a unit shift: `(1+|x+η|)^{-r} ≤ 2^r (1+|k+η|)^{-r}` for `|x - k| < 1`, `r ≥ 0`. -/
lemma bracket_shift_le {r : ℝ} (hr : 0 ≤ r) {x k : Freq d} (hxk : ‖x - k‖ < 1) (η : Freq d) :
    (1 + ‖x + η‖) ^ (-r) ≤ 2 ^ r * (1 + ‖k + η‖) ^ (-r) := by
  have h := peetre_rpow_abs (x + η) (k + η) r
  rw [show x + η - (k + η) = x - k by abel, abs_of_nonneg hr] at h
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (by positivity) _))
  exact Real.rpow_le_rpow (by positivity) (by linarith) hr

/-- **Differentiation of a smoothed symbol against a bounded window.** -/
theorem smoothed_hasFDerivAt_bdd {g : Freq d → ℝ} (hg : ContDiff ℝ 1 g) {C₀ C₁ s : ℝ} (hs : (d : ℝ) < s)
    (h0 : ∀ ω, |g ω| ≤ C₀ * (1 + ‖ω‖) ^ (-s))
    (h1 : ∀ ω, ‖fderiv ℝ g ω‖ ≤ C₁ * (1 + ‖ω‖) ^ (-(s + 1)))
    {W : Freq d → ℝ} (hWc : Continuous W) {Bw : ℝ} (hW : ∀ η, |W η| ≤ Bw) (k : Freq d) :
    HasFDerivAt (smoothed g W) (∫ η, W η • fderiv ℝ g (k + η)) k := by
  have hs0 : 0 ≤ s := (Nat.cast_nonneg d).trans hs.le
  have hgc : Continuous g := hg.continuous
  have hd1 : Differentiable ℝ g := hg.differentiable (by norm_num)
  have hDc : Continuous (fderiv ℝ g) := hg.continuous_fderiv (by norm_num)
  have hBw : 0 ≤ Bw := (abs_nonneg _).trans (hW 0)
  have hC₁ : 0 ≤ C₁ := by
    have := (norm_nonneg _).trans (h1 0)
    exact nonneg_of_mul_nonneg_left this (Real.rpow_pos_of_pos (by positivity) _)
  have hint1 : Integrable (fun η : Freq d => (1 + ‖k + η‖) ^ (-(s + 1))) := by
    have := (integrable_bracket (d := d) (r := s + 1) (by linarith)).comp_add_left k
    simpa using this
  have hint0 : Integrable (fun η : Freq d => (1 + ‖k + η‖) ^ (-s)) := by
    have := (integrable_bracket (d := d) (r := s) hs).comp_add_left k
    simpa using this
  unfold smoothed
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := volume) (s := ball k 1)
    (F := fun x η => g (x + η) * W η) (F' := fun x η => W η • fderiv ℝ g (x + η))
    (bound := fun η => Bw * C₁ * 2 ^ (s + 1) * (1 + ‖k + η‖) ^ (-(s + 1))) (x₀ := k)
    (ball_mem_nhds k one_pos) ?_ ?_ ?_ ?_ ?_ ?_
  · exact Filter.Eventually.of_forall fun x =>
      ((hgc.comp (continuous_const.add continuous_id)).mul hWc).aestronglyMeasurable
  · refine (hint0.const_mul (C₀ * Bw)).mono' ((hgc.comp (continuous_const.add continuous_id)).mul
      hWc).aestronglyMeasurable (Filter.Eventually.of_forall fun η => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    have hC₀ : 0 ≤ C₀ := by
      have := (abs_nonneg _).trans (h0 0)
      exact nonneg_of_mul_nonneg_left this (Real.rpow_pos_of_pos (by positivity) _)
    calc |g (k + η)| * |W η| ≤ (C₀ * (1 + ‖k + η‖) ^ (-s)) * Bw :=
          mul_le_mul (h0 _) (hW η) (abs_nonneg _) (by positivity)
      _ = C₀ * Bw * (1 + ‖k + η‖) ^ (-s) := by ring
  · exact (hWc.smul (hDc.comp (continuous_const.add continuous_id))).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun η x hx => ?_
    rw [norm_smul, Real.norm_eq_abs]
    have hxk : ‖x - k‖ < 1 := by rw [← dist_eq_norm]; exact mem_ball.1 hx
    have hp := bracket_shift_le (r := s + 1) (by linarith) hxk η
    calc |W η| * ‖fderiv ℝ g (x + η)‖ ≤ Bw * (C₁ * (1 + ‖x + η‖) ^ (-(s + 1))) :=
          mul_le_mul (hW η) (h1 _) (norm_nonneg _) hBw
      _ ≤ Bw * (C₁ * (2 ^ (s + 1) * (1 + ‖k + η‖) ^ (-(s + 1)))) := by gcongr
      _ = _ := by ring
  · exact hint1.const_mul _
  · refine Filter.Eventually.of_forall fun η x _ => ?_
    have hcomp : HasFDerivAt (fun y => g (y + η)) (fderiv ℝ g (x + η)) x := by
      have := (hd1 (x + η)).hasFDerivAt.comp x ((hasFDerivAt_id x).add_const η)
      simpa [Function.comp_def] using this
    exact hcomp.mul_const (W η)

/-- The norm of the derivative: `‖∫ W(η) Dg(k+η)‖ ≤ C₁ ∫ (1+|ω|)^{-s-1} |W(ω-k)| dω`. -/
theorem norm_smoothed_fderiv_le {g : Freq d → ℝ} {C₁ s : ℝ} (hs : (d : ℝ) < s)
    (h1 : ∀ ω, ‖fderiv ℝ g ω‖ ≤ C₁ * (1 + ‖ω‖) ^ (-(s + 1)))
    {W : Freq d → ℝ} (hWc : Continuous W) {Bw : ℝ} (hW : ∀ η, |W η| ≤ Bw) (k : Freq d) :
    ‖∫ η, W η • fderiv ℝ g (k + η)‖ ≤ C₁ * ∫ ω, (1 + ‖ω‖) ^ (-(s + 1)) * |W (ω - k)| := by
  have hC₁ : 0 ≤ C₁ := by
    have := (norm_nonneg _).trans (h1 0)
    exact nonneg_of_mul_nonneg_left this (Real.rpow_pos_of_pos (by positivity) _)
  have hint1 : Integrable (fun η : Freq d => (1 + ‖k + η‖) ^ (-(s + 1))) := by
    have := (integrable_bracket (d := d) (r := s + 1) (by linarith)).comp_add_left k
    simpa using this
  have hi : Integrable (fun η => C₁ * ((1 + ‖k + η‖) ^ (-(s + 1)) * |W η|)) :=
    (integrable_mul_of_continuous_bdd hint1 hWc.abs (fun η => by rw [abs_abs]; exact hW η)).const_mul _
  have hpt : ∀ η, ‖W η • fderiv ℝ g (k + η)‖ ≤ C₁ * ((1 + ‖k + η‖) ^ (-(s + 1)) * |W η|) := by
    intro η
    rw [norm_smul, Real.norm_eq_abs]
    calc |W η| * ‖fderiv ℝ g (k + η)‖ ≤ |W η| * (C₁ * (1 + ‖k + η‖) ^ (-(s + 1))) :=
          mul_le_mul_of_nonneg_left (h1 _) (abs_nonneg _)
      _ = _ := by ring
  refine (norm_integral_le_of_norm_le hi (Eventually.of_forall hpt)).trans (le_of_eq ?_)
  rw [integral_const_mul]
  congr 1
  have := integral_add_left_eq_self (μ := (volume : Measure (Freq d)))
    (fun ω => (1 + ‖ω‖) ^ (-(s + 1)) * |W (ω - k)|) k
  rw [← this]
  simp

end GaussianLean

namespace Microergodic

variable {d J : ℕ}

/-- `(1+|z|)^{-r} ≤ 2^r |x|^{-r}` for `|z| ≥ |x|/2`. -/
lemma bracket_le_of_half {r : ℝ} (hr : 0 ≤ r) {x z : Freq d} (hx : 0 < ‖x‖) (hz : ‖x‖ / 2 ≤ ‖z‖) :
    (1 + ‖z‖) ^ (-r) ≤ 2 ^ r * ‖x‖ ^ (-r) := by
  have h1 : (1 + ‖z‖) ^ (-r) ≤ (‖x‖ / 2) ^ (-r) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
  rw [Real.div_rpow hx.le (by norm_num), Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2), div_eq_mul_inv, inv_inv,
    mul_comm] at h1
  exact h1

/-- **Lipschitz bound for a smoothed symbol on the grid** (gradient part of Lemma `lem:smooth`, uniform in `h`):
`|v(y) - v(x)| ≤ K|y-x||x|^{-s-1}` for `K₀ ≤ |x| ≤ cπ/h`, `|y-x| ≤ |x|/2`, eventually in `N`. -/
theorem grid_smoothed_lip {D : GridDesign d J} (P : GridDesignPaper D) {g : Freq d → ℝ} (hg : ContDiff ℝ 1 g)
    {C₀ C₁ s : ℝ} (hs : (d : ℝ) < s) (h0 : ∀ ω, |g ω| ≤ C₀ * (1 + ‖ω‖) ^ (-s))
    (h1 : ∀ ω, ‖fderiv ℝ g ω‖ ≤ C₁ * (1 + ‖ω‖) ^ (-(s + 1))) :
    ∃ K, ∀ᶠ N in atTop, ∀ x y : Freq d, D.K₀ ≤ ‖x‖ → ‖x‖ ≤ D.c * π / D.h N → ‖y - x‖ ≤ ‖x‖ / 2 →
      |smoothed g (fun η => ‖D.T N η‖ ^ 2) y - smoothed g (fun η => ‖D.T N η‖ ^ 2) x| ≤
        K * ‖y - x‖ * ‖x‖ ^ (-(s + 1)) := by
  have hs0 : 0 ≤ s := (Nat.cast_nonneg d).trans hs.le
  have hC₁ : 0 ≤ C₁ := by
    have := (norm_nonneg _).trans (h1 0)
    exact nonneg_of_mul_nonneg_left this (Real.rpow_pos_of_pos (by positivity) _)
  have hc0 := P.c_pos
  have hc1 := P.c_lt_one
  set c' := 3 / 2 * D.c with hc'
  have hc'2 : c' < 2 := by simp only [c']; linarith
  have hκ : 0 < (2 - c') * π := mul_pos (by linarith) Real.pi_pos
  obtain ⟨C, hC, hT⟩ := P.window_decay (s + 1 + d + 1) (by linarith)
  have hsmall : ∀ᶠ N in atTop, D.h N ≤ (2 - c') * π := P.h_tendsto.eventually (ge_mem_nhds hκ)
  set I := bracketInt d (s + 1 + d + 1 - (s + 1))
  have hI : 0 ≤ I := bracketInt_nonneg _
  set Z := ((2 - c') * π) ^ (-(s + 1)) * latticeZeta d (s + 1)
  have hZ : 0 ≤ Z := mul_nonneg (Real.rpow_nonneg hκ.le _)
    (tsum_nonneg fun p => Real.rpow_nonneg (norm_nonneg _) _)
  have hcπ : 0 < D.c * π := mul_pos hc0 Real.pi_pos
  refine ⟨C₁ * (C * I * (2 ^ (s + 1) + Z * (D.c * π) ^ (s + 1))), ?_⟩
  filter_upwards [hT, hsmall] with N hTN hhN x y hx0 hx1 hxy
  have hh := P.h_pos N
  have hx : 0 < ‖x‖ := lt_of_lt_of_le P.K0_pos hx0
  set W : Freq d → ℝ := fun η => ‖D.T N η‖ ^ 2 with hWdef
  have hWc : Continuous W := ((continuous_trigSum _ _).norm.pow 2)
  have hWb : ∀ η, |W η| ≤ (∑ i, |D.h N ^ d * D.χ (D.t N i)|) ^ 2 := fun η => by
    rw [abs_of_nonneg (by positivity)]; exact norm_T_sq_le D N η
  -- bound on the segment
  have hseg : ∀ z ∈ segment ℝ x y, ‖x‖ / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ c' * π / D.h N := by
    intro z hz
    rw [segment_eq_image'] at hz
    obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := hz
    have hn : ‖t • (y - x)‖ ≤ ‖x‖ / 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht0]
      calc t * ‖y - x‖ ≤ 1 * ‖y - x‖ := mul_le_mul_of_nonneg_right ht1 (norm_nonneg _)
        _ ≤ ‖x‖ / 2 := by linarith
    constructor
    · have := norm_sub_norm_le x (-(t • (y - x)))
      rw [sub_neg_eq_add, norm_neg] at this
      linarith
    · have := norm_add_le x (t • (y - x))
      have e : c' * π / D.h N = 3 / 2 * (D.c * π / D.h N) := by simp only [c']; ring
      rw [e]; linarith
  have hder : ∀ z ∈ segment ℝ x y, HasFDerivAt (smoothed g W) (∫ η, W η • fderiv ℝ g (z + η)) z :=
    fun z _ => smoothed_hasFDerivAt_bdd hg hs h0 h1 hWc hWb z
  have hbd : ∀ z ∈ segment ℝ x y, ‖∫ η, W η • fderiv ℝ g (z + η)‖ ≤
      C₁ * (C * I * (2 ^ (s + 1) + Z * (D.c * π) ^ (s + 1))) * ‖x‖ ^ (-(s + 1)) := by
    intro z hz
    obtain ⟨hz0, hz1⟩ := hseg z hz
    refine (norm_smoothed_fderiv_le (s := s) hs h1 hWc hWb z).trans ?_
    have key := integral_abs_mul_window_le (g := fun ω : Freq d => (1 + ‖ω‖) ^ (-(s + 1))) (A := 1)
      (s := s + 1) (by linarith) (integrable_bracket (d := d) (r := s + 1) (by linarith)).aestronglyMeasurable
      (fun ω => by rw [abs_of_nonneg (by positivity), one_mul]) (continuous_trigSum _ _)
      (M := s + 1 + d + 1) (by linarith) hC hTN hh hc'2 hhN hz1
    have e : ∫ ω, (1 + ‖ω‖) ^ (-(s + 1)) * |W (ω - z)| =
        ∫ ω, |(1 + ‖ω‖) ^ (-(s + 1))| * ‖D.T N (ω - z)‖ ^ 2 := by
      refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
      simp only [W]
      rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
    rw [e]
    have b1 := bracket_le_of_half (r := s + 1) (by linarith) hx hz0
    have hhx : D.h N ≤ D.c * π / ‖x‖ := by
      rw [le_div_iff₀ hx]; rw [le_div_iff₀ hh] at hx1; linarith
    have b2 : D.h N ^ (s + 1) ≤ (D.c * π) ^ (s + 1) * ‖x‖ ^ (-(s + 1)) := by
      calc D.h N ^ (s + 1) ≤ (D.c * π / ‖x‖) ^ (s + 1) := Real.rpow_le_rpow hh.le hhx (by linarith)
        _ = _ := by rw [Real.div_rpow hcπ.le hx.le, Real.rpow_neg hx.le, div_eq_mul_inv]
    have hCI : 0 ≤ C * I := mul_nonneg hC hI
    calc C₁ * ∫ ω, |(1 + ‖ω‖) ^ (-(s + 1))| * ‖D.T N (ω - z)‖ ^ 2
        ≤ C₁ * (1 * C * I * ((1 + ‖z‖) ^ (-(s + 1)) + Z * D.h N ^ (s + 1))) := by
          refine mul_le_mul_of_nonneg_left (key.trans (le_of_eq ?_)) hC₁
          simp only [Z]; ring
      _ ≤ C₁ * (C * I * (2 ^ (s + 1) * ‖x‖ ^ (-(s + 1)) + Z * ((D.c * π) ^ (s + 1) * ‖x‖ ^ (-(s + 1))))) := by
          rw [one_mul]
          gcongr
      _ = _ := by ring
  have hmvt := (convex_segment x y).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun z hz => (hder z hz).hasFDerivWithinAt) hbd (left_mem_segment ℝ x y) (right_mem_segment ℝ x y)
  rw [Real.norm_eq_abs] at hmvt
  refine hmvt.trans (le_of_eq ?_)
  ring

/-- `B^h_g(x) = ½(v_g(x) + v_g(-x))` with `v_g = smoothed g |T_N|²`. -/
theorem gridB_eq_smoothed (D : GridDesign d J) {g : Freq d → ℝ} (hg : Integrable g) (N : ℕ) (x : Freq d) :
    gridB g D.χ (D.h N) (D.t N) x =
      (smoothed g (fun η => ‖D.T N η‖ ^ 2) x + smoothed g (fun η => ‖D.T N η‖ ^ 2) (-x)) / 2 := by
  rw [gridB_eq_window D hg, smoothed_eq_shift, smoothed_eq_shift]
  have hc := continuous_trigSum (fun i => D.h N ^ d * D.χ (D.t N i)) (D.t N)
  have i1 : Integrable fun ω => g ω * ‖D.T N (ω - x)‖ ^ 2 :=
    integrable_mul_of_continuous_bdd hg ((hc.comp (continuous_id.sub continuous_const)).norm.pow 2)
      (fun ω => by rw [abs_of_nonneg (by positivity)]; exact norm_T_sq_le D N _)
  have i2 : Integrable fun ω => g ω * ‖D.T N (ω - -x)‖ ^ 2 :=
    integrable_mul_of_continuous_bdd hg ((hc.comp (continuous_id.sub continuous_const)).norm.pow 2)
      (fun ω => by rw [abs_of_nonneg (by positivity)]; exact norm_T_sq_le D N _)
  rw [← integral_add i1 i2, ← integral_div]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  simp only [sub_neg_eq_add]
  ring

/-- Distinct lattice points are at distance `≥ a`. -/
lemma le_norm_latticePt_of_ne {a : ℝ} (ha : 0 < a) {m : Fin d → ℤ} (hm : m ≠ 0) :
    a ≤ ‖latticePt d a m‖ := by
  rw [latticePt_smul, norm_smul, Real.norm_eq_abs, abs_of_pos ha]
  exact le_mul_of_one_le_right ha.le (one_le_norm_latticePt hm)

/-- A bounded function vanishing for `|ω| > 2` is `≤ B 3^r (1+|ω|)^{-r}`. -/
lemma abs_le_bracket_of_compact {g : Freq d → ℝ} {B r : ℝ} (hr : 0 ≤ r) (hB : ∀ ω, |g ω| ≤ B)
    (h2 : ∀ ω, 2 < ‖ω‖ → g ω = 0) (ω : Freq d) : |g ω| ≤ B * 3 ^ r * (1 + ‖ω‖) ^ (-r) := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  rcases lt_or_ge 2 ‖ω‖ with hω | hω
  · rw [h2 ω hω, abs_zero]; positivity
  · have h1 : (1 : ℝ) ≤ 3 ^ r * (1 + ‖ω‖) ^ (-r) := by
      rw [Real.rpow_neg (by positivity), ← div_eq_mul_inv, le_div_iff₀ (by positivity), one_mul]
      exact Real.rpow_le_rpow (by positivity) (by linarith) hr
    calc |g ω| ≤ B := hB ω
      _ = B * 1 := (mul_one B).symm
      _ ≤ B * (3 ^ r * (1 + ‖ω‖) ^ (-r)) := mul_le_mul_of_nonneg_left h1 hB0
      _ = _ := by ring

/-- The quotient rule for differences. -/
lemma abs_div_sub_div_le' {bx by_ ax ay : ℝ} (hax : 0 < ax) (hay : 0 < ay) :
    |bx / ax - by_ / ay| ≤ |bx - by_| / ax + |by_| * |ay - ax| / (ax * ay) := by
  have e : bx / ax - by_ / ay = (bx - by_) / ax + by_ * (ay - ax) / (ax * ay) := by
    field_simp; ring
  rw [e]
  refine (abs_add_le _ _).trans (le_of_eq ?_)
  rw [abs_div, abs_div, abs_mul, abs_of_pos hax, abs_of_pos (mul_pos hax hay)]

namespace GridModelPaper

variable {D : GridDesign d J} {f : Freq d → ℝ} {μ : Fin (J + 1) → ℝ} {e : Fin (J + 1) → Freq d → ℝ}
  {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR : ℝ} (M : GridModelPaper D f μ e β γ γR)
include M

lemma two_beta_gamma_gt (j : Fin (J + 1)) : (d : ℝ) < 2 * β + γ j := by
  linarith [M.two_beta, M.gamma_nonneg j]

/-- The split of the basis with the exponent `s_j = 2β + γ_j`. -/
lemma split (H : AssC2 D.b e β γ γR) (j : Fin (J + 1)) :
    ∃ g₁ g₂ : Freq d → ℝ, D.b j = g₁ + g₂ ∧ SymbK g₁ (2 * β + γ j) ∧
      Measurable g₂ ∧ (∃ B, ∀ ω, |g₂ ω| ≤ B) ∧ (∀ ω, 2 < ‖ω‖ → g₂ ω = 0) :=
  H.exists_split M.gamma_mono.monotone (fun i => by linarith [M.gamma_le i, M.gammaR])
    (fun i => by linarith [M.beta_nonneg, M.gamma_nonneg i]) j

/-- `|b_j(ω)| ≤ A(1+|ω|)^{-2β-γ_j}`. -/
lemma b_decay (H : AssC2 D.b e β γ γR) (j : Fin (J + 1)) :
    ∃ A, ∀ ω, |D.b j ω| ≤ A * (1 + ‖ω‖) ^ (-(2 * β + γ j)) := by
  obtain ⟨g₁, g₂, hb, hg₁, -, ⟨B, hB⟩, h2⟩ := M.split H j
  obtain ⟨K, hK⟩ := hg₁.2 0 (by norm_num)
  have hs : 0 ≤ 2 * β + γ j := by linarith [M.beta_nonneg, M.gamma_nonneg j]
  refine ⟨K + B * 3 ^ (2 * β + γ j), fun ω => ?_⟩
  have h1 := hK ω
  rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, Nat.cast_zero, add_zero] at h1
  have h2' := abs_le_bracket_of_compact hs hB h2 ω
  rw [hb, Pi.add_apply]
  calc |g₁ ω + g₂ ω| ≤ |g₁ ω| + |g₂ ω| := abs_add_le _ _
    _ ≤ _ := by rw [add_mul]; linarith

/-- `|B^h_j(k)| ≤ K|k|^{-2β-γ_j}` on `𝒦_N`, eventually. -/
lemma B_decay (H : AssC2 D.b e β γ γR) (j : Fin (J + 1)) :
    ∃ K, ∀ᶠ N in atTop, ∀ k ∈ D.K N,
      |gridB (D.b j) D.χ (D.h N) (D.t N) (freqPt D.L k)| ≤ K * ‖freqPt D.L k‖ ^ (-(2 * β + γ j)) := by
  obtain ⟨A, hA⟩ := M.b_decay H j
  exact gridB_abs_le_of_decay M.design M.gridWindowFacts (M.b_int j) (M.two_beta_gamma_gt j) hA

/-- **Lipschitz bound for `B^h_j`** between distinct lattice points of `𝒦_N` with `|k-ℓ| ≤ |k|/2`. -/
theorem B_lip (H : AssC2 D.b e β γ γR) (j : Fin (J + 1)) :
    ∃ K, ∀ᶠ N in atTop, ∀ k ∈ D.K N, ∀ l ∈ D.K N, k ≠ l →
      ‖freqPt D.L l - freqPt D.L k‖ ≤ ‖freqPt D.L k‖ / 2 →
      |gridB (D.b j) D.χ (D.h N) (D.t N) (freqPt D.L l) - gridB (D.b j) D.χ (D.h N) (D.t N) (freqPt D.L k)| ≤
        K * ‖freqPt D.L l - freqPt D.L k‖ * ‖freqPt D.L k‖ ^ (-(2 * β + γ j + 1)) := by
  set s := 2 * β + γ j with hsdef
  have hs : (d : ℝ) < s := M.two_beta_gamma_gt j
  have hs0 : 0 ≤ s := (Nat.cast_nonneg d).trans hs.le
  obtain ⟨g₁, g₂, hb, hg₁, hm₂, ⟨B, hB⟩, h2⟩ := M.split H j
  obtain ⟨C₀, hC₀⟩ := hg₁.2 0 (by norm_num)
  have h0 : ∀ ω, |g₁ ω| ≤ C₀ * (1 + ‖ω‖) ^ (-s) := fun ω => by
    have := hC₀ ω
    rwa [norm_iteratedFDeriv_zero, Real.norm_eq_abs, Nat.cast_zero, add_zero] at this
  obtain ⟨C₁, h1⟩ := hg₁.fderiv_bound
  have hg1C : ContDiff ℝ 1 g₁ := hg₁.1.of_le (by norm_num)
  have hg1i : Integrable g₁ := by
    refine ((integrable_bracket (d := d) hs).const_mul C₀).mono' hg₁.1.continuous.aestronglyMeasurable
      (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs]; exact h0 ω
  have hg2i : Integrable g₂ := by
    have : g₂ = D.b j - g₁ := by rw [hb]; abel
    rw [this]; exact (M.b_int j).sub hg1i
  obtain ⟨K₁, hK₁⟩ := grid_smoothed_lip M.design hg1C hs h0 h1
  obtain ⟨K₂, hK₂⟩ := gridB_abs_le_of_decay M.design M.gridWindowFacts hg2i (s := s + 1) (by linarith)
    (abs_le_bracket_of_compact (by linarith) hB h2)
  have hL := M.design.L_pos
  set a₀ := 2 * π / D.L
  have ha₀ : 0 < a₀ := by positivity
  have hK₂0 : 0 ≤ |K₂| := abs_nonneg _
  refine ⟨K₁ + |K₂| * (1 + 2 ^ (s + 1)) / a₀, ?_⟩
  filter_upwards [hK₁, hK₂] with N hN1 hN2 k hk l hl hkl hlk
  set x := freqPt D.L k
  set y := freqPt D.L l
  obtain ⟨hx0, hx1⟩ := norm_freq_bounds D hL hk
  have hx : 0 < ‖x‖ := lt_of_lt_of_le M.design.K0_pos hx0
  have hy2 : ‖x‖ / 2 ≤ ‖y‖ := by
    have := norm_sub_norm_le x (x - y); rw [sub_sub_cancel, norm_sub_rev] at this; linarith
  have hm : a₀ ≤ ‖y - x‖ := by
    rw [show y - x = latticePt d a₀ (l - k) from latticePt_sub _ _ _]
    exact le_norm_latticePt_of_ne ha₀ (sub_ne_zero.2 (Ne.symm hkl))
  have hmx : 0 ≤ ‖y - x‖ * ‖x‖ ^ (-(s + 1)) := by positivity
  -- the smooth part
  have e1 : ∀ z, gridB (D.b j) D.χ (D.h N) (D.t N) z = gridB g₁ D.χ (D.h N) (D.t N) z +
      gridB g₂ D.χ (D.h N) (D.t N) z := by
    intro z
    have hc := continuous_trigSum (fun i => D.h N ^ d * D.χ (D.t N i)) (D.t N)
    have hQ : Continuous fun ω => (‖D.T N (ω - z)‖ ^ 2 + ‖D.T N (ω + z)‖ ^ 2) / 2 :=
      (((hc.comp (continuous_id.sub continuous_const)).norm.pow 2).add
        ((hc.comp (continuous_id.add continuous_const)).norm.pow 2)).div_const 2
    have hQb : ∀ ω, |(‖D.T N (ω - z)‖ ^ 2 + ‖D.T N (ω + z)‖ ^ 2) / 2| ≤
        (∑ i, |D.h N ^ d * D.χ (D.t N i)|) ^ 2 := fun ω => by
      rw [abs_of_nonneg (by positivity)]
      have := norm_T_sq_le D N (ω - z); have := norm_T_sq_le D N (ω + z); linarith
    rw [gridB_eq_window D (M.b_int j), gridB_eq_window D hg1i, gridB_eq_window D hg2i,
      ← integral_add (integrable_mul_of_continuous_bdd hg1i hQ hQb) (integrable_mul_of_continuous_bdd hg2i hQ hQb)]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    simp only [hb, Pi.add_apply]; ring
  have hsm : |gridB g₁ D.χ (D.h N) (D.t N) y - gridB g₁ D.χ (D.h N) (D.t N) x| ≤
      K₁ * ‖y - x‖ * ‖x‖ ^ (-(s + 1)) := by
    rw [gridB_eq_smoothed D hg1i, gridB_eq_smoothed D hg1i]
    have a1 := hN1 x y hx0 hx1 hlk
    have a2 := hN1 (-x) (-y) (by rwa [norm_neg]) (by rwa [norm_neg])
      (by rw [show -y - -x = -(y - x) by abel, norm_neg, norm_neg]; exact hlk)
    rw [show -y - -x = -(y - x) by abel, norm_neg, norm_neg] at a2
    have e : (smoothed g₁ (fun η => ‖D.T N η‖ ^ 2) y + smoothed g₁ (fun η => ‖D.T N η‖ ^ 2) (-y)) / 2 -
        (smoothed g₁ (fun η => ‖D.T N η‖ ^ 2) x + smoothed g₁ (fun η => ‖D.T N η‖ ^ 2) (-x)) / 2 =
        ((smoothed g₁ (fun η => ‖D.T N η‖ ^ 2) y - smoothed g₁ (fun η => ‖D.T N η‖ ^ 2) x) +
          (smoothed g₁ (fun η => ‖D.T N η‖ ^ 2) (-y) - smoothed g₁ (fun η => ‖D.T N η‖ ^ 2) (-x))) / 2 := by
      ring
    rw [e, abs_div, abs_two]
    have := abs_add_le (smoothed g₁ (fun η => ‖D.T N η‖ ^ 2) y - smoothed g₁ (fun η => ‖D.T N η‖ ^ 2) x)
      (smoothed g₁ (fun η => ‖D.T N η‖ ^ 2) (-y) - smoothed g₁ (fun η => ‖D.T N η‖ ^ 2) (-x))
    linarith
  -- the compact part
  have hcx := hN2 k hk
  have hcy := hN2 l hl
  have hyx : ‖y‖ ^ (-(s + 1)) ≤ 2 ^ (s + 1) * ‖x‖ ^ (-(s + 1)) :=
    (Real.rpow_le_rpow_of_nonpos (by positivity) hy2 (by linarith)).trans
      (le_of_eq (by rw [Real.div_rpow hx.le (by norm_num), Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),
        div_eq_mul_inv, inv_inv, mul_comm]))
  have hcp : |gridB g₂ D.χ (D.h N) (D.t N) y - gridB g₂ D.χ (D.h N) (D.t N) x| ≤
      |K₂| * (1 + 2 ^ (s + 1)) / a₀ * ‖y - x‖ * ‖x‖ ^ (-(s + 1)) := by
    have hxs : 0 ≤ ‖x‖ ^ (-(s + 1)) := by positivity
    calc _ ≤ |gridB g₂ D.χ (D.h N) (D.t N) y| + |gridB g₂ D.χ (D.h N) (D.t N) x| := abs_sub _ _
      _ ≤ |K₂| * ‖y‖ ^ (-(s + 1)) + |K₂| * ‖x‖ ^ (-(s + 1)) := by
          gcongr
          · exact hcy.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
          · exact hcx.trans (mul_le_mul_of_nonneg_right (le_abs_self _) hxs)
      _ ≤ |K₂| * (1 + 2 ^ (s + 1)) * ‖x‖ ^ (-(s + 1)) := by nlinarith
      _ = |K₂| * (1 + 2 ^ (s + 1)) / a₀ * a₀ * ‖x‖ ^ (-(s + 1)) := by field_simp
      _ ≤ _ := by
          rw [mul_assoc, mul_assoc]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact mul_le_mul_of_nonneg_right hm hxs
  rw [e1, e1, show s + 1 = 2 * β + γ j + 1 by rfl] at *
  calc _ = |(gridB g₁ D.χ (D.h N) (D.t N) y - gridB g₁ D.χ (D.h N) (D.t N) x) +
        (gridB g₂ D.χ (D.h N) (D.t N) y - gridB g₂ D.χ (D.h N) (D.t N) x)| := by ring_nf
    _ ≤ _ := abs_add_le _ _
    _ ≤ K₁ * ‖y - x‖ * ‖x‖ ^ (-(2 * β + γ j + 1)) +
        |K₂| * (1 + 2 ^ (2 * β + γ j + 1)) / a₀ * ‖y - x‖ * ‖x‖ ^ (-(2 * β + γ j + 1)) := add_le_add hsm hcp
    _ = _ := by ring

/-- **The gradient bound of (C1) on the grid, for one `j`, eventually in `N`.** -/
theorem reg_grad_one (H : AssC2 D.b e β γ γR) (j : Fin (J + 1)) :
    ∃ K, ∀ᶠ N in atTop, ∀ k ∈ D.K N, ∀ l ∈ D.K N, k ≠ l →
      ‖latticePt d (2 * π / D.L) (k - l)‖ ≤ ‖latticePt d (2 * π / D.L) k‖ / 2 →
      |D.a N k j - D.a N l j| ≤ K * ‖latticePt d (2 * π / D.L) (k - l)‖ *
        (1 + ‖latticePt d (2 * π / D.L) k‖)⁻¹ * ‖freqPt D.L k‖ ^ (-γ j) := by
  obtain ⟨cB, hcB, hB0⟩ := M.gridWindowFacts.B0_lower
  obtain ⟨Kd, hKd⟩ := M.B_decay H j
  obtain ⟨L0, hL0⟩ := M.B_lip H 0
  obtain ⟨Lj, hLj⟩ := M.B_lip H j
  have hβ := M.beta_nonneg
  have hγ := M.gamma_nonneg j
  have hK0 := M.design.K0_pos
  set Q := 1 + 1 / D.K₀
  refine ⟨(|Lj| / cB + |Kd| * |L0| * 2 ^ γ j / cB ^ 2) * Q, ?_⟩
  filter_upwards [hB0, hKd, hL0, hLj] with N hNB hNd hN0 hNj k hk l hl hkl hlk
  set x := freqPt D.L k
  set y := freqPt D.L l
  have hxy : latticePt d (2 * π / D.L) (k - l) = x - y := (latticePt_sub _ _ _).symm
  rw [hxy] at hlk ⊢
  change ‖x - y‖ ≤ ‖x‖ / 2 at hlk
  change |D.a N k j - D.a N l j| ≤ _ * ‖x - y‖ * (1 + ‖x‖)⁻¹ * ‖x‖ ^ (-γ j)
  have hyx : ‖y - x‖ ≤ ‖x‖ / 2 := by rwa [norm_sub_rev]
  obtain ⟨hx0, -⟩ := norm_freq_bounds D M.design.L_pos hk
  obtain ⟨hy0, -⟩ := norm_freq_bounds D M.design.L_pos hl
  have hX : 0 < ‖x‖ := lt_of_lt_of_le hK0 hx0
  have hY : 0 < ‖y‖ := lt_of_lt_of_le hK0 hy0
  have hy2 : ‖x‖ / 2 ≤ ‖y‖ := by
    have := norm_sub_norm_le x (x - y); rw [sub_sub_cancel] at this; linarith
  set X := ‖x‖
  set Y := ‖y‖
  set m := ‖x - y‖
  have hm0 : 0 ≤ m := norm_nonneg _
  -- the pieces
  set bx := gridB (D.b j) D.χ (D.h N) (D.t N) x
  set by_ := gridB (D.b j) D.χ (D.h N) (D.t N) y
  set ax := D.B0 N k
  set ay := D.B0 N l
  have hax : cB * X ^ (-(2 * β)) ≤ ax := hNB k hk
  have hay : cB * Y ^ (-(2 * β)) ≤ ay := hNB l hl
  have hax0 : 0 < ax := lt_of_lt_of_le (by positivity) hax
  have hay0 : 0 < ay := lt_of_lt_of_le (by positivity) hay
  have hb : |bx - by_| ≤ |Lj| * m * X ^ (-(2 * β + γ j + 1)) := by
    rw [abs_sub_comm]
    refine (hNj k hk l hl hkl hyx).trans ?_
    rw [norm_sub_rev]
    gcongr; exact le_abs_self _
  have ha : |ay - ax| ≤ |L0| * m * X ^ (-(2 * β + 1)) := by
    have := hN0 k hk l hl hkl hyx
    rw [M.gamma_zero, add_zero, norm_sub_rev] at this
    refine this.trans ?_
    gcongr; exact le_abs_self _
  have hby : |by_| ≤ |Kd| * Y ^ (-(2 * β + γ j)) :=
    (hNd l hl).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
  have hq := abs_div_sub_div_le' (bx := bx) (by_ := by_) hax0 hay0
  -- rpow bookkeeping
  have eX1 : X ^ (-(2 * β + γ j + 1)) = X ^ (-(2 * β)) * (X ^ (-γ j) * X ^ (-(1 : ℝ))) := by
    rw [← Real.rpow_add hX, ← Real.rpow_add hX]; ring_nf
  have eX2 : X ^ (-(2 * β + 1)) = X ^ (-(2 * β)) * X ^ (-(1 : ℝ)) := by
    rw [← Real.rpow_add hX]; ring_nf
  have eY : Y ^ (-(2 * β + γ j)) = Y ^ (-(2 * β)) * Y ^ (-γ j) := by
    rw [← Real.rpow_add hY]; ring_nf
  have hpX : 0 < X ^ (-(2 * β)) := Real.rpow_pos_of_pos hX _
  have hpY : 0 < Y ^ (-(2 * β)) := Real.rpow_pos_of_pos hY _
  have hYg : Y ^ (-γ j) ≤ 2 ^ γ j * X ^ (-γ j) := by
    refine (Real.rpow_le_rpow_of_nonpos (by positivity) hy2 (by linarith)).trans (le_of_eq ?_)
    rw [Real.div_rpow hX.le (by norm_num), Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2), div_eq_mul_inv, inv_inv,
      mul_comm]
  have hX1 : X ^ (-(1 : ℝ)) ≤ Q * (1 + X)⁻¹ := by
    have h1 : 1 + X ≤ X * Q := by
      have : 1 ≤ X / D.K₀ := (one_le_div hK0).2 hx0
      have e : X * Q = X + X / D.K₀ := by simp only [Q]; ring
      linarith
    rw [Real.rpow_neg_one, ← div_eq_mul_inv, le_div_iff₀ (by positivity : (0:ℝ) < 1 + X),
      inv_mul_le_iff₀ hX]
    exact h1
  have t1 : |bx - by_| / ax ≤ |Lj| / cB * m * (X ^ (-γ j) * X ^ (-(1 : ℝ))) := by
    rw [div_le_iff₀ hax0]
    calc |bx - by_| ≤ |Lj| * m * X ^ (-(2 * β + γ j + 1)) := hb
      _ = |Lj| / cB * m * (X ^ (-γ j) * X ^ (-(1 : ℝ))) * (cB * X ^ (-(2 * β))) := by
          rw [eX1]; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hax (by positivity)
  have t2 : |by_| * |ay - ax| / (ax * ay) ≤ |Kd| * |L0| / cB ^ 2 * m * (Y ^ (-γ j) * X ^ (-(1 : ℝ))) := by
    rw [div_le_iff₀ (mul_pos hax0 hay0)]
    calc |by_| * |ay - ax| ≤ (|Kd| * Y ^ (-(2 * β + γ j))) * (|L0| * m * X ^ (-(2 * β + 1))) :=
          mul_le_mul hby ha (abs_nonneg _) (by positivity)
      _ = |Kd| * |L0| / cB ^ 2 * m * (Y ^ (-γ j) * X ^ (-(1 : ℝ))) *
            ((cB * X ^ (-(2 * β))) * (cB * Y ^ (-(2 * β)))) := by
          rw [eY, eX2]; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul hax hay (by positivity) hax0.le) (by positivity)
  have hXg : 0 ≤ X ^ (-γ j) := by positivity
  have hX1' : 0 ≤ X ^ (-(1 : ℝ)) := by positivity
  calc |D.a N k j - D.a N l j| = |bx / ax - by_ / ay| := rfl
    _ ≤ |bx - by_| / ax + |by_| * |ay - ax| / (ax * ay) := hq
    _ ≤ |Lj| / cB * m * (X ^ (-γ j) * X ^ (-(1 : ℝ))) +
        |Kd| * |L0| / cB ^ 2 * m * (Y ^ (-γ j) * X ^ (-(1 : ℝ))) := add_le_add t1 t2
    _ ≤ |Lj| / cB * m * (X ^ (-γ j) * (Q * (1 + X)⁻¹)) +
        |Kd| * |L0| / cB ^ 2 * m * ((2 ^ γ j * X ^ (-γ j)) * (Q * (1 + X)⁻¹)) := by
          gcongr
    _ = _ := by ring

/-- **`reg_grad` of `GridLocGrad`** for the paper's model with the `C²` basis (`AssC2`). -/
theorem reg_grad_of_C2 (H : AssC2 D.b e β γ γR) : ∃ C, ∀ N, ∀ k ∈ D.K N, ∀ l ∈ D.K N,
    ‖latticePt d (2 * π / D.L) (k - l)‖ ≤ ‖latticePt d (2 * π / D.L) k‖ / 2 → ∀ j,
    |D.a N k j - D.a N l j| ≤ C * ‖latticePt d (2 * π / D.L) (k - l)‖ *
      (1 + ‖latticePt d (2 * π / D.L) k‖)⁻¹ * ‖freqPt D.L k‖ ^ (-γ j) := by
  classical
  choose K hK using fun j => M.reg_grad_one H j
  have hev := (Filter.eventually_all.2 hK)
  set w : ((Fin d → ℤ) × (Fin d → ℤ)) × Fin (J + 1) → ℝ := fun p =>
    ‖latticePt d (2 * π / D.L) (p.1.1 - p.1.2)‖ * (1 + ‖latticePt d (2 * π / D.L) p.1.1‖)⁻¹ *
      ‖freqPt D.L p.1.1‖ ^ (-γ p.2)
  set S : ℕ → Finset (((Fin d → ℤ) × (Fin d → ℤ)) × Fin (J + 1)) := fun N =>
    ((D.K N ×ˢ D.K N) ×ˢ Finset.univ).filter fun p => p.1.1 ≠ p.1.2 ∧
      ‖latticePt d (2 * π / D.L) (p.1.1 - p.1.2)‖ ≤ ‖latticePt d (2 * π / D.L) p.1.1‖ / 2
  have hw : ∀ N, ∀ p ∈ S N, 0 < w p := by
    intro N p hp
    simp only [S, Finset.mem_filter, Finset.mem_product] at hp
    obtain ⟨⟨⟨hk, -⟩, -⟩, hne, -⟩ := hp
    obtain ⟨hx0, -⟩ := norm_freq_bounds D M.design.L_pos hk
    have hX : 0 < ‖freqPt D.L p.1.1‖ := lt_of_lt_of_le M.design.K0_pos hx0
    have hm : 0 < ‖latticePt d (2 * π / D.L) (p.1.1 - p.1.2)‖ := by
      rw [norm_pos_iff, ← latticePt_sub, sub_ne_zero]
      intro h
      apply hne
      funext i
      have := congrArg (fun v : Freq d => v i) h
      simp only [latticePt_apply] at this
      have h2 : (2 * π / D.L) ≠ 0 := by have := M.design.L_pos; positivity
      exact_mod_cast mul_left_cancel₀ h2 this
    simp only [w]
    exact mul_pos (mul_pos hm (inv_pos.2 (by positivity))) (Real.rpow_pos_of_pos hX _)
  have hev' : ∀ᶠ N in atTop, ∀ p ∈ S N, |D.a N p.1.1 p.2 - D.a N p.1.2 p.2| ≤ (∑ j, |K j|) * w p := by
    filter_upwards [hev] with N hN p hp
    simp only [S, Finset.mem_filter, Finset.mem_product] at hp
    obtain ⟨⟨⟨hk, hl⟩, -⟩, hne, hc⟩ := hp
    have h1 := hN p.2 p.1.1 hk p.1.2 hl hne hc
    have hw0 : 0 ≤ w p := by simp only [w]; positivity
    refine h1.trans ?_
    have : K p.2 ≤ ∑ j, |K j| := (le_abs_self _).trans
      (Finset.single_le_sum (f := fun j => |K j|) (fun j _ => abs_nonneg _) (Finset.mem_univ _))
    calc K p.2 * ‖latticePt d (2 * π / D.L) (p.1.1 - p.1.2)‖ * (1 + ‖latticePt d (2 * π / D.L) p.1.1‖)⁻¹ *
          ‖freqPt D.L p.1.1‖ ^ (-γ p.2) = K p.2 * w p := by simp only [w]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right this hw0
  obtain ⟨C, hC⟩ := forall_of_eventually_bound S (fun N p => D.a N p.1.1 p.2 - D.a N p.1.2 p.2) w hw hev'
  refine ⟨max C 0, fun N k hk l hl hkl j => ?_⟩
  by_cases hne : k = l
  · subst hne
    simp only [sub_self, abs_zero]
    have hX := (norm_freq_bounds D M.design.L_pos hk).1
    positivity
  · have hp : ((k, l), j) ∈ S N := by
      simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true]
      exact ⟨⟨hk, hl⟩, hne, hkl⟩
    have := hC N _ hp
    have hw0 : 0 ≤ w ((k, l), j) := (hw N _ hp).le
    refine this.trans ?_
    calc C * w ((k, l), j) ≤ max C 0 * w ((k, l), j) := mul_le_mul_of_nonneg_right (le_max_left _ _) hw0
      _ = _ := by simp only [w]; ring

end GridModelPaper

end Microergodic

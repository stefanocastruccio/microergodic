import Mathlib
import GaussianLean.Fourier.Aliasing

/-!
# Second differences of a symbol and of its periodization

* `abs_secondDiff_le_of_ball`: Taylor, `|F(y+η) + F(y-η) - 2F(y)| ≤ 2B|η|²` when `F ∈ C²` near `B̄(y,|η|)` and
  `‖D²F‖ ≤ B` there (mean value inequality for `z ↦ F(y+z) + F(y-z)`, whose derivative vanishes at `0`);
* `abs_secondDiff_le`: for `0 ≤ F ≤ c₂(1+|ω|)^{-s}`, `F ∈ C²` on `{|ω| > R}` with `‖D²F(ω)‖ ≤ C₂|ω|^{-s-2}`:
  `|F(y+η) + F(y-η) - 2F(y)| ≤ K(1+|η|)^{s+2}(1+|y|)^{-s-2}` for all `y, η`;
* `tsum_secondDiff_le`: for the periodization `F_κ(x) = ∑_pF(x+κp)` with `F ≥ c₁(1+|ω|)^{-s}` and `|x| ≤ |x+κp|`:
  `|F_κ(x+η) + F_κ(x-η) - 2F_κ(x)| ≤ (K/c₁)(1+|η|)^{s+2}(1+|x|)^{-2}F_κ(x)`;
* `norm_le_norm_add_latticePt`: `|x| ≤ |x + (2π/h)p|` for `|x| ≤ cπ/h`, `c ≤ 1`.
-/

open MeasureTheory Filter Metric Set
open scoped Real Topology

namespace GaussianLean

variable {d : ℕ}

/-- **Taylor's bound for the second difference** on a ball. -/
theorem abs_secondDiff_le_of_ball {F : Freq d → ℝ} {V : Set (Freq d)} (hV : IsOpen V)
    (hF : ContDiffOn ℝ 2 F V) {y η : Freq d} {B : ℝ} (hball : closedBall y ‖η‖ ⊆ V)
    (hB : ∀ w ∈ closedBall y ‖η‖, ‖iteratedFDeriv ℝ 2 F w‖ ≤ B) :
    |F (y + η) + F (y - η) - 2 * F y| ≤ 2 * B * ‖η‖ ^ 2 := by
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB y (mem_closedBall_self (norm_nonneg _)))
  have hdiff : ∀ w ∈ V, DifferentiableAt ℝ F w := fun w hw =>
    (hF.differentiableOn (by norm_num)).differentiableAt (hV.mem_nhds hw)
  have hF1 : ContDiffOn ℝ 1 (fun w => fderiv ℝ F w) V := hF.fderiv_of_isOpen hV (by norm_num)
  have hdd : ∀ w ∈ V, DifferentiableAt ℝ (fderiv ℝ F) w := fun w hw =>
    (hF1.differentiableOn (by norm_num)).differentiableAt (hV.mem_nhds hw)
  have hnorm : ∀ w, ‖fderiv ℝ (fderiv ℝ F) w‖ = ‖iteratedFDeriv ℝ 2 F w‖ := fun w => by
    rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
  -- `fderiv F` is `B`-Lipschitz on the ball
  have hlip : ∀ a ∈ closedBall y ‖η‖, ∀ b ∈ closedBall y ‖η‖, ‖fderiv ℝ F a - fderiv ℝ F b‖ ≤ B * ‖a - b‖ :=
    fun a ha b hb => (convex_closedBall y ‖η‖).norm_image_sub_le_of_norm_fderiv_le
      (fun w hw => hdd w (hball hw)) (fun w hw => by rw [hnorm]; exact hB w hw) hb ha
  -- `φ(z) = F(y+z) + F(y-z)`
  set φ : Freq d → ℝ := fun z => F (y + z) + F (y - z)
  have hmem : ∀ z ∈ closedBall (0 : Freq d) ‖η‖, y + z ∈ closedBall y ‖η‖ ∧ y - z ∈ closedBall y ‖η‖ := by
    intro z hz
    rw [mem_closedBall, dist_zero_right] at hz
    refine ⟨?_, ?_⟩ <;> rw [mem_closedBall, dist_eq_norm]
    · rwa [add_sub_cancel_left]
    · rwa [sub_sub_cancel_left, norm_neg]
  have hder : ∀ z ∈ closedBall (0 : Freq d) ‖η‖,
      HasFDerivAt φ (fderiv ℝ F (y + z) - fderiv ℝ F (y - z)) z := by
    intro z hz
    obtain ⟨h1, h2⟩ := hmem z hz
    have d1 := (hdiff _ (hball h1)).hasFDerivAt.comp z ((hasFDerivAt_id z).const_add y)
    have d2 := (hdiff _ (hball h2)).hasFDerivAt.comp z ((hasFDerivAt_id z).const_sub y)
    have := d1.add d2
    have e : (fderiv ℝ F (y + z)).comp (ContinuousLinearMap.id ℝ (Freq d)) +
        (fderiv ℝ F (y - z)).comp (-ContinuousLinearMap.id ℝ (Freq d)) = fderiv ℝ F (y + z) - fderiv ℝ F (y - z) := by
      ext v; simp [sub_eq_add_neg]
    rw [e] at this
    exact this
  have hbd : ∀ z ∈ closedBall (0 : Freq d) ‖η‖, ‖fderiv ℝ φ z‖ ≤ 2 * B * ‖η‖ := by
    intro z hz
    obtain ⟨h1, h2⟩ := hmem z hz
    rw [(hder z hz).fderiv]
    refine (hlip _ h1 _ h2).trans ?_
    rw [show y + z - (y - z) = (2 : ℝ) • z by rw [two_smul]; abel, norm_smul, Real.norm_two]
    rw [mem_closedBall, dist_zero_right] at hz
    nlinarith
  have hmv := (convex_closedBall (0 : Freq d) ‖η‖).norm_image_sub_le_of_norm_fderiv_le
    (fun z hz => (hder z hz).differentiableAt) hbd (mem_closedBall_self (norm_nonneg _))
    (show η ∈ closedBall (0 : Freq d) ‖η‖ by rw [mem_closedBall, dist_zero_right])
  simp only [φ, add_zero, sub_zero, Real.norm_eq_abs] at hmv
  have e : F (y + η) + F (y - η) - 2 * F y = F (y + η) + F (y - η) - (F y + F y) := by ring
  rw [e]
  refine hmv.trans (le_of_eq ?_)
  ring

/-- **The second difference of a symbol**: `|F(y+η) + F(y-η) - 2F(y)| ≤ K(1+|η|)^{s+2}(1+|y|)^{-s-2}`. -/
theorem abs_secondDiff_le {F : Freq d → ℝ} {s c₂ C₂ R : ℝ} (hs : 0 ≤ s) (hR : 0 ≤ R)
    (hF0 : ∀ ω, 0 ≤ F ω) (hup : ∀ ω, F ω ≤ c₂ * (1 + ‖ω‖) ^ (-s))
    (hC2 : ContDiffOn ℝ 2 F {ω | R < ‖ω‖})
    (hD2 : ∀ ω, R < ‖ω‖ → ‖iteratedFDeriv ℝ 2 F ω‖ ≤ C₂ * ‖ω‖ ^ (-(s + 2))) :
    ∃ K, ∀ y η : Freq d, |F (y + η) + F (y - η) - 2 * F y| ≤
      K * (1 + ‖η‖) ^ (s + 2) * (1 + ‖y‖) ^ (-(s + 2)) := by
  set c₂' := max c₂ 0
  set C₂' := max C₂ 0
  set s' := s + 2
  have hs' : 0 < s' := by simp only [s']; linarith
  have hFb : ∀ ω, F ω ≤ c₂' := fun ω => by
    refine (hup ω).trans ?_
    have h1 : (1 + ‖ω‖) ^ (-s) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg ω]) (by linarith)
    have h0 : 0 ≤ (1 + ‖ω‖) ^ (-s) := Real.rpow_nonneg (by positivity) _
    calc c₂ * (1 + ‖ω‖) ^ (-s) ≤ c₂' * (1 + ‖ω‖) ^ (-s) := mul_le_mul_of_nonneg_right (le_max_left _ _) h0
      _ ≤ c₂' * 1 := mul_le_mul_of_nonneg_left h1 (le_max_right _ _)
      _ = c₂' := mul_one _
  have hc₂' : 0 ≤ c₂' := le_max_right _ _
  have hC₂' : 0 ≤ C₂' := le_max_right _ _
  have hV : IsOpen {ω : Freq d | R < ‖ω‖} := isOpen_lt continuous_const continuous_norm
  set Q := 4 * R + 6
  have hQ : 0 < Q := by simp only [Q]; linarith
  refine ⟨4 * c₂' * Q ^ s' + 2 * C₂' * 4 ^ s', fun y η => ?_⟩
  set E := 1 + ‖η‖
  set Y := 1 + ‖y‖
  have hE : 1 ≤ E := by simp only [E]; linarith [norm_nonneg η]
  have hY : 1 ≤ Y := by simp only [Y]; linarith [norm_nonneg y]
  have hE0 : 0 < E := by linarith
  have hY0 : 0 < Y := by linarith
  have hratio : E ^ s' * Y ^ (-s') = (E / Y) ^ s' := by
    rw [Real.div_rpow hE0.le hY0.le, Real.rpow_neg hY0.le, div_eq_mul_inv]
  rw [mul_assoc, hratio]
  have hEY0 : 0 ≤ (E / Y) ^ s' := Real.rpow_nonneg (by positivity) _
  by_cases hA : 2 * R + 2 < ‖y‖ ∧ ‖η‖ ≤ ‖y‖ / 2
  · obtain ⟨hy, hη⟩ := hA
    have hy0 : 0 < ‖y‖ := by linarith
    have hball : closedBall y ‖η‖ ⊆ {ω : Freq d | R < ‖ω‖} := fun w hw => by
      rw [mem_closedBall, dist_eq_norm] at hw
      have := norm_sub_norm_le y w
      rw [norm_sub_rev] at this
      show R < ‖w‖
      linarith
    have hB : ∀ w ∈ closedBall y ‖η‖, ‖iteratedFDeriv ℝ 2 F w‖ ≤ C₂' * (‖y‖ / 2) ^ (-s') := by
      intro w hw
      have hw' : ‖y‖ / 2 ≤ ‖w‖ := by
        rw [mem_closedBall, dist_eq_norm] at hw
        have := norm_sub_norm_le y w
        rw [norm_sub_rev] at this
        linarith
      have hwR : R < ‖w‖ := by linarith
      refine (hD2 w hwR).trans ?_
      calc C₂ * ‖w‖ ^ (-(s + 2)) ≤ C₂' * ‖w‖ ^ (-s') :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (by linarith) _)
        _ ≤ C₂' * (‖y‖ / 2) ^ (-s') :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by positivity) hw' (by linarith)) hC₂'
    have h1 := abs_secondDiff_le_of_ball hV (hC2) hball hB
    refine h1.trans ?_
    -- `(|y|/2)^{-s'} ≤ (4/Y)^{s'}` and `|η|² ≤ E^{s'}`
    have hY4 : Y / 4 ≤ ‖y‖ / 2 := by simp only [Y]; linarith
    have hyq : (‖y‖ / 2) ^ (-s') ≤ (4 / Y) ^ s' := by
      calc (‖y‖ / 2) ^ (-s') ≤ (Y / 4) ^ (-s') := Real.rpow_le_rpow_of_nonpos (by positivity) hY4 (by linarith)
        _ = (4 / Y) ^ s' := by rw [Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity), inv_div]
    have hηE : ‖η‖ ^ 2 ≤ E ^ s' := by
      have h2 : ‖η‖ ^ 2 ≤ E ^ (2 : ℝ) := by
        rw [Real.rpow_two]; exact pow_le_pow_left₀ (norm_nonneg _) (by simp only [E]; linarith) 2
      exact h2.trans (Real.rpow_le_rpow_of_exponent_le hE (by simp only [s']; linarith))
    have hprod : (4 / Y) ^ s' * E ^ s' = 4 ^ s' * (E / Y) ^ s' := by
      rw [← Real.mul_rpow (by positivity) (by positivity), ← Real.mul_rpow (by positivity) (by positivity)]
      congr 1; field_simp
    calc 2 * (C₂' * (‖y‖ / 2) ^ (-s')) * ‖η‖ ^ 2 ≤ 2 * (C₂' * (4 / Y) ^ s') * E ^ s' := by
          gcongr
      _ = 2 * C₂' * 4 ^ s' * (E / Y) ^ s' := by
          have : 2 * (C₂' * (4 / Y) ^ s') * E ^ s' = 2 * C₂' * ((4 / Y) ^ s' * E ^ s') := by ring
          rw [this, hprod]; ring
      _ ≤ (4 * c₂' * Q ^ s' + 2 * C₂' * 4 ^ s') * (E / Y) ^ s' := by
          rw [add_mul]
          have : 0 ≤ 4 * c₂' * Q ^ s' * (E / Y) ^ s' := by positivity
          linarith
  · -- crude bound
    have hcrude : |F (y + η) + F (y - η) - 2 * F y| ≤ 4 * c₂' := by
      have a1 := hF0 (y + η); have a2 := hF0 (y - η); have a3 := hF0 y
      have b1 := hFb (y + η); have b2 := hFb (y - η); have b3 := hFb y
      rw [abs_le]; constructor <;> linarith
    have hEY : 1 / Q ≤ E / Y := by
      rw [div_le_div_iff₀ hQ hY0, one_mul]
      rcases not_and_or.1 hA with h | h
      · push Not at h
        simp only [Y, Q]; nlinarith
      · push Not at h
        simp only [Y, Q, E]; nlinarith [norm_nonneg η, norm_nonneg y]
    have hpow : (1 / Q) ^ s' ≤ (E / Y) ^ s' := Real.rpow_le_rpow (by positivity) hEY hs'.le
    have hQQ : Q ^ s' * (1 / Q) ^ s' = 1 := by
      rw [← Real.mul_rpow hQ.le (by positivity), mul_one_div_cancel hQ.ne', Real.one_rpow]
    calc |F (y + η) + F (y - η) - 2 * F y| ≤ 4 * c₂' := hcrude
      _ = 4 * c₂' * Q ^ s' * (1 / Q) ^ s' := by rw [mul_assoc, hQQ, mul_one]
      _ ≤ 4 * c₂' * Q ^ s' * (E / Y) ^ s' := by gcongr
      _ ≤ (4 * c₂' * Q ^ s' + 2 * C₂' * 4 ^ s') * (E / Y) ^ s' := by
          rw [add_mul]
          have : 0 ≤ 2 * C₂' * 4 ^ s' * (E / Y) ^ s' := by positivity
          linarith

/-- `|x| ≤ |x + (2π/h)p|` for `|x| ≤ cπ/h`, `c ≤ 1`. -/
lemma norm_le_norm_add_latticePt {c h : ℝ} (hc : c ≤ 1) (hh : 0 < h) {x : Freq d} (hx : ‖x‖ ≤ c * π / h)
    (p : Fin d → ℤ) : ‖x‖ ≤ ‖x + latticePt d (2 * π / h) p‖ := by
  rcases eq_or_ne p 0 with rfl | hp
  · have : latticePt d (2 * π / h) (0 : Fin d → ℤ) = 0 := by ext i; simp [latticePt]
    rw [this, add_zero]
  · have h1 := sep_ball (c' := c) hh hx hp
    have h2 := one_le_norm_latticePt hp
    have h3 : c * π / h ≤ (2 - c) * π * ‖latticePt d 1 p‖ / h := by
      rw [div_le_div_iff_of_pos_right hh]
      have : c * π ≤ (2 - c) * π := by nlinarith [Real.pi_pos]
      nlinarith [Real.pi_pos]
    linarith

/-- **The second difference of a periodization.** -/
theorem tsum_secondDiff_le {F : Freq d → ℝ} {s c₁ K κ : ℝ} (hc₁ : 0 < c₁)
    (hlo : ∀ ω, c₁ * (1 + ‖ω‖) ^ (-s) ≤ F ω)
    (hK : ∀ y η : Freq d, |F (y + η) + F (y - η) - 2 * F y| ≤ K * (1 + ‖η‖) ^ (s + 2) * (1 + ‖y‖) ^ (-(s + 2)))
    (hsum : ∀ ω, Summable fun p => F (ω + latticePt d κ p)) {x : Freq d}
    (hx : ∀ p, ‖x‖ ≤ ‖x + latticePt d κ p‖) (η : Freq d) :
    |(∑' p, F (x + η + latticePt d κ p)) + (∑' p, F (x - η + latticePt d κ p)) -
        2 * ∑' p, F (x + latticePt d κ p)| ≤
      K / c₁ * (1 + ‖η‖) ^ (s + 2) * (1 + ‖x‖) ^ (-(2 : ℝ)) * ∑' p, F (x + latticePt d κ p) := by
  have hK0 : 0 ≤ K := by
    have := hK 0 0
    simp only [add_zero, sub_zero, norm_zero, Real.one_rpow, mul_one] at this
    linarith [abs_nonneg (F 0 + F 0 - 2 * F 0)]
  set E := (1 + ‖η‖) ^ (s + 2)
  have hE : 0 ≤ E := Real.rpow_nonneg (by positivity) _
  set X := (1 + ‖x‖) ^ (-(2 : ℝ))
  have hX : 0 ≤ X := Real.rpow_nonneg (by positivity) _
  have e : (∑' p, F (x + η + latticePt d κ p)) + (∑' p, F (x - η + latticePt d κ p)) -
      2 * ∑' p, F (x + latticePt d κ p) =
      ∑' p, (F ((x + latticePt d κ p) + η) + F ((x + latticePt d κ p) - η) - 2 * F (x + latticePt d κ p)) := by
    rw [← (hsum _).tsum_add (hsum _), ← tsum_mul_left, ← ((hsum _).add (hsum _)).tsum_sub ((hsum x).mul_left 2)]
    refine tsum_congr fun p => ?_
    rw [show x + latticePt d κ p + η = x + η + latticePt d κ p by abel,
      show x + latticePt d κ p - η = x - η + latticePt d κ p by abel]
  rw [e]
  have hb : HasSum (fun p => K / c₁ * E * X * F (x + latticePt d κ p))
      (K / c₁ * E * X * ∑' p, F (x + latticePt d κ p)) := (hsum x).hasSum.mul_left _
  rw [← Real.norm_eq_abs]
  refine tsum_of_norm_bounded hb fun p => ?_
  set z := x + latticePt d κ p
  have hz : ‖x‖ ≤ ‖z‖ := hx p
  rw [Real.norm_eq_abs]
  refine (hK z η).trans ?_
  have hz0 : 0 < 1 + ‖z‖ := by positivity
  have hsplit : (1 + ‖z‖) ^ (-(s + 2)) = (1 + ‖z‖) ^ (-(2 : ℝ)) * (1 + ‖z‖) ^ (-s) := by
    rw [← Real.rpow_add hz0]; ring_nf
  have h2 : (1 + ‖z‖) ^ (-(2 : ℝ)) ≤ X :=
    Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by norm_num)
  have h3 : (1 + ‖z‖) ^ (-s) ≤ F z / c₁ := by rw [le_div_iff₀ hc₁, mul_comm]; exact hlo z
  rw [hsplit]
  calc K * E * ((1 + ‖z‖) ^ (-(2 : ℝ)) * (1 + ‖z‖) ^ (-s)) ≤ K * E * (X * (F z / c₁)) := by
        gcongr
      _ = K / c₁ * E * X * F z := by field_simp

end GaussianLean

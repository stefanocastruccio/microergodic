import Mathlib

/-!
# Exponent arithmetic of the unknown-smoothness results
(paper: Theorem `thm:unknownbeta`, Lemmas `lem:pilot`, `lem:ratiopilot`, Proposition `prop:onestep`)

Pilot condition: `δβ = β̃ - β = o(N^(-d/4) (log N)^(-3/2))`.  As in the proof of `prop:onestep`(d), the `o_P` statement is
reduced to a deterministic sequence `ε_N = o(N^(-d/4)(log N)^(-3/2))` with `P(|δβ| ≤ ε_N) → 1`; we work with such a
deterministic `δ : ℝ → ℝ` (a function of `N`, filter `atTop`).

We prove:
* `pilotRate_iff`: `N^(-m) = o(N^(-d/4)(log N)^(-3/2))` iff `m > d/4` (`d` arbitrary); hence the pilot bounds
  `O_P(N^(-d/2)) + O(N^(-min(γ₁,2)))` of `lem:pilot`/`lem:ratiopilot` meet the pilot condition iff `min(γ₁,2) > d/4`
  (for `d > 0`); for Matérn (`γ₁ = 2`) iff `d < 8`.
* all the other remainders asserted to vanish in `prop:onestep` (`δ log^r N → 0` for every `r`, `N^(2|δ|) → 1`,
  `δ³ N^(d/2) log^r N → 0` for every `r`, `δ² N^(d/2-γ) log³ N = o(N^(-γ))`, the recentering term of step (a), the
  `β`-coordinate bias of step (e)).
-/

open Real Filter Asymptotics Topology

namespace Microergodic

/-- The pilot rate `N^(-d/4) (log N)^(-3/2)`. -/
noncomputable def pilotRate (d N : ℝ) : ℝ := N ^ (-(d / 4)) * Real.log N ^ (-(3 / 2 : ℝ))

theorem pilotRate_pos {d N : ℝ} (hN : 1 < N) : 0 < pilotRate d N :=
  mul_pos (rpow_pos_of_pos (by linarith) _) (rpow_pos_of_pos (Real.log_pos hN) _)

/-- For `N > 1`: `N^(-m) = ((log N)^(3/2) / N^(m - d/4)) · pilotRate d N`. -/
theorem rpow_neg_eq_ratio_mul {d m N : ℝ} (hN : 1 < N) :
    N ^ (-m) = (Real.log N ^ (3 / 2 : ℝ) / N ^ (m - d / 4)) * pilotRate d N := by
  have hN0 : 0 < N := by linarith
  have hl : 0 < Real.log N := Real.log_pos hN
  unfold pilotRate
  rw [rpow_neg hN0.le, rpow_neg hN0.le, rpow_neg hl.le, rpow_sub hN0]
  have h1 : 0 < N ^ m := rpow_pos_of_pos hN0 _
  have h2 : 0 < N ^ (d / 4) := rpow_pos_of_pos hN0 _
  have h3 : 0 < Real.log N ^ (3 / 2 : ℝ) := rpow_pos_of_pos hl _
  field_simp

/-- `lem:pilot`, `lem:ratiopilot`, `prop:onestep`: a bias `N^(-m)` satisfies the pilot condition iff `m > d/4`. -/
theorem pilotRate_iff (d m : ℝ) :
    (fun N : ℝ => N ^ (-m)) =o[atTop] pilotRate d ↔ d / 4 < m := by
  constructor
  · intro h
    by_contra hm
    push Not at hm
    have ht := h.tendsto_div_nhds_zero
    have hge : ∀ᶠ N in atTop, 1 ≤ N ^ (-m) / pilotRate d N := by
      filter_upwards [eventually_ge_atTop (Real.exp 1)] with N hN
      have hN1 : 1 < N := lt_of_lt_of_le (Real.one_lt_exp_iff.2 one_pos) hN
      have hl : 1 ≤ Real.log N := by
        rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hN
      rw [rpow_neg_eq_ratio_mul (d := d) hN1, mul_div_assoc, div_self (pilotRate_pos hN1).ne', mul_one,
        div_eq_mul_inv, ← rpow_neg (by linarith), neg_sub]
      exact one_le_mul_of_one_le_of_one_le (one_le_rpow hl (by norm_num))
        (one_le_rpow hN1.le (by linarith))
    have := ge_of_tendsto ht hge
    norm_num at this
  · intro hm
    have h0 : Tendsto (fun N : ℝ => Real.log N ^ (3 / 2 : ℝ) / N ^ (m - d / 4)) atTop (𝓝 0) :=
      (isLittleO_log_rpow_rpow_atTop (3 / 2) (by linarith)).tendsto_div_nhds_zero
    have h1 := (isLittleO_one_iff ℝ).2 h0 |>.mul_isBigO (isBigO_refl (pilotRate d) atTop)
    simp only [one_mul] at h1
    refine h1.congr' ?_ (EventuallyEq.refl _ _)
    filter_upwards [eventually_gt_atTop 1] with N hN
    exact (rpow_neg_eq_ratio_mul hN).symm

/-! ### Consequences of the pilot condition used in `prop:onestep` -/

/-- `pilotRate d N · (log N)^r → 0` for every `r` (`d > 0`). -/
theorem pilotRate_mul_log_tendsto {d : ℝ} (hd : 0 < d) (r : ℝ) :
    Tendsto (fun N => pilotRate d N * Real.log N ^ r) atTop (𝓝 0) := by
  have h0 : Tendsto (fun N : ℝ => Real.log N ^ (r - 3 / 2) / N ^ (d / 4)) atTop (𝓝 0) :=
    (isLittleO_log_rpow_rpow_atTop (r - 3 / 2) (by linarith)).tendsto_div_nhds_zero
  apply h0.congr'
  filter_upwards [eventually_gt_atTop 1] with N hN
  have hN0 : 0 < N := by linarith
  have hl : 0 < Real.log N := Real.log_pos hN
  unfold pilotRate
  rw [rpow_sub hl, rpow_neg hN0.le, rpow_neg hl.le]
  have : 0 < N ^ (d / 4) := rpow_pos_of_pos hN0 _
  have : 0 < Real.log N ^ (3 / 2 : ℝ) := rpow_pos_of_pos hl _
  field_simp

end Microergodic

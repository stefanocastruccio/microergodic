import Mathlib
import GaussianLean.Asymptotics.StochasticOrder
import Microergodic.Common.PilotExponents
import GaussianLean.Asymptotics.StochasticOrderHelpers

/-!
# Proposition `prop:onestep`: the pilot step
(paper: proof of Proposition `prop:onestep`, (a): "Since `δβ log N → 0` in probability,
`|k|^{±2|β'-β̃|} ≤ N^{2|δβ|} → 1` uniformly over `|k| ≤ N`"; (d): "Fix a deterministic sequence `ε_N → 0` with
`P(|δβ| ≤ ε_N) → 1` and `ε_N = o(N^{-d/4}(log N)^{-3/2})`")

* `exists_vanishing_of_isLittleOP`: the **diagonal argument**: `X_N = o_P(r_N)` gives deterministic `c_N → 0`, `c_N > 0`,
  with `P(|X_N| > c_N|r_N|) → 0`;
* `pilot_eps`: from the pilot rate `β̃ - β = o_P(N^{-d/4}(log N)^{-3/2})` (with `N = R_N`), a deterministic `ε_N ≥ 0`
  with `P(|δβ| > ε_N) → 0`, `ε_N (log R_N)^r → 0` for every real `r`, `(1 + R_N)^{2ε_N} → 1`, and
  `ε_N = o(N^{-d/4}(log N)^{-3/2})`;
* `pilot_eps_le_two`: in particular, eventually `(1 + R_N)^{2ε_N} ≤ 2`, and w.p. → 1 `|δβ| ≤ ε_N` and
  `(1 + R_N)^{2|δβ|} ≤ 2`.

The diagonal argument `exists_vanishing_of_isLittleOP` and `one_add_rpow_tendsto_one` are general and live in `GaussianLean/Asymptotics/StochasticOrderHelpers.lean`.
-/

open MeasureTheory Filter GaussianLean
open scoped Topology ENNReal

namespace Microergodic

section Pilot

variable {Ω : ℕ → Type*} {m : ∀ N, MeasurableSpace (Ω N)} {P : ∀ N, Measure (Ω N)}

/-- **The pilot step**: under the pilot rate `β̃ - β = o_P(N^{-d/4}(log N)^{-3/2})` (with `N = R_N → ∞`) there is a
deterministic `ε_N ≥ 0` with `P(|β̃ - β| > ε_N) → 0`, `ε_N (log R_N)^r → 0` for every real `r`, and
`(1 + R_N)^{2ε_N} → 1`. -/
theorem pilot_eps {d : ℝ} (hd : 0 < d) {R : ℕ → ℝ} (hR : Tendsto R atTop atTop) {β : ℝ}
    {βt : ∀ N, Ω N → ℝ} (h : IsLittleOP P atTop (fun N ω => βt N ω - β) (fun N => pilotRate d (R N))) :
    ∃ ε : ℕ → ℝ, (∀ N, 0 ≤ ε N) ∧ (∀ r : ℝ, Tendsto (fun N => ε N * Real.log (R N) ^ r) atTop (𝓝 0)) ∧
      Tendsto (fun N => (1 + R N) ^ (2 * ε N)) atTop (𝓝 1) ∧
      Tendsto (fun N => P N {ω | ε N < |βt N ω - β|}) atTop (𝓝 0) ∧
      ε =o[atTop] fun N => pilotRate d (R N) := by
  obtain ⟨c, hc0, hc, hP⟩ := exists_vanishing_of_isLittleOP h
  set ε : ℕ → ℝ := fun N => c N * |pilotRate d (R N)|
  have hε0 : ∀ N, 0 ≤ ε N := fun N => mul_nonneg (hc0 N).le (abs_nonneg _)
  have hlog : ∀ r : ℝ, Tendsto (fun N => ε N * Real.log (R N) ^ r) atTop (𝓝 0) := by
    intro r
    have h2 := (pilotRate_mul_log_tendsto hd r).comp hR
    have h3 := hc.mul h2
    rw [zero_mul] at h3
    refine h3.congr' ?_
    filter_upwards [hR.eventually_gt_atTop 1] with N hN
    simp only [Function.comp_apply, ε, abs_of_pos (pilotRate_pos hN)]
    ring
  refine ⟨ε, hε0, hlog, one_add_rpow_tendsto_one hR hε0 (by simpa using hlog 1), ?_, ?_⟩
  · refine hP.congr fun N => ?_
    simp only [ε, Real.norm_eq_abs]
  · refine Asymptotics.IsLittleO.of_bound fun η hη => ?_
    filter_upwards [hc.eventually (Iic_mem_nhds hη)] with N hN
    simp only [ε, Real.norm_eq_abs, abs_mul, abs_abs, abs_of_pos (hc0 N)]
    exact mul_le_mul_of_nonneg_right hN (abs_nonneg _)

/-- **The pilot step, as used below**: eventually `(1 + R_N)^{2ε_N} ≤ 2`, and with probability tending to one
`|δβ| ≤ ε_N` and `(1 + R_N)^{2|δβ|} ≤ 2`. -/
theorem pilot_eps_le_two {d : ℝ} (hd : 0 < d) {R : ℕ → ℝ} (hR : Tendsto R atTop atTop) {β : ℝ}
    {βt : ∀ N, Ω N → ℝ} (h : IsLittleOP P atTop (fun N ω => βt N ω - β) (fun N => pilotRate d (R N))) :
    ∃ ε : ℕ → ℝ, (∀ N, 0 ≤ ε N) ∧ (∀ r : ℝ, Tendsto (fun N => ε N * Real.log (R N) ^ r) atTop (𝓝 0)) ∧
      (∀ᶠ N in atTop, (1 + R N) ^ (2 * ε N) ≤ 2) ∧
      Tendsto (fun N => P N {ω | ε N < |βt N ω - β|}) atTop (𝓝 0) ∧
      Tendsto (fun N => P N {ω | 2 < (1 + R N) ^ (2 * |βt N ω - β|)}) atTop (𝓝 0) ∧
      ε =o[atTop] fun N => pilotRate d (R N) := by
  obtain ⟨ε, hε0, hlog, h1, hP, ho⟩ := pilot_eps hd hR h
  have h2 : ∀ᶠ N in atTop, (1 + R N) ^ (2 * ε N) ≤ 2 :=
    h1.eventually (Iic_mem_nhds (by norm_num : (1 : ℝ) < 2))
  refine ⟨ε, hε0, hlog, h2, hP, tendsto_zero_of_eventually_le hP ?_, ho⟩
  filter_upwards [h2, hR.eventually_ge_atTop 0] with N hN hR0
  refine measure_mono fun ω hω => ?_
  simp only [Set.mem_ofPred_eq] at hω ⊢
  by_contra hle
  push Not at hle
  have : (1 + R N) ^ (2 * |βt N ω - β|) ≤ (1 + R N) ^ (2 * ε N) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  linarith

end Pilot

end Microergodic

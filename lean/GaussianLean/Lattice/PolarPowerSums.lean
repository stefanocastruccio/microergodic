import Mathlib
import GaussianLean.Lattice.ShellRiemannSums
import GaussianLean.Lattice.CriticalPowerSums

/-!
# Polar integrals over the unit ball and the power growth of `∑_{𝒦_N} |k|^{-s}`
(paper: Theorem `thm:clt`, the formula `D_{N,jj} ∼ ½‖ẽ_j‖²(L/2π)^d N^{d-2γ_j}/(d-2γ_j)`;
Theorem `thm:unknownbeta`, the description of `G_e` in `L²(S^{d-1} × (0,1), dσ ρ^{d-1}dρ)`)

* `setIntegral_closedBall_radial`: `∫_{|u| ≤ 1} g(|u|) du = d|B₁| ∫₀¹ ρ^{d-1} g(ρ) dρ` (no integrability needed:
  both sides are Bochner integrals, from Mathlib's `integral_fun_norm_addHaar`);
* `setIntegral_closedBall_rpow`: `∫_{|u| ≤ 1} |u|^{-s} = d|B₁|/(d-s)` for `s < d`;
-/

open MeasureTheory Filter Finset Metric Set
open scoped Real Topology

namespace GaussianLean

set_option linter.unusedSectionVars false

variable {d : ℕ}

/-- **Polar coordinates on the unit ball** for a radial integrand. -/
theorem setIntegral_closedBall_radial (hd : 0 < d) (g : ℝ → ℝ) :
    ∫ u in closedBall (0 : Freq d) 1, g ‖u‖ =
      d * volume.real (ball (0 : Freq d) 1) * ∫ x in (0 : ℝ)..1, x ^ (d - 1) * g x := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have h1 : (fun u : Freq d => (closedBall (0 : Freq d) 1).indicator (fun u => g ‖u‖) u) =
      fun u => (Iic (1 : ℝ)).indicator g ‖u‖ := by
    funext u
    by_cases hu : ‖u‖ ≤ 1
    · rw [indicator_of_mem (by simpa using hu), indicator_of_mem (by simpa using hu)]
    · rw [indicator_of_notMem (by simpa using hu), indicator_of_notMem (by simpa using hu)]
  rw [← integral_indicator measurableSet_closedBall, h1, integral_fun_norm_addHaar volume,
    finrank_euclideanSpace_fin, nsmul_eq_mul, smul_eq_mul, mul_assoc]
  congr 2
  have h2 : (fun y : ℝ => y ^ (d - 1) • (Iic (1 : ℝ)).indicator g y) =
      (Iic (1 : ℝ)).indicator fun y => y ^ (d - 1) * g y := by
    funext y
    by_cases hy : y ≤ 1
    · rw [indicator_of_mem (by simpa using hy), indicator_of_mem (by simpa using hy), smul_eq_mul]
    · rw [indicator_of_notMem (by simpa using hy), indicator_of_notMem (by simpa using hy), smul_zero]
  rw [h2, setIntegral_indicator measurableSet_Iic, Ioi_inter_Iic, intervalIntegral.integral_of_le zero_le_one]

/-- `∫_{|u| ≤ 1} |u|^{-s} = d|B₁|/(d-s)` for `s < d`. -/
theorem setIntegral_closedBall_rpow (hd : 0 < d) {s : ℝ} (hs : s < d) :
    ∫ u in closedBall (0 : Freq d) 1, ‖u‖ ^ (-s) = d * volume.real (ball (0 : Freq d) 1) / (d - s) := by
  rw [setIntegral_closedBall_radial hd (fun x => x ^ (-s))]
  have e : ∫ x in (0 : ℝ)..1, x ^ (d - 1) * x ^ (-s) = ∫ x in (0 : ℝ)..1, x ^ ((d : ℝ) - s - 1) := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards with x hx
    rw [uIoc_of_le zero_le_one] at hx
    have hx0 : 0 < x := hx.1
    rw [← Real.rpow_natCast, ← Real.rpow_add hx0, Nat.cast_sub (by omega)]
    ring_nf
  have hds : 0 < (d : ℝ) - s := by linarith
  rw [e, integral_rpow (Or.inl (by linarith)), sub_add_cancel, Real.one_rpow, Real.zero_rpow hds.ne']
  field_simp; ring

end GaussianLean

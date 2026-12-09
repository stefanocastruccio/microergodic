import Mathlib

/-!
# Power integrals over annuli and the rates of `gd-cor:rates`

For an additive Haar measure `μ` on a finite-dimensional space `E` of dimension `d` (Lebesgue measure on `ℝ^d`), with
`|S^{d-1}| = d |B₁|`:
* `integral_annulus_inv_dim`: `∫_{ρ ≤ |ω| < R} |ω|^{-d} dω = d|B₁| log(R/ρ)`;
* the limits that give the constants of (b) and (c).
-/

set_option linter.unusedSectionVars false

namespace GaussianLean

open MeasureTheory Metric Set Real Filter
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] [Nontrivial E] (μ : Measure E) [μ.IsAddHaarMeasure]

/-- The annulus `{ρ ≤ |ω| < R}`. -/
def annulus (ρ R : ℝ) : Set E := (fun x : E => ‖x‖) ⁻¹' Ico ρ R

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E] in
lemma measurableSet_annulus (ρ R : ℝ) : MeasurableSet (annulus ρ R : Set E) :=
  measurable_norm measurableSet_Ico

/-- Integral of a radial function over an annulus, in polar coordinates. -/
theorem integral_annulus_radial (g : ℝ → ℝ) {ρ R : ℝ} (hρ : 0 < ρ) :
    ∫ x in annulus ρ R, g ‖x‖ ∂μ =
      Module.finrank ℝ E * μ.real (ball (0 : E) 1) * ∫ y in Ico ρ R, y ^ (Module.finrank ℝ E - 1) * g y := by
  rw [← integral_indicator (measurableSet_annulus ρ R)]
  have h1 : (annulus ρ R : Set E).indicator (fun x => g ‖x‖) = fun x => (Ico ρ R).indicator g ‖x‖ := by
    funext x; exact (indicator_comp_right (fun x : E => ‖x‖) (g := g) (s := Ico ρ R)).symm ▸ rfl
  rw [h1, integral_fun_norm_addHaar μ]
  have h2 : (fun y : ℝ => y ^ (Module.finrank ℝ E - 1) • (Ico ρ R).indicator g y) =
      (Ico ρ R).indicator fun y => y ^ (Module.finrank ℝ E - 1) * g y := by
    funext y; by_cases hy : y ∈ Ico ρ R <;> simp [hy]
  have h3 : Ioi (0 : ℝ) ∩ Ico ρ R = Ico ρ R := inter_eq_right.2 fun y hy => lt_of_lt_of_le hρ hy.1
  rw [h2, setIntegral_indicator measurableSet_Ico, h3, nsmul_eq_mul, smul_eq_mul, mul_assoc]

/-- **Critical case** (`gd-cor:rates`(c)): `∫_{ρ ≤ |ω| < R} |ω|^{-d} = d|B₁| log(R/ρ)`. -/
theorem integral_annulus_inv_dim {ρ R : ℝ} (hρ : 0 < ρ) (hρR : ρ ≤ R) :
    ∫ x in annulus ρ R, ‖x‖ ^ (-(Module.finrank ℝ E : ℝ)) ∂μ =
      Module.finrank ℝ E * μ.real (ball (0 : E) 1) * log (R / ρ) := by
  set d := Module.finrank ℝ E
  have hd : 1 ≤ d := Module.finrank_pos
  rw [integral_annulus_radial μ (fun r => r ^ (-(d : ℝ))) hρ]
  congr 1
  rw [integral_Ico_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hρR]
  have hcongr : ∫ y in ρ..R, y ^ (d - 1) * y ^ (-(d : ℝ)) = ∫ y in ρ..R, y⁻¹ := by
    refine intervalIntegral.integral_congr fun y hy => ?_
    have hy0 : 0 < y := by
      rw [uIcc_of_le hρR] at hy; exact lt_of_lt_of_le hρ hy.1
    rw [← rpow_natCast, Nat.cast_sub hd, Nat.cast_one, ← rpow_add hy0, ← rpow_neg_one]; ring_nf
  rw [hcongr, integral_inv_of_pos hρ (lt_of_lt_of_le hρ hρR)]

end GaussianLean

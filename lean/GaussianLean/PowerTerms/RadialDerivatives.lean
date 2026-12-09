import Mathlib

/-!
# Power terms VI: first and second derivatives of radial functions
(auxiliary for Lemma `lem:power` of "matching bounds for two derivatives".)

For `e : ℝ → ℂ` with `e' = e₁`, `e₁' = e₂` on `(0, ∞)`, the radial function `E(y) = e(|y|)` satisfies, at `ξ ≠ 0`,
`‖DE(ξ)‖ ≤ |e₁(|ξ|)|` and `‖D²E(ξ)‖ ≤ |e₂(|ξ|)| + 2|e₁(|ξ|)|/|ξ|`.
We use `DE(y) = (e₁(|y|)/|y|) • ⟪y, ·⟫` and differentiate this product once more.
-/

open Real Filter Topology

noncomputable section

namespace GaussianLean

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Derivative of the norm off the origin: `D|y| = |y|⁻¹ ⟪y, ·⟫`. -/
theorem hasFDerivAt_norm' {y : V} (hy : y ≠ 0) :
    HasFDerivAt (fun x : V => ‖x‖) (‖y‖⁻¹ • innerSL ℝ y) y := by
  have hpos : 0 < ‖y‖ ^ 2 := by positivity
  have h := (hasDerivAt_sqrt hpos.ne').comp_hasFDerivAt y (hasStrictFDerivAt_norm_sq y).hasFDerivAt
  have e : (Real.sqrt ∘ fun x : V => ‖x‖ ^ 2) = fun x => ‖x‖ := by
    funext x; simp [Real.sqrt_sq (norm_nonneg x)]
  rw [e] at h
  convert h using 1
  have : ‖y‖ ≠ 0 := norm_ne_zero_iff.2 hy
  ext v
  simp [Real.sqrt_sq (norm_nonneg y)]
  field_simp

/-- The rank-one map `v ↦ ⟪y, v⟫` as a complex-valued real-linear map. -/
def innerC (y : V) : V →L[ℝ] ℂ := (ContinuousLinearMap.toSpanSingleton ℝ (1 : ℂ)).comp (innerSL ℝ y)

/-- `y ↦ innerC y` as a continuous linear map. -/
def innerCL : V →L[ℝ] (V →L[ℝ] ℂ) :=
  (ContinuousLinearMap.compL ℝ V ℝ ℂ (ContinuousLinearMap.toSpanSingleton ℝ (1 : ℂ))).comp (innerSL ℝ)

lemma norm_innerC_le (y : V) : ‖innerC y‖ ≤ ‖y‖ := by
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  rw [ContinuousLinearMap.norm_toSpanSingleton, norm_one, one_mul]
  exact (innerSL_apply_norm ℝ y).le

/-- First derivative of a radial function. -/
theorem hasFDerivAt_radial {e : ℝ → ℂ} {e1 : ℂ} {y : V} (hy : y ≠ 0) (he : HasDerivAt e e1 ‖y‖) :
    HasFDerivAt (fun x : V => e ‖x‖) (((‖y‖⁻¹ : ℝ) : ℂ) • e1 • innerC y) y := by
  have h := he.hasFDerivAt.comp y (hasFDerivAt_norm' hy)
  have hD : (((‖y‖⁻¹ : ℝ) : ℂ) • e1 • innerC y) =
      (ContinuousLinearMap.toSpanSingleton ℝ e1).comp (‖y‖⁻¹ • innerSL ℝ y) := by
    refine ContinuousLinearMap.ext fun v => ?_
    simp [innerC]
    left; ring
  rw [hD]; exact h

/-- **Radial derivative bounds.** -/
theorem radial_deriv_bounds {e e1 e2 : ℝ → ℂ} (h1 : ∀ r > 0, HasDerivAt e (e1 r) r)
    (h2 : ∀ r > 0, HasDerivAt e1 (e2 r) r) {ξ : V} (hξ : ξ ≠ 0) :
    ‖fderiv ℝ (fun y : V => e ‖y‖) ξ‖ ≤ ‖e1 ‖ξ‖‖ ∧
      ‖fderiv ℝ (fderiv ℝ (fun y : V => e ‖y‖)) ξ‖ ≤ ‖e2 ‖ξ‖‖ + 2 * ‖e1 ‖ξ‖‖ / ‖ξ‖ := by
  have hr : 0 < ‖ξ‖ := norm_pos_iff.2 hξ
  set h : V → ℂ := fun y => ((‖y‖⁻¹ : ℝ) : ℂ) * e1 ‖y‖ with hh
  set L : V → (V →L[ℝ] ℂ) := fun y => h y • innerC y with hL
  have hfd : ∀ y : V, y ≠ 0 → fderiv ℝ (fun x : V => e ‖x‖) y = L y := by
    intro y hy
    rw [(hasFDerivAt_radial hy (h1 _ (norm_pos_iff.2 hy))).fderiv, hL, hh, smul_smul]
  constructor
  · rw [hfd ξ hξ, hL, hh]
    simp only
    rw [norm_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_norm]
    calc ‖ξ‖⁻¹ * ‖e1 ‖ξ‖‖ * ‖innerC ξ‖ ≤ ‖ξ‖⁻¹ * ‖e1 ‖ξ‖‖ * ‖ξ‖ :=
          mul_le_mul_of_nonneg_left (norm_innerC_le ξ) (by positivity)
      _ = ‖e1 ‖ξ‖‖ := by field_simp
  · have hev : fderiv ℝ (fun x : V => e ‖x‖) =ᶠ[𝓝 ξ] L :=
      eventually_of_mem (isOpen_ne.mem_nhds hξ) fun y hy => hfd y hy
    rw [hev.fderiv_eq]
    have hk : HasDerivAt (fun r : ℝ => ((r⁻¹ : ℝ) : ℂ) * e1 r)
        (((-(‖ξ‖ ^ 2)⁻¹ : ℝ) : ℂ) * e1 ‖ξ‖ + ((‖ξ‖⁻¹ : ℝ) : ℂ) * e2 ‖ξ‖) ‖ξ‖ := by
      have hi : HasDerivAt (fun r : ℝ => ((r⁻¹ : ℝ) : ℂ)) (((-(‖ξ‖ ^ 2)⁻¹ : ℝ) : ℂ)) ‖ξ‖ :=
        (hasDerivAt_inv hr.ne').ofReal_comp
      exact hi.mul (h2 _ hr)
    have hhd := hk.hasFDerivAt.comp ξ (hasFDerivAt_norm' hξ)
    have hJ : HasFDerivAt (fun y : V => innerC y) innerCL ξ := innerCL.hasFDerivAt
    have hLd := (hhd : HasFDerivAt h _ ξ).smul hJ
    have hD : fderiv ℝ L ξ = _ := hLd.fderiv
    rw [hD]
    set c : ℂ := ((-(‖ξ‖ ^ 2)⁻¹ : ℝ) : ℂ) * e1 ‖ξ‖ + ((‖ξ‖⁻¹ : ℝ) : ℂ) * e2 ‖ξ‖
    have hDh : ‖(ContinuousLinearMap.toSpanSingleton ℝ c).comp (‖ξ‖⁻¹ • innerSL ℝ ξ)‖ ≤ ‖c‖ := by
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      rw [ContinuousLinearMap.norm_toSpanSingleton, norm_smul, norm_inv, norm_norm,
        innerSL_apply_norm, inv_mul_cancel₀ hr.ne', mul_one]
    have hc : ‖c‖ ≤ ‖e1 ‖ξ‖‖ / ‖ξ‖ ^ 2 + ‖e2 ‖ξ‖‖ / ‖ξ‖ := by
      refine (norm_add_le _ _).trans (le_of_eq ?_)
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_neg, abs_inv, abs_inv, abs_of_pos (by positivity), abs_norm]
      ring
    calc ‖h ξ • innerCL + ((ContinuousLinearMap.toSpanSingleton ℝ c).comp
          (‖ξ‖⁻¹ • innerSL ℝ ξ)).smulRight (innerC ξ)‖ ≤ ‖h ξ‖ * 1 + ‖c‖ * ‖ξ‖ := by
          refine (norm_add_le (E := V →L[ℝ] (V →L[ℝ] ℂ)) _ _).trans (add_le_add ?_ ?_)
          · rw [mul_one]
            refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun w => ?_
            change ‖h ξ • innerC w‖ ≤ ‖h ξ‖ * ‖w‖
            rw [norm_smul]; exact mul_le_mul_of_nonneg_left (norm_innerC_le w) (norm_nonneg _)
          · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
            rw [ContinuousLinearMap.smulRight_apply]
            refine (norm_smul_le _ _).trans ?_
            calc ‖((ContinuousLinearMap.toSpanSingleton ℝ c).comp (‖ξ‖⁻¹ • innerSL ℝ ξ)) w‖ * ‖innerC ξ‖
                ≤ (‖c‖ * ‖w‖) * ‖ξ‖ := mul_le_mul ((ContinuousLinearMap.le_opNorm _ _).trans
                  (mul_le_mul_of_nonneg_right hDh (norm_nonneg _))) (norm_innerC_le ξ)
                  (norm_nonneg _) (by positivity)
              _ = ‖c‖ * ‖ξ‖ * ‖w‖ := by ring
      _ ≤ ‖e1 ‖ξ‖‖ / ‖ξ‖ + (‖e1 ‖ξ‖‖ / ‖ξ‖ ^ 2 + ‖e2 ‖ξ‖‖ / ‖ξ‖) * ‖ξ‖ := by
          apply add_le_add
          · rw [hh]; simp only
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_norm, mul_one,
              div_eq_inv_mul]
          · exact mul_le_mul_of_nonneg_right hc (norm_nonneg _)
      _ = ‖e2 ‖ξ‖‖ + 2 * ‖e1 ‖ξ‖‖ / ‖ξ‖ := by field_simp; ring

end GaussianLean

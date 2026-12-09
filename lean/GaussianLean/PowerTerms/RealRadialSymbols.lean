import Mathlib

/-!
# Real radial functions: first and second derivative bounds (`MW`, non-vacuity of the Matérn model)

For `g : ℝ → ℝ` with `g' = g₁`, `g₁' = g₂` on `(0, ∞)`, the radial function `G(y) = g(|y|)` satisfies, at `ξ ≠ 0`,
`‖DG(ξ)‖ ≤ |g₁(|ξ|)|` and `‖D²G(ξ)‖ ≤ |g₂(|ξ|)| + 2|g₁(|ξ|)|/|ξ|` (real-valued version of
`GaussianLean.radial_deriv_bounds`). Consequence `mw_radial_symbol`: weighted symbol bounds
`|g_i(r)| ≤ C r^{-M-i} w(r)` (`r ≥ R₀ ≥ 1`) give `‖D^k G(ξ)‖ ≤ 3C|ξ|^{-M-k} w(|ξ|)` for `k ≤ 2`, `|ξ| ≥ R₀`,
for any function agreeing with `G` off the origin.
-/

open Real Filter Topology

noncomputable section

namespace GaussianLean

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem mw_hasFDerivAt_norm {y : V} (hy : y ≠ 0) :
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

theorem mw_radial_deriv_bounds {e e1 e2 : ℝ → ℝ} (h1 : ∀ r > 0, HasDerivAt e (e1 r) r)
    (h2 : ∀ r > 0, HasDerivAt e1 (e2 r) r) {ξ : V} (hξ : ξ ≠ 0) :
    ‖fderiv ℝ (fun y : V => e ‖y‖) ξ‖ ≤ |e1 ‖ξ‖| ∧
      ‖fderiv ℝ (fderiv ℝ (fun y : V => e ‖y‖)) ξ‖ ≤ |e2 ‖ξ‖| + 2 * |e1 ‖ξ‖| / ‖ξ‖ := by
  have hr : 0 < ‖ξ‖ := norm_pos_iff.2 hξ
  set h : V → ℝ := fun y => ‖y‖⁻¹ * e1 ‖y‖ with hh
  set L : V → (V →L[ℝ] ℝ) := fun y => h y • innerSL ℝ y with hL
  have hfd : ∀ y : V, y ≠ 0 → fderiv ℝ (fun x : V => e ‖x‖) y = L y := by
    intro y hy
    have := ((h1 _ (norm_pos_iff.2 hy)).hasFDerivAt.comp y (mw_hasFDerivAt_norm hy)).fderiv
    rw [show (fun x : V => e ‖x‖) = e ∘ fun x => ‖x‖ from rfl, this, hL, hh]
    ext v
    simp [ContinuousLinearMap.toSpanSingleton_apply]; ring
  constructor
  · rw [hfd ξ hξ, hL, hh]
    simp only
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_inv, abs_norm, innerSL_apply_norm]
    field_simp
    rfl
  · have hev : fderiv ℝ (fun x : V => e ‖x‖) =ᶠ[𝓝 ξ] L :=
      eventually_of_mem (isOpen_ne.mem_nhds hξ) fun y hy => hfd y hy
    rw [hev.fderiv_eq]
    have hk : HasDerivAt (fun r : ℝ => r⁻¹ * e1 r)
        (-(‖ξ‖ ^ 2)⁻¹ * e1 ‖ξ‖ + ‖ξ‖⁻¹ * e2 ‖ξ‖) ‖ξ‖ :=
      (hasDerivAt_inv hr.ne').mul (h2 _ hr)
    have hhd := hk.hasFDerivAt.comp ξ (mw_hasFDerivAt_norm hξ)
    have hJ : HasFDerivAt (fun y : V => innerSL ℝ y) (innerSL ℝ) ξ := (innerSL ℝ).hasFDerivAt
    have hLd := (hhd : HasFDerivAt h _ ξ).smul hJ
    have hD : fderiv ℝ L ξ = _ := hLd.fderiv
    rw [hD]
    set c : ℝ := -(‖ξ‖ ^ 2)⁻¹ * e1 ‖ξ‖ + ‖ξ‖⁻¹ * e2 ‖ξ‖
    have hDh : ‖(ContinuousLinearMap.toSpanSingleton ℝ c).comp (‖ξ‖⁻¹ • innerSL ℝ ξ)‖ ≤ |c| := by
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      rw [ContinuousLinearMap.norm_toSpanSingleton, norm_smul, norm_inv, norm_norm,
        innerSL_apply_norm, inv_mul_cancel₀ hr.ne', mul_one, Real.norm_eq_abs]
    have hc : |c| ≤ |e1 ‖ξ‖| / ‖ξ‖ ^ 2 + |e2 ‖ξ‖| / ‖ξ‖ := by
      refine (abs_add_le _ _).trans (le_of_eq ?_)
      rw [abs_mul, abs_mul, abs_neg, abs_inv, abs_inv, abs_of_pos (by positivity), abs_norm]
      ring
    have hIn : ‖(innerSL ℝ : V →L[ℝ] V →L[ℝ] ℝ)‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w => ?_
      rw [one_mul, innerSL_apply_norm]
    refine (norm_add_le (E := V →L[ℝ] V →L[ℝ] ℝ) _ _).trans (le_trans (add_le_add (b := |h ξ| * 1) (d := |c| * ‖ξ‖) ?_ ?_) ?_)
    · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
      change ‖h ξ • innerSL ℝ w‖ ≤ _
      rw [norm_smul, Real.norm_eq_abs, innerSL_apply_norm, mul_one]
    · refine (ContinuousLinearMap.norm_smulRight_apply _ _).le.trans ?_
      rw [innerSL_apply_norm]
      exact mul_le_mul_of_nonneg_right hDh (norm_nonneg _)
    calc |h ξ| * 1 + |c| * ‖ξ‖ ≤ |e1 ‖ξ‖| / ‖ξ‖ + (|e1 ‖ξ‖| / ‖ξ‖ ^ 2 + |e2 ‖ξ‖| / ‖ξ‖) * ‖ξ‖ := by
          apply add_le_add
          · rw [hh]; simp only
            rw [abs_mul, abs_inv, abs_norm, mul_one, div_eq_inv_mul]
          · exact mul_le_mul_of_nonneg_right hc (norm_nonneg _)
      _ = |e2 ‖ξ‖| + 2 * |e1 ‖ξ‖| / ‖ξ‖ := by field_simp; ring

/-- **Weighted symbol bounds for radial functions.** -/
theorem mw_radial_symbol {F : V → ℝ} {e e1 e2 w : ℝ → ℝ} (hF : ∀ y : V, y ≠ 0 → F y = e ‖y‖)
    (h1 : ∀ r > 0, HasDerivAt e (e1 r) r) (h2 : ∀ r > 0, HasDerivAt e1 (e2 r) r) {C M R₀ : ℝ}
    (hR : 1 ≤ R₀) (hw : ∀ r, R₀ ≤ r → 0 ≤ w r)
    (b0 : ∀ r : ℝ, R₀ ≤ r → |e r| ≤ C * r ^ (-M) * w r)
    (b1 : ∀ r : ℝ, R₀ ≤ r → |e1 r| ≤ C * r ^ (-M - 1) * w r)
    (b2 : ∀ r : ℝ, R₀ ≤ r → |e2 r| ≤ C * r ^ (-M - 2) * w r) :
    ∀ k : ℕ, k ≤ 2 → ∀ ξ : V, R₀ ≤ ‖ξ‖ →
      ‖iteratedFDeriv ℝ k F ξ‖ ≤ 3 * C * ‖ξ‖ ^ (-M - k) * w ‖ξ‖ := by
  intro k hk ξ hξ
  have hr : 0 < ‖ξ‖ := by linarith
  have hξ0 : ξ ≠ 0 := norm_pos_iff.1 hr
  have hEq : F =ᶠ[𝓝 ξ] fun y => e ‖y‖ :=
    eventually_of_mem (isOpen_ne.mem_nhds hξ0) fun y hy => hF y hy
  rw [(hEq.iteratedFDeriv ℝ k).eq_of_nhds]
  have hwξ := hw _ hξ
  have hC : 0 ≤ C * ‖ξ‖ ^ (-M) * w ‖ξ‖ := (abs_nonneg _).trans (b0 _ hξ)
  obtain ⟨d1, d2⟩ := mw_radial_deriv_bounds (V := V) h1 h2 hξ0
  have hp1 : ‖ξ‖ ^ (-M - 1) = ‖ξ‖ ^ (-M) * ‖ξ‖⁻¹ := by
    rw [Real.rpow_sub hr, Real.rpow_one, div_eq_mul_inv]
  have hp2 : ‖ξ‖ ^ (-M - 2) = ‖ξ‖ ^ (-M - 1) * ‖ξ‖⁻¹ := by
    rw [show -M - 2 = (-M - 1) - 1 by ring, Real.rpow_sub hr, Real.rpow_one, div_eq_mul_inv]
  have hC1 : 0 ≤ C * ‖ξ‖ ^ (-M - 1) * w ‖ξ‖ := (abs_nonneg _).trans (b1 _ hξ)
  interval_cases k
  · rw [norm_iteratedFDeriv_zero]
    have := b0 _ hξ
    norm_num
    nlinarith
  · rw [norm_iteratedFDeriv_one]
    have := b1 _ hξ
    norm_num
    nlinarith
  · rw [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one]
    refine d2.trans ?_
    have hdiv : 2 * |e1 ‖ξ‖| / ‖ξ‖ ≤ 2 * (C * ‖ξ‖ ^ (-M - 2) * w ‖ξ‖) := by
      rw [hp2, div_eq_mul_inv]
      have := b1 _ hξ
      have hi : 0 ≤ ‖ξ‖⁻¹ := by positivity
      nlinarith [mul_le_mul_of_nonneg_right this hi]
    have hC2 : 0 ≤ C * ‖ξ‖ ^ (-M - 2) * w ‖ξ‖ := (abs_nonneg _).trans (b2 _ hξ)
    norm_num
    linarith [b2 _ hξ]

end GaussianLean

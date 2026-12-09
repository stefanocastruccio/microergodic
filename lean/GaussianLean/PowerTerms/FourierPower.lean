import Mathlib
import GaussianLean.PowerTerms.EulerIdentity
import GaussianLean.PowerTerms.Constant
import GaussianLean.PowerTerms.RadialDerivatives

/-!
# Power terms VIII: Lemma `lem:power`
(paper: Lemma `lem:power`.)

Let `ζ ∈ C_c^∞(V)` be radial with `ζ = 1` near `0`, `d = dim V ≥ 1`, `s > -d`.

* `lem_power`: if `s ∉ {0,2,4,…}`, then for every `M` there is `C` with
  `‖D^k[(2π)^{-d} \widehat{ζ|·|^s}(ξ) - c_{d,s}|ξ|^{-d-s}]‖ ≤ C |ξ|^{-M}` for `|ξ| ≥ 1` and `k = 0, 1, 2`,
  where `c_{d,s} = 2^s Γ((d+s)/2)/(π^{d/2} Γ(-s/2))` (`cPow`) and `\widehat{g}(ξ) = ∫ e^{-iξ·x} g(x) dx` (`paperFT`).
* `lem_power_even`: if `s ∈ {0,2,4,…}`, every derivative of `\widehat{ζ|·|^s}` decays faster than any power.

Proof of the derivative bounds: `F` is radial, `F(ξ) = φ(|ξ|)`; the Euler identity gives
`(d+s)φ + rφ' = σ` and, differentiating, `(d+s)φ' + φ' + rφ'' = σ'` with `σ` rapidly decreasing; the error
`e(r) = φ(r) - A r^{-D}` therefore satisfies `r e' = σ - D e` and `r e'' = σ' - (D+1) e'`, so `e, e', e''` all decay
faster than any power, and `radial_deriv_bounds` transfers this to `V`.
-/

open Real MeasureTheory Complex Filter Topology Metric Set
open scoped ContDiff RealInnerProductSpace

set_option linter.unusedSectionVars false

noncomputable section

namespace GaussianLean

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- Generic transfer: decay of a radial profile and its two derivatives gives decay of the first two
derivatives of the radial function on `V`. -/
theorem radial_iteratedFDeriv_bound {e e1 e2 : ℝ → ℂ} (h1 : ∀ r > 0, HasDerivAt e (e1 r) r)
    (h2 : ∀ r > 0, HasDerivAt e1 (e2 r) r) {C M : ℝ}
    (b0 : ∀ r : ℝ, 1 ≤ r → ‖e r‖ ≤ C * r ^ (-M)) (b1 : ∀ r : ℝ, 1 ≤ r → ‖e1 r‖ ≤ C * r ^ (-M))
    (b2 : ∀ r : ℝ, 1 ≤ r → ‖e2 r‖ ≤ C * r ^ (-M)) :
    ∀ k : ℕ, k ≤ 2 → ∀ ξ : V, 1 ≤ ‖ξ‖ →
      ‖iteratedFDeriv ℝ k (fun y : V => e ‖y‖) ξ‖ ≤ 3 * C * ‖ξ‖ ^ (-M) := by
  intro k hk ξ hξ
  have hξ0 : ξ ≠ 0 := by rw [← norm_pos_iff]; linarith
  have hr : 0 < ‖ξ‖ := by linarith
  have hp : 0 ≤ ‖ξ‖ ^ (-M) := rpow_nonneg hr.le _
  have hC : 0 ≤ C := by
    have := (norm_nonneg _).trans (b0 _ hξ)
    by_contra h; push Not at h
    have : C * ‖ξ‖ ^ (-M) < 0 := mul_neg_of_neg_of_pos h (rpow_pos_of_pos hr _)
    linarith [(norm_nonneg _).trans (b0 _ hξ)]
  obtain ⟨d1, d2⟩ := radial_deriv_bounds (V := V) h1 h2 hξ0
  interval_cases k
  · rw [norm_iteratedFDeriv_zero]
    exact (b0 _ hξ).trans (by nlinarith)
  · rw [norm_iteratedFDeriv_one]
    exact d1.trans ((b1 _ hξ).trans (by nlinarith))
  · rw [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one]
    refine d2.trans ?_
    have hdiv : 2 * ‖e1 ‖ξ‖‖ / ‖ξ‖ ≤ 2 * ‖e1 ‖ξ‖‖ := div_le_self (by positivity) hξ
    linarith [b2 _ hξ, b1 _ hξ]

variable {ζ : V → ℝ} {s : ℝ}

lemma mul_rpow_sub_one {r : ℝ} (hr : 0 < r) (a : ℝ) : r * r ^ (a - 1) = r ^ a := by
  rw [rpow_sub_one hr.ne']; field_simp

/-- Bounds `‖g(r u)‖ ≤ C r^{-M}` on `r ≥ 1` from rapid decay. -/
lemma ray_bound {F : Type*} [NormedAddCommGroup F] {g : V → F} (hg : RapidDecay g) {M : ℝ} (hM : 0 ≤ M)
    {u : V} (hu : ‖u‖ = 1) : ∃ C, 0 ≤ C ∧ ∀ r : ℝ, 1 ≤ r → ‖g (r • u)‖ ≤ C * r ^ (-M) := by
  obtain ⟨C, hC0, hC⟩ := hg.le_rpow hM
  refine ⟨C, hC0, fun r hr => ?_⟩
  have hne : r • u ≠ 0 := smul_ne_zero (by linarith) (by rw [← norm_ne_zero_iff, hu]; norm_num)
  have := hC _ hne
  rwa [norm_smul, hu, mul_one, Real.norm_eq_abs, abs_of_pos (by linarith)] at this

/-- **Profile estimates.** With `u` a unit vector, `φ(r) = F(ru)`, the error profile
`e(r) = φ(r) - A r^{-D}` and its first two derivatives decay faster than any power on `r ≥ 1`. -/
theorem profile_bounds [Nontrivial V] (hζ : IsCutoff ζ) (hs : -dimR V < s) (M : ℝ) (hM : 0 ≤ M) :
    ∃ C, ∀ r : ℝ, 1 ≤ r →
      ‖powFT ζ s (r • fixedUnitVec V) - powConst ζ s * ((r ^ (-Dexp V s) : ℝ) : ℂ)‖ ≤ C * r ^ (-M) ∧
      ‖fderiv ℝ (powFT ζ s) (r • fixedUnitVec V) (fixedUnitVec V) +
          (Dexp V s : ℂ) * powConst ζ s * ((r ^ (-Dexp V s - 1) : ℝ) : ℂ)‖ ≤ C * r ^ (-M) ∧
      ‖fderiv ℝ (fderiv ℝ (powFT ζ s)) (r • fixedUnitVec V) (fixedUnitVec V) (fixedUnitVec V) -
          (Dexp V s : ℂ) * (Dexp V s + 1 : ℂ) * powConst ζ s * ((r ^ (-Dexp V s - 1 - 1) : ℝ) : ℂ)‖
        ≤ C * r ^ (-M) := by
  set u := fixedUnitVec V
  set F := powFT ζ s
  set S := eulerFT ζ s
  set A := powConst ζ s
  set D := Dexp V s
  have hD : 0 < D := by simp only [D, Dexp]; linarith
  have hu : ‖u‖ = 1 := norm_fixedUnitVec
  have hF : ContDiff ℝ ∞ F := contDiff_powFT hζ hs
  have hFd : Differentiable ℝ F := hF.differentiable (by simp)
  have hF2 : Differentiable ℝ (fderiv ℝ F) := (hF.fderiv_right (m := 1) (by simp)).differentiable (by simp)
  have hSs : ContDiff ℝ ∞ S := eulerFT_smooth hζ
  have hSd : Differentiable ℝ S := hSs.differentiable (by simp)
  -- profiles
  set φ : ℝ → ℂ := fun r => F (r • u)
  set φ1 : ℝ → ℂ := fun r => fderiv ℝ F (r • u) u
  set φ2 : ℝ → ℂ := fun r => fderiv ℝ (fderiv ℝ F) (r • u) u u
  set σ : ℝ → ℂ := fun r => S (r • u)
  set σ1 : ℝ → ℂ := fun r => fderiv ℝ S (r • u) u
  have hcurve : ∀ r : ℝ, HasDerivAt (fun r : ℝ => r • u) u r := fun r => by
    simpa using (hasDerivAt_id r).smul_const u
  have hφ : ∀ r, HasDerivAt φ (φ1 r) r := fun r => (hFd (r • u)).hasFDerivAt.comp_hasDerivAt r (hcurve r)
  have hσ : ∀ r, HasDerivAt σ (σ1 r) r := fun r => (hSd (r • u)).hasFDerivAt.comp_hasDerivAt r (hcurve r)
  have hφ1 : ∀ r, HasDerivAt φ1 (φ2 r) r := by
    intro r
    have hc := (hF2 (r • u)).hasFDerivAt.comp_hasDerivAt r (hcurve r)
    have := hc.clm_apply (hasDerivAt_const r u)
    simpa using this
  -- Euler on the ray
  have heul : ∀ r : ℝ, (D : ℂ) * φ r + (r : ℂ) * φ1 r = σ r := by
    intro r
    have h := powFT_euler hζ hs (r • u)
    rw [ContinuousLinearMap.map_smul, Complex.real_smul] at h
    exact h
  have heul' : ∀ r : ℝ, (D : ℂ) * φ1 r + (φ1 r + (r : ℂ) * φ2 r) = σ1 r := by
    intro r
    have h1 : HasDerivAt (fun r : ℝ => (D : ℂ) * φ r + (r : ℂ) * φ1 r)
        ((D : ℂ) * φ1 r + (1 * φ1 r + (r : ℂ) * φ2 r)) r :=
      ((hφ r).const_mul _).add (((hasDerivAt_id r).ofReal_comp).mul (hφ1 r))
    have h2 : (fun r : ℝ => (D : ℂ) * φ r + (r : ℂ) * φ1 r) = σ := funext heul
    rw [h2] at h1
    have := h1.unique (hσ r)
    rw [one_mul] at this; exact this
  -- error profiles
  set e : ℝ → ℂ := fun r => φ r - A * ((r ^ (-D) : ℝ) : ℂ)
  set e1 : ℝ → ℂ := fun r => φ1 r + (D : ℂ) * A * ((r ^ (-D - 1) : ℝ) : ℂ)
  set e2 : ℝ → ℂ := fun r => φ2 r - (D : ℂ) * (D + 1 : ℂ) * A * ((r ^ (-D - 1 - 1) : ℝ) : ℂ)
  have hid1 : ∀ r : ℝ, 0 < r → (r : ℂ) * e1 r = σ r - (D : ℂ) * e r := by
    intro r hr
    have h := heul r
    have hp : r * r ^ (-D - 1) = r ^ (-D) := mul_rpow_sub_one hr _
    simp only [e, e1]
    have hp' : (r : ℂ) * ((r ^ (-D - 1) : ℝ) : ℂ) = ((r ^ (-D) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, hp]
    linear_combination h + (D : ℂ) * A * hp'
  have hid2 : ∀ r : ℝ, 0 < r → (r : ℂ) * e2 r = σ1 r - ((D : ℂ) + 1) * e1 r := by
    intro r hr
    have h := heul' r
    have hp : r * r ^ (-D - 1 - 1) = r ^ (-D - 1) := mul_rpow_sub_one hr _
    simp only [e1, e2]
    have hp' : (r : ℂ) * ((r ^ (-D - 1 - 1) : ℝ) : ℂ) = ((r ^ (-D - 1) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, hp]
    linear_combination h - (D : ℂ) * (D + 1 : ℂ) * A * hp'
  -- decay inputs
  obtain ⟨C0, hC0⟩ := powFT_asymptotic hζ hs M
  obtain ⟨Cs, hCs0, hCs⟩ := ray_bound (g := iteratedFDeriv ℝ 0 S)
    (eulerFT_iteratedFDeriv_rapidDecay hζ 0) hM hu
  obtain ⟨Cs1, hCs10, hCs1⟩ := ray_bound (g := iteratedFDeriv ℝ 1 S)
    (eulerFT_iteratedFDeriv_rapidDecay hζ 1) hM hu
  have be : ∀ r : ℝ, 1 ≤ r → ‖e r‖ ≤ C0 * r ^ (-M) := by
    intro r hr
    have := hC0 (r • u) (by rw [norm_smul, hu, mul_one, Real.norm_eq_abs, abs_of_pos (by linarith)]; exact hr)
    rwa [norm_smul, hu, mul_one, Real.norm_eq_abs, abs_of_pos (by linarith)] at this
  have bσ : ∀ r : ℝ, 1 ≤ r → ‖σ r‖ ≤ Cs * r ^ (-M) := by
    intro r hr; have := hCs r hr; rwa [norm_iteratedFDeriv_zero] at this
  have bσ1 : ∀ r : ℝ, 1 ≤ r → ‖σ1 r‖ ≤ Cs1 * r ^ (-M) := by
    intro r hr
    have := hCs1 r hr
    rw [norm_iteratedFDeriv_one] at this
    calc ‖σ1 r‖ ≤ ‖fderiv ℝ S (r • u)‖ * ‖u‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ Cs1 * r ^ (-M) := by rw [hu, mul_one]; exact this
  have hC00 : 0 ≤ C0 := by
    have := (norm_nonneg _).trans (be 1 le_rfl); simpa using this
  set C1 := Cs + D * C0
  have be1 : ∀ r : ℝ, 1 ≤ r → ‖e1 r‖ ≤ C1 * r ^ (-M) := by
    intro r hr
    have hr0 : 0 < r := by linarith
    have hp : 0 ≤ r ^ (-M) := rpow_nonneg hr0.le _
    have h := hid1 r hr0
    have hn : r * ‖e1 r‖ ≤ Cs * r ^ (-M) + D * (C0 * r ^ (-M)) := by
      have := congrArg norm h
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0] at this
      rw [this]
      refine (norm_sub_le _ _).trans (add_le_add (bσ r hr) ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hD]
      exact mul_le_mul_of_nonneg_left (be r hr) hD.le
    have : ‖e1 r‖ ≤ r * ‖e1 r‖ := le_mul_of_one_le_left (norm_nonneg _) hr
    simp only [C1]; nlinarith
  set C2 := Cs1 + (D + 1) * C1
  have be2 : ∀ r : ℝ, 1 ≤ r → ‖e2 r‖ ≤ C2 * r ^ (-M) := by
    intro r hr
    have hr0 : 0 < r := by linarith
    have hp : 0 ≤ r ^ (-M) := rpow_nonneg hr0.le _
    have h := hid2 r hr0
    have hn : r * ‖e2 r‖ ≤ Cs1 * r ^ (-M) + (D + 1) * (C1 * r ^ (-M)) := by
      have := congrArg norm h
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0] at this
      rw [this]
      refine (norm_sub_le _ _).trans (add_le_add (bσ1 r hr) ?_)
      have hD1 : ‖(D : ℂ) + 1‖ = D + 1 := by
        rw [show (D : ℂ) + 1 = ((D + 1 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (by linarith)]
      rw [norm_mul, hD1]
      exact mul_le_mul_of_nonneg_left (be1 r hr) (by linarith)
    have : ‖e2 r‖ ≤ r * ‖e2 r‖ := le_mul_of_one_le_left (norm_nonneg _) hr
    simp only [C2]; nlinarith
  refine ⟨max C0 (max C1 C2), fun r hr => ⟨?_, ?_, ?_⟩⟩
  · exact (be r hr).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (rpow_nonneg (by linarith) _))
  · exact (be1 r hr).trans (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _))
      (rpow_nonneg (by linarith) _))
  · have := be2 r hr
    simp only [e2] at this
    refine this.trans (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _))
      (rpow_nonneg (by linarith) _))

/-- **Lemma `lem:power`** (non-even case). For `s > -d`, `s ∉ {0, 2, 4, …}` and every `M`, the function
`G(ξ) = (2π)^{-d} \widehat{ζ|·|^s}(ξ) - c_{d,s} |ξ|^{-d-s}` satisfies `‖D^k G(ξ)‖ ≤ C |ξ|^{-M}` on `|ξ| ≥ 1`
for `k = 0, 1, 2`. -/
theorem lem_power [Nontrivial V] (hζ : IsCutoff ζ) (hs : -dimR V < s) (hk : ∀ k : ℕ, s ≠ 2 * k)
    (M : ℝ) : ∃ C, ∀ k : ℕ, k ≤ 2 → ∀ ξ : V, 1 ≤ ‖ξ‖ →
      ‖iteratedFDeriv ℝ k (fun ξ : V => (((2 * π) ^ (-dimR V) : ℝ) : ℂ) * powFT ζ s ξ -
          (cPow (dimR V) s : ℂ) * ((‖ξ‖ ^ (-(dimR V + s)) : ℝ) : ℂ)) ξ‖ ≤ C * ‖ξ‖ ^ (-M) := by
  set M' := max M 0
  obtain ⟨C, hC⟩ := profile_bounds hζ hs M' (le_max_right _ _)
  set u := fixedUnitVec V
  set F := powFT ζ s
  set A := powConst ζ s
  set D := Dexp V s
  set κ : ℂ := (((2 * π) ^ (-dimR V) : ℝ) : ℂ)
  have hu : ‖u‖ = 1 := norm_fixedUnitVec
  have hF : ContDiff ℝ ∞ F := contDiff_powFT hζ hs
  have hFd : Differentiable ℝ F := hF.differentiable (by simp)
  have hF2 : Differentiable ℝ (fderiv ℝ F) := (hF.fderiv_right (m := 1) (by simp)).differentiable (by simp)
  have hcurve : ∀ r : ℝ, HasDerivAt (fun r : ℝ => r • u) u r := fun r => by
    simpa using (hasDerivAt_id r).smul_const u
  set φ : ℝ → ℂ := fun r => F (r • u)
  set φ1 : ℝ → ℂ := fun r => fderiv ℝ F (r • u) u
  set φ2 : ℝ → ℂ := fun r => fderiv ℝ (fderiv ℝ F) (r • u) u u
  have hφ : ∀ r, HasDerivAt φ (φ1 r) r := fun r => (hFd (r • u)).hasFDerivAt.comp_hasDerivAt r (hcurve r)
  have hφ1 : ∀ r, HasDerivAt φ1 (φ2 r) r := by
    intro r
    have hc := (hF2 (r • u)).hasFDerivAt.comp_hasDerivAt r (hcurve r)
    simpa using hc.clm_apply (hasDerivAt_const r u)
  set e : ℝ → ℂ := fun r => κ * (φ r - A * ((r ^ (-D) : ℝ) : ℂ))
  set e1 : ℝ → ℂ := fun r => κ * (φ1 r + (D : ℂ) * A * ((r ^ (-D - 1) : ℝ) : ℂ))
  set e2 : ℝ → ℂ := fun r => κ * (φ2 r - (D : ℂ) * (D + 1 : ℂ) * A * ((r ^ (-D - 1 - 1) : ℝ) : ℂ))
  have h1 : ∀ r > 0, HasDerivAt e (e1 r) r := by
    intro r hr
    have hp := (hasDerivAt_rpow_const (x := r) (p := -D) (Or.inl hr.ne')).ofReal_comp
    convert ((hφ r).sub (hp.const_mul A)).const_mul κ using 1
    simp only [e1]; push_cast; ring
  have h2 : ∀ r > 0, HasDerivAt e1 (e2 r) r := by
    intro r hr
    have hp := (hasDerivAt_rpow_const (x := r) (p := -D - 1) (Or.inl hr.ne')).ofReal_comp
    convert ((hφ1 r).add (hp.const_mul ((D : ℂ) * A))).const_mul κ using 1
    simp only [e2]; push_cast; ring
  have hκ : ‖κ‖ = (2 * π) ^ (-dimR V) := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have hpow : ∀ r : ℝ, 1 ≤ r → r ^ (-M') ≤ r ^ (-M) := fun r hr =>
    rpow_le_rpow_of_exponent_le hr (by simp [M'])
  have hb : ∀ (g : ℝ → ℂ) (g0 : ℝ → ℂ), (∀ r : ℝ, 1 ≤ r → ‖g0 r‖ ≤ max C 0 * r ^ (-M')) →
      (∀ r, g r = κ * g0 r) → ∀ r : ℝ, 1 ≤ r → ‖g r‖ ≤ ‖κ‖ * max C 0 * r ^ (-M) := by
    intro g g0 hg0 hg r hr
    rw [hg, norm_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left ((hg0 r hr).trans (mul_le_mul_of_nonneg_left (hpow r hr)
      (le_max_right _ _))) (norm_nonneg _)
  have hCm : ∀ r : ℝ, 1 ≤ r → ∀ x : ℝ, x ≤ C * r ^ (-M') → x ≤ max C 0 * r ^ (-M') := fun r hr x hx =>
    hx.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (rpow_nonneg (by linarith) _))
  have b0 := hb e _ (fun r hr => hCm r hr _ (hC r hr).1) (fun r => rfl)
  have b1 := hb e1 _ (fun r hr => hCm r hr _ (hC r hr).2.1) (fun r => rfl)
  have b2 := hb e2 _ (fun r hr => hCm r hr _ (hC r hr).2.2) (fun r => rfl)
  -- identify the function
  have hA : κ * A = (cPow (dimR V) s : ℂ) := by
    have := powConst_eq hζ hs hk
    simp only [A, κ, this, ← Complex.ofReal_mul, ← mul_assoc, ← rpow_add (by positivity : (0:ℝ) < 2 * π)]
    simp
  have hG : (fun ξ : V => κ * powFT ζ s ξ - (cPow (dimR V) s : ℂ) * ((‖ξ‖ ^ (-(dimR V + s)) : ℝ) : ℂ)) =
      fun y => e ‖y‖ := by
    funext ξ
    have hrad : powFT ζ s ξ = φ ‖ξ‖ :=
      powFT_radial hζ s (by rw [norm_smul, hu, mul_one, Real.norm_eq_abs, abs_norm])
    simp only [e, hrad, ← hA]
    ring
  refine ⟨3 * (‖κ‖ * max C 0), fun k hk ξ hξ => ?_⟩
  rw [hG]
  exact radial_iteratedFDeriv_bound h1 h2 b0 b1 b2 k hk ξ hξ

/-- **Lemma `lem:power`** (even case). For `s ∈ {0, 2, 4, …}`, `ζ|·|^s` is `C_c^∞`, so every derivative of its
transform decays faster than any power. -/
theorem lem_power_even {ζ : V → ℝ} (hζ : IsCutoff ζ) (m : ℕ) (k : ℕ) :
    RapidDecay (iteratedFDeriv ℝ k (powFT ζ (2 * m))) := by
  have e : powMul ζ (2 * m) = fun x => ((ζ x * (‖x‖ ^ 2) ^ m : ℝ) : ℂ) := by
    funext x
    simp only [powMul]
    rw [← pow_mul, ← rpow_natCast]; push_cast; rfl
  have hsm : ContDiff ℝ ∞ (powMul ζ (2 * m)) := by
    rw [e]
    exact Complex.ofRealCLM.contDiff.comp (hζ.smooth.mul (contDiff_norm_sq ℝ |>.pow m))
  exact paperFT_iteratedFDeriv_rapidDecay hsm (hasCompactSupport_powMul hζ.compact _) k

end GaussianLean

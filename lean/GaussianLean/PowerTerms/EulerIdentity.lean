import Mathlib
import GaussianLean.PowerTerms.HomogeneousLimit
import GaussianLean.PowerTerms.GaussianTests

/-!
# Power terms VII: smoothness of `F` and the Euler identity
(auxiliary for Lemma `lem:power` of derivative bounds.)

* `contDiff_powFT`: `F = paperFT(ζ|·|^s)` is `C^∞` (compact support, so all moments are finite).
* `powFT_euler`: `(d+s) F(ξ) + DF(ξ)ξ = S(ξ)`, where `S = paperFT(-(Dζ(x)x)|x|^s)` is the transform of a `C_c^∞`
  function (`Dζ = 0` near `0`). It is the `λ`-derivative at `λ = 1` of the scaling identity
  `paperFT(ζ(·/λ)|·|^s)(ξ) = λ^{d+s} F(λξ)`, computed on the left by differentiation under the integral sign.
-/

open Real MeasureTheory Complex Filter Topology Metric Set
open scoped ContDiff RealInnerProductSpace FourierTransform

set_option linter.unusedSectionVars false

noncomputable section

namespace GaussianLean

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

variable {ζ : V → ℝ} {s : ℝ}

/-- **Smoothness of `F`.** -/
theorem contDiff_powFT [Nontrivial V] (hζ : IsCutoff ζ) (hs : -dimR V < s) :
    ContDiff ℝ ∞ (powFT ζ s) := by
  obtain ⟨B, hB⟩ := hζ.bounded
  obtain ⟨R, hR0, hR⟩ := hζ.support_ball
  have hmom : ∀ n : ℕ, Integrable (fun v : V => ‖v‖ ^ n * ‖powMul ζ s v‖) := by
    intro n
    have h := integrable_powMul (g := fun v : V => ‖v‖ ^ n * ζ v)
      ((measurable_norm.pow_const n).mul hζ.smooth.continuous.measurable) hs (B := R ^ n * |B|) (R := R)
      (fun x => by
        by_cases hx : ‖x‖ < R
        · rw [abs_mul, abs_of_nonneg (by positivity)]
          exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hx.le n) ((hB x).trans (le_abs_self B))
            (abs_nonneg _) (by positivity)
        · rw [hR x (not_lt.1 hx), mul_zero, abs_zero]; positivity)
      (fun x hx => by simp [hR x hx])
    refine h.norm.congr (Eventually.of_forall fun v => ?_)
    simp only [powMul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_pow, abs_norm]
    rw [abs_of_nonneg (rpow_nonneg (norm_nonneg v) s)]; ring
  have hF : ContDiff ℝ ∞ (𝓕 (powMul ζ s)) := Real.contDiff_fourier (N := ⊤) fun n _ => hmom n
  have e : powFT ζ s = fun ξ => 𝓕 (powMul ζ s) ((2 * π)⁻¹ • ξ) := funext fun ξ => paperFT_eq_fourier _ ξ
  rw [e]
  exact hF.comp (contDiff_const_smul _)

/-- The Euler cutoff `-(Dζ(x) x)`. -/
def eulerCut (ζ : V → ℝ) (x : V) : ℝ := -(fderiv ℝ ζ x x)

lemma IsCutoff.fderiv_eq_zero_of_lt {ζ : V → ℝ} (hζ : IsCutoff ζ) {r : ℝ}
    (h1 : ∀ x : V, ‖x‖ < r → ζ x = 1) {x : V} (hx : ‖x‖ < r) : fderiv ℝ ζ x = 0 := by
  have : ζ =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
    filter_upwards [isOpen_lt continuous_norm continuous_const |>.mem_nhds hx] with y hy using h1 y hy
  rw [this.fderiv_eq]; simp

lemma IsCutoff.fderiv_eq_zero_of_gt {ζ : V → ℝ} {R : ℝ} (hR : ∀ x : V, R ≤ ‖x‖ → ζ x = 0) {x : V}
    (hx : R < ‖x‖) : fderiv ℝ ζ x = 0 := by
  have : ζ =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
    filter_upwards [isOpen_lt continuous_const continuous_norm |>.mem_nhds hx] with y hy using
      hR y (le_of_lt hy)
  rw [this.fderiv_eq]; simp

lemma IsCutoff.eulerCut_smooth (hζ : IsCutoff ζ) : ContDiff ℝ ∞ (eulerCut ζ) := by
  unfold eulerCut
  have h1 : ContDiff ℝ ∞ (fderiv ℝ ζ) := hζ.smooth.fderiv_right (by simp)
  exact (h1.clm_apply contDiff_id).neg

lemma IsCutoff.eulerCut_compact (hζ : IsCutoff ζ) : HasCompactSupport (eulerCut ζ) := by
  apply hζ.compact.fderiv (𝕜 := ℝ) |>.mono
  intro x hx h
  apply hx
  simp [eulerCut, h]

lemma IsCutoff.eulerCut_vanish (hζ : IsCutoff ζ) : ∃ ε > 0, ∀ x : V, ‖x‖ < ε → eulerCut ζ x = 0 := by
  obtain ⟨r, hr, h1⟩ := hζ.one_near
  exact ⟨r, hr, fun x hx => by simp [eulerCut, hζ.fderiv_eq_zero_of_lt h1 hx]⟩

/-- `S = paperFT(-(Dζ(x)x)|x|^s)`. -/
def eulerFT (ζ : V → ℝ) (s : ℝ) : V → ℂ := paperFT (powMul (eulerCut ζ) s)

lemma eulerFT_smooth (hζ : IsCutoff ζ) : ContDiff ℝ ∞ (eulerFT ζ s) := by
  obtain ⟨ε, hε, h⟩ := hζ.eulerCut_vanish
  exact contDiff_paperFT (contDiff_powMul_of_vanish hζ.eulerCut_smooth hε h s)
    (hasCompactSupport_powMul hζ.eulerCut_compact s)

lemma eulerFT_iteratedFDeriv_rapidDecay (hζ : IsCutoff ζ) (k : ℕ) :
    RapidDecay (iteratedFDeriv ℝ k (eulerFT ζ s)) := by
  obtain ⟨ε, hε, h⟩ := hζ.eulerCut_vanish
  exact paperFT_iteratedFDeriv_rapidDecay (contDiff_powMul_of_vanish hζ.eulerCut_smooth hε h s)
    (hasCompactSupport_powMul hζ.eulerCut_compact s) k

/-- **Euler identity.** `(d+s) F(ξ) + DF(ξ) ξ = S(ξ)`. -/
theorem powFT_euler [Nontrivial V] (hζ : IsCutoff ζ) (hs : -dimR V < s) (ξ : V) :
    (Dexp V s : ℂ) * powFT ζ s ξ + fderiv ℝ (powFT ζ s) ξ ξ = eulerFT ζ s ξ := by
  obtain ⟨R, hR0, hR⟩ := hζ.support_ball
  obtain ⟨B1, hB1⟩ := (hζ.smooth.continuous_fderiv (by simp)).bounded_above_of_compact_support
    (hζ.compact.fderiv (𝕜 := ℝ))
  set Fl : ℝ → V → ℂ := fun l x => cexp (-(⟪x, ξ⟫ : ℂ) * I) * ((ζ (l⁻¹ • x) * ‖x‖ ^ s : ℝ) : ℂ)
  set Fl' : ℝ → V → ℂ := fun l x =>
    cexp (-(⟪x, ξ⟫ : ℂ) * I) * ((fderiv ℝ ζ (l⁻¹ • x) ((-(l ^ 2)⁻¹) • x) * ‖x‖ ^ s : ℝ) : ℂ)
  have hball : ∀ l ∈ ball (1 : ℝ) (1 / 2), 1 / 2 < l ∧ l < 3 / 2 := by
    intro l hl
    rw [mem_ball, Real.dist_eq, abs_lt] at hl
    constructor <;> linarith
  -- the bound
  have hC0 : 0 ≤ 8 * max B1 0 * R :=
    mul_nonneg (mul_nonneg (by norm_num) (le_max_right _ _)) hR0.le
  set g : V → ℝ := (ball (0 : V) (2 * R)).indicator (fun _ => 8 * max B1 0 * R)
  have hgint : Integrable (fun x => ‖powMul g s x‖) := by
    refine (integrable_powMul (measurable_const.indicator measurableSet_ball) hs (B := 8 * max B1 0 * R) (R := 2 * R)
      (fun x => ?_) (fun x hx => ?_)).norm
    · simp only [g, indicator]
      split_ifs
      · rw [abs_of_nonneg hC0]
      · rw [abs_zero]; exact hC0
    · simp only [g, indicator, mem_ball, dist_zero_right]
      rw [if_neg (by linarith : ¬ ‖x‖ < 2 * R)]
  have hbound : ∀ x : V, ∀ l ∈ ball (1 : ℝ) (1 / 2), ‖Fl' l x‖ ≤ ‖powMul g s x‖ := by
    intro x l hl
    obtain ⟨hl1, hl2⟩ := hball l hl
    have hlpos : 0 < l := by linarith
    simp only [Fl', powMul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    rw [show ‖cexp (-(⟪x, ξ⟫ : ℂ) * I)‖ = 1 by rw [Complex.norm_exp]; simp, one_mul,
      abs_of_nonneg (rpow_nonneg (norm_nonneg x) s)]
    apply mul_le_mul_of_nonneg_right _ (rpow_nonneg (norm_nonneg x) s)
    by_cases hx : ‖x‖ < 2 * R
    · have hgx : g x = 8 * max B1 0 * R := by
        simp [g, indicator, mem_ball, dist_zero_right, hx]
      rw [hgx, abs_of_nonneg hC0]
      calc |fderiv ℝ ζ (l⁻¹ • x) ((-(l ^ 2)⁻¹) • x)| ≤ ‖fderiv ℝ ζ (l⁻¹ • x)‖ * ‖(-(l ^ 2)⁻¹) • x‖ := by
            rw [← Real.norm_eq_abs]; exact ContinuousLinearMap.le_opNorm _ _
        _ ≤ max B1 0 * (4 * (2 * R)) := by
            apply mul_le_mul ((hB1 _).trans (le_max_left _ _)) _ (norm_nonneg _) (le_max_right _ _)
            rw [norm_smul, norm_neg, norm_inv, Real.norm_eq_abs, abs_of_pos (by positivity)]
            have : (l ^ 2)⁻¹ ≤ 4 := by
              rw [inv_le_comm₀ (by positivity) (by norm_num)]; nlinarith
            exact mul_le_mul this hx.le (norm_nonneg _) (by norm_num)
        _ = 8 * max B1 0 * R := by ring
    · have hfz : fderiv ℝ ζ (l⁻¹ • x) = 0 := by
        apply IsCutoff.fderiv_eq_zero_of_gt hR
        rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hlpos, ← div_eq_inv_mul,
          lt_div_iff₀ hlpos]
        rw [not_lt] at hx; nlinarith
      rw [hfz]; simp
  have hderiv : ∀ x : V, ∀ l ∈ ball (1 : ℝ) (1 / 2), HasDerivAt (fun l => Fl l x) (Fl' l x) l := by
    intro x l hl
    have hl0 : l ≠ 0 := by have := (hball l hl).1; intro h; rw [h] at this; norm_num at this
    have h1 : HasDerivAt (fun l : ℝ => l⁻¹ • x) ((-(l ^ 2)⁻¹) • x) l := (hasDerivAt_inv hl0).smul_const x
    have h2 := ((hζ.smooth.differentiable (by simp)) (l⁻¹ • x)).hasFDerivAt.comp_hasDerivAt l h1
    have h3 := ((h2.mul_const (‖x‖ ^ s)).ofReal_comp).const_mul (cexp (-(⟪x, ξ⟫ : ℂ) * I))
    exact h3
  have hmeasF : ∀ l : ℝ, 0 < l → AEStronglyMeasurable (Fl l) volume := fun l hl =>
    (integrable_expmul ((hζ.dilate hl).integrable hs) ξ).1
  have hint1 : Integrable (Fl 1) := by
    have := integrable_expmul ((hζ.dilate one_pos).integrable hs) ξ
    exact this
  have hmeasF' : AEStronglyMeasurable (Fl' 1) volume := by
    have hc : Continuous fun x : V => fderiv ℝ ζ ((1 : ℝ)⁻¹ • x) ((-((1 : ℝ) ^ 2)⁻¹) • x) :=
      ((hζ.smooth.continuous_fderiv (by simp)).comp (continuous_const_smul _)).clm_apply
        (continuous_const_smul _)
    exact ((by fun_prop : Continuous fun x : V => cexp (-(⟪x, ξ⟫ : ℂ) * I)).measurable.mul
      (Complex.measurable_ofReal.comp (hc.measurable.mul (measurable_norm.pow_const s)))).aestronglyMeasurable
  have hmain := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (x₀ := (1 : ℝ))
    (F := Fl) (F' := Fl') (bound := fun x => ‖powMul g s x‖) (ball_mem_nhds 1 (by norm_num))
    (eventually_of_mem (Ioi_mem_nhds one_pos) fun l hl => hmeasF l hl) hint1 hmeasF'
    (Eventually.of_forall fun x l hl => hbound x l hl) hgint
    (Eventually.of_forall fun x l hl => hderiv x l hl)
  -- the other computation
  have hFd : Differentiable ℝ (powFT ζ s) := (contDiff_powFT hζ hs).differentiable (by simp)
  have hother : HasDerivAt (fun l : ℝ => ((l ^ Dexp V s : ℝ) : ℂ) * powFT ζ s (l • ξ))
      ((Dexp V s : ℂ) * powFT ζ s ξ + fderiv ℝ (powFT ζ s) ξ ξ) 1 := by
    have h1 : HasDerivAt (fun l : ℝ => ((l ^ Dexp V s : ℝ) : ℂ)) ((Dexp V s * 1 ^ (Dexp V s - 1) : ℝ) : ℂ) 1 :=
      (hasDerivAt_rpow_const (Or.inl one_ne_zero)).ofReal_comp
    have h2 : HasDerivAt (fun l : ℝ => powFT ζ s (l • ξ)) (fderiv ℝ (powFT ζ s) ((1 : ℝ) • ξ) ξ) 1 := by
      have := (hFd ((1 : ℝ) • ξ)).hasFDerivAt.comp_hasDerivAt (1 : ℝ) ((hasDerivAt_id (1 : ℝ)).smul_const ξ)
      simpa [Function.comp_def] using this
    convert h1.mul h2 using 1
    simp
  have heq : (fun l => ∫ x, Fl l x) =ᶠ[𝓝 1] fun l : ℝ => ((l ^ Dexp V s : ℝ) : ℂ) * powFT ζ s (l • ξ) := by
    filter_upwards [Ioi_mem_nhds one_pos] with l (hl : 0 < l)
    rw [← powFT_dil ζ s hl ξ]; rfl
  have huniq := (hmain.2.congr_of_eventuallyEq heq.symm).unique hother
  rw [← huniq, eulerFT, paperFT]
  congr 1; funext x
  simp [Fl', powMul, eulerCut]

end GaussianLean

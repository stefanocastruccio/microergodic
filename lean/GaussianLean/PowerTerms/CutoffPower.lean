import Mathlib
import GaussianLean.Fourier.FourierDecay

/-!
# Power terms I: the cut-off power `ζ |x|^s` and its Fourier transform
(paper: Lemma `lem:power`.)

Setting: `V` a finite-dimensional real inner product space of dimension `d ≥ 1`, `ζ : V → ℝ` a smooth compactly
supported radial cutoff with `ζ = 1` near `0` (`IsCutoff ζ`), and `s > -d`. We study
`F(ξ) = paperFT (ζ |·|^s)(ξ) = ∫ e^{-i ξ·x} ζ(x) |x|^s dx`.

This file: integrability, the scaling identity `F_{ζ(·/λ)}(ξ) = λ^{d+s} F(λ ξ)`, smoothness of `(ζ(·/λ) - ζ)|x|^s`, and
hence rapid decay of `λ^{d+s} F(λ·) - F` together with all its derivatives; radiality of `F`.
-/

open Real MeasureTheory Complex Filter Topology Metric
open scoped ContDiff RealInnerProductSpace

set_option linter.unusedSectionVars false

noncomputable section

namespace GaussianLean

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- A smooth compactly supported radial cutoff, equal to `1` near the origin. -/
structure IsCutoff (ζ : V → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ ζ
  compact : HasCompactSupport ζ
  one_near : ∃ r > 0, ∀ x : V, ‖x‖ < r → ζ x = 1
  radial : ∀ x y : V, ‖x‖ = ‖y‖ → ζ x = ζ y

/-- The dimension `d = dim V` as a real number. -/
abbrev dimR (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] : ℝ := (Module.finrank ℝ V : ℝ)

/-- `x ↦ g(x) |x|^s` as a complex function. -/
def powMul (g : V → ℝ) (s : ℝ) (x : V) : ℂ := ((g x * ‖x‖ ^ s : ℝ) : ℂ)

/-- The transform `F(ξ) = ∫ e^{-iξ·x} ζ(x)|x|^s dx`. -/
def powFT (ζ : V → ℝ) (s : ℝ) : V → ℂ := paperFT (powMul ζ s)

/-- The dilated cutoff `ζ(x/λ)`. -/
def dil (ζ : V → ℝ) (lam : ℝ) (x : V) : ℝ := ζ (lam⁻¹ • x)

lemma measurable_powMul {g : V → ℝ} (hg : Measurable g) (s : ℝ) : Measurable (powMul g s) := by
  unfold powMul
  exact Complex.measurable_ofReal.comp (hg.mul (measurable_norm.pow_const s))

/-- **Integrability.** A measurable `g` bounded by `B` and vanishing outside `ball 0 R` gives an integrable
`g |x|^s` when `s > -d`. -/
theorem integrable_powMul [Nontrivial V] {g : V → ℝ} (hg : Measurable g) {s B R : ℝ}
    (hs : -dimR V < s) (hB : ∀ x, |g x| ≤ B) (hR : ∀ x, R ≤ ‖x‖ → g x = 0) :
    Integrable (powMul g s) := by
  have hd : 1 ≤ Module.finrank ℝ V := Module.finrank_pos
  have hon : IntegrableOn (powMul g s) (ball 0 R) volume := by
    refine integrableOn_ball_of_norm_le_rpow (μ := volume) hd (C := B) (α := -s) (by linarith) ?_
      (measurable_powMul hg s).aestronglyMeasurable
    refine Filter.Eventually.of_forall fun x => ?_
    simp only [powMul, Complex.norm_real, Real.norm_eq_abs, abs_mul, neg_neg]
    rw [abs_of_nonneg (rpow_nonneg (norm_nonneg x) s)]
    exact mul_le_mul_of_nonneg_right (hB x) (rpow_nonneg (norm_nonneg x) s)
  refine (integrableOn_iff_integrable_of_support_subset ?_).1 hon
  intro x hx
  by_contra h
  apply hx
  simp only [mem_ball, dist_zero_right, not_lt] at h
  simp [powMul, hR x h]

lemma IsCutoff.bounded {ζ : V → ℝ} (hζ : IsCutoff ζ) : ∃ B, ∀ x, |ζ x| ≤ B := by
  obtain ⟨B, hB⟩ := hζ.smooth.continuous.bounded_above_of_compact_support hζ.compact
  exact ⟨B, fun x => by simpa [Real.norm_eq_abs] using hB x⟩

lemma IsCutoff.support_ball {ζ : V → ℝ} (hζ : IsCutoff ζ) : ∃ R > 0, ∀ x, R ≤ ‖x‖ → ζ x = 0 := by
  obtain ⟨R, hR⟩ := hζ.compact.isBounded.subset_ball (0 : V)
  refine ⟨max R 1, by positivity, fun x hx => ?_⟩
  by_contra h
  have : x ∈ ball (0 : V) R := hR (subset_tsupport _ h)
  simp only [mem_ball, dist_zero_right] at this
  linarith [le_max_left R 1]

theorem IsCutoff.integrable [Nontrivial V] {ζ : V → ℝ} (hζ : IsCutoff ζ) {s : ℝ} (hs : -dimR V < s) :
    Integrable (powMul ζ s) := by
  obtain ⟨B, hB⟩ := hζ.bounded
  obtain ⟨R, -, hR⟩ := hζ.support_ball
  exact integrable_powMul hζ.smooth.continuous.measurable hs hB hR

/-- Change of variables `x = λ y`: `∫ h = λ^d ∫ h(λ ·)` for `λ > 0`. -/
lemma integral_eq_smul_comp {h : V → ℂ} {lam : ℝ} (hl : 0 < lam) :
    ∫ x, h x = ((lam ^ Module.finrank ℝ V : ℝ) : ℂ) * ∫ y, h (lam • y) := by
  rw [Measure.integral_comp_smul_of_nonneg volume h lam (hR := hl.le), Complex.real_smul, ← mul_assoc,
    ← Complex.ofReal_mul, mul_inv_cancel₀ (by positivity), Complex.ofReal_one, one_mul]

/-- **Scaling identity.** `paperFT (ζ(·/λ) |·|^s)(ξ) = λ^{d+s} F(λ ξ)`. -/
theorem powFT_dil (ζ : V → ℝ) (s : ℝ) {lam : ℝ} (hl : 0 < lam) (ξ : V) :
    paperFT (powMul (dil ζ lam) s) ξ = ((lam ^ (dimR V + s) : ℝ) : ℂ) * powFT ζ s (lam • ξ) := by
  rw [paperFT, integral_eq_smul_comp hl, powFT, paperFT, rpow_add hl, rpow_natCast,
    Complex.ofReal_mul, mul_assoc]
  congr 1
  rw [← integral_const_mul]
  congr 1; funext y
  simp only [powMul, dil, smul_smul, inv_mul_cancel₀ hl.ne', one_smul, norm_smul, Real.norm_eq_abs,
    abs_of_pos hl, mul_rpow hl.le (norm_nonneg y), inner_smul_left, inner_smul_right,
    conj_trivial]
  push_cast
  ring_nf

/-- The paper transform is additive on integrable functions. -/
lemma paperFT_sub {g h : V → ℂ} (hg : Integrable g) (hh : Integrable h) (ξ : V) :
    paperFT (g - h) ξ = paperFT g ξ - paperFT h ξ := by
  unfold paperFT
  rw [← integral_sub]
  · congr 1; funext t; simp [mul_sub]
  · exact (hg.bdd_mul (c := 1) (by fun_prop) (Eventually.of_forall fun t => by
      rw [Complex.norm_exp]; simp))
  · exact (hh.bdd_mul (c := 1) (by fun_prop) (Eventually.of_forall fun t => by
      rw [Complex.norm_exp]; simp))

/-! ### Smoothness away from the origin -/

/-- If `g` is smooth, compactly supported and vanishes near `0`, then `g |x|^s` is `C_c^∞`. -/
theorem contDiff_powMul_of_vanish {g : V → ℝ} (hg : ContDiff ℝ ∞ g) {ε : ℝ} (hε : 0 < ε)
    (h0 : ∀ x : V, ‖x‖ < ε → g x = 0) (s : ℝ) : ContDiff ℝ ∞ (powMul g s) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x = 0
  · subst hx
    refine contDiffAt_const (c := (0 : ℂ)).congr_of_eventuallyEq ?_
    filter_upwards [ball_mem_nhds (0 : V) hε] with y hy
    simp only [mem_ball, dist_zero_right] at hy
    simp [powMul, h0 y hy]
  · have hn : ContDiffAt ℝ ∞ (fun y : V => ‖y‖ ^ s) x :=
      (contDiffAt_norm ℝ hx).rpow_const_of_ne (norm_ne_zero_iff.2 hx)
    exact Complex.ofRealCLM.contDiff.contDiffAt.comp x (hg.contDiffAt.mul hn)

lemma hasCompactSupport_powMul {g : V → ℝ} (hg : HasCompactSupport g) (s : ℝ) :
    HasCompactSupport (powMul g s) := by
  apply hg.mono'
  intro x hx
  apply subset_tsupport
  intro h
  apply hx
  simp [powMul, h]

/-- The dilated cutoff is again a cutoff. -/
theorem IsCutoff.dilate {ζ : V → ℝ} (hζ : IsCutoff ζ) {lam : ℝ} (hl : 0 < lam) : IsCutoff (dil ζ lam) where
  smooth := hζ.smooth.comp (contDiff_const_smul _)
  compact := by
    have := hζ.compact.comp_homeomorph (Homeomorph.smulOfNeZero lam⁻¹ (inv_ne_zero hl.ne') : V ≃ₜ V)
    exact this
  one_near := by
    obtain ⟨r, hr, h⟩ := hζ.one_near
    refine ⟨lam * r, by positivity, fun x hx => h _ ?_⟩
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hl, inv_mul_lt_iff₀ hl]
    exact hx
  radial := fun x y hxy => hζ.radial _ _ (by simp [norm_smul, hxy])

/-- `dil ζ λ - ζ` vanishes near the origin. -/
lemma IsCutoff.dil_sub_vanish {ζ : V → ℝ} (hζ : IsCutoff ζ) {lam : ℝ} (hl : 0 < lam) :
    ∃ ε > 0, ∀ x : V, ‖x‖ < ε → (dil ζ lam - ζ) x = 0 := by
  obtain ⟨r, hr, h⟩ := hζ.one_near
  obtain ⟨r', hr', h'⟩ := (hζ.dilate hl).one_near
  refine ⟨min r r', lt_min hr hr', fun x hx => ?_⟩
  simp only [Pi.sub_apply, h x (lt_of_lt_of_le hx (min_le_left _ _)),
    h' x (lt_of_lt_of_le hx (min_le_right _ _)), sub_self]

lemma powMul_sub (g h : V → ℝ) (s : ℝ) : powMul (g - h) s = powMul g s - powMul h s := by
  funext x; simp [powMul, sub_mul]

/-- The scaling defect `R_λ(ξ) = λ^{d+s} F(λξ) - F(ξ)`. -/
def scaleDefect (ζ : V → ℝ) (s lam : ℝ) (ξ : V) : ℂ :=
  ((lam ^ (dimR V + s) : ℝ) : ℂ) * powFT ζ s (lam • ξ) - powFT ζ s ξ

/-- The scaling defect is the transform of the `C_c^∞` function `(ζ(·/λ) - ζ)|x|^s`. -/
theorem scaleDefect_eq [Nontrivial V] {ζ : V → ℝ} (hζ : IsCutoff ζ) {s : ℝ} (hs : -dimR V < s) {lam : ℝ}
    (hl : 0 < lam) : scaleDefect ζ s lam = paperFT (powMul (dil ζ lam - ζ) s) := by
  funext ξ
  rw [powMul_sub, paperFT_sub ((hζ.dilate hl).integrable hs) (hζ.integrable hs), powFT_dil ζ s hl,
    scaleDefect, powFT]

lemma IsCutoff.dil_sub_smooth {ζ : V → ℝ} (hζ : IsCutoff ζ) {lam : ℝ} (hl : 0 < lam) (s : ℝ) :
    ContDiff ℝ ∞ (powMul (dil ζ lam - ζ) s) := by
  obtain ⟨ε, hε, h⟩ := hζ.dil_sub_vanish hl
  exact contDiff_powMul_of_vanish ((hζ.dilate hl).smooth.sub hζ.smooth) hε h s

lemma IsCutoff.dil_sub_compact {ζ : V → ℝ} (hζ : IsCutoff ζ) {lam : ℝ} (hl : 0 < lam) (s : ℝ) :
    HasCompactSupport (powMul (dil ζ lam - ζ) s) :=
  hasCompactSupport_powMul ((hζ.dilate hl).compact.sub hζ.compact) s

theorem scaleDefect_rapidDecay [Nontrivial V] {ζ : V → ℝ} (hζ : IsCutoff ζ) {s : ℝ}
    (hs : -dimR V < s) {lam : ℝ} (hl : 0 < lam) : RapidDecay (scaleDefect ζ s lam) := by
  rw [scaleDefect_eq hζ hs hl]
  exact paperFT_rapidDecay (hζ.dil_sub_smooth hl s) (hζ.dil_sub_compact hl s)

/-! ### Radiality -/

/-- The paper transform of a radial function is radial. -/
theorem paperFT_radial {g : V → ℂ} (hg : ∀ x y : V, ‖x‖ = ‖y‖ → g x = g y) {ξ ξ' : V}
    (h : ‖ξ‖ = ‖ξ'‖) : paperFT g ξ = paperFT g ξ' := by
  set Q : V ≃ₗᵢ[ℝ] V := Submodule.reflection (ℝ ∙ (ξ - ξ'))ᗮ
  have hQ : Q ξ = ξ' := Submodule.reflection_sub h
  rw [← hQ, paperFT, paperFT]
  symm
  rw [← (Q.measurePreserving).integral_comp Q.toHomeomorph.measurableEmbedding]
  congr 1; funext t
  rw [LinearIsometryEquiv.inner_map_map,
    hg (Q t) t (Q.norm_map t)]

theorem powFT_radial {ζ : V → ℝ} (hζ : IsCutoff ζ) (s : ℝ) {ξ ξ' : V} (h : ‖ξ‖ = ‖ξ'‖) :
    powFT ζ s ξ = powFT ζ s ξ' :=
  paperFT_radial (fun x y hxy => by simp [powMul, hζ.radial x y hxy, hxy]) h

/-- `‖F(ξ)‖ ≤ ‖ζ|·|^s‖_{L¹}`. -/
lemma norm_paperFT_le (g : V → ℂ) (ξ : V) : ‖paperFT g ξ‖ ≤ ∫ x, ‖g x‖ := by
  unfold paperFT
  refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  congr 1; funext x
  rw [norm_mul, Complex.norm_exp]
  simp

end GaussianLean

import Mathlib
import GaussianLean.Moments.ArconesLogCov
import GaussianLean.Moments.LogSquare

/-!
# Arcones' inequality for a nearly circular Gaussian pair, in normalized form
(paper: proof of Lemma `lem:pilot`, "Stochastic part")

For a centered jointly Gaussian pair `(X, Y)` (`GaussPair ν`) with `v₁ = E|X|²`, `Π₁₁ = EX²`, `Σ₁₂ = E X conj Y`,
`Π₁₂ = E XY` (and `v₂`, `Π₂₂`):

* `GaussPair.integral_re_sq`: `E Re(aX)² = (|a|²v₁ + Re(a²Π₁₁))/2 ≥ |a|²(v₁ - |Π₁₁|)/2`;
* `GaussPair.integral_re_mul_re`: `E Re(aX)Re(bY) = (Re(abΠ₁₂) + Re(a b̄ Σ₁₂))/2`, so `|·| ≤ |a||b|(|Σ₁₂| + |Π₁₂|)/2`;
* `GaussPair.abs_cov_log_le_of_small`: if `v_i - |Π_ii| ≥ θv_i` and `(|Σ₁₂| + |Π₁₂|)² ≤ θ²v₁v₂/4`, then
  `|Cov(log|X|², log|Y|²)| ≤ (8/θ²)(|Σ₁₂| + |Π₁₂|)²/(v₁v₂)` (from `abs_cov_log_le`);
* `GaussPair.variance_log_le`: `Var(log|X|²) ≤ 2 log(θ/2)² + 2c_L + 4` (`c_L = E log(Z²)²`, `Z ~ N(0,1)`), uniformly;
* `abs_cov_le_half_add`: `|Cov(F, G)| ≤ (Var F + Var G)/2`.
-/

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology ComplexConjugate

namespace GaussianLean

set_option linter.unusedSectionVars false

/-- `|Cov(F, G)| ≤ (Var F + Var G)/2`. -/
lemma abs_cov_le_half_add {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {F G : Ω → ℝ} (hF : MemLp F 2 P) (hG : MemLp G 2 P) :
    |cov[F, G; P]| ≤ (Var[F; P] + Var[G; P]) / 2 := by
  rw [variance_eq_integral hF.aestronglyMeasurable.aemeasurable,
    variance_eq_integral hG.aestronglyMeasurable.aemeasurable, covariance]
  have i1 : Integrable (fun ω => (F ω - P[F]) ^ 2) P := (hF.sub (memLp_const _)).integrable_sq
  have i2 : Integrable (fun ω => (G ω - P[G]) ^ 2) P := (hG.sub (memLp_const _)).integrable_sq
  calc |∫ ω, (F ω - P[F]) * (G ω - P[G]) ∂P| ≤ ∫ ω, |(F ω - P[F]) * (G ω - P[G])| ∂P :=
        abs_integral_le_integral_abs
    _ ≤ ∫ ω, ((F ω - P[F]) ^ 2 + (G ω - P[G]) ^ 2) / 2 ∂P := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _)
          ((i1.add i2).div_const 2) (Eventually.of_forall fun ω => ?_)
        simp only
        rw [abs_mul]
        nlinarith [sq_nonneg (|F ω - P[F]| - |G ω - P[G]|), sq_abs (F ω - P[F]), sq_abs (G ω - P[G])]
    _ = _ := by rw [integral_div, integral_add i1 i2]

/-- `c_L = E log(Z²)²`, `Z ~ N(0,1)`. -/
noncomputable def logSqConst : ℝ := ∫ x, Real.log (x ^ 2) ^ 2 ∂(gaussianReal 0 1)

section Pair

variable {ν : Measure (ℂ × ℂ)} [IsProbabilityMeasure ν]

lemma normSq_eq (x : ℂ) : ‖x‖ ^ 2 = x.re ^ 2 + x.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]; ring

lemma integrable_re_C {g : ℂ × ℂ → ℂ} (hg : Integrable g ν) : Integrable (fun z => (g z).re) ν := hg.re

lemma integral_re_C {g : ℂ × ℂ → ℂ} (hg : Integrable g ν) : ∫ z, (g z).re ∂ν = (∫ z, g z ∂ν).re :=
  integral_re hg

namespace GaussPair

variable (H : GaussPair ν)
include H

lemma hasGaussianLaw_linP (a b : ℂ) : HasGaussianLaw (linP a b) ν := by
  have : IsGaussian (ν.map (linP a b)) := by rw [H.law a b]; infer_instance
  exact IsGaussian.hasGaussianLaw (continuous_linP a b).measurable.aemeasurable

lemma hasGaussianLaw_re1 : HasGaussianLaw (fun z : ℂ × ℂ => z.1.re) ν := by
  have := H.hasGaussianLaw_linP 1 0
  convert this using 1; funext z; simp [linP]

lemma hasGaussianLaw_im1 : HasGaussianLaw (fun z : ℂ × ℂ => z.1.im) ν := by
  have := H.hasGaussianLaw_linP (-Complex.I) 0
  convert this using 1; funext z; simp [linP]

lemma hasGaussianLaw_re2 : HasGaussianLaw (fun z : ℂ × ℂ => z.2.re) ν := by
  have := H.hasGaussianLaw_linP 0 1
  convert this using 1; funext z; simp [linP]

lemma hasGaussianLaw_im2 : HasGaussianLaw (fun z : ℂ × ℂ => z.2.im) ν := by
  have := H.hasGaussianLaw_linP 0 (-Complex.I)
  convert this using 1; funext z; simp [linP]

lemma memLp_log1 : MemLp (fun z : ℂ × ℂ => Real.log (‖z.1‖ ^ 2)) 2 ν := by
  have := memLp_log_sq_add_sq H.hasGaussianLaw_re1 H.hasGaussianLaw_im1
  have e : (fun z : ℂ × ℂ => Real.log (‖z.1‖ ^ 2)) = fun z => Real.log (z.1.re ^ 2 + z.1.im ^ 2) := by
    funext z; rw [normSq_eq]
  rw [e]; exact this

lemma memLp_log2 : MemLp (fun z : ℂ × ℂ => Real.log (‖z.2‖ ^ 2)) 2 ν := by
  have := memLp_log_sq_add_sq H.hasGaussianLaw_re2 H.hasGaussianLaw_im2
  have e : (fun z : ℂ × ℂ => Real.log (‖z.2‖ ^ 2)) = fun z => Real.log (z.2.re ^ 2 + z.2.im ^ 2) := by
    funext z; rw [normSq_eq]
  rw [e]; exact this

/-- A coordinate with positive variance has no atom at `0`. -/
lemma ae_linP_ne_zero (a b : ℂ) (hv : 0 < ∫ z, linP a b z ^ 2 ∂ν) : ∀ᵐ z ∂ν, linP a b z ≠ 0 := by
  have hm : Measurable (linP a b) := (continuous_linP a b).measurable
  have hne : (∫ z, linP a b z ^ 2 ∂ν).toNNReal ≠ 0 := by
    intro h; rw [Real.toNNReal_eq_zero] at h; linarith
  have h0 : (gaussianReal 0 (∫ z, linP a b z ^ 2 ∂ν).toNNReal) {(0 : ℝ)} = 0 :=
    gaussianReal_absolutelyContinuous 0 hne (by simp)
  rw [← H.law a b, Measure.map_apply hm (measurableSet_singleton 0)] at h0
  rw [ae_iff]
  simpa [Set.preimage, not_not] using h0

lemma ae_fst_ne_zero (hv : 0 < ∫ z, (z.1.re) ^ 2 ∂ν) : ∀ᵐ z ∂ν, z.1 ≠ 0 := by
  have := H.ae_linP_ne_zero 1 0 (by simpa [linP] using hv)
  filter_upwards [this] with z hz h
  simp [linP, h] at hz

lemma ae_snd_ne_zero (hv : 0 < ∫ z, (z.2.re) ^ 2 ∂ν) : ∀ᵐ z ∂ν, z.2 ≠ 0 := by
  have := H.ae_linP_ne_zero 0 1 (by simpa [linP] using hv)
  filter_upwards [this] with z hz h
  simp [linP, h] at hz

lemma integrable_mul_self1 : Integrable (fun z : ℂ × ℂ => z.1 * z.1) ν :=
  H.int1.ofReal.mono' (by fun_prop) (Eventually.of_forall fun z => by simp [sq])

lemma integrable_mul_self2 : Integrable (fun z : ℂ × ℂ => z.2 * z.2) ν :=
  H.int2.ofReal.mono' (by fun_prop) (Eventually.of_forall fun z => by simp [sq])

lemma integrable_mul12 : Integrable (fun z : ℂ × ℂ => z.1 * z.2) ν :=
  ((H.int1.add H.int2).div_const 2).mono' (by fun_prop) (Eventually.of_forall fun z => by
    rw [norm_mul]
    simp only [Pi.add_apply]
    nlinarith [sq_nonneg (‖z.1‖ - ‖z.2‖)])

lemma integrable_mul_conj12 : Integrable (fun z : ℂ × ℂ => z.1 * conj z.2) ν :=
  ((H.int1.add H.int2).div_const 2).mono' (by fun_prop) (Eventually.of_forall fun z => by
    rw [norm_mul, Complex.norm_conj]
    simp only [Pi.add_apply]
    nlinarith [sq_nonneg (‖z.1‖ - ‖z.2‖)])

/-- `E Re(aX)² = (|a|²v₁ + Re(a²Π₁₁))/2`. -/
lemma integral_re_sq (a : ℂ) : ∫ z, (a * z.1).re ^ 2 ∂ν =
    (‖a‖ ^ 2 * ∫ z, ‖z.1‖ ^ 2 ∂ν + (a ^ 2 * ∫ z, z.1 * z.1 ∂ν).re) / 2 := by
  have e : ∀ z : ℂ × ℂ, (a * z.1).re ^ 2 = (‖a‖ ^ 2 * ‖z.1‖ ^ 2 + (a ^ 2 * (z.1 * z.1)).re) / 2 := by
    intro z
    rw [show ‖a‖ ^ 2 * ‖z.1‖ ^ 2 = ‖a * z.1‖ ^ 2 by rw [norm_mul, mul_pow], normSq_eq]
    simp only [Complex.mul_re, Complex.mul_im, sq]; ring
  simp_rw [e]
  rw [integral_div, integral_add (H.int1.const_mul _) (integrable_re_C (H.integrable_mul_self1.const_mul (a ^ 2))),
    integral_const_mul, integral_re_C (H.integrable_mul_self1.const_mul _), integral_const_mul]

lemma integral_re_sq' (b : ℂ) : ∫ z, (b * z.2).re ^ 2 ∂ν =
    (‖b‖ ^ 2 * ∫ z, ‖z.2‖ ^ 2 ∂ν + (b ^ 2 * ∫ z, z.2 * z.2 ∂ν).re) / 2 := by
  have e : ∀ z : ℂ × ℂ, (b * z.2).re ^ 2 = (‖b‖ ^ 2 * ‖z.2‖ ^ 2 + (b ^ 2 * (z.2 * z.2)).re) / 2 := by
    intro z
    rw [show ‖b‖ ^ 2 * ‖z.2‖ ^ 2 = ‖b * z.2‖ ^ 2 by rw [norm_mul, mul_pow], normSq_eq]
    simp only [Complex.mul_re, Complex.mul_im, sq]; ring
  simp_rw [e]
  rw [integral_div, integral_add (H.int2.const_mul _) (integrable_re_C (H.integrable_mul_self2.const_mul (b ^ 2))),
    integral_const_mul, integral_re_C (H.integrable_mul_self2.const_mul _), integral_const_mul]

/-- `E Re(aX)Re(bY) = (Re(abΠ₁₂) + Re(a b̄ Σ₁₂))/2`. -/
lemma integral_re_mul_re (a b : ℂ) : ∫ z, (a * z.1).re * (b * z.2).re ∂ν =
    ((a * b * ∫ z, z.1 * z.2 ∂ν).re + (a * conj b * ∫ z, z.1 * conj z.2 ∂ν).re) / 2 := by
  have e : ∀ z : ℂ × ℂ, (a * z.1).re * (b * z.2).re =
      ((a * b * (z.1 * z.2)).re + (a * conj b * (z.1 * conj z.2)).re) / 2 := by
    intro z
    simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring
  simp_rw [e]
  have i1 := H.integrable_mul12.const_mul (a * b)
  have i2 := H.integrable_mul_conj12.const_mul (a * conj b)
  rw [integral_div, integral_add (integrable_re_C i1) (integrable_re_C i2), integral_re_C i1, integral_re_C i2, integral_const_mul,
    integral_const_mul]

lemma lower_re_sq (a : ℂ) : ‖a‖ ^ 2 * (∫ z, ‖z.1‖ ^ 2 ∂ν - ‖∫ z, z.1 * z.1 ∂ν‖) / 2 ≤
    ∫ z, (a * z.1).re ^ 2 ∂ν := by
  rw [H.integral_re_sq]
  have h := Complex.abs_re_le_norm (a ^ 2 * ∫ z, z.1 * z.1 ∂ν)
  rw [norm_mul, norm_pow] at h
  have := neg_abs_le (a ^ 2 * ∫ z, z.1 * z.1 ∂ν).re
  nlinarith

lemma lower_re_sq' (b : ℂ) : ‖b‖ ^ 2 * (∫ z, ‖z.2‖ ^ 2 ∂ν - ‖∫ z, z.2 * z.2 ∂ν‖) / 2 ≤
    ∫ z, (b * z.2).re ^ 2 ∂ν := by
  rw [H.integral_re_sq']
  have h := Complex.abs_re_le_norm (b ^ 2 * ∫ z, z.2 * z.2 ∂ν)
  rw [norm_mul, norm_pow] at h
  have := neg_abs_le (b ^ 2 * ∫ z, z.2 * z.2 ∂ν).re
  nlinarith

lemma abs_re_mul_re_le (a b : ℂ) : |∫ z, (a * z.1).re * (b * z.2).re ∂ν| ≤
    (‖∫ z, z.1 * conj z.2 ∂ν‖ + ‖∫ z, z.1 * z.2 ∂ν‖) / 2 * ‖a‖ * ‖b‖ := by
  rw [H.integral_re_mul_re]
  have h1 := Complex.abs_re_le_norm (a * b * ∫ z, z.1 * z.2 ∂ν)
  have h2 := Complex.abs_re_le_norm (a * conj b * ∫ z, z.1 * conj z.2 ∂ν)
  rw [norm_mul, norm_mul] at h1 h2
  rw [Complex.norm_conj] at h2
  rw [abs_div, abs_two, div_le_iff₀ two_pos]
  calc |(a * b * ∫ z, z.1 * z.2 ∂ν).re + (a * conj b * ∫ z, z.1 * conj z.2 ∂ν).re|
      ≤ |(a * b * ∫ z, z.1 * z.2 ∂ν).re| + |(a * conj b * ∫ z, z.1 * conj z.2 ∂ν).re| := abs_add_le _ _
    _ ≤ _ := by nlinarith

/-- **Arcones' inequality, normalized form, small-correlation case.** -/
theorem abs_cov_log_le_of_small {θ : ℝ} (hθ : 0 < θ)
    (hv₁ : 0 < ∫ z, ‖z.1‖ ^ 2 ∂ν) (hv₂ : 0 < ∫ z, ‖z.2‖ ^ 2 ∂ν)
    (h₁ : θ * ∫ z, ‖z.1‖ ^ 2 ∂ν ≤ ∫ z, ‖z.1‖ ^ 2 ∂ν - ‖∫ z, z.1 * z.1 ∂ν‖)
    (h₂ : θ * ∫ z, ‖z.2‖ ^ 2 ∂ν ≤ ∫ z, ‖z.2‖ ^ 2 ∂ν - ‖∫ z, z.2 * z.2 ∂ν‖)
    (hs : (‖∫ z, z.1 * conj z.2 ∂ν‖ + ‖∫ z, z.1 * z.2 ∂ν‖) ^ 2 ≤
      θ ^ 2 * (∫ z, ‖z.1‖ ^ 2 ∂ν) * (∫ z, ‖z.2‖ ^ 2 ∂ν) / 4) :
    |cov[fun z : ℂ × ℂ => Real.log (‖z.1‖ ^ 2), fun z => Real.log (‖z.2‖ ^ 2); ν]| ≤
      8 / θ ^ 2 * ((‖∫ z, z.1 * conj z.2 ∂ν‖ + ‖∫ z, z.1 * z.2 ∂ν‖) ^ 2 /
        ((∫ z, ‖z.1‖ ^ 2 ∂ν) * ∫ z, ‖z.2‖ ^ 2 ∂ν)) := by
  set v₁ := ∫ z, ‖z.1‖ ^ 2 ∂ν
  set v₂ := ∫ z, ‖z.2‖ ^ 2 ∂ν
  set ρ := ‖∫ z, z.1 * conj z.2 ∂ν‖ + ‖∫ z, z.1 * z.2 ∂ν‖
  have hρ : 0 ≤ ρ := by positivity
  have hl₁ : 0 < θ * v₁ / 2 := by positivity
  have hl₂ : 0 < θ * v₂ / 2 := by positivity
  have hV : ∀ a : ℂ, θ * v₁ / 2 * ‖a‖ ^ 2 ≤ ∫ z, (a * z.1).re ^ 2 ∂ν := fun a =>
    le_trans (by nlinarith [sq_nonneg ‖a‖]) (H.lower_re_sq a)
  have hW : ∀ b : ℂ, θ * v₂ / 2 * ‖b‖ ^ 2 ≤ ∫ z, (b * z.2).re ^ 2 ∂ν := fun b =>
    le_trans (by nlinarith [sq_nonneg ‖b‖]) (H.lower_re_sq' b)
  have hre1 : 0 < ∫ z, (z.1.re) ^ 2 ∂ν := by
    have := hV 1; simp at this; linarith
  have hre2 : 0 < ∫ z, (z.2.re) ^ 2 ∂ν := by
    have := hW 1; simp at this; linarith
  have h4 : 4 * (ρ / 2) ^ 2 ≤ θ * v₁ / 2 * (θ * v₂ / 2) := by nlinarith
  have := H.abs_cov_log_le (H.ae_fst_ne_zero hre1) (H.ae_snd_ne_zero hre2) H.memLp_log1 H.memLp_log2 hl₁ hl₂
    (by positivity) h4 hV hW (fun a b => H.abs_re_mul_re_le a b)
  refine this.trans (le_of_eq ?_)
  field_simp

/-- **Uniform variance bound**: `Var(log|X|²) ≤ 2 log(θ/2)² + 2c_L + 4` when `v₁ - |Π₁₁| ≥ θv₁`. -/
theorem variance_log_le {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hv₁ : 0 < ∫ z, ‖z.1‖ ^ 2 ∂ν)
    (h₁ : θ * ∫ z, ‖z.1‖ ^ 2 ∂ν ≤ ∫ z, ‖z.1‖ ^ 2 ∂ν - ‖∫ z, z.1 * z.1 ∂ν‖) :
    Var[fun z : ℂ × ℂ => Real.log (‖z.1‖ ^ 2); ν] ≤ 2 * Real.log (θ / 2) ^ 2 + 2 * logSqConst + 4 := by
  set v₁ := ∫ z, ‖z.1‖ ^ 2 ∂ν
  set s₁ := ∫ z, (z.1.re) ^ 2 ∂ν
  have hs₁ : θ * v₁ / 2 ≤ s₁ := by
    have := H.lower_re_sq 1; simp at this; simp only [s₁]; nlinarith
  have hs₁' : s₁ ≤ v₁ := integral_mono (by simpa using H.integrable_re_sq 1) H.int1
    (fun z => by rw [normSq_eq]; nlinarith [sq_nonneg z.1.im])
  have hs0 : 0 < s₁ := lt_of_lt_of_le (by positivity) hs₁
  -- the law of `Re X`
  have hU := H.law 1 0
  have hlin : linP 1 0 = fun z : ℂ × ℂ => z.1.re := by funext z; simp [linP]
  have hsq : ∫ z, linP 1 0 z ^ 2 ∂ν = s₁ := by rw [hlin]
  rw [hsq, hlin] at hU
  -- `N(0, s₁) = law of √s₁ Z`
  have hscale : (gaussianReal 0 1).map (fun y => Real.sqrt s₁ * y) = gaussianReal 0 s₁.toNNReal := by
    rw [gaussianReal_map_const_mul]
    congr 1
    · ring
    · ext; simp [Real.sq_sqrt hs0.le, hs0.le]
  have hmU : Measurable fun z : ℂ × ℂ => z.1.re := by fun_prop
  have transfer : ∀ g : ℝ → ℝ, Measurable g →
      ∫ z, g z.1.re ∂ν = ∫ y, g (Real.sqrt s₁ * y) ∂(gaussianReal 0 1) := by
    intro g hg
    rw [← integral_map (μ := ν) hmU.aemeasurable hg.aestronglyMeasurable, hU, ← hscale,
      integral_map (by fun_prop) hg.aestronglyMeasurable]
  -- `log Q`, `Q = |X|²/v₁`
  set Lg : ℂ × ℂ → ℝ := fun z => Real.log (‖z.1‖ ^ 2) - Real.log v₁
  have hLg : MemLp Lg 2 ν := H.memLp_log1.sub (memLp_const _)
  have hvar : Var[fun z : ℂ × ℂ => Real.log (‖z.1‖ ^ 2); ν] ≤ ∫ z, Lg z ^ 2 ∂ν := by
    rw [← variance_sub_const H.memLp_log1.aestronglyMeasurable (Real.log v₁)]
    exact variance_le_expectation_sq hLg.aestronglyMeasurable
  -- the majorant
  set Mj : ℂ × ℂ → ℝ := fun z => (Real.log (z.1.re ^ 2) - Real.log v₁) ^ 2 + 4 * (‖z.1‖ ^ 2 / v₁)
  have hre1 : 0 < ∫ z, (z.1.re) ^ 2 ∂ν := hs0
  have hpt : ∀ᵐ z ∂ν, Lg z ^ 2 ≤ Mj z := by
    have hne := H.ae_linP_ne_zero 1 0 (by simpa [linP] using hre1)
    filter_upwards [hne] with z hz
    have hu : z.1.re ≠ 0 := by simpa [linP] using hz
    have hu2 : 0 < z.1.re ^ 2 := by positivity
    have hQ : z.1.re ^ 2 ≤ ‖z.1‖ ^ 2 := by rw [normSq_eq]; nlinarith [sq_nonneg z.1.im]
    have hQ0 : 0 < ‖z.1‖ ^ 2 := lt_of_lt_of_le hu2 hQ
    simp only [Lg, Mj]
    rw [← Real.log_div hQ0.ne' hv₁.ne', ← Real.log_div hu2.ne' hv₁.ne']
    set Q := ‖z.1‖ ^ 2 / v₁
    have hQp : 0 < Q := by positivity
    rcases le_or_gt 1 Q with h1 | h1
    · -- `0 ≤ log Q ≤ 2√Q`
      have hl0 : 0 ≤ Real.log Q := Real.log_nonneg h1
      have hl : Real.log Q ≤ 2 * Real.sqrt Q := by
        have := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 hQp)
        rw [Real.log_sqrt hQp.le] at this; linarith
      have : Real.log Q ^ 2 ≤ 4 * Q := by
        have h2 := pow_le_pow_left₀ hl0 hl 2
        rw [mul_pow, Real.sq_sqrt hQp.le] at h2; linarith
      nlinarith [sq_nonneg (Real.log (z.1.re ^ 2 / v₁))]
    · -- `log(u²/v₁) ≤ log Q < 0`
      have hle : Real.log (z.1.re ^ 2 / v₁) ≤ Real.log Q :=
        Real.log_le_log (by positivity) (div_le_div_of_nonneg_right hQ hv₁.le)
      have hneg : Real.log Q < 0 := Real.log_neg hQp h1
      nlinarith
  have hMj : Integrable Mj ν := by
    have a1 : MemLp (fun z : ℂ × ℂ => Real.log (z.1.re ^ 2) - Real.log v₁) 2 ν :=
      (memLp_log_sq_of_hasGaussianLaw H.hasGaussianLaw_re1).sub (memLp_const _)
    exact a1.integrable_sq.add ((H.int1.div_const v₁).const_mul 4)
  have hint : ∫ z, Lg z ^ 2 ∂ν ≤ ∫ z, Mj z ∂ν :=
    integral_mono_of_nonneg (Eventually.of_forall fun z => sq_nonneg _) hMj hpt
  -- `E Mj ≤ 2log(θ/2)² + 2c_L + 4`
  have i1 : MemLp (fun z : ℂ × ℂ => Real.log (z.1.re ^ 2) - Real.log v₁) 2 ν :=
    (memLp_log_sq_of_hasGaussianLaw H.hasGaussianLaw_re1).sub (memLp_const _)
  have e1 : ∫ z, (Real.log (z.1.re ^ 2) - Real.log v₁) ^ 2 ∂ν =
      ∫ y, (Real.log ((Real.sqrt s₁ * y) ^ 2) - Real.log v₁) ^ 2 ∂(gaussianReal 0 1) :=
    transfer (fun x => (Real.log (x ^ 2) - Real.log v₁) ^ 2) (by fun_prop)
  have hlogc : Real.log (s₁ / v₁) ^ 2 ≤ Real.log (θ / 2) ^ 2 := by
    have hc1 : θ / 2 ≤ s₁ / v₁ := by rw [le_div_iff₀ hv₁]; linarith
    have hc2 : s₁ / v₁ ≤ 1 := (div_le_one hv₁).2 hs₁'
    have a := Real.log_le_log (by positivity) hc1
    have b := Real.log_nonpos (by positivity) hc2
    nlinarith
  have hstd : MemLp (fun y : ℝ => Real.log (y ^ 2)) 2 (gaussianReal 0 1) := memLp_log_sq_gaussianReal 0 1
  have e2 : ∫ y, (Real.log ((Real.sqrt s₁ * y) ^ 2) - Real.log v₁) ^ 2 ∂(gaussianReal 0 1) ≤
      2 * Real.log (θ / 2) ^ 2 + 2 * logSqConst := by
    have hae : ∀ᵐ y ∂(gaussianReal 0 1), y ≠ 0 := by
      rw [ae_iff]
      have := gaussianReal_absolutelyContinuous 0 (one_ne_zero (α := NNReal))
        (show volume ({0} : Set ℝ) = 0 by simp)
      simpa using this
    have hpt2 : ∀ᵐ y ∂(gaussianReal 0 1), (Real.log ((Real.sqrt s₁ * y) ^ 2) - Real.log v₁) ^ 2 ≤
        2 * Real.log (s₁ / v₁) ^ 2 + 2 * Real.log (y ^ 2) ^ 2 := by
      filter_upwards [hae] with y hy
      · rw [mul_pow, Real.sq_sqrt hs0.le, Real.log_mul hs0.ne' (by positivity),
          Real.log_div hs0.ne' hv₁.ne']
        nlinarith [sq_nonneg (Real.log s₁ - Real.log v₁ - Real.log (y ^ 2))]
    calc _ ≤ ∫ y, (2 * Real.log (s₁ / v₁) ^ 2 + 2 * Real.log (y ^ 2) ^ 2) ∂(gaussianReal 0 1) :=
          integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _)
            ((integrable_const _).add (hstd.integrable_sq.const_mul 2)) hpt2
      _ = 2 * Real.log (s₁ / v₁) ^ 2 + 2 * logSqConst := by
          rw [integral_add (integrable_const _) (hstd.integrable_sq.const_mul 2), integral_const_mul,
            integral_const]
          simp only [probReal_univ, smul_eq_mul, one_mul, logSqConst, integral_const_mul]
      _ ≤ _ := by linarith
  have e3 : ∫ z, Mj z ∂ν ≤ 2 * Real.log (θ / 2) ^ 2 + 2 * logSqConst + 4 := by
    simp only [Mj]
    rw [integral_add i1.integrable_sq ((H.int1.div_const v₁).const_mul 4), integral_const_mul,
      integral_div, e1, div_self hv₁.ne']
    linarith
  linarith

end GaussPair

end Pair

end GaussianLean

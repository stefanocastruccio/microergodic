import Mathlib

/-!
# Localized Fourier analysis I: Fourier decay of a smooth compactly supported taper
(paper: paragraph *Notation* of Section `sec:proofs`: "Since `χ ∈ C_c^∞`, `χ̂` is a Schwartz function,
so `|χ̂(η)| ≤ C_M (1+|η|)^{-M}`"; this is the basic tool of Lemma `lem:loc`, Lemma `lem:smooth`,
Lemma `lem:locstat`.)

## Conventions
The paper uses `χ̂(ξ) = ∫ χ(t) e^{-i ξ·t} dt` and `K(x) = ∫ e^{i ξ·x} f(ξ) dξ`.
Mathlib's Fourier transform is `𝓕 g (w) = ∫ e^{-2π i ⟪v, w⟫} g(v) dv`. We define the paper transform `paperFT` and
the paper inverse transform `paperInvFT` and prove once and for all
* `paperFT_eq_fourier`:   `χ̂(ξ) = 𝓕 χ ((2π)⁻¹ • ξ)`;
* `paperInvFT_eq_fourier`: `K(x) = 𝓕 f (-(2π)⁻¹ • x)`;
* `paperFT_eq_smul_fourier`: `χ̂ = (2π)^n • 𝓕 (χ ∘ (2π • ·))` (`n = dim V`), so that `χ̂` is itself the Mathlib Fourier
  transform of a smooth compactly supported function.

## Main results
* `RapidDecay g`: `∀ M : ℝ, ∃ C, ∀ w, ‖g w‖ ≤ C (1+‖w‖)^{-M}`.
* `fourier_iteratedFDeriv_decay`: for `χ ∈ C_c^∞`, every derivative of `𝓕 χ` decays faster than any power
  (via Mathlib's `SchwartzMap` and `HasCompactSupport.toSchwartzMap`).
* `paperFT_rapidDecay`, `paperFT_iteratedFDeriv_rapidDecay`, `contDiff_paperFT`: the same for the paper's `χ̂`.
* `rapidDecay_mul_weight`: a rapidly decaying function times any polynomial weight `(1+‖w‖)^p` is rapidly
  decaying and integrable (this is "`|χ̂|²` has all moments", used in Lemma `lem:loc`(a)).
-/

open Real MeasureTheory Complex
open scoped FourierTransform ContDiff RealInnerProductSpace SchwartzMap

set_option linter.unusedSectionVars false

noncomputable section

namespace GaussianLean

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-! ### Rapid decay -/

/-- `g` decays faster than any power: `∀ M, ∃ C, ‖g w‖ ≤ C (1+‖w‖)^{-M}`. -/
def RapidDecay {F : Type*} [NormedAddCommGroup F] (g : V → F) : Prop :=
  ∀ M : ℝ, ∃ C : ℝ, ∀ w, ‖g w‖ ≤ C * (1 + ‖w‖) ^ (-M)

lemma one_add_norm_pos (w : V) : 0 < 1 + ‖w‖ := by positivity

/-- From natural-power bounds `(1+‖w‖)^M ‖g w‖ ≤ C_M` to `RapidDecay`. -/
lemma rapidDecay_of_nat {F : Type*} [NormedAddCommGroup F] {g : V → F}
    (h : ∀ M : ℕ, ∃ C, ∀ w, (1 + ‖w‖) ^ M * ‖g w‖ ≤ C) : RapidDecay g := by
  intro M
  obtain ⟨C, hC⟩ := h ⌈M⌉₊
  refine ⟨C, fun w => ?_⟩
  have hp := one_add_norm_pos w
  have h1 : (1 : ℝ) ≤ 1 + ‖w‖ := by linarith [norm_nonneg w]
  have hpow : 0 < (1 + ‖w‖) ^ (⌈M⌉₊ : ℕ) := pow_pos hp _
  have key : ‖g w‖ ≤ C * (1 + ‖w‖) ^ (-(⌈M⌉₊ : ℝ)) := by
    rw [rpow_neg hp.le, rpow_natCast, ← div_eq_mul_inv, le_div_iff₀ hpow, mul_comm]
    exact hC w
  have hC0 : 0 ≤ C := le_trans (by positivity) (hC w)
  calc ‖g w‖ ≤ C * (1 + ‖w‖) ^ (-(⌈M⌉₊ : ℝ)) := key
    _ ≤ C * (1 + ‖w‖) ^ (-M) := by
      apply mul_le_mul_of_nonneg_left _ hC0
      exact rpow_le_rpow_of_exponent_le h1 (by linarith [Nat.le_ceil M])

/-- A rapidly decaying function has a nonnegative constant for every exponent. -/
lemma RapidDecay.nonneg_const {F : Type*} [NormedAddCommGroup F] {g : V → F} (hg : RapidDecay g) (M : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w, ‖g w‖ ≤ C * (1 + ‖w‖) ^ (-M) := by
  obtain ⟨C, hC⟩ := hg M
  refine ⟨max C 0, le_max_right _ _, fun w => (hC w).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (le_max_left _ _) (rpow_nonneg (one_add_norm_pos w).le _)

/-- Rapid decay is preserved by multiplication with a polynomial weight. -/
lemma RapidDecay.mul_weight {g : V → ℝ} (hg : RapidDecay g) (p : ℝ) :
    RapidDecay (fun w => (1 + ‖w‖) ^ p * g w) := by
  intro M
  obtain ⟨C, hC0, hC⟩ := hg.nonneg_const (M + p)
  refine ⟨C, fun w => ?_⟩
  have hp := one_add_norm_pos w
  rw [norm_mul, Real.norm_eq_abs, abs_of_pos (rpow_pos_of_pos hp _)]
  calc (1 + ‖w‖) ^ p * ‖g w‖ ≤ (1 + ‖w‖) ^ p * (C * (1 + ‖w‖) ^ (-(M + p))) :=
        mul_le_mul_of_nonneg_left (hC w) (rpow_nonneg hp.le _)
    _ = C * ((1 + ‖w‖) ^ p * (1 + ‖w‖) ^ (-(M + p))) := by ring
    _ = C * (1 + ‖w‖) ^ (-M) := by rw [← rpow_add hp]; ring_nf

/-- A measurable rapidly decaying function is integrable. -/
lemma RapidDecay.integrable {F : Type*} [NormedAddCommGroup F] {g : V → F} (hg : RapidDecay g)
    (hm : AEStronglyMeasurable g) : Integrable g := by
  obtain ⟨C, -, hC⟩ := hg.nonneg_const ((Module.finrank ℝ V : ℝ) + 1)
  have hint : Integrable (fun w : V => C * (1 + ‖w‖) ^ (-((Module.finrank ℝ V : ℝ) + 1))) :=
    (integrable_one_add_norm (by linarith)).const_mul C
  refine hint.mono' hm (Filter.Eventually.of_forall fun w => hC w)

/-! ### Decay of the Mathlib Fourier transform of a `C_c^∞` function -/

/-- **Decay of `𝓕 χ` and of all its derivatives** for `χ` smooth with compact support:
`(1+‖w‖)^M ‖D^k (𝓕 χ)(w)‖ ≤ C_{k,M}`. -/
theorem fourier_iteratedFDeriv_decay {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {χ : V → E} (hχ : ContDiff ℝ ∞ χ) (hs : HasCompactSupport χ) (k M : ℕ) :
    ∃ C, ∀ w, (1 + ‖w‖) ^ M * ‖iteratedFDeriv ℝ k (𝓕 χ) w‖ ≤ C := by
  set S : 𝓢(V, E) := hs.toSchwartzMap hχ
  have hS : 𝓕 χ = ⇑(SchwartzMap.fourierTransformCLM ℂ S) := rfl
  refine ⟨2 ^ M * (Finset.Iic (M, k)).sup (fun m => SchwartzMap.seminorm ℝ m.1 m.2)
    (SchwartzMap.fourierTransformCLM ℂ S),
    fun w => ?_⟩
  rw [hS]
  exact SchwartzMap.one_add_le_sup_seminorm_apply (m := (M, k)) le_rfl le_rfl _ w

/-- `D^k (𝓕 χ)` is rapidly decreasing, for `χ ∈ C_c^∞`. -/
theorem fourier_iteratedFDeriv_rapidDecay {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {χ : V → E} (hχ : ContDiff ℝ ∞ χ) (hs : HasCompactSupport χ) (k : ℕ) :
    RapidDecay (iteratedFDeriv ℝ k (𝓕 χ)) :=
  rapidDecay_of_nat fun M => fourier_iteratedFDeriv_decay hχ hs k M

/-- `𝓕 χ` is rapidly decreasing, for `χ ∈ C_c^∞`. -/
theorem fourier_rapidDecay {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {χ : V → E} (hχ : ContDiff ℝ ∞ χ) (hs : HasCompactSupport χ) : RapidDecay (𝓕 χ) := by
  intro M
  obtain ⟨C, hC⟩ := fourier_iteratedFDeriv_rapidDecay hχ hs 0 M
  exact ⟨C, fun w => by simpa [norm_iteratedFDeriv_zero] using hC w⟩

/-- `𝓕 χ` is smooth, for `χ ∈ C_c^∞`. -/
theorem contDiff_fourier_of_compactSupport {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {χ : V → E} (hχ : ContDiff ℝ ∞ χ) (hs : HasCompactSupport χ) : ContDiff ℝ ∞ (𝓕 χ) :=
  (SchwartzMap.fourierTransformCLM ℂ (hs.toSchwartzMap hχ)).smooth ⊤

/-! ### The paper's convention -/

/-- The paper's Fourier transform `χ̂(ξ) = ∫ χ(t) e^{-i ξ·t} dt`. -/
def paperFT (χ : V → ℂ) (ξ : V) : ℂ := ∫ t, Complex.exp (-(⟪t, ξ⟫ : ℂ) * I) * χ t

/-- The paper's covariance convention `K(x) = ∫ e^{i ξ·x} f(ξ) dξ`. -/
def paperInvFT (f : V → ℂ) (x : V) : ℂ := ∫ ξ, Complex.exp ((⟪ξ, x⟫ : ℂ) * I) * f ξ

/-- **Conversion**: `χ̂(ξ) = 𝓕 χ ((2π)⁻¹ ξ)`. -/
theorem paperFT_eq_fourier (χ : V → ℂ) (ξ : V) : paperFT χ ξ = 𝓕 χ ((2 * π)⁻¹ • ξ) := by
  rw [Real.fourier_eq', paperFT]
  congr 1; funext t
  rw [smul_eq_mul, inner_smul_right]
  congr 2
  push_cast
  field_simp

/-- **Conversion**: `K(x) = ∫ e^{iξ·x} f(ξ) dξ = 𝓕 f (-(2π)⁻¹ x)`. -/
theorem paperInvFT_eq_fourier (f : V → ℂ) (x : V) : paperInvFT f x = 𝓕 f (-((2 * π)⁻¹ • x)) := by
  rw [Real.fourier_eq', paperInvFT]
  congr 1; funext t
  rw [smul_eq_mul, inner_neg_right, inner_smul_right]
  congr 2
  push_cast
  field_simp

/-- **Conversion, rescaled form**: `χ̂ = (2π)^n • 𝓕 (χ ∘ (2π • ·))`, `n = dim V`. -/
theorem paperFT_eq_smul_fourier (χ : V → ℂ) (ξ : V) :
    paperFT χ ξ = ((2 * π) ^ Module.finrank ℝ V : ℝ) • 𝓕 (fun s => χ ((2 * π) • s)) ξ := by
  rw [Real.fourier_eq]
  have h := Measure.integral_comp_smul (μ := (volume : Measure V))
    (fun t : V => 𝐞 (-⟪(2 * π)⁻¹ • t, ξ⟫) • χ t) (2 * π)
  have hsimp : ∀ s : V, (2 * π)⁻¹ • ((2 * π) • s) = s := by
    intro s; rw [smul_smul, inv_mul_cancel₀ (by positivity), one_smul]
  simp only [hsimp] at h
  rw [h, smul_smul, abs_inv, abs_of_pos (by positivity), mul_inv_cancel₀ (by positivity), one_smul,
    paperFT]
  congr 1; funext t
  rw [Circle.smul_def, Real.fourierChar_apply, smul_eq_mul, inner_smul_left]
  congr 2
  simp only [conj_trivial]
  push_cast
  field_simp

variable {χ : V → ℂ}

lemma contDiff_rescale (hχ : ContDiff ℝ ∞ χ) : ContDiff ℝ ∞ (fun s : V => χ ((2 * π) • s)) :=
  hχ.comp (contDiff_const_smul _)

lemma hasCompactSupport_rescale (hs : HasCompactSupport χ) :
    HasCompactSupport (fun s : V => χ ((2 * π) • s)) := by
  have := hs.comp_homeomorph (Homeomorph.smulOfNeZero (2 * π) (by positivity) : V ≃ₜ V)
  exact this

lemma paperFT_eq_fun (χ : V → ℂ) :
    paperFT χ = fun ξ => ((2 * π) ^ Module.finrank ℝ V : ℝ) • 𝓕 (fun s => χ ((2 * π) • s)) ξ :=
  funext (paperFT_eq_smul_fourier χ)

/-- `χ̂` is smooth, for `χ ∈ C_c^∞`. -/
theorem contDiff_paperFT (hχ : ContDiff ℝ ∞ χ) (hs : HasCompactSupport χ) :
    ContDiff ℝ ∞ (paperFT χ) := by
  rw [paperFT_eq_fun]
  exact (contDiff_fourier_of_compactSupport (contDiff_rescale hχ) (hasCompactSupport_rescale hs)).const_smul _

/-- **All derivatives of the paper's `χ̂` decay faster than any power**, for `χ ∈ C_c^∞`. -/
theorem paperFT_iteratedFDeriv_rapidDecay (hχ : ContDiff ℝ ∞ χ) (hs : HasCompactSupport χ) (k : ℕ) :
    RapidDecay (iteratedFDeriv ℝ k (paperFT χ)) := by
  rw [paperFT_eq_fun]
  have hsm := contDiff_fourier_of_compactSupport (contDiff_rescale hχ) (hasCompactSupport_rescale hs)
  have h := fourier_iteratedFDeriv_rapidDecay (contDiff_rescale hχ) (hasCompactSupport_rescale hs) k
  intro M
  obtain ⟨C, hC⟩ := h M
  refine ⟨((2 * π) ^ Module.finrank ℝ V) * C, fun w => ?_⟩
  have e : (fun ξ => ((2 * π) ^ Module.finrank ℝ V : ℝ) • 𝓕 (fun s => χ ((2 * π) • s)) ξ) =
      ((2 * π) ^ Module.finrank ℝ V : ℝ) • 𝓕 (fun s => χ ((2 * π) • s)) := rfl
  rw [e, iteratedFDeriv_const_smul_apply (hsm.contDiffAt.of_le (by exact_mod_cast le_top)),
    norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), mul_assoc]
  exact mul_le_mul_of_nonneg_left (hC w) (by positivity)

/-- **Decay of the taper transform**: `|χ̂(η)| ≤ C_M (1+|η|)^{-M}` for every `M`. -/
theorem paperFT_rapidDecay (hχ : ContDiff ℝ ∞ χ) (hs : HasCompactSupport χ) :
    RapidDecay (paperFT χ) := by
  intro M
  obtain ⟨C, hC⟩ := paperFT_iteratedFDeriv_rapidDecay hχ hs 0 M
  exact ⟨C, fun w => by simpa [norm_iteratedFDeriv_zero] using hC w⟩

end GaussianLean

import Mathlib
import GaussianLean.Fourier.Localization
import GaussianLean.Fourier.Smoothing

/-!
# Localized Fourier analysis VI: Lemma `lem:locstat` (Local stationarity)
(paper: Lemma `lem:locstat` and its proof)

The paper: with `r_{kℓ} = Σ_{kℓ}/√(v_k v_ℓ)`, for every `M`,
`| |r_{k,k+m}|² - |ρ_χ(m)|² | ≤ C_M (1+|m|)^{-M} |k|^{-1}`.

Here `ρ(m) = P(m)/P(0)` with `P(m) = ∫ A(η) conj(A(η-m)) dη` (for `A = χ̂`, Parseval identifies `P(m)/P(0)` with the
paper's `ρ_χ(±m) = ∫χ² e^{±im·t}/∫χ²`; only `|ρ|` enters, and we do not formalize this identification).

## Hypotheses
* `f` satisfies the two-sided bound of Assumption `ass:A` (exponent `s`) and is differentiable **on all of `ℝ^d`**
  with `‖∇f(ω)‖ ≤ L (1+|ω|)^{-1} f(ω)` (the paper uses `|∇ log f(ω)| ≤ C|ω|^{-1}` on `|ω| ≥ |k|/2`, from (B2);
  our global form holds e.g. for Matérn densities; for densities that are not differentiable near `0` the paper's
  splitting at `|η| = |k|/2` is needed, see the remark in the report).
* `A` is continuous, rapidly decreasing and `≢ 0`.

## Proof (simpler than the paper's)
No case distinction `|m| ≤ |k|/4` is needed. By the mean value theorem and Peetre,
`|f(k+η) - f(k)| ≤ K (1+|η|)^{|s|+2} (1+|k|)^{-1} f(k)` for **all** `η` (`f_shift_sub_le`); hence
`Σ_{k,k+m} = f(k){P(m) + O((1+|m|)^{-M}(1+|k|)^{-1})}` (`locCov_shift_sub_le_of_shift`), and the claim follows from the
elementary perturbation bound `|u/w - u₀/w₀| ≤ |u-u₀|/w + u₀|w-w₀|/(w w₀)`, all polynomial losses in `m` being
absorbed by the arbitrary `M`.

`lem_locstat_local` (the general form) only asks `f` measurable, differentiable with the gradient bound on
`{|ω| > R₀}` (mean value step `f_shift_sub_le_local`); `lem_locstat` is its `R₀ = 0` case.
-/

open Real MeasureTheory Complex
open scoped ComplexConjugate

noncomputable section

set_option linter.unusedSectionVars false

namespace GaussianLean

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- The autocorrelation `P(m) = ∫ A(η) conj(A(η-m)) dη` of the window. -/
def corrP (A : V → ℂ) (m : V) : ℂ := ∫ η, A η * conj (A (η - m))

/-- `|ρ(m)|² = |P(m)|²/P(0)²`, with `P(0) = ∫|A|²`. -/
def rhoSq (A : V → ℂ) (m : V) : ℝ := ‖corrP A m‖ ^ 2 / (∫ η, ‖A η‖ ^ 2) ^ 2

/-- `|r_{k,k+m}|² = |Σ_{k,k+m}|²/(v_k v_{k+m})`. -/
def corrSq (f : V → ℝ) (A : V → ℂ) (k m : V) : ℝ :=
  ‖locCov f A A k (k + m)‖ ^ 2 / (locVar f A k * locVar f A (k + m))

/-- Elementary perturbation bound for quotients. -/
lemma abs_div_sub_div_le {u u₀ w w₀ wl Q₁ Q₂ Q₃ : ℝ} (hwl : 0 < wl) (hw : wl ≤ w) (hw₀ : 0 < w₀)
    (hu : |u - u₀| ≤ Q₁) (hu₀ : 0 ≤ u₀) (hu₀' : u₀ ≤ Q₂) (hww : |w - w₀| ≤ Q₃) :
    |u / w - u₀ / w₀| ≤ Q₁ / wl + Q₂ * Q₃ / (wl * w₀) := by
  have hw' : 0 < w := lt_of_lt_of_le hwl hw
  have e : u / w - u₀ / w₀ = (u - u₀) / w + u₀ * (w₀ - w) / (w * w₀) := by
    field_simp; ring
  rw [e]
  have hQ₁ : 0 ≤ Q₁ := (abs_nonneg _).trans hu
  have hQ₃ : 0 ≤ Q₃ := (abs_nonneg _).trans hww
  calc |(u - u₀) / w + u₀ * (w₀ - w) / (w * w₀)|
      ≤ |(u - u₀) / w| + |u₀ * (w₀ - w) / (w * w₀)| := abs_add_le _ _
    _ = |u - u₀| / w + u₀ * |w - w₀| / (w * w₀) := by
        rw [abs_div, abs_of_pos hw', abs_div, abs_mul, abs_of_nonneg hu₀, abs_sub_comm w₀ w,
          abs_of_pos (mul_pos hw' hw₀)]
    _ ≤ Q₁ / wl + Q₂ * Q₃ / (wl * w₀) := by
        have hQ₂ : 0 ≤ Q₂ := hu₀.trans hu₀'
        exact add_le_add (div_le_div₀ hQ₁ hu hwl hw)
          (div_le_div₀ (mul_nonneg hQ₂ hQ₃) (mul_le_mul hu₀' hww (abs_nonneg _) hQ₂)
            (mul_pos hwl hw₀) (mul_le_mul_of_nonneg_right hw hw₀.le))

section Stat

variable {f : V → ℝ} {c C s L : ℝ}

/-- `Σ_{k,k+m} = ∫ f(k+η) A(η) conj(A(η-m)) dη`. -/
lemma locCov_shift (A : V → ℂ) (k m : V) :
    locCov f A A k (k + m) = ∫ η, (f (k + η) : ℂ) * A η * conj (A (η - m)) := by
  unfold locCov
  have := integral_add_left_eq_self (μ := (volume : Measure V))
    (fun ω => (f ω : ℂ) * A (ω - k) * conj (A (ω - (k + m)))) k
  rw [← this]
  congr 1; funext η
  simp [add_sub_cancel_left, sub_add_eq_sub_sub]

/-- `Σ_{kk} = v_k`. -/
lemma locCov_self (A : V → ℂ) (k : V) : locCov f A A k k = (locVar f A k : ℂ) := by
  unfold locCov locVar
  rw [← integral_complex_ofReal]
  congr 1; funext ω
  rw [mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  push_cast; ring

lemma corrP_zero (A : V → ℂ) : corrP A 0 = ((∫ η, ‖A η‖ ^ 2 : ℝ) : ℂ) := by
  unfold corrP
  rw [← integral_complex_ofReal]
  congr 1; funext η
  rw [sub_zero, Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- `P(m)` decays: `|P(m)| ≤ K (1+|m|)^{-M}` (Lemma `lem:loc` with `f ≡ 1`). -/
lemma corrP_decay {A : V → ℂ} (hA : RapidDecay A) {M : ℝ} (hM : 0 ≤ M) :
    ∃ K, ∀ m, ‖corrP A m‖ ≤ K * (1 + ‖m‖) ^ (-M) := by
  obtain ⟨K, hK⟩ := norm_locCov_le (f := fun _ => (1 : ℝ)) (c := 1) (C := 1) (s := 0) one_pos
    (fun ω => by simp) (fun ω => by simp) hA hA hM
  refine ⟨K, fun m => ?_⟩
  have h := hK 0 m
  simp only [mul_one, Real.sqrt_one, zero_sub, norm_neg] at h
  have e : locCov (fun _ => (1 : ℝ)) A A 0 m = corrP A m := by
    unfold locCov corrP; simp
  rwa [e] at h

/-- **Mean value step, local form**: if `f` is differentiable with `‖∇f(ω)‖ ≤ L(1+|ω|)^{-1}f(ω)` on `{|ω| > R₀}`,
then `|f(k+η) - f(k)| ≤ K (1+|η|)^{|s|+2} (1+|k|)^{-1} f(k)` for all `k, η`. -/
theorem f_shift_sub_le_local (hc : 0 < c) (hlow : ∀ ω, c * (1 + ‖ω‖) ^ (-s) ≤ f ω)
    (hup : ∀ ω, f ω ≤ C * (1 + ‖ω‖) ^ (-s)) {R₀ : ℝ} (hR₀ : 0 ≤ R₀)
    (hfd : ∀ ω : V, R₀ < ‖ω‖ → DifferentiableAt ℝ f ω)
    (hL : ∀ ω : V, R₀ < ‖ω‖ → ‖fderiv ℝ f ω‖ ≤ L * (1 + ‖ω‖) ^ (-1 : ℝ) * f ω) :
    ∃ K1, 0 ≤ K1 ∧ ∀ k η : V,
      |f (k + η) - f k| ≤ K1 * (1 + ‖η‖) ^ (|s| + 2) * (1 + ‖k‖) ^ (-1 : ℝ) * f k := by
  have hfpos : ∀ x, 0 ≤ f x := fun x =>
    le_trans (mul_nonneg hc.le (rpow_nonneg (by positivity) _)) (hlow x)
  have hC : 0 < C := by
    have h1 := (hlow 0).trans (hup 0)
    have hp : 0 < (1 + ‖(0 : V)‖) ^ (-s) := rpow_pos_of_pos (by positivity) _
    nlinarith
  set L' := max L 0
  have hL'0 : 0 ≤ L' := le_max_right _ _
  have hCc : 0 ≤ C / c := div_nonneg hC.le hc.le
  refine ⟨L' * (C / c) + (C / c + 1) * (2 + 2 * R₀), by positivity, fun k η => ?_⟩
  have hη1 : 0 < 1 + ‖η‖ := by positivity
  have hk1 : 0 < 1 + ‖k‖ := by positivity
  have hfk := hfpos k
  have hη1' : 1 ≤ 1 + ‖η‖ := by linarith [norm_nonneg η]
  have hP2 : (1 + ‖η‖) ^ |s| * (1 + ‖η‖) ≤ (1 + ‖η‖) ^ (|s| + 2) := by
    rw [show |s| + 2 = (|s| + 1) + 1 by ring, rpow_add hη1, rpow_one, rpow_add hη1, rpow_one]
    have : 0 ≤ (1 + ‖η‖) ^ |s| * (1 + ‖η‖) := by positivity
    nlinarith
  have hεk : (1 + ‖k‖) ^ (-1 : ℝ) = (1 + ‖k‖)⁻¹ := rpow_neg_one _
  by_cases hcase : 2 * ‖η‖ ≤ ‖k‖ ∧ 2 * R₀ < ‖k‖
  · -- the segment stays in `{|ω| > R₀}`: mean value theorem as in `f_shift_sub_le`
    set Bd := L' * (C / c) * (1 + ‖η‖) ^ (|s| + 1) * (1 + ‖k‖) ^ (-1 : ℝ) * f k
    have hseg : ∀ x ∈ segment ℝ k (k + η), R₀ < ‖x‖ := by
      intro x hx
      have h1 := norm_sub_le_of_mem_segment hx
      have h2 : ‖k‖ - ‖x - k‖ ≤ ‖x‖ := by
        have := norm_sub_norm_le k (k - x); rw [sub_sub_cancel] at this
        rw [norm_sub_rev] at this; linarith
      linarith [hcase.1, hcase.2]
    have hB : ∀ x ∈ segment ℝ k (k + η), ‖fderiv ℝ f x‖ ≤ Bd := by
      intro x hx
      have h1 := peetre_segment hx (1 : ℝ)
      rw [abs_one, rpow_one] at h1
      have h2 := peetre_upper_abs hc hlow hup x k
      have h3 : (1 + ‖x - k‖) ^ |s| ≤ (1 + ‖η‖) ^ |s| :=
        rpow_le_rpow (by positivity) (by linarith [norm_sub_le_of_mem_segment hx]) (abs_nonneg s)
      have hfx : f x ≤ (C / c) * (1 + ‖η‖) ^ |s| * f k :=
        h2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 hCc) (hfpos k))
      have hpow : (1 + ‖η‖) ^ (|s| + 1) = (1 + ‖η‖) ^ |s| * (1 + ‖η‖) := by
        rw [rpow_add hη1, rpow_one]
      calc ‖fderiv ℝ f x‖ ≤ L * (1 + ‖x‖) ^ (-1 : ℝ) * f x := hL x (hseg x hx)
        _ ≤ L' * (1 + ‖x‖) ^ (-1 : ℝ) * f x :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _)
              (rpow_nonneg (by positivity) _)) (hfpos x)
        _ ≤ L' * ((1 + ‖η‖) * (1 + ‖k‖) ^ (-1 : ℝ)) * ((C / c) * (1 + ‖η‖) ^ |s| * f k) :=
            mul_le_mul (mul_le_mul_of_nonneg_left h1 hL'0) hfx (hfpos x)
              (mul_nonneg hL'0 (by positivity))
        _ = Bd := by simp only [Bd]; rw [hpow]; ring
    have hmvt := (convex_segment k (k + η)).norm_image_sub_le_of_norm_fderiv_le
      (fun x hx => hfd x (hseg x hx)) hB (left_mem_segment _ _ _) (right_mem_segment _ _ _)
    rw [Real.norm_eq_abs, add_sub_cancel_left] at hmvt
    have hη : ‖η‖ ≤ 1 + ‖η‖ := by linarith
    have hpow2 : (1 + ‖η‖) ^ (|s| + 2) = (1 + ‖η‖) ^ (|s| + 1) * (1 + ‖η‖) := by
      rw [show |s| + 2 = (|s| + 1) + 1 by ring, rpow_add hη1, rpow_one]
    have hBd0 : 0 ≤ Bd := by positivity
    have hX : 0 ≤ (1 + ‖η‖) ^ (|s| + 2) * (1 + ‖k‖) ^ (-1 : ℝ) * f k := by positivity
    calc |f (k + η) - f k| ≤ Bd * ‖η‖ := hmvt
      _ ≤ Bd * (1 + ‖η‖) := mul_le_mul_of_nonneg_left hη hBd0
      _ = L' * (C / c) * (1 + ‖η‖) ^ (|s| + 2) * (1 + ‖k‖) ^ (-1 : ℝ) * f k := by rw [hpow2]; ring
      _ ≤ _ := by
        have : 0 ≤ (C / c + 1) * (2 + 2 * R₀) := by positivity
        nlinarith
  · -- crude bound: `1 ≤ (2+2R₀)(1+|η|)(1+|k|)^{-1}`
    have hkey : 1 ≤ (2 + 2 * R₀) * (1 + ‖η‖) * (1 + ‖k‖)⁻¹ := by
      rw [le_mul_inv_iff₀ hk1, one_mul]
      rcases not_and_or.1 hcase with h | h
      · push Not at h; nlinarith [norm_nonneg η, norm_nonneg k]
      · push Not at h; nlinarith [norm_nonneg η, norm_nonneg k]
    have h2 := peetre_upper_abs hc hlow hup (k + η) k
    rw [add_sub_cancel_left] at h2
    have hu : 1 ≤ (1 + ‖η‖) ^ |s| := one_le_rpow hη1' (abs_nonneg s)
    have habs : |f (k + η) - f k| ≤ (C / c + 1) * (1 + ‖η‖) ^ |s| * f k := by
      rw [abs_le]; constructor
      · nlinarith [hfpos (k + η), mul_nonneg hCc (mul_nonneg (by positivity : (0:ℝ) ≤ (1 + ‖η‖) ^ |s|) hfk)]
      · nlinarith [mul_nonneg hCc hfk]
    rw [hεk]
    have hA : 0 ≤ (C / c + 1) * (1 + ‖η‖) ^ |s| * f k := by positivity
    calc |f (k + η) - f k| ≤ (C / c + 1) * (1 + ‖η‖) ^ |s| * f k * 1 := by rw [mul_one]; exact habs
      _ ≤ (C / c + 1) * (1 + ‖η‖) ^ |s| * f k * ((2 + 2 * R₀) * (1 + ‖η‖) * (1 + ‖k‖)⁻¹) :=
          mul_le_mul_of_nonneg_left hkey hA
      _ = (C / c + 1) * (2 + 2 * R₀) * ((1 + ‖η‖) ^ |s| * (1 + ‖η‖)) * (1 + ‖k‖)⁻¹ * f k := by ring
      _ ≤ (C / c + 1) * (2 + 2 * R₀) * (1 + ‖η‖) ^ (|s| + 2) * (1 + ‖k‖)⁻¹ * f k := by
          gcongr
      _ ≤ _ := by
          have : 0 ≤ (1 + ‖η‖) ^ (|s| + 2) * (1 + ‖k‖)⁻¹ * f k := by positivity
          have : 0 ≤ L' * (C / c) := by positivity
          nlinarith

/-- `locCov_shift_sub_le` with the mean value step `hsh` as input. -/
theorem locCov_shift_sub_le_of_shift (hc : 0 < c) (hlow : ∀ ω, c * (1 + ‖ω‖) ^ (-s) ≤ f ω)
    (hup : ∀ ω, f ω ≤ C * (1 + ‖ω‖) ^ (-s)) (hfm : Measurable f) {K1 : ℝ} (hK1 : 0 ≤ K1)
    (hsh : ∀ k η : V, |f (k + η) - f k| ≤ K1 * (1 + ‖η‖) ^ (|s| + 2) * (1 + ‖k‖) ^ (-1 : ℝ) * f k)
    {A : V → ℂ} (hA : RapidDecay A) (hAc : Continuous A) {M : ℝ} (hM : 0 ≤ M) :
    ∃ K, ∀ k m, ‖locCov f A A k (k + m) - (f k : ℂ) * corrP A m‖ ≤
      K * f k * (1 + ‖k‖) ^ (-1 : ℝ) * (1 + ‖m‖) ^ (-M) := by
  have hfpos : ∀ x, 0 ≤ f x := fun x =>
    le_trans (mul_nonneg hc.le (rpow_nonneg (by positivity) _)) (hlow x)
  have hC : 0 < C := by
    have h1 := (hlow 0).trans (hup 0)
    have hp : 0 < (1 + ‖(0 : V)‖) ^ (-s) := rpow_pos_of_pos (by positivity) _
    nlinarith
  set q := |s| + 2
  set N : ℝ := (Module.finrank ℝ V : ℝ) + 1
  obtain ⟨CA, hCA0, hCA⟩ := hA.nonneg_const (M + N + q)
  obtain ⟨CB, hCB0, hCB⟩ := hA.nonneg_const M
  set I : ℝ := ∫ η : V, (1 + ‖η‖) ^ (-N)
  refine ⟨K1 * CA * CB * I, fun k m => ?_⟩
  have hN : (Module.finrank ℝ V : ℝ) < N := by simp [N]
  set ε := (1 + ‖k‖) ^ (-1 : ℝ)
  have hε : 0 ≤ ε := rpow_nonneg (by positivity) _
  have hfk := hfpos k
  have hAc' : Continuous fun η => A η * conj (A (η - m)) :=
    hAc.mul (continuous_conj.comp (hAc.comp (continuous_id.sub continuous_const)))
  -- integrability of `A conj A(· - m)`
  have hAA : Integrable (fun η => A η * conj (A (η - m))) := by
    refine ((integrable_one_add_norm hN).const_mul (CA * CB)).mono' hAc'.aestronglyMeasurable
      (Filter.Eventually.of_forall fun η => ?_)
    rw [norm_mul, Complex.norm_conj]
    have h1 := hCA η
    have h2 := hCB (η - m)
    have hw1 : (1 + ‖η‖) ^ (-(M + N + q)) ≤ (1 + ‖η‖) ^ (-N) :=
      rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg η]) (by
        have : 0 ≤ q := by positivity
        linarith)
    have hw2 : (1 + ‖η - m‖) ^ (-M) ≤ 1 :=
      rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg (η - m)]) (by linarith)
    calc ‖A η‖ * ‖A (η - m)‖ ≤ (CA * (1 + ‖η‖) ^ (-(M + N + q))) * (CB * (1 + ‖η - m‖) ^ (-M)) :=
          mul_le_mul h1 h2 (norm_nonneg _) (mul_nonneg hCA0 (rpow_nonneg (by positivity) _))
      _ ≤ (CA * (1 + ‖η‖) ^ (-N)) * (CB * 1) := by
          gcongr
      _ = CA * CB * (1 + ‖η‖) ^ (-N) := by ring
  -- the pointwise bound for the difference
  set D : V → ℂ := fun η => ((f (k + η) - f k : ℝ) : ℂ) * (A η * conj (A (η - m)))
  have hD : ∀ η, ‖D η‖ ≤ (K1 * CA * CB * f k * ε * (1 + ‖m‖) ^ (-M)) * (1 + ‖η - 0‖) ^ (-N) := by
    intro η
    simp only [D, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_conj]
    have h0 := hsh k η
    have h1 := hCA η
    have h2 := hCB (η - m)
    have hP : 0 < 1 + ‖η‖ := by positivity
    have hconv := weight_conv_le (N := N) hM η 0 m
    simp only [sub_zero, zero_sub, norm_neg] at hconv
    have hq : (1 + ‖η‖) ^ q * (1 + ‖η‖) ^ (-(M + N + q)) = (1 + ‖η‖) ^ (-(M + N)) := by
      rw [← rpow_add hP]; ring_nf
    rw [sub_zero]
    calc |f (k + η) - f k| * (‖A η‖ * ‖A (η - m)‖)
        ≤ (K1 * (1 + ‖η‖) ^ q * ε * f k) *
            ((CA * (1 + ‖η‖) ^ (-(M + N + q))) * (CB * (1 + ‖η - m‖) ^ (-M))) := by
          apply mul_le_mul h0 _ (by positivity) (by positivity)
          exact mul_le_mul h1 h2 (norm_nonneg _) (mul_nonneg hCA0 (rpow_nonneg hP.le _))
      _ = (K1 * CA * CB * f k * ε) *
            (((1 + ‖η‖) ^ q * (1 + ‖η‖) ^ (-(M + N + q))) * (1 + ‖η - m‖) ^ (-M)) := by ring
      _ = (K1 * CA * CB * f k * ε) * ((1 + ‖η‖) ^ (-(M + N)) * (1 + ‖η - m‖) ^ (-M)) := by rw [hq]
      _ ≤ (K1 * CA * CB * f k * ε) * ((1 + ‖m‖) ^ (-M) * (1 + ‖η‖) ^ (-N)) :=
          mul_le_mul_of_nonneg_left hconv (by positivity)
      _ = _ := by ring
  have hDint : Integrable D := by
    refine ((integrable_weight_sub hN 0).const_mul _).mono' ?_ (Filter.Eventually.of_forall hD)
    exact (((Complex.measurable_ofReal.comp ((hfm.comp (measurable_const_add k)).sub
      measurable_const)).aestronglyMeasurable).mul hAc'.aestronglyMeasurable)
  have hsplit : locCov f A A k (k + m) - (f k : ℂ) * corrP A m = ∫ η, D η := by
    rw [locCov_shift]
    have e : (fun η => (f (k + η) : ℂ) * A η * conj (A (η - m))) =
        fun η => D η + (f k : ℂ) * (A η * conj (A (η - m))) := by
      funext η; simp only [D]; push_cast; ring
    rw [e, integral_add hDint (hAA.const_mul _), integral_const_mul, corrP]
    ring
  rw [hsplit]
  have := norm_integral_le_weight hN 0 hD
  calc _ ≤ _ := this
    _ = K1 * CA * CB * I * f k * ε * (1 + ‖m‖) ^ (-M) := by ring

/-- `lem_locstat` with the mean value step `hsh` as input. -/
theorem lem_locstat_of_shift (hc : 0 < c) (hlow : ∀ ω, c * (1 + ‖ω‖) ^ (-s) ≤ f ω)
    (hup : ∀ ω, f ω ≤ C * (1 + ‖ω‖) ^ (-s)) (hfm : Measurable f) {K1 : ℝ} (hK1 : 0 ≤ K1)
    (hsh : ∀ k η : V, |f (k + η) - f k| ≤ K1 * (1 + ‖η‖) ^ (|s| + 2) * (1 + ‖k‖) ^ (-1 : ℝ) * f k)
    {A : V → ℂ} (hA : RapidDecay A) (hAc : Continuous A) (hA0 : ∃ η, A η ≠ 0) {M : ℝ} (hM : 0 ≤ M) :
    ∃ K, ∀ k m, |corrSq f A k m - rhoSq A m| ≤ K * (1 + ‖m‖) ^ (-M) * (1 + ‖k‖) ^ (-1 : ℝ) := by
  have hfpos' : ∀ x, 0 < f x := fun x =>
    lt_of_lt_of_le (mul_pos hc (rpow_pos_of_pos (by positivity) _)) (hlow x)
  have hC : 0 < C := by
    have h1 := (hlow 0).trans (hup 0)
    have hp : 0 < (1 + ‖(0 : V)‖) ^ (-s) := rpow_pos_of_pos (by positivity) _
    nlinarith
  have hf : AEStronglyMeasurable f := hfm.aestronglyMeasurable
  set q := |s| + 2
  have hq0 : 0 ≤ q := by positivity
  set M' := M + q + 2 * |s|
  have hM' : 0 ≤ M' := by positivity
  obtain ⟨a, b, ha, hb, hab⟩ := locVar_asymp hc hlow hup hf hA hAc hA0
  obtain ⟨K2, hK2⟩ := locCov_shift_sub_le_of_shift hc hlow hup hfm hK1 hsh hA hAc hM'
  obtain ⟨KP, hKP⟩ := corrP_decay hA hM'
  obtain ⟨η₀, hη₀⟩ := hA0
  set P0 := ∫ η, ‖A η‖ ^ 2
  have hP0 : 0 < P0 := by
    have := integral_weight_normSq_pos hA hAc hη₀ 0
    simpa using this
  have hK2' : 0 ≤ K2 := by
    have h := (norm_nonneg _).trans (hK2 0 0)
    have : 0 < f 0 * (1 + ‖(0:V)‖) ^ (-1 : ℝ) * (1 + ‖(0:V)‖) ^ (-M') := by
      have := hfpos' 0; positivity
    by_contra hneg; push Not at hneg
    nlinarith [mul_pos (neg_pos.2 hneg) this]
  have hKP' : 0 ≤ KP := by
    have h := (norm_nonneg _).trans (hKP 0)
    simp at h; exact h
  set Ccc := C / c
  set ccc := c / C
  have hCcc : 0 < Ccc := div_pos hC hc
  have hccc : 0 < ccc := div_pos hc hC
  set K3 := K2 * b * Ccc + P0 * (K2 * Ccc + P0 * K1)
  set wl0 := a * (a * ccc)
  have hwl0 : 0 < wl0 := by positivity
  refine ⟨(K2 * (K2 + 2 * KP)) / wl0 + KP ^ 2 * K3 / (wl0 * P0 ^ 2), fun k m => ?_⟩
  -- notation
  set μ := 1 + ‖m‖
  have hμ : 1 ≤ μ := by simp [μ]
  have hμ0 : 0 < μ := by linarith
  set ε := (1 + ‖k‖) ^ (-1 : ℝ)
  have hε : 0 ≤ ε := rpow_nonneg (by positivity) _
  have hε1 : ε ≤ 1 := rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg k]) (by norm_num)
  set F := f k
  have hF : 0 < F := hfpos' k
  have hFne : F ≠ 0 := hF.ne'
  have hFne' : (F : ℂ) ≠ 0 := by exact_mod_cast hFne
  have hpow : ∀ x y : ℝ, μ ^ x * μ ^ y = μ ^ (x + y) := fun x y => (rpow_add hμ0 x y).symm
  have hmono : ∀ x y : ℝ, x ≤ y → μ ^ x ≤ μ ^ y := fun x y h => rpow_le_rpow_of_exponent_le hμ h
  have hμpos : ∀ x : ℝ, 0 < μ ^ x := fun x => rpow_pos_of_pos hμ0 x
  -- basic estimates
  set Sg := locCov f A A k (k + m)
  set vk := locVar f A k
  set vkm := locVar f A (k + m)
  have hvk : a * F ≤ vk := (hab k).1
  have hvk' : vk ≤ b * F := (hab k).2
  have hvkm : a * f (k + m) ≤ vkm := (hab (k + m)).1
  have hvkm' : vkm ≤ b * f (k + m) := (hab (k + m)).2
  have hfkm_up : f (k + m) ≤ Ccc * μ ^ |s| * F := by
    have := peetre_upper_abs hc hlow hup (k + m) k
    rwa [add_sub_cancel_left] at this
  have hfkm_lo : ccc * μ ^ (-|s|) * F ≤ f (k + m) := by
    have := peetre_lower_abs hc hlow hup (k + m) k
    rwa [add_sub_cancel_left] at this
  have hεkm : (1 + ‖k + m‖) ^ (-1 : ℝ) ≤ μ * ε := by
    have := peetre_rpow_abs (k + m) k 1
    rwa [add_sub_cancel_left, abs_one, rpow_one] at this
  -- `X = Σ/F` close to `P(m)`
  have hX : ‖Sg / F - corrP A m‖ ≤ K2 * ε * μ ^ (-M') := by
    have h := hK2 k m
    rw [show Sg / F - corrP A m = (Sg - (F : ℂ) * corrP A m) / F by field_simp, norm_div,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hF, div_le_iff₀ hF]
    calc _ ≤ _ := h
      _ = _ := by ring
  have hPm : ‖corrP A m‖ ≤ KP * μ ^ (-M') := hKP m
  -- `Y = v_k / F` close to `P0`
  have hY : |vk / F - P0| ≤ K2 * ε := by
    have h := hK2 k 0
    rw [add_zero, locCov_self, corrP_zero] at h
    simp only [norm_zero, add_zero, one_rpow, mul_one] at h
    rw [show vk / F - P0 = (vk - F * P0) / F by field_simp, abs_div, abs_of_pos hF, div_le_iff₀ hF]
    have : ‖((vk : ℝ) : ℂ) - (F : ℂ) * ((P0 : ℝ) : ℂ)‖ = |vk - F * P0| := by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    rw [this] at h
    linarith
  -- `Z = v_{k+m} / F` close to `P0`
  have hZ : |vkm / F - P0| ≤ (K2 * Ccc + P0 * K1) * ε * μ ^ q := by
    have h := hK2 (k + m) 0
    rw [add_zero, locCov_self, corrP_zero] at h
    simp only [norm_zero, add_zero, one_rpow, mul_one] at h
    have : ‖((vkm : ℝ) : ℂ) - (f (k + m) : ℂ) * ((P0 : ℝ) : ℂ)‖ = |vkm - f (k + m) * P0| := by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    rw [this] at h
    have h2 := hsh k m
    have e : vkm / F - P0 = (vkm - f (k + m) * P0) / F + P0 * ((f (k + m) - F) / F) := by
      field_simp; ring
    rw [e]
    have t1 : |(vkm - f (k + m) * P0) / F| ≤ K2 * Ccc * ε * μ ^ q := by
      rw [abs_div, abs_of_pos hF, div_le_iff₀ hF]
      calc |vkm - f (k + m) * P0| ≤ K2 * f (k + m) * (1 + ‖k + m‖) ^ (-1 : ℝ) := h
        _ ≤ K2 * (Ccc * μ ^ |s| * F) * (μ * ε) := by
            apply mul_le_mul (mul_le_mul_of_nonneg_left hfkm_up hK2') hεkm
              (rpow_nonneg (by positivity) _) (by positivity)
        _ = K2 * Ccc * ε * (μ ^ |s| * μ ^ (1 : ℝ)) * F := by rw [rpow_one]; ring
        _ ≤ K2 * Ccc * ε * μ ^ q * F := by
            rw [hpow]
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
              (hmono _ _ (show |s| + 1 ≤ |s| + 2 by linarith))
              (mul_nonneg (mul_nonneg hK2' hCcc.le) hε)) hF.le
    have t2 : |P0 * ((f (k + m) - F) / F)| ≤ P0 * K1 * ε * μ ^ q := by
      rw [abs_mul, abs_of_pos hP0, abs_div, abs_of_pos hF]
      have : |f (k + m) - F| / F ≤ K1 * μ ^ q * ε := by
        rw [div_le_iff₀ hF]; exact h2
      calc P0 * (|f (k + m) - F| / F) ≤ P0 * (K1 * μ ^ q * ε) :=
            mul_le_mul_of_nonneg_left this hP0.le
        _ = _ := by ring
    calc _ ≤ _ := abs_add_le _ _
      _ ≤ K2 * Ccc * ε * μ ^ q + P0 * K1 * ε * μ ^ q := add_le_add t1 t2
      _ = _ := by ring
  -- the quotient
  set X := Sg / F
  set Y := vk / F
  set Z := vkm / F
  have hYlo : a ≤ Y := by rw [le_div_iff₀ hF]; exact hvk
  have hZlo : a * ccc * μ ^ (-|s|) ≤ Z := by
    rw [le_div_iff₀ hF]
    calc a * ccc * μ ^ (-|s|) * F = a * (ccc * μ ^ (-|s|) * F) := by ring
      _ ≤ a * f (k + m) := mul_le_mul_of_nonneg_left hfkm_lo ha.le
      _ ≤ vkm := hvkm
  have hZup : Z ≤ b * Ccc * μ ^ |s| := by
    rw [div_le_iff₀ hF]
    calc vkm ≤ b * f (k + m) := hvkm'
      _ ≤ b * (Ccc * μ ^ |s| * F) := mul_le_mul_of_nonneg_left hfkm_up hb.le
      _ = _ := by ring
  have hwl : wl0 * μ ^ (-|s|) ≤ Y * Z := by
    calc wl0 * μ ^ (-|s|) = a * (a * ccc * μ ^ (-|s|)) := by ring
      _ ≤ Y * Z := mul_le_mul hYlo hZlo (by positivity) (by linarith)
  have hcorr : corrSq f A k m = ‖X‖ ^ 2 / (Y * Z) := by
    show ‖Sg‖ ^ 2 / (vk * vkm) = _
    simp only [X, Y, Z, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hF]
    have hvk0 : 0 < vk := lt_of_lt_of_le (mul_pos ha hF) hvk
    have hvkm0 : 0 < vkm := lt_of_lt_of_le (mul_pos ha (hfpos' _)) hvkm
    field_simp
  have hrho : rhoSq A m = ‖corrP A m‖ ^ 2 / P0 ^ 2 := rfl
  rw [hcorr, hrho]
  -- the three inputs of `abs_div_sub_div_le`
  have hQ1 : |‖X‖ ^ 2 - ‖corrP A m‖ ^ 2| ≤ K2 * (K2 + 2 * KP) * ε * μ ^ (-M') := by
    have hXn : ‖X‖ ≤ ‖corrP A m‖ + K2 * ε * μ ^ (-M') := by
      have := norm_sub_norm_le X (corrP A m); linarith
    have hμM : μ ^ (-M') ≤ 1 := rpow_le_one_of_one_le_of_nonpos hμ (by linarith)
    have e : ‖X‖ ^ 2 - ‖corrP A m‖ ^ 2 = (‖X‖ - ‖corrP A m‖) * (‖X‖ + ‖corrP A m‖) := by ring
    rw [e, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ‖X‖ + ‖corrP A m‖)]
    have h1 : |‖X‖ - ‖corrP A m‖| ≤ K2 * ε * μ ^ (-M') :=
      (abs_norm_sub_norm_le _ _).trans hX
    have h2 : ‖X‖ + ‖corrP A m‖ ≤ K2 + 2 * KP := by
      have hεμ : K2 * ε * μ ^ (-M') ≤ K2 := by
        calc K2 * ε * μ ^ (-M') ≤ K2 * 1 * 1 := by gcongr
          _ = K2 := by ring
      have hPm' : ‖corrP A m‖ ≤ KP := hPm.trans (by
        calc KP * μ ^ (-M') ≤ KP * 1 := mul_le_mul_of_nonneg_left hμM hKP'
          _ = KP := mul_one _)
      linarith
    calc |‖X‖ - ‖corrP A m‖| * (‖X‖ + ‖corrP A m‖) ≤ (K2 * ε * μ ^ (-M')) * (K2 + 2 * KP) :=
          mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = _ := by ring
  have hQ2 : ‖corrP A m‖ ^ 2 ≤ KP ^ 2 * μ ^ (-M') := by
    have hμM : μ ^ (-M') ≤ 1 := rpow_le_one_of_one_le_of_nonpos hμ (by linarith)
    calc ‖corrP A m‖ ^ 2 ≤ (KP * μ ^ (-M')) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hPm 2
      _ = KP ^ 2 * (μ ^ (-M') * μ ^ (-M')) := by ring
      _ ≤ KP ^ 2 * (μ ^ (-M') * 1) := by gcongr
      _ = KP ^ 2 * μ ^ (-M') := by ring
  have hQ3 : |Y * Z - P0 ^ 2| ≤ K3 * ε * μ ^ (q + |s|) := by
    have e : Y * Z - P0 ^ 2 = (Y - P0) * Z + P0 * (Z - P0) := by ring
    rw [e]
    have hZ0 : 0 ≤ Z := le_trans (by positivity) hZlo
    calc |(Y - P0) * Z + P0 * (Z - P0)| ≤ |Y - P0| * Z + P0 * |Z - P0| := by
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_mul, abs_of_nonneg hZ0, abs_of_pos hP0]
      _ ≤ (K2 * ε) * (b * Ccc * μ ^ |s|) + P0 * ((K2 * Ccc + P0 * K1) * ε * μ ^ q) := by
          gcongr
      _ ≤ (K2 * ε) * (b * Ccc * μ ^ (q + |s|)) +
            P0 * ((K2 * Ccc + P0 * K1) * ε * μ ^ (q + |s|)) := by
          have hc1 : 0 ≤ K2 * Ccc + P0 * K1 := by positivity
          refine add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (hmono _ _ (by linarith)) (by positivity)) (mul_nonneg hK2' hε))
            (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (hmono _ _ (by linarith [abs_nonneg s])) (mul_nonneg hc1 hε)) hP0.le)
      _ = _ := by simp only [K3]; ring
  -- powers of `μ`
  set t := μ ^ (-M)
  set u := μ ^ |s|
  set v := μ ^ q
  have hu1 : 1 ≤ u := one_le_rpow hμ (abs_nonneg s)
  have hv1 : 1 ≤ v := one_le_rpow hμ hq0
  have ht0 : 0 < t := hμpos _
  have eM' : μ ^ (-M') = t * v⁻¹ * u⁻¹ * u⁻¹ := by
    simp only [t, u, v, ← rpow_neg hμ0.le, hpow]
    congr 1; simp only [M']; ring
  have es : μ ^ (-|s|) = u⁻¹ := rpow_neg hμ0.le _
  have eqs : μ ^ (q + |s|) = v * u := by rw [← hpow]
  rw [eM'] at hQ1 hQ2
  rw [eqs] at hQ3
  rw [es] at hwl
  have hmain := abs_div_sub_div_le (u := ‖X‖ ^ 2) (u₀ := ‖corrP A m‖ ^ 2) (w := Y * Z) (w₀ := P0 ^ 2)
    (wl := wl0 * u⁻¹) (by positivity) hwl (by positivity) hQ1 (sq_nonneg _) hQ2 hQ3
  refine hmain.trans ?_
  have hvu : v⁻¹ * u⁻¹ ≤ 1 := by
    have h1 : v⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hv1
    have h2 : u⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hu1
    calc v⁻¹ * u⁻¹ ≤ 1 * 1 := mul_le_mul h1 h2 (by positivity) zero_le_one
      _ = 1 := one_mul 1
  have hu0 : 0 < u := by linarith
  have hv0 : 0 < v := by linarith
  have e1 : K2 * (K2 + 2 * KP) * ε * (t * v⁻¹ * u⁻¹ * u⁻¹) / (wl0 * u⁻¹) =
      (K2 * (K2 + 2 * KP) / wl0) * t * ε * (v⁻¹ * u⁻¹) := by
    field_simp
  have e2 : KP ^ 2 * (t * v⁻¹ * u⁻¹ * u⁻¹) * (K3 * ε * (v * u)) / (wl0 * u⁻¹ * P0 ^ 2) =
      KP ^ 2 * K3 / (wl0 * P0 ^ 2) * t * ε := by
    field_simp
  rw [e1, e2]
  have hA1 : 0 ≤ K2 * (K2 + 2 * KP) / wl0 * t * ε := by positivity
  have : (K2 * (K2 + 2 * KP) / wl0) * t * ε * (v⁻¹ * u⁻¹) ≤ (K2 * (K2 + 2 * KP) / wl0) * t * ε := by
    calc _ ≤ (K2 * (K2 + 2 * KP) / wl0) * t * ε * 1 := mul_le_mul_of_nonneg_left hvu hA1
      _ = _ := mul_one _
  linarith

/-- **Lemma `lem:locstat` (Local stationarity), with the gradient bound only on `{|ω| > R₀}`.** -/
theorem lem_locstat_local (hc : 0 < c) (hlow : ∀ ω, c * (1 + ‖ω‖) ^ (-s) ≤ f ω)
    (hup : ∀ ω, f ω ≤ C * (1 + ‖ω‖) ^ (-s)) (hfm : Measurable f) {R₀ : ℝ} (hR₀ : 0 ≤ R₀)
    (hfd : ∀ ω : V, R₀ < ‖ω‖ → DifferentiableAt ℝ f ω)
    (hL : ∀ ω : V, R₀ < ‖ω‖ → ‖fderiv ℝ f ω‖ ≤ L * (1 + ‖ω‖) ^ (-1 : ℝ) * f ω)
    {A : V → ℂ} (hA : RapidDecay A) (hAc : Continuous A) (hA0 : ∃ η, A η ≠ 0) {M : ℝ} (hM : 0 ≤ M) :
    ∃ K, ∀ k m, |corrSq f A k m - rhoSq A m| ≤ K * (1 + ‖m‖) ^ (-M) * (1 + ‖k‖) ^ (-1 : ℝ) := by
  obtain ⟨K1, hK1, hsh⟩ := f_shift_sub_le_local hc hlow hup hR₀ hfd hL
  exact lem_locstat_of_shift hc hlow hup hfm hK1 hsh hA hAc hA0 hM

/-- **Lemma `lem:locstat` (Local stationarity).** For every `M ≥ 0` there is `K` with
`| |r_{k,k+m}|² - |ρ(m)|² | ≤ K (1+|m|)^{-M} (1+|k|)^{-1}` for **all** `k, m`. -/
theorem lem_locstat (hc : 0 < c) (hlow : ∀ ω, c * (1 + ‖ω‖) ^ (-s) ≤ f ω)
    (hup : ∀ ω, f ω ≤ C * (1 + ‖ω‖) ^ (-s)) (hfd : Differentiable ℝ f)
    (hL : ∀ ω, ‖fderiv ℝ f ω‖ ≤ L * (1 + ‖ω‖) ^ (-1 : ℝ) * f ω)
    {A : V → ℂ} (hA : RapidDecay A) (hAc : Continuous A) (hA0 : ∃ η, A η ≠ 0) {M : ℝ} (hM : 0 ≤ M) :
    ∃ K, ∀ k m, |corrSq f A k m - rhoSq A m| ≤ K * (1 + ‖m‖) ^ (-M) * (1 + ‖k‖) ^ (-1 : ℝ) := by
  exact lem_locstat_local hc hlow hup hfd.continuous.measurable le_rfl (fun ω _ => hfd ω) (fun ω _ => hL ω)
    hA hAc hA0 hM

end Stat

end GaussianLean

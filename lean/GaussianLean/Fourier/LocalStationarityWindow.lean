import Mathlib
import GaussianLean.Fourier.LocalStationarity
import GaussianLean.Fourier.WindowAutocorrelation

/-!
# Lemma `lem:locstat` (Local stationarity), in the paper's form
(paper: Lemma `lem:locstat`)

The paper: with `r_{kℓ} = Σ_{kℓ}/√(v_k v_ℓ)`, for every `M` there is `C_M` with
`||r_{k,k+m}|² - |ρ_χ(m)|²| ≤ C_M (1+|m|)^{-M} |k|^{-1}` for `k ∈ Λ \ {0}`, `m ∈ Λ`, where
`ρ_χ(m) = ∫ χ²(t) e^{-im·t} dt / ∫ χ²`, `χ ∈ C_c^∞` real, `χ ≢ 0`, and `f ≍ (1+|ω|)^{-2β}` with
`|∇ log f(ω)| ≤ C|ω|^{-1}` on `|ω| ≥ 1` (Assumptions `ass:A`, `ass:B`).

`lem_locstat_paper` combines `lem_locstat_local` (`ρ` defined through `χ̂`) with the Parseval
identification `rhoSq_paperFT_ofReal` (`Fourier.WindowAutocorrelation`). Differences in form: the gradient hypothesis is
`‖∇f(ω)‖ ≤ L|ω|^{-1} f(ω)` for `|ω| > 1` (the paper's `|∇ log f| ≤ C|ω|^{-1}`, on the open set); the
conclusion holds for all `k ≠ 0` and `m` in `ℝ^d` (in particular on the lattice `Λ`); `s = 2β` is any real.
-/

open Real MeasureTheory Complex
open scoped RealInnerProductSpace ComplexConjugate

noncomputable section

set_option linter.unusedSectionVars false

namespace GaussianLean

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- `∫|χ̂|² = (2π)^n ∫ χ²` for a real taper (Parseval, from `corrP_paperFT` at `m = 0`). -/
lemma sl_parseval_real {χ : V → ℝ} (hc : Continuous χ) (hi : Integrable χ)
    (hF : Integrable (paperFT fun t => (χ t : ℂ))) :
    ∫ η, ‖paperFT (fun t => (χ t : ℂ)) η‖ ^ 2 = (2 * π) ^ Module.finrank ℝ V * ∫ t, χ t ^ 2 := by
  have hcC : Continuous fun t => (χ t : ℂ) := Complex.continuous_ofReal.comp hc
  have hiC : Integrable fun t => (χ t : ℂ) := hi.ofReal
  have hsq : ∀ t, (χ t : ℂ) * conj (χ t : ℂ) = ((χ t ^ 2 : ℝ) : ℂ) := fun t => by
    rw [Complex.conj_ofReal]; push_cast; ring
  have hP0 := corrP_paperFT hcC hiC hF 0
  rw [corrP_zero] at hP0
  simp only [hsq, inner_zero_right, Complex.ofReal_zero, neg_zero, zero_mul, Complex.exp_zero, one_mul,
    integral_complex_ofReal] at hP0
  exact_mod_cast hP0

/-- **Lemma `lem:locstat` (Local stationarity), paper form.** -/
theorem lem_locstat_paper {χ : V → ℝ} (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ) (hs : HasCompactSupport χ) (hχ0 : ∃ t, χ t ≠ 0)
    {f : V → ℝ} {c C s L : ℝ} (hc : 0 < c) (hlow : ∀ ω, c * (1 + ‖ω‖) ^ (-s) ≤ f ω)
    (hup : ∀ ω, f ω ≤ C * (1 + ‖ω‖) ^ (-s)) (hfm : Measurable f)
    (hfd : ∀ ω : V, 1 < ‖ω‖ → DifferentiableAt ℝ f ω)
    (hL : ∀ ω : V, 1 < ‖ω‖ → ‖fderiv ℝ f ω‖ ≤ L * ‖ω‖ ^ (-1 : ℝ) * f ω) {M : ℝ} (hM : 0 ≤ M) :
    ∃ K, ∀ k m : V, k ≠ 0 →
      |corrSq f (paperFT fun t => (χ t : ℂ)) k m -
          ‖∫ t, ((χ t ^ 2 : ℝ) : ℂ) * cexp (-(↑⟪m, t⟫ : ℂ) * I)‖ ^ 2 / (∫ t, χ t ^ 2) ^ 2| ≤
        K * (1 + ‖m‖) ^ (-M) * ‖k‖ ^ (-1 : ℝ) := by
  set A := paperFT fun t => (χ t : ℂ)
  have hχC : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun t => (χ t : ℂ)) := Complex.ofRealCLM.contDiff.comp hχ
  have hsC : HasCompactSupport (fun t => (χ t : ℂ)) := hs.comp_left Complex.ofReal_zero
  have hcont : Continuous χ := hχ.continuous
  have hint : Integrable χ := hcont.integrable_of_hasCompactSupport hs
  have hA : RapidDecay A := paperFT_rapidDecay hχC hsC
  have hAc : Continuous A := (contDiff_paperFT hχC hsC).continuous
  have hAi : Integrable A := hA.integrable hAc.aestronglyMeasurable
  have hA0 : ∃ η, A η ≠ 0 := by
    by_contra hall
    push Not at hall
    obtain ⟨t0, ht0⟩ := hχ0
    have hpos : 0 < ∫ t, χ t ^ 2 :=
      Continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero (f := fun t => χ t ^ 2) (hcont.pow 2)
        (hs.comp_left (g := fun x : ℝ => x ^ 2) (by norm_num)) (fun t => sq_nonneg _) (pow_ne_zero 2 ht0)
    have h := sl_parseval_real hcont hint hAi
    have h0 : (2 * π) ^ Module.finrank ℝ V * ∫ t, χ t ^ 2 = 0 := by
      rw [← h]; simp [A, hall]
    exact (mul_pos (by positivity) hpos).ne' h0
  have hf0 : ∀ ω, 0 ≤ f ω := fun ω => le_trans (by positivity) (hlow ω)
  have hL' : ∀ ω : V, 1 < ‖ω‖ → ‖fderiv ℝ f ω‖ ≤ (2 * max L 0) * (1 + ‖ω‖) ^ (-1 : ℝ) * f ω := by
    intro ω hω
    refine (hL ω hω).trans ?_
    have h1 : ‖ω‖ ^ (-1 : ℝ) ≤ 2 * (1 + ‖ω‖) ^ (-1 : ℝ) := by
      rw [Real.rpow_neg_one, Real.rpow_neg_one]
      have hp : 0 < ‖ω‖ := by linarith
      rw [inv_le_iff_one_le_mul₀ hp]
      have : 0 < 1 + ‖ω‖ := by linarith
      field_simp
      linarith
    have hm : L ≤ max L 0 := le_max_left _ _
    have hpow : 0 ≤ ‖ω‖ ^ (-1 : ℝ) := Real.rpow_nonneg (norm_nonneg _) _
    calc L * ‖ω‖ ^ (-1 : ℝ) * f ω ≤ max L 0 * ‖ω‖ ^ (-1 : ℝ) * f ω :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hm hpow) (hf0 ω)
      _ ≤ max L 0 * (2 * (1 + ‖ω‖) ^ (-1 : ℝ)) * f ω :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (le_max_right _ _)) (hf0 ω)
      _ = _ := by ring
  obtain ⟨K, hK⟩ := lem_locstat_local hc hlow hup hfm zero_le_one hfd hL' hA hAc hA0 hM
  refine ⟨max K 0, fun k m hk => ?_⟩
  rw [← rhoSq_paperFT_ofReal hcont hint hAi m]
  refine (hK k m).trans ?_
  have hk0 : 0 < ‖k‖ := norm_pos_iff.2 hk
  have hkk : (1 + ‖k‖) ^ (-1 : ℝ) ≤ ‖k‖ ^ (-1 : ℝ) := by
    rw [Real.rpow_neg_one, Real.rpow_neg_one]
    exact inv_anti₀ hk0 (by linarith)
  have hmM : 0 ≤ (1 + ‖m‖) ^ (-M) := by positivity
  have hk1 : 0 ≤ (1 + ‖k‖) ^ (-1 : ℝ) := by positivity
  calc K * (1 + ‖m‖) ^ (-M) * (1 + ‖k‖) ^ (-1 : ℝ) ≤ max K 0 * (1 + ‖m‖) ^ (-M) * (1 + ‖k‖) ^ (-1 : ℝ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hmM) hk1
    _ ≤ _ := mul_le_mul_of_nonneg_left hkk (mul_nonneg (le_max_right _ _) hmM)

end GaussianLean

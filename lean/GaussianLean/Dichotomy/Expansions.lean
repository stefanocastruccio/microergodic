import Mathlib
import GaussianLean.Fourier.Smoothing
import GaussianLean.Fourier.Localization
import GaussianLean.Lattice.Peetre

/-!
# Theorem `thm:dichotomy`, assembly III: expansions of the localized variances from symbol bounds
(paper: *The diagonal entries*: "Multiply each homogeneous term by `1 - η₀` …
The results are bounded and … satisfy the symbol bounds of Lemma `lem:smooth`, which gives their contribution
`‖χ̂‖² {…} |k|^{-2β-γ_j} + O(|k|^{-2β-γ_j-2})`. The rest of `f' - f` is bounded by `C|ω|^{-2β-γ_{J+1}}` on
`{|ω| ≥ 1}` by (B1), and by a constant on `{|ω| < 1}`. Lemma `lem:peetre` … bound its contribution … by
`C|k|^{-2β-γ_{J+1}}`.")

For a window `A = χ̂` of a real taper `χ ∈ C_c^∞` and `v_g(k) = locVar g A k = ∫ g(ω)|A(ω-k)|² dω`:
* `SymbolBounds p s`: `p` is `C²`, bounded, with `‖Dp(ω)‖ ≤ C(1+|ω|)^{-s-1}` and `‖D²p(ω)‖ ≤ C(1+|ω|)^{-s-2}` — the
  hypothesis of Lemma `lem:smooth` (global form, as in `GaussianLean/Fourier/Smoothing.lean`);
* `locVar_symbol`: `|v_p(k) - P p(k)| ≤ K (1+|k|)^{-s-2}`, `P = ∫|A|²` (Lemma `lem:smooth`);
* `abs_locVar_le_of_weight`: `|g| ≤ K(1+|ω|)^{-t}` ⇒ `|v_g(k)| ≤ K'(1+|k|)^{-t}` (Lemma `lem:peetre`);
* `locVar_expansion`: for `g = ∑_{i ∈ s} a_i q_i + r` with `q_i` satisfying symbol bounds of order `σ_i` and
  `|r| ≤ K(1+|ω|)^{-t}`: `|v_g(k) - P ∑ a_i q_i(k)| ≤ ∑_i K_i (1+|k|)^{-σ_i-2} + K_r(1+|k|)^{-t}`.
-/

open Real MeasureTheory Complex
open scoped ComplexConjugate

noncomputable section

set_option linter.unusedSectionVars false

namespace GaussianLean

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- The hypothesis of Lemma `lem:smooth` (global symbol bounds of order `s` for a bounded `C²` function). -/
def SymbolBounds (p : V → ℝ) (s : ℝ) : Prop :=
  ContDiff ℝ 2 p ∧ (∃ C₀, ∀ ω, |p ω| ≤ C₀) ∧
    (∃ C₁, ∀ ω, ‖fderiv ℝ p ω‖ ≤ C₁ * (1 + ‖ω‖) ^ (-(s + 1))) ∧
    (∃ C₂, ∀ ω, ‖fderiv ℝ (fderiv ℝ p) ω‖ ≤ C₂ * (1 + ‖ω‖) ^ (-(s + 2)))

lemma locVar_eq_smoothed (g : V → ℝ) (A : V → ℂ) (k : V) :
    locVar g A k = smoothed g (fun η => ‖A η‖ ^ 2) k := by
  rw [smoothed_eq_shift]; rfl

/-- **Lemma `lem:smooth` for a localized variance**: for a real taper `χ ∈ C_c^∞` and `p` with symbol bounds of
order `s ≥ -1`, `|v_p(k) - P p(k)| ≤ K (1+|k|)^{-s-2}` for `k ≠ 0`, `P = ∫ |χ̂|²`. -/
theorem locVar_symbol {χ : V → ℝ} (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun t => (χ t : ℂ)))
    (hχs : HasCompactSupport (fun t => (χ t : ℂ))) {p : V → ℝ} {s : ℝ} (hs : 0 ≤ s + 1)
    (hp : SymbolBounds p s) :
    ∃ K : ℝ, ∀ k : V, 0 < ‖k‖ →
      |locVar p (paperFT (fun t => (χ t : ℂ))) k -
          (∫ η, ‖paperFT (fun t => (χ t : ℂ)) η‖ ^ 2) * p k| ≤ K * (1 + ‖k‖) ^ (-(s + 2)) := by
  obtain ⟨hW1, hWd, hWd', hWe⟩ := taperWindow_props hχ hχs
  obtain ⟨hp2, ⟨C₀, h0⟩, ⟨C₁, h1⟩, ⟨C₂, h2⟩⟩ := hp
  obtain ⟨⟨K, hK⟩, -⟩ := lem_smooth (g₂ := fun _ => (0 : ℝ)) (R := 0) (B := 0) hs hp2 h0 h1 h2
    aestronglyMeasurable_const (fun _ => by simp) (fun _ _ => rfl) hW1 hWd hWd' hWe
  refine ⟨K, fun k hk => ?_⟩
  have := hK k hk
  simp only [add_zero] at this
  rw [locVar_eq_smoothed]
  exact this

/-- **Lemma `lem:peetre` for a localized variance**: `|g| ≤ K(1+|ω|)^{-t}` ⇒ `|v_g(k)| ≤ K'(1+|k|)^{-t}`. -/
theorem abs_locVar_le_of_weight {A : V → ℂ} (hA : RapidDecay A) (hAc : Continuous A) {t K : ℝ}
    {g : V → ℝ} (hg : ∀ ω, |g ω| ≤ K * (1 + ‖ω‖) ^ (-t)) :
    ∃ K' : ℝ, ∀ k : V, |locVar g A k| ≤ K' * (1 + ‖k‖) ^ (-t) := by
  set J := ∫ η : V, (1 + ‖η‖) ^ |t| * ‖A η‖ ^ 2
  have hJ := integrable_weight_normSq hA hAc |t|
  refine ⟨K * J, fun k => ?_⟩
  have hK : 0 ≤ K := by
    have := (abs_nonneg _).trans (hg 0)
    exact nonneg_of_mul_nonneg_left this (rpow_pos_of_pos (by positivity) _)
  have hbound : ∀ ω, ‖g ω * ‖A (ω - k)‖ ^ 2‖ ≤
      K * (1 + ‖k‖) ^ (-t) * ((1 + ‖ω - k‖) ^ |t| * ‖A (ω - k)‖ ^ 2) := by
    intro ω
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg ‖A (ω - k)‖)]
    have hp := peetre_rpow_abs ω k t
    calc |g ω| * ‖A (ω - k)‖ ^ 2 ≤ K * (1 + ‖ω‖) ^ (-t) * ‖A (ω - k)‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (hg ω) (sq_nonneg _)
      _ ≤ K * ((1 + ‖ω - k‖) ^ |t| * (1 + ‖k‖) ^ (-t)) * ‖A (ω - k)‖ ^ 2 := by gcongr
      _ = _ := by ring
  have hint : Integrable (fun ω => K * (1 + ‖k‖) ^ (-t) * ((1 + ‖ω - k‖) ^ |t| * ‖A (ω - k)‖ ^ 2)) :=
    (hJ.comp_sub_right k).const_mul _
  unfold locVar
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le hint (Filter.Eventually.of_forall hbound)).trans (le_of_eq ?_)
  rw [integral_const_mul, integral_sub_right_eq_self (fun η => (1 + ‖η‖) ^ |t| * ‖A η‖ ^ 2) k]
  ring

/-- **Expansion of a localized variance.** Let `A = χ̂` for a real taper `χ ∈ C_c^∞`, `P = ∫|A|²`, and let
`g = ∑_{i ∈ s} a_i q_i + r` where each `q_i` has symbol bounds of order `σ_i ≥ -1` and `|r| ≤ K(1+|ω|)^{-t}`, `g`
measurable. Then `|v_g(k) - P ∑ a_i q_i(k)| ≤ ∑_{i∈s} K_i (1+|k|)^{-σ_i-2} + K_r (1+|k|)^{-t}` for `k ≠ 0`. -/
theorem locVar_expansion {χ : V → ℝ} (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun t => (χ t : ℂ)))
    (hχs : HasCompactSupport (fun t => (χ t : ℂ))) {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (q : ι → V → ℝ) (σ : ι → ℝ) (hσ : ∀ i, 0 ≤ σ i + 1) (hq : ∀ i, SymbolBounds (q i) (σ i))
    {g : V → ℝ} (hgm : AEStronglyMeasurable g) {t K : ℝ}
    (hr : ∀ ω, |g ω - ∑ i ∈ s, a i * q i ω| ≤ K * (1 + ‖ω‖) ^ (-t)) :
    ∃ Kq : ι → ℝ, ∃ Kr : ℝ, ∀ k : V, 0 < ‖k‖ →
      |locVar g (paperFT (fun t => (χ t : ℂ))) k -
          (∫ η, ‖paperFT (fun t => (χ t : ℂ)) η‖ ^ 2) * ∑ i ∈ s, a i * q i k| ≤
        ∑ i ∈ s, Kq i * (1 + ‖k‖) ^ (-(σ i + 2)) + Kr * (1 + ‖k‖) ^ (-t) := by
  set A := paperFT (fun t => (χ t : ℂ))
  set P := ∫ η, ‖A η‖ ^ 2
  have hAd : RapidDecay A := paperFT_rapidDecay hχ hχs
  have hAc : Continuous A := (contDiff_paperFT hχ hχs).continuous
  have hsym : ∀ i, ∃ K : ℝ, ∀ k : V, 0 < ‖k‖ → |locVar (q i) A k - P * q i k| ≤
      K * (1 + ‖k‖) ^ (-(σ i + 2)) := fun i => locVar_symbol hχ hχs (hσ i) (hq i)
  choose Kq hKq using hsym
  set r : V → ℝ := fun ω => g ω - ∑ i ∈ s, a i * q i ω
  obtain ⟨Kr, hKr⟩ := abs_locVar_le_of_weight hAd hAc (g := r) hr
  refine ⟨fun i => |a i| * Kq i, Kr, fun k hk => ?_⟩
  -- integrability
  have hA2 : Integrable (fun ω => ‖A (ω - k)‖ ^ 2) := by
    have h := integrable_weight_normSq hAd hAc 0
    simp only [Real.rpow_zero, one_mul] at h
    exact h.comp_sub_right k
  have hqi : ∀ i, Integrable (fun ω => a i * q i ω * ‖A (ω - k)‖ ^ 2) := by
    intro i
    obtain ⟨C₀, h0⟩ := (hq i).2.1
    refine hA2.bdd_mul (c := |a i| * C₀) ((hq i).1.continuous.aestronglyMeasurable.const_mul _)
      (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left (h0 ω) (abs_nonneg _)
  have hrint : Integrable (fun ω => r ω * ‖A (ω - k)‖ ^ 2) := by
    have hJ := integrable_weight_normSq hAd hAc |t|
    refine ((hJ.comp_sub_right k).const_mul (K * (1 + ‖k‖) ^ (-t))).mono'
      ((hgm.sub (Finset.aestronglyMeasurable_fun_sum s fun i _ =>
        (hq i).1.continuous.aestronglyMeasurable.const_mul _)).mul
        (by fun_prop : Continuous fun ω => ‖A (ω - k)‖ ^ 2).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg ‖A (ω - k)‖)]
    have hp := peetre_rpow_abs ω k t
    have hK : 0 ≤ K := by
      have := (abs_nonneg _).trans (hr 0)
      exact nonneg_of_mul_nonneg_left this (rpow_pos_of_pos (by positivity) _)
    calc |r ω| * ‖A (ω - k)‖ ^ 2 ≤ K * (1 + ‖ω‖) ^ (-t) * ‖A (ω - k)‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (hr ω) (sq_nonneg _)
      _ ≤ K * ((1 + ‖ω - k‖) ^ |t| * (1 + ‖k‖) ^ (-t)) * ‖A (ω - k)‖ ^ 2 := by gcongr
      _ = _ := by ring
  -- linearity
  have hlin : locVar g A k = ∑ i ∈ s, a i * locVar (q i) A k + locVar r A k := by
    unfold locVar
    rw [show (fun ω => g ω * ‖A (ω - k)‖ ^ 2) =
        fun ω => (∑ i ∈ s, a i * q i ω * ‖A (ω - k)‖ ^ 2) + r ω * ‖A (ω - k)‖ ^ 2 by
      funext ω; simp only [r]; rw [← Finset.sum_mul]; ring]
    rw [integral_add (integrable_finsetSum s fun i _ => hqi i) hrint, integral_finsetSum s fun i _ => hqi i]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← integral_const_mul]
    congr 1; funext ω; ring
  rw [hlin]
  have e : ∑ i ∈ s, a i * locVar (q i) A k + locVar r A k - P * ∑ i ∈ s, a i * q i k =
      ∑ i ∈ s, a i * (locVar (q i) A k - P * q i k) + locVar r A k := by
    rw [Finset.mul_sum]
    have : ∑ i ∈ s, a i * (locVar (q i) A k - P * q i k) =
        ∑ i ∈ s, a i * locVar (q i) A k - ∑ i ∈ s, P * (a i * q i k) := by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun i _ => ?_; ring
    rw [this]; ring
  rw [e]
  refine (abs_add_le _ _).trans (add_le_add ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun i _ => ?_)) (hKr k))
  rw [abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hKq i k hk) (abs_nonneg _)

end GaussianLean

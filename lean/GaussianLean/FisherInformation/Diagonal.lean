import Mathlib
import GaussianLean.Fourier.DiagonalEntries

/-!
# Fisher information of path observations V: diagonal entries of `𝒜` on the tapered cosines
(paper: proof of Theorem `thm:fisher`(a): "`⟨𝒜𝐞_k, 𝐞_k⟩ = v_{∂_Δ f}(k)/v_f(k) + O(|k|^{-M})` …
the expansion of `∂_Δ f` … gives `⟨𝒜𝐞_k,𝐞_k⟩ = {∂_Δ c_{j*}(k/|k|)/c_0(k/|k|)}|k|^{-γ_{j*}} + O(|k|^{-γ_{j*}-δ'})`")

The diagonal entries of `𝒜 = P M_{s_Δ} P` on the normalized tapered cosines are `Q_{∂_Δ f}(ψ_k)/Q_f(ψ_k)`, with
`∂_Δ f` of any sign (only `|∂_Δ f| ≤ K f` is assumed). We reduce to the comparison of two elliptic densities
(`LFDiagonal.diag_asymptotics`) by the **perturbation `f' = f + ε ∂_Δ f`** with `ε |∂_Δ f| ≤ f/2`, for which
`Q_{f'}(ψ_k)/Q_f(ψ_k) - 1 = ε Q_{∂_Δ f}(ψ_k)/Q_f(ψ_k)` and `v_{f'} - v_f = ε v_{∂_Δ f}`:

* `cosDiag_add_smul`, `locVar_add_smul`: linearity of `Q_·(ψ_k)` and `v_·(k)`;
* `fisher_diag_asymptotics`: if `v_f(k) = P c₀(k)|k|^{-s} + O(|k|^{-s-δ})` and
  `v_{∂_Δ f}(k) = P Δ(k)|k|^{-s-γ} + O(|k|^{-s-γ-δ})` (Lemma `lem:smooth` applied to the cut-off jet terms of `f` and
  of `∂_Δ f`), then `Q_{∂_Δ f}(ψ_k)/Q_f(ψ_k) = (Δ(k)/c₀(k))|k|^{-γ} + O(|k|^{-γ-δ})`.
-/

open Real MeasureTheory Complex
open scoped ComplexConjugate

noncomputable section

set_option linter.unusedSectionVars false

namespace GaussianLean

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

variable {f : V → ℝ} {c C s : ℝ}

/-- Integrability of `g |ψ̂_k|²` for `|g| ≤ K f`. -/
lemma fi_integrable_mul_normSq_cosHat {g : V → ℝ} (hgm : AEStronglyMeasurable g) {Kg : ℝ}
    (hg : ∀ ω, |g ω| ≤ Kg * f ω) (hc : 0 < c) (hlow : ∀ ω, c * (1 + ‖ω‖) ^ (-s) ≤ f ω)
    (hup : ∀ ω, f ω ≤ C * (1 + ‖ω‖) ^ (-s)) {A : V → ℂ} (hA : RapidDecay A) (hAc : Continuous A) (k : V) :
    Integrable (fun ω => g ω * ‖cosHat A k ω‖ ^ 2) := by
  set A' : V → ℂ := fun η => A (-η)
  have hA' : RapidDecay A' := by
    intro M; obtain ⟨C, hC⟩ := hA M; exact ⟨C, fun w => by simpa [A', norm_neg] using hC (-w)⟩
  have hA'c : Continuous A' := hAc.comp continuous_neg
  have i1 := (integrable_g_mul hgm hg hc hlow hup hA hA hAc hAc k k).abs
  have i2 := (integrable_g_mul hgm hg hc hlow hup hA' hA' hA'c hA'c (-k) (-k)).abs
  have hmeas : AEStronglyMeasurable (fun ω => g ω * ‖cosHat A k ω‖ ^ 2) := by
    refine hgm.mul (Continuous.aestronglyMeasurable ?_)
    unfold cosHat
    fun_prop
  refine ((i1.add i2).const_mul (1 / 2)).mono' hmeas (Filter.Eventually.of_forall fun ω => ?_)
  have hb := norm_cosHat_le A k ω
  set a := ‖A (ω - k)‖
  set b := ‖(fun η => A (-η)) (ω - -k)‖
  have ha0 : 0 ≤ a := norm_nonneg _
  have hb0 : 0 ≤ b := norm_nonneg _
  have hsq : ‖cosHat A k ω‖ ^ 2 ≤ (1 / 2) * (a * a + b * b) := by
    have h0 : ‖cosHat A k ω‖ ^ 2 ≤ ((1 / 2) * (a + b)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hb 2
    nlinarith [sq_nonneg (a - b)]
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg ‖cosHat A k ω‖)]
  simp only [Pi.add_apply, abs_mul, abs_norm]
  calc |g ω| * ‖cosHat A k ω‖ ^ 2 ≤ |g ω| * ((1 / 2) * (a * a + b * b)) :=
        mul_le_mul_of_nonneg_left hsq (abs_nonneg _)
    _ = 1 / 2 * (|g ω| * (a * a) + |g ω| * (b * b)) := by ring

/-- `Q_{f + εg}(ψ_k) = Q_f(ψ_k) + ε Q_g(ψ_k)`. -/
theorem cosDiag_add_smul {g : V → ℝ} (hfm : AEStronglyMeasurable f) (hgm : AEStronglyMeasurable g) {Kg : ℝ}
    (hg : ∀ ω, |g ω| ≤ Kg * f ω) (hc : 0 < c) (hlow : ∀ ω, c * (1 + ‖ω‖) ^ (-s) ≤ f ω)
    (hup : ∀ ω, f ω ≤ C * (1 + ‖ω‖) ^ (-s)) {A : V → ℂ} (hA : RapidDecay A) (hAc : Continuous A)
    (ε : ℝ) (k : V) :
    cosDiag (fun ω => f ω + ε * g ω) A k = cosDiag f A k + ε * cosDiag g A k := by
  have hf1 : ∀ ω, |f ω| ≤ 1 * f ω := fun ω => by
    rw [one_mul, abs_of_nonneg (le_trans (by positivity) (hlow ω))]
  have i1 := fi_integrable_mul_normSq_cosHat hfm hf1 hc hlow hup hA hAc k
  have i2 := fi_integrable_mul_normSq_cosHat hgm hg hc hlow hup hA hAc k
  unfold cosDiag
  rw [← integral_const_mul, ← integral_add i1 (i2.const_mul ε)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
  simp only
  ring

/-- `v_{f + εg}(k) = v_f(k) + ε v_g(k)`. -/
theorem locVar_add_smul {g : V → ℝ} (hfm : AEStronglyMeasurable f) (hgm : AEStronglyMeasurable g) {Kg : ℝ}
    (hg : ∀ ω, |g ω| ≤ Kg * f ω) (hc : 0 < c) (hlow : ∀ ω, c * (1 + ‖ω‖) ^ (-s) ≤ f ω)
    (hup : ∀ ω, f ω ≤ C * (1 + ‖ω‖) ^ (-s)) {A : V → ℂ} (hA : RapidDecay A) (hAc : Continuous A)
    (ε : ℝ) (k : V) :
    locVar (fun ω => f ω + ε * g ω) A k = locVar f A k + ε * locVar g A k := by
  have hf1 : ∀ ω, |f ω| ≤ 1 * f ω := fun ω => by
    rw [one_mul, abs_of_nonneg (le_trans (by positivity) (hlow ω))]
  have i1 := integrable_g_mul hfm hf1 hc hlow hup hA hA hAc hAc k k
  have i2 := integrable_g_mul hgm hg hc hlow hup hA hA hAc hAc k k
  unfold locVar
  rw [← integral_const_mul, ← integral_add (i1.congr (Filter.Eventually.of_forall fun ω => by
      simp only [sq]))
    ((i2.congr (Filter.Eventually.of_forall fun ω => by simp only [sq])).const_mul ε)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
  simp only
  ring

/-- **Diagonal entries of `𝒜` on the tapered cosines.** Let `f` be even, measurable, elliptic, and `g` even,
measurable with `|g| ≤ K_g f` (`g = ∂_Δ f`, any sign). If `v_f(k) = P c₀(k)|k|^{-s} + O(|k|^{-s-δ})` and
`v_g(k) = P Δ(k)|k|^{-s-γ} + O(|k|^{-s-γ-δ})`, with `m ≤ c₀ ≤ c̄` and `|Δ| ≤ D`, then
`Q_g(ψ_k)/Q_f(ψ_k) = (Δ(k)/c₀(k))|k|^{-γ} + O(|k|^{-γ-δ})`. -/
theorem fisher_diag_asymptotics {g : V → ℝ} (hs : 0 ≤ s) (hc : 0 < c)
    (hlow : ∀ ω, c * (1 + ‖ω‖) ^ (-s) ≤ f ω) (hup : ∀ ω, f ω ≤ C * (1 + ‖ω‖) ^ (-s))
    (hfm : AEStronglyMeasurable f) (hgm : AEStronglyMeasurable g)
    (hfe : ∀ ω, f (-ω) = f ω) (hge : ∀ ω, g (-ω) = g ω) {Kg : ℝ} (hg : ∀ ω, |g ω| ≤ Kg * f ω)
    {A : V → ℂ} (hA : RapidDecay A) (hAc : Continuous A) (hA0 : ∃ η, A η ≠ 0)
    {P m cbar D γ δ E₁ E₂ K₁ : ℝ} (hP : 0 < P) (hm : 0 < m) (hγδ : 0 ≤ γ + δ)
    (c₀ Δ : V → ℝ) (hc₀ : ∀ k, m ≤ c₀ k) (hc₀' : ∀ k, c₀ k ≤ cbar) (hΔ : ∀ k, |Δ k| ≤ D)
    (hEf : ∀ k, K₁ ≤ ‖k‖ → |locVar f A k - P * c₀ k * ‖k‖ ^ (-s)| ≤ E₂ * ‖k‖ ^ (-s - δ))
    (hEg : ∀ k, K₁ ≤ ‖k‖ → |locVar g A k - P * Δ k * ‖k‖ ^ (-s - γ)| ≤ E₁ * ‖k‖ ^ (-s - γ - δ)) :
    ∃ R K : ℝ, ∀ k, R ≤ ‖k‖ →
      |cosDiag g A k / cosDiag f A k - Δ k / c₀ k * ‖k‖ ^ (-γ)| ≤ K * ‖k‖ ^ (-γ - δ) := by
  have hfpos : ∀ ω, 0 < f ω := fun ω =>
    lt_of_lt_of_le (mul_pos hc (rpow_pos_of_pos (by positivity) _)) (hlow ω)
  set ε : ℝ := 1 / (2 * (|Kg| + 1))
  have hε : 0 < ε := by positivity
  have hεg : ∀ ω, |ε * g ω| ≤ f ω / 2 := by
    intro ω
    rw [abs_mul, abs_of_pos hε]
    have h1 : |g ω| ≤ (|Kg| + 1) * f ω :=
      (hg ω).trans (mul_le_mul_of_nonneg_right (by linarith [le_abs_self Kg]) (hfpos ω).le)
    calc ε * |g ω| ≤ ε * ((|Kg| + 1) * f ω) := mul_le_mul_of_nonneg_left h1 hε.le
      _ = f ω / 2 := by simp only [ε]; field_simp
  set f' : V → ℝ := fun ω => f ω + ε * g ω
  have hlow' : ∀ ω, (c / 2) * (1 + ‖ω‖) ^ (-s) ≤ f' ω := by
    intro ω
    have := (abs_le.1 (hεg ω)).1
    simp only [f']
    linarith [hlow ω]
  have hup' : ∀ ω, (3 * C / 2) * (1 + ‖ω‖) ^ (-s) ≥ f' ω := by
    intro ω
    have := (abs_le.1 (hεg ω)).2
    simp only [f']
    linarith [hup ω]
  have hfm' : AEStronglyMeasurable f' := hfm.add (hgm.const_mul ε)
  have hfe' : ∀ ω, f' (-ω) = f' ω := fun ω => by simp only [f', hfe, hge]
  have hEd : ∀ k, K₁ ≤ ‖k‖ → |(locVar f' A k - locVar f A k) - P * (ε * Δ k) * ‖k‖ ^ (-s - γ)| ≤
      (ε * E₁) * ‖k‖ ^ (-s - γ - δ) := by
    intro k hk
    rw [locVar_add_smul hfm hgm hg hc hlow hup hA hAc]
    have e : locVar f A k + ε * locVar g A k - locVar f A k - P * (ε * Δ k) * ‖k‖ ^ (-s - γ) =
        ε * (locVar g A k - P * Δ k * ‖k‖ ^ (-s - γ)) := by ring
    rw [e, abs_mul, abs_of_pos hε]
    have := mul_le_mul_of_nonneg_left (hEg k hk) hε.le
    linarith
  have hΔ' : ∀ k, |ε * Δ k| ≤ ε * D := fun k => by
    rw [abs_mul, abs_of_pos hε]; exact mul_le_mul_of_nonneg_left (hΔ k) hε.le
  obtain ⟨R, K, hRK⟩ := diag_asymptotics hs hc hlow hup (by positivity : (0 : ℝ) < c / 2) hlow' hup'
    hfm hfm' hfe hfe' hA hAc hA0 hP hm hγδ c₀ (fun k => ε * Δ k) hc₀ hc₀' hΔ' hEf hEd
  obtain ⟨R₀, K', hpos⟩ := diag_entry_approx hc hlow hup (by positivity : (0 : ℝ) < c / 2) hlow' hup'
    hfm hfm' hfe hfe' hA hAc hA0 (M := 0) le_rfl
  refine ⟨max R R₀, K / ε, fun k hk => ?_⟩
  have hkR : R ≤ ‖k‖ := le_trans (le_max_left _ _) hk
  have hkR₀ : R₀ ≤ ‖k‖ := le_trans (le_max_right _ _) hk
  have hQ := (hpos k hkR₀).1
  have h := hRK k hkR
  have e1 : cosDiag f' A k / cosDiag f A k - 1 = ε * (cosDiag g A k / cosDiag f A k) := by
    rw [cosDiag_add_smul hfm hgm hg hc hlow hup hA hAc]
    field_simp
    ring
  rw [e1] at h
  have e2 : ε * (cosDiag g A k / cosDiag f A k) - ε * Δ k / c₀ k * ‖k‖ ^ (-γ) =
      ε * (cosDiag g A k / cosDiag f A k - Δ k / c₀ k * ‖k‖ ^ (-γ)) := by ring
  rw [e2, abs_mul, abs_of_pos hε] at h
  rw [show K / ε * ‖k‖ ^ (-γ - δ) = (K * ‖k‖ ^ (-γ - δ)) / ε by ring, le_div_iff₀ hε]
  linarith

end GaussianLean

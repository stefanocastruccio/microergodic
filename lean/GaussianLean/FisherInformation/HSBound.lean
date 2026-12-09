import Mathlib
import GaussianLean.FisherInformation.Evaluation
import GaussianLean.FisherInformation.Operator

/-!
# Fisher information of path observations III: `‖P M_ρ P‖²_HS ≤ C_D ∫ ρ² dω`
(paper: proof of Theorem `thm:fisher`(b), the display and items 1–3; used with `s_Δ`
replaced by `r = f'/f - 1` in the equivalence half of Theorem `thm:dichotomy` — hypothesis H4)

The paper's chain, for an orthonormal basis `(g_k)` of `𝒲`:
`‖P M_ρ P‖²_HS ≤ ‖M_ρ P‖²_HS = ∑_k ∫ ρ² f |g_k|² dω = ∫ ρ² f ∑_k |g_k|² dω ≤ C_D ∫ ρ² dω`.
Here all of it is proved for the genuine compression `compOp μ hρ hB U = P_S M_ρ|_S` on the spectral space
`S = closure span_ℝ{e_t : t ∈ U} ⊆ L²(f dω; ℂ)`, given a *reproducing window* `Z` for `U` (continuous, rapidly
decreasing, `e_t ⋆ Z = e_t` for `t ∈ U`; `GaussianLean/FisherInformation/Window.lean` constructs one for every bounded `U`):

* `hsNormSq_compOp_le_of_reproducing`: `‖P_S M_ρ|_S‖²_HS ≤ C_D ∫ ρ² dω` for every bounded measurable `ρ`, with `C_D`
  depending only on `f` and `Z`;
* `hsNormSq_fisherOp_le`, `fisherInfo_le`: **`𝓘_∞ = ½‖𝒜‖²_HS ≤ C_D ∫ s_Δ² dω`** (Theorem `thm:fisher`(b), the bound);
* `hsNormSq_compOp_sub_one_le_of_reproducing`: `‖𝒯 - I‖²_HS ≤ C_D ∫ (f'/f - 1)² dω` (hypothesis H4 of Theorem `thm:dichotomy`,
  for the genuine operator).

The paper complexifies `L²(D)`; we keep the real Hilbert space `S` and pay a factor `2` in item 2
(`sum_norm_sq_le_two_mul`), which is absorbed in `C_D`.
-/

open Real MeasureTheory Complex Finset Filter Topology
open scoped ComplexConjugate ENNReal InnerProductSpace

noncomputable section

set_option linter.unusedSectionVars false

namespace GaussianLean

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [DecidableEq V]

variable {f : V → ℝ} {c C s : ℝ} (hc : 0 < c)
  (hlow : ∀ ω, c * (1 + ‖ω‖) ^ (-s) ≤ f ω) (hup : ∀ ω, f ω ≤ C * (1 + ‖ω‖) ^ (-s))
  (hfm : Measurable f) [IsFiniteMeasure (spectralMeasure volume f)]

/-- `‖y‖ₑ² = ∫⁻ |y|² dμ` for `y ∈ L²(μ; ℂ)`. -/
lemma fi_enorm_sq_eq_lintegral {μ : Measure V} [IsFiniteMeasure μ] (y : Lp ℂ 2 μ) :
    ‖y‖ₑ ^ 2 = ∫⁻ ω, ENNReal.ofReal (‖(y : V → ℂ) ω‖ ^ 2) ∂μ := by
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), norm_sq_eq_integral,
    ofReal_integral_eq_lintegral_ofReal ((Lp.memLp y).integrable_norm_pow two_ne_zero)
      (Eventually.of_forall fun ω => sq_nonneg _)]

include hc hlow hup hfm in
/-- **`‖P_S M_ρ|_S‖²_HS ≤ C_D ∫ ρ² dω`** on the spectral space of a bounded `U`, given a reproducing window `Z` for
`U`. The constant depends only on `f` and `Z`. -/
theorem hsNormSq_compOp_le_of_reproducing {Z : V → ℂ} (hZ : RapidDecay Z) (hZc : Continuous Z) {U : Set V}
    (hrep : ∀ t ∈ U, ∀ ω, convAt Z (spectralExp t) ω = spectralExp t ω) :
    ∃ CD : ℝ, 0 ≤ CD ∧ ∀ {ρ : V → ℝ} (hρ : AEStronglyMeasurable ρ (spectralMeasure volume f)) {B : ℝ}
      (hB : ∀ᵐ ω ∂(spectralMeasure volume f), |ρ ω| ≤ B),
      hsNormSq (compOp (spectralMeasure volume f) hρ hB U) ≤
        ENNReal.ofReal CD * ∫⁻ ω, ENNReal.ofReal (ρ ω ^ 2) := by
  set μ := spectralMeasure volume f
  set S := spectralSpace μ U
  obtain ⟨CD, hCD, hbd⟩ := norm_convEval_sq_le hc hlow hup hfm hZ hZc
  refine ⟨2 * CD, by positivity, fun {ρ} hρ {B} hB => ?_⟩
  set b := stdHilbertBasis ℝ S
  set A := compOp μ hρ hB U
  -- step 1: `‖P M_ρ b_j‖² ≤ ∫ ρ² |b_j|² dμ`
  have step1 : ∀ j, ‖A (b j)‖ₑ ^ 2 ≤ ∫⁻ ω, ENNReal.ofReal (ρ ω ^ 2 * ‖((b j : S) : Lp ℂ 2 μ) ω‖ ^ 2) ∂μ := by
    intro j
    have h1 : ‖A (b j)‖ ≤ ‖mulOp μ hρ hB ((b j : S) : Lp ℂ 2 μ)‖ := by
      show ‖S.orthogonalProjectionOnto (mulOp μ hρ hB ((b j : S) : Lp ℂ 2 μ))‖ ≤ _
      exact S.norm_orthogonalProjectionOnto_apply_le _
    calc ‖A (b j)‖ₑ ^ 2 ≤ ‖mulOp μ hρ hB ((b j : S) : Lp ℂ 2 μ)‖ₑ ^ 2 := by
          rw [← ofReal_norm, ← ofReal_norm]
          gcongr
      _ = _ := by
          rw [fi_enorm_sq_eq_lintegral]
          refine lintegral_congr_ae ?_
          filter_upwards [mulOp_ae μ hρ hB ((b j : S) : Lp ℂ 2 μ)] with ω hω
          rw [hω, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  -- step 2: finite sums
  have hfpos := fi_pos_of_lower hc hlow
  have step2 : ∀ F : Finset _, ∑ j ∈ F, ∫⁻ ω, ENNReal.ofReal (ρ ω ^ 2 * ‖((b j : S) : Lp ℂ 2 μ) ω‖ ^ 2) ∂μ ≤
      ENNReal.ofReal (2 * CD) * ∫⁻ ω, ENNReal.ofReal (ρ ω ^ 2) := by
    intro F
    rw [← lintegral_finsetSum' F
      (f := fun j ω => ENNReal.ofReal (ρ ω ^ 2 * ‖((b j : S) : Lp ℂ 2 μ) ω‖ ^ 2)) fun j _ =>
      ((hρ.aemeasurable.pow_const 2).mul
        ((Lp.aestronglyMeasurable _).norm.aemeasurable.pow_const 2)).ennreal_ofReal]
    have hae : ∀ᵐ ω ∂μ, ∀ j ∈ F, ((b j : S) : Lp ℂ 2 μ) ω =
        convEval hc hlow hup hfm hZ hZc ω ((b j : S) : Lp ℂ 2 μ) :=
      (Finset.eventually_all F).2 fun j _ =>
        ae_eq_conv_of_mem_spectralSpace hc hlow hup hfm hZ hZc hrep (b j).2
    calc ∫⁻ ω, ∑ j ∈ F, ENNReal.ofReal (ρ ω ^ 2 * ‖((b j : S) : Lp ℂ 2 μ) ω‖ ^ 2) ∂μ
        ≤ ∫⁻ ω, ENNReal.ofReal (ρ ω ^ 2 * (2 * (CD / f ω))) ∂μ := by
          refine lintegral_mono_ae ?_
          filter_upwards [hae] with ω hω
          rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => by positivity), ← mul_sum]
          refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
          have hb := sum_norm_sq_le_two_mul (b := fun j => b j) b.orthonormal
            ((convEval hc hlow hup hfm hZ hZc ω).comp S.subtype)
            (K := CD / f ω) (by have := hfpos ω; positivity)
            (fun x => hbd ω (x : Lp ℂ 2 μ)) F
          refine le_of_eq_of_le (sum_congr rfl fun j hj => ?_) hb
          rw [hω j hj]
          rfl
      _ = ∫⁻ ω, ENNReal.ofReal (2 * CD) * ENNReal.ofReal (ρ ω ^ 2) := by
          rw [show μ = spectralMeasure volume f from rfl, spectralMeasure,
            lintegral_withDensity_eq_lintegral_mul_non_measurable _ hfm.ennreal_ofReal
              (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
          refine lintegral_congr fun ω => ?_
          have hfω := hfpos ω
          simp only [Pi.mul_apply]
          rw [← ENNReal.ofReal_mul hfω.le, ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          field_simp
      _ = _ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  -- step 3: the series
  rw [hsNormSq_eq b, tsum_eq_iSup_sum]
  refine iSup_le fun F => ?_
  exact (sum_le_sum fun j _ => step1 j).trans (step2 F)

include hc hlow hup hfm in
/-- **Theorem `thm:fisher`(b), the bound**: `‖𝒜‖²_HS ≤ C_D ∫ s² dω` for `𝒜 = fisherOp = P_S M_s|_S`. -/
theorem hsNormSq_fisherOp_le {Z : V → ℂ} (hZ : RapidDecay Z) (hZc : Continuous Z) {U : Set V}
    (hrep : ∀ t ∈ U, ∀ ω, convAt Z (spectralExp t) ω = spectralExp t ω) :
    ∃ CD : ℝ, 0 ≤ CD ∧ ∀ {σ : V → ℝ} (hσ : AEStronglyMeasurable σ (spectralMeasure volume f)) {B : ℝ}
      (hB : ∀ᵐ ω ∂(spectralMeasure volume f), |σ ω| ≤ B),
      hsNormSq (fisherOp (spectralMeasure volume f) hσ hB U) ≤
        ENNReal.ofReal CD * ∫⁻ ω, ENNReal.ofReal (σ ω ^ 2) :=
  hsNormSq_compOp_le_of_reproducing hc hlow hup hfm hZ hZc hrep

include hc hlow hup hfm in
/-- **`𝓘_∞ ≤ C_D ∫ s_Δ² dω`.** -/
theorem fisherInfo_le {Z : V → ℂ} (hZ : RapidDecay Z) (hZc : Continuous Z) {U : Set V}
    (hrep : ∀ t ∈ U, ∀ ω, convAt Z (spectralExp t) ω = spectralExp t ω) :
    ∃ CD : ℝ, 0 ≤ CD ∧ ∀ {σ : V → ℝ} (hσ : AEStronglyMeasurable σ (spectralMeasure volume f)) {B : ℝ}
      (hB : ∀ᵐ ω ∂(spectralMeasure volume f), |σ ω| ≤ B),
      fisherInfo (spectralMeasure volume f) hσ hB U ≤ ENNReal.ofReal CD * ∫⁻ ω, ENNReal.ofReal (σ ω ^ 2) := by
  obtain ⟨CD, hCD, h⟩ := hsNormSq_fisherOp_le hc hlow hup hfm hZ hZc hrep
  refine ⟨CD, hCD, fun {σ} hσ {B} hB => ?_⟩
  calc fisherInfo (spectralMeasure volume f) hσ hB U ≤ 1 * hsNormSq (fisherOp (spectralMeasure volume f) hσ hB U) :=
        mul_le_mul_left (by norm_num) _
    _ ≤ _ := by rw [one_mul]; exact h hσ hB

include hc hlow hup hfm in
/-- **Hypothesis H4 of Theorem `thm:dichotomy` for the genuine operator**: `‖𝒯 - I‖²_HS ≤ C_D ∫ (ρ - 1)² dω`, where
`𝒯 = P_S M_ρ|_S` (`ρ = f'/f`). -/
theorem hsNormSq_compOp_sub_one_le_of_reproducing {Z : V → ℂ} (hZ : RapidDecay Z) (hZc : Continuous Z) {U : Set V}
    (hrep : ∀ t ∈ U, ∀ ω, convAt Z (spectralExp t) ω = spectralExp t ω) :
    ∃ CD : ℝ, 0 ≤ CD ∧ ∀ {ρ : V → ℝ} (hρ : AEStronglyMeasurable ρ (spectralMeasure volume f)) {B : ℝ}
      (hB : ∀ᵐ ω ∂(spectralMeasure volume f), |ρ ω| ≤ B),
      hsNormSq (compOp (spectralMeasure volume f) hρ hB U - 1) ≤
        ENNReal.ofReal CD * ∫⁻ ω, ENNReal.ofReal ((ρ ω - 1) ^ 2) := by
  obtain ⟨CD, hCD, h⟩ := hsNormSq_compOp_le_of_reproducing hc hlow hup hfm hZ hZc hrep
  refine ⟨CD, hCD, fun {ρ} hρ {B} hB => ?_⟩
  rw [compOp_sub_one]
  exact h (hρ.sub aestronglyMeasurable_const) (ae_abs_sub_one_le _ hB)

end GaussianLean

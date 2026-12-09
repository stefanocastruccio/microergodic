import Mathlib
import Microergodic.Theorem1.ComparisonOperatorInstance
import GaussianLean.FisherInformation.Bounded

/-!
# Theorem `thm:fisher` I: the Fisher information `𝓘_∞(θ)[Δ]` of a jet family, and part (b)
(paper: Section `sec:fisher` — definition of `𝓘_∞(θ)[Δ]`, Theorem `thm:fisher`(b);
proof of Theorem `thm:fisher`(b))

**The paper's definition.** For the path of `Y` on a bounded open `D`, `𝓒_θ` is the covariance operator on `L²(D)`,
`∂_Δ𝓒_θ` the operator with kernel `∫ e^{iω·(t-s)} ∂_Δ f_θ(ω) dω`, and
`𝓘_∞(θ)[Δ] = ½ ‖𝓒_θ^{-1/2}(∂_Δ𝓒_θ)𝓒_θ^{-1/2}‖²_HS ∈ [0, ∞]`, where `𝒜 = 𝓒^{-1/2}(∂_Δ𝓒)𝓒^{-1/2}` is the operator of the
form `⟨𝒜𝓒^{1/2}ψ, 𝓒^{1/2}ψ'⟩ = ⟨(∂_Δ𝓒)ψ, ψ'⟩` (bounded when `|∂_Δ f| ≤ C f`), and `𝓘_∞ = ∞` if the form is unbounded.

**Here.** The direction `Δ` enters only through `g = ∂_Δ f_θ` (a function on `ℝ^d`) and the derivatives
`dc j = ∂_Δ c_j(θ, ·)` of the jet coefficients, defined, as in the paper, by the expansion
`g(ω) = ∑_{j ≤ J} dc_j(ω/|ω|)|ω|^{-2β-γ_j} + R_Δ(ω)`, `|R_Δ| ≤ C|ω|^{-2β-γ_{J+1}}` (`F.IsExpansion g dc`).

* `JetFamily.FisherRegular F θ g`: `f_θ` integrable, measurable, positive; `g` measurable; `s_Δ = g/f_θ` bounded.
* `fisherOpJet F h U = 𝒜 = P_S M_{s_Δ}|_S` on the spectral space `S = closure span{e_t : t ∈ U} ⊆ L²(f_θ dω)` (isometric
  to the Gaussian space `H_θ(U)` of the field); its matrix on the generators is `⟪𝒜 e_x, e_y⟫ = ∂_Δ K_θ(x - y)`
  (`inner_fisherOpJet_spectralVec`), the defining form of the paper, and it is the unique such operator
  (`GaussianLean.eq_fisherOp_of_inner_spectralVec`).
* `fisherInfoJet F θ g U = ½ ‖𝒜‖²_HS`, and `⊤` if `s_Δ` is not bounded: **the paper's `𝓘_∞(θ)[Δ]` on `U`**.
* `lintegral_sDelta_sq_lt_top`: if `∂_Δ M_d(θ) = 0` then `∫ s_Δ² dω < ∞` (item 3 of the proof).
* `fisher_finite`: **Theorem `thm:fisher`(b)**: if `∂_Δ M_d(θ) = 0`, then `𝓘_∞(θ)[Δ] ≤ C_D ∫ s_Δ² dω < ∞` —
  proved from Assumption `ass:A` and the expansion of `∂_Δ f`, with no further hypothesis (the pointwise bound on
  `𝒲`, its passage to the closure and Fourier inversion for the cutoff are in `GaussianLean/FisherInformation/`).
-/

namespace Microergodic

open GaussianLean MeasureTheory Filter
open scoped ENNReal NNReal InnerProductSpace

set_option linter.unusedSectionVars false

variable {d : ℕ}

namespace JetFamily

variable {Θ : Type*} (F : JetFamily Θ d)

/-- Regularity under which `𝒜 = 𝓒^{-1/2}(∂_Δ𝓒)𝓒^{-1/2}` is defined: `f_θ` integrable, measurable and positive,
`g = ∂_Δ f_θ` measurable, and `s_Δ = g/f_θ` bounded (the paper's hypothesis `|s_Δ| ≤ C`). -/
def FisherRegular (θ : Θ) (g : Freq d → ℝ) : Prop :=
  Integrable (F.f θ) ∧ Measurable (F.f θ) ∧ Measurable g ∧ (∀ ω, 0 < F.f θ ω) ∧
    ∃ B : ℝ, ∀ ω, |g ω / F.f θ ω| ≤ B

variable {F}

lemma FisherRegular.isFiniteMeasure {θ : Θ} {g : Freq d → ℝ} (h : F.FisherRegular θ g) :
    IsFiniteMeasure (spectralMeasure volume (F.f θ)) :=
  isFiniteMeasure_spectralMeasure volume h.1

lemma FisherRegular.aesm {θ : Θ} {g : Freq d → ℝ} (h : F.FisherRegular θ g) :
    AEStronglyMeasurable (fun ω => g ω / F.f θ ω) (spectralMeasure volume (F.f θ)) :=
  (h.2.2.1.div h.2.1).aestronglyMeasurable

lemma FisherRegular.bound {θ : Θ} {g : Freq d → ℝ} (h : F.FisherRegular θ g) :
    ∀ᵐ ω ∂(spectralMeasure volume (F.f θ)), |g ω / F.f θ ω| ≤ h.2.2.2.2.choose :=
  Eventually.of_forall h.2.2.2.2.choose_spec

/-- Lower and upper bounds of Assumption `ass:A` in the form `c (1+|ω|)^{-(2β)} ≤ f_θ ≤ C (1+|ω|)^{-(2β)}`. -/
lemma AssumptionA.fiBounds (hA : F.AssumptionA) (θ : Θ) :
    ∃ c C : ℝ, 0 < c ∧ (∀ ω, c * (1 + ‖ω‖) ^ (-(2 * F.β)) ≤ F.f θ ω) ∧
      ∀ ω, F.f θ ω ≤ C * (1 + ‖ω‖) ^ (-(2 * F.β)) := by
  obtain ⟨c, C, hc, -, hb⟩ := hA.bounds θ
  exact ⟨c, C, hc, fun ω => by simpa [neg_mul] using (hb ω).1, fun ω => by simpa [neg_mul] using (hb ω).2⟩

lemma fi_pos_of_assumptionA (hA : F.AssumptionA) (θ : Θ) (ω : Freq d) : 0 < F.f θ ω := by
  obtain ⟨c, C, hc, hlow, -⟩ := hA.fiBounds θ
  exact lt_of_lt_of_le (mul_pos hc (Real.rpow_pos_of_pos (by positivity) _)) (hlow ω)

/-- Assumption `ass:A` and measurability at `θ` give integrability of `f_θ`. -/
lemma fi_integrable_f (hA : F.AssumptionA) {θ : Θ} (hfm : Measurable (F.f θ)) : Integrable (F.f θ) := by
  obtain ⟨c, C, hc, hlow, hup⟩ := hA.fiBounds θ
  have hint : Integrable (fun ω : Freq d => (1 + ‖ω‖) ^ (-(2 * F.β))) := by
    apply integrable_one_add_norm
    rw [finrank_euclideanSpace_fin]
    linarith [hA.beta_gt]
  refine (hint.const_mul C).mono' hfm.aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (fi_pos_of_assumptionA hA θ ω)]
  exact hup ω

/-- Assumption `ass:A`, measurability, and `|∂_Δ f| ≤ K f` give regularity. -/
theorem fisherRegular_of (hA : F.AssumptionA) {θ : Θ} (hfm : Measurable (F.f θ)) {g : Freq d → ℝ}
    (hgm : Measurable g) {K : ℝ} (hg : ∀ ω, |g ω| ≤ K * F.f θ ω) : F.FisherRegular θ g := by
  refine ⟨fi_integrable_f hA hfm, hfm, hgm, fi_pos_of_assumptionA hA θ, K, fun ω => ?_⟩
  have hf := fi_pos_of_assumptionA hA θ ω
  rw [abs_div, abs_of_pos hf, div_le_iff₀ hf]
  exact hg ω

/-- **Item 3 of the proof of Theorem `thm:fisher`(b)**: if `∂_Δ M_d(θ) = 0` (all `dc_j` vanish on the sphere), then
`|s_Δ| ≤ K (1+|ω|)^{-γ_{J+1}}`, hence `∫ s_Δ² dω < ∞` since `2γ_{J+1} > d`. -/
theorem lintegral_sDelta_sq_lt_top (hA : F.AssumptionA) (hB : F.AssumptionB1) (θ : Θ) {g : Freq d → ℝ}
    {Ks : ℝ} (hg : ∀ ω, |g ω| ≤ Ks * F.f θ ω) {dc : ℕ → Freq d → ℝ} (hexp : F.IsExpansion g dc)
    (hzero : ∀ j ≤ F.J, ∀ y : Freq d, ‖y‖ = 1 → dc j y = 0) :
    ∫⁻ ω, ENNReal.ofReal ((g ω / F.f θ ω) ^ 2) < ⊤ := by
  obtain ⟨c₁, C₁, hc₁, hlow₁, -⟩ := hA.fiBounds θ
  obtain ⟨K₁, hK₁⟩ := hexp
  have hβ : 0 < F.β := lt_of_le_of_lt (by positivity) hA.beta_gt
  set γ' := F.γ (F.J + 1) with hγ'
  have hg0 : 0 < γ' := by
    have := hB.exponents.gamma_J1_gt
    have : (0 : ℝ) ≤ d := Nat.cast_nonneg _
    linarith
  have hfpos := fi_pos_of_assumptionA hA θ
  have hjs : ∀ ω : Freq d, ω ≠ 0 → F.jetSum dc ω = 0 := by
    intro ω hω
    unfold jetSum
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [hzero j (by simp at hj; omega) (dir ω) (norm_dir hω), zero_mul]
  set K : ℝ := max (|K₁| * 2 ^ (2 * F.β + γ') / c₁) (|Ks| * 2 ^ γ') with hK
  have hbound : ∀ ω, |g ω / F.f θ ω| ≤ K * (1 + ‖ω‖) ^ (-γ') := by
    intro ω
    have hfω := hfpos ω
    have h1ω : (0 : ℝ) < 1 + ‖ω‖ := by positivity
    have hpowpos : 0 < (1 + ‖ω‖) ^ (-(2 * F.β)) := Real.rpow_pos_of_pos h1ω _
    have hgpow : 0 < (1 + ‖ω‖) ^ (-γ') := Real.rpow_pos_of_pos h1ω _
    rw [abs_div, abs_of_pos hfω, div_le_iff₀ hfω]
    rcases le_or_gt 1 ‖ω‖ with hω | hω
    · have hω0 : ω ≠ 0 := by intro h; rw [h, norm_zero] at hω; linarith
      have hnpos : 0 < ‖ω‖ := by linarith
      have hdiff : |g ω| ≤ |K₁| * ‖ω‖ ^ (-2 * F.β - γ') := by
        have e1 := hK₁ ω hω
        rw [hjs ω hω0, sub_zero] at e1
        exact e1.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.rpow_nonneg hnpos.le _))
      have hhalf : (1 + ‖ω‖) / 2 ≤ ‖ω‖ := by linarith
      have hpow1 : ‖ω‖ ^ (-2 * F.β - γ') ≤ ((1 + ‖ω‖) / 2) ^ (-2 * F.β - γ') :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hhalf (by linarith)
      have hsplit : ((1 + ‖ω‖) / 2) ^ (-2 * F.β - γ')
          = 2 ^ (2 * F.β + γ') * ((1 + ‖ω‖) ^ (-γ') * (1 + ‖ω‖) ^ (-(2 * F.β))) := by
        rw [Real.div_rpow h1ω.le (by norm_num), ← Real.rpow_add h1ω, div_eq_mul_inv,
          ← Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2)]
        ring_nf
      have hKge : |K₁| * 2 ^ (2 * F.β + γ') / c₁ ≤ K := le_max_left _ _
      calc |g ω| ≤ |K₁| * ‖ω‖ ^ (-2 * F.β - γ') := hdiff
        _ ≤ |K₁| * (2 ^ (2 * F.β + γ') * ((1 + ‖ω‖) ^ (-γ') * (1 + ‖ω‖) ^ (-(2 * F.β)))) := by
            rw [← hsplit]; exact mul_le_mul_of_nonneg_left hpow1 (abs_nonneg _)
        _ = (|K₁| * 2 ^ (2 * F.β + γ') / c₁) * (1 + ‖ω‖) ^ (-γ') * (c₁ * (1 + ‖ω‖) ^ (-(2 * F.β))) := by
            field_simp
        _ ≤ K * (1 + ‖ω‖) ^ (-γ') * F.f θ ω := by
            apply mul_le_mul _ (hlow₁ ω) (by positivity) (by positivity)
            exact mul_le_mul_of_nonneg_right hKge hgpow.le
    · have h2g : 1 ≤ 2 ^ γ' * (1 + ‖ω‖) ^ (-γ') := by
        rw [Real.rpow_neg h1ω.le, ← div_eq_mul_inv, one_le_div (Real.rpow_pos_of_pos h1ω _)]
        exact Real.rpow_le_rpow (by positivity) (by linarith) hg0.le
      have hKge : |Ks| * 2 ^ γ' ≤ K := le_max_right _ _
      calc |g ω| ≤ |Ks| * F.f θ ω :=
            (hg ω).trans (mul_le_mul_of_nonneg_right (le_abs_self _) hfω.le)
        _ ≤ |Ks| * (2 ^ γ' * (1 + ‖ω‖) ^ (-γ')) * F.f θ ω := by
            have : 0 ≤ |Ks| * F.f θ ω := by positivity
            nlinarith
        _ ≤ K * (1 + ‖ω‖) ^ (-γ') * F.f θ ω := by
            rw [← mul_assoc]
            apply mul_le_mul_of_nonneg_right _ hfω.le
            exact mul_le_mul_of_nonneg_right hKge hgpow.le
  have hint : Integrable (fun ω : Freq d => (1 + ‖ω‖) ^ (-(2 * γ'))) := by
    apply integrable_one_add_norm
    rw [finrank_euclideanSpace, Fintype.card_fin]
    exact hB.exponents.gamma_J1_gt
  have hint' : Integrable (fun ω : Freq d => K ^ 2 * (1 + ‖ω‖) ^ (-(2 * γ'))) := hint.const_mul _
  calc ∫⁻ ω, ENNReal.ofReal ((g ω / F.f θ ω) ^ 2)
      ≤ ∫⁻ ω, ENNReal.ofReal (K ^ 2 * (1 + ‖ω‖) ^ (-(2 * γ'))) := by
        apply lintegral_mono
        intro ω
        apply ENNReal.ofReal_le_ofReal
        have h := hbound ω
        have h1ω : (0 : ℝ) < 1 + ‖ω‖ := by positivity
        have : (K * (1 + ‖ω‖) ^ (-γ')) ^ 2 = K ^ 2 * (1 + ‖ω‖) ^ (-(2 * γ')) := by
          rw [mul_pow, ← Real.rpow_natCast ((1 + ‖ω‖) ^ (-γ')), ← Real.rpow_mul h1ω.le]
          congr 2; push_cast; ring
        rw [← this, ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) h 2
    _ < ⊤ := by
        rw [← ofReal_integral_eq_lintegral_ofReal hint' (Eventually.of_forall fun ω => by positivity)]
        exact ENNReal.ofReal_lt_top

end JetFamily

open JetFamily

variable [DecidableEq (Freq d)] {Θ : Type*} (F : JetFamily Θ d)

/-- **The operator `𝒜 = 𝓒_θ^{-1/2}(∂_Δ𝓒_θ)𝓒_θ^{-1/2}`** of the jet family on `U`: the compression `P_S M_{s_Δ}|_S` on
the spectral space `S = spectralSpace (f_θ dω) U`, `s_Δ = g/f_θ`, `g = ∂_Δ f_θ`. -/
noncomputable def fisherOpJet {θ : Θ} {g : Freq d → ℝ} (h : F.FisherRegular θ g) (U : Set (Freq d))
    [IsFiniteMeasure (spectralMeasure volume (F.f θ))] :
    spectralSpace (spectralMeasure volume (F.f θ)) U →L[ℝ] spectralSpace (spectralMeasure volume (F.f θ)) U :=
  fisherOp (spectralMeasure volume (F.f θ)) h.aesm h.bound U

open Classical in
/-- **The Fisher information `𝓘_∞(θ)[Δ]` of the path on `U`** in the direction with `∂_Δ f_θ = g`:
`½ ‖𝒜‖²_HS ∈ [0, ∞]`, and `∞` if `s_Δ` is unbounded (the paper: "we set `𝓘_∞ = ∞` if the form is unbounded"). -/
noncomputable def fisherInfoJet (θ : Θ) (g : Freq d → ℝ) (U : Set (Freq d)) : ℝ≥0∞ :=
  if h : F.FisherRegular θ g then
    haveI := h.isFiniteMeasure
    2⁻¹ * hsNormSq (fisherOpJet F h U)
  else ⊤

theorem fisherInfoJet_eq {θ : Θ} {g : Freq d → ℝ} (h : F.FisherRegular θ g) (U : Set (Freq d))
    [IsFiniteMeasure (spectralMeasure volume (F.f θ))] :
    fisherInfoJet F θ g U = 2⁻¹ * hsNormSq (fisherOpJet F h U) := by
  simp only [fisherInfoJet, h, ↓reduceDIte]

/-- `𝓘_∞` is the general `GaussianLean.fisherInfo` of `μ = f_θ dω`, `s = s_Δ`. -/
theorem fisherInfoJet_eq_fisherInfo {θ : Θ} {g : Freq d → ℝ} (h : F.FisherRegular θ g) (U : Set (Freq d))
    [IsFiniteMeasure (spectralMeasure volume (F.f θ))] :
    fisherInfoJet F θ g U = fisherInfo (spectralMeasure volume (F.f θ)) h.aesm h.bound U := by
  rw [fisherInfoJet_eq F h U]; rfl

/-- **Theorem `thm:fisher`(b)**: if `∂_Δ M_d(θ) = 0`, then `𝓘_∞(θ)[Δ] ≤ C_D ∫ s_Δ² dω < ∞` on every bounded `U`.
Hypotheses: Assumption `ass:A`, part (B1) of `ass:B` (only its exponents are used), `f_θ` and `∂_Δ f_θ` measurable,
`|s_Δ| ≤ C`, and the expansion of `∂_Δ f_θ` with coefficients `dc_j = ∂_Δ c_j(θ, ·)`, all vanishing. -/
theorem fisher_finite (hA : F.AssumptionA) (hB : F.AssumptionB1) {θ : Θ} (hfm : Measurable (F.f θ))
    {g : Freq d → ℝ} (hgm : Measurable g) {Ks : ℝ} (hg : ∀ ω, |g ω| ≤ Ks * F.f θ ω)
    {dc : ℕ → Freq d → ℝ} (hexp : F.IsExpansion g dc)
    (hzero : ∀ j ≤ F.J, ∀ y : Freq d, ‖y‖ = 1 → dc j y = 0) {U : Set (Freq d)}
    (hU : Bornology.IsBounded U) :
    ∃ CD : ℝ≥0, fisherInfoJet F θ g U ≤ CD * ∫⁻ ω, ENNReal.ofReal ((g ω / F.f θ ω) ^ 2) ∧
      ∫⁻ ω, ENNReal.ofReal ((g ω / F.f θ ω) ^ 2) < ⊤ := by
  have hreg := fisherRegular_of hA hfm hgm hg
  have := hreg.isFiniteMeasure
  obtain ⟨c, C, hc, hlow, hup⟩ := hA.fiBounds θ
  obtain ⟨CD, hCD, hb⟩ := fisherInfo_le_of_bounded hc hlow hup hfm hU
  refine ⟨CD.toNNReal, ?_, lintegral_sDelta_sq_lt_top hA hB θ hg hexp hzero⟩
  rw [fisherInfoJet_eq_fisherInfo F hreg U]
  exact hb hreg.aesm hreg.bound

end Microergodic

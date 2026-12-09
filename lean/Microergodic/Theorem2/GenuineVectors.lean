import Mathlib
import Microergodic.Theorem2.FisherAssembly
import GaussianLean.Dichotomy.TaperedVectors

/-!
# Theorem `thm:fisher` with the tapered cosines realized as genuine vectors
(paper: proof of Theorem `thm:fisher`(a) and the singularity half of Theorem `thm:dichotomy`:
`ψ_k = Re{χ(t)e^{ik·t}}`, `𝐞_k = 𝓒^{1/2}ψ_k/Q_f(ψ_k)^{1/2}`)

Using the genuine tapered-cosine vectors `taperVec` of `GaussianLean/Dichotomy/TaperedVectors.lean` (built for Theorem
`thm:dichotomy`: a real `C_c^∞` taper `χ` supported in `D`, `𝐞_k = ψ̂_k/Q_f(ψ_k)^{1/2}` in the spectral space, unit
norm, Gram matrix = normalized cosine form, `Q_f(ψ_k) > 0` for all `k`), we construct the `FisherTaperFrame` for every
bounded open nonempty `D` (`fisherTaperFrame_genuine`); the diagonal identity `⟨𝒜𝐞_k, 𝐞_k⟩ = Q_{∂_Δ f}(ψ_k)/Q_f(ψ_k)`
is the identity `⟨(𝒯 - I)𝐞_k, 𝐞_k⟩ = Q_{f'}(ψ_k)/Q_f(ψ_k) - 1` of `GaussianLean/Dichotomy/TaperedVectors.lean` applied with `f' = ∂_Δ f` (the latter
only needs `f'` bounded and measurable, not positive).

`thm_fisher_final`: **Theorem `thm:fisher` for the genuine operator, with one remaining hypothesis**,
`JetFamily.FisherLocVarExpansions` (the expansions of the localized variances `v_{f_θ}` and `v_{∂_Δ f_θ}` that
Lemma `lem:smooth` gives for the cut-off jet terms — the Fisher counterpart of `JetFamily.LocVarExpansions` of
Theorem `thm:dichotomy`), needed only for part (a).
-/

namespace Microergodic

open GaussianLean MeasureTheory
open scoped ENNReal NNReal InnerProductSpace ComplexConjugate

set_option linter.unusedSectionVars false

variable {d : ℕ} [DecidableEq (Freq d)] {Θ : Type*} (F : JetFamily Θ d)

/-- **The expansions of the localized variances along `Δ`** (conclusion of Lemma `lem:smooth` for the cut-off jet
terms of `f_θ` and of `∂_Δ f_θ`, plus Lemma `lem:peetre` for the remainders; proof of
Theorem `thm:fisher`(a)). For every real taper `χ ∈ C_c^∞` with `∫ χ ≠ 0` and the first index `j` with
`∂_Δ c_j ≢ 0`: `v_{f_θ}(k) = P c_0(θ,k/|k|)|k|^{-2β} + O(|k|^{-2β-δ})` and
`v_{∂_Δ f_θ}(k) = P ∂_Δ c_j(k/|k|)|k|^{-2β-γ_j} + O(|k|^{-2β-γ_j-δ})`. -/
def JetFamily.FisherLocVarExpansions (θ : Θ) (g : Freq d → ℝ) (dc : ℕ → Freq d → ℝ) : Prop :=
  ∀ χ : Freq d → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun t => (χ t : ℂ)) →
    HasCompactSupport (fun t => (χ t : ℂ)) → ∫ t, χ t ≠ 0 →
    FisherSymbolExpansions F θ g dc (paperFT (fun t => (χ t : ℂ)))

/-- **The tapered-cosine frame exists** on every bounded open nonempty `D`: a real taper `χ ∈ C_c^∞` supported in `D`
with `∫ χ > 0`, its window `A = χ̂`, and the genuine normalized tapered cosines `𝐞_k = taperVec` (`k ∈ ℤ^d`). -/
theorem fisherTaperFrame_genuine (hA : F.AssumptionA) {θ : Θ} (hfm : Measurable (F.f θ)) {g : Freq d → ℝ}
    (hgm : Measurable g) {Ks : ℝ} (hg : ∀ ω, |g ω| ≤ Ks * F.f θ ω) {D : Set (Freq d)} (hDo : IsOpen D)
    (hne : D.Nonempty) [IsFiniteMeasure (spectralMeasure volume (F.f θ))] :
    ∃ χ : Freq d → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun t => (χ t : ℂ)) ∧
      HasCompactSupport (fun t => (χ t : ℂ)) ∧ ∫ t, χ t ≠ 0 ∧
      RapidDecay (paperFT (fun t => (χ t : ℂ))) ∧ Continuous (paperFT (fun t => (χ t : ℂ))) ∧
      (∃ η, paperFT (fun t => (χ t : ℂ)) η ≠ 0) ∧
      Nonempty (FisherTaperFrame F (JetFamily.fisherRegular_of hA hfm hgm hg) D
        (paperFT (fun t => (χ t : ℂ))) 1) := by
  obtain ⟨χ, hχ, hχs, hχU, hχi, hχpos⟩ := exists_taper hDo hne
  obtain ⟨hAd, hAc, hreal, hA0⟩ := taper_window_props hχ hχs hχpos.ne'
  set h := JetFamily.fisherRegular_of hA hfm hgm hg
  obtain ⟨c, C, hc, hlow, hup⟩ := hA.fiBounds θ
  have hfpos := JetFamily.fi_pos_of_assumptionA hA θ
  have hβ : 0 ≤ 2 * F.β := by
    have := hA.beta_gt; have : (0 : ℝ) ≤ d := Nat.cast_nonneg d; linarith
  have hfb : ∀ ω, F.f θ ω ≤ max C 0 := fun ω => by
    have h1 : (1 + ‖ω‖) ^ (-(2 * F.β)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg ω]) (by linarith)
    have h0 : 0 ≤ (1 + ‖ω‖) ^ (-(2 * F.β)) := Real.rpow_nonneg (by positivity) _
    calc F.f θ ω ≤ C * (1 + ‖ω‖) ^ (-(2 * F.β)) := hup ω
      _ ≤ max C 0 * (1 + ‖ω‖) ^ (-(2 * F.β)) := mul_le_mul_of_nonneg_right (le_max_left _ _) h0
      _ ≤ max C 0 * 1 := mul_le_mul_of_nonneg_left h1 (le_max_right _ _)
      _ = max C 0 := mul_one _
  have hf0 : ∀ ω, 0 ≤ F.f θ ω := fun ω => (hfpos ω).le
  have hgb : ∀ ω, |g ω| ≤ |Ks| * max C 0 := fun ω =>
    (hg ω).trans (by
      calc Ks * F.f θ ω ≤ |Ks| * F.f θ ω := mul_le_mul_of_nonneg_right (le_abs_self _) (hf0 ω)
        _ ≤ |Ks| * max C 0 := mul_le_mul_of_nonneg_left (hfb ω) (abs_nonneg _))
  set A := paperFT (fun t => (χ t : ℂ))
  have hpos : ∀ k, 0 < cosDiag (F.f θ) A k := fun k =>
    cosDiag_pos hfm.aestronglyMeasurable hfpos hfb hAd hAc hreal hA0 k
  set e : (Fin d → ℤ) → spectralSpace (spectralMeasure volume (F.f θ)) D :=
    fun m => taperVec (F.f θ) hχi hχU (latticePt d 1 m)
  have he : ∀ m, ‖e m‖ = 1 := fun m =>
    norm_taperVec h.1 hfm.aestronglyMeasurable hf0 hfb hχi hχU hAd hAc _ (hpos _)
  refine ⟨χ, hχ, hχs, hχpos.ne', hAd, hAc, hA0, ⟨{ e := e, he := he, gram := fun m m' => ?_, diag := fun m => ?_ }⟩⟩
  · exact abs_inner_taperVec_le h.1 hfm.aestronglyMeasurable hf0 hfb hχi hχU hAd hAc _ _
  · have hid := inner_compOp_sub_one_taperVec h.1 hfm.aestronglyMeasurable hfpos hfb hgm.aestronglyMeasurable
      hgb h.aesm h.bound hχi hχU hAd hAc (latticePt d 1 m) (hpos _)
    have e1 : fisherOpJet F h D = compOp (spectralMeasure volume (F.f θ)) h.aesm h.bound D := rfl
    rw [e1]
    have hsub : ∀ x : spectralSpace (spectralMeasure volume (F.f θ)) D,
        (compOp (spectralMeasure volume (F.f θ)) h.aesm h.bound D - 1) x =
          compOp (spectralMeasure volume (F.f θ)) h.aesm h.bound D x - x := fun x => rfl
    rw [hsub, inner_sub_left, real_inner_self_eq_norm_sq] at hid
    have hn : ‖taperVec (F.f θ) hχi hχU (latticePt d 1 m)‖ = 1 := he m
    rw [hn] at hid
    show ⟪compOp (spectralMeasure volume (F.f θ)) h.aesm h.bound D (e m), e m⟫_ℝ = _
    simp only [e]
    linarith

/-- **Theorem `thm:fisher` for the genuine operator `𝒜` on the spectral space of a bounded open set `D`.**
(b) is unconditional; (a) needs `D ≠ ∅` and the expansions of the localized variances
(`JetFamily.FisherLocVarExpansions`, from Lemma `lem:smooth`). -/
theorem thm_fisher_final (hA : F.AssumptionA) (hB : F.AssumptionB1) {θ : Θ}
    (hfe : ∀ ω, F.f θ (-ω) = F.f θ ω) (hfm : Measurable (F.f θ)) {g : Freq d → ℝ} (hgm : Measurable g)
    (hge : ∀ ω, g (-ω) = g ω) {Ks : ℝ} (hg : ∀ ω, |g ω| ≤ Ks * F.f θ ω) {dc : ℕ → Freq d → ℝ}
    (hexp : F.IsExpansion g dc) (hdc : ∀ j ≤ F.J, ContinuousOn (dc j) (Metric.sphere 0 1))
    {D : Set (Freq d)} (hD : Bornology.IsBounded D) (hDo : IsOpen D) :
    ((∃ j ≤ F.J, ∃ y : Freq d, ‖y‖ = 1 ∧ dc j y ≠ 0) → D.Nonempty → F.FisherLocVarExpansions θ g dc →
        fisherInfoJet F θ g D = ⊤) ∧
      ((∀ j ≤ F.J, ∀ y : Freq d, ‖y‖ = 1 → dc j y = 0) →
        ∃ CD : ℝ≥0, fisherInfoJet F θ g D ≤ CD * ∫⁻ ω, ENNReal.ofReal ((g ω / F.f θ ω) ^ 2) ∧
          ∫⁻ ω, ENNReal.ofReal ((g ω / F.f θ ω) ^ 2) < ⊤) := by
  have := (JetFamily.fisherRegular_of hA hfm hgm hg).isFiniteMeasure
  refine ⟨fun hjet hne hloc => ?_, fun hzero => fisher_finite F hA hB hfm hgm hg hexp hzero hD⟩
  obtain ⟨χ, hχ, hχs, hχ0, hAd, hAc, hA0, hT⟩ := fisherTaperFrame_genuine F hA hfm hgm hg hDo hne
  exact (thm_fisher F hA hB hfe hfm hgm hge hg hexp hdc hD
    ⟨_, 1, hAd, hAc, hA0, one_pos, hT, hloc χ hχ hχs hχ0⟩).1 hjet

end Microergodic

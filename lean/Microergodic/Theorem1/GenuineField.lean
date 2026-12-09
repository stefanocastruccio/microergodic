import Mathlib
import Microergodic.Theorem1.KarhunenLoeveStep
import Microergodic.Theorem1.TaperedCosinesBessel
import GaussianLean.Fourier.HilbertSchmidt
import GaussianLean.Dichotomy.TaperedVectors
import GaussianLean.Dichotomy.Reproducing

/-!
# Theorem `thm:dichotomy` (jet dichotomy) for the genuine Gaussian field: final assembly
(paper: the paper Theorem `thm:dichotomy`; proof of Theorem `thm:dichotomy` and
"Singularity half of Theorem `thm:dichotomy`")

`Microergodic/Theorem1/KarhunenLoeveStep.lean` reduced Theorem `thm:dichotomy` for the genuine field laws `fieldLawOfDensity F.f` to the
two fields H4 (`hs_le`) and H5 (`tapered_cosines`) of `ClassicalFacts`, stated for the genuine
`hsSqGenuine F θ θ' U = ‖𝒯 - I‖²_HS` (`𝒯 = compOpFam`, the compression of multiplication by `f_θ'/f_θ` to the
spectral space of `L²(U)`). Here:

* **H4 is proved** (`hs_le_genuine`), from `GaussianLean.hsNormSq_compOp_sub_one_le`
  (reproducing kernel of `U`, the pointwise bound on `𝒲`, Bessel, compression, multiplication operator);
* **H5 is proved from one analytic hypothesis** (`tapered_cosines_genuine`): the tapered cosines are realized as
  genuine unit vectors `𝐞_k = taperVec` of the spectral space (with a real `C_c^∞` taper in `U`), whose Gram
  matrix is the cosine form (`abs_inner_taperVec_le`, so the Bessel item follows from Lemma `lem:loc`, Schur and
  the Hilbert–Schmidt step of `Microergodic/Theorem1/TaperedCosinesBessel.lean`), and whose diagonal entries are `Q_{f'}(ψ_k)/Q_f(ψ_k) - 1`
  (`inner_compOp_sub_one_taperVec`, so the diagonal item follows from `diag_asymptotics`) — provided the localized
  variances have the expansions given by Lemma `lem:smooth` for the jet (`JetFamily.LocVarExpansions`).
* `thm_dichotomy_final`: **Theorem `thm:dichotomy` for the genuine stationary Gaussian field**, assuming only
  Assumption `ass:A`, (B1), measurability and evenness of the densities, and `JetFamily.LocVarExpansions`;
  `thm_dichotomy_final_iff`, and `isMicroergodic_iff_factorsThrough_jet_final` (microergodic ⇔ function of the
  `d`-jet).

The hypothesis `LocVarExpansions` is further reduced in `Microergodic/Theorem1/LocVarExpansions.lean` to the symbol bounds of the cut-off jet
terms (the only input of Lemma `lem:smooth` that is not formalized).
-/

namespace Microergodic

open GaussianLean MeasureTheory Bornology
open scoped ENNReal NNReal InnerProductSpace ComplexConjugate

set_option linter.unusedSectionVars false

variable {d : ℕ} {Θ : Type*} (F : JetFamily Θ d)

/-- The window `χ̂` of a real taper `χ` (paper's convention `χ̂(ξ) = ∫ χ(t) e^{-iξ·t} dt`). -/
noncomputable abbrev taperWindow (χ : Freq d → ℝ) : Freq d → ℂ := paperFT (fun t => (χ t : ℂ))

/-- **The expansions of the localized variances (conclusion of Lemma `lem:smooth` for the jet).**
(paper: *The diagonal entries*; Lemma `lem:smooth`.)
For every real taper `χ ∈ C_c^∞` with `∫ χ ≠ 0`, every pair `θ, θ'` and the first index `j ≤ J` at which the jet
coefficients differ, the localized variances `v_g(k) = ∫ g(ω)|χ̂(ω - k)|² dω` satisfy, for `|k| ≥ K₁`,
* `|v_{f_θ}(k) - P c_0(θ, k/|k|) |k|^{-2β}| ≤ E₂ |k|^{-2β-δ}`,
* `|v_{f_θ'}(k) - v_{f_θ}(k) - P Δc_j(k/|k|) |k|^{-2β-γ_j}| ≤ E₁ |k|^{-2β-γ_j-δ}`,
for some `P > 0` (in the paper `P = ‖χ̂‖²`) and `δ > 0`. -/
def JetFamily.LocVarExpansions : Prop :=
  ∀ χ : Freq d → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun t => (χ t : ℂ)) →
    HasCompactSupport (fun t => (χ t : ℂ)) → ∫ t, χ t ≠ 0 →
    ∀ θ θ' : Θ, ∀ j ≤ F.J, (∀ i < j, ∀ y : Freq d, ‖y‖ = 1 → F.c θ i y = F.c θ' i y) →
      (∃ y : Freq d, ‖y‖ = 1 ∧ F.c θ j y ≠ F.c θ' j y) →
      ∃ P δ E₁ E₂ K₁ : ℝ, 0 < P ∧ 0 < δ ∧
        (∀ k : Freq d, K₁ ≤ ‖k‖ →
          |locVar (F.f θ) (taperWindow χ) k - P * F.c θ 0 (dir k) * ‖k‖ ^ (-(2 * F.β))| ≤
            E₂ * ‖k‖ ^ (-(2 * F.β) - δ)) ∧
        (∀ k : Freq d, K₁ ≤ ‖k‖ →
          |(locVar (F.f θ') (taperWindow χ) k - locVar (F.f θ) (taperWindow χ) k) -
              P * (F.c θ' j (dir k) - F.c θ j (dir k)) * ‖k‖ ^ (-(2 * F.β) - F.γ j)| ≤
            E₁ * ‖k‖ ^ (-(2 * F.β) - F.γ j - δ))

variable {F}

lemma bounds_neg (hA : F.AssumptionA) (θ : Θ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ (∀ ω, c * (1 + ‖ω‖) ^ (-(2 * F.β)) ≤ F.f θ ω) ∧
      (∀ ω, F.f θ ω ≤ C * (1 + ‖ω‖) ^ (-(2 * F.β))) ∧ (∀ ω, 0 < F.f θ ω) ∧ (∀ ω, F.f θ ω ≤ C) := by
  obtain ⟨c, C, hc, hC, hb⟩ := hA.bounds θ
  have hlow : ∀ ω, c * (1 + ‖ω‖) ^ (-(2 * F.β)) ≤ F.f θ ω := fun ω => by simpa [neg_mul] using (hb ω).1
  have hup : ∀ ω, F.f θ ω ≤ C * (1 + ‖ω‖) ^ (-(2 * F.β)) := fun ω => by simpa [neg_mul] using (hb ω).2
  have hβ : 0 ≤ 2 * F.β := by
    have := hA.beta_gt; have : (0 : ℝ) ≤ d := Nat.cast_nonneg d; linarith
  refine ⟨c, C, hc, hC, hlow, hup, fun ω => lt_of_lt_of_le (mul_pos hc (Real.rpow_pos_of_pos (by positivity) _))
    (hlow ω), fun ω => (hup ω).trans ?_⟩
  have : (1 + ‖ω‖) ^ (-(2 * F.β)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg ω]) (by linarith)
  nlinarith

/-! ### H4 -/

/-- **H4 (`ClassicalFacts.hs_le`) for the genuine field, proved**: `‖𝒯 - I‖²_HS ≤ C_U ∫ (f_θ'/f_θ - 1)²`. -/
theorem hs_le_genuine (hA : F.AssumptionA) (hmeas : ∀ θ, Measurable (F.f θ)) :
    ∀ θ θ' U, IsOpen U → IsBounded U →
      ∃ C : ℝ≥0, hsSqGenuine F θ θ' U ≤ C * ∫⁻ ω, ENNReal.ofReal ((F.f θ' ω / F.f θ ω - 1) ^ 2) := by
  intro θ θ' U _ hUb
  have h := JetFamily.regular_of_assumptionA hA hmeas θ θ'
  have := h.isFiniteMeasure
  obtain ⟨c, C, hc, -, hlow, hup, -, -⟩ := bounds_neg hA θ
  have hβ : 0 ≤ 2 * F.β := by
    have := hA.beta_gt; have : (0 : ℝ) ≤ d := Nat.cast_nonneg d; linarith
  rw [hsSqGenuine_eq F h, compOpFam]
  exact hsNormSq_compOp_sub_one_le (hmeas θ) h.1 hc hβ hlow hup (hmeas θ') h.aesm h.bound hUb

/-! ### H5 -/

/-- `‖𝒯 - I‖²_HS` computed in a Hilbert basis, in the form used by `tapered_cosines_of_model`. -/
lemma hsSqGenuine_eq_hsSqWith {θ θ' : Θ} (h : F.Regular θ θ') (U : Set (Freq d))
    [IsFiniteMeasure (spectralMeasure volume (F.f θ))] :
    hsSqGenuine F θ θ' U = Microergodic.hsSqWith
      (stdHilbertBasis ℝ (spectralSpace (spectralMeasure volume (F.f θ)) U)) (compOpFam F h U - 1) := by
  rw [hsSqGenuine_eq F h, hsNormSq, GaussianLean.hsSqWith, Microergodic.hsSqWith]
  congr 1; funext i
  rw [← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]

/-- **H5 (`ClassicalFacts.tapered_cosines`) for the genuine field**, from `LocVarExpansions`: the tapered cosines
are genuine unit vectors of the spectral space, their Gram matrix is the cosine form and their diagonal entries are
`Q_{f'}(ψ_k)/Q_f(ψ_k) - 1` (all proved); Lemma `lem:loc`, the Schur test, the Hilbert–Schmidt step and
`diag_asymptotics` then give both items. -/
theorem tapered_cosines_genuine (hA : F.AssumptionA) (hB : F.AssumptionB1)
    (heven : ∀ θ ω, F.f θ (-ω) = F.f θ ω) (hmeas : ∀ θ, Measurable (F.f θ))
    (hexp : F.LocVarExpansions) :
    ∀ θ θ' U, IsOpen U → IsBounded U → U.Nonempty →
      ∃ a : ℝ, 0 < a ∧ ∃ K₀ : ℝ, ∃ B : ℝ≥0, ∃ t : (Fin d → ℤ) → ℝ,
        (∀ s : Finset (Fin d → ℤ), (∀ m ∈ s, LexPos m ∧ K₀ ≤ ‖latticePt d a m‖) →
          ∑ m ∈ s, ENNReal.ofReal (t m ^ 2) ≤ B * hsSqGenuine F θ θ' U) ∧
        (∀ j ≤ F.J, (∀ i < j, ∀ y : Freq d, ‖y‖ = 1 → F.c θ i y = F.c θ' i y) →
          (∃ y : Freq d, ‖y‖ = 1 ∧ F.c θ j y ≠ F.c θ' j y) →
          ∃ C δ' K₁ : ℝ, 0 < δ' ∧ ∀ m : Fin d → ℤ, LexPos m → K₁ ≤ ‖latticePt d a m‖ →
            |t m - (F.c θ' j (dir (latticePt d a m)) - F.c θ j (dir (latticePt d a m))) /
                F.c θ 0 (dir (latticePt d a m)) * ‖latticePt d a m‖ ^ (-F.γ j)|
              ≤ C * ‖latticePt d a m‖ ^ (-F.γ j - δ')) := by
  intro θ θ' U hUo _ hne
  obtain ⟨χ, hχ, hχs, hχU, hχi, hχpos⟩ := exists_taper hUo hne
  obtain ⟨hAd, hAc, hreal, hA0⟩ := taper_window_props hχ hχs hχpos.ne'
  have h := JetFamily.regular_of_assumptionA hA hmeas θ θ'
  have := h.isFiniteMeasure
  obtain ⟨c, C, hc, hC, hlow, hup, hfpos, hfb⟩ := bounds_neg hA θ
  obtain ⟨c', C', hc', hC', hlow', hup', hfpos', hfb'⟩ := bounds_neg hA θ'
  have hf0 : ∀ ω, 0 ≤ F.f θ ω := fun ω => (hfpos ω).le
  have hfb'' : ∀ ω, |F.f θ' ω| ≤ C' := fun ω => by rw [abs_of_pos (hfpos' ω)]; exact hfb' ω
  have hβ : 0 ≤ 2 * F.β := by
    have := hA.beta_gt; have : (0 : ℝ) ≤ d := Nat.cast_nonneg d; linarith
  set A := taperWindow χ
  set e : (Fin d → ℤ) → spectralSpace (spectralMeasure volume (F.f θ)) U :=
    fun m => taperVec (F.f θ) hχi hχU (latticePt d 1 m)
  have hpos : ∀ k, 0 < cosDiag (F.f θ) A k := fun k =>
    cosDiag_pos (hmeas θ).aestronglyMeasurable hfpos hfb hAd hAc hreal hA0 k
  have he : ∀ m, ‖e m‖ = 1 := fun m =>
    norm_taperVec h.1 (hmeas θ).aestronglyMeasurable hf0 hfb hχi hχU hAd hAc _ (hpos _)
  have hgram : ∀ m m', |⟪e m, e m'⟫_ℝ| ≤
      ‖cosForm (F.f θ) A (latticePt d 1 m) (latticePt d 1 m')‖ /
        √(cosDiag (F.f θ) A (latticePt d 1 m) * cosDiag (F.f θ) A (latticePt d 1 m')) := fun m m' =>
    abs_inner_taperVec_le h.1 (hmeas θ).aestronglyMeasurable hf0 hfb hχi hχU hAd hAc _ _
  -- the diagonal entries
  have hdiagId : ∀ m, ⟪(compOpFam F h U - 1) (e m), e m⟫_ℝ =
      cosDiag (F.f θ') A (latticePt d 1 m) / cosDiag (F.f θ) A (latticePt d 1 m) - 1 := fun m =>
    inner_compOp_sub_one_taperVec h.1 (hmeas θ).aestronglyMeasurable hfpos hfb
      (hmeas θ').aestronglyMeasurable hfb'' h.aesm h.bound hχi hχU hAd hAc _ (hpos _)
  refine tapered_cosines_of_model F hA θ θ' (hmeas θ).aestronglyMeasurable
    (stdHilbertBasis ℝ (spectralSpace (spectralMeasure volume (F.f θ)) U)) (compOpFam F h U - 1)
    (hsSqGenuine_eq_hsSqWith h U) hAd hAc hA0 one_pos e he hgram ?_
  intro j hj hprev hdiff
  obtain ⟨P, δ, E₁, E₂, K₁, hP, hδ, hEf, hEd⟩ := hexp χ hχ hχs hχpos.ne' θ θ' j hj hprev hdiff
  obtain ⟨y, hy, -⟩ := hdiff
  have hsne : (Metric.sphere (0 : Freq d) 1).Nonempty := ⟨y, by simpa using hy⟩
  have hcpt := isCompact_sphere (0 : Freq d) 1
  obtain ⟨y₀, hy₀, hmin⟩ := hcpt.exists_isMinOn hsne (hB.coeff_cont θ 0 (Nat.zero_le _))
  obtain ⟨y₁, hy₁, hmax⟩ := hcpt.exists_isMaxOn hsne (hB.coeff_cont θ 0 (Nat.zero_le _))
  obtain ⟨D, hD⟩ := hcpt.exists_bound_of_continuousOn
    ((hB.coeff_cont θ' j hj).sub (hB.coeff_cont θ j hj))
  set mm := F.c θ 0 y₀
  have hmm : 0 < mm := hB.c0_pos θ y₀ (by simpa using hy₀)
  have hsph : ∀ k : Freq d, k ≠ 0 → dir k ∈ Metric.sphere (0 : Freq d) 1 := fun k hk => by
    simpa using norm_dir hk
  set c₀ : Freq d → ℝ := fun k => if k = 0 then mm else F.c θ 0 (dir k)
  set Δ : Freq d → ℝ := fun k => if k = 0 then 0 else F.c θ' j (dir k) - F.c θ j (dir k)
  have hc₀ : ∀ k, mm ≤ c₀ k := fun k => by
    by_cases hk : k = 0
    · simp [c₀, hk]
    · simp only [c₀, hk]; exact hmin (hsph k hk)
  have hc₀' : ∀ k, c₀ k ≤ max mm (F.c θ 0 y₁) := fun k => by
    by_cases hk : k = 0
    · simp [c₀, hk]
    · simp only [c₀, hk]; exact le_trans (hmax (hsph k hk)) (le_max_right _ _)
  have hΔ : ∀ k, |Δ k| ≤ max D 0 := fun k => by
    by_cases hk : k = 0
    · simp [Δ, hk]
    · simp only [Δ, hk]
      have := hD _ (hsph k hk)
      rw [Real.norm_eq_abs] at this
      exact le_trans this (le_max_left _ _)
  have hne0 : ∀ k : Freq d, 1 ≤ ‖k‖ → k ≠ 0 := fun k hk h0 => by
    rw [h0, norm_zero] at hk; linarith
  have hγ0 : 0 ≤ F.γ j := by
    rcases Nat.eq_zero_or_pos j with h0 | h0
    · rw [h0, hB.exponents.gamma_zero]
    · have := hB.exponents.lt_of_lt 0 j h0 (by omega)
      rw [hB.exponents.gamma_zero] at this; exact this.le
  have hEf' : ∀ k : Freq d, max K₁ 1 ≤ ‖k‖ →
      |locVar (F.f θ) A k - P * c₀ k * ‖k‖ ^ (-(2 * F.β))| ≤ E₂ * ‖k‖ ^ (-(2 * F.β) - δ) := by
    intro k hk
    have hk0 := hne0 k (le_trans (le_max_right _ _) hk)
    simp only [c₀, hk0]
    exact hEf k (le_trans (le_max_left _ _) hk)
  have hEd' : ∀ k : Freq d, max K₁ 1 ≤ ‖k‖ →
      |(locVar (F.f θ') A k - locVar (F.f θ) A k) - P * Δ k * ‖k‖ ^ (-(2 * F.β) - F.γ j)| ≤
        E₁ * ‖k‖ ^ (-(2 * F.β) - F.γ j - δ) := by
    intro k hk
    have hk0 := hne0 k (le_trans (le_max_right _ _) hk)
    simp only [Δ, hk0]
    exact hEd k (le_trans (le_max_left _ _) hk)
  obtain ⟨R, K, hRK⟩ := diag_asymptotics hβ hc hlow hup hc' hlow' hup' (hmeas θ).aestronglyMeasurable
    (hmeas θ').aestronglyMeasurable (heven θ) (heven θ') hAd hAc hA0 hP hmm (by linarith) c₀ Δ hc₀ hc₀' hΔ
    hEf' hEd'
  refine ⟨K, δ, max R 1, hδ, fun m _ hm => ?_⟩
  have hk0 := hne0 _ (le_trans (le_max_right _ _) hm)
  have := hRK (latticePt d 1 m) (le_trans (le_max_left _ _) hm)
  simp only [c₀, Δ, hk0] at this
  rw [hdiagId m]
  exact this

/-! ### Theorem `thm:dichotomy` -/

/-- **`ClassicalFacts` for the genuine field from `LocVarExpansions` alone.** -/
theorem classicalFacts_of_locVarExpansions (hA : F.AssumptionA) (hB : F.AssumptionB1)
    (heven : ∀ θ ω, F.f θ (-ω) = F.f θ ω) (hmeas : ∀ θ, Measurable (F.f θ))
    (hint : ∀ θ, Integrable (F.f θ)) (hexp : F.LocVarExpansions) :
    ClassicalFacts F (fieldLawOfDensity F.f hint) ftL2 (hsSqGenuine F) :=
  classicalFacts_genuine F hA hmeas hint (hs_le_genuine hA hmeas)
    (tapered_cosines_genuine hA hB heven hmeas hexp)

/-- **Theorem `thm:dichotomy` (Jet dichotomy) for the genuine stationary Gaussian field.**
Let the family satisfy Assumption `ass:A` and (B1), with measurable even spectral densities, let
`P_θ = fieldLawOfDensity F.f hint θ` be the law on `ℝ^{ℝ^d}` of the centered stationary Gaussian field with spectral
density `f_θ`, and let `D ⊆ ℝ^d` be bounded. If `M_d(θ) = M_d(θ')` then `P_θ|_D ≡ P_θ'|_D`; if `M_d(θ) ≠ M_d(θ')`
and `D` has nonempty interior then `P_θ|_D ⟂ P_θ'|_D`. The only remaining hypothesis is `LocVarExpansions`. -/
theorem thm_dichotomy_final (hA : F.AssumptionA) (hB : F.AssumptionB1)
    (heven : ∀ θ ω, F.f θ (-ω) = F.f θ ω) (hmeas : ∀ θ, Measurable (F.f θ))
    (hint : ∀ θ, Integrable (F.f θ)) (hexp : F.LocVarExpansions)
    (θ θ' : Θ) {D : Set (Freq d)} (hD : IsBounded D) :
    (F.jetMap θ = F.jetMap θ' → LawEquiv (fieldLawOfDensity F.f hint) θ θ' D) ∧
      (F.jetMap θ ≠ F.jetMap θ' → (interior D).Nonempty →
        LawSingular (fieldLawOfDensity F.f hint) θ θ' D) :=
  jet_dichotomy F hA hB heven (classicalFacts_of_locVarExpansions hA hB heven hmeas hint hexp) θ θ' hD

/-- The genuine field laws are probability measures. -/
theorem isProbabilityMeasure_fieldLawOfDensity {f : Θ → Freq d → ℝ} (hint : ∀ θ, Integrable (f θ)) (θ : Θ) :
    IsProbabilityMeasure (fieldLawOfDensity f hint θ) := by
  have := isFiniteMeasure_spectralMeasure volume (hint θ)
  unfold fieldLawOfDensity; infer_instance

/-- Theorem `thm:dichotomy` as two equivalences, for `D` bounded with nonempty interior. -/
theorem thm_dichotomy_final_iff (hA : F.AssumptionA) (hB : F.AssumptionB1)
    (heven : ∀ θ ω, F.f θ (-ω) = F.f θ ω) (hmeas : ∀ θ, Measurable (F.f θ))
    (hint : ∀ θ, Integrable (F.f θ)) (hexp : F.LocVarExpansions)
    (θ θ' : Θ) {D : Set (Freq d)} (hD : IsBounded D) (hDi : (interior D).Nonempty) :
    (LawEquiv (fieldLawOfDensity F.f hint) θ θ' D ↔ F.jetMap θ = F.jetMap θ') ∧
      (LawSingular (fieldLawOfDensity F.f hint) θ θ' D ↔ F.jetMap θ ≠ F.jetMap θ') :=
  have := isProbabilityMeasure_fieldLawOfDensity hint
  jet_dichotomy_iff F hA hB heven (classicalFacts_of_locVarExpansions hA hB heven hmeas hint hexp) θ θ' hD hDi

/-- **Microergodic ⇔ function of the `d`-jet**, for the genuine field (the paper). -/
theorem isMicroergodic_iff_factorsThrough_jet_final {α : Type*} (hA : F.AssumptionA) (hB : F.AssumptionB1)
    (heven : ∀ θ ω, F.f θ (-ω) = F.f θ ω) (hmeas : ∀ θ, Measurable (F.f θ))
    (hint : ∀ θ, Integrable (F.f θ)) (hexp : F.LocVarExpansions)
    {D : Set (Freq d)} (hD : IsBounded D) (hDi : (interior D).Nonempty) (g : Θ → α) :
    IsMicroergodic (fieldLawOfDensity F.f hint) D g ↔ Function.FactorsThrough g F.jetMap :=
  have := isProbabilityMeasure_fieldLawOfDensity hint
  isMicroergodic_iff_factorsThrough_jet F hA hB heven
    (classicalFacts_of_locVarExpansions hA hB heven hmeas hint hexp) hD hDi g

end Microergodic

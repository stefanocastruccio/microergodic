import GaussianLean.KarhunenLoeve.FieldDichotomy
import GaussianLean.KarhunenLoeve.NonCompact

/-!
# Feldman–Hájek for two stationary Gaussian fields, without a compactness hypothesis

* `trim_singular_of_orthogonal_seq`: if `(f_n)` is an orthonormal sequence in `H_μ(U)` that is also orthogonal for
  `𝒯` and `∑ (⟪𝒯 f_n, f_n⟫ - 1)² = ∞`, the restricted laws are mutually singular (coordinates `ζ_n` of the `f_n` are
  i.i.d. `N(0,1)` under `P_μ` and independent `N(0, ⟪𝒯 f_n, f_n⟫)` under `P_{μ'}`; singularity transfers back
  through the `σ_U`-measurable coordinate map — no generation property is needed in this direction).
* `fieldLaw_trim_dichotomy_full`: **for comparable spectral measures (`μ' ≤ C μ`, `μ ≤ C' μ'`) on a separable `E`
  and any `U`**, the laws of the two fields on `σ_U` are equivalent or mutually singular, equivalent iff `𝒯 - I` is
  Hilbert–Schmidt, singular iff not. If `𝒯 - I` is not compact, a greedy `𝒯`-orthogonal orthonormal sequence with
  `|⟪𝒯 f_n, f_n⟫ - 1| ≥ ε` (`KarhunenLoeve.NonCompact`) gives singularity; otherwise `fieldLaw_trim_dichotomy` applies.
-/

open MeasureTheory ProbabilityTheory Measure Filter
open scoped InnerProductSpace NNReal ENNReal

set_option linter.unusedSectionVars false

namespace GaussianLean

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [DecidableEq E] {μ μ' : Measure E} [IsFiniteMeasure μ] [IsFiniteMeasure μ'] {C C' : ℝ≥0}
  (h₁ : μ' ≤ C • μ) (h₂ : μ ≤ C' • μ') (U : Set E)

/-- **Singularity from a `𝒯`-orthogonal orthonormal sequence with `∑ (⟪𝒯 f_n, f_n⟫ - 1)² = ∞`.** -/
theorem trim_singular_of_orthogonal_seq (f : ℕ → gaussianSpace μ U) (hf1 : ∀ n, ‖f n‖ = 1)
    (horth : ∀ m n, m ≠ n → ⟪f m, f n⟫_ℝ = 0) (hT : ∀ m n, m ≠ n → ⟪covOp h₁ h₂ U (f m), f n⟫_ℝ = 0)
    (hns : ¬ Summable fun n => (⟪covOp h₁ h₂ U (f n), f n⟫_ℝ - 1) ^ 2) :
    (gaussianField μ').trim (sigmaU_le U) ⟂ₘ (gaussianField μ).trim (sigmaU_le U) := by
  set A := gaussianSpaceEquiv μ μ' h₁ h₂ U
  set 𝒯 := covOp h₁ h₂ U
  choose ζ hζ using fun n => exists_commonRep_gaussianSpace h₁ h₂ U (f n)
  set Φ : (E → ℝ) → ℕ → ℝ := fun ω n => ζ n ω
  have hΦ : Measurable[sigmaU U] Φ := by
    let _ : MeasurableSpace (E → ℝ) := sigmaU U
    exact measurable_pi_iff.2 fun n => (hζ n).1
  have hζm : ∀ n, Measurable (ζ n) := fun n => (hζ n).1.mono (sigmaU_le U) le_rfl
  have hP : (gaussianField μ).map Φ = gaussPiOn (fun _ => 1) := by
    rw [map_eq_infinitePi_of_orthogonal U μ f horth ζ hζm (fun n => (hζ n).2.1)]
    simp [hf1]
  set lam : ℕ → ℝ := fun n => ⟪𝒯 (f n), f n⟫_ℝ
  have hQ : (gaussianField μ').map Φ = gaussPiOn (fun n => (lam n).toNNReal) := by
    rw [map_eq_infinitePi_of_orthogonal U μ' (fun n => A (f n))
      (fun m n hmn => by rw [← inner_covOp]; exact hT m n hmn) ζ hζm (fun n => (hζ n).2.2)]
    congr 1
    funext n
    rw [← inner_covOp_self]
  have hc := covOp_coercive_pos (C' := C')
  have hbd : ∀ n, ((C' : ℝ) + 1)⁻¹ ≤ lam n ∧ lam n ≤ ‖𝒯‖ := by
    intro n
    constructor
    · have := covOp_coercive h₁ h₂ U (f n)
      rwa [hf1, one_pow, mul_one] at this
    · calc lam n ≤ ‖𝒯 (f n)‖ * ‖f n‖ := real_inner_le_norm _ _
        _ ≤ ‖𝒯‖ * ‖f n‖ * ‖f n‖ := by gcongr; exact 𝒯.le_opNorm _
        _ = ‖𝒯‖ := by rw [hf1]; ring
  have hcoe : ∀ n, ((lam n).toNNReal : ℝ) = lam n := fun n => Real.coe_toNNReal _ (hc.le.trans (hbd n).1)
  have hsing := gaussPiOn_mutuallySingular (fun n => (lam n).toNNReal) hc
    (fun n => by rw [hcoe]; exact hbd n) (by simpa only [hcoe] using hns)
  rw [← hP, ← hQ] at hsing
  exact trim_mutuallySingular_of_map (sigmaU_le U) hΦ hsing

lemma not_trim_equiv_and_singular {P Q : Measure (E → ℝ)} [IsProbabilityMeasure P]
    (he : P.trim (sigmaU_le U) ≪ Q.trim (sigmaU_le U)) (hs : Q.trim (sigmaU_le U) ⟂ₘ P.trim (sigmaU_le U)) :
    False := by
  have h0 := eq_zero_of_absolutelyContinuous_of_mutuallySingular he hs.symm
  have : P.trim (sigmaU_le U) Set.univ = 1 := by
    rw [trim_measurableSet_eq _ (@MeasurableSet.univ _ (sigmaU U)), measure_univ]
  rw [h0] at this; simp at this

/-- **Feldman–Hájek dichotomy for two stationary Gaussian fields on `U`, no compactness hypothesis.** -/
theorem fieldLaw_trim_dichotomy_full [TopologicalSpace.SeparableSpace E] :
    (((gaussianField μ').trim (sigmaU_le U) ≪ (gaussianField μ).trim (sigmaU_le U) ∧
        (gaussianField μ).trim (sigmaU_le U) ≪ (gaussianField μ').trim (sigmaU_le U)) ∨
      (gaussianField μ').trim (sigmaU_le U) ⟂ₘ (gaussianField μ).trim (sigmaU_le U)) ∧
    (((gaussianField μ').trim (sigmaU_le U) ≪ (gaussianField μ).trim (sigmaU_le U) ∧
        (gaussianField μ).trim (sigmaU_le U) ≪ (gaussianField μ').trim (sigmaU_le U)) ↔
      IsHilbertSchmidt (covOp h₁ h₂ U - 1)) ∧
    ((gaussianField μ').trim (sigmaU_le U) ⟂ₘ (gaussianField μ).trim (sigmaU_le U) ↔
      ¬ IsHilbertSchmidt (covOp h₁ h₂ U - 1)) := by
  by_cases hK : IsCompactOperator ((covOp h₁ h₂ U - 1 : gaussianSpace μ U →L[ℝ] gaussianSpace μ U) :
      gaussianSpace μ U → gaussianSpace μ U)
  · exact fieldLaw_trim_dichotomy h₁ h₂ U hK
  obtain ⟨ε, hε, f, hf1, horth, hT, hεf⟩ :=
    exists_orthogonal_seq_of_not_isCompactOperator (covOp h₁ h₂ U) (isSymmetric_covOp h₁ h₂ U) hK
  have hns : ¬ Summable fun n => (⟪covOp h₁ h₂ U (f n), f n⟫_ℝ - 1) ^ 2 := by
    intro hsum
    have ht := hsum.tendsto_atTop_zero
    have hev := ht.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ε ^ 2))
    obtain ⟨n, hn⟩ := hev.exists
    have h1 : ε ^ 2 ≤ (⟪covOp h₁ h₂ U (f n), f n⟫_ℝ - 1) ^ 2 := by
      rw [← sq_abs (_ - 1)]
      exact pow_le_pow_left₀ hε.le (hεf n) 2
    linarith
  have hsing := trim_singular_of_orthogonal_seq h₁ h₂ U f hf1 horth hT hns
  have hnHS : ¬ IsHilbertSchmidt (covOp h₁ h₂ U - 1) := fun h => hK h.isCompactOperator
  refine ⟨Or.inr hsing, ⟨fun he => (not_trim_equiv_and_singular U he.2 hsing).elim, fun h => (hnHS h).elim⟩,
    ⟨fun _ => hnHS, fun _ => hsing⟩⟩

end GaussianLean

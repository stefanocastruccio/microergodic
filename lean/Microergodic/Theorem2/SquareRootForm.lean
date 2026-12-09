import Mathlib
import Microergodic.Theorem2.L2OperatorForm

/-!
# Theorem `thm:fisher` with the paper's literal `𝒞^{1/2}`
(paper: Section `sec:fisher`: `𝓘_∞(θ)[Δ] = ½ ‖𝒞_θ^{-1/2}(∂_Δ𝒞_θ)𝒞_θ^{-1/2}‖²_HS`)

`thm_fisher_L2` holds for every `L²(D)` whitening (`IsL2Whitening`). Here the paper's literal choice is built:

* `ftC`: `ψ ↦ ψ̂ = ∫_D ψ(t) e_t dt`, a bounded `ℂ`-linear map `L²(D; ℂ) → L²(f dω; ℂ)`;
* `covOpL2 = ftC† ftC`: **the covariance operator `𝒞` on `L²(D)`** (bounded, positive, self-adjoint), with
  `⟨𝒞ψ, φ⟩ = kernelForm f ψ φ` on real `ψ, φ` (`re_inner_covOpL2`);
* `sqrtCov = CFC.sqrt covOpL2`: **`𝒞^{1/2}` by Mathlib's continuous functional calculus** (`sqrtCov_mul_self`);
* `sqrtJ`: `ψ ↦ 𝒞^{1/2}ψ` on real `ψ ∈ L²(D)`, corestricted to `sqrtH` = the closure of its range; it is an
  `L²(D)` whitening with dense range and Gram identity `⟪𝒞^{1/2}ψ, 𝒞^{1/2}φ⟫ = ⟨𝒞ψ, φ⟩`;
* `sqrtA`: the paper's `𝒞^{-1/2}(∂_Δ𝒞)𝒞^{-1/2}` (the bounded operator on `sqrtH` with
  `⟪𝒜 𝒞^{1/2}ψ, 𝒞^{1/2}φ⟫ = ⟨(∂_Δ𝒞)ψ, φ⟩`; unique by `sqrtA_unique`), built from `fisherOp` transported by the
  unitary `gramIsometry`;
* `thm_fisher_L2_sqrt`: Theorem `thm:fisher` (a), (b) for `½ ‖𝒞^{-1/2}(∂_Δ𝒞)𝒞^{-1/2}‖²_HS` with this `𝒞^{1/2}`;
* `kernel_exp_eq_cos`: for even integrable `q`, `∫ q(ω) e^{i⟪ω,x⟫} dω = ∫ q(ω) cos⟪ω,x⟫ dω` (so `kernelForm`'s
  cosine kernel is the paper's `∫ e^{iω·x} q`).
-/

namespace GaussianLean

open MeasureTheory Filter Topology
open scoped InnerProductSpace ENNReal

set_option linter.unusedSectionVars false

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E] [DecidableEq E]

/-- **The paper's kernel**: for even integrable `q`, `∫ q(ω) e^{i⟪ω,x⟫} dν = ∫ q(ω) cos⟪ω,x⟫ dν`. -/
lemma kernel_exp_eq_cos (ν : Measure E) [ν.IsNegInvariant] {q : E → ℝ} (hq : Integrable q ν)
    (he : ∀ ω, q (-ω) = q ω) (x : E) :
    ∫ ω, (q ω : ℂ) * Complex.exp (⟪ω, x⟫_ℝ * Complex.I) ∂ν = ((∫ ω, q ω * Real.cos ⟪ω, x⟫_ℝ ∂ν : ℝ) : ℂ) := by
  have hi : Integrable (fun ω => (q ω : ℂ) * Complex.exp (⟪ω, x⟫_ℝ * Complex.I)) ν :=
    Integrable.mono' hq.norm (hq.ofReal.aestronglyMeasurable.mul (Continuous.aestronglyMeasurable (by fun_prop)))
      (Eventually.of_forall fun ω => by
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real])
  have hodd : ∫ ω, q ω * Real.sin ⟪ω, x⟫_ℝ ∂ν = 0 := by
    have h := integral_neg_eq_self (fun ω => q ω * Real.sin ⟪ω, x⟫_ℝ) ν
    simp only [he, inner_neg_left, Real.sin_neg, mul_neg, integral_neg] at h
    linarith
  apply Complex.ext
  · rw [← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm _ hi, Complex.ofReal_re]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    simp [Complex.exp_ofReal_mul_I_re]
  · rw [← Complex.imCLM_apply, ← ContinuousLinearMap.integral_comp_comm _ hi, Complex.ofReal_im, ← hodd]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    simp [Complex.exp_ofReal_mul_I_im]

section Sqrt

variable (μ : Measure E) [IsFiniteMeasure μ] (m : Measure E) [IsFiniteMeasure m]

set_option linter.unusedTactic false in
lemma integral_norm_le_L2 (ψ : Lp ℂ 2 m) :
    ∫ t, ‖ψ t‖ ∂m ≤ ‖ψ‖ * (m Set.univ).toReal ^ (1 / 2 : ℝ) := by
  have hm := (Lp.memLp ψ).aestronglyMeasurable
  have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := 1) (q := 2) (by norm_num) hm
  rw [integral_norm_eq_lintegral_eNorm hm, ← eLpNorm_one_eq_lintegral_eNorm, Lp.norm_def]
  have h2 : eLpNorm ψ 2 m ≠ ⊤ := Lp.eLpNorm_ne_top ψ
  have h3 : m Set.univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top m _)
  refine (ENNReal.toReal_mono (ENNReal.mul_ne_top h2 h3) h).trans_eq ?_
  rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow]
  norm_num
  all_goals exact hm

/-- `ψ ↦ ψ̂ = ∫ ψ(t) e_t dm(t)` as a bounded `ℂ`-linear map `L²(m; ℂ) → L²(μ; ℂ)`. -/
noncomputable def ftC : Lp ℂ 2 m →L[ℂ] Lp ℂ 2 μ :=
  LinearMap.mkContinuous
    { toFun := fun ψ => ∫ t, ψ t • spectralVec μ t ∂m
      map_add' := fun ψ φ => by
        have hi : ∀ χ : Lp ℂ 2 m, Integrable (fun t => χ t • spectralVec μ t) m := fun χ =>
          ((Lp.memLp χ).integrable one_le_two).smul_of_top_left
            (memLp_top_of_bound (continuous_spectralVec μ).aestronglyMeasurable _
              (Eventually.of_forall fun t => (norm_spectralVec μ t).le))
        rw [← integral_add (hi ψ) (hi φ)]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_add ψ φ] with t ht
        rw [ht, Pi.add_apply, add_smul]
      map_smul' := fun c ψ => by
        rw [RingHom.id_apply, ← integral_smul]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_smul c ψ] with t ht
        rw [ht, Pi.smul_apply, smul_eq_mul, mul_smul] }
    (Real.sqrt (spectralCov μ 0) * (m Set.univ).toReal ^ (1 / 2 : ℝ)) fun ψ => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk]
      refine (norm_integral_le_of_norm_le (((Lp.memLp ψ).integrable one_le_two).norm.mul_const
        (Real.sqrt (spectralCov μ 0))) (Eventually.of_forall fun t => ?_)).trans ?_
      · rw [norm_smul, norm_spectralVec]
      · rw [integral_mul_const, mul_comm, mul_assoc]
        exact mul_le_mul_of_nonneg_left ((integral_norm_le_L2 m ψ).trans_eq (mul_comm _ _))
          (Real.sqrt_nonneg _)

lemma ftC_apply (ψ : Lp ℂ 2 m) : ftC μ m ψ = ∫ t, ψ t • spectralVec μ t ∂m := rfl

/-- **The covariance operator `𝒞 = ftC† ftC` on `L²(D)`** (here `L²(m; ℂ)`, `m = λ|_D`). -/
noncomputable def covOpL2 : Lp ℂ 2 m →L[ℂ] Lp ℂ 2 m := ContinuousLinearMap.adjoint (ftC μ m) ∘L ftC μ m

lemma isPositive_covOpL2 : (covOpL2 μ m).IsPositive := ContinuousLinearMap.isPositive_adjoint_comp_self _

lemma isSelfAdjoint_covOpL2 : IsSelfAdjoint (covOpL2 μ m) := (isPositive_covOpL2 μ m).isSelfAdjoint

/-- **`𝒞^{1/2}`**: Mathlib's `|ftC| = CFC.sqrt (ftC† ftC) = CFC.sqrt 𝒞` (continuous functional calculus,
`ContinuousLinearMap.abs_def`). -/
noncomputable def sqrtCov : Lp ℂ 2 m →L[ℂ] Lp ℂ 2 m := (ftC μ m).abs

lemma isPositive_sqrtCov : (sqrtCov μ m).IsPositive := (ftC μ m).isPositive_abs

lemma sqrtCov_comp_self : sqrtCov μ m ∘L sqrtCov μ m = covOpL2 μ m := (ftC μ m).abs_comp_abs

lemma inner_sqrtCov (x y : Lp ℂ 2 m) :
    ⟪sqrtCov μ m x, sqrtCov μ m y⟫_ℂ = ⟪ftC μ m x, ftC μ m y⟫_ℂ := by
  rw [← ContinuousLinearMap.adjoint_inner_left, sqrtCov, ContinuousLinearMap.adjoint_abs,
    ← ContinuousLinearMap.comp_apply, ContinuousLinearMap.abs_comp_abs, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.adjoint_inner_left]

lemma real_inner_Lp_eq_re (ν : Measure E) (x y : Lp ℂ 2 ν) : ⟪x, y⟫_ℝ = RCLike.re ⟪x, y⟫_ℂ := by
  have h := (RCLike.reCLM : ℂ →L[ℝ] ℝ).integral_comp_comm (L2.integrable_inner (𝕜 := ℂ) x y)
  simp only [RCLike.reCLM_apply] at h
  rw [L2.inner_def, L2.inner_def, ← h]
  refine integral_congr_ae (Eventually.of_forall fun a => ?_)
  exact real_inner_eq_re_inner ℂ _ _

/-- Real functions in `L²(m; ℂ)`. -/
noncomputable def ofRealLp : Lp ℝ 2 m →L[ℝ] Lp ℂ 2 m := Complex.ofRealCLM.compLpL 2 m

lemma ftC_ofRealLp (ψ : Lp ℝ 2 m) : ftC μ m (ofRealLp m ψ) = fourierL2 μ m ψ := by
  rw [ftC_apply, fourierL2]
  refine integral_congr_ae ?_
  filter_upwards [Complex.ofRealCLM.coeFn_compLp (p := 2) ψ] with t ht
  rw [show ofRealLp m ψ = Complex.ofRealCLM.compLp ψ from rfl, ht, Complex.ofRealCLM_apply, Complex.coe_smul]
  rfl

/-- `ψ ↦ 𝒞^{1/2}ψ` on real `ψ ∈ L²(m)`, into `L²(m; ℂ)`. -/
noncomputable def sqrtJ₀ : Lp ℝ 2 m →ₗ[ℝ] Lp ℂ 2 m :=
  ((sqrtCov μ m).restrictScalars ℝ ∘L ofRealLp m).toLinearMap

/-- **`H` = the closure of the range of `𝒞^{1/2}`** (on real `L²(m)`). -/
noncomputable def sqrtH : Submodule ℝ (Lp ℂ 2 m) := (LinearMap.range (sqrtJ₀ μ m)).topologicalClosure

instance : CompleteSpace (sqrtH μ m) :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe

/-- **`𝒞^{1/2}` corestricted to the closure of its range.** -/
noncomputable def sqrtJ : Lp ℝ 2 m →ₗ[ℝ] sqrtH μ m :=
  (sqrtJ₀ μ m).codRestrict _ fun ψ => Submodule.le_topologicalClosure _ ⟨ψ, rfl⟩

lemma denseRange_sqrtJ : DenseRange (sqrtJ μ m) := by
  rw [DenseRange, Subtype.dense_iff]
  intro x hx
  rw [sqrtH, Submodule.topologicalClosure_coe] at hx
  refine closure_mono (fun y hy => ?_) hx
  obtain ⟨ψ, rfl⟩ := hy
  exact ⟨_, ⟨ψ, rfl⟩, rfl⟩

lemma inner_sqrtJ (ψ φ : Lp ℝ 2 m) :
    ⟪sqrtJ μ m ψ, sqrtJ μ m φ⟫_ℝ = ⟪fourierL2 μ m ψ, fourierL2 μ m φ⟫_ℝ := by
  show ⟪sqrtCov μ m (ofRealLp m ψ), sqrtCov μ m (ofRealLp m φ)⟫_ℝ = _
  rw [real_inner_Lp_eq_re, inner_sqrtCov, ftC_ofRealLp, ftC_ofRealLp, ← real_inner_Lp_eq_re]

end Sqrt
section Whitening

variable (μ : Measure E) [IsFiniteMeasure μ] (lam : Measure E) (D : Set E) [IsFiniteMeasure (lam.restrict D)]
  [FiniteDimensional ℝ E] [lam.IsOpenPosMeasure] [IsFiniteMeasureOnCompacts lam] (hD : IsOpen D)

/-- The unitary `spectralSpace μ D ≃ closure(range 𝒞^{1/2})`, `ψ̂ ↦ 𝒞^{1/2}ψ`. -/
noncomputable def sqrtGram : spectralSpace μ D ≃ₗᵢ[ℝ] sqrtH μ (lam.restrict D) :=
  gramIsometry (ftL2DS μ lam D hD.measurableSet) (sqrtJ μ (lam.restrict D)) (denseRange_ftL2DS μ lam D hD)
    (denseRange_sqrtJ μ _) fun x y => inner_sqrtJ μ _ x y

variable {s : E → ℝ} (hs : AEStronglyMeasurable s μ) {B : ℝ} (hB : ∀ᵐ ω ∂μ, |s ω| ≤ B)

/-- **The paper's `𝒜 = 𝒞^{-1/2}(∂_Δ𝒞)𝒞^{-1/2}`** on `closure(range 𝒞^{1/2})` (`fisherOp` transported by
`sqrtGram`; it is the bounded operator with `⟪𝒜 𝒞^{1/2}ψ, 𝒞^{1/2}φ⟫ = ⟨(∂_Δ𝒞)ψ, φ⟩`, unique by `sqrtA_unique`). -/
noncomputable def sqrtA : sqrtH μ (lam.restrict D) →L[ℝ] sqrtH μ (lam.restrict D) :=
  ((sqrtGram μ lam D hD).toContinuousLinearEquiv : spectralSpace μ D →L[ℝ] _) ∘L fisherOp μ hs hB D ∘L
    ((sqrtGram μ lam D hD).symm.toContinuousLinearEquiv : _ →L[ℝ] spectralSpace μ D)

lemma inner_sqrtA (ψ φ : Lp ℝ 2 (lam.restrict D)) :
    ⟪sqrtA μ lam D hD hs hB (sqrtJ μ _ ψ), sqrtJ μ _ φ⟫_ℝ =
      ⟪fisherOp μ hs hB D (ftL2DS μ lam D hD.measurableSet ψ), ftL2DS μ lam D hD.measurableSet φ⟫_ℝ := by
  set L := sqrtGram μ lam D hD
  have hL : ∀ χ, L (ftL2DS μ lam D hD.measurableSet χ) = sqrtJ μ _ χ := gramIsometry_apply _ _ _ _ _
  simp only [sqrtA, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv]
  rw [← hL, ← hL, L.symm_apply_apply, L.inner_map_map]

/-- **Uniqueness**: a bounded operator on `closure(range 𝒞^{1/2})` is determined by its form on `range 𝒞^{1/2}`. -/
lemma sqrtA_unique {A A' : sqrtH μ (lam.restrict D) →L[ℝ] sqrtH μ (lam.restrict D)}
    (h : ∀ ψ φ, ⟪A (sqrtJ μ _ ψ), sqrtJ μ _ φ⟫_ℝ = ⟪A' (sqrtJ μ _ ψ), sqrtJ μ _ φ⟫_ℝ) : A = A' := by
  have hd := denseRange_sqrtJ μ (lam.restrict D)
  have h1 : ∀ ψ, A (sqrtJ μ _ ψ) = A' (sqrtJ μ _ ψ) := fun ψ => ext_inner_right ℝ fun v =>
    hd.induction_on v (isClosed_eq (by fun_prop) (by fun_prop)) (h ψ)
  ext1 u
  exact hd.induction_on u (isClosed_eq (by fun_prop) (by fun_prop)) h1

end Whitening

section Density

variable (ν : Measure E) {f g : E → ℝ} (hf : Integrable f ν) (hf0 : ∀ ω, 0 < f ω)
  [IsFiniteMeasure (spectralMeasure ν f)]
  (hs : AEStronglyMeasurable (fun ω => g ω / f ω) (spectralMeasure ν f)) {B : ℝ}
  (hB : ∀ᵐ ω ∂(spectralMeasure ν f), |g ω / f ω| ≤ B) (lam : Measure E) (D : Set E)
  [IsFiniteMeasure (lam.restrict D)]

include hf hf0 in
/-- **`𝒞` is the covariance operator**: `Re ⟨𝒞ψ, φ⟩ = kernelForm f ψ φ` for real `ψ, φ ∈ L²(D)`. -/
theorem inner_covOpL2 (ψ φ : Lp ℝ 2 (lam.restrict D)) :
    ⟪covOpL2 (spectralMeasure ν f) _ (ofRealLp _ ψ), ofRealLp _ φ⟫_ℝ = kernelForm lam D ν f ψ φ := by
  rw [real_inner_Lp_eq_re, covOpL2, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left,
    ← real_inner_Lp_eq_re, ftC_ofRealLp, ftC_ofRealLp]
  exact inner_ftL2D ν hf hf0 lam D ψ φ

include hf hf0 in
/-- **The paper's literal `(𝒞^{1/2}, closure(range 𝒞^{1/2}), 𝒞^{-1/2}(∂_Δ𝒞)𝒞^{-1/2})` is an `L²(D)` whitening**:
dense range, Gram identity `⟪𝒞^{1/2}ψ, 𝒞^{1/2}φ⟫ = ⟨𝒞ψ, φ⟩`, and the `𝒜` condition. -/
theorem isL2Whitening_sqrt [FiniteDimensional ℝ E] [lam.IsOpenPosMeasure] [IsFiniteMeasureOnCompacts lam]
    (hD : IsOpen D) :
    IsL2Whitening lam D ν f g (sqrtJ (spectralMeasure ν f) (lam.restrict D))
      (sqrtA (spectralMeasure ν f) lam D hD hs hB) where
  dense := denseRange_sqrtJ _ _
  cov ψ φ := (inner_sqrtJ _ _ ψ φ).trans (inner_ftL2D ν hf hf0 lam D ψ φ)
  form ψ φ := (inner_sqrtA _ lam D hD hs hB ψ φ).trans
    (inner_fisherOp_ftL2DS ν hf hf0 hs hB lam D hD.measurableSet ψ φ)

end Density

end GaussianLean

namespace Microergodic

open GaussianLean MeasureTheory Filter
open scoped ENNReal NNReal InnerProductSpace

set_option linter.unusedSectionVars false

variable {d : ℕ} {Θ : Type*} {F : JetFamily Θ d}

lemma ae_abs_div_le (hA : F.AssumptionA) {θ : Θ} (hfm : Measurable (F.f θ)) {g : Freq d → ℝ}
    (hgm : Measurable g) {Ks : ℝ} (hg : ∀ ω, |g ω| ≤ Ks * F.f θ ω) :
    ∀ᵐ ω ∂(spectralMeasure volume (F.f θ)), |g ω / F.f θ ω| ≤ Ks :=
  Eventually.of_forall fun ω => by
    have h := (JetFamily.fisherRegular_of hA hfm hgm hg).2.2.2.1 ω
    rw [abs_div, abs_of_pos h, div_le_iff₀ h]
    exact hg ω

/-- **Theorem `thm:fisher` with the paper's literal `𝒞_θ^{1/2}`.** Under the hypotheses of `thm_fisher_L2`, with
`𝒞_θ^{1/2} = CFC.sqrt 𝒞_θ` (`sqrtCov`, `sqrtJ`) onto `H = closure(range 𝒞_θ^{1/2})` and
`𝒜 = 𝒞_θ^{-1/2}(∂_Δ𝒞_θ)𝒞_θ^{-1/2}` (`sqrtA`), `𝓘_∞(θ)[Δ] = ½ ‖𝒜‖²_HS` satisfies:
(a) if `∂_Δ M_d(θ) ≠ 0` and `D ≠ ∅`, `𝓘_∞(θ)[Δ] = ∞`; (b) if `∂_Δ M_d(θ) = 0`, `𝓘_∞(θ)[Δ] ≤ C_D ∫ s_Δ² < ∞`. -/
theorem thm_fisher_L2_sqrt (hA : F.AssumptionA) (hB : F.AssumptionB_paper) {θ : Θ}
    (hfe : ∀ ω, F.f θ (-ω) = F.f θ ω) (hfm : Measurable (F.f θ)) {g : Freq d → ℝ} (hgm : Measurable g)
    (hge : ∀ ω, g (-ω) = g ω) {Ks : ℝ} (hg : ∀ ω, |g ω| ≤ Ks * F.f θ ω) {dc : ℕ → Freq d → ℝ}
    (hexp : F.IsExpansion g dc) (hdc : CoeffFamilyC2 F.J dc)
    {D : Set (Freq d)} (hD : Bornology.IsBounded D) (hDo : IsOpen D)
    [IsFiniteMeasure (spectralMeasure volume (F.f θ))] [IsFiniteMeasure (volume.restrict D)] :
    let 𝒜 := sqrtA (spectralMeasure volume (F.f θ)) volume D hDo (hgm.div hfm).aestronglyMeasurable
      (ae_abs_div_le hA hfm hgm hg)
    IsL2Whitening volume D volume (F.f θ) g (sqrtJ (spectralMeasure volume (F.f θ)) (volume.restrict D)) 𝒜 ∧
    ((∃ j ≤ F.J, ∃ y : Freq d, ‖y‖ = 1 ∧ dc j y ≠ 0) → D.Nonempty → 2⁻¹ * hsNormSq 𝒜 = ⊤) ∧
      ((∀ j ≤ F.J, ∀ y : Freq d, ‖y‖ = 1 → dc j y = 0) →
        ∃ CD : ℝ≥0, 2⁻¹ * hsNormSq 𝒜 ≤ CD * ∫⁻ ω, ENNReal.ofReal ((g ω / F.f θ ω) ^ 2) ∧
          ∫⁻ ω, ENNReal.ofReal ((g ω / F.f θ ω) ^ 2) < ⊤) := by
  intro 𝒜
  have hreg := JetFamily.fisherRegular_of hA hfm hgm hg
  have hw : IsL2Whitening volume D volume (F.f θ) g (sqrtJ (spectralMeasure volume (F.f θ)) (volume.restrict D))
      𝒜 := isL2Whitening_sqrt volume hreg.1 hreg.2.2.2.1 _ _ volume D hDo
  exact ⟨hw, (thm_fisher_L2 hA hB hfe hfm hgm hge hg hexp hdc hD hDo).2 _ _ hw⟩

end Microergodic

import Mathlib
import GaussianLean.ComparisonOperator.FourierL2

/-!
# The pointwise Fourier transform `ψ̂` and its `L²(μ)` class

`fourierU λ ψ ω = ψ̂(ω) = ∫ ψ(t) e^{i⟪ω, t⟫} dλ(t)` (the paper's convention, `λ = dt`). For `ψ ∈ L¹(λ)`:

* `continuous_fourierU`, `norm_fourierU_le`: `ψ̂` is continuous and `|ψ̂| ≤ ‖ψ‖_{L¹}`, so `ψ̂ ∈ L²(μ)` for every finite
  `μ` (`memLp_fourierU`);
* `fourierL2_eq_toLp` (**Bochner = pointwise**): the `L²(μ)`-valued integral `∫ ψ(t) e_t dt` of `GaussianLean/ComparisonOperator/FourierL2.lean` is
  the class of `ψ̂` (Fubini, tested against every `h ∈ L²(μ)`);
* `topologicalClosure_ftL2Submodule` (**the paper's `𝒲`**): for `U` open, the closure of
  `{ψ̂ : ψ ∈ L²(U)}` (`ftL2Submodule`, described pointwise by `mem_ftL2Submodule_iff`) is `spectralSpace μ U`.
-/

namespace GaussianLean

open MeasureTheory Filter
open scoped InnerProductSpace ENNReal

set_option linter.unusedSectionVars false

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [DecidableEq E] [SecondCountableTopology E] (lam : Measure E)

/-- `ψ̂(ω) = ∫ ψ(t) e^{i⟪ω, t⟫} dλ(t)`. -/
noncomputable def fourierU (ψ : E → ℝ) (ω : E) : ℂ := ∫ t, ψ t • spectralExp t ω ∂lam

lemma continuous_spectralExp_left (ω : E) : Continuous fun t : E => spectralExp t ω := by
  unfold spectralExp; fun_prop

lemma continuous_spectralExp_uncurry : Continuous fun z : E × E => spectralExp z.2 z.1 := by
  unfold spectralExp; fun_prop

lemma integrable_smul_spectralExp {ψ : E → ℝ} (hψ : Integrable ψ lam) (ω : E) :
    Integrable (fun t => ψ t • spectralExp t ω) lam :=
  Integrable.mono' hψ.norm (hψ.aestronglyMeasurable.smul (continuous_spectralExp_left ω).aestronglyMeasurable)
    (Eventually.of_forall fun t => by rw [norm_smul, norm_spectralExp, mul_one])

theorem continuous_fourierU {ψ : E → ℝ} (hψ : Integrable ψ lam) : Continuous (fourierU lam ψ) :=
  continuous_of_dominated (bound := fun t => ‖ψ t‖)
    (fun ω => (integrable_smul_spectralExp lam hψ ω).aestronglyMeasurable)
    (fun ω => Eventually.of_forall fun t => by rw [norm_smul, norm_spectralExp, mul_one]) hψ.norm
    (Eventually.of_forall fun t => (continuous_spectralExp t).const_smul (ψ t))

theorem norm_fourierU_le (ψ : E → ℝ) (ω : E) : ‖fourierU lam ψ ω‖ ≤ ∫ t, ‖ψ t‖ ∂lam := by
  refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  simp only [norm_smul, norm_spectralExp, mul_one]

theorem memLp_fourierU (μ : Measure E) [IsFiniteMeasure μ] {ψ : E → ℝ} (hψ : Integrable ψ lam) :
    MemLp (fourierU lam ψ) 2 μ :=
  MemLp.of_bound (continuous_fourierU lam hψ).aestronglyMeasurable _
    (Eventually.of_forall (norm_fourierU_le lam ψ))

variable [SFinite lam]

/-- **The Bochner integral `∫ ψ(t) e_t dt ∈ L²(μ)` is the class of the pointwise transform `ψ̂`.** -/
theorem fourierL2_eq_toLp (μ : Measure E) [IsFiniteMeasure μ] {ψ : E → ℝ} (hψ : Integrable ψ lam) :
    fourierL2 μ lam ψ = (memLp_fourierU lam μ hψ).toLp (fourierU lam ψ) := by
  refine ext_inner_left ℝ fun h => ?_
  set G : E → E → ℝ := fun ω t => ψ t * ⟪(h : E → ℂ) ω, spectralExp t ω⟫_ℝ
  have hhint : Integrable (h : E → ℂ) μ := (Lp.memLp h).integrable one_le_two
  have h1 : AEStronglyMeasurable (fun z : E × E => ψ z.2) (μ.prod lam) := hψ.aestronglyMeasurable.comp_snd
  have h2 : AEStronglyMeasurable (fun z : E × E => (h : E → ℂ) z.1) (μ.prod lam) :=
    (Lp.aestronglyMeasurable h).comp_fst
  have h3 : AEStronglyMeasurable (fun z : E × E => spectralExp z.2 z.1) (μ.prod lam) :=
    continuous_spectralExp_uncurry.aestronglyMeasurable
  have h4 : AEStronglyMeasurable (fun z : E × E => ⟪(h : E → ℂ) z.1, spectralExp z.2 z.1⟫_ℝ) (μ.prod lam) :=
    h2.inner h3
  have h5 : AEStronglyMeasurable (Function.uncurry G) (μ.prod lam) := h1.mul h4
  have h6 : Integrable (fun z : E × E => ‖(h : E → ℂ) z.1‖ * ‖ψ z.2‖) (μ.prod lam) :=
    hhint.norm.mul_prod hψ.norm
  have hG : Integrable (Function.uncurry G) (μ.prod lam) := by
    refine Integrable.mono' h6 h5 (Eventually.of_forall fun z => ?_)
    simp only [Function.uncurry, G, norm_mul]
    rw [mul_comm ‖(h : E → ℂ) z.1‖]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    calc ‖⟪(h : E → ℂ) z.1, spectralExp z.2 z.1⟫_ℝ‖ ≤ ‖(h : E → ℂ) z.1‖ * ‖spectralExp z.2 z.1‖ :=
          norm_inner_le_norm _ _
      _ = ‖(h : E → ℂ) z.1‖ := by rw [norm_spectralExp, mul_one]
  -- left side: `⟪h, ∫ ψ(t) e_t dt⟫ = ∫_t ψ(t) ∫_ω ⟪h(ω), e_t(ω)⟫ dμ dλ`
  have hL : ⟪h, fourierL2 μ lam ψ⟫_ℝ = ∫ t, ∫ ω, G ω t ∂μ ∂lam := by
    rw [fourierL2, ← integral_inner (integrable_smul_spectralVec μ lam hψ) h]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    simp only [G]
    rw [real_inner_smul_right, L2.inner_def, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [spectralVec_ae μ t] with ω hω
    rw [hω]
  -- right side: `⟪h, ψ̂⟫ = ∫_ω ∫_t ψ(t) ⟪h(ω), e_t(ω)⟫ dλ dμ`
  have hR : ⟪h, (memLp_fourierU lam μ hψ).toLp (fourierU lam ψ)⟫_ℝ = ∫ ω, ∫ t, G ω t ∂lam ∂μ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [MemLp.coeFn_toLp (memLp_fourierU lam μ hψ)] with ω hω
    rw [hω, fourierU, ← integral_inner (integrable_smul_spectralExp lam hψ ω)]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    simp only [G, real_inner_smul_right]
  rw [hL, hR, integral_integral_swap hG]

/-- The real subspace `{ψ̂ : ψ ∈ L²(U)}` of `L²(μ; ℂ)` (`ψ ∈ L²(λ) ∩ L¹(λ)`, `ψ = 0` off `U`; for `λ(U) < ∞` the
`L¹` condition is automatic, `integrable_of_memLp_two_of_support`): the paper's `𝒲` before closure. -/
noncomputable def ftL2Submodule (μ : Measure E) [IsFiniteMeasure μ] (U : Set E) : Submodule ℝ (Lp ℂ 2 μ) where
  carrier := {g | ∃ ψ : E → ℝ, MemLp ψ 2 lam ∧ Integrable ψ lam ∧ (∀ t ∉ U, ψ t = 0) ∧ g = fourierL2 μ lam ψ}
  add_mem' := by
    rintro _ _ ⟨ψ, hψ2, hψ, hψU, rfl⟩ ⟨φ, hφ2, hφ, hφU, rfl⟩
    refine ⟨ψ + φ, hψ2.add hφ2, hψ.add hφ, fun t ht => by simp [hψU t ht, hφU t ht], ?_⟩
    rw [fourierL2_add μ lam hψ hφ]
  zero_mem' := ⟨0, MemLp.zero, integrable_zero _ _ _, fun _ _ => rfl, by simp [fourierL2]⟩
  smul_mem' := by
    rintro c _ ⟨ψ, hψ2, hψ, hψU, rfl⟩
    exact ⟨c • ψ, hψ2.const_smul c, hψ.smul c, fun t ht => by simp [hψU t ht],
      (fourierL2_smul μ lam c ψ).symm⟩

/-- **The paper's `𝒲`**: for `U` open, the closure of `{ψ̂ : ψ ∈ L²(U)}` in `L²(μ; ℂ)` (real span) is
`spectralSpace μ U = closure span_ℝ{e_t : t ∈ U}`. -/
theorem topologicalClosure_ftL2Submodule [FiniteDimensional ℝ E] [lam.IsOpenPosMeasure]
    [IsFiniteMeasureOnCompacts lam] (μ : Measure E) [IsFiniteMeasure μ] {U : Set E} (hU : IsOpen U) :
    (ftL2Submodule lam μ U).topologicalClosure = spectralSpace μ U := by
  apply le_antisymm
  · refine Submodule.topologicalClosure_minimal _ ?_ (by unfold spectralSpace; exact isClosed_closedSpan _)
    rintro _ ⟨ψ, -, hψ, hψU, rfl⟩
    exact fourierL2_mem_spectralSpace μ lam hψ hψU
  · unfold spectralSpace closedSpan
    refine Submodule.topologicalClosure_minimal _ ?_ (Submodule.isClosed_topologicalClosure _)
    rw [Submodule.span_le]
    rintro _ ⟨t, rfl⟩
    exact spectralVec_mem_closure_of_forall μ lam hU t.2 _ fun ψ hψ hψ2 hψU => ⟨ψ, hψ2, hψ, hψU, rfl⟩

end GaussianLean

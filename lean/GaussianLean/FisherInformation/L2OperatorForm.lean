import Mathlib
import GaussianLean.FisherInformation.Operator
import GaussianLean.ComparisonOperator.FourierPointwise

/-!
# The Fisher information in the paper's `L²(D)` operator form
(paper: Section `sec:fisher`: `𝓘_∞(θ)[Δ] = ½ ‖𝒞^{-1/2}(∂_Δ𝒞)𝒞^{-1/2}‖²_HS`, where `𝒞`, `∂_Δ𝒞` are the
operators on `L²(D)` with kernels `∫ e^{iω·(t-s)} f(ω) dω`, `∫ e^{iω·(t-s)} ∂_Δ f(ω) dω`, and
`𝒜 = 𝒞^{-1/2}(∂_Δ𝒞)𝒞^{-1/2}` is defined by the form `⟨𝒜 𝒞^{1/2}ψ, 𝒞^{1/2}ψ'⟩ = ⟨(∂_Δ𝒞)ψ, ψ'⟩`;
proof of Theorem `thm:fisher`(b): "`𝒞^{1/2}ψ ↦ ψ̂` extends to an isometry onto `𝒲`")

`fisherInfo μ hs hB D` (`GaussianLean/FisherInformation/Operator.lean`) is `½ ‖𝒜‖²_HS` for `𝒜 = P M_s P` on the spectral space
`spectralSpace μ D` (isometric to the Gaussian space `H(D)`). Here we prove that it **is** the paper's `L²(D)` quantity.

The paper's data are abstracted as an *`L²(D)` whitening* (`IsL2Whitening`): a Hilbert space `H`, a linear map
`J : L²(D) → H` with dense range and `⟪Jψ, Jψ'⟫ = ⟨𝒞ψ, ψ'⟩` (the paper's `J = 𝒞^{1/2}`, `H = closure(range 𝒞^{1/2})`),
and a bounded `𝒜` on `H` with `⟪𝒜 Jψ, Jψ'⟫ = ⟨(∂_Δ𝒞)ψ, ψ'⟩`. The bilinear forms of `𝒞` and `∂_Δ𝒞` are written with
their kernels, `⟨𝒦_q ψ, ψ'⟩ = ∫_D ∫_D ψ(t) k_q(t - s) ψ'(s) ds dt`, `k_q(x) = ∫ q(ω) cos⟪ω, x⟫ dω` (`kernelForm`; the
paper's kernel `∫ e^{iω·x} q(ω) dω` for even `q`).

* `hsNormSq_eq_of_gram` (abstract): two dense maps `J`, `T` with the same Gram form give a unitary `L` with `L J = T`
  (`LinearEquiv.extendOfIsometry`), and operators with the same form on the generators have equal HS norms.
* `inner_ftL2D`, `inner_fisherOp_ftL2DS`: `ψ ↦ ψ̂` (`ftL2DS`, into the spectral space) is such a `J`, with `𝒜 = fisherOp`
  (Bochner integrals in `L²(μ)`, no Fubini needed).
* `denseRange_ftL2DS`: `{ψ̂}` is dense in the spectral space (`topologicalClosure_ftL2Submodule`, `D` open).
* `fisherInfo_eq_of_isL2Whitening`: **for every `L²(D)` whitening, `½ ‖𝒜‖²_HS = fisherInfo`**;
  `isL2Whitening_ftL2DS`: one exists.
-/

namespace GaussianLean

open MeasureTheory Filter Topology
open scoped InnerProductSpace ENNReal

set_option linter.unusedSectionVars false

/-! ### Abstract: equal Gram forms give unitarily equivalent operators -/

section Abstract

variable {V H S : Type*} [AddCommGroup V] [Module ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [CompleteSpace S]
  (J : V →ₗ[ℝ] H) (T : V →ₗ[ℝ] S) (hJ : DenseRange J) (hT : DenseRange T)
  (h : ∀ x y, ⟪T x, T y⟫_ℝ = ⟪J x, J y⟫_ℝ)

/-- The unitary `H ≃ S` with `J x ↦ T x`. -/
noncomputable def gramIsometry : H ≃ₗᵢ[ℝ] S :=
  (LinearEquiv.refl ℝ V).extendOfIsometry J T hJ hT fun x => by
    simp only [LinearEquiv.refl_apply, norm_eq_sqrt_real_inner, h]

lemma gramIsometry_apply (x : V) : gramIsometry J T hJ hT h (J x) = T x :=
  LinearEquiv.extendOfIsometry_eq _ _ _ _ _ _ x

include hJ hT h in
/-- **Operators with the same form on dense generators with equal Gram data have equal HS norms.** -/
theorem hsNormSq_eq_of_gram (A : H →L[ℝ] H) (B : S →L[ℝ] S)
    (hAB : ∀ x y, ⟪A (J x), J y⟫_ℝ = ⟪B (T x), T y⟫_ℝ) : hsNormSq A = hsNormSq B := by
  set L := gramIsometry J T hJ hT h
  have hLJ : ∀ x, L (J x) = T x := gramIsometry_apply J T hJ hT h
  have h1 : ∀ x, A (J x) = L.symm (B (L (J x))) := by
    intro x
    refine ext_inner_right ℝ fun v => ?_
    refine hJ.induction_on v (isClosed_eq (by fun_prop) (by fun_prop)) fun y => ?_
    rw [hAB, ← L.inner_map_map, L.apply_symm_apply, hLJ, hLJ]
  have key : A = (L.symm.toContinuousLinearEquiv : S →L[ℝ] H) ∘L B ∘L
      (L.toContinuousLinearEquiv : H →L[ℝ] S) := by
    ext u
    refine hJ.induction_on u (isClosed_eq (by fun_prop) (by fun_prop)) fun x => ?_
    exact h1 x
  rw [key]
  exact hsNormSq_conj_linearIsometryEquiv L B

end Abstract

/-! ### `ψ ↦ ψ̂` on `L²(D)` -/

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E] [DecidableEq E]

section Fourier

variable (μ : Measure E) [IsFiniteMeasure μ] (lam : Measure E) (D : Set E)

/-- `⟪M ψ̂, φ̂⟫ = ∫∫ ψ(t) ⟪M e_t, e_s⟫ φ(s) ds dt` for a bounded operator `M` on `L²(μ)` (Bochner integrals). -/
theorem inner_clm_fourierL2 (M : Lp ℂ 2 μ →L[ℝ] Lp ℂ 2 μ) {ψ φ : E → ℝ} (hψ : Integrable ψ lam)
    (hφ : Integrable φ lam) :
    ⟪M (fourierL2 μ lam ψ), fourierL2 μ lam φ⟫_ℝ =
      ∫ t, ∫ s, ψ t * ⟪M (spectralVec μ t), spectralVec μ s⟫_ℝ * φ s ∂lam ∂lam := by
  have hiψ := integrable_smul_spectralVec μ lam hψ
  have hiφ := integrable_smul_spectralVec μ lam hφ
  rw [fourierL2, ← M.integral_comp_comm hiψ, real_inner_comm, ← integral_inner (M.integrable_comp hiψ)]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  simp only
  rw [map_smul, real_inner_smul_right, real_inner_comm, fourierL2, ← integral_inner hiφ,
    ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun s => ?_)
  simp only
  rw [real_inner_smul_right]; ring

variable [IsFiniteMeasure (lam.restrict D)]

/-- **`ψ ↦ ψ̂`** on `L²(D) = L²(λ|_D)`: `ψ̂ = ∫_D ψ(t) e_t dt ∈ L²(μ; ℂ)` (`e_t = e^{i⟪·, t⟫}`). -/
noncomputable def ftL2D : Lp ℝ 2 (lam.restrict D) →ₗ[ℝ] Lp ℂ 2 μ where
  toFun ψ := fourierL2 μ (lam.restrict D) ψ
  map_add' ψ φ := by
    have hψ := (Lp.memLp ψ).integrable one_le_two
    have hφ := (Lp.memLp φ).integrable one_le_two
    rw [← fourierL2_add μ _ hψ hφ, fourierL2, fourierL2]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_add ψ φ] with t ht
    rw [ht]
  map_smul' c ψ := by
    rw [RingHom.id_apply, ← fourierL2_smul, fourierL2, fourierL2]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_smul c ψ] with t ht
    rw [ht]

lemma integrable_Lp_restrict (ψ : Lp ℝ 2 (lam.restrict D)) : Integrable (ψ : E → ℝ) (lam.restrict D) :=
  (Lp.memLp ψ).integrable one_le_two

lemma ftL2D_eq_indicator (hD : MeasurableSet D) (ψ : Lp ℝ 2 (lam.restrict D)) :
    ftL2D μ lam D ψ = fourierL2 μ lam (D.indicator ψ) := by
  show fourierL2 μ (lam.restrict D) ψ = _
  rw [fourierL2, fourierL2, ← integral_indicator hD]
  congr 1; funext t
  by_cases ht : t ∈ D <;> simp [ht]

lemma ftL2D_mem (hD : MeasurableSet D) (ψ : Lp ℝ 2 (lam.restrict D)) :
    ftL2D μ lam D ψ ∈ spectralSpace μ D := by
  rw [ftL2D_eq_indicator μ lam D hD]
  exact fourierL2_mem_spectralSpace μ lam ((integrable_indicator_iff hD).2 (integrable_Lp_restrict lam D ψ))
    fun t ht => Set.indicator_of_notMem ht _

/-- `ψ ↦ ψ̂` into the spectral space `S = spectralSpace μ D` (the paper's `𝒞^{1/2}ψ ↦ ψ̂`). -/
noncomputable def ftL2DS (hD : MeasurableSet D) : Lp ℝ 2 (lam.restrict D) →ₗ[ℝ] spectralSpace μ D :=
  (ftL2D μ lam D).codRestrict _ (ftL2D_mem μ lam D hD)

/-- **`{ψ̂ : ψ ∈ L²(D)}` is dense in the spectral space** (`D` open). -/
theorem denseRange_ftL2DS [FiniteDimensional ℝ E] [lam.IsOpenPosMeasure] [IsFiniteMeasureOnCompacts lam]
    (hD : IsOpen D) : DenseRange (ftL2DS μ lam D hD.measurableSet) := by
  rw [DenseRange, Subtype.dense_iff]
  intro x hx
  have hsub : (ftL2Submodule lam μ D : Set (Lp ℂ 2 μ)) ⊆ Set.range (ftL2D μ lam D) := by
    rintro _ ⟨ψ, hψ2, hψ, hψD, rfl⟩
    refine ⟨(hψ2.restrict D).toLp ψ, ?_⟩
    show fourierL2 μ (lam.restrict D) _ = _
    rw [fourierL2, fourierL2, ← setIntegral_eq_integral_of_forall_compl_eq_zero
      (f := fun t => ψ t • spectralVec μ t) fun t ht => by simp only [hψD t ht, zero_smul]]
    refine integral_congr_ae ?_
    filter_upwards [MemLp.coeFn_toLp (hψ2.restrict D)] with t ht
    rw [ht]
  rw [← topologicalClosure_ftL2Submodule lam μ hD] at hx
  refine closure_mono (fun y hy => ?_) (closure_mono hsub hx)
  obtain ⟨ψ, rfl⟩ := hy
  exact ⟨_, ⟨ψ, rfl⟩, rfl⟩

end Fourier

/-! ### The kernel forms of `𝒞` and `∂_Δ𝒞` on `L²(D)` -/

/-- **The bilinear form of the operator with kernel `k_q(t - s)` on `L²(D)`**,
`⟨𝒦_q ψ, φ⟩ = ∫_D ∫_D ψ(t) k_q(t - s) φ(s) ds dt`, `k_q(x) = ∫ q(ω) cos⟪ω, x⟫ dν(ω)`: for `q = f` the covariance
operator `𝒞` of the field on `D`, for `q = ∂_Δ f` its derivative `∂_Δ𝒞`. -/
noncomputable def kernelForm (lam : Measure E) (D : Set E) (ν : Measure E) (q : E → ℝ)
    (ψ φ : Lp ℝ 2 (lam.restrict D)) : ℝ :=
  ∫ t, ∫ s, ψ t * (∫ ω, q ω * Real.cos ⟪ω, t - s⟫_ℝ ∂ν) * φ s ∂(lam.restrict D) ∂(lam.restrict D)

/-- **An `L²(D)` whitening of `(𝒞, ∂_Δ𝒞)`**: `J : L²(D) → H` with dense range and `⟪Jψ, Jφ⟫ = ⟨𝒞ψ, φ⟩` (the paper's
`J = 𝒞^{1/2}` onto `H = closure(range 𝒞^{1/2})`), and a bounded `𝒜` on `H` with `⟪𝒜 Jψ, Jφ⟫ = ⟨(∂_Δ𝒞)ψ, φ⟩`, i.e.
`𝒜 = 𝒞^{-1/2}(∂_Δ𝒞)𝒞^{-1/2}` as defined by the paper's form. -/
structure IsL2Whitening (lam : Measure E) (D : Set E) (ν : Measure E) (f g : E → ℝ) {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] (J : Lp ℝ 2 (lam.restrict D) →ₗ[ℝ] H) (A : H →L[ℝ] H) :
    Prop where
  dense : DenseRange J
  cov : ∀ ψ φ, ⟪J ψ, J φ⟫_ℝ = kernelForm lam D ν f ψ φ
  form : ∀ ψ φ, ⟪A (J ψ), J φ⟫_ℝ = kernelForm lam D ν g ψ φ

section Density

variable (ν : Measure E) {f g : E → ℝ} (hf : Integrable f ν) (hf0 : ∀ ω, 0 < f ω)
  [IsFiniteMeasure (spectralMeasure ν f)]
  (hs : AEStronglyMeasurable (fun ω => g ω / f ω) (spectralMeasure ν f)) {B : ℝ}
  (hB : ∀ᵐ ω ∂(spectralMeasure ν f), |g ω / f ω| ≤ B) (lam : Measure E) (D : Set E)
  [IsFiniteMeasure (lam.restrict D)]

include hf hf0 in
/-- `⟪ψ̂, φ̂⟫_{L²(f dω)} = ⟨𝒞ψ, φ⟩`. -/
theorem inner_ftL2D (ψ φ : Lp ℝ 2 (lam.restrict D)) :
    ⟪ftL2D (spectralMeasure ν f) lam D ψ, ftL2D (spectralMeasure ν f) lam D φ⟫_ℝ = kernelForm lam D ν f ψ φ := by
  have h := inner_clm_fourierL2 (spectralMeasure ν f) (lam.restrict D) (ContinuousLinearMap.id ℝ _)
    (integrable_Lp_restrict lam D ψ) (integrable_Lp_restrict lam D φ)
  simp only [ContinuousLinearMap.id_apply, real_inner_spectralVec, spectralCov,
    integral_spectralMeasure hf (fun ω => (hf0 ω).le), smul_eq_mul] at h
  exact h

include hf hf0 in
/-- `⟪𝒜 ψ̂, φ̂⟫ = ⟨(∂_Δ𝒞)ψ, φ⟩` for `𝒜 = fisherOp` on the spectral space of `D`. -/
theorem inner_fisherOp_ftL2DS (hD : MeasurableSet D) (ψ φ : Lp ℝ 2 (lam.restrict D)) :
    ⟪fisherOp (spectralMeasure ν f) hs hB D (ftL2DS (spectralMeasure ν f) lam D hD ψ),
        ftL2DS (spectralMeasure ν f) lam D hD φ⟫_ℝ = kernelForm lam D ν g ψ φ := by
  have hfc : ∀ U : Set E, fisherOp (spectralMeasure ν f) hs hB U =
      compression (spectralSpace (spectralMeasure ν f) U) (mulOp (spectralMeasure ν f) hs hB) := fun _ => rfl
  have hM : ∀ x y : E, ⟪mulOp (spectralMeasure ν f) hs hB (spectralVec (spectralMeasure ν f) x),
      spectralVec (spectralMeasure ν f) y⟫_ℝ = ∫ ω, g ω * Real.cos ⟪ω, x - y⟫_ℝ ∂ν := by
    intro x y
    rw [← inner_fisherOp_spectralVec_density ν hf hf0 hs hB Set.univ (Set.mem_univ x) (Set.mem_univ y),
      hfc, inner_compression]
  have h := inner_clm_fourierL2 (spectralMeasure ν f) (lam.restrict D) (mulOp (spectralMeasure ν f) hs hB)
    (integrable_Lp_restrict lam D ψ) (integrable_Lp_restrict lam D φ)
  simp only [hM] at h
  rw [kernelForm, ← h, hfc, inner_compression]
  rfl

include hf hf0 in
/-- **The paper's isometry `𝒞^{1/2}ψ ↦ ψ̂` is an `L²(D)` whitening with `𝒜 = fisherOp`.** -/
theorem isL2Whitening_ftL2DS [FiniteDimensional ℝ E] [lam.IsOpenPosMeasure] [IsFiniteMeasureOnCompacts lam]
    (hD : IsOpen D) :
    IsL2Whitening lam D ν f g (ftL2DS (spectralMeasure ν f) lam D hD.measurableSet)
      (fisherOp (spectralMeasure ν f) hs hB D) where
  dense := denseRange_ftL2DS _ lam D hD
  cov ψ φ := inner_ftL2D ν hf hf0 lam D ψ φ
  form ψ φ := inner_fisherOp_ftL2DS ν hf hf0 hs hB lam D hD.measurableSet ψ φ

include hf hf0 in
/-- **The Fisher information in the paper's `L²(D)` form.** For every `L²(D)` whitening `(H, J = 𝒞^{1/2}, 𝒜)` of
`(𝒞, ∂_Δ𝒞)` (`D` open, `λ(D) < ∞`): `½ ‖𝒜‖²_HS = fisherInfo` (the spectral/Gaussian-space definition). -/
theorem fisherInfo_eq_of_isL2Whitening [FiniteDimensional ℝ E] [lam.IsOpenPosMeasure]
    [IsFiniteMeasureOnCompacts lam] (hD : IsOpen D) {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {J : Lp ℝ 2 (lam.restrict D) →ₗ[ℝ] H} {A : H →L[ℝ] H}
    (hw : IsL2Whitening lam D ν f g J A) :
    2⁻¹ * hsNormSq A = fisherInfo (spectralMeasure ν f) hs hB D := by
  have hT := isL2Whitening_ftL2DS ν hf hf0 hs hB lam D hD
  rw [fisherInfo, hsNormSq_eq_of_gram J (ftL2DS (spectralMeasure ν f) lam D hD.measurableSet) hw.dense hT.dense
    (fun x y => by rw [hT.cov, hw.cov]) A _ (fun x y => by rw [hT.form, hw.form])]

end Density

end GaussianLean

import Mathlib
import GaussianLean.Asymptotics.StochasticOrder

/-!
# Slutsky's lemma and related facts for triangular arrays (varying probability spaces)

Mathlib (`Mathlib/MeasureTheory/Function/ConvergenceInDistribution.lean`) states the
continuous mapping theorem `TendstoInDistribution.continuous_comp` for varying probability spaces,
but its Slutsky-type results (`tendstoInDistribution_of_tendstoInMeasure_sub`,
`TendstoInDistribution.prodMk_of_tendstoInMeasure_const`, ...) require all `X n` to live on one
fixed space (they use `TendstoInMeasure`). Here every index `i` has its own probability space
`(Ω i, P i)` and convergence in probability is `TendstoInProb` / `IsLittleOP` from
`GaussianLean.Asymptotics.StochasticOrder`.

## Main statements

* `tendstoInDistribution_of_isLittleOP_sub`: `X i ⇒ Z` and `Y i - X i = o_P(1)` give `Y i ⇒ Z`.
* `TendstoInDistribution.eventually_measure_preimage_lt`: portmanteau for closed sets.
* `TendstoInDistribution.isBigOP_one`: a sequence converging in distribution is `O_P(1)`.
* Slutsky: `TendstoInDistribution.add_tendstoInProb` (`X + A ⇒ Z + a`),
  `TendstoInDistribution.bilin_tendstoInProb` (`B(A, X) ⇒ B(a, Z)` for a continuous bilinear `B`),
  `.smul_tendstoInProb` (`A • X ⇒ a • Z`), `.clm_apply_tendstoInProb` (random operators,
  `A X ⇒ L Z`), `.clm_apply_of_tendsto` (deterministic operators), `.matrix_mulVec_of_tendsto`
  (deterministic square matrices on `EuclideanSpace`), `.prodMk_tendstoInProb` (`(X, A) ⇒ (Z, a)`)
  and `.continuous_comp_prodMk_tendstoInProb`.
* The continuous mapping theorem is Mathlib's `TendstoInDistribution.continuous_comp`
  (already for varying spaces); we restate it as `TendstoInDistribution.continuous_comp'` in the
  pointwise form `fun i ω ↦ g (X i ω)`.
-/

open MeasureTheory Filter Topology ProbabilityTheory
open scoped ENNReal

namespace GaussianLean

variable {ι : Type*} {Ω : ι → Type*} {m : ∀ i, MeasurableSpace (Ω i)}
  {P : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)] {l : Filter ι}
  {Ω' : Type*} {m' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']

section General

variable {E : Type*} [SeminormedAddCommGroup E] [MeasurableSpace E]
  [SecondCountableTopology E] [BorelSpace E]

/-- **Main tool** (varying spaces): if `X i ⇒ Z` and `Y i - X i = o_P(1)`, then `Y i ⇒ Z`. -/
theorem tendstoInDistribution_of_isLittleOP_sub [l.IsCountablyGenerated]
    {X Y : ∀ i, Ω i → E} {Z : Ω' → E}
    (hXZ : TendstoInDistribution X l Z P P')
    (hXY : IsLittleOP P l (fun i ω => Y i ω - X i ω) 1)
    (hY : ∀ i, AEMeasurable (Y i) (P i)) :
    TendstoInDistribution Y l Z P P' := by
  have hZ : AEMeasurable Z P' := hXZ.aemeasurable_limit
  have hX : ∀ i, AEMeasurable (X i) (P i) := hXZ.forall_aemeasurable
  rcases isEmpty_or_nonempty E with hE | hE
  · simp
  let x₀ : E := hE.some
  refine ⟨hY, hZ, ?_⟩
  suffices ∀ (F : E → ℝ) (hF_bounded : ∃ (C : ℝ), ∀ x y, dist (F x) (F y) ≤ C)
      (hF_lip : ∃ L, LipschitzWith L F),
      Tendsto (fun n ↦ ∫ ω, F ω ∂((P n).map (Y n))) l (𝓝 (∫ ω, F ω ∂(P'.map Z))) by
    rwa [tendsto_iff_forall_lipschitz_integral_tendsto]
  rintro F ⟨M, hF_bounded⟩ ⟨L, hF_lip⟩
  have hF_cont : Continuous F := hF_lip.continuous
  obtain rfl | hL := eq_zero_or_pos L
  · simp only [LipschitzWith.zero_iff] at hF_lip
    specialize hF_lip x₀
    simp only [← hF_lip, integral_const, smul_eq_mul]
    simpa using! tendsto_const_nhds
  simp_rw [Metric.tendsto_nhds, Real.dist_eq]
  suffices ∀ ε > 0, ∀ᶠ n in l, |∫ ω, F ω ∂((P n).map (Y n)) - ∫ ω, F ω ∂(P'.map Z)| < L * ε by
    intro ε hε
    convert! this (ε / L) (by positivity)
    field_simp
  intro ε hε
  have h_le n : |∫ ω, F ω ∂((P n).map (Y n)) - ∫ ω, F ω ∂(P'.map Z)|
      ≤ L * (ε / 2) + M * (P n).real {ω | ε / 2 ≤ ‖Y n ω - X n ω‖}
        + |∫ ω, F ω ∂((P n).map (X n)) - ∫ ω, F ω ∂(P'.map Z)| := by
    refine (abs_sub_le (∫ ω, F ω ∂((P n).map (Y n))) (∫ ω, F ω ∂((P n).map (X n)))
      (∫ ω, F ω ∂(P'.map Z))).trans ?_
    gcongr
    have h_int_Y : Integrable (fun x ↦ F (Y n x)) (P n) := by
      refine Integrable.of_bound (by fun_prop) (‖F x₀‖ + M) (ae_of_all _ fun a ↦ ?_)
      specialize hF_bounded (Y n a) x₀
      rw [← sub_le_iff_le_add']
      exact (abs_sub_abs_le_abs_sub (F (Y n a)) (F x₀)).trans hF_bounded
    have h_int_X : Integrable (fun x ↦ F (X n x)) (P n) := by
      refine Integrable.of_bound (by fun_prop) (‖F x₀‖ + M) (ae_of_all _ fun a ↦ ?_)
      specialize hF_bounded (X n a) x₀
      rw [← sub_le_iff_le_add']
      exact (abs_sub_abs_le_abs_sub (F (X n a)) (F x₀)).trans hF_bounded
    have h_int_sub : Integrable (fun a ↦ ‖F (Y n a) - F (X n a)‖) (P n) := by
      rw [integrable_norm_iff (by fun_prop)]
      exact h_int_Y.sub h_int_X
    rw [integral_map (by fun_prop) (by fun_prop), integral_map (by fun_prop) (by fun_prop),
      ← integral_sub h_int_Y h_int_X, ← Real.norm_eq_abs]
    calc ‖∫ a, F (Y n a) - F (X n a) ∂(P n)‖
    _ ≤ ∫ a, ‖F (Y n a) - F (X n a)‖ ∂(P n) := norm_integral_le_integral_norm _
    _ = ∫ a in {x | ‖Y n x - X n x‖ < ε / 2}, ‖F (Y n a) - F (X n a)‖ ∂(P n)
        + ∫ a in {x | ε / 2 ≤ ‖Y n x - X n x‖}, ‖F (Y n a) - F (X n a)‖ ∂(P n) := by
      symm
      simp_rw [← not_lt]
      refine integral_add_compl₀ ?_ h_int_sub
      exact nullMeasurableSet_lt (by fun_prop) (by fun_prop)
    _ ≤ ∫ a in {x | ‖Y n x - X n x‖ < ε / 2}, L * (ε / 2) ∂(P n)
        + ∫ a in {x | ε / 2 ≤ ‖Y n x - X n x‖}, M ∂(P n) := by
      gcongr ?_ + ?_
      · refine setIntegral_mono_on₀ h_int_sub.integrableOn integrableOn_const ?_ ?_
        · exact nullMeasurableSet_lt (by fun_prop) (by fun_prop)
        · exact fun x hx ↦ hF_lip.norm_sub_le_of_le hx.le
      · refine setIntegral_mono h_int_sub.integrableOn integrableOn_const fun a ↦ ?_
        rw [← dist_eq_norm]
        convert hF_bounded _ _
    _ = L * (ε / 2) * (P n).real {x | ‖Y n x - X n x‖ < ε / 2}
        + M * (P n).real {ω | ε / 2 ≤ ‖Y n ω - X n ω‖} := by
      simp only [integral_const, MeasurableSet.univ, measureReal_restrict_apply, Set.univ_inter,
        smul_eq_mul]
      ring
    _ ≤ L * (ε / 2) + M * (P n).real {ω | ε / 2 ≤ ‖Y n ω - X n ω‖} := by
      rw [mul_assoc]
      gcongr
      grw [measureReal_le_one, mul_one]
  have hprob : Tendsto (fun n ↦ (P n).real {ω | ε / 2 ≤ ‖Y n ω - X n ω‖}) l (𝓝 0) := by
    have h1 := (tendstoInProb_zero_iff.mpr hXY) (ε / 2) (by positivity)
    have h2 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h1
    simpa [Function.comp_def, measureReal_def] using h2
  have h_tendsto :
      Tendsto (fun n ↦ L * (ε / 2) + M * (P n).real {ω | ε / 2 ≤ ‖Y n ω - X n ω‖}
        + |∫ ω, F ω ∂((P n).map (X n)) - ∫ ω, F ω ∂(P'.map Z)|) l (𝓝 (L * ε / 2)) := by
    suffices Tendsto (fun n ↦ L * (ε / 2) + M * (P n).real {ω | ε / 2 ≤ ‖Y n ω - X n ω‖}
        + |∫ ω, F ω ∂((P n).map (X n)) - ∫ ω, F ω ∂(P'.map Z)|) l
        (𝓝 (L * ε / 2 + M * 0 + 0)) by
      simpa
    refine (Tendsto.add ?_ (Tendsto.const_mul _ hprob)).add ?_
    · rw [mul_div_assoc]
      exact tendsto_const_nhds
    · replace hXZ := hXZ.tendsto
      simp_rw [tendsto_iff_forall_lipschitz_integral_tendsto] at hXZ
      simpa [tendsto_iff_dist_tendsto_zero] using! hXZ F ⟨M, hF_bounded⟩ ⟨L, hF_lip⟩
  have h_lt : L * ε / 2 < L * ε := half_lt_self (by positivity)
  filter_upwards [h_tendsto.eventually_lt_const h_lt] with n hn using (h_le n).trans_lt hn

/-- Variant of `tendstoInDistribution_of_isLittleOP_sub` with `Y i - X i → 0` in probability. -/
theorem tendstoInDistribution_of_tendstoInProb_sub [l.IsCountablyGenerated]
    {X Y : ∀ i, Ω i → E} {Z : Ω' → E}
    (hXZ : TendstoInDistribution X l Z P P')
    (hXY : TendstoInProb P l (fun i ω => Y i ω - X i ω) 0)
    (hY : ∀ i, AEMeasurable (Y i) (P i)) :
    TendstoInDistribution Y l Z P P' :=
  tendstoInDistribution_of_isLittleOP_sub hXZ (tendstoInProb_zero_iff.mp hXY) hY

omit [SecondCountableTopology E] in
/-- Portmanteau for closed sets, in the eventual form used for tightness arguments. -/
theorem TendstoInDistribution.eventually_measure_preimage_lt {X : ∀ i, Ω i → E} {Z : Ω' → E}
    (h : TendstoInDistribution X l Z P P') {F : Set E} (hF : IsClosed F) {δ : ℝ≥0∞}
    (hδ : P' (Z ⁻¹' F) < δ) : ∀ᶠ i in l, P i (X i ⁻¹' F) < δ := by
  have hlim := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto h.tendsto hF
  simp only [Measure.coe_toProbabilityMeasure] at hlim
  rw [Measure.map_apply_of_aemeasurable h.aemeasurable_limit hF.measurableSet] at hlim
  have hev := Filter.eventually_lt_of_limsup_lt (hlim.trans_lt hδ)
  filter_upwards [hev] with i hi
  rwa [Measure.map_apply_of_aemeasurable (h.forall_aemeasurable i) hF.measurableSet] at hi

omit [SecondCountableTopology E] in
/-- **Tightness**: a sequence converging in distribution is bounded in probability. -/
theorem TendstoInDistribution.isBigOP_one {X : ∀ i, Ω i → E} {Z : Ω' → E}
    (h : TendstoInDistribution X l Z P P') : IsBigOP P l X 1 := by
  intro δ hδ
  -- choose `M` with `P'(‖Z‖ ≥ M) < δ`
  let s : ℕ → Set E := fun n => {x | (n : ℝ) ≤ ‖x‖}
  have hs_closed : ∀ n, IsClosed (s n) := fun n => isClosed_le continuous_const continuous_norm
  have hanti : Antitone (fun n => Z ⁻¹' s n) := by
    intro a b hab x hx
    simp only [s, Set.mem_preimage, Set.mem_ofPred_eq] at hx ⊢
    exact le_trans (by exact_mod_cast hab) hx
  have hinter : (⋂ n, Z ⁻¹' s n) = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun ω hω => ?_
    obtain ⟨n, hn⟩ := exists_nat_gt ‖Z ω‖
    have := Set.mem_iInter.mp hω n
    simp only [s, Set.mem_preimage, Set.mem_ofPred_eq] at this
    linarith
  have hT := tendsto_measure_iInter_atTop (μ := P') (s := fun n => Z ⁻¹' s n)
    (fun n => h.aemeasurable_limit.nullMeasurableSet_preimage (hs_closed n).measurableSet)
    hanti ⟨0, measure_ne_top _ _⟩
  rw [hinter, measure_empty] at hT
  obtain ⟨n, hn⟩ := (hT.eventually (gt_mem_nhds hδ)).exists
  refine ⟨n, ?_⟩
  filter_upwards [TendstoInDistribution.eventually_measure_preimage_lt h (hs_closed n) hn] with i hi
  refine le_trans (measure_mono fun ω hω => ?_) hi.le
  simp only [Pi.one_apply, norm_one, mul_one, Set.mem_ofPred_eq] at hω
  simp only [s, Set.mem_preimage, Set.mem_ofPred_eq]
  exact hω.le

omit [SecondCountableTopology E] in
/-- Continuous mapping theorem (Mathlib's `TendstoInDistribution.continuous_comp`, which already
allows varying spaces), in pointwise form. -/
theorem TendstoInDistribution.continuous_comp' {F : Type*} [TopologicalSpace F]
    [MeasurableSpace F] [BorelSpace F] {X : ∀ i, Ω i → E} {Z : Ω' → E} {g : E → F}
    (hg : Continuous g) (h : TendstoInDistribution X l Z P P') :
    TendstoInDistribution (fun i ω => g (X i ω)) l (fun ω => g (Z ω)) P P' :=
  h.continuous_comp hg

/-! ### Slutsky -/

end General

section Bilinear

variable {E F G : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
  [SeminormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F]
  [SecondCountableTopology F] [BorelSpace F]
  [SeminormedAddCommGroup G] [NormedSpace ℝ G] [MeasurableSpace G]
  [SecondCountableTopology G] [BorelSpace G]

omit [SecondCountableTopology F] in
/-- **Slutsky** (general bilinear form): if `X i ⇒ Z` and `A i → a` in probability, then
`B (A i) (X i) ⇒ B a Z` for every continuous bilinear `B`. No measurable structure is needed on
the space of `A`; measurability of `B (A i) (X i)` is assumed. -/
theorem TendstoInDistribution.bilin_tendstoInProb [l.IsCountablyGenerated]
    (B : E →L[ℝ] F →L[ℝ] G) {A : ∀ i, Ω i → E} {a : E} {X : ∀ i, Ω i → F} {Z : Ω' → F}
    (hXZ : TendstoInDistribution X l Z P P') (hA : TendstoInProb P l A a)
    (hm : ∀ i, AEMeasurable (fun ω => B (A i ω) (X i ω)) (P i)) :
    TendstoInDistribution (fun i ω => B (A i ω) (X i ω)) l (fun ω => B a (Z ω)) P P' := by
  have h1 : TendstoInDistribution (fun i ω => B a (X i ω)) l (fun ω => B a (Z ω)) P P' :=
    TendstoInDistribution.continuous_comp' (g := fun x => B a x) (B a).continuous hXZ
  refine tendstoInDistribution_of_isLittleOP_sub h1 ?_ hm
  have h2 := (tendstoInProb_iff_isLittleOP.mp hA).of_norm_le_mul (TendstoInDistribution.isBigOP_one hXZ) ‖B‖
    (W := fun i ω => B (A i ω) (X i ω) - B a (X i ω))
    (Eventually.of_forall fun i ω => by
      have e : B (A i ω) (X i ω) - B a (X i ω) = B (A i ω - a) (X i ω) := by
        simp [map_sub]
      rw [e]
      exact norm_bilin_le B _ _)
  simpa using h2

/-- **Slutsky** (scalar multiplication): `A i → a` in probability (real) and `X i ⇒ Z` give
`A i • X i ⇒ a • Z`. -/
theorem TendstoInDistribution.smul_tendstoInProb [l.IsCountablyGenerated]
    {A : ∀ i, Ω i → ℝ} {a : ℝ} {X : ∀ i, Ω i → F} {Z : Ω' → F}
    (hXZ : TendstoInDistribution X l Z P P') (hA : TendstoInProb P l A a)
    (hAm : ∀ i, AEMeasurable (A i) (P i)) :
    TendstoInDistribution (fun i ω => A i ω • X i ω) l (fun ω => a • Z ω) P P' := by
  simpa using TendstoInDistribution.bilin_tendstoInProb (ContinuousLinearMap.lsmul ℝ ℝ) hXZ hA
    (fun i => by
      simp only [ContinuousLinearMap.lsmul_apply]
      exact (hAm i).smul (hXZ.forall_aemeasurable i))

/-- **Slutsky** (product of real random variables): `A i → a` in probability and `X i ⇒ Z`
give `A i * X i ⇒ a * Z`. -/
theorem TendstoInDistribution.mul_tendstoInProb [l.IsCountablyGenerated]
    {A X : ∀ i, Ω i → ℝ} {a : ℝ} {Z : Ω' → ℝ}
    (hXZ : TendstoInDistribution X l Z P P') (hA : TendstoInProb P l A a)
    (hAm : ∀ i, AEMeasurable (A i) (P i)) :
    TendstoInDistribution (fun i ω => A i ω * X i ω) l (fun ω => a * Z ω) P P' :=
  TendstoInDistribution.smul_tendstoInProb hXZ hA hAm

omit [SecondCountableTopology F] in
/-- **Slutsky** (random linear operators, e.g. random matrices): `A i → L` in probability in
operator norm and `X i ⇒ Z` give `A i (X i) ⇒ L Z`. -/
theorem TendstoInDistribution.clm_apply_tendstoInProb [l.IsCountablyGenerated]
    {A : ∀ i, Ω i → (F →L[ℝ] G)} {L : F →L[ℝ] G} {X : ∀ i, Ω i → F} {Z : Ω' → F}
    (hXZ : TendstoInDistribution X l Z P P') (hA : TendstoInProb P l A L)
    (hm : ∀ i, AEMeasurable (fun ω => A i ω (X i ω)) (P i)) :
    TendstoInDistribution (fun i ω => A i ω (X i ω)) l (fun ω => L (Z ω)) P P' :=
  TendstoInDistribution.bilin_tendstoInProb (ContinuousLinearMap.id ℝ (F →L[ℝ] G)) hXZ hA hm

omit [SecondCountableTopology F] in
/-- **Slutsky** (deterministic linear operators): `A i → L` in operator norm and `X i ⇒ Z` give
`A i (X i) ⇒ L Z`. -/
theorem TendstoInDistribution.clm_apply_of_tendsto [l.IsCountablyGenerated]
    {A : ι → (F →L[ℝ] G)} {L : F →L[ℝ] G} {X : ∀ i, Ω i → F} {Z : Ω' → F}
    (hXZ : TendstoInDistribution X l Z P P') (hA : Tendsto A l (𝓝 L)) :
    TendstoInDistribution (fun i ω => A i (X i ω)) l (fun ω => L (Z ω)) P P' :=
  TendstoInDistribution.clm_apply_tendstoInProb hXZ (A := fun i _ => A i) (tendstoInProb_of_tendsto hA)
    (fun i => (A i).continuous.measurable.comp_aemeasurable (hXZ.forall_aemeasurable i))

end Bilinear

section Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

lemma continuous_toEuclideanCLM :
    Continuous (Matrix.toEuclideanCLM (n := n) (𝕜 := ℝ)) :=
  LinearMap.continuous_of_finiteDimensional
    ((Matrix.toEuclideanCLM (n := n) (𝕜 := ℝ)).toAlgEquiv.toLinearEquiv.toLinearMap)

/-- **Slutsky** (deterministic square matrices on `EuclideanSpace`): `A i → A₀` entrywise and
`X i ⇒ Z` give `A i X i ⇒ A₀ Z`. -/
theorem TendstoInDistribution.matrix_mulVec_of_tendsto [l.IsCountablyGenerated]
    {A : ι → Matrix n n ℝ} {A₀ : Matrix n n ℝ}
    {X : ∀ i, Ω i → EuclideanSpace ℝ n} {Z : Ω' → EuclideanSpace ℝ n}
    (hXZ : TendstoInDistribution X l Z P P') (hA : Tendsto A l (𝓝 A₀)) :
    TendstoInDistribution (fun i ω => Matrix.toEuclideanCLM (𝕜 := ℝ) (A i) (X i ω)) l
      (fun ω => Matrix.toEuclideanCLM (𝕜 := ℝ) A₀ (Z ω)) P P' :=
  TendstoInDistribution.clm_apply_of_tendsto hXZ ((continuous_toEuclideanCLM.tendsto A₀).comp hA)

end Matrix

end GaussianLean

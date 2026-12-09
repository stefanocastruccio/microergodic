import GaussianLean.FeldmanHajek.PiDensity

/-!
# Absolute continuity of infinite product measures via the likelihood-ratio martingale (Feldman–Hájek, layer 1)

Kakutani's argument, abstract part. Let `ρ i`, `ν i` be probability measures on `X` with `ν i = gᵢ · ρ i`.
On `ℕ → X` (`Measure.infinitePi`) the cylinder likelihood ratios `Lₙ(x) = ∏_{i ≤ n} gᵢ(xᵢ)` satisfy
`(infinitePi ν) s = ∫⁻_s Lₙ d(infinitePi ρ)` for every `s` depending only on the coordinates `≤ n`
(`Filtration.piLE`). Hence `(Lₙ)` is a martingale for `piLE`; if it is uniformly integrable, Mathlib's
L¹ martingale convergence theorem gives a limit `L` with `infinitePi ν = L · infinitePi ρ` on all cylinders,
hence everywhere (π–λ), so `infinitePi ν ≪ infinitePi ρ`.

Also: a bounded second moment implies uniform integrability, and the second moment of `Lₙ` is the product of
the one-dimensional second moments. If `gᵢ = 1` for all large `i`, no limit is needed.
-/

namespace GaussianLean

open MeasureTheory ProbabilityTheory Filter Topology Measure
open scoped ENNReal NNReal

variable {X : Type*} [MeasurableSpace X]

/-- The likelihood ratio of the coordinates `0, …, n`. -/
noncomputable def cylDens (g : ℕ → X → ℝ) (n : ℕ) (x : ℕ → X) : ℝ := ∏ i ∈ Finset.Iic n, g i (x i)

omit [MeasurableSpace X] in
lemma cylDens_nonneg {g : ℕ → X → ℝ} (hg0 : ∀ i x, 0 ≤ g i x) (n : ℕ) (x : ℕ → X) : 0 ≤ cylDens g n x :=
  Finset.prod_nonneg fun i _ => hg0 i _

omit [MeasurableSpace X] in
lemma cylDens_eq_comp (g : ℕ → X → ℝ) (n : ℕ) :
    cylDens g n = (fun y : (Finset.Iic n → X) => ∏ i : Finset.Iic n, g i (y i)) ∘ (Finset.Iic n).restrict := by
  funext x
  simp only [cylDens, Function.comp_apply, Finset.restrict]
  exact (Finset.prod_coe_sort (Finset.Iic n) (fun i => g i (x i))).symm

lemma measurable_cylDens {g : ℕ → X → ℝ} (hg : ∀ i, Measurable (g i)) (n : ℕ) : Measurable (cylDens g n) :=
  Finset.measurable_prod _ fun i _ => (hg i).comp (measurable_pi_apply i)

lemma measurable_piLE_cylDens {g : ℕ → X → ℝ} (hg : ∀ i, Measurable (g i)) (n : ℕ) :
    Measurable[Filtration.piLE n] (cylDens g n) := by
  rw [Filtration.piLE_eq_comap_frestrictLe, cylDens_eq_comp]
  have hG : Measurable fun y : (Finset.Iic n → X) => ∏ i : Finset.Iic n, g i (y i) :=
    Finset.measurable_prod _ fun i _ => (hg i).comp (measurable_pi_apply i)
  exact hG.comp (comap_measurable _)

section Cylinder

variable (ρ ν : ℕ → Measure X) [∀ i, IsProbabilityMeasure (ρ i)] [∀ i, IsProbabilityMeasure (ν i)]
  (g : ℕ → X → ℝ)

/-- **Cylinder likelihood ratio.** On sets depending on the coordinates `≤ n`, `infinitePi ν` has density
`cylDens g n` with respect to `infinitePi ρ`. -/
theorem infinitePi_apply_eq_setLIntegral_cylDens (hg : ∀ i, Measurable (g i)) (hg0 : ∀ i x, 0 ≤ g i x)
    (hν : ∀ i, ν i = (ρ i).withDensity (fun x => ENNReal.ofReal (g i x)))
    (n : ℕ) {s : Set (ℕ → X)} (hs : MeasurableSet[Filtration.piLE n] s) :
    infinitePi ν s = ∫⁻ x in s, ENNReal.ofReal (cylDens g n x) ∂infinitePi ρ := by
  rw [Filtration.piLE_eq_comap_frestrictLe] at hs
  obtain ⟨B, hB, rfl⟩ := hs
  have e : (Preorder.frestrictLe (π := fun _ : ℕ => X) n) = (Finset.Iic n).restrict := rfl
  rw [e]
  have hr : Measurable ((Finset.Iic n).restrict (π := fun _ : ℕ => X)) := Finset.measurable_restrict _
  have : ∀ i, SigmaFinite ((ρ i).withDensity (fun x => ENNReal.ofReal (g i x))) := fun i => by
    rw [← hν i]; infer_instance
  have hfun : (fun i : Finset.Iic n => ν i) =
      fun i : Finset.Iic n => (ρ i).withDensity (fun x => ENNReal.ofReal (g i x)) := funext fun i => hν i
  have hG : Measurable fun y : (Finset.Iic n → X) => ∏ i : Finset.Iic n, ENNReal.ofReal (g i (y i)) :=
    Finset.measurable_prod _ fun i _ => (hg i).ennreal_ofReal.comp (measurable_pi_apply i)
  rw [← Measure.map_apply hr hB, infinitePi_map_restrict, hfun,
    pi_withDensity (fun i : Finset.Iic n => ρ i) (fun i x => ENNReal.ofReal (g i x))
      (fun i => (hg i).ennreal_ofReal),
    withDensity_apply _ hB, ← infinitePi_map_restrict (μ := ρ), setLIntegral_map hB hG hr]
  refine lintegral_congr fun x => ?_
  rw [cylDens, ENNReal.ofReal_prod_of_nonneg (fun i _ => hg0 i _)]
  exact Finset.prod_coe_sort (Finset.Iic n) (fun i => ENNReal.ofReal (g i (x i)))

end Cylinder

/-- The union of the σ-algebras `piLE n` generates the product σ-algebra. -/
theorem iSup_piLE : (⨆ n, Filtration.piLE (X := fun _ : ℕ => X) n) = MeasurableSpace.pi := by
  refine le_antisymm (iSup_le fun n => Filtration.piLE.le n) ?_
  refine iSup_le fun i => le_trans ?_ (le_iSup _ i)
  refine Measurable.comap_le ?_
  rw [Filtration.piLE_eq_comap_frestrictLe]
  have : (fun x : ℕ → X => x i) =
      (fun y : (Finset.Iic i → X) => y ⟨i, Finset.mem_Iic.2 le_rfl⟩) ∘ Preorder.frestrictLe i := rfl
  rw [this]
  exact (measurable_pi_apply _).comp (comap_measurable _)

/-- Two measures on `ℕ → X`, the first an infinite product, agree if they agree on all cylinder σ-algebras. -/
theorem infinitePi_eq_of_forall_piLE (μ : ℕ → Measure X) [∀ i, IsProbabilityMeasure (μ i)]
    (M : Measure (ℕ → X))
    (h : ∀ n s, MeasurableSet[Filtration.piLE n] s → infinitePi μ s = M s) : infinitePi μ = M := by
  refine ext_of_generate_finite (⋃ n, {s | MeasurableSet[Filtration.piLE (X := fun _ : ℕ => X) n] s})
    ?_ ?_ (fun s hs => ?_) (h 0 _ MeasurableSet.univ)
  · exact iSup_piLE.symm.trans (MeasurableSpace.generateFrom_iUnion_measurableSet _).symm
  · exact isPiSystem_iUnion_of_monotone _
      (fun n => @MeasurableSpace.isPiSystem_measurableSet _ (Filtration.piLE n))
      fun _ _ hnm => Filtration.piLE.mono hnm
  · obtain ⟨n, hn⟩ := Set.mem_iUnion.1 hs
    exact h n s hn

section Main

variable {ρ ν : ℕ → Measure X} [∀ i, IsProbabilityMeasure (ρ i)] [∀ i, IsProbabilityMeasure (ν i)]
  {g : ℕ → X → ℝ}

/-- If the densities are eventually `1`, the product measures have a density (no limit needed). -/
theorem infinitePi_eq_withDensity_of_eventually_one (hg : ∀ i, Measurable (g i)) (hg0 : ∀ i x, 0 ≤ g i x)
    (hν : ∀ i, ν i = (ρ i).withDensity (fun x => ENNReal.ofReal (g i x)))
    (N : ℕ) (hN : ∀ i, N < i → ∀ x, g i x = 1) :
    infinitePi ν = (infinitePi ρ).withDensity (fun x => ENNReal.ofReal (cylDens g N x)) := by
  refine infinitePi_eq_of_forall_piLE ν _ fun n s hs => ?_
  have hsm : MeasurableSet s := Filtration.piLE.le n s hs
  rw [withDensity_apply _ hsm]
  rcases le_total n N with hnN | hNn
  · exact infinitePi_apply_eq_setLIntegral_cylDens ρ ν g hg hg0 hν N (Filtration.piLE.mono hnN s hs)
  · rw [infinitePi_apply_eq_setLIntegral_cylDens ρ ν g hg hg0 hν n hs]
    refine lintegral_congr fun x => ?_
    congr 1
    refine (Finset.prod_subset (Finset.Iic_subset_Iic.2 hNn) fun i _ hi => ?_).symm
    exact hN i (by simpa using hi) _

/-- **Kakutani, abstract form.** If the cylinder likelihood ratios are uniformly integrable, then
`infinitePi ν = L · infinitePi ρ` for the martingale limit `L`; in particular `infinitePi ν ≪ infinitePi ρ`. -/
theorem infinitePi_eq_withDensity_of_uniformIntegrable (hg : ∀ i, Measurable (g i))
    (hg0 : ∀ i x, 0 ≤ g i x)
    (hν : ∀ i, ν i = (ρ i).withDensity (fun x => ENNReal.ofReal (g i x)))
    (hUI : UniformIntegrable (fun n => cylDens g n) 1 (infinitePi ρ)) :
    ∃ L : (ℕ → X) → ℝ, Integrable L (infinitePi ρ) ∧ 0 ≤ᵐ[infinitePi ρ] L ∧
      infinitePi ν = (infinitePi ρ).withDensity (fun x => ENNReal.ofReal (L x)) := by
  set P := infinitePi ρ with hP
  set f : ℕ → (ℕ → X) → ℝ := fun n => cylDens g n with hf
  have hf0 : ∀ n x, 0 ≤ f n x := fun n x => cylDens_nonneg hg0 n x
  have hfm : ∀ n, Measurable (f n) := fun n => measurable_cylDens hg n
  have hcyl := infinitePi_apply_eq_setLIntegral_cylDens ρ ν g hg hg0 hν
  have hlin : ∀ n, ∫⁻ x, ENNReal.ofReal (f n x) ∂P = 1 := by
    intro n
    have := hcyl n (s := Set.univ) MeasurableSet.univ
    rw [Measure.restrict_univ, measure_univ] at this
    exact this.symm
  have hint : ∀ n, Integrable (f n) P := fun n =>
    ⟨(hfm n).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (ae_of_all _ (hf0 n))).2 (by rw [hlin n]; exact ENNReal.one_lt_top)⟩
  have hset : ∀ n s, MeasurableSet[Filtration.piLE n] s →
      ∫ x in s, f n x ∂P = (infinitePi ν s).toReal := by
    intro n s hs
    rw [hcyl n hs, integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (hf0 n)) (hfm n).aestronglyMeasurable]
  have hmart : Martingale f Filtration.piLE P := by
    refine ⟨fun n => (measurable_piLE_cylDens hg n).stronglyMeasurable, fun i j hij => ?_⟩
    refine (ae_eq_condExp_of_forall_setIntegral_eq (Filtration.piLE.le i) (hint j)
      (fun s _ _ => (hint i).integrableOn) (fun s hs _ => ?_)
      (measurable_piLE_cylDens hg i).stronglyMeasurable.aestronglyMeasurable).symm
    rw [hset i s hs, hset j s (Filtration.piLE.mono hij s hs)]
  set L := Filtration.limitProcess f Filtration.piLE P with hL
  have hLint : Integrable L P :=
    MemLp.integrable le_rfl (Filtration.memLp_limitProcess_of_eLpNorm_bdd
      (fun n => (hfm n).aestronglyMeasurable) hUI.iSup_eLpNorm_lt one_ne_zero)
  have hLset : ∀ n s, MeasurableSet[Filtration.piLE n] s → ∫ x in s, L x ∂P = (infinitePi ν s).toReal := by
    intro n s hs
    rw [← setIntegral_condExp (Filtration.piLE.le n) hLint hs, ← hset n s hs]
    refine setIntegral_congr_ae (Filtration.piLE.le n s hs) ?_
    filter_upwards [hmart.ae_eq_condExp_limitProcess hUI n] with x hx _
    rw [hx]
  have hL0 : 0 ≤ᵐ[P] L := by
    filter_upwards [hmart.submartingale.ae_tendsto_limitProcess hUI.iSup_eLpNorm_lt] with x hx
    exact ge_of_tendsto' hx fun n => hf0 n x
  refine ⟨L, hLint, hL0, infinitePi_eq_of_forall_piLE ν _ fun n s hs => ?_⟩
  have hsm : MeasurableSet s := Filtration.piLE.le n s hs
  rw [withDensity_apply _ hsm, ← ofReal_integral_eq_lintegral_ofReal hLint.integrableOn
    (ae_restrict_of_ae hL0), hLset n s hs, ENNReal.ofReal_toReal (measure_ne_top _ _)]

theorem infinitePi_absolutelyContinuous_of_uniformIntegrable (hg : ∀ i, Measurable (g i))
    (hg0 : ∀ i x, 0 ≤ g i x)
    (hν : ∀ i, ν i = (ρ i).withDensity (fun x => ENNReal.ofReal (g i x)))
    (hUI : UniformIntegrable (fun n => cylDens g n) 1 (infinitePi ρ)) :
    infinitePi ν ≪ infinitePi ρ := by
  obtain ⟨L, -, -, h⟩ := infinitePi_eq_withDensity_of_uniformIntegrable hg hg0 hν hUI
  rw [h]; exact withDensity_absolutelyContinuous _ _

end Main

/-- **Bounded second moments imply uniform integrability** (finite measure, sequences). -/
theorem uniformIntegrable_of_lintegral_sq_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {f : ℕ → α → ℝ} (hf : ∀ n, Measurable (f n)) {M : ℝ≥0∞} (hM : M ≠ ∞)
    (h : ∀ n, ∫⁻ x, ‖f n x‖ₑ ^ 2 ∂μ ≤ M) : UniformIntegrable f 1 μ := by
  refine uniformIntegrable_of le_rfl ENNReal.one_ne_top (fun n => (hf n).aestronglyMeasurable) fun ε hε => ?_
  obtain ⟨k, hk⟩ := ENNReal.exists_nat_mul_gt hε.ne' hM
  have hk0 : (k : ℝ≥0∞) ≠ 0 := by
    rintro h0; rw [h0, zero_mul] at hk; exact (not_lt_zero hk).elim
  refine ⟨(k : ℝ≥0), fun n => ?_⟩
  have hms : MeasurableSet {x | ((k : ℝ≥0)) ≤ ‖f n x‖₊} := measurableSet_le measurable_const (hf n).nnNorm
  rw [eLpNorm_one_eq_lintegral_eNorm ((hf n).indicator hms).aestronglyMeasurable]
  calc ∫⁻ x, ‖{x | ((k : ℝ≥0)) ≤ ‖f n x‖₊}.indicator (f n) x‖ₑ ∂μ
      ≤ ∫⁻ x, ‖f n x‖ₑ ^ 2 * (k : ℝ≥0∞)⁻¹ ∂μ := by
        refine lintegral_mono fun x => ?_
        by_cases hx : ((k : ℝ≥0)) ≤ ‖f n x‖₊
        · rw [Set.indicator_of_mem (show x ∈ {x | ((k : ℝ≥0)) ≤ ‖f n x‖₊} from hx), ← div_eq_mul_inv,
            ENNReal.le_div_iff_mul_le (Or.inl hk0) (Or.inl (ENNReal.natCast_ne_top k)), pow_two]
          have : ((k : ℝ≥0) : ℝ≥0∞) ≤ (‖f n x‖₊ : ℝ≥0∞) := ENNReal.coe_le_coe.2 hx
          have h2 : (k : ℝ≥0∞) ≤ ‖f n x‖ₑ := by simpa [eNorm_eq_nnNorm] using this
          gcongr
        · rw [Set.indicator_of_notMem (show x ∉ {x | ((k : ℝ≥0)) ≤ ‖f n x‖₊} from hx)]
          simp
    _ = (∫⁻ x, ‖f n x‖ₑ ^ 2 ∂μ) * (k : ℝ≥0∞)⁻¹ := lintegral_mul_const' _ _ (ENNReal.inv_ne_top.2 hk0)
    _ ≤ M * (k : ℝ≥0∞)⁻¹ := by gcongr; exact h n
    _ ≤ ε := by
        rw [← div_eq_mul_inv]
        exact ENNReal.div_le_of_le_mul (by rw [mul_comm]; exact hk.le)

/-- Second moment of the cylinder likelihood ratio: the product of the one-dimensional second moments. -/
theorem lintegral_cylDens_sq (ρ : ℕ → Measure X) [∀ i, IsProbabilityMeasure (ρ i)] {g : ℕ → X → ℝ}
    (hg : ∀ i, Measurable (g i)) (hg0 : ∀ i x, 0 ≤ g i x) (n : ℕ) :
    ∫⁻ x, ‖cylDens g n x‖ₑ ^ 2 ∂infinitePi ρ =
      ∏ i ∈ Finset.Iic n, ∫⁻ y, ENNReal.ofReal (g i y) ^ 2 ∂ρ i := by
  have hG : Measurable fun y : (Finset.Iic n → X) => ∏ i : Finset.Iic n, ENNReal.ofReal (g i (y i)) ^ 2 :=
    Finset.measurable_prod _ fun i _ => ((hg i).ennreal_ofReal.comp (measurable_pi_apply i)).pow_const 2
  have hpt : ∀ x, ‖cylDens g n x‖ₑ ^ 2 =
      (fun y : (Finset.Iic n → X) => ∏ i : Finset.Iic n, ENNReal.ofReal (g i (y i)) ^ 2)
        ((Finset.Iic n).restrict x) := by
    intro x
    rw [Real.eNorm_eq_ofReal (cylDens_nonneg hg0 n x), cylDens,
      ENNReal.ofReal_prod_of_nonneg (fun i _ => hg0 i _), ← Finset.prod_pow]
    exact (Finset.prod_coe_sort (Finset.Iic n) (fun i => ENNReal.ofReal (g i (x i)) ^ 2)).symm
  rw [lintegral_congr hpt]
  refine (lintegral_restrict_infinitePi (μ := ρ) hG).trans ?_
  rw [lintegral_fintype_prod_eq_prod (fun i : Finset.Iic n => fun y => ENNReal.ofReal (g i y) ^ 2)
      (fun i => (hg i).ennreal_ofReal.pow_const 2)]
  exact Finset.prod_coe_sort (Finset.Iic n) (fun i => ∫⁻ y, ENNReal.ofReal (g i y) ^ 2 ∂ρ i)

end GaussianLean

import GaussianLean.FeldmanHajek.Bridge

/-!
# Feldman–Hájek for Gaussian products over a countable index type

`gaussPiOn v = ⊗_{i ∈ ι} N(0, vᵢ)` on `ι → ℝ` for an arbitrary countable index type `ι` (the index set of a Hilbert
basis of eigenvectors, which may be finite). We transport the dichotomy `gaussPi_dichotomy_one` (index `ℕ`):

* `infinitePi_map_comp_injective`: reindexing a product measure along an injective map `e : ι → κ`
  (`x ↦ x ∘ e`) gives the product over `ι`;
* `gaussPiOn_equivalent_of_summable`: `∑ (λᵢ - 1)² < ∞ ⇒ ⊗ N(0, λᵢ) ~ ⊗ N(0, 1)` (pad with `1` into `ℕ`, project);
* `gaussPiOn_dichotomy`: for `λᵢ ∈ [a, b]`, `a > 0`: equivalent or mutually singular, equivalent iff
  `∑ (λᵢ - 1)² < ∞`, singular iff not.
-/

namespace GaussianLean

open MeasureTheory ProbabilityTheory Measure
open scoped ENNReal NNReal

/-- `⊗_{i ∈ ι} N(0, vᵢ)` on `ι → ℝ`. -/
noncomputable abbrev gaussPiOn {ι : Type*} (v : ι → ℝ≥0) : Measure (ι → ℝ) :=
  infinitePi (fun i => gaussianReal 0 (v i))

/-- Reindexing a product measure along an injective map. -/
theorem infinitePi_map_comp_injective {ι κ : Type*} (μ : κ → Measure ℝ) [∀ k, IsProbabilityMeasure (μ k)]
    {e : ι → κ} (he : Function.Injective e) :
    (infinitePi μ).map (fun x : κ → ℝ => fun i => x (e i)) = infinitePi (fun i => μ (e i)) := by
  classical
  have hm : Measurable (fun x : κ → ℝ => fun i => x (e i)) :=
    measurable_pi_iff.2 (fun _ => measurable_pi_apply _)
  have : IsProbabilityMeasure ((infinitePi μ).map (fun x : κ → ℝ => fun i => x (e i))) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  rcases isEmpty_or_nonempty ι with hι | hι
  · refine eq_infinitePi _ fun s t _ => ?_
    rw [Finset.eq_empty_of_isEmpty s]
    simp
  refine eq_infinitePi _ fun s t ht => ?_
  have hinv : ∀ i, Function.invFun e (e i) = i := fun i => Function.leftInverse_invFun he i
  rw [map_apply hm (MeasurableSet.pi s.countable_toSet ht)]
  have hpre : (fun x : κ → ℝ => fun i => x (e i)) ⁻¹' Set.pi (↑s) t =
      Set.pi ↑(s.image e) (fun k => t (Function.invFun e k)) := by
    ext x
    simp [hinv]
  rw [hpre, infinitePi_pi, Finset.prod_image (fun i _ j _ h => he h)]
  · simp only [hinv]
  · intro k hk
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hk
    simpa [hinv] using ht i hi

lemma measurable_comp_right {ι κ : Type*} (e : ι → κ) :
    Measurable (fun x : κ → ℝ => fun i => x (e i)) :=
  measurable_pi_iff.2 (fun _ => measurable_pi_apply _)

/-- **`HS ⇒ equivalence` over a countable index type.** -/
theorem gaussPiOn_equivalent_of_summable {ι : Type*} [Countable ι] (lam : ι → ℝ≥0) (hlam : ∀ i, lam i ≠ 0)
    (hs : Summable fun i => ((lam i : ℝ) - 1) ^ 2) :
    gaussPiOn lam ≪ gaussPiOn (fun _ => 1) ∧ gaussPiOn (fun _ => 1) ≪ gaussPiOn lam := by
  classical
  obtain ⟨f, hf⟩ := exists_injective_nat ι
  let lam' : ℕ → ℝ≥0 := fun n => if h : n ∈ Set.range f then lam (Classical.choose h) else 1
  have hval : ∀ i, lam' (f i) = lam i := by
    intro i
    have h : f i ∈ Set.range f := ⟨i, rfl⟩
    have hi : Classical.choose h = i := hf (Classical.choose_spec h)
    simp only [lam', dite_eq_left h, hi]
  have hout : ∀ n, n ∉ Set.range f → lam' n = 1 := fun n hn => by simp only [lam', dite_eq_right hn]
  have hne : ∀ n, lam' n ≠ 0 := by
    intro n
    by_cases hn : n ∈ Set.range f
    · obtain ⟨i, rfl⟩ := hn; rw [hval]; exact hlam i
    · rw [hout n hn]; exact one_ne_zero
  have hs' : Summable fun n => ((lam' n : ℝ) - 1) ^ 2 := by
    rw [← hf.summable_iff]
    · simpa only [Function.comp_def, hval] using hs
    · intro n hn; simp [hout n hn]
  obtain ⟨h1, h2⟩ := gaussPi_equivalent_one lam' hne hs'
  have e1 : (gaussPi lam').map (fun x : ℕ → ℝ => fun i => x (f i)) = gaussPiOn lam := by
    rw [gaussPi, infinitePi_map_comp_injective _ hf]
    simp only [hval]
  have e2 : (gaussPi (fun _ => 1)).map (fun x : ℕ → ℝ => fun i => x (f i)) = gaussPiOn (fun _ : ι => 1) := by
    rw [gaussPi, infinitePi_map_comp_injective _ hf]
  rw [← e1, ← e2]
  exact ⟨h1.map (measurable_comp_right f), h2.map (measurable_comp_right f)⟩

/-- **`not HS ⇒ singular` over a countable index type** (bounded ratios). -/
theorem gaussPiOn_mutuallySingular {ι : Type*} [Countable ι] (lam : ι → ℝ≥0) {a b : ℝ} (ha : 0 < a)
    (hab : ∀ i, a ≤ (lam i : ℝ) ∧ (lam i : ℝ) ≤ b) (hs : ¬ Summable fun i => ((lam i : ℝ) - 1) ^ 2) :
    gaussPiOn lam ⟂ₘ gaussPiOn (fun _ => 1) := by
  have hinf : Infinite ι := by
    by_contra h
    rw [not_infinite_iff_finite] at h
    exact hs (Summable.of_finite)
  obtain ⟨e⟩ : Nonempty (ι ≃ ℕ) := by
    have := hinf
    obtain ⟨d⟩ := nonempty_denumerable ι
    exact ⟨Denumerable.eqv ι⟩
  let lamN : ℕ → ℝ≥0 := fun n => lam (e.symm n)
  have hsN : ¬ Summable fun n => ((lamN n : ℝ) - 1) ^ 2 := by
    intro h
    apply hs
    have := (e.summable_iff (f := fun n => ((lamN n : ℝ) - 1) ^ 2)).2 h
    simpa [lamN, Function.comp_def] using this
  obtain ⟨-, -, h3⟩ := gaussPi_dichotomy_one lamN ha (fun n => hab (e.symm n))
  have hsing := h3.2 hsN
  have e1 : (gaussPiOn lam).map (fun x : ι → ℝ => fun n => x (e.symm n)) = gaussPi lamN := by
    rw [gaussPiOn, infinitePi_map_comp_injective _ e.symm.injective]
  have e2 : (gaussPiOn (fun _ : ι => (1 : ℝ≥0))).map (fun x : ι → ℝ => fun n => x (e.symm n)) =
      gaussPi (fun _ => 1) := by
    rw [gaussPiOn, infinitePi_map_comp_injective _ e.symm.injective]
  rw [← e1, ← e2] at hsing
  exact mutuallySingular_of_map (measurable_comp_right _) hsing

/-- **Feldman–Hájek dichotomy for `⊗_{i ∈ ι} N(0, λᵢ)` vs `⊗_{i ∈ ι} N(0, 1)`**, `ι` countable, `λᵢ ∈ [a, b]`. -/
theorem gaussPiOn_dichotomy {ι : Type*} [Countable ι] (lam : ι → ℝ≥0) {a b : ℝ} (ha : 0 < a)
    (hab : ∀ i, a ≤ (lam i : ℝ) ∧ (lam i : ℝ) ≤ b) :
    ((gaussPiOn lam ≪ gaussPiOn (fun _ => 1) ∧ gaussPiOn (fun _ => 1) ≪ gaussPiOn lam) ∨
        gaussPiOn lam ⟂ₘ gaussPiOn (fun _ => 1)) ∧
    ((gaussPiOn lam ≪ gaussPiOn (fun _ => 1) ∧ gaussPiOn (fun _ => 1) ≪ gaussPiOn lam) ↔
        Summable fun i => ((lam i : ℝ) - 1) ^ 2) ∧
    (gaussPiOn lam ⟂ₘ gaussPiOn (fun _ => 1) ↔ ¬ Summable fun i => ((lam i : ℝ) - 1) ^ 2) := by
  have hlam : ∀ i, lam i ≠ 0 := fun i h => by
    have := (hab i).1; rw [h] at this; simp at this; linarith
  have hexcl : (gaussPiOn lam ≪ gaussPiOn (fun _ => 1)) → gaussPiOn lam ⟂ₘ gaussPiOn (fun _ => 1) → False :=
    fun h1 h2 => by
      have h0 := eq_zero_of_absolutelyContinuous_of_mutuallySingular h1 h2
      have : gaussPiOn lam Set.univ = 1 := measure_univ
      rw [h0] at this; simp at this
  have hiff : (gaussPiOn lam ≪ gaussPiOn (fun _ => 1) ∧ gaussPiOn (fun _ => 1) ≪ gaussPiOn lam) ↔
      Summable fun i => ((lam i : ℝ) - 1) ^ 2 := by
    refine ⟨fun h => ?_, gaussPiOn_equivalent_of_summable lam hlam⟩
    by_contra hs
    exact hexcl h.1 (gaussPiOn_mutuallySingular lam ha hab hs)
  refine ⟨?_, hiff, ⟨fun hsing hs => hexcl (hiff.2 hs).1 hsing, gaussPiOn_mutuallySingular lam ha hab⟩⟩
  by_cases hs : Summable fun i => ((lam i : ℝ) - 1) ^ 2
  · exact Or.inl (hiff.2 hs)
  · exact Or.inr (gaussPiOn_mutuallySingular lam ha hab hs)

end GaussianLean

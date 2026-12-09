import Mathlib
import GaussianLean.GaussianFields.Field
import Microergodic.Theorem1.Reduction

/-!
# Restriction of the field to a set `D`

We connect the genuine field law `gaussianField μ` (`GaussianLean/GaussianFields/Field.lean`) with the abstract objects of
`Microergodic/Theorem1/Reduction.lean`: there `Path d = Freq d → ℝ` with `Freq d = EuclideanSpace ℝ (Fin d)`,
`sigmaOn D = σ{Y(t) : t ∈ D}` and `restrictLaw P θ D = (P θ).trim (sigmaOn_le D)`. Since
`gaussianField (μ : Measure (Freq d)) : Measure (Freq d → ℝ) = Measure (Path d)`, a family of spectral measures
`μ : Θ → Measure (Freq d)` gives laws `fieldLaw μ : Θ → Measure (Path d)` to which all of `Microergodic/Theorem1/Reduction.lean`
applies verbatim (`LawEquiv`, `LawSingular`, `ClassicalFacts`, ...).

Main results:
* `trim_comap_eq_of_map_eq`: the trim of a measure to `comap g` only depends on its image under `g`;
* `map_restrictPath_gaussianField`: the law of `(Y(t))_{t ∈ D}` on `D → ℝ` is the centered Gaussian process law
  with covariance `K(s - t)`, `s, t ∈ D`;
* `restrictLaw_eq_of_spectralCov_eq` (**`P|_D` is determined by `K` on `D - D`**);
* `fieldLawOfDensity`: the laws attached to spectral densities `f_θ` (e.g. those of a `JetFamily`), and
  `integrable_of_assumptionA`: under Assumption `ass:A` measurable densities are integrable, so these laws exist.
-/

open MeasureTheory ProbabilityTheory Microergodic GaussianLean

set_option linter.unusedSectionVars false

namespace GaussianLean

/-- The trim of a measure to `comap g` only depends on its image under `g`. -/
theorem trim_comap_eq_of_map_eq {Ω β : Type*} [mΩ : MeasurableSpace Ω] [mβ : MeasurableSpace β]
    {g : Ω → β} (hg : Measurable g) {P Q : Measure Ω} (h : P.map g = Q.map g) :
    P.trim hg.comap_le = Q.trim hg.comap_le := by
  refine @Measure.ext _ (MeasurableSpace.comap g mβ) _ _ fun s hs => ?_
  obtain ⟨t, ht, rfl⟩ := hs
  have hs' : MeasurableSet[MeasurableSpace.comap g mβ] (g ⁻¹' t) := ⟨t, ht, rfl⟩
  rw [trim_measurableSet_eq _ hs', trim_measurableSet_eq _ hs',
    ← Measure.map_apply hg ht, h, Measure.map_apply hg ht]

lemma gaussLaw_congr {T : Type*} [DecidableEq T] {C C' : T → T → ℝ} (h : C = C') (hC : IsPSDKernel C)
    (hC' : IsPSDKernel C') : gaussLaw C hC = gaussLaw C' hC' := by
  subst h; rfl

variable {d : ℕ}

/-- The path of the field restricted to `D`, `ω ↦ (ω t)_{t ∈ D}`; `sigmaOn D` is the `comap` of this map. -/
def restrictPath (D : Set (Freq d)) (ω : Path d) : D → ℝ := fun t => ω t

lemma measurable_restrictPath (D : Set (Freq d)) : Measurable (restrictPath D) :=
  measurable_pi_iff.2 fun t => measurable_pi_apply (t : Freq d)

/-- The restricted kernel `(s, t) ↦ K(s - t)` on `D` is positive semidefinite. -/
lemma isPSDKernel_restrict (μ : Measure (Freq d)) [IsFiniteMeasure μ]
    (D : Set (Freq d)) : IsPSDKernel fun a b : D => stationaryKernel μ a b :=
  fun I => posSemidef_spectralCov μ (fun i : I => ((i : D) : Freq d))

/-- The law of `(Y(t))_{t ∈ D}` on `D → ℝ` is the centered Gaussian process law with covariance `K(s - t)`. -/
theorem map_restrictPath_gaussianField (μ : Measure (Freq d)) [IsFiniteMeasure μ] (D : Set (Freq d)) :
    (gaussianField μ).map (restrictPath D) =
      gaussLaw (fun a b : D => stationaryKernel μ a b) (isPSDKernel_restrict μ D) := by
  unfold gaussianField
  exact map_comp_gaussLaw _ Subtype.val _

/-- The laws of the fields with spectral measures `μ θ`, as a family of measures on `Path d`. -/
noncomputable def fieldLaw {Θ : Type*} (μ : Θ → Measure (Freq d)) [∀ θ, IsFiniteMeasure (μ θ)] :
    Θ → Measure (Path d) :=
  fun θ => gaussianField (μ θ)

instance {Θ : Type*} (μ : Θ → Measure (Freq d)) [∀ θ, IsFiniteMeasure (μ θ)] (θ : Θ) :
    IsProbabilityMeasure (fieldLaw μ θ) := by
  unfold fieldLaw; infer_instance

/-- **`P|_D` is determined by `K` on `D - D`.** If the covariances agree on all differences of points of `D`,
the restricted laws coincide. -/
theorem restrictLaw_eq_of_spectralCov_eq {Θ : Type*} (μ : Θ → Measure (Freq d))
    [∀ θ, IsFiniteMeasure (μ θ)] (θ θ' : Θ) (D : Set (Freq d))
    (h : ∀ s ∈ D, ∀ t ∈ D, spectralCov (μ θ) (s - t) = spectralCov (μ θ') (s - t)) :
    restrictLaw (fieldLaw μ) θ D = restrictLaw (fieldLaw μ) θ' D := by
  unfold restrictLaw
  have hg := measurable_restrictPath D
  have key : (fieldLaw μ θ).map (restrictPath D) = (fieldLaw μ θ').map (restrictPath D) := by
    unfold fieldLaw
    rw [map_restrictPath_gaussianField, map_restrictPath_gaussianField]
    apply gaussLaw_congr
    funext a b
    exact h a a.2 b b.2
  exact trim_comap_eq_of_map_eq hg key

instance {Θ : Type*} (P : Θ → Measure (Path d)) [∀ θ, IsProbabilityMeasure (P θ)] (θ : Θ)
    (D : Set (Freq d)) : @IsProbabilityMeasure (Path d) (sigmaOn D) (restrictLaw P θ D) := by
  constructor
  unfold restrictLaw
  rw [trim_measurableSet_eq _ (@MeasurableSet.univ _ (sigmaOn D))]
  exact measure_univ

/-! ### Spectral densities -/

/-- The field law attached to an integrable spectral density `f` (spectral measure `f(ω) dω`). -/
noncomputable def fieldLawOfDensity {Θ : Type*} (f : Θ → Freq d → ℝ) (hf : ∀ θ, Integrable (f θ)) :
    Θ → Measure (Path d) :=
  fun θ => haveI := isFiniteMeasure_spectralMeasure volume (hf θ)
    gaussianField (spectralMeasure volume (f θ))

/-- Under Assumption `ass:A` (`f_θ ≤ C (1 + |ω|)^{-2β}` with `2β > d`), measurable spectral densities are
integrable, so the field laws `fieldLawOfDensity F.f` exist. -/
theorem integrable_of_assumptionA {Θ : Type*} (F : JetFamily Θ d) (hA : F.AssumptionA)
    (hmeas : ∀ θ, AEStronglyMeasurable (F.f θ)) (θ : Θ) : Integrable (F.f θ) := by
  obtain ⟨c, C, hc, hC, hb⟩ := hA.bounds θ
  have hint : Integrable (fun ω : Freq d => (1 + ‖ω‖) ^ (-(2 * F.β))) := by
    apply integrable_one_add_norm
    rw [finrank_euclideanSpace_fin]
    linarith [hA.beta_gt]
  refine (hint.const_mul C).mono' (hmeas θ) (Filter.Eventually.of_forall fun ω => ?_)
  have h0 : 0 ≤ F.f θ ω := le_trans (by positivity) (hb ω).1
  rw [Real.norm_eq_abs, abs_of_nonneg h0, neg_mul_eq_neg_mul]
  exact (hb ω).2

end GaussianLean

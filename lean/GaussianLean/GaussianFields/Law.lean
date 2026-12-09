import Mathlib

/-!
# Centered Gaussian processes with a prescribed covariance kernel

For an index type `T` and a positive semidefinite kernel `C : T → T → ℝ` we build, by Kolmogorov's extension
theorem (`MeasureTheory.projectiveLimit`), the law `gaussLaw C hC` on the path space `T → ℝ` (product σ-algebra)
of a centered Gaussian process with covariance `C`. This generalizes Mathlib's construction of the
finite-dimensional laws of Brownian motion (`Mathlib/Probability/BrownianMotion/GaussianProjectiveFamily.lean`).

Main results:
* `isProjectiveMeasureFamily_gaussFDD`: the family `I ↦ multivariateGaussian 0 [C(s,t)]_{s,t ∈ I}` (transported to
  `I → ℝ`) is projective;
* `hasLaw_restrict_gaussLaw`: under `gaussLaw C hC`, `(Y(t))_{t ∈ I}` has law `gaussFDD C I`;
* `isGaussianProcess_gaussLaw`, `integral_eval_gaussLaw`, `covariance_eval_gaussLaw`: the coordinate process
  `Y(t)(ω) = ω t` is a centered Gaussian process (Mathlib's `IsGaussianProcess`) with `cov[Y s, Y t] = C s t`;
* `eq_gaussLaw_of_covariance` (**uniqueness**): any measure on `T → ℝ` under which the coordinate process is a
  centered Gaussian process with covariance `C` equals `gaussLaw C hC`;
* `map_comp_gaussLaw` (**reindexing**): for `g : S → T`, the image of `gaussLaw C` under `ω ↦ ω ∘ g` is
  `gaussLaw (C ∘ (g × g))`. Special cases (restriction to a subset, translation invariance) are in
  `GaussianLean/GaussianFields/Field.lean` and `Microergodic/Theorem1/FieldRestriction.lean`.
-/

open MeasureTheory ProbabilityTheory WithLp
open scoped ENNReal NNReal

set_option linter.unusedSectionVars false

namespace GaussianLean

variable {T : Type*} [DecidableEq T]

/-- A positive semidefinite kernel: every finite matrix `[C(s,t)]_{s,t ∈ I}` is positive semidefinite. -/
def IsPSDKernel (C : T → T → ℝ) : Prop := ∀ I : Finset T, (Matrix.of fun s t : I => C s t).PosSemidef

/-- The covariance matrix `[C(s,t)]_{s,t ∈ I}`. -/
def kernelMatrix (C : T → T → ℝ) (I : Finset T) : Matrix I I ℝ := .of fun s t => C s t

/-- The finite-dimensional law on `I → ℝ`: centered Gaussian with covariance matrix `[C(s,t)]`. -/
noncomputable def gaussFDD (C : T → T → ℝ) (I : Finset T) : Measure (I → ℝ) :=
  (multivariateGaussian 0 (kernelMatrix C I)).map (MeasurableEquiv.toLp 2 (I → ℝ)).symm

variable {C : T → T → ℝ}

lemma measurePreserving_ofLp_gaussFDD (C : T → T → ℝ) (I : Finset T) :
    MeasurePreserving ofLp (multivariateGaussian 0 (kernelMatrix C I)) (gaussFDD C I) where
  measurable := by fun_prop
  map_eq := rfl

instance isGaussian_gaussFDD (C : T → T → ℝ) (I : Finset T) : IsGaussian (gaussFDD C I) := by
  rw [gaussFDD,
    show ⇑(MeasurableEquiv.toLp 2 (I → ℝ)).symm = ⇑(EuclideanSpace.equiv I ℝ) from rfl]
  infer_instance

instance isProbabilityMeasure_gaussFDD (C : T → T → ℝ) (I : Finset T) :
    IsProbabilityMeasure (gaussFDD C I) := inferInstance

lemma integral_gaussFDD {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (I : Finset T) (f : (I → ℝ) → E) :
    ∫ x, f x ∂gaussFDD C I = ∫ x, f (ofLp x) ∂multivariateGaussian 0 (kernelMatrix C I) := by
  simp [gaussFDD, integral_map_equiv]

@[simp] lemma integral_id_gaussFDD (I : Finset T) : ∫ x, x ∂(gaussFDD C I) = 0 := by
  rw [integral_gaussFDD, ← PiLp.coe_continuousLinearEquiv 2 ℝ,
    ContinuousLinearEquiv.integral_comp_id_comm, integral_id_multivariateGaussian, map_zero]

@[simp] lemma integral_eval_gaussFDD (I : Finset T) (s : I) : ∫ x, x s ∂(gaussFDD C I) = 0 := by
  conv => enter [1, 2]; change fun x ↦ ContinuousLinearMap.proj (R := ℝ) s x
  rw [ContinuousLinearMap.integral_comp_id_comm, integral_id_gaussFDD, map_zero]
  exact IsGaussian.integrable_id

lemma covariance_gaussFDD (I : Finset T) (f g : (I → ℝ) → ℝ) :
    cov[f, g; gaussFDD C I] = cov[f ∘ ofLp, g ∘ ofLp; multivariateGaussian 0 (kernelMatrix C I)] := by
  rw [gaussFDD, covariance_map_equiv]
  rfl

lemma covariance_eval_gaussFDD (hC : IsPSDKernel C) (I : Finset T) (s t : I) :
    cov[fun x ↦ x s, fun x ↦ x t; gaussFDD C I] = C s t := by
  rw [covariance_gaussFDD]
  exact covariance_eval_multivariateGaussian (hC I) s t

/-- **Projectivity** of the finite-dimensional Gaussian laws. -/
theorem isProjectiveMeasureFamily_gaussFDD (hC : IsPSDKernel C) :
    IsProjectiveMeasureFamily (α := fun _ : T ↦ ℝ) (gaussFDD C) := by
  intro I J hJI
  nth_rw 2 [gaussFDD]
  rw [Measure.map_map]
  · have : (Finset.restrict₂ (π := fun _ ↦ ℝ) hJI ∘ (MeasurableEquiv.toLp 2 (I → ℝ)).symm) =
        ofLp ∘ (EuclideanSpace.restrict₂ hJI) := by ext; simp
    have h1 := measurePreserving_restrict₂_multivariateGaussian (μ := 0) (S := kernelMatrix C I)
      (hC I) hJI
    have e1 : EuclideanSpace.restrict₂ hJI (0 : EuclideanSpace ℝ I) = 0 := by
      ext i; simp
    have e2 : (kernelMatrix C I).submatrix (fun i : J ↦ ⟨i.val, hJI i.property⟩)
        (fun i : J ↦ ⟨i.val, hJI i.property⟩) = kernelMatrix C J := rfl
    rw [e1, e2] at h1
    rw [this, ((measurePreserving_ofLp_gaussFDD C J).comp h1).map_eq]
  · exact Finset.measurable_restrict₂ _
  · fun_prop

/-- **Kolmogorov extension**: the law on path space `T → ℝ` of the centered Gaussian process with
covariance `C`. -/
noncomputable def gaussLaw (C : T → T → ℝ) (hC : IsPSDKernel C) : Measure (T → ℝ) :=
  projectiveLimit (gaussFDD C) (isProjectiveMeasureFamily_gaussFDD hC)

instance isProbabilityMeasure_gaussLaw (hC : IsPSDKernel C) : IsProbabilityMeasure (gaussLaw C hC) := by
  unfold gaussLaw; infer_instance

lemma isProjectiveLimit_gaussLaw (hC : IsPSDKernel C) :
    IsProjectiveLimit (gaussLaw C hC) (gaussFDD C) :=
  isProjectiveLimit_projectiveLimit _

/-- The finite-dimensional laws of `gaussLaw C hC` are the `gaussFDD C I`. -/
theorem hasLaw_restrict_gaussLaw (hC : IsPSDKernel C) (I : Finset T) :
    HasLaw (fun ω : T → ℝ => I.restrict ω) (gaussFDD C I) (gaussLaw C hC) where
  aemeasurable := (Finset.measurable_restrict I).aemeasurable
  map_eq := isProjectiveLimit_gaussLaw hC I

/-- The coordinate process is a Gaussian process. -/
theorem isGaussianProcess_gaussLaw (hC : IsPSDKernel C) :
    IsGaussianProcess (fun t (ω : T → ℝ) => ω t) (gaussLaw C hC) where
  hasGaussianLaw I := (hasLaw_restrict_gaussLaw hC I).hasGaussianLaw

/-- The coordinate process is centered. -/
theorem integral_eval_gaussLaw (hC : IsPSDKernel C) (t : T) :
    ∫ ω, ω t ∂(gaussLaw C hC) = 0 := by
  rw [← integral_eval_gaussFDD (C := C) {t} ⟨t, by simp⟩, ← (hasLaw_restrict_gaussLaw hC {t}).map_eq,
    integral_map (φ := fun ω : T → ℝ => ({t} : Finset T).restrict ω)
      (Finset.measurable_restrict _).aemeasurable (measurable_pi_apply _).aestronglyMeasurable]
  rfl

/-- **Covariance**: `cov[Y s, Y t] = C s t`. -/
theorem covariance_eval_gaussLaw (hC : IsPSDKernel C) (s t : T) :
    cov[fun ω : T → ℝ => ω s, fun ω => ω t; gaussLaw C hC] = C s t := by
  rw [← covariance_eval_gaussFDD hC {s, t} ⟨s, by simp⟩ ⟨t, by simp⟩,
    ← (hasLaw_restrict_gaussLaw hC {s, t}).map_eq,
    covariance_map (Z := fun ω : T → ℝ => ({s, t} : Finset T).restrict ω)
      (measurable_pi_apply _).aestronglyMeasurable (measurable_pi_apply _).aestronglyMeasurable
      (Finset.measurable_restrict _).aemeasurable]
  rfl

/-- `E[Y s Y t] = C s t` (the process is centered). -/
theorem integral_mul_eval_gaussLaw (hC : IsPSDKernel C) (s t : T) :
    ∫ ω, ω s * ω t ∂(gaussLaw C hC) = C s t := by
  have hG := isGaussianProcess_gaussLaw hC
  rw [← covariance_eval_gaussLaw hC s t, covariance_eq_sub (hG.hasGaussianLaw_eval s).memLp_two
    (hG.hasGaussianLaw_eval t).memLp_two]
  simp [integral_eval_gaussLaw hC]

/-- **Uniqueness.** A measure on `T → ℝ` under which the coordinate process is a centered Gaussian process with
covariance `C` is `gaussLaw C hC`. -/
theorem eq_gaussLaw_of_covariance (hC : IsPSDKernel C) {Q : Measure (T → ℝ)}
    (h1 : IsGaussianProcess (fun t (ω : T → ℝ) => ω t) Q) (h2 : ∀ t, ∫ ω, ω t ∂Q = 0)
    (h3 : ∀ s t, cov[fun ω : T → ℝ => ω s, fun ω => ω t; Q] = C s t) : Q = gaussLaw C hC := by
  have : IsProbabilityMeasure Q := h1.isProbabilityMeasure
  refine IsProjectiveLimit.unique (P := gaussFDD C) (fun I => ?_) (isProjectiveLimit_gaussLaw hC)
  change Q.map (fun ω : T → ℝ => I.restrict ((fun t ω => ω t) · ω)) = gaussFDD C I
  apply (MeasurableEquiv.toLp 2 (_ → ℝ)).map_measurableEquiv_injective
  rw [MeasurableEquiv.coe_toLp, ← PiLp.coe_symm_continuousLinearEquiv 2 ℝ]
  have := (h1.hasGaussianLaw I).isGaussian_map
  apply IsGaussian.ext
  · rw [integral_map, integral_map, integral_map]
    · simp only [id_eq]
      rw [ContinuousLinearEquiv.integral_comp_id_comm,
        ContinuousLinearEquiv.integral_comp_comm]
      simp only [PiLp.continuousLinearEquiv_symm_apply, integral_id_gaussFDD,
        WithLp.toLp_zero, WithLp.toLp_eq_zero]
      congr with i
      rw [eval_integral]
      · simpa using h2 _
      · exact fun _ ↦ (h1.hasGaussianLaw_eval _).integrable
    all_goals fun_prop
  · rw [← ContinuousLinearMap.toBilinForm_inj]
    refine LinearMap.BilinForm.ext_of_isSymm isPosSemidef_covarianceBilin.isSymm
      isPosSemidef_covarianceBilin.isSymm fun x ↦ ?_
    simp only [ContinuousLinearMap.toBilinForm_apply]
    rw [PiLp.coe_symm_continuousLinearEquiv, covarianceBilin_apply_pi, covarianceBilin_apply_pi]
    · congrm ∑ i, ∑ j, _ * ?_
      rw [covariance_eval_gaussFDD hC, covariance_map]
      · exact h3 i j
      any_goals exact Measurable.aestronglyMeasurable (by fun_prop)
      exact .of_eval (fun _ ↦ h1.aemeasurable _)
    · exact fun i ↦ (IsGaussian.hasGaussianLaw_id.eval i).memLp_two
    · exact fun i ↦ ((h1.hasGaussianLaw I).isGaussian_map.hasGaussianLaw_id.eval i).memLp_two

/-- **Reindexing.** For `g : S → T`, the law of `(Y(g s))_{s ∈ S}` under `gaussLaw C` is `gaussLaw (C ∘ (g × g))`. -/
theorem map_comp_gaussLaw {S : Type*} [DecidableEq S] (hC : IsPSDKernel C) (g : S → T)
    (hCg : IsPSDKernel fun a b => C (g a) (g b)) :
    (gaussLaw C hC).map (fun ω s => ω (g s)) = gaussLaw (fun a b => C (g a) (g b)) hCg := by
  have hm : Measurable (fun (ω : T → ℝ) (s : S) => ω (g s)) := measurable_pi_iff.2 fun s => measurable_pi_apply (g s)
  have hG := isGaussianProcess_gaussLaw hC
  apply eq_gaussLaw_of_covariance hCg
  · refine ⟨fun I => ?_⟩
    have h := (hG.comp_right g).hasGaussianLaw I
    have hr : Measurable (fun ω : S → ℝ => I.restrict ((fun t (ω : S → ℝ) => ω t) · ω)) :=
      Finset.measurable_restrict I
    refine ⟨hr.aemeasurable, ?_⟩
    rw [Measure.map_map hr hm]
    exact h.isGaussian_map
  · intro t
    rw [integral_map hm.aemeasurable (measurable_pi_apply t).aestronglyMeasurable]
    exact integral_eval_gaussLaw hC (g t)
  · intro s t
    rw [covariance_map (measurable_pi_apply s).aestronglyMeasurable
      (measurable_pi_apply t).aestronglyMeasurable hm.aemeasurable]
    exact covariance_eval_gaussLaw hC (g s) (g t)

end GaussianLean

import Mathlib
import GaussianLean.GaussianFields.SpectralIsometry
import GaussianLean.GaussianFields.L2Gaussian

/-!
# Elements of the Gaussian Hilbert space are Gaussian

For the field `P = gaussianField μ` and a set `U`, every `Z ∈ H(U) = gaussianSpace μ U` is centered Gaussian with
variance `‖Z‖² = ‖T Z‖²_{L²(μ)}` (`T = spectralIsometry μ U`), and every finite family `(Z_k)` in `H(U)` is jointly
Gaussian with `cov[Z_j, Z_k] = ⟪T Z_j, T Z_k⟫_{L²(μ)}`. This is the bridge used to pass from the field to
spectral (sequence) space.

* `isCenteredGaussianL2_linearCombination`: finite combinations `∑ c_t Y(t)` are `N(0, ‖·‖²)`;
* `hasGaussianLaw_gaussianSpace_pi`: finite families in `H(U)` are jointly Gaussian;
-/

open MeasureTheory ProbabilityTheory Finsupp
open scoped InnerProductSpace

set_option linter.unusedSectionVars false

namespace GaussianLean

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [DecidableEq E] (μ : Measure E) [IsFiniteMeasure μ]

/-- Finite linear combinations `∑ c_t Y(t)`, `t ∈ U`, have law `N(0, ‖∑ c_t Y(t)‖²_{L²(P)})`. -/
theorem isCenteredGaussianL2_linearCombination (U : Set E) (c : U →₀ ℝ) :
    IsCenteredGaussianL2 (linearCombination ℝ (fun t : U => fieldL2 μ t) c) := by
  set P := gaussianField μ
  have hX : linearCombination ℝ (fun t : U => fieldL2 μ t) c = ∑ t ∈ c.support, c t • fieldL2 μ t := by
    rw [linearCombination_apply, Finsupp.sum]
  have hae : ⇑(linearCombination ℝ (fun t : U => fieldL2 μ t) c) =ᵐ[P]
      fun ω => ∑ t ∈ c.support, c t • ω t := by
    rw [hX]
    filter_upwards [coeFn_finset_sum c.support (fun t : U => c t • fieldL2 μ t),
      (Filter.eventually_all_finset c.support).2 fun t _ => Lp.coeFn_smul (c t) (fieldL2 μ t),
      (Filter.eventually_all_finset c.support).2 fun t _ => fieldL2_ae μ (t : E)] with ω h1 h2 h3
    rw [h1]
    refine Finset.sum_congr rfl fun t ht => ?_
    rw [h2 t ht, Pi.smul_apply, h3 t ht]
  have hG : HasGaussianLaw (fun ω : E → ℝ => ∑ t ∈ c.support, c t • ω t) P :=
    (((isGaussianProcess_gaussianField μ).restrict U).smul fun t : U => c t).hasGaussianLaw_fun_sum
  apply isCenteredGaussianL2_of_hasGaussianLaw _ (hG.congr hae.symm)
  rw [integral_congr_ae hae, integral_finsetSum]
  · simp [integral_const_mul, P, integral_eval_gaussianField]
  · intro t _
    exact (((isGaussianProcess_gaussianField μ).hasGaussianLaw_eval (t : E)).integrable).const_mul _

/-- All elements of `span{Y(t) : t ∈ U}` are centered Gaussian. -/
lemma isCenteredGaussianL2_of_mem_span (U : Set E) {X : Lp ℝ 2 (gaussianField μ)}
    (hX : X ∈ Submodule.span ℝ (Set.range fun t : U => fieldL2 μ t)) : IsCenteredGaussianL2 X := by
  rw [← Finsupp.range_linearCombination] at hX
  obtain ⟨c, rfl⟩ := hX
  exact isCenteredGaussianL2_linearCombination μ U c

/-- **Every element of `H(U)` is centered Gaussian** with variance `‖Z‖²`. -/
theorem isCenteredGaussianL2_of_mem_gaussianSpace {U : Set E} {Z : Lp ℝ 2 (gaussianField μ)}
    (hZ : Z ∈ gaussianSpace μ U) : IsCenteredGaussianL2 Z :=
  isCenteredGaussianL2_of_mem_closure _ (fun _ hX => isCenteredGaussianL2_of_mem_span μ U hX) hZ

/-- **Joint Gaussianity**: every finite family in `H(U)` is jointly Gaussian. -/
theorem hasGaussianLaw_gaussianSpace_pi {U : Set E} {ι : Type*} [Fintype ι] (Z : ι → gaussianSpace μ U) :
    HasGaussianLaw (fun ω k => (Z k : Lp ℝ 2 (gaussianField μ)) ω) (gaussianField μ) :=
  hasGaussianLaw_pi_of_forall_mem (gaussianSpace μ U)
    (fun _ hX => isCenteredGaussianL2_of_mem_gaussianSpace μ hX) (fun k => (Z k : Lp ℝ 2 _))
    (fun k => (Z k).2)

/-- **Covariances in spectral terms**: `cov[Z₁, Z₂] = ⟪Z₁, Z₂⟫_{L²(P)} = ⟪T Z₁, T Z₂⟫_{L²(μ)}`. -/
theorem covariance_gaussianSpace {U : Set E} (Z₁ Z₂ : gaussianSpace μ U) :
    cov[(Z₁ : Lp ℝ 2 (gaussianField μ)), (Z₂ : Lp ℝ 2 (gaussianField μ)); gaussianField μ] =
      ⟪(spectralIsometry μ U Z₁ : Lp ℂ 2 μ), (spectralIsometry μ U Z₂ : Lp ℂ 2 μ)⟫_ℝ := by
  rw [covariance_eq_inner (isCenteredGaussianL2_of_mem_gaussianSpace μ Z₁.2)
    (isCenteredGaussianL2_of_mem_gaussianSpace μ Z₂.2), inner_spectralIsometry]

end GaussianLean

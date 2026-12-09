import Mathlib
import GaussianLean.PeriodogramRegression.Coefficients

/-!
# A centered Gaussian vector is `multivariateGaussian 0 S` with `S` its second-moment matrix
(paper: proof of Theorem `thm:clt`, Step 1: "the coefficients `X_k`, `k ∈ 𝒦_N`, are jointly Gaussian")

`hasLaw_multivariateGaussian_of_hasGaussianLaw`: if `ξ : Ω → ℝ^ι` has a Gaussian law and centered coordinates, then
`ξ ~ N(0, S)` with `S_{ij} = E[ξ_i ξ_j]` (Mathlib's `multivariateGaussian`), by characteristic functions.
-/

open MeasureTheory ProbabilityTheory Matrix Complex
open scoped RealInnerProductSpace

namespace Microergodic

set_option linter.unusedSectionVars false

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The second-moment matrix `S_{ij} = E[ξ_i ξ_j]`. -/
noncomputable def momentMat (ξ : Ω → EuclideanSpace ℝ ι) (P : Measure Ω) : Matrix ι ι ℝ :=
  Matrix.of fun i j => ∫ ω, ξ ω i * ξ ω j ∂P

lemma memLp_coord {ξ : Ω → EuclideanSpace ℝ ι} (hξ : HasGaussianLaw ξ P) (i : ι) :
    MemLp (fun ω => ξ ω i) 2 P := by
  have h := hξ.memLp_two
  have hL : MemLp (fun ω => (EuclideanSpace.proj i : EuclideanSpace ℝ ι →L[ℝ] ℝ) (ξ ω)) 2 P :=
    (EuclideanSpace.proj i : EuclideanSpace ℝ ι →L[ℝ] ℝ).comp_memLp' h
  simpa using hL

lemma integral_sum_sq {ξ : Ω → EuclideanSpace ℝ ι} (hξ : HasGaussianLaw ξ P) (x : ι → ℝ) :
    ∫ ω, (∑ i, x i * ξ ω i) ^ 2 ∂P = ∑ i, ∑ j, x i * x j * momentMat ξ P i j := by
  have hint : ∀ i j, Integrable (fun ω => ξ ω i * ξ ω j) P := fun i j =>
    (memLp_coord hξ i).integrable_mul (memLp_coord hξ j)
  have e : ∀ ω, (∑ i, x i * ξ ω i) ^ 2 = ∑ i, ∑ j, x i * x j * (ξ ω i * ξ ω j) := by
    intro ω; rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  simp_rw [e]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (hint i j).const_mul _]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => (hint i j).const_mul _]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_const_mul]; rfl

lemma momentMat_posSemidef {ξ : Ω → EuclideanSpace ℝ ι} (hξ : HasGaussianLaw ξ P) :
    (momentMat ξ P).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
  · ext i j
    simp only [conjTranspose_apply, star_trivial, momentMat, of_apply]
    congr 1; funext ω; ring
  · have h := integral_sum_sq hξ x
    have h0 : 0 ≤ ∫ ω, (∑ i, x i * ξ ω i) ^ 2 ∂P := integral_nonneg fun ω => sq_nonneg _
    rw [h] at h0
    simp only [star_trivial, dotProduct, mulVec]
    refine h0.trans (le_of_eq ?_)
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring

/-- **A centered Gaussian vector is `N(0, S)`, `S_{ij} = E[ξ_i ξ_j]`.** -/
theorem hasLaw_multivariateGaussian_of_hasGaussianLaw {ξ : Ω → EuclideanSpace ℝ ι}
    (hξ : HasGaussianLaw ξ P) (hmean : ∀ i, ∫ ω, ξ ω i ∂P = 0) :
    HasLaw ξ (multivariateGaussian 0 (momentMat ξ P)) P := by
  refine ⟨hξ.aemeasurable, ?_⟩
  have hS := momentMat_posSemidef hξ
  have : IsFiniteMeasure (P.map ξ) := Measure.isFiniteMeasure_map _ _
  refine Measure.ext_of_charFun (funext fun t => ?_)
  rw [hξ.charFun_map_eq, charFun_multivariateGaussian hS]
  have hin : ∀ ω, ⟪t, ξ ω⟫ = ∑ i, t i * ξ ω i := fun ω => by
    rw [PiLp.inner_apply]; refine Finset.sum_congr rfl fun i _ => ?_
    simp [mul_comm]
  have hmean' : ∫ ω, ⟪t, ξ ω⟫ ∂P = 0 := by
    simp_rw [hin]
    rw [integral_finsetSum _ fun i _ => ((memLp_coord hξ i).integrable one_le_two).const_mul _]
    simp [integral_const_mul, hmean]
  have hvar : Var[fun ω => ⟪t, ξ ω⟫; P] = t ⬝ᵥ momentMat ξ P *ᵥ t := by
    rw [variance_of_integral_eq_zero (by fun_prop) hmean']
    simp_rw [hin]
    rw [integral_sum_sq hξ]
    simp only [dotProduct, mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [hmean', hvar]
  simp

section Coef

open GaussianLean ComplexConjugate

variable {n : ℕ}

lemma integral_coefVal_mul {ξ : Ω → EuclideanSpace ℝ (Fin n)} (hξ : HasGaussianLaw ξ P)
    (w c : Fin n → ℂ) :
    ∫ ω, coefVal w (ξ ω) * coefVal c (ξ ω) ∂P =
      ∑ t, ∑ u, w t * c u * ((momentMat ξ P t u : ℝ) : ℂ) := by
  have hint : ∀ i j, Integrable (fun ω => ξ ω i * ξ ω j) P := fun i j =>
    (memLp_coord hξ i).integrable_mul (memLp_coord hξ j)
  have hintC : ∀ i j, Integrable (fun ω => ((ξ ω i * ξ ω j : ℝ) : ℂ)) P := fun i j => (hint i j).ofReal
  have e : ∀ ω, coefVal w (ξ ω) * coefVal c (ξ ω) =
      ∑ t, ∑ u, w t * c u * ((ξ ω t * ξ ω u : ℝ) : ℂ) := by
    intro ω; simp only [coefVal]; rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun u _ => by push_cast; ring
  simp_rw [e]
  rw [integral_finsetSum _ fun t _ => integrable_finsetSum _ fun u _ => (hintC t u).const_mul _]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [integral_finsetSum _ fun u _ => (hintC t u).const_mul _]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [integral_const_mul, integral_complex_ofReal]; rfl

/-- `coefCov S w w' = E[X_w conj X_{w'}]` for `S` the second-moment matrix of `ξ`. -/
theorem coefCov_momentMat {ξ : Ω → EuclideanSpace ℝ (Fin n)} (hξ : HasGaussianLaw ξ P) (w w' : Fin n → ℂ) :
    coefCov (momentMat ξ P) w w' = ∫ ω, coefVal w (ξ ω) * conj (coefVal w' (ξ ω)) ∂P := by
  have e : ∀ x : Fin n → ℝ, conj (coefVal w' x) = coefVal (fun u => conj (w' u)) x := by
    intro x; simp [coefVal, map_sum]
  simp_rw [e]
  rw [integral_coefVal_mul hξ w _]; rfl

/-- `coefPCov S w w' = E[X_w X_{w'}]`. -/
theorem coefPCov_momentMat {ξ : Ω → EuclideanSpace ℝ (Fin n)} (hξ : HasGaussianLaw ξ P) (w w' : Fin n → ℂ) :
    coefPCov (momentMat ξ P) w w' = ∫ ω, coefVal w (ξ ω) * coefVal w' (ξ ω) ∂P := by
  rw [integral_coefVal_mul hξ w w']; rfl

end Coef

end Microergodic

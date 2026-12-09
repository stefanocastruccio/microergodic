import Mathlib
import Microergodic.Theorem3.GaussianVector
import GaussianLean.SamplePaths.Density

/-!
# The continuously observed field: the coefficients `X_k`, `k ∈ 𝒦`, as a finite Gaussian data vector
(paper: "Localized coefficients"; proof of Theorem `thm:clt`, Steps 1–2)

For a finite set `𝒦` of frequencies and the mean-square coefficients `X_k = ∫ χ(t) e^{-i⟪k,t⟫} Y(t) dt`
(`fourierCoeff`, `GaussianLean/SamplePaths`), the vector `ξ = (Re X_k, Im X_k)_{k ∈ 𝒦}` (indexed by `Fin (2#𝒦)`, `dataVec`)
is a finite centered Gaussian vector: `ξ ~ N(0, S)` with `S = E[ξξᵀ]` (`hasLaw_dataVec`), and with the weights
`w_k = e_{(k,Re)} + i e_{(k,Im)}` (`dataW`) one has exactly `X_k = ∑_t w_k(t) ξ_t` (`coefVal_dataW`). Hence
`coefCov S w_k w_ℓ = E[X_k conj X_ℓ]` and `coefPCov S w_k w_ℓ = E[X_k X_ℓ]` (`coefCov_dataW`, `coefPCov_dataW`),
which `SamplePaths.Density` evaluates as spectral integrals. This is how the continuous-observation model enters the finite
Gaussian framework of `periodogram_regression_clt`.
-/

open MeasureTheory ProbabilityTheory Matrix Complex GaussianLean
open scoped ComplexConjugate

namespace Microergodic

set_option linter.unusedSectionVars false

variable {d : ℕ}

/-! ### Encoding a finite family of complex variables -/

/-- `2 #𝒦`. -/
def nK (K : Finset (Fin d → ℤ)) : ℕ := K.card * 2

/-- `Fin (2#𝒦) ≃ 𝒦 × Bool` (`true` = real part, `false` = imaginary part). -/
noncomputable def encK (K : Finset (Fin d → ℤ)) : Fin (nK K) ≃ K × Bool :=
  finProdFinEquiv.symm.trans (Equiv.prodCongr K.equivFin.symm finTwoEquiv)

/-- `Re z` or `Im z`. -/
def reIm (z : ℂ) (b : Bool) : ℝ := if b then z.re else z.im

/-- The data vector `ξ = (Re X_k, Im X_k)_{k ∈ 𝒦}`. -/
noncomputable def dataVec {Ω : Type*} (X : (Fin d → ℤ) → Ω → ℂ) (K : Finset (Fin d → ℤ)) (ω : Ω) :
    EuclideanSpace ℝ (Fin (nK K)) :=
  WithLp.toLp 2 fun t => reIm (X (encK K t).1 ω) (encK K t).2

/-- The weights `w_k`: `X_k = ∑_t w_k(t) ξ_t`. -/
noncomputable def dataW (K : Finset (Fin d → ℤ)) (k : Fin d → ℤ) : Fin (nK K) → ℂ := fun t =>
  if ((encK K t).1 : Fin d → ℤ) = k then (if (encK K t).2 then 1 else I) else 0

theorem coefVal_dataW {Ω : Type*} (X : (Fin d → ℤ) → Ω → ℂ) (K : Finset (Fin d → ℤ)) {k : Fin d → ℤ}
    (hk : k ∈ K) (ω : Ω) : coefVal (dataW K k) (dataVec X K ω) = X k ω := by
  classical
  unfold coefVal
  rw [← (encK K).symm.sum_comp, Fintype.sum_prod_type]
  simp only [dataW, dataVec, Equiv.apply_symm_apply]
  rw [Finset.sum_eq_single ⟨k, hk⟩]
  · simp only [reIm]; simp [mul_comm (I)]
  · intro b _ hb
    have : (b : Fin d → ℤ) ≠ k := fun h => hb (Subtype.ext h)
    simp [this]
  · simp

/-! ### Gaussianity -/

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

/-- The reindexing map `ℝ^{𝒦 × Bool} → ℝ^{Fin (2#𝒦)}`. -/
noncomputable def encCLM (K : Finset (Fin d → ℤ)) : (K × Bool → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin (nK K)) :=
  LinearMap.toContinuousLinearMap
    ((WithLp.linearEquiv 2 ℝ (Fin (nK K) → ℝ)).symm.toLinearMap ∘ₗ
      (LinearEquiv.funCongrLeft ℝ ℝ (encK K)).toLinearMap)

lemma encCLM_apply (K : Finset (Fin d → ℤ)) (x : K × Bool → ℝ) :
    encCLM K x = WithLp.toLp 2 (fun t => x (encK K t)) := rfl

theorem hasGaussianLaw_dataVec (X : (Fin d → ℤ) → Ω → ℂ) (K : Finset (Fin d → ℤ))
    (hX : HasGaussianLaw (fun ω (p : K × Bool) => reIm (X p.1 ω) p.2) P) :
    HasGaussianLaw (dataVec X K) P := by
  have h := hX.map_fun (encCLM K)
  convert h using 1
  funext ω
  rw [encCLM_apply]; rfl

theorem hasLaw_dataVec (X : (Fin d → ℤ) → Ω → ℂ) (K : Finset (Fin d → ℤ))
    (hX : HasGaussianLaw (fun ω (p : K × Bool) => reIm (X p.1 ω) p.2) P)
    (hmean : ∀ k ∈ K, ∀ b, ∫ ω, reIm (X k ω) b ∂P = 0) :
    HasLaw (dataVec X K) (multivariateGaussian 0 (momentMat (dataVec X K) P)) P :=
  hasLaw_multivariateGaussian_of_hasGaussianLaw (hasGaussianLaw_dataVec X K hX)
    fun t => hmean _ (encK K t).1.2 _

theorem coefCov_dataW (X : (Fin d → ℤ) → Ω → ℂ) (K : Finset (Fin d → ℤ))
    (hX : HasGaussianLaw (fun ω (p : K × Bool) => reIm (X p.1 ω) p.2) P) {k l : Fin d → ℤ}
    (hk : k ∈ K) (hl : l ∈ K) :
    coefCov (momentMat (dataVec X K) P) (dataW K k) (dataW K l) = ∫ ω, X k ω * conj (X l ω) ∂P := by
  rw [coefCov_momentMat (hasGaussianLaw_dataVec X K hX)]
  simp_rw [coefVal_dataW X K hk, coefVal_dataW X K hl]

theorem coefPCov_dataW (X : (Fin d → ℤ) → Ω → ℂ) (K : Finset (Fin d → ℤ))
    (hX : HasGaussianLaw (fun ω (p : K × Bool) => reIm (X p.1 ω) p.2) P) {k l : Fin d → ℤ}
    (hk : k ∈ K) (hl : l ∈ K) :
    coefPCov (momentMat (dataVec X K) P) (dataW K k) (dataW K l) = ∫ ω, X k ω * X l ω ∂P := by
  rw [coefPCov_momentMat (hasGaussianLaw_dataVec X K hX)]
  simp_rw [coefVal_dataW X K hk, coefVal_dataW X K hl]

end Microergodic

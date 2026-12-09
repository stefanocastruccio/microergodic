import Mathlib
import Microergodic.Grid.LogCommutatorExpansion
import Microergodic.Theorem4.PaperNormalization

/-!
# Theorem `thm:grid`(b) with `expansion0` of Lemma `lem:gridlambda` proved from the model

`GridModelD.expansion0` (`Grid.LogCommutatorExpansion`) proves the field `expansion0` of `GridLambda0`; the remaining field is the gradient
bound `GridLamGrad` (the field `grad` of `GridLambda0`).
-/

open MeasureTheory ProbabilityTheory Filter Matrix GaussianLean Finset Metric
open scoped Real Topology

namespace Microergodic

variable {d J : ℕ}

/-- The gradient bound of Lemma `lem:gridlambda`: `|λ^h(k) - λ^h(ℓ)| ≤ C|k-ℓ|(1+|k|)^{-1}` for `|k-ℓ| ≤ |k|/2`. -/
def GridLamGrad (D : GridDesign d J) (bF : ℝ → Fin (J + 1) → Freq d → ℝ) (β : ℝ) (μ : Fin (J + 1) → ℝ) : Prop :=
  ∃ C, ∀ N, ∀ k ∈ D.K N, ∀ l ∈ D.K N,
    ‖latticePt d (2 * π / D.L) (k - l)‖ ≤ ‖latticePt d (2 * π / D.L) k‖ / 2 →
    |D.lamH bF β μ N k - D.lamH bF β μ N l| ≤
      C * ‖latticePt d (2 * π / D.L) (k - l)‖ * (1 + ‖latticePt d (2 * π / D.L) k‖)⁻¹

/-- `GridLambda0` from the model and the gradient bound. -/
theorem GridModelD.gridLambda0_of {D : GridDesign d J} {f : Freq d → ℝ} {μ : Fin (J + 1) → ℝ}
    {bF eF ℓ : ℝ → Fin (J + 1) → Freq d → ℝ} {𝓑 : Set ℝ} {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR : ℝ}
    (M : GridModelD D f μ bF eF ℓ 𝓑 β γ γR) (hg : GridLamGrad D bF β μ) :
    GridLambda0 D bF (eF β 0) (ℓ β 0) β μ :=
  ⟨M.expansion0, hg⟩

/-- **Theorem `thm:grid`(b)** from the model, the gradient bound `GridLamGrad` and `MeasOffB`. -/
theorem thm_grid_b_Z' (D : GridDesign d J) (f : Freq d → ℝ) (μ : Fin (J + 1) → ℝ)
    (bF eF ℓ : ℝ → Fin (J + 1) → Freq d → ℝ) (𝓑 : Set ℝ) (β : ℝ) (γ : Fin (J + 1) → ℝ) (γR : ℝ)
    (M : GridModelD D f μ bF eF ℓ 𝓑 β γ γR) {m η : ℝ} (hm : 0 < m) (hm2 : m ≤ 2) (hmR : m ≤ γR)
    (hmj : ∀ j, j ≠ 0 → m ≤ γ j)
    (hw : (d : ℝ) / (8 * β) < η ∧ η < min (1 / 2) (1 - d / (4 * m)))
    (hg : GridLamGrad D bF β μ) (hoff : MeasOffB bF 𝓑)
    {Ω : ℕ → Type*} {mΩ : ∀ N, MeasurableSpace (Ω N)} {P : (N : ℕ) → Measure (Ω N)}
    [∀ N, IsProbabilityMeasure (P N)]
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    (ξ : (N : ℕ) → Ω N → EuclideanSpace ℝ (Fin (D.n N)))
    (hξ : ∀ N, HasLaw (ξ N) (multivariateGaussian 0 (D.S f N)) (P N))
    {Y : Ω' → EuclideanSpace ℝ (Fin (J + 2))}
    (hY : HasLaw Y (multivariateGaussian 0
      ((μ 0 ^ 2 * kappaChi D.χ D.L) • (gridGe (eF β) β γ (ℓ β 0) D.c)⁻¹)) P') :
    (gridGe (eF β) β γ (ℓ β 0) D.c).PosDef ∧
    TendstoInDistribution
      (fun N ω => Matrix.toEuclideanCLM (𝕜 := ℝ) (sqrtD (D.K N) (D.aE (D.lamC bF β μ) N))
        (WithLp.toLp 2 (D.errE bF (D.pilotRatio η) β μ N (ξ N ω).ofLp)))
      atTop Y P P' :=
  thm_grid_b_Y0 D f μ bF eF ℓ 𝓑 β γ γR M hm hm2 hmR hmj hw (M.gridLambda0_of hg) hoff ξ hξ hY

/-- **Theorem `thm:grid`(b), paper normalization**, from the model, `GridLamGrad` and `MeasOffB`. -/
theorem thm_grid_b_paper_Z' (D : GridDesign d J) (f : Freq d → ℝ) (μ : Fin (J + 1) → ℝ)
    (bF eF ℓ : ℝ → Fin (J + 1) → Freq d → ℝ) (𝓑 : Set ℝ) (β : ℝ) (γ : Fin (J + 1) → ℝ) (γR : ℝ)
    (M : GridModelD D f μ bF eF ℓ 𝓑 β γ γR) {m η : ℝ} (hm : 0 < m) (hm2 : m ≤ 2) (hmR : m ≤ γR)
    (hmj : ∀ j, j ≠ 0 → m ≤ γ j)
    (hw : (d : ℝ) / (8 * β) < η ∧ η < min (1 / 2) (1 - d / (4 * m)))
    (hg : GridLamGrad D bF β μ) (hoff : MeasOffB bF 𝓑)
    {Ω : ℕ → Type*} {mΩ : ∀ N, MeasurableSpace (Ω N)} {P : (N : ℕ) → Measure (Ω N)}
    [∀ N, IsProbabilityMeasure (P N)]
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    (ξ : (N : ℕ) → Ω N → EuclideanSpace ℝ (Fin (D.n N)))
    (hξ : ∀ N, HasLaw (ξ N) (multivariateGaussian 0 (D.S f N)) (P N))
    {Y : Ω' → EuclideanSpace ℝ (Fin (J + 2))}
    (hY : HasLaw Y (multivariateGaussian 0
      ((μ 0 ^ 2 * kappaChi D.χ D.L) • (gridGe (eF β) β γ (ℓ β 0) D.c)⁻¹)) P') :
    (gridGe (eF β) β γ (ℓ β 0) D.c).PosDef ∧
    TendstoInDistribution
      (fun N ω => Matrix.toEuclideanCLM (𝕜 := ℝ) (sqrtD (D.K N) (D.aE (D.lamP (eF β 0) (ℓ β 0) β (μ 0)) N))
        (WithLp.toLp 2 (D.errE bF (D.pilotRatio η) β μ N (ξ N ω).ofLp)))
      atTop Y P P' :=
  thm_grid_b_paper D f μ bF eF ℓ 𝓑 β γ γR M hm hm2 hmR hmj hw
    (M.gridLambdaFacts_of (M.gridLambda0_of hg)) hoff ξ hξ hY

end Microergodic

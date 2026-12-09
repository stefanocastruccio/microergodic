import Mathlib
import Microergodic.Theorem3.RegressorExpansion
import Microergodic.Families.MaternRangeDelta

/-!
# Theorem `thm:clt` and Corollary `cor:matern` with (C3) and the regressor expansion proved
(paper: Theorem `thm:clt`, Corollary `cor:matern`)

The hypotheses `ContSmoothingFacts` of `thm_clt_paper` are reduced to the single gradient bound of (C1)
(`ContGradFact`): the regressor expansion and (C3) are proved from Assumptions `ass:A`–`ass:C`
(`ContModelPaper.expansion`, `ContModelPaper.C3`, `Theorem3.RegressorExpansion`).
-/

open MeasureTheory ProbabilityTheory Filter Matrix GaussianLean
open scoped Real Topology

namespace Microergodic

variable {d J : ℕ}

/-- **The remaining hypothesis**: the gradient part of (C1), `|∇a_j(k)| ≤ C|k|^{-γ_j-1}`, integrated along
`[k, ℓ]` for `|k-ℓ| ≤ |k|/2`. -/
def ContGradFact (D : ContDesign d J) (γ : Fin (J + 1) → ℝ) : Prop :=
  ∃ C, ∀ k l, D.K₀ ≤ ‖freqPt D.L k‖ → D.K₀ ≤ ‖freqPt D.L l‖ →
    ‖latticePt d (2 * π / D.L) (k - l)‖ ≤ ‖latticePt d (2 * π / D.L) k‖ / 2 → ∀ j,
    |D.a k j - D.a l j| ≤ C * ‖latticePt d (2 * π / D.L) (k - l)‖ *
      (1 + ‖latticePt d (2 * π / D.L) k‖)⁻¹ * ‖freqPt D.L k‖ ^ (-γ j)

theorem ContModelPaper.smoothingFacts {D : ContDesign d J} {f : Freq d → ℝ} {μ : Fin (J + 1) → ℝ}
    {e : Fin (J + 1) → Freq d → ℝ} {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR : ℝ}
    (M : ContModelPaper D f μ e β γ γR) (G : ContGradFact D γ) : ContSmoothingFacts D f μ e γ γR :=
  ⟨M.expansion, G, M.C3⟩
/-- **Theorem `thm:clt`** for the paper's model, with the gradient bound of (C1) as the only hypothesis. -/
theorem thm_clt (D : ContDesign d J) (f : Freq d → ℝ) (μ : Fin (J + 1) → ℝ)
    (e : Fin (J + 1) → Freq d → ℝ) (β : ℝ) (γ : Fin (J + 1) → ℝ) (γR : ℝ)
    (M : ContModelPaper D f μ e β γ γR) (G : ContGradFact D γ)
    [IsFiniteMeasure (spectralMeasure volume f)]
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Y : Ω' → EuclideanSpace ℝ (Fin (J + 1))}
    (hY : HasLaw Y (multivariateGaussian 0 ((μ 0 ^ 2 * D.kappa) • (contG e γ)⁻¹)) P') :
    (contG e γ).PosDef ∧
    TendstoInDistribution
      (fun N ω => Matrix.toEuclideanCLM (𝕜 := ℝ) (sqrtD (D.K N) D.a)
        (WithLp.toLp 2 (D.est (spectralMeasure volume f) N ω) - WithLp.toLp 2 μ))
      atTop Y (fun _ => gaussianField (spectralMeasure volume f)) P' :=
  thm_clt_paper D f μ e β γ γR M (M.smoothingFacts G) hY
/-- **Corollary `cor:matern`** for the paper's model, with the gradient bound of (C1) as the only hypothesis. -/
theorem cor_matern {D : ContDesign 4 1} {f : Freq 4 → ℝ} {μ : Fin 2 → ℝ} {e : Fin 2 → Freq 4 → ℝ}
    {β : ℝ} {γ : Fin 2 → ℝ} {γR : ℝ} (M : ContModelPaper D f μ e β γ γR) (G : ContGradFact D γ)
    [IsFiniteMeasure (spectralMeasure volume f)] (hγ1 : γ 1 = 2) {αb2 α2 : ℝ}
    (hμ1 : μ 1 = -μ 0 * β * (α2 - αb2))
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : Ω' → ℝ} (hZ : HasLaw Z (gaussianReal 0 (D.kappa / β ^ 2).toNNReal) P') :
    TendstoInDistribution
      (fun N ω => √(gramDiag (D.K N) D.a 1) *
        (αb2 - D.est (spectralMeasure volume f) N ω 1 / (β * D.est (spectralMeasure volume f) N ω 0) - α2))
      atTop Z (fun _ => gaussianField (spectralMeasure volume f)) P' ∧
    ∃ c > 0, ∃ C, ∀ᶠ N in atTop, c * Real.log (D.R N) ≤ gramDiag (D.K N) D.a 1 ∧
      gramDiag (D.K N) D.a 1 ≤ C * Real.log (D.R N) :=
  M.cor_matern (M.smoothingFacts G) hγ1 hμ1 hZ
end Microergodic

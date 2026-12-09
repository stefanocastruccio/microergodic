import Mathlib
import Microergodic.Theorem3.Amplitudes
import Microergodic.Theorem3.AssumptionC2

/-!
# Theorem `thm:clt` and Corollary `cor:matern` from the model hypotheses alone
(paper: Assumption `ass:C` (`e_i ∈ C²(S^{d-1})`), Theorem `thm:clt`, Corollary `cor:matern`;
Lemma `lem:smooth`)

`thm_clt_full` (`Microergodic/Theorem3/GradientBound.lean`) takes the regularity `BasisRegular` of the basis as a hypothesis. Here it is derived
from Assumption `ass:C` with the paper's `C²` direction functions (`AssC2`, `Microergodic/Theorem3/AssumptionC2.lean`), via the cutoff split
`AssC2.exists_split` and the symbol bounds of the cut-off homogeneous terms (`GaussianLean.symbolBounds_cutoffTerm`):

* `ContModelPaper.basisRegular`: `ContModelPaper` + `AssC2 → BasisRegular`;
* `thm_clt_full2`, `cor_matern_full2`, `thm_clt_amplitudes2`: Theorem `thm:clt` (and the amplitudes form) and
  Corollary `cor:matern` with only the model hypotheses `ContModelPaper` (which includes `AssC2`).
-/

open MeasureTheory ProbabilityTheory Filter Matrix GaussianLean
open scoped Real Topology

namespace Microergodic

variable {d J : ℕ}

/-- **`BasisRegular` from Assumption `ass:C` with `C²` direction functions.** -/
theorem ContModelPaper.basisRegular {D : ContDesign d J} {f : Freq d → ℝ} {μ : Fin (J + 1) → ℝ}
    {e : Fin (J + 1) → Freq d → ℝ} {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR : ℝ}
    (M : ContModelPaper D f μ e β γ γR) (H : AssC2 D.b e β γ γR) : BasisRegular D β γ := by
  intro j
  have hs : ∀ i, 0 ≤ 2 * β + γ i := fun i => by linarith [M.beta_pos, M.gamma_nonneg i]
  have hγR : ∀ i, γ i ≤ γR := fun i => by linarith [M.gamma_le i, M.gammaR]
  obtain ⟨g₁, g₂, hb, hg₁, hm, ⟨B, hB⟩, hR⟩ := H.exists_split M.gamma_mono.monotone hγR hs j
  obtain ⟨C₀, h₀⟩ := hg₁.bdd (hs j)
  obtain ⟨C₁, h₁⟩ := hg₁.fderiv_bound
  obtain ⟨C₂, h₂⟩ := hg₁.fderiv2_bound
  exact ⟨g₁, g₂, C₀, C₁, C₂, B, 2, hb, hg₁.1, h₀, h₁, h₂, hm.aestronglyMeasurable, hB, hR⟩
/-- **Theorem `thm:clt`** from the model hypotheses alone (`ContModelPaper`, Assumption `ass:C` with `C²`
direction functions): `G` is positive definite and `D_N^{1/2}(μ̂_N - μ) ⇒ N(0, μ₀² κ_χ G⁻¹)`. -/
theorem thm_clt_full2 (D : ContDesign d J) (f : Freq d → ℝ) (μ : Fin (J + 1) → ℝ)
    (e : Fin (J + 1) → Freq d → ℝ) (β : ℝ) (γ : Fin (J + 1) → ℝ) (γR : ℝ)
    (M : ContModelPaper D f μ e β γ γR)
    [IsFiniteMeasure (spectralMeasure volume f)]
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Y : Ω' → EuclideanSpace ℝ (Fin (J + 1))}
    (hY : HasLaw Y (multivariateGaussian 0 ((μ 0 ^ 2 * D.kappa) • (contG e γ)⁻¹)) P') :
    (contG e γ).PosDef ∧
    TendstoInDistribution
      (fun N ω => Matrix.toEuclideanCLM (𝕜 := ℝ) (sqrtD (D.K N) D.a)
        (WithLp.toLp 2 (D.est (spectralMeasure volume f) N ω) - WithLp.toLp 2 μ))
      atTop Y (fun _ => gaussianField (spectralMeasure volume f)) P' :=
  thm_clt_full D f μ e β γ γR M (M.basisRegular M.basis_C2) hY
/-- **Theorem `thm:clt`, the amplitudes**, from the model hypotheses alone. -/
theorem thm_clt_amplitudes2 (D : ContDesign d J) (f : Freq d → ℝ) (μ : Fin (J + 1) → ℝ)
    (e : Fin (J + 1) → Freq d → ℝ) (β : ℝ) (γ : Fin (J + 1) → ℝ) (γR : ℝ)
    (M : ContModelPaper D f μ e β γ γR)
    {T : Matrix (Fin (J + 1)) (Fin (J + 1)) ℝ} (hT1 : ∀ j, T j j = 1) (hT0 : ∀ i j, i < j → T j i = 0)
    [IsFiniteMeasure (spectralMeasure volume f)]
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Y : Ω' → EuclideanSpace ℝ (Fin (J + 1))}
    (hY : HasLaw Y (multivariateGaussian 0 ((μ 0 ^ 2 * D.kappa) • (contG e γ)⁻¹)) P') :
    TendstoInDistribution
      (fun N ω => Matrix.toEuclideanCLM (𝕜 := ℝ) (sqrtD (D.K N) D.a)
        (WithLp.toLp 2 (Tᵀ *ᵥ D.est (spectralMeasure volume f) N ω) - WithLp.toLp 2 (Tᵀ *ᵥ μ)))
      atTop Y (fun _ => gaussianField (spectralMeasure volume f)) P' :=
  thm_clt_amplitudes D f μ e β γ γR M (M.basisRegular M.basis_C2) hT1 hT0 hY
/-- **Corollary `cor:matern`** from the model hypotheses alone. -/
theorem cor_matern_full2 {D : ContDesign 4 1} {f : Freq 4 → ℝ} {μ : Fin 2 → ℝ} {e : Fin 2 → Freq 4 → ℝ}
    {β : ℝ} {γ : Fin 2 → ℝ} {γR : ℝ} (M : ContModelPaper D f μ e β γ γR)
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
  cor_matern_full M (M.basisRegular M.basis_C2) hγ1 hμ1 hZ
end Microergodic

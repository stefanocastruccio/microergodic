import Mathlib
import Microergodic.Grid.FrequencyShell
import Microergodic.Grid.RegressorExpansion
import Microergodic.Grid.Theorem5aC1C3

/-!
# Theorem `thm:grid`(a) for the paper's model with `diag_rate` and `normGram_tendsto` discharged
(paper: Theorem `thm:grid`(a); Section `app:grid`, "Regressors and remainder" and
"Riemann sums")

`GridAnalyticInputsK` replaces the fields `diag_rate` and `normGram_tendsto` of `GridAnalyticInputsW` by the single
hypothesis `GridJetSmoothing` (smoothing of the cut-off homogeneous terms `p_i` by the grid window, with the exact
aliasing `h^{2β+γ_i}Ψ_i(hk)`; paper: Lemma `lem:alias` for `p_i` and items 1–3 of "Uniform versions").
From it and the model: `expansion_of_smoothing` gives the regressor expansion `GridRegExpansion`
(`a^h_j(k) = |k|^{-γ_j} g_j(hk) + o(|k|^{-γ_j})`, display of "Regressors and remainder"), and then
`diag_rate_of_expansion`, `normGram_tendsto_of_expansion` prove the two Gram fields by Riemann sums
(`GridModelPaper.toAnalyticInputsW`).

-/

open MeasureTheory ProbabilityTheory Filter Matrix GaussianLean
open scoped Real Topology

namespace Microergodic

variable {d J : ℕ}

/-- The remaining analytic inputs: the regressor expansion, the uniform localization, and Step 2. -/
structure GridAnalyticInputsK (D : GridDesign d J) (f : Freq d → ℝ) (μ : Fin (J + 1) → ℝ)
    (e : Fin (J + 1) → Freq d → ℝ) (β : ℝ) (γ : Fin (J + 1) → ℝ) (γR : ℝ) : Prop where
  /-- smoothing of the cut-off jets `p_i` by the grid window (Lemma `lem:alias` + "Uniform versions" 1–3) -/
  jet_smoothing : GridJetSmoothing D e β γ
  loc_rowSum : ∃ ρ, ∀ N, ∀ k ∈ D.K N, locRowSum (D.S f N) (D.w N) (D.K N) k ≤ ρ
  loc_eps_decay : ∃ η₂ : (Fin d → ℤ) → ℝ, Tendsto η₂ cofinite (𝓝 0) ∧ ∀ N, ∀ k ∈ D.K N,
    ∑ l ∈ D.K N, (rSq (D.S f N) (D.w N) k l + pSq (D.S f N) (D.w N) k l) *
      |epsC (D.S f N) (D.w N) (D.B0 N) (μ 0) l| ≤ η₂ k
  step2_symm : ∀ t, Tendsto (fun N => ∑ k ∈ D.K N, ∑ l ∈ D.K N, rSq (D.S f N) (D.w N) k l *
      (uW (D.K N) (D.a N) t k - uW (D.K N) (D.a N) t l) ^ 2) atTop (𝓝 0)
  step2_complete : ∀ t, Tendsto (fun N => ∑ k ∈ D.K N, uW (D.K N) (D.a N) t k ^ 2 *
      |∑ l ∈ D.K N, rSq (D.S f N) (D.w N) k l - kappaChi D.χ D.L|) atTop (𝓝 0)
  step2_conj : ∀ t, Tendsto (fun N => ∑ k ∈ D.K N, ∑ l ∈ D.K N, |uW (D.K N) (D.a N) t k| *
      |uW (D.K N) (D.a N) t l| * pSq (D.S f N) (D.w N) k l) atTop (𝓝 0)

/-- The model and `GridAnalyticInputsK` give `GridAnalyticInputsW` (`diag_rate`, `normGram_tendsto` proved from the
jet smoothing). -/
theorem GridModelPaper.toAnalyticInputsW {D : GridDesign d J} {f : Freq d → ℝ} {μ : Fin (J + 1) → ℝ}
    {e : Fin (J + 1) → Freq d → ℝ} {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR : ℝ}
    (M : GridModelPaper D f μ e β γ γR) (A : GridAnalyticInputsK D f μ e β γ γR) :
    GridAnalyticInputsW D f μ e β γ γR :=
  have X : GridRegExpansion D e β γ := M.expansion_of_smoothing M.gridWindowFacts A.jet_smoothing
  { diag_rate := M.diag_rate_of_expansion M.gridWindowFacts X
    normGram_tendsto := M.normGram_tendsto_of_expansion M.gridWindowFacts X
    loc_rowSum := A.loc_rowSum
    loc_eps_decay := A.loc_eps_decay
    step2_symm := A.step2_symm
    step2_complete := A.step2_complete
    step2_conj := A.step2_conj }

/-- **Theorem `thm:grid`(a) for the paper's model**, with (C1), (C3), `diag_rate` and `normGram_tendsto` proved. -/
theorem thm_grid_a_paper_K (D : GridDesign d J) (f : Freq d → ℝ) (μ : Fin (J + 1) → ℝ)
    (e : Fin (J + 1) → Freq d → ℝ) (β : ℝ) (γ : Fin (J + 1) → ℝ) (γR : ℝ)
    (M : GridModelPaper D f μ e β γ γR) (A : GridAnalyticInputsK D f μ e β γ γR)
    {Ω : ℕ → Type*} {mΩ : ∀ N, MeasurableSpace (Ω N)} {P : (N : ℕ) → Measure (Ω N)}
    [∀ N, IsProbabilityMeasure (P N)]
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    (ξ : (N : ℕ) → Ω N → EuclideanSpace ℝ (Fin (D.n N)))
    (hξ : ∀ N, HasLaw (ξ N) (multivariateGaussian 0 (D.S f N)) (P N))
    {Y : Ω' → EuclideanSpace ℝ (Fin (J + 1))}
    (hY : HasLaw Y (multivariateGaussian 0
      ((μ 0 ^ 2 * kappaChi D.χ D.L) • (gridGc e β γ D.c)⁻¹)) P') :
    (gridGc e β γ D.c).PosDef ∧
    TendstoInDistribution
      (fun N ω => Matrix.toEuclideanCLM (𝕜 := ℝ) (sqrtD (D.K N) (D.a N))
        (WithLp.toLp 2 (D.est N (ξ N ω).ofLp) - WithLp.toLp 2 μ))
      atTop Y P P' :=
  thm_grid_a_paper_W D f μ e β γ γR M (M.toAnalyticInputsW A) ξ hξ hY

end Microergodic

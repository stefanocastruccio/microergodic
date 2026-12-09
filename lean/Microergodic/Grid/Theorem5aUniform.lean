import Mathlib
import Microergodic.Grid.Theorem5aStep2
import Microergodic.Grid.JetSmoothing

/-!
# Theorem `thm:grid`(a): the jet smoothing and the uniform localization are proved
(paper: Section `app:grid`, "Uniform versions of Lemmas `lem:loc`–`lem:locstat`",
"Regressors and remainder")

`thm_grid_a_paper_TC` takes the hypotheses `GridJetSmoothing` and `GridUniformLemmas`. Here
* `GridJetSmoothing` is proved for the model (`GridModelPaper.gridJetSmoothing`, `Microergodic/Grid/JetSmoothing.lean`);
* the fields `loc_r`, `loc_p` of `GridUniformLemmas` are proved (`GridModelPaper.loc_r`, `GridModelPaper.loc_p`,
  `Microergodic/Grid/UniformLocalization.lean`).
The remaining inputs (`GridUniformLemmasTG`) are the local stationarity `locstat` with its limit `ρ²`
(`rho_nonneg`, `rho_summable`, `kappa_eq`) and the gradient bound `reg_grad`.
-/

open MeasureTheory ProbabilityTheory Filter Matrix Finset GaussianLean
open scoped Real Topology

namespace Microergodic

variable {d J : ℕ}

/-- The inputs of `GridUniformLemmas` not proved from the model. -/
structure GridUniformLemmasTG (D : GridDesign d J) (f : Freq d → ℝ) (γ : Fin (J + 1) → ℝ)
    (ρsq : (Fin d → ℤ) → ℝ) : Prop where
  locstat : ∃ M C : ℝ, (d : ℝ) < M ∧ ∀ N, ∀ k ∈ D.K N, ∀ l ∈ D.K N,
    |rSq (D.S f N) (D.w N) k l - ρsq (l - k)| ≤
      C * (1 + ‖latticePt d (2 * π / D.L) (l - k)‖) ^ (-M) * (1 + ‖latticePt d (2 * π / D.L) k‖)⁻¹
  rho_nonneg : ∀ m, 0 ≤ ρsq m
  rho_summable : Summable ρsq
  kappa_eq : ∑' m, ρsq m = kappaChi D.χ D.L
  reg_grad : ∃ C, ∀ N, ∀ k ∈ D.K N, ∀ l ∈ D.K N,
    ‖latticePt d (2 * π / D.L) (k - l)‖ ≤ ‖latticePt d (2 * π / D.L) k‖ / 2 → ∀ j,
    |D.a N k j - D.a N l j| ≤ C * ‖latticePt d (2 * π / D.L) (k - l)‖ *
      (1 + ‖latticePt d (2 * π / D.L) k‖)⁻¹ * ‖freqPt D.L k‖ ^ (-γ j)

/-- `GridUniformLemmas` from the model and the remaining inputs (`loc_r`, `loc_p` proved). -/
theorem GridModelPaper.uniformLemmas {D : GridDesign d J} {f : Freq d → ℝ} {μ : Fin (J + 1) → ℝ}
    {e : Fin (J + 1) → Freq d → ℝ} {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR : ℝ}
    (M : GridModelPaper D f μ e β γ γR) {ρsq : (Fin d → ℤ) → ℝ} (U : GridUniformLemmasTG D f γ ρsq) :
    GridUniformLemmas D f γ ρsq where
  loc_r := M.loc_r
  loc_p := M.loc_p
  locstat := U.locstat
  rho_nonneg := U.rho_nonneg
  rho_summable := U.rho_summable
  kappa_eq := U.kappa_eq
  reg_grad := U.reg_grad

/-- **Theorem `thm:grid`(a) for the paper's model**, with `GridJetSmoothing`, `loc_r` and `loc_p` proved: the
remaining inputs are `GridUniformLemmasTG` (local stationarity and the regressor gradient bound). -/
theorem thm_grid_a_paper_TG (D : GridDesign d J) (f : Freq d → ℝ) (μ : Fin (J + 1) → ℝ)
    (e : Fin (J + 1) → Freq d → ℝ) (β : ℝ) (γ : Fin (J + 1) → ℝ) (γR : ℝ)
    (M : GridModelPaper D f μ e β γ γR)
    {ρsq : (Fin d → ℤ) → ℝ} (U : GridUniformLemmasTG D f γ ρsq)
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
  thm_grid_a_paper_TC D f μ e β γ γR M M.gridJetSmoothing (M.uniformLemmas U) ξ hξ hY

end Microergodic

import Mathlib
import Microergodic.Grid.Theorem5aUniform
import Microergodic.Theorem3.AssumptionC2
import Microergodic.Theorem3.TaperFactor

/-!
# Theorem `thm:grid`(a): the limit `ρ²` of the local stationarity is identified and its sum is `κ_χ`
(paper: definition of `κ_χ`; Section `app:grid`, "Uniform versions of Lemmas
`lem:loc`–`lem:locstat`", "Regressors and remainder")

`GridUniformLemmasTG` (`Microergodic/Grid/Theorem5aUniform.lean`) leaves the limit `ρ²` free and asks `rho_nonneg`, `rho_summable`, `kappa_eq`
for it. Here `ρ²(m) = |ρ_χ(m)|² = |∫χ²e^{-i⟪(2π/L)m,t⟫}|²/(∫χ²)²` (`rhoChiSq`), and these three fields are proved
from the model (`GridModelPaper.rho_facts`, by Parseval on the torus, `Microergodic/Theorem3/TaperFactor.lean`).

The two remaining grid facts are collected in `GridLocGrad`:
* `locstat`: `|r_{kℓ}|² - |ρ_χ(ℓ-k)|²` is `O((1+|ℓ-k|)^{-M}(1+|k|)^{-1})` uniformly in `h` (uniform Lemma `lem:locstat`);
* `reg_grad`: the gradient bound of (C1) on the grid (uniform Lemma `lem:smooth`, via Lemma `lem:alias`).
They are **not** proved here. Their proofs in the paper use the `C²` regularity of the basis (`AssC2`) and of the
remainder `R̃ = f - ∑μ_j b_j` on `{|ω| > 1}` (Assumption `ass:B`, (B2)), recorded in `GridModelPaperC2`, together with
the discrete-taper lemma `lem:disctaper` for `∇χ̂_h` and the aliasing Lemma `lem:alias`, which are not formalized.

`thm_grid_a_TH`: Theorem `thm:grid`(a) for the paper's model with `GridLocGrad` as the only hypothesis.
-/

open MeasureTheory ProbabilityTheory Filter Matrix Finset GaussianLean
open scoped Real Topology

namespace Microergodic

variable {d J : ℕ}

/-- **The paper's model for Theorem `thm:grid`(a) with the `C²` regularity of Assumptions `ass:B`–`ass:C`.** -/
structure GridModelPaperC2 (D : GridDesign d J) (f : Freq d → ℝ) (μ : Fin (J + 1) → ℝ)
    (e : Fin (J + 1) → Freq d → ℝ) (β : ℝ) (γ : Fin (J + 1) → ℝ) (γR : ℝ) : Prop
    extends GridModelPaper D f μ e β γ γR where
  /-- Assumption `ass:C` with `e_i ∈ C²(S^{d-1})` and `b_j ∈ C²` on `{|ω| > 1}` -/
  basis_C2 : AssC2 D.b e β γ γR
  /-- the derivatives of `f` in (B2) exist and are continuous on `{|ω| > 1}` -/
  f_C2 : ContDiffOn ℝ 2 f {ω : Freq d | 1 < ‖ω‖}

/-- The two grid facts not proved from the model, with the limit `ρ² = |ρ_χ|²`. -/
structure GridLocGrad (D : GridDesign d J) (f : Freq d → ℝ) (γ : Fin (J + 1) → ℝ) : Prop where
  locstat : ∃ M C : ℝ, (d : ℝ) < M ∧ ∀ N, ∀ k ∈ D.K N, ∀ l ∈ D.K N,
    |rSq (D.S f N) (D.w N) k l - rhoChiSq D.χ D.L (l - k)| ≤
      C * (1 + ‖latticePt d (2 * π / D.L) (l - k)‖) ^ (-M) * (1 + ‖latticePt d (2 * π / D.L) k‖)⁻¹
  reg_grad : ∃ C, ∀ N, ∀ k ∈ D.K N, ∀ l ∈ D.K N,
    ‖latticePt d (2 * π / D.L) (k - l)‖ ≤ ‖latticePt d (2 * π / D.L) k‖ / 2 → ∀ j,
    |D.a N k j - D.a N l j| ≤ C * ‖latticePt d (2 * π / D.L) (k - l)‖ *
      (1 + ‖latticePt d (2 * π / D.L) k‖)⁻¹ * ‖freqPt D.L k‖ ^ (-γ j)

namespace GridModelPaper

variable {D : GridDesign d J} {f : Freq d → ℝ} {μ : Fin (J + 1) → ℝ} {e : Fin (J + 1) → Freq d → ℝ}
  {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR : ℝ} (M : GridModelPaper D f μ e β γ γR)
include M

/-- **`ρ² ≥ 0`, `∑ρ² < ∞`, `∑ρ² = κ_χ`** for `ρ² = |ρ_χ|²` (Parseval on the torus). -/
theorem rho_facts : (∀ m, 0 ≤ rhoChiSq D.χ D.L m) ∧ Summable (rhoChiSq D.χ D.L) ∧
    ∑' m, rhoChiSq D.χ D.L m = kappaChi D.χ D.L := by
  obtain ⟨a, ha⟩ := M.design.chi_cube
  have hc : Continuous D.χ := M.design.chi_smooth.continuous
  exact ⟨rhoChiSq_nonneg D.χ D.L, rhoChiSq_summable hc M.design.chi_compact M.design.L_pos ha,
    tsum_rhoChiSq hc M.design.chi_compact M.design.L_pos ha⟩

/-- `GridUniformLemmasTG` with `ρ² = |ρ_χ|²` from the model and `GridLocGrad`. -/
theorem uniformLemmasTG (G : GridLocGrad D f γ) : GridUniformLemmasTG D f γ (rhoChiSq D.χ D.L) where
  locstat := G.locstat
  rho_nonneg := M.rho_facts.1
  rho_summable := M.rho_facts.2.1
  kappa_eq := M.rho_facts.2.2
  reg_grad := G.reg_grad

end GridModelPaper

/-- **Theorem `thm:grid`(a) for the paper's model**, with the grid facts `GridLocGrad` (uniform local stationarity
and the regressor gradient bound) as the only hypothesis: `G_c` is positive definite and
`D_N^{1/2}(μ̂^h_N - μ) ⇒ N(0, μ₀² κ_χ G_c⁻¹)`. -/
theorem thm_grid_a_TH (D : GridDesign d J) (f : Freq d → ℝ) (μ : Fin (J + 1) → ℝ)
    (e : Fin (J + 1) → Freq d → ℝ) (β : ℝ) (γ : Fin (J + 1) → ℝ) (γR : ℝ)
    (M : GridModelPaper D f μ e β γ γR) (G : GridLocGrad D f γ)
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
  thm_grid_a_paper_TG D f μ e β γ γR M (M.uniformLemmasTG G) ξ hξ hY

end Microergodic

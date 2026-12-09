import Mathlib
import Microergodic.Grid.OneStep

/-!
# Theorem `thm:grid`(b) with `GridBInputs` reduced to lemma-level hypotheses
(paper: Theorem `thm:grid`(b); Section `app:gridbeta`)

`GridBInputs` (`Grid.Theorem5bModel`) is derived here (`GridModelD.gridBInputs`) from the model `GridModelD` and:
* `GridLambdaFacts` — Lemma `lem:gridlambda` (display and gradient claim) [`Grid.Lambda`; everything else in the field
  `lam` — envelope, diagonal rate, Gram limit `G_{e,c}`, `G_{e,c} ≻ 0` — is proved];
* `GridPilotFacts` — Arcones' inequality for the gridded log-periodogram and the mean of the ratio
  [`Grid.GridPilot`; the bound of Lemma `lem:gridpilot` is proved from them];
* `GridOneStepCoreM` (given the pilot rate) — steps (b)–(d): `gram`, `fluct`, `quad`, `mu0` [`Grid.OneStep`; the
  algebra of step (a), the assembly with step (e), the recentering and measurability are proved];
* measurability of `β' ↦ B^h_j(k; β')` (as in the continuous case, `thm_unknownbeta_complete`).

`thm_grid_b_W`: **Theorem `thm:grid`(b)** under these hypotheses.
-/

open MeasureTheory ProbabilityTheory Filter Matrix GaussianLean Finset
open scoped Real Topology

namespace Microergodic

set_option linter.unusedSectionVars false

variable {d J : ℕ}

/-- **`GridBInputs` from the model and the lemma-level hypotheses.** -/
theorem GridModelD.gridBInputs {D : GridDesign d J} {f : Freq d → ℝ} {μ : Fin (J + 1) → ℝ}
    {bF eF ℓ : ℝ → Fin (J + 1) → Freq d → ℝ} {𝓑 : Set ℝ} {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR : ℝ}
    (M : GridModelD D f μ bF eF ℓ 𝓑 β γ γR) {m η : ℝ} (hm : 0 < m)
    (hw : (d : ℝ) / (8 * β) < η ∧ η < min (1 / 2) (1 - d / (4 * m)))
    (Λ : GridLambdaFacts D bF (eF β 0) (ℓ β 0) β μ) (Fp : GridPilotFacts D f β m η)
    (hB : ∀ N j k, Measurable fun b => D.Bb bF b N j k)
    {Ω : ℕ → Type*} {mΩ : ∀ N, MeasurableSpace (Ω N)} {P : (N : ℕ) → Measure (Ω N)}
    [∀ N, IsProbabilityMeasure (P N)] (ξ : (N : ℕ) → Ω N → EuclideanSpace ℝ (Fin (D.n N)))
    (hξ : ∀ N, HasLaw (ξ N) (multivariateGaussian 0 (D.S f N)) (P N))
    (OS : IsLittleOP P atTop (fun N ω => D.pilotRatio η N (ξ N ω).ofLp - β) (fun N => gridRate d (D.h N)) →
      GridOneStepCoreM D bF (D.pilotRatio η) β μ (gridGe (eF β) β γ (ℓ β 0) D.c) P ξ) :
    GridBInputs D f μ bF eF ℓ β γ m η P ξ := by
  have hd : (0 : ℝ) < d := by exact_mod_cast M.model.d_pos
  have hβ : 0 < β := by have := M.model.two_beta; linarith
  have hη0 : 0 < η := lt_of_le_of_lt (by positivity) hw.1
  have hη1 : η < 1 := lt_of_lt_of_le hw.2 ((min_le_left _ _).trans (by norm_num))
  exact { lam := M.gridExtRegressorCore Λ
          pilot := M.gridPilotBound hm.le hη0 hη1 Fp ξ hξ
          onestep := fun h => M.gridOneStepFacts Λ hB (D.measurable_pilotRatio η) ξ hξ (OS h) }

/-- **Theorem `thm:grid`(b)** (gridded data, unknown smoothness, gridded ratio pilot) for the model `GridModelD`,
with Lemma `lem:gridlambda` (`GridLambdaFacts`), the two hypotheses of Lemma `lem:gridpilot` (`GridPilotFacts`),
the remaining facts of steps (b)–(d) (`GridOneStepCoreM`, given the pilot rate), and measurable
`β' ↦ B^h_j(k; β')`: if `d/(8β) < η < min{1/2, 1 - d/(4m)}`, `m > 0`, then `G_{e,c} ≻ 0` and
`D^{e1/2}_N(μ̂^c_0 - μ_0, μ̂_1 - μ_1, …, μ̂_J - μ_J, β̂ - β) ⇒ N(0, μ₀²κ_χG_{e,c}⁻¹)`. -/
theorem thm_grid_b_W (D : GridDesign d J) (f : Freq d → ℝ) (μ : Fin (J + 1) → ℝ)
    (bF eF ℓ : ℝ → Fin (J + 1) → Freq d → ℝ) (𝓑 : Set ℝ) (β : ℝ) (γ : Fin (J + 1) → ℝ) (γR : ℝ)
    (M : GridModelD D f μ bF eF ℓ 𝓑 β γ γR) {m η : ℝ} (hm : 0 < m)
    (hw : (d : ℝ) / (8 * β) < η ∧ η < min (1 / 2) (1 - d / (4 * m)))
    (Λ : GridLambdaFacts D bF (eF β 0) (ℓ β 0) β μ) (Fp : GridPilotFacts D f β m η)
    (hB : ∀ N j k, Measurable fun b => D.Bb bF b N j k)
    {Ω : ℕ → Type*} {mΩ : ∀ N, MeasurableSpace (Ω N)} {P : (N : ℕ) → Measure (Ω N)}
    [∀ N, IsProbabilityMeasure (P N)]
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    (ξ : (N : ℕ) → Ω N → EuclideanSpace ℝ (Fin (D.n N)))
    (hξ : ∀ N, HasLaw (ξ N) (multivariateGaussian 0 (D.S f N)) (P N))
    (OS : IsLittleOP P atTop (fun N ω => D.pilotRatio η N (ξ N ω).ofLp - β) (fun N => gridRate d (D.h N)) →
      GridOneStepCoreM D bF (D.pilotRatio η) β μ (gridGe (eF β) β γ (ℓ β 0) D.c) P ξ)
    {Y : Ω' → EuclideanSpace ℝ (Fin (J + 2))}
    (hY : HasLaw Y (multivariateGaussian 0
      ((μ 0 ^ 2 * kappaChi D.χ D.L) • (gridGe (eF β) β γ (ℓ β 0) D.c)⁻¹)) P') :
    (gridGe (eF β) β γ (ℓ β 0) D.c).PosDef ∧
    TendstoInDistribution
      (fun N ω => Matrix.toEuclideanCLM (𝕜 := ℝ) (sqrtD (D.K N) (D.aE (D.lamC bF β μ) N))
        (WithLp.toLp 2 (D.errE bF (D.pilotRatio η) β μ N (ξ N ω).ofLp)))
      atTop Y P P' :=
  thm_grid_b D f μ bF eF ℓ 𝓑 β γ γR M hm hw ξ hξ (M.gridBInputs hm hw Λ Fp hB ξ hξ OS) hY

end Microergodic

import Mathlib
import Microergodic.Theorem4.Recentering
import Microergodic.Theorem4.ReducedPilotFacts

/-!
# Theorem `thm:unknownbeta` with `OneStepCoreReduction` reduced to steps (b)–(d)
(paper: proof of Proposition `prop:onestep`)

`OneStepCoreReduction` (the fields `linearization` and `recenter` of `OneStepCore`, given the pilot rate) is derived
here (`OneStepReductionM.toCoreReduction`) under `ContModelD` and `ExtRegressorCoreD` from the smaller hypotheses
`OneStepCoreM`:
* `lin : OneStepLinFacts` (`Theorem4.Linearization`) — `gram` (`Ĝ → G_e` in probability, end of (d)), `fluct` (random regressors
  and `ϱ_k`, (d)), `quad` (quadratic remainders, (c));
* `mu0` — `log N(μ̃_0 - μ_0) = o_P(1)` (the part of (b) used for the recentering).

Proved here: step (a) for the actual estimator (`Theorem4.StepA`: `φ = 𝓗^c(θ̃)⁻¹∑_k∇^c m_k(θ̃){(Z_k - m_k(θ)) + q_k}`), the
normalization by `D^{e1/2}`, the assembly with step (e) (`Theorem4.Linearization`), and the recentering (`Theorem4.Recentering`).
-/

open MeasureTheory ProbabilityTheory Filter Matrix GaussianLean Finset
open scoped Real Topology

namespace Microergodic

set_option linter.unusedSectionVars false

variable {d J : ℕ}

/-- **The remaining facts of steps (b)–(d) of Proposition `prop:onestep`** (given the pilot rate). -/
structure OneStepCoreM (D : ContDesign d J) (f : Freq d → ℝ) [IsFiniteMeasure (spectralMeasure volume f)]
    (bF : ℝ → Fin (J + 1) → Freq d → ℝ) (βt : ℕ → (Freq d → ℝ) → ℝ) (β : ℝ) (μ : Fin (J + 1) → ℝ)
    (Ge : Matrix (Fin (J + 2)) (Fin (J + 2)) ℝ) : Prop where
  /-- steps (c)–(d): `gram`, `fluct`, `quad` -/
  lin : OneStepLinFacts D f bF βt β μ Ge
  /-- step (b) for `μ_0`: `log N(μ̃_0 - μ_0) = o_P(1)` -/
  mu0 : IsLittleOP (fun _ => gaussianField (spectralMeasure volume f)) atTop
    (fun N ω => Real.log (D.R N) * (D.muAt bF (spectralMeasure volume f) (βt N ω) N ω 0 - μ 0)) 1

/-- The pilot rate `β̃ - β = o_P(N^{-d/4}(log N)^{-3/2})` gives `OneStepCoreM`. -/
def OneStepReductionM (D : ContDesign d J) (f : Freq d → ℝ) [IsFiniteMeasure (spectralMeasure volume f)]
    (bF : ℝ → Fin (J + 1) → Freq d → ℝ) (βt : ℕ → (Freq d → ℝ) → ℝ) (β : ℝ) (μ : Fin (J + 1) → ℝ)
    (Ge : Matrix (Fin (J + 2)) (Fin (J + 2)) ℝ) : Prop :=
  IsLittleOP (fun _ => gaussianField (spectralMeasure volume f)) atTop (fun N ω => βt N ω - β)
      (fun N => pilotRate d (D.R N)) →
    OneStepCoreM D f bF βt β μ Ge

/-- **`OneStepCoreReduction` from `OneStepReductionM`** under `ContModelD` and `ExtRegressorCoreD`. -/
theorem OneStepReductionM.toCoreReduction {D : ContDesign d J} {f : Freq d → ℝ} {μ : Fin (J + 1) → ℝ}
    {bF eF ℓ : ℝ → Fin (J + 1) → Freq d → ℝ} {𝓑 : Set ℝ} {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR : ℝ}
    (M : ContModelD D f μ bF eF ℓ 𝓑 β γ γR) {Ge : Matrix (Fin (J + 2)) (Fin (J + 2)) ℝ}
    (X : ExtRegressorCoreD D (D.lamC bF β μ) Ge) [IsFiniteMeasure (spectralMeasure volume f)]
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Y : Ω' → EuclideanSpace ℝ (Fin (J + 2))}
    (hY : HasLaw Y (multivariateGaussian 0 ((μ 0 ^ 2 * D.kappa) • Ge⁻¹)) P')
    {βt : ℕ → (Freq d → ℝ) → ℝ} (OS : OneStepReductionM D f bF βt β μ Ge) :
    OneStepCoreReduction D f bF βt β μ := fun h => by
  have C := OS h
  obtain ⟨hpos, hclt⟩ := thm_clt_ext D f μ (eF β) β γ γR M.model M.assC2 (D.lamC bF β μ) Ge
    (ExtRegressorCore.toFacts (X := ExtRegressorCoreD.toCore (X := X) M) M.model) hY
  have hvO := GaussianLean.TendstoInDistribution.isBigOP_one hclt
  have hlin := C.lin.linearization X.normGram_tendsto hpos hvO
  exact { linearization := hlin
          recenter := recenter_of_linearization M hlin hvO C.mu0 }
/-- **Theorem `thm:unknownbeta`, log-periodogram pilot**, under `ContModelD` with the hypotheses
`ExtRegressorCoreD`, `PilotCoreL`, `OneStepReductionM`. -/
theorem thm_unknownbeta_M (D : ContDesign d J) (f : Freq d → ℝ) (μ : Fin (J + 1) → ℝ)
    (bF eF ℓ : ℝ → Fin (J + 1) → Freq d → ℝ) (𝓑 : Set ℝ) (β : ℝ) (γ : Fin (J + 1) → ℝ) (γR : ℝ)
    (M : ContModelD D f μ bF eF ℓ 𝓑 β γ γR) (hB : ∀ j k, Measurable fun b => D.Bb bF b j k)
    (Ge : Matrix (Fin (J + 2)) (Fin (J + 2)) ℝ) (X : ExtRegressorCoreD D (D.lamC bF β μ) Ge)
    [IsFiniteMeasure (spectralMeasure volume f)] {m : ℝ} (hm0 : 0 ≤ m) (hm : (d : ℝ) / 4 < m)
    (Fp : PilotCoreL D f β m)
    (OS : OneStepReductionM D f bF (D.pilotLP (spectralMeasure volume f)) β μ Ge)
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Y : Ω' → EuclideanSpace ℝ (Fin (J + 2))}
    (hY : HasLaw Y (multivariateGaussian 0 ((μ 0 ^ 2 * D.kappa) • Ge⁻¹)) P') :
    Ge.PosDef ∧
    TendstoInDistribution
      (fun N ω => Matrix.toEuclideanCLM (𝕜 := ℝ) (sqrtD (D.K N) (D.aE (D.lamC bF β μ) N))
        (WithLp.toLp 2 (D.errE bF (spectralMeasure volume f) (D.pilotLP (spectralMeasure volume f)) β μ N ω)))
      atTop Y (fun _ => gaussianField (spectralMeasure volume f)) P' :=
  thm_unknownbeta_D D f μ bF eF ℓ 𝓑 β γ γR M hB Ge X hm0 hm Fp (OneStepReductionM.toCoreReduction (OS := OS) M X hY) hY
/-- **Theorem `thm:unknownbeta`, ratio pilot**, under `ContModelD` with `ExtRegressorCoreD`, `RatioPilotCoreL`,
`OneStepReductionM`. -/
theorem thm_unknownbeta_M_ratio (D : ContDesign d J) (f : Freq d → ℝ) (μ : Fin (J + 1) → ℝ)
    (bF eF ℓ : ℝ → Fin (J + 1) → Freq d → ℝ) (𝓑 : Set ℝ) (β : ℝ) (γ : Fin (J + 1) → ℝ) (γR : ℝ)
    (M : ContModelD D f μ bF eF ℓ 𝓑 β γ γR) (hB : ∀ j k, Measurable fun b => D.Bb bF b j k)
    (Ge : Matrix (Fin (J + 2)) (Fin (J + 2)) ℝ) (X : ExtRegressorCoreD D (D.lamC bF β μ) Ge)
    [IsFiniteMeasure (spectralMeasure volume f)] {m : ℝ} (hm0 : 0 ≤ m) (hm : (d : ℝ) / 4 < m)
    (Fp : RatioPilotCoreL D f β m)
    (OS : OneStepReductionM D f bF (D.pilotRatio (spectralMeasure volume f)) β μ Ge)
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Y : Ω' → EuclideanSpace ℝ (Fin (J + 2))}
    (hY : HasLaw Y (multivariateGaussian 0 ((μ 0 ^ 2 * D.kappa) • Ge⁻¹)) P') :
    Ge.PosDef ∧
    TendstoInDistribution
      (fun N ω => Matrix.toEuclideanCLM (𝕜 := ℝ) (sqrtD (D.K N) (D.aE (D.lamC bF β μ) N))
        (WithLp.toLp 2 (D.errE bF (spectralMeasure volume f) (D.pilotRatio (spectralMeasure volume f)) β μ N ω)))
      atTop Y (fun _ => gaussianField (spectralMeasure volume f)) P' :=
  thm_unknownbeta_D_ratio D f μ bF eF ℓ 𝓑 β γ γR M hB Ge X hm0 hm Fp (OneStepReductionM.toCoreReduction (OS := OS) M X hY) hY
end Microergodic

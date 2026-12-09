import Mathlib
import Microergodic.Theorem4.LogEnvelope
import Microergodic.Theorem4.MaternBetaGe
import Microergodic.Theorem4.PilotDesignFacts
import Microergodic.Theorem4.Measurability

/-!
# Theorem `thm:unknownbeta` and Corollary `cor:materbeta` with the discharged facts
(paper: Theorem `thm:unknownbeta`, Corollary `cor:materbeta`; Proposition `prop:onestep`,
Lemmas `lem:pilot`, `lem:ratiopilot`)

Discharged here (files `Microergodic/Theorem4`):
* `ExtRegressorFacts.mass`, `finite`, `layer` ("No concentration", `Theorem4.LogEnvelope`);
* `PilotFacts.design` and `RatioPilotFacts.card` (`Theorem4.PilotDesignFacts`, with the annulus counts of `GaussianLean/Lattice/Counting`);
* `OneStepFacts.measurable` (`Theorem4.Measurability`; needs `β' ↦ B_j(k; β')` measurable);
* Corollary `cor:materbeta`'s `(G_e)_{1β} = 0` (`Theorem4.MaternBetaGe`).

**What remains named** (each a sentence of the paper's proofs):
* `ExtRegressorCore` (step (e) on `λ_N`): `env`, `grad`, `diag_lower`, `normGram_tendsto`, `posDef`;
* `PilotCore` / `RatioPilotCore` (Lemmas `lem:pilot` / `lem:ratiopilot`): `memLp`, `arcones`, `mean`;
* `OneStepCore`, given the pilot rate (`OneStepCoreReduction`; steps (a)–(d) of `prop:onestep`): `linearization`,
  `recenter`.
-/

open MeasureTheory ProbabilityTheory Filter Matrix GaussianLean Finset
open scoped Real Topology

namespace Microergodic

set_option linter.unusedSectionVars false

variable {d J : ℕ}

/-- **The remaining facts of steps (a)–(d) of Proposition `prop:onestep`** (`OneStepFacts` without `measurable`). -/
structure OneStepCore (D : ContDesign d J) (f : Freq d → ℝ) [IsFiniteMeasure (spectralMeasure volume f)]
    (bF : ℝ → Fin (J + 1) → Freq d → ℝ) (βt : ℕ → (Freq d → ℝ) → ℝ) (β : ℝ) (μ : Fin (J + 1) → ℝ) : Prop where
  /-- "By (a)–(d), `D^{e1/2}φ = D^{e1/2}𝓗^c(θ)⁻¹∑_k ∇^c m_k(θ){(Z⁰_k - EZ⁰_k) + ϱ_k} + o_P(1)`" -/
  linearization : IsLittleOP (fun _ => gaussianField (spectralMeasure volume f)) atTop
    (fun N ω => Matrix.toEuclideanCLM (𝕜 := ℝ) (sqrtD (D.K N) (D.aE (D.lamC bF β μ) N))
      (WithLp.toLp 2 (D.phiC bF (spectralMeasure volume f) βt β μ N ω) -
        (WithLp.toLp 2 (D.estE (spectralMeasure volume f) (D.lamC bF β μ) N ω) -
          WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) μ 0)))) 1
  /-- "By (b) and the rate of `β̂` …, the last term is `o_P(N^{-d/2})`" -/
  recenter : IsLittleOP (fun _ => gaussianField (spectralMeasure volume f)) atTop
    (fun N ω => √(gramDiag (D.K N) D.a 0) * (2 * (D.muHat bF (spectralMeasure volume f) βt N ω 0 -
      D.muAt bF (spectralMeasure volume f) (βt N ω) N ω 0) *
        (D.betaHat bF (spectralMeasure volume f) βt N ω - β) * Real.log (D.R N))) 1

/-- The pilot rate `β̃ - β = o_P(N^{-d/4}(log N)^{-3/2})` gives `OneStepCore`. -/
def OneStepCoreReduction (D : ContDesign d J) (f : Freq d → ℝ) [IsFiniteMeasure (spectralMeasure volume f)]
    (bF : ℝ → Fin (J + 1) → Freq d → ℝ) (βt : ℕ → (Freq d → ℝ) → ℝ) (β : ℝ) (μ : Fin (J + 1) → ℝ) : Prop :=
  IsLittleOP (fun _ => gaussianField (spectralMeasure volume f)) atTop (fun N ω => βt N ω - β)
      (fun N => pilotRate d (D.R N)) →
    OneStepCore D f bF βt β μ

/-- `OneStepReduction` from `OneStepCoreReduction`, measurable basis integrals and a measurable pilot. -/
theorem OneStepCoreReduction.toReduction {D : ContDesign d J} {f : Freq d → ℝ} {μ : Fin (J + 1) → ℝ}
    {e : Fin (J + 1) → Freq d → ℝ} {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR : ℝ} (M : ContModelPaper D f μ e β γ γR)
    [IsFiniteMeasure (spectralMeasure volume f)] {bF : ℝ → Fin (J + 1) → Freq d → ℝ}
    (hB : ∀ j k, Measurable fun b => D.Bb bF b j k) {βt : ℕ → (Freq d → ℝ) → ℝ}
    (hβt : ∀ N, AEMeasurable (βt N) (gaussianField (spectralMeasure volume f)))
    (OS : OneStepCoreReduction D f bF βt β μ) : OneStepReduction D f bF βt β μ := fun h =>
  { linearization := (OS h).linearization
    recenter := (OS h).recenter
    measurable := M.aemeasurable_oneStep bF hB hβt }
/-- **Theorem `thm:unknownbeta`, log-periodogram pilot**, from the model hypotheses (`ContModelPaper`, `AssC2`,
measurable `β' ↦ B_j(k; β')`, `min(γ₁, 2) > d/4`) and the remaining hypotheses `ExtRegressorCore`, `PilotCore`,
`OneStepCoreReduction`. -/
theorem thm_unknownbeta_full (D : ContDesign d J) (f : Freq d → ℝ) (μ : Fin (J + 1) → ℝ)
    (e : Fin (J + 1) → Freq d → ℝ) (β : ℝ) (γ : Fin (J + 1) → ℝ) (γR : ℝ)
    (M : ContModelPaper D f μ e β γ γR) (H : AssC2 D.b e β γ γR)
    (bF : ℝ → Fin (J + 1) → Freq d → ℝ) (hB : ∀ j k, Measurable fun b => D.Bb bF b j k)
    (Ge : Matrix (Fin (J + 2)) (Fin (J + 2)) ℝ) (X : ExtRegressorCore D (D.lamC bF β μ) Ge)
    [IsFiniteMeasure (spectralMeasure volume f)] {m : ℝ} (hm0 : 0 ≤ m) (hm : (d : ℝ) / 4 < m)
    (Fp : PilotCore D f β m)
    (OS : OneStepCoreReduction D f bF (D.pilotLP (spectralMeasure volume f)) β μ)
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Y : Ω' → EuclideanSpace ℝ (Fin (J + 2))}
    (hY : HasLaw Y (multivariateGaussian 0 ((μ 0 ^ 2 * D.kappa) • Ge⁻¹)) P') :
    Ge.PosDef ∧
    TendstoInDistribution
      (fun N ω => Matrix.toEuclideanCLM (𝕜 := ℝ) (sqrtD (D.K N) (D.aE (D.lamC bF β μ) N))
        (WithLp.toLp 2 (D.errE bF (spectralMeasure volume f) (D.pilotLP (spectralMeasure volume f)) β μ N ω)))
      atTop Y (fun _ => gaussianField (spectralMeasure volume f)) P' :=
  thm_unknownbeta_logPgram D f μ e β γ γR M H bF Ge (ExtRegressorCore.toFacts (X := X) M) hm0 hm (PilotCore.toFacts (Fp := Fp) M)
    (OneStepCoreReduction.toReduction (OS := OS) M hB M.aemeasurable_pilotLP) hY
/-- **Theorem `thm:unknownbeta`, ratio pilot**, from the model hypotheses and `ExtRegressorCore`, `RatioPilotCore`,
`OneStepCoreReduction`. -/
theorem thm_unknownbeta_full_ratio (D : ContDesign d J) (f : Freq d → ℝ) (μ : Fin (J + 1) → ℝ)
    (e : Fin (J + 1) → Freq d → ℝ) (β : ℝ) (γ : Fin (J + 1) → ℝ) (γR : ℝ)
    (M : ContModelPaper D f μ e β γ γR) (H : AssC2 D.b e β γ γR)
    (bF : ℝ → Fin (J + 1) → Freq d → ℝ) (hB : ∀ j k, Measurable fun b => D.Bb bF b j k)
    (Ge : Matrix (Fin (J + 2)) (Fin (J + 2)) ℝ) (X : ExtRegressorCore D (D.lamC bF β μ) Ge)
    [IsFiniteMeasure (spectralMeasure volume f)] {m : ℝ} (hm0 : 0 ≤ m) (hm : (d : ℝ) / 4 < m)
    (Fp : RatioPilotCore D f β m)
    (OS : OneStepCoreReduction D f bF (D.pilotRatio (spectralMeasure volume f)) β μ)
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Y : Ω' → EuclideanSpace ℝ (Fin (J + 2))}
    (hY : HasLaw Y (multivariateGaussian 0 ((μ 0 ^ 2 * D.kappa) • Ge⁻¹)) P') :
    Ge.PosDef ∧
    TendstoInDistribution
      (fun N ω => Matrix.toEuclideanCLM (𝕜 := ℝ) (sqrtD (D.K N) (D.aE (D.lamC bF β μ) N))
        (WithLp.toLp 2 (D.errE bF (spectralMeasure volume f) (D.pilotRatio (spectralMeasure volume f)) β μ N ω)))
      atTop Y (fun _ => gaussianField (spectralMeasure volume f)) P' :=
  thm_unknownbeta_ratio D f μ e β γ γR M H bF Ge (ExtRegressorCore.toFacts (X := X) M) hm0 hm (RatioPilotCore.toFacts (Fp := Fp) M)
    (OneStepCoreReduction.toReduction (OS := OS) M hB M.aemeasurable_pilotRatio) hY
/-- **Corollary `cor:materbeta`** without the hypothesis `(G_e)_{1β} = 0` (proved, `Ge_one_last_eq_zero`), and with
the discharged design and measurability facts. -/
theorem cor_materbeta_full {D : ContDesign 4 1} {f : Freq 4 → ℝ} {μ : Fin 2 → ℝ} {e : Fin 2 → Freq 4 → ℝ}
    {β : ℝ} {γ : Fin 2 → ℝ} {γR : ℝ} (M : ContModelPaper D f μ e β γ γR) (H : AssC2 D.b e β γ γR)
    (bF : ℝ → Fin 2 → Freq 4 → ℝ) (hB : ∀ j k, Measurable fun b => D.Bb bF b j k)
    (Ge : Matrix (Fin 3) (Fin 3) ℝ) (X : ExtRegressorCore D (D.lamC bF β μ) Ge)
    [IsFiniteMeasure (spectralMeasure volume f)] (Fp : PilotCore D f β 2)
    (OS : OneStepCoreReduction D f bF (D.pilotLP (spectralMeasure volume f)) β μ)
    (hγ1 : γ 1 = 2) {αb2 α2 : ℝ} (hμ1 : μ 1 = -μ 0 * β * (α2 - αb2))
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : Ω' → ℝ} (hZ : HasLaw Z (gaussianReal 0 (D.kappa / β ^ 2).toNNReal) P') :
    TendstoInDistribution
      (fun N ω => √(gramDiag (D.K N) D.a 1) *
        (αb2 - D.muHat bF (spectralMeasure volume f) (D.pilotLP (spectralMeasure volume f)) N ω 1 /
          (D.betaHat bF (spectralMeasure volume f) (D.pilotLP (spectralMeasure volume f)) N ω *
            D.muHat bF (spectralMeasure volume f) (D.pilotLP (spectralMeasure volume f)) N ω 0) - α2))
      atTop Z (fun _ => gaussianField (spectralMeasure volume f)) P' := by
  have S := M.smoothingFacts (M.gradFact (M.basisRegular H))
  have XF := X.toFacts M
  exact cor_materbeta M H bF Ge XF (M.Ge_one_last_eq_zero S hγ1 XF) (Fp.toFacts M)
    (OS.toReduction M hB M.aemeasurable_pilotLP) hγ1 hμ1 hZ

end Microergodic

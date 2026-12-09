import Mathlib
import Microergodic.Theorem4.AssumptionD
import Microergodic.Theorem4.PilotMean
import Microergodic.Theorem4.Envelope

/-!
# Theorem `thm:unknownbeta` under Assumption `ass:D`, with an explicit compatible basis, and reduced pilot facts
(paper: Assumption `ass:D`, Theorem `thm:unknownbeta`, Corollary `cor:materbeta`; Lemmas `lem:pilot`, `lem:ratiopilot`, Proposition `prop:onestep`)

Compared with `thm_unknownbeta_full` (`Theorem4.DischargedFacts`):
* the model is `ContModelD` — Assumptions `ass:A`–`ass:C` at the true `β`, **Assumption `ass:D`** for the basis family
  `bF` (`AssD`, `Theorem4.AssumptionD`), and the **compatibility** `b_j(·; β) = b_j` of the family with the model basis; the
  hypothesis `AssC2` is derived (`ContModelD.assC2`);
* in `PilotCore` / `RatioPilotCore`, `memLp` is proved (`ContModelPaper.memLp_logX`, `Theorem4.LogPeriodogramL2`), and `mean` is
  reduced to the deterministic expansion of `log v_k` (`LogVarExpansion`, `LogVarRatio`): the probabilistic part
  `E log|X_k|² = log v_k + c_E + O(|k|^{-M})` is proved (`Theorem4.LogMean`, `Theorem4.PilotMean`).

* in `ExtRegressorCore`, `env` (`|λ^c_N| ≤ C(1 + |log(|k|/R_N)|)`) and `diag_lower` (`D^e_{N,ββ} ≥ cR_N^d`) are
  proved from Assumption `ass:D` (`ContModelD.env`, `ContModelD.diag_lower`, `Theorem4.Envelope`: `∂_βB_j = v_{∂_βb_j}` and
  the commutator estimate give `λ^c_N(k) = 2μ_0 log(R_N/|k|) + O(1)`).

**What remains named:**
* `ExtRegressorCoreD` (step (e) on `λ_N`): `grad`, `normGram_tendsto`, `posDef`;
* `PilotCoreL` / `RatioPilotCoreL`: `arcones` (Arcones' covariance inequality) and `logVar` (the deterministic
  expansion of `log v_k`, Lemma `lem:smooth` with rates on the jet terms);
* `OneStepCoreReduction` (steps (a)–(d) of `prop:onestep`): `linearization`, `recenter`.
-/

open MeasureTheory ProbabilityTheory Filter Matrix GaussianLean Finset
open scoped Real Topology

namespace Microergodic

set_option linter.unusedSectionVars false

variable {d J : ℕ}

/-- **The remaining facts of step (e) on `λ_N`** (`env`, `diag_lower` are `ContModelD.env`,
`ContModelD.diag_lower`). -/
structure ExtRegressorCoreD (D : ContDesign d J) (lam : ℕ → (Fin d → ℤ) → ℝ)
    (Ge : Matrix (Fin (J + 2)) (Fin (J + 2)) ℝ) : Prop where
  grad : ∃ C, ∀ N, ∀ k ∈ D.K N, ∀ l ∈ D.K N,
    ‖latticePt d (2 * π / D.L) (k - l)‖ ≤ ‖latticePt d (2 * π / D.L) k‖ / 2 →
    |lam N k - lam N l| ≤ C * ‖latticePt d (2 * π / D.L) (k - l)‖ * (1 + ‖latticePt d (2 * π / D.L) k‖)⁻¹
  normGram_tendsto : Tendsto (fun N => normGram (D.K N) (D.aE lam N)) atTop (𝓝 Ge)
  posDef : Ge.PosDef

theorem ExtRegressorCoreD.toCore {D : ContDesign d J} {f : Freq d → ℝ} {μ : Fin (J + 1) → ℝ}
    {bF eF ℓ : ℝ → Fin (J + 1) → Freq d → ℝ} {𝓑 : Set ℝ} {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR : ℝ}
    (M : ContModelD D f μ bF eF ℓ 𝓑 β γ γR) {Ge : Matrix (Fin (J + 2)) (Fin (J + 2)) ℝ}
    (X : ExtRegressorCoreD D (D.lamC bF β μ) Ge) : ExtRegressorCore D (D.lamC bF β μ) Ge where
  env := M.env
  grad := X.grad
  diag_lower := M.diag_lower
  normGram_tendsto := X.normGram_tendsto
  posDef := X.posDef
/-- Arcones' inequality: `|Cov(log|X_k|², log|X_ℓ|²)| ≤ C(|r_{kℓ}| + |p_{kℓ}|)²`. -/
def ArconesBound (D : ContDesign d J) (f : Freq d → ℝ) [IsFiniteMeasure (spectralMeasure volume f)] : Prop :=
  ∃ C, ∀ N, ∀ k ∈ D.K N, ∀ l ∈ D.K N,
    |cov[D.logX (spectralMeasure volume f) k, D.logX (spectralMeasure volume f) l;
      gaussianField (spectralMeasure volume f)]| ≤
      C * (Real.sqrt (rSq (D.S (spectralMeasure volume f) N) (D.w N) k l) +
        Real.sqrt (pSq (D.S (spectralMeasure volume f) N) (D.w N) k l)) ^ 2

/-- **The remaining facts of Lemma `lem:pilot`** (`memLp` and the probabilistic part of `mean` are proved). -/
structure PilotCoreL (D : ContDesign d J) (f : Freq d → ℝ) (β m : ℝ)
    [IsFiniteMeasure (spectralMeasure volume f)] : Prop where
  arcones : ArconesBound D f
  logVar : LogVarExpansion D f β m

/-- **The remaining facts of Lemma `lem:ratiopilot`**. -/
structure RatioPilotCoreL (D : ContDesign d J) (f : Freq d → ℝ) (β m : ℝ)
    [IsFiniteMeasure (spectralMeasure volume f)] : Prop where
  arcones : ArconesBound D f
  logVar : LogVarRatio D f β m

theorem PilotCoreL.toCore {D : ContDesign d J} {f : Freq d → ℝ} {μ : Fin (J + 1) → ℝ}
    {e : Fin (J + 1) → Freq d → ℝ} {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR : ℝ} (M : ContModelPaper D f μ e β γ γR)
    [IsFiniteMeasure (spectralMeasure volume f)] {m : ℝ} (hm0 : 0 ≤ m) (P : PilotCoreL D f β m) :
    PilotCore D f β m where
  memLp := M.memLp_logX
  arcones := P.arcones
  mean := M.pilot_mean hm0 P.logVar
theorem RatioPilotCoreL.toCore {D : ContDesign d J} {f : Freq d → ℝ} {μ : Fin (J + 1) → ℝ}
    {e : Fin (J + 1) → Freq d → ℝ} {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR : ℝ} (M : ContModelPaper D f μ e β γ γR)
    [IsFiniteMeasure (spectralMeasure volume f)] {m : ℝ} (hm0 : 0 ≤ m) (P : RatioPilotCoreL D f β m) :
    RatioPilotCore D f β m where
  memLp := M.memLp_logX
  arcones := P.arcones
  mean := M.ratio_mean hm0 P.logVar
/-- **Theorem `thm:unknownbeta`, log-periodogram pilot**, under Assumptions `ass:A`–`ass:D` with a compatible
basis family (`ContModelD`), measurable `β' ↦ B_j(k; β')`, `min(γ₁, 2) > d/4`, and the remaining hypotheses
`ExtRegressorCoreD`, `PilotCoreL`, `OneStepCoreReduction`. -/
theorem thm_unknownbeta_D (D : ContDesign d J) (f : Freq d → ℝ) (μ : Fin (J + 1) → ℝ)
    (bF eF ℓ : ℝ → Fin (J + 1) → Freq d → ℝ) (𝓑 : Set ℝ) (β : ℝ) (γ : Fin (J + 1) → ℝ) (γR : ℝ)
    (M : ContModelD D f μ bF eF ℓ 𝓑 β γ γR) (hB : ∀ j k, Measurable fun b => D.Bb bF b j k)
    (Ge : Matrix (Fin (J + 2)) (Fin (J + 2)) ℝ) (X : ExtRegressorCoreD D (D.lamC bF β μ) Ge)
    [IsFiniteMeasure (spectralMeasure volume f)] {m : ℝ} (hm0 : 0 ≤ m) (hm : (d : ℝ) / 4 < m)
    (Fp : PilotCoreL D f β m)
    (OS : OneStepCoreReduction D f bF (D.pilotLP (spectralMeasure volume f)) β μ)
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Y : Ω' → EuclideanSpace ℝ (Fin (J + 2))}
    (hY : HasLaw Y (multivariateGaussian 0 ((μ 0 ^ 2 * D.kappa) • Ge⁻¹)) P') :
    Ge.PosDef ∧
    TendstoInDistribution
      (fun N ω => Matrix.toEuclideanCLM (𝕜 := ℝ) (sqrtD (D.K N) (D.aE (D.lamC bF β μ) N))
        (WithLp.toLp 2 (D.errE bF (spectralMeasure volume f) (D.pilotLP (spectralMeasure volume f)) β μ N ω)))
      atTop Y (fun _ => gaussianField (spectralMeasure volume f)) P' :=
  thm_unknownbeta_full D f μ (eF β) β γ γR M.model M.assC2 bF hB Ge (ExtRegressorCoreD.toCore (X := X) M) hm0 hm
    (PilotCoreL.toCore (P := Fp) M.model hm0) OS hY
/-- **Theorem `thm:unknownbeta`, ratio pilot**, under `ContModelD` and `ExtRegressorCoreD`, `RatioPilotCoreL`,
`OneStepCoreReduction`. -/
theorem thm_unknownbeta_D_ratio (D : ContDesign d J) (f : Freq d → ℝ) (μ : Fin (J + 1) → ℝ)
    (bF eF ℓ : ℝ → Fin (J + 1) → Freq d → ℝ) (𝓑 : Set ℝ) (β : ℝ) (γ : Fin (J + 1) → ℝ) (γR : ℝ)
    (M : ContModelD D f μ bF eF ℓ 𝓑 β γ γR) (hB : ∀ j k, Measurable fun b => D.Bb bF b j k)
    (Ge : Matrix (Fin (J + 2)) (Fin (J + 2)) ℝ) (X : ExtRegressorCoreD D (D.lamC bF β μ) Ge)
    [IsFiniteMeasure (spectralMeasure volume f)] {m : ℝ} (hm0 : 0 ≤ m) (hm : (d : ℝ) / 4 < m)
    (Fp : RatioPilotCoreL D f β m)
    (OS : OneStepCoreReduction D f bF (D.pilotRatio (spectralMeasure volume f)) β μ)
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Y : Ω' → EuclideanSpace ℝ (Fin (J + 2))}
    (hY : HasLaw Y (multivariateGaussian 0 ((μ 0 ^ 2 * D.kappa) • Ge⁻¹)) P') :
    Ge.PosDef ∧
    TendstoInDistribution
      (fun N ω => Matrix.toEuclideanCLM (𝕜 := ℝ) (sqrtD (D.K N) (D.aE (D.lamC bF β μ) N))
        (WithLp.toLp 2 (D.errE bF (spectralMeasure volume f) (D.pilotRatio (spectralMeasure volume f)) β μ N ω)))
      atTop Y (fun _ => gaussianField (spectralMeasure volume f)) P' :=
  thm_unknownbeta_full_ratio D f μ (eF β) β γ γR M.model M.assC2 bF hB Ge (ExtRegressorCoreD.toCore (X := X) M) hm0 hm
    (RatioPilotCoreL.toCore (P := Fp) M.model hm0) OS hY
/-- **Corollary `cor:materbeta`** under `ContModelD` (with `PilotCoreL`). -/
theorem cor_materbeta_D {D : ContDesign 4 1} {f : Freq 4 → ℝ} {μ : Fin 2 → ℝ}
    {bF eF ℓ : ℝ → Fin 2 → Freq 4 → ℝ} {𝓑 : Set ℝ} {β : ℝ} {γ : Fin 2 → ℝ} {γR : ℝ}
    (M : ContModelD D f μ bF eF ℓ 𝓑 β γ γR) (hB : ∀ j k, Measurable fun b => D.Bb bF b j k)
    (Ge : Matrix (Fin 3) (Fin 3) ℝ) (X : ExtRegressorCoreD D (D.lamC bF β μ) Ge)
    [IsFiniteMeasure (spectralMeasure volume f)] (Fp : PilotCoreL D f β 2)
    (OS : OneStepCoreReduction D f bF (D.pilotLP (spectralMeasure volume f)) β μ)
    (hγ1 : γ 1 = 2) {αb2 α2 : ℝ} (hμ1 : μ 1 = -μ 0 * β * (α2 - αb2))
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : Ω' → ℝ} (hZ : HasLaw Z (gaussianReal 0 (D.kappa / β ^ 2).toNNReal) P') :
    TendstoInDistribution
      (fun N ω => √(gramDiag (D.K N) D.a 1) *
        (αb2 - D.muHat bF (spectralMeasure volume f) (D.pilotLP (spectralMeasure volume f)) N ω 1 /
          (D.betaHat bF (spectralMeasure volume f) (D.pilotLP (spectralMeasure volume f)) N ω *
            D.muHat bF (spectralMeasure volume f) (D.pilotLP (spectralMeasure volume f)) N ω 0) - α2))
      atTop Z (fun _ => gaussianField (spectralMeasure volume f)) P' :=
  cor_materbeta_full M.model M.assC2 bF hB Ge (X.toCore M) (Fp.toCore M.model (by norm_num)) OS hγ1 hμ1 hZ

end Microergodic

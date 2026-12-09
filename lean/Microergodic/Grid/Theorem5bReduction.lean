import Mathlib
import Microergodic.Grid.Theorem5bCLT
import Microergodic.Theorem4.OneStepReduction
import GaussianLean.Asymptotics.GridPilotRate

/-!
# Theorem `thm:grid`(b): the gridded one-step estimator, the gridded ratio pilot, and the reduction
(paper: Theorem `thm:grid`(b); Section `app:gridbeta`: Lemma `lem:gridpilot` and
"Proof of Theorem 5(b)")

**The estimator on the grid** (`GridDesign.oneStep`). For a basis family `β' ↦ b_j(·; β')` (`bF`) the gridded bases
are `B^h_j(k; β') = gridB (b_j(·; β'))` (the quadratic form of `X^h_k` under `b_j(·; β')`, `GridDesign.Bb`); with a
pilot `β̃` (a function of the data), `μ̃` is the gridded estimator at `β̃` (`GridDesign.muAt`) and
`θ̂ = θ̃ + 𝓗(θ̃)⁻¹∑_k ∇m_k(θ̃){Z_k - m_k(θ̃)}`, exactly as in Section `sec:unknownbeta` with the gridded
coefficients and bases. The reported error is `(μ̂^c_0 - μ_0, μ̂_1 - μ_1, …, β̂ - β)`, `μ̂^c_0 = μ̂_0 - 2μ̂_0(β̂ - β)log N`,
`N = R_N = cπ/h_N` (`GridDesign.errE`). The exact centered `β`-regressor at the truth is
`λ^h_N(k) = ∑_j μ_j ∂_βB^h_j(k;β)/B^h_0(k;β) + 2μ_0 log N` (`GridDesign.lamC`).

**The gridded ratio pilot** (`GridDesign.pilotRatio`): `M = ⌊h^{-(1-η)}⌋`,
`𝓡''_M = {k ∈ Λ⁺ : M/4 < |k| ≤ M/2}` (with `|k| ≥ K₀`, which holds for `h` small),
`β̃ = -(2log2)⁻¹(#𝓡''_M)⁻¹∑ log(|X^h_{2k}|²/|X^h_k|²)`.

**Proved here:**
* `grid_prop_onestep`: the conclusion of Theorem `thm:grid`(b) from the model hypotheses of part (a)
  (`GridModelPaperC2`), the step-(e) facts `GridExtRegressorCore` on `λ^h_N` (`Grid.Theorem5bCLT`), the hypotheses
  `GridOneStepFacts` of steps (a)–(d), and the pilot condition `β̃ - β = o_P(h^{d/4}{log(1/h)}^{-3/2})`;
* `gridPilot_condition_of_bound`: the last claim of Lemma `lem:gridpilot`: the bound
  `β̃ - β = O_P(M^{-d/2}) + O(M^{-min(γ₁,2)}) + O((hM)^{2β})` gives the pilot condition whenever
  `d/(8β) < η < min{1/2, 1 - d/(4min(γ₁,2))}`;
* `thm_grid_b_ratio_reduction`: Theorem `thm:grid`(b) with the gridded ratio pilot, given its bound.

`gridPilot_condition_of_bound` is general and lives in `GaussianLean/Asymptotics/GridPilotRate.lean`.
-/

open MeasureTheory ProbabilityTheory Filter Matrix GaussianLean Finset Asymptotics
open scoped Real Topology

namespace Microergodic

set_option linter.unusedSectionVars false

variable {d J : ℕ}

namespace GridDesign

variable (D : GridDesign d J) (bF : ℝ → Fin (J + 1) → Freq d → ℝ)

/-- The gridded bases `B^h_j(k; β')`. -/
noncomputable def Bb (β' : ℝ) (N : ℕ) (j : Fin (J + 1)) (k : Fin d → ℤ) : ℝ :=
  gridB (bF β' j) D.χ (D.h N) (D.t N) (freqPt D.L k)

/-- `a^h_j(k; β') = B^h_j(k; β')/B^h_0(k; β')`. -/
noncomputable def ab (β' : ℝ) (N : ℕ) (k : Fin d → ℤ) (j : Fin (J + 1)) : ℝ :=
  D.Bb bF β' N j k / D.Bb bF β' N 0 k

/-- `∂_β B^h_j(k; β')`. -/
noncomputable def dBb (β' : ℝ) (N : ℕ) (j : Fin (J + 1)) (k : Fin d → ℤ) : ℝ :=
  deriv (fun b => D.Bb bF b N j k) β'

/-- The gridded estimator computed with the basis at `β'`. -/
noncomputable def muAt (β' : ℝ) (N : ℕ) (y : Fin (D.n N) → ℝ) : Fin (J + 1) → ℝ :=
  lsPgram (D.K N) (D.w N) (D.ab bF β' N) (D.Bb bF β' N 0) y

/-- `∇m_k(μ', β')`: `(a^h(k; β'), ∑_j μ'_j ∂_βB^h_j(k; β')/B^h_0(k; β'))`. -/
noncomputable def gradM (β' : ℝ) (N : ℕ) (μ' : Fin (J + 1) → ℝ) (k : Fin d → ℤ) : Fin (J + 2) → ℝ :=
  Fin.snoc (α := fun _ => ℝ) (D.ab bF β' N k) (∑ j, μ' j * D.dBb bF β' N j k / D.Bb bF β' N 0 k)

/-- **The gridded one-step estimator** `θ̂ = θ̃ + 𝓗(θ̃)⁻¹∑_k ∇m_k(θ̃){Z_k - m_k(θ̃)}`, `Z_k = |X^h_k|²/B^h_0(k; β̃)`. -/
noncomputable def oneStep (βt : (N : ℕ) → (Fin (D.n N) → ℝ) → ℝ) (N : ℕ) (y : Fin (D.n N) → ℝ) :
    Fin (J + 2) → ℝ :=
  Fin.snoc (α := fun _ => ℝ) (D.muAt bF (βt N y) N y) (βt N y) +
    (gramOn (D.K N) fun k => D.gradM bF (βt N y) N (D.muAt bF (βt N y) N y) k)⁻¹ *ᵥ
      ∑ k ∈ D.K N, (Complex.normSq (coefVal (D.w N k) y) / D.Bb bF (βt N y) N 0 k -
        D.ab bF (βt N y) N k ⬝ᵥ D.muAt bF (βt N y) N y) • D.gradM bF (βt N y) N (D.muAt bF (βt N y) N y) k

/-- The exact centered `β`-regressor at the truth, `λ^h_N(k) = ∑_j μ_j∂_βB^h_j(k;β)/B^h_0(k;β) + 2μ_0 log N`. -/
noncomputable def lamC (β : ℝ) (μ : Fin (J + 1) → ℝ) (N : ℕ) (k : Fin d → ℤ) : ℝ :=
  ∑ j, μ j * D.dBb bF β N j k / D.Bb bF β N 0 k + 2 * μ 0 * Real.log (D.R N)

variable (βt : (N : ℕ) → (Fin (D.n N) → ℝ) → ℝ) (β : ℝ) (μ : Fin (J + 1) → ℝ)

/-- `μ̂_j`. -/
noncomputable def muHat (N : ℕ) (y : Fin (D.n N) → ℝ) (j : Fin (J + 1)) : ℝ := D.oneStep bF βt N y j.castSucc

/-- `β̂`. -/
noncomputable def betaHat (N : ℕ) (y : Fin (D.n N) → ℝ) : ℝ := D.oneStep bF βt N y (Fin.last _)

/-- The centered error `φ = (μ̂_0 - μ_0 - 2μ̃_0 log N(β̂ - β), μ̂_1 - μ_1, …, β̂ - β)`. -/
noncomputable def phiC (N : ℕ) (y : Fin (D.n N) → ℝ) : Fin (J + 2) → ℝ :=
  Fin.snoc (α := fun _ => ℝ) (fun j => if j = 0 then
      D.muHat bF βt N y 0 - μ 0 - 2 * D.muAt bF (βt N y) N y 0 * Real.log (D.R N) * (D.betaHat bF βt N y - β)
    else D.muHat bF βt N y j - μ j) (D.betaHat bF βt N y - β)

/-- `μ̂^c_0 = μ̂_0 - 2μ̂_0(β̂ - β) log N`. -/
noncomputable def muHatC (N : ℕ) (y : Fin (D.n N) → ℝ) : ℝ :=
  D.muHat bF βt N y 0 - 2 * D.muHat bF βt N y 0 * (D.betaHat bF βt N y - β) * Real.log (D.R N)

/-- The reported error vector `(μ̂^c_0 - μ_0, μ̂_1 - μ_1, …, μ̂_J - μ_J, β̂ - β)`. -/
noncomputable def errE (N : ℕ) (y : Fin (D.n N) → ℝ) : Fin (J + 2) → ℝ :=
  Fin.snoc (α := fun _ => ℝ) (fun j => if j = 0 then D.muHatC bF βt β N y - μ 0
    else D.muHat bF βt N y j - μ j) (D.betaHat bF βt N y - β)

/-! ### The gridded ratio pilot -/

/-- `M = ⌊h^{-(1-η)}⌋`. -/
noncomputable def Mη (η : ℝ) (N : ℕ) : ℕ := ⌊D.h N ^ (-(1 - η))⌋₊

/-- `𝓡''_M = {k ∈ Λ⁺ : K₀ ≤ |k|, M/4 < |k| ≤ M/2}`. -/
noncomputable def ratioSet (η : ℝ) (N : ℕ) : Finset (Fin d → ℤ) := by
  classical exact (freqSet d D.L D.K₀ ((D.Mη η N : ℝ) / 2)).filter fun k => (D.Mη η N : ℝ) / 4 < ‖freqPt D.L k‖

/-- `log|X^h_k|²`. -/
noncomputable def logX (N : ℕ) (k : Fin d → ℤ) (y : Fin (D.n N) → ℝ) : ℝ :=
  Real.log (Complex.normSq (coefVal (D.w N k) y))

/-- **The gridded ratio pilot** of Lemma `lem:gridpilot`,
`β̃ = -(2log2)⁻¹(#𝓡''_M)⁻¹∑_{k ∈ 𝓡''_M}(log|X^h_{2k}|² - log|X^h_k|²)`. -/
noncomputable def pilotRatio (η : ℝ) (N : ℕ) (y : Fin (D.n N) → ℝ) : ℝ :=
  -(2 * Real.log 2)⁻¹ * (((D.ratioSet η N).card : ℝ)⁻¹ *
    ∑ k ∈ D.ratioSet η N, (D.logX N (k + k) y - D.logX N k y))

end GridDesign

/-- **Hypotheses of steps (a)–(d) of the proof of Theorem `thm:grid`(b)** (the gridded version of
`OneStepFacts`): for data `ξ_N`, the linearization of the one-step estimator around the oracle estimator of step (e),
the re-centering term, and measurability. -/
structure GridOneStepFacts (D : GridDesign d J) (bF : ℝ → Fin (J + 1) → Freq d → ℝ)
    (βt : (N : ℕ) → (Fin (D.n N) → ℝ) → ℝ) (β : ℝ) (μ : Fin (J + 1) → ℝ)
    {Ω : ℕ → Type*} {mΩ : ∀ N, MeasurableSpace (Ω N)} (P : (N : ℕ) → Measure (Ω N))
    (ξ : (N : ℕ) → Ω N → EuclideanSpace ℝ (Fin (D.n N))) : Prop where
  /-- "By (a)–(d), `D^{e1/2}φ = D^{e1/2}(μ̂^e_N - (μ, 0)) + o_P(1)`" -/
  linearization : IsLittleOP P atTop
    (fun N ω => Matrix.toEuclideanCLM (𝕜 := ℝ) (sqrtD (D.K N) (D.aE (D.lamC bF β μ) N))
      (WithLp.toLp 2 (D.phiC bF βt β μ N (ξ N ω).ofLp) -
        (WithLp.toLp 2 (D.estE (D.lamC bF β μ) N (ξ N ω).ofLp) -
          WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) μ 0)))) 1
  /-- "the last term is `o_P(N^{-d/2})`" (the term `2(μ̂_0 - μ̃_0)(β̂ - β) log N`) -/
  recenter : IsLittleOP P atTop
    (fun N ω => √(gramDiag (D.K N) (D.a N) 0) * (2 * (D.muHat bF βt N (ξ N ω).ofLp 0 -
      D.muAt bF (βt N (ξ N ω).ofLp) N (ξ N ω).ofLp 0) * (D.betaHat bF βt N (ξ N ω).ofLp - β) *
        Real.log (D.R N))) 1
  /-- the one-step estimator is a random variable -/
  measurable : ∀ N, AEMeasurable (fun ω => WithLp.toLp 2 (D.oneStep bF βt N (ξ N ω).ofLp) :
    Ω N → EuclideanSpace ℝ (Fin (J + 2))) (P N)

lemma GridOneStepFacts.measurable' {D : GridDesign d J} {bF : ℝ → Fin (J + 1) → Freq d → ℝ}
    {βt : (N : ℕ) → (Fin (D.n N) → ℝ) → ℝ} {β : ℝ} {μ : Fin (J + 1) → ℝ}
    {Ω : ℕ → Type*} {mΩ : ∀ N, MeasurableSpace (Ω N)} {P : (N : ℕ) → Measure (Ω N)}
    {ξ : (N : ℕ) → Ω N → EuclideanSpace ℝ (Fin (D.n N))}
    (F : GridOneStepFacts D bF βt β μ P ξ) (lam : ℕ → (Fin d → ℤ) → ℝ) (N : ℕ) :
    AEMeasurable (fun ω => Matrix.toEuclideanCLM (𝕜 := ℝ) (sqrtD (D.K N) (D.aE lam N))
      (WithLp.toLp 2 (D.errE bF βt β μ N (ξ N ω).ofLp))) (P N) := by
  refine (Matrix.toEuclideanCLM (𝕜 := ℝ) (sqrtD (D.K N) (D.aE lam N))).continuous.measurable.comp_aemeasurable ?_
  refine ((continuous_errE_of β μ (Real.log (D.R N))).measurable.comp_aemeasurable (F.measurable N)).congr
    (Eventually.of_forall fun ω => ?_)
  simp only [Function.comp_apply, GridDesign.errE, GridDesign.muHatC, GridDesign.muHat, GridDesign.betaHat]

lemma GridDesign.gramDiag_aE_zero (D : GridDesign d J) (lam : ℕ → (Fin d → ℤ) → ℝ) (N : ℕ) :
    gramDiag (D.K N) (D.aE lam N) 0 = gramDiag (D.K N) (D.a N) 0 := by
  simp only [gramDiag, GridDesign.aE]
  refine Finset.sum_congr rfl fun k _ => ?_
  have : (0 : Fin (J + 2)) = (0 : Fin (J + 1)).castSucc := rfl
  rw [this, Fin.snoc_castSucc]

lemma GridDesign.errE_sub_phiC (D : GridDesign d J) (bF : ℝ → Fin (J + 1) → Freq d → ℝ)
    (βt : (N : ℕ) → (Fin (D.n N) → ℝ) → ℝ) (β : ℝ) (μ : Fin (J + 1) → ℝ) (N : ℕ) (y : Fin (D.n N) → ℝ) :
    D.errE bF βt β μ N y - D.phiC bF βt β μ N y = Pi.single 0
      (-(2 * (D.muHat bF βt N y 0 - D.muAt bF (βt N y) N y 0) * (D.betaHat bF βt N y - β) *
        Real.log (D.R N))) := by
  funext j
  induction j using Fin.lastCases with
  | last =>
    simp only [GridDesign.errE, GridDesign.phiC, Pi.sub_apply, Fin.snoc_last, sub_self]
    rw [Pi.single_apply, ite_eq_right_iff.2 (fun h => absurd h Fin.last_pos.ne')]
  | cast i =>
    simp only [GridDesign.errE, GridDesign.phiC, Pi.sub_apply, Fin.snoc_castSucc]
    by_cases hi : i = 0
    · subst hi
      have : (0 : Fin (J + 1)).castSucc = (0 : Fin (J + 2)) := rfl
      simp only [ite_true, this, Pi.single_eq_same, GridDesign.muHatC]
      ring
    · have : i.castSucc ≠ (0 : Fin (J + 2)) := fun h => hi (by
        rw [show (0 : Fin (J + 2)) = (0 : Fin (J + 1)).castSucc from rfl] at h; exact Fin.castSucc_injective _ h)
      simp only [hi, ite_false, sub_self, Pi.single_apply, this]

/-- **Theorem `thm:grid`(b), as a reduction**: under the model hypotheses of Theorem `thm:grid`(a)
(`GridModelPaperC2`), the step-(e) facts `GridExtRegressorCore` on `λ^h_N`, and the facts `GridOneStepFacts` of
steps (a)–(d), `G_e ≻ 0` and `D^{e1/2}_N(μ̂^c_0 - μ_0, μ̂_1 - μ_1, …, β̂ - β) ⇒ N(0, μ₀²κ_χG_e⁻¹)`. -/
theorem grid_prop_onestep (D : GridDesign d J) (f : Freq d → ℝ) (μ : Fin (J + 1) → ℝ)
    (e : Fin (J + 1) → Freq d → ℝ) (β : ℝ) (γ : Fin (J + 1) → ℝ) (γR : ℝ)
    (M : GridModelPaperC2 D f μ e β γ γR)
    (bF : ℝ → Fin (J + 1) → Freq d → ℝ) (Ge : Matrix (Fin (J + 2)) (Fin (J + 2)) ℝ)
    (X : GridExtRegressorCore D (D.lamC bF β μ) Ge) (βt : (N : ℕ) → (Fin (D.n N) → ℝ) → ℝ)
    {Ω : ℕ → Type*} {mΩ : ∀ N, MeasurableSpace (Ω N)} {P : (N : ℕ) → Measure (Ω N)}
    [∀ N, IsProbabilityMeasure (P N)]
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    (ξ : (N : ℕ) → Ω N → EuclideanSpace ℝ (Fin (D.n N)))
    (hξ : ∀ N, HasLaw (ξ N) (multivariateGaussian 0 (D.S f N)) (P N))
    (F : GridOneStepFacts D bF βt β μ P ξ)
    {Y : Ω' → EuclideanSpace ℝ (Fin (J + 2))}
    (hY : HasLaw Y (multivariateGaussian 0 ((μ 0 ^ 2 * kappaChi D.χ D.L) • Ge⁻¹)) P') :
    Ge.PosDef ∧
    TendstoInDistribution
      (fun N ω => Matrix.toEuclideanCLM (𝕜 := ℝ) (sqrtD (D.K N) (D.aE (D.lamC bF β μ) N))
        (WithLp.toLp 2 (D.errE bF βt β μ N (ξ N ω).ofLp)))
      atTop Y P P' := by
  obtain ⟨hpos, horacle⟩ := thm_grid_clt_ext D f μ e β γ γR M (D.lamC bF β μ) Ge X ξ hξ hY
  refine ⟨hpos, ?_⟩
  set T : ℕ → EuclideanSpace ℝ (Fin (J + 2)) →L[ℝ] EuclideanSpace ℝ (Fin (J + 2)) := fun N =>
    Matrix.toEuclideanCLM (𝕜 := ℝ) (sqrtD (D.K N) (D.aE (D.lamC bF β μ) N))
  have hcorr : IsLittleOP P atTop (fun N ω => T N (WithLp.toLp 2
      (D.errE bF βt β μ N (ξ N ω).ofLp - D.phiC bF βt β μ N (ξ N ω).ofLp))) 1 := by
    refine F.recenter.congr_norm (Eventually.of_forall fun N ω => ?_)
    simp only [T, GridDesign.errE_sub_phiC, Matrix.toEuclideanCLM_toLp, sqrtD, diagonal_mulVec_single,
      GridDesign.gramDiag_aE_zero, Real.norm_eq_abs, mul_neg]
    rw [show ∀ x : ℝ, (WithLp.toLp 2 (Pi.single (0 : Fin (J + 2)) x) : EuclideanSpace ℝ (Fin (J + 2))) =
      PiLp.single 2 0 x from fun x => rfl, PiLp.norm_single, Real.norm_eq_abs, abs_neg]
  refine tendstoInDistribution_of_isLittleOP_sub horacle ?_ (F.measurable' _)
  refine (hcorr.add F.linearization).congr_norm (Eventually.of_forall fun N ω => ?_)
  congr 1
  simp only [T, WithLp.toLp_sub, map_sub]
  abel

/-- **The bound of Lemma `lem:gridpilot`** for a pilot `β̃` (as a hypothesis): `β̃ - β = U_N + V_N`,
`U_N = O_P(M^{-d/2})`, `|V_N| ≤ C(M^{-m} + (hM)^{2β})`, `M = ⌊h^{-(1-η)}⌋`. -/
def GridPilotBound (D : GridDesign d J) (βt : (N : ℕ) → (Fin (D.n N) → ℝ) → ℝ) (β m η : ℝ)
    {Ω : ℕ → Type*} {mΩ : ∀ N, MeasurableSpace (Ω N)} (P : (N : ℕ) → Measure (Ω N))
    (ξ : (N : ℕ) → Ω N → EuclideanSpace ℝ (Fin (D.n N))) : Prop :=
  ∃ (U : ∀ N, Ω N → ℝ) (V : ℕ → ℝ), (∀ N ω, βt N (ξ N ω).ofLp - β = U N ω + V N) ∧
    IsBigOP P atTop U (fun N => ((D.Mη η N : ℕ) : ℝ) ^ (-((d : ℝ) / 2))) ∧
    ∃ C, ∀ᶠ N in atTop, |V N| ≤ C * ((((D.Mη η N : ℕ) : ℝ) ^ (-m)) + (D.h N * ((D.Mη η N : ℕ) : ℝ)) ^ (2 * β))

/-- **Theorem `thm:grid`(b) with a pilot satisfying the bound of Lemma `lem:gridpilot`**, `η` in the window:
the pilot condition holds, and the conclusion of `grid_prop_onestep` follows from the hypotheses of
steps (a)–(e) as formulated for a pilot with that rate. -/
theorem thm_grid_b_reduction (D : GridDesign d J) (f : Freq d → ℝ) (μ : Fin (J + 1) → ℝ)
    (e : Fin (J + 1) → Freq d → ℝ) (β : ℝ) (γ : Fin (J + 1) → ℝ) (γR : ℝ)
    (M : GridModelPaperC2 D f μ e β γ γR)
    (bF : ℝ → Fin (J + 1) → Freq d → ℝ) (Ge : Matrix (Fin (J + 2)) (Fin (J + 2)) ℝ)
    (X : GridExtRegressorCore D (D.lamC bF β μ) Ge) (βt : (N : ℕ) → (Fin (D.n N) → ℝ) → ℝ)
    {m η : ℝ} (hm : 0 < m) (hw : (d : ℝ) / (8 * β) < η ∧ η < min (1 / 2) (1 - d / (4 * m)))
    {Ω : ℕ → Type*} {mΩ : ∀ N, MeasurableSpace (Ω N)} {P : (N : ℕ) → Measure (Ω N)}
    [∀ N, IsProbabilityMeasure (P N)]
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    (ξ : (N : ℕ) → Ω N → EuclideanSpace ℝ (Fin (D.n N)))
    (hξ : ∀ N, HasLaw (ξ N) (multivariateGaussian 0 (D.S f N)) (P N))
    (Hp : GridPilotBound D βt β m η P ξ)
    (OS : IsLittleOP P atTop (fun N ω => βt N (ξ N ω).ofLp - β) (fun N => gridRate d (D.h N)) →
      GridOneStepFacts D bF βt β μ P ξ)
    {Y : Ω' → EuclideanSpace ℝ (Fin (J + 2))}
    (hY : HasLaw Y (multivariateGaussian 0 ((μ 0 ^ 2 * kappaChi D.χ D.L) • Ge⁻¹)) P') :
    Ge.PosDef ∧
    TendstoInDistribution
      (fun N ω => Matrix.toEuclideanCLM (𝕜 := ℝ) (sqrtD (D.K N) (D.aE (D.lamC bF β μ) N))
        (WithLp.toLp 2 (D.errE bF βt β μ N (ξ N ω).ofLp)))
      atTop Y P P' := by
  obtain ⟨U, V, hEUV, hU, hV⟩ := Hp
  have hd : (0 : ℝ) < d := by exact_mod_cast M.d_pos
  have hβ : 0 < β := by have := M.two_beta; linarith
  have hpil := gridPilot_condition_of_bound (P := P) M.design.h_pos M.design.h_tendsto hd hβ hm hw
    (E := fun N ω => βt N (ξ N ω).ofLp - β) hEUV hU hV
  exact grid_prop_onestep D f μ e β γ γR M bF Ge X βt ξ hξ (OS hpil) hY

end Microergodic

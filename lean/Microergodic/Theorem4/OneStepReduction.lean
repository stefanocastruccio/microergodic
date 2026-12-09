import Mathlib
import Microergodic.Theorem4.ExtendedCLT
import Microergodic.Theorem4.Pilots
import GaussianLean.Asymptotics.Slutsky

/-!
# Theorem `thm:unknownbeta` and Proposition `prop:onestep` (unknown smoothness, continuous observation)
(paper: Section `sec:unknownbeta`, Assumption `ass:D`, Theorem `thm:unknownbeta`;
"The estimator", Proposition `prop:onestep` and its proof (a)–(e))

**The estimator** (`ContDesign.oneStep`). For a basis family `β' ↦ b_j(·; β')` (`bF`, with `b_j = b_j(·; β)` at the
true `β`) and a pilot `β̃`, let `μ̃` be the estimator of Section `sec:estimator` at `β̃` (`ContDesign.muAt`),
`θ̃ = (μ̃, β̃)` and `θ̂ = θ̃ + 𝓗(θ̃)⁻¹∑_k ∇m_k(θ̃){Z_k - m_k(θ̃)}` with `m_k(θ') = ∑_j μ'_j B_j(k; β')/B_0(k; β̃)`,
`Z_k = |X_k|²/B_0(k; β̃)`, `𝓗 = ∑_k ∇m_k∇m_kᵀ`, `∂_β B_j` the derivative in `β` (`ContDesign.gradM`).

**Theorem** (`prop_onestep`, `thm_unknownbeta`): with `μ̂^c_0 = μ̂_0 - 2μ̂_0(β̂ - β) log R_N`,
`D^{e 1/2}_N (μ̂^c_0 - μ_0, μ̂_1 - μ_1, …, μ̂_J - μ_J, β̂ - β) ⇒ N(0, μ₀²κ_χ G_e⁻¹)`, `G_e ≻ 0`;
`thm_unknownbeta_logPgram` and `thm_unknownbeta_ratio`: the same with the pilots of Lemmas `lem:pilot` and
`lem:ratiopilot`, when `min(γ₁, 2) > d/4`.

**Proved:** step (e) (`thm_clt_ext`, from Theorem `thm:clt`'s model hypotheses and `ExtRegressorFacts`); the algebra of
(a) (`Theorem4.OneStepAlgebra`); the passage from `φ` to the reported coordinates (Slutsky, `recenter_identity`); the pilot rates
(`Theorem4.Pilots`, with `Common.PilotExponents`).

**Hypotheses (`OneStepFacts`)**, given the pilot rate (`OneStepReduction`):
* `linearization`: "By (a)–(d), `D^{e1/2}_Nφ = D^{e1/2}_N𝓗^c(θ)⁻¹∑_k∇^c m_k(θ){(Z⁰_k - EZ⁰_k) + ϱ_k} + o_P(1)`"
  (steps (a)–(d): exact expansion, size of the pilot error (b), quadratic remainders (c), random regressors (d));
  the right side is the oracle estimator `μ̂^e_N - (μ, 0)` of step (e);
* `recenter`: "By (b) and the rate of `β̂` …, the last term is `o_P(N^{-d/2})`" (the term
  `2(μ̂_0 - μ̃_0)(β̂ - β) log N`);
* `measurable`: the reported coordinates are random variables (implicit in the paper).

Here `D^e_N` is the diagonal of the Gram matrix of `(a_0, …, a_J, λ^c)` with `λ^c(k) = ∑_j μ_j∂_βB_j(k;β)/B_0(k;β)
+ 2μ_0 log R_N` the exact centered `β`-regressor at the truth (`ContDesign.lamC`, step (e)); the paper's `λ_N` differs
from it by `O(|k|^{-δ_*} log|k|)`.
-/

open MeasureTheory ProbabilityTheory Filter Matrix GaussianLean Finset
open scoped Real Topology

namespace Microergodic

set_option linter.unusedSectionVars false

variable {d J : ℕ}

namespace ContDesign

variable (D : ContDesign d J) (bF : ℝ → Fin (J + 1) → Freq d → ℝ)

/-- `B_j(k; β') = ∫ b_j(ω; β')|χ̂(ω - k)|² dω`. -/
noncomputable def Bb (β' : ℝ) (j : Fin (J + 1)) (k : Fin d → ℤ) : ℝ := locVar (bF β' j) D.A (freqPt D.L k)

/-- `a_j(k; β') = B_j(k; β')/B_0(k; β')`. -/
noncomputable def ab (β' : ℝ) (k : Fin d → ℤ) (j : Fin (J + 1)) : ℝ := D.Bb bF β' j k / D.Bb bF β' 0 k

/-- `∂_β B_j(k; β')`. -/
noncomputable def dBb (β' : ℝ) (j : Fin (J + 1)) (k : Fin d → ℤ) : ℝ := deriv (fun b => D.Bb bF b j k) β'

/-- The estimator of Section `sec:estimator` computed with the basis at `β'`. -/
noncomputable def muAt (μs : Measure (Freq d)) [IsFiniteMeasure μs] (β' : ℝ) (N : ℕ) (ω : Freq d → ℝ) :
    Fin (J + 1) → ℝ :=
  (gramOn (D.K N) (D.ab bF β'))⁻¹ *ᵥ ∑ k ∈ D.K N, (‖D.X μs k ω‖ ^ 2 / D.Bb bF β' 0 k) • D.ab bF β' k

/-- `∇m_k(μ', β')` with denominator `B_0(k; β')`: `(a(k; β'), ∑_j μ'_j ∂_βB_j(k; β')/B_0(k; β'))`. -/
noncomputable def gradM (β' : ℝ) (μ' : Fin (J + 1) → ℝ) (k : Fin d → ℤ) : Fin (J + 2) → ℝ :=
  Fin.snoc (α := fun _ => ℝ) (D.ab bF β' k) (∑ j, μ' j * D.dBb bF β' j k / D.Bb bF β' 0 k)

/-- **The one-step estimator** `θ̂ = θ̃ + 𝓗(θ̃)⁻¹∑_k ∇m_k(θ̃){Z_k - m_k(θ̃)}` (`θ̂ = (μ̂, β̂)`, last coordinate `β̂`). -/
noncomputable def oneStep (μs : Measure (Freq d)) [IsFiniteMeasure μs] (βt : ℕ → (Freq d → ℝ) → ℝ) (N : ℕ)
    (ω : Freq d → ℝ) : Fin (J + 2) → ℝ :=
  Fin.snoc (α := fun _ => ℝ) (D.muAt bF μs (βt N ω) N ω) (βt N ω) +
    (gramOn (D.K N) fun k => D.gradM bF (βt N ω) (D.muAt bF μs (βt N ω) N ω) k)⁻¹ *ᵥ
      ∑ k ∈ D.K N, (‖D.X μs k ω‖ ^ 2 / D.Bb bF (βt N ω) 0 k -
        D.ab bF (βt N ω) k ⬝ᵥ D.muAt bF μs (βt N ω) N ω) • D.gradM bF (βt N ω) (D.muAt bF μs (βt N ω) N ω) k

/-- The exact centered `β`-regressor at the truth, `λ^c(k) = ∑_j μ_j ∂_βB_j(k;β)/B_0(k;β) + 2μ_0 log R_N`
(step (e): `∇^c m_k(θ) = (a_0(k), …, a_J(k), λ(k) + 2μ_0 log N)`). -/
noncomputable def lamC (β : ℝ) (μ : Fin (J + 1) → ℝ) (N : ℕ) (k : Fin d → ℤ) : ℝ :=
  ∑ j, μ j * D.dBb bF β j k / D.Bb bF β 0 k + 2 * μ 0 * Real.log (D.R N)

variable (μs : Measure (Freq d)) [IsFiniteMeasure μs] (βt : ℕ → (Freq d → ℝ) → ℝ) (β : ℝ)
  (μ : Fin (J + 1) → ℝ)

/-- `μ̂_j` and `β̂`. -/
noncomputable def muHat (N : ℕ) (ω : Freq d → ℝ) (j : Fin (J + 1)) : ℝ := D.oneStep bF μs βt N ω j.castSucc

noncomputable def betaHat (N : ℕ) (ω : Freq d → ℝ) : ℝ := D.oneStep bF μs βt N ω (Fin.last _)

/-- The centered error `φ = (μ̂_0 - μ_0 - 2μ̃_0 log N(β̂ - β), μ̂_1 - μ_1, …, β̂ - β)` (`θ̂ - θ = 𝖰ᵀφ`). -/
noncomputable def phiC (N : ℕ) (ω : Freq d → ℝ) : Fin (J + 2) → ℝ :=
  Fin.snoc (α := fun _ => ℝ) (fun j => if j = 0 then
      D.muHat bF μs βt N ω 0 - μ 0 - 2 * D.muAt bF μs (βt N ω) N ω 0 * Real.log (D.R N) *
        (D.betaHat bF μs βt N ω - β)
    else D.muHat bF μs βt N ω j - μ j) (D.betaHat bF μs βt N ω - β)

/-- The re-centered leading coefficient `μ̂^c_0 = μ̂_0 - 2μ̂_0(β̂ - β) log N`. -/
noncomputable def muHatC (N : ℕ) (ω : Freq d → ℝ) : ℝ :=
  D.muHat bF μs βt N ω 0 - 2 * D.muHat bF μs βt N ω 0 * (D.betaHat bF μs βt N ω - β) * Real.log (D.R N)

/-- The reported error vector `(μ̂^c_0 - μ_0, μ̂_1 - μ_1, …, μ̂_J - μ_J, β̂ - β)` of Theorem `thm:unknownbeta`. -/
noncomputable def errE (N : ℕ) (ω : Freq d → ℝ) : Fin (J + 2) → ℝ :=
  Fin.snoc (α := fun _ => ℝ) (fun j => if j = 0 then D.muHatC bF μs βt β N ω - μ 0
    else D.muHat bF μs βt N ω j - μ j) (D.betaHat bF μs βt N ω - β)

end ContDesign

/-- **Hypotheses of the proof of Proposition `prop:onestep`**, steps (a)–(d) (see the module docstring). -/
structure OneStepFacts (D : ContDesign d J) (f : Freq d → ℝ) [IsFiniteMeasure (spectralMeasure volume f)]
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
  /-- the one-step estimator is a random variable (implicit in the paper) -/
  measurable : ∀ N, AEMeasurable (fun ω => WithLp.toLp 2 (D.oneStep bF (spectralMeasure volume f) βt N ω) :
    (Freq d → ℝ) → EuclideanSpace ℝ (Fin (J + 2))) (gaussianField (spectralMeasure volume f))

/-- The reported error vector is a continuous function of `θ̂`. -/
lemma continuous_errE_of (β : ℝ) (μ : Fin (J + 1) → ℝ) (lR : ℝ) :
    Continuous fun x : EuclideanSpace ℝ (Fin (J + 2)) => (WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ)
      (fun j : Fin (J + 1) => if j = 0 then x (0 : Fin (J + 1)).castSucc -
        2 * x (0 : Fin (J + 1)).castSucc * (x (Fin.last _) - β) * lR - μ 0
        else x j.castSucc - μ j) (x (Fin.last _) - β)) : EuclideanSpace ℝ (Fin (J + 2))) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  induction i using Fin.lastCases with
  | last => simp only [Fin.snoc_last]; fun_prop
  | cast j =>
    simp only [Fin.snoc_castSucc]
    split_ifs <;> fun_prop

lemma OneStepFacts.measurable' {D : ContDesign d J} {f : Freq d → ℝ} [IsFiniteMeasure (spectralMeasure volume f)]
    {bF : ℝ → Fin (J + 1) → Freq d → ℝ} {βt : ℕ → (Freq d → ℝ) → ℝ} {β : ℝ} {μ : Fin (J + 1) → ℝ}
    (F : OneStepFacts D f bF βt β μ) (lam : ℕ → (Fin d → ℤ) → ℝ) (N : ℕ) :
    AEMeasurable (fun ω => Matrix.toEuclideanCLM (𝕜 := ℝ) (sqrtD (D.K N) (D.aE lam N))
      (WithLp.toLp 2 (D.errE bF (spectralMeasure volume f) βt β μ N ω))) (gaussianField (spectralMeasure volume f)) := by
  refine (Matrix.toEuclideanCLM (𝕜 := ℝ) (sqrtD (D.K N) (D.aE lam N))).continuous.measurable.comp_aemeasurable ?_
  refine ((continuous_errE_of β μ (Real.log (D.R N))).measurable.comp_aemeasurable (F.measurable N)).congr
    (Eventually.of_forall fun ω => ?_)
  simp only [Function.comp_apply, ContDesign.errE, ContDesign.muHatC, ContDesign.muHat, ContDesign.betaHat]

/-- **Proposition `prop:onestep`, steps (a)–(d), as a named implication**: the pilot rate
`β̃ - β = o_P(N^{-d/4}(log N)^{-3/2})` gives `OneStepFacts`. -/
def OneStepReduction (D : ContDesign d J) (f : Freq d → ℝ) [IsFiniteMeasure (spectralMeasure volume f)]
    (bF : ℝ → Fin (J + 1) → Freq d → ℝ) (βt : ℕ → (Freq d → ℝ) → ℝ) (β : ℝ) (μ : Fin (J + 1) → ℝ) : Prop :=
  IsLittleOP (fun _ => gaussianField (spectralMeasure volume f)) atTop (fun N ω => βt N ω - β)
      (fun N => pilotRate d (D.R N)) →
    OneStepFacts D f bF βt β μ

lemma sqrtD_aE_zero (D : ContDesign d J) (lam : ℕ → (Fin d → ℤ) → ℝ) (N : ℕ) :
    gramDiag (D.K N) (D.aE lam N) 0 = gramDiag (D.K N) D.a 0 := by
  simp only [gramDiag, ContDesign.aE]
  refine Finset.sum_congr rfl fun k _ => ?_
  have : (0 : Fin (J + 2)) = (0 : Fin (J + 1)).castSucc := rfl
  rw [this, Fin.snoc_castSucc]

/-- `errE - φ = -2(μ̂_0 - μ̃_0)(β̂ - β) log N · e_0` (`recenter_identity`). -/
lemma errE_sub_phiC (D : ContDesign d J) (bF : ℝ → Fin (J + 1) → Freq d → ℝ) (μs : Measure (Freq d))
    [IsFiniteMeasure μs] (βt : ℕ → (Freq d → ℝ) → ℝ) (β : ℝ) (μ : Fin (J + 1) → ℝ) (N : ℕ) (ω : Freq d → ℝ) :
    D.errE bF μs βt β μ N ω - D.phiC bF μs βt β μ N ω = Pi.single 0
      (-(2 * (D.muHat bF μs βt N ω 0 - D.muAt bF μs (βt N ω) N ω 0) * (D.betaHat bF μs βt N ω - β) *
        Real.log (D.R N))) := by
  funext j
  induction j using Fin.lastCases with
  | last =>
    simp only [ContDesign.errE, ContDesign.phiC, Pi.sub_apply, Fin.snoc_last, sub_self]
    rw [Pi.single_apply, ite_eq_right_iff.2 (fun h => absurd h Fin.last_pos.ne')]
  | cast i =>
    simp only [ContDesign.errE, ContDesign.phiC, Pi.sub_apply, Fin.snoc_castSucc]
    by_cases hi : i = 0
    · subst hi
      have : (0 : Fin (J + 1)).castSucc = (0 : Fin (J + 2)) := rfl
      simp only [ite_true, this, Pi.single_eq_same, ContDesign.muHatC]
      ring
    · have : i.castSucc ≠ (0 : Fin (J + 2)) := fun h => hi (by
        rw [show (0 : Fin (J + 2)) = (0 : Fin (J + 1)).castSucc from rfl] at h; exact Fin.castSucc_injective _ h)
      simp only [hi, ite_false, sub_self, Pi.single_apply, this]

/-- **Proposition `prop:onestep`**: under the hypotheses of Theorem `thm:clt` (`ContModelPaper`, `AssC2`) with the
basis at the true `β` (`D.b = bF β`), the hypotheses `ExtRegressorFacts` of step (e) and `OneStepReduction` of steps
(a)–(d), and a pilot with `β̃ - β = o_P(N^{-d/4}(log N)^{-3/2})`, the conclusion of Theorem `thm:unknownbeta` holds:
`G_e ≻ 0` and `D^{e1/2}_N(μ̂^c_0 - μ_0, μ̂_1 - μ_1, …, β̂ - β) ⇒ N(0, μ₀²κ_χG_e⁻¹)`. -/
theorem prop_onestep (D : ContDesign d J) (f : Freq d → ℝ) (μ : Fin (J + 1) → ℝ)
    (e : Fin (J + 1) → Freq d → ℝ) (β : ℝ) (γ : Fin (J + 1) → ℝ) (γR : ℝ)
    (M : ContModelPaper D f μ e β γ γR) (H : AssC2 D.b e β γ γR)
    (bF : ℝ → Fin (J + 1) → Freq d → ℝ) (Ge : Matrix (Fin (J + 2)) (Fin (J + 2)) ℝ)
    (X : ExtRegressorFacts D (D.lamC bF β μ) Ge)
    [IsFiniteMeasure (spectralMeasure volume f)] (βt : ℕ → (Freq d → ℝ) → ℝ)
    (OS : OneStepReduction D f bF βt β μ)
    (hpilot : IsLittleOP (fun _ => gaussianField (spectralMeasure volume f)) atTop (fun N ω => βt N ω - β)
      (fun N => pilotRate d (D.R N)))
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Y : Ω' → EuclideanSpace ℝ (Fin (J + 2))}
    (hY : HasLaw Y (multivariateGaussian 0 ((μ 0 ^ 2 * D.kappa) • Ge⁻¹)) P') :
    Ge.PosDef ∧
    TendstoInDistribution
      (fun N ω => Matrix.toEuclideanCLM (𝕜 := ℝ) (sqrtD (D.K N) (D.aE (D.lamC bF β μ) N))
        (WithLp.toLp 2 (D.errE bF (spectralMeasure volume f) βt β μ N ω)))
      atTop Y (fun _ => gaussianField (spectralMeasure volume f)) P' := by
  obtain ⟨hpos, horacle⟩ := thm_clt_ext D f μ e β γ γR M H (D.lamC bF β μ) Ge X hY
  have F := OS hpilot
  refine ⟨hpos, ?_⟩
  set P := gaussianField (spectralMeasure volume f)
  set T : ℕ → EuclideanSpace ℝ (Fin (J + 2)) →L[ℝ] EuclideanSpace ℝ (Fin (J + 2)) := fun N =>
    Matrix.toEuclideanCLM (𝕜 := ℝ) (sqrtD (D.K N) (D.aE (D.lamC bF β μ) N))
  have hcorr : IsLittleOP (fun _ => P) atTop (fun N ω => T N (WithLp.toLp 2
      (D.errE bF (spectralMeasure volume f) βt β μ N ω - D.phiC bF (spectralMeasure volume f) βt β μ N ω))) 1 := by
    refine F.recenter.congr_norm (Eventually.of_forall fun N ω => ?_)
    simp only [T, errE_sub_phiC, Matrix.toEuclideanCLM_toLp, sqrtD, diagonal_mulVec_single,
      sqrtD_aE_zero, Real.norm_eq_abs, mul_neg]
    rw [show ∀ x : ℝ, (WithLp.toLp 2 (Pi.single (0 : Fin (J + 2)) x) : EuclideanSpace ℝ (Fin (J + 2))) =
      PiLp.single 2 0 x from fun x => rfl, PiLp.norm_single, Real.norm_eq_abs, abs_neg]
  refine tendstoInDistribution_of_isLittleOP_sub horacle ?_ (F.measurable' _)
  refine (hcorr.add F.linearization).congr_norm (Eventually.of_forall fun N ω => ?_)
  congr 1
  simp only [T, WithLp.toLp_sub, map_sub]
  abel
/-- **Theorem `thm:unknownbeta`, log-periodogram pilot** (isotropic case, Lemma `lem:pilot`): if
`m = min(γ₁, 2) > d/4` (`γ₁` read as `γ_{J+1}` when `J = 0`; Matérn: `d < 8`), the one-step estimator from the
log-periodogram pilot satisfies `D^{e1/2}_N(μ̂^c_0 - μ_0, μ̂_1 - μ_1, …, β̂ - β) ⇒ N(0, μ₀²κ_χG_e⁻¹)`. -/
theorem thm_unknownbeta_logPgram (D : ContDesign d J) (f : Freq d → ℝ) (μ : Fin (J + 1) → ℝ)
    (e : Fin (J + 1) → Freq d → ℝ) (β : ℝ) (γ : Fin (J + 1) → ℝ) (γR : ℝ)
    (M : ContModelPaper D f μ e β γ γR) (H : AssC2 D.b e β γ γR)
    (bF : ℝ → Fin (J + 1) → Freq d → ℝ) (Ge : Matrix (Fin (J + 2)) (Fin (J + 2)) ℝ)
    (X : ExtRegressorFacts D (D.lamC bF β μ) Ge)
    [IsFiniteMeasure (spectralMeasure volume f)] {m : ℝ} (hm0 : 0 ≤ m) (hm : (d : ℝ) / 4 < m)
    (Fp : PilotFacts D f β m)
    (OS : OneStepReduction D f bF (D.pilotLP (spectralMeasure volume f)) β μ)
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Y : Ω' → EuclideanSpace ℝ (Fin (J + 2))}
    (hY : HasLaw Y (multivariateGaussian 0 ((μ 0 ^ 2 * D.kappa) • Ge⁻¹)) P') :
    Ge.PosDef ∧
    TendstoInDistribution
      (fun N ω => Matrix.toEuclideanCLM (𝕜 := ℝ) (sqrtD (D.K N) (D.aE (D.lamC bF β μ) N))
        (WithLp.toLp 2 (D.errE bF (spectralMeasure volume f) (D.pilotLP (spectralMeasure volume f)) β μ N ω)))
      atTop Y (fun _ => gaussianField (spectralMeasure volume f)) P' := by
  obtain ⟨U, V, hEUV, hU, hV⟩ := M.lem_pilot H hm0 Fp
  have hd : (0 : ℝ) < d := by exact_mod_cast M.d_pos
  exact prop_onestep D f μ e β γ γR M H bF Ge X _ OS
    (pilot_condition_of_bound M.R_tendsto hd hm hEUV hU hV) hY
/-- **Theorem `thm:unknownbeta`, ratio pilot** (isotropic or anisotropic, Lemma `lem:ratiopilot`), under
`m = min(γ₁, 2) > d/4`. -/
theorem thm_unknownbeta_ratio (D : ContDesign d J) (f : Freq d → ℝ) (μ : Fin (J + 1) → ℝ)
    (e : Fin (J + 1) → Freq d → ℝ) (β : ℝ) (γ : Fin (J + 1) → ℝ) (γR : ℝ)
    (M : ContModelPaper D f μ e β γ γR) (H : AssC2 D.b e β γ γR)
    (bF : ℝ → Fin (J + 1) → Freq d → ℝ) (Ge : Matrix (Fin (J + 2)) (Fin (J + 2)) ℝ)
    (X : ExtRegressorFacts D (D.lamC bF β μ) Ge)
    [IsFiniteMeasure (spectralMeasure volume f)] {m : ℝ} (hm0 : 0 ≤ m) (hm : (d : ℝ) / 4 < m)
    (Fp : RatioPilotFacts D f β m)
    (OS : OneStepReduction D f bF (D.pilotRatio (spectralMeasure volume f)) β μ)
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Y : Ω' → EuclideanSpace ℝ (Fin (J + 2))}
    (hY : HasLaw Y (multivariateGaussian 0 ((μ 0 ^ 2 * D.kappa) • Ge⁻¹)) P') :
    Ge.PosDef ∧
    TendstoInDistribution
      (fun N ω => Matrix.toEuclideanCLM (𝕜 := ℝ) (sqrtD (D.K N) (D.aE (D.lamC bF β μ) N))
        (WithLp.toLp 2 (D.errE bF (spectralMeasure volume f) (D.pilotRatio (spectralMeasure volume f)) β μ N ω)))
      atTop Y (fun _ => gaussianField (spectralMeasure volume f)) P' := by
  obtain ⟨U, V, hEUV, hU, hV⟩ := M.lem_ratiopilot H hm0 Fp
  have hd : (0 : ℝ) < d := by exact_mod_cast M.d_pos
  exact prop_onestep D f μ e β γ γR M H bF Ge X _ OS
    (pilot_condition_of_bound M.R_tendsto hd hm hEUV hU hV) hY
end Microergodic

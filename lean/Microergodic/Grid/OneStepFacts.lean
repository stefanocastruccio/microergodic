import Mathlib
import Microergodic.Grid.StepsCDFluctuation

/-!
# The hypotheses `GridOneStepCoreM` of steps (b)–(d) on the grid are proved
(paper: Section `app:gridbeta`, proof of Theorem 5(b): "Follow the proof of Proposition
`prop:onestep` with the gridded coefficients … In steps (a), (c) and (d), every factor `1+log|k|` in the bounds on
`β`-derivatives becomes `1+log(1/h)` by Lemma `lem:gridlambda` … all orders in those steps are unchanged")

Under `GridModelD`, Lemma `lem:gridlambda` (`GridLambdaFacts`, used for `H̃^e_N → G_{e,c}` and `D^e_{N,ββ} ≥ cN^d`)
and the pilot rate `β̃ - β = o_P(h^{d/4}{log(1/h)}^{-3/2})`, for any measurable pilot `β̃`:

* `gridRate_isBigO_pilotRate`: `h^{d/4}log(1/h)^{-3/2} = O(N^{-d/4}(log N)^{-3/2})`, `N = cπ/h`;
* `GridModelD.oneStepLinFacts`: `GridOneStepLinFacts` (`gram`, `fluct`, `quad`: `Grid.StepsCDGram`, `Grid.StepsCDFluctuation`);
* `GridModelD.oneStepCoreM`: **`GridOneStepCoreM`** (`lin` and `mu0`, `Grid.StepBMu0`);
* `GridModelD.gridBInputsX`, `thm_grid_b_X`: **Theorem `thm:grid`(b)** with `GridOneStepCoreM` no longer assumed:
  the remaining hypotheses are `GridLambdaFacts` (Lemma `lem:gridlambda`) and `GridPilotFacts` (Lemma
  `lem:gridpilot`), plus the measurability of `β' ↦ B^h_j(k; β')`.
-/

open MeasureTheory ProbabilityTheory Filter Matrix GaussianLean Finset Metric Asymptotics
open scoped Real Topology ENNReal

namespace Microergodic

set_option linter.unusedSectionVars false

variable {d J : ℕ}

/-- `h^{d/4}log(1/h)^{-3/2} = O(R^{-d/4}(log R)^{-3/2})` for `R = a/h`, `a > 0`, `h → 0⁺`. -/
theorem gridRate_isBigO_pilotRate {h : ℕ → ℝ} (hpos : ∀ N, 0 < h N) (h0 : Tendsto h atTop (𝓝 0)) {a : ℝ}
    (ha : 0 < a) (d : ℝ) :
    (fun N => gridRate d (h N)) =O[atTop] fun N => pilotRate d (a / h N) := by
  have hinv : Tendsto (fun N => (h N)⁻¹) atTop atTop :=
    tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2 ⟨h0, Eventually.of_forall hpos⟩)
  have hlog : Tendsto (fun N => Real.log (h N)⁻¹) atTop atTop := Real.tendsto_log_atTop.comp hinv
  refine IsBigO.of_bound (a ^ (d / 4) * (3 / 2 : ℝ) ^ (3 / 2 : ℝ)) ?_
  filter_upwards [hlog.eventually_ge_atTop (2 * |Real.log a| + 1)] with N hN
  have hh := hpos N
  have hl1 : 0 < Real.log (h N)⁻¹ := by linarith [abs_nonneg (Real.log a)]
  have eR : Real.log (a / h N) = Real.log a + Real.log (h N)⁻¹ := by
    rw [div_eq_mul_inv, Real.log_mul ha.ne' (inv_pos.2 hh).ne']
  have hR1 : (2 / 3) * Real.log (a / h N) ≤ Real.log (h N)⁻¹ := by
    rw [eR]; linarith [le_abs_self (Real.log a)]
  have hRpos : 0 < Real.log (a / h N) := by rw [eR]; linarith [neg_abs_le (Real.log a)]
  have hgr : gridRate d (h N) = (h N)⁻¹ ^ (-(d / 4)) * Real.log (h N)⁻¹ ^ (-(3 / 2 : ℝ)) := rfl
  have hpr : pilotRate d (a / h N) = (a / h N) ^ (-(d / 4)) * Real.log (a / h N) ^ (-(3 / 2 : ℝ)) := rfl
  have e1 : (h N)⁻¹ ^ (-(d / 4)) = a ^ (d / 4) * (a / h N) ^ (-(d / 4)) := by
    rw [show a / h N = a * (h N)⁻¹ from div_eq_mul_inv _ _, Real.mul_rpow ha.le (inv_pos.2 hh).le,
      ← mul_assoc, ← Real.rpow_add ha, add_neg_cancel, Real.rpow_zero, one_mul]
  have e2 : Real.log (h N)⁻¹ ^ (-(3 / 2 : ℝ)) ≤ (3 / 2 : ℝ) ^ (3 / 2 : ℝ) * Real.log (a / h N) ^ (-(3 / 2 : ℝ)) := by
    have h1 : Real.log (h N)⁻¹ ^ (-(3 / 2 : ℝ)) ≤ ((2 / 3) * Real.log (a / h N)) ^ (-(3 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hR1 (by norm_num)
    refine h1.trans (le_of_eq ?_)
    rw [Real.mul_rpow (by norm_num) hRpos.le, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2 / 3),
      ← Real.inv_rpow (by norm_num), show ((2 : ℝ) / 3)⁻¹ = 3 / 2 by norm_num]
  rw [Real.norm_eq_abs, Real.norm_eq_abs, hgr, hpr, abs_of_nonneg (by positivity),
    abs_of_nonneg (by positivity), e1]
  have hA : 0 ≤ a ^ (d / 4) * (a / h N) ^ (-(d / 4)) := by positivity
  calc a ^ (d / 4) * (a / h N) ^ (-(d / 4)) * Real.log (h N)⁻¹ ^ (-(3 / 2 : ℝ))
      ≤ a ^ (d / 4) * (a / h N) ^ (-(d / 4)) * ((3 / 2 : ℝ) ^ (3 / 2 : ℝ) * Real.log (a / h N) ^ (-(3 / 2 : ℝ))) :=
        mul_le_mul_of_nonneg_left e2 hA
    _ = _ := by ring

namespace GridModelD

variable {D : GridDesign d J} {f : Freq d → ℝ} {μ : Fin (J + 1) → ℝ} {bF eF ℓ : ℝ → Fin (J + 1) → Freq d → ℝ}
  {𝓑 : Set ℝ} {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR : ℝ} (M : GridModelD D f μ bF eF ℓ 𝓑 β γ γR)
include M

variable {Ω : ℕ → Type*} {mΩ : ∀ N, MeasurableSpace (Ω N)} {P : (N : ℕ) → Measure (Ω N)}
  [∀ N, IsProbabilityMeasure (P N)] (ξ : (N : ℕ) → Ω N → EuclideanSpace ℝ (Fin (D.n N)))
  (hξ : ∀ N, HasLaw (ξ N) (multivariateGaussian 0 (D.S f N)) (P N))
include hξ

/-- The grid pilot rate gives the rate `N^{-d/4}(log N)^{-3/2}` in `N = R_N`. -/
lemma pilot_rate_R {βt : (N : ℕ) → (Fin (D.n N) → ℝ) → ℝ}
    (hpil : IsLittleOP P atTop (fun N ω => βt N (ξ N ω).ofLp - β) (fun N => gridRate d (D.h N))) :
    IsLittleOP P atTop (fun N ω => βt N (ξ N ω).ofLp - β) (fun N => pilotRate d (D.R N)) :=
  hpil.trans_isBigO (gridRate_isBigO_pilotRate M.P.design.h_pos M.P.design.h_tendsto
    (mul_pos M.P.design.c_pos Real.pi_pos) d)

/-- **`GridOneStepLinFacts`** (steps (c)–(d) on the grid) from the model, Lemma `lem:gridlambda` and the pilot rate. -/
theorem oneStepLinFacts (Λ : GridLambdaFacts D bF (eF β 0) (ℓ β 0) β μ)
    {βt : (N : ℕ) → (Fin (D.n N) → ℝ) → ℝ}
    (hpil : IsLittleOP P atTop (fun N ω => βt N (ξ N ω).ofLp - β) (fun N => gridRate d (D.h N))) :
    GridOneStepLinFacts D bF βt β μ (gridGe (eF β) β γ (ℓ β 0) D.c) P ξ := by
  obtain ⟨S⟩ := M.os_setup ξ hξ Λ (M.pilot_rate_R ξ hξ hpil)
  exact { gram := M.lin_gram S (M.gridExtRegressorCore Λ).normGram_tendsto
          fluct := M.lin_fluct hξ S
          quad := M.lin_quad S }

/-- **`GridOneStepCoreM`** (steps (b)–(d) on the grid) from the model, Lemma `lem:gridlambda` and the pilot rate. -/
theorem oneStepCoreM (Λ : GridLambdaFacts D bF (eF β 0) (ℓ β 0) β μ)
    {βt : (N : ℕ) → (Fin (D.n N) → ℝ) → ℝ}
    (hpil : IsLittleOP P atTop (fun N ω => βt N (ξ N ω).ofLp - β) (fun N => gridRate d (D.h N))) :
    GridOneStepCoreM D bF βt β μ (gridGe (eF β) β γ (ℓ β 0) D.c) P ξ where
  lin := M.oneStepLinFacts ξ hξ Λ hpil
  mu0 := M.mu0_of_pilot ξ hξ (M.pilot_rate_R ξ hξ hpil)

end GridModelD

/-- **Theorem `thm:grid`(b)** (gridded data, unknown smoothness, gridded ratio pilot) for the model `GridModelD`,
with Lemma `lem:gridlambda` (`GridLambdaFacts`), the two hypotheses of Lemma `lem:gridpilot` (`GridPilotFacts`) and
measurable `β' ↦ B^h_j(k; β')`; steps (b)–(d) of Proposition `prop:onestep` on the grid are proved
(`GridModelD.oneStepCoreM`). If `d/(8β) < η < min{1/2, 1 - d/(4m)}`, `m > 0`, then `G_{e,c} ≻ 0` and
`D^{e1/2}_N(μ̂^c_0 - μ_0, μ̂_1 - μ_1, …, μ̂_J - μ_J, β̂ - β) ⇒ N(0, μ₀²κ_χG_{e,c}⁻¹)`. -/
theorem thm_grid_b_X (D : GridDesign d J) (f : Freq d → ℝ) (μ : Fin (J + 1) → ℝ)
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
    {Y : Ω' → EuclideanSpace ℝ (Fin (J + 2))}
    (hY : HasLaw Y (multivariateGaussian 0
      ((μ 0 ^ 2 * kappaChi D.χ D.L) • (gridGe (eF β) β γ (ℓ β 0) D.c)⁻¹)) P') :
    (gridGe (eF β) β γ (ℓ β 0) D.c).PosDef ∧
    TendstoInDistribution
      (fun N ω => Matrix.toEuclideanCLM (𝕜 := ℝ) (sqrtD (D.K N) (D.aE (D.lamC bF β μ) N))
        (WithLp.toLp 2 (D.errE bF (D.pilotRatio η) β μ N (ξ N ω).ofLp)))
      atTop Y P P' :=
  thm_grid_b_W D f μ bF eF ℓ 𝓑 β γ γR M hm hw Λ Fp hB ξ hξ (fun h => M.oneStepCoreM ξ hξ Λ h) hY

end Microergodic

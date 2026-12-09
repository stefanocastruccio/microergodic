import Mathlib
import Microergodic.Theorem4.PilotLemmas
import Microergodic.Theorem4.CenteredRegressor
import Microergodic.Theorem4.GramGe

/-!
# The fields `normGram_tendsto` and `posDef` of `ExtRegressorCoreD`, and Theorem `thm:unknownbeta`
(paper: Theorem `thm:unknownbeta`; proof of Proposition `prop:onestep`, step (e))

Under `ContModelD` (Assumptions `ass:A`–`ass:D`, compatible basis):
* `ContModelD.extGramSetup`: the setting `ExtGramSetup` of step (e), with the refined expansion
  `λ^c_N(k) = μ_0{2log(R_N/|k|) + ℓ_0(k/|k|)} + o(1)` (`Theorem4.CenteredRegressor`: `lamRem_tendsto`);
* `ContModelD.normGram_tendsto_Ge`: **`H̃^e_N → G_e`**, `G_e = extG (eF β) γ (ℓ β 0)` the normalized Gram matrix
  in `L²(|u| ≤ 1)` of `|u|^{-γ_i}ẽ_i(u)` (`γ_i < d/2`) and `-2log|u| + ℓ_0(u/|u|)`, with a unit block at a boundary
  coordinate `γ_J = d/2` (`Theorem4.GramGe`: Riemann sums with logarithmic weights, the boundary coordinate decoupled);
* `ContModelD.Ge_posDef`: **`G_e` is positive definite** (`log ρ` is linearly independent of the powers `ρ^{-γ_i}`);
* `thm_unknownbeta_S`, `thm_unknownbeta_S_ratio`: **Theorem `thm:unknownbeta`** for the two pilots, with `G_e` explicit;
  the only remaining hypothesis is the field `grad` of `ExtRegressorCoreD` (the gradient bound on `λ_N`).
-/

open MeasureTheory ProbabilityTheory Filter Matrix GaussianLean Finset Metric
open scoped Real Topology

namespace Microergodic

set_option linter.unusedSectionVars false

variable {d J : ℕ}

namespace ContModelD

variable {D : ContDesign d J} {f : Freq d → ℝ} {μ : Fin (J + 1) → ℝ} {bF eF ℓ : ℝ → Fin (J + 1) → Freq d → ℝ}
  {𝓑 : Set ℝ} {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR : ℝ} (M : ContModelD D f μ bF eF ℓ 𝓑 β γ γR)
include M

/-- `ψ(k/R) = 2(log R - log|k|) + ℓ_0(k/|k|)`. -/
lemma psiE_smul (N : ℕ) {κ : Freq d} (hκ : κ ≠ 0) :
    psiE (ℓ β 0) ((D.R N)⁻¹ • κ) = 2 * (Real.log (D.R N) - Real.log ‖κ‖) + ℓ β 0 (‖κ‖⁻¹ • κ) := by
  have hR := M.model.R_pos N
  have hκ0 : 0 < ‖κ‖ := norm_pos_iff.2 hκ
  rw [psiE, normalize_smul_pos (inv_pos.2 hR), norm_smul, Real.norm_of_nonneg (inv_pos.2 hR).le,
    Real.log_mul (inv_pos.2 hR).ne' hκ0.ne', Real.log_inv]
  ring
/-- **The setting of step (e)** for the model. -/
theorem extGramSetup : ExtGramSetup D.L D.K₀ D.R (eF β) γ D.a (ℓ β 0) (μ 0) (D.lamC bF β μ) where
  toContGramSetup := M.model.gramSetup (M.model.smoothingFacts (M.model.gradFact (M.model.basisRegular M.assC2)))
  gamma_zero := M.model.gamma_zero
  ell_cont := (M.assD.ell_C2 β M.assD.mem 0).continuousOn
  ell_bdd := by
    have hsing : ({β} : Set ℝ) ⊆ 𝓑 := Set.singleton_subset_iff.2 M.assD.mem
    obtain ⟨C, hC⟩ := M.assD.ell_unif {β} hsing isCompact_singleton
    refine ⟨C, fun y hy => ?_⟩
    have := hC β rfl 0 0 (by norm_num) y hy
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at this
    have hy1 : ‖y‖ = 1 := by simpa using hy
    rwa [hy1, inv_one, one_smul] at this
  ell_even := M.assD.ell_even β M.assD.mem 0
  mu0_pos := M.model.density.mu0_pos
  lam_exp := ⟨lamRem D bF ℓ β μ, M.lamRem_tendsto, fun N k hk => by
    have hκ : freqPt D.L k ≠ 0 := norm_pos_iff.1 (lt_of_lt_of_le M.model.K0_pos hk)
    rw [lamC_eq_main_add_rem D bF ℓ β μ N k, M.psiE_smul N hκ]⟩
/-- **The field `normGram_tendsto` of `ExtRegressorCoreD`**: `H̃^e_N → G_e`. -/
theorem normGram_tendsto_Ge :
    Tendsto (fun N => normGram (D.K N) (D.aE (D.lamC bF β μ) N)) atTop (𝓝 (extG (eF β) γ (ℓ β 0))) :=
  M.extGramSetup.normGram_tendsto
/-- **The field `posDef` of `ExtRegressorCoreD`**: `G_e` is positive definite. -/
theorem Ge_posDef : (extG (eF β) γ (ℓ β 0)).PosDef := M.extGramSetup.extG_posDef
/-- **`ExtRegressorCoreD` from its field `grad`**, with `G_e = extG (eF β) γ (ℓ β 0)`. -/
theorem extRegressorCoreD
    (hgrad : ∃ C, ∀ N, ∀ k ∈ D.K N, ∀ l ∈ D.K N,
      ‖latticePt d (2 * π / D.L) (k - l)‖ ≤ ‖latticePt d (2 * π / D.L) k‖ / 2 →
      |D.lamC bF β μ N k - D.lamC bF β μ N l| ≤
        C * ‖latticePt d (2 * π / D.L) (k - l)‖ * (1 + ‖latticePt d (2 * π / D.L) k‖)⁻¹) :
    ExtRegressorCoreD D (D.lamC bF β μ) (extG (eF β) γ (ℓ β 0)) :=
  ⟨hgrad, M.normGram_tendsto_Ge, M.Ge_posDef⟩
end ContModelD

/-- **Theorem `thm:unknownbeta`, log-periodogram pilot (isotropic case)**, with the explicit `G_e`; the only
remaining hypothesis is the gradient bound `grad` on `λ_N`. -/
theorem thm_unknownbeta_S (D : ContDesign d J) (f : Freq d → ℝ) (μ : Fin (J + 1) → ℝ)
    (bF eF ℓ : ℝ → Fin (J + 1) → Freq d → ℝ) (𝓑 : Set ℝ) (β : ℝ) (γ : Fin (J + 1) → ℝ) (γR : ℝ)
    (M : ContModelD D f μ bF eF ℓ 𝓑 β γ γR) (hB : ∀ j k, Measurable fun b => D.Bb bF b j k)
    (hiso : ∃ c₀, ∀ y ∈ sphere (0 : Freq d) 1, eF β 0 y = c₀)
    {m : ℝ} (hm : (d : ℝ) / 4 < m) (hm2 : m ≤ 2) (hmR : m ≤ γR) (hmj : ∀ j, j ≠ 0 → m ≤ γ j)
    (hgrad : ∃ C, ∀ N, ∀ k ∈ D.K N, ∀ l ∈ D.K N,
      ‖latticePt d (2 * π / D.L) (k - l)‖ ≤ ‖latticePt d (2 * π / D.L) k‖ / 2 →
      |D.lamC bF β μ N k - D.lamC bF β μ N l| ≤
        C * ‖latticePt d (2 * π / D.L) (k - l)‖ * (1 + ‖latticePt d (2 * π / D.L) k‖)⁻¹)
    [IsFiniteMeasure (spectralMeasure volume f)]
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Y : Ω' → EuclideanSpace ℝ (Fin (J + 2))}
    (hY : HasLaw Y (multivariateGaussian 0 ((μ 0 ^ 2 * D.kappa) • (extG (eF β) γ (ℓ β 0))⁻¹)) P') :
    (extG (eF β) γ (ℓ β 0)).PosDef ∧
    TendstoInDistribution
      (fun N ω => Matrix.toEuclideanCLM (𝕜 := ℝ) (sqrtD (D.K N) (D.aE (D.lamC bF β μ) N))
        (WithLp.toLp 2 (D.errE bF (spectralMeasure volume f) (D.pilotLP (spectralMeasure volume f)) β μ N ω)))
      atTop Y (fun _ => gaussianField (spectralMeasure volume f)) P' :=
  thm_unknownbeta_Q D f μ bF eF ℓ 𝓑 β γ γR M hB hiso hm hm2 hmR hmj _ (M.extRegressorCoreD hgrad) hY
/-- **Theorem `thm:unknownbeta`, ratio pilot** (any direction dependence), with the explicit `G_e`; the only
remaining hypothesis is the gradient bound `grad` on `λ_N`. -/
theorem thm_unknownbeta_S_ratio (D : ContDesign d J) (f : Freq d → ℝ) (μ : Fin (J + 1) → ℝ)
    (bF eF ℓ : ℝ → Fin (J + 1) → Freq d → ℝ) (𝓑 : Set ℝ) (β : ℝ) (γ : Fin (J + 1) → ℝ) (γR : ℝ)
    (M : ContModelD D f μ bF eF ℓ 𝓑 β γ γR) (hB : ∀ j k, Measurable fun b => D.Bb bF b j k)
    {m : ℝ} (hm : (d : ℝ) / 4 < m) (hm2 : m ≤ 2) (hmR : m ≤ γR) (hmj : ∀ j, j ≠ 0 → m ≤ γ j)
    (hgrad : ∃ C, ∀ N, ∀ k ∈ D.K N, ∀ l ∈ D.K N,
      ‖latticePt d (2 * π / D.L) (k - l)‖ ≤ ‖latticePt d (2 * π / D.L) k‖ / 2 →
      |D.lamC bF β μ N k - D.lamC bF β μ N l| ≤
        C * ‖latticePt d (2 * π / D.L) (k - l)‖ * (1 + ‖latticePt d (2 * π / D.L) k‖)⁻¹)
    [IsFiniteMeasure (spectralMeasure volume f)]
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Y : Ω' → EuclideanSpace ℝ (Fin (J + 2))}
    (hY : HasLaw Y (multivariateGaussian 0 ((μ 0 ^ 2 * D.kappa) • (extG (eF β) γ (ℓ β 0))⁻¹)) P') :
    (extG (eF β) γ (ℓ β 0)).PosDef ∧
    TendstoInDistribution
      (fun N ω => Matrix.toEuclideanCLM (𝕜 := ℝ) (sqrtD (D.K N) (D.aE (D.lamC bF β μ) N))
        (WithLp.toLp 2 (D.errE bF (spectralMeasure volume f) (D.pilotRatio (spectralMeasure volume f)) β μ N ω)))
      atTop Y (fun _ => gaussianField (spectralMeasure volume f)) P' :=
  thm_unknownbeta_Q_ratio D f μ bF eF ℓ 𝓑 β γ γR M hB hm hm2 hmR hmj _ (M.extRegressorCoreD hgrad) hY
end Microergodic

import Mathlib
import Microergodic.Theorem4.ExtendedRegressor
import Microergodic.Theorem4.RegressorGradient
import Microergodic.Theorem4.MeasOffB
import Microergodic.Families.MaternRangeConstants

/-! Theorem 4 (`thm:unknownbeta`), continuous observation, with model hypotheses only:
`thm_unknownbeta_S` with its gradient hypothesis supplied by `ContModelD.grad`. -/

namespace Microergodic

open MeasureTheory ProbabilityTheory Filter Matrix GaussianLean Finset Metric
open scoped Real Topology

section
variable {d J : ℕ}

/-- `i ↦ ∫ u_i(ω)|A(ω-κ)|² dω` is measurable for a jointly measurable family. -/
lemma measurable_locVar_of {ι : Type*} [MeasurableSpace ι] {u : ι → Freq d → ℝ} {A : Freq d → ℂ}
    (hA : Continuous A) (hu : Measurable (Function.uncurry u)) (κ : Freq d) :
    Measurable fun i => locVar (u i) A κ := by
  have h : StronglyMeasurable fun p : ι × Freq d => u p.1 p.2 * ‖A (p.2 - κ)‖ ^ 2 :=
    (hu.mul (((hA.comp (continuous_id.sub continuous_const)).norm.pow 2).measurable.comp
      measurable_snd)).stronglyMeasurable
  exact (h.integral_prod_right' (ν := (volume : Measure (Freq d)))).measurable

namespace ContModelD

variable {D : ContDesign d J} {f : Freq d → ℝ} {μ : Fin (J + 1) → ℝ} {bF eF ℓ : ℝ → Fin (J + 1) → Freq d → ℝ}
  {𝓑 : Set ℝ} {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR : ℝ} (M : ContModelD D f μ bF eF ℓ 𝓑 β γ γR)
include M

/-- **`β' ↦ B_j(k; β')` is measurable**, from Assumption `ass:D` on `𝓑` and `MeasOffB` off `𝓑`. -/
theorem measurable_Bb (hoff : MeasOffB bF 𝓑) (j : Fin (J + 1)) (k : Fin d → ℤ) :
    Measurable fun b => D.Bb bF b j k := by
  have hB : MeasurableSet 𝓑 := M.assD.isOpen.measurableSet
  have hon : Measurable fun p : 𝓑 × Freq d => bF p.1 j p.2 := by
    have hcont : ∀ ω, Continuous fun b : 𝓑 => bF b j ω := fun ω =>
      ((M.assD.smooth j ω).continuousOn).domRestrict
    have hmeas : ∀ b : 𝓑, Measurable fun ω => bF b j ω := fun b => (M.assD.basis b b.2).meas j
    exact measurable_uncurry_of_continuous_of_measurable (u := fun (b : 𝓑) ω => bF b j ω) hcont hmeas
  unfold ContDesign.Bb
  refine measurable_of_restrict_of_restrict_compl hB ?_ ?_
  · exact measurable_locVar_of (u := fun (b : 𝓑) ω => bF b j ω) M.model.A_cont hon _
  · exact measurable_locVar_of (u := fun (b : (𝓑ᶜ : Set ℝ)) ω => bF b j ω) M.model.A_cont (hoff j) _

end ContModelD
end

theorem thm_unknownbeta_complete {d J : ℕ} (D : ContDesign d J) (f : Freq d → ℝ) (μ : Fin (J + 1) → ℝ)
    (bF eF ℓ : ℝ → Fin (J + 1) → Freq d → ℝ) (𝓑 : Set ℝ) (β : ℝ) (γ : Fin (J + 1) → ℝ) (γR : ℝ)
    (M : ContModelD D f μ bF eF ℓ 𝓑 β γ γR) (hoff : MeasOffB bF 𝓑)
    (hiso : ∃ c₀, ∀ y ∈ Metric.sphere (0 : Freq d) 1, eF β 0 y = c₀)
    {m : ℝ} (hm : (d : ℝ) / 4 < m) (hm2 : m ≤ 2) (hmR : m ≤ γR) (hmj : ∀ j, j ≠ 0 → m ≤ γ j)
    [IsFiniteMeasure (spectralMeasure volume f)]
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Y : Ω' → EuclideanSpace ℝ (Fin (J + 2))}
    (hY : HasLaw Y (multivariateGaussian 0 ((μ 0 ^ 2 * D.kappa) • (extG (eF β) γ (ℓ β 0))⁻¹)) P') :
    (extG (eF β) γ (ℓ β 0)).PosDef ∧
    TendstoInDistribution
      (fun N ω => Matrix.toEuclideanCLM (𝕜 := ℝ) (sqrtD (D.K N) (D.aE (D.lamC bF β μ) N))
        (WithLp.toLp 2 (D.errE bF (spectralMeasure volume f) (D.pilotLP (spectralMeasure volume f)) β μ N ω)))
      atTop Y (fun _ => gaussianField (spectralMeasure volume f)) P' :=
  thm_unknownbeta_S D f μ bF eF ℓ 𝓑 β γ γR M (fun j k => M.measurable_Bb hoff j k) hiso hm hm2 hmR hmj M.grad hY
theorem thm_unknownbeta_complete_ratio {d J : ℕ} (D : ContDesign d J) (f : Freq d → ℝ) (μ : Fin (J + 1) → ℝ)
    (bF eF ℓ : ℝ → Fin (J + 1) → Freq d → ℝ) (𝓑 : Set ℝ) (β : ℝ) (γ : Fin (J + 1) → ℝ) (γR : ℝ)
    (M : ContModelD D f μ bF eF ℓ 𝓑 β γ γR) (hoff : MeasOffB bF 𝓑)
    {m : ℝ} (hm : (d : ℝ) / 4 < m) (hm2 : m ≤ 2) (hmR : m ≤ γR) (hmj : ∀ j, j ≠ 0 → m ≤ γ j)
    [IsFiniteMeasure (spectralMeasure volume f)]
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Y : Ω' → EuclideanSpace ℝ (Fin (J + 2))}
    (hY : HasLaw Y (multivariateGaussian 0 ((μ 0 ^ 2 * D.kappa) • (extG (eF β) γ (ℓ β 0))⁻¹)) P') :
    (extG (eF β) γ (ℓ β 0)).PosDef ∧
    TendstoInDistribution
      (fun N ω => Matrix.toEuclideanCLM (𝕜 := ℝ) (sqrtD (D.K N) (D.aE (D.lamC bF β μ) N))
        (WithLp.toLp 2 (D.errE bF (spectralMeasure volume f) (D.pilotRatio (spectralMeasure volume f)) β μ N ω)))
      atTop Y (fun _ => gaussianField (spectralMeasure volume f)) P' :=
  thm_unknownbeta_S_ratio D f μ bF eF ℓ 𝓑 β γ γR M (fun j k => M.measurable_Bb hoff j k) hm hm2 hmR hmj M.grad hY
/-- **Corollary `cor:materbeta`** (Matérn, `d = 4`, unknown smoothness, log-periodogram pilot) from the model
hypotheses alone: `ContModelD` (Assumptions `ass:A`–`ass:D`), `MeasOffB`, and the isotropic `e₀(·; β)`. No hypothesis
remains: step (e) is `ContModelD.extRegressorCoreD M.grad`, Lemma `lem:pilot` is `ContModelD.pilotCoreL`, and
Proposition `prop:onestep` is `ContModelD.oneStepLinReduction`. `√D_{N,11}(α̂² - α²) ⇒ N(0, κ_χ/β²)`. -/
theorem cor_materbeta_complete {D : ContDesign 4 1} {f : Freq 4 → ℝ} {μ : Fin 2 → ℝ}
    {bF eF ℓ : ℝ → Fin 2 → Freq 4 → ℝ} {𝓑 : Set ℝ} {β : ℝ} {γ : Fin 2 → ℝ} {γR : ℝ}
    (M : ContModelD D f μ bF eF ℓ 𝓑 β γ γR) (hoff : MeasOffB bF 𝓑)
    (hiso : ∃ c₀, ∀ y ∈ Metric.sphere (0 : Freq 4) 1, eF β 0 y = c₀)
    [IsFiniteMeasure (spectralMeasure volume f)]
    (hγ1 : γ 1 = 2) {αb2 α2 : ℝ} (hμ1 : μ 1 = -μ 0 * β * (α2 - αb2))
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : Ω' → ℝ} (hZ : HasLaw Z (gaussianReal 0 (D.kappa / β ^ 2).toNNReal) P') :
    TendstoInDistribution
      (fun N ω => √(gramDiag (D.K N) D.a 1) *
        (αb2 - D.muHat bF (spectralMeasure volume f) (D.pilotLP (spectralMeasure volume f)) N ω 1 /
          (D.betaHat bF (spectralMeasure volume f) (D.pilotLP (spectralMeasure volume f)) N ω *
            D.muHat bF (spectralMeasure volume f) (D.pilotLP (spectralMeasure volume f)) N ω 0) - α2))
      atTop Z (fun _ => gaussianField (spectralMeasure volume f)) P' := by
  have X := M.extRegressorCoreD M.grad
  have hmR : (2 : ℝ) ≤ γR := by have := M.model.gammaR; norm_num at this; linarith
  have hmj : ∀ j : Fin 2, j ≠ 0 → (2 : ℝ) ≤ γ j := by
    intro j hj
    have : j = 1 := by fin_cases j <;> simp_all
    subst this; rw [hγ1]
  have Fp := M.pilotCoreL hiso (m := 2) (by norm_num) le_rfl hmR hmj
  have hW : HasLaw (id : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
      (multivariateGaussian 0 ((μ 0 ^ 2 * D.kappa) • (extG (eF β) γ (ℓ β 0))⁻¹))
      (multivariateGaussian 0 ((μ 0 ^ 2 * D.kappa) • (extG (eF β) γ (ℓ β 0))⁻¹)) := HasLaw.id
  have OS := OneStepReductionM.toCoreReduction M X hW
    (OneStepLinReduction.toReductionM M (M.oneStepLinReduction X (D.pilotLP (spectralMeasure volume f))))
  exact cor_materbeta_D M (fun j k => M.measurable_Bb hoff j k) _ X Fp OS hγ1 hμ1 hZ

/-- **Corollary `cor:materbeta`** with the paper's explicit constants (as `cor_matern_explicit`): with `supp χ` in a
cube of side `L` and `ẽ_1 ≡ 1`, `√(log R_N)(α̂² - α²) ⇒ N(0, 16π²∫χ⁴/(β²(∫χ²)²))`, the limit of `cor:matern`. -/
theorem cor_materbeta_explicit {D : ContDesign 4 1} {f : Freq 4 → ℝ} {μ : Fin 2 → ℝ}
    {bF eF ℓ : ℝ → Fin 2 → Freq 4 → ℝ} {𝓑 : Set ℝ} {β : ℝ} {γ : Fin 2 → ℝ} {γR : ℝ}
    (M : ContModelD D f μ bF eF ℓ 𝓑 β γ γR) (hoff : MeasOffB bF 𝓑)
    (hiso : ∃ c₀, ∀ y ∈ Metric.sphere (0 : Freq 4) 1, eF β 0 y = c₀)
    [IsFiniteMeasure (spectralMeasure volume f)]
    (hγ1 : γ 1 = 2) (hcube : ChiCube D) (he : IsoDir (eF β) 1) {αb2 α2 : ℝ} (hμ1 : μ 1 = -μ 0 * β * (α2 - αb2))
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : Ω' → ℝ}
    (hZ : HasLaw Z (gaussianReal 0
      (16 * π ^ 2 * (∫ x, D.χ x ^ 4) / (β ^ 2 * (∫ x, D.χ x ^ 2) ^ 2)).toNNReal) P') :
    TendstoInDistribution
      (fun N ω => √(Real.log (D.R N)) *
        (αb2 - D.muHat bF (spectralMeasure volume f) (D.pilotLP (spectralMeasure volume f)) N ω 1 /
          (D.betaHat bF (spectralMeasure volume f) (D.pilotLP (spectralMeasure volume f)) N ω *
            D.muHat bF (spectralMeasure volume f) (D.pilotLP (spectralMeasure volume f)) N ω 0) - α2))
      atTop Z (fun _ => gaussianField (spectralMeasure volume f)) P' := by
  set v : NNReal := (D.kappa / β ^ 2).toNNReal
  have h1 := cor_materbeta_complete M hoff hiso hγ1 hμ1 (P' := gaussianReal 0 v) (Z := id) HasLaw.id
  have hgm : ∀ N, AEMeasurable (fun ω =>
      αb2 - D.muHat bF (spectralMeasure volume f) (D.pilotLP (spectralMeasure volume f)) N ω 1 /
          (D.betaHat bF (spectralMeasure volume f) (D.pilotLP (spectralMeasure volume f)) N ω *
            D.muHat bF (spectralMeasure volume f) (D.pilotLP (spectralMeasure volume f)) N ω 0) - α2)
      (gaussianField (spectralMeasure volume f)) := by
    intro N
    have hO := (PiLp.continuous_ofLp 2 _).measurable.comp_aemeasurable
      (M.model.aemeasurable_oneStep bF (fun j k => M.measurable_Bb hoff j k) M.model.aemeasurable_pilotLP N)
    have hc : ∀ i, AEMeasurable (fun ω => D.oneStep bF (spectralMeasure volume f)
        (D.pilotLP (spectralMeasure volume f)) N ω i) (gaussianField (spectralMeasure volume f)) :=
      fun i => (measurable_pi_apply i).comp_aemeasurable hO
    unfold ContDesign.muHat ContDesign.betaHat
    exact (((hc _).div ((hc _).mul (hc _))).const_sub αb2).sub_const α2
  exact tendsto_explicit_of_gramDiag M.model hγ1 hcube he hgm h1 hZ

end Microergodic

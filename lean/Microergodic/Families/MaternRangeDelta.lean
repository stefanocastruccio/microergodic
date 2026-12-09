import Mathlib
import Microergodic.Theorem3.ConditionalCLT
import GaussianLean.Asymptotics.DeltaMethod

/-!
# Corollary `cor:matern` (Matérn range in `d = 4`) from Theorem `thm:clt` and the delta method
(paper: Corollary `cor:matern` and its proof)

Setting of Theorem `thm:clt` (`thm_clt_paper`) with `d = 4`, `J = 1`, `γ_1 = 2 = d/2` and the Matérn relation
`μ_1 = -μ_0 β(α² - α_b²)` (basis `b_j = (α_b² + |ω|²)^{-β-j}`). The estimator
`α̂² = α_b² - μ̂_1/(β μ̂_0)` satisfies (`cor_matern`)

`√(D_{N,11}) (α̂² - α²) ⇒ N(0, κ_χ/β²)`, with `c log R_N ≤ D_{N,11} ≤ C log R_N`

(here `G = I`, `contG_eq_one`), by `delta_method_diagonal_gaussian`: the coordinate `μ̂_0` converges at the faster rate
`D_{N,00}^{-1/2} ≍ R_N^{-2}`. `cor_matern_log`: if moreover `D_{N,11}/log R_N → c_L > 0` (the paper:
`c_L = ½|S³|(L/2π)⁴ = π²(L/2π)⁴`), then `√(log R_N)(α̂² - α²) ⇒ N(0, κ_χ/(β² c_L))`; with `κ_χ = L⁴∫χ⁴/(∫χ²)²`
this is the paper's `16π²∫χ⁴/(β²(∫χ²)²)` (`cor_matern_constant`).
-/

open MeasureTheory ProbabilityTheory Filter Matrix GaussianLean
open scoped Real Topology RealInnerProductSpace

namespace Microergodic

set_option linter.unusedSectionVars false

/-- Changing the limit variable for one with the same law. -/
lemma TendstoInDistribution.congr_law {ι E : Type*} {l : Filter ι} [TopologicalSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] {Ω : ι → Type*} {mΩ : ∀ i, MeasurableSpace (Ω i)} {P : ∀ i, Measure (Ω i)}
    [∀ i, IsProbabilityMeasure (P i)] {Ω' Ω'' : Type*} {mΩ' : MeasurableSpace Ω'} {mΩ'' : MeasurableSpace Ω''}
    {P' : Measure Ω'} {P'' : Measure Ω''} [IsProbabilityMeasure P'] [IsProbabilityMeasure P'']
    {X : ∀ i, Ω i → E} {Z : Ω' → E} {Z' : Ω'' → E} (h : TendstoInDistribution X l Z P P')
    (hZ' : AEMeasurable Z' P'') (hlaw : P''.map Z' = P'.map Z) : TendstoInDistribution X l Z' P P'' := by
  refine ⟨h.forall_aemeasurable, hZ', ?_⟩
  have e : (P''.map Z').toProbabilityMeasure = (P'.map Z).toProbabilityMeasure := Subtype.ext hlaw
  rw [e]; exact h.tendsto

/-! ### The range estimator -/

/-- `α̂² = α_b² - x_1/(β x_0)`. -/
noncomputable def rangeEst (β αb2 : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ := αb2 - x 1 / (β * x 0)

/-- Its gradient `(x_1/(β x_0²), -1/(β x_0))`. -/
noncomputable def rangeGrad (β : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x 1 / (β * x 0 ^ 2), -1 / (β * x 0)]

lemma hasGradientAt_rangeEst {β : ℝ} (hβ : β ≠ 0) (αb2 : ℝ) {x : EuclideanSpace ℝ (Fin 2)} (h0 : x 0 ≠ 0) :
    HasGradientAt (rangeEst β αb2) (rangeGrad β x) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  set p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
  set p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 1
  have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) => y 1) p1 x := p1.hasFDerivAt
  have h2 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) => β * y 0) (β • p0) x :=
    (p0.hasFDerivAt (x := x)).const_mul β
  have hne : β * x 0 ≠ 0 := mul_ne_zero hβ h0
  have hinv : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) => (β * y 0)⁻¹)
      ((-((β * x 0) ^ 2)⁻¹) • (β • p0)) x := (hasDerivAt_inv hne).comp_hasFDerivAt x h2
  have h3 := (h1.mul hinv).const_sub αb2
  refine (h3.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)).congr_fderiv ?_
  · simp only [rangeEst, Pi.mul_apply, div_eq_mul_inv]
  ext w
  simp [rangeGrad, PiLp.inner_apply, Fin.sum_univ_two, p0, p1]
  field_simp
  ring

lemma measurable_rangeEst (β αb2 : ℝ) : Measurable (rangeEst β αb2) := by
  unfold rangeEst
  have h0 : Measurable fun y : EuclideanSpace ℝ (Fin 2) => y 0 :=
    (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).continuous.measurable
  have h1 : Measurable fun y : EuclideanSpace ℝ (Fin 2) => y 1 :=
    (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).continuous.measurable
  exact measurable_const.sub (h1.div (measurable_const.mul h0))

/-! ### The Matérn case of Theorem `thm:clt` -/

namespace ContModelPaper

variable {D : ContDesign 4 1} {f : Freq 4 → ℝ} {μ : Fin 2 → ℝ} {e : Fin 2 → Freq 4 → ℝ}
  {β : ℝ} {γ : Fin 2 → ℝ} {γR : ℝ} (M : ContModelPaper D f μ e β γ γR)
include M

lemma gamma_one_eq (hγ1 : γ 1 = 2) : γ 1 = (4 : ℕ) / 2 := by rw [hγ1]; norm_num
/-- `G = I` in the Matérn case (`γ_0 = 0 < d/2 = γ_1`). -/
theorem contG_eq_one (S : ContSmoothingFacts D f μ e γ γR) (hγ1 : γ 1 = 2) : contG e γ = 1 := by
  have G := M.gramSetup S
  have h0 : γ 0 < (4 : ℕ) / 2 := by rw [M.gamma_zero]; norm_num
  have h1 := M.gamma_one_eq hγ1
  have hP := G.cInt_diag_pos h0
  ext i j
  fin_cases i <;> fin_cases j
  · simp only [Fin.zero_eta, Fin.isValue, Matrix.one_apply_eq]
    rw [G.contG_interior (by rintro (h | h) <;> linarith)]
    rw [Real.sqrt_mul_self hP.le, div_self hP.ne']
  · simp [contG, h1]
  · simp [contG, h1]
  · simp [contG, h1]
variable [IsFiniteMeasure (spectralMeasure volume f)]

/-- `D_{N,11} ≤ C log R_N` (from (C1) and the lattice count). -/
lemma diag_one_upper (S : ContSmoothingFacts D f μ e γ γR) (hγ1 : γ 1 = 2) :
    ∃ C, ∀ᶠ N in atTop, gramDiag (D.K N) D.a 1 ≤ C * Real.log (D.R N) := by
  obtain ⟨C1, hC1⟩ := M.C1_K S
  obtain ⟨C, hC0, hC⟩ := sum_rpow_freqSet_le (d := 4) (by norm_num) M.L_pos M.K0_pos (γ := 2) (by norm_num)
    (by norm_num)
  refine ⟨C1 ^ 2 * C, ?_⟩
  filter_upwards [M.R_tendsto.eventually_ge_atTop D.K₀, M.R_tendsto.eventually_ge_atTop (Real.exp 1)]
    with N h1 h2
  have hs := hC _ h1 h2
  simp only [envRate, show ¬ (2 * (2 : ℝ) < ((4 : ℕ) : ℝ)) by norm_num, ite_false] at hs
  calc gramDiag (D.K N) D.a 1 = ∑ k ∈ D.K N, D.a k 1 ^ 2 := rfl
    _ ≤ ∑ k ∈ D.K N, C1 ^ 2 * ‖freqPt D.L k‖ ^ (-(2 * (2 : ℝ))) := by
        refine Finset.sum_le_sum fun k hk => ?_
        have h := hC1 N k hk 1
        rw [hγ1] at h
        have hp : 0 ≤ ‖freqPt D.L k‖ ^ (-(2 : ℝ)) := Real.rpow_nonneg (norm_nonneg _) _
        have h' : D.a k 1 ^ 2 ≤ (C1 * ‖freqPt D.L k‖ ^ (-(2 : ℝ))) ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h 2
        refine h'.trans (le_of_eq ?_)
        rw [mul_pow, ← Real.rpow_mul_natCast (norm_nonneg _)]; norm_num
    _ = C1 ^ 2 * ∑ k ∈ D.K N, ‖freqPt D.L k‖ ^ (-(2 * (2 : ℝ))) := by rw [Finset.mul_sum]
    _ ≤ C1 ^ 2 * (C * Real.log (D.R N)) := mul_le_mul_of_nonneg_left hs (sq_nonneg _)
    _ = C1 ^ 2 * C * Real.log (D.R N) := by ring
/-- `D_{N,11}/D_{N,00} → 0`. -/
lemma ratio_tendsto (S : ContSmoothingFacts D f μ e γ γR) (hγ1 : γ 1 = 2) :
    Tendsto (fun N => √(gramDiag (D.K N) D.a 1) / √(gramDiag (D.K N) D.a 0)) atTop (𝓝 0) := by
  have G := M.gramSetup S
  obtain ⟨C, hC⟩ := M.diag_one_upper S hγ1
  obtain ⟨c, hc, hc0⟩ := G.diag_interior (j := 0) (by rw [M.gamma_zero]; norm_num)
  have e4 : ((4 : ℕ) : ℝ) - 2 * γ 0 = 4 := by rw [M.gamma_zero]; norm_num
  rw [e4] at hc0
  have hlim : Tendsto (fun N => Real.log (D.R N) / D.R N ^ (4 : ℝ)) atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop (r := (4 : ℝ)) (by norm_num)).tendsto_div_nhds_zero.comp M.R_tendsto
  have hlim2 := (hlim.const_mul (|C| / c)).sqrt
  simp only [mul_zero, Real.sqrt_zero] at hlim2
  refine squeeze_zero' (Eventually.of_forall fun N => div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    ?_ hlim2
  filter_upwards [hC, hc0, M.R_tendsto.eventually_ge_atTop 1] with N h1 h2 hR1
  have hR : 0 < D.R N := by linarith
  have hp : 0 < D.R N ^ (4 : ℝ) := Real.rpow_pos_of_pos hR _
  have hD0 : 0 < gramDiag (D.K N) D.a 0 := lt_of_lt_of_le (mul_pos hc hp) h2
  rw [← Real.sqrt_div' _ hD0.le]
  refine Real.sqrt_le_sqrt ?_
  have hlog : 0 ≤ Real.log (D.R N) := Real.log_nonneg hR1
  rw [div_le_iff₀ hD0]
  have key : |C| * Real.log (D.R N) = |C| / c * (Real.log (D.R N) / D.R N ^ (4 : ℝ)) * (c * D.R N ^ (4 : ℝ)) := by
    field_simp
  calc gramDiag (D.K N) D.a 1 ≤ C * Real.log (D.R N) := h1
    _ ≤ |C| * Real.log (D.R N) := mul_le_mul_of_nonneg_right (le_abs_self _) hlog
    _ = _ := key
    _ ≤ _ := mul_le_mul_of_nonneg_left h2 (mul_nonneg (div_nonneg (abs_nonneg _) hc.le) (div_nonneg hlog hp.le))
/-- **Corollary `cor:matern`** (Matérn range in `d = 4`), with the normalization `√D_{N,11}`:
`√D_{N,11}(α̂² - α²) ⇒ N(0, κ_χ/β²)`, and `D_{N,11} ≍ log R_N`. -/
theorem cor_matern (S : ContSmoothingFacts D f μ e γ γR) (hγ1 : γ 1 = 2) {αb2 α2 : ℝ}
    (hμ1 : μ 1 = -μ 0 * β * (α2 - αb2))
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : Ω' → ℝ} (hZ : HasLaw Z (gaussianReal 0 (D.kappa / β ^ 2).toNNReal) P') :
    TendstoInDistribution
      (fun N ω => √(gramDiag (D.K N) D.a 1) *
        (αb2 - D.est (spectralMeasure volume f) N ω 1 / (β * D.est (spectralMeasure volume f) N ω 0) - α2))
      atTop Z (fun _ => gaussianField (spectralMeasure volume f)) P' ∧
    ∃ c > 0, ∃ C, ∀ᶠ N in atTop, c * Real.log (D.R N) ≤ gramDiag (D.K N) D.a 1 ∧
      gramDiag (D.K N) D.a 1 ≤ C * Real.log (D.R N) := by
  have G := M.gramSetup S
  have hβ : β ≠ 0 := by have := M.two_beta; intro h; rw [h] at this; norm_num at this
  have hμ0 := M.density.mu0_pos
  have hG1 := M.contG_eq_one S hγ1
  set Smat : Matrix (Fin 2) (Fin 2) ℝ := (μ 0 ^ 2 * D.kappa) • (contG e γ)⁻¹
  have hκ : 0 ≤ D.kappa := tsum_nonneg fun m => rhoL_nonneg m
  have hSpsd : Smat.PosSemidef := by
    simp only [Smat, hG1, inv_one]
    exact Matrix.PosSemidef.one.smul (by positivity)
  -- a Gaussian limit vector on an auxiliary space
  set W := multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) Smat
  have hW : HasLaw (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) W W := HasLaw.id
  obtain ⟨-, hclt⟩ := thm_clt_paper D f μ e β γ γR M S hW
  set θ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 μ
  have hθ0 : θ 0 ≠ 0 := hμ0.ne'
  have hgrad := hasGradientAt_rangeEst hβ αb2 hθ0
  set lam : Fin 2 → ℝ := ![0, 1]
  have hs : ∀ j, Tendsto (fun N => √(gramDiag (D.K N) D.a 1) / √(gramDiag (D.K N) D.a j)) atTop (𝓝 (lam j)) := by
    intro j
    fin_cases j
    · exact M.ratio_tendsto S hγ1
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [(G.diag_tendsto 1).eventually_gt_atTop 0] with N hN
      simp only [lam, Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.head_cons]
      exact (div_self (Real.sqrt_pos.2 hN).ne').symm
  have hgm : ∀ N, AEMeasurable (fun ω => rangeEst β αb2 (WithLp.toLp 2 (D.est (spectralMeasure volume f) N ω)))
      (gaussianField (spectralMeasure volume f)) := by
    intro N
    have hc : Continuous fun x : EuclideanSpace ℝ (Fin (nK (D.K N))) =>
        (WithLp.toLp 2 (lsPgram (D.K N) (D.w N) D.a D.B0 x.ofLp) : EuclideanSpace ℝ (Fin 2)) :=
      (PiLp.continuous_toLp 2 _).comp ((continuous_lsPgram _ _ _ _).comp (PiLp.continuous_ofLp 2 _))
    have h := (measurable_rangeEst β αb2).comp_aemeasurable
      (hc.measurable.comp_aemeasurable (M.hasLaw_ξ N).aemeasurable)
    refine h.congr (Eventually.of_forall fun ω => ?_)
    simp only [Function.comp_apply, ContDesign.est_eq]
  obtain ⟨hconv, hlaw⟩ := delta_method_diagonal_gaussian (P := fun _ => gaussianField (spectralMeasure volume f))
    (θhat := fun N ω => WithLp.toLp 2 (D.est (spectralMeasure volume f) N ω)) (θ := θ) hgrad
    (d := fun N j => gramDiag (D.K N) D.a j) G.diag_tendsto (s := fun N => √(gramDiag (D.K N) D.a 1)) hs
    hSpsd hW (by simpa [sqrtD] using hclt) hgm
  -- the limit law
  have hval : rangeGrad β θ ⬝ᵥ (Matrix.diagonal lam * Smat * (Matrix.diagonal lam).transpose) *ᵥ
      rangeGrad β θ = D.kappa / β ^ 2 := by
    simp only [Smat, hG1, inv_one, rangeGrad, lam, θ]
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.diagonal, Matrix.mul_apply, Matrix.one_apply]
    field_simp
  rw [hval] at hlaw
  have hgθ : rangeEst β αb2 θ = α2 := by
    simp only [rangeEst, θ]
    rw [hμ1]
    field_simp; ring
  rw [hgθ] at hconv
  refine ⟨?_, ?_⟩
  · refine TendstoInDistribution.congr_law hconv hZ.aemeasurable ?_
    rw [hZ.map_eq, hlaw.map_eq]
  · obtain ⟨c, hc, hlow⟩ := G.diag_boundary (j := 1) (M.gamma_one_eq hγ1)
    obtain ⟨C, hC⟩ := M.diag_one_upper S hγ1
    exact ⟨c, hc, C, hlow.and hC⟩
end ContModelPaper

end Microergodic

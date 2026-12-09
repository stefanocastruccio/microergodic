import Mathlib
import Microergodic.Families.MaternAllDimensions
import Microergodic.Families.MaternRangeDelta
import Microergodic.Theorem3.SecondaryClaims

/-!
# Corollary `cor:materall`, item 2: the range estimator for `5 ≤ d ≤ 7`
(paper: Corollary `cor:materall` (2): "`α̂² = α_b² - μ̂_1/(βμ̂_0)` converges ... at rate
`N^{-(d/2-2)}` for `5 ≤ d ≤ 7`, with asymptotic variance `κ_χ[G^{-1}]_{11}/(β²D_{N,11})`, by Theorem `thm:clt` and the
delta method (the error of `μ̂_0` is of smaller order)")

* `ContModelPaper.range_interior`: for any model of Theorem `thm:clt` with `J = 1`, `γ_1 = 2 < d/2` and
  `μ_1 = -μ_0β(α² - α_b²)`: `√D_{N,11}(α̂² - α²) ⇒ N(0, κ_χ[G^{-1}]_{11}/β²)` and
  `R_N^{-(d-4)} D_{N,11} → ½(L/2π)^d cInt_{11} > 0` (so the rate is `R_N^{-(d/2-2)}`).
* `cor_materall_range`: the Matérn instance (`5 ≤ d ≤ 7`, `J = ⌊d/4⌋ = 1`, basis `(α_b² + |ω|²)^{-β-j}`).
-/

open MeasureTheory ProbabilityTheory Filter Matrix GaussianLean Metric
open scoped Real Topology RealInnerProductSpace

namespace Microergodic

set_option linter.unusedSectionVars false

namespace ContModelPaper

section General

variable {d J : ℕ} {D : ContDesign d (J + 1)} {f : Freq d → ℝ} {μ : Fin (J + 2) → ℝ}
  {e : Fin (J + 2) → Freq d → ℝ} {β : ℝ} {γ : Fin (J + 2) → ℝ} {γR : ℝ} (M : ContModelPaper D f μ e β γ γR)
include M

/-- `D_{N,11}/D_{N,00} → 0` when `0 = γ_0 < γ_1 < d/2` (any `J`). -/
lemma ratio_interior2 (hγ1 : 0 < γ 1) (hγ1d : γ 1 < d / 2) :
    Tendsto (fun N => √(gramDiag (D.K N) D.a 1) / √(gramDiag (D.K N) D.a 0)) atTop (𝓝 0) := by
  have h0 : γ 0 < d / 2 := by rw [M.gamma_zero]; linarith
  have G := M.gramSetup' M.basis_C2
  have t0 := M.gramDiag_scaled_tendsto M.basis_C2 (j := 0) h0
  have t1 := M.gramDiag_scaled_tendsto M.basis_C2 (j := 1) hγ1d
  have hp0 : 0 < (D.L / (2 * π)) ^ d * cInt e γ 0 0 / 2 := by
    have := G.cInt_diag_pos h0; have := M.L_pos; positivity
  rw [M.gamma_zero] at t0
  have hRi : Tendsto (fun N => (D.R N)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp M.R_tendsto
  have hpow : Tendsto (fun N => (D.R N)⁻¹ ^ (2 * γ 1)) atTop (𝓝 0) := by
    have := ((Real.continuousAt_rpow_const 0 (2 * γ 1) (Or.inr (by linarith))).tendsto).comp hRi
    rw [Real.zero_rpow (by linarith : (2 * γ 1) ≠ 0)] at this
    exact this
  have hlim := ((t1.div t0 hp0.ne').mul hpow).sqrt
  rw [show (D.L / (2 * π)) ^ d * cInt e γ 1 1 / 2 / ((D.L / (2 * π)) ^ d * cInt e γ 0 0 / 2) * 0 = 0 from
    mul_zero _, Real.sqrt_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [M.R_tendsto.eventually_gt_atTop 0, (G.diag_tendsto 0).eventually_gt_atTop 0] with N hR hD0
  have hD0' : 0 < gramDiag (D.K N) D.a 0 := hD0
  rw [← Real.sqrt_div' _ hD0'.le, Pi.div_apply]
  congr 1
  have hRi0 : 0 < (D.R N)⁻¹ := inv_pos.2 hR
  have e1 : (D.R N)⁻¹ ^ ((d : ℝ) - 2 * γ 1) * (D.R N)⁻¹ ^ (2 * γ 1) = (D.R N)⁻¹ ^ ((d : ℝ) - 2 * 0) := by
    rw [← Real.rpow_add hRi0]; ring_nf
  have hp : 0 < (D.R N)⁻¹ ^ ((d : ℝ) - 2 * 0) := Real.rpow_pos_of_pos hRi0 _
  rw [← e1] at hp ⊢
  field_simp

end General

variable {d : ℕ} {D : ContDesign d 1} {f : Freq d → ℝ} {μ : Fin 2 → ℝ} {e : Fin 2 → Freq d → ℝ}
  {β : ℝ} {γ : Fin 2 → ℝ} {γR : ℝ} (M : ContModelPaper D f μ e β γ γR)
include M

/-- `D_{N,11}/D_{N,00} → 0` when `0 = γ_0 < γ_1 < d/2`. -/
lemma ratio_interior (hγ1 : 0 < γ 1) (hγ1d : γ 1 < d / 2) :
    Tendsto (fun N => √(gramDiag (D.K N) D.a 1) / √(gramDiag (D.K N) D.a 0)) atTop (𝓝 0) :=
  M.ratio_interior2 (J := 0) hγ1 hγ1d

/-- **The range estimator when `γ_1 = 2 < d/2`** (Theorem `thm:clt` + the delta method). -/
theorem range_interior [IsFiniteMeasure (spectralMeasure volume f)] (hγ1 : γ 1 = 2) (hd : (4 : ℝ) < d)
    {αb2 α2 : ℝ} (hμ1 : μ 1 = -μ 0 * β * (α2 - αb2))
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : Ω' → ℝ} (hZ : HasLaw Z (gaussianReal 0 (D.kappa * (contG e γ)⁻¹ 1 1 / β ^ 2).toNNReal) P') :
    TendstoInDistribution
      (fun N ω => √(gramDiag (D.K N) D.a 1) *
        (αb2 - D.est (spectralMeasure volume f) N ω 1 / (β * D.est (spectralMeasure volume f) N ω 0) - α2))
      atTop Z (fun _ => gaussianField (spectralMeasure volume f)) P' ∧
    Tendsto (fun N => (D.R N)⁻¹ ^ ((d : ℝ) - 4) * gramDiag (D.K N) D.a 1) atTop
      (𝓝 ((D.L / (2 * π)) ^ d * cInt e γ 1 1 / 2)) ∧ 0 < (D.L / (2 * π)) ^ d * cInt e γ 1 1 / 2 := by
  have G := M.gramSetup' M.basis_C2
  have hγd : γ 1 < d / 2 := by rw [hγ1]; linarith
  have hβ : β ≠ 0 := by
    intro h; have h2 := M.two_beta; rw [h] at h2; linarith
  have hμ0 := M.density.mu0_pos
  set Smat : Matrix (Fin 2) (Fin 2) ℝ := (μ 0 ^ 2 * D.kappa) • (contG e γ)⁻¹
  have hκ : 0 ≤ D.kappa := tsum_nonneg fun m => rhoL_nonneg m
  set W := multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) Smat
  have hW : HasLaw (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) W W := HasLaw.id
  obtain ⟨hpd, hclt⟩ := thm_clt_full2 D f μ e β γ γR M hW
  have hSpsd : Smat.PosSemidef := hpd.inv.posSemidef.smul (by positivity)
  set θ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 μ
  have hθ0 : θ 0 ≠ 0 := hμ0.ne'
  have hgrad := hasGradientAt_rangeEst hβ αb2 hθ0
  set lam : Fin 2 → ℝ := ![0, 1]
  have hs : ∀ j, Tendsto (fun N => √(gramDiag (D.K N) D.a 1) / √(gramDiag (D.K N) D.a j)) atTop
      (𝓝 (lam j)) := by
    intro j
    fin_cases j
    · exact M.ratio_interior (by rw [hγ1]; norm_num) hγd
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [(G.diag_tendsto 1).eventually_gt_atTop 0] with N hN
      simp only [lam, Fin.mk_one, Fin.isValue, Matrix.cons_val_one]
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
  have hval : rangeGrad β θ ⬝ᵥ (Matrix.diagonal lam * Smat * (Matrix.diagonal lam).transpose) *ᵥ
      rangeGrad β θ = D.kappa * (contG e γ)⁻¹ 1 1 / β ^ 2 := by
    simp only [Smat, rangeGrad, lam, θ]
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.diagonal, Matrix.mul_apply]
    field_simp
  rw [hval] at hlaw
  have hgθ : rangeEst β αb2 θ = α2 := by
    simp only [rangeEst, θ]
    rw [hμ1]
    field_simp; ring
  rw [hgθ] at hconv
  refine ⟨TendstoInDistribution.congr_law hconv hZ.aemeasurable (by rw [hZ.map_eq, hlaw.map_eq]), ?_, ?_⟩
  · have := M.gramDiag_scaled_tendsto M.basis_C2 hγd
    rwa [hγ1, show (d : ℝ) - 2 * 2 = d - 4 by ring] at this
  · have := G.cInt_diag_pos hγd; have := M.L_pos; positivity

end ContModelPaper

/-- **Corollary `cor:materall` (2), `5 ≤ d ≤ 7`**: for the Matérn field with `θ = (σ², α)`, the basis
`b_j = (α_b² + |ω|²)^{-β-j}`, `j = 0, 1`, and the concrete continuous design, the range estimator
`α̂² = α_b² - μ̂_1/(βμ̂_0)` satisfies `√D_{N,11}(α̂² - α²) ⇒ N(0, κ_χ[G^{-1}]_{11}/β²)` with
`D_{N,11} ∼ c R_N^{d-4}`, `c > 0` (rate `R_N^{-(d/2-2)}`, `R_N = N + 1`). -/
theorem cor_materall_range {d : ℕ} {ν : ℝ} (hd5 : 5 ≤ d) (hd7 : d ≤ 7) (hν : 0 < ν) (θ : MatParam)
    {αb2 : ℝ} (hA : 0 < αb2)
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P'] {Z : Ω' → ℝ}
    (hZ : HasLaw Z (gaussianReal 0 ((mCont d 1 αb2 (ν + d / 2)).kappa *
      (contG (mDir (d := d) 1) (mGamma 1))⁻¹ 1 1 / (ν + d / 2) ^ 2).toNNReal) P') :
    haveI := maternFam_isFinite (d := d) hν θ
    TendstoInDistribution
      (fun N ω => √(gramDiag ((mCont d 1 αb2 (ν + d / 2)).K N) (mCont d 1 αb2 (ν + d / 2)).a 1) *
        (αb2 - (mCont d 1 αb2 (ν + d / 2)).est (spectralMeasure volume ((maternFam d ν).f θ)) N ω 1 /
          ((ν + d / 2) * (mCont d 1 αb2 (ν + d / 2)).est (spectralMeasure volume ((maternFam d ν).f θ)) N ω 0)
          - θ.α ^ 2))
      atTop Z (fun _ => gaussianField (spectralMeasure volume ((maternFam d ν).f θ))) P' ∧
    ∃ c > 0, Tendsto (fun N => ((mCont d 1 αb2 (ν + d / 2)).R N)⁻¹ ^ ((d : ℝ) - 4) *
      gramDiag ((mCont d 1 αb2 (ν + d / 2)).K N) (mCont d 1 αb2 (ν + d / 2)).a 1) atTop (𝓝 c) := by
  have := maternFam_isFinite (d := d) hν θ
  have hC : 0 < maternCnu d ν * θ.φ ν := mul_pos (maternCnu_pos d hν) (θ.φ_pos ν)
  have hβd : (d : ℝ) < 2 * (ν + d / 2) := by linarith
  have M := matern_contModelPaper (J := 1) (d := d) (β := ν + d / 2) (by omega) (by omega) (by omega) hA hC
    (pow_pos θ.α_pos 2) hβd
  rw [← maternFam_f] at M
  have hd : (4 : ℝ) < d := by exact_mod_cast (show 4 < d by omega)
  obtain ⟨h1, h2, h3⟩ := M.range_interior (by simp [mGamma]) hd (matern_mu1 _ _ _ _) hZ
  exact ⟨h1, _, h3, h2⟩

end Microergodic

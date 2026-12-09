import Mathlib
import Microergodic.Families.MaternRange
import GaussianLean.Asymptotics.SubvectorCLT

/-!
# Corollary `cor:materall`, item 2: the range estimator in every dimension `d > 4` (in particular `d ≥ 8`, `J ≥ 2`)
(paper: Corollary `cor:materall` (2): `α̂² = α_b² - μ̂_1/(βμ̂_0)` converges at rate `N^{-(d/2-2)}`,
asymptotic variance `κ_χ[G^{-1}]_{11}/(β²D_{N,11})`, by Theorem `thm:clt` and the delta method.)

For `J ≥ 1` extra amplitudes beyond `μ_1` (`γ_j > 2` for `j ≥ 2`) converge more slowly than `μ̂_1`, so the delta method
of `Asymptotics.DeltaMethod` is applied to the sub-vector `(μ̂_0, μ̂_1)` (`GaussianLean.tendstoInDistribution_diag_coord`).

* `ContModelPaper.range_interior2`: any model of Theorem `thm:clt` with `J + 1 ≥ 1` extra amplitudes, `γ_1 = 2 < d/2`,
  `μ_1 = -μ_0β(α² - α_b²)`: `√D_{N,11}(α̂² - α²) ⇒ N(0, κ_χ[G^{-1}]_{11}/β²)`, `R_N^{-(d-4)} D_{N,11} → c > 0`.
* `cor_materall_range2`: the Matérn instance for `4(J+1) ≤ d < 4(J+2)`, `d > 4`.
-/

open MeasureTheory ProbabilityTheory Filter Matrix GaussianLean Metric
open scoped Real Topology RealInnerProductSpace

namespace Microergodic

set_option linter.unusedSectionVars false

namespace ContModelPaper

variable {d J : ℕ} {D : ContDesign d (J + 1)} {f : Freq d → ℝ} {μ : Fin (J + 2) → ℝ}
  {e : Fin (J + 2) → Freq d → ℝ} {β : ℝ} {γ : Fin (J + 2) → ℝ} {γR : ℝ} (M : ContModelPaper D f μ e β γ γR)
include M

/-- **The range estimator when `γ_1 = 2 < d/2`, any number of further amplitudes** (Theorem `thm:clt` + the delta
method on `(μ̂_0, μ̂_1)`). -/
theorem range_interior2 [IsFiniteMeasure (spectralMeasure volume f)] (hγ1 : γ 1 = 2) (hd : (4 : ℝ) < d)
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
  set Smat : Matrix (Fin (J + 2)) (Fin (J + 2)) ℝ := (μ 0 ^ 2 * D.kappa) • (contG e γ)⁻¹
  have hκ : 0 ≤ D.kappa := tsum_nonneg fun m => rhoL_nonneg m
  set W := multivariateGaussian (0 : EuclideanSpace ℝ (Fin (J + 2))) Smat
  have hW : HasLaw (id : EuclideanSpace ℝ (Fin (J + 2)) → EuclideanSpace ℝ (Fin (J + 2))) W W := HasLaw.id
  obtain ⟨hpd, hclt⟩ := thm_clt_full2 D f μ e β γ γR M hW
  have hSpsd : Smat.PosSemidef := hpd.inv.posSemidef.smul (by positivity)
  set σ : Fin 2 → Fin (J + 2) := ![0, 1]
  set Pσ := rectCLM (coordMat σ)
  obtain ⟨hclt2, hW2⟩ := tendstoInDistribution_diag_coord (P := fun _ => gaussianField (spectralMeasure volume f))
    (θhat := fun N ω => WithLp.toLp 2 (D.est (spectralMeasure volume f) N ω)) (θ := WithLp.toLp 2 μ)
    (d := fun N j => gramDiag (D.K N) D.a j) hSpsd hW (by simpa [sqrtD] using hclt) σ
  set S2 := coordMat σ * Smat * (coordMat σ)ᵀ
  have hS2 : S2.PosSemidef := by
    simpa [S2, conjTranspose_eq_transpose_of_trivial] using hSpsd.mul_mul_conjTranspose_same (coordMat σ)
  set θ : EuclideanSpace ℝ (Fin 2) := Pσ (WithLp.toLp 2 μ)
  have hθ : ∀ i, θ i = μ (σ i) := fun i => rectCLM_coordMat_apply σ _ i
  have hθ0 : θ 0 ≠ 0 := by rw [hθ]; exact hμ0.ne'
  have hgrad := hasGradientAt_rangeEst hβ αb2 hθ0
  set lam : Fin 2 → ℝ := ![0, 1]
  have hs : ∀ j, Tendsto (fun N => √(gramDiag (D.K N) D.a 1) / √(gramDiag (D.K N) D.a (σ j))) atTop
      (𝓝 (lam j)) := by
    intro j
    fin_cases j
    · exact M.ratio_interior2 (by rw [hγ1]; norm_num) hγd
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [(G.diag_tendsto 1).eventually_gt_atTop 0] with N hN
      simp only [lam, σ, Fin.mk_one, Fin.isValue, Matrix.cons_val_one]
      exact (div_self (Real.sqrt_pos.2 hN).ne').symm
  have hgm : ∀ N, AEMeasurable
      (fun ω => rangeEst β αb2 (Pσ (WithLp.toLp 2 (D.est (spectralMeasure volume f) N ω))))
      (gaussianField (spectralMeasure volume f)) := by
    intro N
    have hc : Continuous fun x : EuclideanSpace ℝ (Fin (nK (D.K N))) =>
        Pσ (WithLp.toLp 2 (lsPgram (D.K N) (D.w N) D.a D.B0 x.ofLp) : EuclideanSpace ℝ (Fin (J + 2))) :=
      Pσ.continuous.comp
        ((PiLp.continuous_toLp 2 _).comp ((continuous_lsPgram _ _ _ _).comp (PiLp.continuous_ofLp 2 _)))
    have h := (measurable_rangeEst β αb2).comp_aemeasurable
      (hc.measurable.comp_aemeasurable (M.hasLaw_ξ N).aemeasurable)
    refine h.congr (Eventually.of_forall fun ω => ?_)
    simp only [Function.comp_apply, ContDesign.est_eq]
  obtain ⟨hconv, hlaw⟩ := delta_method_diagonal_gaussian (P := fun _ => gaussianField (spectralMeasure volume f))
    (θhat := fun N ω => Pσ (WithLp.toLp 2 (D.est (spectralMeasure volume f) N ω))) (θ := θ) hgrad
    (d := fun N j => gramDiag (D.K N) D.a (σ j)) (fun j => G.diag_tendsto (σ j))
    (s := fun N => √(gramDiag (D.K N) D.a 1)) hs hS2 hW2 hclt2 hgm
  have hval : rangeGrad β θ ⬝ᵥ (Matrix.diagonal lam * S2 * (Matrix.diagonal lam).transpose) *ᵥ
      rangeGrad β θ = D.kappa * (contG e γ)⁻¹ 1 1 / β ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.diagonal_transpose, Matrix.mul_diagonal,
      Matrix.diagonal_mul, S2, coordMat_mul_apply]
    simp only [rangeGrad, hθ, lam, σ, Smat]
    simp
    field_simp
  rw [hval] at hlaw
  have hgθ : rangeEst β αb2 θ = α2 := by
    simp only [rangeEst, hθ, σ]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
    rw [hμ1]
    field_simp; ring
  have hev : ∀ N ω, rangeEst β αb2 (Pσ (WithLp.toLp 2 (D.est (spectralMeasure volume f) N ω))) =
      αb2 - D.est (spectralMeasure volume f) N ω 1 / (β * D.est (spectralMeasure volume f) N ω 0) := by
    intro N ω
    simp only [rangeEst, Pσ, rectCLM_coordMat_apply, σ]
    simp
  simp only [hev, hgθ] at hconv
  refine ⟨TendstoInDistribution.congr_law hconv hZ.aemeasurable (by rw [hZ.map_eq, hlaw.map_eq]), ?_, ?_⟩
  · have := M.gramDiag_scaled_tendsto M.basis_C2 hγd
    rwa [hγ1, show (d : ℝ) - 2 * 2 = d - 4 by ring] at this
  · have := G.cInt_diag_pos hγd; have := M.L_pos; positivity

end ContModelPaper

/-- `μ_1 = -μ_0β(α² - α_b²)` for the Matérn amplitudes, any `J`. -/
lemma matern_mu1' (C0 α2 A β : ℝ) (J : ℕ) :
    mMu C0 α2 A β (J + 1) 1 = -(mMu C0 α2 A β (J + 1) 0) * β * (α2 - A) := by
  simp [mMu, mwc]

/-- **Corollary `cor:materall` (2), every `d > 4`** (in particular `d ≥ 8`, `⌊d/4⌋ = J + 1 ≥ 2`): for the Matérn
field with `θ = (σ², α)`, the basis `b_j = (α_b² + |ω|²)^{-β-j}`, `j ≤ J + 1 = ⌊d/4⌋`, and the concrete continuous
design, `α̂² = α_b² - μ̂_1/(βμ̂_0)` satisfies `√D_{N,11}(α̂² - α²) ⇒ N(0, κ_χ[G^{-1}]_{11}/β²)` with
`D_{N,11} ∼ c R_N^{d-4}`, `c > 0` (rate `R_N^{-(d/2-2)}`, `R_N = N + 1`). -/
theorem cor_materall_range2 {d J : ℕ} {ν : ℝ} (hJ : 4 * (J + 1) ≤ d) (hJ' : d < 4 * (J + 2)) (hd4 : 4 < d)
    (hν : 0 < ν) (θ : MatParam) {αb2 : ℝ} (hA : 0 < αb2)
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P'] {Z : Ω' → ℝ}
    (hZ : HasLaw Z (gaussianReal 0 ((mCont d (J + 1) αb2 (ν + d / 2)).kappa *
      (contG (mDir (d := d) (J + 1)) (mGamma (J + 1)))⁻¹ 1 1 / (ν + d / 2) ^ 2).toNNReal) P') :
    haveI := maternFam_isFinite (d := d) hν θ
    TendstoInDistribution
      (fun N ω => √(gramDiag ((mCont d (J + 1) αb2 (ν + d / 2)).K N) (mCont d (J + 1) αb2 (ν + d / 2)).a 1) *
        (αb2 - (mCont d (J + 1) αb2 (ν + d / 2)).est (spectralMeasure volume ((maternFam d ν).f θ)) N ω 1 /
          ((ν + d / 2) * (mCont d (J + 1) αb2 (ν + d / 2)).est (spectralMeasure volume ((maternFam d ν).f θ)) N ω 0)
          - θ.α ^ 2))
      atTop Z (fun _ => gaussianField (spectralMeasure volume ((maternFam d ν).f θ))) P' ∧
    ∃ c > 0, Tendsto (fun N => ((mCont d (J + 1) αb2 (ν + d / 2)).R N)⁻¹ ^ ((d : ℝ) - 4) *
      gramDiag ((mCont d (J + 1) αb2 (ν + d / 2)).K N) (mCont d (J + 1) αb2 (ν + d / 2)).a 1) atTop (𝓝 c) := by
  have := maternFam_isFinite (d := d) hν θ
  have hC : 0 < maternCnu d ν * θ.φ ν := mul_pos (maternCnu_pos d hν) (θ.φ_pos ν)
  have hβd : (d : ℝ) < 2 * (ν + d / 2) := by linarith
  have M := matern_contModelPaper (J := J + 1) (d := d) (β := ν + d / 2) (by omega) hJ hJ' hA hC
    (pow_pos θ.α_pos 2) hβd
  rw [← maternFam_f] at M
  have hd : (4 : ℝ) < d := by exact_mod_cast hd4
  obtain ⟨h1, h2, h3⟩ := M.range_interior2 (by simp [mGamma]) hd (matern_mu1' _ _ _ _ J) hZ
  exact ⟨h1, _, h3, h2⟩

end Microergodic

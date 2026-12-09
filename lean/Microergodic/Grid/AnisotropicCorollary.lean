import Mathlib
import Microergodic.Families.AnisotropyD4
import Microergodic.Grid.Corollaries

/-!
# Corollary `cor:familiesfull` (3), known shape, on the grid (`d = 4`)
(paper: appendix, `cor:familiesfull` item 3 "Known shape", combined with Theorem `thm:grid` and Corollary
`cor:matern` for gridded data.)

* `aGrid`: the concrete grid design of `Families.MaternGrid` (`mGrid`) with an arbitrary basis;
* `aniso_gridModelPaperC2`: **`GridModelPaperC2`** for the anisotropic Matérn field with known shape `Ω = BᵀB`
  (basis `b_j = (α_b² + |Bω|²)^{-β-j}`, the grid analogue of `aniso_contModelPaper`);
* `cor_families_aniso_grid`: with `det Ω = 1` (so `‖ẽ_1‖²_σ = ∫_{S³}|By|^{-4}dσ = |S³| = 2π²`,
  `sphInt_equiv_rpow`), `cor_matern_grid_W` gives `G_c = I`, `D_{N,11}/log(1/h) → π²(L/2π)⁴` and
  `√(log(1/h))(α_b² - μ̂^h_1/(βμ̂^h_0) - α²/s) ⇒ N(0, 16π²∫χ⁴/(β²(∫χ²)²))`.
-/

open MeasureTheory GaussianLean Metric Real Filter ProbabilityTheory Matrix
open scoped Topology

namespace Microergodic

set_option linter.unusedSectionVars false

variable {d : ℕ}

/-- **The concrete grid design** of `Families.MaternGrid` with an arbitrary basis `b`. -/
noncomputable def aGrid (d J : ℕ) (b : Fin (J + 1) → Freq d → ℝ) : GridDesign d J :=
  { mGrid d J 1 1 with b := b }

/-- The design conditions do not involve the basis. -/
theorem aGrid_paper (J : ℕ) (b : Fin (J + 1) → Freq d → ℝ) : GridDesignPaper (aGrid d J b) := by
  have P := mGrid_paper (d := d) J 1 1
  exact ⟨P.L_pos, P.K0_pos, P.c_pos, P.c_lt_one, P.h_pos, P.h_tendsto, P.chi_smooth, P.chi_compact, P.chi_cube,
    P.pts_inj, P.pts_cover, P.chi_hit⟩

variable {ν : ℝ}

/-- **The anisotropic Matérn field with known shape satisfies `GridModelPaperC2`** on the grid design `aGrid`. -/
theorem aniso_gridModelPaperC2 {J : ℕ} (hd : 0 < d) (hJ : 4 * J ≤ d) (hJ' : d < 4 * (J + 1)) (hν : 0 < ν)
    (θ : AnisoParam d) {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.det ≠ 0) {s : ℝ} (hs : 0 < s)
    (hshape : θ.Aᵀ * θ.A = s • (Bᵀ * B)) {αb2 : ℝ} (hA : 0 < αb2) :
    GridModelPaperC2 (aGrid d J (aBasis (bEquiv B hB) αb2 J (ν + d / 2))) ((anisoFam d ν).f θ)
      (mMu (maternCnu d ν * θ.φ * s ^ (-(ν + d / 2))) (θ.α ^ 2 / s) αb2 (ν + d / 2) J)
      (aDir (bEquiv B hB) J (ν + d / 2)) (ν + d / 2) (mGamma J) (mGammaR J) := by
  set L := bEquiv B hB
  have hβ : 0 < ν + (d : ℝ) / 2 := by positivity
  have hβd : (d : ℝ) < 2 * (ν + d / 2) := by linarith
  have hC : 0 < maternCnu d ν * θ.φ * s ^ (-(ν + d / 2)) := by
    have := maternCnu_pos d hν; have := θ.φ_pos; positivity
  have hα : 0 < θ.α ^ 2 / s := by have := θ.α_pos; positivity
  have M0 := matern_gridModelPaperC2 hd hJ hJ' hA hC hα hβd
  have hAB0 := mDensity_assAB (d := d) hC hα hA hβ J
  have hG : ContDiffOn ℝ 2 (fun x => mDensity (maternCnu d ν * θ.φ * s ^ (-(ν + d / 2))) (θ.α ^ 2 / s)
      (ν + d / 2) x - ∑ j, mMu (maternCnu d ν * θ.φ * s ^ (-(ν + d / 2))) (θ.α ^ 2 / s) αb2 (ν + d / 2) J j *
        mBasis αb2 J (ν + d / 2) j x) {x | x ≠ 0} :=
    ((mDensity_contDiff (d := d) hα _ _).sub (ContDiff.sum fun j _ => contDiff_const.mul
      (mBasis_contDiff (d := d) hA J _ j))).contDiffOn
  have hAB := assAB_comp_equiv hAB0 hβ.le (by simp only [mGammaR]; positivity) hG L
  have hC2 := aBasis_assC2 hd L hA J hβ
  rw [aniso_f_eq θ hB hs hshape]
  exact
  { design := aGrid_paper J _
    basis := hC2.toAssC
    density := hAB
    d_pos := hd
    two_beta := hβd
    gamma_zero := M0.gamma_zero
    gamma_mono := M0.gamma_mono
    gamma_le := M0.gamma_le
    gammaR := M0.gammaR
    basis_C2 := hC2
    f_C2 := ((mDensity_contDiff hα _ _).comp L.contDiff).contDiffOn }

variable {Ω : ℕ → Type*} {mΩ : ∀ N, MeasurableSpace (Ω N)} {P : (N : ℕ) → Measure (Ω N)}
  [∀ N, IsProbabilityMeasure (P N)]
  {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']

/-- **Corollary `cor:familiesfull` (3), known shape, `d = 4`, for grid data**: `Ω = BᵀB`, `det Ω = 1`,
`AᵀA = sΩ`, `β = ν + 2`, `J = 1`, the concrete grid design `aGrid` with the known-shape basis. Then `G_c = I`,
`D_{N,11}/log(1/h) → π²(L/2π)⁴` and

  `√(log(1/h)) (α_b² - μ̂^h_1/(βμ̂^h_0) - α²/s) ⇒ N(0, 16π²∫χ⁴/(β²(∫χ²)²))`. -/
theorem cor_families_aniso_grid (hν : 0 < ν) (θ : AnisoParam 4) {B : Matrix (Fin 4) (Fin 4) ℝ}
    (hB : B.det ≠ 0) (hΩ : (Bᵀ * B).det = 1) {s : ℝ} (hs : 0 < s) (hshape : θ.Aᵀ * θ.A = s • (Bᵀ * B))
    {αb2 : ℝ} (hA : 0 < αb2)
    (ξ : (N : ℕ) → Ω N → EuclideanSpace ℝ (Fin ((aGrid 4 1 (aBasis (bEquiv B hB) αb2 1 (ν + 2))).n N)))
    (hξ : ∀ N, HasLaw (ξ N) (multivariateGaussian 0
      ((aGrid 4 1 (aBasis (bEquiv B hB) αb2 1 (ν + 2))).S ((anisoFam 4 ν).f θ) N)) (P N))
    {Z : Ω' → ℝ}
    (hZ : HasLaw Z (gaussianReal 0 (16 * π ^ 2 * (∫ x, (aGrid 4 1 (aBasis (bEquiv B hB) αb2 1 (ν + 2))).χ x ^ 4) /
      ((ν + 2) ^ 2 * (∫ x, (aGrid 4 1 (aBasis (bEquiv B hB) αb2 1 (ν + 2))).χ x ^ 2) ^ 2)).toNNReal) P') :
    gridGc (aDir (bEquiv B hB) 1 (ν + 2)) (ν + 2) (mGamma 1) (aGrid 4 1 (aBasis (bEquiv B hB) αb2 1 (ν + 2))).c = 1 ∧
    Tendsto (fun N => gramDiag ((aGrid 4 1 (aBasis (bEquiv B hB) αb2 1 (ν + 2))).K N)
        ((aGrid 4 1 (aBasis (bEquiv B hB) αb2 1 (ν + 2))).a N) 1 /
        Real.log (1 / (aGrid 4 1 (aBasis (bEquiv B hB) αb2 1 (ν + 2))).h N)) atTop
      (𝓝 (π ^ 2 * ((aGrid 4 1 (aBasis (bEquiv B hB) αb2 1 (ν + 2))).L / (2 * π)) ^ 4)) ∧
    TendstoInDistribution
      (fun N ω => √(Real.log (1 / (aGrid 4 1 (aBasis (bEquiv B hB) αb2 1 (ν + 2))).h N)) *
        (αb2 - (aGrid 4 1 (aBasis (bEquiv B hB) αb2 1 (ν + 2))).est N (ξ N ω).ofLp 1 /
          ((ν + 2) * (aGrid 4 1 (aBasis (bEquiv B hB) αb2 1 (ν + 2))).est N (ξ N ω).ofLp 0) - θ.α ^ 2 / s))
      atTop Z P P' := by
  have M := aniso_gridModelPaperC2 (d := 4) (J := 1) (by norm_num) (by norm_num) (by norm_num) hν θ hB hs hshape hA
  have h2 : ν + ((4 : ℕ) : ℝ) / 2 = ν + 2 := by norm_num
  rw [h2] at M
  have hS : sphInt (fun y => dirC (aDir (bEquiv B hB) 1 (ν + 2)) 1 y * dirC (aDir (bEquiv B hB) 1 (ν + 2)) 1 y) =
      2 * π ^ 2 := by
    rw [← sphereArea_four, ← sphInt_equiv_rpow (by norm_num) (bEquiv B hB) (bEquiv_abs_det hB hΩ), sphInt, sphInt]
    congr 1; funext y
    rw [aDir_dirC_sq _ _ y.2]
    norm_num
  exact cor_matern_grid_W M.toW (by simp [mGamma]) hS (matern_mu1 _ _ _ _) ξ hξ hZ

end Microergodic

import Mathlib
import Microergodic.Families.MaternGrid
import Microergodic.Theorem3.ContinuousModel

/-!
# Non-vacuity, part 5: the Matérn model of Theorem `thm:clt` (continuous observation)
(paper: Theorem `thm:clt`, Corollaries `cor:materall`, `cor:matern`)

* `mCont`: the continuous design with the bump taper `mChi`, `L = 2`, `K₀ = 1`, `R_N = N + 1`, Matérn basis;
* `matern_contModelPaper`: **`ContModelPaper`** for the Matérn density and basis, `4J ≤ d < 4(J+1)`, `d < 2β`;
* `matern_contModelPaper_d4`: the setting of Corollary `cor:matern` (`d = 4`, `J = 1`, `β = ν + 2`).
-/

open MeasureTheory GaussianLean Metric Finset Real Filter
open scoped Topology

namespace Microergodic

set_option linter.unusedSectionVars false

variable {d : ℕ}

/-- **The concrete continuous design** with the Matérn basis at `β`. -/
noncomputable def mCont (d J : ℕ) (A β : ℝ) : ContDesign d J where
  L := 2
  K₀ := 1
  R N := (N : ℝ) + 1
  χ := mChi d
  b := mBasis A J β

/-- `χ̂(0) = ∫ χ > 0`. -/
lemma mCont_A_zero (J : ℕ) (A β : ℝ) : (mCont d J A β).A 0 ≠ 0 := by
  have h : (mCont d J A β).A 0 = ((∫ t, mChi d t : ℝ) : ℂ) := by
    simp only [ContDesign.A, paperFT, inner_zero_right, Complex.ofReal_zero, neg_zero, zero_mul,
      Complex.exp_zero, one_mul, mCont]
    exact integral_complex_ofReal
  rw [h, Complex.ofReal_ne_zero]
  exact ((mBump d).integral_pos (μ := volume)).ne'

/-- **Non-vacuity of Theorem `thm:clt`**: the Matérn model with the concrete continuous design satisfies
`ContModelPaper`. -/
theorem matern_contModelPaper {J : ℕ} (hd : 0 < d) (hJ : 4 * J ≤ d) (hJ' : d < 4 * (J + 1))
    {A C0 α2 β : ℝ} (hA : 0 < A) (hC : 0 < C0) (hα : 0 < α2) (hβd : (d : ℝ) < 2 * β) :
    ContModelPaper (mCont d J A β) (mDensity C0 α2 β) (mMu C0 α2 A β J) (mDir J) β (mGamma J)
      (mGammaR J) := by
  have M := matern_gridModelPaperC2 hd hJ hJ' hA hC hα hβd
  exact
  { L_pos := by norm_num [mCont]
    K0_pos := by norm_num [mCont]
    R_pos := fun N => by simp only [mCont]; positivity
    R_tendsto := tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
    chi_smooth := (mBump d).contDiff
    chi_compact := (mBump d).hasCompactSupport
    chi_ne := ⟨0, mCont_A_zero J A β⟩
    basis := M.basis
    density := M.density
    f_even := fun ω => by simp [mDensity]
    basis_C2 := M.basis_C2
    f_diff := M.f_C2.differentiableOn (by norm_num)
    d_pos := hd
    two_beta := hβd
    gamma_zero := M.gamma_zero
    gamma_mono := M.gamma_mono
    gamma_le := M.gamma_le
    gammaR := M.gammaR }

/-- The setting of Corollary `cor:matern`: `d = 4`, `J = 1`, `β = ν + 2`. -/
theorem matern_contModelPaper_d4 {A C0 α2 ν : ℝ} (hA : 0 < A) (hC : 0 < C0) (hα : 0 < α2) (hν : 0 < ν) :
    ContModelPaper (mCont 4 1 A (ν + 2)) (mDensity C0 α2 (ν + 2)) (mMu C0 α2 A (ν + 2) 1) (mDir 1) (ν + 2)
      (mGamma 1) (mGammaR 1) :=
  matern_contModelPaper (by norm_num) (by norm_num) (by norm_num) hA hC hα (by push_cast; linarith)

/-- **Non-vacuity of Theorem `thm:unknownbeta`**: the Matérn model satisfies `ContModelD` (Assumptions
`ass:A`–`ass:D` for the continuous design, compatibility). -/
theorem matern_contModelD {J : ℕ} (hd : 0 < d) (hJ : 4 * J ≤ d) (hJ' : d < 4 * (J + 1))
    {A C0 α2 β : ℝ} (hA : 0 < A) (hC : 0 < C0) (hα : 0 < α2) (hβd : (d : ℝ) < 2 * β) :
    ContModelD (mCont d J A β) (mDensity C0 α2 β) (mMu C0 α2 A β J) (mFam A J) (mDirF J) (mEll J)
      (Set.Ioi 0) β (mGamma J) (mGammaR J) where
  model := matern_contModelPaper hd hJ hJ' hA hC hα hβd
  assD := mFamily_assD hd hA J (by have h0 : (0 : ℝ) < d := (by exact_mod_cast hd); linarith)
  compat := rfl

end Microergodic

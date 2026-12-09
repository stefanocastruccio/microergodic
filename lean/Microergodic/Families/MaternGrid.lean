import Mathlib
import Microergodic.Families.MaternAssumptionD

/-!
# Non-vacuity, part 4: a concrete grid design and the Matérn model of Theorem `thm:grid`(b)
(paper: Section `sec:grid`, Theorem `thm:grid`; Corollaries `cor:materall`, `cor:matern`,
`cor:materbeta`)

* `mChi`: the taper, a smooth bump at `0` (`= 1` on `|x| ≤ 1/2`, support the open unit ball); `L = 2`, `K₀ = 1`,
  `c = 1/2`, `h_N = 1/(N+1)`, and all grid points of `h_N ℤ^d` in `{χ ≠ 0}` observed (`mGrid`);
* `mGrid_paper`: **`GridDesignPaper`** for this design;
* `matern_gridModelPaperC2`, `matern_gridModelD`: **the Matérn model** — density `C₀(α² + |ω|²)^{-β}`, basis
  `(α_b² + |ω|²)^{-β-j}`, `j ≤ J`, `4J ≤ d < 4(J+1)` (`J = ⌊d/4⌋`), `d < 2β`, family on `𝓑 = (0, ∞)`, `ℓ_j = 0` —
  satisfies `GridModelPaperC2` and `GridModelD` (Assumptions `ass:A`–`ass:D`, compatibility);
* `matern_gridModelD_d4`: the instance of Corollaries `cor:matern`/`cor:materbeta` (`d = 4`, `J = 1`, `β = ν + 2`).
-/

open MeasureTheory GaussianLean Metric Finset Real Filter
open scoped Topology

namespace Microergodic

set_option linter.unusedSectionVars false

variable {d : ℕ}

/-- The bump used as taper. -/
noncomputable def mBump (d : ℕ) : ContDiffBump (0 : Freq d) := ⟨1 / 2, 1, by norm_num, by norm_num⟩

/-- The taper `χ`. -/
noncomputable def mChi (d : ℕ) : Freq d → ℝ := mBump d

/-- `h_N = 1/(N+1)`. -/
noncomputable def mH (N : ℕ) : ℝ := 1 / ((N : ℝ) + 1)

lemma mChi_ne_zero_norm {x : Freq d} (hx : mChi d x ≠ 0) : ‖x‖ < 1 := by
  have : x ∈ Function.support (mChi d) := hx
  rw [mChi, ContDiffBump.support_eq] at this
  simpa [mBump] using this

/-- The observed index set `{m : χ(h_N m) ≠ 0}` is finite. -/
lemma mPts_finite (N : ℕ) : {m : Fin d → ℤ | mChi d (gridPt (mH N) m) ≠ 0}.Finite := by
  refine (Set.finite_Icc (fun _ => -((N : ℤ) + 1)) (fun _ => (N : ℤ) + 1)).subset fun m hm => ?_
  have hn := mChi_ne_zero_norm hm
  have hN : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hi : ∀ i, |(m i : ℝ)| < (N : ℝ) + 1 := by
    intro i
    have h1 := PiLp.norm_apply_le (gridPt (mH N) m) i
    rw [latticePt_apply, mH, Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity)] at h1
    have h2 : 1 / ((N : ℝ) + 1) * |(m i : ℝ)| < 1 := h1.trans_lt hn
    rw [div_mul_eq_mul_div, one_mul, div_lt_one hN] at h2
    exact h2
  constructor <;> intro i <;> have := abs_lt.1 (hi i)
  · show -((N : ℤ) + 1) ≤ m i
    have : (-((N : ℝ) + 1)) < (m i : ℝ) := this.1
    exact_mod_cast this.le
  · show m i ≤ (N : ℤ) + 1
    have : (m i : ℝ) < (N : ℝ) + 1 := this.2
    exact_mod_cast this.le

/-- **The concrete grid design** with the Matérn basis at `β`. -/
noncomputable def mGrid (d J : ℕ) (A β : ℝ) : GridDesign d J where
  L := 2
  K₀ := 1
  c := 1 / 2
  h := mH
  n N := (mPts_finite (d := d) N).toFinset.card
  pts N i := ((mPts_finite (d := d) N).toFinset.equivFin.symm i : Fin d → ℤ)
  χ := mChi d
  b := mBasis A J β

/-- **The grid design satisfies the paper's design conditions.** -/
theorem mGrid_paper (J : ℕ) (A β : ℝ) : GridDesignPaper (mGrid d J A β) where
  L_pos := by norm_num [mGrid]
  K0_pos := by norm_num [mGrid]
  c_pos := by norm_num [mGrid]
  c_lt_one := by norm_num [mGrid]
  h_pos N := by simp only [mGrid, mH]; positivity
  h_tendsto := by show Tendsto mH atTop (𝓝 0); exact tendsto_one_div_add_atTop_nhds_zero_nat
  chi_smooth := (mBump d).contDiff
  chi_compact := (mBump d).hasCompactSupport
  chi_cube := by
    refine ⟨WithLp.toLp 2 (fun _ => -1), fun x hx => ?_⟩
    change x ∈ tsupport (mBump d) at hx
    rw [ContDiffBump.tsupport_eq, mem_closedBall_zero_iff] at hx
    intro i
    have h1 := (PiLp.norm_apply_le x i).trans hx
    rw [Real.norm_eq_abs, abs_le] at h1
    simp only [mGrid, mBump] at h1 ⊢
    constructor <;> (try simp) <;> linarith [h1.1, h1.2]
  pts_inj N := by
    intro i j h
    exact (mPts_finite (d := d) N).toFinset.equivFin.symm.injective (Subtype.ext h)
  pts_cover N m hm := by
    have hmem : m ∈ (mPts_finite (d := d) N).toFinset := by
      simp only [Set.Finite.mem_toFinset, Set.mem_setOf_eq]; exact hm
    exact ⟨(mPts_finite (d := d) N).toFinset.equivFin ⟨m, hmem⟩, by simp [mGrid]⟩
  chi_hit N := by
    refine ⟨0, ?_⟩
    have h0 : gridPt (mH N) (0 : Fin d → ℤ) = 0 := by
      ext i; simp [latticePt_apply]
    simp only [mGrid]
    rw [h0, mChi, (mBump d).one_of_mem_closedBall (by simp [mBump])]
    exact one_ne_zero

/-- **The Matérn model of Theorem `thm:grid`(a) with `C²` regularity.** -/
theorem matern_gridModelPaperC2 {J : ℕ} (hd : 0 < d) (hJ : 4 * J ≤ d) (hJ' : d < 4 * (J + 1))
    {A C0 α2 β : ℝ} (hA : 0 < A) (hC : 0 < C0) (hα : 0 < α2) (hβd : (d : ℝ) < 2 * β) :
    GridModelPaperC2 (mGrid d J A β) (mDensity C0 α2 β) (mMu C0 α2 A β J) (mDir J) β (mGamma J)
      (mGammaR J) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hβ : 0 < β := by linarith
  have hJr : 4 * (J : ℝ) ≤ d := by exact_mod_cast hJ
  have hJr' : (d : ℝ) < 4 * ((J : ℝ) + 1) := by exact_mod_cast hJ'
  have hC2 := mBasis_assC2 (d := d) hd hA J hβ
  exact
  { design := mGrid_paper J A β
    basis := hC2.toAssC
    density := mDensity_assAB hC hα hA hβ J
    d_pos := hd
    two_beta := hβd
    gamma_zero := by simp [mGamma]
    gamma_mono := fun i j h => by
      simp only [mGamma]
      have : ((i : ℕ) : ℝ) < (j : ℕ) := by exact_mod_cast h
      linarith
    gamma_le := fun j => by
      have : ((j : ℕ) : ℝ) ≤ J := by exact_mod_cast Nat.lt_succ_iff.1 j.2
      simp only [mGamma]; linarith
    gammaR := by simp only [mGammaR]; linarith
    basis_C2 := hC2
    f_C2 := (mDensity_contDiff hα C0 β).contDiffOn }

/-- **Non-vacuity of Theorem `thm:grid`(b)**: the Matérn model (`J = ⌊d/4⌋`, `d < 2β`, any `α_b > 0`) with the
concrete grid design satisfies `GridModelD` (Assumptions `ass:A`–`ass:D` and compatibility). -/
theorem matern_gridModelD {J : ℕ} (hd : 0 < d) (hJ : 4 * J ≤ d) (hJ' : d < 4 * (J + 1))
    {A C0 α2 β : ℝ} (hA : 0 < A) (hC : 0 < C0) (hα : 0 < α2) (hβd : (d : ℝ) < 2 * β) :
    GridModelD (mGrid d J A β) (mDensity C0 α2 β) (mMu C0 α2 A β J) (mFam A J) (mDirF J) (mEll J)
      (Set.Ioi 0) β (mGamma J) (mGammaR J) where
  model := matern_gridModelPaperC2 hd hJ hJ' hA hC hα hβd
  assD := mFamily_assD hd hA J (by have h0 : (0 : ℝ) < d := (by exact_mod_cast hd); linarith)
  compat := rfl

/-- The setting of Corollaries `cor:matern`/`cor:materbeta`: `d = 4`, `J = 1`, `β = ν + 2`, `ν > 0`. -/
theorem matern_gridModelD_d4 {A C0 α2 ν : ℝ} (hA : 0 < A) (hC : 0 < C0) (hα : 0 < α2) (hν : 0 < ν) :
    GridModelD (mGrid 4 1 A (ν + 2)) (mDensity C0 α2 (ν + 2)) (mMu C0 α2 A (ν + 2) 1) (mFam A 1)
      (mDirF 1) (mEll 1) (Set.Ioi 0) (ν + 2) (mGamma 1) (mGammaR 1) :=
  matern_gridModelD (by norm_num) (by norm_num) (by norm_num) hA hC hα (by push_cast; linarith)

/-- In the `d = 4` instance, `μ₁ = -μ₀β(α² - α_b²)` (Corollary `cor:matern`). -/
lemma matern_mu1 (C0 α2 A β : ℝ) :
    mMu C0 α2 A β 1 1 = -(mMu C0 α2 A β 1 0) * β * (α2 - A) := by
  simp [mMu, mwc]

end Microergodic

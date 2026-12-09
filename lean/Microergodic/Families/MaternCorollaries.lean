import Mathlib
import Microergodic.Families.MaternContinuous
import Microergodic.Theorem4.UnknownSmoothness

/-!
# Corollaries `cor:matern` and `cor:materbeta` for the Matérn field itself
(paper: Corollaries `cor:matern`, `cor:materbeta`)

The explicit corollaries `cor_matern_explicit` (TCFMatern) and `cor_materbeta_explicit` (TUFinal) are
instantiated at the Matérn witnesses (`matern_contModelPaper_d4`, `matern_contModelD`), with the concrete
continuous design `mCont 4 1 A (ν + 2)` (bump taper on the unit ball, `L = 2`, so `ChiCube` holds), and with
`ChiCube`, `IsoDir`, `hiso`, `γ₁ = 2`, `μ₁ = -μ₀β(α² - α_b²)` and `MeasOffB` all proved.
The only hypotheses are the paper's: `d = 4`, `α_b² = A > 0`, `C₀ > 0`, `α² > 0`, `ν > 0`.
-/

open MeasureTheory GaussianLean Metric Real Filter ProbabilityTheory
open scoped Topology

namespace Microergodic

set_option linter.unusedSectionVars false

/-- The Matérn spectral measure is finite (`d = 4 < 2β`). -/
lemma matern_isFinite {A C0 α2 ν : ℝ} (hA : 0 < A) (hC : 0 < C0) (hα : 0 < α2) (hν : 0 < ν) :
    IsFiniteMeasure (spectralMeasure volume (mDensity (d := 4) C0 α2 (ν + 2))) :=
  isFiniteMeasure_spectralMeasure volume
    ((matern_contModelPaper_d4 hA hC hα hν).density.integrable (by push_cast; linarith))

/-- The concrete design's taper lives in the cube `[-1, 1]^4` of side `L = 2`. -/
lemma mCont_chiCube (A β : ℝ) : ChiCube (mCont 4 1 A β) := by
  refine ⟨WithLp.toLp 2 (fun _ => -1), fun x hx => ?_⟩
  have hx' : x ∈ closedBall (0 : Freq 4) 1 := by
    have h := (mBump 4).tsupport_eq
    simp only [mCont, mChi] at hx
    rw [h] at hx
    simpa [mBump] using hx
  have hn : ‖x‖ ≤ 1 := by simpa using hx'
  intro i
  have hi : |x i| ≤ 1 := by
    have := PiLp.norm_apply_le x i
    rw [Real.norm_eq_abs] at this
    linarith
  simp only [mCont]
  constructor <;> linarith [abs_le.mp hi]

/-- `MeasOffB` for the Matérn basis family: it is jointly measurable in `(β', ω)`. -/
lemma mFam_measOffB (A : ℝ) : MeasOffB (mFam (d := 4) A 1) (Set.Ioi 0) := by
  intro j
  simp only [mFam, mBasis]
  fun_prop

/-- **Corollary `cor:matern` for the Matérn field** (`d = 4`, `J = 1`, `β = ν + 2`, `α_b² = A`):
`g = 1`, `κ = κ_χ`, the Gram-diagonal rate, and the explicit CLT
`√(log R_N) (α_b² - μ̂₁/(β μ̂₀) - α²) ⇒ N(0, 16π²∫χ⁴ / (β²(∫χ²)²))`. -/
theorem cor_matern_matern {A C0 α2 ν : ℝ} (hA : 0 < A) (hC : 0 < C0) (hα : 0 < α2) (hν : 0 < ν)
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P'] {Z : Ω' → ℝ}
    (hZ : HasLaw Z (gaussianReal 0 (16 * π ^ 2 * (∫ x, (mCont 4 1 A (ν + 2)).χ x ^ 4) /
      ((ν + 2) ^ 2 * (∫ x, (mCont 4 1 A (ν + 2)).χ x ^ 2) ^ 2)).toNNReal) P') :
    haveI := matern_isFinite hA hC hα hν
    contG (mDir (d := 4) 1) (mGamma 1) = 1 ∧
    (mCont 4 1 A (ν + 2)).kappa = kappaChi (mCont 4 1 A (ν + 2)).χ (mCont 4 1 A (ν + 2)).L ∧
    Tendsto (fun N => gramDiag ((mCont 4 1 A (ν + 2)).K N) (mCont 4 1 A (ν + 2)).a 1 /
        Real.log ((mCont 4 1 A (ν + 2)).R N)) atTop
      (𝓝 (π ^ 2 * ((mCont 4 1 A (ν + 2)).L / (2 * π)) ^ 4)) ∧
    TendstoInDistribution
      (fun N ω => √(Real.log ((mCont 4 1 A (ν + 2)).R N)) *
        (A - (mCont 4 1 A (ν + 2)).est (spectralMeasure volume (mDensity C0 α2 (ν + 2))) N ω 1 /
          ((ν + 2) * (mCont 4 1 A (ν + 2)).est (spectralMeasure volume (mDensity C0 α2 (ν + 2))) N ω 0)
          - α2))
      atTop Z (fun _ => gaussianField (spectralMeasure volume (mDensity C0 α2 (ν + 2)))) P' :=
  haveI := matern_isFinite hA hC hα hν
  cor_matern_explicit (matern_contModelPaper_d4 hA hC hα hν) (by simp [mGamma])
    (mCont_chiCube A _) (fun _ _ => rfl) (matern_mu1 C0 α2 A (ν + 2)) hZ

/-- **Corollary `cor:materbeta` for the Matérn field** (`d = 4`, `J = 1`, `β = ν + 2` unknown, `α_b² = A`):
the one-step estimator with plug-in `β̂` satisfies the same explicit CLT. -/
theorem cor_materbeta_matern {A C0 α2 ν : ℝ} (hA : 0 < A) (hC : 0 < C0) (hα : 0 < α2) (hν : 0 < ν)
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P'] {Z : Ω' → ℝ}
    (hZ : HasLaw Z (gaussianReal 0 (16 * π ^ 2 * (∫ x, (mCont 4 1 A (ν + 2)).χ x ^ 4) /
      ((ν + 2) ^ 2 * (∫ x, (mCont 4 1 A (ν + 2)).χ x ^ 2) ^ 2)).toNNReal) P') :
    haveI := matern_isFinite hA hC hα hν
    TendstoInDistribution
      (fun N ω => √(Real.log ((mCont 4 1 A (ν + 2)).R N)) *
        (A - (mCont 4 1 A (ν + 2)).muHat (mFam A 1) (spectralMeasure volume (mDensity C0 α2 (ν + 2)))
            ((mCont 4 1 A (ν + 2)).pilotLP (spectralMeasure volume (mDensity C0 α2 (ν + 2)))) N ω 1 /
          ((mCont 4 1 A (ν + 2)).betaHat (mFam A 1) (spectralMeasure volume (mDensity C0 α2 (ν + 2)))
              ((mCont 4 1 A (ν + 2)).pilotLP (spectralMeasure volume (mDensity C0 α2 (ν + 2)))) N ω *
            (mCont 4 1 A (ν + 2)).muHat (mFam A 1) (spectralMeasure volume (mDensity C0 α2 (ν + 2)))
              ((mCont 4 1 A (ν + 2)).pilotLP (spectralMeasure volume (mDensity C0 α2 (ν + 2)))) N ω 0)
          - α2))
      atTop Z (fun _ => gaussianField (spectralMeasure volume (mDensity C0 α2 (ν + 2)))) P' :=
  haveI := matern_isFinite hA hC hα hν
  cor_materbeta_explicit
    (matern_contModelD (d := 4) (J := 1) (by norm_num) (by norm_num) (by norm_num) hA hC hα
      (by push_cast; linarith))
    (mFam_measOffB A) ⟨1, fun _ _ => rfl⟩ (by simp [mGamma]) (mCont_chiCube A _)
    (fun _ _ => rfl) (matern_mu1 C0 α2 A (ν + 2)) hZ

end Microergodic

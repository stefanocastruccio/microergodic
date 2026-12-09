import Mathlib
import Microergodic.Theorem4.PilotDesignFacts
import GaussianLean.Moments.LogSquare

/-!
# `log|X_k|² ∈ L²` (the field `memLp` of `PilotCore` / `RatioPilotCore`)
(paper: proof of Lemma `lem:pilot`, "Stochastic part": "`sup_k E G_k(ξ_k)² < ∞`")

The general facts (`memLp_log_sq_gaussianReal`, `memLp_log_sq_of_hasGaussianLaw`, `memLp_log_sq_add_sq`) are in
`GaussianLean/Moments/LogSquare.lean`. Here:

* `ContModelPaper.memLp_logX`: `log|X_k|² ∈ L²` for **every** `k` (no non-degeneracy needed: the real and imaginary
  parts of `X_k` are real Gaussian variables).
-/

open MeasureTheory ProbabilityTheory Filter Set GaussianLean
open scoped Real Topology NNReal ENNReal
namespace Microergodic
set_option linter.unusedSectionVars false

variable {d J : ℕ}

namespace ContModelPaper

variable {D : ContDesign d J} {f : Freq d → ℝ} {μ : Fin (J + 1) → ℝ} {e : Fin (J + 1) → Freq d → ℝ}
  {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR : ℝ} (M : ContModelPaper D f μ e β γ γR)
include M

variable [IsFiniteMeasure (spectralMeasure volume f)]

/-- `Re X_k`, `Im X_k` are real Gaussian variables. -/
lemma hasGaussianLaw_reIm_one (k : Fin d → ℤ) (b : Bool) :
    HasGaussianLaw (fun ω => reIm (D.X (spectralMeasure volume f) k ω) b)
      (gaussianField (spectralMeasure volume f)) := by
  classical
  have h := M.hasGaussianLaw_reIm {k}
  exact h.eval (X := fun (p : ({k} : Finset (Fin d → ℤ)) × Bool) ω =>
    reIm (D.X (spectralMeasure volume f) p.1 ω) p.2) (⟨k, Finset.mem_singleton_self k⟩, b)
/-- **`log|X_k|² ∈ L²`** for every `k` (field `memLp` of `PilotCore`, `RatioPilotCore`). -/
theorem memLp_logX (k : Fin d → ℤ) :
    MemLp (D.logX (spectralMeasure volume f) k) 2 (gaussianField (spectralMeasure volume f)) := by
  have h := memLp_log_sq_add_sq (M.hasGaussianLaw_reIm_one k true) (M.hasGaussianLaw_reIm_one k false)
  have e : D.logX (spectralMeasure volume f) k = fun ω =>
      Real.log (reIm (D.X (spectralMeasure volume f) k ω) true ^ 2 +
        reIm (D.X (spectralMeasure volume f) k ω) false ^ 2) := by
    funext ω; rw [ContDesign.logX, Complex.sq_norm, Complex.normSq_apply]; simp [reIm, sq]
  rw [e]; exact h
end ContModelPaper

end Microergodic

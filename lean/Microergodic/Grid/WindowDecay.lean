import Mathlib
import Microergodic.Grid.QuadFormBounds
import GaussianLean.Tapers.DiscreteTaper

/-!
# The window decay for the paper's grid design (`GridWindowFacts.window_decay`)
(paper: Section `app:grid`, Lemma `lem:disctaper`, second claim)

Because the observed points are distinct and contain every grid point where `χ ≠ 0` (`pts_inj`, `pts_cover`),
the grid window `T_N` is the full lattice sum `T_h[χ]` (`GridDesign.T_eq_latticeFT`), whose decay is
`latticeFT_sq_le_perWeight` (summation by parts; no Poisson summation needed).
-/

open MeasureTheory Filter GaussianLean
open scoped Real Topology ContDiff RealInnerProductSpace

namespace Microergodic

variable {d J : ℕ}

theorem GridDesign.T_eq_latticeFT {D : GridDesign d J} (P : GridDesignPaper D) (N : ℕ) (ξ : Freq d) :
    D.T N ξ = latticeFT D.χ (D.h N) ξ := by
  classical
  set F : (Fin d → ℤ) → ℂ := fun m => ((D.h N ^ d * D.χ (latticePt d (D.h N) m) : ℝ) : ℂ) *
    Complex.exp (Complex.I * (⟪ξ, latticePt d (D.h N) m⟫ : ℂ))
  have hz : ∀ m ∉ Finset.image (D.pts N) Finset.univ, F m = 0 := by
    intro m hm
    by_contra hne
    have hχ : D.χ (gridPt (D.h N) m) ≠ 0 := by
      intro h0; apply hne; simp only [F]; rw [show latticePt d (D.h N) m = gridPt (D.h N) m from rfl, h0]
      simp
    obtain ⟨i, hi⟩ := P.pts_cover N m hχ
    exact hm (Finset.mem_image.2 ⟨i, Finset.mem_univ _, hi⟩)
  rw [latticeFT, show (∑' m, ((D.h N ^ d * D.χ (latticePt d (D.h N) m) : ℝ) : ℂ) *
      Complex.exp (Complex.I * (⟪ξ, latticePt d (D.h N) m⟫ : ℂ))) = ∑' m, F m from rfl,
    tsum_eq_sum hz, Finset.sum_image (fun i _ j _ hij => P.pts_inj N hij)]
  rfl

/-- **`window_decay`** for the paper's design. -/
theorem GridDesignPaper.window_decay {D : GridDesign d J} (P : GridDesignPaper D) :
    ∀ M : ℝ, (d : ℝ) < M → ∃ C ≥ 0, ∀ᶠ N in atTop, ∀ ξ : Freq d,
      ‖D.T N ξ‖ ^ 2 ≤ C * perWeight d (2 * π / D.h N) M ξ := by
  intro M hM
  obtain ⟨C, hC, hb⟩ := latticeFT_sq_le_perWeight P.chi_smooth P.chi_compact hM
  refine ⟨C, hC, ?_⟩
  filter_upwards [P.h_tendsto.eventually (ge_mem_nhds one_pos)] with N hN ξ
  rw [GridDesign.T_eq_latticeFT P N ξ]
  exact hb (D.h N) (P.h_pos N) hN ξ

end Microergodic

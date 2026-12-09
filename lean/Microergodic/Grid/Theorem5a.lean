import Mathlib
import Microergodic.Grid.Theorem5aLocGrad

/-!
# Theorem `thm:grid`(a) with the model hypotheses only
(paper: Theorem `thm:grid`(a); Section `app:grid`)

`thm_grid_a_TH` (`Microergodic/Grid/RhoLimit.lean`) takes the model `GridModelPaper` and the grid hypotheses `GridLocGrad`. Here
`GridLocGrad` is proved for the paper's model with the `C²` regularity of Assumptions `ass:B`–`ass:C`
(`GridModelPaperC2`): `locstat` (`GridModelPaper.locstat_of_C2`, `Microergodic/Grid/Theorem5aLocGrad.lean`) and `reg_grad`
(`GridModelPaper.reg_grad_of_C2`, `Microergodic/Grid/Theorem5aLocGrad.lean`), so that `thm_grid_a_full` has the model hypotheses only.
-/

open MeasureTheory ProbabilityTheory Filter Matrix GaussianLean
open scoped Real Topology

namespace Microergodic

variable {d J : ℕ}

namespace GridModelPaper

variable {D : GridDesign d J} {f : Freq d → ℝ} {μ : Fin (J + 1) → ℝ} {e : Fin (J + 1) → Freq d → ℝ}
  {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR : ℝ} (M : GridModelPaper D f μ e β γ γR)
include M

/-- **`locstat` of `GridLocGrad`** (uniform Lemma `lem:locstat`) for the model with the `C²` regularity. -/
theorem locstat_of_C2 (H : AssC2 D.b e β γ γR) (hf : ContDiffOn ℝ 2 f {ω : Freq d | 1 < ‖ω‖}) :
    ∃ Ms C : ℝ, (d : ℝ) < Ms ∧ ∀ N, ∀ k ∈ D.K N, ∀ l ∈ D.K N,
      |rSq (D.S f N) (D.w N) k l - rhoChiSq D.χ D.L (l - k)| ≤
        C * (1 + ‖latticePt d (2 * π / D.L) (l - k)‖) ^ (-Ms) * (1 + ‖latticePt d (2 * π / D.L) k‖)⁻¹ := by
  obtain ⟨K, hK⟩ := M.locstat_ev H hf
  set w : (Fin d → ℤ) × (Fin d → ℤ) → ℝ := fun p =>
    (1 + ‖latticePt d (2 * π / D.L) (p.2 - p.1)‖) ^ (-((d : ℝ) + 1)) * (1 + ‖latticePt d (2 * π / D.L) p.1‖)⁻¹
  have hw : ∀ N, ∀ p ∈ D.K N ×ˢ D.K N, 0 < w p := fun N p _ => by simp only [w]; positivity
  have hev : ∀ᶠ N in atTop, ∀ p ∈ D.K N ×ˢ D.K N,
      |rSq (D.S f N) (D.w N) p.1 p.2 - rhoChiSq D.χ D.L (p.2 - p.1)| ≤ K * w p := by
    filter_upwards [hK] with N hN p hp
    obtain ⟨hk, hl⟩ := Finset.mem_product.1 hp
    refine (hN p.1 hk p.2 hl).trans (le_of_eq ?_)
    simp only [w]; ring
  obtain ⟨C, hC⟩ := forall_of_eventually_bound (fun N => D.K N ×ˢ D.K N)
    (fun N p => rSq (D.S f N) (D.w N) p.1 p.2 - rhoChiSq D.χ D.L (p.2 - p.1)) w hw hev
  refine ⟨(d : ℝ) + 1, C, by linarith, fun N k hk l hl => ?_⟩
  refine (hC N (k, l) (Finset.mem_product.2 ⟨hk, hl⟩)).trans (le_of_eq ?_)
  simp only [w]; ring

end GridModelPaper

/-- **`GridLocGrad` for the paper's model with the `C²` regularity** (`GridModelPaperC2`). -/
theorem GridModelPaperC2.gridLocGrad {D : GridDesign d J} {f : Freq d → ℝ} {μ : Fin (J + 1) → ℝ}
    {e : Fin (J + 1) → Freq d → ℝ} {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR : ℝ}
    (M : GridModelPaperC2 D f μ e β γ γR) : GridLocGrad D f γ where
  locstat := M.toGridModelPaper.locstat_of_C2 M.basis_C2 M.f_C2
  reg_grad := M.toGridModelPaper.reg_grad_of_C2 M.basis_C2

/-- **Theorem `thm:grid`(a) with the model hypotheses only.** Under the paper's model `GridModelPaperC2`
(design, Assumptions `ass:A`–`ass:C` with the `C²` regularity of the basis and of `f` on `{|ω| > 1}`, exponents),
`G_c` is positive definite and `D_N^{1/2}(μ̂^h_N - μ) ⇒ N(0, μ₀² κ_χ G_c⁻¹)`. -/
theorem thm_grid_a_full (D : GridDesign d J) (f : Freq d → ℝ) (μ : Fin (J + 1) → ℝ)
    (e : Fin (J + 1) → Freq d → ℝ) (β : ℝ) (γ : Fin (J + 1) → ℝ) (γR : ℝ)
    (M : GridModelPaperC2 D f μ e β γ γR)
    {Ω : ℕ → Type*} {mΩ : ∀ N, MeasurableSpace (Ω N)} {P : (N : ℕ) → Measure (Ω N)}
    [∀ N, IsProbabilityMeasure (P N)]
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    (ξ : (N : ℕ) → Ω N → EuclideanSpace ℝ (Fin (D.n N)))
    (hξ : ∀ N, HasLaw (ξ N) (multivariateGaussian 0 (D.S f N)) (P N))
    {Y : Ω' → EuclideanSpace ℝ (Fin (J + 1))}
    (hY : HasLaw Y (multivariateGaussian 0
      ((μ 0 ^ 2 * kappaChi D.χ D.L) • (gridGc e β γ D.c)⁻¹)) P') :
    (gridGc e β γ D.c).PosDef ∧
    TendstoInDistribution
      (fun N ω => Matrix.toEuclideanCLM (𝕜 := ℝ) (sqrtD (D.K N) (D.a N))
        (WithLp.toLp 2 (D.est N (ξ N ω).ofLp) - WithLp.toLp 2 μ))
      atTop Y P P' :=
  thm_grid_a_TH D f μ e β γ γR M.toGridModelPaper M.gridLocGrad ξ hξ hY

end Microergodic

import Mathlib
import Microergodic.Grid.C1C3
import Microergodic.Grid.WindowFacts

/-!
# Theorem `thm:grid`(a) for the paper's model with (C1), (C3) discharged
(paper: Theorem `thm:grid`(a); Section `app:grid`)

`GridAnalyticInputsW` is `GridAnalyticInputs` without the fields `C1` and `C3`: these are proved for the model
(`GridModelPaper.C1_of_window`, `GridModelPaper.C3_of_window` from `GridModelPaper.gridWindowFacts`, i.e. Lemma
`lem:disctaper` by summation by parts, Lemma `lem:alias` + Peetre, and `B^h_0(k) ≥ c|k|^{-2β}` by Riemann sums and
Fourier inversion).
-/

open MeasureTheory ProbabilityTheory Filter Matrix GaussianLean
open scoped Real Topology

namespace Microergodic

variable {d J : ℕ}

/-- The remaining analytic inputs ((C1) and (C3) are proved). -/
structure GridAnalyticInputsW (D : GridDesign d J) (f : Freq d → ℝ) (μ : Fin (J + 1) → ℝ)
    (e : Fin (J + 1) → Freq d → ℝ) (β : ℝ) (γ : Fin (J + 1) → ℝ) (γR : ℝ) : Prop where
  diag_rate : ∀ j, ∃ c > 0, ∀ᶠ N in atTop,
    c * (if γ j < d / 2 then D.h N ^ (2 * γ j - d) else Real.log (1 / D.h N)) ≤ gramDiag (D.K N) (D.a N) j
  normGram_tendsto : Tendsto (fun N => normGram (D.K N) (D.a N)) atTop (𝓝 (gridGc e β γ D.c))
  loc_rowSum : ∃ ρ, ∀ N, ∀ k ∈ D.K N, locRowSum (D.S f N) (D.w N) (D.K N) k ≤ ρ
  loc_eps_decay : ∃ η₂ : (Fin d → ℤ) → ℝ, Tendsto η₂ cofinite (𝓝 0) ∧ ∀ N, ∀ k ∈ D.K N,
    ∑ l ∈ D.K N, (rSq (D.S f N) (D.w N) k l + pSq (D.S f N) (D.w N) k l) *
      |epsC (D.S f N) (D.w N) (D.B0 N) (μ 0) l| ≤ η₂ k
  step2_symm : ∀ t, Tendsto (fun N => ∑ k ∈ D.K N, ∑ l ∈ D.K N, rSq (D.S f N) (D.w N) k l *
      (uW (D.K N) (D.a N) t k - uW (D.K N) (D.a N) t l) ^ 2) atTop (𝓝 0)
  step2_complete : ∀ t, Tendsto (fun N => ∑ k ∈ D.K N, uW (D.K N) (D.a N) t k ^ 2 *
      |∑ l ∈ D.K N, rSq (D.S f N) (D.w N) k l - kappaChi D.χ D.L|) atTop (𝓝 0)
  step2_conj : ∀ t, Tendsto (fun N => ∑ k ∈ D.K N, ∑ l ∈ D.K N, |uW (D.K N) (D.a N) t k| *
      |uW (D.K N) (D.a N) t l| * pSq (D.S f N) (D.w N) k l) atTop (𝓝 0)

/-- The model and `GridAnalyticInputsW` give `GridAnalyticInputs`. -/
theorem GridModelPaper.toAnalyticInputs {D : GridDesign d J} {f : Freq d → ℝ} {μ : Fin (J + 1) → ℝ}
    {e : Fin (J + 1) → Freq d → ℝ} {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR : ℝ}
    (M : GridModelPaper D f μ e β γ γR) (A : GridAnalyticInputsW D f μ e β γ γR) :
    GridAnalyticInputs D f μ e β γ γR where
  C1 := M.C1_of_window M.gridWindowFacts
  C3 := M.C3_of_window M.gridWindowFacts
  diag_rate := A.diag_rate
  normGram_tendsto := A.normGram_tendsto
  loc_rowSum := A.loc_rowSum
  loc_eps_decay := A.loc_eps_decay
  step2_symm := A.step2_symm
  step2_complete := A.step2_complete
  step2_conj := A.step2_conj

/-- **Theorem `thm:grid`(a) for the paper's model**, with (C1) and (C3) proved. -/
theorem thm_grid_a_paper_W (D : GridDesign d J) (f : Freq d → ℝ) (μ : Fin (J + 1) → ℝ)
    (e : Fin (J + 1) → Freq d → ℝ) (β : ℝ) (γ : Fin (J + 1) → ℝ) (γR : ℝ)
    (M : GridModelPaper D f μ e β γ γR) (A : GridAnalyticInputsW D f μ e β γ γR)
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
  thm_grid_a_paper D f μ e β γ γR M (M.toAnalyticInputs A) ξ hξ hY

end Microergodic

import Mathlib
import Microergodic.Grid.Theorem5aReduction
import GaussianLean.PeriodogramRegression.TaperedQuadForms

/-!
# Theorem `thm:grid`(a): the positivity inputs `mu0_ne`, `B0_ne`, `var_pos`, `regressor_bdd`
(paper: Section `app:grid`, "Representation", item 2 of "Uniform versions", "Regressors and
remainder"; Assumptions `ass:A`, `ass:C`)

`B^h_j(k) = ∫ b_j(ω) Q_k(ω) dω` with the nonnegative window `Q_k = wQ (gridWeights …)` (`gridB_eq_integral`).
Hence:
* `B^h_0(k) > 0` and `v^h_k > 0` as soon as `b_0 > 0`, `f > 0` (Assumptions `ass:A`, `ass:C`), the grid points are
  distinct and the taper does not vanish at every observed point (`gridB_pos`);
* `|a^h_j(k)| ≤ A` whenever `|b_j| ≤ A b_0` (`abs_gridA_le`), which holds under Assumption `ass:C`
  (`|b_j| ≤ C(1+|ω|)^{-2β}`, `b_0 ≥ c(1+|ω|)^{-2β}`; `basis_dom_of_bounds`).

These are the fields `mu0_ne`, `B0_ne`, `var_pos`, `regressor_bdd` of `GridInputs` (`GridPositivity.*`).
-/

open MeasureTheory GaussianLean
open scoped Real RealInnerProductSpace

namespace Microergodic

variable {d n : ℕ}

lemma gridCov_eq_specMat (b : Freq d → ℝ) (t : Fin n → Freq d) : gridCov b t = specMat b t := rfl

/-- `B^h(k) = ∫ b Q_k`, `Q_k ≥ 0` the window of the weights of `X^h_k`. -/
theorem gridB_eq_integral {b : Freq d → ℝ} (hb : Integrable b) (χ : Freq d → ℝ) (h : ℝ)
    (t : Fin n → Freq d) (k : Freq d) :
    gridB b χ h t k = ∫ ω, b ω * wQ (gridWeights χ h t k) t ω := by
  unfold gridB
  rw [gridCov_eq_specMat, coefCov_specMat_re hb]

lemma gridWeights_ne_zero {χ : Freq d → ℝ} {h : ℝ} (hh : h ≠ 0) {t : Fin n → Freq d}
    (hχ : ∃ i, χ (t i) ≠ 0) (k : Freq d) : gridWeights χ h t k ≠ 0 := by
  obtain ⟨i, hi⟩ := hχ
  intro h0
  have := congr_fun h0 i
  simp only [gridWeights, Pi.zero_apply, mul_eq_zero, Complex.exp_ne_zero, or_false,
    Complex.ofReal_eq_zero] at this
  rcases this with h1 | h1
  · exact hh (eq_zero_of_pow_eq_zero h1)
  · exact hi h1

/-- **Positivity of the gridded quadratic form** for a positive integrable density. -/
theorem gridB_pos {b : Freq d → ℝ} (hb : Integrable b) (hpos : ∀ ω, 0 < b ω) {χ : Freq d → ℝ} {h : ℝ}
    (hh : h ≠ 0) {t : Fin n → Freq d} (ht : Function.Injective t) (hχ : ∃ i, χ (t i) ≠ 0) (k : Freq d) :
    0 < gridB b χ h t k := by
  rw [gridB_eq_integral hb]
  exact integral_mul_wQ_pos hb hpos ht (gridWeights_ne_zero hh hχ k)

/-- **Domination**: `|b'| ≤ A b` gives `|B'^h(k)| ≤ A B^h(k)`. -/
theorem abs_gridB_le {b b' : Freq d → ℝ} (hb : Integrable b) (hb' : Integrable b') {A : ℝ}
    (hdom : ∀ ω, |b' ω| ≤ A * b ω) (χ : Freq d → ℝ) (h : ℝ) (t : Fin n → Freq d) (k : Freq d) :
    |gridB b' χ h t k| ≤ A * gridB b χ h t k := by
  rw [gridB_eq_integral hb, gridB_eq_integral hb']
  exact abs_integral_mul_wQ_le hb hb' hdom _ t

namespace GridDesign

variable {J : ℕ} (D : GridDesign d J)

lemma t_injective {N : ℕ} (hh : D.h N ≠ 0) (hp : Function.Injective (D.pts N)) :
    Function.Injective (D.t N) := by
  intro i j hij
  apply hp
  funext l
  have := congr_arg (fun x : Freq d => x l) hij
  simp only [GridDesign.t, gridPt, latticePt_apply] at this
  exact_mod_cast mul_left_cancel₀ hh this

end GridDesign

/-- **Positivity hypotheses** on the design, the density and the basis (Assumptions `ass:A`, `ass:C`; the grid
points are distinct and the taper does not vanish at every observed grid point). -/
structure GridPositivity {J : ℕ} (D : GridDesign d J) (f : Freq d → ℝ) (μ : Fin (J + 1) → ℝ) : Prop where
  h_ne : ∀ N, D.h N ≠ 0
  pts_inj : ∀ N, Function.Injective (D.pts N)
  chi_hit : ∀ N, ∃ i, D.χ (D.t N i) ≠ 0
  f_int : Integrable f
  f_pos : ∀ ω, 0 < f ω
  b_int : ∀ j, Integrable (D.b j)
  b0_pos : ∀ ω, 0 < D.b 0 ω
  b_dom : ∃ A, ∀ j ω, |D.b j ω| ≤ A * D.b 0 ω
  mu0_pos : 0 < μ 0

namespace GridPositivity

variable {J : ℕ} {D : GridDesign d J} {f : Freq d → ℝ} {μ : Fin (J + 1) → ℝ} (P : GridPositivity D f μ)
include P

/-- `GridInputs.mu0_ne`. -/
theorem mu0_ne : μ 0 ≠ 0 := P.mu0_pos.ne'

/-- `GridInputs.B0_ne` (in fact `B^h_0(k) > 0` for every `k`). -/
theorem B0_pos (N : ℕ) (k : Fin d → ℤ) : 0 < D.B0 N k :=
  gridB_pos (P.b_int 0) P.b0_pos (P.h_ne N) (D.t_injective (P.h_ne N) (P.pts_inj N)) (P.chi_hit N) _

theorem B0_ne : ∀ N, ∀ k ∈ D.K N, D.B0 N k ≠ 0 := fun N k _ => (P.B0_pos N k).ne'

/-- `GridInputs.var_pos` (in fact `v^h_k > 0` for every `k`). -/
theorem var_pos : ∀ N, ∀ k ∈ D.K N, 0 < coefVar (D.S f N) (D.w N) k := fun N _ _ =>
  gridB_pos P.f_int P.f_pos (P.h_ne N) (D.t_injective (P.h_ne N) (P.pts_inj N)) (P.chi_hit N) _

/-- `GridInputs.regressor_bdd`: `|a^h_j(k)| ≤ A` for all `N`, `k`, `j`. -/
theorem regressor_bdd : ∃ A, ∀ N, ∀ k ∈ D.K N, ∀ j, |D.a N k j| ≤ A := by
  obtain ⟨A, hA⟩ := P.b_dom
  refine ⟨A, fun N k _ j => ?_⟩
  have hB := P.B0_pos N k
  simp only [GridDesign.a]
  rw [abs_div, abs_of_pos hB, div_le_iff₀ hB]
  exact abs_gridB_le (P.b_int 0) (P.b_int j) (hA j) _ _ _ _

end GridPositivity

end Microergodic

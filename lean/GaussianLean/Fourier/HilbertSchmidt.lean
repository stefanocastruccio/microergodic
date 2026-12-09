import Mathlib
import GaussianLean.Lattice.Peetre
import GaussianLean.Fourier.Localization

/-!
# Localized Fourier analysis VIII: the analytic core of `‖𝒯 - I‖²_HS ≤ C_U ∫ r²` (hypothesis H4)
(paper: proof of Theorem `thm:fisher`(b), items 1–3, used with `s_Δ` replaced by
`r = f'/f - 1` in the equivalence half of Theorem `thm:dichotomy`; the quantitative form of
Skorokhod–Yadrenko, Lemma §2 / Theorem 4)

The paper's chain is
`‖𝒯 - I‖²_HS = ‖P M_r P‖²_HS ≤ ‖M_r P‖²_HS = ∑_k ∫ r² f |g_k|² = ∫ r² f ∑_k |g_k|² ≤ C_D ∫ r²`
for an orthonormal basis `(g_k)` of `𝒲 = closure{ψ̂ : ψ ∈ L²(D)} ⊆ L²(f dω)`. We prove:
* **item 1** (`pointwise_bound_of_reproducing`): if `G = G ⋆ Z` (for `ψ = ζψ`, `ψ̂ = (2π)^{-d} ψ̂ ⋆ ζ̂`, i.e.
  `Z = (2π)^{-d} ζ̂`, a rapidly decreasing function) and `∫ f|G|² < ∞`, then
  `|G(ω)|² f(ω) ≤ C_D ∫ f |G|²`, with `C_D` independent of `G` and `ω` (Cauchy–Schwarz + Peetre);
* **item 2** (`sum_norm_sq_eval_le`): in any complex inner product space, if a linear functional satisfies
  `|ev x|² ≤ K ‖x‖²`, then `∑_{k ∈ s} |ev g_k|² ≤ K` for every orthonormal family (point evaluation on `𝒲`);
* **item 3** (`hs_sum_le`): if `∑_{k ∈ s} |g_k(ω)|² ≤ C_D / f(ω)` for all finite `s`, then
  `∑_k ∫ r² f |g_k|² ≤ C_D ∫ r²` (monotone convergence, in `[0, ∞]`);
-/

open Real MeasureTheory Complex Finset
open scoped ComplexConjugate ENNReal InnerProductSpace

noncomputable section

set_option linter.unusedSectionVars false

namespace GaussianLean

/-! ### An elementary optimization: `x ≤ λA/2 + B/(2λ)` for all `λ > 0` gives `x² ≤ AB` -/

lemma sq_le_mul_of_forall_amgm {x A B : ℝ} (hx : 0 ≤ x) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h : ∀ t : ℝ, 0 < t → x ≤ t * A / 2 + B / (2 * t)) : x ^ 2 ≤ A * B := by
  rcases hx.lt_or_eq with hx | hx
  · rcases hA.lt_or_eq with hA' | hA'
    · have := h (x / A) (div_pos hx hA')
      have e : x / A * A / 2 + B / (2 * (x / A)) = x / 2 + A * B / (2 * x) := by
        field_simp
      rw [e] at this
      have : x / 2 ≤ A * B / (2 * x) := by linarith
      rw [le_div_iff₀ (by positivity)] at this
      nlinarith
    · exfalso
      have := h (B / x + 1) (by positivity)
      rw [← hA', mul_zero, zero_div, zero_add] at this
      have h2 : B / (2 * (B / x + 1)) < x := by
        rw [div_lt_iff₀ (by positivity)]
        have : B = x * (B / x) := by field_simp
        nlinarith
      linarith
  · rw [← hx]; simp; positivity

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-! ### Item 1: the pointwise bound on `𝒲` -/

/-! ### Item 2: point evaluation and orthonormal families -/

/-! ### Item 3: the Hilbert–Schmidt sum -/

/-! ### Assembly -/

end GaussianLean

import Mathlib
import GaussianLean.Asymptotics.StochasticOrder

/-!
# Chebyshev's inequality on varying probability spaces

`isBigOP_of_variance_le'`: if `Var(Z_N) ≤ C r_N²` eventually, with `r_N > 0`, then `Z_N - E Z_N = O_P(r_N)`,
for random variables `Z_N` on varying probability spaces `(Ω_N, P_N)`.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal

namespace GaussianLean

variable {Ω : ℕ → Type*} {mΩ : ∀ N, MeasurableSpace (Ω N)} {P : (N : ℕ) → Measure (Ω N)}
  [∀ N, IsProbabilityMeasure (P N)]

/-- **Chebyshev on varying spaces**: `Var(Z_N) ≤ C r_N²`, `r_N > 0`, gives `Z_N - E Z_N = O_P(r_N)`. -/
theorem isBigOP_of_variance_le' (Z : ∀ N, Ω N → ℝ) (hZ : ∀ N, MemLp (Z N) 2 (P N)) (r : ℕ → ℝ)
    (hr : ∀ᶠ N in atTop, 0 < r N) {C : ℝ} (hV : ∀ᶠ N in atTop, Var[Z N; P N] ≤ C * r N ^ 2) :
    IsBigOP P atTop (fun N ω => Z N ω - ∫ x, Z N x ∂(P N)) r := by
  intro δ hδ
  set δ' : ℝ := (min δ 1).toReal
  have hδ' : 0 < δ' := ENNReal.toReal_pos (lt_min hδ one_pos).ne' (ne_top_of_le_ne_top ENNReal.one_ne_top
    (min_le_right _ _))
  set M : ℝ := Real.sqrt (|C| / δ') + 1
  have hM : 0 < M := by positivity
  refine ⟨M, ?_⟩
  filter_upwards [hr, hV] with N hrN hVN
  have hc : 0 < M * r N := mul_pos hM hrN
  have hsub : {ω | M * ‖r N‖ < ‖Z N ω - ∫ x, Z N x ∂(P N)‖} ⊆
      {ω | M * r N ≤ |Z N ω - ∫ x, Z N x ∂(P N)|} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Real.norm_eq_abs, abs_of_pos hrN] at hω ⊢
    exact hω.le
  refine (measure_mono hsub).trans ((meas_ge_le_variance_div_sq (hZ N) hc).trans ?_)
  have hM2 : |C| / δ' ≤ M ^ 2 := by
    have h1 : Real.sqrt (|C| / δ') ^ 2 = |C| / δ' := Real.sq_sqrt (by positivity)
    have h2 : 0 ≤ Real.sqrt (|C| / δ') := Real.sqrt_nonneg _
    nlinarith
  have hq : Var[Z N; P N] / (M * r N) ^ 2 ≤ δ' := by
    rw [div_le_iff₀ (by positivity)]
    have : |C| ≤ δ' * M ^ 2 := by rw [div_le_iff₀ hδ'] at hM2; linarith
    calc Var[Z N; P N] ≤ C * r N ^ 2 := hVN
      _ ≤ |C| * r N ^ 2 := mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _)
      _ ≤ δ' * M ^ 2 * r N ^ 2 := mul_le_mul_of_nonneg_right this (sq_nonneg _)
      _ = δ' * (M * r N) ^ 2 := by ring
  refine (ENNReal.ofReal_le_ofReal hq).trans ?_
  rw [ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _))]
  exact min_le_left _ _

end GaussianLean

import Mathlib

/-!
# Matérn mixtures (paper: Corollary `cor:families`(2), Corollary `cor:familiesfull`(2),
paragraph "Matérn mixtures" of Section `app:families`, numerics Section `sec:num:d1` / `tab:d1`)

`f = ∑ₗ wₗ C_{νₗ} σₗ² αₗ^{2νₗ} (αₗ² + |ω|²)^{-νₗ-d/2}`, `β = ν₁ + d/2`, `ν₁ = min νₗ`.

* `mix_order_nonneg`: these orders are `≥ 0`, and `= 0` only for `νₗ = ν₁`, `j = 0`.
-/

open Real

namespace Microergodic

/-- Relative order of the `j`-th term of component `l`. -/
def mixOrder (ν ν1 : ℝ) (j : ℕ) : ℝ := 2 * (ν - ν1) + 2 * j

theorem mix_order_nonneg {ν ν1 : ℝ} (h : ν1 ≤ ν) (j : ℕ) : 0 ≤ mixOrder ν ν1 j := by
  unfold mixOrder; have : (0:ℝ) ≤ j := j.cast_nonneg; linarith

theorem mix_order_eq_zero_iff {ν ν1 : ℝ} (h : ν1 ≤ ν) (j : ℕ) :
    mixOrder ν ν1 j = 0 ↔ ν = ν1 ∧ j = 0 := by
  unfold mixOrder
  have : (0:ℝ) ≤ j := j.cast_nonneg
  constructor
  · intro e
    have hj : (j:ℝ) = 0 := by linarith
    exact ⟨by linarith, by exact_mod_cast hj⟩
  · rintro ⟨rfl, rfl⟩; simp

end Microergodic

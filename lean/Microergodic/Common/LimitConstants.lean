import Mathlib

/-!
# Constants in the limits (paper: Corollary `cor:matern`, Theorem `thm:grid`(b), Lemma `lem:lattice` proof)

* `matern_d4_variance`: with `κ_χ = L^d ∫χ⁴/(∫χ²)²` (`d = 4`) and `H_{N,11} ∼ π²(L/2π)⁴ log N`, the delta-method variance
  `κ_χ (2π/L)⁴/(β² π²)` equals `16π² ∫χ⁴/(β² (∫χ²)²)`, independently of `L` (Corollary `cor:matern`).
-/

open Real

namespace Microergodic

theorem matern_d4_variance {L β I2 I4 : ℝ} (hL : 0 < L) (hβ : β ≠ 0) (hI2 : 0 < I2) :
    (L ^ 4 * I4 / I2 ^ 2) * (2 * π / L) ^ 4 / (β ^ 2 * π ^ 2) = 16 * π ^ 2 * I4 / (β ^ 2 * I2 ^ 2) := by
  have hπ : 0 < π := pi_pos
  field_simp
  ring

end Microergodic

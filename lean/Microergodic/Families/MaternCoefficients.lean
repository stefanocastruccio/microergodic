import Mathlib

/-!
# Higher Matérn jet coefficients (paper: Corollary `cor:materall`, Remark `rem:whyd4`)

`c_j = C φ choose(-β, j) α^{2j}` (generalized binomial coefficient `Ring.choose`).

* `choose_succ_real`: `choose(x, k+1) = choose(x, k) (x - k)/(k + 1)`.
* `choose_neg_sign`: for `β > 0`, `(-1)ʲ choose(-β, j) > 0`; in particular every Matérn jet
  coefficient is nonzero (no term of the expansion vanishes).
* `choose_neg_two`: `choose(-β, 2) = β(β+1)/2` (second-order coefficient of `(1+x)^{-β}`).
* `matern_J_floor`: with `J = ⌊d/4⌋`, `4J ≤ d < 4(J+1)`.
-/

namespace Microergodic

theorem choose_succ_real (x : ℝ) (k : ℕ) :
    Ring.choose x (k + 1) = Ring.choose x k * (x - k) / (k + 1) := by
  rw [Ring.choose_eq_smul, Ring.choose_eq_smul, descPochhammer_succ_right]
  simp only [smul_eq_mul, Polynomial.smeval_mul, Polynomial.smeval_sub, Polynomial.smeval_X,
    Polynomial.smeval_natCast, Nat.factorial_succ]
  simp only [pow_one, pow_zero, nsmul_eq_mul, mul_one, Nat.cast_mul]
  have : (k.factorial : ℝ) ≠ 0 := by positivity
  field_simp
  push_cast; ring

theorem choose_neg_two (β : ℝ) : Ring.choose (-β) 2 = β * (β + 1) / 2 := by
  rw [show (2:ℕ) = 1 + 1 from rfl, choose_succ_real, Ring.choose_one_right]
  push_cast; ring

/-- For `β > 0`, `(-1)ʲ choose(-β, j) > 0`. -/
theorem choose_neg_sign {β : ℝ} (hβ : 0 < β) (j : ℕ) : 0 < (-1) ^ j * Ring.choose (-β) j := by
  induction j with
  | zero => simp
  | succ k ih =>
    rw [choose_succ_real, pow_succ]
    have hk : (0:ℝ) < k + 1 := by positivity
    have : (-1) ^ k * (-1) * (Ring.choose (-β) k * (-β - k) / (k + 1)) =
        ((-1) ^ k * Ring.choose (-β) k) * ((β + k) / (k + 1)) := by
      field_simp; ring
    rw [this]; apply mul_pos ih; positivity

theorem choose_neg_ne_zero {β : ℝ} (hβ : 0 < β) (j : ℕ) : Ring.choose (-β) j ≠ 0 := by
  intro h; have := choose_neg_sign hβ j; rw [h, mul_zero] at this; exact lt_irrefl _ this

/-- The Matérn jet coefficient `c_j = C φ choose(-β,j) (α²)ʲ`. -/
noncomputable def maternC (C φ β a2 : ℝ) (j : ℕ) : ℝ := C * φ * Ring.choose (-β) j * a2 ^ j

/-- `c₁ = -β c₀ α²` (Remark `rem:whyd4`: `f = C φ |ω|^{-2β}{1 - β α² |ω|^{-2} + …}`). -/
theorem maternC_one (C φ β a2 : ℝ) : maternC C φ β a2 1 = -β * maternC C φ β a2 0 * a2 := by
  simp [maternC]; ring_nf; simp

/-- `c₂ = (β+1)/(2β) · c₁²/c₀`: the `d ≥ 8` coefficient carries no new information. -/
theorem matern_c2 {C φ β a2 : ℝ} (hC : C ≠ 0) (hφ : φ ≠ 0) (hβ : β ≠ 0) :
    maternC C φ β a2 2 = (β + 1) / (2 * β) * maternC C φ β a2 1 ^ 2 / maternC C φ β a2 0 := by
  simp only [maternC, choose_neg_two, Ring.choose_one_right, Ring.choose_zero_right]
  field_simp

/-- `J = ⌊d/4⌋` (proof of `cor:materall`): the last kept order `2J` satisfies `2·(2J) ≤ d`, and the
remainder order `2(J+1)` satisfies `2·(2(J+1)) > d`, i.e. relative order `> d/2`. -/
theorem matern_J_floor (d : ℕ) : 2 * (2 * (d / 4)) ≤ d ∧ d < 2 * (2 * (d / 4 + 1)) := by
  constructor <;> omega

end Microergodic

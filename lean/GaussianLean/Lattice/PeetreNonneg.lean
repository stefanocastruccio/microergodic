import Mathlib

/-!
# Peetre's inequality for `s ≥ 0` (paper: Supplement, Lemma `lem:peetre`)
(the version for every real `s` is `GaussianLean/Lattice/Peetre.lean`)

For a normed space `E` and `s ≥ 0`:
`(1 + ‖ω‖)^(-s) ≤ (1 + ‖ω - ξ‖)^s * (1 + ‖ξ‖)^(-s)`,
and the two-sided consequence for a function `g` with `c (1+‖ω‖)^(-s) ≤ g ω ≤ C (1+‖ω‖)^(-s)`.
-/

open Real

namespace GaussianLean

variable {E : Type*} [SeminormedAddCommGroup E]

/-- `1 + ‖ξ‖ ≤ (1 + ‖ω‖) (1 + ‖ω - ξ‖)`. -/
theorem one_add_norm_le_mul (ω ξ : E) :
    1 + ‖ξ‖ ≤ (1 + ‖ω‖) * (1 + ‖ω - ξ‖) := by
  have h : ‖ξ‖ ≤ ‖ω‖ + ‖ω - ξ‖ := by
    have := norm_sub_le ω (ω - ξ)
    simpa [sub_sub_cancel] using this
  nlinarith [norm_nonneg ω, norm_nonneg (ω - ξ)]

/-- Peetre's inequality for nonnegative exponents. -/
theorem peetre_rpow (ω ξ : E) {s : ℝ} (hs : 0 ≤ s) :
    (1 + ‖ω‖) ^ (-s) ≤ (1 + ‖ω - ξ‖) ^ s * (1 + ‖ξ‖) ^ (-s) := by
  have hω : 0 < 1 + ‖ω‖ := by positivity
  have hξ : 0 < 1 + ‖ξ‖ := by positivity
  have hd : 0 < 1 + ‖ω - ξ‖ := by positivity
  -- (1+‖ξ‖)^s ≤ (1+‖ω‖)^s (1+‖ω-ξ‖)^s
  have key : (1 + ‖ξ‖) ^ s ≤ (1 + ‖ω‖) ^ s * (1 + ‖ω - ξ‖) ^ s := by
    rw [← mul_rpow hω.le hd.le]
    exact rpow_le_rpow hξ.le (one_add_norm_le_mul ω ξ) hs
  rw [rpow_neg hω.le, rpow_neg hξ.le]
  have h1 : 0 < (1 + ‖ω‖) ^ s := rpow_pos_of_pos hω s
  have h2 : 0 < (1 + ‖ξ‖) ^ s := rpow_pos_of_pos hξ s
  rw [inv_le_iff_one_le_mul₀ h1]
  have e : (1 + ‖ω - ξ‖) ^ s * ((1 + ‖ξ‖) ^ s)⁻¹ * (1 + ‖ω‖) ^ s
      = ((1 + ‖ω‖) ^ s * (1 + ‖ω - ξ‖) ^ s) / (1 + ‖ξ‖) ^ s := by
    field_simp
  rw [e, le_div_iff₀ h2]
  linarith [key]

/-- The upper bound of `lem:peetre`, for `s ≥ 0`, with `C' = C / c`. -/
theorem peetre_upper {g : E → ℝ} {c C s : ℝ} (hc : 0 < c) (hs : 0 ≤ s)
    (hlow : ∀ ω, c * (1 + ‖ω‖) ^ (-s) ≤ g ω) (hup : ∀ ω, g ω ≤ C * (1 + ‖ω‖) ^ (-s)) (ω ξ : E) :
    g ω ≤ (C / c) * (1 + ‖ω - ξ‖) ^ s * g ξ := by
  have hC : 0 ≤ C := by
    have h1 := (hlow ω).trans (hup ω)
    have hp : 0 < (1 + ‖ω‖) ^ (-s) := rpow_pos_of_pos (by positivity) _
    nlinarith
  have hξ : (1 + ‖ξ‖) ^ (-s) ≤ g ξ / c := by
    rw [le_div_iff₀ hc]; linarith [hlow ξ]
  have hd : 0 ≤ (1 + ‖ω - ξ‖) ^ s := rpow_nonneg (by positivity) _
  calc g ω ≤ C * (1 + ‖ω‖) ^ (-s) := hup ω
    _ ≤ C * ((1 + ‖ω - ξ‖) ^ s * (1 + ‖ξ‖) ^ (-s)) :=
        mul_le_mul_of_nonneg_left (peetre_rpow ω ξ hs) hC
    _ ≤ C * ((1 + ‖ω - ξ‖) ^ s * (g ξ / c)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hξ hd) hC
    _ = (C / c) * (1 + ‖ω - ξ‖) ^ s * g ξ := by field_simp

/-- The lower bound of `lem:peetre`, for `s ≥ 0`, with `c' = c / C`. -/
theorem peetre_lower {g : E → ℝ} {c C s : ℝ} (hc : 0 < c) (hs : 0 ≤ s)
    (hlow : ∀ ω, c * (1 + ‖ω‖) ^ (-s) ≤ g ω) (hup : ∀ ω, g ω ≤ C * (1 + ‖ω‖) ^ (-s)) (ω ξ : E) :
    (c / C) * (1 + ‖ω - ξ‖) ^ (-s) * g ξ ≤ g ω := by
  have hC : 0 < C := by
    have h1 := (hlow ω).trans (hup ω)
    have hp : 0 < (1 + ‖ω‖) ^ (-s) := rpow_pos_of_pos (by positivity) _
    nlinarith
  have key := peetre_upper hc hs hlow hup ξ ω
  have hsym : ‖ξ - ω‖ = ‖ω - ξ‖ := norm_sub_rev ξ ω
  rw [hsym] at key
  have hd : 0 < (1 + ‖ω - ξ‖) ^ s := rpow_pos_of_pos (by positivity) _
  rw [rpow_neg (by positivity)]
  have : (c / C) * ((1 + ‖ω - ξ‖) ^ s)⁻¹ * g ξ
      ≤ (c / C) * ((1 + ‖ω - ξ‖) ^ s)⁻¹ * ((C / c) * (1 + ‖ω - ξ‖) ^ s * g ω) := by
    apply mul_le_mul_of_nonneg_left key; positivity
  calc (c / C) * ((1 + ‖ω - ξ‖) ^ s)⁻¹ * g ξ ≤ _ := this
    _ = g ω := by field_simp

end GaussianLean

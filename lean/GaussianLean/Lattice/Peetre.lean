import Mathlib

/-!
# Peetre's inequality for every real exponent (paper: Supplement, Lemma `lem:peetre`)

The paper states: if `c (1+|ω|)^(-s) ≤ g(ω) ≤ C (1+|ω|)^(-s)` with `s ∈ ℝ`, then
`g(ω) ≤ C' (1+|ω-ξ|)^|s| g(ξ)` and `g(ω) ≥ c' (1+|ω-ξ|)^(-|s|) g(ξ)`,
with the proof "for `s < 0` exchange the roles of `ω` and `ξ`".
We prove the statement for all real `s` on a seminormed group, with `C' = C/c` and `c' = c/C`.
(`GaussianLean/Lattice/Peetre.lean` contains the case `s ≥ 0`; we reprove everything here so this file is standalone.)
-/

open Real

namespace GaussianLean

variable {E : Type*} [SeminormedAddCommGroup E]

/-- `1 + ‖ξ‖ ≤ (1 + ‖ω‖)(1 + ‖ω - ξ‖)`. -/
theorem rates_one_add_norm_le_mul (ω ξ : E) :
    1 + ‖ξ‖ ≤ (1 + ‖ω‖) * (1 + ‖ω - ξ‖) := by
  have h : ‖ξ‖ ≤ ‖ω‖ + ‖ω - ξ‖ := by
    have := norm_sub_le ω (ω - ξ)
    simpa [sub_sub_cancel] using this
  nlinarith [norm_nonneg ω, norm_nonneg (ω - ξ)]

/-- The weight inequality behind Peetre, for every real `s`:
`(1+‖ω‖)^(-s) ≤ (1+‖ω-ξ‖)^|s| (1+‖ξ‖)^(-s)`. -/
theorem peetre_rpow_abs (ω ξ : E) (s : ℝ) :
    (1 + ‖ω‖) ^ (-s) ≤ (1 + ‖ω - ξ‖) ^ |s| * (1 + ‖ξ‖) ^ (-s) := by
  have hω : 0 < 1 + ‖ω‖ := by positivity
  have hξ : 0 < 1 + ‖ξ‖ := by positivity
  have hd : 0 < 1 + ‖ω - ξ‖ := by positivity
  rcases le_total 0 s with hs | hs
  · -- s ≥ 0: (1+‖ξ‖)^s ≤ (1+‖ω‖)^s (1+‖ω-ξ‖)^s
    rw [abs_of_nonneg hs]
    have key : (1 + ‖ξ‖) ^ s ≤ (1 + ‖ω‖) ^ s * (1 + ‖ω - ξ‖) ^ s := by
      rw [← mul_rpow hω.le hd.le]
      exact rpow_le_rpow hξ.le (rates_one_add_norm_le_mul ω ξ) hs
    rw [rpow_neg hω.le, rpow_neg hξ.le]
    have h1 : 0 < (1 + ‖ω‖) ^ s := rpow_pos_of_pos hω s
    have h2 : 0 < (1 + ‖ξ‖) ^ s := rpow_pos_of_pos hξ s
    rw [inv_le_iff_one_le_mul₀ h1]
    have e : (1 + ‖ω - ξ‖) ^ s * ((1 + ‖ξ‖) ^ s)⁻¹ * (1 + ‖ω‖) ^ s
        = ((1 + ‖ω‖) ^ s * (1 + ‖ω - ξ‖) ^ s) / (1 + ‖ξ‖) ^ s := by
      field_simp
    rw [e, le_div_iff₀ h2]
    linarith [key]
  · -- s ≤ 0: exchange roles; (1+‖ω‖)^(-s) ≤ (1+‖ξ‖)^(-s) (1+‖ξ-ω‖)^(-s)
    rw [abs_of_nonpos hs]
    have hs' : 0 ≤ -s := by linarith
    have key : (1 + ‖ω‖) ^ (-s) ≤ (1 + ‖ξ‖) ^ (-s) * (1 + ‖ω - ξ‖) ^ (-s) := by
      rw [← mul_rpow hξ.le hd.le]
      apply rpow_le_rpow hω.le _ hs'
      have := rates_one_add_norm_le_mul ξ ω
      rwa [norm_sub_rev ξ ω] at this
    linarith [key, mul_comm ((1 + ‖ξ‖) ^ (-s)) ((1 + ‖ω - ξ‖) ^ (-s))]

/-- Upper bound of `lem:peetre` for every real `s`, with `C' = C/c`. -/
theorem peetre_upper_abs {g : E → ℝ} {c C s : ℝ} (hc : 0 < c)
    (hlow : ∀ ω, c * (1 + ‖ω‖) ^ (-s) ≤ g ω) (hup : ∀ ω, g ω ≤ C * (1 + ‖ω‖) ^ (-s)) (ω ξ : E) :
    g ω ≤ (C / c) * (1 + ‖ω - ξ‖) ^ |s| * g ξ := by
  have hC : 0 ≤ C := by
    have h1 := (hlow ω).trans (hup ω)
    have hp : 0 < (1 + ‖ω‖) ^ (-s) := rpow_pos_of_pos (by positivity) _
    nlinarith
  have hξ : (1 + ‖ξ‖) ^ (-s) ≤ g ξ / c := by
    rw [le_div_iff₀ hc]; linarith [hlow ξ]
  have hd : 0 ≤ (1 + ‖ω - ξ‖) ^ |s| := rpow_nonneg (by positivity) _
  calc g ω ≤ C * (1 + ‖ω‖) ^ (-s) := hup ω
    _ ≤ C * ((1 + ‖ω - ξ‖) ^ |s| * (1 + ‖ξ‖) ^ (-s)) :=
        mul_le_mul_of_nonneg_left (peetre_rpow_abs ω ξ s) hC
    _ ≤ C * ((1 + ‖ω - ξ‖) ^ |s| * (g ξ / c)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hξ hd) hC
    _ = (C / c) * (1 + ‖ω - ξ‖) ^ |s| * g ξ := by field_simp

/-- Lower bound of `lem:peetre` for every real `s`, with `c' = c/C`. -/
theorem peetre_lower_abs {g : E → ℝ} {c C s : ℝ} (hc : 0 < c)
    (hlow : ∀ ω, c * (1 + ‖ω‖) ^ (-s) ≤ g ω) (hup : ∀ ω, g ω ≤ C * (1 + ‖ω‖) ^ (-s)) (ω ξ : E) :
    (c / C) * (1 + ‖ω - ξ‖) ^ (-|s|) * g ξ ≤ g ω := by
  have hC : 0 < C := by
    have h1 := (hlow ω).trans (hup ω)
    have hp : 0 < (1 + ‖ω‖) ^ (-s) := rpow_pos_of_pos (by positivity) _
    nlinarith
  have key := peetre_upper_abs hc hlow hup ξ ω
  rw [norm_sub_rev ξ ω] at key
  have hd : 0 < (1 + ‖ω - ξ‖) ^ |s| := rpow_pos_of_pos (by positivity) _
  rw [rpow_neg (by positivity)]
  have : (c / C) * ((1 + ‖ω - ξ‖) ^ |s|)⁻¹ * g ξ
      ≤ (c / C) * ((1 + ‖ω - ξ‖) ^ |s|)⁻¹ * ((C / c) * (1 + ‖ω - ξ‖) ^ |s| * g ω) := by
    apply mul_le_mul_of_nonneg_left key; positivity
  calc (c / C) * ((1 + ‖ω - ξ‖) ^ |s|)⁻¹ * g ξ ≤ _ := this
    _ = g ω := by field_simp

/-- The geometric-mean form used in `lem:loc`(b): with `g ≍ (1+|ω|)^(-s)`,
`g ω ≤ (C/c) (1+|ω-k|)^(|s|/2) (1+|ω-ℓ|)^(|s|/2) √(g k g ℓ)`. -/
theorem peetre_geomMean {g : E → ℝ} {c C s : ℝ} (hc : 0 < c)
    (hlow : ∀ ω, c * (1 + ‖ω‖) ^ (-s) ≤ g ω) (hup : ∀ ω, g ω ≤ C * (1 + ‖ω‖) ^ (-s))
    (ω k ℓ : E) :
    g ω ≤ (C / c) * (1 + ‖ω - k‖) ^ (|s| / 2) * (1 + ‖ω - ℓ‖) ^ (|s| / 2) * √(g k * g ℓ) := by
  have gpos : ∀ x, 0 < g x := fun x =>
    lt_of_lt_of_le (mul_pos hc (rpow_pos_of_pos (by positivity) _)) (hlow x)
  have hC : 0 < C := by
    have h1 := (hlow ω).trans (hup ω)
    have hp : 0 < (1 + ‖ω‖) ^ (-s) := rpow_pos_of_pos (by positivity) _
    nlinarith
  have h1 := peetre_upper_abs hc hlow hup ω k
  have h2 := peetre_upper_abs hc hlow hup ω ℓ
  have hA : 0 < 1 + ‖ω - k‖ := by positivity
  have hB : 0 < 1 + ‖ω - ℓ‖ := by positivity
  set A := (1 + ‖ω - k‖) ^ (|s| / 2)
  set B := (1 + ‖ω - ℓ‖) ^ (|s| / 2)
  have hA2 : (1 + ‖ω - k‖) ^ |s| = A ^ 2 := by
    rw [← rpow_natCast, ← rpow_mul hA.le]; norm_num
  have hB2 : (1 + ‖ω - ℓ‖) ^ |s| = B ^ 2 := by
    rw [← rpow_natCast, ← rpow_mul hB.le]; norm_num
  rw [hA2] at h1; rw [hB2] at h2
  have hApos : 0 < A := rpow_pos_of_pos hA _
  have hBpos : 0 < B := rpow_pos_of_pos hB _
  have hK : 0 < C / c := div_pos hC hc
  -- g ω ^2 ≤ (C/c * A * B)^2 * (g k g ℓ)
  have hsq : g ω ^ 2 ≤ ((C / c) * A * B * √(g k * g ℓ)) ^ 2 := by
    rw [mul_pow, sq_sqrt (mul_pos (gpos k) (gpos ℓ)).le]
    have := mul_le_mul h1 h2 (gpos ω).le
      (mul_nonneg (mul_nonneg hK.le (sq_nonneg A)) (gpos k).le)
    nlinarith [this]
  have hr : 0 ≤ (C / c) * A * B * √(g k * g ℓ) :=
    mul_nonneg (mul_nonneg (mul_nonneg hK.le hApos.le) hBpos.le) (sqrt_nonneg _)
  by_contra hne
  push Not at hne
  nlinarith [hne, hr]

end GaussianLean

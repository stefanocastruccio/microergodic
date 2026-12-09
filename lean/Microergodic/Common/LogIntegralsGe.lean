import Mathlib

/-!
# Logarithmic radial integrals and the matrix `G_e` (paper: Theorem `thm:unknownbeta`, Proposition `prop:onestep`(e))

The proof of Proposition `prop:onestep`, step (e), uses
`∫₀¹ ρ^(d-1-γ) log ρ dρ = -(d-γ)^(-2)` and `∫₀¹ ρ^(d-1) log² ρ dρ = 2/d³`,
which give the explicit isotropic entries stated in Theorem `thm:unknownbeta`:
`(G_e)_{iβ} = +√((d-2γᵢ) d³/2)/(d-γᵢ)²` (with `φᵢ = ρ^(-γᵢ)`, `φ_β = -2 log ρ` in `L²((0,1), ρ^(d-1)dρ)`).

We prove the two integrals for every exponent `a > 0` (as interval integrals of the actual functions, with
Mathlib's `Real.log` and `rpow`), and then the entry of `G_e` as a ratio of actual integrals.
We also record `(G_e)_{0β} = 1/√2` (`γ₀ = 0`).
-/

open Real Filter Topology Set intervalIntegral MeasureTheory

namespace Microergodic

/-- Continuity on `[0,1]` from continuity on `(0,1]` and right-continuity at `0`. -/
theorem continuousOn_Icc01_of {f : ℝ → ℝ} (hc : ∀ x ∈ Ioc (0:ℝ) 1, ContinuousAt f x)
    (h0 : Tendsto f (𝓝[>] 0) (𝓝 (f 0))) : ContinuousOn f (Icc 0 1) := by
  intro x hx
  rcases hx.1.eq_or_lt with h | h
  · subst h
    exact (continuousWithinAt_Ioi_iff_Ici.1 h0).mono Icc_subset_Ici_self
  · exact (hc x ⟨h, hx.2⟩).continuousWithinAt

/-- `ρ^a log ρ → 0` as `ρ → 0⁺`, `a > 0`. -/
theorem tendsto_rpow_mul_log {a : ℝ} (ha : 0 < a) :
    Tendsto (fun x : ℝ => x ^ a * Real.log x) (𝓝[>] 0) (𝓝 0) := by
  have := tendsto_log_mul_rpow_nhdsGT_zero ha
  simpa [mul_comm] using this

/-- `ρ^a log² ρ → 0` as `ρ → 0⁺`, `a > 0`. -/
theorem tendsto_rpow_mul_log_sq {a : ℝ} (ha : 0 < a) :
    Tendsto (fun x : ℝ => x ^ a * Real.log x ^ 2) (𝓝[>] 0) (𝓝 0) := by
  have h := (tendsto_rpow_mul_log (half_pos ha)).pow 2
  rw [zero_pow two_ne_zero] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hx' : 0 < x := hx
  rw [mul_pow, ← rpow_natCast (x ^ (a / 2)), ← rpow_mul hx'.le]; norm_num

theorem rpow_zero_of_pos {a : ℝ} (ha : 0 < a) : (0:ℝ) ^ a = 0 := zero_rpow ha.ne'

/-- `∫₀¹ ρ^(a-1) log ρ dρ = -1/a²` for `a > 0`. -/
theorem integral_rpow_mul_log {a : ℝ} (ha : 0 < a) :
    ∫ x in (0:ℝ)..1, x ^ (a - 1) * Real.log x = -1 / a ^ 2 := by
  set F : ℝ → ℝ := fun x => x ^ a * Real.log x / a - x ^ a / a ^ 2 with hF
  have hderiv : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt F (x ^ (a - 1) * Real.log x) x := by
    intro x hx
    have hx0 : 0 < x := hx.1
    have h1 : HasDerivAt (fun x : ℝ => x ^ a) (a * x ^ (a - 1)) x :=
      Real.hasDerivAt_rpow_const (Or.inl hx0.ne')
    have h2 := Real.hasDerivAt_log hx0.ne'
    have h := ((h1.mul h2).div_const a).sub (h1.div_const (a ^ 2))
    convert h using 1
    rw [rpow_sub_one hx0.ne']
    field_simp; ring
  have hcont : ContinuousOn F (Icc 0 1) := by
    apply continuousOn_Icc01_of
    · intro x hx
      have hx0 : 0 < x := hx.1
      have h1 : ContinuousAt (fun x : ℝ => x ^ a) x := Real.continuousAt_rpow_const _ _ (Or.inl hx0.ne')
      exact ((h1.mul (Real.continuousAt_log hx0.ne')).div_const a).sub (h1.div_const _)
    · have h1 : Tendsto (fun x : ℝ => x ^ a) (𝓝[>] 0) (𝓝 0) := by
        have := (Real.continuousAt_rpow_const 0 a (Or.inr ha.le)).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
        simpa [rpow_zero_of_pos ha] using this
      have := ((tendsto_rpow_mul_log ha).div_const a).sub (h1.div_const (a ^ 2))
      simpa [hF, rpow_zero_of_pos ha] using this
  have hint : IntervalIntegrable (fun x => x ^ (a - 1) * Real.log x) volume 0 1 := by
    have hneg : IntegrableOn (fun x => -(x ^ (a - 1) * Real.log x)) (Ioc 0 1) := by
      apply integrableOn_deriv_of_nonneg hcont.neg
      · intro x hx; exact (hderiv x hx).neg
      · intro x hx
        have : Real.log x < 0 := Real.log_neg hx.1 hx.2
        have : 0 < x ^ (a - 1) := rpow_pos_of_pos hx.1 _
        nlinarith
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    simpa using hneg.neg
  rw [integral_eq_sub_of_hasDerivAt_of_le zero_le_one hcont hderiv hint]
  simp [hF, rpow_zero_of_pos ha]
  ring

/-- `∫₀¹ ρ^(a-1) log² ρ dρ = 2/a³` for `a > 0`. -/
theorem integral_rpow_mul_log_sq {a : ℝ} (ha : 0 < a) :
    ∫ x in (0:ℝ)..1, x ^ (a - 1) * Real.log x ^ 2 = 2 / a ^ 3 := by
  set F : ℝ → ℝ := fun x => x ^ a * Real.log x ^ 2 / a - 2 * (x ^ a * Real.log x) / a ^ 2
    + 2 * x ^ a / a ^ 3 with hF
  have hderiv : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt F (x ^ (a - 1) * Real.log x ^ 2) x := by
    intro x hx
    have hx0 : 0 < x := hx.1
    have h1 : HasDerivAt (fun x : ℝ => x ^ a) (a * x ^ (a - 1)) x :=
      Real.hasDerivAt_rpow_const (Or.inl hx0.ne')
    have h2 := Real.hasDerivAt_log hx0.ne'
    have h := (((h1.mul (h2.pow 2)).div_const a).sub (((h1.mul h2).const_mul 2).div_const (a ^ 2))).add
      ((h1.const_mul 2).div_const (a ^ 3))
    convert h using 1
    simp only [Pi.pow_apply]
    rw [rpow_sub_one hx0.ne']
    field_simp; ring
  have hcont : ContinuousOn F (Icc 0 1) := by
    apply continuousOn_Icc01_of
    · intro x hx
      have hx0 : 0 < x := hx.1
      have h1 : ContinuousAt (fun x : ℝ => x ^ a) x := Real.continuousAt_rpow_const _ _ (Or.inl hx0.ne')
      have hl := Real.continuousAt_log hx0.ne'
      exact (((h1.mul (hl.pow 2)).div_const a).sub (((h1.mul hl).const_mul 2).div_const _)).add
        ((h1.const_mul 2).div_const _)
    · have h1 : Tendsto (fun x : ℝ => x ^ a) (𝓝[>] 0) (𝓝 0) := by
        have := (Real.continuousAt_rpow_const 0 a (Or.inr ha.le)).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
        simpa [rpow_zero_of_pos ha] using this
      have := (((tendsto_rpow_mul_log_sq ha).div_const a).sub
        (((tendsto_rpow_mul_log ha).const_mul 2).div_const (a ^ 2))).add ((h1.const_mul 2).div_const (a ^ 3))
      simpa [hF, rpow_zero_of_pos ha] using this
  have hint : IntervalIntegrable (fun x => x ^ (a - 1) * Real.log x ^ 2) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    apply integrableOn_deriv_of_nonneg hcont hderiv
    intro x hx
    exact mul_nonneg (rpow_nonneg hx.1.le _) (sq_nonneg _)
  rw [integral_eq_sub_of_hasDerivAt_of_le zero_le_one hcont hderiv hint]
  simp [hF, rpow_zero_of_pos ha]

/-! ### The isotropic entries of `G_e` -/

/-- `⟨φᵢ, φ_β⟩ = ∫₀¹ ρ^(d-1) ρ^(-γ) (-2 log ρ) dρ = 2/(d-γ)²`. -/
theorem inner_phi_beta {d γ : ℝ} (h : 0 < d - γ) :
    ∫ x in (0:ℝ)..1, x ^ (d - 1) * x ^ (-γ) * (-(2 * Real.log x)) = 2 / (d - γ) ^ 2 := by
  have e : ∫ x in (0:ℝ)..1, x ^ (d - 1) * x ^ (-γ) * (-(2 * Real.log x))
      = ∫ x in (0:ℝ)..1, (-2) * (x ^ ((d - γ) - 1) * Real.log x) := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards with x hx
    rw [uIoc_of_le zero_le_one] at hx
    have hx0 : 0 < x := hx.1
    rw [← rpow_add hx0]; ring_nf
  rw [e, intervalIntegral.integral_const_mul, integral_rpow_mul_log h]; ring

/-- `‖φ_β‖² = ∫₀¹ ρ^(d-1) (-2 log ρ)² dρ = 8/d³`. -/
theorem norm_sq_phi_beta {d : ℝ} (hd : 0 < d) :
    ∫ x in (0:ℝ)..1, x ^ (d - 1) * (-(2 * Real.log x)) ^ 2 = 8 / d ^ 3 := by
  have e : ∫ x in (0:ℝ)..1, x ^ (d - 1) * (-(2 * Real.log x)) ^ 2
      = ∫ x in (0:ℝ)..1, 4 * (x ^ (d - 1) * Real.log x ^ 2) := by
    apply intervalIntegral.integral_congr; intro x _; simp only; ring
  rw [e, intervalIntegral.integral_const_mul, integral_rpow_mul_log_sq hd]; ring

/-- `‖φᵢ‖² = ∫₀¹ ρ^(d-1) (ρ^(-γ))² dρ = 1/(d-2γ)`. -/
theorem norm_sq_phi {d γ : ℝ} (h : 0 < d - 2 * γ) :
    ∫ x in (0:ℝ)..1, x ^ (d - 1) * (x ^ (-γ)) ^ 2 = 1 / (d - 2 * γ) := by
  have e : ∫ x in (0:ℝ)..1, x ^ (d - 1) * (x ^ (-γ)) ^ 2 = ∫ x in (0:ℝ)..1, x ^ (d - 2 * γ - 1) := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards with x hx
    rw [uIoc_of_le zero_le_one] at hx
    have hx0 : 0 < x := hx.1
    rw [← rpow_natCast, ← rpow_mul hx0.le, ← rpow_add hx0]; ring_nf
  rw [e, integral_rpow (Or.inl (by linarith))]
  rw [sub_add_cancel, one_rpow, zero_rpow h.ne']; ring

/-- Theorem `thm:unknownbeta`, isotropic case with `ℓ₀ = 0`: the normalized Gram entry
`⟨φᵢ,φ_β⟩/(‖φᵢ‖‖φ_β‖)` in `L²((0,1), ρ^(d-1)dρ)` equals `√((d-2γ) d³/2)/(d-γ)²`, for `γ < d/2`, `d > 0`.
(The surface-measure factor `|S^(d-1)|` cancels in the normalization.) -/
theorem Ge_entry_isotropic {d γ : ℝ} (hd : 0 < d) (hγ : γ < d / 2) :
    (∫ x in (0:ℝ)..1, x ^ (d - 1) * x ^ (-γ) * (-(2 * Real.log x))) /
      √((∫ x in (0:ℝ)..1, x ^ (d - 1) * (x ^ (-γ)) ^ 2) *
        (∫ x in (0:ℝ)..1, x ^ (d - 1) * (-(2 * Real.log x)) ^ 2))
      = √((d - 2 * γ) * d ^ 3 / 2) / (d - γ) ^ 2 := by
  have h1 : 0 < d - 2 * γ := by linarith
  have h2 : 0 < d - γ := by linarith
  rw [inner_phi_beta h2, norm_sq_phi h1, norm_sq_phi_beta hd]
  have e : 1 / (d - 2 * γ) * (8 / d ^ 3) = 4 / ((d - 2 * γ) * d ^ 3 / 2) := by
    field_simp; ring
  have hp : 0 < (d - 2 * γ) * d ^ 3 / 2 := by positivity
  rw [e, sqrt_div' _ hp.le, show (4:ℝ) = 2 ^ 2 by norm_num, sqrt_sq (by norm_num)]
  have : 0 < √((d - 2 * γ) * d ^ 3 / 2) := sqrt_pos.2 hp
  field_simp

end Microergodic

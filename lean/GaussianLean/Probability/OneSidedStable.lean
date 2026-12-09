import Mathlib

/-!
# The one-sided `α`-stable law (`0 < α < 1`) as a Prokhorov limit

`exists_stable_laplace`: there are a probability measure `μ` on `ℝ` with `μ (Iic 0) = 0` and `C > 0`
such that `∫ e^{-r s} dμ(s) = e^{-C r^α}` for all `r ≥ 0` (we write `max s 0` for `s` to keep the
integrand bounded).

Construction: `X` Pareto on `(1,∞)` (density `α s^{-1-α}`), Laplace transform `φ`; then
`1 - φ(t) = t^α J(t)` with `J(t) = ∫_t^∞ (1 - e^{-u}) α u^{-1-α} du ↑ C`, so the laws `μ_n` of
`n^{-1/α}(X_1 + ⋯ + X_n)` have Laplace transforms `φ(r n^{-1/α})^n → e^{-C r^α}` and are tight
(`1 - φ(t)^n ≤ n (1 - φ(t)) ≤ C r^α`). Prokhorov gives a cluster point `μ`.
-/

open Real MeasureTheory Set Filter Topology
open scoped BoundedContinuousFunction

noncomputable section

namespace GaussianLean

/-! ### The Lévy integrand -/

/-- `k(u) = (1 - e^{-u}) α u^{-1-α}`. -/
def stK (α u : ℝ) : ℝ := (1 - rexp (-u)) * (α * u ^ (-1 - α))

/-- `J(t) = ∫_t^∞ k`. -/
def stJ (α t : ℝ) : ℝ := ∫ u in Ioi t, stK α u

/-- `C = J(0)`. -/
def stC (α : ℝ) : ℝ := stJ α 0

variable {α : ℝ}

lemma stK_nonneg (h0 : 0 < α) {u : ℝ} (hu : 0 ≤ u) : 0 ≤ stK α u :=
  mul_nonneg (by have := exp_le_one_iff.2 (neg_nonpos.2 hu); linarith)
    (mul_nonneg h0.le (rpow_nonneg hu _))

lemma stK_pos (h0 : 0 < α) {u : ℝ} (hu : 0 < u) : 0 < stK α u :=
  mul_pos (by have := Real.exp_lt_one_iff.2 (neg_neg_of_pos hu); linarith) (mul_pos h0 (rpow_pos_of_pos hu _))

lemma stK_measurable : Measurable (stK α) := by unfold stK; fun_prop

lemma stK_integrableOn (h0 : 0 < α) (h1 : α < 1) : IntegrableOn (stK α) (Ioi 0) := by
  have hs : Ioi (0:ℝ) = Ioo 0 1 ∪ Ici 1 := (Ioo_union_Ici_eq_Ioi zero_lt_one).symm
  rw [hs]
  refine IntegrableOn.union ?_ ?_
  · have hI : IntegrableOn (fun u : ℝ => α * u ^ (-α)) (Ioo 0 1) :=
      ((intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).2 (by linarith)).const_mul _
    refine hI.mono' stK_measurable.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    have hu0 : 0 < u := hu.1
    rw [Real.norm_of_nonneg (stK_nonneg h0 hu0.le), stK]
    have h1' : 1 - rexp (-u) ≤ u := by have := add_one_le_exp (-u); linarith
    have : u * u ^ (-1 - α) = u ^ (-α) := by
      rw [show -α = 1 + (-1 - α) by ring, rpow_add hu0, rpow_one]
    calc (1 - rexp (-u)) * (α * u ^ (-1 - α)) ≤ u * (α * u ^ (-1 - α)) :=
          mul_le_mul_of_nonneg_right h1' (mul_nonneg h0.le (rpow_nonneg hu0.le _))
      _ = α * u ^ (-α) := by rw [← this]; ring
  · have hI : IntegrableOn (fun u : ℝ => α * u ^ (-1 - α)) (Ioi 1) :=
      (integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one).const_mul _
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    refine hI.mono' stK_measurable.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu0 : 0 < u := lt_trans zero_lt_one hu
    rw [Real.norm_of_nonneg (stK_nonneg h0 hu0.le), stK]
    have : 0 ≤ α * u ^ (-1 - α) := mul_nonneg h0.le (rpow_nonneg hu0.le _)
    have : 0 ≤ rexp (-u) := (exp_pos _).le
    nlinarith

lemma stC_pos (h0 : 0 < α) (h1 : α < 1) : 0 < stC α := by
  unfold stC stJ
  rw [setIntegral_pos_iff_support_of_nonneg_ae
    (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu using stK_nonneg h0 (le_of_lt hu))
    (stK_integrableOn h0 h1)]
  have : Function.support (stK α) ∩ Ioi 0 = Ioi 0 :=
    inter_eq_right.2 fun u hu => (stK_pos h0 hu).ne'
  rw [this]; simp

lemma stJ_le (h0 : 0 < α) (h1 : α < 1) {t : ℝ} (ht : 0 ≤ t) : stJ α t ≤ stC α := by
  unfold stC stJ
  exact setIntegral_mono_set (stK_integrableOn h0 h1)
    (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu using stK_nonneg h0 (le_of_lt hu))
    (Eventually.of_forall (Ioi_subset_Ioi ht))

lemma stJ_tendsto (h0 : 0 < α) (h1 : α < 1) : Tendsto (stJ α) (𝓝[>] 0) (𝓝 (stC α)) := by
  have e : ∀ t, 0 ≤ t → stJ α t = ∫ u in Ioi 0, (Ioi t).indicator (stK α) u := by
    intro t ht
    unfold stJ
    rw [setIntegral_indicator measurableSet_Ioi, inter_eq_right.2 (Ioi_subset_Ioi ht)]
  have hC : stC α = ∫ u in Ioi 0, stK α u := rfl
  rw [hC]
  have : Tendsto (fun t => ∫ u in Ioi 0, (Ioi t).indicator (stK α) u) (𝓝[>] 0)
      (𝓝 (∫ u in Ioi 0, stK α u)) := by
    refine tendsto_integral_filter_of_dominated_convergence (stK α) ?_ ?_ (stK_integrableOn h0 h1) ?_
    · exact Eventually.of_forall fun t =>
        (stK_measurable.indicator measurableSet_Ioi).aestronglyMeasurable
    · refine Eventually.of_forall fun t => ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      exact (norm_indicator_le_norm_self (stK α) (s := Ioi t) (a := u)).trans (le_of_eq (Real.norm_of_nonneg (stK_nonneg h0 (le_of_lt hu))))
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT hu] with t ht
      rw [indicator_of_mem (show u ∈ Ioi t from ht.2)]
  refine this.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (e t (le_of_lt ht)).symm

/-! ### The Pareto law and its Laplace transform -/

/-- The Pareto law on `(1,∞)` with density `α s^{-1-α}`. -/
def stP (α : ℝ) : Measure ℝ :=
  (volume.restrict (Ioi 1)).withDensity (fun s => ENNReal.ofReal (α * s ^ (-1 - α)))

/-- Its Laplace transform `φ(t) = ∫ e^{-t s} dP(s)`. -/
def stPhi (α t : ℝ) : ℝ := ∫ s, rexp (-(t * max s 0)) ∂(stP α)

lemma stP_integral (h0 : 0 < α) (g : ℝ → ℝ) :
    ∫ s, g s ∂(stP α) = ∫ s in Ioi 1, α * s ^ (-1 - α) * g s := by
  rw [stP, integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
  simp only [smul_eq_mul]
  rw [ENNReal.toReal_ofReal (mul_nonneg h0.le (rpow_nonneg (by linarith [mem_Ioi.1 hs]) _))]

lemma stP_dens_integrableOn (h0 : 0 < α) : IntegrableOn (fun s : ℝ => α * s ^ (-1 - α)) (Ioi 1) :=
  (integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one).const_mul _

lemma stP_dens_integral (h0 : 0 < α) : ∫ s in Ioi 1, α * s ^ (-1 - α) = 1 := by
  rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) zero_lt_one, one_rpow,
    show (-1 - α + 1) = -α by ring, neg_div_neg_eq, mul_one_div_cancel h0.ne']

lemma stP_prob (h0 : 0 < α) : IsProbabilityMeasure (stP α) := by
  constructor
  rw [stP, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (stP_dens_integrableOn h0), stP_dens_integral h0,
    ENNReal.ofReal_one]
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  exact mul_nonneg h0.le (rpow_nonneg (by linarith [mem_Ioi.1 hs]) _)

lemma stPhi_eq (h0 : 0 < α) (t : ℝ) :
    stPhi α t = ∫ s in Ioi 1, α * s ^ (-1 - α) * rexp (-(t * s)) := by
  rw [stPhi, stP_integral h0]
  refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
  simp only [max_eq_left (le_of_lt (lt_trans zero_lt_one (mem_Ioi.1 hs)))]

lemma stPhi_zero (h0 : 0 < α) : stPhi α 0 = 1 := by
  have := stP_prob h0
  simp [stPhi]

lemma stPhi_nonneg (t : ℝ) : 0 ≤ stPhi α t := integral_nonneg fun _ => (exp_pos _).le

/-- `1 - φ(t) = t^α J(t)`. -/
lemma one_sub_stPhi (h0 : 0 < α) {t : ℝ} (ht : 0 < t) : 1 - stPhi α t = t ^ α * stJ α t := by
  have hI1 := stP_dens_integrableOn h0
  have hI2 : IntegrableOn (fun s : ℝ => α * s ^ (-1 - α) * rexp (-(t * s))) (Ioi 1) := by
    refine hI1.mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hs0 : 0 < s := lt_trans zero_lt_one hs
    have hd : 0 ≤ α * s ^ (-1 - α) := mul_nonneg h0.le (rpow_nonneg hs0.le _)
    rw [Real.norm_of_nonneg (mul_nonneg hd (exp_pos _).le)]
    have : rexp (-(t * s)) ≤ 1 := exp_le_one_iff.2 (by nlinarith)
    nlinarith
  have e1 : 1 - stPhi α t = ∫ s in Ioi 1, (α * s ^ (-1 - α) - α * s ^ (-1 - α) * rexp (-(t * s))) := by
    rw [integral_sub hI1 hI2, stP_dens_integral h0, stPhi_eq h0]
  rw [e1]
  have e : ∀ s ∈ Ioi (1:ℝ), α * s ^ (-1 - α) - α * s ^ (-1 - α) * rexp (-(t * s)) =
      t ^ (1 + α) * stK α (t * s) := by
    intro s hs
    have hs0 : 0 < s := lt_trans zero_lt_one hs
    rw [stK, mul_rpow ht.le hs0.le]
    have : t ^ (1 + α) * t ^ (-1 - α) = 1 := by
      rw [← rpow_add ht]; simp
    calc α * s ^ (-1 - α) - α * s ^ (-1 - α) * rexp (-(t * s))
        = (t ^ (1 + α) * t ^ (-1 - α)) * ((1 - rexp (-(t * s))) * (α * s ^ (-1 - α))) := by
          rw [this]; ring
      _ = _ := by ring
  rw [setIntegral_congr_fun measurableSet_Ioi e, integral_const_mul,
    integral_comp_mul_left_Ioi (stK α) 1 ht, mul_one, smul_eq_mul, stJ, ← mul_assoc]
  congr 1
  rw [← rpow_neg_one, ← rpow_add ht]; ring_nf

/-! ### The normalized sums `μ_n` -/

/-- `x ↦ n^{-1/α} ∑ max(xᵢ, 0)`. -/
def stMap (α : ℝ) (n : ℕ) (x : Fin n → ℝ) : ℝ := (n : ℝ) ^ (-1 / α) * ∑ i, max (x i) 0

lemma stMap_nonneg (n : ℕ) (x : Fin n → ℝ) : 0 ≤ stMap α n x :=
  mul_nonneg (rpow_nonneg (Nat.cast_nonneg _) _) (Finset.sum_nonneg fun _ _ => le_max_right _ _)

lemma stMap_continuous (n : ℕ) : Continuous (stMap α n) := by unfold stMap; fun_prop

/-- `μ_n`: the law of `n^{-1/α}(X_1 + ⋯ + X_n)`. -/
def stMu (α : ℝ) (n : ℕ) : Measure ℝ := (Measure.pi fun _ : Fin n => stP α).map (stMap α n)

lemma stMu_prob (h0 : 0 < α) (n : ℕ) : IsProbabilityMeasure (stMu α n) := by
  have := stP_prob h0
  exact (Measure.isProbabilityMeasure_map_iff (stMap_continuous n).measurable.aemeasurable).2 inferInstance

lemma stMu_laplace (h0 : 0 < α) (n : ℕ) (r : ℝ) :
    ∫ s, rexp (-(r * max s 0)) ∂(stMu α n) = stPhi α (r * (n : ℝ) ^ (-1 / α)) ^ n := by
  have := stP_prob h0
  rw [stMu, integral_map (stMap_continuous n).measurable.aemeasurable (by fun_prop)]
  have e : ∀ x : Fin n → ℝ, rexp (-(r * max (stMap α n x) 0)) =
      ∏ i, rexp (-((r * (n : ℝ) ^ (-1 / α)) * max (x i) 0)) := by
    intro x
    rw [max_eq_left (stMap_nonneg n x), ← Real.exp_sum, stMap, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun _ _ => ?_
    ring
  simp_rw [e]
  rw [integral_fintype_prod_eq_prod (fun _ s => rexp (-((r * (n : ℝ) ^ (-1 / α)) * max s 0)))]
  simp [stPhi]

lemma stT_rpow (h0 : 0 < α) {r : ℝ} (hr : 0 ≤ r) (n : ℕ) :
    (r * (n : ℝ) ^ (-1 / α)) ^ α = r ^ α * (n : ℝ)⁻¹ := by
  rw [mul_rpow hr (rpow_nonneg (Nat.cast_nonneg _) _), ← rpow_mul (Nat.cast_nonneg _),
    show -1 / α * α = -1 by field_simp, rpow_neg_one]

lemma stPhi_pow_tendsto (h0 : 0 < α) (h1 : α < 1) {r : ℝ} (hr : 0 ≤ r) :
    Tendsto (fun n : ℕ => stPhi α (r * (n : ℝ) ^ (-1 / α)) ^ n) atTop
      (𝓝 (rexp (-(stC α * r ^ α)))) := by
  rcases hr.eq_or_lt with rfl | hr
  · simp [stPhi_zero h0, zero_rpow h0.ne']
  set t : ℕ → ℝ := fun n => r * (n : ℝ) ^ (-1 / α) with ht
  have htl : Tendsto t atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have := ((tendsto_rpow_neg_atTop (y := 1 / α) (by positivity)).comp
        tendsto_natCast_atTop_atTop).const_mul r
      simp only [mul_zero] at this
      refine this.congr fun n => ?_
      simp [ht, neg_div]
    · filter_upwards [eventually_ge_atTop 1] with n hn
      exact mul_pos hr (rpow_pos_of_pos (by exact_mod_cast hn) _)
  have hJ := (stJ_tendsto h0 h1).comp htl
  refine (Real.tendsto_one_add_pow_exp_of_tendsto (g := fun n => stPhi α (t n) - 1) ?_).congr
    (fun n => by simp [ht])
  have : Tendsto (fun n => -(r ^ α * stJ α (t n))) atTop (𝓝 (-(stC α * r ^ α))) := by
    have := (hJ.const_mul (r ^ α)).neg
    simpa [mul_comm] using this
  refine this.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have htn : 0 < t n := mul_pos hr (rpow_pos_of_pos (by exact_mod_cast hn) _)
  have := one_sub_stPhi h0 htn
  rw [stT_rpow h0 hr.le] at this
  calc -(r ^ α * stJ α (t n)) = (n : ℝ) * (-(r ^ α * (n : ℝ)⁻¹ * stJ α (t n))) := by
        field_simp
    _ = (n : ℝ) * (stPhi α (t n) - 1) := by rw [← this]; ring

/-- Uniform tail bound: `μ_n{|s| > M} ≤ C M^{-α} / (1 - e^{-1})`. -/
lemma stMu_tail (h0 : 0 < α) (h1 : α < 1) (n : ℕ) {M : ℝ} (hM : 0 < M) :
    stMu α n {x | M < ‖x‖} ≤ ENNReal.ofReal (stC α * M ^ (-α) / (1 - rexp (-1))) := by
  have := stMu_prob h0 n
  have hc : 0 < 1 - rexp (-1) := by have := Real.exp_lt_one_iff.2 (show (-1:ℝ) < 0 by norm_num); linarith
  set h : ℝ → ℝ := fun x => 1 - rexp (-(M⁻¹ * max x 0)) with hh
  have hneg : stMu α n (Iio 0) = 0 := by
    rw [stMu, Measure.map_apply (stMap_continuous n).measurable measurableSet_Iio]
    have : stMap α n ⁻¹' Iio 0 = ∅ := by
      ext x; simp [not_lt.2 (stMap_nonneg n x)]
    rw [this, measure_empty]
  have hsub : {x : ℝ | M < ‖x‖} ⊆ Iio 0 ∪ {x | 1 - rexp (-1) ≤ h x} := by
    intro x hx
    simp only [mem_ofPred_eq, Real.norm_eq_abs] at hx
    rcases lt_or_ge x 0 with hx0 | hx0
    · exact Or.inl hx0
    · right
      rw [abs_of_nonneg hx0] at hx
      simp only [mem_ofPred_eq, hh, max_eq_left hx0]
      have : 1 < M⁻¹ * x := by rw [inv_mul_eq_div, one_lt_div hM]; exact hx
      have := Real.exp_le_exp.2 (show -(M⁻¹ * x) ≤ -1 by linarith)
      linarith
  have hE : Integrable (fun x : ℝ => rexp (-(M⁻¹ * max x 0))) (stMu α n) := by
    refine (integrable_const (1:ℝ)).mono' (by fun_prop) (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (exp_pos _).le]
    exact exp_le_one_iff.2 (by have := le_max_right x 0; have := inv_pos.2 hM; nlinarith)
  have hint : Integrable h (stMu α n) := (integrable_const 1).sub hE
  have hval : ∫ x, h x ∂(stMu α n) = 1 - stPhi α (M⁻¹ * (n : ℝ) ^ (-1 / α)) ^ n := by
    rw [hh, integral_sub (integrable_const _) hE, integral_const, stMu_laplace h0]
    simp
  have hbd : ∫ x, h x ∂(stMu α n) ≤ stC α * M ^ (-α) := by
    rw [hval]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [pow_zero, sub_self]
      exact mul_nonneg (stC_pos h0 h1).le (rpow_nonneg hM.le _)
    set t := M⁻¹ * (n : ℝ) ^ (-1 / α) with ht
    have htp : 0 < t := mul_pos (inv_pos.2 hM) (rpow_pos_of_pos (by exact_mod_cast hn) _)
    have hφ := stPhi_nonneg (α := α) t
    have hB := one_add_mul_le_pow (show (-2:ℝ) ≤ stPhi α t - 1 by linarith) n
    rw [add_sub_cancel] at hB
    have h1φ := one_sub_stPhi h0 htp
    rw [ht, stT_rpow h0 (inv_pos.2 hM).le, inv_rpow hM.le, ← rpow_neg hM.le, ← ht] at h1φ
    have hJ := stJ_le h0 h1 htp.le
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    have hMp : 0 < M ^ (-α) := rpow_pos_of_pos hM _
    have : (n : ℝ) * (1 - stPhi α t) = M ^ (-α) * stJ α t := by
      rw [h1φ]; field_simp
    nlinarith
  have hmk := mul_meas_ge_le_integral_of_nonneg (μ := stMu α n)
    (Eventually.of_forall fun x => by
      simp only [Pi.zero_apply, hh, sub_nonneg]
      exact exp_le_one_iff.2 (by have := le_max_right x 0; have := inv_pos.2 hM; nlinarith))
    hint (1 - rexp (-1))
  calc stMu α n {x | M < ‖x‖} ≤ stMu α n (Iio 0 ∪ {x | 1 - rexp (-1) ≤ h x}) := measure_mono hsub
    _ ≤ stMu α n (Iio 0) + stMu α n {x | 1 - rexp (-1) ≤ h x} := measure_union_le _ _
    _ = ENNReal.ofReal ((stMu α n).real {x | 1 - rexp (-1) ≤ h x}) := by
        rw [hneg, zero_add, ofReal_measureReal]
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [le_div_iff₀ hc]
        nlinarith

/-! ### The Prokhorov limit -/

/-- **The one-sided `α`-stable law**: a probability measure `μ` on `(0,∞)` with
`∫ e^{-r s} dμ(s) = e^{-C r^α}` (`C = stC α > 0`), for every `r ≥ 0`. -/
theorem exists_stable_laplace (h0 : 0 < α) (h1 : α < 1) :
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ μ (Iic 0) = 0 ∧
      ∀ r, 0 ≤ r → ∫ s, rexp (-(r * max s 0)) ∂μ = rexp (-(stC α * r ^ α)) := by
  let u : ℕ → ProbabilityMeasure ℝ := fun n => ⟨stMu α n, stMu_prob h0 n⟩
  have hc : 0 < 1 - rexp (-1) := by
    have := Real.exp_lt_one_iff.2 (show (-1:ℝ) < 0 by norm_num); linarith
  have hT : IsTightMeasureSet {((μ : ProbabilityMeasure ℝ) : Measure ℝ) | μ ∈ range u} := by
    apply isTightMeasureSet_of_tendsto_measure_norm_gt
    have hlim : Tendsto (fun M : ℝ => ENNReal.ofReal (stC α * M ^ (-α) / (1 - rexp (-1)))) atTop
        (𝓝 0) := by
      have := ((tendsto_rpow_neg_atTop h0).const_mul (stC α)).div_const (1 - rexp (-1))
      simp only [mul_zero, zero_div] at this
      simpa using ENNReal.tendsto_ofReal this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Eventually.of_forall fun _ => bot_le) ?_
    filter_upwards [eventually_gt_atTop 0] with M hM
    refine iSup₂_le ?_
    rintro μ ⟨ν, ⟨n, rfl⟩, rfl⟩
    exact stMu_tail h0 h1 n hM
  obtain ⟨μ, -, hμ⟩ := (isCompact_closure_of_isTightMeasureSet hT).exists_mapClusterPt
    (f := atTop) (u := u) (tendsto_principal.2 (Eventually.of_forall fun n =>
      subset_closure (mem_range_self n)))
  have hL : ∀ r, 0 ≤ r → ∫ s, rexp (-(r * max s 0)) ∂(μ : Measure ℝ) = rexp (-(stC α * r ^ α)) := by
    intro r hr
    have hb : ∀ s : ℝ, ‖rexp (-(r * max s 0))‖ ≤ 1 := fun s => by
      rw [Real.norm_of_nonneg (exp_pos _).le]
      exact exp_le_one_iff.2 (by have := le_max_right s 0; nlinarith)
    let G : ℝ →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
      (fun s => rexp (-(r * max s 0))) (by fun_prop) 1 hb
    have hcont := (ProbabilityMeasure.continuous_integral_boundedContinuousFunction G).tendsto μ
    have h2 := hμ.tendsto_comp hcont
    have h3 : Tendsto ((fun ν : ProbabilityMeasure ℝ => ∫ x, G x ∂(ν : Measure ℝ)) ∘ u) atTop
        (𝓝 (rexp (-(stC α * r ^ α)))) := by
      refine (stPhi_pow_tendsto h0 h1 hr).congr fun n => ?_
      simp only [G, BoundedContinuousFunction.coe_ofNormedAddCommGroup, u]
      exact (stMu_laplace h0 n r).symm
    have := eq_of_nhds_neBot (ClusterPt.mono (f := map _ atTop) h2 h3)
    simpa [G] using this
  refine ⟨μ, inferInstance, ?_, hL⟩
  -- `μ (Iic 0) = lim ∫ e^{-n s⁺} dμ = lim e^{-C n^α} = 0`
  have hA : Tendsto (fun n : ℕ => ∫ s, rexp (-((n : ℝ) * max s 0)) ∂(μ : Measure ℝ)) atTop
      (𝓝 (∫ s, (Iic (0:ℝ)).indicator 1 s ∂(μ : Measure ℝ))) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => 1) (fun n => by fun_prop)
      (integrable_const 1) (fun n => Eventually.of_forall fun s => ?_)
      (Eventually.of_forall fun s => ?_)
    · rw [Real.norm_of_nonneg (exp_pos _).le]
      exact exp_le_one_iff.2 (by have := le_max_right s 0; have := Nat.cast_nonneg (α := ℝ) n; nlinarith)
    · rcases le_or_gt s 0 with hs | hs
      · simp [max_eq_right hs, indicator_of_mem (show s ∈ Iic 0 from hs)]
      · rw [indicator_of_notMem (show s ∉ Iic 0 from not_le.2 hs), max_eq_left hs.le]
        have := (tendsto_exp_neg_atTop_nhds_zero.comp
          (tendsto_natCast_atTop_atTop.atTop_mul_const hs))
        simpa [Function.comp_def] using this
  have hB : Tendsto (fun n : ℕ => ∫ s, rexp (-((n : ℝ) * max s 0)) ∂(μ : Measure ℝ)) atTop (𝓝 0) := by
    have : Tendsto (fun n : ℕ => rexp (-(stC α * (n : ℝ) ^ α))) atTop (𝓝 0) :=
      tendsto_exp_neg_atTop_nhds_zero.comp
        (((tendsto_rpow_atTop h0).comp tendsto_natCast_atTop_atTop).const_mul_atTop (stC_pos h0 h1))
    exact this.congr fun n => (hL n (Nat.cast_nonneg n)).symm
  have h0' := tendsto_nhds_unique hA hB
  rw [integral_indicator_one measurableSet_Iic] at h0'
  exact (measureReal_eq_zero_iff).1 h0'

end GaussianLean

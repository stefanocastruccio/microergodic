import Mathlib

/-!
# Power terms III: a Gamma integral beyond the convergence half-line
(auxiliary for Lemma `lem:power` of the paper: computing the constant `c_{d,s}` for `s > 0`.)

For `m ∈ ℕ`, `b ≥ 1` and `a > -m`, `a ∉ {0, -1, -2, …}`,
`∫_0^∞ u^{a-1} e^{-bu} (1 - e^{-u})^m du = Γ(a) ∑_{j ≤ m} (-1)^j C(m,j) (b+j)^{-a}`.
For `a > 0` this is the binomial expansion plus Euler's integral; below the half-line one integrates by parts
(`u^{a-1} = (u^a/a)'`), which lowers `m` by one and raises `a` by one.
-/

open Real MeasureTheory Filter Topology Set

noncomputable section

namespace GaussianLean

/-- The integrand `u^{a-1} e^{-bu}(1-e^{-u})^m`. -/
def gIntegrand (m : ℕ) (a b u : ℝ) : ℝ := u ^ (a - 1) * (exp (-b * u) * (1 - exp (-u)) ^ m)

/-- The integral `J_m(a, b)`. -/
def gJ (m : ℕ) (a b : ℝ) : ℝ := ∫ u in Ioi 0, gIntegrand m a b u

/-- The finite difference `Δ_m(a, b) = ∑_{j ≤ m} (-1)^j C(m,j) (b+j)^{-a}`. -/
def gDelta (m : ℕ) (a b : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (m + 1), (-1 : ℝ) ^ j * (m.choose j : ℝ) * (b + j) ^ (-a)

lemma one_sub_exp_neg_nonneg {u : ℝ} (hu : 0 ≤ u) : 0 ≤ 1 - exp (-u) := by
  have := exp_le_one_iff.2 (neg_nonpos.2 hu); linarith

lemma one_sub_exp_neg_le {u : ℝ} : 1 - exp (-u) ≤ u := by
  have := add_one_le_exp (-u); linarith

lemma one_sub_exp_neg_le_one {u : ℝ} : 1 - exp (-u) ≤ 1 := by
  have := exp_pos (-u); linarith

lemma gIntegrand_bound {m : ℕ} {a b u : ℝ} (hb : 1 ≤ b) (hu : 0 < u) :
    ‖gIntegrand m a b u‖ ≤ exp (-u) * u ^ (a + m - 1) := by
  have h1 : 0 ≤ 1 - exp (-u) := one_sub_exp_neg_nonneg hu.le
  rw [gIntegrand, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have h2 : (1 - exp (-u)) ^ m ≤ u ^ m := pow_le_pow_left₀ h1 one_sub_exp_neg_le m
  have h3 : exp (-b * u) ≤ exp (-u) := exp_le_exp.2 (by nlinarith)
  calc u ^ (a - 1) * (exp (-b * u) * (1 - exp (-u)) ^ m) ≤ u ^ (a - 1) * (exp (-u) * u ^ m) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul h3 h2 (by positivity) (by positivity)
    _ = exp (-u) * u ^ (a + m - 1) := by
        rw [show a + m - 1 = (a - 1) + m by ring, rpow_add hu, rpow_natCast]; ring

lemma continuousOn_gIntegrand (m : ℕ) (a b : ℝ) : ContinuousOn (gIntegrand m a b) (Ioi 0) := by
  intro u hu
  apply ContinuousAt.continuousWithinAt
  unfold gIntegrand
  have : ContinuousAt (fun u : ℝ => u ^ (a - 1)) u :=
    continuousAt_id.rpow_const (Or.inl (ne_of_gt hu))
  exact this.mul (by fun_prop)

lemma integrableOn_gIntegrand {m : ℕ} {a b : ℝ} (hb : 1 ≤ b) (ha : 0 < a + m) :
    IntegrableOn (gIntegrand m a b) (Ioi 0) := by
  refine (GammaIntegral_convergent ha).mono' ((continuousOn_gIntegrand m a b).aestronglyMeasurable
    measurableSet_Ioi) ?_
  rw [ae_restrict_iff' measurableSet_Ioi]
  exact Eventually.of_forall fun u hu => gIntegrand_bound hb hu

/-- Euler's integral with a rate: `∫_0^∞ u^{a-1} e^{-cu} du = Γ(a) c^{-a}`. -/
lemma integral_rpow_exp_rate {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    ∫ u in Ioi 0, u ^ (a - 1) * exp (-c * u) = Gamma a * c ^ (-a) := by
  have h := integral_rpow_mul_exp_neg_mul_rpow (p := 1) (q := a - 1) (b := c) one_pos (by linarith) hc
  simp only [rpow_one, div_one, sub_add_cancel] at h
  rw [h]; ring

/-- **Base case** `a > 0`. -/
theorem gJ_eq_of_pos {m : ℕ} {a b : ℝ} (hb : 1 ≤ b) (ha : 0 < a) : gJ m a b = Gamma a * gDelta m a b := by
  have hexp : ∀ u : ℝ, gIntegrand m a b u =
      ∑ j ∈ Finset.range (m + 1), (-1 : ℝ) ^ j * (m.choose j : ℝ) * (u ^ (a - 1) * exp (-(b + j) * u)) := by
    intro u
    rw [gIntegrand, show (1:ℝ) - exp (-u) = -exp (-u) + 1 by ring, add_pow, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [neg_pow, one_pow, mul_one, ← exp_natCast_mul]
    have : exp (-b * u) * exp (j * -u) = exp (-(b + j) * u) := by rw [← exp_add]; ring_nf
    rw [← this]; ring
  rw [gJ, integral_congr_ae (Eventually.of_forall hexp), integral_finsetSum _]
  · rw [gDelta, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_const_mul, integral_rpow_exp_rate ha (by positivity)]; ring
  · intro j _
    refine Integrable.const_mul ?_ _
    have := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := a - 1) (b := b + j) (by linarith)
      one_pos (by positivity)
    simpa only [rpow_one, neg_mul, IntegrableOn] using this

/-- The finite-difference identity behind the integration by parts. -/
lemma gDelta_succ (n : ℕ) {a b : ℝ} (hb : 0 < b) :
    gDelta (n + 1) a b = b * gDelta (n + 1) (a + 1) b - (n + 1) * gDelta n (a + 1) (b + 1) := by
  have key : gDelta (n + 1) a b - b * gDelta (n + 1) (a + 1) b =
      ∑ j ∈ Finset.range (n + 2), (-1 : ℝ) ^ j * ((n + 1).choose j : ℝ) * j * (b + j) ^ (-(a + 1)) := by
    rw [gDelta, gDelta, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hbj : 0 < b + j := by positivity
    have : (b + j) ^ (-a) = (b + j) * (b + j) ^ (-(a + 1)) := by
      rw [show -a = 1 + -(a + 1) by ring, rpow_add hbj, rpow_one]
    rw [this]; ring
  have key2 : ∑ j ∈ Finset.range (n + 2), (-1 : ℝ) ^ j * ((n + 1).choose j : ℝ) * j * (b + j) ^ (-(a + 1))
      = -((n + 1) * gDelta n (a + 1) (b + 1)) := by
    rw [Finset.sum_range_succ', gDelta, Finset.mul_sum, ← Finset.sum_neg_distrib]
    simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hc : ((n + 1).choose (i + 1) : ℝ) * ((i : ℝ) + 1) = (n + 1) * (n.choose i : ℝ) := by
      exact_mod_cast (Nat.add_one_mul_choose_eq n i).symm
    push_cast
    rw [show b + (i + 1) = b + 1 + i by ring, pow_succ]
    linear_combination (-(-1 : ℝ) ^ i * (b + 1 + i) ^ (-(a + 1))) * hc
  linarith

/-- Boundary behaviour at `0⁺`: `u^a e^{-bu}(1-e^{-u})^m → 0` when `a + m > 0`. -/
lemma tendsto_boundary_zero {m : ℕ} {a b : ℝ} (hb : 1 ≤ b) (ha : 0 < a + m) :
    Tendsto (fun u : ℝ => u ^ a / a * (exp (-b * u) * (1 - exp (-u)) ^ m)) (𝓝[>] 0) (𝓝 0) := by
  have hlim : Tendsto (fun u : ℝ => |a⁻¹| * u ^ (a + m)) (𝓝[>] 0) (𝓝 0) := by
    have hc : ContinuousAt (fun u : ℝ => u ^ (a + m)) 0 :=
      continuousAt_id.rpow_const (Or.inr ha.le)
    have := (hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))).const_mul (|a⁻¹|)
    simpa [zero_rpow ha.ne'] using this
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u)
  have h1 : 0 ≤ 1 - exp (-u) := one_sub_exp_neg_nonneg hu.le
  have h2 : (1 - exp (-u)) ^ m ≤ u ^ m := pow_le_pow_left₀ h1 one_sub_exp_neg_le m
  have h3 : exp (-b * u) ≤ 1 := exp_le_one_iff.2 (by nlinarith)
  rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos (rpow_pos_of_pos hu a),
    abs_of_nonneg (by positivity : 0 ≤ exp (-b * u) * (1 - exp (-u)) ^ m), div_eq_mul_inv, abs_inv,
    rpow_add hu, rpow_natCast]
  calc u ^ a * |a|⁻¹ * (exp (-b * u) * (1 - exp (-u)) ^ m) ≤ u ^ a * |a|⁻¹ * (1 * u ^ m) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul h3 h2 (by positivity) zero_le_one
    _ = |a|⁻¹ * (u ^ a * u ^ m) := by ring

/-- Boundary behaviour at `∞`. -/
lemma tendsto_boundary_top {m : ℕ} {a b : ℝ} (hb : 1 ≤ b) :
    Tendsto (fun u : ℝ => u ^ a / a * (exp (-b * u) * (1 - exp (-u)) ^ m)) atTop (𝓝 0) := by
  have hlim := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero a 1 one_pos).const_mul (|a⁻¹|)
  rw [mul_zero] at hlim
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [eventually_gt_atTop 0] with u hu
  have h1 : 0 ≤ 1 - exp (-u) := one_sub_exp_neg_nonneg hu.le
  have h2 : (1 - exp (-u)) ^ m ≤ 1 := pow_le_one₀ h1 one_sub_exp_neg_le_one
  have h3 : exp (-b * u) ≤ exp (-1 * u) := exp_le_exp.2 (by nlinarith)
  rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos (rpow_pos_of_pos hu a),
    abs_of_nonneg (by positivity : 0 ≤ exp (-b * u) * (1 - exp (-u)) ^ m), div_eq_mul_inv, abs_inv]
  calc u ^ a * |a|⁻¹ * (exp (-b * u) * (1 - exp (-u)) ^ m) ≤ u ^ a * |a|⁻¹ * (exp (-1 * u) * 1) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul h3 h2 (by positivity) (by positivity)
    _ = |a|⁻¹ * (u ^ a * exp (-1 * u)) := by ring

/-- **Integration by parts.** For `a ≠ 0`, `a + m + 1 > 0`:
`J_{m+1}(a,b) = (b/a) J_{m+1}(a+1,b) - ((m+1)/a) J_m(a+1,b+1)`. -/
theorem gJ_ibp {n : ℕ} {a b : ℝ} (hb : 1 ≤ b) (ha0 : a ≠ 0) (ha : 0 < a + (n + 1 : ℕ)) :
    gJ (n + 1) a b = b / a * gJ (n + 1) (a + 1) b - (n + 1) / a * gJ n (a + 1) (b + 1) := by
  set u : ℝ → ℝ := fun x => x ^ a / a
  set v : ℝ → ℝ := fun x => exp (-b * x) * (1 - exp (-x)) ^ (n + 1)
  set v' : ℝ → ℝ := fun x => -b * (exp (-b * x) * (1 - exp (-x)) ^ (n + 1)) +
    (n + 1) * (exp (-(b + 1) * x) * (1 - exp (-x)) ^ n)
  have hu : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt u (x ^ (a - 1)) x := by
    intro x hx
    have := (hasDerivAt_rpow_const (p := a) (Or.inl (ne_of_gt hx))).div_const a
    convert this using 1; field_simp
  have hv : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt v (v' x) x := by
    intro x _
    have h1 : HasDerivAt (fun x => exp (-b * x)) (exp (-b * x) * -b) x := by
      simpa using ((hasDerivAt_id x).const_mul (-b)).exp
    have h2 : HasDerivAt (fun x => 1 - exp (-x)) (exp (-x)) x := by
      simpa using ((hasDerivAt_id x).neg.exp).const_sub 1
    have := h1.mul (h2.pow (n + 1))
    convert this using 1
    simp only [v', Nat.cast_add, Nat.cast_one, add_tsub_cancel_right]
    have : exp (-(b + 1) * x) = exp (-b * x) * exp (-x) := by rw [← exp_add]; ring_nf
    rw [this]; simp only [Pi.pow_apply]; ring
  have hint1 : IntegrableOn (fun x => x ^ (a - 1) * v x) (Ioi 0) :=
    integrableOn_gIntegrand (m := n + 1) hb ha
  have hJ1 : IntegrableOn (gIntegrand (n + 1) (a + 1) b) (Ioi 0) :=
    integrableOn_gIntegrand hb (by push_cast at ha ⊢; linarith)
  have hJ2 : IntegrableOn (gIntegrand n (a + 1) (b + 1)) (Ioi 0) :=
    integrableOn_gIntegrand (by linarith) (by push_cast at ha ⊢; linarith)
  have huv' : ∀ x, u x * v' x = -(b / a) * gIntegrand (n + 1) (a + 1) b x +
      (n + 1) / a * gIntegrand n (a + 1) (b + 1) x := by
    intro x; simp only [u, v', gIntegrand, add_sub_cancel_right]; ring
  have hint2 : IntegrableOn (fun x => u x * v' x) (Ioi 0) := by
    simp_rw [huv']; exact (hJ1.const_mul _).add (hJ2.const_mul _)
  have hibp := integral_Ioi_mul_deriv_eq_deriv_mul hu hv hint2 hint1
    (tendsto_boundary_zero hb ha) (tendsto_boundary_top hb)
  simp only [sub_zero, zero_sub] at hibp
  have e1 : gJ (n + 1) a b = ∫ x in Ioi 0, x ^ (a - 1) * v x := rfl
  have e2 : ∫ x in Ioi 0, x ^ (a - 1) * v x = -∫ x in Ioi 0, u x * v' x := by rw [hibp]; ring
  rw [e1, e2]
  simp_rw [huv']
  rw [integral_add (hJ1.const_mul _) (hJ2.const_mul _), integral_const_mul, integral_const_mul]
  simp only [gJ]; ring

/-- **The analytically continued Euler integral.** -/
theorem gJ_eq (n : ℕ) : ∀ (m : ℕ) {a b : ℝ}, 1 ≤ b → -(n : ℝ) < a → 0 < a + m →
    (∀ k : ℕ, a ≠ -(k : ℝ)) → gJ m a b = Gamma a * gDelta m a b := by
  induction n with
  | zero =>
    intro m a b hb ha _ _
    exact gJ_eq_of_pos hb (by simpa using ha)
  | succ n ih =>
    intro m a b hb ha ham hk
    by_cases hpos : 0 < a
    · exact gJ_eq_of_pos hb hpos
    have ha0 : a ≠ 0 := by simpa using hk 0
    have hneg : a < 0 := lt_of_le_of_ne (not_lt.1 hpos) ha0
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := by
      rcases m with _ | m'
      · simp at ham; linarith
      · exact ⟨m', rfl⟩
    have hk' : ∀ k : ℕ, a + 1 ≠ -(k : ℝ) := by
      intro k h; apply hk (k + 1); push_cast; linarith
    have ha' : -(n : ℝ) < a + 1 := by push_cast at ha; linarith
    rw [gJ_ibp hb ha0 ham, ih (m' + 1) hb ha' (by push_cast at ham ⊢; linarith) hk',
      ih m' (by linarith) ha' (by push_cast at ham ⊢; linarith) hk',
      Gamma_add_one ha0, gDelta_succ m' (a := a) (by linarith : (0 : ℝ) < b)]
    field_simp

/-- Convenience form: `J_m(a,1) = Γ(a) Δ_m(a,1)` for every non-integer... `a > -m`, `a ∉ -ℕ`. -/
theorem gJ_eq' {m : ℕ} {a b : ℝ} (hb : 1 ≤ b) (ham : 0 < a + m) (hk : ∀ k : ℕ, a ≠ -(k : ℝ)) :
    gJ m a b = Gamma a * gDelta m a b :=
  gJ_eq m m hb (by linarith) ham hk

/-- `J_m(a,b) > 0`. -/
theorem gJ_pos {m : ℕ} {a b : ℝ} (hb : 1 ≤ b) (ham : 0 < a + m) : 0 < gJ m a b := by
  rw [gJ]
  have hint := integrableOn_gIntegrand (m := m) hb ham
  rw [integral_pos_iff_support_of_nonneg_ae _ hint]
  · have : Ioi (0 : ℝ) ⊆ Function.support (gIntegrand m a b) := by
      intro u (hu : 0 < u)
      have : 0 < 1 - exp (-u) := by have := exp_lt_one_iff.2 (neg_lt_zero.2 hu); linarith
      exact (by unfold gIntegrand; positivity : 0 < gIntegrand m a b u).ne'
    rw [Measure.restrict_apply' measurableSet_Ioi, inter_eq_right.2 this]
    simp
  · rw [EventuallyLE, ae_restrict_iff' measurableSet_Ioi]
    exact Eventually.of_forall fun u (hu : 0 < u) => by
      have := one_sub_exp_neg_nonneg hu.le
      show 0 ≤ gIntegrand m a b u
      unfold gIntegrand; positivity

end GaussianLean

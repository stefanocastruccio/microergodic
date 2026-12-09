import Mathlib

/-!
# The spherical Bessel-type function `j_k(R) = ∫₀^π sin^k θ cos(R cos θ) dθ`

For `d = k + 2`, `j_k(|ω|)` is (up to a positive constant) the Fourier transform of the uniform measure on the unit
sphere of `ℝ^d`. Instead of Hankel's asymptotic expansion (absent from Mathlib) we prove the two consequences used
for Proposition `prop:oscill`, by an energy method for the Bessel equation `R j'' + (k+1) j' + R j = 0`:
with `a = (k+1)/2`, `u = R^a j` solves `u'' = (q/R² - 1) u`, `q = a(a-1)`, so `E = u² + u'²` satisfies
`|E'| ≤ |q| E / R²` and is bounded above and below on `[1, ∞)` (Grönwall). Hence
* `abs_sphJ_le`: `|j_k(R)| ≤ C (1+R)^{-(k+1)/2}`;
* `sphJ_block_lower`: `∫_x^{x+L} R^{k+1} j_k(R)² dR ≥ c > 0` for all large `x` (the averaged Hankel asymptotic);
* `not_integrableOn_sphJ_sq`: `∫_1^∞ r^k j_k(ρ r)² dr = ∞` for `ρ > 0`.
-/

open Real MeasureTheory Set Filter Topology

noncomputable section

namespace GaussianLean

/-- `j_k(R) = ∫₀^π sin^k θ cos(R cos θ) dθ`. -/
def sphJ (k : ℕ) (R : ℝ) : ℝ := ∫ θ in (0 : ℝ)..π, sin θ ^ k * cos (R * cos θ)

/-- `j_k'`. -/
def sphJ1 (k : ℕ) (R : ℝ) : ℝ := ∫ θ in (0 : ℝ)..π, -(sin θ ^ k * cos θ) * sin (R * cos θ)

/-- `j_k''`. -/
def sphJ2 (k : ℕ) (R : ℝ) : ℝ := ∫ θ in (0 : ℝ)..π, (-(sin θ ^ k * cos θ) * cos θ) * cos (R * cos θ)

lemma hasDerivAt_integral_mul_cos {w h : ℝ → ℝ} (hw : Continuous w) (hh : Continuous h) (R : ℝ) :
    HasDerivAt (fun R => ∫ θ in (0 : ℝ)..π, w θ * cos (R * h θ))
      (∫ θ in (0 : ℝ)..π, -(w θ * h θ) * sin (R * h θ)) R := by
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := fun R θ => w θ * cos (R * h θ)) (F' := fun R θ => -(w θ * h θ) * sin (R * h θ))
    (s := univ) (bound := fun θ => |w θ * h θ|) univ_mem
    (Eventually.of_forall fun R => (hw.mul (continuous_cos.comp (continuous_const.mul hh))).aestronglyMeasurable)
    ((hw.mul (continuous_cos.comp (continuous_const.mul hh))).intervalIntegrable _ _)
    ((hw.mul hh).neg.mul (continuous_sin.comp (continuous_const.mul hh))).aestronglyMeasurable
    (Eventually.of_forall fun θ _ R _ => ?_) ((hw.mul hh).abs.intervalIntegrable _ _)
    (Eventually.of_forall fun θ _ R _ => ?_)).2
  · rw [Real.norm_eq_abs, abs_mul, abs_neg]
    exact mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _)
  · have := ((hasDerivAt_id' R).mul_const (h θ)).cos.const_mul (w θ)
    convert this using 1; ring

lemma hasDerivAt_integral_mul_sin {w h : ℝ → ℝ} (hw : Continuous w) (hh : Continuous h) (R : ℝ) :
    HasDerivAt (fun R => ∫ θ in (0 : ℝ)..π, w θ * sin (R * h θ))
      (∫ θ in (0 : ℝ)..π, (w θ * h θ) * cos (R * h θ)) R := by
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := fun R θ => w θ * sin (R * h θ)) (F' := fun R θ => (w θ * h θ) * cos (R * h θ))
    (s := univ) (bound := fun θ => |w θ * h θ|) univ_mem
    (Eventually.of_forall fun R => (hw.mul (continuous_sin.comp (continuous_const.mul hh))).aestronglyMeasurable)
    ((hw.mul (continuous_sin.comp (continuous_const.mul hh))).intervalIntegrable _ _)
    ((hw.mul hh).mul (continuous_cos.comp (continuous_const.mul hh))).aestronglyMeasurable
    (Eventually.of_forall fun θ _ R _ => ?_) ((hw.mul hh).abs.intervalIntegrable _ _)
    (Eventually.of_forall fun θ _ R _ => ?_)).2
  · rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)
  · have := ((hasDerivAt_id' R).mul_const (h θ)).sin.const_mul (w θ)
    convert this using 1; ring

lemma hasDerivAt_sphJ (k : ℕ) (R : ℝ) : HasDerivAt (sphJ k) (sphJ1 k R) R :=
  hasDerivAt_integral_mul_cos (w := fun θ => sin θ ^ k) (continuous_sin.pow k) continuous_cos R

lemma hasDerivAt_sphJ1 (k : ℕ) (R : ℝ) : HasDerivAt (sphJ1 k) (sphJ2 k R) R :=
  hasDerivAt_integral_mul_sin (w := fun θ => -(sin θ ^ k * cos θ))
    ((continuous_sin.pow k).mul continuous_cos).neg continuous_cos R

/-- **The Bessel equation** `R (j'' + j) + (k+1) j' = 0`. -/
lemma sphJ_ode (k : ℕ) (R : ℝ) : R * (sphJ2 k R + sphJ k R) + (k + 1) * sphJ1 k R = 0 := by
  have hc : ∀ f : ℝ → ℝ, Continuous f → IntervalIntegrable f volume 0 π := fun f hf => hf.intervalIntegrable _ _
  have h1 : sphJ2 k R + sphJ k R = ∫ θ in (0 : ℝ)..π, sin θ ^ (k + 2) * cos (R * cos θ) := by
    rw [sphJ2, sphJ, ← intervalIntegral.integral_add (hc _ (by fun_prop)) (hc _ (by fun_prop))]
    congr 1; funext θ
    linear_combination (-(sin θ ^ k * cos (R * cos θ))) * sin_sq_add_cos_sq θ
  have h2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := 0) (b := π)
    (u := fun θ => sin (R * cos θ)) (u' := fun θ => cos (R * cos θ) * (R * -sin θ))
    (v := fun θ => sin θ ^ (k + 1)) (v' := fun θ => ((k + 1 : ℕ) : ℝ) * sin θ ^ (k + 1 - 1) * cos θ)
    (fun x _ => ((hasDerivAt_cos x).const_mul R).sin) (fun x _ => (hasDerivAt_sin x).pow (k + 1))
    (hc _ (by fun_prop)) (hc _ (by fun_prop))
  simp only [Nat.add_sub_cancel, sin_pi, sin_zero, ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false,
    not_false_eq_true, zero_pow, mul_zero, sub_zero] at h2
  have e1 : (∫ θ in (0 : ℝ)..π, sin (R * cos θ) * (((k + 1 : ℕ) : ℝ) * sin θ ^ k * cos θ)) =
      -((k + 1) * sphJ1 k R) := by
    rw [sphJ1, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_neg]
    congr 1; funext θ; push_cast; ring
  have e2 : (∫ θ in (0 : ℝ)..π, cos (R * cos θ) * (R * -sin θ) * sin θ ^ (k + 1)) =
      -(R * ∫ θ in (0 : ℝ)..π, sin θ ^ (k + 2) * cos (R * cos θ)) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_neg]
    congr 1; funext θ; ring
  rw [e1, e2] at h2
  rw [h1]; linarith

lemma continuous_sphJ (k : ℕ) : Continuous (sphJ k) :=
  continuous_iff_continuousAt.2 fun R => (hasDerivAt_sphJ k R).continuousAt

/-- `|j_k| ≤ π`. -/
lemma abs_sphJ_le_pi (k : ℕ) (R : ℝ) : |sphJ k R| ≤ π := by
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := π) (C := 1)
    (f := fun θ => sin θ ^ k * cos (R * cos θ)) fun θ _ => by
      rw [Real.norm_eq_abs, abs_mul, abs_pow]
      exact (mul_le_mul (pow_le_one₀ (abs_nonneg _) (abs_sin_le_one _)) (abs_cos_le_one _) (abs_nonneg _)
        zero_le_one).trans (by norm_num)
  rw [Real.norm_eq_abs, sub_zero, abs_of_pos pi_pos, one_mul] at this
  exact this

lemma sphJ_one_pos (k : ℕ) : 0 < sphJ k 1 := by
  refine intervalIntegral.intervalIntegral_pos_of_pos_on
    ((by fun_prop : Continuous fun θ : ℝ => sin θ ^ k * cos (1 * cos θ)).intervalIntegrable _ _)
    (fun θ hθ => mul_pos (pow_pos (sin_pos_of_pos_of_lt_pi hθ.1 hθ.2) k) ?_) pi_pos
  apply cos_pos_of_mem_Ioo
  constructor <;> nlinarith [neg_one_le_cos θ, cos_le_one θ, pi_gt_three]

/-- `2 q x y ≤ |q| (x² + y²)`. -/
lemma mul_two_mul_le_abs (q x y : ℝ) : q * (2 * x * y) ≤ |q| * (x ^ 2 + y ^ 2) := by
  rcases le_total 0 q with h | h
  · rw [abs_of_nonneg h]; nlinarith [sq_nonneg (x - y)]
  · rw [abs_of_nonpos h]; nlinarith [sq_nonneg (x + y)]

/-- **Grönwall for `|E'| ≤ Q E / R²`** on `[1, ∞)`. -/
lemma gronwall_inv_sq {E E' : ℝ → ℝ} {Q : ℝ} (hQ : 0 ≤ Q) (hE0 : ∀ R, 0 ≤ E R)
    (hd : ∀ R, 0 < R → HasDerivAt E (E' R) R) (hb : ∀ R, 0 < R → |E' R| ≤ Q * E R / R ^ 2)
    {R : ℝ} (hR : 1 ≤ R) : E 1 * exp (-Q) ≤ E R ∧ E R ≤ E 1 * exp Q := by
  have hpos : ∀ x ∈ interior (Ici (1 : ℝ)), 0 < x := fun x hx => by
    rw [interior_Ici] at hx; exact lt_trans one_pos hx
  have hderiv : ∀ c : ℝ, ∀ x, 0 < x → HasDerivAt (fun R => E R * exp (c * R⁻¹))
      (E' x * exp (c * x⁻¹) + E x * (exp (c * x⁻¹) * (c * -(x ^ 2)⁻¹))) x :=
    fun c x hx => (hd x hx).mul (((hasDerivAt_inv hx.ne').const_mul c).exp)
  have hform : ∀ c x : ℝ, E' x * exp (c * x⁻¹) + E x * (exp (c * x⁻¹) * (c * -(x ^ 2)⁻¹)) =
      exp (c * x⁻¹) * (E' x - c * E x / x ^ 2) := fun c x => by ring
  have hcont : ∀ c : ℝ, ContinuousOn (fun R => E R * exp (c * R⁻¹)) (Ici 1) :=
    fun c x hx => (hderiv c x (lt_of_lt_of_le one_pos hx)).continuousAt.continuousWithinAt
  have hanti := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici (1 : ℝ)) (hcont Q)
    (fun x hx => (hderiv Q x (hpos x hx)).hasDerivWithinAt) (fun x hx => by
      rw [hform]
      exact mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le
        (by linarith [le_abs_self (E' x), hb x (hpos x hx)]))
  have hmono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici (1 : ℝ)) (hcont (-Q))
    (fun x hx => (hderiv (-Q) x (hpos x hx)).hasDerivWithinAt) (fun x hx => by
      rw [hform]
      refine mul_nonneg (exp_pos _).le ?_
      have := hb x (hpos x hx)
      have h2 : -Q * E x / x ^ 2 = -(Q * E x / x ^ 2) := by ring
      rw [h2]; linarith [neg_abs_le (E' x)])
  have h1 := hanti (Set.mem_Ici.2 (le_refl (1:ℝ))) (Set.mem_Ici.2 hR) hR
  have h2 := hmono (Set.mem_Ici.2 (le_refl (1:ℝ))) (Set.mem_Ici.2 hR) hR
  simp only [inv_one, mul_one] at h1 h2
  have hRi : 0 ≤ R⁻¹ := inv_nonneg.2 (by linarith)
  constructor
  · refine h2.trans (mul_le_of_le_one_right (hE0 R) (exp_le_one_iff.2 ?_))
    nlinarith
  · exact (le_mul_of_one_le_right (hE0 R) (one_le_exp (mul_nonneg hQ hRi))).trans h1

/-- `a = (k+1)/2`. -/
def sphA (k : ℕ) : ℝ := ((k : ℝ) + 1) / 2
/-- `q = a(a-1)`. -/
def sphQ (k : ℕ) : ℝ := sphA k * (sphA k - 1)
/-- `u = R^a j_k`. -/
def sphU (k : ℕ) (R : ℝ) : ℝ := R ^ sphA k * sphJ k R
/-- `u'`. -/
def sphDU (k : ℕ) (R : ℝ) : ℝ := sphA k * R ^ (sphA k - 1) * sphJ k R + R ^ sphA k * sphJ1 k R
/-- The energy `u² + u'²`. -/
def sphE (k : ℕ) (R : ℝ) : ℝ := sphU k R ^ 2 + sphDU k R ^ 2

lemma hasDerivAt_sphU (k : ℕ) {R : ℝ} (hR : 0 < R) : HasDerivAt (sphU k) (sphDU k R) R :=
  (hasDerivAt_rpow_const (p := sphA k) (Or.inl hR.ne')).mul (hasDerivAt_sphJ k R)

lemma hasDerivAt_sphDU (k : ℕ) {R : ℝ} (hR : 0 < R) :
    HasDerivAt (sphDU k) ((sphQ k / R ^ 2 - 1) * sphU k R) R := by
  have h1 := hasDerivAt_rpow_const (p := sphA k) (Or.inl hR.ne') (x := R)
  have h2 := hasDerivAt_rpow_const (p := sphA k - 1) (Or.inl hR.ne') (x := R)
  have := ((h2.const_mul (sphA k)).mul (hasDerivAt_sphJ k R)).add (h1.mul (hasDerivAt_sphJ1 k R))
  convert this using 1
  · funext y; simp only [sphDU, Pi.add_apply, Pi.mul_apply]
  have hode := sphJ_ode k R
  have hJ2 : sphJ2 k R = (-(R * sphJ k R) - (k + 1) * sphJ1 k R) / R := by
    rw [eq_div_iff hR.ne']; linear_combination hode
  have e1 : R ^ (sphA k - 1) = R ^ sphA k / R := rpow_sub_one hR.ne' _
  have e2 : R ^ (sphA k - 1 - 1) = R ^ sphA k / R / R := by rw [rpow_sub_one hR.ne', e1]
  rw [e1, e2, hJ2]
  simp only [sphU, sphQ, sphA]
  field_simp
  ring

lemma hasDerivAt_sphE (k : ℕ) {R : ℝ} (hR : 0 < R) :
    HasDerivAt (sphE k) (2 * sphQ k / R ^ 2 * sphU k R * sphDU k R) R := by
  have := ((hasDerivAt_sphU k hR).pow 2).add ((hasDerivAt_sphDU k hR).pow 2)
  convert this using 1
  · funext y; simp only [sphE, Pi.add_apply, Pi.pow_apply]
  simp only [show (2 : ℕ) - 1 = 1 from rfl, pow_one, Nat.cast_ofNat]
  ring

lemma abs_deriv_sphE_le (k : ℕ) {R : ℝ} (hR : 0 < R) :
    |2 * sphQ k / R ^ 2 * sphU k R * sphDU k R| ≤ |sphQ k| * sphE k R / R ^ 2 := by
  have h1 := mul_two_mul_le_abs (sphQ k) (sphU k R) (sphDU k R)
  have h2 := mul_two_mul_le_abs (-sphQ k) (sphU k R) (sphDU k R)
  rw [abs_neg, neg_mul] at h2
  have e : 2 * sphQ k / R ^ 2 * sphU k R * sphDU k R = sphQ k * (2 * sphU k R * sphDU k R) / R ^ 2 := by
    ring
  rw [e, abs_div, abs_of_pos (by positivity : (0 : ℝ) < R ^ 2),
    div_le_div_iff_of_pos_right (by positivity), abs_le, sphE]
  constructor <;> linarith

/-- **The energy is bounded above and below on `[1, ∞)`.** -/
lemma sphE_bounds (k : ℕ) : ∃ Elo Ehi : ℝ, 0 < Elo ∧ ∀ R, 1 ≤ R → Elo ≤ sphE k R ∧ sphE k R ≤ Ehi := by
  have hE1 : 0 < sphE k 1 := by
    have : sphU k 1 = sphJ k 1 := by simp [sphU]
    have := sphJ_one_pos k
    unfold sphE; rw [‹sphU k 1 = sphJ k 1›]; positivity
  refine ⟨sphE k 1 * exp (-|sphQ k|), sphE k 1 * exp |sphQ k|, by positivity, fun R hR =>
    gronwall_inv_sq (abs_nonneg _) (fun R => by unfold sphE; positivity)
      (fun R hR => hasDerivAt_sphE k hR) (fun R hR => abs_deriv_sphE_le k hR) hR⟩

lemma continuousOn_sphU (k : ℕ) : ContinuousOn (sphU k) (Ioi 0) :=
  fun x hx => (hasDerivAt_sphU k hx).continuousAt.continuousWithinAt

lemma continuousOn_sphDU (k : ℕ) : ContinuousOn (sphDU k) (Ioi 0) :=
  fun x hx => (hasDerivAt_sphDU k hx).continuousAt.continuousWithinAt

/-- **Averaged lower bound** (the averaged form of Hankel's asymptotic): `∫_x^{x+L} u² ≥ c` for all large `x`. -/
lemma sphU_block (k : ℕ) : ∃ x₀ L c : ℝ, 1 ≤ x₀ ∧ 0 < L ∧ 0 < c ∧
    ∀ x, x₀ ≤ x → c ≤ ∫ s in x..x + L, sphU k s ^ 2 := by
  obtain ⟨Elo, Ehi, hElo, hE⟩ := sphE_bounds k
  have hEhi : 0 < Ehi := lt_of_lt_of_le hElo ((hE 1 le_rfl).1.trans (hE 1 le_rfl).2)
  set q := sphQ k
  set L := 4 * Ehi / Elo with hLdef
  have hL : 0 < L := by positivity
  refine ⟨max 1 (|q| * L), L, Ehi, le_max_left _ _, hL, hEhi, fun x hx => ?_⟩
  have hx1 : 1 ≤ x := (le_max_left _ _).trans hx
  have hxq : |q| * L ≤ x := (le_max_right _ _).trans hx
  set b := x + L
  have hxb : x ≤ b := by simp only [b]; linarith
  have hsub : uIcc x b ⊆ Ioi 0 := by
    rw [uIcc_of_le hxb]; intro s hs; exact lt_of_lt_of_le one_pos (hx1.trans hs.1)
  have hII : ∀ f : ℝ → ℝ, ContinuousOn f (Ioi 0) → IntervalIntegrable f volume x b :=
    fun f hf => (hf.mono hsub).intervalIntegrable
  have cU := continuousOn_sphU k
  have cDU := continuousOn_sphDU k
  have cinv : ContinuousOn (fun s : ℝ => q / s ^ 2) (Ioi 0) :=
    continuousOn_const.div (continuous_pow 2).continuousOn fun s hs => pow_ne_zero 2 (ne_of_gt hs)
  have iq : IntervalIntegrable (fun s => q / s ^ 2 * sphU k s ^ 2) volume x b :=
    hII _ (cinv.mul (cU.pow 2))
  have iE : IntervalIntegrable (sphE k) volume x b := hII _ ((cU.pow 2).add (cDU.pow 2))
  have hEs : ∀ s ∈ Icc x b, Elo ≤ sphE k s ∧ sphE k s ≤ Ehi := fun s hs => hE s (hx1.trans hs.1)
  -- integration by parts: `∫ u u'' = [u u'] - ∫ u'²`
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := x) (b := b)
    (u := sphU k) (u' := sphDU k) (v := sphDU k) (v' := fun s => (q / s ^ 2 - 1) * sphU k s)
    (fun s hs => hasDerivAt_sphU k (hsub hs)) (fun s hs => hasDerivAt_sphDU k (hsub hs))
    (hII _ cDU) (hII _ ((cinv.sub continuousOn_const).mul cU))
  have e1 : (∫ s in x..b, sphU k s * ((q / s ^ 2 - 1) * sphU k s)) =
      (∫ s in x..b, q / s ^ 2 * sphU k s ^ 2) - ∫ s in x..b, sphU k s ^ 2 := by
    have i1 : IntervalIntegrable (fun s => q / s ^ 2 * sphU k s ^ 2) volume x b :=
      hII _ (cinv.mul (cU.pow 2))
    have i2 : IntervalIntegrable (fun s => sphU k s ^ 2) volume x b := hII _ (cU.pow 2)
    rw [← intervalIntegral.integral_sub i1 i2]
    congr 1; funext s; ring
  have e2 : (∫ s in x..b, sphDU k s * sphDU k s) = ∫ s in x..b, sphDU k s ^ 2 := by congr 1; funext s; ring
  rw [e1, e2] at hibp
  have eE : (∫ s in x..b, sphE k s) = (∫ s in x..b, sphU k s ^ 2) + ∫ s in x..b, sphDU k s ^ 2 := by
    have i1 : IntervalIntegrable (fun s => sphU k s ^ 2) volume x b := hII _ (cU.pow 2)
    have i2 : IntervalIntegrable (fun s => sphDU k s ^ 2) volume x b := hII _ (cDU.pow 2)
    rw [← intervalIntegral.integral_add i1 i2]; rfl
  have hIE : Elo * L ≤ ∫ s in x..b, sphE k s := by
    have := intervalIntegral.integral_mono_on hxb intervalIntegrable_const
      iE fun s hs => (hEs s hs).1
    simpa [intervalIntegral.integral_const, b, mul_comm] using this
  have hIq : -(|q| * Ehi / x ^ 2) * L ≤ ∫ s in x..b, q / s ^ 2 * sphU k s ^ 2 := by
    have := intervalIntegral.integral_mono_on hxb intervalIntegrable_const
      iq fun s hs => by
        have hs0 : 0 < s := lt_of_lt_of_le one_pos (hx1.trans hs.1)
        have hU2 : sphU k s ^ 2 ≤ Ehi := by
          have := (hEs s hs).2; unfold sphE at this; nlinarith [sq_nonneg (sphDU k s)]
        have h1 : sphU k s ^ 2 / s ^ 2 ≤ Ehi / x ^ 2 :=
          div_le_div₀ hEhi.le hU2 (by positivity) (pow_le_pow_left₀ (by linarith) hs.1 2)
        have h2 : 0 ≤ sphU k s ^ 2 / s ^ 2 := by positivity
        calc -(|q| * Ehi / x ^ 2) = -|q| * (Ehi / x ^ 2) := by ring
          _ ≤ -|q| * (sphU k s ^ 2 / s ^ 2) :=
            mul_le_mul_of_nonpos_left h1 (neg_nonpos.2 (abs_nonneg q))
          _ ≤ q * (sphU k s ^ 2 / s ^ 2) := mul_le_mul_of_nonneg_right (neg_abs_le q) h2
          _ = q / s ^ 2 * sphU k s ^ 2 := by ring
    simp only [intervalIntegral.integral_const, smul_eq_mul, b, add_sub_cancel_left] at this
    linarith
  have hB : sphDU k b * sphU k b - sphDU k x * sphU k x ≤ Ehi := by
    have hb := hEs b ⟨hxb, le_rfl⟩
    have hx' := hEs x ⟨le_rfl, hxb⟩
    unfold sphE at hb hx'
    nlinarith [sq_nonneg (sphU k b - sphDU k b), sq_nonneg (sphU k x + sphDU k x)]
  have hqL : |q| * Ehi / x ^ 2 * L ≤ Ehi := by
    have hx2 : |q| * L ≤ x ^ 2 := by nlinarith
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  have hEL : Elo * L = 4 * Ehi := by rw [hLdef]; field_simp
  have hBn : sphU k b * sphDU k b - sphU k x * sphDU k x ≤ Ehi := by linarith
  nlinarith

/-- **Decay**: `|j_k(R)| ≤ C (1+R)^{-(k+1)/2}` for `R ≥ 0`. -/
lemma abs_sphJ_le (k : ℕ) : ∃ C, 0 ≤ C ∧ ∀ R, 0 ≤ R → |sphJ k R| ≤ C * (1 + R) ^ (-sphA k) := by
  obtain ⟨Elo, Ehi, hElo, hE⟩ := sphE_bounds k
  have ha : 0 ≤ sphA k := by unfold sphA; positivity
  refine ⟨(π + √Ehi) * 2 ^ sphA k, by positivity, fun R hR => ?_⟩
  rw [rpow_neg (by linarith), ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  rcases le_total 1 R with h1 | h1
  · have hU : |sphU k R| ≤ √Ehi := Real.abs_le_sqrt (by
      have := (hE R h1).2; unfold sphE at this; nlinarith [sq_nonneg (sphDU k R)])
    have hR0 : 0 < R := by linarith
    calc |sphJ k R| * (1 + R) ^ sphA k ≤ |sphJ k R| * (2 * R) ^ sphA k :=
          mul_le_mul_of_nonneg_left (rpow_le_rpow (by linarith) (by linarith) ha) (abs_nonneg _)
      _ = 2 ^ sphA k * |sphU k R| := by
          rw [mul_rpow (by norm_num) hR0.le, sphU, abs_mul, abs_of_pos (rpow_pos_of_pos hR0 _)]; ring
      _ ≤ 2 ^ sphA k * √Ehi := mul_le_mul_of_nonneg_left hU (by positivity)
      _ ≤ (π + √Ehi) * 2 ^ sphA k := by nlinarith [pi_pos, rpow_pos_of_pos (by norm_num : (0:ℝ) < 2) (sphA k)]
  · calc |sphJ k R| * (1 + R) ^ sphA k ≤ π * 2 ^ sphA k :=
          mul_le_mul (abs_sphJ_le_pi k R) (rpow_le_rpow (by linarith) (by linarith) ha) (by positivity)
            pi_pos.le
      _ ≤ (π + √Ehi) * 2 ^ sphA k := by
          have := Real.sqrt_nonneg Ehi
          nlinarith [rpow_pos_of_pos (by norm_num : (0:ℝ) < 2) (sphA k)]

lemma sphU_sq_eq (k : ℕ) {s : ℝ} (hs : 0 < s) : sphU k s ^ 2 = s ^ (k + 1) * sphJ k s ^ 2 := by
  have : (s ^ sphA k) ^ 2 = s ^ (k + 1) := by
    rw [← Real.rpow_natCast (s ^ sphA k) 2, ← Real.rpow_mul hs.le, ← Real.rpow_natCast s (k + 1)]
    congr 1; simp only [sphA]; push_cast; ring
  rw [sphU, mul_pow, this]

/-- **Divergence**: `∫_1^∞ r^k j_k(ρ r)² dr = ∞` for `ρ > 0`. -/
theorem not_integrableOn_sphJ_sq (k : ℕ) {ρ : ℝ} (hρ : 0 < ρ) :
    ¬ IntegrableOn (fun r : ℝ => r ^ k * sphJ k (ρ * r) ^ 2) (Ioi 1) := by
  intro hint
  obtain ⟨x₀, L, c, hx₀, hL, hc, hblk⟩ := sphU_block k
  set g : ℝ → ℝ := fun r => r ^ k * sphJ k (ρ * r) ^ 2 with hg
  have gc : Continuous g :=
    (continuous_pow k).mul (((continuous_sphJ k).comp (continuous_const.mul continuous_id)).pow 2)
  have g0 : ∀ r, 0 < r → 0 ≤ g r := fun r hr => by simp only [g]; positivity
  set T := max 1 (x₀ / ρ)
  set ℓ := L / ρ
  have hT1 : 1 ≤ T := le_max_left _ _
  have hTx : x₀ ≤ ρ * T := by
    have := le_max_right 1 (x₀ / ρ); rw [div_le_iff₀ hρ] at this; linarith
  have hℓ : 0 < ℓ := div_pos hL hρ
  set c' := c / (ρ ^ (k + 2) * (T + ℓ))
  have hc' : 0 < c' := by positivity
  have hblock : ∀ i : ℕ, c' / (i + 1) ≤ ∫ r in T + i * ℓ..T + (i + 1) * ℓ, g r := by
    intro i
    have hi : (0 : ℝ) ≤ i := i.cast_nonneg
    set a := T + i * ℓ
    set b := T + (i + 1) * ℓ
    have hab : a ≤ b := by simp only [a, b]; nlinarith
    have ha1 : 1 ≤ a := by simp only [a]; nlinarith
    have hb0 : 0 < b := by linarith
    have hpt : ∀ r ∈ Icc a b, sphU k (ρ * r) ^ 2 / (ρ ^ (k + 1) * b) ≤ g r := by
      intro r hr
      have hr0 : 0 < r := by linarith [hr.1]
      rw [sphU_sq_eq k (by positivity), div_le_iff₀ (by positivity)]
      simp only [g]
      rw [mul_pow, pow_succ r k]
      have hJ := sq_nonneg (sphJ k (ρ * r))
      have hrk := pow_pos hr0 k
      have hρk := pow_pos hρ (k + 1)
      nlinarith [mul_nonneg (mul_nonneg (mul_nonneg hρk.le hrk.le) hJ) (sub_nonneg.2 hr.2)]
    have hint_U : c / ρ ≤ ∫ r in a..b, sphU k (ρ * r) ^ 2 := by
      have e := intervalIntegral.integral_comp_mul_left (a := a) (b := b) (fun s => sphU k s ^ 2) hρ.ne'
      rw [e, smul_eq_mul]
      have hb' : ρ * b = ρ * a + L := by simp only [a, b, ℓ]; field_simp; ring
      have hTa : ρ * T ≤ ρ * a := mul_le_mul_of_nonneg_left (by simp only [a]; nlinarith) hρ.le
      rw [hb', div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left (hblk _ (hTx.trans hTa)) (inv_nonneg.2 hρ.le)
    have hmaps : MapsTo (fun r => ρ * r) (uIcc a b) (Ioi 0) := fun r hr => by
      rw [uIcc_of_le hab] at hr; exact mul_pos hρ (by linarith [hr.1])
    have iU : IntervalIntegrable (fun r => sphU k (ρ * r) ^ 2 / (ρ ^ (k + 1) * b)) volume a b :=
      ContinuousOn.intervalIntegrable
        ((((continuousOn_sphU k).comp (continuousOn_const.mul continuousOn_id) hmaps).pow 2).div_const _)
    have hb_le : b ≤ (T + ℓ) * (i + 1) := by simp only [b]; nlinarith
    have hden : ρ * (ρ ^ (k + 1) * b) ≤ ρ ^ (k + 2) * (T + ℓ) * (i + 1) :=
      calc ρ * (ρ ^ (k + 1) * b) = (ρ * ρ ^ (k + 1)) * b := by ring
        _ ≤ (ρ * ρ ^ (k + 1)) * ((T + ℓ) * (i + 1)) := mul_le_mul_of_nonneg_left hb_le (by positivity)
        _ = ρ ^ (k + 2) * (T + ℓ) * (i + 1) := by ring
    calc c' / (i + 1) = c / (ρ ^ (k + 2) * (T + ℓ) * (i + 1)) := by simp only [c', div_div]
      _ ≤ c / (ρ * (ρ ^ (k + 1) * b)) := div_le_div_of_nonneg_left hc.le (by positivity) hden
      _ = c / ρ / (ρ ^ (k + 1) * b) := by rw [div_div]
      _ ≤ (∫ r in a..b, sphU k (ρ * r) ^ 2) / (ρ ^ (k + 1) * b) :=
          div_le_div_of_nonneg_right hint_U (by positivity)
      _ = ∫ r in a..b, sphU k (ρ * r) ^ 2 / (ρ ^ (k + 1) * b) := (intervalIntegral.integral_div _ _).symm
      _ ≤ ∫ r in a..b, g r := intervalIntegral.integral_mono_on hab iU (gc.intervalIntegrable _ _) hpt
  have hsum : ∀ N : ℕ, ∑ i ∈ Finset.range N, c' / (i + 1) ≤ ∫ r in Ioi 1, g r := by
    intro N
    have hadj := intervalIntegral.sum_integral_adjacent_intervals (a := fun i : ℕ => T + i * ℓ) (n := N)
      (f := g) (μ := volume) (fun i _ => gc.intervalIntegrable _ _)
    have hTN : T ≤ T + N * ℓ := by have : (0 : ℝ) ≤ N := N.cast_nonneg; nlinarith
    calc ∑ i ∈ Finset.range N, c' / (i + 1)
        ≤ ∑ i ∈ Finset.range N, ∫ r in T + (i : ℕ) * ℓ..T + ((i + 1 : ℕ) : ℝ) * ℓ, g r :=
          Finset.sum_le_sum fun i _ => by push_cast; exact hblock i
      _ = ∫ r in T + ((0 : ℕ) : ℝ) * ℓ..T + (N : ℝ) * ℓ, g r := hadj
      _ ≤ ∫ r in Ioi 1, g r := by
          rw [Nat.cast_zero, zero_mul, add_zero, intervalIntegral.integral_of_le hTN]
          refine setIntegral_mono_set hint ((ae_restrict_iff' measurableSet_Ioi).2
            (ae_of_all _ fun r hr => g0 r (lt_trans one_pos hr))) ?_
          exact Eventually.of_forall fun r hr => (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi hT1)) hr
  obtain ⟨N, hN⟩ := (tendsto_sum_range_one_div_nat_succ_atTop.eventually_gt_atTop
    ((∫ r in Ioi 1, g r) / c')).exists
  have h1 := hsum N
  have e : ∑ i ∈ Finset.range N, c' / ((i : ℝ) + 1) = c' * ∑ i ∈ Finset.range N, 1 / ((i : ℝ) + 1) := by
    rw [Finset.mul_sum]; congr 1; funext i; ring
  rw [e] at h1
  rw [div_lt_iff₀ hc'] at hN
  linarith

end GaussianLean

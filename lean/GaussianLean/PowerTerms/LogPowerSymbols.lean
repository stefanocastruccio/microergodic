import Mathlib
import GaussianLean.PowerTerms.InversePowerJet

/-!
# Log-weighted symbol bounds for `(A + |ω|²)^{-s}` and its `s`-derivatives (`MW`, Matérn non-vacuity)

* `mw_prod_profile`: product rule with rates for radial profiles;
* `mw_logpow_symbol`: `‖D^k_ω[(-log(A+|ω|²))^p (A+|ω|²)^{-s}]‖ ≤ C|ω|^{-2s-k}(1+log|ω|)^p` (`|ω| ≥ 1`, `k ≤ 2`),
  uniformly in `0 ≤ s ≤ S`;
* `mw_ejone_symbol`: `‖D^k_ω[(-log(A+|ω|²) + 2log|ω|)(A+|ω|²)^{-s}]‖ ≤ C|ω|^{-2s-2-k}`;
* `mw_iteratedDeriv_rpow`: `∂^p_b x^{-b-c} = (-log x)^p x^{-b-c}`; `mw_contDiff_rpow_exp`;
* `mw_log_pow_rpow_bdd`: `|(-log x)^p x^{-s}| ≤ C` for `x ≥ A > 0`, `lo ≤ s ≤ S`, `lo > 0`;
* `mw_bracket`: `(A+1)^{-S}(1+r)^{-2s} ≤ (A+r²)^{-s} ≤ κ^{-S}(1+r)^{-2s}`, `κ = min(A,1)/2`, `0 ≤ s ≤ S`.
-/

open Real Filter Topology

noncomputable section

namespace GaussianLean

/-- **Product rule with rates.** -/
theorem mw_prod_profile {P P1 P2 Q Q1 Q2 w : ℝ → ℝ} {R₀ Kp Kq m M : ℝ} (hR : 0 < R₀)
    (hP1 : ∀ r > 0, HasDerivAt P (P1 r) r) (hP2 : ∀ r > 0, HasDerivAt P1 (P2 r) r)
    (hQ1 : ∀ r > 0, HasDerivAt Q (Q1 r) r) (hQ2 : ∀ r > 0, HasDerivAt Q1 (Q2 r) r)
    (hKp : 0 ≤ Kp) (hKq : 0 ≤ Kq) (hw : ∀ r, R₀ ≤ r → 0 ≤ w r)
    (bP0 : ∀ r, R₀ ≤ r → |P r| ≤ Kp * r ^ (-m) * w r) (bP1 : ∀ r, R₀ ≤ r → |P1 r| ≤ Kp * r ^ (-m - 1) * w r)
    (bP2 : ∀ r, R₀ ≤ r → |P2 r| ≤ Kp * r ^ (-m - 2) * w r)
    (bQ0 : ∀ r, R₀ ≤ r → |Q r| ≤ Kq * r ^ (-M) * 1) (bQ1 : ∀ r, R₀ ≤ r → |Q1 r| ≤ Kq * r ^ (-M - 1) * 1)
    (bQ2 : ∀ r, R₀ ≤ r → |Q2 r| ≤ Kq * r ^ (-M - 2) * 1) :
    (∀ r > 0, HasDerivAt (fun r => P r * Q r) (P1 r * Q r + P r * Q1 r) r) ∧
    (∀ r > 0, HasDerivAt (fun r => P1 r * Q r + P r * Q1 r) (P2 r * Q r + 2 * (P1 r * Q1 r) + P r * Q2 r) r) ∧
    (∀ r, R₀ ≤ r → |P r * Q r| ≤ 4 * Kp * Kq * r ^ (-(m + M)) * w r) ∧
    (∀ r, R₀ ≤ r → |P1 r * Q r + P r * Q1 r| ≤ 4 * Kp * Kq * r ^ (-(m + M) - 1) * w r) ∧
    (∀ r, R₀ ≤ r → |P2 r * Q r + 2 * (P1 r * Q1 r) + P r * Q2 r| ≤ 4 * Kp * Kq * r ^ (-(m + M) - 2) * w r) := by
  refine ⟨fun r hr => (hP1 r hr).mul (hQ1 r hr), fun r hr => ?_, fun r hr => ?_, fun r hr => ?_, fun r hr => ?_⟩
  · exact (((hP2 r hr).mul (hQ1 r hr)).add ((hP1 r hr).mul (hQ2 r hr))).congr_deriv (by ring)
  all_goals
    have hr0 : 0 < r := by linarith
    have hwr := hw r hr
    have key : ∀ (X Y : ℝ) (a b : ℝ), |X| ≤ Kp * r ^ a * w r → |Y| ≤ Kq * r ^ b * 1 →
        |X * Y| ≤ Kp * Kq * r ^ (a + b) * w r := by
      intro X Y a b hX hY
      rw [abs_mul, rpow_add hr0]
      have h0 : 0 ≤ Kp * r ^ a * w r := (abs_nonneg _).trans hX
      calc |X| * |Y| ≤ (Kp * r ^ a * w r) * (Kq * r ^ b * 1) :=
            mul_le_mul hX hY (abs_nonneg _) h0
        _ = _ := by ring
    have hpos : ∀ a : ℝ, 0 ≤ Kp * Kq * r ^ a * w r := fun a => by
      have := rpow_pos_of_pos hr0 a; positivity
  · have := key _ _ _ _ (bP0 r hr) (bQ0 r hr)
    rw [show -m + -M = -(m + M) by ring] at this
    nlinarith [hpos (-(m + M))]
  · have h1 := key _ _ _ _ (bP1 r hr) (bQ0 r hr)
    have h2 := key _ _ _ _ (bP0 r hr) (bQ1 r hr)
    rw [show -m - 1 + -M = -(m + M) - 1 by ring] at h1
    rw [show -m + (-M - 1) = -(m + M) - 1 by ring] at h2
    have := abs_add_le (P1 r * Q r) (P r * Q1 r)
    nlinarith [hpos (-(m + M) - 1)]
  · have h1 := key _ _ _ _ (bP2 r hr) (bQ0 r hr)
    have h2 := key _ _ _ _ (bP1 r hr) (bQ1 r hr)
    have h3 := key _ _ _ _ (bP0 r hr) (bQ2 r hr)
    rw [show -m - 2 + -M = -(m + M) - 2 by ring] at h1
    rw [show -m - 1 + (-M - 1) = -(m + M) - 2 by ring] at h2
    rw [show -m + (-M - 2) = -(m + M) - 2 by ring] at h3
    have a1 := abs_add_le (P2 r * Q r + 2 * (P1 r * Q1 r)) (P r * Q2 r)
    have a2 := abs_add_le (P2 r * Q r) (2 * (P1 r * Q1 r))
    have a3 : |2 * (P1 r * Q1 r)| = 2 * |P1 r * Q1 r| := by rw [abs_mul, abs_two]
    nlinarith [hpos (-(m + M) - 2)]

lemma mw_rpow_neg_nat {r : ℝ} (hr : 0 < r) (k : ℕ) : r ^ (-(k : ℝ)) = (r ^ k)⁻¹ := by
  rw [rpow_neg hr.le, rpow_natCast]

/-! ### The log-power factor `(-log(A + r²))^p` -/

/-- `N = -log(A + r²)`, `N' = N1`, `N1' = N2`. -/
def mwN (A r : ℝ) : ℝ := -log (A + r ^ 2)
def mwN1 (A r : ℝ) : ℝ := -(2 * r / (A + r ^ 2))
def mwN2 (A r : ℝ) : ℝ := -((2 * (A + r ^ 2) - 2 * r * (2 * r)) / (A + r ^ 2) ^ 2)

lemma mw_hasDerivAt_sq (A r : ℝ) : HasDerivAt (fun r : ℝ => A + r ^ 2) (2 * r) r := by
  simpa using (hasDerivAt_pow 2 r).const_add A

lemma hasDerivAt_mwN {A r : ℝ} (hA : 0 ≤ A) (hr : 0 < r) : HasDerivAt (mwN A) (mwN1 A r) r := by
  have hp : 0 < A + r ^ 2 := by positivity
  exact ((mw_hasDerivAt_sq A r).log hp.ne').neg

lemma hasDerivAt_mwN1 {A r : ℝ} (hA : 0 ≤ A) (hr : 0 < r) : HasDerivAt (mwN1 A) (mwN2 A r) r := by
  have hp : 0 < A + r ^ 2 := by positivity
  have h := ((hasDerivAt_id' r).const_mul 2).div (mw_hasDerivAt_sq A r) hp.ne'
  show HasDerivAt (fun r => -(2 * r / (A + r ^ 2))) _ r
  exact h.neg.congr_deriv (by simp only [mwN2]; ring)

lemma mwN_bounds {A r : ℝ} (hA : 0 ≤ A) (hr : 1 ≤ r) :
    |mwN A r| ≤ (log (A + 1) + 2) * (1 + log r) ∧ |mwN1 A r| ≤ 2 * r⁻¹ ∧ |mwN2 A r| ≤ 6 * (r ^ 2)⁻¹ := by
  have hr0 : 0 < r := by linarith
  have hp : 0 < A + r ^ 2 := by positivity
  have hr2 : r ^ 2 ≤ A + r ^ 2 := by linarith
  have hr1 : 1 ≤ r ^ 2 := by nlinarith
  refine ⟨?_, ?_, ?_⟩
  · have hL0 : 0 ≤ log (A + r ^ 2) := log_nonneg (by linarith)
    rw [mwN, abs_neg, abs_of_nonneg hL0]
    have h1 : A + r ^ 2 ≤ (A + 1) * r ^ 2 := by nlinarith
    have h2 : log (A + r ^ 2) ≤ log (A + 1) + 2 * log r := by
      calc log (A + r ^ 2) ≤ log ((A + 1) * r ^ 2) := log_le_log hp h1
        _ = log (A + 1) + 2 * log r := by
          rw [log_mul (by positivity) (by positivity), log_pow]; push_cast; ring
    have h3 : 0 ≤ log (A + 1) := log_nonneg (by linarith)
    have h4 : 0 ≤ log r := log_nonneg hr
    nlinarith
  · rw [mwN1, abs_neg, abs_div, abs_of_pos hp, abs_mul, abs_of_pos hr0, abs_two, div_le_iff₀ hp]
    have : r * r⁻¹ = 1 := mul_inv_cancel₀ hr0.ne'
    nlinarith
  · rw [mwN2, abs_neg, abs_div, abs_of_pos (by positivity : 0 < (A + r ^ 2) ^ 2), div_le_iff₀ (by positivity)]
    have h1 : |2 * (A + r ^ 2) - 2 * r * (2 * r)| ≤ 6 * (A + r ^ 2) := by
      rw [abs_le]; constructor <;> nlinarith
    have h2 : 6 * (A + r ^ 2) ≤ 6 * (r ^ 2)⁻¹ * (A + r ^ 2) ^ 2 := by
      have : (r ^ 2)⁻¹ * (A + r ^ 2) ≥ 1 := by
        rw [ge_iff_le, le_inv_mul_iff₀ (by positivity)]; linarith
      nlinarith
    linarith

/-- The `p`-th power factor and its two derivatives. -/
def mwP (A : ℝ) (p : ℕ) (r : ℝ) : ℝ := mwN A r ^ p
def mwP1 (A : ℝ) (p : ℕ) (r : ℝ) : ℝ := p * mwN A r ^ (p - 1) * mwN1 A r
def mwP2 (A : ℝ) (p : ℕ) (r : ℝ) : ℝ :=
  p * (((p - 1 : ℕ) : ℝ) * mwN A r ^ (p - 1 - 1) * mwN1 A r) * mwN1 A r + p * mwN A r ^ (p - 1) * mwN2 A r

lemma mwP_profile {A : ℝ} (hA : 0 ≤ A) (p : ℕ) :
    (∀ r > 0, HasDerivAt (mwP A p) (mwP1 A p r) r) ∧ (∀ r > 0, HasDerivAt (mwP1 A p) (mwP2 A p r) r) ∧
    (∀ r, 1 ≤ r → |mwP A p r| ≤ (1 + 10 * p ^ 2) * (log (A + 1) + 2) ^ p * r ^ (-(0:ℝ)) * (1 + log r) ^ p) ∧
    (∀ r, 1 ≤ r → |mwP1 A p r| ≤ (1 + 10 * p ^ 2) * (log (A + 1) + 2) ^ p * r ^ (-(0:ℝ) - 1) * (1 + log r) ^ p) ∧
    (∀ r, 1 ≤ r → |mwP2 A p r| ≤ (1 + 10 * p ^ 2) * (log (A + 1) + 2) ^ p * r ^ (-(0:ℝ) - 2) * (1 + log r) ^ p) := by
  refine ⟨fun r hr => ?_, fun r hr => ?_, fun r hr => ?_, fun r hr => ?_, fun r hr => ?_⟩
  · exact (hasDerivAt_pow p (mwN A r)).comp r (hasDerivAt_mwN hA hr)
  · have h1 := (((hasDerivAt_pow (p - 1) (mwN A r)).comp r (hasDerivAt_mwN hA hr)).const_mul (p : ℝ)).mul
      (hasDerivAt_mwN1 hA hr)
    refine (h1.congr_deriv (by simp only [mwP2, Function.comp]; try ring)).congr_of_eventuallyEq ?_
    exact Filter.Eventually.of_forall fun x => by simp [mwP1, Function.comp]
  all_goals
    have hr0 : 0 < r := by linarith
    obtain ⟨hN, hN1, hN2⟩ := mwN_bounds hA hr
    set T := (log (A + 1) + 2) * (1 + log r)
    have hT1 : 1 ≤ T := by
      have h3 : 0 ≤ log (A + 1) := log_nonneg (by linarith)
      have h4 : 0 ≤ log r := log_nonneg hr
      nlinarith
    have hTp : ∀ j ≤ p, |mwN A r| ^ j ≤ T ^ p := fun j hj =>
      (pow_le_pow_left₀ (abs_nonneg _) hN j).trans (pow_le_pow_right₀ hT1 hj)
    have hTe : T ^ p = (log (A + 1) + 2) ^ p * (1 + log r) ^ p := mul_pow _ _ _
    have hT0 : 0 ≤ T ^ p := by positivity
    have hpp : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  · rw [neg_zero, rpow_zero, mwP, abs_pow]
    have := hTp p le_rfl
    nlinarith
  · rw [show -(0:ℝ) - 1 = -((1 : ℕ) : ℝ) by norm_num, mw_rpow_neg_nat hr0, pow_one, mwP1, abs_mul, abs_mul,
      abs_pow, Nat.abs_cast]
    have hi : 0 ≤ r⁻¹ := by positivity
    have := hTp (p - 1) (Nat.sub_le p 1)
    have e1 : (p : ℝ) * |mwN A r| ^ (p - 1) * |mwN1 A r| ≤ p * T ^ p * (2 * r⁻¹) :=
      mul_le_mul (mul_le_mul_of_nonneg_left this hpp) hN1 (abs_nonneg _) (by positivity)
    have e2 : (p : ℝ) * T ^ p * (2 * r⁻¹) ≤ (1 + 10 * p ^ 2) * T ^ p * r⁻¹ := by
      have : (p : ℝ) * 2 ≤ 1 + 10 * p ^ 2 := by nlinarith
      have := mul_le_mul_of_nonneg_right this (mul_nonneg hT0 hi)
      nlinarith
    calc _ ≤ _ := e1.trans e2
      _ = _ := by rw [hTe]; ring
  · rw [show -(0:ℝ) - 2 = -((2 : ℕ) : ℝ) by norm_num, mw_rpow_neg_nat hr0, mwP2]
    have hi : 0 ≤ (r ^ 2)⁻¹ := by positivity
    have hri : r⁻¹ * r⁻¹ = (r ^ 2)⁻¹ := by rw [← mul_inv, sq]
    have hq : ((p - 1 : ℕ) : ℝ) ≤ p := by exact_mod_cast Nat.sub_le p 1
    have hq0 : (0 : ℝ) ≤ ((p - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    have a1 : |(p : ℝ) * (((p - 1 : ℕ) : ℝ) * mwN A r ^ (p - 1 - 1) * mwN1 A r) * mwN1 A r| ≤
        p * (p * T ^ p * (2 * r⁻¹)) * (2 * r⁻¹) := by
      rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_pow, Nat.abs_cast, Nat.abs_cast]
      have := hTp (p - 1 - 1) (by omega)
      refine mul_le_mul (mul_le_mul_of_nonneg_left ?_ hpp) hN1 (abs_nonneg _) (by positivity)
      exact mul_le_mul (mul_le_mul hq this (by positivity) hpp) hN1 (abs_nonneg _) (by positivity)
    have a2 : |(p : ℝ) * mwN A r ^ (p - 1) * mwN2 A r| ≤ p * T ^ p * (6 * (r ^ 2)⁻¹) := by
      rw [abs_mul, abs_mul, abs_pow, Nat.abs_cast]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hTp (p - 1) (Nat.sub_le p 1)) hpp) hN2 (abs_nonneg _)
        (by positivity)
    have a3 := abs_add_le ((p : ℝ) * (((p - 1 : ℕ) : ℝ) * mwN A r ^ (p - 1 - 1) * mwN1 A r) * mwN1 A r)
      ((p : ℝ) * mwN A r ^ (p - 1) * mwN2 A r)
    have e : p * (p * T ^ p * (2 * r⁻¹)) * (2 * r⁻¹) + p * T ^ p * (6 * (r ^ 2)⁻¹) =
        (4 * p ^ 2 + 6 * p) * (T ^ p * (r ^ 2)⁻¹) := by rw [← hri]; ring
    have hc : 4 * (p : ℝ) ^ 2 + 6 * p ≤ 1 + 10 * p ^ 2 := by
      rcases Nat.eq_zero_or_pos p with h0 | h0
      · subst h0; norm_num
      · have : (1 : ℝ) ≤ p := by exact_mod_cast h0
        nlinarith
    have := mul_le_mul_of_nonneg_right hc (mul_nonneg hT0 hi)
    calc _ ≤ _ := a3.trans (add_le_add a1 a2)
      _ = _ := e
      _ ≤ _ := this
      _ = _ := by rw [hTe]; ring

/-! ### The factor `E = -log(A + r²) + 2 log r = -log(1 + A/r²)` -/

def mwE (A r : ℝ) : ℝ := mwN A r + 2 * log r
def mwE1 (A r : ℝ) : ℝ := mwN1 A r + 2 * r⁻¹
def mwE2 (A r : ℝ) : ℝ := mwN2 A r + 2 * (-(r ^ 2)⁻¹)

lemma mwE_profile {A : ℝ} (hA : 0 ≤ A) :
    (∀ r > 0, HasDerivAt (mwE A) (mwE1 A r) r) ∧ (∀ r > 0, HasDerivAt (mwE1 A) (mwE2 A r) r) ∧
    (∀ r, 1 ≤ r → |mwE A r| ≤ (6 * A) * r ^ (-(2:ℝ)) * 1) ∧
    (∀ r, 1 ≤ r → |mwE1 A r| ≤ (6 * A) * r ^ (-(2:ℝ) - 1) * 1) ∧
    (∀ r, 1 ≤ r → |mwE2 A r| ≤ (6 * A) * r ^ (-(2:ℝ) - 2) * 1) := by
  refine ⟨fun r hr => ?_, fun r hr => ?_, fun r hr => ?_, fun r hr => ?_, fun r hr => ?_⟩
  · exact (hasDerivAt_mwN hA hr).add ((hasDerivAt_log hr.ne').const_mul 2)
  · exact (hasDerivAt_mwN1 hA hr).add ((hasDerivAt_inv hr.ne').const_mul 2)
  all_goals
    have hr0 : 0 < r := by linarith
    have hp : 0 < A + r ^ 2 := by positivity
    rw [mul_one]
  · rw [show -(2:ℝ) = -((2 : ℕ) : ℝ) by norm_num, mw_rpow_neg_nat hr0]
    have e : mwE A r = log (r ^ 2 / (A + r ^ 2)) := by
      rw [mwE, mwN, log_div (by positivity) hp.ne', log_pow]; push_cast; ring
    have hx : 0 < r ^ 2 / (A + r ^ 2) := by positivity
    have h1 : log (r ^ 2 / (A + r ^ 2)) ≤ 0 :=
      log_nonpos hx.le ((div_le_one hp).2 (by linarith))
    have h2 := one_sub_inv_le_log_of_pos hx
    rw [inv_div] at h2
    rw [e, abs_of_nonpos h1]
    have h3 : 1 - (A + r ^ 2) / r ^ 2 = -(A * (r ^ 2)⁻¹) := by field_simp; ring
    rw [h3] at h2
    have : 0 ≤ A * (r ^ 2)⁻¹ := by positivity
    nlinarith
  · rw [show -(2:ℝ) - 1 = -((3 : ℕ) : ℝ) by norm_num, mw_rpow_neg_nat hr0]
    have e : mwE1 A r = 2 * A / (r * (A + r ^ 2)) := by
      rw [mwE1, mwN1]; field_simp; ring
    rw [e, abs_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
    have : (r ^ 3)⁻¹ * (r * (A + r ^ 2)) ≥ 1 := by
      rw [ge_iff_le, le_inv_mul_iff₀ (by positivity)]; nlinarith
    nlinarith
  · rw [show -(2:ℝ) - 2 = -((4 : ℕ) : ℝ) by norm_num, mw_rpow_neg_nat hr0]
    have e : mwE2 A r = -(2 * A * (A + 3 * r ^ 2)) / (r ^ 2 * (A + r ^ 2) ^ 2) := by
      rw [mwE2, mwN2]; field_simp; ring
    rw [e, abs_div, abs_neg, abs_of_nonneg (by positivity), abs_of_pos (by positivity),
      div_le_iff₀ (by positivity)]
    have h1 : (r ^ 4)⁻¹ * (r ^ 2 * (A + r ^ 2) ^ 2) ≥ (A + r ^ 2) := by
      rw [ge_iff_le, le_inv_mul_iff₀ (by positivity)]
      have hh : r ^ 2 ≤ A + r ^ 2 := by linarith
      have h4 : r ^ 4 = r ^ 2 * r ^ 2 := by ring
      have h5 := mul_le_mul_of_nonneg_left hh (by positivity : (0:ℝ) ≤ r ^ 2 * (A + r ^ 2))
      rw [h4]; nlinarith
    have h2 : 2 * A * (A + 3 * r ^ 2) ≤ 6 * A * (A + r ^ 2) := by nlinarith
    nlinarith

/-! ### Radial symbol bounds -/

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- `Q(r) = (A + r²)^{-s}` as the `n = 0` remainder. -/
lemma mw_Q_eq (s A r : ℝ) : mwR 0 s A (0 + r ^ 2) = (A + r ^ 2) ^ (-s) := by simp [mwR]

/-- **Log-power symbol bound.** -/
theorem mw_logpow_symbol {A s S : ℝ} (hA : 0 < A) (hs : 0 ≤ s) (hS : s ≤ S) (p : ℕ) {F : V → ℝ}
    (hF : ∀ y : V, y ≠ 0 → F y = (-log (A + ‖y‖ ^ 2)) ^ p * (A + ‖y‖ ^ 2) ^ (-s)) :
    ∀ k : ℕ, k ≤ 2 → ∀ ξ : V, 1 ≤ ‖ξ‖ →
      ‖iteratedFDeriv ℝ k F ξ‖ ≤ 3 * (4 * ((1 + 10 * p ^ 2) * (log (A + 1) + 2) ^ p) * mwK 0 S A) *
        ‖ξ‖ ^ (-(2 * s) - k) * (1 + log ‖ξ‖) ^ p := by
  obtain ⟨hP1, hP2, bP0, bP1, bP2⟩ := mwP_profile hA.le p
  obtain ⟨hQ1, hQ2, bQ0, bQ1, bQ2⟩ := mwR_profile 0 hs hS le_rfl (by simpa using hA) le_rfl
    (by nlinarith : -((1:ℝ) ^ 2 / 2) ≤ A)
  have hKp : 0 ≤ (1 + 10 * (p:ℝ) ^ 2) * (log (A + 1) + 2) ^ p := by
    have : 0 ≤ log (A + 1) := log_nonneg (by linarith); positivity
  obtain ⟨h1, h2, b0, b1, b2⟩ := mw_prod_profile zero_lt_one hP1 hP2 hQ1 hQ2 hKp
    (mwK_nonneg 0 (hs.trans hS) A) (fun r hr => by have : 0 ≤ log r := log_nonneg hr; positivity)
    bP0 bP1 bP2 bQ0 bQ1 bQ2
  intro k hk ξ hξ
  have hF' : ∀ y : V, y ≠ 0 → F y = (fun r => mwP A p r * mwR 0 s A (0 + r ^ 2)) ‖y‖ := by
    intro y hy; rw [hF y hy]; simp only [mw_Q_eq]; rfl
  have := mw_radial_symbol hF' h1 h2 le_rfl (fun r hr => by have : 0 ≤ log r := log_nonneg hr; positivity)
    b0 b1 b2 k hk ξ hξ
  convert this using 3
  push_cast; ring

/-- **Symbol bound for `e_{j,1}`.** -/
theorem mw_ejone_symbol {A s S : ℝ} (hA : 0 < A) (hs : 0 ≤ s) (hS : s ≤ S) {F : V → ℝ}
    (hF : ∀ y : V, y ≠ 0 → F y = (-log (A + ‖y‖ ^ 2) + 2 * log ‖y‖) * (A + ‖y‖ ^ 2) ^ (-s)) :
    ∀ k : ℕ, k ≤ 2 → ∀ ξ : V, 1 ≤ ‖ξ‖ →
      ‖iteratedFDeriv ℝ k F ξ‖ ≤ 3 * (4 * (6 * A) * mwK 0 S A) * ‖ξ‖ ^ (-(2 * s) - 2 - k) := by
  obtain ⟨hP1, hP2, bP0, bP1, bP2⟩ := mwE_profile hA.le
  obtain ⟨hQ1, hQ2, bQ0, bQ1, bQ2⟩ := mwR_profile 0 hs hS le_rfl (by simpa using hA) le_rfl
    (by nlinarith : -((1:ℝ) ^ 2 / 2) ≤ A)
  obtain ⟨h1, h2, b0, b1, b2⟩ := mw_prod_profile zero_lt_one hP1 hP2 hQ1 hQ2 (by positivity)
    (mwK_nonneg 0 (hs.trans hS) A) (fun _ _ => zero_le_one) bP0 bP1 bP2 bQ0 bQ1 bQ2
  intro k hk ξ hξ
  have hF' : ∀ y : V, y ≠ 0 → F y = (fun r => mwE A r * mwR 0 s A (0 + r ^ 2)) ‖y‖ := by
    intro y hy; rw [hF y hy]; simp only [mw_Q_eq]; rfl
  have := mw_radial_symbol hF' h1 h2 le_rfl (fun _ _ => zero_le_one) b0 b1 b2 k hk ξ hξ
  rw [mul_one] at this
  convert this using 3
  push_cast; ring

/-! ### Scalar facts -/

/-- `∂^p_b x^{-b-c} = (-log x)^p x^{-b-c}`. -/
theorem mw_iteratedDeriv_rpow {x : ℝ} (hx : 0 < x) (c : ℝ) (p : ℕ) :
    iteratedDeriv p (fun b => x ^ (-b - c)) = fun b => (-log x) ^ p * x ^ (-b - c) := by
  induction p with
  | zero => funext b; simp
  | succ p ih =>
    rw [iteratedDeriv_succ, ih]
    funext b
    have h : HasDerivAt (fun b => x ^ (-b - c)) (log x * (-1) * x ^ (-b - c)) b :=
      ((hasDerivAt_id b).neg.sub_const c).const_rpow hx
    rw [(h.const_mul ((-log x) ^ p)).deriv]
    ring

theorem mw_contDiff_rpow_exp {x : ℝ} (hx : 0 < x) (c : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun b => x ^ (-b - c)) := by
  have e : (fun b => x ^ (-b - c)) = fun b => exp (log x * (-b - c)) := by
    funext b; rw [rpow_def_of_pos hx]
  rw [e]
  exact (contDiff_const.mul (contDiff_neg.sub contDiff_const)).exp

/-- `|(-log x)^p x^{-s}| ≤ C` for `x ≥ A > 0`, `0 < lo ≤ s ≤ S`. -/
theorem mw_log_pow_rpow_bdd {A lo S : ℝ} (hA : 0 < A) (hlo : 0 < lo) (p : ℕ) :
    ∃ C, ∀ s, lo ≤ s → s ≤ S → ∀ x, A ≤ x → |(-log x) ^ p * x ^ (-s)| ≤ C := by
  set ε := lo / (p + 1)
  have hε : 0 < ε := by positivity
  have hpε : p * ε ≤ lo := by
    simp only [ε]; rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
  refine ⟨max ((1 / ε) ^ p) (|log A| ^ p * A ^ (-S)), fun s hs hsS x hx => ?_⟩
  have hx0 : 0 < x := by linarith
  rw [abs_mul, abs_pow, abs_neg, abs_of_pos (rpow_pos_of_pos hx0 _)]
  rcases le_or_gt 1 x with h1 | h1
  · refine le_max_of_le_left ?_
    have hl : |log x| ≤ x ^ ε / ε := by
      rw [abs_of_nonneg (log_nonneg h1)]; exact log_le_rpow_div hx0.le hε
    have e : (x ^ ε / ε) ^ p * x ^ (-s) = (1 / ε) ^ p * x ^ (p * ε - s) := by
      rw [div_eq_mul_one_div, mul_pow, ← rpow_natCast, ← rpow_mul hx0.le, mul_comm _ ((1 / ε) ^ p),
        mul_assoc, ← rpow_add hx0]
      ring_nf
    calc |log x| ^ p * x ^ (-s) ≤ (x ^ ε / ε) ^ p * x ^ (-s) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hl p) (by positivity)
      _ = (1 / ε) ^ p * x ^ (p * ε - s) := e
      _ ≤ (1 / ε) ^ p * 1 :=
          mul_le_mul_of_nonneg_left (rpow_le_one_of_one_le_of_nonpos h1 (by linarith)) (by positivity)
      _ = _ := mul_one _
  · refine le_max_of_le_right ?_
    have hA1 : A < 1 := lt_of_le_of_lt hx h1
    have hl : |log x| ≤ |log A| := by
      rw [abs_of_neg (log_neg hx0 h1), abs_of_neg (log_neg hA hA1)]
      linarith [log_le_log hA hx]
    have h2 : x ^ (-s) ≤ A ^ (-s) := rpow_le_rpow_of_nonpos hA hx (by linarith)
    have h3 : A ^ (-s) ≤ A ^ (-S) := rpow_le_rpow_of_exponent_ge hA hA1.le (by linarith)
    exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hl p) (h2.trans h3) (by positivity) (by positivity)

/-- **Two-sided bracket bounds**, uniform in `0 ≤ s ≤ S`. -/
theorem mw_bracket {A S : ℝ} (hA : 0 < A) {s : ℝ} (hs : 0 ≤ s) (hS : s ≤ S) {r : ℝ} (hr : 0 ≤ r) :
    (A + 1) ^ (-S) * (1 + r) ^ (-(2 * s)) ≤ (A + r ^ 2) ^ (-s) ∧
      (A + r ^ 2) ^ (-s) ≤ (min A 1 / 2) ^ (-S) * (1 + r) ^ (-(2 * s)) := by
  have hsq : ∀ y : ℝ, 0 ≤ y → ((1 + r) ^ 2) ^ y = (1 + r) ^ (2 * y) := fun y _ => by
    rw [← rpow_natCast, ← rpow_mul (by positivity)]; norm_num
  have hκ : 0 < min A 1 / 2 := by positivity
  have hκ1 : min A 1 / 2 ≤ 1 := by have := min_le_right A 1; linarith
  constructor
  · have h1 : A + r ^ 2 ≤ (A + 1) * (1 + r) ^ 2 := by nlinarith
    calc (A + 1) ^ (-S) * (1 + r) ^ (-(2 * s)) ≤ (A + 1) ^ (-s) * (1 + r) ^ (-(2 * s)) :=
          mul_le_mul_of_nonneg_right (rpow_le_rpow_of_exponent_le (by linarith) (by linarith)) (by positivity)
      _ = ((A + 1) * (1 + r) ^ 2) ^ (-s) := by
          rw [mul_rpow (by positivity) (by positivity), ← rpow_natCast, ← rpow_mul (by positivity)]
          norm_num
      _ ≤ (A + r ^ 2) ^ (-s) := rpow_le_rpow_of_nonpos (by positivity) h1 (by linarith)
  · have h1 : min A 1 / 2 * (1 + r) ^ 2 ≤ A + r ^ 2 := by
      have := min_le_left A 1; have := min_le_right A 1
      have hm : 0 ≤ min A 1 := by positivity
      nlinarith [sq_nonneg (1 - r)]
    calc (A + r ^ 2) ^ (-s) ≤ (min A 1 / 2 * (1 + r) ^ 2) ^ (-s) :=
          rpow_le_rpow_of_nonpos (by positivity) h1 (by linarith)
      _ = (min A 1 / 2) ^ (-s) * (1 + r) ^ (-(2 * s)) := by
          rw [mul_rpow hκ.le (by positivity), ← rpow_natCast, ← rpow_mul (by positivity)]
          norm_num
      _ ≤ (min A 1 / 2) ^ (-S) * (1 + r) ^ (-(2 * s)) :=
          mul_le_mul_of_nonneg_right (rpow_le_rpow_of_exponent_ge hκ hκ1 (by linarith)) (by positivity)

end GaussianLean

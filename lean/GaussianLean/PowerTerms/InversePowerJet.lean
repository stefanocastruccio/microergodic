import Mathlib
import GaussianLean.PowerTerms.RealRadialSymbols

/-!
# The jet expansion of `(A + u)^{-s}` at `u = ∞` with remainder bounds (`MW`, Matérn non-vacuity)

* `mwc m s = (-1)^m s(s+1)⋯(s+m-1)/m! = binom(-s, m)`;
* `mwR n s A u = (A + u)^{-s} - ∑_{m<n} mwc m s A^m u^{-s-m}`, the remainder after `n` terms;
* exact derivative identities `∂_u R_n(s) = -s R_n(s+1)` (`hasDerivAt_mwR_u`) and `∂_A R_{n+1}(s) = -s R_n(s+1)`
  (`hasDerivAt_mwR_A`), with `R_{n+1}(s)|_{A=0} = 0`;
* `mwR_bound`: `|R_n(s; A, u)| ≤ 2^{s+n}(s+n)^n |A|^n u^{-s-n}` for `s ≥ 0`, `u > 0`, `A ≥ -u/2`;
* the radial profile `r ↦ R_n(s; A, B + r²)` with its first two `r`-derivatives and the rates
  `r^{-2s-2n-i}` (`mwR_profile`), uniformly for `0 ≤ s ≤ S`; the radial symbol bound `mwR_symbol`.
-/

open Real Finset Filter Topology

noncomputable section

namespace GaussianLean

/-- `binom(-s, m) = (-1)^m s(s+1)⋯(s+m-1)/m!`. -/
def mwc (m : ℕ) (s : ℝ) : ℝ := (-1) ^ m * (∏ i ∈ range m, (s + i)) / (m.factorial : ℝ)

/-- The remainder of the jet expansion of `(A + u)^{-s}` after `n` terms. -/
def mwR (n : ℕ) (s A u : ℝ) : ℝ := (A + u) ^ (-s) - ∑ m ∈ range n, mwc m s * A ^ m * u ^ (-s - m)

lemma mwc_zero (s : ℝ) : mwc 0 s = 1 := by simp [mwc]

lemma mw_prod_succ (m : ℕ) (s : ℝ) : ∏ i ∈ range (m + 1), (s + i) = s * ∏ i ∈ range m, (s + 1 + i) := by
  rw [prod_range_succ', mul_comm]
  congr 1
  · simp
  · exact prod_congr rfl fun i _ => by push_cast; ring

lemma mwc_succ (m : ℕ) (s : ℝ) : ((m : ℝ) + 1) * mwc (m + 1) s = -s * mwc m (s + 1) := by
  rw [mwc, mwc, mw_prod_succ, Nat.factorial_succ]
  push_cast
  have : (m.factorial : ℝ) ≠ 0 := by positivity
  field_simp
  ring

lemma mwc_shift (m : ℕ) (s : ℝ) : (s + m) * mwc m s = s * mwc m (s + 1) := by
  have h1 := mw_prod_succ m s
  rw [prod_range_succ] at h1
  calc (s + m) * mwc m s = (-1) ^ m * ((∏ x ∈ range m, (s + x)) * (s + m)) / (m.factorial : ℝ) := by
        rw [mwc]; ring
    _ = (-1) ^ m * (s * ∏ i ∈ range m, (s + 1 + i)) / (m.factorial : ℝ) := by rw [h1]
    _ = s * mwc m (s + 1) := by rw [mwc]; ring

lemma mwR_succ (n : ℕ) (s A u : ℝ) : mwR (n + 1) s A u =
    (A + u) ^ (-s) - u ^ (-s) - ∑ m ∈ range n, mwc (m + 1) s * A ^ (m + 1) * u ^ (-s - ((m + 1 : ℕ) : ℝ)) := by
  rw [mwR, sum_range_succ', mwc_zero]
  simp only [pow_zero, mul_one, one_mul, CharP.cast_eq_zero, sub_zero]
  ring

lemma mwR_succ_zero (n : ℕ) (s u : ℝ) : mwR (n + 1) s 0 u = 0 := by
  rw [mwR_succ]; simp

/-- `∂_u R_n(s) = -s R_n(s+1)`. -/
theorem hasDerivAt_mwR_u (n : ℕ) (s A : ℝ) {u : ℝ} (hu : 0 < u) (hAu : 0 < A + u) :
    HasDerivAt (fun u => mwR n s A u) (-s * mwR n (s + 1) A u) u := by
  have h1 : HasDerivAt (fun u => (A + u) ^ (-s)) (1 * (-s) * (A + u) ^ (-s - 1)) u :=
    ((hasDerivAt_id u).const_add A).rpow_const (Or.inl hAu.ne')
  have h2 : ∀ m ∈ range n, HasDerivAt (fun u => mwc m s * A ^ m * u ^ (-s - m))
      (mwc m s * A ^ m * ((-s - m) * u ^ (-s - m - 1))) u :=
    fun m _ => by
      have := (Real.hasDerivAt_rpow_const (p := -s - m) (Or.inl hu.ne')).const_mul (mwc m s * A ^ m)
      exact this
  unfold mwR
  refine (h1.fun_sub (HasDerivAt.fun_sum h2)).congr_deriv ?_
  rw [mul_sub, mul_sum]
  refine congrArg₂ (· - ·) ?_ ?_
  · rw [show -(s + 1) = -s - 1 by ring]; ring
  · refine sum_congr rfl fun m _ => ?_
    have := mwc_shift m s
    rw [show -(s + 1) - (m : ℝ) = -s - m - 1 by ring]
    linear_combination (-(A ^ m * u ^ (-s - m - 1))) * this

/-- `∂_A R_{n+1}(s) = -s R_n(s+1)`. -/
theorem hasDerivAt_mwR_A (n : ℕ) (s u : ℝ) {A : ℝ} (hAu : 0 < A + u) :
    HasDerivAt (fun A => mwR (n + 1) s A u) (-s * mwR n (s + 1) A u) A := by
  have e : (fun A => mwR (n + 1) s A u) = fun A => (A + u) ^ (-s) - u ^ (-s) -
      ∑ m ∈ range n, mwc (m + 1) s * A ^ (m + 1) * u ^ (-s - ((m + 1 : ℕ) : ℝ)) := by
    funext A; exact mwR_succ n s A u
  rw [e]
  have h1 : HasDerivAt (fun A => (A + u) ^ (-s)) (1 * (-s) * (A + u) ^ (-s - 1)) A :=
    ((hasDerivAt_id A).add_const u).rpow_const (Or.inl hAu.ne')
  have h2 : ∀ m ∈ range n, HasDerivAt (fun A => mwc (m + 1) s * A ^ (m + 1) * u ^ (-s - ((m + 1 : ℕ) : ℝ)))
      (mwc (m + 1) s * (((m + 1 : ℕ) : ℝ) * A ^ m) * u ^ (-s - ((m + 1 : ℕ) : ℝ))) A := by
    intro m _
    have := ((hasDerivAt_pow (m + 1) A).const_mul (mwc (m + 1) s)).mul_const (u ^ (-s - ((m + 1 : ℕ) : ℝ)))
    simpa using this
  have h3 := (h1.sub_const (u ^ (-s))).fun_sub (HasDerivAt.fun_sum h2)
  refine h3.congr_deriv ?_
  unfold mwR
  rw [mul_sub, mul_sum]
  refine congrArg₂ (· - ·) ?_ ?_
  · rw [show -(s + 1) = -s - 1 by ring]; ring
  · refine sum_congr rfl fun m _ => ?_
    have := mwc_succ m s
    rw [show -s - ((m + 1 : ℕ) : ℝ) = -(s + 1) - m by push_cast; ring]
    push_cast
    linear_combination (A ^ m * u ^ (-(s + 1) - m)) * this

/-- **Value bound for the remainder.** -/
theorem mwR_bound (n : ℕ) : ∀ (s A u : ℝ), 0 ≤ s → 0 < u → -(u / 2) ≤ A →
    |mwR n s A u| ≤ 2 ^ (s + n) * (s + n) ^ n * |A| ^ n * u ^ (-s - n) := by
  induction n with
  | zero =>
    intro s A u hs hu hA
    simp only [mwR, range_zero, sum_empty, sub_zero, CharP.cast_eq_zero, add_zero, pow_zero, mul_one]
    have hp : u / 2 ≤ A + u := by linarith
    rw [abs_of_pos (rpow_pos_of_pos (by linarith) _)]
    calc (A + u) ^ (-s) ≤ (u / 2) ^ (-s) := rpow_le_rpow_of_nonpos (by positivity) hp (by linarith)
      _ = 2 ^ s * u ^ (-s) := by
        rw [div_eq_mul_inv, mul_rpow hu.le (by norm_num), inv_rpow (by norm_num),
          rpow_neg (by norm_num : (0:ℝ) ≤ 2), inv_inv, mul_comm]
  | succ n ih =>
    intro s A u hs hu hA
    have hmem : ∀ x ∈ Set.uIcc 0 A, -(u / 2) ≤ x ∧ |x| ≤ |A| := by
      intro x hx
      refine ⟨?_, by simpa using Set.abs_sub_left_of_mem_uIcc hx⟩
      rcases Set.mem_uIcc.1 hx with ⟨h1, -⟩ | ⟨h1, -⟩ <;> linarith
    set K : ℝ := 2 ^ (s + 1 + n) * (s + 1 + n) ^ n * |A| ^ n * u ^ (-(s + 1) - n)
    have hder : ∀ x ∈ Set.uIcc 0 A, HasDerivWithinAt (fun A => mwR (n + 1) s A u)
        (-s * mwR n (s + 1) x u) (Set.uIcc 0 A) x :=
      fun x hx => (hasDerivAt_mwR_A n s u (by linarith [(hmem x hx).1])).hasDerivWithinAt
    have hb : ∀ x ∈ Set.uIcc 0 A, ‖-s * mwR n (s + 1) x u‖ ≤ s * K := by
      intro x hx
      rw [norm_mul, norm_neg, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hs]
      refine mul_le_mul_of_nonneg_left ((ih (s + 1) x u (by linarith) hu (hmem x hx).1).trans ?_) hs
      have := pow_le_pow_left₀ (abs_nonneg x) (hmem x hx).2 n
      have h0 : 0 ≤ 2 ^ (s + 1 + n) * (s + 1 + n) ^ n := by positivity
      have h1 : 0 ≤ u ^ (-(s + 1) - n) := by positivity
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left this h0) h1
    have hmv := (convex_uIcc (0 : ℝ) A).norm_image_sub_le_of_norm_hasDerivWithin_le hder hb
      Set.left_mem_uIcc Set.right_mem_uIcc
    rw [mwR_succ_zero, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at hmv
    refine hmv.trans ?_
    simp only [K]
    push_cast
    rw [show s + (n + 1) = s + 1 + n by ring, show -s - (n + 1) = -(s + 1) - n by ring]
    have h2 : (s + 1 + n) ^ n * s ≤ (s + 1 + n) ^ n * (s + 1 + n) :=
      mul_le_mul_of_nonneg_left (by linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]) (by positivity)
    calc s * (2 ^ (s + 1 + n) * (s + 1 + n) ^ n * |A| ^ n * u ^ (-(s + 1) - n)) * |A|
        = 2 ^ (s + 1 + n) * ((s + 1 + n) ^ n * s) * (|A| ^ n * |A|) * u ^ (-(s + 1) - n) := by ring
      _ ≤ 2 ^ (s + 1 + n) * ((s + 1 + n) ^ n * (s + 1 + n)) * (|A| ^ n * |A|) * u ^ (-(s + 1) - n) := by
          gcongr
      _ = _ := by rw [← pow_succ, ← pow_succ]

/-! ### The radial profile `r ↦ R_n(s; A, B + r²)` -/

theorem hasDerivAt_mwR_r (n : ℕ) (s A B : ℝ) (hB : 0 ≤ B) (hAB : 0 < A + B) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun r => mwR n s A (B + r ^ 2)) (-s * mwR n (s + 1) A (B + r ^ 2) * (2 * r)) r := by
  have hq : HasDerivAt (fun r : ℝ => B + r ^ 2) (2 * r) r := by
    simpa using (hasDerivAt_pow 2 r).const_add B
  have hu : 0 < B + r ^ 2 := by positivity
  exact (hasDerivAt_mwR_u n s A hu (by nlinarith)).comp r hq

lemma mw_rpow_sq_le {B r x : ℝ} (hB : 0 ≤ B) (hr : 0 < r) (hx : x ≤ 0) : (B + r ^ 2) ^ x ≤ r ^ (2 * x) := by
  have h : (r ^ 2) ^ x = r ^ (2 * x) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hr.le]; norm_num
  rw [← h]
  exact rpow_le_rpow_of_nonpos (by positivity) (by linarith) hx

/-- `2^{s+n}(s+n)^n` is monotone in `s ≥ 0`. -/
lemma mw_K_mono (n : ℕ) {s S : ℝ} (hs : 0 ≤ s) (hS : s ≤ S) :
    2 ^ (s + n) * (s + n) ^ n ≤ 2 ^ (S + n) * (S + n) ^ n := by
  have h1 : (2 : ℝ) ^ (s + n) ≤ 2 ^ (S + n) := rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have h2 : (s + n) ^ n ≤ (S + n) ^ n := pow_le_pow_left₀ (by positivity) (by linarith) n
  gcongr

/-- The constant of the radial symbol bound, uniform in `0 ≤ s ≤ S`. -/
def mwK (n : ℕ) (S A : ℝ) : ℝ := (1 + 2 * S + 4 * S * (S + 1)) * (2 ^ (S + 2 + n) * (S + 2 + n) ^ n) * |A| ^ n

lemma mwR_val_le (n : ℕ) {s A B r : ℝ} (hs : 0 ≤ s) (hB : 0 ≤ B) (hr : 0 < r) (hA : -(r ^ 2 / 2) ≤ A) :
    |mwR n s A (B + r ^ 2)| ≤ 2 ^ (s + n) * (s + n) ^ n * |A| ^ n * r ^ (-(2 * s + 2 * n)) := by
  refine (mwR_bound n s A (B + r ^ 2) hs (by positivity) (by nlinarith)).trans ?_
  have := mw_rpow_sq_le (x := -s - n) hB hr (by linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)])
  rw [show 2 * (-s - (n : ℝ)) = -(2 * s + 2 * n) by ring] at this
  exact mul_le_mul_of_nonneg_left this (by positivity)

lemma mw_r_mul_rpow {r : ℝ} (hr : 0 < r) (a : ℝ) : r * r ^ a = r ^ (a + 1) := by
  rw [rpow_add hr, rpow_one, mul_comm]

lemma mw_r_sq_mul_rpow {r : ℝ} (hr : 0 < r) (a : ℝ) : r ^ 2 * r ^ a = r ^ (a + 2) := by
  rw [rpow_add hr, mul_comm]; norm_cast

/-- **The profile of the remainder and its rates.** -/
theorem mwR_profile (n : ℕ) {s S A B R₀ : ℝ} (hs : 0 ≤ s) (hS : s ≤ S) (hB : 0 ≤ B) (hAB : 0 < A + B)
    (hR : 1 ≤ R₀) (hA : -(R₀ ^ 2 / 2) ≤ A) :
    (∀ r > 0, HasDerivAt (fun r => mwR n s A (B + r ^ 2)) (-2 * s * r * mwR n (s + 1) A (B + r ^ 2)) r) ∧
    (∀ r > 0, HasDerivAt (fun r => -2 * s * r * mwR n (s + 1) A (B + r ^ 2))
      (-2 * s * mwR n (s + 1) A (B + r ^ 2) + 4 * s * (s + 1) * r ^ 2 * mwR n (s + 2) A (B + r ^ 2)) r) ∧
    (∀ r, R₀ ≤ r → |mwR n s A (B + r ^ 2)| ≤ mwK n S A * r ^ (-(2 * s + 2 * n)) * 1) ∧
    (∀ r, R₀ ≤ r → |-2 * s * r * mwR n (s + 1) A (B + r ^ 2)| ≤ mwK n S A * r ^ (-(2 * s + 2 * n) - 1) * 1) ∧
    (∀ r, R₀ ≤ r → |-2 * s * mwR n (s + 1) A (B + r ^ 2) + 4 * s * (s + 1) * r ^ 2 * mwR n (s + 2) A (B + r ^ 2)|
      ≤ mwK n S A * r ^ (-(2 * s + 2 * n) - 2) * 1) := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hS0 : 0 ≤ S := hs.trans hS
  set Kt : ℝ := 2 ^ (S + 2 + n) * (S + 2 + n) ^ n
  have hK0 : 0 ≤ Kt := by positivity
  have hK1 : 2 ^ (s + n) * (s + n) ^ n ≤ Kt := by
    have := mw_K_mono n hs (show s ≤ S + 2 by linarith); simpa [Kt] using this
  have hK2 : 2 ^ (s + 1 + n) * (s + 1 + n) ^ n ≤ Kt := by
    have := mw_K_mono n (show 0 ≤ s + 1 by linarith) (show s + 1 ≤ S + 2 by linarith); simpa [Kt] using this
  have hK3 : 2 ^ (s + 2 + n) * (s + 2 + n) ^ n ≤ Kt := by
    have := mw_K_mono n (show 0 ≤ s + 2 by linarith) (show s + 2 ≤ S + 2 by linarith); simpa [Kt] using this
  have hAn : 0 ≤ |A| ^ n := by positivity
  have hmwK : mwK n S A = (1 + 2 * S + 4 * S * (S + 1)) * Kt * |A| ^ n := rfl
  refine ⟨fun r hr => ?_, fun r hr => ?_, fun r hr => ?_, fun r hr => ?_, fun r hr => ?_⟩
  · have := hasDerivAt_mwR_r n s A B hB hAB hr
    convert this using 1; ring
  · have h1 := ((hasDerivAt_id r).const_mul (-2 * s)).mul (hasDerivAt_mwR_r n (s + 1) A B hB hAB hr)
    convert h1 using 1
    · funext r; simp
    · rw [show s + 1 + 1 = s + 2 by ring]; simp; ring
  all_goals
    have hr0 : 0 < r := by linarith
    have hA' : -(r ^ 2 / 2) ≤ A := by
      have : R₀ ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (by linarith) hr 2
      linarith
    have hp : ∀ x : ℝ, 0 ≤ r ^ x := fun x => (rpow_pos_of_pos hr0 x).le
  · rw [mul_one]
    refine (mwR_val_le n hs hB hr0 hA').trans ?_
    rw [hmwK]
    have := mul_le_mul_of_nonneg_right hK1 hAn
    have h1 : 1 ≤ 1 + 2 * S + 4 * S * (S + 1) := by nlinarith
    have h2 : Kt * |A| ^ n ≤ (1 + 2 * S + 4 * S * (S + 1)) * Kt * |A| ^ n := by
      calc Kt * |A| ^ n = 1 * (Kt * |A| ^ n) := by ring
        _ ≤ (1 + 2 * S + 4 * S * (S + 1)) * (Kt * |A| ^ n) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = _ := by ring
    exact mul_le_mul_of_nonneg_right (this.trans h2) (hp _)
  · rw [mul_one]
    have hv := mwR_val_le n (s := s + 1) (by linarith) hB hr0 hA'
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos hr0, abs_neg, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2),
      abs_of_nonneg hs]
    have he : r * r ^ (-(2 * (s + 1) + 2 * n)) = r ^ (-(2 * s + 2 * n) - 1) := by
      rw [mw_r_mul_rpow hr0]; congr 1; ring
    calc 2 * s * r * |mwR n (s + 1) A (B + r ^ 2)|
        ≤ 2 * s * r * (2 ^ (s + 1 + n) * (s + 1 + n) ^ n * |A| ^ n * r ^ (-(2 * (s + 1) + 2 * n))) :=
          mul_le_mul_of_nonneg_left hv (by positivity)
      _ = 2 * s * (2 ^ (s + 1 + n) * (s + 1 + n) ^ n) * |A| ^ n * (r * r ^ (-(2 * (s + 1) + 2 * n))) := by ring
      _ ≤ (1 + 2 * S + 4 * S * (S + 1)) * Kt * |A| ^ n * r ^ (-(2 * s + 2 * n) - 1) := by
          rw [he]
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hAn) (hp _)
          have : 2 * s * (2 ^ (s + 1 + n) * (s + 1 + n) ^ n) ≤ 2 * S * Kt :=
            mul_le_mul (by linarith) hK2 (by positivity) (by positivity)
          have h2 : 2 * S * Kt ≤ (1 + 2 * S + 4 * S * (S + 1)) * Kt :=
            mul_le_mul_of_nonneg_right (by nlinarith) hK0
          linarith
  · rw [mul_one]
    have hv1 := mwR_val_le n (s := s + 1) (by linarith) hB hr0 hA'
    have hv2 := mwR_val_le n (s := s + 2) (by linarith) hB hr0 hA'
    have he1 : r ^ (-(2 * (s + 1) + 2 * n)) = r ^ (-(2 * s + 2 * n) - 2) := by congr 1; ring
    have he2 : r ^ 2 * r ^ (-(2 * (s + 2) + 2 * n)) = r ^ (-(2 * s + 2 * n) - 2) := by
      rw [mw_r_sq_mul_rpow hr0]; congr 1; ring
    rw [he1] at hv1
    refine (abs_add_le _ _).trans ?_
    simp only [abs_mul, abs_neg]
    rw [abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2),
      abs_of_nonneg hs, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 4), abs_of_nonneg (by linarith : 0 ≤ s + 1),
      abs_of_nonneg (by positivity : 0 ≤ r ^ 2)]
    have t1 : 2 * s * |mwR n (s + 1) A (B + r ^ 2)| ≤ 2 * S * Kt * |A| ^ n * r ^ (-(2 * s + 2 * n) - 2) := by
      calc 2 * s * |mwR n (s + 1) A (B + r ^ 2)|
          ≤ 2 * s * (2 ^ (s + 1 + n) * (s + 1 + n) ^ n * |A| ^ n * r ^ (-(2 * s + 2 * n) - 2)) :=
            mul_le_mul_of_nonneg_left hv1 (by positivity)
        _ ≤ 2 * S * (Kt * |A| ^ n * r ^ (-(2 * s + 2 * n) - 2)) := by
            refine mul_le_mul (by linarith) ?_ (by positivity) (by positivity)
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK2 hAn) (hp _)
        _ = _ := by ring
    have t2 : 4 * s * (s + 1) * r ^ 2 * |mwR n (s + 2) A (B + r ^ 2)| ≤
        4 * S * (S + 1) * Kt * |A| ^ n * r ^ (-(2 * s + 2 * n) - 2) := by
      calc 4 * s * (s + 1) * r ^ 2 * |mwR n (s + 2) A (B + r ^ 2)|
          ≤ 4 * s * (s + 1) * r ^ 2 * (2 ^ (s + 2 + n) * (s + 2 + n) ^ n * |A| ^ n *
              r ^ (-(2 * (s + 2) + 2 * n))) := mul_le_mul_of_nonneg_left hv2 (by positivity)
        _ = 4 * s * (s + 1) * (2 ^ (s + 2 + n) * (s + 2 + n) ^ n) * |A| ^ n *
              (r ^ 2 * r ^ (-(2 * (s + 2) + 2 * n))) := by ring
        _ ≤ 4 * S * (S + 1) * Kt * |A| ^ n * r ^ (-(2 * s + 2 * n) - 2) := by
            rw [he2]
            refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hAn) (hp _)
            refine mul_le_mul ?_ hK3 (by positivity) (by positivity)
            nlinarith
    have hq : 0 ≤ Kt * |A| ^ n * r ^ (-(2 * s + 2 * n) - 2) := by positivity
    rw [hmwK]
    nlinarith

lemma mwK_nonneg (n : ℕ) {S : ℝ} (hS : 0 ≤ S) (A : ℝ) : 0 ≤ mwK n S A := by
  unfold mwK; positivity

/-- **Radial symbol bound for the remainder**: for `F(ω) = R_n(s; A, B + |ω|²)` (off the origin),
`‖D^k F(ω)‖ ≤ 3K|ω|^{-2s-2n-k}`, `k ≤ 2`, `|ω| ≥ R₀`, uniformly in `0 ≤ s ≤ S`. -/
theorem mwR_symbol {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (n : ℕ) {s S A B R₀ : ℝ}
    (hs : 0 ≤ s) (hS : s ≤ S) (hB : 0 ≤ B) (hAB : 0 < A + B) (hR : 1 ≤ R₀) (hA : -(R₀ ^ 2 / 2) ≤ A)
    {F : V → ℝ} (hF : ∀ y : V, y ≠ 0 → F y = mwR n s A (B + ‖y‖ ^ 2)) :
    ∀ k : ℕ, k ≤ 2 → ∀ ξ : V, R₀ ≤ ‖ξ‖ →
      ‖iteratedFDeriv ℝ k F ξ‖ ≤ 3 * mwK n S A * ‖ξ‖ ^ (-(2 * s + 2 * n) - k) := by
  obtain ⟨h1, h2, b0, b1, b2⟩ := mwR_profile n hs hS hB hAB hR hA
  intro k hk ξ hξ
  have := mw_radial_symbol (w := fun _ => 1) hF h1 h2 hR (fun _ _ => zero_le_one) b0 b1 b2 k hk ξ hξ
  simpa using this

end GaussianLean

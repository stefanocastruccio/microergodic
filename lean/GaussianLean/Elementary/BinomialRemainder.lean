import Mathlib
import GaussianLean.Fourier.HomogeneousPartition

/-!
# Generalized Cauchy expansion I: one-dimensional binomial remainder

`T(y) = (1+y)^p`, its Taylor polynomial `P_N(y) = ∑_{j ≤ N} binom(p,j) y^j` and the remainder
`R_N = T - P_N`. Main result `gceR_deriv_bound`: for every `k` there is `A` with
`|R_N^{(k)}(y)| ≤ A y^{N+1-k}` on `(0,1]` (real exponent), where `R_N^{(k)} = deriv^[k] R_N`.
Also `iterate_deriv_comp_mul` (scaling), used for the Faà di Bruno bounds.
-/

open Real Polynomial Set Finset

noncomputable section

namespace GaussianLean

/-- `deriv^[k] (h (c ·)) = c^k (deriv^[k] h)(c ·)` (unconditional). -/
lemma iterate_deriv_comp_mul (h : ℝ → ℝ) (c : ℝ) (k : ℕ) :
    deriv^[k] (fun v => h (c * v)) = fun v => c ^ k * deriv^[k] h (c * v) := by
  induction k with
  | zero => funext v; simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    funext v
    show deriv (fun v => c ^ k * deriv^[k] h (c * v)) v = _
    rw [deriv_const_mul_field']
    beta_reduce
    rw [deriv_comp_mul_left (f := deriv^[k] h), smul_eq_mul, Function.iterate_succ_apply']
    ring

/-- `deriv^[k] ((1 + ·)^p) = (descPochhammer k)(p) (1+·)^{p-k}`. -/
lemma iterate_deriv_one_add_rpow (p : ℝ) (k : ℕ) :
    deriv^[k] (fun y : ℝ => (1 + y) ^ p) = fun y => (descPochhammer ℝ k).eval p * (1 + y) ^ (p - k) := by
  have : ∀ k : ℕ, deriv^[k] (fun y : ℝ => (1 + y) ^ p) = fun y => deriv^[k] (fun x : ℝ => x ^ p) (y + 1) := by
    intro k
    induction k with
    | zero => funext y; simp [add_comm]
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih]
      funext y
      rw [deriv_comp_add_const (deriv^[k] fun x : ℝ => x ^ p), Function.iterate_succ_apply']
  rw [this]
  funext y
  rw [iter_deriv_rpow_const, add_comm]

lemma descPochhammer_eval_eq_choose (p : ℝ) (k : ℕ) :
    (descPochhammer ℝ k).eval p = k.factorial * Ring.choose p k := by
  have := Ring.descPochhammer_eq_factorial_smul_choose p k
  rw [← descPochhammer_map (algebraMap ℤ ℝ), eval_map_algebraMap]
  rw [← aeval_eq_smeval] at this
  rw [this, nsmul_eq_mul]

/-- The Taylor polynomial `P_N = ∑_{j ≤ N} binom(p,j) X^j`. -/
def gceP (p : ℝ) (N : ℕ) : ℝ[X] := ∑ j ∈ range (N + 1), C (Ring.choose p j) * X ^ j

/-- The binomial remainder `R_N(y) = (1+y)^p - P_N(y)`. -/
def gceR (p : ℝ) (N : ℕ) (y : ℝ) : ℝ := (1 + y) ^ p - (gceP p N).eval y

/-- Closed form of `R_N^{(k)}`. -/
def gceRk (p : ℝ) (N k : ℕ) (y : ℝ) : ℝ :=
  (descPochhammer ℝ k).eval p * (1 + y) ^ (p - k) - (derivative^[k] (gceP p N)).eval y

lemma gceRk_hasDerivAt (p : ℝ) (N k : ℕ) {y : ℝ} (hy : -1 < y) :
    HasDerivAt (gceRk p N k) (gceRk p N (k + 1) y) y := by
  have h1 : HasDerivAt (fun y : ℝ => (1 + y) ^ (p - k)) ((p - k) * (1 + y) ^ (p - k - 1)) y := by
    have := ((hasDerivAt_id y).const_add 1).rpow_const (p := p - k) (Or.inl (by simp; linarith))
    simpa using this
  have h2 := (derivative^[k] (gceP p N)).hasDerivAt y
  convert (h1.const_mul ((descPochhammer ℝ k).eval p)).sub h2 using 1
  · funext z; rfl
  simp only [gceRk, Function.iterate_succ_apply', descPochhammer_succ_eval]
  push_cast
  rw [show p - (k + 1 : ℝ) = p - k - 1 by ring]
  ring

lemma iterate_deriv_gceR (p : ℝ) (N k : ℕ) {y : ℝ} (hy : -1 < y) :
    deriv^[k] (gceR p N) y = gceRk p N k y := by
  have key : ∀ k : ℕ, ∀ y : ℝ, -1 < y → deriv^[k] (gceR p N) y = gceRk p N k y := by
    intro k
    induction k with
    | zero => intro y _; simp [gceR, gceRk]
    | succ k ih =>
      intro y hy
      rw [Function.iterate_succ_apply']
      have hev : deriv^[k] (gceR p N) =ᶠ[nhds y] gceRk p N k :=
        Filter.eventually_of_mem (Ioi_mem_nhds hy) fun z hz => ih z hz
      rw [hev.deriv_eq]
      exact (gceRk_hasDerivAt p N k hy).deriv
  exact key k y hy

lemma gceRk_zero {p : ℝ} {N k : ℕ} (hk : k ≤ N) : gceRk p N k 0 = 0 := by
  simp only [gceRk, add_zero, one_rpow, mul_one, descPochhammer_eval_eq_choose]
  rw [← coeff_zero_eq_eval_zero, coeff_iterate_derivative, zero_add, Nat.descFactorial_self]
  simp only [gceP, Polynomial.finsetSum_coeff, coeff_C_mul, coeff_X_pow, nsmul_eq_mul]
  rw [Finset.sum_eq_single k (fun j _ hj => by simp [Ne.symm hj]) (fun h => by simp at h; omega)]
  simp

lemma gceP_natDegree (p : ℝ) (N : ℕ) : (gceP p N).natDegree ≤ N := by
  unfold gceP
  refine (natDegree_sum_le _ _).trans (Finset.sup_le fun j hj => ?_)
  refine (natDegree_C_mul_le _ _).trans ?_
  simp only [natDegree_X_pow]
  simp at hj; omega

lemma gceRk_large {p : ℝ} {N k : ℕ} (hk : N < k) (y : ℝ) :
    gceRk p N k y = (descPochhammer ℝ k).eval p * (1 + y) ^ (p - k) := by
  simp [gceRk, iterate_derivative_eq_zero ((gceP_natDegree p N).trans_lt hk)]

lemma gceRk_large_bound (p : ℝ) {N k : ℕ} (hk : N < k) {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    |gceRk p N k y| ≤ |(descPochhammer ℝ k).eval p| * 2 ^ |p - k| := by
  rw [gceRk_large hk, abs_mul, abs_of_nonneg (rpow_nonneg (by linarith [hy.1]) _)]
  exact mul_le_mul_of_nonneg_left (rpow_le_two_rpow_abs (by linarith [hy.1]) (by linarith [hy.2]))
    (abs_nonneg _)

/-- Downward induction: `|R^{(N+1-m)}(y)| ≤ A y^m` on `[0,1]`. -/
lemma gceRk_small_bound (p : ℝ) (N : ℕ) : ∀ m ≤ N + 1, ∃ A, ∀ y ∈ Icc (0 : ℝ) 1,
    |gceRk p N (N + 1 - m) y| ≤ A * y ^ m := by
  intro m
  induction m with
  | zero =>
    intro _
    refine ⟨|(descPochhammer ℝ (N + 1)).eval p| * 2 ^ |p - (N + 1 : ℕ)|, fun y hy => ?_⟩
    simpa using gceRk_large_bound p (N := N) (k := N + 1) (by omega) hy
  | succ m ih =>
    intro hm
    obtain ⟨A, hA⟩ := ih (by omega)
    refine ⟨max A 0, fun y hy => ?_⟩
    have hk : N + 1 - (m + 1) + 1 = N + 1 - m := by omega
    have hderiv : ∀ x ∈ Icc (0 : ℝ) y, HasDerivWithinAt (gceRk p N (N + 1 - (m + 1)))
        (gceRk p N (N + 1 - m) x) (Icc 0 y) x := fun x hx => by
      have := gceRk_hasDerivAt p N (N + 1 - (m + 1)) (y := x) (by linarith [hx.1])
      rw [hk] at this
      exact this.hasDerivWithinAt
    have hb : ∀ x ∈ Ico (0 : ℝ) y, ‖gceRk p N (N + 1 - m) x‖ ≤ max A 0 * y ^ m := fun x hx => by
      rw [Real.norm_eq_abs]
      refine (hA x ⟨hx.1, by linarith [hx.2, hy.2]⟩).trans ?_
      exact mul_le_mul (le_max_left _ _) (pow_le_pow_left₀ hx.1 hx.2.le m) (pow_nonneg hx.1 _)
        (le_max_right _ _)
    have := norm_image_sub_le_of_norm_deriv_le_segment' hderiv hb y ⟨hy.1, le_rfl⟩
    rw [gceRk_zero (by omega), sub_zero, sub_zero, Real.norm_eq_abs] at this
    calc _ ≤ _ := this
      _ = max A 0 * y ^ (m + 1) := by ring

/-- **Remainder derivative bounds**: `|R_N^{(k)}(y)| ≤ A y^{N+1-k}` for `0 < y ≤ 1`, every `k`. -/
theorem gceR_deriv_bound (p : ℝ) (N k : ℕ) : ∃ A, 0 ≤ A ∧ ∀ y ∈ Ioc (0 : ℝ) 1,
    |deriv^[k] (gceR p N) y| ≤ A * y ^ ((N + 1 : ℝ) - k) := by
  rcases le_or_gt k (N + 1) with hk | hk
  · obtain ⟨A, hA⟩ := gceRk_small_bound p N (N + 1 - k) (by omega)
    refine ⟨max A 0, le_max_right _ _, fun y hy => ?_⟩
    rw [iterate_deriv_gceR p N k (by linarith [hy.1])]
    have h := hA y ⟨hy.1.le, hy.2⟩
    rw [show N + 1 - (N + 1 - k) = k by omega] at h
    have he : ((N + 1 : ℝ) - k) = ((N + 1 - k : ℕ) : ℝ) := by push_cast [hk]; ring
    rw [he, rpow_natCast]
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hy.1.le _))
  · refine ⟨|(descPochhammer ℝ k).eval p| * 2 ^ |p - k|, by positivity, fun y hy => ?_⟩
    rw [iterate_deriv_gceR p N k (by linarith [hy.1])]
    refine (gceRk_large_bound p (by omega) ⟨hy.1.le, hy.2⟩).trans ?_
    refine le_mul_of_one_le_right (by positivity) ?_
    exact one_le_rpow_of_pos_of_le_one_of_nonpos hy.1 hy.2 (by
      have : (N + 1 : ℝ) < k := by exact_mod_cast hk
      linarith)

/-- `(1+y)^p = P_N(y) + R_N(y)`. -/
lemma one_add_rpow_eq_gce (p : ℝ) (N : ℕ) (y : ℝ) :
    (1 + y) ^ p = ∑ j ∈ range (N + 1), Ring.choose p j * y ^ j + gceR p N y := by
  simp [gceR, gceP, Polynomial.eval_finsetSum]

/-- Derivative bounds of `(1+y)^p` on `[0, W]`. -/
lemma one_add_rpow_deriv_bound (p : ℝ) (k : ℕ) {W : ℝ} : ∃ A, 0 ≤ A ∧ ∀ y ∈ Icc (0 : ℝ) W,
    |deriv^[k] (fun y : ℝ => (1 + y) ^ p) y| ≤ A := by
  refine ⟨|(descPochhammer ℝ k).eval p| * max 1 ((1 + W) ^ (p - k)), by positivity, fun y hy => ?_⟩
  rw [iterate_deriv_one_add_rpow, abs_mul, abs_of_nonneg (rpow_nonneg (by linarith [hy.1]) _)]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  rcases le_or_gt (p - k) 0 with h | h
  · exact (rpow_le_one_of_one_le_of_nonpos (by linarith [hy.1]) h).trans (le_max_left _ _)
  · exact (rpow_le_rpow (by linarith [hy.1]) (by linarith [hy.2]) h.le).trans (le_max_right _ _)

end GaussianLean

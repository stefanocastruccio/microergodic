import Mathlib
import GaussianLean.PeriodogramRegression.Algebra

/-!
# `ℓ²` norms over a finite set, and deviations of a Gram matrix

* `abs_sum_mul_le_l2`, `l2_le_l2`, `l2_le_sum_l2`, `l2_const`, `l2_const_mul`, `l2_le_add3`, `sum_le_sqrt_card_mul_l2`:
  Cauchy–Schwarz and monotonicity of `√(∑_{k ∈ K} u_k²)`;
* `relDev K g a m = ‖g_m - a_m‖₂/‖a_m‖₂` and `abs_conjGram_sub_le`: `|Ĝ_{mn} - G_{mn}| ≤ d_m + d_n + d_md_n` for the
  normalized Gram matrices of two families of regressors; `abs_quad_coord_le`.
-/

open Finset Matrix
open scoped Real Topology

namespace GaussianLean

set_option linter.unusedSectionVars false

/-! ### `ℓ²` norms over a finite set -/

section L2

variable {κ : Type*}

/-- Cauchy–Schwarz with absolute values. -/
lemma abs_sum_mul_le_l2 (K : Finset κ) (u v : κ → ℝ) :
    |∑ k ∈ K, u k * v k| ≤ √(∑ k ∈ K, u k ^ 2) * √(∑ k ∈ K, v k ^ 2) := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have h := Real.sum_mul_le_sqrt_mul_sqrt K (fun k => |u k|) (fun k => |v k|)
  simp only [sq_abs] at h
  refine le_trans (le_of_eq ?_) h
  exact sum_congr rfl fun k _ => abs_mul _ _

/-- Monotonicity of the `ℓ²` norm. -/
lemma l2_le_l2 (K : Finset κ) {u v : κ → ℝ} (h : ∀ k ∈ K, |u k| ≤ v k) :
    √(∑ k ∈ K, u k ^ 2) ≤ √(∑ k ∈ K, v k ^ 2) := by
  refine Real.sqrt_le_sqrt (sum_le_sum fun k hk => ?_)
  rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (h k hk) 2

/-- **Minkowski**: if `|u_k| ≤ ∑_i w_i(k)` with `w ≥ 0`, then `‖u‖₂ ≤ ∑_i ‖w_i‖₂`. -/
lemma l2_le_sum_l2 {ι : Type*} (K : Finset κ) (t : Finset ι) {u : κ → ℝ} {w : ι → κ → ℝ}
    (h : ∀ k ∈ K, |u k| ≤ ∑ i ∈ t, w i k) :
    √(∑ k ∈ K, u k ^ 2) ≤ ∑ i ∈ t, √(∑ k ∈ K, w i k ^ 2) := by
  refine (l2_le_l2 K h).trans ?_
  set F : ι → EuclideanSpace ℝ K := fun i => WithLp.toLp 2 (fun k : K => w i k)
  have hn : ∀ g : κ → ℝ, ‖(WithLp.toLp 2 (fun k : K => g k) : EuclideanSpace ℝ K)‖ = √(∑ k ∈ K, g k ^ 2) := by
    intro g
    rw [EuclideanSpace.norm_eq]
    congr 1
    rw [← Finset.sum_coe_sort K]
    exact sum_congr rfl fun k _ => by rw [Real.norm_eq_abs, sq_abs]
  have e : (WithLp.toLp 2 (fun k : K => ∑ i ∈ t, w i k) : EuclideanSpace ℝ K) = ∑ i ∈ t, F i := by
    ext k; simp [F]
  rw [← hn, e]
  refine (norm_sum_le _ _).trans (le_of_eq (sum_congr rfl fun i _ => hn _))

end L2

lemma gramOn_apply' {ι : Type*} {p : ℕ} (K : Finset ι) (a : ι → Fin p → ℝ) (i j : Fin p) :
    gramOn K a i j = ∑ k ∈ K, a k i * a k j := by
  simp [gramOn, Matrix.sum_apply, Matrix.vecMulVec_apply]

lemma normGram_apply' {ι : Type*} {p : ℕ} (K : Finset ι) (a : ι → Fin p → ℝ) (i j : Fin p) :
    normGram K a i j = gramOn K a i j / (√(gramDiag K a i) * √(gramDiag K a j)) := by
  simp only [normGram, invSqrtD, Matrix.mul_diagonal, Matrix.diagonal_mul]
  rw [div_eq_mul_inv, mul_inv]; ring

/-- The entries of `T⁻¹H'T⁻¹`. -/
lemma conjGram_apply {ι : Type*} {p : ℕ} (K : Finset ι) (a a' : ι → Fin p → ℝ) (i j : Fin p) :
    (invSqrtD K a * gramOn K a' * invSqrtD K a) i j =
      (∑ k ∈ K, a' k i * a' k j) / (√(gramDiag K a i) * √(gramDiag K a j)) := by
  simp only [invSqrtD, Matrix.mul_diagonal, Matrix.diagonal_mul]
  rw [show gramOn K a' i j = ∑ k ∈ K, a' k i * a' k j by simp [gramOn, Matrix.sum_apply, Matrix.vecMulVec_apply],
    div_eq_mul_inv, mul_inv]; ring

/-! ### Deterministic bounds -/

section Det

variable {κ : Type*} {p : ℕ}

/-- `d_m = ‖g_m - a_m‖₂/‖a_m‖₂`. -/
noncomputable def relDev (K : Finset κ) (g a : κ → Fin p → ℝ) (m : Fin p) : ℝ :=
  √(∑ k ∈ K, (g k m - a k m) ^ 2) / √(gramDiag K a m)

lemma relDev_nonneg (K : Finset κ) (g a : κ → Fin p → ℝ) (m : Fin p) : 0 ≤ relDev K g a m :=
  div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

lemma l2_le_add_relDev (K : Finset κ) (g a : κ → Fin p → ℝ) (m : Fin p) (hm : 0 < √(gramDiag K a m)) :
    √(∑ k ∈ K, g k m ^ 2) ≤ √(gramDiag K a m) * (1 + relDev K g a m) := by
  have h := l2_le_sum_l2 K (Finset.univ : Finset (Fin 2)) (u := fun k => g k m)
    (w := ![fun k => |a k m|, fun k => |g k m - a k m|]) fun k _ => by
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      calc |g k m| = |a k m + (g k m - a k m)| := by ring_nf
        _ ≤ _ := abs_add_le _ _
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, sq_abs] at h
  refine h.trans (le_of_eq ?_)
  have hm' : √(∑ k ∈ K, a k m ^ 2) ≠ 0 := hm.ne'
  simp only [relDev, gramDiag]
  field_simp

/-- **The random Gram matrix**: `|Ĝ_{mn} - G_{mn}| ≤ d_m + d_n + d_md_n`. -/
lemma abs_conjGram_sub_le (K : Finset κ) (g a : κ → Fin p → ℝ) (m n : Fin p) (hm : 0 < √(gramDiag K a m))
    (hn : 0 < √(gramDiag K a n)) :
    |(invSqrtD K a * gramOn K g * invSqrtD K a) m n - normGram K a m n| ≤
      relDev K g a m + relDev K g a n + relDev K g a m * relDev K g a n := by
  rw [conjGram_apply, normGram_apply', gramOn_apply', ← sub_div, abs_div, abs_of_pos (mul_pos hm hn),
    div_le_iff₀ (mul_pos hm hn)]
  set Tm := √(gramDiag K a m)
  set Tn := √(gramDiag K a n)
  set lm := √(∑ k ∈ K, (g k m - a k m) ^ 2)
  set ln := √(∑ k ∈ K, (g k n - a k n) ^ 2)
  have hTm : Tm = √(∑ k ∈ K, a k m ^ 2) := rfl
  have hTn : Tn = √(∑ k ∈ K, a k n ^ 2) := rfl
  have e : ∑ k ∈ K, g k m * g k n - ∑ k ∈ K, a k m * a k n =
      ∑ k ∈ K, (g k m - a k m) * a k n + ∑ k ∈ K, a k m * (g k n - a k n) +
        ∑ k ∈ K, (g k m - a k m) * (g k n - a k n) := by
    rw [← sum_sub_distrib, ← sum_add_distrib, ← sum_add_distrib]; exact sum_congr rfl fun k _ => by ring
  rw [e]
  have h1 : |∑ k ∈ K, (g k m - a k m) * a k n| ≤ lm * Tn := by rw [hTn]; exact abs_sum_mul_le_l2 K _ _
  have h2 : |∑ k ∈ K, a k m * (g k n - a k n)| ≤ Tm * ln := by rw [hTm]; exact abs_sum_mul_le_l2 K _ _
  have h3 : |∑ k ∈ K, (g k m - a k m) * (g k n - a k n)| ≤ lm * ln := abs_sum_mul_le_l2 K _ _
  have e2 : (relDev K g a m + relDev K g a n + relDev K g a m * relDev K g a n) * (Tm * Tn) =
      lm * Tn + Tm * ln + lm * ln := by
    rw [show relDev K g a m = lm / Tm from rfl, show relDev K g a n = ln / Tn from rfl]
    have := hm.ne'; have := hn.ne'
    field_simp
  rw [e2]
  exact (abs_add_three _ _ _).trans (by linarith)

/-- **The quadratic remainder**: `|(T⁻¹∑_k q_kg(k))_m| ≤ ‖q‖₂(1 + d_m)`. -/
lemma abs_quad_coord_le (K : Finset κ) (g a : κ → Fin p → ℝ) (q : κ → ℝ) (m : Fin p)
    (hm : 0 < √(gramDiag K a m)) :
    |(invSqrtD K a *ᵥ ∑ k ∈ K, q k • g k) m| ≤ √(∑ k ∈ K, q k ^ 2) * (1 + relDev K g a m) := by
  simp only [invSqrtD, mulVec_diagonal, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [abs_mul, abs_of_pos (inv_pos.2 hm), inv_mul_le_iff₀ hm]
  calc |∑ k ∈ K, q k * g k m| ≤ √(∑ k ∈ K, q k ^ 2) * √(∑ k ∈ K, g k m ^ 2) := abs_sum_mul_le_l2 K _ _
    _ ≤ √(∑ k ∈ K, q k ^ 2) * (√(gramDiag K a m) * (1 + relDev K g a m)) :=
        mul_le_mul_of_nonneg_left (l2_le_add_relDev K g a m hm) (Real.sqrt_nonneg _)
    _ = _ := by ring

lemma l2_const (K : Finset κ) (c : ℝ) : √(∑ _k ∈ K, c ^ 2) = |c| * √(K.card : ℝ) := by
  rw [sum_const, nsmul_eq_mul, Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq_eq_abs, mul_comm]

lemma l2_const_mul (K : Finset κ) (c : ℝ) (v : κ → ℝ) :
    √(∑ k ∈ K, (c * v k) ^ 2) = |c| * √(∑ k ∈ K, v k ^ 2) := by
  simp_rw [mul_pow]
  rw [← mul_sum, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]

/-- Minkowski with three terms. -/
lemma l2_le_add3 (K : Finset κ) {u a b c : κ → ℝ} (h : ∀ k ∈ K, |u k| ≤ a k + b k + c k) :
    √(∑ k ∈ K, u k ^ 2) ≤ √(∑ k ∈ K, a k ^ 2) + √(∑ k ∈ K, b k ^ 2) + √(∑ k ∈ K, c k ^ 2) := by
  have h' := l2_le_sum_l2 K (Finset.univ : Finset (Fin 3)) (u := u) (w := fun i => ![a, b, c] i)
    fun k hk => by simpa [Fin.sum_univ_three] using h k hk
  simpa [Fin.sum_univ_three] using h'

end Det

/-- `∑_k v_k ≤ √#K ‖v‖₂`. -/
lemma sum_le_sqrt_card_mul_l2 {κ : Type*} (K : Finset κ) (v : κ → ℝ) :
    ∑ k ∈ K, v k ≤ √(K.card : ℝ) * √(∑ k ∈ K, v k ^ 2) := by
  have h := Real.sum_mul_le_sqrt_mul_sqrt K (fun _ => (1 : ℝ)) v
  simpa using h

end GaussianLean

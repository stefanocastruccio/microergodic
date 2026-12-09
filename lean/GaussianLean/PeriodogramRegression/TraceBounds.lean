import Mathlib

/-!
# Trace identities and a Schur-type bound for `tr((MS)⁴)` (paper: proof of `thm:clt`, Step 3; `thm:grid`)

Finite-dimensional matrix facts used to verify the fourth-cumulant condition of the quadratic-form CLT
(`tendstoInDistribution_quadForm_trace`) for the periodogram regression:

* `trace_pow_mul_comm`: `tr((AB)ᵏ) = tr((BA)ᵏ)` for rectangular `A, B` (so the nonzero spectrum of
  `S^{1/2} M S^{1/2}` with `M = W diag(m) Wᵀ` is that of `diag(m) WᵀSW`, as in the paper's Step 3);
* `trace_pow_four_eq_sum`, `trace_sq_eq_sum`: entrywise expansions;
* `abs_sum_four_le`: if `|R_{ab}| = |R_{ba}|`, every row sum `∑_b |R_{ab}| ≤ ρ` (the Schur test) and
  `|d_a| ≤ δ`, then `|tr((diag(d) R)⁴)| ≤ δ² ρ⁴ ∑_a d_a²`;
* `abs_trace_pow_four_diag_le`: the same for `diag(m) Γ` with `Γ_{ab} = s_a R_{ab} s_b` (normalization of a
  covariance by standard deviations), with `d_a = m_a s_a²`.

The last bound replaces the paper's operator-norm argument
`max|τᵢ| ≤ ‖V^{1/2}MV^{1/2}‖ ‖V^{-1/2}SV^{-1/2}‖` (Schur test) by an entrywise one, which gives
`tr((MS)⁴) → 0` directly from `max_k |d_k| → 0`, `∑_k d_k² = O(1)` and bounded normalized row sums.
-/

open Matrix Finset

namespace GaussianLean

section Cyclic

variable {R : Type*} [CommRing R] {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- `(AB)^(k+1) = A (BA)^k B`. -/
lemma mul_pow_succ_eq (A : Matrix m n R) (B : Matrix n m R) (k : ℕ) :
    (A * B) ^ (k + 1) = A * (B * A) ^ k * B := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih, pow_succ]
    simp only [Matrix.mul_assoc]

/-- **Cyclicity**: `tr((AB)ᵏ) = tr((BA)ᵏ)` for rectangular `A`, `B` and `k ≥ 1`. -/
theorem trace_pow_mul_comm (A : Matrix m n R) (B : Matrix n m R) {k : ℕ} (hk : k ≠ 0) :
    ((A * B) ^ k).trace = ((B * A) ^ k).trace := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  rw [mul_pow_succ_eq, trace_mul_comm, ← Matrix.mul_assoc, pow_succ', Matrix.mul_assoc]

end Cyclic

section Expansion

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem trace_sq_eq_sum (A : Matrix ι ι ℝ) :
    (A ^ 2).trace = ∑ a, ∑ b, A a b * A b a := by
  rw [sq, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply]

theorem trace_pow_four_eq_sum (A : Matrix ι ι ℝ) :
    (A ^ 4).trace = ∑ a, ∑ b, ∑ c, ∑ e, A a b * A b c * A c e * A e a := by
  have h : A ^ 4 = A * A * A * A := by
    simp [pow_succ, Matrix.mul_assoc]
  rw [h, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  conv_lhs => arg 2; ext c; rw [Finset.sum_comm]
  rw [Finset.sum_comm]

end Expansion

section Bound

variable {ι : Type*} [Fintype ι]

/-- **Entrywise Schur-type bound.** If `|R_{ab}| = |R_{ba}|`, `∑_b |R_{ab}| ≤ ρ` for every `a` and
`|d_a| ≤ δ`, then `|∑_{a,b,c,e} d_a R_{ab} d_b R_{bc} d_c R_{ce} d_e R_{ea}| ≤ δ² ρ⁴ ∑_a d_a²`. -/
theorem abs_sum_four_le (R : Matrix ι ι ℝ) (d : ι → ℝ) {ρ δ : ℝ}
    (hR : ∀ a b, |R a b| = |R b a|) (hρ : ∀ a, ∑ b, |R a b| ≤ ρ) (hδ : ∀ a, |d a| ≤ δ) :
    |∑ a, ∑ b, ∑ c, ∑ e, d a * R a b * d b * R b c * d c * R c e * d e * R e a|
      ≤ δ ^ 2 * ρ ^ 4 * ∑ a, d a ^ 2 := by
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨a₀⟩⟩
  · simp
  have hρ0 : 0 ≤ ρ := le_trans (sum_nonneg fun b _ => abs_nonneg _) (hρ a₀)
  have hδ0 : 0 ≤ δ := le_trans (abs_nonneg _) (hδ a₀)
  have hentry : ∀ a b, |R a b| ≤ ρ := fun a b =>
    le_trans (single_le_sum (f := fun b => |R a b|) (fun _ _ => abs_nonneg _) (mem_univ b)) (hρ a)
  have hcol : ∀ a, ∑ b, |R b a| ≤ ρ := fun a => by simpa [hR] using hρ a
  have hin : ∀ a b, ∑ c, ∑ e, |d c| * |R b c| * |d e| * |R c e| * |R e a| ≤ δ ^ 2 * ρ ^ 3 := by
    intro a b
    calc ∑ c, ∑ e, |d c| * |R b c| * |d e| * |R c e| * |R e a|
        ≤ ∑ c, ∑ e, δ * |R b c| * δ * ρ * |R e a| := by
          gcongr with c _ e _
          · exact hδ c
          · exact hδ e
          · exact hentry c e
      _ = δ ^ 2 * ρ * ((∑ c, |R b c|) * ∑ e, |R e a|) := by
          rw [sum_mul_sum, mul_sum]
          refine sum_congr rfl fun c _ => ?_
          rw [mul_sum]
          refine sum_congr rfl fun e _ => ?_
          ring
      _ ≤ δ ^ 2 * ρ * (ρ * ρ) := by
          have := mul_le_mul (hρ b) (hcol a) (sum_nonneg fun _ _ => abs_nonneg _) hρ0
          exact mul_le_mul_of_nonneg_left this (by positivity)
      _ = δ ^ 2 * ρ ^ 3 := by ring
  have hout : ∑ a, ∑ b, |d a| * |d b| * |R a b| ≤ ρ * ∑ a, d a ^ 2 := by
    have h1 : ∀ a b, |d a| * |d b| * |R a b| ≤ (d a ^ 2 / 2) * |R a b| + (d b ^ 2 / 2) * |R a b| := by
      intro a b
      have : |d a| * |d b| ≤ d a ^ 2 / 2 + d b ^ 2 / 2 := by
        nlinarith [sq_nonneg (|d a| - |d b|), sq_abs (d a), sq_abs (d b)]
      nlinarith [abs_nonneg (R a b)]
    calc ∑ a, ∑ b, |d a| * |d b| * |R a b|
        ≤ ∑ a, ∑ b, ((d a ^ 2 / 2) * |R a b| + (d b ^ 2 / 2) * |R a b|) := by
          gcongr with a _ b _; exact h1 a b
      _ = ∑ a, d a ^ 2 / 2 * ∑ b, |R a b| + ∑ b, d b ^ 2 / 2 * ∑ a, |R a b| := by
          simp only [sum_add_distrib, mul_sum]
          congr 1
          exact sum_comm
      _ ≤ ∑ a, d a ^ 2 / 2 * ρ + ∑ b, d b ^ 2 / 2 * ρ := by
          gcongr with a _ b _
          · exact hρ a
          · exact hcol b
      _ = ρ * ∑ a, d a ^ 2 := by
          rw [← sum_add_distrib, mul_sum]
          refine sum_congr rfl fun a _ => ?_
          ring
  calc |∑ a, ∑ b, ∑ c, ∑ e, d a * R a b * d b * R b c * d c * R c e * d e * R e a|
      ≤ ∑ a, ∑ b, ∑ c, ∑ e, |d a * R a b * d b * R b c * d c * R c e * d e * R e a| := by
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a _ => ?_)
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun b _ => ?_)
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun c _ => ?_)
        exact abs_sum_le_sum_abs _ _
    _ = ∑ a, ∑ b, |d a| * |d b| * |R a b| *
          ∑ c, ∑ e, |d c| * |R b c| * |d e| * |R c e| * |R e a| := by
        refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
        rw [mul_sum]
        refine sum_congr rfl fun c _ => ?_
        rw [mul_sum]
        refine sum_congr rfl fun e _ => ?_
        simp only [abs_mul]; ring
    _ ≤ ∑ a, ∑ b, |d a| * |d b| * |R a b| * (δ ^ 2 * ρ ^ 3) := by
        gcongr with a _ b _
        exact hin a b
    _ = δ ^ 2 * ρ ^ 3 * ∑ a, ∑ b, |d a| * |d b| * |R a b| := by
        rw [mul_sum]; refine sum_congr rfl fun a _ => ?_
        rw [mul_sum]; refine sum_congr rfl fun b _ => ?_
        ring
    _ ≤ δ ^ 2 * ρ ^ 3 * (ρ * ∑ a, d a ^ 2) := by gcongr
    _ = δ ^ 2 * ρ ^ 4 * ∑ a, d a ^ 2 := by ring

variable [DecidableEq ι]

/-- **Fourth-power trace of a weighted normalized covariance.** If `Γ_{ab} = s_a R_{ab} s_b`, `|R_{ab}| = |R_{ba}|`,
`∑_b |R_{ab}| ≤ ρ` and `|m_a s_a²| ≤ δ`, then `|tr((diag(m) Γ)⁴)| ≤ δ² ρ⁴ ∑_a (m_a s_a²)²`. -/
theorem abs_trace_pow_four_diag_le (Γ R : Matrix ι ι ℝ) (m s : ι → ℝ) {ρ δ : ℝ}
    (hΓ : ∀ a b, Γ a b = s a * R a b * s b)
    (hR : ∀ a b, |R a b| = |R b a|) (hρ : ∀ a, ∑ b, |R a b| ≤ ρ)
    (hδ : ∀ a, |m a * s a ^ 2| ≤ δ) :
    |((diagonal m * Γ) ^ 4).trace| ≤ δ ^ 2 * ρ ^ 4 * ∑ a, (m a * s a ^ 2) ^ 2 := by
  have h := abs_sum_four_le R (fun a => m a * s a ^ 2) hR hρ hδ
  rw [trace_pow_four_eq_sum]
  convert h using 2
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun c _ =>
    sum_congr rfl fun e _ => ?_
  simp only [diagonal_mul, hΓ]
  ring

end Bound

end GaussianLean

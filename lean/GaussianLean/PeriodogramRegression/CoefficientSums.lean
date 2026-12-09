import Mathlib
import GaussianLean.PeriodogramRegression.Coefficients

/-!
# Weighted sums of squared coefficients: variance and fourth-power trace
(paper: proof of `thm:clt`, Steps 2–3, applied in `thm:grid`)

For coefficients `X_k = ∑_t w_k(t) ξ_t`, `k ∈ κ` (finite), and weights `m_k`, the statistic `∑_k m_k |X_k|²` is the
quadratic form of `M = ∑_k m_k Q_{w_k}` (`quadSum`). We factor `M = W diag(m) Wᵀ`, where the columns of
`W ∈ ℝ^{n × (κ × 2)}` are `Re w_k` and `Im w_k` (`coefW`). Then `Γ = WᵀSW` is the covariance matrix of the real vector
`(Re X_k, Im X_k)_k` (the paper's `S` in Step 3), and by cyclicity `tr((MS)ᵖ) = tr((diag(m)Γ)ᵖ)`.

* `two_trace_quadSum`: `2 tr(MSMS) = ∑_{k,ℓ} m_k m_ℓ (|Σ_{kℓ}|² + |Π_{kℓ}|²)`;
* `abs_trace_quadSum_pow_four_le`: `|tr((MS)⁴)| ≤ 2 δ² ρ⁴ ∑_k (m_k v_k)²` when `v_k = Σ_{kk} > 0`,
  `∑_ℓ (|Σ_{kℓ}| + |Π_{kℓ}|)/√(v_k v_ℓ) ≤ ρ` and `|m_k v_k| ≤ δ`.
-/

open Matrix Finset

namespace GaussianLean

variable {n : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- `M = ∑_k m_k Q_{w_k}`, the matrix of the quadratic form `∑_k m_k |X_k|²`. -/
def quadSum (w : κ → Fin n → ℂ) (m : κ → ℝ) : Matrix (Fin n) (Fin n) ℝ := ∑ k, m k • coefQ (w k)

/-- The matrix with columns `Re w_k`, `Im w_k`. -/
def coefW (w : κ → Fin n → ℂ) : Matrix (Fin n) (κ × Fin 2) ℝ :=
  Matrix.of fun t kb => ![(w kb.1 t).re, (w kb.1 t).im] kb.2

/-- The weights `m` repeated over the real and imaginary parts. -/
def liftW (m : κ → ℝ) : κ × Fin 2 → ℝ := fun kb => m kb.1

omit [DecidableEq κ] in
lemma quadSum_transpose (w : κ → Fin n → ℂ) (m : κ → ℝ) : (quadSum w m)ᵀ = quadSum w m := by
  simp [quadSum, transpose_sum, coefQ_transpose]

omit [DecidableEq κ] in
lemma quadForm_quadSum (w : κ → Fin n → ℂ) (m : κ → ℝ) (x : Fin n → ℝ) :
    x ⬝ᵥ (quadSum w m *ᵥ x) = ∑ k, m k * Complex.normSq (coefVal (w k) x) := by
  simp only [quadSum, sum_mulVec, smul_mulVec, dotProduct_sum, dotProduct_smul, smul_eq_mul,
    normSq_coefVal]

lemma quadSum_eq (w : κ → Fin n → ℂ) (m : κ → ℝ) :
    quadSum w m = coefW w * diagonal (liftW m) * (coefW w)ᵀ := by
  ext t u
  simp only [quadSum, coefQ, Matrix.sum_apply, Matrix.smul_apply, Matrix.add_apply, vecMulVec_apply,
    reV, imV, smul_eq_mul, Matrix.mul_apply, diagonal_apply, transpose_apply, coefW, Matrix.of_apply,
    liftW, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Fintype.sum_prod_type,
    Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  refine sum_congr rfl fun k _ => ?_
  ring

/-- `Γ = WᵀSW`, the covariance of `(Re X_k, Im X_k)_k`. -/
def coefGamma (S : Matrix (Fin n) (Fin n) ℝ) (w : κ → Fin n → ℂ) : Matrix (κ × Fin 2) (κ × Fin 2) ℝ :=
  (coefW w)ᵀ * S * coefW w

omit [DecidableEq κ] in
lemma coefGamma_apply (S : Matrix (Fin n) (Fin n) ℝ) (w : κ → Fin n → ℂ) (a b : κ × Fin 2) :
    coefGamma S w a b = bil S (fun t => coefW w t a) (fun t => coefW w t b) := by
  simp only [coefGamma, Matrix.mul_apply, transpose_apply, bil, Finset.sum_mul]
  rw [Finset.sum_comm]

omit [DecidableEq κ] in
lemma coefGamma_symm {S : Matrix (Fin n) (Fin n) ℝ} (hS : Sᵀ = S) (w : κ → Fin n → ℂ) (a b : κ × Fin 2) :
    coefGamma S w b a = coefGamma S w a b := by
  rw [coefGamma_apply, coefGamma_apply, bil_comm hS]

omit [Fintype κ] [DecidableEq κ] in
lemma coefW_col0 (w : κ → Fin n → ℂ) (k : κ) : (fun t => coefW w t (k, 0)) = reV (w k) := rfl
omit [Fintype κ] [DecidableEq κ] in
lemma coefW_col1 (w : κ → Fin n → ℂ) (k : κ) : (fun t => coefW w t (k, 1)) = imV (w k) := rfl

omit [DecidableEq κ] in
/-- The `2 × 2` block of `Γ` at `(k, ℓ)` has squared Frobenius norm `(|Σ_{kℓ}|² + |Π_{kℓ}|²)/2`. -/
lemma sum_coefGamma_sq {S : Matrix (Fin n) (Fin n) ℝ} (_hS : Sᵀ = S) (w : κ → Fin n → ℂ) (k l : κ) :
    ∑ b : Fin 2, ∑ b' : Fin 2, coefGamma S w (k, b) (l, b') ^ 2 =
      (‖coefCov S (w k) (w l)‖ ^ 2 + ‖coefPCov S (w k) (w l)‖ ^ 2) / 2 := by
  simp only [Fin.sum_univ_two, coefGamma_apply, coefW_col0, coefW_col1, Complex.sq_norm,
    Complex.normSq_apply, coefCov_re, coefCov_im, coefPCov_re, coefPCov_im]
  ring

omit [DecidableEq κ] in
/-- Each entry of the `2 × 2` block is at most `(|Σ_{kℓ}| + |Π_{kℓ}|)/2`. -/
lemma abs_coefGamma_le (S : Matrix (Fin n) (Fin n) ℝ) (w : κ → Fin n → ℂ) (k l : κ) (b b' : Fin 2) :
    |coefGamma S w (k, b) (l, b')| ≤ (‖coefCov S (w k) (w l)‖ + ‖coefPCov S (w k) (w l)‖) / 2 := by
  set C := coefCov S (w k) (w l)
  set P := coefPCov S (w k) (w l)
  have h1 := Complex.abs_re_le_norm C
  have h2 := Complex.abs_im_le_norm C
  have h3 := Complex.abs_re_le_norm P
  have h4 := Complex.abs_im_le_norm P
  have hCr : C.re = _ := coefCov_re S (w k) (w l)
  have hCi : C.im = _ := coefCov_im S (w k) (w l)
  have hPr : P.re = _ := coefPCov_re S (w k) (w l)
  have hPi : P.im = _ := coefPCov_im S (w k) (w l)
  rw [coefGamma_apply]
  fin_cases b <;> fin_cases b' <;> simp only [Fin.zero_eta, Fin.mk_one, coefW_col0, coefW_col1]
  · have : bil S (reV (w k)) (reV (w l)) = (C.re + P.re) / 2 := by rw [hCr, hPr]; ring
    rw [this, abs_le]; constructor <;> linarith [abs_le.mp h1, abs_le.mp h3]
  · have : bil S (reV (w k)) (imV (w l)) = (P.im - C.im) / 2 := by rw [hCi, hPi]; ring
    rw [this, abs_le]; constructor <;> linarith [abs_le.mp h2, abs_le.mp h4]
  · have : bil S (imV (w k)) (reV (w l)) = (C.im + P.im) / 2 := by rw [hCi, hPi]; ring
    rw [this, abs_le]; constructor <;> linarith [abs_le.mp h2, abs_le.mp h4]
  · have : bil S (imV (w k)) (imV (w l)) = (C.re - P.re) / 2 := by rw [hCr, hPr]; ring
    rw [this, abs_le]; constructor <;> linarith [abs_le.mp h1, abs_le.mp h3]

lemma trace_quadSum_pow (S : Matrix (Fin n) (Fin n) ℝ) (w : κ → Fin n → ℂ) (m : κ → ℝ) {p : ℕ}
    (hp : p ≠ 0) :
    ((quadSum w m * S) ^ p).trace = ((diagonal (liftW m) * coefGamma S w) ^ p).trace := by
  rw [quadSum_eq, show coefW w * diagonal (liftW m) * (coefW w)ᵀ * S =
      coefW w * (diagonal (liftW m) * (coefW w)ᵀ * S) by simp only [Matrix.mul_assoc],
    trace_pow_mul_comm _ _ hp, coefGamma]
  simp only [Matrix.mul_assoc]

/-- **Variance of `∑_k m_k |X_k|²`** (Isserlis): `2 tr(MSMS) = ∑_{k,ℓ} m_k m_ℓ (|Σ_{kℓ}|² + |Π_{kℓ}|²)`. -/
theorem two_trace_quadSum {S : Matrix (Fin n) (Fin n) ℝ} (hS : Sᵀ = S) (w : κ → Fin n → ℂ)
    (m : κ → ℝ) :
    2 * (quadSum w m * S * quadSum w m * S).trace =
      ∑ k, ∑ l, m k * m l * (‖coefCov S (w k) (w l)‖ ^ 2 + ‖coefPCov S (w k) (w l)‖ ^ 2) := by
  have h2 : quadSum w m * S * quadSum w m * S = (quadSum w m * S) ^ 2 := by
    rw [sq, Matrix.mul_assoc (quadSum w m * S)]
  rw [h2, trace_quadSum_pow S w m two_ne_zero, trace_sq_eq_sum]
  simp only [diagonal_mul, coefGamma_symm hS w]
  simp only [Fintype.sum_prod_type, Finset.mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [Finset.sum_comm]
  refine sum_congr rfl fun l _ => ?_
  have hG := sum_coefGamma_sq hS w k l
  rw [show ‖coefCov S (w k) (w l)‖ ^ 2 + ‖coefPCov S (w k) (w l)‖ ^ 2 =
      2 * ∑ b : Fin 2, ∑ b' : Fin 2, coefGamma S w (k, b) (l, b') ^ 2 by rw [hG]; ring,
    Finset.mul_sum, Finset.mul_sum]
  refine sum_congr rfl fun b _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine sum_congr rfl fun b' _ => ?_
  simp only [liftW]
  ring

/-- **Fourth-power trace bound** (Step 3): with `v_k = Re Σ_{kk} > 0`, normalized row sums
`∑_ℓ (|Σ_{kℓ}| + |Π_{kℓ}|)/√(v_k v_ℓ) ≤ ρ` and `|m_k v_k| ≤ δ`,
`|tr((MS)⁴)| ≤ 2 δ² ρ⁴ ∑_k (m_k v_k)²`. -/
theorem abs_trace_quadSum_pow_four_le {S : Matrix (Fin n) (Fin n) ℝ} (hS : Sᵀ = S)
    (w : κ → Fin n → ℂ) (m : κ → ℝ) (hv : ∀ k, 0 < (coefCov S (w k) (w k)).re) {ρ δ : ℝ}
    (hρ : ∀ k, ∑ l, (‖coefCov S (w k) (w l)‖ + ‖coefPCov S (w k) (w l)‖) /
      Real.sqrt ((coefCov S (w k) (w k)).re * (coefCov S (w l) (w l)).re) ≤ ρ)
    (hδ : ∀ k, |m k * (coefCov S (w k) (w k)).re| ≤ δ) :
    |((quadSum w m * S) ^ 4).trace| ≤
      2 * δ ^ 2 * ρ ^ 4 * ∑ k, (m k * (coefCov S (w k) (w k)).re) ^ 2 := by
  set v : κ → ℝ := fun k => (coefCov S (w k) (w k)).re with hvdef
  set s : κ × Fin 2 → ℝ := fun a => Real.sqrt (v a.1) with hsdef
  have hs : ∀ a, 0 < s a := fun a => Real.sqrt_pos.mpr (hv a.1)
  have hss : ∀ a, s a ^ 2 = v a.1 := fun a => Real.sq_sqrt (hv a.1).le
  set Γ := coefGamma S w
  set R : Matrix (κ × Fin 2) (κ × Fin 2) ℝ := fun a b => Γ a b / (s a * s b)
  have hΓ : ∀ a b, Γ a b = s a * R a b * s b := by
    intro a b
    simp only [R]
    field_simp [(hs a).ne', (hs b).ne']
  have hR : ∀ a b, |R a b| = |R b a| := by
    intro a b
    simp only [R, Γ, coefGamma_symm hS w a b, mul_comm (s a)]
  have hρ' : ∀ a, ∑ b, |R a b| ≤ ρ := by
    intro a
    have hrow : ∀ l : κ, ∑ b' : Fin 2, |R a (l, b')| ≤
        (‖coefCov S (w a.1) (w l)‖ + ‖coefPCov S (w a.1) (w l)‖) / Real.sqrt (v a.1 * v l) := by
      intro l
      rw [Real.sqrt_mul (hv a.1).le, Fin.sum_univ_two]
      have hpos : 0 < s a * s (l, 0) := mul_pos (hs a) (hs _)
      have e0 : |R a (l, 0)| ≤ (‖coefCov S (w a.1) (w l)‖ + ‖coefPCov S (w a.1) (w l)‖) / 2 /
          (Real.sqrt (v a.1) * Real.sqrt (v l)) := by
        simp only [R, abs_div, abs_of_pos hpos]
        exact div_le_div_of_nonneg_right (abs_coefGamma_le S w a.1 l a.2 0) hpos.le
      have e1 : |R a (l, 1)| ≤ (‖coefCov S (w a.1) (w l)‖ + ‖coefPCov S (w a.1) (w l)‖) / 2 /
          (Real.sqrt (v a.1) * Real.sqrt (v l)) := by
        have hpos' : 0 < s a * s (l, 1) := mul_pos (hs a) (hs _)
        simp only [R, abs_div, abs_of_pos hpos']
        exact div_le_div_of_nonneg_right (abs_coefGamma_le S w a.1 l a.2 1) hpos'.le
      calc |R a (l, 0)| + |R a (l, 1)| ≤ _ := add_le_add e0 e1
        _ = _ := by ring
    calc ∑ b, |R a b| = ∑ l, ∑ b' : Fin 2, |R a (l, b')| := Fintype.sum_prod_type _
      _ ≤ ∑ l, (‖coefCov S (w a.1) (w l)‖ + ‖coefPCov S (w a.1) (w l)‖) / Real.sqrt (v a.1 * v l) :=
        sum_le_sum fun l _ => hrow l
      _ ≤ ρ := hρ a.1
  have hδ' : ∀ a, |liftW m a * s a ^ 2| ≤ δ := by
    intro a; simp only [hss]; exact hδ a.1
  have h := abs_trace_pow_four_diag_le Γ R (liftW m) s hΓ hR hρ' hδ'
  rw [trace_quadSum_pow S w m (by norm_num)]
  refine h.trans (le_of_eq ?_)
  simp only [hss, Fintype.sum_prod_type, Fin.sum_univ_two, Finset.mul_sum, liftW, v]
  refine sum_congr rfl fun k _ => ?_
  ring

end GaussianLean

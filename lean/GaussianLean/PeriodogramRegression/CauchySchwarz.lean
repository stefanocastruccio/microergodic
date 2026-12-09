import Mathlib
import GaussianLean.PeriodogramRegression.Normality

/-!
# Cauchy–Schwarz bounds for the normalized (pseudo-)covariances
(paper: proof of `thm:clt`, Step 2, "`sup_k ∑_ℓ (|r_{kℓ}|² + |p_{kℓ}|²) ≤ C` (Lemma `lem:loc`)")

For a positive semidefinite `S`:
* `bil_sq_le`: `(aᵀSb)² ≤ (aᵀSa)(bᵀSb)`;
* `norm_coefCov_le`, `norm_coefPCov_le`: `|Σ_{kℓ}|, |Π_{kℓ}| ≤ 4 √(v_k v_ℓ)`, i.e. `|r_{kℓ}|, |p_{kℓ}| ≤ 4`;
* `sqRowSum_le_rowSum`: hence `∑_ℓ (|r_{kℓ}|² + |p_{kℓ}|²) ≤ 4 ∑_ℓ (|r_{kℓ}| + |p_{kℓ}|)`, so the squared row-sum
  bound used in Step 2 follows from the row-sum bound of the Schur test.
-/

open Matrix Finset

namespace GaussianLean

variable {n : ℕ} {ι : Type*}

lemma bil_eq_dotProduct_mulVec (S : Matrix (Fin n) (Fin n) ℝ) (a b : Fin n → ℝ) :
    bil S a b = a ⬝ᵥ (S *ᵥ b) := by
  rw [bil_eq_vecMul, dotProduct_mulVec]

lemma bil_self_nonneg {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef) (a : Fin n → ℝ) : 0 ≤ bil S a a := by
  rw [bil_eq_dotProduct_mulVec]
  simpa using hS.dotProduct_mulVec_nonneg a

/-- **Cauchy–Schwarz** for a positive semidefinite bilinear form. -/
theorem bil_sq_le {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef) (a b : Fin n → ℝ) :
    bil S a b ^ 2 ≤ bil S a a * bil S b b := by
  have hSt : Sᵀ = S := by simpa [conjTranspose_eq_transpose_of_trivial] using hS.isHermitian.eq
  have h : ∀ x : ℝ, 0 ≤ bil S b b * (x * x) + (2 * bil S a b) * x + bil S a a := by
    intro x
    have h0 := bil_self_nonneg hS (a + x • b)
    have e : bil S (a + x • b) (a + x • b) = bil S b b * (x * x) + (2 * bil S a b) * x + bil S a a := by
      have hba := bil_comm hSt a b
      simp only [bil_eq_dotProduct_mulVec] at hba ⊢
      simp only [mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct,
        dotProduct_smul, smul_eq_mul]
      rw [hba]; ring
    linarith
  have := discrim_le_zero h
  rw [discrim] at this
  nlinarith

lemma abs_bil_le {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef) (a b : Fin n → ℝ) :
    |bil S a b| ≤ Real.sqrt (bil S a a * bil S b b) := by
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (bil_sq_le hS a b)

lemma abs_bil_le_coefVar {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef) (w : ι → Fin n → ℂ) (k l : ι)
    {a b : Fin n → ℝ} (ha : a = reV (w k) ∨ a = imV (w k)) (hb : b = reV (w l) ∨ b = imV (w l)) :
    |bil S a b| ≤ Real.sqrt (coefVar S w k * coefVar S w l) := by
  refine (abs_bil_le hS a b).trans (Real.sqrt_le_sqrt ?_)
  have hk : bil S a a ≤ coefVar S w k := by
    rw [coefVar, coefCov_re]
    rcases ha with rfl | rfl
    · linarith [bil_self_nonneg hS (imV (w k))]
    · linarith [bil_self_nonneg hS (reV (w k))]
  have hl : bil S b b ≤ coefVar S w l := by
    rw [coefVar, coefCov_re]
    rcases hb with rfl | rfl
    · linarith [bil_self_nonneg hS (imV (w l))]
    · linarith [bil_self_nonneg hS (reV (w l))]
  exact mul_le_mul hk hl (bil_self_nonneg hS b) (coefVar_nonneg hS w k)

/-- `|Σ_{kℓ}| ≤ 4 √(v_k v_ℓ)`. -/
theorem norm_coefCov_le {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef) (w : ι → Fin n → ℂ) (k l : ι) :
    ‖coefCov S (w k) (w l)‖ ≤ 4 * Real.sqrt (coefVar S w k * coefVar S w l) := by
  have h := Complex.norm_le_abs_re_add_abs_im (coefCov S (w k) (w l))
  rw [coefCov_re, coefCov_im] at h
  have h1 := abs_bil_le_coefVar hS w k l (Or.inl rfl) (Or.inl rfl)
  have h2 := abs_bil_le_coefVar hS w k l (Or.inr rfl) (Or.inr rfl)
  have h3 := abs_bil_le_coefVar hS w k l (Or.inr rfl) (Or.inl rfl)
  have h4 := abs_bil_le_coefVar hS w k l (Or.inl rfl) (Or.inr rfl)
  linarith [abs_add_le (bil S (reV (w k)) (reV (w l))) (bil S (imV (w k)) (imV (w l))),
    abs_sub (bil S (imV (w k)) (reV (w l))) (bil S (reV (w k)) (imV (w l)))]

/-- `|Π_{kℓ}| ≤ 4 √(v_k v_ℓ)`. -/
theorem norm_coefPCov_le {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef) (w : ι → Fin n → ℂ) (k l : ι) :
    ‖coefPCov S (w k) (w l)‖ ≤ 4 * Real.sqrt (coefVar S w k * coefVar S w l) := by
  have h := Complex.norm_le_abs_re_add_abs_im (coefPCov S (w k) (w l))
  rw [coefPCov_re, coefPCov_im] at h
  have h1 := abs_bil_le_coefVar hS w k l (Or.inl rfl) (Or.inl rfl)
  have h2 := abs_bil_le_coefVar hS w k l (Or.inr rfl) (Or.inr rfl)
  have h3 := abs_bil_le_coefVar hS w k l (Or.inr rfl) (Or.inl rfl)
  have h4 := abs_bil_le_coefVar hS w k l (Or.inl rfl) (Or.inr rfl)
  linarith [abs_sub (bil S (reV (w k)) (reV (w l))) (bil S (imV (w k)) (imV (w l))),
    abs_add_le (bil S (imV (w k)) (reV (w l))) (bil S (reV (w k)) (imV (w l)))]

/-- `|r_{kℓ}|² + |p_{kℓ}|² ≤ 4 (|r_{kℓ}| + |p_{kℓ}|)`. -/
theorem sq_le_four_mul {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef) (w : ι → Fin n → ℂ) (k l : ι)
    (hk : 0 < coefVar S w k) (hl : 0 < coefVar S w l) :
    rSq S w k l + pSq S w k l ≤
      4 * ((‖coefCov S (w k) (w l)‖ + ‖coefPCov S (w k) (w l)‖) /
        Real.sqrt (coefVar S w k * coefVar S w l)) := by
  set v := coefVar S w k * coefVar S w l
  have hv : 0 < v := mul_pos hk hl
  have hs : 0 < Real.sqrt v := Real.sqrt_pos.mpr hv
  have hC := norm_coefCov_le hS w k l
  have hP := norm_coefPCov_le hS w k l
  have e : ∀ x : ℝ, 0 ≤ x → x ≤ 4 * Real.sqrt v → x ^ 2 / v ≤ 4 * (x / Real.sqrt v) := by
    intro x hx hxv
    have hq : x ^ 2 / v = (x / Real.sqrt v) ^ 2 := by rw [div_pow, Real.sq_sqrt hv.le]
    have hq4 : x / Real.sqrt v ≤ 4 := (div_le_iff₀ hs).mpr (by linarith)
    have hq0 : 0 ≤ x / Real.sqrt v := div_nonneg hx hs.le
    rw [hq]; nlinarith
  have h1 := e _ (norm_nonneg _) hC
  have h2 := e _ (norm_nonneg _) hP
  simp only [rSq, pSq]
  rw [add_div, mul_add]
  exact add_le_add h1 h2

/-- **The squared row-sum bound follows from the row-sum bound** (`C_W = 4ρ`). -/
theorem sqRowSum_le_rowSum {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef) (w : ι → Fin n → ℂ)
    (K : Finset ι) (hv : ∀ k ∈ K, 0 < coefVar S w k) (k : ι) (hk : k ∈ K) :
    ∑ l ∈ K, (rSq S w k l + pSq S w k l) ≤ 4 * locRowSum S w K k := by
  rw [locRowSum, Finset.mul_sum]
  exact Finset.sum_le_sum fun l hl => sq_le_four_mul hS w k l (hv k hk) (hv l hl)

end GaussianLean

import Mathlib

/-!
# Correlation matrices of linearly independent `L²` functions are positive definite
(paper: Section `app:grid`, "Riemann sums", last paragraph: "`G_c` is the correlation (normalized
Gram) matrix of the functions `Φ_j` … These functions are linearly independent … Hence `G_c` is positive definite")

Let `Φ_1, …, Φ_p` be real functions on a measure space and `bd` a set of "boundary" indices. The matrix
`G_{ij} = 1{i = j}` if `i` or `j` is a boundary index, and `G_{ij} = ⟨Φ_i, Φ_j⟩/(‖Φ_i‖ ‖Φ_j‖)` otherwise, is positive
definite as soon as the products `Φ_i Φ_j` (`i, j ∉ bd`) are integrable and the `Φ_i`, `i ∉ bd`, are linearly
independent modulo null functions (`corrMatrix_posDef`).
-/

open MeasureTheory Finset Matrix

namespace GaussianLean

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {p : ℕ}

/-- The quadratic form of the Gram matrix: `∑_{ij} y_i y_j ⟨Φ_i, Φ_j⟩ = ‖∑_i y_i Φ_i‖²`. -/
lemma sum_mul_integral_eq (Φ : Fin p → α → ℝ) (y : Fin p → ℝ)
    (hY : ∀ i j, Integrable (fun u => y i * y j * (Φ i u * Φ j u)) μ) :
    ∑ i, ∑ j, y i * y j * ∫ u, Φ i u * Φ j u ∂μ = ∫ u, (∑ i, y i * Φ i u) ^ 2 ∂μ := by
  have e : ∀ i j, y i * y j * ∫ u, Φ i u * Φ j u ∂μ = ∫ u, y i * y j * (Φ i u * Φ j u) ∂μ :=
    fun i j => (integral_const_mul _ _).symm
  simp_rw [e]
  simp_rw [← integral_finsetSum _ fun j _ => hY _ j]
  rw [← integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hY i j]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  simp only [sq, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- **Correlation matrices of independent functions are positive definite.** -/
theorem corrMatrix_posDef (Φ : Fin p → α → ℝ) (bd : Fin p → Prop) [DecidablePred bd]
    (hint : ∀ i j, ¬ bd i → ¬ bd j → Integrable (fun u => Φ i u * Φ j u) μ)
    (hind : ∀ c : Fin p → ℝ, (∀ i, bd i → c i = 0) → (∀ᵐ u ∂μ, ∑ i, c i * Φ i u = 0) → c = 0) :
    (Matrix.of fun i j => if bd i ∨ bd j then (if i = j then (1:ℝ) else 0) else
      (∫ u, Φ i u * Φ j u ∂μ) / Real.sqrt ((∫ u, Φ i u ^ 2 ∂μ) * ∫ u, Φ j u ^ 2 ∂μ)).PosDef := by
  set n : Fin p → ℝ := fun i => ∫ u, Φ i u ^ 2 ∂μ with hn_def
  have hsq : ∀ i, (fun u => Φ i u ^ 2) = fun u => Φ i u * Φ i u := fun i => funext fun u => sq _
  -- positivity of the norms
  have hnpos : ∀ i, ¬ bd i → 0 < n i := by
    intro i hi
    have hnn : 0 ≤ n i := integral_nonneg fun u => sq_nonneg _
    refine lt_of_le_of_ne hnn fun h0 => ?_
    have hI : Integrable (fun u => Φ i u ^ 2) μ := by rw [hsq]; exact hint i i hi hi
    have hz := (integral_eq_zero_iff_of_nonneg (fun u => sq_nonneg (Φ i u)) hI).1 h0.symm
    have hc := hind (Pi.single i 1) (fun l hl => by
      rw [Pi.single_apply, ite_eq_right]; rintro rfl; exact hi hl) (by
        filter_upwards [hz] with u hu
        simp only [Pi.zero_apply, pow_eq_zero_iff (two_ne_zero)] at hu
        simp [Pi.single_apply, hu])
    have := congr_fun hc i
    simp at this
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x hx => ?_⟩
  · ext i j
    simp only [Matrix.conjTranspose_apply, star_trivial, Matrix.of_apply]
    by_cases h : bd i ∨ bd j
    · rw [ite_eq_left h, ite_eq_left (Or.comm.1 h)]
      by_cases hij : i = j
      · subst hij; simp
      · rw [ite_eq_right hij, ite_eq_right (Ne.symm hij)]
    · rw [ite_eq_right h, ite_eq_right (fun h' => h (Or.comm.1 h')), mul_comm (∫ u, Φ j u ^ 2 ∂μ)]
      congr 1
      exact integral_congr_ae (Filter.Eventually.of_forall fun u => mul_comm _ _)
  · simp only [star_trivial]
    set y : Fin p → ℝ := fun i => if bd i then 0 else x i / Real.sqrt (n i) with hy_def
    have hY : ∀ i j, Integrable (fun u => y i * y j * (Φ i u * Φ j u)) μ := by
      intro i j
      by_cases hi : bd i
      · simp only [hy_def, ite_eq_left hi, zero_mul]; exact integrable_zero _ _ _
      by_cases hj : bd j
      · simp only [hy_def, ite_eq_left hj, mul_zero, zero_mul]; exact integrable_zero _ _ _
      exact (hint i j hi hj).const_mul _
    have hentry : ∀ i j, x i * ((if bd i ∨ bd j then (if i = j then (1:ℝ) else 0) else
        (∫ u, Φ i u * Φ j u ∂μ) / Real.sqrt ((∫ u, Φ i u ^ 2 ∂μ) * ∫ u, Φ j u ^ 2 ∂μ)) * x j) =
        y i * y j * (∫ u, Φ i u * Φ j u ∂μ) + (if bd i ∧ i = j then x i * x j else 0) := by
      intro i j
      by_cases hi : bd i
      · simp only [hy_def, ite_eq_left hi, zero_mul, zero_add, ite_eq_left (Or.inl hi)]
        by_cases hij : i = j
        · subst hij; simp [hi]
        · simp [hij]
      by_cases hj : bd j
      · simp only [hy_def, ite_eq_left hj, mul_zero, zero_mul, zero_add, ite_eq_left (Or.inr hj)]
        by_cases hij : i = j
        · subst hij; exact absurd hj hi
        · simp [hij]
      have hni := hnpos i hi
      have hnj := hnpos j hj
      simp only [hy_def, hi, hj, or_self, false_and, ↓reduceIte, add_zero]
      rw [Real.sqrt_mul (show (0:ℝ) ≤ ∫ u, Φ i u ^ 2 ∂μ from hni.le)]
      have := Real.sqrt_pos.2 hni
      have := Real.sqrt_pos.2 hnj
      simp only [hn_def] at *
      field_simp
    have hform : x ⬝ᵥ ((Matrix.of fun i j => if bd i ∨ bd j then (if i = j then (1:ℝ) else 0) else
        (∫ u, Φ i u * Φ j u ∂μ) / Real.sqrt ((∫ u, Φ i u ^ 2 ∂μ) * ∫ u, Φ j u ^ 2 ∂μ)) *ᵥ x) =
        ∫ u, (∑ i, y i * Φ i u) ^ 2 ∂μ + ∑ i, (if bd i then x i ^ 2 else 0) := by
      simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Finset.mul_sum]
      simp_rw [hentry, Finset.sum_add_distrib]
      rw [sum_mul_integral_eq Φ y hY]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
      by_cases hi : bd i
      · simp only [hi, true_and, ↓reduceIte, sq]
        rw [Finset.sum_filter, Finset.sum_ite_eq Finset.univ i (fun j => x i * x j)]
        simp
      · simp [hi]
    rw [hform]
    have hQ : 0 ≤ ∫ u, (∑ i, y i * Φ i u) ^ 2 ∂μ := integral_nonneg fun u => sq_nonneg _
    have hB : 0 ≤ ∑ i, (if bd i then x i ^ 2 else 0) :=
      Finset.sum_nonneg fun i _ => by split_ifs <;> positivity
    by_cases hy0 : y = 0
    · -- then `x` lives on the boundary indices
      obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
        by_contra h; push Not at h; exact hx (funext h)
      have hbi : bd i := by
        by_contra hbi
        have := congr_fun hy0 i
        simp only [hy_def, ite_eq_right hbi, Pi.zero_apply, div_eq_zero_iff] at this
        rcases this with h | h
        · exact hi h
        · exact (Real.sqrt_pos.2 (hnpos i hbi)).ne' h
      have : 0 < ∑ i, (if bd i then x i ^ 2 else 0) :=
        lt_of_lt_of_le (by simp [hbi, sq_pos_of_ne_zero hi])
          (Finset.single_le_sum (f := fun i => if bd i then x i ^ 2 else 0)
            (fun j _ => by split_ifs <;> positivity) (Finset.mem_univ i))
      linarith
    · have hFi : Integrable (fun u => (∑ i, y i * Φ i u) ^ 2) μ := by
        have := integrable_finsetSum Finset.univ fun i _ =>
          integrable_finsetSum Finset.univ fun j _ => hY i j
        refine this.congr (Filter.Eventually.of_forall fun u => ?_)
        simp only [sq, Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      have hQpos : 0 < ∫ u, (∑ i, y i * Φ i u) ^ 2 ∂μ := by
        refine lt_of_le_of_ne hQ fun h0 => hy0 ?_
        have hz := (integral_eq_zero_iff_of_nonneg (fun u => sq_nonneg _) hFi).1 h0.symm
        refine hind y (fun i hi => by simp [hy_def, hi]) ?_
        filter_upwards [hz] with u hu
        simpa using hu
      linarith

end GaussianLean

import GaussianLean.HilbertSchmidt.Diagonal

/-!
# Non-compact symmetric operators: a quadratic-form witness in every finite-codimensional subspace

For a bounded symmetric operator `S` on a real Hilbert space:

* `norm_le_of_abs_inner_le`: if `|⟪S x, x⟫| ≤ ε ‖x‖²` for all `x`, then `‖S‖ ≤ ε` (Rayleigh quotient);
* `exists_witness_of_not_isCompactOperator`: if `S` is **not compact**, there is `ε > 0` such that every orthogonal
  complement `Kᗮ` of a finite-dimensional subspace contains a unit vector `x` with `|⟪S x, x⟫| ≥ ε`.
  (Otherwise `S = lim (S - Q_K S Q_K)` in norm, `Q_K` the projection onto `Kᗮ`, and `S - Q_K S Q_K` has finite rank.)
* `exists_orthogonal_seq_of_not_isCompactOperator`: hence, for `𝒯` symmetric with `𝒯 - I` not compact, there is
  an orthonormal sequence `(f_n)` which is also `𝒯`-orthogonal (`⟪𝒯 f_m, f_n⟫ = 0`, `m ≠ n`) with
  `|⟪𝒯 f_n, f_n⟫ - 1| ≥ ε` for all `n` (greedy construction).
-/

namespace GaussianLean

open scoped InnerProductSpace
open Filter Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

omit [CompleteSpace H] in
/-- A bound on the quadratic form of a symmetric operator bounds its norm. -/
theorem norm_le_of_abs_inner_le (R : H →L[ℝ] H) (hR : (R : H →ₗ[ℝ] H).IsSymmetric) {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ x, |⟪R x, x⟫_ℝ| ≤ ε * ‖x‖ ^ 2) : ‖R‖ ≤ ε := by
  rw [R.norm_eq_iSup_rayleighQuotient hR]
  refine ciSup_le fun x => ?_
  rcases eq_or_ne x 0 with rfl | hx
  · simp [hε]
  · have hx2 : 0 < ‖x‖ ^ 2 := by positivity
    rw [ContinuousLinearMap.rayleighQuotient, ContinuousLinearMap.reApplyInnerSelf, abs_div, abs_of_pos hx2,
      div_le_iff₀ hx2]
    simpa using h x

/-- **Non-compact symmetric operators have a uniform quadratic-form witness in every finite-codimensional
subspace.** -/
theorem exists_witness_of_not_isCompactOperator (S : H →L[ℝ] H) (hS : (S : H →ₗ[ℝ] H).IsSymmetric)
    (hK : ¬ IsCompactOperator S) :
    ∃ ε > 0, ∀ K : Submodule ℝ H, FiniteDimensional ℝ K → ∃ x ∈ Kᗮ, ‖x‖ = 1 ∧ ε ≤ |⟪S x, x⟫_ℝ| := by
  by_contra hcon
  push Not at hcon
  apply hK
  have hmem : S ∈ closure {T : H →L[ℝ] H | IsCompactOperator T} := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨K, hKfin, hKx⟩ := hcon (ε / 2) (by positivity)
    set Q := Kᗮ.starProjection
    set P := K.starProjection
    have hQ : ∀ x, Q x = x - P x := fun x => by
      rw [← K.starProjection_add_starProjection_orthogonal x]
      simp [P, Q]
    have hPc : IsCompactOperator P := by
      have h1 := isCompactOperator_of_locallyCompactSpace_dom (K.orthogonalProjectionOnto)
      exact h1.clm_comp K.subtypeL
    refine ⟨S - Q ∘L S ∘L Q, ?_, ?_⟩
    · show IsCompactOperator (S - Q ∘L S ∘L Q)
      have heq : ⇑(S - Q ∘L S ∘L Q) = (⇑P ∘ ⇑S + ⇑S ∘ ⇑P) - ⇑P ∘ (⇑S ∘ ⇑P) := by
        funext x
        change S x - Q (S (Q x)) = _
        simp only [Pi.sub_apply, Pi.add_apply, Function.comp_apply, hQ, map_sub]
        abel
      rw [heq]
      exact ((hPc.comp_clm S).add (hPc.clm_comp S)).sub (hPc.comp_clm (S ∘L P))
    · rw [dist_eq_norm, sub_sub_cancel]
      have hQs : ∀ a b, ⟪Q a, b⟫_ℝ = ⟪a, Q b⟫_ℝ := Kᗮ.starProjection_isSymmetric
      have hS' : ∀ a b, ⟪S a, b⟫_ℝ = ⟪a, S b⟫_ℝ := hS
      have hsym : ((Q ∘L S ∘L Q : H →L[ℝ] H) : H →ₗ[ℝ] H).IsSymmetric := by
        intro x y
        change ⟪Q (S (Q x)), y⟫_ℝ = ⟪x, Q (S (Q y))⟫_ℝ
        rw [hQs, hS', ← hQs]
      have hbd : ∀ y ∈ Kᗮ, |⟪S y, y⟫_ℝ| ≤ ε / 2 * ‖y‖ ^ 2 := by
        intro y hy
        rcases eq_or_ne y 0 with rfl | hy0
        · simp
        · have hn : 0 < ‖y‖ := norm_pos_iff.2 hy0
          set u := ‖y‖⁻¹ • y
          have hu : ‖u‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
          have h1 := (hKx u (Kᗮ.smul_mem _ hy) hu).le
          have h2 : ⟪S y, y⟫_ℝ = ‖y‖ ^ 2 * ⟪S u, u⟫_ℝ := by
            have : y = ‖y‖ • u := by rw [smul_inv_smul₀ hn.ne']
            conv_lhs => rw [this]
            rw [map_smul, real_inner_smul_left, real_inner_smul_right]
            ring
          rw [h2, abs_mul, abs_of_nonneg (by positivity)]
          nlinarith [sq_nonneg ‖y‖]
      have hle : ‖Q ∘L S ∘L Q‖ ≤ ε / 2 := by
        refine norm_le_of_abs_inner_le _ hsym (by positivity) fun x => ?_
        change |⟪Q (S (Q x)), x⟫_ℝ| ≤ _
        rw [hQs]
        calc |⟪S (Q x), Q x⟫_ℝ| ≤ ε / 2 * ‖Q x‖ ^ 2 := hbd _ (Kᗮ.starProjection_apply_mem x)
          _ ≤ ε / 2 * ‖x‖ ^ 2 := by
            gcongr
            exact Kᗮ.norm_starProjection_apply_le x
      linarith
  exact isClosed_setOfPred_isCompactOperator.closure_subset hmem

/-- **Greedy `𝒯`-orthogonal orthonormal sequence** when `𝒯 - I` is not compact. -/
theorem exists_orthogonal_seq_of_not_isCompactOperator (𝒯 : H →L[ℝ] H) (hs : (𝒯 : H →ₗ[ℝ] H).IsSymmetric)
    (hK : ¬ IsCompactOperator ((𝒯 - 1 : H →L[ℝ] H) : H → H)) :
    ∃ ε > 0, ∃ f : ℕ → H, (∀ n, ‖f n‖ = 1) ∧ (∀ m n, m ≠ n → ⟪f m, f n⟫_ℝ = 0) ∧
      (∀ m n, m ≠ n → ⟪𝒯 (f m), f n⟫_ℝ = 0) ∧ ∀ n, ε ≤ |⟪𝒯 (f n), f n⟫_ℝ - 1| := by
  obtain ⟨ε, hε, hw⟩ := exists_witness_of_not_isCompactOperator (𝒯 - 1) (isSymmetric_sub_one 𝒯 hs) hK
  have hsym : ∀ x y, ⟪𝒯 x, y⟫_ℝ = ⟪x, 𝒯 y⟫_ℝ := fun x y => hs x y
  obtain ⟨f, hP, hr⟩ := exists_seq_of_forall_finset_exists
    (fun x : H => ‖x‖ = 1 ∧ ε ≤ |⟪𝒯 x, x⟫_ℝ - 1|)
    (fun x y : H => ⟪x, y⟫_ℝ = 0 ∧ ⟪𝒯 x, y⟫_ℝ = 0) (fun s _ => by
      set K := Submodule.span ℝ ((s : Set H) ∪ 𝒯 '' (s : Set H))
      have : FiniteDimensional ℝ K :=
        FiniteDimensional.span_of_finite ℝ ((s.finite_toSet).union (s.finite_toSet.image _))
      obtain ⟨x, hx, hx1, hxε⟩ := hw K this
      refine ⟨x, ⟨hx1, ?_⟩, fun y hy => ⟨?_, ?_⟩⟩
      · have : ⟪(𝒯 - 1) x, x⟫_ℝ = ⟪𝒯 x, x⟫_ℝ - 1 := by
          change ⟪𝒯 x - x, x⟫_ℝ = _
          rw [inner_sub_left, real_inner_self_eq_norm_sq, hx1, one_pow]
        rwa [this] at hxε
      · exact (Submodule.mem_orthogonal K x).1 hx y (Submodule.subset_span (Or.inl hy))
      · exact (Submodule.mem_orthogonal K x).1 hx (𝒯 y)
          (Submodule.subset_span (Or.inr ⟨y, hy, rfl⟩)))
  refine ⟨ε, hε, f, fun n => (hP n).1, fun m n hmn => ?_, fun m n hmn => ?_, fun n => (hP n).2⟩
  · rcases lt_or_gt_of_ne hmn with h | h
    · exact (hr m n h).1
    · rw [real_inner_comm]; exact (hr n m h).1
  · rcases lt_or_gt_of_ne hmn with h | h
    · exact (hr m n h).2
    · rw [hsym, real_inner_comm]; exact (hr n m h).2

end GaussianLean

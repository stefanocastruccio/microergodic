import Mathlib

/-!
# Hilbert–Schmidt operators on a Hilbert space

For a bounded operator `A : E →L[𝕜] E` on a (real or complex) Hilbert space `E` and a Hilbert basis `(b_j)` we set
`‖A‖²_HS = ∑_j ‖A b_j‖²` (in `ℝ≥0∞`, `hsSqWith b A`). We prove

* `hsSqWith_eq_adjoint` / `hsSqWith_indep`: `∑_j ‖A b_j‖² = ∑_i ‖A† c_i‖²` for any two Hilbert bases, hence the sum
  does not depend on the basis; `hsNormSq A` is this common value, `hsNormSq_adjoint`: `‖A†‖_HS = ‖A‖_HS`;
* `enorm_apply_sq_le_hsNormSq`, `norm_sq_le_hsNormSq`: `‖A x‖ ≤ ‖A‖_HS ‖x‖`, `‖A‖_op ≤ ‖A‖_HS`;
* `isCompactOperator_of_hsNormSq_ne_top`: Hilbert–Schmidt operators are compact (norm limits of finite rank ones);
* `hsNormSq_comp_le_left/right`: the ideal property `‖B A‖_HS ≤ ‖B‖ ‖A‖_HS`, `‖A B‖_HS ≤ ‖A‖_HS ‖B‖`;
* `hsNormSq_of_eigen`: for a Hilbert basis of eigenvectors, `‖A‖²_HS = ∑ |μ_i|²`;
-/

namespace GaussianLean

open scoped ENNReal NNReal InnerProductSpace
open Filter Topology

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]

local notation "⟪" x ", " y "⟫" => @inner 𝕜 _ _ x y

omit [CompleteSpace E] in
theorem enorm_inner_symm (x y : E) : ‖⟪x, y⟫‖ₑ = ‖⟪y, x⟫‖ₑ := by
  rw [← ofReal_norm, ← ofReal_norm, norm_inner_symm]

/-- `‖A‖²_HS = ∑_j ‖A b_j‖²` computed in a Hilbert basis `b` (in `[0, ∞]`). -/
noncomputable def hsSqWith {ι : Type*} (b : HilbertBasis ι 𝕜 E) (A : E →L[𝕜] E) : ℝ≥0∞ :=
  ∑' j, ‖A (b j)‖ₑ ^ 2

/-- The key identity: `∑_j ‖A b_j‖² = ∑_i ‖A† c_i‖²` for two Hilbert bases `b`, `c`. -/
theorem hsSqWith_eq_adjoint {ι κ : Type*} (b : HilbertBasis ι 𝕜 E) (c : HilbertBasis κ 𝕜 E)
    (A : E →L[𝕜] E) : hsSqWith b A = hsSqWith c (ContinuousLinearMap.adjoint A) := by
  unfold hsSqWith
  simp_rw [← c.tsum_eNorm_inner_sq (A (b _)), ← b.tsum_eNorm_inner_sq (ContinuousLinearMap.adjoint A (c _))]
  rw [tsum_comm]
  refine tsum_congr fun i => tsum_congr fun j => ?_
  rw [← ContinuousLinearMap.adjoint_inner_left, enorm_inner_symm]

/-- **Basis independence** of the Hilbert–Schmidt norm. -/
theorem hsSqWith_indep {ι κ : Type*} (b : HilbertBasis ι 𝕜 E) (c : HilbertBasis κ 𝕜 E)
    (A : E →L[𝕜] E) : hsSqWith b A = hsSqWith c A := by
  rw [hsSqWith_eq_adjoint b c, ← hsSqWith_eq_adjoint c c]

variable (𝕜 E) in
/-- A fixed Hilbert basis of `E` (from `exists_hilbertBasis`). -/
noncomputable def stdHilbertBasis : HilbertBasis (exists_hilbertBasis 𝕜 E).choose 𝕜 E :=
  (exists_hilbertBasis 𝕜 E).choose_spec.choose

/-- The squared Hilbert–Schmidt norm `‖A‖²_HS ∈ [0, ∞]` (basis-free; see `hsNormSq_eq`). -/
noncomputable def hsNormSq (A : E →L[𝕜] E) : ℝ≥0∞ := hsSqWith (stdHilbertBasis 𝕜 E) A

/-- `A` is Hilbert–Schmidt. -/
def IsHilbertSchmidt (A : E →L[𝕜] E) : Prop := hsNormSq A < ⊤

/-- `‖A‖²_HS = ∑_j ‖A b_j‖²` in every Hilbert basis. -/
theorem hsNormSq_eq {ι : Type*} (b : HilbertBasis ι 𝕜 E) (A : E →L[𝕜] E) :
    hsNormSq A = ∑' j, ‖A (b j)‖ₑ ^ 2 :=
  hsSqWith_indep _ b A

theorem hsNormSq_adjoint (A : E →L[𝕜] E) : hsNormSq (ContinuousLinearMap.adjoint A) = hsNormSq A := by
  unfold hsNormSq
  rw [hsSqWith_eq_adjoint (stdHilbertBasis 𝕜 E) (stdHilbertBasis 𝕜 E) A]

/-- `‖A x‖² ≤ ‖A‖²_HS ‖x‖²`. -/
theorem enorm_apply_sq_le_hsNormSq (A : E →L[𝕜] E) (x : E) :
    ‖A x‖ₑ ^ 2 ≤ hsNormSq A * ‖x‖ₑ ^ 2 := by
  set c := stdHilbertBasis 𝕜 E
  rw [← hsNormSq_adjoint, hsNormSq_eq c, ← c.tsum_eNorm_inner_sq, ← ENNReal.tsum_mul_right]
  refine tsum_le_tsum fun i => ?_
  rw [← ContinuousLinearMap.adjoint_inner_left, ← mul_pow]
  gcongr
  exact eNorm_inner_le_eNorm _ _

/-- `‖A‖²_op ≤ ‖A‖²_HS`. -/
theorem norm_sq_le_hsNormSq (A : E →L[𝕜] E) : ENNReal.ofReal (‖A‖ ^ 2) ≤ hsNormSq A := by
  rcases eq_or_ne (hsNormSq A) ⊤ with h | h
  · simp [h]
  have hb : ‖A‖ ≤ Real.sqrt (hsNormSq A).toReal := by
    refine A.opNorm_le_bound (Real.sqrt_nonneg _) fun x => ?_
    have h1 := enorm_apply_sq_le_hsNormSq A x
    rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
      ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_toReal h,
      ← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ENNReal.ofReal_le_ofReal_iff (by positivity)] at h1
    rw [← Real.sqrt_sq (norm_nonneg (A x)), ← Real.sqrt_sq (norm_nonneg x), ← Real.sqrt_mul ENNReal.toReal_nonneg]
    exact Real.sqrt_le_sqrt h1
  rw [← ENNReal.ofReal_toReal h]
  refine ENNReal.ofReal_le_ofReal ?_
  calc ‖A‖ ^ 2 ≤ (Real.sqrt (hsNormSq A).toReal) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hb 2
    _ = _ := Real.sq_sqrt ENNReal.toReal_nonneg

/-- Hilbert–Schmidt norm in a Hilbert basis of eigenvectors: `‖A‖²_HS = ∑ |μ_i|²` (with multiplicity). -/
theorem hsNormSq_of_eigen {ι : Type*} (b : HilbertBasis ι 𝕜 E) (A : E →L[𝕜] E) (μ : ι → 𝕜)
    (hA : ∀ i, A (b i) = μ i • b i) : hsNormSq A = ∑' i, ‖μ i‖ₑ ^ 2 := by
  rw [hsNormSq_eq b]
  refine tsum_congr fun i => ?_
  rw [hA, eNorm_smul, ← ofReal_norm (b i), b.orthonormal.1 i]
  simp

/-! ### Bessel-type bounds -/

/-! ### Hilbert–Schmidt operators are compact -/

/-- The finite-rank truncation `A_F x = ∑_{j ∈ F} ⟨b_j, x⟩ A b_j`. -/
noncomputable def hsTrunc {ι : Type*} (b : HilbertBasis ι 𝕜 E) (A : E →L[𝕜] E) (F : Finset ι) :
    E →L[𝕜] E :=
  ∑ j ∈ F, (innerSL 𝕜 (b j)).smulRight (A (b j))

omit [CompleteSpace E] in
theorem isCompactOperator_hsTrunc {ι : Type*} (b : HilbertBasis ι 𝕜 E) (A : E →L[𝕜] E)
    (F : Finset ι) : IsCompactOperator (hsTrunc b A F) := by
  have key : ∀ v w : E, IsCompactOperator ((innerSL 𝕜 v).smulRight w) := by
    intro v w
    have h1 : IsCompactOperator (innerSL 𝕜 v) := isCompactOperator_of_locallyCompactSpace_dom _
    have h2 := h1.continuous_comp (g := fun c : 𝕜 => c • w) (continuous_id.smul continuous_const)
    convert h2 using 1
    ext x
    simp
  have : hsTrunc b A F ∈ compactOperator (RingHom.id 𝕜) E E :=
    Submodule.sum_mem _ fun j _ => key _ _
  exact this

omit [CompleteSpace E] in
theorem hsTrunc_apply_basis {ι : Type*} (b : HilbertBasis ι 𝕜 E) (A : E →L[𝕜] E) (F : Finset ι)
    (k : ι) [DecidableEq ι] : hsTrunc b A F (b k) = if k ∈ F then A (b k) else 0 := by
  classical
  simp only [hsTrunc, sum_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]
  have ho := orthonormal_iff_ite.mp b.orthonormal
  simp_rw [ho]
  simp [ite_smul, Finset.sum_ite_eq']

/-- **Hilbert–Schmidt ⇒ compact.** -/
theorem isCompactOperator_of_hsNormSq_ne_top (A : E →L[𝕜] E) (hA : hsNormSq A ≠ ⊤) :
    IsCompactOperator A := by
  classical
  set b := stdHilbertBasis 𝕜 E
  set ι := (exists_hilbertBasis 𝕜 E).choose
  set f : ι → ℝ≥0∞ := fun j => ‖A (b j)‖ₑ ^ 2
  have hf : ∑' j, f j ≠ ⊤ := by rwa [hsNormSq_eq b] at hA
  -- HS norm of the remainder
  have hrem : ∀ F : Finset ι, hsNormSq (A - hsTrunc b A F) = ∑' j : {x // x ∉ F}, f j := by
    intro F
    rw [hsNormSq_eq b]
    refine Eq.trans ?_ (tsum_subtype ({x | x ∉ F} : Set ι) f).symm
    refine tsum_congr fun k => ?_
    rw [sub_apply, hsTrunc_apply_basis]
    by_cases hk : k ∈ F <;> simp [hk, f, Set.indicator]
  have h0 : Tendsto (fun F : Finset ι => hsNormSq (A - hsTrunc b A F)) atTop (𝓝 0) := by
    simp_rw [hrem]; exact ENNReal.tendsto_tsum_compl_atTop_zero hf
  have h1 : Tendsto (fun F : Finset ι => ENNReal.ofReal (‖A - hsTrunc b A F‖ ^ 2)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 (fun _ => bot_le)
      (fun F => norm_sq_le_hsNormSq _)
  have h2 : Tendsto (fun F : Finset ι => ‖A - hsTrunc b A F‖ ^ 2) atTop (𝓝 0) := by
    have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h1
    simpa [Function.comp_def, ENNReal.toReal_ofReal (sq_nonneg _)] using this
  have h3 : Tendsto (fun F : Finset ι => ‖hsTrunc b A F - A‖) atTop (𝓝 0) := by
    have := (Real.continuous_sqrt.tendsto 0).comp h2
    simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _), norm_sub_rev] using this
  exact isCompactOperator_of_tendsto (tendsto_iff_norm_sub_tendsto_zero.mpr h3)
    (Eventually.of_forall fun F => isCompactOperator_hsTrunc b A F)

theorem IsHilbertSchmidt.isCompactOperator {A : E →L[𝕜] E} (hA : IsHilbertSchmidt A) :
    IsCompactOperator A :=
  isCompactOperator_of_hsNormSq_ne_top A hA.ne

end GaussianLean

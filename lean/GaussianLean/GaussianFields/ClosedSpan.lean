import Mathlib

/-!
# Closed linear spans and their isometric / isomorphic identification (abstract part of B.4, B.6)

For a family `v : ι → E` in a real Banach space, `closedSpan v` is the closure of `span ℝ {v i}`. If two families
`v : ι → E`, `w : ι → F` have the same Gram data (`‖∑ c_i v_i‖ = ‖∑ c_i w_i‖` for all finitely supported `c`), the
assignment `v i ↦ w i` extends to a linear isometry equivalence `closedSpan v ≃ₗᵢ[ℝ] closedSpan w`
(`closedSpanIsometry`); if the norms are only comparable, to a continuous linear equivalence
(`closedSpanEquiv`). This is Mathlib's `LinearEquiv.extendOfIsometry` / `LinearEquiv.extend` applied to the
(non-injective) dense maps `(ι →₀ ℝ) → closedSpan v`, `c ↦ ∑ c_i v_i`.

In real inner product spaces equal Gram matrices give equal norms (`norm_linearCombination_eq_of_inner_eq`).
-/

open Finsupp
open scoped InnerProductSpace

set_option linter.unusedSectionVars false

namespace GaussianLean

variable {ι E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The closed linear span of a family. -/
def closedSpan (v : ι → E) : Submodule ℝ E := (Submodule.span ℝ (Set.range v)).topologicalClosure

lemma mem_closedSpan_self (v : ι → E) (i : ι) : v i ∈ closedSpan v :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨i, rfl⟩)

lemma linearCombination_mem_closedSpan (v : ι → E) (c : ι →₀ ℝ) :
    linearCombination ℝ v c ∈ closedSpan v := by
  apply Submodule.le_topologicalClosure
  rw [← Finsupp.range_linearCombination]
  exact LinearMap.mem_range_self _ c

lemma isClosed_closedSpan (v : ι → E) : IsClosed (closedSpan v : Set E) :=
  Submodule.isClosed_topologicalClosure _

instance [CompleteSpace E] (v : ι → E) : CompleteSpace (closedSpan v) :=
  (isClosed_closedSpan v).completeSpace_coe

/-- `c ↦ ∑ c_i v_i ∈ closedSpan v`. -/
noncomputable def toClosedSpan (v : ι → E) : (ι →₀ ℝ) →ₗ[ℝ] closedSpan v :=
  (linearCombination ℝ v).codRestrict _ (linearCombination_mem_closedSpan v)

@[simp] lemma coe_toClosedSpan (v : ι → E) (c : ι →₀ ℝ) :
    (toClosedSpan v c : E) = linearCombination ℝ v c := rfl

lemma toClosedSpan_single (v : ι → E) (i : ι) :
    toClosedSpan v (Finsupp.single i 1) = ⟨v i, mem_closedSpan_self v i⟩ := by
  ext; simp

lemma denseRange_toClosedSpan (v : ι → E) : DenseRange (toClosedSpan v) := by
  rw [DenseRange, Subtype.dense_iff]
  intro x hx
  have h1 : ((↑) : closedSpan v → E) '' Set.range (toClosedSpan v) =
      (Submodule.span ℝ (Set.range v) : Set E) := by
    rw [← Set.range_comp, ← Finsupp.range_linearCombination]
    rfl
  erw [h1]
  rw [← Submodule.topologicalClosure_coe]
  exact hx

variable [CompleteSpace E] [CompleteSpace F]

/-- **Isometric identification of closed spans.** If `‖∑ c_i w_i‖ = ‖∑ c_i v_i‖` for all `c`, then `v i ↦ w i`
extends to a linear isometry equivalence `closedSpan v ≃ₗᵢ[ℝ] closedSpan w`. -/
noncomputable def closedSpanIsometry (v : ι → E) (w : ι → F)
    (h : ∀ c : ι →₀ ℝ, ‖linearCombination ℝ w c‖ = ‖linearCombination ℝ v c‖) :
    closedSpan v ≃ₗᵢ[ℝ] closedSpan w :=
  (LinearEquiv.refl ℝ (ι →₀ ℝ)).extendOfIsometry (toClosedSpan v) (toClosedSpan w)
    (denseRange_toClosedSpan v) (denseRange_toClosedSpan w) (fun c => by
      simp only [LinearEquiv.refl_apply]; exact h c)

lemma closedSpanIsometry_toClosedSpan (v : ι → E) (w : ι → F)
    (h : ∀ c : ι →₀ ℝ, ‖linearCombination ℝ w c‖ = ‖linearCombination ℝ v c‖) (c : ι →₀ ℝ) :
    closedSpanIsometry v w h (toClosedSpan v c) = toClosedSpan w c :=
  LinearEquiv.extendOfIsometry_eq _ _ _ _ _ _ c

/-- The isometry maps `v i` to `w i`. -/
theorem closedSpanIsometry_apply (v : ι → E) (w : ι → F)
    (h : ∀ c : ι →₀ ℝ, ‖linearCombination ℝ w c‖ = ‖linearCombination ℝ v c‖) (i : ι) :
    closedSpanIsometry v w h ⟨v i, mem_closedSpan_self v i⟩ = ⟨w i, mem_closedSpan_self w i⟩ := by
  rw [← toClosedSpan_single, closedSpanIsometry_toClosedSpan, toClosedSpan_single]

/-- **Bounded identification of closed spans.** If `‖∑ c_i w_i‖ ≤ C₁ ‖∑ c_i v_i‖` and
`‖∑ c_i v_i‖ ≤ C₂ ‖∑ c_i w_i‖`, then `v i ↦ w i` extends to a continuous linear equivalence. -/
noncomputable def closedSpanEquiv (v : ι → E) (w : ι → F) (C₁ C₂ : ℝ)
    (h₁ : ∀ c : ι →₀ ℝ, ‖linearCombination ℝ w c‖ ≤ C₁ * ‖linearCombination ℝ v c‖)
    (h₂ : ∀ c : ι →₀ ℝ, ‖linearCombination ℝ v c‖ ≤ C₂ * ‖linearCombination ℝ w c‖) :
    closedSpan v ≃L[ℝ] closedSpan w :=
  (LinearEquiv.refl ℝ (ι →₀ ℝ)).extend (toClosedSpan v) (toClosedSpan w)
    (denseRange_toClosedSpan v) ⟨C₁, fun c => by simp only [LinearEquiv.refl_apply]; exact h₁ c⟩
    (denseRange_toClosedSpan w) ⟨C₂, fun c => by simp only [LinearEquiv.refl_symm, LinearEquiv.refl_apply]; exact h₂ c⟩

lemma closedSpanEquiv_toClosedSpan (v : ι → E) (w : ι → F) (C₁ C₂ : ℝ)
    (h₁ : ∀ c : ι →₀ ℝ, ‖linearCombination ℝ w c‖ ≤ C₁ * ‖linearCombination ℝ v c‖)
    (h₂ : ∀ c : ι →₀ ℝ, ‖linearCombination ℝ v c‖ ≤ C₂ * ‖linearCombination ℝ w c‖) (c : ι →₀ ℝ) :
    closedSpanEquiv v w C₁ C₂ h₁ h₂ (toClosedSpan v c) = toClosedSpan w c :=
  LinearEquiv.extend_eq _ _ _ _ _ _ _ c

theorem closedSpanEquiv_apply (v : ι → E) (w : ι → F) (C₁ C₂ : ℝ)
    (h₁ : ∀ c : ι →₀ ℝ, ‖linearCombination ℝ w c‖ ≤ C₁ * ‖linearCombination ℝ v c‖)
    (h₂ : ∀ c : ι →₀ ℝ, ‖linearCombination ℝ v c‖ ≤ C₂ * ‖linearCombination ℝ w c‖) (i : ι) :
    closedSpanEquiv v w C₁ C₂ h₁ h₂ ⟨v i, mem_closedSpan_self v i⟩ = ⟨w i, mem_closedSpan_self w i⟩ := by
  rw [← toClosedSpan_single, closedSpanEquiv_toClosedSpan, toClosedSpan_single]

/-- The norm bounds of `closedSpanEquiv`: `‖T x‖ ≤ C₁ ‖x‖` and `‖T⁻¹ y‖ ≤ C₂ ‖y‖`. -/
theorem norm_closedSpanEquiv_le (v : ι → E) (w : ι → F) (C₁ C₂ : ℝ)
    (h₁ : ∀ c : ι →₀ ℝ, ‖linearCombination ℝ w c‖ ≤ C₁ * ‖linearCombination ℝ v c‖)
    (h₂ : ∀ c : ι →₀ ℝ, ‖linearCombination ℝ v c‖ ≤ C₂ * ‖linearCombination ℝ w c‖)
    (x : closedSpan v) (y : closedSpan w) :
    ‖closedSpanEquiv v w C₁ C₂ h₁ h₂ x‖ ≤ C₁ * ‖x‖ ∧
      ‖(closedSpanEquiv v w C₁ C₂ h₁ h₂).symm y‖ ≤ C₂ * ‖y‖ :=
  ⟨LinearEquiv.norm_extend_le _ _ _ C₁ _ (fun c => by simp only [LinearEquiv.refl_apply]; exact h₁ c) _ _ x,
    LinearEquiv.norm_extend_symm_le _ _ _ C₂ _ _ _ (fun c => by simp only [LinearEquiv.refl_symm, LinearEquiv.refl_apply]; exact h₂ c) y⟩

end GaussianLean

/-! ### Gram data in real inner product spaces -/

namespace GaussianLean

variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- `‖∑ c_i v_i‖² = ∑_{i,j} c_i c_j ⟪v_i, v_j⟫`. -/
lemma norm_linearCombination_sq (v : ι → E) (c : ι →₀ ℝ) :
    ‖linearCombination ℝ v c‖ ^ 2 = ∑ i ∈ c.support, ∑ j ∈ c.support, c i * c j * ⟪v i, v j⟫_ℝ := by
  rw [← real_inner_self_eq_norm_sq, linearCombination_apply, Finsupp.sum, sum_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [real_inner_smul_left, real_inner_smul_right]
  ring

/-- Equal Gram matrices give equal norms of linear combinations. -/
lemma norm_linearCombination_eq_of_inner_eq {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (v : ι → E) (w : ι → F) (h : ∀ i j, ⟪v i, v j⟫_ℝ = ⟪w i, w j⟫_ℝ) (c : ι →₀ ℝ) :
    ‖linearCombination ℝ w c‖ = ‖linearCombination ℝ v c‖ := by
  have := norm_linearCombination_sq v c
  simp_rw [h, ← norm_linearCombination_sq w c] at this
  exact ((pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 this).symm

end GaussianLean

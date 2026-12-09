import Mathlib

/-!
# The Bessel step of the singularity half of Theorem `thm:dichotomy`
(paper: "Singularity half", *Bessel bound*, the display
`∑_k |⟨𝒜𝐞_k, 𝐞_k⟩|² ≤ ∑_k ‖𝒜𝐞_k‖² = ∑_i ∑_k |⟨𝐞_k, 𝒜*ε_i⟩|² ≤ B_* ‖𝒜*‖²_HS = B_* ‖𝒜‖²_HS`)

Abstract Hilbert-space part of the Bessel bound, proved here for a real Hilbert space `H` with a Hilbert basis
`(ε_i)`, a bounded operator `𝒜`, and unit vectors `𝐞_k` satisfying the Bessel inequality
`∑_k ⟨𝐞_k, x⟩² ≤ B ‖x‖²` (which the paper derives from Lemma `lem:loc` and the Schur test; that part is a paper lemma,
not formalized). The Hilbert–Schmidt norm is `‖𝒜‖²_HS = ∑_i ‖𝒜 ε_i‖² ∈ [0, ∞]`; we also prove
`‖𝒜‖_HS = ‖𝒜*‖_HS`, which the display uses.
-/

open scoped ENNReal InnerProductSpace
open Finset

namespace Microergodic

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- `‖𝒜‖²_HS = ∑_i ‖𝒜 ε_i‖²` with respect to a Hilbert basis (in `[0, ∞]`). -/
noncomputable def hsSqWith {ι : Type*} (b : HilbertBasis ι ℝ H) (A : H →L[ℝ] H) : ℝ≥0∞ :=
  ∑' i, ENNReal.ofReal (‖A (b i)‖ ^ 2)

/-- Parseval's identity in `[0, ∞]`: `‖x‖² = ∑_i ⟨ε_i, x⟩²`. -/
lemma ofReal_norm_sq_eq_tsum {ι : Type*} (b : HilbertBasis ι ℝ H) (x : H) :
    ENNReal.ofReal (‖x‖ ^ 2) = ∑' i, ENNReal.ofReal (⟪b i, x⟫_ℝ ^ 2) := by
  have h := b.hasSum_inner_mul_inner x x
  have h' : HasSum (fun i => ⟪b i, x⟫_ℝ ^ 2) (‖x‖ ^ 2) := by
    rw [real_inner_self_eq_norm_sq] at h
    refine h.congr_fun fun i => ?_
    rw [real_inner_comm, sq]
  rw [← h'.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun i => sq_nonneg _) h'.summable]

/-- `‖𝒜‖_HS = ‖𝒜*‖_HS`. -/
lemma hsSqWith_adjoint {ι : Type*} (b : HilbertBasis ι ℝ H) (A : H →L[ℝ] H) :
    hsSqWith b (ContinuousLinearMap.adjoint A) = hsSqWith b A := by
  unfold hsSqWith
  simp_rw [ofReal_norm_sq_eq_tsum b]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun i => tsum_congr fun j => ?_
  rw [ContinuousLinearMap.adjoint_inner_right, real_inner_comm]

/-- **Bessel step.** If the unit vectors `𝐞_k` satisfy `∑_{k ∈ s} ⟨𝐞_k, x⟩² ≤ B ‖x‖²` for all `x`, then
`∑_{k ∈ s} ⟨𝒜𝐞_k, 𝐞_k⟩² ≤ B ‖𝒜‖²_HS`. -/
theorem sum_diag_sq_le_bessel_hs {ι κ : Type*} (b : HilbertBasis ι ℝ H) (A : H →L[ℝ] H)
    (e : κ → H) (he : ∀ k, ‖e k‖ = 1) (s : Finset κ) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ x : H, ∑ k ∈ s, ⟪e k, x⟫_ℝ ^ 2 ≤ B * ‖x‖ ^ 2) :
    ∑ k ∈ s, ENNReal.ofReal (⟪A (e k), e k⟫_ℝ ^ 2) ≤ ENNReal.ofReal B * hsSqWith b A := by
  -- `⟨𝒜𝐞_k, 𝐞_k⟩² ≤ ‖𝒜𝐞_k‖²`
  have h1 : ∀ k, ⟪A (e k), e k⟫_ℝ ^ 2 ≤ ‖A (e k)‖ ^ 2 := by
    intro k
    have := abs_real_inner_le_norm (A (e k)) (e k)
    rw [he k, mul_one] at this
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) this 2
  calc ∑ k ∈ s, ENNReal.ofReal (⟪A (e k), e k⟫_ℝ ^ 2)
      ≤ ∑ k ∈ s, ENNReal.ofReal (‖A (e k)‖ ^ 2) :=
        sum_le_sum fun k _ => ENNReal.ofReal_le_ofReal (h1 k)
    _ = ∑ k ∈ s, ∑' i, ENNReal.ofReal (⟪e k, ContinuousLinearMap.adjoint A (b i)⟫_ℝ ^ 2) := by
        refine sum_congr rfl fun k _ => ?_
        rw [ofReal_norm_sq_eq_tsum b]
        refine tsum_congr fun i => ?_
        rw [ContinuousLinearMap.adjoint_inner_right, real_inner_comm]
    _ = ∑' i, ∑ k ∈ s, ENNReal.ofReal (⟪e k, ContinuousLinearMap.adjoint A (b i)⟫_ℝ ^ 2) :=
        (Summable.tsum_finsetSum fun _ _ => ENNReal.summable).symm
    _ ≤ ∑' i, ENNReal.ofReal B * ENNReal.ofReal (‖ContinuousLinearMap.adjoint A (b i)‖ ^ 2) := by
        refine ENNReal.tsum_le_tsum fun i => ?_
        rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ => sq_nonneg _), ← ENNReal.ofReal_mul hB0]
        exact ENNReal.ofReal_le_ofReal (hB _)
    _ = ENNReal.ofReal B * hsSqWith b A := by
        rw [ENNReal.tsum_mul_left, ← hsSqWith_adjoint b A]
        rfl

end Microergodic

import Mathlib
import GaussianLean.GaussianFields.L2Gaussian
import GaussianLean.Moments.RealMoments

/-!
# Isserlis' identity for jointly Gaussian (complex) variables (sample-path layer, part 4)

Let `S` be a subspace of `L²(P)` all of whose elements are centered Gaussian (e.g. a Gaussian Hilbert space
`gaussianSpace μ U`). Then for `U, V ∈ S`:

* `integral_pow_four_of_isCenteredGaussianL2`: `E[U⁴] = 3 ‖U‖⁴`;
* `integral_sq_mul_sq` (**Isserlis, fourth moment**): `E[U² V²] = E[U²] E[V²] + 2 E[UV]²`, proved by polarization
  from `E[(U ± V)⁴] = 3 E[(U ± V)²]²`;
* `isserlis_complex`: for complex variables `x = A + iB`, `y = C + iD` with `A, B, C, D ∈ S`,
  `E[|x|²|y|²] - E|x|² E|y|² = |E[x conj y]|² + |E[x y]|²`,
  i.e. `Cov(|x|², |y|²) = |Σ|² + |Π|²` (covariance `Σ`, pseudo-covariance `Π`).
-/

open MeasureTheory ProbabilityTheory Complex
open scoped InnerProductSpace ComplexConjugate

set_option linter.unusedSectionVars false

namespace GaussianLean

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

lemma integrable_pow_of_isCenteredGaussianL2 {X : Lp ℝ 2 P} (h : IsCenteredGaussianL2 X) (n : ℕ) :
    Integrable (fun ω => (X ω) ^ n) P := by
  have h' : Integrable (fun x : ℝ => x ^ n) (P.map X) := by
    rw [h]; exact integrable_pow_gaussianReal _ n
  exact (integrable_map_measure (continuous_pow n).aestronglyMeasurable (aemeasurable_Lp X)).1 h'

/-- `E[X⁴] = 3 ‖X‖⁴` for a centered Gaussian `X ∈ L²(P)`. -/
theorem integral_pow_four_of_isCenteredGaussianL2 {X : Lp ℝ 2 P} (h : IsCenteredGaussianL2 X) :
    ∫ ω, (X ω) ^ 4 ∂P = 3 * ‖X‖ ^ 4 := by
  have h1 : ∫ ω, (X ω) ^ 4 ∂P = ∫ x, x ^ 4 ∂(P.map X) :=
    (integral_map (aemeasurable_Lp X) (continuous_pow 4).aestronglyMeasurable).symm
  rw [h1, h, integral_pow_four_gaussianReal, Real.coe_toNNReal _ (by positivity)]
  ring

lemma integral_sq_eq_norm_sq (X : Lp ℝ 2 P) : ∫ ω, (X ω) ^ 2 ∂P = ‖X‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← integral_mul_eq_inner]
  simp only [sq]

variable (S : Submodule ℝ (Lp ℝ 2 P)) (hS : ∀ X ∈ S, IsCenteredGaussianL2 X)
include hS

lemma integrable_sq_mul_sq {U V : Lp ℝ 2 P} (hU : U ∈ S) (hV : V ∈ S) :
    Integrable (fun ω => (U ω) ^ 2 * (V ω) ^ 2) P := by
  refine Integrable.mono' (((integrable_pow_of_isCenteredGaussianL2 (hS U hU) 4).add
    (integrable_pow_of_isCenteredGaussianL2 (hS V hV) 4)))
    (((Lp.aestronglyMeasurable U).pow 2).mul ((Lp.aestronglyMeasurable V).pow 2))
    (Filter.Eventually.of_forall fun ω => ?_)
  simp only [Pi.add_apply]
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  nlinarith [sq_nonneg ((U ω) ^ 2 - (V ω) ^ 2), pow_two_nonneg ((U ω) ^ 2), pow_two_nonneg ((V ω) ^ 2)]

/-- **Isserlis' identity (fourth moments)**: `E[U² V²] = E[U²] E[V²] + 2 E[UV]²`. -/
theorem integral_sq_mul_sq {U V : Lp ℝ 2 P} (hU : U ∈ S) (hV : V ∈ S) :
    ∫ ω, (U ω) ^ 2 * (V ω) ^ 2 ∂P = ‖U‖ ^ 2 * ‖V‖ ^ 2 + 2 * ⟪U, V⟫_ℝ ^ 2 := by
  have hp := integral_pow_four_of_isCenteredGaussianL2 (hS _ (S.add_mem hU hV))
  have hm := integral_pow_four_of_isCenteredGaussianL2 (hS _ (S.sub_mem hU hV))
  have hu := integral_pow_four_of_isCenteredGaussianL2 (hS _ hU)
  have hv := integral_pow_four_of_isCenteredGaussianL2 (hS _ hV)
  rw [show ‖U + V‖ ^ 4 = (‖U + V‖ ^ 2) ^ 2 by ring, norm_add_sq_real] at hp
  rw [show ‖U - V‖ ^ 4 = (‖U - V‖ ^ 2) ^ 2 by ring, norm_sub_sq_real] at hm
  have hae_p : (fun ω => ((U + V : Lp ℝ 2 P) ω) ^ 4) =ᵐ[P] fun ω => (U ω + V ω) ^ 4 := by
    filter_upwards [Lp.coeFn_add U V] with ω h; rw [h, Pi.add_apply]
  have hae_m : (fun ω => ((U - V : Lp ℝ 2 P) ω) ^ 4) =ᵐ[P] fun ω => (U ω - V ω) ^ 4 := by
    filter_upwards [Lp.coeFn_sub U V] with ω h; rw [h, Pi.sub_apply]
  rw [integral_congr_ae hae_p] at hp
  rw [integral_congr_ae hae_m] at hm
  have ip : Integrable (fun ω => (U ω + V ω) ^ 4) P :=
    (integrable_pow_of_isCenteredGaussianL2 (hS _ (S.add_mem hU hV)) 4).congr hae_p
  have im : Integrable (fun ω => (U ω - V ω) ^ 4) P :=
    (integrable_pow_of_isCenteredGaussianL2 (hS _ (S.sub_mem hU hV)) 4).congr hae_m
  have iu := integrable_pow_of_isCenteredGaussianL2 (hS _ hU) 4
  have iv := integrable_pow_of_isCenteredGaussianL2 (hS _ hV) 4
  have hid : (fun ω => (U ω) ^ 2 * (V ω) ^ 2) = fun ω =>
      ((U ω + V ω) ^ 4 + (U ω - V ω) ^ 4 - 2 * (U ω) ^ 4 - 2 * (V ω) ^ 4) / 12 := by
    funext ω; ring
  have i1 : Integrable (fun ω => (U ω + V ω) ^ 4 + (U ω - V ω) ^ 4) P := ip.add im
  have i2 : Integrable (fun ω => (U ω + V ω) ^ 4 + (U ω - V ω) ^ 4 - 2 * (U ω) ^ 4) P :=
    i1.sub (iu.const_mul 2)
  rw [hid, integral_div, integral_sub i2 (iv.const_mul 2),
    integral_sub i1 (iu.const_mul 2), integral_add ip im, integral_const_mul,
    integral_const_mul, hp, hm, hu, hv]
  ring

/-- **Isserlis' identity for complex Gaussian variables**: with `x = A + iB`, `y = C + iD`, `A, B, C, D ∈ S`,
`E[|x|²|y|²] - E|x|² E|y|² = |E[x conj y]|² + |E[x y]|²`. -/
theorem isserlis_complex {A B C D : Lp ℝ 2 P} (hA : A ∈ S) (hB : B ∈ S) (hC : C ∈ S) (hD : D ∈ S) :
    let x : Ω → ℂ := fun ω => (A ω : ℂ) + (B ω : ℂ) * I
    let y : Ω → ℂ := fun ω => (C ω : ℂ) + (D ω : ℂ) * I
    ∫ ω, ‖x ω‖ ^ 2 * ‖y ω‖ ^ 2 ∂P - (∫ ω, ‖x ω‖ ^ 2 ∂P) * (∫ ω, ‖y ω‖ ^ 2 ∂P) =
      ‖∫ ω, x ω * conj (y ω) ∂P‖ ^ 2 + ‖∫ ω, x ω * y ω ∂P‖ ^ 2 := by
  intro x y
  have nx : ∀ ω, ‖x ω‖ ^ 2 = (A ω) ^ 2 + (B ω) ^ 2 := fun ω => by
    rw [Complex.sq_norm, Complex.normSq_add_mul_I]
  have ny : ∀ ω, ‖y ω‖ ^ 2 = (C ω) ^ 2 + (D ω) ^ 2 := fun ω => by
    rw [Complex.sq_norm, Complex.normSq_add_mul_I]
  simp only [nx, ny]
  -- integrability of products
  have iprod : ∀ U V : Lp ℝ 2 P, Integrable (fun ω => U ω * V ω) P := fun U V => by
    have := L2.integrable_inner (𝕜 := ℝ) U V
    simpa [real_inner_eq_re_inner, mul_comm] using this
  have isq : ∀ U : Lp ℝ 2 P, Integrable (fun ω => (U ω) ^ 2) P := fun U => by
    simpa [sq] using iprod U U
  have i4 := fun {U V} hU hV => integrable_sq_mul_sq S hS (U := U) (V := V) hU hV
  -- the mixed fourth moment
  have hexp : (fun ω => ((A ω) ^ 2 + (B ω) ^ 2) * ((C ω) ^ 2 + (D ω) ^ 2)) = fun ω =>
      (A ω) ^ 2 * (C ω) ^ 2 + (A ω) ^ 2 * (D ω) ^ 2 + (B ω) ^ 2 * (C ω) ^ 2 + (B ω) ^ 2 * (D ω) ^ 2 := by
    funext ω; ring
  have i2 : Integrable (fun ω => (A ω) ^ 2 * (C ω) ^ 2 + (A ω) ^ 2 * (D ω) ^ 2) P :=
    (i4 hA hC).add (i4 hA hD)
  have i3 : Integrable (fun ω => (A ω) ^ 2 * (C ω) ^ 2 + (A ω) ^ 2 * (D ω) ^ 2 +
      (B ω) ^ 2 * (C ω) ^ 2) P := i2.add (i4 hB hC)
  rw [hexp, integral_add i3 (i4 hB hD), integral_add i2 (i4 hB hC), integral_add (i4 hA hC) (i4 hA hD),
    integral_sq_mul_sq S hS hA hC, integral_sq_mul_sq S hS hA hD, integral_sq_mul_sq S hS hB hC,
    integral_sq_mul_sq S hS hB hD, integral_add (isq A) (isq B), integral_add (isq C) (isq D),
    integral_sq_eq_norm_sq, integral_sq_eq_norm_sq, integral_sq_eq_norm_sq, integral_sq_eq_norm_sq]
  -- the covariance and the pseudo-covariance
  have hSig : ∫ ω, x ω * conj (y ω) ∂P =
      ((⟪A, C⟫_ℝ + ⟪B, D⟫_ℝ : ℝ) : ℂ) + ((⟪B, C⟫_ℝ - ⟪A, D⟫_ℝ : ℝ) : ℂ) * I := by
    have hpt : (fun ω => x ω * conj (y ω)) = fun ω =>
        ((A ω * C ω + B ω * D ω : ℝ) : ℂ) + ((B ω * C ω - A ω * D ω : ℝ) : ℂ) * I := by
      funext ω; apply Complex.ext <;> simp [x, y]; ring
    rw [hpt, integral_add, integral_mul_const, integral_complex_ofReal, integral_complex_ofReal,
      integral_add (iprod A C) (iprod B D), integral_sub (iprod B C) (iprod A D),
      integral_mul_eq_inner, integral_mul_eq_inner, integral_mul_eq_inner, integral_mul_eq_inner]
    · exact ((iprod A C).add (iprod B D)).ofReal
    · exact (((iprod B C).sub (iprod A D)).ofReal).mul_const I
  have hPi : ∫ ω, x ω * y ω ∂P =
      ((⟪A, C⟫_ℝ - ⟪B, D⟫_ℝ : ℝ) : ℂ) + ((⟪A, D⟫_ℝ + ⟪B, C⟫_ℝ : ℝ) : ℂ) * I := by
    have hpt : (fun ω => x ω * y ω) = fun ω =>
        ((A ω * C ω - B ω * D ω : ℝ) : ℂ) + ((A ω * D ω + B ω * C ω : ℝ) : ℂ) * I := by
      funext ω; apply Complex.ext <;> simp [x, y]
    rw [hpt, integral_add, integral_mul_const, integral_complex_ofReal, integral_complex_ofReal,
      integral_sub (iprod A C) (iprod B D), integral_add (iprod A D) (iprod B C),
      integral_mul_eq_inner, integral_mul_eq_inner, integral_mul_eq_inner, integral_mul_eq_inner]
    · exact ((iprod A C).sub (iprod B D)).ofReal
    · exact (((iprod A D).add (iprod B C)).ofReal).mul_const I
  rw [hSig, hPi, Complex.sq_norm, Complex.sq_norm, Complex.normSq_add_mul_I, Complex.normSq_add_mul_I]
  ring

end GaussianLean

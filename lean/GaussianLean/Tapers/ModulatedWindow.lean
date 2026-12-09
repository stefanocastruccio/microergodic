import Mathlib
import GaussianLean.PeriodogramRegression.TaperedQuadForms

/-!
# The spectral window of a modulated taper: `Q_k(ω) = ½(|T(ω-k)|² + |T(ω+k)|²)`
(paper: Section `app:grid`, "Representation": `B^h_j(k) = ∫ b_{j}(ω)|χ̂_h(k-ω)|² dω` after
periodization; here, without Poisson summation, in terms of the trigonometric sum
`T(ξ) = ∑_i c_i e^{iξ·t_i}` (`= χ̂_h(-ξ)` for `c_i = h^d χ(t_i)`))

For real `c` and the modulated weights `w_i = c_i e^{-ik·t_i}` of the tapered coefficient `X_k`, the nonnegative
window `wQ w t` of `PeriodogramRegression.TaperedQuadForms` (`Re ∑ w_i conj(w_j) S_ij = ∫ b wQ`) is
`wQ w t ω = ½(|T(ω-k)|² + |T(ω+k)|²)` (`wQ_modulated`). For even `b` this is the paper's
`∫ b(ω)|χ̂_h(k-ω)|²dω`; for the bounds below the symmetric form is all that is needed.
-/

open MeasureTheory Finset Complex
open scoped RealInnerProductSpace

namespace GaussianLean

variable {d n : ℕ}

/-- The trigonometric sum `T(ξ) = ∑_i c_i e^{iξ·t_i}`. -/
noncomputable def trigSum (c : Fin n → ℝ) (t : Fin n → Freq d) (ξ : Freq d) : ℂ :=
  ∑ i, (c i : ℂ) * Complex.exp (Complex.I * (⟪ξ, t i⟫ : ℂ))

lemma exp_I_mul_re (x : ℝ) : (Complex.exp (Complex.I * (x : ℂ))).re = Real.cos x := by
  rw [mul_comm, Complex.exp_mul_I]; simp [← Complex.ofReal_cos, ← Complex.ofReal_sin]

lemma exp_I_mul_im (x : ℝ) : (Complex.exp (Complex.I * (x : ℂ))).im = Real.sin x := by
  rw [mul_comm, Complex.exp_mul_I]; simp [← Complex.ofReal_cos, ← Complex.ofReal_sin]

lemma trigSum_re (c : Fin n → ℝ) (t : Fin n → Freq d) (ξ : Freq d) :
    (trigSum c t ξ).re = ∑ i, c i * Real.cos ⟪ξ, t i⟫ := by
  simp only [trigSum, Complex.re_sum, Complex.re_ofReal_mul, exp_I_mul_re]

lemma trigSum_im (c : Fin n → ℝ) (t : Fin n → Freq d) (ξ : Freq d) :
    (trigSum c t ξ).im = ∑ i, c i * Real.sin ⟪ξ, t i⟫ := by
  simp only [trigSum, Complex.im_sum, Complex.im_ofReal_mul, exp_I_mul_im]

/-- `trigQ a t ω = |T_a(ω)|²`. -/
theorem trigQ_eq_norm_sq (a : Fin n → ℝ) (t : Fin n → Freq d) (ω : Freq d) :
    trigQ a t ω = ‖trigSum a t ω‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply, trigSum_re, trigSum_im, trigQ]; ring

/-- The modulated weights `w_i = c_i e^{-ik·t_i}`. -/
noncomputable def modW (c : Fin n → ℝ) (t : Fin n → Freq d) (k : Freq d) : Fin n → ℂ :=
  fun i => (c i : ℂ) * Complex.exp (-(Complex.I * (⟪k, t i⟫ : ℂ)))

lemma neg_I_mul_ofReal (x : ℝ) : -(Complex.I * (x : ℂ)) = Complex.I * ((-x : ℝ) : ℂ) := by
  push_cast; ring

lemma reV_modW (c : Fin n → ℝ) (t : Fin n → Freq d) (k : Freq d) (i : Fin n) :
    reV (modW c t k) i = c i * Real.cos ⟪k, t i⟫ := by
  simp only [reV, modW, Complex.re_ofReal_mul, neg_I_mul_ofReal, exp_I_mul_re, Real.cos_neg]

lemma imV_modW (c : Fin n → ℝ) (t : Fin n → Freq d) (k : Freq d) (i : Fin n) :
    imV (modW c t k) i = -(c i * Real.sin ⟪k, t i⟫) := by
  simp only [imV, modW, Complex.im_ofReal_mul, neg_I_mul_ofReal, exp_I_mul_im, Real.sin_neg, mul_neg]

lemma exp_I_inner_sub (ω k x : Freq d) :
    Complex.exp (Complex.I * (⟪ω - k, x⟫ : ℂ)) =
      Complex.exp (Complex.I * (⟪ω, x⟫ : ℂ)) * Complex.exp (-(Complex.I * (⟪k, x⟫ : ℂ))) := by
  rw [← Complex.exp_add, inner_sub_left]; push_cast; ring_nf

lemma exp_I_inner_add (ω k x : Freq d) :
    Complex.exp (Complex.I * (⟪ω + k, x⟫ : ℂ)) =
      Complex.exp (Complex.I * (⟪ω, x⟫ : ℂ)) * Complex.exp (Complex.I * (⟪k, x⟫ : ℂ)) := by
  rw [← Complex.exp_add, inner_add_left]; push_cast; ring_nf

lemma ofReal_cos_eq (x : ℝ) :
    ((Real.cos x : ℝ) : ℂ) = (Complex.exp (Complex.I * x) + Complex.exp (-(Complex.I * x))) / 2 := by
  rw [Complex.ofReal_cos, Complex.cos]; ring_nf

lemma ofReal_sin_eq (x : ℝ) :
    ((Real.sin x : ℝ) : ℂ) = (Complex.exp (Complex.I * x) - Complex.exp (-(Complex.I * x))) / (2 * Complex.I) := by
  rw [Complex.ofReal_sin, Complex.sin]
  field_simp
  ring_nf
  simp only [Complex.I_sq]
  ring_nf

lemma trigSum_reV_modW (c : Fin n → ℝ) (t : Fin n → Freq d) (k ω : Freq d) :
    trigSum (reV (modW c t k)) t ω = (trigSum c t (ω - k) + trigSum c t (ω + k)) / 2 := by
  simp only [trigSum, reV_modW, exp_I_inner_sub, exp_I_inner_add, ← Finset.sum_add_distrib,
    Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.ofReal_mul, ofReal_cos_eq]; ring

lemma trigSum_imV_modW (c : Fin n → ℝ) (t : Fin n → Freq d) (k ω : Freq d) :
    trigSum (imV (modW c t k)) t ω = Complex.I / 2 * (trigSum c t (ω + k) - trigSum c t (ω - k)) := by
  simp only [trigSum, imV_modW, exp_I_inner_sub, exp_I_inner_add, ← Finset.sum_sub_distrib,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.ofReal_neg, Complex.ofReal_mul, ofReal_sin_eq]
  field_simp
  ring_nf
  simp only [Complex.I_sq]
  ring_nf

lemma norm_sq_half_add_add (A B : ℂ) :
    ‖(A + B) / 2‖ ^ 2 + ‖Complex.I / 2 * (B - A)‖ ^ 2 = (‖A‖ ^ 2 + ‖B‖ ^ 2) / 2 := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.div_re, Complex.div_im, Complex.add_re,
    Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.I_re,
    Complex.I_im]
  norm_num
  ring

/-- **The window of the modulated weights**: `wQ (c e^{-ik·t}) t ω = ½(|T(ω-k)|² + |T(ω+k)|²)`. -/
theorem wQ_modulated (c : Fin n → ℝ) (t : Fin n → Freq d) (k ω : Freq d) :
    wQ (modW c t k) t ω = (‖trigSum c t (ω - k)‖ ^ 2 + ‖trigSum c t (ω + k)‖ ^ 2) / 2 := by
  rw [wQ, trigQ_eq_norm_sq, trigQ_eq_norm_sq, trigSum_reV_modW, trigSum_imV_modW]
  exact norm_sq_half_add_add _ _

lemma continuous_trigSum (c : Fin n → ℝ) (t : Fin n → Freq d) : Continuous (trigSum c t) := by
  unfold trigSum; fun_prop

lemma norm_trigSum_le (c : Fin n → ℝ) (t : Fin n → Freq d) (ξ : Freq d) :
    ‖trigSum c t ξ‖ ≤ ∑ i, |c i| := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_mul, Complex.norm_exp, mul_comm Complex.I]
  simp

end GaussianLean

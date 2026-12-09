import Mathlib
import GaussianLean.PeriodogramRegression.Coefficients
import GaussianLean.Lattice.PSeries

/-!
# Quadratic forms of tapered coefficients under a spectral density
(paper: Section `sec:grid`, "`B^h_j(k)` is the quadratic form of `X^h_k` under `b_j`";
Section `app:grid`, "Representation")

For points `t_i ∈ ℝ^d` and a (possibly signed) integrable spectral density `b`, the matrix
`S_b = [∫ b(ω) cos(ω·(t_i - t_j)) dω]` (`specMat`) is the covariance of the field at the `t_i`. For complex
weights `w`, the quadratic form `Re Σ = Re ∑_{ij} w_i conj(w_j) (S_b)_{ij}` equals `∫ b(ω) Q_w(ω) dω`, with the
nonnegative continuous "spectral window" `Q_w(ω) = |∑_i w_i cos(ω·t_i)|² + |∑_i w_i sin(ω·t_i)|²` (`wQ`,
`coefCov_specMat_re`). Consequences:

* `integral_mul_wQ_pos`: if `b > 0` everywhere, the `t_i` are distinct and `w ≠ 0`, the form is positive.
  The window is not identically zero by linear independence of the characters `ω ↦ e^{iω·t}` (Dedekind).
* `abs_integral_mul_wQ_le`: if `|b'| ≤ A b`, then `|∫ b' Q_w| ≤ A ∫ b Q_w`.
-/

open MeasureTheory Finset
open scoped RealInnerProductSpace

namespace GaussianLean

variable {d n : ℕ}

/-- `(∑ a_i cos(ω·t_i))² + (∑ a_i sin(ω·t_i))²`. -/
noncomputable def trigQ (a : Fin n → ℝ) (t : Fin n → Freq d) (ω : Freq d) : ℝ :=
  (∑ i, a i * Real.cos ⟪ω, t i⟫) ^ 2 + (∑ i, a i * Real.sin ⟪ω, t i⟫) ^ 2

/-- The spectral window of complex weights: `trigQ (Re w) + trigQ (Im w)`. -/
noncomputable def wQ (w : Fin n → ℂ) (t : Fin n → Freq d) (ω : Freq d) : ℝ :=
  trigQ (reV w) t ω + trigQ (imV w) t ω

/-- The covariance matrix `[∫ b(ω) cos(ω·(t_i - t_j)) dω]` of the spectral density `b` at the points `t`. -/
noncomputable def specMat (b : Freq d → ℝ) (t : Fin n → Freq d) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => ∫ ω, b ω * Real.cos ⟪ω, t i - t j⟫

lemma trigQ_nonneg (a : Fin n → ℝ) (t : Fin n → Freq d) (ω : Freq d) : 0 ≤ trigQ a t ω := by
  unfold trigQ; positivity

lemma wQ_nonneg (w : Fin n → ℂ) (t : Fin n → Freq d) (ω : Freq d) : 0 ≤ wQ w t ω :=
  add_nonneg (trigQ_nonneg _ _ _) (trigQ_nonneg _ _ _)

lemma continuous_trigQ (a : Fin n → ℝ) (t : Fin n → Freq d) : Continuous (trigQ a t) := by
  unfold trigQ
  fun_prop

lemma continuous_wQ (w : Fin n → ℂ) (t : Fin n → Freq d) : Continuous (wQ w t) := by
  unfold wQ
  exact (continuous_trigQ _ _).add (continuous_trigQ _ _)

lemma trigQ_le (a : Fin n → ℝ) (t : Fin n → Freq d) (ω : Freq d) :
    trigQ a t ω ≤ 2 * (∑ i, |a i|) ^ 2 := by
  have h1 : |∑ i, a i * Real.cos ⟪ω, t i⟫| ≤ ∑ i, |a i| :=
    (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => by
      rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _))
  have h2 : |∑ i, a i * Real.sin ⟪ω, t i⟫| ≤ ∑ i, |a i| :=
    (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => by
      rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _))
  unfold trigQ
  have := sq_le_sq' (abs_le.1 h1).1 (abs_le.1 h1).2
  have := sq_le_sq' (abs_le.1 h2).1 (abs_le.1 h2).2
  linarith

lemma sum_mul_cos_sub' (x : Fin n → ℝ) (θ : Fin n → ℝ) :
    ∑ i, ∑ j, x i * x j * Real.cos (θ i - θ j) =
      (∑ i, x i * Real.cos (θ i)) ^ 2 + (∑ i, x i * Real.sin (θ i)) ^ 2 := by
  simp only [Real.cos_sub, sq, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

lemma integrable_mul_cos' {b : Freq d → ℝ} (hb : Integrable b) (x : Freq d) :
    Integrable fun ω => b ω * Real.cos ⟪ω, x⟫ :=
  hb.mul_bdd (c := 1)
    ((Real.continuous_cos.comp (continuous_id.inner continuous_const)).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)

/-- A bounded continuous function times an integrable one is integrable. -/
lemma integrable_mul_of_continuous_bdd {b : Freq d → ℝ} (hb : Integrable b) {q : Freq d → ℝ}
    (hq : Continuous q) {M : ℝ} (hM : ∀ ω, |q ω| ≤ M) : Integrable fun ω => b ω * q ω :=
  hb.mul_bdd (c := M) hq.aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hM ω)

lemma integrable_mul_trigQ {b : Freq d → ℝ} (hb : Integrable b) (a : Fin n → ℝ) (t : Fin n → Freq d) :
    Integrable fun ω => b ω * trigQ a t ω :=
  integrable_mul_of_continuous_bdd hb (continuous_trigQ a t) fun ω => by
    rw [abs_of_nonneg (trigQ_nonneg _ _ _)]; exact trigQ_le a t ω

lemma integrable_mul_wQ {b : Freq d → ℝ} (hb : Integrable b) (w : Fin n → ℂ) (t : Fin n → Freq d) :
    Integrable fun ω => b ω * wQ w t ω := by
  have := (integrable_mul_trigQ hb (reV w) t).add (integrable_mul_trigQ hb (imV w) t)
  refine this.congr (Filter.Eventually.of_forall fun ω => ?_)
  simp only [wQ, Pi.add_apply]; ring

/-- `aᵀ S_b a = ∫ b(ω) trigQ_a(ω) dω`. -/
theorem bil_specMat {b : Freq d → ℝ} (hb : Integrable b) (a : Fin n → ℝ) (t : Fin n → Freq d) :
    bil (specMat b t) a a = ∫ ω, b ω * trigQ a t ω := by
  have hij : ∀ i j, Integrable fun ω => a i * a j * (b ω * Real.cos ⟪ω, t i - t j⟫) := fun i j =>
    (integrable_mul_cos' hb (t i - t j)).const_mul _
  have e : ∀ i j, a i * specMat b t i j * a j = ∫ ω, a i * a j * (b ω * Real.cos ⟪ω, t i - t j⟫) := by
    intro i j
    rw [integral_const_mul, specMat]; ring
  simp only [bil, e]
  simp_rw [← integral_finsetSum _ fun j _ => hij _ j]
  rw [← integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hij i j]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
  simp only [trigQ]
  rw [← sum_mul_cos_sub' a fun i => ⟪ω, t i⟫, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [inner_sub_right]; ring

/-- **The quadratic form under `b` is `∫ b Q_w`.** -/
theorem coefCov_specMat_re {b : Freq d → ℝ} (hb : Integrable b) (w : Fin n → ℂ) (t : Fin n → Freq d) :
    (coefCov (specMat b t) w w).re = ∫ ω, b ω * wQ w t ω := by
  rw [coefCov_re, bil_specMat hb, bil_specMat hb, ← integral_add (integrable_mul_trigQ hb _ _)
    (integrable_mul_trigQ hb _ _)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
  simp only [wQ]; ring

/-! ### The window is not identically zero -/

/-- The character `ω ↦ e^{iω·t}` as a monoid hom on `Multiplicative ℝ^d`. -/
noncomputable def charHom (t : Freq d) : Multiplicative (Freq d) →* ℂ where
  toFun ω := Complex.exp (Complex.I * (⟪Multiplicative.toAdd ω, t⟫ : ℂ))
  map_one' := by simp
  map_mul' x y := by
    simp only [toAdd_mul, inner_add_left, Complex.ofReal_add, mul_add, Complex.exp_add]

lemma charHom_injective : Function.Injective (charHom (d := d)) := by
  intro s t hst
  by_contra hne
  have hq : 0 < ‖s - t‖ ^ 2 := by
    have : s - t ≠ 0 := sub_ne_zero.2 hne
    positivity
  set ω : Freq d := (Real.pi / ‖s - t‖ ^ 2) • (s - t)
  have h := DFunLike.congr_fun hst (Multiplicative.ofAdd ω)
  simp only [charHom, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd] at h
  have h2 : Complex.exp (Complex.I * ((⟪ω, s⟫ - ⟪ω, t⟫ : ℝ) : ℂ)) = 1 := by
    rw [Complex.ofReal_sub, mul_sub, Complex.exp_sub, h, div_self (Complex.exp_ne_zero _)]
  have hval : ⟪ω, s⟫ - ⟪ω, t⟫ = Real.pi := by
    rw [← inner_sub_right, real_inner_smul_left, real_inner_self_eq_norm_sq]
    have : ‖s - t‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 hne)
    field_simp
  rw [hval, mul_comm, Complex.exp_pi_mul_I] at h2
  norm_num at h2

/-- If the window vanishes identically, then `∑_i w_i e^{iω·t_i} ≡ 0`. -/
lemma sum_exp_eq_zero_of_wQ (w : Fin n → ℂ) (t : Fin n → Freq d) (ω : Freq d) (h : wQ w t ω = 0) :
    ∑ i, w i * Complex.exp (Complex.I * (⟪ω, t i⟫ : ℂ)) = 0 := by
  have h1 := trigQ_nonneg (reV w) t ω
  have h2 := trigQ_nonneg (imV w) t ω
  unfold wQ at h
  have hr : trigQ (reV w) t ω = 0 := by linarith
  have hi : trigQ (imV w) t ω = 0 := by linarith
  unfold trigQ at hr hi
  have sq2 : ∀ x y : ℝ, x ^ 2 + y ^ 2 = 0 → x = 0 ∧ y = 0 := fun x y hxy =>
    ⟨by nlinarith [sq_nonneg x, sq_nonneg y], by nlinarith [sq_nonneg x, sq_nonneg y]⟩
  obtain ⟨hrc, hrs⟩ := sq2 _ _ hr
  obtain ⟨hic, his⟩ := sq2 _ _ hi
  apply Complex.ext
  · simp only [Complex.re_sum, Complex.zero_re]
    have : ∀ i, (w i * Complex.exp (Complex.I * (⟪ω, t i⟫ : ℂ))).re =
        reV w i * Real.cos ⟪ω, t i⟫ - imV w i * Real.sin ⟪ω, t i⟫ := by
      intro i
      rw [mul_comm Complex.I, Complex.exp_mul_I]
      simp [reV, imV, Complex.mul_re, Complex.cos_ofReal_re, Complex.sin_ofReal_re]
    simp only [this, Finset.sum_sub_distrib, hrc, his, sub_zero]
  · simp only [Complex.im_sum, Complex.zero_im]
    have : ∀ i, (w i * Complex.exp (Complex.I * (⟪ω, t i⟫ : ℂ))).im =
        reV w i * Real.sin ⟪ω, t i⟫ + imV w i * Real.cos ⟪ω, t i⟫ := by
      intro i
      rw [mul_comm Complex.I, Complex.exp_mul_I]
      simp [reV, imV, Complex.mul_im, Complex.cos_ofReal_re, Complex.sin_ofReal_re]
    simp only [this, Finset.sum_add_distrib, hrs, hic, add_zero]

/-- **The window of nonzero weights at distinct points is not identically zero** (linear independence of
characters). -/
theorem exists_wQ_ne_zero {w : Fin n → ℂ} {t : Fin n → Freq d} (ht : Function.Injective t) (hw : w ≠ 0) :
    ∃ ω, wQ w t ω ≠ 0 := by
  by_contra hcon
  push Not at hcon
  have hli := (linearIndependent_monoidHom (Multiplicative (Freq d)) ℂ).comp (fun i => charHom (t i))
    (charHom_injective.comp ht)
  rw [Fintype.linearIndependent_iff] at hli
  apply hw
  funext i
  refine hli w ?_ i
  funext ω
  simp only [Function.comp_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
  exact sum_exp_eq_zero_of_wQ w t (Multiplicative.toAdd ω) (hcon _)

/-- **Positivity**: for `b > 0` integrable, distinct points and nonzero weights, `∫ b Q_w > 0`. -/
theorem integral_mul_wQ_pos {b : Freq d → ℝ} (hb : Integrable b) (hpos : ∀ ω, 0 < b ω)
    {w : Fin n → ℂ} {t : Fin n → Freq d} (ht : Function.Injective t) (hw : w ≠ 0) :
    0 < ∫ ω, b ω * wQ w t ω := by
  obtain ⟨ω₀, hω₀⟩ := exists_wQ_ne_zero ht hw
  rw [integral_pos_iff_support_of_nonneg (fun ω => mul_nonneg (hpos ω).le (wQ_nonneg w t ω))
    (integrable_mul_wQ hb w t)]
  have hU : IsOpen {ω | wQ w t ω ≠ 0} := isOpen_ne_fun (continuous_wQ w t) continuous_const
  have hsub : {ω | wQ w t ω ≠ 0} ⊆ Function.support fun ω => b ω * wQ w t ω := by
    intro ω hω
    exact mul_ne_zero (hpos ω).ne' hω
  exact lt_of_lt_of_le (hU.measure_pos volume ⟨ω₀, hω₀⟩) (measure_mono hsub)

/-- **Domination**: `|b'| ≤ A b` gives `|∫ b' Q_w| ≤ A ∫ b Q_w`. -/
theorem abs_integral_mul_wQ_le {b b' : Freq d → ℝ} (hb : Integrable b) (hb' : Integrable b') {A : ℝ}
    (hdom : ∀ ω, |b' ω| ≤ A * b ω) (w : Fin n → ℂ) (t : Fin n → Freq d) :
    |∫ ω, b' ω * wQ w t ω| ≤ A * ∫ ω, b ω * wQ w t ω := by
  rw [← integral_const_mul]
  refine (abs_integral_le_integral_abs).trans (integral_mono (integrable_mul_wQ hb' w t).abs
    ((integrable_mul_wQ hb w t).const_mul A) fun ω => ?_)
  simp only
  rw [abs_mul, abs_of_nonneg (wQ_nonneg w t ω), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hdom ω) (wQ_nonneg w t ω)

end GaussianLean

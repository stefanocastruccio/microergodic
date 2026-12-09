import Mathlib

/-!
# Laplace-transform tools for Arcones' inequality on `log|X|²`
(paper: proof of Lemma `lem:pilot`, "Stochastic part")

* `integral_cos_mul_gaussianReal`: `∫ cos(cx) dN(0,v) = exp(-vc²/2)`;
* `integral_cos_stdC`: with `G = N(0,1) ⊗ N(0,1)` on `ℝ²` and `p̃ = p₁ + ip₂`,
  `∫ cos(u Re(p̃ z)) dG(p) = exp(-u²|z|²/2)` (the Gaussian representation of `e^{-s|z|²}`);
* `frullani`: `∫_0^∞ (e^{-s} - e^{-sq})/s ds = log q` for `q > 0`, with the integrability and the bound
  `|(e^{-s} - e^{-sq})/s| ≤ |q - 1| e^{-s min(1,q)}`;
* `cosh_sub_one_le`: `cosh c - 1 ≤ (c²/2)e^{|c|}`.
-/

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology

namespace GaussianLean

set_option linter.unusedSectionVars false

lemma integral_cos_mul_gaussianReal (v : NNReal) (c : ℝ) :
    ∫ x, Real.cos (c * x) ∂(gaussianReal 0 v) = Real.exp (-(v * c ^ 2) / 2) := by
  have h := charFun_gaussianReal (μ := 0) (v := v) c
  rw [charFun_apply_real] at h
  have hi : Integrable (fun x : ℝ => Complex.exp (c * x * Complex.I)) (gaussianReal 0 v) := by
    refine Integrable.of_bound (by fun_prop) 1 (Filter.Eventually.of_forall fun x => ?_)
    rw [show (c : ℂ) * x = ((c * x : ℝ) : ℂ) by push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  have h2 := congrArg Complex.re h
  rw [← RCLike.re_to_complex, ← integral_re hi] at h2
  simp only [RCLike.re_to_complex] at h2
  simp only [show ∀ x : ℝ, (c : ℂ) * x * Complex.I = ((c * x : ℝ) : ℂ) * Complex.I by intro x; push_cast; ring,
    Complex.exp_ofReal_mul_I_re] at h2
  rw [h2]
  have : ((c * 0 : ℝ) : ℂ) * Complex.I - (v : ℂ) * (c : ℂ) ^ 2 / 2 = ((-(v * c ^ 2) / 2 : ℝ) : ℂ) := by
    push_cast; ring
  rw [this, Complex.exp_ofReal_re]

lemma integral_sin_mul_gaussianReal (v : NNReal) (c : ℝ) :
    ∫ x, Real.sin (c * x) ∂(gaussianReal 0 v) = 0 := by
  have h := charFun_gaussianReal (μ := 0) (v := v) c
  rw [charFun_apply_real] at h
  have hi : Integrable (fun x : ℝ => Complex.exp (c * x * Complex.I)) (gaussianReal 0 v) := by
    refine Integrable.of_bound (by fun_prop) 1 (Filter.Eventually.of_forall fun x => ?_)
    rw [show (c : ℂ) * x = ((c * x : ℝ) : ℂ) by push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  have h2 := congrArg Complex.im h
  rw [← RCLike.im_to_complex, ← integral_im hi] at h2
  simp only [RCLike.im_to_complex] at h2
  simp only [show ∀ x : ℝ, (c : ℂ) * x * Complex.I = ((c * x : ℝ) : ℂ) * Complex.I by intro x; push_cast; ring,
    Complex.exp_ofReal_mul_I_im] at h2
  rw [h2]
  have : ((c * 0 : ℝ) : ℂ) * Complex.I - (v : ℂ) * (c : ℂ) ^ 2 / 2 = ((-(v * c ^ 2) / 2 : ℝ) : ℂ) := by
    push_cast; ring
  rw [this, Complex.exp_ofReal_im]

/-- The standard Gaussian on `ℝ²`. -/
noncomputable def stdG : Measure (ℝ × ℝ) := (gaussianReal 0 1).prod (gaussianReal 0 1)

instance : IsProbabilityMeasure stdG := by unfold stdG; infer_instance

/-- `p ↦ p₁ + ip₂`. -/
def toC (p : ℝ × ℝ) : ℂ := ⟨p.1, p.2⟩

lemma continuous_toC : Continuous toC := by
  have : toC = fun p : ℝ × ℝ => (p.1 : ℂ) + (p.2 : ℂ) * Complex.I := by
    funext p; apply Complex.ext <;> simp [toC]
  rw [this]; fun_prop

/-- **Gaussian representation of `e^{-u²|z|²/2}`**. -/
lemma integral_cos_stdC (u : ℝ) (z : ℂ) :
    ∫ p, Real.cos (u * (toC p * z).re) ∂stdG = Real.exp (-(u ^ 2 * ‖z‖ ^ 2) / 2) := by
  have e : ∀ p : ℝ × ℝ, Real.cos (u * (toC p * z).re) =
      Real.cos ((u * z.re) * p.1) * Real.cos ((u * z.im) * p.2) +
        Real.sin ((u * z.re) * p.1) * Real.sin ((u * z.im) * p.2) := by
    intro p
    rw [← Real.cos_sub]; congr 1; simp [toC, Complex.mul_re]; ring
  simp_rw [e]
  have i1 : Integrable (fun p : ℝ × ℝ => Real.cos ((u * z.re) * p.1) * Real.cos ((u * z.im) * p.2)) stdG :=
    Integrable.of_bound (by fun_prop) 1 (Filter.Eventually.of_forall fun p => by
      rw [Real.norm_eq_abs, abs_mul]
      nlinarith [abs_cos_le_one ((u * z.re) * p.1), abs_cos_le_one ((u * z.im) * p.2),
        abs_nonneg (Real.cos ((u * z.re) * p.1)), abs_nonneg (Real.cos ((u * z.im) * p.2))])
  have i2 : Integrable (fun p : ℝ × ℝ => Real.sin ((u * z.re) * p.1) * Real.sin ((u * z.im) * p.2)) stdG :=
    Integrable.of_bound (by fun_prop) 1 (Filter.Eventually.of_forall fun p => by
      rw [Real.norm_eq_abs, abs_mul]
      nlinarith [abs_sin_le_one ((u * z.re) * p.1), abs_sin_le_one ((u * z.im) * p.2),
        abs_nonneg (Real.sin ((u * z.re) * p.1)), abs_nonneg (Real.sin ((u * z.im) * p.2))])
  rw [integral_add i1 i2, stdG,
    integral_prod_mul (fun x => Real.cos ((u * z.re) * x)) (fun y => Real.cos ((u * z.im) * y)),
    integral_prod_mul (fun x => Real.sin ((u * z.re) * x)) (fun y => Real.sin ((u * z.im) * y)),
    integral_cos_mul_gaussianReal, integral_cos_mul_gaussianReal, integral_sin_mul_gaussianReal,
    ← Real.exp_add, Complex.sq_norm, Complex.normSq_apply]
  simp only [NNReal.coe_one, one_mul, zero_mul, add_zero]
  congr 1; ring

/-- `cosh c - 1 ≤ (c²/2) e^{|c|}`. -/
lemma cosh_sub_one_le (c : ℝ) : Real.cosh c - 1 ≤ c ^ 2 / 2 * Real.exp |c| := by
  rw [← Real.cosh_abs]
  set y := |c|
  have hy : 0 ≤ y := abs_nonneg c
  have hc2 : c ^ 2 = y ^ 2 := (sq_abs c).symm
  rw [hc2]
  have e : Real.cosh y - 1 = (Real.exp (y / 2) - Real.exp (-(y / 2))) ^ 2 / 2 := by
    rw [Real.cosh_eq]
    have h1 : Real.exp (y / 2) ^ 2 = Real.exp y := by rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
    have h2 : Real.exp (-(y / 2)) ^ 2 = Real.exp (-y) := by rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
    have h3 : Real.exp (y / 2) * Real.exp (-(y / 2)) = 1 := by rw [← Real.exp_add]; simp
    nlinarith [h1, h2, h3]
  have hd : 0 ≤ Real.exp (y / 2) - Real.exp (-(y / 2)) := by
    have := Real.exp_le_exp.2 (show -(y / 2) ≤ y / 2 by linarith); linarith
  have hb : Real.exp (y / 2) - Real.exp (-(y / 2)) ≤ y * Real.exp (y / 2) := by
    have h1 : Real.exp (-(y / 2)) = Real.exp (y / 2) * Real.exp (-y) := by rw [← Real.exp_add]; ring_nf
    have h2 : 1 - y ≤ Real.exp (-y) := by have := Real.add_one_le_exp (-y); linarith
    rw [h1]; nlinarith [Real.exp_pos (y / 2)]
  have hsq : Real.exp (y / 2) ^ 2 = Real.exp y := by rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
  rw [e]
  have := pow_le_pow_left₀ hd hb 2
  rw [mul_pow, hsq] at this
  linarith

/-! ### Frullani's integral for the exponential -/

/-- `φ(s, q) = (e^{-s} - e^{-sq})/s`. -/
noncomputable def frulF (s q : ℝ) : ℝ := (Real.exp (-s) - Real.exp (-(s * q))) / s

lemma abs_frulF_le {q : ℝ} (hq : 0 < q) {s : ℝ} (hs : 0 < s) :
    |frulF s q| ≤ |q - 1| * Real.exp (-(s * min 1 q)) := by
  unfold frulF
  rw [abs_div, abs_of_pos hs, div_le_iff₀ hs]
  rcases le_total 1 q with h | h
  · rw [min_eq_left h, abs_of_nonneg (show (0:ℝ) ≤ q - 1 by linarith)]
    have e : Real.exp (-(s * q)) = Real.exp (-s) * Real.exp (-(s * (q - 1))) := by
      rw [← Real.exp_add]; ring_nf
    have h2 : 1 - s * (q - 1) ≤ Real.exp (-(s * (q - 1))) := by
      have := Real.add_one_le_exp (-(s * (q - 1))); linarith
    have h3 : Real.exp (-(s * (q - 1))) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
    have hp := Real.exp_pos (-s)
    rw [e, abs_of_nonneg (by nlinarith), mul_one]
    nlinarith
  · rw [min_eq_right h, abs_of_nonpos (show q - 1 ≤ (0:ℝ) by linarith)]
    have e : Real.exp (-s) = Real.exp (-(s * q)) * Real.exp (-(s * (1 - q))) := by
      rw [← Real.exp_add]; ring_nf
    have h2 : 1 - s * (1 - q) ≤ Real.exp (-(s * (1 - q))) := by
      have := Real.add_one_le_exp (-(s * (1 - q))); linarith
    have h3 : Real.exp (-(s * (1 - q))) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
    have hp := Real.exp_pos (-(s * q))
    rw [e, abs_of_nonpos (by nlinarith)]
    nlinarith

lemma integrableOn_exp_neg_mul {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun s : ℝ => Real.exp (-(s * a))) (Ioi 0) := by
  have := integrableOn_exp_mul_Ioi (a := -a) (by linarith) 0
  refine this.congr_fun (fun s _ => by ring_nf) measurableSet_Ioi

lemma integral_exp_neg_mul {a : ℝ} (ha : 0 < a) : ∫ s in Ioi (0 : ℝ), Real.exp (-(s * a)) = 1 / a := by
  have := integral_exp_mul_Ioi (a := -a) (by linarith) 0
  rw [show (fun s : ℝ => Real.exp (-(s * a))) = fun s => Real.exp (-a * s) by funext s; ring_nf, this]
  simp

lemma integrableOn_frulF {q : ℝ} (hq : 0 < q) : IntegrableOn (fun s => frulF s q) (Ioi 0) := by
  have hm : 0 < min 1 q := lt_min one_pos hq
  refine ((integrableOn_exp_neg_mul hm).const_mul |q - 1|).mono' ?_ ?_
  · exact ((by fun_prop : Continuous fun s : ℝ => Real.exp (-s) - Real.exp (-(s * q))).measurable.div
      measurable_id).aestronglyMeasurable
  · rw [ae_restrict_iff' measurableSet_Ioi]
    exact Filter.Eventually.of_forall fun s hs => by rw [Real.norm_eq_abs]; exact abs_frulF_le hq hs

/-- **Frullani**: `∫_0^∞ (e^{-s} - e^{-sq})/s ds = log q`. -/
theorem integral_frulF {q : ℝ} (hq : 0 < q) : ∫ s in Ioi (0 : ℝ), frulF s q = Real.log q := by
  have h := Frullani.integral_Ioi_eq (f := fun x : ℝ => Real.exp (-x)) (a := 1) (b := q) (L := 1) (R := 0)
    ((Real.continuous_exp.comp continuous_neg).continuousOn.locallyIntegrableOn measurableSet_Ioi)
      one_pos hq ?_ ?_ ?_
  · simp only [smul_eq_mul, one_mul, div_one, sub_zero, mul_one] at h
    rw [← h]
    refine setIntegral_congr_fun measurableSet_Ioi fun s _ => ?_
    simp only [frulF]; rw [div_eq_inv_mul]; ring_nf
  · have : Tendsto (fun x : ℝ => Real.exp (-x)) (𝓝 0) (𝓝 1) := by
      have h := ((by fun_prop : Continuous fun x : ℝ => Real.exp (-x)).tendsto 0)
      simpa using h
    exact this.mono_left nhdsWithin_le_nhds
  · exact Real.tendsto_exp_neg_atTop_nhds_zero
  · refine (integrableOn_frulF hq).congr_fun (fun s _ => ?_) measurableSet_Ioi
    simp only [frulF, smul_eq_mul]; rw [div_eq_inv_mul]; ring_nf

lemma integral_abs_frulF {q : ℝ} (hq : 0 < q) : ∫ s in Ioi (0 : ℝ), |frulF s q| = |Real.log q| := by
  rcases le_total 1 q with h | h
  · have hn : ∀ s ∈ Ioi (0 : ℝ), |frulF s q| = frulF s q := fun s hs => by
      refine abs_of_nonneg (div_nonneg ?_ (le_of_lt hs))
      exact sub_nonneg.2 (Real.exp_le_exp.2 (by nlinarith [mem_Ioi.1 hs]))
    rw [setIntegral_congr_fun measurableSet_Ioi hn, integral_frulF hq, abs_of_nonneg (Real.log_nonneg h)]
  · have hn : ∀ s ∈ Ioi (0 : ℝ), |frulF s q| = -frulF s q := fun s hs => by
      refine abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg ?_ (le_of_lt hs))
      exact sub_nonpos.2 (Real.exp_le_exp.2 (by nlinarith [mem_Ioi.1 hs]))
    rw [setIntegral_congr_fun measurableSet_Ioi hn, integral_neg, integral_frulF hq,
      abs_of_nonpos (Real.log_nonpos hq.le h)]

end GaussianLean

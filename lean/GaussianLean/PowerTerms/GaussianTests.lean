import Mathlib
import GaussianLean.PowerTerms.CutoffPower
import GaussianLean.PowerTerms.GammaIntegral

/-!
# Power terms IV: Gaussian test functions, Parseval and polar integrals
(auxiliary for Lemma `lem:power` of the paper.)

* `paperFT_gaussC`: `paperFT (e^{-b|x|²})(ξ) = (π/b)^{d/2} e^{-|ξ|²/(4b)}`.
* `testR m`, `testHat m`: the test function `φ_m(ω) = e^{-|ω|²}(1-e^{-|ω|²})^m = ∑_j (-1)^j C(m,j) e^{-(1+j)|ω|²}`
  and its transform `paperFT_testC`.
* `paperFT_scaled_parseval`: `∫ paperFT f (λη) φ(η) dη = ∫ f(t) paperFT φ (λt) dt`.
* `continuous_paperFT`.
* Polar integrals `integral_norm_rpow_gauss`, `integral_norm_rpow_test`.
-/

open Real MeasureTheory Complex Filter Topology Metric Set
open scoped ContDiff RealInnerProductSpace

set_option linter.unusedSectionVars false

noncomputable section

namespace GaussianLean

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- The Gaussian `e^{-b|x|²}` as a complex function. -/
def gaussC (b : ℝ) (x : V) : ℂ := ((rexp (-b * ‖x‖ ^ 2) : ℝ) : ℂ)

lemma gaussC_eq (b : ℝ) (x : V) : gaussC b x = cexp (-(b : ℂ) * (‖x‖ : ℂ) ^ 2) := by
  simp [gaussC, Complex.ofReal_exp]

lemma integrable_gaussC {b : ℝ} (hb : 0 < b) : Integrable (gaussC (V := V) b) := by
  have := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := V) (b := (b : ℂ)) (by simpa using hb) 0 0
  simp only [zero_mul, add_zero] at this
  exact this.congr (Eventually.of_forall fun x => (gaussC_eq b x).symm)

/-- **Fourier transform of a Gaussian** in the paper's convention. -/
theorem paperFT_gaussC {b : ℝ} (hb : 0 < b) (ξ : V) :
    paperFT (gaussC b) ξ = (((π / b) ^ (dimR V / 2) * rexp (-‖ξ‖ ^ 2 / (4 * b)) : ℝ) : ℂ) := by
  have h := GaussianFourier.integral_cexp_neg_mul_sq_norm_add (V := V) (b := (b : ℂ))
    (by simpa using hb) (-I) ξ
  rw [paperFT]
  have e1 : (fun t : V => cexp (-(⟪t, ξ⟫ : ℂ) * I) * gaussC b t) =
      fun t => cexp (-(b : ℂ) * (‖t‖ : ℂ) ^ 2 + -I * (⟪ξ, t⟫ : ℂ)) := by
    funext t
    rw [gaussC_eq, ← Complex.exp_add, real_inner_comm]
    ring_nf
  rw [e1, h]
  have e2 : (-I) ^ 2 * (‖ξ‖ : ℂ) ^ 2 / (4 * (b : ℂ)) = ((-‖ξ‖ ^ 2 / (4 * b) : ℝ) : ℂ) := by
    push_cast; ring_nf; rw [I_sq]; ring
  rw [e2, ← Complex.ofReal_exp, Complex.ofReal_mul]
  congr 1
  rw [← Complex.ofReal_div, Complex.ofReal_cpow (by positivity)]
  push_cast; rfl

/-- The coefficients `(-1)^j C(m,j)`. -/
def tcoef (m j : ℕ) : ℝ := (-1 : ℝ) ^ j * (m.choose j : ℝ)

/-- The test function `φ_m = ∑_j (-1)^j C(m,j) e^{-(1+j)|ω|²}`. -/
def testR (m : ℕ) (x : V) : ℝ := ∑ j ∈ Finset.range (m + 1), tcoef m j * rexp (-(1 + j) * ‖x‖ ^ 2)

/-- Its transform `∑_j (-1)^j C(m,j) (π/(1+j))^{d/2} e^{-|y|²/(4(1+j))}`. -/
def testHat (m : ℕ) (y : V) : ℝ :=
  ∑ j ∈ Finset.range (m + 1), tcoef m j * ((π / (1 + j)) ^ (dimR V / 2) * rexp (-‖y‖ ^ 2 / (4 * (1 + j))))

lemma testR_eq (m : ℕ) (x : V) : testR m x = rexp (-‖x‖ ^ 2) * (1 - rexp (-‖x‖ ^ 2)) ^ m := by
  rw [testR, show (1 : ℝ) - rexp (-‖x‖ ^ 2) = -rexp (-‖x‖ ^ 2) + 1 by ring, add_pow, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [neg_pow, one_pow, mul_one, ← Real.exp_natCast_mul, tcoef]
  have : rexp (-‖x‖ ^ 2) * rexp (j * -‖x‖ ^ 2) = rexp (-(1 + j) * ‖x‖ ^ 2) := by
    rw [← Real.exp_add]; ring_nf
  rw [← this]; ring

lemma testC_eq (m : ℕ) : (fun x : V => ((testR m x : ℝ) : ℂ)) =
    fun x => ∑ j ∈ Finset.range (m + 1), (tcoef m j : ℂ) * gaussC (1 + j) x := by
  funext x; simp [testR, gaussC]

lemma integrable_testC (m : ℕ) : Integrable (fun x : V => ((testR m x : ℝ) : ℂ)) := by
  rw [testC_eq]
  exact integrable_finsetSum _ fun j _ => (integrable_gaussC (by positivity)).const_mul _

lemma integrable_expmul {g : V → ℂ} (hg : Integrable g) (ξ : V) :
    Integrable (fun t => cexp (-(⟪t, ξ⟫ : ℂ) * I) * g t) :=
  hg.bdd_mul (c := 1) (by fun_prop) (Eventually.of_forall fun t => by rw [Complex.norm_exp]; simp)

/-- The transform of the test function. -/
theorem paperFT_testC (m : ℕ) (y : V) :
    paperFT (fun x : V => ((testR m x : ℝ) : ℂ)) y = ((testHat m y : ℝ) : ℂ) := by
  rw [testC_eq, paperFT]
  simp_rw [Finset.mul_sum]
  rw [integral_finsetSum _ fun j _ => ?_]
  · rw [testHat]; push_cast
    refine Finset.sum_congr rfl fun j _ => ?_
    have := paperFT_gaussC (V := V) (b := 1 + j) (by positivity) y
    rw [paperFT] at this
    simp_rw [mul_left_comm _ (tcoef m j : ℂ)]
    rw [integral_const_mul, this]; push_cast; ring
  · simp_rw [mul_left_comm _ (tcoef m j : ℂ)]
    exact (integrable_expmul (integrable_gaussC (by positivity)) y).const_mul _

/-- **Continuity** of the paper transform of an integrable function. -/
theorem continuous_paperFT {g : V → ℂ} (hg : Integrable g) : Continuous (paperFT g) := by
  unfold paperFT
  refine continuous_of_dominated (bound := fun t => ‖g t‖) (fun ξ => (integrable_expmul hg ξ).1)
    (fun ξ => Eventually.of_forall fun t => ?_) hg.norm (Eventually.of_forall fun t => by fun_prop)
  rw [norm_mul, Complex.norm_exp]; simp

/-- **Scaled Parseval identity.** -/
theorem paperFT_scaled_parseval {f φ : V → ℂ} (hf : Integrable f) (hφ : Integrable φ) (lam : ℝ) :
    ∫ η, paperFT f (lam • η) * φ η = ∫ t, f t * paperFT φ (lam • t) := by
  simp only [paperFT]
  have hint : Integrable (fun p : V × V => cexp (-(⟪p.2, lam • p.1⟫ : ℂ) * I) * f p.2 * φ p.1)
      (volume.prod volume) := by
    refine Integrable.mono' (hφ.norm.mul_prod hf.norm) ?_ (Eventually.of_forall fun p => ?_)
    · refine AEStronglyMeasurable.mul (AEStronglyMeasurable.mul ?_ hf.1.comp_snd) hφ.1.comp_fst
      exact (by fun_prop : Continuous fun p : V × V => cexp (-(⟪p.2, lam • p.1⟫ : ℂ) * I)).aestronglyMeasurable
    · simp only [norm_mul, Complex.norm_exp]; simp [mul_comm]
  calc ∫ η, (∫ t, cexp (-(⟪t, lam • η⟫ : ℂ) * I) * f t) * φ η
      = ∫ η, ∫ t, cexp (-(⟪t, lam • η⟫ : ℂ) * I) * f t * φ η := by
        congr 1; funext η; rw [integral_mul_const]
    _ = ∫ t, ∫ η, cexp (-(⟪t, lam • η⟫ : ℂ) * I) * f t * φ η := integral_integral_swap hint
    _ = ∫ t, f t * ∫ η, cexp (-(⟪η, lam • t⟫ : ℂ) * I) * φ η := by
        congr 1; funext t; rw [← integral_const_mul]; congr 1; funext η
        rw [inner_smul_right, inner_smul_right, real_inner_comm]; ring

/-! ### Polar integrals -/

/-- The surface constant `σ = d · vol(B₁)`. -/
def sphConst (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] : ℝ :=
  (Module.finrank ℝ V : ℝ) * volume.real (ball (0 : V) 1)

lemma sphConst_pos [Nontrivial V] : 0 < sphConst V := by
  unfold sphConst
  have h1 : (0 : ℝ) < Module.finrank ℝ V := by exact_mod_cast Module.finrank_pos
  have h2 : 0 < volume.real (ball (0 : V) 1) := by
    rw [measureReal_def]
    exact ENNReal.toReal_pos (measure_ball_pos volume 0 one_pos).ne' measure_ball_lt_top.ne
  positivity

/-- Polar coordinates for radial integrands. -/
lemma integral_radial [Nontrivial V] (f : ℝ → ℝ) :
    ∫ x : V, f ‖x‖ = sphConst V * ∫ r in Ioi (0 : ℝ), r ^ (Module.finrank ℝ V - 1) * f r := by
  rw [integral_fun_norm_addHaar volume f, sphConst, nsmul_eq_mul, smul_eq_mul, mul_assoc]
  rfl

lemma pow_pred_mul_rpow [Nontrivial V] {r : ℝ} (hr : 0 < r) (a : ℝ) :
    r ^ (Module.finrank ℝ V - 1) * r ^ a = r ^ (a + dimR V - 1) := by
  have h1 : 1 ≤ Module.finrank ℝ V := Module.finrank_pos
  rw [← rpow_natCast, ← rpow_add hr, Nat.cast_sub h1]
  congr 1; simp [dimR]; ring

/-- `∫ |x|^s e^{-c|x|²} dx = σ · c^{-(s+d)/2} Γ((s+d)/2) / 2`. -/
theorem integral_norm_rpow_gauss [Nontrivial V] {s c : ℝ} (hc : 0 < c) (hs : -dimR V < s) :
    ∫ x : V, ‖x‖ ^ s * rexp (-c * ‖x‖ ^ 2) =
      sphConst V * (c ^ (-(s + dimR V) / 2) * (1 / 2) * Real.Gamma ((s + dimR V) / 2)) := by
  rw [integral_radial (fun r => r ^ s * rexp (-c * r ^ 2))]
  congr 1
  have h := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := s + dimR V - 1) (b := c) two_pos
    (by linarith) hc
  rw [show s + dimR V - 1 + 1 = s + dimR V by ring] at h
  rw [← h]
  refine setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) => ?_
  rw [← mul_assoc, pow_pred_mul_rpow hr, rpow_two]

lemma integrable_norm_rpow_gauss [Nontrivial V] {s c : ℝ} (hc : 0 < c) (hs : -dimR V < s) :
    Integrable (fun x : V => ‖x‖ ^ s * rexp (-c * ‖x‖ ^ 2)) := by
  have := (integrable_fun_norm_addHaar (volume : Measure V) (f := fun r => r ^ s * rexp (-c * r ^ 2))).2
  refine this ?_
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 2) (s := s + dimR V - 1) (b := c)
    (by linarith) two_pos hc
  refine h.congr_fun (fun r (hr : 0 < r) => ?_) measurableSet_Ioi
  simp only [smul_eq_mul]
  rw [← mul_assoc, pow_pred_mul_rpow hr, rpow_two]

/-- `∫ |ω|^{-(d+s)} φ_m(ω) dω = σ · J_m(-s/2, 1) / 2`. -/
theorem integral_norm_rpow_test [Nontrivial V] (m : ℕ) (s : ℝ) :
    ∫ x : V, ‖x‖ ^ (-(dimR V + s)) * testR m x = sphConst V * (1 / 2 * gJ m (-s / 2) 1) := by
  simp_rw [testR_eq]
  rw [integral_radial (fun r => r ^ (-(dimR V + s)) * (rexp (-r ^ 2) * (1 - rexp (-r ^ 2)) ^ m))]
  congr 1
  have e : gJ m (-s / 2) 1 = ∫ r in Ioi (0 : ℝ), (|(2 : ℝ)| * r ^ ((2 : ℝ) - 1)) •
      gIntegrand m (-s / 2) 1 (r ^ (2 : ℝ)) := (integral_comp_rpow_Ioi _ two_ne_zero).symm
  rw [e, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) => ?_
  simp only [gIntegrand, smul_eq_mul]
  rw [← mul_assoc, pow_pred_mul_rpow hr, rpow_two, abs_two]
  have h1 : (r ^ 2) ^ (-s / 2 - 1) = r ^ (-s - 2) := by
    rw [← rpow_natCast, ← rpow_mul hr.le]; congr 1; push_cast; ring
  have h2 : r ^ ((2 : ℝ) - 1) * r ^ (-s - 2) = r ^ (-(dimR V + s) + dimR V - 1) := by
    rw [← rpow_add hr]; congr 1; ring
  rw [h1, ← h2, neg_one_mul]
  ring

lemma integrable_norm_rpow_test [Nontrivial V] {m : ℕ} {s : ℝ} (hm : s < 2 * m) :
    Integrable (fun x : V => ‖x‖ ^ (-(dimR V + s)) * testR m x) := by
  simp_rw [testR_eq]
  refine (integrable_fun_norm_addHaar (volume : Measure V)
    (f := fun r => r ^ (-(dimR V + s)) * (rexp (-r ^ 2) * (1 - rexp (-r ^ 2)) ^ m))).2 ?_
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 2) (s := 2 * m - s - 1) (b := 1)
    (by linarith) two_pos one_pos
  simp only [rpow_two, neg_mul, one_mul] at h
  refine h.mono' ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable (fun r (hr : 0 < r) => ?_) measurableSet_Ioi
    apply ContinuousAt.continuousWithinAt
    have : ContinuousAt (fun r : ℝ => r ^ (-(dimR V + s))) r :=
      continuousAt_id.rpow_const (Or.inl hr.ne')
    have hc : Continuous (fun r : ℝ => rexp (-r ^ 2) * (1 - rexp (-r ^ 2)) ^ m) :=
      (Real.continuous_exp.comp (continuous_id.pow 2).neg).mul
        ((continuous_const.sub (Real.continuous_exp.comp (continuous_id.pow 2).neg)).pow m)
    exact (continuousAt_id.pow _).smul (this.mul hc.continuousAt)
  · rw [ae_restrict_iff' measurableSet_Ioi]
    refine Eventually.of_forall fun r (hr : 0 < r) => ?_
    have h0 : 0 ≤ 1 - rexp (-r ^ 2) := one_sub_exp_neg_nonneg (by positivity)
    have hle : (1 - rexp (-r ^ 2)) ^ m ≤ (r ^ 2) ^ m := pow_le_pow_left₀ h0 one_sub_exp_neg_le m
    simp only [smul_eq_mul, Real.norm_eq_abs]
    rw [abs_of_nonneg (by positivity), ← mul_assoc, pow_pred_mul_rpow hr]
    calc r ^ (-(dimR V + s) + dimR V - 1) * (rexp (-r ^ 2) * (1 - rexp (-r ^ 2)) ^ m)
        ≤ r ^ (-(dimR V + s) + dimR V - 1) * (rexp (-r ^ 2) * (r ^ 2) ^ m) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_mul_of_nonneg_left hle (by positivity)
      _ = r ^ (2 * (m : ℝ) - s - 1) * rexp (-(r ^ 2)) := by
          rw [← pow_mul, ← rpow_natCast r (2 * m)]
          rw [show r ^ (2 * (m : ℝ) - s - 1) = r ^ (-(dimR V + s) + dimR V - 1) * r ^ ((2 * m : ℕ) : ℝ) by
            rw [← rpow_add hr]; congr 1; push_cast; ring]
          ring

end GaussianLean

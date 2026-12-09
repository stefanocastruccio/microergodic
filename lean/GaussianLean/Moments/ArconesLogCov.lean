import Mathlib
import GaussianLean.Moments.LaplaceFrullani

/-!
# Arcones' inequality for `log|X|²`, `log|Y|²` of a jointly Gaussian complex pair
(paper: proof of Lemma `lem:pilot`, "Stochastic part": "`|Cov(log E_k, log E_ℓ)| ≤ C(|r_{kℓ}| + |p_{kℓ}|)²`")

Let `ν` be the law on `ℂ × ℂ` of a centered jointly Gaussian pair `(X, Y)`: every `Re(aX) + Re(bY)` is `N(0, ·)`.
Write `V(a) = E Re(aX)²`, `W(b) = E Re(bY)²`, `C(a,b) = E Re(aX)Re(bY)` and assume
`V(a) ≥ l₁|a|²`, `W(b) ≥ l₂|b|²`, `|C(a,b)| ≤ κ|a||b|`, `4κ² ≤ l₁l₂`. Then (`abs_cov_log_le`)

`|Cov(log|X|², log|Y|²)| ≤ 8κ²/(l₁l₂)`.

**Proof** (replacing the Hermite expansion of Arcones' Lemma 1 by a Laplace transform):
* Frullani, `log q = ∫_0^∞ (e^{-s} - e^{-sq}) ds/s`, and Fubini give
  `Cov(log|X|², log|Y|²) = ∫∫_{(0,∞)²} Cov(e^{-s|X|²}, e^{-t|Y|²}) ds dt/(st)`;
* `e^{-s|x|²} = E_p cos(√(2s) Re(p̃x))` with `p ~ N(0, I₂)` (`integral_cos_stdC`), and for the Gaussian pair
  `E cos(A)cos(B) - E cos A E cos B = e^{-(V+W)/2}(cosh C - 1)` with `A = Re(aX)`, `B = Re(bY)`, `a = √(2s)p̃`,
  `b = √(2t)q̃`;
* `cosh C - 1 ≤ (C²/2)e^{|C|}` and `|C| ≤ (V + W)/4` give the bound `2stκ²|p|²|q|²e^{-sl₁|p|²/2}e^{-tl₂|q|²/2}`,
  whose `ds dt/(st)` integral is `8κ²/(l₁l₂)` (`∫_0^∞ |p|²e^{-sλ|p|²/2} ds = 2/λ`).
-/

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology

namespace GaussianLean

set_option linter.unusedSectionVars false

section Pair

variable {ν : Measure (ℂ × ℂ)} [IsProbabilityMeasure ν]

/-- `Re(aX) + Re(bY)`. -/
def linP (a b : ℂ) (z : ℂ × ℂ) : ℝ := (a * z.1).re + (b * z.2).re

lemma continuous_linP (a b : ℂ) : Continuous (linP a b) := by unfold linP; fun_prop

lemma abs_re_mul_le (a z : ℂ) : |(a * z).re| ≤ ‖a‖ * ‖z‖ :=
  (Complex.abs_re_le_norm _).trans (by rw [norm_mul])

/-- The hypothesis: `(X, Y)` centered jointly Gaussian with `X, Y ∈ L²`. -/
structure GaussPair (ν : Measure (ℂ × ℂ)) : Prop where
  law : ∀ a b : ℂ, ν.map (linP a b) = gaussianReal 0 (∫ z, linP a b z ^ 2 ∂ν).toNNReal
  int1 : Integrable (fun z : ℂ × ℂ => ‖z.1‖ ^ 2) ν
  int2 : Integrable (fun z : ℂ × ℂ => ‖z.2‖ ^ 2) ν

namespace GaussPair

variable (H : GaussPair ν)
include H

lemma integral_cos (a b : ℂ) : ∫ z, Real.cos (linP a b z) ∂ν = Real.exp (-(∫ z, linP a b z ^ 2 ∂ν) / 2) := by
  have hm : Measurable (linP a b) := (continuous_linP a b).measurable
  have h := integral_map (μ := ν) hm.aemeasurable (f := Real.cos) Real.continuous_cos.aestronglyMeasurable
  rw [H.law a b] at h
  rw [← h]
  have := integral_cos_mul_gaussianReal (∫ z, linP a b z ^ 2 ∂ν).toNNReal 1
  simp only [one_mul, one_pow, mul_one] at this
  rw [this, Real.coe_toNNReal _ (integral_nonneg fun z => sq_nonneg _)]

lemma integrable_re_sq (a : ℂ) : Integrable (fun z : ℂ × ℂ => (a * z.1).re ^ 2) ν := by
  refine (H.int1.const_mul (‖a‖ ^ 2)).mono' (by fun_prop) (Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs, abs_pow, ← mul_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_re_mul_le a z.1) 2

lemma integrable_re_sq' (b : ℂ) : Integrable (fun z : ℂ × ℂ => (b * z.2).re ^ 2) ν := by
  refine (H.int2.const_mul (‖b‖ ^ 2)).mono' (by fun_prop) (Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs, abs_pow, ← mul_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_re_mul_le b z.2) 2

lemma integrable_re_mul (a b : ℂ) : Integrable (fun z : ℂ × ℂ => (a * z.1).re * (b * z.2).re) ν := by
  refine ((H.integrable_re_sq a).add (H.integrable_re_sq' b)).mono' (by fun_prop)
    (Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs, abs_mul, Pi.add_apply]
  nlinarith [sq_nonneg (|(a * z.1).re| - |(b * z.2).re|), sq_abs (a * z.1).re, sq_abs (b * z.2).re]

/-- `E(Re(aX) + Re(bY))² = V(a) + 2C(a,b) + W(b)`. -/
lemma integral_linP_sq (a b : ℂ) : ∫ z, linP a b z ^ 2 ∂ν =
    ∫ z, (a * z.1).re ^ 2 ∂ν + 2 * ∫ z, (a * z.1).re * (b * z.2).re ∂ν + ∫ z, (b * z.2).re ^ 2 ∂ν := by
  have e : (fun z => linP a b z ^ 2) = fun z => ((a * z.1).re ^ 2 + 2 * ((a * z.1).re * (b * z.2).re)) +
      (b * z.2).re ^ 2 := by funext z; unfold linP; ring
  rw [e]
  have h1 := integral_add (μ := ν) (f := fun z : ℂ × ℂ => (a * z.1).re ^ 2 + 2 * ((a * z.1).re * (b * z.2).re))
    (g := fun z => (b * z.2).re ^ 2) ((H.integrable_re_sq a).add ((H.integrable_re_mul a b).const_mul 2))
    (H.integrable_re_sq' b)
  have h2 := integral_add (μ := ν) (f := fun z : ℂ × ℂ => (a * z.1).re ^ 2)
    (g := fun z => 2 * ((a * z.1).re * (b * z.2).re)) (H.integrable_re_sq a)
    ((H.integrable_re_mul a b).const_mul 2)
  rw [h1, h2, integral_const_mul]

/-- `E cos(Re aX) cos(Re bY) = e^{-(V+W)/2} cosh C`. -/
lemma integral_cos_mul_cos (a b : ℂ) :
    ∫ z, Real.cos (a * z.1).re * Real.cos (b * z.2).re ∂ν =
      Real.exp (-(∫ z, (a * z.1).re ^ 2 ∂ν + ∫ z, (b * z.2).re ^ 2 ∂ν) / 2) *
        Real.cosh (∫ z, (a * z.1).re * (b * z.2).re ∂ν) := by
  set V := ∫ z, (a * z.1).re ^ 2 ∂ν
  set W := ∫ z, (b * z.2).re ^ 2 ∂ν
  set C := ∫ z, (a * z.1).re * (b * z.2).re ∂ν
  have e : (fun z : ℂ × ℂ => Real.cos (a * z.1).re * Real.cos (b * z.2).re) =
      fun z => (Real.cos (linP a b z) + Real.cos (linP a (-b) z)) / 2 := by
    funext z; unfold linP
    rw [Real.cos_add, show ((-b) * z.2).re = -(b * z.2).re by simp, Real.cos_add, Real.cos_neg, Real.sin_neg]
    ring
  have i1 : Integrable (fun z => Real.cos (linP a b z)) ν :=
    Integrable.of_bound (Real.continuous_cos.comp (continuous_linP a b)).aestronglyMeasurable 1
      (Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact abs_cos_le_one _)
  have i2 : Integrable (fun z => Real.cos (linP a (-b) z)) ν :=
    Integrable.of_bound (Real.continuous_cos.comp (continuous_linP a (-b))).aestronglyMeasurable 1
      (Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact abs_cos_le_one _)
  rw [e, integral_div, integral_add i1 i2, H.integral_cos, H.integral_cos, H.integral_linP_sq,
    H.integral_linP_sq]
  have h1 : ∫ z, ((-b) * z.2).re ^ 2 ∂ν = W := by
    simp only [W, neg_mul, Complex.neg_re, neg_sq]
  have h2 : ∫ z, (a * z.1).re * ((-b) * z.2).re ∂ν = -C := by
    simp only [neg_mul, Complex.neg_re, mul_neg, integral_neg, C]
  rw [h1, h2, Real.cosh_eq]
  have e1 : -(V + 2 * C + W) / 2 = -(V + W) / 2 + -C := by ring
  have e2 : -(V + 2 * -C + W) / 2 = -(V + W) / 2 + C := by ring
  rw [e1, e2, Real.exp_add, Real.exp_add]; ring

/-- `E cos(Re aX) = e^{-V/2}`. -/
lemma integral_cos_fst (a : ℂ) :
    ∫ z, Real.cos (a * z.1).re ∂ν = Real.exp (-(∫ z, (a * z.1).re ^ 2 ∂ν) / 2) := by
  have := H.integral_cos a 0
  simpa [linP] using this

lemma integral_cos_snd (b : ℂ) :
    ∫ z, Real.cos (b * z.2).re ∂ν = Real.exp (-(∫ z, (b * z.2).re ^ 2 ∂ν) / 2) := by
  have := H.integral_cos 0 b
  simpa [linP] using this

end GaussPair

/-! ### The Laplace covariance -/

/-- `a = √(2s) p̃`. -/
noncomputable def aS (s : ℝ) (p : ℝ × ℝ) : ℂ := ((Real.sqrt (2 * s) : ℝ) : ℂ) * toC p

@[fun_prop] lemma continuous_aS (s : ℝ) : Continuous (aS s) := by
  unfold aS; exact continuous_const.mul continuous_toC

lemma norm_aS_sq {s : ℝ} (hs : 0 ≤ s) (p : ℝ × ℝ) : ‖aS s p‖ ^ 2 = 2 * s * ‖toC p‖ ^ 2 := by
  rw [aS, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (by linarith)]

lemma exp_eq_integral_cos {s : ℝ} (hs : 0 ≤ s) (x : ℂ) :
    Real.exp (-(s * ‖x‖ ^ 2)) = ∫ p, Real.cos (aS s p * x).re ∂stdG := by
  have h := integral_cos_stdC (Real.sqrt (2 * s)) x
  have e : ∀ p, (aS s p * x).re = Real.sqrt (2 * s) * (toC p * x).re := by
    intro p; rw [aS, mul_assoc, Complex.re_ofReal_mul]
  simp_rw [e, h, Real.sq_sqrt (by linarith : (0:ℝ) ≤ 2 * s)]
  congr 1; ring

/-- The Laplace covariance `Cov(e^{-s|X|²}, e^{-t|Y|²})`. -/
noncomputable def lapCov (ν : Measure (ℂ × ℂ)) (s t : ℝ) : ℝ :=
  ∫ z, Real.exp (-(s * ‖z.1‖ ^ 2)) * Real.exp (-(t * ‖z.2‖ ^ 2)) ∂ν -
    (∫ z, Real.exp (-(s * ‖z.1‖ ^ 2)) ∂ν) * ∫ z, Real.exp (-(t * ‖z.2‖ ^ 2)) ∂ν

/-- The integrand `e^{-(V+W)/2}(cosh C - 1)`. -/
noncomputable def kfun (ν : Measure (ℂ × ℂ)) (a b : ℂ) : ℝ :=
  Real.exp (-(∫ z, (a * z.1).re ^ 2 ∂ν + ∫ z, (b * z.2).re ^ 2 ∂ν) / 2) *
    (Real.cosh (∫ z, (a * z.1).re * (b * z.2).re ∂ν) - 1)

lemma abs_cos_mul_cos_le (x y : ℝ) : ‖Real.cos x * Real.cos y‖ ≤ 1 := by
  rw [Real.norm_eq_abs, abs_mul]
  nlinarith [abs_cos_le_one x, abs_cos_le_one y, abs_nonneg (Real.cos x), abs_nonneg (Real.cos y)]

/-- `cos Re(aX)`, `a = √(2s)p̃`. -/
noncomputable def cosA (s : ℝ) (p : ℝ × ℝ) (z : ℂ × ℂ) : ℝ := Real.cos (aS s p * z.1).re

/-- `cos Re(bY)`, `b = √(2t)q̃`. -/
noncomputable def cosB (t : ℝ) (q : ℝ × ℝ) (z : ℂ × ℂ) : ℝ := Real.cos (aS t q * z.2).re

lemma continuous_cosA (s : ℝ) : Continuous fun x : (ℂ × ℂ) × (ℝ × ℝ) => cosA s x.2 x.1 :=
  Real.continuous_cos.comp (Complex.continuous_re.comp
    (((continuous_aS s).comp continuous_snd).mul (continuous_fst.comp continuous_fst)))

lemma continuous_cosB (t : ℝ) : Continuous fun x : (ℂ × ℂ) × (ℝ × ℝ) => cosB t x.2 x.1 :=
  Real.continuous_cos.comp (Complex.continuous_re.comp
    (((continuous_aS t).comp continuous_snd).mul (continuous_snd.comp continuous_fst)))

namespace GaussPair

variable (H : GaussPair ν)
include H

/-- **`Cov(e^{-s|X|²}, e^{-t|Y|²}) = ∫∫ e^{-(V+W)/2}(cosh C - 1) dG(p) dG(q)`**. -/
theorem lapCov_eq {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    lapCov ν s t = ∫ pq, kfun ν (aS s pq.1) (aS t pq.2) ∂(stdG.prod stdG) := by
  have cA : Continuous fun x : (ℂ × ℂ) × (ℝ × ℝ) => cosA s x.2 x.1 := continuous_cosA s
  have cB : Continuous fun x : (ℂ × ℂ) × (ℝ × ℝ) => cosB t x.2 x.1 := continuous_cosB t
  have bA : ∀ x : (ℂ × ℂ) × (ℝ × ℝ), ‖cosA s x.2 x.1‖ ≤ 1 := fun x => by
    rw [Real.norm_eq_abs]; exact abs_cos_le_one _
  have bB : ∀ x : (ℂ × ℂ) × (ℝ × ℝ), ‖cosB t x.2 x.1‖ ≤ 1 := fun x => by
    rw [Real.norm_eq_abs]; exact abs_cos_le_one _
  -- the three swaps
  have iA : Integrable (fun x : (ℂ × ℂ) × (ℝ × ℝ) => cosA s x.2 x.1) (ν.prod stdG) :=
    Integrable.of_bound cA.aestronglyMeasurable 1 (Eventually.of_forall bA)
  have iB : Integrable (fun x : (ℂ × ℂ) × (ℝ × ℝ) => cosB t x.2 x.1) (ν.prod stdG) :=
    Integrable.of_bound cB.aestronglyMeasurable 1 (Eventually.of_forall bB)
  have cAB : Continuous fun x : (ℂ × ℂ) × ((ℝ × ℝ) × (ℝ × ℝ)) => cosA s x.2.1 x.1 * cosB t x.2.2 x.1 := by
    unfold cosA cosB; fun_prop
  have iAB : Integrable (fun x : (ℂ × ℂ) × ((ℝ × ℝ) × (ℝ × ℝ)) => cosA s x.2.1 x.1 * cosB t x.2.2 x.1)
      (ν.prod (stdG.prod stdG)) := by
    refine Integrable.of_bound cAB.aestronglyMeasurable 1 (Eventually.of_forall fun x => ?_)
    unfold cosA cosB; exact abs_cos_mul_cos_le _ _
  have sA : ∫ z, Real.exp (-(s * ‖z.1‖ ^ 2)) ∂ν = ∫ p, ∫ z, cosA s p z ∂ν ∂stdG := by
    simp_rw [exp_eq_integral_cos hs]
    exact integral_integral_swap (f := fun z p => cosA s p z) iA
  have sB : ∫ z, Real.exp (-(t * ‖z.2‖ ^ 2)) ∂ν = ∫ q, ∫ z, cosB t q z ∂ν ∂stdG := by
    simp_rw [exp_eq_integral_cos ht]
    exact integral_integral_swap (f := fun z q => cosB t q z) iB
  have sAB : ∫ z, Real.exp (-(s * ‖z.1‖ ^ 2)) * Real.exp (-(t * ‖z.2‖ ^ 2)) ∂ν =
      ∫ pq, ∫ z, cosA s pq.1 z * cosB t pq.2 z ∂ν ∂(stdG.prod stdG) := by
    have e : ∀ z : ℂ × ℂ, Real.exp (-(s * ‖z.1‖ ^ 2)) * Real.exp (-(t * ‖z.2‖ ^ 2)) =
        ∫ pq, cosA s pq.1 z * cosB t pq.2 z ∂(stdG.prod stdG) := by
      intro z
      rw [exp_eq_integral_cos hs, exp_eq_integral_cos ht]
      exact (integral_prod_mul (fun p => cosA s p z) (fun q => cosB t q z)).symm
    rw [integral_congr_ae (Eventually.of_forall e)]
    have hsw := integral_integral_swap (f := fun (z : ℂ × ℂ) (pq : (ℝ × ℝ) × (ℝ × ℝ)) =>
      cosA s pq.1 z * cosB t pq.2 z) iAB
    exact hsw
  -- the inner integrals
  have hA : ∀ p, ∫ z, cosA s p z ∂ν = Real.exp (-(∫ z, (aS s p * z.1).re ^ 2 ∂ν) / 2) :=
    fun p => H.integral_cos_fst _
  have hB : ∀ q, ∫ z, cosB t q z ∂ν = Real.exp (-(∫ z, (aS t q * z.2).re ^ 2 ∂ν) / 2) :=
    fun q => H.integral_cos_snd _
  have hAB : ∀ pq : (ℝ × ℝ) × (ℝ × ℝ), ∫ z, cosA s pq.1 z * cosB t pq.2 z ∂ν =
      Real.exp (-(∫ z, (aS s pq.1 * z.1).re ^ 2 ∂ν + ∫ z, (aS t pq.2 * z.2).re ^ 2 ∂ν) / 2) *
        Real.cosh (∫ z, (aS s pq.1 * z.1).re * (aS t pq.2 * z.2).re ∂ν) :=
    fun pq => H.integral_cos_mul_cos _ _
  have iiA : Integrable (fun p => ∫ z, cosA s p z ∂ν) stdG := iA.integral_prod_right
  have iiB : Integrable (fun q => ∫ z, cosB t q z ∂ν) stdG := iB.integral_prod_right
  have iiAB : Integrable (fun pq : (ℝ × ℝ) × (ℝ × ℝ) => ∫ z, cosA s pq.1 z * cosB t pq.2 z ∂ν) (stdG.prod stdG) :=
    iAB.integral_prod_right
  unfold lapCov
  rw [sA, sB, sAB, ← integral_prod_mul (fun p => ∫ z, cosA s p z ∂ν) (fun q => ∫ z, cosB t q z ∂ν),
    ← integral_sub iiAB (iiA.mul_prod iiB)]
  refine integral_congr_ae (Eventually.of_forall fun pq => ?_)
  simp only
  rw [hAB, hA, hB, kfun, ← Real.exp_add]
  ring_nf

end GaussPair

/-- **The pointwise bound**: `0 ≤ e^{-(V+W)/2}(cosh C - 1) ≤ (κ²|a|²|b|²/2) e^{-(l₁|a|² + l₂|b|²)/4}`. -/
lemma kfun_bounds {l₁ l₂ κ : ℝ} (hl₁ : 0 < l₁) (hl₂ : 0 < l₂) (hκ : 0 ≤ κ) (h4 : 4 * κ ^ 2 ≤ l₁ * l₂)
    (hV : ∀ a : ℂ, l₁ * ‖a‖ ^ 2 ≤ ∫ z, (a * z.1).re ^ 2 ∂ν)
    (hW : ∀ b : ℂ, l₂ * ‖b‖ ^ 2 ≤ ∫ z, (b * z.2).re ^ 2 ∂ν)
    (hC : ∀ a b : ℂ, |∫ z, (a * z.1).re * (b * z.2).re ∂ν| ≤ κ * ‖a‖ * ‖b‖) (a b : ℂ) :
    0 ≤ kfun ν a b ∧
      kfun ν a b ≤ κ ^ 2 * ‖a‖ ^ 2 * ‖b‖ ^ 2 / 2 * Real.exp (-(l₁ * ‖a‖ ^ 2 + l₂ * ‖b‖ ^ 2) / 4) := by
  set V := ∫ z, (a * z.1).re ^ 2 ∂ν
  set W := ∫ z, (b * z.2).re ^ 2 ∂ν
  set C := ∫ z, (a * z.1).re * (b * z.2).re ∂ν
  have hc1 : 0 ≤ Real.cosh C - 1 := by linarith [Real.one_le_cosh C]
  refine ⟨mul_nonneg (Real.exp_pos _).le hc1, ?_⟩
  set x := ‖a‖
  set y := ‖b‖
  have hx : 0 ≤ x := norm_nonneg a
  have hy : 0 ≤ y := norm_nonneg b
  -- `4κxy ≤ l₁x² + l₂y²`
  have hamgm : 4 * (κ * x * y) ≤ l₁ * x ^ 2 + l₂ * y ^ 2 := by
    have h1 : (4 * (κ * x * y)) ^ 2 ≤ (l₁ * x ^ 2 + l₂ * y ^ 2) ^ 2 := by
      have : (4 * (κ * x * y)) ^ 2 = 4 * κ ^ 2 * (4 * x ^ 2 * y ^ 2) := by ring
      rw [this]
      nlinarith [sq_nonneg (l₁ * x ^ 2 - l₂ * y ^ 2), mul_nonneg (sq_nonneg x) (sq_nonneg y)]
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 h1
  have hCabs : |C| ≤ (V + W) / 4 := by
    have := hC a b
    have := hV a
    have := hW b
    linarith
  have hcosh := cosh_sub_one_le C
  have hC2 : C ^ 2 ≤ κ ^ 2 * x ^ 2 * y ^ 2 := by
    have h := hC a b
    have : C ^ 2 = |C| ^ 2 := (sq_abs C).symm
    rw [this]
    calc |C| ^ 2 ≤ (κ * x * y) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h 2
      _ = _ := by ring
  unfold kfun
  calc Real.exp (-(V + W) / 2) * (Real.cosh C - 1)
      ≤ Real.exp (-(V + W) / 2) * (C ^ 2 / 2 * Real.exp |C|) :=
        mul_le_mul_of_nonneg_left hcosh (Real.exp_pos _).le
    _ = C ^ 2 / 2 * Real.exp (-(V + W) / 2 + |C|) := by rw [Real.exp_add]; ring
    _ ≤ (κ ^ 2 * x ^ 2 * y ^ 2) / 2 * Real.exp (-(l₁ * x ^ 2 + l₂ * y ^ 2) / 4) := by
        refine mul_le_mul (by linarith) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (by positivity)
        have := hV a
        have := hW b
        linarith
    _ = _ := by ring

end Pair

/-! ### Frullani's representation of the covariance -/

section Frullani

variable {ν : Measure (ℂ × ℂ)} [IsProbabilityMeasure ν]

/-- `μ₀ = Lebesgue on (0, ∞)`. -/
noncomputable abbrev μ₀ : Measure ℝ := volume.restrict (Ioi 0)

lemma sub_mul_sub_integral {f g : ℂ × ℂ → ℝ} (hf : Integrable f ν) (hg : Integrable g ν)
    (hfg : Integrable (fun z => f z * g z) ν) (c₁ c₂ : ℝ) :
    ∫ z, (c₁ - f z) * (c₂ - g z) ∂ν - (∫ z, (c₁ - f z) ∂ν) * ∫ z, (c₂ - g z) ∂ν =
      ∫ z, f z * g z ∂ν - (∫ z, f z ∂ν) * ∫ z, g z ∂ν := by
  have i1 : Integrable (fun z => c₁ - f z) ν := (integrable_const _).sub hf
  have i2 : Integrable (fun z => c₂ - g z) ν := (integrable_const _).sub hg
  have e : (fun z => (c₁ - f z) * (c₂ - g z)) = fun z => (c₁ * c₂ - c₁ * g z) + (f z * g z - c₂ * f z) := by
    funext z; ring
  have j1 : Integrable (fun z => c₁ * c₂ - c₁ * g z) ν := (integrable_const _).sub (hg.const_mul _)
  have j2 : Integrable (fun z => f z * g z - c₂ * f z) ν := hfg.sub (hf.const_mul _)
  have k0 : ∫ z, (c₁ - f z) * (c₂ - g z) ∂ν = ∫ z, (c₁ * c₂ - c₁ * g z) ∂ν + ∫ z, (f z * g z - c₂ * f z) ∂ν := by
    rw [e]; exact integral_add j1 j2
  have k1 : ∫ z, (c₁ * c₂ - c₁ * g z) ∂ν = c₁ * c₂ - c₁ * ∫ z, g z ∂ν := by
    rw [integral_sub (integrable_const _) (hg.const_mul _), integral_const, integral_const_mul]; simp
  have k2 : ∫ z, (f z * g z - c₂ * f z) ∂ν = ∫ z, f z * g z ∂ν - c₂ * ∫ z, f z ∂ν := by
    rw [integral_sub hfg (hf.const_mul _), integral_const_mul]
  have k3 : ∫ z, (c₁ - f z) ∂ν = c₁ - ∫ z, f z ∂ν := by
    rw [integral_sub (integrable_const _) hf, integral_const]; simp
  have k4 : ∫ z, (c₂ - g z) ∂ν = c₂ - ∫ z, g z ∂ν := by
    rw [integral_sub (integrable_const _) hg, integral_const]; simp
  rw [k0, k1, k2, k3, k4]; ring

lemma integrable_exp_neg_norm_sq (s : ℝ) (hs : 0 ≤ s) (i : ℂ × ℂ → ℂ) (hi : Continuous i) :
    Integrable (fun z => Real.exp (-(s * ‖i z‖ ^ 2))) ν :=
  Integrable.of_bound (by fun_prop) 1 (Eventually.of_forall fun z => by
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg ‖i z‖]))

/-- `(e^{-s} - e^{-s|X|²})/s`. -/
noncomputable def hOne (z : ℂ × ℂ) (s : ℝ) : ℝ := frulF s (‖z.1‖ ^ 2)

/-- `(e^{-t} - e^{-t|Y|²})/t`. -/
noncomputable def hTwo (z : ℂ × ℂ) (t : ℝ) : ℝ := frulF t (‖z.2‖ ^ 2)

/-- The product. -/
noncomputable def hPr (z : ℂ × ℂ) (st : ℝ × ℝ) : ℝ := hOne z st.1 * hTwo z st.2

lemma measurable_hOne : Measurable (Function.uncurry hOne) := by
  have : Function.uncurry hOne = fun x : (ℂ × ℂ) × ℝ => frulF x.2 (‖x.1.1‖ ^ 2) := rfl
  rw [this]; unfold frulF; fun_prop

lemma measurable_hTwo : Measurable (Function.uncurry hTwo) := by
  have : Function.uncurry hTwo = fun x : (ℂ × ℂ) × ℝ => frulF x.2 (‖x.1.2‖ ^ 2) := rfl
  rw [this]; unfold frulF; fun_prop

lemma measurable_hPr : Measurable (Function.uncurry hPr) := by
  have : Function.uncurry hPr = fun x : (ℂ × ℂ) × (ℝ × ℝ) =>
      frulF x.2.1 (‖x.1.1‖ ^ 2) * frulF x.2.2 (‖x.1.2‖ ^ 2) := rfl
  rw [this]; unfold frulF; fun_prop

/-- **Frullani's representation**:
`Cov(log|X|², log|Y|²) = ∫∫_{(0,∞)²} Cov(e^{-s|X|²}, e^{-t|Y|²}) ds dt/(st)`. -/
theorem cov_log_eq (h1 : ∀ᵐ z ∂ν, z.1 ≠ 0) (h2 : ∀ᵐ z ∂ν, z.2 ≠ 0)
    (hF : MemLp (fun z : ℂ × ℂ => Real.log (‖z.1‖ ^ 2)) 2 ν)
    (hG : MemLp (fun z : ℂ × ℂ => Real.log (‖z.2‖ ^ 2)) 2 ν) :
    cov[fun z : ℂ × ℂ => Real.log (‖z.1‖ ^ 2), fun z => Real.log (‖z.2‖ ^ 2); ν] =
      ∫ st, lapCov ν st.1 st.2 / (st.1 * st.2) ∂(μ₀.prod μ₀) := by
  have hq1 : ∀ᵐ z ∂ν, 0 < ‖z.1‖ ^ 2 := h1.mono fun z hz => by positivity
  have hq2 : ∀ᵐ z ∂ν, 0 < ‖z.2‖ ^ 2 := h2.mono fun z hz => by positivity
  have mH1 : Measurable (Function.uncurry hOne) := measurable_hOne
  have mH2 : Measurable (Function.uncurry hTwo) := measurable_hTwo
  have mH : Measurable (Function.uncurry hPr) := measurable_hPr
  have iH1 : Integrable (Function.uncurry hOne) (ν.prod μ₀) := by
    rw [integrable_prod_iff mH1.aestronglyMeasurable]
    refine ⟨hq1.mono fun z hz => ?_, ?_⟩
    · show IntegrableOn (fun s => frulF s (‖z.1‖ ^ 2)) (Ioi 0)
      exact integrableOn_frulF hz
    refine (hF.integrable one_le_two).abs.congr (hq1.mono fun z hz => ?_)
    simp only [Function.uncurry, Real.norm_eq_abs, hOne]
    rw [integral_abs_frulF hz]
  have iH2 : Integrable (Function.uncurry hTwo) (ν.prod μ₀) := by
    rw [integrable_prod_iff mH2.aestronglyMeasurable]
    refine ⟨hq2.mono fun z hz => ?_, ?_⟩
    · show IntegrableOn (fun s => frulF s (‖z.2‖ ^ 2)) (Ioi 0)
      exact integrableOn_frulF hz
    refine (hG.integrable one_le_two).abs.congr (hq2.mono fun z hz => ?_)
    simp only [Function.uncurry, Real.norm_eq_abs, hTwo]
    rw [integral_abs_frulF hz]
  have iFG : Integrable (fun z => |Real.log (‖z.1‖ ^ 2)| * |Real.log (‖z.2‖ ^ 2)|) ν := by
    exact hF.abs.integrable_mul hG.abs
  have iH : Integrable (Function.uncurry hPr) (ν.prod (μ₀.prod μ₀)) := by
    rw [integrable_prod_iff mH.aestronglyMeasurable]
    refine ⟨(hq1.and hq2).mono fun z hz => ?_, ?_⟩
    · show Integrable (fun st : ℝ × ℝ => frulF st.1 (‖z.1‖ ^ 2) * frulF st.2 (‖z.2‖ ^ 2)) (μ₀.prod μ₀)
      exact (integrableOn_frulF hz.1).mul_prod (integrableOn_frulF hz.2)
    refine iFG.congr ((hq1.and hq2).mono fun z hz => ?_)
    simp only [Function.uncurry, hPr, norm_mul, Real.norm_eq_abs, hOne, hTwo]
    rw [integral_prod_mul (fun s => |frulF s (‖z.1‖ ^ 2)|) (fun t => |frulF t (‖z.2‖ ^ 2)|),
      integral_abs_frulF hz.1, integral_abs_frulF hz.2]
  -- the three Fubini identities
  have eFG : ∫ z, Real.log (‖z.1‖ ^ 2) * Real.log (‖z.2‖ ^ 2) ∂ν = ∫ st, ∫ z, hPr z st ∂ν ∂(μ₀.prod μ₀) := by
    rw [← integral_integral_swap iH]
    refine integral_congr_ae ((hq1.and hq2).mono fun z hz => ?_)
    simp only [hPr, hOne, hTwo]
    rw [integral_prod_mul (fun s => frulF s (‖z.1‖ ^ 2)) (fun t => frulF t (‖z.2‖ ^ 2)),
      integral_frulF hz.1, integral_frulF hz.2]
  have eF : ∫ z, Real.log (‖z.1‖ ^ 2) ∂ν = ∫ s, ∫ z, hOne z s ∂ν ∂μ₀ := by
    rw [← integral_integral_swap iH1]
    refine integral_congr_ae (hq1.mono fun z hz => ?_)
    simp only [hOne]; rw [integral_frulF hz]
  have eG : ∫ z, Real.log (‖z.2‖ ^ 2) ∂ν = ∫ s, ∫ z, hTwo z s ∂ν ∂μ₀ := by
    rw [← integral_integral_swap iH2]
    refine integral_congr_ae (hq2.mono fun z hz => ?_)
    simp only [hTwo]; rw [integral_frulF hz]
  have i1 : Integrable (fun s => ∫ z, hOne z s ∂ν) μ₀ := iH1.integral_prod_right
  have i2 : Integrable (fun s => ∫ z, hTwo z s ∂ν) μ₀ := iH2.integral_prod_right
  have i12 : Integrable (fun st : ℝ × ℝ => ∫ z, hPr z st ∂ν) (μ₀.prod μ₀) := iH.integral_prod_right
  rw [covariance_eq_sub hF hG]
  change ∫ z, Real.log (‖z.1‖ ^ 2) * Real.log (‖z.2‖ ^ 2) ∂ν - (∫ z, Real.log (‖z.1‖ ^ 2) ∂ν) * ∫ z, Real.log (‖z.2‖ ^ 2) ∂ν = _
  rw [eFG, eF, eG, ← integral_prod_mul (fun s => ∫ z, hOne z s ∂ν) (fun t => ∫ z, hTwo z t ∂ν),
    ← integral_sub i12 (i1.mul_prod i2)]
  -- pointwise on `(0,∞)²`
  have hae : ∀ᵐ st ∂(μ₀.prod μ₀), 0 < st.1 ∧ 0 < st.2 := by
    rw [Measure.prod_restrict, ae_restrict_iff' (measurableSet_Ioi.prod measurableSet_Ioi)]
    exact Eventually.of_forall fun st hst => ⟨hst.1, hst.2⟩
  refine integral_congr_ae (hae.mono fun st hst => ?_)
  obtain ⟨hs, ht⟩ := hst
  set s := st.1
  set t := st.2
  have e1 : ∀ z : ℂ × ℂ, hOne z s = (Real.exp (-s) - Real.exp (-(s * ‖z.1‖ ^ 2))) / s := fun z => rfl
  have e2 : ∀ z : ℂ × ℂ, hTwo z t = (Real.exp (-t) - Real.exp (-(t * ‖z.2‖ ^ 2))) / t := fun z => rfl
  have ie1 := integrable_exp_neg_norm_sq (ν := ν) s hs.le Prod.fst continuous_fst
  have ie2 := integrable_exp_neg_norm_sq (ν := ν) t ht.le Prod.snd continuous_snd
  have ie12 : Integrable (fun z : ℂ × ℂ => Real.exp (-(s * ‖z.1‖ ^ 2)) * Real.exp (-(t * ‖z.2‖ ^ 2))) ν :=
    Integrable.of_bound (by fun_prop) 1 (Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs, abs_of_pos (by positivity), ← Real.exp_add]
      exact Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg ‖z.1‖, sq_nonneg ‖z.2‖]))
  have key := sub_mul_sub_integral ie1 ie2 ie12 (Real.exp (-s)) (Real.exp (-t))
  show ∫ z, hOne z s * hTwo z t ∂ν - (∫ z, hOne z s ∂ν) * ∫ z, hTwo z t ∂ν = lapCov ν s t / (s * t)
  simp_rw [e1, e2]
  rw [show (fun z : ℂ × ℂ => (Real.exp (-s) - Real.exp (-(s * ‖z.1‖ ^ 2))) / s *
      ((Real.exp (-t) - Real.exp (-(t * ‖z.2‖ ^ 2))) / t)) = fun z =>
      (Real.exp (-s) - Real.exp (-(s * ‖z.1‖ ^ 2))) * (Real.exp (-t) - Real.exp (-(t * ‖z.2‖ ^ 2))) / (s * t) by
    funext z; field_simp]
  rw [integral_div, integral_div, integral_div, lapCov, ← key]
  field_simp

end Frullani

/-! ### The final bound -/

section Bound

variable {ν : Measure (ℂ × ℂ)} [IsProbabilityMeasure ν]

/-- `Ψ_l(s) = E_p |p|² e^{-sl|p|²/2}`. -/
noncomputable def psiF (l s : ℝ) : ℝ := ∫ p, ‖toC p‖ ^ 2 * Real.exp (-(s * l * ‖toC p‖ ^ 2) / 2) ∂stdG

lemma mul_exp_neg_le {c x : ℝ} (hc : 0 < c) (hx : 0 ≤ x) : x * Real.exp (-(c * x)) ≤ 1 / c := by
  have h := Real.add_one_le_exp (c * x)
  have he : Real.exp (-(c * x)) * Real.exp (c * x) = 1 := by rw [← Real.exp_add]; simp
  rw [le_div_iff₀ hc]
  nlinarith [Real.exp_pos (-(c * x)), Real.exp_pos (c * x)]

lemma integrable_psi_integrand {l s : ℝ} (hl : 0 < l) (hs : 0 < s) :
    Integrable (fun p : ℝ × ℝ => ‖toC p‖ ^ 2 * Real.exp (-(s * l * ‖toC p‖ ^ 2) / 2)) stdG := by
  have hc : 0 < s * l / 2 := by positivity
  refine Integrable.of_bound (by have := continuous_toC; fun_prop) (1 / (s * l / 2))
    (Eventually.of_forall fun p => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have := mul_exp_neg_le hc (sq_nonneg ‖toC p‖)
  rwa [show -(s * l / 2 * ‖toC p‖ ^ 2) = -(s * l * ‖toC p‖ ^ 2) / 2 by ring] at this

lemma psiF_nonneg (l s : ℝ) : 0 ≤ psiF l s := integral_nonneg fun p => by positivity

/-- `∫_0^∞ Ψ_l(s) ds ≤ 2/l`. -/
lemma psiF_integral {l : ℝ} (hl : 0 < l) : Integrable (psiF l) μ₀ ∧ ∫ s, psiF l s ∂μ₀ ≤ 2 / l := by
  set f : ℝ × (ℝ × ℝ) → ℝ := fun x => ‖toC x.2‖ ^ 2 * Real.exp (-(x.1 * l * ‖toC x.2‖ ^ 2) / 2)
  have hf : Continuous f := by have := continuous_toC; fun_prop
  have hcalc : ∀ p : ℝ × ℝ, ∫ s, f (s, p) ∂μ₀ = if ‖toC p‖ ^ 2 = 0 then 0 else 2 / l := by
    intro p
    split_ifs with h0
    · simp [f, h0]
    · have hr : 0 < ‖toC p‖ ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm h0)
      have e : (fun s => f (s, p)) = fun s => ‖toC p‖ ^ 2 * Real.exp (-(s * (l * ‖toC p‖ ^ 2 / 2))) := by
        funext s; simp only [f]; congr 2; ring
      rw [e, integral_const_mul, integral_exp_neg_mul (by positivity)]
      field_simp
      have : ‖toC p‖ ≠ 0 := by intro h; rw [h] at hr; simp at hr
      field_simp
  have hint : ∀ p : ℝ × ℝ, Integrable (fun s => f (s, p)) μ₀ := by
    intro p
    by_cases h0 : ‖toC p‖ ^ 2 = 0
    · simp [f, h0]
    · have hr : 0 < ‖toC p‖ ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm h0)
      have e : (fun s => f (s, p)) = fun s => ‖toC p‖ ^ 2 * Real.exp (-(s * (l * ‖toC p‖ ^ 2 / 2))) := by
        funext s; simp only [f]; congr 2; ring
      rw [e]; exact (integrableOn_exp_neg_mul (by positivity)).const_mul _
  have hfi : Integrable f (μ₀.prod stdG) := by
    rw [integrable_prod_iff' hf.aestronglyMeasurable]
    refine ⟨Eventually.of_forall hint, ?_⟩
    have e : (fun p : ℝ × ℝ => ∫ s, ‖f (s, p)‖ ∂μ₀) =
        fun p => if ‖toC p‖ ^ 2 = 0 then (0 : ℝ) else 2 / l := by
      funext p
      rw [← hcalc p]
      refine integral_congr_ae (Eventually.of_forall fun s => ?_)
      simp only [f, Real.norm_eq_abs]
      exact abs_of_nonneg (by positivity)
    rw [e]
    refine Integrable.of_bound ?_ (2 / l) (Eventually.of_forall fun p => ?_)
    · refine (Measurable.ite ?_ measurable_const measurable_const).aestronglyMeasurable
      exact measurableSet_eq_fun (by have := continuous_toC; fun_prop) measurable_const
    · have h2l : 0 < 2 / l := div_pos two_pos hl
      split_ifs <;> simp [abs_of_pos h2l, h2l.le, abs_of_pos hl]
  refine ⟨hfi.integral_prod_left, ?_⟩
  have hsw := integral_integral_swap (f := fun s p => f (s, p)) hfi
  change ∫ s, ∫ p, f (s, p) ∂stdG ∂μ₀ ≤ 2 / l
  rw [hsw]
  simp_rw [hcalc]
  calc ∫ p, (if ‖toC p‖ ^ 2 = 0 then (0 : ℝ) else 2 / l) ∂stdG ≤ ∫ _p, 2 / l ∂stdG := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun p => ?_) (integrable_const _)
          (Eventually.of_forall fun p => ?_)
        · simp only; split_ifs
          · exact le_rfl
          · exact (div_pos two_pos hl).le
        · simp only; split_ifs
          · exact (div_pos two_pos hl).le
          · exact le_rfl
    _ = 2 / l := by simp

namespace GaussPair

variable (H : GaussPair ν)
include H

/-- `0 ≤ Cov(e^{-s|X|²}, e^{-t|Y|²}) ≤ 2stκ² Ψ_{λ₁}(s) Ψ_{λ₂}(t)`. -/
lemma lapCov_bound {l₁ l₂ κ : ℝ} (hl₁ : 0 < l₁) (hl₂ : 0 < l₂) (hκ : 0 ≤ κ) (h4 : 4 * κ ^ 2 ≤ l₁ * l₂)
    (hV : ∀ a : ℂ, l₁ * ‖a‖ ^ 2 ≤ ∫ z, (a * z.1).re ^ 2 ∂ν)
    (hW : ∀ b : ℂ, l₂ * ‖b‖ ^ 2 ≤ ∫ z, (b * z.2).re ^ 2 ∂ν)
    (hC : ∀ a b : ℂ, |∫ z, (a * z.1).re * (b * z.2).re ∂ν| ≤ κ * ‖a‖ * ‖b‖) {s t : ℝ} (hs : 0 < s)
    (ht : 0 < t) : 0 ≤ lapCov ν s t ∧ lapCov ν s t ≤ 2 * s * t * κ ^ 2 * (psiF l₁ s * psiF l₂ t) := by
  rw [H.lapCov_eq hs.le ht.le]
  have hb := fun pq : (ℝ × ℝ) × (ℝ × ℝ) =>
    kfun_bounds (ν := ν) hl₁ hl₂ hκ h4 hV hW hC (aS s pq.1) (aS t pq.2)
  refine ⟨integral_nonneg fun pq => (hb pq).1, ?_⟩
  set g₁ := fun p : ℝ × ℝ => ‖toC p‖ ^ 2 * Real.exp (-(s * l₁ * ‖toC p‖ ^ 2) / 2)
  set g₂ := fun p : ℝ × ℝ => ‖toC p‖ ^ 2 * Real.exp (-(t * l₂ * ‖toC p‖ ^ 2) / 2)
  have ig : Integrable (fun pq : (ℝ × ℝ) × (ℝ × ℝ) => 2 * s * t * κ ^ 2 * (g₁ pq.1 * g₂ pq.2))
      (stdG.prod stdG) :=
    ((integrable_psi_integrand hl₁ hs).mul_prod (integrable_psi_integrand hl₂ ht)).const_mul _
  calc ∫ pq, kfun ν (aS s pq.1) (aS t pq.2) ∂(stdG.prod stdG)
      ≤ ∫ pq, 2 * s * t * κ ^ 2 * (g₁ pq.1 * g₂ pq.2) ∂(stdG.prod stdG) := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun pq => (hb pq).1) ig
          (Eventually.of_forall fun pq => ?_)
        refine (hb pq).2.trans (le_of_eq ?_)
        simp only [g₁, g₂]
        rw [norm_aS_sq hs.le, norm_aS_sq ht.le]
        have e : Real.exp (-(l₁ * (2 * s * ‖toC pq.1‖ ^ 2) + l₂ * (2 * t * ‖toC pq.2‖ ^ 2)) / 4) =
            Real.exp (-(s * l₁ * ‖toC pq.1‖ ^ 2) / 2) * Real.exp (-(t * l₂ * ‖toC pq.2‖ ^ 2) / 2) := by
          rw [← Real.exp_add]; ring_nf
        rw [e]; ring
    _ = 2 * s * t * κ ^ 2 * (psiF l₁ s * psiF l₂ t) := by
        rw [integral_const_mul, integral_prod_mul g₁ g₂]; rfl

/-- **Arcones' inequality for `log|X|²`, `log|Y|²`**: `|Cov(log|X|², log|Y|²)| ≤ 8κ²/(λ₁λ₂)`. -/
theorem abs_cov_log_le (h1 : ∀ᵐ z ∂ν, z.1 ≠ 0) (h2 : ∀ᵐ z ∂ν, z.2 ≠ 0)
    (hF : MemLp (fun z : ℂ × ℂ => Real.log (‖z.1‖ ^ 2)) 2 ν)
    (hG : MemLp (fun z : ℂ × ℂ => Real.log (‖z.2‖ ^ 2)) 2 ν)
    {l₁ l₂ κ : ℝ} (hl₁ : 0 < l₁) (hl₂ : 0 < l₂) (hκ : 0 ≤ κ) (h4 : 4 * κ ^ 2 ≤ l₁ * l₂)
    (hV : ∀ a : ℂ, l₁ * ‖a‖ ^ 2 ≤ ∫ z, (a * z.1).re ^ 2 ∂ν)
    (hW : ∀ b : ℂ, l₂ * ‖b‖ ^ 2 ≤ ∫ z, (b * z.2).re ^ 2 ∂ν)
    (hC : ∀ a b : ℂ, |∫ z, (a * z.1).re * (b * z.2).re ∂ν| ≤ κ * ‖a‖ * ‖b‖) :
    |cov[fun z : ℂ × ℂ => Real.log (‖z.1‖ ^ 2), fun z => Real.log (‖z.2‖ ^ 2); ν]| ≤
      8 * κ ^ 2 / (l₁ * l₂) := by
  rw [cov_log_eq h1 h2 hF hG]
  obtain ⟨ip₁, hp₁⟩ := psiF_integral hl₁
  obtain ⟨ip₂, hp₂⟩ := psiF_integral hl₂
  have hae : ∀ᵐ st ∂(μ₀.prod μ₀), 0 < st.1 ∧ 0 < st.2 := by
    rw [Measure.prod_restrict, ae_restrict_iff' (measurableSet_Ioi.prod measurableSet_Ioi)]
    exact Eventually.of_forall fun st hst => ⟨hst.1, hst.2⟩
  have ig : Integrable (fun st : ℝ × ℝ => 2 * κ ^ 2 * (psiF l₁ st.1 * psiF l₂ st.2)) (μ₀.prod μ₀) :=
    (ip₁.mul_prod ip₂).const_mul _
  calc |∫ st, lapCov ν st.1 st.2 / (st.1 * st.2) ∂(μ₀.prod μ₀)|
      ≤ ∫ st, |lapCov ν st.1 st.2 / (st.1 * st.2)| ∂(μ₀.prod μ₀) := abs_integral_le_integral_abs
    _ ≤ ∫ st, 2 * κ ^ 2 * (psiF l₁ st.1 * psiF l₂ st.2) ∂(μ₀.prod μ₀) := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _) ig
          (hae.mono fun st hst => ?_)
        obtain ⟨b0, b1⟩ := H.lapCov_bound hl₁ hl₂ hκ h4 hV hW hC hst.1 hst.2
        have hst' : 0 < st.1 * st.2 := mul_pos hst.1 hst.2
        show |lapCov ν st.1 st.2 / (st.1 * st.2)| ≤ 2 * κ ^ 2 * (psiF l₁ st.1 * psiF l₂ st.2)
        rw [abs_of_nonneg (div_nonneg b0 hst'.le), div_le_iff₀ hst']
        calc lapCov ν st.1 st.2 ≤ 2 * st.1 * st.2 * κ ^ 2 * (psiF l₁ st.1 * psiF l₂ st.2) := b1
          _ = _ := by ring
    _ = 2 * κ ^ 2 * ((∫ s, psiF l₁ s ∂μ₀) * ∫ t, psiF l₂ t ∂μ₀) := by
        rw [integral_const_mul, integral_prod_mul (psiF l₁) (psiF l₂)]
    _ ≤ 2 * κ ^ 2 * ((2 / l₁) * (2 / l₂)) := by
        have a0 : 0 ≤ ∫ s, psiF l₁ s ∂μ₀ := integral_nonneg fun s => psiF_nonneg _ _
        have b0 : 0 ≤ ∫ s, psiF l₂ s ∂μ₀ := integral_nonneg fun s => psiF_nonneg _ _
        have : (∫ s, psiF l₁ s ∂μ₀) * (∫ t, psiF l₂ t ∂μ₀) ≤ (2 / l₁) * (2 / l₂) :=
          mul_le_mul hp₁ hp₂ b0 (by positivity)
        nlinarith [sq_nonneg κ]
    _ = 8 * κ ^ 2 / (l₁ * l₂) := by field_simp; ring

end GaussPair

end Bound

end GaussianLean

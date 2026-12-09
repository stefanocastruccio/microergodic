import Mathlib
import Microergodic.Theorem4.LogPeriodogramL2

/-!
# The mean of `log|ξ|²` for a nearly circular bivariate Gaussian
(paper: proof of Lemma `lem:pilot`, "Mean": "The real and imaginary parts `(U_k, V_k)` of `X_k` form a
Gaussian vector with covariance `(v_k/2)(I + 𝓔_k)` … `S ↦ E log|ξ|²` is Lipschitz there. … Hence
`E log E_k = -γ_E + O(|k|^{-M})`")

For `ξ ~ N(0, S)` in `ℝ²` with `v = S₀₀ + S₁₁ > 0` and `ε = (|S₀₀ - S₁₁| + 2|S₀₁|)/v ≤ 1/2`:

`|E log|ξ|² - log v - c_E| ≤ 2ε`  (`integral_log_normSq_multivariateGaussian`),

with the absolute constant `c_E = E log|z|² - log 2`, `z` standard Gaussian in `ℝ²` (`logConstE`; it equals `-γ_E`,
which the pilots never use: only differences of means enter, so the constant is not identified).

**Proof.** `ξ = S^{1/2}z` in law, `|S^{1/2}z|² = zᵀSz = (v/2)|z|²(1 + t(z))` with `|t| ≤ ε`, and
`|log(1 + t)| ≤ 2|t|` for `|t| ≤ 1/2`; `z ≠ 0` almost surely. This replaces the paper's Lipschitz argument (the
derivative of `S ↦ E log(zᵀSz)`) by a pointwise bound.
-/

open MeasureTheory ProbabilityTheory Filter Set Matrix GaussianLean
open scoped Real Topology NNReal ENNReal RealInnerProductSpace MatrixOrder Matrix.Norms.L2Operator

namespace Microergodic

set_option linter.unusedSectionVars false

/-- `c_E = E log|z|² - log 2`, `z ~ N(0, I₂)` (`= -γ_E`). -/
noncomputable def logConstE : ℝ :=
  ∫ z, Real.log (‖z‖ ^ 2) ∂(stdGaussian (EuclideanSpace ℝ (Fin 2))) - Real.log 2

lemma norm_sq_euclid_two (z : EuclideanSpace ℝ (Fin 2)) : ‖z‖ ^ 2 = z 0 ^ 2 + z 1 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

/-- The coordinates of `z ~ N(0, I₂)` are `N(0, 1)`. -/
lemma hasGaussianLaw_coord_std (i : Fin 2) :
    HasGaussianLaw (fun z : EuclideanSpace ℝ (Fin 2) => z i) (stdGaussian (EuclideanSpace ℝ (Fin 2))) := by
  have h := (IsGaussian.hasGaussianLaw_id (μ := stdGaussian (EuclideanSpace ℝ (Fin 2)))).map_fun
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
  simpa using h

lemma integrable_log_normSq_std :
    Integrable (fun z : EuclideanSpace ℝ (Fin 2) => Real.log (‖z‖ ^ 2))
      (stdGaussian (EuclideanSpace ℝ (Fin 2))) := by
  have h := memLp_log_sq_add_sq (hasGaussianLaw_coord_std 0) (hasGaussianLaw_coord_std 1)
  simp_rw [norm_sq_euclid_two]
  exact h.integrable one_le_two

/-- `z ≠ 0` almost surely under `N(0, I₂)`. -/
lemma ae_ne_zero_std : ∀ᵐ z ∂(stdGaussian (EuclideanSpace ℝ (Fin 2))), z ≠ 0 := by
  have hmp := measurePreserving_eval_multivariateGaussian (μ := 0) (S := (1 : Matrix (Fin 2) (Fin 2) ℝ))
    PosSemidef.one (i := 0)
  rw [multivariateGaussian_zero_one] at hmp
  have h0 : (gaussianReal 0 (((1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0).toNNReal)) {(0 : ℝ)} = 0 := by
    have : ((1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0).toNNReal = 1 := by simp
    rw [this]
    exact gaussianReal_absolutelyContinuous 0 one_ne_zero (by simp)
  have h1 : (stdGaussian (EuclideanSpace ℝ (Fin 2))) ((fun z : EuclideanSpace ℝ (Fin 2) => z 0) ⁻¹' {0}) = 0 := by
    rw [← Measure.map_apply hmp.measurable (measurableSet_singleton 0), hmp.map_eq]
    simpa using h0
  rw [ae_iff]
  refine measure_mono_null (fun z hz => ?_) h1
  simp only [mem_ofPred_eq, not_not] at hz
  simp [hz]

/-- `|S^{1/2}z|² = zᵀSz`. -/
lemma norm_sq_sqrt_apply {ι : Type*} [Fintype ι] [DecidableEq ι] {S : Matrix ι ι ℝ} (hS : S.PosSemidef)
    (z : EuclideanSpace ℝ ι) :
    ‖toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S) z‖ ^ 2 = z ⬝ᵥ S *ᵥ z := by
  rw [← real_inner_self_eq_norm_sq, ← ContinuousLinearMap.adjoint_inner_left,
    IsSelfAdjoint.adjoint_eq, ← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, ← map_mul,
    CFC.sqrt_mul_sqrt_self _ hS.nonneg, real_inner_comm, inner_toEuclideanCLM]
  exact (CFC.sqrt_nonneg S).isSelfAdjoint.map _

/-- `|log(1 + t)| ≤ 2|t|` for `|t| ≤ 1/2`. -/
lemma abs_log_one_add_le {t : ℝ} (ht : |t| ≤ 1 / 2) : |Real.log (1 + t)| ≤ 2 * |t| := by
  have h1 : 1 / 2 ≤ 1 + t := by linarith [neg_abs_le t]
  have hpos : 0 < 1 + t := by linarith
  have hup : Real.log (1 + t) ≤ t := by linarith [Real.log_le_sub_one_of_pos hpos]
  have hlo : 1 - (1 + t)⁻¹ ≤ Real.log (1 + t) := Real.one_sub_inv_le_log_of_pos hpos
  have e : 1 - (1 + t)⁻¹ = t / (1 + t) := by field_simp; ring
  rw [e] at hlo
  have h3 : -(2 * |t|) ≤ t / (1 + t) := by
    rw [le_div_iff₀ hpos]
    rcases le_or_gt 0 t with h | h
    · nlinarith [abs_of_nonneg h]
    · rw [abs_of_neg h]; nlinarith
  rw [abs_le]; constructor <;> linarith [le_abs_self t]

/-- The quadratic form: `|zᵀSz - (v/2)|z|²| ≤ (v ε/2)|z|²`. -/
lemma quad_form_two {S : Matrix (Fin 2) (Fin 2) ℝ} (hS : S.PosSemidef) (z : EuclideanSpace ℝ (Fin 2)) :
    |z ⬝ᵥ S *ᵥ z - (S 0 0 + S 1 1) / 2 * ‖z‖ ^ 2| ≤ (|S 0 0 - S 1 1| + 2 * |S 0 1|) / 2 * ‖z‖ ^ 2 := by
  have hsym : S 1 0 = S 0 1 := by
    have := hS.isHermitian.apply 0 1
    simpa using this
  rw [norm_sq_euclid_two]
  have e : z ⬝ᵥ S *ᵥ z - (S 0 0 + S 1 1) / 2 * (z 0 ^ 2 + z 1 ^ 2) =
      (S 0 0 - S 1 1) / 2 * (z 0 ^ 2 - z 1 ^ 2) + S 0 1 * (2 * z 0 * z 1) := by
    simp only [dotProduct, mulVec, Fin.sum_univ_two, hsym]; ring
  rw [e]
  have h1 : |z 0 ^ 2 - z 1 ^ 2| ≤ z 0 ^ 2 + z 1 ^ 2 := by
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg (z 0), sq_nonneg (z 1)]
  have h2 : |2 * z 0 * z 1| ≤ z 0 ^ 2 + z 1 ^ 2 := by
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg (z 0 - z 1), sq_nonneg (z 0 + z 1)]
  calc |(S 0 0 - S 1 1) / 2 * (z 0 ^ 2 - z 1 ^ 2) + S 0 1 * (2 * z 0 * z 1)|
      ≤ |(S 0 0 - S 1 1) / 2| * |z 0 ^ 2 - z 1 ^ 2| + |S 0 1| * |2 * z 0 * z 1| := by
        refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_mul]
    _ ≤ |(S 0 0 - S 1 1) / 2| * (z 0 ^ 2 + z 1 ^ 2) + |S 0 1| * (z 0 ^ 2 + z 1 ^ 2) := by
        gcongr
    _ = _ := by rw [abs_div, abs_two]; ring

/-- **The mean of `log|ξ|²`**: for `ξ ~ N(0, S)` in `ℝ²`, `v = S₀₀ + S₁₁ > 0`, `ε = (|S₀₀ - S₁₁| + 2|S₀₁|)/v ≤ 1/2`,
`|E log|ξ|² - log v - c_E| ≤ 2ε`. -/
theorem integral_log_normSq_multivariateGaussian {S : Matrix (Fin 2) (Fin 2) ℝ} (hS : S.PosSemidef)
    (hv : 0 < S 0 0 + S 1 1) (hε : 2 * (|S 0 0 - S 1 1| + 2 * |S 0 1|) ≤ S 0 0 + S 1 1) :
    |∫ x, Real.log (‖x‖ ^ 2) ∂(multivariateGaussian 0 S) - Real.log (S 0 0 + S 1 1) - logConstE| ≤
      2 * ((|S 0 0 - S 1 1| + 2 * |S 0 1|) / (S 0 0 + S 1 1)) := by
  set v := S 0 0 + S 1 1
  set ε := (|S 0 0 - S 1 1| + 2 * |S 0 1|) / v
  have hε2 : ε ≤ 1 / 2 := by
    simp only [ε]; rw [div_le_iff₀ hv]; linarith
  have hε0 : 0 ≤ ε := by positivity
  set std := stdGaussian (EuclideanSpace ℝ (Fin 2))
  set F : EuclideanSpace ℝ (Fin 2) → ℝ := fun z => Real.log (‖toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S) z‖ ^ 2)
  set h : EuclideanSpace ℝ (Fin 2) → ℝ := fun z => F z - Real.log (v / 2) - Real.log (‖z‖ ^ 2)
  have hint : ∫ x, Real.log (‖x‖ ^ 2) ∂(multivariateGaussian 0 S) = ∫ z, F z ∂std := by
    have hm : Measurable fun x : EuclideanSpace ℝ (Fin 2) => Real.log (‖x‖ ^ 2) :=
      Real.measurable_log.comp (by fun_prop)
    rw [multivariateGaussian, integral_map (by fun_prop) hm.aestronglyMeasurable]
    simp [F, std]
  -- the pointwise bound
  have hbound : ∀ᵐ z ∂std, ‖h z‖ ≤ 2 * ε := by
    filter_upwards [ae_ne_zero_std] with z hz
    have hn : 0 < ‖z‖ ^ 2 := by positivity
    have hq := quad_form_two hS z
    set t := (z ⬝ᵥ S *ᵥ z - v / 2 * ‖z‖ ^ 2) / (v / 2 * ‖z‖ ^ 2)
    have hvn : 0 < v / 2 * ‖z‖ ^ 2 := by positivity
    have ht : |t| ≤ ε := by
      simp only [t]; rw [abs_div, abs_of_pos hvn, div_le_iff₀ hvn]
      calc |z ⬝ᵥ S *ᵥ z - v / 2 * ‖z‖ ^ 2| ≤ (|S 0 0 - S 1 1| + 2 * |S 0 1|) / 2 * ‖z‖ ^ 2 := hq
        _ = ε * (v / 2 * ‖z‖ ^ 2) := by simp only [ε]; field_simp
    have hQ : z ⬝ᵥ S *ᵥ z = v / 2 * ‖z‖ ^ 2 * (1 + t) := by
      simp only [t]; field_simp; ring
    have h1t : 0 < 1 + t := by linarith [neg_abs_le t]
    have hF : F z = Real.log (v / 2) + Real.log (‖z‖ ^ 2) + Real.log (1 + t) := by
      simp only [F]
      rw [norm_sq_sqrt_apply hS, hQ, Real.log_mul (by positivity) h1t.ne', Real.log_mul (by positivity) hn.ne']
    have : h z = Real.log (1 + t) := by simp only [h]; rw [hF]; ring
    rw [this, Real.norm_eq_abs]
    exact (abs_log_one_add_le (ht.trans hε2)).trans (by linarith)
  have hmeasF : AEStronglyMeasurable F std := by
    have : Continuous fun z : EuclideanSpace ℝ (Fin 2) => ‖toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S) z‖ ^ 2 := by
      fun_prop
    exact (Real.measurable_log.comp this.measurable).aestronglyMeasurable
  have hmeash : AEStronglyMeasurable h std :=
    (hmeasF.sub aestronglyMeasurable_const).sub integrable_log_normSq_std.aestronglyMeasurable
  have hih : Integrable h std := Integrable.of_bound hmeash (2 * ε) hbound
  have hsplit : ∫ z, F z ∂std = Real.log (v / 2) + ∫ z, Real.log (‖z‖ ^ 2) ∂std + ∫ z, h z ∂std := by
    have e : (fun z => F z) = fun z => (Real.log (v / 2) + Real.log (‖z‖ ^ 2)) + h z := by
      funext z; simp only [h]; ring
    rw [e, integral_add (f := fun z => Real.log (v / 2) + Real.log (‖z‖ ^ 2)) (g := h)
      ((integrable_const _).add integrable_log_normSq_std) hih,
      integral_add (f := fun _ => Real.log (v / 2)) (g := fun z => Real.log (‖z‖ ^ 2))
        (integrable_const _) integrable_log_normSq_std, integral_const]
    simp [std]
  have hh : |∫ z, h z ∂std| ≤ 2 * ε := by
    have := norm_integral_le_of_norm_le_const hbound
    rw [Real.norm_eq_abs] at this
    simpa [std] using this
  rw [hint, hsplit, logConstE, Real.log_div hv.ne' two_ne_zero]
  convert hh using 2
  ring

/-! ### Application to the coefficients `X_k` -/

open GaussianLean
open scoped ComplexConjugate

variable {d J : ℕ}

namespace ContModelPaper

variable {D : ContDesign d J} {f : Freq d → ℝ} {μ : Fin (J + 1) → ℝ} {e : Fin (J + 1) → Freq d → ℝ}
  {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR : ℝ} (M : ContModelPaper D f μ e β γ γR)
include M

variable [IsFiniteMeasure (spectralMeasure volume f)]

omit M in
/-- `(Re X_k, Im X_k) ∈ ℝ²`. -/
noncomputable def xi2 (D : ContDesign d J) (f : Freq d → ℝ) [IsFiniteMeasure (spectralMeasure volume f)]
    (k : Fin d → ℤ) (ω : Freq d → ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![(D.X (spectralMeasure volume f) k ω).re, (D.X (spectralMeasure volume f) k ω).im]

lemma hasGaussianLaw_xi2 (k : Fin d → ℤ) :
    HasGaussianLaw (xi2 D f k) (gaussianField (spectralMeasure volume f)) := by
  classical
  have h := M.hasGaussianLaw_reIm {k}
  set p : Fin 2 → ({k} : Finset (Fin d → ℤ)) × Bool :=
    ![(⟨k, Finset.mem_singleton_self k⟩, true), (⟨k, Finset.mem_singleton_self k⟩, false)]
  set L : ((({k} : Finset (Fin d → ℤ))) × Bool → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (p i))
  have h2 := h.map_fun L
  convert h2 using 1
  funext ω
  ext i
  fin_cases i <;> simp [xi2, L, p, reIm]
lemma integral_xi2 (k : Fin d → ℤ) (i : Fin 2) :
    ∫ ω, xi2 D f k ω i ∂(gaussianField (spectralMeasure volume f)) = 0 := by
  fin_cases i
  · simpa [xi2, reIm] using M.integral_reIm k true
  · simpa [xi2, reIm] using M.integral_reIm k false
lemma norm_xi2 (k : Fin d → ℤ) (ω : Freq d → ℝ) :
    ‖xi2 D f k ω‖ ^ 2 = ‖D.X (spectralMeasure volume f) k ω‖ ^ 2 := by
  rw [norm_sq_euclid_two, Complex.sq_norm, Complex.normSq_apply]
  simp [xi2, sq]
/-- `E[X_k conj X_k] = v_k`. -/
lemma integral_X_mul_conj (k : Fin d → ℤ) :
    ∫ ω, D.X (spectralMeasure volume f) k ω * conj (D.X (spectralMeasure volume f) k ω)
      ∂(gaussianField (spectralMeasure volume f)) = (locVar f D.A (freqPt D.L k) : ℂ) := by
  rw [show (locVar f D.A (freqPt D.L k) : ℂ) = conj (locCov f D.A D.A (freqPt D.L k) (freqPt D.L k)) by
    rw [locCov_self, Complex.conj_ofReal], ContDesign.A, locCov_eq_conj, Complex.conj_conj]
  exact covCoeff_density M.f_int M.f_nonneg M.f_even M.chi_integrable _ _
/-- `E[X_k X_k] = conj Π_{kk}`. -/
lemma integral_X_mul_self (k : Fin d → ℤ) :
    ∫ ω, D.X (spectralMeasure volume f) k ω * D.X (spectralMeasure volume f) k ω
      ∂(gaussianField (spectralMeasure volume f)) = conj (pseudoCov f D.A (freqPt D.L k) (freqPt D.L k)) := by
  rw [ContDesign.A, pseudoCov_eq_conj, Complex.conj_conj]
  exact pcovCoeff_density M.f_int M.f_nonneg M.f_even M.chi_integrable _ _
/-- The moment matrix of `(Re X_k, Im X_k)`: trace `v_k`, and `|S₀₀ - S₁₁| + 2|S₀₁| ≤ 2|Π_{kk}|`. -/
lemma momentMat_xi2 (k : Fin d → ℤ) :
    momentMat (xi2 D f k) (gaussianField (spectralMeasure volume f)) 0 0 +
        momentMat (xi2 D f k) (gaussianField (spectralMeasure volume f)) 1 1 = locVar f D.A (freqPt D.L k) ∧
    |momentMat (xi2 D f k) (gaussianField (spectralMeasure volume f)) 0 0 -
        momentMat (xi2 D f k) (gaussianField (spectralMeasure volume f)) 1 1| +
      2 * |momentMat (xi2 D f k) (gaussianField (spectralMeasure volume f)) 0 1| ≤
      2 * ‖pseudoCov f D.A (freqPt D.L k) (freqPt D.L k)‖ := by
  set P := gaussianField (spectralMeasure volume f)
  have hG := M.hasGaussianLaw_xi2 k
  set U : (Freq d → ℝ) → ℝ := fun ω => (D.X (spectralMeasure volume f) k ω).re
  set V : (Freq d → ℝ) → ℝ := fun ω => (D.X (spectralMeasure volume f) k ω).im
  have hU : MemLp U 2 P := by simpa [xi2, U] using memLp_coord hG 0
  have hV : MemLp V 2 P := by simpa [xi2, V] using memLp_coord hG 1
  have iUU : Integrable (fun ω => U ω * U ω) P := hU.integrable_mul hU
  have iVV : Integrable (fun ω => V ω * V ω) P := hV.integrable_mul hV
  have iUV : Integrable (fun ω => U ω * V ω) P := hU.integrable_mul hV
  have m00 : momentMat (xi2 D f k) P 0 0 = ∫ ω, U ω * U ω ∂P := by simp [momentMat, xi2, U]
  have m11 : momentMat (xi2 D f k) P 1 1 = ∫ ω, V ω * V ω ∂P := by simp [momentMat, xi2, V]
  have m01 : momentMat (xi2 D f k) P 0 1 = ∫ ω, U ω * V ω ∂P := by simp [momentMat, xi2, U, V]
  rw [m00, m11, m01]
  constructor
  · have h := M.integral_X_mul_conj k
    have e : (fun ω => D.X (spectralMeasure volume f) k ω * conj (D.X (spectralMeasure volume f) k ω)) =
        fun ω => ((U ω * U ω + V ω * V ω : ℝ) : ℂ) := by
      funext ω; rw [Complex.mul_conj, Complex.normSq_apply]
    rw [e, integral_complex_ofReal, Complex.ofReal_inj, integral_add iUU iVV] at h
    exact h
  · have h := M.integral_X_mul_self k
    have e : (fun ω => D.X (spectralMeasure volume f) k ω * D.X (spectralMeasure volume f) k ω) =
        fun ω => ((U ω * U ω - V ω * V ω : ℝ) : ℂ) + ((2 * (U ω * V ω) : ℝ) : ℂ) * Complex.I := by
      funext ω; apply Complex.ext <;> simp [U, V] <;> ring
    have i1 : Integrable (fun ω => ((U ω * U ω - V ω * V ω : ℝ) : ℂ)) P := (iUU.sub iVV).ofReal
    have i2 : Integrable (fun ω => ((2 * (U ω * V ω) : ℝ) : ℂ) * Complex.I) P :=
      (iUV.const_mul 2).ofReal.mul_const _
    have hI : ∫ ω, (((U ω * U ω - V ω * V ω : ℝ) : ℂ) + ((2 * (U ω * V ω) : ℝ) : ℂ) * Complex.I) ∂P =
        ((∫ ω, U ω * U ω ∂P - ∫ ω, V ω * V ω ∂P : ℝ) : ℂ) + ((2 * ∫ ω, U ω * V ω ∂P : ℝ) : ℂ) * Complex.I := by
      rw [integral_add i1 i2, integral_mul_const, integral_complex_ofReal, integral_complex_ofReal,
        integral_sub iUU iVV, integral_const_mul]
    rw [e, hI] at h
    have hn : ‖pseudoCov f D.A (freqPt D.L k) (freqPt D.L k)‖ =
        ‖((∫ ω, U ω * U ω ∂P - ∫ ω, V ω * V ω ∂P : ℝ) : ℂ) + ((2 * ∫ ω, U ω * V ω ∂P : ℝ) : ℂ) * Complex.I‖ := by
      rw [h, Complex.norm_conj]
    have h1 := Complex.abs_re_le_norm
      (((∫ ω, U ω * U ω ∂P - ∫ ω, V ω * V ω ∂P : ℝ) : ℂ) + ((2 * ∫ ω, U ω * V ω ∂P : ℝ) : ℂ) * Complex.I)
    have h2 := Complex.abs_im_le_norm
      (((∫ ω, U ω * U ω ∂P - ∫ ω, V ω * V ω ∂P : ℝ) : ℂ) + ((2 * ∫ ω, U ω * V ω ∂P : ℝ) : ℂ) * Complex.I)
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.ofReal_im,
      Complex.I_im, Complex.add_im, Complex.mul_im] at h1 h2
    rw [← hn] at h1 h2
    have : |2 * ∫ ω, U ω * V ω ∂P| = 2 * |∫ ω, U ω * V ω ∂P| := by rw [abs_mul, abs_two]
    simp at h1 h2
    linarith
/-- **"Mean"**: `|E log|X_k|² - log v_k - c_E| ≤ 4|Π_{kk}|/v_k` once `4|Π_{kk}| ≤ v_k`. -/
theorem integral_logX_sub (k : Fin d → ℤ)
    (hsmall : 4 * ‖pseudoCov f D.A (freqPt D.L k) (freqPt D.L k)‖ ≤ locVar f D.A (freqPt D.L k)) :
    |∫ ω, D.logX (spectralMeasure volume f) k ω ∂(gaussianField (spectralMeasure volume f)) -
        Real.log (locVar f D.A (freqPt D.L k)) - logConstE| ≤
      4 * (‖pseudoCov f D.A (freqPt D.L k) (freqPt D.L k)‖ / locVar f D.A (freqPt D.L k)) := by
  set P := gaussianField (spectralMeasure volume f)
  set S := momentMat (xi2 D f k) P
  have hG := M.hasGaussianLaw_xi2 k
  have hlaw := hasLaw_multivariateGaussian_of_hasGaussianLaw hG (M.integral_xi2 k)
  have hS : S.PosSemidef := momentMat_posSemidef hG
  obtain ⟨htr, hoff⟩ := M.momentMat_xi2 k
  have hv := M.locVar_pos (freqPt D.L k)
  have hint : ∫ ω, D.logX (spectralMeasure volume f) k ω ∂P =
      ∫ x, Real.log (‖x‖ ^ 2) ∂(multivariateGaussian 0 S) := by
    have hm : Measurable fun x : EuclideanSpace ℝ (Fin 2) => Real.log (‖x‖ ^ 2) :=
      Real.measurable_log.comp (by fun_prop)
    rw [← hlaw.integral_comp hm.aestronglyMeasurable]
    congr 1; funext ω
    simp only [Function.comp_apply, ContDesign.logX]
    rw [M.norm_xi2]
  rw [hint, ← htr]
  refine (integral_log_normSq_multivariateGaussian hS (htr ▸ hv) (by rw [htr]; linarith)).trans ?_
  rw [htr]
  have : 2 * ((|S 0 0 - S 1 1| + 2 * |S 0 1|) / locVar f D.A (freqPt D.L k)) ≤
      2 * ((2 * ‖pseudoCov f D.A (freqPt D.L k) (freqPt D.L k)‖) / locVar f D.A (freqPt D.L k)) := by
    gcongr
  refine this.trans (le_of_eq ?_)
  ring
end ContModelPaper

end Microergodic

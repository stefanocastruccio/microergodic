import Mathlib
import GaussianLean.Fourier.DiagonalEntries
import GaussianLean.Fourier.Smoothing
import GaussianLean.ComparisonOperator.FourierPointwise
import GaussianLean.ComparisonOperator.Compression

/-!
# Theorem `thm:dichotomy`, assembly I: the tapered cosines as genuine vectors of the spectral space
(paper: singularity half of Theorem `thm:dichotomy`, *Bessel bound* and *The diagonal entries*)

The paper works with `ψ_k(t) = Re{χ(t) e^{ik·t}}` (`χ` a real taper supported in `U`), the cosine form
`Q_f(ψ, ψ') = ⟨𝒞ψ, ψ'⟩ = ∫ f ψ̂ conj ψ̂'` and the normalized vectors `𝐞_k = 𝒞^{1/2}ψ_k / Q_f(ψ_k)^{1/2}`.
Here the Gaussian space is identified (by the spectral isometry `spectralIsometry`) with the spectral space
`spectralSpace μ U ⊆ L²(μ; ℂ)`, `μ = f dω`, in which `𝒞^{1/2}ψ` is `ψ̂ = fourierL2 μ volume ψ` and `𝒯` is the
compression `compOp` of multiplication by `f'/f`. We prove:

* `fourierU_cosTaper`: for a real integrable `χ`, the transform `ψ̂_k(ω) = ∫ ψ_k(t) e^{i⟪ω,t⟫} dt` of
  `ψ_k(t) = χ(t) cos⟪k,t⟫` is `conj (cosHat A k ω)`, `A = paperFT χ` (the paper's `χ̂`, `e^{-iξ·t}` convention;
  the two conventions differ by a conjugation, which changes neither `|ψ̂|` nor `|Q_f|`);
* `cosHat_exists_ne`, `cosDiag_pos`: for a *real* window (`A(-η) = conj A(η)`) which is rapidly decreasing and not
  identically zero, `ψ̂_k ≢ 0` and `Q_f(ψ_k) > 0` **for every `k`** (no injectivity of `𝒞` is needed: `ψ̂_k ≡ 0`
  would force `|A|` to be `2k`-periodic);
* `inner_taperL2`: **the Gram identity** `⟪ψ̂_k, ψ̂_ℓ⟫_{L²(f dω)} = Re Q_f(ψ_k, ψ_ℓ)` (`= Re cosForm`), in particular
  `‖ψ̂_k‖² = Q_f(ψ_k)` (`norm_taperL2_sq`);
* `taperVec`: `𝐞_k = ψ̂_k / Q_f(ψ_k)^{1/2} ∈ spectralSpace μ U`, `‖𝐞_k‖ = 1` (`norm_taperVec`), Gram bound
  `|⟪𝐞_k, 𝐞_ℓ⟫| ≤ |Q_f(ψ_k,ψ_ℓ)| / √(Q_f(ψ_k) Q_f(ψ_ℓ))` (`abs_inner_taperVec_le`);
* `inner_compOp_sub_one_taperVec`: **the diagonal identity** `⟪(𝒯 - I)𝐞_k, 𝐞_k⟫ = Q_{f'}(ψ_k)/Q_f(ψ_k) - 1`.
-/

open Real MeasureTheory Complex
open scoped ComplexConjugate InnerProductSpace

noncomputable section

set_option linter.unusedSectionVars false

namespace GaussianLean

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-! ### Real windows: `cosHat` does not vanish identically -/

/-- For a real window (`A(-η) = conj A(η)`), `ψ̂_k ≡ 0` forces `A(η) = -A(η + 2k)`. -/
lemma window_antiperiodic {A : V → ℂ} (hreal : ∀ η, A (-η) = conj (A η)) {k : V}
    (h : ∀ ω, cosHat A k ω = 0) (η : V) : A η = -A (η + (k + k)) := by
  have h1 := h (η + k)
  unfold cosHat at h1
  have e1 : η + k - k = η := by abel
  have e2 : -(η + k) - k = -(η + (k + k)) := by abel
  rw [e1, e2, hreal, Complex.conj_conj] at h1
  have : A η + A (η + (k + k)) = 0 := by
    rcases mul_eq_zero.1 h1 with h2 | h2
    · norm_num at h2
    · exact h2
  linear_combination this

/-- **`ψ̂_k ≢ 0`** for a real, rapidly decreasing, not identically vanishing window, for every `k`. -/
theorem cosHat_exists_ne {A : V → ℂ} (hreal : ∀ η, A (-η) = conj (A η)) (hA : RapidDecay A)
    (hA0 : ∃ η, A η ≠ 0) (k : V) : ∃ ω, cosHat A k ω ≠ 0 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨η₀, hη₀⟩ := hA0
  have hper : ∀ n : ℕ, ‖A (η₀ + (n : ℝ) • (k + k))‖ = ‖A η₀‖ := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have := window_antiperiodic hreal hcon (η₀ + (n : ℝ) • (k + k))
      rw [← ih, this, norm_neg]
      congr 2
      push_cast
      rw [add_smul, one_smul, add_assoc]
  set a := ‖A η₀‖ with ha
  have ha0 : 0 < a := norm_pos_iff.2 hη₀
  by_cases hk : k + k = 0
  · have := window_antiperiodic hreal hcon η₀
    rw [hk, add_zero] at this
    have : A η₀ = 0 := by linear_combination this / 2
    exact hη₀ this
  · obtain ⟨C, hC⟩ := hA 1
    have hkk : 0 < ‖k + k‖ := norm_pos_iff.2 hk
    obtain ⟨n, hn⟩ := exists_nat_ge ((‖η₀‖ + |C| / a + 1) / ‖k + k‖)
    have hn' : ‖η₀‖ + |C| / a + 1 ≤ (n : ℝ) * ‖k + k‖ := by
      rwa [div_le_iff₀ hkk] at hn
    have hnorm : (n : ℝ) * ‖k + k‖ - ‖η₀‖ ≤ ‖η₀ + (n : ℝ) • (k + k)‖ := by
      have := norm_sub_norm_le ((n : ℝ) • (k + k)) (-η₀)
      rw [norm_smul, Real.norm_natCast, norm_neg, sub_neg_eq_add, add_comm _ η₀] at this
      linarith
    have hpos : 0 < 1 + ‖η₀ + (n : ℝ) • (k + k)‖ := by positivity
    have hb := hC (η₀ + (n : ℝ) • (k + k))
    rw [hper n, Real.rpow_neg_one] at hb
    have hlarge : |C| / a + 1 ≤ 1 + ‖η₀ + (n : ℝ) • (k + k)‖ := by linarith
    have : a * (1 + ‖η₀ + (n : ℝ) • (k + k)‖) ≤ C := by
      rw [← div_eq_mul_inv] at hb
      rwa [le_div_iff₀ hpos] at hb
    have h2 : a * (|C| / a + 1) ≤ a * (1 + ‖η₀ + (n : ℝ) • (k + k)‖) :=
      mul_le_mul_of_nonneg_left hlarge ha0.le
    have h3 : a * (|C| / a + 1) = |C| + a := by field_simp
    have := le_abs_self C
    linarith

/-! ### Integrability -/

lemma integrable_normSq_shift {A : V → ℂ} (hA : RapidDecay A) (hAc : Continuous A) (k : V) :
    Integrable (fun ω => ‖A (ω - k)‖ ^ 2) := by
  have h := integrable_weight_normSq hA hAc 0
  simp only [Real.rpow_zero, one_mul] at h
  exact h.comp_sub_right k

lemma integrable_normSq_reflect_shift {A : V → ℂ} (hA : RapidDecay A) (hAc : Continuous A) (k : V) :
    Integrable (fun ω => ‖A (-ω - k)‖ ^ 2) := by
  have h := integrable_normSq_shift hA hAc k
  have := h.comp_neg
  refine this.congr (Filter.Eventually.of_forall fun ω => ?_)
  simp only

lemma continuous_cosHat {A : V → ℂ} (hAc : Continuous A) (k : V) : Continuous (cosHat A k) := by
  unfold cosHat; fun_prop

lemma normSq_cosHat_le (A : V → ℂ) (k ω : V) :
    ‖cosHat A k ω‖ ^ 2 ≤ (1 / 2) * (‖A (ω - k)‖ ^ 2 + ‖A (-ω - k)‖ ^ 2) := by
  unfold cosHat
  rw [norm_mul]
  have h1 : ‖A (ω - k) + conj (A (-ω - k))‖ ≤ ‖A (ω - k)‖ + ‖A (-ω - k)‖ := by
    refine (norm_add_le _ _).trans ?_; rw [Complex.norm_conj]
  have h2 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  rw [h2, mul_pow]
  have h3 : ‖A (ω - k) + conj (A (-ω - k))‖ ^ 2 ≤ (‖A (ω - k)‖ + ‖A (-ω - k)‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) h1 2
  nlinarith [sq_nonneg (‖A (ω - k)‖ - ‖A (-ω - k)‖)]

/-- `|ψ̂_k|²` is integrable. -/
theorem integrable_normSq_cosHat {A : V → ℂ} (hA : RapidDecay A) (hAc : Continuous A) (k : V) :
    Integrable (fun ω => ‖cosHat A k ω‖ ^ 2) := by
  refine (((integrable_normSq_shift hA hAc k).add
    (integrable_normSq_reflect_shift hA hAc k)).const_mul (1 / 2)).mono'
    ((continuous_cosHat hAc k).norm.pow 2).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact normSq_cosHat_le A k ω

/-- `g |ψ̂_k|²` is integrable for bounded measurable `g`. -/
theorem integrable_mul_normSq_cosHat {g : V → ℝ} (hgm : AEStronglyMeasurable g) {Cg : ℝ}
    (hg : ∀ ω, |g ω| ≤ Cg) {A : V → ℂ} (hA : RapidDecay A) (hAc : Continuous A) (k : V) :
    Integrable (fun ω => g ω * ‖cosHat A k ω‖ ^ 2) :=
  (integrable_normSq_cosHat hA hAc k).bdd_mul (c := Cg) hgm
    (Filter.Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hg ω)

/-- `g ψ̂_k conj ψ̂_ℓ` is integrable for bounded measurable `g`. -/
theorem integrable_mul_cosHat_conj {g : V → ℝ} (hgm : AEStronglyMeasurable g) {Cg : ℝ}
    (hg : ∀ ω, |g ω| ≤ Cg) {A : V → ℂ} (hA : RapidDecay A) (hAc : Continuous A) (k ℓ : V) :
    Integrable (fun ω => (g ω : ℂ) * cosHat A k ω * conj (cosHat A ℓ ω)) := by
  have hsum := ((integrable_normSq_cosHat hA hAc k).add (integrable_normSq_cosHat hA hAc ℓ)).const_mul
    (|Cg| / 2)
  refine hsum.mono' ?_ (Filter.Eventually.of_forall fun ω => ?_)
  · exact ((Complex.continuous_ofReal.comp_aestronglyMeasurable hgm).mul
      (continuous_cosHat hAc k).aestronglyMeasurable).mul
      ((continuous_cosHat hAc ℓ).star.aestronglyMeasurable)
  · simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_conj]
    have h1 : |g ω| ≤ |Cg| := (hg ω).trans (le_abs_self _)
    have h2 : ‖cosHat A k ω‖ * ‖cosHat A ℓ ω‖ ≤ (‖cosHat A k ω‖ ^ 2 + ‖cosHat A ℓ ω‖ ^ 2) / 2 := by
      nlinarith [sq_nonneg (‖cosHat A k ω‖ - ‖cosHat A ℓ ω‖)]
    calc |g ω| * ‖cosHat A k ω‖ * ‖cosHat A ℓ ω‖ = |g ω| * (‖cosHat A k ω‖ * ‖cosHat A ℓ ω‖) := by ring
      _ ≤ |Cg| * ((‖cosHat A k ω‖ ^ 2 + ‖cosHat A ℓ ω‖ ^ 2) / 2) :=
          mul_le_mul h1 h2 (by positivity) (abs_nonneg _)
      _ = _ := by simp only [Pi.add_apply]; ring

/-- **`Q_f(ψ_k) > 0` for every `k`**, for a real, rapidly decreasing, nonzero window and `f > 0` bounded. -/
theorem cosDiag_pos {f : V → ℝ} (hfm : AEStronglyMeasurable f) (hfpos : ∀ ω, 0 < f ω) {Cf : ℝ}
    (hfb : ∀ ω, f ω ≤ Cf) {A : V → ℂ} (hA : RapidDecay A) (hAc : Continuous A)
    (hreal : ∀ η, A (-η) = conj (A η)) (hA0 : ∃ η, A η ≠ 0) (k : V) : 0 < cosDiag f A k := by
  have hint := integrable_mul_normSq_cosHat hfm (Cg := Cf)
    (fun ω => by rw [abs_of_pos (hfpos ω)]; exact hfb ω) hA hAc k
  unfold cosDiag
  rw [integral_pos_iff_support_of_nonneg (fun ω => mul_nonneg (hfpos ω).le (sq_nonneg _)) hint]
  obtain ⟨ω₀, hω₀⟩ := cosHat_exists_ne hreal hA hA0 k
  have hopen : IsOpen {ω | cosHat A k ω ≠ 0} := isOpen_ne_fun (continuous_cosHat hAc k) continuous_const
  have hsub : {ω | cosHat A k ω ≠ 0} ⊆ Function.support (fun ω => f ω * ‖cosHat A k ω‖ ^ 2) := by
    intro ω hω
    simp only [Function.mem_support]
    exact mul_ne_zero (hfpos ω).ne' (pow_ne_zero _ (norm_ne_zero_iff.2 hω))
  exact lt_of_lt_of_le (hopen.measure_pos volume ⟨ω₀, hω₀⟩) (measure_mono hsub)

/-! ### The transform of a tapered cosine -/

lemma integrable_exp_mul_real {χ : V → ℝ} (hχ : Integrable χ) (g : V → ℝ) (hg : Continuous g) :
    Integrable (fun t => Complex.exp ((g t : ℂ) * I) * (χ t : ℂ)) := by
  refine hχ.norm.mono' ?_ (Filter.Eventually.of_forall fun t => ?_)
  · exact (by fun_prop : Continuous fun t => Complex.exp ((g t : ℂ) * I)).aestronglyMeasurable.mul
      (Complex.continuous_ofReal.comp_aestronglyMeasurable hχ.aestronglyMeasurable)
  · rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real]

/-- **The transform of the tapered cosine**: for real integrable `χ` and `ψ_k(t) = χ(t) cos⟪k,t⟫`,
`ψ̂_k(ω) = ∫ ψ_k(t) e^{i⟪ω,t⟫} dt = conj (cosHat (paperFT χ) k ω)`. -/
theorem fourierU_cosTaper [DecidableEq V] {χ : V → ℝ} (hχ : Integrable χ) (k ω : V) :
    fourierU volume (fun t => χ t * Real.cos ⟪k, t⟫_ℝ) ω =
      conj (cosHat (paperFT (fun t => (χ t : ℂ))) k ω) := by
  unfold fourierU cosHat paperFT spectralExp
  have i1 := integrable_exp_mul_real hχ (fun t => ⟪t, ω - k⟫_ℝ) (by fun_prop)
  have i2 := integrable_exp_mul_real hχ (fun t => ⟪t, ω + k⟫_ℝ) (by fun_prop)
  rw [map_mul, map_add, Complex.conj_conj, ← integral_conj]
  have e1 : ∀ t, conj (Complex.exp (-(⟪t, ω - k⟫_ℝ : ℂ) * I) * (χ t : ℂ)) =
      Complex.exp ((⟪t, ω - k⟫_ℝ : ℂ) * I) * (χ t : ℂ) := by
    intro t
    rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_I, map_neg,
      Complex.conj_ofReal]
    ring_nf
  have e2 : ∀ t, Complex.exp (-(⟪t, -ω - k⟫_ℝ : ℂ) * I) * (χ t : ℂ) =
      Complex.exp ((⟪t, ω + k⟫_ℝ : ℂ) * I) * (χ t : ℂ) := by
    intro t
    congr 2
    rw [show -ω - k = -(ω + k) by abel, inner_neg_right]
    push_cast; ring
  simp_rw [e1, e2]
  rw [← integral_add i1 i2, ← integral_const_mul]
  congr 1; funext t
  rw [Complex.real_smul]
  have hc : (Real.cos ⟪k, t⟫_ℝ : ℂ) =
      (Complex.exp ((⟪k, t⟫_ℝ : ℂ) * I) + Complex.exp (-(⟪k, t⟫_ℝ : ℂ) * I)) / 2 := by
    rw [Complex.ofReal_cos, Complex.cos]
  rw [map_div₀, map_one, map_ofNat, Complex.ofReal_mul, hc, inner_sub_right, inner_add_right,
    real_inner_comm k t, real_inner_comm ω t]
  push_cast
  rw [show ((⟪ω, t⟫_ℝ : ℂ) - ⟪k, t⟫_ℝ) * I = (⟪ω, t⟫_ℝ : ℂ) * I + -(⟪k, t⟫_ℝ : ℂ) * I by ring,
    show ((⟪ω, t⟫_ℝ : ℂ) + ⟪k, t⟫_ℝ) * I = (⟪ω, t⟫_ℝ : ℂ) * I + (⟪k, t⟫_ℝ : ℂ) * I by ring,
    Complex.exp_add, Complex.exp_add]
  ring

end GaussianLean

/-! ### The tapered cosines in the spectral space `spectralSpace (f dω) U` -/

namespace GaussianLean

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

section Spectral

variable [DecidableEq V]

/-- The tapered cosine `ψ_k(t) = Re{χ(t)e^{i⟪k,t⟫}} = χ(t) cos⟪k,t⟫` for a real taper `χ`. -/
def cosTaper (χ : V → ℝ) (k t : V) : ℝ := χ t * Real.cos ⟪k, t⟫_ℝ

lemma integrable_cosTaper {χ : V → ℝ} (hχ : Integrable χ) (k : V) : Integrable (cosTaper χ k) := by
  refine hχ.norm.mono' (hχ.aestronglyMeasurable.mul (by fun_prop : Continuous fun t =>
    Real.cos ⟪k, t⟫_ℝ).aestronglyMeasurable) (Filter.Eventually.of_forall fun t => ?_)
  rw [cosTaper, norm_mul, Real.norm_eq_abs (Real.cos _)]
  exact mul_le_of_le_one_right (norm_nonneg _) (Real.abs_cos_le_one _)

variable (f : V → ℝ) [IsFiniteMeasure (spectralMeasure volume f)]

/-- `ψ̂_k ∈ L²(f dω)`: the class of the transform of the tapered cosine (`= 𝒞^{1/2}ψ_k` under the spectral
isometry). -/
def taperL2 (χ : V → ℝ) (k : V) : Lp ℂ 2 (spectralMeasure volume f) :=
  fourierL2 (spectralMeasure volume f) volume (cosTaper χ k)

variable {f}

lemma taperL2_ae {χ : V → ℝ} (hχ : Integrable χ) (k : V) :
    (taperL2 f χ k : V → ℂ) =ᵐ[spectralMeasure volume f]
      fun ω => conj (cosHat (paperFT (fun t => (χ t : ℂ))) k ω) := by
  unfold taperL2
  rw [fourierL2_eq_toLp volume _ (integrable_cosTaper hχ k)]
  filter_upwards [MemLp.coeFn_toLp (memLp_fourierU volume (spectralMeasure volume f)
    (integrable_cosTaper hχ k))] with ω hω
  rw [hω]
  exact fourierU_cosTaper hχ k ω

lemma real_inner_conj_conj (a b : ℂ) : ⟪conj a, conj b⟫_ℝ = (a * conj b).re := by
  simp only [Complex.inner, Complex.conj_conj, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

/-- `Q_f(ψ_k, ψ_k) = Q_f(ψ_k)`. -/
lemma cosForm_self (f : V → ℝ) (A : V → ℂ) (k : V) : cosForm f A k k = (cosDiag f A k : ℂ) := by
  unfold cosForm cosDiag
  rw [← integral_complex_ofReal]
  congr 1; funext ω
  rw [mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  push_cast; ring

/-- **The Gram identity** `⟪ψ̂_k, ψ̂_ℓ⟫_{L²(f dω)} = Re Q_f(ψ_k, ψ_ℓ)` (Fubini is built into `fourierL2_eq_toLp`). -/
theorem inner_taperL2 (hfi : Integrable f) (hfm : AEStronglyMeasurable f) (hf0 : ∀ ω, 0 ≤ f ω) {Cf : ℝ}
    (hfb : ∀ ω, f ω ≤ Cf) {χ : V → ℝ} (hχ : Integrable χ)
    (hA : RapidDecay (paperFT (fun t => (χ t : ℂ)))) (hAc : Continuous (paperFT (fun t => (χ t : ℂ))))
    (k ℓ : V) :
    ⟪taperL2 f χ k, taperL2 f χ ℓ⟫_ℝ = (cosForm f (paperFT (fun t => (χ t : ℂ))) k ℓ).re := by
  set A := paperFT (fun t => (χ t : ℂ))
  rw [L2.inner_def]
  have h1 : ∫ ω, ⟪(taperL2 f χ k : V → ℂ) ω, (taperL2 f χ ℓ : V → ℂ) ω⟫_ℝ ∂(spectralMeasure volume f) =
      ∫ ω, ⟪conj (cosHat A k ω), conj (cosHat A ℓ ω)⟫_ℝ ∂(spectralMeasure volume f) := by
    refine integral_congr_ae ?_
    filter_upwards [taperL2_ae hχ k, taperL2_ae hχ ℓ] with ω h1 h2
    rw [h1, h2]
  rw [h1, integral_spectralMeasure hfi hf0]
  have hint := integrable_mul_cosHat_conj hfm (Cg := Cf)
    (fun ω => by rw [abs_of_nonneg (hf0 ω)]; exact hfb ω) hA hAc k ℓ
  unfold cosForm
  have hre := integral_re hint
  simp only [RCLike.re_to_complex] at hre
  rw [← hre]
  congr 1; funext ω
  rw [real_inner_conj_conj, smul_eq_mul, mul_assoc, Complex.re_ofReal_mul]

lemma taperL2_mem {χ : V → ℝ} (hχ : Integrable χ) {U : Set V} (hχU : ∀ t ∉ U, χ t = 0) (k : V) :
    taperL2 f χ k ∈ spectralSpace (spectralMeasure volume f) U :=
  fourierL2_mem_spectralSpace _ volume (integrable_cosTaper hχ k)
    (fun t ht => by simp [cosTaper, hχU t ht])

variable (f) in
/-- **The normalized tapered cosine** `𝐞_k = ψ̂_k / Q_f(ψ_k)^{1/2} ∈ spectralSpace (f dω) U`
(the image of `𝒞^{1/2}ψ_k / Q_f(ψ_k)^{1/2}` under the spectral isometry). -/
def taperVec {χ : V → ℝ} (hχ : Integrable χ) {U : Set V} (hχU : ∀ t ∉ U, χ t = 0) (k : V) :
    spectralSpace (spectralMeasure volume f) U :=
  (Real.sqrt (cosDiag f (paperFT (fun t => (χ t : ℂ))) k))⁻¹ • ⟨taperL2 f χ k, taperL2_mem hχ hχU k⟩

lemma coe_taperVec {χ : V → ℝ} (hχ : Integrable χ) {U : Set V} (hχU : ∀ t ∉ U, χ t = 0) (k : V) :
    (taperVec f hχ hχU k : Lp ℂ 2 (spectralMeasure volume f)) =
      (Real.sqrt (cosDiag f (paperFT (fun t => (χ t : ℂ))) k))⁻¹ • taperL2 f χ k := rfl

/-- `⟪𝐞_k, 𝐞_ℓ⟫ = Re Q_f(ψ_k, ψ_ℓ) / √(Q_f(ψ_k) Q_f(ψ_ℓ))`. -/
theorem inner_taperVec (hfi : Integrable f) (hfm : AEStronglyMeasurable f) (hf0 : ∀ ω, 0 ≤ f ω) {Cf : ℝ}
    (hfb : ∀ ω, f ω ≤ Cf) {χ : V → ℝ} (hχ : Integrable χ) {U : Set V} (hχU : ∀ t ∉ U, χ t = 0)
    (hA : RapidDecay (paperFT (fun t => (χ t : ℂ)))) (hAc : Continuous (paperFT (fun t => (χ t : ℂ))))
    (k ℓ : V) :
    ⟪taperVec f hχ hχU k, taperVec f hχ hχU ℓ⟫_ℝ =
      (Real.sqrt (cosDiag f (paperFT (fun t => (χ t : ℂ))) k))⁻¹ *
        (Real.sqrt (cosDiag f (paperFT (fun t => (χ t : ℂ))) ℓ))⁻¹ *
        (cosForm f (paperFT (fun t => (χ t : ℂ))) k ℓ).re := by
  rw [Submodule.coe_inner, coe_taperVec, coe_taperVec, real_inner_smul_left, real_inner_smul_right,
    inner_taperL2 hfi hfm hf0 hfb hχ hA hAc]
  ring

/-- **Gram bound** `|⟪𝐞_k, 𝐞_ℓ⟫| ≤ |Q_f(ψ_k, ψ_ℓ)| / √(Q_f(ψ_k) Q_f(ψ_ℓ))`. -/
theorem abs_inner_taperVec_le (hfi : Integrable f) (hfm : AEStronglyMeasurable f) (hf0 : ∀ ω, 0 ≤ f ω)
    {Cf : ℝ} (hfb : ∀ ω, f ω ≤ Cf) {χ : V → ℝ} (hχ : Integrable χ) {U : Set V} (hχU : ∀ t ∉ U, χ t = 0)
    (hA : RapidDecay (paperFT (fun t => (χ t : ℂ)))) (hAc : Continuous (paperFT (fun t => (χ t : ℂ))))
    (k ℓ : V) :
    |⟪taperVec f hχ hχU k, taperVec f hχ hχU ℓ⟫_ℝ| ≤
      ‖cosForm f (paperFT (fun t => (χ t : ℂ))) k ℓ‖ /
        √(cosDiag f (paperFT (fun t => (χ t : ℂ))) k * cosDiag f (paperFT (fun t => (χ t : ℂ))) ℓ) := by
  set A := paperFT (fun t => (χ t : ℂ))
  have hD : ∀ m, 0 ≤ cosDiag f A m := fun m =>
    integral_nonneg fun ω => mul_nonneg (hf0 ω) (sq_nonneg _)
  rw [inner_taperVec hfi hfm hf0 hfb hχ hχU hA hAc, abs_mul, Real.sqrt_mul (hD k), div_eq_mul_inv,
    mul_inv]
  rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ (√(cosDiag f A k))⁻¹ * (√(cosDiag f A ℓ))⁻¹)]
  calc (√(cosDiag f A k))⁻¹ * (√(cosDiag f A ℓ))⁻¹ * |(cosForm f A k ℓ).re|
      ≤ (√(cosDiag f A k))⁻¹ * (√(cosDiag f A ℓ))⁻¹ * ‖cosForm f A k ℓ‖ :=
        mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (by positivity)
    _ = _ := by ring

/-- `‖𝐞_k‖ = 1` when `Q_f(ψ_k) > 0`. -/
theorem norm_taperVec (hfi : Integrable f) (hfm : AEStronglyMeasurable f) (hf0 : ∀ ω, 0 ≤ f ω) {Cf : ℝ}
    (hfb : ∀ ω, f ω ≤ Cf) {χ : V → ℝ} (hχ : Integrable χ) {U : Set V} (hχU : ∀ t ∉ U, χ t = 0)
    (hA : RapidDecay (paperFT (fun t => (χ t : ℂ)))) (hAc : Continuous (paperFT (fun t => (χ t : ℂ))))
    (k : V) (hpos : 0 < cosDiag f (paperFT (fun t => (χ t : ℂ))) k) :
    ‖taperVec f hχ hχU k‖ = 1 := by
  have h := inner_taperVec hfi hfm hf0 hfb hχ hχU hA hAc k k
  rw [real_inner_self_eq_norm_sq, cosForm_self, Complex.ofReal_re] at h
  have hs := Real.sq_sqrt hpos.le
  have hs0 : 0 < √(cosDiag f (paperFT (fun t => (χ t : ℂ))) k) := Real.sqrt_pos.2 hpos
  have : ‖taperVec f hχ hχU k‖ ^ 2 = 1 := by
    rw [h]; field_simp; rw [hs]
  have h0 := norm_nonneg (taperVec f hχ hχU k)
  nlinarith

/-- **The diagonal identity** `⟪(𝒯 - I)𝐞_k, 𝐞_k⟫ = Q_{f'}(ψ_k)/Q_f(ψ_k) - 1`, for `𝒯 = compOp` the compression of
multiplication by `f'/f` (the definition of `𝒯` and of `𝐞_k`). -/
theorem inner_compOp_sub_one_taperVec (hfi : Integrable f) (hfm : AEStronglyMeasurable f)
    (hfpos : ∀ ω, 0 < f ω) {Cf : ℝ} (hfb : ∀ ω, f ω ≤ Cf) {f' : V → ℝ} (hf'm : AEStronglyMeasurable f')
    {Cf' : ℝ} (hf'b : ∀ ω, |f' ω| ≤ Cf')
    (hρ : AEStronglyMeasurable (fun ω => f' ω / f ω) (spectralMeasure volume f)) {B : ℝ}
    (hB : ∀ᵐ ω ∂(spectralMeasure volume f), |f' ω / f ω| ≤ B)
    {χ : V → ℝ} (hχ : Integrable χ) {U : Set V} (hχU : ∀ t ∉ U, χ t = 0)
    (hA : RapidDecay (paperFT (fun t => (χ t : ℂ)))) (hAc : Continuous (paperFT (fun t => (χ t : ℂ))))
    (k : V) (hpos : 0 < cosDiag f (paperFT (fun t => (χ t : ℂ))) k) :
    ⟪(compOp (spectralMeasure volume f) hρ hB U - 1) (taperVec f hχ hχU k), taperVec f hχ hχU k⟫_ℝ =
      cosDiag f' (paperFT (fun t => (χ t : ℂ))) k / cosDiag f (paperFT (fun t => (χ t : ℂ))) k - 1 := by
  set A := paperFT (fun t => (χ t : ℂ))
  set D := cosDiag f A k
  set c := (Real.sqrt D)⁻¹
  rw [inner_compOp_sub_one_self]
  have hf0 : ∀ ω, 0 ≤ f ω := fun ω => (hfpos ω).le
  have h1 : ∫ ω, (f' ω / f ω - 1) * ‖((taperVec f hχ hχU k : spectralSpace (spectralMeasure volume f) U) :
        Lp ℂ 2 (spectralMeasure volume f)) ω‖ ^ 2
        ∂(spectralMeasure volume f) =
      ∫ ω, (f' ω / f ω - 1) * (c ^ 2 * ‖cosHat A k ω‖ ^ 2) ∂(spectralMeasure volume f) := by
    refine integral_congr_ae ?_
    rw [coe_taperVec]
    filter_upwards [Lp.coeFn_smul c (taperL2 f χ k), taperL2_ae hχ k] with ω h1 h2
    rw [h1, Pi.smul_apply, h2, norm_smul, Complex.norm_conj, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [h1, integral_spectralMeasure hfi hf0]
  have h2 : ∀ ω, f ω • ((f' ω / f ω - 1) * (c ^ 2 * ‖cosHat A k ω‖ ^ 2)) =
      c ^ 2 * (f' ω * ‖cosHat A k ω‖ ^ 2) - c ^ 2 * (f ω * ‖cosHat A k ω‖ ^ 2) := by
    intro ω
    rw [smul_eq_mul]
    field_simp [(hfpos ω).ne']
  simp_rw [h2]
  have i1 := integrable_mul_normSq_cosHat hf'm hf'b hA hAc k
  have i2 := integrable_mul_normSq_cosHat hfm (Cg := Cf)
    (fun ω => by rw [abs_of_nonneg (hf0 ω)]; exact hfb ω) hA hAc k
  rw [integral_sub (i1.const_mul _) (i2.const_mul _), integral_const_mul, integral_const_mul]
  change c ^ 2 * cosDiag f' A k - c ^ 2 * D = cosDiag f' A k / D - 1
  have hc : c ^ 2 = D⁻¹ := by rw [inv_pow, Real.sq_sqrt hpos.le]
  rw [hc]
  field_simp

end Spectral

/-! ### A real taper supported in `U` and its window -/

/-- **A real taper in `U`**: for `U` open nonempty there is a real `χ ∈ C_c^∞`, vanishing off `U`, with
`∫ χ > 0` (a smooth bump on a ball in `U`). -/
theorem exists_taper {U : Set V} (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ χ : V → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun t => (χ t : ℂ)) ∧
      HasCompactSupport (fun t => (χ t : ℂ)) ∧ (∀ t ∉ U, χ t = 0) ∧ Integrable χ ∧ 0 < ∫ t, χ t := by
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hU x₀ hx₀
  let ζ : ContDiffBump x₀ := ⟨r / 2, r, by positivity, by linarith⟩
  refine ⟨fun t => ζ t, Complex.ofRealCLM.contDiff.comp ζ.contDiff,
    ζ.hasCompactSupport.comp_left Complex.ofReal_zero, fun t ht => ?_,
    (ζ.contDiff (n := 0)).continuous.integrable_of_hasCompactSupport ζ.hasCompactSupport, ζ.integral_pos⟩
  by_contra h
  have : t ∈ Function.support ζ := h
  rw [ζ.support_eq] at this
  exact ht (hball this)

/-- The window `A = χ̂` of a real taper `χ ∈ C_c^∞` with `∫ χ ≠ 0`: rapidly decreasing, continuous, real
(`A(-η) = conj A(η)`) and `A(0) = ∫ χ ≠ 0`. -/
theorem taper_window_props {χ : V → ℝ} (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun t => (χ t : ℂ)))
    (hs : HasCompactSupport (fun t => (χ t : ℂ))) (h0 : ∫ t, χ t ≠ 0) :
    RapidDecay (paperFT (fun t => (χ t : ℂ))) ∧ Continuous (paperFT (fun t => (χ t : ℂ))) ∧
      (∀ η, paperFT (fun t => (χ t : ℂ)) (-η) = conj (paperFT (fun t => (χ t : ℂ)) η)) ∧
      (∃ η, paperFT (fun t => (χ t : ℂ)) η ≠ 0) := by
  refine ⟨paperFT_rapidDecay hχ hs, (contDiff_paperFT hχ hs).continuous, paperFT_neg_real χ, 0, ?_⟩
  have e : paperFT (fun t => (χ t : ℂ)) 0 = ((∫ t, χ t : ℝ) : ℂ) := by
    unfold paperFT
    rw [← integral_complex_ofReal]
    congr 1; funext t
    simp
  rw [e]
  exact_mod_cast h0

end GaussianLean

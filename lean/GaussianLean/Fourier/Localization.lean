import Mathlib
import GaussianLean.Lattice.Peetre
import GaussianLean.Fourier.FourierDecay

/-!
# Localized Fourier analysis II: Lemma `lem:loc` (Localization)
(paper: Lemma `lem:loc` and its proof; Section `sec:proofs`, paragraph *Notation*)

Let `f` satisfy the two-sided bound `c (1+|ω|)^{-s} ≤ f(ω) ≤ C (1+|ω|)^{-s}` (Assumption `ass:A`, with `s = 2β`;
here `s ∈ ℝ` is arbitrary) and let `A, B` be rapidly decreasing (in the paper `A = B = χ̂`). Put
* `locCov f A B k ℓ = ∫ f(ω) A(ω-k) conj(B(ω-ℓ)) dω` (the paper's `Σ_{kℓ}` for `A = B = χ̂`);
* `pseudoCov f A k ℓ = ∫ f(ω) A(ω-k) A(-ω-ℓ) dω` (the paper's `Π_{kℓ}`);
* `locVar f A k = ∫ f(ω) |A(ω-k)|² dω` (the paper's `v_k`).

## Main results
* `weight_conv_le`: `(1+|ω-k|)^{-(M+N)} (1+|ω-ℓ|)^{-M} ≤ (1+|k-ℓ|)^{-M} (1+|ω-k|)^{-N}` (the convolution bound
  "`∫(1+|η|)^{-M}(1+|η-m|)^{-M} dη ≤ C_M(1+|m|)^{-M}`" of the paper, in a pointwise form that needs no splitting).
* `locVar_le`, `le_locVar`, `locVar_pos`: Lemma `lem:loc`(a), `v_k ≍ f(k)`, at **every** `k ∈ ℝ^d`.
* `norm_locCov_le`: Lemma `lem:loc`(b) in the form `|Σ_{kℓ}| ≤ C_M (1+|k-ℓ|)^{-M} √(f(k) f(ℓ))`.
* `norm_locCov_le_sqrt_var`, `norm_pseudoCov_le_sqrt_var`: Lemma `lem:loc`(b) exactly as in the paper,
  `|Σ_{kℓ}| ≤ C_M (1+|k-ℓ|)^{-M} √(v_k v_ℓ)` and `|Π_{kℓ}| ≤ C_M (1+|k+ℓ|)^{-M} √(v_k v_ℓ)`.
* `lem_loc_taper`: the same for `A = χ̂` (paper convention) with `χ ∈ C_c^∞`, `χ̂ ≢ 0`.

All bounds hold for all `k, ℓ ∈ V` (not only lattice points), with constants independent of `k, ℓ`.
-/

open Real MeasureTheory Complex
open scoped ComplexConjugate

noncomputable section

set_option linter.unusedSectionVars false

namespace GaussianLean

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-! ### Weights -/

/-- `(1+|k-ℓ|) ≤ (1+|ω-k|)(1+|ω-ℓ|)`. -/
lemma one_add_norm_sub_le_mul (ω k ℓ : V) :
    1 + ‖k - ℓ‖ ≤ (1 + ‖ω - k‖) * (1 + ‖ω - ℓ‖) := by
  have h : ‖k - ℓ‖ ≤ ‖ω - k‖ + ‖ω - ℓ‖ := by
    have := norm_sub_le (ω - ℓ) (ω - k)
    rw [show ω - ℓ - (ω - k) = k - ℓ by abel] at this
    linarith
  nlinarith [norm_nonneg (ω - k), norm_nonneg (ω - ℓ)]

/-- Pointwise convolution bound for the weights `(1+|·|)^{-M}`. -/
lemma weight_conv_le {M N : ℝ} (hM : 0 ≤ M) (ω k ℓ : V) :
    (1 + ‖ω - k‖) ^ (-(M + N)) * (1 + ‖ω - ℓ‖) ^ (-M) ≤
      (1 + ‖k - ℓ‖) ^ (-M) * (1 + ‖ω - k‖) ^ (-N) := by
  have hP : 0 < 1 + ‖ω - k‖ := by positivity
  have hQ : 0 < 1 + ‖ω - ℓ‖ := by positivity
  have hR : 0 < 1 + ‖k - ℓ‖ := by positivity
  have key : ((1 + ‖ω - k‖) * (1 + ‖ω - ℓ‖)) ^ (-M) ≤ (1 + ‖k - ℓ‖) ^ (-M) :=
    rpow_le_rpow_of_nonpos hR (one_add_norm_sub_le_mul ω k ℓ) (by linarith)
  rw [mul_rpow hP.le hQ.le] at key
  have e : (1 + ‖ω - k‖) ^ (-(M + N)) = (1 + ‖ω - k‖) ^ (-M) * (1 + ‖ω - k‖) ^ (-N) := by
    rw [← rpow_add hP]; ring_nf
  rw [e]
  have hN : 0 ≤ (1 + ‖ω - k‖) ^ (-N) := rpow_nonneg hP.le _
  calc (1 + ‖ω - k‖) ^ (-M) * (1 + ‖ω - k‖) ^ (-N) * (1 + ‖ω - ℓ‖) ^ (-M)
      = ((1 + ‖ω - k‖) ^ (-M) * (1 + ‖ω - ℓ‖) ^ (-M)) * (1 + ‖ω - k‖) ^ (-N) := by ring
    _ ≤ (1 + ‖k - ℓ‖) ^ (-M) * (1 + ‖ω - k‖) ^ (-N) := mul_le_mul_of_nonneg_right key hN

/-- The integrable weight `(1+|ω-k|)^{-N}`, `N > dim V`, and its integral (independent of `k`). -/
lemma integrable_weight_sub {N : ℝ} (hN : (Module.finrank ℝ V : ℝ) < N) (k : V) :
    Integrable (fun ω : V => (1 + ‖ω - k‖) ^ (-N)) :=
  (integrable_one_add_norm hN).comp_sub_right k

lemma integral_weight_sub (N : ℝ) (k : V) :
    ∫ ω : V, (1 + ‖ω - k‖) ^ (-N) = ∫ η : V, (1 + ‖η‖) ^ (-N) :=
  integral_sub_right_eq_self (fun η : V => (1 + ‖η‖) ^ (-N)) k

/-- If `‖F ω‖ ≤ a (1+|ω-k|)^{-N}` with `N > dim V`, then `‖∫ F‖ ≤ a ∫(1+|η|)^{-N}`. -/
lemma norm_integral_le_weight {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : V → E}
    {a N : ℝ} (hN : (Module.finrank ℝ V : ℝ) < N) (k : V)
    (hF : ∀ ω, ‖F ω‖ ≤ a * (1 + ‖ω - k‖) ^ (-N)) :
    ‖∫ ω, F ω‖ ≤ a * ∫ η : V, (1 + ‖η‖) ^ (-N) := by
  calc ‖∫ ω, F ω‖ ≤ ∫ ω, a * (1 + ‖ω - k‖) ^ (-N) :=
        norm_integral_le_of_norm_le ((integrable_weight_sub hN k).const_mul a)
          (Filter.Eventually.of_forall hF)
    _ = a * ∫ η : V, (1 + ‖η‖) ^ (-N) := by rw [integral_const_mul, integral_weight_sub]

/-! ### The localized covariances -/

/-- `Σ_{kℓ} = ∫ f(ω) A(ω-k) conj(B(ω-ℓ)) dω`. -/
def locCov (f : V → ℝ) (A B : V → ℂ) (k ℓ : V) : ℂ :=
  ∫ ω, (f ω : ℂ) * A (ω - k) * conj (B (ω - ℓ))

/-- `Π_{kℓ} = ∫ f(ω) A(ω-k) A(-ω-ℓ) dω`. -/
def pseudoCov (f : V → ℝ) (A : V → ℂ) (k ℓ : V) : ℂ :=
  ∫ ω, (f ω : ℂ) * A (ω - k) * A (-ω - ℓ)

/-- `v_k = ∫ f(ω) |A(ω-k)|² dω`. -/
def locVar (f : V → ℝ) (A : V → ℂ) (k : V) : ℝ :=
  ∫ ω, f ω * ‖A (ω - k)‖ ^ 2

/-- `Π` is a `Σ` with the reflected, conjugated window `B(η) = conj(A(-η))` at `-ℓ`. -/
lemma pseudoCov_eq_locCov (f : V → ℝ) (A : V → ℂ) (k ℓ : V) :
    pseudoCov f A k ℓ = locCov f A (fun η => conj (A (-η))) k (-ℓ) := by
  unfold pseudoCov locCov
  congr 1; funext ω
  rw [Complex.conj_conj, show -(ω - -ℓ) = -ω - ℓ by abel]

lemma RapidDecay.reflect_conj {A : V → ℂ} (hA : RapidDecay A) :
    RapidDecay (fun η => conj (A (-η))) := by
  intro M
  obtain ⟨C, hC⟩ := hA M
  exact ⟨C, fun w => by simpa [Complex.norm_conj, norm_neg] using hC (-w)⟩

/-- Integrability of `(1+|η|)^p |A(η)|²` for continuous rapidly decreasing `A`. -/
lemma integrable_weight_normSq {A : V → ℂ} (hA : RapidDecay A) (hAc : Continuous A) (p : ℝ) :
    Integrable (fun η : V => (1 + ‖η‖) ^ p * ‖A η‖ ^ 2) := by
  have hd : RapidDecay (fun η : V => ‖A η‖ ^ 2) := by
    intro M
    obtain ⟨C, hC0, hC⟩ := hA.nonneg_const M
    obtain ⟨C', hC0', hC'⟩ := hA.nonneg_const 0
    refine ⟨C' * C, fun w => ?_⟩
    have h0 := hC' w
    simp only [neg_zero, rpow_zero, mul_one] at h0
    rw [norm_pow, norm_norm, sq, mul_assoc]
    exact mul_le_mul h0 (hC w) (norm_nonneg _) hC0'
  refine (hd.mul_weight p).integrable (Continuous.aestronglyMeasurable ?_)
  exact ((continuous_const.add continuous_norm).rpow_const
    (fun w => Or.inl (one_add_norm_pos w).ne')).mul (hAc.norm.pow 2)

section Elliptic

variable {f : V → ℝ} {c C s : ℝ}

/-- **Lemma `lem:loc`(a), upper half**: `v_k ≤ (C/c) (∫ (1+|η|)^{|s|} |A|²) f(k)`. -/
theorem locVar_le (hc : 0 < c) (hlow : ∀ ω, c * (1 + ‖ω‖) ^ (-s) ≤ f ω)
    (hup : ∀ ω, f ω ≤ C * (1 + ‖ω‖) ^ (-s)) {A : V → ℂ} (hA : RapidDecay A) (hAc : Continuous A)
    (k : V) :
    locVar f A k ≤ (C / c) * (∫ η : V, (1 + ‖η‖) ^ |s| * ‖A η‖ ^ 2) * f k := by
  have hfpos : ∀ x, 0 ≤ f x := fun x =>
    le_trans (mul_nonneg hc.le (rpow_nonneg (by positivity) _)) (hlow x)
  have hint := ((integrable_weight_normSq hA hAc |s|).comp_sub_right k).const_mul ((C / c) * f k)
  unfold locVar
  calc ∫ ω, f ω * ‖A (ω - k)‖ ^ 2
      ≤ ∫ ω, (C / c) * f k * ((1 + ‖ω - k‖) ^ |s| * ‖A (ω - k)‖ ^ 2) := by
        apply integral_mono_of_nonneg (Filter.Eventually.of_forall fun ω =>
          mul_nonneg (hfpos ω) (sq_nonneg _)) hint
        refine Filter.Eventually.of_forall fun ω => ?_
        have hp := peetre_upper_abs hc hlow hup ω k
        have : f ω * ‖A (ω - k)‖ ^ 2 ≤ (C / c) * (1 + ‖ω - k‖) ^ |s| * f k * ‖A (ω - k)‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hp (sq_nonneg _)
        linarith [this]
    _ = (C / c) * (∫ η : V, (1 + ‖η‖) ^ |s| * ‖A η‖ ^ 2) * f k := by
        rw [integral_const_mul, integral_sub_right_eq_self
          (fun η : V => (1 + ‖η‖) ^ |s| * ‖A η‖ ^ 2) k]
        ring

/-- **Lemma `lem:loc`(a), lower half**: `(c/C) (∫ (1+|η|)^{-|s|} |A|²) f(k) ≤ v_k`. -/
theorem le_locVar (hc : 0 < c) (hlow : ∀ ω, c * (1 + ‖ω‖) ^ (-s) ≤ f ω)
    (hup : ∀ ω, f ω ≤ C * (1 + ‖ω‖) ^ (-s)) (hf : AEStronglyMeasurable f)
    {A : V → ℂ} (hA : RapidDecay A) (hAc : Continuous A) (k : V) :
    (c / C) * (∫ η : V, (1 + ‖η‖) ^ (-|s|) * ‖A η‖ ^ 2) * f k ≤ locVar f A k := by
  have hfpos : ∀ x, 0 ≤ f x := fun x =>
    le_trans (mul_nonneg hc.le (rpow_nonneg (by positivity) _)) (hlow x)
  have hint := ((integrable_weight_normSq hA hAc (-|s|)).comp_sub_right k).const_mul ((c / C) * f k)
  have hintU := ((integrable_weight_normSq hA hAc |s|).comp_sub_right k).const_mul ((C / c) * f k)
  have hmeas : AEStronglyMeasurable (fun ω => f ω * ‖A (ω - k)‖ ^ 2) :=
    hf.mul ((hAc.comp (continuous_id.sub continuous_const)).norm.pow 2).aestronglyMeasurable
  have hintF : Integrable (fun ω => f ω * ‖A (ω - k)‖ ^ 2) := by
    refine hintU.mono' hmeas (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hfpos ω) (sq_nonneg _))]
    have hp := peetre_upper_abs hc hlow hup ω k
    have : f ω * ‖A (ω - k)‖ ^ 2 ≤ (C / c) * (1 + ‖ω - k‖) ^ |s| * f k * ‖A (ω - k)‖ ^ 2 :=
      mul_le_mul_of_nonneg_right hp (sq_nonneg _)
    linarith [this]
  unfold locVar
  calc (c / C) * (∫ η : V, (1 + ‖η‖) ^ (-|s|) * ‖A η‖ ^ 2) * f k
      = ∫ ω, (c / C) * f k * ((1 + ‖ω - k‖) ^ (-|s|) * ‖A (ω - k)‖ ^ 2) := by
        rw [integral_const_mul, integral_sub_right_eq_self
          (fun η : V => (1 + ‖η‖) ^ (-|s|) * ‖A η‖ ^ 2) k]
        ring
    _ ≤ ∫ ω, f ω * ‖A (ω - k)‖ ^ 2 := by
        apply integral_mono hint hintF
        intro ω
        have hp := peetre_lower_abs hc hlow hup ω k
        have : (c / C) * (1 + ‖ω - k‖) ^ (-|s|) * f k * ‖A (ω - k)‖ ^ 2 ≤ f ω * ‖A (ω - k)‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hp (sq_nonneg _)
        dsimp only
        linarith [this]

/-- The lower constant of Lemma `lem:loc`(a) is positive when `A ≢ 0`. -/
lemma integral_weight_normSq_pos {A : V → ℂ} (hA : RapidDecay A) (hAc : Continuous A)
    {η₀ : V} (hη₀ : A η₀ ≠ 0) (p : ℝ) : 0 < ∫ η : V, (1 + ‖η‖) ^ p * ‖A η‖ ^ 2 := by
  apply integral_pos_of_integrable_nonneg_ne_zero (x := η₀)
  · exact ((continuous_const.add continuous_norm).rpow_const
      (fun w => Or.inl (one_add_norm_pos w).ne')).mul (hAc.norm.pow 2)
  · exact integrable_weight_normSq hA hAc p
  · intro η; exact mul_nonneg (rpow_nonneg (by positivity) _) (sq_nonneg _)
  · exact mul_ne_zero (rpow_pos_of_pos (by positivity) _).ne' (pow_ne_zero _ (norm_ne_zero_iff.2 hη₀))

/-- **Lemma `lem:loc`(a)**: `v_k ≍ f(k)` for all `k`, with explicit positive constants. -/
theorem locVar_asymp (hc : 0 < c) (hlow : ∀ ω, c * (1 + ‖ω‖) ^ (-s) ≤ f ω)
    (hup : ∀ ω, f ω ≤ C * (1 + ‖ω‖) ^ (-s)) (hf : AEStronglyMeasurable f)
    {A : V → ℂ} (hA : RapidDecay A) (hAc : Continuous A) (hA0 : ∃ η, A η ≠ 0) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ k, a * f k ≤ locVar f A k ∧ locVar f A k ≤ b * f k := by
  obtain ⟨η₀, hη₀⟩ := hA0
  have hC : 0 < C := by
    have h1 := (hlow 0).trans (hup 0)
    have hp : 0 < (1 + ‖(0 : V)‖) ^ (-s) := rpow_pos_of_pos (by positivity) _
    nlinarith
  refine ⟨(c / C) * ∫ η : V, (1 + ‖η‖) ^ (-|s|) * ‖A η‖ ^ 2,
    (C / c) * ∫ η : V, (1 + ‖η‖) ^ |s| * ‖A η‖ ^ 2,
    mul_pos (div_pos hc hC) (integral_weight_normSq_pos hA hAc hη₀ _),
    mul_pos (div_pos hC hc) (integral_weight_normSq_pos hA hAc hη₀ _),
    fun k => ⟨le_locVar hc hlow hup hf hA hAc k, locVar_le hc hlow hup hA hAc k⟩⟩

/-- **Lemma `lem:loc`(b), first form**: `|Σ_{kℓ}| ≤ K_M (1+|k-ℓ|)^{-M} √(f(k) f(ℓ))` for every `M ≥ 0`. -/
theorem norm_locCov_le (hc : 0 < c) (hlow : ∀ ω, c * (1 + ‖ω‖) ^ (-s) ≤ f ω)
    (hup : ∀ ω, f ω ≤ C * (1 + ‖ω‖) ^ (-s)) {A B : V → ℂ} (hA : RapidDecay A) (hB : RapidDecay B)
    {M : ℝ} (hM : 0 ≤ M) :
    ∃ K : ℝ, ∀ k ℓ, ‖locCov f A B k ℓ‖ ≤ K * (1 + ‖k - ℓ‖) ^ (-M) * √(f k * f ℓ) := by
  have hfpos : ∀ x, 0 ≤ f x := fun x =>
    le_trans (mul_nonneg hc.le (rpow_nonneg (by positivity) _)) (hlow x)
  have hC : 0 < C := by
    have h1 := (hlow 0).trans (hup 0)
    have hp : 0 < (1 + ‖(0 : V)‖) ^ (-s) := rpow_pos_of_pos (by positivity) _
    nlinarith
  set N : ℝ := (Module.finrank ℝ V : ℝ) + 1
  set h : ℝ := |s| / 2
  obtain ⟨CA, hCA0, hCA⟩ := hA.nonneg_const (M + N + h)
  obtain ⟨CB, hCB0, hCB⟩ := hB.nonneg_const (M + h)
  set I : ℝ := ∫ η : V, (1 + ‖η‖) ^ (-N)
  refine ⟨(C / c) * CA * CB * I, fun k ℓ => ?_⟩
  set r := √(f k * f ℓ)
  have hr : 0 ≤ r := sqrt_nonneg _
  have hpt : ∀ ω, ‖(f ω : ℂ) * A (ω - k) * conj (B (ω - ℓ))‖ ≤
      ((C / c) * CA * CB * r * (1 + ‖k - ℓ‖) ^ (-M)) * (1 + ‖ω - k‖) ^ (-N) := by
    intro ω
    have hP : 0 < 1 + ‖ω - k‖ := by positivity
    have hQ : 0 < 1 + ‖ω - ℓ‖ := by positivity
    rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (hfpos ω)]
    have hg := peetre_geomMean hc hlow hup ω k ℓ
    have hAk := hCA (ω - k)
    have hBl := hCB (ω - ℓ)
    have h1 : f ω * ‖A (ω - k)‖ * ‖B (ω - ℓ)‖ ≤
        ((C / c) * (1 + ‖ω - k‖) ^ h * (1 + ‖ω - ℓ‖) ^ h * r) *
          (CA * (1 + ‖ω - k‖) ^ (-(M + N + h))) * (CB * (1 + ‖ω - ℓ‖) ^ (-(M + h))) := by
      apply mul_le_mul (mul_le_mul hg hAk (norm_nonneg _) (le_trans (hfpos ω) hg)) hBl
        (norm_nonneg _)
      exact mul_nonneg (le_trans (hfpos ω) hg) (mul_nonneg hCA0 (rpow_nonneg hP.le _))
    have e1 : (1 + ‖ω - k‖) ^ h * (1 + ‖ω - k‖) ^ (-(M + N + h)) = (1 + ‖ω - k‖) ^ (-(M + N)) := by
      rw [← rpow_add hP]; ring_nf
    have e2 : (1 + ‖ω - ℓ‖) ^ h * (1 + ‖ω - ℓ‖) ^ (-(M + h)) = (1 + ‖ω - ℓ‖) ^ (-M) := by
      rw [← rpow_add hQ]; ring_nf
    have h2 : ((C / c) * (1 + ‖ω - k‖) ^ h * (1 + ‖ω - ℓ‖) ^ h * r) *
          (CA * (1 + ‖ω - k‖) ^ (-(M + N + h))) * (CB * (1 + ‖ω - ℓ‖) ^ (-(M + h))) =
        ((C / c) * CA * CB * r) * ((1 + ‖ω - k‖) ^ (-(M + N)) * (1 + ‖ω - ℓ‖) ^ (-M)) := by
      rw [← e1, ← e2]; ring
    have hK : 0 ≤ (C / c) * CA * CB * r := by
      have : 0 ≤ C / c := div_nonneg hC.le hc.le
      positivity
    calc f ω * ‖A (ω - k)‖ * ‖B (ω - ℓ)‖ ≤ _ := h1
      _ = _ := h2
      _ ≤ ((C / c) * CA * CB * r) * ((1 + ‖k - ℓ‖) ^ (-M) * (1 + ‖ω - k‖) ^ (-N)) :=
          mul_le_mul_of_nonneg_left (weight_conv_le hM ω k ℓ) hK
      _ = _ := by ring
  have := norm_integral_le_weight (by simp [N]) k hpt
  unfold locCov
  calc _ ≤ _ := this
    _ = (C / c) * CA * CB * I * (1 + ‖k - ℓ‖) ^ (-M) * r := by ring

/-- **Lemma `lem:loc`(b)**, `Σ` part, as in the paper:
`|Σ_{kℓ}| ≤ C_M (1+|k-ℓ|)^{-M} √(v_k v_ℓ)` (for `A = B` the window of `v`). -/
theorem norm_locCov_le_sqrt_var (hc : 0 < c) (hlow : ∀ ω, c * (1 + ‖ω‖) ^ (-s) ≤ f ω)
    (hup : ∀ ω, f ω ≤ C * (1 + ‖ω‖) ^ (-s)) (hf : AEStronglyMeasurable f)
    {A B : V → ℂ} (hA : RapidDecay A) (hAc : Continuous A) (hA0 : ∃ η, A η ≠ 0) (hB : RapidDecay B)
    {M : ℝ} (hM : 0 ≤ M) :
    ∃ K : ℝ, ∀ k ℓ, ‖locCov f A B k ℓ‖ ≤
      K * (1 + ‖k - ℓ‖) ^ (-M) * √(locVar f A k * locVar f A ℓ) := by
  have hfpos : ∀ x, 0 ≤ f x := fun x =>
    le_trans (mul_nonneg hc.le (rpow_nonneg (by positivity) _)) (hlow x)
  obtain ⟨K, hK⟩ := norm_locCov_le hc hlow hup hA hB hM
  obtain ⟨a, b, ha, hb, hab⟩ := locVar_asymp hc hlow hup hf hA hAc hA0
  refine ⟨K / a, fun k ℓ => ?_⟩
  have hK0 : 0 ≤ K := by
    have := (norm_nonneg _).trans (hK 0 0)
    simp only [sub_self, norm_zero, add_zero, one_rpow, mul_one] at this
    by_contra hneg
    push Not at hneg
    have hsq : 0 < √(f 0 * f 0) := by
      rw [sqrt_mul_self (hfpos 0)]
      exact lt_of_lt_of_le (mul_pos hc (rpow_pos_of_pos (by positivity) _)) (hlow 0)
    nlinarith
  have hfk : a * √(f k * f ℓ) ≤ √(locVar f A k * locVar f A ℓ) := by
    have e : a * √(f k * f ℓ) = √((a * f k) * (a * f ℓ)) := by
      rw [show (a * f k) * (a * f ℓ) = a ^ 2 * (f k * f ℓ) by ring, sqrt_mul (sq_nonneg a),
        sqrt_sq ha.le]
    rw [e]
    exact sqrt_le_sqrt (mul_le_mul (hab k).1 (hab ℓ).1 (mul_nonneg ha.le (hfpos ℓ))
      (le_trans (mul_nonneg ha.le (hfpos k)) (hab k).1))
  have hw : 0 ≤ (1 + ‖k - ℓ‖) ^ (-M) := rpow_nonneg (by positivity) _
  calc ‖locCov f A B k ℓ‖ ≤ K * (1 + ‖k - ℓ‖) ^ (-M) * √(f k * f ℓ) := hK k ℓ
    _ = (K / a) * (1 + ‖k - ℓ‖) ^ (-M) * (a * √(f k * f ℓ)) := by field_simp
    _ ≤ (K / a) * (1 + ‖k - ℓ‖) ^ (-M) * √(locVar f A k * locVar f A ℓ) :=
        mul_le_mul_of_nonneg_left hfk (mul_nonneg (div_nonneg hK0 ha.le) hw)

/-- **Lemma `lem:loc`(b)**, `Π` part, as in the paper:
`|Π_{kℓ}| ≤ C_M (1+|k+ℓ|)^{-M} √(v_k v_ℓ)`. -/
theorem norm_pseudoCov_le_sqrt_var (hc : 0 < c) (hlow : ∀ ω, c * (1 + ‖ω‖) ^ (-s) ≤ f ω)
    (hup : ∀ ω, f ω ≤ C * (1 + ‖ω‖) ^ (-s)) (hf : AEStronglyMeasurable f)
    {A : V → ℂ} (hA : RapidDecay A) (hAc : Continuous A) (hA0 : ∃ η, A η ≠ 0)
    {M : ℝ} (hM : 0 ≤ M) :
    ∃ K : ℝ, ∀ k ℓ, ‖pseudoCov f A k ℓ‖ ≤
      K * (1 + ‖k + ℓ‖) ^ (-M) * √(locVar f A k * locVar f A ℓ) := by
  have hfpos : ∀ x, 0 ≤ f x := fun x =>
    le_trans (mul_nonneg hc.le (rpow_nonneg (by positivity) _)) (hlow x)
  obtain ⟨K, hK⟩ := norm_locCov_le hc hlow hup hA hA.reflect_conj hM
  obtain ⟨a, b, ha, hb, hab⟩ := locVar_asymp hc hlow hup hf hA hAc hA0
  -- `f(-ℓ) ≤ (C/c) f(ℓ)` follows from the two-sided bound (no evenness of `f` is needed).
  have hC : 0 < C := by
    have h1 := (hlow 0).trans (hup 0)
    have hp : 0 < (1 + ‖(0 : V)‖) ^ (-s) := rpow_pos_of_pos (by positivity) _
    nlinarith
  have hrefl : ∀ ℓ : V, f (-ℓ) ≤ (C / c) * f ℓ := by
    intro ℓ
    have h1 := hup (-ℓ)
    have h2 := hlow ℓ
    rw [norm_neg] at h1
    have hp : 0 < (1 + ‖ℓ‖) ^ (-s) := rpow_pos_of_pos (by positivity) _
    calc f (-ℓ) ≤ C * (1 + ‖ℓ‖) ^ (-s) := h1
      _ = (C / c) * (c * (1 + ‖ℓ‖) ^ (-s)) := by field_simp
      _ ≤ (C / c) * f ℓ := mul_le_mul_of_nonneg_left h2 (div_nonneg hC.le hc.le)
  have hK0 : 0 ≤ K := by
    have := (norm_nonneg _).trans (hK 0 0)
    simp only [sub_self, norm_zero, add_zero, one_rpow, mul_one] at this
    by_contra hneg
    push Not at hneg
    have hsq : 0 < √(f 0 * f 0) := by
      rw [sqrt_mul_self (hfpos 0)]
      exact lt_of_lt_of_le (mul_pos hc (rpow_pos_of_pos (by positivity) _)) (hlow 0)
    nlinarith
  refine ⟨K * √(C / c) / a, fun k ℓ => ?_⟩
  rw [pseudoCov_eq_locCov]
  have h1 := hK k (-ℓ)
  rw [sub_neg_eq_add] at h1
  have hw : 0 ≤ (1 + ‖k + ℓ‖) ^ (-M) := rpow_nonneg (by positivity) _
  have hsq : √(f k * f (-ℓ)) ≤ √(C / c) * √(f k * f ℓ) := by
    rw [← sqrt_mul (div_nonneg hC.le hc.le)]
    apply sqrt_le_sqrt
    calc f k * f (-ℓ) ≤ f k * ((C / c) * f ℓ) := mul_le_mul_of_nonneg_left (hrefl ℓ) (hfpos k)
      _ = C / c * (f k * f ℓ) := by ring
  have hfk : a * √(f k * f ℓ) ≤ √(locVar f A k * locVar f A ℓ) := by
    have e : a * √(f k * f ℓ) = √((a * f k) * (a * f ℓ)) := by
      rw [show (a * f k) * (a * f ℓ) = a ^ 2 * (f k * f ℓ) by ring, sqrt_mul (sq_nonneg a),
        sqrt_sq ha.le]
    rw [e]
    exact sqrt_le_sqrt (mul_le_mul (hab k).1 (hab ℓ).1 (mul_nonneg ha.le (hfpos ℓ))
      (le_trans (mul_nonneg ha.le (hfpos k)) (hab k).1))
  calc _ ≤ K * (1 + ‖k + ℓ‖) ^ (-M) * √(f k * f (-ℓ)) := h1
    _ ≤ K * (1 + ‖k + ℓ‖) ^ (-M) * (√(C / c) * √(f k * f ℓ)) :=
        mul_le_mul_of_nonneg_left hsq (mul_nonneg hK0 hw)
    _ = (K * √(C / c) / a) * (1 + ‖k + ℓ‖) ^ (-M) * (a * √(f k * f ℓ)) := by
        field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hfk
        (mul_nonneg (div_nonneg (mul_nonneg hK0 (sqrt_nonneg _)) ha.le) hw)

end Elliptic

/-! ### Instantiation with the taper `χ̂` -/

/-- **Lemma `lem:loc`** for the tapered Fourier coefficients of the paper: `χ ∈ C_c^∞` with `χ̂ ≢ 0`, `f` measurable
with `c(1+|ω|)^{-s} ≤ f ≤ C(1+|ω|)^{-s}`. Then (a) `v_k ≍ f(k)` for all `k`, and (b) for every `M ≥ 0`,
`|Σ_{kℓ}| ≤ C_M (1+|k-ℓ|)^{-M} √(v_k v_ℓ)` and `|Π_{kℓ}| ≤ C_M (1+|k+ℓ|)^{-M} √(v_k v_ℓ)`, where
`Σ_{kℓ} = ∫ f χ̂(ω-k) conj(χ̂(ω-ℓ))`, `Π_{kℓ} = ∫ f χ̂(ω-k) χ̂(-ω-ℓ)`, `v_k = ∫ f |χ̂(ω-k)|²`. -/
theorem lem_loc_taper {χ : V → ℂ} (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ) (hs : HasCompactSupport χ)
    (hχ0 : ∃ η, paperFT χ η ≠ 0) {f : V → ℝ} {c C s : ℝ} (hc : 0 < c)
    (hlow : ∀ ω, c * (1 + ‖ω‖) ^ (-s) ≤ f ω) (hup : ∀ ω, f ω ≤ C * (1 + ‖ω‖) ^ (-s))
    (hf : AEStronglyMeasurable f) {M : ℝ} (hM : 0 ≤ M) :
    (∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ k, a * f k ≤ locVar f (paperFT χ) k ∧
        locVar f (paperFT χ) k ≤ b * f k) ∧
    (∃ K : ℝ, ∀ k ℓ, ‖locCov f (paperFT χ) (paperFT χ) k ℓ‖ ≤
        K * (1 + ‖k - ℓ‖) ^ (-M) * √(locVar f (paperFT χ) k * locVar f (paperFT χ) ℓ)) ∧
    (∃ K : ℝ, ∀ k ℓ, ‖pseudoCov f (paperFT χ) k ℓ‖ ≤
        K * (1 + ‖k + ℓ‖) ^ (-M) * √(locVar f (paperFT χ) k * locVar f (paperFT χ) ℓ)) := by
  have hA := paperFT_rapidDecay hχ hs
  have hAc : Continuous (paperFT χ) := (contDiff_paperFT hχ hs).continuous
  exact ⟨locVar_asymp hc hlow hup hf hA hAc hχ0,
    norm_locCov_le_sqrt_var hc hlow hup hf hA hAc hχ0 hA hM,
    norm_pseudoCov_le_sqrt_var hc hlow hup hf hA hAc hχ0 hM⟩

end GaussianLean

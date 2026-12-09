import Mathlib
import GaussianLean.Fourier.TaperedCosines

/-!
# Localized Fourier analysis XII: the diagonal entries of `𝒯 - I` on the tapered cosines (H5, second item)
(paper: singularity half of Theorem `thm:dichotomy`, *The diagonal entries*:
"`⟨(𝒯-I)𝐞_k, 𝐞_k⟩ = Q_{f'}(ψ_k)/Q_f(ψ_k) - 1`. By the same computation for `f'` and Lemma `lem:loc`, this equals
`δ_k + O(|k|^{-M})` with `δ_k = v_{f'}(k)/v_f(k) - 1 = v_{f'-f}(k)/v_f(k)`.")

## Main results
* `cosDiag_eq`: for an **even** `g` with `|g| ≤ K f`, `Q_g(ψ_k) = ½ v_g(k) + ½ ∫ g Re(A(ω-k)A(-ω-k))`, and
  `cosDiag_sub_half_le`: the cross term is `O((1+2|k|)^{-M} f(k))` for every `M`.
* `diag_entry_approx`: for even `f, f'` satisfying Assumption `ass:A` (same exponent), with `d = f' - f`,
  `|Q_{f'}(ψ_k)/Q_f(ψ_k) - 1 - v_{f'-f}(k)/v_f(k)| ≤ K (1+2|k|)^{-M}` for `|k| ≥ R₀`, i.e. the paper's
  `t_k = δ_k + O(|k|^{-M})`.
* `ratio_expansion`, `diag_asymptotics`: from expansions `v_f(k) = P c₀(k)|k|^{-s} + O(|k|^{-s-δ})` and
  `v_{f'}(k) - v_f(k) = P Δ(k)|k|^{-s-γ} + O(|k|^{-s-γ-δ})`, the diagonal entries satisfy
  `t_k = (Δ(k)/c₀(k))|k|^{-γ} + O(|k|^{-γ-δ})` — exactly the second item of `ClassicalFacts.tapered_cosines`.
The expansions themselves are what Lemma `lem:smooth` (`GaussianLean/Fourier/Smoothing.lean`, `lem_smooth`) gives for the cut-off
homogeneous jet terms plus Peetre for the remainder; the symbol bounds of the cut-off homogeneous terms
`(1-η₀)e(ω/|ω|)|ω|^{-2β-γ}` (differentiating a `C²` function on the sphere composed with `ω/|ω|`) are not
formalized, so the expansions enter as hypotheses.
-/

open Real MeasureTheory Complex
open scoped ComplexConjugate

noncomputable section

set_option linter.unusedSectionVars false

namespace GaussianLean

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- `|x + conj y|² = |x|² + |y|² + 2 Re(x y)`. -/
lemma norm_add_conj_sq (x y : ℂ) : ‖x + conj y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 + 2 * (x * y).re := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_add]
  simp only [Complex.normSq_conj, Complex.conj_conj]

lemma cosHat_sq (A : V → ℂ) (k ω : V) :
    ‖cosHat A k ω‖ ^ 2 = (1 / 4) * (‖A (ω - k)‖ ^ 2 + ‖A (-ω - k)‖ ^ 2 +
      2 * (A (ω - k) * A (-ω - k)).re) := by
  unfold cosHat
  rw [norm_mul, mul_pow, norm_add_conj_sq]
  norm_num

section Diag

variable {f : V → ℝ} {c C s : ℝ}

/-- Integrability of `g |A(ω-k)| |A(ω-k')|`-type products, from the pointwise form of Lemma `lem:loc`. -/
lemma integrable_g_mul {g : V → ℝ} (hgm : AEStronglyMeasurable g) {Kg : ℝ}
    (hg : ∀ ω, |g ω| ≤ Kg * f ω) (hc : 0 < c) (hlow : ∀ ω, c * (1 + ‖ω‖) ^ (-s) ≤ f ω)
    (hup : ∀ ω, f ω ≤ C * (1 + ‖ω‖) ^ (-s)) {A B : V → ℂ} (hA : RapidDecay A) (hB : RapidDecay B)
    (hAc : Continuous A) (hBc : Continuous B) (k ℓ : V) :
    Integrable (fun ω => g ω * (‖A (ω - k)‖ * ‖B (ω - ℓ)‖)) := by
  set N : ℝ := (Module.finrank ℝ V : ℝ) + 1
  have hN : (Module.finrank ℝ V : ℝ) < N := by simp [N]
  obtain ⟨K, hK, hpt⟩ := pointwise_loc hc hlow hup hA hB le_rfl N
  have hKg : 0 ≤ Kg := by
    have hf0 : 0 < f 0 := lt_of_lt_of_le (mul_pos hc (rpow_pos_of_pos (by positivity) _)) (hlow 0)
    have := (abs_nonneg _).trans (hg 0)
    exact nonneg_of_mul_nonneg_left this hf0
  refine ((integrable_weight_sub hN k).const_mul (Kg * (K * √(f k * f ℓ) * (1 + ‖k - ℓ‖) ^ (-0 : ℝ)))).mono'
    (hgm.mul ((hAc.comp (continuous_id.sub continuous_const)).norm.mul
      (hBc.comp (continuous_id.sub continuous_const)).norm).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ ‖A (ω - k)‖ * ‖B (ω - ℓ)‖)]
  have h1 := hpt ω k ℓ
  calc |g ω| * (‖A (ω - k)‖ * ‖B (ω - ℓ)‖) ≤ Kg * f ω * (‖A (ω - k)‖ * ‖B (ω - ℓ)‖) :=
        mul_le_mul_of_nonneg_right (hg ω) (by positivity)
    _ = Kg * (f ω * ‖A (ω - k)‖ * ‖B (ω - ℓ)‖) := by ring
    _ ≤ Kg * (K * √(f k * f ℓ) * (1 + ‖k - ℓ‖) ^ (-0 : ℝ) * (1 + ‖ω - k‖) ^ (-N)) :=
        mul_le_mul_of_nonneg_left h1 hKg
    _ = _ := by ring

/-- **`Q_g(ψ_k) = ½ v_g(k) + ½ ∫ g Re(A(ω-k)A(-ω-k))`** for even `g` with `|g| ≤ K f`. -/
theorem cosDiag_eq {g : V → ℝ} (hgm : AEStronglyMeasurable g) {Kg : ℝ}
    (hg : ∀ ω, |g ω| ≤ Kg * f ω) (hge : ∀ ω, g (-ω) = g ω) (hc : 0 < c)
    (hlow : ∀ ω, c * (1 + ‖ω‖) ^ (-s) ≤ f ω) (hup : ∀ ω, f ω ≤ C * (1 + ‖ω‖) ^ (-s))
    {A : V → ℂ} (hA : RapidDecay A) (hAc : Continuous A) (k : V) :
    cosDiag g A k = (1 / 2) * locVar g A k + (1 / 2) * ∫ ω, g ω * (A (ω - k) * A (-ω - k)).re := by
  set A' : V → ℂ := fun η => A (-η)
  have hA' : RapidDecay A' := by
    intro M; obtain ⟨C, hC⟩ := hA M; exact ⟨C, fun w => by simpa [A', norm_neg] using hC (-w)⟩
  have hA'c : Continuous A' := hAc.comp continuous_neg
  have e' : ∀ ω, A (-ω - k) = A' (ω - -k) := fun ω => by
    show A (-ω - k) = A (-(ω - -k)); congr 1; abel
  have i1 : Integrable (fun ω => g ω * ‖A (ω - k)‖ ^ 2) := by
    have := integrable_g_mul hgm hg hc hlow hup hA hA hAc hAc k k
    simpa [sq] using this
  have i2 : Integrable (fun ω => g ω * ‖A (-ω - k)‖ ^ 2) := by
    have := integrable_g_mul hgm hg hc hlow hup hA' hA' hA'c hA'c (-k) (-k)
    simpa [sq, e'] using this
  have i3 : Integrable (fun ω => g ω * (A (ω - k) * A (-ω - k)).re) := by
    have h := integrable_g_mul hgm hg hc hlow hup hA hA' hAc hA'c k (-k)
    refine h.abs.mono' (hgm.mul (Continuous.aestronglyMeasurable (by fun_prop)))
      (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ ‖A (ω - k)‖ * ‖A' (ω - -k)‖)]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    rw [← e']
    exact (Complex.abs_re_le_norm _).trans (by rw [norm_mul])
  have hsym : ∫ ω, g ω * ‖A (-ω - k)‖ ^ 2 = locVar g A k := by
    unfold locVar
    rw [← integral_neg_eq_self]
    congr 1; funext ω
    rw [hge, neg_neg]
  unfold cosDiag
  simp_rw [cosHat_sq]
  have e : (fun ω => g ω * ((1 / 4) * (‖A (ω - k)‖ ^ 2 + ‖A (-ω - k)‖ ^ 2 +
      2 * (A (ω - k) * A (-ω - k)).re))) = fun ω => (1 / 4) * (g ω * ‖A (ω - k)‖ ^ 2) +
      (1 / 4) * (g ω * ‖A (-ω - k)‖ ^ 2) + (1 / 2) * (g ω * (A (ω - k) * A (-ω - k)).re) := by
    funext ω; ring
  rw [e]
  have a1 : ∫ ω, ((1 / 4) * (g ω * ‖A (ω - k)‖ ^ 2) + (1 / 4) * (g ω * ‖A (-ω - k)‖ ^ 2) +
      (1 / 2) * (g ω * (A (ω - k) * A (-ω - k)).re)) =
      (∫ ω, ((1 / 4) * (g ω * ‖A (ω - k)‖ ^ 2) + (1 / 4) * (g ω * ‖A (-ω - k)‖ ^ 2))) +
        ∫ ω, (1 / 2) * (g ω * (A (ω - k) * A (-ω - k)).re) :=
    integral_add ((i1.const_mul _).add (i2.const_mul _)) (i3.const_mul _)
  have a2 : ∫ ω, ((1 / 4) * (g ω * ‖A (ω - k)‖ ^ 2) + (1 / 4) * (g ω * ‖A (-ω - k)‖ ^ 2)) =
      (∫ ω, (1 / 4) * (g ω * ‖A (ω - k)‖ ^ 2)) + ∫ ω, (1 / 4) * (g ω * ‖A (-ω - k)‖ ^ 2) :=
    integral_add (i1.const_mul _) (i2.const_mul _)
  rw [a1, a2, integral_const_mul, integral_const_mul, integral_const_mul, hsym]
  unfold locVar
  ring

/-- **The cross term is negligible**: for even `g` with `|g| ≤ K_g f` and every `M ≥ 0`,
`|Q_g(ψ_k) - ½ v_g(k)| ≤ K (1+2|k|)^{-M} f(k)`. -/
theorem cosDiag_sub_half_le (hc : 0 < c) (hlow : ∀ ω, c * (1 + ‖ω‖) ^ (-s) ≤ f ω)
    (hup : ∀ ω, f ω ≤ C * (1 + ‖ω‖) ^ (-s)) {A : V → ℂ} (hA : RapidDecay A) (hAc : Continuous A)
    {Kg : ℝ} {M : ℝ} (hM : 0 ≤ M) :
    ∃ K, ∀ (g : V → ℝ), AEStronglyMeasurable g → (∀ ω, |g ω| ≤ Kg * f ω) → (∀ ω, g (-ω) = g ω) →
      ∀ k, |cosDiag g A k - (1 / 2) * locVar g A k| ≤ K * (1 + 2 * ‖k‖) ^ (-M) * f k := by
  have hfpos : ∀ x, 0 ≤ f x := fun x =>
    le_trans (mul_nonneg hc.le (rpow_nonneg (by positivity) _)) (hlow x)
  set A' : V → ℂ := fun η => A (-η)
  have hA' : RapidDecay A' := by
    intro M; obtain ⟨C, hC⟩ := hA M; exact ⟨C, fun w => by simpa [A', norm_neg] using hC (-w)⟩
  set N : ℝ := (Module.finrank ℝ V : ℝ) + 1
  have hN : (Module.finrank ℝ V : ℝ) < N := by simp [N]
  obtain ⟨K, hK, hpt⟩ := pointwise_loc hc hlow hup hA hA' hM N
  set R := C / c
  have hR1 : 1 ≤ R := one_le_C_div_c hc hlow hup
  set I := ∫ η : V, (1 + ‖η‖) ^ (-N)
  refine ⟨(1 / 2) * |Kg| * K * R * I, fun g hgm hg hge k => ?_⟩
  rw [cosDiag_eq hgm hg hge hc hlow hup hA hAc k, add_sub_cancel_left, abs_mul,
    abs_of_pos (by norm_num : (0:ℝ) < 1 / 2)]
  have e' : ∀ ω, A (-ω - k) = A' (ω - -k) := fun ω => by
    show A (-ω - k) = A (-(ω - -k)); congr 1; abel
  have hkk : ‖k - -k‖ = 2 * ‖k‖ := by
    rw [sub_neg_eq_add, ← two_smul ℝ k, norm_smul]; norm_num
  have hsq : √(f k * f (-k)) ≤ R * f k := by
    have h1 := f_neg_le hc hlow hup k
    calc √(f k * f (-k)) ≤ √((R * f k) ^ 2) := sqrt_le_sqrt (by nlinarith [hfpos k, hfpos (-k)])
      _ = R * f k := sqrt_sq (by have := hfpos k; positivity)
  have hb : ∀ ω, ‖g ω * (A (ω - k) * A (-ω - k)).re‖ ≤
      (|Kg| * K * √(f k * f (-k)) * (1 + 2 * ‖k‖) ^ (-M)) * (1 + ‖ω - k‖) ^ (-N) := by
    intro ω
    rw [Real.norm_eq_abs, abs_mul]
    have h1 := hpt ω k (-k)
    rw [hkk] at h1
    have hre : |(A (ω - k) * A (-ω - k)).re| ≤ ‖A (ω - k)‖ * ‖A' (ω - -k)‖ := by
      rw [← e', ← norm_mul]; exact Complex.abs_re_le_norm _
    calc |g ω| * |(A (ω - k) * A (-ω - k)).re| ≤ (|Kg| * f ω) * (‖A (ω - k)‖ * ‖A' (ω - -k)‖) :=
          mul_le_mul ((hg ω).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (hfpos ω))) hre
            (abs_nonneg _) (by have := hfpos ω; positivity)
      _ = |Kg| * (f ω * ‖A (ω - k)‖ * ‖A' (ω - -k)‖) := by ring
      _ ≤ |Kg| * (K * √(f k * f (-k)) * (1 + 2 * ‖k‖) ^ (-M) * (1 + ‖ω - k‖) ^ (-N)) :=
          mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
      _ = _ := by ring
  have := norm_integral_le_weight hN k hb
  rw [Real.norm_eq_abs] at this
  have hw : 0 ≤ (1 + 2 * ‖k‖) ^ (-M) := rpow_nonneg (by positivity) _
  have hI : 0 ≤ I := integral_nonneg fun η => rpow_nonneg (by positivity) _
  calc (1 / 2) * |∫ ω, g ω * (A (ω - k) * A (-ω - k)).re|
      ≤ (1 / 2) * ((|Kg| * K * √(f k * f (-k)) * (1 + 2 * ‖k‖) ^ (-M)) * I) :=
        mul_le_mul_of_nonneg_left this (by norm_num)
    _ ≤ (1 / 2) * ((|Kg| * K * (R * f k) * (1 + 2 * ‖k‖) ^ (-M)) * I) := by
        gcongr
    _ = _ := by ring

/-- **The diagonal entries: `t_k = δ_k + O(|k|^{-M})`.** Let `f, f'` be even, measurable, and satisfy
Assumption `ass:A` with the same exponent `s`. Then for every `M ≥ 0` there are `R₀, K` such that for `|k| ≥ R₀`,
`Q_f(ψ_k) > 0` and `|(Q_{f'}(ψ_k)/Q_f(ψ_k) - 1) - (v_{f'}(k)/v_f(k) - 1)| ≤ K (1+2|k|)^{-M}`. -/
theorem diag_entry_approx {f f' : V → ℝ} {c C c' C' s : ℝ} (hc : 0 < c)
    (hlow : ∀ ω, c * (1 + ‖ω‖) ^ (-s) ≤ f ω) (hup : ∀ ω, f ω ≤ C * (1 + ‖ω‖) ^ (-s))
    (hc' : 0 < c') (hlow' : ∀ ω, c' * (1 + ‖ω‖) ^ (-s) ≤ f' ω)
    (hup' : ∀ ω, f' ω ≤ C' * (1 + ‖ω‖) ^ (-s))
    (hfm : AEStronglyMeasurable f) (hfm' : AEStronglyMeasurable f')
    (hfe : ∀ ω, f (-ω) = f ω) (hfe' : ∀ ω, f' (-ω) = f' ω)
    {A : V → ℂ} (hA : RapidDecay A) (hAc : Continuous A) (hA0 : ∃ η, A η ≠ 0) {M : ℝ} (hM : 0 ≤ M) :
    ∃ R₀ K : ℝ, ∀ k, R₀ ≤ ‖k‖ → 0 < cosDiag f A k ∧
      |(cosDiag f' A k / cosDiag f A k - 1) - (locVar f' A k / locVar f A k - 1)| ≤
        K * (1 + 2 * ‖k‖) ^ (-M) := by
  have hfpos : ∀ x, 0 < f x := fun x =>
    lt_of_lt_of_le (mul_pos hc (rpow_pos_of_pos (by positivity) _)) (hlow x)
  have hfpos' : ∀ x, 0 < f' x := fun x =>
    lt_of_lt_of_le (mul_pos hc' (rpow_pos_of_pos (by positivity) _)) (hlow' x)
  set Kg := C' / c
  have hKg : ∀ ω, |f' ω| ≤ Kg * f ω := by
    intro ω
    rw [abs_of_pos (hfpos' ω)]
    have hp : 0 < (1 + ‖ω‖) ^ (-s) := rpow_pos_of_pos (by positivity) _
    calc f' ω ≤ C' * (1 + ‖ω‖) ^ (-s) := hup' ω
      _ = Kg * (c * (1 + ‖ω‖) ^ (-s)) := by simp only [Kg]; field_simp
      _ ≤ Kg * f ω := mul_le_mul_of_nonneg_left (hlow ω) (by
          have : 0 < C' := by
            have h1 := (hlow' 0).trans (hup' 0)
            have hp0 : 0 < (1 + ‖(0 : V)‖) ^ (-s) := rpow_pos_of_pos (by positivity) _
            nlinarith
          positivity)
  have hK1 : ∀ ω, |f ω| ≤ 1 * f ω := fun ω => by rw [one_mul, abs_of_pos (hfpos ω)]
  obtain ⟨Ke, hKe⟩ := cosDiag_sub_half_le hc hlow hup hA hAc (Kg := 1) hM
  obtain ⟨Ke', hKe'⟩ := cosDiag_sub_half_le hc hlow hup hA hAc (Kg := Kg) hM
  obtain ⟨Ks, hKs⟩ := cosDiag_sub_half_le hc hlow hup hA hAc (Kg := 1) zero_le_one
  obtain ⟨α, β, hα, hβ, hab⟩ := locVar_asymp hc hlow hup hfm hA hAc hA0
  obtain ⟨α', β', hα', hβ', hab'⟩ := locVar_asymp hc' hlow' hup' hfm' hA hAc hA0
  have hKs0 : 0 ≤ Ks := by
    have h := (abs_nonneg _).trans (hKs f hfm hK1 hfe 0)
    simp only [norm_zero, mul_zero, add_zero, one_rpow, mul_one] at h
    exact nonneg_of_mul_nonneg_left h (hfpos 0)
  have hKe0 : 0 ≤ Ke := by
    have h := (abs_nonneg _).trans (hKe f hfm hK1 hfe 0)
    simp only [norm_zero, mul_zero, add_zero, one_rpow, mul_one] at h
    exact nonneg_of_mul_nonneg_left h (hfpos 0)
  have hKe0' : 0 ≤ Ke' := by
    have h := (abs_nonneg _).trans (hKe' f' hfm' hKg hfe' 0)
    simp only [norm_zero, mul_zero, add_zero, one_rpow, mul_one] at h
    exact nonneg_of_mul_nonneg_left h (hfpos 0)
  set Cg := C' / c'
  refine ⟨4 * Ks / α, 4 * Ke' / α + 4 * (β' * Kg) * Ke / α ^ 2, fun k hk => ?_⟩
  set ε := (1 + 2 * ‖k‖) ^ (-M)
  have hε : 0 ≤ ε := rpow_nonneg (by positivity) _
  set F := f k
  have hF := hfpos k
  set a := cosDiag f A k
  set a' := cosDiag f' A k
  set b := locVar f A k
  set b' := locVar f' A k
  have he := hKe f hfm hK1 hfe k
  have he' := hKe' f' hfm' hKg hfe' k
  have hes := hKs f hfm hK1 hfe k
  have hb : α * F ≤ b := (hab k).1
  have hb' : b' ≤ β' * f' k := (hab' k).2
  have hb'F : b' ≤ β' * Kg * F := by
    have := hKg k
    rw [abs_of_pos (hfpos' k)] at this
    calc b' ≤ β' * f' k := hb'
      _ ≤ β' * (Kg * F) := mul_le_mul_of_nonneg_left this hβ'.le
      _ = _ := by ring
  have hb'0 : 0 ≤ b' := le_trans (mul_nonneg hα'.le (hfpos' k).le) (hab' k).1
  -- threshold: the cross term is at most `α F / 4`
  have hthr : Ks * (1 + 2 * ‖k‖) ^ (-1 : ℝ) ≤ α / 4 := by
    rw [rpow_neg_one, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    have : 4 * Ks / α ≤ ‖k‖ := hk
    rw [div_le_iff₀ hα] at this
    nlinarith
  have ha_low : α * F / 4 ≤ a := by
    have h1 : |a - (1 / 2) * b| ≤ α / 4 * F := hes.trans (by
      calc Ks * (1 + 2 * ‖k‖) ^ (-1 : ℝ) * F ≤ α / 4 * F := mul_le_mul_of_nonneg_right hthr hF.le)
    have := neg_abs_le (a - (1 / 2) * b)
    nlinarith
  have ha : 0 < a := lt_of_lt_of_le (by positivity) ha_low
  have hbpos : 0 < b := lt_of_lt_of_le (by positivity) hb
  refine ⟨ha, ?_⟩
  -- the algebra: `a'/a - b'/b = (e' b - b' e)/(a b)` with `a = b/2 + e`, `a' = b'/2 + e'`
  set e := a - (1 / 2) * b
  set e' := a' - (1 / 2) * b'
  have hkey : (a' / a - 1) - (b' / b - 1) = e' / a - b' * e / (a * b) := by
    simp only [e, e']; field_simp; ring
  rw [hkey]
  have t1 : |e' / a| ≤ 4 * Ke' / α * ε := by
    rw [abs_div, abs_of_pos ha, div_le_iff₀ ha]
    calc |e'| ≤ Ke' * ε * F := he'
      _ = 4 * Ke' / α * ε * (α * F / 4) := by field_simp
      _ ≤ 4 * Ke' / α * ε * a := mul_le_mul_of_nonneg_left ha_low (by positivity)
  have t2 : |b' * e / (a * b)| ≤ 4 * (β' * Kg) * Ke / α ^ 2 * ε := by
    rw [abs_div, abs_mul, abs_of_nonneg hb'0, abs_of_pos (mul_pos ha hbpos),
      div_le_iff₀ (mul_pos ha hbpos)]
    have hKg0 : 0 ≤ Kg := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hKg 0)) (hfpos 0)
    calc b' * |e| ≤ (β' * Kg * F) * (Ke * ε * F) :=
          mul_le_mul hb'F he (abs_nonneg _) (by positivity)
      _ = 4 * (β' * Kg) * Ke / α ^ 2 * ε * ((α * F / 4) * (α * F)) := by field_simp
      _ ≤ 4 * (β' * Kg) * Ke / α ^ 2 * ε * (a * b) := by
          apply mul_le_mul_of_nonneg_left (mul_le_mul ha_low hb (by positivity) ha.le)
          positivity
  calc |e' / a - b' * e / (a * b)| ≤ |e' / a| + |b' * e / (a * b)| := abs_sub _ _
    _ ≤ 4 * Ke' / α * ε + 4 * (β' * Kg) * Ke / α ^ 2 * ε := add_le_add t1 t2
    _ = _ := by ring

/-- **Ratio of expansions.** If `|x - PΔρ^{-σ-γ}| ≤ E₁ρ^{-σ-γ-δ}`, `|y - P c₀ ρ^{-σ}| ≤ E₂ρ^{-σ-δ}`,
`y ≥ P m ρ^{-σ}/2`, `m ≤ c₀ ≤ c̄`, `|Δ| ≤ D`, `ρ > 0`, then `|x/y - (Δ/c₀)ρ^{-γ}| ≤ K ρ^{-γ-δ}` with
`K = 2(c̄E₁ + DE₂)/(P m²)`. (Used with `x = v_{f'-f}(k)`, `y = v_f(k)`, `ρ = |k|`, `σ = 2β`, `γ = γ*`.) -/
lemma ratio_expansion {P c₀ m cbar Δ D x y ρ σ γ δ E₁ E₂ : ℝ} (hP : 0 < P) (hm : 0 < m)
    (hc₀ : m ≤ c₀) (hc₀' : c₀ ≤ cbar) (hΔ : |Δ| ≤ D) (hρ : 0 < ρ)
    (hx : |x - P * Δ * ρ ^ (-σ - γ)| ≤ E₁ * ρ ^ (-σ - γ - δ))
    (hy : |y - P * c₀ * ρ ^ (-σ)| ≤ E₂ * ρ ^ (-σ - δ)) (hyl : P * m * ρ ^ (-σ) / 2 ≤ y) :
    |x / y - Δ / c₀ * ρ ^ (-γ)| ≤ 2 * (cbar * E₁ + D * E₂) / (P * m ^ 2) * ρ ^ (-γ - δ) := by
  have hc0 : 0 < c₀ := lt_of_lt_of_le hm hc₀
  have hrs : 0 < ρ ^ (-σ) := rpow_pos_of_pos hρ _
  have hy0 : 0 < y := lt_of_lt_of_le (by positivity) hyl
  have hE₁ : 0 ≤ E₁ := by
    have := (abs_nonneg _).trans hx
    exact nonneg_of_mul_nonneg_left this (rpow_pos_of_pos hρ _)
  have hE₂ : 0 ≤ E₂ := by
    have := (abs_nonneg _).trans hy
    exact nonneg_of_mul_nonneg_left this (rpow_pos_of_pos hρ _)
  have hD : 0 ≤ D := (abs_nonneg _).trans hΔ
  have hcbar : 0 ≤ cbar := le_trans hm.le (hc₀.trans hc₀')
  have e1 : ρ ^ (-σ - γ) = ρ ^ (-σ) * ρ ^ (-γ) := by rw [← rpow_add hρ]; ring_nf
  have e2 : ρ ^ (-σ - γ - δ) = ρ ^ (-σ) * ρ ^ (-γ - δ) := by rw [← rpow_add hρ]; ring_nf
  have e3 : ρ ^ (-γ) * ρ ^ (-σ - δ) = ρ ^ (-σ) * ρ ^ (-γ - δ) := by
    rw [← rpow_add hρ, ← rpow_add hρ]; ring_nf
  have key : x / y - Δ / c₀ * ρ ^ (-γ) =
      (c₀ * (x - P * Δ * ρ ^ (-σ - γ)) - Δ * ρ ^ (-γ) * (y - P * c₀ * ρ ^ (-σ))) / (y * c₀) := by
    rw [e1]; field_simp; ring
  rw [key, abs_div, abs_of_pos (mul_pos hy0 hc0), div_le_iff₀ (mul_pos hy0 hc0)]
  have hnum : |c₀ * (x - P * Δ * ρ ^ (-σ - γ)) - Δ * ρ ^ (-γ) * (y - P * c₀ * ρ ^ (-σ))| ≤
      (cbar * E₁ + D * E₂) * (ρ ^ (-σ) * ρ ^ (-γ - δ)) := by
    have hrg : 0 < ρ ^ (-γ) := rpow_pos_of_pos hρ _
    calc _ ≤ |c₀ * (x - P * Δ * ρ ^ (-σ - γ))| + |Δ * ρ ^ (-γ) * (y - P * c₀ * ρ ^ (-σ))| :=
          abs_sub _ _
      _ = c₀ * |x - P * Δ * ρ ^ (-σ - γ)| + |Δ| * ρ ^ (-γ) * |y - P * c₀ * ρ ^ (-σ)| := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_pos hc0, abs_of_pos hrg]
      _ ≤ cbar * (E₁ * ρ ^ (-σ - γ - δ)) + D * ρ ^ (-γ) * (E₂ * ρ ^ (-σ - δ)) := by
          gcongr
      _ = (cbar * E₁ + D * E₂) * (ρ ^ (-σ) * ρ ^ (-γ - δ)) := by
          rw [e2, show D * ρ ^ (-γ) * (E₂ * ρ ^ (-σ - δ)) = D * E₂ * (ρ ^ (-γ) * ρ ^ (-σ - δ)) by ring,
            e3]
          ring
  refine hnum.trans ?_
  have hden : P * m ^ 2 * ρ ^ (-σ) / 2 ≤ y * c₀ := by
    calc P * m ^ 2 * ρ ^ (-σ) / 2 = (P * m * ρ ^ (-σ) / 2) * m := by ring
      _ ≤ y * c₀ := mul_le_mul hyl hc₀ hm.le hy0.le
  have hK : 0 ≤ 2 * (cbar * E₁ + D * E₂) / (P * m ^ 2) * ρ ^ (-γ - δ) := by
    have : 0 ≤ cbar := le_trans hm.le (hc₀.trans hc₀')
    positivity
  calc (cbar * E₁ + D * E₂) * (ρ ^ (-σ) * ρ ^ (-γ - δ))
      = 2 * (cbar * E₁ + D * E₂) / (P * m ^ 2) * ρ ^ (-γ - δ) * (P * m ^ 2 * ρ ^ (-σ) / 2) := by
        field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hden hK

/-- **Diagonal asymptotics of `𝒯 - I` on the tapered cosines** (H5, second item), from the expansions of the
localized variances. Let `f, f'` be even, measurable, satisfy Assumption `ass:A` with exponent `s ≥ 0`, and suppose
that for `|k| ≥ K₁`
* `|v_f(k) - P c₀(k) |k|^{-s}| ≤ E₂ |k|^{-s-δ}` with `m ≤ c₀(k) ≤ c̄`, and
* `|v_{f'}(k) - v_f(k) - P Δ(k) |k|^{-s-γ}| ≤ E₁ |k|^{-s-γ-δ}` with `|Δ(k)| ≤ D`
(these are what Lemma `lem:smooth` gives for the jet terms, with `P = ‖χ̂‖²`, `c₀(k) = c₀(k/|k|)`,
`Δ(k) = Δc(k/|k|)`). Then `t_k = Q_{f'}(ψ_k)/Q_f(ψ_k) - 1` satisfies
`|t_k - (Δ(k)/c₀(k)) |k|^{-γ}| ≤ K |k|^{-γ-δ}` for `|k| ≥ R`. -/
theorem diag_asymptotics {f f' : V → ℝ} {c C c' C' s : ℝ} (hs : 0 ≤ s) (hc : 0 < c)
    (hlow : ∀ ω, c * (1 + ‖ω‖) ^ (-s) ≤ f ω) (hup : ∀ ω, f ω ≤ C * (1 + ‖ω‖) ^ (-s))
    (hc' : 0 < c') (hlow' : ∀ ω, c' * (1 + ‖ω‖) ^ (-s) ≤ f' ω)
    (hup' : ∀ ω, f' ω ≤ C' * (1 + ‖ω‖) ^ (-s))
    (hfm : AEStronglyMeasurable f) (hfm' : AEStronglyMeasurable f')
    (hfe : ∀ ω, f (-ω) = f ω) (hfe' : ∀ ω, f' (-ω) = f' ω)
    {A : V → ℂ} (hA : RapidDecay A) (hAc : Continuous A) (hA0 : ∃ η, A η ≠ 0)
    {P m cbar D γ δ E₁ E₂ K₁ : ℝ} (hP : 0 < P) (hm : 0 < m) (hγδ : 0 ≤ γ + δ)
    (c₀ Δ : V → ℝ) (hc₀ : ∀ k, m ≤ c₀ k) (hc₀' : ∀ k, c₀ k ≤ cbar) (hΔ : ∀ k, |Δ k| ≤ D)
    (hEf : ∀ k, K₁ ≤ ‖k‖ → |locVar f A k - P * c₀ k * ‖k‖ ^ (-s)| ≤ E₂ * ‖k‖ ^ (-s - δ))
    (hEd : ∀ k, K₁ ≤ ‖k‖ →
      |(locVar f' A k - locVar f A k) - P * Δ k * ‖k‖ ^ (-s - γ)| ≤ E₁ * ‖k‖ ^ (-s - γ - δ)) :
    ∃ R K : ℝ, ∀ k, R ≤ ‖k‖ →
      |(cosDiag f' A k / cosDiag f A k - 1) - Δ k / c₀ k * ‖k‖ ^ (-γ)| ≤ K * ‖k‖ ^ (-γ - δ) := by
  obtain ⟨R₀, K, hK⟩ := diag_entry_approx hc hlow hup hc' hlow' hup' hfm hfm' hfe hfe' hA hAc hA0 hγδ
  obtain ⟨α, β, hα, hβ, hab⟩ := locVar_asymp hc hlow hup hfm hA hAc hA0
  set m' := min m (2 * α * c * (2 : ℝ) ^ (-s) / P)
  have hm' : 0 < m' := lt_min hm (by positivity)
  refine ⟨max (max R₀ K₁) 1, |K| + 2 * (cbar * E₁ + D * E₂) / (P * m' ^ 2), fun k hk => ?_⟩
  have hk1 : 1 ≤ ‖k‖ := le_trans (le_max_right _ _) hk
  have hkR : R₀ ≤ ‖k‖ := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hk
  have hkK : K₁ ≤ ‖k‖ := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hk
  have hρ : 0 < ‖k‖ := by linarith
  obtain ⟨-, happ⟩ := hK k hkR
  -- lower bound `v_f(k) ≥ P m' |k|^{-s} / 2`
  have hyl : P * m' * ‖k‖ ^ (-s) / 2 ≤ locVar f A k := by
    have h1 : α * (c * (1 + ‖k‖) ^ (-s)) ≤ locVar f A k :=
      le_trans (mul_le_mul_of_nonneg_left (hlow k) hα.le) (hab k).1
    have h2 : (2 : ℝ) ^ (-s) * ‖k‖ ^ (-s) ≤ (1 + ‖k‖) ^ (-s) := by
      rw [← mul_rpow (by norm_num) hρ.le]
      exact rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
    have h3 : P * m' ≤ 2 * α * c * (2 : ℝ) ^ (-s) := by
      have := min_le_right m (2 * α * c * (2 : ℝ) ^ (-s) / P)
      calc P * m' ≤ P * (2 * α * c * (2 : ℝ) ^ (-s) / P) := mul_le_mul_of_nonneg_left this hP.le
        _ = _ := by field_simp
    calc P * m' * ‖k‖ ^ (-s) / 2 ≤ 2 * α * c * (2 : ℝ) ^ (-s) * ‖k‖ ^ (-s) / 2 := by
          gcongr
      _ = α * (c * ((2 : ℝ) ^ (-s) * ‖k‖ ^ (-s))) := by ring
      _ ≤ α * (c * (1 + ‖k‖) ^ (-s)) := by gcongr
      _ ≤ _ := h1
  have hratio := ratio_expansion (P := P) (m := m') (cbar := cbar) (D := D) (σ := s) (γ := γ) (δ := δ)
    hP hm' ((min_le_left _ _).trans (hc₀ k)) (hc₀' k) (hΔ k) hρ (hEd k hkK) (hEf k hkK) hyl
  have hyl0 : 0 < locVar f A k := lt_of_lt_of_le (by positivity) hyl
  have hδk : locVar f' A k / locVar f A k - 1 = (locVar f' A k - locVar f A k) / locVar f A k := by
    field_simp
  -- `(1+2|k|)^{-(γ+δ)} ≤ |k|^{-γ-δ}`
  have hw : (1 + 2 * ‖k‖) ^ (-(γ + δ)) ≤ ‖k‖ ^ (-γ - δ) := by
    rw [show -γ - δ = -(γ + δ) by ring]
    exact rpow_le_rpow_of_nonpos hρ (by linarith) (by linarith)
  calc |(cosDiag f' A k / cosDiag f A k - 1) - Δ k / c₀ k * ‖k‖ ^ (-γ)|
      ≤ |(cosDiag f' A k / cosDiag f A k - 1) - (locVar f' A k / locVar f A k - 1)| +
          |(locVar f' A k / locVar f A k - 1) - Δ k / c₀ k * ‖k‖ ^ (-γ)| := abs_sub_le _ _ _
    _ ≤ |K| * ‖k‖ ^ (-γ - δ) + 2 * (cbar * E₁ + D * E₂) / (P * m' ^ 2) * ‖k‖ ^ (-γ - δ) := by
        apply add_le_add
        · exact happ.trans (mul_le_mul (le_abs_self K) hw (rpow_nonneg (by positivity) _)
            (abs_nonneg _))
        · rw [hδk]; exact hratio
    _ = _ := by ring

end Diag

end GaussianLean

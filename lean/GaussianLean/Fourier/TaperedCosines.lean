import Mathlib
import GaussianLean.Fourier.Localization

/-!
# Localized Fourier analysis VII: the Gram matrix of the tapered cosines
(paper: singularity half of Theorem `thm:dichotomy`, *Bessel bound*:
"`Q_f(ψ_k, ψ_ℓ)` is a linear combination, with coefficients of modulus `¼`, of `Σ_{kℓ}`, `Π_{kℓ}` and their
conjugates. By Lemma `lem:loc`, `|Q_f(ψ_k,ψ_ℓ)| ≤ C_M{(1+|k-ℓ|)^{-M} + (1+|k+ℓ|)^{-M}}√(v_k v_ℓ)`. Also
`Q_f(ψ_k) = ½(v_k + Re Π_kk)` with `|Π_kk| ≤ C_M(1+2|k|)^{-M} v_k`, so there is `R₀` such that `Q_f(ψ_k) ≥ v_k/4` for
`|k| ≥ R₀`.")

For `ψ_k(t) = Re{χ(t) e^{ik·t}}` the paper's Fourier transform is
`ψ̂_k(ω) = ½(χ̂(ω-k) + conj χ̂(-ω-k))` (`cosHat`), and `Q_f(ψ_k, ψ_ℓ) = ∫ f ψ̂_k conj ψ̂_ℓ` (`cosForm`),
`Q_f(ψ_k) = ∫ f |ψ̂_k|²` (`cosDiag`). We work with a general rapidly decreasing continuous window `A` (= `χ̂`).

## Main results
* `pointwise_loc`: the pointwise form of Lemma `lem:loc`(b),
  `f(ω)|A(ω-k)||B(ω-ℓ)| ≤ K √(f(k)f(ℓ)) (1+|k-ℓ|)^{-M} (1+|ω-k|)^{-N}`.
* `norm_cosForm_le`: `|Q_f(ψ_k,ψ_ℓ)| ≤ K {(1+|k-ℓ|)^{-M} + (1+|k+ℓ|)^{-M}} √(f(k) f(ℓ))`.
* `cosDiag_ge`: there is `R₀` with `Q_f(ψ_k) ≥ a f(k)/8` for `|k| ≥ R₀` (`a` the constant of Lemma `lem:loc`(a)).
* `normalized_cosGram_le`: the normalized Gram entries
  `|Q_f(ψ_k,ψ_ℓ)|/√(Q_f(ψ_k)Q_f(ψ_ℓ)) ≤ K' {(1+|k-ℓ|)^{-M} + (1+|k+ℓ|)^{-M}}` for `|k|, |ℓ| ≥ R₀`.
-/

open Real MeasureTheory Complex
open scoped ComplexConjugate

noncomputable section

set_option linter.unusedSectionVars false

namespace GaussianLean

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- `ψ̂_k(ω) = ½(A(ω-k) + conj A(-ω-k))`, the transform of the tapered cosine `Re{χ e^{ik·t}}`. -/
def cosHat (A : V → ℂ) (k ω : V) : ℂ := (1 / 2 : ℂ) * (A (ω - k) + conj (A (-ω - k)))

/-- `Q_f(ψ_k, ψ_ℓ) = ∫ f ψ̂_k conj ψ̂_ℓ`. -/
def cosForm (f : V → ℝ) (A : V → ℂ) (k ℓ : V) : ℂ :=
  ∫ ω, (f ω : ℂ) * cosHat A k ω * conj (cosHat A ℓ ω)

/-- `Q_f(ψ_k) = ∫ f |ψ̂_k|²`. -/
def cosDiag (f : V → ℝ) (A : V → ℂ) (k : V) : ℝ := ∫ ω, f ω * ‖cosHat A k ω‖ ^ 2

section Gram

variable {f : V → ℝ} {c C s : ℝ}

/-- **Pointwise form of Lemma `lem:loc`(b).** -/
theorem pointwise_loc (hc : 0 < c) (hlow : ∀ ω, c * (1 + ‖ω‖) ^ (-s) ≤ f ω)
    (hup : ∀ ω, f ω ≤ C * (1 + ‖ω‖) ^ (-s)) {A B : V → ℂ} (hA : RapidDecay A) (hB : RapidDecay B)
    {M : ℝ} (hM : 0 ≤ M) (N : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ ω k ℓ, f ω * ‖A (ω - k)‖ * ‖B (ω - ℓ)‖ ≤
      K * √(f k * f ℓ) * (1 + ‖k - ℓ‖) ^ (-M) * (1 + ‖ω - k‖) ^ (-N) := by
  have hfpos : ∀ x, 0 ≤ f x := fun x =>
    le_trans (mul_nonneg hc.le (rpow_nonneg (by positivity) _)) (hlow x)
  have hC : 0 < C := by
    have h1 := (hlow 0).trans (hup 0)
    have hp : 0 < (1 + ‖(0 : V)‖) ^ (-s) := rpow_pos_of_pos (by positivity) _
    nlinarith
  set h : ℝ := |s| / 2
  obtain ⟨CA, hCA0, hCA⟩ := hA.nonneg_const (M + N + h)
  obtain ⟨CB, hCB0, hCB⟩ := hB.nonneg_const (M + h)
  refine ⟨(C / c) * CA * CB, by have := div_nonneg hC.le hc.le; positivity, fun ω k ℓ => ?_⟩
  set r := √(f k * f ℓ)
  have hP : 0 < 1 + ‖ω - k‖ := by positivity
  have hQ : 0 < 1 + ‖ω - ℓ‖ := by positivity
  have hg := peetre_geomMean hc hlow hup ω k ℓ
  have h1 : f ω * ‖A (ω - k)‖ * ‖B (ω - ℓ)‖ ≤
      ((C / c) * (1 + ‖ω - k‖) ^ h * (1 + ‖ω - ℓ‖) ^ h * r) *
        (CA * (1 + ‖ω - k‖) ^ (-(M + N + h))) * (CB * (1 + ‖ω - ℓ‖) ^ (-(M + h))) := by
    apply mul_le_mul (mul_le_mul hg (hCA _) (norm_nonneg _) (le_trans (hfpos ω) hg)) (hCB _)
      (norm_nonneg _)
    exact mul_nonneg (le_trans (hfpos ω) hg) (mul_nonneg hCA0 (rpow_nonneg hP.le _))
  have e1 : (1 + ‖ω - k‖) ^ h * (1 + ‖ω - k‖) ^ (-(M + N + h)) = (1 + ‖ω - k‖) ^ (-(M + N)) := by
    rw [← rpow_add hP]; ring_nf
  have e2 : (1 + ‖ω - ℓ‖) ^ h * (1 + ‖ω - ℓ‖) ^ (-(M + h)) = (1 + ‖ω - ℓ‖) ^ (-M) := by
    rw [← rpow_add hQ]; ring_nf
  have hK : 0 ≤ (C / c) * CA * CB * r := by
    have : 0 ≤ C / c := div_nonneg hC.le hc.le
    positivity
  calc f ω * ‖A (ω - k)‖ * ‖B (ω - ℓ)‖ ≤ _ := h1
    _ = ((C / c) * CA * CB * r) * ((1 + ‖ω - k‖) ^ (-(M + N)) * (1 + ‖ω - ℓ‖) ^ (-M)) := by
        rw [← e1, ← e2]; ring
    _ ≤ ((C / c) * CA * CB * r) * ((1 + ‖k - ℓ‖) ^ (-M) * (1 + ‖ω - k‖) ^ (-N)) :=
        mul_le_mul_of_nonneg_left (weight_conv_le hM ω k ℓ) hK
    _ = _ := by ring

/-- `f(-x) ≤ (C/c) f(x)`. -/
lemma f_neg_le (hc : 0 < c) (hlow : ∀ ω, c * (1 + ‖ω‖) ^ (-s) ≤ f ω)
    (hup : ∀ ω, f ω ≤ C * (1 + ‖ω‖) ^ (-s)) (x : V) : f (-x) ≤ (C / c) * f x := by
  have hC : 0 < C := by
    have h1 := (hlow 0).trans (hup 0)
    have hp : 0 < (1 + ‖(0 : V)‖) ^ (-s) := rpow_pos_of_pos (by positivity) _
    nlinarith
  have h1 := hup (-x)
  rw [norm_neg] at h1
  have hp : 0 < (1 + ‖x‖) ^ (-s) := rpow_pos_of_pos (by positivity) _
  calc f (-x) ≤ C * (1 + ‖x‖) ^ (-s) := h1
    _ = (C / c) * (c * (1 + ‖x‖) ^ (-s)) := by field_simp
    _ ≤ (C / c) * f x := mul_le_mul_of_nonneg_left (hlow x) (div_nonneg hC.le hc.le)

lemma one_le_C_div_c (hc : 0 < c) (hlow : ∀ ω, c * (1 + ‖ω‖) ^ (-s) ≤ f ω)
    (hup : ∀ ω, f ω ≤ C * (1 + ‖ω‖) ^ (-s)) : 1 ≤ C / c := by
  have h1 := (hlow 0).trans (hup 0)
  have hp : 0 < (1 + ‖(0 : V)‖) ^ (-s) := rpow_pos_of_pos (by positivity) _
  rw [le_div_iff₀ hc, one_mul]
  exact le_of_mul_le_mul_right h1 hp

lemma norm_cosHat_le (A : V → ℂ) (k ω : V) :
    ‖cosHat A k ω‖ ≤ (1 / 2) * (‖A (ω - k)‖ + ‖(fun η => A (-η)) (ω - -k)‖) := by
  unfold cosHat
  rw [norm_mul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine (norm_add_le _ _).trans ?_
  show _ ≤ ‖A (ω - k)‖ + ‖A (-(ω - -k))‖
  rw [Complex.norm_conj, show -(ω - -k) = -ω - k by abel]

/-- **Gram bound for tapered cosines**: `|Q_f(ψ_k,ψ_ℓ)| ≤ K {(1+|k-ℓ|)^{-M} + (1+|k+ℓ|)^{-M}} √(f(k)f(ℓ))`. -/
theorem norm_cosForm_le (hc : 0 < c) (hlow : ∀ ω, c * (1 + ‖ω‖) ^ (-s) ≤ f ω)
    (hup : ∀ ω, f ω ≤ C * (1 + ‖ω‖) ^ (-s)) {A : V → ℂ} (hA : RapidDecay A) {M : ℝ} (hM : 0 ≤ M) :
    ∃ K, ∀ k ℓ, ‖cosForm f A k ℓ‖ ≤
      K * ((1 + ‖k - ℓ‖) ^ (-M) + (1 + ‖k + ℓ‖) ^ (-M)) * √(f k * f ℓ) := by
  have hfpos : ∀ x, 0 ≤ f x := fun x =>
    le_trans (mul_nonneg hc.le (rpow_nonneg (by positivity) _)) (hlow x)
  set A' : V → ℂ := fun η => A (-η)
  have hA' : RapidDecay A' := by
    intro M; obtain ⟨C, hC⟩ := hA M; exact ⟨C, fun w => by simpa [A', norm_neg] using hC (-w)⟩
  set N : ℝ := (Module.finrank ℝ V : ℝ) + 1
  have hN : (Module.finrank ℝ V : ℝ) < N := by simp [N]
  obtain ⟨K1, hK1, h1⟩ := pointwise_loc hc hlow hup hA hA hM N
  obtain ⟨K2, hK2, h2⟩ := pointwise_loc hc hlow hup hA hA' hM N
  obtain ⟨K3, hK3, h3⟩ := pointwise_loc hc hlow hup hA' hA hM N
  obtain ⟨K4, hK4, h4⟩ := pointwise_loc hc hlow hup hA' hA' hM N
  set R := C / c
  have hR1 : 1 ≤ R := one_le_C_div_c hc hlow hup
  set K0 := (K1 + K2 + K3 + K4) * R
  set I := ∫ η : V, (1 + ‖η‖) ^ (-N)
  refine ⟨K0 / 4 * (2 * I), fun k ℓ => ?_⟩
  set r := √(f k * f ℓ)
  set wm := (1 + ‖k - ℓ‖) ^ (-M)
  set wp := (1 + ‖k + ℓ‖) ^ (-M)
  -- square roots with reflected arguments
  have r1 : √(f k * f (-ℓ)) ≤ R * r := by
    calc √(f k * f (-ℓ)) ≤ √(R * (f k * f ℓ)) := sqrt_le_sqrt (by
          have := f_neg_le hc hlow hup ℓ
          nlinarith [hfpos k])
      _ = √R * r := by rw [sqrt_mul (by linarith)]
      _ ≤ R * r := mul_le_mul_of_nonneg_right (by
          rw [sqrt_le_left (by linarith)]; nlinarith) (sqrt_nonneg _)
  have r2 : √(f (-k) * f ℓ) ≤ R * r := by
    calc √(f (-k) * f ℓ) ≤ √(R * (f k * f ℓ)) := sqrt_le_sqrt (by
          have := f_neg_le hc hlow hup k
          nlinarith [hfpos ℓ])
      _ = √R * r := by rw [sqrt_mul (by linarith)]
      _ ≤ R * r := mul_le_mul_of_nonneg_right (by
          rw [sqrt_le_left (by linarith)]; nlinarith) (sqrt_nonneg _)
  have r3 : √(f (-k) * f (-ℓ)) ≤ R * r := by
    calc √(f (-k) * f (-ℓ)) ≤ √(R ^ 2 * (f k * f ℓ)) := sqrt_le_sqrt (by
          have h1 := f_neg_le hc hlow hup k
          have h2 := f_neg_le hc hlow hup ℓ
          calc f (-k) * f (-ℓ) ≤ (R * f k) * (R * f ℓ) :=
                mul_le_mul h1 h2 (hfpos _) (by nlinarith [hfpos k])
            _ = R ^ 2 * (f k * f ℓ) := by ring)
      _ = R * r := by rw [sqrt_mul (by positivity), sqrt_sq (by linarith)]
  have r0 : r ≤ R * r := le_mul_of_one_le_left (sqrt_nonneg _) hR1
  have hpt : ∀ ω, ‖(f ω : ℂ) * cosHat A k ω * conj (cosHat A ℓ ω)‖ ≤
      (K0 / 4 * (wm + wp) * r) * ((1 + ‖ω - k‖) ^ (-N) + (1 + ‖ω - -k‖) ^ (-N)) := by
    intro ω
    rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (hfpos ω)]
    have ck := norm_cosHat_le A k ω
    have cl := norm_cosHat_le A ℓ ω
    set a1 := ‖A (ω - k)‖
    set a2 := ‖A' (ω - -k)‖
    set b1 := ‖A (ω - ℓ)‖
    set b2 := ‖A' (ω - -ℓ)‖
    have t1 := h1 ω k ℓ
    have t2 := h2 ω k (-ℓ)
    have t3 := h3 ω (-k) ℓ
    have t4 := h4 ω (-k) (-ℓ)
    rw [show k - -ℓ = k + ℓ by abel] at t2
    rw [show -k - ℓ = -(k + ℓ) by abel, norm_neg] at t3
    rw [show -k - -ℓ = -(k - ℓ) by abel, norm_neg] at t4
    have hWk : 0 ≤ (1 + ‖ω - k‖) ^ (-N) := rpow_nonneg (by positivity) _
    have hWk' : 0 ≤ (1 + ‖ω - -k‖) ^ (-N) := rpow_nonneg (by positivity) _
    have hwm : 0 ≤ wm := rpow_nonneg (by positivity) _
    have hwp : 0 ≤ wp := rpow_nonneg (by positivity) _
    have hr : 0 ≤ r := sqrt_nonneg _
    have hfω := hfpos ω
    calc f ω * ‖cosHat A k ω‖ * ‖cosHat A ℓ ω‖
        ≤ f ω * ((1 / 2) * (a1 + a2)) * ((1 / 2) * (b1 + b2)) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left ck hfω) cl (norm_nonneg _)
          exact mul_nonneg hfω (by positivity)
      _ = (1 / 4) * (f ω * a1 * b1 + f ω * a1 * b2 + f ω * a2 * b1 + f ω * a2 * b2) := by ring
      _ ≤ (1 / 4) * (K1 * (R * r) * wm * (1 + ‖ω - k‖) ^ (-N) +
            K2 * (R * r) * wp * (1 + ‖ω - k‖) ^ (-N) +
            K3 * (R * r) * wp * (1 + ‖ω - -k‖) ^ (-N) +
            K4 * (R * r) * wm * (1 + ‖ω - -k‖) ^ (-N)) := by
          have u1 : f ω * a1 * b1 ≤ K1 * (R * r) * wm * (1 + ‖ω - k‖) ^ (-N) :=
            t1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left r0 hK1) hwm) hWk)
          have u2 : f ω * a1 * b2 ≤ K2 * (R * r) * wp * (1 + ‖ω - k‖) ^ (-N) :=
            t2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left r1 hK2) hwp) hWk)
          have u3 : f ω * a2 * b1 ≤ K3 * (R * r) * wp * (1 + ‖ω - -k‖) ^ (-N) :=
            t3.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left r2 hK3) hwp) hWk')
          have u4 : f ω * a2 * b2 ≤ K4 * (R * r) * wm * (1 + ‖ω - -k‖) ^ (-N) :=
            t4.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left r3 hK4) hwm) hWk')
          exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add (add_le_add u1 u2) u3) u4)
            (by norm_num)
      _ ≤ (K0 / 4 * (wm + wp) * r) * ((1 + ‖ω - k‖) ^ (-N) + (1 + ‖ω - -k‖) ^ (-N)) := by
          have hR0 : 0 ≤ R := by linarith
          have key : ∀ K x y : ℝ, 0 ≤ K → 0 ≤ x → x ≤ wm + wp → 0 ≤ y →
              y ≤ (1 + ‖ω - k‖) ^ (-N) + (1 + ‖ω - -k‖) ^ (-N) →
              K * x * y ≤ K * (wm + wp) * ((1 + ‖ω - k‖) ^ (-N) + (1 + ‖ω - -k‖) ^ (-N)) :=
            fun K x y hK hx hxw hy hyw =>
              mul_le_mul (mul_le_mul_of_nonneg_left hxw hK) hyw hy (mul_nonneg hK (by positivity))
          have k1 := key K1 wm _ hK1 hwm (by linarith) hWk (by linarith)
          have k2 := key K2 wp _ hK2 hwp (by linarith) hWk (by linarith)
          have k3 := key K3 wp _ hK3 hwp (by linarith) hWk' (by linarith)
          have k4 := key K4 wm _ hK4 hwm (by linarith) hWk' (by linarith)
          have hRr : 0 ≤ R * r := mul_nonneg hR0 hr
          calc (1 / 4) * (K1 * (R * r) * wm * (1 + ‖ω - k‖) ^ (-N) +
                K2 * (R * r) * wp * (1 + ‖ω - k‖) ^ (-N) +
                K3 * (R * r) * wp * (1 + ‖ω - -k‖) ^ (-N) +
                K4 * (R * r) * wm * (1 + ‖ω - -k‖) ^ (-N))
              = (1 / 4) * (R * r) * (K1 * wm * (1 + ‖ω - k‖) ^ (-N) +
                K2 * wp * (1 + ‖ω - k‖) ^ (-N) + K3 * wp * (1 + ‖ω - -k‖) ^ (-N) +
                K4 * wm * (1 + ‖ω - -k‖) ^ (-N)) := by ring
            _ ≤ (1 / 4) * (R * r) * ((K1 + K2 + K3 + K4) * (wm + wp) *
                ((1 + ‖ω - k‖) ^ (-N) + (1 + ‖ω - -k‖) ^ (-N))) := by
                apply mul_le_mul_of_nonneg_left _ (by positivity)
                linarith
            _ = _ := by simp only [K0]; ring
  have hint : Integrable (fun ω : V => (K0 / 4 * (wm + wp) * r) *
      ((1 + ‖ω - k‖) ^ (-N) + (1 + ‖ω - -k‖) ^ (-N))) :=
    ((integrable_weight_sub hN k).add (integrable_weight_sub hN (-k))).const_mul _
  have := norm_integral_le_of_norm_le hint (Filter.Eventually.of_forall hpt)
  rw [integral_const_mul, integral_add (integrable_weight_sub hN k) (integrable_weight_sub hN (-k)),
    integral_weight_sub, integral_weight_sub] at this
  unfold cosForm
  calc _ ≤ _ := this
    _ = K0 / 4 * (2 * I) * (wm + wp) * r := by ring

/-- `‖x + y‖² ≥ ‖x‖² - 2‖x‖‖y‖`. -/
lemma norm_add_sq_ge (x y : ℂ) : ‖x‖ ^ 2 - 2 * ‖x‖ * ‖y‖ ≤ ‖x + y‖ ^ 2 := by
  have h := abs_norm_sub_norm_le x (-y)
  rw [norm_neg, sub_neg_eq_add] at h
  have h2 : (‖x‖ - ‖y‖) ^ 2 ≤ ‖x + y‖ ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h 2
  nlinarith [sq_nonneg ‖y‖]

/-- **Lower bound for the diagonal**: there are `R₀` and `a' > 0` with `Q_f(ψ_k) ≥ a' f(k)` for `|k| ≥ R₀`
(the paper's "`Q_f(ψ_k) ≥ v_k/4` for `|k| ≥ R₀`", with `v_k ≍ f(k)`). -/
theorem cosDiag_ge (hc : 0 < c) (hlow : ∀ ω, c * (1 + ‖ω‖) ^ (-s) ≤ f ω)
    (hup : ∀ ω, f ω ≤ C * (1 + ‖ω‖) ^ (-s)) (hf : AEStronglyMeasurable f)
    {A : V → ℂ} (hA : RapidDecay A) (hAc : Continuous A) (hA0 : ∃ η, A η ≠ 0) :
    ∃ R₀ a' : ℝ, 0 < a' ∧ ∀ k, R₀ ≤ ‖k‖ → a' * f k ≤ cosDiag f A k := by
  have hfpos : ∀ x, 0 ≤ f x := fun x =>
    le_trans (mul_nonneg hc.le (rpow_nonneg (by positivity) _)) (hlow x)
  set A' : V → ℂ := fun η => A (-η)
  have hA' : RapidDecay A' := by
    intro M; obtain ⟨C, hC⟩ := hA M; exact ⟨C, fun w => by simpa [A', norm_neg] using hC (-w)⟩
  have hA'c : Continuous A' := hAc.comp continuous_neg
  set N : ℝ := (Module.finrank ℝ V : ℝ) + 1
  have hN : (Module.finrank ℝ V : ℝ) < N := by simp [N]
  obtain ⟨a, b, ha, hb, hab⟩ := locVar_asymp hc hlow hup hf hA hAc hA0
  obtain ⟨K, hK, h12⟩ := pointwise_loc hc hlow hup hA hA' zero_le_one N
  obtain ⟨K1, hK1, h11⟩ := pointwise_loc hc hlow hup hA hA zero_le_one N
  obtain ⟨K4, hK4, h22⟩ := pointwise_loc hc hlow hup hA' hA' zero_le_one N
  set R := C / c
  have hR1 : 1 ≤ R := one_le_C_div_c hc hlow hup
  set I := ∫ η : V, (1 + ‖η‖) ^ (-N)
  have hI : 0 ≤ I := integral_nonneg fun η => rpow_nonneg (by positivity) _
  set X := K * R * I
  have hX : 0 ≤ X := by have : 0 ≤ R := by linarith
                        positivity
  refine ⟨2 * X / a, a / 8, by positivity, fun k hk => ?_⟩
  -- measurability and integrability
  have hm1 : AEStronglyMeasurable (fun ω => f ω * ‖A (ω - k)‖ ^ 2) :=
    hf.mul ((hAc.comp (continuous_id.sub continuous_const)).norm.pow 2).aestronglyMeasurable
  have hm12 : AEStronglyMeasurable (fun ω => f ω * ‖A (ω - k)‖ * ‖A' (ω - -k)‖) :=
    (hf.mul (hAc.comp (continuous_id.sub continuous_const)).norm.aestronglyMeasurable).mul
      (hA'c.comp (continuous_id.sub continuous_const)).norm.aestronglyMeasurable
  have hi1 : Integrable (fun ω => f ω * ‖A (ω - k)‖ ^ 2) := by
    refine ((integrable_weight_sub hN k).const_mul (K1 * √(f k * f k))).mono' hm1
      (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hfpos ω) (sq_nonneg _))]
    have := h11 ω k k
    simp only [sub_self, norm_zero, add_zero, one_rpow, mul_one] at this
    calc f ω * ‖A (ω - k)‖ ^ 2 = f ω * ‖A (ω - k)‖ * ‖A (ω - k)‖ := by ring
      _ ≤ _ := this
  have hi12 : Integrable (fun ω => f ω * ‖A (ω - k)‖ * ‖A' (ω - -k)‖) := by
    refine ((integrable_weight_sub hN k).const_mul (K * √(f k * f (-k)) * (1 + ‖k - -k‖) ^ (-1 : ℝ))).mono'
      hm12 (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by have := hfpos ω; positivity)]
    exact (h12 ω k (-k)).trans (le_of_eq (by ring))
  have hm22 : AEStronglyMeasurable (fun ω => f ω * ‖A' (ω - -k)‖ ^ 2) :=
    hf.mul ((hA'c.comp (continuous_id.sub continuous_const)).norm.pow 2).aestronglyMeasurable
  have hi22 : Integrable (fun ω => f ω * ‖A' (ω - -k)‖ ^ 2) := by
    refine ((integrable_weight_sub hN (-k)).const_mul (K4 * √(f (-k) * f (-k)))).mono' hm22
      (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hfpos ω) (sq_nonneg _))]
    have := h22 ω (-k) (-k)
    simp only [sub_self, norm_zero, add_zero, one_rpow, mul_one] at this
    calc f ω * ‖A' (ω - -k)‖ ^ 2 = f ω * ‖A' (ω - -k)‖ * ‖A' (ω - -k)‖ := by ring
      _ ≤ _ := this
  have hmc : AEStronglyMeasurable (fun ω => f ω * ‖cosHat A k ω‖ ^ 2) := by
    refine hf.mul (Continuous.aestronglyMeasurable ?_)
    unfold cosHat
    fun_prop
  have hic : Integrable (fun ω => f ω * ‖cosHat A k ω‖ ^ 2) := by
    refine ((hi1.add hi22).const_mul (1 / 2)).mono' hmc (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hfpos ω) (sq_nonneg _))]
    have h := norm_cosHat_le A k ω
    have hsq : ‖cosHat A k ω‖ ^ 2 ≤ (1 / 2) * (‖A (ω - k)‖ ^ 2 + ‖A' (ω - -k)‖ ^ 2) := by
      calc ‖cosHat A k ω‖ ^ 2 ≤ ((1 / 2) * (‖A (ω - k)‖ + ‖A' (ω - -k)‖)) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) h 2
        _ ≤ _ := by nlinarith [sq_nonneg (‖A (ω - k)‖ - ‖A' (ω - -k)‖)]
    calc f ω * ‖cosHat A k ω‖ ^ 2 ≤ f ω * ((1 / 2) * (‖A (ω - k)‖ ^ 2 + ‖A' (ω - -k)‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left hsq (hfpos ω)
      _ = _ := by simp only [Pi.add_apply]; ring
  -- pointwise lower bound
  have hlowpt : ∀ ω, (1 / 4) * (f ω * ‖A (ω - k)‖ ^ 2) - (1 / 2) * (f ω * ‖A (ω - k)‖ * ‖A' (ω - -k)‖)
      ≤ f ω * ‖cosHat A k ω‖ ^ 2 := by
    intro ω
    have h := norm_add_sq_ge (A (ω - k)) (conj (A (-ω - k)))
    rw [Complex.norm_conj] at h
    have e : ‖A' (ω - -k)‖ = ‖A (-ω - k)‖ := by
      show ‖A (-(ω - -k))‖ = _; rw [show -(ω - -k) = -ω - k by abel]
    have ec : ‖cosHat A k ω‖ ^ 2 = (1 / 4) * ‖A (ω - k) + conj (A (-ω - k))‖ ^ 2 := by
      unfold cosHat; rw [norm_mul, mul_pow]; norm_num
    rw [e, ec]
    have := mul_le_mul_of_nonneg_left h (hfpos ω)
    nlinarith [this]
  have hint_low := ((hi1.const_mul (1 / 4)).sub (hi12.const_mul (1 / 2)))
  have hmono : ∫ ω, ((1 / 4) * (f ω * ‖A (ω - k)‖ ^ 2) -
      (1 / 2) * (f ω * ‖A (ω - k)‖ * ‖A' (ω - -k)‖)) ≤ ∫ ω, f ω * ‖cosHat A k ω‖ ^ 2 :=
    integral_mono hint_low hic hlowpt
  rw [integral_sub (hi1.const_mul _) (hi12.const_mul _), integral_const_mul, integral_const_mul] at hmono
  have hv : ∫ ω, f ω * ‖A (ω - k)‖ ^ 2 = locVar f A k := rfl
  rw [hv] at hmono
  -- the cross term
  have hcross : ∫ ω, f ω * ‖A (ω - k)‖ * ‖A' (ω - -k)‖ ≤ X * (1 + 2 * ‖k‖) ^ (-1 : ℝ) * f k := by
    have hb := integral_mono hi12 ((integrable_weight_sub hN k).const_mul
      (K * √(f k * f (-k)) * (1 + ‖k - -k‖) ^ (-1 : ℝ))) (fun ω => (h12 ω k (-k)).trans
        (le_of_eq (by ring)))
    rw [integral_const_mul, integral_weight_sub] at hb
    refine hb.trans ?_
    have hkk : ‖k - -k‖ = 2 * ‖k‖ := by
      rw [sub_neg_eq_add, ← two_smul ℝ k, norm_smul]; norm_num
    rw [hkk]
    have hsq : √(f k * f (-k)) ≤ R * f k := by
      have h1 := f_neg_le hc hlow hup k
      calc √(f k * f (-k)) ≤ √((R * f k) ^ 2) := sqrt_le_sqrt (by
            nlinarith [hfpos k, hfpos (-k)])
        _ = R * f k := sqrt_sq (by have := hfpos k; positivity)
    have hw : 0 ≤ (1 + 2 * ‖k‖) ^ (-1 : ℝ) := rpow_nonneg (by positivity) _
    calc K * √(f k * f (-k)) * (1 + 2 * ‖k‖) ^ (-1 : ℝ) * I
        ≤ K * (R * f k) * (1 + 2 * ‖k‖) ^ (-1 : ℝ) * I := by gcongr
      _ = X * (1 + 2 * ‖k‖) ^ (-1 : ℝ) * f k := by simp only [X]; ring
  -- the choice of `R₀`
  have hsmall : X * (1 + 2 * ‖k‖) ^ (-1 : ℝ) ≤ a / 4 := by
    rw [rpow_neg_one, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    have : 2 * X / a ≤ ‖k‖ := hk
    rw [div_le_iff₀ ha] at this
    nlinarith
  have hfk := hfpos k
  have hvk := (hab k).1
  calc a / 8 * f k = (1 / 4) * (a * f k) - (1 / 2) * ((a / 4) * f k) := by ring
    _ ≤ (1 / 4) * locVar f A k - (1 / 2) * (X * (1 + 2 * ‖k‖) ^ (-1 : ℝ) * f k) := by
        gcongr
    _ ≤ (1 / 4) * locVar f A k - (1 / 2) * ∫ ω, f ω * ‖A (ω - k)‖ * ‖A' (ω - -k)‖ := by
        linarith [hcross]
    _ ≤ cosDiag f A k := hmono

/-- **Normalized Gram entries of the tapered cosines** (the hypothesis of the Schur test in the paper):
for `|k|, |ℓ| ≥ R₀`, `|Q_f(ψ_k,ψ_ℓ)|/√(Q_f(ψ_k) Q_f(ψ_ℓ)) ≤ K {(1+|k-ℓ|)^{-M} + (1+|k+ℓ|)^{-M}}`. -/
theorem normalized_cosGram_le (hc : 0 < c) (hlow : ∀ ω, c * (1 + ‖ω‖) ^ (-s) ≤ f ω)
    (hup : ∀ ω, f ω ≤ C * (1 + ‖ω‖) ^ (-s)) (hf : AEStronglyMeasurable f)
    {A : V → ℂ} (hA : RapidDecay A) (hAc : Continuous A) (hA0 : ∃ η, A η ≠ 0) {M : ℝ} (hM : 0 ≤ M) :
    ∃ R₀ K : ℝ, 0 ≤ K ∧ ∀ k ℓ, R₀ ≤ ‖k‖ → R₀ ≤ ‖ℓ‖ →
      0 < cosDiag f A k ∧
      ‖cosForm f A k ℓ‖ / √(cosDiag f A k * cosDiag f A ℓ) ≤
        K * ((1 + ‖k - ℓ‖) ^ (-M) + (1 + ‖k + ℓ‖) ^ (-M)) := by
  have hfpos' : ∀ x, 0 < f x := fun x =>
    lt_of_lt_of_le (mul_pos hc (rpow_pos_of_pos (by positivity) _)) (hlow x)
  obtain ⟨K, hK⟩ := norm_cosForm_le hc hlow hup hA hM
  obtain ⟨R₀, a', ha', hR⟩ := cosDiag_ge hc hlow hup hf hA hAc hA0
  have hK0 : 0 ≤ K := by
    have h := (norm_nonneg _).trans (hK 0 0)
    have : 0 < ((1 + ‖(0:V) - 0‖) ^ (-M) + (1 + ‖(0:V) + 0‖) ^ (-M)) * √(f 0 * f 0) := by
      have := hfpos' 0; positivity
    by_contra hneg; push Not at hneg
    nlinarith [mul_pos (neg_pos.2 hneg) this]
  refine ⟨R₀, K / a', div_nonneg hK0 ha'.le, fun k ℓ hk hl => ⟨?_, ?_⟩⟩
  · exact lt_of_lt_of_le (mul_pos ha' (hfpos' k)) (hR k hk)
  · have hdk := hR k hk
    have hdl := hR ℓ hl
    have hfk := hfpos' k
    have hfl := hfpos' ℓ
    have hden : a' * √(f k * f ℓ) ≤ √(cosDiag f A k * cosDiag f A ℓ) := by
      rw [show a' * √(f k * f ℓ) = √((a' * f k) * (a' * f ℓ)) by
        rw [show (a' * f k) * (a' * f ℓ) = a' ^ 2 * (f k * f ℓ) by ring, sqrt_mul (sq_nonneg _),
          sqrt_sq ha'.le]]
      exact sqrt_le_sqrt (mul_le_mul hdk hdl (by positivity) (le_trans (by positivity) hdk))
    have hpos : 0 < a' * √(f k * f ℓ) := by positivity
    rw [div_le_iff₀ (lt_of_lt_of_le hpos hden)]
    have hw : 0 ≤ (1 + ‖k - ℓ‖) ^ (-M) + (1 + ‖k + ℓ‖) ^ (-M) := by positivity
    calc ‖cosForm f A k ℓ‖ ≤ K * ((1 + ‖k - ℓ‖) ^ (-M) + (1 + ‖k + ℓ‖) ^ (-M)) * √(f k * f ℓ) := hK k ℓ
      _ = K / a' * ((1 + ‖k - ℓ‖) ^ (-M) + (1 + ‖k + ℓ‖) ^ (-M)) * (a' * √(f k * f ℓ)) := by
          field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hden (mul_nonneg (div_nonneg hK0 ha'.le) hw)

end Gram

end GaussianLean

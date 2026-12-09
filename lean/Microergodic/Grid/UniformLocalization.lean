import Mathlib
import Microergodic.Grid.WindowFacts

/-!
# Uniform localization on the grid: the fields `loc_r`, `loc_p` of `GridUniformLemmas`
(paper: Section `app:grid`, "Uniform versions of Lemmas `lem:loc`–`lem:locstat`", items 2–4;
Lemma `lem:loc`(b))

* `coefCov_modW`, `coefPCov_modW`: the spectral representation of the covariance and the pseudo-covariance of
  two tapered coefficients, `Σ_{kℓ} = ∫ f ½{T(ω-k) conj T(ω-ℓ) + T(-ω-k) conj T(-ω-ℓ)}`,
  `Π_{kℓ} = ∫ f ½{T(ω-k) T(-ω-ℓ) + T(-ω-k) T(ω-ℓ)}`, `T` the trigonometric sum of the taper.
* `perW_mul_perW_le`: `P_a(ξ) P_a(ξ') ≤ ½ P_{a/2}(ξ-ξ') (P_a(ξ) + P_a(ξ'))` for the periodized weights
  (`(1+|u|)(1+|v|) ≥ 1+|u-v|`).
* `integral_window_pair_le`: `∫ |g| |T(ω-x)| |T(ω-y)| ≤ K P_{a/2}(x-y) (peaks(x) + peaks(y))`.
* `GridModelPaper.loc_r`, `GridModelPaper.loc_p`: `|r_{kℓ}|² ≤ C(1+|k-ℓ|)^{-(2d+3)}`,
  `|p_{kℓ}|² ≤ C(1+|k+ℓ|)^{-(2d+3)}` on `𝒦_N`, for all `N`.
-/

open MeasureTheory Filter GaussianLean Complex
open scoped Real Topology ComplexConjugate RealInnerProductSpace ENNReal

namespace GaussianLean

variable {d n : ℕ}

/-! ### Spectral representation of `Σ` and `Π` -/

lemma conj_exp_I_mul (x : ℝ) : conj (Complex.exp (Complex.I * (x : ℂ))) = Complex.exp (Complex.I * ((-x : ℝ) : ℂ)) := by
  rw [← Complex.exp_conj]; congr 1; simp [Complex.conj_ofReal]

lemma trigSum_neg (c : Fin n → ℝ) (t : Fin n → Freq d) (ξ : Freq d) :
    trigSum c t (-ξ) = conj (trigSum c t ξ) := by
  simp only [trigSum, map_sum, map_mul, Complex.conj_ofReal, conj_exp_I_mul, inner_neg_left]

lemma norm_trigSum_neg (c : Fin n → ℝ) (t : Fin n → Freq d) (ξ : Freq d) :
    ‖trigSum c t (-ξ)‖ = ‖trigSum c t ξ‖ := by
  rw [trigSum_neg, Complex.norm_conj]

lemma expI_mul_expI (x y : ℝ) :
    Complex.exp (Complex.I * (x : ℂ)) * Complex.exp (Complex.I * (y : ℂ)) =
      Complex.exp (Complex.I * ((x + y : ℝ) : ℂ)) := by
  rw [← Complex.exp_add]; congr 1; push_cast; ring

lemma modW_eq (c : Fin n → ℝ) (t : Fin n → Freq d) (k : Freq d) (i : Fin n) :
    modW c t k i = (c i : ℂ) * Complex.exp (Complex.I * ((-⟪k, t i⟫ : ℝ) : ℂ)) := by
  simp only [modW]; congr 2; push_cast; ring

lemma ofReal_cos_expI (x : ℝ) : ((Real.cos x : ℝ) : ℂ) =
    (Complex.exp (Complex.I * (x : ℂ)) + Complex.exp (Complex.I * ((-x : ℝ) : ℂ))) / 2 := by
  rw [ofReal_cos_eq]; congr 2; push_cast; ring_nf

/-- Pointwise identity behind `coefCov_modW`. -/
lemma sum_modW_cos (c : Fin n → ℝ) (t : Fin n → Freq d) (k l ω : Freq d) :
    ∑ i, ∑ j, modW c t k i * conj (modW c t l j) * ((Real.cos ⟪ω, t i - t j⟫ : ℝ) : ℂ) =
      (trigSum c t (ω - k) * conj (trigSum c t (ω - l)) +
        trigSum c t (-ω - k) * conj (trigSum c t (-ω - l))) / 2 := by
  simp only [trigSum, map_sum, map_mul, Complex.conj_ofReal, conj_exp_I_mul, Finset.sum_mul_sum,
    ← Finset.sum_add_distrib, Finset.sum_div, modW_eq]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [ofReal_cos_expI]
  have e1 : ∀ a b x y : ℂ, a * x * (b * y) = a * b * (x * y) := fun _ _ _ _ => by ring
  have e3 : ∀ a x u v : ℂ, a * x * ((u + v) / 2) = (a * (x * u) + a * (x * v)) / 2 :=
    fun _ _ _ _ => by ring
  have hE : ∀ (a : ℂ) (u1 u2 v1 v2 : ℝ), u1 = v1 → u2 = v2 →
      (a * Complex.exp (Complex.I * (u1 : ℂ)) + a * Complex.exp (Complex.I * (u2 : ℂ))) / 2 =
      (a * Complex.exp (Complex.I * (v1 : ℂ)) + a * Complex.exp (Complex.I * (v2 : ℂ))) / 2 := by
    rintro a _ _ _ _ rfl rfl; rfl
  simp only [e1, expI_mul_expI]
  rw [e3, expI_mul_expI, expI_mul_expI]
  simp only [inner_sub_left, inner_sub_right, inner_neg_left]
  exact hE _ _ _ _ _ (by ring) (by ring)

/-- Pointwise identity behind `coefPCov_modW`. -/
lemma sum_modW_cos' (c : Fin n → ℝ) (t : Fin n → Freq d) (k l ω : Freq d) :
    ∑ i, ∑ j, modW c t k i * modW c t l j * ((Real.cos ⟪ω, t i - t j⟫ : ℝ) : ℂ) =
      (trigSum c t (ω - k) * trigSum c t (-ω - l) +
        trigSum c t (-ω - k) * trigSum c t (ω - l)) / 2 := by
  simp only [trigSum, Finset.sum_mul_sum, ← Finset.sum_add_distrib, Finset.sum_div, modW_eq]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [ofReal_cos_expI]
  have e1 : ∀ a b x y : ℂ, a * x * (b * y) = a * b * (x * y) := fun _ _ _ _ => by ring
  have e3 : ∀ a x u v : ℂ, a * x * ((u + v) / 2) = (a * (x * u) + a * (x * v)) / 2 :=
    fun _ _ _ _ => by ring
  have hE : ∀ (a : ℂ) (u1 u2 v1 v2 : ℝ), u1 = v1 → u2 = v2 →
      (a * Complex.exp (Complex.I * (u1 : ℂ)) + a * Complex.exp (Complex.I * (u2 : ℂ))) / 2 =
      (a * Complex.exp (Complex.I * (v1 : ℂ)) + a * Complex.exp (Complex.I * (v2 : ℂ))) / 2 := by
    rintro a _ _ _ _ rfl rfl; rfl
  simp only [e1, expI_mul_expI]
  rw [e3, expI_mul_expI, expI_mul_expI]
  simp only [inner_sub_left, inner_sub_right, inner_neg_left]
  exact hE _ _ _ _ _ (by ring) (by ring)

lemma integrable_ofReal_mul_cos {b : Freq d → ℝ} (hb : Integrable b) (x : Freq d) :
    Integrable fun ω => ((b ω * Real.cos ⟪ω, x⟫ : ℝ) : ℂ) :=
  (integrable_mul_cos' hb x).ofReal

/-- **Spectral representation of `Σ_{kℓ}`.** -/
theorem coefCov_modW {b : Freq d → ℝ} (hb : Integrable b) (c : Fin n → ℝ) (t : Fin n → Freq d) (k l : Freq d) :
    coefCov (specMat b t) (modW c t k) (modW c t l) =
      ∫ ω, (b ω : ℂ) * ((trigSum c t (ω - k) * conj (trigSum c t (ω - l)) +
        trigSum c t (-ω - k) * conj (trigSum c t (-ω - l))) / 2) := by
  have hij : ∀ i j, Integrable fun ω =>
      modW c t k i * conj (modW c t l j) * ((b ω * Real.cos ⟪ω, t i - t j⟫ : ℝ) : ℂ) :=
    fun i j => (integrable_ofReal_mul_cos hb _).const_mul _
  have e : ∀ i j, modW c t k i * conj (modW c t l j) * ((specMat b t i j : ℝ) : ℂ) =
      ∫ ω, modW c t k i * conj (modW c t l j) * ((b ω * Real.cos ⟪ω, t i - t j⟫ : ℝ) : ℂ) := by
    intro i j
    rw [integral_const_mul, specMat, integral_complex_ofReal]
  simp only [coefCov, e]
  simp_rw [← integral_finsetSum _ fun j _ => hij _ j]
  rw [← integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hij i j]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  simp only
  rw [← sum_modW_cos, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  push_cast; ring

/-- **Spectral representation of `Π_{kℓ}`.** -/
theorem coefPCov_modW {b : Freq d → ℝ} (hb : Integrable b) (c : Fin n → ℝ) (t : Fin n → Freq d) (k l : Freq d) :
    coefPCov (specMat b t) (modW c t k) (modW c t l) =
      ∫ ω, (b ω : ℂ) * ((trigSum c t (ω - k) * trigSum c t (-ω - l) +
        trigSum c t (-ω - k) * trigSum c t (ω - l)) / 2) := by
  have hij : ∀ i j, Integrable fun ω =>
      modW c t k i * modW c t l j * ((b ω * Real.cos ⟪ω, t i - t j⟫ : ℝ) : ℂ) :=
    fun i j => (integrable_ofReal_mul_cos hb _).const_mul _
  have e : ∀ i j, modW c t k i * modW c t l j * ((specMat b t i j : ℝ) : ℂ) =
      ∫ ω, modW c t k i * modW c t l j * ((b ω * Real.cos ⟪ω, t i - t j⟫ : ℝ) : ℂ) := by
    intro i j
    rw [integral_const_mul, specMat, integral_complex_ofReal]
  simp only [coefPCov, e]
  simp_rw [← integral_finsetSum _ fun j _ => hij _ j]
  rw [← integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hij i j]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  simp only
  rw [← sum_modW_cos', Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  push_cast; ring

/-! ### Products of periodized weights -/

/-- The periodized weight in `ℝ≥0∞`. -/
noncomputable def perW (d : ℕ) (κ a : ℝ) (ξ : Freq d) : ℝ≥0∞ :=
  ∑' p : Fin d → ℤ, ENNReal.ofReal ((1 + ‖ξ + latticePt d κ p‖) ^ (-a))

lemma perW_eq_ofReal {κ a : ℝ} (hκ : 0 < κ) (ha : (d : ℝ) < a) (ξ : Freq d) :
    perW d κ a ξ = ENNReal.ofReal (perWeight d κ a ξ) :=
  (ENNReal.ofReal_tsum_of_nonneg (fun p => Real.rpow_nonneg (by positivity) _)
    (summable_shift_bracket hκ ha ξ)).symm

lemma measurable_perW (κ a : ℝ) (x : Freq d) : Measurable fun ω : Freq d => perW d κ a (ω - x) := by
  refine Measurable.tsum fun p => ENNReal.measurable_ofReal.comp ?_
  exact (Continuous.rpow_const (continuous_const.add ((continuous_id.sub continuous_const).add
    continuous_const).norm) fun ω =>
    Or.inl (ne_of_gt (lt_of_lt_of_le one_pos (le_add_of_nonneg_right (norm_nonneg _))))).measurable

lemma tsum_sq_le_sq_tsum {ι : Type*} {b : ι → ℝ} (hb : ∀ i, 0 ≤ b i) (hs : Summable b) :
    ∑' i, b i ^ 2 ≤ (∑' i, b i) ^ 2 := by
  have hle : ∀ i, b i ^ 2 ≤ b i * ∑' j, b j := fun i => by
    rw [sq]; exact mul_le_mul_of_nonneg_left (hs.le_tsum i fun j _ => hb j) (hb i)
  have hs2 : Summable fun i => b i ^ 2 :=
    Summable.of_nonneg_of_le (fun i => sq_nonneg _) hle (hs.mul_right _)
  calc ∑' i, b i ^ 2 ≤ ∑' i, b i * ∑' j, b j := hs2.tsum_le_tsum hle (hs.mul_right _)
    _ = _ := by rw [tsum_mul_right, sq]

/-- `|T(ξ)| ≤ √C P_a(ξ)` from `|T(ξ)|² ≤ C P_{2a}(ξ)`. -/
lemma norm_le_sqrt_perWeight {T : Freq d → ℂ} {C κ a : ℝ} (hκ : 0 < κ) (ha : (d : ℝ) < a) (hC : 0 ≤ C)
    (hT : ∀ ξ, ‖T ξ‖ ^ 2 ≤ C * perWeight d κ (2 * a) ξ) (ξ : Freq d) :
    ‖T ξ‖ ≤ Real.sqrt C * perWeight d κ a ξ := by
  have hP : perWeight d κ (2 * a) ξ ≤ perWeight d κ a ξ ^ 2 := by
    have e : perWeight d κ (2 * a) ξ = ∑' p : Fin d → ℤ, ((1 + ‖ξ + latticePt d κ p‖) ^ (-a)) ^ 2 := by
      unfold perWeight
      refine tsum_congr fun p => ?_
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; ring_nf
    rw [e]
    exact tsum_sq_le_sq_tsum (fun p => Real.rpow_nonneg (by positivity) _) (summable_shift_bracket hκ ha ξ)
  have hPn : 0 ≤ perWeight d κ a ξ := tsum_nonneg fun p => Real.rpow_nonneg (by positivity) _
  rw [← Real.sqrt_sq (norm_nonneg (T ξ)), ← Real.sqrt_sq hPn, ← Real.sqrt_mul hC]
  exact Real.sqrt_le_sqrt ((hT ξ).trans (mul_le_mul_of_nonneg_left hP hC))

lemma one_add_norm_sub_le_mul' (u v : Freq d) : 1 + ‖u - v‖ ≤ (1 + ‖u‖) * (1 + ‖v‖) := by
  have := norm_sub_le u v
  nlinarith [norm_nonneg u, norm_nonneg v, mul_nonneg (norm_nonneg u) (norm_nonneg v)]

/-- The elementary inequality `X^{-a}Y^{-a} ≤ ½ Z^{-a/2}(X^{-a} + Y^{-a})` for `1 ≤ Z ≤ XY`. -/
lemma rpow_pair_le {X Y Z a : ℝ} (hX : 1 ≤ X) (hY : 1 ≤ Y) (hZ : 1 ≤ Z) (hZXY : Z ≤ X * Y) (ha : 0 ≤ a) :
    X ^ (-a) * Y ^ (-a) ≤ 2⁻¹ * Z ^ (-(a / 2)) * (X ^ (-a) + Y ^ (-a)) := by
  have hX0 : 0 < X := by linarith
  have hY0 : 0 < Y := by linarith
  have h1 : X ^ (-a) * Y ^ (-a) = (X * Y) ^ (-(a / 2)) * (X ^ (-(a / 2)) * Y ^ (-(a / 2))) := by
    rw [Real.mul_rpow hX0.le hY0.le]
    have e1 : X ^ (-a) = X ^ (-(a / 2)) * X ^ (-(a / 2)) := by rw [← Real.rpow_add hX0]; ring_nf
    have e2 : Y ^ (-a) = Y ^ (-(a / 2)) * Y ^ (-(a / 2)) := by rw [← Real.rpow_add hY0]; ring_nf
    rw [e1, e2]; ring
  have h2 : (X * Y) ^ (-(a / 2)) ≤ Z ^ (-(a / 2)) :=
    Real.rpow_le_rpow_of_nonpos (by linarith) hZXY (by linarith)
  have h3 : X ^ (-(a / 2)) * Y ^ (-(a / 2)) ≤ 2⁻¹ * (X ^ (-a) + Y ^ (-a)) := by
    have e1 : X ^ (-a) = (X ^ (-(a / 2))) ^ 2 := by
      rw [sq, ← Real.rpow_add hX0]; ring_nf
    have e2 : Y ^ (-a) = (Y ^ (-(a / 2))) ^ 2 := by
      rw [sq, ← Real.rpow_add hY0]; ring_nf
    rw [e1, e2]; nlinarith [sq_nonneg (X ^ (-(a / 2)) - Y ^ (-(a / 2)))]
  rw [h1]
  calc (X * Y) ^ (-(a / 2)) * (X ^ (-(a / 2)) * Y ^ (-(a / 2)))
      ≤ Z ^ (-(a / 2)) * (2⁻¹ * (X ^ (-a) + Y ^ (-a))) :=
        mul_le_mul h2 h3 (by positivity) (by positivity)
    _ = _ := by ring

/-- **Product of periodized weights**: `P_a(ξ) P_a(ξ') ≤ ½ P_{a/2}(ξ-ξ') (P_a(ξ) + P_a(ξ'))`. -/
theorem perW_mul_perW_le (κ : ℝ) {a : ℝ} (ha : 0 ≤ a) (ξ ξ' : Freq d) :
    perW d κ a ξ * perW d κ a ξ' ≤ 2⁻¹ * perW d κ (a / 2) (ξ - ξ') * (perW d κ a ξ + perW d κ a ξ') := by
  set x : (Fin d → ℤ) → ℝ := fun p => 1 + ‖ξ + latticePt d κ p‖
  set y : (Fin d → ℤ) → ℝ := fun q => 1 + ‖ξ' + latticePt d κ q‖
  set z : (Fin d → ℤ) → ℝ := fun r => 1 + ‖ξ - ξ' + latticePt d κ r‖
  have hz : ∀ p q, z (p - q) ≤ x p * y q := fun p q => by
    simp only [x, y, z]
    rw [← latticePt_sub, show ξ - ξ' + (latticePt d κ p - latticePt d κ q) =
      (ξ + latticePt d κ p) - (ξ' + latticePt d κ q) by abel]
    exact one_add_norm_sub_le_mul' _ _
  have hpt : ∀ p q, ENNReal.ofReal (x p ^ (-a)) * ENNReal.ofReal (y q ^ (-a)) ≤
      2⁻¹ * ENNReal.ofReal (z (p - q) ^ (-(a / 2))) *
        (ENNReal.ofReal (x p ^ (-a)) + ENNReal.ofReal (y q ^ (-a))) := by
    intro p q
    have hx1 : 1 ≤ x p := le_add_of_nonneg_right (norm_nonneg _)
    have hy1 : 1 ≤ y q := le_add_of_nonneg_right (norm_nonneg _)
    have hz1 : 1 ≤ z (p - q) := le_add_of_nonneg_right (norm_nonneg _)
    have key := rpow_pair_le hx1 hy1 hz1 (hz p q) ha
    have h2 : (2⁻¹ : ℝ≥0∞) = ENNReal.ofReal 2⁻¹ := by
      rw [ENNReal.ofReal_inv_of_pos (by norm_num)]; simp
    rw [← ENNReal.ofReal_mul (by positivity), h2, ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal key
  have hZ1 : ∀ p, ∑' q, ENNReal.ofReal (z (p - q) ^ (-(a / 2))) = perW d κ (a / 2) (ξ - ξ') :=
    fun p => (Equiv.subLeft p).tsum_eq (fun r => ENNReal.ofReal (z r ^ (-(a / 2))))
  have hZ2 : ∀ q, ∑' p, ENNReal.ofReal (z (p - q) ^ (-(a / 2))) = perW d κ (a / 2) (ξ - ξ') :=
    fun q => (Equiv.subRight q).tsum_eq (fun r => ENNReal.ofReal (z r ^ (-(a / 2))))
  set X : (Fin d → ℤ) → ℝ≥0∞ := fun p => ENNReal.ofReal (x p ^ (-a))
  set Y : (Fin d → ℤ) → ℝ≥0∞ := fun q => ENNReal.ofReal (y q ^ (-a))
  set Z : (Fin d → ℤ) → ℝ≥0∞ := fun r => ENNReal.ofReal (z r ^ (-(a / 2)))
  have hX : perW d κ a ξ = ∑' p, X p := rfl
  have hY : perW d κ a ξ' = ∑' q, Y q := rfl
  have hZ : perW d κ (a / 2) (ξ - ξ') = ∑' r, Z r := rfl
  have s1 : (∑' p, X p) * (∑' q, Y q) = ∑' p, ∑' q, X p * Y q := by
    rw [← ENNReal.tsum_mul_right]
    exact tsum_congr fun p => (ENNReal.tsum_mul_left).symm
  have s2 : ∑' p, ∑' q, X p * Y q ≤ ∑' p, ∑' q, (2⁻¹ * Z (p - q) * X p + 2⁻¹ * Z (p - q) * Y q) :=
    ENNReal.tsum_le_tsum fun p => ENNReal.tsum_le_tsum fun q => (hpt p q).trans (le_of_eq (mul_add _ _ _))
  have s3 : ∑' p, ∑' q, 2⁻¹ * Z (p - q) * X p = 2⁻¹ * (∑' r, Z r) * ∑' p, X p := by
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun p => ?_
    rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_left]
    rw [show (∑' q, Z (p - q)) = ∑' r, Z r from (hZ1 p).trans hZ]
  have s4 : ∑' p, ∑' q, 2⁻¹ * Z (p - q) * Y q = 2⁻¹ * (∑' r, Z r) * ∑' q, Y q := by
    rw [ENNReal.tsum_comm, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun q => ?_
    rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_left]
    rw [show (∑' p, Z (p - q)) = ∑' r, Z r from (hZ2 q).trans hZ]
  rw [hX, hY, hZ, s1, mul_add]
  refine s2.trans (le_of_eq ?_)
  rw [← s3, ← s4, ← ENNReal.tsum_add]
  exact tsum_congr fun p => ENNReal.tsum_add

/-! ### Integrating a decaying density against two windows -/

/-- `∫⁻ (1+|ω|)^{-s} P_a(ω - x) ≤ I_{a-s} ∑_p (1+|-x+κp|)^{-s}`. -/
theorem lintegral_bracket_perW_le {s a κ : ℝ} (hs : 0 ≤ s) (has : (d : ℝ) < a - s) (x : Freq d) :
    ∫⁻ ω, ENNReal.ofReal ((1 + ‖ω‖) ^ (-s)) * perW d κ a (ω - x) ≤
      ENNReal.ofReal (bracketInt d (a - s)) *
        ∑' p : Fin d → ℤ, ENNReal.ofReal ((1 + ‖-x + latticePt d κ p‖) ^ (-s)) := by
  have hmeas : ∀ p : Fin d → ℤ, AEMeasurable (fun ω : Freq d => ENNReal.ofReal ((1 + ‖ω‖) ^ (-s)) *
      ENNReal.ofReal ((1 + ‖ω - x + latticePt d κ p‖) ^ (-a))) volume := fun p => by
    refine (ENNReal.measurable_ofReal.comp ?_).mul (ENNReal.measurable_ofReal.comp ?_) |>.aemeasurable
    · exact (Continuous.rpow_const (continuous_const.add continuous_norm) fun ω =>
        Or.inl (ne_of_gt (lt_of_lt_of_le one_pos (le_add_of_nonneg_right (norm_nonneg _))))).measurable
    · exact (Continuous.rpow_const (continuous_const.add ((continuous_id.sub continuous_const).add
        continuous_const).norm) fun ω =>
        Or.inl (ne_of_gt (lt_of_lt_of_le one_pos (le_add_of_nonneg_right (norm_nonneg _))))).measurable
  calc ∫⁻ ω, ENNReal.ofReal ((1 + ‖ω‖) ^ (-s)) * perW d κ a (ω - x)
      = ∫⁻ ω, ∑' p, ENNReal.ofReal ((1 + ‖ω‖) ^ (-s)) *
          ENNReal.ofReal ((1 + ‖ω - x + latticePt d κ p‖) ^ (-a)) := by
        refine lintegral_congr fun ω => ?_
        simp only [perW, ENNReal.tsum_mul_left]
    _ = ∑' p, ∫⁻ ω, ENNReal.ofReal ((1 + ‖ω‖) ^ (-s)) *
          ENNReal.ofReal ((1 + ‖ω - x + latticePt d κ p‖) ^ (-a)) := lintegral_tsum hmeas
    _ ≤ ∑' p : Fin d → ℤ, ENNReal.ofReal (bracketInt d (a - s)) *
          ENNReal.ofReal ((1 + ‖-x + latticePt d κ p‖) ^ (-s)) := by
        refine ENNReal.tsum_le_tsum fun p => ?_
        have hb := lintegral_bracket_mul_le hs has (x - latticePt d κ p)
        have e : ∀ ω : Freq d, ENNReal.ofReal ((1 + ‖ω‖) ^ (-s)) *
            ENNReal.ofReal ((1 + ‖ω - x + latticePt d κ p‖) ^ (-a)) =
            ENNReal.ofReal ((1 + ‖ω‖) ^ (-s) * (1 + ‖ω - (x - latticePt d κ p)‖) ^ (-a)) := fun ω => by
          rw [ENNReal.ofReal_mul (by positivity), show ω - (x - latticePt d κ p) = ω - x + latticePt d κ p by
            abel]
        simp_rw [e]
        refine hb.trans (le_of_eq ?_)
        rw [ENNReal.ofReal_mul (by positivity), mul_comm, show -x + latticePt d κ p = -(x - latticePt d κ p) by
          abel, norm_neg]
    _ = _ := ENNReal.tsum_mul_left

/-- **Two windows against a decaying density** (Lemma `lem:loc` on the grid, items 2–4 of "Uniform versions"):
for `|T|² ≤ C P_{2a}` (Lemma `lem:disctaper` in `dist_h`), `|g| ≤ A(1+|ω|)^{-s}`, `|x|, |y| ≤ cπ/h`,
`∫ |g| |T(ω-x)| |T(ω-y)| ≤ (AC/2) Z(x-y) I_{a-s} (P(x) + P(y))`, where `Z(v) = (1+|v|)^{-a/2} + O(h^{a/2})` and
`P(x) = (1+|x|)^{-s} + O(h^s)`. -/
theorem integral_window_pair_le {g : Freq d → ℝ} {A s : ℝ} (hs : (d : ℝ) < s)
    (hgm : AEStronglyMeasurable g) (hgA : ∀ ω, |g ω| ≤ A * (1 + ‖ω‖) ^ (-s))
    {T : Freq d → ℂ} (hTc : Continuous T) {C a h c : ℝ} (hsa : s + d < a) (hC : 0 ≤ C)
    (hT : ∀ ξ, ‖T ξ‖ ^ 2 ≤ C * perWeight d (2 * π / h) (2 * a) ξ) (hh : 0 < h) (hc0 : 0 ≤ c) (hc : c < 1)
    (hh2 : h ≤ (2 - 2 * c) * π) {x y : Freq d} (hx : ‖x‖ ≤ c * π / h) (hy : ‖y‖ ≤ c * π / h) :
    ∫ ω, |g ω| * (‖T (ω - x)‖ * ‖T (ω - y)‖) ≤
      A * C / 2 * ((1 + ‖x - y‖) ^ (-(a / 2)) + ((2 - 2 * c) * π) ^ (-(a / 2)) * latticeZeta d (a / 2) *
        h ^ (a / 2)) * bracketInt d (a - s) *
      (((1 + ‖x‖) ^ (-s) + ((2 - c) * π) ^ (-s) * latticeZeta d s * h ^ s) +
        ((1 + ‖y‖) ^ (-s) + ((2 - c) * π) ^ (-s) * latticeZeta d s * h ^ s)) := by
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hs0 : 0 ≤ s := hd0.trans hs.le
  have ha0 : 0 ≤ a := by linarith
  have hA : 0 ≤ A := by
    have := (abs_nonneg _).trans (hgA 0)
    exact nonneg_of_mul_nonneg_left this (Real.rpow_pos_of_pos (by positivity) _)
  set κ := 2 * π / h with hκdef
  have hκ : 0 < κ := by positivity
  have had' : (d : ℝ) < a := by linarith
  have hhc : h ≤ (2 - c) * π := hh2.trans (by nlinarith [Real.pi_pos])
  -- peaks
  obtain ⟨hsx, hpx⟩ := tsum_peaks_le (k := -x) hs (by linarith) hh hhc (by rwa [norm_neg])
  obtain ⟨hsy, hpy⟩ := tsum_peaks_le (k := -y) hs (by linarith) hh hhc (by rwa [norm_neg])
  have hxy : ‖y - x‖ ≤ (2 * c) * π / h := by
    have := norm_sub_le y x
    have e : (2 * c) * π / h = c * π / h + c * π / h := by ring
    linarith
  obtain ⟨hsz, hpz⟩ := tsum_peaks_le (k := y - x) (s := a / 2) (by linarith) (by linarith) hh
    (by linarith) hxy
  rw [norm_neg] at hpx hpy
  rw [norm_sub_rev] at hpz
  set Zb := (1 + ‖x - y‖) ^ (-(a / 2)) + ((2 - 2 * c) * π) ^ (-(a / 2)) * latticeZeta d (a / 2) * h ^ (a / 2)
  set Px := (1 + ‖x‖) ^ (-s) + ((2 - c) * π) ^ (-s) * latticeZeta d s * h ^ s
  set Py := (1 + ‖y‖) ^ (-s) + ((2 - c) * π) ^ (-s) * latticeZeta d s * h ^ s
  set I := bracketInt d (a - s)
  have hI : 0 ≤ I := bracketInt_nonneg _
  have hZb : 0 ≤ Zb := (tsum_nonneg fun p => Real.rpow_nonneg (by positivity) _).trans hpz
  have hPx : 0 ≤ Px := (tsum_nonneg fun p => Real.rpow_nonneg (by positivity) _).trans hpx
  have hPy : 0 ≤ Py := (tsum_nonneg fun p => Real.rpow_nonneg (by positivity) _).trans hpy
  set F : Freq d → ℝ := fun ω => |g ω| * (‖T (ω - x)‖ * ‖T (ω - y)‖)
  have hF0 : 0 ≤ᵐ[volume] F := Eventually.of_forall fun ω => by positivity
  have hFm : AEStronglyMeasurable F volume :=
    (hgm.norm.congr (Eventually.of_forall fun ω => by simp [Real.norm_eq_abs])).mul
      (((hTc.comp (continuous_id.sub continuous_const)).norm.mul
        (hTc.comp (continuous_id.sub continuous_const)).norm).aestronglyMeasurable)
  rw [integral_eq_lintegral_of_nonneg_ae hF0 hFm]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  -- pointwise bound
  set br : Freq d → ℝ≥0∞ := fun ω => ENNReal.ofReal ((1 + ‖ω‖) ^ (-s))
  have hpt : ∀ ω, ENNReal.ofReal (F ω) ≤ ENNReal.ofReal (A * C) * 2⁻¹ * perW d κ (a / 2) (y - x) *
      (br ω * perW d κ a (ω - x) + br ω * perW d κ a (ω - y)) := by
    intro ω
    have h1 : F ω ≤ A * C * ((1 + ‖ω‖) ^ (-s) * (perWeight d κ a (ω - x) * perWeight d κ a (ω - y))) := by
      have t1 := norm_le_sqrt_perWeight hκ had' hC hT (ω - x)
      have t2 := norm_le_sqrt_perWeight hκ had' hC hT (ω - y)
      have hp1 : 0 ≤ perWeight d κ a (ω - x) := tsum_nonneg fun p => Real.rpow_nonneg (by positivity) _
      calc F ω ≤ (A * (1 + ‖ω‖) ^ (-s)) * ((Real.sqrt C * perWeight d κ a (ω - x)) *
            (Real.sqrt C * perWeight d κ a (ω - y))) :=
            mul_le_mul (hgA ω) (mul_le_mul t1 t2 (norm_nonneg _) (by positivity)) (by positivity)
              (by positivity)
        _ = A * (Real.sqrt C * Real.sqrt C) * ((1 + ‖ω‖) ^ (-s) *
            (perWeight d κ a (ω - x) * perWeight d κ a (ω - y))) := by ring
        _ = _ := by rw [Real.mul_self_sqrt hC]
    have h2 := perW_mul_perW_le κ ha0 (ω - x) (ω - y)
    rw [show ω - x - (ω - y) = y - x by abel] at h2
    calc ENNReal.ofReal (F ω)
        ≤ ENNReal.ofReal (A * C) * (br ω * (perW d κ a (ω - x) * perW d κ a (ω - y))) := by
          refine (ENNReal.ofReal_le_ofReal h1).trans (le_of_eq ?_)
          have hp1 : 0 ≤ perWeight d κ a (ω - x) := tsum_nonneg fun p => Real.rpow_nonneg (by positivity) _
          have hp2 : 0 ≤ perWeight d κ a (ω - y) := tsum_nonneg fun p => Real.rpow_nonneg (by positivity) _
          simp only [br]
          rw [perW_eq_ofReal hκ had', perW_eq_ofReal hκ had', ← ENNReal.ofReal_mul hp1,
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      _ ≤ ENNReal.ofReal (A * C) * (br ω * (2⁻¹ * perW d κ (a / 2) (y - x) *
            (perW d κ a (ω - x) + perW d κ a (ω - y)))) := by gcongr
      _ = _ := by ring
  have hbx := lintegral_bracket_perW_le (κ := κ) (a := a) hs0 (by linarith) x
  have hby := lintegral_bracket_perW_le (κ := κ) (a := a) hs0 (by linarith) y
  have hmx : Measurable fun ω => br ω * perW d κ a (ω - x) :=
    (ENNReal.measurable_ofReal.comp (Continuous.rpow_const (continuous_const.add continuous_norm) fun ω =>
        Or.inl (ne_of_gt (lt_of_lt_of_le one_pos (le_add_of_nonneg_right (norm_nonneg _))))).measurable).mul
      (measurable_perW κ a x)
  have eZ : perW d κ (a / 2) (y - x) ≤ ENNReal.ofReal Zb := by
    rw [perW_eq_ofReal hκ (by linarith)]; exact ENNReal.ofReal_le_ofReal hpz
  have eX : ∑' p : Fin d → ℤ, ENNReal.ofReal ((1 + ‖-x + latticePt d κ p‖) ^ (-s)) ≤ ENNReal.ofReal Px := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun p => Real.rpow_nonneg (by positivity) _) hsx]
    exact ENNReal.ofReal_le_ofReal hpx
  have eY : ∑' p : Fin d → ℤ, ENNReal.ofReal ((1 + ‖-y + latticePt d κ p‖) ^ (-s)) ≤ ENNReal.ofReal Py := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun p => Real.rpow_nonneg (by positivity) _) hsy]
    exact ENNReal.ofReal_le_ofReal hpy
  have h2 : (2⁻¹ : ℝ≥0∞) = ENNReal.ofReal 2⁻¹ := by
    rw [ENNReal.ofReal_inv_of_pos (by norm_num)]; simp
  calc ∫⁻ ω, ENNReal.ofReal (F ω)
      ≤ ∫⁻ ω, ENNReal.ofReal (A * C) * 2⁻¹ * perW d κ (a / 2) (y - x) *
          (br ω * perW d κ a (ω - x) + br ω * perW d κ a (ω - y)) := lintegral_mono hpt
    _ = ENNReal.ofReal (A * C) * 2⁻¹ * perW d κ (a / 2) (y - x) *
          ((∫⁻ ω, br ω * perW d κ a (ω - x)) + ∫⁻ ω, br ω * perW d κ a (ω - y)) := by
        rw [lintegral_const_mul' _ _ (by
          refine ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by norm_num)) ?_
          rw [perW_eq_ofReal hκ (by linarith)]; exact ENNReal.ofReal_ne_top), lintegral_add_left hmx]
    _ ≤ ENNReal.ofReal (A * C) * ENNReal.ofReal 2⁻¹ * ENNReal.ofReal Zb *
          (ENNReal.ofReal I * ENNReal.ofReal Px + ENNReal.ofReal I * ENNReal.ofReal Py) := by
        rw [← h2]
        gcongr
        · exact hbx.trans (by gcongr)
        · exact hby.trans (by gcongr)
    _ = ENNReal.ofReal (A * C / 2 * Zb * I * (Px + Py)) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul hI, ← ENNReal.ofReal_mul hI, ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring

end GaussianLean

namespace Microergodic

variable {d J : ℕ}

/-! ### The normalized bound -/

/-- `v ≤ u + W`, `u ≥ K₀` give `u^{-s} ≤ (Q(1+W))^s v^{-s}`, `Q = 1 + 1/K₀`. -/
lemma rpow_neg_le_of_close {K₀ u v W s : ℝ} (hK0 : 0 < K₀) (hu : K₀ ≤ u) (hv : 0 < v) (hW : 0 ≤ W)
    (hvu : v ≤ u + W) (hs : 0 ≤ s) :
    u ^ (-s) ≤ ((1 + 1 / K₀) * (1 + W)) ^ s * v ^ (-s) := by
  have hu0 : 0 < u := lt_of_lt_of_le hK0 hu
  have hQ : v ≤ (1 + 1 / K₀) * (1 + W) * u := by
    have : W ≤ W * (u / K₀) := le_mul_of_one_le_right hW (by rw [le_div_iff₀ hK0]; linarith)
    have e : (1 + 1 / K₀) * (1 + W) * u = u + W * (u / K₀) + u / K₀ + u * W := by field_simp; ring
    rw [e]; nlinarith [div_pos hu0 hK0, mul_nonneg hu0.le hW]
  rw [Real.rpow_neg hu0.le, Real.rpow_neg hv.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hv _),
    inv_mul_le_iff₀ (Real.rpow_pos_of_pos hu0 _), mul_comm, ← Real.mul_rpow (by positivity) hu0.le]
  exact Real.rpow_le_rpow hv.le hQ hs

/-- **The normalized bound**: `S ≤ K(1+W)^{-b}(u^{-s} + v^{-s})`, `V_x ≥ c u^{-s}`, `V_y ≥ c v^{-s}` and
`|u - v| ≤ W` give `S²/(V_x V_y) ≤ 4K²Q^s/c² (1+W)^{s-2b}`. -/
lemma sq_div_le_of_bounds {K₀ u v W S Vx Vy K cv s b : ℝ} (hK0 : 0 < K₀) (hu : K₀ ≤ u) (hv : K₀ ≤ v)
    (hW : 0 ≤ W) (huv : u ≤ v + W) (hvu : v ≤ u + W) (hs : 0 ≤ s) (hcv : 0 < cv)
    (hVx : cv * u ^ (-s) ≤ Vx) (hVy : cv * v ^ (-s) ≤ Vy) (hS0 : 0 ≤ S)
    (hS : S ≤ K * (1 + W) ^ (-b) * (u ^ (-s) + v ^ (-s))) :
    S ^ 2 / (Vx * Vy) ≤ 4 * K ^ 2 * (1 + 1 / K₀) ^ s / cv ^ 2 * (1 + W) ^ (-(2 * b - s)) := by
  have hu0 : 0 < u := lt_of_lt_of_le hK0 hu
  have hv0 : 0 < v := lt_of_lt_of_le hK0 hv
  set p := u ^ (-s)
  set q := v ^ (-s)
  have hp : 0 < p := Real.rpow_pos_of_pos hu0 _
  have hq : 0 < q := Real.rpow_pos_of_pos hv0 _
  set R := ((1 + 1 / K₀) * (1 + W)) ^ s
  have hR : 0 ≤ R := by positivity
  have hpq : p ≤ R * q := rpow_neg_le_of_close hK0 hu hv0 hW hvu hs
  have hqp : q ≤ R * p := rpow_neg_le_of_close hK0 hv hu0 hW huv hs
  have hsum : (p + q) ^ 2 ≤ 4 * R * (p * q) := by nlinarith [sq_nonneg (p - q)]
  have hW1 : 0 < 1 + W := by linarith
  set E := (1 + W) ^ (-b)
  have hE : 0 ≤ E := by positivity
  have hVxy : cv ^ 2 * (p * q) ≤ Vx * Vy := by
    have : cv ^ 2 * (p * q) = (cv * p) * (cv * q) := by ring
    rw [this]; exact mul_le_mul hVx hVy (by positivity) ((by positivity : (0:ℝ) ≤ cv * p).trans hVx)
  have hVpos : 0 < Vx * Vy := lt_of_lt_of_le (by positivity) hVxy
  have hK : 0 ≤ K * E * (p + q) := hS0.trans hS
  have hS2 : S ^ 2 ≤ K ^ 2 * E ^ 2 * (4 * R * (p * q)) := by
    calc S ^ 2 ≤ (K * E * (p + q)) ^ 2 := pow_le_pow_left₀ hS0 hS 2
      _ = K ^ 2 * E ^ 2 * (p + q) ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hsum (by positivity)
  have hRE : R * E ^ 2 = (1 + 1 / K₀) ^ s * (1 + W) ^ (-(2 * b - s)) := by
    simp only [R, E]
    rw [Real.mul_rpow (by positivity) hW1.le, ← Real.rpow_natCast, ← Real.rpow_mul hW1.le, mul_assoc,
      ← Real.rpow_add hW1]
    ring_nf
  rw [div_le_iff₀ hVpos]
  calc S ^ 2 ≤ K ^ 2 * E ^ 2 * (4 * R * (p * q)) := hS2
    _ = 4 * K ^ 2 * (R * E ^ 2) / cv ^ 2 * (cv ^ 2 * (p * q)) := by field_simp
    _ ≤ 4 * K ^ 2 * (R * E ^ 2) / cv ^ 2 * (Vx * Vy) := by gcongr
    _ = _ := by rw [hRE]; ring

/-- `h ≤ R/r` gives `h^t ≤ R^t r^{-t}`. -/
lemma rpow_le_of_le_div {h r R t : ℝ} (hh : 0 < h) (hr : 0 < r) (hR : 0 < R) (hrR : r ≤ R / h) (ht : 0 ≤ t) :
    h ^ t ≤ R ^ t * r ^ (-t) := by
  have : h ≤ R / r := by rw [le_div_iff₀ hr]; rw [le_div_iff₀ hh] at hrR; linarith
  calc h ^ t ≤ (R / r) ^ t := Real.rpow_le_rpow hh.le this ht
    _ = R ^ t * r ^ (-t) := by rw [Real.div_rpow hR.le hr.le, Real.rpow_neg hr.le, div_eq_mul_inv]

/-- `‖∫ f P‖ ≤ ½(∫|f||T_x||T_y| + ∫|f||T_x'||T_y'|)` when `|P| ≤ ½(|T_x||T_y| + |T_x'||T_y'|)`. -/
lemma norm_integral_pair_le {f : Freq d → ℝ} (hf : Integrable f) {T : Freq d → ℂ} (hTc : Continuous T) {B : ℝ}
    (hTB : ∀ ξ, ‖T ξ‖ ≤ B) (x y x' y' : Freq d) {P : Freq d → ℂ}
    (hP : ∀ ω, ‖P ω‖ ≤ (‖T (ω - x)‖ * ‖T (ω - y)‖ + ‖T (ω - x')‖ * ‖T (ω - y')‖) / 2) :
    ‖∫ ω, (f ω : ℂ) * P ω‖ ≤
      ((∫ ω, |f ω| * (‖T (ω - x)‖ * ‖T (ω - y)‖)) + ∫ ω, |f ω| * (‖T (ω - x')‖ * ‖T (ω - y')‖)) / 2 := by
  have hB : 0 ≤ B := (norm_nonneg _).trans (hTB 0)
  have hint : ∀ u v : Freq d, Integrable fun ω => |f ω| * (‖T (ω - u)‖ * ‖T (ω - v)‖) := fun u v =>
    integrable_mul_of_continuous_bdd hf.abs
      ((hTc.comp (continuous_id.sub continuous_const)).norm.mul (hTc.comp (continuous_id.sub continuous_const)).norm)
      (fun ω => by
        rw [abs_of_nonneg (by positivity)]
        exact mul_le_mul (hTB _) (hTB _) (norm_nonneg _) hB)
  rw [← integral_add (hint x y) (hint x' y'), ← integral_div]
  refine (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg
    (Eventually.of_forall fun ω => norm_nonneg _) (((hint x y).add (hint x' y')).div_const 2)
    (Eventually.of_forall fun ω => ?_))
  dsimp only
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  calc |f ω| * ‖P ω‖ ≤ |f ω| * ((‖T (ω - x)‖ * ‖T (ω - y)‖ + ‖T (ω - x')‖ * ‖T (ω - y')‖) / 2) :=
        mul_le_mul_of_nonneg_left (hP ω) (abs_nonneg _)
    _ = _ := by ring

namespace GridModelPaper

variable {D : GridDesign d J} {f : Freq d → ℝ} {μ : Fin (J + 1) → ℝ} {e : Fin (J + 1) → Freq d → ℝ}
  {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR : ℝ} (M : GridModelPaper D f μ e β γ γR)
include M

lemma f_abs_le : ∃ A, ∀ ω, |f ω| ≤ A * (1 + ‖ω‖) ^ (-(2 * β)) := by
  obtain ⟨c₁, c₂, hc₁, h⟩ := M.density.asymp
  exact ⟨c₂, fun ω => by rw [abs_of_pos (M.density.pos ω)]; exact (h ω).2⟩

/-- **Two windows against `f`, on `𝒦_N`** (eventually in `N`), with `a = 2β + 2d + 3`. -/
theorem window_pair_bound : ∃ K, ∀ᶠ N in atTop, ∀ x y : Freq d, D.K₀ ≤ ‖x‖ → ‖x‖ ≤ D.c * π / D.h N →
    D.K₀ ≤ ‖y‖ → ‖y‖ ≤ D.c * π / D.h N →
    ∫ ω, |f ω| * (‖D.T N (ω - x)‖ * ‖D.T N (ω - y)‖) ≤
      K * (1 + ‖x - y‖) ^ (-((2 * β + 2 * d + 3) / 2)) * (‖x‖ ^ (-(2 * β)) + ‖y‖ ^ (-(2 * β))) := by
  obtain ⟨A, hA⟩ := M.f_abs_le
  have hβ := M.beta_nonneg
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  set a := 2 * β + 2 * d + 3 with ha
  obtain ⟨C, hC, hT⟩ := M.gridWindowFacts.window_decay (2 * a) (by linarith)
  have hc0 := M.design.c_pos
  have hc1 := M.design.c_lt_one
  have hK0 := M.design.K0_pos
  have hκ : 0 < (2 - 2 * D.c) * π := mul_pos (by linarith) Real.pi_pos
  have hsmall : ∀ᶠ N in atTop, D.h N ≤ min ((2 - 2 * D.c) * π) 1 :=
    M.design.h_tendsto.eventually (ge_mem_nhds (lt_min hκ one_pos))
  have hA0 : 0 ≤ A := by
    have := (abs_nonneg _).trans (hA 0)
    exact nonneg_of_mul_nonneg_left this (Real.rpow_pos_of_pos (by positivity) _)
  set s := 2 * β
  set Z1 := ((2 - 2 * D.c) * π) ^ (-(a / 2)) * latticeZeta d (a / 2)
  set Z2 := ((2 - D.c) * π) ^ (-s) * latticeZeta d s
  have hZ1 : 0 ≤ Z1 := mul_nonneg (Real.rpow_nonneg hκ.le _) (tsum_nonneg fun p => Real.rpow_nonneg (norm_nonneg _) _)
  have hZ2 : 0 ≤ Z2 := mul_nonneg (Real.rpow_nonneg (by nlinarith [Real.pi_pos]) _)
    (tsum_nonneg fun p => Real.rpow_nonneg (norm_nonneg _) _)
  set I := bracketInt d (a - s)
  have hI : 0 ≤ I := bracketInt_nonneg _
  have hcπ : 0 < D.c * π := mul_pos hc0 Real.pi_pos
  refine ⟨A * C / 2 * (1 + Z1 * (1 + 2 * D.c * π) ^ (a / 2)) * I * (1 + Z2 * (D.c * π) ^ s), ?_⟩
  filter_upwards [hT, hsmall] with N hTN hhN x y hx0 hx1 hy0 hy1
  have hh := M.design.h_pos N
  have hh1 : D.h N ≤ 1 := hhN.trans (min_le_right _ _)
  have hh2 : D.h N ≤ (2 - 2 * D.c) * π := hhN.trans (min_le_left _ _)
  have hx : 0 < ‖x‖ := lt_of_lt_of_le hK0 hx0
  have hy : 0 < ‖y‖ := lt_of_lt_of_le hK0 hy0
  have key := integral_window_pair_le (g := f) (A := A) (s := s) (by linarith [M.two_beta])
    M.density.meas.aestronglyMeasurable hA (continuous_trigSum _ _) (C := C) (a := a) (by linarith)
    hC hTN hh hc0.le hc1 hh2 hx1 hy1
  refine key.trans ?_
  -- `Z ≤ (1 + Z1 (1+2cπ)^{a/2}) (1+|x-y|)^{-a/2}`
  have hxy : ‖x - y‖ ≤ 2 * D.c * π / D.h N := by
    have := norm_sub_le x y
    have e : 2 * D.c * π / D.h N = D.c * π / D.h N + D.c * π / D.h N := by ring
    linarith
  have hZb : (1 + ‖x - y‖) ^ (-(a / 2)) + Z1 * D.h N ^ (a / 2) ≤
      (1 + Z1 * (1 + 2 * D.c * π) ^ (a / 2)) * (1 + ‖x - y‖) ^ (-(a / 2)) := by
    have hr : 1 + ‖x - y‖ ≤ (1 + 2 * D.c * π) / D.h N := by
      rw [le_div_iff₀ hh]
      rw [le_div_iff₀ hh] at hxy
      nlinarith [norm_nonneg (x - y)]
    have := rpow_le_of_le_div hh (by positivity) (by positivity) hr (by linarith : (0:ℝ) ≤ a / 2)
    nlinarith [mul_le_mul_of_nonneg_left this hZ1]
  have hPx : ∀ u : Freq d, 0 < ‖u‖ → ‖u‖ ≤ D.c * π / D.h N →
      (1 + ‖u‖) ^ (-s) + Z2 * D.h N ^ s ≤ (1 + Z2 * (D.c * π) ^ s) * ‖u‖ ^ (-s) := by
    intro u hu hu1
    have e1 : (1 + ‖u‖) ^ (-s) ≤ ‖u‖ ^ (-s) :=
      Real.rpow_le_rpow_of_nonpos hu (by linarith) (by simp only [s]; linarith)
    have e2 := rpow_le_of_le_div hh hu hcπ hu1 (by simp only [s]; linarith : (0:ℝ) ≤ s)
    nlinarith [mul_le_mul_of_nonneg_left e2 hZ2]
  have e1 := hPx x hx hx1
  have e2 := hPx y hy hy1
  have hZpos : 0 ≤ (1 + ‖x - y‖) ^ (-(a / 2)) + Z1 * D.h N ^ (a / 2) := by positivity
  have hP0 : 0 ≤ (1 + ‖x‖) ^ (-s) + Z2 * D.h N ^ s + ((1 + ‖y‖) ^ (-s) + Z2 * D.h N ^ s) := by positivity
  have hAC : 0 ≤ A * C / 2 := by positivity
  calc A * C / 2 * ((1 + ‖x - y‖) ^ (-(a / 2)) + Z1 * D.h N ^ (a / 2)) * I *
        ((1 + ‖x‖) ^ (-s) + Z2 * D.h N ^ s + ((1 + ‖y‖) ^ (-s) + Z2 * D.h N ^ s))
      ≤ A * C / 2 * ((1 + Z1 * (1 + 2 * D.c * π) ^ (a / 2)) * (1 + ‖x - y‖) ^ (-(a / 2))) * I *
        ((1 + Z2 * (D.c * π) ^ s) * ‖x‖ ^ (-s) + (1 + Z2 * (D.c * π) ^ s) * ‖y‖ ^ (-s)) := by
        gcongr
    _ = _ := by ring

omit M in
lemma T_eq (N : ℕ) : D.T N = trigSum (fun i => D.h N ^ d * D.χ (D.t N i)) (D.t N) := rfl

omit M in
lemma T_bdd (N : ℕ) : ∃ B, ∀ ξ, ‖D.T N ξ‖ ≤ B := ⟨_, norm_trigSum_le _ _⟩

/-- `‖Σ_{kℓ}‖ ≤ ½(J(x,y) + J(-x,-y))`. -/
lemma norm_cov_le (N : ℕ) (k l : Fin d → ℤ) :
    ‖coefCov (D.S f N) (D.w N k) (D.w N l)‖ ≤
      ((∫ ω, |f ω| * (‖D.T N (ω - freqPt D.L k)‖ * ‖D.T N (ω - freqPt D.L l)‖)) +
        ∫ ω, |f ω| * (‖D.T N (ω - -freqPt D.L k)‖ * ‖D.T N (ω - -freqPt D.L l)‖)) / 2 := by
  obtain ⟨B, hB⟩ := T_bdd (D := D) N
  have e := coefCov_modW (M.density.integrable M.two_beta) (fun i => D.h N ^ d * D.χ (D.t N i)) (D.t N)
    (freqPt D.L k) (freqPt D.L l)
  rw [show D.S f N = specMat f (D.t N) from rfl, show D.w N k = modW _ (D.t N) (freqPt D.L k) from rfl,
    show D.w N l = modW _ (D.t N) (freqPt D.L l) from rfl, e]
  refine norm_integral_pair_le (M.density.integrable M.two_beta) (continuous_trigSum _ _) hB _ _ _ _ fun ω => ?_
  rw [← T_eq, norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num]
  refine div_le_div_of_nonneg_right ((norm_add_le _ _).trans (le_of_eq ?_)) (by norm_num)
  rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_conj,
    show -ω - freqPt D.L k = -(ω - -freqPt D.L k) by abel, show -ω - freqPt D.L l = -(ω - -freqPt D.L l) by
      abel, T_eq, norm_trigSum_neg, norm_trigSum_neg]

/-- `‖Π_{kℓ}‖ ≤ ½(J(x,-y) + J(-x,y))`. -/
lemma norm_pcov_le (N : ℕ) (k l : Fin d → ℤ) :
    ‖coefPCov (D.S f N) (D.w N k) (D.w N l)‖ ≤
      ((∫ ω, |f ω| * (‖D.T N (ω - freqPt D.L k)‖ * ‖D.T N (ω - -freqPt D.L l)‖)) +
        ∫ ω, |f ω| * (‖D.T N (ω - -freqPt D.L k)‖ * ‖D.T N (ω - freqPt D.L l)‖)) / 2 := by
  obtain ⟨B, hB⟩ := T_bdd (D := D) N
  have e := coefPCov_modW (M.density.integrable M.two_beta) (fun i => D.h N ^ d * D.χ (D.t N i)) (D.t N)
    (freqPt D.L k) (freqPt D.L l)
  rw [show D.S f N = specMat f (D.t N) from rfl, show D.w N k = modW _ (D.t N) (freqPt D.L k) from rfl,
    show D.w N l = modW _ (D.t N) (freqPt D.L l) from rfl, e]
  refine norm_integral_pair_le (M.density.integrable M.two_beta) (continuous_trigSum _ _) hB _ _ _ _ fun ω => ?_
  rw [← T_eq, norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num]
  refine div_le_div_of_nonneg_right ((norm_add_le _ _).trans (le_of_eq ?_)) (by norm_num)
  rw [norm_mul, norm_mul,
    show -ω - freqPt D.L k = -(ω - -freqPt D.L k) by abel, show -ω - freqPt D.L l = -(ω - -freqPt D.L l) by
      abel, T_eq, norm_trigSum_neg, norm_trigSum_neg]

/-- `v^h_k ≥ c|k|^{-2β}` on `𝒦_N`, eventually (from `B^h_0(k) ≥ c|k|^{-2β}` and `f ≥ (c₁/c₂) b_0`). -/
theorem var_lower : ∃ cv > 0, ∀ᶠ N in atTop, ∀ k ∈ D.K N,
    cv * ‖freqPt D.L k‖ ^ (-(2 * β)) ≤ coefVar (D.S f N) (D.w N) k := by
  obtain ⟨cB, hcB, hB⟩ := M.gridWindowFacts.B0_lower
  obtain ⟨c₁, c₂, hc₁, hf⟩ := M.density.asymp
  obtain ⟨b₁, b₂, hb₁, hb⟩ := M.basis.b0_asymp
  have hb₂ : 0 < b₂ := by
    have h := (hb 0)
    have : 0 < b₂ * (1 + ‖(0 : Freq d)‖) ^ (-(2 * β)) := lt_of_lt_of_le (M.basis.b0_pos 0) h.2
    exact pos_of_mul_pos_left this (Real.rpow_pos_of_pos (by positivity) _).le
  set lam := c₁ / b₂
  have hlam : 0 < lam := div_pos hc₁ hb₂
  refine ⟨lam * cB, mul_pos hlam hcB, ?_⟩
  filter_upwards [hB] with N hN k hk
  have hfi := M.density.integrable M.two_beta
  have hbi := M.b_int 0
  set x := freqPt D.L k
  have e1 : coefVar (D.S f N) (D.w N) k = gridB f D.χ (D.h N) (D.t N) x := rfl
  have hle : lam * D.B0 N k ≤ coefVar (D.S f N) (D.w N) k := by
    rw [e1, GridDesign.B0, gridB_eq_window D hfi N x, gridB_eq_window D hbi N x, ← integral_const_mul]
    have hQ : ∀ ω, 0 ≤ (‖D.T N (ω - x)‖ ^ 2 + ‖D.T N (ω + x)‖ ^ 2) / 2 := fun ω => by positivity
    have hcont : Continuous fun ω => (‖D.T N (ω - x)‖ ^ 2 + ‖D.T N (ω + x)‖ ^ 2) / 2 :=
      ((((continuous_trigSum _ _).comp (continuous_id.sub continuous_const)).norm.pow 2).add
        (((continuous_trigSum _ _).comp (continuous_id.add continuous_const)).norm.pow 2)).div_const 2
    obtain ⟨B, hBd⟩ := T_bdd (D := D) N
    have hbdd : ∀ ω, |(‖D.T N (ω - x)‖ ^ 2 + ‖D.T N (ω + x)‖ ^ 2) / 2| ≤ B ^ 2 := fun ω => by
      rw [abs_of_nonneg (hQ ω)]
      have h1 := pow_le_pow_left₀ (norm_nonneg _) (hBd (ω - x)) 2
      have h2 := pow_le_pow_left₀ (norm_nonneg _) (hBd (ω + x)) 2
      linarith
    refine integral_mono ((integrable_mul_of_continuous_bdd hbi hcont hbdd).const_mul _)
      (integrable_mul_of_continuous_bdd hfi hcont hbdd) fun ω => ?_
    have h1 : lam * D.b 0 ω ≤ f ω := by
      calc lam * D.b 0 ω ≤ lam * (b₂ * (1 + ‖ω‖) ^ (-(2 * β))) :=
            mul_le_mul_of_nonneg_left (hb ω).2 hlam.le
        _ = c₁ * (1 + ‖ω‖) ^ (-(2 * β)) := by simp only [lam]; field_simp
        _ ≤ f ω := (hf ω).1
    simp only
    calc lam * (D.b 0 ω * ((‖D.T N (ω - x)‖ ^ 2 + ‖D.T N (ω + x)‖ ^ 2) / 2))
        = lam * D.b 0 ω * ((‖D.T N (ω - x)‖ ^ 2 + ‖D.T N (ω + x)‖ ^ 2) / 2) := by ring
      _ ≤ f ω * ((‖D.T N (ω - x)‖ ^ 2 + ‖D.T N (ω + x)‖ ^ 2) / 2) := mul_le_mul_of_nonneg_right h1 (hQ ω)
  calc lam * cB * ‖x‖ ^ (-(2 * β)) = lam * (cB * ‖x‖ ^ (-(2 * β))) := by ring
    _ ≤ lam * D.B0 N k := mul_le_mul_of_nonneg_left (hN k hk) hlam.le
    _ ≤ _ := hle

/-- The common eventual bound behind `loc_r` and `loc_p`. -/
lemma sq_bound_eventually {S : ℕ → (Fin d → ℤ) → (Fin d → ℤ) → ℝ} {W : (Fin d → ℤ) → (Fin d → ℤ) → ℝ}
    (hW : ∀ k l, W k l = ‖freqPt D.L k - freqPt D.L l‖ ∨ W k l = ‖freqPt D.L k + freqPt D.L l‖)
    (hS : ∀ N k l, S N k l = ‖coefCov (D.S f N) (D.w N k) (D.w N l)‖ ∧ W k l = ‖freqPt D.L k - freqPt D.L l‖ ∨
      S N k l = ‖coefPCov (D.S f N) (D.w N k) (D.w N l)‖ ∧ W k l = ‖freqPt D.L k + freqPt D.L l‖) :
    ∃ C, ∀ N, ∀ k ∈ D.K N, ∀ l ∈ D.K N,
      S N k l ^ 2 / (coefVar (D.S f N) (D.w N) k * coefVar (D.S f N) (D.w N) l) ≤
        C * (1 + W k l) ^ (-(2 * (d : ℝ) + 3)) := by
  classical
  obtain ⟨K, hK⟩ := M.window_pair_bound
  obtain ⟨cv, hcv, hv⟩ := M.var_lower
  have hβ := M.beta_nonneg
  have hK0 := M.design.K0_pos
  set b := (2 * β + 2 * (d : ℝ) + 3) / 2
  have hev : ∀ᶠ N in atTop, ∀ p ∈ D.K N ×ˢ D.K N,
      |S N p.1 p.2 ^ 2 / (coefVar (D.S f N) (D.w N) p.1 * coefVar (D.S f N) (D.w N) p.2)| ≤
        (4 * K ^ 2 * (1 + 1 / D.K₀) ^ (2 * β) / cv ^ 2) * (1 + W p.1 p.2) ^ (-(2 * (d : ℝ) + 3)) := by
    filter_upwards [hK, hv] with N hKN hvN p hp
    obtain ⟨k, l⟩ := p
    obtain ⟨hk, hl⟩ := Finset.mem_product.1 hp
    simp only at hk hl ⊢
    set x := freqPt D.L k
    set y := freqPt D.L l
    obtain ⟨hx0, hx1⟩ := norm_freq_bounds D M.design.L_pos hk
    obtain ⟨hy0, hy1⟩ := norm_freq_bounds D M.design.L_pos hl
    have hnx0 : D.K₀ ≤ ‖-x‖ := by rwa [norm_neg]
    have hnx1 : ‖-x‖ ≤ D.c * π / D.h N := by rwa [norm_neg]
    have hny0 : D.K₀ ≤ ‖-y‖ := by rwa [norm_neg]
    have hny1 : ‖-y‖ ≤ D.c * π / D.h N := by rwa [norm_neg]
    have hvx := hvN k hk
    have hvy := hvN l hl
    have hvxpos : 0 < coefVar (D.S f N) (D.w N) k :=
      lt_of_lt_of_le (mul_pos hcv (Real.rpow_pos_of_pos (lt_of_lt_of_le hK0 hx0) _)) hvx
    have hvypos : 0 < coefVar (D.S f N) (D.w N) l :=
      lt_of_lt_of_le (mul_pos hcv (Real.rpow_pos_of_pos (lt_of_lt_of_le hK0 hy0) _)) hvy
    have hS0 : 0 ≤ S N k l := by rcases hS N k l with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> exact norm_nonneg _
    have hSb : S N k l ≤ K * (1 + W k l) ^ (-b) * (‖x‖ ^ (-(2 * β)) + ‖y‖ ^ (-(2 * β))) := by
      rcases hS N k l with ⟨h, hw⟩ | ⟨h, hw⟩
      · rw [h, hw]
        refine (M.norm_cov_le N k l).trans ?_
        have j1 := hKN x y hx0 hx1 hy0 hy1
        have j2 := hKN (-x) (-y) hnx0 hnx1 hny0 hny1
        rw [show -x - -y = -(x - y) by abel, norm_neg, norm_neg, norm_neg] at j2
        linarith
      · rw [h, hw]
        refine (M.norm_pcov_le N k l).trans ?_
        have j1 := hKN x (-y) hx0 hx1 hny0 hny1
        have j2 := hKN (-x) y hnx0 hnx1 hy0 hy1
        rw [show x - -y = x + y by abel, norm_neg] at j1
        rw [show -x - y = -(x + y) by abel, norm_neg, norm_neg] at j2
        linarith
    have hWc : ‖x‖ ≤ ‖y‖ + W k l ∧ ‖y‖ ≤ ‖x‖ + W k l := by
      rcases hW k l with hw | hw <;> rw [hw]
      · show ‖x‖ ≤ ‖y‖ + ‖x - y‖ ∧ ‖y‖ ≤ ‖x‖ + ‖x - y‖
        have h1 := norm_sub_norm_le x y
        have h2 := norm_sub_norm_le y x
        rw [norm_sub_rev] at h2
        exact ⟨by linarith, by linarith⟩
      · show ‖x‖ ≤ ‖y‖ + ‖x + y‖ ∧ ‖y‖ ≤ ‖x‖ + ‖x + y‖
        have h1 := norm_sub_le (x + y) y
        have h2 := norm_sub_le (x + y) x
        rw [add_sub_cancel_right] at h1
        rw [add_sub_cancel_left] at h2
        exact ⟨by linarith, by linarith⟩
    have hW0 : 0 ≤ W k l := by rcases hW k l with hw | hw <;> rw [hw] <;> exact norm_nonneg _
    have key := sq_div_le_of_bounds (b := b) hK0 hx0 hy0 hW0 hWc.1 hWc.2 (by linarith) hcv hvx hvy hS0 hSb
    rw [abs_of_nonneg (div_nonneg (sq_nonneg _) (mul_pos hvxpos hvypos).le)]
    refine key.trans (le_of_eq ?_)
    congr 2; simp only [b]; ring
  have hw : ∀ N, ∀ p ∈ D.K N ×ˢ D.K N, 0 < (1 + W p.1 p.2) ^ (-(2 * (d : ℝ) + 3)) := fun N p _ =>
    Real.rpow_pos_of_pos (by rcases hW p.1 p.2 with hw | hw <;> rw [hw] <;> positivity) _
  obtain ⟨C, hC⟩ := forall_of_eventually_bound (fun N => D.K N ×ˢ D.K N)
    (fun N p => S N p.1 p.2 ^ 2 / (coefVar (D.S f N) (D.w N) p.1 * coefVar (D.S f N) (D.w N) p.2))
    (fun p => (1 + W p.1 p.2) ^ (-(2 * (d : ℝ) + 3))) hw hev
  exact ⟨C, fun N k hk l hl => (le_abs_self _).trans (hC N (k, l) (Finset.mem_product.2 ⟨hk, hl⟩))⟩

/-- **`GridUniformLemmas.loc_r`**: `|r_{kℓ}|² ≤ C(1+|k-ℓ|)^{-(2d+3)}` on `𝒦_N`, for all `N`. -/
theorem loc_r : ∃ Mx C : ℝ, 2 * (d : ℝ) + 2 < Mx ∧ ∀ N, ∀ k ∈ D.K N, ∀ l ∈ D.K N,
    rSq (D.S f N) (D.w N) k l ≤ C * (1 + ‖latticePt d (2 * π / D.L) (k - l)‖) ^ (-Mx) := by
  obtain ⟨C, hC⟩ := M.sq_bound_eventually (S := fun N k l => ‖coefCov (D.S f N) (D.w N k) (D.w N l)‖)
    (W := fun k l => ‖freqPt D.L k - freqPt D.L l‖) (fun k l => Or.inl rfl) (fun N k l => Or.inl ⟨rfl, rfl⟩)
  refine ⟨2 * d + 3, C, by linarith, fun N k hk l hl => ?_⟩
  rw [← latticePt_sub]
  exact hC N k hk l hl

/-- **`GridUniformLemmas.loc_p`**: `|p_{kℓ}|² ≤ C(1+|k+ℓ|)^{-(2d+3)}` on `𝒦_N`, for all `N`. -/
theorem loc_p : ∃ Mx C : ℝ, 2 * (d : ℝ) < Mx ∧ ∀ N, ∀ k ∈ D.K N, ∀ l ∈ D.K N,
    pSq (D.S f N) (D.w N) k l ≤ C * (1 + ‖latticePt d (2 * π / D.L) (k + l)‖) ^ (-Mx) := by
  obtain ⟨C, hC⟩ := M.sq_bound_eventually (S := fun N k l => ‖coefPCov (D.S f N) (D.w N k) (D.w N l)‖)
    (W := fun k l => ‖freqPt D.L k + freqPt D.L l‖) (fun k l => Or.inr rfl) (fun N k l => Or.inr ⟨rfl, rfl⟩)
  refine ⟨2 * d + 3, C, by linarith, fun N k hk l hl => ?_⟩
  rw [← latticePt_add]
  exact hC N k hk l hl

end GridModelPaper

end Microergodic

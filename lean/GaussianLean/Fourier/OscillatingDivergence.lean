import Mathlib

/-!
# Non-integrability of `cos²⟪a,ω⟫ (1+|ω|)^{-p}` for `p ≤ n` (for Proposition `prop:oscill`, item 2)

* `not_integrable_one_add_norm_rpow`: `(1+|ω|)^{-p}` is not integrable on `V` (`dim V = n ≥ 1`) when `p ≤ n`
  (polar coordinates, `integrable_fun_norm_addHaar`);
* `not_integrable_cos_sq_mul`: nor is `cos²⟪a,ω⟫ (1+|ω|)^{-p}` for `a ≠ 0`, `0 ≤ p ≤ n`. The paper argues with the
  set where `|cos| ≥ 1/2`; here we shift by `v` with `⟪a,v⟫ = π/2`, which turns `cos²` into `sin²`, and use Peetre's
  inequality `(1+|ω|)^{-p} ≤ (1+|v|)^p (1+|ω+v|)^{-p}`.
-/

open Real MeasureTheory Set
open scoped RealInnerProductSpace

set_option linter.unusedSectionVars false

noncomputable section

namespace GaussianLean

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

theorem not_integrable_one_add_norm_rpow [Nontrivial V] {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ Module.finrank ℝ V) :
    ¬ Integrable (fun ω : V => (1 + ‖ω‖) ^ (-p)) := by
  intro h
  have h1 := (integrable_fun_norm_addHaar (volume : Measure V) (f := fun y : ℝ => (1 + y) ^ (-p))).1 h
  have h2 : IntegrableOn (fun y : ℝ => y ^ (Module.finrank ℝ V - 1) * (1 + y) ^ (-p)) (Ioi 1) :=
    h1.mono_set (Ioi_subset_Ioi zero_le_one)
  set n := Module.finrank ℝ V
  have hn : 1 ≤ n := Module.finrank_pos
  have h3 : IntegrableOn (fun y : ℝ => y ^ ((n : ℝ) - 1 - p)) (Ioi 1) := by
    refine (h2.const_mul (2 ^ p)).mono' (by fun_prop) ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioi fun y (hy : 1 < y) => ?_
    have hy0 : 0 < y := by linarith
    rw [Real.norm_eq_abs, abs_of_pos (rpow_pos_of_pos hy0 _)]
    have e1 : y ^ ((n : ℝ) - 1 - p) = y ^ (n - 1) * y ^ (-p) := by
      rw [← rpow_natCast, ← rpow_add hy0, Nat.cast_sub hn]; congr 1
    rw [e1]
    have e2 : y ^ (-p) ≤ 2 ^ p * (1 + y) ^ (-p) := by
      have h4 : (2 * y) ^ (-p) ≤ (1 + y) ^ (-p) :=
        rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by linarith)
      rw [mul_rpow (by norm_num) hy0.le, rpow_neg (by norm_num : (0:ℝ) ≤ 2)] at h4
      have h5 : 0 < (2 : ℝ) ^ p := by positivity
      calc y ^ (-p) = 2 ^ p * ((2 ^ p)⁻¹ * y ^ (-p)) := by field_simp
        _ ≤ 2 ^ p * (1 + y) ^ (-p) := by gcongr
    calc y ^ (n - 1) * y ^ (-p) ≤ y ^ (n - 1) * (2 ^ p * (1 + y) ^ (-p)) := by gcongr
      _ = 2 ^ p * (y ^ (n - 1) * (1 + y) ^ (-p)) := by ring
      _ ≤ _ := le_rfl
  have := (integrableOn_Ioi_rpow_iff zero_lt_one).1 h3
  linarith

/-- **`∫ cos²⟪a,ω⟫ (1+|ω|)^{-p} dω = ∞`** for `a ≠ 0` and `0 ≤ p ≤ n`. -/
theorem not_integrable_cos_sq_mul {a : V} (ha : a ≠ 0) {p : ℝ} (hp0 : 0 ≤ p)
    (hp : p ≤ Module.finrank ℝ V) :
    ¬ Integrable (fun ω : V => Real.cos ⟪a, ω⟫ ^ 2 * (1 + ‖ω‖) ^ (-p)) := by
  have : Nontrivial V := ⟨⟨a, 0, ha⟩⟩
  intro h
  set v : V := (π / 2 / ‖a‖ ^ 2) • a
  have hav : ⟪a, v⟫ = π / 2 := by
    have : ‖a‖ ≠ 0 := norm_ne_zero_iff.2 ha
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq]; field_simp
  have hshift : Integrable (fun ω : V => Real.cos ⟪a, ω + v⟫ ^ 2 * (1 + ‖ω + v‖) ^ (-p)) :=
    h.comp_add_right v
  apply not_integrable_one_add_norm_rpow hp0 hp
  refine (h.add (hshift.const_mul ((1 + ‖v‖) ^ p))).mono'
    ((continuous_const.add continuous_norm).rpow_const fun ω => Or.inl (by simp only [Pi.add_apply]; have := norm_nonneg ω; linarith)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω => ?_)
  have hw : 0 < 1 + ‖ω‖ := by positivity
  rw [Real.norm_eq_abs, abs_of_pos (rpow_pos_of_pos hw _), Pi.add_apply]
  have hsin : Real.cos ⟪a, ω + v⟫ = -Real.sin ⟪a, ω⟫ := by
    rw [inner_add_right, hav, Real.cos_add_pi_div_two]
  rw [hsin, neg_sq]
  -- Peetre: (1+|ω|)^{-p} ≤ (1+|v|)^p (1+|ω+v|)^{-p}
  have hpe : (1 + ‖ω‖) ^ (-p) ≤ (1 + ‖v‖) ^ p * (1 + ‖ω + v‖) ^ (-p) := by
    have h1 : 1 + ‖ω + v‖ ≤ (1 + ‖ω‖) * (1 + ‖v‖) := by
      nlinarith [norm_add_le ω v, norm_nonneg ω, norm_nonneg v]
    have h2 := rpow_le_rpow_of_nonpos (by positivity) h1 (by linarith : -p ≤ 0)
    rw [mul_rpow hw.le (by positivity), rpow_neg (by positivity : (0:ℝ) ≤ 1 + ‖v‖)] at h2
    have h3 : 0 < (1 + ‖v‖) ^ p := by positivity
    calc (1 + ‖ω‖) ^ (-p) = (1 + ‖v‖) ^ p * ((1 + ‖ω‖) ^ (-p) * ((1 + ‖v‖) ^ p)⁻¹) := by
          field_simp
      _ ≤ _ := by gcongr
  have hc := Real.cos_sq_add_sin_sq ⟪a, ω⟫
  calc (1 + ‖ω‖) ^ (-p) = Real.cos ⟪a, ω⟫ ^ 2 * (1 + ‖ω‖) ^ (-p) + Real.sin ⟪a, ω⟫ ^ 2 * (1 + ‖ω‖) ^ (-p) := by
        rw [← add_mul, hc, one_mul]
    _ ≤ Real.cos ⟪a, ω⟫ ^ 2 * (1 + ‖ω‖) ^ (-p) +
        Real.sin ⟪a, ω⟫ ^ 2 * ((1 + ‖v‖) ^ p * (1 + ‖ω + v‖) ^ (-p)) := by gcongr
    _ = _ := by ring

end GaussianLean

import Mathlib

/-!
# `log(U²) ∈ L²` for real Gaussian variables
(used for the paper's Lemma `lem:pilot`, "Stochastic part")

* `log_sq_sq_le`: `log(x²)² ≤ 64(g(x) + g(-x)) + 4x²` with `g = 1_{(0,1]} x^{-1/2}`;
* `memLp_log_sq_gaussianReal`: `log(x²) ∈ L²(N(m, v))` for every real Gaussian law (also `v = 0`, where `log 0 = 0`);
* `memLp_log_sq_of_hasGaussianLaw`: `log(U²) ∈ L²` for a real Gaussian random variable `U`;
* `abs_log_sq_add_sq_le`, `memLp_log_sq_add_sq`: `log(U² + V²) ∈ L²` for real Gaussian `U`, `V`.
-/
open MeasureTheory ProbabilityTheory Filter Set
open scoped Real Topology NNReal ENNReal

namespace GaussianLean

set_option linter.unusedSectionVars false

/-- `g = 1_{(0,1]} x^{-1/2}`. -/
noncomputable def invSqrtInd (x : ℝ) : ℝ := Set.indicator (Ioc (0 : ℝ) 1) (fun x => x ^ (-(1 / 2 : ℝ))) x

lemma invSqrtInd_nonneg (x : ℝ) : 0 ≤ invSqrtInd x := by
  unfold invSqrtInd
  by_cases h : x ∈ Ioc (0 : ℝ) 1
  · rw [indicator_of_mem h]; exact Real.rpow_nonneg h.1.le _
  · rw [indicator_of_notMem h]

lemma integrable_invSqrtInd : Integrable invSqrtInd volume := by
  unfold invSqrtInd
  rw [integrable_indicator_iff measurableSet_Ioc]
  exact (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) (by norm_num)).1

/-- `|log t| ≤ 4 t^{-1/4}` on `(0, 1]`. -/
lemma abs_log_le_rpow {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) : |Real.log t| ≤ 4 * t ^ (-(1 / 4 : ℝ)) := by
  have h1 : 1 ≤ t⁻¹ := one_le_inv_iff₀.2 ⟨ht, ht1⟩
  have hl := Real.log_le_rpow_div (x := t⁻¹) (by positivity) (show (0 : ℝ) < 1 / 4 by norm_num)
  rw [Real.log_inv, Real.inv_rpow ht.le, ← Real.rpow_neg ht.le] at hl
  rw [abs_of_nonpos (Real.log_nonpos ht.le ht1)]
  linarith

/-- `log(x²)² ≤ 64(g(x) + g(-x)) + 4x²`. -/
lemma log_sq_sq_le (x : ℝ) : Real.log (x ^ 2) ^ 2 ≤ 64 * (invSqrtInd x + invSqrtInd (-x)) + 4 * x ^ 2 := by
  have hg1 := invSqrtInd_nonneg x
  have hg2 := invSqrtInd_nonneg (-x)
  rcases eq_or_ne x 0 with rfl | hx
  · simp; positivity
  have hax : 0 < |x| := abs_pos.2 hx
  have hl : Real.log (x ^ 2) = 2 * Real.log |x| := by
    rw [← sq_abs, Real.log_pow]; push_cast; ring
  rw [hl]
  by_cases h1 : |x| ≤ 1
  · have hb := abs_log_le_rpow hax h1
    have hsq : Real.log |x| ^ 2 ≤ (4 * |x| ^ (-(1 / 4 : ℝ))) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hb 2
    have he : (4 * |x| ^ (-(1 / 4 : ℝ))) ^ 2 = 16 * |x| ^ (-(1 / 2 : ℝ)) := by
      rw [mul_pow, ← Real.rpow_natCast (|x| ^ _), ← Real.rpow_mul hax.le]; norm_num
    have hg : |x| ^ (-(1 / 2 : ℝ)) ≤ invSqrtInd x + invSqrtInd (-x) := by
      rcases lt_or_gt_of_ne hx with hneg | hpos
      · have : -x ∈ Ioc (0 : ℝ) 1 := ⟨by linarith, by rw [abs_of_neg hneg] at h1; linarith⟩
        have e : invSqrtInd (-x) = |x| ^ (-(1 / 2 : ℝ)) := by
          rw [invSqrtInd, indicator_of_mem this, abs_of_neg hneg]
        linarith
      · have : x ∈ Ioc (0 : ℝ) 1 := ⟨hpos, by rw [abs_of_pos hpos] at h1; exact h1⟩
        have e : invSqrtInd x = |x| ^ (-(1 / 2 : ℝ)) := by
          rw [invSqrtInd, indicator_of_mem this, abs_of_pos hpos]
        linarith
    nlinarith [sq_nonneg x]
  · push Not at h1
    have h0 : 0 ≤ Real.log |x| := Real.log_nonneg h1.le
    have hb : Real.log |x| ≤ |x| := (Real.log_le_sub_one_of_pos hax).trans (by linarith)
    have : Real.log |x| ^ 2 ≤ |x| ^ 2 := pow_le_pow_left₀ h0 hb 2
    rw [sq_abs] at this
    nlinarith

/-- **`log(x²) ∈ L²` for every real Gaussian law.** -/
theorem memLp_log_sq_gaussianReal (m : ℝ) (v : ℝ≥0) :
    MemLp (fun x : ℝ => Real.log (x ^ 2)) 2 (gaussianReal m v) := by
  have hmeas : AEStronglyMeasurable (fun x : ℝ => Real.log (x ^ 2)) (gaussianReal m v) :=
    (Real.measurable_log.comp (measurable_id.pow_const 2)).aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq hmeas]
  rcases eq_or_ne v 0 with rfl | hv
  · rw [gaussianReal_zero_var]; exact integrable_dirac eNorm_lt_top
  -- `N(m, v) ≤ C • volume`
  set C : ℝ≥0∞ := ENNReal.ofReal (Real.sqrt (2 * π * v))⁻¹
  have hle : gaussianReal m v ≤ C • volume := by
    rw [gaussianReal_of_var_ne_zero _ hv, ← withDensity_const]
    refine withDensity_mono (ae_of_all _ fun x => ?_)
    simp only [gaussianPDF, C]
    refine ENNReal.ofReal_le_ofReal ?_
    unfold gaussianPDFReal
    have : Real.exp (-(x - m) ^ 2 / (2 * v)) ≤ 1 := Real.exp_le_one_iff.2 (by
      have : (0 : ℝ) < 2 * v := by positivity
      exact div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg (x - m)]) this.le)
    have h0 : 0 ≤ (Real.sqrt (2 * π * v))⁻¹ := by positivity
    calc (Real.sqrt (2 * π * v))⁻¹ * Real.exp (-(x - m) ^ 2 / (2 * v)) ≤ (Real.sqrt (2 * π * v))⁻¹ * 1 :=
          mul_le_mul_of_nonneg_left this h0
      _ = _ := mul_one _
  have hC : C ≠ ⊤ := ENNReal.ofReal_ne_top
  have hg : Integrable (fun x => invSqrtInd x + invSqrtInd (-x)) (gaussianReal m v) :=
    ((integrable_invSqrtInd.add integrable_invSqrtInd.comp_neg).smul_measure hC).mono_measure hle
  have hx2 : Integrable (fun x : ℝ => x ^ 2) (gaussianReal m v) := by
    have := (memLp_id_gaussianReal (μ := m) (v := v) 2).integrable_sq
    simpa using this
  refine Integrable.mono' ((hg.const_mul 64).add (hx2.const_mul 4)) (hmeas.pow 2) (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact log_sq_sq_le x

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- **`log(U²) ∈ L²` for a real Gaussian random variable `U`.** -/
theorem memLp_log_sq_of_hasGaussianLaw {U : Ω → ℝ} (hU : HasGaussianLaw U P) :
    MemLp (fun ω => Real.log (U ω ^ 2)) 2 P := by
  have hae : AEMeasurable U P := hU.aemeasurable
  have h := memLp_log_sq_gaussianReal P[U] Var[U; P].toNNReal
  rw [← hU.map_eq_gaussianReal] at h
  exact h.comp_of_map hae

/-- `|log(U² + V²)| ≤ 2|U| + 2|V| + |log U²| + |log V²|`. -/
lemma abs_log_sq_add_sq_le (u v : ℝ) :
    |Real.log (u ^ 2 + v ^ 2)| ≤ 2 * |u| + 2 * |v| + |Real.log (u ^ 2)| + |Real.log (v ^ 2)| := by
  have hu := abs_nonneg (Real.log (u ^ 2))
  have hv := abs_nonneg (Real.log (v ^ 2))
  rcases eq_or_lt_of_le (add_nonneg (sq_nonneg u) (sq_nonneg v)) with h0 | hpos
  · rw [← h0, Real.log_zero, abs_zero]; positivity
  have hup : Real.log (u ^ 2 + v ^ 2) ≤ 2 * |u| + 2 * |v| := by
    have h1 : u ^ 2 + v ^ 2 ≤ (1 + |u| + |v|) ^ 2 := by
      nlinarith [sq_abs u, sq_abs v, abs_nonneg u, abs_nonneg v, mul_nonneg (abs_nonneg u) (abs_nonneg v)]
    have h2 := Real.log_le_log hpos h1
    rw [Real.log_pow] at h2
    have h3 := Real.log_le_sub_one_of_pos (show 0 < 1 + |u| + |v| by positivity)
    push_cast at h2; linarith
  have hlow : -(|Real.log (u ^ 2)| + |Real.log (v ^ 2)|) ≤ Real.log (u ^ 2 + v ^ 2) := by
    rcases eq_or_ne u 0 with rfl | hu0
    · have hv0 : 0 < v ^ 2 := by simpa using hpos
      have := Real.log_le_log hv0 (show v ^ 2 ≤ 0 ^ 2 + v ^ 2 by simp)
      linarith [neg_abs_le (Real.log (v ^ 2))]
    · have hu0' : 0 < u ^ 2 := by positivity
      have := Real.log_le_log hu0' (show u ^ 2 ≤ u ^ 2 + v ^ 2 by nlinarith [sq_nonneg v])
      linarith [neg_abs_le (Real.log (u ^ 2))]
  rw [abs_le]; constructor <;> linarith [abs_nonneg u, abs_nonneg v]

/-- `log(U² + V²) ∈ L²` for real Gaussian `U`, `V` (no joint law needed). -/
theorem memLp_log_sq_add_sq {U V : Ω → ℝ} (hU : HasGaussianLaw U P) (hV : HasGaussianLaw V P) :
    MemLp (fun ω => Real.log (U ω ^ 2 + V ω ^ 2)) 2 P := by
  have hU2 : MemLp U 2 P := hU.memLp_two
  have hV2 : MemLp V 2 P := hV.memLp_two
  have hbound : MemLp (fun ω => 2 * |U ω| + 2 * |V ω| + |Real.log (U ω ^ 2)| + |Real.log (V ω ^ 2)|) 2 P :=
    ((hU2.abs.const_mul 2).add (hV2.abs.const_mul 2)).add (memLp_log_sq_of_hasGaussianLaw hU).abs |>.add (memLp_log_sq_of_hasGaussianLaw hV).abs
  have hmeas : AEStronglyMeasurable (fun ω => Real.log (U ω ^ 2 + V ω ^ 2)) P :=
    (Real.measurable_log.comp_aemeasurable
      ((hU.aemeasurable.pow_const 2).add (hV.aemeasurable.pow_const 2))).aestronglyMeasurable
  refine hbound.of_le hmeas (ae_of_all _ fun ω => ?_)
  rw [Real.norm_eq_abs, Real.norm_eq_abs]
  refine (abs_log_sq_add_sq_le _ _).trans (le_abs_self _)

end GaussianLean

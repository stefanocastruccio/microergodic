import GaussianLean.FeldmanHajek.Equivalent
import GaussianLean.Moments.RealMoments

/-!
# Feldman–Hájek, singularity half: `∑ (λᵢ - 1)² = ∞ ⇒` mutual singularity

For variances `σ v : ℕ → ℝ≥0`, `σᵢ ≠ 0`, with ratios `rᵢ = vᵢ/σᵢ ≤ B`: if `∑ (rᵢ - 1)² = ∞`, then
`gaussPi v ⟂ₘ gaussPi σ`.

Proof (Chebyshev test + Borel–Cantelli). With `cᵢ = rᵢ - 1`, `Tₙ = ∑_{i<n} cᵢ²` and the statistic
`Sₙ(x) = ∑_{i<n} cᵢ (xᵢ²/σᵢ - 1)`: under `gaussPi σ`, `E Sₙ = 0` and `Var Sₙ = 2 Tₙ`; under `gaussPi v`,
`E Sₙ = Tₙ` and `Var Sₙ = 2 ∑ cᵢ² rᵢ² ≤ 2 B² Tₙ` (independent coordinates, `Var(X²) = 2 w²` for `X ~ N(0,w)`).
For `Aₙ = {Sₙ ≥ Tₙ/2}`, Chebyshev gives `gaussPi σ (Aₙ) ≤ 8/Tₙ` and `gaussPi v (Aₙᶜ) ≤ 8 B²/Tₙ`. Since `Tₙ → ∞`,
pick `n_k` with `T_{n_k} ≥ 2^k`; Borel–Cantelli on `A_{n_k}` and on `A_{n_k}ᶜ` shows that `limsup A_{n_k}` is
`gaussPi σ`-null and its complement is `gaussPi v`-null.
-/

namespace GaussianLean

open MeasureTheory ProbabilityTheory Filter Topology Measure
open scoped ENNReal NNReal

/-- One summand of the test statistic: `cᵢ (y²/σᵢ - 1)` with `cᵢ = vᵢ/σᵢ - 1`. -/
noncomputable def testTerm (σ v : ℕ → ℝ≥0) (i : ℕ) (y : ℝ) : ℝ := ((v i : ℝ) / σ i - 1) * (y ^ 2 / σ i - 1)

/-- The test statistic `Sₙ(x) = ∑_{i<n} cᵢ (xᵢ²/σᵢ - 1)`. -/
noncomputable def testStat (σ v : ℕ → ℝ≥0) (n : ℕ) (x : ℕ → ℝ) : ℝ :=
  ∑ i ∈ Finset.range n, testTerm σ v i (x i)

@[fun_prop]
lemma measurable_testTerm (σ v : ℕ → ℝ≥0) (i : ℕ) : Measurable (testTerm σ v i) := by
  unfold testTerm; fun_prop

lemma measurable_testStat (σ v : ℕ → ℝ≥0) (n : ℕ) : Measurable (testStat σ v n) := by
  unfold testStat
  exact Finset.measurable_sum _ fun i _ => (measurable_testTerm σ v i).comp (measurable_pi_apply i)

lemma memLp_testTerm (σ v : ℕ → ℝ≥0) (i : ℕ) (w : ℝ≥0) : MemLp (testTerm σ v i) 2 (gaussianReal 0 w) := by
  have e : testTerm σ v i = fun y => ((v i : ℝ) / σ i - 1) * ((σ i : ℝ)⁻¹ * y ^ 2 - 1) := by
    funext y; simp only [testTerm]; ring
  have h : MemLp (fun y : ℝ => (σ i : ℝ)⁻¹ * y ^ 2 - 1) 2 (gaussianReal 0 w) :=
    MemLp.sub (MemLp.const_mul (memLp_sq_gaussianReal w) _) (memLp_const 1)
  rw [e]; exact MemLp.const_mul h _

lemma integral_testTerm (σ v : ℕ → ℝ≥0) (i : ℕ) (w : ℝ≥0) :
    ∫ y, testTerm σ v i y ∂gaussianReal 0 w = ((v i : ℝ) / σ i - 1) * ((w : ℝ) / σ i - 1) := by
  unfold testTerm
  rw [integral_const_mul, integral_sub ((integrable_pow_gaussianReal w 2).div_const _) (integrable_const 1),
    integral_div, integral_sq_gaussianReal]
  simp

lemma variance_testTerm (σ v : ℕ → ℝ≥0) (i : ℕ) (w : ℝ≥0) :
    Var[testTerm σ v i; gaussianReal 0 w] = ((v i : ℝ) / σ i - 1) ^ 2 * (2 * ((w : ℝ) / σ i) ^ 2) := by
  have e : testTerm σ v i = fun y => ((v i : ℝ) / σ i - 1) * ((fun y : ℝ => (σ i : ℝ)⁻¹ * y ^ 2) y - 1) := by
    funext y; simp only [testTerm]; ring
  rw [e, variance_const_mul, variance_sub_const (by fun_prop), variance_const_mul, variance_sq_gaussianReal]
  congr 1
  rw [div_pow, inv_pow]; ring

section Moments

variable (σ v w : ℕ → ℝ≥0)

lemma memLp_testTerm_pi (i : ℕ) : MemLp (fun x : ℕ → ℝ => testTerm σ v i (x i)) 2 (gaussPi w) :=
  (memLp_testTerm σ v i (w i)).comp_measurePreserving (measurePreserving_eval_infinitePi _ i)

lemma memLp_testStat (n : ℕ) : MemLp (testStat σ v n) 2 (gaussPi w) := by
  have : testStat σ v n = ∑ i ∈ Finset.range n, fun x : ℕ → ℝ => testTerm σ v i (x i) := by
    funext x; simp [testStat]
  rw [this]
  exact memLp_finsetSum' _ fun i _ => memLp_testTerm_pi σ v w i

lemma integral_testStat (n : ℕ) :
    ∫ x, testStat σ v n x ∂gaussPi w =
      ∑ i ∈ Finset.range n, ((v i : ℝ) / σ i - 1) * ((w i : ℝ) / σ i - 1) := by
  unfold testStat
  rw [integral_finsetSum _ fun i _ => (memLp_testTerm_pi σ v w i).integrable one_le_two]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← integral_testTerm σ v i (w i)]
  rw [← (measurePreserving_eval_infinitePi (fun i => gaussianReal 0 (w i)) i).map_eq,
    integral_map (measurable_pi_apply i).aemeasurable (measurable_testTerm σ v i).aestronglyMeasurable]

lemma variance_testStat (n : ℕ) :
    Var[testStat σ v n; gaussPi w] =
      ∑ i ∈ Finset.range n, ((v i : ℝ) / σ i - 1) ^ 2 * (2 * ((w i : ℝ) / σ i) ^ 2) := by
  have : testStat σ v n = ∑ i ∈ Finset.range n, fun x : ℕ → ℝ => testTerm σ v i (x i) := by
    funext x; simp [testStat]
  rw [this, IndepFun.variance_sum (fun i _ => memLp_testTerm_pi σ v w i)]
  · refine Finset.sum_congr rfl fun i _ => ?_
    have h := (measurePreserving_eval_infinitePi (fun i => gaussianReal 0 (w i)) i).variance_fun_comp
      (f := testTerm σ v i) (measurable_testTerm σ v i).aemeasurable
    exact h.trans (variance_testTerm σ v i (w i))
  · intro i _ j _ hij
    exact (iIndepFun_infinitePi (P := fun i => gaussianReal 0 (w i))
      (X := fun i y => testTerm σ v i y) (fun i => measurable_testTerm σ v i)).indepFun hij

end Moments

/-- **Feldman–Hájek, singularity.** If the variance ratios `vᵢ/σᵢ` are bounded and `∑ (vᵢ/σᵢ - 1)² = ∞`,
then `gaussPi v ⟂ₘ gaussPi σ`. -/
theorem gaussPi_mutuallySingular (σ v : ℕ → ℝ≥0) (hσ : ∀ i, σ i ≠ 0) (B : ℝ)
    (hB : ∀ i, (v i : ℝ) / σ i ≤ B)
    (hns : ¬ Summable fun i => ((v i : ℝ) / σ i - 1) ^ 2) :
    gaussPi v ⟂ₘ gaussPi σ := by
  set T : ℕ → ℝ := fun n => ∑ i ∈ Finset.range n, ((v i : ℝ) / σ i - 1) ^ 2 with hTdef
  have hT : Tendsto T atTop atTop := (not_summable_iff_tendsto_nat_atTop_of_nonneg (fun i => sq_nonneg _)).1 hns
  have hex : ∀ k : ℕ, ∃ n, (2 : ℝ) ^ k ≤ T n := fun k => (tendsto_atTop.1 hT ((2 : ℝ) ^ k)).exists
  choose N hN using hex
  have hTpos : ∀ k, 0 < T (N k) := fun k => lt_of_lt_of_le (by positivity) (hN k)
  set A : ℕ → Set (ℕ → ℝ) := fun k => {x | T (N k) / 2 ≤ testStat σ v (N k) x} with hA
  have hAm : ∀ k, MeasurableSet (A k) := fun k => measurableSet_le measurable_const (measurable_testStat _ _ _)
  set K : ℝ := 8 + 8 * B ^ 2 with hK
  have hK0 : 0 ≤ K := by positivity
  -- `1/T(N k) ≤ (1/2)^k`
  have hinv : ∀ k, 1 / T (N k) ≤ (1 / 2 : ℝ) ^ k := by
    intro k
    rw [one_div_pow, one_div_le_one_div (hTpos k) (by positivity)]
    exact hN k
  have hr0 : ∀ i, 0 ≤ (v i : ℝ) / σ i := fun i => by positivity
  -- Chebyshev under `gaussPi σ`
  have h1 : ∀ k, gaussPi σ (A k) ≤ ENNReal.ofReal (K * (1 / 2 : ℝ) ^ k) := by
    intro k
    have hmean : ∫ x, testStat σ v (N k) x ∂gaussPi σ = 0 := by
      rw [integral_testStat]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [div_self (by exact_mod_cast hσ i)]; ring
    have hvar : Var[testStat σ v (N k); gaussPi σ] = 2 * T (N k) := by
      rw [variance_testStat, hTdef, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [div_self (by exact_mod_cast hσ i)]; ring
    calc gaussPi σ (A k)
        ≤ gaussPi σ {x | T (N k) / 2 ≤ |testStat σ v (N k) x - ∫ y, testStat σ v (N k) y ∂gaussPi σ|} := by
          refine measure_mono fun x hx => ?_
          simp only [Set.mem_ofPred_eq, hA] at hx ⊢
          rw [hmean, sub_zero]; exact hx.trans (le_abs_self _)
      _ ≤ ENNReal.ofReal (Var[testStat σ v (N k); gaussPi σ] / (T (N k) / 2) ^ 2) :=
          meas_ge_le_variance_div_sq (memLp_testStat σ v σ _) (by linarith [hTpos k])
      _ ≤ ENNReal.ofReal (K * (1 / 2 : ℝ) ^ k) := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [hvar]
          have hT0 := hTpos k
          have e : 2 * T (N k) / (T (N k) / 2) ^ 2 = 8 * (1 / T (N k)) := by field_simp; ring
          rw [e]
          have := hinv k
          have : (0 : ℝ) ≤ (1 / 2) ^ k := by positivity
          nlinarith [sq_nonneg B]
  -- Chebyshev under `gaussPi v`
  have h2 : ∀ k, gaussPi v (A k)ᶜ ≤ ENNReal.ofReal (K * (1 / 2 : ℝ) ^ k) := by
    intro k
    have hmean : ∫ x, testStat σ v (N k) x ∂gaussPi v = T (N k) := by
      rw [integral_testStat]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    have hvar : Var[testStat σ v (N k); gaussPi v] ≤ 2 * B ^ 2 * T (N k) := by
      rw [variance_testStat, hTdef, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      have hb : ((v i : ℝ) / σ i) ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ (hr0 i) (hB i) 2
      nlinarith [sq_nonneg ((v i : ℝ) / σ i - 1)]
    calc gaussPi v (A k)ᶜ
        ≤ gaussPi v {x | T (N k) / 2 ≤ |testStat σ v (N k) x - ∫ y, testStat σ v (N k) y ∂gaussPi v|} := by
          refine measure_mono fun x hx => ?_
          simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, hA, not_le] at hx ⊢
          rw [hmean, abs_sub_comm]
          refine le_trans ?_ (le_abs_self _)
          linarith
      _ ≤ ENNReal.ofReal (Var[testStat σ v (N k); gaussPi v] / (T (N k) / 2) ^ 2) :=
          meas_ge_le_variance_div_sq (memLp_testStat σ v v _) (by linarith [hTpos k])
      _ ≤ ENNReal.ofReal (K * (1 / 2 : ℝ) ^ k) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hT0 := hTpos k
          have hsq : 0 < (T (N k) / 2) ^ 2 := by positivity
          calc Var[testStat σ v (N k); gaussPi v] / (T (N k) / 2) ^ 2
              ≤ 2 * B ^ 2 * T (N k) / (T (N k) / 2) ^ 2 := div_le_div_of_nonneg_right hvar hsq.le
            _ = 8 * B ^ 2 * (1 / T (N k)) := by field_simp; ring
            _ ≤ K * (1 / 2 : ℝ) ^ k := by
                have := hinv k
                have : (0 : ℝ) ≤ (1 / 2) ^ k := by positivity
                have : 0 ≤ 1 / T (N k) := by positivity
                nlinarith [sq_nonneg B]
  -- summability of the bounds
  have hsum : ∑' k, ENNReal.ofReal (K * (1 / 2 : ℝ) ^ k) ≠ ∞ := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity)
      ((summable_geometric_two).mul_left K)]
    exact ENNReal.ofReal_ne_top
  have hBC1 : gaussPi σ (limsup A atTop) = 0 :=
    measure_limsup_atTop_eq_zero (ne_top_of_le_ne_top hsum (tsum_le_tsum h1))
  have hBC2 : gaussPi v (limsup (fun k => (A k)ᶜ) atTop) = 0 :=
    measure_limsup_atTop_eq_zero (ne_top_of_le_ne_top hsum (tsum_le_tsum h2))
  have hmeas : MeasurableSet (limsup A atTop) := by
    rw [Filter.limsup_eq_iInf_iSup_of_nat]
    exact MeasurableSet.iInter fun n => MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun _ => hAm i
  refine ⟨(limsup A atTop)ᶜ, hmeas.compl, ?_, by rwa [compl_compl]⟩
  refine measure_mono_null (fun x hx => ?_) hBC2
  rw [Set.mem_compl_iff, mem_limsup_iff_frequently_mem, not_frequently] at hx
  rw [mem_limsup_iff_frequently_mem]
  exact hx.frequently

end GaussianLean

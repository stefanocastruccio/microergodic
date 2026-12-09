import Mathlib

/-!
# Characteristic-function estimates for the CLT of weighted sums (paper: Lemma `lem:qf`)

Analytic ingredients of the triangular-array central limit theorem used for Gaussian quadratic forms:

* `norm_prod_sub_prod_le`: `‖∏ aᵢ - ∏ bᵢ‖ ≤ ∑ ‖aᵢ - bᵢ‖` when all `‖aᵢ‖, ‖bᵢ‖ ≤ 1`;
* `charFun_sub_taylor_small`: for a probability measure `ν` on `ℝ` with mean `0` and second moment `v`,
  `‖charFun ν u - (1 - v u² / 2)‖ ≤ ε u²` for all `|u| ≤ δ` (uniform second-order Taylor bound);
* `norm_cexp_neg_sub_le`: `‖exp(-w) - (1 - w)‖ ≤ w²` for real `0 ≤ w ≤ 1`.
-/

open MeasureTheory ProbabilityTheory Complex Filter Asymptotics
open scoped Real Topology

namespace GaussianLean

/-- Telescoping bound for products of complex numbers in the closed unit disc. -/
theorem norm_prod_sub_prod_le {ι : Type*} (s : Finset ι) (a b : ι → ℂ)
    (ha : ∀ i ∈ s, ‖a i‖ ≤ 1) (hb : ∀ i ∈ s, ‖b i‖ ≤ 1) :
    ‖∏ i ∈ s, a i - ∏ i ∈ s, b i‖ ≤ ∑ i ∈ s, ‖a i - b i‖ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.prod_insert hj, Finset.sum_insert hj]
    have ha' : ∀ i ∈ s, ‖a i‖ ≤ 1 := fun i hi => ha i (Finset.mem_insert_of_mem hi)
    have hb' : ∀ i ∈ s, ‖b i‖ ≤ 1 := fun i hi => hb i (Finset.mem_insert_of_mem hi)
    have hprod : ‖∏ i ∈ s, b i‖ ≤ 1 := by
      rw [norm_prod]; exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) hb'
    have key : a j * ∏ i ∈ s, a i - b j * ∏ i ∈ s, b i =
        a j * (∏ i ∈ s, a i - ∏ i ∈ s, b i) + (a j - b j) * ∏ i ∈ s, b i := by ring
    rw [key]
    calc ‖a j * (∏ i ∈ s, a i - ∏ i ∈ s, b i) + (a j - b j) * ∏ i ∈ s, b i‖
        ≤ ‖a j‖ * ‖∏ i ∈ s, a i - ∏ i ∈ s, b i‖ + ‖a j - b j‖ * ‖∏ i ∈ s, b i‖ := by
          refine (norm_add_le _ _).trans ?_; rw [norm_mul, norm_mul]
      _ ≤ 1 * ∑ i ∈ s, ‖a i - b i‖ + ‖a j - b j‖ * 1 := by
          gcongr
          · exact ha j (Finset.mem_insert_self j s)
          · exact ih ha' hb'
      _ = ‖a j - b j‖ + ∑ i ∈ s, ‖a i - b i‖ := by ring

/-- `‖exp(-w) - (1 - w)‖ ≤ w²` for real `w` with `|w| ≤ 1`. -/
theorem norm_cexp_neg_sub_le {w : ℝ} (hw : |w| ≤ 1) :
    ‖cexp (-(w : ℂ)) - (1 - w)‖ ≤ w ^ 2 := by
  have h := Real.norm_exp_sub_one_sub_id_le (x := -w) (by simpa using hw)
  have : cexp (-(w : ℂ)) - (1 - w) = ((Real.exp (-w) - 1 - (-w) : ℝ) : ℂ) := by
    push_cast; ring
  rw [this, Complex.norm_real]
  simpa using h

/-- **Uniform second-order Taylor bound for characteristic functions.** If `ν` is a probability
measure on `ℝ` with finite second moment, mean `0` and `∫ x² dν = v`, then for every `ε > 0` there is
`δ > 0` with `‖charFun ν u - (1 - v u²/2)‖ ≤ ε u²` whenever `|u| ≤ δ`. -/
theorem charFun_sub_taylor_small (ν : Measure ℝ) [IsProbabilityMeasure ν] (h2 : MemLp id 2 ν)
    (h0 : ∫ x, x ∂ν = 0) {v : ℝ} (hv : ∫ x, x ^ 2 ∂ν = v) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ u : ℝ, |u| ≤ δ → ‖charFun ν u - (1 - v * u ^ 2 / 2)‖ ≤ ε * u ^ 2 := by
  have hT := taylorWithinEval_charFun_two_zero (P := ν) (X := id) aemeasurable_id
    (by simpa using h2)
  have hL := taylor_isLittleO_univ (f := charFun ν) (x₀ := 0) (n := 2) (contDiff_charFun h2)
  have heq : ∀ t, taylorWithinEval (charFun ν) 2 Set.univ 0 t = 1 - v * t ^ 2 / 2 := by
    intro t
    have := hT t
    simp only [Measure.map_id] at this
    rw [this]
    have e1 : ν[id] = 0 := by simpa using h0
    have e2 : ν[id ^ 2] = v := by simpa [Pi.pow_apply] using hv
    rw [e1, e2]; push_cast; ring
  simp_rw [heq, sub_zero] at hL
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp (hL.def hε)
  refine ⟨δ / 2, by positivity, fun u hu => ?_⟩
  have h := hball (y := u) (by rw [Real.dist_eq, sub_zero]; linarith)
  simpa [Real.norm_eq_abs, abs_pow, sq_abs] using h

end GaussianLean

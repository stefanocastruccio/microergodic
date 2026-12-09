import Mathlib
import GaussianLean.PowerTerms.HomogeneousLimit
import GaussianLean.PowerTerms.GaussianTests

/-!
# Power terms V: the constant `c_{d,s}`
(paper: Lemma `lem:power`: `c_{d,s} = 2^s Γ((d+s)/2) / (π^{d/2} Γ(-s/2))`.)

We identify the constant `A = powConst ζ s` of `powFT_asymptotic` by testing against
`φ_m(ω) = e^{-|ω|²}(1-e^{-|ω|²})^m` with `2m > s`. By the scaled Parseval identity,
`∫ 2^{KD} F(2^K η) φ_m(η) dη = ∫ ζ(2^{-K} y) |y|^s φ̂_m(y) dy`; dominated convergence gives
`A ∫ |η|^{-D} φ_m = ∫ |y|^s φ̂_m`. Both sides are polar integrals: the left one is `σ/2 · J_m(-s/2,1)`, which
equals `σ/2 · Γ(-s/2) Δ_m` by `gJ_eq'`, and the right one is `σ/2 · π^{d/2} 2^{d+s} Γ((d+s)/2) Δ_m`.
Since `J_m > 0`, `Δ_m ≠ 0`, whence `A = π^{d/2} 2^{d+s} Γ((d+s)/2)/Γ(-s/2) = (2π)^d c_{d,s}`.
-/

open Real MeasureTheory Complex Filter Topology Metric Set
open scoped ContDiff RealInnerProductSpace

set_option linter.unusedSectionVars false

noncomputable section

namespace GaussianLean

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- The paper's constant `c_{d,s} = 2^s Γ((d+s)/2) / (π^{d/2} Γ(-s/2))` (same formula as `Microergodic.cds`). -/
def cPow (d s : ℝ) : ℝ := 2 ^ s * Real.Gamma ((d + s) / 2) / (π ^ (d / 2) * Real.Gamma (-s / 2))

variable {ζ : V → ℝ} {s : ℝ}

lemma testR_nonneg (m : ℕ) (x : V) : 0 ≤ testR m x := by
  rw [testR_eq]
  have := one_sub_exp_neg_nonneg (u := ‖x‖ ^ 2) (by positivity)
  positivity

/-- **Scaled identity.** `∫ λ^D F(λη) φ_m(η) dη = ∫ ζ(y/λ) |y|^s φ̂_m(y) dy`. -/
theorem scaled_test_identity [Nontrivial V] (hζ : IsCutoff ζ) (hs : -dimR V < s) (m : ℕ) {lam : ℝ}
    (hl : 0 < lam) :
    ∫ η : V, ((lam ^ Dexp V s : ℝ) : ℂ) * powFT ζ s (lam • η) * ((testR m η : ℝ) : ℂ) =
      ∫ y : V, ((dil ζ lam y * ‖y‖ ^ s * testHat m y : ℝ) : ℂ) := by
  simp_rw [mul_assoc]
  rw [integral_const_mul, powFT, paperFT_scaled_parseval (hζ.integrable hs) (integrable_testC m)]
  simp_rw [paperFT_testC]
  rw [integral_eq_smul_comp (inv_pos.2 hl), ← mul_assoc, ← integral_const_mul]
  congr 1; funext y
  simp only [powMul, dil, smul_smul, mul_inv_cancel₀ hl.ne', one_smul, norm_smul, Real.norm_eq_abs,
    abs_inv, abs_of_pos hl, mul_rpow (inv_pos.2 hl).le (norm_nonneg y)]
  rw [Dexp, rpow_add hl, inv_rpow hl.le, rpow_natCast, inv_pow]
  push_cast
  field_simp

lemma ae_ne_zero [Nontrivial V] : ∀ᵐ η : V, η ≠ 0 := by
  rw [ae_iff]; simp only [ne_eq, not_not, ofPred_eq_eq_singleton]; exact measure_singleton 0

/-- Left side limit. -/
theorem tendsto_lhs [Nontrivial V] (hζ : IsCutoff ζ) (hs : -dimR V < s) {m : ℕ} (hm : s < 2 * m) :
    Tendsto (fun K : ℕ => ∫ η : V, dyadSeq ζ s K η * ((testR m η : ℝ) : ℂ)) atTop
      (𝓝 (powConst ζ s * ((∫ η : V, ‖η‖ ^ (-Dexp V s) * testR m η : ℝ) : ℂ))) := by
  obtain ⟨C, hC⟩ := powFT_global_bound hζ hs
  have hcont : Continuous (powFT ζ s) := continuous_paperFT (hζ.integrable hs)
  rw [← integral_complex_ofReal, ← integral_const_mul]
  refine tendsto_integral_of_dominated_convergence (fun η => C * (‖η‖ ^ (-Dexp V s) * testR m η))
    (fun K => ?_) ((integrable_norm_rpow_test hm).const_mul C) (fun K => ?_) ?_
  · refine (Continuous.mul ?_ (Complex.continuous_ofReal.comp
      (show Continuous (testR (V := V) m) by unfold testR; fun_prop))).aestronglyMeasurable
    exact continuous_const.mul (hcont.comp (continuous_const_smul _))
  · filter_upwards [ae_ne_zero] with η hη
    have h2K : (0 : ℝ) < 2 ^ K := by positivity
    have hb := hC _ (smul_ne_zero h2K.ne' hη)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (testR_nonneg m η), dyadSeq,
      norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos h2K, mul_rpow h2K.le (norm_nonneg _)] at hb
    have : ((2 : ℝ) ^ K) ^ Dexp V s * ‖powFT ζ s ((2 : ℝ) ^ K • η)‖ ≤ C * ‖η‖ ^ (-Dexp V s) := by
      calc ((2 : ℝ) ^ K) ^ Dexp V s * ‖powFT ζ s ((2 : ℝ) ^ K • η)‖
          ≤ ((2 : ℝ) ^ K) ^ Dexp V s * (C * (((2 : ℝ) ^ K) ^ (-Dexp V s) * ‖η‖ ^ (-Dexp V s))) :=
            mul_le_mul_of_nonneg_left hb (by positivity)
        _ = C * ‖η‖ ^ (-Dexp V s) := by
            rw [rpow_neg (by positivity)]; field_simp
    calc ((2 : ℝ) ^ K) ^ Dexp V s * ‖powFT ζ s ((2 : ℝ) ^ K • η)‖ * testR m η
        ≤ C * ‖η‖ ^ (-Dexp V s) * testR m η := mul_le_mul_of_nonneg_right this (testR_nonneg m η)
      _ = _ := by ring
  · filter_upwards [ae_ne_zero] with η hη
    have := (tendsto_dyadSeq_const hζ hs hη).mul_const ((testR m η : ℝ) : ℂ)
    convert this using 2
    push_cast; ring

lemma integrable_norm_rpow_testHat [Nontrivial V] (hs : -dimR V < s) (m : ℕ) :
    Integrable (fun y : V => ‖y‖ ^ s * testHat m y) := by
  simp_rw [testHat, Finset.mul_sum]
  refine integrable_finsetSum _ fun j _ => ?_
  have h := (integrable_norm_rpow_gauss (V := V) (c := 1 / (4 * (1 + j))) (by positivity) hs).const_mul
    (tcoef m j * (π / (1 + j)) ^ (dimR V / 2))
  refine h.congr (Eventually.of_forall fun y => ?_)
  simp only
  rw [show -‖y‖ ^ 2 / (4 * (1 + (j : ℝ))) = -(1 / (4 * (1 + j))) * ‖y‖ ^ 2 by ring]
  ring

/-- Right side limit. -/
theorem tendsto_rhs [Nontrivial V] (hζ : IsCutoff ζ) (hs : -dimR V < s) (m : ℕ) :
    Tendsto (fun K : ℕ => ∫ y : V, ((dil ζ ((2 : ℝ) ^ K) y * ‖y‖ ^ s * testHat m y : ℝ) : ℂ)) atTop
      (𝓝 ((∫ y : V, ‖y‖ ^ s * testHat m y : ℝ) : ℂ)) := by
  obtain ⟨B, hB⟩ := hζ.bounded
  obtain ⟨r, hr, h1⟩ := hζ.one_near
  have hζ0 : ζ 0 = 1 := h1 0 (by simpa using hr)
  rw [← integral_complex_ofReal]
  have hint := integrable_norm_rpow_testHat hs m (V := V)
  refine tendsto_integral_of_dominated_convergence (fun y => B * ‖‖y‖ ^ s * testHat m y‖)
    (fun K => ?_) (hint.norm.const_mul B) (fun K => Eventually.of_forall fun y => ?_)
    (Eventually.of_forall fun y => ?_)
  · refine Complex.continuous_ofReal.comp_aestronglyMeasurable ?_
    have : AEStronglyMeasurable (fun y : V => dil ζ ((2 : ℝ) ^ K) y) volume :=
      (hζ.smooth.continuous.comp (continuous_const_smul _)).aestronglyMeasurable
    exact (this.mul hint.1).congr (Eventually.of_forall fun y => by simp [mul_assoc])
  · rw [Complex.norm_real, mul_assoc, norm_mul]
    exact mul_le_mul_of_nonneg_right (by simpa [Real.norm_eq_abs, dil] using hB _) (norm_nonneg _)
  · have hlim : Tendsto (fun K : ℕ => dil ζ ((2 : ℝ) ^ K) y) atTop (𝓝 1) := by
      rw [← hζ0]
      refine (hζ.smooth.continuous.tendsto 0).comp ?_
      have : Tendsto (fun K : ℕ => ((2 : ℝ) ^ K)⁻¹) atTop (𝓝 0) := by
        simpa [inv_pow] using tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 2⁻¹)
          (by norm_num : (2:ℝ)⁻¹ < 1)
      simpa using this.smul_const y
    have h2 := hlim.mul_const (‖y‖ ^ s * testHat m y)
    rw [one_mul] at h2
    refine Tendsto.congr (fun K => ?_) ((Complex.continuous_ofReal.tendsto _).comp h2)
    simp [mul_assoc]

/-- The identity `A ∫ |η|^{-D} φ_m = ∫ |y|^s φ̂_m`. -/
theorem powConst_identity [Nontrivial V] (hζ : IsCutoff ζ) (hs : -dimR V < s) {m : ℕ}
    (hm : s < 2 * m) :
    powConst ζ s * ((∫ η : V, ‖η‖ ^ (-Dexp V s) * testR m η : ℝ) : ℂ) =
      ((∫ y : V, ‖y‖ ^ s * testHat m y : ℝ) : ℂ) := by
  refine tendsto_nhds_unique (tendsto_lhs hζ hs hm) ((tendsto_rhs hζ hs m).congr fun K => ?_)
  rw [← scaled_test_identity hζ hs m (by positivity : (0 : ℝ) < 2 ^ K)]
  rfl

/-- Polar evaluation of the right side. -/
theorem integral_norm_rpow_testHat [Nontrivial V] (hs : -dimR V < s) (m : ℕ) :
    ∫ y : V, ‖y‖ ^ s * testHat m y = sphConst V * (1 / 2 * (π ^ (dimR V / 2) * 2 ^ (dimR V + s) *
      Real.Gamma ((s + dimR V) / 2) * gDelta m (-s / 2) 1)) := by
  simp_rw [testHat, Finset.mul_sum]
  rw [integral_finsetSum _ fun j _ => ?_]
  · rw [gDelta, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hj : (0 : ℝ) < 1 + j := by positivity
    have e : (fun y : V => ‖y‖ ^ s * (tcoef m j * ((π / (1 + j)) ^ (dimR V / 2) *
        rexp (-‖y‖ ^ 2 / (4 * (1 + j)))))) = fun y => (tcoef m j * (π / (1 + j)) ^ (dimR V / 2)) *
        (‖y‖ ^ s * rexp (-(1 / (4 * (1 + j))) * ‖y‖ ^ 2)) := by
      funext y
      rw [show -‖y‖ ^ 2 / (4 * (1 + (j : ℝ))) = -(1 / (4 * (1 + j))) * ‖y‖ ^ 2 by ring]; ring
    rw [e, integral_const_mul, integral_norm_rpow_gauss (by positivity) hs]
    have h4 : (1 / (4 * (1 + (j : ℝ)))) ^ (-(s + dimR V) / 2) =
        2 ^ (dimR V + s) * (1 + j) ^ ((s + dimR V) / 2) := by
      rw [one_div, inv_rpow (by positivity), ← rpow_neg (by positivity), neg_div, neg_neg,
        mul_rpow (by norm_num) hj.le, show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← rpow_mul (by norm_num)]
      congr 2; ring
    have h5 : (π / (1 + j)) ^ (dimR V / 2) * (1 + (j : ℝ)) ^ ((s + dimR V) / 2) =
        π ^ (dimR V / 2) * (1 + j) ^ (-(-s / 2)) := by
      rw [div_rpow pi_pos.le hj.le, div_mul_eq_mul_div, div_eq_iff (rpow_pos_of_pos hj _).ne', mul_assoc,
        ← rpow_add hj]
      congr 2; ring
    rw [h4, tcoef]
    linear_combination ((-1) ^ j * (m.choose j : ℝ) * sphConst V * 2 ^ (dimR V + s) * (1 / 2) *
      Real.Gamma ((s + dimR V) / 2)) * h5
  · exact ((integrable_norm_rpow_gauss (V := V) (c := 1 / (4 * (1 + j))) (by positivity) hs).const_mul
      (tcoef m j * (π / (1 + j)) ^ (dimR V / 2))).congr (Eventually.of_forall fun y => by
        simp only
        rw [show -‖y‖ ^ 2 / (4 * (1 + (j : ℝ))) = -(1 / (4 * (1 + j))) * ‖y‖ ^ 2 by ring]; ring)

/-- **The constant.** For `s > -d` with `s ∉ {0, 2, 4, …}`: `A = (2π)^d c_{d,s}`. -/
theorem powConst_eq [Nontrivial V] (hζ : IsCutoff ζ) (hs : -dimR V < s) (hk : ∀ k : ℕ, s ≠ 2 * k) :
    powConst ζ s = (((2 * π) ^ dimR V * cPow (dimR V) s : ℝ) : ℂ) := by
  obtain ⟨m, hm⟩ : ∃ m : ℕ, s < 2 * m := by
    obtain ⟨m, hm⟩ := exists_nat_gt (s / 2); exact ⟨m, by linarith⟩
  have hId := powConst_identity hζ hs hm
  have hak : ∀ k : ℕ, -s / 2 ≠ -(k : ℝ) := by
    intro k h; apply hk k; linarith
  have hJ := gJ_eq' (m := m) (b := 1) le_rfl (by linarith) hak
  have hJpos := gJ_pos (m := m) (a := -s / 2) (b := 1) le_rfl (by linarith)
  have hG : Real.Gamma (-s / 2) ≠ 0 := Real.Gamma_ne_zero (fun k => hak k)
  have hΔ : gDelta m (-s / 2) 1 ≠ 0 := by
    intro h; rw [h, mul_zero] at hJ; linarith
  rw [Dexp, integral_norm_rpow_test, integral_norm_rpow_testHat hs, hJ] at hId
  have hσ := (sphConst_pos (V := V)).ne'
  have hpi : (π : ℝ) ^ (dimR V / 2) ≠ 0 := (rpow_pos_of_pos pi_pos _).ne'
  have key : powConst ζ s = ((π ^ (dimR V / 2) * 2 ^ (dimR V + s) * Real.Gamma ((s + dimR V) / 2) /
      Real.Gamma (-s / 2) : ℝ) : ℂ) := by
    have hne : ((sphConst V * (1 / 2 * (Real.Gamma (-s / 2) * gDelta m (-s / 2) 1)) : ℝ) : ℂ) ≠ 0 := by
      rw [Complex.ofReal_ne_zero]
      exact mul_ne_zero hσ (mul_ne_zero (by norm_num) (mul_ne_zero hG hΔ))
    refine mul_right_cancel₀ hne (hId.trans ?_)
    rw [← Complex.ofReal_mul]
    congr 1
    have hG2 : Real.Gamma (-(s / 2)) ≠ 0 := by rwa [neg_div] at hG
    field_simp
  rw [key, cPow]
  congr 1
  rw [mul_rpow (by norm_num) pi_pos.le, rpow_add two_pos, add_comm (dimR V) s]
  have h2 : (π : ℝ) ^ dimR V = π ^ (dimR V / 2) * π ^ (dimR V / 2) := by
    rw [← rpow_add pi_pos]; ring_nf
  rw [h2]
  field_simp

end GaussianLean

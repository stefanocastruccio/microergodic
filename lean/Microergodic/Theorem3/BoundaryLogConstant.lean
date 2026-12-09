import Mathlib
import Microergodic.Theorem3.PolarG
import GaussianLean.Lattice.AngularLogSums
import GaussianLean.Lattice.CriticalPowerSums

/-!
# Lemma `lem:G`, anisotropic boundary case: `D_{N,jj}/log N → ½(L/2π)^d‖ẽ_j‖²_σ` for `2γ_j = d`
(paper: Lemma `lem:G` and its proof; Theorem `thm:clt`)

* `blockI_polar`: `blockI ψ = (∫_{S^{d-1}} ψ dσ) · radB d` (polar coordinates, `integral_polar_mul`);
* `radB_eq`: `radB d = log 2`, read off by comparing the log-scale Riemann sums of `Lattice.AngularLogSums` for `ψ ≡ 1` with the
  isotropic count `tendsto_sum_fullSet_inv_dim_div_log` (uniqueness of limits);
* `tendsto_wsum_fullSet_div_log_polar`, `tendsto_wsum_freqSet_div_log_polar`:
  `(∑_{K₀ ≤ |k| ≤ R} |k|^{-d}ψ(k/|k|)) / log R → (L/2π)^d ∫_{S^{d-1}} ψ dσ` (half lattice, even `ψ`: the factor `½`);
* `ContGramSetup.diag_boundary_tendsto_polar`: for `γ_j = d/2` and any continuous direction functions,
  `D_{N,jj} / log R_N → ½(L/2π)^d ‖ẽ_j‖²_σ` (generalizes the isotropic `SCGram.diag_iso_boundary`).
-/

open MeasureTheory Filter Finset Metric GaussianLean
open scoped Real Topology

noncomputable section

namespace Microergodic

set_option linter.unusedSectionVars false

variable {d J : ℕ}

/-- The radial factor `∫_{1/2}^1 r^{-d} r^{d-1} dr` (in the measure `r^{d-1}dr` of `integral_polar_mul`). -/
def radB (d : ℕ) : ℝ :=
  ∫ r : Set.Ioi (0 : ℝ), (if 1 / 2 < (r : ℝ) ∧ (r : ℝ) ≤ 1 then (r : ℝ) ^ (-(d : ℝ)) else 0)
    ∂(Measure.volumeIoiPow (Module.finrank ℝ (Freq d) - 1))

lemma blockI_polar (hd : 0 < d) {ψ : Freq d → ℝ} (hψ : ContinuousOn ψ (sphere 0 1)) :
    blockI ψ = sphInt ψ * radB d := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  obtain ⟨A, hA0, hA⟩ := homExt_bound hψ
  set h : Freq d → ℝ := fun u => ‖u‖ ^ (-(0 : ℝ)) * phiT ψ u
  have hc : ContinuousOn h ({0}ᶜ) := by
    have h1 : ContinuousOn (phiT ψ) ({0}ᶜ) := by
      refine ContinuousOn.mul ?_ ((continuousOn_homExt hψ).mono fun u hu => hu)
      refine (continuous_norm.max continuous_const).continuousOn.rpow_const fun u _ => Or.inl ?_
      exact (lt_of_lt_of_le (by norm_num) (le_max_right _ _)).ne'
    simpa [h] using h1
  have hmeas : AEStronglyMeasurable h volume := by
    have := hc.aestronglyMeasurable (μ := (volume : Measure (Freq d))) (measurableSet_singleton 0).compl
    rwa [restrict_compl_singleton] at this
  have hbd : ∀ u : Freq d, u ≠ 0 → ‖h u‖ ≤ 4 ^ d * A := by
    intro u hu
    simp only [h, phiT, neg_zero, Real.rpow_zero, one_mul, Real.norm_eq_abs]
    rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (by positivity) _)]
    have h1 : (max ‖u‖ (1 / 4)) ^ (-(d : ℝ)) ≤ 4 ^ d := by
      calc (max ‖u‖ (1 / 4)) ^ (-(d : ℝ)) ≤ (1 / 4 : ℝ) ^ (-(d : ℝ)) :=
            Real.rpow_le_rpow_of_nonpos (by norm_num) (le_max_right _ _) (by simp)
        _ = 4 ^ d := by
            rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, one_div, inv_pow, inv_inv]
    exact mul_le_mul h1 (hA u hu) (abs_nonneg _) (by positivity)
  have hint : IntegrableOn h (closedBall (0 : Freq d) 1) :=
    Measure.integrableOn_of_bounded measure_closedBall_lt_top.ne hmeas (M := 4 ^ d * A)
      (by filter_upwards [ae_restrict_of_ae (ae_ne_zero_freq' hd)] with u hu using hbd u hu)
  have hsub : closedBall (0 : Freq d) (1 / 2) ⊆ closedBall 0 1 := closedBall_subset_closedBall (by norm_num)
  unfold blockI
  rw [← setIntegral_sdiff measurableSet_closedBall hint hsub,
    ← integral_indicator (measurableSet_closedBall.diff measurableSet_closedBall), sphInt, radB,
    ← integral_polar_mul hd ψ (fun r => if 1 / 2 < r ∧ r ≤ 1 then r ^ (-(d : ℝ)) else 0)]
  congr 1; funext x
  by_cases hx : x ∈ closedBall (0 : Freq d) 1 \ closedBall 0 (1 / 2)
  · rw [Set.indicator_of_mem hx]
    simp only [Set.mem_sdiff, mem_closedBall_zero_iff, not_le] at hx
    rw [ite_eq_left ⟨hx.2, hx.1⟩]
    simp only [h, phiT, homExt, neg_zero, Real.rpow_zero, one_mul]
    rw [max_eq_left (by linarith [hx.2]), mul_comm]
  · rw [Set.indicator_of_notMem hx]
    simp only [Set.mem_sdiff, mem_closedBall_zero_iff, not_le, not_and, not_lt] at hx
    rw [ite_eq_right (fun h' => by linarith [hx h'.2, h'.1]), mul_zero]

lemma sphInt_one (hd : 0 < d) : sphInt (fun _ : Freq d => (1 : ℝ)) = d * volume.real (ball (0 : Freq d) 1) := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  rw [sphInt, integral_const, smul_eq_mul, mul_one, Measure.toSphere_real_apply_univ, finrank_euclideanSpace_fin]

/-- **`∫_{1/2}^1 r^{-1} dr = log 2`**, from the isotropic lattice count (uniqueness of limits). -/
lemma radB_eq (hd : 0 < d) : radB d = Real.log 2 := by
  have hL : (0 : ℝ) < 2 * π := by positivity
  have h1 := tendsto_wsum_fullSet_div_log hd hL one_pos (ψ := fun _ : Freq d => (1 : ℝ)) continuousOn_const
  have h2 := tendsto_sum_fullSet_inv_dim_div_log (d := d) hd hL one_pos
  have e : ∀ R, wsum (fun _ : Freq d => (1 : ℝ)) (2 * π) (fullSet d (2 * π) 1 R) / Real.log R =
      (∑ m ∈ fullSet d (2 * π) 1 R, ‖freqPt (2 * π) m‖ ^ (-(d : ℝ))) / Real.log R := by
    intro R; simp [wsum, homExt]
  simp_rw [e] at h1
  have hu := tendsto_nhds_unique h1 h2
  rw [blockI_polar hd continuousOn_const, sphInt_one hd] at hu
  have hV := volBall_pos d
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hpi : 2 * π / (2 * π) = 1 := div_self hL.ne'
  rw [hpi, one_pow, one_mul, one_mul] at hu
  field_simp at hu
  nlinarith [mul_pos hd' hV]

/-- **Log-scale Riemann sums, polar constant**: `(∑_{K₀ ≤ |k| ≤ R} |k|^{-d}ψ(k/|k|)) / log R → (L/2π)^d ∫_{S^{d-1}}ψ dσ`. -/
theorem tendsto_wsum_fullSet_div_log_polar (hd : 0 < d) {L K₀ : ℝ} (hL : 0 < L) (hK : 0 < K₀) {ψ : Freq d → ℝ}
    (hψ : ContinuousOn ψ (sphere 0 1)) :
    Tendsto (fun R => wsum ψ L (fullSet d L K₀ R) / Real.log R) atTop (𝓝 ((L / (2 * π)) ^ d * sphInt ψ)) := by
  have h := tendsto_wsum_fullSet_div_log hd hL hK hψ
  rw [blockI_polar hd hψ, radB_eq hd] at h
  convert h using 2
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  rw [div_pow, div_pow]
  field_simp

/-- The half lattice `𝒦 = freqSet`, `ψ` even: the limit is `½(L/2π)^d ∫_{S^{d-1}}ψ dσ`. -/
theorem tendsto_wsum_freqSet_div_log_polar (hd : 0 < d) {L K₀ : ℝ} (hL : 0 < L) (hK : 0 < K₀) {ψ : Freq d → ℝ}
    (hψ : ContinuousOn ψ (sphere 0 1)) (hev : ∀ y, ψ (-y) = ψ y) :
    Tendsto (fun R => wsum ψ L (freqSet d L K₀ R) / Real.log R) atTop
      (𝓝 ((L / (2 * π)) ^ d * sphInt ψ / 2)) := by
  refine ((tendsto_wsum_fullSet_div_log_polar hd hL hK hψ).div_const 2).congr fun R => ?_
  unfold wsum
  rw [sum_freqSet_half hL hK (fun m => by
    rw [freqPt_neg, norm_neg]; simp only [homExt, norm_neg, smul_neg, hev])]
  ring

lemma abs_sq_sub_sq_le {a p c η : ℝ} (hp : 0 ≤ p) (h : |a - p * c| ≤ |η| * p) :
    |a ^ 2 - (p * c) ^ 2| ≤ |η| * (|η| + 2 * |c|) * p ^ 2 := by
  have e : a ^ 2 - (p * c) ^ 2 = (a - p * c) * ((a - p * c) + 2 * (p * c)) := by ring
  rw [e, abs_mul]
  have h2 : |(a - p * c) + 2 * (p * c)| ≤ |η| * p + 2 * (p * |c|) := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg hp, abs_two]; linarith
  calc |a - p * c| * |(a - p * c) + 2 * (p * c)| ≤ (|η| * p) * (|η| * p + 2 * (p * |c|)) :=
        mul_le_mul h h2 (abs_nonneg _) (by positivity)
    _ = _ := by ring

namespace ContGramSetup

variable {L K₀ : ℝ} {R : ℕ → ℝ} {e : Fin (J + 1) → Freq d → ℝ} {γ : Fin (J + 1) → ℝ}
  {a : (Fin d → ℤ) → Fin (J + 1) → ℝ} (H : ContGramSetup L K₀ R e γ a)
include H

/-- **`D_{N,jj}`, boundary `γ_j = d/2`, any direction function**: `D_{N,jj}/log R → ½(L/2π)^d‖ẽ_j‖²_σ`. -/
theorem diag_boundary_tendsto_polar {j : Fin (J + 1)} (hj : γ j = d / 2) :
    Tendsto (fun N => gramDiag (freqSet d L K₀ (R N)) a j / Real.log (R N)) atTop
      (𝓝 ((L / (2 * π)) ^ d * sphInt (fun y => dirC e j y * dirC e j y) / 2)) := by
  obtain ⟨η, hη, hX⟩ := H.expansion
  obtain ⟨C, hC0, hC⟩ := H.exists_dirC_bound
  set ψ : Freq d → ℝ := fun y => dirC e j y * dirC e j y
  have hψc : ContinuousOn ψ (sphere 0 1) := by
    have h : ContinuousOn (dirC e j) (sphere (0 : Freq d) 1) :=
      (H.continuousOn_dirC j).mono fun y (hy : y ∈ sphere (0 : Freq d) 1) => by
        have : ‖y‖ = 1 := by simpa using hy
        show y ≠ 0; intro h0; rw [h0, norm_zero] at this; exact zero_ne_one this
    exact h.mul h
  have hψe : ∀ y, ψ (-y) = ψ y := fun y => by simp only [ψ, dirC_neg H.e_even]
  have hlogR : Tendsto (fun N => Real.log (R N)) atTop atTop := Real.tendsto_log_atTop.comp H.R_tendsto
  have hmain := (tendsto_wsum_freqSet_div_log_polar H.d_pos H.L_pos H.K0_pos hψc hψe).comp H.R_tendsto
  have hiso := (tendsto_sum_freqSet_inv_dim_div_log H.d_pos H.L_pos H.K0_pos).comp H.R_tendsto
  set w : (Fin d → ℤ) → ℝ := fun k => ‖freqPt L k‖ ^ (-(d : ℝ))
  set η' : (Fin d → ℤ) → ℝ := fun k => |η k| * (|η k| + 2 * C)
  have hη' : Tendsto η' cofinite (𝓝 0) := by
    have := hη.abs.mul (hη.abs.add (tendsto_const_nhds (x := 2 * C)))
    simpa [η'] using this
  have herr := tendsto_sum_abs_mul_div_of_cofinite hη' (w := w) (fun k => Real.rpow_nonneg (norm_nonneg _) _)
    (S := fun N => freqSet d L K₀ (R N)) hlogR hiso
  have hdiff : Tendsto (fun N => (gramDiag (freqSet d L K₀ (R N)) a j - wsum ψ L (freqSet d L K₀ (R N))) /
      Real.log (R N)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ herr
    filter_upwards [hlogR.eventually_gt_atTop 0] with N hl
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hl]
    refine div_le_div_of_nonneg_right ?_ hl.le
    rw [gramDiag, wsum, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk => ?_)
    have hk : K₀ ≤ ‖freqPt L k‖ := ((mem_freqSet H.L_pos).1 hk).2.1
    have hx : 0 < ‖freqPt L k‖ := lt_of_lt_of_le H.K0_pos hk
    have h1 := hX k hk j
    have h2 := abs_sq_sub_sq_le (Real.rpow_nonneg hx.le _) h1
    have hp : (‖freqPt L k‖ ^ (-γ j)) ^ 2 = w k := by
      simp only [w]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le, hj]; norm_num
    have hhom : homExt ψ (freqPt L k) = dirC e j (freqPt L k) * dirC e j (freqPt L k) := by
      simp only [homExt, ψ, dirC_smul e j (inv_pos.2 hx)]
    have hc := hC j _ (norm_pos_iff.1 hx)
    rw [hhom, show ‖freqPt L k‖ ^ (-(d : ℝ)) * (dirC e j (freqPt L k) * dirC e j (freqPt L k)) =
      (‖freqPt L k‖ ^ (-γ j) * dirC e j (freqPt L k)) ^ 2 by rw [mul_pow, hp]; ring]
    refine h2.trans ?_
    rw [hp]
    simp only [η']
    rw [abs_of_nonneg (by positivity : 0 ≤ |η k| * (|η k| + 2 * C))]
    have := Real.rpow_nonneg hx.le (-(d : ℝ))
    have := abs_nonneg (η k)
    gcongr
  have h := hdiff.add hmain
  rw [zero_add] at h
  refine h.congr' ?_
  filter_upwards [hlogR.eventually_gt_atTop 0] with N hl
  simp only [Function.comp_apply]
  ring

end ContGramSetup

end Microergodic

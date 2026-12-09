import Mathlib
import GaussianLean.Fourier.SlowDecayTransforms
import GaussianLean.Fourier.HomogeneousDerivativeBounds

/-!
# Generalized Cauchy, derivatives IV: the expansion (B1) with `k ≤ 2` derivatives
(paper: proof of Proposition `prop:gc`, part (B), symbol form used by `ass:B`)

`gce_expansion_deriv`: for `K(x) = (1+(|x|/a)^δ)^{-β_c/δ}` (`β_c > d`), every `N` and `k ≤ 2`,
`‖D^k[(2π)^{-d} K̂(w) - ∑_{j ≤ N} a^{-jδ} binom(-β_c/δ,j) c_{d,jδ}|w|^{-d-jδ}]‖ ≤ C|w|^{-d-(N+1)δ-k}` on `|w| ≥ 1`,
and the bracket is `C²` there. Same decomposition as `gce_expansion`: power terms (`lem_power`, `k ≤ 2`), the near
remainder (`near_paperFT_deriv_bound`), the far part (`far_paperFT_deriv_bound`, valid for every `β_c > d`).
-/

open Real Set Finset Metric MeasureTheory Filter
open scoped FourierTransform ContDiff

noncomputable section

set_option linter.unusedSectionVars false

namespace GaussianLean

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

lemma exists_uniform_le_two {P : ℕ → ℝ → Prop} (hP : ∀ k C C', C ≤ C' → P k C → P k C')
    (h : ∀ k ≤ 2, ∃ C, P k C) : ∃ C, ∀ k ≤ 2, P k C := by
  choose C hC using h
  have a0 := abs_nonneg (C 0 (by norm_num)); have a1 := abs_nonneg (C 1 (by norm_num))
  have a2 := abs_nonneg (C 2 le_rfl)
  have b0 := le_abs_self (C 0 (by norm_num)); have b1 := le_abs_self (C 1 (by norm_num))
  have b2 := le_abs_self (C 2 le_rfl)
  refine ⟨|C 0 (by norm_num)| + |C 1 (by norm_num)| + |C 2 le_rfl|, fun k hk => ?_⟩
  interval_cases k
  · exact hP _ _ _ (by linarith) (hC _ _)
  · exact hP _ _ _ (by linarith) (hC _ _)
  · exact hP _ _ _ (by linarith) (hC _ _)

lemma norm_iter_const_mul {f : V → ℂ} {x : V} {k : ℕ} (hf : ContDiffAt ℝ k f x) (c : ℂ) :
    ‖iteratedFDeriv ℝ k (fun w => c * f w) x‖ = ‖c‖ * ‖iteratedFDeriv ℝ k f x‖ := by
  have e := iteratedFDeriv_const_smul_apply' (a := c) hf
  simp only [smul_eq_mul] at e
  rw [e, norm_smul]

/-- The power-term error `(2π)^{-d} \widehat{ζ|·|^s} - c_{d,s}|·|^{-d-s}`. -/
def gceT (r s : ℝ) (w : V) : ℂ := (((2 * π) ^ (-dimR V) : ℝ) : ℂ) * powFT (gceCut r) s w -
  (cPow (dimR V) s : ℂ) * ((‖w‖ ^ (-(dimR V + s)) : ℝ) : ℂ)

lemma contDiffAt_gceT [Nontrivial V] {r s : ℝ} (hr : 0 < r) (hs : 0 ≤ s) {w : V} (hw : w ≠ 0) :
    ContDiffAt ℝ 2 (gceT (V := V) r s) w := by
  have h1 : ContDiffAt ℝ 2 (fun w : V => ((‖w‖ ^ (-(dimR V + s)) : ℝ) : ℂ)) w :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp w
      ((contDiffAt_norm ℝ hw).rpow_const_of_ne (norm_ne_zero_iff.2 hw))
  have hd0 : (0 : ℝ) < dimR V := by simp only [dimR]; exact_mod_cast Module.finrank_pos
  exact (contDiffAt_const.mul ((contDiff_powFT (gceCut_isCutoff hr) (by linarith)).of_le
    (by simp)).contDiffAt).sub (contDiffAt_const.mul h1)

lemma gceT_bound [Nontrivial V] {r s : ℝ} (hr : 0 < r) (hs : 0 ≤ s) (M : ℝ) :
    ∃ C, ∀ k ≤ 2, ∀ w : V, 1 ≤ ‖w‖ → ‖iteratedFDeriv ℝ k (gceT r s) w‖ ≤ C * ‖w‖ ^ (-M) := by
  have hζ := gceCut_isCutoff (V := V) hr
  have hd0 : (0 : ℝ) < dimR V := by simp only [dimR]; exact_mod_cast Module.finrank_pos
  by_cases hk : ∀ k : ℕ, s ≠ 2 * k
  · exact lem_power hζ (by linarith) hk M
  · push Not at hk
    obtain ⟨m, rfl⟩ := hk
    have hF := contDiff_powFT hζ (s := 2 * m) (by linarith)
    have he : gceT (V := V) r (2 * m) = fun w => (((2 * π) ^ (-dimR V) : ℝ) : ℂ) * powFT (gceCut r) (2 * m) w := by
      funext w; simp [gceT, cPow_even]
    rw [he]
    refine exists_uniform_le_two (P := fun k C => ∀ w : V, 1 ≤ ‖w‖ → ‖iteratedFDeriv ℝ k
      (fun w => (((2 * π) ^ (-dimR V) : ℝ) : ℂ) * powFT (gceCut r) (2 * m) w) w‖ ≤ C * ‖w‖ ^ (-M))
      (fun k C C' hC h w hw => (h w hw).trans (mul_le_mul_of_nonneg_right hC (by positivity))) ?_
    intro k hk
    obtain ⟨C, hC0, hC⟩ := (lem_power_even hζ m k).nonneg_const (max M 0)
    refine ⟨‖(((2 * π) ^ (-dimR V) : ℝ) : ℂ)‖ * C, fun w hw => ?_⟩
    have hw0 : 0 < ‖w‖ := by linarith
    rw [norm_iter_const_mul ((hF.of_le (by simp)).contDiffAt), mul_assoc]
    refine mul_le_mul_of_nonneg_left ((hC w).trans (mul_le_mul_of_nonneg_left ?_ hC0)) (norm_nonneg _)
    calc (1 + ‖w‖) ^ (-max M 0) ≤ ‖w‖ ^ (-max M 0) :=
          rpow_le_rpow_of_nonpos hw0 (by linarith) (by simp)
      _ ≤ ‖w‖ ^ (-M) := rpow_le_rpow_of_exponent_le hw (by simp)

/-- All derivatives of the far part decay like `(1+|x|)^{-bδ-n}`. -/
lemma gcePhi_deriv_bound' {a δ b r : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hb : 0 ≤ b) (hr : 0 < r)
    (hr1 : r < 1) (n : ℕ) :
    ∃ C, ∀ x : V, ‖iteratedFDeriv ℝ n (gcePhi a δ b r) x‖ ≤ C * (1 + ‖x‖) ^ (-(b * δ + n)) := by
  obtain ⟨C1, hC10, hC1⟩ := symbBd_gcK_far (V := V) n (b := b) ha hδ
  have hcont : Continuous (iteratedFDeriv ℝ n (gcePhi (V := V) a δ b r)) :=
    (contDiff_gcePhi ha hδ hr).continuous_iteratedFDeriv (by exact_mod_cast le_top)
  obtain ⟨C2, hC2⟩ := (isCompact_closedBall (0 : V) 1).exists_bound_of_continuousOn hcont.continuousOn
  set e := b * δ + n
  have he : 0 ≤ e := by positivity
  refine ⟨max C1 C2 * 2 ^ e, fun x => ?_⟩
  have h1x : 0 < 1 + ‖x‖ := by positivity
  rcases le_or_gt ‖x‖ 1 with hx | hx
  · have := hC2 x (by simpa using hx)
    refine this.trans ?_
    have h2 : 1 ≤ 2 ^ e * (1 + ‖x‖) ^ (-e) := by
      have : (1 + ‖x‖) ^ (-e) ≥ 2 ^ (-e) := rpow_le_rpow_of_nonpos h1x (by linarith)
        (by linarith)
      calc (1 : ℝ) = 2 ^ e * 2 ^ (-e) := by rw [← rpow_add (by norm_num)]; simp
        _ ≤ _ := mul_le_mul_of_nonneg_left this (by positivity)
    have hC2' : 0 ≤ C2 := (norm_nonneg _).trans this
    calc C2 ≤ C2 * (2 ^ e * (1 + ‖x‖) ^ (-e)) := le_mul_of_one_le_right hC2' h2
      _ ≤ max C1 C2 * (2 ^ e * (1 + ‖x‖) ^ (-e)) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
      _ = _ := by ring
  · have hx0 : 0 < ‖x‖ := by linarith
    have hev : gcePhi (V := V) a δ b r =ᶠ[nhds x] fun x => (1 + (‖x‖ / a) ^ δ) ^ (-b) := by
      filter_upwards [isOpen_lt continuous_const continuous_norm |>.mem_nhds (show r < ‖x‖ by linarith)]
        with y hy
      simp [gcePhi, gceCut_zero hr (le_of_lt hy)]
    rw [(hev.iteratedFDeriv ℝ n).eq_of_nhds]
    refine (hC1 n le_rfl x hx.le).trans ?_
    have h4 : ‖x‖ ^ (-e) ≤ 2 ^ e * (1 + ‖x‖) ^ (-e) := by
      have : (1 + ‖x‖) ^ (-e) ≥ (2 * ‖x‖) ^ (-e) := rpow_le_rpow_of_nonpos h1x (by linarith)
        (by linarith)
      rw [mul_rpow (by norm_num) hx0.le, rpow_neg (by norm_num : (0:ℝ) ≤ 2)] at this
      calc ‖x‖ ^ (-e) = 2 ^ e * ((2 ^ e)⁻¹ * ‖x‖ ^ (-e)) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left this (by positivity)
    have h3 : ‖x‖ ^ (-(b * δ) - n) = ‖x‖ ^ (-e) := by congr 1; simp only [e]; ring
    rw [h3]
    calc C1 * ‖x‖ ^ (-e) ≤ C1 * (2 ^ e * (1 + ‖x‖) ^ (-e)) := mul_le_mul_of_nonneg_left h4 hC10
      _ ≤ max C1 C2 * (2 ^ e * (1 + ‖x‖) ^ (-e)) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      _ = _ := by ring

lemma farHyp_gcePhi {a δ βc r : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hβ : dimR V < βc) (hr : 0 < r)
    (hr1 : r < 1) : FarHyp (fun x : V => ((gcePhi a δ (βc / δ) r x : ℝ) : ℂ)) βc := by
  have hbδ : βc / δ * δ = βc := div_mul_cancel₀ _ hδ.ne'
  have hb : 0 ≤ βc / δ := div_nonneg (by have : (0 : ℝ) ≤ dimR V := Nat.cast_nonneg _; linarith) hδ.le
  have hnorm : ∀ (i : ℕ) x, ‖iteratedFDeriv ℝ i (fun x : V => ((gcePhi a δ (βc / δ) r x : ℝ) : ℂ)) x‖ =
      ‖iteratedFDeriv ℝ i (gcePhi a δ (βc / δ) r) x‖ :=
    fun i x => LinearIsometry.norm_iteratedFDeriv_comp_left (n := i) Complex.ofRealLI
      ((contDiff_gcePhi ha hδ hr).contDiffAt.of_le (by exact_mod_cast le_top)) le_rfl
  have hx1 : ∀ x : V, 1 ≤ 1 + ‖x‖ := fun x => by linarith [norm_nonneg x]
  refine ⟨Complex.ofRealCLM.contDiff.comp (contDiff_gcePhi ha hδ hr), hβ, fun n => ?_, fun n => ?_⟩
  · obtain ⟨C, hC⟩ := gcePhi_deriv_bound' (V := V) ha hδ hb hr hr1 n
    have hC0 : 0 ≤ C := by
      have := (norm_nonneg _).trans (hC 0); simp at this; exact this
    refine ⟨C, fun x => ?_⟩
    rw [hnorm]; refine (hC x).trans (mul_le_mul_of_nonneg_left ?_ hC0)
    rw [hbδ]; exact rpow_le_rpow_of_exponent_le (hx1 x) (by simp)
  · obtain ⟨C, hC⟩ := gcePhi_deriv_bound' (V := V) ha hδ hb hr hr1 (n + 2)
    have hC0 : 0 ≤ C := by
      have := (norm_nonneg _).trans (hC 0); simp at this; exact this
    refine ⟨C, fun x => ?_⟩
    rw [hnorm]; refine (hC x).trans (mul_le_mul_of_nonneg_left ?_ hC0)
    rw [hbδ]; exact rpow_le_rpow_of_exponent_le (hx1 x) (by push_cast; linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)])

/-- The (B1) bracket: `(2π)^{-d} K̂(w) - ∑_{j ≤ N} a^{-jδ} binom(-β_c/δ,j) c_{d,jδ}|w|^{-d-jδ}`. -/
def gceG (a δ βc : ℝ) (N : ℕ) (w : V) : ℂ :=
  (((2 * π) ^ (-dimR V) : ℝ) : ℂ) * paperFT (fun x => (((1 + (‖x‖ / a) ^ δ) ^ (-(βc / δ)) : ℝ) : ℂ)) w -
    ∑ j ∈ range (N + 1), ((a ^ (-(j * δ)) * Ring.choose (-(βc / δ)) j * cPow (dimR V) (j * δ) *
      ‖w‖ ^ (-(dimR V + j * δ)) : ℝ) : ℂ)

/-- **(B1) with `k ≤ 2` derivatives for the generalized Cauchy covariance** (`σ² = 1`), every `β_c > d`. -/
theorem gce_expansion_deriv (hd : 0 < Module.finrank ℝ V) {a δ βc : ℝ} (ha : 0 < a) (hδ : 0 < δ)
    (hβ : dimR V < βc) (N : ℕ) :
    (∀ w : V, 1 ≤ ‖w‖ → ContDiffAt ℝ 2 (gceG a δ βc N) w) ∧
    ∃ C, ∀ k ≤ 2, ∀ w : V, 1 ≤ ‖w‖ →
      ‖iteratedFDeriv ℝ k (gceG a δ βc N) w‖ ≤ C * ‖w‖ ^ (-(dimR V + (N + 1) * δ) - k) := by
  have : Nontrivial V := Module.nontrivial_of_finrank_pos hd
  have hd0 : (0 : ℝ) < dimR V := by simp only [dimR]; exact_mod_cast hd
  set r := min a (1 / 2) with hrdef
  have hr : 0 < r := lt_min ha (by norm_num)
  have hr1 : r < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hζ : IsCutoff (gceCut (V := V) r) := gceCut_isCutoff hr
  set κ : ℂ := (((2 * π) ^ (-dimR V) : ℝ) : ℂ)
  set c : ℕ → ℝ := fun j => a ^ (-(j * δ)) * Ring.choose (-(βc / δ)) j
  set ρC : V → ℂ := fun x => ((gceRho (-(βc / δ)) N a δ r x : ℝ) : ℂ)
  set φC : V → ℂ := fun x => ((gcePhi a δ (βc / δ) r x : ℝ) : ℂ)
  have hbδ : βc / δ * δ = βc := div_mul_cancel₀ _ hδ.ne'
  -- the decomposition (as in `gce_expansion`)
  have hreal : ∀ x : V, (1 + (‖x‖ / a) ^ δ) ^ (-(βc / δ)) =
      ∑ j ∈ range (N + 1), c j * (gceCut r x * ‖x‖ ^ (j * δ)) + gceRho (-(βc / δ)) N a δ r x +
        gcePhi a δ (βc / δ) r x := by
    intro x
    have h1 := one_add_rpow_eq_gce (-(βc / δ)) N ((‖x‖ / a) ^ δ)
    have h2 : ∀ j : ℕ, ((‖x‖ / a) ^ δ) ^ j = a ^ (-(j * δ)) * ‖x‖ ^ (j * δ) := fun j => by
      rw [div_rpow_eq ha _ (norm_nonneg x), mul_pow, ← rpow_natCast (a ^ (-δ)), ← rpow_natCast (‖x‖ ^ δ),
        ← rpow_mul ha.le, ← rpow_mul (norm_nonneg x)]; ring_nf
    simp_rw [h2] at h1
    have hs : ∑ j ∈ range (N + 1), c j * (gceCut r x * ‖x‖ ^ (j * δ)) = gceCut r x *
        ∑ j ∈ range (N + 1), Ring.choose (-(βc / δ)) j * (a ^ (-(j * δ)) * ‖x‖ ^ (j * δ)) := by
      rw [mul_sum]; exact sum_congr rfl fun j _ => by simp only [c]; ring
    rw [hs, gceRho, gcePhi]
    linear_combination (gceCut r x) * h1
  have hdec : (fun x : V => (((1 + (‖x‖ / a) ^ δ) ^ (-(βc / δ)) : ℝ) : ℂ)) = fun x =>
      (∑ j ∈ range (N + 1), (c j : ℂ) * powMul (gceCut r) (j * δ) x) + ρC x + φC x := by
    funext x
    rw [hreal x]
    simp only [powMul, ρC, φC]
    push_cast
    rfl
  have hpowint : ∀ j ∈ range (N + 1), Integrable (fun x : V => (c j : ℂ) * powMul (gceCut r) (j * δ) x) :=
    fun j _ => by
      have h0 : 0 ≤ (j : ℝ) * δ := by positivity
      exact (hζ.integrable (s := j * δ) (by linarith)).const_mul _
  have hsumint : Integrable (fun x : V => ∑ j ∈ range (N + 1), (c j : ℂ) * powMul (gceCut r) (j * δ) x) :=
    integrable_finsetSum _ hpowint
  have hρint : Integrable ρC := by
    have hc : Continuous (gceRho (V := V) (-(βc / δ)) N a δ r) :=
      (gceCut_contDiff r).continuous.mul (continuous_gceR_comp _ N ha hδ)
    have hs : HasCompactSupport (gceRho (V := V) (-(βc / δ)) N a δ r) := hζ.compact.mul_right
    exact (Complex.continuous_ofReal.comp hc).integrable_of_hasCompactSupport
      (hs.comp_left Complex.ofReal_zero)
  have hF := farHyp_gcePhi (V := V) ha hδ hβ hr hr1
  have hφint : Integrable φC := hF.int0
  have hG : gceG (V := V) a δ βc N = (∑ j ∈ range (N + 1), fun w => (c j : ℂ) * gceT r (j * δ) w) +
      (fun w => κ * paperFT ρC w) + (fun w => κ * paperFT φC w) := by
    funext w
    have hsplit := paperFT_add3 hsumint hρint hφint w
    beta_reduce at hsplit
    simp only [gceG, Pi.add_apply, Finset.sum_apply]
    rw [hdec, hsplit, paperFT_sum' _ (fun j => fun x => (c j : ℂ) * powMul (gceCut r) (j * δ) x) hpowint]
    simp_rw [paperFT_const_mul']
    have e : ∑ j ∈ range (N + 1), (c j : ℂ) * gceT r (j * δ) w =
        κ * ∑ j ∈ range (N + 1), (c j : ℂ) * paperFT (powMul (gceCut r) (j * δ)) w -
        ∑ j ∈ range (N + 1), ((a ^ (-(j * δ)) * Ring.choose (-(βc / δ)) j * cPow (dimR V) (j * δ) *
          ‖w‖ ^ (-(dimR V + j * δ)) : ℝ) : ℂ) := by
      rw [mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun j _ => ?_
      simp only [gceT, powFT, c, κ]
      push_cast; ring
    rw [e]; ring
  -- the near remainder
  set s := ((N : ℝ) + 1) * δ
  have hs0 : 0 < s := by positivity
  obtain ⟨Cρ0, hH⟩ := homogHyp_gceRho (V := V) (-(βc / δ)) N (⌈s + 2 + dimR V⌉₊ + 1) ha hδ hr
    (min_le_left _ _) (min_le_right _ _)
  obtain ⟨hρsm, Kρ, hKρ⟩ := near_paperFT_deriv_bound hd (by simp only [dimR] at hd0; linarith)
    (by have := Nat.le_ceil (s + 2 + dimR V); simp only [dimR] at this ⊢; push_cast; linarith) hH
  -- the far part
  set Mk := dimR V + (N + 1) * δ + 2
  obtain ⟨Cφ, hCφ⟩ := far_paperFT_deriv_bound hF Mk
  -- the power terms
  choose CT hCT using fun j : ℕ => gceT_bound (V := V) hr (s := j * δ) (by positivity) Mk
  have hTc : ∀ j : ℕ, ∀ w : V, 1 ≤ ‖w‖ → ContDiffAt ℝ 2 (fun w => (c j : ℂ) * gceT r (j * δ) w) w :=
    fun j w hw => contDiffAt_const.mul (contDiffAt_gceT hr (by positivity) (by
      intro h; rw [h, norm_zero] at hw; linarith))
  have hρc : ∀ w : V, ContDiffAt ℝ 2 (fun w => κ * paperFT ρC w) w := fun w =>
    contDiffAt_const.mul hρsm.contDiffAt
  have hφc : ∀ w : V, 1 ≤ ‖w‖ → ContDiffAt ℝ 2 (fun w => κ * paperFT φC w) w := fun w hw =>
    contDiffAt_const.mul (far_paperFT_contDiffAt hF hw)
  have hsumc : ∀ w : V, 1 ≤ ‖w‖ → ContDiffAt ℝ 2
      (∑ j ∈ range (N + 1), fun w => (c j : ℂ) * gceT r (j * δ) w) w := fun w hw => by
    rw [show (∑ j ∈ range (N + 1), fun w => (c j : ℂ) * gceT r (j * δ) w) =
      fun w => ∑ j ∈ range (N + 1), (c j : ℂ) * gceT r (j * δ) w from funext fun w => Finset.sum_apply _ _ _]
    exact ContDiffAt.sum fun j _ => hTc j w hw
  refine ⟨fun w hw => by rw [hG]; exact ((hsumc w hw).add (hρc w)).add (hφc w hw), ?_⟩
  refine ⟨∑ j ∈ range (N + 1), |c j| * |CT j| + ‖κ‖ * (|Kρ| + |Cφ|), fun k hk w hw => ?_⟩
  have hk' : (k : ℝ) ≤ 2 := by exact_mod_cast hk
  have hkle : ∀ {f : V → ℂ}, ContDiffAt ℝ 2 f w → ContDiffAt ℝ k f w := fun h =>
    h.of_le (by exact_mod_cast hk)
  set E := -(dimR V + (N + 1) * δ) - k
  have hX : 0 ≤ ‖w‖ ^ E := by positivity
  have hMk : ‖w‖ ^ (-Mk) ≤ ‖w‖ ^ E := rpow_le_rpow_of_exponent_le hw (by simp only [E, Mk]; linarith)
  have hAB : ContDiffAt ℝ 2 ((∑ j ∈ range (N + 1), fun w => (c j : ℂ) * gceT r (j * δ) w) +
      fun w => κ * paperFT ρC w) w := (hsumc w hw).add (hρc w)
  rw [hG, iteratedFDeriv_add_apply (hkle hAB) (hkle (hφc w hw)),
    iteratedFDeriv_add_apply (hkle (hsumc w hw)) (hkle (hρc w)),
    iteratedFDeriv_sum_apply fun j _ => hkle (hTc j w hw)]
  refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
  have h1 : ‖∑ j ∈ range (N + 1), iteratedFDeriv ℝ k (fun w => (c j : ℂ) * gceT r (j * δ) w) w‖ ≤
      (∑ j ∈ range (N + 1), |c j| * |CT j|) * ‖w‖ ^ E := by
    refine (norm_sum_le _ _).trans ?_
    rw [sum_mul]
    refine sum_le_sum fun j _ => ?_
    rw [norm_iter_const_mul (hkle (contDiffAt_gceT hr (by positivity) (by
      intro h; rw [h, norm_zero] at hw; linarith))), Complex.norm_real, Real.norm_eq_abs, mul_assoc]
    refine mul_le_mul_of_nonneg_left ((hCT j k hk w hw).trans ?_) (abs_nonneg _)
    exact mul_le_mul (le_abs_self _) hMk (by positivity) (abs_nonneg _)
  have h2 : ‖iteratedFDeriv ℝ k (fun w => κ * paperFT ρC w) w‖ ≤ ‖κ‖ * (|Kρ| * ‖w‖ ^ E) := by
    rw [norm_iter_const_mul (hkle hρsm.contDiffAt)]
    refine mul_le_mul_of_nonneg_left ((hKρ k hk w hw).trans (le_of_eq_of_le ?_
      (mul_le_mul_of_nonneg_right (le_abs_self _) hX))) (norm_nonneg _)
    congr 2; simp only [E, dimR]; ring
  have h3 : ‖iteratedFDeriv ℝ k (fun w => κ * paperFT φC w) w‖ ≤ ‖κ‖ * (|Cφ| * ‖w‖ ^ E) := by
    rw [norm_iter_const_mul (hkle (far_paperFT_contDiffAt hF hw))]
    refine mul_le_mul_of_nonneg_left ((hCφ k hk w hw).trans ?_) (norm_nonneg _)
    exact mul_le_mul (le_abs_self _) hMk (by positivity) (abs_nonneg _)
  calc _ ≤ (∑ j ∈ range (N + 1), |c j| * |CT j|) * ‖w‖ ^ E + ‖κ‖ * (|Kρ| * ‖w‖ ^ E) +
        ‖κ‖ * (|Cφ| * ‖w‖ ^ E) := add_le_add (add_le_add h1 h2) h3
    _ = _ := by ring

end GaussianLean

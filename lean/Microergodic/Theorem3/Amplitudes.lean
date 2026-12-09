import Mathlib
import Microergodic.Theorem3.GradientBound

/-!
# Theorem `thm:clt`: the amplitudes `ĉ = Tᵀμ̂_N` have the same limit
(paper: Theorem `thm:clt`, last sentence, and the remark after it: "`D_N^{1/2}TᵀD_N^{-1/2} → I`, because
its off-diagonal entries are `T_{ij}(D_{N,jj}/D_{N,ii})^{1/2}` with `i < j`, and these tend to `0`")

* `ContModelPaper.diag_upper`: `D_{N,jj} ≤ C·rate_j(R_N)` ((C1) and the lattice count);
* `ContModelPaper.diag_ratio`: `D_{N,ii}/D_{N,jj} → 0` for `γ_j < γ_i`;
* `ContModelPaper.conj_tendsto`: `D_N^{1/2}TᵀD_N^{-1/2} → I` for `T` unit upper triangular;
* `thm_clt_amplitudes`: `D_N^{1/2}(Tᵀμ̂_N - Tᵀμ) ⇒ N(0, μ₀²κ_χG⁻¹)`.
-/

open MeasureTheory ProbabilityTheory Filter Matrix GaussianLean
open scoped Real Topology

namespace Microergodic

set_option linter.unusedSectionVars false

variable {d J : ℕ}

/-- `rate_i(R)/rate_j(R) → 0` for `γ_j < γ_i ≤ d/2`. -/
lemma envRate_ratio_tendsto {γi γj : ℝ} (hlt : γj < γi) (hi : γi ≤ d / 2) {R : ℕ → ℝ}
    (hR : Tendsto R atTop atTop) :
    Tendsto (fun N => envRate d γi (R N) / envRate d γj (R N)) atTop (𝓝 0) := by
  have hj : 2 * γj < d := by linarith
  by_cases h : 2 * γi < d
  · have e : ∀ᶠ N in atTop, envRate d γi (R N) / envRate d γj (R N) = (R N) ^ (-(2 * (γi - γj))) := by
      filter_upwards [hR.eventually_gt_atTop 0] with N hN
      simp only [envRate, h, hj, ite_true]
      rw [← Real.rpow_sub hN]; congr 1; ring
    refine Tendsto.congr' (EventuallyEq.symm e) ?_
    exact (tendsto_rpow_neg_atTop (by linarith)).comp hR
  · have e : ∀ᶠ N in atTop, envRate d γi (R N) / envRate d γj (R N) =
        Real.log (R N) / (R N) ^ ((d : ℝ) - 2 * γj) := by
      filter_upwards with N
      simp only [envRate, h, hj, ite_true, ite_false]
    refine Tendsto.congr' (EventuallyEq.symm e) ?_
    exact (isLittleO_log_rpow_atTop (by linarith)).tendsto_div_nhds_zero.comp hR

namespace ContModelPaper

variable {D : ContDesign d J} {f : Freq d → ℝ} {μ : Fin (J + 1) → ℝ} {e : Fin (J + 1) → Freq d → ℝ}
  {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR : ℝ} (M : ContModelPaper D f μ e β γ γR)
include M

/-- `D_{N,jj} ≤ C·rate_j(R_N)`. -/
lemma diag_upper (S : ContSmoothingFacts D f μ e γ γR) (j : Fin (J + 1)) :
    ∃ C, ∀ᶠ N in atTop, gramDiag (D.K N) D.a j ≤ C * envRate d (γ j) (D.R N) := by
  obtain ⟨C1, hC1⟩ := M.C1_K S
  obtain ⟨C, hC0, hC⟩ := sum_rpow_freqSet_le M.d_pos M.L_pos M.K0_pos (M.gamma_nonneg j)
    (by linarith [M.gamma_le j])
  refine ⟨C1 ^ 2 * C, ?_⟩
  filter_upwards [M.R_tendsto.eventually_ge_atTop D.K₀, M.R_tendsto.eventually_ge_atTop (Real.exp 1)]
    with N h1 h2
  calc gramDiag (D.K N) D.a j = ∑ k ∈ D.K N, D.a k j ^ 2 := rfl
    _ ≤ ∑ k ∈ D.K N, C1 ^ 2 * ‖freqPt D.L k‖ ^ (-(2 * γ j)) := by
        refine Finset.sum_le_sum fun k hk => ?_
        have h := hC1 N k hk j
        have h' : D.a k j ^ 2 ≤ (C1 * ‖freqPt D.L k‖ ^ (-γ j)) ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h 2
        exact h'.trans (le_of_eq (sq_mul_rpow_neg (norm_nonneg _)))
    _ = C1 ^ 2 * ∑ k ∈ D.K N, ‖freqPt D.L k‖ ^ (-(2 * γ j)) := by rw [Finset.mul_sum]
    _ ≤ C1 ^ 2 * (C * envRate d (γ j) (D.R N)) := mul_le_mul_of_nonneg_left (hC _ h1 h2) (sq_nonneg _)
    _ = _ := by ring
/-- `D_{N,ii}/D_{N,jj} → 0` for `γ_j < γ_i`. -/
lemma diag_ratio (S : ContSmoothingFacts D f μ e γ γR) {i j : Fin (J + 1)} (hij : γ j < γ i) :
    Tendsto (fun N => gramDiag (D.K N) D.a i / gramDiag (D.K N) D.a j) atTop (𝓝 0) := by
  have G := M.gramSetup S
  obtain ⟨C, hC⟩ := M.diag_upper S i
  obtain ⟨c, hc, hlow⟩ := G.diag_envRate j
  have hlim := (envRate_ratio_tendsto hij (M.gamma_le i) M.R_tendsto).const_mul (|C| / c)
  rw [mul_zero] at hlim
  refine squeeze_zero' ?_ ?_ hlim
  · filter_upwards with N
    exact div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  filter_upwards [hC, hlow, M.R_tendsto.eventually_gt_atTop 1] with N h1 h2 hR1
  have hrj : 0 < envRate d (γ j) (D.R N) := by
    unfold envRate; split_ifs
    · exact Real.rpow_pos_of_pos (by linarith) _
    · exact Real.log_pos hR1
  have hri : 0 ≤ envRate d (γ i) (D.R N) := by
    unfold envRate; split_ifs
    · exact Real.rpow_nonneg (by linarith) _
    · exact (Real.log_pos hR1).le
  have hDj : 0 < gramDiag (D.K N) D.a j := lt_of_lt_of_le (mul_pos hc hrj) h2
  rw [div_le_iff₀ hDj]
  calc gramDiag (D.K N) D.a i ≤ C * envRate d (γ i) (D.R N) := h1
    _ ≤ |C| * envRate d (γ i) (D.R N) := mul_le_mul_of_nonneg_right (le_abs_self _) hri
    _ = |C| / c * (envRate d (γ i) (D.R N) / envRate d (γ j) (D.R N)) * (c * envRate d (γ j) (D.R N)) := by
        field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)
/-- `D_N^{1/2} Tᵀ D_N^{-1/2} → I` for `T` unit upper triangular (`T_{jj} = 1`, `T_{ji} = 0` for `i < j`). -/
theorem conj_tendsto (S : ContSmoothingFacts D f μ e γ γR) {T : Matrix (Fin (J + 1)) (Fin (J + 1)) ℝ}
    (hT1 : ∀ j, T j j = 1) (hT0 : ∀ i j, i < j → T j i = 0) :
    Tendsto (fun N => sqrtD (D.K N) D.a * Tᵀ * invSqrtD (D.K N) D.a) atTop (𝓝 1) := by
  have G := M.gramSetup S
  refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_
  have hentry : ∀ N, (sqrtD (D.K N) D.a * Tᵀ * invSqrtD (D.K N) D.a) i j =
      √(gramDiag (D.K N) D.a i) * T j i * (√(gramDiag (D.K N) D.a j))⁻¹ := by
    intro N
    simp [sqrtD, invSqrtD, Matrix.mul_diagonal, Matrix.diagonal_mul]
  simp_rw [hentry]
  rcases lt_trichotomy i j with h | h | h
  · simp only [hT0 i j h, mul_zero, zero_mul, Matrix.one_apply_ne (ne_of_lt h)]
    exact tendsto_const_nhds
  · subst h
    rw [Matrix.one_apply_eq, hT1]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [(G.diag_tendsto i).eventually_gt_atTop 0] with N hN
    have : 0 < √(gramDiag (D.K N) D.a i) := Real.sqrt_pos.2 hN
    field_simp
  · rw [Matrix.one_apply_ne (ne_of_gt h)]
    have hγ : γ j < γ i := M.gamma_mono h
    have hr := ((M.diag_ratio S hγ).sqrt).const_mul (T j i)
    rw [Real.sqrt_zero, mul_zero] at hr
    refine hr.congr' ?_
    filter_upwards [(G.diag_tendsto j).eventually_gt_atTop 0] with N hN
    have hN' : 0 ≤ gramDiag (D.K N) D.a j := hN.le
    rw [Real.sqrt_div' _ hN', div_eq_mul_inv]
    ring
variable [IsFiniteMeasure (spectralMeasure volume f)]

lemma aemeasurable_est (N : ℕ) :
    AEMeasurable (fun ω => (WithLp.toLp 2 (D.est (spectralMeasure volume f) N ω) : EuclideanSpace ℝ (Fin (J + 1))))
      (gaussianField (spectralMeasure volume f)) := by
  have hc : Continuous fun x : EuclideanSpace ℝ (Fin (nK (D.K N))) =>
      (WithLp.toLp 2 (lsPgram (D.K N) (D.w N) D.a D.B0 x.ofLp) : EuclideanSpace ℝ (Fin (J + 1))) :=
    (PiLp.continuous_toLp 2 _).comp ((continuous_lsPgram _ _ _ _).comp (PiLp.continuous_ofLp 2 _))
  refine (hc.measurable.comp_aemeasurable (M.hasLaw_ξ N).aemeasurable).congr
    (Eventually.of_forall fun ω => ?_)
  simp only [Function.comp_apply, ContDesign.est_eq]
end ContModelPaper

/-- **Theorem `thm:clt`, the amplitudes**: for any unit upper triangular `T` (Assumption `ass:C`),
`D_N^{1/2}(Tᵀμ̂_N - Tᵀμ) ⇒ N(0, μ₀²κ_χG⁻¹)` (in the isotropic case `Tᵀμ` is the jet). -/
theorem thm_clt_amplitudes (D : ContDesign d J) (f : Freq d → ℝ) (μ : Fin (J + 1) → ℝ)
    (e : Fin (J + 1) → Freq d → ℝ) (β : ℝ) (γ : Fin (J + 1) → ℝ) (γR : ℝ)
    (M : ContModelPaper D f μ e β γ γR) (H : BasisRegular D β γ)
    {T : Matrix (Fin (J + 1)) (Fin (J + 1)) ℝ} (hT1 : ∀ j, T j j = 1) (hT0 : ∀ i j, i < j → T j i = 0)
    [IsFiniteMeasure (spectralMeasure volume f)]
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Y : Ω' → EuclideanSpace ℝ (Fin (J + 1))}
    (hY : HasLaw Y (multivariateGaussian 0 ((μ 0 ^ 2 * D.kappa) • (contG e γ)⁻¹)) P') :
    TendstoInDistribution
      (fun N ω => Matrix.toEuclideanCLM (𝕜 := ℝ) (sqrtD (D.K N) D.a)
        (WithLp.toLp 2 (Tᵀ *ᵥ D.est (spectralMeasure volume f) N ω) - WithLp.toLp 2 (Tᵀ *ᵥ μ)))
      atTop Y (fun _ => gaussianField (spectralMeasure volume f)) P' := by
  have S := M.smoothingFacts (M.gradFact H)
  obtain ⟨-, hclt⟩ := thm_clt_full D f μ e β γ γR M H hY
  have G := M.gramSetup S
  have h := tendstoInDistribution_conj_matrix (fun N => sqrtD (D.K N) D.a) (fun N => invSqrtD (D.K N) D.a)
    Tᵀ 1 hclt (by
      filter_upwards [eventually_all.2 fun j => (G.diag_tendsto j).eventually_gt_atTop 0] with N hN
      simp only [sqrtD, invSqrtD, Matrix.diagonal_mul_diagonal]
      rw [← Matrix.diagonal_one]; congr 1; funext j
      exact inv_mul_cancel₀ (Real.sqrt_pos.2 (hN j)).ne')
    (M.conj_tendsto S hT1 hT0) (fun N => M.aemeasurable_est N)
  simp only [map_one] at h
  have hYe : (fun ω => (1 : EuclideanSpace ℝ (Fin (J + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (J + 1))) (Y ω)) = Y := rfl
  rw [hYe] at h
  refine tendstoInDistribution_congr_eventually h (Eventually.of_forall fun N => ?_) (fun N => ?_)
  · funext ω
    rw [show (WithLp.toLp 2 (Tᵀ *ᵥ D.est (spectralMeasure volume f) N ω) : EuclideanSpace ℝ (Fin (J + 1))) -
        WithLp.toLp 2 (Tᵀ *ᵥ μ) = WithLp.toLp 2 (Tᵀ *ᵥ (D.est (spectralMeasure volume f) N ω - μ)) by
          rw [Matrix.mulVec_sub]; rfl,
      ← WithLp.toLp_sub, toEuclideanCLM_toLp, toEuclideanCLM_toLp, Matrix.mulVec_mulVec]
  · exact (Matrix.toEuclideanCLM (𝕜 := ℝ) (sqrtD (D.K N) D.a)).continuous.measurable.comp_aemeasurable
      (((PiLp.continuous_toLp 2 _).measurable.comp_aemeasurable
        ((Matrix.mulVecLin Tᵀ).continuous_of_finiteDimensional.measurable.comp_aemeasurable
          ((PiLp.continuous_ofLp 2 _).measurable.comp_aemeasurable (M.aemeasurable_est N)))).sub_const _)
end Microergodic

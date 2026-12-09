import Mathlib
import Microergodic.Grid.Theorem5bFewerFacts
import Microergodic.Grid.UniformLocalization
import GaussianLean.Moments.ArconesCoefficients
import GaussianLean.Tapers.WindowNondegeneracy

/-!
# `GridArcones` from the model: Arcones' inequality for the gridded log-periodogram
(paper: Section `app:gridbeta`, proof of Lemma `lem:gridpilot`: "The proof of Lemma `lem:ratiopilot`
applies with the gridded coefficients, by the uniform versions of Lemmas `lem:loc` and `lem:smooth`"; proof of
Lemma `lem:pilot`, "Stochastic part": `|Cov(log E_k, log E_ℓ)| ≤ C(|r_{kℓ}| + |p_{kℓ}|)²`)

The bound needs the **uniform non-degeneracy** `|Π^h_{kk}| ≤ (1 - θ)v^h_k` (Arcones' constant blows up as
`θ → 0`, see `GaussianLean.Moments.ArconesCoefficients`). It is proved here from the model:

* `GridModelPaper.var_sub_pcov_ge`: `v^h_k - |Π^h_{kk}| ≥ ½∫f(|T_h(ω - k)| - |T_h(ω + k)|)²`
  (`v^h_k = ∫f(|T_h(ω-k)|² + |T_h(ω+k)|²)/2`, `|Π^h_{kk}| ≤ ∫f|T_h(ω-k)||T_h(ω+k)|`);
* `GridModelPaper.eventually_theta`: **`∃ θ > 0`, eventually in `N`, `θv^h_k ≤ v^h_k - |Π^h_{kk}|` on `𝒦_N`**:
  for `|k| ≥ K₁` by the uniform localization `|p_{kk}|² ≤ C(1+2|k|)^{-M}` (`loc_p`); for the finitely many
  `K₀ ≤ |k| ≤ K₁`, since `T_h → χ̌` (Riemann sums) and `∫f(|χ̌(ω-k)| - |χ̌(ω+k)|)² > 0` (`|χ̌|` has no period);
* `GridModelPaper.gridArcones`: **`GridArcones D f`**, for all `N`: eventually by Arcones' inequality with the
  uniform `θ`, and for each of the finitely many remaining `N` with an `N`-dependent constant (`𝒦_N` is finite, and
  `(√r + √p)² = 0` forces `Cov = 0` by independence).

**Paper finding.** The uniform non-degeneracy holds only for small `h`: for a coarse grid it can fail outright
(if `supp χ` meets a single grid point, `X^h_k = cZ(t)e^{-ik·t}` and `|Π^h_{kk}| = v^h_k`), so the paper's "uniformly
in `h`" must be read as "for `h ≤ h₀`"; `GridArcones` for all `N` still holds, since only finitely many `N` remain.
-/

open MeasureTheory ProbabilityTheory Filter GaussianLean Finset Metric
open scoped Real Topology ComplexConjugate

namespace Microergodic

set_option linter.unusedSectionVars false

variable {d J : ℕ}

namespace GridModelPaper

variable {D : GridDesign d J} {f : Freq d → ℝ} {μ : Fin (J + 1) → ℝ} {e : Fin (J + 1) → Freq d → ℝ}
  {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR : ℝ} (M : GridModelPaper D f μ e β γ γR)
include M

lemma S_psd' (N : ℕ) : (D.S f N).PosSemidef :=
  gridCov_posSemidef (fun ω => (M.positivity.f_pos ω).le) M.positivity.f_int _

/-- **`v^h_k - |Π^h_{kk}| ≥ ½∫f(|T(ω - k)| - |T(ω + k)|)²`.** -/
theorem var_sub_pcov_ge (N : ℕ) (k : Fin d → ℤ) :
    (∫ ω, f ω * (‖D.T N (ω - freqPt D.L k)‖ - ‖D.T N (ω + freqPt D.L k)‖) ^ 2) / 2 ≤
      coefVar (D.S f N) (D.w N) k - ‖coefPCov (D.S f N) (D.w N k) (D.w N k)‖ := by
  set x := freqPt D.L k
  have hfi := M.density.integrable M.two_beta
  have hf0 : ∀ ω, 0 ≤ f ω := fun ω => (M.positivity.f_pos ω).le
  obtain ⟨B, hB⟩ := T_bdd (D := D) N
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have hc1 : Continuous fun ω => ‖D.T N (ω - x)‖ := ((continuous_trigSum _ _).comp
    (continuous_id.sub continuous_const)).norm
  have hc2 : Continuous fun ω => ‖D.T N (ω + x)‖ := ((continuous_trigSum _ _).comp
    (continuous_id.add continuous_const)).norm
  have hbd : ∀ q : Freq d → ℝ, Continuous q → (∀ ω, |q ω| ≤ B ^ 2) → Integrable fun ω => f ω * q ω :=
    fun q hq hM => integrable_mul_of_continuous_bdd hfi hq hM
  have hab : ∀ ω, |‖D.T N (ω - x)‖ * ‖D.T N (ω + x)‖| ≤ B ^ 2 := fun ω => by
    rw [abs_of_nonneg (by positivity), sq]
    exact mul_le_mul (hB _) (hB _) (norm_nonneg _) hB0
  have hsq : ∀ ω, |(‖D.T N (ω - x)‖ ^ 2 + ‖D.T N (ω + x)‖ ^ 2) / 2| ≤ B ^ 2 := fun ω => by
    rw [abs_of_nonneg (by positivity)]
    have h1 := pow_le_pow_left₀ (norm_nonneg _) (hB (ω - x)) 2
    have h2 := pow_le_pow_left₀ (norm_nonneg _) (hB (ω + x)) 2
    linarith
  have iab : Integrable (fun ω => f ω * (‖D.T N (ω - x)‖ * ‖D.T N (ω + x)‖)) := hbd _ (hc1.mul hc2) hab
  have isq : Integrable (fun ω => f ω * ((‖D.T N (ω - x)‖ ^ 2 + ‖D.T N (ω + x)‖ ^ 2) / 2)) :=
    hbd _ (((hc1.pow 2).add (hc2.pow 2)).div_const 2) hsq
  -- `v = ∫ f (a² + b²)/2`
  have hv : coefVar (D.S f N) (D.w N) k = ∫ ω, f ω * ((‖D.T N (ω - x)‖ ^ 2 + ‖D.T N (ω + x)‖ ^ 2) / 2) := by
    show gridB f D.χ (D.h N) (D.t N) x = _
    rw [gridB_eq_window D hfi N x]
  -- `‖Π‖ ≤ ∫ f a b`
  have hp : ‖coefPCov (D.S f N) (D.w N k) (D.w N k)‖ ≤ ∫ ω, f ω * (‖D.T N (ω - x)‖ * ‖D.T N (ω + x)‖) := by
    refine (M.norm_pcov_le N k k).trans (le_of_eq ?_)
    change ((∫ ω, |f ω| * (‖D.T N (ω - x)‖ * ‖D.T N (ω - -x)‖)) +
      ∫ ω, |f ω| * (‖D.T N (ω - -x)‖ * ‖D.T N (ω - x)‖)) / 2 = _
    have habs : ∀ ω, |f ω| = f ω := fun ω => abs_of_nonneg (hf0 ω)
    simp_rw [habs, sub_neg_eq_add]
    have : ∀ ω, f ω * (‖D.T N (ω + x)‖ * ‖D.T N (ω - x)‖) = f ω * (‖D.T N (ω - x)‖ * ‖D.T N (ω + x)‖) :=
      fun ω => by ring
    simp_rw [this]; ring
  rw [hv]
  have e : ∫ ω, f ω * ((‖D.T N (ω - x)‖ - ‖D.T N (ω + x)‖) ^ 2) =
      2 * ((∫ ω, f ω * ((‖D.T N (ω - x)‖ ^ 2 + ‖D.T N (ω + x)‖ ^ 2) / 2)) -
        ∫ ω, f ω * (‖D.T N (ω - x)‖ * ‖D.T N (ω + x)‖)) := by
    rw [← integral_sub isq iab, ← integral_const_mul]
    congr 1; funext ω; ring
  rw [e]
  linarith

/-- `v^h_k ≤ K²∫f` when `|T_h| ≤ K`. -/
lemma var_le (N : ℕ) (k : Fin d → ℤ) {K : ℝ} (hK : ∀ ξ, ‖D.T N ξ‖ ≤ K) :
    coefVar (D.S f N) (D.w N) k ≤ K ^ 2 * ∫ ω, f ω := by
  set x := freqPt D.L k
  have hfi := M.density.integrable M.two_beta
  have hf0 : ∀ ω, 0 ≤ f ω := fun ω => (M.positivity.f_pos ω).le
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0)
  have hsq : ∀ ω, |(‖D.T N (ω - x)‖ ^ 2 + ‖D.T N (ω + x)‖ ^ 2) / 2| ≤ K ^ 2 := fun ω => by
    rw [abs_of_nonneg (by positivity)]
    have h1 := pow_le_pow_left₀ (norm_nonneg _) (hK (ω - x)) 2
    have h2 := pow_le_pow_left₀ (norm_nonneg _) (hK (ω + x)) 2
    linarith
  have hc : Continuous fun ω => (‖D.T N (ω - x)‖ ^ 2 + ‖D.T N (ω + x)‖ ^ 2) / 2 :=
    ((((continuous_trigSum _ _).comp (continuous_id.sub continuous_const)).norm.pow 2).add
      (((continuous_trigSum _ _).comp (continuous_id.add continuous_const)).norm.pow 2)).div_const 2
  show gridB f D.χ (D.h N) (D.t N) x ≤ _
  rw [gridB_eq_window D hfi N x, ← integral_const_mul]
  refine integral_mono (integrable_mul_of_continuous_bdd hfi hc hsq) (hfi.const_mul _) fun ω => ?_
  have := (abs_le.1 (hsq ω)).2
  simp only
  nlinarith [hf0 ω]

/-- **Non-degeneracy for a fixed frequency**, eventually in `N`. -/
lemma eventually_theta_fixed (k : Fin d → ℤ) (hk0 : D.K₀ ≤ ‖freqPt D.L k‖) :
    ∃ θ > 0, ∀ᶠ N in atTop,
      θ * coefVar (D.S f N) (D.w N) k ≤ coefVar (D.S f N) (D.w N) k - ‖coefPCov (D.S f N) (D.w N k) (D.w N k)‖ := by
  have hx : freqPt D.L k ≠ 0 := by
    intro h; rw [h, norm_zero] at hk0; linarith [M.design.K0_pos]
  have hfi := M.density.integrable M.two_beta
  have hne : ∃ x, D.χ x ≠ 0 := by obtain ⟨m, hm⟩ := M.design.chi_hit 0; exact ⟨_, hm⟩
  obtain ⟨g, hg, hev⟩ := eventually_integral_window_diff_pos M.design.chi_smooth M.design.chi_compact hne
    M.density.meas hfi M.positivity.f_pos M.design.h_pos M.design.h_tendsto hx
  obtain ⟨K, hK⟩ := latticeFT_decay M.design.chi_smooth M.design.chi_compact 0
  set V := K ^ 2 * (∫ ω, f ω) + 1
  have hI0 : 0 ≤ ∫ ω, f ω := integral_nonneg fun ω => (M.positivity.f_pos ω).le
  have hV : 0 < V := by positivity
  refine ⟨g / (2 * V), by positivity, ?_⟩
  filter_upwards [hev, M.design.h_tendsto.eventually (ge_mem_nhds one_pos)] with N hN h1
  have hT : ∀ ξ, ‖D.T N ξ‖ ≤ K := fun ξ => by
    rw [GridDesign.T_eq_latticeFT M.design N]
    simpa using hK (D.h N) (M.design.h_pos N) h1 ξ
  have hvle : coefVar (D.S f N) (D.w N) k ≤ V := by have := M.var_le N k hT; simp only [V]; linarith
  have hlow := M.var_sub_pcov_ge N k
  have hN' : g ≤ ∫ ω, f ω * (‖D.T N (ω - freqPt D.L k)‖ - ‖D.T N (ω + freqPt D.L k)‖) ^ 2 := by
    simp_rw [GridDesign.T_eq_latticeFT M.design N]; exact hN
  have hv0 : 0 ≤ coefVar (D.S f N) (D.w N) k :=
    (gridB_pos M.positivity.f_int M.positivity.f_pos (M.positivity.h_ne N)
      (D.t_injective (M.positivity.h_ne N) (M.positivity.pts_inj N)) (M.positivity.chi_hit N) _).le
  calc g / (2 * V) * coefVar (D.S f N) (D.w N) k ≤ g / (2 * V) * V :=
        mul_le_mul_of_nonneg_left hvle (by positivity)
    _ = g / 2 := by field_simp
    _ ≤ _ := by linarith

/-- **Uniform non-degeneracy**: `∃ θ ∈ (0, 1/2]`, eventually, `θv^h_k ≤ v^h_k - |Π^h_{kk}|` on `𝒦_N`. -/
theorem eventually_theta : ∃ θ > 0, θ ≤ 1 / 2 ∧ ∀ᶠ N in atTop, ∀ k ∈ D.K N,
    θ * coefVar (D.S f N) (D.w N) k ≤ coefVar (D.S f N) (D.w N) k - ‖coefPCov (D.S f N) (D.w N k) (D.w N k)‖ := by
  have hL := M.design.L_pos
  -- large `|k|`: `|Π_{kk}| ≤ v_k/2`
  obtain ⟨Mx, C, hMx, hC⟩ := M.loc_p
  have hMx0 : 0 < Mx := lt_of_le_of_lt (by positivity) hMx
  have hlim : Tendsto (fun t : ℝ => C * (1 + t) ^ (-Mx)) atTop (𝓝 0) := by
    have := ((tendsto_rpow_neg_atTop hMx0).comp (tendsto_atTop_add_const_left atTop 1 tendsto_id)).const_mul C
    simpa using this
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.1 (hlim.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)))
  set K₁ := max T₀ 0
  have hlarge : ∀ N, ∀ k ∈ D.K N, K₁ ≤ 2 * ‖freqPt D.L k‖ →
      ‖coefPCov (D.S f N) (D.w N k) (D.w N k)‖ ≤ coefVar (D.S f N) (D.w N) k / 2 := by
    intro N k hk hK
    have hv := M.positivity.var_pos N k hk
    have h1 := hC N k hk k hk
    have e2 : ‖latticePt d (2 * π / D.L) (k + k)‖ = 2 * ‖freqPt D.L k‖ := by
      rw [← latticePt_add, ← two_smul ℝ (latticePt d (2 * π / D.L) k), norm_smul, Real.norm_two]
    rw [e2] at h1
    have h2 := hT₀ (2 * ‖freqPt D.L k‖) ((le_max_left _ _).trans hK)
    have h3 : pSq (D.S f N) (D.w N) k k ≤ 1 / 4 := h1.trans h2
    rw [pSq, div_le_iff₀ (mul_pos hv hv)] at h3
    nlinarith [norm_nonneg (coefPCov (D.S f N) (D.w N k) (D.w N k))]
  -- the finitely many small `|k|`
  set Fs := freqSet d D.L D.K₀ K₁
  have key : ∀ s : Finset (Fin d → ℤ), s ⊆ Fs → ∃ θ > 0, θ ≤ 1 / 2 ∧ ∀ k ∈ s, ∀ᶠ N in atTop,
      θ * coefVar (D.S f N) (D.w N) k ≤
        coefVar (D.S f N) (D.w N) k - ‖coefPCov (D.S f N) (D.w N k) (D.w N k)‖ := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact fun _ => ⟨1 / 2, by norm_num, le_rfl, fun k hk => absurd hk (Finset.notMem_empty k)⟩
    | insert a s ha ih =>
      intro hs
      obtain ⟨θ, hθ, hθ2, hθs⟩ := ih ((Finset.subset_insert a s).trans hs)
      have haF := hs (Finset.mem_insert_self a s)
      obtain ⟨θa, hθa, hθaev⟩ := M.eventually_theta_fixed a ((mem_freqSet hL).1 haF).2.1
      refine ⟨min θ θa, lt_min hθ hθa, (min_le_left _ _).trans hθ2, fun k hk => ?_⟩
      have hmono : ∀ θ' θ'' : ℝ, θ' ≤ θ'' → ∀ N,
          θ'' * coefVar (D.S f N) (D.w N) k ≤
            coefVar (D.S f N) (D.w N) k - ‖coefPCov (D.S f N) (D.w N k) (D.w N k)‖ →
          θ' * coefVar (D.S f N) (D.w N) k ≤
            coefVar (D.S f N) (D.w N) k - ‖coefPCov (D.S f N) (D.w N k) (D.w N k)‖ := by
        intro θ' θ'' hle N h
        have hv0 : 0 ≤ coefVar (D.S f N) (D.w N) k :=
          (gridB_pos M.positivity.f_int M.positivity.f_pos (M.positivity.h_ne N)
            (D.t_injective (M.positivity.h_ne N) (M.positivity.pts_inj N)) (M.positivity.chi_hit N) _).le
        exact (mul_le_mul_of_nonneg_right hle hv0).trans h
      rcases Finset.mem_insert.1 hk with rfl | hk'
      · exact hθaev.mono fun N h => hmono _ _ (min_le_right _ _) N h
      · exact (hθs k hk').mono fun N h => hmono _ _ (min_le_left _ _) N h
  obtain ⟨θ, hθ, hθ2, hθF⟩ := key Fs le_rfl
  refine ⟨θ, hθ, hθ2, ?_⟩
  have hall := (Filter.eventually_all_finset Fs).2 hθF
  filter_upwards [hall] with N hN k hk
  have hv := M.positivity.var_pos N k hk
  by_cases hK : K₁ ≤ 2 * ‖freqPt D.L k‖
  · have := hlarge N k hk hK
    nlinarith
  · push Not at hK
    have hkF : k ∈ Fs := by
      have hm := (mem_freqSet hL).1 hk
      refine (mem_freqSet hL).2 ⟨hm.1, hm.2.1, ?_⟩
      have := le_max_right T₀ 0
      linarith [norm_nonneg (freqPt D.L k)]
    exact hN k hkF

/-- **`GridArcones D f`** from the model: `|Cov(log|X^h_k|², log|X^h_ℓ|²)| ≤ C(|r_{kℓ}| + |p_{kℓ}|)²` on `𝒦_N`,
for all `N`. -/
theorem gridArcones : GridArcones D f := by
  obtain ⟨θ, hθ, hθ2, hev⟩ := M.eventually_theta
  have hθ1 : θ ≤ 1 := hθ2.trans (by norm_num)
  have hlog : ∀ N k, D.logXE N k = logNormSqCoef (D.w N k) := fun N k => rfl
  set Kp : ℕ → Finset ((Fin d → ℤ) × (Fin d → ℤ)) := fun N => D.K N ×ˢ D.K N
  set F : ℕ → (Fin d → ℤ) × (Fin d → ℤ) → ℝ := fun N p =>
    cov[D.logXE N p.1, D.logXE N p.2; multivariateGaussian 0 (D.S f N)]
  set W : ℕ → (Fin d → ℤ) × (Fin d → ℤ) → ℝ := fun N p =>
    (Real.sqrt (rSq (D.S f N) (D.w N) p.1 p.2) + Real.sqrt (pSq (D.S f N) (D.w N) p.1 p.2)) ^ 2
  have hevb : ∀ᶠ N in atTop, ∀ p ∈ Kp N, |F N p| ≤ arcConst θ * W N p := by
    filter_upwards [hev] with N hN p hp
    obtain ⟨hk, hl⟩ := Finset.mem_product.1 hp
    simp only [F, W, hlog]
    exact abs_cov_logNormSqCoef_le' (M.S_psd' N) hθ hθ1 (D.w N) (M.positivity.var_pos N _ hk)
      (M.positivity.var_pos N _ hl) (hN _ hk) (hN _ hl)
  obtain ⟨C', hC'⟩ := forall_of_eventually_bound_zero Kp F W (fun N p _ => sq_nonneg _)
    (fun N p hp h0 => by
      obtain ⟨hk, hl⟩ := Finset.mem_product.1 hp
      simp only [F, hlog]
      exact cov_logNormSqCoef_eq_zero' (M.S_psd' N) (D.w N) (M.positivity.var_pos N _ hk)
        (M.positivity.var_pos N _ hl) h0) hevb
  exact ⟨C', fun N k hk l hl => hC' N (k, l) (Finset.mem_product.2 ⟨hk, hl⟩)⟩

end GridModelPaper

namespace GridModelD

variable {D : GridDesign d J} {f : Freq d → ℝ} {μ : Fin (J + 1) → ℝ} {bF eF ℓ : ℝ → Fin (J + 1) → Freq d → ℝ}
  {𝓑 : Set ℝ} {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR : ℝ}

/-- **`GridArcones`** under the model of Theorem `thm:grid`(b). -/
theorem gridArcones (M : GridModelD D f μ bF eF ℓ 𝓑 β γ γR) : GridArcones D f :=
  M.model.toGridModelPaper.gridArcones

end GridModelD

end Microergodic

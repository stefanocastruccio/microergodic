import Mathlib
import GaussianLean.Tapers.WindowRiemann

/-!
# Non-degeneracy of tapered coefficients: `∫ f (|χ̌(ω - x)| - |χ̌(ω + x)|)² > 0`, and its lattice version

For `χ ∈ C_c^∞`, `χ ≢ 0`, `χ̌(η) = ∫χ(t)e^{iη·t}dt` (`paperInvFT`) and its lattice sum `T_h` (`latticeFT`):

* `tendsto_paperInvFT_cocompact`: `χ̌ → 0` at infinity (Riemann–Lebesgue);
* `not_periodic_norm`: `|χ̌|` has no period `v ≠ 0`;
* `integral_window_diff_pos`: `∫ f(ω)(|χ̌(ω - x)| - |χ̌(ω + x)|)² dω > 0` for `x ≠ 0`, `f > 0` integrable;
* `tendsto_integral_window_diff`: the same integral with `T_h` in place of `χ̌` converges as `h → 0`
  (dominated convergence; `|T_h - χ̌| ≤ C(1+|η|)h`, `|T_h| ≤ K`);
* `forall_of_eventually_bound_zero`: an eventual bound `|F_N(k)| ≤ Cw_N(k)` on finite sets extends to all `N`
  when `w_N(k) = 0` forces `F_N(k) = 0`.
-/

open MeasureTheory Filter Metric Real FourierTransform
open scoped Topology RealInnerProductSpace

namespace GaussianLean

variable {d : ℕ}

/-- **An eventual bound on finite sets extends to all `N`**, when vanishing weights force vanishing values. -/
theorem forall_of_eventually_bound_zero {ι : Type*} (K : ℕ → Finset ι) (F w : ℕ → ι → ℝ)
    (hw : ∀ N, ∀ k ∈ K N, 0 ≤ w N k) (h0 : ∀ N, ∀ k ∈ K N, w N k = 0 → F N k = 0) {C : ℝ}
    (hev : ∀ᶠ N in atTop, ∀ k ∈ K N, |F N k| ≤ C * w N k) :
    ∃ C', ∀ N, ∀ k ∈ K N, |F N k| ≤ C' * w N k := by
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 hev
  set S := ∑ N ∈ Finset.range N₀, ∑ k ∈ K N, |F N k| / w N k
  have hterm : ∀ N k, 0 ≤ |F N k| / w N k ∨ w N k < 0 := fun N k => by
    rcases le_or_gt 0 (w N k) with h | h
    · exact Or.inl (div_nonneg (abs_nonneg _) h)
    · exact Or.inr h
  have hS : ∀ N, N < N₀ → ∀ k ∈ K N, |F N k| / w N k ≤ S := by
    intro N hN k hk
    have h1 : |F N k| / w N k ≤ ∑ k' ∈ K N, |F N k'| / w N k' :=
      Finset.single_le_sum (f := fun k' => |F N k'| / w N k')
        (fun k' hk' => div_nonneg (abs_nonneg _) (hw N k' hk')) hk
    have h2 : ∑ k' ∈ K N, |F N k'| / w N k' ≤ S :=
      Finset.single_le_sum (f := fun N' => ∑ k' ∈ K N', |F N' k'| / w N' k')
        (fun N' _ => Finset.sum_nonneg fun k' hk' => div_nonneg (abs_nonneg _) (hw N' k' hk'))
        (Finset.mem_range.2 hN)
    exact h1.trans h2
  refine ⟨max C S, fun N k hk => ?_⟩
  have hw0 := hw N k hk
  rcases lt_or_ge N N₀ with hN | hN
  · rcases hw0.eq_or_lt with h | h
    · rw [h0 N k hk h.symm, abs_zero, ← h, mul_zero]
    · have := hS N hN k hk
      rw [div_le_iff₀ h] at this
      exact this.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) h.le)
  · exact (hN₀ N hN k hk).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hw0)

/-! ### `χ̌` -/

lemma norm_paperInvFT_le (φ : Freq d → ℂ) (η : Freq d) : ‖paperInvFT φ η‖ ≤ ∫ t, ‖φ t‖ := by
  unfold paperInvFT
  refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  congr 1; funext t
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

lemma tendsto_paperInvFT_cocompact (φ : Freq d → ℂ) :
    Tendsto (paperInvFT φ) (cocompact (Freq d)) (𝓝 0) := by
  have hF : Tendsto (𝓕 φ) (cocompact (Freq d)) (𝓝 0) := tendsto_integral_exp_inner_smul_cocompact φ
  have e : paperInvFT φ = fun η => 𝓕 φ (-((2 * π)⁻¹ • η)) := funext fun η => paperInvFT_eq_fourier φ η
  rw [e]
  refine hF.comp ?_
  refine tendsto_cocompact_of_tendsto_dist_comp_atTop (0 : Freq d) ?_
  have : Tendsto (fun η : Freq d => (2 * π)⁻¹ * ‖η‖) (cocompact (Freq d)) atTop :=
    tendsto_norm_cocompact_atTop.const_mul_atTop (by positivity)
  refine this.congr fun η => ?_
  rw [dist_zero_right, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]

/-- **`|χ̌|` has no nonzero period.** -/
theorem not_periodic_norm {F : Freq d → ℂ} (hF : Tendsto F (cocompact (Freq d)) (𝓝 0)) (hne : ∃ η, F η ≠ 0)
    {v : Freq d} (hv : v ≠ 0) : ¬ ∀ η, ‖F η‖ = ‖F (η + v)‖ := by
  intro hper
  obtain ⟨η, hη⟩ := hne
  have hiter : ∀ n : ℕ, ‖F η‖ = ‖F (η + (n : ℝ) • v)‖ := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [ih, hper (η + (n : ℝ) • v)]
      congr 2; push_cast; rw [add_smul, one_smul, add_assoc]
  have hseq : Tendsto (fun n : ℕ => η + (n : ℝ) • v) atTop (cocompact (Freq d)) := by
    refine tendsto_cocompact_of_tendsto_dist_comp_atTop η ?_
    have hvn : 0 < ‖v‖ := norm_pos_iff.2 hv
    have : Tendsto (fun n : ℕ => (n : ℝ) * ‖v‖) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_mul_const hvn
    refine this.congr fun n => ?_
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, Nat.abs_cast]
  have hlim := (hF.comp hseq).norm
  rw [norm_zero] at hlim
  have hconst : Tendsto (fun n : ℕ => ‖F (η + (n : ℝ) • v)‖) atTop (𝓝 ‖F η‖) := by
    simp_rw [← hiter]; exact tendsto_const_nhds
  exact hη (norm_eq_zero.1 (tendsto_nhds_unique hconst hlim))

section Window

variable {χ : Freq d → ℝ}

lemma continuous_paperInvFT_of (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ) (hs : HasCompactSupport χ) :
    Continuous (paperInvFT fun x => (χ x : ℂ)) := by
  set φ : Freq d → ℂ := fun x => (χ x : ℂ)
  have hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ := Complex.ofRealCLM.contDiff.comp hχ
  have hφs : HasCompactSupport φ := hs.comp_left Complex.ofReal_zero
  have e : paperInvFT φ = fun η => 𝓕 φ (-((2 * π)⁻¹ • η)) := funext fun η => paperInvFT_eq_fourier φ η
  rw [e]
  exact (contDiff_fourier_of_compactSupport hφ hφs).continuous.comp (by fun_prop)

/-- **Positivity**: `∫ f(ω)(|χ̌(ω - x)| - |χ̌(ω + x)|)² dω > 0` for `x ≠ 0`. -/
theorem integral_window_diff_pos (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ) (hs : HasCompactSupport χ)
    (hne : ∃ x, χ x ≠ 0) {f : Freq d → ℝ} (hfi : Integrable f) (hfpos : ∀ ω, 0 < f ω)
    {x : Freq d} (hx : x ≠ 0) :
    0 < ∫ ω, f ω * (‖paperInvFT (fun t => (χ t : ℂ)) (ω - x)‖ -
      ‖paperInvFT (fun t => (χ t : ℂ)) (ω + x)‖) ^ 2 := by
  set F := paperInvFT fun t => (χ t : ℂ)
  have hFc : Continuous F := continuous_paperInvFT_of hχ hs
  set B := ∫ t, ‖((χ t : ℝ) : ℂ)‖
  have hB : ∀ η, ‖F η‖ ≤ B := norm_paperInvFT_le _
  set g : Freq d → ℝ := fun ω => (‖F (ω - x)‖ - ‖F (ω + x)‖) ^ 2
  have hgc : Continuous g := by
    simp only [g]; exact ((hFc.comp (continuous_id.sub continuous_const)).norm.sub
      (hFc.comp (continuous_id.add continuous_const)).norm).pow 2
  have hgb : ∀ ω, ‖g ω‖ ≤ (2 * B) ^ 2 := fun ω => by
    simp only [g, Real.norm_eq_abs, abs_pow]
    have h1 := hB (ω - x); have h2 := hB (ω + x)
    have h3 : |‖F (ω - x)‖ - ‖F (ω + x)‖| ≤ 2 * B := by
      rw [abs_le]; constructor <;> linarith [norm_nonneg (F (ω - x)), norm_nonneg (F (ω + x))]
    exact pow_le_pow_left₀ (abs_nonneg _) h3 2
  have hint : Integrable (fun ω => f ω * g ω) := by
    refine (hfi.bdd_mul (c := (2 * B) ^ 2) hgc.aestronglyMeasurable (Eventually.of_forall hgb)).congr ?_
    exact Eventually.of_forall fun ω => by ring
  have hnp := not_periodic_norm (tendsto_paperInvFT_cocompact (fun t => (χ t : ℂ)))
    (exists_invFT_ne_zero hχ.continuous (hχ.continuous.integrable_of_hasCompactSupport hs) hne)
    (v := x + x) (by
      intro h0
      apply hx
      have : (2 : ℝ) • x = 0 := by rw [two_smul]; exact h0
      exact (smul_eq_zero.1 this).resolve_left two_ne_zero)
  push Not at hnp
  obtain ⟨η, hη⟩ := hnp
  set U := {ω : Freq d | g ω ≠ 0}
  have hU : IsOpen U := isOpen_ne_fun hgc continuous_const
  have hUne : (U).Nonempty := ⟨η + x, by
    show (‖F (η + x - x)‖ - ‖F (η + x + x)‖) ^ 2 ≠ 0
    rw [add_sub_cancel_right, add_assoc]
    exact pow_ne_zero 2 (sub_ne_zero.2 hη)⟩
  rw [integral_pos_iff_support_of_nonneg (fun ω => mul_nonneg (hfpos ω).le (sq_nonneg _)) hint]
  refine lt_of_lt_of_le (hU.measure_pos volume hUne) (measure_mono fun ω hω => ?_)
  simp only [Function.mem_support]
  exact mul_ne_zero (hfpos ω).ne' hω

/-- **Lattice version**: `∫ f(ω)(|T_h(ω - x)| - |T_h(ω + x)|)² → ∫ f(ω)(|χ̌(ω - x)| - |χ̌(ω + x)|)²` as
`h → 0`. -/
theorem tendsto_integral_window_diff (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ) (hs : HasCompactSupport χ)
    {f : Freq d → ℝ} (hfm : Measurable f) (hfi : Integrable f) (hf0 : ∀ ω, 0 ≤ f ω)
    {h : ℕ → ℝ} (hpos : ∀ N, 0 < h N) (hh : Tendsto h atTop (𝓝 0)) (x : Freq d) :
    Tendsto (fun N => ∫ ω, f ω * (‖latticeFT χ (h N) (ω - x)‖ - ‖latticeFT χ (h N) (ω + x)‖) ^ 2) atTop
      (𝓝 (∫ ω, f ω * (‖paperInvFT (fun t => (χ t : ℂ)) (ω - x)‖ -
        ‖paperInvFT (fun t => (χ t : ℂ)) (ω + x)‖) ^ 2)) := by
  obtain ⟨ρ0, hρ0⟩ := hs.isCompact.isBounded.subset_closedBall 0
  set ρ := max ρ0 0
  have hsupp : SuppIn χ ρ := fun y hy => by
    have := hρ0 (subset_tsupport χ hy)
    rw [Metric.mem_closedBall, dist_zero_right] at this
    exact this.trans (le_max_left _ _)
  obtain ⟨K, hK⟩ := latticeFT_decay hχ hs 0
  obtain ⟨C, hC⟩ := latticeFT_sub_invFT_le hχ hs
  have hev1 : ∀ᶠ N in atTop, h N ≤ 1 := hh.eventually (ge_mem_nhds one_pos)
  have hTb : ∀ᶠ N in atTop, ∀ ξ, ‖latticeFT χ (h N) ξ‖ ≤ K := by
    filter_upwards [hev1] with N hN ξ
    have := hK (h N) (hpos N) hN ξ
    simpa using this
  refine tendsto_integral_filter_of_dominated_convergence (fun ω => f ω * (2 * K) ^ 2) ?_ ?_
    (hfi.mul_const _) ?_
  · refine Eventually.of_forall fun N => ?_
    have hc := continuous_latticeFT (hpos N) hsupp
    exact (hfm.aestronglyMeasurable.mul (((hc.comp (continuous_id.sub continuous_const)).norm.sub
      (hc.comp (continuous_id.add continuous_const)).norm).pow 2).aestronglyMeasurable)
  · filter_upwards [hTb] with N hN
    refine Eventually.of_forall fun ω => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hf0 ω), abs_of_nonneg (sq_nonneg _)]
    refine mul_le_mul_of_nonneg_left ?_ (hf0 ω)
    have h1 := hN (ω - x); have h2 := hN (ω + x)
    have h3 : |‖latticeFT χ (h N) (ω - x)‖ - ‖latticeFT χ (h N) (ω + x)‖| ≤ 2 * K := by
      rw [abs_le]; constructor <;> linarith [norm_nonneg (latticeFT χ (h N) (ω - x)),
        norm_nonneg (latticeFT χ (h N) (ω + x))]
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h3 2
  · refine Eventually.of_forall fun ω => ?_
    have hT : ∀ η, Tendsto (fun N => latticeFT χ (h N) η) atTop (𝓝 (paperInvFT (fun t => (χ t : ℂ)) η)) := by
      intro η
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hb : Tendsto (fun N => C * (1 + ‖η‖) * h N) atTop (𝓝 0) := by
        simpa using hh.const_mul (C * (1 + ‖η‖))
      refine squeeze_zero' (Eventually.of_forall fun N => norm_nonneg _) ?_ hb
      filter_upwards [hev1] with N hN
      exact hC (h N) (hpos N) hN η
    exact ((((hT (ω - x)).norm).sub ((hT (ω + x)).norm)).pow 2).const_mul (f ω)

/-- **Eventual positivity of the lattice window difference**, `x ≠ 0`. -/
theorem eventually_integral_window_diff_pos (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ)
    (hs : HasCompactSupport χ) (hne : ∃ x, χ x ≠ 0) {f : Freq d → ℝ} (hfm : Measurable f) (hfi : Integrable f)
    (hfpos : ∀ ω, 0 < f ω) {h : ℕ → ℝ} (hpos : ∀ N, 0 < h N) (hh : Tendsto h atTop (𝓝 0)) {x : Freq d}
    (hx : x ≠ 0) :
    ∃ g > 0, ∀ᶠ N in atTop,
      g ≤ ∫ ω, f ω * (‖latticeFT χ (h N) (ω - x)‖ - ‖latticeFT χ (h N) (ω + x)‖) ^ 2 := by
  have hp := integral_window_diff_pos hχ hs hne hfi hfpos hx
  have ht := tendsto_integral_window_diff hχ hs hfm hfi (fun ω => (hfpos ω).le) hpos hh x
  refine ⟨_, half_pos hp, ht.eventually (le_mem_nhds (half_lt_self hp))⟩

end Window

end GaussianLean

import Mathlib
import GaussianLean.Fourier.ScaleMixture
import GaussianLean.Fourier.SphereFourier

/-!
# A radial kernel for Proposition `prop:oscill` in dimension `n ≥ 2` (no Bessel asymptotics needed)

For `dim V = n = k + 2`, `2β > n`, `0 ≤ γ ≤ n/2`, `0 < R₁ < R₂` we construct a continuous, integrable, **radial**
`Ξ`, vanishing outside `R₁ < |x| < R₂`, with
* `|Ξ̂(ω)| ≤ K (1+|ω|)^{-2β-γ}`, and
* `∫ Ξ̂² (1+|ω|)^{4β} = ∞`
(`exists_radial_oscill_kernel`), i.e. the two Fourier properties used in the proof of Proposition `prop:oscill`.

Construction: a radial version `M` of the mixture of `GaussianLean/Fourier/ScaleMixture.lean` (`α = 2β + 1/2`, radial bump `B`), averaged over
the sphere of radius `ρ = (R₁+R₂)/2`: `Ξ(x) = ∫ M(x - ρ y/|y|) e^{-|y|²} dy`. Then
`Ξ̂(ω) = 2 G(ω) J_ρ(ω) = 2 C G(ω) j_k(ρ|ω|)` with `G ≍ (1+|ω|)^{-α}` (`GaussianLean/Fourier/ScaleMixture.lean`) and `j_k` the spherical
Bessel-type function of `GaussianLean/Fourier/SphericalBessel.lean`, for which the energy method gives the decay `|j_k(R)| ≲ R^{-(n-1)/2}` and
the averaged lower bound replacing Hankel's expansion. Note `Ξ̂` decays like `|ω|^{-2β-n/2}`, faster than the paper's
`|ω|^{-2β-γ}` unless `γ = n/2`; only the bound and the divergence are needed.
-/

open Real MeasureTheory Set
open scoped RealInnerProductSpace

set_option linter.unusedSectionVars false

noncomputable section

namespace GaussianLean

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- A function invariant under all linear isometries. -/
def IsoInvariant (f : V → ℝ) : Prop := ∀ (g : V ≃ₗᵢ[ℝ] V) (x : V), f (g x) = f x

lemma IsoInvariant.eq_of_norm_eq {f : V → ℝ} (hf : IsoInvariant f) {x y : V} (h : ‖x‖ = ‖y‖) : f x = f y := by
  have := hf (Submodule.reflection (ℝ ∙ (x - y))ᗮ) x
  rw [Submodule.reflection_sub h] at this
  exact this.symm

/-- The `OscBump` properties of `autocorr ψ` for a smooth, compactly supported, even `ψ` with `∫ψ > 0`
(the proof of `exists_oscBump`, for a general `ψ`). -/
theorem oscBump_autocorr {ψ : V → ℝ} {ρ : ℝ} (hψc : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ)
    (hψs : HasCompactSupport ψ) (hψe : ∀ x, ψ (-x) = ψ x) (hψsupp : ∀ x, ψ x ≠ 0 → ‖x‖ < ρ / 2)
    (hint_ψ : 0 < ∫ x, ψ x) : OscBump (autocorr ψ) ρ := by
  have hψcont : Continuous ψ := hψc.continuous
  have hψi : Integrable ψ := hψcont.integrable_of_hasCompactSupport hψs
  set ψc : V → ℂ := fun x => (ψ x : ℂ)
  have hψcc : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψc := Complex.ofRealCLM.contDiff.comp hψc
  have hψcs : HasCompactSupport ψc := hψs.comp_left Complex.ofReal_zero
  have hFψ : ∀ v, paperFT ψc v = (cosFT ψ v : ℂ) := paperFT_ofReal_eq_cosFT hψi hψe
  have hcont_ψ : Continuous (cosFT ψ) := by
    have : cosFT ψ = fun v => (paperFT ψc v).re := by funext v; rw [hFψ]; simp
    rw [this]; exact Complex.continuous_re.comp (contDiff_paperFT hψcc hψcs).continuous
  have hdec_ψ := paperFT_rapidDecay hψcc hψcs
  have hFB : ∀ v, cosFT (autocorr ψ) v = cosFT ψ v ^ 2 := cosFT_autocorr hψi hψe
  have hBc : Continuous (autocorr ψ) := continuous_autocorr hψcont hψs
  refine
    { cont := hBc
      integrable := integrable_autocorr hψi
      even := autocorr_even hψe
      supp := fun x hx => by
        by_contra hc
        push Not at hc
        exact hx (autocorr_eq_zero hψsupp (by linarith))
      bdd := ?_
      ft_nonneg := fun v => by rw [hFB]; positivity
      ft_cont := by
        have : cosFT (autocorr ψ) = fun v => cosFT ψ v ^ 2 := funext hFB
        rw [this]; exact hcont_ψ.pow 2
      ft_pos0 := by
        rw [hFB]
        have : cosFT ψ 0 = ∫ x, ψ x := by simp [cosFT]
        rw [this]; positivity
      ft_decay := ?_ }
  · have hBs : HasCompactSupport (autocorr ψ) := by
      refine HasCompactSupport.intro (isCompact_closedBall (0 : V) ρ) fun x hx => ?_
      rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx
      exact autocorr_eq_zero hψsupp (by linarith)
    obtain ⟨M, hM⟩ := hBc.bounded_above_of_compact_support hBs
    exact ⟨M, fun x => by simpa [Real.norm_eq_abs] using hM x⟩
  · intro M
    obtain ⟨C, hC0, hC⟩ := hdec_ψ.nonneg_const M
    obtain ⟨C', hC0', hC'⟩ := hdec_ψ.nonneg_const 0
    refine ⟨C' * C, fun v => ?_⟩
    have h1 : |cosFT ψ v| ≤ C * (1 + ‖v‖) ^ (-M) := by
      have := hC v
      rwa [hFψ, Complex.norm_real, Real.norm_eq_abs] at this
    have h0 : |cosFT ψ v| ≤ C' := by
      have := hC' v
      rw [hFψ, Complex.norm_real, Real.norm_eq_abs] at this
      simpa using this
    rw [hFB, abs_pow, sq, mul_assoc]
    exact mul_le_mul h0 h1 (abs_nonneg _) hC0'

lemma autocorr_isoInvariant {ψ : V → ℝ} (hψ : IsoInvariant ψ) : IsoInvariant (autocorr ψ) := by
  intro g x
  rw [autocorr_apply, autocorr_apply,
    ← (g.measurePreserving).integral_comp g.toHomeomorph.measurableEmbedding]
  congr 1; funext s
  change ψ (g s) * ψ (g x - g s) = ψ s * ψ (x - s)
  rw [← map_sub, hψ, hψ]

/-- **A radial `OscBump`.** -/
theorem exists_radial_oscBump [Nontrivial V] {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ B : V → ℝ, OscBump B ρ ∧ IsoInvariant B := by
  set ψ : V → ℝ := fun x => expNegInvGlue ((ρ / 2) ^ 2 - ‖x‖ ^ 2)
  have hψc : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ :=
    (expNegInvGlue.contDiff (n := ⊤)).comp (contDiff_const.sub (contDiff_norm_sq ℝ))
  have hψsupp : ∀ x, ψ x ≠ 0 → ‖x‖ < ρ / 2 := by
    intro x hx
    by_contra hc
    push Not at hc
    exact hx (expNegInvGlue.zero_of_nonpos (by nlinarith [norm_nonneg x]))
  have hψs : HasCompactSupport ψ := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : V) (ρ / 2)) fun x hx => ?_
    rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx
    by_contra hne; exact absurd (hψsupp x hne) (not_lt.2 hx.le)
  have hψe : ∀ x, ψ (-x) = ψ x := fun x => by simp [ψ]
  have hψi : IsoInvariant ψ := fun g x => by simp [ψ]
  have hint : 0 < ∫ x, ψ x := by
    refine hψc.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero hψs
      (fun x => expNegInvGlue.nonneg _) (x := 0) ?_
    simp only [ψ, norm_zero]
    exact (expNegInvGlue.pos_of_pos (by norm_num; positivity)).ne'
  exact ⟨autocorr ψ, oscBump_autocorr hψc hψs hψe hψsupp hint, autocorr_isoInvariant hψi⟩

lemma oscXi_zero_isoInvariant {B : V → ℝ} {α : ℝ} (hB : IsoInvariant B) : IsoInvariant (oscXi B α 0) := by
  intro g x
  unfold oscXi oscF
  congr 1; funext l
  simp only [sub_zero, add_zero]
  rw [← g.map_smul, hB]

lemma measurable_sphCtr (ρ : ℝ) : Measurable (sphCtr ρ : V → V) := by
  unfold sphCtr; fun_prop

lemma norm_sphCtr {ρ : ℝ} (hρ : 0 ≤ ρ) {y : V} (hy : y ≠ 0) : ‖sphCtr ρ y‖ = ρ := by
  rw [sphCtr, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hρ, abs_inv, abs_norm]
  field_simp [norm_ne_zero_iff.2 hy]

lemma norm_sphCtr_le {ρ : ℝ} (hρ : 0 ≤ ρ) (y : V) : ‖sphCtr ρ y‖ ≤ ρ := by
  rcases eq_or_ne y 0 with rfl | hy
  · simp [sphCtr, hρ]
  · rw [norm_sphCtr hρ hy]

lemma sphCtr_map (ρ : ℝ) (g : V ≃ₗᵢ[ℝ] V) (y : V) : sphCtr ρ (g y) = g (sphCtr ρ y) := by
  rw [sphCtr, sphCtr, g.norm_map, g.map_smul]

lemma integrable_exp_neg_norm_sq_of_finrank [Nontrivial V] {k : ℕ} (hk : Module.finrank ℝ V = k + 2) :
    Integrable (fun y : V => exp (-‖y‖ ^ 2)) := by
  refine (integrable_fun_norm_addHaar (volume : Measure V) (f := fun s : ℝ => exp (-s ^ 2))).2 ?_
  simp only [hk, show k + 2 - 1 = k + 1 from rfl, smul_eq_mul]
  exact integrableOn_pow_mul_exp_neg_sq (k + 1)

/-- The sphere-averaged kernel `Ξ(x) = ∫ M(x - ρ y/|y|) e^{-|y|²} dy`. -/
def radXi (M : V → ℝ) (ρ : ℝ) (x : V) : ℝ := ∫ y, M (x - sphCtr ρ y) * exp (-‖y‖ ^ 2)

variable {M : V → ℝ} {ρ r Mb : ℝ}

lemma radXi_eq_zero [Nontrivial V] (hMs : ∀ z, M z ≠ 0 → ‖z‖ < r) (hρ : 0 ≤ ρ) {x : V}
    (hx : r ≤ |‖x‖ - ρ|) : radXi M ρ x = 0 := by
  unfold radXi
  refine integral_eq_zero_of_ae ?_
  have h0 : ∀ᵐ y ∂(volume : Measure V), y ≠ 0 := by
    rw [ae_iff]; simp [measure_singleton]
  filter_upwards [h0] with y hy
  have : M (x - sphCtr ρ y) = 0 := by
    by_contra hne
    have h1 := hMs _ hne
    have h2 := abs_norm_sub_norm_le x (sphCtr ρ y)
    rw [norm_sphCtr hρ hy] at h2
    linarith
  simp [this]

lemma continuous_radXi (hMc : Continuous M) (hMb : ∀ z, |M z| ≤ Mb)
    (hki : Integrable (fun y : V => exp (-‖y‖ ^ 2))) : Continuous (radXi M ρ) :=
  continuous_of_dominated (bound := fun y => Mb * exp (-‖y‖ ^ 2))
    (fun x => ((hMc.measurable.comp (measurable_const.sub (measurable_sphCtr ρ))).mul
      (by fun_prop)).aestronglyMeasurable)
    (fun x => ae_of_all _ fun y => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _)]
      exact mul_le_mul_of_nonneg_right (hMb _) (exp_pos _).le)
    (hki.const_mul Mb)
    (ae_of_all _ fun y => (hMc.comp (continuous_id.sub continuous_const)).mul continuous_const)

lemma radXi_isoInvariant (hM : IsoInvariant M) : IsoInvariant (radXi M ρ) := by
  intro g x
  unfold radXi
  rw [← (g.measurePreserving).integral_comp g.toHomeomorph.measurableEmbedding]
  congr 1; funext y
  change M (g x - sphCtr ρ (g y)) * exp (-‖g y‖ ^ 2) = M (x - sphCtr ρ y) * exp (-‖y‖ ^ 2)
  rw [sphCtr_map, ← map_sub, hM, g.norm_map]

/-- **`Ξ̂ = M̂ · J_ρ`** (Fubini). -/
theorem cosFT_radXi (hMc : Continuous M) (hMi : Integrable M) (hMe : ∀ x, M (-x) = M x)
    (hMs : ∀ z, M z ≠ 0 → ‖z‖ < r) (hMb : ∀ z, |M z| ≤ Mb)
    (hki : Integrable (fun y : V => exp (-‖y‖ ^ 2))) (hρ : 0 ≤ ρ) (ω : V) :
    cosFT (radXi M ρ) ω = cosFT M ω * sphAvg ρ ω := by
  have hMb0 : 0 ≤ Mb := (abs_nonneg _).trans (hMb 0)
  set f : V → V → ℝ := fun x y => M (x - sphCtr ρ y) * exp (-‖y‖ ^ 2) * Real.cos ⟪x, ω⟫
  have hf : Integrable (Function.uncurry f) (volume.prod volume) := by
    have hb : Integrable (fun p : V × V => (Metric.ball (0 : V) (ρ + r)).indicator (fun _ => Mb) p.1 *
        exp (-‖p.2‖ ^ 2)) (volume.prod volume) :=
      ((integrableOn_const (measure_ball_lt_top (μ := (volume : Measure V))).ne).integrable_indicator
        measurableSet_ball).mul_prod hki
    refine hb.mono' ((((hMc.measurable.comp (measurable_fst.sub ((measurable_sphCtr ρ).comp measurable_snd))).mul
      (by fun_prop)).mul (by fun_prop))).aestronglyMeasurable (Filter.Eventually.of_forall fun p => ?_)
    obtain ⟨x, y⟩ := p
    change ‖M (x - sphCtr ρ y) * exp (-‖y‖ ^ 2) * Real.cos ⟪x, ω⟫‖ ≤ _
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (exp_pos _)]
    by_cases hne : M (x - sphCtr ρ y) = 0
    · rw [hne, abs_zero, zero_mul, zero_mul]
      exact mul_nonneg (indicator_nonneg (fun _ _ => hMb0) _) (exp_pos _).le
    · have h1 := hMs _ hne
      have h2 : x ∈ Metric.ball (0 : V) (ρ + r) := by
        rw [Metric.mem_ball, dist_zero_right]
        have := norm_le_norm_add_norm_sub' x (sphCtr ρ y)
        linarith [norm_sphCtr_le hρ y, norm_sub_rev x (sphCtr ρ y)]
      rw [indicator_of_mem h2]
      have := abs_cos_le_one ⟪x, ω⟫
      have := hMb (x - sphCtr ρ y)
      have := exp_pos (-‖y‖ ^ 2)
      have : |M (x - sphCtr ρ y)| * exp (-‖y‖ ^ 2) ≤ Mb * exp (-‖y‖ ^ 2) := by nlinarith
      show _ ≤ Mb * exp (-‖y‖ ^ 2)
      calc |M (x - sphCtr ρ y)| * exp (-‖y‖ ^ 2) * |Real.cos ⟪x, ω⟫|
          ≤ |M (x - sphCtr ρ y)| * exp (-‖y‖ ^ 2) * 1 :=
            mul_le_mul_of_nonneg_left (abs_cos_le_one _) (by positivity)
        _ ≤ Mb * exp (-‖y‖ ^ 2) := by linarith
  have hsin : sinFT M ω = 0 := integral_mul_sin_of_even hMe ω
  unfold cosFT radXi
  calc ∫ x, (∫ y, M (x - sphCtr ρ y) * exp (-‖y‖ ^ 2)) * Real.cos ⟪x, ω⟫
      = ∫ x, ∫ y, f x y := by
        congr 1; funext x; rw [← integral_mul_const]
    _ = ∫ y, ∫ x, f x y := integral_integral_swap hf
    _ = ∫ y, (∫ x, M x * Real.cos ⟪x, ω⟫) * (exp (-‖y‖ ^ 2) * Real.cos ⟪sphCtr ρ y, ω⟫) := by
        congr 1; funext y
        have h := integral_comp_shift_mul_cos hMi one_pos (sphCtr ρ y) ω
        simp only [inv_one, one_smul, one_pow, one_mul] at h
        rw [hsin, mul_zero, sub_zero] at h
        have e : (∫ x, f x y) = exp (-‖y‖ ^ 2) * ∫ x, M (x - sphCtr ρ y) * Real.cos ⟪x, ω⟫ := by
          rw [← integral_const_mul]; congr 1; funext x; simp only [f]; ring
        rw [e, h, cosFT]; ring
    _ = (∫ x, M x * Real.cos ⟪x, ω⟫) * sphAvg ρ ω := by rw [sphAvg, integral_const_mul]

/-- `(1+ρt)^{-a} ≤ m^a (1+t)^{-a}` with `m = max 1 ρ⁻¹`. -/
lemma one_add_mul_rpow_neg_le {ρ t a : ℝ} (hρ : 0 < ρ) (ht : 0 ≤ t) (ha : 0 ≤ a) :
    (1 + ρ * t) ^ (-a) ≤ (max 1 ρ⁻¹) ^ a * (1 + t) ^ (-a) := by
  set m := max 1 ρ⁻¹
  have hm1 : 1 ≤ m := le_max_left _ _
  have hmρ : 1 ≤ m * ρ := by
    have := le_max_right 1 ρ⁻¹
    calc (1 : ℝ) = ρ⁻¹ * ρ := (inv_mul_cancel₀ hρ.ne').symm
      _ ≤ m * ρ := mul_le_mul_of_nonneg_right this hρ.le
  have hle : 1 + t ≤ m * (1 + ρ * t) := by nlinarith
  have hX : 0 < (1 + ρ * t) ^ a := by positivity
  have hY : 0 < (1 + t) ^ a := by positivity
  have h : (1 + t) ^ a ≤ m ^ a * (1 + ρ * t) ^ a := by
    rw [← mul_rpow (by positivity) (by positivity)]; exact rpow_le_rpow (by positivity) hle ha
  rw [rpow_neg (by positivity), rpow_neg (by positivity), ← div_eq_mul_inv, le_div_iff₀ hY,
    inv_mul_eq_div, div_le_iff₀ hX]
  exact h

/-- **A radial kernel for Proposition `prop:oscill`** (`dim V = k + 2 ≥ 2`, `2β > n`, `0 ≤ γ ≤ n/2`,
`0 < R₁ < R₂`): continuous, integrable, radial, vanishing outside `R₁ < |x| < R₂`, with
`|Ξ̂| ≤ K(1+|ω|)^{-2β-γ}` and `∫ Ξ̂² (1+|ω|)^{4β} = ∞`. -/
theorem exists_radial_oscill_kernel {k : ℕ} (hk : Module.finrank ℝ V = k + 2) {β γ R₁ R₂ : ℝ}
    (hβ : (Module.finrank ℝ V : ℝ) < 2 * β) (hγ : 0 ≤ γ) (hγn : 2 * γ ≤ Module.finrank ℝ V)
    (hR₁ : 0 < R₁) (hR₁₂ : R₁ < R₂) :
    ∃ Ξ : V → ℝ, Continuous Ξ ∧ Integrable Ξ ∧ (∀ x y, ‖x‖ = ‖y‖ → Ξ x = Ξ y) ∧
      (∀ x, Ξ x ≠ 0 → R₁ < ‖x‖ ∧ ‖x‖ < R₂) ∧
      ∃ K, 0 ≤ K ∧ (∀ ω, |cosFT Ξ ω| ≤ K * (1 + ‖ω‖) ^ (-(2 * β + γ))) ∧
        ¬ Integrable (fun ω : V => cosFT Ξ ω ^ 2 * ((1 + ‖ω‖) ^ (2 * β)) ^ 2) := by
  have : Nontrivial V := Module.nontrivial_of_finrank_pos (by rw [hk]; omega)
  have hn : (Module.finrank ℝ V : ℝ) = k + 2 := by rw [hk]; push_cast; ring
  set ρ := (R₁ + R₂) / 2
  set r := (R₂ - R₁) / 2
  have hρ : 0 < ρ := by simp only [ρ]; linarith
  have hr : 0 < r := by simp only [r]; linarith
  set α := 2 * β + 1 / 2
  have hα : (Module.finrank ℝ V : ℝ) < α := by simp only [α]; linarith
  have hα1 : 1 ≤ α := by simp only [α]; linarith
  obtain ⟨B, hb, hBi⟩ := exists_radial_oscBump (V := V) hr
  set M := oscXi B α (0 : V)
  have hMc : Continuous M := continuous_oscXi hb hα
  have hMi : Integrable M := integrable_oscXi hb hα
  have hMe : ∀ x, M (-x) = M x := oscXi_even hb
  have hMs : ∀ z, M z ≠ 0 → ‖z‖ < r := fun z hz => by
    by_contra hc; push Not at hc
    exact hz (oscXi_eq_zero hb (by simpa using hc) (by simpa using hc))
  have hMI : IsoInvariant M := oscXi_zero_isoInvariant hBi
  obtain ⟨Mb, hMb⟩ : ∃ Mb, ∀ z, |M z| ≤ Mb := by
    have hs : HasCompactSupport M := by
      refine HasCompactSupport.intro (isCompact_closedBall (0 : V) r) fun x hx => ?_
      rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx
      by_contra hne; exact absurd (hMs x hne) (not_lt.2 hx.le)
    obtain ⟨Mb, hMb⟩ := hMc.bounded_above_of_compact_support hs
    exact ⟨Mb, fun x => by simpa [Real.norm_eq_abs] using hMb x⟩
  have hki := integrable_exp_neg_norm_sq_of_finrank hk
  have hcosM : ∀ ω, cosFT M ω = 2 * oscG B α ω := fun ω => by
    rw [cosFT_oscXi hb hα]; simp
  obtain ⟨C, hC, hJ⟩ := sphAvg_eq (V := V) hk
  obtain ⟨CG, hCG0, hCG⟩ := abs_oscG_le (α := α) hb hα1
  obtain ⟨cG, hcG, hcG'⟩ := oscG_ge (α := α) hb hα1
  obtain ⟨CJ, hCJ0, hCJ⟩ := abs_sphJ_le k
  set Ξ := radXi M ρ
  have hFT : ∀ ω, cosFT Ξ ω = 2 * oscG B α ω * (C * sphJ k (ρ * ‖ω‖)) := fun ω => by
    rw [cosFT_radXi hMc hMi hMe hMs hMb hki hρ.le, hcosM, hJ]
  have hzero : ∀ x : V, r ≤ |‖x‖ - ρ| → Ξ x = 0 := fun x hx => radXi_eq_zero hMs hρ.le hx
  have hsupp : ∀ x, Ξ x ≠ 0 → R₁ < ‖x‖ ∧ ‖x‖ < R₂ := by
    intro x hx
    by_contra hc
    apply hx (hzero x _)
    rcases not_and_or.1 hc with h | h
    · push Not at h; rw [abs_sub_comm]; exact le_abs.2 (Or.inl (by simp only [r, ρ]; linarith))
    · push Not at h; exact le_abs.2 (Or.inl (by simp only [r, ρ]; linarith))
  have hΞc : Continuous Ξ := continuous_radXi hMc hMb hki
  refine ⟨Ξ, hΞc, ?_, fun x y h => (radXi_isoInvariant hMI).eq_of_norm_eq h, hsupp, ?_⟩
  · refine hΞc.integrable_of_hasCompactSupport
      (HasCompactSupport.intro (isCompact_closedBall (0 : V) R₂) fun x hx => ?_)
    rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx
    by_contra hne; linarith [(hsupp x hne).2]
  set a := sphA k
  have ha : 0 ≤ a := by simp only [a, sphA]; positivity
  set m := max 1 ρ⁻¹
  refine ⟨2 * CG * C * CJ * m ^ a, by positivity, fun ω => ?_, ?_⟩
  · -- upper bound
    set t := ‖ω‖
    have ht : 0 ≤ t := norm_nonneg ω
    have hG := hCG ω
    have hj := (hCJ (ρ * t) (by positivity)).trans
      (mul_le_mul_of_nonneg_left (one_add_mul_rpow_neg_le hρ ht ha) hCJ0)
    have hexp : (1 + t) ^ (-α) * (1 + t) ^ (-a) ≤ (1 + t) ^ (-(2 * β + γ)) := by
      rw [← rpow_add (by positivity)]
      refine rpow_le_rpow_of_exponent_le (by linarith) ?_
      simp only [α, a, sphA]; rw [hn] at hγn; linarith
    rw [hFT, abs_mul, abs_mul, abs_mul, abs_of_pos hC, abs_two]
    have hA : 0 ≤ (1 + t) ^ (-α) := by positivity
    have hB : 0 ≤ (1 + t) ^ (-a) := by positivity
    calc 2 * |oscG B α ω| * (C * |sphJ k (ρ * t)|)
        ≤ 2 * (CG * (1 + t) ^ (-α)) * (C * (CJ * (m ^ a * (1 + t) ^ (-a)))) := by gcongr
      _ = 2 * CG * C * CJ * m ^ a * ((1 + t) ^ (-α) * (1 + t) ^ (-a)) := by ring
      _ ≤ 2 * CG * C * CJ * m ^ a * (1 + t) ^ (-(2 * β + γ)) :=
          mul_le_mul_of_nonneg_left hexp (by positivity)
  · -- divergence
    intro hI
    set κ := 2 * cG ^ 2 * C ^ 2
    have hκ : 0 < κ := mul_pos (mul_pos two_pos (pow_pos hcG 2)) (pow_pos hC 2)
    set h : ℝ → ℝ := (Ioi (1 : ℝ)).indicator (fun t => κ * t⁻¹ * sphJ k (ρ * t) ^ 2)
    have h0 : ∀ t, 0 ≤ h t := fun t => indicator_nonneg (fun t ht => mul_nonneg (mul_nonneg hκ.le
      (inv_nonneg.2 (le_of_lt (lt_trans one_pos ht)))) (sq_nonneg _)) t
    have hle : ∀ ω : V, h ‖ω‖ ≤ cosFT Ξ ω ^ 2 * ((1 + ‖ω‖) ^ (2 * β)) ^ 2 := by
      intro ω
      set t := ‖ω‖
      by_cases ht : t ∈ Ioi (1 : ℝ)
      · have ht1 : 1 < t := ht
        rw [show h t = κ * t⁻¹ * sphJ k (ρ * t) ^ 2 from indicator_of_mem ht _, hFT]
        set W := (1 + t) ^ (2 * β)
        set G := oscG B α ω
        have hW : 0 ≤ W := by positivity
        have hP : (1 + t) ^ (-α) * W = (1 + t) ^ (-(1 / 2 : ℝ)) := by
          rw [← rpow_add (by positivity)]; congr 1; simp only [α]; ring
        have hP2 : ((1 + t) ^ (-(1 / 2 : ℝ))) ^ 2 = (1 + t)⁻¹ := by
          rw [← rpow_natCast, ← rpow_mul (by positivity)]; norm_num [rpow_neg_one]
        have hGW : cG * (1 + t) ^ (-(1 / 2 : ℝ)) ≤ G * W := by
          rw [← hP, ← mul_assoc]; exact mul_le_mul_of_nonneg_right (hcG' ω) hW
        have hGW2 : cG ^ 2 * (1 + t)⁻¹ ≤ (G * W) ^ 2 := by
          rw [← hP2, ← mul_pow]; exact pow_le_pow_left₀ (by positivity) hGW 2
        have hinv : t⁻¹ / 2 ≤ (1 + t)⁻¹ := by
          have : (2 * t)⁻¹ ≤ (1 + t)⁻¹ := inv_anti₀ (by positivity) (by linarith)
          calc t⁻¹ / 2 = (2 * t)⁻¹ := by ring
            _ ≤ _ := this
        have hj2 := sq_nonneg (sphJ k (ρ * t))
        calc κ * t⁻¹ * sphJ k (ρ * t) ^ 2 = 4 * C ^ 2 * sphJ k (ρ * t) ^ 2 * (cG ^ 2 * (t⁻¹ / 2)) := by
              simp only [κ]; ring
          _ ≤ 4 * C ^ 2 * sphJ k (ρ * t) ^ 2 * (G * W) ^ 2 := by
              refine mul_le_mul_of_nonneg_left (hGW2.trans' ?_) (by positivity)
              exact mul_le_mul_of_nonneg_left hinv (by positivity)
          _ = (2 * G * (C * sphJ k (ρ * t))) ^ 2 * W ^ 2 := by ring
      · rw [show h t = 0 from indicator_of_notMem ht _]; positivity
    have hmeas : Measurable h :=
      ((measurable_const.mul measurable_inv).mul
        (((continuous_sphJ k).measurable.comp (measurable_const.mul measurable_id)).pow_const 2)).indicator
        measurableSet_Ioi
    have hInt : Integrable (fun ω : V => h ‖ω‖) :=
      hI.mono' (hmeas.comp measurable_norm).aestronglyMeasurable
        (Filter.Eventually.of_forall fun ω => by
          rw [Real.norm_eq_abs, abs_of_nonneg (h0 _)]; exact hle ω)
    have h1 := ((integrable_fun_norm_addHaar (volume : Measure V)).1 hInt).mono_set
      (Ioi_subset_Ioi zero_le_one)
    rw [hk, show k + 2 - 1 = k + 1 from rfl] at h1
    apply not_integrableOn_sphJ_sq k hρ
    refine IntegrableOn.congr_fun (Integrable.const_mul h1 κ⁻¹) (fun t ht => ?_) measurableSet_Ioi
    have ht0 : t ≠ 0 := (lt_trans one_pos ht).ne'
    simp only [h, indicator_of_mem ht, smul_eq_mul]
    field_simp
    ring

end GaussianLean

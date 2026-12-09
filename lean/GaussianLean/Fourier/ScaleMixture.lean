import Mathlib
import GaussianLean.Fourier.OscillatingKernel

/-!
# The scale mixture `Ξ(x) = ∫₀¹ λ^{α-1-n} (B(λ⁻¹(x-a)) + B(λ⁻¹(x+a))) dλ`

See `GaussianLean/Fourier/OscillatingKernel.lean` for the overview. Here `n = dim V`, `B` satisfies `OscBump B ρ`.

* `continuous_oscXi`, `oscXi_even`, `oscXi_eq_zero`, `integrable_oscXi`;
* `cosFT_oscXi`: `Ξ̂(ω) = 2 cos⟪a,ω⟫ G(ω)`, `G(ω) = ∫₀¹ λ^{α-1} B̂(λω) dλ`;
* `abs_oscG_le`: `|G(ω)| ≤ (C/α)(1+|ω|)^{-α}`; `oscG_ge`: `G(ω) ≥ c (1+|ω|)^{-α}`.
-/

open Real MeasureTheory Set
open scoped RealInnerProductSpace

set_option linter.unusedSectionVars false

noncomputable section

namespace GaussianLean

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

local notation "nV" => (Module.finrank ℝ V : ℝ)

lemma integrableOn_rpow_Ioc {p : ℝ} (hp : -1 < p) : IntegrableOn (fun l : ℝ => l ^ p) (Ioc 0 1) :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1 (intervalIntegral.intervalIntegrable_rpow' hp)

/-- `∫ h(λ⁻¹(x - b)) dx = λ^n ∫ h`. -/
lemma integral_comp_shift (h : V → ℝ) {l : ℝ} (hl : 0 < l) (b : V) :
    ∫ x, h (l⁻¹ • (x - b)) = l ^ Module.finrank ℝ V * ∫ x, h x := by
  rw [integral_sub_right_eq_self (fun y => h (l⁻¹ • y)) b,
    Measure.integral_comp_inv_smul_of_nonneg (volume : Measure V) h hl.le, smul_eq_mul]

variable (B : V → ℝ) (α : ℝ) (a : V)

/-- The integrand `λ^{α-1-n} (B(λ⁻¹(x-a)) + B(λ⁻¹(x+a)))`. -/
def oscF (l : ℝ) (x : V) : ℝ := l ^ (α - 1 - nV) * (B (l⁻¹ • (x - a)) + B (l⁻¹ • (x + a)))

/-- The kernel `Ξ(x) = ∫₀¹ λ^{α-1-n} (B(λ⁻¹(x-a)) + B(λ⁻¹(x+a))) dλ`. -/
def oscXi (x : V) : ℝ := ∫ l in Ioc (0 : ℝ) 1, oscF B α a l x

/-- The radial profile `G(ω) = ∫₀¹ λ^{α-1} B̂(λω) dλ`. -/
def oscG (ω : V) : ℝ := ∫ l in Ioc (0 : ℝ) 1, l ^ (α - 1) * cosFT B (l • ω)

variable {B α a} {ρ : ℝ}

lemma measurable_oscF (hB : Continuous B) : Measurable (fun q : ℝ × V => oscF B α a q.1 q.2) := by
  have hBm : Measurable B := hB.measurable
  unfold oscF
  fun_prop

lemma abs_oscF_le {M : ℝ} (hM : ∀ x, |B x| ≤ M) {l : ℝ} (hl : 0 < l) (x : V) :
    |oscF B α a l x| ≤ l ^ (α - 1 - nV) * (2 * M) := by
  unfold oscF
  rw [abs_mul, abs_of_pos (rpow_pos_of_pos hl _)]
  refine mul_le_mul_of_nonneg_left ?_ (rpow_pos_of_pos hl _).le
  refine (abs_add_le _ _).trans ?_
  linarith [hM (l⁻¹ • (x - a)), hM (l⁻¹ • (x + a))]

theorem continuous_oscXi (hb : OscBump B ρ) (hα : nV < α) : Continuous (oscXi B α a) := by
  obtain ⟨M, hM⟩ := hb.bdd
  unfold oscXi
  refine continuous_of_dominated (bound := fun l => l ^ (α - 1 - nV) * (2 * M)) (fun x => ?_)
    (fun x => ?_) ?_ ?_
  · exact ((measurable_oscF hb.cont).comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
  · refine ae_restrict_of_forall_mem measurableSet_Ioc fun l hl => ?_
    rw [Real.norm_eq_abs]; exact abs_oscF_le hM hl.1 x
  · exact (integrableOn_rpow_Ioc (by linarith)).mul_const _
  · refine Filter.Eventually.of_forall fun l => ?_
    have := hb.cont
    unfold oscF
    fun_prop

theorem oscXi_even (hb : OscBump B ρ) (x : V) : oscXi B α a (-x) = oscXi B α a x := by
  unfold oscXi oscF
  congr 1; funext l
  rw [show -x - a = -(x + a) by abel, show -x + a = -(x - a) by abel, smul_neg, smul_neg, hb.even,
    hb.even, add_comm (B _)]

theorem oscXi_eq_zero (hb : OscBump B ρ) {x : V} (h1 : ρ ≤ ‖x - a‖) (h2 : ρ ≤ ‖x + a‖) :
    oscXi B α a x = 0 := by
  unfold oscXi
  refine setIntegral_eq_zero_of_forall_eq_zero fun l hl => ?_
  have hz : ∀ y : V, ρ ≤ ‖y‖ → B (l⁻¹ • y) = 0 := by
    intro y hy
    by_contra hne
    have := hb.supp _ hne
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hl.1] at this
    have h1l : 1 ≤ l⁻¹ := one_le_inv_iff₀.2 ⟨hl.1, hl.2⟩
    nlinarith [norm_nonneg y]
  unfold oscF
  rw [hz _ h1, hz _ h2]; ring

theorem integrable_oscXi (hb : OscBump B ρ) (hα : nV < α) : Integrable (oscXi B α a) := by
  refine (continuous_oscXi hb hα).integrable_of_hasCompactSupport ?_
  refine HasCompactSupport.intro (isCompact_closedBall (0 : V) (‖a‖ + ρ)) fun x hx => ?_
  rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx
  apply oscXi_eq_zero hb
  · have := norm_sub_norm_le x a; linarith
  · have := norm_sub_norm_le x (-a); rw [sub_neg_eq_add, norm_neg] at this; linarith

/-- The cosine transform of one slice: `∫ oscF(λ, x) cos⟪x,ω⟫ dx = 2 cos⟪a,ω⟫ λ^{α-1} B̂(λω)`. -/
lemma integral_oscF_mul_cos (hb : OscBump B ρ) {l : ℝ} (hl : 0 < l) (ω : V) :
    ∫ x, oscF B α a l x * Real.cos ⟪x, ω⟫ =
      2 * Real.cos ⟪a, ω⟫ * (l ^ (α - 1) * cosFT B (l • ω)) := by
  unfold oscF
  simp_rw [mul_assoc]
  rw [integral_const_mul]
  simp_rw [← mul_assoc]
  rw [integral_shift_pair_mul_cos hb.integrable hl a ω]
  have e : l ^ (α - 1 - nV) * l ^ Module.finrank ℝ V = l ^ (α - 1) := by
    rw [← rpow_natCast, ← rpow_add hl]; congr 1; ring
  calc l ^ (α - 1 - nV) * (2 * l ^ Module.finrank ℝ V * Real.cos ⟪a, ω⟫ * cosFT B (l • ω))
      = 2 * Real.cos ⟪a, ω⟫ * ((l ^ (α - 1 - nV) * l ^ Module.finrank ℝ V) * cosFT B (l • ω)) := by ring
    _ = _ := by rw [e]; ring

lemma integral_abs_oscF_le (hb : OscBump B ρ) {l : ℝ} (hl : 0 < l) :
    ∫ x, |oscF B α a l x| ≤ l ^ (α - 1) * (2 * ∫ x, |B x|) := by
  have hi : ∀ b : V, Integrable (fun x => |B (l⁻¹ • (x - b))|) :=
    fun b => ((hb.integrable.comp_smul (inv_ne_zero hl.ne')).comp_sub_right b).abs
  have hle : ∀ x, |oscF B α a l x| ≤
      l ^ (α - 1 - nV) * (|B (l⁻¹ • (x - a))| + |B (l⁻¹ • (x - -a))|) := by
    intro x
    unfold oscF
    rw [abs_mul, abs_of_pos (rpow_pos_of_pos hl _), sub_neg_eq_add]
    exact mul_le_mul_of_nonneg_left (abs_add_le _ _) (rpow_pos_of_pos hl _).le
  have hint : Integrable (fun x => l ^ (α - 1 - nV) * (|B (l⁻¹ • (x - a))| + |B (l⁻¹ • (x - -a))|)) :=
    ((hi a).add (hi (-a))).const_mul _
  refine (integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => abs_nonneg _) hint
    (Filter.Eventually.of_forall hle)).trans (le_of_eq ?_)
  rw [integral_const_mul, integral_add (hi a) (hi (-a)),
    integral_comp_shift (fun y => |B y|) hl a, integral_comp_shift (fun y => |B y|) hl (-a)]
  have e : l ^ (α - 1 - nV) * l ^ Module.finrank ℝ V = l ^ (α - 1) := by
    rw [← rpow_natCast, ← rpow_add hl]; congr 1; ring
  calc l ^ (α - 1 - nV) * ((l ^ Module.finrank ℝ V * ∫ x, |B x|) + l ^ Module.finrank ℝ V * ∫ x, |B x|)
      = (l ^ (α - 1 - nV) * l ^ Module.finrank ℝ V) * (2 * ∫ x, |B x|) := by ring
    _ = _ := by rw [e]

/-- **`Ξ̂(ω) = 2 cos⟪a,ω⟫ G(ω)`** (Fubini). -/
theorem cosFT_oscXi (hb : OscBump B ρ) (hα : nV < α) (ω : V) :
    cosFT (oscXi B α a) ω = 2 * Real.cos ⟪a, ω⟫ * oscG B α ω := by
  set μ : Measure ℝ := volume.restrict (Ioc (0 : ℝ) 1)
  set f : ℝ → V → ℝ := fun l x => oscF B α a l x * Real.cos ⟪x, ω⟫
  have hfm : AEStronglyMeasurable (Function.uncurry f) (μ.prod volume) := by
    have h1 := measurable_oscF (α := α) (a := a) hb.cont
    have : Measurable (Function.uncurry f) := by
      change Measurable (fun q : ℝ × V => oscF B α a q.1 q.2 * Real.cos ⟪q.2, ω⟫)
      exact h1.mul (by fun_prop)
    exact this.aestronglyMeasurable
  have hprod : Integrable (Function.uncurry f) (μ.prod volume) := by
    rw [integrable_prod_iff hfm]
    constructor
    · refine ae_restrict_of_forall_mem measurableSet_Ioc fun l hl => ?_
      have hi : ∀ b : V, Integrable (fun x => B (l⁻¹ • (x - b))) :=
        fun b => (hb.integrable.comp_smul (inv_ne_zero hl.1.ne')).comp_sub_right b
      have : Integrable (fun x => oscF B α a l x) := by
        unfold oscF
        exact ((hi a).add (by simpa [sub_neg_eq_add] using hi (-a))).const_mul _
      exact os_integrable_mul_cos' this ω
    · refine Integrable.mono' ((integrableOn_rpow_Ioc (p := α - 1) (by linarith)).mul_const
        (2 * ∫ x, |B x|)) hfm.norm.integral_prod_right' ?_
      refine ae_restrict_of_forall_mem measurableSet_Ioc fun l hl => ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      refine le_trans (integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
        ?_ (Filter.Eventually.of_forall fun x => ?_)) (integral_abs_oscF_le (a := a) hb hl.1)
      · have hi : ∀ b : V, Integrable (fun x => B (l⁻¹ • (x - b))) :=
          fun b => (hb.integrable.comp_smul (inv_ne_zero hl.1.ne')).comp_sub_right b
        have : Integrable (fun x => oscF B α a l x) := by
          unfold oscF
          exact ((hi a).add (by simpa [sub_neg_eq_add] using hi (-a))).const_mul _
        exact this.abs
      · show ‖oscF B α a l x * Real.cos ⟪x, ω⟫‖ ≤ |oscF B α a l x|
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)
  have hswap := integral_integral_swap hprod
  unfold cosFT oscXi
  simp_rw [← integral_mul_const]
  change ∫ x, ∫ l, f l x ∂μ = _
  rw [← hswap]
  unfold oscG
  rw [← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioc fun l hl => ?_
  exact integral_oscF_mul_cos hb hl.1 ω

/-- The exact primitive: `∫₀¹ λ^{α-1}(1+λρ)^{-α-1} dλ = (1+ρ)^{-α}/α`. -/
lemma integral_rpow_mul_one_add_rpow {α ρ : ℝ} (hα : 1 ≤ α) (hρ : 0 ≤ ρ) :
    ∫ l in (0 : ℝ)..1, l ^ (α - 1) * (1 + l * ρ) ^ (-(α + 1)) = (1 + ρ) ^ (-α) / α := by
  have hα0 : 0 < α := by linarith
  set F : ℝ → ℝ := fun l => (l / (1 + l * ρ)) ^ α / α
  have hpos : ∀ l, 0 ≤ l → 0 < 1 + l * ρ := fun l hl => by nlinarith
  have hderiv : ∀ l ∈ Ioo (0 : ℝ) 1, HasDerivAt F (l ^ (α - 1) * (1 + l * ρ) ^ (-(α + 1))) l := by
    intro l hl
    have hp := hpos l hl.1.le
    have h1 : HasDerivAt (fun l : ℝ => l / (1 + l * ρ)) (1 / (1 + l * ρ) ^ 2) l := by
      have := (hasDerivAt_id' l).div (((hasDerivAt_id' l).mul_const ρ).const_add 1) hp.ne'
      convert this using 1
      field_simp; ring
    have h2 := (h1.rpow_const (p := α) (Or.inl (div_pos hl.1 hp).ne')).div_const α
    convert h2 using 1
    rw [div_rpow hl.1.le hp.le, sub_eq_add_neg, rpow_add hp, rpow_neg hp.le, rpow_neg hp.le,
      rpow_add hp, rpow_one]
    field_simp
  have hcont : ContinuousOn F (Icc 0 1) := by
    refine (ContinuousOn.rpow_const ?_ fun _ _ => Or.inr hα0.le).div_const _
    exact continuousOn_id.div (continuous_const.add (continuous_id.mul continuous_const)).continuousOn
      fun l hl => (hpos l hl.1).ne'
  have hint : IntervalIntegrable (fun l : ℝ => l ^ (α - 1) * (1 + l * ρ) ^ (-(α + 1))) volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le zero_le_one]
    refine ContinuousOn.mul (ContinuousOn.rpow_const continuousOn_id fun _ _ => Or.inr (by linarith)) ?_
    exact ContinuousOn.rpow_const (continuous_const.add (continuous_id.mul continuous_const)).continuousOn
      fun l hl => Or.inl (hpos l hl.1).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hcont hderiv hint]
  simp only [F, zero_div, zero_rpow hα0.ne', one_mul, div_rpow zero_le_one (by linarith : (0:ℝ) ≤ 1 + ρ),
    one_rpow, sub_zero]
  rw [rpow_neg (by linarith)]; ring

lemma integrableOn_rpow_mul_one_add_rpow {α ρ : ℝ} (hα : 1 ≤ α) (hρ : 0 ≤ ρ) :
    IntegrableOn (fun l : ℝ => l ^ (α - 1) * (1 + l * ρ) ^ (-(α + 1))) (Ioc 0 1) := by
  have hpos : ∀ l : ℝ, 0 ≤ l → 0 < 1 + l * ρ := fun l hl => by nlinarith
  refine (ContinuousOn.integrableOn_Icc ?_).mono_set Ioc_subset_Icc_self
  refine ContinuousOn.mul (ContinuousOn.rpow_const continuousOn_id fun _ _ => Or.inr (by linarith)) ?_
  exact ContinuousOn.rpow_const (continuous_const.add (continuous_id.mul continuous_const)).continuousOn
    fun l hl => Or.inl (hpos l hl.1).ne'

lemma integrableOn_oscG (hb : OscBump B ρ) (hα1 : 1 ≤ α) (ω : V) :
    IntegrableOn (fun l : ℝ => l ^ (α - 1) * cosFT B (l • ω)) (Ioc 0 1) := by
  refine (ContinuousOn.integrableOn_Icc ?_).mono_set Ioc_subset_Icc_self
  refine ContinuousOn.mul (ContinuousOn.rpow_const continuousOn_id fun _ _ => Or.inr (by linarith)) ?_
  exact (hb.ft_cont.comp (continuous_id.smul continuous_const)).continuousOn

/-- **Upper bound**: `|G(ω)| ≤ (C/α)(1+|ω|)^{-α}`. -/
theorem abs_oscG_le (hb : OscBump B ρ) (hα1 : 1 ≤ α) :
    ∃ C, 0 ≤ C ∧ ∀ ω : V, |oscG B α ω| ≤ C * (1 + ‖ω‖) ^ (-α) := by
  obtain ⟨C, hC⟩ := hb.ft_decay (α + 1)
  have hC0 : 0 ≤ C := by
    have := (abs_nonneg _).trans (hC 0); simpa using this
  refine ⟨C / α, div_nonneg hC0 (by linarith), fun ω => ?_⟩
  have hint := (integrableOn_rpow_mul_one_add_rpow hα1 (norm_nonneg ω)).const_mul C
  have hval := integral_rpow_mul_one_add_rpow hα1 (norm_nonneg ω)
  rw [intervalIntegral.integral_of_le zero_le_one] at hval
  unfold oscG
  refine (abs_integral_le_integral_abs).trans ?_
  refine (setIntegral_mono_on (integrableOn_oscG hb hα1 ω).abs hint measurableSet_Ioc
    fun l hl => ?_).trans (le_of_eq ?_)
  · rw [abs_mul, abs_of_pos (rpow_pos_of_pos hl.1 _), mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (rpow_pos_of_pos hl.1 _).le
    have := hC (l • ω)
    rwa [norm_smul, Real.norm_eq_abs, abs_of_pos hl.1] at this
  · rw [integral_const_mul, hval]; ring

/-- **Lower bound**: `G(ω) ≥ c (1+|ω|)^{-α}`, from `B̂ ≥ 0` and `B̂ > 0` near `0`. -/
theorem oscG_ge (hb : OscBump B ρ) (hα1 : 1 ≤ α) :
    ∃ c, 0 < c ∧ ∀ ω : V, c * (1 + ‖ω‖) ^ (-α) ≤ oscG B α ω := by
  have hα0 : 0 < α := by linarith
  set c0 := cosFT B 0 / 2
  have hc0 : 0 < c0 := by have := hb.ft_pos0; positivity
  have hev : ∀ᶠ v in nhds (0 : V), c0 < cosFT B v :=
    continuousAt_const.eventually_lt hb.ft_cont.continuousAt (by simp only [c0]; linarith [hb.ft_pos0])
  obtain ⟨δ', hδ', hball⟩ := Metric.eventually_nhds_iff.1 hev
  set δ := min δ' 1
  have hδ : 0 < δ := lt_min hδ' one_pos
  have hδ1 : δ ≤ 1 := min_le_right _ _
  refine ⟨c0 * δ ^ α / α, by positivity, fun ω => ?_⟩
  set r := ‖ω‖
  have hr : 0 ≤ r := norm_nonneg ω
  set t := δ / (δ + r)
  have ht0 : 0 < t := by positivity
  have ht1 : t ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  have hsub : Ioc (0 : ℝ) t ⊆ Ioc 0 1 := Ioc_subset_Ioc_right ht1
  have hG := integrableOn_oscG hb hα1 ω
  have h1 : ∫ l in Ioc (0 : ℝ) t, l ^ (α - 1) * cosFT B (l • ω) ≤ oscG B α ω := by
    unfold oscG
    refine setIntegral_mono_set hG ?_ (Filter.Eventually.of_forall hsub)
    refine ae_restrict_of_forall_mem measurableSet_Ioc fun l hl => ?_
    exact mul_nonneg (rpow_pos_of_pos hl.1 _).le (hb.ft_nonneg _)
  have h2 : ∫ l in Ioc (0 : ℝ) t, c0 * l ^ (α - 1) ≤ ∫ l in Ioc (0 : ℝ) t, l ^ (α - 1) * cosFT B (l • ω) := by
    refine setIntegral_mono_on ?_ (hG.mono_set hsub) measurableSet_Ioc fun l hl => ?_
    · exact ((integrableOn_rpow_Ioc (p := α - 1) (by linarith)).mono_set hsub).const_mul c0
    · rw [mul_comm]
      refine mul_le_mul_of_nonneg_left (hball ?_).le (rpow_pos_of_pos hl.1 _).le
      rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hl.1]
      calc l * r ≤ t * r := mul_le_mul_of_nonneg_right hl.2 hr
        _ = δ * (r / (δ + r)) := by rw [div_mul_eq_mul_div, mul_div_assoc]
        _ < δ * 1 := by
          refine mul_lt_mul_of_pos_left ?_ hδ
          rw [div_lt_one (by positivity)]; linarith
        _ ≤ δ' := by rw [mul_one]; exact min_le_left _ _
  have h3 : ∫ l in Ioc (0 : ℝ) t, c0 * l ^ (α - 1) = c0 * (t ^ α / α) := by
    rw [integral_const_mul, ← intervalIntegral.integral_of_le ht0.le,
      integral_rpow (Or.inl (by linarith))]
    rw [sub_add_cancel, zero_rpow hα0.ne', sub_zero]
  have h4 : δ ^ α * (1 + r) ^ (-α) ≤ t ^ α := by
    rw [div_rpow hδ.le (by positivity), div_eq_mul_inv, ← rpow_neg (by positivity)]
    exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_nonpos (by positivity) (by linarith)
      (by linarith)) (by positivity)
  calc c0 * δ ^ α / α * (1 + r) ^ (-α) = c0 * (δ ^ α * (1 + r) ^ (-α) / α) := by ring
    _ ≤ c0 * (t ^ α / α) := by gcongr
    _ ≤ oscG B α ω := by rw [← h3]; exact h2.trans h1

/-- **The oscillating kernel.** For `α > n`, `α ≥ 1`, `a ∈ V` and `r > 0` there is a continuous, even, integrable
`Ξ`, vanishing outside `B(a,r) ∪ B(-a,r)`, with `Ξ̂(ω) = 2 cos⟪a,ω⟫ G(ω)` and
`c (1+|ω|)^{-α} ≤ G(ω) ≤ C (1+|ω|)^{-α}`. -/
theorem exists_oscill_kernel {α : ℝ} (hα : nV < α) (hα1 : 1 ≤ α) (a : V) {r : ℝ} (hr : 0 < r) :
    ∃ Ξ : V → ℝ, Continuous Ξ ∧ Integrable Ξ ∧ (∀ x, Ξ (-x) = Ξ x) ∧
      (∀ x, Ξ x ≠ 0 → ‖x - a‖ < r ∨ ‖x + a‖ < r) ∧
      ∃ G : V → ℝ, (∀ ω, cosFT Ξ ω = 2 * Real.cos ⟪a, ω⟫ * G ω) ∧
        ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ ω, c * (1 + ‖ω‖) ^ (-α) ≤ G ω ∧ G ω ≤ C * (1 + ‖ω‖) ^ (-α) := by
  obtain ⟨B, hb⟩ := exists_oscBump (V := V) hr
  obtain ⟨C, hC0, hC⟩ := abs_oscG_le (α := α) hb hα1
  obtain ⟨c, hc0, hc⟩ := oscG_ge (α := α) hb hα1
  refine ⟨oscXi B α a, continuous_oscXi hb hα, integrable_oscXi hb hα, oscXi_even hb, fun x hx => ?_,
    oscG B α, cosFT_oscXi hb hα, c, C, hc0, hC0, fun ω => ⟨hc ω, (le_abs_self _).trans (hC ω)⟩⟩
  by_contra h
  push Not at h
  exact hx (oscXi_eq_zero hb h.1 h.2)

end GaussianLean

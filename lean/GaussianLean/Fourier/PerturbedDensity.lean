import Mathlib
import GaussianLean.Fourier.ScaleMixture
import GaussianLean.Fourier.OscillatingDivergence

/-!
# The perturbed spectral density `f' = f + ε (2π)^{-n} Ξ̂` (Proposition `prop:oscill`, items 1–2)

General layer: `f` with `c (1+|ω|)^{-2β} ≤ f ≤ C (1+|ω|)^{-2β}`, `2β > n`, and a continuous, even, integrable `Ξ` with
`|Ξ̂| ≤ K (1+|ω|)^{-2β-γ}`, `γ ≥ 0`.

* `pert_elliptic`: for `|ε| (2π)^{-n} K ≤ c/2`, `f/2 ≤ f' ≤ 3f/2`;
* `pert_cov`: `∫ f'(ω) cos⟪ω,x⟫ dω = ∫ f(ω) cos⟪ω,x⟫ dω + ε Ξ(x)` (Fourier inversion);
* `pert_diff_le`: `|f' - f| ≤ |ε| (2π)^{-n} K |ω|^{-2β-γ}` for `|ω| ≥ 1`;
* `pert_not_integrable`: if `∫ Ξ̂² (1+|ω|)^{4β} = ∞` and `ε ≠ 0`, then `∫ (f'/f - 1)² = ∞`;
* `oscKernel_not_integrable`: for the kernel of `exists_oscill_kernel` with `α = 2β+γ`, `a ≠ 0`, `2γ ≤ n`,
  `∫ Ξ̂² (1+|ω|)^{4β} = ∞`.
-/

open Real MeasureTheory Set
open scoped RealInnerProductSpace

set_option linter.unusedSectionVars false

noncomputable section

namespace GaussianLean

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

local notation "nV" => (Module.finrank ℝ V : ℝ)

lemma continuous_cosFT {g : V → ℝ} (hg : Integrable g) : Continuous (cosFT g) := by
  unfold cosFT
  refine continuous_of_dominated (bound := fun x => |g x|) (fun ω => ?_) (fun ω => ?_) hg.abs ?_
  · exact (os_integrable_mul_cos' hg ω).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun x => ?_
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)
  · exact Filter.Eventually.of_forall fun x => by fun_prop

/-- The perturbed density `f' = f + ε (2π)^{-n} Ξ̂`. -/
def pert (f Ξ : V → ℝ) (ε : ℝ) (ω : V) : ℝ := f ω + ε * ((2 * π) ^ Module.finrank ℝ V)⁻¹ * cosFT Ξ ω

variable {f Ξ : V → ℝ} {β γ c C K ε : ℝ}

lemma one_add_norm_rpow_le (ω : V) (hγ : 0 ≤ γ) :
    (1 + ‖ω‖) ^ (-(2 * β + γ)) ≤ (1 + ‖ω‖) ^ (-(2 * β)) :=
  rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg ω]) (by linarith)

theorem pert_elliptic (hf : ∀ ω, c * (1 + ‖ω‖) ^ (-(2 * β)) ≤ f ω)
    (hΞ : ∀ ω, |cosFT Ξ ω| ≤ K * (1 + ‖ω‖) ^ (-(2 * β + γ))) (hγ : 0 ≤ γ) (hK : 0 ≤ K)
    (hε : |ε| * ((2 * π) ^ Module.finrank ℝ V)⁻¹ * K ≤ c / 2) (ω : V) :
    f ω / 2 ≤ pert f Ξ ε ω ∧ pert f Ξ ε ω ≤ 3 * f ω / 2 := by
  have hw : 0 ≤ (1 + ‖ω‖) ^ (-(2 * β)) := by positivity
  have hp : 0 ≤ ((2 * π) ^ Module.finrank ℝ V)⁻¹ := by positivity
  have h1 : |ε * ((2 * π) ^ Module.finrank ℝ V)⁻¹ * cosFT Ξ ω| ≤ f ω / 2 := by
    rw [abs_mul, abs_mul, abs_of_nonneg hp]
    calc |ε| * ((2 * π) ^ Module.finrank ℝ V)⁻¹ * |cosFT Ξ ω|
        ≤ |ε| * ((2 * π) ^ Module.finrank ℝ V)⁻¹ * (K * (1 + ‖ω‖) ^ (-(2 * β))) := by
          gcongr; exact (hΞ ω).trans (mul_le_mul_of_nonneg_left (one_add_norm_rpow_le ω hγ) hK)
      _ = (|ε| * ((2 * π) ^ Module.finrank ℝ V)⁻¹ * K) * (1 + ‖ω‖) ^ (-(2 * β)) := by ring
      _ ≤ c / 2 * (1 + ‖ω‖) ^ (-(2 * β)) := by gcongr
      _ ≤ f ω / 2 := by linarith [hf ω]
  unfold pert
  constructor <;> linarith [abs_le.1 h1]

theorem integrable_of_bounds (hfm : AEStronglyMeasurable f) (hβ : nV < 2 * β)
    (hf : ∀ ω, 0 ≤ f ω ∧ f ω ≤ C * (1 + ‖ω‖) ^ (-(2 * β))) : Integrable f := by
  have hint : Integrable (fun ω : V => (1 + ‖ω‖) ^ (-(2 * β))) := integrable_one_add_norm hβ
  refine (hint.const_mul C).mono' hfm (Filter.Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (hf ω).1]; exact (hf ω).2

theorem integrable_cosFT_of_bound (hβ : nV < 2 * β) (hγ : 0 ≤ γ) (hΞi : Integrable Ξ)
    (hΞ : ∀ ω, |cosFT Ξ ω| ≤ K * (1 + ‖ω‖) ^ (-(2 * β + γ))) : Integrable (cosFT Ξ) := by
  have hint : Integrable (fun ω : V => (1 + ‖ω‖) ^ (-(2 * β + γ))) := integrable_one_add_norm (by linarith)
  exact (hint.const_mul K).mono' (continuous_cosFT hΞi).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hΞ ω)

/-- **The covariance of `f'` is `K + εΞ`.** -/
theorem pert_cov (hfi : Integrable f) (hΞc : Continuous Ξ) (hΞi : Integrable Ξ) (hΞe : ∀ x, Ξ (-x) = Ξ x)
    (hFi : Integrable (cosFT Ξ)) (ε : ℝ) (x : V) :
    ∫ ω, pert f Ξ ε ω * Real.cos ⟪ω, x⟫ = (∫ ω, f ω * Real.cos ⟪ω, x⟫) + ε * Ξ x := by
  have h1 : Integrable (fun ω => f ω * Real.cos ⟪ω, x⟫) :=
    integrable_mul_of_bdd hfi (by fun_prop) fun _ => abs_cos_le_one _
  have h2 : Integrable (fun ω => cosFT Ξ ω * Real.cos ⟪ω, x⟫) :=
    integrable_mul_of_bdd hFi (by fun_prop) fun _ => abs_cos_le_one _
  have e : ∀ ω, pert f Ξ ε ω * Real.cos ⟪ω, x⟫ =
      f ω * Real.cos ⟪ω, x⟫ + (ε * ((2 * π) ^ Module.finrank ℝ V)⁻¹) * (cosFT Ξ ω * Real.cos ⟪ω, x⟫) := by
    intro ω; unfold pert; ring
  simp_rw [e]
  rw [integral_add h1 (h2.const_mul _), integral_const_mul, cosFT_inversion hΞc hΞi hΞe hFi x]
  have : (2 * π) ^ Module.finrank ℝ V ≠ 0 := by positivity
  field_simp

theorem pert_diff_le (hΞ : ∀ ω, |cosFT Ξ ω| ≤ K * (1 + ‖ω‖) ^ (-(2 * β + γ))) (hK : 0 ≤ K)
    (hβγ : 0 ≤ 2 * β + γ) {ω : V} (hω : 1 ≤ ‖ω‖) :
    |pert f Ξ ε ω - f ω| ≤ (|ε| * ((2 * π) ^ Module.finrank ℝ V)⁻¹ * K) * ‖ω‖ ^ (-(2 * β + γ)) := by
  unfold pert
  rw [add_sub_cancel_left, abs_mul, abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ ((2 * π) ^ Module.finrank ℝ V)⁻¹),
    mul_assoc _ K]
  gcongr
  refine (hΞ ω).trans (mul_le_mul_of_nonneg_left ?_ hK)
  exact rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by linarith)

/-- **Item 2**: if `∫ Ξ̂² (1+|ω|)^{4β} = ∞` and `ε ≠ 0`, then `∫ (f'/f - 1)² = ∞`. -/
theorem pert_not_integrable (hc : 0 < c) (hf : ∀ ω, c * (1 + ‖ω‖) ^ (-(2 * β)) ≤ f ω ∧
      f ω ≤ C * (1 + ‖ω‖) ^ (-(2 * β))) (hΞi : Integrable Ξ) (hε : ε ≠ 0)
    (hdiv : ¬ Integrable (fun ω : V => cosFT Ξ ω ^ 2 * ((1 + ‖ω‖) ^ (2 * β)) ^ 2)) :
    ¬ Integrable (fun ω => (pert f Ξ ε ω / f ω - 1) ^ 2) := by
  intro h
  apply hdiv
  set q := ε * ((2 * π) ^ Module.finrank ℝ V)⁻¹
  have hq : q ≠ 0 := mul_ne_zero hε (by positivity)
  refine (h.const_mul (C ^ 2 / q ^ 2)).mono' ?_ (Filter.Eventually.of_forall fun ω => ?_)
  · exact (((continuous_cosFT hΞi).pow 2).mul
      (((continuous_const.add continuous_norm).rpow_const fun ω => Or.inl (by
        simp only [Pi.add_apply]; have := norm_nonneg ω; linarith)).pow 2)).aestronglyMeasurable
  · have hw : 0 < 1 + ‖ω‖ := by positivity
    have hfp : 0 < f ω := lt_of_lt_of_le (by positivity) (hf ω).1
    have hfw : f ω * (1 + ‖ω‖) ^ (2 * β) ≤ C := by
      have := (hf ω).2
      rw [rpow_neg hw.le] at this
      rwa [← le_div_iff₀ (by positivity), div_eq_mul_inv]
    have e : pert f Ξ ε ω / f ω - 1 = q * cosFT Ξ ω / f ω := by
      rw [div_sub_one hfp.ne']; congr 1; unfold pert; simp only [q]; ring
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), e]
    have key : C ^ 2 / q ^ 2 * (q * cosFT Ξ ω / f ω) ^ 2 = C ^ 2 * cosFT Ξ ω ^ 2 / f ω ^ 2 := by
      field_simp
    rw [key, le_div_iff₀ (by positivity)]
    calc cosFT Ξ ω ^ 2 * ((1 + ‖ω‖) ^ (2 * β)) ^ 2 * f ω ^ 2
        = cosFT Ξ ω ^ 2 * (f ω * (1 + ‖ω‖) ^ (2 * β)) ^ 2 := by ring
      _ ≤ cosFT Ξ ω ^ 2 * C ^ 2 := by
          gcongr
      _ = _ := by ring

/-- **Divergence for the oscillating kernel**: `Ξ̂ = 2 cos⟪a,·⟫ G`, `G ≥ c(1+|ω|)^{-(2β+γ)}`, `a ≠ 0`,
`0 ≤ 2γ ≤ n` ⇒ `∫ Ξ̂² (1+|ω|)^{4β} = ∞`. -/
theorem oscKernel_not_integrable {a : V} (ha : a ≠ 0) {G : V → ℝ}
    (hG : ∀ ω, cosFT Ξ ω = 2 * Real.cos ⟪a, ω⟫ * G ω) (hc : 0 < c)
    (hGc : ∀ ω, c * (1 + ‖ω‖) ^ (-(2 * β + γ)) ≤ G ω) (hγ : 0 ≤ γ) (hγn : 2 * γ ≤ nV) :
    ¬ Integrable (fun ω : V => cosFT Ξ ω ^ 2 * ((1 + ‖ω‖) ^ (2 * β)) ^ 2) := by
  intro h
  apply not_integrable_cos_sq_mul ha (p := 2 * γ) (by linarith) hγn
  refine (h.const_mul (1 / (4 * c ^ 2))).mono' ?_ (Filter.Eventually.of_forall fun ω => ?_)
  · exact (by fun_prop : Continuous fun ω : V => Real.cos ⟪a, ω⟫ ^ 2).aestronglyMeasurable.mul
      ((continuous_const.add continuous_norm).rpow_const fun ω => Or.inl (by
        simp only [Pi.add_apply]; have := norm_nonneg ω; linarith)).aestronglyMeasurable
  · have hw : 0 < 1 + ‖ω‖ := by positivity
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), hG]
    have hG0 : c * (1 + ‖ω‖) ^ (-(2 * β + γ)) ≤ |G ω| := (hGc ω).trans (le_abs_self _)
    have e : (1 + ‖ω‖) ^ (-(2 * γ)) = ((1 + ‖ω‖) ^ (-(2 * β + γ)) * (1 + ‖ω‖) ^ (2 * β)) ^ 2 := by
      rw [← rpow_add hw, ← rpow_natCast, ← rpow_mul hw.le]; congr 1; push_cast; ring
    rw [e]
    have h1 : (c * ((1 + ‖ω‖) ^ (-(2 * β + γ)) * (1 + ‖ω‖) ^ (2 * β))) ^ 2 ≤
        (G ω * (1 + ‖ω‖) ^ (2 * β)) ^ 2 := by
      rw [← sq_abs (G ω * _), abs_mul, abs_of_pos (rpow_pos_of_pos hw _)]
      have : 0 ≤ c * ((1 + ‖ω‖) ^ (-(2 * β + γ)) * (1 + ‖ω‖) ^ (2 * β)) := by positivity
      refine pow_le_pow_left₀ this ?_ 2
      calc c * ((1 + ‖ω‖) ^ (-(2 * β + γ)) * (1 + ‖ω‖) ^ (2 * β))
          = (c * (1 + ‖ω‖) ^ (-(2 * β + γ))) * (1 + ‖ω‖) ^ (2 * β) := by ring
        _ ≤ |G ω| * (1 + ‖ω‖) ^ (2 * β) := by gcongr
    have hc2 : 0 < c ^ 2 := by positivity
    have hcos : 0 ≤ Real.cos ⟪a, ω⟫ ^ 2 := sq_nonneg _
    calc Real.cos ⟪a, ω⟫ ^ 2 * ((1 + ‖ω‖) ^ (-(2 * β + γ)) * (1 + ‖ω‖) ^ (2 * β)) ^ 2
        = 1 / (4 * c ^ 2) * (4 * Real.cos ⟪a, ω⟫ ^ 2 *
            (c * ((1 + ‖ω‖) ^ (-(2 * β + γ)) * (1 + ‖ω‖) ^ (2 * β))) ^ 2) := by
          field_simp
      _ ≤ 1 / (4 * c ^ 2) * (4 * Real.cos ⟪a, ω⟫ ^ 2 * (G ω * (1 + ‖ω‖) ^ (2 * β)) ^ 2) := by
          gcongr
      _ = 1 / (4 * c ^ 2) * ((2 * Real.cos ⟪a, ω⟫ * G ω) ^ 2 * ((1 + ‖ω‖) ^ (2 * β)) ^ 2) := by ring

/-- The conclusions of Proposition `prop:oscill` for `f' = f + ε (2π)^{-n} Ξ̂`, `0 < ε ≤ ε₀`. -/
def OscillItems (f Ξ : V → ℝ) (β γ c C ε : ℝ) : Prop :=
  (∀ ω, f ω / 2 ≤ pert f Ξ ε ω ∧ pert f Ξ ε ω ≤ 3 * f ω / 2) ∧
  (∀ ω, c / 2 * (1 + ‖ω‖) ^ (-(2 * β)) ≤ pert f Ξ ε ω ∧
    pert f Ξ ε ω ≤ 3 * C / 2 * (1 + ‖ω‖) ^ (-(2 * β))) ∧
  Integrable (pert f Ξ ε) ∧
  (∀ x, ∫ ω, pert f Ξ ε ω * Real.cos ⟪ω, x⟫ = (∫ ω, f ω * Real.cos ⟪ω, x⟫) + ε * Ξ x) ∧
  (∃ K', ∀ ω : V, 1 ≤ ‖ω‖ → |pert f Ξ ε ω - f ω| ≤ K' * ‖ω‖ ^ (-(2 * β + γ))) ∧
  ¬ Integrable (fun ω => (pert f Ξ ε ω / f ω - 1) ^ 2)

/-- **Items 1–2 from the two Fourier properties of the kernel** (upper bound `|Ξ̂| ≤ K(1+|ω|)^{-2β-γ}` and
`∫ Ξ̂² (1+|ω|)^{4β} = ∞`). -/
theorem oscillItems_of_kernel {f Ξ : V → ℝ} {β γ c C K : ℝ} (hfm : AEStronglyMeasurable f) (hc : 0 < c)
    (hf : ∀ ω, c * (1 + ‖ω‖) ^ (-(2 * β)) ≤ f ω ∧ f ω ≤ C * (1 + ‖ω‖) ^ (-(2 * β)))
    (hβ : nV < 2 * β) (hγ : 0 ≤ γ) (hΞc : Continuous Ξ) (hΞi : Integrable Ξ) (hΞe : ∀ x, Ξ (-x) = Ξ x)
    (hK : 0 ≤ K) (hcFT : ∀ ω, |cosFT Ξ ω| ≤ K * (1 + ‖ω‖) ^ (-(2 * β + γ)))
    (hdiv : ¬ Integrable (fun ω : V => cosFT Ξ ω ^ 2 * ((1 + ‖ω‖) ^ (2 * β)) ^ 2)) :
    ∃ ε₀ > 0, ∀ ε, 0 < ε → ε ≤ ε₀ → OscillItems f Ξ β γ c C ε := by
  have hFi : Integrable (cosFT Ξ) := integrable_cosFT_of_bound hβ hγ hΞi hcFT
  have hfi : Integrable f := integrable_of_bounds hfm hβ fun ω =>
    ⟨le_trans (by positivity) (hf ω).1, (hf ω).2⟩
  set P := ((2 * π) ^ Module.finrank ℝ V)⁻¹
  have hP : 0 < P := by positivity
  refine ⟨c / 2 / (P * (K + 1)), by positivity, fun ε hε hε₀ => ?_⟩
  have hβ0 : 0 ≤ 2 * β := le_trans (Nat.cast_nonneg _) hβ.le
  have hεK : |ε| * P * K ≤ c / 2 := by
    rw [abs_of_pos hε]
    have : ε * (P * (K + 1)) ≤ c / 2 := by
      rwa [le_div_iff₀ (by positivity)] at hε₀
    nlinarith
  have hell := pert_elliptic (f := f) (fun ω => (hf ω).1) hcFT hγ hK hεK
  refine ⟨hell, fun ω => ⟨?_, ?_⟩, hfi.add ((hFi.const_mul (ε * P))), pert_cov hfi hΞc hΞi hΞe hFi ε,
    ⟨|ε| * P * K, fun ω hω => pert_diff_le hcFT hK (by linarith) hω⟩,
    pert_not_integrable hc hf hΞi hε.ne' hdiv⟩
  · linarith [(hf ω).1, (hell ω).1]
  · linarith [(hf ω).2, (hell ω).2]

/-- **The kernel of Proposition `prop:oscill`** (`dim V = n ≥ 1`, `2β > n`, `0 < γ ≤ n/2`, `0 < R₁ < R₂`): a
continuous, integrable, even `Ξ` vanishing outside `R₁ < |x| < R₂`, with `|Ξ̂| ≤ K(1+|ω|)^{-2β-γ}` and
`∫ Ξ̂² (1+|ω|)^{4β} = ∞`. -/
theorem exists_prop_oscill_kernel {β γ R₁ R₂ : ℝ} (hβ : nV < 2 * β) (hγ : 0 < γ) (hγn : 2 * γ ≤ nV)
    (hR₁ : 0 < R₁) (hR₁₂ : R₁ < R₂) :
    ∃ Ξ : V → ℝ, Continuous Ξ ∧ Integrable Ξ ∧ (∀ x, Ξ (-x) = Ξ x) ∧
      (∀ x, Ξ x ≠ 0 → R₁ < ‖x‖ ∧ ‖x‖ < R₂) ∧
      ∃ K, 0 ≤ K ∧ (∀ ω, |cosFT Ξ ω| ≤ K * (1 + ‖ω‖) ^ (-(2 * β + γ))) ∧
        ¬ Integrable (fun ω : V => cosFT Ξ ω ^ 2 * ((1 + ‖ω‖) ^ (2 * β)) ^ 2) := by
  have hn : 0 < Module.finrank ℝ V := by
    have : (0 : ℝ) < nV := by linarith
    exact_mod_cast this
  have : Nontrivial V := Module.nontrivial_of_finrank_pos hn
  obtain ⟨u, hu⟩ := exists_ne (0 : V)
  have hun : 0 < ‖u‖ := norm_pos_iff.2 hu
  set m := (R₁ + R₂) / 2
  set r := (R₂ - R₁) / 2
  have hr : 0 < r := by simp only [r]; linarith
  set a : V := (m / ‖u‖) • u
  have ha : ‖a‖ = m := by
    simp only [a, norm_smul, Real.norm_eq_abs]
    rw [abs_of_pos (div_pos (by simp only [m]; linarith) hun)]; field_simp
  have ha0 : a ≠ 0 := by
    intro h; rw [h, norm_zero] at ha; simp only [m] at ha; linarith
  set α := 2 * β + γ
  have hα : nV < α := by simp only [α]; linarith
  have hn1 : (1 : ℝ) ≤ nV := by exact_mod_cast hn
  obtain ⟨Ξ, hΞc, hΞi, hΞe, hΞs, G, hG, cG, CG, hcG, hCG, hGb⟩ :=
    exists_oscill_kernel (α := α) hα (by linarith) a hr
  have hcFT : ∀ ω, |cosFT Ξ ω| ≤ (2 * CG) * (1 + ‖ω‖) ^ (-α) := by
    intro ω
    rw [hG, abs_mul, abs_mul, abs_two]
    have h1 := abs_cos_le_one ⟪a, ω⟫
    have h2 : |G ω| ≤ CG * (1 + ‖ω‖) ^ (-α) := by
      rw [abs_of_nonneg (le_trans (by positivity) (hGb ω).1)]; exact (hGb ω).2
    calc 2 * |Real.cos ⟪a, ω⟫| * |G ω| ≤ 2 * 1 * (CG * (1 + ‖ω‖) ^ (-α)) := by gcongr
      _ = _ := by ring
  have hdiv := oscKernel_not_integrable (Ξ := Ξ) (β := β) (γ := γ) ha0 hG hcG
    (fun ω => (hGb ω).1) hγ.le hγn
  refine ⟨Ξ, hΞc, hΞi, hΞe, fun x hx => ?_, 2 * CG, by positivity, hcFT, hdiv⟩
  rcases hΞs x hx with h | h
  · have h1 := norm_sub_norm_le a (a - x)
    have h2 := norm_sub_norm_le x a
    rw [sub_sub_cancel, norm_sub_rev] at h1
    constructor <;> simp only [m, r] at * <;> linarith
  · have h1 := norm_sub_norm_le (-a) (-a - x)
    have h2 := norm_sub_norm_le x (-a)
    rw [sub_neg_eq_add, norm_neg] at h2
    rw [sub_sub_cancel, norm_neg, show -a - x = -(x + a) by abel, norm_neg] at h1
    constructor <;> simp only [m, r] at * <;> linarith

end GaussianLean

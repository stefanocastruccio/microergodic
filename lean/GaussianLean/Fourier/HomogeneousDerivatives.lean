import Mathlib
import GaussianLean.Fourier.HomogeneousPartition

/-!
# Lemma `lem:homog` for derivative orders `|b| ≤ 2`
(paper: the paper/Lemma `lem:homog`)

`SLHomog.lem_homog_paper` is the case `b = 0`. Here the paper's reduction is formalized:
differentiating under the Fourier transform (`Real.fderiv_fourier`), the directional derivative
`∂_v 𝓕 g (ω) = 𝓕 (x ↦ -2πi⟨x,v⟩ g(x)) (ω)`, and `x ↦ -2πi⟨x,v⟩ g(x)` satisfies the hypotheses
of `lem:homog` with `s + 1` in place of `s` (Leibniz rule, same order `L`). Iterating once more
gives `|b| = 2`.

Form: `∂^b` (the paper's partial derivatives, `b` a multi-index of length `≤ 2`) is stated as
iterated directional derivatives along arbitrary vectors `v₁, v₂` (coordinate vectors give
`∂^b`). The order requirement is `L > s + |b| + d` (the paper's `L = d + ⌈s⌉ + 4` qualifies).
-/

open Real MeasureTheory Finset Metric Filter Complex
open scoped FourierTransform Topology InnerProductSpace

noncomputable section

set_option linter.unusedSectionVars false

namespace GaussianLean

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- The hypotheses of `lem:homog`. -/
structure HomogHyp (g : V → ℂ) (s C : ℝ) (L : ℕ) : Prop where
  supp : ∀ x : V, 1 / 2 < ‖x‖ → g x = 0
  cd : ContDiffOn ℝ L g {x | x ≠ 0}
  bd : ∀ i ≤ L, ∀ x : V, x ≠ 0 → ‖iteratedFDeriv ℝ i g x‖ ≤ C * ‖x‖ ^ (s - i)

/-- The linear multiplier `x ↦ -2πi⟨v,x⟩`. -/
def homogLin (v : V) : V →L[ℝ] ℂ := (-(2 * π * I)) • (Complex.ofRealCLM.comp (innerSL ℝ v))

lemma homogLin_apply (v x : V) : homogLin v x = -(2 * π * I) * ((⟪v, x⟫_ℝ : ℝ) : ℂ) := by
  simp [homogLin]

lemma norm_homogLin_apply_le (v x : V) : ‖homogLin v x‖ ≤ 2 * π * ‖v‖ * ‖x‖ := by
  rw [homogLin_apply]
  simp only [norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_I, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos pi_pos, mul_one]
  have := abs_real_inner_le_norm v x
  have hπ := pi_pos
  nlinarith

lemma norm_homogLin_le (v : V) : ‖homogLin v‖ ≤ 2 * π * ‖v‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (by positivity) (norm_homogLin_apply_le v)

/-- `x ↦ -2πi⟨x,v⟩ g(x)`. -/
def homogMul (v : V) (g : V → ℂ) : V → ℂ := fun x => homogLin v x * g x

lemma homogLin_iteratedFDeriv_bound (v x : V) (j : ℕ) :
    ‖iteratedFDeriv ℝ j (homogLin v) x‖ ≤
      if j = 0 then 2 * π * ‖v‖ * ‖x‖ else if j = 1 then 2 * π * ‖v‖ else 0 := by
  rcases j with _ | _ | j
  · simpa using norm_homogLin_apply_le v x
  · simpa [norm_iteratedFDeriv_one, ContinuousLinearMap.fderiv] using norm_homogLin_le v
  · have hf : fderiv ℝ (homogLin v) = fun _ => homogLin v := funext fun y => (homogLin v).fderiv
    rw [← norm_iteratedFDeriv_fderiv, hf, iteratedFDeriv_const_of_ne (by omega)]
    simp

/-- The multiplied function satisfies the hypotheses with `s + 1`. -/
lemma HomogHyp.mul (hn : 0 < Module.finrank ℝ V) {g : V → ℂ} {s C : ℝ} {L : ℕ}
    (h : HomogHyp g s C L) (v : V) :
    HomogHyp (homogMul v g) (s + 1) (2 ^ L * (2 * π * ‖v‖ * max C 0)) L := by
  have : Nontrivial V := Module.nontrivial_of_finrank_pos hn
  set U : Set V := {x | x ≠ 0}
  have hU : IsOpen U := isOpen_ne
  have hcd : ContDiffOn ℝ L (homogMul v g) U := (homogLin v).contDiff.contDiffOn.mul h.cd
  refine ⟨fun x hx => by simp [homogMul, h.supp x hx], hcd, fun i hi x hx => ?_⟩
  have hxU : x ∈ U := hx
  have hxp : 0 < ‖x‖ := norm_pos_iff.2 hx
  set B := 2 * π * ‖v‖ * max C 0 * ‖x‖ ^ (s + 1 - i)
  have hB : 0 ≤ B := by positivity
  have hbd' : ∀ k ≤ L, ‖iteratedFDeriv ℝ k g x‖ ≤ max C 0 * ‖x‖ ^ (s - k) := fun k hk =>
    (h.bd k hk x hx).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  have hle := norm_iteratedFDerivWithin_mul_le (homogLin v).contDiff.contDiffOn h.cd hU.uniqueDiffOn hxU
    (n := i) (by exact_mod_cast hi)
  rw [iteratedFDerivWithin_of_isOpen i hU hxU] at hle
  change ‖iteratedFDeriv ℝ i (homogMul v g) x‖ ≤ _ at hle
  refine hle.trans ?_
  calc ∑ j ∈ range (i + 1), (i.choose j : ℝ) * ‖iteratedFDerivWithin ℝ j (homogLin v) U x‖ *
        ‖iteratedFDerivWithin ℝ (i - j) g U x‖
      ≤ ∑ j ∈ range (i + 1), (i.choose j : ℝ) * B := by
        refine sum_le_sum fun j hj => ?_
        have hj' : j ≤ i := Nat.lt_succ_iff.1 (mem_range.1 hj)
        rw [iteratedFDerivWithin_of_isOpen j hU hxU, iteratedFDerivWithin_of_isOpen (i - j) hU hxU,
          mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        have hl := homogLin_iteratedFDeriv_bound v x j
        have hg := hbd' (i - j) (by omega)
        rcases j with _ | _ | j
        · simp only [ite_true] at hl
          calc _ ≤ (2 * π * ‖v‖ * ‖x‖) * (max C 0 * ‖x‖ ^ (s - ↑(i - 0))) :=
                mul_le_mul hl hg (norm_nonneg _) (by positivity)
            _ = B := by
              simp only [B, Nat.sub_zero]
              rw [show s + 1 - (i : ℝ) = (s - i) + 1 by ring, Real.rpow_add_one hxp.ne']; ring
        · simp only [ite_true] at hl
          calc _ ≤ (2 * π * ‖v‖) * (max C 0 * ‖x‖ ^ (s - ↑(i - (0 + 1)))) :=
                mul_le_mul hl hg (norm_nonneg _) (by positivity)
            _ = B := by
              simp only [B]
              rw [Nat.cast_sub (by omega)]; push_cast; ring_nf
        · simp only [show j + 1 + 1 ≠ 0 by omega, show j + 1 + 1 ≠ 1 by omega, ite_false] at hl
          have : ‖iteratedFDeriv ℝ (j + 1 + 1) (homogLin v) x‖ = 0 := le_antisymm hl (norm_nonneg _)
          rw [this, zero_mul]; exact hB
    _ = 2 ^ i * B := by
        rw [← sum_mul]; congr 1; exact_mod_cast Nat.sum_range_choose i
    _ ≤ 2 ^ L * (2 * π * ‖v‖ * max C 0) * ‖x‖ ^ (s + 1 - i) := by
        simp only [B]
        rw [← mul_assoc]
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (pow_le_pow_right₀ (by norm_num) hi) (by positivity)) (by positivity)

/-- Integrability of `g` and `‖x‖ ‖g x‖` under the hypotheses. -/
lemma HomogHyp.integrable (hn : 0 < Module.finrank ℝ V) {g : V → ℂ} {s C : ℝ} {L : ℕ}
    (ha : 0 < s + Module.finrank ℝ V) (h : HomogHyp g s C L) :
    Integrable g ∧ Integrable (fun x => ‖x‖ * ‖g x‖) := by
  have : Nontrivial V := Module.nontrivial_of_finrank_pos hn
  have h0 : ∀ᵐ x ∂(volume : Measure V), x ≠ 0 := by rw [ae_iff]; simp
  have hmeas : AEStronglyMeasurable g (volume : Measure V) := by
    have := h.cd.continuousOn.aestronglyMeasurable (μ := (volume : Measure V))
      (measurableSet_singleton (0 : V)).compl
    rwa [Measure.restrict_eq_self_of_ae_mem h0] at this
  have hball : IntegrableOn g (ball (0 : V) 1) := by
    refine integrableOn_ball_of_norm_le_rpow hn (C := C) (α := -s) (by linarith) ?_ hmeas
    filter_upwards [ae_restrict_of_ae h0] with x hx
    simpa [neg_neg] using h.bd 0 (Nat.zero_le _) x hx
  have hg : Integrable g := by
    refine (integrableOn_iff_integrable_of_support_subset ?_).1 hball
    intro x hx
    by_contra hxb
    rw [mem_ball, dist_zero_right, not_lt] at hxb
    exact hx (h.supp x (by linarith))
  refine ⟨hg, hg.norm.mono' (continuous_norm.aestronglyMeasurable.mul hg.norm.aestronglyMeasurable)
    (ae_of_all _ fun x => ?_)⟩
  by_cases hx : 1 / 2 < ‖x‖
  · simp [h.supp x hx]
  · push Not at hx
    rw [norm_mul, norm_norm, norm_norm]
    exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)

/-- Differentiation under the Fourier transform: `∂_v 𝓕 g = 𝓕 (x ↦ -2πi⟨x,v⟩ g)`. -/
lemma fderiv_fourier_apply_eq {g : V → ℂ} (hg : Integrable g)
    (hvg : Integrable (fun x => ‖x‖ * ‖g x‖)) (ω v : V) :
    fderiv ℝ (𝓕 g) ω v = 𝓕 (homogMul v g) ω := by
  have hI : Integrable (VectorFourier.fourierSMulRight (innerSL ℝ) g) := by
    refine (hvg.const_mul (2 * π)).mono' hg.1.fourierSMulRight (ae_of_all _ fun x => ?_)
    rw [VectorFourier.norm_fourierSMulRight, innerSL_apply_norm]; ring_nf; rfl
  rw [Real.fderiv_fourier hg hvg, Real.fourier_continuousLinearMap_apply hI]
  have : (fun x => VectorFourier.fourierSMulRight (innerSL ℝ) g x v) = homogMul v g := by
    funext x
    simp only [VectorFourier.fourierSMulRight_apply, homogMul, homogLin_apply,
      real_inner_comm x v, Complex.real_smul, smul_eq_mul]
    rw [show ((innerSL ℝ) x) v = ⟪x, v⟫_ℝ from rfl]; ring
  rw [this]

/-- **Lemma `lem:homog`, `|b| = 1`.** -/
theorem lem_homog_paper_b1 (hn : 0 < Module.finrank ℝ V) {g : V → ℂ} {s C : ℝ} {L : ℕ}
    (ha : 0 < s + Module.finrank ℝ V) (hL : s + 1 + Module.finrank ℝ V < L)
    (h : HomogHyp g s C L) (v : V) :
    ∃ K, ∀ ω : V, 1 ≤ ‖ω‖ →
      ‖fderiv ℝ (𝓕 g) ω v‖ ≤ K * ‖ω‖ ^ (-(s + 1 + Module.finrank ℝ V)) := by
  obtain ⟨hg, hvg⟩ := h.integrable hn ha
  have h1 := h.mul hn v
  obtain ⟨K, hK⟩ := lem_homog_paper hn (by linarith) hL h1.supp h1.cd h1.bd
  exact ⟨K, fun ω hω => by rw [fderiv_fourier_apply_eq hg hvg]; exact hK ω hω⟩

/-- **Lemma `lem:homog`, `|b| = 2`** (`∂_{v₁}∂_{v₂} 𝓕 g`). -/
theorem lem_homog_paper_b2 (hn : 0 < Module.finrank ℝ V) {g : V → ℂ} {s C : ℝ} {L : ℕ}
    (ha : 0 < s + Module.finrank ℝ V) (hL : s + 2 + Module.finrank ℝ V < L)
    (h : HomogHyp g s C L) (v₁ v₂ : V) :
    ∃ K, ∀ ω : V, 1 ≤ ‖ω‖ →
      ‖fderiv ℝ (fun w => fderiv ℝ (𝓕 g) w v₂) ω v₁‖ ≤
        K * ‖ω‖ ^ (-(s + 2 + Module.finrank ℝ V)) := by
  obtain ⟨hg, hvg⟩ := h.integrable hn ha
  have hfun : (fun w => fderiv ℝ (𝓕 g) w v₂) = 𝓕 (homogMul v₂ g) :=
    funext fun w => fderiv_fourier_apply_eq hg hvg w v₂
  rw [hfun]
  obtain ⟨K, hK⟩ := lem_homog_paper_b1 hn (by linarith) (by linarith) (h.mul hn v₂) v₁
  exact ⟨K, fun ω hω => by
    have := hK ω hω; rwa [show s + 1 + 1 + (Module.finrank ℝ V : ℝ) = s + 2 + Module.finrank ℝ V
      by ring] at this⟩

end GaussianLean

import Mathlib
import Microergodic.Grid.AliasedDirections

/-!
# Assumptions `ass:A`, `ass:B` (compatible-basis form) and `ass:C` for Theorem `thm:grid`(a)
(paper: Assumptions `ass:A`, `ass:B`; Assumption `ass:C` and "Choice of basis and the
estimand")

* `AssC b e β γ γR`: the basis `b_0, …, b_J` is bounded, measurable and even, `b_0 ≍ (1+|ω|)^{-2β}`, the direction
  functions `e_i` are even and continuous on the sphere (the paper has `C²`), none identically zero, `e_0 > 0`, and with a
  unit upper triangular `T`, for `|ω| ≥ 1`, `k ≤ 2`:
  `‖D^k{b_j - ∑_i T_{ji} e_i(ω/|ω|)|ω|^{-2β-γ_i}}(ω)‖ ≤ C|ω|^{-2β-γ_{J+1}-k}`.
* `AssAB f b μ β γR`: `f ≍ (1+|ω|)^{-2β}` (Assumption `ass:A`), and `f = ∑_j μ_j b_j + R̃` with `R̃` bounded and
  `‖D^k R̃(ω)‖ ≤ C|ω|^{-2β-γ_{J+1}-k}` for `|ω| ≥ 1`, `k ≤ 2`, and `μ_0 = c_0(θ) > 0` (Assumption `ass:B` for a
  compatible basis, as displayed in "Choice of basis and the estimand").

Consequences proved here: `|b_j| ≤ K(1+|ω|)^{-2β}` (`AssC.abs_b_le`), hence `b_j ∈ L¹` for `2β > d`
(`AssC.integrable`) and `|b_j| ≤ A b_0` (`AssC.dom`); `f > 0` and `f ∈ L¹` (`AssAB.pos`, `AssAB.integrable`).
-/

open MeasureTheory GaussianLean Metric
open scoped Real

namespace Microergodic

variable {d J : ℕ}

/-- The homogeneous jet term `p_i(ω) = e_i(ω/|ω|)|ω|^{-2β-γ_i}`. -/
noncomputable def jetTerm (e : Freq d → ℝ) (s : ℝ) (ω : Freq d) : ℝ := e (‖ω‖⁻¹ • ω) * ‖ω‖ ^ (-s)

/-- **Assumption `ass:C`** (basis). -/
structure AssC (b : Fin (J + 1) → Freq d → ℝ) (e : Fin (J + 1) → Freq d → ℝ) (β : ℝ)
    (γ : Fin (J + 1) → ℝ) (γR : ℝ) : Prop where
  meas : ∀ j, Measurable (b j)
  bdd : ∃ M, ∀ j ω, |b j ω| ≤ M
  even : ∀ j ω, b j (-ω) = b j ω
  b0_asymp : ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ ∀ ω, c₁ * (1 + ‖ω‖) ^ (-(2 * β)) ≤ b 0 ω ∧
    b 0 ω ≤ c₂ * (1 + ‖ω‖) ^ (-(2 * β))
  e_cont : ∀ j, ContinuousOn (e j) (sphere 0 1)
  e_even : ∀ j y, e j (-y) = e j y
  e_ne : ∀ j, ∃ y ∈ sphere (0 : Freq d) 1, e j y ≠ 0
  e0_pos : ∀ y ∈ sphere (0 : Freq d) 1, 0 < e 0 y
  expansion : ∃ (T : Matrix (Fin (J + 1)) (Fin (J + 1)) ℝ) (C : ℝ), (∀ j, T j j = 1) ∧
    (∀ i j, i < j → T j i = 0) ∧ ∀ j, ∀ k ≤ 2, ∀ ω : Freq d, 1 ≤ ‖ω‖ →
      ‖iteratedFDeriv ℝ k (fun ω => b j ω - ∑ i, T j i * jetTerm (e i) (2 * β + γ i) ω) ω‖ ≤
        C * ‖ω‖ ^ (-(2 * β + γR) - k)

/-- **Assumptions `ass:A`–`ass:B`** in the compatible-basis form `f = ∑_j μ_j b_j + R̃`. -/
structure AssAB (f : Freq d → ℝ) (b : Fin (J + 1) → Freq d → ℝ) (μ : Fin (J + 1) → ℝ) (β γR : ℝ) : Prop where
  meas : Measurable f
  asymp : ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ ∀ ω, c₁ * (1 + ‖ω‖) ^ (-(2 * β)) ≤ f ω ∧
    f ω ≤ c₂ * (1 + ‖ω‖) ^ (-(2 * β))
  rem_bdd : ∃ M, ∀ ω, |f ω - ∑ j, μ j * b j ω| ≤ M
  rem_symbol : ∃ C, ∀ k ≤ 2, ∀ ω : Freq d, 1 ≤ ‖ω‖ →
    ‖iteratedFDeriv ℝ k (fun ω => f ω - ∑ j, μ j * b j ω) ω‖ ≤ C * ‖ω‖ ^ (-(2 * β + γR) - k)
  mu0_pos : 0 < μ 0

/-- `‖ω‖^{-2β} ≤ 2^{2β}(1+‖ω‖)^{-2β}` for `‖ω‖ ≥ 1`, and `1 ≤ 2^{2β}(1+‖ω‖)^{-2β}` for `‖ω‖ ≤ 1`. -/
lemma rpow_norm_le_bracket {β : ℝ} (hβ : 0 ≤ β) {ω : Freq d} (h : 1 ≤ ‖ω‖) :
    ‖ω‖ ^ (-(2 * β)) ≤ 2 ^ (2 * β) * (1 + ‖ω‖) ^ (-(2 * β)) := by
  have h0 : 0 < ‖ω‖ := by linarith
  have h1 : (1 + ‖ω‖) ^ (-(2 * β)) ≥ (2 * ‖ω‖) ^ (-(2 * β)) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
  rw [Real.mul_rpow (by norm_num) h0.le, Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2)] at h1
  have h2 : (0 : ℝ) < 2 ^ (2 * β) := by positivity
  calc ‖ω‖ ^ (-(2 * β)) = 2 ^ (2 * β) * ((2 ^ (2 * β))⁻¹ * ‖ω‖ ^ (-(2 * β))) := by field_simp
    _ ≤ 2 ^ (2 * β) * (1 + ‖ω‖) ^ (-(2 * β)) := mul_le_mul_of_nonneg_left h1 h2.le

lemma one_le_bracket {β : ℝ} (hβ : 0 ≤ β) {ω : Freq d} (h : ‖ω‖ ≤ 1) :
    1 ≤ 2 ^ (2 * β) * (1 + ‖ω‖) ^ (-(2 * β)) := by
  have h1 : (2 : ℝ) ^ (-(2 * β)) ≤ (1 + ‖ω‖) ^ (-(2 * β)) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
  have h2 : (0 : ℝ) < 2 ^ (2 * β) := by positivity
  calc (1 : ℝ) = 2 ^ (2 * β) * 2 ^ (-(2 * β)) := by
        rw [Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2), mul_inv_cancel₀ h2.ne']
    _ ≤ 2 ^ (2 * β) * (1 + ‖ω‖) ^ (-(2 * β)) := mul_le_mul_of_nonneg_left h1 h2.le

/-- **Decay from a bounded function with a jet expansion.** -/
lemma abs_le_bracket_of_expansion {g P : Freq d → ℝ} {β γR M A C : ℝ} (hβ : 0 ≤ β) (hγR : 0 ≤ γR)
    (hM : ∀ ω, |g ω| ≤ M) (hP : ∀ ω : Freq d, 1 ≤ ‖ω‖ → |P ω| ≤ A * ‖ω‖ ^ (-(2 * β)))
    (hR : ∀ ω : Freq d, 1 ≤ ‖ω‖ → |g ω - P ω| ≤ C * ‖ω‖ ^ (-(2 * β + γR))) :
    ∀ ω, |g ω| ≤ (max M (A + C) * 2 ^ (2 * β)) * (1 + ‖ω‖) ^ (-(2 * β)) := by
  intro ω
  have hb := mul_assoc (max M (A + C)) (2 ^ (2 * β)) ((1 + ‖ω‖) ^ (-(2 * β)))
  rw [hb]
  rcases le_or_gt 1 ‖ω‖ with h | h
  · have h0 : 0 < ‖ω‖ := by linarith
    have hC : 0 ≤ C := by
      have := (abs_nonneg _).trans (hR ω h)
      exact nonneg_of_mul_nonneg_left this (Real.rpow_pos_of_pos h0 _)
    have hmono : ‖ω‖ ^ (-(2 * β + γR)) ≤ ‖ω‖ ^ (-(2 * β)) :=
      Real.rpow_le_rpow_of_exponent_le h (by linarith)
    have hp : 0 ≤ ‖ω‖ ^ (-(2 * β)) := Real.rpow_nonneg h0.le _
    have h1 : |g ω| ≤ (A + C) * ‖ω‖ ^ (-(2 * β)) := by
      have := abs_sub_abs_le_abs_sub (g ω) (P ω)
      nlinarith [hP ω h, hR ω h, mul_le_mul_of_nonneg_left hmono hC]
    have hAC : 0 ≤ A + C := by
      have := (abs_nonneg _).trans h1
      exact nonneg_of_mul_nonneg_left this (Real.rpow_pos_of_pos h0 _)
    calc |g ω| ≤ (A + C) * ‖ω‖ ^ (-(2 * β)) := h1
      _ ≤ max M (A + C) * (2 ^ (2 * β) * (1 + ‖ω‖) ^ (-(2 * β))) :=
        mul_le_mul (le_max_right _ _) (rpow_norm_le_bracket hβ h) hp (hAC.trans (le_max_right _ _))
  · have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM ω)
    calc |g ω| ≤ M * 1 := by rw [mul_one]; exact hM ω
      _ ≤ max M (A + C) * (2 ^ (2 * β) * (1 + ‖ω‖) ^ (-(2 * β))) :=
        mul_le_mul (le_max_left _ _) (one_le_bracket hβ h.le) zero_le_one (hM0.trans (le_max_left _ _))

namespace AssC

variable {b e : Fin (J + 1) → Freq d → ℝ} {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR : ℝ}
  (H : AssC b e β γ γR)
include H

/-- `|b_j| ≤ K (1+|ω|)^{-2β}` (paper: "`|b_j| ≤ C(1+|ω|)^{-2β-γ_j}` by Assumption `ass:C`", used with `γ_j ≥ 0`). -/
theorem abs_b_le (hβ : 0 ≤ β) (hγ : ∀ i, 0 ≤ γ i) (hγR : 0 ≤ γR) :
    ∃ K, ∀ j ω, |b j ω| ≤ K * (1 + ‖ω‖) ^ (-(2 * β)) := by
  obtain ⟨M, hM⟩ := H.bdd
  obtain ⟨T, C, -, -, hexp⟩ := H.expansion
  -- a uniform bound on the `e_i`
  have hEb : ∃ E, ∀ i, ∀ y ∈ sphere (0 : Freq d) 1, |e i y| ≤ E := by
    choose E hE using fun i => (isCompact_sphere (0 : Freq d) 1).exists_bound_of_continuousOn (H.e_cont i)
    exact ⟨∑ i, |E i|, fun i y hy => by
      have := hE i y hy
      rw [Real.norm_eq_abs] at this
      exact this.trans ((le_abs_self _).trans (Finset.single_le_sum (fun i _ => abs_nonneg (E i))
        (Finset.mem_univ i)))⟩
  obtain ⟨E, hE⟩ := hEb
  set A : ℝ := ∑ j, ∑ i, |T j i| * |E|
  refine ⟨max M (A + C) * 2 ^ (2 * β), fun j ω => ?_⟩
  refine abs_le_bracket_of_expansion (P := fun ω => ∑ i, T j i * jetTerm (e i) (2 * β + γ i) ω)
    hβ hγR (hM j) (fun ω h => ?_) (fun ω h => ?_) ω
  · have h0 : 0 < ‖ω‖ := by linarith
    have hsph := normalize_mem_sphere (norm_pos_iff.1 h0)
    calc |∑ i, T j i * jetTerm (e i) (2 * β + γ i) ω|
        ≤ ∑ i, |T j i| * |E| * ‖ω‖ ^ (-(2 * β)) := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
          rw [jetTerm, abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg h0.le _), mul_assoc (|T j i|) (|E|)]
          refine mul_le_mul_of_nonneg_left (mul_le_mul ((hE i _ hsph).trans (le_abs_self _))
            (Real.rpow_le_rpow_of_exponent_le h (by linarith [hγ i])) (Real.rpow_nonneg h0.le _)
            (abs_nonneg _)) (abs_nonneg _)
      _ = (∑ i, |T j i| * |E|) * ‖ω‖ ^ (-(2 * β)) := by rw [Finset.sum_mul]
      _ ≤ A * ‖ω‖ ^ (-(2 * β)) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg h0.le _)
          exact Finset.single_le_sum (f := fun j => ∑ i, |T j i| * |E|)
            (fun j _ => Finset.sum_nonneg fun i _ => by positivity) (Finset.mem_univ j)
  · have := hexp j 0 (by norm_num) ω h
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at this
    simpa using this

theorem integrable (hd : (d : ℝ) < 2 * β) (hβ : 0 ≤ β) (hγ : ∀ i, 0 ≤ γ i) (hγR : 0 ≤ γR) (j : Fin (J + 1)) :
    Integrable (b j) := by
  obtain ⟨K, hK⟩ := H.abs_b_le hβ hγ hγR
  have hfin : Module.finrank ℝ (Freq d) = d := finrank_euclideanSpace_fin
  have hi : Integrable (fun ω : Freq d => (1 + ‖ω‖) ^ (-(2 * β))) :=
    integrable_one_add_norm (by rw [hfin]; exact hd)
  refine (hi.const_mul K).mono' (H.meas j).aestronglyMeasurable (Filter.Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs]; exact hK j ω

theorem b0_pos : ∀ ω, 0 < b 0 ω := by
  obtain ⟨c₁, c₂, hc, h⟩ := H.b0_asymp
  exact fun ω => lt_of_lt_of_le (mul_pos hc (Real.rpow_pos_of_pos (by positivity) _)) (h ω).1

/-- `|b_j| ≤ A b_0`. -/
theorem dom (hβ : 0 ≤ β) (hγ : ∀ i, 0 ≤ γ i) (hγR : 0 ≤ γR) : ∃ A, ∀ j ω, |b j ω| ≤ A * b 0 ω := by
  obtain ⟨K, hK⟩ := H.abs_b_le hβ hγ hγR
  obtain ⟨c₁, c₂, hc, h⟩ := H.b0_asymp
  exact ⟨K / c₁, fun j => basis_dom_of_bounds' hc (hK j) fun ω => (h ω).1⟩
where
  basis_dom_of_bounds' {g g0 : Freq d → ℝ} {K c : ℝ} (hc : 0 < c)
      (hg : ∀ ω, |g ω| ≤ K * (1 + ‖ω‖) ^ (-(2 * β))) (hg0 : ∀ ω, c * (1 + ‖ω‖) ^ (-(2 * β)) ≤ g0 ω) :
      ∀ ω, |g ω| ≤ K / c * g0 ω := by
    intro ω
    have hp : 0 < (1 + ‖ω‖) ^ (-(2 * β)) := Real.rpow_pos_of_pos (by positivity) _
    have hK : 0 ≤ K := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hg ω)) hp
    calc |g ω| ≤ K * (1 + ‖ω‖) ^ (-(2 * β)) := hg ω
      _ = K / c * (c * (1 + ‖ω‖) ^ (-(2 * β))) := by field_simp
      _ ≤ K / c * g0 ω := mul_le_mul_of_nonneg_left (hg0 ω) (div_nonneg hK hc.le)

end AssC

namespace AssAB

variable {f : Freq d → ℝ} {b : Fin (J + 1) → Freq d → ℝ} {μ : Fin (J + 1) → ℝ} {β γR : ℝ}
  (H : AssAB f b μ β γR)
include H

theorem pos : ∀ ω, 0 < f ω := by
  obtain ⟨c₁, c₂, hc, h⟩ := H.asymp
  exact fun ω => lt_of_lt_of_le (mul_pos hc (Real.rpow_pos_of_pos (by positivity) _)) (h ω).1

theorem integrable (hd : (d : ℝ) < 2 * β) : Integrable f := by
  obtain ⟨c₁, c₂, hc, h⟩ := H.asymp
  have hfin : Module.finrank ℝ (Freq d) = d := finrank_euclideanSpace_fin
  have hi : Integrable (fun ω : Freq d => (1 + ‖ω‖) ^ (-(2 * β))) :=
    integrable_one_add_norm (by rw [hfin]; exact hd)
  refine (hi.const_mul c₂).mono' H.meas.aestronglyMeasurable (Filter.Eventually.of_forall fun ω => ?_)
  have h0 : 0 ≤ f ω := (mul_nonneg hc.le (Real.rpow_nonneg (by positivity) _)).trans (h ω).1
  rw [Real.norm_eq_abs, abs_of_nonneg h0]; exact (h ω).2

end AssAB

end Microergodic

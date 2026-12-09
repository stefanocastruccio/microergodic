import Mathlib
import Microergodic.Grid.Positivity

/-!
# (C2) from (C1) and (C3) on the grid (`GridInputs.eps_decay`)
(paper: Section `app:grid`, end of "Regressors and remainder": "(C2) holds because
`f_h = ∑_j μ_j b_{j,h} + R̃_{θ,h}` exactly: `v^h_k/B^h_0(k) = μ_0 + ∑_{j≥1} μ_j a^h_j(k) + ϱ^h_k =
μ_0{1 + O(|k|^{-min(γ_1,γ_{J+1})})}`, since `a^h_0 ≡ 1`, `a^h_j = O(|k|^{-γ_j})` and `μ_0 = c_0 > 0`")

`eps_decay_of_C1_C3`: with the regressor bound (C1) `|a^h_j(k)| ≤ C|k|^{-γ_j}`, `γ_j > 0` for `j ≥ 1`, and (C3)
`|ϱ^h_k| ≤ C'|k|^{-γ'}`, `γ' > 0`, the factor `ε_k` of (C2) satisfies `|ε_k| ≤ η₁(k) → 0` uniformly in `N`.
-/

open MeasureTheory GaussianLean Filter
open scoped Real Topology

namespace Microergodic

variable {d : ℕ}

/-- `|k|^{-a} → 0` along the cofinite filter of `Λ = (2π/L)ℤ^d`, `a > 0`. -/
theorem tendsto_freq_rpow_neg {L : ℝ} (hL : 0 < L) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun m : Fin d → ℤ => ‖freqPt L m‖ ^ (-a)) cofinite (𝓝 0) := by
  have hs := (summable_lattice_rpow_all (d := d) (a := 2 * π / L) (by positivity)
    (r := -((d : ℝ) + 1)) (by linarith)).tendsto_cofinite_zero
  have hq : 0 < a / ((d : ℝ) + 1) := by positivity
  have hc := (Real.continuousAt_rpow_const 0 (a / ((d : ℝ) + 1)) (Or.inr hq.le)).tendsto
  rw [Real.zero_rpow hq.ne'] at hc
  refine (hc.comp hs).congr fun m => ?_
  simp only [Function.comp_apply, freqPt]
  rw [← Real.rpow_mul (norm_nonneg _)]
  congr 1
  field_simp

/-- **(C2) from (C1) and (C3).** -/
theorem eps_decay_of_C1_C3 {J : ℕ} {D : GridDesign d J} {f : Freq d → ℝ} {μ : Fin (J + 1) → ℝ}
    (P : GridPositivity D f μ) (hL : 0 < D.L) {γ : Fin (J + 1) → ℝ} (hγ : ∀ i : Fin J, 0 < γ i.succ)
    (hC1 : ∃ C, ∀ N, ∀ k ∈ D.K N, ∀ j, |D.a N k j| ≤ C * ‖freqPt D.L k‖ ^ (-γ j))
    (hC3 : ∃ C γ' : ℝ, (d : ℝ) < 2 * γ' ∧ ∀ N, ∀ k ∈ D.K N,
      |gridB (f - ∑ j, μ j • D.b j) D.χ (D.h N) (D.t N) (freqPt D.L k) / D.B0 N k| ≤
        C * ‖freqPt D.L k‖ ^ (-γ')) :
    ∃ η₁ : (Fin d → ℤ) → ℝ, Tendsto η₁ cofinite (𝓝 0) ∧
      ∀ N, ∀ k ∈ D.K N, |epsC (D.S f N) (D.w N) (D.B0 N) (μ 0) k| ≤ η₁ k := by
  obtain ⟨C, hC⟩ := hC1
  obtain ⟨C', γ', hγ', hR⟩ := hC3
  have hγ'0 : 0 < γ' := by
    have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    linarith
  have hμ0 := P.mu0_pos
  set η₁ : (Fin d → ℤ) → ℝ := fun k =>
    (∑ i : Fin J, |μ i.succ| * (|C| * ‖freqPt D.L k‖ ^ (-γ i.succ)) + |C'| * ‖freqPt D.L k‖ ^ (-γ')) / μ 0
  refine ⟨η₁, ?_, fun N k hk => ?_⟩
  · have : Tendsto η₁ cofinite (𝓝 ((∑ i : Fin J, |μ i.succ| * (|C| * 0) + |C'| * 0) / μ 0)) :=
      ((tendsto_finsetSum _ fun i _ => ((tendsto_freq_rpow_neg hL (hγ i)).const_mul _).const_mul _).add
        ((tendsto_freq_rpow_neg hL hγ'0).const_mul _)).div_const _
    simpa using this
  have hB := P.B0_pos N k
  have hRi : Integrable (f - ∑ j, μ j • D.b j) :=
    P.f_int.sub (integrable_finsetSum' _ fun j _ => (P.b_int j).smul (μ j))
  have e := gridRemainder_eq D.b P.b_int μ (f - ∑ j, μ j • D.b j) hRi D.χ (D.h N) (D.t N) (freqPt D.L k)
  rw [add_sub_cancel] at e
  set ρ := gridB (f - ∑ j, μ j • D.b j) D.χ (D.h N) (D.t N) (freqPt D.L k) / D.B0 N k
  have e' : coefVar (D.S f N) (D.w N) k / D.B0 N k = D.a N k ⬝ᵥ μ + ρ := by
    have e'' : coefVar (D.S f N) (D.w N) k / D.B0 N k - D.a N k ⬝ᵥ μ = ρ := e
    linarith
  have ha0 : D.a N k 0 = 1 := div_self hB.ne'
  have heps : epsC (D.S f N) (D.w N) (D.B0 N) (μ 0) k =
      (∑ i : Fin J, D.a N k i.succ * μ i.succ + ρ) / μ 0 := by
    unfold epsC
    rw [div_mul_eq_div_div_swap, e', dotProduct, Fin.sum_univ_succ, ha0]
    field_simp
    ring
  rw [heps, abs_div, abs_of_pos hμ0]
  refine div_le_div_of_nonneg_right ?_ hμ0.le
  refine (abs_add_le _ _).trans (add_le_add ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun i _ => ?_)) ?_)
  · rw [abs_mul, mul_comm]
    refine mul_le_mul_of_nonneg_left ((hC N k hk i.succ).trans ?_) (abs_nonneg _)
    exact mul_le_mul_of_nonneg_right (le_abs_self _) (Real.rpow_nonneg (norm_nonneg _) _)
  · exact (hR N k hk).trans (mul_le_mul_of_nonneg_right (le_abs_self _)
      (Real.rpow_nonneg (norm_nonneg _) _))

end Microergodic

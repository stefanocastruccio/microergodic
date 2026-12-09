import Mathlib
import Microergodic.Grid.AliasedDirections
import GaussianLean.Matrices.CorrelationPD

/-!
# `G_c` is positive definite (`GridInputs.gram_posDef`)
(paper: Section `app:grid`, "Riemann sums", last paragraph; after Theorem
`thm:grid`)

`Φ_j(u) = |u|^{-γ_j} g_j(u)`. On `{|u| ≤ cπ}`:
* `GcHyp.integrableOn_Phi_mul`: `Φ_i Φ_j` is integrable when `γ_i + γ_j < d` (`|Φ_iΦ_j| ≤ C|u|^{-γ_i-γ_j}`);
* `GcHyp.Phi_indep`: the `Φ_j` are linearly independent modulo null functions. The relation holds pointwise on
  `{0 < |u| < cπ}` by continuity; multiply by `|u|^{γ_{j*}}` (`j*` the largest index with `c_{j*} ≠ 0`) and let
  `u = s y → 0` along a direction with `e_{j*}(y) ≠ 0`: the limit is `c_{j*} e_{j*}(y)/e_0(y) ≠ 0`;
* `GcHyp.gridGc_posDef`: `G_c` is the correlation matrix of the `Φ_j`, `γ_j < d/2`, with a unit block at a
  boundary coordinate `γ_j = d/2`, hence positive definite (`corrMatrix_posDef`).
-/

open MeasureTheory GaussianLean Metric Filter Set
open scoped Real Topology

namespace Microergodic

variable {d J : ℕ}

/-- `Φ_j(u) = |u|^{-γ_j} g_j(u)`. -/
noncomputable def PhiG (e : Fin (J + 1) → Freq d → ℝ) (β : ℝ) (γ : Fin (J + 1) → ℝ) (j : Fin (J + 1))
    (u : Freq d) : ℝ := ‖u‖ ^ (-γ j) * gDir e β γ j u

lemma nontrivial_freq (hd : 0 < d) : Nontrivial (Freq d) := by
  have : Module.finrank ℝ (Freq d) = d := finrank_euclideanSpace_fin
  exact Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)

lemma ae_ne_zero_freq (hd : 0 < d) : ∀ᵐ x ∂(volume : Measure (Freq d)), x ≠ 0 := by
  have := nontrivial_freq hd
  exact Measure.ae_ne _ _

lemma measurableSet_punc (c : ℝ) : MeasurableSet (puncBall d (c * π)) :=
  measurableSet_closedBall.diff (measurableSet_singleton 0)

namespace GcHyp

variable {e : Fin (J + 1) → Freq d → ℝ} {β : ℝ} {γ : Fin (J + 1) → ℝ} {c : ℝ} (H : GcHyp e β γ c)
include H

lemma continuousOn_Phi (j : Fin (J + 1)) : ContinuousOn (PhiG e β γ j) (puncBall d (c * π)) :=
  (continuousOn_normRpow c _).mul (H.continuousOn_gDir j)

/-- `Φ_i Φ_j ∈ L¹(|u| ≤ cπ)` when `γ_i + γ_j < d`. -/
theorem integrableOn_Phi_mul (i j : Fin (J + 1)) (hij : γ i + γ j < d) :
    IntegrableOn (fun u => PhiG e β γ i u * PhiG e β γ j u) (closedBall 0 (c * π)) := by
  obtain ⟨Ci, hCi0, hCi⟩ := H.gDir_bdd i
  obtain ⟨Cj, hCj0, hCj⟩ := H.gDir_bdd j
  set V := puncBall d (c * π)
  set F := V.indicator fun u => PhiG e β γ i u * PhiG e β γ j u
  have hmeas : AEStronglyMeasurable F volume :=
    (aestronglyMeasurable_indicator_iff (measurableSet_punc c)).2
      (((H.continuousOn_Phi i).mul (H.continuousOn_Phi j)).aestronglyMeasurable (measurableSet_punc c))
  have hbound : ∀ x : Freq d, ‖F x‖ ≤ Ci * Cj * ‖x‖ ^ (-(γ i + γ j)) := by
    intro x
    by_cases hx : x ∈ V
    · simp only [F, indicator_of_mem hx, PhiG, Real.norm_eq_abs]
      have hx0 : 0 < ‖x‖ := norm_pos_iff.2 hx.2
      rw [show ‖x‖ ^ (-(γ i + γ j)) = ‖x‖ ^ (-γ i) * ‖x‖ ^ (-γ j) by
        rw [← Real.rpow_add hx0]; ring_nf]
      have h1 := hCi x hx
      have h2 := hCj x hx
      have h3 : 0 ≤ ‖x‖ ^ (-γ i) := Real.rpow_nonneg (norm_nonneg _) _
      have h4 : 0 ≤ ‖x‖ ^ (-γ j) := Real.rpow_nonneg (norm_nonneg _) _
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg h3, abs_of_nonneg h4]
      calc ‖x‖ ^ (-γ i) * |gDir e β γ i x| * (‖x‖ ^ (-γ j) * |gDir e β γ j x|)
          = (‖x‖ ^ (-γ i) * ‖x‖ ^ (-γ j)) * (|gDir e β γ i x| * |gDir e β γ j x|) := by ring
        _ ≤ (‖x‖ ^ (-γ i) * ‖x‖ ^ (-γ j)) * (Ci * Cj) :=
          mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 (abs_nonneg _) hCi0) (mul_nonneg h3 h4)
        _ = Ci * Cj * (‖x‖ ^ (-γ i) * ‖x‖ ^ (-γ j)) := by ring
    · simp only [F, indicator_of_notMem hx, norm_zero]
      exact mul_nonneg (mul_nonneg hCi0 hCj0) (Real.rpow_nonneg (norm_nonneg _) _)
  have hfin : Module.finrank ℝ (Freq d) = d := finrank_euclideanSpace_fin
  have hint : IntegrableOn F (ball 0 (c * π + 1)) volume :=
    integrableOn_ball_of_norm_le_rpow (by rw [hfin]; exact H.d_pos) (by rw [hfin]; exact hij)
      (Eventually.of_forall hbound) hmeas
  have hint' : IntegrableOn F (closedBall 0 (c * π)) volume :=
    hint.mono_set (closedBall_subset_ball (by linarith))
  refine hint'.congr_fun_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_closedBall,
    ae_restrict_of_ae (ae_ne_zero_freq H.d_pos)] with x hx hx0
  simp only [F, indicator_of_mem (show x ∈ V from ⟨hx, hx0⟩)]

/-- **Linear independence of the `Φ_j`** modulo null functions on `{|u| ≤ cπ}`. -/
theorem Phi_indep (a : Fin (J + 1) → ℝ)
    (h : ∀ᵐ u ∂(volume.restrict (closedBall (0 : Freq d) (c * π))), ∑ i, a i * PhiG e β γ i u = 0) :
    a = 0 := by
  set U : Set (Freq d) := ball 0 (c * π) \ {0}
  have hUo : IsOpen U := isOpen_ball.sdiff isClosed_singleton
  have hUV : U ⊆ puncBall d (c * π) := fun u hu => ⟨ball_subset_closedBall hu.1, hu.2⟩
  have hF : ContinuousOn (fun u => ∑ i, a i * PhiG e β γ i u) U :=
    continuousOn_finsetSum _ fun i _ => (continuousOn_const.mul (H.continuousOn_Phi i)).mono hUV
  have hae : (fun u => ∑ i, a i * PhiG e β γ i u) =ᵐ[volume.restrict U] fun _ => 0 :=
    ae_restrict_of_ae_restrict_of_subset (fun u hu => ball_subset_closedBall hu.1) h
  have hEq := Measure.eqOn_open_of_ae_eq hae hUo hF continuousOn_const
  by_contra ha
  have hS : (Finset.univ.filter fun i => a i ≠ 0).Nonempty := by
    obtain ⟨i, hi⟩ : ∃ i, a i ≠ 0 := by
      by_contra h'; push Not at h'; exact ha (funext h')
    exact ⟨i, by simp [hi]⟩
  set j := (Finset.univ.filter fun i => a i ≠ 0).max' hS
  have hj : a j ≠ 0 := by
    have := Finset.max'_mem _ hS
    simpa using this
  have hle : ∀ i, a i ≠ 0 → i ≤ j := fun i hi => Finset.le_max' _ i (by simp [hi])
  obtain ⟨y, hy, hey⟩ := H.e_ne j
  have hy1 : ‖y‖ = 1 := mem_sphere_zero_iff_norm.1 hy
  set φ : ℝ → ℝ := fun s => ∑ i, a i * (s ^ (γ j - γ i) * gDir e β γ i (s • y))
  have hφ0 : φ =ᶠ[𝓝[>] 0] fun _ => 0 := by
    filter_upwards [Ioo_mem_nhdsGT H.r_pos] with s hs
    have hn : ‖s • y‖ = s := by rw [norm_smul, hy1, mul_one, Real.norm_of_nonneg hs.1.le]
    have hsU : s • y ∈ U := by
      refine ⟨by rw [mem_ball_zero_iff, hn]; exact hs.2, ?_⟩
      intro h0
      have : ‖s • y‖ = 0 := by rw [show s • y = 0 from h0]; simp
      rw [hn] at this; exact hs.1.ne' this
    have h0 : ∑ i, a i * PhiG e β γ i (s • y) = 0 := hEq hsU
    calc φ s = s ^ γ j * ∑ i, a i * PhiG e β γ i (s • y) := by
          simp only [φ, PhiG, hn, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [sub_eq_add_neg, Real.rpow_add hs.1]; ring
      _ = 0 := by rw [h0, mul_zero]
  have hlim : Tendsto φ (𝓝[>] 0) (𝓝 (∑ i, if i = j then a j * (e j y / e 0 y) else 0)) := by
    refine tendsto_finsetSum _ fun i _ => ?_
    by_cases hij : i = j
    · rw [ite_eq_left hij]
      subst hij
      have e1 : (fun s : ℝ => a j * (s ^ (γ j - γ j) * gDir e β γ j (s • y))) =
          fun s => a j * gDir e β γ j (s • y) := by
        funext s; rw [sub_self, Real.rpow_zero, one_mul]
      rw [e1]; exact (H.tendsto_gDir j hy).const_mul _
    · rw [ite_eq_right hij]
      by_cases hai : a i = 0
      · simp only [hai, zero_mul]; exact tendsto_const_nhds
      · have hlt : i < j := lt_of_le_of_ne (hle i hai) hij
        have hγ : 0 < γ j - γ i := sub_pos.2 (H.gamma_mono hlt)
        have := ((tendsto_rpow_zero hγ).mul (H.tendsto_gDir i hy)).const_mul (a i)
        simpa using this
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hlim
  have hlim0 := tendsto_nhds_unique hlim (tendsto_const_nhds.congr' hφ0.symm)
  have he0 := H.e0_pos y hy
  rcases mul_eq_zero.1 hlim0 with h1 | h1
  · exact hj h1
  · exact hey ((div_eq_zero_iff.1 h1).resolve_right he0.ne')

/-- **`G_c` is positive definite** (`GridInputs.gram_posDef`). -/
theorem gridGc_posDef : (gridGc e β γ c).PosDef := by
  have hd := H.d_pos
  have hbd : ∀ i, ¬ γ i = (d : ℝ) / 2 → γ i < d / 2 := fun i hi => lt_of_le_of_ne (H.gamma_le i) hi
  have key := corrMatrix_posDef (μ := volume.restrict (closedBall (0 : Freq d) (c * π))) (PhiG e β γ) (fun i => γ i = (d : ℝ) / 2)
    (fun i j hi hj => H.integrableOn_Phi_mul i j (by linarith [hbd i hi, hbd j hj]))
    (fun a _ ha => H.Phi_indep a ha)
  have hprod : ∀ i j, ∫ u, ‖u‖ ^ (-(γ i + γ j)) * gDir e β γ i u * gDir e β γ j u
      ∂(volume.restrict (closedBall (0 : Freq d) (c * π))) =
      ∫ u in closedBall (0 : Freq d) (c * π), PhiG e β γ i u * PhiG e β γ j u := by
    intro i j
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae (ae_ne_zero_freq hd)] with u hu
    have hu0 : 0 < ‖u‖ := norm_pos_iff.2 hu
    simp only [PhiG]
    rw [neg_add, Real.rpow_add hu0]; ring
  have hsq : ∀ i, ∫ u, ‖u‖ ^ (-(2 * γ i)) * gDir e β γ i u ^ 2
      ∂(volume.restrict (closedBall (0 : Freq d) (c * π))) =
      ∫ u in closedBall (0 : Freq d) (c * π), PhiG e β γ i u ^ 2 := by
    intro i
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae (ae_ne_zero_freq hd)] with u hu
    have hu0 : 0 < ‖u‖ := norm_pos_iff.2 hu
    simp only [PhiG]
    rw [show -(2 * γ i) = -γ i + -γ i by ring, Real.rpow_add hu0]; ring
  convert key using 1
  ext i j
  simp only [gridGc, Matrix.of_apply, hprod, hsq]

end GcHyp

end Microergodic

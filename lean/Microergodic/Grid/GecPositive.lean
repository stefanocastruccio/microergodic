import Mathlib
import Microergodic.Grid.LogAliasedProfile
import GaussianLean.Lattice.SingularBallIntegrals

/-!
# `G_{e,c}` is positive definite
(paper: Section `app:gridbeta`, proof of Theorem 5(b), item "`G_{e,c}` is positive definite":
"If `∑_ic_iΦ_i + c_βΦ_β = 0`, the relation holds pointwise on `{0<|u|≤cπ}`, by continuity. Let `u = ty` with
`t ↓ 0`. If some `c_i ≠ 0` with `γ_i > 0`, take the largest such `i`; multiplying by `t^{γ_i}` and letting `t → 0`
along a direction with `ẽ_i(y) ≠ 0` gives `c_i = 0` … Then `c_0 + c_β{-2log(t/cπ) + L_c(ty)} = 0` for all small `t`,
and `L_c` is bounded, so `c_β = 0` and `c_0 = 0`.")

* `GridModelD.lcHyp`: the hypotheses `LcHyp` on `L_c` hold for the model (Assumptions `ass:C`, `ass:D`);
* `GcHyp.PsiGc_indep`: linear independence of `Φ_0, …, Φ_J, Φ_β` modulo null functions on `{|u| ≤ cπ}`;
* `GcHyp.gridGe_posDef`: **`G_{e,c}` is positive definite**, and `GridModelD.gridGe_posDef`.
-/

open MeasureTheory Filter Metric Set GaussianLean Matrix
open scoped Real Topology

namespace Microergodic

set_option linter.unusedSectionVars false

variable {d J : ℕ}

@[simp] lemma PsiGc_castSucc (e : Fin (J + 1) → Freq d → ℝ) (β : ℝ) (γ : Fin (J + 1) → ℝ) (ℓ₀ : Freq d → ℝ)
    (c : ℝ) (i : Fin (J + 1)) : PsiGc e β γ ℓ₀ c i.castSucc = PhiG e β γ i := by
  funext u; simp [PsiGc, PhiG]

@[simp] lemma PsiGc_last (e : Fin (J + 1) → Freq d → ℝ) (β : ℝ) (γ : Fin (J + 1) → ℝ) (ℓ₀ : Freq d → ℝ)
    (c : ℝ) : PsiGc e β γ ℓ₀ c (Fin.last _) = phiBetaC (e 0) ℓ₀ β c := by
  simp [PsiGc]

namespace GcHyp

variable {e : Fin (J + 1) → Freq d → ℝ} {β : ℝ} {γ : Fin (J + 1) → ℝ} {c : ℝ} (H : GcHyp e β γ c)
include H

/-- `g_0 ≡ 1` on the punctured ball. -/
lemma gDir_zero {u : Freq d} (hu : u ∈ puncBall d (c * π)) (hγ0 : γ 0 = 0) : gDir e β γ 0 u = 1 := by
  obtain ⟨m, hm, hden⟩ := H.exists_den_lb
  have hD := lt_of_lt_of_le hm (hden u hu)
  unfold gDir
  rw [hγ0, add_zero]
  exact div_self hD.ne'

/-- **Linear independence of `Φ_0, …, Φ_J, Φ_β`** modulo null functions on `{|u| ≤ cπ}`. -/
theorem PsiGc_indep {ℓ₀ : Freq d → ℝ} (HL : LcHyp (e 0) ℓ₀ β c) (hγ0 : γ 0 = 0) (a : Fin (J + 2) → ℝ)
    (h : ∀ᵐ u ∂(volume.restrict (closedBall (0 : Freq d) (c * π))), ∑ i, a i * PsiGc e β γ ℓ₀ c i u = 0) :
    a = 0 := by
  set b : Fin (J + 1) → ℝ := fun i => a i.castSucc
  set cβ := a (Fin.last _)
  have hsum : ∀ u, ∑ i, a i * PsiGc e β γ ℓ₀ c i u =
      ∑ i, b i * PhiG e β γ i u + cβ * phiBetaC (e 0) ℓ₀ β c u := by
    intro u; rw [Fin.sum_univ_castSucc]; simp [b, cβ]
  set F : Freq d → ℝ := fun u => ∑ i, b i * PhiG e β γ i u + cβ * phiBetaC (e 0) ℓ₀ β c u
  set U : Set (Freq d) := ball 0 (c * π) \ {0}
  have hUo : IsOpen U := isOpen_ball.sdiff isClosed_singleton
  have hUV : U ⊆ puncBall d (c * π) := fun u hu => ⟨ball_subset_closedBall hu.1, hu.2⟩
  have hFc : ContinuousOn F U :=
    ((continuousOn_finsetSum _ fun i _ => continuousOn_const.mul (H.continuousOn_Phi i)).add
      (continuousOn_const.mul HL.continuousOn_phiBetaC)).mono hUV
  have hae : F =ᵐ[volume.restrict U] fun _ => 0 := by
    refine ae_restrict_of_ae_restrict_of_subset (fun u hu => ball_subset_closedBall hu.1) ?_
    filter_upwards [h] with u hu
    rw [hsum] at hu; exact hu
  have hEq := Measure.eqOn_open_of_ae_eq hae hUo hFc continuousOn_const
  obtain ⟨CL, hCL0, hCL⟩ := HL.Lc_bdd
  have hr := H.r_pos
  -- the relation along a ray
  have hray : ∀ y : Freq d, ‖y‖ = 1 → ∀ s : ℝ, 0 < s → s < c * π →
      ∑ i, b i * (s ^ (-γ i) * gDir e β γ i (s • y)) +
        cβ * (-(2 * Real.log (s / (c * π)) - Lc (e 0) ℓ₀ β (s • y))) = 0 := by
    intro y hy s hs0 hs1
    have hn : ‖s • y‖ = s := by rw [norm_smul, hy, mul_one, Real.norm_of_nonneg hs0.le]
    have hU : s • y ∈ U := by
      refine ⟨by rw [mem_ball_zero_iff, hn]; exact hs1, fun h0 => ?_⟩
      have : ‖s • y‖ = 0 := by rw [show s • y = 0 from h0, norm_zero]
      rw [hn] at this; linarith
    have := hEq hU
    simp only [F, PhiG, phiBetaC, hn] at this
    exact this
  have hmemP : ∀ y : Freq d, ‖y‖ = 1 → ∀ s : ℝ, 0 < s → s ≤ c * π → s • y ∈ puncBall d (c * π) := by
    intro y hy s hs0 hs1
    have hn : ‖s • y‖ = s := by rw [norm_smul, hy, mul_one, Real.norm_of_nonneg hs0.le]
    refine ⟨by rw [mem_closedBall_zero_iff, hn]; exact hs1, fun h0 => ?_⟩
    have : ‖s • y‖ = 0 := by rw [show s • y = 0 from h0, norm_zero]
    rw [hn] at this; linarith
  have hcβ : cβ = 0 := by
    by_cases hb : ∀ i : Fin (J + 1), i ≠ 0 → b i = 0
    · obtain ⟨y, hy, -⟩ := H.e_ne 0
      have hy1 : ‖y‖ = 1 := mem_sphere_zero_iff_norm.1 hy
      by_contra hne
      set X := CL + |b 0 / cβ| + 1
      set s := c * π * Real.exp (-X)
      have hs0 : 0 < s := by positivity
      have hX : 0 < X := by positivity
      have hs1 : s < c * π := by
        have : Real.exp (-X) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
        simp only [s]; nlinarith
      have h0 := hray y hy1 s hs0 hs1
      have hsimp : ∑ i, b i * (s ^ (-γ i) * gDir e β γ i (s • y)) = b 0 := by
        rw [Finset.sum_eq_single 0 (fun i _ hi => by rw [hb i hi, zero_mul]) (by simp)]
        rw [hγ0, neg_zero, Real.rpow_zero, H.gDir_zero (hmemP y hy1 s hs0 hs1.le) hγ0, one_mul, mul_one]
      rw [hsimp] at h0
      have hlog : Real.log (s / (c * π)) = -X := by
        simp only [s]; rw [mul_div_cancel_left₀ _ hr.ne', Real.log_exp]
      rw [hlog] at h0
      have hL := hCL (s • y) (hmemP y hy1 s hs0 hs1.le)
      have : Lc (e 0) ℓ₀ β (s • y) = -(b 0 / cβ) - 2 * X := by
        field_simp
        linarith
      rw [this] at hL
      have : 2 * X - |b 0 / cβ| ≤ |-(b 0 / cβ) - 2 * X| := by
        rw [show -(b 0 / cβ) - 2 * X = -(2 * X - -(b 0 / cβ)) by ring, abs_neg]
        have := abs_sub_abs_le_abs_sub (2 * X) (-(b 0 / cβ))
        rwa [abs_neg, abs_of_pos (by linarith : 0 < 2 * X)] at this
      simp only [X] at this hL
      linarith [abs_nonneg (b 0 / cβ)]
    · exfalso
      push Not at hb
      obtain ⟨i₀, hi₀, hbi₀⟩ := hb
      have hS : (Finset.univ.filter fun i => b i ≠ 0).Nonempty := ⟨i₀, by simp [hbi₀]⟩
      set j := (Finset.univ.filter fun i => b i ≠ 0).max' hS
      have hj : b j ≠ 0 := by
        have := Finset.max'_mem _ hS
        simpa using this
      have hle : ∀ i, b i ≠ 0 → i ≤ j := fun i hi => Finset.le_max' _ i (by simp [hi])
      have hj0 : 0 < γ j := by
        rw [← hγ0]
        exact H.gamma_mono (lt_of_lt_of_le (Fin.pos_iff_ne_zero.2 hi₀) (hle i₀ hbi₀))
      obtain ⟨y, hy, hey⟩ := H.e_ne j
      have hy1 : ‖y‖ = 1 := mem_sphere_zero_iff_norm.1 hy
      set φ : ℝ → ℝ := fun s => ∑ i, b i * (s ^ (γ j - γ i) * gDir e β γ i (s • y)) +
        cβ * (-(2 * (s ^ γ j * Real.log s) - 2 * Real.log (c * π) * s ^ γ j - s ^ γ j * Lc (e 0) ℓ₀ β (s • y)))
      have hφ0 : φ =ᶠ[𝓝[>] 0] fun _ => 0 := by
        filter_upwards [Ioo_mem_nhdsGT hr] with s hs
        have h0 := hray y hy1 s hs.1 hs.2
        calc φ s = s ^ γ j * (∑ i, b i * (s ^ (-γ i) * gDir e β γ i (s • y)) +
              cβ * (-(2 * Real.log (s / (c * π)) - Lc (e 0) ℓ₀ β (s • y)))) := by
              rw [Real.log_div hs.1.ne' hr.ne']
              simp only [φ, mul_add, Finset.mul_sum]
              congr 1
              · refine Finset.sum_congr rfl fun i _ => ?_
                rw [sub_eq_add_neg, Real.rpow_add hs.1]; ring
              · ring
          _ = 0 := by rw [h0, mul_zero]
      -- `s^{γ_j} L_c(sy) → 0` since `L_c` is bounded
      have hLc : Tendsto (fun s : ℝ => s ^ γ j * Lc (e 0) ℓ₀ β (s • y)) (𝓝[>] 0) (𝓝 0) := by
        have h1 : Tendsto (fun s : ℝ => s ^ γ j * CL) (𝓝[>] 0) (𝓝 0) := by
          simpa using (tendsto_rpow_zero hj0).mul_const CL
        refine squeeze_zero_norm' ?_ h1
        filter_upwards [Ioo_mem_nhdsGT hr] with s hs
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hs.1 _)]
        exact mul_le_mul_of_nonneg_left (hCL _ (hmemP y hy1 s hs.1 hs.2.le))
          (Real.rpow_nonneg hs.1.le _)
      have hlim : Tendsto φ (𝓝[>] 0) (𝓝 ((∑ i, if i = j then b j * (e j y / e 0 y) else 0) +
          cβ * (-(2 * 0 - 2 * Real.log (c * π) * 0 - 0)))) := by
        refine Tendsto.add (tendsto_finsetSum _ fun i _ => ?_) (Tendsto.const_mul _ (Tendsto.neg
          (((((tendsto_rpow_mul_log hj0).const_mul 2).sub
            ((tendsto_rpow_zero hj0).const_mul (2 * Real.log (c * π))))).sub hLc)))
        by_cases hij : i = j
        · rw [ite_eq_left hij]
          subst hij
          have e1 : (fun s : ℝ => b j * (s ^ (γ j - γ j) * gDir e β γ j (s • y))) =
              fun s => b j * gDir e β γ j (s • y) := by
            funext s; rw [sub_self, Real.rpow_zero, one_mul]
          rw [e1]; exact (H.tendsto_gDir j hy).const_mul _
        · rw [ite_eq_right hij]
          by_cases hbi : b i = 0
          · simp only [hbi, zero_mul]; exact tendsto_const_nhds
          · have hlt : i < j := lt_of_le_of_ne (hle i hbi) hij
            have hγ : 0 < γ j - γ i := sub_pos.2 (H.gamma_mono hlt)
            have := ((tendsto_rpow_zero hγ).mul (H.tendsto_gDir i hy)).const_mul (b i)
            simpa using this
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, mul_zero, sub_zero, neg_zero,
        add_zero] at hlim
      have hlim0 := tendsto_nhds_unique hlim (tendsto_const_nhds.congr' hφ0.symm)
      have he0 := H.e0_pos y hy
      rcases mul_eq_zero.1 hlim0 with h1 | h1
      · exact hj h1
      · exact hey ((div_eq_zero_iff.1 h1).resolve_right he0.ne')
  have hPhi : ∀ᵐ u ∂(volume.restrict (closedBall (0 : Freq d) (c * π))),
      ∑ i, b i * PhiG e β γ i u = 0 := by
    filter_upwards [h] with u hu
    rw [hsum, hcβ, zero_mul, add_zero] at hu; exact hu
  have hb0 := H.Phi_indep b hPhi
  funext i
  induction i using Fin.lastCases with
  | last => exact hcβ
  | cast i => exact congr_fun hb0 i

/-- `Φ_iΦ_j ∈ L¹(|u| ≤ cπ)` for non-boundary coordinates. -/
theorem integrableOn_PsiGc_mul {ℓ₀ : Freq d → ℝ} (HL : LcHyp (e 0) ℓ₀ β c) (i j : Fin (J + 2))
    (hi : ¬ bdE (d := d) γ i) (hj : ¬ bdE (d := d) γ j) :
    IntegrableOn (fun u => PsiGc e β γ ℓ₀ c i u * PsiGc e β γ ℓ₀ c j u) (closedBall 0 (c * π)) := by
  have hd := H.d_pos
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  -- profile bounds: `|Ψ_i(u)| ≤ A|u|^{-a_i}` with `a_i < d/2`
  have hprof : ∀ i : Fin (J + 2), ¬ bdE (d := d) γ i → ∃ A a : ℝ, 0 ≤ A ∧ a < (d : ℝ) / 2 ∧
      ContinuousOn (PsiGc e β γ ℓ₀ c i) (puncBall d (c * π)) ∧
      ∀ u ∈ puncBall d (c * π), |PsiGc e β γ ℓ₀ c i u| ≤ A * ‖u‖ ^ (-a) := by
    intro i hi
    induction i using Fin.lastCases with
    | last =>
      obtain ⟨A, hA0, hA⟩ := HL.phiBetaC_bound (t := (d : ℝ) / 4) (by positivity)
      refine ⟨A, (d : ℝ) / 4, hA0, by linarith, ?_, ?_⟩
      · rw [PsiGc_last]; exact HL.continuousOn_phiBetaC
      · intro u hu; rw [PsiGc_last]; exact hA u hu
    | cast i =>
      rw [bdE_castSucc] at hi
      have hγ : γ i < d / 2 := lt_of_le_of_ne (H.gamma_le i) hi
      obtain ⟨C, hC0, hC⟩ := H.gDir_bdd i
      refine ⟨C, γ i, hC0, hγ, ?_, ?_⟩
      · rw [PsiGc_castSucc]; exact H.continuousOn_Phi i
      · intro u hu
        rw [PsiGc_castSucc, PhiG, abs_mul, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), mul_comm]
        exact mul_le_mul_of_nonneg_right (hC u hu) (Real.rpow_nonneg (norm_nonneg _) _)
  obtain ⟨A₁, a₁, hA₁, ha₁, hc₁, hb₁⟩ := hprof i hi
  obtain ⟨A₂, a₂, hA₂, ha₂, hc₂, hb₂⟩ := hprof j hj
  refine integrableOn_closedBall_of_rpow_bound hd (s := a₁ + a₂) (A := A₁ * A₂) (by linarith)
    (hc₁.mul hc₂) fun u hu => ?_
  have hu0 : 0 < ‖u‖ := norm_pos_iff.2 hu.2
  rw [abs_mul, neg_add, Real.rpow_add hu0]
  calc |PsiGc e β γ ℓ₀ c i u| * |PsiGc e β γ ℓ₀ c j u| ≤ (A₁ * ‖u‖ ^ (-a₁)) * (A₂ * ‖u‖ ^ (-a₂)) :=
        mul_le_mul (hb₁ u hu) (hb₂ u hu) (abs_nonneg _) (by positivity)
    _ = _ := by ring

/-- **`G_{e,c}` is positive definite.** -/
theorem gridGe_posDef {ℓ₀ : Freq d → ℝ} (HL : LcHyp (e 0) ℓ₀ β c) (hγ0 : γ 0 = 0) :
    (gridGe e β γ ℓ₀ c).PosDef := by
  classical
  have key := corrMatrix_posDef (μ := volume.restrict (closedBall (0 : Freq d) (c * π))) (PsiGc e β γ ℓ₀ c)
    (bdE (d := d) γ) (fun i j hi hj => H.integrableOn_PsiGc_mul HL i j hi hj)
    (fun a _ h => H.PsiGc_indep HL hγ0 a h)
  unfold gridGe
  convert key using 1

end GcHyp

namespace GridModelD

variable {D : GridDesign d J} {f : Freq d → ℝ} {μ : Fin (J + 1) → ℝ} {bF eF ℓ : ℝ → Fin (J + 1) → Freq d → ℝ}
  {𝓑 : Set ℝ} {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR : ℝ} (M : GridModelD D f μ bF eF ℓ 𝓑 β γ γR)
include M

lemma ell_cont : ContinuousOn (ℓ β 0) (sphere 0 1) := by
  have h := (M.assD.ell_C2 β M.assD.mem 0).continuousOn
  have hsub : sphere (0 : Freq d) 1 ⊆ puncture (Freq d) := fun y hy => by
    have : ‖y‖ = 1 := mem_sphere_zero_iff_norm.1 hy
    simp only [puncture]
    rintro rfl; simp at this
  refine (h.mono hsub).congr fun y hy => ?_
  have : ‖y‖ = 1 := mem_sphere_zero_iff_norm.1 hy
  simp [this]

/-- **The hypotheses on `L_c`** hold for the model. -/
theorem lcHyp : LcHyp (eF β 0) (ℓ β 0) β D.c where
  c_pos := M.model.design.c_pos
  c_lt_one := M.model.design.c_lt_one
  two_beta := M.model.two_beta
  e_cont := M.model.basis.e_cont 0
  e_pos := M.model.basis.e0_pos
  ell_cont := M.ell_cont

/-- **`G_{e,c}` is positive definite** for the model of Theorem `thm:grid`(b). -/
theorem gridGe_posDef : (gridGe (eF β) β γ (ℓ β 0) D.c).PosDef :=
  M.model.toGridModelPaper.gcHyp.gridGe_posDef M.lcHyp M.model.gamma_zero

end GridModelD

end Microergodic

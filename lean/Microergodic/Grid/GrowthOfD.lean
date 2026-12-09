import Mathlib
import Microergodic.Grid.Theorem5Shift
import Microergodic.Theorem3.BoundaryLogConstant

/-!
# Secondary claims of Theorem `thm:grid`: the growth of `D_N` and of `D^e_{N,ββ}` on the grid
(paper: Theorem `thm:grid`(a) "Moreover `D_{N,jj} ≍ h^{2γ_j-d}` for `γ_j < d/2` and
`D_{N,JJ} ∼ ½‖ẽ_J‖²(L/2π)^d log(1/h)` if `γ_J = d/2`", and (b) "`D^e_{N,ββ} ∼ μ_0²½(L/2πh)^d
∫_{|u| ≤ cπ}{2log(|u|/cπ) - L_c(u)}²du`")

Gridded counterparts of `Theorem3.GrowthOfD`/`Theorem3.BoundaryLogConstant`/`Theorem3.DiagonalConstants`, from the grid regressor expansion
`a^h_j(k) = |k|^{-γ_j}g_j(hk) + o(|k|^{-γ_j})` (`expansion_of_smoothing` with `gridJetSmoothing`, `gridWindowFacts`):

* `GridModelPaper.gramDiag_scaled_tendsto`: `h^{d-2γ_j}D_{N,jj} → ½(L/2π)^d∫_{|u| ≤ cπ}|u|^{-2γ_j}g_j² > 0`
  (`γ_j < d/2`), and `gramDiag_asymp`: `c h^{2γ_j-d} ≤ D_{N,jj} ≤ C h^{2γ_j-d}` eventually;
* `GridModelPaper.gramDiag_boundary_tendsto`: `D_{N,jj}/log(1/h) → ½(L/2π)^d‖ẽ_j‖²_σ` (`γ_j = d/2`), with
  `‖ẽ_j‖²_σ = sphInt (dirC e j)²`; the aliasing correction is `|g_j(u) - ẽ_j(u/|u|)| ≤ C|u|^d`
  (`GcHyp.gDir_sub_dirC_le`), whose contribution `O(h^d #𝒦_N) = O(1)` is negligible against `log(1/h)`;
* `GridModelD.gramDiag_beta_tendsto`: `h^d D^e_{N,ββ} → μ_0²·½(L/2π)^d∫_{|u| ≤ cπ}Φ_β²`,
  `Φ_β(u) = -{2log(|u|/cπ) - L_c(u)}` (`phiBetaC`), for the paper's `λ_N`;
* the same for the paper's design (`GridModelPaperC2W`, `GridModelDW`): `*_W`.
-/

open MeasureTheory Filter Matrix GaussianLean Finset Metric
open scoped Real Topology

namespace Microergodic

set_option linter.unusedSectionVars false

variable {d J : ℕ}

/-! ### The aliasing correction `g_j - ẽ_j` -/

namespace GcHyp

variable {e : Fin (J + 1) → Freq d → ℝ} {β : ℝ} {γ : Fin (J + 1) → ℝ} {c : ℝ} (H : GcHyp e β γ c)
include H

/-- `|g_j(u) - ẽ_j(u/|u|)| ≤ C|u|^d` on `{0 < |u| ≤ cπ}`. -/
theorem gDir_sub_dirC_le (j : Fin (J + 1)) :
    ∃ C ≥ 0, ∀ u ∈ puncBall d (c * π), |gDir e β γ j u - dirC e j u| ≤ C * ‖u‖ ^ (d : ℝ) := by
  obtain ⟨y0, hy0, -⟩ := H.e_ne 0
  obtain ⟨y, hy, hmin⟩ := (isCompact_sphere (0 : Freq d) 1).exists_isMinOn ⟨y0, hy0⟩ (H.e_cont 0)
  set m0 := e 0 y
  have hm0 : 0 < m0 := H.e0_pos y hy
  obtain ⟨Me, hMe⟩ := (isCompact_sphere (0 : Freq d) 1).exists_bound_of_continuousOn (H.e_cont j)
  obtain ⟨Me0, hMe0⟩ := (isCompact_sphere (0 : Freq d) 1).exists_bound_of_continuousOn (H.e_cont 0)
  obtain ⟨MA, hMA⟩ := (isCompact_closedBall (0 : Freq d) (c * π)).exists_bound_of_continuousOn
    (H.continuousOn_alias j _ (H.s_gt j))
  obtain ⟨MA0, hMA0⟩ := (isCompact_closedBall (0 : Freq d) (c * π)).exists_bound_of_continuousOn
    (H.continuousOn_alias 0 _ H.two_beta)
  have h0b : (0 : Freq d) ∈ closedBall (0 : Freq d) (c * π) := mem_closedBall_self H.r_pos.le
  have hMe0' : 0 ≤ Me0 := (norm_nonneg _).trans (hMe0 y hy)
  have hMe' : 0 ≤ Me := (norm_nonneg _).trans (hMe y hy)
  have hMA' : 0 ≤ MA := (norm_nonneg _).trans (hMA 0 h0b)
  have hMA0' : 0 ≤ MA0 := (norm_nonneg _).trans (hMA0 0 h0b)
  have hγj := H.gamma_nonneg j
  have hβd : (0 : ℝ) ≤ 2 * β - d := by linarith [H.two_beta]
  set K := Me0 * π ^ γ j * MA + Me * MA0
  have hK : 0 ≤ K := by positivity
  refine ⟨π ^ (2 * β - d) * K / (m0 * m0), by positivity, fun u hu => ?_⟩
  obtain ⟨hu0, hur⟩ := mem_of_punc hu
  have hr : 0 < ‖u‖ := norm_pos_iff.2 hu0
  have hrπ : ‖u‖ ≤ π := hur.trans H.r_le_pi
  set r := ‖u‖
  set n := e j (r⁻¹ • u)
  set d0 := e 0 (r⁻¹ • u)
  set A := aliasSum (e j) (2 * β + γ j) u
  set A0 := aliasSum (e 0) (2 * β) u
  have hsph := normalize_mem_sphere hu0
  have hd0 : m0 ≤ d0 := hmin hsph
  have hA0 : 0 ≤ A0 := aliasSum_nonneg (fun y hy => (H.e0_pos y hy).le) _ hrπ
  have hn : |n| ≤ Me := by have := hMe _ hsph; rwa [Real.norm_eq_abs] at this
  have hd0b : |d0| ≤ Me0 := by have := hMe0 _ hsph; rwa [Real.norm_eq_abs] at this
  have hA : |A| ≤ MA := by have := hMA u hu.1; rwa [Real.norm_eq_abs] at this
  have hA0b : |A0| ≤ MA0 := by have := hMA0 u hu.1; rwa [Real.norm_eq_abs] at this
  have hp2 : 0 < r ^ (2 * β) := Real.rpow_pos_of_pos hr _
  have hden : m0 ≤ d0 + r ^ (2 * β) * A0 := by nlinarith
  have hdenp : 0 < d0 + r ^ (2 * β) * A0 := lt_of_lt_of_le hm0 hden
  have hd0p : 0 < d0 := lt_of_lt_of_le hm0 hd0
  have hsplit : r ^ (2 * β + γ j) = r ^ (2 * β) * r ^ γ j := Real.rpow_add hr _ _
  have hdiff : gDir e β γ j u - dirC e j u =
      r ^ (2 * β) * (d0 * r ^ γ j * A - n * A0) / ((d0 + r ^ (2 * β) * A0) * d0) := by
    have hg : gDir e β γ j u = (n + r ^ (2 * β + γ j) * A) / (d0 + r ^ (2 * β) * A0) := rfl
    have hc : dirC e j u = n / d0 := rfl
    rw [hg, hc, hsplit, div_sub_div _ _ hdenp.ne' hd0p.ne']
    congr 1; ring
  have hrγ : r ^ γ j ≤ π ^ γ j := Real.rpow_le_rpow hr.le hrπ hγj
  have hnum : |d0 * r ^ γ j * A - n * A0| ≤ K := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hr _)]
    have h1 : |d0| * r ^ γ j * |A| ≤ Me0 * π ^ γ j * MA := by
      gcongr
    have h2 : |n| * |A0| ≤ Me * MA0 := by gcongr
    linarith
  have hr2 : r ^ (2 * β) ≤ π ^ (2 * β - d) * r ^ (d : ℝ) := by
    have : r ^ (2 * β) = r ^ (2 * β - d) * r ^ (d : ℝ) := by rw [← Real.rpow_add hr]; ring_nf
    rw [this]
    gcongr
  rw [hdiff, abs_div, abs_mul, abs_of_pos hp2, abs_of_pos (mul_pos hdenp hd0p)]
  rw [div_le_iff₀ (mul_pos hdenp hd0p)]
  have hmm : m0 * m0 ≤ (d0 + r ^ (2 * β) * A0) * d0 := mul_le_mul hden hd0 hm0.le hdenp.le
  calc r ^ (2 * β) * |d0 * r ^ γ j * A - n * A0| ≤ π ^ (2 * β - d) * r ^ (d : ℝ) * K :=
        mul_le_mul hr2 hnum (abs_nonneg _) (by positivity)
    _ = π ^ (2 * β - d) * K / (m0 * m0) * r ^ (d : ℝ) * (m0 * m0) := by field_simp
    _ ≤ π ^ (2 * β - d) * K / (m0 * m0) * r ^ (d : ℝ) * ((d0 + r ^ (2 * β) * A0) * d0) := by gcongr

end GcHyp

/-! ### `D_{N,jj}` on the grid -/

namespace GridModelPaper

variable {D : GridDesign d J} {f : Freq d → ℝ} {μ : Fin (J + 1) → ℝ} {e : Fin (J + 1) → Freq d → ℝ}
  {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR : ℝ} (M : GridModelPaper D f μ e β γ γR)
include M

/-- The grid regressor expansion for the model. -/
theorem regExpansion : GridRegExpansion D e β γ :=
  M.expansion_of_smoothing M.gridWindowFacts M.gridJetSmoothing

/-- **`D_{N,jj}`, `γ_j < d/2`**: `h^{d-2γ_j}D_{N,jj} → ½(L/2π)^d∫_{|u| ≤ cπ}|u|^{-2γ_j}g_j² > 0`. -/
theorem gramDiag_scaled_tendsto {j : Fin (J + 1)} (hj : γ j < d / 2) :
    Tendsto (fun N => D.h N ^ ((d : ℝ) - 2 * γ j) * gramDiag (D.K N) (D.a N) j) atTop
      (𝓝 ((D.L / (2 * π)) ^ d * gcInt e β γ D.c j j / 2)) ∧
    0 < (D.L / (2 * π)) ^ d * gcInt e β γ D.c j j / 2 := by
  refine ⟨(M.gram_scaled_tendsto M.gridWindowFacts M.regExpansion j j (by linarith)).congr fun N => ?_, ?_⟩
  · rw [gramOn_apply_diag, show γ j + γ j = 2 * γ j by ring]
  · have := M.design.L_pos; have := M.gcInt_diag_pos hj; positivity

/-- **`D_{N,jj} ≍ h^{2γ_j-d}`** for `γ_j < d/2`. -/
theorem gramDiag_asymp {j : Fin (J + 1)} (hj : γ j < d / 2) :
    ∃ c > 0, ∃ C, ∀ᶠ N in atTop, c * D.h N ^ (2 * γ j - d) ≤ gramDiag (D.K N) (D.a N) j ∧
      gramDiag (D.K N) (D.a N) j ≤ C * D.h N ^ (2 * γ j - d) := by
  obtain ⟨hT, hP⟩ := M.gramDiag_scaled_tendsto hj
  set P := (D.L / (2 * π)) ^ d * gcInt e β γ D.c j j / 2
  refine ⟨P / 2, by positivity, 2 * P, ?_⟩
  filter_upwards [hT.eventually (lt_mem_nhds (show P / 2 < P by linarith)),
    hT.eventually (gt_mem_nhds (show P < 2 * P by linarith))] with N h1 h2
  have hh := M.design.h_pos N
  have hx : D.h N ^ ((d : ℝ) - 2 * γ j) * D.h N ^ (2 * γ j - d) = 1 := by
    rw [← Real.rpow_add hh]; simp
  have hp : 0 < D.h N ^ (2 * γ j - d) := Real.rpow_pos_of_pos hh _
  have e : gramDiag (D.K N) (D.a N) j =
      D.h N ^ ((d : ℝ) - 2 * γ j) * gramDiag (D.K N) (D.a N) j * D.h N ^ (2 * γ j - d) := by
    rw [mul_comm (D.h N ^ ((d : ℝ) - 2 * γ j)), mul_assoc, hx, mul_one]
  constructor
  · rw [e]; exact mul_le_mul_of_nonneg_right h1.le hp.le
  · rw [e]; exact mul_le_mul_of_nonneg_right h2.le hp.le

/-- **`D_{N,jj}`, boundary `γ_j = d/2`**: `D_{N,jj}/log(1/h) → ½(L/2π)^d‖ẽ_j‖²_σ`. -/
theorem gramDiag_boundary_tendsto {j : Fin (J + 1)} (hj : γ j = d / 2) :
    Tendsto (fun N => gramDiag (D.K N) (D.a N) j / Real.log (1 / D.h N)) atTop
      (𝓝 ((D.L / (2 * π)) ^ d * sphInt (fun y => dirC e j y * dirC e j y) / 2)) := by
  classical
  have H := M.gcHyp
  have hL := M.design.L_pos
  have hK := M.design.K0_pos
  have hd := M.d_pos
  have hcπ : 0 < D.c * π := mul_pos M.design.c_pos Real.pi_pos
  set Rf : ℕ → ℝ := fun N => D.c * π / D.h N
  have hRf : Tendsto Rf atTop atTop :=
    (M.inv_h_tendsto.const_mul_atTop hcπ).congr fun N => by simp only [Rf, div_eq_mul_inv]
  have hlogR : Tendsto (fun N => Real.log (Rf N)) atTop atTop := Real.tendsto_log_atTop.comp hRf
  obtain ⟨η, hη, hX⟩ := M.regExpansion
  obtain ⟨Cg, hCg0, hCg⟩ := H.gDir_bdd j
  obtain ⟨Cδ, hCδ0, hCδ⟩ := H.gDir_sub_dirC_le j
  set Cc := Cg + Cδ * (D.c * π) ^ (d : ℝ)
  set Cq := Cδ * (Cg + Cc)
  -- the polar main term
  set ψ : Freq d → ℝ := fun y => dirC e j y * dirC e j y
  have hψc : ContinuousOn ψ (sphere 0 1) := by
    have h : ContinuousOn (dirC e j) (sphere (0 : Freq d) 1) := by
      refine ((M.basis.e_cont j).div (M.basis.e_cont 0) fun y hy => (M.basis.e0_pos y hy).ne').congr
        fun y hy => ?_
      have : ‖y‖ = 1 := by simpa using hy
      simp only [dirC, this, inv_one, one_smul, Pi.div_apply]
    exact h.mul h
  have hψe : ∀ y, ψ (-y) = ψ y := fun y => by simp only [ψ, dirC_neg M.basis.e_even]
  have hmain := (tendsto_wsum_freqSet_div_log_polar hd hL hK hψc hψe).comp hRf
  have hiso := (tendsto_sum_freqSet_inv_dim_div_log hd hL hK).comp hRf
  set w : (Fin d → ℤ) → ℝ := fun k => ‖freqPt D.L k‖ ^ (-(d : ℝ))
  set η' : (Fin d → ℤ) → ℝ := fun k => |η k| * (|η k| + 2 * Cg)
  have hη' : Tendsto η' cofinite (𝓝 0) := by
    have := hη.abs.mul (hη.abs.add (tendsto_const_nhds (x := 2 * Cg)))
    simpa [η'] using this
  have herr := tendsto_sum_abs_mul_div_of_cofinite hη' (w := w) (fun k => Real.rpow_nonneg (norm_nonneg _) _)
    (S := fun N => D.K N) hlogR hiso
  -- the aliasing term: `h^d #𝒦_N = O(1)`
  obtain ⟨C₃, hC₃0, hC₃⟩ := lattice_rpow_sum_le (d := d) (le_refl (0 : ℝ)) (by exact_mod_cast hd)
  set a := 2 * π / D.L
  have ha : 0 < a := by positivity
  have hcard : ∀ N, D.h N ^ (d : ℝ) * ((D.K N).card : ℝ) ≤ (a ^ d)⁻¹ * C₃ * (D.c * π) ^ (d : ℝ) := by
    intro N
    have hh := M.design.h_pos N
    have h1 := hC₃ a ha (Rf N) (by positivity) (D.K N) fun m hm =>
      ⟨freqPt_ne_zero_of_mem hL hK (D.K_subset_fullSet hL N hm), (norm_freq_bounds D hL hm).2⟩
    simp only [neg_zero, Real.rpow_zero, Finset.sum_const, nsmul_eq_mul, mul_one, sub_zero] at h1
    have hpos : 0 < a ^ d := by positivity
    have e1 : D.h N ^ (d : ℝ) * Rf N ^ (d : ℝ) = (D.c * π) ^ (d : ℝ) := by
      simp only [Rf]; rw [← Real.mul_rpow hh.le (by positivity)]; congr 1; field_simp
    have h2 : ((D.K N).card : ℝ) ≤ (a ^ d)⁻¹ * (C₃ * Rf N ^ (d : ℝ)) := by
      rw [le_inv_mul_iff₀ hpos]; exact h1
    calc D.h N ^ (d : ℝ) * ((D.K N).card : ℝ) ≤ D.h N ^ (d : ℝ) * ((a ^ d)⁻¹ * (C₃ * Rf N ^ (d : ℝ))) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = (a ^ d)⁻¹ * C₃ * (D.h N ^ (d : ℝ) * Rf N ^ (d : ℝ)) := by ring
      _ = _ := by rw [e1]
  have halias : Tendsto (fun N => Cq * (D.h N ^ (d : ℝ) * ((D.K N).card : ℝ)) / Real.log (Rf N)) atTop (𝓝 0) := by
    have hb : Tendsto (fun N => Cq * ((a ^ d)⁻¹ * C₃ * (D.c * π) ^ (d : ℝ)) / Real.log (Rf N)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hlogR
    refine squeeze_zero' ?_ ?_ hb
    · filter_upwards [hlogR.eventually_gt_atTop 0] with N hl
      have : 0 ≤ Cq := by positivity
      exact div_nonneg (mul_nonneg this (mul_nonneg (Real.rpow_nonneg (M.design.h_pos N).le _)
        (Nat.cast_nonneg _))) hl.le
    · filter_upwards [hlogR.eventually_gt_atTop 0] with N hl
      have : 0 ≤ Cq := by positivity
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hcard N) this) hl.le
  -- comparison of `D_{N,jj}` with the polar sum
  have hdiff : Tendsto (fun N => (gramDiag (D.K N) (D.a N) j - wsum ψ D.L (D.K N)) / Real.log (Rf N)) atTop
      (𝓝 0) := by
    have hsum := herr.add halias
    rw [zero_add] at hsum
    refine squeeze_zero_norm' ?_ hsum
    filter_upwards [hX, hlogR.eventually_gt_atTop 0] with N hN hl
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hl, ← add_div]
    refine div_le_div_of_nonneg_right ?_ hl.le
    rw [gramDiag, wsum, ← Finset.sum_sub_distrib, show Cq * (D.h N ^ (d : ℝ) * ((D.K N).card : ℝ)) =
      ∑ k ∈ D.K N, Cq * D.h N ^ (d : ℝ) by rw [Finset.sum_const, nsmul_eq_mul]; ring, ← Finset.sum_add_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk => ?_)
    have hku := M.smul_freq_mem_punc hk
    have hk0 : 0 < ‖freqPt D.L k‖ := M.norm_pos_of_full (D.K_subset_fullSet hL N hk)
    have hh := M.design.h_pos N
    set x := ‖freqPt D.L k‖
    set u := D.h N • freqPt D.L k
    set p := x ^ (-γ j)
    set g := gDir e β γ j u
    set cc := dirC e j (freqPt D.L k)
    have hp : p ^ 2 = w k := by
      show (x ^ (-γ j)) ^ 2 = x ^ (-(d : ℝ))
      rw [← Real.rpow_natCast, ← Real.rpow_mul hk0.le, hj]; norm_num
    have hcu : dirC e j u = cc := dirC_smul e j hh _
    have hhom : homExt ψ (freqPt D.L k) = cc * cc := by
      simp only [homExt, ψ, cc]; rw [dirC_smul e j (inv_pos.2 hk0)]
    have hg : |g| ≤ Cg := hCg u hku
    have hgc : |g - cc| ≤ Cδ * ‖u‖ ^ (d : ℝ) := hcu ▸ hCδ u hku
    have hun : ‖u‖ = D.h N * x := by simp only [u, x, norm_smul, Real.norm_of_nonneg hh.le]
    have hux : ‖u‖ ≤ D.c * π := (mem_of_punc hku).2
    have hcc : |cc| ≤ Cc := by
      have h1 : |cc| ≤ |g| + |g - cc| := by
        have := abs_sub_abs_le_abs_sub cc g; rw [abs_sub_comm] at this; linarith [abs_sub_comm g cc]
      have h2 : ‖u‖ ^ (d : ℝ) ≤ (D.c * π) ^ (d : ℝ) := Real.rpow_le_rpow (norm_nonneg _) hux (by positivity)
      calc |cc| ≤ |g| + |g - cc| := h1
        _ ≤ Cg + Cδ * (D.c * π) ^ (d : ℝ) := by gcongr; exact hgc.trans (by gcongr)
    have hw1 : w k * x ^ (d : ℝ) = 1 := by
      simp only [w, x]; rw [← Real.rpow_add hk0]; simp
    -- the two pieces
    have e1 := abs_sq_sub_sq_le (Real.rpow_nonneg hk0.le (-γ j)) (hN k hk j)
    have hsplit : D.a N k j ^ 2 - w k * homExt ψ (freqPt D.L k) =
        (D.a N k j ^ 2 - (p * g) ^ 2) + w k * ((g - cc) * (g + cc)) := by
      rw [hhom, ← hp]; ring
    rw [hsplit]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · refine e1.trans ?_
      rw [hp]
      simp only [η']
      rw [abs_of_nonneg (by positivity : 0 ≤ |η k| * (|η k| + 2 * Cg))]
      have := Real.rpow_nonneg hk0.le (-(d : ℝ))
      have := abs_nonneg (η k)
      gcongr
    · have hwk : 0 ≤ w k := Real.rpow_nonneg hk0.le _
      rw [abs_mul, abs_of_nonneg hwk, abs_mul]
      have hgpc : |g + cc| ≤ Cg + Cc := (abs_add_le _ _).trans (add_le_add hg hcc)
      calc w k * (|g - cc| * |g + cc|) ≤ w k * (Cδ * ‖u‖ ^ (d : ℝ) * (Cg + Cc)) := by gcongr
        _ = Cq * (D.h N ^ (d : ℝ) * (w k * x ^ (d : ℝ))) := by
          rw [hun, Real.mul_rpow hh.le hk0.le]; simp only [Cq]; ring
        _ = Cq * D.h N ^ (d : ℝ) := by rw [hw1, mul_one]
  have hA : Tendsto (fun N => gramDiag (D.K N) (D.a N) j / Real.log (Rf N)) atTop
      (𝓝 ((D.L / (2 * π)) ^ d * sphInt ψ / 2)) := by
    have h := hdiff.add hmain
    rw [zero_add] at h
    refine h.congr' ?_
    filter_upwards [hlogR.eventually_gt_atTop 0] with N hl
    simp only [Function.comp_apply]
    rw [show freqSet d D.L D.K₀ (Rf N) = D.K N from rfl]
    ring
  -- `log R_N / log(1/h) → 1`
  have hlogh := M.log_inv_h_tendsto
  have hratio : Tendsto (fun N => Real.log (Rf N) / Real.log (1 / D.h N)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun N => Real.log (D.c * π) / Real.log (1 / D.h N) + 1) atTop (𝓝 (0 + 1)) :=
      (tendsto_const_nhds.div_atTop hlogh).add tendsto_const_nhds
    rw [zero_add] at h1
    refine h1.congr' ?_
    filter_upwards [hlogh.eventually_gt_atTop 0] with N hl
    have hh := M.design.h_pos N
    simp only [Rf]
    rw [div_eq_mul_one_div (D.c * π), Real.log_mul hcπ.ne' (by positivity)]
    field_simp
  have := hA.mul hratio
  rw [mul_one] at this
  refine this.congr' ?_
  filter_upwards [hlogR.eventually_gt_atTop 0] with N hl
  field_simp

end GridModelPaper

/-! ### `D^e_{N,ββ}` on the grid -/

namespace GridModelD

variable {D : GridDesign d J} {f : Freq d → ℝ} {μ : Fin (J + 1) → ℝ} {bF eF ℓ : ℝ → Fin (J + 1) → Freq d → ℝ}
  {𝓑 : Set ℝ} {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR : ℝ} (M : GridModelD D f μ bF eF ℓ 𝓑 β γ γR)
include M

/-- **`D^e_{N,ββ}`** (Theorem `thm:grid`(b)), for the paper's `λ_N(k) = -μ_0{2log(|k|/N) - L_c(hk)}`:
`h^d D^e_{N,ββ} → μ_0²·½(L/2π)^d∫_{|u| ≤ cπ}{2log(|u|/cπ) - L_c(u)}²du`. -/
theorem gramDiag_beta_tendsto :
    Tendsto (fun N => D.h N ^ (d : ℝ) *
      gramDiag (D.K N) (D.aE (D.lamP (eF β 0) (ℓ β 0) β (μ 0)) N) (Fin.last _)) atTop
      (𝓝 (μ 0 ^ 2 * ((D.L / (2 * π)) ^ d *
        (∫ u in closedBall (0 : Freq d) (D.c * π), phiBetaC (eF β 0) (ℓ β 0) β D.c u ^ 2) / 2))) := by
  have Λ := M.gridLambdaFacts_of (M.gridLambda0_of M.gridLamGrad)
  have hl := bdE_last (d := d) γ
  have hCC := M.cross Λ (Fin.last _) (Fin.last _) hl hl
  rw [M.int_profE] at hCC
  simp only [alE, sF, PsiGc, Fin.snoc_last, add_zero, sub_zero] at hCC
  obtain ⟨hr, hp⟩ := M.gramDiag_lamC_div_lamP Λ
  have hcπ : 0 < D.c * π := mul_pos M.model.design.c_pos Real.pi_pos
  have h := (hr.mul hCC).const_mul ((D.c * π) ^ (d : ℝ))
  have h2 := h.congr' (f₂ := fun N => D.h N ^ (d : ℝ) *
      gramDiag (D.K N) (D.aE (D.lamP (eF β 0) (ℓ β 0) β (μ 0)) N) (Fin.last _)) (by
    filter_upwards [hp] with N hN
    have hh := M.model.design.h_pos N
    have e1 : (D.c * π) ^ (d : ℝ) * (D.R N)⁻¹ ^ (d : ℝ) = D.h N ^ (d : ℝ) := by
      rw [← Real.mul_rpow hcπ.le (inv_nonneg.2 (M.P.R_pos N).le), M.R_eq]; congr 1
      have := M.model.design.c_pos.ne'; field_simp
    rw [gramOn_apply_diag]
    calc (D.c * π) ^ (d : ℝ) * (gramDiag (D.K N) (D.aE (D.lamP (eF β 0) (ℓ β 0) β (μ 0)) N) (Fin.last _) /
          gramDiag (D.K N) (D.aE (D.lamC bF β μ) N) (Fin.last _) * ((D.R N)⁻¹ ^ (d : ℝ) *
            gramDiag (D.K N) (D.aE (D.lamC bF β μ) N) (Fin.last _)))
        = ((D.c * π) ^ (d : ℝ) * (D.R N)⁻¹ ^ (d : ℝ)) *
          gramDiag (D.K N) (D.aE (D.lamP (eF β 0) (ℓ β 0) β (μ 0)) N) (Fin.last _) *
          (gramDiag (D.K N) (D.aE (D.lamC bF β μ) N) (Fin.last _) /
            gramDiag (D.K N) (D.aE (D.lamC bF β μ) N) (Fin.last _)) := by ring
      _ = _ := by rw [e1, div_self hN.ne', mul_one])
  convert h2 using 2
  have hI : ∫ u in closedBall (0 : Freq d) (D.c * π), phiBetaC (eF β 0) (ℓ β 0) β D.c u *
      phiBetaC (eF β 0) (ℓ β 0) β D.c u =
      ∫ u in closedBall (0 : Freq d) (D.c * π), phiBetaC (eF β 0) (ℓ β 0) β D.c u ^ 2 := by
    congr 1; funext u; ring
  rw [hI, Real.rpow_natCast]
  have h' : (π * D.c) ^ d ≠ 0 := pow_ne_zero _ (by rw [mul_comm]; exact hcπ.ne')
  field_simp

end GridModelD

/-! ### The paper's design (`h ≤ h₀`) -/

namespace GridModelPaperC2W

variable {D : GridDesign d J} {f : Freq d → ℝ} {μ : Fin (J + 1) → ℝ} {e : Fin (J + 1) → Freq d → ℝ}
  {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR : ℝ} (M : GridModelPaperC2W D f μ e β γ γR)
include M

/-- `h^{d-2γ_j}D_{N,jj} → ½(L/2π)^d∫_{|u| ≤ cπ}|u|^{-2γ_j}g_j² > 0` (`γ_j < d/2`). -/
theorem gramDiag_scaled_tendsto_W {j : Fin (J + 1)} (hj : γ j < d / 2) :
    Tendsto (fun N => D.h N ^ ((d : ℝ) - 2 * γ j) * gramDiag (D.K N) (D.a N) j) atTop
      (𝓝 ((D.L / (2 * π)) ^ d * gcInt e β γ D.c j j / 2)) ∧
    0 < (D.L / (2 * π)) ^ d * gcInt e β γ D.c j j / 2 := by
  obtain ⟨N₀, M'⟩ := M.exists_shift
  obtain ⟨h1, h2⟩ := M'.toGridModelPaper.gramDiag_scaled_tendsto hj
  exact ⟨(tendsto_add_atTop_iff_nat N₀).1 h1, h2⟩

/-- **`D_{N,jj} ≍ h^{2γ_j-d}`** (`γ_j < d/2`). -/
theorem gramDiag_asymp_W {j : Fin (J + 1)} (hj : γ j < d / 2) :
    ∃ c > 0, ∃ C, ∀ᶠ N in atTop, c * D.h N ^ (2 * γ j - d) ≤ gramDiag (D.K N) (D.a N) j ∧
      gramDiag (D.K N) (D.a N) j ≤ C * D.h N ^ (2 * γ j - d) := by
  obtain ⟨N₀, M'⟩ := M.exists_shift
  obtain ⟨c, hc, C, h⟩ := M'.toGridModelPaper.gramDiag_asymp hj
  refine ⟨c, hc, C, ?_⟩
  filter_upwards [(tendsto_sub_atTop_nat N₀).eventually h, eventually_ge_atTop N₀] with N h1 h2
  obtain ⟨N', rfl⟩ := Nat.exists_eq_add_of_le' h2
  rw [Nat.add_sub_cancel] at h1
  exact h1

/-- **`D_{N,JJ} ∼ ½‖ẽ_J‖²(L/2π)^d log(1/h)`** (`γ_j = d/2`). -/
theorem gramDiag_boundary_tendsto_W {j : Fin (J + 1)} (hj : γ j = d / 2) :
    Tendsto (fun N => gramDiag (D.K N) (D.a N) j / Real.log (1 / D.h N)) atTop
      (𝓝 ((D.L / (2 * π)) ^ d * sphInt (fun y => dirC e j y * dirC e j y) / 2)) := by
  obtain ⟨N₀, M'⟩ := M.exists_shift
  exact (tendsto_add_atTop_iff_nat N₀).1 (M'.toGridModelPaper.gramDiag_boundary_tendsto hj)

end GridModelPaperC2W

/-- **`D^e_{N,ββ} ∼ μ_0²½(L/2πh)^d∫_{|u| ≤ cπ}{2log(|u|/cπ) - L_c(u)}²du`** for the paper's design. -/
theorem GridModelDW.gramDiag_beta_tendsto_W {D : GridDesign d J} {f : Freq d → ℝ} {μ : Fin (J + 1) → ℝ}
    {bF eF ℓ : ℝ → Fin (J + 1) → Freq d → ℝ} {𝓑 : Set ℝ} {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR : ℝ}
    (M : GridModelDW D f μ bF eF ℓ 𝓑 β γ γR) :
    Tendsto (fun N => D.h N ^ (d : ℝ) *
      gramDiag (D.K N) (D.aE (D.lamP (eF β 0) (ℓ β 0) β (μ 0)) N) (Fin.last _)) atTop
      (𝓝 (μ 0 ^ 2 * ((D.L / (2 * π)) ^ d *
        (∫ u in closedBall (0 : Freq d) (D.c * π), phiBetaC (eF β 0) (ℓ β 0) β D.c u ^ 2) / 2))) := by
  obtain ⟨N₀, M'⟩ := M.exists_shift
  exact (tendsto_add_atTop_iff_nat N₀).1 M'.gramDiag_beta_tendsto

end Microergodic

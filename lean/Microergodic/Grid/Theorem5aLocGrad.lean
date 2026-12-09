import Mathlib
import Microergodic.Grid.LocalStationarity
import Microergodic.Grid.RhoAlgebra
import Microergodic.Grid.RhoLimit

/-!
# Theorem `thm:grid`(a) from the model hypotheses alone: `GridLocGrad` is proved
(paper: Section `app:grid`, Lemma `lem:disctaper` (gradient parts), Lemma `lem:alias`, "Uniform
versions of Lemmas `lem:loc`–`lem:locstat`", "Regressors and remainder"; Lemma `lem:locstat`)

* `GridModelPaper.locstat_of_C2`: the uniform local stationarity
  `||r_{kℓ}|² - |ρ_χ(ℓ-k)|²| ≤ C(1+|ℓ-k|)^{-M}(1+|k|)^{-1}`, `M = d+1`, for all `N` and `k, ℓ ∈ 𝒦_N`.
  From `main_est` (`Σ_{x,x+m} = F_h(x)P_h(m) + O(F_h(x)(1+|x|)^{-1}(1+|m|)^{-M₁})`), `perSum_slow`,
  `var_lower`, the exact cell identity `P_h(m) = (2π)^d T_h[χ²](m)` (`cell_autocorr`), the quotient bound `alg_main`
  and `rho_close` (`|T_h[χ²](m)|²/T_h[χ²](0)² = |ρ_χ(m)|² + O(h(1+|m|)^{-M})`, `h ≤ cπ(1+|k|)^{-1}`-ish).
* `GridModelPaper.reg_grad_of_C2` (`Microergodic/Grid/RegressorGradient.lean`): the regressor gradient bound.
* `GridModelPaperC2.gridLocGrad`: `GridLocGrad` for the model `GridModelPaperC2` (`AssC2` and `f ∈ C²` on
  `{|ω| > 1}`, both assumed in the paper: Assumption `ass:C` asks `e_i ∈ C²(S^{d-1})` and bounds `∂^a b_j`, `|a| ≤ 2`;
  (B2) bounds `∂^a(f - ∑μ_jb_j)`, `|a| ≤ 2`, on `{|ω| ≥ 1}`, which presupposes these derivatives).
* `thm_grid_a_full`: **Theorem `thm:grid`(a) with the model hypotheses only.**
-/

open MeasureTheory ProbabilityTheory Filter Matrix GaussianLean Complex
open scoped Real Topology ComplexConjugate RealInnerProductSpace

namespace Microergodic

variable {d J : ℕ}

/-- The final bookkeeping of the powers of `1+|m|`. -/
lemma final_bound {ε w v u μM Km KP K₄ c' p0 plo e3 : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hw : 0 ≤ w)
    (hv : 0 < v) (_hu : 0 ≤ u) (hKm : 0 ≤ Km) (hKP : 0 ≤ KP) (hK₄ : 0 ≤ K₄) (hc' : 0 < c') (hplo : 0 < plo)
    (hp0 : plo ≤ p0) (he3 : e3 ≤ ε * u * K₄) (hww : w * w ≤ v * μM) (hwwu : w * w * u ≤ v * μM) :
    Km * ε * w * (Km * ε * w + KP * w + KP * w) / (c' * v) + (KP * w) ^ 2 * e3 / (c' * v * p0 ^ 2) ≤
      (Km * (Km + 2 * KP) / c' + KP ^ 2 * K₄ / (c' * plo ^ 2)) * ε * μM := by
  have hμM : 0 ≤ μM := by
    have := (mul_nonneg hw hw).trans hww
    exact nonneg_of_mul_nonneg_right this hv
  have t1 : Km * ε * w * (Km * ε * w + KP * w + KP * w) / (c' * v) ≤ Km * (Km + 2 * KP) / c' * ε * μM := by
    rw [div_le_iff₀ (by positivity)]
    have h1 : Km * ε * w * (Km * ε * w + KP * w + KP * w) ≤ Km * ε * (Km + 2 * KP) * (w * w) := by
      have : Km * ε * w ≤ Km * w := by
        have := mul_le_mul_of_nonneg_left hε1 (mul_nonneg hKm hw); nlinarith
      have h2 : Km * ε * w + KP * w + KP * w ≤ (Km + 2 * KP) * w := by nlinarith
      calc Km * ε * w * (Km * ε * w + KP * w + KP * w) ≤ Km * ε * w * ((Km + 2 * KP) * w) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = _ := by ring
    refine h1.trans ?_
    calc Km * ε * (Km + 2 * KP) * (w * w) ≤ Km * ε * (Km + 2 * KP) * (v * μM) :=
          mul_le_mul_of_nonneg_left hww (by positivity)
      _ = _ := by field_simp
  have t2 : (KP * w) ^ 2 * e3 / (c' * v * p0 ^ 2) ≤ KP ^ 2 * K₄ / (c' * plo ^ 2) * ε * μM := by
    have hp0' : 0 < p0 := lt_of_lt_of_le hplo hp0
    rw [div_le_iff₀ (by positivity)]
    have he30 : 0 ≤ e3 ∨ e3 < 0 := le_or_gt 0 e3
    have h1 : (KP * w) ^ 2 * e3 ≤ KP ^ 2 * K₄ * ε * (w * w * u) := by
      have := mul_le_mul_of_nonneg_left he3 (by positivity : 0 ≤ (KP * w) ^ 2)
      calc (KP * w) ^ 2 * e3 ≤ (KP * w) ^ 2 * (ε * u * K₄) := this
        _ = _ := by ring
    refine h1.trans ?_
    have hpp : plo ^ 2 ≤ p0 ^ 2 := pow_le_pow_left₀ hplo.le hp0 2
    calc KP ^ 2 * K₄ * ε * (w * w * u) ≤ KP ^ 2 * K₄ * ε * (v * μM) :=
          mul_le_mul_of_nonneg_left hwwu (by positivity)
      _ = KP ^ 2 * K₄ / (c' * plo ^ 2) * ε * μM * (c' * v * plo ^ 2) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpp (by positivity)) (by positivity)
  exact (add_le_add t1 t2).trans (le_of_eq (by ring))

lemma div_mul_mul_cancel'' (c C t : ℝ) (hC : C ≠ 0) : c / C * (C * t) = c * t := by field_simp

lemma div_mul_mul_cancel''' (c C t u : ℝ) (hC : C ≠ 0) : c / C * u * (C * t) = c * (t * u) := by
  field_simp

namespace GridModelPaper

variable {D : GridDesign d J} {f : Freq d → ℝ} {μ : Fin (J + 1) → ℝ} {e : Fin (J + 1) → Freq d → ℝ}
  {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR : ℝ} (M : GridModelPaper D f μ e β γ γR)
include M

lemma chi_sq_pos : 0 < ∫ t, D.χ t ^ 2 := by
  obtain ⟨m, hm⟩ := M.design.chi_hit 0
  have hc : Continuous fun t => D.χ t ^ 2 := M.design.chi_smooth.continuous.pow 2
  exact hc.integral_pos_of_hasCompactSupport_nonneg_ne_zero
    (M.design.chi_compact.comp_left (g := fun x : ℝ => x ^ 2) (by norm_num)) (fun t => sq_nonneg _)
    (x := gridPt (D.h 0) m) (pow_ne_zero 2 hm)

/-- `Re P_h(0) ≥ (2π)^d ∫χ²/2` for small `h`. -/
lemma cellP_zero_lower : ∀ᶠ N in atTop, (2 * π) ^ d * (∫ t, D.χ t ^ 2) / 2 ≤ (D.cellP N 0).re := by
  have hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun t => D.χ t ^ 2) := M.design.chi_smooth.pow 2
  have hgs : HasCompactSupport (fun t => D.χ t ^ 2) :=
    M.design.chi_compact.comp_left (g := fun x : ℝ => x ^ 2) (by norm_num)
  obtain ⟨CR, hCR⟩ := latticeFT_sub_invFT_le hg hgs
  have hI0 := M.chi_sq_pos
  have hCR0 : 0 ≤ CR := by
    have := (norm_nonneg _).trans (hCR 1 one_pos le_rfl 0)
    nlinarith [norm_nonneg (0 : Freq d)]
  have hpos : 0 < min 1 ((∫ t, D.χ t ^ 2) / (2 * (CR + 1))) := lt_min one_pos (by positivity)
  filter_upwards [M.design.h_tendsto.eventually (ge_mem_nhds hpos)] with N hN
  have hh := M.design.h_pos N
  have hh1 : D.h N ≤ 1 := hN.trans (min_le_left _ _)
  have hh3 : D.h N ≤ (∫ t, D.χ t ^ 2) / (2 * (CR + 1)) := hN.trans (min_le_right _ _)
  have h1 := hCR (D.h N) hh hh1 0
  have hI0c : paperInvFT (fun x => ((D.χ x ^ 2 : ℝ) : ℂ)) 0 = ((∫ t, D.χ t ^ 2 : ℝ) : ℂ) := by
    rw [paperInvFT]
    simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul]
    exact integral_complex_ofReal
  rw [norm_zero, add_zero, mul_one, hI0c] at h1
  have h2 : |(latticeFT (fun t => D.χ t ^ 2) (D.h N) 0).re - ∫ t, D.χ t ^ 2| ≤ CR * D.h N := by
    calc _ = |(latticeFT (fun t => D.χ t ^ 2) (D.h N) 0 - ((∫ t, D.χ t ^ 2 : ℝ) : ℂ)).re| := by simp
      _ ≤ _ := Complex.abs_re_le_norm _
      _ ≤ _ := h1
  have h3 : CR * D.h N ≤ (∫ t, D.χ t ^ 2) / 2 := by
    have h4 : CR * D.h N ≤ (CR + 1) * D.h N := by nlinarith
    have h5 : (CR + 1) * D.h N ≤ (∫ t, D.χ t ^ 2) / 2 := by
      rw [le_div_iff₀ (by positivity : (0:ℝ) < 2 * (CR + 1))] at hh3; nlinarith
    linarith
  have hL : (∫ t, D.χ t ^ 2) / 2 ≤ (latticeFT (fun t => D.χ t ^ 2) (D.h N) 0).re := by
    have := (abs_le.1 h2).1; linarith
  rw [GridDesign.cellP, GridDesign.cell_autocorr M.design N 0, Complex.re_ofReal_mul]
  have : (0 : ℝ) < (2 * π) ^ d := by positivity
  calc (2 * π) ^ d * (∫ t, D.χ t ^ 2) / 2 = (2 * π) ^ d * ((∫ t, D.χ t ^ 2) / 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hL this.le

set_option maxHeartbeats 2000000 in
/-- **Uniform local stationarity on the grid, eventually in `N`.** -/
theorem locstat_ev (H : AssC2 D.b e β γ γR) (hf : ContDiffOn ℝ 2 f {ω : Freq d | 1 < ‖ω‖}) :
    ∃ K, ∀ᶠ N in atTop, ∀ k ∈ D.K N, ∀ l ∈ D.K N,
      |rSq (D.S f N) (D.w N) k l - rhoChiSq D.χ D.L (l - k)| ≤
        K * (1 + ‖latticePt d (2 * π / D.L) (l - k)‖) ^ (-((d : ℝ) + 1)) *
          (1 + ‖latticePt d (2 * π / D.L) k‖)⁻¹ := by
  have hd := M.d_pos
  have hβ := M.beta_nonneg
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hs : (d : ℝ) < 2 * β := M.two_beta
  have hc0 := M.design.c_pos
  have hc1 := M.design.c_lt_one
  have hK0 := M.design.K0_pos
  set Mp : ℝ := d + 1 with hMp
  set q := 2 * β + 1 with hq
  set M₁ := Mp + 2 * β + q + 1 with hM₁def
  have hM₁ : (d : ℝ) < M₁ := by simp only [M₁, Mp, q]; linarith
  obtain ⟨Km, hKm⟩ := M.main_est H hf hM₁
  obtain ⟨KP, hKP⟩ := M.cellP_decay hM₁
  obtain ⟨c₁, c₂, hc₁, hb⟩ := M.symDen_bounds
  obtain ⟨C₁, hC₁⟩ := M.symDen_deriv H hf
  obtain ⟨Ks, h₀, hh₀, hslow⟩ := perSum_slow hd hs hc₁ (fun ω => (hb ω).1) (fun ω => (hb ω).2)
    (R := 2) (by norm_num) (fun ω hω => (hC₁ ω hω).1) (fun ω hω => (hC₁ ω hω).2) hK0 hc0 hc1
  obtain ⟨cv, hcv, hv⟩ := M.var_lower
  have hI0 := M.chi_sq_pos
  obtain ⟨Kρ, h₁, hh₁, hρ⟩ := rho_close M.design.chi_smooth M.design.chi_compact hI0 hc0.le hc1
    (M := Mp) (by simp only [Mp]; linarith)
  have hP0ev := M.cellP_zero_lower
  have hsd : 0 < √(d : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hd)
  have hκ : 0 < (2 - D.c) * π := mul_pos (by linarith) Real.pi_pos
  have hsmall : ∀ᶠ N in atTop, D.h N ≤ min (min h₀ h₁) (min 1 (min (π / √d) ((2 - D.c) * π))) :=
    M.design.h_tendsto.eventually (ge_mem_nhds (lt_min (lt_min hh₀ hh₁)
      (lt_min one_pos (lt_min (by positivity) hκ))))
  set I0 := ∫ t, D.χ t ^ 2
  set plo := (2 * π) ^ d * I0 / 2
  have hplo : 0 < plo := by simp only [plo]; positivity
  set Ca := c₂ * (1 + ((2 - D.c) * π) ^ (-(2 * β)) * latticeZeta d (2 * β) * (1 + D.c * π) ^ (2 * β))
  -- nonnegativity of the constants (from the eventual bounds)
  obtain ⟨N₀, hN₀⟩ := (hKm.and (hKP.and (hv.and (hsmall.and hP0ev)))).exists
  have hF0 : ∀ ω, 0 ≤ symDen f ω := fun ω => (by positivity : 0 ≤ c₁ * (1 + ‖ω‖) ^ (-(2 * β))).trans (hb ω).1
  have hc₂ : 0 ≤ c₂ := by
    have := (hF0 0).trans (hb 0).2
    exact nonneg_of_mul_nonneg_left this (Real.rpow_pos_of_pos (by positivity) _)
  have hCa : 0 < Ca := by
    have h1 : c₁ * (1 + ‖(0 : Freq d)‖) ^ (-(2 * β)) ≤ c₂ * (1 + ‖(0 : Freq d)‖) ^ (-(2 * β)) :=
      (hb 0).1.trans (hb 0).2
    have hc₂' : 0 < c₂ := by
      have := lt_of_lt_of_le (by positivity : 0 < c₁ * (1 + ‖(0 : Freq d)‖) ^ (-(2 * β))) h1
      exact pos_of_mul_pos_left this (Real.rpow_pos_of_pos (by positivity) _).le
    have hZ : 0 ≤ ((2 - D.c) * π) ^ (-(2 * β)) * latticeZeta d (2 * β) * (1 + D.c * π) ^ (2 * β) :=
      mul_nonneg (mul_nonneg (Real.rpow_nonneg hκ.le _)
        (tsum_nonneg fun p => Real.rpow_nonneg (norm_nonneg _) _)) (by positivity)
    simp only [Ca]; positivity
  have hKs : 0 ≤ max Ks 0 := le_max_right _ _
  set Ks' := max Ks 0
  have hKm0 : 0 ≤ max Km 0 := le_max_right _ _
  set Km' := max Km 0
  have hKP0 : 0 ≤ max KP 0 := le_max_right _ _
  set KP' := max KP 0
  set K₃ := Km' * (1 + Ks') + Ks' * KP'
  set K₄ := (KP' + Km') * K₃ + KP' * Km'
  set c' := (cv / Ca) * ((cv / Ca) * (c₁ / Ca))
  have hc' : 0 < c' := by simp only [c']; positivity
  set Kf := Km' * (Km' + 2 * KP') / c' + KP' ^ 2 * K₄ / (c' * plo ^ 2)
  refine ⟨Kf + max Kρ 0 * (1 + D.c * π), ?_⟩
  filter_upwards [hKm, hKP, hv, hsmall, hP0ev] with N hNm hNP hNv hNh hNP0 k hk l hl
  have hh := M.design.h_pos N
  have hhh₀ : D.h N ≤ h₀ := hNh.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hhh₁ : D.h N ≤ h₁ := hNh.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hh1 : D.h N ≤ 1 := hNh.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hhd : D.h N ≤ π / √d := hNh.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hh2 : D.h N ≤ (2 - D.c) * π :=
    hNh.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  set κ := 2 * π / D.h N
  set x := freqPt D.L k with hxdef
  set y := freqPt D.L l with hydef
  obtain ⟨hx0, hx1⟩ := norm_freq_bounds D M.design.L_pos hk
  obtain ⟨hy0, hy1⟩ := norm_freq_bounds D M.design.L_pos hl
  set m := y - x with hmdef
  have hmlat : latticePt d (2 * π / D.L) (l - k) = m := (latticePt_sub _ _ _).symm
  have hklat : latticePt d (2 * π / D.L) k = x := rfl
  rw [hmlat, hklat]
  have hyxm : y = x + m := by simp only [m]; abel
  have hm : ‖m‖ ≤ 2 * D.c * π / D.h N := by
    have := norm_sub_le y x
    have e : 2 * D.c * π / D.h N = D.c * π / D.h N + D.c * π / D.h N := by ring
    linarith
  set X := ‖x‖
  set Y := ‖y‖
  have hX : 0 < X := lt_of_lt_of_le hK0 hx0
  have hY : 0 < Y := lt_of_lt_of_le hK0 hy0
  set μ := 1 + ‖m‖ with hμdef
  have hμ1 : 1 ≤ μ := by simp only [μ]; linarith [norm_nonneg m]
  have hμ0 : 0 < μ := by linarith
  set ε := (1 + X)⁻¹ with hεdef
  have hε0 : 0 ≤ ε := by positivity
  have hε1 : ε ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hεy : (1 + Y)⁻¹ ≤ μ * ε := by
    have h1 : 1 + X ≤ (1 + Y) * μ := by
      have : X ≤ Y + ‖m‖ := by
        have := norm_sub_le y m; rw [show y - m = x by simp only [m]; abel] at this; exact this
      nlinarith [norm_nonneg m]
    rw [hεdef, ← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith [h1, mul_comm (1 + Y) μ]
  have hYX : 1 + Y ≤ (1 + X) * μ := by
    have : Y ≤ X + ‖m‖ := by show ‖y‖ ≤ ‖x‖ + ‖m‖; rw [hyxm]; exact norm_add_le _ _
    nlinarith [norm_nonneg m]
  -- the periodized density at `x` and `y`
  have hFA : ∀ ω, |symDen f ω| ≤ c₂ * (1 + ‖ω‖) ^ (-(2 * β)) := fun ω => by
    rw [abs_of_nonneg (hF0 ω)]; exact (hb ω).2
  set a := perSum (symDen f) κ x
  set b := perSum (symDen f) κ y
  have ha_lo : c₁ * (1 + X) ^ (-(2 * β)) ≤ a := (hb x).1.trans (le_perSum hF0 (perSum_bound hd hs hFA hh hhd x).1)
  have hb_lo : c₁ * (1 + Y) ^ (-(2 * β)) ≤ b := (hb y).1.trans (le_perSum hF0 (perSum_bound hd hs hFA hh hhd y).1)
  have ha0 : 0 < a := lt_of_lt_of_le (by positivity) ha_lo
  have hb0 : 0 < b := lt_of_lt_of_le (by positivity) hb_lo
  have ha_up : a ≤ Ca * (1 + X) ^ (-(2 * β)) :=
    perSum_le_bracket hs hF0 (fun ω => (hb ω).2) hc0.le (by linarith) hh hh1 hh2 hx1
  have hb_up : b ≤ Ca * (1 + Y) ^ (-(2 * β)) :=
    perSum_le_bracket hs hF0 (fun ω => (hb ω).2) hc0.le (by linarith) hh hh1 hh2 hy1
  -- the covariances
  have eS : coefCov (D.S f N) (D.w N k) (D.w N l) =
      ∫ ω, (symDen f ω : ℂ) * (D.T N (ω - x) * conj (D.T N (ω - (x + m)))) := by
    rw [M.coefCov_eq_symDen N k l, ← hxdef, ← hydef, hyxm]
  have eSx : coefCov (D.S f N) (D.w N k) (D.w N k) =
      ∫ ω, (symDen f ω : ℂ) * (D.T N (ω - x) * conj (D.T N (ω - (x + 0)))) := by
    rw [M.coefCov_eq_symDen N k k, ← hxdef, add_zero]
  have eSy : coefCov (D.S f N) (D.w N l) (D.w N l) =
      ∫ ω, (symDen f ω : ℂ) * (D.T N (ω - y) * conj (D.T N (ω - (y + 0)))) := by
    rw [M.coefCov_eq_symDen N l l, ← hydef, add_zero]
  have h0m : ‖(0 : Freq d)‖ ≤ 2 * D.c * π / D.h N := by rw [norm_zero]; positivity
  have hA := hNm x m hx0 hx1 hm
  have hB := hNm x 0 hx0 hx1 h0m
  have hC := hNm y 0 hy0 hy1 h0m
  rw [← eS] at hA
  rw [← eSx, norm_zero, add_zero, Real.one_rpow, mul_one] at hB
  rw [← eSy, norm_zero, add_zero, Real.one_rpow, mul_one] at hC
  set S := coefCov (D.S f N) (D.w N k) (D.w N l)
  set P := D.cellP N m
  set P0 := D.cellP N 0
  set p0 := P0.re
  have hPb : ‖P‖ ≤ KP' * μ ^ (-M₁) := (hNP m hm).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
    (by positivity))
  have hP0b : ‖P0‖ ≤ KP' := by
    have := hNP 0 h0m
    rw [norm_zero, add_zero, Real.one_rpow, mul_one] at this
    exact this.trans (le_max_left _ _)
  have hp0lo : plo ≤ p0 := hNP0
  have hp0up : p0 ≤ KP' := (Complex.re_le_norm _).trans hP0b
  have hp0 : 0 < p0 := lt_of_lt_of_le hplo hp0lo
  -- `v_k`, `v_ℓ`
  set vx := coefVar (D.S f N) (D.w N) k
  set vy := coefVar (D.S f N) (D.w N) l
  have hvx : |vx - a * p0| ≤ a * (Km' * ε) := by
    have e : vx - a * p0 = (coefCov (D.S f N) (D.w N k) (D.w N k) - (a : ℂ) * P0).re := by
      simp only [vx, coefVar, Complex.sub_re, Complex.re_ofReal_mul, p0]
    rw [e]
    refine (Complex.abs_re_le_norm _).trans (hB.trans ?_)
    calc Km * a * ε ≤ Km' * a * ε := by gcongr; exact le_max_left _ _
      _ = _ := by ring
  have hvy0 : |vy - b * p0| ≤ b * (Km' * (μ * ε)) := by
    have e : vy - b * p0 = (coefCov (D.S f N) (D.w N l) (D.w N l) - (b : ℂ) * P0).re := by
      simp only [vy, coefVar, Complex.sub_re, Complex.re_ofReal_mul, p0]
    rw [e]
    refine (Complex.abs_re_le_norm _).trans (hC.trans ?_)
    calc Km * b * (1 + Y)⁻¹ ≤ Km' * b * (μ * ε) := by
          gcongr
          · exact le_max_left _ _
      _ = _ := by ring
  have hslw : |b - a| ≤ Ks' * μ ^ q * a * ε := by
    have := hslow (D.h N) hh hhh₀ x m hx0 hx1
    rw [← hyxm] at this
    refine this.trans ?_
    simp only [q]
    gcongr; exact le_max_left _ _
  have hμq : 1 ≤ μ ^ q := Real.one_le_rpow hμ1 (by simp only [q]; linarith)
  have hμq1 : μ ^ q * μ = μ ^ (q + 1) := by rw [Real.rpow_add hμ0 q 1, Real.rpow_one]
  have hμqq : μ ^ q ≤ μ ^ (q + 1) := Real.rpow_le_rpow_of_exponent_le hμ1 (by linarith)
  have hμ1q : μ ≤ μ ^ (q + 1) := by
    calc μ = μ ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hμ1 (by simp only [q]; linarith)
  have hb_a : b ≤ a * ((1 + Ks') * μ ^ q) := by
    have h1 : b ≤ a + Ks' * μ ^ q * a * ε := by linarith [(abs_le.1 hslw).2]
    have h2 : Ks' * μ ^ q * a * ε ≤ Ks' * μ ^ q * a := by
      have := mul_le_mul_of_nonneg_left hε1 (by positivity : 0 ≤ Ks' * μ ^ q * a); linarith
    have h3 : a ≤ a * μ ^ q := le_mul_of_one_le_right ha0.le hμq
    have e : a * ((1 + Ks') * μ ^ q) = a * μ ^ q + Ks' * μ ^ q * a := by ring
    rw [e]; linarith
  have hvy : |vy - a * p0| ≤ a * (ε * μ ^ (q + 1) * K₃) := by
    have e : vy - a * p0 = (vy - b * p0) + (b - a) * p0 := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_pos hp0]
    have t1 : b * (Km' * (μ * ε)) ≤ a * (ε * μ ^ (q + 1) * (Km' * (1 + Ks'))) := by
      calc b * (Km' * (μ * ε)) ≤ (a * ((1 + Ks') * μ ^ q)) * (Km' * (μ * ε)) :=
            mul_le_mul_of_nonneg_right hb_a (by positivity)
        _ = a * (ε * (μ ^ q * μ) * (Km' * (1 + Ks'))) := by ring
        _ = _ := by rw [hμq1]
    have t2 : |b - a| * p0 ≤ a * (ε * μ ^ (q + 1) * (Ks' * KP')) := by
      calc |b - a| * p0 ≤ (Ks' * μ ^ q * a * ε) * KP' := mul_le_mul hslw hp0up hp0.le (by positivity)
        _ ≤ (Ks' * μ ^ (q + 1) * a * ε) * KP' := by gcongr
        _ = _ := by ring
    calc |vy - b * p0| + |b - a| * p0 ≤ b * (Km' * (μ * ε)) + a * (ε * μ ^ (q + 1) * (Ks' * KP')) :=
          add_le_add hvy0 t2
      _ ≤ a * (ε * μ ^ (q + 1) * (Km' * (1 + Ks'))) + a * (ε * μ ^ (q + 1) * (Ks' * KP')) := by linarith
      _ = _ := by simp only [K₃]; ring
  have hvv := vv_bound ha0.le hp0.le hvx hvy
  set e3 := (p0 + Km' * ε) * (ε * μ ^ (q + 1) * K₃) + p0 * (Km' * ε)
  have he3 : e3 ≤ ε * μ ^ (q + 1) * K₄ := by
    have hK₃ : 0 ≤ K₃ := by simp only [K₃]; positivity
    have t1 : (p0 + Km' * ε) * (ε * μ ^ (q + 1) * K₃) ≤ (KP' + Km') * (ε * μ ^ (q + 1) * K₃) := by
      have : Km' * ε ≤ Km' := by have := mul_le_mul_of_nonneg_left hε1 hKm0; linarith
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have t2 : p0 * (Km' * ε) ≤ KP' * Km' * (ε * μ ^ (q + 1)) := by
      have : ε ≤ ε * μ ^ (q + 1) := le_mul_of_one_le_right hε0 (hμ1q.trans' hμ1 |>.trans' le_rfl |> fun h =>
        le_trans hμ1 hμ1q)
      calc p0 * (Km' * ε) ≤ KP' * (Km' * ε) := mul_le_mul_of_nonneg_right hp0up (by positivity)
        _ ≤ KP' * (Km' * (ε * μ ^ (q + 1))) := by gcongr
        _ = _ := by ring
    calc e3 ≤ (KP' + Km') * (ε * μ ^ (q + 1) * K₃) + KP' * Km' * (ε * μ ^ (q + 1)) := add_le_add t1 t2
      _ = _ := by simp only [K₄]; ring
  -- the lower bound for `v_k v_ℓ`
  have hvx_lo : cv / Ca * a ≤ vx := by
    have h1 := hNv k hk
    have h2 : (1 + X) ^ (-(2 * β)) ≤ X ^ (-(2 * β)) :=
      Real.rpow_le_rpow_of_nonpos hX (le_add_of_nonneg_left zero_le_one) (neg_nonpos.2 (by positivity))
    calc cv / Ca * a ≤ cv / Ca * (Ca * (1 + X) ^ (-(2 * β))) :=
          mul_le_mul_of_nonneg_left ha_up (div_pos hcv hCa).le
      _ = cv * (1 + X) ^ (-(2 * β)) := div_mul_mul_cancel'' _ _ _ hCa.ne'
      _ ≤ cv * X ^ (-(2 * β)) := mul_le_mul_of_nonneg_left h2 hcv.le
      _ ≤ vx := h1
  have hvy_lo : cv / Ca * b ≤ vy := by
    have h1 := hNv l hl
    have h2 : (1 + Y) ^ (-(2 * β)) ≤ Y ^ (-(2 * β)) :=
      Real.rpow_le_rpow_of_nonpos hY (le_add_of_nonneg_left zero_le_one) (neg_nonpos.2 (by positivity))
    calc cv / Ca * b ≤ cv / Ca * (Ca * (1 + Y) ^ (-(2 * β))) :=
          mul_le_mul_of_nonneg_left hb_up (div_pos hcv hCa).le
      _ = cv * (1 + Y) ^ (-(2 * β)) := div_mul_mul_cancel'' _ _ _ hCa.ne'
      _ ≤ cv * Y ^ (-(2 * β)) := mul_le_mul_of_nonneg_left h2 hcv.le
      _ ≤ vy := h1
  have hb_a' : c₁ / Ca * μ ^ (-(2 * β)) * a ≤ b := by
    have h1 : (1 + X) ^ (-(2 * β)) * μ ^ (-(2 * β)) ≤ (1 + Y) ^ (-(2 * β)) := by
      rw [← Real.mul_rpow (by positivity) hμ0.le]
      exact Real.rpow_le_rpow_of_nonpos (by positivity) hYX (by linarith)
    calc c₁ / Ca * μ ^ (-(2 * β)) * a ≤ c₁ / Ca * μ ^ (-(2 * β)) * (Ca * (1 + X) ^ (-(2 * β))) :=
          mul_le_mul_of_nonneg_left ha_up (mul_nonneg (div_pos hc₁ hCa).le (Real.rpow_nonneg hμ0.le _))
      _ = c₁ * ((1 + X) ^ (-(2 * β)) * μ ^ (-(2 * β))) := div_mul_mul_cancel''' _ _ _ _ hCa.ne'
      _ ≤ c₁ * (1 + Y) ^ (-(2 * β)) := mul_le_mul_of_nonneg_left h1 hc₁.le
      _ ≤ b := hb_lo
  have hden : a ^ 2 * (c' * μ ^ (-(2 * β))) ≤ vx * vy := by
    have h1 : cv / Ca * (c₁ / Ca * μ ^ (-(2 * β)) * a) ≤ vy :=
      (mul_le_mul_of_nonneg_left hb_a' (div_pos hcv hCa).le).trans hvy_lo
    calc a ^ 2 * (c' * μ ^ (-(2 * β))) = (cv / Ca * a) * (cv / Ca * (c₁ / Ca * μ ^ (-(2 * β)) * a)) := by
          simp only [c']; ring
      _ ≤ vx * vy := mul_le_mul hvx_lo h1 (mul_nonneg (div_pos hcv hCa).le (mul_nonneg (mul_nonneg
          (div_pos hc₁ hCa).le (Real.rpow_nonneg hμ0.le _)) ha0.le))
          ((mul_nonneg (div_pos hcv hCa).le ha0.le).trans hvx_lo)
  -- the main estimate
  have hS1 : ‖S - (a : ℂ) * P‖ ≤ a * (Km' * ε * μ ^ (-M₁)) := by
    refine hA.trans ?_
    calc Km * a * ε * μ ^ (-M₁) ≤ Km' * a * ε * μ ^ (-M₁) := by gcongr; exact le_max_left _ _
      _ = _ := by ring
  have hS2 : ‖S‖ ≤ a * (Km' * ε * μ ^ (-M₁) + KP' * μ ^ (-M₁)) := by
    have h1 : ‖S‖ ≤ ‖S - (a : ℂ) * P‖ + ‖(a : ℂ) * P‖ := by
      have := norm_add_le (S - (a : ℂ) * P) ((a : ℂ) * P); rwa [sub_add_cancel] at this
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha0] at h1
    have h2 := mul_le_mul_of_nonneg_left hPb ha0.le
    have e : a * (Km' * ε * μ ^ (-M₁) + KP' * μ ^ (-M₁)) = a * (Km' * ε * μ ^ (-M₁)) + a * (KP' * μ ^ (-M₁)) := by
      ring
    rw [e]
    linarith [hS1]
  have key := alg_main ha0 hp0 (by positivity : 0 < c' * μ ^ (-(2 * β))) hS1 hS2 hPb hvv hden
  -- powers of `μ`
  have hww : μ ^ (-M₁) * μ ^ (-M₁) ≤ μ ^ (-(2 * β)) * μ ^ (-Mp) := by
    rw [← Real.rpow_add hμ0, ← Real.rpow_add hμ0]
    exact Real.rpow_le_rpow_of_exponent_le hμ1 (by simp only [M₁, Mp, q]; linarith)
  have hwwu : μ ^ (-M₁) * μ ^ (-M₁) * μ ^ (q + 1) ≤ μ ^ (-(2 * β)) * μ ^ (-Mp) := by
    rw [← Real.rpow_add hμ0, ← Real.rpow_add hμ0, ← Real.rpow_add hμ0]
    exact Real.rpow_le_rpow_of_exponent_le hμ1 (by simp only [M₁, Mp, q]; linarith)
  have hfin := final_bound (Km := Km') (KP := KP') (K₄ := K₄) (c' := c') (plo := plo) (e3 := e3)
    hε0 hε1 (by positivity : (0:ℝ) ≤ μ ^ (-M₁)) (by positivity : (0:ℝ) < μ ^ (-(2 * β)))
    (by positivity : (0:ℝ) ≤ μ ^ (q + 1)) hKm0 hKP0 (by simp only [K₄, K₃]; positivity) hc' hplo hp0lo he3
    hww hwwu
  have hfin' : |‖S‖ ^ 2 / (vx * vy) - ‖P‖ ^ 2 / p0 ^ 2| ≤ Kf * ε * μ ^ (-Mp) := by
    refine key.trans ?_
    have e : Km' * ε * μ ^ (-M₁) * (Km' * ε * μ ^ (-M₁) + KP' * μ ^ (-M₁) + KP' * μ ^ (-M₁)) /
        (c' * μ ^ (-(2 * β))) + (KP' * μ ^ (-M₁)) ^ 2 * e3 / (c' * μ ^ (-(2 * β)) * p0 ^ 2) =
        Km' * ε * μ ^ (-M₁) * (Km' * ε * μ ^ (-M₁) + KP' * μ ^ (-M₁) + KP' * μ ^ (-M₁)) /
        (c' * μ ^ (-(2 * β))) + (KP' * μ ^ (-M₁)) ^ 2 * e3 / (c' * μ ^ (-(2 * β)) * p0 ^ 2) := rfl
    exact hfin
  -- the identification with `|ρ_χ|²`
  have hPL : P = (((2 * π) ^ d : ℝ) : ℂ) * latticeFT (fun t => D.χ t ^ 2) (D.h N) m :=
    D.cell_autocorr M.design N m
  have hP0L : P0 = (((2 * π) ^ d : ℝ) : ℂ) * latticeFT (fun t => D.χ t ^ 2) (D.h N) 0 :=
    D.cell_autocorr M.design N 0
  have hratio : ‖P‖ ^ 2 / p0 ^ 2 = ‖latticeFT (fun t => D.χ t ^ 2) (D.h N) m‖ ^ 2 /
      ((latticeFT (fun t => D.χ t ^ 2) (D.h N) 0).re * (latticeFT (fun t => D.χ t ^ 2) (D.h N) 0).re) := by
    have hc : (0 : ℝ) < (2 * π) ^ d := by positivity
    simp only [p0]
    rw [hPL, hP0L, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc, Complex.re_ofReal_mul]
    field_simp
  have hρm := hρ (D.h N) hh hhh₁ m hm
  have hrho : rhoChiSq D.χ D.L (l - k) =
      ‖∫ t, ((D.χ t ^ 2 : ℝ) : ℂ) * Complex.exp (-(⟪m, t⟫ : ℂ) * Complex.I)‖ ^ 2 / (∫ t, D.χ t ^ 2) ^ 2 := by
    rw [rhoChiSq, hmlat]
  have hhε : D.h N ≤ (1 + D.c * π) * ε := by
    rw [hεdef, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    rw [le_div_iff₀ hh] at hx1
    nlinarith
  have hrSq : rSq (D.S f N) (D.w N) k l = ‖S‖ ^ 2 / (vx * vy) := rfl
  rw [hrSq, hrho]
  rw [hratio] at hfin'
  have hKρ : 0 ≤ max Kρ 0 := le_max_right _ _
  calc |‖S‖ ^ 2 / (vx * vy) - ‖∫ t, ((D.χ t ^ 2 : ℝ) : ℂ) * Complex.exp (-(⟪m, t⟫ : ℂ) * Complex.I)‖ ^ 2 /
        (∫ t, D.χ t ^ 2) ^ 2|
      ≤ |‖S‖ ^ 2 / (vx * vy) - ‖latticeFT (fun t => D.χ t ^ 2) (D.h N) m‖ ^ 2 /
          ((latticeFT (fun t => D.χ t ^ 2) (D.h N) 0).re * (latticeFT (fun t => D.χ t ^ 2) (D.h N) 0).re)| +
        |‖latticeFT (fun t => D.χ t ^ 2) (D.h N) m‖ ^ 2 /
          ((latticeFT (fun t => D.χ t ^ 2) (D.h N) 0).re * (latticeFT (fun t => D.χ t ^ 2) (D.h N) 0).re) -
          ‖∫ t, ((D.χ t ^ 2 : ℝ) : ℂ) * Complex.exp (-(⟪m, t⟫ : ℂ) * Complex.I)‖ ^ 2 /
            (∫ t, D.χ t ^ 2) ^ 2| := abs_sub_le _ _ _
    _ ≤ Kf * ε * μ ^ (-Mp) + Kρ * D.h N * μ ^ (-Mp) := add_le_add hfin' hρm
    _ ≤ Kf * ε * μ ^ (-Mp) + max Kρ 0 * ((1 + D.c * π) * ε) * μ ^ (-Mp) := by
        have h1 : Kρ * D.h N ≤ max Kρ 0 * ((1 + D.c * π) * ε) :=
          calc Kρ * D.h N ≤ max Kρ 0 * D.h N := mul_le_mul_of_nonneg_right (le_max_left _ _) hh.le
            _ ≤ _ := mul_le_mul_of_nonneg_left hhε hKρ
        have h2 := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hμ0.le (-Mp))
        linarith
    _ = _ := by simp only [Mp]; ring

end GridModelPaper

end Microergodic

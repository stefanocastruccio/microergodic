import Mathlib
import Microergodic.Grid.LogVarRatio
import Microergodic.Grid.LocalStationarity
import GaussianLean.Fourier.SecondDifferences

/-!
# `GridLogVarRatio` for `m ≤ 2`: the second-order smoothing of the gridded variance
(paper: proof of Lemma `lem:gridpilot`: "`v^h_k = ‖χ̂‖²|k|^{-2β}{c_0(θ,k/|k|) + |u|^{2β}Ψ^c_0(u)}
{1 + O(|k|^{-min(γ₁,2)})}`"; `Grid.LogVarRatio` proved the case `m ≤ 1` from the first-order smoothing)

With `F = (f + f(-·))/2` (`symDen`), `F_h = ∑_pF(·+2πp/h)` and `T = T_N`:

* `GridModelPaper.f_hess`: `‖D²f(ω)‖ ≤ C|ω|^{-2β-2}` on `{|ω| > 2}` (Assumptions `ass:B`–`ass:C` with `C²`);
* `GridModelPaper.symDen_secondDiff`: `|F(y+η) + F(y-η) - 2F(y)| ≤ K(1+|η|)^{2β+2}(1+|y|)^{-2β-2}`;
* `GridModelPaper.var_eq_cell_sym`: `2v^h_k = ∫_{Q_0}{F_h(k+η) + F_h(k-η)}|T(η)|²dη` (`F_h` and `|T|` are even);
* `GridModelD.var_main2`: **second-order smoothing**, `|v^h_k - F_h(k)P_h(0)| ≤ KF_h(k)(1+|k|)^{-2}`: the first-order
  term vanishes by the symmetry `η ↦ -η` (the paper's `∫_{Q_0}η|T_N(η)|² = 0`), the second difference of `F_h` is
  `O((1+|η|)^{2β+2}(1+|k|)^{-2}F_h(k))` (`tsum_secondDiff_le`), and the window decay in the cell absorbs
  `(1+|η|)^{2β+2}` (`cell_pair_le`);
* `GridModelD.gridLogVarRatio2`: **`GridLogVarRatio D f β m η`** for `0 < m ≤ min(2, γ_{J+1}, γ_j (j ≥ 1))`.
-/

open MeasureTheory ProbabilityTheory Filter Matrix GaussianLean Finset Metric Asymptotics
open scoped Real Topology ENNReal ComplexConjugate

namespace Microergodic

set_option linter.unusedSectionVars false

variable {d J : ℕ}

namespace GridModelPaper

variable {D : GridDesign d J} {f : Freq d → ℝ} {μ : Fin (J + 1) → ℝ} {e : Fin (J + 1) → Freq d → ℝ}
  {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR : ℝ} (M : GridModelPaper D f μ e β γ γR)
include M

/-- **The Hessian of `f`** on `{|ω| > 2}`: `‖D²f(ω)‖ ≤ C|ω|^{-2β-2}`. -/
theorem f_hess (H : AssC2 D.b e β γ γR) (hf : ContDiffOn ℝ 2 f {ω : Freq d | 1 < ‖ω‖}) :
    ∃ C₂, ∀ ω : Freq d, 2 < ‖ω‖ → ‖iteratedFDeriv ℝ 2 f ω‖ ≤ C₂ * ‖ω‖ ^ (-(2 * β + 2)) := by
  have hopen : IsOpen {ω : Freq d | 1 < ‖ω‖} := isOpen_lt continuous_const continuous_norm
  have hopen2 : IsOpen {ω : Freq d | 2 < ‖ω‖} := isOpen_lt continuous_const continuous_norm
  obtain ⟨Cr, hCr⟩ := M.density.rem_symbol
  choose g₁ g₂ hb hg₁ _ _ h2 using fun j => M.split H j
  choose Cg hCg using fun j => (hg₁ j).2 2 le_rfl
  have hβ := M.beta_nonneg
  have hγR := M.gammaR_nonneg
  refine ⟨|Cr| + ∑ j, |μ j| * |Cg j|, fun ω hω => ?_⟩
  have hω1 : 1 < ‖ω‖ := by linarith
  have hω0 : 0 < ‖ω‖ := by linarith
  have hcf : ContDiffAt ℝ 2 f ω := hf.contDiffAt (hopen.mem_nhds hω1)
  have hcb : ∀ j, ContDiffAt ℝ 2 (D.b j) ω := fun j => (H.b_C2 j).contDiffAt (hopen.mem_nhds hω1)
  have hcb' : ∀ j ∈ (Finset.univ : Finset (Fin (J + 1))), ContDiffAt ℝ 2 (fun y => μ j • D.b j y) ω :=
    fun j _ => (hcb j).const_smul (μ j)
  set S : Freq d → ℝ := fun y => ∑ j, μ j • D.b j y
  have hSeq : S = ∑ j, fun y => μ j • D.b j y := by funext y; simp [S]
  have hcS : ContDiffAt ℝ 2 S ω := ContDiffAt.sum hcb'
  set Rt : Freq d → ℝ := fun y => f y - ∑ j, μ j * D.b j y
  have hcR : ContDiffAt ℝ 2 Rt ω := by
    have : Rt = fun y => f y - S y := by funext y; simp [Rt, S, smul_eq_mul]
    rw [this]; exact hcf.sub hcS
  have hfeq : f = Rt + S := by funext y; simp [Rt, S, smul_eq_mul]
  have hev : ∀ j, D.b j =ᶠ[𝓝 ω] g₁ j := fun j =>
    Filter.mem_of_superset (hopen2.mem_nhds hω) fun y (hy : 2 < ‖y‖) => by
      rw [hb j]; simp [h2 j y hy]
  have hS : iteratedFDeriv ℝ 2 S ω = ∑ j, μ j • iteratedFDeriv ℝ 2 (D.b j) ω := by
    rw [hSeq, iteratedFDeriv_sum_apply hcb']
    exact Finset.sum_congr rfl fun j _ => iteratedFDeriv_const_smul_apply' (hcb j)
  rw [hfeq, iteratedFDeriv_add_apply hcR hcS, hS]
  have hR : ‖iteratedFDeriv ℝ 2 Rt ω‖ ≤ |Cr| * ‖ω‖ ^ (-(2 * β + 2)) := by
    have := hCr 2 le_rfl ω hω1.le
    refine this.trans ?_
    push_cast
    exact mul_le_mul (le_abs_self _) (Real.rpow_le_rpow_of_exponent_le hω1.le (by linarith)) (by positivity)
      (abs_nonneg _)
  have hbj : ∀ j, ‖iteratedFDeriv ℝ 2 (D.b j) ω‖ ≤ |Cg j| * ‖ω‖ ^ (-(2 * β + 2)) := by
    intro j
    rw [((hev j).iteratedFDeriv (𝕜 := ℝ) 2).eq_of_nhds]
    refine (hCg j ω).trans ?_
    have hγ := M.gamma_nonneg j
    have h1 : (1 + ‖ω‖) ^ (-(2 * β + γ j + ((2 : ℕ) : ℝ))) ≤ ‖ω‖ ^ (-(2 * β + 2)) :=
      (Real.rpow_le_rpow_of_nonpos hω0 (by linarith) (by push_cast; linarith)).trans
        (Real.rpow_le_rpow_of_exponent_le hω1.le (by push_cast; linarith))
    exact mul_le_mul (le_abs_self _) h1 (by positivity) (abs_nonneg _)
  calc ‖iteratedFDeriv ℝ 2 Rt ω + ∑ j, μ j • iteratedFDeriv ℝ 2 (D.b j) ω‖
      ≤ ‖iteratedFDeriv ℝ 2 Rt ω‖ + ∑ j, |μ j| * ‖iteratedFDeriv ℝ 2 (D.b j) ω‖ := by
        refine (norm_add_le _ _).trans (add_le_add le_rfl ((norm_sum_le _ _).trans (le_of_eq ?_)))
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [norm_smul, Real.norm_eq_abs]
    _ ≤ |Cr| * ‖ω‖ ^ (-(2 * β + 2)) + ∑ j, |μ j| * (|Cg j| * ‖ω‖ ^ (-(2 * β + 2))) := by
        gcongr with j
        · exact hbj j
    _ = _ := by rw [add_mul, Finset.sum_mul]; congr 1; refine Finset.sum_congr rfl fun j _ => ?_; ring

/-- **Second difference of the symmetrized density.** -/
theorem symDen_secondDiff (H : AssC2 D.b e β γ γR) (hf : ContDiffOn ℝ 2 f {ω : Freq d | 1 < ‖ω‖}) :
    ∃ K, ∀ y η : Freq d, |symDen f (y + η) + symDen f (y - η) - 2 * symDen f y| ≤
      K * (1 + ‖η‖) ^ (2 * β + 2) * (1 + ‖y‖) ^ (-(2 * β + 2)) := by
  obtain ⟨c₁, c₂, hc₁, hasy⟩ := M.density.asymp
  obtain ⟨C₂, hC₂⟩ := M.f_hess H hf
  have hf2 : ContDiffOn ℝ 2 f {ω : Freq d | 2 < ‖ω‖} :=
    hf.mono fun ω (hω : 2 < ‖ω‖) => show 1 < ‖ω‖ by linarith
  obtain ⟨K, hK⟩ := abs_secondDiff_le (F := f) (s := 2 * β) (c₂ := c₂) (C₂ := C₂) (R := 2)
    (by linarith [M.beta_nonneg]) (by norm_num) (fun ω => (M.positivity.f_pos ω).le) (fun ω => (hasy ω).2) hf2 hC₂
  refine ⟨K, fun y η => ?_⟩
  have h1 := hK y η
  have h2 := hK (-y) η
  rw [norm_neg] at h2
  have e : symDen f (y + η) + symDen f (y - η) - 2 * symDen f y =
      ((f (y + η) + f (y - η) - 2 * f y) + (f (-y + η) + f (-y - η) - 2 * f (-y))) / 2 := by
    simp only [symDen]
    rw [show -(y + η) = -y - η by abel, show -(y - η) = -y + η by abel]; ring
  rw [e, abs_div, abs_two]
  have := abs_add_le (f (y + η) + f (y - η) - 2 * f y) (f (-y + η) + f (-y - η) - 2 * f (-y))
  linarith

omit M in
/-- `F_h` is even when `F` is. -/
lemma perSum_neg {F : Freq d → ℝ} (hF : ∀ ω, F (-ω) = F ω) (κ : ℝ) (ω : Freq d) :
    perSum F κ (-ω) = perSum F κ ω := by
  unfold perSum
  rw [← (Equiv.neg (Fin d → ℤ)).tsum_eq]
  refine tsum_congr fun p => ?_
  rw [← hF, show -(-ω + latticePt d κ ((Equiv.neg (Fin d → ℤ)) p)) = ω + latticePt d κ p by
    ext i; simp [latticePt]; ring]

omit M in
lemma symDen_neg (f : Freq d → ℝ) (ω : Freq d) : symDen f (-ω) = symDen f ω := by
  simp only [symDen, neg_neg]; ring

omit M in
lemma norm_T_neg (N : ℕ) (ξ : Freq d) : ‖D.T N (-ξ)‖ = ‖D.T N ξ‖ := norm_trigSum_neg _ _ _

omit M in
lemma window_bdd (N : ℕ) (x : Freq d) : ∃ B, (Continuous fun ω => (‖D.T N (ω - x)‖ ^ 2 + ‖D.T N (ω + x)‖ ^ 2) / 2) ∧
    ∀ ω, |(‖D.T N (ω - x)‖ ^ 2 + ‖D.T N (ω + x)‖ ^ 2) / 2| ≤ B := by
  set B := ∑ i, |D.h N ^ d * D.χ (D.t N i)|
  refine ⟨B ^ 2, ((((D.T_cont N).comp (continuous_id.sub continuous_const)).norm.pow 2).add
      (((D.T_cont N).comp (continuous_id.add continuous_const)).norm.pow 2)).div_const 2, fun ω => ?_⟩
  rw [abs_of_nonneg (by positivity)]
  have h1 := pow_le_pow_left₀ (norm_nonneg _) (D.norm_T_le N (ω - x)) 2
  have h2 := pow_le_pow_left₀ (norm_nonneg _) (D.norm_T_le N (ω + x)) 2
  linarith

/-- `v^h_k = B^h_F(k)` with the symmetrized density. -/
lemma coefVar_eq_gridB_symDen (N : ℕ) (k : Fin d → ℤ) :
    coefVar (D.S f N) (D.w N) k = gridB (symDen f) D.χ (D.h N) (D.t N) (freqPt D.L k) := by
  have hfi := M.density.integrable M.two_beta
  set x := freqPt D.L k
  show gridB f D.χ (D.h N) (D.t N) x = _
  rw [gridB_eq_window D hfi N x, gridB_eq_window D M.symDen_integrable N x]
  set W : Freq d → ℝ := fun ω => (‖D.T N (ω - x)‖ ^ 2 + ‖D.T N (ω + x)‖ ^ 2) / 2
  obtain ⟨B, hWc, hWb⟩ := window_bdd (D := D) N x
  have hW : ∀ ω, W (-ω) = W ω := fun ω => by
    simp only [W]
    rw [show -ω - x = -(ω + x) by abel, show -ω + x = -(ω - x) by abel, norm_T_neg, norm_T_neg]; ring
  have i1 : Integrable fun ω => f ω * W ω := integrable_mul_of_continuous_bdd hfi hWc hWb
  have i2 : Integrable fun ω => f (-ω) * W ω := integrable_mul_of_continuous_bdd hfi.comp_neg hWc hWb
  have e2 : ∫ ω, f (-ω) * W ω = ∫ ω, f ω * W ω := by
    have := integral_neg_eq_self (fun ω => f ω * W (-ω)) volume
    simp only [neg_neg] at this
    rw [this]; simp_rw [hW]
  change ∫ ω, f ω * W ω = ∫ ω, symDen f ω * W ω
  have e3 : ∫ ω, symDen f ω * W ω = ((∫ ω, f ω * W ω) + ∫ ω, f (-ω) * W ω) / 2 := by
    rw [← integral_add i1 i2, ← integral_div]
    congr 1; funext ω; simp only [symDen]; ring
  rw [e3, e2]; ring

omit M in
/-- `B^h_g(-x) = B^h_g(x)`. -/
lemma gridB_neg {g : Freq d → ℝ} (hg : Integrable g) (N : ℕ) (x : Freq d) :
    gridB g D.χ (D.h N) (D.t N) (-x) = gridB g D.χ (D.h N) (D.t N) x := by
  rw [gridB_eq_window D hg N (-x), gridB_eq_window D hg N x]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  simp only
  rw [show ω - -x = ω + x by abel, show ω + -x = ω - x by abel]; ring

/-- **The symmetric cell form**: `2v^h_k = ∫_{Q_0}{F_h(k+η) + F_h(k-η)}|T(η)|²`. -/
theorem var_eq_cell_sym (N : ℕ) (k : Fin d → ℤ) :
    coefVar (D.S f N) (D.w N) k =
      (∫ η in latticeCell d (2 * π / D.h N) 0, perSum (symDen f) (2 * π / D.h N) (freqPt D.L k + η) *
        ‖D.T N η‖ ^ 2) ∧
    coefVar (D.S f N) (D.w N) k =
      (∫ η in latticeCell d (2 * π / D.h N) 0, perSum (symDen f) (2 * π / D.h N) (freqPt D.L k - η) *
        ‖D.T N η‖ ^ 2) := by
  have hh := M.design.h_pos N
  have hev : ∀ ω, symDen f (-ω) = symDen f ω := symDen_neg f
  rw [M.coefVar_eq_gridB_symDen N k]
  refine ⟨gridB_eq_cell D M.symDen_integrable hev hh _, ?_⟩
  rw [← gridB_neg M.symDen_integrable, gridB_eq_cell D M.symDen_integrable hev hh]
  refine setIntegral_congr_fun (latticeCell_measurableSet _ _) fun η _ => ?_
  rw [show -freqPt D.L k + η = -(freqPt D.L k - η) by abel, perSum_neg hev]

omit M in
lemma cellP_zero_re (N : ℕ) :
    (D.cellP N 0).re = ∫ η in latticeCell d (2 * π / D.h N) 0, ‖D.T N η‖ ^ 2 := by
  unfold GridDesign.cellP
  have e : ∀ η, D.T N η * conj (D.T N (η - 0)) = ((‖D.T N η‖ ^ 2 : ℝ) : ℂ) := fun η => by
    rw [sub_zero, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp_rw [e]
  rw [integral_complex_ofReal, Complex.ofReal_re]

/-- **Second-order smoothing of the gridded variance**: `|v^h_k - F_h(k)P_h(0)| ≤ KF_h(k)(1+|k|)^{-2}`. -/
theorem var_main2 (H : AssC2 D.b e β γ γR) (hf : ContDiffOn ℝ 2 f {ω : Freq d | 1 < ‖ω‖}) :
    ∃ K, ∀ᶠ N in atTop, ∀ k ∈ D.K N,
      |coefVar (D.S f N) (D.w N) k - perSum (symDen f) (2 * π / D.h N) (freqPt D.L k) * (D.cellP N 0).re| ≤
        K * perSum (symDen f) (2 * π / D.h N) (freqPt D.L k) * (1 + ‖freqPt D.L k‖) ^ (-(2 : ℝ)) := by
  have hd := M.d_pos
  have hs : (d : ℝ) < 2 * β := M.two_beta
  have hs0 : 0 ≤ 2 * β := by linarith [(Nat.cast_nonneg d : (0:ℝ) ≤ d)]
  obtain ⟨c₁, c₂, hc₁, hb⟩ := M.symDen_bounds
  obtain ⟨Ks, hKs⟩ := M.symDen_secondDiff H hf
  have hKs0 : 0 ≤ Ks := by
    have := hKs 0 0
    simp only [add_zero, sub_zero, norm_zero, Real.one_rpow, mul_one] at this
    linarith [abs_nonneg (symDen f 0 + symDen f 0 - 2 * symDen f 0)]
  have hc0 := M.design.c_pos
  have hc1 := M.design.c_lt_one
  set q := 2 * β + 2
  set A := ((d : ℝ) + 1) + q
  obtain ⟨C, hC, hT⟩ := M.design.window_decay (2 * A) (by simp only [A, q]; linarith)
  have hsd : 0 < √(d : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hd)
  have hκ : 0 < (2 - 2 * D.c) * π := mul_pos (by linarith) Real.pi_pos
  have hsmall : ∀ᶠ N in atTop, D.h N ≤ min 1 (min (π / √d) ((2 - 2 * D.c) * π)) :=
    M.design.h_tendsto.eventually (ge_mem_nhds (lt_min one_pos (lt_min (by positivity) hκ)))
  set Kc := Real.sqrt (C * (1 + (π / √d) ^ (-(2 * A)) * latticeZeta d (2 * A) * (1 + √d * π) ^ (2 * A))) *
    Real.sqrt C * bracketInt d q * (1 + ((2 - 2 * D.c) * π) ^ (-(A - q)) * latticeZeta d (A - q) *
      (1 + 2 * D.c * π) ^ (A - q))
  refine ⟨Ks / c₁ * Kc / 2, ?_⟩
  filter_upwards [hT, hsmall] with N hTN hN k hk
  have hh := M.design.h_pos N
  have hh1 : D.h N ≤ 1 := hN.trans (min_le_left _ _)
  have hhd : D.h N ≤ π / √d := hN.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hh2 : D.h N ≤ (2 - 2 * D.c) * π := hN.trans ((min_le_right _ _).trans (min_le_right _ _))
  set κ := 2 * π / D.h N
  set x := freqPt D.L k
  obtain ⟨hx0, hx1⟩ := norm_freq_bounds D M.design.L_pos hk
  have hFA : ∀ ω, |symDen f ω| ≤ c₂ * (1 + ‖ω‖) ^ (-(2 * β)) := fun ω => by
    rw [abs_of_nonneg ((by positivity : 0 ≤ c₁ * (1 + ‖ω‖) ^ (-(2 * β))).trans (hb ω).1)]; exact (hb ω).2
  have hFm : Measurable (symDen f) :=
    ((M.density.meas.add (M.density.meas.comp measurable_neg)).div_const 2)
  have hsum : ∀ ω, Summable fun p => symDen f (ω + latticePt d κ p) := fun ω =>
    (perSum_bound hd hs hFA hh hhd ω).1
  have hxl : ∀ p, ‖x‖ ≤ ‖x + latticePt d κ p‖ := norm_le_norm_add_latticePt hc1.le hh hx1
  set Fx := perSum (symDen f) κ x
  have hFx0 : 0 ≤ Fx := tsum_nonneg fun p =>
    (by positivity : 0 ≤ c₁ * (1 + ‖x + latticePt d κ p‖) ^ (-(2 * β))).trans (hb _).1
  set X := (1 + ‖x‖) ^ (-(2 : ℝ))
  have hX : 0 ≤ X := Real.rpow_nonneg (by positivity) _
  -- the second difference of `F_h`
  have hΔ : ∀ η, |perSum (symDen f) κ (x + η) + perSum (symDen f) κ (x - η) - 2 * Fx| ≤
      Ks / c₁ * (1 + ‖η‖) ^ q * X * Fx := fun η =>
    tsum_secondDiff_le (s := 2 * β) hc₁ (fun ω => (hb ω).1) hKs hsum hxl η
  -- integrability over the cell
  have hQ : volume (latticeCell d κ 0) ≠ ⊤ := by
    rw [latticeCell_volume (by positivity)]; exact ENNReal.ofReal_ne_top
  have ipair : ∀ y : Freq d, IntegrableOn (fun η => perSum (symDen f) κ (y + η) * ‖D.T N η‖ ^ 2)
      (latticeCell d κ 0) := fun y => by
    have h := (integrableOn_perSum_pair D hd hFm hs hFA hh hhd y 0).re
    refine h.congr_fun (fun η _ => ?_) (latticeCell_measurableSet _ _)
    simp only [sub_zero, Complex.mul_conj, Complex.normSq_eq_norm_sq, RCLike.re_to_complex]
    push_cast
    rw [Complex.re_ofReal_mul]; norm_cast
  have i1 := ipair x
  have i2 : IntegrableOn (fun η => perSum (symDen f) κ (x - η) * ‖D.T N η‖ ^ 2) (latticeCell d κ 0) := by
    refine (ipair (-x)).congr_fun (fun η _ => ?_) (latticeCell_measurableSet _ _)
    simp only
    rw [show -x + η = -(x - η) by abel, perSum_neg (symDen_neg f)]
  have i3 : IntegrableOn (fun η => ‖D.T N η‖ ^ 2) (latticeCell d κ 0) := by
    set B := ∑ i, |D.h N ^ d * D.χ (D.t N i)|
    refine Measure.integrableOn_of_bounded (M := B ^ 2) hQ
      (((D.T_cont N).norm.pow 2).aestronglyMeasurable) (Eventually.of_forall fun η => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact pow_le_pow_left₀ (norm_nonneg _) (D.norm_T_le N η) 2
  obtain ⟨hv1, hv2⟩ := M.var_eq_cell_sym N k
  rw [cellP_zero_re]
  set P := ∫ η in latticeCell d κ 0, ‖D.T N η‖ ^ 2
  set v := coefVar (D.S f N) (D.w N) k
  have hdiff : 2 * (v - Fx * P) = ∫ η in latticeCell d κ 0,
      (perSum (symDen f) κ (x + η) + perSum (symDen f) κ (x - η) - 2 * Fx) * ‖D.T N η‖ ^ 2 := by
    have e : (fun η => (perSum (symDen f) κ (x + η) + perSum (symDen f) κ (x - η) - 2 * Fx) * ‖D.T N η‖ ^ 2) =
        fun η => (perSum (symDen f) κ (x + η) * ‖D.T N η‖ ^ 2 + perSum (symDen f) κ (x - η) * ‖D.T N η‖ ^ 2) -
          (2 * Fx) * ‖D.T N η‖ ^ 2 := by funext η; ring
    have i12 : IntegrableOn (fun η => perSum (symDen f) κ (x + η) * ‖D.T N η‖ ^ 2 +
        perSum (symDen f) κ (x - η) * ‖D.T N η‖ ^ 2) (latticeCell d κ 0) := i1.add i2
    have i3' : IntegrableOn (fun η => (2 * Fx) * ‖D.T N η‖ ^ 2) (latticeCell d κ 0) := i3.const_mul _
    rw [e, integral_sub i12 i3', integral_add i1 i2, integral_const_mul]
    have hv1' : v = ∫ η in latticeCell d κ 0, perSum (symDen f) κ (x + η) * ‖D.T N η‖ ^ 2 := hv1
    have hv2' : v = ∫ η in latticeCell d κ 0, perSum (symDen f) κ (x - η) * ‖D.T N η‖ ^ 2 := hv2
    rw [← hv1', ← hv2']; ring
  -- the cell bound
  set Bc := Ks / c₁ * X * Fx
  have hBc : 0 ≤ Bc := by positivity
  have key := cell_pair_le hd (T := D.T N) (C := C) (A := A) (q := q) (h := D.h N) (c := D.c)
    (by simp only [q]; linarith) (by simp only [A, q]; ring_nf; linarith) hC hTN hh hhd hh1 hc0.le hc1 hh2
    (m := 0) (by rw [norm_zero]; positivity)
    (G := fun η => (((perSum (symDen f) κ (x + η) + perSum (symDen f) κ (x - η) - 2 * Fx) *
      ‖D.T N η‖ ^ 2 : ℝ) : ℂ)) hBc (fun η _ => by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ ‖D.T N η‖ ^ 2),
        sub_zero]
      calc |perSum (symDen f) κ (x + η) + perSum (symDen f) κ (x - η) - 2 * Fx| * ‖D.T N η‖ ^ 2
          ≤ (Ks / c₁ * (1 + ‖η‖) ^ q * X * Fx) * ‖D.T N η‖ ^ 2 :=
            mul_le_mul_of_nonneg_right (hΔ η) (by positivity)
        _ = Bc * (1 + ‖η‖) ^ q * (‖D.T N η‖ * ‖D.T N η‖) := by simp only [Bc]; ring)
  rw [integral_complex_ofReal, Complex.norm_real, Real.norm_eq_abs, ← hdiff, norm_zero, add_zero,
    Real.one_rpow, mul_one] at key
  rw [abs_mul, abs_two] at key
  have : |v - Fx * P| ≤ Bc * Kc / 2 := by linarith
  refine this.trans (le_of_eq ?_)
  simp only [Bc]; ring

end GridModelPaper

namespace GridModelD

variable {D : GridDesign d J} {f : Freq d → ℝ} {μ : Fin (J + 1) → ℝ} {bF eF ℓ : ℝ → Fin (J + 1) → Freq d → ℝ}
  {𝓑 : Set ℝ} {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR : ℝ} (M : GridModelD D f μ bF eF ℓ 𝓑 β γ γR)
include M

set_option maxHeartbeats 1000000 in
/-- **`GridLogVarRatio` for the model**, for `0 < m ≤ min(2, γ_{J+1}, γ_j (j ≥ 1))` and `0 < η < 1`. -/
theorem gridLogVarRatio2 {m η : ℝ} (hm0 : 0 < m) (hm1 : m ≤ 2) (hmR : m ≤ γR) (hmj : ∀ j, j ≠ 0 → m ≤ γ j)
    (hη0 : 0 < η) (hη1 : η < 1) : GridLogVarRatio D f β m η := by
  have P := M.P
  have hβ := M.beta_pos
  obtain ⟨K, hvar2⟩ := M.P.var_main2 M.model.basis_C2 M.model.f_C2
  have hp := M.P.cellP_zero_lower
  set p0 := (2 * π) ^ d * (∫ t, D.χ t ^ 2) / 2
  have hp0 : 0 < p0 := div_pos (mul_pos (pow_pos (by positivity) _) M.P.chi_sq_pos) two_pos
  have hvar : ∀ᶠ N in atTop, p0 ≤ (D.cellP N 0).re ∧ ∀ k ∈ D.K N,
      |coefVar (D.S f N) (D.w N) k - perSum (symDen f) (2 * π / D.h N) (freqPt D.L k) * (D.cellP N 0).re| ≤
        K * perSum (symDen f) (2 * π / D.h N) (freqPt D.L k) * (1 + ‖freqPt D.L k‖) ^ (-(2 : ℝ)) := by
    filter_upwards [hvar2, hp] with N h1 h2 using ⟨h2, h1⟩
  obtain ⟨CF, hCF⟩ := M.symDen_main hm0.le hmR hmj
  obtain ⟨CA, hCA0, hCA⟩ := M.perSum_alias
  obtain ⟨Me, hMe0, hMe⟩ := M.e_bound
  -- the lower bound on the main term
  obtain ⟨ce, hce, hce'⟩ : ∃ c > 0, ∀ y ∈ sphere (0 : Freq d) 1, c ≤ eF β 0 y := by
    obtain ⟨y0, hy0, -⟩ := P.basis.e_ne 0
    obtain ⟨y, hy, hmin⟩ := (isCompact_sphere (0 : Freq d) 1).exists_isMinOn ⟨y0, hy0⟩ (P.basis.e_cont 0)
    exact ⟨eF β 0 y, P.basis.e0_pos y hy, fun z hz => hmin hz⟩
  have hμ := P.density.mu0_pos
  set cG := μ 0 * ce
  have hcG : 0 < cG := mul_pos hμ hce
  set s := 2 * β
  set A1 := |CF| / cG
  set A2 := CA / cG
  set A3 := |K| / p0
  -- smallness of the relative errors, eventually
  have hMt := P.Mη_tendsto hη1
  have hhM : Tendsto (fun N => D.h N * ((D.Mη η N : ℕ) : ℝ)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun N => D.h N ^ η) atTop (𝓝 0) := by
      have := ((Real.continuousAt_rpow_const 0 η (Or.inr hη0.le)).tendsto).comp P.design.h_tendsto
      simpa [Function.comp_def, Real.zero_rpow hη0.ne'] using this
    refine squeeze_zero' (Eventually.of_forall fun N => mul_nonneg (P.design.h_pos N).le (by positivity)) ?_ h1
    refine Eventually.of_forall fun N => ?_
    have hh := P.design.h_pos N
    have hM : ((D.Mη η N : ℕ) : ℝ) ≤ D.h N ^ (-(1 - η)) := Nat.floor_le (Real.rpow_nonneg hh.le _)
    calc D.h N * ((D.Mη η N : ℕ) : ℝ) ≤ D.h N * D.h N ^ (-(1 - η)) := mul_le_mul_of_nonneg_left hM hh.le
      _ = D.h N ^ η := by
          rw [← Real.rpow_one_add' hh.le (by linarith)]; congr 1; ring
  -- a threshold for `|k|`
  obtain ⟨R0, hR01, hR0⟩ : ∃ R0 : ℝ, 1 ≤ R0 ∧ ∀ x : ℝ, R0 ≤ x →
      A1 * x ^ (-m) ≤ 1 / 4 ∧ A3 * x ^ (-(2 : ℝ)) ≤ 1 / 2 := by
    have t1 : Tendsto (fun x : ℝ => A1 * x ^ (-m)) atTop (𝓝 0) := by
      simpa using (tendsto_rpow_neg_atTop hm0).const_mul A1
    have t2 : Tendsto (fun x : ℝ => A3 * x ^ (-(2 : ℝ))) atTop (𝓝 0) := by
      simpa using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2)).const_mul A3
    obtain ⟨R1, hR1⟩ := eventually_atTop.1 ((t1.eventually (Iic_mem_nhds (by norm_num : (0:ℝ) < 1 / 4))).and
      (t2.eventually (Iic_mem_nhds (by norm_num : (0:ℝ) < 1 / 2))))
    exact ⟨max R1 1, le_max_right _ _, fun x hx => hR1 x (le_trans (le_max_left _ _) hx)⟩
  have hsm : ∃ ε0 > 0, A2 * 2 ^ s * ε0 ^ s ≤ 1 / 4 := by
    have t : Tendsto (fun ε : ℝ => A2 * 2 ^ s * ε ^ s) (𝓝[>] 0) (𝓝 0) := by
      have := ((Real.continuousAt_rpow_const 0 s (Or.inr (by positivity))).tendsto).mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
      simpa [Real.zero_rpow (by positivity : s ≠ 0)] using this.const_mul (A2 * 2 ^ s)
    obtain ⟨ε0, hε0, h⟩ := ((t.eventually (Iic_mem_nhds (by norm_num : (0:ℝ) < 1 / 4))).and
      self_mem_nhdsWithin).exists
    exact ⟨ε0, h, hε0⟩
  obtain ⟨ε0, hε0, hε0s⟩ := hsm
  refine ⟨2 * (2 * A1 + 2 * A2 * 2 ^ s + 2 * A3), ?_⟩
  filter_upwards [hvar, hCA, P.Mη_le_R hη0, hMt.eventually_ge_atTop (4 * R0),
    hhM.eventually (Iic_mem_nhds hε0)] with N ⟨hp0N, hvN⟩ hCAN hMR hMR0 hhMN k hk
  obtain ⟨hkK, hkkK⟩ := P.ratioSet_sub_K hMR hk
  have hk4 : ((D.Mη η N : ℕ) : ℝ) / 4 < ‖freqPt D.L k‖ := by
    unfold GridDesign.ratioSet at hk
    exact (Finset.mem_filter.1 hk).2
  have hk2 : ‖freqPt D.L k‖ ≤ ((D.Mη η N : ℕ) : ℝ) / 2 := by
    unfold GridDesign.ratioSet at hk
    exact ((mem_freqSet P.design.L_pos).1 (Finset.mem_filter.1 hk).1).2.2
  have hh := P.design.h_pos N
  set x := ‖freqPt D.L k‖
  have hxR0 : R0 ≤ x := by linarith
  have hx1 : 1 ≤ x := le_trans hR01 hxR0
  have hx0 : 0 < x := by linarith
  have hhx : D.h N * x ≤ ε0 / 2 := by
    calc D.h N * x ≤ D.h N * (((D.Mη η N : ℕ) : ℝ) / 2) := mul_le_mul_of_nonneg_left hk2 hh.le
      _ = D.h N * ((D.Mη η N : ℕ) : ℝ) / 2 := by ring
      _ ≤ ε0 / 2 := by linarith
  -- the general estimate at a frequency `κ` with `x ≤ |κ| ≤ 2x`
  have est : ∀ κ : Fin d → ℤ, κ ∈ D.K N → x ≤ ‖freqPt D.L κ‖ → ‖freqPt D.L κ‖ ≤ 2 * x →
      0 < μ 0 * jetTerm (eF β 0) s (freqPt D.L κ) ∧
      |perSum (symDen f) (2 * π / D.h N) (freqPt D.L κ) / (μ 0 * jetTerm (eF β 0) s (freqPt D.L κ)) - 1| ≤
        A1 * x ^ (-m) + A2 * 2 ^ s * (D.h N * x) ^ s ∧
      0 < perSum (symDen f) (2 * π / D.h N) (freqPt D.L κ) ∧
      |coefVar (D.S f N) (D.w N) κ / (perSum (symDen f) (2 * π / D.h N) (freqPt D.L κ) * (D.cellP N 0).re) - 1| ≤
        A3 * x ^ (-(2 : ℝ)) := by
    intro κ hκ hκx hκx2
    set y := freqPt D.L κ
    set t := ‖y‖
    have ht1 : 1 ≤ t := le_trans hx1 hκx
    have ht0 : 0 < t := by linarith
    have hy0 : y ≠ 0 := norm_pos_iff.1 ht0
    have hts : 0 < t ^ (-s) := Real.rpow_pos_of_pos ht0 _
    have hG : cG * t ^ (-s) ≤ μ 0 * jetTerm (eF β 0) s y := by
      unfold jetTerm
      have := hce' _ (normalize_mem_sphere hy0)
      simp only [cG]
      calc μ 0 * ce * t ^ (-s) ≤ μ 0 * eF β 0 (‖y‖⁻¹ • y) * t ^ (-s) := by gcongr
        _ = _ := by ring
    have hGpos : 0 < μ 0 * jetTerm (eF β 0) s y := lt_of_lt_of_le (mul_pos hcG hts) hG
    obtain ⟨hal0, hal1⟩ := hCAN y ((norm_freq_bounds D P.design.L_pos hκ).2)
    have hFG := hCF y ht1
    have hFpos : 0 < symDen f y := by
      obtain ⟨c₁, c₂, hc₁, hb⟩ := P.symDen_bounds
      exact lt_of_lt_of_le (by positivity) (hb y).1
    have hFh_pos : 0 < perSum (symDen f) (2 * π / D.h N) y := by linarith
    refine ⟨hGpos, ?_, hFh_pos, ?_⟩
    · rw [div_sub_one hGpos.ne', abs_div, abs_of_pos hGpos, div_le_iff₀ hGpos]
      have e : perSum (symDen f) (2 * π / D.h N) y - μ 0 * jetTerm (eF β 0) s y =
          (symDen f y - μ 0 * jetTerm (eF β 0) s y) + (perSum (symDen f) (2 * π / D.h N) y - symDen f y) := by
        ring
      rw [e]
      have e1 : t ^ (-(2 * β + m)) = t ^ (-m) * t ^ (-s) := by
        rw [← Real.rpow_add ht0]; simp only [s]; ring_nf
      have e2 : D.h N ^ s = (D.h N * t) ^ s * t ^ (-s) := by
        rw [Real.mul_rpow hh.le ht0.le, mul_assoc, ← Real.rpow_add ht0, add_neg_cancel, Real.rpow_zero, mul_one]
      have hxm : t ^ (-m) ≤ x ^ (-m) := Real.rpow_le_rpow_of_nonpos hx0 hκx (by linarith)
      have hht : (D.h N * t) ^ s ≤ 2 ^ s * (D.h N * x) ^ s := by
        rw [← Real.mul_rpow (by norm_num) (by positivity)]
        exact Real.rpow_le_rpow (by positivity) (by nlinarith) (by positivity)
      have hA1 : |CF| = A1 * cG := by simp only [A1]; field_simp
      have hA2 : CA = A2 * cG := by simp only [A2]; field_simp
      have hA10 : 0 ≤ A1 := by positivity
      have hA20 : 0 ≤ A2 := by positivity
      calc |symDen f y - μ 0 * jetTerm (eF β 0) s y + (perSum (symDen f) (2 * π / D.h N) y - symDen f y)|
          ≤ |CF| * t ^ (-(2 * β + m)) + CA * D.h N ^ s := by
            refine (abs_add_le _ _).trans (add_le_add (hFG.trans ?_) ?_)
            · exact mul_le_mul_of_nonneg_right (le_abs_self _) (Real.rpow_nonneg ht0.le _)
            · rw [abs_of_nonneg hal0]; exact hal1
        _ = A1 * t ^ (-m) * (cG * t ^ (-s)) + A2 * (D.h N * t) ^ s * (cG * t ^ (-s)) := by
            rw [hA1, hA2, e1, e2]; ring
        _ ≤ (A1 * x ^ (-m) + A2 * 2 ^ s * (D.h N * x) ^ s) * (cG * t ^ (-s)) := by
            rw [add_mul]
            have hc0 : 0 ≤ cG * t ^ (-s) := (mul_pos hcG hts).le
            refine add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hxm hA10) hc0)
              (mul_le_mul_of_nonneg_right ?_ hc0)
            calc A2 * (D.h N * t) ^ s ≤ A2 * (2 ^ s * (D.h N * x) ^ s) := mul_le_mul_of_nonneg_left hht hA20
              _ = A2 * 2 ^ s * (D.h N * x) ^ s := by ring
        _ ≤ (A1 * x ^ (-m) + A2 * 2 ^ s * (D.h N * x) ^ s) * (μ 0 * jetTerm (eF β 0) s y) :=
            mul_le_mul_of_nonneg_left hG (by positivity)
    · have hP0 : 0 < (D.cellP N 0).re := lt_of_lt_of_le hp0 hp0N
      have hden : 0 < perSum (symDen f) (2 * π / D.h N) y * (D.cellP N 0).re := mul_pos hFh_pos hP0
      rw [div_sub_one hden.ne', abs_div, abs_of_pos hden, div_le_iff₀ hden]
      have hv := hvN κ hκ
      have h1 : (1 + t) ^ (-(2 : ℝ)) ≤ x ^ (-(2 : ℝ)) := Real.rpow_le_rpow_of_nonpos hx0 (by linarith) (by norm_num)
      calc |coefVar (D.S f N) (D.w N) κ - perSum (symDen f) (2 * π / D.h N) y * (D.cellP N 0).re|
          ≤ K * perSum (symDen f) (2 * π / D.h N) y * (1 + t) ^ (-(2 : ℝ)) := hv
        _ ≤ |K| * perSum (symDen f) (2 * π / D.h N) y * x ^ (-(2 : ℝ)) := by
            gcongr
            · exact le_abs_self K
        _ = A3 * x ^ (-(2 : ℝ)) * (perSum (symDen f) (2 * π / D.h N) y * p0) := by
            simp only [A3]; field_simp
        _ ≤ A3 * x ^ (-(2 : ℝ)) * (perSum (symDen f) (2 * π / D.h N) y * (D.cellP N 0).re) := by
            gcongr
  -- apply at `k` and `2k`
  have hn2 : ‖freqPt D.L (k + k)‖ = 2 * x := GridModelPaper.norm_freqPt_add_self' D.L k
  obtain ⟨hG1, hd1, hF1, hθ1⟩ := est k hkK le_rfl (by linarith)
  obtain ⟨hG2, hd2, hF2, hθ2⟩ := est (k + k) hkkK (by rw [hn2]; linarith) (by rw [hn2])
  have hjet2 : μ 0 * jetTerm (eF β 0) s (freqPt D.L (k + k)) = 2 ^ (-s) * (μ 0 * jetTerm (eF β 0) s (freqPt D.L k)) := by
    have hκ0 : freqPt D.L k ≠ 0 := norm_pos_iff.1 hx0
    have hsum : freqPt D.L (k + k) = freqPt D.L k + freqPt D.L k := (latticePt_add _ k k).symm
    unfold jetTerm
    have h2 : freqPt D.L k + freqPt D.L k = (2 : ℝ) • freqPt D.L k := (two_smul ℝ _).symm
    have hdir : ‖freqPt D.L (k + k)‖⁻¹ • freqPt D.L (k + k) = ‖freqPt D.L k‖⁻¹ • freqPt D.L k := by
      rw [hn2, hsum, h2, smul_smul]; congr 1
      rw [show ‖freqPt D.L k‖ = x from rfl]; field_simp
    rw [hdir, hn2, Real.mul_rpow (by norm_num) hx0.le]
    ring
  set G1 := μ 0 * jetTerm (eF β 0) s (freqPt D.L k)
  set G2 := μ 0 * jetTerm (eF β 0) s (freqPt D.L (k + k))
  set F1 := perSum (symDen f) (2 * π / D.h N) (freqPt D.L k)
  set F2 := perSum (symDen f) (2 * π / D.h N) (freqPt D.L (k + k))
  set P0 := (D.cellP N 0).re
  have hP0 : 0 < P0 := lt_of_lt_of_le hp0 hp0N
  set v1 := coefVar (D.S f N) (D.w N) k
  set v2 := coefVar (D.S f N) (D.w N) (k + k)
  set δ1 := F1 / G1 - 1
  set δ2 := F2 / G2 - 1
  set θ1 := v1 / (F1 * P0) - 1
  set θ2 := v2 / (F2 * P0) - 1
  -- the errors are at most `1/2`
  have hxm4 : A1 * x ^ (-m) ≤ 1 / 4 := (hR0 x hxR0).1
  have hx3 : A3 * x ^ (-(2 : ℝ)) ≤ 1 / 2 := (hR0 x hxR0).2
  have hhs : A2 * 2 ^ s * (D.h N * x) ^ s ≤ 1 / 4 := by
    refine le_trans ?_ hε0s
    have hA20 : 0 ≤ A2 * 2 ^ s := by positivity
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) (by linarith) (by positivity)) hA20
  have hδ1 : |δ1| ≤ 1 / 2 := by linarith
  have hδ2 : |δ2| ≤ 1 / 2 := by linarith
  have hθ1' : |θ1| ≤ 1 / 2 := hθ1.trans hx3
  have hθ2' : |θ2| ≤ 1 / 2 := hθ2.trans hx3
  have hv1 : v1 = G1 * (1 + δ1) * (P0 * (1 + θ1)) := by
    simp only [δ1, θ1]; field_simp; ring
  have hv2 : v2 = G2 * (1 + δ2) * (P0 * (1 + θ2)) := by
    simp only [δ2, θ2]; field_simp; ring
  have hpos : ∀ t : ℝ, |t| ≤ 1 / 2 → 0 < 1 + t := fun t ht => by linarith [neg_abs_le t]
  have h1δ1 := hpos δ1 hδ1
  have h1δ2 := hpos δ2 hδ2
  have h1θ1 := hpos θ1 hθ1'
  have h1θ2 := hpos θ2 hθ2'
  have L1 : Real.log v1 = Real.log G1 + Real.log (1 + δ1) + (Real.log P0 + Real.log (1 + θ1)) := by
    rw [hv1, Real.log_mul (mul_ne_zero hG1.ne' h1δ1.ne') (mul_ne_zero hP0.ne' h1θ1.ne'),
      Real.log_mul hG1.ne' h1δ1.ne', Real.log_mul hP0.ne' h1θ1.ne']
  have L2 : Real.log v2 = Real.log G2 + Real.log (1 + δ2) + (Real.log P0 + Real.log (1 + θ2)) := by
    rw [hv2, Real.log_mul (mul_ne_zero hG2.ne' h1δ2.ne') (mul_ne_zero hP0.ne' h1θ2.ne'),
      Real.log_mul hG2.ne' h1δ2.ne', Real.log_mul hP0.ne' h1θ2.ne']
  have LG : Real.log G2 = -s * Real.log 2 + Real.log G1 := by
    rw [hjet2, Real.log_mul (Real.rpow_pos_of_pos two_pos _).ne' hG1.ne', Real.log_rpow two_pos]
  have hlog : Real.log v2 - Real.log v1 = -(2 * β) * Real.log 2 + (Real.log (1 + δ2) - Real.log (1 + δ1)) +
      (Real.log (1 + θ2) - Real.log (1 + θ1)) := by
    rw [L1, L2, LG]; simp only [s]; ring
  rw [hlog]
  have l1 := abs_log_one_add_le hδ1
  have l2 := abs_log_one_add_le hδ2
  have l3 := abs_log_one_add_le hθ1'
  have l4 := abs_log_one_add_le hθ2'
  have hxx : x ^ (-(2 : ℝ)) ≤ x ^ (-m) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have hA30 : 0 ≤ A3 := by positivity
  have hq : 0 ≤ (D.h N * x) ^ (2 * β) := Real.rpow_nonneg (by positivity) _
  have hxm0 : 0 ≤ x ^ (-m) := Real.rpow_nonneg hx0.le _
  have hfin : |-(2 * β) * Real.log 2 + (Real.log (1 + δ2) - Real.log (1 + δ1)) +
      (Real.log (1 + θ2) - Real.log (1 + θ1)) + 2 * β * Real.log 2| ≤
      2 * |δ2| + 2 * |δ1| + (2 * |θ2| + 2 * |θ1|) := by
    have e : -(2 * β) * Real.log 2 + (Real.log (1 + δ2) - Real.log (1 + δ1)) +
        (Real.log (1 + θ2) - Real.log (1 + θ1)) + 2 * β * Real.log 2 =
        (Real.log (1 + δ2) - Real.log (1 + δ1)) + (Real.log (1 + θ2) - Real.log (1 + θ1)) := by ring
    rw [e]
    refine (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (by linarith))
      ((abs_sub _ _).trans (by linarith)))
  refine hfin.trans ?_
  have hA3x : A3 * x ^ (-(2 : ℝ)) ≤ A3 * x ^ (-m) := mul_le_mul_of_nonneg_left hxx hA30
  have hss : (D.h N * x) ^ s = (D.h N * x) ^ (2 * β) := rfl
  rw [hss] at hd1 hd2
  have hA10 : 0 ≤ A1 := by positivity
  have hA20 : 0 ≤ A2 * 2 ^ s := by positivity
  have p1 : 0 ≤ A1 * (D.h N * x) ^ (2 * β) := mul_nonneg hA10 hq
  have p2 : 0 ≤ A2 * 2 ^ s * x ^ (-m) := mul_nonneg hA20 hxm0
  have p3 : 0 ≤ A3 * (D.h N * x) ^ (2 * β) := mul_nonneg hA30 hq
  have e : 2 * (2 * A1 + 2 * A2 * 2 ^ s + 2 * A3) * (x ^ (-m) + (D.h N * x) ^ (2 * β)) =
      4 * (A1 * x ^ (-m) + A2 * 2 ^ s * (D.h N * x) ^ (2 * β)) + 4 * (A3 * x ^ (-m)) +
        4 * (A1 * (D.h N * x) ^ (2 * β)) + 4 * (A2 * 2 ^ s * x ^ (-m)) + 4 * (A3 * (D.h N * x) ^ (2 * β)) := by
    ring
  rw [e]
  linarith [hd1, hd2, hθ1, hθ2]

end GridModelD

end Microergodic

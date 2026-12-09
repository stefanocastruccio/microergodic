import Mathlib
import Microergodic.Grid.LocalStationarityEstimates
import Microergodic.Grid.SlowVariation
import Microergodic.Grid.RegressorGradient

/-!
# Uniform local stationarity on the grid (`locstat` of `GridLocGrad`)
(paper: Section `app:grid`, "Representation", "Uniform versions of Lemmas `lem:loc`–`lem:locstat`",
item 3; Lemma `lem:locstat`)

With `F = (f + f(-·))/2` (`symDen`), `κ = 2π/h_N`, `F_h = ∑_p F(·+κp)`, `T = T_N`:

* `coefCov_eq_symDen`, `coefCov_eq_cell`: `Σ_{kℓ} = ∫ F(ω) T(ω-x) conj T(ω-y) dω = ∫_{Q_0} F_h(x+η) T(η) conj T(η-m) dη`
  (`x = k`, `y = ℓ = x + m`), by the reflection `ω ↦ -ω` and the periodicity of `T`;
* `main_est`: `|Σ_{x,x+m} - F_h(x) P_h(m)| ≤ K F_h(x)(1+|x|)^{-1}(1+|m|)^{-M₁}` with
  `P_h(m) = ∫_{Q_0} T(η) conj T(η-m) = (2π)^d T_h[χ²](m)` (`cell_autocorr`), from `perSum_slow` and `cell_pair_le`.
-/

open MeasureTheory Filter GaussianLean Set Complex
open scoped Real Topology ComplexConjugate RealInnerProductSpace ENNReal

namespace Microergodic

variable {d J : ℕ}

/-- The symmetrized density `F(ω) = (f(ω) + f(-ω))/2`. -/
noncomputable def symDen (f : Freq d → ℝ) (ω : Freq d) : ℝ := (f ω + f (-ω)) / 2

/-- The window autocorrelation over the cell, `P_h(m) = ∫_{Q_0} T(η) conj T(η-m)`. -/
noncomputable def GridDesign.cellP (D : GridDesign d J) (N : ℕ) (m : Freq d) : ℂ :=
  ∫ η in latticeCell d (2 * π / D.h N) 0, D.T N η * conj (D.T N (η - m))

lemma GridDesign.T_cont (D : GridDesign d J) (N : ℕ) : Continuous (D.T N) := continuous_trigSum _ _

lemma GridDesign.norm_T_le (D : GridDesign d J) (N : ℕ) (ξ : Freq d) :
    ‖D.T N ξ‖ ≤ ∑ i, |D.h N ^ d * D.χ (D.t N i)| := norm_trigSum_le _ _ _

namespace GridModelPaper

variable {D : GridDesign d J} {f : Freq d → ℝ} {μ : Fin (J + 1) → ℝ} {e : Fin (J + 1) → Freq d → ℝ}
  {β : ℝ} {γ : Fin (J + 1) → ℝ} {γR : ℝ} (M : GridModelPaper D f μ e β γ γR)
include M

lemma symDen_bounds : ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ ∀ ω, c₁ * (1 + ‖ω‖) ^ (-(2 * β)) ≤ symDen f ω ∧
    symDen f ω ≤ c₂ * (1 + ‖ω‖) ^ (-(2 * β)) := by
  obtain ⟨c₁, c₂, hc₁, h⟩ := M.density.asymp
  refine ⟨c₁, c₂, hc₁, fun ω => ?_⟩
  have h1 := h ω
  have h2 := h (-ω)
  rw [norm_neg] at h2
  simp only [symDen]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

lemma symDen_integrable : Integrable (symDen f) := by
  have hf := M.density.integrable M.two_beta
  have := (hf.add (hf.comp_neg)).div_const 2
  exact this

/-- **The spectral representation with the symmetrized density.** -/
theorem coefCov_eq_symDen (N : ℕ) (k l : Fin d → ℤ) :
    coefCov (D.S f N) (D.w N k) (D.w N l) =
      ∫ ω, (symDen f ω : ℂ) * (D.T N (ω - freqPt D.L k) * conj (D.T N (ω - freqPt D.L l))) := by
  have hf := M.density.integrable M.two_beta
  set x := freqPt D.L k
  set y := freqPt D.L l
  have e := coefCov_modW hf (fun i => D.h N ^ d * D.χ (D.t N i)) (D.t N) x y
  rw [show D.S f N = specMat f (D.t N) from rfl, show D.w N k = modW _ (D.t N) x from rfl,
    show D.w N l = modW _ (D.t N) y from rfl, e,
    show trigSum (fun i => D.h N ^ d * D.χ (D.t N i)) (D.t N) = D.T N from rfl]
  set A : Freq d → ℂ := fun ω => D.T N (ω - x) * conj (D.T N (ω - y))
  have hA : Continuous A := ((D.T_cont N).comp (continuous_id.sub continuous_const)).mul
    (continuous_conj.comp ((D.T_cont N).comp (continuous_id.sub continuous_const)))
  set B := ∑ i, |D.h N ^ d * D.χ (D.t N i)|
  have hAb : ∀ ω, ‖A ω‖ ≤ B * B := fun ω => by
    simp only [A, norm_mul, Complex.norm_conj]
    exact mul_le_mul (D.norm_T_le N _) (D.norm_T_le N _) (norm_nonneg _) ((norm_nonneg _).trans (D.norm_T_le N 0))
  have hint : ∀ g : Freq d → ℝ, Integrable g → Integrable fun ω => (g ω : ℂ) * A ω := fun g hg =>
    hg.ofReal.mul_bdd (c := B * B) hA.aestronglyMeasurable (Eventually.of_forall hAb)
  have hneg : ∀ ω, D.T N (-ω - x) * conj (D.T N (-ω - y)) = A (-ω) := fun ω => rfl
  have e1 : (fun ω => (f ω : ℂ) * ((D.T N (ω - x) * conj (D.T N (ω - y)) +
      D.T N (-ω - x) * conj (D.T N (-ω - y))) / 2)) =
      fun ω => ((f ω : ℂ) * A ω) / 2 + ((f ω : ℂ) * A (-ω)) / 2 := by
    funext ω; simp only [hneg]; ring
  have i2 : Integrable fun ω => (f ω : ℂ) * A (-ω) := by
    have := (hint (fun ω => f (-ω)) hf.comp_neg).comp_neg
    refine this.congr (Eventually.of_forall fun ω => ?_)
    simp
  rw [e1, integral_add ((hint f hf).div_const 2) (i2.div_const 2), integral_div, integral_div]
  have e2 : ∫ ω, (f ω : ℂ) * A (-ω) = ∫ ω, (f (-ω) : ℂ) * A ω := by
    rw [← integral_neg_eq_self]; simp
  rw [e2, ← add_div, ← integral_add (hint f hf) (hint _ hf.comp_neg), ← integral_div]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  simp only [symDen]
  push_cast; ring

/-- **The cell form**: `Σ_{x,x+m} = ∫_{Q_0} F_h(x+η) T(η) conj T(η-m) dη`. -/
theorem integral_symDen_eq_cell (N : ℕ) (x m : Freq d) :
    ∫ ω, (symDen f ω : ℂ) * (D.T N (ω - x) * conj (D.T N (ω - (x + m)))) =
      ∫ η in latticeCell d (2 * π / D.h N) 0,
        (perSum (symDen f) (2 * π / D.h N) (x + η) : ℂ) * (D.T N η * conj (D.T N (η - m))) := by
  have hh := M.design.h_pos N
  set κ := 2 * π / D.h N
  have hκ : 0 < κ := by positivity
  set A : Freq d → ℂ := fun η => D.T N η * conj (D.T N (η - m))
  have hA : Continuous A := (D.T_cont N).mul
    (continuous_conj.comp ((D.T_cont N).comp (continuous_id.sub continuous_const)))
  set B := ∑ i, |D.h N ^ d * D.χ (D.t N i)|
  have hAb : ∀ ω, ‖A ω‖ ≤ B * B := fun ω => by
    simp only [A, norm_mul, Complex.norm_conj]
    exact mul_le_mul (D.norm_T_le N _) (D.norm_T_le N _) (norm_nonneg _) ((norm_nonneg _).trans (D.norm_T_le N 0))
  have e1 : ∫ ω, (symDen f ω : ℂ) * (D.T N (ω - x) * conj (D.T N (ω - (x + m)))) =
      ∫ η, (symDen f (η + x) : ℂ) * A η := by
    rw [← integral_add_right_eq_self _ x]
    refine integral_congr_ae (Eventually.of_forall fun η => ?_)
    simp only [A, add_sub_cancel_right, show η + x - (x + m) = η - m by abel]
  have hi : Integrable fun η => (symDen f (η + x) : ℂ) * A η :=
    (M.symDen_integrable.comp_add_right x).ofReal.mul_bdd (c := B * B) hA.aestronglyMeasurable
      (Eventually.of_forall hAb)
  rw [e1, integral_eq_cell_tsum' hi hκ]
  refine setIntegral_congr_fun (latticeCell_measurableSet _ _) fun η _ => ?_
  have hperA : ∀ p, A (η + latticePt d κ p) = A η := fun p => by
    simp only [A]
    rw [GridDesign.T_add_lattice D hh.ne', show η + latticePt d κ p - m = (η - m) + latticePt d κ p by abel,
      GridDesign.T_add_lattice D hh.ne']
  simp only [hperA]
  simp only [perSum]
  rw [Complex.ofReal_tsum, ← tsum_mul_right]
  refine tsum_congr fun p => ?_
  rw [show η + latticePt d κ p + x = x + η + latticePt d κ p by abel]

/-- **The derivative of `f` on `{|ω| > 2}`** (Assumptions `ass:B`–`ass:C`, (B2), with the `C²` regularity):
`|∇f(ω)| ≤ C|ω|^{-2β-1}`. -/
theorem f_deriv (H : AssC2 D.b e β γ γR) (hf : ContDiffOn ℝ 2 f {ω : Freq d | 1 < ‖ω‖}) :
    ∃ C₁, ∀ ω : Freq d, 2 < ‖ω‖ → ∃ L : Freq d →L[ℝ] ℝ, HasFDerivAt f L ω ∧
      ‖L‖ ≤ C₁ * ‖ω‖ ^ (-(2 * β + 1)) := by
  have hopen : IsOpen {ω : Freq d | 1 < ‖ω‖} := isOpen_lt continuous_const continuous_norm
  have hopen2 : IsOpen {ω : Freq d | 2 < ‖ω‖} := isOpen_lt continuous_const continuous_norm
  obtain ⟨Cr, hCr⟩ := M.density.rem_symbol
  choose g₁ g₂ hb hg₁ _ _ h2 using fun j => M.split H j
  choose Cg hCg using fun j => (hg₁ j).fderiv_bound
  have hβ := M.beta_nonneg
  have hγR := M.gammaR_nonneg
  refine ⟨|Cr| + ∑ j, |μ j| * |Cg j|, fun ω hω => ?_⟩
  have hω1 : 1 < ‖ω‖ := by linarith
  have hω0 : 0 < ‖ω‖ := by linarith
  have hdf : DifferentiableAt ℝ f ω :=
    (hf.differentiableOn (by norm_num)).differentiableAt (hopen.mem_nhds hω1)
  have hdb : ∀ j, DifferentiableAt ℝ (D.b j) ω := fun j =>
    ((H.b_C2 j).differentiableOn (by norm_num)).differentiableAt (hopen.mem_nhds hω1)
  set Rt : Freq d → ℝ := fun ω => f ω - ∑ j, μ j * D.b j ω
  have hdR : DifferentiableAt ℝ Rt ω :=
    hdf.sub (DifferentiableAt.fun_sum fun j _ => (hdb j).const_mul (μ j))
  have hev : ∀ j, D.b j =ᶠ[𝓝 ω] g₁ j := fun j =>
    Filter.mem_of_superset (hopen2.mem_nhds hω) fun y (hy : 2 < ‖y‖) => by
      rw [hb j]; simp [h2 j y hy]
  have hfeq : f = fun y => Rt y + ∑ j, μ j * D.b j y := by funext y; simp [Rt]
  have hD : HasFDerivAt f (fderiv ℝ Rt ω + ∑ j, μ j • fderiv ℝ (D.b j) ω) ω := by
    have h1 := hdR.hasFDerivAt.add (HasFDerivAt.fun_sum (u := Finset.univ)
      fun j _ => (hdb j).hasFDerivAt.const_mul (μ j))
    rw [hfeq]; exact h1
  refine ⟨_, hD, ?_⟩
  have hR1 : ‖fderiv ℝ Rt ω‖ ≤ |Cr| * ‖ω‖ ^ (-(2 * β + 1)) := by
    have := hCr 1 (by norm_num) ω hω1.le
    rw [norm_iteratedFDeriv_one] at this
    refine this.trans ?_
    push_cast
    refine mul_le_mul (le_abs_self _) (Real.rpow_le_rpow_of_exponent_le hω1.le (by linarith)) (by positivity)
      (abs_nonneg _)
  have hbj : ∀ j, ‖fderiv ℝ (D.b j) ω‖ ≤ |Cg j| * ‖ω‖ ^ (-(2 * β + 1)) := by
    intro j
    rw [(hev j).fderiv_eq]
    refine (hCg j ω).trans ?_
    have hγ := M.gamma_nonneg j
    have h1 : (1 + ‖ω‖) ^ (-(2 * β + γ j + 1)) ≤ ‖ω‖ ^ (-(2 * β + 1)) :=
      (Real.rpow_le_rpow_of_nonpos hω0 (by linarith) (by linarith)).trans
        (Real.rpow_le_rpow_of_exponent_le hω1.le (by linarith))
    exact mul_le_mul (le_abs_self _) h1 (by positivity) (abs_nonneg _)
  calc ‖fderiv ℝ Rt ω + ∑ j, μ j • fderiv ℝ (D.b j) ω‖
      ≤ ‖fderiv ℝ Rt ω‖ + ∑ j, |μ j| * ‖fderiv ℝ (D.b j) ω‖ := by
        refine (norm_add_le _ _).trans (add_le_add le_rfl ((norm_sum_le _ _).trans (le_of_eq ?_)))
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [norm_smul, Real.norm_eq_abs]
    _ ≤ |Cr| * ‖ω‖ ^ (-(2 * β + 1)) + ∑ j, |μ j| * (|Cg j| * ‖ω‖ ^ (-(2 * β + 1))) := by
        gcongr with j
        exact hbj j
    _ = _ := by rw [add_mul, Finset.sum_mul]; congr 1; refine Finset.sum_congr rfl fun j _ => ?_; ring

/-- The derivative of the symmetrized density on `{|ω| > 2}`. -/
theorem symDen_deriv (H : AssC2 D.b e β γ γR) (hf : ContDiffOn ℝ 2 f {ω : Freq d | 1 < ‖ω‖}) :
    ∃ C₁, ∀ ω : Freq d, 2 < ‖ω‖ → DifferentiableAt ℝ (symDen f) ω ∧
      ‖fderiv ℝ (symDen f) ω‖ ≤ C₁ * ‖ω‖ ^ (-(2 * β + 1)) := by
  obtain ⟨C₁, hC₁⟩ := M.f_deriv H hf
  refine ⟨C₁, fun ω hω => ?_⟩
  obtain ⟨L1, h1, hL1⟩ := hC₁ ω hω
  obtain ⟨L2, h2, hL2⟩ := hC₁ (-ω) (by rwa [norm_neg])
  rw [norm_neg] at hL2
  have h2' : HasFDerivAt (fun y => f (-y)) (L2.comp (-ContinuousLinearMap.id ℝ (Freq d))) ω :=
    HasFDerivAt.comp (g := f) (f := fun y : Freq d => -y) ω h2 ((hasFDerivAt_id ω).neg)
  have hS : HasFDerivAt (symDen f) ((1 / 2 : ℝ) • (L1 + L2.comp (-ContinuousLinearMap.id ℝ (Freq d)))) ω := by
    have := (h1.add h2').const_smul (1 / 2 : ℝ)
    refine this.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
    simp only [symDen, Pi.smul_apply, Pi.add_apply, smul_eq_mul]; ring
  refine ⟨hS.differentiableAt, ?_⟩
  rw [hS.fderiv, norm_smul, Real.norm_eq_abs]
  have hc : ‖L2.comp (-ContinuousLinearMap.id ℝ (Freq d))‖ ≤ ‖L2‖ := by
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    rw [norm_neg]
    exact mul_le_of_le_one_right (norm_nonneg _) ContinuousLinearMap.norm_id_le
  calc |(1 / 2 : ℝ)| * ‖L1 + L2.comp (-ContinuousLinearMap.id ℝ (Freq d))‖
      ≤ 1 / 2 * (‖L1‖ + ‖L2‖) := by
        rw [abs_of_pos (by norm_num)]
        exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add le_rfl hc)) (by norm_num)
    _ ≤ 1 / 2 * (C₁ * ‖ω‖ ^ (-(2 * β + 1)) + C₁ * ‖ω‖ ^ (-(2 * β + 1))) := by gcongr
    _ = _ := by ring

omit M in
/-- `F_h(x + ·)` is integrable against the window pair over the cell. -/
lemma integrableOn_perSum_pair (D : GridDesign d J) (hd : 0 < d) {F : Freq d → ℝ} (hFm : Measurable F)
    {s A : ℝ} (hs : (d : ℝ) < s) (hFA : ∀ ω, |F ω| ≤ A * (1 + ‖ω‖) ^ (-s)) {N : ℕ} (hh : 0 < D.h N)
    (hhd : D.h N ≤ π / √d) (x m : Freq d) :
    IntegrableOn (fun η => (perSum F (2 * π / D.h N) (x + η) : ℂ) * (D.T N η * conj (D.T N (η - m))))
      (latticeCell d (2 * π / D.h N) 0) := by
  set κ := 2 * π / D.h N
  have hQ : volume (latticeCell d κ 0) ≠ ⊤ := by
    rw [latticeCell_volume (by positivity)]; exact ENNReal.ofReal_ne_top
  set B := ∑ i, |D.h N ^ d * D.χ (D.t N i)|
  obtain ⟨-, hU⟩ := perSum_bound hd hs hFA hh hhd 0
  set U := A * (1 + (π / √d) ^ (-s) * latticeZeta d s * D.h N ^ s)
  have hmeas : AEStronglyMeasurable (fun η => perSum F κ (x + η)) volume := by
    have := aestronglyMeasurable_tsum_shift (F := fun ω => F (x + ω)) (μ := volume) (κ := κ)
      (fun p => ((hFm.comp (measurable_const.add (measurable_id.add_const _))).aestronglyMeasurable))
      (fun ω => by
        have := (perSum_bound hd hs hFA hh hhd (x + ω)).1
        refine this.congr fun p => ?_
        simp only [add_assoc]
        rfl)
    refine this.congr (Eventually.of_forall fun η => ?_)
    simp only [perSum, add_assoc]
  refine Measure.integrableOn_of_bounded (M := U * (B * B)) hQ
    ((Complex.continuous_ofReal.comp_aestronglyMeasurable hmeas).mul ((D.T_cont N).mul (continuous_conj.comp ((D.T_cont N).comp
      (continuous_id.sub continuous_const)))).aestronglyMeasurable) (Eventually.of_forall fun η => ?_)
  have h1 := (perSum_bound hd hs hFA hh hhd (x + η)).2
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_conj]
  exact mul_le_mul h1 (mul_le_mul (D.norm_T_le N _) (D.norm_T_le N _) (norm_nonneg _)
    ((norm_nonneg _).trans (D.norm_T_le N 0))) (by positivity) ((abs_nonneg _).trans h1)

/-- **The main expansion** (Lemma `lem:locstat`, first step, uniform in `h`):
`|Σ_{x,x+m} - F_h(x) P_h(m)| ≤ K F_h(x)(1+|x|)^{-1}(1+|m|)^{-M₁}` for `K₀ ≤ |x| ≤ cπ/h`, `|m| ≤ 2cπ/h`. -/
theorem main_est (H : AssC2 D.b e β γ γR) (hf : ContDiffOn ℝ 2 f {ω : Freq d | 1 < ‖ω‖}) {M₁ : ℝ}
    (hM₁ : (d : ℝ) < M₁) :
    ∃ K, ∀ᶠ N in atTop, ∀ x m : Freq d, D.K₀ ≤ ‖x‖ → ‖x‖ ≤ D.c * π / D.h N → ‖m‖ ≤ 2 * D.c * π / D.h N →
      ‖(∫ ω, (symDen f ω : ℂ) * (D.T N (ω - x) * conj (D.T N (ω - (x + m))))) -
        (perSum (symDen f) (2 * π / D.h N) x : ℂ) * D.cellP N m‖ ≤
        K * perSum (symDen f) (2 * π / D.h N) x * (1 + ‖x‖)⁻¹ * (1 + ‖m‖) ^ (-M₁) := by
  have hd := M.d_pos
  have hs : (d : ℝ) < 2 * β := M.two_beta
  have hs0 : 0 ≤ 2 * β := by linarith [(Nat.cast_nonneg d : (0:ℝ) ≤ d)]
  obtain ⟨c₁, c₂, hc₁, hb⟩ := M.symDen_bounds
  obtain ⟨C₁, hC₁⟩ := M.symDen_deriv H hf
  have hc0 := M.design.c_pos
  have hc1 := M.design.c_lt_one
  obtain ⟨Ks, h₀, hh₀, hslow⟩ := perSum_slow hd hs hc₁ (fun ω => (hb ω).1) (fun ω => (hb ω).2)
    (R := 2) (by norm_num) (fun ω hω => (hC₁ ω hω).1) (fun ω hω => (hC₁ ω hω).2) M.design.K0_pos hc0 hc1
  set q := 2 * β + 1
  set A := M₁ + q
  obtain ⟨C, hC, hT⟩ := M.design.window_decay (2 * A) (by simp only [A, q]; linarith)
  have hsd : 0 < √(d : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hd)
  have hκ : 0 < (2 - 2 * D.c) * π := mul_pos (by linarith) Real.pi_pos
  have hsmall : ∀ᶠ N in atTop, D.h N ≤ min (min h₀ 1) (min (π / √d) ((2 - 2 * D.c) * π)) :=
    M.design.h_tendsto.eventually (ge_mem_nhds (lt_min (lt_min hh₀ one_pos) (lt_min (by positivity) hκ)))
  set Kc := Real.sqrt (C * (1 + (π / √d) ^ (-(2 * A)) * latticeZeta d (2 * A) * (1 + √d * π) ^ (2 * A))) *
    Real.sqrt C * bracketInt d q * (1 + ((2 - 2 * D.c) * π) ^ (-(A - q)) * latticeZeta d (A - q) *
      (1 + 2 * D.c * π) ^ (A - q))
  refine ⟨Ks * Kc, ?_⟩
  filter_upwards [hT, hsmall] with N hTN hN x m hx0 hx1 hm
  have hh := M.design.h_pos N
  have hh₀' : D.h N ≤ h₀ := hN.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hh1 : D.h N ≤ 1 := hN.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hhd : D.h N ≤ π / √d := hN.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hh2 : D.h N ≤ (2 - 2 * D.c) * π := hN.trans ((min_le_right _ _).trans (min_le_right _ _))
  set κ := 2 * π / D.h N
  have hFA : ∀ ω, |symDen f ω| ≤ c₂ * (1 + ‖ω‖) ^ (-(2 * β)) := fun ω => by
    rw [abs_of_nonneg ((by positivity : 0 ≤ c₁ * (1 + ‖ω‖) ^ (-(2 * β))).trans (hb ω).1)]; exact (hb ω).2
  have hFm : Measurable (symDen f) :=
    ((M.density.meas.add (M.density.meas.comp measurable_neg)).div_const 2)
  rw [M.integral_symDen_eq_cell N x m, GridDesign.cellP]
  have i1 := integrableOn_perSum_pair D hd hFm hs hFA hh hhd x m
  have i2 : IntegrableOn (fun η => (perSum (symDen f) κ x : ℂ) * (D.T N η * conj (D.T N (η - m))))
      (latticeCell d κ 0) := by
    have := integrableOn_perSum_pair D hd hFm hs hFA hh hhd x m
    refine Measure.integrableOn_of_bounded (M := ‖(perSum (symDen f) κ x : ℂ)‖ *
      ((∑ i, |D.h N ^ d * D.χ (D.t N i)|) * (∑ i, |D.h N ^ d * D.χ (D.t N i)|)))
      (by rw [latticeCell_volume (by positivity)]; exact ENNReal.ofReal_ne_top)
      (aestronglyMeasurable_const.mul ((D.T_cont N).mul (continuous_conj.comp ((D.T_cont N).comp
        (continuous_id.sub continuous_const)))).aestronglyMeasurable) (Eventually.of_forall fun η => ?_)
    rw [norm_mul, norm_mul, Complex.norm_conj]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (D.norm_T_le N _) (D.norm_T_le N _) (norm_nonneg _)
      ((norm_nonneg _).trans (D.norm_T_le N 0))) (norm_nonneg _)
  rw [← integral_const_mul, ← integral_sub i1 i2]
  have hP0 : 0 ≤ perSum (symDen f) κ x := by
    have := perSum_bound hd hs hFA hh hhd x
    exact tsum_nonneg fun p => (by positivity : 0 ≤ c₁ * (1 + ‖x + latticePt d κ p‖) ^ (-(2 * β))).trans
      (hb _).1
  have hB : 0 ≤ Ks * perSum (symDen f) κ x * (1 + ‖x‖)⁻¹ := by
    have hKs : 0 ≤ Ks := by
      have := (abs_nonneg _).trans (hslow (D.h N) hh hh₀' x 0 hx0 hx1)
      rw [norm_zero, add_zero, Real.one_rpow, mul_one] at this
      by_contra hneg; push Not at hneg
      have h3 : 0 < perSum (symDen f) κ x := lt_of_lt_of_le (by positivity) ((hb x).1.trans
        (le_perSum (fun ω => (by positivity : 0 ≤ c₁ * (1 + ‖ω‖) ^ (-(2 * β))).trans (hb ω).1)
          (perSum_bound hd hs hFA hh hhd x).1))
      have : Ks * perSum (symDen f) κ x * (1 + ‖x‖)⁻¹ < 0 :=
        mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hneg h3) (by positivity)
      linarith
    positivity
  have key := cell_pair_le hd (T := D.T N) (C := C) (A := A) (q := q) (h := D.h N) (c := D.c)
    (by simp only [q]; linarith) (by simp only [A, q]; ring_nf; linarith) hC hTN hh hhd hh1 hc0.le hc1 hh2 hm
    (G := fun η => (perSum (symDen f) κ (x + η) : ℂ) * (D.T N η * conj (D.T N (η - m))) -
      (perSum (symDen f) κ x : ℂ) * (D.T N η * conj (D.T N (η - m)))) hB (fun η _ => by
      rw [← sub_mul, ← Complex.ofReal_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_mul,
        Complex.norm_conj]
      have := hslow (D.h N) hh hh₀' x η hx0 hx1
      calc |perSum (symDen f) κ (x + η) - perSum (symDen f) κ x| * (‖D.T N η‖ * ‖D.T N (η - m)‖)
          ≤ (Ks * (1 + ‖η‖) ^ (2 * β + 1) * perSum (symDen f) κ x * (1 + ‖x‖)⁻¹) *
            (‖D.T N η‖ * ‖D.T N (η - m)‖) := mul_le_mul_of_nonneg_right this (by positivity)
        _ = _ := by simp only [q]; ring)
  refine key.trans (le_of_eq ?_)
  have e : A - q = M₁ := by simp only [A]; ring
  simp only [e, Kc]
  ring

/-- **Decay of the cell autocorrelation**: `|P_h(m)| ≤ K(1+|m|)^{-M₁}` for `|m| ≤ 2cπ/h`. -/
theorem cellP_decay {M₁ : ℝ} (hM₁ : (d : ℝ) < M₁) :
    ∃ K, ∀ᶠ N in atTop, ∀ m : Freq d, ‖m‖ ≤ 2 * D.c * π / D.h N → ‖D.cellP N m‖ ≤ K * (1 + ‖m‖) ^ (-M₁) := by
  have hd := M.d_pos
  have hc0 := M.design.c_pos
  have hc1 := M.design.c_lt_one
  set q := (d : ℝ) + 1
  set A := M₁ + q
  obtain ⟨C, hC, hT⟩ := M.design.window_decay (2 * A) (by simp only [A, q]; linarith)
  have hsd : 0 < √(d : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hd)
  have hκ : 0 < (2 - 2 * D.c) * π := mul_pos (by linarith) Real.pi_pos
  have hsmall : ∀ᶠ N in atTop, D.h N ≤ min 1 (min (π / √d) ((2 - 2 * D.c) * π)) :=
    M.design.h_tendsto.eventually (ge_mem_nhds (lt_min one_pos (lt_min (by positivity) hκ)))
  set Kc := Real.sqrt (C * (1 + (π / √d) ^ (-(2 * A)) * latticeZeta d (2 * A) * (1 + √d * π) ^ (2 * A))) *
    Real.sqrt C * bracketInt d q * (1 + ((2 - 2 * D.c) * π) ^ (-(A - q)) * latticeZeta d (A - q) *
      (1 + 2 * D.c * π) ^ (A - q))
  refine ⟨1 * Kc, ?_⟩
  filter_upwards [hT, hsmall] with N hTN hN m hm
  have hh := M.design.h_pos N
  have hh1 : D.h N ≤ 1 := hN.trans (min_le_left _ _)
  have hhd : D.h N ≤ π / √d := hN.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hh2 : D.h N ≤ (2 - 2 * D.c) * π := hN.trans ((min_le_right _ _).trans (min_le_right _ _))
  have key := cell_pair_le hd (T := D.T N) (C := C) (A := A) (q := q) (h := D.h N) (c := D.c)
    (by simp only [q]; linarith) (by simp only [A, q]; ring_nf; linarith) hC hTN hh hhd hh1 hc0.le hc1 hh2 hm
    (G := fun η => D.T N η * conj (D.T N (η - m))) zero_le_one (fun η _ => by
      rw [norm_mul, Complex.norm_conj, one_mul]
      exact le_mul_of_one_le_left (by positivity) (Real.one_le_rpow (by linarith [norm_nonneg η])
        (by simp only [q]; positivity)))
  refine key.trans (le_of_eq ?_)
  have e : A - q = M₁ := by simp only [A]; ring
  simp only [e, Kc]

end GridModelPaper

end Microergodic
